module

public import Mathlib.Probability.CDF
public import Mathlib.Probability.Distributions.Gaussian.Real
public import Mathlib.Probability.IdentDistrib
public import Mathlib.Probability.Independence.Basic

import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.Analysis.Real.Pi.Bounds
import Mathlib.Probability.Independence.Integration
import PaperLib.Probability.CentralLimitTheorem.BerryEsseen.CharFunThirdMoment
import PaperLib.Probability.CentralLimitTheorem.BerryEsseen.ShevtsovaAsymptotic
import PaperLib.Probability.CentralLimitTheorem.BerryEsseen.ShevtsovaIntervalCert
import TauCeti.Probability.Distributions.Gaussian.Cdf
import TauCeti.Probability.Distributions.Gaussian.Moments
import TauCeti.Probability.Distributions.Uniform.Finite.Basic
import TauCeti.Probability.Distributions.Uniform.Finite.Hoeffding
import TauCeti.Probability.Distributions.Uniform.Finite.Inclusion
import TauCeti.Probability.Distributions.Uniform.Finite.Moments
import TauCeti.Probability.Distributions.Uniform.Finite.TotalVariation

/-!
# Shevtsova's Sharp Constant in the i.i.d. Berry–Esseen Inequality

This module proves Shevtsova's `0.4748` constant refinement of the quantitative Berry–Esseen
inequality for sums of independent, identically distributed centered real random variables with
positive variance and finite third absolute moment under standard Lean axioms, derives its
Kolmogorov-distance (`sSup`) and explicit standard-deviation (`σ`) corollaries, and includes
unconditional base cases and hypothesis-sharpness counterexamples:

1. **Unconditional base cases under standard Lean axioms**:
   - Exact zero-error stability for arbitrary sample size `1 ≤ n` and variance `v ≠ 0` when the
     independent summands follow `gaussianReal 0 v`
     (`ProbabilityTheory.abs_measureReal_iid_gaussianReal_sum_le_sub_cdf_eq_zero`,
     `ProbabilityTheory.abs_measureReal_iid_gaussianReal_sum_le_sub_cdf_le_shevtsova`,
     `ProbabilityTheory.abs_measureReal_single_gaussianReal_zero_one_eq_zero`).
   - Non-Gaussian discrete Rademacher `n = 1` verification on `(Bool, uniformOn Set.univ)` proving
     `|P.real {Y ≤ x} - Φ(x)| ≤ 4748 / 10000` for all `x: ℝ` via elementary mean-value bounds on
     the standard normal cumulative distribution function
     (`ProbabilityTheory.abs_measureReal_rademacher_one_le_sub_cdf_gaussianReal_le_shevtsova`).
2. **Hypothesis-sharpness counterexamples under standard Lean axioms
**:
   - Necessity of centeredness (`hmean: ∫ Y = 0`): on `(Bool, uniformOn Set.univ)` with `n = 1`
     and `Y _ b = if b then 101 else 99`, independence, identical distribution, positive second
     moment, and finite third absolute moment all hold while Shevtsova's bound fails strictly at
     `x = 0` (`ProbabilityTheory.not_abs_measureReal_le_shevtsova_of_mean_ne_zero`).
   - Necessity of positive second moment (`hvar: 0 < ∫ Y ^ 2`): for `Y = 0` at `x = -1`,
     centeredness, independence, identical distribution, and integrability hold while the bound
     fails strictly under totalized division
     (`ProbabilityTheory.not_abs_measureReal_le_shevtsova_of_var_eq_zero`).
3. **Shevtsova's `0.4748` Berry–Esseen theorem and corollaries
**:
   - Pointwise bound
     `ProbabilityTheory.abs_measureReal_iid_sum_le_sub_cdf_gaussianReal_le_shevtsova`
     proved under standard Lean axioms by combining the large-Lyapunov Cantelli regime
     (`ShevtsovaAsymptotic`), the small-`τ` asymptotic split Prawitz smoothing regime
     (`ShevtsovaAsymptotic`), and the certified branch-and-bound interval verification
     (`ShevtsovaIntervalCert`).
   - Kolmogorov supremum and explicit `σ`-parameterized forms in `ProbabilityTheory`:
     `sSup_abs_measureReal_iid_sum_le_sub_cdf_gaussianReal_le_shevtsova`,
     `abs_measureReal_iid_sum_le_sub_cdf_gaussianReal_le_shevtsova_of_sigma`, and
     `sSup_abs_measureReal_iid_sum_le_sub_cdf_gaussianReal_le_shevtsova_of_sigma`.

## Main declarations

* `ProbabilityTheory.abs_measureReal_iid_gaussianReal_sum_le_sub_cdf_eq_zero`,
  `ProbabilityTheory.abs_measureReal_iid_gaussianReal_sum_le_sub_cdf_le_shevtsova`,
  `ProbabilityTheory.abs_measureReal_single_gaussianReal_zero_one_eq_zero`,
  `ProbabilityTheory.abs_measureReal_rademacher_one_le_sub_cdf_gaussianReal_le_shevtsova`
* `ProbabilityTheory.not_abs_measureReal_le_shevtsova_of_mean_ne_zero`,
  `ProbabilityTheory.not_abs_measureReal_le_shevtsova_of_var_eq_zero`
* `ProbabilityTheory.abs_measureReal_iid_sum_le_sub_cdf_gaussianReal_le_shevtsova`
* `ProbabilityTheory.sSup_abs_measureReal_iid_sum_le_sub_cdf_gaussianReal_le_shevtsova`,
  `ProbabilityTheory.abs_measureReal_iid_sum_le_sub_cdf_gaussianReal_le_shevtsova_of_sigma`,
  `ProbabilityTheory.sSup_abs_measureReal_iid_sum_le_sub_cdf_gaussianReal_le_shevtsova_of_sigma`

## References

* I. G. Shevtsova, *An improvement of convergence rate estimates in the Lyapunov theorem*,
  Dokl. Math. 82(3) (2010), 862–864, Theorem 1.
* V. Yu. Korolev and I. G. Shevtsova, *A new moment-type estimate of the closeness of
  characteristic functions and its application to the Berry–Esseen inequality*,
  Theory Probab. Appl. 56(4) (2012), 682–711.
* I. G. Shevtsova, *On the absolute constants in the Berry–Esseen-type inequalities*,
  Dokl. Math. 89(3) (2014), 378–381.
* Simone Costa, *Anticoncentration of Random Sums in $\mathbb{Z}_p$*, arXiv:2602.16595 (2026)
  (source licensed under CC BY 4.0).
-/

public section

open MeasureTheory ProbabilityTheory Real Set
open PaperLib.Probability.CentralLimitTheorem.BerryEsseen
open scoped NNReal

namespace ProbabilityTheory

/-! ### 1. Unconditional Base Cases Under Standard Lean Axioms -/

private lemma iIndepFun_fin_one {Ω α : Type*} [MeasurableSpace Ω] [MeasurableSpace α]
    (P : Measure Ω) [IsProbabilityMeasure P] (Y : Fin 1 → Ω → α) :
    iIndepFun Y P := by
  rw [iIndepFun_iff_measure_inter_preimage_eq_mul]
  intro S sets _
  rcases Finset.eq_empty_or_nonempty S with rfl | ⟨i, hi⟩
  · simp
  · have hS : S = {i} := by
      ext j
      simp [Subsingleton.elim j i, hi]
    subst hS
    simp

private lemma identDistrib_fin_one {Ω α : Type*} [MeasurableSpace Ω] [MeasurableSpace α]
    {P : Measure Ω} {Y : Fin 1 → Ω → α} (hY : AEMeasurable (Y 0) P) (j : Fin 1) :
    IdentDistrib (Y j) (Y ⟨0, Nat.zero_lt_one⟩) P P := by
  rw [Subsingleton.elim j 0]
  exact IdentDistrib.refl hY

private lemma hasLaw_finset_sum_gaussianReal_zero
    {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]
    {n : ℕ} {v : ℝ≥0} {Y : Fin n → Ω → ℝ}
    (hind : iIndepFun Y P) (hlaw : ∀ j : Fin n, HasLaw (Y j) (gaussianReal 0 v) P)
    (s : Finset (Fin n)) :
    HasLaw (fun ω ↦ ∑ j ∈ s, Y j ω) (gaussianReal 0 ((s.card : ℝ≥0) * v)) P := by
  induction s using Finset.induction_on with
  | empty =>
    refine ⟨aemeasurable_const, ?_⟩
    simp [gaussianReal_zero_var]
  | insert i s hi ih =>
    have hsum_fn : (∑ j ∈ s, Y j) = fun ω ↦ ∑ j ∈ s, Y j ω := by
      ext ω
      exact Finset.sum_apply ω s Y
    have hind_is : IndepFun (Y i) (fun ω ↦ ∑ j ∈ s, Y j ω) P :=
      hsum_fn ▸ (iIndepFun.indepFun_finsetSum_of_notMem₀ hind
        (fun j ↦ (hlaw j).aemeasurable) hi).symm
    have hsum := gaussianReal_add_gaussianReal_of_indepFun hind_is (hlaw i) ih
    have hfun : (fun ω ↦ ∑ j ∈ insert i s, Y j ω) = fun ω ↦ Y i ω + ∑ j ∈ s, Y j ω := by
      ext ω
      exact Finset.sum_insert hi
    have hvar : ((insert i s).card : ℝ≥0) * v = v + (s.card : ℝ≥0) * v := by
      rw [Finset.card_insert_of_notMem hi]
      push_cast
      ring
    refine ⟨?_, ?_⟩
    · rw [hfun]
      exact (hlaw i).aemeasurable.add ih.aemeasurable
    · rw [hfun, hvar, ← zero_add (0 : ℝ)]
      exact hsum

private lemma measureReal_le_eq_cdf_of_hasLaw_gaussianReal_zero_one
    {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    {Z : Ω → ℝ} (hZ : HasLaw Z (gaussianReal 0 1) P) (x : ℝ) :
    P.real {ω | Z ω ≤ x} = cdf (gaussianReal 0 1) x := by
  have hpre : {ω | Z ω ≤ x} = Z ⁻¹' Iic x := rfl
  rw [cdf_eq_real, hpre, ← hZ.map_eq,
    Measure.real_def, Measure.real_def,
    Measure.map_apply_of_aemeasurable hZ.aemeasurable measurableSet_Iic]

/-- **Gaussian stability base case (exact zero Kolmogorov error)**: for any sample size `1 ≤ n`,
any positive variance `v ≠ 0`, and any mutually independent family `Y : Fin n → Ω → ℝ` with
common centered Gaussian marginal `gaussianReal 0 v`, the standardized sum has exact law
`gaussianReal 0 1`, so its cumulative distribution error vanishes at every `x : ℝ`. -/
theorem abs_measureReal_iid_gaussianReal_sum_le_sub_cdf_eq_zero
    {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]
    {n : ℕ} (hn : 1 ≤ n) {v : ℝ≥0} (hv : v ≠ 0) {Y : Fin n → Ω → ℝ}
    (hind : iIndepFun Y P) (hlaw : ∀ j : Fin n, HasLaw (Y j) (gaussianReal 0 v) P) (x : ℝ) :
    |P.real {ω | (Real.sqrt (∫ ω', (Y ⟨0, hn⟩ ω') ^ 2 ∂P) * Real.sqrt (n : ℝ))⁻¹ *
        ∑ j : Fin n, Y j ω ≤ x} - cdf (gaussianReal 0 1) x| = 0 := by
  have hv_pos : (0 : ℝ) < (v : ℝ) := NNReal.coe_pos.mpr (pos_iff_ne_zero.mpr hv)
  have hn_pos : (0 : ℝ) < (n : ℝ) := Nat.cast_pos.mpr hn
  have hsq : ∫ ω', (Y ⟨0, hn⟩ ω') ^ 2 ∂P = (v : ℝ) := by
    have hmap := (hlaw ⟨0, hn⟩).map_eq
    have hint_map : ∫ z : ℝ, z ^ 2 ∂(P.map (Y ⟨0, hn⟩)) =
        ∫ ω', (Y ⟨0, hn⟩ ω') ^ 2 ∂P :=
      integral_map (hlaw ⟨0, hn⟩).aemeasurable
        (continuous_pow 2).aestronglyMeasurable
    rw [← hint_map, hmap, TauCeti.Probability.integral_sq_gaussianReal]
    ring
  have hsum_law : HasLaw (fun ω ↦ ∑ j : Fin n, Y j ω) (gaussianReal 0 ((n : ℝ≥0) * v)) P := by
    simpa using hasLaw_finset_sum_gaussianReal_zero hind hlaw Finset.univ
  let c : ℝ := (Real.sqrt (v : ℝ) * Real.sqrt (n : ℝ))⁻¹
  have hscale := gaussianReal_const_mul hsum_law c
  have hvar_one : NNReal.mk (c ^ 2) (sq_nonneg c) * ((n : ℝ≥0) * v) = 1 := by
    ext
    push_cast
    dsimp [c]
    rw [inv_pow, mul_pow, Real.sq_sqrt hv_pos.le, Real.sq_sqrt hn_pos.le]
    field_simp [hv_pos.ne', hn_pos.ne']
  rw [mul_zero, hvar_one] at hscale
  rw [hsq]
  change |P.real {ω | c * ∑ j : Fin n, Y j ω ≤ x} - cdf (gaussianReal 0 1) x| = 0
  rw [measureReal_le_eq_cdf_of_hasLaw_gaussianReal_zero_one hscale x, sub_self, abs_zero]

/-- **Unconditional Gaussian Berry–Esseen base case**: Shevtsova's `0.4748` Berry–Esseen bound
holds unconditionally under standard Lean axioms whenever `Y` consists of mutually independent
`gaussianReal 0 v` summands (`1 ≤ n`, `v ≠ 0`). -/
theorem abs_measureReal_iid_gaussianReal_sum_le_sub_cdf_le_shevtsova
    {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]
    {n : ℕ} (hn : 1 ≤ n) {v : ℝ≥0} (hv : v ≠ 0) {Y : Fin n → Ω → ℝ}
    (hind : iIndepFun Y P) (hlaw : ∀ j : Fin n, HasLaw (Y j) (gaussianReal 0 v) P) (x : ℝ) :
    |P.real {ω | (Real.sqrt (∫ ω', (Y ⟨0, hn⟩ ω') ^ 2 ∂P) * Real.sqrt (n : ℝ))⁻¹ *
        ∑ j : Fin n, Y j ω ≤ x} - cdf (gaussianReal 0 1) x| ≤
      (4748 / 10000 : ℝ) * (∫ ω, |Y ⟨0, hn⟩ ω| ^ 3 ∂P) /
        ((Real.sqrt (∫ ω, (Y ⟨0, hn⟩ ω) ^ 2 ∂P)) ^ 3 * Real.sqrt (n : ℝ)) := by
  rw [abs_measureReal_iid_gaussianReal_sum_le_sub_cdf_eq_zero hn hv hind hlaw x]
  refine div_nonneg (mul_nonneg (by norm_num) (integral_nonneg fun ω ↦ by positivity)) ?_
  positivity

/-- **Single standard-Gaussian identity**: for `n = 1` on `(ℝ, gaussianReal 0 1)`, the
standardized identity variable has zero cumulative distribution discrepancy at every `x : ℝ`. -/
theorem abs_measureReal_single_gaussianReal_zero_one_eq_zero (x : ℝ) :
    |(gaussianReal 0 1).real {ω : ℝ |
        (Real.sqrt (∫ ω', ω' ^ 2 ∂gaussianReal 0 1) * Real.sqrt (1 : ℝ))⁻¹ *
          ∑ _j : Fin 1, ω ≤ x} - cdf (gaussianReal 0 1) x| = 0 := by
  have hind := iIndepFun_fin_one (gaussianReal 0 1) (fun _ : Fin 1 ↦ (id : ℝ → ℝ))
  have hlaw : ∀ _ : Fin 1, HasLaw (id : ℝ → ℝ) (gaussianReal 0 1) (gaussianReal 0 1) :=
    fun _ ↦ ⟨measurable_id.aemeasurable, Measure.map_id⟩
  simpa using abs_measureReal_iid_gaussianReal_sum_le_sub_cdf_eq_zero
    (n := 1) le_rfl one_ne_zero hind hlaw x

private lemma cdf_gaussianReal_zero_one_one_bounds :
    2 / 3 ≤ cdf (gaussianReal 0 1) 1 ∧ cdf (gaussianReal 0 1) 1 ≤ 11 / 12 := by
  have hderiv : ∀ t : ℝ, HasDerivAt (cdf (gaussianReal 0 1)) (gaussianPDFReal 0 1 t) t :=
    TauCeti.Probability.hasDerivAt_cdf_gaussianReal 0 one_ne_zero
  have h0 : cdf (gaussianReal 0 1) 0 = 1 / 2 :=
    TauCeti.Probability.cdf_gaussianReal_self 0 one_ne_zero
  have hsqrt_lo : (12 / 5 : ℝ) ≤ Real.sqrt (2 * Real.pi) := by
    rw [← Real.sqrt_sq (by norm_num : (0 : ℝ) ≤ 12 / 5)]
    exact Real.sqrt_le_sqrt (by linarith [Real.pi_gt_three])
  have hsqrt_hi : Real.sqrt (2 * Real.pi) ≤ 3 := by
    rw [← Real.sqrt_sq (by norm_num : (0 : ℝ) ≤ 3)]
    exact Real.sqrt_le_sqrt (by linarith [Real.pi_lt_four])
  have hpdf_hi : ∀ t ∈ Ico (0 : ℝ) 1, gaussianPDFReal 0 1 t ≤ 5 / 12 := by
    rintro t ⟨_, _⟩
    rw [gaussianPDFReal_def]
    simp only [NNReal.coe_one, mul_one, sub_zero]
    have hexp : Real.exp (-t ^ 2 / 2) ≤ 1 :=
      Real.exp_le_one_iff.mpr (by nlinarith)
    have hinv : (Real.sqrt (2 * Real.pi))⁻¹ ≤ 5 / 12 := by
      simpa using inv_anti₀ (by norm_num : (0 : ℝ) < 12 / 5) hsqrt_lo
    nlinarith [Real.exp_nonneg (-t ^ 2 / 2)]
  have hpdf_lo : ∀ t ∈ Ico (0 : ℝ) 1, 1 / 6 ≤ gaussianPDFReal 0 1 t := by
    rintro t ⟨ht0, ht1⟩
    rw [gaussianPDFReal_def]
    simp only [NNReal.coe_one, mul_one, sub_zero]
    have hexp_half : (1 / 2 : ℝ) ≤ Real.exp (-(1 / 2 : ℝ)) := by
      linarith [Real.add_one_le_exp (-(1 / 2 : ℝ))]
    have hexp : (1 / 2 : ℝ) ≤ Real.exp (-t ^ 2 / 2) :=
      hexp_half.trans (Real.exp_le_exp.mpr (by nlinarith [ht1.le]))
    have hinv : (1 / 3 : ℝ) ≤ (Real.sqrt (2 * Real.pi))⁻¹ := by
      have hpos : 0 < Real.sqrt (2 * Real.pi) :=
        Real.sqrt_pos.mpr (by linarith [Real.pi_gt_three])
      simpa using inv_anti₀ hpos hsqrt_hi
    nlinarith
  have hlin_hi : ∀ t : ℝ, HasDerivAt (fun s : ℝ ↦ 1 / 2 + (5 / 12) * s) (5 / 12) t := fun t ↦ by
    simpa using ((hasDerivAt_id t).const_mul (5 / 12 : ℝ)).const_add (1 / 2 : ℝ)
  have hlin_lo : ∀ t : ℝ, HasDerivAt (fun s : ℝ ↦ 1 / 2 + (1 / 6) * s) (1 / 6) t := fun t ↦ by
    simpa using ((hasDerivAt_id t).const_mul (1 / 6 : ℝ)).const_add (1 / 2 : ℝ)
  have hle := image_le_of_deriv_right_le_deriv_boundary
    (fun t _ ↦ (hderiv t).continuousAt.continuousWithinAt)
    (fun t _ ↦ (hderiv t).hasDerivWithinAt) (by linarith)
    (fun t _ ↦ (hlin_hi t).continuousAt.continuousWithinAt)
    (fun t _ ↦ (hlin_hi t).hasDerivWithinAt) hpdf_hi (right_mem_Icc.mpr zero_le_one)
  have hge := image_le_of_deriv_right_le_deriv_boundary
    (fun t _ ↦ (hlin_lo t).continuousAt.continuousWithinAt)
    (fun t _ ↦ (hlin_lo t).hasDerivWithinAt) (by linarith)
    (fun t _ ↦ (hderiv t).continuousAt.continuousWithinAt)
    (fun t _ ↦ (hderiv t).hasDerivWithinAt) hpdf_lo (right_mem_Icc.mpr zero_le_one)
  exact ⟨by linarith, by linarith⟩

/-- **Non-Gaussian discrete Rademacher `n = 1` base case**: for a single symmetric Rademacher
variable `Y _ b = if b then 1 else -1` on `(Bool, uniformOn Set.univ)`, all hypotheses of
Shevtsova's Berry–Esseen theorem hold and the `0.4748` bound holds unconditionally for every
`x : ℝ` under standard Lean axioms. -/
theorem abs_measureReal_rademacher_one_le_sub_cdf_gaussianReal_le_shevtsova :
    let P : Measure Bool := uniformOn (Set.univ : Set Bool)
    let Y : Fin 1 → Bool → ℝ := fun _ b ↦ if b then 1 else -1
    iIndepFun Y P ∧
      (∀ j : Fin 1, IdentDistrib (Y j) (Y ⟨0, Nat.zero_lt_one⟩) P P) ∧
      (∫ b, Y ⟨0, Nat.zero_lt_one⟩ b ∂P = 0) ∧
      (∫ b, (Y ⟨0, Nat.zero_lt_one⟩ b) ^ 2 ∂P = 1) ∧
      (∫ b, |Y ⟨0, Nat.zero_lt_one⟩ b| ^ 3 ∂P = 1) ∧
      ∀ x : ℝ,
        |P.real {b : Bool |
            (Real.sqrt (∫ b', (Y ⟨0, Nat.zero_lt_one⟩ b') ^ 2 ∂P) * Real.sqrt (1 : ℝ))⁻¹ *
              ∑ j : Fin 1, Y j b ≤ x} - cdf (gaussianReal 0 1) x| ≤
          (4748 / 10000 : ℝ) * (∫ b, |Y ⟨0, Nat.zero_lt_one⟩ b| ^ 3 ∂P) /
            ((Real.sqrt (∫ b, (Y ⟨0, Nat.zero_lt_one⟩ b) ^ 2 ∂P)) ^ 3 * Real.sqrt (1 : ℝ)) := by
  dsimp only
  let P : Measure Bool := uniformOn (Set.univ : Set Bool)
  let Y : Fin 1 → Bool → ℝ := fun _ b ↦ if b then 1 else -1
  have _ : IsProbabilityMeasure P :=
    isProbabilityMeasure_uniformOn Set.finite_univ Set.univ_nonempty
  have hmean : ∫ b, Y ⟨0, Nat.zero_lt_one⟩ b ∂P = 0 := by
    rw [TauCeti.Probability.integral_uniformOn_univ]
    simp [Y]
  have hsq : ∫ b, (Y ⟨0, Nat.zero_lt_one⟩ b) ^ 2 ∂P = 1 := by
    rw [TauCeti.Probability.integral_uniformOn_univ]
    simp [Y]
  have hcube : ∫ b, |Y ⟨0, Nat.zero_lt_one⟩ b| ^ 3 ∂P = 1 := by
    rw [TauCeti.Probability.integral_uniformOn_univ]
    simp [Y]
    norm_num
  refine ⟨iIndepFun_fin_one P Y, identDistrib_fin_one (measurable_of_finite _).aemeasurable,
    hmean, hsq, hcube, fun x ↦ ?_⟩
  rw [hsq, hcube]
  simp only [Real.sqrt_one, mul_one, inv_one, one_mul, one_pow, div_one, Fin.sum_univ_one]
  obtain ⟨hcdf_lo, hcdf_hi⟩ := cdf_gaussianReal_zero_one_one_bounds
  have hcdf_neg1 : cdf (gaussianReal 0 1) (-1) = 1 - cdf (gaussianReal 0 1) 1 :=
    TauCeti.Probability.cdf_gaussianReal_zero_one_neg 1
  have hcdf_nonneg := cdf_nonneg (gaussianReal 0 1) x
  have hcdf_le_one := cdf_le_one (gaussianReal 0 1) x
  rcases lt_or_ge x (-1) with hx_lt | hx_ge
  · have hemp : {b : Bool | Y 0 b ≤ x} = ∅ := by
      ext b
      cases b <;> simp [Y] <;> linarith
    have hmon : cdf (gaussianReal 0 1) x ≤ cdf (gaussianReal 0 1) (-1) :=
      monotone_cdf (gaussianReal 0 1) hx_lt.le
    rw [hemp, measureReal_empty, zero_sub, abs_neg, abs_of_nonneg hcdf_nonneg]
    linarith
  · rcases lt_or_ge x 1 with hx_lt1 | hx_ge1
    · have hfalse : {b : Bool | Y 0 b ≤ x} = (({false} : Finset Bool) : Set Bool) := by
        ext b
        cases b <;> simp [Y, hx_ge, not_le.mpr hx_lt1]
      have hhalf : P.real {b : Bool | Y 0 b ≤ x} = 1 / 2 := by
        rw [hfalse, Finset.uniformOn_univ_real_finset]
        simp
      have hmon_lo : cdf (gaussianReal 0 1) (-1) ≤ cdf (gaussianReal 0 1) x :=
        monotone_cdf (gaussianReal 0 1) hx_ge
      have hmon_hi : cdf (gaussianReal 0 1) x ≤ cdf (gaussianReal 0 1) 1 :=
        monotone_cdf (gaussianReal 0 1) hx_lt1.le
      rw [hhalf, abs_le]
      exact ⟨by linarith, by linarith⟩
    · have huniv : {b : Bool | Y 0 b ≤ x} = Set.univ := by
        ext b
        cases b <;> simp [Y] <;> linarith
      have hmon : cdf (gaussianReal 0 1) 1 ≤ cdf (gaussianReal 0 1) x :=
        monotone_cdf (gaussianReal 0 1) hx_ge1
      rw [huniv, probReal_univ, abs_of_nonneg (by linarith)]
      linarith

/-! ### 2. Hypothesis-Sharpness Counterexamples Under Standard Lean Axioms -/

/-- **Necessity of zero mean (`hmean`)**: on `(Bool, uniformOn Set.univ)` with `n = 1` and
`Y _ b = if b then 101 else 99`, independence, identical distribution, positive second moment, and
integrability of `|Y| ^ 3` all hold, yet `∫ Y ∂P = 100 ≠ 0` and Shevtsova's Berry–Esseen bound
fails strictly at `x = 0`. -/
theorem not_abs_measureReal_le_shevtsova_of_mean_ne_zero :
    let P : Measure Bool := uniformOn (Set.univ : Set Bool)
    let Y : Fin 1 → Bool → ℝ := fun _ b ↦ if b then 101 else 99
    have _ : IsProbabilityMeasure P :=
      isProbabilityMeasure_uniformOn Set.finite_univ Set.univ_nonempty
    iIndepFun Y P ∧
      (∀ j : Fin 1, IdentDistrib (Y j) (Y ⟨0, Nat.zero_lt_one⟩) P P) ∧
      0 < ∫ b, (Y ⟨0, Nat.zero_lt_one⟩ b) ^ 2 ∂P ∧
      Integrable (fun b ↦ |Y ⟨0, Nat.zero_lt_one⟩ b| ^ 3) P ∧
      ∫ b, Y ⟨0, Nat.zero_lt_one⟩ b ∂P ≠ 0 ∧
      (4748 / 10000 : ℝ) * (∫ b, |Y ⟨0, Nat.zero_lt_one⟩ b| ^ 3 ∂P) /
          ((Real.sqrt (∫ b, (Y ⟨0, Nat.zero_lt_one⟩ b) ^ 2 ∂P)) ^ 3 * Real.sqrt (1 : ℝ)) <
        |P.real {b : Bool |
            (Real.sqrt (∫ b', (Y ⟨0, Nat.zero_lt_one⟩ b') ^ 2 ∂P) * Real.sqrt (1 : ℝ))⁻¹ *
              ∑ j : Fin 1, Y j b ≤ 0} - cdf (gaussianReal 0 1) 0| := by
  dsimp only
  let P : Measure Bool := uniformOn (Set.univ : Set Bool)
  let Y : Fin 1 → Bool → ℝ := fun _ b ↦ if b then 101 else 99
  have _ : IsProbabilityMeasure P :=
    isProbabilityMeasure_uniformOn Set.finite_univ Set.univ_nonempty
  have hmean : ∫ b, Y ⟨0, Nat.zero_lt_one⟩ b ∂P = 100 := by
    rw [TauCeti.Probability.integral_uniformOn_univ]
    simp [Y]
    norm_num
  have hsq : ∫ b, (Y ⟨0, Nat.zero_lt_one⟩ b) ^ 2 ∂P = 10001 := by
    rw [TauCeti.Probability.integral_uniformOn_univ]
    simp [Y]
    norm_num
  have hcube : ∫ b, |Y ⟨0, Nat.zero_lt_one⟩ b| ^ 3 ∂P = 1000300 := by
    rw [TauCeti.Probability.integral_uniformOn_univ]
    simp [Y]
    norm_num
  refine ⟨iIndepFun_fin_one P Y, identDistrib_fin_one (measurable_of_finite _).aemeasurable,
    by linarith, Integrable.of_finite, by linarith, ?_⟩
  rw [hsq, hcube, TauCeti.Probability.cdf_gaussianReal_self 0 one_ne_zero]
  simp only [Real.sqrt_one, mul_one, Fin.sum_univ_one]
  have hsqrt_gt : (100 : ℝ) < Real.sqrt 10001 := by
    rw [← Real.sqrt_sq (by norm_num : (0 : ℝ) ≤ 100)]
    exact Real.sqrt_lt_sqrt (by norm_num) (by norm_num)
  have hemp : {b : Bool | (Real.sqrt 10001)⁻¹ * Y 0 b ≤ 0} = ∅ := by
    ext b
    have hpos : 0 < (Real.sqrt 10001)⁻¹ := inv_pos.mpr (by linarith)
    simp only [Set.mem_ofPred_eq, Set.mem_empty_iff_false, iff_false, not_le]
    cases b <;> dsimp [Y] <;> nlinarith
  rw [hemp, measureReal_empty]
  have hpow_gt : (100 : ℝ) ^ 3 < (Real.sqrt 10001) ^ 3 :=
    pow_lt_pow_left₀ hsqrt_gt (by norm_num) (by norm_num)
  have hrhs_lt :
      (4748 / 10000 : ℝ) * 1000300 / (Real.sqrt 10001) ^ 3 <
        (4748 / 10000 : ℝ) * 1000300 / (100 : ℝ) ^ 3 :=
    div_lt_div_of_pos_left (by norm_num) (by norm_num) hpow_gt
  have hnum : |(0 : ℝ) - 1 / 2| = 1 / 2 := by norm_num
  rw [hnum]
  linarith

/-- **Necessity of positive variance (`hvar`)**: for the identically zero variable `Y = 0` on
`(Bool, uniformOn Set.univ)` with `n = 1`, independence, identical distribution, zero mean, and
integrability of `|Y| ^ 3` all hold, yet `∫ Y ^ 2 ∂P = 0` and the totalized Berry–Esseen bound
fails strictly at `x = -1`. -/
theorem not_abs_measureReal_le_shevtsova_of_var_eq_zero :
    let P : Measure Bool := uniformOn (Set.univ : Set Bool)
    let Y : Fin 1 → Bool → ℝ := fun _ _ ↦ 0
    have _ : IsProbabilityMeasure P :=
      isProbabilityMeasure_uniformOn Set.finite_univ Set.univ_nonempty
    iIndepFun Y P ∧
      (∀ j : Fin 1, IdentDistrib (Y j) (Y ⟨0, Nat.zero_lt_one⟩) P P) ∧
      ∫ b, Y ⟨0, Nat.zero_lt_one⟩ b ∂P = 0 ∧
      Integrable (fun b ↦ |Y ⟨0, Nat.zero_lt_one⟩ b| ^ 3) P ∧
      ∫ b, (Y ⟨0, Nat.zero_lt_one⟩ b) ^ 2 ∂P = 0 ∧
      (4748 / 10000 : ℝ) * (∫ b, |Y ⟨0, Nat.zero_lt_one⟩ b| ^ 3 ∂P) /
          ((Real.sqrt (∫ b, (Y ⟨0, Nat.zero_lt_one⟩ b) ^ 2 ∂P)) ^ 3 * Real.sqrt (1 : ℝ)) <
        |P.real {b : Bool |
            (Real.sqrt (∫ b', (Y ⟨0, Nat.zero_lt_one⟩ b') ^ 2 ∂P) * Real.sqrt (1 : ℝ))⁻¹ *
              ∑ j : Fin 1, Y j b ≤ -1} - cdf (gaussianReal 0 1) (-1)| := by
  dsimp only
  let P : Measure Bool := uniformOn (Set.univ : Set Bool)
  let Y : Fin 1 → Bool → ℝ := fun _ _ ↦ 0
  have _ : IsProbabilityMeasure P :=
    isProbabilityMeasure_uniformOn Set.finite_univ Set.univ_nonempty
  refine ⟨iIndepFun_fin_one P Y, identDistrib_fin_one aemeasurable_const,
    by simp, integrable_const _, by simp, ?_⟩
  have hpos : 0 < cdf (gaussianReal 0 1) (-1) :=
    TauCeti.Probability.cdf_gaussianReal_pos 0 one_ne_zero (-1)
  have hemp : {_b : Bool | (0 : ℝ) ≤ -1} = ∅ := by
    ext b
    simp
  simp only [zero_pow (by norm_num : 2 ≠ 0), abs_zero, zero_pow (by norm_num : 3 ≠ 0),
    integral_zero, Real.sqrt_zero, zero_mul, inv_zero, Fin.sum_univ_one, mul_zero, div_zero, hemp,
    measureReal_empty, zero_sub, abs_neg, abs_of_pos hpos]
  exact hpos

/-! ### 3. Shevtsova's `0.4748` i.i.d. Berry–Esseen Theorem and Corollaries -/

/-- **Shevtsova's sharp i.i.d. Berry–Esseen inequality (pointwise form)**: for `1 ≤ n` and
mutually independent, identically distributed real random variables `Y : Fin n → Ω → ℝ` on a
probability space `(Ω, P)` with `∫ ω, Y 0 ω ∂P = 0`, `0 < ∫ ω, (Y 0 ω) ^ 2 ∂P`, and integrable
third absolute moment `|Y 0| ^ 3`, every threshold `x : ℝ` satisfies
`|P.real {(√(∫ Y₀²) * √n)⁻¹ * ∑ j, Y j ≤ x} - Φ(x)| ≤ 0.4748 * E[|Y₀|³] / ((√E[Y₀²])³ * √n)`.

Published literature: I. G. Shevtsova (2010), *Dokl. Math.* 82(3), 862–864, Theorem 1;
V. Yu. Korolev and I. G. Shevtsova (2012), *Theory Probab. Appl.* 56(4), 682–711;
I. G. Shevtsova (2014), *Dokl. Math.* 89(3), 378–381. -/
theorem abs_measureReal_iid_sum_le_sub_cdf_gaussianReal_le_shevtsova
    {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]
    {n : ℕ} (hn : 1 ≤ n) {Y : Fin n → Ω → ℝ}
    (hind : iIndepFun Y P)
    (hident : ∀ j : Fin n, IdentDistrib (Y j) (Y ⟨0, hn⟩) P P)
    (hmean : ∫ ω, Y ⟨0, hn⟩ ω ∂P = 0)
    (hvar : 0 < ∫ ω, (Y ⟨0, hn⟩ ω) ^ 2 ∂P)
    (hint3 : Integrable (fun ω ↦ |Y ⟨0, hn⟩ ω| ^ 3) P) (x : ℝ) :
    |P.real {ω | (Real.sqrt (∫ ω', (Y ⟨0, hn⟩ ω') ^ 2 ∂P) * Real.sqrt (n : ℝ))⁻¹ *
        ∑ j : Fin n, Y j ω ≤ x} - cdf (gaussianReal 0 1) x| ≤
      (4748 / 10000 : ℝ) * (∫ ω, |Y ⟨0, hn⟩ ω| ^ 3 ∂P) /
        ((Real.sqrt (∫ ω, (Y ⟨0, hn⟩ ω) ^ 2 ∂P)) ^ 3 * Real.sqrt (n : ℝ)) := by
  let i0 : Fin n := ⟨0, hn⟩
  set σ : ℝ := Real.sqrt (∫ ω', (Y i0 ω') ^ 2 ∂P)
  have hσ_pos : 0 < σ := Real.sqrt_pos.mpr hvar
  have hσ_sq : σ ^ 2 = ∫ ω', (Y i0 ω') ^ 2 ∂P := Real.sq_sqrt hvar.le
  have hn_pos : (0 : ℝ) < (n : ℝ) := by exact_mod_cast (show 0 < n by omega)
  let X : Fin n → Ω → ℝ := fun j ω ↦ σ⁻¹ * Y j ω
  let Z : Ω → ℝ := fun ω ↦ (∑ j : Fin n, X j ω) / Real.sqrt (n : ℝ)
  have hY_meas : ∀ j : Fin n, AEMeasurable (Y j) P := fun j ↦ (hident j).aemeasurable_fst
  have hX_meas : ∀ j : Fin n, AEMeasurable (X j) P := fun j ↦ (hY_meas j).const_mul σ⁻¹
  have hX_ind : iIndepFun X P :=
    hind.comp (fun _ ↦ fun y ↦ σ⁻¹ * y) (fun _ ↦ measurable_const_mul σ⁻¹)
  have hX_ident : ∀ j : Fin n, IdentDistrib (X j) (X i0) P P :=
    fun j ↦ (hident j).comp (measurable_const_mul σ⁻¹)
  have hZ_meas : AEMeasurable Z P :=
    (Finset.aemeasurable_fun_sum (Finset.univ : Finset (Fin n)) (fun j _ ↦ hX_meas j)).div_const
      (Real.sqrt (n : ℝ))
  let μ : Measure ℝ := P.map (X i0)
  let ν : Measure ℝ := P.map Z
  have : IsProbabilityMeasure μ :=
    ⟨by rw [Measure.map_apply_of_aemeasurable (hX_meas i0) MeasurableSet.univ, Set.preimage_univ,
      measure_univ]⟩
  have : IsProbabilityMeasure ν :=
    ⟨by rw [Measure.map_apply_of_aemeasurable hZ_meas MeasurableSet.univ, Set.preimage_univ,
      measure_univ]⟩
  have hZ_eq : ∀ ω : Ω, Z ω = (σ * Real.sqrt (n : ℝ))⁻¹ * ∑ j : Fin n, Y j ω := by
    intro ω
    dsimp only [Z, X]
    rw [← Finset.mul_sum, div_eq_mul_inv, mul_inv_rev, mul_comm (Real.sqrt (n : ℝ))⁻¹]
    ring
  have hcdf_eq : P.real {ω | (σ * Real.sqrt (n : ℝ))⁻¹ * ∑ j : Fin n, Y j ω ≤ x} = cdf ν x := by
    have hset : {ω | (σ * Real.sqrt (n : ℝ))⁻¹ * ∑ j : Fin n, Y j ω ≤ x} = Z ⁻¹' Iic x := by
      ext ω; simp only [Set.mem_ofPred_eq, Set.mem_preimage, Set.mem_Iic, hZ_eq]
    rw [cdf_eq_real, hset, Measure.real_def, Measure.real_def,
      Measure.map_apply_of_aemeasurable hZ_meas measurableSet_Iic]
  have hμ_int3 : Integrable (fun y : ℝ ↦ |y| ^ 3) μ := by
    refine (integrable_map_measure (g := fun y : ℝ ↦ |y| ^ 3)
      (continuous_abs.pow 3).aestronglyMeasurable (hX_meas i0)).mpr ?_
    have hfun : (fun y : ℝ ↦ |y| ^ 3) ∘ X i0 = fun ω ↦ (σ⁻¹) ^ 3 * |Y i0 ω| ^ 3 := by
      ext ω
      simp only [Function.comp_apply, X, abs_mul, abs_of_pos (inv_pos.mpr hσ_pos), mul_pow]
    rw [hfun]
    exact hint3.const_mul ((σ⁻¹) ^ 3)
  have hμ_mean : ∫ y : ℝ, y ∂μ = 0 := by
    rw [integral_map (f := fun y : ℝ ↦ y) (hX_meas i0) aestronglyMeasurable_id]
    dsimp only [X, i0]
    rw [integral_const_mul, hmean, mul_zero]
  have hμ_var : ∫ y : ℝ, y ^ 2 ∂μ = 1 := by
    rw [integral_map (f := fun y : ℝ ↦ y ^ 2) (hX_meas i0)
      (continuous_pow 2).aestronglyMeasurable]
    have hfun : (fun ω ↦ (X i0 ω) ^ 2) = fun ω ↦ (σ⁻¹) ^ 2 * (Y i0 ω) ^ 2 := by
      ext ω; dsimp only [X]; ring
    rw [hfun, integral_const_mul, ← hσ_sq]
    field_simp [hσ_pos.ne']
  have hβ3_eq : ∫ y : ℝ, |y| ^ 3 ∂μ = (∫ ω, |Y i0 ω| ^ 3 ∂P) / σ ^ 3 := by
    rw [integral_map (f := fun y : ℝ ↦ |y| ^ 3) (hX_meas i0)
      (continuous_abs.pow 3).aestronglyMeasurable]
    have hfun : (fun ω ↦ |X i0 ω| ^ 3) = fun ω ↦ (σ⁻¹) ^ 3 * |Y i0 ω| ^ 3 := by
      ext ω
      simp only [X, abs_mul, abs_of_pos (inv_pos.mpr hσ_pos), mul_pow]
    rw [hfun, integral_const_mul, inv_pow, div_eq_inv_mul]
  have hX_int : ∀ j : Fin n, Integrable (X j) P := by
    have hμ_id := CharFunThirdMoment.integrable_id_of_integrable_abs_cube hμ_int3
    have h0 : Integrable (X i0) P :=
      (integrable_map_measure (g := fun y : ℝ ↦ y) aestronglyMeasurable_id (hX_meas i0)).mp hμ_id
    intro j
    exact (hX_ident j).integrable_iff.mpr h0
  have hX_sq : ∀ j : Fin n, Integrable (fun ω ↦ (X j ω) ^ 2) P := by
    have hμ_sq := CharFunThirdMoment.integrable_sq_of_integrable_abs_cube hμ_int3
    have h0 : Integrable (fun ω ↦ (X i0 ω) ^ 2) P :=
      (integrable_map_measure (g := fun y : ℝ ↦ y ^ 2)
        (continuous_pow 2).aestronglyMeasurable (hX_meas i0)).mp hμ_sq
    intro j
    exact ((hX_ident j).comp (continuous_pow 2).measurable).integrable_iff.mpr h0
  have hX_mean : ∀ j : Fin n, ∫ ω, X j ω ∂P = 0 := by
    intro j
    rw [(hX_ident j).integral_eq,
      ← integral_map (f := fun y : ℝ ↦ y) (hX_meas i0) aestronglyMeasurable_id]
    exact hμ_mean
  have hX_var : ∀ j : Fin n, ∫ ω, (X j ω) ^ 2 ∂P = 1 := by
    intro j
    have hid := (hX_ident j).comp (continuous_pow 2).measurable
    have heq : ∫ ω, (X j ω) ^ 2 ∂P = ∫ ω, (X i0 ω) ^ 2 ∂P := by
      simpa only [Function.comp_apply] using hid.integral_eq
    rw [heq, ← integral_map (f := fun y : ℝ ↦ y ^ 2) (hX_meas i0)
      (continuous_pow 2).aestronglyMeasurable]
    exact hμ_var
  have hsum_int : ∀ (s : Finset (Fin n)) (f : Fin n → Ω → ℝ),
      (∀ i ∈ s, Integrable (f i) P) → Integrable (fun ω ↦ ∑ i ∈ s, f i ω) P := by
    intro s f hf
    induction s using Finset.induction_on with
    | empty => simp
    | insert a s ha ih =>
      have h1 := hf a (Finset.mem_insert_self a s)
      have h2 := ih fun i hi ↦ hf i (Finset.mem_insert_of_mem hi)
      have hadd : Integrable (fun ω ↦ f a ω + ∑ i ∈ s, f i ω) P := h1.add h2
      simpa only [Finset.sum_insert ha] using hadd
  have hsum_integral : ∀ (s : Finset (Fin n)) (f : Fin n → Ω → ℝ),
      (∀ i ∈ s, Integrable (f i) P) →
        ∫ ω, (∑ i ∈ s, f i ω) ∂P = ∑ i ∈ s, ∫ ω, f i ω ∂P := by
    intro s f hf
    induction s using Finset.induction_on with
    | empty => simp
    | insert a s ha ih =>
      have h1 := hf a (Finset.mem_insert_self a s)
      have h2 := hsum_int s f fun i hi ↦ hf i (Finset.mem_insert_of_mem hi)
      simp_rw [Finset.sum_insert ha]
      rw [integral_add h1 h2, ih fun i hi ↦ hf i (Finset.mem_insert_of_mem hi)]
  have hprod_int : ∀ j k : Fin n, Integrable (fun ω ↦ X j ω * X k ω) P := by
    intro j k
    refine (((hX_sq j).add (hX_sq k)).div_const 2).mono'
      ((hX_meas j).aestronglyMeasurable.mul (hX_meas k).aestronglyMeasurable)
      (Filter.Eventually.of_forall fun ω ↦ ?_)
    rw [Real.norm_eq_abs, abs_mul]
    change |X j ω| * |X k ω| ≤ ((X j ω) ^ 2 + (X k ω) ^ 2) / 2
    nlinarith [sq_abs (X j ω), sq_abs (X k ω), sq_nonneg (|X j ω| - |X k ω|)]
  have hZ_sq_fun : (fun ω ↦ (Z ω) ^ 2) =
      fun ω ↦ (∑ j : Fin n, ∑ k : Fin n, X j ω * X k ω) / (n : ℝ) := by
    ext ω
    dsimp only [Z]
    rw [div_pow, Real.sq_sqrt hn_pos.le, sq, Finset.sum_mul_sum]
  have hZ_sq : Integrable (fun ω ↦ (Z ω) ^ 2) P := by
    rw [hZ_sq_fun]
    exact (hsum_int Finset.univ (fun j ω ↦ ∑ k : Fin n, X j ω * X k ω)
      fun j _ ↦ hsum_int Finset.univ (fun k ω ↦ X j ω * X k ω) fun k _ ↦ hprod_int j k).div_const _
  have hν_sq : Integrable (fun y : ℝ ↦ y ^ 2) ν :=
    (integrable_map_measure (g := fun y : ℝ ↦ y ^ 2)
      (continuous_pow 2).aestronglyMeasurable hZ_meas).mpr hZ_sq
  have hν_abs : Integrable (fun y : ℝ ↦ |y|) ν := by
    refine ((integrable_const (1 : ℝ)).add hν_sq).mono'
      continuous_abs.aestronglyMeasurable (Filter.Eventually.of_forall fun y ↦ ?_)
    rw [Real.norm_eq_abs, abs_abs]
    change |y| ≤ 1 + y ^ 2
    nlinarith [sq_abs y, sq_nonneg (|y| - 1)]
  have hν_mean : ∫ y : ℝ, y ∂ν = 0 := by
    rw [integral_map (f := fun y : ℝ ↦ y) hZ_meas aestronglyMeasurable_id]
    dsimp only [Z]
    rw [integral_div, hsum_integral Finset.univ X (fun j _ ↦ hX_int j)]
    simp [hX_mean]
  have hν_var : ∫ y : ℝ, y ^ 2 ∂ν = 1 := by
    rw [integral_map (f := fun y : ℝ ↦ y ^ 2) hZ_meas (continuous_pow 2).aestronglyMeasurable,
      hZ_sq_fun, integral_div]
    rw [hsum_integral Finset.univ (fun j ω ↦ ∑ k : Fin n, X j ω * X k ω)
      fun j _ ↦ hsum_int Finset.univ (fun k ω ↦ X j ω * X k ω) fun k _ ↦ hprod_int j k]
    have hinner : ∀ j : Fin n, (∑ k : Fin n, ∫ ω, X j ω * X k ω ∂P) = 1 := by
      intro j
      rw [Finset.sum_eq_single j]
      · simpa only [sq] using hX_var j
      · intro k _ hkj
        have hind_jk : IndepFun (X j) (X k) P := hX_ind.indepFun hkj.symm
        have hmul := hind_jk.integral_fun_mul_eq_mul_integral
          (hX_meas j).aestronglyMeasurable (hX_meas k).aestronglyMeasurable
        rw [hmul, hX_mean j, zero_mul]
      · intro hj; exact absurd (Finset.mem_univ j) hj
    have hsum_eq : (∑ j : Fin n, ∫ ω, ∑ k : Fin n, X j ω * X k ω ∂P) = (n : ℝ) := by
      calc ∑ j : Fin n, ∫ ω, ∑ k : Fin n, X j ω * X k ω ∂P
          = ∑ j : Fin n, ∑ k : Fin n, ∫ ω, X j ω * X k ω ∂P := by
            refine Finset.sum_congr rfl fun j _ ↦ ?_
            exact hsum_integral Finset.univ (fun k ω ↦ X j ω * X k ω) fun k _ ↦ hprod_int j k
        _ = ∑ _j : Fin n, (1 : ℝ) := Finset.sum_congr rfl fun j _ ↦ hinner j
        _ = (n : ℝ) := by simp
    rw [hsum_eq, div_self hn_pos.ne']
  have hcf : ∀ t : ℝ, charFun ν t = (charFun μ (t / Real.sqrt (n : ℝ))) ^ n :=
    CharFunThirdMoment.charFun_map_stdSum_eq_pow hn hX_meas hX_ind hX_ident
  have hrhs_eq : (4748 / 10000 : ℝ) * ((∫ y : ℝ, |y| ^ 3 ∂μ) / Real.sqrt (n : ℝ)) =
      (4748 / 10000 : ℝ) * (∫ ω, |Y i0 ω| ^ 3 ∂P) / (σ ^ 3 * Real.sqrt (n : ℝ)) := by
    rw [hβ3_eq]; ring
  rw [hcdf_eq, ← hrhs_eq]
  set ε : ℝ := (∫ y : ℝ, |y| ^ 3 ∂μ) / Real.sqrt (n : ℝ)
  set τ : ℝ := ((∫ y : ℝ, |y| ^ 3 ∂μ) + 1) / Real.sqrt (n : ℝ)
  by_cases hε : (114 / 100 : ℝ) ≤ ε
  · exact abs_cdf_sub_cdf_gaussianReal_le_shevtsova_of_eps_ge hν_sq hν_mean hν_var hε x
  · push Not at hε
    by_cases hτ : τ ≤ (3 / 10 : ℝ)
    · simpa only [mul_div_assoc] using
        abs_cdf_sub_cdf_gaussianReal_le_shevtsova_of_tau_le hn hμ_int3 hμ_mean hμ_var hν_abs hcf
          hτ x
    · push Not at hτ
      exact abs_cdf_sub_cdf_gaussianReal_le_shevtsova_of_eps_lt_of_tau_gt hn hμ_int3 hμ_mean hμ_var
        hν_abs hcf hε hτ x

/-- **Shevtsova's sharp i.i.d. Berry–Esseen inequality (Kolmogorov `sSup` form)**: supremum over
`x : ℝ` of `ProbabilityTheory.abs_measureReal_iid_sum_le_sub_cdf_gaussianReal_le_shevtsova`. -/
theorem sSup_abs_measureReal_iid_sum_le_sub_cdf_gaussianReal_le_shevtsova
    {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]
    {n : ℕ} (hn : 1 ≤ n) {Y : Fin n → Ω → ℝ}
    (hind : iIndepFun Y P)
    (hident : ∀ j : Fin n, IdentDistrib (Y j) (Y ⟨0, hn⟩) P P)
    (hmean : ∫ ω, Y ⟨0, hn⟩ ω ∂P = 0)
    (hvar : 0 < ∫ ω, (Y ⟨0, hn⟩ ω) ^ 2 ∂P)
    (hint3 : Integrable (fun ω ↦ |Y ⟨0, hn⟩ ω| ^ 3) P) :
    sSup (Set.range fun x : ℝ ↦
        |P.real {ω | (Real.sqrt (∫ ω', (Y ⟨0, hn⟩ ω') ^ 2 ∂P) * Real.sqrt (n : ℝ))⁻¹ *
          ∑ j : Fin n, Y j ω ≤ x} - cdf (gaussianReal 0 1) x|) ≤
      (4748 / 10000 : ℝ) * (∫ ω, |Y ⟨0, hn⟩ ω| ^ 3 ∂P) /
        ((Real.sqrt (∫ ω, (Y ⟨0, hn⟩ ω) ^ 2 ∂P)) ^ 3 * Real.sqrt (n : ℝ)) :=
  csSup_le (Set.range_nonempty _) <| by
    rintro _ ⟨x, rfl⟩
    exact abs_measureReal_iid_sum_le_sub_cdf_gaussianReal_le_shevtsova
      hn hind hident hmean hvar hint3 x

/-- **Shevtsova's sharp i.i.d. Berry–Esseen inequality (pointwise explicit-`σ` form)**: convenient
specialization of `ProbabilityTheory.abs_measureReal_iid_sum_le_sub_cdf_gaussianReal_le_shevtsova`
given `0 < σ` and `∫ ω, (Y 0 ω) ^ 2 ∂P = σ ^ 2`. -/
theorem abs_measureReal_iid_sum_le_sub_cdf_gaussianReal_le_shevtsova_of_sigma
    {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]
    {n : ℕ} (hn : 1 ≤ n) {Y : Fin n → Ω → ℝ} {σ : ℝ}
    (hind : iIndepFun Y P)
    (hident : ∀ j : Fin n, IdentDistrib (Y j) (Y ⟨0, hn⟩) P P)
    (hmean : ∫ ω, Y ⟨0, hn⟩ ω ∂P = 0)
    (hσ : 0 < σ) (hvar : ∫ ω, (Y ⟨0, hn⟩ ω) ^ 2 ∂P = σ ^ 2)
    (hint3 : Integrable (fun ω ↦ |Y ⟨0, hn⟩ ω| ^ 3) P) (x : ℝ) :
    |P.real {ω | (σ * Real.sqrt (n : ℝ))⁻¹ *
        ∑ j : Fin n, Y j ω ≤ x} - cdf (gaussianReal 0 1) x| ≤
      (4748 / 10000 : ℝ) * (∫ ω, |Y ⟨0, hn⟩ ω| ^ 3 ∂P) /
        (σ ^ 3 * Real.sqrt (n : ℝ)) := by
  have hvar_pos : 0 < ∫ ω, (Y ⟨0, hn⟩ ω) ^ 2 ∂P := by
    rw [hvar]
    exact sq_pos_of_pos hσ
  have hsqrt : Real.sqrt (∫ ω, (Y ⟨0, hn⟩ ω) ^ 2 ∂P) = σ := by
    rw [hvar, Real.sqrt_sq hσ.le]
  simpa only [hsqrt] using
    abs_measureReal_iid_sum_le_sub_cdf_gaussianReal_le_shevtsova
      hn hind hident hmean hvar_pos hint3 x

/-- **Shevtsova's sharp i.i.d. Berry–Esseen inequality (Kolmogorov `sSup` explicit-`σ` form)**:
supremum over `x : ℝ` given `0 < σ` and `∫ ω, (Y 0 ω) ^ 2 ∂P = σ ^ 2`. -/
theorem sSup_abs_measureReal_iid_sum_le_sub_cdf_gaussianReal_le_shevtsova_of_sigma
    {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]
    {n : ℕ} (hn : 1 ≤ n) {Y : Fin n → Ω → ℝ} {σ : ℝ}
    (hind : iIndepFun Y P)
    (hident : ∀ j : Fin n, IdentDistrib (Y j) (Y ⟨0, hn⟩) P P)
    (hmean : ∫ ω, Y ⟨0, hn⟩ ω ∂P = 0)
    (hσ : 0 < σ) (hvar : ∫ ω, (Y ⟨0, hn⟩ ω) ^ 2 ∂P = σ ^ 2)
    (hint3 : Integrable (fun ω ↦ |Y ⟨0, hn⟩ ω| ^ 3) P) :
    sSup (Set.range fun x : ℝ ↦
        |P.real {ω | (σ * Real.sqrt (n : ℝ))⁻¹ *
          ∑ j : Fin n, Y j ω ≤ x} - cdf (gaussianReal 0 1) x|) ≤
      (4748 / 10000 : ℝ) * (∫ ω, |Y ⟨0, hn⟩ ω| ^ 3 ∂P) /
        (σ ^ 3 * Real.sqrt (n : ℝ)) :=
  csSup_le (Set.range_nonempty _) <| by
    rintro _ ⟨x, rfl⟩
    exact abs_measureReal_iid_sum_le_sub_cdf_gaussianReal_le_shevtsova_of_sigma
      hn hind hident hmean hσ hvar hint3 x

end ProbabilityTheory
