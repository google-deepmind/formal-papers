/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The PaperLib contributors
-/
module

public import Mathlib.MeasureTheory.Measure.Haar.InnerProductSpace
public import PaperLib.MeasureTheory.Integral.PeriodicCube
public import TauCeti.MeasureTheory.OptimalTransport.Wasserstein.Basic
public import TauCeti.Probability.Process.EmpiricalMeasure

import Mathlib.MeasureTheory.Integral.Pi
import PaperLib.MeasureTheory.OptimalTransport.EuclideanDyadicRate.Defs

/-!
# Euclidean Empirical $W_1$ Lower Bounds

This module establishes (under standard Lean axioms) two quantitative lower bounds for the
empirical $1$-Wasserstein distance in `EuclideanSpace ℝ (Fin d)`: a deterministic $n^{-1/d}$
lower bound for the uniform Lebesgue probability measure on the unit hypercube `[0, 1]^d`, and a
probabilistic $1 / (4\sqrt{n})$ lower bound for the symmetric two-point distribution on
`{0, e₀}`.

## Main definitions

- `MeasureTheory.unifUnitCubeMeasure`: uniform Lebesgue probability measure on `unitCubeIcc d`.
- `MeasureTheory.unitVecZero`: first standard coordinate basis vector `e₀` in
  `EuclideanSpace ℝ (Fin d)` (`0` when `d = 0`).
- `MeasureTheory.halfDiracOriginUnitVec`: symmetric two-point probability measure
  `(1 / 2) δ₀ + (1 / 2) δ_{e₀}` on `EuclideanSpace ℝ (Fin d)`.

## Main results

- `MeasureTheory.hasFiniteMoment_unifUnitCubeMeasure`,
  `MeasureTheory.one_div_eight_rpow_le_wassersteinEDist_unifUnitCubeMeasure`: finite moments of
  every order and deterministic $n^{-1/d}$ empirical $W_1$ lower bound on `[0, 1]^d`.
- `MeasureTheory.hasFiniteMoment_halfDiracOriginUnitVec`,
  `MeasureTheory.measureReal_halfDiracOriginUnitVec_wassersteinEDist_ge`: finite moments of every
  order and probabilistic $1 / (4\sqrt{n})$ empirical $W_1$ lower bound on `{0, e₀}`.

## References

- N. Fournier and A. Guillin, *On the rate of convergence in Wasserstein distance of the empirical
  measure*, Probab. Theory Relat. Fields (2014), doi:10.1007/s00440-014-0583-7.
- J. Weed and F. Bach, *Sharp asymptotic and finite-sample rates of convergence of empirical
  measures in Wasserstein distance*, Bernoulli **25** (2019), doi:10.3150/18-bej1065.
* Benjamin Bobbia, Matthias Picard, *Active Learning for Regression based on Wasserstein
  distance and GroupSort Neural Networks*, arXiv:2403.15108 (2024) (source licensed under CC0
  1.0).
-/

public section
noncomputable section

open Set
open scoped ENNReal

namespace MeasureTheory

/-! ### 1. Lower-bound witnesses -/

section LowerBounds

private lemma volume_euclideanBox {d : ℕ} (a b : Fin d → ℝ) :
    (volume : Measure (EuclideanSpace ℝ (Fin d))) {x | ∀ j, x j ∈ Set.Icc (a j) (b j)} =
      ∏ j : Fin d, ENNReal.ofReal (b j - a j) := by
  let rect : Set (Fin d → ℝ) := Set.univ.pi fun j ↦ Set.Icc (a j) (b j)
  have hpre : (MeasurableEquiv.toLp 2 (Fin d → ℝ)).symm ⁻¹' rect =
      {x : EuclideanSpace ℝ (Fin d) | ∀ j, x j ∈ Set.Icc (a j) (b j)} := by
    ext x; simp [rect, Pi.le_def, forall_and]
  rw [← hpre, (EuclideanSpace.volume_preserving_symm_measurableEquiv_toLp (Fin d)).measure_preimage
    (MeasurableSet.univ_pi fun _ ↦ measurableSet_Icc).nullMeasurableSet]
  change (Measure.pi fun _ : Fin d ↦ (volume : Measure ℝ)) rect = _; rw [Measure.pi_pi]
  simp [Real.volume_Icc]

/-- Uniform Lebesgue probability measure on `MeasureTheory.unitCubeIcc d` (`[0, 1]^d`) in
`EuclideanSpace ℝ (Fin d)`. -/
def unifUnitCubeMeasure (d : ℕ) : Measure (EuclideanSpace ℝ (Fin d)) :=
  (volume : Measure (EuclideanSpace ℝ (Fin d))).restrict (unitCubeIcc d)

/-- Definitional equation for `MeasureTheory.unifUnitCubeMeasure`. -/
theorem unifUnitCubeMeasure_def (d : ℕ) : unifUnitCubeMeasure d =
    (volume : Measure (EuclideanSpace ℝ (Fin d))).restrict (unitCubeIcc d) := by rfl

/-- `MeasureTheory.unifUnitCubeMeasure d` is a Borel probability measure. -/
instance instIsProbabilityMeasureUnifUnitCubeMeasure (d : ℕ) :
    IsProbabilityMeasure (unifUnitCubeMeasure d) :=
  unifUnitCubeMeasure_def d ▸ instIsProbabilityMeasureRestrictUnitCubeIcc d

/-- `MeasureTheory.unifUnitCubeMeasure d` has finite `p`-moment for every `p : ℝ≥0∞`. -/
theorem hasFiniteMoment_unifUnitCubeMeasure (d : ℕ) (p : ℝ≥0∞) :
    TauCeti.HasFiniteMoment p (unifUnitCubeMeasure d) := by
  refine TauCeti.hasFiniteMoment_of_ae_mem_of_isBounded 0 (isCompact_unitCubeIcc d).isBounded ?_
  rw [ae_iff]; change (unifUnitCubeMeasure d) (unitCubeIcc d)ᶜ = 0
  rw [prob_compl_eq_zero_iff (measurableSet_unitCubeIcc d), unifUnitCubeMeasure_def,
    Measure.restrict_apply (measurableSet_unitCubeIcc d), inter_self, volume_unitCubeIcc]

/-- **Deterministic `n ^ (-1/d)` lower bound on `[0, 1]^d`.** -/
theorem one_div_eight_rpow_le_wassersteinEDist_unifUnitCubeMeasure {d n : ℕ} (hd : 1 ≤ d)
    [NeZero n] (x : Fin n → EuclideanSpace ℝ (Fin d)) :
    (1 / 8 : ℝ) * (n : ℝ) ^ (-(1 / (d : ℝ))) ≤ (TauCeti.wassersteinEDist 1 (unifUnitCubeMeasure d)
      (TauCeti.Probability.empiricalMeasureOfFintype x :
        Measure (EuclideanSpace ℝ (Fin d)))).toReal := by
  have hn_pos : (0 : ℝ) < n := Nat.cast_pos.2 (Nat.pos_of_ne_zero (NeZero.ne n))
  let s : ℝ := (1 / 4 : ℝ) * (n : ℝ) ^ (-(1 / (d : ℝ))); have hs_pos : 0 < s := by positivity
  -- Step 1: Define the 1-Lipschitz distance-truncated Kantorovich test function `φ`.
  let φ : EuclideanSpace ℝ (Fin d) → ℝ :=
    fun y ↦ min s (Finset.univ.inf' Finset.univ_nonempty fun i : Fin n ↦ dist y (x i))
  have hφ_lip : LipschitzWith 1 φ := LipschitzWith.of_le_add fun y z ↦ by
    dsimp only [φ]; rw [← min_add_add_right]
    refine min_le_min (le_add_of_nonneg_right dist_nonneg) ?_
    rw [← sub_le_iff_le_add, Finset.le_inf'_iff]; intro i _
    linarith [Finset.inf'_le (fun k : Fin n ↦ dist y (x k)) (Finset.mem_univ i),
      dist_triangle y z (x i)]
  have hφ_nn : ∀ y, 0 ≤ φ y :=
    fun y ↦ le_min hs_pos.le ((Finset.le_inf'_iff Finset.univ_nonempty _).2 fun _ _ ↦ dist_nonneg)
  have hφ_int : ∀ (ρ : Measure (EuclideanSpace ℝ (Fin d))) [IsFiniteMeasure ρ],
      Integrable φ ρ := fun ρ _ ↦ (integrable_const s).mono'
    hφ_lip.continuous.aestronglyMeasurable
    (ae_of_all _ fun y ↦ by rw [Real.norm_of_nonneg (hφ_nn y)]; exact min_le_left _ _)
  have hint_emp : ∫ y, φ y ∂(TauCeti.Probability.empiricalMeasureOfFintype x :
      Measure (EuclideanSpace ℝ (Fin d))) = 0 := by
    have hzero : ∀ j : Fin n, φ (x j) = 0 := fun j ↦ le_antisymm ((min_le_right _ _).trans
      ((Finset.inf'_le (fun i : Fin n ↦ dist (x j) (x i)) (Finset.mem_univ j)).trans_eq
        (dist_self _))) (hφ_nn (x j))
    rw [TauCeti.Probability.integral_empiricalMeasureOfFintype hφ_lip.continuous.stronglyMeasurable]
    simp [hzero]
  -- Step 2: Bound the hypercube volume covered by the union of `s`-balls around sample points.
  let B_union : Set (EuclideanSpace ℝ (Fin d)) := ⋃ i : Fin n, Metric.ball (x i) s
  have hB_meas : MeasurableSet B_union := MeasurableSet.iUnion fun _ ↦ measurableSet_ball
  have hball_vol : ∀ i : Fin n, (volume : Measure (EuclideanSpace ℝ (Fin d))) (Metric.ball (x i) s)
      ≤ ENNReal.ofReal (1 / (2 * (n : ℝ))) := fun i ↦ by
    have hsub : Metric.ball (x i) s ⊆ {y | ∀ j : Fin d, y j ∈ Set.Icc (x i j - s) (x i j + s)} :=
      fun y hy j ↦ by
        have hdist : |y j - x i j| ≤ dist y (x i) := by
          rw [dist_eq_norm]; simpa only [Real.norm_eq_abs, PiLp.sub_apply] using
            PiLp.norm_apply_le (y - x i) j
        have hab := abs_le.1 (hdist.trans_lt (Metric.mem_ball.1 hy)).le
        exact ⟨by linarith, by linarith⟩
    refine (measure_mono hsub).trans ?_; rw [volume_euclideanBox]
    simp_rw [show ∀ j : Fin d, x i j + s - (x i j - s) = 2 * s by intro; ring]
    rw [Finset.prod_const, Finset.card_univ, Fintype.card_fin, ← ENNReal.ofReal_pow (by positivity)]
    refine ENNReal.ofReal_le_ofReal ?_
    have hexp : -(1 / (d : ℝ)) * (d : ℝ) = -1 := by
      field_simp [Nat.cast_ne_zero.2 (by omega : d ≠ 0)]
    rw [show 2 * s = (1 / 2 : ℝ) * (n : ℝ) ^ (-(1 / (d : ℝ))) by dsimp only [s]; ring, mul_pow,
      ← Real.rpow_natCast ((n : ℝ) ^ (-(1 / (d : ℝ)))) d, ← Real.rpow_mul hn_pos.le, hexp,
      Real.rpow_neg_one]
    have hpow_half : (1 / 2 : ℝ) ^ d ≤ 1 / 2 := by
      simpa only [pow_one] using
        pow_le_pow_of_le_one (by norm_num) (by norm_num : (1 / 2 : ℝ) ≤ 1) hd
    exact (mul_le_mul_of_nonneg_right hpow_half (by positivity)).trans_eq (by ring)
  have hB_vol : unifUnitCubeMeasure d B_union ≤ ENNReal.ofReal (1 / 2) := by
    refine ((by rw [unifUnitCubeMeasure_def]; exact Measure.restrict_le_self _ :
      unifUnitCubeMeasure d B_union ≤ volume B_union).trans (measure_iUnion_fintype_le _ _)).trans
      ((Finset.sum_le_sum fun i _ ↦ hball_vol i).trans_eq ?_)
    rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul,
      ← ENNReal.ofReal_natCast n, ← ENNReal.ofReal_mul hn_pos.le]; congr 1; field_simp
  -- Step 3: Lower-bound `∫ φ ∂(unifUnitCubeMeasure d)` on the complement `B_unionᶜ`.
  have hU_mass : (1 / 2 : ℝ) ≤ (unifUnitCubeMeasure d).real B_unionᶜ := by
    have hBr : (unifUnitCubeMeasure d).real B_union ≤ 1 / 2 := by
      rw [Measure.real_def]; exact ENNReal.toReal_le_of_le_ofReal (by norm_num) hB_vol
    linarith [show (unifUnitCubeMeasure d).real B_unionᶜ + (unifUnitCubeMeasure d).real B_union = 1
      by rw [add_comm, measureReal_add_measureReal_compl hB_meas, probReal_univ]]
  have hφ_on_U : ∀ y ∈ B_unionᶜ, φ y = s := fun y hy ↦ min_eq_left ((Finset.le_inf'_iff
    Finset.univ_nonempty _).2 fun i _ ↦ by
      by_contra hlt; exact hy (mem_iUnion.2 ⟨i, Metric.mem_ball.2 (not_le.1 hlt)⟩))
  have hint_unif : (1 / 8 : ℝ) * (n : ℝ) ^ (-(1 / (d : ℝ))) ≤
      ∫ y, φ y ∂(unifUnitCubeMeasure d) := by
    refine (show (1 / 8 : ℝ) * (n : ℝ) ^ (-(1 / (d : ℝ))) = s * (1 / 2) by
      dsimp only [s]; ring).trans_le ((mul_le_mul_of_nonneg_left hU_mass hs_pos.le).trans ?_)
    rw [← mul_comm ((unifUnitCubeMeasure d).real B_unionᶜ) s, ← smul_eq_mul, ← setIntegral_const,
      ← setIntegral_congr_fun hB_meas.compl hφ_on_U]
    exact setIntegral_le_integral (hφ_int _) (ae_of_all _ hφ_nn)
  -- Step 4: Conclude by weak Kantorovich--Rubinstein duality.
  have hweak := TauCeti.ofReal_integral_sub_integral_le_wassersteinEDist_one
    (μ := unifUnitCubeMeasure d) (ν := (TauCeti.Probability.empiricalMeasureOfFintype x :
      Measure (EuclideanSpace ℝ (Fin d)))) hφ_lip (hφ_int _) (hφ_int _)
  rw [hint_emp, sub_zero] at hweak
  obtain ⟨finS, hfinS⟩ := TauCeti.Probability.exists_finset_ae_mem_empiricalMeasureOfFintype x
  have hne_top := (TauCeti.hasFiniteMoment_iff_wassersteinEDist_ne_top_of_hasFiniteMoment
    measurable_edist (hasFiniteMoment_unifUnitCubeMeasure d 1)).1
    (TauCeti.hasFiniteMoment_of_ae_mem_finset (0 : EuclideanSpace ℝ (Fin d)) hfinS)
  exact hint_unif.trans ((ENNReal.toReal_ofReal (integral_nonneg hφ_nn)).symm.trans_le
    (ENNReal.toReal_mono hne_top hweak))

/-- First standard coordinate basis vector `e₀` in `EuclideanSpace ℝ (Fin d)` (`0` when `d = 0`). -/
def unitVecZero (d : ℕ) : EuclideanSpace ℝ (Fin d) :=
  if h : 1 ≤ d then EuclideanSpace.single ⟨0, h⟩ (1 : ℝ) else 0

/-- Definitional equation for `MeasureTheory.unitVecZero`. -/
theorem unitVecZero_def (d : ℕ) :
    unitVecZero d = if h : 1 ≤ d then EuclideanSpace.single ⟨0, h⟩ (1 : ℝ) else 0 := by rfl

/-- For `1 ≤ d`, the `0`-th coordinate of `MeasureTheory.unitVecZero d` equals `1`. -/
@[simp] theorem unitVecZero_apply_zero {d : ℕ} (hd : 1 ≤ d) : unitVecZero d ⟨0, hd⟩ = 1 := by
  simp [unitVecZero_def, hd]

/-- Symmetric two-point probability measure `(1 / 2) δ_0 + (1 / 2) δ_{e₀}` on
`EuclideanSpace ℝ (Fin d)`. -/
def halfDiracOriginUnitVec (d : ℕ) : Measure (EuclideanSpace ℝ (Fin d)) :=
  (2 : ℝ≥0∞)⁻¹ • Measure.dirac 0 + (2 : ℝ≥0∞)⁻¹ • Measure.dirac (unitVecZero d)

/-- Definitional equation for `MeasureTheory.halfDiracOriginUnitVec`. -/
theorem halfDiracOriginUnitVec_def (d : ℕ) : halfDiracOriginUnitVec d =
    (2 : ℝ≥0∞)⁻¹ • Measure.dirac 0 + (2 : ℝ≥0∞)⁻¹ • Measure.dirac (unitVecZero d) := by rfl

/-- `MeasureTheory.halfDiracOriginUnitVec d` is a Borel probability measure. -/
instance instIsProbabilityMeasureHalfDiracOriginUnitVec (d : ℕ) :
    IsProbabilityMeasure (halfDiracOriginUnitVec d) := by
  refine ⟨?_⟩; rw [halfDiracOriginUnitVec_def]
  simp only [FunLike.coe_add, FunLike.coe_smul, Pi.add_apply, Pi.smul_apply, measure_univ,
    smul_eq_mul, mul_one]; simpa only [one_div] using ENNReal.add_halves (1 : ℝ≥0∞)

/-- `MeasureTheory.halfDiracOriginUnitVec d` has finite `p`-moment for every `p : ℝ≥0∞`. -/
theorem hasFiniteMoment_halfDiracOriginUnitVec (d : ℕ) (p : ℝ≥0∞) :
    TauCeti.HasFiniteMoment p (halfDiracOriginUnitVec d) := by
  rw [halfDiracOriginUnitVec_def]
  have hfin : IsFiniteMeasure ((2 : ℝ≥0∞)⁻¹ • Measure.dirac (unitVecZero d)) :=
    Measure.smul_finite _ (by simp)
  exact ((TauCeti.hasFiniteMoment_dirac p (0 : EuclideanSpace ℝ (Fin d))).smul_measure
    (by simp)).add_measure ((TauCeti.hasFiniteMoment_dirac p (unitVecZero d)).smul_measure
    (by simp))

private lemma integral_halfDiracOriginUnitVec (d : ℕ) (f : EuclideanSpace ℝ (Fin d) → ℝ) :
    ∫ y, f y ∂(halfDiracOriginUnitVec d) = (1 / 2 : ℝ) * f 0 + (1 / 2 : ℝ) * f (unitVecZero d) := by
  rw [halfDiracOriginUnitVec_def, integral_add_measure ((integrable_dirac (by simp)).smul_measure
    (by simp)) ((integrable_dirac (by simp)).smul_measure (by simp)), integral_smul_measure,
    integral_smul_measure, integral_dirac, integral_dirac, smul_eq_mul, smul_eq_mul]
  simp [ENNReal.toReal_inv, one_div]

private lemma integrable_halfDiracOriginUnitVec (d : ℕ) (f : EuclideanSpace ℝ (Fin d) → ℝ) :
    Integrable f (halfDiracOriginUnitVec d) := by
  rw [halfDiracOriginUnitVec_def]
  exact ((integrable_dirac (by simp)).smul_measure (by simp)).add_measure
    ((integrable_dirac (by simp)).smul_measure (by simp))

private lemma integral_pi_mul_four_halfDirac {d n : ℕ} (hd : 1 ≤ d) (a b c u : Fin n) :
    ∫ x : Fin n → EuclideanSpace ℝ (Fin d), ((1 / 2 : ℝ) - x a ⟨0, hd⟩) *
      ((1 / 2 : ℝ) - x b ⟨0, hd⟩) * ((1 / 2 : ℝ) - x c ⟨0, hd⟩) * ((1 / 2 : ℝ) - x u ⟨0, hd⟩)
      ∂(Measure.pi fun _ : Fin n ↦ halfDiracOriginUnitVec d) ≤
      (if a = b ∧ c = u then (1 / 16 : ℝ) else 0) + (if a = c ∧ b = u then (1 / 16 : ℝ) else 0) +
        (if a = u ∧ b = c then (1 / 16 : ℝ) else 0) := by
  classical
  let ν := halfDiracOriginUnitVec d; let P := Measure.pi fun _ : Fin n ↦ ν
  let g : EuclideanSpace ℝ (Fin d) → ℝ := fun y ↦ (1 / 2 : ℝ) - y ⟨0, hd⟩
  let φ : Fin n → EuclideanSpace ℝ (Fin d) → ℝ := fun i y ↦ (if i = a then g y else 1) *
    (if i = b then g y else 1) * (if i = c then g y else 1) * (if i = u then g y else 1)
  have hprod : ∀ x : Fin n → EuclideanSpace ℝ (Fin d),
      g (x a) * g (x b) * g (x c) * g (x u) = ∏ i : Fin n, φ i (x i) := fun x ↦ by
    simp only [φ, Finset.prod_mul_distrib, Finset.prod_ite_eq', Finset.mem_univ, ↓reduceIte]
  have hintφ : Integrable (fun x : Fin n → EuclideanSpace ℝ (Fin d) ↦ ∏ i : Fin n, φ i (x i)) P :=
    Integrable.fintype_prod (f := φ) fun i ↦ integrable_halfDiracOriginUnitVec d _
  change ∫ x, g (x a) * g (x b) * g (x c) * g (x u) ∂P ≤ _
  by_cases hpair : (a = b ∧ c = u) ∨ (a = c ∧ b = u) ∨ (a = u ∧ b = c)
  · have hle : ∫ x, g (x a) * g (x b) * g (x c) * g (x u) ∂P ≤
        ∫ x, |g (x a) * g (x b) * g (x c) * g (x u)| ∂P :=
      integral_mono (by simpa only [hprod] using hintφ)
        (by simpa only [hprod] using hintφ.abs) fun _ ↦ le_abs_self _
    have habs_int : ∫ x, |g (x a) * g (x b) * g (x c) * g (x u)| ∂P = (1 / 16 : ℝ) := by
      simp_rw [hprod, Finset.abs_prod]
      rw [integral_fintype_prod_eq_prod (fun i y ↦ |φ i y|)]
      have h_each : ∀ i : Fin n, ∫ y, |φ i y| ∂ν = (if i = a then (1 / 2 : ℝ) else 1) *
          (if i = b then 1 / 2 else 1) * (if i = c then 1 / 2 else 1) *
            (if i = u then 1 / 2 else 1) := fun i ↦ by
        rw [integral_halfDiracOriginUnitVec]
        simp only [φ, abs_mul, apply_ite abs, g, PiLp.zero_apply, sub_zero,
          unitVecZero_apply_zero hd]
        split_ifs <;> norm_num
      simp only [h_each, Finset.prod_mul_distrib, Finset.prod_ite_eq', Finset.mem_univ, ↓reduceIte]
      norm_num
    refine hle.trans (habs_int.le.trans ?_)
    rcases hpair with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;> simp <;> split_ifs <;> norm_num
  · have h_eq : ∫ x, g (x a) * g (x b) * g (x c) * g (x u) ∂P = ∏ i : Fin n, ∫ y, φ i y ∂ν := by
      simp_rw [hprod]; exact integral_fintype_prod_eq_prod φ
    have hsing : ∃ t : Fin n, (t = a ∧ t ≠ b ∧ t ≠ c ∧ t ≠ u) ∨ (t = b ∧ t ≠ a ∧ t ≠ c ∧ t ≠ u)
        ∨ (t = c ∧ t ≠ a ∧ t ≠ b ∧ t ≠ u) ∨ (t = u ∧ t ≠ a ∧ t ≠ b ∧ t ≠ c) := by
      by_cases ha : a ≠ b ∧ a ≠ c ∧ a ≠ u; · exact ⟨a, Or.inl ⟨rfl, ha⟩⟩
      by_cases hb : b ≠ a ∧ b ≠ c ∧ b ≠ u; · exact ⟨b, Or.inr (Or.inl ⟨rfl, hb⟩)⟩
      by_cases hc : c ≠ a ∧ c ≠ b ∧ c ≠ u; · exact ⟨c, Or.inr (Or.inr (Or.inl ⟨rfl, hc⟩))⟩
      exact ⟨u, Or.inr (Or.inr (Or.inr ⟨rfl,
        fun h ↦ by by_cases hab : a = b <;> by_cases hbc : b = c <;> simp_all [eq_comm],
        fun h ↦ by by_cases hab : a = b <;> by_cases hac : a = c <;> simp_all [eq_comm],
        fun h ↦ by by_cases hab : a = b <;> by_cases hac : a = c <;> simp_all [eq_comm]⟩))⟩
    obtain ⟨t, ht⟩ := hsing
    have hφt : ∫ y, φ t y ∂ν = 0 := by
      rcases ht with ⟨rfl, h1, h2, h3⟩ | ⟨rfl, h1, h2, h3⟩ | ⟨rfl, h1, h2, h3⟩ |
          ⟨rfl, h1, h2, h3⟩ <;>
        · simp only [φ, h1, h2, h3, ↓reduceIte, mul_one, one_mul]
          rw [integral_halfDiracOriginUnitVec]; simp [g, unitVecZero_apply_zero hd]; norm_num
    rw [h_eq, Finset.prod_eq_zero (Finset.mem_univ t) hφt]; positivity

private noncomputable def halfDiracZ {d n : ℕ} (hd : 1 ≤ d)
    (x : Fin n → EuclideanSpace ℝ (Fin d)) : ℝ :=
  (Real.sqrt n)⁻¹ * ∑ j : Fin n, ((1 / 2 : ℝ) - x j ⟨0, hd⟩)

private lemma halfDiracZ_w1_le {d n : ℕ} (hd : 1 ≤ d) [NeZero n]
    (x : Fin n → EuclideanSpace ℝ (Fin d)) :
    |halfDiracZ hd x| / Real.sqrt n ≤ (TauCeti.wassersteinEDist 1 (halfDiracOriginUnitVec d)
      (TauCeti.Probability.empiricalMeasureOfFintype x :
        Measure (EuclideanSpace ℝ (Fin d)))).toReal := by
  let ν := halfDiracOriginUnitVec d; let π₀ : EuclideanSpace ℝ (Fin d) → ℝ := fun y ↦ y ⟨0, hd⟩
  let emp : Measure (EuclideanSpace ℝ (Fin d)) := TauCeti.Probability.empiricalMeasureOfFintype x
  have hn_pos : (0 : ℝ) < n := Nat.cast_pos.2 (Nat.pos_of_ne_zero (NeZero.ne n))
  have hsqrt_pos : 0 < Real.sqrt n := Real.sqrt_pos.2 hn_pos
  have hπ₀_lip : LipschitzWith 1 π₀ := LipschitzWith.of_le_add fun y z ↦ by
    have hc : |y ⟨0, hd⟩ - z ⟨0, hd⟩| ≤ dist y z := by rw [dist_eq_norm]; simpa only
      [Real.norm_eq_abs, PiLp.sub_apply] using PiLp.norm_apply_le (y - z) ⟨0, hd⟩
    linarith [(abs_le.1 hc).2]
  have hν1 : TauCeti.HasFiniteMoment 1 ν := hasFiniteMoment_halfDiracOriginUnitVec d 1
  obtain ⟨finS, hfinS⟩ := TauCeti.Probability.exists_finset_ae_mem_empiricalMeasureOfFintype x
  have hemp1 : TauCeti.HasFiniteMoment 1 emp :=
    TauCeti.hasFiniteMoment_of_ae_mem_finset (0 : EuclideanSpace ℝ (Fin d)) hfinS
  have hne_top := (TauCeti.hasFiniteMoment_iff_wassersteinEDist_ne_top_of_hasFiniteMoment
    measurable_edist hν1).1 hemp1
  have hdiff : ∫ y, π₀ y ∂ν - ∫ y, π₀ y ∂emp = halfDiracZ hd x / Real.sqrt n := by
    rw [show ∫ y, π₀ y ∂ν = 1 / 2 by rw [integral_halfDiracOriginUnitVec]; simp [π₀],
      show ∫ y, π₀ y ∂emp = (n : ℝ)⁻¹ * ∑ j : Fin n, π₀ (x j) by
        rw [TauCeti.Probability.integral_empiricalMeasureOfFintype
          hπ₀_lip.continuous.stronglyMeasurable, Fintype.card_fin, smul_eq_mul]]
    dsimp only [halfDiracZ]
    rw [show ∑ j : Fin n, ((1 / 2 : ℝ) - x j ⟨0, hd⟩) = (n : ℝ) * (1 / 2) - ∑ j : Fin n, π₀ (x j)
      by simp only [π₀, Finset.sum_sub_distrib, Finset.sum_const, Finset.card_fin, nsmul_eq_mul]]
    field_simp [hn_pos.ne', hsqrt_pos.ne']; rw [sq, Real.mul_self_sqrt hn_pos.le, mul_comm]
  have hpos := TauCeti.ofReal_integral_sub_integral_le_wassersteinEDist_one hπ₀_lip
    (hν1.integrable_of_lipschitzWith hπ₀_lip) (hemp1.integrable_of_lipschitzWith hπ₀_lip)
  have hneg := TauCeti.ofReal_integral_sub_integral_le_wassersteinEDist_one hπ₀_lip.neg
    (hν1.integrable_of_lipschitzWith hπ₀_lip).neg (hemp1.integrable_of_lipschitzWith hπ₀_lip).neg
  simp only [Pi.neg_apply, integral_neg] at hneg
  rw [show -∫ y, π₀ y ∂ν - -∫ y, π₀ y ∂emp = -(∫ y, π₀ y ∂ν - ∫ y, π₀ y ∂emp) by ring] at hneg
  have habs : |∫ y, π₀ y ∂ν - ∫ y, π₀ y ∂emp| ≤ (TauCeti.wassersteinEDist 1 ν emp).toReal := by
    rcases le_total 0 (∫ y, π₀ y ∂ν - ∫ y, π₀ y ∂emp) with h0 | h0
    · simpa only [abs_of_nonneg h0, ENNReal.toReal_ofReal h0] using ENNReal.toReal_mono hne_top hpos
    · simpa only [abs_of_nonpos h0, ENNReal.toReal_ofReal (neg_nonneg.2 h0)] using
        ENNReal.toReal_mono hne_top hneg
  rwa [hdiff, abs_div, abs_of_pos hsqrt_pos] at habs

/-- **Probabilistic `1 / (4 * √n)` lower bound on `{0, e₀}`.** -/
theorem measureReal_halfDiracOriginUnitVec_wassersteinEDist_ge {d n : ℕ} (hd : 1 ≤ d) [NeZero n] :
    (3 / 16 : ℝ) ≤ (Measure.pi fun _ : Fin n ↦ halfDiracOriginUnitVec d).real
      {x : Fin n → EuclideanSpace ℝ (Fin d) | 1 / (4 * Real.sqrt n) ≤
        (TauCeti.wassersteinEDist 1 (halfDiracOriginUnitVec d)
          (TauCeti.Probability.empiricalMeasureOfFintype x :
            Measure (EuclideanSpace ℝ (Fin d)))).toReal} := by
  classical
  let ν := halfDiracOriginUnitVec d; let P := Measure.pi fun _ : Fin n ↦ ν
  let g : EuclideanSpace ℝ (Fin d) → ℝ := fun y ↦ (1 / 2 : ℝ) - y ⟨0, hd⟩
  let Z : (Fin n → EuclideanSpace ℝ (Fin d)) → ℝ := halfDiracZ hd
  have hn_pos : (0 : ℝ) < n := Nat.cast_pos.2 (Nat.pos_of_ne_zero (NeZero.ne n))
  -- Step 1: Compute the second moment `∫ Z^2 ∂P = 1 / 4`.
  have hprod2_int : ∀ j k : Fin n, Integrable (fun x : Fin n → EuclideanSpace ℝ (Fin d) ↦
      g (x j) * g (x k)) P := fun j k ↦ by
    simp_rw [show ∀ x : Fin n → EuclideanSpace ℝ (Fin d), g (x j) * g (x k) = ∏ i : Fin n,
      (if i = j then g (x i) else 1) * (if i = k then g (x i) else 1) from fun x ↦ by
        simp only [Finset.prod_mul_distrib, Finset.prod_ite_eq', Finset.mem_univ, ↓reduceIte]]
    exact Integrable.fintype_prod (f := fun i y ↦
      (if i = j then g y else 1) * (if i = k then g y else 1))
      fun i ↦ integrable_halfDiracOriginUnitVec d _
  have hZ2_eq : ∀ x, Z x ^ 2 = (n : ℝ)⁻¹ * (∑ j : Fin n, g (x j)) ^ 2 := fun x ↦ by
    dsimp only [Z, halfDiracZ, g]; rw [mul_pow, inv_pow, Real.sq_sqrt hn_pos.le]
  have hZ2_int : Integrable (fun x ↦ Z x ^ 2) P := by
    simp_rw [hZ2_eq, show ∀ x : Fin n → EuclideanSpace ℝ (Fin d), (∑ j : Fin n, g (x j)) ^ 2 =
        ∑ j : Fin n, ∑ k : Fin n, g (x j) * g (x k) from fun x ↦ by
      rw [sq, Finset.sum_mul]; simp only [Finset.mul_sum]]
    exact (integrable_finsetSum _ fun j _ ↦ integrable_finsetSum _ fun k _ ↦
      hprod2_int j k).const_mul _
  have hZ2_exp : ∫ x, Z x ^ 2 ∂P = 1 / 4 := by
    have hm1 : ∫ y, g y ∂ν = 0 := by
      rw [integral_halfDiracOriginUnitVec]; simp [g, unitVecZero_apply_zero hd]; norm_num
    have hm2 : ∫ y, g y ^ 2 ∂ν = 1 / 4 := by
      rw [integral_halfDiracOriginUnitVec]; simp [g, unitVecZero_apply_zero hd]; norm_num
    simp_rw [hZ2_eq]; rw [integral_const_mul, integral_pi_sum_sq_eq ν
      (integrable_halfDiracOriginUnitVec d _) hm1 hprod2_int, Fintype.card_fin, hm2]
    field_simp [hn_pos.ne']
  -- Step 2: Bound the fourth moment `∫ (Z^2)^2 ∂P ≤ 3 / 16` via paired multi-indices.
  have hZ4_eq : ∀ x, (Z x ^ 2) ^ 2 = (n : ℝ)⁻¹ ^ 2 * ∑ a : Fin n, ∑ b : Fin n,
      ∑ c : Fin n, ∑ u : Fin n, g (x a) * g (x b) * g (x c) * g (x u) := fun x ↦ by
    dsimp only [Z, halfDiracZ, g]
    rw [show (((Real.sqrt n)⁻¹ * ∑ j : Fin n, g (x j)) ^ 2) ^ 2 = ((Real.sqrt n)⁻¹ ^ 4) *
        (∑ j : Fin n, g (x j)) ^ 4 by ring, show (Real.sqrt n)⁻¹ ^ 4 = (n : ℝ)⁻¹ ^ 2 by
      rw [show (4 : ℕ) = 2 * 2 by norm_num, pow_mul, inv_pow, Real.sq_sqrt hn_pos.le]]
    congr 1; rw [show (4 : ℕ) = 3 + 1 by norm_num, pow_succ, pow_succ, pow_succ, pow_one,
      Finset.sum_mul, Finset.sum_mul, Finset.sum_mul]; simp_rw [Finset.mul_sum, Finset.sum_mul]
    exact Finset.sum_congr rfl fun a _ ↦ Finset.sum_congr rfl fun b _ ↦
      Finset.sum_congr rfl fun c _ ↦ Finset.sum_congr rfl fun u _ ↦ by ring
  have hprod4_int : ∀ a b c u : Fin n, Integrable (fun x : Fin n → EuclideanSpace ℝ (Fin d) ↦
      g (x a) * g (x b) * g (x c) * g (x u)) P := fun a b c u ↦ by
    simp_rw [show ∀ x : Fin n → EuclideanSpace ℝ (Fin d), g (x a) * g (x b) * g (x c) * g (x u) =
      ∏ i : Fin n, (if i = a then g (x i) else 1) * (if i = b then g (x i) else 1) *
        (if i = c then g (x i) else 1) * (if i = u then g (x i) else 1) from fun x ↦ by
        simp only [Finset.prod_mul_distrib, Finset.prod_ite_eq', Finset.mem_univ, ↓reduceIte]]
    exact Integrable.fintype_prod (f := fun i y ↦ (if i = a then g y else 1) *
      (if i = b then g y else 1) * (if i = c then g y else 1) * (if i = u then g y else 1))
      fun i ↦ integrable_halfDiracOriginUnitVec d _
  have hZ4_int : Integrable (fun x ↦ (Z x ^ 2) ^ 2) P := by
    simp_rw [hZ4_eq]; exact (integrable_finsetSum _ fun a _ ↦ integrable_finsetSum _ fun b _ ↦
      integrable_finsetSum _ fun c _ ↦ integrable_finsetSum _ fun u _ ↦
        hprod4_int a b c u).const_mul _
  have hZ4_exp : ∫ x, (Z x ^ 2) ^ 2 ∂P ≤ 3 / 16 := by
    simp_rw [hZ4_eq]; rw [integral_const_mul, integral_finsetSum _ fun a _ ↦ integrable_finsetSum _
      fun b _ ↦ integrable_finsetSum _ fun c _ ↦ integrable_finsetSum _ fun u _ ↦
        hprod4_int a b c u]
    have hsum_bd : ∑ a : Fin n, ∫ x, ∑ b : Fin n, ∑ c : Fin n, ∑ u : Fin n,
          g (x a) * g (x b) * g (x c) * g (x u) ∂P ≤ 3 * (n : ℝ) ^ 2 / 16 := by
      simp_rw [integral_finsetSum _ (fun b _ ↦ integrable_finsetSum _ fun _ _ ↦
        integrable_finsetSum _ fun _ _ ↦ hprod4_int _ b _ _), integral_finsetSum _ (fun c _ ↦
        integrable_finsetSum _ fun _ _ ↦ hprod4_int _ _ c _),
        integral_finsetSum _ fun u _ ↦ hprod4_int _ _ _ u]
      refine (Finset.sum_le_sum fun a _ ↦ Finset.sum_le_sum fun b _ ↦ Finset.sum_le_sum fun c _ ↦
        Finset.sum_le_sum fun u _ ↦ integral_pi_mul_four_halfDirac hd a b c u).trans_eq ?_
      simp only [Finset.sum_add_distrib, ite_and]; simp [Finset.sum_const, nsmul_eq_mul]; ring
    exact (mul_le_mul_of_nonneg_left hsum_bd (by positivity)).trans_eq (by field_simp [hn_pos.ne'])
  -- Step 3: Apply the Paley--Zygmund Cauchy--Schwarz argument on `A = {x | 1 / 16 ≤ Z x ^ 2}`.
  let A : Set (Fin n → EuclideanSpace ℝ (Fin d)) := {x | (1 / 16 : ℝ) ≤ Z x ^ 2}
  have hA_meas : MeasurableSet A := measurableSet_le measurable_const (((Finset.measurable_sum _
    fun j _ ↦ (measurable_const.sub (PiLp.continuous_apply 2 (fun _ : Fin d ↦ ℝ)
      ⟨0, hd⟩).measurable).comp (measurable_pi_apply j)).const_mul _).pow_const 2)
  have hAc : ∫ x in Aᶜ, Z x ^ 2 ∂P ≤ 1 / 16 := ((setIntegral_mono_on hZ2_int.integrableOn
    (integrableOn_const (hs := measure_ne_top P _)) hA_meas.compl fun x hx ↦
      (not_le.1 hx).le).trans_eq (by rw [setIntegral_const, smul_eq_mul, mul_comm])).trans
    ((mul_le_mul_of_nonneg_left ((measureReal_mono (subset_univ Aᶜ)
      (measure_ne_top P _)).trans_eq probReal_univ) (by norm_num)).trans_eq (mul_one _))
  have hPA : 3 / 16 ≤ P.real A := by
    let indA : (Fin n → EuclideanSpace ℝ (Fin d)) → ℝ := A.indicator 1
    have h1A : Integrable indA P :=
      (integrable_indicator_iff hA_meas).2 (integrableOn_const (hs := measure_ne_top P A))
    have hpt1 : ∀ x, indA x ^ 2 = indA x := fun x ↦ by by_cases hx : x ∈ A <;> simp [indA, hx]
    have hpt2 : ∀ x, indA x * Z x ^ 2 = A.indicator (fun y ↦ Z y ^ 2) x := fun x ↦ by
      by_cases hx : x ∈ A <;> simp [indA, hx]
    have hcs := integral_mul_sq_le_of_integrable P (u := indA) (by simpa only [hpt1] using h1A)
      hZ4_int (by simpa only [hpt2] using hZ2_int.indicator hA_meas)
    simp_rw [hpt1, hpt2, indA, integral_indicator_one hA_meas, integral_indicator hA_meas,
      Measure.real_def] at hcs
    have hcs' : (∫ x in A, Z x ^ 2 ∂P) ^ 2 ≤ P.real A * ∫ x, (Z x ^ 2) ^ 2 ∂P := by
      simpa only [Measure.real_def] using hcs
    linarith [(by nlinarith [integral_add_compl hA_meas hZ2_int, hZ2_exp, hAc] :
      (3 / 16 : ℝ) ^ 2 ≤ (∫ x in A, Z x ^ 2 ∂P) ^ 2).trans (hcs'.trans
      (mul_le_mul_of_nonneg_left hZ4_exp measureReal_nonneg))]
  -- Step 4: Transfer from `A` to the empirical `W_1` lower bound via `halfDiracZ_w1_le`.
  refine hPA.trans (measureReal_mono fun x hx ↦ ?_)
  have h4 : (1 / 4 : ℝ) ≤ |Z x| := (sq_le_sq₀ (by norm_num) (abs_nonneg _)).1
    (by rw [sq_abs]; linarith [show (1 / 16 : ℝ) ≤ Z x ^ 2 from hx])
  exact (show 1 / (4 * Real.sqrt n) ≤ |Z x| / Real.sqrt n by
    rw [show (1 : ℝ) / (4 * Real.sqrt n) = (1 / 4) / Real.sqrt n by ring]
    exact div_le_div_of_nonneg_right h4 (Real.sqrt_pos.2 hn_pos).le).trans (halfDiracZ_w1_le hd x)

end LowerBounds

end MeasureTheory
