module

public import PaperLib.Probability.LevyProcess.InfinitelyDivisible

import Mathlib.Analysis.Real.Pi.Bounds
import Mathlib.MeasureTheory.Measure.CharacteristicFunction.TaylorExpansion
import TauCeti.MeasureTheory.Measure.LevyConvergence

/-!
# Multivariate Lévy–Khintchine Theorem, Decomposition, and Linear Functoriality

Establishes the multivariate Lévy–Khintchine representation theorem and structural decompositions on
$\mathbb{R}^d$ (`EuclideanSpace ℝ (Fin d)`), building on
`PaperLib.Probability.LevyProcess.InfinitelyDivisible`:

1. **Uniqueness and existence of the Lévy triplet** (`levyTriplet_eq_of_levyKhintchineExponent_eq`,
   `existsUnique_levyTriplet_of_isInfinitelyDivisible`,
   `isInfinitelyDivisible_iff_existsUnique_levyTriplet`, `LevyTriplet.ofInfinitelyDivisible`) via
   coordinate-averaging smoothing and the Jordan–von Neumann parallelogram characterization.
2. **Gaussian + pure-jump factorization** (`IsPureJumpInfDiv`,
   `IsInfinitelyDivisible.exists_gaussian_conv_pureJump`, `gaussian_conv_pureJump_unique`).
3. **Linear-map pushforward functoriality** (`LevyTriplet.mapLinear`,
   `levyKhintchineSemigroup_map_linearMap`, `IsInfinitelyDivisible.map_linearMap`,
   `IsPureJumpInfDiv.map_linearMap`).
4. **Non-vacuity and separation witnesses** (`isInfinitelyDivisible_multivariateGaussian`,
   `isInfinitelyDivisible_stdGaussian`, `isPureJumpInfDiv_compoundPoisson`,
   `isPureJumpInfDiv_compoundPoisson_unit`, `not_isInfinitelyDivisible_symmBernoulli`).

## Main declarations

* `ProbabilityTheory.levyTriplet_eq_of_levyKhintchineExponent_eq`,
  `ProbabilityTheory.existsUnique_levyTriplet_of_isInfinitelyDivisible`,
  `ProbabilityTheory.isInfinitelyDivisible_iff_existsUnique_levyTriplet`,
  `ProbabilityTheory.LevyTriplet.ofInfinitelyDivisible`.
* `ProbabilityTheory.IsPureJumpInfDiv`,
  `ProbabilityTheory.IsInfinitelyDivisible.exists_gaussian_conv_pureJump`,
  `ProbabilityTheory.gaussian_conv_pureJump_unique`.
* `ProbabilityTheory.LevyTriplet.mapLinear`, `ProbabilityTheory.levyKhintchineExponent_mapLinear`,
  `ProbabilityTheory.levyKhintchineSemigroup_map_linearMap`,
  `ProbabilityTheory.IsInfinitelyDivisible.map_linearMap`,
  `ProbabilityTheory.IsPureJumpInfDiv.map_linearMap`.
* `ProbabilityTheory.isInfinitelyDivisible_multivariateGaussian`,
  `ProbabilityTheory.isInfinitelyDivisible_stdGaussian`,
  `ProbabilityTheory.isPureJumpInfDiv_compoundPoisson`,
  `ProbabilityTheory.isPureJumpInfDiv_compoundPoisson_unit`,
  `ProbabilityTheory.not_isInfinitelyDivisible_symmBernoulli`.

## References

* Nachi Avraham-Re'em, Emmanuel Roy, *Ergodicity and weak mixing for group-indexed infinitely
  divisible stationary processes*, arXiv:2601.17988 (2026) (source licensed under CC BY 4.0).
-/

@[expose] public section

noncomputable section

open Filter MeasureTheory ProbabilityTheory Set
open scoped ENNReal Matrix NNReal RealInnerProductSpace Topology ComplexConjugate

namespace ProbabilityTheory

private abbrev Euc (d : ℕ) := EuclideanSpace ℝ (Fin d)

/-! ### Shared Euclidean and Fourier helpers -/

section Helpers

variable {d : ℕ}

private lemma euclid_eq_sum_single (u : Euc d) :
    u = ∑ i : Fin d, (u i) • EuclideanSpace.single i (1 : ℝ) := by
  ext k; simp [EuclideanSpace.single, Pi.single_apply]

private lemma integrable_cexp_inner (μ : Measure (Euc d)) [IsFiniteMeasure μ] (u : Euc d) :
    Integrable (fun z : Euc d ↦ Complex.exp ((⟪z, u⟫ : ℂ) * Complex.I)) μ :=
  Integrable.of_bound (by fun_prop) 1 (ae_of_all _ fun _ ↦ by simp [Complex.norm_exp_ofReal_mul_I])

private lemma continuous_levyKhintchineKernel (u : Euc d) :
    Continuous (levyKhintchineKernel u) := by
  rw [show levyKhintchineKernel u = fun z ↦ Complex.exp ((⟪z, u⟫ : ℂ) * Complex.I) - 1 -
      (((⟪z, u⟫ / (1 + ‖z‖ ^ 2) : ℝ) : ℂ) * Complex.I) from funext (levyKhintchineKernel_def u)]
  fun_prop (disch := intro z; exact (by positivity : (0 : ℝ) < 1 + ‖z‖ ^ 2).ne')

private lemma one_sub_cos_eq_cexp (θ : ℝ) : ((1 - Real.cos θ : ℝ) : ℂ) = 1 - (1 / 2 : ℂ) *
    (Complex.exp ((θ : ℂ) * Complex.I) + Complex.exp (-((θ : ℂ) * Complex.I))) := by
  rw [Complex.exp_mul_I, ← neg_mul, Complex.exp_mul_I, Complex.cos_neg, Complex.sin_neg]
  simp only [Complex.ofReal_sub, Complex.ofReal_one, Complex.ofReal_cos]; ring

private lemma isFiniteMeasure_smul_of_ne_top {α : Type*} [MeasurableSpace α]
    {c : ℝ≥0∞} (hc : c ≠ ⊤) (μ : Measure α) [IsFiniteMeasure μ] : IsFiniteMeasure (c • μ) :=
  ⟨by simpa using ENNReal.mul_lt_top hc.lt_top (measure_lt_top μ Set.univ)⟩

private lemma isFiniteMeasure_withDensity_le_two {μ : Measure (Euc d)} [IsFiniteMeasure μ]
    {w : Euc d → ℝ} (hw : ∀ z, w z ≤ 2) :
    IsFiniteMeasure (μ.withDensity fun z ↦ ENNReal.ofReal (w z)) := ⟨by
  rw [withDensity_apply _ MeasurableSet.univ, Measure.restrict_univ]
  exact (lintegral_mono fun z ↦ ENNReal.ofReal_le_ofReal (hw z)).trans_lt
    (by rw [lintegral_const]; exact ENNReal.mul_lt_top ENNReal.ofReal_lt_top (measure_lt_top _ _))⟩

private lemma withDensity_cancel_on {μ : Measure (Euc d)} {w : Euc d → ℝ} (hw : Measurable w)
    {A : Set (Euc d)} (hA : MeasurableSet A) (hpos : ∀ z ∈ A, 0 < w z) :
    ((μ.withDensity fun z ↦ ENNReal.ofReal (w z)).restrict A).withDensity
      (fun z ↦ ENNReal.ofReal (w z)⁻¹) = μ.restrict A := by
  have hm2 : Measurable fun z ↦ ENNReal.ofReal (w z)⁻¹ := hw.inv.ennreal_ofReal
  have hae : ((fun z ↦ ENNReal.ofReal (w z)) * fun z ↦ ENNReal.ofReal (w z)⁻¹) =ᵐ[μ.restrict A]
      1 := ae_restrict_of_forall_mem hA fun z hz ↦ by
    dsimp only [Pi.mul_apply, Pi.one_apply]
    rw [← ENNReal.ofReal_mul (hpos z hz).le, mul_inv_cancel₀ (hpos z hz).ne', ENNReal.ofReal_one]
  rw [restrict_withDensity hA, ← withDensity_mul _ hw.ennreal_ofReal hm2,
    withDensity_congr_ae hae, withDensity_one]


end Helpers

/-! ### Coordinate-averaging smoothing, uniqueness, and existence (Lévy–Khintchine theorem) -/

section LevyKhintchineTheorem

variable {d : ℕ}

private def avgWeight (z : EuclideanSpace ℝ (Fin d)) : ℝ :=
  (1 / (d : ℝ)) * ∑ j : Fin d, (1 - Real.sinc (z j))

private def coordAvgOp (φ : EuclideanSpace ℝ (Fin d) → ℂ) (u : EuclideanSpace ℝ (Fin d)) : ℂ :=
  (1 / (d : ℝ) : ℂ) * ∑ j : Fin d,
    (φ u - (1 / 2 : ℂ) * ∫ t in (-1 : ℝ)..1, φ (u + t • EuclideanSpace.single j (1 : ℝ)))

private def diffOp (v : EuclideanSpace ℝ (Fin d)) (φ : EuclideanSpace ℝ (Fin d) → ℂ)
    (u : EuclideanSpace ℝ (Fin d)) : ℂ :=
  φ u - (1 / 2 : ℂ) * (φ (u + v) + φ (u - v))

private lemma one_sub_cos_eq_two_sin_sq (x : ℝ) : 1 - Real.cos x = 2 * Real.sin (x / 2) ^ 2 := by
  have h := Real.cos_two_mul' (x / 2); rw [show 2 * (x / 2) = x by ring] at h
  nlinarith [Real.sin_sq_add_cos_sq (x / 2)]

private lemma one_sub_cos_le_half_sq (x : ℝ) : 1 - Real.cos x ≤ x ^ 2 / 2 := by
  rw [one_sub_cos_eq_two_sin_sq]
  have := pow_le_pow_left₀ (abs_nonneg _) (Real.abs_sin_le_abs (x := x / 2)) 2
  rw [sq_abs, sq_abs] at this; linarith

private lemma one_sub_cos_inner_le (u z : EuclideanSpace ℝ (Fin d)) :
    1 - Real.cos ⟪z, u⟫ ≤ (2 + ‖u‖ ^ 2) * min (‖z‖ ^ 2) 1 := by
  by_cases hz : ‖z‖ ≤ 1
  · rw [min_eq_left (by nlinarith [norm_nonneg z])]
    have hcs : ⟪z, u⟫ ^ 2 ≤ ‖z‖ ^ 2 * ‖u‖ ^ 2 := by
      rw [← sq_abs ⟪z, u⟫, ← mul_pow]
      exact pow_le_pow_left₀ (abs_nonneg _) (abs_real_inner_le_norm z u) 2
    nlinarith [one_sub_cos_le_half_sq ⟪z, u⟫, sq_nonneg ‖z‖]
  · rw [min_eq_right (by nlinarith [not_le.mp hz]), mul_one]
    nlinarith [Real.neg_one_le_cos ⟪z, u⟫, sq_nonneg ‖u‖]

private lemma one_sub_cos_mul_cexp (u v z : EuclideanSpace ℝ (Fin d)) :
    ((1 - Real.cos ⟪z, v⟫ : ℝ) : ℂ) * Complex.exp ((⟪z, u⟫ : ℂ) * Complex.I) =
      Complex.exp ((⟪z, u⟫ : ℂ) * Complex.I) - (1 / 2 : ℂ) *
        (Complex.exp ((⟪z, u + v⟫ : ℂ) * Complex.I) +
          Complex.exp ((⟪z, u - v⟫ : ℂ) * Complex.I)) := by
  have hp : Complex.exp ((⟪z, u + v⟫ : ℂ) * Complex.I) =
      Complex.exp ((⟪z, u⟫ : ℂ) * Complex.I) * Complex.exp ((⟪z, v⟫ : ℂ) * Complex.I) := by
    rw [inner_add_right, Complex.ofReal_add, add_mul, Complex.exp_add]
  have hm : Complex.exp ((⟪z, u - v⟫ : ℂ) * Complex.I) =
      Complex.exp ((⟪z, u⟫ : ℂ) * Complex.I) * Complex.exp (-((⟪z, v⟫ : ℂ) * Complex.I)) := by
    rw [inner_sub_right, Complex.ofReal_sub, sub_mul, sub_eq_add_neg, Complex.exp_add]
  rw [one_sub_cos_eq_cexp, hp, hm]; ring

private lemma one_sub_sinc_eq_integral (x : ℝ) :
    1 - Real.sinc x = ∫ t in (0 : ℝ)..1, (1 - Real.cos (t * x)) := by
  by_cases hx : x = 0
  · simp [hx]
  · rw [intervalIntegral.integral_sub intervalIntegrable_const
      (Continuous.intervalIntegrable (by fun_prop) _ _), intervalIntegral.integral_const,
      intervalIntegral.integral_comp_mul_right (f := Real.cos) hx, integral_cos,
      Real.sinc_of_ne_zero hx]; simp [div_eq_inv_mul]

private lemma lower_bound_one_sub_sinc (x : ℝ) :
    (1 / 64 : ℝ) * min (1 : ℝ) (x ^ 2) ≤ 1 - Real.sinc x := by
  wlog hx : 0 ≤ x generalizing x
  · simpa only [neg_sq, Real.sinc_neg] using this (-x) (by linarith)
  rcases hx.eq_or_lt with rfl | hpos
  · simp
  by_cases h2 : 2 ≤ x
  · have hinv : Real.sinc x ≤ x⁻¹ := by simpa [abs_of_pos hpos] using Real.sinc_le_inv_abs hpos.ne'
    have hxinv : x⁻¹ ≤ 1 / 2 := by rw [one_div]; exact inv_anti₀ zero_lt_two h2
    rw [min_eq_left (by nlinarith), mul_one]; linarith
  · push Not at h2
    have hsub : (2 / (3 * Real.pi ^ 2)) * x ^ 2 ≤ ∫ t in (0 : ℝ)..1, (1 - Real.cos (t * x)) := by
      rw [show (2 / (3 * Real.pi ^ 2)) * x ^ 2 =
          ∫ t in (0 : ℝ)..1, (2 * x ^ 2 / Real.pi ^ 2) * t ^ 2 by
        rw [intervalIntegral.integral_const_mul, integral_pow]; norm_num; ring]
      refine intervalIntegral.integral_mono_on zero_le_one
        (Continuous.intervalIntegrable (by fun_prop) _ _)
        (Continuous.intervalIntegrable (by fun_prop) _ _) fun t ht ↦ ?_
      rw [one_sub_cos_eq_two_sin_sq]
      have hlow : (t * x / Real.pi) ≤ Real.sin (t * x / 2) := by
        simpa [div_eq_mul_inv, mul_comm, mul_left_comm, mul_assoc] using
          Real.mul_le_sin (x := t * x / 2) (by nlinarith [ht.1])
            (by nlinarith [ht.2, Real.pi_gt_three])
      have hsq := pow_le_pow_left₀ (by have := ht.1; positivity) hlow 2
      have hpi : Real.pi ≠ 0 := Real.pi_pos.ne'
      calc (2 * x ^ 2 / Real.pi ^ 2) * t ^ 2 = 2 * (t * x / Real.pi) ^ 2 := by field_simp [hpi]
        _ ≤ 2 * Real.sin (t * x / 2) ^ 2 := by linarith
    have hfrac : (1 / 64 : ℝ) * x ^ 2 ≤ (2 / (3 * Real.pi ^ 2)) * x ^ 2 := by
      have hpi : 3 * Real.pi ^ 2 ≤ 128 := by nlinarith [Real.pi_pos, Real.pi_lt_four]
      have : (1 / 64 : ℝ) ≤ 2 / (3 * Real.pi ^ 2) := by
        rw [div_le_div_iff₀ (by positivity) (by positivity)]; linarith
      exact mul_le_mul_of_nonneg_right this (sq_nonneg x)
    exact (mul_le_mul_of_nonneg_left (min_le_right 1 (x ^ 2)) (by positivity)).trans
      (hfrac.trans (hsub.trans_eq (one_sub_sinc_eq_integral x).symm))

private lemma avgWeight_nonneg (z : EuclideanSpace ℝ (Fin d)) : 0 ≤ avgWeight z :=
  mul_nonneg (by positivity) (Finset.sum_nonneg fun _ _ ↦ sub_nonneg.mpr (Real.sinc_le_one _))

private lemma avgWeight_le_two (z : EuclideanSpace ℝ (Fin d)) : avgWeight z ≤ 2 := by
  unfold avgWeight; by_cases hd : d = 0
  · subst hd; simp
  · have hdpos : (0 : ℝ) < d := Nat.cast_pos.mpr (Nat.pos_of_ne_zero hd)
    exact (mul_le_mul_of_nonneg_left (Finset.sum_le_sum (g := fun _ ↦ (2 : ℝ)) fun j _ ↦ by
      linarith [Real.neg_one_le_sinc (z j)]) (by positivity)).trans_eq (by simp [hdpos.ne'])

private lemma lower_bound_avgWeight (hd : 0 < d) (z : EuclideanSpace ℝ (Fin d)) :
    (1 / (64 * (d : ℝ) ^ 2)) * min (1 : ℝ) (‖z‖ ^ 2) ≤ avgWeight z := by
  unfold avgWeight
  have hdpos : (0 : ℝ) < d := Nat.cast_pos.mpr hd
  have hd1 : (1 : ℝ) ≤ d := by exact_mod_cast hd
  by_cases hz : ‖z‖ ≤ 1
  · rw [min_eq_right (by nlinarith [norm_nonneg z])]
    have hsum : (1 / 64 : ℝ) * ‖z‖ ^ 2 ≤ ∑ j : Fin d, (1 - Real.sinc (z j)) := by
      rw [EuclideanSpace.norm_sq_eq, Finset.mul_sum]
      refine Finset.sum_le_sum fun j _ ↦ ?_
      have hj : (z j) ^ 2 ≤ 1 := by
        have h1 : ‖z j‖ ^ 2 ≤ ‖z‖ ^ 2 := by
          rw [EuclideanSpace.norm_sq_eq]
          exact Finset.single_le_sum (f := fun i : Fin d ↦ ‖z i‖ ^ 2)
            (fun _ _ ↦ sq_nonneg _) (Finset.mem_univ j)
        simp only [Real.norm_eq_abs, sq_abs] at h1; nlinarith [norm_nonneg z]
      simpa [min_eq_right hj, Real.norm_eq_abs, sq_abs] using lower_bound_one_sub_sinc (z j)
    have hcoef : (1 / (64 * (d : ℝ) ^ 2)) ≤ (1 / (d : ℝ)) * (1 / 64) :=
      (one_div_le_one_div_of_le (by positivity) (by nlinarith : 64 * (d : ℝ) ≤ 64 * (d : ℝ) ^ 2)
        ).trans_eq (by ring)
    exact ((mul_le_mul_of_nonneg_right hcoef (sq_nonneg _)).trans_eq (by ring)).trans
      (mul_le_mul_of_nonneg_left hsum (by positivity))
  · rw [min_eq_left (by nlinarith [not_le.mp hz]), mul_one]
    obtain ⟨j₀, hj₀⟩ : ∃ j₀ : Fin d, (1 / (d : ℝ)) ≤ (z j₀) ^ 2 := by
      by_contra hall; push Not at hall
      have hlt : ‖z‖ ^ 2 < 1 := by
        rw [EuclideanSpace.norm_sq_eq]
        exact (Finset.sum_lt_sum_of_nonempty (Finset.univ_nonempty_iff.mpr ⟨⟨0, hd⟩⟩) fun j _ ↦ by
          simpa [Real.norm_eq_abs, sq_abs] using hall j).trans_eq (by simp [hdpos.ne'])
      nlinarith [not_le.mp hz]
    have ht1 : 1 / (64 * (d : ℝ)) ≤ (1 / 64 : ℝ) * min (1 : ℝ) ((z j₀) ^ 2) :=
      (mul_le_mul_of_nonneg_left (le_min (div_le_one_of_le₀ hd1 hdpos.le) hj₀)
        (by positivity)).trans_eq' (by ring)
    have hsum := Finset.single_le_sum (f := fun j : Fin d ↦ 1 - Real.sinc (z j))
      (fun _ _ ↦ sub_nonneg.mpr (Real.sinc_le_one _)) (Finset.mem_univ j₀)
    rw [show 1 / (64 * (d : ℝ) ^ 2) = (1 / (d : ℝ)) * (1 / (64 * (d : ℝ))) by ring]
    exact mul_le_mul_of_nonneg_left
      ((ht1.trans (lower_bound_one_sub_sinc (z j₀))).trans hsum) (by positivity)

private lemma avgWeight_pos_of_ne_zero (hd : 0 < d) {z : EuclideanSpace ℝ (Fin d)} (hz : z ≠ 0) :
    0 < avgWeight z :=
  lt_of_lt_of_le (mul_pos (by positivity)
    (lt_min zero_lt_one (sq_pos_of_pos (norm_pos_iff.mpr hz)))) (lower_bound_avgWeight hd z)

private lemma continuous_avgWeight : Continuous (avgWeight (d := d)) :=
  continuous_const.mul (continuous_finsetSum _ fun j _ ↦
    continuous_const.sub (Real.continuous_sinc.comp (PiLp.continuous_apply 2 _ j)))

private lemma integral_exp_mul_I_one (a : ℝ) :
    ∫ t in (-1 : ℝ)..1, Complex.exp ((t * a : ℝ) * Complex.I) = (2 : ℂ) * (Real.sinc a : ℂ) := by
  by_cases ha : a = 0
  · simp [ha]; ring
  · have h := intervalIntegral.integral_deriv_smul_comp (E := ℂ) (a := -1) (b := 1)
      (f := fun t : ℝ ↦ t * a) (f' := fun _ ↦ a)
      (g := fun x : ℝ ↦ Complex.exp ((x : ℂ) * Complex.I))
      (fun _ _ ↦ hasDerivAt_mul_const a) (by fun_prop) (by fun_prop)
    simp only [Function.comp_apply, Complex.real_smul, intervalIntegral.integral_const_mul,
      neg_mul, one_mul, integral_exp_mul_I_eq_sinc] at h
    exact mul_left_cancel₀ (Complex.ofReal_ne_zero.mpr ha) <| by
      simpa [Complex.ofReal_mul, mul_assoc, mul_left_comm] using h

private lemma charFun_withDensity_avgWeight (μ : Measure (EuclideanSpace ℝ (Fin d)))
    [IsFiniteMeasure μ] (u : EuclideanSpace ℝ (Fin d)) :
    charFun (μ.withDensity fun z ↦ ENNReal.ofReal (avgWeight z)) u = coordAvgOp (charFun μ) u := by
  rw [charFun_apply, integral_withDensity_eq_integral_toReal_smul
    continuous_avgWeight.measurable.ennreal_ofReal (ae_of_all _ fun _ ↦ ENNReal.ofReal_lt_top)]
  simp_rw [ENNReal.toReal_ofReal (avgWeight_nonneg _), Complex.real_smul]
  have : IsFiniteMeasure (volume.restrict (Set.uIoc (-1 : ℝ) 1)) := ⟨by simp⟩
  have hterm : ∀ j : Fin d,
      ∫ z, ((1 - Real.sinc (z j) : ℝ) : ℂ) * Complex.exp ((⟪z, u⟫ : ℂ) * Complex.I) ∂μ =
        charFun μ u - (1 / 2 : ℂ) *
          ∫ t in (-1 : ℝ)..1, charFun μ (u + t • EuclideanSpace.single j (1 : ℝ)) := fun j ↦ by
    have hswap : ∫ t in (-1 : ℝ)..1, charFun μ (u + t • EuclideanSpace.single j (1 : ℝ)) =
        ∫ z, ∫ t in (-1 : ℝ)..1,
          Complex.exp ((⟪z, u + t • EuclideanSpace.single j (1 : ℝ)⟫ : ℂ) * Complex.I) ∂volume
          ∂μ := by
      simp_rw [charFun_apply]
      exact intervalIntegral_integral_swap (Integrable.of_bound (by fun_prop) 1
        (ae_of_all _ fun _ ↦ by simp [Function.uncurry, Complex.norm_exp_ofReal_mul_I]))
    rw [hswap]
    simp_rw [show ∀ z : EuclideanSpace ℝ (Fin d), ∫ t in (-1 : ℝ)..1,
        Complex.exp ((⟪z, u + t • EuclideanSpace.single j (1 : ℝ)⟫ : ℂ) * Complex.I) =
        Complex.exp ((⟪z, u⟫ : ℂ) * Complex.I) * ((2 : ℂ) * (Real.sinc (z j) : ℂ)) from fun z ↦ by
      simp_rw [show ∀ t : ℝ,
          Complex.exp ((⟪z, u + t • EuclideanSpace.single j (1 : ℝ)⟫ : ℂ) * Complex.I) =
            Complex.exp ((⟪z, u⟫ : ℂ) * Complex.I) * Complex.exp (((t * z j : ℝ) : ℂ) * Complex.I)
          from fun t ↦ by
            rw [inner_add_right, real_inner_smul_right, EuclideanSpace.inner_single_right, one_mul,
              starRingEnd_apply, star_trivial, ← Complex.exp_add]; push_cast; ring_nf,
        intervalIntegral.integral_const_mul, integral_exp_mul_I_one]]
    have hint2 : Integrable (fun z : EuclideanSpace ℝ (Fin d) ↦
        Complex.exp ((⟪z, u⟫ : ℂ) * Complex.I) * ((2 : ℂ) * (Real.sinc (z j) : ℂ))) μ :=
      Integrable.of_bound (by fun_prop) 2 (ae_of_all _ fun z ↦ by
        rw [norm_mul, Complex.norm_exp_ofReal_mul_I, one_mul, norm_mul, Complex.norm_ofNat,
          Complex.norm_real, Real.norm_eq_abs]; linarith [Real.abs_sinc_le_one (z j)])
    rw [← integral_const_mul, charFun_apply,
      ← integral_sub (integrable_cexp_inner μ u) (hint2.const_mul _)]
    exact integral_congr_ae (ae_of_all _ fun _ ↦ by push_cast; ring)
  unfold avgWeight coordAvgOp
  simp_rw [Complex.ofReal_mul, Complex.ofReal_div, Complex.ofReal_one, Complex.ofReal_natCast,
    Complex.ofReal_sum, mul_assoc, integral_const_mul]; congr 1; simp_rw [Finset.sum_mul]
  rw [integral_finsetSum _ fun j _ ↦ Integrable.of_bound (by fun_prop) 2 (ae_of_all _ fun z ↦ by
    rw [norm_mul, Complex.norm_real, Real.norm_eq_abs,
      abs_of_nonneg (sub_nonneg.mpr (Real.sinc_le_one _)), Complex.norm_exp_ofReal_mul_I, mul_one]
    linarith [Real.neg_one_le_sinc (z j)])]
  exact Finset.sum_congr rfl fun j _ ↦ hterm j

private lemma charFun_withDensity_one_sub_cos (μ : Measure (EuclideanSpace ℝ (Fin d)))
    [IsFiniteMeasure μ] (v u : EuclideanSpace ℝ (Fin d)) :
    charFun (μ.withDensity fun z ↦ ENNReal.ofReal (1 - Real.cos ⟪z, v⟫)) u =
      diffOp v (charFun μ) u := by
  rw [charFun_apply, integral_withDensity_eq_integral_toReal_smul (by fun_prop)
    (ae_of_all _ fun _ ↦ ENNReal.ofReal_lt_top)]
  simp_rw [ENNReal.toReal_ofReal (sub_nonneg.mpr (Real.cos_le_one _)), Complex.real_smul,
    one_sub_cos_mul_cexp u v]; unfold diffOp; simp_rw [charFun_apply]
  have h2 := integrable_cexp_inner μ (u + v); have h3 := integrable_cexp_inner μ (u - v)
  have h23 : Integrable (fun z ↦ Complex.exp ((⟪z, u + v⟫ : ℂ) * Complex.I) +
      Complex.exp ((⟪z, u - v⟫ : ℂ) * Complex.I)) μ := h2.add h3
  rw [integral_sub (integrable_cexp_inner μ u) (h23.const_mul (1 / 2 : ℂ)),
    integral_const_mul, integral_add h2 h3]

private lemma diffOp_drift_add_jump (b : EuclideanSpace ℝ (Fin d))
    {ν : Measure (EuclideanSpace ℝ (Fin d))} (hν : IsLevyMeasure ν)
    (v u : EuclideanSpace ℝ (Fin d)) :
    diffOp v (fun w ↦ (⟪b, w⟫ : ℂ) * Complex.I + ∫ z, levyKhintchineKernel w z ∂ν) u =
      charFun (ν.withDensity fun z ↦ ENNReal.ofReal (1 - Real.cos ⟪z, v⟫)) u := by
  rw [charFun_apply, integral_withDensity_eq_integral_toReal_smul (by fun_prop)
    (ae_of_all _ fun _ ↦ ENNReal.ofReal_lt_top)]
  simp_rw [ENNReal.toReal_ofReal (sub_nonneg.mpr (Real.cos_le_one _)), Complex.real_smul]
  unfold diffOp
  have h1 := integrable_levyKhintchineKernel hν u
  have h2 := integrable_levyKhintchineKernel hν (u + v)
  have h3 := integrable_levyKhintchineKernel hν (u - v)
  have h23 : Integrable (fun z ↦ levyKhintchineKernel (u + v) z +
      levyKhintchineKernel (u - v) z) ν := h2.add h3
  have hlin : (⟪b, u⟫ : ℂ) * Complex.I -
      (1 / 2 : ℂ) * ((⟪b, u + v⟫ : ℂ) * Complex.I + (⟪b, u - v⟫ : ℂ) * Complex.I) = 0 := by
    rw [inner_add_right, inner_sub_right]; push_cast; ring
  have hsub : (∫ z, levyKhintchineKernel u z ∂ν) -
      (1 / 2 : ℂ) * ((∫ z, levyKhintchineKernel (u + v) z ∂ν) +
        ∫ z, levyKhintchineKernel (u - v) z ∂ν) =
      ∫ z, (levyKhintchineKernel u z - (1 / 2 : ℂ) *
        (levyKhintchineKernel (u + v) z + levyKhintchineKernel (u - v) z)) ∂ν := by
    rw [integral_sub h1 (h23.const_mul (1 / 2 : ℂ)), integral_const_mul, integral_add h2 h3]
  rw [show ((⟪b, u⟫ : ℂ) * Complex.I + ∫ z, levyKhintchineKernel u z ∂ν) -
      (1 / 2 : ℂ) * (((⟪b, u + v⟫ : ℂ) * Complex.I + ∫ z, levyKhintchineKernel (u + v) z ∂ν) +
        ((⟪b, u - v⟫ : ℂ) * Complex.I + ∫ z, levyKhintchineKernel (u - v) z ∂ν)) =
      (∫ z, levyKhintchineKernel u z ∂ν) - (1 / 2 : ℂ) *
        ((∫ z, levyKhintchineKernel (u + v) z ∂ν) + ∫ z, levyKhintchineKernel (u - v) z ∂ν) by
    linear_combination hlin, hsub]
  refine integral_congr_ae (ae_of_all _ fun z ↦ ?_); dsimp only
  rw [one_sub_cos_mul_cexp u v z, levyKhintchineKernel_def, levyKhintchineKernel_def,
    levyKhintchineKernel_def]
  have hmid : ((⟪z, u + v⟫ / (1 + ‖z‖ ^ 2) : ℝ) : ℂ) +
      ((⟪z, u - v⟫ / (1 + ‖z‖ ^ 2) : ℝ) : ℂ) = 2 * ((⟪z, u⟫ / (1 + ‖z‖ ^ 2) : ℝ) : ℂ) := by
    rw [inner_add_right, inner_sub_right]; push_cast; ring
  linear_combination ((1 / 2 : ℂ) * Complex.I) * hmid

/-- **Uniqueness of the Lévy triplet**: two Lévy triplets on $\mathbb{R}^d$ with the same
Lévy–Khintchine characteristic exponent are equal. -/
theorem levyTriplet_eq_of_levyKhintchineExponent_eq {τ₁ τ₂ : LevyTriplet d}
    (h : levyKhintchineExponent τ₁ = levyKhintchineExponent τ₂) : τ₁ = τ₂ := by
  let μv (τ : LevyTriplet d) (v : EuclideanSpace ℝ (Fin d)) :
      Measure (EuclideanSpace ℝ (Fin d)) :=
    ENNReal.ofReal ((1 / 2 : ℝ) * (v.ofLp ⬝ᵥ τ.cov.mulVec v.ofLp)) • Measure.dirac 0 +
      τ.levyMeasure.withDensity fun z ↦ ENNReal.ofReal (1 - Real.cos ⟪z, v⟫)
  have hfin_cos : ∀ (τ : LevyTriplet d) (v : EuclideanSpace ℝ (Fin d)),
      IsFiniteMeasure (τ.levyMeasure.withDensity fun z ↦ ENNReal.ofReal (1 - Real.cos ⟪z, v⟫)) :=
    fun τ v ↦ ⟨by
      rw [withDensity_apply _ MeasurableSet.univ, Measure.restrict_univ]
      calc _ ≤ ∫⁻ z, ENNReal.ofReal ((2 + ‖v‖ ^ 2) * min (‖z‖ ^ 2) 1) ∂τ.levyMeasure :=
              lintegral_mono fun z ↦ ENNReal.ofReal_le_ofReal (one_sub_cos_inner_le v z)
        _ = ENNReal.ofReal (2 + ‖v‖ ^ 2) * ∫⁻ z, ENNReal.ofReal (min (‖z‖ ^ 2) 1) ∂τ.levyMeasure :=
            by simp_rw [ENNReal.ofReal_mul (by positivity : (0 : ℝ) ≤ 2 + ‖v‖ ^ 2)]
               exact lintegral_const_mul _ (by fun_prop)
        _ < ⊤ := ENNReal.mul_lt_top ENNReal.ofReal_lt_top τ.isLevyMeasure.2⟩
  have hchar_μv : ∀ (τ : LevyTriplet d) (v u : EuclideanSpace ℝ (Fin d)),
      charFun (μv τ v) u = diffOp v (levyKhintchineExponent τ) u := fun τ v u ↦ by
    have := hfin_cos τ v
    have := isFiniteMeasure_smul_of_ne_top
      (c := ENNReal.ofReal ((1 / 2 : ℝ) * (v.ofLp ⬝ᵥ τ.cov.mulVec v.ofLp)))
      ENNReal.ofReal_ne_top (Measure.dirac (0 : EuclideanSpace ℝ (Fin d)))
    have hnn : 0 ≤ (1 / 2 : ℝ) * (v.ofLp ⬝ᵥ τ.cov.mulVec v.ofLp) :=
      mul_nonneg (by positivity) (by
        simpa [star_trivial] using (Matrix.posSemidef_iff_dotProduct_mulVec.mp τ.cov_posSemidef).2
          v.ofLp)
    have hpara : (u + v).ofLp ⬝ᵥ τ.cov.mulVec (u + v).ofLp +
        (u - v).ofLp ⬝ᵥ τ.cov.mulVec (u - v).ofLp =
        2 * (u.ofLp ⬝ᵥ τ.cov.mulVec u.ofLp) + 2 * (v.ofLp ⬝ᵥ τ.cov.mulVec v.ofLp) := by
      change (u.ofLp + v.ofLp) ⬝ᵥ τ.cov.mulVec (u.ofLp + v.ofLp) +
        (u.ofLp - v.ofLp) ⬝ᵥ τ.cov.mulVec (u.ofLp - v.ofLp) = _
      rw [Matrix.mulVec_add, Matrix.mulVec_sub, dotProduct_add, dotProduct_sub,
        add_dotProduct, add_dotProduct, sub_dotProduct, sub_dotProduct]; ring
    rw [charFun_apply, integral_add_measure (integrable_cexp_inner _ u) (integrable_cexp_inner _ u),
      integral_smul_measure, integral_dirac, ENNReal.toReal_ofReal hnn, Complex.real_smul,
      inner_zero_left, Complex.ofReal_zero, zero_mul, Complex.exp_zero, mul_one, ← charFun_apply,
      ← diffOp_drift_add_jump τ.drift τ.isLevyMeasure v u]
    unfold diffOp; simp only [levyKhintchineExponent_def]
    have hpc := congrArg (fun r : ℝ ↦ (r : ℂ)) hpara; push_cast at hpc ⊢
    linear_combination -(1 / 4 : ℂ) * hpc
  have hμv_eq : ∀ v, μv τ₁ v = μv τ₂ v := fun v ↦ by
    have := hfin_cos τ₁ v; have := hfin_cos τ₂ v
    have := isFiniteMeasure_smul_of_ne_top
      (c := ENNReal.ofReal ((1 / 2 : ℝ) * (v.ofLp ⬝ᵥ τ₁.cov.mulVec v.ofLp)))
      ENNReal.ofReal_ne_top (Measure.dirac (0 : EuclideanSpace ℝ (Fin d)))
    have := isFiniteMeasure_smul_of_ne_top
      (c := ENNReal.ofReal ((1 / 2 : ℝ) * (v.ofLp ⬝ᵥ τ₂.cov.mulVec v.ofLp)))
      ENNReal.ofReal_ne_top (Measure.dirac (0 : EuclideanSpace ℝ (Fin d)))
    exact Measure.ext_of_charFun <| funext fun u ↦ by rw [hchar_μv, hchar_μv, h]
  have hquad : ∀ v : EuclideanSpace ℝ (Fin d),
      v.ofLp ⬝ᵥ τ₁.cov.mulVec v.ofLp = v.ofLp ⬝ᵥ τ₂.cov.mulVec v.ofLp := fun v ↦ by
    have h0 := congrArg (· ({0} : Set (EuclideanSpace ℝ (Fin d)))) (hμv_eq v)
    have hwd : ∀ τ : LevyTriplet d,
        (τ.levyMeasure.withDensity fun z ↦ ENNReal.ofReal (1 - Real.cos ⟪z, v⟫)) {0} = 0 :=
      fun τ ↦ by
        rw [withDensity_apply _ isClosed_singleton.measurableSet,
          show τ.levyMeasure.restrict {0} = 0 by simp [τ.isLevyMeasure.measure_singleton_zero],
          lintegral_zero_measure]
    simp only [μv, FunLike.coe_add, Pi.add_apply, FunLike.coe_smul, Pi.smul_apply, smul_eq_mul,
      Measure.dirac_apply' _ isClosed_singleton.measurableSet,
      Set.indicator_of_mem (Set.mem_singleton _), Pi.one_apply, mul_one, hwd, add_zero] at h0
    have hnn : ∀ τ : LevyTriplet d, 0 ≤ (1 / 2 : ℝ) * (v.ofLp ⬝ᵥ τ.cov.mulVec v.ofLp) := fun τ ↦
      mul_nonneg (by positivity) (by
        simpa [star_trivial] using (Matrix.posSemidef_iff_dotProduct_mulVec.mp τ.cov_posSemidef).2
          v.ofLp)
    have h1 := (ENNReal.ofReal_eq_ofReal_iff (hnn τ₁) (hnn τ₂)).mp h0; linarith
  have hcov : τ₁.cov = τ₂.cov := by
    ext i j; set ei := EuclideanSpace.single i (1 : ℝ); set ej := EuclideanSpace.single j (1 : ℝ)
    have hev : ∀ (Q : Matrix (Fin d) (Fin d) ℝ), Q.PosSemidef →
        (ei + ej).ofLp ⬝ᵥ Q.mulVec (ei + ej).ofLp - ei.ofLp ⬝ᵥ Q.mulVec ei.ofLp -
          ej.ofLp ⬝ᵥ Q.mulVec ej.ofLp = 2 * Q i j := fun Q hQ ↦ by
      have hsym : Q j i = Q i j := by
        simpa [Matrix.conjTranspose_apply] using congrFun (congrFun hQ.isHermitian.eq i) j
      change (ei.ofLp + ej.ofLp) ⬝ᵥ Q.mulVec (ei.ofLp + ej.ofLp) - _ - _ = _
      rw [Matrix.mulVec_add, dotProduct_add, add_dotProduct, add_dotProduct]
      simp [ei, ej, dotProduct, Matrix.mulVec, EuclideanSpace.single, hsym]; ring
    linarith [hev τ₁.cov τ₁.cov_posSemidef, hev τ₂.cov τ₂.cov_posSemidef,
      hquad (ei + ej), hquad ei, hquad ej]
  have hcos_eq : ∀ v : EuclideanSpace ℝ (Fin d),
      τ₁.levyMeasure.withDensity (fun z ↦ ENNReal.ofReal (1 - Real.cos ⟪z, v⟫)) =
      τ₂.levyMeasure.withDensity (fun z ↦ ENNReal.ofReal (1 - Real.cos ⟪z, v⟫)) := fun v ↦ by
    have hr := congrArg (Measure.restrict · {(0 : EuclideanSpace ℝ (Fin d))}ᶜ) (hμv_eq v)
    have hrc : ∀ τ : LevyTriplet d, (μv τ v).restrict {0}ᶜ =
        τ.levyMeasure.withDensity (fun z ↦ ENNReal.ofReal (1 - Real.cos ⟪z, v⟫)) := fun τ ↦ by
      rw [show μv τ v = _ from rfl, Measure.restrict_add, Measure.restrict_smul,
        show (Measure.dirac (0 : EuclideanSpace ℝ (Fin d))).restrict {0}ᶜ = 0 by simp, smul_zero,
        zero_add, restrict_withDensity isClosed_singleton.measurableSet.compl]
      congr 1; conv_rhs => rw [← Measure.restrict_add_restrict_compl (μ := τ.levyMeasure)
        (s := {(0 : EuclideanSpace ℝ (Fin d))}) isClosed_singleton.measurableSet]
      simp [τ.isLevyMeasure.measure_singleton_zero]
    rwa [hrc τ₁, hrc τ₂] at hr
  have hlevy : τ₁.levyMeasure = τ₂.levyMeasure := by
    by_cases hd : d = 0
    · subst hd; refine Measure.ext fun s _ ↦ ?_
      have h0 : ∀ τ : LevyTriplet 0, τ.levyMeasure s = 0 := fun τ ↦ le_antisymm
        ((measure_mono (Set.subset_univ _)).trans_eq (by
          rw [show (Set.univ : Set (EuclideanSpace ℝ (Fin 0))) = {0} by
            ext x; simp [Subsingleton.elim x 0], τ.isLevyMeasure.measure_singleton_zero])) bot_le
      rw [h0 τ₁, h0 τ₂]
    have hdpos : 0 < d := Nat.pos_of_ne_zero hd
    have hton : ∀ (τ : LevyTriplet d) (s : Set (EuclideanSpace ℝ (Fin d))), MeasurableSet s →
        ∀ j : Fin d, ∫⁻ z in s, ENNReal.ofReal (1 - Real.sinc (z j)) ∂τ.levyMeasure =
          ∫⁻ t in Set.Ioc (0 : ℝ) 1, (τ.levyMeasure.withDensity fun z ↦
            ENNReal.ofReal (1 - Real.cos ⟪z, t • EuclideanSpace.single j (1 : ℝ)⟫)) s :=
      fun τ s hs j ↦ by
        have := τ.isLevyMeasure.sigmaFinite
        simp_rw [show ∀ z : EuclideanSpace ℝ (Fin d), ENNReal.ofReal (1 - Real.sinc (z j)) =
            ∫⁻ t in Set.Ioc (0 : ℝ) 1,
              ENNReal.ofReal (1 - Real.cos ⟪z, t • EuclideanSpace.single j (1 : ℝ)⟫) from fun z ↦ by
          rw [one_sub_sinc_eq_integral, intervalIntegral.integral_of_le zero_le_one,
            ofReal_integral_eq_lintegral_ofReal (Continuous.integrableOn_Ioc (by fun_prop))
              (ae_of_all _ fun _ ↦ sub_nonneg.mpr (Real.cos_le_one _))]
          exact setLIntegral_congr_fun measurableSet_Ioc fun t _ ↦ by
            simp [real_inner_smul_right, EuclideanSpace.inner_single_right], withDensity_apply _ hs]
        exact lintegral_lintegral_swap (by fun_prop)
    have havg_eq : τ₁.levyMeasure.withDensity (fun z ↦ ENNReal.ofReal (avgWeight z)) =
        τ₂.levyMeasure.withDensity (fun z ↦ ENNReal.ofReal (avgWeight z)) :=
      Measure.ext fun s hs ↦ by
        have hsum : ∀ τ : LevyTriplet d, ∫⁻ z in s, ENNReal.ofReal (avgWeight z) ∂τ.levyMeasure =
            ENNReal.ofReal (1 / (d : ℝ)) *
              ∑ j : Fin d, ∫⁻ z in s, ENNReal.ofReal (1 - Real.sinc (z j)) ∂τ.levyMeasure :=
          fun τ ↦ by
            simp_rw [avgWeight, ENNReal.ofReal_mul (by positivity : (0 : ℝ) ≤ 1 / (d : ℝ)),
              ENNReal.ofReal_sum_of_nonneg (fun _ _ ↦ sub_nonneg.mpr (Real.sinc_le_one _))]
            rw [lintegral_const_mul _ (by fun_prop), lintegral_finsetSum _ fun _ _ ↦ by fun_prop]
        rw [withDensity_apply _ hs, withDensity_apply _ hs, hsum τ₁, hsum τ₂]; congr 1
        refine Finset.sum_congr rfl fun j _ ↦ ?_
        rw [hton τ₁ s hs j, hton τ₂ s hs j]
        exact setLIntegral_congr_fun measurableSet_Ioc fun t _ ↦ congrArg (· s) (hcos_eq _)
    have hrest := congrArg (fun m : Measure (EuclideanSpace ℝ (Fin d)) ↦
      (m.restrict {(0 : _)}ᶜ).withDensity fun z ↦ ENNReal.ofReal (avgWeight z)⁻¹) havg_eq
    have hcan := fun m ↦ withDensity_cancel_on (μ := m) continuous_avgWeight.measurable
      isClosed_singleton.measurableSet.compl fun z hz ↦
        avgWeight_pos_of_ne_zero hdpos (Set.mem_compl_singleton_iff.mp hz)
    rw [hcan, hcan] at hrest
    have hstrip : ∀ τ : LevyTriplet d, τ.levyMeasure = τ.levyMeasure.restrict {0}ᶜ := fun τ ↦ by
      conv_lhs => rw [← Measure.restrict_add_restrict_compl (μ := τ.levyMeasure)
        (s := {(0 : EuclideanSpace ℝ (Fin d))}) isClosed_singleton.measurableSet]
      simp [τ.isLevyMeasure.measure_singleton_zero]
    rw [hstrip τ₁, hstrip τ₂, hrest]
  have hdrift : τ₁.drift = τ₂.drift := by
    have hinner : ∀ u : EuclideanSpace ℝ (Fin d), ⟪τ₁.drift, u⟫ = ⟪τ₂.drift, u⟫ := fun u ↦ by
      have hu := congrFun h u; simp only [levyKhintchineExponent_def, hcov, hlevy] at hu
      exact Complex.ofReal_injective
        (mul_right_cancel₀ Complex.I_ne_zero (by linear_combination hu))
    exact sub_eq_zero.mp (inner_self_eq_zero (𝕜 := ℝ).mp (by rw [inner_sub_left, hinner, sub_self]))
  exact LevyTriplet.ext hdrift hcov hlevy

private lemma exists_finiteMeasure_of_tendsto_charFun
    {ρ : ℕ → Measure (EuclideanSpace ℝ (Fin d))} [∀ n, IsFiniteMeasure (ρ n)]
    {f : EuclideanSpace ℝ (Fin d) → ℂ} (hf : ContinuousAt f 0)
    (h : ∀ u, Tendsto (fun n ↦ charFun (ρ n) u) atTop (𝓝 (f u))) :
    ∃ ρ₀ : Measure (EuclideanSpace ℝ (Fin d)), IsFiniteMeasure ρ₀ ∧ ∀ u, charFun ρ₀ u = f u := by
  have hm_tend : Tendsto (fun n ↦ (ρ n).real Set.univ) atTop (𝓝 (f 0).re) := by
    simpa [Function.comp_def, charFun_zero] using (Complex.continuous_re.tendsto _).comp (h 0)
  set m : ℝ := (f 0).re
  rcases (ge_of_tendsto hm_tend (.of_forall fun _ ↦ measureReal_nonneg)).eq_or_lt with hm0 | hmpos
  · refine ⟨0, inferInstance, fun u ↦ ?_⟩
    have hnorm := squeeze_zero (fun _ ↦ norm_nonneg _) (fun n ↦ norm_charFun_le (μ := ρ n) u)
      (by simpa [← hm0] using hm_tend)
    rw [charFun_zero_measure]; exact (norm_eq_zero.mp (tendsto_nhds_unique (h u).norm hnorm)).symm
  · obtain ⟨N, hN⟩ :=
      eventually_atTop.mp (hm_tend.eventually (Ioi_mem_nhds (by linarith : m / 2 < m)))
    let p : ℕ → ProbabilityMeasure (EuclideanSpace ℝ (Fin d)) := fun k ↦
      have hpos : 0 < (ρ (k + N)).real Set.univ :=
        lt_trans (by positivity) (hN (k + N) (Nat.le_add_left N k))
      have hne0 : ρ (k + N) Set.univ ≠ 0 := fun hz ↦ by simp [measureReal_def, hz] at hpos
      ⟨(ρ (k + N) Set.univ)⁻¹ • ρ (k + N),
        ⟨by simp [ENNReal.inv_mul_cancel hne0 (measure_ne_top _ _)]⟩⟩
    have hp_tend : ∀ u, Tendsto (fun k ↦ charFun (p k : Measure (EuclideanSpace ℝ (Fin d))) u)
        atTop (𝓝 ((m⁻¹ : ℂ) * f u)) := fun u ↦ by
      simp_rw [show ∀ k, charFun (p k : Measure (EuclideanSpace ℝ (Fin d))) u =
          ((((ρ (k + N)).real Set.univ)⁻¹ : ℝ) : ℂ) * charFun (ρ (k + N)) u from fun k ↦ by
        change charFun ((ρ (k + N) Set.univ)⁻¹ • ρ (k + N)) u = _
        rw [charFun_apply, integral_smul_measure, ENNReal.toReal_inv, ← measureReal_def,
          Complex.real_smul, ← charFun_apply]]
      have hinv : Tendsto (fun k ↦ ((((ρ (k + N)).real Set.univ)⁻¹ : ℝ) : ℂ)) atTop
          (𝓝 ((m⁻¹ : ℂ))) := by
        simpa [Function.comp_def, Complex.ofReal_inv] using
          Complex.continuous_ofReal.continuousAt.tendsto.comp
            ((hm_tend.comp (tendsto_add_atTop_nat N)).inv₀ hmpos.ne')
      exact hinv.mul ((h u).comp (tendsto_add_atTop_nat N))
    obtain ⟨p₀, ⟨hp₀char, _⟩, _⟩ :=
      TauCeti.exists_probabilityMeasure_of_tendsto_charFun (continuousAt_const.mul hf) hp_tend
    refine ⟨ENNReal.ofReal m • (p₀ : Measure _),
      isFiniteMeasure_smul_of_ne_top ENNReal.ofReal_ne_top _, fun u ↦ ?_⟩
    rw [charFun_apply, integral_smul_measure, ENNReal.toReal_ofReal hmpos.le, Complex.real_smul,
      ← charFun_apply, congrFun hp₀char u]
    change (m : ℂ) * ((m : ℂ)⁻¹ * f u) = f u
    rw [← mul_assoc, mul_inv_cancel₀ (Complex.ofReal_ne_zero.mpr hmpos.ne'), one_mul]

private lemma norm_nat_mul_exp_div_sub_one_le {w : ℂ} {M : ℝ} {N k : ℕ}
    (hw : ‖w‖ ≤ M) (hMN : M < N) (hNk : N ≤ k) :
    ‖((k + 1 : ℕ) : ℂ) * (Complex.exp (w / ((k + 1 : ℕ) : ℂ)) - 1)‖ ≤ 2 * M := by
  have hn1 : (0 : ℝ) < (k + 1 : ℕ) := by positivity
  have hNk' : (N : ℝ) ≤ (k + 1 : ℕ) := by exact_mod_cast hNk.trans (Nat.le_succ k)
  have hle1 : ‖w / ((k + 1 : ℕ) : ℂ)‖ ≤ 1 := by
    rw [norm_div, Complex.norm_natCast]; exact (div_le_one hn1).mpr (by linarith)
  have htri : ‖Complex.exp (w / ((k + 1 : ℕ) : ℂ)) - 1‖ ≤ 2 * ‖w / ((k + 1 : ℕ) : ℂ)‖ := by
    have hsub := Complex.norm_exp_sub_one_sub_id_le hle1
    have h0 := norm_add_le (Complex.exp (w / ((k + 1 : ℕ) : ℂ)) - 1 - w / ((k + 1 : ℕ) : ℂ))
      (w / ((k + 1 : ℕ) : ℂ))
    simp only [sub_add_cancel] at h0; nlinarith [norm_nonneg (w / ((k + 1 : ℕ) : ℂ))]
  rw [norm_mul, Complex.norm_natCast]
  calc _ ≤ ((k + 1 : ℕ) : ℝ) * (2 * ‖w / ((k + 1 : ℕ) : ℂ)‖) :=
        mul_le_mul_of_nonneg_left htri hn1.le
    _ = 2 * ‖w‖ := by rw [norm_div, Complex.norm_natCast]; field_simp [hn1.ne']
    _ ≤ 2 * M := by linarith

private lemma tendsto_nat_mul_exp_div_sub_one (w : ℂ) :
    Tendsto (fun n : ℕ ↦ ((n + 1 : ℕ) : ℂ) * (Complex.exp (w / ((n + 1 : ℕ) : ℂ)) - 1))
      atTop (𝓝 w) := by
  rw [Metric.tendsto_atTop]; intro ε hε
  obtain ⟨N, hN⟩ := exists_nat_gt (max ‖w‖ (‖w‖ ^ 2 / ε))
  refine ⟨N, fun n hn ↦ ?_⟩
  have hn1 : (0 : ℝ) < (n + 1 : ℕ) := by positivity
  have hNn : (N : ℝ) ≤ (n + 1 : ℕ) := by exact_mod_cast hn.trans (Nat.le_succ n)
  have hle1 : ‖w / ((n + 1 : ℕ) : ℂ)‖ ≤ 1 := by
    rw [norm_div, Complex.norm_natCast]
    exact (div_le_one hn1).mpr (by linarith [lt_of_le_of_lt (le_max_left _ _) hN])
  rw [dist_eq_norm, show ((n + 1 : ℕ) : ℂ) * (Complex.exp (w / ((n + 1 : ℕ) : ℂ)) - 1) - w =
    ((n + 1 : ℕ) : ℂ) * (Complex.exp (w / ((n + 1 : ℕ) : ℂ)) - 1 - w / ((n + 1 : ℕ) : ℂ)) by
    field_simp [Nat.cast_ne_zero.mpr (Nat.succ_ne_zero n)], norm_mul, Complex.norm_natCast]
  calc _ ≤ ((n + 1 : ℕ) : ℝ) * ‖w / ((n + 1 : ℕ) : ℂ)‖ ^ 2 :=
        mul_le_mul_of_nonneg_left (Complex.norm_exp_sub_one_sub_id_le hle1) hn1.le
    _ = ‖w‖ ^ 2 / ((n + 1 : ℕ) : ℝ) := by
        rw [norm_div, Complex.norm_natCast, div_pow]; field_simp [hn1.ne']
    _ < ε := by
        rw [div_lt_iff₀ hn1]
        have := (div_lt_iff₀ hε).mp (lt_of_le_of_lt (le_max_right _ _) hN); nlinarith

private lemma continuous_coordAvgOp {φ : EuclideanSpace ℝ (Fin d) → ℂ} (hφ : Continuous φ) :
    Continuous (coordAvgOp φ) := by
  unfold coordAvgOp
  refine continuous_const.mul (continuous_finsetSum _ fun _ _ ↦ hφ.sub (continuous_const.mul ?_))
  rw [continuous_iff_continuousAt]; intro u₀
  obtain ⟨M, hM⟩ := ((isCompact_closedBall u₀ 1).prod
    (isCompact_Icc (a := (-1 : ℝ)) (b := 1))).exists_bound_of_continuousOn
      (hφ.comp (continuous_fst.add (continuous_snd.smul continuous_const))).continuousOn
  simp_rw [intervalIntegral.integral_of_le (by norm_num : (-1 : ℝ) ≤ 1)]
  exact MeasureTheory.continuousAt_of_dominated (bound := fun _ ↦ M)
    (.of_forall fun _ ↦ (hφ.comp (by fun_prop)).aestronglyMeasurable)
    (Filter.mem_of_superset (Metric.ball_mem_nhds u₀ zero_lt_one) fun u hu ↦
      ae_restrict_of_forall_mem measurableSet_Ioc fun t ht ↦
        hM (u, t) ⟨Metric.ball_subset_closedBall hu, ⟨ht.1.le, ht.2⟩⟩)
    (integrable_const M)
    (ae_of_all _ fun _ ↦ (hφ.comp (continuous_id.add continuous_const)).continuousAt)

private lemma coordAvgOp_diffOp_comm {φ : EuclideanSpace ℝ (Fin d) → ℂ} (hφ : Continuous φ)
    (v u : EuclideanSpace ℝ (Fin d)) :
    coordAvgOp (diffOp v φ) u = diffOp v (coordAvgOp φ) u := by
  unfold coordAvgOp diffOp
  have hint : ∀ (w : EuclideanSpace ℝ (Fin d)) (j : Fin d),
      IntervalIntegrable (fun t : ℝ ↦ φ (w + t • EuclideanSpace.single j (1 : ℝ))) volume (-1) 1 :=
    fun _ _ ↦ (hφ.comp (by fun_prop)).intervalIntegrable _ _
  have hterm : ∀ j : Fin d,
      (φ u - (1 / 2 : ℂ) * (φ (u + v) + φ (u - v))) - (1 / 2 : ℂ) * ∫ t in (-1 : ℝ)..1,
          (φ (u + t • EuclideanSpace.single j (1 : ℝ)) - (1 / 2 : ℂ) *
            (φ (u + t • EuclideanSpace.single j (1 : ℝ) + v) +
              φ (u + t • EuclideanSpace.single j (1 : ℝ) - v))) =
      (φ u - (1 / 2 : ℂ) * ∫ t in (-1 : ℝ)..1, φ (u + t • EuclideanSpace.single j (1 : ℝ))) -
        (1 / 2 : ℂ) * ((φ (u + v) - (1 / 2 : ℂ) * ∫ t in (-1 : ℝ)..1,
            φ (u + v + t • EuclideanSpace.single j (1 : ℝ))) +
          (φ (u - v) - (1 / 2 : ℂ) * ∫ t in (-1 : ℝ)..1,
            φ (u - v + t • EuclideanSpace.single j (1 : ℝ)))) := fun j ↦ by
    simp_rw [show ∀ t : ℝ, u + t • EuclideanSpace.single j (1 : ℝ) + v =
        u + v + t • EuclideanSpace.single j (1 : ℝ) from fun _ ↦ by abel,
      show ∀ t : ℝ, u + t • EuclideanSpace.single j (1 : ℝ) - v =
        u - v + t • EuclideanSpace.single j (1 : ℝ) from fun _ ↦ by abel]
    rw [intervalIntegral.integral_sub (hint u j)
        (((hint (u + v) j).add (hint (u - v) j)).const_mul _),
      intervalIntegral.integral_const_mul,
      intervalIntegral.integral_add (hint (u + v) j) (hint (u - v) j)]; ring
  rw [Finset.sum_congr rfl fun j _ ↦ hterm j, Finset.sum_sub_distrib, ← Finset.mul_sum,
    Finset.sum_add_distrib]; ring

private lemma exists_drift_cov_of_diffOp_const {ψ_rem : EuclideanSpace ℝ (Fin d) → ℂ}
    (hcont : Continuous ψ_rem) (hzero : ψ_rem 0 = 0) (hneg : ∀ u, ψ_rem (-u) = conj (ψ_rem u))
    (hdiff : ∀ v, ∃ c : ℝ, 0 ≤ c ∧ ∀ u, diffOp v ψ_rem u = (c : ℂ)) :
    ∃ (b : EuclideanSpace ℝ (Fin d)) (Q : Matrix (Fin d) (Fin d) ℝ), Q.PosSemidef ∧
      ∀ u, (⟪b, u⟫ : ℂ) * Complex.I - (((1 / 2 : ℝ) * (u.ofLp ⬝ᵥ Q.mulVec u.ofLp) : ℝ) : ℂ) =
        ψ_rem u := by
  let imF : EuclideanSpace ℝ (Fin d) → ℝ := fun u ↦ (ψ_rem u).im
  have him_jensen : ∀ u v, imF (u + v) + imF (u - v) = 2 * imF u := fun u v ↦ by
    obtain ⟨c, -, hc⟩ := hdiff v; have h1 := congrArg Complex.im (hc u); unfold diffOp at h1
    simp only [Complex.sub_im, Complex.mul_im, Complex.add_im, Complex.ofReal_im,
      show (1 / 2 : ℂ).re = 1 / 2 by norm_num, show (1 / 2 : ℂ).im = 0 by norm_num,
      zero_mul, add_zero] at h1; dsimp only [imF]; linarith
  have him_add : ∀ x y, imF (x + y) = imF x + imF y := fun x y ↦ by
    have h1 := him_jensen ((1 / 2 : ℝ) • (x + y)) ((1 / 2 : ℝ) • (x - y))
    have h2 := him_jensen ((1 / 2 : ℝ) • (x + y)) ((1 / 2 : ℝ) • (x + y))
    rw [show (1 / 2 : ℝ) • (x + y) + (1 / 2 : ℝ) • (x - y) = x by module,
      show (1 / 2 : ℝ) • (x + y) - (1 / 2 : ℝ) • (x - y) = y by module] at h1
    rw [show (1 / 2 : ℝ) • (x + y) + (1 / 2 : ℝ) • (x + y) = x + y by module,
      sub_self, show imF 0 = 0 by simp [imF, hzero], add_zero] at h2; linarith
  let imLin : EuclideanSpace ℝ (Fin d) →L[ℝ] ℝ :=
    (⟨⟨imF, by simp [imF, hzero]⟩, him_add⟩ : EuclideanSpace ℝ (Fin d) →+ ℝ).toRealLinearMap
      (Complex.continuous_im.comp hcont)
  let b : EuclideanSpace ℝ (Fin d) :=
    WithLp.toLp 2 fun j : Fin d ↦ imF (EuclideanSpace.single j (1 : ℝ))
  have him_inner : ∀ u : EuclideanSpace ℝ (Fin d), imF u = ⟪b, u⟫ := fun u ↦ by
    change imLin u = _; conv_lhs => rw [euclid_eq_sum_single u, map_sum]
    rw [PiLp.inner_apply]; exact Finset.sum_congr rfl fun _ _ ↦ by simp [b, imLin]
  let q : EuclideanSpace ℝ (Fin d) → ℝ := fun u ↦ -2 * (ψ_rem u).re
  have hq_even : ∀ u, q (-u) = q u := fun u ↦ by dsimp only [q]; rw [hneg u, Complex.conj_re]
  have hre_diff : ∀ u v, (diffOp v ψ_rem u).re =
      (ψ_rem u).re - (1 / 2 : ℝ) * ((ψ_rem (u + v)).re + (ψ_rem (u - v)).re) := fun _ _ ↦ by
    unfold diffOp; simp [Complex.sub_re, Complex.mul_re, Complex.add_re]
  have hq_nonneg : ∀ v, 0 ≤ q v := fun v ↦ by
    obtain ⟨c, hc0, hc⟩ := hdiff v; have h0 := congrArg Complex.re (hc 0)
    rw [hre_diff 0 v, hzero, zero_add, zero_sub, hneg v, Complex.conj_re, Complex.zero_re,
      Complex.ofReal_re] at h0; dsimp only [q]; linarith
  have hq_para : ∀ u v, q (u + v) + q (u - v) = 2 * q u + 2 * q v := fun u v ↦ by
    obtain ⟨c, -, hc⟩ := hdiff v
    have hu := congrArg Complex.re (hc u); have h0 := congrArg Complex.re (hc 0)
    rw [hre_diff u v, Complex.ofReal_re] at hu
    rw [hre_diff 0 v, hzero, zero_add, zero_sub, hneg v, Complex.conj_re, Complex.zero_re,
      Complex.ofReal_re] at h0; dsimp only [q]; linarith
  have hq_zero : q 0 = 0 := by simp [q, hzero]
  let B : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d) → ℝ :=
    fun u v ↦ (q (u + v) - q u - q v) / 2
  have hB_symm : ∀ u v, B u v = B v u := fun u v ↦ by dsimp only [B]; rw [add_comm u v]; ring
  have hB_add : ∀ x y z, B (x + y) z = B x z + B y z := fun x y z ↦ by
    have h1 := hq_para (x + z) y; have h2 := hq_para (y + z) x
    have h3 := hq_para x y; have h4 := hq_para (x - y) z
    rw [show (x + z) + y = (x + y) + z by abel, show (x + z) - y = (x - y) + z by abel] at h1
    rw [show (y + z) + x = (x + y) + z by abel,
      show (y + z) - x = -((x - y) - z) by abel, hq_even] at h2; dsimp only [B]; linarith
  have hq_cont : Continuous q := continuous_const.mul (Complex.continuous_re.comp hcont)
  let Blin (v : EuclideanSpace ℝ (Fin d)) : EuclideanSpace ℝ (Fin d) →L[ℝ] ℝ :=
    (⟨⟨fun x ↦ B x v, by simp [B, hq_zero]⟩, fun x y ↦ hB_add x y v⟩ :
      EuclideanSpace ℝ (Fin d) →+ ℝ).toRealLinearMap
      ((((hq_cont.comp (continuous_id.add continuous_const)).sub hq_cont).sub
        continuous_const).div_const 2)
  have hBlin : ∀ x y, Blin y x = B x y := fun _ _ ↦ rfl
  let Q : Matrix (Fin d) (Fin d) ℝ :=
    Matrix.of fun i j ↦ B (EuclideanSpace.single i (1 : ℝ)) (EuclideanSpace.single j (1 : ℝ))
  have hQ_eval : ∀ u : EuclideanSpace ℝ (Fin d), u.ofLp ⬝ᵥ Q.mulVec u.ofLp = q u := fun u ↦ by
    have hq2 : q (u + u) = 4 * q u := by
      have h := hq_para u u; rw [sub_self, hq_zero] at h; linarith
    rw [show q u = Blin u u by simp [hBlin, B, hq2]; ring]
    have hBc : ∀ i : Fin d, Blin u (EuclideanSpace.single i (1 : ℝ)) =
        Blin (EuclideanSpace.single i (1 : ℝ)) u := fun i ↦ hB_symm _ _
    have hstep1 : Blin u u = ∑ i : Fin d, u i * Blin (EuclideanSpace.single i (1 : ℝ)) u := by
      conv_lhs => arg 2; rw [euclid_eq_sum_single u]
      rw [map_sum]
      exact Finset.sum_congr rfl fun i _ ↦ by rw [map_smul, smul_eq_mul, hBc]
    have hstep2 : ∀ i : Fin d, Blin (EuclideanSpace.single i (1 : ℝ)) u =
        ∑ j : Fin d,
          u j * B (EuclideanSpace.single i (1 : ℝ)) (EuclideanSpace.single j (1 : ℝ)) :=
      fun i ↦ by
        conv_lhs => rw [euclid_eq_sum_single u, map_sum]
        exact Finset.sum_congr rfl fun j _ ↦ by rw [map_smul, smul_eq_mul, hBlin, hB_symm]
    rw [hstep1]; simp_rw [hstep2]
    simp only [dotProduct, Matrix.mulVec, Q, Matrix.of_apply, Finset.mul_sum]
    exact Finset.sum_congr rfl fun _ _ ↦ Finset.sum_congr rfl fun _ _ ↦ by ring
  refine ⟨b, Q, Matrix.posSemidef_iff_dotProduct_mulVec.mpr
    ⟨by ext i j; simp [Q, Matrix.conjTranspose_apply, hB_symm], fun x ↦ by
      simpa only [star_trivial, hQ_eval (WithLp.toLp 2 x)] using hq_nonneg (WithLp.toLp 2 x)⟩,
    fun u ↦ Complex.ext ?_ ?_⟩
  · simp only [Complex.sub_re, Complex.mul_I_re, Complex.ofReal_im, neg_zero, Complex.ofReal_re,
      zero_sub, hQ_eval u, q]; ring
  · simp only [Complex.sub_im, Complex.mul_I_im, Complex.ofReal_re, Complex.ofReal_im, sub_zero,
      ← him_inner u, imF]

/-- **Multivariate Lévy–Khintchine Theorem (Existence and Uniqueness)**: every infinitely divisible
probability measure $\mu$ on $\mathbb{R}^d$ is uniquely represented as $\mu = P_1^\tau$ for a
canonical Lévy triplet $\tau = (b, Q, \nu)$. -/
theorem existsUnique_levyTriplet_of_isInfinitelyDivisible
    {μ : Measure (EuclideanSpace ℝ (Fin d))} (hμ : IsInfinitelyDivisible μ) :
    ∃! τ : LevyTriplet d, μ = levyKhintchineSemigroup τ 1 := by
  let := hμ.isProbabilityMeasure
  suffices hex : ∃ τ : LevyTriplet d, levyKhintchineExponent τ = hμ.logCharFun by
    obtain ⟨τ, hτ⟩ := hex
    refine ⟨τ, levyKhintchineSemigroup_eq_of_charFun fun u ↦ by
        rw [hτ, NNReal.coe_one, Complex.ofReal_one, one_mul, hμ.exp_logCharFun],
      fun τ' hτ' ↦ levyTriplet_eq_of_levyKhintchineExponent_eq <|
        (hμ.logCharFun_eq (continuous_levyKhintchineExponent τ') (levyKhintchineExponent_zero τ')
          fun u ↦ by rw [hτ', charFun_levyKhintchineSemigroup, NNReal.coe_one, Complex.ofReal_one,
            one_mul]).trans hτ.symm⟩
  by_cases hd : d = 0
  · subst hd
    exact ⟨LevyTriplet.gaussian 0 0 Matrix.PosSemidef.zero,
      funext fun u ↦ by rw [Subsingleton.elim u 0]; simp⟩
  have hdpos : 0 < d := Nat.pos_of_ne_zero hd
  let ψ := hμ.logCharFun; have hψc : Continuous ψ := hμ.continuous_logCharFun
  choose ν hνprob hνpow using fun k : ℕ ↦ hμ.exists_root (Nat.succ_pos k)
  have : ∀ k, IsProbabilityMeasure (ν k) := hνprob
  have hchar_ν : ∀ k u, charFun (ν k) u = Complex.exp (ψ u / ((k + 1 : ℕ) : ℂ)) :=
    fun k u ↦ hμ.charFun_root_eq_exp_div (Nat.succ_pos k) (hνpow k) u
  let ρseq : ℕ → Measure (EuclideanSpace ℝ (Fin d)) := fun k ↦
    ((k + 1 : ℕ) : ℝ≥0∞) • ((ν k).withDensity fun z ↦ ENNReal.ofReal (avgWeight z))
  have : ∀ k, IsFiniteMeasure (ρseq k) := fun k ↦
    have := isFiniteMeasure_withDensity_le_two (μ := ν k) avgWeight_le_two
    isFiniteMeasure_smul_of_ne_top (ENNReal.natCast_ne_top _) _
  have hρ_tend : ∀ u, Tendsto (fun k ↦ charFun (ρseq k) u) atTop (𝓝 (coordAvgOp ψ u)) := fun u ↦ by
    have hρ_eq : ∀ k, charFun (ρseq k) u =
        coordAvgOp (fun v ↦ ((k + 1 : ℕ) : ℂ) * (charFun (ν k) v - 1)) u := fun k ↦ by
      have := isFiniteMeasure_withDensity_le_two (μ := ν k) avgWeight_le_two
      change charFun (((k + 1 : ℕ) : ℝ≥0∞) •
        ((ν k).withDensity fun z ↦ ENNReal.ofReal (avgWeight z))) u = _
      rw [charFun_apply, integral_smul_measure, ENNReal.toReal_natCast, Complex.real_smul,
        ← charFun_apply, charFun_withDensity_avgWeight]; unfold coordAvgOp
      rw [Complex.ofReal_natCast, ← mul_assoc, mul_comm ((k + 1 : ℕ) : ℂ), mul_assoc,
        Finset.mul_sum]; congr 1
      refine Finset.sum_congr rfl fun j _ ↦ ?_
      have hint_j : IntervalIntegrable
          (fun t : ℝ ↦ charFun (ν k) (u + t • EuclideanSpace.single j (1 : ℝ))) volume (-1) 1 :=
        (continuous_charFun.comp (by fun_prop)).intervalIntegrable _ _
      rw [intervalIntegral.integral_const_mul,
        intervalIntegral.integral_sub hint_j intervalIntegrable_const,
        intervalIntegral.integral_const]; simp; ring
    simp_rw [hρ_eq]; unfold coordAvgOp
    refine tendsto_const_nhds.mul (tendsto_finsetSum _ fun j _ ↦ ?_)
    have h1 := tendsto_nat_mul_exp_div_sub_one (ψ u); simp_rw [← hchar_ν] at h1
    refine h1.sub (tendsto_const_nhds.mul ?_)
    simp_rw [intervalIntegral.integral_of_le (by norm_num : (-1 : ℝ) ≤ 1)]
    obtain ⟨M, hM⟩ := (isCompact_Icc (a := (-1 : ℝ)) (b := 1)).exists_bound_of_continuousOn
      (hψc.comp (continuous_const.add (continuous_id.smul continuous_const))).continuousOn
    obtain ⟨N, hN⟩ := exists_nat_gt M
    refine tendsto_integral_filter_of_dominated_convergence (fun _ ↦ 2 * M)
      (.of_forall fun k ↦ (by fun_prop : Continuous fun t : ℝ ↦ ((k + 1 : ℕ) : ℂ) *
        (charFun (ν k) (u + t • EuclideanSpace.single j (1 : ℝ)) - 1)).aestronglyMeasurable)
      ?_ (integrable_const _) (ae_of_all _ fun t ↦ by
        simpa only [hchar_ν] using
          tendsto_nat_mul_exp_div_sub_one (ψ (u + t • EuclideanSpace.single j (1 : ℝ))))
    filter_upwards [eventually_ge_atTop N] with k hk
    refine ae_restrict_of_forall_mem measurableSet_Ioc fun t ht ↦ ?_
    rw [hchar_ν]; exact norm_nat_mul_exp_div_sub_one_le (hM t ⟨ht.1.le, ht.2⟩) hN hk
  obtain ⟨ρ, hρfin, hρchar⟩ :=
    exists_finiteMeasure_of_tendsto_charFun (continuous_coordAvgOp hψc).continuousAt hρ_tend
  let ν₀ : Measure (EuclideanSpace ℝ (Fin d)) :=
    (ρ.restrict {(0 : _)}ᶜ).withDensity fun z ↦ ENNReal.ofReal (avgWeight z)⁻¹
  have hmw : Measurable fun z : EuclideanSpace ℝ (Fin d) ↦ ENNReal.ofReal (avgWeight z)⁻¹ :=
    continuous_avgWeight.measurable.inv.ennreal_ofReal
  have hν₀_levy : IsLevyMeasure ν₀ := ⟨by
      rw [withDensity_apply _ isClosed_singleton.measurableSet,
        Measure.restrict_restrict isClosed_singleton.measurableSet, Set.inter_compl_self,
        Measure.restrict_empty, lintegral_zero_measure], by
    rw [lintegral_withDensity_eq_lintegral_mul _ hmw (by fun_prop)]
    calc _ ≤ ∫⁻ _, ENNReal.ofReal (64 * (d : ℝ) ^ 2) ∂(ρ.restrict {0}ᶜ) :=
            lintegral_mono_ae (ae_restrict_of_forall_mem isClosed_singleton.measurableSet.compl
              fun z hz ↦ by
                have hp := avgWeight_pos_of_ne_zero hdpos (Set.mem_compl_singleton_iff.mp hz)
                dsimp only [Pi.mul_apply]; rw [← ENNReal.ofReal_mul (inv_nonneg.mpr hp.le)]
                refine ENNReal.ofReal_le_ofReal ?_; rw [inv_mul_le_iff₀ hp, min_comm]
                have hlb := lower_bound_avgWeight hdpos z
                rwa [one_div, inv_mul_le_iff₀ (by positivity : (0 : ℝ) < 64 * (d : ℝ) ^ 2),
                  mul_comm] at hlb)
      _ = ENNReal.ofReal (64 * (d : ℝ) ^ 2) * ρ {0}ᶜ := by
            rw [lintegral_const, Measure.restrict_apply_univ]
      _ < ⊤ := ENNReal.mul_lt_top ENNReal.ofReal_lt_top (measure_lt_top ρ _)⟩
  let ψ_jump : EuclideanSpace ℝ (Fin d) → ℂ := fun u ↦ ∫ z, levyKhintchineKernel u z ∂ν₀
  let ψ_rem : EuclideanSpace ℝ (Fin d) → ℂ := fun u ↦ ψ u - ψ_jump u
  have hψ_rem_cont : Continuous ψ_rem :=
    hψc.sub <| (show ψ_jump = levyKhintchineExponent ⟨0, 0, Matrix.PosSemidef.zero, ν₀, hν₀_levy⟩ by
      funext u; simp [ψ_jump, levyKhintchineExponent_def]) ▸ continuous_levyKhintchineExponent _
  have hψ_rem_neg : ∀ u, ψ_rem (-u) = conj (ψ_rem u) := fun u ↦ by
    have hkn : ∀ z, levyKhintchineKernel (-u) z = conj (levyKhintchineKernel u z) := fun z ↦ by
      rw [levyKhintchineKernel_def, levyKhintchineKernel_def, inner_neg_right, neg_div]
      simp [← Complex.exp_conj]
    have hj : ψ_jump (-u) = conj (ψ_jump u) := by dsimp only [ψ_jump]; simp_rw [hkn, integral_conj]
    dsimp only [ψ_rem, ψ]; rw [hμ.logCharFun_neg u, hj, map_sub]; rfl
  have hdiff_rem : ∀ v, ∃ c : ℝ, 0 ≤ c ∧ ∀ u, diffOp v ψ_rem u = (c : ℂ) := fun v ↦ by
    have hcos_le : ∀ z : EuclideanSpace ℝ (Fin d), 1 - Real.cos ⟪z, v⟫ ≤ 2 :=
      fun z ↦ by linarith [Real.neg_one_le_cos ⟪z, v⟫]
    let σseq : ℕ → Measure (EuclideanSpace ℝ (Fin d)) := fun k ↦
      ((k + 1 : ℕ) : ℝ≥0∞) • ((ν k).withDensity fun z ↦ ENNReal.ofReal (1 - Real.cos ⟪z, v⟫))
    have : ∀ k, IsFiniteMeasure (σseq k) := fun k ↦
      have := isFiniteMeasure_withDensity_le_two (μ := ν k) hcos_le
      isFiniteMeasure_smul_of_ne_top (ENNReal.natCast_ne_top _) _
    have hσ_tend : ∀ u, Tendsto (fun k ↦ charFun (σseq k) u) atTop (𝓝 (diffOp v ψ u)) := fun u ↦ by
      simp_rw [show ∀ k, charFun (σseq k) u =
          diffOp v (fun x ↦ ((k + 1 : ℕ) : ℂ) * (charFun (ν k) x - 1)) u from fun k ↦ by
        have := isFiniteMeasure_withDensity_le_two (μ := ν k) hcos_le
        change charFun (((k + 1 : ℕ) : ℝ≥0∞) •
          ((ν k).withDensity fun z ↦ ENNReal.ofReal (1 - Real.cos ⟪z, v⟫))) u = _
        rw [charFun_apply, integral_smul_measure, ENNReal.toReal_natCast, Complex.real_smul,
          ← charFun_apply, charFun_withDensity_one_sub_cos]
        unfold diffOp; push_cast; ring, hchar_ν]
      unfold diffOp
      exact (tendsto_nat_mul_exp_div_sub_one (ψ u)).sub (tendsto_const_nhds.mul
        ((tendsto_nat_mul_exp_div_sub_one (ψ (u + v))).add
          (tendsto_nat_mul_exp_div_sub_one (ψ (u - v)))))
    have hdiff_cont : Continuous (diffOp v ψ) :=
      hψc.sub (continuous_const.mul ((hψc.comp (continuous_id.add continuous_const)).add
        (hψc.comp (continuous_id.sub continuous_const))))
    obtain ⟨σ, hσfin, hσchar⟩ :=
      exists_finiteMeasure_of_tendsto_charFun hdiff_cont.continuousAt hσ_tend
    have hmc : Measurable fun z : EuclideanSpace ℝ (Fin d) ↦
        ENNReal.ofReal (1 - Real.cos ⟪z, v⟫) := by fun_prop
    have := isFiniteMeasure_withDensity_le_two (μ := σ) avgWeight_le_two
    have := isFiniteMeasure_withDensity_le_two (μ := ρ) hcos_le
    have hcomm : σ.withDensity (fun z ↦ ENNReal.ofReal (avgWeight z)) =
        ρ.withDensity (fun z ↦ ENNReal.ofReal (1 - Real.cos ⟪z, v⟫)) :=
      Measure.ext_of_charFun <| funext fun u ↦ by
        rw [charFun_withDensity_avgWeight, charFun_withDensity_one_sub_cos,
          funext hσchar, funext hρchar, coordAvgOp_diffOp_comm hψc v u]
    have hσrest : σ.restrict {(0 : _)}ᶜ =
        ν₀.withDensity fun z ↦ ENNReal.ofReal (1 - Real.cos ⟪z, v⟫) := by
      have hr := congrArg (fun m : Measure (EuclideanSpace ℝ (Fin d)) ↦
        (m.restrict {(0 : _)}ᶜ).withDensity fun z ↦ ENNReal.ofReal (avgWeight z)⁻¹) hcomm
      rw [withDensity_cancel_on continuous_avgWeight.measurable
          isClosed_singleton.measurableSet.compl
          (fun z hz ↦ avgWeight_pos_of_ne_zero hdpos (Set.mem_compl_singleton_iff.mp hz)),
        restrict_withDensity isClosed_singleton.measurableSet.compl,
        ← withDensity_mul _ hmc hmw] at hr
      rw [hr]; dsimp only [ν₀]; rw [← withDensity_mul _ hmw hmc]
      congr 1; funext z; dsimp only [Pi.mul_apply]; exact mul_comm _ _
    refine ⟨σ.real {0}, measureReal_nonneg, fun u ↦ ?_⟩
    have hσ_split : charFun σ u = (σ.real {0} : ℂ) + charFun (σ.restrict {0}ᶜ) u := by
      conv_lhs => rw [(Measure.restrict_add_restrict_compl (μ := σ)
        (s := {(0 : EuclideanSpace ℝ (Fin d))}) isClosed_singleton.measurableSet).symm]
      rw [charFun_apply,
        integral_add_measure (integrable_cexp_inner _ u) (integrable_cexp_inner _ u)]
      congr 1
      rw [setIntegral_congr_fun isClosed_singleton.measurableSet (g := fun _ ↦ (1 : ℂ))
        fun z hz ↦ by rw [Set.mem_singleton_iff.mp hz]; simp,
        setIntegral_const, Complex.real_smul, mul_one]
    have hlin : diffOp v ψ_rem u = diffOp v ψ u - diffOp v ψ_jump u := by
      unfold diffOp; dsimp only [ψ_rem]; ring
    rw [hlin, ← hσchar u, show diffOp v ψ_jump u =
        charFun (ν₀.withDensity fun z ↦ ENNReal.ofReal (1 - Real.cos ⟪z, v⟫)) u by
          simpa [ψ_jump] using diffOp_drift_add_jump 0 hν₀_levy v u,
      ← hσrest, hσ_split]; ring
  obtain ⟨b, Q, hQpsd, hrem⟩ :=
    exists_drift_cov_of_diffOp_const hψ_rem_cont (by simp [ψ_rem, ψ_jump, ψ]) hψ_rem_neg hdiff_rem
  refine ⟨⟨b, Q, hQpsd, ν₀, hν₀_levy⟩, funext fun u ↦ ?_⟩
  rw [levyKhintchineExponent_def, hrem u]; dsimp only [ψ_rem, ψ_jump]; ring

/-- **Lévy–Khintchine characterization of infinite divisibility**. -/
theorem isInfinitelyDivisible_iff_existsUnique_levyTriplet
    (μ : Measure (EuclideanSpace ℝ (Fin d))) :
    IsInfinitelyDivisible μ ↔ ∃! τ : LevyTriplet d, μ = levyKhintchineSemigroup τ 1 :=
  ⟨existsUnique_levyTriplet_of_isInfinitelyDivisible,
    fun ⟨τ, hτ, _⟩ ↦ hτ ▸ isInfinitelyDivisible_levyKhintchineSemigroup τ 1⟩

/-- The unique canonical Lévy triplet of an infinitely divisible probability measure. -/
def LevyTriplet.ofInfinitelyDivisible {μ : Measure (EuclideanSpace ℝ (Fin d))}
    (hμ : IsInfinitelyDivisible μ) : LevyTriplet d :=
  (existsUnique_levyTriplet_of_isInfinitelyDivisible hμ).exists.choose

/-- Recovering an infinitely divisible measure from its canonical Lévy triplet. -/
theorem levyKhintchineSemigroup_ofInfinitelyDivisible {μ : Measure (EuclideanSpace ℝ (Fin d))}
    (hμ : IsInfinitelyDivisible μ) :
    levyKhintchineSemigroup (LevyTriplet.ofInfinitelyDivisible hμ) 1 = μ :=
  (existsUnique_levyTriplet_of_isInfinitelyDivisible hμ).exists.choose_spec.symm

/-- The Lévy–Khintchine exponent of `LevyTriplet.ofInfinitelyDivisible hμ` equals
`hμ.logCharFun`. -/
theorem levyKhintchineExponent_ofInfinitelyDivisible {μ : Measure (EuclideanSpace ℝ (Fin d))}
    (hμ : IsInfinitelyDivisible μ) :
    levyKhintchineExponent (LevyTriplet.ofInfinitelyDivisible hμ) = hμ.logCharFun :=
  hμ.logCharFun_eq (continuous_levyKhintchineExponent _) (levyKhintchineExponent_zero _) fun u ↦ by
    have h1 := levyKhintchineSemigroup_ofInfinitelyDivisible hμ
    conv_lhs => rw [← h1]
    rw [charFun_levyKhintchineSemigroup, NNReal.coe_one, Complex.ofReal_one, one_mul]

/-- Characteristic function formula in terms of `LevyTriplet.ofInfinitelyDivisible`. -/
theorem charFun_eq_exp_ofInfinitelyDivisible {μ : Measure (EuclideanSpace ℝ (Fin d))}
    (hμ : IsInfinitelyDivisible μ) (u : EuclideanSpace ℝ (Fin d)) :
    charFun μ u =
      Complex.exp (levyKhintchineExponent (LevyTriplet.ofInfinitelyDivisible hμ) u) := by
  rw [levyKhintchineExponent_ofInfinitelyDivisible hμ, hμ.exp_logCharFun]

/-- Uniqueness characterization of `LevyTriplet.ofInfinitelyDivisible`. -/
theorem ofInfinitelyDivisible_eq {μ : Measure (EuclideanSpace ℝ (Fin d))}
    (hμ : IsInfinitelyDivisible μ) {τ : LevyTriplet d} (hτ : μ = levyKhintchineSemigroup τ 1) :
    LevyTriplet.ofInfinitelyDivisible hμ = τ :=
  (existsUnique_levyTriplet_of_isInfinitelyDivisible hμ).unique
    (existsUnique_levyTriplet_of_isInfinitelyDivisible hμ).exists.choose_spec hτ

@[simp, grind =]
theorem ofInfinitelyDivisible_levyKhintchineSemigroup_one (τ : LevyTriplet d) :
    LevyTriplet.ofInfinitelyDivisible (isInfinitelyDivisible_levyKhintchineSemigroup τ 1) = τ :=
  ofInfinitelyDivisible_eq _ rfl

end LevyKhintchineTheorem

/-! ### Gaussian + pure-jump decomposition and linear functoriality -/

section PureJumpAndLinearMap

variable {d m : ℕ}

/-- An infinitely divisible probability measure on $\mathbb{R}^d$ is *pure-jump* (class
$\mathrm{ID}_p$) if it is the time-$1$ marginal of a Lévy triplet with zero Gaussian covariance. -/
def IsPureJumpInfDiv (μ : Measure (EuclideanSpace ℝ (Fin d))) : Prop :=
  ∃ τ : LevyTriplet d, τ.cov = 0 ∧ μ = levyKhintchineSemigroup τ 1

/-- Defining equation for `ProbabilityTheory.IsPureJumpInfDiv`. -/
theorem isPureJumpInfDiv_def (μ : Measure (EuclideanSpace ℝ (Fin d))) :
    IsPureJumpInfDiv μ ↔ ∃ τ : LevyTriplet d, τ.cov = 0 ∧ μ = levyKhintchineSemigroup τ 1 := Iff.rfl

@[simp, grind =]
theorem isPureJumpInfDiv_iff (μ : Measure (EuclideanSpace ℝ (Fin d))) :
    IsPureJumpInfDiv μ ↔ ∃ τ : LevyTriplet d, τ.cov = 0 ∧ μ = levyKhintchineSemigroup τ 1 := Iff.rfl

/-- Every pure-jump infinitely divisible measure is infinitely divisible. -/
theorem IsPureJumpInfDiv.isInfinitelyDivisible {μ : Measure (EuclideanSpace ℝ (Fin d))}
    (hμ : IsPureJumpInfDiv μ) : IsInfinitelyDivisible μ :=
  let ⟨τ, _, hτ⟩ := hμ; hτ ▸ isInfinitelyDivisible_levyKhintchineSemigroup τ 1

/-- An infinitely divisible measure is pure-jump iff its canonical Gaussian covariance vanishes. -/
theorem isPureJumpInfDiv_iff_cov_eq_zero {μ : Measure (EuclideanSpace ℝ (Fin d))}
    (hμ : IsInfinitelyDivisible μ) :
    IsPureJumpInfDiv μ ↔ (LevyTriplet.ofInfinitelyDivisible hμ).cov = 0 :=
  ⟨fun ⟨_, hcov, hτ⟩ ↦ by rw [ofInfinitelyDivisible_eq hμ hτ, hcov],
    fun hcov ↦ ⟨_, hcov, (levyKhintchineSemigroup_ofInfinitelyDivisible hμ).symm⟩⟩

/-- **Gaussian + pure-jump factorization**: every infinitely divisible probability measure $\mu$ on
$\mathbb{R}^d$ factors as $\mu = \mathcal{N}(0, Q) \ast \pi$ with $Q$ positive-semidefinite and
$\pi$ pure-jump infinitely divisible. -/
theorem IsInfinitelyDivisible.exists_gaussian_conv_pureJump
    {μ : Measure (EuclideanSpace ℝ (Fin d))} (hμ : IsInfinitelyDivisible μ) :
    ∃ Q : Matrix (Fin d) (Fin d) ℝ, Q.PosSemidef ∧
      ∃ π : Measure (EuclideanSpace ℝ (Fin d)),
        IsPureJumpInfDiv π ∧ μ = multivariateGaussian 0 Q ∗ π := by
  set τ := LevyTriplet.ofInfinitelyDivisible hμ
  let τp : LevyTriplet d := ⟨τ.drift, 0, Matrix.PosSemidef.zero, τ.levyMeasure, τ.isLevyMeasure⟩
  have hadd : (LevyTriplet.gaussian 0 τ.cov τ.cov_posSemidef).add τp = τ := by ext : 1 <;> simp [τp]
  refine ⟨τ.cov, τ.cov_posSemidef, levyKhintchineSemigroup τp 1, ⟨τp, rfl, rfl⟩, ?_⟩
  conv_lhs =>
    rw [← levyKhintchineSemigroup_ofInfinitelyDivisible hμ]
    change levyKhintchineSemigroup τ 1; rw [← hadd]
  rw [levyKhintchineSemigroup_add, levyKhintchineSemigroup_gaussian]; simp

/-- Uniqueness of the Gaussian + pure-jump factorization $\mu = \mathcal{N}(0, Q) \ast \pi$. -/
theorem gaussian_conv_pureJump_unique {Q₁ Q₂ : Matrix (Fin d) (Fin d) ℝ}
    (hQ₁ : Q₁.PosSemidef) (hQ₂ : Q₂.PosSemidef) {π₁ π₂ : Measure (EuclideanSpace ℝ (Fin d))}
    (hπ₁ : IsPureJumpInfDiv π₁) (hπ₂ : IsPureJumpInfDiv π₂)
    (heq : multivariateGaussian 0 Q₁ ∗ π₁ = multivariateGaussian 0 Q₂ ∗ π₂) :
    Q₁ = Q₂ ∧ π₁ = π₂ := by
  obtain ⟨τ₁, hcov₁, rfl⟩ := hπ₁; obtain ⟨τ₂, hcov₂, rfl⟩ := hπ₂
  have hconv : ∀ (Q : Matrix (Fin d) (Fin d) ℝ) (hQ : Q.PosSemidef) (τ : LevyTriplet d),
      multivariateGaussian 0 Q ∗ levyKhintchineSemigroup τ 1 =
        levyKhintchineSemigroup ((LevyTriplet.gaussian 0 Q hQ).add τ) 1 := fun _ _ _ ↦ by
    rw [levyKhintchineSemigroup_add, levyKhintchineSemigroup_gaussian]; simp
  rw [hconv Q₁ hQ₁ τ₁, hconv Q₂ hQ₂ τ₂] at heq
  have htri : (LevyTriplet.gaussian 0 Q₁ hQ₁).add τ₁ = (LevyTriplet.gaussian 0 Q₂ hQ₂).add τ₂ := by
    rw [← ofInfinitelyDivisible_levyKhintchineSemigroup_one
      ((LevyTriplet.gaussian 0 Q₁ hQ₁).add τ₁)]
    exact ofInfinitelyDivisible_eq (isInfinitelyDivisible_levyKhintchineSemigroup _ 1) heq
  exact ⟨by simpa [hcov₁, hcov₂] using congrArg LevyTriplet.cov htri,
    congrArg (levyKhintchineSemigroup · 1) <| LevyTriplet.ext
      (by simpa using congrArg LevyTriplet.drift htri) (hcov₁.trans hcov₂.symm)
      (by simpa using congrArg LevyTriplet.levyMeasure htri)⟩

/-- The pushforward of a Lévy measure along a linear map $L : \mathbb{R}^d \to \mathbb{R}^m$,
restricted to $\mathbb{R}^m \setminus \{0\}$, is a Lévy measure. -/
theorem IsLevyMeasure.map_linearMap {ν : Measure (EuclideanSpace ℝ (Fin d))}
    (hν : IsLevyMeasure ν) (L : EuclideanSpace ℝ (Fin d) →ₗ[ℝ] EuclideanSpace ℝ (Fin m)) :
    IsLevyMeasure ((ν.map L).restrict {(0 : EuclideanSpace ℝ (Fin m))}ᶜ) := by
  let Lc : EuclideanSpace ℝ (Fin d) →L[ℝ] EuclideanSpace ℝ (Fin m) :=
    ⟨L, L.continuous_of_finiteDimensional⟩
  set M : ℝ := max ‖Lc‖ 1
  refine ⟨by rw [Measure.restrict_apply isClosed_singleton.measurableSet]; simp, ?_⟩
  calc _ ≤ ∫⁻ y, ENNReal.ofReal (min (‖y‖ ^ 2) 1) ∂(ν.map L) := setLIntegral_le_lintegral _ _
    _ = ∫⁻ z, ENNReal.ofReal (min (‖L z‖ ^ 2) 1) ∂ν :=
        lintegral_map (by fun_prop) L.continuous_of_finiteDimensional.measurable
    _ ≤ ∫⁻ z, ENNReal.ofReal (M ^ 2 * min (‖z‖ ^ 2) 1) ∂ν :=
        lintegral_mono fun z ↦ ENNReal.ofReal_le_ofReal <| by
          have hM : ‖L z‖ ≤ M * ‖z‖ := (Lc.le_opNorm z).trans
            (mul_le_mul_of_nonneg_right (le_max_left _ _) (norm_nonneg z))
          rw [mul_min_of_nonneg _ _ (sq_nonneg M), mul_one]
          exact min_le_min ((pow_le_pow_left₀ (norm_nonneg _) hM 2).trans_eq (mul_pow _ _ _))
            (by nlinarith [le_max_right ‖Lc‖ (1 : ℝ)])
    _ = ENNReal.ofReal (M ^ 2) * ∫⁻ z, ENNReal.ofReal (min (‖z‖ ^ 2) 1) ∂ν := by
        simp_rw [ENNReal.ofReal_mul (sq_nonneg M)]; exact lintegral_const_mul _ (by fun_prop)
    _ < ⊤ := ENNReal.mul_lt_top ENNReal.ofReal_lt_top hν.2

private lemma inner_linearMap_eq_transpose
    (L : EuclideanSpace ℝ (Fin d) →ₗ[ℝ] EuclideanSpace ℝ (Fin m))
    (x : EuclideanSpace ℝ (Fin d)) (v : EuclideanSpace ℝ (Fin m)) :
    ⟪L x, v⟫ = ⟪x, WithLp.toLp 2
      ((Matrix.of fun i j ↦ L (EuclideanSpace.single j (1 : ℝ)) i)ᵀ.mulVec v.ofLp)⟫ := by
  have hLx : ∀ i, L x i = ∑ j : Fin d, L (EuclideanSpace.single j (1 : ℝ)) i * x j := fun i ↦ by
    conv_lhs => rw [euclid_eq_sum_single x, map_sum]
    rw [WithLp.ofLp_sum, Finset.sum_apply]
    exact Finset.sum_congr rfl fun _ _ ↦ by rw [map_smul, PiLp.smul_apply, smul_eq_mul, mul_comm]
  rw [PiLp.inner_apply, PiLp.inner_apply]; simp only [hLx, Matrix.mulVec, dotProduct,
    Matrix.transpose_apply, Matrix.of_apply, RCLike.inner_apply, conj_trivial, Finset.mul_sum,
    Finset.sum_mul]; rw [Finset.sum_comm]
  exact Finset.sum_congr rfl fun _ _ ↦ Finset.sum_congr rfl fun _ _ ↦ by ring

private lemma integrable_linearMap_drift_correction {ν : Measure (EuclideanSpace ℝ (Fin d))}
    (hν : IsLevyMeasure ν) (L : EuclideanSpace ℝ (Fin d) →ₗ[ℝ] EuclideanSpace ℝ (Fin m)) :
    Integrable (fun z : EuclideanSpace ℝ (Fin d) ↦
      (1 / (1 + ‖L z‖ ^ 2) - 1 / (1 + ‖z‖ ^ 2)) • L z) ν := by
  have hLc : Continuous L := L.continuous_of_finiteDimensional
  let Lc : EuclideanSpace ℝ (Fin d) →L[ℝ] EuclideanSpace ℝ (Fin m) := ⟨L, hLc⟩
  set M : ℝ := max ‖Lc‖ 1
  have hMn : ∀ z, ‖L z‖ ≤ M * ‖z‖ := fun z ↦
    (Lc.le_opNorm z).trans (mul_le_mul_of_nonneg_right (le_max_left _ _) (norm_nonneg z))
  have hcont : Continuous fun z : EuclideanSpace ℝ (Fin d) ↦
      (1 / (1 + ‖L z‖ ^ 2) - 1 / (1 + ‖z‖ ^ 2)) • L z :=
    ((continuous_const.div (continuous_const.add ((continuous_norm.comp hLc).pow 2))
      fun z ↦ (by positivity : (0 : ℝ) < 1 + ‖L z‖ ^ 2).ne').sub
      (continuous_const.div (continuous_const.add (continuous_norm.pow 2))
        fun z ↦ (by positivity : (0 : ℝ) < 1 + ‖z‖ ^ 2).ne')).smul hLc
  refine (hν.integrable_min_one_norm_sq.const_mul (M * (1 + M ^ 2))).mono'
    hcont.aestronglyMeasurable (ae_of_all _ fun z ↦ ?_)
  have h1 : 0 < 1 + ‖L z‖ ^ 2 := by positivity
  have h2 : 0 < 1 + ‖z‖ ^ 2 := by positivity
  rw [norm_smul, Real.norm_eq_abs, show 1 / (1 + ‖L z‖ ^ 2) - 1 / (1 + ‖z‖ ^ 2) =
    (‖z‖ ^ 2 - ‖L z‖ ^ 2) / ((1 + ‖L z‖ ^ 2) * (1 + ‖z‖ ^ 2)) by field_simp [h1.ne', h2.ne']; ring,
    abs_div, abs_of_pos (mul_pos h1 h2)]
  have hsq : ‖L z‖ ^ 2 ≤ M ^ 2 * ‖z‖ ^ 2 :=
    (pow_le_pow_left₀ (norm_nonneg _) (hMn z) 2).trans_eq (mul_pow _ _ _)
  have habs : |‖z‖ ^ 2 - ‖L z‖ ^ 2| ≤ (1 + M ^ 2) * ‖z‖ ^ 2 :=
    abs_le.mpr ⟨by nlinarith [sq_nonneg ‖z‖, sq_nonneg ‖L z‖],
      by nlinarith [sq_nonneg ‖z‖, sq_nonneg ‖L z‖]⟩
  by_cases hz : ‖z‖ ≤ 1
  · rw [min_eq_right (by nlinarith [norm_nonneg z])]
    have hden : 1 ≤ (1 + ‖L z‖ ^ 2) * (1 + ‖z‖ ^ 2) := by nlinarith [sq_nonneg ‖z‖, sq_nonneg ‖L z‖]
    have hLz : ‖L z‖ ≤ M * 1 := (hMn z).trans (mul_le_mul_of_nonneg_left hz (by positivity))
    exact ((mul_le_mul_of_nonneg_right (div_le_self (abs_nonneg _) hden) (norm_nonneg _)).trans
      (mul_le_mul habs hLz (norm_nonneg _) (by positivity))).trans_eq (by ring)
  · rw [min_eq_left (by nlinarith [not_le.mp hz]), mul_one,
      show |‖z‖ ^ 2 - ‖L z‖ ^ 2| / ((1 + ‖L z‖ ^ 2) * (1 + ‖z‖ ^ 2)) * ‖L z‖ =
        (|‖z‖ ^ 2 - ‖L z‖ ^ 2| / (1 + ‖z‖ ^ 2)) * (‖L z‖ / (1 + ‖L z‖ ^ 2)) by
        field_simp [h1.ne', h2.ne']]
    have hb1 : |‖z‖ ^ 2 - ‖L z‖ ^ 2| / (1 + ‖z‖ ^ 2) ≤ 1 + M ^ 2 :=
      (div_le_iff₀ h2).mpr (habs.trans (by nlinarith [sq_nonneg M]))
    have hb2 : ‖L z‖ / (1 + ‖L z‖ ^ 2) ≤ 1 :=
      (div_le_one h1).mpr (by nlinarith [sq_nonneg (‖L z‖ - 1)])
    have hM1 : 1 ≤ M := le_max_right _ _
    nlinarith [div_nonneg (abs_nonneg (‖z‖ ^ 2 - ‖L z‖ ^ 2)) h2.le,
      div_nonneg (norm_nonneg (L z)) h1.le]

/-- Pushforward of a Lévy triplet $\tau = (b, Q, \nu)$ along a linear map
$L : \mathbb{R}^d \to \mathbb{R}^m$ (Sato Proposition 11.10). -/
def LevyTriplet.mapLinear (τ : LevyTriplet d)
    (L : EuclideanSpace ℝ (Fin d) →ₗ[ℝ] EuclideanSpace ℝ (Fin m)) : LevyTriplet m where
  drift := L τ.drift + ∫ z, (1 / (1 + ‖L z‖ ^ 2) - 1 / (1 + ‖z‖ ^ 2)) • L z ∂τ.levyMeasure
  cov := (Matrix.of fun i j ↦ L (EuclideanSpace.single j (1 : ℝ)) i) * τ.cov *
    (Matrix.of fun i j ↦ L (EuclideanSpace.single j (1 : ℝ)) i)ᵀ
  cov_posSemidef := by
    simpa [Matrix.conjTranspose_eq_transpose_of_trivial] using
      τ.cov_posSemidef.mul_mul_conjTranspose_same
        (Matrix.of fun i j ↦ L (EuclideanSpace.single j (1 : ℝ)) i)
  levyMeasure := (τ.levyMeasure.map L).restrict {(0 : EuclideanSpace ℝ (Fin m))}ᶜ
  isLevyMeasure := τ.isLevyMeasure.map_linearMap L

@[simp, grind =] theorem LevyTriplet.mapLinear_drift (τ : LevyTriplet d)
    (L : EuclideanSpace ℝ (Fin d) →ₗ[ℝ] EuclideanSpace ℝ (Fin m)) : (τ.mapLinear L).drift =
      L τ.drift + ∫ z, (1 / (1 + ‖L z‖ ^ 2) - 1 / (1 + ‖z‖ ^ 2)) • L z ∂τ.levyMeasure := rfl

@[simp, grind =] theorem LevyTriplet.mapLinear_cov (τ : LevyTriplet d)
    (L : EuclideanSpace ℝ (Fin d) →ₗ[ℝ] EuclideanSpace ℝ (Fin m)) : (τ.mapLinear L).cov =
      (Matrix.of fun i j ↦ L (EuclideanSpace.single j (1 : ℝ)) i) * τ.cov *
        (Matrix.of fun i j ↦ L (EuclideanSpace.single j (1 : ℝ)) i)ᵀ := rfl

@[simp, grind =] theorem LevyTriplet.mapLinear_levyMeasure (τ : LevyTriplet d)
    (L : EuclideanSpace ℝ (Fin d) →ₗ[ℝ] EuclideanSpace ℝ (Fin m)) : (τ.mapLinear L).levyMeasure =
      (τ.levyMeasure.map L).restrict {(0 : EuclideanSpace ℝ (Fin m))}ᶜ := rfl

/-- Transformation of the Lévy–Khintchine exponent under a linear map
$L : \mathbb{R}^d \to \mathbb{R}^m$. -/
theorem levyKhintchineExponent_mapLinear (τ : LevyTriplet d)
    (L : EuclideanSpace ℝ (Fin d) →ₗ[ℝ] EuclideanSpace ℝ (Fin m))
    (v : EuclideanSpace ℝ (Fin m)) :
    levyKhintchineExponent (τ.mapLinear L) v =
      levyKhintchineExponent τ (WithLp.toLp 2
        ((Matrix.of fun i j ↦ L (EuclideanSpace.single j (1 : ℝ)) i)ᵀ.mulVec v.ofLp)) := by
  set A : Matrix (Fin m) (Fin d) ℝ := Matrix.of fun i j ↦ L (EuclideanSpace.single j (1 : ℝ)) i
  set u : EuclideanSpace ℝ (Fin d) := WithLp.toLp 2 (Aᵀ.mulVec v.ofLp)
  have hLm := L.continuous_of_finiteDimensional.measurable.aemeasurable (μ := τ.levyMeasure)
  have hquad : v.ofLp ⬝ᵥ (A * τ.cov * Aᵀ).mulVec v.ofLp = u.ofLp ⬝ᵥ τ.cov.mulVec u.ofLp := by
    rw [Matrix.mul_assoc, ← Matrix.mulVec_mulVec, ← Matrix.mulVec_mulVec,
      Matrix.dotProduct_mulVec, ← Matrix.mulVec_transpose]
  have hcorr := integrable_linearMap_drift_correction τ.isLevyMeasure L
  have hr : Integrable (fun z ↦ (1 / (1 + ‖L z‖ ^ 2) - 1 / (1 + ‖z‖ ^ 2)) * ⟪L z, v⟫)
      τ.levyMeasure := by
    simpa [innerSL_apply_apply, real_inner_smul_right, real_inner_comm] using
      (innerSL ℝ (E := EuclideanSpace ℝ (Fin m)) v).integrable_comp hcorr
  have h1 : Integrable (fun z ↦
      (((1 / (1 + ‖L z‖ ^ 2) - 1 / (1 + ‖z‖ ^ 2)) * ⟪L z, v⟫ : ℝ) : ℂ) * Complex.I)
      τ.levyMeasure := hr.ofReal.mul_const Complex.I
  have hpt : ∀ z, ((((1 / (1 + ‖L z‖ ^ 2) - 1 / (1 + ‖z‖ ^ 2)) * ⟪L z, v⟫ : ℝ) : ℂ) * Complex.I) +
      levyKhintchineKernel v (L z) = levyKhintchineKernel u z := fun z ↦ by
    rw [levyKhintchineKernel_def, levyKhintchineKernel_def, inner_linearMap_eq_transpose L z v]
    push_cast; ring
  have h2 : Integrable (fun z ↦ levyKhintchineKernel v (L z)) τ.levyMeasure := by
    rw [show (fun z ↦ levyKhintchineKernel v (L z)) = fun z ↦ levyKhintchineKernel u z -
        ((((1 / (1 + ‖L z‖ ^ 2) - 1 / (1 + ‖z‖ ^ 2)) * ⟪L z, v⟫ : ℝ) : ℂ) * Complex.I) by
      funext z; linear_combination hpt z]
    exact (integrable_levyKhintchineKernel τ.isLevyMeasure u).sub h1
  have hjump : ∫ y, levyKhintchineKernel v y ∂((τ.levyMeasure.map L).restrict {0}ᶜ) =
      ∫ z, levyKhintchineKernel v (L z) ∂τ.levyMeasure := by
    have hki := (integrable_map_measure (continuous_levyKhintchineKernel v).aestronglyMeasurable
      hLm).mpr h2
    have hcompl := integral_add_compl (s := {(0 : EuclideanSpace ℝ (Fin m))})
      isClosed_singleton.measurableSet hki
    rw [setIntegral_eq_zero_of_forall_eq_zero fun y hy ↦ by
        rw [Set.mem_singleton_iff.mp hy, levyKhintchineKernel_zero_right], zero_add] at hcompl
    rw [hcompl, integral_map hLm (continuous_levyKhintchineKernel v).aestronglyMeasurable]
  have hcomb : (((∫ z, (1 / (1 + ‖L z‖ ^ 2) - 1 / (1 + ‖z‖ ^ 2)) * ⟪L z, v⟫ ∂τ.levyMeasure : ℝ) : ℂ)
      * Complex.I) + ∫ z, levyKhintchineKernel v (L z) ∂τ.levyMeasure =
      ∫ z, levyKhintchineKernel u z ∂τ.levyMeasure := by
    rw [← integral_complex_ofReal, ← integral_mul_const, ← integral_add h1 h2]
    exact integral_congr_ae (ae_of_all _ hpt)
  have hic : ⟪∫ z, (1 / (1 + ‖L z‖ ^ 2) - 1 / (1 + ‖z‖ ^ 2)) • L z ∂τ.levyMeasure, v⟫ =
      ∫ z, (1 / (1 + ‖L z‖ ^ 2) - 1 / (1 + ‖z‖ ^ 2)) * ⟪L z, v⟫ ∂τ.levyMeasure := by
    simpa [innerSL_apply_apply, real_inner_smul_right, real_inner_comm] using
      ((innerSL ℝ (E := EuclideanSpace ℝ (Fin m)) v).integral_comp_comm hcorr).symm
  rw [levyKhintchineExponent_def, levyKhintchineExponent_def, LevyTriplet.mapLinear_drift,
    LevyTriplet.mapLinear_cov, LevyTriplet.mapLinear_levyMeasure, inner_add_left,
    inner_linearMap_eq_transpose L τ.drift v, hic, hquad, hjump]
  push_cast; linear_combination hcomb

/-- **Linear pushforward of a Lévy–Khintchine semigroup**:
$(P_t^\tau) \circ L^{-1} = P_t^{L_*\tau}$. -/
theorem levyKhintchineSemigroup_map_linearMap (τ : LevyTriplet d)
    (L : EuclideanSpace ℝ (Fin d) →ₗ[ℝ] EuclideanSpace ℝ (Fin m)) (t : ℝ≥0) :
    (levyKhintchineSemigroup τ t).map L = levyKhintchineSemigroup (τ.mapLinear L) t := by
  have hLm := L.continuous_of_finiteDimensional.measurable.aemeasurable
    (μ := levyKhintchineSemigroup τ t)
  have : IsProbabilityMeasure ((levyKhintchineSemigroup τ t).map L) :=
    (Measure.isProbabilityMeasure_map_iff hLm).mpr inferInstance
  refine levyKhintchineSemigroup_eq_of_charFun fun v ↦ ?_
  rw [charFun_apply, integral_map hLm (by fun_prop)]; simp_rw [inner_linearMap_eq_transpose L _ v]
  rw [← charFun_apply, charFun_levyKhintchineSemigroup, levyKhintchineExponent_mapLinear]

/-- Linear pushforwards preserve infinite divisibility on Euclidean spaces. -/
theorem IsInfinitelyDivisible.map_linearMap {μ : Measure (EuclideanSpace ℝ (Fin d))}
    (hμ : IsInfinitelyDivisible μ) (L : EuclideanSpace ℝ (Fin d) →ₗ[ℝ] EuclideanSpace ℝ (Fin m)) :
    IsInfinitelyDivisible (μ.map L) :=
  hμ.map L.toAddMonoidHom L.continuous_of_finiteDimensional.measurable

/-- Linear pushforwards preserve pure-jump infinite divisibility on Euclidean spaces. -/
theorem IsPureJumpInfDiv.map_linearMap {μ : Measure (EuclideanSpace ℝ (Fin d))}
    (hμ : IsPureJumpInfDiv μ) (L : EuclideanSpace ℝ (Fin d) →ₗ[ℝ] EuclideanSpace ℝ (Fin m)) :
    IsPureJumpInfDiv (μ.map L) := by
  obtain ⟨τ, hcov, rfl⟩ := hμ
  exact ⟨τ.mapLinear L, by rw [LevyTriplet.mapLinear_cov, hcov, Matrix.mul_zero, Matrix.zero_mul],
    levyKhintchineSemigroup_map_linearMap τ L 1⟩

end PureJumpAndLinearMap

/-! ### Non-vacuity and separation witnesses -/

section Witnesses

variable {d : ℕ}

/-- Every multivariate Gaussian distribution with positive-semidefinite covariance is infinitely
divisible. -/
theorem isInfinitelyDivisible_multivariateGaussian (b : EuclideanSpace ℝ (Fin d))
    {Q : Matrix (Fin d) (Fin d) ℝ} (hQ : Q.PosSemidef) :
    IsInfinitelyDivisible (multivariateGaussian b Q) := by
  simpa [levyKhintchineSemigroup_gaussian] using
    isInfinitelyDivisible_levyKhintchineSemigroup (LevyTriplet.gaussian b Q hQ) 1

/-- Positive witness: the standard Gaussian distribution on $\mathbb{R}^d$ is infinitely
divisible. -/
theorem isInfinitelyDivisible_stdGaussian (d : ℕ) :
    IsInfinitelyDivisible (stdGaussian (EuclideanSpace ℝ (Fin d))) := by
  rw [← levyKhintchineSemigroup_stdGaussian d]
  exact isInfinitelyDivisible_levyKhintchineSemigroup _ 1

/-- Every compound Poisson distribution with finite jump intensity $\nu$ satisfying $\nu(\{0\}) = 0$
is pure-jump infinitely divisible. -/
theorem isPureJumpInfDiv_compoundPoisson (ν : Measure (EuclideanSpace ℝ (Fin d)))
    [IsFiniteMeasure ν] (h0 : ν {0} = 0) : IsPureJumpInfDiv (compoundPoissonSemigroup ν 1) :=
  ⟨LevyTriplet.compoundPoisson ν h0, LevyTriplet.compoundPoisson_cov ν h0,
    (levyKhintchineSemigroup_compoundPoisson ν h0 1).symm⟩

/-- Positive witness for `IsPureJumpInfDiv`: the unit-rate compound Poisson distribution with jumps
at $e_0 \in \mathbb{R}^1$ is pure-jump infinitely divisible. -/
theorem isPureJumpInfDiv_compoundPoisson_unit :
    IsPureJumpInfDiv
      (compoundPoissonSemigroup (Measure.dirac (EuclideanSpace.single (0 : Fin 1) (1 : ℝ))) 1) :=
  isPureJumpInfDiv_compoundPoisson _ <| (isLevyMeasure_dirac fun h ↦ by
    have h0 := congrArg (fun x : EuclideanSpace ℝ (Fin 1) ↦ x 0) h
    simp at h0).measure_singleton_zero

/-- Negative witness for `IsInfinitelyDivisible`: the symmetric Bernoulli law
$\frac{1}{2}\delta_0 + \frac{1}{2}\delta_{e_0}$ on $\mathbb{R}^1$ has characteristic function
vanishing at $\pi e_0$, hence is not infinitely divisible. -/
theorem not_isInfinitelyDivisible_symmBernoulli :
    ¬ IsInfinitelyDivisible
      ((1 / 2 : ℝ≥0∞) • Measure.dirac (0 : EuclideanSpace ℝ (Fin 1)) +
        (1 / 2 : ℝ≥0∞) • Measure.dirac (EuclideanSpace.single (0 : Fin 1) (1 : ℝ))) := by
  intro h; set u : EuclideanSpace ℝ (Fin 1) := EuclideanSpace.single (0 : Fin 1) Real.pi
  apply h.charFun_ne_zero u
  have := isFiniteMeasure_smul_of_ne_top (by norm_num : (1 / 2 : ℝ≥0∞) ≠ ⊤)
    (Measure.dirac (0 : EuclideanSpace ℝ (Fin 1)))
  have := isFiniteMeasure_smul_of_ne_top (by norm_num : (1 / 2 : ℝ≥0∞) ≠ ⊤)
    (Measure.dirac (EuclideanSpace.single (0 : Fin 1) (1 : ℝ)))
  rw [charFun_apply, integral_add_measure (integrable_cexp_inner _ u) (integrable_cexp_inner _ u),
    integral_smul_measure, integral_smul_measure, integral_dirac, integral_dirac, inner_zero_left,
    show ⟪EuclideanSpace.single (0 : Fin 1) (1 : ℝ), u⟫ = Real.pi by
      rw [EuclideanSpace.inner_single_right]; simp,
    Complex.ofReal_zero, zero_mul, Complex.exp_zero, Complex.exp_pi_mul_I]
  simp [Complex.real_smul]

end Witnesses

end ProbabilityTheory
