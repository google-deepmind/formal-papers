/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The PaperLib contributors
-/
module

public import PaperLib.NumberTheory.ClassFieldHecke.HeckeAnalytic.GrossencharacterMellin
public import PaperLib.NumberTheory.ClassFieldHecke.HeckeAnalytic.UnitaryHeckeWeight
public import Mathlib.NumberTheory.LSeries.AbstractFuncEq
public import TauCeti.Analysis.Complex.GrowthOrder.Logarithmic
public import TauCeti.NumberTheory.LFunctions.DedekindZeta.UnitQuotient
public import TauCeti.NumberTheory.NumberField.CanonicalEmbedding.TraceDual

import TauCeti.Analysis.SpecialFunctions.Gamma.Reciprocal.Growth
import TauCeti.NumberTheory.ArithmeticDirichletSeries.Convergence
import TauCeti.NumberTheory.ArithmeticDirichletSeries.Trivial
import TauCeti.NumberTheory.NumberField.CanonicalEmbedding.PoissonSummation.Basic
import TauCeti.NumberTheory.NumberField.CanonicalEmbedding.PoissonSummation.Pi

/-!
# Archimedean gamma-factor, Mellin strip, and lattice-scaling estimates

Complex-analytic and archimedean estimates supporting polynomial vertical-strip bounds for unitary
Hecke L-functions:

* `norm_LSeries_unitary_le_of_re_ge`: tail dominance on `Re s ≥ σ > 1`.
* `harmonicPlaceDeg_neg_m`, `harmonicDeg_neg_m`, `archWeight_neg_m`,
  `harmonicPoly_traceToEuclidean_smul`, `archChar_neg_eq_inv`,
  `mixedInner_unit_smul_traceToEuclidean`, `archWeight_surfaceScale`: archimedean symmetries.
* `norm_heckeGammaFactor_one_sub_mul_inv_le`, `orderLE_heckeGammaFactor_inv`,
  `differentiable_heckeGammaFactor_inv`, `heckeGammaFactor_zero_inv_eq_zero`: Stirling-type
  ratios, growth order `≤ 1`, and holomorphy for reciprocal Hecke gamma factors.
* `exists_pnat_mul_fractionalIdeal_eq_coeIdeal`, `tsum_idealSet_rpow_le`,
  `exists_strip_Λ₀_bound`, `stripCosetWeight`, `stripTheta_inv`, `stripWeightedFEPair`:
  dual lattice scaling, weighted Poisson transformation, and vertical-strip Mellin bounds.

## Main declarations

* `HeckeAnalytic.norm_LSeries_unitary_le_of_re_ge`
* `HeckeAnalytic.norm_heckeGammaFactor_one_sub_mul_inv_le`
* `HeckeAnalytic.exists_pnat_mul_fractionalIdeal_eq_coeIdeal`
* `HeckeAnalytic.archChar_neg_eq_inv`
* `HeckeAnalytic.archWeight_surfaceScale`
* `HeckeAnalytic.tsum_idealSet_rpow_le`
* `HeckeAnalytic.exists_strip_Λ₀_bound`
* `HeckeAnalytic.orderLE_heckeGammaFactor_inv`
* `HeckeAnalytic.differentiable_heckeGammaFactor_inv`
* `HeckeAnalytic.stripCosetWeight`
* `HeckeAnalytic.stripTheta_inv`
* `HeckeAnalytic.stripWeightedFEPair`
-/

public noncomputable section

open Asymptotics Bornology Complex Filter IsDedekindDomain MeasureTheory NumberField
  NumberField.InfinitePlace NumberField.mixedEmbedding NumberField.mixedEmbedding.fundamentalCone
  NumberField.Units Set Submodule TauCeti TauCeti.GlobalNumberFields
  TauCeti.GlobalNumberFields.HeckeCharacter TauCeti.LFunctions
  TauCeti.NumberField.mixedEmbedding Topology

open scoped ComplexConjugate nonZeroDivisors NumberField Pointwise

namespace HeckeAnalytic

attribute [local instance] Classical.propDecidable

variable {K : Type*} [Field K] [NumberField K]

private theorem absNorm_pos_nz (J : (Ideal (𝓞 K))⁰) : 0 < Ideal.absNorm (J : Ideal (𝓞 K)) :=
  Nat.pos_of_ne_zero ((Ideal.absNorm_eq_zero_iff (I := (J : Ideal (𝓞 K)))).not.mpr
    (nonZeroDivisors.coe_ne_zero J))

/-- On `Re s ≥ σ > 1`, the unitary Hecke L-series is bounded in norm by the ideal zeta sum
at `σ`. -/
theorem norm_LSeries_unitary_le_of_re_ge (χ : HeckeCharacter K) (hχ : χ.shift = 0)
    {σ : ℝ} (hσ : 1 < σ) {s : ℂ} (hs : σ ≤ s.re) :
    ‖LSeries (normCoeff K (unitaryHeckeWeight χ hχ).toIdealArithmeticFunction) s‖ ≤
      ∑' I : (Ideal (𝓞 K))⁰, (Ideal.absNorm (I : Ideal (𝓞 K)) : ℝ) ^ (-σ) := by
  have hsum_s := summable_idealTerm_of_unitary_of_one_lt_re (unitaryHeckeWeight χ hχ)
    (hσ.trans_le hs)
  rw [LSeries_normCoeff K hsum_s]
  refine (norm_tsum_le_tsum_norm hsum_s.norm).trans (Summable.tsum_le_tsum (fun I ↦ ?_)
    hsum_s.norm ((summable_absNorm_rpow_ideal_iff (K := K)).mpr hσ))
  rw [norm_idealTerm, Real.rpow_neg (Nat.cast_nonneg _), div_eq_mul_inv]
  have hw : ‖(unitaryHeckeWeight χ hχ).toIdealArithmeticFunction I‖ ≤ 1 := by
    rw [UnitaryIdealWeight.toIdealArithmeticFunction_apply]
    exact (unitaryHeckeWeight χ hχ).norm_le_one (I : Ideal (𝓞 K))
  have hN1 : (1 : ℝ) ≤ (Ideal.absNorm (I : Ideal (𝓞 K)) : ℝ) := by exact_mod_cast absNorm_pos_nz I
  exact (mul_le_mul hw (inv_anti₀ (Real.rpow_pos_of_pos (by linarith) _)
    (Real.rpow_le_rpow_of_exponent_le hN1 hs))
    (inv_nonneg.mpr (Real.rpow_nonneg (by linarith) _)) zero_le_one).trans_eq (one_mul _)

omit [NumberField K] in
/-- Negating the complex-place frequencies leaves `harmonicPlaceDeg` unchanged. -/
theorem harmonicPlaceDeg_neg_m (p : {w : InfinitePlace K // w.IsReal} → Bool)
    (m : {w : InfinitePlace K // w.IsComplex} → ℤ) (w : InfinitePlace K) :
    harmonicPlaceDeg p (-m) w = harmonicPlaceDeg p m w := by
  by_cases hw : w.IsReal
  · rw [harmonicPlaceDeg_isReal p (-m) ⟨w, hw⟩, harmonicPlaceDeg_isReal p m ⟨w, hw⟩]
  · rw [harmonicPlaceDeg_isComplex p (-m) ⟨w, not_isReal_iff_isComplex.mp hw⟩,
      harmonicPlaceDeg_isComplex p m ⟨w, not_isReal_iff_isComplex.mp hw⟩, Pi.neg_apply,
      Int.natAbs_neg]

/-- Negating the complex-place frequencies leaves the total `harmonicDeg` unchanged. -/
theorem harmonicDeg_neg_m (p : {w : InfinitePlace K // w.IsReal} → Bool)
    (m : {w : InfinitePlace K // w.IsComplex} → ℤ) : harmonicDeg p (-m) = harmonicDeg p m := by
  rw [harmonicDeg_eq_sum_add_sum, harmonicDeg_eq_sum_add_sum]
  exact congrArg _ (Finset.sum_congr rfl fun _ _ ↦ by simp)

/-- Negating the complex-place frequencies leaves `archWeight` unchanged. -/
theorem archWeight_neg_m (p : {w : InfinitePlace K // w.IsReal} → Bool)
    (m : {w : InfinitePlace K // w.IsComplex} → ℤ) (v : InfinitePlace K → ℝ) (y : realSpace K) :
    archWeight p (-m) v y = archWeight p m v y := by
  simp only [archWeight_def, harmonicPlaceDeg_neg_m]

/-- Polynomial bound along the vertical line `Re s = -1/2` for the ratio of dual to primal Hecke
gamma factors. -/
theorem norm_heckeGammaFactor_one_sub_mul_inv_le
    (p : {w : InfinitePlace K // w.IsReal} → Bool)
    (m : {w : InfinitePlace K // w.IsComplex} → ℤ) (v : InfinitePlace K → ℝ) :
    ∃ C > (0 : ℝ), ∀ s : ℂ, s.re = -1 / 2 →
      ‖heckeGammaFactor p (-m) (-v) (1 - s) * (heckeGammaFactor p m v s)⁻¹‖ ≤
        C * (|s.im| + 3) ^ Module.finrank ℚ K := by
  let Bw (w : InfinitePlace K) : ℝ :=
    (2 * Real.pi)⁻¹ ^ (mult w) * (1 + |v w| + (harmonicPlaceDeg p m w : ℝ) + 3) ^ (mult w)
  have hBw_pos (w : InfinitePlace K) : 0 < Bw w := by
    have : (0 : ℝ) < 1 + |v w| + (harmonicPlaceDeg p m w : ℝ) + 3 := by positivity
    dsimp only [Bw]; positivity
  refine ⟨∏ w : InfinitePlace K, Bw w, Finset.prod_pos fun w _ ↦ hBw_pos w, fun s hs ↦ ?_⟩
  rw [show heckeGammaFactor p (-m) (-v) (1 - s) = heckeGammaFactor p m (-v) (1 - s) by
      simp only [heckeGammaFactor_def, harmonicPlaceDeg_neg_m],
    heckeGammaFactor_def, heckeGammaFactor_def, ← Finset.prod_inv_distrib,
    ← Finset.prod_mul_distrib, norm_prod, ← sum_mult_eq (K := K), ← Finset.prod_pow_eq_pow_sum,
    ← Finset.prod_mul_distrib]
  refine Finset.prod_le_prod₀ (fun _ _ ↦ norm_nonneg _) fun w _ ↦ ?_
  set d : ℕ := harmonicPlaceDeg p m w
  set z : ℂ := (mult w : ℂ) * (s - I * (v w : ℂ)) + (d : ℂ)
  set w' : ℂ := (mult w : ℂ) * ((1 - s) - I * ((-v w : ℝ) : ℂ)) + (d : ℂ)
  have hconj : conj w' = z + (2 * (mult w : ℂ)) := by
    apply Complex.ext <;> simp [w', z, hs] <;> ring
  have hm1 : (1 : ℝ) ≤ (mult w : ℝ) := by exact_mod_cast one_le_mult (w := w)
  have hm2 : (mult w : ℝ) ≤ 2 := by
    by_cases hw : w.IsReal
    · rw [mult_isReal ⟨w, hw⟩]; norm_num
    · rw [mult_isComplex ⟨w, not_isReal_iff_isComplex.mp hw⟩]; norm_num
  have hz_im : |z.im| ≤ 2 * (|s.im| + |v w|) := by
    rw [show z.im = (mult w : ℝ) * (s.im - v w) by simp [z, add_im, mul_im, sub_im],
      abs_mul, abs_of_nonneg (Nat.cast_nonneg _)]
    nlinarith [abs_sub s.im (v w), abs_nonneg (s.im - v w)]
  have hnorm_z : ‖z‖ ≤ (1 + |v w| + (d : ℝ) + 3) * (|s.im| + 3) := by
    have hz_re : |z.re| ≤ (d : ℝ) + 1 := by
      rw [show z.re = (mult w : ℝ) * (-1 / 2) + (d : ℝ) by simp [z, hs, add_re, mul_re, sub_re],
        abs_le]; constructor <;> linarith
    nlinarith [norm_le_abs_re_add_abs_im z, abs_nonneg s.im, abs_nonneg (v w),
      Nat.cast_nonneg (α := ℝ) d]
  have hnorm_z2 : ‖z + 2‖ ≤ (1 + |v w| + (d : ℝ) + 3) * (|s.im| + 3) := by
    have hre : |(z + 2).re| ≤ (d : ℝ) + 3 := by
      rw [show (z + 2).re = (mult w : ℝ) * (-1 / 2) + (d : ℝ) + 2 by
        simp [z, hs, add_re, mul_re, sub_re], abs_le]; constructor <;> linarith
    have him : |(z + 2).im| = |z.im| := by simp
    nlinarith [norm_le_abs_re_add_abs_im (z + 2), abs_nonneg s.im, abs_nonneg (v w),
      Nat.cast_nonneg (α := ℝ) d]
  rw [norm_mul, norm_inv, show ‖Gammaℝ ((mult w : ℂ) * (1 - s - I * ↑((-v) w)) +
      ↑(harmonicPlaceDeg p m w))‖ = ‖Gammaℝ (z + (2 * (mult w : ℂ)))‖ by
    rw [← hconj, Gammaℝ_conj, norm_conj]; rfl]
  by_cases hGz : Gammaℝ z = 0
  · rw [hGz, norm_zero, inv_zero, mul_zero]
    exact mul_nonneg (hBw_pos w).le (pow_nonneg (by positivity) _)
  · have hz0 : z ≠ 0 := fun h0 ↦ hGz (by rw [h0]; exact Gammaℝ_eq_zero_iff.mpr ⟨0, by simp⟩)
    have hGne : ‖Gammaℝ z‖ ≠ 0 := norm_ne_zero_iff.mpr hGz
    by_cases hw : w.IsReal
    · dsimp only [Bw]; rw [mult_isReal ⟨w, hw⟩]; simp only [Nat.cast_one, mul_one, pow_one]
      rw [Gammaℝ_add_two hz0, norm_div, norm_div, norm_mul, Complex.norm_two, Complex.norm_real,
        Real.norm_of_nonneg Real.pi_pos.le,
        show ‖Gammaℝ z‖ * ‖z‖ / 2 / Real.pi * ‖Gammaℝ z‖⁻¹ = (2 * Real.pi)⁻¹ * ‖z‖ by
          field_simp [hGne]]
      exact (mul_le_mul_of_nonneg_left hnorm_z (by positivity)).trans_eq (by ring)
    · dsimp only [Bw]; rw [mult_isComplex ⟨w, not_isReal_iff_isComplex.mp hw⟩]
      have hz2_0 : z + 2 ≠ 0 := fun hz2 ↦ hGz (by
        rw [eq_neg_of_add_eq_zero_left hz2]; exact Gammaℝ_eq_zero_iff.mpr ⟨1, by norm_num⟩)
      rw [show z + 2 * ((2 : ℕ) : ℂ) = (z + 2) + 2 by push_cast; ring,
        Gammaℝ_add_two hz2_0, Gammaℝ_add_two hz0]
      simp only [norm_div, norm_mul, Complex.norm_two, Complex.norm_real,
        Real.norm_of_nonneg Real.pi_pos.le]
      rw [show ‖Gammaℝ z‖ * ‖z‖ / 2 / Real.pi * ‖z + 2‖ / 2 / Real.pi * ‖Gammaℝ z‖⁻¹ =
          (2 * Real.pi)⁻¹ ^ 2 * (‖z‖ * ‖z + 2‖) by field_simp [hGne]]
      have hmul : ‖z‖ * ‖z + 2‖ ≤ ((1 + |v w| + (d : ℝ) + 3) * (|s.im| + 3)) ^ 2 := by
        rw [sq]; exact mul_le_mul hnorm_z hnorm_z2 (norm_nonneg _) (by positivity)
      exact (mul_le_mul_of_nonneg_left hmul (by positivity)).trans_eq (by ring)

/-- Every invertible fractional ideal can be written as `(b : K)⁻¹` times a nonzero integral ideal
for a positive integer `b : ℕ+`. -/
theorem exists_pnat_mul_fractionalIdeal_eq_coeIdeal (I : (FractionalIdeal (𝓞 K)⁰ K)ˣ) :
    ∃ (b : ℕ+) (J : (Ideal (𝓞 K))⁰), (I : FractionalIdeal (𝓞 K)⁰ K) =
      FractionalIdeal.spanSingleton (𝓞 K)⁰ ((b : K)⁻¹) *
        (FractionalIdeal.mk0 K J : FractionalIdeal (𝓞 K)⁰ K) := by
  obtain ⟨a, aI, ha0, hIa⟩ :=
    FractionalIdeal.exists_eq_spanSingleton_mul (I : FractionalIdeal (𝓞 K)⁰ K)
  have hIaI_ne : aI ≠ 0 := FractionalIdeal.ideal_factor_ne_zero I.ne_zero hIa
  let b : ℕ+ := ⟨Ideal.absNorm (Ideal.span ({a} : Set (𝓞 K))),
    Nat.pos_of_ne_zero ((Ideal.absNorm_eq_zero_iff (I := Ideal.span {a})).not.mpr
      (by simpa using ha0))⟩
  have hb_mem : (b : 𝓞 K) ∈ Ideal.span ({a} : Set (𝓞 K)) := Ideal.absNorm_mem _
  obtain ⟨r, hr⟩ := Ideal.mem_span_singleton.mp hb_mem
  have hr0 : r ≠ 0 := fun h ↦
    (Nat.cast_ne_zero.mpr b.ne_zero : (b : 𝓞 K) ≠ 0) (by rw [hr, h, mul_zero])
  refine ⟨b, ⟨Ideal.span ({r} : Set (𝓞 K)) * aI,
    mem_nonZeroDivisors_of_ne_zero (mul_ne_zero (by simpa using hr0) hIaI_ne)⟩, ?_⟩
  rw [hIa]
  change FractionalIdeal.spanSingleton (𝓞 K)⁰ (algebraMap (𝓞 K) K a)⁻¹ *
      (aI : FractionalIdeal (𝓞 K)⁰ K) =
    FractionalIdeal.spanSingleton (𝓞 K)⁰ ((b : K)⁻¹) *
      ((Ideal.span {r} * aI : Ideal (𝓞 K)) : FractionalIdeal (𝓞 K)⁰ K)
  have hr_K : (b : K) = algebraMap (𝓞 K) K a * algebraMap (𝓞 K) K r := by
    have h := congrArg (algebraMap (𝓞 K) K) hr; simpa [map_mul, map_natCast] using h
  rw [show (algebraMap (𝓞 K) K a)⁻¹ = (b : K)⁻¹ * algebraMap (𝓞 K) K r by
      rw [hr_K, mul_inv, mul_assoc, inv_mul_cancel₀ (mt IsFractionRing.to_map_eq_zero_iff.mp hr0),
        mul_one],
    map_mul, ← FractionalIdeal.coeIdeal_span_singleton, mul_assoc, ← FractionalIdeal.coeIdeal_mul]

/-- Scaling and conjugation behavior of `harmonicPoly` under `traceToEuclidean`. -/
theorem harmonicPoly_traceToEuclidean_smul
    (p : {w : InfinitePlace K // w.IsReal} → Bool)
    (m : {w : InfinitePlace K // w.IsComplex} → ℤ) {r : ℝ} (x : mixedSpace K) :
    harmonicPoly p m (traceToEuclidean K (r • x)) = ((r : ℂ) ^ harmonicDeg p m *
      ∏ w : {w : InfinitePlace K // w.IsComplex}, (2 : ℂ) ^ (m w).natAbs) *
      harmonicPoly p (-m) x := by
  rw [harmonicPoly_def, harmonicPoly_def, harmonicDeg_eq_sum_add_sum, pow_add]
  have hreal : (∏ w : {w : InfinitePlace K // w.IsReal},
      if p w then ((traceToEuclidean K (r • x)).1 w : ℂ) else 1) =
      (r : ℂ) ^ (∑ w : {w : InfinitePlace K // w.IsReal}, if p w then 1 else 0) *
        ∏ w : {w : InfinitePlace K // w.IsReal}, if p w then (x.1 w : ℂ) else 1 := by
    rw [← Finset.prod_pow_eq_pow_sum, ← Finset.prod_mul_distrib]
    exact Finset.prod_congr rfl fun w _ ↦ by
      rw [traceToEuclidean_apply_isReal]; cases p w <;> simp
  have hcpx : (∏ w : {w : InfinitePlace K // w.IsComplex},
      if 0 ≤ m w then ((traceToEuclidean K (r • x)).2 w) ^ (m w).natAbs
      else (conj ((traceToEuclidean K (r • x)).2 w)) ^ (m w).natAbs) =
      (r : ℂ) ^ (∑ w : {w : InfinitePlace K // w.IsComplex}, (m w).natAbs) *
        (∏ w : {w : InfinitePlace K // w.IsComplex}, (2 : ℂ) ^ (m w).natAbs) *
        ∏ w : {w : InfinitePlace K // w.IsComplex},
          if 0 ≤ (-m) w then (x.2 w) ^ ((-m) w).natAbs else (conj (x.2 w)) ^ ((-m) w).natAbs := by
    rw [← Finset.prod_pow_eq_pow_sum, ← Finset.prod_mul_distrib, ← Finset.prod_mul_distrib]
    refine Finset.prod_congr rfl fun w _ ↦ ?_
    rw [traceToEuclidean_apply_isComplex, show (r • x).2 w = (r : ℂ) * x.2 w by simp [real_smul],
      Pi.neg_apply, Int.natAbs_neg]
    by_cases hm0 : m w = 0
    · simp [hm0]
    · by_cases hmpos : 0 ≤ m w
      · simp only [hmpos, show ¬ 0 ≤ -m w by omega, ↓reduceIte, map_mul, conj_ofReal]
        rw [← mul_assoc, mul_pow, mul_pow]; ring
      · simp only [hmpos, show 0 ≤ -m w by omega, ↓reduceIte, map_mul, conj_ofReal, map_ofNat,
          starRingEnd_self_apply]
        rw [← mul_assoc, mul_pow, mul_pow]; ring
  rw [hreal, hcpx]; ring

/-- Negating the complex frequencies and imaginary exponents inverts `archChar` on elements of
nonzero norm. -/
theorem archChar_neg_eq_inv (p : {w : InfinitePlace K // w.IsReal} → Bool)
    (m : {w : InfinitePlace K // w.IsComplex} → ℤ) (v : InfinitePlace K → ℝ)
    {x : mixedSpace K} (hx : mixedEmbedding.norm x ≠ 0) :
    archChar p (-m) (-v) x = (archChar p m v x)⁻¹ := by
  have hpos (w : InfinitePlace K) : 0 < normAtPlace w x :=
    (normAtPlace_nonneg w x).lt_of_ne' (mixedEmbedding.norm_ne_zero_iff.mp hx w)
  refine eq_inv_of_mul_eq_one_right ?_; rw [archChar_def, archChar_def]
  have hH : harmonicPoly p m x * harmonicPoly p (-m) x =
      ∏ w : InfinitePlace K, (normAtPlace w x : ℂ) ^ (2 * harmonicPlaceDeg p m w) := by
    rw [harmonicPoly_def, harmonicPoly_def, prod_eq_prod_mul_prod]
    have hR : (∏ w : {w : InfinitePlace K // w.IsReal}, if p w then (x.1 w : ℂ) else 1) *
          (∏ w : {w : InfinitePlace K // w.IsReal}, if p w then (x.1 w : ℂ) else 1) =
        ∏ w : {w : InfinitePlace K // w.IsReal},
          (normAtPlace w.val x : ℂ) ^ (2 * harmonicPlaceDeg p m w.val) := by
      rw [← Finset.prod_mul_distrib]; refine Finset.prod_congr rfl fun w _ ↦ ?_
      rw [harmonicPlaceDeg_isReal, normAtPlace_apply_of_isReal w.property, Real.norm_eq_abs]
      cases p w <;> simp [← sq, ← ofReal_pow, sq_abs]
    have hC : (∏ w : {w : InfinitePlace K // w.IsComplex},
            if 0 ≤ m w then (x.2 w) ^ (m w).natAbs else (conj (x.2 w)) ^ (m w).natAbs) *
          (∏ w : {w : InfinitePlace K // w.IsComplex},
            if 0 ≤ (-m) w then (x.2 w) ^ ((-m) w).natAbs else (conj (x.2 w)) ^ ((-m) w).natAbs) =
        ∏ w : {w : InfinitePlace K // w.IsComplex},
          (normAtPlace w.val x : ℂ) ^ (2 * harmonicPlaceDeg p m w.val) := by
      rw [← Finset.prod_mul_distrib]; refine Finset.prod_congr rfl fun w _ ↦ ?_
      rw [harmonicPlaceDeg_isComplex, normAtPlace_apply_of_isComplex w.property, Pi.neg_apply,
        Int.natAbs_neg]
      by_cases hm0 : m w = 0
      · simp [hm0]
      · have hmc : x.2 w * conj (x.2 w) = ((‖x.2 w‖ : ℂ) ^ 2) := by
          rw [mul_conj, normSq_eq_norm_sq, ofReal_pow]
        by_cases hmpos : 0 ≤ m w
        · simp only [hmpos, show ¬ 0 ≤ -m w by omega, ↓reduceIte]
          rw [← mul_pow, hmc, ← pow_mul]
        · simp only [hmpos, show 0 ≤ -m w by omega, ↓reduceIte]
          rw [← mul_pow, mul_comm, hmc, ← pow_mul]
    rw [← hR, ← hC]; ring
  calc _ = (harmonicPoly p m x * harmonicPoly p (-m) x) * ∏ w : InfinitePlace K,
        ((normAtPlace w x : ℂ) ^ (-(harmonicPlaceDeg p m w : ℂ) + I * (mult w : ℂ) * (v w : ℂ)) *
        (normAtPlace w x : ℂ) ^ (-(harmonicPlaceDeg p m w : ℂ) +
          I * (mult w : ℂ) * ((-v w : ℝ) : ℂ))) := by
        simp only [harmonicPlaceDeg_neg_m, Pi.neg_apply, Finset.prod_mul_distrib]; ring
    _ = ∏ w : InfinitePlace K, ((normAtPlace w x : ℂ) ^ (2 * harmonicPlaceDeg p m w) *
        ((normAtPlace w x : ℂ) ^ (-(harmonicPlaceDeg p m w : ℂ) + I * (mult w : ℂ) * (v w : ℂ)) *
        (normAtPlace w x : ℂ) ^ (-(harmonicPlaceDeg p m w : ℂ) +
          I * (mult w : ℂ) * ((-v w : ℝ) : ℂ)))) := by rw [hH, ← Finset.prod_mul_distrib]
    _ = 1 := Finset.prod_eq_one fun w _ ↦ by
        have hne : (normAtPlace w x : ℂ) ≠ 0 := ofReal_ne_zero.mpr (hpos w).ne'
        rw [← cpow_natCast, ← cpow_add _ _ hne, ← cpow_add _ _ hne,
          show ((2 * harmonicPlaceDeg p m w : ℕ) : ℂ) +
            ((-(harmonicPlaceDeg p m w : ℂ) + I * (mult w : ℂ) * (v w : ℂ)) +
            (-(harmonicPlaceDeg p m w : ℂ) + I * (mult w : ℂ) * ((-v w : ℝ) : ℂ))) = 0 by
            push_cast; ring, cpow_zero]

/-- Unit multiplication is self-adjoint with respect to `mixedInner K · (traceToEuclidean K ·)`. -/
theorem mixedInner_unit_smul_traceToEuclidean (u : (𝓞 K)ˣ) (a b : mixedSpace K) :
    mixedInner K a (traceToEuclidean K (u • b)) = mixedInner K (u • a) (traceToEuclidean K b) := by
  rw [mixedInner_def, mixedInner_def]; congr 1
  · exact Finset.sum_congr rfl fun w _ ↦ by
      simp only [traceToEuclidean_apply_isReal, unitSMul_smul, Prod.fst_mul, Pi.mul_apply]; ring
  · exact Finset.sum_congr rfl fun w _ ↦ by
      simp only [traceToEuclidean_apply_isComplex, unitSMul_smul, Prod.snd_mul, Pi.mul_apply,
        map_mul, map_ofNat, starRingEnd_self_apply]; ring_nf

/-- Homogeneity of `archWeight` under `surfaceScale` when `∑ mult w * v w = 0`. -/
theorem archWeight_surfaceScale (p : {w : InfinitePlace K // w.IsReal} → Bool)
    (m : {w : InfinitePlace K // w.IsComplex} → ℤ) (v : InfinitePlace K → ℝ)
    (hv : ∑ w : InfinitePlace K, (mult w : ℝ) * v w = 0)
    {y : realSpace K} (hy : ∀ w, 0 < y w) {t : ℝ} (ht : 0 < t) :
    archWeight p m v (surfaceScale y t) = archWeight p m v y *
      (t : ℂ) ^ ((harmonicDeg p m : ℂ) / (2 * (Module.finrank ℚ K : ℂ))) := by
  rw [archWeight_def, archWeight_def, show (∏ w : InfinitePlace K,
      ((surfaceScale y t w : ℝ) : ℂ) ^ ((harmonicPlaceDeg p m w : ℂ) / 2 -
        I * (mult w : ℂ) * (v w : ℂ) / 2)) =
      (∏ w, (y w : ℂ) ^ ((harmonicPlaceDeg p m w : ℂ) / 2 - I * (mult w : ℂ) * (v w : ℂ) / 2)) *
      (∏ w, ((t ^ (1 / (Module.finrank ℚ K : ℝ)) : ℝ) : ℂ) ^
        ((harmonicPlaceDeg p m w : ℂ) / 2 - I * (mult w : ℂ) * (v w : ℂ) / 2)) by
    rw [← Finset.prod_mul_distrib]; refine Finset.prod_congr rfl fun w _ ↦ ?_
    rw [surfaceScale_apply, ofReal_mul, ofReal_mul_cpow (hy w).le]]
  congr 1; have ht_ne : (t : ℂ) ≠ 0 := ofReal_ne_zero.mpr ht.ne'
  have hprod_cpow : ∀ (S : Finset (InfinitePlace K)) (f : InfinitePlace K → ℂ),
      ∏ w ∈ S, (t : ℂ) ^ f w = (t : ℂ) ^ (∑ w ∈ S, f w) := fun S f ↦ by
    induction S using Finset.induction with
    | empty => simp
    | @insert w T hw ih => rw [Finset.prod_insert hw, Finset.sum_insert hw, cpow_add _ _ ht_ne, ih]
  rw [show (∏ w : InfinitePlace K, ((t ^ (1 / (Module.finrank ℚ K : ℝ)) : ℝ) : ℂ) ^
        ((harmonicPlaceDeg p m w : ℂ) / 2 - I * (mult w : ℂ) * (v w : ℂ) / 2)) =
      ∏ w : InfinitePlace K, (t : ℂ) ^ (((Module.finrank ℚ K : ℂ)⁻¹) *
        ((harmonicPlaceDeg p m w : ℂ) / 2 - I * (mult w : ℂ) * (v w : ℂ) / 2)) from
    Finset.prod_congr rfl fun w _ ↦ by rw [← cpow_mul_ofReal_nonneg ht.le, one_div]; simp,
    hprod_cpow]; congr 1
  have hdeg_sum : ∑ w : InfinitePlace K, (harmonicPlaceDeg p m w : ℂ) / 2 =
      (harmonicDeg p m : ℂ) / 2 := by
    rw [← Finset.sum_div, ← Nat.cast_sum,
      show ∑ w : InfinitePlace K, harmonicPlaceDeg p m w = harmonicDeg p m by
        rw [harmonicDeg_eq_sum_add_sum, InfinitePlace.sum_eq_sum_add_sum]; congr 1
        · exact Finset.sum_congr rfl fun _ _ ↦ by rw [harmonicPlaceDeg_isReal]
        · exact Finset.sum_congr rfl fun _ _ ↦ by rw [harmonicPlaceDeg_isComplex]]
  rw [← Finset.mul_sum, Finset.sum_sub_distrib, hdeg_sum,
    show ∑ w : InfinitePlace K, I * (mult w : ℂ) * (v w : ℂ) / 2 = 0 by
      rw [← Finset.sum_div, show ∑ w : InfinitePlace K, I * (mult w : ℂ) * (v w : ℂ) =
        I * ((∑ w : InfinitePlace K, (mult w : ℝ) * v w : ℝ) : ℂ) by
        rw [ofReal_sum, Finset.mul_sum]
        exact Finset.sum_congr rfl fun _ _ ↦ by push_cast; ring,
        hv, ofReal_zero, mul_zero, zero_div], sub_zero]; ring

/-- Comparison bound for the `(-σ)`-power norm sum over the fundamental-cone ideal set
`idealSet K J_dual` for any `σ > 1`, accounting for the root-of-unity multiplicity
`torsionOrder K`. -/
theorem tsum_idealSet_rpow_le (J_dual : (Ideal (𝓞 K))⁰) {σ : ℝ} (hσ : 1 < σ) :
    (∑' a : idealSet K J_dual, (mixedEmbedding.norm (a : mixedSpace K)) ^ (-σ)) ≤
    (torsionOrder K : ℝ) * (Ideal.absNorm (J_dual : Ideal (𝓞 K)) : ℝ) ^ (-σ) *
      ∑' I : (Ideal (𝓞 K))⁰, (Ideal.absNorm (I : Ideal (𝓞 K)) : ℝ) ^ (-σ) := by
  have hsum_dom := hasSum_norm_cpow_idealSet J_dual (s := (σ : ℂ)) (by simpa using hσ)
  have hre_eq : (∑' a : idealSet K J_dual,
        (mixedEmbedding.norm (a : mixedSpace K)) ^ (-σ)) =
      (torsionOrder K : ℝ) * (Ideal.absNorm (J_dual : Ideal (𝓞 K)) : ℝ) ^ (-σ) *
        ∑' 𝔟 : {𝔟 : (Ideal (𝓞 K))⁰ // IsPrincipal ((𝔟 : Ideal (𝓞 K)) * (J_dual : Ideal (𝓞 K)))},
          (Ideal.absNorm (𝔟 : Ideal (𝓞 K)) : ℝ) ^ (-σ) := by
    have hts := congrArg Complex.re hsum_dom.tsum_eq; rw [re_tsum hsum_dom.summable] at hts
    have hlhs : (∑' a : idealSet K J_dual, (((mixedEmbedding.norm (a : mixedSpace K) : ℝ) : ℂ) ^
        (-(σ : ℂ))).re) = ∑' a : idealSet K J_dual,
        (mixedEmbedding.norm (a : mixedSpace K)) ^ (-σ) := tsum_congr fun a ↦ by
      rw [show ((mixedEmbedding.norm (a : mixedSpace K) : ℝ) : ℂ) ^ (-(σ : ℂ)) =
        (((mixedEmbedding.norm (a : mixedSpace K)) ^ (-σ) : ℝ) : ℂ) by
        rw [← ofReal_neg, ofReal_cpow (fundamentalCone.norm_pos_of_mem a.property.1).le], ofReal_re]
    have hcp (n : ℕ) : (n : ℂ) ^ (-(σ : ℂ)) = (((n : ℝ) ^ (-σ) : ℝ) : ℂ) := by
      rw [← ofReal_natCast, ← ofReal_neg, ofReal_cpow (Nat.cast_nonneg _)]
    simp_rw [hcp] at hts; rw [← ofReal_tsum, ← ofReal_natCast, ← ofReal_mul, ← ofReal_mul,
      ofReal_re] at hts; linarith
  rw [hre_eq]; refine mul_le_mul_of_nonneg_left ?_ (by positivity)
  have hsr : Summable fun I : (Ideal (𝓞 K))⁰ ↦
      (Ideal.absNorm (I : Ideal (𝓞 K)) : ℝ) ^ (-σ) :=
    (summable_absNorm_rpow_ideal_iff (K := K)).mpr (by linarith)
  exact (hsr.subtype _).tsum_le_tsum_of_inj Subtype.val Subtype.val_injective
    (fun _ _ ↦ Real.rpow_nonneg (Nat.cast_nonneg _) _) (fun _ ↦ le_rfl) hsr

/-- Uniform vertical-strip bound for the entire Mellin transform `P.Λ₀ s` of a `WeakFEPair`
on any compact vertical strip `a ≤ Re s ≤ b`. -/
theorem exists_strip_Λ₀_bound (P : WeakFEPair ℂ) (a b : ℝ) :
    ∃ C > (0 : ℝ), ∀ s : ℂ, a ≤ s.re → s.re ≤ b → ‖P.Λ₀ s‖ ≤ C := by
  set N : ℝ := max |a| |b| + 1
  have hN_gt_a : |a| < N := by dsimp only [N]; linarith [le_max_left |a| |b|]
  have hN_gt_b : |b| < N := by dsimp only [N]; linarith [le_max_right |a| |b|]
  have htop : P.f_modif =O[atTop] fun x : ℝ ↦ x ^ (-N) :=
    P.isStrongFEPair_toStrongFEPair.hf_top (-N)
  have hzero0 : P.f_modif =O[𝓝[>] 0] fun x : ℝ ↦ x ^ N :=
    P.isStrongFEPair_toStrongFEPair.hf_zero N
  have hzero : (fun x ↦ ‖P.f_modif x‖) =O[𝓝[>] 0] fun x : ℝ ↦ x ^ (-(-N)) := by
    simpa only [neg_neg] using hzero0.norm_left
  have ha_lt : a < N := lt_of_le_of_lt (le_abs_self a) hN_gt_a
  have hnegN_lt_a : -N < a := by linarith [(neg_le_abs a).trans_lt hN_gt_a]
  have hb_lt : b < N := lt_of_le_of_lt (le_abs_self b) hN_gt_b
  have hnegN_lt_b : -N < b := by linarith [(neg_le_abs b).trans_lt hN_gt_b]
  have h1 := mellin_convergent_of_isBigO_scalar P.hf_modif_int.norm htop.norm_left
    (a := N) (b := -N) (s := a) ha_lt hzero hnegN_lt_a
  have h2 := mellin_convergent_of_isBigO_scalar P.hf_modif_int.norm htop.norm_left
    (a := N) (b := -N) (s := b) hb_lt hzero hnegN_lt_b
  have hdom : IntegrableOn (fun u : ℝ ↦
      (u ^ (a - 1 : ℝ) + u ^ (b - 1 : ℝ)) * ‖P.f_modif u‖) (Ioi 0) :=
    (h1.add h2).congr_fun (fun u _ ↦ by dsimp only [Pi.add_apply]; ring) measurableSet_Ioi
  have hnn (u : ℝ) (hu : u ∈ Ioi (0 : ℝ)) :
      0 ≤ (u ^ (a - 1 : ℝ) + u ^ (b - 1 : ℝ)) * ‖P.f_modif u‖ :=
    mul_nonneg (add_nonneg (Real.rpow_nonneg (le_of_lt hu) _) (Real.rpow_nonneg (le_of_lt hu) _))
      (norm_nonneg _)
  have hint_nn : 0 ≤ ∫ u in Ioi (0 : ℝ),
      (u ^ (a - 1 : ℝ) + u ^ (b - 1 : ℝ)) * ‖P.f_modif u‖ :=
    setIntegral_nonneg measurableSet_Ioi hnn
  refine ⟨(∫ u in Ioi (0 : ℝ),
      (u ^ (a - 1 : ℝ) + u ^ (b - 1 : ℝ)) * ‖P.f_modif u‖) + 1,
    by linarith, fun s hs1 hs2 ↦ ?_⟩
  have hpt : ∀ᵐ (u : ℝ) ∂volume.restrict (Ioi (0 : ℝ)), ‖(u : ℂ) ^ (s - 1) • P.f_modif u‖ ≤
      (u ^ (a - 1 : ℝ) + u ^ (b - 1 : ℝ)) * ‖P.f_modif u‖ := by
    filter_upwards [ae_restrict_mem measurableSet_Ioi] with u hu
    rw [_root_.norm_smul, norm_cpow_eq_rpow_re_of_pos hu, sub_re, one_re]
    refine mul_le_mul_of_nonneg_right ?_ (norm_nonneg _)
    rcases le_or_gt u 1 with hu1 | hu1
    · have hexp : a - 1 ≤ s.re - 1 := by linarith
      linarith [Real.rpow_le_rpow_of_exponent_ge hu hu1 hexp,
        Real.rpow_nonneg (le_of_lt hu) (b - 1 : ℝ)]
    · have hexp : s.re - 1 ≤ b - 1 := by linarith
      linarith [Real.rpow_le_rpow_of_exponent_le hu1.le hexp,
        Real.rpow_nonneg (le_of_lt hu) (a - 1 : ℝ)]
  have hint : IntegrableOn (fun u : ℝ ↦ (u : ℂ) ^ (s - 1) • P.f_modif u) (Ioi 0) :=
    hdom.mono' ((ContinuousOn.aestronglyMeasurable (fun u hu ↦
        (continuousAt_ofReal_cpow_const u _ (Or.inr (mem_Ioi.mp hu).ne')).continuousWithinAt)
      measurableSet_Ioi).smul P.hf_modif_int.aestronglyMeasurable) hpt
  have hle := (norm_integral_le_integral_norm _).trans (integral_mono_ae hint.norm hdom hpt)
  change ‖∫ u in Ioi (0 : ℝ), (u : ℂ) ^ (s - 1) • P.f_modif u‖ ≤ _
  linarith

/-- The reciprocal Hecke gamma factor has finite growth order `≤ 1` on `ℂ`. -/
theorem orderLE_heckeGammaFactor_inv
    (p : {w : InfinitePlace K // w.IsReal} → Bool)
    (m : {w : InfinitePlace K // w.IsComplex} → ℤ) (v : InfinitePlace K → ℝ) :
    TauCeti.OrderLE (fun s : ℂ ↦ (heckeGammaFactor p m v s)⁻¹) 1 := by
  have heq : (fun s : ℂ ↦ (heckeGammaFactor p m v s)⁻¹) = fun s ↦ ∏ w : InfinitePlace K,
      (Gammaℝ ((mult w : ℂ) * s + ((harmonicPlaceDeg p m w : ℂ) -
        (mult w : ℂ) * (I * (v w : ℂ)))))⁻¹ := by
    funext s
    rw [heckeGammaFactor_def]
    calc (∏ w : InfinitePlace K,
            Gammaℝ ((mult w : ℂ) * (s - I * (v w : ℂ)) + (harmonicPlaceDeg p m w : ℂ)))⁻¹
        = ∏ w : InfinitePlace K,
            (Gammaℝ ((mult w : ℂ) * (s - I * (v w : ℂ)) + (harmonicPlaceDeg p m w : ℂ)))⁻¹ :=
          (Finset.prod_inv_distrib (s := Finset.univ) _).symm
      _ = ∏ w : InfinitePlace K,
            (Gammaℝ ((mult w : ℂ) * s + ((harmonicPlaceDeg p m w : ℂ) -
              (mult w : ℂ) * (I * (v w : ℂ)))))⁻¹ :=
          Finset.prod_congr rfl fun w _ ↦ congrArg (fun z ↦ (Gammaℝ z)⁻¹) (by ring)
  rw [heq]
  exact TauCeti.OrderLE.prod fun w _ ↦
    (TauCeti.orderLE_one_of_norm_le_exp_mul_log norm_inv_Gammaℝ_le_exp_mul_log).comp_mul_add _ _

/-- The reciprocal Hecke gamma factor is entire on `ℂ`. -/
theorem differentiable_heckeGammaFactor_inv
    (p : {w : InfinitePlace K // w.IsReal} → Bool)
    (m : {w : InfinitePlace K // w.IsComplex} → ℤ) (v : InfinitePlace K → ℝ) :
    Differentiable ℂ (fun s : ℂ ↦ (heckeGammaFactor p m v s)⁻¹) := by
  rw [show (fun s : ℂ ↦ (heckeGammaFactor p m v s)⁻¹) = fun s ↦ ∏ w : InfinitePlace K,
      (Gammaℝ ((mult w : ℂ) * (s - I * (v w : ℂ)) + (harmonicPlaceDeg p m w : ℂ)))⁻¹ from
    funext fun s ↦ by rw [heckeGammaFactor_def, Finset.prod_inv_distrib]]
  suffices ∀ S : Finset (InfinitePlace K), Differentiable ℂ (fun s : ℂ ↦ ∏ w ∈ S,
      (Gammaℝ ((mult w : ℂ) * (s - I * (v w : ℂ)) + (harmonicPlaceDeg p m w : ℂ)))⁻¹) from this _
  intro S; induction S using Finset.induction with
  | empty => simp only [Finset.prod_empty]; exact differentiable_const (1 : ℂ)
  | @insert w T hw ih =>
    rw [show (fun s : ℂ ↦ ∏ u ∈ insert w T, _) = fun s ↦
        (Gammaℝ ((mult w : ℂ) * (s - I * (v w : ℂ)) + (harmonicPlaceDeg p m w : ℂ)))⁻¹ *
        ∏ u ∈ T, (Gammaℝ ((mult u : ℂ) * (s - I * (v u : ℂ)) +
          (harmonicPlaceDeg p m u : ℂ)))⁻¹ from funext fun s ↦ Finset.prod_insert hw]
    exact (Complex.differentiable_Gammaℝ_inv.comp (((differentiable_id.sub
      (differentiable_const _)).const_mul _).add (differentiable_const _))).mul ih

/-- When the harmonic degree and imaginary shift both vanish, `(heckeGammaFactor p m v 0)⁻¹ = 0`. -/
theorem heckeGammaFactor_zero_inv_eq_zero
    {p : {w : InfinitePlace K // w.IsReal} → Bool} {m : {w : InfinitePlace K // w.IsComplex} → ℤ}
    {v : InfinitePlace K → ℝ} (hdeg : harmonicDeg p m = 0) (hv : v = 0) :
    (heckeGammaFactor p m v 0)⁻¹ = 0 := by
  obtain ⟨w₀⟩ := (inferInstance : Nonempty (InfinitePlace K))
  rw [show heckeGammaFactor p m v 0 = 0 from by
    rw [heckeGammaFactor_def]; refine Finset.prod_eq_zero (Finset.mem_univ w₀) ?_
    simp only [harmonicPlaceDeg_eq_zero_of_harmonicDeg_eq_zero hdeg w₀, congrFun hv w₀,
      Nat.cast_zero, add_zero, Pi.zero_apply, ofReal_zero, mul_zero, sub_zero]
    exact Gammaℝ_eq_zero_iff.mpr ⟨0, by simp⟩, inv_zero]

/-- Dual coset Fourier weight associated with a periodic weight `c : M → ℂ` on a finite-index
sublattice `L ≤ M` of `mixedSpace K`. -/
def stripCosetWeight (L M : Submodule ℤ (mixedSpace K))
    [Fintype (M ⧸ L.comap M.subtype)] (c : M → ℂ) (ξ : mixedSpace K) : ℂ :=
  ∑ q : M ⧸ L.comap M.subtype,
    c q.out * exp (2 * (Real.pi : ℂ) * I * (mixedInner K (q.out : mixedSpace K) ξ : ℂ))

/-- Defining equation of `stripCosetWeight`. -/
theorem stripCosetWeight_def (L M : Submodule ℤ (mixedSpace K))
    [Fintype (M ⧸ L.comap M.subtype)] (c : M → ℂ) (ξ : mixedSpace K) :
    stripCosetWeight L M c ξ = ∑ q : M ⧸ L.comap M.subtype,
      c q.out * exp (2 * (Real.pi : ℂ) * I * (mixedInner K (q.out : mixedSpace K) ξ : ℂ)) :=
  (rfl)

/-- Uniform norm bound for `stripCosetWeight`. -/
theorem norm_stripCosetWeight_le (L M : Submodule ℤ (mixedSpace K))
    [Fintype (M ⧸ L.comap M.subtype)] (c : M → ℂ) (ξ : mixedSpace K) :
    ‖stripCosetWeight L M c ξ‖ ≤ ∑ q : M ⧸ L.comap M.subtype, ‖c q.out‖ :=
  (norm_sum_le _ _).trans <| Finset.sum_le_sum fun q _ ↦ by
    rw [norm_mul, norm_exp, show (2 * (Real.pi : ℂ) * I *
        (mixedInner K (q.out : mixedSpace K) ξ : ℂ)).re = 0 by simp [mul_re],
      Real.exp_zero, mul_one]

omit [NumberField K] in
private theorem localWeighted_bdd {L M : Submodule ℤ (mixedSpace K)} (hLM : L ≤ M)
    [Finite (M ⧸ L.comap M.subtype)] {c : M → ℂ}
    (hc_per : ∀ (x : M) (ℓ : L), c (x + ⟨ℓ.val, hLM ℓ.property⟩) = c x) :
    ∃ B ≥ 0, ∀ x : M, ‖c x‖ ≤ B := by
  let _ : Fintype (M ⧸ L.comap M.subtype) := Fintype.ofFinite _
  refine ⟨∑ q : M ⧸ L.comap M.subtype, ‖c q.out‖,
    Finset.sum_nonneg fun _ _ ↦ norm_nonneg _, fun x ↦ ?_⟩
  set q : M ⧸ L.comap M.subtype := Submodule.Quotient.mk x
  have hdiff : x - q.out ∈ L.comap M.subtype :=
    (Submodule.Quotient.eq (L.comap M.subtype)).mp (Submodule.Quotient.mk_out q).symm
  rw [show c x = c q.out by
    conv_lhs => rw [show x = q.out + ⟨(x - q.out : M).val, hLM hdiff⟩ from Subtype.ext (by simp)]
    exact hc_per q.out ⟨(x - q.out : M).val, hdiff⟩]
  exact Finset.single_le_sum (fun i _ ↦ norm_nonneg (c i.out)) (Finset.mem_univ q)

/-- Poisson inversion formula for a weighted harmonic lattice theta series with periodic weight
`c : M → ℂ` invariant under a finite-index sublattice `L ≤ M`. -/
theorem stripTheta_inv
    (p : {w : InfinitePlace K // w.IsReal} → Bool)
    (m : {w : InfinitePlace K // w.IsComplex} → ℤ)
    (v : InfinitePlace K → ℝ) {L M : Submodule ℤ (mixedSpace K)}
    [DiscreteTopology L] [IsZLattice ℝ L] [DiscreteTopology M]
    (hLM : L ≤ M) [Fintype (M ⧸ L.comap M.subtype)]
    {c : M → ℂ} (hc_per : ∀ (x : M) (ℓ : L), c (x + ⟨ℓ.val, hLM ℓ.property⟩) = c x)
    {y : realSpace K} (hy : ∀ w, 0 < y w) :
    weightedLatticeTheta p m v M c y = (archNorm y : ℂ) ^ (-(1 / 2 : ℂ)) *
      ((ZLattice.covolume L : ℂ)⁻¹ * (-I) ^ harmonicDeg p m * weightedLatticeTheta p m (-v)
        (mixedDual K L) (fun ξ ↦ stripCosetWeight L M c (ξ : mixedSpace K)) y⁻¹) := by
  let Q := M ⧸ L.comap M.subtype; obtain ⟨B, _, hB⟩ := localWeighted_bdd hLM hc_per
  let e : Q × L ≃ M :=
    { toFun := fun z ↦ z.1.out + ⟨z.2.val, hLM z.2.property⟩
      invFun := fun x ↦ (Submodule.Quotient.mk x,
        ⟨(x - (Submodule.Quotient.mk (p := L.comap M.subtype) x).out : M).val,
          (Submodule.Quotient.eq (L.comap M.subtype)).mp (Submodule.Quotient.mk_out _).symm⟩)
      left_inv := fun ⟨q, ℓ⟩ ↦ by
        have hmk : Submodule.Quotient.mk (p :=
            L.comap M.subtype) (q.out + ⟨ℓ.val, hLM ℓ.property⟩) = q := by
          have hℓ0 : Submodule.Quotient.mk (p := L.comap M.subtype) ⟨ℓ.val, hLM ℓ.property⟩ = 0 :=
            (Submodule.Quotient.mk_eq_zero _).mpr ℓ.property
          rw [Submodule.Quotient.mk_add, Submodule.Quotient.mk_out, hℓ0, add_zero]
        exact Prod.ext hmk (Subtype.ext (by simp [hmk]))
      right_inv := fun x ↦ Subtype.ext (by simp) }
  have hW : archWeight p m v y ≠ 0 := by
    rw [archWeight_def, Finset.prod_ne_zero_iff]
    exact fun w _ ↦ cpow_ne_zero_iff.mpr (Or.inl (ofReal_ne_zero.mpr (hy w).ne'))
  have hsum_M : Summable fun x : M ↦ c x * archGaussianHarmonic p m y (x : mixedSpace K) :=
    ((summable_weighted_archGaussianHarmonic p m v M hB hy).mul_left
      (archWeight p m v y)⁻¹).congr fun x ↦ by field_simp [hW]
  have hsum_QL : Summable fun z : Q × L ↦
      c (e z) * archGaussianHarmonic p m y ((e z : M) : mixedSpace K) :=
    e.summable_iff.mpr hsum_M
  have htsum_split : (∑' x : M, c x * archGaussianHarmonic p m y (x : mixedSpace K)) =
      ∑ q : Q, c q.out *
        ∑' ℓ : L, archGaussianHarmonic p m y ((q.out : mixedSpace K) + (ℓ : mixedSpace K)) := by
    rw [← e.tsum_eq, Summable.tsum_prod' hsum_QL (fun _ ↦ hsum_QL.comp_injective
      fun _ _ h ↦ by simpa using h), tsum_fintype]
    exact Finset.sum_congr rfl fun q _ ↦ by
      rw [← tsum_mul_left]; exact tsum_congr fun ℓ ↦ by simp [e, hc_per]
  have hy' : ∀ w, 0 < y⁻¹ w := fun w ↦ inv_pos.mpr (hy w)
  set C₀ : ℂ := (ZLattice.covolume L volume : ℂ)⁻¹ * (-I) ^ harmonicDeg p m *
    (∏ w : InfinitePlace K, ((y w : ℂ) ^ harmonicPlaceDeg p m w)⁻¹) *
    (archNorm y : ℂ) ^ (-(1 / 2 : ℂ))
  have hpois (q : Q) : (∑' ℓ : L, archGaussianHarmonic p m y ((q.out : mixedSpace K) + ℓ.val)) =
      C₀ * ∑' ξ : mixedDual K L, exp (2 * (Real.pi : ℂ) * I *
        (mixedInner K (q.out : mixedSpace K) ξ.val : ℂ)) * archGaussianHarmonic p m y⁻¹ ξ.val := by
    have h1 := tsum_eq_tsum_mixedDual_mixedFourier K L
      (archGaussianHarmonicSchwartz p m y hy) (q.out : mixedSpace K)
    simp only [archGaussianHarmonicSchwartz_apply] at h1
    rw [h1, show ⇑(archGaussianHarmonicSchwartz p m y hy) = archGaussianHarmonic p m y from
        funext fun x ↦ archGaussianHarmonicSchwartz_apply p m y hy x,
      show (fun ξ : mixedDual K L ↦ mixedFourier K (archGaussianHarmonic p m y) ξ.val *
            exp (2 * (Real.pi : ℂ) * I * (mixedInner K (q.out : mixedSpace K) ξ.val : ℂ))) =
          fun ξ : mixedDual K L ↦ ((-I) ^ harmonicDeg p m *
            (∏ w, ((y w : ℂ) ^ harmonicPlaceDeg p m w)⁻¹) * (archNorm y : ℂ) ^ (-(1 / 2 : ℂ))) *
            (exp (2 * (Real.pi : ℂ) * I * (mixedInner K (q.out : mixedSpace K) ξ.val : ℂ)) *
              archGaussianHarmonic p m y⁻¹ ξ.val) from
        funext fun ξ ↦ by rw [mixedFourier_archGaussianHarmonic p m y hy]; ring,
      tsum_mul_left]; dsimp only [C₀]; ring
  have hsum_dual (q : Q) : Summable fun ξ : mixedDual K L ↦ c q.out *
      (exp (2 * (Real.pi : ℂ) * I * (mixedInner K (q.out : mixedSpace K) ξ.val : ℂ)) *
        archGaussianHarmonic p m y⁻¹ ξ.val) :=
    Summable.of_norm_bounded
      ((summable_archGaussianHarmonic p m (mixedDual K L) hy').norm.mul_left ‖c q.out‖) fun ξ ↦ by
      rw [norm_mul, norm_mul, norm_exp, show (2 * (Real.pi : ℂ) * I *
          (mixedInner K (q.out : mixedSpace K) ξ.val : ℂ)).re = 0 by simp [mul_re],
        Real.exp_zero, one_mul]
  have hswap : (∑ q : Q, c q.out * ∑' ξ : mixedDual K L,
        exp (2 * (Real.pi : ℂ) * I * (mixedInner K (q.out : mixedSpace K) ξ.val : ℂ)) *
          archGaussianHarmonic p m y⁻¹ ξ.val) =
      ∑' ξ : mixedDual K L, stripCosetWeight L M c ξ.val * archGaussianHarmonic p m y⁻¹ ξ.val := by
    simp_rw [← tsum_mul_left]; rw [← Summable.tsum_finsetSum (fun q _ ↦ hsum_dual q)]
    exact tsum_congr fun ξ ↦ by
      rw [stripCosetWeight, Finset.sum_mul]; exact Finset.sum_congr rfl fun _ _ ↦ by ring
  rw [weightedLatticeTheta_def, htsum_split]; simp_rw [hpois]
  have hpull : (∑ q : Q, c q.out * (C₀ * ∑' ξ : mixedDual K L,
        exp (2 * (Real.pi : ℂ) * I * (mixedInner K (q.out : mixedSpace K) ξ.val : ℂ)) *
          archGaussianHarmonic p m y⁻¹ ξ.val)) =
      C₀ * ∑' ξ : mixedDual K L,
        stripCosetWeight L M c ξ.val * archGaussianHarmonic p m y⁻¹ ξ.val := by
    rw [← hswap, Finset.mul_sum]; exact Finset.sum_congr rfl fun _ _ ↦ by ring
  rw [hpull, weightedLatticeTheta_def, ← archWeight_mul_inv_pow p m v hy]
  dsimp only [C₀]; ring

/-- `WeakFEPair ℂ` constructed from a periodic weight `c : M → ℂ` on a finite-index sublattice
`L ≤ M` of `mixedSpace K` and a unit fundamental domain `D`. -/
def stripWeightedFEPair
    (p : {w : InfinitePlace K // w.IsReal} → Bool)
    (m : {w : InfinitePlace K // w.IsComplex} → ℤ)
    (v : InfinitePlace K → ℝ) (hv : ∑ w : InfinitePlace K, (mult w : ℝ) * v w = 0)
    {D : Set (realSpace K)} (hD : IsUnitFundamentalDomain K D)
    {L M : Submodule ℤ (mixedSpace K)} [DiscreteTopology L] [IsZLattice ℝ L] [DiscreteTopology M]
    (hLM : L ≤ M) [Fintype (M ⧸ L.comap M.subtype)]
    {c : M → ℂ} (hc_per : ∀ (x : M) (ℓ : L), c (x + ⟨ℓ.val, hLM ℓ.property⟩) =
        c x) : WeakFEPair ℂ :=
  have hc_bdd := localWeighted_bdd hLM hc_per
  have hnegv : ∑ w : InfinitePlace K, (mult w : ℝ) * (-v) w = 0 := by
    simp only [Pi.neg_apply, mul_neg, Finset.sum_neg_distrib, hv, neg_zero]
  { f := weightedMellinKernel p m v D M c
    g := fun u ↦ (ZLattice.covolume L : ℂ)⁻¹ * (-I) ^ harmonicDeg p m *
      weightedMellinKernel p m (-v) D⁻¹ (mixedDual K L) (fun ξ ↦ stripCosetWeight L M c ξ.val) u
    f₀ := weightedMellinConst p m v D M c
    g₀ := (ZLattice.covolume L : ℂ)⁻¹ * (-I) ^ harmonicDeg p m *
      weightedMellinConst p m (-v) D⁻¹ (mixedDual K L) (fun ξ ↦ stripCosetWeight L M c ξ.val)
    k := 1 / 2
    hk := by norm_num
    ε := (1 : ℂ)
    hε := one_ne_zero
    hf_int := (continuousOn_weightedMellinKernel p m v hD.measurableSet hD.isBounded M
      hc_bdd.choose_spec.1 hc_bdd.choose_spec.2).locallyIntegrableOn measurableSet_Ioi
    hg_int := (continuousOn_const.mul (continuousOn_weightedMellinKernel p m (-v)
      hD.inv.measurableSet hD.inv.isBounded (mixedDual K L)
      (Finset.sum_nonneg fun _ _ ↦ norm_nonneg _)
      (fun ξ ↦ norm_stripCosetWeight_le L M c ξ.val))).locallyIntegrableOn measurableSet_Ioi
    hf_top := fun r ↦ isBigO_weightedMellinKernel_sub_const p m v hv hD.measurableSet
      hD.isBounded hD.subset M hc_bdd.choose_spec.1 hc_bdd.choose_spec.2 r
    hg_top := fun r ↦ by
      simp_rw [← mul_sub]
      exact (isBigO_weightedMellinKernel_sub_const p m (-v) hnegv hD.inv.measurableSet
        hD.inv.isBounded hD.inv.subset (mixedDual K L)
        (Finset.sum_nonneg fun _ _ ↦ norm_nonneg _)
        (fun ξ ↦ norm_stripCosetWeight_le L M c ξ.val) r).const_mul_left _
    h_feq := fun u hu ↦ by
      have hpre : surfaceInv K ⁻¹' (Subtype.val ⁻¹' D⁻¹) = Subtype.val ⁻¹' D := by ext x; simp
      have hpt (x : normOneSurface K) :
          weightedLatticeTheta p m v M c (surfaceScale x.val (1 / u)) =
            ((u ^ (1 / 2 : ℝ) : ℝ) : ℂ) * ((ZLattice.covolume L : ℂ)⁻¹ * (-I) ^ harmonicDeg p m *
              weightedLatticeTheta p m (-v) (mixedDual K L)
                (fun ξ ↦ stripCosetWeight L M c ξ.val) (surfaceScale (surfaceInv K x).val u)) := by
        have hpos := surfaceScale_pos (mem_normOneSurface.mp x.property).1 (one_div_pos.mpr hu)
        rw [stripTheta_inv p m v hLM hc_per hpos,
          archNorm_surfaceScale_of_mem_normOneSurface x.property (one_div_pos.mpr hu).le,
          surfaceScale_inv _ (one_div_pos.mpr hu).le, one_div, inv_inv, surfaceInv_apply,
          ofReal_inv, inv_cpow_ofReal_nonneg hu.le, ← cpow_neg, neg_neg, ofReal_cpow hu.le]
        norm_num
      rw [one_mul, smul_eq_mul, weightedMellinKernel_def, weightedMellinKernel_def,
        integral_congr_ae (Eventually.of_forall hpt), integral_const_mul, integral_const_mul,
        ← hpre, measurePreserving_surfaceInv.setIntegral_preimage_emb
          (surfaceInv K).measurableEmbedding (fun x : normOneSurface K ↦
            weightedLatticeTheta p m (-v) (mixedDual K L)
              (fun ξ ↦ stripCosetWeight L M c ξ.val) (surfaceScale x.val u))] }

@[simp]
theorem stripWeightedFEPair_k
    (p : {w : InfinitePlace K // w.IsReal} → Bool)
    (m : {w : InfinitePlace K // w.IsComplex} → ℤ)
    (v : InfinitePlace K → ℝ) (hv : ∑ w : InfinitePlace K, (mult w : ℝ) * v w = 0)
    {D : Set (realSpace K)} (hD : IsUnitFundamentalDomain K D)
    {L M : Submodule ℤ (mixedSpace K)} [DiscreteTopology L] [IsZLattice ℝ L] [DiscreteTopology M]
    (hLM : L ≤ M) [Fintype (M ⧸ L.comap M.subtype)]
    {c : M → ℂ} (hc_per : ∀ (x : M) (ℓ : L), c (x + ⟨ℓ.val, hLM ℓ.property⟩) = c x) :
    (stripWeightedFEPair p m v hv hD hLM hc_per).k = 1 / 2 := (rfl)

@[simp]
theorem stripWeightedFEPair_ε
    (p : {w : InfinitePlace K // w.IsReal} → Bool)
    (m : {w : InfinitePlace K // w.IsComplex} → ℤ)
    (v : InfinitePlace K → ℝ) (hv : ∑ w : InfinitePlace K, (mult w : ℝ) * v w = 0)
    {D : Set (realSpace K)} (hD : IsUnitFundamentalDomain K D)
    {L M : Submodule ℤ (mixedSpace K)} [DiscreteTopology L] [IsZLattice ℝ L] [DiscreteTopology M]
    (hLM : L ≤ M) [Fintype (M ⧸ L.comap M.subtype)]
    {c : M → ℂ} (hc_per : ∀ (x : M) (ℓ : L), c (x + ⟨ℓ.val, hLM ℓ.property⟩) = c x) :
    (stripWeightedFEPair p m v hv hD hLM hc_per).ε = 1 := (rfl)

@[simp]
theorem stripWeightedFEPair_f
    (p : {w : InfinitePlace K // w.IsReal} → Bool)
    (m : {w : InfinitePlace K // w.IsComplex} → ℤ)
    (v : InfinitePlace K → ℝ) (hv : ∑ w : InfinitePlace K, (mult w : ℝ) * v w = 0)
    {D : Set (realSpace K)} (hD : IsUnitFundamentalDomain K D)
    {L M : Submodule ℤ (mixedSpace K)} [DiscreteTopology L] [IsZLattice ℝ L] [DiscreteTopology M]
    (hLM : L ≤ M) [Fintype (M ⧸ L.comap M.subtype)]
    {c : M → ℂ} (hc_per : ∀ (x : M) (ℓ : L), c (x + ⟨ℓ.val, hLM ℓ.property⟩) = c x) :
    (stripWeightedFEPair p m v hv hD hLM hc_per).f = weightedMellinKernel p m v D M c := (rfl)

@[simp]
theorem stripWeightedFEPair_f₀
    (p : {w : InfinitePlace K // w.IsReal} → Bool)
    (m : {w : InfinitePlace K // w.IsComplex} → ℤ)
    (v : InfinitePlace K → ℝ) (hv : ∑ w : InfinitePlace K, (mult w : ℝ) * v w = 0)
    {D : Set (realSpace K)} (hD : IsUnitFundamentalDomain K D)
    {L M : Submodule ℤ (mixedSpace K)} [DiscreteTopology L] [IsZLattice ℝ L] [DiscreteTopology M]
    (hLM : L ≤ M) [Fintype (M ⧸ L.comap M.subtype)]
    {c : M → ℂ} (hc_per : ∀ (x : M) (ℓ : L), c (x + ⟨ℓ.val, hLM ℓ.property⟩) = c x) :
    (stripWeightedFEPair p m v hv hD hLM hc_per).f₀ = weightedMellinConst p m v D M c := (rfl)

@[simp]
theorem stripWeightedFEPair_g
    (p : {w : InfinitePlace K // w.IsReal} → Bool)
    (m : {w : InfinitePlace K // w.IsComplex} → ℤ)
    (v : InfinitePlace K → ℝ) (hv : ∑ w : InfinitePlace K, (mult w : ℝ) * v w = 0)
    {D : Set (realSpace K)} (hD : IsUnitFundamentalDomain K D)
    {L M : Submodule ℤ (mixedSpace K)} [DiscreteTopology L] [IsZLattice ℝ L] [DiscreteTopology M]
    (hLM : L ≤ M) [Fintype (M ⧸ L.comap M.subtype)]
    {c : M → ℂ} (hc_per : ∀ (x : M) (ℓ : L), c (x + ⟨ℓ.val, hLM ℓ.property⟩) = c x) (u : ℝ) :
    (stripWeightedFEPair p m v hv hD hLM hc_per).g u =
      (ZLattice.covolume L : ℂ)⁻¹ * (-I) ^ harmonicDeg p m *
        weightedMellinKernel p m (-v) D⁻¹ (mixedDual K L)
          (fun ξ ↦ stripCosetWeight L M c ξ.val) u := (rfl)

@[simp]
theorem stripWeightedFEPair_g₀
    (p : {w : InfinitePlace K // w.IsReal} → Bool)
    (m : {w : InfinitePlace K // w.IsComplex} → ℤ)
    (v : InfinitePlace K → ℝ) (hv : ∑ w : InfinitePlace K, (mult w : ℝ) * v w = 0)
    {D : Set (realSpace K)} (hD : IsUnitFundamentalDomain K D)
    {L M : Submodule ℤ (mixedSpace K)} [DiscreteTopology L] [IsZLattice ℝ L] [DiscreteTopology M]
    (hLM : L ≤ M) [Fintype (M ⧸ L.comap M.subtype)]
    {c : M → ℂ} (hc_per : ∀ (x : M) (ℓ : L), c (x + ⟨ℓ.val, hLM ℓ.property⟩) = c x) :
    (stripWeightedFEPair p m v hv hD hLM hc_per).g₀ =
      (ZLattice.covolume L : ℂ)⁻¹ * (-I) ^ harmonicDeg p m *
        weightedMellinConst p m (-v) D⁻¹ (mixedDual K L)
          (fun ξ ↦ stripCosetWeight L M c ξ.val) := (rfl)

end HeckeAnalytic
