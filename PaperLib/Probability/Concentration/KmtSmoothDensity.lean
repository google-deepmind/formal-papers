/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The PaperLib contributors
-/
module

public import PaperLib.Probability.Concentration.KmtCramerTilt
import Mathlib.Analysis.SpecialFunctions.Gaussian.FourierTransform

/-!
# Smooth Gaussian-Mixture Sum Densities and Tilted Fourier Inversion

For a convex mixture `gaussianMixtureLaw pS pB μS vS νB = pS • N(μS, vS) + pB • νB` of a
nondegenerate Gaussian component `N(μS, vS)` (`vS > 0`) and a Borel probability measure `νB` on `ℝ`,
together with its component-tagged product law `gaussianMixturePairLaw pS pB μS vS νB` on
`ℝ × Bool`, this module defines the Gaussian-presence event `gaussianComponentEvent n` (at least
one coordinate drawn from `N(μS, vS)`), constructs the explicit Lebesgue density
`smoothMixtureSumDensity`, proves its exact pushforward density representation, establishes
continuity, positivity, and uniform upper bounds, and derives the exponentially tilted Fourier
inversion formula using standard Lean axioms.

## Main definitions

* `PaperLib.Probability.gaussianComponentEvent`: measurable event in `Fin n → ℝ × Bool` where at
  least one coordinate has component tag `true`.
* `PaperLib.Probability.gaussianMixtureLaw`: mixture measure `pS • N(μS, vS) + pB • νB` on `ℝ`.
* `PaperLib.Probability.gaussianMixturePairLaw`: tagged mixture measure on `ℝ × Bool`.
* `PaperLib.Probability.smoothMixtureSumDensity`: explicit binomial-convolution Lebesgue density
  of the sum `∑ i, (z i).1` restricted to `gaussianComponentEvent n`.
* `PaperLib.Probability.tiltedMixtureGaussianWeight` and
  `PaperLib.Probability.tiltedMixtureTailWeight`: normalized component weights under exponential
  tilting at parameter `h`.

## Main results

* `PaperLib.Probability.gaussianMixturePairLaw_map_fst`,
  `PaperLib.Probability.isProbabilityMeasure_gaussianMixtureLaw`,
  `PaperLib.Probability.isProbabilityMeasure_gaussianMixturePairLaw`, and
  `PaperLib.Probability.measure_gaussianComponentEvent_compl`: marginal, probability-measure,
  and all-tail complement identities for the tagged mixture.
* `PaperLib.Probability.smoothMixtureSumDensity_nonneg`,
  `PaperLib.Probability.smoothMixtureSumDensity_pos`,
  `PaperLib.Probability.smoothMixtureSumDensity_le`,
  `PaperLib.Probability.continuous_smoothMixtureSumDensity`,
  `PaperLib.Probability.measurable_smoothMixtureSumDensity`, and
  `PaperLib.Probability.integrable_smoothMixtureSumDensity`: positivity, uniform upper bound
  `(√(2π vS))⁻¹`, continuity, measurability, and Lebesgue integrability.
* `PaperLib.Probability.smoothMixtureSumDensity_eq_density`: exact Lebesgue density
  identification on `gaussianComponentEvent n`.
* `PaperLib.Probability.continuous_integral_cexp_I_mul`,
  `PaperLib.Probability.tiltedMixtureGaussianWeight_add_tailWeight`,
  `PaperLib.Probability.integral_cexp_tilted_gaussianMixtureLaw`, and
  `PaperLib.Probability.smoothMixtureSumDensity_tilted_fourier`: characteristic-function
  continuity, tilted weight identities, and the exact tilted Fourier inversion identity.

## References

* Harald Cramér, *Sur un nouveau théorème-limite de la théorie des probabilités*, Collected Works
  of Harald Cramér, Springer, 1994, doi:10.1007/978-3-642-40607-2_8.
* János Komlós, Péter Major, and Gábor Tusnády, *An approximation of partial sums of independent
  RV's, and the sample DF. II*, Z. Wahrsch. Verw. Gebiete 34 (1976), 33–58,
  doi:10.1007/bf00532688.
* Miklós Csörgő and Pál Révész, *Strong Approximations in Probability and Statistics*,
  Academic Press, 1981, doi:10.1016/c2013-0-10553-3.
* Uwe Einmahl, *Extensions of results of Komlós, Major, and Tusnády to the multivariate case*,
  J. Multivariate Anal. 28 (1989), 20–68, doi:10.1016/0047-259x(89)90097-3.
* Andrei Yu. Zaitsev, *Multidimensional version of the results of Komlós, Major and Tusnády for
  vectors with finite exponential moments*, ESAIM Probab. Statist. 2 (1998), 41–108,
  doi:10.1051/ps:1998103.
* Rabi N. Bhattacharya and R. Ranga Rao, *Normal Approximation and Asymptotic Expansions*,
  SIAM, 2010, doi:10.1137/1.9780898719895.
-/

public section

open MeasureTheory ProbabilityTheory Set Filter Real
open scoped ENNReal NNReal BigOperators

namespace PaperLib.Probability

/-! ### Smooth Component Event, Mixture Laws, and Sum Density -/

section SmoothDensityDefs

/-- Event that at least one coordinate in `Fin n` comes from the Gaussian mixture component. -/
@[expose] def gaussianComponentEvent (n : ℕ) : Set (Fin n → ℝ × Bool) :=
  {z | ∃ i : Fin n, (z i).2 = true}

/-- Membership characterization for `gaussianComponentEvent`. -/
lemma mem_gaussianComponentEvent_iff {n : ℕ} {z : Fin n → ℝ × Bool} :
    z ∈ gaussianComponentEvent n ↔ ∃ i : Fin n, (z i).2 = true := Iff.rfl

/-- On zero coordinates, `gaussianComponentEvent 0` is empty. -/
@[simp] lemma gaussianComponentEvent_zero : gaussianComponentEvent 0 = ∅ := by
  ext z
  simp only [mem_gaussianComponentEvent_iff, mem_empty_iff_false, iff_false, not_exists]
  intro i
  exact i.elim0

/-- `gaussianComponentEvent n` is measurable for every `n`. -/
lemma measurableSet_gaussianComponentEvent (n : ℕ) :
    MeasurableSet (gaussianComponentEvent n) := by
  have heq : gaussianComponentEvent n =
      ⋃ i : Fin n, {z : Fin n → ℝ × Bool | (z i).2 = true} := by
    ext z
    simp only [mem_gaussianComponentEvent_iff, mem_iUnion, mem_ofPred_eq]
  rw [heq]
  exact MeasurableSet.iUnion fun i ↦
    (measurable_snd.comp (measurable_pi_apply i)) (measurableSet_singleton true)

/-- Mixture measure `pS • N(μS, vS) + pB • νB` on `ℝ`. -/
@[expose] noncomputable def gaussianMixtureLaw (pS pB μS : ℝ) (vS : ℝ≥0)
    (νB : Measure ℝ) : Measure ℝ :=
  ENNReal.ofReal pS • gaussianReal μS vS + ENNReal.ofReal pB • νB

/-- Paired mixture measure on `ℝ × Bool` tagging Gaussian draws `true` and `νB` draws `false`. -/
@[expose] noncomputable def gaussianMixturePairLaw (pS pB μS : ℝ) (vS : ℝ≥0)
    (νB : Measure ℝ) : Measure (ℝ × Bool) :=
  ENNReal.ofReal pS • ((gaussianReal μS vS).map fun y ↦ (y, true)) +
    ENNReal.ofReal pB • (νB.map fun y ↦ (y, false))

private lemma isFiniteMeasure_gaussianMixturePairLaw (pS pB μS : ℝ) (vS : ℝ≥0)
    (νB : Measure ℝ) [IsFiniteMeasure νB] :
    IsFiniteMeasure (gaussianMixturePairLaw pS pB μS vS νB) := by
  refine ⟨?_⟩
  have h1 : Measurable (fun y : ℝ ↦ (y, true)) := measurable_id.prodMk measurable_const
  have h2 : Measurable (fun y : ℝ ↦ (y, false)) := measurable_id.prodMk measurable_const
  rw [gaussianMixturePairLaw, add_apply, smul_apply, smul_apply,
    Measure.map_apply h1 MeasurableSet.univ, Measure.map_apply h2 MeasurableSet.univ,
    preimage_univ, preimage_univ, smul_eq_mul, smul_eq_mul]
  exact ENNReal.add_lt_top.mpr
    ⟨ENNReal.mul_lt_top ENNReal.ofReal_lt_top (measure_lt_top _ _),
      ENNReal.mul_lt_top ENNReal.ofReal_lt_top (measure_lt_top _ _)⟩

private lemma neZero_gaussianMixtureLaw {pS : ℝ} (hpS : 0 < pS) (pB μS : ℝ) (vS : ℝ≥0)
    (νB : Measure ℝ) :
    NeZero (gaussianMixtureLaw pS pB μS vS νB) := by
  refine ⟨fun h ↦ ?_⟩
  have h0 := congrArg (fun μ : Measure ℝ ↦ μ Set.univ) h
  rw [gaussianMixtureLaw, add_apply, smul_apply, smul_apply, measure_univ, smul_eq_mul,
    mul_one, FunLike.coe_zero, Pi.zero_apply] at h0
  exact (ENNReal.ofReal_pos.mpr hpS).ne' (add_eq_zero.mp h0).1

/-- Pushing forward `gaussianMixturePairLaw` along `Prod.fst` recovers `gaussianMixtureLaw`. -/
lemma gaussianMixturePairLaw_map_fst (pS pB μS : ℝ) (vS : ℝ≥0) (νB : Measure ℝ) :
    (gaussianMixturePairLaw pS pB μS vS νB).map Prod.fst =
      gaussianMixtureLaw pS pB μS vS νB := by
  have h1 : Measurable (fun y : ℝ ↦ (y, true)) := measurable_id.prodMk measurable_const
  have h2 : Measurable (fun y : ℝ ↦ (y, false)) := measurable_id.prodMk measurable_const
  rw [gaussianMixturePairLaw, gaussianMixtureLaw, Measure.map_add _ _ measurable_fst,
    Measure.map_smul _ measurable_fst.aemeasurable,
    Measure.map_smul _ measurable_fst.aemeasurable,
    Measure.map_map measurable_fst h1, Measure.map_map measurable_fst h2]
  have hf1 : Prod.fst ∘ (fun y : ℝ ↦ (y, true)) = id := rfl
  have hf2 : Prod.fst ∘ (fun y : ℝ ↦ (y, false)) = id := rfl
  rw [hf1, hf2, Measure.map_id, Measure.map_id]

/-- `gaussianMixtureLaw` is a probability measure when `pS, pB ≥ 0`, `pS + pB = 1`, and `νB` is a
probability measure. -/
lemma isProbabilityMeasure_gaussianMixtureLaw {pS pB : ℝ} (hpS : 0 ≤ pS) (hpB : 0 ≤ pB)
    (hsum : pS + pB = 1) (μS : ℝ) (vS : ℝ≥0) (νB : Measure ℝ) [IsProbabilityMeasure νB] :
    IsProbabilityMeasure (gaussianMixtureLaw pS pB μS vS νB) := by
  constructor
  rw [gaussianMixtureLaw, add_apply, smul_apply, smul_apply, measure_univ, measure_univ,
    smul_eq_mul, smul_eq_mul, mul_one, mul_one, ← ENNReal.ofReal_add hpS hpB, hsum,
    ENNReal.ofReal_one]

/-- `gaussianMixturePairLaw` is a probability measure when `pS, pB ≥ 0`, `pS + pB = 1`, and `νB`
is a probability measure. -/
lemma isProbabilityMeasure_gaussianMixturePairLaw {pS pB : ℝ} (hpS : 0 ≤ pS) (hpB : 0 ≤ pB)
    (hsum : pS + pB = 1) (μS : ℝ) (vS : ℝ≥0) (νB : Measure ℝ) [IsProbabilityMeasure νB] :
    IsProbabilityMeasure (gaussianMixturePairLaw pS pB μS vS νB) := by
  constructor
  have h1 : Measurable (fun y : ℝ ↦ (y, true)) := measurable_id.prodMk measurable_const
  have h2 : Measurable (fun y : ℝ ↦ (y, false)) := measurable_id.prodMk measurable_const
  rw [gaussianMixturePairLaw, add_apply, smul_apply, smul_apply,
    Measure.map_apply h1 MeasurableSet.univ, Measure.map_apply h2 MeasurableSet.univ,
    preimage_univ, preimage_univ, measure_univ, measure_univ, smul_eq_mul, smul_eq_mul,
    mul_one, mul_one, ← ENNReal.ofReal_add hpS hpB, hsum, ENNReal.ofReal_one]

/-- Probability of the complementary all-tail event `(gaussianComponentEvent n)ᶜ`. -/
lemma measure_gaussianComponentEvent_compl (pS : ℝ) {pB : ℝ} (hpB : 0 ≤ pB) (μS : ℝ)
    (vS : ℝ≥0) (νB : Measure ℝ) [IsProbabilityMeasure νB] (n : ℕ) :
    (Measure.pi fun _ : Fin n ↦ gaussianMixturePairLaw pS pB μS vS νB)
        (gaussianComponentEvent n)ᶜ =
      ENNReal.ofReal (pB ^ n) := by
  have : IsFiniteMeasure (gaussianMixturePairLaw pS pB μS vS νB) :=
    isFiniteMeasure_gaussianMixturePairLaw pS pB μS vS νB
  have hrect : (gaussianComponentEvent n)ᶜ =
      Set.univ.pi fun _ : Fin n ↦ {p : ℝ × Bool | p.2 = false} := by
    ext z
    simp only [Set.mem_compl_iff, mem_gaussianComponentEvent_iff, not_exists, Set.mem_univ_pi,
      Set.mem_ofPred_eq, Bool.eq_false_iff]
  rw [hrect, Measure.pi_pi]
  have hmf : MeasurableSet {p : ℝ × Bool | p.2 = false} :=
    measurable_snd (measurableSet_singleton false)
  have hmk_t : Measurable (fun y : ℝ ↦ (y, true)) := measurable_id.prodMk measurable_const
  have hmk_f : Measurable (fun y : ℝ ↦ (y, false)) := measurable_id.prodMk measurable_const
  have hsingle : gaussianMixturePairLaw pS pB μS vS νB {p : ℝ × Bool | p.2 = false} =
      ENNReal.ofReal pB := by
    rw [gaussianMixturePairLaw, add_apply, smul_apply, smul_apply,
      Measure.map_apply hmk_t hmf, Measure.map_apply hmk_f hmf]
    have h1 : (fun y : ℝ ↦ (y, true)) ⁻¹' {p : ℝ × Bool | p.2 = false} = ∅ := by
      ext y; simp
    have h2 : (fun y : ℝ ↦ (y, false)) ⁻¹' {p : ℝ × Bool | p.2 = false} = Set.univ := by
      ext y; simp
    rw [h1, h2, measure_empty, measure_univ, smul_zero, zero_add, smul_eq_mul, mul_one]
  simp only [hsingle, Finset.prod_const, Finset.card_univ, Fintype.card_fin,
    ← ENNReal.ofReal_pow hpB]

/-- Explicit smooth Lebesgue density of the sum `∑ i, (z i).1` restricted to
`gaussianComponentEvent n`. -/
@[expose] noncomputable def smoothMixtureSumDensity (pS pB μS : ℝ) (vS : ℝ≥0) (νB : Measure ℝ)
    (n : ℕ) (x : ℝ) : ℝ :=
  ∑ j ∈ Finset.Icc 1 n, (n.choose j : ℝ) * pS ^ j * pB ^ (n - j) *
    ∫ y, gaussianPDFReal ((j : ℝ) * μS) ((j : ℝ≥0) * vS) (x - y) ∂(kmtSumLaw νB (n - j))

/-- On zero coordinates, `smoothMixtureSumDensity` vanishes identically. -/
@[simp] lemma smoothMixtureSumDensity_zero (pS pB μS : ℝ) (vS : ℝ≥0) (νB : Measure ℝ) (x : ℝ) :
    smoothMixtureSumDensity pS pB μS vS νB 0 x = 0 := by
  simp only [smoothMixtureSumDensity, Finset.Icc_eq_empty_of_lt (by omega : 0 < 1),
    Finset.sum_empty]

private lemma gaussianPDFReal_le_inv_sqrt {μ : ℝ} {v : ℝ≥0} (hv : 0 < (v : ℝ)) (x : ℝ) :
    gaussianPDFReal μ v x ≤ (Real.sqrt (2 * Real.pi * (v : ℝ)))⁻¹ := by
  rw [gaussianPDFReal_def]
  have hsq : 0 ≤ (Real.sqrt (2 * Real.pi * (v : ℝ)))⁻¹ :=
    inv_nonneg.mpr (Real.sqrt_nonneg _)
  have hexp : Real.exp (-(x - μ) ^ 2 / (2 * (v : ℝ))) ≤ 1 := by
    rw [Real.exp_le_one_iff]
    exact div_nonpos_of_nonpos_of_nonneg (neg_nonpos.mpr (sq_nonneg _)) (by positivity)
  simpa using mul_le_mul_of_nonneg_left hexp hsq

private lemma gaussianPDFReal_le_of_le_var {μ : ℝ} {v₁ v₂ : ℝ≥0} (hv₁ : 0 < (v₁ : ℝ))
    (hle : (v₁ : ℝ) ≤ (v₂ : ℝ)) (x : ℝ) :
    gaussianPDFReal μ v₂ x ≤ (Real.sqrt (2 * Real.pi * (v₁ : ℝ)))⁻¹ := by
  have hv₂ : 0 < (v₂ : ℝ) := lt_of_lt_of_le hv₁ hle
  refine (gaussianPDFReal_le_inv_sqrt hv₂ x).trans ?_
  exact inv_anti₀ (Real.sqrt_pos.mpr (by positivity))
    (Real.sqrt_le_sqrt (by nlinarith [Real.pi_pos]))

private lemma integrable_gaussianPDFReal_sub (μ : ℝ) {v₀ v : ℝ≥0} (hv₀ : 0 < (v₀ : ℝ))
    (hle : (v₀ : ℝ) ≤ (v : ℝ)) (η : Measure ℝ) [IsProbabilityMeasure η] (x : ℝ) :
    Integrable (fun y : ℝ ↦ gaussianPDFReal μ v (x - y)) η := by
  refine (integrable_const (Real.sqrt (2 * Real.pi * (v₀ : ℝ)))⁻¹).mono' ?_ ?_
  · exact ((measurable_gaussianPDFReal _ _).comp
      (measurable_const.sub measurable_id)).aestronglyMeasurable
  · exact ae_of_all _ fun y ↦ by
      rw [Real.norm_eq_abs, abs_of_nonneg (gaussianPDFReal_nonneg _ _ _)]
      exact gaussianPDFReal_le_of_le_var hv₀ hle (x - y)

private lemma continuous_integral_gaussianPDFReal_sub (μ : ℝ) {v₀ v : ℝ≥0} (hv₀ : 0 < (v₀ : ℝ))
    (hle : (v₀ : ℝ) ≤ (v : ℝ)) (η : Measure ℝ) [IsProbabilityMeasure η] :
    Continuous (fun x : ℝ ↦ ∫ y, gaussianPDFReal μ v (x - y) ∂η) := by
  refine continuous_of_dominated (bound := fun _ ↦ (Real.sqrt (2 * Real.pi * (v₀ : ℝ)))⁻¹)
    ?_ ?_ (integrable_const _) ?_
  · intro x
    exact ((measurable_gaussianPDFReal _ _).comp
      (measurable_const.sub measurable_id)).aestronglyMeasurable
  · intro x
    exact ae_of_all _ fun y ↦ by
      rw [Real.norm_eq_abs, abs_of_nonneg (gaussianPDFReal_nonneg _ _ _)]
      exact gaussianPDFReal_le_of_le_var hv₀ hle (x - y)
  · exact ae_of_all _ fun y ↦ by
      rw [gaussianPDFReal_def]
      fun_prop

/-- Nonnegativity of `smoothMixtureSumDensity` when `pS ≥ 0` and `pB ≥ 0`. -/
lemma smoothMixtureSumDensity_nonneg {pS pB : ℝ} (hpS : 0 ≤ pS) (hpB : 0 ≤ pB) (μS : ℝ)
    (vS : ℝ≥0) (νB : Measure ℝ) (n : ℕ) (x : ℝ) :
    0 ≤ smoothMixtureSumDensity pS pB μS vS νB n x := by
  unfold smoothMixtureSumDensity
  refine Finset.sum_nonneg fun j _ ↦ mul_nonneg ?_ ?_
  · exact mul_nonneg (mul_nonneg (Nat.cast_nonneg _) (pow_nonneg hpS _)) (pow_nonneg hpB _)
  · exact integral_nonneg fun y ↦ gaussianPDFReal_nonneg _ _ _

private lemma kmtSumLaw_zero (μ : Measure ℝ) [IsProbabilityMeasure μ] :
    kmtSumLaw μ 0 = Measure.dirac 0 := by
  rw [kmtSumLaw_def]
  have h0 : (fun z : Fin 0 → ℝ ↦ ∑ i : Fin 0, z i) = fun _ ↦ (0 : ℝ) := by
    ext z; simp
  rw [h0, Measure.map_const, measure_univ, one_smul]

/-- Strict positivity of `smoothMixtureSumDensity` for `n ≥ 1`, `pS > 0`, `pB ≥ 0`, and
`vS > 0`. -/
lemma smoothMixtureSumDensity_pos {pS pB : ℝ} (hpS : 0 < pS) (hpB : 0 ≤ pB) (μS : ℝ)
    {vS : ℝ≥0} (hvS : 0 < (vS : ℝ)) (νB : Measure ℝ) [IsProbabilityMeasure νB]
    {n : ℕ} (hn : 1 ≤ n) (x : ℝ) :
    0 < smoothMixtureSumDensity pS pB μS vS νB n x := by
  unfold smoothMixtureSumDensity
  let f : ℕ → ℝ := fun j ↦ (n.choose j : ℝ) * pS ^ j * pB ^ (n - j) *
    ∫ y, gaussianPDFReal ((j : ℝ) * μS) ((j : ℝ≥0) * vS) (x - y) ∂(kmtSumLaw νB (n - j))
  change 0 < ∑ j ∈ Finset.Icc 1 n, f j
  have hmem : n ∈ Finset.Icc 1 n := Finset.mem_Icc.mpr ⟨hn, le_rfl⟩
  have hterm_pos : 0 < f n := by
    dsimp only [f]
    have hsub : n - n = 0 := Nat.sub_self n
    rw [hsub, kmtSumLaw_zero, integral_dirac, sub_zero, Nat.choose_self, Nat.cast_one, one_mul,
      pow_zero, mul_one]
    have hv : (n : ℝ≥0) * vS ≠ 0 := by
      have hn0 : (n : ℝ≥0) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
      have hv0 : vS ≠ 0 := NNReal.coe_ne_zero.mp hvS.ne'
      exact mul_ne_zero hn0 hv0
    exact mul_pos (pow_pos hpS n) (gaussianPDFReal_pos _ _ _ hv)
  refine lt_of_lt_of_le hterm_pos ?_
  exact Finset.single_le_sum (f := f) (fun j _ ↦ mul_nonneg
    (mul_nonneg (mul_nonneg (Nat.cast_nonneg _) (pow_nonneg hpS.le _)) (pow_nonneg hpB _))
    (integral_nonneg fun y ↦ gaussianPDFReal_nonneg _ _ _)) hmem

private lemma sum_choose_Icc_one (p q : ℝ) (n : ℕ) :
    ∑ j ∈ Finset.Icc 1 n, (n.choose j : ℝ) * p ^ j * q ^ (n - j) = (p + q) ^ n - q ^ n := by
  have hadd := add_pow p q n
  have hsplit : Finset.range (n + 1) = insert 0 (Finset.Icc 1 n) := by
    ext k
    simp only [Finset.mem_range, Finset.mem_insert, Finset.mem_Icc]
    omega
  have h0not : (0 : ℕ) ∉ Finset.Icc 1 n := by simp
  rw [hsplit, Finset.sum_insert h0not] at hadd
  simp only [pow_zero, Nat.sub_zero, Nat.choose_zero_right, Nat.cast_one, one_mul, mul_one]
    at hadd
  have hrew : ∑ j ∈ Finset.Icc 1 n, (n.choose j : ℝ) * p ^ j * q ^ (n - j) =
      ∑ j ∈ Finset.Icc 1 n, p ^ j * q ^ (n - j) * (n.choose j : ℝ) :=
    Finset.sum_congr rfl fun j _ ↦ by ring
  rw [hrew]
  linarith

/-- Uniform upper bound `(√(2π vS))⁻¹` on `smoothMixtureSumDensity`. -/
lemma smoothMixtureSumDensity_le {pS pB : ℝ} (hpS : 0 ≤ pS) (hpB : 0 ≤ pB)
    (hsum : pS + pB = 1) (μS : ℝ) {vS : ℝ≥0} (hvS : 0 < (vS : ℝ)) (νB : Measure ℝ)
    [IsProbabilityMeasure νB] (n : ℕ) (x : ℝ) :
    smoothMixtureSumDensity pS pB μS vS νB n x ≤ (Real.sqrt (2 * Real.pi * (vS : ℝ)))⁻¹ := by
  unfold smoothMixtureSumDensity
  have hbound : ∀ j ∈ Finset.Icc 1 n,
      ∫ y, gaussianPDFReal ((j : ℝ) * μS) ((j : ℝ≥0) * vS) (x - y)
        ∂(kmtSumLaw νB (n - j)) ≤ (Real.sqrt (2 * Real.pi * (vS : ℝ)))⁻¹ := by
    intro j hj
    have hj1 : (1 : ℝ) ≤ (j : ℝ) := by exact_mod_cast (Finset.mem_Icc.mp hj).1
    have hle : (vS : ℝ) ≤ ((j : ℝ≥0) * vS : ℝ≥0) := by
      simp only [NNReal.coe_mul, NNReal.coe_natCast]
      nlinarith
    have hpt : ∀ y : ℝ,
        gaussianPDFReal ((j : ℝ) * μS) ((j : ℝ≥0) * vS) (x - y) ≤
          (Real.sqrt (2 * Real.pi * (vS : ℝ)))⁻¹ := fun y ↦
      gaussianPDFReal_le_of_le_var hvS hle (x - y)
    have hint := integrable_gaussianPDFReal_sub ((j : ℝ) * μS) hvS hle
      (kmtSumLaw νB (n - j)) x
    calc ∫ y, gaussianPDFReal ((j : ℝ) * μS) ((j : ℝ≥0) * vS) (x - y)
          ∂(kmtSumLaw νB (n - j))
        ≤ ∫ _y, (Real.sqrt (2 * Real.pi * (vS : ℝ)))⁻¹ ∂(kmtSumLaw νB (n - j)) :=
          integral_mono hint (integrable_const _) hpt
      _ = (Real.sqrt (2 * Real.pi * (vS : ℝ)))⁻¹ := by
          rw [integral_const, probReal_univ, one_smul]
  calc ∑ j ∈ Finset.Icc 1 n, (n.choose j : ℝ) * pS ^ j * pB ^ (n - j) *
        ∫ y, gaussianPDFReal ((j : ℝ) * μS) ((j : ℝ≥0) * vS) (x - y)
          ∂(kmtSumLaw νB (n - j))
      ≤ ∑ j ∈ Finset.Icc 1 n, (n.choose j : ℝ) * pS ^ j * pB ^ (n - j) *
        (Real.sqrt (2 * Real.pi * (vS : ℝ)))⁻¹ := by
        refine Finset.sum_le_sum fun j hj ↦ mul_le_mul_of_nonneg_left (hbound j hj) ?_
        exact mul_nonneg (mul_nonneg (Nat.cast_nonneg _) (pow_nonneg hpS _)) (pow_nonneg hpB _)
    _ = (∑ j ∈ Finset.Icc 1 n, (n.choose j : ℝ) * pS ^ j * pB ^ (n - j)) *
        (Real.sqrt (2 * Real.pi * (vS : ℝ)))⁻¹ := by rw [Finset.sum_mul]
    _ = (1 - pB ^ n) * (Real.sqrt (2 * Real.pi * (vS : ℝ)))⁻¹ := by
        rw [sum_choose_Icc_one, hsum, one_pow]
    _ ≤ 1 * (Real.sqrt (2 * Real.pi * (vS : ℝ)))⁻¹ := by
        refine mul_le_mul_of_nonneg_right ?_ (inv_nonneg.mpr (Real.sqrt_nonneg _))
        linarith [pow_nonneg hpB n]
    _ = (Real.sqrt (2 * Real.pi * (vS : ℝ)))⁻¹ := one_mul _

private lemma continuous_sum_finset {ι : Type*} (s : Finset ι) (f : ι → ℝ → ℝ)
    (hf : ∀ i ∈ s, Continuous (f i)) :
    Continuous (fun x : ℝ ↦ ∑ i ∈ s, f i x) := by
  classical
  induction s using Finset.induction_on with
  | empty => simpa using continuous_const
  | @insert a s ha ih =>
    have h1 := hf a (Finset.mem_insert_self a s)
    have h2 := ih fun i hi ↦ hf i (Finset.mem_insert_of_mem hi)
    have heq : (fun x : ℝ ↦ ∑ i ∈ insert a s, f i x) =
        fun x : ℝ ↦ f a x + ∑ i ∈ s, f i x := by
      ext x; exact Finset.sum_insert ha
    rw [heq]
    exact h1.add h2

/-- Continuity of `smoothMixtureSumDensity` in `x` when `vS > 0`. -/
lemma continuous_smoothMixtureSumDensity (pS pB μS : ℝ) {vS : ℝ≥0} (hvS : 0 < (vS : ℝ))
    (νB : Measure ℝ) [IsProbabilityMeasure νB] (n : ℕ) :
    Continuous (smoothMixtureSumDensity pS pB μS vS νB n) := by
  unfold smoothMixtureSumDensity
  refine continuous_sum_finset (Finset.Icc 1 n) _ fun j hj ↦ ?_
  have hj1 : (1 : ℝ) ≤ (j : ℝ) := by exact_mod_cast (Finset.mem_Icc.mp hj).1
  have hle : (vS : ℝ) ≤ ((j : ℝ≥0) * vS : ℝ≥0) := by
    simp only [NNReal.coe_mul, NNReal.coe_natCast]
    nlinarith
  exact continuous_const.mul (continuous_integral_gaussianPDFReal_sub ((j : ℝ) * μS) hvS hle
    (kmtSumLaw νB (n - j)))

/-- Measurability of `smoothMixtureSumDensity` in `x` when `vS > 0`. -/
lemma measurable_smoothMixtureSumDensity (pS pB μS : ℝ) {vS : ℝ≥0} (hvS : 0 < (vS : ℝ))
    (νB : Measure ℝ) [IsProbabilityMeasure νB] (n : ℕ) :
    Measurable (smoothMixtureSumDensity pS pB μS vS νB n) :=
  (continuous_smoothMixtureSumDensity pS pB μS hvS νB n).measurable

private lemma kmtSumLaw_gaussianReal (μ : ℝ) (v : ℝ≥0) (m : ℕ) :
    kmtSumLaw (gaussianReal μ v) m = gaussianReal ((m : ℝ) * μ) ((m : ℝ≥0) * v) := by
  induction m with
  | zero =>
    rw [kmtSumLaw_zero]
    simp [gaussianReal_zero_var]
  | succ m ih =>
    rw [kmtSumLaw_def]
    have hsplit : (Measure.pi fun _ : Fin (m + 1) ↦ gaussianReal μ v).map
        (fun z : Fin (m + 1) → ℝ ↦ ∑ i, z i) =
        ((Measure.pi fun _ : Fin m ↦ gaussianReal μ v).prod (gaussianReal μ v)).map
          (fun p ↦ (∑ i : Fin m, p.1 i) + p.2) := by
      have hmp := MeasureTheory.measurePreserving_piFinSuccAbove
        (fun _ : Fin (m + 1) ↦ gaussianReal μ v) (Fin.last m)
      have hrev : Measure.pi (fun _ : Fin (m + 1) ↦ gaussianReal μ v) =
          ((gaussianReal μ v).prod (Measure.pi fun _ : Fin m ↦ gaussianReal μ v)).map
            (MeasurableEquiv.piFinSuccAbove (fun _ : Fin (m + 1) ↦ ℝ) (Fin.last m)).symm :=
        (hmp.symm.map_eq).symm
      rw [hrev, Measure.map_map (by fun_prop) (MeasurableEquiv.measurable _)]
      have hswap : ((Measure.pi fun _ : Fin m ↦ gaussianReal μ v).prod (gaussianReal μ v)).map
          Prod.swap =
          (gaussianReal μ v).prod (Measure.pi fun _ : Fin m ↦ gaussianReal μ v) :=
        Measure.prod_swap
      rw [← hswap, Measure.map_map (by fun_prop) measurable_swap]
      congr 1
      funext ⟨w, x⟩
      simp only [Function.comp_apply, Prod.swap_prod_mk]
      rw [Fin.sum_univ_castSucc]
      simp only [MeasurableEquiv.piFinSuccAbove_symm_apply, Fin.insertNthEquiv_apply,
        Fin.insertNth_apply_same]
      congr 1
      refine Finset.sum_congr rfl fun i _ ↦ ?_
      have hcast : i.castSucc = (Fin.last m).succAbove i := by
        simp [Fin.succAbove_last]
      rw [hcast, Fin.insertNth_apply_succAbove]
    rw [hsplit]
    have hprod_map : ((Measure.pi fun _ : Fin m ↦ gaussianReal μ v).prod (gaussianReal μ v)).map
        (fun p ↦ (∑ i : Fin m, p.1 i) + p.2) =
        ((kmtSumLaw (gaussianReal μ v) m).prod (gaussianReal μ v)).map (fun p ↦ p.1 + p.2) := by
      have h1 : Measurable (fun z : Fin m → ℝ ↦ ∑ i, z i) := by fun_prop
      have h2 : ((Measure.pi fun _ : Fin m ↦ gaussianReal μ v).prod (gaussianReal μ v)).map
          (Prod.map (fun z : Fin m → ℝ ↦ ∑ i, z i) id) =
          (kmtSumLaw (gaussianReal μ v) m).prod (gaussianReal μ v) := by
        rw [← Measure.map_prod_map _ _ h1 measurable_id, Measure.map_id, ← kmtSumLaw_def]
      rw [← h2, Measure.map_map (by fun_prop) (h1.prodMap measurable_id)]
      rfl
    rw [hprod_map, ih]
    change (gaussianReal ((m : ℝ) * μ) ((m : ℝ≥0) * v)) ∗ (gaussianReal μ v) = _
    rw [gaussianReal_conv_gaussianReal]
    congr 1 <;> push_cast <;> ring

private lemma conv_withDensity_eq (f : ℝ → ℝ) (hf_meas : Measurable f)
    (μ : Measure ℝ) [IsProbabilityMeasure μ] :
    ((volume.withDensity fun x ↦ ENNReal.ofReal (f x)).prod μ).map (fun p ↦ p.1 + p.2) =
      volume.withDensity (fun x ↦ ∫⁻ y, ENNReal.ofReal (f (x - y)) ∂μ) := by
  ext s hs
  have hadd_m : Measurable (fun p : ℝ × ℝ ↦ p.1 + p.2) := by fun_prop
  have hpre_meas : MeasurableSet ((fun p : ℝ × ℝ ↦ p.1 + p.2) ⁻¹' s) := hs.preimage hadd_m
  rw [Measure.map_apply hadd_m hs, withDensity_apply _ hs, ← lintegral_indicator_one hpre_meas]
  have hswap : ∫⁻ p : ℝ × ℝ, ((fun q : ℝ × ℝ ↦ q.1 + q.2) ⁻¹' s).indicator 1 p
      ∂((volume.withDensity fun u ↦ ENNReal.ofReal (f u)).prod μ) =
      ∫⁻ y, ∫⁻ u, s.indicator 1 (u + y) * ENNReal.ofReal (f u) ∂volume ∂μ := by
    rw [lintegral_prod_symm _ (measurable_one.indicator hpre_meas).aemeasurable]
    refine lintegral_congr fun y ↦ ?_
    have hmy : Measurable
        (fun u : ℝ ↦ ((fun q : ℝ × ℝ ↦ q.1 + q.2) ⁻¹' s).indicator (1 : ℝ × ℝ → ℝ≥0∞) (u, y)) :=
      (measurable_one.indicator hpre_meas).comp (measurable_id.prodMk measurable_const)
    rw [lintegral_withDensity_eq_lintegral_mul _ hf_meas.ennreal_ofReal hmy]
    refine lintegral_congr fun u ↦ ?_
    by_cases hu : u + y ∈ s <;> simp [hu, mul_comm]
  rw [hswap]
  have htrans : ∀ y : ℝ, ∫⁻ u, s.indicator 1 (u + y) * ENNReal.ofReal (f u) ∂volume =
      ∫⁻ x in s, ENNReal.ofReal (f (x - y)) ∂volume := by
    intro y
    have hshift := lintegral_add_right_eq_self (μ := volume)
      (fun u : ℝ ↦ s.indicator 1 u * ENNReal.ofReal (f (u - y))) y
    have heq : (fun u : ℝ ↦ s.indicator 1 (u + y) * ENNReal.ofReal (f u)) =
        (fun u : ℝ ↦ s.indicator 1 (u + y) * ENNReal.ofReal (f (u + y - y))) := by
      ext u; simp [add_sub_cancel_right]
    rw [heq, hshift, ← lintegral_indicator hs]
    refine lintegral_congr fun x ↦ ?_
    by_cases hx : x ∈ s <;> simp [hx]
  simp_rw [htrans]
  rw [lintegral_lintegral_swap]
  exact ((hf_meas.comp (measurable_snd.sub measurable_fst)).ennreal_ofReal).aemeasurable

private lemma kmtSumLaw_pi_subtype {α : Type*} [Fintype α] {m : ℕ} (e : α ≃ Fin m)
    (μ : Measure ℝ) [SigmaFinite μ] :
    (Measure.pi fun _ : α ↦ μ).map (fun y ↦ ∑ i : α, y i) = kmtSumLaw μ m := by
  rw [kmtSumLaw_def]
  have hmp := MeasureTheory.measurePreserving_piCongrLeft (fun _ : Fin m ↦ μ) e
  rw [← hmp.map_eq, Measure.map_map (by fun_prop) (MeasurableEquiv.measurable _)]
  congr 1; ext y
  simp only [Function.comp_apply, MeasurableEquiv.coe_piCongrLeft]
  rw [← Equiv.sum_comp e (fun j ↦ Equiv.piCongrLeft (fun _ : Fin m ↦ ℝ) e y j)]
  simp only [Equiv.piCongrLeft_apply_apply]

private lemma map_sum_pi_restrict_subset {pS pB : ℝ} (hpS : 0 ≤ pS) (hpB : 0 ≤ pB) (μS : ℝ)
    {vS : ℝ≥0} (hvS : 0 < (vS : ℝ)) (νB : Measure ℝ) [IsProbabilityMeasure νB]
    {n : ℕ} (S : Finset (Fin n)) (hS : S.Nonempty) :
    ((Measure.pi fun _ : Fin n ↦ gaussianMixturePairLaw pS pB μS vS νB).restrict
      {z : Fin n → ℝ × Bool | ∀ i, (z i).2 = decide (i ∈ S)}).map
      (fun z ↦ ∑ i, (z i).1) =
      ENNReal.ofReal (pS ^ S.card * pB ^ (n - S.card)) •
        volume.withDensity (fun x ↦ ENNReal.ofReal (∫ y,
          gaussianPDFReal ((S.card : ℝ) * μS) ((S.card : ℝ≥0) * vS) (x - y)
            ∂(kmtSumLaw νB (n - S.card)))) := by
  have : IsFiniteMeasure (gaussianMixturePairLaw pS pB μS vS νB) :=
    isFiniteMeasure_gaussianMixturePairLaw pS pB μS vS νB
  let μi : Fin n → Measure (ℝ × Bool) := fun i ↦
    (gaussianMixturePairLaw pS pB μS vS νB).restrict {p : ℝ × Bool | p.2 = decide (i ∈ S)}
  have hmt : MeasurableSet {p : ℝ × Bool | p.2 = true} :=
    measurable_snd (measurableSet_singleton true)
  have hmf : MeasurableSet {p : ℝ × Bool | p.2 = false} :=
    measurable_snd (measurableSet_singleton false)
  have hmk_t : Measurable (fun y : ℝ ↦ (y, true)) := measurable_id.prodMk measurable_const
  have hmk_f : Measurable (fun y : ℝ ↦ (y, false)) := measurable_id.prodMk measurable_const
  have hμi_true : ∀ i ∈ S,
      μi i = ENNReal.ofReal pS • ((gaussianReal μS vS).map fun y ↦ (y, true)) := by
    intro i hi
    have hset : {p : ℝ × Bool | p.2 = decide (i ∈ S)} = {p : ℝ × Bool | p.2 = true} := by
      ext p; simp [hi]
    change (gaussianMixturePairLaw pS pB μS vS νB).restrict
      {p : ℝ × Bool | p.2 = decide (i ∈ S)} = _
    rw [hset, gaussianMixturePairLaw, Measure.restrict_add, Measure.restrict_smul,
      Measure.restrict_smul]
    have h1 : ((gaussianReal μS vS).map fun y ↦ (y, true)).restrict
        {p : ℝ × Bool | p.2 = true} = (gaussianReal μS vS).map fun y ↦ (y, true) :=
      Measure.restrict_eq_self_of_ae_mem
        ((ae_map_iff hmk_t.aemeasurable hmt).mpr (ae_of_all _ fun _ ↦ rfl))
    have h2 : (νB.map fun y ↦ (y, false)).restrict {p : ℝ × Bool | p.2 = true} = 0 := by
      rw [Measure.restrict_eq_zero, Measure.map_apply hmk_f hmt]
      simp [show (fun y : ℝ ↦ (y, false)) ⁻¹' {p : ℝ × Bool | p.2 = true} = ∅ by ext; simp]
    rw [h1, h2, smul_zero, add_zero]
  have hμi_false : ∀ i ∉ S,
      μi i = ENNReal.ofReal pB • (νB.map fun y ↦ (y, false)) := by
    intro i hi
    have hset : {p : ℝ × Bool | p.2 = decide (i ∈ S)} = {p : ℝ × Bool | p.2 = false} := by
      ext p; simp [hi]
    change (gaussianMixturePairLaw pS pB μS vS νB).restrict
      {p : ℝ × Bool | p.2 = decide (i ∈ S)} = _
    rw [hset, gaussianMixturePairLaw, Measure.restrict_add, Measure.restrict_smul,
      Measure.restrict_smul]
    have h1 : ((gaussianReal μS vS).map fun y ↦ (y, true)).restrict
        {p : ℝ × Bool | p.2 = false} = 0 := by
      rw [Measure.restrict_eq_zero, Measure.map_apply hmk_t hmf]
      simp [show (fun y : ℝ ↦ (y, true)) ⁻¹' {p : ℝ × Bool | p.2 = false} = ∅ by ext; simp]
    have h2 : (νB.map fun y ↦ (y, false)).restrict {p : ℝ × Bool | p.2 = false} =
        νB.map fun y ↦ (y, false) :=
      Measure.restrict_eq_self_of_ae_mem
        ((ae_map_iff hmk_f.aemeasurable hmf).mpr (ae_of_all _ fun _ ↦ rfl))
    rw [h1, h2, smul_zero, zero_add]
  have hμi_fin : ∀ i, IsFiniteMeasure (μi i) := fun i ↦ by dsimp only [μi]; infer_instance
  have hpi_eq : (Measure.pi fun _ : Fin n ↦ gaussianMixturePairLaw pS pB μS vS νB).restrict
      {z : Fin n → ℝ × Bool | ∀ i, (z i).2 = decide (i ∈ S)} = Measure.pi μi := by
    symm; refine Measure.pi_eq fun s hs ↦ ?_
    have hrect : Set.univ.pi s ∩ {z : Fin n → ℝ × Bool | ∀ i, (z i).2 = decide (i ∈ S)} =
        Set.univ.pi fun i ↦ s i ∩ {p : ℝ × Bool | p.2 = decide (i ∈ S)} := by
      ext z; simp [Set.mem_pi, forall_and]
    rw [Measure.restrict_apply (MeasurableSet.univ_pi hs), hrect, Measure.pi_pi]
    exact Finset.prod_congr rfl fun i _ ↦ (Measure.restrict_apply (hs i)).symm
  rw [hpi_eq]
  have hmap_sf : ∀ i, SigmaFinite ((μi i).map Prod.fst) := fun i ↦
    @IsFiniteMeasure.toSigmaFinite _ _ _
      (@Measure.isFiniteMeasure_map _ _ _ _ (μi i) (hμi_fin i) Prod.fst)
  have hmap_fst : (Measure.pi μi).map (fun z : Fin n → ℝ × Bool ↦ fun i ↦ (z i).1) =
      Measure.pi (fun i : Fin n ↦ (μi i).map Prod.fst) := by
    symm; refine @Measure.pi_eq _ _ _ _ _ hmap_sf _ fun s hs ↦ ?_
    rw [Measure.map_apply (by fun_prop) (MeasurableSet.univ_pi hs)]
    have hpre : (fun z : Fin n → ℝ × Bool ↦ fun i ↦ (z i).1) ⁻¹' Set.univ.pi s =
        Set.univ.pi fun i ↦ Prod.fst ⁻¹' s i := by ext z; simp [Set.mem_pi]
    rw [hpre, Measure.pi_pi]
    exact Finset.prod_congr rfl fun i _ ↦ (Measure.map_apply measurable_fst (hs i)).symm
  have hcomp : (Measure.pi μi).map (fun z : Fin n → ℝ × Bool ↦ ∑ i, (z i).1) =
      (Measure.pi (fun i : Fin n ↦ (μi i).map Prod.fst)).map
        (fun y : Fin n → ℝ ↦ ∑ i, y i) := by
    rw [← hmap_fst, Measure.map_map (by fun_prop) (by fun_prop)]; rfl
  rw [hcomp]
  let ρi : Fin n → Measure ℝ := fun i ↦ if i ∈ S then gaussianReal μS vS else νB
  have hρi_prob : ∀ i, IsProbabilityMeasure (ρi i) := fun i ↦ by
    dsimp only [ρi]; split_ifs <;> infer_instance
  have hci : ∀ i : Fin n, (μi i).map Prod.fst =
      (if i ∈ S then ENNReal.ofReal pS else ENNReal.ofReal pB) • ρi i := by
    intro i
    by_cases hi : i ∈ S
    · simp only [hi, ↓reduceIte, ρi, hμi_true i hi]
      rw [Measure.map_smul _ measurable_fst.aemeasurable, Measure.map_map measurable_fst hmk_t]
      have hf : Prod.fst ∘ (fun y : ℝ ↦ (y, true)) = id := rfl
      rw [hf, Measure.map_id]
    · simp only [hi, ↓reduceIte, ρi, hμi_false i hi]
      rw [Measure.map_smul _ measurable_fst.aemeasurable, Measure.map_map measurable_fst hmk_f]
      have hf : Prod.fst ∘ (fun y : ℝ ↦ (y, false)) = id := rfl
      rw [hf, Measure.map_id]
  have hpi_smul : Measure.pi (fun i : Fin n ↦ (μi i).map Prod.fst) =
      ENNReal.ofReal (pS ^ S.card * pB ^ (n - S.card)) • Measure.pi ρi := by
    have hprod_c : (∏ i : Fin n, if i ∈ S then ENNReal.ofReal pS else ENNReal.ofReal pB) =
        ENNReal.ofReal (pS ^ S.card * pB ^ (n - S.card)) := by
      rw [Finset.prod_ite, Finset.prod_const, Finset.prod_const]
      have h1 : (Finset.univ.filter (· ∈ S)).card = S.card := by congr 1; ext; simp
      have h2 : (Finset.univ.filter (· ∉ S)).card = n - S.card := by
        rw [show Finset.univ.filter (· ∉ S) = Sᶜ by ext; simp, Finset.card_compl, Fintype.card_fin]
      rw [h1, h2, ← ENNReal.ofReal_pow hpS, ← ENNReal.ofReal_pow hpB,
        ← ENNReal.ofReal_mul (pow_nonneg hpS _)]
    rw [← hprod_c]
    refine @Measure.pi_eq _ _ _ _ (fun i : Fin n ↦ (μi i).map Prod.fst) hmap_sf _ fun s hs ↦ ?_
    rw [smul_apply, smul_eq_mul, Measure.pi_pi, ← Finset.prod_mul_distrib]
    exact Finset.prod_congr rfl fun i _ ↦ by rw [hci i, smul_apply, smul_eq_mul]
  rw [hpi_smul, Measure.map_smul _
    (by fun_prop : Measurable fun y : Fin n → ℝ ↦ ∑ i, y i).aemeasurable]
  congr 1
  have hcard_compl : Fintype.card {i : Fin n // i ∉ S} = n - S.card := by
    rw [Fintype.card_subtype_compl, Fintype.card_fin, Fintype.card_coe]
  let eS : {i : Fin n // i ∈ S} ≃ Fin S.card := Fintype.equivFinOfCardEq (Fintype.card_coe S)
  let eSc : {i : Fin n // i ∉ S} ≃ Fin (n - S.card) := Fintype.equivFinOfCardEq hcard_compl
  have hsplit_pi : (Measure.pi ρi).map (fun y : Fin n → ℝ ↦ ∑ i, y i) =
      ((kmtSumLaw (gaussianReal μS vS) S.card).prod (kmtSumLaw νB (n - S.card))).map
        (fun p ↦ p.1 + p.2) := by
    have hmp1 := MeasureTheory.measurePreserving_piEquivPiSubtypeProd ρi (· ∈ S)
    have hpi_eq1 : (Measure.pi fun i : {i : Fin n // i ∈ S} ↦ ρi i.val) =
        Measure.pi fun _ : {i : Fin n // i ∈ S} ↦ gaussianReal μS vS := by
      congr 1; ext i; simp [ρi, i.property]
    have hpi_eq2 : (Measure.pi fun i : {i : Fin n // i ∉ S} ↦ ρi i.val) =
        Measure.pi fun _ : {i : Fin n // i ∉ S} ↦ νB := by
      congr 1; ext i; simp [ρi, i.property]
    have hsum_split : (fun y : Fin n → ℝ ↦ ∑ i, y i) =
        (fun p : ℝ × ℝ ↦ p.1 + p.2) ∘
        (Prod.map (fun y : {i : Fin n // i ∈ S} → ℝ ↦ ∑ i, y i)
          (fun y : {i : Fin n // i ∉ S} → ℝ ↦ ∑ i, y i)) ∘
        (MeasurableEquiv.piEquivPiSubtypeProd (fun _ : Fin n ↦ ℝ) (· ∈ S)) := by
      ext y
      simp only [Function.comp_apply, Prod.map_apply,
        MeasurableEquiv.piEquivPiSubtypeProd_apply]
      rw [← Finset.sum_filter_add_sum_filter_not Finset.univ (· ∈ S) y]
      congr 1
      · exact Finset.sum_subtype (Finset.univ.filter (· ∈ S))
          (fun x ↦ Finset.mem_filter.trans (and_iff_right (Finset.mem_univ x))) y
      · exact Finset.sum_subtype (Finset.univ.filter (· ∉ S))
          (fun x ↦ Finset.mem_filter.trans (and_iff_right (Finset.mem_univ x))) y
    rw [hsum_split, ← Measure.map_map (by fun_prop) (by fun_prop),
      ← Measure.map_map (by fun_prop) (MeasurableEquiv.measurable _)]
    have hmap_equiv : (Measure.pi ρi).map
        (MeasurableEquiv.piEquivPiSubtypeProd (fun _ : Fin n ↦ ℝ) (· ∈ S)) =
        (Measure.pi fun _ : {i : Fin n // i ∈ S} ↦ gaussianReal μS vS).prod
          (Measure.pi fun _ : {i : Fin n // i ∉ S} ↦ νB) := by
      rw [← hpi_eq1, ← hpi_eq2]; convert hmp1.map_eq
    rw [hmap_equiv, ← Measure.map_prod_map _ _ (by fun_prop) (by fun_prop),
      kmtSumLaw_pi_subtype eS, kmtSumLaw_pi_subtype eSc]
  rw [hsplit_pi, kmtSumLaw_gaussianReal]
  have hv_ne : (S.card : ℝ≥0) * vS ≠ 0 := by
    have hc : (S.card : ℝ≥0) ≠ 0 := Nat.cast_ne_zero.mpr (Finset.card_pos.mpr hS).ne'
    exact mul_ne_zero hc (NNReal.coe_ne_zero.mp hvS.ne')
  rw [gaussianReal_of_var_ne_zero _ hv_ne]
  have hconv := conv_withDensity_eq
    (gaussianPDFReal ((S.card : ℝ) * μS) ((S.card : ℝ≥0) * vS))
    (measurable_gaussianPDFReal _ _) (kmtSumLaw νB (n - S.card))
  rw [show gaussianPDF ((S.card : ℝ) * μS) ((S.card : ℝ≥0) * vS) =
      fun x ↦ ENNReal.ofReal (gaussianPDFReal ((S.card : ℝ) * μS)
        ((S.card : ℝ≥0) * vS) x) from rfl, hconv]
  refine withDensity_congr_ae (ae_of_all _ fun x ↦ ?_)
  have hj1 : (1 : ℝ) ≤ (S.card : ℝ) := by exact_mod_cast Finset.card_pos.mpr hS
  have hle : (vS : ℝ) ≤ ((S.card : ℝ≥0) * vS : ℝ≥0) := by
    simp only [NNReal.coe_mul, NNReal.coe_natCast]; nlinarith
  exact (ofReal_integral_eq_lintegral_ofReal
    (integrable_gaussianPDFReal_sub ((S.card : ℝ) * μS) hvS hle (kmtSumLaw νB (n - S.card)) x)
    (ae_of_all _ fun y ↦ gaussianPDFReal_nonneg _ _ _)).symm

/-- Exact Lebesgue density of `∑ i, (z i).1` restricted to `gaussianComponentEvent n`. -/
theorem smoothMixtureSumDensity_eq_density {pS pB : ℝ} (hpS : 0 ≤ pS) (hpB : 0 ≤ pB) (μS : ℝ)
    {vS : ℝ≥0} (hvS : 0 < (vS : ℝ)) (νB : Measure ℝ) [IsProbabilityMeasure νB] (n : ℕ) :
    ((Measure.pi fun _ : Fin n ↦ gaussianMixturePairLaw pS pB μS vS νB).restrict
        (gaussianComponentEvent n)).map (fun z ↦ ∑ i, (z i).1) =
      volume.withDensity
        (fun x ↦ ENNReal.ofReal (smoothMixtureSumDensity pS pB μS vS νB n x)) := by
  have : IsFiniteMeasure (gaussianMixturePairLaw pS pB μS vS νB) :=
    isFiniteMeasure_gaussianMixturePairLaw pS pB μS vS νB
  let A : Finset (Fin n) → Set (Fin n → ℝ × Bool) := fun S ↦
    {z | ∀ i, (z i).2 = decide (i ∈ S)}
  let F : Finset (Finset (Fin n)) := Finset.univ.filter Finset.Nonempty
  have hA_meas : ∀ S : Finset (Fin n), MeasurableSet (A S) := fun S ↦ by
    have heq : A S = ⋂ i : Fin n, {z : Fin n → ℝ × Bool | (z i).2 = decide (i ∈ S)} := by
      ext z; simp [A]
    rw [heq]
    exact MeasurableSet.iInter fun i ↦
      (measurable_snd.comp (measurable_pi_apply i)) (measurableSet_singleton _)
  have hA_disj : Set.PairwiseDisjoint (F : Set (Finset (Fin n))) A := by
    intro S _ T _ hST
    rw [Function.onFun, Set.disjoint_left]
    intro z hzS hzT
    apply hST
    ext i
    have h1 := hzS i
    have h2 := hzT i
    rw [h1] at h2
    simpa using h2
  have hunion : gaussianComponentEvent n = ⋃ S ∈ F, A S := by
    ext z
    simp only [mem_gaussianComponentEvent_iff, Set.mem_iUnion, F, Finset.mem_filter,
      Finset.mem_univ, true_and, exists_prop, A]
    constructor
    · rintro ⟨i, hi⟩
      refine ⟨Finset.univ.filter (fun j : Fin n ↦ (z j).2 = true), ⟨i, by simp [hi]⟩, ?_⟩
      intro j
      cases h : (z j).2 <;> simp [h]
    · rintro ⟨S, ⟨i, hi⟩, hz⟩
      exact ⟨i, by simpa [hi] using hz i⟩
  rw [hunion, Measure.restrict_biUnion_finset hA_disj hA_meas, Measure.sum_fintype,
    Finset.sum_coe_sort F (fun S ↦
      (Measure.pi fun _ : Fin n ↦ gaussianMixturePairLaw pS pB μS vS νB).restrict (A S)),
    Measure.map_finset_sum
      (by fun_prop : Measurable fun z : Fin n → ℝ × Bool ↦ ∑ i, (z i).1).aemeasurable]
  ext s hs
  have hsum_eval : ∀ (T : Finset (Finset (Fin n))) (μ : Finset (Fin n) → Measure ℝ),
      (∑ i ∈ T, μ i) s = ∑ i ∈ T, μ i s := by
    intro T μ
    induction T using Finset.cons_induction with
    | empty => simp
    | cons a T ha ih =>
      rw [Finset.sum_cons, Finset.sum_cons, FunLike.coe_add, Pi.add_apply, ih]
  rw [hsum_eval, withDensity_apply _ hs]
  have hmeas_conv : ∀ S ∈ F, Measurable (fun x : ℝ ↦
      ∫ y, gaussianPDFReal ((S.card : ℝ) * μS) ((S.card : ℝ≥0) * vS) (x - y)
        ∂(kmtSumLaw νB (n - S.card))) := by
    intro S hS
    have hSn : S.Nonempty := (Finset.mem_filter.mp hS).2
    have hj1 : (1 : ℝ) ≤ (S.card : ℝ) := by exact_mod_cast Finset.card_pos.mpr hSn
    have hle : (vS : ℝ) ≤ ((S.card : ℝ≥0) * vS : ℝ≥0) := by
      simp only [NNReal.coe_mul, NNReal.coe_natCast]
      nlinarith
    exact (continuous_integral_gaussianPDFReal_sub ((S.card : ℝ) * μS) hvS hle
      (kmtSumLaw νB (n - S.card))).measurable
  have hterm : ∀ S ∈ F,
      ((Measure.pi fun _ : Fin n ↦ gaussianMixturePairLaw pS pB μS vS νB).restrict (A S)).map
        (fun z ↦ ∑ i, (z i).1) s =
      ∫⁻ x in s, ENNReal.ofReal (pS ^ S.card * pB ^ (n - S.card) *
        ∫ y, gaussianPDFReal ((S.card : ℝ) * μS) ((S.card : ℝ≥0) * vS) (x - y)
          ∂(kmtSumLaw νB (n - S.card))) ∂volume := by
    intro S hS
    have hSn : S.Nonempty := (Finset.mem_filter.mp hS).2
    rw [map_sum_pi_restrict_subset hpS hpB μS hvS νB S hSn, smul_apply, smul_eq_mul,
      withDensity_apply _ hs, ← lintegral_const_mul _ (hmeas_conv S hS).ennreal_ofReal]
    refine lintegral_congr fun x ↦ ?_
    rw [← ENNReal.ofReal_mul (mul_nonneg (pow_nonneg hpS _) (pow_nonneg hpB _))]
  have hsum_lint : ∀ (T : Finset (Finset (Fin n))) (g : Finset (Fin n) → ℝ → ℝ≥0∞),
      (∀ i ∈ T, Measurable (g i)) →
      ∑ i ∈ T, ∫⁻ x in s, g i x ∂volume = ∫⁻ x in s, ∑ i ∈ T, g i x ∂volume := by
    intro T g hg
    induction T using Finset.cons_induction with
    | empty => simp
    | cons a T ha ih =>
      rw [Finset.sum_cons, ih (fun i hi ↦ hg i (Finset.mem_cons_of_mem hi)),
        ← lintegral_add_left (hg a (Finset.mem_cons_self a T))]
      refine lintegral_congr fun x ↦ ?_
      rw [Finset.sum_cons]
  rw [Finset.sum_congr rfl hterm, hsum_lint F _ fun S hS ↦
    ((hmeas_conv S hS).const_mul (pS ^ S.card * pB ^ (n - S.card))).ennreal_ofReal]
  refine setLIntegral_congr_fun hs fun x _ ↦ ?_
  unfold smoothMixtureSumDensity
  rw [ENNReal.ofReal_sum_of_nonneg fun j _ ↦ mul_nonneg
    (mul_nonneg (mul_nonneg (Nat.cast_nonneg _) (pow_nonneg hpS _)) (pow_nonneg hpB _))
    (integral_nonneg fun y ↦ gaussianPDFReal_nonneg _ _ _)]
  have hfiber := Finset.sum_fiberwise_of_maps_to (s := F)
    (t := Finset.Icc 1 n) (g := fun S : Finset (Fin n) ↦ S.card)
    (fun S hS ↦ Finset.mem_Icc.mpr ⟨Finset.card_pos.mpr (Finset.mem_filter.mp hS).2,
      (Finset.card_le_univ S).trans_eq (Fintype.card_fin n)⟩)
    (fun S ↦ ENNReal.ofReal (pS ^ S.card * pB ^ (n - S.card) *
      ∫ y, gaussianPDFReal ((S.card : ℝ) * μS) ((S.card : ℝ≥0) * vS) (x - y)
        ∂(kmtSumLaw νB (n - S.card))))
  rw [← hfiber]
  refine Finset.sum_congr rfl fun j hj ↦ ?_
  have hconst : ∀ S ∈ F.filter (fun S ↦ S.card = j),
      ENNReal.ofReal (pS ^ S.card * pB ^ (n - S.card) *
        ∫ y, gaussianPDFReal ((S.card : ℝ) * μS) ((S.card : ℝ≥0) * vS) (x - y)
          ∂(kmtSumLaw νB (n - S.card))) =
      ENNReal.ofReal (pS ^ j * pB ^ (n - j) *
        ∫ y, gaussianPDFReal ((j : ℝ) * μS) ((j : ℝ≥0) * vS) (x - y)
          ∂(kmtSumLaw νB (n - j))) := by
    intro S hS; rw [(Finset.mem_filter.mp hS).2]
  rw [Finset.sum_congr rfl hconst, Finset.sum_const, nsmul_eq_mul]
  have hcard : (F.filter (fun S ↦ S.card = j)).card = n.choose j := by
    have hj1 : 1 ≤ j := (Finset.mem_Icc.mp hj).1
    have hfilt : F.filter (fun S ↦ S.card = j) =
        Finset.powersetCard j (Finset.univ : Finset (Fin n)) := by
      ext S
      simp only [F, Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_powersetCard,
        Finset.subset_univ]
      exact ⟨fun h ↦ h.2, fun h ↦ ⟨Finset.card_pos.mp (by omega), h⟩⟩
    rw [hfilt, Finset.card_powersetCard, Finset.card_univ, Fintype.card_fin]
  rw [hcard, ← ENNReal.ofReal_natCast, ← ENNReal.ofReal_mul (Nat.cast_nonneg _)]
  congr 1; ring

/-- Lebesgue integrability of `smoothMixtureSumDensity`. -/
lemma integrable_smoothMixtureSumDensity {pS pB : ℝ} (hpS : 0 ≤ pS) (hpB : 0 ≤ pB) (μS : ℝ)
    {vS : ℝ≥0} (hvS : 0 < (vS : ℝ)) (νB : Measure ℝ) [IsProbabilityMeasure νB] (n : ℕ) :
    Integrable (smoothMixtureSumDensity pS pB μS vS νB n) volume := by
  have : IsFiniteMeasure (gaussianMixturePairLaw pS pB μS vS νB) :=
    isFiniteMeasure_gaussianMixturePairLaw pS pB μS vS νB
  refine ⟨(measurable_smoothMixtureSumDensity pS pB μS hvS νB n).aestronglyMeasurable, ?_⟩
  rw [hasFiniteIntegral_iff_ofReal
    (ae_of_all _ (smoothMixtureSumDensity_nonneg hpS hpB μS vS νB n))]
  have h := congrArg (fun μ : Measure ℝ ↦ μ Set.univ)
    (smoothMixtureSumDensity_eq_density hpS hpB μS hvS νB n)
  rw [Measure.map_apply (by fun_prop) MeasurableSet.univ, preimage_univ,
    Measure.restrict_apply_univ, withDensity_apply _ MeasurableSet.univ,
    Measure.restrict_univ] at h
  rw [← h]
  exact measure_lt_top _ _

end SmoothDensityDefs

/-! ### Exponential Tilting Weights and Tilted Fourier Inversion -/

section TiltedFourier

/-- Continuity of the characteristic function `t ↦ ∫ exp (I * t * u) ∂μ` of a finite measure. -/
lemma continuous_integral_cexp_I_mul (μ : Measure ℝ) [IsFiniteMeasure μ] :
    Continuous (fun t : ℝ ↦ ∫ u, Complex.exp (Complex.I * (t : ℂ) * (u : ℂ)) ∂μ) := by
  refine continuous_of_dominated (bound := fun _ ↦ (1 : ℝ)) ?_ ?_ (integrable_const 1) ?_
  · intro t; fun_prop
  · intro t
    exact ae_of_all _ fun u ↦ by
      rw [Complex.norm_exp]; simp [Complex.mul_re]
  · exact ae_of_all _ fun u ↦ by fun_prop

private lemma gaussianPDFReal_fourier_inversion {μ : ℝ} {v : ℝ≥0} (hv : 0 < (v : ℝ)) (x : ℝ) :
    ∫ t : ℝ, Complex.exp (-Complex.I * (t : ℂ) * ((x - μ : ℝ) : ℂ) -
        ((v : ℝ) / 2 : ℂ) * (t : ℂ) ^ 2) =
      (2 * Real.pi : ℂ) * (gaussianPDFReal μ v x : ℂ) := by
  let b : ℂ := ((v : ℝ) / 2 : ℂ)
  let c : ℝ := (x - μ) / (v : ℝ)
  have hb : 0 < b.re := by
    simp only [b, Complex.div_ofNat_re, Complex.ofReal_re]
    linarith
  have hfun : (fun t : ℝ ↦ Complex.exp (-Complex.I * (t : ℂ) * ((x - μ : ℝ) : ℂ) -
      ((v : ℝ) / 2 : ℂ) * (t : ℂ) ^ 2)) =
      fun t : ℝ ↦ Complex.exp (-(((x - μ) ^ 2 / (2 * (v : ℝ)) : ℝ) : ℂ)) *
        Complex.exp (-b * ((t : ℂ) + (c : ℂ) * Complex.I) ^ 2) := by
    ext t
    rw [← Complex.exp_add]
    congr 1
    have hvne : ((v : ℝ) : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hv.ne'
    simp only [b, c, Complex.ofReal_div, Complex.ofReal_pow, Complex.ofReal_mul,
      Complex.ofReal_ofNat]
    field_simp [hvne]
    ring_nf
    rw [Complex.I_sq]
    ring
  rw [hfun, integral_const_mul, GaussianFourier.integral_cexp_neg_mul_sq_add_real_mul_I hb c]
  have hsqrt : ((Real.pi : ℂ) / b) ^ (1 / 2 : ℂ) =
      ((Real.sqrt (2 * Real.pi / (v : ℝ)) : ℝ) : ℂ) := by
    have hdiv : (Real.pi : ℂ) / b = ((2 * Real.pi / (v : ℝ) : ℝ) : ℂ) := by
      simp only [b, Complex.ofReal_div, Complex.ofReal_mul, Complex.ofReal_ofNat]
      field_simp [Complex.ofReal_ne_zero.mpr hv.ne']
    rw [hdiv, Real.sqrt_eq_rpow, Complex.ofReal_cpow (by positivity)]
    norm_num
  rw [hsqrt, ← Complex.ofReal_neg, ← Complex.ofReal_exp, ← Complex.ofReal_mul, gaussianPDFReal_def]
  dsimp only
  rw [← Complex.ofReal_ofNat, ← Complex.ofReal_mul, ← Complex.ofReal_mul]
  congr 1
  have hpi : 0 < Real.pi := Real.pi_pos
  have h1 : Real.exp (-((x - μ) ^ 2 / (2 * (v : ℝ)))) =
      Real.exp (-(x - μ) ^ 2 / (2 * (v : ℝ))) := by
    congr 1; ring
  rw [h1]
  have h2 : Real.sqrt (2 * Real.pi / (v : ℝ)) =
      2 * Real.pi * (Real.sqrt (2 * Real.pi * (v : ℝ)))⁻¹ := by
    rw [Real.sqrt_div (by positivity),
      Real.sqrt_mul (by positivity : (0 : ℝ) ≤ 2 * Real.pi) (v : ℝ), mul_inv]
    have hsq : Real.sqrt (2 * Real.pi) * Real.sqrt (2 * Real.pi) = 2 * Real.pi :=
      Real.mul_self_sqrt (by positivity)
    have hpos : Real.sqrt (2 * Real.pi) ≠ 0 := (Real.sqrt_pos.mpr (by positivity)).ne'
    field_simp [hpos]
    linarith
  rw [h2]; ring

private lemma integral_cexp_gaussianReal (μ : ℝ) {v : ℝ≥0} (hv : 0 < (v : ℝ)) (t : ℝ) :
    ∫ y, Complex.exp (Complex.I * (t : ℂ) * (y : ℂ)) ∂(gaussianReal μ v) =
      Complex.exp (Complex.I * (t : ℂ) * (μ : ℂ) - ((v : ℝ) / 2 : ℂ) * (t : ℂ) ^ 2) := by
  have hvne : v ≠ 0 := NNReal.coe_ne_zero.mp hv.ne'
  rw [gaussianReal_of_var_ne_zero μ hvne, integral_withDensity_eq_integral_toReal_smul
    (measurable_gaussianPDF μ v) (ae_of_all _ fun _ ↦ gaussianPDF_lt_top)]
  simp_rw [toReal_gaussianPDF, Complex.real_smul]
  have hshift := integral_add_right_eq_self (μ := volume)
    (fun y : ℝ ↦ (gaussianPDFReal μ v y : ℂ) *
      Complex.exp (Complex.I * (t : ℂ) * (y : ℂ))) μ
  rw [← hshift]
  have hsimpl : (fun y : ℝ ↦ (gaussianPDFReal μ v (y + μ) : ℂ) *
      Complex.exp (Complex.I * (t : ℂ) * ((y + μ : ℝ) : ℂ))) =
      fun y : ℝ ↦ ((Real.sqrt (2 * Real.pi * (v : ℝ)))⁻¹ : ℂ) *
        Complex.exp (Complex.I * (t : ℂ) * (μ : ℂ) - ((v : ℝ) / 2 : ℂ) * (t : ℂ) ^ 2) *
        Complex.exp (-((1 / (2 * (v : ℝ)) : ℝ) : ℂ) *
          ((y : ℂ) + ((-(v : ℝ) * t : ℝ) : ℂ) * Complex.I) ^ 2) := by
    ext y
    rw [gaussianPDFReal_def]
    dsimp only
    rw [add_sub_cancel_right, Complex.ofReal_mul, Complex.ofReal_inv, Complex.ofReal_exp,
      mul_assoc ((Real.sqrt (2 * Real.pi * (v : ℝ)) : ℂ)⁻¹),
      mul_assoc ((Real.sqrt (2 * Real.pi * (v : ℝ)) : ℂ)⁻¹)]
    congr 1
    rw [← Complex.exp_add, ← Complex.exp_add]
    congr 1
    have hvneC : ((v : ℝ) : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hv.ne'
    simp only [Complex.ofReal_add, Complex.ofReal_div, Complex.ofReal_neg, Complex.ofReal_pow,
      Complex.ofReal_mul, Complex.ofReal_ofNat, Complex.ofReal_one]
    field_simp [hvneC]
    ring_nf
    rw [Complex.I_sq]
    ring
  rw [hsimpl, integral_const_mul]
  have hb : 0 < (((1 / (2 * (v : ℝ)) : ℝ) : ℂ)).re := by
    simp only [Complex.ofReal_re]; positivity
  rw [GaussianFourier.integral_cexp_neg_mul_sq_add_real_mul_I hb (-(v : ℝ) * t)]
  have hsqrt : ((Real.pi : ℂ) / ((1 / (2 * (v : ℝ)) : ℝ) : ℂ)) ^ (1 / 2 : ℂ) =
      ((Real.sqrt (2 * Real.pi * (v : ℝ)) : ℝ) : ℂ) := by
    have hdiv : (Real.pi : ℂ) / ((1 / (2 * (v : ℝ)) : ℝ) : ℂ) =
        ((2 * Real.pi * (v : ℝ) : ℝ) : ℂ) := by
      simp only [Complex.ofReal_div, Complex.ofReal_mul, Complex.ofReal_ofNat, Complex.ofReal_one]
      field_simp [Complex.ofReal_ne_zero.mpr hv.ne']
    rw [hdiv, Real.sqrt_eq_rpow, Complex.ofReal_cpow (by positivity)]
    norm_num
  rw [hsqrt]
  have hne : ((Real.sqrt (2 * Real.pi * (v : ℝ)) : ℝ) : ℂ) ≠ 0 :=
    Complex.ofReal_ne_zero.mpr (Real.sqrt_pos.mpr (by positivity)).ne'
  rw [mul_assoc, mul_comm (Complex.exp _), ← mul_assoc, inv_mul_cancel₀ hne, one_mul]

private lemma integral_cexp_kmtSumLaw (μ : Measure ℝ) [IsProbabilityMeasure μ] (m : ℕ) (t : ℝ) :
    ∫ y, Complex.exp (Complex.I * (t : ℂ) * (y : ℂ)) ∂(kmtSumLaw μ m) =
      (∫ y, Complex.exp (Complex.I * (t : ℂ) * (y : ℂ)) ∂μ) ^ m := by
  rw [kmtSumLaw_def, integral_map (by fun_prop) (by fun_prop)]
  have hprod :
      (fun z : Fin m → ℝ ↦ Complex.exp (Complex.I * (t : ℂ) * ((∑ i, z i : ℝ) : ℂ))) =
      fun z : Fin m → ℝ ↦
        ∏ i : Fin m, Complex.exp (Complex.I * (t : ℂ) * (z i : ℂ)) := by
    ext z
    rw [Complex.ofReal_sum, Finset.mul_sum, Complex.exp_sum]
  rw [hprod]
  have hpi := integral_fintype_prod_eq_prod (μ := fun _ : Fin m ↦ μ)
    (f := fun (_ : Fin m) (x : ℝ) ↦ Complex.exp (Complex.I * (t : ℂ) * (x : ℂ)))
  rw [hpi]
  simp

private lemma exp_mul_gaussianPDFReal (μ : ℝ) {v : ℝ≥0} (hv : 0 < (v : ℝ)) (h u : ℝ) :
    Real.exp (h * u) * gaussianPDFReal μ v u =
      Real.exp (h * μ + h ^ 2 * (v : ℝ) / 2) * gaussianPDFReal (μ + h * (v : ℝ)) v u := by
  rw [gaussianPDFReal_def, gaussianPDFReal_def]
  have h1 : Real.exp (h * u) * ((Real.sqrt (2 * Real.pi * (v : ℝ)))⁻¹ *
      Real.exp (-(u - μ) ^ 2 / (2 * (v : ℝ)))) =
      (Real.sqrt (2 * Real.pi * (v : ℝ)))⁻¹ *
        Real.exp (h * u + -(u - μ) ^ 2 / (2 * (v : ℝ))) := by
    rw [← mul_assoc, mul_comm (Real.exp (h * u)), mul_assoc, ← Real.exp_add]
  have h2 : Real.exp (h * μ + h ^ 2 * (v : ℝ) / 2) *
      ((Real.sqrt (2 * Real.pi * (v : ℝ)))⁻¹ *
        Real.exp (-(u - (μ + h * (v : ℝ))) ^ 2 / (2 * (v : ℝ)))) =
      (Real.sqrt (2 * Real.pi * (v : ℝ)))⁻¹ *
        Real.exp ((h * μ + h ^ 2 * (v : ℝ) / 2) +
          -(u - (μ + h * (v : ℝ))) ^ 2 / (2 * (v : ℝ))) := by
    rw [← mul_assoc, mul_comm (Real.exp _), mul_assoc, ← Real.exp_add]
  rw [h1, h2]
  congr 2
  field_simp [hv.ne']
  ring

/-- Normalized Gaussian component weight under exponential tilting at parameter `h`. -/
@[expose] noncomputable def tiltedMixtureGaussianWeight (pS pB μS : ℝ) (vS : ℝ≥0)
    (νB : Measure ℝ) (h : ℝ) : ℝ :=
  pS * Real.exp (h * μS + h ^ 2 * (vS : ℝ) / 2) / mgf id (gaussianMixtureLaw pS pB μS vS νB) h

/-- Normalized residual component weight under exponential tilting at parameter `h`. -/
@[expose] noncomputable def tiltedMixtureTailWeight (pS pB μS : ℝ) (vS : ℝ≥0)
    (νB : Measure ℝ) (h : ℝ) : ℝ :=
  pB * mgf id νB h / mgf id (gaussianMixtureLaw pS pB μS vS νB) h

/-- Definitional unfolding of `tiltedMixtureGaussianWeight`. -/
lemma tiltedMixtureGaussianWeight_def (pS pB μS : ℝ) (vS : ℝ≥0) (νB : Measure ℝ) (h : ℝ) :
    tiltedMixtureGaussianWeight pS pB μS vS νB h =
      pS * Real.exp (h * μS + h ^ 2 * (vS : ℝ) / 2) /
        mgf id (gaussianMixtureLaw pS pB μS vS νB) h := rfl

/-- Definitional unfolding of `tiltedMixtureTailWeight`. -/
lemma tiltedMixtureTailWeight_def (pS pB μS : ℝ) (vS : ℝ≥0) (νB : Measure ℝ) (h : ℝ) :
    tiltedMixtureTailWeight pS pB μS vS νB h =
      pB * mgf id νB h / mgf id (gaussianMixtureLaw pS pB μS vS νB) h := rfl

/-- At `h = 0`, `tiltedMixtureGaussianWeight` reduces to `pS`. -/
lemma tiltedMixtureGaussianWeight_zero {pS pB : ℝ} (hpS : 0 ≤ pS) (hpB : 0 ≤ pB)
    (hsum : pS + pB = 1) (μS : ℝ) (vS : ℝ≥0) (νB : Measure ℝ) [IsProbabilityMeasure νB] :
    tiltedMixtureGaussianWeight pS pB μS vS νB 0 = pS := by
  have : IsProbabilityMeasure (gaussianMixtureLaw pS pB μS vS νB) :=
    isProbabilityMeasure_gaussianMixtureLaw hpS hpB hsum μS vS νB
  simp [tiltedMixtureGaussianWeight]

/-- At `h = 0`, `tiltedMixtureTailWeight` reduces to `pB`. -/
lemma tiltedMixtureTailWeight_zero {pS pB : ℝ} (hpS : 0 ≤ pS) (hpB : 0 ≤ pB)
    (hsum : pS + pB = 1) (μS : ℝ) (vS : ℝ≥0) (νB : Measure ℝ) [IsProbabilityMeasure νB] :
    tiltedMixtureTailWeight pS pB μS vS νB 0 = pB := by
  have : IsProbabilityMeasure (gaussianMixtureLaw pS pB μS vS νB) :=
    isProbabilityMeasure_gaussianMixtureLaw hpS hpB hsum μS vS νB
  simp [tiltedMixtureTailWeight]

/-- Integrability of `x ↦ exp (h * x)` under `gaussianMixtureLaw` given `νB`-integrability. -/
lemma integrable_exp_mul_gaussianMixtureLaw (pS pB μS : ℝ) (vS : ℝ≥0) {νB : Measure ℝ} {h : ℝ}
    (hhB : Integrable (fun x : ℝ ↦ Real.exp (h * x)) νB) :
    Integrable (fun x : ℝ ↦ Real.exp (h * x)) (gaussianMixtureLaw pS pB μS vS νB) :=
  ((integrable_exp_mul_gaussianReal h).smul_measure ENNReal.ofReal_ne_top).add_measure
    (hhB.smul_measure ENNReal.ofReal_ne_top)

/-- Moment generating function formula for `gaussianMixtureLaw`. -/
lemma mgf_id_gaussianMixtureLaw_eq {pS pB : ℝ} (hpS : 0 ≤ pS) (hpB : 0 ≤ pB) (μS : ℝ)
    (vS : ℝ≥0) {νB : Measure ℝ} {h : ℝ}
    (hhB : Integrable (fun x : ℝ ↦ Real.exp (h * x)) νB) :
    mgf id (gaussianMixtureLaw pS pB μS vS νB) h =
      pS * Real.exp (h * μS + h ^ 2 * (vS : ℝ) / 2) + pB * mgf id νB h := by
  have hg : Integrable (fun x : ℝ ↦ Real.exp (h * x)) (gaussianReal μS vS) :=
    integrable_exp_mul_gaussianReal h
  change ∫ x, Real.exp (h * x) ∂(gaussianMixtureLaw pS pB μS vS νB) = _
  rw [gaussianMixtureLaw, integral_add_measure (hg.smul_measure ENNReal.ofReal_ne_top)
      (hhB.smul_measure ENNReal.ofReal_ne_top),
    integral_smul_measure, integral_smul_measure,
    ENNReal.toReal_ofReal hpS, ENNReal.toReal_ofReal hpB, smul_eq_mul, smul_eq_mul]
  have hmgf_g : ∫ x, Real.exp (h * x) ∂(gaussianReal μS vS) =
      Real.exp (h * μS + h ^ 2 * (vS : ℝ) / 2) := by
    change mgf id (gaussianReal μS vS) h = _
    rw [mgf_id_gaussianReal]
    dsimp only
    congr 1; ring
  rw [hmgf_g]
  rfl

/-- Strict positivity of the moment generating function of `gaussianMixtureLaw`. -/
lemma mgf_id_gaussianMixtureLaw_pos {pS pB : ℝ} (hpS : 0 < pS) (hpB : 0 ≤ pB) (μS : ℝ)
    (vS : ℝ≥0) {νB : Measure ℝ} {h : ℝ}
    (hhB : Integrable (fun x : ℝ ↦ Real.exp (h * x)) νB) :
    0 < mgf id (gaussianMixtureLaw pS pB μS vS νB) h := by
  rw [mgf_id_gaussianMixtureLaw_eq hpS.le hpB μS vS hhB]
  have hb : 0 ≤ mgf id νB h := mgf_nonneg
  have h1 : 0 < pS * Real.exp (h * μS + h ^ 2 * (vS : ℝ) / 2) := mul_pos hpS (Real.exp_pos _)
  have h2 : 0 ≤ pB * mgf id νB h := mul_nonneg hpB hb
  linarith

private lemma mgf_id_tail_pos {νB : Measure ℝ} [IsProbabilityMeasure νB] {h : ℝ}
    (hhB : Integrable (fun x : ℝ ↦ Real.exp (h * x)) νB) :
    0 < mgf id νB h :=
  mgf_pos_iff.mpr hhB

/-- Strict positivity of `tiltedMixtureGaussianWeight` when `pS > 0`. -/
lemma tiltedMixtureGaussianWeight_pos {pS pB : ℝ} (hpS : 0 < pS) (hpB : 0 ≤ pB) (μS : ℝ)
    (vS : ℝ≥0) {νB : Measure ℝ} {h : ℝ}
    (hhB : Integrable (fun x : ℝ ↦ Real.exp (h * x)) νB) :
    0 < tiltedMixtureGaussianWeight pS pB μS vS νB h :=
  div_pos (mul_pos hpS (Real.exp_pos _)) (mgf_id_gaussianMixtureLaw_pos hpS hpB μS vS hhB)

/-- Strict positivity of `tiltedMixtureTailWeight` when `pS > 0` and `pB > 0`. -/
lemma tiltedMixtureTailWeight_pos {pS pB : ℝ} (hpS : 0 < pS) (hpB : 0 < pB) (μS : ℝ)
    (vS : ℝ≥0) {νB : Measure ℝ} [IsProbabilityMeasure νB] {h : ℝ}
    (hhB : Integrable (fun x : ℝ ↦ Real.exp (h * x)) νB) :
    0 < tiltedMixtureTailWeight pS pB μS vS νB h :=
  div_pos (mul_pos hpB (mgf_id_tail_pos hhB))
    (mgf_id_gaussianMixtureLaw_pos hpS hpB.le μS vS hhB)

/-- The tilted mixture weights sum to `1`. -/
lemma tiltedMixtureGaussianWeight_add_tailWeight {pS pB : ℝ} (hpS : 0 < pS) (hpB : 0 ≤ pB)
    (μS : ℝ) (vS : ℝ≥0) {νB : Measure ℝ} {h : ℝ}
    (hhB : Integrable (fun x : ℝ ↦ Real.exp (h * x)) νB) :
    tiltedMixtureGaussianWeight pS pB μS vS νB h +
        tiltedMixtureTailWeight pS pB μS vS νB h = 1 := by
  unfold tiltedMixtureGaussianWeight tiltedMixtureTailWeight
  rw [← add_div, ← mgf_id_gaussianMixtureLaw_eq hpS.le hpB μS vS hhB,
    div_self (mgf_id_gaussianMixtureLaw_pos hpS hpB μS vS hhB).ne']

/-- Characteristic function decomposition of the exponentially tilted mixture law. -/
lemma integral_cexp_tilted_gaussianMixtureLaw {pS pB : ℝ} (hpS : 0 < pS) (hpB : 0 ≤ pB)
    (μS : ℝ) {vS : ℝ≥0} (hvS : 0 < (vS : ℝ)) {νB : Measure ℝ} [IsProbabilityMeasure νB]
    {h : ℝ} (hhB : Integrable (fun x : ℝ ↦ Real.exp (h * x)) νB) (t : ℝ) :
    ∫ u, Complex.exp (Complex.I * (t : ℂ) * (u : ℂ))
        ∂((gaussianMixtureLaw pS pB μS vS νB).tilted (h * ·)) =
      (tiltedMixtureGaussianWeight pS pB μS vS νB h : ℂ) *
        Complex.exp (Complex.I * (t : ℂ) * ((μS + h * (vS : ℝ) : ℝ) : ℂ) -
          (((vS : ℝ) : ℂ) / 2) * (t : ℂ) ^ 2) +
      (tiltedMixtureTailWeight pS pB μS vS νB h : ℂ) *
        ∫ u, Complex.exp (Complex.I * (t : ℂ) * (u : ℂ)) ∂(νB.tilted (h * ·)) := by
  set νMix := gaussianMixtureLaw pS pB μS vS νB
  have hZpos : 0 < mgf id νMix h := mgf_id_gaussianMixtureLaw_pos hpS hpB μS vS hhB
  have hZbpos : 0 < mgf id νB h := mgf_id_tail_pos hhB
  have hint_g : Integrable (fun u : ℝ ↦ (Real.exp (h * u) / mgf id νMix h) •
      Complex.exp (Complex.I * (t : ℂ) * (u : ℂ))) (gaussianReal μS vS) := by
    have hg : Integrable (fun u : ℝ ↦ Real.exp (h * u)) (gaussianReal μS vS) :=
      integrable_exp_mul_gaussianReal h
    refine (hg.div_const (mgf id νMix h)).mono' (by fun_prop) (ae_of_all _ fun u ↦ ?_)
    rw [norm_smul, Real.norm_eq_abs, abs_of_nonneg (div_nonneg (Real.exp_pos _).le hZpos.le),
      Complex.norm_exp]
    simp only [Complex.mul_re, Complex.I_re, Complex.ofReal_re, zero_mul, Complex.I_im,
      Complex.ofReal_im, mul_zero, sub_zero, Complex.mul_im, one_mul, Real.exp_zero, mul_one,
      le_rfl]
  have hint_b : Integrable (fun u : ℝ ↦ (Real.exp (h * u) / mgf id νMix h) •
      Complex.exp (Complex.I * (t : ℂ) * (u : ℂ))) νB := by
    refine (hhB.div_const (mgf id νMix h)).mono' (by fun_prop) (ae_of_all _ fun u ↦ ?_)
    rw [norm_smul, Real.norm_eq_abs, abs_of_nonneg (div_nonneg (Real.exp_pos _).le hZpos.le),
      Complex.norm_exp]
    simp only [Complex.mul_re, Complex.I_re, Complex.ofReal_re, zero_mul, Complex.I_im,
      Complex.ofReal_im, mul_zero, sub_zero, Complex.mul_im, one_mul, Real.exp_zero, mul_one,
      le_rfl]
  have htil_eq : ∫ u, Complex.exp (Complex.I * (t : ℂ) * (u : ℂ)) ∂(νMix.tilted (h * ·)) =
      ∫ u, (Real.exp (h * u) / mgf id νMix h) •
        Complex.exp (Complex.I * (t : ℂ) * (u : ℂ)) ∂νMix := by
    rw [integral_tilted]; rfl
  rw [htil_eq]
  change ∫ u, (Real.exp (h * u) / mgf id νMix h) •
      Complex.exp (Complex.I * (t : ℂ) * (u : ℂ))
      ∂(ENNReal.ofReal pS • gaussianReal μS vS + ENNReal.ofReal pB • νB) = _
  rw [integral_add_measure (hint_g.smul_measure ENNReal.ofReal_ne_top)
      (hint_b.smul_measure ENNReal.ofReal_ne_top),
    integral_smul_measure, integral_smul_measure,
    ENNReal.toReal_ofReal hpS.le, ENNReal.toReal_ofReal hpB]
  congr 1
  · have hvne : vS ≠ 0 := NNReal.coe_ne_zero.mp hvS.ne'
    rw [gaussianReal_of_var_ne_zero μS hvne,
      integral_withDensity_eq_integral_toReal_smul (measurable_gaussianPDF _ _)
        (ae_of_all _ fun _ ↦ gaussianPDF_lt_top)]
    simp_rw [toReal_gaussianPDF, Complex.real_smul]
    have hrew : (fun u : ℝ ↦ (gaussianPDFReal μS vS u : ℂ) *
        ((Real.exp (h * u) / mgf id νMix h : ℝ) *
          Complex.exp (Complex.I * (t : ℂ) * (u : ℂ)))) =
        fun u : ℝ ↦ ((Real.exp (h * μS + h ^ 2 * (vS : ℝ) / 2) / mgf id νMix h : ℝ) : ℂ) *
          ((gaussianPDFReal (μS + h * (vS : ℝ)) vS u : ℂ) *
            Complex.exp (Complex.I * (t : ℂ) * (u : ℂ))) := by
      ext u
      have htil := exp_mul_gaussianPDFReal μS hvS h u
      simp only [Complex.ofReal_div]
      have htilC : (Real.exp (h * u) : ℂ) * (gaussianPDFReal μS vS u : ℂ) =
          (Real.exp (h * μS + h ^ 2 * (vS : ℝ) / 2) : ℂ) *
            (gaussianPDFReal (μS + h * (vS : ℝ)) vS u : ℂ) := by
        exact_mod_cast htil
      calc (gaussianPDFReal μS vS u : ℂ) *
            ((Real.exp (h * u) : ℂ) / (mgf id νMix h : ℂ) *
              Complex.exp (Complex.I * (t : ℂ) * (u : ℂ)))
          = ((Real.exp (h * u) : ℂ) * (gaussianPDFReal μS vS u : ℂ)) /
              (mgf id νMix h : ℂ) * Complex.exp (Complex.I * (t : ℂ) * (u : ℂ)) := by ring
        _ = ((Real.exp (h * μS + h ^ 2 * (vS : ℝ) / 2) : ℂ) *
              (gaussianPDFReal (μS + h * (vS : ℝ)) vS u : ℂ)) /
              (mgf id νMix h : ℂ) *
              Complex.exp (Complex.I * (t : ℂ) * (u : ℂ)) := by rw [htilC]
        _ = (Real.exp (h * μS + h ^ 2 * (vS : ℝ) / 2) : ℂ) / (mgf id νMix h : ℂ) *
              ((gaussianPDFReal (μS + h * (vS : ℝ)) vS u : ℂ) *
                Complex.exp (Complex.I * (t : ℂ) * (u : ℂ))) := by ring
    rw [hrew, integral_const_mul]
    have hg_char := integral_cexp_gaussianReal (μS + h * (vS : ℝ)) hvS t
    rw [gaussianReal_of_var_ne_zero _ hvne, integral_withDensity_eq_integral_toReal_smul
      (measurable_gaussianPDF _ _) (ae_of_all _ fun _ ↦ gaussianPDF_lt_top)] at hg_char
    simp_rw [toReal_gaussianPDF, Complex.real_smul] at hg_char
    rw [hg_char]
    simp only [tiltedMixtureGaussianWeight, Complex.ofReal_div, Complex.ofReal_mul]
    ring
  · have htil_b :
        ∫ u, Complex.exp (Complex.I * (t : ℂ) * (u : ℂ)) ∂(νB.tilted (h * ·)) =
        ∫ u, (Real.exp (h * u) / mgf id νB h) •
          Complex.exp (Complex.I * (t : ℂ) * (u : ℂ)) ∂νB := by
      rw [integral_tilted]; rfl
    rw [htil_b, Complex.real_smul, ← integral_const_mul, ← integral_const_mul]
    refine integral_congr_ae (ae_of_all _ fun u ↦ ?_)
    simp only [Complex.real_smul, tiltedMixtureTailWeight]
    push_cast
    have hne : (mgf id νB h : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hZbpos.ne'
    dsimp only [νMix]
    field_simp [hne]

private lemma tilted_fourier_conv_eq {μS : ℝ} {vS : ℝ≥0} (hvS : 0 < (vS : ℝ))
    {νB : Measure ℝ} [IsProbabilityMeasure νB] {h : ℝ}
    (hhB : Integrable (fun x : ℝ ↦ Real.exp (h * x)) νB)
    {j m : ℕ} (hj1 : 1 ≤ j) (x : ℝ) :
    ((Real.exp (h * x) *
      ∫ y, gaussianPDFReal ((j : ℝ) * μS) ((j : ℝ≥0) * vS) (x - y)
        ∂(kmtSumLaw νB m) : ℝ) : ℂ) =
      (2 * Real.pi : ℂ)⁻¹ * ∫ t : ℝ, Complex.exp (-Complex.I * (t : ℂ) * (x : ℂ)) *
        (Real.exp (h * μS + h ^ 2 * (vS : ℝ) / 2) : ℂ) ^ j * (mgf id νB h : ℂ) ^ m *
        (Complex.exp (Complex.I * (t : ℂ) * ((μS + h * (vS : ℝ) : ℝ) : ℂ) -
          (((vS : ℝ) : ℂ) / 2) * (t : ℂ) ^ 2)) ^ j *
        (∫ u, Complex.exp (Complex.I * (t : ℂ) * (u : ℂ)) ∂(νB.tilted (h * ·))) ^ m := by
  have hjv : 0 < (((j : ℝ≥0) * vS : ℝ≥0) : ℝ) := by
    simp only [NNReal.coe_mul, NNReal.coe_natCast]
    exact mul_pos (Nat.cast_pos.mpr (by omega)) hvS
  have hZbpos : 0 < mgf id νB h := mgf_id_tail_pos hhB
  have hνb_tilted_prob : IsProbabilityMeasure (νB.tilted (h * ·)) := isProbabilityMeasure_tilted hhB
  have hreal_tilt : Real.exp (h * x) *
      ∫ y, gaussianPDFReal ((j : ℝ) * μS) ((j : ℝ≥0) * vS) (x - y) ∂(kmtSumLaw νB m) =
      Real.exp (h * μS + h ^ 2 * (vS : ℝ) / 2) ^ j * (mgf id νB h) ^ m *
      ∫ y, gaussianPDFReal ((j : ℝ) * (μS + h * (vS : ℝ))) ((j : ℝ≥0) * vS) (x - y)
        ∂(kmtSumLaw (νB.tilted (h * ·)) m) := by
    rw [← integral_const_mul]
    have hstep1 : (fun y : ℝ ↦ Real.exp (h * x) *
        gaussianPDFReal ((j : ℝ) * μS) ((j : ℝ≥0) * vS) (x - y)) =
        fun y : ℝ ↦ (Real.exp (h * μS + h ^ 2 * (vS : ℝ) / 2) ^ j) *
          (Real.exp (h * y) *
            gaussianPDFReal ((j : ℝ) * (μS + h * (vS : ℝ))) ((j : ℝ≥0) * vS) (x - y)) := by
      ext y
      have hexp_split : Real.exp (h * x) = Real.exp (h * y) * Real.exp (h * (x - y)) := by
        rw [← Real.exp_add]; congr 1; ring
      rw [hexp_split, mul_assoc, exp_mul_gaussianPDFReal ((j : ℝ) * μS) hjv h (x - y)]
      simp only [NNReal.coe_mul, NNReal.coe_natCast]
      rw [← exp_natCast_mul]
      have h1 : (j : ℝ) * μS + h * ((j : ℝ) * (vS : ℝ)) =
          (j : ℝ) * (μS + h * (vS : ℝ)) := by ring
      have h2 : h * ((j : ℝ) * μS) + h ^ 2 * ((j : ℝ) * (vS : ℝ)) / 2 =
          (j : ℝ) * (h * μS + h ^ 2 * (vS : ℝ) / 2) := by ring
      rw [h1, h2]; ring
    rw [hstep1, integral_const_mul]
    have hmem : h ∈ integrableExpSet id νB := hhB
    have htil_sum : (kmtSumLaw νB m).tilted (h * ·) = kmtSumLaw (νB.tilted (h * ·)) m :=
      tilted_kmtSumLaw hmem m
    have hmgf_sum : mgf id (kmtSumLaw νB m) h = (mgf id νB h) ^ m := by
      rw [← exp_cgf (mem_integrableExpSet_kmtSumLaw hmem m), cgf_kmtSumLaw hmem m,
        exp_natCast_mul, exp_cgf hmem]
    have hback : ∫ y, Real.exp (h * y) *
        gaussianPDFReal ((j : ℝ) * (μS + h * (vS : ℝ))) ((j : ℝ≥0) * vS) (x - y)
        ∂(kmtSumLaw νB m) =
        (mgf id νB h) ^ m *
          ∫ y, gaussianPDFReal ((j : ℝ) * (μS + h * (vS : ℝ))) ((j : ℝ≥0) * vS) (x - y)
            ∂(kmtSumLaw (νB.tilted (h * ·)) m) := by
      rw [← htil_sum, integral_tilted]
      change _ = (mgf id νB h) ^ m *
        ∫ y, (Real.exp (h * y) / mgf id (kmtSumLaw νB m) h) •
          gaussianPDFReal ((j : ℝ) * (μS + h * (vS : ℝ))) ((j : ℝ≥0) * vS) (x - y)
          ∂(kmtSumLaw νB m)
      rw [hmgf_sum, ← integral_const_mul]
      refine integral_congr_ae (ae_of_all _ fun y ↦ ?_)
      simp only [smul_eq_mul]
      field_simp [(pow_pos hZbpos m).ne']
    rw [hback]; ring
  have hfub : ((∫ y, gaussianPDFReal ((j : ℝ) * (μS + h * (vS : ℝ))) ((j : ℝ≥0) * vS) (x - y)
      ∂(kmtSumLaw (νB.tilted (h * ·)) m) : ℝ) : ℂ) =
      (2 * Real.pi : ℂ)⁻¹ * ∫ t : ℝ, Complex.exp (-Complex.I * (t : ℂ) * (x : ℂ)) *
        (Complex.exp (Complex.I * (t : ℂ) * ((μS + h * (vS : ℝ) : ℝ) : ℂ) -
          (((vS : ℝ) : ℂ) / 2) * (t : ℂ) ^ 2)) ^ j *
        (∫ u, Complex.exp (Complex.I * (t : ℂ) * (u : ℂ)) ∂(νB.tilted (h * ·))) ^ m := by
    rw [← integral_complex_ofReal]
    have hinv : ∀ y : ℝ,
        ((gaussianPDFReal ((j : ℝ) * (μS + h * (vS : ℝ))) ((j : ℝ≥0) * vS) (x - y) : ℝ) : ℂ) =
        (2 * Real.pi : ℂ)⁻¹ * ∫ t : ℝ, Complex.exp (-Complex.I * (t : ℂ) *
          (((x - y) - (j : ℝ) * (μS + h * (vS : ℝ)) : ℝ) : ℂ) -
          ((((j : ℝ≥0) * vS : ℝ≥0) : ℝ) / 2 : ℂ) * (t : ℂ) ^ 2) := by
      intro y
      have h2pi_ne : (2 * Real.pi : ℂ) ≠ 0 :=
        mul_ne_zero two_ne_zero (Complex.ofReal_ne_zero.mpr Real.pi_pos.ne')
      rw [gaussianPDFReal_fourier_inversion hjv (x - y), ← mul_assoc, inv_mul_cancel₀ h2pi_ne,
        one_mul]
    simp_rw [hinv, integral_const_mul]
    congr 1
    have hint_prod : Integrable (Function.uncurry fun (y t : ℝ) ↦
        Complex.exp (-Complex.I * (t : ℂ) *
          (((x - y) - (j : ℝ) * (μS + h * (vS : ℝ)) : ℝ) : ℂ) -
          ((((j : ℝ≥0) * vS : ℝ≥0) : ℝ) / 2 : ℂ) * (t : ℂ) ^ 2))
        ((kmtSumLaw (νB.tilted (h * ·)) m).prod volume) := by
      have hdom : Integrable (fun p : ℝ × ℝ ↦
          Real.exp (-(((((j : ℝ≥0) * vS : ℝ≥0) : ℝ) / 2) * p.2 ^ 2)))
          ((kmtSumLaw (νB.tilted (h * ·)) m).prod volume) := by
        simpa [neg_mul] using (integrable_const (1 : ℝ)).mul_prod
          (integrable_exp_neg_mul_sq (b := (((j : ℝ≥0) * vS : ℝ≥0) : ℝ) / 2) (by linarith [hjv]))
      refine hdom.mono' (by fun_prop) (ae_of_all _ fun p ↦ ?_)
      dsimp only [Function.uncurry]
      rw [Complex.norm_exp]
      simp [sq, Complex.mul_re, Complex.mul_im]
    rw [integral_integral_swap hint_prod]
    refine integral_congr_ae (ae_of_all _ fun t ↦ ?_)
    dsimp only
    have hfactor : (fun y : ℝ ↦ Complex.exp (-Complex.I * (t : ℂ) *
        (((x - y) - (j : ℝ) * (μS + h * (vS : ℝ)) : ℝ) : ℂ) -
        ((((j : ℝ≥0) * vS : ℝ≥0) : ℝ) / 2 : ℂ) * (t : ℂ) ^ 2)) =
        fun y : ℝ ↦ (Complex.exp (-Complex.I * (t : ℂ) * (x : ℂ)) *
          (Complex.exp (Complex.I * (t : ℂ) * ((μS + h * (vS : ℝ) : ℝ) : ℂ) -
            (((vS : ℝ) : ℂ) / 2) * (t : ℂ) ^ 2)) ^ j) *
          Complex.exp (Complex.I * (t : ℂ) * (y : ℂ)) := by
      ext y
      rw [← Complex.exp_natCast_mul, ← Complex.exp_add, ← Complex.exp_add]
      congr 1
      simp only [NNReal.coe_mul, NNReal.coe_natCast,
        Complex.ofReal_sub, Complex.ofReal_mul, Complex.ofReal_natCast, Complex.ofReal_add]
      ring
    rw [hfactor, integral_const_mul, integral_cexp_kmtSumLaw]
  rw [hreal_tilt, Complex.ofReal_mul, Complex.ofReal_mul, Complex.ofReal_pow, Complex.ofReal_pow,
    hfub]
  have hpull : (Real.exp (h * μS + h ^ 2 * (vS : ℝ) / 2) : ℂ) ^ j * (mgf id νB h : ℂ) ^ m *
      ((2 * Real.pi : ℂ)⁻¹ * ∫ t : ℝ, Complex.exp (-Complex.I * (t : ℂ) * (x : ℂ)) *
        (Complex.exp (Complex.I * (t : ℂ) * ((μS + h * (vS : ℝ) : ℝ) : ℂ) -
          (((vS : ℝ) : ℂ) / 2) * (t : ℂ) ^ 2)) ^ j *
        (∫ u, Complex.exp (Complex.I * (t : ℂ) * (u : ℂ)) ∂(νB.tilted (h * ·))) ^ m) =
      (2 * Real.pi : ℂ)⁻¹ * ∫ t : ℝ,
        ((Real.exp (h * μS + h ^ 2 * (vS : ℝ) / 2) : ℂ) ^ j * (mgf id νB h : ℂ) ^ m) *
        (Complex.exp (-Complex.I * (t : ℂ) * (x : ℂ)) *
          (Complex.exp (Complex.I * (t : ℂ) * ((μS + h * (vS : ℝ) : ℝ) : ℂ) -
            (((vS : ℝ) : ℂ) / 2) * (t : ℂ) ^ 2)) ^ j *
          (∫ u, Complex.exp (Complex.I * (t : ℂ) * (u : ℂ)) ∂(νB.tilted (h * ·))) ^ m) := by
    rw [integral_const_mul]; ring
  rw [hpull]
  congr 1
  refine integral_congr_ae (ae_of_all _ fun _ ↦ by ring)

/-- Exact tilted Gaussian Fourier inversion formula for `smoothMixtureSumDensity`. -/
theorem smoothMixtureSumDensity_tilted_fourier {pS pB : ℝ} (hpS : 0 < pS) (hpB : 0 ≤ pB)
    (μS : ℝ) {vS : ℝ≥0} (hvS : 0 < (vS : ℝ)) {νB : Measure ℝ} [IsProbabilityMeasure νB]
    {n : ℕ} (hn : 1 ≤ n) {h : ℝ} (hhB : Integrable (fun x : ℝ ↦ Real.exp (h * x)) νB)
    (x : ℝ) :
    let νMix := gaussianMixtureLaw pS pB μS vS νB
    ((Real.exp (h * x - (n : ℝ) * cgf id νMix h) *
        smoothMixtureSumDensity pS pB μS vS νB n x : ℝ) : ℂ) =
      (2 * Real.pi : ℂ)⁻¹ * ∫ t : ℝ, Complex.exp (-Complex.I * (t : ℂ) * (x : ℂ)) *
        ((∫ u, Complex.exp (Complex.I * (t : ℂ) * (u : ℂ)) ∂(νMix.tilted (h * ·))) ^ n -
          ((tiltedMixtureTailWeight pS pB μS vS νB h : ℂ) *
            ∫ u, Complex.exp (Complex.I * (t : ℂ) * (u : ℂ)) ∂(νB.tilted (h * ·))) ^ n) := by
  intro νMix
  by_cases hn0 : n = 0
  · exact absurd (hn0 ▸ hn) (by decide)
  have : NeZero νMix := neZero_gaussianMixtureLaw hpS pB μS vS νB
  have hcgf : Real.exp (h * x - (n : ℝ) * cgf id νMix h) =
      Real.exp (h * x) / (mgf id νMix h) ^ n := by
    have hmem' : h ∈ integrableExpSet id νMix :=
      integrable_exp_mul_gaussianMixtureLaw pS pB μS vS hhB
    rw [Real.exp_sub, exp_natCast_mul, exp_cgf hmem']
  have hZpos : 0 < mgf id νMix h := mgf_id_gaussianMixtureLaw_pos hpS hpB μS vS hhB
  have hνb_tilted_prob : IsProbabilityMeasure (νB.tilted (h * ·)) := isProbabilityMeasure_tilted hhB
  have hterm : ∀ j ∈ Finset.Icc 1 n,
      ((Real.exp (h * x) / (mgf id νMix h) ^ n *
        ((n.choose j : ℝ) * pS ^ j * pB ^ (n - j) *
          ∫ y, gaussianPDFReal ((j : ℝ) * μS) ((j : ℝ≥0) * vS) (x - y)
            ∂(kmtSumLaw νB (n - j))) : ℝ) : ℂ) =
      (2 * Real.pi : ℂ)⁻¹ * ∫ t : ℝ, Complex.exp (-Complex.I * (t : ℂ) * (x : ℂ)) *
        ((n.choose j : ℂ) *
          ((tiltedMixtureGaussianWeight pS pB μS vS νB h : ℂ) *
            Complex.exp (Complex.I * (t : ℂ) * ((μS + h * (vS : ℝ) : ℝ) : ℂ) -
              (((vS : ℝ) : ℂ) / 2) * (t : ℂ) ^ 2)) ^ j *
          ((tiltedMixtureTailWeight pS pB μS vS νB h : ℂ) *
            ∫ u, Complex.exp (Complex.I * (t : ℂ) * (u : ℂ))
              ∂(νB.tilted (h * ·))) ^ (n - j)) := by
    intro j hj
    have hj1 : 1 ≤ j := (Finset.mem_Icc.mp hj).1
    have hjn : j ≤ n := (Finset.mem_Icc.mp hj).2
    have hconv := tilted_fourier_conv_eq (μS := μS) hvS hhB (m := n - j) hj1 x
    have hpow_split : (mgf id νMix h : ℂ) ^ n =
        (mgf id νMix h : ℂ) ^ j * (mgf id νMix h : ℂ) ^ (n - j) := by
      rw [← pow_add, Nat.add_sub_cancel' hjn]
    have hrearr : ((Real.exp (h * x) / (mgf id νMix h) ^ n *
        ((n.choose j : ℝ) * pS ^ j * pB ^ (n - j) *
          ∫ y, gaussianPDFReal ((j : ℝ) * μS) ((j : ℝ≥0) * vS) (x - y)
            ∂(kmtSumLaw νB (n - j))) : ℝ) : ℂ) =
        ((n.choose j : ℂ) * (pS : ℂ) ^ j * (pB : ℂ) ^ (n - j) / (mgf id νMix h : ℂ) ^ n) *
          ((Real.exp (h * x) *
            ∫ y, gaussianPDFReal ((j : ℝ) * μS) ((j : ℝ≥0) * vS) (x - y)
              ∂(kmtSumLaw νB (n - j)) : ℝ) : ℂ) := by
      push_cast; ring
    rw [hrearr, hconv, ← mul_assoc, mul_comm (_ / _), mul_assoc, ← integral_const_mul]
    congr 1
    refine integral_congr_ae (ae_of_all _ fun t ↦ ?_)
    dsimp only
    unfold tiltedMixtureGaussianWeight tiltedMixtureTailWeight
    dsimp only [νMix] at hpow_split ⊢
    simp only [Complex.ofReal_div, Complex.ofReal_mul]
    rw [mul_pow, mul_pow, div_pow, div_pow, mul_pow, mul_pow, hpow_split]
    field_simp [Complex.ofReal_ne_zero.mpr hZpos.ne']
  rw [hcgf, smoothMixtureSumDensity, Finset.mul_sum, Complex.ofReal_sum,
    Finset.sum_congr rfl hterm, ← Finset.mul_sum]
  congr 1
  have hcont_b : Continuous (fun t : ℝ ↦
      ∫ u, Complex.exp (Complex.I * (t : ℂ) * (u : ℂ)) ∂(νB.tilted (h * ·))) :=
    continuous_integral_cexp_I_mul _
  have hpS_pos : 0 < tiltedMixtureGaussianWeight pS pB μS vS νB h :=
    tiltedMixtureGaussianWeight_pos hpS hpB μS vS hhB
  have hpB_nn : 0 ≤ tiltedMixtureTailWeight pS pB μS vS νB h :=
    div_nonneg (mul_nonneg hpB mgf_nonneg) hZpos.le
  have hsum_w := tiltedMixtureGaussianWeight_add_tailWeight hpS hpB μS vS hhB
  have hpS_le : tiltedMixtureGaussianWeight pS pB μS vS νB h ≤ 1 := by linarith
  have hpB_le : tiltedMixtureTailWeight pS pB μS vS νB h ≤ 1 := by linarith
  have hint_j : ∀ j ∈ Finset.Icc 1 n, Integrable (fun t : ℝ ↦
      Complex.exp (-Complex.I * (t : ℂ) * (x : ℂ)) *
        ((n.choose j : ℂ) *
          ((tiltedMixtureGaussianWeight pS pB μS vS νB h : ℂ) *
            Complex.exp (Complex.I * (t : ℂ) * ((μS + h * (vS : ℝ) : ℝ) : ℂ) -
              (((vS : ℝ) : ℂ) / 2) * (t : ℂ) ^ 2)) ^ j *
          ((tiltedMixtureTailWeight pS pB μS vS νB h : ℂ) *
            ∫ u, Complex.exp (Complex.I * (t : ℂ) * (u : ℂ))
              ∂(νB.tilted (h * ·))) ^ (n - j))) volume := by
    intro j hj
    have hj1 : 1 ≤ j := (Finset.mem_Icc.mp hj).1
    have hdom : Integrable
        (fun t : ℝ ↦ (n.choose j : ℝ) * Real.exp (-((vS : ℝ) / 2) * t ^ 2)) volume :=
      (integrable_exp_neg_mul_sq (by linarith [hvS])).const_mul _
    refine hdom.mono' (by fun_prop) (ae_of_all _ fun t ↦ ?_)
    have hnorm_e : ‖Complex.exp (-Complex.I * (t : ℂ) * (x : ℂ))‖ = 1 := by
      rw [Complex.norm_exp]; simp [Complex.mul_re]
    have hnorm_g : ‖Complex.exp (Complex.I * (t : ℂ) * ((μS + h * (vS : ℝ) : ℝ) : ℂ) -
        (((vS : ℝ) : ℂ) / 2) * (t : ℂ) ^ 2)‖ = Real.exp (-((vS : ℝ) / 2) * t ^ 2) := by
      rw [Complex.norm_exp]; congr 1; simp [sq, Complex.mul_re]
    have hnorm_b : ‖∫ u, Complex.exp (Complex.I * (t : ℂ) * (u : ℂ))
        ∂(νB.tilted (h * ·))‖ ≤ 1 := by
      calc ‖∫ u, Complex.exp (Complex.I * (t : ℂ) * (u : ℂ)) ∂(νB.tilted (h * ·))‖
          ≤ ∫ u, ‖Complex.exp (Complex.I * (t : ℂ) * (u : ℂ))‖ ∂(νB.tilted (h * ·)) :=
            norm_integral_le_integral_norm _
        _ = ∫ _u, (1 : ℝ) ∂(νB.tilted (h * ·)) := by
            refine integral_congr_ae (ae_of_all _ fun u ↦ ?_)
            dsimp only
            rw [Complex.norm_exp]; simp [Complex.mul_re]
        _ = 1 := by rw [integral_const, probReal_univ, one_smul]
    rw [norm_mul, hnorm_e, one_mul, norm_mul, norm_mul, Complex.norm_natCast,
      norm_pow, norm_pow, norm_mul, norm_mul, Complex.norm_real, Complex.norm_real,
      Real.norm_of_nonneg hpS_pos.le, Real.norm_of_nonneg hpB_nn, hnorm_g]
    have hg_pow : (tiltedMixtureGaussianWeight pS pB μS vS νB h *
          Real.exp (-((vS : ℝ) / 2) * t ^ 2)) ^ j ≤ Real.exp (-((vS : ℝ) / 2) * t ^ 2) := by
      have hexp_le : Real.exp (-((vS : ℝ) / 2) * t ^ 2) ≤ 1 := by
        rw [Real.exp_le_one_iff]; nlinarith [hvS, sq_nonneg t]
      calc (tiltedMixtureGaussianWeight pS pB μS vS νB h *
              Real.exp (-((vS : ℝ) / 2) * t ^ 2)) ^ j
          ≤ (Real.exp (-((vS : ℝ) / 2) * t ^ 2)) ^ j :=
            pow_le_pow_left₀ (mul_nonneg hpS_pos.le (Real.exp_pos _).le)
              (mul_le_of_le_one_left (Real.exp_pos _).le hpS_le) j
        _ ≤ (Real.exp (-((vS : ℝ) / 2) * t ^ 2)) ^ 1 :=
            pow_le_pow_of_le_one (Real.exp_pos _).le hexp_le hj1
        _ = Real.exp (-((vS : ℝ) / 2) * t ^ 2) := pow_one _
    have hb_pow : (tiltedMixtureTailWeight pS pB μS vS νB h *
        ‖∫ u, Complex.exp (Complex.I * (t : ℂ) * (u : ℂ))
          ∂(νB.tilted (h * ·))‖) ^ (n - j) ≤ 1 :=
      pow_le_one₀ (mul_nonneg hpB_nn (norm_nonneg _))
        (by simpa using mul_le_mul hpB_le hnorm_b (norm_nonneg _) zero_le_one)
    calc (n.choose j : ℝ) * (tiltedMixtureGaussianWeight pS pB μS vS νB h *
            Real.exp (-((vS : ℝ) / 2) * t ^ 2)) ^ j *
          (tiltedMixtureTailWeight pS pB μS vS νB h *
            ‖∫ u, Complex.exp (Complex.I * (t : ℂ) * (u : ℂ))
              ∂(νB.tilted (h * ·))‖) ^ (n - j)
        ≤ (n.choose j : ℝ) * Real.exp (-((vS : ℝ) / 2) * t ^ 2) * 1 :=
          mul_le_mul (mul_le_mul_of_nonneg_left hg_pow (Nat.cast_nonneg _)) hb_pow
            (pow_nonneg (mul_nonneg hpB_nn (norm_nonneg _)) _)
            (mul_nonneg (Nat.cast_nonneg _) (Real.exp_pos _).le)
      _ = (n.choose j : ℝ) * Real.exp (-((vS : ℝ) / 2) * t ^ 2) := mul_one _
  rw [← integral_finsetSum _ hint_j]
  refine integral_congr_ae (ae_of_all _ fun t ↦ ?_)
  dsimp only
  rw [← Finset.mul_sum, integral_cexp_tilted_gaussianMixtureLaw hpS hpB μS hvS hhB t]
  congr 1
  set a : ℂ := (tiltedMixtureGaussianWeight pS pB μS vS νB h : ℂ) *
    Complex.exp (Complex.I * (t : ℂ) * ((μS + h * (vS : ℝ) : ℝ) : ℂ) -
      (((vS : ℝ) : ℂ) / 2) * (t : ℂ) ^ 2)
  set b : ℂ := (tiltedMixtureTailWeight pS pB μS vS νB h : ℂ) *
    ∫ u, Complex.exp (Complex.I * (t : ℂ) * (u : ℂ)) ∂(νB.tilted (h * ·))
  have hadd := add_pow a b n
  have hsplit : Finset.range (n + 1) = insert 0 (Finset.Icc 1 n) := by
    ext k
    simp only [Finset.mem_range, Finset.mem_insert, Finset.mem_Icc]
    omega
  rw [hsplit, Finset.sum_insert (by simp)] at hadd
  simp only [pow_zero, Nat.sub_zero, Nat.choose_zero_right, Nat.cast_one, one_mul, mul_one]
    at hadd
  have hrew : ∑ j ∈ Finset.Icc 1 n, (n.choose j : ℂ) * a ^ j * b ^ (n - j) =
      ∑ j ∈ Finset.Icc 1 n, a ^ j * b ^ (n - j) * (n.choose j : ℂ) :=
    Finset.sum_congr rfl fun j _ ↦ by ring
  rw [hrew, eq_sub_iff_add_eq', ← hadd]

example (x : ℝ) :
    ((Measure.pi fun _ : Fin 2 ↦
        gaussianMixturePairLaw (1 / 2) (1 / 2) 0 1 (gaussianReal 1 1)).restrict
      (gaussianComponentEvent 2)).map (fun z ↦ ∑ i, (z i).1) =
      volume.withDensity (fun y ↦ ENNReal.ofReal
        (smoothMixtureSumDensity (1 / 2) (1 / 2) 0 1 (gaussianReal 1 1) 2 y)) ∧
    0 < smoothMixtureSumDensity (1 / 2) (1 / 2) 0 1 (gaussianReal 1 1) 2 x ∧
    smoothMixtureSumDensity (1 / 2) (1 / 2) 0 1 (gaussianReal 1 1) 2 x ≤
      (Real.sqrt (2 * Real.pi * ((1 : ℝ≥0) : ℝ)))⁻¹ ∧
    ((Real.exp ((1 / 2 : ℝ) * x - (2 : ℝ) *
          cgf id (gaussianMixtureLaw (1 / 2) (1 / 2) 0 1 (gaussianReal 1 1)) (1 / 2)) *
        smoothMixtureSumDensity (1 / 2) (1 / 2) 0 1 (gaussianReal 1 1) 2 x : ℝ) : ℂ) =
      (2 * Real.pi : ℂ)⁻¹ * ∫ t : ℝ, Complex.exp (-Complex.I * (t : ℂ) * (x : ℂ)) *
        ((∫ u, Complex.exp (Complex.I * (t : ℂ) * (u : ℂ))
            ∂((gaussianMixtureLaw (1 / 2) (1 / 2) 0 1 (gaussianReal 1 1)).tilted
              ((1 / 2 : ℝ) * ·))) ^ 2 -
          ((tiltedMixtureTailWeight (1 / 2) (1 / 2) 0 1 (gaussianReal 1 1) (1 / 2) : ℂ) *
            ∫ u, Complex.exp (Complex.I * (t : ℂ) * (u : ℂ))
              ∂((gaussianReal (1 : ℝ) 1).tilted ((1 / 2 : ℝ) * ·))) ^ 2) := by
  have hpS : (0 : ℝ) < 1 / 2 := by norm_num
  have hpB : (0 : ℝ) ≤ 1 / 2 := by norm_num
  have hsum : (1 / 2 : ℝ) + 1 / 2 = 1 := by norm_num
  have hvS : (0 : ℝ) < ((1 : ℝ≥0) : ℝ) := by norm_num
  have hn : 1 ≤ (2 : ℕ) := by norm_num
  have hhB : Integrable (fun y : ℝ ↦ Real.exp ((1 / 2 : ℝ) * y)) (gaussianReal 1 1) :=
    integrable_exp_mul_gaussianReal (1 / 2)
  exact ⟨smoothMixtureSumDensity_eq_density hpS.le hpB 0 hvS (gaussianReal 1 1) 2,
    smoothMixtureSumDensity_pos hpS hpB 0 hvS (gaussianReal 1 1) hn x,
    smoothMixtureSumDensity_le hpS.le hpB hsum 0 hvS (gaussianReal 1 1) 2 x,
    smoothMixtureSumDensity_tilted_fourier hpS hpB 0 hvS hn hhB x⟩

end TiltedFourier

end PaperLib.Probability
