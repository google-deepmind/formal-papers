module

public import PaperLib.Probability.GaussianTail.MaxAntiConcentration
public import PaperLib.Probability.GaussianTail.SmoothMax

import TauCeti.Probability.Distributions.Gaussian.Affine

/-!
# Smooth-Maximum Kolmogorov Reduction and Gaussian Maximum Comparison Inequality

Combines `PaperLib.Probability.GaussianTail.SmoothMax` with
`PaperLib.Probability.GaussianTail.MaxAntiConcentration` to prove:

1. **Smooth-maximum Gaussian expectation comparison**: `|𝔼_{S₁}[h_{τ, ψ, x}] - 𝔼_{S₂}[h_{τ, ψ, x}]|
   ≤ g_* Δ (ψ² + ψ τ)` uniformly in `x : ℝ`.
2. **Smooth-maximum Kolmogorov reduction**: bounds `|P(max_i |Y_i| ≤ x) - P_S(max_i |y_i| ≤ x)|`
   for any `AEMeasurable` random vector `Y` on `(Ω, P)` via Gaussian anti-concentration at scale
   `t = ψ⁻¹ + log (2 |ι|) / τ` plus shifted `smoothMaxTest` expectation discrepancies.
3. **Quantitative Gaussian maximum comparison**: balancing `τ = ψ = A^{3/2} / Δ^{1/3}` yields an
   `O(Δ^{1/6})` Kolmogorov bound uniformly in `x : ℝ`, in explicit, `sSup`, and `HasLaw` forms,
   together with positive and zero-covariance sharpness witnesses on `EuclideanSpace ℝ (Fin 2)`.

## Main declarations

- `ProbabilityTheory.abs_integral_smoothMaxTest_sub_multivariateGaussian_le`,
  `ProbabilityTheory.sSup_abs_integral_smoothMaxTest_sub_multivariateGaussian_le`.
- `ProbabilityTheory.abs_kolmogorov_sup'_abs_sub_le_of_smoothMaxTest`,
  `ProbabilityTheory.abs_kolmogorov_sup'_abs_sub_le_sSup_of_smoothMaxTest`,
  `ProbabilityTheory.sSup_abs_kolmogorov_sup'_abs_sub_le_of_smoothMaxTest`,
  `ProbabilityTheory.sSup_abs_kolmogorov_sup'_abs_sub_le_of_hasLaw_smoothMaxTest`.
- `ProbabilityTheory.gaussianMaxComparisonConst`,
  `ProbabilityTheory.gaussianMaxComparisonConst_def`,
  `ProbabilityTheory.gaussianMaxComparisonConst_pos`,
  `ProbabilityTheory.abs_measureReal_sup'_abs_sub_multivariateGaussian_le`,
  `ProbabilityTheory.exists_gaussian_max_abs_comparison`,
  `ProbabilityTheory.exists_sSup_gaussian_max_abs_comparison`,
  `ProbabilityTheory.exists_hasLaw_gaussian_max_abs_comparison`,
  `ProbabilityTheory.exists_hasLaw_sSup_gaussian_max_abs_comparison`.
- `ProbabilityTheory.fin_two_gaussian_max_comparison_witness`,
  `ProbabilityTheory.fin_two_zero_cov_max_comparison_fails`.

## References

* Yunyi Zhang, Efstathios Paparoditis, Dimitris N. Politis, *Simultaneous statistical inference
  for second order parameters of time series under weak conditions*, arXiv:2110.14067 (2021)
  (source licensed under CC BY 4.0).
-/

@[expose] public section

noncomputable section

open MeasureTheory Real Set
open scoped BigOperators NNReal Topology

namespace ProbabilityTheory

section PrivateHelpers

private lemma measurableSet_sup'_abs_le {ι : Type*} [Fintype ι] [Nonempty ι] (r : ℝ) :
    MeasurableSet {y : EuclideanSpace ℝ ι |
      Finset.univ.sup' Finset.univ_nonempty (fun i ↦ |y i|) ≤ r} :=
  measurableSet_le (Continuous.finset_sup'_apply Finset.univ_nonempty fun i _ ↦
    (EuclideanSpace.proj (𝕜 := ℝ) i).continuous.abs).measurable measurable_const

private lemma integrable_smoothMaxTest {ι : Type*} [Fintype ι] [Nonempty ι]
    (ν : Measure (EuclideanSpace ℝ ι)) [IsProbabilityMeasure ν] (τ ψ z : ℝ) :
    Integrable (fun y : EuclideanSpace ℝ ι ↦ smoothMaxTest τ ψ z y) ν :=
  (integrable_const (1 : ℝ)).mono'
    (contDiff_smoothMaxTest_euclidean τ ψ z).continuous.aestronglyMeasurable
    (ae_of_all _ fun y ↦ by
      dsimp only; rw [Real.norm_eq_abs, abs_of_nonneg (smoothMaxTest_mem_Icc τ ψ z y).1]
      exact (smoothMaxTest_mem_Icc τ ψ z y).2)

private lemma bddAbove_range_abs_integral_smoothMaxTest_sub {ι : Type*} [Fintype ι]
    (ν₁ ν₂ : Measure (EuclideanSpace ℝ ι)) [IsProbabilityMeasure ν₁] [IsProbabilityMeasure ν₂]
    (τ ψ : ℝ) :
    BddAbove (Set.range fun z : ℝ ↦
      |∫ y, smoothMaxTest τ ψ z y ∂ν₁ - ∫ y, smoothMaxTest τ ψ z y ∂ν₂|) := by
  refine ⟨2, ?_⟩; rintro _ ⟨z, rfl⟩
  have hle : ∀ (ν : Measure (EuclideanSpace ℝ ι)) [IsProbabilityMeasure ν],
      ‖∫ y, smoothMaxTest τ ψ z y ∂ν‖ ≤ 1 := fun ν _ ↦
    (norm_integral_le_integral_norm _).trans <|
      (integral_mono_of_nonneg (ae_of_all _ fun _ ↦ norm_nonneg _) (integrable_const (1 : ℝ))
        (ae_of_all _ fun y ↦ by
          dsimp only; rw [Real.norm_eq_abs, abs_of_nonneg (smoothMaxTest_mem_Icc τ ψ z y).1]
          exact (smoothMaxTest_mem_Icc τ ψ z y).2)).trans_eq (by simp [integral_const])
  linarith [Real.norm_eq_abs (∫ y, smoothMaxTest τ ψ z y ∂ν₁ - ∫ y, smoothMaxTest τ ψ z y ∂ν₂),
    norm_sub_le (∫ y, smoothMaxTest τ ψ z y ∂ν₁) (∫ y, smoothMaxTest τ ψ z y ∂ν₂), hle ν₁, hle ν₂]

private lemma measureReal_sup'_abs_le_integral_smoothMaxTest {ι : Type*} [Fintype ι] [Nonempty ι]
    (ν : Measure (EuclideanSpace ℝ ι)) [IsProbabilityMeasure ν] {τ ψ : ℝ}
    (hτ : 0 < τ) (hψ : 0 < ψ) (z : ℝ) :
    ν.real {y | Finset.univ.sup' Finset.univ_nonempty (fun i ↦ |y i|) ≤
        z - Real.log (2 * Fintype.card ι) / τ} ≤
      ∫ y, smoothMaxTest τ ψ z y ∂ν := by
  set B := {y : EuclideanSpace ℝ ι | Finset.univ.sup' Finset.univ_nonempty (fun i ↦ |y i|) ≤
    z - Real.log (2 * Fintype.card ι) / τ}
  have hB : MeasurableSet B := measurableSet_sup'_abs_le _
  rw [← integral_indicator_one hB]
  exact integral_mono ((integrable_const (1 : ℝ)).indicator hB)
    (integrable_smoothMaxTest ν τ ψ z) fun y ↦ by
      by_cases hy : y ∈ B
      · rw [Set.indicator_of_mem hy, Pi.one_apply, smoothMaxTest_eq_one_of_sup'_le hτ hψ hy]
      · rw [Set.indicator_of_notMem hy]; exact (smoothMaxTest_mem_Icc τ ψ z y).1

private lemma integral_smoothMaxTest_le_measureReal_sup'_abs {ι : Type*} [Fintype ι] [Nonempty ι]
    (ν : Measure (EuclideanSpace ℝ ι)) [IsProbabilityMeasure ν] {τ ψ : ℝ}
    (hτ : 0 < τ) (hψ : 0 < ψ) (z : ℝ) :
    ∫ y, smoothMaxTest τ ψ z y ∂ν ≤
      ν.real {y | Finset.univ.sup' Finset.univ_nonempty (fun i ↦ |y i|) ≤ z + ψ⁻¹} := by
  set B := {y : EuclideanSpace ℝ ι |
    Finset.univ.sup' Finset.univ_nonempty (fun i ↦ |y i|) ≤ z + ψ⁻¹}
  have hB : MeasurableSet B := measurableSet_sup'_abs_le _
  rw [← integral_indicator_one hB]
  exact integral_mono (integrable_smoothMaxTest ν τ ψ z)
    ((integrable_const (1 : ℝ)).indicator hB) fun y ↦ by
      by_cases hy : y ∈ B
      · rw [Set.indicator_of_mem hy, Pi.one_apply]; exact (smoothMaxTest_mem_Icc τ ψ z y).2
      · rw [Set.indicator_of_notMem hy, smoothMaxTest_eq_zero_of_le_sup' hτ hψ (not_le.mp hy).le]

private lemma gaussian_max_abs_antiConc_bound
    {ι : Type*} [Fintype ι] [DecidableEq ι] [Nonempty ι]
    {c : ℝ} (hc : 0 < c) {S : Matrix ι ι ℝ} (hS : S.PosSemidef)
    {L : ℝ} (hL : 1 < L) (hdiag : ∀ i, c ≤ Real.sqrt (S i i) ∧ Real.sqrt (S i i) ≤ L)
    {δ : ℝ} (hδ : 0 < δ) (u : ℝ) :
    |(multivariateGaussian 0 S).real
        {y | Finset.univ.sup' Finset.univ_nonempty (fun i ↦ |y i|) ≤ u + δ} -
     (multivariateGaussian 0 S).real
        {y | Finset.univ.sup' Finset.univ_nonempty (fun i ↦ |y i|) ≤ u}| ≤
      gaussianMaxAntiConcConst c * L * δ *
        (1 + Real.sqrt (Real.log (Fintype.card ι)) +
          Real.sqrt |Real.log δ| + Real.sqrt (Real.log L)) := by
  have hcL : c ≤ L := let i₀ := Classical.arbitrary ι; (hdiag i₀).1.trans (hdiag i₀).2
  have hbase := abs_measureReal_sup'_abs_le_sub_le_multivariateGaussian hS hc hcL hdiag hδ u
  have hsqrt_div : Real.sqrt (2 * |Real.log (c / δ)|) ≤
      Real.sqrt 2 * (Real.sqrt |Real.log c| + Real.sqrt |Real.log δ|) := by
    have hlog : |Real.log (c / δ)| ≤ |Real.log c| + |Real.log δ| := by
      rw [Real.log_div hc.ne' hδ.ne']; exact abs_sub _ _
    have hadd : Real.sqrt (|Real.log c| + |Real.log δ|) ≤
        Real.sqrt |Real.log c| + Real.sqrt |Real.log δ| := by
      rw [Real.sqrt_le_left (by positivity)]
      nlinarith [Real.sq_sqrt (abs_nonneg (Real.log c)), Real.sq_sqrt (abs_nonneg (Real.log δ)),
        mul_nonneg (Real.sqrt_nonneg |Real.log c|) (Real.sqrt_nonneg |Real.log δ|)]
    exact (Real.sqrt_le_sqrt (mul_le_mul_of_nonneg_left hlog zero_le_two)).trans
      ((Real.sqrt_mul zero_le_two _).trans_le (by gcongr))
  set R := Real.sqrt (Real.log (Fintype.card ι)) + Real.sqrt |Real.log δ|
  set sL := Real.sqrt (Real.log L)
  set sc := Real.sqrt |Real.log c|
  have hL_pos : 0 < L := zero_lt_one.trans hL
  have hR_nn : 0 ≤ R := by positivity
  have hsL_nn : 0 ≤ sL := by positivity
  have hsc_nn : 0 ≤ sc := by positivity
  have hstep : (4 * δ / c) * (3 + (L / c) *
      (Real.sqrt (2 * Real.log (Fintype.card ι)) + Real.sqrt (2 * |Real.log (c / δ)|))) ≤
      (4 * δ / c) * (3 + (L / c) * (Real.sqrt 2 * (R + sc))) := by
    rw [Real.sqrt_mul zero_le_two]
    refine mul_le_mul_of_nonneg_left (add_le_add_right (mul_le_mul_of_nonneg_left ?_
      (by positivity)) _) (by positivity)
    linarith [hsqrt_div, show Real.sqrt 2 * Real.sqrt (Real.log (Fintype.card ι)) +
      Real.sqrt 2 * (sc + Real.sqrt |Real.log δ|) = Real.sqrt 2 * (R + sc) by dsimp [R]; ring]
  refine (hbase.trans hstep).trans ?_
  rw [gaussianMaxAntiConcConst_def]
  have h12 : (4 * δ / c) * 3 ≤ (12 / c) * L * δ :=
    (show (4 * δ / c) * 3 = (12 / c) * 1 * δ by ring).le.trans (by gcongr)
  linarith [mul_nonneg (by positivity : 0 ≤ (12 / c) * L * δ) (add_nonneg hR_nn hsL_nn),
    mul_nonneg (by positivity : 0 ≤ (4 * Real.sqrt 2 / c ^ 2) * L * δ)
      (by positivity : 0 ≤ 1 + sL),
    mul_nonneg (by positivity : 0 ≤ (4 * Real.sqrt 2 * sc / c ^ 2) * L * δ)
      (add_nonneg hR_nn hsL_nn),
    show (4 * δ / c) * (3 + (L / c) * (Real.sqrt 2 * (R + sc))) =
      (4 * δ / c) * 3 + (4 * Real.sqrt 2 * sc / c ^ 2) * L * δ +
        (4 * Real.sqrt 2 / c ^ 2) * L * δ * R by ring,
    show (12 / c + 4 * Real.sqrt 2 * (1 + sc) / c ^ 2) * L * δ *
        (1 + Real.sqrt (Real.log (Fintype.card ι)) + Real.sqrt |Real.log δ| + sL) =
      (12 / c) * L * δ + (12 / c) * L * δ * (R + sL) +
        (4 * Real.sqrt 2 / c ^ 2) * L * δ * (1 + sL) + (4 * Real.sqrt 2 / c ^ 2) * L * δ * R +
        (4 * Real.sqrt 2 * sc / c ^ 2) * L * δ +
        (4 * Real.sqrt 2 * sc / c ^ 2) * L * δ * (R + sL) by dsimp [R]; ring]

private lemma hasLaw_measureReal_sup'_abs_eq {Ω ι : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    [Fintype ι] [Nonempty ι] {ξ : Ω → EuclideanSpace ℝ ι}
    {ν : Measure (EuclideanSpace ℝ ι)} (hξ : HasLaw ξ ν P) (r : ℝ) :
    P.real {ω | Finset.univ.sup' Finset.univ_nonempty (fun i ↦ |ξ ω i|) ≤ r} =
      ν.real {y | Finset.univ.sup' Finset.univ_nonempty (fun i ↦ |y i|) ≤ r} :=
  hξ.measureReal_eq (measurableSet_sup'_abs_le r)

private lemma hasLaw_integral_smoothMaxTest_eq {Ω ι : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    [Fintype ι] [Nonempty ι] {ξ : Ω → EuclideanSpace ℝ ι}
    {ν : Measure (EuclideanSpace ℝ ι)} (hξ : HasLaw ξ ν P) (τ ψ z : ℝ) :
    ∫ ω, smoothMaxTest τ ψ z (ξ ω) ∂P = ∫ y, smoothMaxTest τ ψ z y ∂ν := by
  rw [← hξ.map_eq, integral_map hξ.aemeasurable
    (contDiff_smoothMaxTest_euclidean τ ψ z).continuous.aestronglyMeasurable]

end PrivateHelpers

/-! ### Part 1: Smooth-Maximum Gaussian Expectation Comparison -/

section SmoothMaxExpectationComparison

/-- **Smooth-maximum Gaussian expectation comparison.** For positive semidefinite covariance
matrices `S₁, S₂ : Matrix ι ι ℝ` with `|S₁ i j - S₂ i j| ≤ Δ` (`0 ≤ Δ`) and `0 < τ`, `0 < ψ`,
`|𝔼_{S₁}[h_{τ, ψ, x}] - 𝔼_{S₂}[h_{τ, ψ, x}]| ≤ smoothMaxBumpDerivBound * Δ * (ψ ^ 2 + ψ * τ)`. -/
theorem abs_integral_smoothMaxTest_sub_multivariateGaussian_le
    {ι : Type*} [Fintype ι] [DecidableEq ι]
    {S₁ S₂ : Matrix ι ι ℝ} (hS₁ : S₁.PosSemidef) (hS₂ : S₂.PosSemidef)
    {Δ : ℝ} (hΔ₀ : 0 ≤ Δ) (hΔ : ∀ i j, |S₁ i j - S₂ i j| ≤ Δ)
    {τ ψ : ℝ} (hτ : 0 < τ) (hψ : 0 < ψ) (x : ℝ) :
    |∫ y, smoothMaxTest τ ψ x y ∂multivariateGaussian 0 S₁ -
      ∫ y, smoothMaxTest τ ψ x y ∂multivariateGaussian 0 S₂| ≤
      smoothMaxBumpDerivBound * Δ * (ψ ^ 2 + ψ * τ) := by
  have hg_pos : 0 < smoothMaxBumpDerivBound := smoothMaxBumpDerivBound_pos
  rcases isEmpty_or_nonempty ι with hι | hι
  · rw [show S₁ = S₂ from Matrix.ext fun i ↦ hι.elim i, sub_self, abs_zero]; positivity
  · have hslep := abs_integral_sub_integral_multivariateGaussian_le hS₁ hS₂ hΔ
      (f := fun y : EuclideanSpace ℝ ι ↦ smoothMaxTest τ ψ x y)
      (M₀ := 1) (M₁ := smoothMaxBumpDerivBound * ψ)
      (M₂' := smoothMaxBumpDerivBound * (ψ ^ 2 + 2 * ψ * τ))
      (M₂ := smoothMaxBumpDerivBound * (ψ ^ 2 + 2 * ψ * τ))
      ((contDiff_smoothMaxTest_euclidean τ ψ x).of_le (by norm_num))
      (fun y ↦ abs_le.mpr ⟨by linarith [(smoothMaxTest_mem_Icc τ ψ x y).1],
        (smoothMaxTest_mem_Icc τ ψ x y).2⟩)
      (norm_fderiv_smoothMaxTest_le hτ hψ x)
      (norm_fderiv_fderiv_smoothMaxTest_le hτ hψ x)
      (sum_abs_partial₂_smoothMaxTest_le hτ hψ x)
    have hquad : (1 / 2 : ℝ) * (ψ ^ 2 + 2 * ψ * τ) ≤ ψ ^ 2 + ψ * τ := by nlinarith [sq_nonneg ψ]
    exact (hslep.trans_eq (by ring)).trans
      (mul_le_mul_of_nonneg_left hquad (mul_nonneg hg_pos.le hΔ₀))

/-- **Uniform `sSup` smooth-maximum Gaussian expectation comparison.** -/
theorem sSup_abs_integral_smoothMaxTest_sub_multivariateGaussian_le
    {ι : Type*} [Fintype ι] [DecidableEq ι]
    {S₁ S₂ : Matrix ι ι ℝ} (hS₁ : S₁.PosSemidef) (hS₂ : S₂.PosSemidef)
    {Δ : ℝ} (hΔ₀ : 0 ≤ Δ) (hΔ : ∀ i j, |S₁ i j - S₂ i j| ≤ Δ)
    {τ ψ : ℝ} (hτ : 0 < τ) (hψ : 0 < ψ) :
    sSup (Set.range fun x : ℝ ↦
      |∫ y, smoothMaxTest τ ψ x y ∂multivariateGaussian 0 S₁ -
        ∫ y, smoothMaxTest τ ψ x y ∂multivariateGaussian 0 S₂|) ≤
      smoothMaxBumpDerivBound * Δ * (ψ ^ 2 + ψ * τ) := by
  refine csSup_le (Set.range_nonempty _) ?_; rintro _ ⟨x, rfl⟩
  exact abs_integral_smoothMaxTest_sub_multivariateGaussian_le hS₁ hS₂ hΔ₀ hΔ hτ hψ x

end SmoothMaxExpectationComparison

/-! ### Part 2: Smooth-Maximum Kolmogorov Reduction -/

section SmoothMaxKolmogorovReduction

variable {Ω ι : Type*} [MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]
  [Fintype ι] [DecidableEq ι] [Nonempty ι]

private lemma abs_measureReal_sup'_abs_sub_le_of_smoothMaxTest_measure
    (ν : Measure (EuclideanSpace ℝ ι)) [IsProbabilityMeasure ν]
    {c : ℝ} (hc : 0 < c) {S : Matrix ι ι ℝ} (hS : S.PosSemidef)
    {L : ℝ} (hL : 1 < L) (hdiag : ∀ i, c ≤ Real.sqrt (S i i) ∧ Real.sqrt (S i i) ≤ L)
    {τ ψ : ℝ} (hτ : 0 < τ) (hψ : 0 < ψ) (x : ℝ) :
    let t := ψ⁻¹ + Real.log (2 * Fintype.card ι) / τ
    let B := gaussianMaxAntiConcConst c * L * t *
      (1 + Real.sqrt (Real.log (Fintype.card ι)) + Real.sqrt |Real.log t| +
        Real.sqrt (Real.log L))
    |ν.real {y | Finset.univ.sup' Finset.univ_nonempty (fun i ↦ |y i|) ≤ x} -
      (multivariateGaussian 0 S).real
        {y | Finset.univ.sup' Finset.univ_nonempty (fun i ↦ |y i|) ≤ x}| ≤
      B + max
        |∫ y, smoothMaxTest τ ψ (x - ψ⁻¹) y ∂ν -
          ∫ y, smoothMaxTest τ ψ (x - ψ⁻¹) y ∂multivariateGaussian 0 S|
        |∫ y, smoothMaxTest τ ψ (x + Real.log (2 * Fintype.card ι) / τ) y ∂ν -
          ∫ y, smoothMaxTest τ ψ (x + Real.log (2 * Fintype.card ι) / τ) y
            ∂multivariateGaussian 0 S| := by
  intro t B
  set μ := multivariateGaussian (0 : EuclideanSpace ℝ ι) S
  set s : ℝ := (Fintype.card ι : ℝ)
  have hs1 : (1 : ℝ) ≤ s := Nat.one_le_cast.mpr Fintype.card_pos
  have ht_pos : 0 < t :=
    add_pos_of_pos_of_nonneg (inv_pos.mpr hψ) (div_nonneg (Real.log_nonneg (by linarith)) hτ.le)
  set z₁ : ℝ := x - ψ⁻¹
  set z₂ : ℝ := x + Real.log (2 * s) / τ
  set E₁ := |∫ y, smoothMaxTest τ ψ z₁ y ∂ν - ∫ y, smoothMaxTest τ ψ z₁ y ∂μ|
  set E₂ := |∫ y, smoothMaxTest τ ψ z₂ y ∂ν - ∫ y, smoothMaxTest τ ψ z₂ y ∂μ|
  rw [abs_sub_le_iff]; constructor
  · have hν_lo : ν.real {y | Finset.univ.sup' Finset.univ_nonempty (fun i ↦ |y i|) ≤ x} ≤
        ∫ y, smoothMaxTest τ ψ z₂ y ∂ν := by
      have hz₂ : z₂ - Real.log (2 * s) / τ = x := by dsimp only [z₂]; ring
      simpa only [s, hz₂] using measureReal_sup'_abs_le_integral_smoothMaxTest ν hτ hψ z₂
    have hμ_hi : ∫ y, smoothMaxTest τ ψ z₂ y ∂μ ≤
        μ.real {y | Finset.univ.sup' Finset.univ_nonempty (fun i ↦ |y i|) ≤ x + t} := by
      have hz₂ : z₂ + ψ⁻¹ = x + t := by dsimp only [z₂, t, s]; ring
      simpa only [hz₂] using integral_smoothMaxTest_le_measureReal_sup'_abs μ hτ hψ z₂
    linarith [(le_abs_self _).trans (gaussian_max_abs_antiConc_bound hc hS hL hdiag ht_pos x),
      (le_abs_self _).trans (le_max_right E₁ E₂)]
  · have hν_hi : ∫ y, smoothMaxTest τ ψ z₁ y ∂ν ≤
        ν.real {y | Finset.univ.sup' Finset.univ_nonempty (fun i ↦ |y i|) ≤ x} := by
      have hz₁ : z₁ + ψ⁻¹ = x := by dsimp only [z₁]; ring
      simpa only [hz₁] using integral_smoothMaxTest_le_measureReal_sup'_abs ν hτ hψ z₁
    have hμ_lo : μ.real {y | Finset.univ.sup' Finset.univ_nonempty (fun i ↦ |y i|) ≤ x - t} ≤
        ∫ y, smoothMaxTest τ ψ z₁ y ∂μ := by
      have hz₁ : z₁ - Real.log (2 * s) / τ = x - t := by dsimp only [z₁, t, s]; ring
      simpa only [s, hz₁] using measureReal_sup'_abs_le_integral_smoothMaxTest μ hτ hψ z₁
    have hanti := gaussian_max_abs_antiConc_bound hc hS hL hdiag ht_pos (x - t)
    rw [sub_add_cancel] at hanti
    have hdiff_h : ∫ y, smoothMaxTest τ ψ z₁ y ∂μ - ∫ y, smoothMaxTest τ ψ z₁ y ∂ν ≤ max E₁ E₂ :=
      (show _ ≤ E₁ by rw [← neg_sub]; exact neg_le_abs _).trans (le_max_left E₁ E₂)
    linarith [(le_abs_self _).trans hanti]

/-- **Smooth-maximum Kolmogorov reduction (pointwise two-shift form).** Bounds
`|P(max_i |Y_i| ≤ x) - P_S(max_i |y_i| ≤ x)|` for any `AEMeasurable` random vector `Y` on `(Ω, P)`
by Gaussian anti-concentration at scale `t = ψ⁻¹ + log (2 |ι|) / τ` plus the maximum of the
`smoothMaxTest τ ψ` expectation discrepancies at `x - ψ⁻¹` and `x + log (2 |ι|) / τ`. -/
theorem abs_kolmogorov_sup'_abs_sub_le_of_smoothMaxTest
    {c : ℝ} (hc : 0 < c) {S : Matrix ι ι ℝ} (hS : S.PosSemidef)
    {L : ℝ} (hL : 1 < L) (hdiag : ∀ i, c ≤ Real.sqrt (S i i) ∧ Real.sqrt (S i i) ≤ L)
    {Y : Ω → EuclideanSpace ℝ ι} (hY : AEMeasurable Y P)
    {τ ψ : ℝ} (hτ : 0 < τ) (hψ : 0 < ψ) (x : ℝ) :
    let t := ψ⁻¹ + Real.log (2 * Fintype.card ι) / τ
    |P.real {ω | Finset.univ.sup' Finset.univ_nonempty (fun i ↦ |Y ω i|) ≤ x} -
      (multivariateGaussian 0 S).real
        {y | Finset.univ.sup' Finset.univ_nonempty (fun i ↦ |y i|) ≤ x}| ≤
      gaussianMaxAntiConcConst c * L * t *
          (1 + Real.sqrt (Real.log (Fintype.card ι)) +
            Real.sqrt |Real.log t| + Real.sqrt (Real.log L)) +
        max
          |∫ ω, smoothMaxTest τ ψ (x - ψ⁻¹) (Y ω) ∂P -
            ∫ y, smoothMaxTest τ ψ (x - ψ⁻¹) y ∂multivariateGaussian 0 S|
          |∫ ω, smoothMaxTest τ ψ (x + Real.log (2 * Fintype.card ι) / τ) (Y ω) ∂P -
            ∫ y, smoothMaxTest τ ψ (x + Real.log (2 * Fintype.card ι) / τ) y
              ∂multivariateGaussian 0 S| := by
  intro t
  have hlaw : HasLaw Y (P.map Y) P := hasLaw_map hY
  have _ : IsProbabilityMeasure (P.map Y) :=
    (Measure.isProbabilityMeasure_map_iff hY).mpr inferInstance
  rw [hasLaw_measureReal_sup'_abs_eq hlaw x,
    hasLaw_integral_smoothMaxTest_eq hlaw τ ψ (x - ψ⁻¹),
    hasLaw_integral_smoothMaxTest_eq hlaw τ ψ (x + Real.log (2 * Fintype.card ι) / τ)]
  exact abs_measureReal_sup'_abs_sub_le_of_smoothMaxTest_measure (P.map Y) hc hS hL hdiag hτ hψ x

/-- **Smooth-maximum Kolmogorov reduction (pointwise `sSup`-test form).** -/
theorem abs_kolmogorov_sup'_abs_sub_le_sSup_of_smoothMaxTest
    {c : ℝ} (hc : 0 < c) {S : Matrix ι ι ℝ} (hS : S.PosSemidef)
    {L : ℝ} (hL : 1 < L) (hdiag : ∀ i, c ≤ Real.sqrt (S i i) ∧ Real.sqrt (S i i) ≤ L)
    {Y : Ω → EuclideanSpace ℝ ι} (hY : AEMeasurable Y P)
    {τ ψ : ℝ} (hτ : 0 < τ) (hψ : 0 < ψ) (x : ℝ) :
    let t := ψ⁻¹ + Real.log (2 * Fintype.card ι) / τ
    |P.real {ω | Finset.univ.sup' Finset.univ_nonempty (fun i ↦ |Y ω i|) ≤ x} -
      (multivariateGaussian 0 S).real
        {y | Finset.univ.sup' Finset.univ_nonempty (fun i ↦ |y i|) ≤ x}| ≤
      gaussianMaxAntiConcConst c * L * t *
          (1 + Real.sqrt (Real.log (Fintype.card ι)) +
            Real.sqrt |Real.log t| + Real.sqrt (Real.log L)) +
        sSup (Set.range fun z : ℝ ↦
          |∫ ω, smoothMaxTest τ ψ z (Y ω) ∂P -
            ∫ y, smoothMaxTest τ ψ z y ∂multivariateGaussian 0 S|) := by
  intro t
  have hlaw : HasLaw Y (P.map Y) P := hasLaw_map hY
  have _ : IsProbabilityMeasure (P.map Y) :=
    (Measure.isProbabilityMeasure_map_iff hY).mpr inferInstance
  have hbdd : BddAbove (Set.range fun z : ℝ ↦
      |∫ ω, smoothMaxTest τ ψ z (Y ω) ∂P -
        ∫ y, smoothMaxTest τ ψ z y ∂multivariateGaussian 0 S|) := by
    simp_rw [hasLaw_integral_smoothMaxTest_eq hlaw τ ψ]
    exact bddAbove_range_abs_integral_smoothMaxTest_sub (P.map Y) (multivariateGaussian 0 S) τ ψ
  refine (abs_kolmogorov_sup'_abs_sub_le_of_smoothMaxTest hc hS hL hdiag hY hτ hψ x).trans ?_
  gcongr
  exact max_le (le_csSup hbdd ⟨x - ψ⁻¹, rfl⟩)
    (le_csSup hbdd ⟨x + Real.log (2 * Fintype.card ι) / τ, rfl⟩)

/-- **Smooth-maximum Kolmogorov reduction (uniform `sSup` form).** -/
theorem sSup_abs_kolmogorov_sup'_abs_sub_le_of_smoothMaxTest
    {c : ℝ} (hc : 0 < c) {S : Matrix ι ι ℝ} (hS : S.PosSemidef)
    {L : ℝ} (hL : 1 < L) (hdiag : ∀ i, c ≤ Real.sqrt (S i i) ∧ Real.sqrt (S i i) ≤ L)
    {Y : Ω → EuclideanSpace ℝ ι} (hY : AEMeasurable Y P)
    {τ ψ : ℝ} (hτ : 0 < τ) (hψ : 0 < ψ) :
    let t := ψ⁻¹ + Real.log (2 * Fintype.card ι) / τ
    sSup (Set.range fun x : ℝ ↦
      |P.real {ω | Finset.univ.sup' Finset.univ_nonempty (fun i ↦ |Y ω i|) ≤ x} -
        (multivariateGaussian 0 S).real
          {y | Finset.univ.sup' Finset.univ_nonempty (fun i ↦ |y i|) ≤ x}|) ≤
      gaussianMaxAntiConcConst c * L * t *
          (1 + Real.sqrt (Real.log (Fintype.card ι)) +
            Real.sqrt |Real.log t| + Real.sqrt (Real.log L)) +
        sSup (Set.range fun z : ℝ ↦
          |∫ ω, smoothMaxTest τ ψ z (Y ω) ∂P -
            ∫ y, smoothMaxTest τ ψ z y ∂multivariateGaussian 0 S|) := by
  intro t; refine csSup_le (Set.range_nonempty _) ?_; rintro _ ⟨x, rfl⟩
  exact abs_kolmogorov_sup'_abs_sub_le_sSup_of_smoothMaxTest hc hS hL hdiag hY hτ hψ x

/-- **Smooth-maximum Kolmogorov reduction (`HasLaw` uniform `sSup` form).** -/
theorem sSup_abs_kolmogorov_sup'_abs_sub_le_of_hasLaw_smoothMaxTest
    {Ω' : Type*} [MeasurableSpace Ω'] {P' : Measure Ω'}
    {c : ℝ} (hc : 0 < c) {S : Matrix ι ι ℝ} (hS : S.PosSemidef)
    {ξ : Ω' → EuclideanSpace ℝ ι} (hξ : HasLaw ξ (multivariateGaussian 0 S) P')
    {L : ℝ} (hL : 1 < L) (hdiag : ∀ i, c ≤ Real.sqrt (S i i) ∧ Real.sqrt (S i i) ≤ L)
    {Y : Ω → EuclideanSpace ℝ ι} (hY : AEMeasurable Y P)
    {τ ψ : ℝ} (hτ : 0 < τ) (hψ : 0 < ψ) :
    let t := ψ⁻¹ + Real.log (2 * Fintype.card ι) / τ
    sSup (Set.range fun x : ℝ ↦
      |P.real {ω | Finset.univ.sup' Finset.univ_nonempty (fun i ↦ |Y ω i|) ≤ x} -
        P'.real {ω' | Finset.univ.sup' Finset.univ_nonempty (fun i ↦ |ξ ω' i|) ≤ x}|) ≤
      gaussianMaxAntiConcConst c * L * t *
          (1 + Real.sqrt (Real.log (Fintype.card ι)) +
            Real.sqrt |Real.log t| + Real.sqrt (Real.log L)) +
        sSup (Set.range fun z : ℝ ↦
          |∫ ω, smoothMaxTest τ ψ z (Y ω) ∂P -
            ∫ ω', smoothMaxTest τ ψ z (ξ ω') ∂P'|) := by
  intro t
  simp_rw [hasLaw_measureReal_sup'_abs_eq hξ, hasLaw_integral_smoothMaxTest_eq hξ τ ψ]
  exact sSup_abs_kolmogorov_sup'_abs_sub_le_of_smoothMaxTest hc hS hL hdiag hY hτ hψ

end SmoothMaxKolmogorovReduction

/-! ### Part 3: Quantitative Gaussian Maximum Comparison Inequality -/

section GaussianMaxComparison

/-- Explicit positive constant `5 * gaussianMaxAntiConcConst c + 64 * smoothMaxBumpDerivBound`
depending only on the variance floor `c > 0` for the Gaussian maximum comparison inequality. -/
def gaussianMaxComparisonConst (c : ℝ) : ℝ :=
  5 * gaussianMaxAntiConcConst c + 64 * smoothMaxBumpDerivBound

/-- Definitional expansion of `ProbabilityTheory.gaussianMaxComparisonConst`. -/
theorem gaussianMaxComparisonConst_def (c : ℝ) :
    gaussianMaxComparisonConst c =
      5 * gaussianMaxAntiConcConst c + 64 * smoothMaxBumpDerivBound := rfl

/-- Positivity of `gaussianMaxComparisonConst c` for `c > 0`. -/
theorem gaussianMaxComparisonConst_pos {c : ℝ} (hc : 0 < c) :
    0 < gaussianMaxComparisonConst c := by
  rw [gaussianMaxComparisonConst_def]
  have h1 := gaussianMaxAntiConcConst_pos hc; have h2 := smoothMaxBumpDerivBound_pos; positivity

private lemma comparison_log_term_bound {L d sA q1 : ℝ}
    (hL_pos : 0 < L) (hd_pos : 0 < d) (hd1 : d < 1)
    (hsA_gt : 1 < sA) (hq1_pos : 0 < q1) (hq1_le : q1 ≤ Real.sqrt sA) :
    L * (d ^ 2 / sA) * Real.sqrt |Real.log (d ^ 2 / sA)| ≤ 3 * L * d / q1 := by
  have hsA_pos : 0 < sA := zero_lt_one.trans hsA_gt
  set t := d ^ 2 / sA
  have ht_pos : 0 < t := div_pos (sq_pos_of_pos hd_pos) hsA_pos
  have ht_lt : t < 1 := (div_lt_one hsA_pos).mpr (by nlinarith)
  have habs : |Real.log t| = Real.log sA + 2 * Real.log d⁻¹ := by
    rw [abs_of_neg (Real.log_neg ht_pos ht_lt), ← Real.log_inv, inv_div,
      Real.log_div hsA_pos.ne' (pow_ne_zero 2 hd_pos.ne'), Real.log_pow, Real.log_inv]; ring
  have hlsA_nn : 0 ≤ Real.log sA := Real.log_nonneg hsA_gt.le
  have hld_nn : 0 ≤ Real.log d⁻¹ := Real.log_nonneg ((one_le_inv₀ hd_pos).mpr hd1.le)
  have hsplit : Real.sqrt |Real.log t| ≤
      Real.sqrt (Real.log sA) + Real.sqrt (2 * Real.log d⁻¹) := by
    rw [habs, Real.sqrt_le_left (by positivity)]
    nlinarith [Real.sq_sqrt hlsA_nn, Real.sq_sqrt (by positivity : 0 ≤ 2 * Real.log d⁻¹),
      mul_nonneg (Real.sqrt_nonneg (Real.log sA)) (Real.sqrt_nonneg (2 * Real.log d⁻¹))]
  have hssA_le : Real.sqrt sA ≤ sA := by rw [Real.sqrt_le_left hsA_pos.le]; nlinarith
  have hpA : t * Real.sqrt (Real.log sA) ≤ d / q1 := by
    have hlsA : Real.sqrt (Real.log sA) ≤ Real.sqrt sA :=
      Real.sqrt_le_sqrt ((Real.log_le_sub_one_of_pos hsA_pos).trans (by linarith))
    have hd2_le : d ^ 2 ≤ d := by nlinarith
    have hssA_pos : 0 < Real.sqrt sA := Real.sqrt_pos.mpr hsA_pos
    calc (d ^ 2 / sA) * Real.sqrt (Real.log sA) ≤ (d / sA) * Real.sqrt sA := by gcongr
      _ = d * Real.sqrt sA / sA := by ring
      _ = d / Real.sqrt sA := by
          conv_lhs => rhs; rw [← Real.sq_sqrt hsA_pos.le]
          rw [sq, mul_div_mul_right _ _ hssA_pos.ne']
      _ ≤ d / q1 := div_le_div_of_nonneg_left hd_pos.le hq1_pos hq1_le
  have hpB : t * Real.sqrt (2 * Real.log d⁻¹) ≤ 2 * d / q1 := by
    have hdinv : 1 ≤ d⁻¹ := (one_le_inv₀ hd_pos).mpr hd1.le
    have hsqd : Real.sqrt (2 * Real.log d⁻¹) ≤ 2 * d⁻¹ := by
      refine (Real.sqrt_le_sqrt ?_).trans_eq (Real.sqrt_sq (by positivity))
      nlinarith [(Real.log_le_sub_one_of_pos (inv_pos.mpr hd_pos)).trans
        (by linarith : d⁻¹ - 1 ≤ d⁻¹)]
    calc (d ^ 2 / sA) * Real.sqrt (2 * Real.log d⁻¹) ≤ (d ^ 2 / sA) * (2 * d⁻¹) := by gcongr
      _ = 2 * d / sA := by field_simp [hd_pos.ne', hsA_pos.ne']
      _ ≤ 2 * d / q1 := div_le_div_of_nonneg_left (by positivity) hq1_pos (hq1_le.trans hssA_le)
  calc L * t * Real.sqrt |Real.log t|
      ≤ L * (t * (Real.sqrt (Real.log sA) + Real.sqrt (2 * Real.log d⁻¹))) := by
        rw [mul_assoc]; exact mul_le_mul_of_nonneg_left
          (mul_le_mul_of_nonneg_left hsplit ht_pos.le) hL_pos.le
    _ = L * (t * Real.sqrt (Real.log sA) + t * Real.sqrt (2 * Real.log d⁻¹)) := by ring
    _ ≤ L * (d / q1 + 2 * d / q1) := mul_le_mul_of_nonneg_left (add_le_add hpA hpB) hL_pos.le
    _ = 3 * L * d / q1 := by ring

private lemma comparison_linear_combine {C₀ g₀ X₁ X₂ X₃ Y₁ Y₂ Y₃ Y₄ : ℝ}
    (hC₀ : 0 ≤ C₀) (hg₀ : 0 ≤ g₀) (hX₁ : 0 ≤ X₁) (hX₂ : 0 ≤ X₂) (hX₃ : 0 ≤ X₃)
    (h1 : Y₁ ≤ 2 * X₂) (h2 : Y₂ ≤ 3 * X₁) (h3 : Y₃ ≤ X₃) (h4 : Y₄ ≤ 64 * X₂) :
    C₀ * (Y₁ + Y₂ + Y₃) + g₀ * Y₄ ≤
      (5 * C₀ + 64 * g₀) * X₁ + (5 * C₀ + 64 * g₀) * X₂ + (5 * C₀ + 64 * g₀) * X₃ := by
  nlinarith

private lemma comparison_balance_core {c L Δ d ℓ A sA q1 r1 : ℝ}
    (hc : 0 < c) (hL : 1 < L) (_hΔ₀ : 0 < Δ) (hℓ : 0 ≤ ℓ)
    (hd_pos : 0 < d) (hd1 : d < 1) (_hd2 : d ^ 2 = Δ ^ ((1 : ℝ) / 3)) (hd6 : d ^ 6 = Δ)
    (hA_def : A = 1 + Real.log 2 + ℓ) (hA_pos : 0 < A)
    (hsA_gt : 1 < sA) (hsA_sq : sA ^ 2 = A)
    (hq1_pos : 0 < q1) (hq1_le : q1 ≤ Real.sqrt sA)
    (hr1_pos : 0 < r1) (hr1_le : r1 ≤ sA)
    (hℓ_sA : Real.sqrt ℓ ≤ sA) :
    let τ := A * sA / d ^ 2
    let t := τ⁻¹ + (Real.log 2 + ℓ) / τ
    gaussianMaxAntiConcConst c * L * t *
        (1 + Real.sqrt ℓ + Real.sqrt |Real.log t| + Real.sqrt (Real.log L)) +
      smoothMaxBumpDerivBound * Δ * (τ ^ 2 + τ * τ) ≤
    gaussianMaxComparisonConst c * L * d / q1 +
      gaussianMaxComparisonConst c * d ^ 2 * (L + ℓ ^ 3) +
      gaussianMaxComparisonConst c * L * Real.sqrt (Real.log L) * d ^ 2 / r1 := by
  intro τ t
  have hsA_pos : 0 < sA := zero_lt_one.trans hsA_gt
  have hL_pos : 0 < L := zero_lt_one.trans hL
  have ht_eq : t = d ^ 2 / sA := by
    dsimp only [t, τ]; field_simp [hA_pos.ne', hsA_pos.ne', hd_pos.ne']; linarith [hA_def]
  have h12 : L * t * (1 + Real.sqrt ℓ) ≤ 2 * (d ^ 2 * (L + ℓ ^ 3)) := by
    have h1 : 1 + Real.sqrt ℓ ≤ 2 * sA := by linarith
    calc L * t * (1 + Real.sqrt ℓ) ≤ L * (d ^ 2 / sA) * (2 * sA) := by rw [ht_eq]; gcongr
      _ = 2 * d ^ 2 * L := by field_simp [hsA_pos.ne']
      _ ≤ 2 * (d ^ 2 * (L + ℓ ^ 3)) := by nlinarith [pow_nonneg hℓ 3, sq_nonneg d]
  have h3 : L * t * Real.sqrt |Real.log t| ≤ 3 * (L * d / q1) := by
    rw [ht_eq]
    exact (comparison_log_term_bound hL_pos hd_pos hd1 hsA_gt hq1_pos hq1_le).trans_eq (by ring)
  have h4 : L * t * Real.sqrt (Real.log L) ≤ L * Real.sqrt (Real.log L) * d ^ 2 / r1 := by
    rw [ht_eq]
    have ht_le : d ^ 2 / sA ≤ d ^ 2 / r1 := div_le_div_of_nonneg_left (sq_nonneg d) hr1_pos hr1_le
    exact (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left ht_le hL_pos.le)
      (Real.sqrt_nonneg _)).trans_eq (by ring)
  have hsm : Δ * (τ ^ 2 + τ * τ) ≤ 64 * (d ^ 2 * (L + ℓ ^ 3)) := by
    have hId : Δ * (τ ^ 2 + τ * τ) = 2 * d ^ 2 * A ^ 3 := by
      rw [← hd6]; dsimp only [τ]; field_simp [hd_pos.ne']; nlinarith [hsA_sq]
    have hlog2 : Real.log 2 ≤ 1 := by
      rw [Real.log_le_iff_le_exp zero_lt_two]; linarith [Real.add_one_le_exp (1 : ℝ)]
    have hc1 : A ^ 3 ≤ 8 * (1 + ℓ) ^ 3 :=
      (pow_le_pow_left₀ hA_pos.le (by linarith : A ≤ 2 * (1 + ℓ)) 3).trans_eq (by ring)
    have hc2 : (1 + ℓ) ^ 3 ≤ 4 * (1 + ℓ ^ 3) := by
      linarith [show 0 ≤ 3 * (ℓ - 1) ^ 2 * (ℓ + 1) by positivity,
        show 4 * (1 + ℓ ^ 3) - (1 + ℓ) ^ 3 = 3 * (ℓ - 1) ^ 2 * (ℓ + 1) by ring]
    rw [hId]; nlinarith [sq_nonneg d]
  have hcomb := comparison_linear_combine
    (gaussianMaxAntiConcConst_pos hc).le smoothMaxBumpDerivBound_pos.le
    (div_nonneg (mul_nonneg hL_pos.le hd_pos.le) hq1_pos.le)
    (mul_nonneg (sq_nonneg d) (add_nonneg hL_pos.le (pow_nonneg hℓ 3)))
    (div_nonneg (mul_nonneg (mul_nonneg hL_pos.le (Real.sqrt_nonneg _)) (sq_nonneg d)) hr1_pos.le)
    h12 h3 h4 hsm
  rw [gaussianMaxComparisonConst_def]
  refine (le_of_eq ?_).trans (hcomb.trans_eq (by ring))
  ring

private lemma comparison_balance_bound {c L Δ ℓ : ℝ} (hc : 0 < c) (hL : 1 < L)
    (hΔ₀ : 0 < Δ) (hΔ₁ : Δ < 1) (hℓ : 0 ≤ ℓ) :
    ∃ τ > 0,
      let t := τ⁻¹ + (Real.log 2 + ℓ) / τ
      gaussianMaxAntiConcConst c * L * t *
          (1 + Real.sqrt ℓ + Real.sqrt |Real.log t| + Real.sqrt (Real.log L)) +
        smoothMaxBumpDerivBound * Δ * (τ ^ 2 + τ * τ) ≤
      gaussianMaxComparisonConst c * L * Δ ^ ((1 : ℝ) / 6) / (1 + ℓ) ^ ((1 : ℝ) / 4) +
        gaussianMaxComparisonConst c * Δ ^ ((1 : ℝ) / 3) * (L + ℓ ^ 3) +
        gaussianMaxComparisonConst c * L * Real.sqrt (Real.log L) * Δ ^ ((1 : ℝ) / 3) /
          (1 + ℓ) ^ ((1 : ℝ) / 2) := by
  have hd_pos : 0 < Δ ^ ((1 : ℝ) / 6) := Real.rpow_pos_of_pos hΔ₀ _
  have hd1 : Δ ^ ((1 : ℝ) / 6) < 1 := Real.rpow_lt_one hΔ₀.le hΔ₁ (by norm_num)
  have hd2 : (Δ ^ ((1 : ℝ) / 6)) ^ 2 = Δ ^ ((1 : ℝ) / 3) := by
    rw [← Real.rpow_natCast, ← Real.rpow_mul hΔ₀.le]; norm_num
  have hd6 : (Δ ^ ((1 : ℝ) / 6)) ^ 6 = Δ := by
    rw [← Real.rpow_natCast, ← Real.rpow_mul hΔ₀.le]; norm_num
  have hlog2 : 0 < Real.log 2 := Real.log_pos one_lt_two
  have hA_gt : 1 < 1 + Real.log 2 + ℓ := by linarith
  have hA_pos : 0 < 1 + Real.log 2 + ℓ := zero_lt_one.trans hA_gt
  have hsA_gt : 1 < Real.sqrt (1 + Real.log 2 + ℓ) := by
    calc (1 : ℝ) = Real.sqrt 1 := Real.sqrt_one.symm
      _ < Real.sqrt (1 + Real.log 2 + ℓ) := Real.sqrt_lt_sqrt zero_le_one hA_gt
  have h1ℓ : 0 < 1 + ℓ := by linarith
  have hr1_le : (1 + ℓ) ^ ((1 : ℝ) / 2) ≤ Real.sqrt (1 + Real.log 2 + ℓ) := by
    rw [← Real.sqrt_eq_rpow]; exact Real.sqrt_le_sqrt (by linarith)
  have hq1_le : (1 + ℓ) ^ ((1 : ℝ) / 4) ≤ Real.sqrt (Real.sqrt (1 + Real.log 2 + ℓ)) := by
    rw [show (1 + ℓ) ^ ((1 : ℝ) / 4) = Real.sqrt ((1 + ℓ) ^ ((1 : ℝ) / 2)) by
      rw [Real.sqrt_eq_rpow, ← Real.rpow_mul h1ℓ.le]; norm_num]
    exact Real.sqrt_le_sqrt hr1_le
  refine ⟨(1 + Real.log 2 + ℓ) * Real.sqrt (1 + Real.log 2 + ℓ) / (Δ ^ ((1 : ℝ) / 6)) ^ 2,
    by positivity, ?_⟩
  have hcore := comparison_balance_core hc hL hΔ₀ hℓ hd_pos hd1 hd2 hd6 rfl hA_pos hsA_gt
    (Real.sq_sqrt hA_pos.le) (Real.rpow_pos_of_pos h1ℓ _) hq1_le (Real.rpow_pos_of_pos h1ℓ _) hr1_le
    (Real.sqrt_le_sqrt (by linarith))
  dsimp only at hcore ⊢
  simpa only [hd2] using hcore

/-- **Explicit-constant Gaussian maximum comparison inequality.** Bounds the absolute-maximum CDF
discrepancy between `multivariateGaussian 0 S₁` and `multivariateGaussian 0 S₂` with explicit
constant `gaussianMaxComparisonConst c`. -/
theorem abs_measureReal_sup'_abs_sub_multivariateGaussian_le
    {ι : Type*} [Fintype ι] [DecidableEq ι] [Nonempty ι]
    {c : ℝ} (hc : 0 < c) {S₁ S₂ : Matrix ι ι ℝ} (hS₁ : S₁.PosSemidef) (hS₂ : S₂.PosSemidef)
    {L : ℝ} (hL : 1 < L) (hdiag : ∀ i, c ≤ Real.sqrt (S₁ i i) ∧ Real.sqrt (S₁ i i) ≤ L)
    {Δ : ℝ} (hΔ₀ : 0 ≤ Δ) (hΔ₁ : Δ < 1) (hΔ : ∀ i j, |S₁ i j - S₂ i j| ≤ Δ) (x : ℝ) :
    |(multivariateGaussian 0 S₁).real
        {y | Finset.univ.sup' Finset.univ_nonempty (fun i ↦ |y i|) ≤ x} -
     (multivariateGaussian 0 S₂).real
        {y | Finset.univ.sup' Finset.univ_nonempty (fun i ↦ |y i|) ≤ x}| ≤
      gaussianMaxComparisonConst c * L * Δ ^ ((1 : ℝ) / 6) /
          (1 + Real.log (Fintype.card ι)) ^ ((1 : ℝ) / 4) +
        gaussianMaxComparisonConst c * Δ ^ ((1 : ℝ) / 3) *
          (L + (Real.log (Fintype.card ι)) ^ 3) +
        gaussianMaxComparisonConst c * L * Real.sqrt (Real.log L) * Δ ^ ((1 : ℝ) / 3) /
          (1 + Real.log (Fintype.card ι)) ^ ((1 : ℝ) / 2) := by
  have hs1 : (1 : ℝ) ≤ (Fintype.card ι : ℝ) := Nat.one_le_cast.mpr Fintype.card_pos
  have hℓ_nn : 0 ≤ Real.log (Fintype.card ι) := Real.log_nonneg hs1
  have hL_pos : 0 < L := zero_lt_one.trans hL
  have hC_pos : 0 < gaussianMaxComparisonConst c := gaussianMaxComparisonConst_pos hc
  by_cases hΔ_zero : Δ = 0
  · subst hΔ_zero
    rw [show S₁ = S₂ from Matrix.ext fun i j ↦ by linarith [abs_le.mp (hΔ i j)], sub_self, abs_zero]
    positivity
  · obtain ⟨τ, hτ_pos, hbal⟩ :=
      comparison_balance_bound hc hL (lt_of_le_of_ne hΔ₀ (Ne.symm hΔ_zero)) hΔ₁ hℓ_nn
    rw [abs_sub_comm]
    have h1 := abs_kolmogorov_sup'_abs_sub_le_sSup_of_smoothMaxTest
      (P := multivariateGaussian 0 S₂) (Y := id) hc hS₁ hL hdiag aemeasurable_id hτ_pos hτ_pos x
    have h2 : sSup (Set.range fun z : ℝ ↦
        |∫ y, smoothMaxTest τ τ z y ∂multivariateGaussian 0 S₂ -
          ∫ y, smoothMaxTest τ τ z y ∂multivariateGaussian 0 S₁|) ≤
        smoothMaxBumpDerivBound * Δ * (τ ^ 2 + τ * τ) := by
      simp_rw [abs_sub_comm (∫ y, smoothMaxTest τ τ _ y ∂multivariateGaussian 0 S₂)]
      exact sSup_abs_integral_smoothMaxTest_sub_multivariateGaussian_le
        hS₁ hS₂ hΔ₀ hΔ hτ_pos hτ_pos
    have hlog2s : Real.log (2 * Fintype.card ι) = Real.log 2 + Real.log (Fintype.card ι) :=
      Real.log_mul two_ne_zero (zero_lt_one.trans_le hs1).ne'
    have hstep := h1.trans (add_le_add_right h2 _)
    dsimp only [id_eq] at hstep; rw [hlog2s] at hstep; exact hstep.trans hbal

/-- **Gaussian maximum comparison inequality (pointwise form).** For every variance floor `c > 0`,
there exists `C > 0` independent of `ι, S₁, S₂, L, Δ, x` bounding the absolute-maximum CDF
discrepancy whenever `S₁, S₂` are positive semidefinite, `c ≤ √(S₁ i i) ≤ L` (`L > 1`), and
`|S₁ i j - S₂ i j| ≤ Δ` (`0 ≤ Δ < 1`). -/
theorem exists_gaussian_max_abs_comparison {c : ℝ} (hc : 0 < c) :
    ∃ C > 0, ∀ {ι : Type*} [Fintype ι] [DecidableEq ι] [Nonempty ι]
      {S₁ S₂ : Matrix ι ι ℝ}, S₁.PosSemidef → S₂.PosSemidef →
      ∀ {L : ℝ}, 1 < L → (∀ i, c ≤ Real.sqrt (S₁ i i) ∧ Real.sqrt (S₁ i i) ≤ L) →
      ∀ {Δ : ℝ}, 0 ≤ Δ → Δ < 1 → (∀ i j, |S₁ i j - S₂ i j| ≤ Δ) → ∀ x : ℝ,
      |(multivariateGaussian 0 S₁).real
          {y | Finset.univ.sup' Finset.univ_nonempty (fun i ↦ |y i|) ≤ x} -
       (multivariateGaussian 0 S₂).real
          {y | Finset.univ.sup' Finset.univ_nonempty (fun i ↦ |y i|) ≤ x}| ≤
        C * L * Δ ^ ((1 : ℝ) / 6) / (1 + Real.log (Fintype.card ι)) ^ ((1 : ℝ) / 4) +
          C * Δ ^ ((1 : ℝ) / 3) * (L + (Real.log (Fintype.card ι)) ^ 3) +
          C * L * Real.sqrt (Real.log L) * Δ ^ ((1 : ℝ) / 3) /
            (1 + Real.log (Fintype.card ι)) ^ ((1 : ℝ) / 2) :=
  ⟨gaussianMaxComparisonConst c, gaussianMaxComparisonConst_pos hc,
    fun hS₁ hS₂ _ hL hdiag _ hΔ₀ hΔ₁ hΔ x ↦
      abs_measureReal_sup'_abs_sub_multivariateGaussian_le hc hS₁ hS₂ hL hdiag hΔ₀ hΔ₁ hΔ x⟩

/-- **Gaussian maximum comparison inequality (`sSup` form).** -/
theorem exists_sSup_gaussian_max_abs_comparison {c : ℝ} (hc : 0 < c) :
    ∃ C > 0, ∀ {ι : Type*} [Fintype ι] [DecidableEq ι] [Nonempty ι]
      {S₁ S₂ : Matrix ι ι ℝ}, S₁.PosSemidef → S₂.PosSemidef →
      ∀ {L : ℝ}, 1 < L → (∀ i, c ≤ Real.sqrt (S₁ i i) ∧ Real.sqrt (S₁ i i) ≤ L) →
      ∀ {Δ : ℝ}, 0 ≤ Δ → Δ < 1 → (∀ i j, |S₁ i j - S₂ i j| ≤ Δ) →
      sSup (Set.range fun x : ℝ ↦
        |(multivariateGaussian 0 S₁).real
            {y | Finset.univ.sup' Finset.univ_nonempty (fun i ↦ |y i|) ≤ x} -
         (multivariateGaussian 0 S₂).real
            {y | Finset.univ.sup' Finset.univ_nonempty (fun i ↦ |y i|) ≤ x}|) ≤
        C * L * Δ ^ ((1 : ℝ) / 6) / (1 + Real.log (Fintype.card ι)) ^ ((1 : ℝ) / 4) +
          C * Δ ^ ((1 : ℝ) / 3) * (L + (Real.log (Fintype.card ι)) ^ 3) +
          C * L * Real.sqrt (Real.log L) * Δ ^ ((1 : ℝ) / 3) /
            (1 + Real.log (Fintype.card ι)) ^ ((1 : ℝ) / 2) := by
  refine ⟨gaussianMaxComparisonConst c, gaussianMaxComparisonConst_pos hc, ?_⟩
  intro ι _ _ _ S₁ S₂ hS₁ hS₂ L hL hdiag Δ hΔ₀ hΔ₁ hΔ
  refine csSup_le (Set.range_nonempty _) ?_; rintro _ ⟨x, rfl⟩
  exact abs_measureReal_sup'_abs_sub_multivariateGaussian_le hc hS₁ hS₂ hL hdiag hΔ₀ hΔ₁ hΔ x

/-- **Gaussian maximum comparison inequality (`HasLaw` pointwise form).** -/
theorem exists_hasLaw_gaussian_max_abs_comparison {c : ℝ} (hc : 0 < c) :
    ∃ C > 0, ∀ {Ω₁ Ω₂ ι : Type*} [MeasurableSpace Ω₁] [MeasurableSpace Ω₂]
      {P₁ : Measure Ω₁} {P₂ : Measure Ω₂} [Fintype ι] [DecidableEq ι] [Nonempty ι]
      {ξ₁ : Ω₁ → EuclideanSpace ℝ ι} {ξ₂ : Ω₂ → EuclideanSpace ℝ ι} {S₁ S₂ : Matrix ι ι ℝ},
      S₁.PosSemidef → S₂.PosSemidef →
      HasLaw ξ₁ (multivariateGaussian 0 S₁) P₁ → HasLaw ξ₂ (multivariateGaussian 0 S₂) P₂ →
      ∀ {L : ℝ}, 1 < L → (∀ i, c ≤ Real.sqrt (S₁ i i) ∧ Real.sqrt (S₁ i i) ≤ L) →
      ∀ {Δ : ℝ}, 0 ≤ Δ → Δ < 1 → (∀ i j, |S₁ i j - S₂ i j| ≤ Δ) → ∀ x : ℝ,
      |P₁.real {ω₁ | Finset.univ.sup' Finset.univ_nonempty (fun i ↦ |ξ₁ ω₁ i|) ≤ x} -
       P₂.real {ω₂ | Finset.univ.sup' Finset.univ_nonempty (fun i ↦ |ξ₂ ω₂ i|) ≤ x}| ≤
        C * L * Δ ^ ((1 : ℝ) / 6) / (1 + Real.log (Fintype.card ι)) ^ ((1 : ℝ) / 4) +
          C * Δ ^ ((1 : ℝ) / 3) * (L + (Real.log (Fintype.card ι)) ^ 3) +
          C * L * Real.sqrt (Real.log L) * Δ ^ ((1 : ℝ) / 3) /
            (1 + Real.log (Fintype.card ι)) ^ ((1 : ℝ) / 2) := by
  refine ⟨gaussianMaxComparisonConst c, gaussianMaxComparisonConst_pos hc, ?_⟩
  intro Ω₁ Ω₂ ι _ _ P₁ P₂ _ _ _ ξ₁ ξ₂ S₁ S₂ hS₁ hS₂ hξ₁ hξ₂ L hL hdiag Δ hΔ₀ hΔ₁ hΔ x
  rw [hasLaw_measureReal_sup'_abs_eq hξ₁ x, hasLaw_measureReal_sup'_abs_eq hξ₂ x]
  exact abs_measureReal_sup'_abs_sub_multivariateGaussian_le hc hS₁ hS₂ hL hdiag hΔ₀ hΔ₁ hΔ x

/-- **Gaussian maximum comparison inequality (`HasLaw` `sSup` form).** -/
theorem exists_hasLaw_sSup_gaussian_max_abs_comparison {c : ℝ} (hc : 0 < c) :
    ∃ C > 0, ∀ {Ω₁ Ω₂ ι : Type*} [MeasurableSpace Ω₁] [MeasurableSpace Ω₂]
      {P₁ : Measure Ω₁} {P₂ : Measure Ω₂} [Fintype ι] [DecidableEq ι] [Nonempty ι]
      {ξ₁ : Ω₁ → EuclideanSpace ℝ ι} {ξ₂ : Ω₂ → EuclideanSpace ℝ ι} {S₁ S₂ : Matrix ι ι ℝ},
      S₁.PosSemidef → S₂.PosSemidef →
      HasLaw ξ₁ (multivariateGaussian 0 S₁) P₁ → HasLaw ξ₂ (multivariateGaussian 0 S₂) P₂ →
      ∀ {L : ℝ}, 1 < L → (∀ i, c ≤ Real.sqrt (S₁ i i) ∧ Real.sqrt (S₁ i i) ≤ L) →
      ∀ {Δ : ℝ}, 0 ≤ Δ → Δ < 1 → (∀ i j, |S₁ i j - S₂ i j| ≤ Δ) →
      sSup (Set.range fun x : ℝ ↦
        |P₁.real {ω₁ | Finset.univ.sup' Finset.univ_nonempty (fun i ↦ |ξ₁ ω₁ i|) ≤ x} -
         P₂.real {ω₂ | Finset.univ.sup' Finset.univ_nonempty (fun i ↦ |ξ₂ ω₂ i|) ≤ x}|) ≤
        C * L * Δ ^ ((1 : ℝ) / 6) / (1 + Real.log (Fintype.card ι)) ^ ((1 : ℝ) / 4) +
          C * Δ ^ ((1 : ℝ) / 3) * (L + (Real.log (Fintype.card ι)) ^ 3) +
          C * L * Real.sqrt (Real.log L) * Δ ^ ((1 : ℝ) / 3) /
            (1 + Real.log (Fintype.card ι)) ^ ((1 : ℝ) / 2) := by
  refine ⟨gaussianMaxComparisonConst c, gaussianMaxComparisonConst_pos hc, ?_⟩
  intro Ω₁ Ω₂ ι _ _ P₁ P₂ _ _ _ ξ₁ ξ₂ S₁ S₂ hS₁ hS₂ hξ₁ hξ₂ L hL hdiag Δ hΔ₀ hΔ₁ hΔ
  refine csSup_le (Set.range_nonempty _) ?_; rintro _ ⟨x, rfl⟩; dsimp only
  rw [hasLaw_measureReal_sup'_abs_eq hξ₁ x, hasLaw_measureReal_sup'_abs_eq hξ₂ x]
  exact abs_measureReal_sup'_abs_sub_multivariateGaussian_le hc hS₁ hS₂ hL hdiag hΔ₀ hΔ₁ hΔ x

end GaussianMaxComparison

/-! ### Nontrivial Witnesses on `EuclideanSpace ℝ (Fin 2)` -/

section Witnesses

/-- **Nontrivial positive witness on `EuclideanSpace ℝ (Fin 2)`.** Comparing `N(0, I₂)` against
`N(0, (3 / 2) I₂)` realizes `abs_integral_smoothMaxTest_sub_multivariateGaussian_le` and
`abs_measureReal_sup'_abs_sub_multivariateGaussian_le` at `c = 1`, `L = 2`, and `Δ = 1 / 2`. -/
theorem fin_two_gaussian_max_comparison_witness (x : ℝ) :
    let S₁ : Matrix (Fin 2) (Fin 2) ℝ := 1
    let S₂ : Matrix (Fin 2) (Fin 2) ℝ := ((3 : ℝ) / 2) • 1
    (|∫ y, smoothMaxTest 1 1 x y ∂multivariateGaussian 0 S₁ -
        ∫ y, smoothMaxTest 1 1 x y ∂multivariateGaussian 0 S₂| ≤ smoothMaxBumpDerivBound) ∧
      (|(multivariateGaussian 0 S₁).real
            {y | Finset.univ.sup' Finset.univ_nonempty (fun i ↦ |y i|) ≤ x} -
         (multivariateGaussian 0 S₂).real
            {y | Finset.univ.sup' Finset.univ_nonempty (fun i ↦ |y i|) ≤ x}| ≤
        gaussianMaxComparisonConst 1 * 2 * ((1 : ℝ) / 2) ^ ((1 : ℝ) / 6) /
            (1 + Real.log 2) ^ ((1 : ℝ) / 4) +
          gaussianMaxComparisonConst 1 * ((1 : ℝ) / 2) ^ ((1 : ℝ) / 3) * (2 + (Real.log 2) ^ 3) +
          gaussianMaxComparisonConst 1 * 2 * Real.sqrt (Real.log 2) *
            ((1 : ℝ) / 2) ^ ((1 : ℝ) / 3) / (1 + Real.log 2) ^ ((1 : ℝ) / 2)) := by
  intro S₁ S₂
  have hS₁ : S₁.PosSemidef := Matrix.PosSemidef.one
  have hS₂ : S₂.PosSemidef := Matrix.PosSemidef.one.smul (by norm_num : (0 : ℝ) ≤ 3 / 2)
  have hΔ : ∀ i j : Fin 2, |S₁ i j - S₂ i j| ≤ 1 / 2 := fun i j ↦ by
    by_cases hij : i = j <;> simp [S₁, S₂, hij]; norm_num
  refine ⟨(abs_integral_smoothMaxTest_sub_multivariateGaussian_le hS₁ hS₂
    (by norm_num : (0 : ℝ) ≤ 1 / 2) hΔ zero_lt_one zero_lt_one x).trans_eq (by ring), ?_⟩
  simpa using abs_measureReal_sup'_abs_sub_multivariateGaussian_le (c := 1) zero_lt_one
    hS₁ hS₂ one_lt_two (fun i ↦ by simp [S₁])
    (by norm_num : (0 : ℝ) ≤ 1 / 2) (by norm_num : (1 / 2 : ℝ) < 1) hΔ x

/-- **Variance-floor sharpness witness on `EuclideanSpace ℝ (Fin 2)`.** Dropping `c > 0` on `S₁`
allows `S₁ = 0` and `S₂ = Δ • I₂` (`0 < Δ`), which satisfy `|S₁ i j - S₂ i j| ≤ Δ` yet achieve unit
Kolmogorov discrepancy `1` at `x = 0`, refuting any `o(1)` bound as `Δ → 0⁺`. -/
theorem fin_two_zero_cov_max_comparison_fails {Δ : ℝ} (hΔ : 0 < Δ) :
    |(multivariateGaussian 0 (0 : Matrix (Fin 2) (Fin 2) ℝ)).real
        {y | Finset.univ.sup' Finset.univ_nonempty (fun i ↦ |y i|) ≤ 0} -
     (multivariateGaussian 0 (Δ • (1 : Matrix (Fin 2) (Fin 2) ℝ))).real
        {y | Finset.univ.sup' Finset.univ_nonempty (fun i ↦ |y i|) ≤ 0}| = 1 := by
  set S₂ : Matrix (Fin 2) (Fin 2) ℝ := Δ • 1
  have hS₂_psd : S₂.PosSemidef := Matrix.PosSemidef.one.smul hΔ.le
  have hfirst : (multivariateGaussian 0 (0 : Matrix (Fin 2) (Fin 2) ℝ)).real
      {y | Finset.univ.sup' Finset.univ_nonempty (fun i ↦ |y i|) ≤ 0} = 1 := by
    rw [TauCeti.Probability.multivariateGaussian_zero_right, Measure.real_def,
      Measure.dirac_apply' _ (measurableSet_sup'_abs_le 0),
      Set.indicator_of_mem (show (0 : EuclideanSpace ℝ (Fin 2)) ∈ _ by simp)]
    norm_num
  have hsecond : (multivariateGaussian 0 S₂).real
      {y | Finset.univ.sup' Finset.univ_nonempty (fun i ↦ |y i|) ≤ 0} = 0 := by
    have hmp := measurePreserving_eval_multivariateGaussian (μ := 0) hS₂_psd (i := (0 : Fin 2))
    have hv : (S₂ 0 0).toNNReal ≠ 0 := by
      intro h; have hc := congrArg (fun a : ℝ≥0 ↦ (a : ℝ)) h
      simp [S₂, Real.coe_toNNReal _ hΔ.le] at hc; linarith
    have hnull : multivariateGaussian 0 S₂ {y : EuclideanSpace ℝ (Fin 2) | y 0 = 0} = 0 := by
      change multivariateGaussian 0 S₂ ((fun y : EuclideanSpace ℝ (Fin 2) ↦ y 0) ⁻¹' {0}) = 0
      rw [hmp.measure_preimage (measurableSet_singleton (0 : ℝ)).nullMeasurableSet,
        PiLp.zero_apply, gaussianReal_of_var_ne_zero 0 hv,
        withDensity_apply _ (measurableSet_singleton (0 : ℝ))]
      simp
    have hsub : {y : EuclideanSpace ℝ (Fin 2) |
        Finset.univ.sup' Finset.univ_nonempty (fun i ↦ |y i|) ≤ 0} ⊆
        {y : EuclideanSpace ℝ (Fin 2) | y 0 = 0} := fun y hy ↦
      abs_nonpos_iff.mp ((Finset.le_sup' (fun i : Fin 2 ↦ |y i|) (Finset.mem_univ 0)).trans hy)
    rw [Measure.real_def, measure_mono_null hsub hnull, ENNReal.toReal_zero]
  rw [hfirst, hsecond]; norm_num

end Witnesses

end ProbabilityTheory

end
