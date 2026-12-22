module

public import PaperLib.Probability.RandomMatrixUniversality.EdgeSwapFubini

import Mathlib.MeasureTheory.Integral.Prod

/-!
# Single-Step Coordinate Swap Estimates for Edge Green-Function Comparison

This module converts the deterministic Taylor bounds (`EdgeSwapBounds`, `EdgeLindeberg`) and the
probabilistic Fubini decoupling and good-rest bounds (`EdgeSwapFubini`) into ready-to-telescope
single-step integral comparison bounds for generalized Wigner ensembles satisfying
`EdgeEnsembleHyp`:

1. **Block-resolvent stability, elementary moment/Markov helpers, and integrability**:
   - `l2_opNorm_blockResolvent_sub_blockResolvent_le`: `‖M_{B₁}(z) - M_{B₂}(z)‖ ≤ 2 * ‖B₁ - B₂‖`.
   - `half_le_measureReal_abs_le_of_second_moment` and
     `half_le_prod_measureReal_abs_le_of_second_moment`: Chebyshev witness-radius bounds.
   - `integral_sqrt_sq_add_sq_cube_le` and `integral_sq_add_sq_sq_le`: 3rd/4th-moment bounds
     on `√(s² + t²)`.
   - `continuous_and_integrable_edgeCutoff_smoothedCount`: continuity and integrability of the
     smoothed edge count functional.
2. **Order-2 bivariate Taylor bound and resolvent witness transfer**:
   - `abs_taylor2_complexElementary_le`: order-2 Taylor bound for `complexElementary a b s t`.
   - `resolvent_bounds_of_witness1` and `resolvent_bounds_of_witness2`: transfer local-law bounds
     from a witness `g_w ∈ Ω` to `E.mat (update g (a, a) 0)` or `E.mat (zeroPair g a b)`.
3. **Single-step diagonal swap bound**:
   - `abs_integral_singleDiagSwap_le`: order-2 diagonal coordinate swap (for both non-block and
     block diagonal entries).
-/

noncomputable section

open Complex Finset Filter MeasureTheory ProbabilityTheory Set TauCeti.Probability
open PaperLib.Probability.RandomMatrix
open scoped BigOperators ComplexConjugate ContDiff ENNReal Matrix Matrix.Norms.L2Operator NNReal
  Topology

namespace ProbabilityTheory

public section

/-! ### Section 1: Block-Resolvent Stability, Moment Helpers, and Integrability -/

/-- Entrywise bound `‖M x y‖ ≤ ‖M‖` in the `L²` operator norm. -/
theorem norm_entry_le_l2_opNorm {m : Type*} [Fintype m] [DecidableEq m]
    (M : Matrix m m ℂ) (x y : m) : ‖M x y‖ ≤ ‖M‖ := by
  let ex : EuclideanSpace ℂ m := WithLp.toLp 2 (Pi.single x (1 : ℂ))
  let ey : EuclideanSpace ℂ m := WithLp.toLp 2 (Pi.single y (1 : ℂ))
  have hinner : M x y = @inner ℂ _ _ ex (Matrix.toEuclideanCLM (n := m) (𝕜 := ℂ) M ey) := by
    rw [EuclideanSpace.inner_eq_star_dotProduct]
    simp [ex, ey, dotProduct, Matrix.mulVec, Pi.single_apply]
  have hcs : ‖M x y‖ ≤ ‖ex‖ * ‖Matrix.toEuclideanCLM (n := m) (𝕜 := ℂ) M ey‖ := by
    rw [hinner]; exact norm_inner_le_norm ex _
  have h1 := (Matrix.toEuclideanCLM (n := m) (𝕜 := ℂ) M).le_opNorm ey
  rw [Matrix.l2_opNorm_toEuclideanCLM] at h1
  have hex : ‖ex‖ = 1 := by
    rw [← Real.sqrt_sq (norm_nonneg ex), EuclideanSpace.norm_sq_eq]
    simp [ex, Pi.single_apply, apply_ite norm]
  have hey : ‖ey‖ = 1 := by
    rw [← Real.sqrt_sq (norm_nonneg ey), EuclideanSpace.norm_sq_eq]
    simp [ey, Pi.single_apply, apply_ite norm]
  calc ‖M x y‖ ≤ ‖ex‖ * (‖M‖ * ‖ey‖) := hcs.trans (mul_le_mul_of_nonneg_left h1 (norm_nonneg ex))
    _ = ‖M‖ := by rw [hex, hey]; ring

/-- Chebyshev witness-radius lower bound for a single coordinate measure `μ`. -/
theorem half_le_measureReal_abs_le_of_second_moment {μ : Measure ℝ} [IsProbabilityMeasure μ]
    {v r₀ M : ℝ} (hr₀ : 0 < r₀) (hM : ∀ᵐ x ∂μ, |x| ≤ M)
    (hvar : ∫ x, x ^ 2 ∂μ ≤ v) (hvr : 2 * v ≤ r₀ ^ 2) :
    1 / 2 ≤ μ.real {x : ℝ | |x| ≤ r₀} := by
  have hint : Integrable (fun x : ℝ ↦ x ^ 2) μ :=
    Integrable.of_bound (continuous_pow 2).aestronglyMeasurable (M ^ 2)
      (by filter_upwards [hM] with x hx
          rw [Real.norm_eq_abs, abs_of_nonneg (sq_nonneg x), ← sq_abs]
          exact pow_le_pow_left₀ (abs_nonneg x) hx 2)
  have hmeas : MeasurableSet {x : ℝ | r₀ < |x|} :=
    measurableSet_lt measurable_const continuous_abs.measurable
  have hind : ∀ x : ℝ, {x : ℝ | r₀ < |x|}.indicator (fun _ ↦ r₀ ^ 2) x ≤ x ^ 2 := fun x ↦ by
    by_cases hx : r₀ < |x|
    · rw [Set.indicator_of_mem hx, ← sq_abs x]
      exact pow_le_pow_left₀ hr₀.le hx.le 2
    · rw [Set.indicator_of_notMem hx]; exact sq_nonneg x
  have hmarkov : r₀ ^ 2 * μ.real {x : ℝ | r₀ < |x|} ≤ v := by
    have h1 := integral_mono (integrable_const (r₀ ^ 2) |>.indicator hmeas) hint hind
    rw [integral_indicator_const _ hmeas, smul_eq_mul, mul_comm] at h1
    exact h1.trans hvar
  have hgt : μ.real {x : ℝ | r₀ < |x|} ≤ 1 / 2 := by
    nlinarith [sq_pos_of_pos hr₀]
  have hcompl : {x : ℝ | |x| ≤ r₀} = {x : ℝ | r₀ < |x|}ᶜ := by
    ext x; simp [not_lt]
  rw [hcompl, probReal_compl_eq_one_sub hmeas]
  linarith

/-- Chebyshev witness-radius lower bound for a product measure `μ₁.prod μ₂`. -/
theorem half_le_prod_measureReal_abs_le_of_second_moment {μ₁ μ₂ : Measure ℝ}
    [IsProbabilityMeasure μ₁] [IsProbabilityMeasure μ₂]
    {v r₀ M : ℝ} (hr₀ : 0 < r₀)
    (hM1 : ∀ᵐ x ∂μ₁, |x| ≤ M) (hM2 : ∀ᵐ y ∂μ₂, |y| ≤ M)
    (hvar1 : ∫ x, x ^ 2 ∂μ₁ ≤ v) (hvar2 : ∫ y, y ^ 2 ∂μ₂ ≤ v) (hvr : 8 * v ≤ r₀ ^ 2) :
    1 / 2 ≤ (μ₁.prod μ₂).real {w : ℝ × ℝ | |w.1| ≤ r₀ ∧ |w.2| ≤ r₀} := by
  have htail (μ : Measure ℝ) [IsProbabilityMeasure μ]
      (hM : ∀ᵐ x ∂μ, |x| ≤ M) (hvar : ∫ x, x ^ 2 ∂μ ≤ v) :
      3 / 4 ≤ μ.real {x : ℝ | |x| ≤ r₀} := by
    have hint : Integrable (fun x : ℝ ↦ x ^ 2) μ :=
      Integrable.of_bound (continuous_pow 2).aestronglyMeasurable (M ^ 2)
        (by filter_upwards [hM] with x hx
            rw [Real.norm_eq_abs, abs_of_nonneg (sq_nonneg x), ← sq_abs]
            exact pow_le_pow_left₀ (abs_nonneg x) hx 2)
    have hmeas : MeasurableSet {x : ℝ | r₀ < |x|} :=
      measurableSet_lt measurable_const continuous_abs.measurable
    have hind : ∀ x : ℝ, {x : ℝ | r₀ < |x|}.indicator (fun _ ↦ r₀ ^ 2) x ≤ x ^ 2 := fun x ↦ by
      by_cases hx : r₀ < |x|
      · rw [Set.indicator_of_mem hx, ← sq_abs x]
        exact pow_le_pow_left₀ hr₀.le hx.le 2
      · rw [Set.indicator_of_notMem hx]; exact sq_nonneg x
    have hmarkov : r₀ ^ 2 * μ.real {x : ℝ | r₀ < |x|} ≤ v := by
      have h1 := integral_mono (integrable_const (r₀ ^ 2) |>.indicator hmeas) hint hind
      rw [integral_indicator_const _ hmeas, smul_eq_mul, mul_comm] at h1
      exact h1.trans hvar
    have hgt : μ.real {x : ℝ | r₀ < |x|} ≤ 1 / 4 := by
      nlinarith [sq_pos_of_pos hr₀]
    have hcompl : {x : ℝ | |x| ≤ r₀} = {x : ℝ | r₀ < |x|}ᶜ := by
      ext x; simp [not_lt]
    rw [hcompl, probReal_compl_eq_one_sub hmeas]
    linarith
  have h1 := htail μ₁ hM1 hvar1
  have h2 := htail μ₂ hM2 hvar2
  have hset : {w : ℝ × ℝ | |w.1| ≤ r₀ ∧ |w.2| ≤ r₀} =
      {x : ℝ | |x| ≤ r₀} ×ˢ {y : ℝ | |y| ≤ r₀} := rfl
  rw [hset, Measure.real_def, Measure.prod_prod, ENNReal.toReal_mul, ← Measure.real_def,
    ← Measure.real_def]
  nlinarith

/-- Elementary AM-GM 3rd-moment bound on `√(w.1^2 + w.2^2)^3` under a product measure from
2nd and 4th moment bounds: `∫ √(s²+t²)³ ≤ (2*C_4 + C_v) / (N * √N)`. -/
theorem integral_sqrt_sq_add_sq_cube_le {μ₁ μ₂ : Measure ℝ}
    [IsProbabilityMeasure μ₁] [IsProbabilityMeasure μ₂]
    {N : ℕ} (hN : 0 < N) {C_v C_4 M : ℝ}
    (hM1 : ∀ᵐ x ∂μ₁, |x| ≤ M) (hM2 : ∀ᵐ y ∂μ₂, |y| ≤ M)
    (hv1 : ∫ x, x ^ 2 ∂μ₁ ≤ C_v / N) (hv2 : ∫ y, y ^ 2 ∂μ₂ ≤ C_v / N)
    (h41 : ∫ x, x ^ 4 ∂μ₁ ≤ C_4 / (N : ℝ) ^ 2) (h42 : ∫ y, y ^ 4 ∂μ₂ ≤ C_4 / (N : ℝ) ^ 2) :
    ∫ w : ℝ × ℝ, Real.sqrt (w.1 ^ 2 + w.2 ^ 2) ^ 3 ∂(μ₁.prod μ₂) ≤
      (2 * C_4 + C_v) / ((N : ℝ) * Real.sqrt N) := by
  have hNpos : (0 : ℝ) < N := Nat.cast_pos.mpr hN
  have hsN : 0 < Real.sqrt N := Real.sqrt_pos.mpr hNpos
  have hint_pow (k : ℕ) (μ : Measure ℝ) [IsProbabilityMeasure μ]
      (hM : ∀ᵐ x ∂μ, |x| ≤ M) : Integrable (fun x : ℝ ↦ x ^ k) μ :=
    Integrable.of_bound (continuous_pow k).aestronglyMeasurable (|M| ^ k)
      (by filter_upwards [hM] with x hx
          rw [Real.norm_eq_abs, abs_pow]
          exact pow_le_pow_left₀ (abs_nonneg x) (hx.trans (le_abs_self M)) k)
  have hM_prod : ∀ᵐ w : ℝ × ℝ ∂(μ₁.prod μ₂), |w.1| ≤ M ∧ |w.2| ≤ M := by
    have h1 := (MeasureTheory.measurePreserving_fst (μ := μ₁) (ν := μ₂)).quasiMeasurePreserving.ae
      hM1
    have h2 := (MeasureTheory.measurePreserving_snd (μ := μ₁) (ν := μ₂)).quasiMeasurePreserving.ae
      hM2
    filter_upwards [h1, h2] with w hw1 hw2 using ⟨hw1, hw2⟩
  have hint_lhs : Integrable (fun w : ℝ × ℝ ↦ Real.sqrt (w.1 ^ 2 + w.2 ^ 2) ^ 3) (μ₁.prod μ₂) := by
    have hcont : Continuous (fun w : ℝ × ℝ ↦ Real.sqrt (w.1 ^ 2 + w.2 ^ 2) ^ 3) :=
      (Real.continuous_sqrt.comp
        ((continuous_pow 2 |>.comp continuous_fst).add (continuous_pow 2 |>.comp continuous_snd))
      ).pow 3
    refine Integrable.of_bound hcont.aestronglyMeasurable (Real.sqrt (2 * M ^ 2) ^ 3) ?_
    filter_upwards [hM_prod] with w hw
    rw [Real.norm_eq_abs, abs_of_nonneg (pow_nonneg (Real.sqrt_nonneg _) 3)]
    refine pow_le_pow_left₀ (Real.sqrt_nonneg _) (Real.sqrt_le_sqrt ?_) 3
    have h1 : w.1 ^ 2 ≤ M ^ 2 := by rw [← sq_abs]; exact pow_le_pow_left₀ (abs_nonneg _) hw.1 2
    have h2 : w.2 ^ 2 ≤ M ^ 2 := by rw [← sq_abs]; exact pow_le_pow_left₀ (abs_nonneg _) hw.2 2
    linarith
  have hf4 : Integrable (fun w : ℝ × ℝ ↦ w.1 ^ 4) (μ₁.prod μ₂) :=
    (hint_pow 4 μ₁ hM1).comp_fst μ₂
  have hs4 : Integrable (fun w : ℝ × ℝ ↦ w.2 ^ 4) (μ₁.prod μ₂) :=
    (hint_pow 4 μ₂ hM2).comp_snd μ₁
  have hf2 : Integrable (fun w : ℝ × ℝ ↦ w.1 ^ 2) (μ₁.prod μ₂) :=
    (hint_pow 2 μ₁ hM1).comp_fst μ₂
  have hs2 : Integrable (fun w : ℝ × ℝ ↦ w.2 ^ 2) (μ₁.prod μ₂) :=
    (hint_pow 2 μ₂ hM2).comp_snd μ₁
  have hpt (w : ℝ × ℝ) :
      Real.sqrt (w.1 ^ 2 + w.2 ^ 2) ^ 3 ≤
        Real.sqrt N * (w.1 ^ 4 + w.2 ^ 4) + (w.1 ^ 2 + w.2 ^ 2) / (2 * Real.sqrt N) := by
    set u := Real.sqrt (w.1 ^ 2 + w.2 ^ 2)
    have hu_nn : 0 ≤ u := Real.sqrt_nonneg _
    have hu2 : u ^ 2 = w.1 ^ 2 + w.2 ^ 2 := Real.sq_sqrt (by positivity)
    have hu4 : u ^ 4 ≤ 2 * (w.1 ^ 4 + w.2 ^ 4) := by
      have : u ^ 4 = (u ^ 2) ^ 2 := by ring
      rw [this, hu2]
      nlinarith [sq_nonneg (w.1 ^ 2 - w.2 ^ 2)]
    have hsq : 0 ≤ (Real.sqrt N * u ^ 2 - u) ^ 2 := sq_nonneg _
    have hmul : 2 * Real.sqrt N * u ^ 3 ≤ (Real.sqrt N) ^ 2 * u ^ 4 + u ^ 2 := by nlinarith
    have h1 : u ^ 3 ≤ (Real.sqrt N * u ^ 4 + u ^ 2 / Real.sqrt N) / 2 := by
      rw [le_div_iff₀ (by norm_num : (0 : ℝ) < 2)]
      have hdiv : (Real.sqrt N * u ^ 4 + u ^ 2 / Real.sqrt N) * Real.sqrt N =
          (Real.sqrt N) ^ 2 * u ^ 4 + u ^ 2 := by field_simp
      nlinarith
    have h4' : Real.sqrt N * u ^ 4 ≤ Real.sqrt N * (2 * (w.1 ^ 4 + w.2 ^ 4)) :=
      mul_le_mul_of_nonneg_left hu4 hsN.le
    have hsplit : (Real.sqrt N * u ^ 4 + (w.1 ^ 2 + w.2 ^ 2) / Real.sqrt N) / 2 =
        Real.sqrt N * u ^ 4 / 2 + (w.1 ^ 2 + w.2 ^ 2) / (2 * Real.sqrt N) := by
      rw [add_div, div_div, mul_comm (Real.sqrt N) 2]
    rw [hu2, hsplit] at h1
    linarith
  have h1int : Integrable (fun w : ℝ × ℝ ↦ Real.sqrt N * (w.1 ^ 4 + w.2 ^ 4)) (μ₁.prod μ₂) :=
    (hf4.add hs4).const_mul _
  have h2int : Integrable (fun w : ℝ × ℝ ↦ (w.1 ^ 2 + w.2 ^ 2) / (2 * Real.sqrt N))
      (μ₁.prod μ₂) := (hf2.add hs2).div_const _
  have hsum_int : Integrable (fun w : ℝ × ℝ ↦
      Real.sqrt N * (w.1 ^ 4 + w.2 ^ 4) + (w.1 ^ 2 + w.2 ^ 2) / (2 * Real.sqrt N))
      (μ₁.prod μ₂) := h1int.add h2int
  have hmono := integral_mono hint_lhs hsum_int hpt
  have hif4 : ∫ w : ℝ × ℝ, w.1 ^ 4 ∂(μ₁.prod μ₂) = ∫ x, x ^ 4 ∂μ₁ := by
    rw [integral_prod _ hf4]; simp
  have his4 : ∫ w : ℝ × ℝ, w.2 ^ 4 ∂(μ₁.prod μ₂) = ∫ y, y ^ 4 ∂μ₂ := by
    rw [integral_prod _ hs4]; simp
  have hif2 : ∫ w : ℝ × ℝ, w.1 ^ 2 ∂(μ₁.prod μ₂) = ∫ x, x ^ 2 ∂μ₁ := by
    rw [integral_prod _ hf2]; simp
  have his2 : ∫ w : ℝ × ℝ, w.2 ^ 2 ∂(μ₁.prod μ₂) = ∫ y, y ^ 2 ∂μ₂ := by
    rw [integral_prod _ hs2]; simp
  have hrhs_eq : ∫ w : ℝ × ℝ,
      (Real.sqrt N * (w.1 ^ 4 + w.2 ^ 4) + (w.1 ^ 2 + w.2 ^ 2) / (2 * Real.sqrt N))
      ∂(μ₁.prod μ₂) =
      Real.sqrt N * ((∫ x, x ^ 4 ∂μ₁) + (∫ y, y ^ 4 ∂μ₂)) +
        ((∫ x, x ^ 2 ∂μ₁) + (∫ y, y ^ 2 ∂μ₂)) / (2 * Real.sqrt N) := by
    rw [integral_add h1int h2int, integral_const_mul, integral_add hf4 hs4, integral_div,
      integral_add hf2 hs2, hif4, his4, hif2, his2]
  rw [hrhs_eq] at hmono
  refine hmono.trans ?_
  have h4sum : (∫ x, x ^ 4 ∂μ₁) + (∫ y, y ^ 4 ∂μ₂) ≤ 2 * C_4 / (N : ℝ) ^ 2 := by
    calc (∫ x, x ^ 4 ∂μ₁) + (∫ y, y ^ 4 ∂μ₂) ≤ C_4 / (N : ℝ) ^ 2 + C_4 / (N : ℝ) ^ 2 :=
          add_le_add h41 h42
      _ = 2 * C_4 / (N : ℝ) ^ 2 := by ring
  have h2sum : (∫ x, x ^ 2 ∂μ₁) + (∫ y, y ^ 2 ∂μ₂) ≤ 2 * C_v / (N : ℝ) := by
    calc (∫ x, x ^ 2 ∂μ₁) + (∫ y, y ^ 2 ∂μ₂) ≤ C_v / (N : ℝ) + C_v / (N : ℝ) :=
          add_le_add hv1 hv2
      _ = 2 * C_v / (N : ℝ) := by ring
  calc Real.sqrt N * ((∫ x, x ^ 4 ∂μ₁) + (∫ y, y ^ 4 ∂μ₂)) +
        ((∫ x, x ^ 2 ∂μ₁) + (∫ y, y ^ 2 ∂μ₂)) / (2 * Real.sqrt N)
      ≤ Real.sqrt N * (2 * C_4 / (N : ℝ) ^ 2) + (2 * C_v / (N : ℝ)) / (2 * Real.sqrt N) :=
        add_le_add (mul_le_mul_of_nonneg_left h4sum hsN.le)
          (div_le_div_of_nonneg_right h2sum (by positivity))
    _ = (2 * C_4 + C_v) / ((N : ℝ) * Real.sqrt N) := by
        have hsN2 : Real.sqrt N ^ 2 = (N : ℝ) := Real.sq_sqrt hNpos.le
        field_simp
        rw [hsN2]; ring

/-- Elementary 4th-moment bound on `(w.1^2 + w.2^2)^2` under a product measure:
`∫ (s²+t²)² ≤ 4*C_4 / N^2`. -/
theorem integral_sq_add_sq_sq_le {μ₁ μ₂ : Measure ℝ}
    [IsProbabilityMeasure μ₁] [IsProbabilityMeasure μ₂]
    {N : ℕ} (_hN : 0 < N) {C_4 M : ℝ}
    (hM1 : ∀ᵐ x ∂μ₁, |x| ≤ M) (hM2 : ∀ᵐ y ∂μ₂, |y| ≤ M)
    (h41 : ∫ x, x ^ 4 ∂μ₁ ≤ C_4 / (N : ℝ) ^ 2) (h42 : ∫ y, y ^ 4 ∂μ₂ ≤ C_4 / (N : ℝ) ^ 2) :
    ∫ w : ℝ × ℝ, (w.1 ^ 2 + w.2 ^ 2) ^ 2 ∂(μ₁.prod μ₂) ≤ 4 * C_4 / (N : ℝ) ^ 2 := by
  have hint_pow (k : ℕ) (μ : Measure ℝ) [IsProbabilityMeasure μ]
      (hM : ∀ᵐ x ∂μ, |x| ≤ M) : Integrable (fun x : ℝ ↦ x ^ k) μ :=
    Integrable.of_bound (continuous_pow k).aestronglyMeasurable (|M| ^ k)
      (by filter_upwards [hM] with x hx
          rw [Real.norm_eq_abs, abs_pow]
          exact pow_le_pow_left₀ (abs_nonneg x) (hx.trans (le_abs_self M)) k)
  have hf4 : Integrable (fun w : ℝ × ℝ ↦ w.1 ^ 4) (μ₁.prod μ₂) :=
    (hint_pow 4 μ₁ hM1).comp_fst μ₂
  have hs4 : Integrable (fun w : ℝ × ℝ ↦ w.2 ^ 4) (μ₁.prod μ₂) :=
    (hint_pow 4 μ₂ hM2).comp_snd μ₁
  have hM_prod : ∀ᵐ w : ℝ × ℝ ∂(μ₁.prod μ₂), |w.1| ≤ M ∧ |w.2| ≤ M := by
    have h1 := (MeasureTheory.measurePreserving_fst (μ := μ₁) (ν := μ₂)).quasiMeasurePreserving.ae
      hM1
    have h2 := (MeasureTheory.measurePreserving_snd (μ := μ₁) (ν := μ₂)).quasiMeasurePreserving.ae
      hM2
    filter_upwards [h1, h2] with w hw1 hw2 using ⟨hw1, hw2⟩
  have hint_lhs : Integrable (fun w : ℝ × ℝ ↦ (w.1 ^ 2 + w.2 ^ 2) ^ 2) (μ₁.prod μ₂) := by
    have hcont : Continuous (fun w : ℝ × ℝ ↦ (w.1 ^ 2 + w.2 ^ 2) ^ 2) :=
      (((continuous_pow 2 |>.comp continuous_fst).add (continuous_pow 2 |>.comp continuous_snd))
      ).pow 2
    refine Integrable.of_bound hcont.aestronglyMeasurable ((2 * M ^ 2) ^ 2) ?_
    filter_upwards [hM_prod] with w hw
    rw [Real.norm_eq_abs, abs_of_nonneg (sq_nonneg _)]
    refine pow_le_pow_left₀ (by positivity) ?_ 2
    have h1 : w.1 ^ 2 ≤ M ^ 2 := by rw [← sq_abs]; exact pow_le_pow_left₀ (abs_nonneg _) hw.1 2
    have h2 : w.2 ^ 2 ≤ M ^ 2 := by rw [← sq_abs]; exact pow_le_pow_left₀ (abs_nonneg _) hw.2 2
    linarith
  have hpt (w : ℝ × ℝ) : (w.1 ^ 2 + w.2 ^ 2) ^ 2 ≤ 2 * (w.1 ^ 4 + w.2 ^ 4) := by
    nlinarith [sq_nonneg (w.1 ^ 2 - w.2 ^ 2)]
  have hrhs_int : Integrable (fun w : ℝ × ℝ ↦ 2 * (w.1 ^ 4 + w.2 ^ 4)) (μ₁.prod μ₂) :=
    (hf4.add hs4).const_mul 2
  have hmono := integral_mono hint_lhs hrhs_int hpt
  have hif4 : ∫ w : ℝ × ℝ, w.1 ^ 4 ∂(μ₁.prod μ₂) = ∫ x, x ^ 4 ∂μ₁ := by
    rw [integral_prod _ hf4]; simp
  have his4 : ∫ w : ℝ × ℝ, w.2 ^ 4 ∂(μ₁.prod μ₂) = ∫ y, y ^ 4 ∂μ₂ := by
    rw [integral_prod _ hs4]; simp
  have hrhs_eq : ∫ w : ℝ × ℝ, 2 * (w.1 ^ 4 + w.2 ^ 4) ∂(μ₁.prod μ₂) =
      2 * ((∫ x, x ^ 4 ∂μ₁) + (∫ y, y ^ 4 ∂μ₂)) := by
    rw [integral_const_mul, integral_add hf4 hs4, hif4, his4]
  rw [hrhs_eq] at hmono
  have hbound : 2 * ((∫ x, x ^ 4 ∂μ₁) + (∫ y, y ^ 4 ∂μ₂)) ≤ 4 * C_4 / (N : ℝ) ^ 2 := by
    calc 2 * ((∫ x, x ^ 4 ∂μ₁) + (∫ y, y ^ 4 ∂μ₂))
        ≤ 2 * (C_4 / (N : ℝ) ^ 2 + C_4 / (N : ℝ) ^ 2) := by linarith
      _ = 4 * C_4 / (N : ℝ) ^ 2 := by ring
  exact hmono.trans hbound

private lemma continuous_smoothedCount_of_herm_step {m α : Type*} [Fintype m] [DecidableEq m]
    [TopologicalSpace α] {M : α → Matrix m m ℂ} (hM_cont : Continuous M)
    (hM_herm : ∀ x, (M x).IsHermitian) (E₁ E₂ : ℝ) {η : ℝ} (hη : η ≠ 0) :
    Continuous (fun x ↦ smoothedCount (M x) E₁ E₂ η) := by
  have hz_cont : Continuous (fun p : α × ℝ ↦ (p.2 : ℂ) + (η : ℂ) * I) :=
    (Complex.continuous_ofReal.comp continuous_snd).add continuous_const
  have hsub : Continuous (fun p : α × ℝ ↦ M p.1 - ((p.2 : ℂ) + (η : ℂ) * I) • (1 : Matrix m m ℂ))
      := (hM_cont.comp continuous_fst).sub (hz_cont.smul continuous_const)
  have hdet_ne : ∀ p : α × ℝ, (M p.1 - ((p.2 : ℂ) + (η : ℂ) * I) • (1 : Matrix m m ℂ)).det ≠ 0 :=
    fun p ↦ (Matrix.isUnit_iff_isUnit_det _).mp
      ((hM_herm p.1).isUnit_sub_smul_one_of_im_ne_zero (by simp [hη])) |>.ne_zero
  have hinv : Continuous (fun p : α × ℝ ↦
      (M p.1 - ((p.2 : ℂ) + (η : ℂ) * I) • (1 : Matrix m m ℂ))⁻¹) := by
    have hinv_eq : (fun p : α × ℝ ↦ (M p.1 - ((p.2 : ℂ) + (η : ℂ) * I) • (1 : Matrix m m ℂ))⁻¹) =
        fun p ↦ (M p.1 - ((p.2 : ℂ) + (η : ℂ) * I) • (1 : Matrix m m ℂ)).det⁻¹ •
          (M p.1 - ((p.2 : ℂ) + (η : ℂ) * I) • (1 : Matrix m m ℂ)).adjugate :=
      funext fun p ↦ by rw [Matrix.inv_def, Ring.inverse_eq_inv']
    rw [hinv_eq]
    exact ((hsub.matrix_det).inv₀ hdet_ne).smul hsub.matrix_adjugate
  have hjoint : Continuous (fun p : α × ℝ ↦
      (((M p.1 - ((p.2 : ℂ) + (η : ℂ) * I) • (1 : Matrix m m ℂ))⁻¹).trace).im) :=
    Complex.continuous_im.comp hinv.matrix_trace
  simp_rw [smoothedCount_def]
  exact continuous_const.mul (intervalIntegral.continuous_parametric_intervalIntegral_of_continuous'
    hjoint E₁ E₂)

private lemma integrable_edgeCutoff_smoothedCount_aux {N : ℕ}
    (D : Matrix (Fin N) (Fin N) ℂ) (hD : D.IsHermitian)
    (E₁ E₂ : ℝ) {η : ℝ} (hη : η ≠ 0)
    (ν : Fin N × Fin N → Measure ℝ) [∀ p, IsProbabilityMeasure (ν p)] :
    Integrable (fun g : Fin N × Fin N → ℝ ↦
      gueEdgeCut (smoothedCount (hermOfCoord g + D) E₁ E₂ η)) (Measure.pi ν) := by
  have hmat : Continuous (fun g : Fin N × Fin N → ℝ ↦ hermOfCoord g + D) :=
    (continuous_hermOfCoord N).add continuous_const
  have hcont : Continuous (fun g : Fin N × Fin N → ℝ ↦
      gueEdgeCut (smoothedCount (hermOfCoord g + D) E₁ E₂ η)) :=
    contDiff_gueEdgeCut.continuous.comp
      (continuous_smoothedCount_of_herm_step hmat (fun g ↦ (isHermitian_hermOfCoord g).add hD)
        E₁ E₂ hη)
  refine Integrable.of_bound hcont.aestronglyMeasurable 1 (Eventually.of_forall fun g ↦ ?_)
  have hIcc := edgeCutoff_mem_Icc (smoothedCount (hermOfCoord g + D) E₁ E₂ η)
  rw [Real.norm_eq_abs, abs_of_nonneg hIcc.1]
  exact hIcc.2

/-- Continuity and integrability of `g ↦ gueEdgeCut (smoothedCount (hermOfCoord g + D) ...)` under
any product of probability measures on `Fin N × Fin N → ℝ`. -/
theorem continuous_and_integrable_edgeCutoff_smoothedCount {N : ℕ}
    (D : Matrix (Fin N) (Fin N) ℂ) (hD : D.IsHermitian)
    (E₁ E₂ : ℝ) {η : ℝ} (hη : η ≠ 0) :
    Continuous (fun g : Fin N × Fin N → ℝ ↦
      gueEdgeCut (smoothedCount (hermOfCoord g + D) E₁ E₂ η)) ∧
    ∀ (ν : Fin N × Fin N → Measure ℝ), (∀ p, IsProbabilityMeasure (ν p)) →
      Integrable (fun g : Fin N × Fin N → ℝ ↦
        gueEdgeCut (smoothedCount (hermOfCoord g + D) E₁ E₂ η)) (Measure.pi ν) := by
  have hmat : Continuous (fun g : Fin N × Fin N → ℝ ↦ hermOfCoord g + D) :=
    (continuous_hermOfCoord N).add continuous_const
  have hcont : Continuous (fun g : Fin N × Fin N → ℝ ↦
      gueEdgeCut (smoothedCount (hermOfCoord g + D) E₁ E₂ η)) :=
    contDiff_gueEdgeCut.continuous.comp
      (continuous_smoothedCount_of_herm_step hmat (fun g ↦ (isHermitian_hermOfCoord g).add hD)
        E₁ E₂ hη)
  exact ⟨hcont, fun ν hν ↦ @integrable_edgeCutoff_smoothedCount_aux N D hD E₁ E₂ η hη ν hν⟩

/-! ### Section 2: Order-2 Bivariate Taylor Bound and Witness Resolvent Transfer -/

/-- Order-2 bivariate Taylor bound for `complexElementary a b s t` (`a ≠ b`), isolating the
linear terms `swapCoeff10 * s + swapCoeff01 * t`. -/
theorem abs_taylor2_complexElementary_le {n : Type*} [Fintype n] [DecidableEq n]
    {A : Matrix n n ℂ} (hA : A.IsHermitian) {a b : n} (hab : a ≠ b) (E₁ E₂ : ℝ)
    {η : ℝ} (hη : η ≠ 0) {β : ℝ} (hβ : 0 ≤ β) (hβ1 : β ≤ 1)
    (hG0_norm : ∀ E ∈ ({E₁, E₂} : Finset ℝ),
      ∀ i ∈ ({a, b} : Finset n), ∀ j ∈ ({a, b} : Finset n),
        ‖(A - ((E : ℂ) + (η : ℂ) * I) • 1)⁻¹ i j‖ ≤ 2)
    (hG0_im : ∀ E ∈ ({E₁, E₂} : Finset ℝ),
      ∀ i ∈ ({a, b} : Finset n),
        |((A - ((E : ℂ) + (η : ℂ) * I) • 1)⁻¹ i i).im| ≤ β)
    (hG0_off : ∀ E ∈ ({E₁, E₂} : Finset ℝ),
      ‖(A - ((E : ℂ) + (η : ℂ) * I) • 1)⁻¹ a b‖ ≤ β ∧
      ‖(A - ((E : ℂ) + (η : ℂ) * I) • 1)⁻¹ b a‖ ≤ β)
    {s t : ℝ} (hst : Real.sqrt (s ^ 2 + t ^ 2) ≤ 1 / 16) :
    |gueEdgeCut (smoothedCount (A + complexElementary a b s t) E₁ E₂ η) -
      (gueEdgeCut (smoothedCount A E₁ E₂ η) +
        swapCoeff10 A E₁ E₂ η a b * s + swapCoeff01 A E₁ E₂ η a b * t)| ≤
      2048 * edgeCutoffDerivMax * β * (s ^ 2 + t ^ 2) := by
  set r : ℝ := Real.sqrt (s ^ 2 + t ^ 2)
  have hr_nn : 0 ≤ r := Real.sqrt_nonneg _
  by_cases hr0 : r = 0
  · have hsq0 : s ^ 2 + t ^ 2 = 0 := by
      have := Real.sq_sqrt (add_nonneg (sq_nonneg s) (sq_nonneg t))
      nlinarith [hr0]
    have hs0 : s = 0 := by nlinarith [sq_nonneg s, sq_nonneg t]
    have ht0 : t = 0 := by nlinarith [sq_nonneg s, sq_nonneg t]
    subst hs0; subst ht0
    have h0mat : complexElementary a b 0 0 = 0 := by simp [complexElementary_def]
    rw [h0mat, add_zero]; simp
  · have hr_pos : 0 < r := lt_of_le_of_ne hr_nn (Ne.symm hr0)
    set u : ℝ := s / r
    set v : ℝ := t / r
    have hr_sq : r ^ 2 = s ^ 2 + t ^ 2 := Real.sq_sqrt (add_nonneg (sq_nonneg s) (sq_nonneg t))
    have huv : u ^ 2 + v ^ 2 = 1 := by
      dsimp only [u, v]
      rw [div_pow, div_pow, ← add_div, hr_sq]
      exact div_self (by nlinarith [hr_pos, hr_sq])
    have hru : r * u = s := mul_div_cancel₀ s hr_pos.ne'
    have hrv : r * v = t := mul_div_cancel₀ t hr_pos.ne'
    set B := complexElementary a b u v
    have hB : B.IsHermitian := isHermitian_complexElementary a b u v
    have hBsupp := (complexElementary_supp_and_norm hab u v).1
    have hBnorm : ∀ i j : n, ‖B i j‖ ≤ 1 := fun i j ↦ by
      have h := (complexElementary_supp_and_norm hab u v).2 i j
      rwa [huv, Real.sqrt_one] at h
    have hrB : r • B = complexElementary a b s t := by
      rw [smul_complexElementary, hru, hrv]
    have h0 (E : ℝ) : Matrix.perturbedResolvent A B ((E : ℂ) + (η : ℂ) * I) 0 =
        (A - ((E : ℂ) + (η : ℂ) * I) • 1)⁻¹ := by simp [Matrix.perturbedResolvent_def]
    have hG0_off' : ∀ E ∈ ({E₁, E₂} : Finset ℝ),
        ∀ i ∈ ({a, b} : Finset n), ∀ j ∈ ({a, b} : Finset n), i ≠ j →
          ‖Matrix.perturbedResolvent A B ((E : ℂ) + (η : ℂ) * I) 0 i j‖ ≤ β := by
      intro E hE i hi j hj hij
      rw [h0 E]
      simp only [Finset.mem_insert, Finset.mem_singleton] at hi hj
      rcases hi with rfl | rfl <;> rcases hj with rfl | rfl
      · exact absurd rfl hij
      · exact (hG0_off E hE).1
      · exact (hG0_off E hE).2
      · exact absurd rfl hij
    have ht2 := abs_edgeCutoff_smoothedCount_taylor2_le hA hB a b hBsupp hBnorm E₁ E₂ hη hβ hβ1
      (fun E hE ↦ by simpa [h0] using hG0_norm E hE)
      (fun E hE ↦ by simpa [h0] using hG0_im E hE) hG0_off' (by rwa [abs_of_nonneg hr_nn])
    set F := fun x : ℝ ↦ gueEdgeCut (smoothedCount (A + x • B) E₁ E₂ η)
    have hd1 : deriv F 0 = u * swapCoeff10 A E₁ E₂ η a b + v * swapCoeff01 A E₁ E₂ η a b := by
      set g := fun x : ℝ ↦ smoothedCount (A + x • B) E₁ E₂ η
      have hg0 : g 0 = smoothedCount A E₁ E₂ η := by simp [g]
      have hg_d : HasDerivAt g (-(1 / Real.pi) *
          (((B * (A - ((E₂ : ℂ) + (η : ℂ) * I) • 1)⁻¹).trace).im -
            ((B * (A - ((E₁ : ℂ) + (η : ℂ) * I) • 1)⁻¹).trace).im)) 0 := by
        simpa [g, h0] using hasDerivAt_smoothedCount_perturbed hA hB E₁ E₂ hη 0
      have hF_d : HasDerivAt F (deriv gueEdgeCut (g 0) * (-(1 / Real.pi) *
          (((B * (A - ((E₂ : ℂ) + (η : ℂ) * I) • 1)⁻¹).trace).im -
            ((B * (A - ((E₁ : ℂ) + (η : ℂ) * I) • 1)⁻¹).trace).im))) 0 :=
        ((contDiff_gueEdgeCut.differentiable (by simp)).differentiableAt.hasDerivAt).comp 0 hg_d
      have htr1 (G : Matrix n n ℂ) :
          ((B * G).trace).im = u * (G b a + G a b).im + v * (I * (G b a - G a b)).im := by
        have h := (trace_complexElementary_mul_orders hab u v G).1
        have hsp : ((u : ℂ) + (v : ℂ) * I) * G b a + ((u : ℂ) - (v : ℂ) * I) * G a b =
            (u : ℂ) * (G b a + G a b) + (v : ℂ) * (I * (G b a - G a b)) := by ring
        rw [h, hsp, Complex.add_im, Complex.im_ofReal_mul, Complex.im_ofReal_mul]
      rw [hF_d.deriv, hg0, htr1, htr1, swapCoeff10_def, swapCoeff01_def]
      have hB1 : Matrix.symmElementary a b = complexElementary a b 1 0 := by
        simp [complexElementary_def]
      have hB2 : Matrix.skewHermitianElementary a b = complexElementary a b 0 1 := by
        simp [complexElementary_def]
      have hd1_s : deriv (fun x : ℝ ↦ gueEdgeCut (smoothedCount (A + x • Matrix.symmElementary a b)
          E₁ E₂ η)) 0 = deriv gueEdgeCut (smoothedCount A E₁ E₂ η) * (-(1 / Real.pi) *
          (((A - ((E₂ : ℂ) + (η : ℂ) * I) • 1)⁻¹ b a +
              (A - ((E₂ : ℂ) + (η : ℂ) * I) • 1)⁻¹ a b).im -
            ((A - ((E₁ : ℂ) + (η : ℂ) * I) • 1)⁻¹ b a +
              (A - ((E₁ : ℂ) + (η : ℂ) * I) • 1)⁻¹ a b).im)) := by
        have hBs : (Matrix.symmElementary a b : Matrix n n ℂ).IsHermitian :=
          Matrix.isHermitian_symmElementary a b
        have hgd := hasDerivAt_smoothedCount_perturbed hA hBs E₁ E₂ hη 0
        have hfd := ((contDiff_gueEdgeCut.differentiable (by simp)
          ).differentiableAt.hasDerivAt).comp 0 hgd
        change deriv (gueEdgeCut ∘ fun x : ℝ ↦
          smoothedCount (A + x • Matrix.symmElementary a b) E₁ E₂ η) 0 = _
        rw [hfd.deriv]
        have htr_s (G : Matrix n n ℂ) : ((Matrix.symmElementary a b * G).trace).im =
            (G b a + G a b).im := by
          rw [hB1, (trace_complexElementary_mul_orders hab 1 0 G).1]; simp
        simp only [zero_smul, add_zero, Matrix.perturbedResolvent_def, htr_s, one_div]
      have hd1_k : deriv (fun x : ℝ ↦ gueEdgeCut (smoothedCount
          (A + x • Matrix.skewHermitianElementary a b) E₁ E₂ η)) 0 =
          deriv gueEdgeCut (smoothedCount A E₁ E₂ η) * (-(1 / Real.pi) *
          ((I * ((A - ((E₂ : ℂ) + (η : ℂ) * I) • 1)⁻¹ b a -
              (A - ((E₂ : ℂ) + (η : ℂ) * I) • 1)⁻¹ a b)).im -
            (I * ((A - ((E₁ : ℂ) + (η : ℂ) * I) • 1)⁻¹ b a -
              (A - ((E₁ : ℂ) + (η : ℂ) * I) • 1)⁻¹ a b)).im)) := by
        have hBk : (Matrix.skewHermitianElementary a b : Matrix n n ℂ).IsHermitian :=
          Matrix.isHermitian_skewHermitianElementary a b
        have hgd := hasDerivAt_smoothedCount_perturbed hA hBk E₁ E₂ hη 0
        have hfd := ((contDiff_gueEdgeCut.differentiable (by simp)
          ).differentiableAt.hasDerivAt).comp 0 hgd
        change deriv (gueEdgeCut ∘ fun x : ℝ ↦
          smoothedCount (A + x • Matrix.skewHermitianElementary a b) E₁ E₂ η) 0 = _
        rw [hfd.deriv]
        have htr_k (G : Matrix n n ℂ) : ((Matrix.skewHermitianElementary a b * G).trace).im =
            (I * (G b a - G a b)).im := by
          rw [hB2, (trace_complexElementary_mul_orders hab 0 1 G).1]
          congr 1; simp; ring
        simp only [zero_smul, add_zero, Matrix.perturbedResolvent_def, htr_k, one_div]
      rw [hd1_s, hd1_k]; ring
    have hpoly : F 0 + deriv F 0 * r = gueEdgeCut (smoothedCount A E₁ E₂ η) +
        swapCoeff10 A E₁ E₂ η a b * s + swapCoeff01 A E₁ E₂ η a b * t := by
      have hF0 : F 0 = gueEdgeCut (smoothedCount A E₁ E₂ η) := by simp [F]
      rw [hF0, hd1]
      calc gueEdgeCut (smoothedCount A E₁ E₂ η) +
            (u * swapCoeff10 A E₁ E₂ η a b + v * swapCoeff01 A E₁ E₂ η a b) * r
          = gueEdgeCut (smoothedCount A E₁ E₂ η) +
            swapCoeff10 A E₁ E₂ η a b * (r * u) + swapCoeff01 A E₁ E₂ η a b * (r * v) := by ring
        _ = _ := by rw [hru, hrv]
    have hFr : F r = gueEdgeCut (smoothedCount (A + complexElementary a b s t) E₁ E₂ η) := by
      simp [F, hrB]
    rwa [← hFr, ← hpoly, ← hr_sq]

private lemma blockResolvent_edge_bounds_window {n : Type*} [Fintype n] [DecidableEq n]
    {B : Matrix n n ℂ} (hB : B.IsHermitian) (hB_norm : ‖B‖ ≤ 1 / 16)
    {z : ℂ} (hre : |z.re - 2| ≤ 1 / 200) (hz : 0 < z.im) (hz_le : z.im ≤ 1 / 200) (i : n) :
    (blockResolvent B z i i).re ≤ -(3 / 4 : ℝ) ∧
    0 < (blockResolvent B z i i).im ∧
    (blockResolvent B z i i).im ≤ 2 * (z.im + Real.sqrt ‖z - 2‖) ∧
    ‖blockResolvent B z i i‖ ≤ 3 / 2 := by
  have hz2 : ‖z - 2‖ ≤ 1 / 100 := by
    have h1 := Complex.norm_le_abs_re_add_abs_im (z - 2)
    have hre2 : (z - 2).re = z.re - 2 := by simp
    have him2 : (z - 2).im = z.im := by simp
    rw [hre2, him2, abs_of_pos hz] at h1
    linarith
  have hsqrt : Real.sqrt ‖z - 2‖ ≤ 1 / 10 := by
    calc Real.sqrt ‖z - 2‖ ≤ Real.sqrt (1 / 100 : ℝ) := Real.sqrt_le_sqrt hz2
      _ = 1 / 10 := by
          rw [show (1 / 100 : ℝ) = (1 / 10) ^ 2 by norm_num, Real.sqrt_sq (by norm_num)]
  have hgap : ‖B‖ + ‖z - 2‖ + Real.sqrt ‖z - 2‖ ≤ 1 - 4 / 5 := by linarith
  have h := blockResolvent_diag_bounds hB hz (δ := 4 / 5) (by norm_num) hgap i
  refine ⟨by linarith [h.1], h.2.1, ?_, h.2.2.2.trans (by norm_num)⟩
  have hnn : 0 ≤ z.im + Real.sqrt ‖z - 2‖ := add_nonneg hz.le (Real.sqrt_nonneg _)
  refine h.2.2.1.trans ((div_le_iff₀ (by norm_num)).mpr ?_)
  rw [show (4 / 5 : ℝ) ^ 2 = 16 / 25 by norm_num]
  linarith

/-- Transfer local-law diagonal resolvent bounds from a witness `g_w = update g (a, a) s_w` to
the zeroed matrix `A₀ = E.mat (update g (a, a) 0)`. -/
theorem resolvent_bounds_of_witness1 {N : ℕ} {c₁ c₂ c₃ ε C_B C_M C_v C_4 : ℝ}
    (E : EdgeEnsembleHyp N c₁ c₂ c₃ ε C_B C_M C_v C_4)
    (hB_norm : ‖E.B‖ ≤ 1 / 16)
    {E₁ E₂ η β₀ r₀ β : ℝ}
    (hE₁ : |E₁ - 2| ≤ 1 / 200) (hE₂ : |E₂ - 2| ≤ 1 / 200) (hη : 0 < η) (hη_le : η ≤ 1 / 200)
    (hβ₀_le : β₀ ≤ 1 / 4) (hr₀_le : 32 * r₀ ≤ 1 / 4)
    (hβ_ge : ∀ Ev ∈ ({E₁, E₂} : Finset ℝ),
      2 * (η + Real.sqrt ‖((Ev : ℂ) + (η : ℂ) * I) - 2‖) + β₀ + 32 * r₀ ≤ β)
    {g : Fin N × Fin N → ℝ} {a : Fin N} {s_w : ℝ} (hs_w : |s_w| ≤ r₀)
    (hloc : ∀ Ev ∈ ({E₁, E₂} : Finset ℝ),
      ‖E.res (Function.update g (a, a) s_w) ((Ev : ℂ) + (η : ℂ) * I) a a -
        blockResolvent E.B ((Ev : ℂ) + (η : ℂ) * I) a a‖ ≤ β₀) :
    let A₀ := E.mat (Function.update g (a, a) 0)
    (∀ Ev ∈ ({E₁, E₂} : Finset ℝ),
      ∀ i ∈ ({a, a} : Finset (Fin N)), ∀ j ∈ ({a, a} : Finset (Fin N)),
        ‖(A₀ - ((Ev : ℂ) + (η : ℂ) * I) • 1)⁻¹ i j‖ ≤ 2) ∧
    (∀ Ev ∈ ({E₁, E₂} : Finset ℝ),
      ∀ i ∈ ({a, a} : Finset (Fin N)),
        |((A₀ - ((Ev : ℂ) + (η : ℂ) * I) • 1)⁻¹ i i).im| ≤ β) := by
  intro A₀
  set A_w := E.mat (Function.update g (a, a) s_w)
  have hAw_herm : A_w.IsHermitian := E.isHermitian_mat _
  set B₁ : Matrix (Fin N) (Fin N) ℂ := Matrix.symmElementary a a
  have hB₁_herm : B₁.IsHermitian := Matrix.isHermitian_symmElementary a a
  have hB₁_supp := (symmElementary_supp_and_norm a a).1
  have hB₁_norm := (symmElementary_supp_and_norm a a).2
  have hA₀_eq : A₀ = A_w + (-s_w) • B₁ := by
    have h1 : A_w = A₀ + s_w • B₁ := by
      simp only [A_w, A₀, EdgeEnsembleHyp.mat_def, hermOfCoord_update_diag_eq g a s_w, B₁]
      abel
    calc A₀ = (A₀ + s_w • B₁) + (-s_w) • B₁ := by
          rw [add_assoc, ← add_smul, add_neg_cancel, zero_smul, add_zero]
      _ = A_w + (-s_w) • B₁ := by rw [← h1]
  have hloc_mat (Ev : ℝ) (hEv : Ev ∈ ({E₁, E₂} : Finset ℝ)) :
      ‖(A_w - ((Ev : ℂ) + (η : ℂ) * I) • 1)⁻¹ a a -
        blockResolvent E.B ((Ev : ℂ) + (η : ℂ) * I) a a‖ ≤ β₀ := by
    have h := hloc Ev hEv
    rwa [EdgeEnsembleHyp.res_def] at h
  have hdiff (Ev : ℝ) (hEv : Ev ∈ ({E₁, E₂} : Finset ℝ)) :
      ‖(A₀ - ((Ev : ℂ) + (η : ℂ) * I) • 1)⁻¹ a a -
        (A_w - ((Ev : ℂ) + (η : ℂ) * I) • 1)⁻¹ a a‖ ≤ 32 * r₀ := by
    set z : ℂ := (Ev : ℂ) + (η : ℂ) * I
    have hz_im : z.im = η := by simp [z]
    have hz_re : |z.re - 2| ≤ 1 / 200 := by
      have : z.re = Ev := by simp [z]
      rw [this]
      simp only [Finset.mem_insert, Finset.mem_singleton] at hEv
      rcases hEv with rfl | rfl <;> assumption
    have hbd := blockResolvent_edge_bounds_window E.hB_herm hB_norm hz_re
      (by rwa [hz_im]) (by rwa [hz_im]) a
    have hGw_norm : ∀ i ∈ ({a, a} : Finset (Fin N)), ∀ j ∈ ({a, a} : Finset (Fin N)),
        ‖(A_w - z • 1)⁻¹ i j‖ ≤ 2 := by
      intro i hi j hj
      simp only [Finset.mem_insert, Finset.mem_singleton, or_self] at hi hj
      rw [hi, hj]
      have h1 := norm_sub_norm_le ((A_w - z • 1)⁻¹ a a) (blockResolvent E.B z a a)
      linarith [hbd.2.2.2, hloc_mat Ev hEv]
    have htr := norm_resolvent_sub_le_of_elementary hAw_herm hB₁_herm a a hB₁_supp hB₁_norm
      (by rw [hz_im]; exact hη.ne') hGw_norm (r := -s_w)
      (by rw [abs_neg]; linarith) a (by simp) a (by simp)
    rw [← hA₀_eq, abs_neg] at htr
    exact htr.trans (by linarith)
  refine ⟨fun Ev hEv i hi j hj ↦ ?_, fun Ev hEv i hi ↦ ?_⟩
  · simp only [Finset.mem_insert, Finset.mem_singleton, or_self] at hi hj
    rw [hi, hj]
    set z : ℂ := (Ev : ℂ) + (η : ℂ) * I
    have hz_im : z.im = η := by simp [z]
    have hz_re : |z.re - 2| ≤ 1 / 200 := by
      have : z.re = Ev := by simp [z]
      rw [this]; simp only [Finset.mem_insert, Finset.mem_singleton] at hEv
      rcases hEv with rfl | rfl <;> assumption
    have hbd := blockResolvent_edge_bounds_window E.hB_herm hB_norm hz_re
      (by rwa [hz_im]) (by rwa [hz_im]) a
    have h1 := norm_sub_norm_le ((A₀ - z • 1)⁻¹ a a) (blockResolvent E.B z a a)
    have h2 : ‖(A₀ - z • 1)⁻¹ a a - blockResolvent E.B z a a‖ ≤ β₀ + 32 * r₀ := by
      have hsp : (A₀ - z • 1)⁻¹ a a - blockResolvent E.B z a a =
          ((A₀ - z • 1)⁻¹ a a - (A_w - z • 1)⁻¹ a a) +
            ((A_w - z • 1)⁻¹ a a - blockResolvent E.B z a a) := by ring
      rw [hsp]
      exact (norm_add_le _ _).trans (by linarith [hdiff Ev hEv, hloc_mat Ev hEv])
    linarith [hbd.2.2.2]
  · simp only [Finset.mem_insert, Finset.mem_singleton, or_self] at hi
    rw [hi]
    set z : ℂ := (Ev : ℂ) + (η : ℂ) * I
    have hz_im : z.im = η := by simp [z]
    have hz_re : |z.re - 2| ≤ 1 / 200 := by
      have : z.re = Ev := by simp [z]
      rw [this]; simp only [Finset.mem_insert, Finset.mem_singleton] at hEv
      rcases hEv with rfl | rfl <;> assumption
    have hbd := blockResolvent_edge_bounds_window E.hB_herm hB_norm hz_re
      (by rwa [hz_im]) (by rwa [hz_im]) a
    have h2 : ‖(A₀ - z • 1)⁻¹ a a - blockResolvent E.B z a a‖ ≤ β₀ + 32 * r₀ := by
      have hsp : (A₀ - z • 1)⁻¹ a a - blockResolvent E.B z a a =
          ((A₀ - z • 1)⁻¹ a a - (A_w - z • 1)⁻¹ a a) +
            ((A_w - z • 1)⁻¹ a a - blockResolvent E.B z a a) := by ring
      rw [hsp]
      exact (norm_add_le _ _).trans (by linarith [hdiff Ev hEv, hloc_mat Ev hEv])
    have him_sub : |((A₀ - z • 1)⁻¹ a a).im - (blockResolvent E.B z a a).im| ≤ β₀ + 32 * r₀ := by
      rw [← Complex.sub_im]
      exact (Complex.abs_im_le_norm _).trans h2
    have him_d : |(blockResolvent E.B z a a).im| ≤ 2 * (η + Real.sqrt ‖z - 2‖) := by
      rw [abs_of_pos hbd.2.1]; simpa [hz_im] using hbd.2.2.1
    have htri : |((A₀ - z • 1)⁻¹ a a).im| ≤
        |((A₀ - z • 1)⁻¹ a a).im - (blockResolvent E.B z a a).im| +
          |(blockResolvent E.B z a a).im| := by
      simpa using abs_add_le (((A₀ - z • 1)⁻¹ a a).im - (blockResolvent E.B z a a).im)
        (blockResolvent E.B z a a).im
    linarith [hβ_ge Ev hEv]

/-- Transfer local-law `2 × 2` block resolvent bounds from a witness
`g_w = update (update g (a, b) s_w) (b, a) t_w` (`a < b`) to `A₀ = E.mat (zeroPair g a b)`,
returning bounds on entrywise closeness to `blockResolvent E.B`, diagonal imaginary parts,
general off-diagonal bounds (via `(4 / 3) * ‖E.B‖`), and sharp off-diagonal bounds when
`¬ twoStepAdj E.T a b`. -/
theorem resolvent_bounds_of_witness2 {N : ℕ} {c₁ c₂ c₃ ε C_B C_M C_v C_4 : ℝ}
    (E : EdgeEnsembleHyp N c₁ c₂ c₃ ε C_B C_M C_v C_4)
    (hB_norm : ‖E.B‖ ≤ 1 / 16)
    {E₁ E₂ η β₀ r₀ : ℝ}
    (hE₁ : |E₁ - 2| ≤ 1 / 200) (hE₂ : |E₂ - 2| ≤ 1 / 200) (hη : 0 < η) (hη_le : η ≤ 1 / 200)
    (_hβ₀_nn : 0 ≤ β₀) (hβ₀_le : β₀ ≤ 1 / 4) (hr₀_nn : 0 ≤ r₀)
    (hr₀_le : 32 * (Real.sqrt 2 * r₀) ≤ 1 / 4)
    {g : Fin N × Fin N → ℝ} {a b : Fin N} (hab : a < b) {s_w t_w : ℝ}
    (hs_w : |s_w| ≤ r₀) (ht_w : |t_w| ≤ r₀)
    (hloc : ∀ Ev ∈ ({E₁, E₂} : Finset ℝ),
      ∀ i ∈ ({a, b} : Finset (Fin N)), ∀ j ∈ ({a, b} : Finset (Fin N)),
        ‖E.res (Function.update (Function.update g (a, b) s_w) (b, a) t_w)
          ((Ev : ℂ) + (η : ℂ) * I) i j -
          blockResolvent E.B ((Ev : ℂ) + (η : ℂ) * I) i j‖ ≤ β₀) :
    let A₀ := E.mat (zeroPair g a b)
    (∀ Ev ∈ ({E₁, E₂} : Finset ℝ),
      ∀ i ∈ ({a, b} : Finset (Fin N)), ∀ j ∈ ({a, b} : Finset (Fin N)),
        ‖(A₀ - ((Ev : ℂ) + (η : ℂ) * I) • 1)⁻¹ i j -
          blockResolvent E.B ((Ev : ℂ) + (η : ℂ) * I) i j‖ ≤ β₀ + 32 * (Real.sqrt 2 * r₀)) ∧
    (∀ Ev ∈ ({E₁, E₂} : Finset ℝ),
      ∀ i ∈ ({a, b} : Finset (Fin N)), ∀ j ∈ ({a, b} : Finset (Fin N)),
        ‖(A₀ - ((Ev : ℂ) + (η : ℂ) * I) • 1)⁻¹ i j‖ ≤ 2) ∧
    (∀ Ev ∈ ({E₁, E₂} : Finset ℝ),
      ∀ i ∈ ({a, b} : Finset (Fin N)),
        |((A₀ - ((Ev : ℂ) + (η : ℂ) * I) • 1)⁻¹ i i).im| ≤
          2 * (η + Real.sqrt ‖((Ev : ℂ) + (η : ℂ) * I) - 2‖) + β₀ + 32 * (Real.sqrt 2 * r₀)) ∧
    (∀ Ev ∈ ({E₁, E₂} : Finset ℝ),
      ‖(A₀ - ((Ev : ℂ) + (η : ℂ) * I) • 1)⁻¹ a b‖ ≤
        β₀ + 32 * (Real.sqrt 2 * r₀) + (4 / 3) * ‖E.B‖ ∧
      ‖(A₀ - ((Ev : ℂ) + (η : ℂ) * I) • 1)⁻¹ b a‖ ≤
        β₀ + 32 * (Real.sqrt 2 * r₀) + (4 / 3) * ‖E.B‖) ∧
    (¬ twoStepAdj E.T a b → ∀ Ev ∈ ({E₁, E₂} : Finset ℝ),
      ‖(A₀ - ((Ev : ℂ) + (η : ℂ) * I) • 1)⁻¹ a b‖ ≤ β₀ + 32 * (Real.sqrt 2 * r₀) ∧
      ‖(A₀ - ((Ev : ℂ) + (η : ℂ) * I) • 1)⁻¹ b a‖ ≤ β₀ + 32 * (Real.sqrt 2 * r₀)) := by
  intro A₀
  set g_w := Function.update (Function.update g (a, b) s_w) (b, a) t_w
  set A_w := E.mat g_w
  have hAw_herm : A_w.IsHermitian := E.isHermitian_mat g_w
  have hne : a ≠ b := hab.ne
  have hloc_mat (Ev : ℝ) (hEv : Ev ∈ ({E₁, E₂} : Finset ℝ))
      (i : Fin N) (hi : i ∈ ({a, b} : Finset (Fin N)))
      (j : Fin N) (hj : j ∈ ({a, b} : Finset (Fin N))) :
      ‖(A_w - ((Ev : ℂ) + (η : ℂ) * I) • 1)⁻¹ i j -
        blockResolvent E.B ((Ev : ℂ) + (η : ℂ) * I) i j‖ ≤ β₀ := by
    have h := hloc Ev hEv i hi j hj
    rwa [EdgeEnsembleHyp.res_def] at h
  have hoff_blk (Ev : ℝ) (x y : Fin N) (hxy : x ≠ y) :
      ‖blockResolvent E.B ((Ev : ℂ) + (η : ℂ) * I) x y‖ ≤ (4 / 3 : ℝ) * ‖E.B‖ := by
    set z : ℂ := (Ev : ℂ) + (η : ℂ) * I
    have hz_im : 0 < z.im := by simp [z, hη]
    have hop := l2_opNorm_blockResolvent_sub_le E.hB_herm (by linarith) hz_im
    let M := blockResolvent E.B z - resolventTransform (semicircleReal 0 1) z • 1
    have hMxy : M x y = blockResolvent E.B z x y := by
      simp [M, Matrix.sub_apply, Matrix.one_apply_ne hxy]
    rw [← hMxy]
    exact (norm_entry_le_l2_opNorm M x y).trans hop
  set r : ℝ := Real.sqrt (s_w ^ 2 + t_w ^ 2)
  have hr_nn : 0 ≤ r := Real.sqrt_nonneg _
  have hr_le_r0 : r ≤ Real.sqrt 2 * r₀ := by
    have h1 : s_w ^ 2 ≤ r₀ ^ 2 := by
      rw [← sq_abs s_w]; exact pow_le_pow_left₀ (abs_nonneg _) hs_w 2
    have h2 : t_w ^ 2 ≤ r₀ ^ 2 := by
      rw [← sq_abs t_w]; exact pow_le_pow_left₀ (abs_nonneg _) ht_w 2
    calc r = Real.sqrt (s_w ^ 2 + t_w ^ 2) := rfl
      _ ≤ Real.sqrt (2 * r₀ ^ 2) := Real.sqrt_le_sqrt (by linarith)
      _ = Real.sqrt 2 * r₀ := by
          rw [Real.sqrt_mul (by norm_num), Real.sqrt_sq hr₀_nn]
  have hAw_eq : A_w = A₀ + complexElementary a b s_w t_w := by
    simp only [A_w, A₀, g_w, EdgeEnsembleHyp.mat_def, hermOfCoord_update_pair_eq g hab s_w t_w]
    abel
  have hdiff (Ev : ℝ) (hEv : Ev ∈ ({E₁, E₂} : Finset ℝ))
      (i : Fin N) (hi : i ∈ ({a, b} : Finset (Fin N)))
      (j : Fin N) (hj : j ∈ ({a, b} : Finset (Fin N))) :
      ‖(A₀ - ((Ev : ℂ) + (η : ℂ) * I) • 1)⁻¹ i j -
        (A_w - ((Ev : ℂ) + (η : ℂ) * I) • 1)⁻¹ i j‖ ≤ 32 * (Real.sqrt 2 * r₀) := by
    by_cases hr0 : r = 0
    · have hsq0 : s_w ^ 2 + t_w ^ 2 = 0 := by
        have := Real.sq_sqrt (add_nonneg (sq_nonneg s_w) (sq_nonneg t_w))
        nlinarith [hr0]
      have hs0 : s_w = 0 := by nlinarith [sq_nonneg s_w, sq_nonneg t_w]
      have ht0 : t_w = 0 := by nlinarith [sq_nonneg s_w, sq_nonneg t_w]
      have h0mat : complexElementary a b s_w t_w = 0 := by
        rw [hs0, ht0]; simp [complexElementary_def]
      have hEq : A_w = A₀ := by rw [hAw_eq, h0mat, add_zero]
      rw [hEq, sub_self, norm_zero]; positivity
    · have hr_pos : 0 < r := lt_of_le_of_ne hr_nn (Ne.symm hr0)
      set u : ℝ := -s_w / r
      set v : ℝ := -t_w / r
      have hr_sq : r ^ 2 = s_w ^ 2 + t_w ^ 2 :=
        Real.sq_sqrt (add_nonneg (sq_nonneg s_w) (sq_nonneg t_w))
      have huv : u ^ 2 + v ^ 2 = 1 := by
        dsimp only [u, v]
        rw [div_pow, div_pow, neg_sq, neg_sq, ← add_div, hr_sq]
        exact div_self (by nlinarith [hr_pos, hr_sq])
      set B_uv := complexElementary a b u v
      have hBuv_herm : B_uv.IsHermitian := isHermitian_complexElementary a b u v
      have hBuv_supp := (complexElementary_supp_and_norm hne u v).1
      have hBuv_norm : ∀ x y : Fin N, ‖B_uv x y‖ ≤ 1 := fun x y ↦ by
        have h := (complexElementary_supp_and_norm hne u v).2 x y
        rwa [huv, Real.sqrt_one] at h
      have hA₀_eq : A₀ = A_w + r • B_uv := by
        have hru : r * u = -s_w := mul_div_cancel₀ (-s_w) hr_pos.ne'
        have hrv : r * v = -t_w := mul_div_cancel₀ (-t_w) hr_pos.ne'
        have hrB : r • B_uv = -complexElementary a b s_w t_w := by
          rw [smul_complexElementary, hru, hrv]
          ext x y
          simp only [complexElementary_def, Matrix.neg_apply, Matrix.add_apply, Matrix.smul_apply,
            Complex.real_smul, Complex.ofReal_neg]; ring
        rw [hAw_eq, hrB, add_neg_cancel_right]
      set z : ℂ := (Ev : ℂ) + (η : ℂ) * I
      have hz_im : z.im = η := by simp [z]
      have hz_re : |z.re - 2| ≤ 1 / 200 := by
        have : z.re = Ev := by simp [z]
        rw [this]; simp only [Finset.mem_insert, Finset.mem_singleton] at hEv
        rcases hEv with rfl | rfl <;> assumption
      have hGw_norm : ∀ x ∈ ({a, b} : Finset (Fin N)), ∀ y ∈ ({a, b} : Finset (Fin N)),
          ‖(A_w - z • 1)⁻¹ x y‖ ≤ 2 := by
        intro x hx y hy
        have hloc' := hloc_mat Ev hEv x hx y hy
        have h1 := norm_sub_norm_le ((A_w - z • 1)⁻¹ x y) (blockResolvent E.B z x y)
        by_cases hxy : x = y
        · rcases hxy with rfl
          have hbd := blockResolvent_edge_bounds_window E.hB_herm hB_norm hz_re
            (by rwa [hz_im]) (by rwa [hz_im]) x
          linarith [hbd.2.2.2]
        · linarith [hoff_blk Ev x y hxy]
      have htr := norm_resolvent_sub_le_of_elementary hAw_herm hBuv_herm a b hBuv_supp hBuv_norm
        (by rw [hz_im]; exact hη.ne') hGw_norm
        (by rw [abs_of_nonneg hr_nn]; linarith) i hi j hj
      rw [← hA₀_eq, abs_of_nonneg hr_nn] at htr
      exact htr.trans (by linarith)
  have hmain : ∀ Ev ∈ ({E₁, E₂} : Finset ℝ),
      ∀ i ∈ ({a, b} : Finset (Fin N)), ∀ j ∈ ({a, b} : Finset (Fin N)),
        ‖(A₀ - ((Ev : ℂ) + (η : ℂ) * I) • 1)⁻¹ i j -
          blockResolvent E.B ((Ev : ℂ) + (η : ℂ) * I) i j‖ ≤ β₀ + 32 * (Real.sqrt 2 * r₀) := by
    intro Ev hEv i hi j hj
    set z : ℂ := (Ev : ℂ) + (η : ℂ) * I
    have hsp : (A₀ - z • 1)⁻¹ i j - blockResolvent E.B z i j =
        ((A₀ - z • 1)⁻¹ i j - (A_w - z • 1)⁻¹ i j) +
          ((A_w - z • 1)⁻¹ i j - blockResolvent E.B z i j) := by ring
    rw [hsp]
    exact (norm_add_le _ _).trans (by linarith [hdiff Ev hEv i hi j hj, hloc_mat Ev hEv i hi j hj])
  refine ⟨hmain, fun Ev hEv i hi j hj ↦ ?_, fun Ev hEv i hi ↦ ?_, fun Ev hEv ↦ ?_,
    fun hnot Ev hEv ↦ ?_⟩
  · set z : ℂ := (Ev : ℂ) + (η : ℂ) * I
    have hz_im : z.im = η := by simp [z]
    have hz_re : |z.re - 2| ≤ 1 / 200 := by
      have : z.re = Ev := by simp [z]
      rw [this]; simp only [Finset.mem_insert, Finset.mem_singleton] at hEv
      rcases hEv with rfl | rfl <;> assumption
    have h1 := norm_sub_norm_le ((A₀ - z • 1)⁻¹ i j) (blockResolvent E.B z i j)
    by_cases hij : i = j
    · rcases hij with rfl
      have hbd := blockResolvent_edge_bounds_window E.hB_herm hB_norm hz_re
        (by rwa [hz_im]) (by rwa [hz_im]) i
      linarith [hbd.2.2.2, hmain Ev hEv i hi i hi]
    · linarith [hoff_blk Ev i j hij, hmain Ev hEv i hi j hj]
  · set z : ℂ := (Ev : ℂ) + (η : ℂ) * I
    have hz_im : z.im = η := by simp [z]
    have hz_re : |z.re - 2| ≤ 1 / 200 := by
      have : z.re = Ev := by simp [z]
      rw [this]; simp only [Finset.mem_insert, Finset.mem_singleton] at hEv
      rcases hEv with rfl | rfl <;> assumption
    have hbd := blockResolvent_edge_bounds_window E.hB_herm hB_norm hz_re
      (by rwa [hz_im]) (by rwa [hz_im]) i
    have him_sub : |((A₀ - z • 1)⁻¹ i i).im - (blockResolvent E.B z i i).im| ≤
        β₀ + 32 * (Real.sqrt 2 * r₀) := by
      rw [← Complex.sub_im]
      exact (Complex.abs_im_le_norm _).trans (hmain Ev hEv i hi i hi)
    have him_d : |(blockResolvent E.B z i i).im| ≤ 2 * (η + Real.sqrt ‖z - 2‖) := by
      rw [abs_of_pos hbd.2.1]; simpa [hz_im] using hbd.2.2.1
    have htri : |((A₀ - z • 1)⁻¹ i i).im| ≤
        |((A₀ - z • 1)⁻¹ i i).im - (blockResolvent E.B z i i).im| +
          |(blockResolvent E.B z i i).im| := by
      simpa using abs_add_le (((A₀ - z • 1)⁻¹ i i).im - (blockResolvent E.B z i i).im)
        (blockResolvent E.B z i i).im
    linarith
  · set z : ℂ := (Ev : ℂ) + (η : ℂ) * I
    have h1 := norm_sub_norm_le ((A₀ - z • 1)⁻¹ a b) (blockResolvent E.B z a b)
    have h2 := norm_sub_norm_le ((A₀ - z • 1)⁻¹ b a) (blockResolvent E.B z b a)
    exact ⟨by linarith [hmain Ev hEv a (by simp) b (by simp), hoff_blk Ev a b hne],
      by linarith [hmain Ev hEv b (by simp) a (by simp), hoff_blk Ev b a hne.symm]⟩
  · set z : ℂ := (Ev : ℂ) + (η : ℂ) * I
    have hz_im : 0 < z.im := by simp [z, hη]
    have heq_ts := equivalence_twoStepAdj_of_goodGraph E.hT
    have hnot_ts_ba : ¬ twoStepAdj E.T b a := fun hts ↦ hnot (heq_ts.symm hts)
    have hB_blk : ∀ x y : Fin N, ¬ twoStepAdj E.T x y → E.B x y = 0 :=
      fun x y h ↦ E.b_eq_zero_of_not_twoStepAdj h
    have hMab : blockResolvent E.B z a b = 0 :=
      blockResolvent_apply_eq_zero_of_not_rel heq_ts E.hB_herm hB_blk hz_im hnot
    have hMba : blockResolvent E.B z b a = 0 :=
      blockResolvent_apply_eq_zero_of_not_rel heq_ts E.hB_herm hB_blk hz_im hnot_ts_ba
    have hm1 := hmain Ev hEv a (by simp) b (by simp)
    have hm2 := hmain Ev hEv b (by simp) a (by simp)
    exact ⟨by simpa [z, hMab] using hm1, by simpa [z, hMba] using hm2⟩

/-! ### Section 3: Order-2 Diagonal Single-Step Swap -/

/-- Private helper for single-coordinate diagonal swap under explicit `[∀ p, IsProbabilityMeasure]`
so product-measure typeclass synthesis works without `haveI`. -/
private lemma abs_integral_singleDiagSwap_aux {N : ℕ} {c₁ c₂ c₃ ε C_B C_M C_v C_4 : ℝ}
    (E : EdgeEnsembleHyp N c₁ c₂ c₃ ε C_B C_M C_v C_4)
    (ν : Fin N × Fin N → Measure ℝ) [∀ p, IsProbabilityMeasure (ν p)] (hν_eq : ν = E.ν)
    (hB_norm : ‖E.B‖ ≤ 1 / 16)
    {E₁ E₂ η β₀ r₀ β τ : ℝ}
    (hE₁ : |E₁ - 2| ≤ 1 / 200) (hE₂ : |E₂ - 2| ≤ 1 / 200) (hη : 0 < η) (hη_le : η ≤ 1 / 200)
    (hβ_nn : 0 ≤ β) (hβ_le : β ≤ 1) (hβ₀_le : β₀ ≤ 1 / 4)
    (hr₀_le : 32 * r₀ ≤ 1 / 4) (hτ_le : τ ≤ 1 / 16)
    (hβ_ge : ∀ Ev ∈ ({E₁, E₂} : Finset ℝ),
      2 * (η + Real.sqrt ‖((Ev : ℂ) + (η : ℂ) * I) - 2‖) + β₀ + 32 * r₀ ≤ β)
    (a : Fin N) (μ : Measure ℝ) [IsProbabilityMeasure μ]
    (hμ_zero : ∫ x, x ∂μ = 0)
    (hν_bdd : ∀ᵐ x ∂(ν (a, a)), |x| ≤ τ) (hμ_bdd : ∀ᵐ x ∂μ, |x| ≤ τ)
    (hr₀_prob : 1 / 2 ≤ (ν (a, a)).real {x : ℝ | |x| ≤ r₀})
    {Ω : Set (Fin N × Fin N → ℝ)} (hΩ_meas : MeasurableSet Ω)
    (hΩ_loc : ∀ g ∈ Ω, ∀ Ev ∈ ({E₁, E₂} : Finset ℝ),
      ‖E.res g ((Ev : ℂ) + (η : ℂ) * I) a a -
        blockResolvent E.B ((Ev : ℂ) + (η : ℂ) * I) a a‖ ≤ β₀) :
    let F := fun g : Fin N × Fin N → ℝ ↦ gueEdgeCut (smoothedCount (E.mat g) E₁ E₂ η)
    |∫ g, F g ∂(Measure.pi ν) - ∫ g, F g ∂(Measure.pi (Function.update ν (a, a) μ))| ≤
      2 * (Measure.pi ν).real Ωᶜ +
      2048 * edgeCutoffDerivMax * β * ((∫ x, x ^ 2 ∂(ν (a, a))) + (∫ x, x ^ 2 ∂μ)) := by
  intro F
  have hD_herm : (E.B + E.M₂).IsHermitian := E.hB_herm.add E.hM₂_herm
  have hF_eq : F = fun g ↦ gueEdgeCut (smoothedCount (hermOfCoord g + (E.B + E.M₂)) E₁ E₂ η) := by
    funext g; simp only [F, EdgeEnsembleHyp.mat_def]
  have hF_cont : Continuous F := by
    rw [hF_eq]; exact (continuous_and_integrable_edgeCutoff_smoothedCount _ hD_herm E₁ E₂ hη.ne').1
  have hF_int1 : Integrable F (Measure.pi ν) := by
    rw [hF_eq]
    exact (continuous_and_integrable_edgeCutoff_smoothedCount _ hD_herm E₁ E₂ hη.ne').2 ν
      inferInstance
  have hF_int2 : Integrable F (Measure.pi (Function.update ν (a, a) μ)) := by
    rw [hF_eq]
    refine (continuous_and_integrable_edgeCutoff_smoothedCount _ hD_herm E₁ E₂ hη.ne').2
      (Function.update ν (a, a) μ) fun p ↦ ?_
    by_cases hp : p = (a, a)
    · subst hp; rw [Function.update_self]; infer_instance
    · rw [Function.update_of_ne hp]; infer_instance
  have h1 : ∫ g, F g ∂(Measure.pi ν) =
      ∫ g, (∫ s, F (Function.update g (a, a) s) ∂(ν (a, a))) ∂(Measure.pi ν) := by
    have hself : Function.update ν (a, a) (ν (a, a)) = ν := Function.update_eq_self _ _
    have hF_int1' : Integrable F (Measure.pi (Function.update ν (a, a) (ν (a, a)))) := by
      rwa [hself]
    conv_lhs => rw [← hself]
    exact integral_pi_update_eq ν (a, a) (ν (a, a)) hF_int1'
  have h2 : ∫ g, F g ∂(Measure.pi (Function.update ν (a, a) μ)) =
      ∫ g, (∫ s, F (Function.update g (a, a) s) ∂μ) ∂(Measure.pi ν) :=
    integral_pi_update_eq ν (a, a) μ hF_int2
  set I₁ : (Fin N × Fin N → ℝ) → ℝ := fun g ↦ ∫ s, F (Function.update g (a, a) s) ∂(ν (a, a))
  set I₂ : (Fin N × Fin N → ℝ) → ℝ := fun g ↦ ∫ s, F (Function.update g (a, a) s) ∂μ
  have hupd_cont : Continuous (fun w : (Fin N × Fin N → ℝ) × ℝ ↦
      F (Function.update w.1 (a, a) w.2)) := by
    refine hF_cont.comp (continuous_pi fun p ↦ ?_)
    by_cases hp : p = (a, a)
    · subst hp; simpa [Function.update_self] using continuous_snd
    · simp only [Function.update_of_ne hp]; exact (continuous_apply p).comp continuous_fst
  have hI_int (ρ : Measure ℝ) [IsProbabilityMeasure ρ] :
      Integrable (fun g ↦ ∫ s, F (Function.update g (a, a) s) ∂ρ) (Measure.pi ν) := by
    have hprod_int : Integrable (fun w : (Fin N × Fin N → ℝ) × ℝ ↦
        F (Function.update w.1 (a, a) w.2)) ((Measure.pi ν).prod ρ) :=
      Integrable.of_bound hupd_cont.aestronglyMeasurable 1 (Eventually.of_forall fun w ↦ by
        have hIcc := edgeCutoff_mem_Icc (smoothedCount (E.mat (Function.update w.1 (a, a) w.2))
          E₁ E₂ η)
        rw [Real.norm_eq_abs, abs_of_nonneg hIcc.1]; exact hIcc.2)
    exact hprod_int.integral_prod_left
  have hI₁_int : Integrable I₁ (Measure.pi ν) := hI_int (ν (a, a))
  have hI₂_int : Integrable I₂ (Measure.pi ν) := hI_int μ
  set G := goodRest1 (a, a) (ν (a, a)) r₀ Ω
  have hG_meas : MeasurableSet G := measurableSet_goodRest1 (a, a) (ν (a, a)) r₀ hΩ_meas
  have hGc_le : (Measure.pi ν).real Gᶜ ≤ 2 * (Measure.pi ν).real Ωᶜ :=
    measureReal_goodRest1_compl_le (μ := ν) (a, a) hr₀_prob hΩ_meas
  have hI_diff_le_one (g : Fin N × Fin N → ℝ) : |I₁ g - I₂ g| ≤ 1 := by
    have hmem (ρ : Measure ℝ) [IsProbabilityMeasure ρ] :
        0 ≤ ∫ s, F (Function.update g (a, a) s) ∂ρ ∧
        ∫ s, F (Function.update g (a, a) s) ∂ρ ≤ 1 := by
      have hint_s : Integrable (fun s : ℝ ↦ F (Function.update g (a, a) s)) ρ :=
        Integrable.of_bound (hupd_cont.comp (continuous_const.prodMk continuous_id)
          ).aestronglyMeasurable 1 (Eventually.of_forall fun s ↦ by
            have hIcc := edgeCutoff_mem_Icc (smoothedCount (E.mat (Function.update g (a, a) s))
              E₁ E₂ η)
            rw [Real.norm_eq_abs, abs_of_nonneg hIcc.1]; exact hIcc.2)
      refine ⟨integral_nonneg fun s ↦ (edgeCutoff_mem_Icc _).1, ?_⟩
      calc ∫ s, F (Function.update g (a, a) s) ∂ρ ≤ ∫ _s, (1 : ℝ) ∂ρ :=
            integral_mono hint_s (integrable_const 1) fun s ↦ (edgeCutoff_mem_Icc _).2
        _ = 1 := by simp
    have h1m := hmem (ν (a, a))
    have h2m := hmem μ
    rw [abs_le]; constructor <;> linarith
  have hI_good (g : Fin N × Fin N → ℝ) (hg : g ∈ G) :
      |I₁ g - I₂ g| ≤
        2048 * edgeCutoffDerivMax * β * ((∫ x, x ^ 2 ∂(ν (a, a))) + (∫ x, x ^ 2 ∂μ)) := by
    obtain ⟨s_w, hs_w, hgw⟩ := exists_mem_of_mem_goodRest1 hg
    have hloc : ∀ Ev ∈ ({E₁, E₂} : Finset ℝ),
        ‖E.res (Function.update g (a, a) s_w) ((Ev : ℂ) + (η : ℂ) * I) a a -
          blockResolvent E.B ((Ev : ℂ) + (η : ℂ) * I) a a‖ ≤ β₀ :=
      fun Ev hEv ↦ hΩ_loc _ hgw Ev hEv
    obtain ⟨hG0_norm, hG0_im⟩ := resolvent_bounds_of_witness1 E hB_norm hE₁ hE₂ hη hη_le
      hβ₀_le hr₀_le hβ_ge hs_w hloc
    set A₀ := E.mat (Function.update g (a, a) 0)
    have hA₀_herm : A₀.IsHermitian := E.isHermitian_mat _
    set B₁ : Matrix (Fin N) (Fin N) ℂ := Matrix.symmElementary a a
    have hB₁_herm : B₁.IsHermitian := Matrix.isHermitian_symmElementary a a
    have hB₁_supp := (symmElementary_supp_and_norm a a).1
    have hB₁_norm := (symmElementary_supp_and_norm a a).2
    have h0 (Ev : ℝ) : Matrix.perturbedResolvent A₀ B₁ ((Ev : ℂ) + (η : ℂ) * I) 0 =
        (A₀ - ((Ev : ℂ) + (η : ℂ) * I) • 1)⁻¹ := by simp [Matrix.perturbedResolvent_def]
    have hG0_off : ∀ Ev ∈ ({E₁, E₂} : Finset ℝ),
        ∀ i ∈ ({a, a} : Finset (Fin N)), ∀ j ∈ ({a, a} : Finset (Fin N)), i ≠ j →
          ‖Matrix.perturbedResolvent A₀ B₁ ((Ev : ℂ) + (η : ℂ) * I) 0 i j‖ ≤ β := by
      intro Ev _ i hi j hj hij
      simp only [Finset.mem_insert, Finset.mem_singleton, or_self] at hi hj
      exact absurd (hi.trans hj.symm) hij
    set φ := fun s : ℝ ↦ gueEdgeCut (smoothedCount (A₀ + s • B₁) E₁ E₂ η)
    have hφ_eq (s : ℝ) : F (Function.update g (a, a) s) = φ s := by
      simp only [F, φ, A₀, B₁, EdgeEnsembleHyp.mat_def, hermOfCoord_update_diag_eq g a s]
      congr 2; abel
    have hstep (ρ : Measure ℝ) [IsProbabilityMeasure ρ]
        (hρ_zero : ∫ s, s ∂ρ = 0) (hρ_bdd : ∀ᵐ s ∂ρ, |s| ≤ τ) :
        |(∫ s, F (Function.update g (a, a) s) ∂ρ) - φ 0| ≤
          2048 * edgeCutoffDerivMax * β * ∫ s, s ^ 2 ∂ρ := by
      simp_rw [hφ_eq]
      have hφ_int : Integrable φ ρ := by
        have hcont : Continuous φ := by
          have : φ = fun s ↦ F (Function.update g (a, a) s) := funext fun s ↦ (hφ_eq s).symm
          rw [this]; exact hupd_cont.comp (continuous_const.prodMk continuous_id)
        exact Integrable.of_bound hcont.aestronglyMeasurable 1 (Eventually.of_forall fun s ↦ by
          have hIcc := edgeCutoff_mem_Icc (smoothedCount (A₀ + s • B₁) E₁ E₂ η)
          rw [Real.norm_eq_abs, abs_of_nonneg hIcc.1]; exact hIcc.2)
      have hid_int : Integrable (fun s : ℝ ↦ s) ρ :=
        Integrable.of_bound continuous_id.aestronglyMeasurable τ
          (by filter_upwards [hρ_bdd] with s hs; simpa [Real.norm_eq_abs] using hs)
      have hsq_int : Integrable (fun s : ℝ ↦ s ^ 2) ρ :=
        Integrable.of_bound (continuous_pow 2).aestronglyMeasurable (τ ^ 2)
          (by filter_upwards [hρ_bdd] with s hs
              rw [Real.norm_eq_abs, abs_of_nonneg (sq_nonneg s), ← sq_abs s]
              exact pow_le_pow_left₀ (abs_nonneg s) hs 2)
      have hlin_int : Integrable (fun s : ℝ ↦ φ 0 + deriv φ 0 * s) ρ :=
        (integrable_const _).add (hid_int.const_mul _)
      have hlin_eq : ∫ s, (φ 0 + deriv φ 0 * s) ∂ρ = φ 0 := by
        rw [integral_add (integrable_const _) (hid_int.const_mul _), integral_const_mul,
          hρ_zero, mul_zero, add_zero, integral_const, probReal_univ, one_smul]
      rw [← hlin_eq, ← integral_sub hφ_int hlin_int]
      have hae_bd : ∀ᵐ s ∂ρ, |φ s - (φ 0 + deriv φ 0 * s)| ≤
          2048 * edgeCutoffDerivMax * β * s ^ 2 := by
        filter_upwards [hρ_bdd] with s hs
        exact abs_edgeCutoff_smoothedCount_taylor2_le hA₀_herm hB₁_herm a a hB₁_supp hB₁_norm
          E₁ E₂ hη.ne' hβ_nn hβ_le
          (fun Ev hEv ↦ by simpa [h0] using hG0_norm Ev hEv)
          (fun Ev hEv ↦ by simpa [h0] using hG0_im Ev hEv) hG0_off (hs.trans hτ_le)
      calc |∫ s, (φ s - (φ 0 + deriv φ 0 * s)) ∂ρ|
          ≤ ∫ s, |φ s - (φ 0 + deriv φ 0 * s)| ∂ρ := abs_integral_le_integral_abs
        _ ≤ ∫ s, 2048 * edgeCutoffDerivMax * β * s ^ 2 ∂ρ :=
            integral_mono_ae (hφ_int.sub hlin_int).abs (hsq_int.const_mul _) hae_bd
        _ = 2048 * edgeCutoffDerivMax * β * ∫ s, s ^ 2 ∂ρ := integral_const_mul _ _
    have hs1 := hstep (ν (a, a)) (by rw [hν_eq]; exact E.hν_zero (a, a)) hν_bdd
    have hs2 := hstep μ hμ_zero hμ_bdd
    have hsp : I₁ g - I₂ g = (I₁ g - φ 0) - (I₂ g - φ 0) := by ring
    rw [hsp]
    calc |(I₁ g - φ 0) - (I₂ g - φ 0)| ≤ |I₁ g - φ 0| + |I₂ g - φ 0| := abs_sub _ _
      _ ≤ 2048 * edgeCutoffDerivMax * β * (∫ x, x ^ 2 ∂(ν (a, a))) +
            2048 * edgeCutoffDerivMax * β * (∫ x, x ^ 2 ∂μ) := add_le_add hs1 hs2
      _ = _ := by ring
  set C_g : ℝ := 2048 * edgeCutoffDerivMax * β * ((∫ x, x ^ 2 ∂(ν (a, a))) + (∫ x, x ^ 2 ∂μ))
  have hpt_all (g : Fin N × Fin N → ℝ) :
      |I₁ g - I₂ g| ≤ Gᶜ.indicator (fun _ ↦ (1 : ℝ)) g + C_g := by
    by_cases hg : g ∈ G
    · rw [Set.indicator_of_notMem (Set.notMem_compl_iff.mpr hg), zero_add]
      exact hI_good g hg
    · rw [Set.indicator_of_mem (Set.mem_compl hg)]
      have hCg_nn : 0 ≤ C_g := by
        have hM := edgeCutoffDerivMax_pos.le
        have h1' : 0 ≤ ∫ x, x ^ 2 ∂(ν (a, a)) := integral_nonneg fun x ↦ sq_nonneg x
        have h2' : 0 ≤ ∫ x, x ^ 2 ∂μ := integral_nonneg fun x ↦ sq_nonneg x
        positivity
      linarith [hI_diff_le_one g]
  rw [h1, h2, ← integral_sub hI₁_int hI₂_int]
  calc |∫ g, (I₁ g - I₂ g) ∂(Measure.pi ν)|
      ≤ ∫ g, |I₁ g - I₂ g| ∂(Measure.pi ν) := abs_integral_le_integral_abs
    _ ≤ ∫ g, (Gᶜ.indicator (fun _ ↦ (1 : ℝ)) g + C_g) ∂(Measure.pi ν) :=
        integral_mono (hI₁_int.sub hI₂_int).abs
          ((integrable_const (1 : ℝ)).indicator hG_meas.compl |>.add (integrable_const C_g))
          hpt_all
    _ = (Measure.pi ν).real Gᶜ + C_g := by
        rw [integral_add ((integrable_const (1 : ℝ)).indicator hG_meas.compl)
              (integrable_const C_g),
          integral_indicator_const _ hG_meas.compl, smul_eq_mul, mul_one, integral_const,
          probReal_univ, one_smul]
    _ ≤ 2 * (Measure.pi ν).real Ωᶜ + C_g := by linarith

/-- Single-step diagonal coordinate swap bound (order 2 Taylor, no diagonal variance matching
required). Works for both non-block and block diagonal entries. -/
theorem abs_integral_singleDiagSwap_le {N : ℕ} {c₁ c₂ c₃ ε C_B C_M C_v C_4 : ℝ}
    (E : EdgeEnsembleHyp N c₁ c₂ c₃ ε C_B C_M C_v C_4)
    (hB_norm : ‖E.B‖ ≤ 1 / 16)
    {E₁ E₂ η β₀ r₀ β τ : ℝ}
    (hE₁ : |E₁ - 2| ≤ 1 / 200) (hE₂ : |E₂ - 2| ≤ 1 / 200) (hη : 0 < η) (hη_le : η ≤ 1 / 200)
    (hβ_nn : 0 ≤ β) (hβ_le : β ≤ 1) (hβ₀_le : β₀ ≤ 1 / 4)
    (hr₀_le : 32 * r₀ ≤ 1 / 4) (hτ_le : τ ≤ 1 / 16)
    (hβ_ge : ∀ Ev ∈ ({E₁, E₂} : Finset ℝ),
      2 * (η + Real.sqrt ‖((Ev : ℂ) + (η : ℂ) * I) - 2‖) + β₀ + 32 * r₀ ≤ β)
    (a : Fin N) (μ : Measure ℝ) [IsProbabilityMeasure μ]
    (hμ_zero : ∫ x, x ∂μ = 0)
    (hν_bdd : ∀ᵐ x ∂(E.ν (a, a)), |x| ≤ τ) (hμ_bdd : ∀ᵐ x ∂μ, |x| ≤ τ)
    (hr₀_prob : 1 / 2 ≤ (E.ν (a, a)).real {x : ℝ | |x| ≤ r₀})
    {Ω : Set (Fin N × Fin N → ℝ)} (hΩ_meas : MeasurableSet Ω)
    (hΩ_loc : ∀ g ∈ Ω, ∀ Ev ∈ ({E₁, E₂} : Finset ℝ),
      ‖E.res g ((Ev : ℂ) + (η : ℂ) * I) a a -
        blockResolvent E.B ((Ev : ℂ) + (η : ℂ) * I) a a‖ ≤ β₀) :
    let F := fun g : Fin N × Fin N → ℝ ↦ gueEdgeCut (smoothedCount (E.mat g) E₁ E₂ η)
    |∫ g, F g ∂(Measure.pi E.ν) - ∫ g, F g ∂(Measure.pi (Function.update E.ν (a, a) μ))| ≤
      2 * (Measure.pi E.ν).real Ωᶜ +
      2048 * edgeCutoffDerivMax * β * ((∫ x, x ^ 2 ∂(E.ν (a, a))) + (∫ x, x ^ 2 ∂μ)) :=
  @abs_integral_singleDiagSwap_aux N c₁ c₂ c₃ ε C_B C_M C_v C_4 E E.ν E.hν_prob rfl hB_norm
    E₁ E₂ η β₀ r₀ β τ hE₁ hE₂ hη hη_le hβ_nn hβ_le hβ₀_le hr₀_le hτ_le hβ_ge a μ _ hμ_zero
    hν_bdd hμ_bdd hr₀_prob Ω hΩ_meas hΩ_loc

end

end ProbabilityTheory
