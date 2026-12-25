module

public import PaperLib.Probability.Independence.CesaroStrongLaw.Summation
public import Mathlib.Analysis.InnerProductSpace.PiL2
public import Mathlib.Analysis.Normed.Lp.MeasurableSpace
public import Mathlib.MeasureTheory.Integral.Bochner.Basic

public import Mathlib.Probability.ProductMeasure
public import TauCeti.Probability.Distributions.Rademacher.Basic

import PaperLib.Probability.Independence.KolmogorovMaximal.OneSeries
import PaperLib.Probability.Independence.Kronecker
import Mathlib.Analysis.PSeries
import Mathlib.Probability.Independence.InfinitePi

/-!
# Kolmogorov's Variance-Criterion Strong Law of Large Numbers

Kolmogorov's strong law of large numbers for mutually independent, not necessarily identically
distributed random variables with finite second moments satisfying the weighted variance
summability criterion $\sum_{k \ge 1} \mathrm{Var}(X_k) / b_k^2 < \infty$:

1. **General weight sequence in $\mathbb{R}^d$** (`EuclideanSpace ℝ (Fin d)`): combining the
   Khinchin–Kolmogorov one-series theorem
   (`ProbabilityTheory.ae_exists_tendsto_sum_range_of_summable_norm_sq`) on the rescaled series
   $X_k / b_k$ with Kronecker's deterministic lemma in real normed spaces
   (`ProbabilityTheory.tendsto_sum_range_div_atTop_of_summable` and its inclusive `range (n + 1)`
   variant `ProbabilityTheory.tendsto_sum_range_succ_div_atTop_of_summable`) yields
   $(b_n)^{-1} \sum_{k < n} X_k \to 0$ almost surely for any positive monotone diverging weight
   sequence $b_n \uparrow \infty$.
2. **Real-valued specializations and 1-indexed Cesàro averages (`[SeSi94, Theorem 2.3.10]`)**:
   both centered and uncentered forms on `PaperLib.ProbabilityTheory.cesaroMean` with either exact
   variance $\sum \mathrm{Var}(X_k) / k^2 < \infty$ or second-moment $\sum \mathbb{E}[X_k^2] /
   k^2 < \infty$ criteria, together with limit transfer when the Cesàro means of expectations
   converge.
3. **Unbounded positive witness and sharpness counterexample**: on an infinite Rademacher product
   space, $X_k = k^{1/4} \varepsilon_k$ is uniformly unbounded yet satisfies Kolmogorov's variance
   criterion and converges to $0$ in Cesàro mean almost surely, whereas $X_k = k \varepsilon_k$
   is independent, centered, and in $L^2$ yet fails $\sum \mathrm{Var}(X_k) / k^2 < \infty$ and
   fails to converge almost everywhere.

## Main declarations

* `PaperLib.ProbabilityTheory.ae_tendsto_inv_smul_sum_range_zero_of_summable_norm_sq_div`,
  `PaperLib.ProbabilityTheory.ae_tendsto_inv_smul_sum_range_succ_zero_of_summable_norm_sq_div`:
  general-weight Kolmogorov strong law in `EuclideanSpace ℝ (Fin d)`.
* `PaperLib.ProbabilityTheory.ae_tendsto_inv_mul_sum_range_zero_of_summable_sq_div`,
  `PaperLib.ProbabilityTheory.ae_tendsto_inv_mul_sum_range_succ_zero_of_summable_sq_div`:
  general-weight Kolmogorov strong law on `ℝ`.
* `PaperLib.ProbabilityTheory.integral_sq_sub_mean_le`,
  `PaperLib.ProbabilityTheory.ae_tendsto_cesaroMean_zero_of_summable_sq_div_of_succ`,
  `PaperLib.ProbabilityTheory.ae_tendsto_cesaroMean_zero_of_summable_sq_div`,
  `PaperLib.ProbabilityTheory.ae_tendsto_cesaroMean_sub_mean_zero_of_summable_var_div`,
  `PaperLib.ProbabilityTheory.ae_tendsto_cesaroMean_sub_mean_zero_of_summable_sq_div`,
  `PaperLib.ProbabilityTheory.ae_tendsto_cesaroMean_of_tendsto_mean_of_summable_var_div`,
  `PaperLib.ProbabilityTheory.ae_tendsto_cesaroMean_of_tendsto_mean_of_summable_sq_div`:
  1-indexed Cesàro strong laws (`[SeSi94, Theorem 2.3.10]`).
* `PaperLib.ProbabilityTheory.rademacher_mul_not_summable_var_div`,
  `PaperLib.ProbabilityTheory.exists_kolmogorov_slln_counterexample_div_variance`:
  variance-criterion sharpness counterexample.

## References

* Julio Backhoff-Veraguas, Clara Unterberger, *On the specific relative entropy between
  martingale diffusions on the line*, arXiv:2207.03312 (2022) (source licensed under CC BY 4.0).
-/

public section

open Filter Finset MeasureTheory
open scoped ENNReal NNReal Topology

namespace PaperLib.ProbabilityTheory
open _root_.ProbabilityTheory

/-! ### 1. General-weight Kolmogorov SLLN in `EuclideanSpace ℝ (Fin d)` and `ℝ` -/

section EuclideanKolmogorov

private lemma ae_exists_tendsto_sum_range_inv_smul {Ω : Type*} {mΩ : MeasurableSpace Ω}
    {μ : Measure Ω} [IsProbabilityMeasure μ] {d : ℕ}
    {X : ℕ → Ω → EuclideanSpace ℝ (Fin d)} (hind : iIndepFun X μ)
    (hLp : ∀ k, MemLp (X k) 2 μ) (hmean : ∀ k, ∫ ω, X k ω ∂μ = 0)
    {b : ℕ → ℝ} (hb0 : 0 < b 0) (hb_mono : Monotone b)
    (hsum : Summable (fun k ↦ (∫ ω, ‖X k ω‖ ^ 2 ∂μ) / b k ^ 2)) :
    ∀ᵐ ω ∂μ, ∃ S : EuclideanSpace ℝ (Fin d),
      Tendsto (fun N ↦ ∑ k ∈ Finset.range N, (b k)⁻¹ • X k ω) atTop (𝓝 S) := by
  let Y : ℕ → Ω → EuclideanSpace ℝ (Fin d) := fun k ω ↦ (b k)⁻¹ • X k ω
  have hindY : iIndepFun Y μ :=
    hind.comp (fun k v ↦ (b k)⁻¹ • v) fun _ ↦ measurable_const_smul _
  have hLpY (k : ℕ) : MemLp (Y k) 2 μ := (hLp k).const_smul (b k)⁻¹
  have hmeanY (k : ℕ) : ∫ ω, Y k ω ∂μ = 0 := by
    simp [Y, integral_smul, hmean k]
  have hsumY : Summable (fun k ↦ ∫ ω, ‖Y k ω‖ ^ 2 ∂μ) := by
    refine hsum.congr fun k ↦ ?_
    have hbk_pos : 0 < b k := hb0.trans_le (hb_mono (Nat.zero_le k))
    have hpt : (fun ω ↦ ‖Y k ω‖ ^ 2) = fun ω ↦ (b k ^ 2)⁻¹ * ‖X k ω‖ ^ 2 := by
      ext ω
      dsimp only [Y]
      rw [norm_smul, Real.norm_of_nonneg (inv_nonneg.mpr hbk_pos.le), mul_pow, inv_pow]
    rw [hpt, integral_const_mul, div_eq_inv_mul]
  exact ae_exists_tendsto_sum_range_of_summable_norm_sq hindY hLpY hmeanY hsumY

/-- **General-weight Kolmogorov strong law of large numbers in `EuclideanSpace ℝ (Fin d)`**
(exclusive `range n` form): if `(X_k)` are mutually independent, centered, square-integrable
random vectors and `(b_k)` is monotone with `0 < b_0`, `b_k → +∞`, and
`∑ k, E[‖X_k‖^2] / b_k^2 < ∞`, then `(b_n)⁻¹ • ∑ k < n, X_k → 0` almost surely. -/
theorem ae_tendsto_inv_smul_sum_range_zero_of_summable_norm_sq_div
    {Ω : Type*} {mΩ : MeasurableSpace Ω} {μ : Measure Ω} [IsProbabilityMeasure μ] {d : ℕ}
    {X : ℕ → Ω → EuclideanSpace ℝ (Fin d)} (hind : iIndepFun X μ)
    (hLp : ∀ k, MemLp (X k) 2 μ) (hmean : ∀ k, ∫ ω, X k ω ∂μ = 0)
    {b : ℕ → ℝ} (hb0 : 0 < b 0) (hb_mono : Monotone b) (hb_top : Tendsto b atTop atTop)
    (hsum : Summable (fun k ↦ (∫ ω, ‖X k ω‖ ^ 2 ∂μ) / b k ^ 2)) :
    ∀ᵐ ω ∂μ, Tendsto (fun n ↦ (b n)⁻¹ • ∑ k ∈ Finset.range n, X k ω) atTop (𝓝 0) := by
  filter_upwards [ae_exists_tendsto_sum_range_inv_smul hind hLp hmean hb0 hb_mono hsum]
    with ω hS
  exact tendsto_sum_range_div_atTop_of_summable hb_mono hb_top hS

/-- **General-weight Kolmogorov strong law of large numbers in `EuclideanSpace ℝ (Fin d)`**
(inclusive `range (n + 1)` form). -/
theorem ae_tendsto_inv_smul_sum_range_succ_zero_of_summable_norm_sq_div
    {Ω : Type*} {mΩ : MeasurableSpace Ω} {μ : Measure Ω} [IsProbabilityMeasure μ] {d : ℕ}
    {X : ℕ → Ω → EuclideanSpace ℝ (Fin d)} (hind : iIndepFun X μ)
    (hLp : ∀ k, MemLp (X k) 2 μ) (hmean : ∀ k, ∫ ω, X k ω ∂μ = 0)
    {b : ℕ → ℝ} (hb0 : 0 < b 0) (hb_mono : Monotone b) (hb_top : Tendsto b atTop atTop)
    (hsum : Summable (fun k ↦ (∫ ω, ‖X k ω‖ ^ 2 ∂μ) / b k ^ 2)) :
    ∀ᵐ ω ∂μ, Tendsto (fun n ↦ (b n)⁻¹ • ∑ k ∈ Finset.range (n + 1), X k ω) atTop (𝓝 0) := by
  filter_upwards [ae_exists_tendsto_sum_range_inv_smul hind hLp hmean hb0 hb_mono hsum]
    with ω hS
  exact tendsto_sum_range_succ_div_atTop_of_summable hb_mono hb_top hS

end EuclideanKolmogorov

section RealKolmogorov

private def toEuclidOne : ℝ ≃ₗᵢ[ℝ] EuclideanSpace ℝ (Fin 1) where
  toFun r := WithLp.toLp 2 (fun _ ↦ r)
  invFun v := v.ofLp 0
  left_inv _ := rfl
  right_inv v := by
    ext i
    rw [Fin.eq_zero i]
  map_add' _ _ := rfl
  map_smul' _ _ := rfl
  norm_map' r := by
    rw [EuclideanSpace.norm_eq]
    simp only [Finset.univ_unique, Fin.default_eq_zero, Fin.isValue, Finset.sum_singleton]
    change √(‖r‖ ^ 2) = |r|
    rw [Real.norm_eq_abs, sq_abs, Real.sqrt_sq_eq_abs]

private lemma toEuclidOne_norm_sq (r : ℝ) : ‖toEuclidOne r‖ ^ 2 = r ^ 2 := by
  rw [toEuclidOne.norm_map, Real.norm_eq_abs, sq_abs]

private lemma memLp_toEuclidOne {Ω : Type*} {_mΩ : MeasurableSpace Ω} {μ : Measure Ω}
    {X : Ω → ℝ} (hX : MemLp X 2 μ) :
    MemLp (fun ω ↦ toEuclidOne (X ω)) 2 μ :=
  toEuclidOne.toContinuousLinearEquiv.toContinuousLinearMap.comp_memLp' hX

private lemma integral_toEuclidOne_eq_zero {Ω : Type*} {mΩ : MeasurableSpace Ω}
    {μ : Measure Ω} {X : Ω → ℝ} (hX : MemLp X 2 μ) (hmean : ∫ ω, X ω ∂μ = 0)
    [IsFiniteMeasure μ] :
    ∫ ω, toEuclidOne (X ω) ∂μ = 0 := by
  have hint : Integrable X μ := hX.integrable one_le_two
  change ∫ ω, toEuclidOne.toContinuousLinearEquiv.toContinuousLinearMap (X ω) ∂μ = 0
  rw [ContinuousLinearMap.integral_comp_comm _ hint, hmean, map_zero]

/-- **General-weight Kolmogorov strong law of large numbers on `ℝ`** (exclusive `range n` form).
-/
theorem ae_tendsto_inv_mul_sum_range_zero_of_summable_sq_div
    {Ω : Type*} {mΩ : MeasurableSpace Ω} {μ : Measure Ω} [IsProbabilityMeasure μ]
    {X : ℕ → Ω → ℝ} (hind : iIndepFun X μ) (hLp : ∀ k, MemLp (X k) 2 μ)
    (hmean : ∀ k, ∫ ω, X k ω ∂μ = 0)
    {b : ℕ → ℝ} (hb0 : 0 < b 0) (hb_mono : Monotone b) (hb_top : Tendsto b atTop atTop)
    (hsum : Summable (fun k ↦ (∫ ω, (X k ω) ^ 2 ∂μ) / b k ^ 2)) :
    ∀ᵐ ω ∂μ, Tendsto (fun n ↦ (b n)⁻¹ * ∑ k ∈ Finset.range n, X k ω) atTop (𝓝 0) := by
  let Y : ℕ → Ω → EuclideanSpace ℝ (Fin 1) := fun k ω ↦ toEuclidOne (X k ω)
  have hindY : iIndepFun Y μ :=
    hind.comp (fun _ ↦ toEuclidOne) fun _ ↦ toEuclidOne.continuous.measurable
  have hLpY (k : ℕ) : MemLp (Y k) 2 μ := memLp_toEuclidOne (hLp k)
  have hmeanY (k : ℕ) : ∫ ω, Y k ω ∂μ = 0 := integral_toEuclidOne_eq_zero (hLp k) (hmean k)
  have hsumY : Summable (fun k ↦ (∫ ω, ‖Y k ω‖ ^ 2 ∂μ) / b k ^ 2) :=
    hsum.congr fun k ↦ by simp_rw [Y, toEuclidOne_norm_sq]
  filter_upwards [ae_tendsto_inv_smul_sum_range_zero_of_summable_norm_sq_div
    hindY hLpY hmeanY hb0 hb_mono hb_top hsumY] with ω hω
  have hproj := toEuclidOne.symm.continuous.continuousAt.tendsto.comp hω
  refine hproj.congr' (Eventually.of_forall fun n ↦ ?_)
  dsimp only [Function.comp_def]
  rw [map_smul, map_sum]
  simp [Y, smul_eq_mul]

/-- **General-weight Kolmogorov strong law of large numbers on `ℝ`** (inclusive `range (n + 1)`
form). -/
theorem ae_tendsto_inv_mul_sum_range_succ_zero_of_summable_sq_div
    {Ω : Type*} {mΩ : MeasurableSpace Ω} {μ : Measure Ω} [IsProbabilityMeasure μ]
    {X : ℕ → Ω → ℝ} (hind : iIndepFun X μ) (hLp : ∀ k, MemLp (X k) 2 μ)
    (hmean : ∀ k, ∫ ω, X k ω ∂μ = 0)
    {b : ℕ → ℝ} (hb0 : 0 < b 0) (hb_mono : Monotone b) (hb_top : Tendsto b atTop atTop)
    (hsum : Summable (fun k ↦ (∫ ω, (X k ω) ^ 2 ∂μ) / b k ^ 2)) :
    ∀ᵐ ω ∂μ, Tendsto (fun n ↦ (b n)⁻¹ * ∑ k ∈ Finset.range (n + 1), X k ω) atTop (𝓝 0) := by
  let Y : ℕ → Ω → EuclideanSpace ℝ (Fin 1) := fun k ω ↦ toEuclidOne (X k ω)
  have hindY : iIndepFun Y μ :=
    hind.comp (fun _ ↦ toEuclidOne) fun _ ↦ toEuclidOne.continuous.measurable
  have hLpY (k : ℕ) : MemLp (Y k) 2 μ := memLp_toEuclidOne (hLp k)
  have hmeanY (k : ℕ) : ∫ ω, Y k ω ∂μ = 0 := integral_toEuclidOne_eq_zero (hLp k) (hmean k)
  have hsumY : Summable (fun k ↦ (∫ ω, ‖Y k ω‖ ^ 2 ∂μ) / b k ^ 2) :=
    hsum.congr fun k ↦ by simp_rw [Y, toEuclidOne_norm_sq]
  filter_upwards [ae_tendsto_inv_smul_sum_range_succ_zero_of_summable_norm_sq_div
    hindY hLpY hmeanY hb0 hb_mono hb_top hsumY] with ω hω
  have hproj := toEuclidOne.symm.continuous.continuousAt.tendsto.comp hω
  refine hproj.congr' (Eventually.of_forall fun n ↦ ?_)
  dsimp only [Function.comp_def]
  rw [map_smul, map_sum]
  simp [Y, smul_eq_mul]

end RealKolmogorov

/-! ### 2. Classical 1-indexed Cesàro Kolmogorov SLLN (`[SeSi94, Theorem 2.3.10]`) -/

section CesaroKolmogorov

private lemma sum_Icc_one_eq_sum_range_succ {α : Type*} [AddCommMonoid α] (f : ℕ → α) (n : ℕ) :
    ∑ l ∈ Finset.Icc 1 n, f l = ∑ k ∈ Finset.range n, f (k + 1) := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [Finset.sum_Icc_succ_top (Nat.le_add_left 1 n), ih, Finset.sum_range_succ]

private lemma tendsto_natCast_add_one_div_natCast :
    Tendsto (fun n : ℕ ↦ ((n : ℝ) + 1) / (n : ℝ)) atTop (𝓝 1) := by
  have hinv : Tendsto (fun n : ℕ ↦ (1 : ℝ) + (n : ℝ)⁻¹) atTop (𝓝 1) := by
    simpa using tendsto_const_nhds.add
      (tendsto_inv_atTop_zero.comp (tendsto_natCast_atTop_atTop (R := ℝ)))
  refine hinv.congr' ?_
  filter_upwards [eventually_ge_atTop 1] with n hn
  have hn0 : (n : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
  field_simp [hn0]

/-- On a probability space, the variance $\int (f - \mathbb{E}[f])^2\,\mathrm{d}\mu$ of a
square-integrable random variable is bounded above by its second moment
$\int f^2\,\mathrm{d}\mu$. -/
theorem integral_sq_sub_mean_le {Ω : Type*} {mΩ : MeasurableSpace Ω} {μ : Measure Ω}
    [IsProbabilityMeasure μ] {f : Ω → ℝ} (hf : MemLp f 2 μ) :
    ∫ ω, (f ω - ∫ ω', f ω' ∂μ) ^ 2 ∂μ ≤ ∫ ω, (f ω) ^ 2 ∂μ := by
  set c : ℝ := ∫ ω', f ω' ∂μ
  have hint : Integrable f μ := hf.integrable one_le_two
  have hf2 : Integrable (fun ω ↦ (f ω) ^ 2) μ := hf.integrable_sq
  have hfc : Integrable (fun ω ↦ 2 * c * f ω) μ := hint.const_mul (2 * c)
  have hfsub : Integrable (fun ω ↦ (f ω) ^ 2 - 2 * c * f ω) μ := hf2.sub hfc
  have hsub : (fun ω ↦ (f ω - c) ^ 2) =
      fun ω ↦ ((f ω) ^ 2 - 2 * c * f ω) + c ^ 2 := by
    ext ω; ring
  rw [hsub, integral_add hfsub (integrable_const _), integral_sub hf2 hfc,
    integral_const_mul, integral_const, smul_eq_mul, probReal_univ, one_mul]
  linarith [sq_nonneg c]

/-- **Kolmogorov's variance-criterion SLLN** (1-indexed shifted-independence centered form): if
`(Y (k + 1))` are mutually independent, centered, and square-integrable for `k ≥ 1`, and
`∑ k ≥ 1, E[Y_k^2] / k^2 < ∞`, then `cesaroMean (fun l ↦ Y l ω) n → 0` almost surely. -/
theorem ae_tendsto_cesaroMean_zero_of_summable_sq_div_of_succ
    {Ω : Type*} {mΩ : MeasurableSpace Ω} {μ : Measure Ω} [IsProbabilityMeasure μ]
    {Y : ℕ → Ω → ℝ} (hind : iIndepFun (fun k ↦ Y (k + 1)) μ)
    (hLp : ∀ k, 1 ≤ k → MemLp (Y k) 2 μ)
    (hmean : ∀ k, 1 ≤ k → ∫ ω, Y k ω ∂μ = 0)
    (hsum : Summable (fun k : ℕ ↦ (∫ ω, (Y k ω) ^ 2 ∂μ) / (k : ℝ) ^ 2)) :
    ∀ᵐ ω ∂μ, Tendsto (fun n ↦ cesaroMean (fun l ↦ Y l ω) n) atTop (𝓝 0) := by
  let Z : ℕ → Ω → ℝ := fun k ω ↦ Y (k + 1) ω
  let b : ℕ → ℝ := fun k ↦ (k : ℝ) + 1
  have hb0 : 0 < b 0 := by norm_num [b]
  have hb_mono : Monotone b := fun i j hij ↦ by
    dsimp only [b]; exact add_le_add_left (Nat.cast_le.mpr hij) 1
  have hb_top : Tendsto b atTop atTop :=
    (tendsto_natCast_atTop_atTop (R := ℝ)).atTop_add tendsto_const_nhds
  have hsumZ : Summable (fun k ↦ (∫ ω, (Z k ω) ^ 2 ∂μ) / b k ^ 2) := by
    have hshift := (summable_nat_add_iff 1).mpr hsum
    refine hshift.congr fun k ↦ ?_
    dsimp only [Z, b]
    push_cast
    rfl
  filter_upwards [ae_tendsto_inv_mul_sum_range_zero_of_summable_sq_div hind
    (fun k ↦ hLp (k + 1) (Nat.le_add_left 1 k))
    (fun k ↦ hmean (k + 1) (Nat.le_add_left 1 k)) hb0 hb_mono hb_top hsumZ] with ω hω
  have hmul : Tendsto (fun n : ℕ ↦
      (((n : ℝ) + 1) / (n : ℝ)) * ((b n)⁻¹ * ∑ k ∈ Finset.range n, Z k ω)) atTop (𝓝 (1 * 0)) :=
    tendsto_natCast_add_one_div_natCast.mul hω
  rw [mul_zero] at hmul
  refine hmul.congr' ?_
  filter_upwards [eventually_ge_atTop 1] with n hn
  have hn0 : (n : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
  have hbn0 : (b n) ≠ 0 := by dsimp only [b]; positivity
  rw [cesaroMean_real_eq, sum_Icc_one_eq_sum_range_succ]
  dsimp only [Z, b]
  field_simp [hn0, hbn0]

/-- **Kolmogorov's variance-criterion SLLN** (1-indexed centered form): if `(Y_k)_{k ∈ ℕ}` are
mutually independent, centered, and square-integrable for `k ≥ 1`, with
`∑ k ≥ 1, E[Y_k^2] / k^2 < ∞`, then `cesaroMean (fun l ↦ Y l ω) n → 0` almost surely. -/
theorem ae_tendsto_cesaroMean_zero_of_summable_sq_div
    {Ω : Type*} {mΩ : MeasurableSpace Ω} {μ : Measure Ω} [IsProbabilityMeasure μ]
    {Y : ℕ → Ω → ℝ} (hind : iIndepFun Y μ) (hLp : ∀ k, 1 ≤ k → MemLp (Y k) 2 μ)
    (hmean : ∀ k, 1 ≤ k → ∫ ω, Y k ω ∂μ = 0)
    (hsum : Summable (fun k : ℕ ↦ (∫ ω, (Y k ω) ^ 2 ∂μ) / (k : ℝ) ^ 2)) :
    ∀ᵐ ω ∂μ, Tendsto (fun n ↦ cesaroMean (fun l ↦ Y l ω) n) atTop (𝓝 0) :=
  ae_tendsto_cesaroMean_zero_of_summable_sq_div_of_succ
    (hind.precomp fun _ _ h ↦ by omega) hLp hmean hsum

/-- **Kolmogorov's variance-criterion SLLN (Sen–Singer)** (exact variance form):
if `(X_k)` are mutually independent, `X_k ∈ L^2(μ)` for `k ≥ 1`, and
`∑ k ≥ 1, Var(X_k) / k^2 < ∞`, then `(1 / n) ∑_{l = 1}^n (X_l - E[X_l]) → 0` almost surely. -/
theorem ae_tendsto_cesaroMean_sub_mean_zero_of_summable_var_div
    {Ω : Type*} {mΩ : MeasurableSpace Ω} {μ : Measure Ω} [IsProbabilityMeasure μ]
    {X : ℕ → Ω → ℝ} (hind : iIndepFun X μ) (hLp : ∀ k, 1 ≤ k → MemLp (X k) 2 μ)
    (hvar : Summable (fun k : ℕ ↦ (∫ ω, (X k ω - ∫ ω', X k ω' ∂μ) ^ 2 ∂μ) / (k : ℝ) ^ 2)) :
    ∀ᵐ ω ∂μ,
      Tendsto (fun n ↦ cesaroMean (fun l ↦ X l ω - ∫ ω', X l ω' ∂μ) n) atTop (𝓝 0) := by
  let Y : ℕ → Ω → ℝ := fun k ω ↦ X k ω - ∫ ω', X k ω' ∂μ
  have hindY : iIndepFun Y μ :=
    hind.comp (fun k x ↦ x - ∫ ω', X k ω' ∂μ) fun _ ↦ measurable_id.sub_const _
  have hLpY (k : ℕ) (hk : 1 ≤ k) : MemLp (Y k) 2 μ := (hLp k hk).sub (memLp_const _)
  have hmeanY (k : ℕ) (hk : 1 ≤ k) : ∫ ω, Y k ω ∂μ = 0 := by
    have hint : Integrable (X k) μ := (hLp k hk).integrable one_le_two
    dsimp only [Y]
    rw [integral_sub hint (integrable_const _), integral_const, smul_eq_mul, probReal_univ,
      one_mul, sub_self]
  exact ae_tendsto_cesaroMean_zero_of_summable_sq_div hindY hLpY hmeanY hvar

/-- **Kolmogorov's variance-criterion SLLN** (uncentered second-moment form): if `(X_k)` are
mutually independent with `X_k ∈ L^2(μ)` for `k ≥ 1` and `∑ k ≥ 1, E[X_k^2] / k^2 < ∞`, then
`(1 / n) ∑_{l = 1}^n (X_l - E[X_l]) → 0` almost surely. -/
theorem ae_tendsto_cesaroMean_sub_mean_zero_of_summable_sq_div
    {Ω : Type*} {mΩ : MeasurableSpace Ω} {μ : Measure Ω} [IsProbabilityMeasure μ]
    {X : ℕ → Ω → ℝ} (hind : iIndepFun X μ) (hLp : ∀ k, 1 ≤ k → MemLp (X k) 2 μ)
    (hsq : Summable (fun k : ℕ ↦ (∫ ω, (X k ω) ^ 2 ∂μ) / (k : ℝ) ^ 2)) :
    ∀ᵐ ω ∂μ,
      Tendsto (fun n ↦ cesaroMean (fun l ↦ X l ω - ∫ ω', X l ω' ∂μ) n) atTop (𝓝 0) := by
  refine ae_tendsto_cesaroMean_sub_mean_zero_of_summable_var_div hind hLp ?_
  refine hsq.of_nonneg_of_le
    (fun k ↦ div_nonneg (integral_nonneg fun _ ↦ sq_nonneg _) (sq_nonneg _)) fun k ↦ ?_
  rcases Nat.eq_zero_or_pos k with rfl | hk
  · simp
  · exact div_le_div_of_nonneg_right (integral_sq_sub_mean_le (hLp k hk)) (sq_nonneg _)

/-- **Kolmogorov's SLLN with converging mean Cesàro averages** (variance form): if `(X_k)` are
mutually independent, `X_k ∈ L^2(μ)` for `k ≥ 1`, `∑ k ≥ 1, Var(X_k) / k^2 < ∞`, and
`cesaroMean (fun l ↦ ∫ ω', X l ω' ∂μ) n → L`, then `cesaroMean (fun l ↦ X l ω) n → L`
almost surely. -/
theorem ae_tendsto_cesaroMean_of_tendsto_mean_of_summable_var_div
    {Ω : Type*} {mΩ : MeasurableSpace Ω} {μ : Measure Ω} [IsProbabilityMeasure μ]
    {X : ℕ → Ω → ℝ} {L : ℝ} (hind : iIndepFun X μ) (hLp : ∀ k, 1 ≤ k → MemLp (X k) 2 μ)
    (hvar : Summable (fun k : ℕ ↦ (∫ ω, (X k ω - ∫ ω', X k ω' ∂μ) ^ 2 ∂μ) / (k : ℝ) ^ 2))
    (hmean_lim : Tendsto (fun n ↦ cesaroMean (fun l ↦ ∫ ω', X l ω' ∂μ) n) atTop (𝓝 L)) :
    ∀ᵐ ω ∂μ, Tendsto (fun n ↦ cesaroMean (fun l ↦ X l ω) n) atTop (𝓝 L) := by
  filter_upwards [ae_tendsto_cesaroMean_sub_mean_zero_of_summable_var_div hind hLp hvar] with ω hω
  have hadd := hω.add hmean_lim
  rw [zero_add] at hadd
  refine hadd.congr fun n ↦ ?_
  change cesaroMean ((fun l ↦ X l ω) - (fun l ↦ ∫ ω', X l ω' ∂μ)) n +
      cesaroMean (fun l ↦ ∫ ω', X l ω' ∂μ) n = cesaroMean (fun l ↦ X l ω) n
  rw [cesaroMean_sub, sub_add_cancel]

/-- **Kolmogorov's SLLN with converging mean Cesàro averages** (second-moment form). -/
theorem ae_tendsto_cesaroMean_of_tendsto_mean_of_summable_sq_div
    {Ω : Type*} {mΩ : MeasurableSpace Ω} {μ : Measure Ω} [IsProbabilityMeasure μ]
    {X : ℕ → Ω → ℝ} {L : ℝ} (hind : iIndepFun X μ) (hLp : ∀ k, 1 ≤ k → MemLp (X k) 2 μ)
    (hsq : Summable (fun k : ℕ ↦ (∫ ω, (X k ω) ^ 2 ∂μ) / (k : ℝ) ^ 2))
    (hmean_lim : Tendsto (fun n ↦ cesaroMean (fun l ↦ ∫ ω', X l ω' ∂μ) n) atTop (𝓝 L)) :
    ∀ᵐ ω ∂μ, Tendsto (fun n ↦ cesaroMean (fun l ↦ X l ω) n) atTop (𝓝 L) := by
  refine ae_tendsto_cesaroMean_of_tendsto_mean_of_summable_var_div hind hLp ?_ hmean_lim
  refine hsq.of_nonneg_of_le
    (fun k ↦ div_nonneg (integral_nonneg fun _ ↦ sq_nonneg _) (sq_nonneg _)) fun k ↦ ?_
  rcases Nat.eq_zero_or_pos k with rfl | hk
  · simp
  · exact div_le_div_of_nonneg_right (integral_sq_sub_mean_le (hLp k hk)) (sq_nonneg _)

end CesaroKolmogorov

/-! ### 3. Unbounded positive witness and variance-criterion sharpness counterexample -/

section Witnesses

private noncomputable def rademacherSeqMeasure : Measure (ℕ → ℝ) :=
  Measure.infinitePi fun _ : ℕ ↦ TauCeti.Probability.rademacherMeasure

private lemma rademacherSeq_props :
    let P := rademacherSeqMeasure
    let Z : ℕ → (ℕ → ℝ) → ℝ := fun k ω ↦ ω k
    IsProbabilityMeasure P ∧ (∀ k, Measurable (Z k)) ∧
      (∀ᵐ ω ∂P, ∀ k : ℕ, |Z k ω| = 1) ∧ (∀ k, ∫ ω, Z k ω ∂P = 0) ∧ iIndepFun Z P := by
  intro P Z
  have hprob : IsProbabilityMeasure P := by dsimp only [P, rademacherSeqMeasure]; infer_instance
  have hmap (k : ℕ) : P.map (Z k) = TauCeti.Probability.rademacherMeasure := by
    dsimp only [P, Z, rademacherSeqMeasure]
    exact Measure.infinitePi_map_eval (fun _ : ℕ ↦ TauCeti.Probability.rademacherMeasure) k
  have hae (k : ℕ) : ∀ᵐ ω ∂P, |Z k ω| = 1 :=
    (TauCeti.Probability.ae_eq_one_or_eq_neg_one_of_map_eq_rademacherMeasure (hmap k)).mono
      fun _ h ↦ by rcases h with h | h <;> simp [h]
  refine ⟨hprob, fun _ ↦ measurable_pi_apply _, ae_all_iff.mpr hae, fun k ↦ ?_,
    iIndepFun_infinitePi (X := fun _ (x : ℝ) ↦ x) fun _ ↦ measurable_id⟩
  change ∫ ω, id (Z k ω) ∂P = 0
  rw [← integral_map (φ := Z k) (f := id) (measurable_pi_apply k).aemeasurable
    aestronglyMeasurable_id, hmap k]
  exact TauCeti.Probability.integral_id_rademacherMeasure

-- **Unbounded positive witness for Kolmogorov's SLLN**: on the infinite Rademacher sequence
-- `Ω = ℕ → ℝ`, taking `X_k(ω) = k ^ (1 / 4) * ω_k` yields mutually independent, centered,
-- unbounded random variables whose variances grow like `√k` (`¬ ∃ B, ∀ k, ∀ᵐ ω, |X_k ω| ≤ B`),
-- yet `∑ E[X_k^2] / k^2 = ∑ k ^ (-3 / 2) < ∞` and `cesaroMean (fun l ↦ X_l ω) n → 0` almost
-- surely.
example :
    ∃ (Ω : Type) (_ : MeasurableSpace Ω) (P : Measure Ω) (_ : IsProbabilityMeasure P)
      (X : ℕ → Ω → ℝ),
      iIndepFun X P ∧ (∀ k, MemLp (X k) 2 P) ∧ (∀ k, ∫ ω, X k ω ∂P = 0) ∧
      (¬ ∃ B : ℝ, ∀ k, ∀ᵐ ω ∂P, |X k ω| ≤ B) ∧
      Summable (fun k : ℕ ↦ (∫ ω, (X k ω) ^ 2 ∂P) / (k : ℝ) ^ 2) ∧
      (∀ᵐ ω ∂P, Tendsto (fun n ↦ cesaroMean (fun l ↦ X l ω) n) atTop (𝓝 0)) := by
  let P := rademacherSeqMeasure
  let X : ℕ → (ℕ → ℝ) → ℝ := fun k ω ↦ (k : ℝ) ^ (1 / 4 : ℝ) * ω k
  obtain ⟨_, hmeas, hunit, hmeanZ, hindZ⟩ := rademacherSeq_props
  have hindX : iIndepFun X P :=
    hindZ.comp (fun k x ↦ (k : ℝ) ^ (1 / 4 : ℝ) * x) fun _ ↦ measurable_const_mul _
  have hbdd_k (k : ℕ) : ∀ᵐ ω ∂P, ‖X k ω‖ ≤ (k : ℝ) ^ (1 / 4 : ℝ) :=
    hunit.mono fun ω hω ↦ by
      rw [Real.norm_eq_abs, abs_mul, hω k, mul_one,
        abs_of_nonneg (Real.rpow_nonneg (Nat.cast_nonneg k) _)]
  have hLpX (k : ℕ) : MemLp (X k) 2 P :=
    MemLp.of_bound ((measurable_const.mul (hmeas k)).aestronglyMeasurable) _ (hbdd_k k)
  have hmeanX (k : ℕ) : ∫ ω, X k ω ∂P = 0 := by
    dsimp only [X]
    rw [integral_const_mul, hmeanZ k, mul_zero]
  have hnot_unif : ¬ ∃ B : ℝ, ∀ k, ∀ᵐ ω ∂P, |X k ω| ≤ B := by
    rintro ⟨B, hB⟩
    obtain ⟨m, hm⟩ := exists_nat_gt ((max B 0) ^ 4)
    have hae : ∀ᵐ ω ∂P, |X m ω| ≤ B ∧ |ω m| = 1 := (hB m).and (hunit.mono fun _ h ↦ h m)
    obtain ⟨ω, hωB, hω1⟩ := hae.exists
    have hval : |X m ω| = (m : ℝ) ^ (1 / 4 : ℝ) := by
      dsimp only [X]
      rw [abs_mul, hω1, mul_one, abs_of_nonneg (Real.rpow_nonneg (Nat.cast_nonneg m) _)]
    have hm_gt : (max B 0) ^ 4 < (m : ℝ) := hm
    have hpow : B < (m : ℝ) ^ (1 / 4 : ℝ) := by
      have h1 : (max B 0) ^ (4 : ℝ) < (m : ℝ) := by
        simpa [Real.rpow_natCast] using hm_gt
      have h2 := Real.rpow_lt_rpow (Real.rpow_nonneg (le_max_right B 0) 4) h1
        (by norm_num : (0 : ℝ) < 1 / 4)
      rw [← Real.rpow_mul (le_max_right B 0), show (4 : ℝ) * (1 / 4 : ℝ) = 1 by norm_num,
        Real.rpow_one] at h2
      exact (le_max_left B 0).trans_lt h2
    linarith
  have hsq_eq (k : ℕ) : ∫ ω, (X k ω) ^ 2 ∂P = (k : ℝ) ^ (1 / 2 : ℝ) := by
    have hae : (fun ω ↦ (X k ω) ^ 2) =ᵐ[P] fun _ ↦ (k : ℝ) ^ (1 / 2 : ℝ) :=
      hunit.mono fun ω hω ↦ by
        dsimp only [X]
        have hsq1 : (ω k) ^ 2 = 1 := by
          calc (ω k) ^ 2 = |ω k| ^ 2 := (sq_abs _).symm
            _ = 1 ^ 2 := by rw [hω k]
            _ = 1 := one_pow 2
        rw [mul_pow, hsq1, mul_one, ← Real.rpow_natCast ((k : ℝ) ^ (1 / 4 : ℝ)) 2,
          ← Real.rpow_mul (Nat.cast_nonneg k)]
        norm_num
    rw [integral_congr_ae hae, integral_const, smul_eq_mul, probReal_univ, one_mul]
  have hsum : Summable (fun k : ℕ ↦ (∫ ω, (X k ω) ^ 2 ∂P) / (k : ℝ) ^ 2) := by
    have hp : Summable (fun k : ℕ ↦ ((k : ℝ) ^ (3 / 2 : ℝ))⁻¹) :=
      Real.summable_nat_rpow_inv.mpr (by norm_num)
    refine hp.congr fun k ↦ ?_
    rcases Nat.eq_zero_or_pos k with rfl | hk
    · simp [hsq_eq 0]
    · have hkpos : (0 : ℝ) < k := Nat.cast_pos.mpr hk
      rw [hsq_eq k, ← Real.rpow_natCast (k : ℝ) 2, ← Real.rpow_sub hkpos,
        ← Real.rpow_neg hkpos.le]
      norm_num
  exact ⟨ℕ → ℝ, inferInstance, P, inferInstance, X, hindX, hLpX, hmeanX, hnot_unif, hsum,
    ae_tendsto_cesaroMean_zero_of_summable_sq_div hindX (fun k _ ↦ hLpX k) (fun k _ ↦ hmeanX k)
      hsum⟩

/-- On the infinite Rademacher product space `Measure.infinitePi (fun _ ↦ rademacherMeasure)`,
the scaled coordinate process `X k ω = (k : ℝ) * ω k` is mutually independent, square-integrable,
and centered, yet has scaled variance `1` for every `k ≥ 1`, fails `∑ Var(X_k) / k^2 < ∞`, and
diverges everywhere in 1-indexed Cesàro mean on a full-measure set. -/
theorem rademacher_mul_not_summable_var_div :
    iIndepFun (fun (k : ℕ) (ω : ℕ → ℝ) ↦ (k : ℝ) * ω k)
        (Measure.infinitePi fun _ : ℕ ↦ TauCeti.Probability.rademacherMeasure) ∧
      (∀ k : ℕ, MemLp (fun ω : ℕ → ℝ ↦ (k : ℝ) * ω k) 2
        (Measure.infinitePi fun _ : ℕ ↦ TauCeti.Probability.rademacherMeasure)) ∧
      (∀ k : ℕ, ∫ ω : ℕ → ℝ, (k : ℝ) * ω k
        ∂(Measure.infinitePi fun _ : ℕ ↦ TauCeti.Probability.rademacherMeasure) = 0) ∧
      (∀ k : ℕ, 1 ≤ k →
        (∫ ω : ℕ → ℝ, ((k : ℝ) * ω k - ∫ ω' : ℕ → ℝ, (k : ℝ) * ω' k
          ∂(Measure.infinitePi fun _ : ℕ ↦ TauCeti.Probability.rademacherMeasure)) ^ 2
          ∂(Measure.infinitePi fun _ : ℕ ↦ TauCeti.Probability.rademacherMeasure)) /
          (k : ℝ) ^ 2 = 1) ∧
      ¬ Summable (fun k : ℕ ↦
        (∫ ω : ℕ → ℝ, ((k : ℝ) * ω k - ∫ ω' : ℕ → ℝ, (k : ℝ) * ω' k
          ∂(Measure.infinitePi fun _ : ℕ ↦ TauCeti.Probability.rademacherMeasure)) ^ 2
          ∂(Measure.infinitePi fun _ : ℕ ↦ TauCeti.Probability.rademacherMeasure)) /
          (k : ℝ) ^ 2) ∧
      ∀ᵐ ω : ℕ → ℝ ∂(Measure.infinitePi fun _ : ℕ ↦ TauCeti.Probability.rademacherMeasure),
        ∀ c : ℝ, ¬ Tendsto (fun n ↦ cesaroMean (fun l ↦ (l : ℝ) * ω l) n) atTop (𝓝 c) := by
  let P := rademacherSeqMeasure
  let X : ℕ → (ℕ → ℝ) → ℝ := fun k ω ↦ (k : ℝ) * ω k
  obtain ⟨_, hmeas, hunit, hmeanZ, hindZ⟩ := rademacherSeq_props
  have hindX : iIndepFun X P :=
    hindZ.comp (fun k x ↦ (k : ℝ) * x) fun _ ↦ measurable_const_mul _
  have hLpX (k : ℕ) : MemLp (X k) 2 P :=
    MemLp.of_bound ((measurable_const.mul (hmeas k)).aestronglyMeasurable) k
      (hunit.mono fun ω hω ↦ by
        rw [Real.norm_eq_abs, abs_mul, hω k, mul_one, abs_of_nonneg (Nat.cast_nonneg k)])
  have hmeanX (k : ℕ) : ∫ ω, X k ω ∂P = 0 := by
    dsimp only [X]
    rw [integral_const_mul, hmeanZ k, mul_zero]
  have hvar_eq (k : ℕ) (hk : 1 ≤ k) :
      (∫ ω, (X k ω - ∫ ω', X k ω' ∂P) ^ 2 ∂P) / (k : ℝ) ^ 2 = 1 := by
    have hk0 : (k : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
    have hae : (fun ω ↦ (X k ω - ∫ ω', X k ω' ∂P) ^ 2) =ᵐ[P] fun _ ↦ (k : ℝ) ^ 2 :=
      hunit.mono fun ω hω ↦ by
        have hsq1 : (ω k) ^ 2 = 1 := by
          calc (ω k) ^ 2 = |ω k| ^ 2 := (sq_abs _).symm
            _ = 1 ^ 2 := by rw [hω k]
            _ = 1 := one_pow 2
        simp [X, hmeanX k, mul_pow, hsq1]
    rw [integral_congr_ae hae, integral_const, smul_eq_mul, probReal_univ, one_mul, div_self]
    exact pow_ne_zero 2 hk0
  have hnsum : ¬ Summable
      (fun k : ℕ ↦ (∫ ω, (X k ω - ∫ ω', X k ω' ∂P) ^ 2 ∂P) / (k : ℝ) ^ 2) := by
    intro hsum
    have ht := hsum.tendsto_atTop_zero
    have hev : ∀ᶠ k in atTop,
        (∫ ω, (X k ω - ∫ ω', X k ω' ∂P) ^ 2 ∂P) / (k : ℝ) ^ 2 = 1 :=
      (eventually_ge_atTop 1).mono fun k hk ↦ hvar_eq k hk
    have h1 := tendsto_nhds_unique (ht.congr' hev) tendsto_const_nhds
    norm_num at h1
  have hdiv : ∀ᵐ ω ∂P, ∀ c : ℝ,
      ¬ Tendsto (fun n ↦ cesaroMean (fun l ↦ X l ω) n) atTop (𝓝 c) := by
    filter_upwards [hunit] with ω hω c hlim
    have hstep : ∀ᶠ n : ℕ in atTop,
        |cesaroMean (fun l ↦ X l ω) (n + 1) -
            ((n : ℝ) / ((n : ℝ) + 1)) * cesaroMean (fun l ↦ X l ω) n| = 1 := by
      filter_upwards [eventually_ge_atTop 1] with n hn
      have hn1 : ((n + 1 : ℕ) : ℝ) ≠ 0 := by positivity
      have hn0 : (n : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
      have hid : cesaroMean (fun l ↦ X l ω) (n + 1) -
          ((n : ℝ) / ((n : ℝ) + 1)) * cesaroMean (fun l ↦ X l ω) n = ω (n + 1) := by
        rw [cesaroMean_real_eq, cesaroMean_real_eq,
          Finset.sum_Icc_succ_top (Nat.le_add_left 1 n)]
        dsimp only [X]
        push_cast
        field_simp [hn1, hn0]
        ring
      rw [hid, hω (n + 1)]
    have hratio : Tendsto (fun n : ℕ ↦ (n : ℝ) / ((n : ℝ) + 1)) atTop (𝓝 1) := by
      have ht : Tendsto (fun n : ℕ ↦ (1 : ℝ) - ((n : ℝ) + 1)⁻¹) atTop (𝓝 1) := by
        simpa using tendsto_const_nhds.sub (tendsto_inv_atTop_zero.comp
          ((tendsto_natCast_atTop_atTop (R := ℝ)).atTop_add tendsto_const_nhds))
      refine ht.congr fun n ↦ ?_
      have hpos : (n : ℝ) + 1 ≠ 0 := by positivity
      field_simp [hpos]
      ring
    have hlim_succ : Tendsto (fun n ↦ cesaroMean (fun l ↦ X l ω) (n + 1)) atTop (𝓝 c) :=
      hlim.comp (tendsto_add_atTop_nat 1)
    have hdiff_zero : Tendsto (fun n ↦
        |cesaroMean (fun l ↦ X l ω) (n + 1) -
            ((n : ℝ) / ((n : ℝ) + 1)) * cesaroMean (fun l ↦ X l ω) n|) atTop (𝓝 0) := by
      simpa [one_mul, sub_self, abs_zero] using (hlim_succ.sub (hratio.mul hlim)).abs
    have hbad := tendsto_nhds_unique (hdiff_zero.congr' hstep) tendsto_const_nhds
    norm_num at hbad
  exact ⟨hindX, hLpX, hmeanX, hvar_eq, hnsum, hdiv⟩

/-- **Sharpness counterexample for Kolmogorov's variance criterion**: on the same infinite
Rademacher sequence `Ω = ℕ → ℝ`, `X_k(ω) = k * ω_k` gives mutually independent, centered,
square-integrable random variables (`MemLp (X_k) 2`), yet `∑ Var(X_k) / k^2 = ∑ 1 = +∞`,
and `cesaroMean (fun l ↦ X_l ω) n` diverges everywhere on a full-measure set. -/
theorem exists_kolmogorov_slln_counterexample_div_variance :
    ∃ (Ω : Type) (_ : MeasurableSpace Ω) (P : Measure Ω) (_ : IsProbabilityMeasure P)
      (X : ℕ → Ω → ℝ),
      iIndepFun X P ∧ (∀ k, MemLp (X k) 2 P) ∧ (∀ k, ∫ ω, X k ω ∂P = 0) ∧
      ¬ Summable (fun k : ℕ ↦ (∫ ω, (X k ω - ∫ ω', X k ω' ∂P) ^ 2 ∂P) / (k : ℝ) ^ 2) ∧
      ∀ᵐ ω ∂P, ∀ c : ℝ, ¬ Tendsto (fun n ↦ cesaroMean (fun l ↦ X l ω) n) atTop (𝓝 c) := by
  obtain ⟨hind, hLp, hmean, _, hnsum, hdiv⟩ := rademacher_mul_not_summable_var_div
  exact ⟨ℕ → ℝ, inferInstance, _, inferInstance, _, hind, hLp, hmean, hnsum, hdiv⟩

end Witnesses

end PaperLib.ProbabilityTheory
