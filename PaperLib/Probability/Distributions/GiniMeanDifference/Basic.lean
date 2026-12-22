module

public import PaperLib.Probability.Exchangeability.Randomization
public import PaperLib.Statistics.Dependence.Correlation
public import TauCeti.Probability.Quantile

import Mathlib.Analysis.SpecialFunctions.Integrals.Basic

/-!
# Gini Mean Difference, Variance–Correlation Bounds, and Quantile Representations

This module develops the foundational theory of the Gini mean difference (GMD) and the Gini index
for real-valued random variables and Borel probability laws on `ℝ`:

1. **Pairwise, Law, and Tuple Gini Mean Difference**: `PaperLib.ProbabilityTheory.pairGiniMeanDiff`,
   `PaperLib.ProbabilityTheory.lawGiniMeanDiff`, `PaperLib.ProbabilityTheory.lawGiniIndex`, and
   `PaperLib.ProbabilityTheory.tupleGiniMeanDiff`, with symmetry, nonnegativity, almost-everywhere
   congruence, affine invariances, order-statistic identities, and reductions under independence
   and exchangeability.
2. **Second-Moment Variance–Correlation Upper Bounds**: centered Jensen / Cauchy–Schwarz bounds for
   `pairGiniMeanDiff` and `tupleGiniMeanDiff` in terms of means, variances, and Pearson correlations
   (`ProbabilityTheory.pearsonCorr`), valid without strict variance-positivity hypotheses, together
   with equal-mean equal-variance and uncorrelated specializations.
3. **Quantile Representation and Barry's $L^p$ Bound**: inverse-transform-sampling formulas via
   `MeasureTheory.Measure.quantile` on `(0, 1)`, Barry's (1985) Hölder $L^p$ upper bounds for
   `1 < p`, the `p = 2` bound `(2 / √3) * √Var[id; μ]`, and exact `1 / 3` uniform `(0, 1)`
   benchmarks.

## Main declarations

* `PaperLib.ProbabilityTheory.pairGiniMeanDiff`, `PaperLib.ProbabilityTheory.lawGiniMeanDiff`,
  `PaperLib.ProbabilityTheory.lawGiniIndex`, `PaperLib.ProbabilityTheory.tupleGiniMeanDiff`:
  pairwise, law, index, and tuple Gini mean differences.
* `PaperLib.ProbabilityTheory.IndepFun.pairGiniMeanDiff_eq_lawGiniMeanDiff`,
  `PaperLib.ProbabilityTheory.IsExchangeable.tupleGiniMeanDiff_eq_pairGiniMeanDiff`,
  `PaperLib.ProbabilityTheory.iIndepFun.tupleGiniMeanDiff_eq_lawGiniMeanDiff`: reductions under
  independence and exchangeability.
* `PaperLib.ProbabilityTheory.pairGiniMeanDiff_le_sqrt_variance_sub_add_abs`,
  `PaperLib.ProbabilityTheory.variance_sub_eq_stdDev_pearsonCorr`,
  `PaperLib.ProbabilityTheory.pairGiniMeanDiff_le_sqrt_var_pearsonCorr_add_abs`,
  `PaperLib.ProbabilityTheory.tupleGiniMeanDiff_le_sum_sqrt_var_pearsonCorr_add_abs`,
  `PaperLib.ProbabilityTheory.pairGiniMeanDiff_le_sqrt_two_mul_stdDev`, and
  `PaperLib.ProbabilityTheory.tupleGiniMeanDiff_le_sqrt_two_mul_stdDev_sum_sqrt_one_sub_pearsonCorr`
  (second-moment variance–correlation upper bounds).
* `PaperLib.ProbabilityTheory.integral_max_prod_eq_setIntegral_quantile`,
  `PaperLib.ProbabilityTheory.lawGiniMeanDiff_eq_two_mul_setIntegral_quantile`,
  `PaperLib.ProbabilityTheory.integrable_id_of_integrable_abs_sub_rpow`,
  `PaperLib.ProbabilityTheory.integral_max_prod_le_mean_add_lp_mul`,
  `PaperLib.ProbabilityTheory.lawGiniMeanDiff_le_two_mul_lp_mul`,
  `PaperLib.ProbabilityTheory.lawGiniMeanDiff_le_two_div_sqrt_three_mul_stdDev`: quantile integral
  representations, Barry's $L^p$ upper bounds, and the `p = 2` standard-deviation bound.
* `PaperLib.ProbabilityTheory.lawGiniMeanDiff_restrict_volume_Ioo_zero_one`,
  `PaperLib.ProbabilityTheory.lawGiniIndex_restrict_volume_Ioo_zero_one`: uniform `(0, 1)`
  benchmarks.

## References

* Roberto Vila, Narayanaswamy Balakrishnan, Helton Saulo, *An upper bound and a characterization
  for Gini's mean difference based on correlated random variables*, arXiv:2301.07229 (2023)
  (source licensed under CC BY 4.0).
-/

public section

noncomputable section

open MeasureTheory Set ProbabilityTheory
open scoped ProbabilityTheory ENNReal

namespace PaperLib.ProbabilityTheory

/-! ### 1. Pairwise, Law, and Tuple Gini Mean Difference -/

section PairGiniMeanDiff

variable {Ω : Type*} [MeasurableSpace Ω]

/-- The pairwise **Gini mean difference** of two real-valued functions `X` and `Y` with respect to
a measure `P`, defined as the Bochner integral `∫ ω, |X ω - Y ω| ∂P` (evaluating to `0` when
`ω ↦ |X ω - Y ω|` is not `P`-integrable). -/
def pairGiniMeanDiff (X Y : Ω → ℝ) (P : Measure Ω) : ℝ :=
  ∫ ω, |X ω - Y ω| ∂P

/-- Definitional unfolding of `PaperLib.ProbabilityTheory.pairGiniMeanDiff`. -/
theorem pairGiniMeanDiff_def (X Y : Ω → ℝ) (P : Measure Ω) :
    pairGiniMeanDiff X Y P = ∫ ω, |X ω - Y ω| ∂P := by rfl

/-- The pairwise Gini mean difference of a random variable with itself vanishes. -/
@[simp, grind =]
theorem pairGiniMeanDiff_self (X : Ω → ℝ) (P : Measure Ω) :
    pairGiniMeanDiff X X P = 0 := by simp [pairGiniMeanDiff]

/-- Under the zero measure, the pairwise Gini mean difference vanishes. -/
@[simp, grind =]
theorem pairGiniMeanDiff_zero_measure (X Y : Ω → ℝ) :
    pairGiniMeanDiff X Y (0 : Measure Ω) = 0 := by simp [pairGiniMeanDiff]

/-- Symmetry of the pairwise Gini mean difference in its two random-variable arguments. -/
theorem pairGiniMeanDiff_comm (X Y : Ω → ℝ) (P : Measure Ω) :
    pairGiniMeanDiff X Y P = pairGiniMeanDiff Y X P := by simp_rw [pairGiniMeanDiff, abs_sub_comm]

/-- Nonnegativity of the pairwise Gini mean difference. -/
theorem pairGiniMeanDiff_nonneg (X Y : Ω → ℝ) (P : Measure Ω) :
    0 ≤ pairGiniMeanDiff X Y P := integral_nonneg fun _ ↦ abs_nonneg _

/-- Almost-everywhere congruence for `PaperLib.ProbabilityTheory.pairGiniMeanDiff`. -/
theorem pairGiniMeanDiff_congr_ae {X X' Y Y' : Ω → ℝ} {P : Measure Ω}
    (hX : X =ᵐ[P] X') (hY : Y =ᵐ[P] Y') :
    pairGiniMeanDiff X Y P = pairGiniMeanDiff X' Y' P := by
  refine integral_congr_ae ?_
  filter_upwards [hX, hY] with ω hωX hωY
  rw [hωX, hωY]

/-- Common translation invariance of the pairwise Gini mean difference. -/
@[simp]
theorem pairGiniMeanDiff_add_const (X Y : Ω → ℝ) (c : ℝ) (P : Measure Ω) :
    pairGiniMeanDiff (fun ω ↦ X ω + c) (fun ω ↦ Y ω + c) P = pairGiniMeanDiff X Y P := by
  simp_rw [pairGiniMeanDiff, add_sub_add_right_eq_sub]

/-- Absolute-value homogeneity of the pairwise Gini mean difference under common scalar
multiplication. -/
@[simp]
theorem pairGiniMeanDiff_const_mul (c : ℝ) (X Y : Ω → ℝ) (P : Measure Ω) :
    pairGiniMeanDiff (fun ω ↦ c * X ω) (fun ω ↦ c * Y ω) P = |c| * pairGiniMeanDiff X Y P := by
  simp_rw [pairGiniMeanDiff, ← mul_sub, abs_mul, integral_const_mul]

/-- Simultaneous negation preserves the pairwise Gini mean difference. -/
@[simp, grind =]
theorem pairGiniMeanDiff_neg (X Y : Ω → ℝ) (P : Measure Ω) :
    pairGiniMeanDiff (-X) (-Y) P = pairGiniMeanDiff X Y P := by
  simp_rw [pairGiniMeanDiff, Pi.neg_apply, neg_sub_neg, abs_sub_comm]

/-- Order-statistic representation of the pairwise Gini mean difference as the integral of
`max (X ω) (Y ω) - min (X ω) (Y ω)`. -/
theorem pairGiniMeanDiff_eq_integral_max_sub_min (X Y : Ω → ℝ) (P : Measure Ω) :
    pairGiniMeanDiff X Y P = ∫ ω, (max (X ω) (Y ω) - min (X ω) (Y ω)) ∂P := by
  simp_rw [pairGiniMeanDiff, max_sub_min_eq_abs, abs_sub_comm]

/-- For `P`-integrable real random variables `X` and `Y`, the pairwise Gini mean difference equals
`2 * ∫ max X Y ∂P - ∫ X ∂P - ∫ Y ∂P`. -/
theorem pairGiniMeanDiff_eq_two_mul_integral_max_sub {X Y : Ω → ℝ} {P : Measure Ω}
    (hX : Integrable X P) (hY : Integrable Y P) :
    pairGiniMeanDiff X Y P =
      2 * (∫ ω, max (X ω) (Y ω) ∂P) - (∫ ω, X ω ∂P) - (∫ ω, Y ω ∂P) := by
  have hmax : Integrable (fun ω ↦ max (X ω) (Y ω)) P := hX.sup hY
  have hpoint : (fun ω ↦ |X ω - Y ω|) = fun ω ↦ 2 * max (X ω) (Y ω) - X ω - Y ω := by
    ext ω
    have h1 : max (X ω) (Y ω) - min (X ω) (Y ω) = |X ω - Y ω| :=
      (max_sub_min_eq_abs _ _).trans (abs_sub_comm _ _)
    have h2 : max (X ω) (Y ω) + min (X ω) (Y ω) = X ω + Y ω := max_add_min _ _
    linarith
  rw [pairGiniMeanDiff_def, hpoint,
    integral_sub (f := fun ω ↦ 2 * max (X ω) (Y ω) - X ω) (g := Y) ((hmax.const_mul 2).sub hX) hY,
    integral_sub (f := fun ω ↦ 2 * max (X ω) (Y ω)) (g := X) (hmax.const_mul 2) hX,
    integral_const_mul]

end PairGiniMeanDiff

section LawGiniMeanDiff

/-- The **Gini mean difference** of a Borel measure `μ` on `ℝ`, defined as the product-measure
integral `∫ p : ℝ × ℝ, |p.1 - p.2| ∂(μ.prod μ)`. -/
def lawGiniMeanDiff (μ : Measure ℝ) : ℝ :=
  ∫ p : ℝ × ℝ, |p.1 - p.2| ∂(μ.prod μ)

/-- Definitional unfolding of `PaperLib.ProbabilityTheory.lawGiniMeanDiff`. -/
theorem lawGiniMeanDiff_def (μ : Measure ℝ) :
    lawGiniMeanDiff μ = ∫ p : ℝ × ℝ, |p.1 - p.2| ∂(μ.prod μ) := by rfl

/-- Nonnegativity of `PaperLib.ProbabilityTheory.lawGiniMeanDiff`. -/
theorem lawGiniMeanDiff_nonneg (μ : Measure ℝ) :
    0 ≤ lawGiniMeanDiff μ := integral_nonneg fun _ ↦ abs_nonneg _

/-- The zero measure on `ℝ` has zero Gini mean difference. -/
@[simp, grind =]
theorem lawGiniMeanDiff_zero : lawGiniMeanDiff 0 = 0 := by simp [lawGiniMeanDiff]

/-- Every Dirac point mass `Measure.dirac a` has zero Gini mean difference. -/
@[simp, grind =]
theorem lawGiniMeanDiff_dirac (a : ℝ) : lawGiniMeanDiff (Measure.dirac a) = 0 := by
  simp [lawGiniMeanDiff, Measure.dirac_prod_dirac]

/-- If `X` and `Y` are independent real random variables on `(Ω, P)` with common `σ`-finite law
`μ`, their pairwise Gini mean difference equals `lawGiniMeanDiff μ`. -/
theorem IndepFun.pairGiniMeanDiff_eq_lawGiniMeanDiff {Ω : Type*} [MeasurableSpace Ω]
    {X Y : Ω → ℝ} {P : Measure Ω} {μ : Measure ℝ} [SigmaFinite μ]
    (hXY : IndepFun X Y P) (hX : HasLaw X μ P) (hY : HasLaw Y μ P) :
    pairGiniMeanDiff X Y P = lawGiniMeanDiff μ := by
  have hσX : SigmaFinite (P.map X) := by rwa [hX.map_eq]
  have hσY : SigmaFinite (P.map Y) := by rwa [hY.map_eq]
  have hprod : P.map (fun ω ↦ (X ω, Y ω)) = μ.prod μ := by
    rw [(indepFun_iff_map_prod_eq_prod_map_map' hX.aemeasurable hY.aemeasurable hσX hσY).mp hXY,
      hX.map_eq, hY.map_eq]
  have hlaw : HasLaw (fun ω ↦ (X ω, Y ω)) (μ.prod μ) P :=
    ⟨hX.aemeasurable.prodMk hY.aemeasurable, hprod⟩
  exact hlaw.integral_comp (f := fun p : ℝ × ℝ ↦ |p.1 - p.2|)
    ((continuous_fst.sub continuous_snd).abs.aestronglyMeasurable)

/-- For a probability measure `μ` on `ℝ` with finite first moment (`Integrable id μ`), the law Gini
mean difference equals `2 * ((∫ p, max p.1 p.2 ∂(μ.prod μ)) - ∫ x, x ∂μ)`. -/
theorem lawGiniMeanDiff_eq_two_mul_integral_max_sub {μ : Measure ℝ} [IsProbabilityMeasure μ]
    (hμ : Integrable id μ) :
    lawGiniMeanDiff μ = 2 * ((∫ p : ℝ × ℝ, max p.1 p.2 ∂(μ.prod μ)) - ∫ x, x ∂μ) := by
  have hfst : HasLaw Prod.fst μ (μ.prod μ) := measurePreserving_fst.hasLaw
  have hsnd : HasLaw Prod.snd μ (μ.prod μ) := measurePreserving_snd.hasLaw
  have h := pairGiniMeanDiff_eq_two_mul_integral_max_sub (hfst.integrable hμ) (hsnd.integrable hμ)
  rw [pairGiniMeanDiff_def, hfst.integral_eq, hsnd.integral_eq] at h
  rw [lawGiniMeanDiff_def, h]
  ring

/-- The **Gini index** (or Gini concentration ratio) of a Borel measure `μ` on `ℝ`, defined as
`lawGiniMeanDiff μ / (2 * ∫ x, x ∂μ)`. When `∫ x, x ∂μ = 0` (including when `id` is not
`μ`-integrable), division by `0` evaluates to `0`. -/
def lawGiniIndex (μ : Measure ℝ) : ℝ := lawGiniMeanDiff μ / (2 * ∫ x, x ∂μ)

/-- Definitional unfolding of `PaperLib.ProbabilityTheory.lawGiniIndex`. -/
theorem lawGiniIndex_def (μ : Measure ℝ) :
    lawGiniIndex μ = lawGiniMeanDiff μ / (2 * ∫ x, x ∂μ) := by rfl

/-- Every Dirac point mass `Measure.dirac a` has zero Gini index. -/
@[simp, grind =]
theorem lawGiniIndex_dirac (a : ℝ) : lawGiniIndex (Measure.dirac a) = 0 := by simp [lawGiniIndex]

/-- For a measure `μ` with nonnegative mean `0 ≤ ∫ x, x ∂μ`, the Gini index is nonnegative. -/
theorem lawGiniIndex_nonneg_of_mean_nonneg {μ : Measure ℝ} (hm : 0 ≤ ∫ x, x ∂μ) :
    0 ≤ lawGiniIndex μ := div_nonneg (lawGiniMeanDiff_nonneg μ) (mul_nonneg zero_le_two hm)

end LawGiniMeanDiff

section TupleGiniMeanDiff

variable {Ω : Type*} [MeasurableSpace Ω]

/-- The **Gini mean difference** of an `n`-tuple `X : Fin n → Ω → ℝ` of real-valued random
variables under `P`, defined as the arithmetic average of `pairGiniMeanDiff (X i) (X j) P` over all
`(Nat.choose n 2)` strictly ordered index pairs `i < j`. For `n < 2`, `Nat.choose n 2 = 0` and the
empty sum vanishes. -/
def tupleGiniMeanDiff {n : ℕ} (X : Fin n → Ω → ℝ) (P : Measure Ω) : ℝ :=
  (Nat.choose n 2 : ℝ)⁻¹ *
    ∑ p ∈ Finset.univ.filter (fun p : Fin n × Fin n ↦ p.1 < p.2),
      pairGiniMeanDiff (X p.1) (X p.2) P

/-- Definitional unfolding of `PaperLib.ProbabilityTheory.tupleGiniMeanDiff`. -/
theorem tupleGiniMeanDiff_def {n : ℕ} (X : Fin n → Ω → ℝ) (P : Measure Ω) :
    tupleGiniMeanDiff X P =
      (Nat.choose n 2 : ℝ)⁻¹ *
        ∑ p ∈ Finset.univ.filter (fun p : Fin n × Fin n ↦ p.1 < p.2),
          pairGiniMeanDiff (X p.1) (X p.2) P := by
  rfl

/-- Nonnegativity of `PaperLib.ProbabilityTheory.tupleGiniMeanDiff`. -/
theorem tupleGiniMeanDiff_nonneg {n : ℕ} (X : Fin n → Ω → ℝ) (P : Measure Ω) :
    0 ≤ tupleGiniMeanDiff X P :=
  mul_nonneg (inv_nonneg.mpr (Nat.cast_nonneg _))
    (Finset.sum_nonneg fun _ _ ↦ pairGiniMeanDiff_nonneg _ _ _)

/-- For a pair `X : Fin 2 → Ω → ℝ`, the tuple Gini mean difference coincides with
`pairGiniMeanDiff (X 0) (X 1) P`. -/
@[simp, grind =]
theorem tupleGiniMeanDiff_fin_two (X : Fin 2 → Ω → ℝ) (P : Measure Ω) :
    tupleGiniMeanDiff X P = pairGiniMeanDiff (X 0) (X 1) P := by
  have hfilter : Finset.univ.filter (fun p : Fin 2 × Fin 2 ↦ p.1 < p.2) = {(0, 1)} := by decide
  simp [tupleGiniMeanDiff, hfilter]

/-- Coordinatewise almost-everywhere congruence for
`PaperLib.ProbabilityTheory.tupleGiniMeanDiff`. -/
theorem tupleGiniMeanDiff_congr_ae {n : ℕ} {X Y : Fin n → Ω → ℝ} {P : Measure Ω}
    (hXY : ∀ i, X i =ᵐ[P] Y i) :
    tupleGiniMeanDiff X P = tupleGiniMeanDiff Y P := by
  rw [tupleGiniMeanDiff_def, tupleGiniMeanDiff_def]
  exact congr_arg _ (Finset.sum_congr rfl fun p _ ↦ pairGiniMeanDiff_congr_ae (hXY p.1) (hXY p.2))

/-- Common translation invariance of `PaperLib.ProbabilityTheory.tupleGiniMeanDiff`. -/
@[simp]
theorem tupleGiniMeanDiff_add_const {n : ℕ} (X : Fin n → Ω → ℝ) (c : ℝ) (P : Measure Ω) :
    tupleGiniMeanDiff (fun i ω ↦ X i ω + c) P = tupleGiniMeanDiff X P := by simp [tupleGiniMeanDiff]

/-- Common scalar-multiplication equivariance of `PaperLib.ProbabilityTheory.tupleGiniMeanDiff`. -/
@[simp]
theorem tupleGiniMeanDiff_const_mul {n : ℕ} (c : ℝ) (X : Fin n → Ω → ℝ) (P : Measure Ω) :
    tupleGiniMeanDiff (fun i ω ↦ c * X i ω) P = |c| * tupleGiniMeanDiff X P := by
  simp_rw [tupleGiniMeanDiff, pairGiniMeanDiff_const_mul, ← Finset.mul_sum]; ring

private lemma card_filter_lt_fin (n : ℕ) :
    (Finset.univ.filter (fun p : Fin n × Fin n ↦ p.1 < p.2)).card = Nat.choose n 2 := by
  rw [← Finset.univ_product_univ, Finset.card_product_filter_lt, Finset.card_univ, Fintype.card_fin]

/-- If `2 ≤ n` and every strictly ordered pair `i < j` has pairwise Gini mean difference equal to
`c`, then `tupleGiniMeanDiff X P = c`. -/
theorem tupleGiniMeanDiff_eq_of_pairwise_eq {n : ℕ} {X : Fin n → Ω → ℝ} {P : Measure Ω} {c : ℝ}
    (hn : 2 ≤ n) (hpair : ∀ i j : Fin n, i < j → pairGiniMeanDiff (X i) (X j) P = c) :
    tupleGiniMeanDiff X P = c := by
  have hsum :
      ∑ p ∈ Finset.univ.filter (fun p : Fin n × Fin n ↦ p.1 < p.2),
        pairGiniMeanDiff (X p.1) (X p.2) P = (Nat.choose n 2 : ℝ) * c := by
    rw [Finset.sum_congr rfl fun p hp ↦ hpair p.1 p.2 (Finset.mem_filter.mp hp).2,
      Finset.sum_const, card_filter_lt_fin, nsmul_eq_mul]
  have hne : (Nat.choose n 2 : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.choose_pos hn).ne'
  rw [tupleGiniMeanDiff_def, hsum, inv_mul_cancel_left₀ hne]

/-- For `2 ≤ n`, if the bundled coordinate vector `ω ↦ (i ↦ X i ω)` is exchangeable under `P` and
every coordinate is `P`-almost everywhere measurable, then `tupleGiniMeanDiff X P` equals the single
pairwise Gini mean difference `pairGiniMeanDiff (X 0) (X 1) P`. -/
theorem IsExchangeable.tupleGiniMeanDiff_eq_pairGiniMeanDiff {n : ℕ} {X : Fin n → Ω → ℝ}
    {P : Measure Ω} (hn : 2 ≤ n) (hX : IsExchangeable (fun ω i ↦ X i ω) P)
    (hmeas : ∀ i, AEMeasurable (X i) P) :
    tupleGiniMeanDiff X P = pairGiniMeanDiff (X ⟨0, by omega⟩) (X ⟨1, by omega⟩) P := by
  let i₀ : Fin n := ⟨0, by omega⟩
  let i₁ : Fin n := ⟨1, by omega⟩
  have hi₀₁ : i₀ ≠ i₁ := by simp [i₀, i₁, Fin.ext_iff]
  have hξ : AEMeasurable (fun ω k ↦ X k ω) P := AEMeasurable.of_eval hmeas
  let F : (Fin n → ℝ) → ℝ := fun z ↦ |z i₀ - z i₁|
  have hF : Measurable F := by fun_prop
  refine tupleGiniMeanDiff_eq_of_pairwise_eq hn fun i j hij ↦ ?_
  classical
  let τ₁ : Equiv.Perm (Fin n) := Equiv.swap i₀ i
  let τ₂ : Equiv.Perm (Fin n) := Equiv.swap i₁ (τ₁.symm j)
  let σ : Equiv.Perm (Fin n) := τ₂.trans τ₁
  have hj_ne : τ₁.symm j ≠ i₀ := fun h_eq ↦ hij.ne <|
    (Equiv.swap_apply_left i₀ i).symm.trans ((congr_arg τ₁ h_eq.symm).trans (τ₁.apply_symm_apply j))
  have hσ₀ : σ i₀ = i := by
    change τ₁ (τ₂ i₀) = i
    rw [Equiv.swap_apply_of_ne_of_ne hi₀₁ hj_ne.symm, Equiv.swap_apply_left]
  have hσ₁ : σ i₁ = j := by
    change τ₁ (τ₂ i₁) = j
    rw [Equiv.swap_apply_left, τ₁.apply_symm_apply]
  have h₁ := integral_map (aemeasurable_comp_perm hξ σ) hF.aestronglyMeasurable
  have h₂ := integral_map hξ hF.aestronglyMeasurable
  have hperm := h₁.symm.trans ((congr_arg (fun m ↦ ∫ z, F z ∂m) (hX.map_comp_perm σ)).trans h₂)
  simpa only [pairGiniMeanDiff_def, F, hσ₀, hσ₁] using hperm

/-- For `2 ≤ n` and mutually independent coordinates `X : Fin n → Ω → ℝ` sharing a `σ`-finite law
`μ`, the tuple Gini mean difference equals `lawGiniMeanDiff μ`. -/
theorem iIndepFun.tupleGiniMeanDiff_eq_lawGiniMeanDiff {n : ℕ} {X : Fin n → Ω → ℝ} {P : Measure Ω}
    {μ : Measure ℝ} [SigmaFinite μ] (hn : 2 ≤ n) (h_indep : iIndepFun X P)
    (hlaw : ∀ i, HasLaw (X i) μ P) :
    tupleGiniMeanDiff X P = lawGiniMeanDiff μ :=
  tupleGiniMeanDiff_eq_of_pairwise_eq hn fun i j hij ↦
    IndepFun.pairGiniMeanDiff_eq_lawGiniMeanDiff (h_indep.indepFun hij.ne) (hlaw i) (hlaw j)

end TupleGiniMeanDiff

/-! ### 2. Second-Moment Variance–Correlation Upper Bound -/

section VarianceCorrelationBound

variable {Ω : Type*} [MeasurableSpace Ω]

private lemma covariance_eq_sqrt_variance_mul_pearsonCorr {X Y : Ω → ℝ} {P : Measure Ω}
    [IsFiniteMeasure P] (hX : MemLp X 2 P) (hY : MemLp Y 2 P) :
    cov[X, Y; P] = √Var[X; P] * √Var[Y; P] * pearsonCorr X Y P := by
  rw [pearsonCorr_def]
  set d := √Var[X; P] * √Var[Y; P]
  by_cases hd : d = 0
  · have hcov : cov[X, Y; P] = 0 := by
      simpa [d, hd] using abs_covariance_le_sqrt_variance_mul hX hY
    simp [hcov, hd]
  · exact (mul_div_cancel₀ _ hd).symm

/-- **Second-moment upper bound for the pairwise Gini mean difference**: for square-integrable real
random variables `X` and `Y` on a probability space `(Ω, P)`,
`pairGiniMeanDiff X Y P ≤ √Var[X - Y; P] + |∫ X ∂P - ∫ Y ∂P|`. -/
theorem pairGiniMeanDiff_le_sqrt_variance_sub_add_abs {X Y : Ω → ℝ} {P : Measure Ω}
    [IsProbabilityMeasure P] (hX : MemLp X 2 P) (hY : MemLp Y 2 P) :
    pairGiniMeanDiff X Y P ≤ √Var[X - Y; P] + |∫ ω, X ω ∂P - ∫ ω, Y ω ∂P| := by
  let Z : Ω → ℝ := X - Y
  have hZ : MemLp Z 2 P := hX.sub hY
  have hXi : Integrable X P := hX.integrable one_le_two
  have hYi : Integrable Y P := hY.integrable one_le_two
  have hZi : Integrable Z P := hZ.integrable one_le_two
  let m : ℝ := ∫ ω, Z ω ∂P
  have hm_eq : m = (∫ ω, X ω ∂P) - ∫ ω, Y ω ∂P := integral_sub hXi hYi
  let W : Ω → ℝ := fun ω ↦ |Z ω - m|
  have hW : MemLp W 2 P := (hZ.sub (memLp_const m)).abs
  have hWi : Integrable W P := hW.integrable one_le_two
  have hW_sq : ∫ ω, W ω ^ 2 ∂P = Var[Z; P] := by
    rw [variance_eq_integral hZ.aemeasurable]
    refine integral_congr_ae (.of_forall fun ω ↦ sq_abs (Z ω - m))
  have hW_var : (∫ ω, W ω ∂P) ^ 2 ≤ Var[Z; P] := by
    have hv : 0 ≤ Var[W; P] := variance_nonneg W P
    rw [variance_eq_sub hW] at hv
    change 0 ≤ (∫ ω, W ω ^ 2 ∂P) - (∫ ω, W ω ∂P) ^ 2 at hv
    linarith
  have hW_le : ∫ ω, W ω ∂P ≤ √Var[Z; P] := by
    have h0 : 0 ≤ ∫ ω, W ω ∂P := integral_nonneg fun _ ↦ abs_nonneg _
    rw [← Real.sqrt_sq h0]
    exact Real.sqrt_le_sqrt hW_var
  have htri : ∫ ω, |X ω - Y ω| ∂P ≤ (∫ ω, W ω ∂P) + |m| := by
    calc
      ∫ ω, |X ω - Y ω| ∂P ≤ ∫ ω, (W ω + |m|) ∂P := by
        refine integral_mono hZi.abs (hWi.add (integrable_const |m|)) fun ω ↦ ?_
        have hsplit : X ω - Y ω = (Z ω - m) + m := by simp [Z]
        rw [hsplit]
        exact abs_add_le (Z ω - m) m
      _ = (∫ ω, W ω ∂P) + |m| := by
        rw [integral_add hWi (integrable_const |m|), integral_const, probReal_univ, one_smul]
  rw [pairGiniMeanDiff_def, ← hm_eq]
  change ∫ ω, |X ω - Y ω| ∂P ≤ √Var[Z; P] + |m|
  linarith

/-- **Variance–correlation decomposition of a difference**: for square-integrable real random
variables `X` and `Y` on a probability space `(Ω, P)`,
`Var[X - Y; P] = (√Var[X; P] - √Var[Y; P] * pearsonCorr X Y P) ^ 2 + Var[Y; P] * (1 - ρ ^ 2)`,
valid unconditionally even when `Var[X; P] = 0` or `Var[Y; P] = 0`. -/
theorem variance_sub_eq_stdDev_pearsonCorr {X Y : Ω → ℝ} {P : Measure Ω}
    [IsProbabilityMeasure P] (hX : MemLp X 2 P) (hY : MemLp Y 2 P) :
    Var[X - Y; P] =
      (√Var[X; P] - √Var[Y; P] * pearsonCorr X Y P) ^ 2 +
        Var[Y; P] * (1 - pearsonCorr X Y P ^ 2) := by
  rw [variance_sub hX hY, covariance_eq_sqrt_variance_mul_pearsonCorr hX hY]
  have hsX : (√Var[X; P]) ^ 2 = Var[X; P] := Real.sq_sqrt (variance_nonneg X P)
  have hsY : (√Var[Y; P]) ^ 2 = Var[Y; P] := Real.sq_sqrt (variance_nonneg Y P)
  calc
    Var[X; P] - 2 * (√Var[X; P] * √Var[Y; P] * pearsonCorr X Y P) + Var[Y; P]
      = (√Var[X; P]) ^ 2 - 2 * (√Var[X; P] * √Var[Y; P] * pearsonCorr X Y P) +
          (√Var[Y; P]) ^ 2 * pearsonCorr X Y P ^ 2 +
          Var[Y; P] * (1 - pearsonCorr X Y P ^ 2) := by rw [hsX, hsY]; ring
    _ = (√Var[X; P] - √Var[Y; P] * pearsonCorr X Y P) ^ 2 +
          Var[Y; P] * (1 - pearsonCorr X Y P ^ 2) := by ring

/-- **Bivariate variance–correlation upper bound for the Gini mean difference** of square-integrable
real random variables `X` and `Y` on `(Ω, P)`. -/
theorem pairGiniMeanDiff_le_sqrt_var_pearsonCorr_add_abs {X Y : Ω → ℝ} {P : Measure Ω}
    [IsProbabilityMeasure P] (hX : MemLp X 2 P) (hY : MemLp Y 2 P) :
    pairGiniMeanDiff X Y P ≤
      √((√Var[X; P] - √Var[Y; P] * pearsonCorr X Y P) ^ 2 +
          Var[Y; P] * (1 - pearsonCorr X Y P ^ 2)) +
        |∫ ω, X ω ∂P - ∫ ω, Y ω ∂P| := by
  rw [← variance_sub_eq_stdDev_pearsonCorr hX hY]
  exact pairGiniMeanDiff_le_sqrt_variance_sub_add_abs hX hY

/-- **Tuple variance–correlation upper bound for the Gini mean difference** (Vila–Balakrishnan–Saulo
upper bound): for `2 ≤ n` and square-integrable coordinates `X : Fin n → Ω → ℝ` on `(Ω, P)`,
`tupleGiniMeanDiff X P` is bounded above by the average over `i < j` of the pairwise
variance–correlation–mean bounds. -/
theorem tupleGiniMeanDiff_le_sum_sqrt_var_pearsonCorr_add_abs {n : ℕ} {X : Fin n → Ω → ℝ}
    {P : Measure Ω} [IsProbabilityMeasure P] (hn : 2 ≤ n) (hX : ∀ i, MemLp (X i) 2 P) :
    tupleGiniMeanDiff X P ≤
      (Nat.choose n 2 : ℝ)⁻¹ *
        ∑ p ∈ Finset.univ.filter (fun p : Fin n × Fin n ↦ p.1 < p.2),
          (√((√Var[X p.1; P] - √Var[X p.2; P] * pearsonCorr (X p.1) (X p.2) P) ^ 2 +
              Var[X p.2; P] * (1 - pearsonCorr (X p.1) (X p.2) P ^ 2)) +
            |∫ ω, X p.1 ω ∂P - ∫ ω, X p.2 ω ∂P|) := by
  have hpos : 0 < (Nat.choose n 2 : ℝ) := Nat.cast_pos.mpr (Nat.choose_pos hn)
  rw [tupleGiniMeanDiff_def]
  exact mul_le_mul_of_nonneg_left
    (Finset.sum_le_sum fun p _ ↦
      pairGiniMeanDiff_le_sqrt_var_pearsonCorr_add_abs (hX p.1) (hX p.2))
    (inv_pos.mpr hpos).le

/-- For square-integrable random variables `X` and `Y` on `(Ω, P)` with equal means and equal
variances, `pairGiniMeanDiff X Y P ≤ √2 * √Var[X; P] * √(1 - pearsonCorr X Y P)`. -/
theorem pairGiniMeanDiff_le_sqrt_two_mul_stdDev_mul_sqrt_one_sub_pearsonCorr
    {X Y : Ω → ℝ} {P : Measure Ω} [IsProbabilityMeasure P]
    (hX : MemLp X 2 P) (hY : MemLp Y 2 P)
    (hmean : ∫ ω, X ω ∂P = ∫ ω, Y ω ∂P) (hvar : Var[X; P] = Var[Y; P]) :
    pairGiniMeanDiff X Y P ≤ √2 * √Var[X; P] * √(1 - pearsonCorr X Y P) := by
  refine (pairGiniMeanDiff_le_sqrt_var_pearsonCorr_add_abs hX hY).trans_eq ?_
  have hsub : |∫ ω, X ω ∂P - ∫ ω, Y ω ∂P| = 0 := by simp [hmean]
  have hsX : (√Var[X; P]) ^ 2 = Var[X; P] := Real.sq_sqrt (variance_nonneg X P)
  have hrad :
      (√Var[X; P] - √Var[Y; P] * pearsonCorr X Y P) ^ 2 +
        Var[Y; P] * (1 - pearsonCorr X Y P ^ 2) =
        2 * Var[X; P] * (1 - pearsonCorr X Y P) := by
    rw [← hvar]
    calc
      (√Var[X; P] - √Var[X; P] * pearsonCorr X Y P) ^ 2 +
          Var[X; P] * (1 - pearsonCorr X Y P ^ 2)
        = (√Var[X; P]) ^ 2 * (1 - pearsonCorr X Y P) ^ 2 +
            Var[X; P] * (1 - pearsonCorr X Y P ^ 2) := by ring
      _ = 2 * Var[X; P] * (1 - pearsonCorr X Y P) := by rw [hsX]; ring
  rw [hsub, add_zero, hrad, Real.sqrt_mul (mul_nonneg zero_le_two (variance_nonneg X P)),
    Real.sqrt_mul zero_le_two]

/-- **Schmid–Semeniuk equal-mean equal-variance bound**: for `2 ≤ n` and square-integrable
coordinates `X : Fin n → Ω → ℝ` with common mean `μ₀` and common variance `σ₀ ^ 2` (`0 ≤ σ₀`),
`tupleGiniMeanDiff X P ≤ √2 * σ₀ * ((Nat.choose n 2 : ℝ)⁻¹ * ∑_{i < j} √(1 - ρ_{i,j}))`. -/
theorem tupleGiniMeanDiff_le_sqrt_two_mul_stdDev_sum_sqrt_one_sub_pearsonCorr
    {n : ℕ} {X : Fin n → Ω → ℝ} {P : Measure Ω} [IsProbabilityMeasure P] {μ₀ σ₀ : ℝ}
    (hn : 2 ≤ n) (hX : ∀ i, MemLp (X i) 2 P)
    (hmean : ∀ i, ∫ ω, X i ω ∂P = μ₀) (hvar : ∀ i, Var[X i; P] = σ₀ ^ 2) (hσ : 0 ≤ σ₀) :
    tupleGiniMeanDiff X P ≤
      √2 * σ₀ *
        ((Nat.choose n 2 : ℝ)⁻¹ *
          ∑ p ∈ Finset.univ.filter (fun p : Fin n × Fin n ↦ p.1 < p.2),
            √(1 - pearsonCorr (X p.1) (X p.2) P)) := by
  have hpos : 0 < (Nat.choose n 2 : ℝ) := Nat.cast_pos.mpr (Nat.choose_pos hn)
  rw [tupleGiniMeanDiff_def]
  calc
    (Nat.choose n 2 : ℝ)⁻¹ *
        ∑ p ∈ Finset.univ.filter (fun p : Fin n × Fin n ↦ p.1 < p.2),
          pairGiniMeanDiff (X p.1) (X p.2) P
      ≤ (Nat.choose n 2 : ℝ)⁻¹ *
          ∑ p ∈ Finset.univ.filter (fun p : Fin n × Fin n ↦ p.1 < p.2),
            (√2 * σ₀ * √(1 - pearsonCorr (X p.1) (X p.2) P)) := by
        refine mul_le_mul_of_nonneg_left (Finset.sum_le_sum fun p _ ↦ ?_) (inv_pos.mpr hpos).le
        have hb := pairGiniMeanDiff_le_sqrt_two_mul_stdDev_mul_sqrt_one_sub_pearsonCorr
          (hX p.1) (hX p.2) ((hmean p.1).trans (hmean p.2).symm)
          ((hvar p.1).trans (hvar p.2).symm)
        rwa [hvar p.1, Real.sqrt_sq hσ] at hb
    _ = √2 * σ₀ *
          ((Nat.choose n 2 : ℝ)⁻¹ *
            ∑ p ∈ Finset.univ.filter (fun p : Fin n × Fin n ↦ p.1 < p.2),
              √(1 - pearsonCorr (X p.1) (X p.2) P)) := by
        rw [← Finset.mul_sum]; ring

/-- For uncorrelated square-integrable random variables `X` and `Y` on `(Ω, P)` with equal means and
equal variances, `pairGiniMeanDiff X Y P ≤ √2 * √Var[X; P]`. -/
theorem pairGiniMeanDiff_le_sqrt_two_mul_stdDev {X Y : Ω → ℝ} {P : Measure Ω}
    [IsProbabilityMeasure P] (hX : MemLp X 2 P) (hY : MemLp Y 2 P)
    (hmean : ∫ ω, X ω ∂P = ∫ ω, Y ω ∂P) (hvar : Var[X; P] = Var[Y; P])
    (hcorr : pearsonCorr X Y P = 0) :
    pairGiniMeanDiff X Y P ≤ √2 * √Var[X; P] := by
  have hb := pairGiniMeanDiff_le_sqrt_two_mul_stdDev_mul_sqrt_one_sub_pearsonCorr hX hY hmean hvar
  simpa [hcorr] using hb

end VarianceCorrelationBound

/-! ### 3. Quantile Representation and Barry's $L^p$ Bound -/

section QuantileAndBarryBound

private lemma integrableOn_mul_quantile {μ : Measure ℝ} [IsProbabilityMeasure μ]
    (hμ : Integrable id μ) :
    IntegrableOn (fun u : ℝ ↦ 2 * u * μ.quantile u) (Ioo 0 1) := by
  have hq : IntegrableOn μ.quantile (Ioo 0 1) := (μ.integrableOn_quantile_iff).mpr hμ
  refine (hq.norm.const_mul 2).mono'
    ((continuous_const.mul continuous_id).measurable.mul (μ.measurable_quantile)
      |>.aestronglyMeasurable) ?_
  filter_upwards [ae_restrict_mem measurableSet_Ioo] with u hu
  change |2 * u * μ.quantile u| ≤ 2 * |μ.quantile u|
  rw [abs_mul, abs_mul, abs_of_pos zero_lt_two, abs_of_pos hu.1, mul_assoc]
  exact mul_le_mul_of_nonneg_left (mul_le_of_le_one_left (abs_nonneg _) hu.2.le) zero_le_two

/-- **Quantile representation of the two-sample expected maximum**: for any probability measure `μ`
on `ℝ` with finite first moment (`Integrable id μ`),
`∫ p, max p.1 p.2 ∂(μ.prod μ) = ∫ u in Ioo 0 1, 2 * u * μ.quantile u`. -/
theorem integral_max_prod_eq_setIntegral_quantile {μ : Measure ℝ} [IsProbabilityMeasure μ]
    (hμ : Integrable id μ) :
    ∫ p : ℝ × ℝ, max p.1 p.2 ∂(μ.prod μ) =
      ∫ u in Ioo (0 : ℝ) 1, 2 * u * μ.quantile u := by
  let U : Measure ℝ := volume.restrict (Ioo (0 : ℝ) 1)
  have : IsProbabilityMeasure U := ⟨by simp [U]⟩
  have hmp : MeasurePreserving (Prod.map μ.quantile μ.quantile) (U.prod U) (μ.prod μ) :=
    (μ.measurePreserving_quantile).prod (μ.measurePreserving_quantile)
  have htrans :
      ∫ p : ℝ × ℝ, max p.1 p.2 ∂(μ.prod μ) =
        ∫ q : ℝ × ℝ, max (μ.quantile q.1) (μ.quantile q.2) ∂(U.prod U) := by
    rw [← hmp.map_eq,
      integral_map hmp.measurable.aemeasurable
        (continuous_fst.max continuous_snd).aestronglyMeasurable]
    rfl
  rw [htrans]
  have hqU : Integrable μ.quantile U := (μ.integrableOn_quantile_iff).mpr hμ
  have hq1 : Integrable (fun q : ℝ × ℝ ↦ μ.quantile q.1) (U.prod U) := hqU.comp_fst U
  have hq2 : Integrable (fun q : ℝ × ℝ ↦ μ.quantile q.2) (U.prod U) := hqU.comp_snd U
  let A : Set (ℝ × ℝ) := {q | q.2 ≤ q.1}
  have hA : MeasurableSet A := measurableSet_le measurable_snd measurable_fst
  have hi1 : Integrable (A.indicator fun q : ℝ × ℝ ↦ μ.quantile q.1) (U.prod U) :=
    hq1.indicator hA
  have hi2 : Integrable (Aᶜ.indicator fun q : ℝ × ℝ ↦ μ.quantile q.2) (U.prod U) :=
    hq2.indicator hA.compl
  have hae_prod : ∀ᵐ q ∂(U.prod U), q.1 ∈ Ioo (0 : ℝ) 1 ∧ q.2 ∈ Ioo (0 : ℝ) 1 := by
    have h1 : ∀ᵐ u ∂U, u ∈ Ioo (0 : ℝ) 1 := ae_restrict_mem measurableSet_Ioo
    exact ((Measure.quasiMeasurePreserving_fst (μ := U) (ν := U)).ae h1).and
      ((Measure.quasiMeasurePreserving_snd (μ := U) (ν := U)).ae h1)
  have hsplit :
      (fun q : ℝ × ℝ ↦ max (μ.quantile q.1) (μ.quantile q.2)) =ᵐ[U.prod U]
        fun q ↦ A.indicator (fun r ↦ μ.quantile r.1) q +
          Aᶜ.indicator (fun r ↦ μ.quantile r.2) q := by
    filter_upwards [hae_prod] with q ⟨hq1_mem, hq2_mem⟩
    rcases le_or_gt q.2 q.1 with hle | hlt
    · have hA_mem : q ∈ A := hle
      have hAc_not : q ∉ Aᶜ := fun h ↦ h hA_mem
      rw [indicator_of_mem hA_mem, indicator_of_notMem hAc_not, add_zero,
        max_eq_left (μ.monotoneOn_quantile hq2_mem hq1_mem hle)]
    · have hA_not : q ∉ A := not_le.mpr hlt
      have hAc_mem : q ∈ Aᶜ := hA_not
      rw [indicator_of_notMem hA_not, indicator_of_mem hAc_mem, zero_add,
        max_eq_right (μ.monotoneOn_quantile hq1_mem hq2_mem hlt.le)]
  rw [integral_congr_ae hsplit, integral_add hi1 hi2]
  have hint1 :
      ∫ q, A.indicator (fun r : ℝ × ℝ ↦ μ.quantile r.1) q ∂(U.prod U) =
        ∫ u, u * μ.quantile u ∂U := by
    rw [integral_prod _ hi1]
    refine integral_congr_ae ?_
    filter_upwards [ae_restrict_mem measurableSet_Ioo] with u hu
    have hslice : (fun v : ℝ ↦ A.indicator (fun r : ℝ × ℝ ↦ μ.quantile r.1) (u, v)) =
        (Iic u).indicator (fun _ ↦ μ.quantile u) := by
      ext v; by_cases hv : v ≤ u <;> simp [A, hv]
    rw [hslice, integral_indicator measurableSet_Iic, integral_const, smul_eq_mul]
    congr 1
    rw [measureReal_def, Measure.restrict_apply_univ,
      show U (Iic u) = volume (Iic u ∩ Ioo (0 : ℝ) 1) from
        Measure.restrict_apply measurableSet_Iic]
    have hinter : Iic u ∩ Ioo (0 : ℝ) 1 = Ioc 0 u := by
      ext v; simp only [mem_inter_iff, mem_Iic, mem_Ioo, mem_Ioc]
      exact ⟨fun ⟨hvu, hv0, _⟩ ↦ ⟨hv0, hvu⟩, fun ⟨hv0, hvu⟩ ↦ ⟨hvu, hv0, hvu.trans_lt hu.2⟩⟩
    rw [hinter, Real.volume_Ioc, sub_zero, ENNReal.toReal_ofReal hu.1.le]
  have hint2 :
      ∫ q, Aᶜ.indicator (fun r : ℝ × ℝ ↦ μ.quantile r.2) q ∂(U.prod U) =
        ∫ v, v * μ.quantile v ∂U := by
    rw [integral_prod_symm _ hi2]
    refine integral_congr_ae ?_
    filter_upwards [ae_restrict_mem measurableSet_Ioo] with v hv
    have hslice : (fun u : ℝ ↦ Aᶜ.indicator (fun r : ℝ × ℝ ↦ μ.quantile r.2) (u, v)) =
        (Iio v).indicator (fun _ ↦ μ.quantile v) := by
      ext u; rcases le_or_gt v u with huv | huv <;> simp [A, huv, not_lt_of_ge, not_le_of_gt]
    rw [hslice, integral_indicator measurableSet_Iio, integral_const, smul_eq_mul]
    congr 1
    rw [measureReal_def, Measure.restrict_apply_univ,
      show U (Iio v) = volume (Iio v ∩ Ioo (0 : ℝ) 1) from
        Measure.restrict_apply measurableSet_Iio]
    have hinter : Iio v ∩ Ioo (0 : ℝ) 1 = Ioo 0 v := by
      ext u; simp only [mem_inter_iff, mem_Iio, mem_Ioo]
      exact ⟨fun ⟨huv, hu0, _⟩ ↦ ⟨hu0, huv⟩, fun ⟨hu0, huv⟩ ↦ ⟨huv, hu0, huv.trans hv.2⟩⟩
    rw [hinter, Real.volume_Ioo, sub_zero, ENNReal.toReal_ofReal hv.1.le]
  have huq_int : Integrable (fun u : ℝ ↦ u * μ.quantile u) U :=
    ((integrableOn_mul_quantile hμ).const_mul (1 / 2 : ℝ)).congr (ae_of_all _ fun u ↦ by ring)
  rw [hint1, hint2, ← integral_add huq_int huq_int]
  exact integral_congr_ae (ae_of_all _ fun u ↦ by ring)

/-- **Quantile representation of `lawGiniMeanDiff`**: for any probability measure `μ` on `ℝ` with
finite first moment (`Integrable id μ`),
`lawGiniMeanDiff μ = 2 * ∫ u in Ioo 0 1, (2 * u - 1) * μ.quantile u`. -/
theorem lawGiniMeanDiff_eq_two_mul_setIntegral_quantile {μ : Measure ℝ} [IsProbabilityMeasure μ]
    (hμ : Integrable id μ) :
    lawGiniMeanDiff μ = 2 * ∫ u in Ioo (0 : ℝ) 1, (2 * u - 1) * μ.quantile u := by
  have h1 : IntegrableOn (fun u : ℝ ↦ 2 * u * μ.quantile u) (Ioo 0 1) :=
    integrableOn_mul_quantile hμ
  have h2 : IntegrableOn μ.quantile (Ioo 0 1) := (μ.integrableOn_quantile_iff).mpr hμ
  rw [lawGiniMeanDiff_eq_two_mul_integral_max_sub hμ,
    integral_max_prod_eq_setIntegral_quantile hμ, ← μ.setIntegral_quantile_eq_integral,
    ← integral_sub h1 h2]
  exact congr_arg (2 * ·) (integral_congr_ae (ae_of_all _ fun _ ↦ by ring))

/-- On a probability space `(ℝ, μ)`, integrability of `x ↦ |x - c| ^ p` for some `1 < p` and `c : ℝ`
implies `Integrable id μ`. -/
theorem integrable_id_of_integrable_abs_sub_rpow {μ : Measure ℝ} [IsProbabilityMeasure μ]
    {p c : ℝ} (hp : 1 < p) (hLp : Integrable (fun x : ℝ ↦ |x - c| ^ p) μ) :
    Integrable id μ := by
  have hsub : Integrable (fun x : ℝ ↦ x - c) μ := by
    refine ((integrable_const (1 : ℝ)).add hLp).mono'
      (continuous_id.sub continuous_const).aestronglyMeasurable (.of_forall fun x ↦ ?_)
    change ‖x - c‖ ≤ 1 + |x - c| ^ p
    rw [Real.norm_eq_abs]
    rcases le_or_gt |x - c| 1 with ht1 | ht1
    · linarith [Real.rpow_nonneg (abs_nonneg (x - c)) p]
    · have htp : |x - c| ≤ |x - c| ^ p := by
        simpa only [Real.rpow_one] using Real.rpow_le_rpow_of_exponent_le ht1.le hp.le
      linarith
  have hid : (id : ℝ → ℝ) = fun x ↦ (x - c) + c := by ext x; simp
  rw [hid]
  exact hsub.add (integrable_const c)

private lemma setIntegral_two_mul_sub_one_Ioo :
    ∫ u in Ioo (0 : ℝ) 1, (2 * u - 1) = 0 := by
  rw [← integral_Ioc_eq_integral_Ioo, ← intervalIntegral.integral_of_le zero_le_one]
  have hcont1 : Continuous (fun u : ℝ ↦ (2 : ℝ) * u) := continuous_const.mul continuous_id
  rw [intervalIntegral.integral_sub (hcont1.intervalIntegrable 0 1)
    (continuous_const.intervalIntegrable 0 1), intervalIntegral.integral_const_mul,
    integral_id, intervalIntegral.integral_const]
  norm_num

private lemma setIntegral_abs_two_mul_sub_one_rpow_Ioo {q : ℝ} (hq : 0 < q) :
    ∫ u in Ioo (0 : ℝ) 1, |2 * u - 1| ^ q = 1 / (q + 1) := by
  rw [← integral_Ioc_eq_integral_Ioo, ← intervalIntegral.integral_of_le zero_le_one]
  have hcont : Continuous (fun u : ℝ ↦ |2 * u - 1| ^ q) :=
    ((continuous_const.mul continuous_id).sub continuous_const).abs.rpow_const fun _ ↦ Or.inr hq.le
  rw [← intervalIntegral.integral_add_adjacent_intervals (b := (1 / 2 : ℝ))
    (hcont.intervalIntegrable 0 (1 / 2)) (hcont.intervalIntegrable (1 / 2) 1)]
  have hleft : ∫ u in (0 : ℝ)..(1 / 2), |2 * u - 1| ^ q =
      ∫ u in (0 : ℝ)..(1 / 2), (1 - 2 * u) ^ q := by
    refine intervalIntegral.integral_congr fun u hu ↦ ?_
    rw [Set.uIcc_of_le (by norm_num : (0 : ℝ) ≤ 1 / 2)] at hu
    rw [abs_of_nonpos (by linarith [hu.2]), neg_sub]
  have hright : ∫ u in (1 / 2 : ℝ)..1, |2 * u - 1| ^ q =
      ∫ u in (1 / 2 : ℝ)..1, (2 * u - 1) ^ q := by
    refine intervalIntegral.integral_congr fun u hu ↦ ?_
    rw [Set.uIcc_of_le (by norm_num : (1 / 2 : ℝ) ≤ 1)] at hu
    rw [abs_of_nonneg (by linarith [hu.1])]
  have hcomp_left :
      ∫ u in (0 : ℝ)..(1 / 2), (1 - 2 * u) ^ q = (1 / 2) * ∫ t in (0 : ℝ)..1, t ^ q := by
    have hc := intervalIntegral.integral_comp_sub_mul (fun t : ℝ ↦ t ^ q) (a := 0) (b := 1 / 2)
      (c := 2) (d := 1) (by norm_num)
    norm_num at hc ⊢
    exact hc
  have hcomp_right :
      ∫ u in (1 / 2 : ℝ)..1, (2 * u - 1) ^ q = (1 / 2) * ∫ t in (0 : ℝ)..1, t ^ q := by
    have hc := intervalIntegral.integral_comp_mul_sub (fun t : ℝ ↦ t ^ q) (a := 1 / 2) (b := 1)
      (c := 2) (d := 1) (by norm_num)
    norm_num at hc ⊢
    linarith
  have hrpow : ∫ t in (0 : ℝ)..1, t ^ q = 1 / (q + 1) := by
    rw [integral_rpow (Or.inl (by linarith : -1 < q)), Real.one_rpow,
      Real.zero_rpow (by linarith : q + 1 ≠ 0), sub_zero]
  rw [hleft, hright, hcomp_left, hcomp_right, hrpow]
  ring

private lemma integral_max_prod_eq_mean_add_setIntegral {μ : Measure ℝ} [IsProbabilityMeasure μ]
    (hμ : Integrable id μ) :
    ∫ r : ℝ × ℝ, max r.1 r.2 ∂(μ.prod μ) =
      (∫ y, y ∂μ) + ∫ u in Ioo (0 : ℝ) 1, (2 * u - 1) * (μ.quantile u - ∫ y, y ∂μ) := by
  let m : ℝ := ∫ y, y ∂μ
  let U : Measure ℝ := volume.restrict (Ioo (0 : ℝ) 1)
  have : IsProbabilityMeasure U := ⟨by simp [U]⟩
  have h1 : IntegrableOn (fun u : ℝ ↦ 2 * u * μ.quantile u) (Ioo 0 1) :=
    integrableOn_mul_quantile hμ
  have h2 : IntegrableOn μ.quantile (Ioo 0 1) := (μ.integrableOn_quantile_iff).mpr hμ
  have hg_meas : AEStronglyMeasurable (fun u : ℝ ↦ 2 * u - 1) U :=
    ((measurable_const.mul measurable_id).sub measurable_const).aestronglyMeasurable
  have hg_int : Integrable (fun u : ℝ ↦ 2 * u - 1) U := by
    refine (integrable_const (1 : ℝ)).mono' hg_meas ?_
    filter_upwards [ae_restrict_mem measurableSet_Ioo] with u hu
    exact (Real.norm_eq_abs _).trans_le (abs_le.mpr ⟨by linarith [hu.1], by linarith [hu.2]⟩)
  have hgm_zero : ∫ u, (2 * u - 1) * m ∂U = 0 := by
    rw [integral_mul_const, show ∫ u, (2 * u - 1) ∂U = ∫ u in Ioo (0 : ℝ) 1, (2 * u - 1) from rfl,
      setIntegral_two_mul_sub_one_Ioo, zero_mul]
  have h_id : (fun u : ℝ ↦ (2 * u - 1) * (μ.quantile u - m)) =
      fun u ↦ (2 * u * μ.quantile u - μ.quantile u) - (2 * u - 1) * m := by ext u; ring
  have hgf_eq :
      ∫ u, (2 * u - 1) * (μ.quantile u - m) ∂U =
        (∫ u in Ioo (0 : ℝ) 1, 2 * u * μ.quantile u) - m := by
    rw [h_id,
      integral_sub (f := fun u ↦ 2 * u * μ.quantile u - μ.quantile u)
        (g := fun u ↦ (2 * u - 1) * m) (h1.sub h2) (hg_int.mul_const m),
      hgm_zero, sub_zero,
      integral_sub (f := fun u ↦ 2 * u * μ.quantile u) (g := μ.quantile) h1 h2,
      show ∫ u, μ.quantile u ∂U = m from μ.setIntegral_quantile_eq_integral]
  rw [integral_max_prod_eq_setIntegral_quantile hμ]
  change ∫ u in Ioo (0 : ℝ) 1, 2 * u * μ.quantile u =
    m + ∫ u, (2 * u - 1) * (μ.quantile u - m) ∂U
  linarith

/-- **Barry's (1985) $L^p$ upper bound for the two-sample expected maximum**: for a probability
measure `μ` on `ℝ`, `1 < p`, and `Integrable (fun x ↦ |x - ∫ y, y ∂μ| ^ p) μ`,
`∫ max q.1 q.2 ∂(μ.prod μ) ≤ m + ‖X - m‖_p * ((p - 1) / (2 * p - 1)) ^ ((p - 1) / p)`
where `m = ∫ x, x ∂μ`. -/
theorem integral_max_prod_le_mean_add_lp_mul {μ : Measure ℝ} [IsProbabilityMeasure μ]
    {p : ℝ} (hp : 1 < p) (hLp : Integrable (fun x : ℝ ↦ |x - ∫ y, y ∂μ| ^ p) μ) :
    ∫ q : ℝ × ℝ, max q.1 q.2 ∂(μ.prod μ) ≤
      (∫ x, x ∂μ) +
        (∫ x, |x - ∫ y, y ∂μ| ^ p ∂μ) ^ (1 / p) *
          ((p - 1) / (2 * p - 1)) ^ ((p - 1) / p) := by
  let m : ℝ := ∫ y, y ∂μ
  have hμ_int : Integrable id μ := integrable_id_of_integrable_abs_sub_rpow hp hLp
  let U : Measure ℝ := volume.restrict (Ioo (0 : ℝ) 1)
  have : IsProbabilityMeasure U := ⟨by simp [U]⟩
  let q : ℝ := p / (p - 1)
  have hp_sub_pos : 0 < p - 1 := sub_pos.mpr hp
  have hp_pos : 0 < p := zero_lt_one.trans hp
  have hq_pos : 0 < q := div_pos hp_pos hp_sub_pos
  have hpq : p.HolderConjugate q := by
    refine Real.holderConjugate_iff.mpr ⟨hp, ?_⟩
    dsimp [q]; field_simp [hp_sub_pos.ne', hp_pos.ne']; ring
  let f : ℝ → ℝ := fun u ↦ μ.quantile u - m
  let g : ℝ → ℝ := fun u ↦ 2 * u - 1
  have hf_meas : AEStronglyMeasurable f U :=
    (μ.measurable_quantile.sub measurable_const).aestronglyMeasurable
  have hg_meas : AEStronglyMeasurable g U :=
    ((measurable_const.mul measurable_id).sub measurable_const).aestronglyMeasurable
  have hf_int : Integrable f U :=
    ((μ.integrableOn_quantile_iff).mpr hμ_int).sub (integrable_const m)
  have hcont_p : Continuous (fun x : ℝ ↦ |x - m| ^ p) :=
    (continuous_id.sub continuous_const).abs.rpow_const fun _ ↦ Or.inr hp_pos.le
  have hf_rpow_eq : ∫ u, ‖f u‖ ^ p ∂U = ∫ x, |x - m| ^ p ∂μ := by
    have hmp := μ.measurePreserving_quantile
    rw [← hmp.map_eq, integral_map hmp.measurable.aemeasurable hcont_p.aestronglyMeasurable]
    exact integral_congr_ae (.of_forall fun u ↦ by simp [f, Real.norm_eq_abs])
  have hf_Lp : MemLp f (ENNReal.ofReal p) U := by
    have hc : Integrable (fun u ↦ |μ.quantile u - m| ^ p) U :=
      (μ.measurePreserving_quantile.integrable_comp hcont_p.aestronglyMeasurable).mpr hLp
    rw [← integrable_norm_rpow_iff hf_meas (by simp [hp_pos]) ENNReal.ofReal_ne_top,
      ENNReal.toReal_ofReal hp_pos.le]
    exact hc.congr (.of_forall fun u ↦ by simp [f, Real.norm_eq_abs])
  have hg_Lq : MemLp g (ENNReal.ofReal q) U := by
    rw [← integrable_norm_rpow_iff hg_meas (by simp [hq_pos]) ENNReal.ofReal_ne_top,
      ENNReal.toReal_ofReal hq_pos.le]
    refine (integrable_const (1 : ℝ)).mono'
      (((continuous_const.mul continuous_id).sub continuous_const).abs.rpow_const
        (fun _ ↦ Or.inr hq_pos.le)).aestronglyMeasurable ?_
    filter_upwards [ae_restrict_mem measurableSet_Ioo] with u hu
    have habs : |2 * u - 1| ≤ 1 := abs_le.mpr ⟨by linarith [hu.1], by linarith [hu.2]⟩
    rw [Real.norm_of_nonneg (Real.rpow_nonneg (norm_nonneg _) q), Real.norm_eq_abs]
    exact (Real.rpow_le_rpow (abs_nonneg _) habs hq_pos.le).trans_eq (Real.one_rpow q)
  have hfg_int : Integrable (fun u ↦ ‖f u‖ * ‖g u‖) U := by
    refine hf_int.norm.mono' (hf_meas.norm.mul hg_meas.norm) ?_
    filter_upwards [ae_restrict_mem measurableSet_Ioo] with u hu
    have habs : |2 * u - 1| ≤ 1 := abs_le.mpr ⟨by linarith [hu.1], by linarith [hu.2]⟩
    rw [Real.norm_of_nonneg (mul_nonneg (norm_nonneg _) (norm_nonneg _)), Real.norm_eq_abs,
      Real.norm_eq_abs]
    exact mul_le_of_le_one_right (abs_nonneg _) habs
  have hgf_int : Integrable (fun u ↦ g u * f u) U := by
    refine hf_int.norm.mono' (hg_meas.mul hf_meas) ?_
    filter_upwards [ae_restrict_mem measurableSet_Ioo] with u hu
    have habs : |2 * u - 1| ≤ 1 := abs_le.mpr ⟨by linarith [hu.1], by linarith [hu.2]⟩
    rw [norm_mul, Real.norm_eq_abs, Real.norm_eq_abs]
    exact mul_le_of_le_one_left (abs_nonneg _) habs
  have hholder :
      ∫ u, g u * f u ∂U ≤
        (∫ x, |x - m| ^ p ∂μ) ^ (1 / p) * ((p - 1) / (2 * p - 1)) ^ ((p - 1) / p) := by
    calc
      ∫ u, g u * f u ∂U ≤ ∫ u, ‖f u‖ * ‖g u‖ ∂U := by
        refine integral_mono hgf_int hfg_int fun u ↦ ?_
        exact (le_abs_self _).trans_eq
          (by rw [abs_mul, mul_comm, Real.norm_eq_abs, Real.norm_eq_abs])
      _ ≤ (∫ u, ‖f u‖ ^ p ∂U) ^ (1 / p) * (∫ u, ‖g u‖ ^ q ∂U) ^ (1 / q) :=
          integral_mul_norm_le_Lp_mul_Lq hpq hf_Lp hg_Lq
      _ = (∫ x, |x - m| ^ p ∂μ) ^ (1 / p) * ((p - 1) / (2 * p - 1)) ^ ((p - 1) / p) := by
          rw [hf_rpow_eq]
          congr 1
          have hnorm : ∫ u, ‖g u‖ ^ q ∂U = ∫ u in Ioo (0 : ℝ) 1, |2 * u - 1| ^ q :=
            integral_congr_ae (.of_forall fun u ↦ by simp [g, Real.norm_eq_abs])
          have hq1 : q + 1 = (2 * p - 1) / (p - 1) := by
            dsimp [q]; field_simp [hp_sub_pos.ne']; ring
          have h1q : 1 / q = (p - 1) / p := by
            dsimp [q]; field_simp [hp_sub_pos.ne', hp_pos.ne']
          rw [hnorm, setIntegral_abs_two_mul_sub_one_rpow_Ioo hq_pos, hq1, one_div_div, h1q]
  rw [integral_max_prod_eq_mean_add_setIntegral hμ_int]
  change m + ∫ u, g u * f u ∂U ≤
    m + (∫ x, |x - m| ^ p ∂μ) ^ (1 / p) * ((p - 1) / (2 * p - 1)) ^ ((p - 1) / p)
  linarith

/-- **Barry's (1985) $L^p$ upper bound for `lawGiniMeanDiff`**: for a probability measure `μ` on
`ℝ`, `1 < p`, and `Integrable (fun x ↦ |x - ∫ y, y ∂μ| ^ p) μ`,
`lawGiniMeanDiff μ ≤ 2 * (∫ |x - m| ^ p ∂μ) ^ (1 / p) * ((p - 1) / (2 * p - 1)) ^ ((p - 1) / p)`
where `m = ∫ y, y ∂μ`. -/
theorem lawGiniMeanDiff_le_two_mul_lp_mul {μ : Measure ℝ} [IsProbabilityMeasure μ]
    {p : ℝ} (hp : 1 < p) (hLp : Integrable (fun x : ℝ ↦ |x - ∫ y, y ∂μ| ^ p) μ) :
    lawGiniMeanDiff μ ≤
      2 * (∫ x, |x - ∫ y, y ∂μ| ^ p ∂μ) ^ (1 / p) *
        ((p - 1) / (2 * p - 1)) ^ ((p - 1) / p) := by
  have hμ_int : Integrable id μ := integrable_id_of_integrable_abs_sub_rpow hp hLp
  have hmax := integral_max_prod_le_mean_add_lp_mul hp hLp
  rw [lawGiniMeanDiff_eq_two_mul_integral_max_sub hμ_int]
  linarith

/-- **$L^2$ standard-deviation bound for `lawGiniMeanDiff`** (`p = 2` specialization of Barry's
bound; Yin's `2 / √3` inequality): for any square-integrable probability law `μ` on `ℝ`,
`lawGiniMeanDiff μ ≤ (2 / √3) * √Var[id; μ]`. -/
theorem lawGiniMeanDiff_le_two_div_sqrt_three_mul_stdDev {μ : Measure ℝ}
    [IsProbabilityMeasure μ] (hμ : MemLp id 2 μ) :
    lawGiniMeanDiff μ ≤ (2 / √3) * √Var[id; μ] := by
  let m : ℝ := ∫ y, y ∂μ
  have hsq_int : Integrable (fun x : ℝ ↦ (x - m) ^ 2) μ :=
    (hμ.sub (memLp_const m)).integrable_sq
  have hpoint : (fun x : ℝ ↦ |x - m| ^ (2 : ℝ)) = fun x ↦ (x - m) ^ 2 := by
    ext x; rw [Real.rpow_two, sq_abs]
  have hL2 : Integrable (fun x : ℝ ↦ |x - m| ^ (2 : ℝ)) μ := by rwa [hpoint]
  have hb := lawGiniMeanDiff_le_two_mul_lp_mul one_lt_two hL2
  have hint_eq : ∫ x, |x - m| ^ (2 : ℝ) ∂μ = Var[id; μ] := by
    rw [hpoint, variance_eq_integral aemeasurable_id]; rfl
  have h1 : Var[id; μ] ^ (1 / (2 : ℝ)) = √Var[id; μ] := (Real.sqrt_eq_rpow _).symm
  have h2 : (((2 : ℝ) - 1) / (2 * 2 - 1)) ^ (((2 : ℝ) - 1) / 2) = 1 / √3 := by
    norm_num
    rw [← Real.sqrt_eq_rpow, Real.sqrt_div zero_le_one, Real.sqrt_one, one_div]
  refine hb.trans_eq ?_
  change 2 * (∫ x, |x - m| ^ (2 : ℝ) ∂μ) ^ (1 / (2 : ℝ)) *
      (((2 : ℝ) - 1) / (2 * 2 - 1)) ^ (((2 : ℝ) - 1) / 2) =
    (2 / √3) * √Var[id; μ]
  rw [hint_eq, h1, h2]
  ring

/-! ### 4. Uniform Law Benchmarks on `(0, 1)` -/

/-- The uniform probability law `volume.restrict (Ioo 0 1)` has Gini mean difference `1 / 3`
(attaining equality in `lawGiniMeanDiff_le_two_div_sqrt_three_mul_stdDev`). -/
theorem lawGiniMeanDiff_restrict_volume_Ioo_zero_one :
    lawGiniMeanDiff (Measure.restrict volume (Ioo (0 : ℝ) 1)) = 1 / 3 := by
  let U : Measure ℝ := Measure.restrict volume (Ioo (0 : ℝ) 1)
  have hU_prob : IsProbabilityMeasure U := ⟨by simp [U]⟩
  have hU_int : Integrable id U := by
    refine (integrable_const (1 : ℝ)).mono' aestronglyMeasurable_id ?_
    filter_upwards [ae_restrict_mem measurableSet_Ioo] with u hu
    rw [id_eq, Real.norm_of_nonneg hu.1.le]
    exact hu.2.le
  have hq_ae : U.quantile =ᵐ[U] id := by
    have h := Measure.quantile_map_volume_Ioo_ae (f := id) monotoneOn_id
    rwa [Measure.map_id] at h
  rw [show Measure.restrict volume (Ioo (0 : ℝ) 1) = U from rfl,
    lawGiniMeanDiff_eq_two_mul_setIntegral_quantile hU_int]
  have hcongr :
      ∫ u in Ioo (0 : ℝ) 1, (2 * u - 1) * U.quantile u =
        ∫ u in Ioo (0 : ℝ) 1, (2 * u ^ 2 - u) := by
    refine integral_congr_ae ?_
    filter_upwards [hq_ae] with u hu
    rw [hu, id_eq]; ring
  rw [hcongr, ← integral_Ioc_eq_integral_Ioo, ← intervalIntegral.integral_of_le zero_le_one]
  have hc1 : Continuous (fun u : ℝ ↦ (2 : ℝ) * u ^ 2) :=
    continuous_const.mul (continuous_pow 2)
  rw [intervalIntegral.integral_sub (hc1.intervalIntegrable 0 1)
    (continuous_id'.intervalIntegrable 0 1), intervalIntegral.integral_const_mul,
    integral_pow, integral_id]
  norm_num

/-- The uniform probability law `volume.restrict (Ioo 0 1)` has Gini index `1 / 3`. -/
theorem lawGiniIndex_restrict_volume_Ioo_zero_one :
    lawGiniIndex (Measure.restrict volume (Ioo (0 : ℝ) 1)) = 1 / 3 := by
  rw [lawGiniIndex_def, lawGiniMeanDiff_restrict_volume_Ioo_zero_one]
  have hmean : ∫ x, x ∂Measure.restrict volume (Ioo (0 : ℝ) 1) = 1 / 2 := by
    rw [← integral_Ioc_eq_integral_Ioo, ← intervalIntegral.integral_of_le zero_le_one, integral_id]
    norm_num
  rw [hmean]
  norm_num

end QuantileAndBarryBound

end PaperLib.ProbabilityTheory
