module

public import PaperLib.Statistics.Sufficiency.CochranSampleMean
public import TauCeti.Probability.Distributions.StudentT.ChiSquared
public import TauCeti.Probability.Distributions.StudentT.Quantile

/-!
# Pooled-Variance Two-Sample Student's $t$-Test and Calibration

Equal-variance pooled two-sample Student's $t$-statistic, algebraic symmetries, three-sample
equal-variance transitivity, exact Student-$t$ distribution under independent Gaussian samples,
two-sided Student-$t$ $p$-values and null calibration, and concrete witnesses on `Fin 2` and
`Fin 3`, built on `ProbabilityTheory.sampleMean` and `ProbabilityTheory.sampleSumSqDev`.

## Main declarations

- `ProbabilityTheory.pooledSampleVar`, `ProbabilityTheory.twoSampleStdErrFactor`,
  `ProbabilityTheory.twoSampleTStatistic`, and algebraic / equal-size / transitivity theorems.
- `ProbabilityTheory.hasLaw_twoSampleTStatistic_of_indepFun`,
  `ProbabilityTheory.hasLaw_twoSampleTStatistic_sub_of_indepFun`,
  `ProbabilityTheory.hasLaw_twoSampleTStatistic_of_iIndepFun_sumElim`,
  `ProbabilityTheory.hasLaw_twoSampleTStatistic_pi_gaussianReal`: exact Student-$t$ laws.
- `ProbabilityTheory.studentTTwoSidedPValue`: beta identity, bounds, antitonicity, quantile
  threshold equivalences, and exact null Type I error calibration.
- `ProbabilityTheory.twoSampleTStatistic_fin2_fin3_witness`,
  `ProbabilityTheory.twoSampleTStatistic_fin3_equal_variance_transitivity_witness`,
  `ProbabilityTheory.exists_eq_twoSampleTStatistic_ne_mean`,
  `ProbabilityTheory.twoSampleTStatistic_fin2_pvalue_witness`.

## References

* Diego A. Tejada-Arango, German Morales-Espana, Juha Kiviluoma, *Debunking the Speed-Fidelity
  Trade-Off: Speeding-up Large-Scale Energy Models while Keeping Fidelity*, arXiv:2407.05451
  (2024) (source licensed under CC BY 4.0).
-/

@[expose] public section

noncomputable section

open MeasureTheory Real Set TauCeti TauCeti.Probability
open scoped BigOperators ENNReal NNReal

namespace ProbabilityTheory

section Definitions

private lemma measurable_sampleMean {ι : Type*} [Fintype ι] :
    Measurable (sampleMean : (ι → ℝ) → ℝ) := by rw [sampleMean_def]; fun_prop

/-- Two-sample standard-error scale factor `√(1 / |ι₁| + 1 / |ι₂|)` for nonempty `ι₁, ι₂`. -/
def twoSampleStdErrFactor (ι₁ ι₂ : Type*) [Fintype ι₁] [Fintype ι₂] : ℝ :=
  √(1 / (Fintype.card ι₁ : ℝ) + 1 / (Fintype.card ι₂ : ℝ))

lemma twoSampleStdErrFactor_def (ι₁ ι₂ : Type*) [Fintype ι₁] [Fintype ι₂] :
    twoSampleStdErrFactor ι₁ ι₂ = √(1 / (Fintype.card ι₁ : ℝ) + 1 / (Fintype.card ι₂ : ℝ)) := rfl

/-- Symmetry of `ProbabilityTheory.twoSampleStdErrFactor`. -/
theorem twoSampleStdErrFactor_comm (ι₁ ι₂ : Type*) [Fintype ι₁] [Fintype ι₂] :
    twoSampleStdErrFactor ι₂ ι₁ = twoSampleStdErrFactor ι₁ ι₂ := by
  rw [twoSampleStdErrFactor_def, twoSampleStdErrFactor_def, add_comm]

section SampleVars
variable {ι₁ ι₂ : Type*} [Fintype ι₁] [Fintype ι₂]

/-- Positivity of `ProbabilityTheory.twoSampleStdErrFactor` when both samples are nonempty. -/
theorem twoSampleStdErrFactor_pos (h₁ : 0 < Fintype.card ι₁) (h₂ : 0 < Fintype.card ι₂) :
    0 < twoSampleStdErrFactor ι₁ ι₂ := by
  rw [twoSampleStdErrFactor_def, Real.sqrt_pos]
  have : (0 : ℝ) < Fintype.card ι₁ := Nat.cast_pos.mpr h₁
  have : (0 : ℝ) < Fintype.card ι₂ := Nat.cast_pos.mpr h₂; positivity

/-- Quotient form `√((|ι₁| + |ι₂|) / (|ι₁| * |ι₂|))` of `twoSampleStdErrFactor`. -/
theorem twoSampleStdErrFactor_eq_sqrt_add_div_mul (h₁ : 0 < Fintype.card ι₁)
    (h₂ : 0 < Fintype.card ι₂) : twoSampleStdErrFactor ι₁ ι₂ = √(((Fintype.card ι₁ : ℝ) +
      Fintype.card ι₂) / ((Fintype.card ι₁ : ℝ) * Fintype.card ι₂)) := by
  have hn₁ : (Fintype.card ι₁ : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr h₁.ne'
  have hn₂ : (Fintype.card ι₂ : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr h₂.ne'
  rw [twoSampleStdErrFactor_def]; congr 1; field_simp [hn₁, hn₂]; ring

/-- Pooled sample variance `(sampleSumSqDev x + sampleSumSqDev y) / (|ι₁| + |ι₂| - 2)`,
intended for `2 < Fintype.card ι₁ + Fintype.card ι₂`. -/
def pooledSampleVar (x : ι₁ → ℝ) (y : ι₂ → ℝ) : ℝ :=
  (sampleSumSqDev x + sampleSumSqDev y) / ((Fintype.card ι₁ : ℝ) + Fintype.card ι₂ - 2)

lemma pooledSampleVar_def : (pooledSampleVar : (ι₁ → ℝ) → (ι₂ → ℝ) → ℝ) = fun x y ↦
    (sampleSumSqDev x + sampleSumSqDev y) / ((Fintype.card ι₁ : ℝ) + Fintype.card ι₂ - 2) := rfl

@[grind =]
lemma pooledSampleVar_apply (x : ι₁ → ℝ) (y : ι₂ → ℝ) : pooledSampleVar x y =
    (sampleSumSqDev x + sampleSumSqDev y) / ((Fintype.card ι₁ : ℝ) + Fintype.card ι₂ - 2) := rfl

/-- Symmetry of `ProbabilityTheory.pooledSampleVar` in the two samples. -/
theorem pooledSampleVar_comm (x : ι₁ → ℝ) (y : ι₂ → ℝ) :
    pooledSampleVar y x = pooledSampleVar x y := by
  rw [pooledSampleVar_apply, pooledSampleVar_apply]; ring

/-- Joint measurability of `ProbabilityTheory.pooledSampleVar`. -/
@[fun_prop]
lemma measurable_pooledSampleVar :
    Measurable (fun p : (ι₁ → ℝ) × (ι₂ → ℝ) ↦ pooledSampleVar p.1 p.2) := by
  simp_rw [pooledSampleVar_apply]
  exact ((measurable_sampleSumSqDev.comp measurable_fst).add
    (measurable_sampleSumSqDev.comp measurable_snd)).div_const _

/-- Equal-variance pooled two-sample Student's $t$-statistic, defaulting to `0` when
`pooledSampleVar x y = 0`. Intended for `0 < |ι₁|`, `0 < |ι₂|`, and `2 < |ι₁| + |ι₂|`. -/
def twoSampleTStatistic (x : ι₁ → ℝ) (y : ι₂ → ℝ) : ℝ :=
  (sampleMean x - sampleMean y) / (√(pooledSampleVar x y) * twoSampleStdErrFactor ι₁ ι₂)

lemma twoSampleTStatistic_def : (twoSampleTStatistic : (ι₁ → ℝ) → (ι₂ → ℝ) → ℝ) = fun x y ↦
    (sampleMean x - sampleMean y) / (√(pooledSampleVar x y) * twoSampleStdErrFactor ι₁ ι₂) := rfl

@[grind =] lemma twoSampleTStatistic_apply (x : ι₁ → ℝ) (y : ι₂ → ℝ) :
    twoSampleTStatistic x y =
      (sampleMean x - sampleMean y) / (√(pooledSampleVar x y) * twoSampleStdErrFactor ι₁ ι₂) := rfl

/-- Vanishing of `pooledSampleVar x y` forces `twoSampleTStatistic x y = 0`. -/
theorem twoSampleTStatistic_eq_zero_of_pooledSampleVar_eq_zero {x : ι₁ → ℝ} {y : ι₂ → ℝ}
    (hp : pooledSampleVar x y = 0) : twoSampleTStatistic x y = 0 := by
  rw [twoSampleTStatistic_apply, hp, Real.sqrt_zero, zero_mul, div_zero]

/-- Equal sample means force `twoSampleTStatistic x y = 0`. -/
theorem twoSampleTStatistic_eq_zero_of_sampleMean_eq {x : ι₁ → ℝ} {y : ι₂ → ℝ}
    (hm : sampleMean x = sampleMean y) : twoSampleTStatistic x y = 0 := by
  rw [twoSampleTStatistic_apply, hm, sub_self, zero_div]

@[simp]
theorem twoSampleTStatistic_const (c₁ c₂ : ℝ) :
    twoSampleTStatistic (fun _ : ι₁ ↦ c₁) (fun _ : ι₂ ↦ c₂) = 0 := by
  apply twoSampleTStatistic_eq_zero_of_pooledSampleVar_eq_zero
  rw [pooledSampleVar_apply, (sampleSumSqDev_eq_zero_iff_eq _).2 fun _ _ ↦ rfl,
    (sampleSumSqDev_eq_zero_iff_eq _).2 fun _ _ ↦ rfl, add_zero, zero_div]

/-- Reindexing invariance of `ProbabilityTheory.twoSampleTStatistic`. -/
theorem twoSampleTStatistic_comp_equiv {ι₁' ι₂' : Type*} [Fintype ι₁'] [Fintype ι₂']
    (e₁ : ι₁' ≃ ι₁) (e₂ : ι₂' ≃ ι₂) (x : ι₁ → ℝ) (y : ι₂ → ℝ) :
    twoSampleTStatistic (x ∘ e₁) (y ∘ e₂) = twoSampleTStatistic x y := by
  simp only [twoSampleTStatistic_apply, pooledSampleVar_apply, sampleMean_comp_equiv,
    sampleSumSqDev_comp_equiv, twoSampleStdErrFactor_def,
    Fintype.card_congr e₁, Fintype.card_congr e₂]

/-- Joint measurability of `ProbabilityTheory.twoSampleTStatistic`. -/
@[fun_prop]
lemma measurable_twoSampleTStatistic :
    Measurable (fun p : (ι₁ → ℝ) × (ι₂ → ℝ) ↦ twoSampleTStatistic p.1 p.2) := by
  simp_rw [twoSampleTStatistic_apply]
  exact ((measurable_sampleMean.comp measurable_fst).sub
    (measurable_sampleMean.comp measurable_snd)).div
    ((measurable_pooledSampleVar.sqrt).mul measurable_const)

end SampleVars
end Definitions

section AlgebraicProperties
variable {ι₁ ι₂ : Type*} [Fintype ι₁] [Fintype ι₂]

private lemma card_add_sub_two_pos (hcard : 2 < Fintype.card ι₁ + Fintype.card ι₂) :
    (0 : ℝ) < (Fintype.card ι₁ : ℝ) + Fintype.card ι₂ - 2 := by
  have : (2 : ℝ) < (Fintype.card ι₁ : ℝ) + Fintype.card ι₂ := by exact_mod_cast hcard
  linarith

/-- Nonnegativity of `pooledSampleVar` whenever `2 < Fintype.card ι₁ + Fintype.card ι₂`. -/
theorem pooledSampleVar_nonneg (hcard : 2 < Fintype.card ι₁ + Fintype.card ι₂)
    (x : ι₁ → ℝ) (y : ι₂ → ℝ) : 0 ≤ pooledSampleVar x y :=
  div_nonneg (add_nonneg (sampleSumSqDev_nonneg x) (sampleSumSqDev_nonneg y))
    (card_add_sub_two_pos hcard).le

/-- Vanishing locus of `pooledSampleVar` for `2 < |ι₁| + |ι₂|`. -/
theorem pooledSampleVar_eq_zero_iff (hcard : 2 < Fintype.card ι₁ + Fintype.card ι₂)
    (x : ι₁ → ℝ) (y : ι₂ → ℝ) :
    pooledSampleVar x y = 0 ↔ (∀ i j, x i = x j) ∧ (∀ i j, y i = y j) := by
  rw [pooledSampleVar_apply, div_eq_zero_iff, or_iff_left (card_add_sub_two_pos hcard).ne',
    add_eq_zero_iff_of_nonneg (sampleSumSqDev_nonneg x) (sampleSumSqDev_nonneg y),
    sampleSumSqDev_eq_zero_iff_eq, sampleSumSqDev_eq_zero_iff_eq]

/-- Positivity locus of `pooledSampleVar` for `2 < |ι₁| + |ι₂|`. -/
theorem pooledSampleVar_pos_iff (hcard : 2 < Fintype.card ι₁ + Fintype.card ι₂)
    (x : ι₁ → ℝ) (y : ι₂ → ℝ) :
    0 < pooledSampleVar x y ↔ (∃ i j, x i ≠ x j) ∨ (∃ i j, y i ≠ y j) := by
  rw [lt_iff_le_and_ne, and_iff_right (pooledSampleVar_nonneg hcard x y), ne_comm, ne_eq,
    pooledSampleVar_eq_zero_iff hcard, not_and_or]; push Not; rfl

/-- Antisymmetry of `twoSampleTStatistic` under swapping the two samples. -/
theorem twoSampleTStatistic_swap (x : ι₁ → ℝ) (y : ι₂ → ℝ) :
    twoSampleTStatistic y x = -twoSampleTStatistic x y := by
  rw [twoSampleTStatistic_apply, twoSampleTStatistic_apply, pooledSampleVar_comm,
    twoSampleStdErrFactor_comm, ← neg_sub (sampleMean x) (sampleMean y), neg_div]

/-- Sign reversal of `twoSampleTStatistic` under simultaneous negation. -/
@[simp]
theorem twoSampleTStatistic_neg (x : ι₁ → ℝ) (y : ι₂ → ℝ) :
    twoSampleTStatistic (fun i ↦ -x i) (fun j ↦ -y j) = -twoSampleTStatistic x y := by
  rw [twoSampleTStatistic_apply, twoSampleTStatistic_apply, pooledSampleVar_apply,
    pooledSampleVar_apply, show sampleMean (fun i ↦ -x i) = -sampleMean x by
      simpa using sampleMean_const_mul (-1) x,
    show sampleMean (fun j ↦ -y j) = -sampleMean y by simpa using sampleMean_const_mul (-1) y,
    show sampleSumSqDev (fun i ↦ -x i) = sampleSumSqDev x by
      simpa using sampleSumSqDev_const_mul (-1) x,
    show sampleSumSqDev (fun j ↦ -y j) = sampleSumSqDev y by
      simpa using sampleSumSqDev_const_mul (-1) y,
    show -sampleMean x - -sampleMean y = -(sampleMean x - sampleMean y) by ring, neg_div]

/-- Translation invariance of `pooledSampleVar` under independent shifts. -/
theorem pooledSampleVar_add_const (x : ι₁ → ℝ) (y : ι₂ → ℝ) (c₁ c₂ : ℝ) :
    pooledSampleVar (fun i ↦ x i + c₁) (fun j ↦ y j + c₂) = pooledSampleVar x y := by
  simp only [pooledSampleVar_apply, sampleSumSqDev_add_const]

/-- Simultaneous shift invariance of `twoSampleTStatistic` for nonempty samples. -/
theorem twoSampleTStatistic_add_const (h₁ : 0 < Fintype.card ι₁) (h₂ : 0 < Fintype.card ι₂)
    (x : ι₁ → ℝ) (y : ι₂ → ℝ) (c : ℝ) :
    twoSampleTStatistic (fun i ↦ x i + c) (fun j ↦ y j + c) = twoSampleTStatistic x y := by
  have _ : Nonempty ι₁ := Fintype.card_pos_iff.mp h₁
  have _ : Nonempty ι₂ := Fintype.card_pos_iff.mp h₂
  rw [twoSampleTStatistic_apply, twoSampleTStatistic_apply, sampleMean_add_const,
    sampleMean_add_const, pooledSampleVar_add_const, add_sub_add_right_eq_sub]

/-- Quadratic scaling of `pooledSampleVar` under common scalar multiplication. -/
theorem pooledSampleVar_const_mul (a : ℝ) (x : ι₁ → ℝ) (y : ι₂ → ℝ) :
    pooledSampleVar (fun i ↦ a * x i) (fun j ↦ a * y j) = a ^ 2 * pooledSampleVar x y := by
  simp only [pooledSampleVar_apply, sampleSumSqDev_const_mul]; ring

/-- Positive scale invariance of `twoSampleTStatistic`. -/
theorem twoSampleTStatistic_const_mul_pos {a : ℝ} (ha : 0 < a) (x : ι₁ → ℝ) (y : ι₂ → ℝ) :
    twoSampleTStatistic (fun i ↦ a * x i) (fun j ↦ a * y j) = twoSampleTStatistic x y := by
  rw [twoSampleTStatistic_apply, twoSampleTStatistic_apply, sampleMean_const_mul,
    sampleMean_const_mul, pooledSampleVar_const_mul, Real.sqrt_mul (sq_nonneg a),
    Real.sqrt_sq ha.le,
    show a * sampleMean x - a * sampleMean y = a * (sampleMean x - sampleMean y) by ring,
    show a * √(pooledSampleVar x y) * twoSampleStdErrFactor ι₁ ι₂ =
      a * (√(pooledSampleVar x y) * twoSampleStdErrFactor ι₁ ι₂) by ring,
    mul_div_mul_left _ _ ha.ne']

/-- Negative scale reversal of `twoSampleTStatistic`. -/
theorem twoSampleTStatistic_const_mul_neg {a : ℝ} (ha : a < 0) (x : ι₁ → ℝ) (y : ι₂ → ℝ) :
    twoSampleTStatistic (fun i ↦ a * x i) (fun j ↦ a * y j) = -twoSampleTStatistic x y := by
  rw [show (fun i ↦ a * x i) = fun i ↦ -((-a) * x i) from funext fun _ ↦ by ring,
    show (fun j ↦ a * y j) = fun j ↦ -((-a) * y j) from funext fun _ ↦ by ring,
    twoSampleTStatistic_neg, twoSampleTStatistic_const_mul_pos (neg_pos.mpr ha)]

/-- Zero characterization of `twoSampleTStatistic` under `0 < pooledSampleVar x y`. -/
theorem twoSampleTStatistic_eq_zero_iff (h₁ : 0 < Fintype.card ι₁) (h₂ : 0 < Fintype.card ι₂)
    {x : ι₁ → ℝ} {y : ι₂ → ℝ} (hp : 0 < pooledSampleVar x y) :
    twoSampleTStatistic x y = 0 ↔ sampleMean x = sampleMean y := by
  have hden := (mul_pos (Real.sqrt_pos.mpr hp) (twoSampleStdErrFactor_pos h₁ h₂)).ne'
  rw [twoSampleTStatistic_apply, div_eq_zero_iff, or_iff_left hden, sub_eq_zero]

/-- Equal-sample-size formula for `pooledSampleVar` (`|ι₁| = |ι₂|`, `1 < |ι₁|`). -/
theorem pooledSampleVar_of_card_eq (hcard_eq : Fintype.card ι₁ = Fintype.card ι₂)
    (h₁ : 1 < Fintype.card ι₁) (x : ι₁ → ℝ) (y : ι₂ → ℝ) :
    pooledSampleVar x y = (sampleSumSqDev x / ((Fintype.card ι₁ : ℝ) - 1) +
      sampleSumSqDev y / ((Fintype.card ι₁ : ℝ) - 1)) / 2 := by
  have : (1 : ℝ) < Fintype.card ι₁ := by exact_mod_cast h₁
  rw [pooledSampleVar_apply, ← hcard_eq,
    show (Fintype.card ι₁ : ℝ) + Fintype.card ι₁ - 2 = 2 * ((Fintype.card ι₁ : ℝ) - 1) by ring]
  field_simp [show (Fintype.card ι₁ : ℝ) - 1 ≠ 0 by linarith]

/-- Equal-sample-size simplification of `twoSampleTStatistic` (`|ι₁| = |ι₂|`, `1 < |ι₁|`). -/
theorem twoSampleTStatistic_of_card_eq (hcard_eq : Fintype.card ι₁ = Fintype.card ι₂)
    (h₁ : 1 < Fintype.card ι₁) (x : ι₁ → ℝ) (y : ι₂ → ℝ) : twoSampleTStatistic x y =
    √((Fintype.card ι₁ : ℝ) * ((Fintype.card ι₁ : ℝ) - 1)) * (sampleMean x - sampleMean y) /
      √(sampleSumSqDev x + sampleSumSqDev y) := by
  have h1 : (1 : ℝ) < Fintype.card ι₁ := by exact_mod_cast h₁
  have hn : (0 : ℝ) < Fintype.card ι₁ := by linarith
  have hm : (0 : ℝ) < (Fintype.card ι₁ : ℝ) - 1 := by linarith
  have hss := add_nonneg (sampleSumSqDev_nonneg x) (sampleSumSqDev_nonneg y)
  have hmul : (sampleSumSqDev x + sampleSumSqDev y) / (2 * ((Fintype.card ι₁ : ℝ) - 1)) *
      (2 / (Fintype.card ι₁ : ℝ)) = (sampleSumSqDev x + sampleSumSqDev y) /
        ((Fintype.card ι₁ : ℝ) * ((Fintype.card ι₁ : ℝ) - 1)) := by field_simp [hn.ne', hm.ne']
  have hprod : √(pooledSampleVar x y) * twoSampleStdErrFactor ι₁ ι₂ =
      √(sampleSumSqDev x + sampleSumSqDev y) /
        √((Fintype.card ι₁ : ℝ) * ((Fintype.card ι₁ : ℝ) - 1)) := by
    rw [pooledSampleVar_apply, twoSampleStdErrFactor_def, hcard_eq,
      show (Fintype.card ι₂ : ℝ) + Fintype.card ι₂ - 2 = 2 * ((Fintype.card ι₂ : ℝ) - 1) by ring,
      show 1 / (Fintype.card ι₂ : ℝ) + 1 / (Fintype.card ι₂ : ℝ) = 2 / (Fintype.card ι₂ : ℝ) by
        ring, ← hcard_eq, ← Real.sqrt_mul (div_nonneg hss (by linarith)), hmul, Real.sqrt_div hss]
  rw [twoSampleTStatistic_apply, hprod, div_div_eq_mul_div, mul_comm (sampleMean x - sampleMean y)]

section ThreeSampleTransitivity
variable {ι₃ : Type*} [Fintype ι₃]

/-- Three-sample transitivity under identical positive standard-error denominators with `z`. -/
theorem sampleMean_eq_of_twoSampleTStatistic_eq_of_denom_eq {x : ι₁ → ℝ} {y : ι₂ → ℝ} {z : ι₃ → ℝ}
    (hden_pos : 0 < √(pooledSampleVar x z) * twoSampleStdErrFactor ι₁ ι₃)
    (hden_eq : √(pooledSampleVar x z) * twoSampleStdErrFactor ι₁ ι₃ =
      √(pooledSampleVar y z) * twoSampleStdErrFactor ι₂ ι₃)
    (ht : twoSampleTStatistic x z = twoSampleTStatistic y z) :
    sampleMean x = sampleMean y ∧ twoSampleTStatistic x y = 0 := by
  rw [twoSampleTStatistic_apply, twoSampleTStatistic_apply, ← hden_eq] at ht
  have hm : sampleMean x = sampleMean y := by
    have := (div_left_inj₀ hden_pos.ne').mp ht; linarith
  exact ⟨hm, twoSampleTStatistic_eq_zero_of_sampleMean_eq hm⟩

/-- Three-sample transitivity under equal nonempty sizes, `2 < |ι₁| + |ι₃|`,
`sampleSumSqDev x = sampleSumSqDev y`, and `0 < sampleSumSqDev x + sampleSumSqDev z`. -/
theorem twoSampleTStatistic_transitivity_of_sampleSumSqDev_eq
    (h₁ : 0 < Fintype.card ι₁) (h₃ : 0 < Fintype.card ι₃)
    (hcard : 2 < Fintype.card ι₁ + Fintype.card ι₃)
    (hcard_eq : Fintype.card ι₁ = Fintype.card ι₂) {x : ι₁ → ℝ} {y : ι₂ → ℝ} {z : ι₃ → ℝ}
    (hss_eq : sampleSumSqDev x = sampleSumSqDev y)
    (hss_pos : 0 < sampleSumSqDev x + sampleSumSqDev z)
    (ht : twoSampleTStatistic x z = twoSampleTStatistic y z) :
    sampleMean x = sampleMean y ∧ twoSampleTStatistic x y = 0 := by
  have hp : 0 < pooledSampleVar x z := by
    rw [pooledSampleVar_apply]; exact div_pos hss_pos (card_add_sub_two_pos hcard)
  exact sampleMean_eq_of_twoSampleTStatistic_eq_of_denom_eq
    (mul_pos (Real.sqrt_pos.mpr hp) (twoSampleStdErrFactor_pos h₁ h₃))
    (by simp only [pooledSampleVar_apply, twoSampleStdErrFactor_def, hcard_eq, hss_eq]) ht

/-- Three-sample equal-variance transitivity under equal sizes (`1 < |ι₁|`) and equal positive
Bessel sample variance `ssq > 0`. -/
theorem twoSampleTStatistic_transitivity_of_besselSampleVar_eq
    (h₁ : 1 < Fintype.card ι₁) (h₃ : 0 < Fintype.card ι₃)
    (hcard_eq : Fintype.card ι₁ = Fintype.card ι₂) {x : ι₁ → ℝ} {y : ι₂ → ℝ} {z : ι₃ → ℝ}
    {ssq : ℝ} (hssq : 0 < ssq)
    (hx_var : sampleSumSqDev x / ((Fintype.card ι₁ : ℝ) - 1) = ssq)
    (hy_var : sampleSumSqDev y / ((Fintype.card ι₂ : ℝ) - 1) = ssq)
    (ht : twoSampleTStatistic x z = twoSampleTStatistic y z) :
    sampleMean x = sampleMean y ∧ twoSampleTStatistic x y = 0 := by
  have h1 : (1 : ℝ) < Fintype.card ι₁ := by exact_mod_cast h₁
  have hm_pos : (0 : ℝ) < (Fintype.card ι₁ : ℝ) - 1 := by linarith
  have hx_ss : sampleSumSqDev x = ssq * ((Fintype.card ι₁ : ℝ) - 1) :=
    (div_eq_iff hm_pos.ne').mp hx_var
  have hy_ss : sampleSumSqDev y = ssq * ((Fintype.card ι₁ : ℝ) - 1) := by
    rw [← hcard_eq] at hy_var; exact (div_eq_iff hm_pos.ne').mp hy_var
  exact twoSampleTStatistic_transitivity_of_sampleSumSqDev_eq (by omega) h₃ (by omega) hcard_eq
    (hx_ss.trans hy_ss.symm)
    (by rw [hx_ss]; linarith [mul_pos hssq hm_pos, sampleSumSqDev_nonneg z]) ht

end ThreeSampleTransitivity
end AlgebraicProperties

section StudentTDistribution

private lemma map_prod_prod_transpose (μ₁ ν₁ μ₂ ν₂ : Measure ℝ) [IsProbabilityMeasure μ₁]
    [IsProbabilityMeasure ν₁] [IsProbabilityMeasure μ₂] [IsProbabilityMeasure ν₂] :
    ((μ₁.prod ν₁).prod (μ₂.prod ν₂)).map
      (fun q : (ℝ × ℝ) × (ℝ × ℝ) ↦ ((q.1.1, q.2.1), (q.1.2, q.2.2))) =
        (μ₁.prod μ₂).prod (ν₁.prod ν₂) := by
  refine (Measure.prod_eq_generateFrom generateFrom_prod generateFrom_prod
    isPiSystem_prod isPiSystem_prod (μ₁.toFiniteSpanningSetsIn.prod μ₂.toFiniteSpanningSetsIn)
    (ν₁.toFiniteSpanningSetsIn.prod ν₂.toFiniteSpanningSetsIn) ?_).symm
  rintro _ ⟨s₁, hs₁, s₂, hs₂, rfl⟩ _ ⟨t₁, ht₁, t₂, ht₂, rfl⟩
  rw [Set.mem_ofPred_eq] at hs₁ hs₂ ht₁ ht₂
  rw [Measure.map_apply (by fun_prop) ((hs₁.prod hs₂).prod (ht₁.prod ht₂))]
  have hpre : (fun q : (ℝ × ℝ) × (ℝ × ℝ) ↦ ((q.1.1, q.2.1), (q.1.2, q.2.2))) ⁻¹'
      ((s₁ ×ˢ s₂) ×ˢ (t₁ ×ˢ t₂)) = (s₁ ×ˢ t₁) ×ˢ (s₂ ×ˢ t₂) := by
    ext ⟨⟨x₁, y₁⟩, ⟨x₂, y₂⟩⟩; simp only [Set.mem_preimage, Set.mem_prod]; tauto
  rw [hpre, Measure.prod_prod, Measure.prod_prod, Measure.prod_prod, Measure.prod_prod,
    Measure.prod_prod]; ring

section RandomVariables
variable {Ω ι₁ ι₂ : Type*} [MeasurableSpace Ω] [Fintype ι₁] [Fintype ι₂] {P : Measure Ω}

private lemma hasLaw_twoSampleTStatistic_of_cochran_pairs [IsProbabilityMeasure P]
    (h₁ : 0 < Fintype.card ι₁) (h₂ : 0 < Fintype.card ι₂)
    (hcard : 2 < Fintype.card ι₁ + Fintype.card ι₂)
    {X : Ω → ι₁ → ℝ} {Y : Ω → ι₂ → ℝ} {μ σ : ℝ} (hσ : 0 < σ)
    (hcochX : HasLaw (fun ω ↦ (sampleMean (X ω), sampleSumSqDev (X ω) / σ ^ 2))
      ((gaussianReal μ ⟨σ ^ 2 / (Fintype.card ι₁ : ℝ), by positivity⟩).prod
        (chiSquaredMeasure ((Fintype.card ι₁ : ℝ) - 1))) P)
    (hcochY : HasLaw (fun ω ↦ (sampleMean (Y ω), sampleSumSqDev (Y ω) / σ ^ 2))
      ((gaussianReal μ ⟨σ ^ 2 / (Fintype.card ι₂ : ℝ), by positivity⟩).prod
        (chiSquaredMeasure ((Fintype.card ι₂ : ℝ) - 1))) P)
    (hind_pairs : IndepFun (fun ω ↦ (sampleMean (X ω), sampleSumSqDev (X ω) / σ ^ 2))
      (fun ω ↦ (sampleMean (Y ω), sampleSumSqDev (Y ω) / σ ^ 2)) P) :
    HasLaw (fun ω ↦ twoSampleTStatistic (X ω) (Y ω))
      (studentTMeasure ((Fintype.card ι₁ : ℝ) + Fintype.card ι₂ - 2)) P := by
  let n₁ := Fintype.card ι₁; let n₂ := Fintype.card ι₂
  let N₁ := gaussianReal μ ⟨σ ^ 2 / n₁, by positivity⟩
  let N₂ := gaussianReal μ ⟨σ ^ 2 / n₂, by positivity⟩
  let C₁ := chiSquaredMeasure ((n₁ : ℝ) - 1); let C₂ := chiSquaredMeasure ((n₂ : ℝ) - 1)
  have _ : IsProbabilityMeasure N₁ := instIsProbabilityMeasureGaussianReal _ _
  have _ : IsProbabilityMeasure N₂ := instIsProbabilityMeasureGaussianReal _ _
  have _ : IsProbabilityMeasure C₁ :=
    isProbabilityMeasure_chiSquaredMeasure (by linarith [show (1 : ℝ) ≤ n₁ by exact_mod_cast h₁])
  have _ : IsProbabilityMeasure C₂ :=
    isProbabilityMeasure_chiSquaredMeasure (by linarith [show (1 : ℝ) ≤ n₂ by exact_mod_cast h₂])
  let fZ : ℝ × ℝ → ℝ := fun p ↦ (p.1 - p.2) / (σ * twoSampleStdErrFactor ι₁ ι₂)
  let fV : ℝ × ℝ → ℝ := fun p ↦ p.1 + p.2
  let ν : ℝ := (n₁ : ℝ) + n₂ - 2; have hν : 0 < ν := card_add_sub_two_pos hcard
  have hfZ_law : HasLaw fZ (gaussianReal 0 1) (N₁.prod N₂) := by
    have hcon := hasLaw_twoSample_contrast_of_indepFun h₁ h₂ hσ
      (indepFun_prod measurable_id measurable_id) (measurePreserving_fst (μ := N₁) (ν := N₂)).hasLaw
      (measurePreserving_snd (μ := N₁) (ν := N₂)).hasLaw
    have hscale : (gaussianReal 0 ⟨σ ^ 2, sq_nonneg σ⟩).map (fun u : ℝ ↦ -(1 / σ) * u) =
        gaussianReal 0 1 := by
      rw [gaussianReal_map_const_mul (μ := (0 : ℝ)) (v := ⟨σ ^ 2, sq_nonneg σ⟩) (-(1 / σ)),
        mul_zero]; congr 1; apply NNReal.coe_injective
      change (-(1 / σ)) ^ 2 * σ ^ 2 = 1; field_simp [hσ.ne']
    refine ((HasLaw.mk (by fun_prop) hscale).fun_comp hcon).congr (ae_of_all _ fun p ↦ ?_)
    dsimp only [Function.comp_apply, fZ, id_eq]
    have hsqrt_ne : √((n₁ : ℝ) * n₂ / ((n₁ : ℝ) + n₂)) ≠ 0 :=
      (Real.sqrt_pos.mpr (by positivity)).ne'
    rw [twoSampleStdErrFactor_eq_sqrt_add_div_mul h₁ h₂, show √(((n₁ : ℝ) + n₂) /
      ((n₁ : ℝ) * n₂)) = (√((n₁ : ℝ) * n₂ / ((n₁ : ℝ) + n₂)))⁻¹ by rw [← Real.sqrt_inv, inv_div]]
    field_simp [hσ.ne', hsqrt_ne]; ring
  have hfV_law : HasLaw fV (chiSquaredMeasure ν) (C₁.prod C₂) := by
    have hadd := (indepFun_prod measurable_id measurable_id (μ := C₁) (ν := C₂)).hasLaw_add
      (measurePreserving_fst (μ := C₁) (ν := C₂)).hasLaw
      (measurePreserving_snd (μ := C₁) (ν := C₂)).hasLaw
    rwa [chiSquaredMeasure_conv_chiSquaredMeasure
      (by linarith [show (1 : ℝ) ≤ n₁ by exact_mod_cast h₁])
      (by linarith [show (1 : ℝ) ≤ n₂ by exact_mod_cast h₂]),
      show ((n₁ : ℝ) - 1) + ((n₂ : ℝ) - 1) = ν by simp only [ν]; ring] at hadd
  have hZV_joint := (HasLaw.mk (by fun_prop) (show ((N₁.prod N₂).prod (C₁.prod C₂)).map
      (Prod.map fZ fV) = (gaussianReal 0 1).prod (chiSquaredMeasure ν) by
      rw [← Measure.map_prod_map _ _ (by fun_prop) (by fun_prop), hfZ_law.map_eq,
        hfV_law.map_eq])).fun_comp
    ((HasLaw.mk (by fun_prop) (map_prod_prod_transpose N₁ C₁ N₂ C₂)).fun_comp
      (hind_pairs.hasLaw_prod hcochX hcochY))
  have _ : IsProbabilityMeasure (gaussianReal 0 1) := instIsProbabilityMeasureGaussianReal _ _
  have _ : IsProbabilityMeasure (chiSquaredMeasure ν) :=
    isProbabilityMeasure_chiSquaredMeasure hν.le
  have hZ := MeasureTheory.measurePreserving_fst.hasLaw.fun_comp hZV_joint
  have hV := MeasureTheory.measurePreserving_snd.hasLaw.fun_comp hZV_joint
  refine (hasLaw_studentT_of_gaussian_chiSquared hν
    ((indepFun_iff_hasLaw_prodMk_prod hZ hV).2 hZV_joint) hZ hV).congr (ae_of_all _ fun ω ↦ ?_)
  dsimp only [fZ, fV, Prod.map_apply]
  rw [twoSampleTStatistic_apply, show (sampleSumSqDev (X ω) / σ ^ 2 +
      sampleSumSqDev (Y ω) / σ ^ 2) / ν = pooledSampleVar (X ω) (Y ω) / σ ^ 2 by
        simp only [pooledSampleVar_apply, ν, n₁, n₂]; ring,
    Real.sqrt_div (pooledSampleVar_nonneg hcard _ _), Real.sqrt_sq hσ.le]
  by_cases hp0 : √(pooledSampleVar (X ω) (Y ω)) = 0
  · rw [hp0, zero_div, zero_mul, div_zero, div_zero]
  · field_simp [hσ.ne', hp0, (twoSampleStdErrFactor_pos h₁ h₂).ne']

/-- **Exact Student-$t$ law under the equal-mean Gaussian null** (`0 < σ`, `0 < |ι₁|`,
`0 < |ι₂|`, `2 < |ι₁| + |ι₂|`). -/
theorem hasLaw_twoSampleTStatistic_of_indepFun
    (h₁ : 0 < Fintype.card ι₁) (h₂ : 0 < Fintype.card ι₂)
    (hcard : 2 < Fintype.card ι₁ + Fintype.card ι₂)
    {X : ι₁ → Ω → ℝ} {Y : ι₂ → Ω → ℝ} {μ σ : ℝ} (hσ : 0 < σ)
    (hindX : iIndepFun X P) (hindY : iIndepFun Y P)
    (hindXY : IndepFun (fun ω i ↦ X i ω) (fun ω j ↦ Y j ω) P)
    (hX : ∀ i, HasLaw (X i) (gaussianReal μ ⟨σ ^ 2, sq_nonneg σ⟩) P)
    (hY : ∀ j, HasLaw (Y j) (gaussianReal μ ⟨σ ^ 2, sq_nonneg σ⟩) P) :
    HasLaw (fun ω ↦ twoSampleTStatistic (fun i ↦ X i ω) (fun j ↦ Y j ω))
      (studentTMeasure ((Fintype.card ι₁ : ℝ) + Fintype.card ι₂ - 2)) P := by
  have _ : Nonempty ι₁ := Fintype.card_pos_iff.mp h₁
  have _ : Nonempty ι₂ := Fintype.card_pos_iff.mp h₂
  have _ : IsProbabilityMeasure P := hindX.isProbabilityMeasure
  exact hasLaw_twoSampleTStatistic_of_cochran_pairs h₁ h₂ hcard hσ
    (hasLaw_sampleMean_sampleSumSqDev_of_iIndepFun hσ hindX hX)
    (hasLaw_sampleMean_sampleSumSqDev_of_iIndepFun hσ hindY hY)
    (hindXY.comp (measurable_sampleMean.prodMk (measurable_sampleSumSqDev.div_const _))
      (measurable_sampleMean.prodMk (measurable_sampleSumSqDev.div_const _)))

/-- **Exact Student-$t$ law for the centered two-sample difference** (`X i ~ N(μ₁, σ ^ 2)`,
`Y j ~ N(μ₂, σ ^ 2)`, `0 < σ`, `0 < |ι₁|`, `0 < |ι₂|`, `2 < |ι₁| + |ι₂|`). -/
theorem hasLaw_twoSampleTStatistic_sub_of_indepFun
    (h₁ : 0 < Fintype.card ι₁) (h₂ : 0 < Fintype.card ι₂)
    (hcard : 2 < Fintype.card ι₁ + Fintype.card ι₂)
    {X : ι₁ → Ω → ℝ} {Y : ι₂ → Ω → ℝ} {μ₁ μ₂ σ : ℝ} (hσ : 0 < σ)
    (hindX : iIndepFun X P) (hindY : iIndepFun Y P)
    (hindXY : IndepFun (fun ω i ↦ X i ω) (fun ω j ↦ Y j ω) P)
    (hX : ∀ i, HasLaw (X i) (gaussianReal μ₁ ⟨σ ^ 2, sq_nonneg σ⟩) P)
    (hY : ∀ j, HasLaw (Y j) (gaussianReal μ₂ ⟨σ ^ 2, sq_nonneg σ⟩) P) :
    HasLaw (fun ω ↦ ((sampleMean (fun i ↦ X i ω) - sampleMean (fun j ↦ Y j ω)) - (μ₁ - μ₂)) /
        (√(pooledSampleVar (fun i ↦ X i ω) (fun j ↦ Y j ω)) * twoSampleStdErrFactor ι₁ ι₂))
      (studentTMeasure ((Fintype.card ι₁ : ℝ) + Fintype.card ι₂ - 2)) P := by
  have _ : Nonempty ι₁ := Fintype.card_pos_iff.mp h₁
  have _ : Nonempty ι₂ := Fintype.card_pos_iff.mp h₂
  refine (hasLaw_twoSampleTStatistic_of_indepFun h₁ h₂ hcard hσ
    (hindX.comp (fun _ u ↦ u - μ₁) fun _ ↦ measurable_id.sub_const μ₁)
    (hindY.comp (fun _ u ↦ u - μ₂) fun _ ↦ measurable_id.sub_const μ₂)
    (hindXY.comp (φ := fun (c : ι₁ → ℝ) i ↦ c i - μ₁) (ψ := fun (c : ι₂ → ℝ) j ↦ c j - μ₂)
      (by fun_prop) (by fun_prop))
    (fun i ↦ (HasLaw.mk (X := fun u : ℝ ↦ u - μ₁) (by fun_prop) (by rw [gaussianReal_map_sub_const
      (μ := μ₁) (v := ⟨σ ^ 2, sq_nonneg σ⟩) μ₁, sub_self])).fun_comp (hX i))
    (fun j ↦ (HasLaw.mk (X := fun u : ℝ ↦ u - μ₂) (by fun_prop) (by rw [gaussianReal_map_sub_const
      (μ := μ₂) (v := ⟨σ ^ 2, sq_nonneg σ⟩) μ₂, sub_self])).fun_comp (hY j))).congr
    (ae_of_all _ fun ω ↦ ?_)
  dsimp only [Function.comp_apply]
  rw [twoSampleTStatistic_apply, show (fun i ↦ X i ω - μ₁) = fun i ↦ X i ω + -μ₁ from rfl,
    show (fun j ↦ Y j ω - μ₂) = fun j ↦ Y j ω + -μ₂ from rfl, sampleMean_add_const,
    sampleMean_add_const, pooledSampleVar_add_const]; ring_nf

/-- Joint `iIndepFun (Sum.elim X Y) P` formulation of the exact two-sample Student-$t$ law. -/
theorem hasLaw_twoSampleTStatistic_of_iIndepFun_sumElim
    (h₁ : 0 < Fintype.card ι₁) (h₂ : 0 < Fintype.card ι₂)
    (hcard : 2 < Fintype.card ι₁ + Fintype.card ι₂)
    {X : ι₁ → Ω → ℝ} {Y : ι₂ → Ω → ℝ} {μ σ : ℝ} (hσ : 0 < σ)
    (hind : iIndepFun (Sum.elim X Y) P)
    (hX : ∀ i, HasLaw (X i) (gaussianReal μ ⟨σ ^ 2, sq_nonneg σ⟩) P)
    (hY : ∀ j, HasLaw (Y j) (gaussianReal μ ⟨σ ^ 2, sq_nonneg σ⟩) P) :
    HasLaw (fun ω ↦ twoSampleTStatistic (fun i ↦ X i ω) (fun j ↦ Y j ω))
      (studentTMeasure ((Fintype.card ι₁ : ℝ) + Fintype.card ι₂ - 2)) P := by
  classical
  let S : Finset (ι₁ ⊕ ι₂) := (Finset.univ : Finset ι₁).image Sum.inl
  let T : Finset (ι₁ ⊕ ι₂) := (Finset.univ : Finset ι₂).image Sum.inr
  have hST : Disjoint S T := by
    rw [Finset.disjoint_left]; intro a ha hb
    rcases Finset.mem_image.mp ha with ⟨i, _, rfl⟩
    rcases Finset.mem_image.mp hb with ⟨j, _, hj⟩; cases hj
  exact hasLaw_twoSampleTStatistic_of_indepFun h₁ h₂ hcard hσ
    (iIndepFun.precomp (f := Sum.elim X Y) Sum.inl_injective hind)
    (iIndepFun.precomp (f := Sum.elim X Y) Sum.inr_injective hind)
    ((hind.indepFun_finset₀ S T hST
      (Sum.rec (fun i ↦ (hX i).aemeasurable) (fun j ↦ (hY j).aemeasurable))).comp
      (φ := fun (f : S → ℝ) i ↦ f ⟨Sum.inl i, Finset.mem_image_of_mem _ (Finset.mem_univ i)⟩)
      (ψ := fun (g : T → ℝ) j ↦ g ⟨Sum.inr j, Finset.mem_image_of_mem _ (Finset.mem_univ j)⟩)
      (Measurable.of_eval fun _ ↦ measurable_pi_apply _)
      (Measurable.of_eval fun _ ↦ measurable_pi_apply _)) hX hY

end RandomVariables

/-- Product-measure `HasLaw` form of the exact Student-$t$ distribution for `twoSampleTStatistic`.
-/
theorem hasLaw_twoSampleTStatistic_pi_gaussianReal {ι₁ ι₂ : Type*} [Fintype ι₁] [Fintype ι₂]
    (h₁ : 0 < Fintype.card ι₁) (h₂ : 0 < Fintype.card ι₂)
    (hcard : 2 < Fintype.card ι₁ + Fintype.card ι₂) (μ : ℝ) {σ : ℝ} (hσ : 0 < σ) :
    HasLaw (fun p : (ι₁ → ℝ) × (ι₂ → ℝ) ↦ twoSampleTStatistic p.1 p.2)
      (studentTMeasure ((Fintype.card ι₁ : ℝ) + Fintype.card ι₂ - 2))
      ((Measure.pi fun _ : ι₁ ↦ gaussianReal μ ⟨σ ^ 2, sq_nonneg σ⟩).prod
        (Measure.pi fun _ : ι₂ ↦ gaussianReal μ ⟨σ ^ 2, sq_nonneg σ⟩)) := by
  have _ : Nonempty ι₁ := Fintype.card_pos_iff.mp h₁
  have _ : Nonempty ι₂ := Fintype.card_pos_iff.mp h₂
  let _ : IsProbabilityMeasure (gaussianReal μ ⟨σ ^ 2, sq_nonneg σ⟩) :=
    instIsProbabilityMeasureGaussianReal _ _
  have hmX : Measurable (fun x : ι₁ → ℝ ↦ (sampleMean x, sampleSumSqDev x / σ ^ 2)) :=
    measurable_sampleMean.prodMk (measurable_sampleSumSqDev.div_const _)
  have hmY : Measurable (fun y : ι₂ → ℝ ↦ (sampleMean y, sampleSumSqDev y / σ ^ 2)) :=
    measurable_sampleMean.prodMk (measurable_sampleSumSqDev.div_const _)
  exact hasLaw_twoSampleTStatistic_of_cochran_pairs h₁ h₂ hcard hσ
    ((HasLaw.mk hmX.aemeasurable
      (map_sampleMean_sampleSumSqDev_pi_gaussianReal μ hσ)).comp measurePreserving_fst.hasLaw)
    ((HasLaw.mk hmY.aemeasurable
      (map_sampleMean_sampleSumSqDev_pi_gaussianReal μ hσ)).comp measurePreserving_snd.hasLaw)
    ((indepFun_prod measurable_id measurable_id).comp hmX hmY)

end StudentTDistribution

section PValues

/-- Two-sided Student-$t$ $p$-value `2 * (1 - cdf (studentTMeasure ν) |t|)` for `0 < ν`. -/
def studentTTwoSidedPValue (ν t : ℝ) : ℝ := 2 * (1 - cdf (studentTMeasure ν) |t|)

lemma studentTTwoSidedPValue_def (ν t : ℝ) :
    studentTTwoSidedPValue ν t = 2 * (1 - cdf (studentTMeasure ν) |t|) := rfl

@[simp, grind =]
theorem studentTTwoSidedPValue_neg (ν t : ℝ) :
    studentTTwoSidedPValue ν (-t) = studentTTwoSidedPValue ν t := by
  rw [studentTTwoSidedPValue_def, studentTTwoSidedPValue_def, abs_neg]

@[simp, grind =]
theorem studentTTwoSidedPValue_abs (ν t : ℝ) :
    studentTTwoSidedPValue ν |t| = studentTTwoSidedPValue ν t := by
  rw [studentTTwoSidedPValue_def, studentTTwoSidedPValue_def, abs_abs]

/-- Measurability of `studentTTwoSidedPValue ν`. -/
@[fun_prop]
lemma measurable_studentTTwoSidedPValue (ν : ℝ) : Measurable (studentTTwoSidedPValue ν) := by
  change Measurable fun t ↦ 2 * (1 - cdf (studentTMeasure ν) |t|)
  exact measurable_const.mul (measurable_const.sub
    ((monotone_cdf (studentTMeasure ν)).measurable.comp continuous_abs.measurable))

/-- Continuity of `studentTTwoSidedPValue ν` for `0 < ν`. -/
theorem continuous_studentTTwoSidedPValue {ν : ℝ} (hν : 0 < ν) :
    Continuous (studentTTwoSidedPValue ν) := by
  change Continuous fun t ↦ 2 * (1 - cdf (studentTMeasure ν) |t|)
  exact continuous_const.mul
    (continuous_const.sub ((continuous_cdf_studentTMeasure hν).comp continuous_abs))

/-- Beta identity: for `0 < ν`,
`studentTTwoSidedPValue ν t = regularizedIncompleteBeta (ν / 2) (1 / 2) (ν / (ν + t ^ 2))`. -/
theorem studentTTwoSidedPValue_eq_regularizedIncompleteBeta {ν : ℝ} (hν : 0 < ν) (t : ℝ) :
    studentTTwoSidedPValue ν t = regularizedIncompleteBeta (ν / 2) (1 / 2) (ν / (ν + t ^ 2)) := by
  rw [studentTTwoSidedPValue_def, cdf_studentTMeasure_eq hν |t|,
    ite_eq_right (not_lt_of_ge (abs_nonneg t)), sq_abs]; ring

/-- Value at zero: `studentTTwoSidedPValue ν 0 = 1` for `0 < ν`. -/
@[simp]
theorem studentTTwoSidedPValue_zero {ν : ℝ} (hν : 0 < ν) : studentTTwoSidedPValue ν 0 = 1 := by
  rw [studentTTwoSidedPValue_eq_regularizedIncompleteBeta hν 0, sq, mul_zero, add_zero,
    div_self hν.ne', regularizedIncompleteBeta_eq_one_of_one_le (by positivity) one_half_pos le_rfl]

/-- Range inclusion `studentTTwoSidedPValue ν t ∈ Set.Ioc 0 1` for `0 < ν`. -/
theorem studentTTwoSidedPValue_mem_Ioc {ν : ℝ} (hν : 0 < ν) (t : ℝ) :
    studentTTwoSidedPValue ν t ∈ Set.Ioc 0 1 := by
  rw [studentTTwoSidedPValue_eq_regularizedIncompleteBeta hν]
  exact ⟨(regularizedIncompleteBeta_pos_iff (by positivity) one_half_pos).2 (by positivity),
    regularizedIncompleteBeta_le_one _ _ _⟩

/-- Strict upper bound `studentTTwoSidedPValue ν t < 1 ↔ t ≠ 0` for `0 < ν`. -/
theorem studentTTwoSidedPValue_lt_one_iff {ν : ℝ} (hν : 0 < ν) (t : ℝ) :
    studentTTwoSidedPValue ν t < 1 ↔ t ≠ 0 := by
  rw [studentTTwoSidedPValue_eq_regularizedIncompleteBeta hν,
    regularizedIncompleteBeta_lt_one_iff (by positivity) one_half_pos,
    div_lt_one (by positivity), lt_add_iff_pos_right, sq_pos_iff]

/-- Tail-probability identity: for `0 < ν`,
`studentTTwoSidedPValue ν t = (studentTMeasure ν).real {x | |t| ≤ |x|}`. -/
theorem studentTTwoSidedPValue_eq_measureReal {ν : ℝ} (hν : 0 < ν) (t : ℝ) :
    studentTTwoSidedPValue ν t = (studentTMeasure ν).real {x : ℝ | |t| ≤ |x|} := by
  have _ : IsProbabilityMeasure (studentTMeasure ν) := isProbabilityMeasure_studentTMeasure hν
  have _ : NullSingletonClass (studentTMeasure ν) :=
    ⟨fun x ↦ studentTMeasure_absolutelyContinuous ν (measure_singleton x)⟩
  rcases eq_or_lt_of_le (abs_nonneg t) with ht0 | ht_pos
  · obtain rfl : t = 0 := abs_eq_zero.mp ht0.symm; simp [studentTTwoSidedPValue_zero hν]
  · have hsplit : {x : ℝ | |t| ≤ |x|} = Set.Iic (-|t|) ∪ Set.Ici |t| := by
      ext x; simp only [Set.mem_ofPred_eq, Set.mem_union, Set.mem_Iic, Set.mem_Ici, le_abs']
    have hdisj : Disjoint (Set.Iic (-|t|)) (Set.Ici |t|) := Set.disjoint_left.mpr fun x h1 h2 ↦ by
      simp only [Set.mem_Iic, Set.mem_Ici] at h1 h2; linarith
    have hleft : (studentTMeasure ν).real (Set.Iic (-|t|)) = 1 - cdf (studentTMeasure ν) |t| := by
      rw [← cdf_eq_real, cdf_studentTMeasure_eq hν (-|t|), cdf_studentTMeasure_eq hν |t|,
        ite_eq_left (neg_lt_zero.mpr ht_pos), ite_eq_right (not_lt.mpr ht_pos.le), neg_sq]; ring
    rw [hsplit, measureReal_union hdisj measurableSet_Ici, hleft, measureReal_congr
      (Ioi_ae_eq_Ici (a := |t|)).symm, Measure.measureReal_Ioi_eq_one_sub_cdf,
      studentTTwoSidedPValue_def]; ring

/-- Antitonicity in `|t|`: for `0 < ν`,
`studentTTwoSidedPValue ν t₂ ≤ studentTTwoSidedPValue ν t₁ ↔ |t₁| ≤ |t₂|`. -/
theorem studentTTwoSidedPValue_le_iff_abs_le {ν : ℝ} (hν : 0 < ν) {t₁ t₂ : ℝ} :
    studentTTwoSidedPValue ν t₂ ≤ studentTTwoSidedPValue ν t₁ ↔ |t₁| ≤ |t₂| := by
  have hle := (strictMono_cdf_studentTMeasure hν).le_iff_le (a := |t₁|) (b := |t₂|)
  rw [studentTTwoSidedPValue_def, studentTTwoSidedPValue_def, ← hle]
  constructor <;> intro h <;> linarith

/-- Strict antitonicity in `|t|`: for `0 < ν`,
`studentTTwoSidedPValue ν t₂ < studentTTwoSidedPValue ν t₁ ↔ |t₁| < |t₂|`. -/
theorem studentTTwoSidedPValue_lt_iff_abs_lt {ν : ℝ} (hν : 0 < ν) {t₁ t₂ : ℝ} :
    studentTTwoSidedPValue ν t₂ < studentTTwoSidedPValue ν t₁ ↔ |t₁| < |t₂| := by
  have hlt := (strictMono_cdf_studentTMeasure hν).lt_iff_lt (a := |t₁|) (b := |t₂|)
  rw [studentTTwoSidedPValue_def, studentTTwoSidedPValue_def, ← hlt]
  constructor <;> intro h <;> linarith

/-- CDF threshold equivalence:
`studentTTwoSidedPValue ν t ≤ α ↔ 1 - α / 2 ≤ cdf (studentTMeasure ν) |t|`. -/
theorem studentTTwoSidedPValue_le_iff_cdf (ν t α : ℝ) :
    studentTTwoSidedPValue ν t ≤ α ↔ 1 - α / 2 ≤ cdf (studentTMeasure ν) |t| := by
  rw [studentTTwoSidedPValue_def]; constructor <;> intro h <;> linarith

/-- Explicit incomplete-beta-inverse formula for `(studentTMeasure ν).quantile (1 - α / 2)`
when `0 < ν` and `α ∈ (0, 1)`. -/
theorem quantile_one_sub_half_studentTMeasure {ν : ℝ} (hν : 0 < ν) {α : ℝ}
    (hα0 : 0 < α) (hα1 : α < 1) : (studentTMeasure ν).quantile (1 - α / 2) =
    √(ν * (1 / inverseRegularizedIncompleteBeta (ν / 2) (1 / 2) α - 1)) := by
  have hq := quantile_studentTMeasure hν (u := 1 - α / 2) ⟨by linarith, by linarith⟩
  rw [hq, ite_eq_right (by linarith : ¬ (1 - α / 2 < 1 / 2)),
    ite_eq_right (by linarith : 1 - α / 2 ≠ 1 / 2), show 2 * (1 - (1 - α / 2)) = α by ring]

/-- Attainment of `α ∈ (0, 1)` at `(studentTMeasure ν).quantile (1 - α / 2)` when `0 < ν`. -/
theorem studentTTwoSidedPValue_quantile_eq {ν : ℝ} (hν : 0 < ν) {α : ℝ}
    (hα0 : 0 < α) (hα1 : α < 1) :
    studentTTwoSidedPValue ν ((studentTMeasure ν).quantile (1 - α / 2)) = α := by
  have hpos := quantile_studentTMeasure_pos hν (u := 1 - α / 2) ⟨by linarith, by linarith⟩
  rw [studentTTwoSidedPValue_def, abs_of_pos hpos,
    Measure.cdf_quantile _ (continuous_cdf_studentTMeasure hν) (by linarith) (by linarith)]; ring

/-- Critical-value rejection equivalence (`0 < ν`, `α ∈ (0, 1)`). -/
theorem studentTTwoSidedPValue_le_iff_quantile {ν : ℝ} (hν : 0 < ν) {α : ℝ}
    (hα0 : 0 < α) (hα1 : α < 1) (t : ℝ) :
    studentTTwoSidedPValue ν t ≤ α ↔ (studentTMeasure ν).quantile (1 - α / 2) ≤ |t| := by
  nth_rw 1 [← studentTTwoSidedPValue_quantile_eq hν hα0 hα1]
  rw [studentTTwoSidedPValue_le_iff_abs_le hν, abs_of_pos
    (quantile_studentTMeasure_pos hν (u := 1 - α / 2) ⟨by linarith, by linarith⟩)]

/-- Strict critical-value rejection equivalence (`0 < ν`, `α ∈ (0, 1)`). -/
theorem studentTTwoSidedPValue_lt_iff_quantile {ν : ℝ} (hν : 0 < ν) {α : ℝ}
    (hα0 : 0 < α) (hα1 : α < 1) (t : ℝ) :
    studentTTwoSidedPValue ν t < α ↔ (studentTMeasure ν).quantile (1 - α / 2) < |t| := by
  nth_rw 1 [← studentTTwoSidedPValue_quantile_eq hν hα0 hα1]
  rw [studentTTwoSidedPValue_lt_iff_abs_lt hν, abs_of_pos
    (quantile_studentTMeasure_pos hν (u := 1 - α / 2) ⟨by linarith, by linarith⟩)]

/-- **Exact null calibration of `studentTTwoSidedPValue`** (`0 < ν`, `α ∈ [0, 1]`). -/
theorem measureReal_studentTTwoSidedPValue_le_eq {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    {T : Ω → ℝ} {ν α : ℝ} (hν : 0 < ν) (hT : HasLaw T (studentTMeasure ν) P)
    (hα : α ∈ Set.Icc (0 : ℝ) 1) : P.real {ω | studentTTwoSidedPValue ν (T ω) ≤ α} = α := by
  have _ : IsProbabilityMeasure (studentTMeasure ν) := isProbabilityMeasure_studentTMeasure hν
  have _ : IsProbabilityMeasure P := hT.isProbabilityMeasure
  have _ : NullSingletonClass (studentTMeasure ν) :=
    ⟨fun x ↦ studentTMeasure_absolutelyContinuous ν (measure_singleton x)⟩
  have hmeas : MeasurableSet {t : ℝ | studentTTwoSidedPValue ν t ≤ α} :=
    measurableSet_le (measurable_studentTTwoSidedPValue ν) measurable_const
  rw [show {ω | studentTTwoSidedPValue ν (T ω) ≤ α} =
        T ⁻¹' {t : ℝ | studentTTwoSidedPValue ν t ≤ α} from rfl,
    ← map_measureReal_apply_of_aemeasurable hT.aemeasurable hmeas, hT.map_eq]
  rcases eq_or_lt_of_le hα.1 with rfl | hα0
  · have h0 : {t : ℝ | studentTTwoSidedPValue ν t ≤ 0} = ∅ := Set.eq_empty_of_forall_notMem
      fun t ht ↦ not_le_of_gt (studentTTwoSidedPValue_mem_Ioc hν t).1 ht
    rw [h0, measureReal_empty]
  rcases eq_or_lt_of_le hα.2 with rfl | hα1
  · have h1 : {t : ℝ | studentTTwoSidedPValue ν t ≤ 1} = Set.univ :=
      Set.eq_univ_of_forall fun t ↦ (studentTTwoSidedPValue_mem_Ioc hν t).2
    rw [h1, probReal_univ]
  · set q := (studentTMeasure ν).quantile (1 - α / 2)
    have hq_pos := quantile_studentTMeasure_pos hν (u := 1 - α / 2) ⟨by linarith, by linarith⟩
    have hneg : cdf (studentTMeasure ν) (-q) = 1 - cdf (studentTMeasure ν) q := by
      rw [cdf_studentTMeasure_eq hν (-q), cdf_studentTMeasure_eq hν q,
        ite_eq_left (neg_lt_zero.mpr hq_pos), ite_eq_right (not_lt.mpr hq_pos.le), neg_sq]; ring
    have hset : {t : ℝ | studentTTwoSidedPValue ν t ≤ α} = (Set.Ioo (-q) q)ᶜ := by
      ext t; rw [Set.mem_ofPred_eq, Set.mem_compl_iff, Set.mem_Ioo,
        studentTTwoSidedPValue_le_iff_quantile hν hα0 hα1 t, not_and_or, not_lt, not_lt, le_abs]
      exact ⟨fun h ↦ h.elim Or.inr (fun h2 ↦ Or.inl (by linarith)),
        fun h ↦ h.elim (fun h1 ↦ Or.inr (by linarith)) Or.inl⟩
    rw [hset, probReal_compl_eq_one_sub measurableSet_Ioo,
      measureReal_congr (Ioo_ae_eq_Ioc (a := -q) (b := q)),
      Measure.measureReal_Ioc_eq_cdf_sub _ (by linarith), hneg,
      Measure.cdf_quantile _ (continuous_cdf_studentTMeasure hν) (by linarith) (by linarith)]; ring

section TwoSampleCalibration
variable {Ω ι₁ ι₂ : Type*} [MeasurableSpace Ω] [Fintype ι₁] [Fintype ι₂] {P : Measure Ω}

/-- **Exact null Type I error calibration for the two-sample pooled $t$-test** (`α ∈ [0, 1]`). -/
theorem measureReal_studentTTwoSidedPValue_twoSampleTStatistic_le_eq
    (h₁ : 0 < Fintype.card ι₁) (h₂ : 0 < Fintype.card ι₂)
    (hcard : 2 < Fintype.card ι₁ + Fintype.card ι₂) {X : ι₁ → Ω → ℝ} {Y : ι₂ → Ω → ℝ}
    {μ σ α : ℝ} (hσ : 0 < σ) (hindX : iIndepFun X P) (hindY : iIndepFun Y P)
    (hindXY : IndepFun (fun ω i ↦ X i ω) (fun ω j ↦ Y j ω) P)
    (hX : ∀ i, HasLaw (X i) (gaussianReal μ ⟨σ ^ 2, sq_nonneg σ⟩) P)
    (hY : ∀ j, HasLaw (Y j) (gaussianReal μ ⟨σ ^ 2, sq_nonneg σ⟩) P)
    (hα : α ∈ Set.Icc (0 : ℝ) 1) : P.real {ω | studentTTwoSidedPValue
      ((Fintype.card ι₁ : ℝ) + Fintype.card ι₂ - 2)
      (twoSampleTStatistic (fun i ↦ X i ω) (fun j ↦ Y j ω)) ≤ α} = α :=
  measureReal_studentTTwoSidedPValue_le_eq (card_add_sub_two_pos hcard)
    (hasLaw_twoSampleTStatistic_of_indepFun h₁ h₂ hcard hσ hindX hindY hindXY hX hY) hα

/-- **Type I error bound for the two-sample pooled $t$-test** at any `0 ≤ α`. -/
theorem measureReal_studentTTwoSidedPValue_twoSampleTStatistic_le
    (h₁ : 0 < Fintype.card ι₁) (h₂ : 0 < Fintype.card ι₂)
    (hcard : 2 < Fintype.card ι₁ + Fintype.card ι₂) {X : ι₁ → Ω → ℝ} {Y : ι₂ → Ω → ℝ}
    {μ σ α : ℝ} (hσ : 0 < σ) (hindX : iIndepFun X P) (hindY : iIndepFun Y P)
    (hindXY : IndepFun (fun ω i ↦ X i ω) (fun ω j ↦ Y j ω) P)
    (hX : ∀ i, HasLaw (X i) (gaussianReal μ ⟨σ ^ 2, sq_nonneg σ⟩) P)
    (hY : ∀ j, HasLaw (Y j) (gaussianReal μ ⟨σ ^ 2, sq_nonneg σ⟩) P) (hα : 0 ≤ α) :
    P.real {ω | studentTTwoSidedPValue ((Fintype.card ι₁ : ℝ) + Fintype.card ι₂ - 2)
      (twoSampleTStatistic (fun i ↦ X i ω) (fun j ↦ Y j ω)) ≤ α} ≤ α := by
  have _ : IsProbabilityMeasure P := hindX.isProbabilityMeasure
  rcases le_or_gt α 1 with hα1 | hα1
  · exact (measureReal_studentTTwoSidedPValue_le_eq (card_add_sub_two_pos hcard)
      (hasLaw_twoSampleTStatistic_of_indepFun h₁ h₂ hcard hσ hindX hindY hindXY hX hY)
      ⟨hα, hα1⟩).le
  · exact (measureReal_mono (Set.subset_univ _)).trans_eq probReal_univ |>.trans hα1.le

end TwoSampleCalibration
end PValues

section Witnesses

private lemma sampleMean_fin2 (a b : ℝ) : sampleMean (![a, b] : Fin 2 → ℝ) = (a + b) / 2 := by
  rw [sampleMean_apply, Fin.sum_univ_two]; norm_num

private lemma sampleSumSqDev_fin2 (a b : ℝ) :
    sampleSumSqDev (![a, b] : Fin 2 → ℝ) = (a - b) ^ 2 / 2 := by
  rw [sampleSumSqDev_apply, Fin.sum_univ_two, sampleMean_fin2]; norm_num; ring

private lemma sampleMean_fin3 (a b c : ℝ) :
    sampleMean (![a, b, c] : Fin 3 → ℝ) = (a + b + c) / 3 := by
  rw [sampleMean_apply, Fin.sum_univ_three]; norm_num

private lemma sampleSumSqDev_fin3 (a b c : ℝ) :
    sampleSumSqDev (![a, b, c] : Fin 3 → ℝ) = ((a - b) ^ 2 + (b - c) ^ 2 + (c - a) ^ 2) / 3 := by
  rw [sampleSumSqDev_apply, Fin.sum_univ_three, sampleMean_fin3]; norm_num; ring

private lemma twoSampleTStatistic_fin2_eq {a b c d r : ℝ} (hr : 0 ≤ r)
    (hsq : ((a - b) ^ 2 / 2 + (c - d) ^ 2 / 2) / 2 = r ^ 2) :
    twoSampleTStatistic (![a, b] : Fin 2 → ℝ) ![c, d] = ((a + b) / 2 - (c + d) / 2) / r := by
  rw [twoSampleTStatistic_apply, pooledSampleVar_apply, sampleMean_fin2, sampleMean_fin2,
    sampleSumSqDev_fin2, sampleSumSqDev_fin2, twoSampleStdErrFactor_def]
  norm_num [show (Fintype.card (Fin 2) : ℝ) = 2 by simp]
  rw [← Real.sqrt_div (by positivity), hsq, Real.sqrt_sq hr]

/-- Concrete numerical witness on `Fin 2 × Fin 3`: `twoSampleTStatistic ![2, 4] ![0, 2, 4] = 3 / 5`
and `twoSampleTStatistic ![0, 2, 4] ![2, 4] = -(3 / 5)`. -/
theorem twoSampleTStatistic_fin2_fin3_witness :
    let x : Fin 2 → ℝ := ![2, 4]; let y : Fin 3 → ℝ := ![0, 2, 4]
    sampleMean x = 3 ∧ sampleMean y = 2 ∧ sampleSumSqDev x = 2 ∧ sampleSumSqDev y = 8 ∧
      pooledSampleVar x y = 10 / 3 ∧ twoSampleTStatistic x y = 3 / 5 ∧
      twoSampleTStatistic y x = -(3 / 5) := by
  intro x y
  have hp : pooledSampleVar x y = 10 / 3 := by
    rw [pooledSampleVar_apply, sampleSumSqDev_fin2, sampleSumSqDev_fin3]; norm_num
  have ht : twoSampleTStatistic x y = 3 / 5 := by
    rw [twoSampleTStatistic_apply, sampleMean_fin2, sampleMean_fin3, hp, twoSampleStdErrFactor_def,
      ← Real.sqrt_mul (by norm_num), show (10 / 3 : ℝ) * (1 / (Fintype.card (Fin 2) : ℝ) +
        1 / (Fintype.card (Fin 3) : ℝ)) = (5 / 3) ^ 2 by norm_num, Real.sqrt_sq (by norm_num)]
    norm_num
  exact ⟨by rw [sampleMean_fin2]; norm_num, by rw [sampleMean_fin3]; norm_num,
    by rw [sampleSumSqDev_fin2]; norm_num, by rw [sampleSumSqDev_fin3]; norm_num,
    hp, ht, by rw [twoSampleTStatistic_swap, ht]⟩

/-- Concrete equal-variance transitivity witness on `Fin 3`. -/
theorem twoSampleTStatistic_fin3_equal_variance_transitivity_witness :
    let x : Fin 3 → ℝ := ![0, 1, 2]; let y : Fin 3 → ℝ := ![2, 1, 0]
    let z : Fin 3 → ℝ := ![3, 4, 5]
    x ≠ y ∧ sampleSumSqDev x = sampleSumSqDev y ∧ 0 < pooledSampleVar x z ∧
      twoSampleTStatistic x z = twoSampleTStatistic y z ∧ twoSampleTStatistic x z ≠ 0 ∧
      sampleMean x = sampleMean y ∧ twoSampleTStatistic x y = 0 := by
  intro x y z
  have hmx : sampleMean x = 1 := by rw [sampleMean_fin3]; norm_num
  have hmy : sampleMean y = 1 := by rw [sampleMean_fin3]; norm_num
  have hssx : sampleSumSqDev x = 2 := by rw [sampleSumSqDev_fin3]; norm_num
  have hssy : sampleSumSqDev y = 2 := by rw [sampleSumSqDev_fin3]; norm_num
  have hssz : sampleSumSqDev z = 2 := by rw [sampleSumSqDev_fin3]; norm_num
  have ht_eq : twoSampleTStatistic x z = twoSampleTStatistic y z := by
    rw [twoSampleTStatistic_apply, twoSampleTStatistic_apply, pooledSampleVar_apply,
      pooledSampleVar_apply, hmx, hmy, hssx, hssy]
  have ht_ne : twoSampleTStatistic x z ≠ 0 := by
    rw [ne_eq, twoSampleTStatistic_eq_zero_iff (by norm_num) (by norm_num)
      (by rw [pooledSampleVar_apply, hssx, hssz]; norm_num), hmx, sampleMean_fin3]; norm_num
  have ⟨hm_eq, htxy⟩ := twoSampleTStatistic_transitivity_of_sampleSumSqDev_eq (by norm_num)
    (by norm_num) (by norm_num) rfl (hssx.trans hssy.symm) (by rw [hssx, hssz]; norm_num) ht_eq
  exact ⟨fun h ↦ by have h0 := congrFun h 0; norm_num [x, y] at h0, hssx.trans hssy.symm,
    by rw [pooledSampleVar_apply, hssx, hssz]; norm_num, ht_eq, ht_ne, hm_eq, htxy⟩

/-- Unequal-variance separation counterexample on `Fin 2`. -/
theorem exists_eq_twoSampleTStatistic_ne_mean :
    ∃ x y z : Fin 2 → ℝ, 0 < sampleSumSqDev x ∧ 0 < sampleSumSqDev y ∧ 0 < sampleSumSqDev z ∧
      twoSampleTStatistic x z = twoSampleTStatistic y z ∧ twoSampleTStatistic x z ≠ 0 ∧
      sampleMean x ≠ sampleMean y ∧ twoSampleTStatistic x y ≠ 0 := by
  refine ⟨![8, 18], ![6, 24], ![-12, 12], ?_⟩
  have htxz : twoSampleTStatistic (![8, 18] : Fin 2 → ℝ) ![-12, 12] = 1 := by
    rw [twoSampleTStatistic_fin2_eq (r := 13) (by norm_num) (by norm_num)]; norm_num
  have htyz : twoSampleTStatistic (![6, 24] : Fin 2 → ℝ) ![-12, 12] = 1 := by
    rw [twoSampleTStatistic_fin2_eq (r := 15) (by norm_num) (by norm_num)]; norm_num
  refine ⟨?_, ?_, ?_, htxz.trans htyz.symm, by rw [htxz]; norm_num,
    by rw [sampleMean_fin2, sampleMean_fin2]; norm_num, ?_⟩
  · rw [sampleSumSqDev_fin2]; norm_num
  · rw [sampleSumSqDev_fin2]; norm_num
  · rw [sampleSumSqDev_fin2]; norm_num
  · rw [ne_eq, twoSampleTStatistic_eq_zero_iff (by norm_num) (by norm_num)
      (by rw [pooledSampleVar_apply, sampleSumSqDev_fin2, sampleSumSqDev_fin2]; norm_num),
      sampleMean_fin2, sampleMean_fin2]; norm_num

/-- Concrete `Fin 2 × Fin 2` two-sided $p$-value witness (`ν = 2`). -/
theorem twoSampleTStatistic_fin2_pvalue_witness :
    let x : Fin 2 → ℝ := ![0, 12]; let y : Fin 2 → ℝ := ![-7, 9]
    0 < sampleSumSqDev x ∧ 0 < sampleSumSqDev y ∧ twoSampleTStatistic x y = 1 / 2 ∧
      studentTTwoSidedPValue 2 (twoSampleTStatistic x y) = 2 / 3 := by
  intro x y
  have ht : twoSampleTStatistic x y = 1 / 2 := by
    rw [twoSampleTStatistic_fin2_eq (r := 10) (by norm_num) (by norm_num)]; norm_num
  refine ⟨by rw [sampleSumSqDev_fin2]; norm_num, by rw [sampleSumSqDev_fin2]; norm_num, ht, ?_⟩
  rw [ht, studentTTwoSidedPValue_eq_regularizedIncompleteBeta two_pos]; norm_num only
  rw [regularizedIncompleteBeta_one_left one_half_pos (by norm_num) (by norm_num),
    ← Real.sqrt_eq_rpow, show (1 : ℝ) - 8 / 9 = (1 / 3) ^ 2 by norm_num,
    Real.sqrt_sq (by norm_num)]; norm_num

end Witnesses
end ProbabilityTheory
end
