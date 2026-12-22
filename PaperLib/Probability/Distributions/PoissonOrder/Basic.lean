module

public import Mathlib.Algebra.Polynomial.Degree.Defs
public import Mathlib.Algebra.Polynomial.Eval.Defs
public import Mathlib.Data.Finsupp.Defs
public import Mathlib.Probability.UniformOn
public import TauCeti.Probability.Distributions.CompoundPoisson.Basic

import PaperLib.Probability.Distributions.PanjerRecursion
import Mathlib.Algebra.Polynomial.Eval.Degree
import Mathlib.Algebra.Polynomial.Roots
import Mathlib.Data.Nat.Choose.Multinomial
import Mathlib.Order.Interval.Finset.Nat
import Mathlib.Topology.Algebra.Polynomial
import Mathlib.Topology.Order.IntermediateValue
import TauCeti.Probability.Distributions.CompoundPoisson.Intensity
import TauCeti.Probability.Distributions.CompoundPoisson.Moments
import TauCeti.Probability.Distributions.Uniform.Finite.Basic
import TauCeti.Probability.Distributions.Uniform.Finite.Hoeffding
import TauCeti.Probability.Distributions.Uniform.Finite.Inclusion
import TauCeti.Probability.Distributions.Uniform.Finite.Moments
import TauCeti.Probability.Distributions.Uniform.Finite.TotalVariation

/-!
# Poisson Distributions of Order $k$: Measures, Recurrences, and Polynomials

Develops finitely supported discrete compound Poisson distributions on `ℕ` in the sense of
Adelson (1966) (`ProbabilityTheory.adelsonIntensity`,
`ProbabilityTheory.adelsonCompoundPoissonMeasure`) and the Poisson distribution of order
$k \in \mathbb{N}$ with rate $r \in \mathbb{R}_{\ge 0}$, constructed directly as the compound
Poisson law
`TauCeti.Probability.compoundPoissonMeasure ((k : ℝ≥0) * r) (uniformOn (Set.Icc 1 k))` on `ℕ`,
its probability/moment/characteristic transforms, first moment, equivalence with weighted sums
`∑ j : Fin k, (j.1 + 1) * X j` of i.i.d. `Po(r)` counts, partition-sum PMF,
Adelson–Kwon–Philippou triangular recurrence, and scaled PMF (Kwon–Philippou) polynomials
`poissonOrderPoly k n` with exact coefficient formulas, degree bounds, and minimal-degree support
bounds.

## Main declarations

- **Adelson compound Poisson laws**: `ProbabilityTheory.adelsonIntensity`,
  `ProbabilityTheory.adelsonIntensity_def`, `ProbabilityTheory.adelsonIntensity_univ`,
  `ProbabilityTheory.isFiniteMeasure_adelsonIntensity`, `ProbabilityTheory.adelsonIntensity_zero`,
  `ProbabilityTheory.adelsonCompoundPoissonMeasure`,
  `ProbabilityTheory.adelsonCompoundPoissonMeasure_def`,
  `ProbabilityTheory.isProbabilityMeasure_adelsonCompoundPoissonMeasure`,
  `ProbabilityTheory.adelsonCompoundPoissonMeasure_zero`,
  `ProbabilityTheory.pgf_adelsonCompoundPoissonMeasure`.
- **Measure, basic laws, and convolution**: `ProbabilityTheory.poissonOrderMeasure`,
  `ProbabilityTheory.poissonOrderMeasure_def`, `ProbabilityTheory.poissonOrderMeasure_zero_left`,
  `ProbabilityTheory.poissonOrderMeasure_zero_right`, `ProbabilityTheory.poissonOrderMeasure_one`,
  `ProbabilityTheory.isProbabilityMeasure_poissonOrderMeasure`,
  `ProbabilityTheory.measurable_poissonOrderMeasure`,
  `ProbabilityTheory.poissonOrderMeasure_conv_poissonOrderMeasure`,
  `ProbabilityTheory.IndepFun.hasLaw_add_poissonOrderMeasure`.
- **Transforms and first moment**: `ProbabilityTheory.pgf_poissonOrderMeasure`,
  `ProbabilityTheory.mgf_id_map_natCast_poissonOrderMeasure`,
  `ProbabilityTheory.charFun_map_natCast_poissonOrderMeasure`,
  `ProbabilityTheory.integrable_natCast_poissonOrderMeasure`,
  `ProbabilityTheory.integral_natCast_poissonOrderMeasure`,
  `ProbabilityTheory.integral_natCast_poissonOrderMeasure_eq_div`.
- **Weighted Poisson sum and partition-sum PMF**:
  `ProbabilityTheory.hasLaw_sum_poissonMeasure`, `ProbabilityTheory.poissonOrderPartitionFinset`,
  `ProbabilityTheory.poissonOrderPartitionFinset_def`,
  `ProbabilityTheory.mem_poissonOrderPartitionFinset`,
  `ProbabilityTheory.poissonOrderMeasure_real_singleton_eq_partition_sum`.
- **Adelson–Kwon–Philippou recurrence**:
  `ProbabilityTheory.mul_poissonOrderMeasure_real_singleton`,
  `ProbabilityTheory.poissonOrderMeasure_real_singleton_eq_recurrence`,
  `ProbabilityTheory.poissonOrderMeasure_real_singleton_zero`,
  `ProbabilityTheory.poissonOrderMeasure_real_singleton_pos`.
- **Scaled PMF polynomials**: `ProbabilityTheory.poissonOrderPoly`,
  `ProbabilityTheory.poissonOrderPoly_zero`, `ProbabilityTheory.poissonOrderPoly_succ`,
  `ProbabilityTheory.mul_poissonOrderPoly_succ`, `ProbabilityTheory.poissonOrderPoly_zero_order`,
  `ProbabilityTheory.poissonOrderPoly_one`,
  `ProbabilityTheory.eval_poissonOrderPoly_eq_exp_mul_measureReal`,
  `ProbabilityTheory.poissonOrderMeasure_real_singleton_eq_exp_neg_mul_eval`,
  `ProbabilityTheory.poissonOrderPoly_eq_partition_sum`,
  `ProbabilityTheory.coeff_poissonOrderPoly`,
  `ProbabilityTheory.factorial_mul_coeff_poissonOrderPoly`,
  `ProbabilityTheory.coeff_nonneg_poissonOrderPoly`,
  `ProbabilityTheory.coeff_poissonOrderPoly_zero`,
  `ProbabilityTheory.coeff_poissonOrderPoly_eq_zero_of_gt`,
  `ProbabilityTheory.natDegree_poissonOrderPoly_le`,
  `ProbabilityTheory.eval_zero_poissonOrderPoly`, `ProbabilityTheory.natDegree_poissonOrderPoly`,
  `ProbabilityTheory.leadingCoeff_poissonOrderPoly`,
  `ProbabilityTheory.coeff_poissonOrderPoly_self`, `ProbabilityTheory.poissonOrderPoly_ne_zero`,
  `ProbabilityTheory.coeff_poissonOrderPoly_eq_zero_of_lt`,
  `ProbabilityTheory.coeff_poissonOrderPoly_succ_pos`,
  `ProbabilityTheory.eval_poissonOrderPoly_pos`,
  `ProbabilityTheory.strictMonoOn_eval_poissonOrderPoly`,
  `ProbabilityTheory.existsUnique_eval_poissonOrderPoly_eq`,
  `ProbabilityTheory.poissonOrderPoly_two_one`, `ProbabilityTheory.poissonOrderPoly_two_two`,
  `ProbabilityTheory.poissonOrderPoly_two_three`.

## References

* S. R. Mane, *Convexity and monotonicity of the probability mass function of the Poisson
  distribution of order $k$*, arXiv:2310.05671 (2023) (source licensed under CC BY 4.0).
-/

public section

noncomputable section

open MeasureTheory ProbabilityTheory Real
open PaperLib.ProbabilityTheory
open scoped BigOperators ENNReal Nat NNReal

namespace ProbabilityTheory

/-! ### Private summation and compound-Poisson helpers -/

private lemma uniformOn_Icc_one_isProb {k : ℕ} (hk : 1 ≤ k) :
    IsProbabilityMeasure (uniformOn (Set.Icc 1 k)) :=
  isProbabilityMeasure_uniformOn (Set.finite_Icc 1 k) (Set.nonempty_Icc.mpr hk)

private lemma uniformOn_Icc_one_singleton {k : ℕ} (hk : 1 ≤ k) (j : ℕ) :
    (uniformOn (Set.Icc 1 k)).real {j} = if j ∈ Finset.Icc 1 k then (k : ℝ)⁻¹ else 0 := by
  rw [measureReal_def, ← Finset.coe_Icc, Finset.uniformOn_coe_finset_apply_singleton]
  split_ifs with hj
  · have hcard : (Finset.Icc 1 k).card = k := by simp only [Nat.card_Icc]; omega
    simp [hcard]
  · simp

private lemma integrable_pow_convolutionPower {μ : Measure ℕ} (t : ℝ)
    (hμ : Integrable (fun n : ℕ ↦ t ^ n) μ) (n : ℕ) :
    Integrable (fun m : ℕ ↦ t ^ m) (μ.convolutionPower n) ∧
      TauCeti.Probability.pgf id (μ.convolutionPower n) t =
        (TauCeti.Probability.pgf id μ t) ^ n := by
  induction n with
  | zero =>
    rw [Measure.convolutionPower_zero]
    refine ⟨integrable_dirac' (by fun_prop) (by simp), ?_⟩
    simp [TauCeti.Probability.pgf_def]
  | succ n ih =>
    rw [Measure.convolutionPower_succ]
    have hconv : Integrable (fun m : ℕ ↦ t ^ m) (μ.convolutionPower n ∗ μ) := by
      rw [Measure.conv, integrable_map_measure .of_discrete .of_discrete]
      convert ih.1.mul_prod hμ using 1
      ext p
      simp [pow_add]
    refine ⟨hconv, ?_⟩
    rw [Measure.pgf_conv _ _ t ih.1 hμ, ih.2, pow_succ]

private lemma pgf_compoundPoissonMeasure_of_integrable {μ : Measure ℕ}
    (r : ℝ≥0) {t : ℝ} (hμ : Integrable (fun n : ℕ ↦ t ^ n) μ) :
    TauCeti.Probability.pgf id (TauCeti.Probability.compoundPoissonMeasure r μ) t =
      Real.exp ((r : ℝ) * (TauCeti.Probability.pgf id μ t - 1)) := by
  have habs_int : Integrable (fun n : ℕ ↦ |t| ^ n) μ := by
    simpa only [Real.norm_eq_abs, abs_pow] using hμ.norm
  have hcomp_int (n : ℕ) : Integrable (fun m : ℕ ↦ t ^ m) (μ.convolutionPower n) :=
    (integrable_pow_convolutionPower t hμ n).1
  have hcomp_norm (n : ℕ) :
      ∫ m : ℕ, ‖t ^ m‖ ∂(μ.convolutionPower n) =
        (TauCeti.Probability.pgf id μ |t|) ^ n := by
    have h := (integrable_pow_convolutionPower |t| habs_int n).2
    simpa only [Real.norm_eq_abs, abs_pow, TauCeti.Probability.pgf_def, id_eq] using h
  have hnorm_int :
      Integrable (fun n : ℕ ↦ ∫ m : ℕ, ‖t ^ m‖ ∂(μ.convolutionPower n)) (poissonMeasure r) := by
    simp_rw [hcomp_norm]
    rw [integrable_poissonMeasure_iff]
    have hnonneg : 0 ≤ TauCeti.Probability.pgf id μ |t| := by
      rw [TauCeti.Probability.pgf_def]
      exact integral_nonneg fun _ ↦ by positivity
    have hsum := (TauCeti.Probability.hasSum_pow_poissonMeasure r
      (TauCeti.Probability.pgf id μ |t|)).summable
    refine hsum.congr fun n ↦ ?_
    rw [Real.norm_of_nonneg (pow_nonneg hnonneg n)]
  have hint :
      Integrable (fun m : ℕ ↦ t ^ m) (TauCeti.Probability.compoundPoissonMeasure r μ) := by
    rw [TauCeti.Probability.compoundPoissonMeasure_def,
      Measure.integrable_bind_iff Measurable.of_discrete.aemeasurable .of_discrete]
    exact ⟨ae_of_all _ hcomp_int, hnorm_int⟩
  rw [TauCeti.Probability.compoundPoissonMeasure_def] at hint
  rw [TauCeti.Probability.pgf_def, TauCeti.Probability.compoundPoissonMeasure_def]
  simp only [id_eq] at hint ⊢
  rw [Measure.integral_bind Measurable.of_discrete.aemeasurable hint]
  have hpow (n : ℕ) :
      ∫ m : ℕ, t ^ m ∂(μ.convolutionPower n) = (TauCeti.Probability.pgf id μ t) ^ n := by
    simpa only [TauCeti.Probability.pgf_def, id_eq] using
      (integrable_pow_convolutionPower t hμ n).2
  simp_rw [hpow]
  simpa only [TauCeti.Probability.pgf_def, id_eq] using
    TauCeti.Probability.pgf_poissonMeasure r (TauCeti.Probability.pgf id μ t)

/-! ### Adelson compound Poisson laws -/

/-- The finite jump intensity measure `ν_a = ∑ i ∈ a.support, a(i) • δ_i` on `ℕ` associated with
a finitely supported rate sequence `a : ℕ →₀ ℝ≥0`. -/
@[expose]
def adelsonIntensity (a : ℕ →₀ ℝ≥0) : Measure ℕ :=
  ∑ i ∈ a.support, ((a i : ℝ≥0) : ℝ≥0∞) • Measure.dirac i

/-- Definitional unfolding of `ProbabilityTheory.adelsonIntensity`. -/
theorem adelsonIntensity_def (a : ℕ →₀ ℝ≥0) :
    adelsonIntensity a = ∑ i ∈ a.support, ((a i : ℝ≥0) : ℝ≥0∞) • Measure.dirac i :=
  rfl

/-- Total mass of `adelsonIntensity a`: `adelsonIntensity a Set.univ = ∑ i ∈ a.support, a i`. -/
@[simp, grind =]
theorem adelsonIntensity_univ (a : ℕ →₀ ℝ≥0) :
    adelsonIntensity a Set.univ = ∑ i ∈ a.support, (a i : ℝ≥0∞) := by
  rw [adelsonIntensity_def, sum_apply]
  simp

/-- The jump intensity `adelsonIntensity a` is always a finite measure on `ℕ`. -/
instance isFiniteMeasure_adelsonIntensity (a : ℕ →₀ ℝ≥0) :
    IsFiniteMeasure (adelsonIntensity a) :=
  ⟨by rw [adelsonIntensity_univ]; exact ENNReal.sum_lt_top.mpr fun _ _ ↦ ENNReal.coe_lt_top⟩

/-- The zero rate sequence induces the zero intensity measure. -/
@[simp, grind =]
theorem adelsonIntensity_zero : adelsonIntensity (0 : ℕ →₀ ℝ≥0) = 0 := by
  simp [adelsonIntensity_def]

private lemma integrable_adelsonIntensity (a : ℕ →₀ ℝ≥0) (f : ℕ → ℝ) :
    Integrable f (adelsonIntensity a) := by
  rw [adelsonIntensity_def, integrable_finsetSum_measure]
  intro i _
  exact (integrable_dirac' (by fun_prop) (by simp)).smul_measure ENNReal.coe_ne_top

private lemma integral_adelsonIntensity (a : ℕ →₀ ℝ≥0) (f : ℕ → ℝ) :
    ∫ i, f i ∂adelsonIntensity a = ∑ i ∈ a.support, (a i : ℝ) * f i := by
  rw [adelsonIntensity_def, integral_finsetSum_measure]
  · refine Finset.sum_congr rfl fun i _ ↦ ?_
    rw [integral_smul_measure, integral_dirac, ENNReal.coe_toReal, smul_eq_mul]
  · intro i _
    exact (integrable_dirac' (by fun_prop) (by simp)).smul_measure ENNReal.coe_ne_top

private lemma adelsonIntensity_univ_toNNReal (a : ℕ →₀ ℝ≥0) :
    (adelsonIntensity a Set.univ).toNNReal = ∑ i ∈ a.support, a i := by
  rw [adelsonIntensity_univ]
  have hsum : ∑ i ∈ a.support, (a i : ℝ≥0∞) = ((∑ i ∈ a.support, a i : ℝ≥0) : ℝ≥0∞) := by
    push_cast
    rfl
  rw [hsum, ENNReal.toNNReal_coe]

private lemma adelsonIntensity_univ_eq_zero_iff (a : ℕ →₀ ℝ≥0) :
    adelsonIntensity a Set.univ = 0 ↔ a = 0 := by
  constructor
  · intro h
    rw [adelsonIntensity_univ, Finset.sum_eq_zero_iff] at h
    ext i
    by_cases hi : i ∈ a.support
    · have hi0 : (a i : ℝ≥0∞) = 0 := h i hi
      exact_mod_cast hi0
    · simp [Finsupp.notMem_support_iff.mp hi]
  · rintro rfl
    simp

/-- The Adelson compound Poisson law on `ℕ` with finitely supported jump rates `a : ℕ →₀ ℝ≥0`,
defined as the compound Poisson measure of total rate `(adelsonIntensity a Set.univ).toNNReal`
and normalized jump law `cond (adelsonIntensity a) Set.univ` (reducing to `Measure.dirac 0` when
`a = 0`). -/
@[expose]
def adelsonCompoundPoissonMeasure (a : ℕ →₀ ℝ≥0) : Measure ℕ :=
  TauCeti.Probability.compoundPoissonMeasure
    (adelsonIntensity a Set.univ).toNNReal (cond (adelsonIntensity a) Set.univ)

/-- Definitional unfolding of `ProbabilityTheory.adelsonCompoundPoissonMeasure`. -/
theorem adelsonCompoundPoissonMeasure_def (a : ℕ →₀ ℝ≥0) :
    adelsonCompoundPoissonMeasure a =
      TauCeti.Probability.compoundPoissonMeasure
        (adelsonIntensity a Set.univ).toNNReal (cond (adelsonIntensity a) Set.univ) :=
  rfl

/-- Every Adelson compound Poisson law is a probability measure on `ℕ`. -/
instance isProbabilityMeasure_adelsonCompoundPoissonMeasure (a : ℕ →₀ ℝ≥0) :
    IsProbabilityMeasure (adelsonCompoundPoissonMeasure a) := by
  rw [adelsonCompoundPoissonMeasure_def]
  infer_instance

/-- The Adelson compound Poisson law with zero rates is `Measure.dirac 0`. -/
@[simp, grind =]
theorem adelsonCompoundPoissonMeasure_zero :
    adelsonCompoundPoissonMeasure (0 : ℕ →₀ ℝ≥0) = Measure.dirac 0 := by
  simp [adelsonCompoundPoissonMeasure_def]

/-- Global probability-generating function of an Adelson compound Poisson law, valid for every
real `x : ℝ`. -/
theorem pgf_adelsonCompoundPoissonMeasure (a : ℕ →₀ ℝ≥0) (x : ℝ) :
    TauCeti.Probability.pgf id (adelsonCompoundPoissonMeasure a) x =
      Real.exp (-∑ i ∈ a.support, (a i : ℝ)) *
        Real.exp (∑ i ∈ a.support, (a i : ℝ) * x ^ i) := by
  by_cases ha : a = 0
  · subst ha
    rw [adelsonCompoundPoissonMeasure_zero, TauCeti.Probability.pgf_def, integral_dirac]
    simp
  · have hν_ne : adelsonIntensity a Set.univ ≠ 0 :=
      (adelsonIntensity_univ_eq_zero_iff a).not.mpr ha
    set ν := adelsonIntensity a
    set r : ℝ≥0 := (ν Set.univ).toNNReal
    set ξ : Measure ℕ := cond ν Set.univ
    have hξ_eq : ξ = (ν Set.univ)⁻¹ • ν := by
      simp [ξ, ProbabilityTheory.cond]
    have hinv_ne : (ν Set.univ)⁻¹ ≠ ⊤ := ENNReal.inv_ne_top.mpr hν_ne
    have hr_real : (r : ℝ) = ∑ i ∈ a.support, (a i : ℝ) := by
      dsimp only [r]
      rw [adelsonIntensity_univ_toNNReal]
      push_cast
      rfl
    have hr_ne0 : r ≠ 0 := by
      intro hr0
      apply hν_ne
      rw [← ENNReal.coe_toNNReal (measure_ne_top ν Set.univ)]
      simp [r, hr0]
    have hr_pos : 0 < (r : ℝ) := NNReal.coe_pos.mpr (pos_iff_ne_zero.mpr hr_ne0)
    have hξ_int : Integrable (fun k : ℕ ↦ x ^ k) ξ := by
      rw [hξ_eq]
      exact (integrable_adelsonIntensity a _).smul_measure hinv_ne
    have hξ_pgf :
        TauCeti.Probability.pgf id ξ x =
          (r : ℝ)⁻¹ * ∑ i ∈ a.support, (a i : ℝ) * x ^ i := by
      rw [TauCeti.Probability.pgf_def, hξ_eq, integral_smul_measure]
      simp only [id_eq, smul_eq_mul, ENNReal.toReal_inv]
      rw [integral_adelsonIntensity, ← ENNReal.coe_toNNReal (measure_ne_top ν Set.univ),
        ENNReal.coe_toReal]
    rw [adelsonCompoundPoissonMeasure_def,
      pgf_compoundPoissonMeasure_of_integrable r hξ_int, hξ_pgf, ← Real.exp_add]
    congr 1
    have hr_ne : (r : ℝ) ≠ 0 := hr_pos.ne'
    rw [← hr_real]
    field_simp
    ring

/-! ### Definition and basic measure properties -/

/-- The Poisson distribution of order `k` with rate parameter `r : ℝ≥0` on `ℕ`, defined as the
compound Poisson law `compoundPoissonMeasure ((k : ℝ≥0) * r) (uniformOn (Set.Icc 1 k))`.
For `k = 0` or `r = 0`, it reduces to `Measure.dirac 0`; for `k = 1`, it reduces to
`poissonMeasure r`. -/
@[expose]
noncomputable def poissonOrderMeasure (k : ℕ) (r : ℝ≥0) : Measure ℕ :=
  TauCeti.Probability.compoundPoissonMeasure ((k : ℝ≥0) * r) (uniformOn (Set.Icc 1 k))

/-- Definitional unfolding of `ProbabilityTheory.poissonOrderMeasure`. -/
lemma poissonOrderMeasure_def (k : ℕ) (r : ℝ≥0) :
    poissonOrderMeasure k r =
      TauCeti.Probability.compoundPoissonMeasure ((k : ℝ≥0) * r) (uniformOn (Set.Icc 1 k)) :=
  rfl

/-- At order `k = 0`, `poissonOrderMeasure 0 r` collapses to the Dirac mass at `0`. -/
@[simp]
lemma poissonOrderMeasure_zero_left (r : ℝ≥0) : poissonOrderMeasure 0 r = Measure.dirac 0 := by
  rw [poissonOrderMeasure_def, Nat.cast_zero, zero_mul,
    TauCeti.Probability.compoundPoissonMeasure_zero]

/-- At rate `r = 0`, `poissonOrderMeasure k 0` collapses to the Dirac mass at `0`. -/
@[simp]
lemma poissonOrderMeasure_zero_right (k : ℕ) : poissonOrderMeasure k 0 = Measure.dirac 0 := by
  rw [poissonOrderMeasure_def, mul_zero, TauCeti.Probability.compoundPoissonMeasure_zero]

/-- At order `k = 1`, `poissonOrderMeasure 1 r` coincides with the standard Poisson law
`poissonMeasure r`. -/
@[simp]
theorem poissonOrderMeasure_one (r : ℝ≥0) : poissonOrderMeasure 1 r = poissonMeasure r := by
  have hunif : uniformOn (Set.Icc (1 : ℕ) 1) = Measure.dirac 1 := by
    apply Measure.ext_of_singleton
    intro n
    rw [Set.Icc_self, uniformOn_singleton, Measure.dirac_apply' _ (measurableSet_singleton n)]
    by_cases hn : n = 1 <;> simp [hn, ne_comm]
  rw [poissonOrderMeasure_def, Nat.cast_one, one_mul, hunif,
    TauCeti.Probability.compoundPoissonMeasure_dirac]
  have hid : (fun n : ℕ ↦ n • (1 : ℕ)) = id := funext fun n ↦ by simp
  rw [hid, Measure.map_id]

/-- For every order `k : ℕ` and rate `r : ℝ≥0`, `poissonOrderMeasure k r` is a probability measure
on `ℕ`. -/
instance isProbabilityMeasure_poissonOrderMeasure (k : ℕ) (r : ℝ≥0) :
    IsProbabilityMeasure (poissonOrderMeasure k r) := by
  rcases k with _ | k
  · rw [poissonOrderMeasure_zero_left]
    infer_instance
  · rw [poissonOrderMeasure_def]
    have := uniformOn_Icc_one_isProb (Nat.succ_pos k)
    exact TauCeti.Probability.isProbabilityMeasure_compoundPoissonMeasure _ _

/-- At fixed order `k`, `poissonOrderMeasure k` depends measurably on the rate `r : ℝ≥0`. -/
@[fun_prop]
theorem measurable_poissonOrderMeasure (k : ℕ) :
    Measurable fun r : ℝ≥0 ↦ poissonOrderMeasure k r := by
  simp_rw [poissonOrderMeasure_def]
  exact (TauCeti.Probability.measurable_compoundPoissonMeasure _).comp
    (measurable_const.mul measurable_id)

/-- Convolving two Poisson distributions of the same order `k` adds their rates. -/
theorem poissonOrderMeasure_conv_poissonOrderMeasure (k : ℕ) (r s : ℝ≥0) :
    poissonOrderMeasure k r ∗ poissonOrderMeasure k s = poissonOrderMeasure k (r + s) := by
  rw [poissonOrderMeasure_def, poissonOrderMeasure_def, poissonOrderMeasure_def,
    TauCeti.Probability.compoundPoissonMeasure_conv_compoundPoissonMeasure, ← mul_add]

/-- The sum of two independent random variables with Poisson distributions of order `k` and rates
`r` and `s` has the Poisson distribution of order `k` with rate `r + s`. -/
theorem IndepFun.hasLaw_add_poissonOrderMeasure {Ω : Type*} [MeasurableSpace Ω]
    {P : Measure Ω} {k : ℕ} {r s : ℝ≥0} {X Y : Ω → ℕ}
    (hXY : IndepFun X Y P) (hX : HasLaw X (poissonOrderMeasure k r) P)
    (hY : HasLaw Y (poissonOrderMeasure k s) P) :
    HasLaw (X + Y) (poissonOrderMeasure k (r + s)) P := by
  rw [← poissonOrderMeasure_conv_poissonOrderMeasure]
  exact hXY.hasLaw_add hX hY

/-! ### Transforms and first moment -/

/-- The probability-generating function of `poissonOrderMeasure k r` is
`t ↦ exp (r * ∑ j ∈ Finset.Icc 1 k, (t ^ j - 1))` for all `t : ℝ`. -/
theorem pgf_poissonOrderMeasure (k : ℕ) (r : ℝ≥0) (t : ℝ) :
    TauCeti.Probability.pgf id (poissonOrderMeasure k r) t =
      Real.exp ((r : ℝ) * ∑ j ∈ Finset.Icc 1 k, (t ^ j - 1)) := by
  rcases k with _ | k
  · rw [poissonOrderMeasure_zero_left]
    simp [TauCeti.Probability.pgf_def]
  · set m := k + 1
    have hm_ne : (m : ℝ) ≠ 0 := by positivity
    rw [poissonOrderMeasure_def, pgf_compoundPoissonMeasure_of_integrable _ (by
      rw [← Finset.coe_Icc]
      exact Set.integrable_uniformOn _ _)]
    have hpgf_unif :
        TauCeti.Probability.pgf id (uniformOn (Set.Icc 1 m)) t =
          (m : ℝ)⁻¹ * ∑ j ∈ Finset.Icc 1 m, t ^ j := by
      rw [TauCeti.Probability.pgf_def, ← Finset.coe_Icc, Finset.integral_uniformOn_finset]
      have hcard : (Finset.Icc 1 m).card = m := by simp only [Nat.card_Icc]; omega
      simp [hcard]
    rw [hpgf_unif]
    congr 1
    have hones : ∑ _ ∈ Finset.Icc 1 m, (1 : ℝ) = (m : ℝ) := by
      have hcard : (Finset.Icc 1 m).card = m := by simp only [Nat.card_Icc]; omega
      simp [hcard]
    rw [Finset.sum_sub_distrib, hones, NNReal.coe_mul, NNReal.coe_natCast]
    field_simp

/-- The moment-generating function of the real cast of `poissonOrderMeasure k r` is
`t ↦ exp (r * ∑ j ∈ Finset.Icc 1 k, (exp (j * t) - 1))` for all `t : ℝ`. -/
theorem mgf_id_map_natCast_poissonOrderMeasure (k : ℕ) (r : ℝ≥0) (t : ℝ) :
    mgf id ((poissonOrderMeasure k r).map (Nat.cast : ℕ → ℝ)) t =
      Real.exp ((r : ℝ) * ∑ j ∈ Finset.Icc 1 k, (Real.exp ((j : ℝ) * t) - 1)) := by
  rw [TauCeti.Probability.mgf_id_map_natCast, pgf_poissonOrderMeasure]
  congr 2
  refine Finset.sum_congr rfl fun j _ ↦ ?_
  rw [← exp_natCast_mul]

private lemma map_natCast_poissonOrderMeasure (k : ℕ) (r : ℝ≥0) :
    (poissonOrderMeasure k r).map (Nat.cast : ℕ → ℝ) =
      TauCeti.Probability.compoundPoissonMeasure ((k : ℝ≥0) * r)
        ((uniformOn (Set.Icc 1 k)).map (Nat.cast : ℕ → ℝ)) := by
  rw [poissonOrderMeasure_def]
  exact TauCeti.Probability.map_compoundPoissonMeasure ((k : ℝ≥0) * r) _
    (Nat.castAddMonoidHom ℝ) .of_discrete

/-- The characteristic function of the real cast of `poissonOrderMeasure k r` is
`t ↦ exp (r * ∑ j ∈ Finset.Icc 1 k, (exp (j * t * I) - 1))` for all `t : ℝ`. -/
theorem charFun_map_natCast_poissonOrderMeasure (k : ℕ) (r : ℝ≥0) (t : ℝ) :
    charFun ((poissonOrderMeasure k r).map (Nat.cast : ℕ → ℝ)) t =
      Complex.exp ((r : ℂ) *
        ∑ j ∈ Finset.Icc 1 k, (Complex.exp ((j : ℂ) * (t : ℂ) * Complex.I) - 1)) := by
  rcases k with _ | k
  · rw [poissonOrderMeasure_zero_left,
      Measure.map_dirac' (f := (Nat.cast : ℕ → ℝ)) .of_discrete]
    simp
  · set m := k + 1
    have hm : 1 ≤ m := Nat.succ_pos k
    have hm_ne : (m : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
    have := uniformOn_Icc_one_isProb hm
    have hcf_unif :
        charFun ((uniformOn (Set.Icc 1 m)).map (Nat.cast : ℕ → ℝ)) t =
          (m : ℂ)⁻¹ * ∑ j ∈ Finset.Icc 1 m, Complex.exp ((j : ℂ) * (t : ℂ) * Complex.I) := by
      rw [charFun_apply_real, integral_map Measurable.of_discrete.aemeasurable (by fun_prop),
        ← Finset.coe_Icc, Finset.integral_uniformOn_finset, Complex.real_smul]
      have hcard : (Finset.Icc 1 m).card = m := by simp only [Nat.card_Icc]; omega
      rw [hcard]
      push_cast
      congr 1
      refine Finset.sum_congr rfl fun j _ ↦ ?_
      rw [mul_comm (j : ℂ) (t : ℂ)]
    rw [map_natCast_poissonOrderMeasure, TauCeti.Probability.charFun_compoundPoissonMeasure,
      hcf_unif]
    congr 1
    have hones : ∑ _ ∈ Finset.Icc 1 m, (1 : ℂ) = (m : ℂ) := by
      have hcard : (Finset.Icc 1 m).card = m := by simp only [Nat.card_Icc]; omega
      simp [hcard]
    rw [Finset.sum_sub_distrib, hones]
    push_cast
    field_simp
    congr 2
    refine Finset.sum_congr rfl fun j _ ↦ ?_
    ring_nf

/-- The natural-to-real cast `n ↦ (n : ℝ)` is integrable against `poissonOrderMeasure k r`. -/
theorem integrable_natCast_poissonOrderMeasure (k : ℕ) (r : ℝ≥0) :
    Integrable (fun n : ℕ ↦ (n : ℝ)) (poissonOrderMeasure k r) := by
  rcases k with _ | k
  · rw [poissonOrderMeasure_zero_left]
    exact integrable_dirac' (by fun_prop) (by simp)
  · set m := k + 1
    have := uniformOn_Icc_one_isProb (Nat.succ_pos k)
    have h_int_unif :
        Integrable (id : ℝ → ℝ) ((uniformOn (Set.Icc 1 m)).map (Nat.cast : ℕ → ℝ)) := by
      rw [(MeasurableEmbedding.natCast (α := ℝ)).integrable_map_iff, ← Finset.coe_Icc]
      exact Set.integrable_uniformOn _ _
    have h_int_cp := TauCeti.Probability.integrable_id_compoundPoissonMeasure h_int_unif
      ((m : ℝ≥0) * r)
    rw [← map_natCast_poissonOrderMeasure,
      (MeasurableEmbedding.natCast (α := ℝ)).integrable_map_iff] at h_int_cp
    simpa only [Function.comp_def, id_eq] using h_int_cp

/-- The mean of `poissonOrderMeasure k r` is `(k * (k + 1) / 2) * r`. -/
theorem integral_natCast_poissonOrderMeasure (k : ℕ) (r : ℝ≥0) :
    ∫ n : ℕ, (n : ℝ) ∂poissonOrderMeasure k r = ((k * (k + 1) / 2 : ℕ) : ℝ) * r := by
  rcases k with _ | k
  · rw [poissonOrderMeasure_zero_left]
    simp
  · set m := k + 1
    have := uniformOn_Icc_one_isProb (Nat.succ_pos k)
    have h_lhs :
        ∫ n : ℕ, (n : ℝ) ∂poissonOrderMeasure m r =
          ∫ x : ℝ, x ∂((poissonOrderMeasure m r).map (Nat.cast : ℕ → ℝ)) := by
      exact (integral_map Measurable.of_discrete.aemeasurable
        (by fun_prop : AEStronglyMeasurable (fun x : ℝ ↦ x) _)).symm
    have h_unif_mean :
        ∫ x : ℝ, x ∂((uniformOn (Set.Icc 1 m)).map (Nat.cast : ℕ → ℝ)) =
          (m : ℝ)⁻¹ * ((m * (m + 1) / 2 : ℕ) : ℝ) := by
      rw [integral_map Measurable.of_discrete.aemeasurable
          (by fun_prop : AEStronglyMeasurable (fun x : ℝ ↦ x) _),
        ← Finset.coe_Icc, Finset.integral_uniformOn_finset]
      have hcard : (Finset.Icc 1 m).card = m := by simp only [Nat.card_Icc]; omega
      have hsum : ∑ j ∈ Finset.Icc 1 m, j = m * (m + 1) / 2 := by
        have hrange : ∑ j ∈ Finset.Icc 1 m, j = ∑ j ∈ Finset.range (m + 1), j := by
          rw [Finset.range_eq_Ico, Finset.sum_eq_sum_Ico_succ_bot (Nat.succ_pos m), zero_add]
          rfl
        rw [hrange, Finset.sum_range_id]
        simp [mul_comm]
      rw [hcard, smul_eq_mul, ← Nat.cast_sum, hsum]
    have hm_ne : (m : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
    rw [h_lhs, map_natCast_poissonOrderMeasure,
      TauCeti.Probability.integral_id_compoundPoissonMeasure,
      smul_eq_mul, h_unif_mean, NNReal.coe_mul, NNReal.coe_natCast]
    field_simp

/-- The mean of `poissonOrderMeasure k r` written in rational division form
`k * (k + 1) / 2 * r`. -/
theorem integral_natCast_poissonOrderMeasure_eq_div (k : ℕ) (r : ℝ≥0) :
    ∫ n : ℕ, (n : ℝ) ∂poissonOrderMeasure k r = (k : ℝ) * ((k : ℝ) + 1) / 2 * r := by
  rw [integral_natCast_poissonOrderMeasure]
  have hdvd : 2 ∣ k * (k + 1) := Nat.two_dvd_mul_add_one k
  have hcoe : ((k * (k + 1) / 2 : ℕ) : ℝ) = (k : ℝ) * ((k : ℝ) + 1) / 2 := by
    have hnat : 2 * (k * (k + 1) / 2) = k * (k + 1) := Nat.mul_div_cancel' hdvd
    have hr : (2 : ℝ) * ((k * (k + 1) / 2 : ℕ) : ℝ) = (k : ℝ) * ((k : ℝ) + 1) := by
      exact_mod_cast hnat
    linarith
  rw [hcoe]

/-! ### Weighted sum of independent Poisson variables and partition-sum PMF -/

/-- A weighted sum `∑ j : Fin k, (j.1 + 1) * X j` of `k` mutually independent `Po(r)` random
variables has law `poissonOrderMeasure k r`. -/
theorem hasLaw_sum_poissonMeasure {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    {k : ℕ} {r : ℝ≥0} {X : Fin k → Ω → ℕ}
    (hindep : iIndepFun X P) (hX : ∀ j : Fin k, HasLaw (X j) (poissonMeasure r) P) :
    HasLaw (fun ω ↦ ∑ j : Fin k, (j.val + 1) * X j ω) (poissonOrderMeasure k r) P := by
  have := hindep.isProbabilityMeasure
  let S : Ω → ℕ := fun ω ↦ ∑ j : Fin k, (j.val + 1) * X j ω
  have hS : AEMeasurable S P :=
    Finset.aemeasurable_fun_sum Finset.univ fun j _ ↦ (hX j).aemeasurable.const_mul _
  refine ⟨hS, TauCeti.Probability.measure_eq_of_pgf_eqOn fun t ht ↦ ?_⟩
  rw [TauCeti.Probability.pgf_map hS, pgf_poissonOrderMeasure]
  let Y : Fin k → Ω → ℕ := fun j ω ↦ (j.val + 1) * X j ω
  have hY_indep : iIndepFun Y P :=
    hindep.comp (fun (j : Fin k) (n : ℕ) ↦ (j.val + 1) * n) fun _ ↦ .of_discrete
  have hY_meas : ∀ j ∈ Finset.univ, AEMeasurable (Y j) P :=
    fun j _ ↦ (hX j).aemeasurable.const_mul _
  have hS_eq : S = ∑ j ∈ Finset.univ, Y j := by
    funext ω
    simp [S, Y]
  rw [hS_eq, TauCeti.Probability.iIndepFun.pgf_sum_of_abs_le_one hY_indep Finset.univ hY_meas
    (abs_le.mpr ⟨ht.1.le, ht.2.le⟩)]
  have hfactor (j : Fin k) :
      TauCeti.Probability.pgf (Y j) P t = Real.exp ((r : ℝ) * (t ^ (j.val + 1) - 1)) := by
    have hpgf_eq :
        TauCeti.Probability.pgf (Y j) P t = TauCeti.Probability.pgf (X j) P (t ^ (j.val + 1)) := by
      simp only [TauCeti.Probability.pgf_def, Y]
      congr 1
      funext ω
      rw [← pow_mul, mul_comm, pow_mul]
    rw [hpgf_eq, TauCeti.Probability.HasLaw.pgf_eq (hX j),
      TauCeti.Probability.pgf_poissonMeasure]
  simp_rw [hfactor, ← Real.exp_sum, ← Finset.mul_sum]
  congr 2
  rw [Fin.sum_univ_eq_sum_range (fun j ↦ t ^ (j + 1) - 1)]
  refine Finset.sum_bij (fun j _ ↦ j + 1) (fun j hj ↦ ?_) (fun _ _ _ _ h ↦ by omega)
    (fun m hm ↦ ⟨m - 1, Finset.mem_range.mpr (by
      have hm' := Finset.mem_Icc.mp hm
      omega), by
      have hm' := Finset.mem_Icc.mp hm
      omega⟩) (fun _ _ ↦ rfl)
  rw [Finset.mem_Icc]
  have hj' := Finset.mem_range.mp hj
  omega

/-- The finite set of `k`-tuples `a : Fin k → ℕ` solving `∑ j : Fin k, (j.1 + 1) * a j = n`,
indexing the weighted-partition expansion of `(poissonOrderMeasure k r).real {n}`. -/
@[expose]
def poissonOrderPartitionFinset (k n : ℕ) : Finset (Fin k → ℕ) :=
  (Fintype.piFinset fun _ : Fin k ↦ Finset.range (n + 1)).filter
    (fun a ↦ ∑ j : Fin k, (j.val + 1) * a j = n)

/-- Definitional unfolding of `ProbabilityTheory.poissonOrderPartitionFinset`. -/
lemma poissonOrderPartitionFinset_def (k n : ℕ) :
    poissonOrderPartitionFinset k n =
      (Fintype.piFinset fun _ : Fin k ↦ Finset.range (n + 1)).filter
        (fun a ↦ ∑ j : Fin k, (j.val + 1) * a j = n) :=
  rfl

/-- Membership characterization for `ProbabilityTheory.poissonOrderPartitionFinset`: since every
weight `j.1 + 1` is at least `1`, every coordinate of a solution satisfies `a j ≤ n`. -/
@[simp]
lemma mem_poissonOrderPartitionFinset (k n : ℕ) (a : Fin k → ℕ) :
    a ∈ poissonOrderPartitionFinset k n ↔ ∑ j : Fin k, (j.val + 1) * a j = n := by
  rw [poissonOrderPartitionFinset_def, Finset.mem_filter, Fintype.mem_piFinset]
  refine ⟨fun h ↦ h.2, fun h ↦ ⟨fun j ↦ Finset.mem_range.mpr ?_, h⟩⟩
  have hle : a j ≤ (j.val + 1) * a j := Nat.le_mul_of_pos_left (a j) (Nat.succ_pos j.val)
  have hsum : (j.val + 1) * a j ≤ ∑ i : Fin k, (i.val + 1) * a i :=
    Finset.single_le_sum (f := fun i : Fin k ↦ (i.val + 1) * a i)
      (fun _ _ ↦ Nat.zero_le _) (Finset.mem_univ j)
  omega

/-- Partition-sum probability mass formula for `poissonOrderMeasure k r`:
`(poissonOrderMeasure k r).real {n} =
  exp (-k * r) * ∑ a ∈ poissonOrderPartitionFinset k n, r ^ (∑ j, a j) / ∏ j, (a j)!`. -/
theorem poissonOrderMeasure_real_singleton_eq_partition_sum (k : ℕ) (r : ℝ≥0) (n : ℕ) :
    (poissonOrderMeasure k r).real {n} =
      Real.exp (-(k : ℝ) * r) *
        ∑ a ∈ poissonOrderPartitionFinset k n,
          (r : ℝ) ^ (∑ j : Fin k, a j) / ∏ j : Fin k, ((a j)! : ℝ) := by
  let P : Measure (Fin k → ℕ) := Measure.pi fun _ : Fin k ↦ poissonMeasure r
  have hindep : iIndepFun (fun j (a : Fin k → ℕ) ↦ a j) P :=
    iIndepFun_pi (X := fun _ ↦ (id : ℕ → ℕ)) fun _ ↦ aemeasurable_id
  have hlaw : HasLaw (fun a : Fin k → ℕ ↦ ∑ j : Fin k, (j.val + 1) * a j)
      (poissonOrderMeasure k r) P :=
    hasLaw_sum_poissonMeasure hindep fun j ↦
      (measurePreserving_eval (fun _ : Fin k ↦ poissonMeasure r) j).hasLaw
  have hset :
      {a : Fin k → ℕ | ∑ j : Fin k, (j.val + 1) * a j = n} =
        (poissonOrderPartitionFinset k n : Set (Fin k → ℕ)) := by
    ext a
    simp
  have hmem :
      (poissonOrderMeasure k r).real {n} =
        P.real {a : Fin k → ℕ | ∑ j : Fin k, (j.val + 1) * a j = n} :=
    (hlaw.measureReal_eq (p := fun m ↦ m = n) (measurableSet_singleton n)).symm
  have hbi :
      (poissonOrderPartitionFinset k n : Set (Fin k → ℕ)) =
        ⋃ a ∈ poissonOrderPartitionFinset k n, ({a} : Set (Fin k → ℕ)) := by
    ext a
    simp
  rw [hmem, hset, measureReal_def, hbi,
    measure_biUnion_finset (fun a _ b _ hab ↦ Set.disjoint_singleton.mpr hab)
      (fun a _ ↦ measurableSet_singleton a),
    ENNReal.toReal_sum (fun a _ ↦ measure_ne_top P {a}), Finset.mul_sum]
  refine Finset.sum_congr rfl fun a _ ↦ ?_
  have hpi : P {a} = ∏ j : Fin k, poissonMeasure r {a j} := by
    have hsing : ({a} : Set (Fin k → ℕ)) = Set.univ.pi fun j ↦ {a j} := by
      ext b
      simp [funext_iff]
    rw [hsing, Measure.pi_pi]
  rw [hpi, ENNReal.toReal_prod]
  simp_rw [← measureReal_def, poissonMeasure_real_singleton]
  have hdiv :
      (∏ j : Fin k, Real.exp (-(r : ℝ)) * (r : ℝ) ^ a j / ((a j)! : ℝ)) =
        (∏ _ : Fin k, Real.exp (-(r : ℝ))) *
          ((∏ j : Fin k, (r : ℝ) ^ a j) / ∏ j : Fin k, ((a j)! : ℝ)) := by
    simp only [Finset.prod_div_distrib, Finset.prod_mul_distrib]
    ring
  have hexp : (∏ _ : Fin k, Real.exp (-(r : ℝ))) = Real.exp (-(k : ℝ) * r) := by
    rw [Finset.prod_const, Finset.card_univ, Fintype.card_fin, ← exp_natCast_mul]
    congr 1
    ring
  rw [hdiv, hexp, Finset.prod_pow_eq_pow_sum]

/-! ### Adelson–Kwon–Philippou triangular recurrence -/

/-- Multiplicative form of the Adelson–Kwon–Philippou recurrence for `poissonOrderMeasure k r`:
for `1 ≤ n`, `n * P({n}) = r * ∑ j ∈ Finset.Icc 1 (min k n), j * P({n - j})`. -/
theorem mul_poissonOrderMeasure_real_singleton (k : ℕ) (r : ℝ≥0) {n : ℕ} (hn : 1 ≤ n) :
    (n : ℝ) * (poissonOrderMeasure k r).real {n} =
      (r : ℝ) *
        ∑ j ∈ Finset.Icc 1 (min k n), (j : ℝ) * (poissonOrderMeasure k r).real {n - j} := by
  rcases k with _ | k
  · simp [Nat.ne_of_gt hn]
  · set m := k + 1
    have hm : 1 ≤ m := Nat.succ_pos k
    have hm_ne : (m : ℝ) ≠ 0 := by positivity
    have := uniformOn_Icc_one_isProb hm
    rw [poissonOrderMeasure_def]
    have hpanjer := mul_compoundPoissonMeasure_real_singleton
      ((m : ℝ≥0) * r) (uniformOn (Set.Icc 1 m)) hn
    rw [hpanjer]
    have hsum_eq :
        ∑ j ∈ Finset.Icc 1 n, (j : ℝ) * (uniformOn (Set.Icc 1 m)).real {j} *
            (TauCeti.Probability.compoundPoissonMeasure ((m : ℝ≥0) * r)
              (uniformOn (Set.Icc 1 m))).real {n - j} =
          (m : ℝ)⁻¹ * ∑ j ∈ Finset.Icc 1 (min m n), (j : ℝ) *
            (TauCeti.Probability.compoundPoissonMeasure ((m : ℝ≥0) * r)
              (uniformOn (Set.Icc 1 m))).real {n - j} := by
      have hterm (j : ℕ) :
          (j : ℝ) * (uniformOn (Set.Icc 1 m)).real {j} *
              (TauCeti.Probability.compoundPoissonMeasure ((m : ℝ≥0) * r)
                (uniformOn (Set.Icc 1 m))).real {n - j} =
            if j ∈ Finset.Icc 1 m then
              (m : ℝ)⁻¹ * ((j : ℝ) *
                (TauCeti.Probability.compoundPoissonMeasure ((m : ℝ≥0) * r)
                  (uniformOn (Set.Icc 1 m))).real {n - j})
            else 0 := by
        rw [uniformOn_Icc_one_singleton hm j]
        split_ifs <;> ring
      simp_rw [hterm, ← Finset.sum_filter, Finset.mul_sum]
      congr 1
      ext j
      simp only [Finset.mem_filter, Finset.mem_Icc]
      omega
    rw [hsum_eq, NNReal.coe_mul, NNReal.coe_natCast]
    field_simp

/-- Division form of the Adelson–Kwon–Philippou recurrence for `poissonOrderMeasure k r`:
for `1 ≤ n`, `P({n}) = (r / n) * ∑ j ∈ Finset.Icc 1 (min k n), j * P({n - j})`. -/
theorem poissonOrderMeasure_real_singleton_eq_recurrence (k : ℕ) (r : ℝ≥0) {n : ℕ}
    (hn : 1 ≤ n) :
    (poissonOrderMeasure k r).real {n} =
      ((r : ℝ) / (n : ℝ)) *
        ∑ j ∈ Finset.Icc 1 (min k n), (j : ℝ) * (poissonOrderMeasure k r).real {n - j} := by
  have hn_pos : (0 : ℝ) < (n : ℝ) := by exact_mod_cast hn
  have hn_ne : (n : ℝ) ≠ 0 := hn_pos.ne'
  have hmul := mul_poissonOrderMeasure_real_singleton k r hn
  calc
    (poissonOrderMeasure k r).real {n}
        = ((n : ℝ) * (poissonOrderMeasure k r).real {n}) / (n : ℝ) := by field_simp
    _ = ((r : ℝ) / (n : ℝ)) *
          ∑ j ∈ Finset.Icc 1 (min k n), (j : ℝ) * (poissonOrderMeasure k r).real {n - j} := by
      rw [hmul]; ring

/-- Zero-atom probability of `poissonOrderMeasure k r`:
`(poissonOrderMeasure k r).real {0} = exp (-k * r)`. -/
theorem poissonOrderMeasure_real_singleton_zero (k : ℕ) (r : ℝ≥0) :
    (poissonOrderMeasure k r).real {0} = Real.exp (-(k : ℝ) * r) := by
  rcases k with _ | k
  · simp
  · set m := k + 1
    have hm : 1 ≤ m := Nat.succ_pos k
    have := uniformOn_Icc_one_isProb hm
    rw [poissonOrderMeasure_def, compoundPoissonMeasure_real_singleton_zero]
    have h0 : (uniformOn (Set.Icc 1 m)).real {0} = 0 := by
      rw [uniformOn_Icc_one_singleton hm 0]
      simp
    rw [h0, sub_zero, mul_one, NNReal.coe_mul, NNReal.coe_natCast]
    ring_nf

/-- Every singleton mass `(poissonOrderMeasure k r).real {n}` is strictly positive when `1 ≤ k`
and `0 < r`. -/
theorem poissonOrderMeasure_real_singleton_pos {k : ℕ} (hk : 1 ≤ k) {r : ℝ≥0} (hr : 0 < r)
    (n : ℕ) :
    0 < (poissonOrderMeasure k r).real {n} := by
  induction n using Nat.strongRecOn with
  | ind n ih =>
    rcases n with _ | n
    · rw [poissonOrderMeasure_real_singleton_zero]
      exact Real.exp_pos _
    · rw [poissonOrderMeasure_real_singleton_eq_recurrence k r (Nat.succ_pos n)]
      have h1 : 1 ∈ Finset.Icc 1 (min k (n + 1)) :=
        Finset.mem_Icc.mpr ⟨le_rfl, le_min hk (Nat.succ_pos n)⟩
      have hterm1 : 0 < ((1 : ℕ) : ℝ) * (poissonOrderMeasure k r).real {n + 1 - 1} := by
        simpa only [Nat.cast_one, one_mul, Nat.add_sub_cancel] using ih n (Nat.lt_succ_self n)
      have hsum_pos :
          0 < ∑ j ∈ Finset.Icc 1 (min k (n + 1)),
            (j : ℝ) * (poissonOrderMeasure k r).real {n + 1 - j} :=
        hterm1.trans_le (Finset.single_le_sum
          (f := fun j : ℕ ↦ (j : ℝ) * (poissonOrderMeasure k r).real {n + 1 - j})
          (fun j _ ↦ mul_nonneg (Nat.cast_nonneg j) measureReal_nonneg) h1)
      have hr_pos : (0 : ℝ) < (r : ℝ) := NNReal.coe_pos.mpr hr
      have hn_pos : (0 : ℝ) < ((n + 1 : ℕ) : ℝ) := by positivity
      exact mul_pos (div_pos hr_pos hn_pos) hsum_pos

/-! ### Scaled PMF polynomials `poissonOrderPoly` -/

/-- Scaled probability mass polynomials `poissonOrderPoly k n : Polynomial ℝ`, defined by strong
recursion on `n` via `P_{k,0}(X) = 1` and
`P_{k,n+1}(X) = (n + 1)⁻¹ X ∑ j ∈ Finset.Icc 1 (min k (n + 1)), j * P_{k, n + 1 - j}(X)`,
so that `(poissonOrderMeasure k r).real {n} = exp (-k * r) * (poissonOrderPoly k n).eval r`. -/
@[expose]
noncomputable def poissonOrderPoly (k : ℕ) : ℕ → Polynomial ℝ
  | 0 => 1
  | n + 1 =>
      Polynomial.C (((n + 1 : ℕ) : ℝ)⁻¹) * Polynomial.X *
        ∑ j ∈ (Finset.Icc 1 (min k (n + 1))).attach,
          (j.val : Polynomial ℝ) * poissonOrderPoly k (n + 1 - j.val)
termination_by n => n
decreasing_by
  have hj := Finset.mem_Icc.mp j.property
  omega

/-- The degree-`0` scaled PMF polynomial is `1`. -/
@[simp]
lemma poissonOrderPoly_zero (k : ℕ) : poissonOrderPoly k 0 = 1 := by
  rw [poissonOrderPoly]

/-- Strong recursion formula for `poissonOrderPoly k (n + 1)`. -/
lemma poissonOrderPoly_succ (k n : ℕ) :
    poissonOrderPoly k (n + 1) =
      Polynomial.C (((n + 1 : ℕ) : ℝ)⁻¹) * Polynomial.X *
        ∑ j ∈ Finset.Icc 1 (min k (n + 1)),
          (j : Polynomial ℝ) * poissonOrderPoly k (n + 1 - j) := by
  rw [poissonOrderPoly]
  congr 1
  exact Finset.sum_attach (Finset.Icc 1 (min k (n + 1)))
    fun j ↦ (j : Polynomial ℝ) * poissonOrderPoly k (n + 1 - j)

/-- Multiplicative recurrence identity for `poissonOrderPoly k (n + 1)`:
`((n + 1 : ℕ) : Polynomial ℝ) * poissonOrderPoly k (n + 1) =
  Polynomial.X * ∑ j ∈ Finset.Icc 1 (min k (n + 1)), (j : Polynomial ℝ) *
    poissonOrderPoly k (n + 1 - j)`. -/
theorem mul_poissonOrderPoly_succ (k n : ℕ) :
    ((n + 1 : ℕ) : Polynomial ℝ) * poissonOrderPoly k (n + 1) =
      Polynomial.X * ∑ j ∈ Finset.Icc 1 (min k (n + 1)),
        (j : Polynomial ℝ) * poissonOrderPoly k (n + 1 - j) := by
  rw [poissonOrderPoly_succ]
  have hn : ((n + 1 : ℕ) : ℝ) ≠ 0 := by positivity
  rw [← Polynomial.C_eq_natCast, ← mul_assoc, ← mul_assoc, ← Polynomial.C_mul,
    mul_inv_cancel₀ hn, Polynomial.C_1, one_mul]

/-- At order `k = 0`, every positive-index polynomial `poissonOrderPoly 0 n` (`1 ≤ n`) vanishes. -/
theorem poissonOrderPoly_zero_order {n : ℕ} (hn : 1 ≤ n) : poissonOrderPoly 0 n = 0 := by
  obtain ⟨m, rfl⟩ := Nat.exists_eq_succ_of_ne_zero (Nat.ne_of_gt hn)
  rw [poissonOrderPoly_succ]
  simp

/-- At order `k = 1`, `poissonOrderPoly 1 n` reduces to the Poisson monomial `(n !)⁻¹ * X ^ n`. -/
theorem poissonOrderPoly_one (n : ℕ) :
    poissonOrderPoly 1 n = Polynomial.C ((n ! : ℝ)⁻¹) * Polynomial.X ^ n := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [poissonOrderPoly_succ, min_eq_left (Nat.succ_pos n)]
    simp only [Finset.Icc_self, Finset.sum_singleton, Nat.cast_one, one_mul, Nat.add_sub_cancel, ih]
    calc
      Polynomial.C (((n + 1 : ℕ) : ℝ)⁻¹) * Polynomial.X *
          (Polynomial.C ((n ! : ℝ)⁻¹) * Polynomial.X ^ n)
          = (Polynomial.C (((n + 1 : ℕ) : ℝ)⁻¹) * Polynomial.C ((n ! : ℝ)⁻¹)) *
              (Polynomial.X * Polynomial.X ^ n) := by ring
      _ = Polynomial.C (((n + 1)! : ℝ)⁻¹) * Polynomial.X ^ (n + 1) := by
        rw [← Polynomial.C_mul, Nat.factorial_succ, Nat.cast_mul, mul_inv, ← pow_succ']

/-- Polynomial evaluation identity:
`(poissonOrderPoly k n).eval (r : ℝ) = exp (k * r) * (poissonOrderMeasure k r).real {n}`. -/
theorem eval_poissonOrderPoly_eq_exp_mul_measureReal (k : ℕ) (r : ℝ≥0) (n : ℕ) :
    (poissonOrderPoly k n).eval (r : ℝ) =
      Real.exp ((k : ℝ) * r) * (poissonOrderMeasure k r).real {n} := by
  induction n using Nat.strongRecOn with
  | ind n ih =>
    rcases n with _ | n
    · rw [poissonOrderPoly_zero, Polynomial.eval_one, poissonOrderMeasure_real_singleton_zero,
        ← Real.exp_add]
      have h0 : (k : ℝ) * r + -(k : ℝ) * r = 0 := by ring
      rw [h0, Real.exp_zero]
    · rw [poissonOrderPoly_succ]
      simp only [Polynomial.eval_mul, Polynomial.eval_C, Polynomial.eval_X,
        Polynomial.eval_finsetSum, Polynomial.eval_natCast]
      have hih :
          ∑ j ∈ Finset.Icc 1 (min k (n + 1)),
              (j : ℝ) * (poissonOrderPoly k (n + 1 - j)).eval (r : ℝ) =
            Real.exp ((k : ℝ) * r) *
              ∑ j ∈ Finset.Icc 1 (min k (n + 1)),
                (j : ℝ) * (poissonOrderMeasure k r).real {n + 1 - j} := by
        rw [Finset.mul_sum]
        refine Finset.sum_congr rfl fun j hj ↦ ?_
        have hj1 : 1 ≤ j := (Finset.mem_Icc.mp hj).1
        rw [ih (n + 1 - j) (by omega)]
        ring
      rw [hih, poissonOrderMeasure_real_singleton_eq_recurrence k r (Nat.succ_pos n)]
      ring

/-- Real singleton mass formula via scaled PMF polynomials:
`(poissonOrderMeasure k r).real {n} = exp (-k * r) * (poissonOrderPoly k n).eval r`. -/
theorem poissonOrderMeasure_real_singleton_eq_exp_neg_mul_eval (k : ℕ) (r : ℝ≥0) (n : ℕ) :
    (poissonOrderMeasure k r).real {n} =
      Real.exp (-(k : ℝ) * r) * (poissonOrderPoly k n).eval (r : ℝ) := by
  rw [eval_poissonOrderPoly_eq_exp_mul_measureReal, ← mul_assoc, ← Real.exp_add]
  have hzero : -(k : ℝ) * r + (k : ℝ) * r = 0 := by ring
  rw [hzero, Real.exp_zero, one_mul]

/-- Closed-form partition-sum representation of `poissonOrderPoly k n`:
`poissonOrderPoly k n = ∑ a ∈ poissonOrderPartitionFinset k n, (∏ j, (a j)!)⁻¹ * X ^ (∑ j, a j)`. -/
theorem poissonOrderPoly_eq_partition_sum (k n : ℕ) :
    poissonOrderPoly k n =
      ∑ a ∈ poissonOrderPartitionFinset k n,
        Polynomial.C ((1 : ℝ) / ∏ j : Fin k, ((a j)! : ℝ)) *
          Polynomial.X ^ (∑ j : Fin k, a j) := by
  let Q : Polynomial ℝ :=
    ∑ a ∈ poissonOrderPartitionFinset k n,
      Polynomial.C ((1 : ℝ) / ∏ j : Fin k, ((a j)! : ℝ)) *
        Polynomial.X ^ (∑ j : Fin k, a j)
  refine Polynomial.eq_of_infinite_eval_eq (poissonOrderPoly k n) Q ?_
  refine (Set.infinite_range_of_injective (Nat.cast_injective (R := ℝ))).mono ?_
  rintro _ ⟨m, rfl⟩
  let r : ℝ≥0 := (m : ℝ≥0)
  have h1 := eval_poissonOrderPoly_eq_exp_mul_measureReal k r n
  rw [poissonOrderMeasure_real_singleton_eq_partition_sum] at h1
  have hexp : Real.exp ((k : ℝ) * (r : ℝ)) * Real.exp (-(k : ℝ) * (r : ℝ)) = 1 := by
    rw [← Real.exp_add]
    simp
  have hQ : Q.eval (m : ℝ) =
      ∑ a ∈ poissonOrderPartitionFinset k n,
        (r : ℝ) ^ (∑ j : Fin k, a j) / ∏ j : Fin k, ((a j)! : ℝ) := by
    dsimp [Q, r]
    simp only [Polynomial.eval_finsetSum, Polynomial.eval_mul, Polynomial.eval_C,
      Polynomial.eval_pow, Polynomial.eval_X, NNReal.coe_natCast]
    refine Finset.sum_congr rfl fun a _ ↦ ?_
    ring
  change (poissonOrderPoly k n).eval (m : ℝ) = Q.eval (m : ℝ)
  rw [hQ, show (m : ℝ) = (r : ℝ) by simp [r], h1, ← mul_assoc, hexp, one_mul]

/-- Explicit coefficient formula for `ProbabilityTheory.poissonOrderPoly`. -/
theorem coeff_poissonOrderPoly (k n d : ℕ) :
    (poissonOrderPoly k n).coeff d =
      ∑ m ∈ (poissonOrderPartitionFinset k n).filter (fun m ↦ ∑ j : Fin k, m j = d),
        (1 : ℝ) / ∏ j : Fin k, ((m j)! : ℝ) := by
  rw [poissonOrderPoly_eq_partition_sum, Polynomial.finsetSum_coeff]
  simp_rw [Polynomial.coeff_C_mul, Polynomial.coeff_X_pow, mul_ite, mul_one, mul_zero]
  rw [Finset.sum_filter]
  refine Finset.sum_congr rfl fun m _ ↦ ?_
  by_cases h : ∑ j : Fin k, m j = d
  · simp [h]
  · simp [h, Ne.symm h]

private lemma filter_partitionFinset_eq_filter_piAntidiag (k n d : ℕ) :
    (poissonOrderPartitionFinset k n).filter (fun m ↦ ∑ j : Fin k, m j = d) =
      (Finset.piAntidiag (Finset.univ : Finset (Fin k)) d).filter
        (fun m ↦ ∑ j : Fin k, (j.val + 1) * m j = n) := by
  ext m
  simp [Finset.mem_filter, mem_poissonOrderPartitionFinset, Finset.mem_piAntidiag, and_comm]

private lemma sum_Icc_X_pow_eq_sum_fin (k : ℕ) :
    ∑ j ∈ Finset.Icc 1 k, (Polynomial.X : Polynomial ℤ) ^ j =
      ∑ j : Fin k, (Polynomial.X : Polynomial ℤ) ^ (j.val + 1) := by
  refine (Finset.sum_bij (fun (j : Fin k) _ ↦ j.val + 1) ?_ ?_ ?_ ?_).symm
  · intro j _
    exact Finset.mem_Icc.mpr ⟨Nat.succ_pos _, j.isLt⟩
  · intro j₁ _ j₂ _ h
    ext
    omega
  · intro j hj
    rcases Finset.mem_Icc.mp hj with ⟨hj1, hjk⟩
    exact ⟨⟨j - 1, by omega⟩, Finset.mem_univ _, by dsimp; omega⟩
  · intro _ _
    rfl

/-- Generating-polynomial coefficient identity:
`d! * [X^d] P_{k, n}(X) = [x^n] (∑ j ∈ Icc 1 k, x^j)^d`. -/
theorem factorial_mul_coeff_poissonOrderPoly (k n d : ℕ) :
    (d ! : ℝ) * (poissonOrderPoly k n).coeff d =
      (((∑ j ∈ Finset.Icc 1 k, (Polynomial.X : Polynomial ℤ) ^ j) ^ d).coeff n : ℝ) := by
  rw [sum_Icc_X_pow_eq_sum_fin, Finset.sum_pow_eq_sum_piAntidiag]
  simp_rw [← pow_mul, Finset.prod_pow_eq_pow_sum, ← Polynomial.C_eq_natCast]
  rw [Polynomial.finsetSum_coeff]
  simp_rw [Polynomial.coeff_C_mul, Polynomial.coeff_X_pow, mul_ite, mul_one, mul_zero]
  have hfilter :
      (∑ m ∈ Finset.piAntidiag (Finset.univ : Finset (Fin k)) d,
          if n = ∑ j : Fin k, (j.val + 1) * m j then (Nat.multinomial Finset.univ m : ℤ) else 0) =
        ∑ m ∈ (Finset.piAntidiag (Finset.univ : Finset (Fin k)) d).filter
            (fun m ↦ ∑ j : Fin k, (j.val + 1) * m j = n),
          (Nat.multinomial Finset.univ m : ℤ) := by
    rw [Finset.sum_filter]
    refine Finset.sum_congr rfl fun m _ ↦ by simp [eq_comm]
  rw [hfilter, Int.cast_sum, coeff_poissonOrderPoly, filter_partitionFinset_eq_filter_piAntidiag,
    Finset.mul_sum]
  refine Finset.sum_congr rfl fun m hm ↦ ?_
  have hm_sum : ∑ j : Fin k, m j = d :=
    (Finset.mem_piAntidiag.mp (Finset.mem_filter.mp hm).1).1
  have hspec : (∏ j : Fin k, ((m j)! : ℝ)) * (Nat.multinomial Finset.univ m : ℝ) =
      (d ! : ℝ) := by
    rw [← hm_sum]
    exact_mod_cast Nat.multinomial_spec Finset.univ m
  have hprod_ne : (∏ j : Fin k, ((m j)! : ℝ)) ≠ 0 := by
    rw [Finset.prod_ne_zero_iff]
    intro j _
    exact Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero _)
  simp only [Int.cast_natCast]
  rw [mul_one_div, div_eq_iff hprod_ne, mul_comm, ← hspec]

/-- Every coefficient of `poissonOrderPoly k n` is nonnegative. -/
theorem coeff_nonneg_poissonOrderPoly (k n i : ℕ) :
    0 ≤ (poissonOrderPoly k n).coeff i := by
  induction n using Nat.strongRecOn generalizing i with
  | ind n ih =>
    rcases n with _ | n
    · rw [poissonOrderPoly_zero, Polynomial.coeff_one]
      split_ifs <;> positivity
    · rw [poissonOrderPoly_succ, mul_assoc, Polynomial.coeff_C_mul]
      refine mul_nonneg (by positivity) ?_
      rcases i with _ | i
      · simp
      · rw [Polynomial.coeff_X_mul, Polynomial.finsetSum_coeff]
        refine Finset.sum_nonneg fun j hj ↦ ?_
        rw [← Polynomial.C_eq_natCast, Polynomial.coeff_C_mul]
        have hj1 : 1 ≤ j := (Finset.mem_Icc.mp hj).1
        exact mul_nonneg (Nat.cast_nonneg j) (ih (n + 1 - j) (by omega) i)

/-- For every `1 ≤ n`, the constant coefficient of `poissonOrderPoly k n` is `0`. -/
theorem coeff_poissonOrderPoly_zero (k n : ℕ) (hn : 1 ≤ n) :
    (poissonOrderPoly k n).coeff 0 = 0 := by
  obtain ⟨m, rfl⟩ := Nat.exists_eq_succ_of_ne_zero (Nat.ne_of_gt hn)
  rw [poissonOrderPoly_succ, mul_assoc, Polynomial.coeff_C_mul, Polynomial.coeff_X_mul_zero,
    mul_zero]

/-- Every coefficient `[X^d] P_{k, n}(X)` with `d > n` vanishes. -/
theorem coeff_poissonOrderPoly_eq_zero_of_gt {k n d : ℕ} (hd : n < d) :
    (poissonOrderPoly k n).coeff d = 0 := by
  rw [coeff_poissonOrderPoly]
  refine Finset.sum_eq_zero fun m hm ↦ ?_
  exfalso
  rcases Finset.mem_filter.mp hm with ⟨hm1, hm2⟩
  have h1 := (mem_poissonOrderPartitionFinset k n m).mp hm1
  have hle : ∑ j : Fin k, m j ≤ ∑ j : Fin k, (j.val + 1) * m j :=
    Finset.sum_le_sum fun j _ ↦ Nat.le_mul_of_pos_left _ (Nat.succ_pos _)
  omega

/-- Degree upper bound: `(poissonOrderPoly k n).natDegree ≤ n` for all `k, n`. -/
theorem natDegree_poissonOrderPoly_le (k n : ℕ) : (poissonOrderPoly k n).natDegree ≤ n := by
  rw [poissonOrderPoly_eq_partition_sum]
  refine Polynomial.natDegree_sum_le_of_forall_le _ _ fun m hm ↦ ?_
  have h1 : ∑ j : Fin k, (j.val + 1) * m j = n := (mem_poissonOrderPartitionFinset k n m).mp hm
  have hle : ∑ j : Fin k, m j ≤ n := by
    rw [← h1]
    exact Finset.sum_le_sum fun j _ ↦ Nat.le_mul_of_pos_left _ (Nat.succ_pos _)
  exact (Polynomial.natDegree_C_mul_X_pow_le _ _).trans hle

/-- For every `1 ≤ n`, `poissonOrderPoly k n` vanishes at `0`. -/
theorem eval_zero_poissonOrderPoly (k : ℕ) {n : ℕ} (hn : 1 ≤ n) :
    (poissonOrderPoly k n).eval 0 = 0 := by
  rw [← Polynomial.coeff_zero_eq_eval_zero, coeff_poissonOrderPoly_zero k n hn]

private lemma poissonOrderPoly_degree_spec {k : ℕ} (hk : 1 ≤ k) (n : ℕ) :
    poissonOrderPoly k n ≠ 0 ∧ (poissonOrderPoly k n).natDegree = n ∧
      (poissonOrderPoly k n).leadingCoeff = (n ! : ℝ)⁻¹ := by
  induction n using Nat.strongRecOn with
  | ind n ih =>
    rcases n with _ | n
    · simp
    · let S : Polynomial ℝ :=
        ∑ j ∈ Finset.Icc 1 (min k (n + 1)),
          (j : Polynomial ℝ) * poissonOrderPoly k (n + 1 - j)
      let R : Polynomial ℝ :=
        ∑ j ∈ Finset.Icc 2 (min k (n + 1)),
          (j : Polynomial ℝ) * poissonOrderPoly k (n + 1 - j)
      have hS_split : S = poissonOrderPoly k n + R := by
        have h1 : Finset.Icc 1 (min k (n + 1)) =
            Finset.Ico 1 (min k (n + 1) + 1) := rfl
        have h2 : Finset.Icc 2 (min k (n + 1)) =
            Finset.Ico 2 (min k (n + 1) + 1) := rfl
        dsimp [S, R]
        rw [h1, h2, Finset.sum_eq_sum_Ico_succ_bot (Nat.succ_le_succ (le_min hk (Nat.succ_pos n)))]
        simp
      have ih_n := ih n (Nat.lt_succ_self n)
      have hdeg_n : (poissonOrderPoly k n).degree = (n : WithBot ℕ) := by
        rw [Polynomial.degree_eq_natDegree ih_n.1, ih_n.2.1]
      have hdeg_R : R.degree < (poissonOrderPoly k n).degree := by
        rw [hdeg_n]
        refine (Polynomial.degree_sum_le _ _).trans_lt ?_
        refine (Finset.sup_lt_iff (bot_lt_iff_ne_bot.mpr WithBot.coe_ne_bot)).mpr fun j hj ↦ ?_
        have hj_mem := Finset.mem_Icc.mp hj
        have hjt : n + 1 - j < n := by omega
        have ih_j := ih (n + 1 - j) (by omega)
        have hdeg_j : ((j : Polynomial ℝ) * poissonOrderPoly k (n + 1 - j)).degree ≤
            ((n + 1 - j : ℕ) : WithBot ℕ) := by
          refine (Polynomial.degree_mul_le _ _).trans ?_
          have h1 : (j : Polynomial ℝ).degree ≤ 0 := by
            rw [← Polynomial.C_eq_natCast]
            exact Polynomial.degree_C_le
          have h2 : (poissonOrderPoly k (n + 1 - j)).degree ≤ ((n + 1 - j : ℕ) : WithBot ℕ) := by
            rw [Polynomial.degree_eq_natDegree ih_j.1, ih_j.2.1]
          simpa using add_le_add h1 h2
        exact hdeg_j.trans_lt (WithBot.coe_lt_coe.mpr hjt)
      have hS_deg : S.degree = (n : WithBot ℕ) := by
        rw [hS_split, Polynomial.degree_add_eq_left_of_degree_lt hdeg_R, hdeg_n]
      have hS_ne : S ≠ 0 := fun h0 ↦ by
        rw [h0, Polynomial.degree_zero] at hS_deg
        exact absurd hS_deg (by simp)
      have hS_natDeg : S.natDegree = n := by
        rw [← Polynomial.natDegree_eq_of_degree_eq_some hS_deg]
      have hS_lc : S.leadingCoeff = (n ! : ℝ)⁻¹ := by
        rw [hS_split, Polynomial.leadingCoeff_add_of_degree_lt' hdeg_R, ih_n.2.2]
      have hc_ne : ((n + 1 : ℕ) : ℝ)⁻¹ ≠ 0 := by positivity
      have hCX_ne : Polynomial.C (((n + 1 : ℕ) : ℝ)⁻¹) * Polynomial.X ≠ 0 :=
        mul_ne_zero (Polynomial.C_ne_zero.mpr hc_ne) Polynomial.X_ne_zero
      have hCX_deg : (Polynomial.C (((n + 1 : ℕ) : ℝ)⁻¹) * Polynomial.X).natDegree = 1 :=
        Polynomial.natDegree_C_mul_X _ hc_ne
      have hCX_lc :
          (Polynomial.C (((n + 1 : ℕ) : ℝ)⁻¹) * Polynomial.X).leadingCoeff =
            ((n + 1 : ℕ) : ℝ)⁻¹ :=
        Polynomial.leadingCoeff_C_mul_X _
      have h_eq : poissonOrderPoly k (n + 1) =
          (Polynomial.C (((n + 1 : ℕ) : ℝ)⁻¹) * Polynomial.X) * S :=
        poissonOrderPoly_succ k n
      refine ⟨?_, ?_, ?_⟩
      · rw [h_eq]
        exact mul_ne_zero hCX_ne hS_ne
      · rw [h_eq, Polynomial.natDegree_mul hCX_ne hS_ne, hCX_deg, hS_natDeg, add_comm]
      · rw [h_eq, Polynomial.leadingCoeff_mul, hCX_lc, hS_lc, Nat.factorial_succ, Nat.cast_mul,
          mul_inv]

/-- When `1 ≤ k`, the polynomial `poissonOrderPoly k n` has degree exactly `n`. -/
theorem natDegree_poissonOrderPoly {k : ℕ} (hk : 1 ≤ k) (n : ℕ) :
    (poissonOrderPoly k n).natDegree = n :=
  (poissonOrderPoly_degree_spec hk n).2.1

/-- When `1 ≤ k`, the leading coefficient of `poissonOrderPoly k n` is `(n !)⁻¹`. -/
theorem leadingCoeff_poissonOrderPoly {k : ℕ} (hk : 1 ≤ k) (n : ℕ) :
    (poissonOrderPoly k n).leadingCoeff = (n ! : ℝ)⁻¹ :=
  (poissonOrderPoly_degree_spec hk n).2.2

/-- When `1 ≤ k`, `[X^n] poissonOrderPoly k n = (n !)⁻¹`. -/
theorem coeff_poissonOrderPoly_self {k : ℕ} (hk : 1 ≤ k) (n : ℕ) :
    (poissonOrderPoly k n).coeff n = (n ! : ℝ)⁻¹ := by
  calc
    (poissonOrderPoly k n).coeff n
        = (poissonOrderPoly k n).coeff (poissonOrderPoly k n).natDegree := by
      rw [natDegree_poissonOrderPoly hk n]
    _ = (poissonOrderPoly k n).leadingCoeff := Polynomial.coeff_natDegree
    _ = (n ! : ℝ)⁻¹ := leadingCoeff_poissonOrderPoly hk n

/-- When `1 ≤ k`, `poissonOrderPoly k n` is nonzero for every `n : ℕ`. -/
theorem poissonOrderPoly_ne_zero {k : ℕ} (hk : 1 ≤ k) (n : ℕ) :
    poissonOrderPoly k n ≠ 0 :=
  (poissonOrderPoly_degree_spec hk n).1

/-- Lower coefficient vanishing: for `r * k + 1 ≤ n`, every coefficient `[X^d] P_{k, n}` with
`d < r + 1` vanishes. -/
theorem coeff_poissonOrderPoly_eq_zero_of_lt {k n r d : ℕ}
    (hn_lo : r * k + 1 ≤ n) (hd : d < r + 1) :
    (poissonOrderPoly k n).coeff d = 0 := by
  rw [coeff_poissonOrderPoly]
  refine Finset.sum_eq_zero fun m hm ↦ ?_
  exfalso
  rcases Finset.mem_filter.mp hm with ⟨hm1, hm2⟩
  have h1 := (mem_poissonOrderPartitionFinset k n m).mp hm1
  have hle1 : ∑ j : Fin k, (j.val + 1) * m j ≤ ∑ j : Fin k, k * m j :=
    Finset.sum_le_sum fun j _ ↦ Nat.mul_le_mul_right _ j.isLt
  have hle2 : ∑ j : Fin k, k * m j = k * ∑ j : Fin k, m j :=
    (Finset.mul_sum _ _ _).symm
  have hle3 : k * d ≤ k * r := Nat.mul_le_mul_left k (Nat.lt_succ_iff.mp hd)
  rw [h1, hle2, hm2] at hle1
  nlinarith

private lemma coeff_poissonOrderPoly_pos_of_exists {k n d : ℕ}
    (hex : ∃ m : Fin k → ℕ, (∑ j : Fin k, (j.val + 1) * m j = n) ∧ (∑ j : Fin k, m j = d)) :
    0 < (poissonOrderPoly k n).coeff d := by
  obtain ⟨m, hm1, hm2⟩ := hex
  rw [coeff_poissonOrderPoly]
  have hmem : m ∈ (poissonOrderPartitionFinset k n).filter (fun m ↦ ∑ j : Fin k, m j = d) := by
    rw [Finset.mem_filter, mem_poissonOrderPartitionFinset]
    exact ⟨hm1, hm2⟩
  have hpos : 0 < (1 : ℝ) / ∏ j : Fin k, ((m j)! : ℝ) := by positivity
  refine hpos.trans_le (Finset.single_le_sum
    (fun m' _ ↦ show (0 : ℝ) ≤ 1 / ∏ j : Fin k, ((m' j)! : ℝ) by positivity) hmem)

/-- Minimal-degree witness: for `k ≥ 1` and `r * k + 1 ≤ n ≤ (r + 1) * k`, the coefficient
`[X^{r + 1}] P_{k, n}(X)` is strictly positive. -/
theorem coeff_poissonOrderPoly_succ_pos {k n r : ℕ} (hk : 1 ≤ k)
    (hn_lo : r * k + 1 ≤ n) (hn_hi : n ≤ (r + 1) * k) :
    0 < (poissonOrderPoly k n).coeff (r + 1) := by
  have hrem_lo : 1 ≤ n - r * k := by omega
  have hrem_hi : n - r * k ≤ k := by
    have hmul : (r + 1) * k = r * k + k := by ring
    omega
  let j₀ : Fin k := ⟨k - 1, Nat.sub_lt hk Nat.one_pos⟩
  let j₁ : Fin k := ⟨n - r * k - 1, by omega⟩
  let m : Fin k → ℕ := fun j ↦ (if j = j₀ then r else 0) + (if j = j₁ then 1 else 0)
  refine coeff_poissonOrderPoly_pos_of_exists ⟨m, ?_, ?_⟩
  · have hsum_distrib :
        ∑ j : Fin k, (j.val + 1) * m j =
          (∑ j : Fin k, if j = j₀ then (j.val + 1) * r else 0) +
            ∑ j : Fin k, if j = j₁ then (j.val + 1) * 1 else 0 := by
      rw [← Finset.sum_add_distrib]
      refine Finset.sum_congr rfl fun j _ ↦ ?_
      dsimp only [m]
      split_ifs <;> ring
    rw [hsum_distrib, Finset.sum_ite_eq', Finset.sum_ite_eq']
    simp only [Finset.mem_univ, ↓reduceIte, mul_one, j₀, j₁]
    have hj0_eq : k - 1 + 1 = k := Nat.sub_add_cancel hk
    have hj1_eq : n - r * k - 1 + 1 = n - r * k := Nat.sub_add_cancel hrem_lo
    rw [hj0_eq, hj1_eq, mul_comm k r]
    omega
  · simp only [m, Finset.sum_add_distrib, Finset.sum_ite_eq', Finset.mem_univ, ↓reduceIte]

/-- When `1 ≤ k`, `(poissonOrderPoly k n).eval r > 0` for every `r > 0` and every `n : ℕ`. -/
theorem eval_poissonOrderPoly_pos {k : ℕ} (hk : 1 ≤ k) (n : ℕ) {r : ℝ} (hr : 0 < r) :
    0 < (poissonOrderPoly k n).eval r := by
  let r' : ℝ≥0 := ⟨r, hr.le⟩
  have hr' : 0 < r' := NNReal.coe_pos.mp hr
  have heval := eval_poissonOrderPoly_eq_exp_mul_measureReal k r' n
  change (poissonOrderPoly k n).eval r =
    Real.exp ((k : ℝ) * r) * (poissonOrderMeasure k r').real {n} at heval
  rw [heval]
  exact mul_pos (Real.exp_pos _) (poissonOrderMeasure_real_singleton_pos hk hr' n)

/-- For `1 ≤ k` and `1 ≤ n`, `r ↦ (poissonOrderPoly k n).eval r` is strictly increasing on
`[0, ∞)`. -/
theorem strictMonoOn_eval_poissonOrderPoly {k n : ℕ} (hk : 1 ≤ k) (hn : 1 ≤ n) :
    StrictMonoOn (fun r ↦ (poissonOrderPoly k n).eval r) (Set.Ici 0) := by
  intro x hx y hy hxy
  dsimp only
  have hdeg : (poissonOrderPoly k n).natDegree = n := natDegree_poissonOrderPoly hk n
  have heval (z : ℝ) : (poissonOrderPoly k n).eval z =
      (∑ i ∈ Finset.range n, (poissonOrderPoly k n).coeff i * z ^ i) +
        (poissonOrderPoly k n).coeff n * z ^ n := by
    rw [Polynomial.eval_eq_sum_range, hdeg, Finset.sum_range_succ]
  rw [heval x, heval y]
  have hsum_le :
      ∑ i ∈ Finset.range n, (poissonOrderPoly k n).coeff i * x ^ i ≤
        ∑ i ∈ Finset.range n, (poissonOrderPoly k n).coeff i * y ^ i :=
    Finset.sum_le_sum fun i _ ↦ mul_le_mul_of_nonneg_left
      (pow_le_pow_left₀ hx hxy.le i) (coeff_nonneg_poissonOrderPoly k n i)
  have htop_lt :
      (poissonOrderPoly k n).coeff n * x ^ n < (poissonOrderPoly k n).coeff n * y ^ n := by
    rw [coeff_poissonOrderPoly_self hk n]
    exact mul_lt_mul_of_pos_left (pow_lt_pow_left₀ hxy hx (by omega)) (by positivity)
  exact add_lt_add_of_le_of_lt hsum_le htop_lt

/-- For `1 ≤ k`, `1 ≤ n`, and every target `c > 0`, there is a unique `r > 0` solving
`(poissonOrderPoly k n).eval r = c`. -/
theorem existsUnique_eval_poissonOrderPoly_eq {k n : ℕ} (hk : 1 ≤ k) (hn : 1 ≤ n) {c : ℝ}
    (hc : 0 < c) :
    ∃! r : ℝ, 0 < r ∧ (poissonOrderPoly k n).eval r = c := by
  let R : ℝ := max 1 (c * (n ! : ℝ))
  have hR_ge_one : 1 ≤ R := le_max_left _ _
  have hR_nonneg : 0 ≤ R := zero_le_one.trans hR_ge_one
  have hdeg : (poissonOrderPoly k n).natDegree = n := natDegree_poissonOrderPoly hk n
  have hR_eval : c ≤ (poissonOrderPoly k n).eval R := by
    rw [Polynomial.eval_eq_sum_range, hdeg]
    have hmem : n ∈ Finset.range (n + 1) := Finset.mem_range.mpr (Nat.lt_succ_self n)
    have hsingle :
        (poissonOrderPoly k n).coeff n * R ^ n ≤
          ∑ i ∈ Finset.range (n + 1), (poissonOrderPoly k n).coeff i * R ^ i :=
      Finset.single_le_sum (fun i _ ↦ mul_nonneg (coeff_nonneg_poissonOrderPoly k n i)
        (pow_nonneg hR_nonneg i)) hmem
    have hpow : R ≤ R ^ n := by
      simpa only [pow_one] using pow_le_pow_right₀ hR_ge_one hn
    have hfac_pos : (0 : ℝ) < (n ! : ℝ) := by positivity
    have hmul : c ≤ (n ! : ℝ)⁻¹ * R ^ n := by
      have h1 : c * (n ! : ℝ) ≤ R := le_max_right _ _
      calc
        c = (n ! : ℝ)⁻¹ * (c * (n ! : ℝ)) := by field_simp
        _ ≤ (n ! : ℝ)⁻¹ * R := mul_le_mul_of_nonneg_left h1 (by positivity)
        _ ≤ (n ! : ℝ)⁻¹ * R ^ n := mul_le_mul_of_nonneg_left hpow (by positivity)
    exact hmul.trans (by simpa only [coeff_poissonOrderPoly_self hk n] using hsingle)
  have hc_mem : c ∈ Set.Icc ((poissonOrderPoly k n).eval 0) ((poissonOrderPoly k n).eval R) := by
    rw [eval_zero_poissonOrderPoly k hn]
    exact ⟨hc.le, hR_eval⟩
  obtain ⟨r, hr_mem, hr_eq⟩ :=
    intermediate_value_Icc hR_nonneg (poissonOrderPoly k n).continuousOn hc_mem
  dsimp only at hr_eq
  have hr_pos : 0 < r := by
    refine lt_of_le_of_ne hr_mem.1 ?_
    rintro rfl
    rw [eval_zero_poissonOrderPoly k hn] at hr_eq
    exact hc.ne hr_eq
  refine ⟨r, ⟨hr_pos, hr_eq⟩, fun r' ⟨hr'_pos, hr'_eq⟩ ↦ ?_⟩
  exact (strictMonoOn_eval_poissonOrderPoly hk hn).injOn hr'_pos.le hr_pos.le
    (hr'_eq.trans hr_eq.symm)

/-- Concrete evaluation: `P_{2, 1}(X) = X`. -/
theorem poissonOrderPoly_two_one : poissonOrderPoly 2 1 = Polynomial.X := by
  rw [poissonOrderPoly_succ]
  simp

/-- Concrete evaluation: `P_{2, 2}(X) = (1 / 2) X^2 + X`. -/
theorem poissonOrderPoly_two_two :
    poissonOrderPoly 2 2 = Polynomial.C (1 / 2 : ℝ) * Polynomial.X ^ 2 + Polynomial.X := by
  rw [poissonOrderPoly_succ]
  have hIcc : Finset.Icc 1 (min 2 2) = {1, 2} := by decide
  rw [hIcc, Finset.sum_pair (by decide), show 2 - 1 = 1 from rfl, Nat.sub_self,
    poissonOrderPoly_two_one, poissonOrderPoly_zero,
    show ((1 : ℕ) : Polynomial ℝ) = 1 by simp,
    show ((2 : ℕ) : Polynomial ℝ) = Polynomial.C 2 by rw [← Polynomial.C_eq_natCast]; norm_num]
  have hc : Polynomial.C (((1 + 1 : ℕ) : ℝ)⁻¹) = Polynomial.C (1 / 2 : ℝ) := by norm_num
  have h1 : Polynomial.C (1 / 2 : ℝ) * Polynomial.C (2 : ℝ) = 1 := by
    rw [← Polynomial.C_mul]
    norm_num
  calc
    Polynomial.C (((1 + 1 : ℕ) : ℝ)⁻¹) * Polynomial.X * (1 * Polynomial.X + Polynomial.C 2 * 1)
        = Polynomial.C (1 / 2 : ℝ) * Polynomial.X ^ 2 +
            (Polynomial.C (1 / 2 : ℝ) * Polynomial.C 2) * Polynomial.X := by
      rw [hc]
      ring
    _ = Polynomial.C (1 / 2 : ℝ) * Polynomial.X ^ 2 + Polynomial.X := by
      rw [h1, one_mul]

/-- Concrete evaluation: `P_{2, 3}(X) = (1 / 6) X^3 + X^2`. -/
theorem poissonOrderPoly_two_three :
    poissonOrderPoly 2 3 = Polynomial.C (1 / 6 : ℝ) * Polynomial.X ^ 3 + Polynomial.X ^ 2 := by
  rw [poissonOrderPoly_succ]
  have hIcc : Finset.Icc 1 (min 2 3) = {1, 2} := by decide
  rw [hIcc, Finset.sum_pair (by decide), show 3 - 1 = 2 from rfl, show 3 - 2 = 1 from rfl,
    poissonOrderPoly_two_two, poissonOrderPoly_two_one,
    show ((1 : ℕ) : Polynomial ℝ) = 1 by simp,
    show ((2 : ℕ) : Polynomial ℝ) = Polynomial.C 2 by rw [← Polynomial.C_eq_natCast]; norm_num]
  have hc : Polynomial.C (((2 + 1 : ℕ) : ℝ)⁻¹) = Polynomial.C (1 / 3 : ℝ) := by norm_num
  have h1 : Polynomial.C (1 / 3 : ℝ) * Polynomial.C (1 / 2 : ℝ) = Polynomial.C (1 / 6 : ℝ) := by
    rw [← Polynomial.C_mul]
    norm_num
  have h2 : Polynomial.C (1 / 3 : ℝ) * (1 + Polynomial.C (2 : ℝ)) = 1 := by
    rw [← Polynomial.C_1, ← Polynomial.C_add, ← Polynomial.C_mul]
    norm_num
  calc
    Polynomial.C (((2 + 1 : ℕ) : ℝ)⁻¹) * Polynomial.X *
          (1 * (Polynomial.C (1 / 2 : ℝ) * Polynomial.X ^ 2 + Polynomial.X) +
            Polynomial.C 2 * Polynomial.X)
        = (Polynomial.C (1 / 3 : ℝ) * Polynomial.C (1 / 2 : ℝ)) * Polynomial.X ^ 3 +
            (Polynomial.C (1 / 3 : ℝ) * (1 + Polynomial.C 2)) * Polynomial.X ^ 2 := by
      rw [hc]
      ring
    _ = Polynomial.C (1 / 6 : ℝ) * Polynomial.X ^ 3 + Polynomial.X ^ 2 := by
      rw [h1, h2, one_mul]

end ProbabilityTheory
