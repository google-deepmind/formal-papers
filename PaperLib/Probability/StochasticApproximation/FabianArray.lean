module

public import PaperLib.Probability.CentralLimitTheorem.MartingaleLindeberg
public import PaperLib.Probability.CentralLimitTheorem.MatrixSlutsky
public import PaperLib.Probability.CentralLimitTheorem.PolyaSlutsky
public import Mathlib.Analysis.Matrix.PosDef
public import TauCeti.Probability.Distributions.Gaussian.Affine

import Mathlib.Analysis.PSeries
import Mathlib.Analysis.SpecialFunctions.ExpDeriv
import Mathlib.Analysis.SpecialFunctions.ImproperIntegrals
import Mathlib.MeasureTheory.Function.ConditionalExpectation.PullOut
import Mathlib.MeasureTheory.Integral.IntervalIntegral.Basic
import Mathlib.Probability.BorelCantelli
import Mathlib.Probability.Independence.InfinitePi
import TauCeti.MeasureTheory.Function.TendstoInDistribution

/-!
# Deterministic Step-Product Arrays and Fabian's Diagonal Martingale CLT

This module develops deterministic diagonal step-product contraction weights, telescoping and
Toeplitz asymptotic sum and supremum limits across polynomial step-size exponents `α ∈ (0, 1]`,
positive semidefiniteness of Cauchy-weighted Hadamard product matrices, and Fabian's multivariate
diagonal martingale-array central limit theorem:

1. **Step-product contraction weights (`ProbabilityTheory.fabianStepWeight`)**:
   finite products `∏ m ∈ Finset.Ioc j k, (1 - (m : ℝ) ^ (-α) * μ)`, left- and right-index
   recurrences, multiplicative splitting across intermediate indices, nonnegativity and exponential
   damping bounds, and asymptotic decay to `0` as `k → ∞` for all `α ∈ (0, 1]` and `μ > 0` via
   divergence of the `p`-series `∑ m, (m : ℝ) ^ (-α)`.
2. **Telescoping and Toeplitz step-product limits**:
   exact telescoping identities on `Finset.Icc m₀ k` yielding convergence of
   `∑ j ∈ Finset.Icc m₀ k, fabianStepWeight α μ j k * (j : ℝ) ^ (-α)` to `μ⁻¹`, mixed products
   `∑ j ∈ Finset.Icc m₀ k, fabianStepWeight α μ₁ j k * fabianStepWeight α μ₂ j k * (j : ℝ) ^ (-α)`
   to `(μ₁ + μ₂)⁻¹`, Toeplitz weighted limits `∑ j ∈ Finset.Icc m₀ k, ... * d j → μ⁻¹ * d₀`,
   and uniform supremum decay
   `sup_{j ∈ Icc m₀ k} fabianStepWeight α μ j k ^ 2 * (j : ℝ) ^ (-α) → 0`.
3. **Cauchy-weighted matrices (`ProbabilityTheory.cauchyWeightedMatrix`)**:
   entrywise scaling `Q i j / (μ i + μ j)` for `μ i > 0` and preservation of positive
   semidefiniteness via the Laplace integral representation
   `(μ i + μ j)⁻¹ = ∫ t in Set.Ioi 0, Real.exp (-(μ i + μ j) * t)`.
4. **Deterministic diagonal martingale-array CLT (`ProbabilityTheory.fabianDiagIter`,
   `ProbabilityTheory.fabian_diagonal_array_tendstoInDistribution`)**:
   closed-form step-product unrolling of the diagonal stochastic approximation recursion
   `Z (k + 1) i = (1 - (k : ℝ) ^ (-α) * μ i) * Z k i + (k : ℝ) ^ (-α / 2) * (Φ₀ *ᵥ V k) i +`
   `(k : ℝ) ^ (-α) * T₀ i` and convergence in distribution to
   `multivariateGaussian m_lim (cauchyWeightedMatrix (Φ₀ * SigmaV * Φ₀ᵀ) μ)` with
   `m_lim i = (μ i)⁻¹ * T₀ i` under conditional covariance convergence and an unconditional
   Lindeberg condition, together with an active `[Nontrivial]` witness on `(ℕ → ℝ)` and
   `EuclideanSpace ℝ (Fin 2)`.

## Main declarations

* `ProbabilityTheory.fabianStepWeight`, `ProbabilityTheory.fabianStepWeight_def`,
  `ProbabilityTheory.fabianStepWeight_self`, `ProbabilityTheory.fabianStepWeight_of_le`,
  `ProbabilityTheory.fabianStepWeight_succ_right`, `ProbabilityTheory.fabianStepWeight_pred_left`,
  `ProbabilityTheory.fabianStepWeight_split`, `ProbabilityTheory.fabianStepWeight_nonneg`,
  `ProbabilityTheory.fabianStepWeight_le_one`, `ProbabilityTheory.fabianStepWeight_le_exp`,
  `ProbabilityTheory.tendsto_fabianStepWeight_zero`: deterministic diagonal step-product weights
  and asymptotic decay.
* `ProbabilityTheory.tendsto_sum_fabianStepWeight_mul_rpow`,
  `ProbabilityTheory.tendsto_sum_fabianStepWeight_mul_fabianStepWeight_rpow`,
  `ProbabilityTheory.tendsto_sum_fabianStepWeight_mul_toeplitz`,
  `ProbabilityTheory.forall_fabianStepWeight_sq_mul_rpow_le`,
  `ProbabilityTheory.tendsto_sup_fabianStepWeight_sq_mul_rpow_zero`: telescoping, mixed-product,
  Toeplitz, and supremum asymptotic limits for `α ∈ (0, 1]`.
* `ProbabilityTheory.cauchyWeightedMatrix`, `ProbabilityTheory.cauchyWeightedMatrix_def`,
  `ProbabilityTheory.cauchyWeightedMatrix_apply`,
  `ProbabilityTheory.isHermitian_cauchyWeightedMatrix`,
  `ProbabilityTheory.posSemidef_cauchyWeightedMatrix`: Cauchy-weighted matrices and positive
  semidefiniteness preservation.
* `ProbabilityTheory.fabianDiagIter`, `ProbabilityTheory.fabianDiagIter_zero`,
  `ProbabilityTheory.fabianDiagIter_of_le`, `ProbabilityTheory.fabianDiagIter_init`,
  `ProbabilityTheory.fabianDiagIter_succ_of_le`, `ProbabilityTheory.fabianDiagIter_succ_unroll`,
  `ProbabilityTheory.fabianDiagIter_unroll`, `ProbabilityTheory.stronglyMeasurable_fabianDiagIter`,
  `ProbabilityTheory.fabian_diagonal_array_tendstoInDistribution`,
  `ProbabilityTheory.exists_fabianDiagIter_tendstoInDistribution_witness`: deterministic diagonal
  stochastic approximation recursion, closed-form unrolling, multivariate martingale-array CLT,
  and `[Nontrivial]` non-vacuity witness.

## References

* Shiru Li, Yong Xia, Zi Xu, *Simultaneous perturbation stochastic approximation: towards
  one-measurement per iteration*, arXiv:2203.03075 (2022) (source licensed under CC BY 4.0).
-/

public section

open Filter Finset Matrix MeasureTheory Set
open scoped ENNReal MatrixOrder NNReal RealInnerProductSpace Topology

namespace ProbabilityTheory

/-! ### 1. Deterministic Diagonal Step-Product Weights -/

section StepWeights

/-- Deterministic diagonal step-product contraction weight
`∏ m ∈ Finset.Ioc j k, (1 - (m : ℝ) ^ (-α) * μ)` for step-size exponent `α` and damping
parameter `μ`. -/
noncomputable def fabianStepWeight (α μ : ℝ) (j k : ℕ) : ℝ :=
  ∏ m ∈ Finset.Ioc j k, (1 - (m : ℝ) ^ (-α) * μ)

/-- Definitional unfolding of `ProbabilityTheory.fabianStepWeight`. -/
theorem fabianStepWeight_def (α μ : ℝ) (j k : ℕ) :
    fabianStepWeight α μ j k = ∏ m ∈ Finset.Ioc j k, (1 - (m : ℝ) ^ (-α) * μ) := by
  rfl

/-- At equal indices `j = k`, the empty step-product `fabianStepWeight α μ k k` equals `1`. -/
@[simp, grind =]
theorem fabianStepWeight_self (α μ : ℝ) (k : ℕ) :
    fabianStepWeight α μ k k = 1 := by
  simp [fabianStepWeight_def]

/-- Whenever `k ≤ j`, the step-product `fabianStepWeight α μ j k` over `Finset.Ioc j k = ∅`
equals `1`. -/
theorem fabianStepWeight_of_le {α μ : ℝ} {j k : ℕ} (hkj : k ≤ j) :
    fabianStepWeight α μ j k = 1 := by
  simp [fabianStepWeight_def, Finset.Ioc_eq_empty (not_lt.mpr hkj)]

/-- Right-step recurrence for `ProbabilityTheory.fabianStepWeight`: for `j ≤ k`,
`fabianStepWeight α μ j (k + 1) = (1 - ((k + 1 : ℕ) : ℝ) ^ (-α) * μ) * fabianStepWeight α μ j k`.
-/
theorem fabianStepWeight_succ_right {α μ : ℝ} {j k : ℕ} (hjk : j ≤ k) :
    fabianStepWeight α μ j (k + 1) =
      (1 - ((k + 1 : ℕ) : ℝ) ^ (-α) * μ) * fabianStepWeight α μ j k := by
  rw [fabianStepWeight_def, Finset.prod_Ioc_succ_top hjk, ← fabianStepWeight_def, mul_comm]

/-- Left-step recurrence for `ProbabilityTheory.fabianStepWeight`: for `1 ≤ j` and `j ≤ k`,
`fabianStepWeight α μ (j - 1) k = (1 - (j : ℝ) ^ (-α) * μ) * fabianStepWeight α μ j k`. -/
theorem fabianStepWeight_pred_left {α μ : ℝ} {j k : ℕ} (hj : 1 ≤ j) (hjk : j ≤ k) :
    fabianStepWeight α μ (j - 1) k =
      (1 - (j : ℝ) ^ (-α) * μ) * fabianStepWeight α μ j k := by
  have hins : Finset.Ioc (j - 1) k = insert j (Finset.Ioc j k) := by
    ext m; simp only [Finset.mem_Ioc, Finset.mem_insert]; omega
  rw [fabianStepWeight_def, hins, Finset.prod_insert Finset.left_notMem_Ioc, ← fabianStepWeight_def]

/-- Multiplicative splitting of `ProbabilityTheory.fabianStepWeight` across an intermediate index
`i ≤ j ≤ k`. -/
theorem fabianStepWeight_split {α μ : ℝ} {i j k : ℕ} (hij : i ≤ j) (hjk : j ≤ k) :
    fabianStepWeight α μ i k = fabianStepWeight α μ i j * fabianStepWeight α μ j k := by
  have hunion : Finset.Ioc i k = Finset.Ioc i j ∪ Finset.Ioc j k := by
    ext m; simp only [Finset.mem_Ioc, Finset.mem_union]; omega
  have hdisj : Disjoint (Finset.Ioc i j) (Finset.Ioc j k) :=
    Finset.disjoint_left.mpr fun m h1 h2 ↦ by simp only [Finset.mem_Ioc] at h1 h2; omega
  rw [fabianStepWeight_def, hunion, Finset.prod_union hdisj, ← fabianStepWeight_def,
    ← fabianStepWeight_def]

/-- Nonnegativity of `ProbabilityTheory.fabianStepWeight` whenever `(m : ℝ) ^ (-α) * μ ≤ 1` for
all `m ∈ Finset.Ioc j k`. -/
theorem fabianStepWeight_nonneg {α μ : ℝ} {j k : ℕ}
    (h : ∀ m ∈ Finset.Ioc j k, (m : ℝ) ^ (-α) * μ ≤ 1) :
    0 ≤ fabianStepWeight α μ j k :=
  Finset.prod_nonneg fun m hm ↦ sub_nonneg.mpr (h m hm)

/-- Unit upper bound `fabianStepWeight α μ j k ≤ 1` whenever `0 ≤ μ` and `(m : ℝ) ^ (-α) * μ ≤ 1`
for all `m ∈ Finset.Ioc j k`. -/
theorem fabianStepWeight_le_one {α μ : ℝ} {j k : ℕ} (hμ : 0 ≤ μ)
    (h : ∀ m ∈ Finset.Ioc j k, (m : ℝ) ^ (-α) * μ ≤ 1) :
    fabianStepWeight α μ j k ≤ 1 :=
  Finset.prod_le_one₀ (fun m hm ↦ sub_nonneg.mpr (h m hm)) fun m _ ↦
    sub_le_self 1 (mul_nonneg (Real.rpow_nonneg (Nat.cast_nonneg m) (-α)) hμ)

/-- Exponential damping bound `fabianStepWeight α μ j k ≤ Real.exp (-μ * ∑ m ∈ Ioc j k, m ^ (-α))`
whenever `(m : ℝ) ^ (-α) * μ ≤ 1` for all `m ∈ Finset.Ioc j k`. -/
theorem fabianStepWeight_le_exp {α μ : ℝ} {j k : ℕ}
    (h : ∀ m ∈ Finset.Ioc j k, (m : ℝ) ^ (-α) * μ ≤ 1) :
    fabianStepWeight α μ j k ≤
      Real.exp (-μ * ∑ m ∈ Finset.Ioc j k, (m : ℝ) ^ (-α)) := by
  rw [fabianStepWeight_def]
  calc
    ∏ m ∈ Finset.Ioc j k, (1 - (m : ℝ) ^ (-α) * μ)
      ≤ ∏ m ∈ Finset.Ioc j k, Real.exp (-((m : ℝ) ^ (-α) * μ)) :=
        Finset.prod_le_prod₀ (fun m hm ↦ sub_nonneg.mpr (h m hm)) fun m _ ↦
          Real.one_sub_le_exp_neg ((m : ℝ) ^ (-α) * μ)
    _ = Real.exp (∑ m ∈ Finset.Ioc j k, -((m : ℝ) ^ (-α) * μ)) := (Real.exp_sum _ _).symm
    _ = Real.exp (-μ * ∑ m ∈ Finset.Ioc j k, (m : ℝ) ^ (-α)) := by
        congr 1; rw [neg_mul, Finset.mul_sum, ← Finset.sum_neg_distrib]
        exact Finset.sum_congr rfl fun m _ ↦ by ring

private lemma rpow_neg_mul_le_one_of_ge {α μ : ℝ} (hα : 0 ≤ α) (hμ : 0 ≤ μ) {m₀ m : ℕ}
    (hm₀ : 1 ≤ m₀) (hm₀_le : (m₀ : ℝ) ^ (-α) * μ ≤ 1) (hm : m₀ ≤ m) :
    (m : ℝ) ^ (-α) * μ ≤ 1 :=
  (mul_le_mul_of_nonneg_right (Real.rpow_le_rpow_of_nonpos (Nat.cast_pos.mpr (by omega))
    (Nat.cast_le.mpr hm) (neg_nonpos.mpr hα)) hμ).trans hm₀_le

private lemma fabianStepWeight_mem_Icc_unit {α μ : ℝ} (hα : 0 ≤ α) (hμ : 0 ≤ μ) {m₀ j : ℕ}
    (hm₀ : 1 ≤ m₀) (hm₀_le : (m₀ : ℝ) ^ (-α) * μ ≤ 1 / 2) (hj : m₀ - 1 ≤ j) (k : ℕ) :
    0 ≤ fabianStepWeight α μ j k ∧ fabianStepWeight α μ j k ≤ 1 := by
  have hmem : ∀ m ∈ Finset.Ioc j k, (m : ℝ) ^ (-α) * μ ≤ 1 := fun m hm ↦
    rpow_neg_mul_le_one_of_ge hα hμ hm₀ (hm₀_le.trans (by norm_num))
      (by have := (Finset.mem_Ioc.mp hm).1; omega)
  exact ⟨fabianStepWeight_nonneg hmem, fabianStepWeight_le_one hμ hmem⟩

private lemma tendsto_exp_neg_mul_sum_Ioc_zero {α μ : ℝ} (hα1 : α ≤ 1) (hμ : 0 < μ) (M : ℕ) :
    Tendsto (fun k ↦ Real.exp (-μ * ∑ m ∈ Finset.Ioc M k, (m : ℝ) ^ (-α))) atTop (𝓝 0) := by
  let f : ℕ → ℝ := fun m ↦ (m : ℝ) ^ (-α)
  have hf_ns : ¬ Summable f := by
    have heq : f = fun m : ℕ ↦ ((m : ℝ) ^ α)⁻¹ := by
      ext m; exact Real.rpow_neg (Nat.cast_nonneg m) α
    rw [heq, Real.summable_nat_rpow_inv]; exact not_lt.mpr hα1
  have hsum_top : Tendsto (fun k : ℕ ↦ ∑ m ∈ Finset.Ioc M k, f m) atTop atTop := by
    have hsub : Tendsto (fun k : ℕ ↦
        (∑ m ∈ Finset.range (k + 1), f m) - ∑ m ∈ Finset.range (M + 1), f m) atTop atTop :=
      tendsto_atTop_add_const_right atTop (-∑ m ∈ Finset.range (M + 1), f m)
        (((not_summable_iff_tendsto_nat_atTop_of_nonneg
          fun m ↦ Real.rpow_nonneg (Nat.cast_nonneg m) (-α)).mp hf_ns).comp
          (tendsto_add_atTop_nat 1))
    refine hsub.congr' ((eventually_ge_atTop M).mono fun k hk ↦ ?_)
    have hIoc : Finset.Ioc M k = Finset.Ico (M + 1) (k + 1) := by
      ext m; simp only [Finset.mem_Ioc, Finset.mem_Ico]; omega
    dsimp only; rw [hIoc, Finset.sum_Ico_eq_sub _ (by omega)]
  exact (Real.tendsto_exp_neg_atTop_nhds_zero.comp (hsum_top.const_mul_atTop hμ)).congr
    fun _ ↦ by simp [f, neg_mul]

/-- For any `0 < α ≤ 1`, `0 < μ`, and fixed starting index `j : ℕ`, the diagonal step-product
`fabianStepWeight α μ j k` converges to `0` as `k → ∞`. -/
theorem tendsto_fabianStepWeight_zero {α μ : ℝ} (hα : 0 < α) (hα1 : α ≤ 1) (hμ : 0 < μ)
    (j : ℕ) :
    Tendsto (fabianStepWeight α μ j) atTop (𝓝 0) := by
  have hrpow_lim : Tendsto (fun m : ℕ ↦ (m : ℝ) ^ (-α) * μ) atTop (𝓝 0) := by
    have h0 : Tendsto (fun m : ℕ ↦ (m : ℝ) ^ (-α)) atTop (𝓝 0) :=
      (tendsto_rpow_neg_atTop hα).comp tendsto_natCast_atTop_atTop
    simpa only [zero_mul] using h0.mul_const μ
  obtain ⟨M₀, hM₀⟩ := eventually_atTop.mp (hrpow_lim.eventually (gt_mem_nhds zero_lt_one))
  let M : ℕ := max M₀ j
  have hM_bound : ∀ m ≥ M, (m : ℝ) ^ (-α) * μ ≤ 1 :=
    fun m hm ↦ (hM₀ m ((le_max_left M₀ j).trans hm)).le
  have htail_zero : Tendsto (fabianStepWeight α μ M) atTop (𝓝 0) :=
    tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds
      (tendsto_exp_neg_mul_sum_Ioc_zero hα1 hμ M)
      ((eventually_ge_atTop M).mono fun k _ ↦
        fabianStepWeight_nonneg fun m hm ↦ hM_bound m (Finset.mem_Ioc.mp hm).1.le)
      ((eventually_ge_atTop M).mono fun k _ ↦
        fabianStepWeight_le_exp fun m hm ↦ hM_bound m (Finset.mem_Ioc.mp hm).1.le)
  have hsplit_lim :
      Tendsto (fun k ↦ fabianStepWeight α μ j M * fabianStepWeight α μ M k) atTop (𝓝 0) := by
    simpa only [mul_zero] using htail_zero.const_mul (fabianStepWeight α μ j M)
  exact hsplit_lim.congr' ((eventually_ge_atTop M).mono fun k hk ↦
    (fabianStepWeight_split (le_max_right M₀ j) hk).symm)

end StepWeights

/-! ### 2. Telescoping and Toeplitz Step-Product Limits -/

section TelescopingLimits

private lemma sum_Icc_sub_pred (g : ℕ → ℝ) {m₀ k : ℕ} (hk : m₀ ≤ k) :
    ∑ j ∈ Finset.Icc m₀ k, (g j - g (j - 1)) = g k - g (m₀ - 1) := by
  induction k, hk using Nat.le_induction with
  | base => simp
  | succ k hk ih =>
    rw [Finset.sum_Icc_succ_top (by omega : m₀ ≤ k + 1), ih, Nat.add_sub_cancel]; ring

private lemma bdd_and_small_of_tendsto_zero {d : ℕ → ℝ} (hd : Tendsto d atTop (𝓝 0)) (m₀ : ℕ) :
    (∃ B : ℝ, ∀ j ≥ m₀, |d j| ≤ B) ∧ (∀ η > 0, ∃ J ≥ m₀, ∀ j ≥ J, |d j| ≤ η) := by
  refine ⟨?_, fun η hη ↦ ?_⟩
  · obtain ⟨N, hN⟩ := eventually_atTop.mp ((Metric.tendsto_nhds.mp hd) 1 zero_lt_one)
    let S : Finset ℝ := (Finset.range (N + 1)).image (fun j ↦ |d j|) ∪ {1}
    have h1_mem : (1 : ℝ) ∈ S := Finset.mem_union_right _ (Finset.mem_singleton_self 1)
    refine ⟨S.max' ⟨1, h1_mem⟩, fun j _ ↦ ?_⟩
    by_cases hjN : N ≤ j
    · exact ((by simpa only [Real.dist_eq, sub_zero] using hN j hjN : |d j| < 1).le).trans
        (Finset.le_max' S 1 h1_mem)
    · exact Finset.le_max' S |d j| (Finset.mem_union_left _
        (Finset.mem_image.mpr ⟨j, Finset.mem_range.mpr (by omega), rfl⟩))
  · obtain ⟨J₀, hJ₀⟩ := eventually_atTop.mp ((Metric.tendsto_nhds.mp hd) η hη)
    refine ⟨max J₀ m₀, le_max_right J₀ m₀, fun j hj ↦ ?_⟩
    exact (by simpa only [Real.dist_eq, sub_zero] using hJ₀ j ((le_max_left J₀ m₀).trans hj) :
      |d j| < η).le

/-- Telescoping asymptotic sum limit for single step-products: for `0 < α ≤ 1`, `0 < μ`, and
`1 ≤ m₀` with `(m₀ : ℝ) ^ (-α) * μ ≤ 1 / 2`,
`∑ j ∈ Finset.Icc m₀ k, fabianStepWeight α μ j k * (j : ℝ) ^ (-α) → μ⁻¹` as `k → ∞`. -/
theorem tendsto_sum_fabianStepWeight_mul_rpow {α μ : ℝ} (hα : 0 < α) (hα1 : α ≤ 1)
    (hμ : 0 < μ) {m₀ : ℕ} (hm₀ : 1 ≤ m₀) (hm₀_le : (m₀ : ℝ) ^ (-α) * μ ≤ 1 / 2) :
    Tendsto (fun k ↦ ∑ j ∈ Finset.Icc m₀ k, fabianStepWeight α μ j k * (j : ℝ) ^ (-α))
      atTop (𝓝 μ⁻¹) := by
  have hw0 : Tendsto (fabianStepWeight α μ (m₀ - 1)) atTop (𝓝 0) :=
    tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds
      (tendsto_exp_neg_mul_sum_Ioc_zero hα1 hμ (m₀ - 1))
      (Eventually.of_forall fun k ↦
        (fabianStepWeight_mem_Icc_unit hα.le hμ.le hm₀ hm₀_le le_rfl k).1)
      (Eventually.of_forall fun k ↦ fabianStepWeight_le_exp fun m hm ↦
        rpow_neg_mul_le_one_of_ge hα.le hμ.le hm₀ (hm₀_le.trans (by norm_num))
          (by have := (Finset.mem_Ioc.mp hm).1; omega))
  have hlim : Tendsto (fun k ↦ μ⁻¹ * (1 - fabianStepWeight α μ (m₀ - 1) k)) atTop (𝓝 μ⁻¹) := by
    simpa only [sub_zero, mul_one] using
      ((tendsto_const_nhds (x := (1 : ℝ))).sub hw0).const_mul μ⁻¹
  refine hlim.congr' ((eventually_ge_atTop m₀).mono fun k hk ↦ ?_)
  have htele :
      μ * ∑ j ∈ Finset.Icc m₀ k, fabianStepWeight α μ j k * (j : ℝ) ^ (-α) =
        1 - fabianStepWeight α μ (m₀ - 1) k := by
    rw [Finset.mul_sum]
    have hterm : ∑ j ∈ Finset.Icc m₀ k, μ * (fabianStepWeight α μ j k * (j : ℝ) ^ (-α)) =
        ∑ j ∈ Finset.Icc m₀ k, (fabianStepWeight α μ j k - fabianStepWeight α μ (j - 1) k) :=
      Finset.sum_congr rfl fun j hj ↦ by
        have hm := Finset.mem_Icc.mp hj
        rw [fabianStepWeight_pred_left (hm₀.trans hm.1) hm.2]; ring
    rw [hterm, sum_Icc_sub_pred (fun j ↦ fabianStepWeight α μ j k) hk, fabianStepWeight_self]
  rw [← htele, inv_mul_cancel_left₀ hμ.ne']

private lemma tendsto_sum_fabianStepWeight_mul_rpow_mul_zero {α μ : ℝ} (hα : 0 < α)
    (hα1 : α ≤ 1) (hμ : 0 < μ) {m₀ : ℕ} (hm₀ : 1 ≤ m₀)
    (hm₀_le : (m₀ : ℝ) ^ (-α) * μ ≤ 1 / 2) (f : ℕ → ℕ → ℝ)
    (hf_bdd : ∃ B : ℝ, ∀ j ≥ m₀, ∀ k, |f j k| ≤ B)
    (hf_small : ∀ η > 0, ∃ J ≥ m₀, ∀ j ≥ J, ∀ k, |f j k| ≤ η) :
    Tendsto (fun k ↦ ∑ j ∈ Finset.Icc m₀ k,
      fabianStepWeight α μ j k * (j : ℝ) ^ (-α) * f j k) atTop (𝓝 0) := by
  obtain ⟨B₀, hB₀⟩ := hf_bdd
  let B : ℝ := max B₀ 1
  have hfB : ∀ j ≥ m₀, ∀ k, |f j k| ≤ B := fun j hj k ↦ (hB₀ j hj k).trans (le_max_left B₀ 1)
  have hsum_lim := tendsto_sum_fabianStepWeight_mul_rpow hα hα1 hμ hm₀ hm₀_le
  rw [Metric.tendsto_nhds]; intro ε hε
  have hη_pos : 0 < ε / (2 * (μ⁻¹ + 1)) := by positivity
  obtain ⟨J, hm₀J, hJ⟩ := hf_small (ε / (2 * (μ⁻¹ + 1))) hη_pos
  have hhead_lim :
      Tendsto (fun k ↦ ∑ j ∈ Finset.Ico m₀ J, fabianStepWeight α μ j k * B) atTop (𝓝 0) := by
    rw [← (Finset.sum_const_zero : ∑ _ ∈ Finset.Ico m₀ J, (0 : ℝ) = 0)]
    refine tendsto_finsetSum _ fun j _ ↦ ?_
    simpa only [zero_mul] using (tendsto_fabianStepWeight_zero hα hα1 hμ j).mul_const B
  filter_upwards [eventually_ge_atTop J, hhead_lim.eventually (gt_mem_nhds (half_pos hε)),
    hsum_lim.eventually (gt_mem_nhds (lt_add_one μ⁻¹))] with k hkJ hhead hsum
  rw [Real.dist_eq, sub_zero]
  have hsplit : Finset.Icc m₀ k = Finset.Ico m₀ J ∪ Finset.Icc J k := by
    ext j; simp only [Finset.mem_Icc, Finset.mem_Ico, Finset.mem_union]; omega
  have hdisj : Disjoint (Finset.Ico m₀ J) (Finset.Icc J k) := Finset.disjoint_left.mpr
    fun j h1 h2 ↦ by simp only [Finset.mem_Ico, Finset.mem_Icc] at h1 h2; omega
  have hw_nn : ∀ j ≥ m₀, 0 ≤ fabianStepWeight α μ j k := fun j hj ↦
    (fabianStepWeight_mem_Icc_unit hα.le hμ.le hm₀ hm₀_le ((Nat.sub_le m₀ 1).trans hj) k).1
  have hrpow_nn : ∀ j : ℕ, 0 ≤ (j : ℝ) ^ (-α) :=
    fun j ↦ Real.rpow_nonneg (Nat.cast_nonneg j) (-α)
  have hrpow_le_one : ∀ j ≥ m₀, (j : ℝ) ^ (-α) ≤ 1 := fun j hj ↦ by
    simpa only [Real.one_rpow] using Real.rpow_le_rpow_of_nonpos zero_lt_one
      (Nat.one_le_cast.mpr (hm₀.trans hj)) (neg_nonpos.mpr hα.le)
  have hhead_bound :
      |∑ j ∈ Finset.Ico m₀ J, fabianStepWeight α μ j k * (j : ℝ) ^ (-α) * f j k| ≤
        ∑ j ∈ Finset.Ico m₀ J, fabianStepWeight α μ j k * B :=
    (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum fun j hj ↦ by
      have hm := Finset.mem_Ico.mp hj; have hwnn := hw_nn j hm.1
      rw [abs_mul, abs_mul, abs_of_nonneg hwnn, abs_of_nonneg (hrpow_nn j)]
      exact (mul_le_mul (mul_le_mul_of_nonneg_left (hrpow_le_one j hm.1) hwnn)
        (hfB j hm.1 k) (abs_nonneg _) (mul_nonneg hwnn zero_le_one)).trans_eq (by ring))
  have hsub_sum :
      ∑ j ∈ Finset.Icc J k, fabianStepWeight α μ j k * (j : ℝ) ^ (-α) ≤
        ∑ j ∈ Finset.Icc m₀ k, fabianStepWeight α μ j k * (j : ℝ) ^ (-α) :=
    Finset.sum_le_sum_of_subset_of_nonneg
      (fun j hj ↦ Finset.mem_Icc.mpr ⟨hm₀J.trans (Finset.mem_Icc.mp hj).1,
        (Finset.mem_Icc.mp hj).2⟩)
      fun j hj _ ↦ mul_nonneg (hw_nn j (Finset.mem_Icc.mp hj).1) (hrpow_nn j)
  have h1 :
      ∑ j ∈ Finset.Icc J k, |fabianStepWeight α μ j k * (j : ℝ) ^ (-α) * f j k| ≤
        ∑ j ∈ Finset.Icc J k,
          (ε / (2 * (μ⁻¹ + 1))) * (fabianStepWeight α μ j k * (j : ℝ) ^ (-α)) :=
    Finset.sum_le_sum fun j hj ↦ by
      have hm := Finset.mem_Icc.mp hj; have hwnn := hw_nn j (hm₀J.trans hm.1)
      rw [abs_mul, abs_mul, abs_of_nonneg hwnn, abs_of_nonneg (hrpow_nn j),
        mul_comm (ε / (2 * (μ⁻¹ + 1)))]
      exact mul_le_mul_of_nonneg_left (hJ j hm.1 k) (mul_nonneg hwnn (hrpow_nn j))
  rw [← Finset.mul_sum] at h1
  have hden : 0 < μ⁻¹ + 1 := by positivity
  have htail_bound :
      |∑ j ∈ Finset.Icc J k, fabianStepWeight α μ j k * (j : ℝ) ^ (-α) * f j k| < ε / 2 :=
    ((Finset.abs_sum_le_sum_abs _ _).trans (h1.trans
      (mul_le_mul_of_nonneg_left hsub_sum hη_pos.le))).trans_lt
      ((mul_lt_mul_of_pos_left hsum hη_pos).trans_eq (by field_simp [hden.ne']))
  rw [hsplit, Finset.sum_union hdisj]
  exact add_halves ε ▸ (abs_add_le _ _).trans_lt (add_lt_add (hhead_bound.trans_lt hhead)
    htail_bound)

/-- Telescoping asymptotic sum limit for mixed step-product pairs: for `0 < α ≤ 1`,
`0 < μ₁`, `0 < μ₂`, and `1 ≤ m₀` with `(m₀ : ℝ) ^ (-α) * μ₁ ≤ 1 / 2` and
`(m₀ : ℝ) ^ (-α) * μ₂ ≤ 1 / 2`,
`∑ j ∈ Finset.Icc m₀ k, fabianStepWeight α μ₁ j k * fabianStepWeight α μ₂ j k * (j : ℝ) ^ (-α)`
converges to `(μ₁ + μ₂)⁻¹` as `k → ∞`. -/
theorem tendsto_sum_fabianStepWeight_mul_fabianStepWeight_rpow {α μ₁ μ₂ : ℝ} (hα : 0 < α)
    (hα1 : α ≤ 1) (hμ₁ : 0 < μ₁) (hμ₂ : 0 < μ₂) {m₀ : ℕ} (hm₀ : 1 ≤ m₀)
    (hm₀₁ : (m₀ : ℝ) ^ (-α) * μ₁ ≤ 1 / 2) (hm₀₂ : (m₀ : ℝ) ^ (-α) * μ₂ ≤ 1 / 2) :
    Tendsto (fun k ↦ ∑ j ∈ Finset.Icc m₀ k,
      fabianStepWeight α μ₁ j k * fabianStepWeight α μ₂ j k * (j : ℝ) ^ (-α))
      atTop (𝓝 (μ₁ + μ₂)⁻¹) := by
  have hrem : Tendsto (fun k ↦ ∑ j ∈ Finset.Icc m₀ k,
      fabianStepWeight α μ₁ j k * (j : ℝ) ^ (-α) *
        (fabianStepWeight α μ₂ j k * (j : ℝ) ^ (-α))) atTop (𝓝 0) := by
    refine tendsto_sum_fabianStepWeight_mul_rpow_mul_zero hα hα1 hμ₁ hm₀ hm₀₁
      (fun j k ↦ fabianStepWeight α μ₂ j k * (j : ℝ) ^ (-α)) ⟨1, fun j hj k ↦ ?_⟩
      fun η hη ↦ ?_
    · have hrpow_le : (j : ℝ) ^ (-α) ≤ 1 := by
        simpa only [Real.one_rpow] using Real.rpow_le_rpow_of_nonpos zero_lt_one
          (Nat.one_le_cast.mpr (hm₀.trans hj)) (neg_nonpos.mpr hα.le)
      obtain ⟨hwnn, hwle⟩ := fabianStepWeight_mem_Icc_unit hα.le hμ₂.le hm₀ hm₀₂
        ((Nat.sub_le m₀ 1).trans hj) k
      rw [abs_of_nonneg (mul_nonneg hwnn (Real.rpow_nonneg (Nat.cast_nonneg j) (-α)))]
      exact (mul_le_of_le_one_left (Real.rpow_nonneg (Nat.cast_nonneg j) (-α)) hwle).trans
        hrpow_le
    · have h0 : Tendsto (fun j : ℕ ↦ (j : ℝ) ^ (-α)) atTop (𝓝 0) :=
        (tendsto_rpow_neg_atTop hα).comp tendsto_natCast_atTop_atTop
      obtain ⟨J₀, hJ₀⟩ := eventually_atTop.mp (h0.eventually (gt_mem_nhds hη))
      refine ⟨max J₀ m₀, le_max_right J₀ m₀, fun j hj k ↦ ?_⟩
      obtain ⟨hwnn, hwle⟩ := fabianStepWeight_mem_Icc_unit hα.le hμ₂.le hm₀ hm₀₂
        ((Nat.sub_le m₀ 1).trans ((le_max_right J₀ m₀).trans hj)) k
      rw [abs_of_nonneg (mul_nonneg hwnn (Real.rpow_nonneg (Nat.cast_nonneg j) (-α)))]
      exact (mul_le_of_le_one_left (Real.rpow_nonneg (Nat.cast_nonneg j) (-α)) hwle).trans
        (hJ₀ j ((le_max_left J₀ m₀).trans hj)).le
  have hw₁0 := tendsto_fabianStepWeight_zero hα hα1 hμ₁ (m₀ - 1)
  have hw₂0 := tendsto_fabianStepWeight_zero hα hα1 hμ₂ (m₀ - 1)
  have hmain : Tendsto (fun k ↦ (μ₁ + μ₂)⁻¹ *
      (1 - fabianStepWeight α μ₁ (m₀ - 1) k * fabianStepWeight α μ₂ (m₀ - 1) k +
        (μ₁ * μ₂) * ∑ j ∈ Finset.Icc m₀ k,
          fabianStepWeight α μ₁ j k * (j : ℝ) ^ (-α) *
            (fabianStepWeight α μ₂ j k * (j : ℝ) ^ (-α)))) atTop (𝓝 (μ₁ + μ₂)⁻¹) := by
    have h12 : Tendsto (fun k ↦
        1 - fabianStepWeight α μ₁ (m₀ - 1) k * fabianStepWeight α μ₂ (m₀ - 1) k) atTop (𝓝 1) := by
      simpa only [mul_zero, sub_zero] using (tendsto_const_nhds (x := (1 : ℝ))).sub (hw₁0.mul hw₂0)
    have hadd : Tendsto (fun k ↦
        (1 - fabianStepWeight α μ₁ (m₀ - 1) k * fabianStepWeight α μ₂ (m₀ - 1) k) +
          (μ₁ * μ₂) * ∑ j ∈ Finset.Icc m₀ k,
            fabianStepWeight α μ₁ j k * (j : ℝ) ^ (-α) *
              (fabianStepWeight α μ₂ j k * (j : ℝ) ^ (-α))) atTop (𝓝 1) := by
      simpa only [mul_zero, add_zero] using h12.add (hrem.const_mul (μ₁ * μ₂))
    simpa only [mul_one] using hadd.const_mul (μ₁ + μ₂)⁻¹
  refine hmain.congr' ((eventually_ge_atTop m₀).mono fun k hk ↦ ?_)
  have htele :
      (μ₁ + μ₂) * (∑ j ∈ Finset.Icc m₀ k,
          fabianStepWeight α μ₁ j k * fabianStepWeight α μ₂ j k * (j : ℝ) ^ (-α)) -
        (μ₁ * μ₂) * (∑ j ∈ Finset.Icc m₀ k,
          fabianStepWeight α μ₁ j k * (j : ℝ) ^ (-α) *
            (fabianStepWeight α μ₂ j k * (j : ℝ) ^ (-α))) =
        1 - fabianStepWeight α μ₁ (m₀ - 1) k * fabianStepWeight α μ₂ (m₀ - 1) k := by
    rw [Finset.mul_sum, Finset.mul_sum, ← Finset.sum_sub_distrib]
    have hterm : ∑ j ∈ Finset.Icc m₀ k,
        ((μ₁ + μ₂) * (fabianStepWeight α μ₁ j k * fabianStepWeight α μ₂ j k * (j : ℝ) ^ (-α)) -
          (μ₁ * μ₂) * (fabianStepWeight α μ₁ j k * (j : ℝ) ^ (-α) *
            (fabianStepWeight α μ₂ j k * (j : ℝ) ^ (-α)))) =
        ∑ j ∈ Finset.Icc m₀ k,
          (fabianStepWeight α μ₁ j k * fabianStepWeight α μ₂ j k -
            fabianStepWeight α μ₁ (j - 1) k * fabianStepWeight α μ₂ (j - 1) k) :=
      Finset.sum_congr rfl fun j hj ↦ by
        have hm := Finset.mem_Icc.mp hj
        rw [fabianStepWeight_pred_left (hm₀.trans hm.1) hm.2,
          fabianStepWeight_pred_left (hm₀.trans hm.1) hm.2]; ring
    rw [hterm, sum_Icc_sub_pred
      (fun j ↦ fabianStepWeight α μ₁ j k * fabianStepWeight α μ₂ j k) hk,
      fabianStepWeight_self, fabianStepWeight_self, mul_one]
  rw [show 1 - fabianStepWeight α μ₁ (m₀ - 1) k * fabianStepWeight α μ₂ (m₀ - 1) k +
      (μ₁ * μ₂) * ∑ j ∈ Finset.Icc m₀ k,
        fabianStepWeight α μ₁ j k * (j : ℝ) ^ (-α) *
          (fabianStepWeight α μ₂ j k * (j : ℝ) ^ (-α)) =
      (μ₁ + μ₂) * ∑ j ∈ Finset.Icc m₀ k,
        fabianStepWeight α μ₁ j k * fabianStepWeight α μ₂ j k * (j : ℝ) ^ (-α) by linarith,
    inv_mul_cancel_left₀ (add_pos hμ₁ hμ₂).ne']

private lemma tendsto_sum_fabianStepWeight_toeplitz_of_bdd {α μ : ℝ} (hα : 0 < α) (hα1 : α ≤ 1)
    (hμ : 0 < μ) {m₀ : ℕ} (hm₀ : 1 ≤ m₀) (hm₀_le : (m₀ : ℝ) ^ (-α) * μ ≤ 1 / 2)
    (g : ℕ → ℕ → ℝ) (hg_bdd : ∀ j ≥ m₀, ∀ k, |g j k| ≤ 1) {L : ℝ}
    (hg_lim : Tendsto (fun k ↦ ∑ j ∈ Finset.Icc m₀ k,
      fabianStepWeight α μ j k * (j : ℝ) ^ (-α) * g j k) atTop (𝓝 L))
    {d : ℕ → ℝ} {d₀ : ℝ} (hd : Tendsto d atTop (𝓝 d₀)) :
    Tendsto (fun k ↦ ∑ j ∈ Finset.Icc m₀ k,
      fabianStepWeight α μ j k * (j : ℝ) ^ (-α) * g j k * d j) atTop (𝓝 (d₀ * L)) := by
  have hdiff_lim : Tendsto (fun j ↦ d j - d₀) atTop (𝓝 0) := by
    simpa only [sub_self] using hd.sub (tendsto_const_nhds (x := d₀))
  obtain ⟨⟨B, hB⟩, hsmall₀⟩ := bdd_and_small_of_tendsto_zero hdiff_lim m₀
  have herr := tendsto_sum_fabianStepWeight_mul_rpow_mul_zero hα hα1 hμ hm₀ hm₀_le
    (fun j k ↦ g j k * (d j - d₀))
    ⟨B, fun j hj k ↦ (abs_mul (g j k) (d j - d₀)).trans_le
      ((mul_le_of_le_one_left (abs_nonneg _) (hg_bdd j hj k)).trans (hB j hj))⟩
    fun η hη ↦ by
      obtain ⟨J, hm₀J, hJ⟩ := hsmall₀ η hη
      exact ⟨J, hm₀J, fun j hj k ↦ (abs_mul (g j k) (d j - d₀)).trans_le
        ((mul_le_of_le_one_left (abs_nonneg _) (hg_bdd j (hm₀J.trans hj) k)).trans (hJ j hj))⟩
  have htot : Tendsto (fun k ↦
      d₀ * (∑ j ∈ Finset.Icc m₀ k, fabianStepWeight α μ j k * (j : ℝ) ^ (-α) * g j k) +
      ∑ j ∈ Finset.Icc m₀ k, fabianStepWeight α μ j k * (j : ℝ) ^ (-α) *
        (g j k * (d j - d₀))) atTop (𝓝 (d₀ * L)) := by
    simpa only [add_zero] using (hg_lim.const_mul d₀).add herr
  refine htot.congr fun k ↦ ?_
  rw [Finset.mul_sum, ← Finset.sum_add_distrib]
  exact Finset.sum_congr rfl fun j _ ↦ by ring

/-- Toeplitz weighted step-product limit: if `d j → d₀` as `j → ∞`, then for `0 < α ≤ 1`,
`0 < μ`, and `1 ≤ m₀` with `(m₀ : ℝ) ^ (-α) * μ ≤ 1 / 2`,
`∑ j ∈ Finset.Icc m₀ k, fabianStepWeight α μ j k * (j : ℝ) ^ (-α) * d j → μ⁻¹ * d₀`. -/
theorem tendsto_sum_fabianStepWeight_mul_toeplitz {α μ : ℝ} (hα : 0 < α) (hα1 : α ≤ 1)
    (hμ : 0 < μ) {m₀ : ℕ} (hm₀ : 1 ≤ m₀) (hm₀_le : (m₀ : ℝ) ^ (-α) * μ ≤ 1 / 2)
    {d : ℕ → ℝ} {d₀ : ℝ} (hd : Tendsto d atTop (𝓝 d₀)) :
    Tendsto (fun k ↦ ∑ j ∈ Finset.Icc m₀ k, fabianStepWeight α μ j k * (j : ℝ) ^ (-α) * d j)
      atTop (𝓝 (μ⁻¹ * d₀)) := by
  have h := tendsto_sum_fabianStepWeight_toeplitz_of_bdd hα hα1 hμ hm₀ hm₀_le
    (fun _ _ ↦ 1) (fun _ _ _ ↦ by norm_num)
    (by simpa only [mul_one] using tendsto_sum_fabianStepWeight_mul_rpow hα hα1 hμ hm₀ hm₀_le) hd
  simpa only [mul_one, mul_comm d₀ μ⁻¹] using h

/-- Uniform entrywise bound for squared step-products weighted by `(j : ℝ) ^ (-α)`:
for every `ε > 0`, eventually `fabianStepWeight α μ j k ^ 2 * (j : ℝ) ^ (-α) ≤ ε` uniformly
over `j ∈ Finset.Icc m₀ k`. -/
theorem forall_fabianStepWeight_sq_mul_rpow_le {α μ : ℝ} (hα : 0 < α) (hα1 : α ≤ 1)
    (hμ : 0 < μ) {m₀ : ℕ} (hm₀ : 1 ≤ m₀) (hm₀_le : (m₀ : ℝ) ^ (-α) * μ ≤ 1 / 2) :
    ∀ ε > 0, ∃ K : ℕ, ∀ k ≥ K, ∀ j ∈ Finset.Icc m₀ k,
      fabianStepWeight α μ j k ^ 2 * (j : ℝ) ^ (-α) ≤ ε := by
  intro ε hε
  have hrpow0 : Tendsto (fun j : ℕ ↦ (j : ℝ) ^ (-α)) atTop (𝓝 0) :=
    (tendsto_rpow_neg_atTop hα).comp tendsto_natCast_atTop_atTop
  obtain ⟨J₀, hJ₀⟩ := eventually_atTop.mp (hrpow0.eventually (gt_mem_nhds hε))
  let J : ℕ := max J₀ m₀
  have hhead_lim : Tendsto (fun k ↦ ∑ j ∈ Finset.Ico m₀ J, fabianStepWeight α μ j k ^ 2)
      atTop (𝓝 0) := by
    rw [← (Finset.sum_const_zero : ∑ _ ∈ Finset.Ico m₀ J, (0 : ℝ) = 0)]
    refine tendsto_finsetSum _ fun j _ ↦ ?_
    simpa only [ne_eq, OfNat.ofNat_ne_zero, not_false_eq_true, zero_pow] using
      (tendsto_fabianStepWeight_zero hα hα1 hμ j).pow 2
  obtain ⟨K₀, hK₀⟩ := eventually_atTop.mp (hhead_lim.eventually (gt_mem_nhds hε))
  refine ⟨max K₀ J, fun k hk j hj ↦ ?_⟩
  have hj_mem := Finset.mem_Icc.mp hj
  obtain ⟨hwnn, hwle⟩ := fabianStepWeight_mem_Icc_unit hα.le hμ.le hm₀ hm₀_le
    ((Nat.sub_le m₀ 1).trans hj_mem.1) k
  by_cases hjJ : j < J
  · have hrpow_le : (j : ℝ) ^ (-α) ≤ 1 := by
      simpa only [Real.one_rpow] using Real.rpow_le_rpow_of_nonpos zero_lt_one
        (Nat.one_le_cast.mpr (hm₀.trans hj_mem.1)) (neg_nonpos.mpr hα.le)
    have hsq_le : fabianStepWeight α μ j k ^ 2 ≤ ε :=
      (Finset.single_le_sum (fun i _ ↦ sq_nonneg (fabianStepWeight α μ i k))
        (Finset.mem_Ico.mpr ⟨hj_mem.1, hjJ⟩)).trans (hK₀ k ((le_max_left K₀ J).trans hk)).le
    exact (mul_le_mul hsq_le hrpow_le (Real.rpow_nonneg (Nat.cast_nonneg j) (-α)) hε.le).trans_eq
      (mul_one ε)
  · have hsq_le : fabianStepWeight α μ j k ^ 2 ≤ 1 := by nlinarith
    have hrpow_le : (j : ℝ) ^ (-α) ≤ ε :=
      (hJ₀ j ((le_max_left J₀ m₀).trans (Nat.le_of_not_lt hjJ))).le
    exact (mul_le_mul hsq_le hrpow_le (Real.rpow_nonneg (Nat.cast_nonneg j) (-α))
      zero_le_one).trans_eq (one_mul ε)

/-- Supremum decay for squared step-products weighted by `(j : ℝ) ^ (-α)`:
`sup'_{j ∈ Icc m₀ k} (fabianStepWeight α μ j k ^ 2 * (j : ℝ) ^ (-α)) → 0` as `k → ∞`. -/
theorem tendsto_sup_fabianStepWeight_sq_mul_rpow_zero {α μ : ℝ} (hα : 0 < α) (hα1 : α ≤ 1)
    (hμ : 0 < μ) {m₀ : ℕ} (hm₀ : 1 ≤ m₀) (hm₀_le : (m₀ : ℝ) ^ (-α) * μ ≤ 1 / 2) :
    Tendsto (fun k ↦ if hk : m₀ ≤ k then
      (Finset.Icc m₀ k).sup' (Finset.nonempty_Icc.mpr hk)
        (fun j ↦ fabianStepWeight α μ j k ^ 2 * (j : ℝ) ^ (-α)) else 0)
      atTop (𝓝 0) := by
  rw [Metric.tendsto_nhds]; intro ε hε
  obtain ⟨K, hK⟩ := forall_fabianStepWeight_sq_mul_rpow_le hα hα1 hμ hm₀ hm₀_le (ε / 2)
    (half_pos hε)
  filter_upwards [eventually_ge_atTop (max K m₀)] with k hk
  have hkK : K ≤ k := (le_max_left K m₀).trans hk
  have hkm₀ : m₀ ≤ k := (le_max_right K m₀).trans hk
  rw [dite_eq_left hkm₀, Real.dist_eq, sub_zero]
  have hsup_nn : 0 ≤ (Finset.Icc m₀ k).sup' (Finset.nonempty_Icc.mpr hkm₀)
      (fun j ↦ fabianStepWeight α μ j k ^ 2 * (j : ℝ) ^ (-α)) :=
    le_trans (mul_nonneg (sq_nonneg (fabianStepWeight α μ m₀ k))
      (Real.rpow_nonneg (Nat.cast_nonneg m₀) (-α)))
      (Finset.le_sup' (fun j ↦ fabianStepWeight α μ j k ^ 2 * (j : ℝ) ^ (-α))
        (Finset.mem_Icc.mpr ⟨le_rfl, hkm₀⟩))
  have hsup_le : (Finset.Icc m₀ k).sup' (Finset.nonempty_Icc.mpr hkm₀)
      (fun j ↦ fabianStepWeight α μ j k ^ 2 * (j : ℝ) ^ (-α)) ≤ ε / 2 :=
    Finset.sup'_le (Finset.nonempty_Icc.mpr hkm₀) _ fun j hj ↦ hK k hkK j hj
  rw [abs_of_nonneg hsup_nn]; linarith

end TelescopingLimits

/-! ### 3. Cauchy-Weighted Positive Semidefinite Matrices -/

section CauchyMatrix

/-- Cauchy-weighted Hadamard product matrix
`(cauchyWeightedMatrix Q μ) i j = Q i j / (μ i + μ j)` arising as the asymptotic covariance
matrix of Fabian's diagonal stochastic approximation array. -/
noncomputable def cauchyWeightedMatrix {n : ℕ} (Q : Matrix (Fin n) (Fin n) ℝ) (μ : Fin n → ℝ) :
    Matrix (Fin n) (Fin n) ℝ :=
  Matrix.of fun i j ↦ Q i j / (μ i + μ j)

/-- Definitional unfolding of `ProbabilityTheory.cauchyWeightedMatrix`. -/
theorem cauchyWeightedMatrix_def {n : ℕ} (Q : Matrix (Fin n) (Fin n) ℝ) (μ : Fin n → ℝ) :
    cauchyWeightedMatrix Q μ = Matrix.of fun i j ↦ Q i j / (μ i + μ j) := by
  rfl

/-- Entrywise evaluation of `ProbabilityTheory.cauchyWeightedMatrix`. -/
@[simp, grind =]
theorem cauchyWeightedMatrix_apply {n : ℕ} (Q : Matrix (Fin n) (Fin n) ℝ) (μ : Fin n → ℝ)
    (i j : Fin n) :
    cauchyWeightedMatrix Q μ i j = Q i j / (μ i + μ j) := by
  rfl

/-- Symmetry of `ProbabilityTheory.cauchyWeightedMatrix` when `Q` is Hermitian. -/
theorem isHermitian_cauchyWeightedMatrix {n : ℕ} {Q : Matrix (Fin n) (Fin n) ℝ}
    (hQ : Q.IsHermitian) (μ : Fin n → ℝ) :
    (cauchyWeightedMatrix Q μ).IsHermitian := by
  ext i j
  simp only [Matrix.conjTranspose_apply, star_trivial, cauchyWeightedMatrix_apply]
  have hQij : Q j i = Q i j := by
    simpa only [Matrix.conjTranspose_apply, star_trivial] using
      congrArg (fun M : Matrix (Fin n) (Fin n) ℝ ↦ M i j) hQ.eq
  rw [hQij, add_comm (μ j) (μ i)]

/-- **Positive semidefiniteness of Cauchy-weighted matrices**: if `Q` is positive semidefinite and
`μ i > 0` for all `i`, then `cauchyWeightedMatrix Q μ` is positive semidefinite, proved via
`(μ i + μ j)⁻¹ = ∫ t in Set.Ioi 0, Real.exp (-(μ i + μ j) * t)`. -/
theorem posSemidef_cauchyWeightedMatrix {n : ℕ} {Q : Matrix (Fin n) (Fin n) ℝ}
    (hQ : Q.PosSemidef) {μ : Fin n → ℝ} (hμ : ∀ i, 0 < μ i) :
    (cauchyWeightedMatrix Q μ).PosSemidef := by
  rw [Matrix.posSemidef_iff_dotProduct_mulVec]
  refine ⟨isHermitian_cauchyWeightedMatrix hQ.isHermitian μ, fun x ↦ ?_⟩
  simp only [star_trivial, dotProduct, Matrix.mulVec, cauchyWeightedMatrix_apply, Finset.mul_sum]
  let ν : Measure ℝ := volume.restrict (Set.Ioi (0 : ℝ))
  have hint_pair : ∀ i j : Fin n,
      Integrable (fun t : ℝ ↦ (x i * Q i j * x j) * Real.exp (-(μ i + μ j) * t)) ν :=
    fun i j ↦
      (integrableOn_exp_mul_Ioi (by linarith [hμ i, hμ j] : -(μ i + μ j) < 0) 0).const_mul _
  have hpair_eq : ∀ i j : Fin n,
      x i * (Q i j / (μ i + μ j) * x j) =
        ∫ t : ℝ, (x i * Q i j * x j) * Real.exp (-(μ i + μ j) * t) ∂ν := by
    intro i j
    have hij_pos : 0 < μ i + μ j := add_pos (hμ i) (hμ j)
    have hexp_int : ∫ t : ℝ, Real.exp (-(μ i + μ j) * t) ∂ν = (μ i + μ j)⁻¹ := by
      change ∫ t : ℝ in Set.Ioi (0 : ℝ), Real.exp (-(μ i + μ j) * t) = (μ i + μ j)⁻¹
      rw [integral_exp_mul_Ioi (neg_neg_of_pos hij_pos) 0]
      simp only [mul_zero, Real.exp_zero]; field_simp [hij_pos.ne']
    rw [integral_const_mul, hexp_int]; ring
  have hinner : ∀ i : Fin n,
      (∑ j : Fin n, ∫ t : ℝ, (x i * Q i j * x j) * Real.exp (-(μ i + μ j) * t) ∂ν) =
        ∫ t : ℝ, ∑ j : Fin n, (x i * Q i j * x j) * Real.exp (-(μ i + μ j) * t) ∂ν :=
    fun i ↦ (integral_finsetSum Finset.univ fun j _ ↦ hint_pair i j).symm
  simp_rw [hpair_eq, hinner]
  rw [← integral_finsetSum Finset.univ fun i _ ↦
    integrable_finsetSum Finset.univ fun j _ ↦ hint_pair i j]
  refine integral_nonneg fun t ↦ ?_
  let y : Fin n → ℝ := fun i ↦ Real.exp (-μ i * t) * x i
  have hy_nonneg : 0 ≤ star y ⬝ᵥ (Q *ᵥ y) := hQ.dotProduct_mulVec_nonneg y
  simp only [star_trivial, dotProduct, Matrix.mulVec, Finset.mul_sum] at hy_nonneg
  refine hy_nonneg.trans_eq (Finset.sum_congr rfl fun i _ ↦ Finset.sum_congr rfl fun j _ ↦ ?_)
  dsimp only [y]
  have hexp_split : Real.exp (-(μ i + μ j) * t) = Real.exp (-μ i * t) * Real.exp (-μ j * t) := by
    rw [← Real.exp_add]; congr 1; ring
  rw [hexp_split]; ring

end CauchyMatrix

/-! ### 4. Deterministic Diagonal Recursion and Martingale-Array CLT -/

section DiagonalArrayCLT

/-- Deterministic diagonal stochastic approximation recursion `Z_k`:
`Z_k = 0` for `k ≤ m₀`, and for `k ≥ m₀`,
`Z_{k+1, i} = (1 - k ^ (-α) * μ i) * Z_{k, i} + k ^ (-α / 2) * (Φ₀ *ᵥ V_k) i +`
`k ^ (-α) * T₀ i`. -/
noncomputable def fabianDiagIter {Ω : Type*} {n : ℕ} (μ : Fin n → ℝ) (α : ℝ)
    (Φ₀ : Matrix (Fin n) (Fin n) ℝ) (T₀ : EuclideanSpace ℝ (Fin n))
    (V : ℕ → Ω → EuclideanSpace ℝ (Fin n)) (m₀ : ℕ) :
    ℕ → Ω → EuclideanSpace ℝ (Fin n)
  | 0 => fun _ ↦ 0
  | k + 1 => fun ω ↦
    if k < m₀ then 0
    else WithLp.toLp 2 fun i ↦
      (1 - (k : ℝ) ^ (-α) * μ i) * fabianDiagIter μ α Φ₀ T₀ V m₀ k ω i +
        (k : ℝ) ^ (-α / 2) * (Φ₀ *ᵥ (V k ω).ofLp) i +
        (k : ℝ) ^ (-α) * T₀ i

/-- At step `0`, `fabianDiagIter μ α Φ₀ T₀ V m₀ 0 ω` vanishes. -/
@[simp, grind =]
theorem fabianDiagIter_zero {Ω : Type*} {n : ℕ} (μ : Fin n → ℝ) (α : ℝ)
    (Φ₀ : Matrix (Fin n) (Fin n) ℝ) (T₀ : EuclideanSpace ℝ (Fin n))
    (V : ℕ → Ω → EuclideanSpace ℝ (Fin n)) (m₀ : ℕ) (ω : Ω) :
    fabianDiagIter μ α Φ₀ T₀ V m₀ 0 ω = 0 := by
  rfl

/-- For every step `k ≤ m₀`, `fabianDiagIter μ α Φ₀ T₀ V m₀ k ω` vanishes. -/
theorem fabianDiagIter_of_le {Ω : Type*} {n : ℕ} (μ : Fin n → ℝ) (α : ℝ)
    (Φ₀ : Matrix (Fin n) (Fin n) ℝ) (T₀ : EuclideanSpace ℝ (Fin n))
    (V : ℕ → Ω → EuclideanSpace ℝ (Fin n)) {m₀ k : ℕ} (hk : k ≤ m₀) (ω : Ω) :
    fabianDiagIter μ α Φ₀ T₀ V m₀ k ω = 0 := by
  cases k
  · rfl
  · simp [fabianDiagIter, Nat.lt_of_succ_le hk]

/-- At the initial horizon `k = m₀`, `fabianDiagIter μ α Φ₀ T₀ V m₀ m₀ ω` vanishes. -/
@[simp, grind =]
theorem fabianDiagIter_init {Ω : Type*} {n : ℕ} (μ : Fin n → ℝ) (α : ℝ)
    (Φ₀ : Matrix (Fin n) (Fin n) ℝ) (T₀ : EuclideanSpace ℝ (Fin n))
    (V : ℕ → Ω → EuclideanSpace ℝ (Fin n)) (m₀ : ℕ) (ω : Ω) :
    fabianDiagIter μ α Φ₀ T₀ V m₀ m₀ ω = 0 :=
  fabianDiagIter_of_le μ α Φ₀ T₀ V le_rfl ω

/-- Coordinate recurrence for `fabianDiagIter` at step `k + 1` whenever `m₀ ≤ k`. -/
theorem fabianDiagIter_succ_of_le {Ω : Type*} {n : ℕ} (μ : Fin n → ℝ) (α : ℝ)
    (Φ₀ : Matrix (Fin n) (Fin n) ℝ) (T₀ : EuclideanSpace ℝ (Fin n))
    (V : ℕ → Ω → EuclideanSpace ℝ (Fin n)) {m₀ k : ℕ} (hk : m₀ ≤ k) (ω : Ω) (i : Fin n) :
    fabianDiagIter μ α Φ₀ T₀ V m₀ (k + 1) ω i =
      (1 - (k : ℝ) ^ (-α) * μ i) * fabianDiagIter μ α Φ₀ T₀ V m₀ k ω i +
        (k : ℝ) ^ (-α / 2) * (Φ₀ *ᵥ (V k ω).ofLp) i +
        (k : ℝ) ^ (-α) * T₀ i := by
  dsimp only [fabianDiagIter]; rw [ite_eq_right (not_lt.mpr hk)]

/-- Closed-form step-product unrolling of `fabianDiagIter` at step `k + 1` (`m₀ ≤ k`) over
`Finset.Icc m₀ k`. -/
theorem fabianDiagIter_succ_unroll {Ω : Type*} {n : ℕ} (μ : Fin n → ℝ) (α : ℝ)
    (Φ₀ : Matrix (Fin n) (Fin n) ℝ) (T₀ : EuclideanSpace ℝ (Fin n))
    (V : ℕ → Ω → EuclideanSpace ℝ (Fin n)) {m₀ k : ℕ} (hk : m₀ ≤ k) (ω : Ω) :
    fabianDiagIter μ α Φ₀ T₀ V m₀ (k + 1) ω = WithLp.toLp 2 fun i ↦
      ∑ j ∈ Finset.Icc m₀ k, fabianStepWeight α (μ i) j k *
        ((j : ℝ) ^ (-α / 2) * (Φ₀ *ᵥ (V j ω).ofLp) i + (j : ℝ) ^ (-α) * T₀ i) := by
  induction k, hk using Nat.le_induction with
  | base =>
    ext i
    rw [fabianDiagIter_succ_of_le μ α Φ₀ T₀ V le_rfl ω i, fabianDiagIter_init,
      PiLp.zero_apply, mul_zero, zero_add]
    simp [fabianStepWeight_self]
  | succ k hk ih =>
    ext i
    rw [fabianDiagIter_succ_of_le μ α Φ₀ T₀ V (hk.trans (Nat.le_succ k)) ω i, ih, add_assoc]
    simp only [Finset.sum_Icc_succ_top (by omega : m₀ ≤ k + 1),
      fabianStepWeight_self, one_mul, Finset.mul_sum]
    congr 1
    refine Finset.sum_congr rfl fun j hj ↦ ?_
    rw [← mul_assoc, ← fabianStepWeight_succ_right (Finset.mem_Icc.mp hj).2]

/-- Closed-form step-product unrolling of `fabianDiagIter` at step `k` (`m₀ ≤ k`) over
`Finset.Ico m₀ k`. -/
theorem fabianDiagIter_unroll {Ω : Type*} {n : ℕ} (μ : Fin n → ℝ) (α : ℝ)
    (Φ₀ : Matrix (Fin n) (Fin n) ℝ) (T₀ : EuclideanSpace ℝ (Fin n))
    (V : ℕ → Ω → EuclideanSpace ℝ (Fin n)) {m₀ k : ℕ} (hk : m₀ ≤ k) (ω : Ω) :
    fabianDiagIter μ α Φ₀ T₀ V m₀ k ω = WithLp.toLp 2 fun i ↦
      ∑ j ∈ Finset.Ico m₀ k, fabianStepWeight α (μ i) j (k - 1) *
        ((j : ℝ) ^ (-α / 2) * (Φ₀ *ᵥ (V j ω).ofLp) i + (j : ℝ) ^ (-α) * T₀ i) := by
  rcases eq_or_lt_of_le hk with rfl | hlt
  · ext i; simp [fabianDiagIter_init]
  · obtain ⟨m, rfl⟩ := Nat.exists_eq_succ_of_ne_zero (by omega : k ≠ 0)
    have hIco : Finset.Ico m₀ (m + 1) = Finset.Icc m₀ m := by
      ext x; simp only [Finset.mem_Ico, Finset.mem_Icc]; omega
    rw [fabianDiagIter_succ_unroll μ α Φ₀ T₀ V (Nat.lt_succ_iff.mp hlt) ω]
    ext i; simp [hIco]

/-- Strong measurability of `fabianDiagIter μ α Φ₀ T₀ V m₀ k` for every `k : ℕ` whenever each
noise vector `V j` is strongly measurable. -/
theorem stronglyMeasurable_fabianDiagIter {Ω : Type*} [MeasurableSpace Ω] {n : ℕ}
    (μ : Fin n → ℝ) (α : ℝ) (Φ₀ : Matrix (Fin n) (Fin n) ℝ)
    (T₀ : EuclideanSpace ℝ (Fin n)) {V : ℕ → Ω → EuclideanSpace ℝ (Fin n)}
    (hV : ∀ k, StronglyMeasurable (V k)) (m₀ k : ℕ) :
    StronglyMeasurable (fabianDiagIter μ α Φ₀ T₀ V m₀ k) := by
  induction k with
  | zero => exact stronglyMeasurable_const
  | succ k ih =>
    dsimp only [fabianDiagIter]
    split_ifs
    · exact stronglyMeasurable_const
    · rw [stronglyMeasurable_iff_measurable]
      refine (PiLp.continuous_toLp 2 (fun _ : Fin n ↦ ℝ)).measurable.comp
        (measurable_pi_iff.mpr fun i ↦ ?_)
      have hZ_meas : Measurable (fun ω ↦ fabianDiagIter μ α Φ₀ T₀ V m₀ k ω i) :=
        (EuclideanSpace.proj (𝕜 := ℝ) i).continuous.measurable.comp ih.measurable
      have hV_meas : Measurable (fun ω ↦ (Φ₀ *ᵥ (V k ω).ofLp) i) := by
        simp only [Matrix.mulVec, dotProduct]
        exact Finset.measurable_sum Finset.univ fun l _ ↦
          measurable_const.mul ((EuclideanSpace.proj (𝕜 := ℝ) l).continuous.measurable.comp
            (hV k).measurable)
      exact ((measurable_const.mul hZ_meas).add (measurable_const.mul hV_meas)).add
        measurable_const

private noncomputable def fabianProjArray {Ω : Type*} {n : ℕ} (μ : Fin n → ℝ) (α : ℝ)
    (Φ₀ : Matrix (Fin n) (Fin n) ℝ) (V : ℕ → Ω → EuclideanSpace ℝ (Fin n)) (m₀ : ℕ)
    (u : EuclideanSpace ℝ (Fin n)) (k j : ℕ) (ω : Ω) : ℝ :=
  if m₀ ≤ j ∧ j ≤ k then
    ∑ l : Fin n, (∑ i : Fin n, u i * fabianStepWeight α (μ i) j k * Φ₀ i l) *
      (j : ℝ) ^ (-α / 2) * V j ω l
  else 0

private lemma fabianProjArray_sum {Ω : Type*} {n : ℕ} (μ : Fin n → ℝ) (α : ℝ)
    (Φ₀ : Matrix (Fin n) (Fin n) ℝ) (V : ℕ → Ω → EuclideanSpace ℝ (Fin n)) (m₀ k : ℕ)
    (u : EuclideanSpace ℝ (Fin n)) (ω : Ω) :
    ∑ j ∈ Finset.range (k + 1), fabianProjArray μ α Φ₀ V m₀ u k j ω =
      ⟪WithLp.toLp 2 fun i ↦ ∑ j ∈ Finset.Icc m₀ k,
        fabianStepWeight α (μ i) j k * (j : ℝ) ^ (-α / 2) * (Φ₀ *ᵥ (V j ω).ofLp) i, u⟫ := by
  have hfilter : (Finset.range (k + 1)).filter (fun j ↦ m₀ ≤ j ∧ j ≤ k) = Finset.Icc m₀ k := by
    ext j; simp only [Finset.mem_filter, Finset.mem_range, Finset.mem_Icc]; omega
  simp only [fabianProjArray, ← Finset.sum_filter, hfilter]
  rw [PiLp.inner_apply]
  simp only [RCLike.inner_apply, conj_trivial, Matrix.mulVec, dotProduct]
  let S : Fin n → ℕ → Fin n → ℝ := fun i j l ↦
    u.ofLp i * fabianStepWeight α (μ i) j k * Φ₀ i l * (j : ℝ) ^ (-α / 2) * (V j ω).ofLp l
  have hlhs :
      (∑ j ∈ Finset.Icc m₀ k, ∑ l : Fin n,
        (∑ i : Fin n, u.ofLp i * fabianStepWeight α (μ i) j k * Φ₀ i l) *
          (j : ℝ) ^ (-α / 2) * (V j ω).ofLp l) =
      ∑ j ∈ Finset.Icc m₀ k, ∑ l : Fin n, ∑ i : Fin n, S i j l :=
    Finset.sum_congr rfl fun j _ ↦ Finset.sum_congr rfl fun l _ ↦ by
      simp only [Finset.sum_mul]; exact Finset.sum_congr rfl fun i _ ↦ rfl
  have hrhs :
      (∑ i : Fin n, u.ofLp i * ∑ j ∈ Finset.Icc m₀ k,
        fabianStepWeight α (μ i) j k * (j : ℝ) ^ (-α / 2) * ∑ l : Fin n, Φ₀ i l * (V j ω).ofLp l) =
      ∑ i : Fin n, ∑ j ∈ Finset.Icc m₀ k, ∑ l : Fin n, S i j l := by
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun j _ ↦ ?_
    simp only [Finset.mul_sum]
    refine Finset.sum_congr rfl fun l _ ↦ ?_
    dsimp only [S]; ring
  rw [hlhs, Finset.sum_congr rfl (fun j _ ↦ Finset.sum_comm), Finset.sum_comm, hrhs]

private lemma fabianProjArray_isMartingaleDiffArray {Ω : Type*} [MeasurableSpace Ω]
    {P : Measure Ω} [IsProbabilityMeasure P] {ℱ : Filtration ℕ ‹MeasurableSpace Ω›} {n : ℕ}
    (μ : Fin n → ℝ) (α : ℝ) (Φ₀ : Matrix (Fin n) (Fin n) ℝ)
    {V : ℕ → Ω → EuclideanSpace ℝ (Fin n)}
    (hV_meas : ∀ k, StronglyMeasurable[ℱ (k + 1)] (V k)) (hV_mem : ∀ k, MemLp (V k) 2 P)
    (hV_cond : ∀ k, P[V k | ℱ k] =ᵐ[P] 0) (m₀ : ℕ) (u : EuclideanSpace ℝ (Fin n)) :
    IsMartingaleDiffArray (fabianProjArray μ α Φ₀ V m₀ u) (fun _ ↦ ℱ) (fun k ↦ k + 1)
      (fun _ ↦ P) := by
  rw [isMartingaleDiffArray_iff]
  intro k j _
  by_cases hj : m₀ ≤ j ∧ j ≤ k
  · let c : EuclideanSpace ℝ (Fin n) := WithLp.toLp 2 fun l ↦
      (∑ i : Fin n, u i * fabianStepWeight α (μ i) j k * Φ₀ i l) * (j : ℝ) ^ (-α / 2)
    let L : EuclideanSpace ℝ (Fin n) →L[ℝ] ℝ := innerSL ℝ c
    have hL_eq : fabianProjArray μ α Φ₀ V m₀ u k j = L ∘ V j := by
      ext ω
      change fabianProjArray μ α Φ₀ V m₀ u k j ω = ⟪c, V j ω⟫
      rw [PiLp.inner_apply]
      simp only [fabianProjArray, ite_eq_left hj, c, RCLike.inner_apply, conj_trivial]
      exact Finset.sum_congr rfl fun l _ ↦ mul_comm _ _
    rw [hL_eq]
    exact ⟨L.continuous.comp_stronglyMeasurable (hV_meas j), L.comp_memLp' (hV_mem j),
      L.integrable_comp ((hV_mem j).integrable one_le_two),
      (L.comp_condExp_comm ((hV_mem j).integrable one_le_two)).symm.trans
        ((hV_cond j).mono fun _ hω ↦ by simp [Function.comp_apply, hω])⟩
  · have hzero : fabianProjArray μ α Φ₀ V m₀ u k j = 0 := by ext ω; simp [fabianProjArray, hj]
    rw [hzero]
    exact ⟨stronglyMeasurable_const, MemLp.zero, integrable_zero _ _ _, by rw [condExp_zero]⟩

private lemma fabianProjArray_condExp_sq {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    {ℱ : Filtration ℕ ‹MeasurableSpace Ω›} {n : ℕ} (μ : Fin n → ℝ) (α : ℝ)
    (Φ₀ : Matrix (Fin n) (Fin n) ℝ) {V : ℕ → Ω → EuclideanSpace ℝ (Fin n)}
    (hV_mem : ∀ k, MemLp (V k) 2 P) (m₀ : ℕ) (u : EuclideanSpace ℝ (Fin n)) (k j : ℕ) :
    ∀ᵐ ω ∂P, P[fun ω' ↦ fabianProjArray μ α Φ₀ V m₀ u k j ω' ^ 2 | ℱ j] ω =
      if m₀ ≤ j ∧ j ≤ k then
        ∑ l₁ : Fin n, ∑ l₂ : Fin n,
          ((∑ i₁ : Fin n, u i₁ * fabianStepWeight α (μ i₁) j k * Φ₀ i₁ l₁) *
            (j : ℝ) ^ (-α / 2)) *
          ((∑ i₂ : Fin n, u i₂ * fabianStepWeight α (μ i₂) j k * Φ₀ i₂ l₂) *
            (j : ℝ) ^ (-α / 2)) *
          P[fun ω' ↦ V j ω' l₁ * V j ω' l₂ | ℱ j] ω
      else 0 := by
  by_cases hj : m₀ ≤ j ∧ j ≤ k
  · let d : Fin n → ℝ := fun l ↦
      (∑ i : Fin n, u i * fabianStepWeight α (μ i) j k * Φ₀ i l) * (j : ℝ) ^ (-α / 2)
    have hcoord : ∀ l : Fin n, MemLp (fun ω' ↦ V j ω' l) 2 P :=
      fun l ↦ (EuclideanSpace.proj (𝕜 := ℝ) l).comp_memLp' (hV_mem j)
    have hint : ∀ l₁ l₂ : Fin n, Integrable (fun ω' ↦ V j ω' l₁ * V j ω' l₂) P :=
      fun l₁ l₂ ↦ (hcoord l₁).integrable_mul (hcoord l₂)
    have hexp : (fun ω' ↦ fabianProjArray μ α Φ₀ V m₀ u k j ω' ^ 2) =
        ∑ l₁ : Fin n, fun ω' ↦ ∑ l₂ : Fin n, (d l₁ * d l₂) * (V j ω' l₁ * V j ω' l₂) := by
      ext ω'
      rw [show fabianProjArray μ α Φ₀ V m₀ u k j ω' = ∑ l : Fin n, d l * (V j ω').ofLp l from
        by dsimp only [fabianProjArray, d]; rw [ite_eq_left hj], sq, Finset.sum_mul]
      simp_rw [Finset.mul_sum, Finset.sum_apply]
      exact Finset.sum_congr rfl fun l₁ _ ↦ Finset.sum_congr rfl fun l₂ _ ↦ by ring
    have hce : P[fun ω' ↦ fabianProjArray μ α Φ₀ V m₀ u k j ω' ^ 2 | ℱ j] =ᵐ[P]
        fun ω ↦ ∑ l₁ : Fin n, ∑ l₂ : Fin n,
          (d l₁ * d l₂) * P[fun ω' ↦ V j ω' l₁ * V j ω' l₂ | ℱ j] ω := by
      rw [hexp]
      refine (condExp_finsetSum (fun l₁ _ ↦ integrable_finsetSum _ fun l₂ _ ↦
        (hint l₁ l₂).const_mul _) (ℱ j)).trans ?_
      have hinner : ∀ l₁ : Fin n, ∀ᵐ ω ∂P,
          P[fun ω' ↦ ∑ l₂ : Fin n, (d l₁ * d l₂) * (V j ω' l₁ * V j ω' l₂) | ℱ j] ω =
            ∑ l₂ : Fin n, (d l₁ * d l₂) * P[fun ω' ↦ V j ω' l₁ * V j ω' l₂ | ℱ j] ω := fun l₁ ↦ by
        rw [show (fun ω' ↦ ∑ l₂ : Fin n, (d l₁ * d l₂) * (V j ω' l₁ * V j ω' l₂)) =
            ∑ l₂ : Fin n, (d l₁ * d l₂) • fun ω' ↦ V j ω' l₁ * V j ω' l₂ from by ext; simp]
        filter_upwards [condExp_finsetSum (μ := P) (m := ℱ j) (s := Finset.univ)
            (f := fun l₂ ↦ (d l₁ * d l₂) • fun ω' ↦ V j ω' l₁ * V j ω' l₂)
            (fun l₂ _ ↦ (hint l₁ l₂).const_mul _),
          eventually_all.mpr fun l₂ ↦ condExp_smul (μ := P) (d l₁ * d l₂)
            (fun ω' ↦ V j ω' l₁ * V j ω' l₂) (ℱ j)] with ω h1 h2
        rw [h1, Finset.sum_apply]; exact Finset.sum_congr rfl fun l₂ _ ↦ by
          simpa [Pi.smul_apply] using h2 l₂
      filter_upwards [eventually_all.mpr hinner] with ω hω
      simp only [Finset.sum_apply]; exact Finset.sum_congr rfl fun l₁ _ ↦ hω l₁
    filter_upwards [hce] with ω hω; rw [hω, ite_eq_left hj]
  · rw [show (fun ω' ↦ fabianProjArray μ α Φ₀ V m₀ u k j ω' ^ 2) = 0 from by
      ext ω'; simp [fabianProjArray, hj], condExp_zero]
    exact ae_of_all P fun ω ↦ by simp [ite_eq_right hj]

private lemma fabianProjArray_quadVar_eq {n : ℕ} (μ : Fin n → ℝ) (α : ℝ)
    (Φ₀ : Matrix (Fin n) (Fin n) ℝ) (u : EuclideanSpace ℝ (Fin n))
    (C : ℕ → Fin n → Fin n → ℝ) {m₀ k : ℕ} (hm₀ : 1 ≤ m₀) :
    (∑ j ∈ Finset.Icc m₀ k, ∑ l₁ : Fin n, ∑ l₂ : Fin n,
      ((∑ i₁ : Fin n, u i₁ * fabianStepWeight α (μ i₁) j k * Φ₀ i₁ l₁) *
        (j : ℝ) ^ (-α / 2)) *
      ((∑ i₂ : Fin n, u i₂ * fabianStepWeight α (μ i₂) j k * Φ₀ i₂ l₂) *
        (j : ℝ) ^ (-α / 2)) * C j l₁ l₂) =
    ∑ i₁ : Fin n, ∑ i₂ : Fin n, u i₁ * u i₂ *
      ∑ j ∈ Finset.Icc m₀ k, fabianStepWeight α (μ i₁) j k * fabianStepWeight α (μ i₂) j k *
        (j : ℝ) ^ (-α) * (∑ l₁ : Fin n, ∑ l₂ : Fin n, Φ₀ i₁ l₁ * C j l₁ l₂ * Φ₀ i₂ l₂) := by
  have hterm : ∀ j ∈ Finset.Icc m₀ k,
      (∑ l₁ : Fin n, ∑ l₂ : Fin n,
        ((∑ i₁ : Fin n, u i₁ * fabianStepWeight α (μ i₁) j k * Φ₀ i₁ l₁) *
          (j : ℝ) ^ (-α / 2)) *
        ((∑ i₂ : Fin n, u i₂ * fabianStepWeight α (μ i₂) j k * Φ₀ i₂ l₂) *
          (j : ℝ) ^ (-α / 2)) * C j l₁ l₂) =
      ∑ i₁ : Fin n, ∑ i₂ : Fin n, u i₁ * u i₂ *
        (fabianStepWeight α (μ i₁) j k * fabianStepWeight α (μ i₂) j k * (j : ℝ) ^ (-α) *
          (∑ l₁ : Fin n, ∑ l₂ : Fin n, Φ₀ i₁ l₁ * C j l₁ l₂ * Φ₀ i₂ l₂)) := fun j hj ↦ by
    have hj_pos : (0 : ℝ) < (j : ℝ) :=
      Nat.cast_pos.mpr (lt_of_lt_of_le Nat.zero_lt_one (hm₀.trans (Finset.mem_Icc.mp hj).1))
    have hrpow_sq : ((j : ℝ) ^ (-α / 2)) ^ 2 = (j : ℝ) ^ (-α) := by
      rw [← Real.rpow_natCast, ← Real.rpow_mul hj_pos.le]; ring_nf
    let T : Fin n → Fin n → Fin n → Fin n → ℝ := fun i₁ i₂ l₁ l₂ ↦
      u i₁ * u i₂ * fabianStepWeight α (μ i₁) j k * fabianStepWeight α (μ i₂) j k *
        ((j : ℝ) ^ (-α / 2)) ^ 2 * Φ₀ i₁ l₁ * C j l₁ l₂ * Φ₀ i₂ l₂
    rw [show (∑ l₁ : Fin n, ∑ l₂ : Fin n,
          ((∑ i₁ : Fin n, u i₁ * fabianStepWeight α (μ i₁) j k * Φ₀ i₁ l₁) *
            (j : ℝ) ^ (-α / 2)) *
          ((∑ i₂ : Fin n, u i₂ * fabianStepWeight α (μ i₂) j k * Φ₀ i₂ l₂) *
            (j : ℝ) ^ (-α / 2)) * C j l₁ l₂) =
        ∑ l₁ : Fin n, ∑ l₂ : Fin n, ∑ i₁ : Fin n, ∑ i₂ : Fin n, T i₁ i₂ l₁ l₂ from
      Finset.sum_congr rfl fun l₁ _ ↦ Finset.sum_congr rfl fun l₂ _ ↦ by
        simp only [Finset.sum_mul, Finset.mul_sum]; rw [Finset.sum_comm]
        exact Finset.sum_congr rfl fun i₁ _ ↦ Finset.sum_congr rfl fun i₂ _ ↦ by
          dsimp only [T]; ring,
      Finset.sum_congr rfl (fun l₁ _ ↦ Finset.sum_comm.trans
        (Finset.sum_congr rfl fun i₁ _ ↦ Finset.sum_comm)),
      Finset.sum_comm.trans (Finset.sum_congr rfl fun i₁ _ ↦ Finset.sum_comm)]
    exact Finset.sum_congr rfl fun i₁ _ ↦ Finset.sum_congr rfl fun i₂ _ ↦ by
      simp only [Finset.mul_sum]
      exact Finset.sum_congr rfl fun l₁ _ ↦ Finset.sum_congr rfl fun l₂ _ ↦ by
        dsimp only [T]; rw [hrpow_sq]; ring
  rw [Finset.sum_congr rfl hterm, Finset.sum_comm]
  refine Finset.sum_congr rfl fun i₁ _ ↦ ?_
  rw [Finset.sum_comm]; exact Finset.sum_congr rfl fun i₂ _ ↦ (Finset.mul_sum _ _ _).symm

private lemma fabianProjArray_quadVar_prob {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    [IsProbabilityMeasure P] {ℱ : Filtration ℕ ‹MeasurableSpace Ω›} {n : ℕ} {α : ℝ}
    (hα : 0 < α) (hα1 : α ≤ 1) {μ : Fin n → ℝ} (hμ : ∀ i, 0 < μ i) {m₀ : ℕ} (hm₀ : 1 ≤ m₀)
    (hm₀_le : ∀ i, (m₀ : ℝ) ^ (-α) * μ i ≤ 1 / 2) (Φ₀ : Matrix (Fin n) (Fin n) ℝ)
    {V : ℕ → Ω → EuclideanSpace ℝ (Fin n)} (hV_mem : ∀ k, MemLp (V k) 2 P)
    {SigmaV : Matrix (Fin n) (Fin n) ℝ}
    (hV_cov : ∀ i j, ∀ᵐ ω ∂P,
      Tendsto (fun k ↦ P[fun ω' ↦ V k ω' i * V k ω' j | ℱ k] ω) atTop (𝓝 (SigmaV i j)))
    (u : EuclideanSpace ℝ (Fin n)) :
    ∀ ε > 0, Tendsto (fun k ↦ P.real {ω | ε ≤
      |rowPredictableQuadVar (fabianProjArray μ α Φ₀ V m₀ u) (fun _ ↦ ℱ) (fun k ↦ k + 1)
        (fun _ ↦ P) k ω -
        u.ofLp ⬝ᵥ (cauchyWeightedMatrix (Φ₀ * SigmaV * Φ₀ᵀ) μ).mulVec u.ofLp|})
      atTop (𝓝 0) := by
  have hall_steps : ∀ᵐ ω ∂P, ∀ k j : ℕ,
      P[fun ω' ↦ fabianProjArray μ α Φ₀ V m₀ u k j ω' ^ 2 | ℱ j] ω =
        if m₀ ≤ j ∧ j ≤ k then
          ∑ l₁ : Fin n, ∑ l₂ : Fin n,
            ((∑ i₁ : Fin n, u i₁ * fabianStepWeight α (μ i₁) j k * Φ₀ i₁ l₁) *
              (j : ℝ) ^ (-α / 2)) *
            ((∑ i₂ : Fin n, u i₂ * fabianStepWeight α (μ i₂) j k * Φ₀ i₂ l₂) *
              (j : ℝ) ^ (-α / 2)) *
            P[fun ω' ↦ V j ω' l₁ * V j ω' l₂ | ℱ j] ω
        else 0 :=
    ae_all_iff.mpr fun k ↦ ae_all_iff.mpr fun j ↦
      fabianProjArray_condExp_sq μ α Φ₀ hV_mem m₀ u k j
  have hall_cov : ∀ᵐ ω ∂P, ∀ l₁ l₂ : Fin n,
      Tendsto (fun j ↦ P[fun ω' ↦ V j ω' l₁ * V j ω' l₂ | ℱ j] ω) atTop (𝓝 (SigmaV l₁ l₂)) :=
    ae_all_iff.mpr fun l₁ ↦ ae_all_iff.mpr fun l₂ ↦ hV_cov l₁ l₂
  have hV_ae : ∀ᵐ ω ∂P,
      Tendsto (fun k ↦ rowPredictableQuadVar (fabianProjArray μ α Φ₀ V m₀ u) (fun _ ↦ ℱ)
        (fun k ↦ k + 1) (fun _ ↦ P) k ω)
        atTop (𝓝 (u.ofLp ⬝ᵥ (cauchyWeightedMatrix (Φ₀ * SigmaV * Φ₀ᵀ) μ).mulVec u.ofLp)) := by
    filter_upwards [hall_steps, hall_cov] with ω hω_step hω_cov
    let C : ℕ → Fin n → Fin n → ℝ := fun j l₁ l₂ ↦ P[fun ω' ↦ V j ω' l₁ * V j ω' l₂ | ℱ j] ω
    let Q_j : ℕ → Fin n → Fin n → ℝ := fun j i₁ i₂ ↦
      ∑ l₁ : Fin n, ∑ l₂ : Fin n, Φ₀ i₁ l₁ * C j l₁ l₂ * Φ₀ i₂ l₂
    have hQ_lim (i₁ i₂ : Fin n) :
        Tendsto (fun j ↦ Q_j j i₁ i₂) atTop (𝓝 ((Φ₀ * SigmaV * Φ₀ᵀ) i₁ i₂)) := by
      have heq : (Φ₀ * SigmaV * Φ₀ᵀ) i₁ i₂ =
          ∑ l₁ : Fin n, ∑ l₂ : Fin n, Φ₀ i₁ l₁ * SigmaV l₁ l₂ * Φ₀ i₂ l₂ := by
        simp only [Matrix.mul_apply, Matrix.transpose_apply, Finset.sum_mul]; rw [Finset.sum_comm]
      rw [heq]
      exact tendsto_finsetSum _ fun l₁ _ ↦ tendsto_finsetSum _ fun l₂ _ ↦
        ((hω_cov l₁ l₂).const_mul (Φ₀ i₁ l₁)).mul_const (Φ₀ i₂ l₂)
    have hpair_lim (i₁ i₂ : Fin n) :
        Tendsto (fun k ↦ ∑ j ∈ Finset.Icc m₀ k,
          fabianStepWeight α (μ i₁) j k * fabianStepWeight α (μ i₂) j k *
            (j : ℝ) ^ (-α) * Q_j j i₁ i₂)
          atTop (𝓝 (cauchyWeightedMatrix (Φ₀ * SigmaV * Φ₀ᵀ) μ i₁ i₂)) := by
      have h := tendsto_sum_fabianStepWeight_toeplitz_of_bdd hα hα1 (hμ i₁) hm₀ (hm₀_le i₁)
        (fun j k ↦ fabianStepWeight α (μ i₂) j k)
        (fun j hj k ↦
          let u := fabianStepWeight_mem_Icc_unit hα.le (hμ i₂).le hm₀ (hm₀_le i₂)
            ((Nat.sub_le m₀ 1).trans hj) k
          (abs_of_nonneg u.1).trans_le u.2)
        ((tendsto_sum_fabianStepWeight_mul_fabianStepWeight_rpow hα hα1 (hμ i₁) (hμ i₂) hm₀
          (hm₀_le i₁) (hm₀_le i₂)).congr fun k ↦
            Finset.sum_congr rfl fun j _ ↦ mul_right_comm _ _ _)
        (hQ_lim i₁ i₂)
      simpa only [cauchyWeightedMatrix_apply, div_eq_mul_inv] using
        (h.congr fun k ↦ Finset.sum_congr rfl fun j _ ↦ by ring)
    have hquad_lim :
        Tendsto (fun k ↦ ∑ i₁ : Fin n, ∑ i₂ : Fin n, u i₁ * u i₂ *
          ∑ j ∈ Finset.Icc m₀ k, fabianStepWeight α (μ i₁) j k * fabianStepWeight α (μ i₂) j k *
            (j : ℝ) ^ (-α) * Q_j j i₁ i₂)
          atTop (𝓝 (u.ofLp ⬝ᵥ (cauchyWeightedMatrix (Φ₀ * SigmaV * Φ₀ᵀ) μ).mulVec u.ofLp)) := by
      rw [show u.ofLp ⬝ᵥ (cauchyWeightedMatrix (Φ₀ * SigmaV * Φ₀ᵀ) μ).mulVec u.ofLp =
          ∑ i₁ : Fin n, ∑ i₂ : Fin n,
            u i₁ * u i₂ * cauchyWeightedMatrix (Φ₀ * SigmaV * Φ₀ᵀ) μ i₁ i₂ from by
        simp only [dotProduct, Matrix.mulVec, Finset.mul_sum]
        exact Finset.sum_congr rfl fun i₁ _ ↦ Finset.sum_congr rfl fun i₂ _ ↦ by ring]
      exact tendsto_finsetSum _ fun i₁ _ ↦ tendsto_finsetSum _ fun i₂ _ ↦
        (hpair_lim i₁ i₂).const_mul (u i₁ * u i₂)
    refine hquad_lim.congr' ((eventually_ge_atTop m₀).mono fun k _ ↦ ?_)
    dsimp only; rw [rowPredictableQuadVar_def]
    have hfilter : (Finset.range (k + 1)).filter (fun j ↦ m₀ ≤ j ∧ j ≤ k) = Finset.Icc m₀ k := by
      ext j; simp only [Finset.mem_filter, Finset.mem_range, Finset.mem_Icc]; omega
    rw [show ∑ j ∈ Finset.range (k + 1),
        P[fun ω' ↦ fabianProjArray μ α Φ₀ V m₀ u k j ω' ^ 2 | ℱ j] ω =
        ∑ j ∈ Finset.Icc m₀ k, ∑ l₁ : Fin n, ∑ l₂ : Fin n,
          ((∑ i₁ : Fin n, u i₁ * fabianStepWeight α (μ i₁) j k * Φ₀ i₁ l₁) *
            (j : ℝ) ^ (-α / 2)) *
          ((∑ i₂ : Fin n, u i₂ * fabianStepWeight α (μ i₂) j k * Φ₀ i₂ l₂) *
            (j : ℝ) ^ (-α / 2)) * C j l₁ l₂ from by
        rw [← hfilter, Finset.sum_filter]; exact Finset.sum_congr rfl fun j _ ↦ hω_step k j,
      ← fabianProjArray_quadVar_eq μ α Φ₀ u C hm₀]
  intro ε hε
  have htend := tendstoInMeasure_of_tendsto_ae
    (fun k ↦ (integrable_rowPredictableQuadVar (fabianProjArray μ α Φ₀ V m₀ u) (fun _ ↦ ℱ)
      (fun k ↦ k + 1) (fun _ ↦ P) k).aestronglyMeasurable) hV_ae
  simpa [Real.norm_eq_abs] using (tendstoInMeasure_iff_measureReal_norm.mp htend) ε hε

private lemma fabianProjArray_term_integral_le {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    {ℱ : Filtration ℕ ‹MeasurableSpace Ω›} {n : ℕ} {α : ℝ} (hα : 0 < α) {μ : Fin n → ℝ}
    (hμ : ∀ i, 0 < μ i) {m₀ : ℕ} (hm₀ : 1 ≤ m₀) (hm₀_le : ∀ i, (m₀ : ℝ) ^ (-α) * μ i ≤ 1 / 2)
    (Φ₀ : Matrix (Fin n) (Fin n) ℝ) {V : ℕ → Ω → EuclideanSpace ℝ (Fin n)}
    (hV_meas : ∀ k, StronglyMeasurable[ℱ (k + 1)] (V k)) (hV_mem : ∀ k, MemLp (V k) 2 P)
    (u : EuclideanSpace ℝ (Fin n)) {ε : ℝ} (hε : 0 < ε) {k j : ℕ} (hj : j ∈ Finset.Icc m₀ k) :
    let K₁ : ℝ := (∑ i : Fin n, (|u i| * ∑ l : Fin n, |Φ₀ i l|) ^ 2) + 1
    let r : ℝ := ε ^ 2 / (((n : ℝ) + 1) * K₁)
    ∫ ω in {ω' | ε < |fabianProjArray μ α Φ₀ V m₀ u k j ω'|},
      fabianProjArray μ α Φ₀ V m₀ u k j ω ^ 2 ∂P ≤
    (K₁ * ∑ i : Fin n, fabianStepWeight α (μ i) j k * (j : ℝ) ^ (-α)) *
      ∫ ω, (if r * (j : ℝ) ^ α ≤ ‖V j ω‖ ^ 2 then ‖V j ω‖ ^ 2 else 0) ∂P := by
  intro K₁ r
  have hK_dim : 0 < (n : ℝ) + 1 := by positivity
  have hK₁ : 0 < K₁ := by positivity
  have hj_mem := Finset.mem_Icc.mp hj
  have hj_pos : (0 : ℝ) < (j : ℝ) :=
    Nat.cast_pos.mpr (lt_of_lt_of_le Nat.zero_lt_one (hm₀.trans hj_mem.1))
  have hw_nn : ∀ i : Fin n, 0 ≤ fabianStepWeight α (μ i) j k := fun i ↦
    (fabianStepWeight_mem_Icc_unit hα.le (hμ i).le hm₀ (hm₀_le i)
      ((Nat.sub_le m₀ 1).trans hj_mem.1) k).1
  have hw_le : ∀ i : Fin n, fabianStepWeight α (μ i) j k ≤ 1 := fun i ↦
    (fabianStepWeight_mem_Icc_unit hα.le (hμ i).le hm₀ (hm₀_le i)
      ((Nat.sub_le m₀ 1).trans hj_mem.1) k).2
  let b : Ω → Fin n → ℝ := fun ω i ↦ u i * ∑ l : Fin n, Φ₀ i l * V j ω l
  have hb_sum_sq : ∀ ω, ∑ i : Fin n, b ω i ^ 2 ≤ K₁ * ‖V j ω‖ ^ 2 := fun ω ↦ by
    have hb_le : ∀ i, |b ω i| ≤ (|u i| * ∑ l : Fin n, |Φ₀ i l|) * ‖V j ω‖ := fun i ↦ by
      dsimp only [b]; rw [abs_mul, mul_assoc]
      refine mul_le_mul_of_nonneg_left ?_ (abs_nonneg (u i))
      have hs : ∑ l : Fin n, |Φ₀ i l * V j ω l| ≤ ∑ l : Fin n, |Φ₀ i l| * ‖V j ω‖ :=
        Finset.sum_le_sum fun l _ ↦ by
          rw [abs_mul]; exact mul_le_mul_of_nonneg_left
            (by simpa only [Real.norm_eq_abs] using PiLp.norm_apply_le (V j ω) l)
            (abs_nonneg (Φ₀ i l))
      exact (Finset.abs_sum_le_sum_abs _ _).trans (hs.trans_eq (Finset.sum_mul _ _ _).symm)
    have h1 : ∑ i : Fin n, b ω i ^ 2 ≤
        ∑ i : Fin n, (|u i| * ∑ l : Fin n, |Φ₀ i l|) ^ 2 * ‖V j ω‖ ^ 2 :=
      Finset.sum_le_sum fun i _ ↦ by
        rw [← sq_abs (b ω i), ← mul_pow]; exact pow_le_pow_left₀ (abs_nonneg _) (hb_le i) 2
    rw [← Finset.sum_mul] at h1
    exact h1.trans (mul_le_mul_of_nonneg_right (le_add_of_nonneg_right zero_le_one)
      (sq_nonneg ‖V j ω‖))
  have hrpow_sq : ((j : ℝ) ^ (-α / 2)) ^ 2 = (j : ℝ) ^ (-α) := by
    rw [← Real.rpow_natCast, ← Real.rpow_mul hj_pos.le]; ring_nf
  have hξ_sq_master : ∀ ω, fabianProjArray μ α Φ₀ V m₀ u k j ω ^ 2 ≤
      (j : ℝ) ^ (-α) * (∑ i : Fin n, fabianStepWeight α (μ i) j k ^ 2) *
        (K₁ * ‖V j ω‖ ^ 2) := fun ω ↦ by
    have hξ_eq : fabianProjArray μ α Φ₀ V m₀ u k j ω = (j : ℝ) ^ (-α / 2) *
        ∑ i : Fin n, fabianStepWeight α (μ i) j k * b ω i := by
      simp only [fabianProjArray, ite_eq_left hj_mem, b, Finset.mul_sum, Finset.sum_mul]
      rw [Finset.sum_comm]
      exact Finset.sum_congr rfl fun i _ ↦ Finset.sum_congr rfl fun l _ ↦ by ring
    rw [hξ_eq, mul_pow, hrpow_sq, mul_assoc]
    exact mul_le_mul_of_nonneg_left
      ((Finset.sum_mul_sq_le_sq_mul_sq Finset.univ
        (fun i ↦ fabianStepWeight α (μ i) j k) (b ω)).trans
        (mul_le_mul_of_nonneg_left (hb_sum_sq ω) (Finset.sum_nonneg fun i _ ↦ sq_nonneg _)))
      (Real.rpow_nonneg hj_pos.le (-α))
  have hsub_set :
      {ω' : Ω | ε < |fabianProjArray μ α Φ₀ V m₀ u k j ω'|} ⊆
        {ω' : Ω | r * (j : ℝ) ^ α ≤ ‖V j ω'‖ ^ 2} := by
    intro ω hω; simp only [Set.mem_ofPred_eq] at hω ⊢
    have hw_sum_le : ∑ i : Fin n, fabianStepWeight α (μ i) j k ^ 2 ≤ (n : ℝ) + 1 :=
      (Finset.sum_le_sum (fun i (_ : i ∈ Finset.univ) ↦
        (by nlinarith [hw_nn i, hw_le i] : fabianStepWeight α (μ i) j k ^ 2 ≤ 1))).trans
        (by simp)
    have hsq_lt : ε ^ 2 < fabianProjArray μ α Φ₀ V m₀ u k j ω ^ 2 := by
      rw [← sq_abs (fabianProjArray μ α Φ₀ V m₀ u k j ω)]
      exact pow_lt_pow_left₀ hω hε.le (by norm_num)
    have hbound1 : fabianProjArray μ α Φ₀ V m₀ u k j ω ^ 2 ≤
        (j : ℝ) ^ (-α) * (((n : ℝ) + 1) * K₁) * ‖V j ω‖ ^ 2 :=
      (hξ_sq_master ω).trans ((mul_le_mul_of_nonneg_right
        (mul_le_mul_of_nonneg_left hw_sum_le (Real.rpow_nonneg hj_pos.le (-α)))
        (mul_nonneg hK₁.le (sq_nonneg _))).trans_eq (by ring))
    have hmul_pow := mul_lt_mul_of_pos_right (hsq_lt.trans_le hbound1)
      (Real.rpow_pos_of_pos hj_pos α)
    have hp : (j : ℝ) ^ (-α) * (j : ℝ) ^ α = 1 := by
      rw [← Real.rpow_add hj_pos, neg_add_cancel, Real.rpow_zero]
    have hcancel : (j : ℝ) ^ (-α) * (((n : ℝ) + 1) * K₁) * ‖V j ω‖ ^ 2 * (j : ℝ) ^ α =
        (((n : ℝ) + 1) * K₁) * ‖V j ω‖ ^ 2 := by
      calc (j : ℝ) ^ (-α) * (((n : ℝ) + 1) * K₁) * ‖V j ω‖ ^ 2 * (j : ℝ) ^ α
        _ = ((j : ℝ) ^ (-α) * (j : ℝ) ^ α) * ((((n : ℝ) + 1) * K₁) * ‖V j ω‖ ^ 2) := by ring
        _ = (((n : ℝ) + 1) * K₁) * ‖V j ω‖ ^ 2 := by rw [hp, one_mul]
    rw [hcancel] at hmul_pow
    exact ((by dsimp only [r]; ring : ε ^ 2 * (j : ℝ) ^ α / (((n : ℝ) + 1) * K₁) =
      r * (j : ℝ) ^ α) ▸ (div_lt_iff₀' (mul_pos hK_dim hK₁)).mpr hmul_pow).le
  let Ckj : ℝ := K₁ * ∑ i : Fin n, fabianStepWeight α (μ i) j k * (j : ℝ) ^ (-α)
  have hCkj_nn : 0 ≤ Ckj := mul_nonneg hK₁.le (Finset.sum_nonneg fun i _ ↦
    mul_nonneg (hw_nn i) (Real.rpow_nonneg hj_pos.le (-α)))
  have hpt_le : ∀ ω : Ω,
      {ω' : Ω | ε < |fabianProjArray μ α Φ₀ V m₀ u k j ω'|}.indicator
        (fun ω' ↦ fabianProjArray μ α Φ₀ V m₀ u k j ω' ^ 2) ω ≤
      Ckj * (if r * (j : ℝ) ^ α ≤ ‖V j ω‖ ^ 2 then ‖V j ω‖ ^ 2 else 0) := by
    intro ω; rw [Set.indicator_apply]; split_ifs with h1 h2
    · have hw_sq_le : ∑ i : Fin n, fabianStepWeight α (μ i) j k ^ 2 ≤
          ∑ i : Fin n, fabianStepWeight α (μ i) j k :=
        Finset.sum_le_sum fun i _ ↦ by nlinarith [hw_nn i, hw_le i]
      have hCkj_eq : (j : ℝ) ^ (-α) * (∑ i : Fin n, fabianStepWeight α (μ i) j k) *
          (K₁ * ‖V j ω‖ ^ 2) = Ckj * ‖V j ω‖ ^ 2 := by
        dsimp only [Ckj]
        rw [Finset.mul_sum, Finset.sum_mul, Finset.mul_sum, Finset.sum_mul]
        exact Finset.sum_congr rfl fun i _ ↦ by ring
      exact (hξ_sq_master ω).trans ((mul_le_mul_of_nonneg_right
        (mul_le_mul_of_nonneg_left hw_sq_le (Real.rpow_nonneg hj_pos.le (-α)))
        (mul_nonneg hK₁.le (sq_nonneg _))).trans_eq hCkj_eq)
    · exact absurd (hsub_set h1) h2
    · exact mul_nonneg hCkj_nn (sq_nonneg _)
    · rw [mul_zero]
  have hV_amb : StronglyMeasurable (V j) := (hV_meas j).mono (ℱ.le (j + 1))
  have hξ_sm : StronglyMeasurable (fabianProjArray μ α Φ₀ V m₀ u k j) := by
    rw [show fabianProjArray μ α Φ₀ V m₀ u k j = fun ω ↦
        ∑ l : Fin n, ((∑ i : Fin n, u i * fabianStepWeight α (μ i) j k * Φ₀ i l) *
          (j : ℝ) ^ (-α / 2)) * V j ω l from by ext ω; simp [fabianProjArray, ite_eq_left hj_mem]]
    exact Finset.stronglyMeasurable_fun_sum Finset.univ fun l _ ↦
      ((EuclideanSpace.proj (𝕜 := ℝ) l).continuous.comp_stronglyMeasurable hV_amb).const_mul _
  have hE_meas : MeasurableSet {ω' : Ω | ε < |fabianProjArray μ α Φ₀ V m₀ u k j ω'|} :=
    stronglyMeasurable_const.measurableSet_lt (continuous_abs.comp_stronglyMeasurable hξ_sm)
  have hV_sq_int : Integrable (fun ω ↦ ‖V j ω‖ ^ 2) P := (hV_mem j).norm.integrable_sq
  have hξ_sq_int : Integrable (fun ω ↦ fabianProjArray μ α Φ₀ V m₀ u k j ω ^ 2) P :=
    Integrable.mono' (hV_sq_int.const_mul
        ((j : ℝ) ^ (-α) * (∑ i : Fin n, fabianStepWeight α (μ i) j k ^ 2) * K₁))
      (hξ_sm.pow 2).aestronglyMeasurable (.of_forall fun ω ↦ by
        rw [Real.norm_of_nonneg (sq_nonneg _)]; exact (hξ_sq_master ω).trans_eq (by ring))
  have hg_int : Integrable
      (fun ω ↦ if r * (j : ℝ) ^ α ≤ ‖V j ω‖ ^ 2 then ‖V j ω‖ ^ 2 else 0) P := by
    rw [show (fun ω ↦ if r * (j : ℝ) ^ α ≤ ‖V j ω‖ ^ 2 then ‖V j ω‖ ^ 2 else 0) =
        {ω' : Ω | r * (j : ℝ) ^ α ≤ ‖V j ω'‖ ^ 2}.indicator (fun ω ↦ ‖V j ω‖ ^ 2) from by
      ext ω; rw [Set.indicator_apply]; simp]
    exact hV_sq_int.indicator (stronglyMeasurable_const.measurableSet_le (hV_amb.norm.pow 2))
  rw [← integral_indicator hE_meas]
  exact (integral_mono (hξ_sq_int.indicator hE_meas) (hg_int.const_mul Ckj) hpt_le).trans_eq
    (integral_const_mul Ckj _)

private lemma fabianProjArray_uncondLindeberg {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    {ℱ : Filtration ℕ ‹MeasurableSpace Ω›} {n : ℕ} {α : ℝ}
    (hα : 0 < α) (hα1 : α ≤ 1) {μ : Fin n → ℝ} (hμ : ∀ i, 0 < μ i) {m₀ : ℕ} (hm₀ : 1 ≤ m₀)
    (hm₀_le : ∀ i, (m₀ : ℝ) ^ (-α) * μ i ≤ 1 / 2) (Φ₀ : Matrix (Fin n) (Fin n) ℝ)
    {V : ℕ → Ω → EuclideanSpace ℝ (Fin n)}
    (hV_meas : ∀ k, StronglyMeasurable[ℱ (k + 1)] (V k)) (hV_mem : ∀ k, MemLp (V k) 2 P)
    (hV_lind : ∀ r > 0, Tendsto (fun k : ℕ ↦ ∫ ω,
      if r * (k : ℝ) ^ α ≤ ‖V k ω‖ ^ 2 then ‖V k ω‖ ^ 2 else 0 ∂P) atTop (𝓝 0))
    (u : EuclideanSpace ℝ (Fin n)) :
    IsUncondLindebergArray (fabianProjArray μ α Φ₀ V m₀ u) (fun k ↦ k + 1) (fun _ ↦ P) := by
  rw [isUncondLindebergArray_iff]; intro ε hε
  let K₁ : ℝ := (∑ i : Fin n, (|u i| * ∑ l : Fin n, |Φ₀ i l|) ^ 2) + 1
  let r : ℝ := ε ^ 2 / (((n : ℝ) + 1) * K₁)
  have hK_dim : 0 < (n : ℝ) + 1 := by positivity
  have hK₁ : 0 < K₁ := by positivity
  let g : ℕ → ℝ := fun j ↦ ∫ ω, (if r * (j : ℝ) ^ α ≤ ‖V j ω‖ ^ 2 then ‖V j ω‖ ^ 2 else 0) ∂P
  have hdom_lim : Tendsto (fun k ↦ K₁ * ∑ i : Fin n, ∑ j ∈ Finset.Icc m₀ k,
      fabianStepWeight α (μ i) j k * (j : ℝ) ^ (-α) * g j) atTop (𝓝 0) := by
    have hsum_lim : Tendsto (fun k ↦ ∑ i : Fin n, ∑ j ∈ Finset.Icc m₀ k,
        fabianStepWeight α (μ i) j k * (j : ℝ) ^ (-α) * g j) atTop (𝓝 0) := by
      rw [← (Finset.sum_const_zero : ∑ _ ∈ (Finset.univ : Finset (Fin n)), (0 : ℝ) = 0)]
      refine tendsto_finsetSum _ fun i _ ↦ ?_
      simpa only [mul_zero] using tendsto_sum_fabianStepWeight_mul_toeplitz hα hα1 (hμ i) hm₀
        (hm₀_le i) (hV_lind r (by positivity))
    simpa only [mul_zero] using hsum_lim.const_mul K₁
  refine squeeze_zero' (Eventually.of_forall fun k ↦ Finset.sum_nonneg fun j _ ↦
    integral_nonneg fun _ ↦ sq_nonneg _) ((eventually_ge_atTop m₀).mono fun k _ ↦ ?_) hdom_lim
  have hfilter : (Finset.range (k + 1)).filter (fun j ↦ m₀ ≤ j ∧ j ≤ k) = Finset.Icc m₀ k := by
    ext j; simp only [Finset.mem_filter, Finset.mem_range, Finset.mem_Icc]; omega
  have hrange_eq :
      ∑ j ∈ Finset.range (k + 1),
        ∫ ω in {ω' | ε < |fabianProjArray μ α Φ₀ V m₀ u k j ω'|},
          fabianProjArray μ α Φ₀ V m₀ u k j ω ^ 2 ∂P =
      ∑ j ∈ Finset.Icc m₀ k,
        ∫ ω in {ω' | ε < |fabianProjArray μ α Φ₀ V m₀ u k j ω'|},
          fabianProjArray μ α Φ₀ V m₀ u k j ω ^ 2 ∂P := by
    rw [← hfilter, Finset.sum_filter]
    refine Finset.sum_congr rfl fun j _ ↦ ?_
    split_ifs with hj
    · rfl
    · have hemp : {ω' : Ω | ε < |fabianProjArray μ α Φ₀ V m₀ u k j ω'|} = ∅ := by
        ext ω'; simp [fabianProjArray, hj, not_lt.mpr hε.le]
      rw [hemp, setIntegral_empty]
  have hswap :
      (∑ j ∈ Finset.Icc m₀ k,
        (K₁ * ∑ i : Fin n, fabianStepWeight α (μ i) j k * (j : ℝ) ^ (-α)) * g j) =
      K₁ * ∑ i : Fin n, ∑ j ∈ Finset.Icc m₀ k,
        fabianStepWeight α (μ i) j k * (j : ℝ) ^ (-α) * g j := by
    simp only [Finset.mul_sum, Finset.sum_mul]; rw [Finset.sum_comm]
    exact Finset.sum_congr rfl fun i _ ↦ Finset.sum_congr rfl fun j _ ↦ by ring
  rw [hrange_eq]
  exact (Finset.sum_le_sum fun j hj ↦
    fabianProjArray_term_integral_le hα hμ hm₀ hm₀_le Φ₀ hV_meas hV_mem u hε hj).trans_eq hswap

private lemma tendstoInDistribution_add_deterministic_drift
    {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P] {n : ℕ}
    {M : ℕ → Ω → EuclideanSpace ℝ (Fin n)} {b : ℕ → EuclideanSpace ℝ (Fin n)}
    {m_lim : EuclideanSpace ℝ (Fin n)} {S_lim : Matrix (Fin n) (Fin n) ℝ}
    (hS_lim : S_lim.PosSemidef)
    (hM_clt : TendstoInDistribution M atTop id (fun _ ↦ P) (multivariateGaussian 0 S_lim))
    (hb_lim : Tendsto b atTop (𝓝 m_lim)) :
    TendstoInDistribution (fun k ω ↦ M k ω + b k) atTop id (fun _ ↦ P)
      (multivariateGaussian m_lim S_lim) := by
  have hcomp := hM_clt.continuous_comp (g := fun z : EuclideanSpace ℝ (Fin n) ↦ z + m_lim)
    (continuous_id.add continuous_const)
  have hmap : (multivariateGaussian (0 : EuclideanSpace ℝ (Fin n)) S_lim).map
      (fun z ↦ z + m_lim) = (multivariateGaussian m_lim S_lim).map id := by
    have h1 := TauCeti.Probability.map_add_smul_multivariateGaussian
      (0 : EuclideanSpace ℝ (Fin n)) hS_lim m_lim 1
    rw [show (fun z : EuclideanSpace ℝ (Fin n) ↦ m_lim + (1 : ℝ) • z) = fun z ↦ z + m_lim from
      by ext z; simp [add_comm], one_smul, add_zero, one_pow, one_smul] at h1
    rw [h1, Measure.map_id]
  have hM_shift : TendstoInDistribution (fun k ω ↦ M k ω + m_lim) atTop id (fun _ ↦ P)
      (multivariateGaussian m_lim S_lim) :=
    hcomp.congr_map hcomp.forall_aemeasurable aemeasurable_id (.of_forall fun _ ↦ rfl) hmap
  have hW_prob : ∀ ε > 0, Tendsto (fun k ↦ P.real {ω : Ω | ε ≤ ‖b k - m_lim‖}) atTop (𝓝 0) :=
    fun ε hε ↦ tendsto_const_nhds.congr'
      (((tendsto_iff_norm_sub_tendsto_zero.mp hb_lim).eventually (gt_mem_nhds hε)).mono fun k hk ↦
        by simp [show {ω : Ω | ε ≤ ‖b k - m_lim‖} = ∅ from by ext _; simp [not_le.mpr hk]])
  have hadd := hM_shift.add_of_tendstoInMeasure_zero (fun _ ↦ aemeasurable_const) hW_prob
  rwa [show (fun k ω ↦ (M k ω + m_lim) + (b k - m_lim)) = fun k ω ↦ M k ω + b k from by
    ext k ω i; simp only [PiLp.add_apply, PiLp.sub_apply]; ring] at hadd

private noncomputable def fabianMartingalePart {Ω : Type*} {n : ℕ} (μ : Fin n → ℝ) (α : ℝ)
    (Φ₀ : Matrix (Fin n) (Fin n) ℝ) (V : ℕ → Ω → EuclideanSpace ℝ (Fin n)) (m₀ : ℕ)
    (k : ℕ) (ω : Ω) : EuclideanSpace ℝ (Fin n) :=
  WithLp.toLp 2 fun i ↦
    ∑ j ∈ Finset.Icc m₀ k, fabianStepWeight α (μ i) j k * (j : ℝ) ^ (-α / 2) *
      (Φ₀ *ᵥ (V j ω).ofLp) i

private lemma fabian_M_clt {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]
    {ℱ : Filtration ℕ ‹MeasurableSpace Ω›} {n : ℕ} {α : ℝ} (hα : 0 < α) (hα1 : α ≤ 1)
    {μ : Fin n → ℝ} (hμ : ∀ i, 0 < μ i) {m₀ : ℕ} (hm₀ : 1 ≤ m₀)
    (hm₀_le : ∀ i, (m₀ : ℝ) ^ (-α) * μ i ≤ 1 / 2)
    (Φ₀ : Matrix (Fin n) (Fin n) ℝ) {V : ℕ → Ω → EuclideanSpace ℝ (Fin n)}
    (hV_meas : ∀ k, StronglyMeasurable[ℱ (k + 1)] (V k)) (hV_mem : ∀ k, MemLp (V k) 2 P)
    (hV_cond : ∀ k, P[V k | ℱ k] =ᵐ[P] 0) {S : Matrix (Fin n) (Fin n) ℝ}
    (hS : S.PosSemidef)
    (hV_quad : ∀ u : EuclideanSpace ℝ (Fin n), ∀ ε > 0, Tendsto (fun k ↦ P.real {ω | ε ≤
      |rowPredictableQuadVar (fabianProjArray μ α Φ₀ V m₀ u) (fun _ ↦ ℱ) (fun k ↦ k + 1)
        (fun _ ↦ P) k ω - u.ofLp ⬝ᵥ S.mulVec u.ofLp|}) atTop (𝓝 0))
    (hV_lind : ∀ r > 0, Tendsto (fun k : ℕ ↦ ∫ ω,
      if r * (k : ℝ) ^ α ≤ ‖V k ω‖ ^ 2 then ‖V k ω‖ ^ 2 else 0 ∂P) atTop (𝓝 0)) :
    TendstoInDistribution (fabianMartingalePart μ α Φ₀ V m₀) atTop id (fun _ ↦ P)
      (multivariateGaussian 0 S) := by
  have hM_meas : ∀ k, AEMeasurable (fabianMartingalePart μ α Φ₀ V m₀ k) P := fun k ↦ by
    have hsm : StronglyMeasurable (fabianMartingalePart μ α Φ₀ V m₀ k) := by
      rw [stronglyMeasurable_iff_measurable]
      refine (PiLp.continuous_toLp 2 (fun _ : Fin n ↦ ℝ)).measurable.comp
        (measurable_pi_iff.mpr fun i ↦ Finset.measurable_sum _ fun j _ ↦ ?_)
      have hVj : Measurable (fun ω ↦ (Φ₀ *ᵥ (V j ω).ofLp) i) := by
        simp only [Matrix.mulVec, dotProduct]
        exact Finset.measurable_sum Finset.univ fun l _ ↦
          measurable_const.mul ((EuclideanSpace.proj (𝕜 := ℝ) l).continuous.measurable.comp
            ((hV_meas j).mono (ℱ.le (j + 1))).measurable)
      exact measurable_const.mul hVj
    exact hsm.aemeasurable
  rw [tendstoInDistribution_multivariateGaussian_iff hS hM_meas HasLaw.id]
  intro u; rw [inner_zero_left]
  let v_u : ℝ≥0 := NNReal.mk (u.ofLp ⬝ᵥ S.mulVec u.ofLp) (hS.dotProduct_mulVec_nonneg u.ofLp)
  have hclt_u :=
    (fabianProjArray_isMartingaleDiffArray μ α Φ₀ hV_meas hV_mem hV_cond m₀
      u).tendstoInDistribution_sum_of_uncondLindeberg (v := v_u) (hV_quad u)
      (fabianProjArray_uncondLindeberg hα hα1 hμ hm₀ hm₀_le Φ₀ hV_meas hV_mem hV_lind u)
      (HasLaw.id (μ := gaussianReal 0 v_u))
  exact hclt_u.congr'
    (fun k ↦ (continuous_id.inner continuous_const).aemeasurable.comp_aemeasurable (hM_meas k))
    (Eventually.of_forall fun k ↦ ae_of_all P fun ω ↦ fabianProjArray_sum μ α Φ₀ V m₀ k u ω)
    (ae_eq_refl id)

/-- **Fabian's deterministic diagonal martingale-array central limit theorem**:
let `V : ℕ → Ω → EuclideanSpace ℝ (Fin n)` be an adapted square-integrable martingale difference
sequence (`P[V k | ℱ k] =ᵐ[P] 0`) whose conditional covariances
`P[fun ω' ↦ V k ω' i * V k ω' j | ℱ k]` converge `P`-almost everywhere to `SigmaV i j`
(`SigmaV.PosSemidef`), and which satisfies the unconditional Lindeberg condition
`∀ r > 0, Tendsto (fun k : ℕ ↦ ∫ ω, if r * (k : ℝ) ^ α ≤ ‖V k ω‖ ^ 2 then ‖V k ω‖ ^ 2 else 0 ∂P)`
`atTop (𝓝 0)`.
Then for any `0 < α ≤ 1`, positive diagonal damping rates `μ : Fin n → ℝ` with
`(m₀ : ℝ) ^ (-α) * μ i ≤ 1 / 2` (`1 ≤ m₀`), deterministic matrix `Φ₀`, and deterministic vector
`T₀`, the diagonal iterates `fabianDiagIter μ α Φ₀ T₀ V m₀` converge in distribution to
`multivariateGaussian (WithLp.toLp 2 fun i ↦ (μ i)⁻¹ * T₀ i)`
`(cauchyWeightedMatrix (Φ₀ * SigmaV * Φ₀ᵀ) μ)`. -/
theorem fabian_diagonal_array_tendstoInDistribution
    {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]
    {ℱ : Filtration ℕ ‹MeasurableSpace Ω›} {n : ℕ} {α : ℝ} (hα : 0 < α) (hα1 : α ≤ 1)
    {μ : Fin n → ℝ} (hμ : ∀ i, 0 < μ i) {m₀ : ℕ} (hm₀ : 1 ≤ m₀)
    (hm₀_le : ∀ i, (m₀ : ℝ) ^ (-α) * μ i ≤ 1 / 2)
    (Φ₀ : Matrix (Fin n) (Fin n) ℝ) (T₀ : EuclideanSpace ℝ (Fin n))
    {V : ℕ → Ω → EuclideanSpace ℝ (Fin n)}
    (hV_meas : ∀ k, StronglyMeasurable[ℱ (k + 1)] (V k))
    (hV_mem : ∀ k, MemLp (V k) 2 P)
    (hV_cond : ∀ k, P[V k | ℱ k] =ᵐ[P] 0)
    {SigmaV : Matrix (Fin n) (Fin n) ℝ} (hSigmaV : SigmaV.PosSemidef)
    (hV_cov : ∀ i j, ∀ᵐ ω ∂P,
      Tendsto (fun k ↦ P[fun ω' ↦ V k ω' i * V k ω' j | ℱ k] ω) atTop (𝓝 (SigmaV i j)))
    (hV_lind : ∀ r > 0, Tendsto (fun k : ℕ ↦ ∫ ω,
      if r * (k : ℝ) ^ α ≤ ‖V k ω‖ ^ 2 then ‖V k ω‖ ^ 2 else 0 ∂P) atTop (𝓝 0)) :
    TendstoInDistribution (fabianDiagIter μ α Φ₀ T₀ V m₀) atTop id (fun _ ↦ P)
      (multivariateGaussian (WithLp.toLp 2 fun i ↦ (μ i)⁻¹ * T₀ i)
        (cauchyWeightedMatrix (Φ₀ * SigmaV * Φ₀ᵀ) μ)) := by
  have hQ_psd : (Φ₀ * SigmaV * Φ₀ᵀ).PosSemidef := by
    simpa only [Matrix.conjTranspose_eq_transpose_of_trivial] using
      hSigmaV.mul_mul_conjTranspose_same Φ₀
  have hS_lim : (cauchyWeightedMatrix (Φ₀ * SigmaV * Φ₀ᵀ) μ).PosSemidef :=
    posSemidef_cauchyWeightedMatrix hQ_psd hμ
  have hM_clt := fabian_M_clt hα hα1 hμ hm₀ hm₀_le Φ₀ hV_meas hV_mem hV_cond hS_lim
    (fun u ↦ fabianProjArray_quadVar_prob hα hα1 hμ hm₀ hm₀_le Φ₀ hV_mem hV_cov u) hV_lind
  have hb_lim : Tendsto (fun k ↦ WithLp.toLp 2 fun i ↦
      (∑ j ∈ Finset.Icc m₀ k, fabianStepWeight α (μ i) j k * (j : ℝ) ^ (-α)) * T₀ i)
      atTop (𝓝 (WithLp.toLp 2 fun i ↦ (μ i)⁻¹ * T₀ i)) :=
    (PiLp.continuous_toLp 2 (fun _ : Fin n ↦ ℝ)).continuousAt.tendsto.comp
      (tendsto_pi_nhds.mpr fun i ↦
        (tendsto_sum_fabianStepWeight_mul_rpow hα hα1 (hμ i) hm₀ (hm₀_le i)).mul_const (T₀ i))
  have hMb_clt := tendstoInDistribution_add_deterministic_drift hS_lim hM_clt hb_lim
  have hZ_meas : ∀ k, AEMeasurable (fabianDiagIter μ α Φ₀ T₀ V m₀ k) P :=
    fun k ↦ (stronglyMeasurable_fabianDiagIter μ α Φ₀ T₀
      (fun j ↦ (hV_meas j).mono (ℱ.le (j + 1))) m₀ k).aemeasurable
  have hZ_succ_clt : TendstoInDistribution (fun k ↦ fabianDiagIter μ α Φ₀ T₀ V m₀ (k + 1)) atTop
      id (fun _ ↦ P)
      (multivariateGaussian (WithLp.toLp 2 fun i ↦ (μ i)⁻¹ * T₀ i)
        (cauchyWeightedMatrix (Φ₀ * SigmaV * Φ₀ᵀ) μ)) := by
    refine hMb_clt.congr' (fun k ↦ hZ_meas (k + 1))
      ((eventually_ge_atTop m₀).mono fun k hk ↦ ae_of_all P fun ω ↦ ?_) (ae_eq_refl id)
    rw [fabianDiagIter_succ_unroll μ α Φ₀ T₀ V hk ω]; ext i
    simp only [PiLp.add_apply, fabianMartingalePart, Finset.sum_mul, ← Finset.sum_add_distrib]
    exact Finset.sum_congr rfl fun j _ ↦ by ring
  exact ⟨hZ_meas, aemeasurable_id, (tendsto_add_atTop_iff_nat 1).mp hZ_succ_clt.tendsto⟩

/-! ### 5. Non-Vacuity Witness on `(ℕ → ℝ)` and `EuclideanSpace ℝ (Fin 2)` -/

section Witnesses

/-- Active `[Nontrivial]` non-vacuity witness on `(ℕ → ℝ)` and `EuclideanSpace ℝ (Fin 2)` for
`ProbabilityTheory.fabian_diagonal_array_tendstoInDistribution`: with subharmonic step-size
exponent `α = 1 / 2`, distinct positive damping rates `μ = ![1 / 4, 1 / 2]`, nonzero drift `T₀`,
and Rademacher coordinate martingale differences `V k ω = WithLp.toLp 2 ![ω k, 2 * ω k]`,
`fabianDiagIter` converges in distribution to the corresponding bivariate Gaussian law. -/
theorem exists_fabianDiagIter_tendstoInDistribution_witness :
    Nontrivial (EuclideanSpace ℝ (Fin 2)) ∧
      ∃ (P : ProbabilityMeasure (ℕ → ℝ))
        (ℱ : Filtration ℕ (inferInstance : MeasurableSpace (ℕ → ℝ)))
        (μ : Fin 2 → ℝ) (Φ₀ : Matrix (Fin 2) (Fin 2) ℝ)
        (T₀ : EuclideanSpace ℝ (Fin 2)) (V : ℕ → (ℕ → ℝ) → EuclideanSpace ℝ (Fin 2))
        (SigmaV : Matrix (Fin 2) (Fin 2) ℝ),
        (∀ i, 0 < μ i) ∧ (∀ i, ((1 : ℕ) : ℝ) ^ (-(1 / 2 : ℝ)) * μ i ≤ 1 / 2) ∧
        (∀ k, StronglyMeasurable[ℱ (k + 1)] (V k)) ∧
        (∀ k, (P : Measure (ℕ → ℝ))[V k | ℱ k] =ᵐ[(P : Measure (ℕ → ℝ))] 0) ∧
        SigmaV.PosSemidef ∧
        TendstoInDistribution (fabianDiagIter μ (1 / 2) Φ₀ T₀ V 1) atTop id
          (fun _ ↦ (P : Measure (ℕ → ℝ)))
          (multivariateGaussian (WithLp.toLp 2 fun i ↦ (μ i)⁻¹ * T₀ i)
            (cauchyWeightedMatrix (Φ₀ * SigmaV * Φ₀ᵀ) μ)) := by
  let P₀ : Measure (ℕ → ℝ) := Measure.infinitePi fun _ : ℕ ↦ TauCeti.Probability.rademacherMeasure
  let X : ℕ → (ℕ → ℝ) → ℝ := fun j ω ↦ ω j
  have hX_sm (j : ℕ) : StronglyMeasurable (X j) := (measurable_pi_apply j).stronglyMeasurable
  have hind : iIndepFun X P₀ := iIndepFun_infinitePi
    (P := fun _ : ℕ ↦ TauCeti.Probability.rademacherMeasure) (X := fun _ (x : ℝ) ↦ x)
    fun _ ↦ measurable_id
  have hmp (j : ℕ) : MeasurePreserving (X j) P₀ TauCeti.Probability.rademacherMeasure :=
    measurePreserving_eval_infinitePi (fun _ : ℕ ↦ TauCeti.Probability.rademacherMeasure) j
  let ℱnat : Filtration ℕ inferInstance := Filtration.natural X hX_sm
  let ℱ : Filtration ℕ inferInstance :=
    { seq := fun j ↦ match j with | 0 => ⊥ | j + 1 => ℱnat j
      mono' := fun i j hij ↦ by
        cases i with | zero => exact bot_le | succ i =>
          cases j with | zero => omega | succ j => exact ℱnat.mono (Nat.le_of_succ_le_succ hij)
      le' := fun j ↦ by cases j with | zero => exact bot_le | succ j => exact ℱnat.le j }
  have hX_sq_ae (j : ℕ) : ∀ᵐ ω ∂P₀, X j ω ^ 2 = 1 :=
    (TauCeti.Probability.ae_eq_one_or_eq_neg_one_of_map_eq_rademacherMeasure (hmp j).map_eq).mono
      fun _ hω ↦ by rcases hω with h | h <;> simp [h]
  have hX_int (j : ℕ) : Integrable (X j) P₀ := (integrable_map_measure
    measurable_id.aestronglyMeasurable (measurable_pi_apply j).aemeasurable).mp
    ((hmp j).map_eq ▸ TauCeti.Probability.integrable_rademacherMeasure _)
  have hX_mean (j : ℕ) : ∫ ω, X j ω ∂P₀ = 0 := by
    have hm := integral_map (μ := P₀) (φ := X j) (measurable_pi_apply j).aemeasurable
      (f := fun u : ℝ ↦ u) measurable_id.aestronglyMeasurable
    rw [(hmp j).map_eq] at hm
    exact hm.symm.trans TauCeti.Probability.integral_id_rademacherMeasure
  have hX_cond (j : ℕ) : P₀[X j | ℱ j] =ᵐ[P₀] 0 := by
    cases j with
    | zero => change P₀[X 0 | ⊥] =ᵐ[P₀] 0; rw [condExp_bot, hX_mean 0]; rfl
    | succ j =>
      change P₀[X (j + 1) | ℱnat j] =ᵐ[P₀] 0
      refine (hind.condExp_natural_ae_eq_of_lt hX_sm (Nat.lt_succ_self j)).trans ?_
      simp only [hX_mean (j + 1)]; rfl
  let μ : Fin 2 → ℝ := ![1 / 4, 1 / 2]
  let Φ₀ : Matrix (Fin 2) (Fin 2) ℝ := !![1, 1; 0, 1]
  let T₀ : EuclideanSpace ℝ (Fin 2) := WithLp.toLp 2 ![1, -1]
  let c : Fin 2 → ℝ := ![1, 2]
  let L : ℝ →L[ℝ] EuclideanSpace ℝ (Fin 2) :=
    (ContinuousLinearMap.id ℝ ℝ).smulRight (WithLp.toLp 2 c)
  have hL_app : ∀ (x : ℝ) (i : Fin 2), L x i = x * c i := fun _ _ ↦ rfl
  let V : ℕ → (ℕ → ℝ) → EuclideanSpace ℝ (Fin 2) := fun k ↦ L ∘ X k
  let SigmaV : Matrix (Fin 2) (Fin 2) ℝ := Matrix.vecMulVec c c
  have hμ_pos : ∀ i : Fin 2, 0 < μ i := fun i ↦ by fin_cases i <;> norm_num [μ]
  have hμ_le : ∀ i : Fin 2, ((1 : ℕ) : ℝ) ^ (-(1 / 2 : ℝ)) * μ i ≤ 1 / 2 :=
    fun i ↦ by fin_cases i <;> norm_num [μ]
  have hSigmaV : SigmaV.PosSemidef := by
    rw [Matrix.posSemidef_iff_dotProduct_mulVec]
    refine ⟨by ext i j; simp [SigmaV, Matrix.vecMulVec, mul_comm], fun x ↦ ?_⟩
    simp only [star_trivial, dotProduct, Matrix.mulVec, SigmaV, Matrix.vecMulVec, Matrix.of_apply]
    have hsq : (∑ i : Fin 2, x i * ∑ j : Fin 2, (c i * c j) * x j) =
        (∑ i : Fin 2, c i * x i) ^ 2 := by simp only [Fin.sum_univ_two]; ring
    rw [hsq]; exact sq_nonneg _
  have hV_meas : ∀ k : ℕ, StronglyMeasurable[ℱ (k + 1)] (V k) := fun k ↦
    L.continuous.comp_stronglyMeasurable (((comap_measurable (X k)).mono
      (le_iSup₂ (f := fun i (_ : i ≤ k) ↦
        MeasurableSpace.comap (X i) (inferInstance : MeasurableSpace ℝ)) k le_rfl)
      le_rfl).stronglyMeasurable)
  have hV_norm_sq : ∀ k : ℕ, ∀ᵐ ω ∂P₀, ‖V k ω‖ ^ 2 = 5 := fun k ↦
    (hX_sq_ae k).mono fun ω hω ↦ by
      rw [EuclideanSpace.norm_sq_eq]
      simp only [V, Function.comp_apply, hL_app, c, Fin.sum_univ_two, Real.norm_eq_abs, sq_abs,
        Fin.isValue, Matrix.cons_val_zero, Matrix.cons_val_one]
      nlinarith
  have hV_mem : ∀ k : ℕ, MemLp (V k) 2 P₀ := fun k ↦ by
    have hsm : StronglyMeasurable (V k) := (hV_meas k).mono (ℱ.le (k + 1))
    rw [← memLp_norm_iff hsm.aestronglyMeasurable]
    exact (memLp_two_iff_integrable_sq hsm.norm.aestronglyMeasurable).mpr
      ((integrable_const (5 : ℝ)).congr ((hV_norm_sq k).mono fun _ h ↦ h.symm))
  have hV_cond : ∀ k : ℕ, P₀[V k | ℱ k] =ᵐ[P₀] 0 := fun k ↦
    (L.comp_condExp_comm (hX_int k)).symm.trans
      ((hX_cond k).mono fun _ hω ↦ by simp [Function.comp_apply, hω])
  have hV_cov : ∀ i j : Fin 2, ∀ᵐ ω ∂P₀,
      Tendsto (fun k ↦ P₀[fun ω' ↦ V k ω' i * V k ω' j | ℱ k] ω)
        atTop (𝓝 (SigmaV i j)) := fun i j ↦ by
    have hall : ∀ k : ℕ, ∀ᵐ ω ∂P₀,
        P₀[fun ω' ↦ V k ω' i * V k ω' j | ℱ k] ω = SigmaV i j := fun k ↦ by
      filter_upwards [condExp_congr_ae (m := ℱ k)
        ((hX_sq_ae k).mono fun ω' hω' ↦ calc (X k ω' * c i) * (X k ω' * c j)
          _ = c i * c j * X k ω' ^ 2 := by ring
          _ = c i * c j := by rw [hω', mul_one])] with ω hω
      rwa [condExp_const (ℱ.le k)] at hω
    exact (ae_all_iff.mpr hall).mono fun ω hω ↦ tendsto_const_nhds.congr fun k ↦ (hω k).symm
  have hV_lind : ∀ r > 0, Tendsto (fun k : ℕ ↦ ∫ ω,
      if r * (k : ℝ) ^ (1 / 2 : ℝ) ≤ ‖V k ω‖ ^ 2 then ‖V k ω‖ ^ 2 else 0 ∂P₀)
      atTop (𝓝 0) := fun r hr ↦ by
    refine tendsto_const_nhds.congr' ((((tendsto_rpow_atTop (by norm_num : (0 : ℝ) < 1 / 2)).comp
      tendsto_natCast_atTop_atTop).const_mul_atTop hr).eventually_gt_atTop 5 |>.mono fun k hk ↦ ?_)
    dsimp only [Function.comp_apply] at hk
    have hae0 : (fun ω ↦ if r * (k : ℝ) ^ (1 / 2 : ℝ) ≤ ‖V k ω‖ ^ 2 then ‖V k ω‖ ^ 2 else 0) =ᵐ[P₀]
        0 := by filter_upwards [hV_norm_sq k] with ω hω; rw [hω, ite_eq_right (not_le.mpr hk)]; rfl
    dsimp only; rw [integral_congr_ae hae0]; exact (integral_zero _ _).symm
  have hclt := fabian_diagonal_array_tendstoInDistribution (by norm_num) (by norm_num)
    hμ_pos le_rfl hμ_le Φ₀ T₀ hV_meas hV_mem hV_cond hSigmaV hV_cov hV_lind
  exact ⟨inferInstance, ⟨P₀, inferInstance⟩, ℱ, μ, Φ₀, T₀, V, SigmaV,
    hμ_pos, hμ_le, hV_meas, hV_cond, hSigmaV, hclt⟩

end Witnesses

end DiagonalArrayCLT

end ProbabilityTheory
