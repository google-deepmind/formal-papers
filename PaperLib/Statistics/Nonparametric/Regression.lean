module

public import Mathlib.Probability.Distributions.Binomial

import TauCeti.Probability.Distributions.Binomial.Basic

/-!
# Local-Weight Nonparametric Regression, Stone's Criterion, and Metric-Space Nadaraya--Watson Risk

Finite-sample linear smoothers, metric-space Nadaraya--Watson kernel regression estimators, Stone's
asymptotic local-weight criterion for pointwise $L^2$-consistency, binomial reciprocal-moment and
empty-cell bounds via `TauCeti.Probability.iIndepFun.hasLaw_sum_bernoulli`, and distribution-free
random-design Nadaraya--Watson mean squared error bounds and minimax rates on pseudo-metric spaces.

## Main declarations

- `ProbabilityTheory.linearSmoother`, `ProbabilityTheory.nadarayaWatsonDenom`,
  `ProbabilityTheory.nadarayaWatsonWeight`, `ProbabilityTheory.nadarayaWatsonEstimator`,
  `ProbabilityTheory.integral_linearSmoother_sub_sq`: linear smoother, Nadaraya--Watson regression
  estimator, and fixed-design bias--variance MSE identity.
- `ProbabilityTheory.IsStoneWeightSeq`,
  `ProbabilityTheory.tendsto_mse_linearSmoother_of_isStoneWeightSeq`: Stone's local-weight
  conditions and pointwise $L^2$-consistency theorem.
- `ProbabilityTheory.eventCount`, `ProbabilityTheory.eventCountRecip`,
  `ProbabilityTheory.integral_eventCountRecip_le`, `ProbabilityTheory.localBallCount`,
  `ProbabilityTheory.localBallCountRecip`, `ProbabilityTheory.mse_nadarayaWatsonEstimator_fixed_le`,
  `ProbabilityTheory.mse_nadarayaWatsonEstimator_prod_le`,
  `ProbabilityTheory.mse_nadarayaWatsonEstimator_prod_le_minimax`: binomial reciprocal moments and
  distribution-free random-design Nadaraya--Watson minimax MSE rates.

## References

* Leonardo Cella, Ryan Martin, *Validity, consonant plausibility measures, and conformal
  prediction*, arXiv:2001.09225 (2020) (source licensed under CC BY 4.0).
-/

@[expose] public section

open Filter MeasureTheory Topology
open scoped ENNReal NNReal ProbabilityTheory unitInterval

namespace ProbabilityTheory

section LinearSmootherDefs
variable {κ : Type*} [Fintype κ]

/-- Finite-sample linear smoother $\hat{m}_{\mathrm{lin}}(w, y) = \sum_{i \in \kappa} w_i y_i$. -/
def linearSmoother (w y : κ → ℝ) : ℝ := ∑ i, w i * y i

/-- Unfolding lemma for `linearSmoother`. -/
lemma linearSmoother_def (w : κ → ℝ) : linearSmoother w = fun y ↦ ∑ i, w i * y i := rfl

/-- Pointwise evaluation of `linearSmoother`. -/
@[simp, grind =] lemma linearSmoother_apply (w y : κ → ℝ) : linearSmoother w y = ∑ i, w i * y i :=
  rfl

/-- Reindexing weights and responses along an equivalence preserves `linearSmoother`. -/
lemma linearSmoother_comp_equiv {κ' : Type*} [Fintype κ'] (e : κ' ≃ κ) (w y : κ → ℝ) :
    linearSmoother (w ∘ e) (y ∘ e) = linearSmoother w y := e.sum_comp fun i ↦ w i * y i

/-- Over an empty index set, `linearSmoother` evaluates to $0$. -/
@[grind =] lemma linearSmoother_of_isEmpty [IsEmpty κ] (w y : κ → ℝ) : linearSmoother w y = 0 := by
  simp
end LinearSmootherDefs

section NadarayaWatsonDefs
variable {α κ : Type*} [PseudoMetricSpace α] [Fintype κ]

/-- Nadaraya--Watson denominator $S_{K, h}(x; z) = \sum_{i \in \kappa} K(d(z, x_i) / h)$ for
$h \in \mathbb{R}$. -/
noncomputable def nadarayaWatsonDenom (K : ℝ → ℝ) (h : ℝ) (x : κ → α) (z : α) : ℝ :=
  ∑ i, K (dist z (x i) / h)

/-- Unfolding lemma for `nadarayaWatsonDenom`. -/
lemma nadarayaWatsonDenom_def (K : ℝ → ℝ) (h : ℝ) (x : κ → α) :
    nadarayaWatsonDenom K h x = fun z ↦ ∑ i, K (dist z (x i) / h) := rfl

/-- Pointwise evaluation of `nadarayaWatsonDenom`. -/
@[simp, grind =] lemma nadarayaWatsonDenom_apply (K : ℝ → ℝ) (h : ℝ) (x : κ → α) (z : α) :
    nadarayaWatsonDenom K h x z = ∑ i, K (dist z (x i) / h) := rfl

/-- Reindexing design points along an equivalence preserves `nadarayaWatsonDenom`. -/
lemma nadarayaWatsonDenom_comp_equiv {κ' : Type*} [Fintype κ'] (e : κ' ≃ κ)
    (K : ℝ → ℝ) (h : ℝ) (x : κ → α) (z : α) :
    nadarayaWatsonDenom K h (x ∘ e) z = nadarayaWatsonDenom K h x z :=
  e.sum_comp fun i ↦ K (dist z (x i) / h)

/-- Nadaraya--Watson normalized local weight $W_{K, h, i}(x; z)$, guarded to $0$ when
$S_{K, h}(x; z) = 0$. -/
noncomputable def nadarayaWatsonWeight (K : ℝ → ℝ) (h : ℝ) (x : κ → α) (z : α) (i : κ) : ℝ :=
  if nadarayaWatsonDenom K h x z = 0 then 0
  else K (dist z (x i) / h) / nadarayaWatsonDenom K h x z

/-- Unfolding lemma for `nadarayaWatsonWeight`. -/
lemma nadarayaWatsonWeight_def (K : ℝ → ℝ) (h : ℝ) (x : κ → α) (z : α) :
    nadarayaWatsonWeight K h x z = fun i ↦ if nadarayaWatsonDenom K h x z = 0 then 0
      else K (dist z (x i) / h) / nadarayaWatsonDenom K h x z := rfl

/-- Pointwise evaluation of `nadarayaWatsonWeight`. -/
@[grind =] lemma nadarayaWatsonWeight_apply (K : ℝ → ℝ) (h : ℝ) (x : κ → α) (z : α) (i : κ) :
    nadarayaWatsonWeight K h x z i = if nadarayaWatsonDenom K h x z = 0 then 0
      else K (dist z (x i) / h) / nadarayaWatsonDenom K h x z := rfl

/-- When `nadarayaWatsonDenom K h x z = 0`, every `nadarayaWatsonWeight` vanishes. -/
lemma nadarayaWatsonWeight_of_eq_zero {K : ℝ → ℝ} {h : ℝ} {x : κ → α} {z : α}
    (h0 : nadarayaWatsonDenom K h x z = 0) (i : κ) :
    nadarayaWatsonWeight K h x z i = 0 := by rw [nadarayaWatsonWeight_apply, h0]; simp

/-- When `nadarayaWatsonDenom K h x z ≠ 0`, `nadarayaWatsonWeight` equals the normalized ratio. -/
lemma nadarayaWatsonWeight_of_ne_zero {K : ℝ → ℝ} {h : ℝ} {x : κ → α} {z : α}
    (hne : nadarayaWatsonDenom K h x z ≠ 0) (i : κ) :
    nadarayaWatsonWeight K h x z i = K (dist z (x i) / h) / nadarayaWatsonDenom K h x z := by
  rw [nadarayaWatsonWeight_apply]; exact ite_eq_right_iff.mpr fun h0 ↦ absurd h0 hne

/-- Metric-space Nadaraya--Watson estimator $\sum_i W_{K, h, i}(x; z) y_i$. -/
noncomputable def nadarayaWatsonEstimator (K : ℝ → ℝ) (h : ℝ) (x : κ → α) (y : κ → ℝ) (z : α) :
    ℝ := linearSmoother (nadarayaWatsonWeight K h x z) y

/-- Unfolding lemma for `nadarayaWatsonEstimator`. -/
lemma nadarayaWatsonEstimator_def (K : ℝ → ℝ) (h : ℝ) (x : κ → α) (y : κ → ℝ) :
    nadarayaWatsonEstimator K h x y = fun z ↦ linearSmoother (nadarayaWatsonWeight K h x z) y :=
  rfl

/-- Pointwise evaluation of `nadarayaWatsonEstimator`. -/
@[grind =] lemma nadarayaWatsonEstimator_apply (K : ℝ → ℝ) (h : ℝ) (x : κ → α) (y : κ → ℝ) (z : α) :
    nadarayaWatsonEstimator K h x y z = linearSmoother (nadarayaWatsonWeight K h x z) y := rfl

/-- Reindexing covariates and responses along an equivalence preserves `nadarayaWatsonEstimator`. -/
lemma nadarayaWatsonEstimator_comp_equiv {κ' : Type*} [Fintype κ'] (e : κ' ≃ κ)
    (K : ℝ → ℝ) (h : ℝ) (x : κ → α) (y : κ → ℝ) (z : α) :
    nadarayaWatsonEstimator K h (x ∘ e) (y ∘ e) z = nadarayaWatsonEstimator K h x y z := by
  rw [nadarayaWatsonEstimator_apply, nadarayaWatsonEstimator_apply,
    show nadarayaWatsonWeight K h (x ∘ e) z = nadarayaWatsonWeight K h x z ∘ e by
      ext i; simp only [nadarayaWatsonWeight_apply, Function.comp_apply,
        nadarayaWatsonDenom_comp_equiv], linearSmoother_comp_equiv]

/-- When `nadarayaWatsonDenom K h x z = 0`, `nadarayaWatsonEstimator K h x y z = 0`. -/
theorem nadarayaWatsonEstimator_of_denom_eq_zero {K : ℝ → ℝ} {h : ℝ} {x : κ → α} {z : α}
    (y : κ → ℝ) (h0 : nadarayaWatsonDenom K h x z = 0) :
    nadarayaWatsonEstimator K h x y z = 0 := by
  rw [nadarayaWatsonEstimator_apply, linearSmoother_apply]
  exact Finset.sum_eq_zero fun i _ ↦ by rw [nadarayaWatsonWeight_of_eq_zero h0, zero_mul]

/-- When `nadarayaWatsonDenom K h x z ≠ 0`, `nadarayaWatsonEstimator` is the normalized ratio. -/
theorem nadarayaWatsonEstimator_of_denom_ne_zero {K : ℝ → ℝ} {h : ℝ} {x : κ → α} {z : α}
    (y : κ → ℝ) (hne : nadarayaWatsonDenom K h x z ≠ 0) :
    nadarayaWatsonEstimator K h x y z =
      (∑ i, K (dist z (x i) / h) * y i) / nadarayaWatsonDenom K h x z := by
  rw [nadarayaWatsonEstimator_apply, linearSmoother_apply, Finset.sum_div]
  exact Finset.sum_congr rfl fun i _ ↦ by
    rw [nadarayaWatsonWeight_of_ne_zero hne, div_mul_eq_mul_div]

/-- Quotient representation of `nadarayaWatsonEstimator` with explicit zero-denominator guard. -/
theorem nadarayaWatsonEstimator_eq_ite (K : ℝ → ℝ) (h : ℝ) (x : κ → α) (y : κ → ℝ) (z : α) :
    nadarayaWatsonEstimator K h x y z = if nadarayaWatsonDenom K h x z = 0 then 0
      else (∑ i, K (dist z (x i) / h) * y i) / nadarayaWatsonDenom K h x z := by
  split_ifs with h0
  · exact nadarayaWatsonEstimator_of_denom_eq_zero y h0
  · exact nadarayaWatsonEstimator_of_denom_ne_zero y h0

/-- Whenever `nadarayaWatsonDenom K h x z ≠ 0`, the Nadaraya--Watson weights sum to $1$. -/
theorem sum_nadarayaWatsonWeight_eq_one {K : ℝ → ℝ} {h : ℝ} {x : κ → α} {z : α}
    (hne : nadarayaWatsonDenom K h x z ≠ 0) : ∑ i, nadarayaWatsonWeight K h x z i = 1 := by
  rw [Finset.sum_congr rfl fun i _ ↦ nadarayaWatsonWeight_of_ne_zero hne i, ← Finset.sum_div,
    ← nadarayaWatsonDenom_apply, div_self hne]

/-- Constant-shift equivariance of `nadarayaWatsonEstimator` when the denominator is nonzero. -/
theorem nadarayaWatsonEstimator_add_const {K : ℝ → ℝ} {h : ℝ} {x : κ → α} {z : α}
    (hne : nadarayaWatsonDenom K h x z ≠ 0) (y : κ → ℝ) (c : ℝ) :
    nadarayaWatsonEstimator K h x (fun i ↦ y i + c) z = nadarayaWatsonEstimator K h x y z + c := by
  simp only [nadarayaWatsonEstimator_apply, linearSmoother_apply, mul_add, Finset.sum_add_distrib,
    ← Finset.sum_mul, sum_nadarayaWatsonWeight_eq_one hne, one_mul]

/-- When `nadarayaWatsonDenom K h x z = 0`, shift equivariance fails for every $c \ne 0$. -/
theorem nadarayaWatsonEstimator_add_const_ne {K : ℝ → ℝ} {h : ℝ} {x : κ → α} {z : α}
    (h0 : nadarayaWatsonDenom K h x z = 0) (y : κ → ℝ) {c : ℝ} (hc : c ≠ 0) :
    nadarayaWatsonEstimator K h x (fun i ↦ y i + c) z ≠ nadarayaWatsonEstimator K h x y z + c := by
  rw [nadarayaWatsonEstimator_of_denom_eq_zero _ h0,
    nadarayaWatsonEstimator_of_denom_eq_zero _ h0, zero_add]; exact hc.symm

private lemma nwWeight_nonneg_of_apply {K : ℝ → ℝ} {h : ℝ} {x : κ → α} {z : α}
    (hK : ∀ j, 0 ≤ K (dist z (x j) / h)) (i : κ) : 0 ≤ nadarayaWatsonWeight K h x z i := by
  by_cases h0 : nadarayaWatsonDenom K h x z = 0
  · rw [nadarayaWatsonWeight_of_eq_zero h0]
  · rw [nadarayaWatsonWeight_of_ne_zero h0]
    exact div_nonneg (hK i) (Finset.sum_nonneg fun j _ ↦ hK j)

private lemma sum_nwWeight_sq_le_one_of_apply {K : ℝ → ℝ} {h : ℝ} {x : κ → α} {z : α}
    (hK : ∀ j, 0 ≤ K (dist z (x j) / h)) : ∑ i, nadarayaWatsonWeight K h x z i ^ 2 ≤ 1 := by
  by_cases h0 : nadarayaWatsonDenom K h x z = 0
  · linarith [show ∑ i, nadarayaWatsonWeight K h x z i ^ 2 = 0 from
      Finset.sum_eq_zero fun i _ ↦ by rw [nadarayaWatsonWeight_of_eq_zero h0, sq, zero_mul]]
  · have hpos : 0 < nadarayaWatsonDenom K h x z :=
      lt_of_le_of_ne (Finset.sum_nonneg fun j _ ↦ hK j) (Ne.symm h0)
    refine (Finset.sum_le_sum fun i _ ↦ ?_).trans_eq (sum_nadarayaWatsonWeight_eq_one h0)
    have hle1 : nadarayaWatsonWeight K h x z i ≤ 1 := by
      rw [nadarayaWatsonWeight_of_ne_zero h0, div_le_one hpos, nadarayaWatsonDenom_apply]
      exact Finset.single_le_sum (fun j _ ↦ hK j) (Finset.mem_univ i)
    nlinarith [nwWeight_nonneg_of_apply hK i]

/-- For a nonnegative kernel $K \ge 0$, every Nadaraya--Watson weight is nonnegative. -/
theorem nadarayaWatsonWeight_nonneg {K : ℝ → ℝ} (hK : ∀ u, 0 ≤ K u)
    (h : ℝ) (x : κ → α) (z : α) (i : κ) : 0 ≤ nadarayaWatsonWeight K h x z i :=
  nwWeight_nonneg_of_apply (fun _ ↦ hK _) i

/-- For a nonnegative kernel $K \ge 0$, the squared Nadaraya--Watson weights sum to at most $1$. -/
theorem sum_nadarayaWatsonWeight_sq_le_one {K : ℝ → ℝ} (hK : ∀ u, 0 ≤ K u)
    (h : ℝ) (x : κ → α) (z : α) : ∑ i, nadarayaWatsonWeight K h x z i ^ 2 ≤ 1 :=
  sum_nwWeight_sq_le_one_of_apply fun _ ↦ hK _

/-- Lower range bound of `nadarayaWatsonEstimator` for $K \ge 0$ when the denominator is nonzero. -/
theorem le_nadarayaWatsonEstimator {K : ℝ → ℝ} {h : ℝ} {x : κ → α} {y : κ → ℝ} {z : α} {a : ℝ}
    (hne : nadarayaWatsonDenom K h x z ≠ 0) (hK : ∀ u, 0 ≤ K u) (ha : ∀ i, a ≤ y i) :
    a ≤ nadarayaWatsonEstimator K h x y z := by
  rw [nadarayaWatsonEstimator_apply, linearSmoother_apply,
    show a = ∑ i, nadarayaWatsonWeight K h x z i * a by
      rw [← Finset.sum_mul, sum_nadarayaWatsonWeight_eq_one hne, one_mul]]
  exact Finset.sum_le_sum fun i _ ↦
    mul_le_mul_of_nonneg_left (ha i) (nadarayaWatsonWeight_nonneg hK h x z i)

/-- Upper range bound of `nadarayaWatsonEstimator` for $K \ge 0$ when the denominator is nonzero. -/
theorem nadarayaWatsonEstimator_le {K : ℝ → ℝ} {h : ℝ} {x : κ → α} {y : κ → ℝ} {z : α} {b : ℝ}
    (hne : nadarayaWatsonDenom K h x z ≠ 0) (hK : ∀ u, 0 ≤ K u) (hb : ∀ i, y i ≤ b) :
    nadarayaWatsonEstimator K h x y z ≤ b := by
  rw [nadarayaWatsonEstimator_apply, linearSmoother_apply]
  refine (Finset.sum_le_sum fun i _ ↦
    mul_le_mul_of_nonneg_left (hb i) (nadarayaWatsonWeight_nonneg hK h x z i)).trans_eq ?_
  rw [← Finset.sum_mul, sum_nadarayaWatsonWeight_eq_one hne, one_mul]

/-- Pointwise Hölder bias bound for convex local weights ($w_i \ge 0$, $\sum_i w_i = 1$). -/
theorem abs_sum_mul_sub_le_of_holder {w : κ → ℝ} {x : κ → α} {m : α → ℝ} {z : α} {L β : ℝ}
    (hw_nonneg : ∀ i, 0 ≤ w i) (hw_sum : ∑ i, w i = 1)
    (hm : ∀ u, |m u - m z| ≤ L * dist z u ^ β) :
    |∑ i, w i * m (x i) - m z| ≤ L * ∑ i, w i * dist z (x i) ^ β := by
  rw [show ∑ i, w i * m (x i) - m z = ∑ i, w i * (m (x i) - m z) by
    simp only [mul_sub, Finset.sum_sub_distrib, ← Finset.sum_mul, hw_sum, one_mul], Finset.mul_sum]
  refine (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum fun i _ ↦ ?_)
  rw [abs_mul, abs_of_nonneg (hw_nonneg i)]
  exact (mul_le_mul_of_nonneg_left (hm (x i)) (hw_nonneg i)).trans_eq (by ring)

/-- Local-oscillation and boundedness bias bound for convex local weights using `Set.indicator`. -/
theorem abs_sum_mul_sub_le_add_indicator {w : κ → ℝ} {x : κ → α} {m : α → ℝ} {z : α}
    {M δ η : ℝ} (hw_nonneg : ∀ i, 0 ≤ w i) (hw_sum : ∑ i, w i = 1)
    (hm : ∀ u, |m u| ≤ M) (hδ : 0 < δ) (hosc : ∀ u, dist z u < δ → |m u - m z| ≤ η) :
    |∑ i, w i * m (x i) - m z| ≤
      η + 2 * M * ∑ i, {u : α | δ ≤ dist z u}.indicator (fun _ ↦ w i) (x i) := by
  have hη : 0 ≤ η := by simpa using hosc z (by simpa using hδ)
  have hterm : ∀ i : κ, w i * |m (x i) - m z| ≤
      w i * η + 2 * M * {u : α | δ ≤ dist z u}.indicator (fun _ ↦ w i) (x i) := fun i ↦ by
    by_cases hfar : δ ≤ dist z (x i)
    · rw [Set.indicator_of_mem hfar]
      nlinarith [hw_nonneg i, mul_nonneg (hw_nonneg i) hη, abs_sub (m (x i)) (m z), hm (x i), hm z]
    · rw [Set.indicator_of_notMem hfar, mul_zero, add_zero]
      exact mul_le_mul_of_nonneg_left (hosc (x i) (not_le.mp hfar)) (hw_nonneg i)
  rw [show ∑ i, w i * m (x i) - m z = ∑ i, w i * (m (x i) - m z) by
    simp only [mul_sub, Finset.sum_sub_distrib, ← Finset.sum_mul, hw_sum, one_mul]]
  refine ((Finset.abs_sum_le_sum_abs _ _).trans_eq
    (Finset.sum_congr rfl fun i _ ↦ by rw [abs_mul, abs_of_nonneg (hw_nonneg i)])).trans ?_
  refine (Finset.sum_le_sum fun i _ ↦ hterm i).trans_eq ?_
  rw [Finset.sum_add_distrib, ← Finset.sum_mul, ← Finset.mul_sum, hw_sum, one_mul]
end NadarayaWatsonDefs

section FixedDesignMoments
variable {Ω κ : Type*} [MeasurableSpace Ω] {μ : Measure Ω} [Fintype κ]

/-- Coordinatewise $L^2(\mu)$ membership implies $L^2(\mu)$ membership of `linearSmoother`. -/
theorem memLp_linearSmoother (w : κ → ℝ) {Y : κ → Ω → ℝ} (hY : ∀ i, MemLp (Y i) 2 μ) :
    MemLp (fun ω ↦ linearSmoother w (fun i ↦ Y i ω)) 2 μ := by
  simpa only [linearSmoother_apply] using
    memLp_finsetSum Finset.univ fun i _ ↦ (hY i).const_mul (w i)

/-- Squared error $(\hat{m}_{\mathrm{lin}}(w, Y) - c)^2$ is integrable on finite measures. -/
theorem integrable_linearSmoother_sub_sq [IsFiniteMeasure μ] (w : κ → ℝ) {Y : κ → Ω → ℝ}
    (hY : ∀ i, MemLp (Y i) 2 μ) (c : ℝ) :
    Integrable (fun ω ↦ (linearSmoother w (fun i ↦ Y i ω) - c) ^ 2) μ :=
  ((memLp_linearSmoother w hY).sub (memLp_const c)).integrable_sq

/-- Linearity of expectation for `linearSmoother` under coordinatewise integrability. -/
theorem integral_linearSmoother (w : κ → ℝ) {Y : κ → Ω → ℝ} (hY : ∀ i, Integrable (Y i) μ) :
    ∫ ω, linearSmoother w (fun i ↦ Y i ω) ∂μ = ∑ i, w i * ∫ ω, Y i ω ∂μ := by
  simp only [linearSmoother_apply]
  rw [integral_finsetSum Finset.univ (fun i _ ↦ (hY i).const_mul (w i))]
  exact Finset.sum_congr rfl fun i _ ↦ integral_const_mul (w i) (Y i)

/-- Variance of `linearSmoother` for pairwise independent $L^2(\mu)$ random variables. -/
theorem variance_linearSmoother (w : κ → ℝ) {Y : κ → Ω → ℝ}
    (hindep : Pairwise fun i j ↦ Y i ⟂ᵢ[μ] Y j) (hY : ∀ i, MemLp (Y i) 2 μ) :
    Var[fun ω ↦ linearSmoother w (fun i ↦ Y i ω); μ] = ∑ i, w i ^ 2 * Var[Y i; μ] := by
  rw [show (fun ω ↦ linearSmoother w (fun i ↦ Y i ω)) =
    ∑ i ∈ (Finset.univ : Finset κ), fun ω ↦ w i * Y i ω by ext ω; simp [Finset.sum_apply],
    IndepFun.variance_sum (fun i _ ↦ (hY i).const_mul (w i))]
  · exact Finset.sum_congr rfl fun i _ ↦ variance_const_mul (w i) (Y i) μ
  · exact fun i _ j _ hij ↦
      (hindep hij).comp (measurable_const_mul (w i)) (measurable_const_mul (w j))

/-- Exact fixed-design bias--variance MSE decomposition for `linearSmoother` over a probability
space under pairwise independent $L^2(\mu)$ responses $Y_i$ with $\mathbb{E}[Y_i] = m(x_i)$. -/
theorem integral_linearSmoother_sub_sq [IsProbabilityMeasure μ] {α : Type*}
    (x : κ → α) (w : κ → ℝ) (m : α → ℝ) (z : α) {Y : κ → Ω → ℝ}
    (hindep : Pairwise fun i j ↦ Y i ⟂ᵢ[μ] Y j) (hY : ∀ i, MemLp (Y i) 2 μ)
    (hmean : ∀ i, ∫ ω, Y i ω ∂μ = m (x i)) :
    ∫ ω, (linearSmoother w (fun i ↦ Y i ω) - m z) ^ 2 ∂μ =
      (∑ i, w i * m (x i) - m z) ^ 2 + ∑ i, w i ^ 2 * Var[Y i; μ] := by
  let S : Ω → ℝ := fun ω ↦ linearSmoother w (fun i ↦ Y i ω)
  have hS_lp : MemLp S 2 μ := memLp_linearSmoother w hY
  have hdiff_lp : MemLp (fun ω ↦ S ω - m z) 2 μ := hS_lp.sub (memLp_const (m z))
  have hvar_sub := variance_eq_sub hdiff_lp
  have hvar_shift : Var[fun ω ↦ S ω - m z; μ] = Var[S; μ] := by
    simpa only [sub_eq_add_neg] using variance_add_const hS_lp.aestronglyMeasurable (-m z)
  have hmean_diff : ∫ ω, (S ω - m z) ∂μ = ∑ i, w i * m (x i) - m z := by
    rw [integral_sub (hS_lp.integrable one_le_two) (integrable_const (m z)), integral_const,
      probReal_univ, one_smul, integral_linearSmoother w (fun i ↦ (hY i).integrable one_le_two)]
    exact congrArg (· - m z) (Finset.sum_congr rfl fun i _ ↦ by rw [hmean i])
  simp only [Pi.pow_apply] at hvar_sub
  rw [hvar_shift, hmean_diff, variance_linearSmoother w hindep hY] at hvar_sub
  change ∫ ω, (S ω - m z) ^ 2 ∂μ = _; linarith
end FixedDesignMoments

section StoneConsistency
/-- Stone's asymptotic local-weight conditions at query point $z \in \alpha$ for a sequence of
finite designs $x_n : \kappa_n \to \alpha$ and weight vectors $w_n : \kappa_n \to \mathbb{R}$. -/
def IsStoneWeightSeq {α : Type*} [PseudoMetricSpace α] {κ : ℕ → Type*} [∀ n, Fintype (κ n)]
    (x : ∀ n, κ n → α) (w : ∀ n, κ n → ℝ) (z : α) : Prop :=
  (∀ n i, 0 ≤ w n i) ∧ Tendsto (fun n ↦ ∑ i, w n i) atTop (𝓝 1) ∧
    (∀ δ > 0, Tendsto
      (fun n ↦ ∑ i, {u : α | δ ≤ dist z u}.indicator (fun _ ↦ w n i) (x n i)) atTop (𝓝 0)) ∧
    Tendsto (fun n ↦ ∑ i, w n i ^ 2) atTop (𝓝 0)

/-- Unfolding lemma for `IsStoneWeightSeq`. -/
lemma isStoneWeightSeq_def {α : Type*} [PseudoMetricSpace α] {κ : ℕ → Type*} [∀ n, Fintype (κ n)]
    (x : ∀ n, κ n → α) (w : ∀ n, κ n → ℝ) (z : α) :
    IsStoneWeightSeq x w z = ((∀ n i, 0 ≤ w n i) ∧ Tendsto (fun n ↦ ∑ i, w n i) atTop (𝓝 1) ∧
      (∀ δ > 0, Tendsto
        (fun n ↦ ∑ i, {u : α | δ ≤ dist z u}.indicator (fun _ ↦ w n i) (x n i)) atTop (𝓝 0)) ∧
      Tendsto (fun n ↦ ∑ i, w n i ^ 2) atTop (𝓝 0)) := rfl

/-- Characterization of `IsStoneWeightSeq`. -/
@[simp, grind =] lemma isStoneWeightSeq_iff {α : Type*} [PseudoMetricSpace α] {κ : ℕ → Type*}
    [∀ n, Fintype (κ n)] {x : ∀ n, κ n → α} {w : ∀ n, κ n → ℝ} {z : α} :
    IsStoneWeightSeq x w z ↔ (∀ n i, 0 ≤ w n i) ∧ Tendsto (fun n ↦ ∑ i, w n i) atTop (𝓝 1) ∧
      (∀ δ > 0, Tendsto
        (fun n ↦ ∑ i, {u : α | δ ≤ dist z u}.indicator (fun _ ↦ w n i) (x n i)) atTop (𝓝 0)) ∧
      Tendsto (fun n ↦ ∑ i, w n i ^ 2) atTop (𝓝 0) := Iff.rfl
section StoneProjections
variable {α : Type*} [PseudoMetricSpace α] {κ : ℕ → Type*} [∀ n, Fintype (κ n)]
  {x : ∀ n, κ n → α} {w : ∀ n, κ n → ℝ} {z : α}
/-- Nonnegativity of weights in an `IsStoneWeightSeq` sequence. -/
lemma IsStoneWeightSeq.nonneg (h : IsStoneWeightSeq x w z) (n : ℕ) (i : κ n) : 0 ≤ w n i := h.1 n i

/-- Asymptotic unit total weight $\sum_i w_{n, i} \to 1$ under `IsStoneWeightSeq`. -/
lemma IsStoneWeightSeq.tendsto_sum (h : IsStoneWeightSeq x w z) :
    Tendsto (fun n ↦ ∑ i, w n i) atTop (𝓝 1) := h.2.1

/-- Vanishing distant weight mass outside open ball $B(z, \delta)$ under `IsStoneWeightSeq`. -/
lemma IsStoneWeightSeq.tendsto_tail (h : IsStoneWeightSeq x w z) {δ : ℝ} (hδ : 0 < δ) :
    Tendsto (fun n ↦ ∑ i, {u : α | δ ≤ dist z u}.indicator (fun _ ↦ w n i) (x n i))
      atTop (𝓝 0) := h.2.2.1 δ hδ

/-- Asymptotic vanishing of squared weights $\sum_i w_{n, i}^2 \to 0$ under `IsStoneWeightSeq`. -/
lemma IsStoneWeightSeq.tendsto_sum_sq (h : IsStoneWeightSeq x w z) :
    Tendsto (fun n ↦ ∑ i, w n i ^ 2) atTop (𝓝 0) := h.2.2.2
end StoneProjections

/-- On $\mathbb{R}$ over $\mathrm{Fin}(n + 1)$, design $x_{n, i} = (n + 1)^{-1}$ and uniform
weights $w_{n, i} = (n + 1)^{-1}$ satisfy `IsStoneWeightSeq` at $z = 0$. -/
theorem isStoneWeightSeq_real_inv_succ :
    IsStoneWeightSeq (κ := fun n ↦ Fin (n + 1))
      (fun n _ ↦ 1 / ((n : ℝ) + 1)) (fun n _ ↦ 1 / ((n : ℝ) + 1)) (0 : ℝ) := by
  refine ⟨fun _ _ ↦ by positivity, ?_, ?_, ?_⟩
  · rw [show (fun n : ℕ ↦ ∑ _ : Fin (n + 1), (1 / ((n : ℝ) + 1))) = fun _ ↦ 1 by
      ext n; have : ((n : ℝ) + 1) ≠ 0 := by positivity
      simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul, Nat.cast_add,
        Nat.cast_one]; field_simp]; exact tendsto_const_nhds
  · intro δ hδ; refine tendsto_const_nhds.congr' ?_
    obtain ⟨N, hN⟩ := exists_nat_gt (1 / δ)
    filter_upwards [eventually_ge_atTop N] with n hn
    symm; refine Finset.sum_eq_zero fun _ _ ↦ Set.indicator_of_notMem ?_ _
    simp only [Set.mem_ofPred_eq, not_le]
    have hn_pos : (0 : ℝ) < (n : ℝ) + 1 := by positivity
    rw [dist_zero_left, Real.norm_of_nonneg (by positivity)]
    have hlt : 1 / δ < (n : ℝ) + 1 := by linarith [show (N : ℝ) ≤ (n : ℝ) from Nat.cast_le.mpr hn]
    exact (div_lt_iff₀ hn_pos).mpr (by have := (div_lt_iff₀ hδ).mp hlt; linarith)
  · rw [show (fun n : ℕ ↦ ∑ _ : Fin (n + 1), (1 / ((n : ℝ) + 1)) ^ 2) =
      fun n : ℕ ↦ 1 / ((n : ℝ) + 1) by
      ext n; have : ((n : ℝ) + 1) ≠ 0 := by positivity
      simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul, Nat.cast_add,
        Nat.cast_one]; field_simp]; exact tendsto_one_div_add_atTop_nhds_zero_nat

/-- Unit weight on index $0$ over $\mathrm{Fin}(n + 1)$ violates `IsStoneWeightSeq`. -/
theorem not_isStoneWeightSeq_real_single_zero :
    ¬ IsStoneWeightSeq (κ := fun n ↦ Fin (n + 1))
      (fun _ _ ↦ (1 : ℝ)) (fun _ i ↦ if (i : ℕ) = 0 then (1 : ℝ) else 0) (0 : ℝ) := by
  intro h; have htend := h.tendsto_sum_sq
  rw [show (fun n : ℕ ↦ ∑ i : Fin (n + 1), (if (i : ℕ) = 0 then (1 : ℝ) else 0) ^ 2) = fun _ ↦ 1 by
    ext n; rw [Finset.sum_eq_single (0 : Fin (n + 1))]
    · simp
    · intro i _ hi; simp [show (i : ℕ) ≠ 0 from fun hv ↦ hi (Fin.ext hv)]
    · exact fun hmem ↦ absurd (Finset.mem_univ _) hmem] at htend
  exact one_ne_zero (tendsto_nhds_unique tendsto_const_nhds htend)

/-- Positive witness for `IsStoneWeightSeq` on $\mathbb{R}$ with $\mathrm{Fin}(n + 1)$. -/
theorem exists_nontrivial_isStoneWeightSeq :
    ∃ (x : ∀ n, Fin (n + 1) → ℝ) (w : ∀ n, Fin (n + 1) → ℝ) (z : ℝ),
      IsStoneWeightSeq x w z := ⟨_, _, 0, isStoneWeightSeq_real_inv_succ⟩

/-- Negative witness for `IsStoneWeightSeq` on $\mathbb{R}$ with $\mathrm{Fin}(n + 1)$. -/
theorem exists_nontrivial_not_isStoneWeightSeq :
    ∃ (x : ∀ n, Fin (n + 1) → ℝ) (w : ∀ n, Fin (n + 1) → ℝ) (z : ℝ),
      ¬ IsStoneWeightSeq x w z := ⟨_, _, 0, not_isStoneWeightSeq_real_single_zero⟩

/-- Deterministic local-averaging consistency under `IsStoneWeightSeq` for bounded $m$ continuous
at $z$. -/
theorem IsStoneWeightSeq.tendsto_sum_mul {α : Type*} [PseudoMetricSpace α]
    {κ : ℕ → Type*} [∀ n, Fintype (κ n)] {x : ∀ n, κ n → α} {w : ∀ n, κ n → ℝ} {z : α}
    (hstone : IsStoneWeightSeq x w z) {m : α → ℝ} {M : ℝ}
    (hm_bdd : ∀ u, |m u| ≤ M) (hm_cont : ContinuousAt m z) :
    Tendsto (fun n ↦ ∑ i, w n i * m (x n i)) atTop (𝓝 (m z)) := by
  rw [Metric.tendsto_nhds]; intro ε hε
  obtain ⟨δ, hδ_pos, hδ_sub⟩ := Metric.mem_nhds_iff.mp
    (((Metric.tendsto_nhds.mp hm_cont.tendsto) (ε / 4) (by positivity)).mono
      fun u hu ↦ (Real.dist_eq (m u) (m z) ▸ hu).le)
  have hs_le := hstone.tendsto_sum.eventually (gt_mem_nhds (by norm_num : (1 : ℝ) < 2))
  have hs_diff : ∀ᶠ n in atTop, |(∑ i, w n i) - 1| * M < ε / 4 :=
    (show Tendsto (fun n ↦ |(∑ i, w n i) - 1| * M) atTop (𝓝 0) by
      simpa using ((hstone.tendsto_sum.sub_const 1).abs).mul_const M).eventually
      (gt_mem_nhds (by positivity))
  have htail_ev : ∀ᶠ n in atTop,
      2 * M * ∑ i, {u : α | δ ≤ dist z u}.indicator (fun _ ↦ w n i) (x n i) < ε / 4 :=
    (show Tendsto (fun n ↦ 2 * M * ∑ i, {u : α | δ ≤ dist z u}.indicator (fun _ ↦ w n i) (x n i))
      atTop (𝓝 0) by simpa using (hstone.tendsto_tail hδ_pos).const_mul (2 * M)).eventually
      (gt_mem_nhds (by positivity))
  filter_upwards [hs_le, hs_diff, htail_ev] with n hsn_lt hsn_diff htail_lt
  rw [Real.dist_eq, show ∑ i, w n i * m (x n i) - m z =
      (∑ i, w n i * (m (x n i) - m z)) + ((∑ i, w n i) - 1) * m z by
    simp only [mul_sub, Finset.sum_sub_distrib, ← Finset.sum_mul]; ring]
  have hterm : ∀ i : κ n, w n i * |m (x n i) - m z| ≤
      w n i * (ε / 4) + 2 * M * {u : α | δ ≤ dist z u}.indicator (fun _ ↦ w n i) (x n i) := by
    intro i; by_cases hfar : δ ≤ dist z (x n i)
    · rw [Set.indicator_of_mem hfar]
      nlinarith [hstone.nonneg n i, mul_nonneg (hstone.nonneg n i) (by positivity : 0 ≤ ε / 4),
        abs_sub (m (x n i)) (m z), hm_bdd (x n i), hm_bdd z]
    · rw [Set.indicator_of_notMem hfar, mul_zero, add_zero]
      exact mul_le_mul_of_nonneg_left
        (hδ_sub (by rw [Metric.mem_ball, dist_comm]; exact not_le.mp hfar)) (hstone.nonneg n i)
  have hsum_bound : |∑ i, w n i * (m (x n i) - m z)| ≤ (ε / 4) * (∑ i, w n i) +
      2 * M * ∑ i, {u : α | δ ≤ dist z u}.indicator (fun _ ↦ w n i) (x n i) := by
    refine ((Finset.abs_sum_le_sum_abs _ _).trans_eq
      (Finset.sum_congr rfl fun i _ ↦ by rw [abs_mul, abs_of_nonneg (hstone.nonneg n i)])).trans ?_
    refine (Finset.sum_le_sum fun i _ ↦ hterm i).trans_eq ?_
    rw [Finset.sum_add_distrib, ← Finset.sum_mul, ← Finset.mul_sum, mul_comm (ε / 4)]
  have hrem_bound : |((∑ i, w n i) - 1) * m z| ≤ |(∑ i, w n i) - 1| * M := by
    rw [abs_mul]; exact mul_le_mul_of_nonneg_left (hm_bdd z) (abs_nonneg _)
  nlinarith [abs_add_le (∑ i, w n i * (m (x n i) - m z)) (((∑ i, w n i) - 1) * m z)]

/-- Stone's pointwise $L^2$-consistency theorem over a sequence of probability spaces. -/
theorem tendsto_mse_linearSmoother_of_isStoneWeightSeq {α : Type*} [PseudoMetricSpace α]
    {κ : ℕ → Type*} [∀ n, Fintype (κ n)] {Ω : ℕ → Type*} [∀ n, MeasurableSpace (Ω n)]
    {μ : ∀ n, Measure (Ω n)} [∀ n, IsProbabilityMeasure (μ n)]
    {x : ∀ n, κ n → α} {w : ∀ n, κ n → ℝ} {z : α}
    (hstone : IsStoneWeightSeq x w z) {m : α → ℝ} {M v : ℝ}
    (hm_bdd : ∀ u, |m u| ≤ M) (hm_cont : ContinuousAt m z) {Y : ∀ n, κ n → Ω n → ℝ}
    (hindep : ∀ n, Pairwise fun i j ↦ Y n i ⟂ᵢ[μ n] Y n j) (hY : ∀ n i, MemLp (Y n i) 2 (μ n))
    (hmean : ∀ n i, ∫ ω, Y n i ω ∂(μ n) = m (x n i)) (hvar : ∀ n i, Var[Y n i; μ n] ≤ v) :
    Tendsto (fun n ↦ ∫ ω, (linearSmoother (w n) (fun i ↦ Y n i ω) - m z) ^ 2 ∂(μ n))
      atTop (𝓝 0) := by
  rw [funext fun n ↦ integral_linearSmoother_sub_sq (x n) (w n) m z (hindep n) (hY n) (hmean n)]
  have hbias_sq : Tendsto (fun n ↦ (∑ i, w n i * m (x n i) - m z) ^ 2) atTop (𝓝 0) := by
    have hb := (hstone.tendsto_sum_mul hm_bdd hm_cont).sub_const (m z)
    rw [sub_self] at hb; simpa using hb.pow 2
  have hvar_zero : Tendsto (fun n ↦ ∑ i, w n i ^ 2 * Var[Y n i; μ n]) atTop (𝓝 0) := by
    refine tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds
      (by simpa using hstone.tendsto_sum_sq.const_mul v)
      (fun n ↦ Finset.sum_nonneg fun i _ ↦ mul_nonneg (sq_nonneg _) (variance_nonneg _ _))
      fun n ↦ ?_
    rw [Finset.mul_sum]
    exact Finset.sum_le_sum fun i _ ↦
      (mul_le_mul_of_nonneg_left (hvar n i) (sq_nonneg _)).trans_eq (mul_comm _ _)
  simpa using hbias_sq.add hvar_zero
end StoneConsistency

section BinomialAlgebraic
private lemma sum_binom_succ_eq_one (n : ℕ) (p : ℝ) :
    ∑ j ∈ Finset.range (n + 2),
      (((n + 1).choose j : ℕ) : ℝ) * p ^ j * (1 - p) ^ (n + 1 - j) = 1 := by
  have hpow := (add_pow p (1 - p) (n + 1)).symm
  rw [add_sub_cancel, one_pow] at hpow
  simpa only [mul_assoc, mul_comm, mul_left_comm] using hpow

/-- Algebraic empty-cell inequality $(1 - p)^n \le ((n + 1) p)^{-1}$ for $p \in (0, 1]$. -/
theorem one_sub_pow_le_one_div_add_one_mul (n : ℕ) {p : ℝ} (hp₀ : 0 < p) (hp₁ : p ≤ 1) :
    (1 - p) ^ n ≤ 1 / (((n : ℝ) + 1) * p) := by
  have h1mp : 0 ≤ 1 - p := sub_nonneg.mpr hp₁
  have hterm := sum_binom_succ_eq_one n p ▸ Finset.single_le_sum
    (f := fun j ↦ (((n + 1).choose j : ℕ) : ℝ) * p ^ j * (1 - p) ^ (n + 1 - j))
    (fun j _ ↦ by positivity) (Finset.mem_range.mpr (show 1 < n + 2 by omega))
  simp only [Nat.choose_one_right, Nat.cast_add, Nat.cast_one, pow_one,
    Nat.add_sub_cancel] at hterm
  exact (le_div_iff₀' (by positivity)).mpr (by linarith)

/-- Algebraic binomial reciprocal-moment inequality
$\sum_{k = 1}^n \binom{n}{k} k^{-1} p^k (1 - p)^{n - k} \le 2 / ((n + 1) p)$ for $p \in (0, 1]$. -/
theorem sum_Icc_choose_mul_inv_le (n : ℕ) {p : ℝ} (hp₀ : 0 < p) (hp₁ : p ≤ 1) :
    ∑ k ∈ Finset.Icc 1 n, (n.choose k : ℝ) * (k : ℝ)⁻¹ * p ^ k * (1 - p) ^ (n - k) ≤
      2 / (((n : ℝ) + 1) * p) := by
  have h1mp : 0 ≤ 1 - p := sub_nonneg.mpr hp₁
  rw [le_div_iff₀' (by positivity), Finset.mul_sum]
  let g : ℕ → ℝ := fun j ↦ (((n + 1).choose j : ℕ) : ℝ) * p ^ j * (1 - p) ^ (n + 1 - j)
  have hstep : ∀ k ∈ Finset.Icc 1 n,
      (((n : ℝ) + 1) * p) * ((n.choose k : ℝ) * (k : ℝ)⁻¹ * p ^ k * (1 - p) ^ (n - k)) ≤
        2 * g (k + 1) := by
    intro k hk; rcases Finset.mem_Icc.mp hk with ⟨hk1, _⟩
    have hk_pos : (0 : ℝ) < (k : ℝ) := by exact_mod_cast hk1
    have hk1_pos : (0 : ℝ) < (k : ℝ) + 1 := by positivity
    have hinv : (k : ℝ)⁻¹ ≤ 2 / ((k : ℝ) + 1) := by
      rw [inv_eq_one_div, div_le_div_iff₀ hk_pos hk1_pos]
      linarith [show (1 : ℝ) ≤ (k : ℝ) by exact_mod_cast hk1]
    have hcoeff : ((n : ℝ) + 1) * (n.choose k : ℝ) * (k : ℝ)⁻¹ ≤
        2 * (((n + 1).choose (k + 1) : ℕ) : ℝ) := (mul_le_mul_of_nonneg_left hinv
      (by positivity)).trans_eq (by
        rw [show ((n : ℝ) + 1) * (n.choose k : ℝ) =
          (((n + 1).choose (k + 1) : ℕ) : ℝ) * ((k : ℝ) + 1) by
          exact_mod_cast Nat.add_one_mul_choose_eq n k]; field_simp [hk1_pos.ne'])
    dsimp only [g]; rw [Nat.succ_sub_succ_eq_sub, show (((n : ℝ) + 1) * p) *
      ((n.choose k : ℝ) * (k : ℝ)⁻¹ * p ^ k * (1 - p) ^ (n - k)) =
      (((n : ℝ) + 1) * (n.choose k : ℝ) * (k : ℝ)⁻¹) * (p ^ (k + 1) * (1 - p) ^ (n - k)) by
        rw [pow_succ']; ring]
    exact (mul_le_mul_of_nonneg_right hcoeff (by positivity)).trans_eq (by ring)
  have himg : ∑ k ∈ Finset.Icc 1 n, 2 * g (k + 1) =
      2 * ∑ j ∈ (Finset.Icc 1 n).image (· + 1), g j := by
    rw [← Finset.mul_sum, Finset.sum_image (fun _ _ _ _ hab ↦ Nat.add_right_cancel hab)]
  refine ((Finset.sum_le_sum hstep).trans_eq himg).trans
    ((mul_le_mul_of_nonneg_left (Finset.sum_le_sum_of_subset_of_nonneg (fun j hj ↦ ?_)
      fun j _ _ ↦ by dsimp [g]; positivity) zero_le_two).trans_eq
      (by rw [show ∑ j ∈ Finset.range (n + 2), g j = 1 from sum_binom_succ_eq_one n p, mul_one]))
  rcases Finset.mem_image.mp hj with ⟨k, hk, rfl⟩
  exact Finset.mem_range.mpr (by have := (Finset.mem_Icc.mp hk).2; omega)
end BinomialAlgebraic

section EventCountDefs
variable {Ω κ : Type*} [Fintype κ]

/-- Event count $N(\omega) = \sum_{i \in \kappa} \mathbf{1}_{A_i}(\omega) \in \mathbb{N}$. -/
noncomputable def eventCount (A : κ → Set Ω) (ω : Ω) : ℕ := ∑ i, (A i).indicator 1 ω

/-- Unfolding lemma for `eventCount`. -/
lemma eventCount_def (A : κ → Set Ω) : eventCount A = fun ω ↦ ∑ i, (A i).indicator 1 ω := rfl

/-- Pointwise evaluation of `eventCount`. -/
@[simp, grind =] lemma eventCount_apply (A : κ → Set Ω) (ω : Ω) :
    eventCount A ω = ∑ i, (A i).indicator 1 ω := rfl

/-- Guarded reciprocal $R(\omega)$ of `eventCount A ω` ($0$ when `eventCount A ω = 0`). -/
noncomputable def eventCountRecip (A : κ → Set Ω) (ω : Ω) : ℝ :=
  if eventCount A ω = 0 then 0 else (eventCount A ω : ℝ)⁻¹

/-- Unfolding lemma for `eventCountRecip`. -/
lemma eventCountRecip_def (A : κ → Set Ω) :
    eventCountRecip A = fun ω ↦ if eventCount A ω = 0 then 0 else (eventCount A ω : ℝ)⁻¹ := rfl

/-- Pointwise evaluation of `eventCountRecip`. -/
@[grind =] lemma eventCountRecip_apply (A : κ → Set Ω) (ω : Ω) :
    eventCountRecip A ω = if eventCount A ω = 0 then 0 else (eventCount A ω : ℝ)⁻¹ := rfl

/-- When `eventCount A ω = 0`, `eventCountRecip A ω = 0`. -/
lemma eventCountRecip_of_eq_zero {A : κ → Set Ω} {ω : Ω} (h0 : eventCount A ω = 0) :
    eventCountRecip A ω = 0 := by rw [eventCountRecip_apply, h0]; simp

/-- When `eventCount A ω ≠ 0`, `eventCountRecip A ω = (eventCount A ω : ℝ)⁻¹`. -/
lemma eventCountRecip_of_ne_zero {A : κ → Set Ω} {ω : Ω} (hne : eventCount A ω ≠ 0) :
    eventCountRecip A ω = (eventCount A ω : ℝ)⁻¹ := by
  rw [eventCountRecip_apply]; exact ite_eq_right_iff.mpr fun h0 ↦ absurd h0 hne

private lemma eventCountRecip_le_one (A : κ → Set Ω) (ω : Ω) : eventCountRecip A ω ≤ 1 := by
  rw [eventCountRecip_apply]; split_ifs with h0
  · exact zero_le_one
  · exact inv_le_one_of_one_le₀ (by exact_mod_cast Nat.one_le_iff_ne_zero.mpr h0)
end EventCountDefs

section EventCountMoments
variable {Ω κ : Type*} [MeasurableSpace Ω] {μ : Measure Ω} [Fintype κ]

private lemma measurable_eventCount {A : κ → Set Ω} (hA : ∀ i, MeasurableSet (A i)) :
    Measurable (eventCount A) := by
  rw [eventCount_def]
  exact Finset.measurable_sum Finset.univ fun i _ ↦ measurable_const.indicator (hA i)

/-- On any finite measure space, `eventCountRecip A` for measurable events $A_i$ is integrable. -/
theorem integrable_eventCountRecip [IsFiniteMeasure μ] {A : κ → Set Ω}
    (hA : ∀ i, MeasurableSet (A i)) : Integrable (eventCountRecip A) μ := by
  have hmeas : Measurable (eventCountRecip A) := by
    change Measurable ((fun k : ℕ ↦ if k = 0 then (0 : ℝ) else (k : ℝ)⁻¹) ∘ eventCount A)
    exact Measurable.of_discrete.comp (measurable_eventCount hA)
  refine Integrable.of_bound hmeas.aestronglyMeasurable 1 (Filter.Eventually.of_forall fun ω ↦ ?_)
  have hnn : 0 ≤ eventCountRecip A ω := by rw [eventCountRecip_apply]; split_ifs <;> positivity
  exact (Real.norm_of_nonneg hnn).trans_le (eventCountRecip_le_one A ω)

variable [IsProbabilityMeasure μ]

/-- For mutually independent measurable events $(A_i)_{i \in \kappa}$ with common probability
$p \in [0, 1]$, `eventCount A` has the binomial law `Bin(Fintype.card κ, ⟨p, hp₀, hp₁⟩)`. -/
theorem hasLaw_eventCount {A : κ → Set Ω} (hindep : iIndepSet A μ) (hA : ∀ i, MeasurableSet (A i))
    {p : ℝ} (hp₀ : 0 ≤ p) (hp₁ : p ≤ 1) (hp : ∀ i, μ.real (A i) = p) :
    HasLaw (eventCount A) Bin(Fintype.card κ, ⟨p, hp₀, hp₁⟩) μ := by
  refine TauCeti.Probability.iIndepFun.hasLaw_sum_bernoulli hindep.iIndepFun_indicator fun i ↦ ?_
  have hlaw := hasLaw_indicator_one_bernoulliMeasure (P := μ) (M := ℕ) (hA i).nullMeasurableSet
  simpa [show (⟨μ.real (A i), measureReal_nonneg, measureReal_le_one⟩ : unitInterval) =
    ⟨p, hp₀, hp₁⟩ from Subtype.ext (hp i)] using hlaw

/-- Exact empty-cell probability $\mu_{\mathbb{R}}(\{N = 0\}) = (1 - p)^{|\kappa|}$. -/
theorem measureReal_eventCount_eq_zero {A : κ → Set Ω} (hindep : iIndepSet A μ)
    (hA : ∀ i, MeasurableSet (A i)) {p : ℝ} (hp₀ : 0 ≤ p) (hp₁ : p ≤ 1)
    (hp : ∀ i, μ.real (A i) = p) :
    μ.real {ω | eventCount A ω = 0} = (1 - p) ^ Fintype.card κ := by
  have hlaw := hasLaw_eventCount hindep hA hp₀ hp₁ hp
  change μ.real (eventCount A ⁻¹' ({0} : Set ℕ)) = _
  rw [← map_measureReal_apply (measurable_eventCount hA) (measurableSet_singleton 0),
    hlaw.map_eq, binomial_real_zero]

/-- Empty-cell probability upper bound $\mu_{\mathbb{R}}(\{N = 0\}) \le ((|\kappa| + 1) p)^{-1}$. -/
theorem measureReal_eventCount_eq_zero_le {A : κ → Set Ω} (hindep : iIndepSet A μ)
    (hA : ∀ i, MeasurableSet (A i)) {p : ℝ} (hp₀ : 0 < p) (hp₁ : p ≤ 1)
    (hp : ∀ i, μ.real (A i) = p) :
    μ.real {ω | eventCount A ω = 0} ≤ 1 / (((Fintype.card κ : ℝ) + 1) * p) :=
  measureReal_eventCount_eq_zero hindep hA hp₀.le hp₁ hp ▸
    one_sub_pow_le_one_div_add_one_mul (Fintype.card κ) hp₀ hp₁

/-- Expected guarded reciprocal bound $\int R\,\mathrm{d}\mu \le 2 / ((|\kappa| + 1) p)$. -/
theorem integral_eventCountRecip_le {A : κ → Set Ω} (hindep : iIndepSet A μ)
    (hA : ∀ i, MeasurableSet (A i)) {p : ℝ} (hp₀ : 0 < p) (hp₁ : p ≤ 1)
    (hp : ∀ i, μ.real (A i) = p) :
    ∫ ω, eventCountRecip A ω ∂μ ≤ 2 / (((Fintype.card κ : ℝ) + 1) * p) := by
  let pI : unitInterval := ⟨p, hp₀.le, hp₁⟩
  have hlaw := hasLaw_eventCount hindep hA hp₀.le hp₁ hp
  let g : ℕ → ℝ := fun k ↦ if k = 0 then 0 else (k : ℝ)⁻¹
  change ∫ ω, g (eventCount A ω) ∂μ ≤ _
  rw [← integral_map hlaw.aemeasurable Measurable.of_discrete.aestronglyMeasurable,
    hlaw.map_eq, integral_binomial, show Finset.Iic (Fintype.card κ) =
      insert 0 (Finset.Icc 1 (Fintype.card κ)) by
      ext k; simp only [Finset.mem_Iic, Finset.mem_insert, Finset.mem_Icc]; omega,
    Finset.sum_insert (by simp), show (((Fintype.card κ).choose 0 * (pI : ℝ) ^ 0 *
      (1 - (pI : ℝ)) ^ (Fintype.card κ - 0)) • g 0) = 0 by simp [g], zero_add]
  refine (Finset.sum_congr rfl fun k hk ↦ ?_).trans_le
    (sum_Icc_choose_mul_inv_le (Fintype.card κ) hp₀ hp₁)
  have hk_ne : k ≠ 0 := by have := (Finset.mem_Icc.mp hk).1; omega
  simp only [g, hk_ne, ↓reduceIte, smul_eq_mul]; change _ * p ^ k * (1 - p) ^ _ * _ = _; ring
end EventCountMoments

section LocalBallCountDefs
variable {α κ : Type*} [PseudoMetricSpace α] [Fintype κ]

/-- Local closed-ball sample count $\sum_{i \in \kappa} \mathbf{1}_{\overline{B}(z, \rho)}(x_i)$. -/
noncomputable def localBallCount (z : α) (ρ : ℝ) (x : κ → α) : ℕ :=
  ∑ i, (Metric.closedBall z ρ).indicator 1 (x i)

/-- Unfolding lemma for `localBallCount`. -/
lemma localBallCount_def (z : α) (ρ : ℝ) :
    localBallCount (κ := κ) z ρ = fun x ↦ ∑ i, (Metric.closedBall z ρ).indicator 1 (x i) := rfl

/-- Pointwise evaluation of `localBallCount`. -/
@[simp, grind =] lemma localBallCount_apply (z : α) (ρ : ℝ) (x : κ → α) :
    localBallCount z ρ x = ∑ i, (Metric.closedBall z ρ).indicator 1 (x i) := rfl

/-- Expresses `localBallCount` as `eventCount` of coordinate closed-ball preimages. -/
lemma localBallCount_eq_eventCount (z : α) (ρ : ℝ) (x : κ → α) :
    localBallCount z ρ x =
      eventCount (fun i : κ ↦ (Function.eval i : (κ → α) → α) ⁻¹' Metric.closedBall z ρ) x := by
  simp only [localBallCount_apply, eventCount_apply]
  exact Finset.sum_congr rfl fun i _ ↦ by by_cases hx : x i ∈ Metric.closedBall z ρ <;> simp [hx]

/-- Guarded reciprocal $R_\rho(x)$ of `localBallCount z ρ x` ($0$ when $N_\rho(x) = 0$). -/
noncomputable def localBallCountRecip (z : α) (ρ : ℝ) (x : κ → α) : ℝ :=
  if localBallCount z ρ x = 0 then 0 else (localBallCount z ρ x : ℝ)⁻¹

/-- Unfolding lemma for `localBallCountRecip`. -/
lemma localBallCountRecip_def (z : α) (ρ : ℝ) :
    localBallCountRecip (κ := κ) z ρ =
      fun x ↦ if localBallCount z ρ x = 0 then 0 else (localBallCount z ρ x : ℝ)⁻¹ := rfl

/-- Pointwise evaluation of `localBallCountRecip`. -/
@[grind =] lemma localBallCountRecip_apply (z : α) (ρ : ℝ) (x : κ → α) :
    localBallCountRecip z ρ x =
      if localBallCount z ρ x = 0 then 0 else (localBallCount z ρ x : ℝ)⁻¹ := rfl

/-- Expresses `localBallCountRecip` as `eventCountRecip` of coordinate closed-ball preimages. -/
lemma localBallCountRecip_eq_eventCountRecip (z : α) (ρ : ℝ) (x : κ → α) :
    localBallCountRecip z ρ x =
      eventCountRecip
        (fun i : κ ↦ (Function.eval i : (κ → α) → α) ⁻¹' Metric.closedBall z ρ) x := by
  rw [localBallCountRecip_apply, eventCountRecip_apply, localBallCount_eq_eventCount]
end LocalBallCountDefs

section RandomDesignNadarayaWatson

/-- Conditional fixed-design MSE upper bound for a boxed Nadaraya--Watson estimator. -/
theorem mse_nadarayaWatsonEstimator_fixed_le {α Ω κ : Type*} [PseudoMetricSpace α]
    [MeasurableSpace Ω] {μ : Measure Ω} [IsProbabilityMeasure μ] [Fintype κ] [Nonempty κ]
    {K : ℝ → ℝ} {r c₁ c₂ h L β v : ℝ} {z : α} {m : α → ℝ} (hc₁ : 0 < c₁) (hc₁₂ : c₁ ≤ c₂)
    (hK : ∀ u ≥ 0,
      c₁ * (Set.Icc 0 r).indicator 1 u ≤ K u ∧ K u ≤ c₂ * (Set.Icc 0 1).indicator 1 u)
    (hL : 0 ≤ L) (hβ : 0 < β) (hm : ∀ u, |m u - m z| ≤ L * dist z u ^ β) (hh : 0 < h)
    (x : κ → α) {Y : κ → Ω → ℝ} (hindep : Pairwise fun i j ↦ Y i ⟂ᵢ[μ] Y j)
    (hY : ∀ i, MemLp (Y i) 2 μ) (hmean : ∀ i, ∫ ω, Y i ω ∂μ = m (x i))
    (hvar : ∀ i, Var[Y i; μ] ≤ v) :
    ∫ ω, (nadarayaWatsonEstimator K h x (fun i ↦ Y i ω) z - m z) ^ 2 ∂μ ≤
      L ^ 2 * h ^ (2 * β) + (c₂ * v / c₁) * localBallCountRecip z (r * h) x +
        (v + m z ^ 2) * ({0} : Set ℕ).indicator 1 (localBallCount z (r * h) x) := by
  have hc₂ : 0 ≤ c₂ := hc₁.le.trans hc₁₂
  have hv : 0 ≤ v := by obtain ⟨i₀⟩ := ‹Nonempty κ›; exact (variance_nonneg _ μ).trans (hvar i₀)
  have hu_nn : ∀ i : κ, 0 ≤ dist z (x i) / h := fun i ↦ div_nonneg dist_nonneg hh.le
  have hK_nn : ∀ i : κ, 0 ≤ K (dist z (x i) / h) := fun i ↦
    (mul_nonneg hc₁.le (Set.indicator_nonneg (fun _ _ ↦ zero_le_one) _)).trans (hK _ (hu_nn i)).1
  have hK_up : ∀ i : κ, K (dist z (x i) / h) ≤ c₂ := fun i ↦ by
    have : (Set.Icc 0 1).indicator (1 : ℝ → ℝ) (dist z (x i) / h) ≤ 1 := by
      by_cases hmem : dist z (x i) / h ∈ Set.Icc (0 : ℝ) 1 <;> simp [hmem]
    nlinarith [(hK _ (hu_nn i)).2]
  have hbias_sq : nadarayaWatsonDenom K h x z ≠ 0 →
      (∑ i, nadarayaWatsonWeight K h x z i * m (x i) - m z) ^ 2 ≤ L ^ 2 * h ^ (2 * β) := by
    intro hne; have hw_nn := nwWeight_nonneg_of_apply hK_nn
    have hw_sum := sum_nadarayaWatsonWeight_eq_one hne
    have hdist_w : ∀ i : κ, nadarayaWatsonWeight K h x z i * dist z (x i) ^ β ≤
        nadarayaWatsonWeight K h x z i * h ^ β := fun i ↦ by
      by_cases hsupp : dist z (x i) ≤ h
      · exact mul_le_mul_of_nonneg_left (Real.rpow_le_rpow dist_nonneg hsupp hβ.le) (hw_nn i)
      · have hnotMem : dist z (x i) / h ∉ Set.Icc (0 : ℝ) 1 :=
          fun hm' ↦ ((one_lt_div hh).mpr (not_le.mp hsupp)).not_ge hm'.2
        have hKi_le : K (dist z (x i) / h) ≤ 0 := by
          simpa [Set.indicator_of_notMem hnotMem] using (hK _ (hu_nn i)).2
        rw [nadarayaWatsonWeight_of_ne_zero hne, le_antisymm hKi_le (hK_nn i),
          zero_div, zero_mul, zero_mul]
    have habs : |∑ i, nadarayaWatsonWeight K h x z i * m (x i) - m z| ≤ L * h ^ β :=
      ((abs_sum_mul_sub_le_of_holder hw_nn hw_sum hm).trans
        (mul_le_mul_of_nonneg_left (Finset.sum_le_sum fun i _ ↦ hdist_w i) hL)).trans_eq
        (by rw [← Finset.sum_mul, hw_sum, one_mul])
    refine (sq_le_sq.mpr (by rwa [abs_of_nonneg (mul_nonneg hL (Real.rpow_nonneg hh.le β))])
      ).trans_eq ?_
    rw [mul_pow, ← Real.rpow_natCast (h ^ β) 2, ← Real.rpow_mul hh.le]; ring_nf
  simp only [nadarayaWatsonEstimator_apply]
  rw [integral_linearSmoother_sub_sq x (nadarayaWatsonWeight K h x z) m z hindep hY hmean]
  by_cases hN : localBallCount z (r * h) x = 0
  · have hR0 : localBallCountRecip z (r * h) x = 0 := by rw [localBallCountRecip_apply, hN]; simp
    rw [hR0, Set.indicator_of_mem (Set.mem_singleton_iff.mpr hN) (1 : ℕ → ℝ), Pi.one_apply,
      mul_zero, add_zero, mul_one]
    have hL2_nn : 0 ≤ L ^ 2 * h ^ (2 * β) :=
      mul_nonneg (sq_nonneg L) (Real.rpow_nonneg hh.le (2 * β))
    by_cases hS : nadarayaWatsonDenom K h x z = 0
    · simp only [nadarayaWatsonWeight_of_eq_zero hS, zero_mul, Finset.sum_const_zero, zero_sub,
        neg_sq, zero_pow (by decide : 2 ≠ 0), add_zero]; linarith
    · have hvar_sum : ∑ i, nadarayaWatsonWeight K h x z i ^ 2 * Var[Y i; μ] ≤ v :=
        (show ∑ i, nadarayaWatsonWeight K h x z i ^ 2 * Var[Y i; μ] ≤
          (∑ i, nadarayaWatsonWeight K h x z i ^ 2) * v by
            rw [Finset.sum_mul]; exact Finset.sum_le_sum fun i _ ↦
              mul_le_mul_of_nonneg_left (hvar i) (sq_nonneg _)).trans
          (by simpa using mul_le_mul_of_nonneg_right (sum_nwWeight_sq_le_one_of_apply hK_nn) hv)
      linarith [hbias_sq hS, sq_nonneg (m z)]
  · have hR_ne : localBallCountRecip z (r * h) x = (localBallCount z (r * h) x : ℝ)⁻¹ := by
      rw [localBallCountRecip_apply]; exact ite_eq_right_iff.mpr fun h0 ↦ absurd h0 hN
    rw [Set.indicator_of_notMem (by simpa using hN) (1 : ℕ → ℝ), hR_ne, mul_zero, add_zero]
    have hN_pos : 0 < (localBallCount z (r * h) x : ℝ) :=
      Nat.cast_pos.mpr (Nat.pos_of_ne_zero hN)
    have hdenom_ge : c₁ * (localBallCount z (r * h) x : ℝ) ≤ nadarayaWatsonDenom K h x z := by
      rw [nadarayaWatsonDenom_apply, localBallCount_apply, Nat.cast_sum, Finset.mul_sum]
      refine Finset.sum_le_sum fun i _ ↦ ?_
      by_cases hball : x i ∈ Metric.closedBall z (r * h)
      · have hdist : dist z (x i) ≤ r * h := by rw [dist_comm]; exact Metric.mem_closedBall.mp hball
        have hmem_Icc : dist z (x i) / h ∈ Set.Icc 0 r := ⟨hu_nn i, (div_le_iff₀ hh).mpr hdist⟩
        have hlow := (hK _ (hu_nn i)).1
        rw [Set.indicator_of_mem hmem_Icc, Pi.one_apply, mul_one] at hlow
        simpa [Set.indicator_of_mem hball] using hlow
      · simpa [Set.indicator_of_notMem hball] using hK_nn i
    have hdenom_pos : 0 < nadarayaWatsonDenom K h x z := (mul_pos hc₁ hN_pos).trans_le hdenom_ge
    have hsq_sum : ∑ i, nadarayaWatsonWeight K h x z i ^ 2 ≤
        (c₂ / c₁) * (localBallCount z (r * h) x : ℝ)⁻¹ := by
      rw [show ∑ i, nadarayaWatsonWeight K h x z i ^ 2 =
        (∑ i, K (dist z (x i) / h) ^ 2) / nadarayaWatsonDenom K h x z ^ 2 by
          rw [Finset.sum_div]; exact Finset.sum_congr rfl fun i _ ↦ by
            rw [nadarayaWatsonWeight_of_ne_zero hdenom_pos.ne', div_pow]]
      have hnum_le : ∑ i, K (dist z (x i) / h) ^ 2 ≤ c₂ * nadarayaWatsonDenom K h x z := by
        rw [nadarayaWatsonDenom_apply, Finset.mul_sum]
        exact Finset.sum_le_sum fun i _ ↦ by nlinarith [hK_nn i, hK_up i]
      exact ((div_le_div_of_nonneg_right hnum_le (sq_nonneg _)).trans_eq
        (by field_simp [hdenom_pos.ne'])).trans
        ((div_le_div_of_nonneg_left hc₂ (mul_pos hc₁ hN_pos) hdenom_ge).trans_eq
          (by rw [div_mul_eq_div_div, div_eq_mul_inv]))
    have hvar_bound : ∑ i, nadarayaWatsonWeight K h x z i ^ 2 * Var[Y i; μ] ≤
        (c₂ * v / c₁) * (localBallCount z (r * h) x : ℝ)⁻¹ :=
      (show ∑ i, nadarayaWatsonWeight K h x z i ^ 2 * Var[Y i; μ] ≤
        (∑ i, nadarayaWatsonWeight K h x z i ^ 2) * v by
          rw [Finset.sum_mul]; exact Finset.sum_le_sum fun i _ ↦
            mul_le_mul_of_nonneg_left (hvar i) (sq_nonneg _)).trans
        ((mul_le_mul_of_nonneg_right hsq_sum hv).trans_eq (by ring))
    linarith [hbias_sq hdenom_pos.ne']

private lemma mse_slice_le {α κ : Type*} [PseudoMetricSpace α] [Fintype κ] [Nonempty κ]
    (μ_ε : Measure (κ → ℝ)) [IsProbabilityMeasure μ_ε]
    {K : ℝ → ℝ} {r c₁ c₂ h L β v : ℝ} {z : α} {m : α → ℝ} (hc₁ : 0 < c₁) (hc₁₂ : c₁ ≤ c₂)
    (hK : ∀ u ≥ 0,
      c₁ * (Set.Icc 0 r).indicator 1 u ≤ K u ∧ K u ≤ c₂ * (Set.Icc 0 1).indicator 1 u)
    (hL : 0 ≤ L) (hβ : 0 < β) (hm : ∀ u, |m u - m z| ≤ L * dist z u ^ β) (hh : 0 < h)
    (hε_indep : Pairwise fun i j ↦ (fun ε : κ → ℝ ↦ ε i) ⟂ᵢ[μ_ε] (fun ε : κ → ℝ ↦ ε j))
    (hε_lp : ∀ i, MemLp (fun ε : κ → ℝ ↦ ε i) 2 μ_ε) (hε_mean : ∀ i, ∫ ε, ε i ∂μ_ε = 0)
    (hε_var : ∀ i, Var[fun ε : κ → ℝ ↦ ε i; μ_ε] ≤ v) (x : κ → α) :
    ∫ ε, (nadarayaWatsonEstimator K h x (fun i ↦ m (x i) + ε i) z - m z) ^ 2 ∂μ_ε ≤
      L ^ 2 * h ^ (2 * β) + (c₂ * v / c₁) * localBallCountRecip z (r * h) x +
        (v + m z ^ 2) * ({0} : Set ℕ).indicator 1 (localBallCount z (r * h) x) :=
  mse_nadarayaWatsonEstimator_fixed_le hc₁ hc₁₂ hK hL hβ hm hh x
    (fun i j hij ↦ (hε_indep hij).comp (measurable_const_add _) (measurable_const_add _))
    (fun i ↦ (memLp_const (m (x i))).add (hε_lp i))
    (fun i ↦ by rw [integral_add (integrable_const _) ((hε_lp i).integrable one_le_two),
      integral_const, probReal_univ, one_smul, hε_mean i, add_zero])
    (fun i ↦ by rw [variance_const_add (hε_lp i).aestronglyMeasurable (m (x i))]; exact hε_var i)

variable {α κ : Type*} [PseudoMetricSpace α] [MeasurableSpace α] [OpensMeasurableSpace α]
  [Fintype κ]

/-- Product measurability of $(x, \varepsilon) \mapsto \hat{m}_{K, h}(x, m(x) + \varepsilon; z)$. -/
theorem measurable_nadarayaWatsonEstimator_prod {K : ℝ → ℝ} (hK_meas : Measurable K) (h : ℝ)
    {m : α → ℝ} (hm_meas : Measurable m) (z : α) :
    Measurable (fun p : (κ → α) × (κ → ℝ) ↦
      nadarayaWatsonEstimator K h p.1 (fun i ↦ m (p.1 i) + p.2 i) z) := by
  have hK_coord : ∀ i : κ, Measurable (fun x : κ → α ↦ K (dist z (x i) / h)) := fun i ↦
    hK_meas.comp (((continuous_const.dist continuous_id).measurable.comp
      (measurable_pi_apply i)).div_const h)
  have hdenom : Measurable (fun x : κ → α ↦ nadarayaWatsonDenom K h x z) :=
    Finset.measurable_sum Finset.univ fun i _ ↦ hK_coord i
  have hweight : ∀ i : κ, Measurable (fun x : κ → α ↦ nadarayaWatsonWeight K h x z i) := fun i ↦
    Measurable.ite (measurableSet_eq_fun hdenom measurable_const)
      measurable_const ((hK_coord i).div hdenom)
  exact Finset.measurable_sum Finset.univ fun i _ ↦ ((hweight i).comp measurable_fst).mul
    ((hm_meas.comp ((measurable_pi_apply i).comp measurable_fst)).add
      ((measurable_pi_apply i).comp measurable_snd))

variable [Nonempty κ]

/-- Joint Bochner integrability of $(\hat{m}_{K, h}(x, m(x) + \varepsilon; z) - m(z))^2$ under
$P_X^{\otimes \kappa} \otimes \mu_\varepsilon$. -/
theorem integrable_nadarayaWatsonEstimator_sub_sq_prod (P_X : Measure α) [IsProbabilityMeasure P_X]
    (μ_ε : Measure (κ → ℝ)) [IsProbabilityMeasure μ_ε]
    {K : ℝ → ℝ} {r c₁ c₂ h L β v : ℝ} {z : α} {m : α → ℝ}
    (hc₁ : 0 < c₁) (hc₁₂ : c₁ ≤ c₂) (hK_meas : Measurable K)
    (hK : ∀ u ≥ 0,
      c₁ * (Set.Icc 0 r).indicator 1 u ≤ K u ∧ K u ≤ c₂ * (Set.Icc 0 1).indicator 1 u)
    (hm_meas : Measurable m) (hL : 0 ≤ L) (hβ : 0 < β)
    (hm : ∀ u, |m u - m z| ≤ L * dist z u ^ β) (hh : 0 < h)
    (hε_indep : Pairwise fun i j ↦ (fun ε : κ → ℝ ↦ ε i) ⟂ᵢ[μ_ε] (fun ε : κ → ℝ ↦ ε j))
    (hε_lp : ∀ i, MemLp (fun ε : κ → ℝ ↦ ε i) 2 μ_ε) (hε_mean : ∀ i, ∫ ε, ε i ∂μ_ε = 0)
    (hε_var : ∀ i, Var[fun ε : κ → ℝ ↦ ε i; μ_ε] ≤ v) :
    Integrable (fun p : (κ → α) × (κ → ℝ) ↦
      (nadarayaWatsonEstimator K h p.1 (fun i ↦ m (p.1 i) + p.2 i) z - m z) ^ 2)
      ((Measure.pi fun _ : κ ↦ P_X).prod μ_ε) := by
  let f : (κ → α) × (κ → ℝ) → ℝ := fun p ↦
    (nadarayaWatsonEstimator K h p.1 (fun i ↦ m (p.1 i) + p.2 i) z - m z) ^ 2
  have hf_meas : Measurable f :=
    ((measurable_nadarayaWatsonEstimator_prod hK_meas h hm_meas z).sub measurable_const).pow_const 2
  have hv : 0 ≤ v := by
    obtain ⟨i₀⟩ := ‹Nonempty κ›; exact (variance_nonneg _ μ_ε).trans (hε_var i₀)
  let C : ℝ := L ^ 2 * h ^ (2 * β) + c₂ * v / c₁ + (v + m z ^ 2)
  have hslice_le : ∀ x : κ → α,
      ∫⁻ ε, ENNReal.ofReal (f (x, ε)) ∂μ_ε ≤ ENNReal.ofReal C := fun x ↦ by
    have hint_x : Integrable (fun ε ↦ f (x, ε)) μ_ε :=
      integrable_linearSmoother_sub_sq (nadarayaWatsonWeight K h x z)
        (fun i ↦ (memLp_const (m (x i))).add (hε_lp i)) (m z)
    rw [← ofReal_integral_eq_lintegral_ofReal hint_x
      (Filter.Eventually.of_forall fun _ ↦ sq_nonneg _)]
    refine ENNReal.ofReal_le_ofReal ?_
    have hR_le : localBallCountRecip z (r * h) x ≤ 1 := by
      rw [localBallCountRecip_eq_eventCountRecip]; exact eventCountRecip_le_one _ x
    have hind_le : ({0} : Set ℕ).indicator (1 : ℕ → ℝ) (localBallCount z (r * h) x) ≤ 1 := by
      by_cases h0 : (localBallCount z (r * h) x) ∈ ({0} : Set ℕ)
      · rw [Set.indicator_of_mem h0]; exact le_rfl
      · rw [Set.indicator_of_notMem h0]; exact zero_le_one
    exact (mse_slice_le μ_ε hc₁ hc₁₂ hK hL hβ hm hh hε_indep hε_lp hε_mean hε_var x).trans
      (add_le_add (add_le_add le_rfl
        (mul_le_of_le_one_right (div_nonneg (mul_nonneg (hc₁.le.trans hc₁₂) hv) hc₁.le) hR_le))
        (mul_le_of_le_one_right (add_nonneg hv (sq_nonneg (m z))) hind_le))
  refine ⟨hf_meas.aestronglyMeasurable, ?_⟩
  rw [hasFiniteIntegral_iff_ofReal (Filter.Eventually.of_forall fun _ ↦ sq_nonneg _),
    lintegral_prod _ hf_meas.ennreal_ofReal.aemeasurable]
  exact (lintegral_mono hslice_le).trans_lt (by simp)

/-- Distribution-free random-design Nadaraya--Watson MSE bound under $P_X^{\otimes \kappa} \otimes
\mu_\varepsilon$ when $(P_X)_{\mathbb{R}}(\overline{B}(z, r h)) > 0$. -/
theorem mse_nadarayaWatsonEstimator_prod_le (P_X : Measure α) [IsProbabilityMeasure P_X]
    (μ_ε : Measure (κ → ℝ)) [IsProbabilityMeasure μ_ε]
    {K : ℝ → ℝ} {r c₁ c₂ h L β v : ℝ} {z : α} {m : α → ℝ}
    (hc₁ : 0 < c₁) (hc₁₂ : c₁ ≤ c₂) (hK_meas : Measurable K)
    (hK : ∀ u ≥ 0,
      c₁ * (Set.Icc 0 r).indicator 1 u ≤ K u ∧ K u ≤ c₂ * (Set.Icc 0 1).indicator 1 u)
    (hm_meas : Measurable m) (hL : 0 ≤ L) (hβ : 0 < β)
    (hm : ∀ u, |m u - m z| ≤ L * dist z u ^ β) (hh : 0 < h)
    (hp_pos : 0 < P_X.real (Metric.closedBall z (r * h)))
    (hε_indep : Pairwise fun i j ↦ (fun ε : κ → ℝ ↦ ε i) ⟂ᵢ[μ_ε] (fun ε : κ → ℝ ↦ ε j))
    (hε_lp : ∀ i, MemLp (fun ε : κ → ℝ ↦ ε i) 2 μ_ε) (hε_mean : ∀ i, ∫ ε, ε i ∂μ_ε = 0)
    (hε_var : ∀ i, Var[fun ε : κ → ℝ ↦ ε i; μ_ε] ≤ v) :
    ∫ p : (κ → α) × (κ → ℝ),
        (nadarayaWatsonEstimator K h p.1 (fun i ↦ m (p.1 i) + p.2 i) z - m z) ^ 2
        ∂((Measure.pi fun _ : κ ↦ P_X).prod μ_ε) ≤
      L ^ 2 * h ^ (2 * β) +
        (2 * c₂ * v / c₁ + v + m z ^ 2) /
          (((Fintype.card κ : ℝ) + 1) * P_X.real (Metric.closedBall z (r * h))) := by
  let P_pi : Measure (κ → α) := Measure.pi fun _ : κ ↦ P_X
  let B : Set α := Metric.closedBall z (r * h)
  have hB : MeasurableSet B := Metric.isClosed_closedBall.measurableSet
  let A : κ → Set (κ → α) := fun i ↦ (Function.eval i : (κ → α) → α) ⁻¹' B
  have hA_meas : ∀ i, MeasurableSet (A i) := fun i ↦ hB.preimage (measurable_pi_apply i)
  have hA_indep : iIndepSet A P_pi := (iIndepSet_iff_meas_biInter hA_meas).mpr fun s ↦
    (iIndepFun_pi (μ := fun _ : κ ↦ P_X) (fun _ : κ ↦ aemeasurable_id)).meas_biInter (S := s)
      fun _ _ ↦ ⟨B, hB, rfl⟩
  have hA_prob : ∀ i, P_pi.real (A i) = P_X.real B := fun i ↦ by
    rw [← map_measureReal_apply (measurable_pi_apply i) hB,
      (measurePreserving_eval (fun _ : κ ↦ P_X) i).map_eq]
  have hv : 0 ≤ v := by
    obtain ⟨i₀⟩ := ‹Nonempty κ›; exact (variance_nonneg _ μ_ε).trans (hε_var i₀)
  have hc₂ : 0 ≤ c₂ := hc₁.le.trans hc₁₂
  rw [integral_prod _ (integrable_nadarayaWatsonEstimator_sub_sq_prod P_X μ_ε hc₁ hc₁₂ hK_meas hK
    hm_meas hL hβ hm hh hε_indep hε_lp hε_mean hε_var)]
  let S₀ : Set (κ → α) := {x | eventCount A x = 0}
  have hS₀_meas : MeasurableSet S₀ :=
    (measurableSet_singleton 0).preimage (measurable_eventCount hA_meas)
  let g₁ : (κ → α) → ℝ := fun _ ↦ L ^ 2 * h ^ (2 * β)
  let g₂ : (κ → α) → ℝ := fun x ↦ (c₂ * v / c₁) * eventCountRecip A x
  let g₃ : (κ → α) → ℝ := fun x ↦ (v + m z ^ 2) * S₀.indicator 1 x
  have hslice : ∀ x : κ → α,
      ∫ ε, (nadarayaWatsonEstimator K h x (fun i ↦ m (x i) + ε i) z - m z) ^ 2 ∂μ_ε ≤
        ((g₁ + g₂) + g₃) x := fun x ↦ by
    have hcond := mse_slice_le μ_ε hc₁ hc₁₂ hK hL hβ hm hh hε_indep hε_lp hε_mean hε_var x
    rw [localBallCountRecip_eq_eventCountRecip, localBallCount_eq_eventCount] at hcond
    have hind_eq : ({0} : Set ℕ).indicator (1 : ℕ → ℝ) (eventCount A x) = S₀.indicator 1 x := by
      by_cases h0 : eventCount A x = 0
      · rw [Set.indicator_of_mem (Set.mem_singleton_iff.mpr h0), Set.indicator_of_mem h0]; rfl
      · rw [Set.indicator_of_notMem (by simpa using h0), Set.indicator_of_notMem h0]
    change _ ≤ L ^ 2 * h ^ (2 * β) + (c₂ * v / c₁) * eventCountRecip A x +
      (v + m z ^ 2) * ({0} : Set ℕ).indicator (1 : ℕ → ℝ) (eventCount A x) at hcond
    rwa [hind_eq] at hcond
  have hint1 : Integrable g₁ P_pi := integrable_const _
  have hint2 : Integrable g₂ P_pi := (integrable_eventCountRecip hA_meas).const_mul _
  have hint3 : Integrable g₃ P_pi := ((integrable_const (1 : ℝ)).indicator hS₀_meas).const_mul _
  have hmono := integral_mono_of_nonneg
    (Filter.Eventually.of_forall fun _ ↦ integral_nonneg fun _ ↦ sq_nonneg _)
    ((hint1.add hint2).add hint3) (Filter.Eventually.of_forall hslice)
  have hrhs : ∫ x, ((g₁ + g₂) + g₃) x ∂P_pi = L ^ 2 * h ^ (2 * β) +
      (c₂ * v / c₁) * (∫ x, eventCountRecip A x ∂P_pi) + (v + m z ^ 2) * P_pi.real S₀ := by
    change ∫ x, ((g₁ + g₂) x + g₃ x) ∂P_pi = _
    rw [integral_add (hint1.add hint2) hint3, show (∫ x, (g₁ + g₂) x ∂P_pi) =
      ∫ x, (g₁ x + g₂ x) ∂P_pi from rfl, integral_add hint1 hint2]; dsimp only [g₁, g₂, g₃]
    rw [integral_const, probReal_univ, one_smul, integral_const_mul, integral_const_mul,
      integral_indicator_one hS₀_meas]
  have hR_le := integral_eventCountRecip_le hA_indep hA_meas hp_pos measureReal_le_one hA_prob
  have hP0_le := measureReal_eventCount_eq_zero_le hA_indep hA_meas hp_pos
    measureReal_le_one hA_prob
  have : 0 ≤ c₂ * v / c₁ := div_nonneg (mul_nonneg hc₂ hv) hc₁.le
  have : 0 ≤ v + m z ^ 2 := add_nonneg hv (sq_nonneg _)
  exact (hmono.trans_eq hrhs).trans ((by gcongr : _ ≤ L ^ 2 * h ^ (2 * β) +
    (c₂ * v / c₁) * (2 / (((Fintype.card κ : ℝ) + 1) * P_X.real B)) +
    (v + m z ^ 2) * (1 / (((Fintype.card κ : ℝ) + 1) * P_X.real B))).trans_eq (by ring))

/-- Metric-space lower-density minimax MSE rate for boxed Nadaraya--Watson regression at bandwidth
$h = c\,|\kappa|^{-1 / (2\beta + d)}$. -/
theorem mse_nadarayaWatsonEstimator_prod_le_minimax (P_X : Measure α) [IsProbabilityMeasure P_X]
    (μ_ε : Measure (κ → ℝ)) [IsProbabilityMeasure μ_ε]
    {K : ℝ → ℝ} {r c₁ c₂ c₀ d c h L β v : ℝ} {z : α} {m : α → ℝ}
    (hc₁ : 0 < c₁) (hc₁₂ : c₁ ≤ c₂) (hK_meas : Measurable K)
    (hK : ∀ u ≥ 0,
      c₁ * (Set.Icc 0 r).indicator 1 u ≤ K u ∧ K u ≤ c₂ * (Set.Icc 0 1).indicator 1 u)
    (hm_meas : Measurable m) (hL : 0 ≤ L) (hβ : 0 < β)
    (hm : ∀ u, |m u - m z| ≤ L * dist z u ^ β) (hc₀ : 0 < c₀) (hd : 0 < d) (hc : 0 < c)
    (hh : h = c * (Fintype.card κ : ℝ) ^ (-1 / (2 * β + d)))
    (hball : c₀ * h ^ d ≤ P_X.real (Metric.closedBall z (r * h)))
    (hε_indep : Pairwise fun i j ↦ (fun ε : κ → ℝ ↦ ε i) ⟂ᵢ[μ_ε] (fun ε : κ → ℝ ↦ ε j))
    (hε_lp : ∀ i, MemLp (fun ε : κ → ℝ ↦ ε i) 2 μ_ε) (hε_mean : ∀ i, ∫ ε, ε i ∂μ_ε = 0)
    (hε_var : ∀ i, Var[fun ε : κ → ℝ ↦ ε i; μ_ε] ≤ v) :
    ∫ p : (κ → α) × (κ → ℝ),
        (nadarayaWatsonEstimator K h p.1 (fun i ↦ m (p.1 i) + p.2 i) z - m z) ^ 2
        ∂((Measure.pi fun _ : κ ↦ P_X).prod μ_ε) ≤
      (L ^ 2 * c ^ (2 * β) + (2 * c₂ * v / c₁ + v + m z ^ 2) / (c₀ * c ^ d)) *
        (Fintype.card κ : ℝ) ^ (-2 * β / (2 * β + d)) := by
  let N : ℝ := (Fintype.card κ : ℝ)
  have hN_pos : 0 < N := Nat.cast_pos.mpr Fintype.card_pos
  have hh_pos : 0 < h := by rw [hh]; exact mul_pos hc (Real.rpow_pos_of_pos hN_pos _)
  have hstep := mse_nadarayaWatsonEstimator_prod_le P_X μ_ε hc₁ hc₁₂ hK_meas hK hm_meas hL hβ hm
    hh_pos ((mul_pos hc₀ (Real.rpow_pos_of_pos hh_pos d)).trans_le hball)
    hε_indep hε_lp hε_mean hε_var
  have hv : 0 ≤ v := by
    obtain ⟨i₀⟩ := ‹Nonempty κ›; exact (variance_nonneg _ μ_ε).trans (hε_var i₀)
  have hc₂ : 0 ≤ c₂ := hc₁.le.trans hc₁₂
  have hh_2β : h ^ (2 * β) = c ^ (2 * β) * N ^ (-2 * β / (2 * β + d)) := by
    rw [hh, Real.mul_rpow hc.le (Real.rpow_nonneg hN_pos.le _), ← Real.rpow_mul hN_pos.le]
    congr 2; ring
  have hN_hd : N * (c₀ * h ^ d) = (c₀ * c ^ d) * N ^ (2 * β / (2 * β + d)) := by
    rw [show h ^ d = c ^ d * N ^ (-d / (2 * β + d)) by
      rw [hh, Real.mul_rpow hc.le (Real.rpow_nonneg hN_pos.le _), ← Real.rpow_mul hN_pos.le]
      congr 2; ring, show N * (c₀ * (c ^ d * N ^ (-d / (2 * β + d)))) =
      (c₀ * c ^ d) * (N ^ (1 : ℝ) * N ^ (-d / (2 * β + d))) by rw [Real.rpow_one]; ring,
      ← Real.rpow_add hN_pos, show (1 : ℝ) + (-d / (2 * β + d)) = 2 * β / (2 * β + d) by
        field_simp [show (2 * β + d : ℝ) ≠ 0 by linarith]; ring]
  have hdenom_le : (c₀ * c ^ d) * N ^ (2 * β / (2 * β + d)) ≤
      (N + 1) * P_X.real (Metric.closedBall z (r * h)) :=
    hN_hd ▸ mul_le_mul (by linarith) hball
      (mul_nonneg hc₀.le (Real.rpow_nonneg hh_pos.le d)) (by linarith)
  have hvar_term : (2 * c₂ * v / c₁ + v + m z ^ 2) /
        ((N + 1) * P_X.real (Metric.closedBall z (r * h))) ≤
      ((2 * c₂ * v / c₁ + v + m z ^ 2) / (c₀ * c ^ d)) * N ^ (-2 * β / (2 * β + d)) :=
    (div_le_div_of_nonneg_left
      (add_nonneg (add_nonneg (div_nonneg (by positivity) hc₁.le) hv) (sq_nonneg _))
      (mul_pos (mul_pos hc₀ (Real.rpow_pos_of_pos hc d)) (Real.rpow_pos_of_pos hN_pos _))
      hdenom_le).trans_eq (by
        rw [div_mul_eq_div_div, div_eq_mul_inv, ← Real.rpow_neg hN_pos.le]; congr 2; ring)
  refine hstep.trans ((?_ : _ ≤ L ^ 2 * (c ^ (2 * β) * N ^ (-2 * β / (2 * β + d))) +
    ((2 * c₂ * v / c₁ + v + m z ^ 2) / (c₀ * c ^ d)) *
      N ^ (-2 * β / (2 * β + d))).trans_eq (by ring))
  rw [hh_2β]; gcongr
end RandomDesignNadarayaWatson

end ProbabilityTheory
