module

public import PaperLib.Statistics.TimeSeries.BeveridgeNelson
public import Mathlib.RingTheory.PowerSeries.Basic

import Mathlib.RingTheory.PowerSeries.Inverse

/-!
# ARMA Rational Transfer Filters, State-Space Innovation Systems, and $L^p$ Stability

Polynomial backward-shift operators (`backShift`, `polyLagFilter`), formal ARMA rational transfer
series (`armaTransferSeries`, `armaTransferCoeff`), exponentially stable state-space realizations
(`IsExpStableMatrix`, `stateSpaceMarkov`, `stateSpaceState`, `stateSpaceOutput`), steady-state and
truncated inverse innovation filters (`state_recursion_inverse`, `stateSpaceState_inverse_recovery`,
`truncFilterState`), $L^p$ filter stability, and concrete `Fin 2` and 1D ARMA(1,1) witnesses.

## Main declarations

- `ProbabilityTheory.backShift`, `ProbabilityTheory.polyLagFilter`,
  `ProbabilityTheory.polyLagFilter_mul`: backward-shift operator and polynomial lag algebra.
- `ProbabilityTheory.armaTransferSeries`, `ProbabilityTheory.armaTransferCoeff`,
  `ProbabilityTheory.sum_coeff_mul_armaTransferCoeff`,
  `ProbabilityTheory.armaTransferSeries_mul_left`,
  `ProbabilityTheory.polyLagFilter_tsum_armaTransferCoeff`,
  `ProbabilityTheory.polyLagFilter_causalLinearProcess_armaTransferCoeff_ae`: rational transfer
  series $D(X) / C(X)$, convolution recurrence, factor cancellation, and exact ARMA equations.
- `ProbabilityTheory.IsExpStableMatrix`, `ProbabilityTheory.isExpStableMatrix_of_rowSum_lt_one`,
  `ProbabilityTheory.stateSpaceMarkov`, `ProbabilityTheory.stateSpaceState`,
  `ProbabilityTheory.stateSpaceOutput`, `ProbabilityTheory.IsExpStableMatrix.stateSpaceState_succ`,
  `ProbabilityTheory.IsExpStableMatrix.stateSpaceOutput_eq_causalLinearProcess`: exponential
  matrix stability and causal state-space innovation realizations.
- `ProbabilityTheory.state_recursion_inverse`,
  `ProbabilityTheory.IsExpStableMatrix.eq_stateSpaceState_of_bdd_recursion`,
  `ProbabilityTheory.stateSpaceState_inverse_recovery`,
  `ProbabilityTheory.stateSpaceOutput_sub_dotProduct_inverse_recovery`,
  `ProbabilityTheory.truncFilterState`, `ProbabilityTheory.truncFilterState_sub_eq_pow_mulVec`,
  `ProbabilityTheory.exists_truncFilterState_error_bound`: inverse innovation recursion, exact
  steady-state recovery, and exponential initialization-error decay.
- `ProbabilityTheory.ae_summable_abs_mul_lag_of_eLpNorm_le`,
  `ProbabilityTheory.eLpNorm_causalLinearProcess_le`,
  `ProbabilityTheory.memLp_causalLinearProcess_of_eLpNorm_le`: almost-sure convergence and $L^p$
  stability ($1 \le p \le \infty$) of absolutely summable causal linear filters.
- `ProbabilityTheory.armaTransferCoeff_arma11_eq_stateSpaceMarkov`,
  `ProbabilityTheory.arma11_innovation_recovery`: 1D ARMA(1,1) transfer and recovery witnesses.
-/

@[expose] public section

open MeasureTheory Filter
open scoped ProbabilityTheory Topology ENNReal NNReal

namespace ProbabilityTheory

/-! ### 1. Backward-shift and polynomial lag operators -/

section PolyLagOperators

/-- Backward-shift (lag) operator $(q^{-1} x)_n = x_{n - 1}$ on a bi-infinite sequence. -/
def backShift {E : Type*} (x : ℤ → E) (n : ℤ) : E := x (n - 1)

lemma backShift_def {E : Type*} (x : ℤ → E) : backShift x = fun n ↦ x (n - 1) := rfl

@[simp, grind =] lemma backShift_apply {E : Type*} (x : ℤ → E) (n : ℤ) :
    backShift x n = x (n - 1) := rfl

/-- Iterating `backShift` $k$ times shifts the time index backward by $k$. -/
lemma backShift_iterate {E : Type*} (x : ℤ → E) (k : ℕ) (n : ℤ) :
    backShift^[k] x n = x (n - (k : ℤ)) := by
  induction k generalizing n with
  | zero => simp
  | succ k ih => rw [Function.iterate_succ_apply', backShift_apply, ih]; congr 1; push_cast; ring

variable {E : Type*} [AddCommMonoid E] [Module ℝ E]

/-- Polynomial backward-shift operator
$(P(q^{-1}) x)_n = \sum_{k \in \mathrm{supp}(P)} p_k x_{n - k}$ on sequences in a real module. -/
def polyLagFilter (P : Polynomial ℝ) (x : ℤ → E) (n : ℤ) : E :=
  ∑ k ∈ P.support, P.coeff k • x (n - (k : ℤ))

lemma polyLagFilter_def (P : Polynomial ℝ) (x : ℤ → E) :
    polyLagFilter P x = fun n ↦ ∑ k ∈ P.support, P.coeff k • x (n - (k : ℤ)) := rfl

lemma polyLagFilter_eq_sum (P : Polynomial ℝ) (x : ℤ → E) (n : ℤ) :
    polyLagFilter P x n = ∑ k ∈ P.support, P.coeff k • x (n - (k : ℤ)) := rfl

/-- Any finset containing `P.support` computes `polyLagFilter P x n`. -/
lemma polyLagFilter_eq_sum_of_subset {P : Polynomial ℝ} {s : Finset ℕ}
    (hs : P.support ⊆ s) (x : ℤ → E) (n : ℤ) :
    polyLagFilter P x n = ∑ k ∈ s, P.coeff k • x (n - (k : ℤ)) :=
  Finset.sum_subset hs fun k _ hk ↦ by rw [Polynomial.notMem_support_iff.mp hk, zero_smul]

@[simp] lemma polyLagFilter_zero (x : ℤ → E) (n : ℤ) :
    polyLagFilter (0 : Polynomial ℝ) x n = 0 := by simp [polyLagFilter_eq_sum]

@[simp] lemma polyLagFilter_monomial (k : ℕ) (a : ℝ) (x : ℤ → E) (n : ℤ) :
    polyLagFilter (Polynomial.monomial k a) x n = a • x (n - (k : ℤ)) := by
  by_cases ha : a = 0
  · subst ha; simp
  · rw [polyLagFilter_eq_sum, Polynomial.support_monomial k ha, Finset.sum_singleton,
      Polynomial.coeff_monomial_same]

@[simp] lemma polyLagFilter_C (a : ℝ) (x : ℤ → E) (n : ℤ) :
    polyLagFilter (Polynomial.C a) x n = a • x n := by
  rw [← Polynomial.monomial_zero_left, polyLagFilter_monomial]; simp

@[simp] lemma polyLagFilter_one (x : ℤ → E) (n : ℤ) :
    polyLagFilter (1 : Polynomial ℝ) x n = x n := by simpa using polyLagFilter_C (1 : ℝ) x n

@[simp] lemma polyLagFilter_X (x : ℤ → E) (n : ℤ) :
    polyLagFilter Polynomial.X x n = x (n - 1) := by
  rw [← Polynomial.monomial_one_one_eq_X, polyLagFilter_monomial]; simp

lemma polyLagFilter_X_eq_backShift (x : ℤ → E) :
    polyLagFilter Polynomial.X x = backShift x := funext fun n ↦ polyLagFilter_X x n

@[simp] lemma polyLagFilter_add (P Q : Polynomial ℝ) (x : ℤ → E) (n : ℤ) :
    polyLagFilter (P + Q) x n = polyLagFilter P x n + polyLagFilter Q x n := by
  classical
  rw [polyLagFilter_eq_sum_of_subset Polynomial.support_add,
    polyLagFilter_eq_sum_of_subset Finset.subset_union_left,
    polyLagFilter_eq_sum_of_subset Finset.subset_union_right, ← Finset.sum_add_distrib]
  exact Finset.sum_congr rfl fun k _ ↦ by rw [Polynomial.coeff_add, add_smul]

@[simp] lemma polyLagFilter_smul (a : ℝ) (P : Polynomial ℝ) (x : ℤ → E) (n : ℤ) :
    polyLagFilter (a • P) x n = a • polyLagFilter P x n := by
  rw [polyLagFilter_eq_sum_of_subset (Polynomial.support_smul a P), polyLagFilter_eq_sum,
    Finset.smul_sum]
  exact Finset.sum_congr rfl fun k _ ↦ by rw [AddMonoidAlgebra.coeff_smul_apply, smul_eq_mul,
    mul_smul]

private lemma polyLagFilter_monomial_mul (k : ℕ) (a : ℝ) (Q : Polynomial ℝ) (x : ℤ → E) (n : ℤ) :
    polyLagFilter (Polynomial.monomial k a * Q) x n = a • polyLagFilter Q x (n - (k : ℤ)) := by
  refine Polynomial.induction_on' Q (fun p q hp hq ↦ ?_) (fun j b ↦ ?_)
  · rw [mul_add, polyLagFilter_add, polyLagFilter_add, smul_add, hp, hq]
  · rw [Polynomial.monomial_mul_monomial, polyLagFilter_monomial, polyLagFilter_monomial, mul_smul,
      show n - ((k + j : ℕ) : ℤ) = n - (k : ℤ) - (j : ℤ) by push_cast; ring]

/-- Composition law for polynomial lag operators: $(P Q)(q^{-1}) x = P(q^{-1}) (Q(q^{-1}) x)$. -/
theorem polyLagFilter_mul (P Q : Polynomial ℝ) (x : ℤ → E) :
    polyLagFilter (P * Q) x = polyLagFilter P (polyLagFilter Q x) := by
  funext n
  refine Polynomial.induction_on' P (fun p q hp hq ↦ ?_) (fun k a ↦ ?_)
  · rw [add_mul, polyLagFilter_add, polyLagFilter_add, hp, hq]
  · rw [polyLagFilter_monomial_mul, polyLagFilter_monomial]

end PolyLagOperators

section PolyLagOperatorsGroup

variable {E : Type*} [AddCommGroup E] [Module ℝ E]

@[simp] lemma polyLagFilter_neg (P : Polynomial ℝ) (x : ℤ → E) (n : ℤ) :
    polyLagFilter (-P) x n = -polyLagFilter P x n := by
  rw [show -P = (-1 : ℝ) • P by simp, polyLagFilter_smul, neg_one_smul]

@[simp] lemma polyLagFilter_sub (P Q : Polynomial ℝ) (x : ℤ → E) (n : ℤ) :
    polyLagFilter (P - Q) x n = polyLagFilter P x n - polyLagFilter Q x n := by
  rw [sub_eq_add_neg, polyLagFilter_add, polyLagFilter_neg, ← sub_eq_add_neg]

end PolyLagOperatorsGroup

/-- Pointwise evaluation of `polyLagFilter` on real-valued stochastic processes `ℤ → Ω → ℝ`. -/
lemma polyLagFilter_fun_apply {Ω : Type*} (P : Polynomial ℝ) (x : ℤ → Ω → ℝ) (n : ℤ) (ω : Ω) :
    polyLagFilter P x n ω = polyLagFilter P (fun t ↦ x t ω) n := by
  rw [polyLagFilter_eq_sum, polyLagFilter_eq_sum, Finset.sum_apply]
  exact Finset.sum_congr rfl fun _ _ ↦ rfl

/-! ### 2. Formal ARMA rational transfer series -/

section ARMATransferSeries

/-- Formal rational ARMA transfer power series
$H(X) = D(X) \cdot C(X)^{-1} \in \mathbb{R}\llbracket X \rrbracket$. -/
noncomputable def armaTransferSeries (C D : Polynomial ℝ) : PowerSeries ℝ :=
  (D : PowerSeries ℝ) * Ring.inverse (C : PowerSeries ℝ)

lemma armaTransferSeries_def (C D : Polynomial ℝ) :
    armaTransferSeries C D = (D : PowerSeries ℝ) * Ring.inverse (C : PowerSeries ℝ) := rfl

/-- $k$-th impulse-response coefficient of the rational ARMA transfer series $D(X) / C(X)$. -/
noncomputable def armaTransferCoeff (C D : Polynomial ℝ) (k : ℕ) : ℝ :=
  PowerSeries.coeff k (armaTransferSeries C D)

lemma armaTransferCoeff_def (C D : Polynomial ℝ) :
    armaTransferCoeff C D = fun k ↦ PowerSeries.coeff k (armaTransferSeries C D) := rfl

lemma armaTransferCoeff_apply (C D : Polynomial ℝ) (k : ℕ) :
    armaTransferCoeff C D k = PowerSeries.coeff k (armaTransferSeries C D) := rfl

private lemma isUnit_coe_of_coeff_zero_ne_zero {C : Polynomial ℝ} (hC : C.coeff 0 ≠ 0) :
    IsUnit (C : PowerSeries ℝ) := by
  rw [PowerSeries.isUnit_iff_constantCoeff, ← PowerSeries.coeff_zero_eq_constantCoeff,
    Polynomial.coeff_coe]
  exact isUnit_iff_ne_zero.mpr hC

/-- When $C(0) \neq 0$, the formal power series $C(X)$ is invertible and satisfies
$C(X) \cdot (D(X) / C(X)) = D(X)$. -/
theorem coe_mul_armaTransferSeries {C : Polynomial ℝ} (hC : C.coeff 0 ≠ 0) (D : Polynomial ℝ) :
    (C : PowerSeries ℝ) * armaTransferSeries C D = (D : PowerSeries ℝ) := by
  rw [armaTransferSeries_def, mul_left_comm,
    Ring.mul_inverse_cancel _ (isUnit_coe_of_coeff_zero_ne_zero hC), mul_one]

/-- Initial transfer coefficient $h_0 = D(0) / C(0)$ when $C(0) \neq 0$. -/
theorem armaTransferCoeff_zero_of_ne_zero {C : Polynomial ℝ} (hC : C.coeff 0 ≠ 0)
    (D : Polynomial ℝ) : armaTransferCoeff C D 0 = D.coeff 0 / C.coeff 0 := by
  have h0 := congrArg (PowerSeries.coeff 0) (coe_mul_armaTransferSeries hC D)
  rw [PowerSeries.coeff_zero_eq_constantCoeff, map_mul, ← PowerSeries.coeff_zero_eq_constantCoeff,
    Polynomial.coeff_coe, Polynomial.coeff_coe] at h0
  rw [eq_div_iff hC, mul_comm]; exact h0

/-- Initial transfer coefficient $h_0 = D(0)$ for a monic-at-zero denominator $C(0) = 1$. -/
theorem armaTransferCoeff_zero {C : Polynomial ℝ} (hC : C.coeff 0 = 1) (D : Polynomial ℝ) :
    armaTransferCoeff C D 0 = D.coeff 0 := by
  rw [armaTransferCoeff_zero_of_ne_zero (hC ▸ one_ne_zero) D, hC, div_one]

/-- Exact discrete convolution recurrence $\sum_{j=0}^k c_j h_{k - j} = d_k$ for the transfer
coefficients $h_k$ of $D(X) / C(X)$ when $C(0) \neq 0$. -/
theorem sum_coeff_mul_armaTransferCoeff {C : Polynomial ℝ} (hC : C.coeff 0 ≠ 0)
    (D : Polynomial ℝ) (k : ℕ) :
    ∑ j ∈ Finset.range (k + 1), C.coeff j * armaTransferCoeff C D (k - j) = D.coeff k := by
  have hk := congrArg (PowerSeries.coeff k) (coe_mul_armaTransferSeries hC D)
  rw [PowerSeries.coeff_mul, Finset.Nat.sum_antidiagonal_eq_sum_range_succ
    (fun i j ↦ PowerSeries.coeff i (C : PowerSeries ℝ) *
      PowerSeries.coeff j (armaTransferSeries C D))] at hk
  simpa only [Polynomial.coeff_coe, armaTransferCoeff_apply] using hk

/-- Cancellation of common polynomial factors with nonzero constant term in ARMA rational
transfer series: $(G D) / (G C) = D / C$. -/
theorem armaTransferSeries_mul_left {G C : Polynomial ℝ} (hG : G.coeff 0 ≠ 0) (hC : C.coeff 0 ≠ 0)
    (D : Polynomial ℝ) : armaTransferSeries (G * C) (G * D) = armaTransferSeries C D := by
  have hGC : (G * C).coeff 0 ≠ 0 := by rw [Polynomial.mul_coeff_zero]; exact mul_ne_zero hG hC
  refine (isUnit_coe_of_coeff_zero_ne_zero hGC).mul_left_cancel ?_
  rw [coe_mul_armaTransferSeries hGC, Polynomial.coe_mul, Polynomial.coe_mul, mul_assoc,
    coe_mul_armaTransferSeries hC]

/-- Common-factor cancellation on ARMA transfer impulse-response coefficients. -/
theorem armaTransferCoeff_mul_left {G C : Polynomial ℝ} (hG : G.coeff 0 ≠ 0) (hC : C.coeff 0 ≠ 0)
    (D : Polynomial ℝ) (k : ℕ) : armaTransferCoeff (G * C) (G * D) k = armaTransferCoeff C D k := by
  rw [armaTransferCoeff_apply, armaTransferSeries_mul_left hG hC, armaTransferCoeff_apply]

private lemma summable_abs_mul_lag_of_bdd {a : ℕ → ℝ} (ha : Summable (fun k : ℕ ↦ |a k|))
    {u : ℤ → ℝ} (hu : ∃ B : ℝ, ∀ t : ℤ, |u t| ≤ B) (t : ℤ) :
    Summable (fun k : ℕ ↦ |a k * u (t - (k : ℤ))|) := by
  obtain ⟨B, hB⟩ := hu
  exact Summable.of_nonneg_of_le (fun _ ↦ abs_nonneg _)
    (fun k ↦ by rw [abs_mul]; exact mul_le_mul_of_nonneg_left (hB _) (abs_nonneg _))
    (ha.mul_right B)

/-- Pointwise exact ARMA equation: if $C(0) \neq 0$ and the causal filter series
$y_t = \sum_{j=0}^{\infty} h_j u_{t - j}$ with $h_j = \text{armaTransferCoeff } C\; D\; j$
converges at every lag $n - k$ ($k \in \mathrm{supp}(C)$), then
$(C(q^{-1}) y)_n = (D(q^{-1}) u)_n$. -/
theorem polyLagFilter_tsum_armaTransferCoeff {C D : Polynomial ℝ} (hC : C.coeff 0 ≠ 0)
    {u : ℤ → ℝ} {n : ℤ}
    (hsum : ∀ k ∈ C.support,
      Summable (fun j : ℕ ↦ armaTransferCoeff C D j * u (n - (k : ℤ) - (j : ℤ)))) :
    polyLagFilter C (fun t ↦ ∑' j : ℕ, armaTransferCoeff C D j * u (t - (j : ℤ))) n =
      polyLagFilter D u n := by
  let g : ℕ → ℕ → ℝ := fun k m ↦
    if k ≤ m then C.coeff k * armaTransferCoeff C D (m - k) * u (n - (m : ℤ)) else 0
  have hg_shift : ∀ k j : ℕ,
      g k (j + k) = C.coeff k * (armaTransferCoeff C D j * u (n - (k : ℤ) - (j : ℤ))) :=
    fun k j ↦ by
      simp only [g, Nat.le_add_left, ↓reduceIte, Nat.add_sub_cancel, mul_assoc]
      congr 3; push_cast; ring
  have hg_sum : ∀ k ∈ C.support, Summable (g k) := fun k hk ↦ by
    rw [← summable_nat_add_iff k]; simpa only [hg_shift] using (hsum k hk).mul_left (C.coeff k)
  have hg_tsum : ∀ k ∈ C.support,
      (∑' m : ℕ, g k m) =
        C.coeff k * ∑' j : ℕ, armaTransferCoeff C D j * u (n - (k : ℤ) - (j : ℤ)) := fun k hk ↦ by
    have hsplit := ((summable_nat_add_iff k).mpr (hg_sum k hk)).hasSum.sum_range_add.tsum_eq
    have hzero : ∑ m ∈ Finset.range k, g k m = 0 := Finset.sum_eq_zero fun m hm ↦ by
      simp only [g, show ¬ k ≤ m by rw [Finset.mem_range] at hm; omega, ↓reduceIte]
    rw [hsplit, hzero, zero_add, ← tsum_mul_left]; exact tsum_congr (hg_shift k)
  have hinner : ∀ m : ℕ, (∑ k ∈ C.support, g k m) = D.coeff m * u (n - (m : ℤ)) := fun m ↦ by
    calc
      ∑ k ∈ C.support, g k m
          = ∑ k ∈ C.support.filter (· ∈ Finset.range (m + 1)),
              C.coeff k * armaTransferCoeff C D (m - k) * u (n - (m : ℤ)) := by
                rw [Finset.sum_filter]
                exact Finset.sum_congr rfl fun k _ ↦ by
                  simp only [g, Finset.mem_range, Nat.lt_succ_iff]
      _ = ∑ k ∈ Finset.range (m + 1),
            C.coeff k * armaTransferCoeff C D (m - k) * u (n - (m : ℤ)) :=
              Finset.sum_subset (fun k hk ↦ (Finset.mem_filter.mp hk).2) fun k hk hnot ↦ by
                have hk' : k ∉ C.support := fun hc ↦ hnot (Finset.mem_filter.mpr ⟨hc, hk⟩)
                rw [Polynomial.notMem_support_iff.mp hk', zero_mul, zero_mul]
      _ = (∑ k ∈ Finset.range (m + 1), C.coeff k * armaTransferCoeff C D (m - k)) *
            u (n - (m : ℤ)) := (Finset.sum_mul _ _ _).symm
      _ = D.coeff m * u (n - (m : ℤ)) := by rw [sum_coeff_mul_armaTransferCoeff hC D m]
  rw [polyLagFilter_eq_sum]; simp only [smul_eq_mul]
  calc
    ∑ k ∈ C.support, C.coeff k * ∑' j : ℕ, armaTransferCoeff C D j * u (n - (k : ℤ) - (j : ℤ))
        = ∑ k ∈ C.support, ∑' m : ℕ, g k m := Finset.sum_congr rfl fun k hk ↦ (hg_tsum k hk).symm
    _ = ∑' m : ℕ, ∑ k ∈ C.support, g k m := (Summable.tsum_finsetSum hg_sum).symm
    _ = ∑' m : ℕ, D.coeff m * u (n - (m : ℤ)) := tsum_congr hinner
    _ = ∑ m ∈ D.support, D.coeff m * u (n - (m : ℤ)) :=
          tsum_eq_sum fun m hm ↦ by rw [Polynomial.notMem_support_iff.mp hm, zero_mul]
    _ = polyLagFilter D u n := by rw [polyLagFilter_eq_sum]; simp only [smul_eq_mul]

/-- Almost-sure exact ARMA equation for a stochastic causal linear process driven by
`armaTransferCoeff C D`. -/
theorem polyLagFilter_causalLinearProcess_armaTransferCoeff_ae
    {Ω : Type*} {mΩ : MeasurableSpace Ω} {μ : Measure Ω}
    {C D : Polynomial ℝ} (hC : C.coeff 0 ≠ 0) {ε : ℤ → Ω → ℝ} {n : ℤ}
    (hsum : ∀ k ∈ C.support, ∀ᵐ ω ∂μ,
      Summable (fun j : ℕ ↦ armaTransferCoeff C D j * ε (n - (k : ℤ) - (j : ℤ)) ω)) :
    ∀ᵐ ω ∂μ,
      polyLagFilter C (causalLinearProcess (armaTransferCoeff C D) ε) n ω =
        polyLagFilter D ε n ω := by
  filter_upwards [(ae_ball_iff (Finset.countable_toSet _)).mpr hsum] with ω hω
  rw [polyLagFilter_fun_apply, polyLagFilter_fun_apply]
  exact polyLagFilter_tsum_armaTransferCoeff (u := fun t ↦ ε t ω) hC hω

/-- Exact ARMA equation for `causalLinearProcess (armaTransferCoeff C D) ε` when the transfer
coefficients are absolutely summable and the innovations are pointwise path-bounded. -/
theorem polyLagFilter_causalLinearProcess_armaTransferCoeff_of_bdd
    {Ω : Type*} {C D : Polynomial ℝ} (hC : C.coeff 0 ≠ 0)
    (hh : Summable (fun j : ℕ ↦ |armaTransferCoeff C D j|))
    {ε : ℤ → Ω → ℝ} (hbdd : ∀ ω : Ω, ∃ B : ℝ, ∀ t : ℤ, |ε t ω| ≤ B) (n : ℤ) :
    polyLagFilter C (causalLinearProcess (armaTransferCoeff C D) ε) n =
      polyLagFilter D ε n := by
  funext ω
  rw [polyLagFilter_fun_apply, polyLagFilter_fun_apply]
  exact polyLagFilter_tsum_armaTransferCoeff (u := fun t ↦ ε t ω) hC fun k _ ↦
    (summable_abs_mul_lag_of_bdd hh (hbdd ω) (n - (k : ℤ))).of_abs

end ARMATransferSeries

/-! ### 3. Exponentially stable matrices and state-space innovation representation -/

section ExpStableStateSpace

variable {d : ℕ}

private lemma abs_dotProduct_le (v w : Fin d → ℝ) {B : ℝ} (hw : ∀ i : Fin d, |w i| ≤ B) :
    |dotProduct v w| ≤ (∑ i : Fin d, |v i|) * B :=
  calc
    |dotProduct v w| ≤ ∑ i : Fin d, |v i| * |w i| := by
      simpa only [dotProduct, abs_mul] using
        Finset.abs_sum_le_sum_abs (fun i : Fin d ↦ v i * w i) Finset.univ
    _ ≤ ∑ i : Fin d, |v i| * B :=
      Finset.sum_le_sum fun i _ ↦ mul_le_mul_of_nonneg_left (hw i) (abs_nonneg _)
    _ = (∑ i : Fin d, |v i|) * B := (Finset.sum_mul _ _ _).symm

/-- A square real matrix $H \in \mathbb{R}^{d \times d}$ is exponentially stable if its powers
decay geometrically entrywise: there exist $C > 0$ and $\rho \in (0, 1)$ such that
$|(H^k)_{i j}| \le C \rho^k$ for all $k \in \mathbb{N}$ and $i, j \in \mathrm{Fin}\,d$. -/
def IsExpStableMatrix (H : Matrix (Fin d) (Fin d) ℝ) : Prop :=
  ∃ C > 0, ∃ ρ ∈ Set.Ioo (0 : ℝ) 1, ∀ k : ℕ, ∀ i j, |(H ^ k) i j| ≤ C * ρ ^ k

lemma isExpStableMatrix_def (H : Matrix (Fin d) (Fin d) ℝ) :
    IsExpStableMatrix H ↔
      ∃ C > 0, ∃ ρ ∈ Set.Ioo (0 : ℝ) 1, ∀ k : ℕ, ∀ i j, |(H ^ k) i j| ≤ C * ρ ^ k := Iff.rfl

/-- The zero matrix is exponentially stable in every dimension $d$. -/
theorem isExpStableMatrix_zero : IsExpStableMatrix (0 : Matrix (Fin d) (Fin d) ℝ) := by
  refine ⟨1, zero_lt_one, 1 / 2, ⟨by norm_num, by norm_num⟩, fun k i j ↦ ?_⟩
  cases k with
  | zero => rw [pow_zero, pow_zero, mul_one, Matrix.one_apply]; split_ifs <;> norm_num
  | succ k => rw [zero_pow (Nat.succ_ne_zero k), Matrix.zero_apply, abs_zero]; positivity

/-- The identity matrix is not exponentially stable in any positive dimension $d \ge 1$. -/
theorem not_isExpStableMatrix_one [NeZero d] :
    ¬ IsExpStableMatrix (1 : Matrix (Fin d) (Fin d) ℝ) := by
  rintro ⟨C, _, ρ, ⟨hρ0, hρ1⟩, hbound⟩
  have h1 : ∀ k : ℕ, (1 : ℝ) ≤ C * ρ ^ k := fun k ↦ by
    simpa only [one_pow, Matrix.one_apply_eq, abs_one] using hbound k 0 0
  have hlim : Tendsto (fun k : ℕ ↦ C * ρ ^ k) atTop (nhds 0) := by
    simpa only [mul_zero] using (tendsto_pow_atTop_nhds_zero_of_lt_one hρ0.le hρ1).const_mul C
  linarith [ge_of_tendsto' hlim h1]

/-- Exponential stability of $H$ implies uniform geometric decay of $|(H^k v)_i|$ for any
vector $v \in \mathbb{R}^d$. -/
theorem IsExpStableMatrix.exists_mulVec_bound {H : Matrix (Fin d) (Fin d) ℝ}
    (hH : IsExpStableMatrix H) (v : Fin d → ℝ) :
    ∃ M > 0, ∃ ρ ∈ Set.Ioo (0 : ℝ) 1,
      ∀ k : ℕ, ∀ i : Fin d, |((H ^ k).mulVec v) i| ≤ M * ρ ^ k := by
  obtain ⟨C, hC, ρ, hρ, hbound⟩ := hH
  let S : ℝ := ∑ j : Fin d, |v j|
  have hS0 : 0 ≤ S := Finset.sum_nonneg fun _ _ ↦ abs_nonneg _
  refine ⟨C * (S + 1), by positivity, ρ, hρ, fun k i ↦ ?_⟩
  have heq : ((H ^ k).mulVec v) i = dotProduct v (fun j ↦ (H ^ k) i j) := by
    simp only [Matrix.mulVec, dotProduct, mul_comm]
  rw [heq]
  exact le_trans (abs_dotProduct_le v _ (hbound k i))
    (by rw [show S * (C * ρ ^ k) = C * S * ρ ^ k by ring]
        exact mul_le_mul_of_nonneg_right (by nlinarith) (pow_nonneg hρ.1.le k))

/-- Exponential stability of $H$ implies absolute summability of every coordinate of $H^k v$. -/
theorem IsExpStableMatrix.summable_abs_mulVec {H : Matrix (Fin d) (Fin d) ℝ}
    (hH : IsExpStableMatrix H) (v : Fin d → ℝ) (i : Fin d) :
    Summable (fun k : ℕ ↦ |((H ^ k).mulVec v) i|) := by
  obtain ⟨M, _, ρ, ⟨hρ0, hρ1⟩, hbound⟩ := hH.exists_mulVec_bound v
  exact Summable.of_nonneg_of_le (fun _ ↦ abs_nonneg _) (fun k ↦ hbound k i)
    ((summable_geometric_of_lt_one hρ0.le hρ1).mul_left M)

/-- Sufficient row-sum ($\ell^\infty$-operator norm) condition for exponential stability:
if $\sum_j |H_{i j}| < 1$ for every row $i$, then $H$ is exponentially stable. -/
theorem isExpStableMatrix_of_rowSum_lt_one {H : Matrix (Fin d) (Fin d) ℝ}
    (hrow : ∀ i : Fin d, ∑ j : Fin d, |H i j| < 1) : IsExpStableMatrix H := by
  rcases Nat.eq_zero_or_pos d with rfl | hd
  · exact ⟨1, zero_lt_one, 1 / 2, ⟨by norm_num, by norm_num⟩, fun _ i ↦ Fin.elim0 i⟩
  · have : Nonempty (Fin d) := ⟨⟨0, hd⟩⟩
    let ρ : ℝ := max (Finset.univ.sup' Finset.univ_nonempty (fun i : Fin d ↦ ∑ j : Fin d, |H i j|))
      (1 / 2)
    have hρ0 : 0 < ρ := lt_of_lt_of_le (by norm_num : (0 : ℝ) < 1 / 2) (le_max_right _ _)
    have hρ1 : ρ < 1 :=
      max_lt ((Finset.sup'_lt_iff Finset.univ_nonempty).mpr fun i _ ↦ hrow i) (by norm_num)
    have hrow_ρ : ∀ i : Fin d, ∑ j : Fin d, |H i j| ≤ ρ := fun i ↦
      le_trans (Finset.le_sup' (fun i : Fin d ↦ ∑ j : Fin d, |H i j|) (Finset.mem_univ i))
        (le_max_left _ _)
    have hpow : ∀ k : ℕ, ∀ i : Fin d, ∑ j : Fin d, |(H ^ k) i j| ≤ ρ ^ k := by
      intro k; induction k with
      | zero =>
        intro i
        have h1 : ∀ j : Fin d, |(1 : Matrix (Fin d) (Fin d) ℝ) i j| = if i = j then 1 else 0 :=
          fun j ↦ by rw [Matrix.one_apply]; split_ifs <;> norm_num
        simp [h1]
      | succ k ih =>
        intro i; rw [pow_succ', pow_succ']
        calc
          ∑ j : Fin d, |(H * H ^ k) i j|
              ≤ ∑ j : Fin d, ∑ l : Fin d, |H i l| * |(H ^ k) l j| :=
                Finset.sum_le_sum fun j _ ↦ by
                  simpa only [Matrix.mul_apply, abs_mul] using
                    Finset.abs_sum_le_sum_abs (fun l : Fin d ↦ H i l * (H ^ k) l j) Finset.univ
          _ = ∑ l : Fin d, |H i l| * ∑ j : Fin d, |(H ^ k) l j| := by
                rw [Finset.sum_comm]
                exact Finset.sum_congr rfl fun l _ ↦ (Finset.mul_sum _ _ _).symm
          _ ≤ ∑ l : Fin d, |H i l| * ρ ^ k :=
                Finset.sum_le_sum fun l _ ↦ mul_le_mul_of_nonneg_left (ih l) (abs_nonneg _)
          _ = (∑ l : Fin d, |H i l|) * ρ ^ k := (Finset.sum_mul _ _ _).symm
          _ ≤ ρ * ρ ^ k := mul_le_mul_of_nonneg_right (hrow_ρ i) (pow_nonneg hρ0.le k)
    refine ⟨1, zero_lt_one, ρ, ⟨hρ0, hρ1⟩, fun k i j ↦ ?_⟩
    rw [one_mul]
    exact le_trans (Finset.single_le_sum (fun j' _ ↦ abs_nonneg ((H ^ k) i j')) (Finset.mem_univ j))
      (hpow k i)

/-- Markov impulse-response weights of the state-space innovation model
$x_{n+1} = H x_n + K \varepsilon_n$, $y_n = L^\top x_n + \varepsilon_n$:
$h_0 = 1$ and $h_{k+1} = L^\top H^k K$. -/
def stateSpaceMarkov (H : Matrix (Fin d) (Fin d) ℝ) (K L : Fin d → ℝ) : ℕ → ℝ
  | 0 => 1
  | k + 1 => dotProduct L ((H ^ k).mulVec K)

@[simp, grind =] lemma stateSpaceMarkov_zero (H : Matrix (Fin d) (Fin d) ℝ) (K L : Fin d → ℝ) :
    stateSpaceMarkov H K L 0 = 1 := rfl

@[simp, grind =] lemma stateSpaceMarkov_succ (H : Matrix (Fin d) (Fin d) ℝ) (K L : Fin d → ℝ)
    (k : ℕ) : stateSpaceMarkov H K L (k + 1) = dotProduct L ((H ^ k).mulVec K) := rfl

/-- Exponential stability of $H$ implies geometric decay of the state-space Markov weights. -/
theorem IsExpStableMatrix.exists_stateSpaceMarkov_bound {H : Matrix (Fin d) (Fin d) ℝ}
    (hH : IsExpStableMatrix H) (K L : Fin d → ℝ) :
    ∃ M > 0, ∃ ρ ∈ Set.Ioo (0 : ℝ) 1, ∀ k : ℕ, |stateSpaceMarkov H K L k| ≤ M * ρ ^ k := by
  obtain ⟨M₁, _, ρ, ⟨hρ0, hρ1⟩, hbound⟩ := hH.exists_mulVec_bound K
  let L₁ : ℝ := ∑ i : Fin d, |L i|
  refine ⟨max 1 (L₁ * M₁ / ρ), lt_of_lt_of_le zero_lt_one (le_max_left _ _),
    ρ, ⟨hρ0, hρ1⟩, fun k ↦ ?_⟩
  cases k with
  | zero => rw [stateSpaceMarkov_zero, abs_one, pow_zero, mul_one]; exact le_max_left _ _
  | succ k =>
    rw [stateSpaceMarkov_succ]
    have hdot : |dotProduct L ((H ^ k).mulVec K)| ≤ (L₁ * M₁ / ρ) * ρ ^ (k + 1) :=
      le_trans (abs_dotProduct_le L _ (hbound k))
        (by rw [pow_succ]; exact le_of_eq (by dsimp only [L₁]; field_simp [hρ0.ne']))
    exact le_trans hdot (mul_le_mul_of_nonneg_right (le_max_right _ _) (pow_nonneg hρ0.le (k + 1)))

/-- Exponential stability of $H$ implies absolute summability of `stateSpaceMarkov H K L`. -/
theorem IsExpStableMatrix.summable_abs_stateSpaceMarkov {H : Matrix (Fin d) (Fin d) ℝ}
    (hH : IsExpStableMatrix H) (K L : Fin d → ℝ) :
    Summable (fun k : ℕ ↦ |stateSpaceMarkov H K L k|) := by
  obtain ⟨M, _, ρ, ⟨hρ0, hρ1⟩, hbound⟩ := hH.exists_stateSpaceMarkov_bound K L
  exact Summable.of_nonneg_of_le (fun _ ↦ abs_nonneg _) hbound
    ((summable_geometric_of_lt_one hρ0.le hρ1).mul_left M)

/-- Causal steady-state state vector
$x_n = \sum_{k=0}^{\infty} H^k K \varepsilon_{n - 1 - k} \in \mathbb{R}^d$. -/
noncomputable def stateSpaceState (H : Matrix (Fin d) (Fin d) ℝ) (K : Fin d → ℝ)
    (ε : ℤ → ℝ) (n : ℤ) (i : Fin d) : ℝ :=
  ∑' k : ℕ, ((H ^ k).mulVec K i) * ε (n - 1 - (k : ℤ))

lemma stateSpaceState_def (H : Matrix (Fin d) (Fin d) ℝ) (K : Fin d → ℝ) (ε : ℤ → ℝ) :
    stateSpaceState H K ε = fun n i ↦ ∑' k : ℕ, ((H ^ k).mulVec K i) * ε (n - 1 - (k : ℤ)) := rfl

@[simp, grind =] lemma stateSpaceState_apply (H : Matrix (Fin d) (Fin d) ℝ) (K : Fin d → ℝ)
    (ε : ℤ → ℝ) (n : ℤ) (i : Fin d) :
    stateSpaceState H K ε n i = ∑' k : ℕ, ((H ^ k).mulVec K i) * ε (n - 1 - (k : ℤ)) := rfl

/-- Causal state-space innovation output $y_n = L^\top x_n + \varepsilon_n$. -/
noncomputable def stateSpaceOutput (H : Matrix (Fin d) (Fin d) ℝ) (K L : Fin d → ℝ)
    (ε : ℤ → ℝ) (n : ℤ) : ℝ := dotProduct L (stateSpaceState H K ε n) + ε n

lemma stateSpaceOutput_def (H : Matrix (Fin d) (Fin d) ℝ) (K L : Fin d → ℝ) (ε : ℤ → ℝ) :
    stateSpaceOutput H K L ε = fun n ↦ dotProduct L (stateSpaceState H K ε n) + ε n := rfl

@[simp, grind =] lemma stateSpaceOutput_apply (H : Matrix (Fin d) (Fin d) ℝ) (K L : Fin d → ℝ)
    (ε : ℤ → ℝ) (n : ℤ) :
    stateSpaceOutput H K L ε n = dotProduct L (stateSpaceState H K ε n) + ε n := rfl

/-- Uniform boundedness of the causal steady-state state vector for bounded innovations. -/
theorem IsExpStableMatrix.exists_stateSpaceState_bound {H : Matrix (Fin d) (Fin d) ℝ}
    (hH : IsExpStableMatrix H) (K : Fin d → ℝ) {ε : ℤ → ℝ}
    (hε : ∃ B : ℝ, ∀ t : ℤ, |ε t| ≤ B) :
    ∃ Bx : ℝ, ∀ n : ℤ, ∀ i : Fin d, |stateSpaceState H K ε n i| ≤ Bx := by
  obtain ⟨B, hB⟩ := hε
  obtain ⟨M, hM, ρ, ⟨hρ0, hρ1⟩, hbound⟩ := hH.exists_mulVec_bound K
  have hgeom := (summable_geometric_of_lt_one hρ0.le hρ1).mul_left (M * B)
  refine ⟨∑' k : ℕ, (M * B) * ρ ^ k, fun n i ↦ ?_⟩
  rw [stateSpaceState_apply, ← Real.norm_eq_abs]
  have hsum : Summable (fun k : ℕ ↦ ‖((H ^ k).mulVec K i) * ε (n - 1 - (k : ℤ))‖) := by
    simpa only [Real.norm_eq_abs] using
      summable_abs_mul_lag_of_bdd (hH.summable_abs_mulVec K i) ⟨B, hB⟩ (n - 1)
  refine le_trans (norm_tsum_le_tsum_norm hsum) (Summable.tsum_le_tsum (fun k ↦ ?_) hsum hgeom)
  rw [Real.norm_eq_abs, abs_mul, show (M * B) * ρ ^ k = (M * ρ ^ k) * B by ring]
  exact mul_le_mul (hbound k i) (hB _) (abs_nonneg _) (by positivity)

/-- Uniform boundedness of the causal state-space output for bounded innovations. -/
theorem IsExpStableMatrix.exists_stateSpaceOutput_bound {H : Matrix (Fin d) (Fin d) ℝ}
    (hH : IsExpStableMatrix H) (K L : Fin d → ℝ) {ε : ℤ → ℝ}
    (hε : ∃ B : ℝ, ∀ t : ℤ, |ε t| ≤ B) :
    ∃ By : ℝ, ∀ n : ℤ, |stateSpaceOutput H K L ε n| ≤ By := by
  obtain ⟨B, hB⟩ := hε; obtain ⟨Bx, hBx⟩ := hH.exists_stateSpaceState_bound K ⟨B, hB⟩
  exact ⟨(∑ i : Fin d, |L i|) * Bx + B, fun n ↦ le_trans (abs_add_le _ _)
    (add_le_add (abs_dotProduct_le L (stateSpaceState H K ε n) (hBx n)) (hB n))⟩

/-- Exact one-step state recursion $x_{n+1} = H x_n + \varepsilon_n K$ for the causal
state-space realization under exponential stability and bounded innovations. -/
theorem IsExpStableMatrix.stateSpaceState_succ {H : Matrix (Fin d) (Fin d) ℝ}
    (hH : IsExpStableMatrix H) (K : Fin d → ℝ) {ε : ℤ → ℝ}
    (hε : ∃ B : ℝ, ∀ t : ℤ, |ε t| ≤ B) (n : ℤ) :
    stateSpaceState H K ε (n + 1) = H.mulVec (stateSpaceState H K ε n) + ε n • K := by
  ext i
  rw [stateSpaceState_apply, Pi.add_apply, Pi.smul_apply, smul_eq_mul,
    show (fun k : ℕ ↦ ((H ^ k).mulVec K i) * ε (n + 1 - 1 - (k : ℤ))) =
      fun k : ℕ ↦ ((H ^ k).mulVec K i) * ε (n - (k : ℤ)) by ext k; congr 2; ring,
    (summable_abs_mul_lag_of_bdd (hH.summable_abs_mulVec K i) hε n).of_abs.tsum_eq_zero_add,
    show ((H ^ 0).mulVec K i) * ε (n - (0 : ℕ)) = ε n * K i by simp [mul_comm], add_comm]
  congr 1
  have hterm : ∀ k : ℕ, ((H ^ (k + 1)).mulVec K i) * ε (n - ((k + 1 : ℕ) : ℤ)) =
      ∑ j : Fin d, H i j * (((H ^ k).mulVec K j) * ε (n - 1 - (k : ℤ))) := fun k ↦ by
    have hmul : (H ^ (k + 1)).mulVec K i = ∑ j : Fin d, H i j * ((H ^ k).mulVec K j) := by
      rw [pow_succ', ← Matrix.mulVec_mulVec]; rfl
    rw [hmul, Finset.sum_mul]
    exact Finset.sum_congr rfl fun j _ ↦ by rw [mul_assoc]; congr 3; push_cast; ring
  simp_rw [hterm]
  rw [Summable.tsum_finsetSum fun j _ ↦
    ((summable_abs_mul_lag_of_bdd (hH.summable_abs_mulVec K j) hε (n - 1)).of_abs).mul_left _]
  exact Finset.sum_congr rfl fun j _ ↦ by rw [tsum_mul_left, stateSpaceState_apply]

/-- Causal moving-average series representation
$y_n = \sum_{k=0}^{\infty} h_k \varepsilon_{n - k}$ of the state-space output with Markov weights
$h_k = \text{stateSpaceMarkov } H\; K\; L\; k$. -/
theorem IsExpStableMatrix.stateSpaceOutput_eq_tsum {H : Matrix (Fin d) (Fin d) ℝ}
    (hH : IsExpStableMatrix H) (K L : Fin d → ℝ) {ε : ℤ → ℝ}
    (hε : ∃ B : ℝ, ∀ t : ℤ, |ε t| ≤ B) (n : ℤ) :
    stateSpaceOutput H K L ε n = ∑' k : ℕ, stateSpaceMarkov H K L k * ε (n - (k : ℤ)) := by
  have hmarkov := (summable_abs_mul_lag_of_bdd (hH.summable_abs_stateSpaceMarkov K L) hε n).of_abs
  rw [hmarkov.tsum_eq_zero_add, stateSpaceMarkov_zero, Nat.cast_zero, sub_zero, one_mul,
    stateSpaceOutput_apply, add_comm]
  congr 1
  calc
    dotProduct L (stateSpaceState H K ε n)
        = ∑ i : Fin d, ∑' k : ℕ, L i * (((H ^ k).mulVec K i) * ε (n - 1 - (k : ℤ))) :=
            Finset.sum_congr rfl fun i _ ↦ tsum_mul_left.symm
    _ = ∑' k : ℕ, ∑ i : Fin d, L i * (((H ^ k).mulVec K i) * ε (n - 1 - (k : ℤ))) :=
          (Summable.tsum_finsetSum fun i _ ↦
            ((summable_abs_mul_lag_of_bdd (hH.summable_abs_mulVec K i) hε (n - 1)).of_abs).mul_left
              _).symm
    _ = ∑' k : ℕ, stateSpaceMarkov H K L (k + 1) * ε (n - ((k + 1 : ℕ) : ℤ)) := by
          refine tsum_congr fun k ↦ ?_
          rw [stateSpaceMarkov_succ]
          change (∑ i : Fin d, L i * (((H ^ k).mulVec K i) * ε (n - 1 - (k : ℤ)))) =
            (∑ i : Fin d, L i * ((H ^ k).mulVec K i)) * ε (n - ((k + 1 : ℕ) : ℤ))
          rw [Finset.sum_mul]
          exact Finset.sum_congr rfl fun i _ ↦ by rw [mul_assoc]; congr 3; push_cast; ring

/-- Pathwise bridge between `stateSpaceOutput` and
`causalLinearProcess (stateSpaceMarkov H K L)`. -/
theorem IsExpStableMatrix.stateSpaceOutput_eq_causalLinearProcess {Ω : Type*}
    {H : Matrix (Fin d) (Fin d) ℝ} (hH : IsExpStableMatrix H) (K L : Fin d → ℝ)
    {ε : ℤ → Ω → ℝ} {ω : Ω} (hε : ∃ B : ℝ, ∀ t : ℤ, |ε t ω| ≤ B) (n : ℤ) :
    stateSpaceOutput H K L (fun t ↦ ε t ω) n =
      causalLinearProcess (stateSpaceMarkov H K L) ε n ω := by
  rw [hH.stateSpaceOutput_eq_tsum K L hε n, causalLinearProcess_apply]

end ExpStableStateSpace

/-! ### 4. Inverse innovation filter and exact recovery -/

section InverseInnovationFilter

variable {d : ℕ}

private lemma sub_vecMulVec_mulVec (H : Matrix (Fin d) (Fin d) ℝ) (K L x : Fin d → ℝ) :
    (H - Matrix.vecMulVec K L).mulVec x = H.mulVec x - (dotProduct L x) • K := by
  ext i
  rw [Matrix.sub_mulVec, Pi.sub_apply, Pi.sub_apply, Pi.smul_apply, smul_eq_mul]
  congr 1
  change (∑ j : Fin d, (K i * L j) * x j) = (∑ j : Fin d, L j * x j) * K i
  rw [Finset.sum_mul]; exact Finset.sum_congr rfl fun j _ ↦ by ring

/-- Algebraic inverse state recursion: if $x_{n+1} = H x_n + \varepsilon_n K$ and
$y_n = L^\top x_n + \varepsilon_n$, then $x_{n+1} = (H - K L^\top) x_n + y_n K$. -/
theorem state_recursion_inverse (H : Matrix (Fin d) (Fin d) ℝ) (K L : Fin d → ℝ)
    {xNext xCur : Fin d → ℝ} {εVal yVal : ℝ}
    (hx : xNext = H.mulVec xCur + εVal • K) (hy : yVal = dotProduct L xCur + εVal) :
    xNext = (H - Matrix.vecMulVec K L).mulVec xCur + yVal • K := by
  rw [sub_vecMulVec_mulVec, hy, add_smul, hx]; abel

/-- Uniqueness of uniformly bounded solutions to $x_{t+1} = H x_t + u_t K$ when $H$ is
exponentially stable: any bounded solution coincides everywhere with `stateSpaceState H K u`. -/
theorem IsExpStableMatrix.eq_stateSpaceState_of_bdd_recursion
    {H : Matrix (Fin d) (Fin d) ℝ} (hH : IsExpStableMatrix H) (K : Fin d → ℝ)
    {u : ℤ → ℝ} (hu : ∃ Bu : ℝ, ∀ t : ℤ, |u t| ≤ Bu)
    {x : ℤ → Fin d → ℝ} (hx_bdd : ∃ Bx : ℝ, ∀ t : ℤ, ∀ i : Fin d, |x t i| ≤ Bx)
    (hx_rec : ∀ t : ℤ, x (t + 1) = H.mulVec (x t) + u t • K) (n : ℤ) :
    x n = stateSpaceState H K u n := by
  obtain ⟨Bx, hBx⟩ := hx_bdd
  obtain ⟨Bs, hBs⟩ := hH.exists_stateSpaceState_bound K hu
  have ⟨C, hC, ρ, ⟨hρ0, hρ1⟩, hbound⟩ := hH
  let δ : ℤ → Fin d → ℝ := fun t ↦ x t - stateSpaceState H K u t
  have hδ_rec : ∀ t : ℤ, δ (t + 1) = H.mulVec (δ t) := fun t ↦ by
    simp only [δ, hx_rec t, hH.stateSpaceState_succ K hu t, Matrix.mulVec_sub]; abel
  have hδ_pow : ∀ m : ℕ, ∀ t : ℤ, δ t = (H ^ m).mulVec (δ (t - (m : ℤ))) := by
    intro m; induction m with
    | zero => intro t; simp
    | succ m ih =>
      intro t
      rw [ih t, ← show (t - ((m + 1 : ℕ) : ℤ)) + 1 = t - (m : ℤ) by push_cast; ring, hδ_rec,
        Matrix.mulVec_mulVec, ← pow_succ]
  have hδ_bdd : ∀ t : ℤ, ∀ j : Fin d, |δ t j| ≤ Bx + Bs := fun t j ↦ by
    simpa only [δ, Pi.sub_apply] using le_trans (abs_sub _ _) (add_le_add (hBx t j) (hBs t j))
  ext i
  suffices hzero : |δ n i| = 0 by
    have hsub : x n i - stateSpaceState H K u n i = 0 := abs_eq_zero.mp hzero; linarith
  have hle_m : ∀ m : ℕ, |δ n i| ≤ (C * (d : ℝ) * (Bx + Bs)) * ρ ^ m := fun m ↦ by
    rw [hδ_pow m n]
    calc
      |((H ^ m).mulVec (δ (n - (m : ℤ)))) i|
          ≤ ∑ j : Fin d, |(H ^ m) i j| * |δ (n - (m : ℤ)) j| := by
              simpa only [Matrix.mulVec, dotProduct, abs_mul] using
                Finset.abs_sum_le_sum_abs (fun j : Fin d ↦ (H ^ m) i j * δ (n - (m : ℤ)) j)
                  Finset.univ
      _ ≤ ∑ j : Fin d, (C * ρ ^ m) * (Bx + Bs) := Finset.sum_le_sum fun j _ ↦
            mul_le_mul (hbound m i j) (hδ_bdd _ j) (abs_nonneg _) (by positivity)
      _ = (C * (d : ℝ) * (Bx + Bs)) * ρ ^ m := by
            rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]; ring
  have hlim : Tendsto (fun m : ℕ ↦ (C * (d : ℝ) * (Bx + Bs)) * ρ ^ m) atTop (nhds 0) := by
    simpa only [mul_zero] using
      (tendsto_pow_atTop_nhds_zero_of_lt_one hρ0.le hρ1).const_mul (C * (d : ℝ) * (Bx + Bs))
  exact le_antisymm (ge_of_tendsto' hlim hle_m) (abs_nonneg _)

/-- **Exact steady-state state recovery**: when both $H$ and $H - K L^\top$ are exponentially
stable and $\varepsilon$ is bounded, driving the inverse filter $(H - K L^\top, K)$ with
$y = \text{stateSpaceOutput } H\; K\; L\; \varepsilon$ recovers the exact state vector. -/
theorem stateSpaceState_inverse_recovery {H : Matrix (Fin d) (Fin d) ℝ}
    {K L : Fin d → ℝ} (hH : IsExpStableMatrix H)
    (hHinv : IsExpStableMatrix (H - Matrix.vecMulVec K L))
    {ε : ℤ → ℝ} (hε : ∃ B : ℝ, ∀ t : ℤ, |ε t| ≤ B) (n : ℤ) :
    stateSpaceState (H - Matrix.vecMulVec K L) K (stateSpaceOutput H K L ε) n =
      stateSpaceState H K ε n :=
  (hHinv.eq_stateSpaceState_of_bdd_recursion K
    (hH.exists_stateSpaceOutput_bound K L hε) (hH.exists_stateSpaceState_bound K hε)
    (fun t ↦ state_recursion_inverse H K L (hH.stateSpaceState_succ K hε t) rfl) n).symm

/-- **Exact steady-state innovation recovery**: when both $H$ and $H - K L^\top$ are exponentially
stable and $\varepsilon$ is bounded, subtracting $L^\top \hat{x}_n$ from $y_n$ recovers the
exact innovation $\varepsilon_n$. -/
theorem stateSpaceOutput_sub_dotProduct_inverse_recovery {H : Matrix (Fin d) (Fin d) ℝ}
    {K L : Fin d → ℝ} (hH : IsExpStableMatrix H)
    (hHinv : IsExpStableMatrix (H - Matrix.vecMulVec K L))
    {ε : ℤ → ℝ} (hε : ∃ B : ℝ, ∀ t : ℤ, |ε t| ≤ B) (n : ℤ) :
    stateSpaceOutput H K L ε n -
        dotProduct L (stateSpaceState (H - Matrix.vecMulVec K L) K (stateSpaceOutput H K L ε) n) =
      ε n := by
  rw [stateSpaceState_inverse_recovery hH hHinv hε n, stateSpaceOutput_apply]; ring

/-- Finite-horizon truncated inverse innovation filter state starting from initial vector `x0`
at $n = 0$: $\hat{x}_{n+1} = (H - K L^\top) \hat{x}_n + y_n K$. -/
def truncFilterState (H : Matrix (Fin d) (Fin d) ℝ) (K L : Fin d → ℝ)
    (y : ℕ → ℝ) (x0 : Fin d → ℝ) : ℕ → Fin d → ℝ
  | 0 => x0
  | n + 1 => (H - Matrix.vecMulVec K L).mulVec (truncFilterState H K L y x0 n) + y n • K

@[simp, grind =]
lemma truncFilterState_zero (H : Matrix (Fin d) (Fin d) ℝ) (K L : Fin d → ℝ)
    (y : ℕ → ℝ) (x0 : Fin d → ℝ) : truncFilterState H K L y x0 0 = x0 := rfl

@[simp, grind =]
lemma truncFilterState_succ (H : Matrix (Fin d) (Fin d) ℝ) (K L : Fin d → ℝ)
    (y : ℕ → ℝ) (x0 : Fin d → ℝ) (n : ℕ) :
    truncFilterState H K L y x0 (n + 1) =
      (H - Matrix.vecMulVec K L).mulVec (truncFilterState H K L y x0 n) + y n • K := rfl

/-- Exact initialization-error propagation for the finite-horizon truncated innovation filter:
$\hat{x}_n - x_n = (H - K L^\top)^n (x_0 - x(0))$. -/
theorem truncFilterState_sub_eq_pow_mulVec (H : Matrix (Fin d) (Fin d) ℝ)
    (K L : Fin d → ℝ) {x : ℕ → Fin d → ℝ} {ε y : ℕ → ℝ} (x0 : Fin d → ℝ)
    (hx : ∀ n : ℕ, x (n + 1) = H.mulVec (x n) + ε n • K)
    (hy : ∀ n : ℕ, y n = dotProduct L (x n) + ε n) (n : ℕ) :
    truncFilterState H K L y x0 n - x n =
      ((H - Matrix.vecMulVec K L) ^ n).mulVec (x0 - x 0) := by
  induction n with
  | zero => simp
  | succ n ih =>
    have hx_inv := state_recursion_inverse H K L (hx n) (hy n)
    calc
      truncFilterState H K L y x0 (n + 1) - x (n + 1)
          = (H - Matrix.vecMulVec K L).mulVec (truncFilterState H K L y x0 n - x n) := by
              rw [truncFilterState_succ, hx_inv, Matrix.mulVec_sub]; abel
      _ = ((H - Matrix.vecMulVec K L) ^ (n + 1)).mulVec (x0 - x 0) := by
            rw [ih, pow_succ', ← Matrix.mulVec_mulVec]

/-- Initialization-error formula comparing the finite-horizon truncated filter against the
bi-infinite steady-state state vector `stateSpaceState H K ε`. -/
theorem truncFilterState_sub_stateSpaceState_eq_pow_mulVec
    {H : Matrix (Fin d) (Fin d) ℝ} (hH : IsExpStableMatrix H) (K L : Fin d → ℝ)
    {ε : ℤ → ℝ} (hε : ∃ B : ℝ, ∀ t : ℤ, |ε t| ≤ B) (x0 : Fin d → ℝ) (n : ℕ) :
    truncFilterState H K L (fun k : ℕ ↦ stateSpaceOutput H K L ε (k : ℤ)) x0 n -
        stateSpaceState H K ε (n : ℤ) =
      ((H - Matrix.vecMulVec K L) ^ n).mulVec (x0 - stateSpaceState H K ε 0) :=
  truncFilterState_sub_eq_pow_mulVec H K L x0 (x := fun k : ℕ ↦ stateSpaceState H K ε k)
    (ε := fun k : ℕ ↦ ε k)
    (fun k ↦ by simpa only [Nat.cast_add, Nat.cast_one] using hH.stateSpaceState_succ K hε (k : ℤ))
    (fun _ ↦ rfl) n

/-- Exponential decay of the finite-horizon initialization error when $H - K L^\top$ is
exponentially stable. -/
theorem exists_truncFilterState_error_bound {H : Matrix (Fin d) (Fin d) ℝ}
    {K L : Fin d → ℝ} (hHinv : IsExpStableMatrix (H - Matrix.vecMulVec K L))
    {x : ℕ → Fin d → ℝ} {ε y : ℕ → ℝ} (x0 : Fin d → ℝ)
    (hx : ∀ n : ℕ, x (n + 1) = H.mulVec (x n) + ε n • K)
    (hy : ∀ n : ℕ, y n = dotProduct L (x n) + ε n) :
    ∃ M > 0, ∃ ρ ∈ Set.Ioo (0 : ℝ) 1, ∀ n : ℕ, ∀ i : Fin d,
      |truncFilterState H K L y x0 n i - x n i| ≤ M * ρ ^ n := by
  obtain ⟨M, hM, ρ, hρ, hbound⟩ := hHinv.exists_mulVec_bound (x0 - x 0)
  exact ⟨M, hM, ρ, hρ, fun n i ↦ by
    rw [← Pi.sub_apply, congrFun (truncFilterState_sub_eq_pow_mulVec H K L x0 hx hy n) i]
    exact hbound n i⟩

end InverseInnovationFilter

/-! ### 5. $L^p$ stability of causal linear filters -/

section LpStability

variable {Ω : Type*} {mΩ : MeasurableSpace Ω} {μ : Measure Ω} {p M : ℝ≥0∞}
  {h : ℕ → ℝ} {ε : ℤ → Ω → ℝ}

private lemma tsum_ofReal_abs_ne_top (hh : Summable (fun k : ℕ ↦ |h k|)) :
    (∑' k : ℕ, ENNReal.ofReal |h k|) ≠ ⊤ := by
  rw [← ENNReal.ofReal_tsum_of_nonneg (fun _ ↦ abs_nonneg _) hh]; exact ENNReal.ofReal_ne_top

private lemma eLpNorm_sum_abs_mul_lag_le (hp : 1 ≤ p)
    (hmeas : ∀ t : ℤ, AEStronglyMeasurable (ε t) μ)
    (hbound : ∀ t : ℤ, eLpNorm (ε t) p μ ≤ M) (n : ℤ) (N : ℕ) :
    eLpNorm (fun ω ↦ ∑ k ∈ Finset.range N, |h k * ε (n - (k : ℤ)) ω|) p μ ≤
      (∑ k ∈ Finset.range N, ENNReal.ofReal |h k|) * M := by
  have hterm : ∀ k ∈ Finset.range N,
      eLpNorm (fun ω ↦ |h k * ε (n - (k : ℤ)) ω|) p μ ≤ ENNReal.ofReal |h k| * M := fun k _ ↦ by
    rw [show (fun ω ↦ |h k * ε (n - (k : ℤ)) ω|) = |h k| • (fun ω ↦ |ε (n - (k : ℤ)) ω|) by
      ext ω; simp [abs_mul, smul_eq_mul]]
    calc
      eLpNorm (|h k| • fun ω ↦ |ε (n - (k : ℤ)) ω|) p μ
          ≤ ‖|h k|‖ₑ * eLpNorm (fun ω ↦ |ε (n - (k : ℤ)) ω|) p μ := eLpNorm_const_smul_le
      _ = ENNReal.ofReal |h k| * eLpNorm (ε (n - (k : ℤ))) p μ := by
            rw [Real.eNorm_of_nonneg (abs_nonneg _)]
            congr 1
            exact eLpNorm_congr_norm_ae (continuous_abs.comp_aestronglyMeasurable (hmeas _))
              (hmeas _) (ae_of_all _ fun ω ↦ by simp [Real.norm_eq_abs])
      _ ≤ ENNReal.ofReal |h k| * M := by gcongr; exact hbound _
  rw [show (fun ω ↦ ∑ k ∈ Finset.range N, |h k * ε (n - (k : ℤ)) ω|) =
    ∑ k ∈ Finset.range N, (fun ω ↦ |h k * ε (n - (k : ℤ)) ω|) by ext ω; simp]
  exact le_trans (eLpNorm_sum_le hp) (by rw [Finset.sum_mul]; exact Finset.sum_le_sum hterm)

/-- Almost-sure absolute convergence of a causal linear filter series under $\ell^1$ filter
summability and a uniform finite $L^p$ bound ($1 \le p \le \infty$) on the innovations. -/
theorem ae_summable_abs_mul_lag_of_eLpNorm_le (hp : 1 ≤ p) (hM : M ≠ ⊤)
    (hh : Summable (fun k : ℕ ↦ |h k|)) (hmeas : ∀ t : ℤ, AEStronglyMeasurable (ε t) μ)
    (hbound : ∀ t : ℤ, eLpNorm (ε t) p μ ≤ M) (n : ℤ) :
    ∀ᵐ ω ∂μ, Summable (fun k : ℕ ↦ |h k * ε (n - (k : ℤ)) ω|) := by
  let R : ℝ≥0∞ := (∑' k : ℕ, ENNReal.ofReal |h k|) * M
  let S : ℕ → Ω → ℝ := fun N ω ↦ ∑ k ∈ Finset.range N, |h k * ε (n - (k : ℤ)) ω|
  have hS_bdd : ∀ N : ℕ, eLpNorm (S N) p μ ≤ (R.toNNReal : ℝ≥0∞) := fun N ↦ by
    rw [ENNReal.coe_toNNReal (ENNReal.mul_ne_top (tsum_ofReal_abs_ne_top hh) hM)]
    refine le_trans (eLpNorm_sum_abs_mul_lag_le hp hmeas hbound n N) ?_
    gcongr; exact sum_le_tsum (Finset.range N)
  filter_upwards [ae_bdd_liminf_atTop_of_eLpNorm_bdd (ne_of_gt (lt_of_lt_of_le zero_lt_one hp))
    ((iSup_le hS_bdd).trans_lt ENNReal.coe_lt_top)] with ω hω
  have hS_enorm : ∀ N : ℕ,
      ‖S N ω‖ₑ = ∑ k ∈ Finset.range N, ENNReal.ofReal |h k * ε (n - (k : ℤ)) ω| := fun N ↦ by
    rw [Real.eNorm_of_nonneg (Finset.sum_nonneg fun _ _ ↦ abs_nonneg _),
      ENNReal.ofReal_sum_of_nonneg (fun _ _ ↦ abs_nonneg _)]
  have hmono : Monotone (fun N : ℕ ↦ ‖S N ω‖ₑ) := fun a b hab ↦ by
    dsimp only; rw [hS_enorm a, hS_enorm b]
    exact Finset.sum_le_sum_of_subset (Finset.range_mono hab)
  have hliminf : liminf (fun N : ℕ ↦ ‖S N ω‖ₑ) atTop =
      ∑' k : ℕ, ENNReal.ofReal |h k * ε (n - (k : ℤ)) ω| := by
    rw [(tendsto_atTop_iSup hmono).liminf_eq]; simp_rw [hS_enorm]
    exact ENNReal.tsum_eq_iSup_nat.symm
  rw [hliminf] at hω
  have hcoe : (fun k : ℕ ↦ ((Real.toNNReal |h k * ε (n - (k : ℤ)) ω| : ℝ≥0) : ℝ)) =
      fun k : ℕ ↦ |h k * ε (n - (k : ℤ)) ω| := funext fun k ↦ Real.coe_toNNReal _ (abs_nonneg _)
  exact hcoe ▸ NNReal.summable_coe.mpr (ENNReal.tsum_coe_ne_top_iff_summable.mp hω.ne)

/-- Almost-everywhere strong measurability of `causalLinearProcess h ε n` under $\ell^1$ filter
summability and a uniform finite $L^p$ bound ($1 \le p \le \infty$) on the innovations. -/
theorem aestronglyMeasurable_causalLinearProcess_of_eLpNorm_le (hp : 1 ≤ p) (hM : M ≠ ⊤)
    (hh : Summable (fun k : ℕ ↦ |h k|)) (hmeas : ∀ t : ℤ, AEStronglyMeasurable (ε t) μ)
    (hbound : ∀ t : ℤ, eLpNorm (ε t) p μ ≤ M) (n : ℤ) :
    AEStronglyMeasurable (causalLinearProcess h ε n) μ := by
  refine aestronglyMeasurable_of_tendsto_ae atTop
    (fun N ↦ Finset.aestronglyMeasurable_fun_sum (Finset.range N) fun k _ ↦
      (hmeas (n - (k : ℤ))).const_mul (h k)) ?_
  filter_upwards [ae_summable_abs_mul_lag_of_eLpNorm_le hp hM hh hmeas hbound n] with ω hω
  simpa only [causalLinearProcess_apply] using hω.of_abs.hasSum.tendsto_sum_nat

/-- **$L^p$ stability of causal linear filters ($1 \le p \le \infty$)**: if
$\sum_{k=0}^\infty |h_k| < \infty$ and $\sup_t \|\varepsilon_t\|_{L^p(\mu)} \le M$, then
$\|\sum_{k=0}^\infty h_k \varepsilon_{n - k}\|_{L^p(\mu)} \le (\sum_{k=0}^\infty |h_k|) M$. -/
theorem eLpNorm_causalLinearProcess_le (hp : 1 ≤ p) (hh : Summable (fun k : ℕ ↦ |h k|))
    (hmeas : ∀ t : ℤ, AEStronglyMeasurable (ε t) μ)
    (hbound : ∀ t : ℤ, eLpNorm (ε t) p μ ≤ M) (n : ℤ) :
    eLpNorm (causalLinearProcess h ε n) p μ ≤ (∑' k : ℕ, ENNReal.ofReal |h k|) * M := by
  by_cases hM : M = ⊤
  · subst hM
    by_cases hh0 : ∀ k : ℕ, h k = 0
    · rw [show causalLinearProcess h ε n = 0 by ext ω; simp [causalLinearProcess_apply, hh0],
        eLpNorm_zero]; exact bot_le
    · push Not at hh0; obtain ⟨k, hk⟩ := hh0
      have hpos : (0 : ℝ≥0∞) < ∑' j : ℕ, ENNReal.ofReal |h j| :=
        lt_of_lt_of_le (ENNReal.ofReal_pos.mpr (abs_pos.mpr hk))
          (le_tsum (f := fun j : ℕ ↦ ENNReal.ofReal |h j|) k)
      rw [ENNReal.mul_top hpos.ne']; exact le_top
  · let P : ℕ → Ω → ℝ := fun N ω ↦ ∑ k ∈ Finset.range N, h k * ε (n - (k : ℤ)) ω
    have hP_meas : ∀ N : ℕ, AEStronglyMeasurable (P N) μ := fun N ↦
      Finset.aestronglyMeasurable_fun_sum (Finset.range N) fun k _ ↦
        (hmeas (n - (k : ℤ))).const_mul (h k)
    have hlim : ∀ᵐ ω ∂μ,
        Tendsto (fun N : ℕ ↦ P N ω) atTop (nhds (causalLinearProcess h ε n ω)) := by
      filter_upwards [ae_summable_abs_mul_lag_of_eLpNorm_le hp hM hh hmeas hbound n] with ω hω
      exact hω.of_abs.hasSum.tendsto_sum_nat
    have hP_le : ∀ N : ℕ, eLpNorm (P N) p μ ≤ (∑' k : ℕ, ENNReal.ofReal |h k|) * M := fun N ↦
      le_trans (eLpNorm_mono_real (hP_meas N) fun ω ↦ Finset.abs_sum_le_sum_abs _ _)
        (le_trans (eLpNorm_sum_abs_mul_lag_le hp hmeas hbound n N)
          (by gcongr; exact sum_le_tsum (Finset.range N)))
    calc
      eLpNorm (causalLinearProcess h ε n) p μ
          ≤ liminf (fun N : ℕ ↦ eLpNorm (P N) p μ) atTop :=
              Lp.eLpNorm_lim_le_liminf_eLpNorm hP_meas (causalLinearProcess h ε n)
                (aestronglyMeasurable_causalLinearProcess_of_eLpNorm_le hp hM hh hmeas hbound n)
                hlim
      _ ≤ liminf (fun _ : ℕ ↦ (∑' k : ℕ, ENNReal.ofReal |h k|) * M) atTop :=
            liminf_le_liminf (Eventually.of_forall hP_le)
      _ = (∑' k : ℕ, ENNReal.ofReal |h k|) * M := liminf_const _

/-- Membership in $L^p(\mu)$ ($1 \le p \le \infty$) for a causal linear process with an
absolutely summable filter and uniformly $L^p$-bounded innovations. -/
theorem memLp_causalLinearProcess_of_eLpNorm_le (hp : 1 ≤ p) (hM : M ≠ ⊤)
    (hh : Summable (fun k : ℕ ↦ |h k|)) (hmeas : ∀ t : ℤ, AEStronglyMeasurable (ε t) μ)
    (hbound : ∀ t : ℤ, eLpNorm (ε t) p μ ≤ M) (n : ℤ) :
    MemLp (causalLinearProcess h ε n) p μ :=
  (memLp_iff_eLpNorm_of_pos (zero_lt_one.trans_le hp)).2
    (lt_of_le_of_lt (eLpNorm_causalLinearProcess_le hp hh hmeas hbound n)
      (ENNReal.mul_lt_top (tsum_ofReal_abs_ne_top hh).lt_top hM.lt_top))

/-- Almost-sure exact ARMA equation for uniformly $L^p$-bounded innovations ($1 \le p \le \infty$)
and an absolutely summable rational transfer filter $D(X) / C(X)$. -/
theorem polyLagFilter_causalLinearProcess_armaTransferCoeff_ae_of_eLpNorm_le (hp : 1 ≤ p)
    (hM : M ≠ ⊤) {C D : Polynomial ℝ} (hC : C.coeff 0 ≠ 0)
    (hh : Summable (fun j : ℕ ↦ |armaTransferCoeff C D j|))
    (hmeas : ∀ t : ℤ, AEStronglyMeasurable (ε t) μ)
    (hbound : ∀ t : ℤ, eLpNorm (ε t) p μ ≤ M) (n : ℤ) :
    ∀ᵐ ω ∂μ,
      polyLagFilter C (causalLinearProcess (armaTransferCoeff C D) ε) n ω =
        polyLagFilter D ε n ω := by
  refine polyLagFilter_causalLinearProcess_armaTransferCoeff_ae hC fun k _ ↦ ?_
  filter_upwards [ae_summable_abs_mul_lag_of_eLpNorm_le hp hM hh hmeas hbound (n - (k : ℤ))]
    with ω hω
  exact hω.of_abs

end LpStability

/-! ### 6. Concrete nontrivial witnesses: `Fin 2` stability and 1D ARMA(1,1) -/

section Witnesses

/-- Nontrivial positive witness on `Fin 2`: $\tfrac{1}{2} I_2$ is exponentially stable. -/
theorem isExpStableMatrix_fin2_witness :
    IsExpStableMatrix (Matrix.of (fun (i j : Fin 2) ↦ if i = j then (1 / 2 : ℝ) else 0)) :=
  isExpStableMatrix_of_rowSum_lt_one fun i ↦ by fin_cases i <;> norm_num [Fin.sum_univ_two]

/-- Nontrivial negative witness on `Fin 2`: $I_2$ is not exponentially stable. -/
theorem not_isExpStableMatrix_fin2_witness :
    ¬ IsExpStableMatrix (1 : Matrix (Fin 2) (Fin 2) ℝ) := not_isExpStableMatrix_one

private lemma matrix_fin1_pow (a : ℝ) (k : ℕ) :
    (Matrix.of (fun (_ _ : Fin 1) ↦ a)) ^ k = Matrix.of (fun (_ _ : Fin 1) ↦ a ^ k) := by
  induction k with
  | zero => ext i j; fin_cases i; fin_cases j; simp
  | succ k ih =>
    rw [pow_succ, ih]; ext i j; fin_cases i; fin_cases j; simp [Matrix.mul_apply, pow_succ]

/-- Exponential stability of the 1D ARMA(1,1) state transition matrix $H = [a]$ for $|a| < 1$. -/
theorem isExpStableMatrix_arma11_state {a : ℝ} (ha : |a| < 1) :
    IsExpStableMatrix (Matrix.of (fun (_ _ : Fin 1) ↦ a)) :=
  isExpStableMatrix_of_rowSum_lt_one fun _ ↦ by simpa using ha

/-- Exponential stability of the 1D ARMA(1,1) inverse-filter transition matrix
$H - K L^\top = [b]$ for $|b| < 1$, where $H = [a]$, $K = [a - b]$, $L = [1]$. -/
theorem isExpStableMatrix_arma11_inverse (a : ℝ) {b : ℝ} (hb : |b| < 1) :
    IsExpStableMatrix
      (Matrix.of (fun (_ _ : Fin 1) ↦ a) -
        Matrix.vecMulVec (fun (_ : Fin 1) ↦ a - b) (fun (_ : Fin 1) ↦ (1 : ℝ))) := by
  have hmat :
      Matrix.of (fun (_ _ : Fin 1) ↦ a) -
          Matrix.vecMulVec (fun (_ : Fin 1) ↦ a - b) (fun (_ : Fin 1) ↦ (1 : ℝ)) =
        Matrix.of (fun (_ _ : Fin 1) ↦ b) := by
    ext i j; fin_cases i; fin_cases j; simp [Matrix.vecMulVec_apply]
  rw [hmat]; exact isExpStableMatrix_arma11_state hb

/-- Exact identification of the ARMA(1,1) formal transfer coefficients
`armaTransferCoeff (1 - a X) (1 - b X)` with the 1D state-space Markov weights for
$H = [a]$, $K = [a - b]$, $L = [1]$. -/
theorem armaTransferCoeff_arma11_eq_stateSpaceMarkov (a b : ℝ) (k : ℕ) :
    armaTransferCoeff (1 - Polynomial.C a * Polynomial.X) (1 - Polynomial.C b * Polynomial.X) k =
      stateSpaceMarkov (Matrix.of (fun (_ _ : Fin 1) ↦ a))
        (fun (_ : Fin 1) ↦ a - b) (fun (_ : Fin 1) ↦ (1 : ℝ)) k := by
  let C : Polynomial ℝ := 1 - Polynomial.C a * Polynomial.X
  let D : Polynomial ℝ := 1 - Polynomial.C b * Polynomial.X
  have hcoeff : ∀ r : ℝ,
      (1 - Polynomial.C r * Polynomial.X).coeff 0 = 1 ∧
      (1 - Polynomial.C r * Polynomial.X).coeff 1 = -r ∧
      (∀ j : ℕ, 2 ≤ j → (1 - Polynomial.C r * Polynomial.X).coeff j = 0) := fun r ↦
    ⟨by simp, by simp [Polynomial.coeff_one], fun j hj ↦ by
      simp [Polynomial.coeff_one, Polynomial.coeff_X, show j ≠ 0 by omega, show j ≠ 1 by omega]⟩
  obtain ⟨hC0, hC1, hCge2⟩ := hcoeff a
  obtain ⟨hD0, hD1, hDge2⟩ := hcoeff b
  have hmarkov : ∀ m : ℕ,
      stateSpaceMarkov (Matrix.of (fun (_ _ : Fin 1) ↦ a))
        (fun (_ : Fin 1) ↦ a - b) (fun (_ : Fin 1) ↦ (1 : ℝ)) (m + 1) =
        a ^ m * (a - b) := fun m ↦ by
    rw [stateSpaceMarkov_succ, matrix_fin1_pow]; simp [dotProduct, Matrix.mulVec]
  induction k with
  | zero => rw [armaTransferCoeff_zero hC0, hD0, stateSpaceMarkov_zero]
  | succ k ih =>
    cases k with
    | zero =>
      have hconv := sum_coeff_mul_armaTransferCoeff (hC0 ▸ one_ne_zero) D 1
      rw [Finset.sum_range_succ, Finset.sum_range_one, hC0, hC1, hD1, Nat.sub_zero, Nat.sub_self,
        armaTransferCoeff_zero hC0, hD0] at hconv
      rw [hmarkov 0, pow_zero, one_mul]; linarith
    | succ k =>
      have hconv := sum_coeff_mul_armaTransferCoeff (hC0 ▸ one_ne_zero) D (k + 2)
      have hsum2 :
          ∑ j ∈ Finset.range (k + 3), C.coeff j * armaTransferCoeff C D (k + 2 - j) =
            C.coeff 0 * armaTransferCoeff C D (k + 2) +
              C.coeff 1 * armaTransferCoeff C D (k + 1) := by
        rw [Finset.range_eq_Ico, Finset.sum_eq_sum_Ico_succ_bot (by omega : 0 < k + 3),
          Finset.sum_eq_sum_Ico_succ_bot (by omega : 1 < k + 3),
          Finset.sum_eq_zero fun j hj ↦ by rw [hCge2 j (Finset.mem_Ico.mp hj).1, zero_mul],
          add_zero, Nat.sub_zero, show k + 2 - 1 = k + 1 by omega]
      rw [hsum2, hC0, hC1, hDge2 (k + 2) (by omega), show armaTransferCoeff C D (k + 1) =
        a ^ k * (a - b) by simpa only [hmarkov k] using ih] at hconv
      rw [hmarkov (k + 1), pow_succ']; linarith

/-- Exact innovation recovery witness for the causal, invertible 1D ARMA(1,1) state-space model
with $|a| < 1$, $|b| < 1$, and bounded innovations $\varepsilon$. -/
theorem arma11_innovation_recovery {a b : ℝ} (ha : |a| < 1) (hb : |b| < 1)
    {ε : ℤ → ℝ} (hε : ∃ B : ℝ, ∀ t : ℤ, |ε t| ≤ B) (n : ℤ) :
    let H : Matrix (Fin 1) (Fin 1) ℝ := Matrix.of (fun _ _ ↦ a)
    let K : Fin 1 → ℝ := fun _ ↦ a - b
    let L : Fin 1 → ℝ := fun _ ↦ 1
    stateSpaceOutput H K L ε n -
        dotProduct L (stateSpaceState (H - Matrix.vecMulVec K L) K (stateSpaceOutput H K L ε) n) =
      ε n :=
  stateSpaceOutput_sub_dotProduct_inverse_recovery
    (isExpStableMatrix_arma11_state ha) (isExpStableMatrix_arma11_inverse a hb) hε n

end Witnesses

end ProbabilityTheory
