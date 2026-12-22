module

public import PaperLib.Probability.MarkovChain.FiniteMixing

import PaperLib.Probability.MarkovChain.RelaxationTime

/-!
# Bottleneck Ratio (Conductance) Mixing-Time Lower Bound

Edge flow `Matrix.edgeFlow`, subset bottleneck ratio (conductance) `Matrix.bottleneckRatioOf`,
and the elementary inductive total-variation and mixing-time lower bounds of Levin and Peres
(*Markov Chains and Mixing Times*, 2nd ed., 2017, Theorem 7.4) for finite-state Markov chains
on `Matrix S S ℝ`, together with an exact sharpness witness on `Matrix.flipChainFinTwo`.

All results are proved under standard Lean axioms.

## Main declarations

* `Matrix.edgeFlow`, `Matrix.edgeFlow_def`, `Matrix.edgeFlow_nonneg`,
  `Matrix.edgeFlow_empty_left`, `Matrix.edgeFlow_empty_right`, `Matrix.edgeFlow_le_sum`.
* `Matrix.bottleneckRatioOf`, `Matrix.bottleneckRatioOf_def`,
  `Matrix.bottleneckRatioOf_nonneg`, `Matrix.bottleneckRatioOf_le_one`.
* `Matrix.sub_mul_bottleneckRatioOf_le_maxTvDist`.
* `Matrix.sub_le_mixingTime_mul_bottleneckRatioOf`,
  `Matrix.sub_le_mixingTime_mul_bottleneckRatioOf_of_isPrimitive`,
  `Matrix.sub_div_bottleneckRatioOf_le_mixingTime`,
  `Matrix.sub_div_bottleneckRatioOf_le_mixingTime_of_isPrimitive`,
  `Matrix.half_sub_div_bottleneckRatioOf_le_mixingTime`,
  `Matrix.half_sub_div_bottleneckRatioOf_le_mixingTime_of_isPrimitive`.
* `Matrix.edgeFlow_flipChainFinTwo_singleton_zero`,
  `Matrix.bottleneckRatioOf_flipChainFinTwo_singleton_zero`,
  `Matrix.half_sub_div_bottleneckRatioOf_flipChainFinTwo_quarter`.

## References

* Hamid Beigy, Mohammad Mahini, Salman Qadami, Morteza Saghafian, *Approximating Simplet
  Frequency Distribution for Simplicial Complexes*, arXiv:2402.16777 (2024) (source licensed
  under CC BY 4.0).
-/

public section

open scoped BigOperators Matrix
open Finset ProbabilityTheory

namespace Matrix

/-! ### 1. Edge flow and bottleneck ratio -/

section EdgeFlow

variable {S : Type*}

/-- Stationary edge flow from $A$ to $B$: $Q(A, B) = \sum_{x \in A} \sum_{y \in B} \pi(x) P(x, y)$.
-/
def edgeFlow (P : Matrix S S ℝ) (π : S → ℝ) (A B : Finset S) : ℝ :=
  ∑ x ∈ A, ∑ y ∈ B, π x * P x y

/-- Definitional formula for `Matrix.edgeFlow`. -/
lemma edgeFlow_def (P : Matrix S S ℝ) (π : S → ℝ) (A B : Finset S) :
    P.edgeFlow π A B = ∑ x ∈ A, ∑ y ∈ B, π x * P x y := by rfl

/-- Nonnegativity of `Matrix.edgeFlow` for entrywise nonnegative $P$ and $\pi$. -/
lemma edgeFlow_nonneg {P : Matrix S S ℝ} {π : S → ℝ} (hP : ∀ x y, 0 ≤ P x y)
    (hπ : ∀ x, 0 ≤ π x) (A B : Finset S) : 0 ≤ P.edgeFlow π A B :=
  sum_nonneg fun x _ ↦ sum_nonneg fun y _ ↦ mul_nonneg (hπ x) (hP x y)

/-- Edge flow out of the empty set is zero. -/
@[simp, grind =]
lemma edgeFlow_empty_left (P : Matrix S S ℝ) (π : S → ℝ) (B : Finset S) :
    P.edgeFlow π ∅ B = 0 := by
  simp [edgeFlow_def]

/-- Edge flow into the empty set is zero. -/
@[simp, grind =]
lemma edgeFlow_empty_right (P : Matrix S S ℝ) (π : S → ℝ) (A : Finset S) :
    P.edgeFlow π A ∅ = 0 := by
  simp [edgeFlow_def]

/-- For a row-stochastic matrix $P$ and nonnegative $\pi$, $Q(A, B) \le \pi(A)$. -/
lemma edgeFlow_le_sum [Fintype S] {P : Matrix S S ℝ} {π : S → ℝ}
    (hP : IsStochasticMatrix P) (hπ : ∀ x, 0 ≤ π x) (A B : Finset S) :
    P.edgeFlow π A B ≤ ∑ x ∈ A, π x := by
  rw [edgeFlow_def]
  refine sum_le_sum fun x _ ↦ ?_
  rw [← mul_sum]
  calc
    π x * ∑ y ∈ B, P x y ≤ π x * ∑ y : S, P x y :=
      mul_le_mul_of_nonneg_left (sum_le_univ_sum_of_nonneg (fun y ↦ hP.nonneg x y)) (hπ x)
    _ = π x := by rw [hP.row_sum x, mul_one]

end EdgeFlow

section BottleneckRatio

variable {S : Type*} [Fintype S] [DecidableEq S]

/-- Bottleneck ratio (conductance) of a subset $A \subseteq S$:
$\Phi(A) = Q(A, A^c) / \pi(A)$. -/
noncomputable def bottleneckRatioOf (P : Matrix S S ℝ) (π : S → ℝ) (A : Finset S) : ℝ :=
  P.edgeFlow π A Aᶜ / ∑ x ∈ A, π x

/-- Definitional formula for `Matrix.bottleneckRatioOf`. -/
lemma bottleneckRatioOf_def (P : Matrix S S ℝ) (π : S → ℝ) (A : Finset S) :
    P.bottleneckRatioOf π A = P.edgeFlow π A Aᶜ / ∑ x ∈ A, π x := by rfl

/-- Nonnegativity of `Matrix.bottleneckRatioOf` for entrywise nonnegative $P$ and $\pi$. -/
lemma bottleneckRatioOf_nonneg {P : Matrix S S ℝ} {π : S → ℝ}
    (hP : ∀ x y, 0 ≤ P x y) (hπ : ∀ x, 0 ≤ π x) (A : Finset S) :
    0 ≤ P.bottleneckRatioOf π A :=
  div_nonneg (edgeFlow_nonneg hP hπ A Aᶜ) (sum_nonneg fun x _ ↦ hπ x)

/-- For a row-stochastic matrix $P$ and nonnegative $\pi$, $\Phi(A) \le 1$. -/
lemma bottleneckRatioOf_le_one {P : Matrix S S ℝ} {π : S → ℝ}
    (hP : IsStochasticMatrix P) (hπ : ∀ x, 0 ≤ π x) (A : Finset S) :
    P.bottleneckRatioOf π A ≤ 1 := by
  rw [bottleneckRatioOf_def]
  have hsum : 0 ≤ ∑ x ∈ A, π x := sum_nonneg fun x _ ↦ hπ x
  rcases hsum.eq_or_lt with h0 | hpos
  · rw [← h0, div_zero]; norm_num
  · exact (div_le_one hpos).mpr (edgeFlow_le_sum hP hπ A Aᶜ)

/-! ### 2. Inductive total-variation lower bound -/

private noncomputable def condDist (π : S → ℝ) (A : Finset S) : S → ℝ :=
  fun x ↦ if x ∈ A then π x / ∑ z ∈ A, π z else 0

private lemma isProbDist_condDist {π : S → ℝ} (hπ : ∀ x, 0 ≤ π x) {A : Finset S}
    (hA : 0 < ∑ x ∈ A, π x) : IsProbDist (condDist π A) := by
  refine ⟨fun x ↦ ?_, ?_⟩
  · dsimp only [condDist]
    split_ifs
    · exact div_nonneg (hπ x) hA.le
    · exact le_rfl
  · simp only [condDist, sum_ite, sum_const_zero, add_zero]
    rw [show (univ.filter fun x ↦ x ∈ A) = A by ext x; simp, ← sum_div, div_self hA.ne']

private lemma condDist_vecMul_pow_le {P : Matrix S S ℝ} {π : S → ℝ}
    (hP : IsStochasticMatrix P) (hstat : IsStationaryMeasure P π) (hπ : ∀ x, 0 ≤ π x)
    {A : Finset S} (hA : 0 < ∑ x ∈ A, π x) (t : ℕ) (y : S) :
    (condDist π A ᵥ* P ^ t) y ≤ π y / ∑ z ∈ A, π z := by
  have hPt : IsStochasticMatrix (P ^ t) := hP.pow t
  have hstat_t : (π ᵥ* P ^ t) y = π y :=
    congrFun ((isStationaryMeasure_iff (P ^ t) π).mp (hstat.pow t)) y
  calc
    (condDist π A ᵥ* P ^ t) y
      = ∑ x : S, (if x ∈ A then π x / ∑ z ∈ A, π z else 0) * (P ^ t) x y := rfl
    _ = ∑ x ∈ A, (π x / ∑ z ∈ A, π z) * (P ^ t) x y := by
          rw [← sum_subset (subset_univ A)]
          · exact sum_congr rfl fun x hx ↦ by simp [hx]
          · intro x _ hx; simp [hx]
    _ = (∑ x ∈ A, π x * (P ^ t) x y) / ∑ z ∈ A, π z := by
          rw [sum_div]; exact sum_congr rfl fun x _ ↦ by ring
    _ ≤ (∑ x : S, π x * (P ^ t) x y) / ∑ z ∈ A, π z := by
          refine div_le_div_of_nonneg_right ?_ hA.le
          exact sum_le_univ_sum_of_nonneg fun x ↦ mul_nonneg (hπ x) (hPt.nonneg x y)
    _ = π y / ∑ z ∈ A, π z := by rw [← hstat_t]; rfl

private lemma sum_compl_condDist_vecMul_pow_succ_le {P : Matrix S S ℝ} {π : S → ℝ}
    (hP : IsStochasticMatrix P) (hstat : IsStationaryMeasure P π) (hπ : ∀ x, 0 ≤ π x)
    {A : Finset S} (hA : 0 < ∑ x ∈ A, π x) (t : ℕ) :
    ∑ z ∈ Aᶜ, (condDist π A ᵥ* P ^ (t + 1)) z ≤
      (∑ y ∈ Aᶜ, (condDist π A ᵥ* P ^ t) y) + P.bottleneckRatioOf π A := by
  have hμ_prob : IsProbDist (condDist π A ᵥ* P ^ t) :=
    (hP.pow t).vecMul_isProbDist (isProbDist_condDist hπ hA)
  have hstep : ∑ z ∈ Aᶜ, (condDist π A ᵥ* P ^ (t + 1)) z =
      ∑ y : S, (condDist π A ᵥ* P ^ t) y * ∑ z ∈ Aᶜ, P y z := by
    calc
      ∑ z ∈ Aᶜ, (condDist π A ᵥ* P ^ (t + 1)) z
        = ∑ z ∈ Aᶜ, ((condDist π A ᵥ* P ^ t) ᵥ* P) z := by
            rw [pow_succ, ← Matrix.vecMul_vecMul]
      _ = ∑ z ∈ Aᶜ, ∑ y : S, (condDist π A ᵥ* P ^ t) y * P y z := rfl
      _ = ∑ y : S, ∑ z ∈ Aᶜ, (condDist π A ᵥ* P ^ t) y * P y z := sum_comm
      _ = ∑ y : S, (condDist π A ᵥ* P ^ t) y * ∑ z ∈ Aᶜ, P y z :=
            sum_congr rfl fun _ _ ↦ (mul_sum ..).symm
  rw [hstep, ← sum_add_sum_compl A, add_comm]
  refine add_le_add ?_ ?_
  · refine sum_le_sum fun y _ ↦ ?_
    calc
      (condDist π A ᵥ* P ^ t) y * ∑ z ∈ Aᶜ, P y z
        ≤ (condDist π A ᵥ* P ^ t) y * ∑ z : S, P y z :=
            mul_le_mul_of_nonneg_left
              (sum_le_univ_sum_of_nonneg fun z ↦ hP.nonneg y z) (hμ_prob.nonneg y)
      _ = (condDist π A ᵥ* P ^ t) y := by rw [hP.row_sum y, mul_one]
  · calc
      ∑ y ∈ A, (condDist π A ᵥ* P ^ t) y * ∑ z ∈ Aᶜ, P y z
        ≤ ∑ y ∈ A, (π y / ∑ x ∈ A, π x) * ∑ z ∈ Aᶜ, P y z :=
            sum_le_sum fun y _ ↦
              mul_le_mul_of_nonneg_right
                (condDist_vecMul_pow_le hP hstat hπ hA t y)
                (sum_nonneg fun z _ ↦ hP.nonneg y z)
      _ = (∑ y ∈ A, ∑ z ∈ Aᶜ, π y * P y z) / ∑ x ∈ A, π x := by
            rw [sum_div]
            refine sum_congr rfl fun y _ ↦ ?_
            rw [← mul_sum, div_mul_eq_mul_div]
      _ = P.bottleneckRatioOf π A := by rw [bottleneckRatioOf_def, edgeFlow_def]

private lemma sum_compl_condDist_vecMul_pow_le {P : Matrix S S ℝ} {π : S → ℝ}
    (hP : IsStochasticMatrix P) (hstat : IsStationaryMeasure P π) (hπ : ∀ x, 0 ≤ π x)
    {A : Finset S} (hA : 0 < ∑ x ∈ A, π x) (t : ℕ) :
    ∑ y ∈ Aᶜ, (condDist π A ᵥ* P ^ t) y ≤ (t : ℝ) * P.bottleneckRatioOf π A := by
  induction t with
  | zero =>
    rw [pow_zero, Matrix.vecMul_one, Nat.cast_zero, zero_mul]
    exact (sum_eq_zero fun y hy ↦ by simp [condDist, mem_compl.mp hy]).le
  | succ t ih =>
    push_cast
    linarith [sum_compl_condDist_vecMul_pow_succ_le hP hstat hπ hA t]

/-- Bottleneck-ratio total-variation lower bound: for any finite-state stochastic matrix $P$
with stationary probability distribution $\pi$ and subset $A$ of positive $\pi$-mass,
$1 - \pi(A) - t\,\Phi(A) \le d(t)$ for every step $t \in \mathbb{N}$. -/
theorem sub_mul_bottleneckRatioOf_le_maxTvDist {P : Matrix S S ℝ} {π : S → ℝ}
    (hP : IsStochasticMatrix P) (hstat : IsStationaryMeasure P π) (hπ : IsProbDist π)
    {A : Finset S} (hA : 0 < ∑ x ∈ A, π x) (t : ℕ) :
    1 - (∑ x ∈ A, π x) - (t : ℝ) * P.bottleneckRatioOf π A ≤ P.maxTvDist π t := by
  have hν : IsProbDist (condDist π A) := isProbDist_condDist hπ.nonneg hA
  have hμ : IsProbDist (condDist π A ᵥ* P ^ t) := (hP.pow t).vecMul_isProbDist hν
  have hcompl := sum_compl_condDist_vecMul_pow_le hP hstat hπ.nonneg hA t
  have htot : ∑ y ∈ A, (condDist π A ᵥ* P ^ t) y + ∑ y ∈ Aᶜ, (condDist π A ᵥ* P ^ t) y = 1 := by
    rw [sum_add_sum_compl, hμ.sum_eq_one]
  have hevent : (∑ y ∈ A, (condDist π A ᵥ* P ^ t) y) - (∑ y ∈ A, π y) ≤
      tvDistVec (condDist π A ᵥ* P ^ t) π := by
    calc
      (∑ y ∈ A, (condDist π A ᵥ* P ^ t) y) - (∑ y ∈ A, π y)
        = ∑ y ∈ A, ((condDist π A ᵥ* P ^ t) y - π y) := (sum_sub_distrib _ _).symm
      _ ≤ |∑ y ∈ A, ((condDist π A ᵥ* P ^ t) y - π y)| := le_abs_self _
      _ ≤ tvDistVec (condDist π A ᵥ* P ^ t) π :=
            abs_sum_sub_le_tvDistVec (hμ.sum_eq_one.trans hπ.sum_eq_one.symm) A
  have hmax : tvDistVec (condDist π A ᵥ* P ^ t) π ≤ P.maxTvDist π t :=
    tvDistVec_vecMul_pow_le_maxTvDist P π t hν
  linarith

/-! ### 3. Mixing-time lower bounds -/

/-- Multiplicative bottleneck-ratio mixing-time lower bound: whenever $d(t) \le \varepsilon$ is
attained at some step $t$, $1 - \pi(A) - \varepsilon \le t_{\mathrm{mix}}(\varepsilon)\,\Phi(A)$.
-/
theorem sub_le_mixingTime_mul_bottleneckRatioOf {P : Matrix S S ℝ} {π : S → ℝ}
    (hP : IsStochasticMatrix P) (hstat : IsStationaryMeasure P π) (hπ : IsProbDist π)
    {A : Finset S} (hA : 0 < ∑ x ∈ A, π x) {ε : ℝ}
    (hreach : ∃ t : ℕ, P.maxTvDist π t ≤ ε) :
    1 - (∑ x ∈ A, π x) - ε ≤ (P.mixingTime π ε : ℝ) * P.bottleneckRatioOf π A := by
  have hmix : P.maxTvDist π (P.mixingTime π ε) ≤ ε := maxTvDist_mixingTime_le hreach
  have hbd := sub_mul_bottleneckRatioOf_le_maxTvDist hP hstat hπ hA (P.mixingTime π ε)
  linarith

/-- Primitive version of `Matrix.sub_le_mixingTime_mul_bottleneckRatioOf` for any $\varepsilon > 0$.
-/
theorem sub_le_mixingTime_mul_bottleneckRatioOf_of_isPrimitive {P : Matrix S S ℝ} {π : S → ℝ}
    (hP : IsStochasticMatrix P) (hPrim : P.IsPrimitive) (hstat : IsStationaryMeasure P π)
    (hπ : IsProbDist π) {A : Finset S} (hA : 0 < ∑ x ∈ A, π x) {ε : ℝ} (hε : 0 < ε) :
    1 - (∑ x ∈ A, π x) - ε ≤ (P.mixingTime π ε : ℝ) * P.bottleneckRatioOf π A :=
  sub_le_mixingTime_mul_bottleneckRatioOf hP hstat hπ hA
    ⟨P.mixingTime π ε, hPrim.maxTvDist_mixingTime_le hP hstat hπ hε⟩

/-- Conductance mixing-time lower bound for any positive-conductance subset $A$:
$(1 - \pi(A) - \varepsilon) / \Phi(A) \le t_{\mathrm{mix}}(\varepsilon)$. -/
theorem sub_div_bottleneckRatioOf_le_mixingTime {P : Matrix S S ℝ} {π : S → ℝ}
    (hP : IsStochasticMatrix P) (hstat : IsStationaryMeasure P π) (hπ : IsProbDist π)
    {A : Finset S} (hA : 0 < ∑ x ∈ A, π x) {ε : ℝ}
    (hreach : ∃ t : ℕ, P.maxTvDist π t ≤ ε) (hΦ : 0 < P.bottleneckRatioOf π A) :
    (1 - (∑ x ∈ A, π x) - ε) / P.bottleneckRatioOf π A ≤ (P.mixingTime π ε : ℝ) :=
  (div_le_iff₀ hΦ).mpr (sub_le_mixingTime_mul_bottleneckRatioOf hP hstat hπ hA hreach)

/-- Primitive version of `Matrix.sub_div_bottleneckRatioOf_le_mixingTime` for any $\varepsilon > 0$.
-/
theorem sub_div_bottleneckRatioOf_le_mixingTime_of_isPrimitive {P : Matrix S S ℝ} {π : S → ℝ}
    (hP : IsStochasticMatrix P) (hPrim : P.IsPrimitive) (hstat : IsStationaryMeasure P π)
    (hπ : IsProbDist π) {A : Finset S} (hA : 0 < ∑ x ∈ A, π x) {ε : ℝ} (hε : 0 < ε)
    (hΦ : 0 < P.bottleneckRatioOf π A) :
    (1 - (∑ x ∈ A, π x) - ε) / P.bottleneckRatioOf π A ≤ (P.mixingTime π ε : ℝ) :=
  (div_le_iff₀ hΦ).mpr
    (sub_le_mixingTime_mul_bottleneckRatioOf_of_isPrimitive hP hPrim hstat hπ hA hε)

/-- Half-mass bottleneck-ratio mixing-time lower bound: whenever $\pi(A) \le 1/2$ and
$\Phi(A) > 0$, $(1/2 - \varepsilon) / \Phi(A) \le t_{\mathrm{mix}}(\varepsilon)$. -/
theorem half_sub_div_bottleneckRatioOf_le_mixingTime {P : Matrix S S ℝ} {π : S → ℝ}
    (hP : IsStochasticMatrix P) (hstat : IsStationaryMeasure P π) (hπ : IsProbDist π)
    {A : Finset S} (hA : 0 < ∑ x ∈ A, π x) (hA_half : ∑ x ∈ A, π x ≤ 1 / 2) {ε : ℝ}
    (hreach : ∃ t : ℕ, P.maxTvDist π t ≤ ε) (hΦ : 0 < P.bottleneckRatioOf π A) :
    (1 / 2 - ε) / P.bottleneckRatioOf π A ≤ (P.mixingTime π ε : ℝ) :=
  (div_le_div_of_nonneg_right (by linarith) hΦ.le).trans
    (sub_div_bottleneckRatioOf_le_mixingTime hP hstat hπ hA hreach hΦ)

/-- Primitive version of `Matrix.half_sub_div_bottleneckRatioOf_le_mixingTime` for any
$\varepsilon > 0$. -/
theorem half_sub_div_bottleneckRatioOf_le_mixingTime_of_isPrimitive {P : Matrix S S ℝ}
    {π : S → ℝ} (hP : IsStochasticMatrix P) (hPrim : P.IsPrimitive)
    (hstat : IsStationaryMeasure P π) (hπ : IsProbDist π) {A : Finset S}
    (hA : 0 < ∑ x ∈ A, π x) (hA_half : ∑ x ∈ A, π x ≤ 1 / 2) {ε : ℝ} (hε : 0 < ε)
    (hΦ : 0 < P.bottleneckRatioOf π A) :
    (1 / 2 - ε) / P.bottleneckRatioOf π A ≤ (P.mixingTime π ε : ℝ) :=
  (div_le_div_of_nonneg_right (by linarith) hΦ.le).trans
    (sub_div_bottleneckRatioOf_le_mixingTime_of_isPrimitive hP hPrim hstat hπ hA hε hΦ)

end BottleneckRatio

/-! ### 4. Exact sharpness witness on `flipChainFinTwo` -/

section Witness

/-- Edge flow out of $\{0\}$ for `Matrix.flipChainFinTwo` under the uniform law is $1/8$. -/
lemma edgeFlow_flipChainFinTwo_singleton_zero :
    flipChainFinTwo.edgeFlow (fun _ : Fin 2 ↦ (1 / 2 : ℝ)) ({0} : Finset (Fin 2))
      ({0} : Finset (Fin 2))ᶜ = 1 / 8 := by
  have hcompl : ({0} : Finset (Fin 2))ᶜ = {1} := by decide
  rw [edgeFlow_def, hcompl, sum_singleton, sum_singleton, flipChainFinTwo_apply]
  norm_num

/-- Bottleneck ratio of $\{0\}$ for `Matrix.flipChainFinTwo` under the uniform law is $1/4$. -/
lemma bottleneckRatioOf_flipChainFinTwo_singleton_zero :
    flipChainFinTwo.bottleneckRatioOf (fun _ : Fin 2 ↦ (1 / 2 : ℝ)) ({0} : Finset (Fin 2)) =
      1 / 4 := by
  rw [bottleneckRatioOf_def, edgeFlow_flipChainFinTwo_singleton_zero, sum_singleton]
  norm_num

/-- Sharpness witness: on `Matrix.flipChainFinTwo` at $\varepsilon = 1/4$, the half-mass
bottleneck-ratio lower bound $(1/2 - 1/4) / \Phi(\{0\}) = 1$ attains `mixingTime` with equality.
-/
theorem half_sub_div_bottleneckRatioOf_flipChainFinTwo_quarter :
    (1 / 2 - (1 / 4 : ℝ)) /
        flipChainFinTwo.bottleneckRatioOf (fun _ : Fin 2 ↦ (1 / 2 : ℝ)) ({0} : Finset (Fin 2)) =
      (flipChainFinTwo.mixingTime (fun _ : Fin 2 ↦ (1 / 2 : ℝ)) (1 / 4) : ℝ) := by
  rw [bottleneckRatioOf_flipChainFinTwo_singleton_zero, mixingTime_flipChainFinTwo_quarter]
  norm_num

end Witness

end Matrix
