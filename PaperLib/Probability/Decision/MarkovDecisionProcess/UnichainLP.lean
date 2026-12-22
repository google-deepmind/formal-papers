module

public import PaperLib.Optimization.LinearProgramming.StandardForm
public import PaperLib.Probability.Decision.MarkovDecisionProcess.UnichainAverageCost

/-!
# Unichain Markov Chains and MDPs: Variance Limits and Occupancy Linear Programming

Variance convergence for finite-state unichain Markov chains and augmented occupancy linear
programming duality for unichain average-cost Markov decision processes (MDPs) on finite state and
action spaces:

1. **Cesàro and aperiodic moment/variance limits (`Matrix.IsUnichain`)**: state-independent Cesàro
   convergence of squared deviations (`tendsto_cesaro_variance`), vector-matrix Cesàro dot-product
   and variance convergence (`tendsto_cesaro_vecMul_pow_dotProduct`,
   `tendsto_cesaro_vecMul_pow_variance_of_isProbDist`), and convergence of marginal distributions,
   expectations, and time-marginal variances under closed-class or global aperiodicity.
2. **Augmented occupancy linear program (`ProbabilityTheory.unichainOccupancyLPMatrix`)**:
   rank-one shifted balance matrix $A_{i, (j, a)} = \mathbf{1}_{\{i = j\}} - P(i \mid j, a) + 1$,
   equivalence between `LinearProgramming.IsPrimalFeasible` and normalized stationary flow
   conservation (`isPrimalFeasible_unichainOccupancyLPMatrix_iff`), policy state-action occupancy
   measures (`policyStateActionOccupancy`), and surjective policy realization of feasible flows
   (`exists_isStochasticMatrix_occupancy_eq_of_isPrimalFeasible`).
3. **Shifted Poisson potentials, reduced costs, and strong LP duality**:
   `unichainPotential` $v_\pi = (I - P^\pi + \mathbf{1}\mathbf{1}^\top)^{-1} c_\pi$, dual slack and
   signed reduced-cost advantage vector `unichainReducedCost`, complementary slackness
   (`complementary_slackness_unichainPotential`), equivalence between dual feasibility and the ACOE
   inequality (`isDualFeasible_unichainPotential_iff`), and strong LP duality attaining
   `optimalAverageCost` (`unichain_occupancy_strong_lp_duality`,
   `isLeast_dotProduct_unichainOccupancyLP`).
4. **Sharp `[Nontrivial]` `Fin 2 × Bool` witnesses**: reusing `absorbentUnichainMDP` and
   `absorbentCost` to certify primal/dual LP optimality for `d ≡ true` and explicit dual
   infeasibility (`unichainReducedCost = 1 > 0` at `(1, true)`) for `d ≡ false`.

## Main declarations

* `Matrix.IsUnichain.tendsto_cesaro_variance`,
  `Matrix.IsUnichain.tendsto_cesaro_vecMul_pow_dotProduct`,
  `Matrix.IsUnichain.tendsto_cesaro_vecMul_pow_variance_of_isProbDist`,
  `Matrix.IsUnichain.tendsto_vecMul_pow_of_isAperiodic_on_closedClass`,
  `Matrix.IsUnichain.tendsto_vecMul_pow_of_isAperiodic`,
  `Matrix.IsUnichain.tendsto_vecMul_pow_dotProduct_of_isAperiodic_on_closedClass`,
  `Matrix.IsUnichain.tendsto_vecMul_pow_dotProduct_of_isAperiodic`,
  `Matrix.IsUnichain.tendsto_timeMarginal_variance_of_isAperiodic_on_closedClass`,
  `Matrix.IsUnichain.tendsto_timeMarginal_variance_of_isAperiodic`.
* `ProbabilityTheory.unichainOccupancyLPMatrix`,
  `ProbabilityTheory.isPrimalFeasible_unichainOccupancyLPMatrix_iff`,
  `ProbabilityTheory.policyStateActionOccupancy`,
  `ProbabilityTheory.isPrimalFeasible_policyStateActionOccupancy`,
  `ProbabilityTheory.exists_isStochasticMatrix_occupancy_eq_of_isPrimalFeasible`.
* `ProbabilityTheory.unichainPotential`, `ProbabilityTheory.unichainReducedCost`,
  `ProbabilityTheory.dualSlack_unichainPotential_self`,
  `ProbabilityTheory.unichainReducedCost_unichainPotential_self`,
  `ProbabilityTheory.complementary_slackness_unichainPotential`,
  `ProbabilityTheory.isDualFeasible_unichainPotential_iff`.
* `ProbabilityTheory.isPrimalOptimal_policyStateActionOccupancy_of_isDualFeasible`,
  `ProbabilityTheory.isDualOptimal_unichainPotential_of_isDualFeasible`,
  `ProbabilityTheory.policyAverageCost_eq_optimalAverageCost_of_isDualFeasible_unichainPotential`,
  `ProbabilityTheory.isDualFeasible_unichainPotential_optimalAvgGreedyRule`,
  `ProbabilityTheory.unichain_occupancy_strong_lp_duality`,
  `ProbabilityTheory.isLeast_dotProduct_unichainOccupancyLP`.

## References

* Li Xia, Shuai Ma, *Global Algorithms for Mean-Variance Optimization in Markov Decision
  Processes*, arXiv:2302.13710 (2023) (source licensed under CC BY 4.0).
-/

@[expose] public section

open Filter Finset ProbabilityTheory Topology
open scoped BigOperators Matrix Topology

/-! ### Part 1: Variance and Moment Limits for Unichain Markov Chains -/

namespace Matrix

section UnichainMomentsAndVariance

variable {S : Type*} [Fintype S] [DecidableEq S]

private lemma tendsto_cesaro_pow_mulVec_dotProduct {P : Matrix S S ℝ} (hP : P.IsUnichain)
    (g : S → ℝ) (s : S) :
    Tendsto (fun N : ℕ ↦ (1 / (N : ℝ)) * ∑ t ∈ Finset.range N, ((P ^ t) *ᵥ g) s)
      atTop (𝓝 (∑ j : S, hP.stationary j * g j)) := by
  have hid (N : ℕ) :
      (1 / (N : ℝ)) * ∑ t ∈ Finset.range N, ((P ^ t) *ᵥ g) s =
        ∑ j : S, ((1 / (N : ℝ)) * ∑ t ∈ Finset.range N, (P ^ t) s j) * g j := by
    simp_rw [Matrix.mulVec, dotProduct]; rw [Finset.sum_comm, Finset.mul_sum]
    exact Finset.sum_congr rfl fun j _ ↦ by rw [← Finset.sum_mul, mul_assoc]
  simp_rw [hid]
  exact tendsto_finsetSum Finset.univ fun j _ ↦
    (hP.tendsto_cesaro_pow s j).mul (tendsto_const_nhds (x := g j))

/-- **State-independent Cesàro variance limit** for finite unichain Markov chains: starting from
any state `s`, the time-averaged expected squared deviation from the stationary mean
`hP.stationary ⬝ᵥ f` converges to the stationary variance. -/
theorem IsUnichain.tendsto_cesaro_variance {P : Matrix S S ℝ} (hP : P.IsUnichain) (f : S → ℝ)
    (s : S) :
    Tendsto (fun N : ℕ ↦ (1 / (N : ℝ)) *
      ∑ t ∈ Finset.range N, ((P ^ t) *ᵥ fun j ↦ (f j - (hP.stationary ⬝ᵥ f)) ^ 2) s)
      atTop (𝓝 (∑ j : S, hP.stationary j * (f j - (hP.stationary ⬝ᵥ f)) ^ 2)) :=
  tendsto_cesaro_pow_mulVec_dotProduct hP (fun j ↦ (f j - (hP.stationary ⬝ᵥ f)) ^ 2) s

/-- **Cesàro expectation limit** for arbitrary initial row vectors `ν : S → ℝ` under a finite
unichain Markov matrix `P`. -/
theorem IsUnichain.tendsto_cesaro_vecMul_pow_dotProduct {P : Matrix S S ℝ} (hP : P.IsUnichain)
    (ν f : S → ℝ) :
    Tendsto (fun N : ℕ ↦ (1 / (N : ℝ)) * ∑ t ∈ Finset.range N, (ν ᵥ* P ^ t) ⬝ᵥ f)
      atTop (𝓝 ((∑ i : S, ν i) * (hP.stationary ⬝ᵥ f))) := by
  have hid (N : ℕ) :
      (1 / (N : ℝ)) * ∑ t ∈ Finset.range N, (ν ᵥ* P ^ t) ⬝ᵥ f =
        ∑ j : S, (((1 / (N : ℝ)) • ∑ t ∈ Finset.range N, ν ᵥ* P ^ t) j) * f j := by
    simp only [dotProduct, Pi.smul_apply, Finset.sum_apply, smul_eq_mul]
    rw [Finset.sum_comm, Finset.mul_sum]
    exact Finset.sum_congr rfl fun j _ ↦ by rw [← Finset.sum_mul, mul_assoc]
  simp_rw [hid]
  have hlim := tendsto_finsetSum Finset.univ fun j (_ : j ∈ Finset.univ) ↦
    ((tendsto_pi_nhds.mp (hP.tendsto_cesaro_vecMul_pow ν) j).mul
      (tendsto_const_nhds (x := f j)))
  simpa [dotProduct, Finset.mul_sum, smul_eq_mul, mul_assoc] using hlim

/-- **Cesàro variance limit** from an arbitrary initial probability distribution `ν`. -/
theorem IsUnichain.tendsto_cesaro_vecMul_pow_variance_of_isProbDist {P : Matrix S S ℝ}
    (hP : P.IsUnichain) {ν : S → ℝ} (hν : IsProbDist ν) (f : S → ℝ) :
    Tendsto (fun N : ℕ ↦ (1 / (N : ℝ)) *
      ∑ t ∈ Finset.range N, (ν ᵥ* P ^ t) ⬝ᵥ fun j ↦ (f j - (hP.stationary ⬝ᵥ f)) ^ 2)
      atTop (𝓝 (∑ j : S, hP.stationary j * (f j - (hP.stationary ⬝ᵥ f)) ^ 2)) := by
  simpa [hν.sum_eq_one, dotProduct] using
    hP.tendsto_cesaro_vecMul_pow_dotProduct ν (fun j ↦ (f j - (hP.stationary ⬝ᵥ f)) ^ 2)

/-- **Time-marginal distribution convergence** under aperiodicity on the unique closed class. -/
theorem IsUnichain.tendsto_vecMul_pow_of_isAperiodic_on_closedClass {P : Matrix S S ℝ}
    (hP : P.IsUnichain)
    (hAp : ∀ x ∈ hP.uniqueClosedClass, ∃ N : ℕ, ∀ k : ℕ, N ≤ k → 0 < (P ^ k) x x)
    {ν : S → ℝ} (hν : IsProbDist ν) (j : S) :
    Tendsto (fun t : ℕ ↦ (ν ᵥ* P ^ t) j) atTop (𝓝 (hP.stationary j)) := by
  have hsum := tendsto_finsetSum Finset.univ fun i (_ : i ∈ Finset.univ) ↦
    (tendsto_const_nhds (x := ν i)).mul (hP.tendsto_pow_of_isAperiodic_on_closedClass hAp i j)
  simpa [Matrix.vecMul, dotProduct, ← Finset.sum_mul, hν.sum_eq_one] using hsum

/-- **Time-marginal distribution convergence** for globally aperiodic finite unichains. -/
theorem IsUnichain.tendsto_vecMul_pow_of_isAperiodic {P : Matrix S S ℝ} (hP : P.IsUnichain)
    (hAp : P.IsAperiodic) {ν : S → ℝ} (hν : IsProbDist ν) (j : S) :
    Tendsto (fun t : ℕ ↦ (ν ᵥ* P ^ t) j) atTop (𝓝 (hP.stationary j)) :=
  hP.tendsto_vecMul_pow_of_isAperiodic_on_closedClass
    (fun x _ ↦ (isAperiodic_iff P).mp hAp x) hν j

/-- **Time-marginal expectation convergence** under aperiodicity on the unique closed class. -/
theorem IsUnichain.tendsto_vecMul_pow_dotProduct_of_isAperiodic_on_closedClass {P : Matrix S S ℝ}
    (hP : P.IsUnichain)
    (hAp : ∀ x ∈ hP.uniqueClosedClass, ∃ N : ℕ, ∀ k : ℕ, N ≤ k → 0 < (P ^ k) x x)
    {ν : S → ℝ} (hν : IsProbDist ν) (f : S → ℝ) :
    Tendsto (fun t : ℕ ↦ (ν ᵥ* P ^ t) ⬝ᵥ f) atTop (𝓝 (hP.stationary ⬝ᵥ f)) :=
  tendsto_finsetSum Finset.univ fun j _ ↦
    (hP.tendsto_vecMul_pow_of_isAperiodic_on_closedClass hAp hν j).mul
      (tendsto_const_nhds (x := f j))

/-- **Time-marginal expectation convergence** for globally aperiodic finite unichains. -/
theorem IsUnichain.tendsto_vecMul_pow_dotProduct_of_isAperiodic {P : Matrix S S ℝ}
    (hP : P.IsUnichain) (hAp : P.IsAperiodic) {ν : S → ℝ} (hν : IsProbDist ν) (f : S → ℝ) :
    Tendsto (fun t : ℕ ↦ (ν ᵥ* P ^ t) ⬝ᵥ f) atTop (𝓝 (hP.stationary ⬝ᵥ f)) :=
  hP.tendsto_vecMul_pow_dotProduct_of_isAperiodic_on_closedClass
    (fun x _ ↦ (isAperiodic_iff P).mp hAp x) hν f

/-- **Time-marginal variance convergence** under aperiodicity on the unique closed class:
`Var_{ν P^t}(f) → Var_{π}(f)` as `t → ∞`. -/
theorem IsUnichain.tendsto_timeMarginal_variance_of_isAperiodic_on_closedClass {P : Matrix S S ℝ}
    (hP : P.IsUnichain)
    (hAp : ∀ x ∈ hP.uniqueClosedClass, ∃ N : ℕ, ∀ k : ℕ, N ≤ k → 0 < (P ^ k) x x)
    {ν : S → ℝ} (hν : IsProbDist ν) (f : S → ℝ) :
    Tendsto (fun t : ℕ ↦ ∑ j : S, (ν ᵥ* P ^ t) j * (f j - (ν ᵥ* P ^ t) ⬝ᵥ f) ^ 2)
      atTop (𝓝 (∑ j : S, hP.stationary j * (f j - (hP.stationary ⬝ᵥ f)) ^ 2)) :=
  tendsto_finsetSum Finset.univ fun j _ ↦
    (hP.tendsto_vecMul_pow_of_isAperiodic_on_closedClass hAp hν j).mul
      (((tendsto_const_nhds (x := f j)).sub
        (hP.tendsto_vecMul_pow_dotProduct_of_isAperiodic_on_closedClass hAp hν f)).pow 2)

/-- **Time-marginal variance convergence** for globally aperiodic finite unichains. -/
theorem IsUnichain.tendsto_timeMarginal_variance_of_isAperiodic {P : Matrix S S ℝ}
    (hP : P.IsUnichain) (hAp : P.IsAperiodic) {ν : S → ℝ} (hν : IsProbDist ν) (f : S → ℝ) :
    Tendsto (fun t : ℕ ↦ ∑ j : S, (ν ᵥ* P ^ t) j * (f j - (ν ᵥ* P ^ t) ⬝ᵥ f) ^ 2)
      atTop (𝓝 (∑ j : S, hP.stationary j * (f j - (hP.stationary ⬝ᵥ f)) ^ 2)) :=
  hP.tendsto_timeMarginal_variance_of_isAperiodic_on_closedClass
    (fun x _ ↦ (isAperiodic_iff P).mp hAp x) hν f

end UnichainMomentsAndVariance

end Matrix

/-! ### Part 2: Occupancy Linear Programming Duality for Unichain MDPs -/

namespace ProbabilityTheory

section OccupancyLPMatrix

/-- Augmented occupancy constraint matrix `A ∈ ℝ^{S × (S × A)}` for unichain average-cost MDPs,
with entries `A_{i, (j, a)} = 1_{i = j} - P(j, a, i) + 1`. -/
def unichainOccupancyLPMatrix {S A : Type*} [DecidableEq S] (P : S → A → S → ℝ) :
    Matrix S (S × A) ℝ :=
  Matrix.of fun i sa ↦ (if i = sa.1 then (1 : ℝ) else 0) - P sa.1 sa.2 i + 1

/-- Definitional equality for `ProbabilityTheory.unichainOccupancyLPMatrix`. -/
lemma unichainOccupancyLPMatrix_def {S A : Type*} [DecidableEq S] (P : S → A → S → ℝ) :
    unichainOccupancyLPMatrix P =
      Matrix.of fun i sa ↦ (if i = sa.1 then (1 : ℝ) else 0) - P sa.1 sa.2 i + 1 :=
  rfl

/-- Entrywise evaluation of `ProbabilityTheory.unichainOccupancyLPMatrix`. -/
@[simp, grind =]
lemma unichainOccupancyLPMatrix_apply {S A : Type*} [DecidableEq S] (P : S → A → S → ℝ)
    (i : S) (sa : S × A) :
    unichainOccupancyLPMatrix P i sa = (if i = sa.1 then (1 : ℝ) else 0) - P sa.1 sa.2 i + 1 :=
  rfl

/-- Primal feasibility of `unichainOccupancyLPMatrix P *ᵥ x = 1, x ≥ 0` on a nonempty finite state
space characterizes nonnegative, flow-conserving, unit-mass state-action occupancy measures. -/
theorem isPrimalFeasible_unichainOccupancyLPMatrix_iff {S A : Type*} [Fintype S] [DecidableEq S]
    [Fintype A] [Nonempty S] {P : S → A → S → ℝ} (hP : IsMDPTransitionKernel P)
    (x : S × A → ℝ) :
    LinearProgramming.IsPrimalFeasible (unichainOccupancyLPMatrix P) (1 : S → ℝ) x ↔
      (∀ sa, 0 ≤ x sa) ∧ (∀ i, ∑ a, x (i, a) = ∑ j, ∑ a, P j a i * x (j, a)) ∧
        ∑ sa, x sa = 1 := by
  rw [LinearProgramming.isPrimalFeasible_iff]
  have hmul (i : S) :
      (unichainOccupancyLPMatrix P *ᵥ x) i =
        (∑ a : A, x (i, a)) - (∑ j : S, ∑ a : A, P j a i * x (j, a)) + ∑ sa : S × A, x sa := by
    rw [Matrix.mulVec, dotProduct, Fintype.sum_prod_type]
    have hterm (j : S) (a : A) :
        unichainOccupancyLPMatrix P i (j, a) * x (j, a) =
          (if i = j then x (j, a) else 0) - P j a i * x (j, a) + x (j, a) := by
      rw [unichainOccupancyLPMatrix_apply]; split_ifs <;> ring
    simp_rw [hterm, Finset.sum_add_distrib, Finset.sum_sub_distrib]
    have h1 : ∑ j : S, ∑ a : A, (if i = j then x (j, a) else 0) = ∑ a : A, x (i, a) := by
      have hite (j : S) : ∑ a : A, (if i = j then x (j, a) else 0) =
          if i = j then ∑ a : A, x (j, a) else 0 := by split_ifs <;> simp
      simp_rw [hite]
      simp
    have h2 : ∑ j : S, ∑ a : A, x (j, a) = ∑ sa : S × A, x sa := (Fintype.sum_prod_type x).symm
    rw [h1, h2]
  constructor
  · rintro ⟨hAx, hnn⟩
    have hsum_eq : ∑ i : S, (unichainOccupancyLPMatrix P *ᵥ x) i =
        (Fintype.card S : ℝ) * ∑ sa : S × A, x sa := by
      simp_rw [hmul, Finset.sum_add_distrib, Finset.sum_sub_distrib, Finset.sum_const,
        Finset.card_univ, nsmul_eq_mul]
      have hflow_sum : ∑ i : S, ∑ a : A, x (i, a) = ∑ sa : S × A, x sa :=
        (Fintype.sum_prod_type x).symm
      have hP_sum : ∑ i : S, ∑ j : S, ∑ a : A, P j a i * x (j, a) = ∑ sa : S × A, x sa := by
        rw [Finset.sum_comm]
        have hswap : ∑ j : S, ∑ i : S, ∑ a : A, P j a i * x (j, a) =
            ∑ j : S, ∑ a : A, (∑ i : S, P j a i) * x (j, a) := by
          refine Finset.sum_congr rfl fun j _ ↦ ?_
          rw [Finset.sum_comm]
          exact Finset.sum_congr rfl fun a _ ↦ (Finset.sum_mul _ _ _).symm
        rw [hswap]
        simp_rw [hP.sum_eq_one, one_mul, Fintype.sum_prod_type]
      linarith
    have h1_sum : ∑ i : S, (unichainOccupancyLPMatrix P *ᵥ x) i = (Fintype.card S : ℝ) := by
      simp [hAx]
    have hcard : (Fintype.card S : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr Fintype.card_ne_zero
    have htot : ∑ sa : S × A, x sa = 1 := by
      have : (Fintype.card S : ℝ) * ∑ sa : S × A, x sa = (Fintype.card S : ℝ) * 1 := by
        linarith
      exact mul_left_cancel₀ hcard this
    refine ⟨hnn, fun i ↦ ?_, htot⟩
    have hi := congrFun hAx i
    rw [hmul i, htot] at hi
    simp only [Pi.one_apply] at hi
    linarith
  · rintro ⟨hnn, hflow, htot⟩
    refine ⟨funext fun i ↦ ?_, hnn⟩
    rw [hmul i, hflow i, sub_self, zero_add, htot, Pi.one_apply]

end OccupancyLPMatrix

section PolicyOccupancy

variable {S A : Type*} [Fintype S] [DecidableEq S] [Fintype A]

/-- Stationary state-action occupancy measure `x^π(s, a) = π_stat(s) * π(s, a)` induced by a
unichain stationary policy `π`. -/
noncomputable def policyStateActionOccupancy {P : S → A → S → ℝ} {π : Matrix S A ℝ}
    (hPπ : (mdpPolicyTransitionMatrix P π).IsUnichain) (sa : S × A) : ℝ :=
  policyStationary hPπ sa.1 * π sa.1 sa.2

/-- Definitional equality for `ProbabilityTheory.policyStateActionOccupancy`. -/
lemma policyStateActionOccupancy_def {P : S → A → S → ℝ} {π : Matrix S A ℝ}
    (hPπ : (mdpPolicyTransitionMatrix P π).IsUnichain) :
    policyStateActionOccupancy hPπ = fun sa ↦ policyStationary hPπ sa.1 * π sa.1 sa.2 :=
  rfl

/-- Pointwise evaluation of `ProbabilityTheory.policyStateActionOccupancy`. -/
@[simp, grind =]
lemma policyStateActionOccupancy_apply {P : S → A → S → ℝ} {π : Matrix S A ℝ}
    (hPπ : (mdpPolicyTransitionMatrix P π).IsUnichain) (sa : S × A) :
    policyStateActionOccupancy hPπ sa = policyStationary hPπ sa.1 * π sa.1 sa.2 :=
  rfl

/-- Evaluation of `policyStateActionOccupancy` on a deterministic decision rule `d`. -/
lemma policyStateActionOccupancy_deterministic_apply [DecidableEq A] {P : S → A → S → ℝ}
    {d : S → A} (hPd : (mdpPolicyTransitionMatrix P (deterministicPolicyMatrix d)).IsUnichain)
    (s : S) (a : A) :
    policyStateActionOccupancy hPd (s, a) = if d s = a then policyStationary hPd s else 0 := by
  simp [deterministicPolicyMatrix_apply]

/-- Value of `policyStateActionOccupancy` at `(s, d s)` for a deterministic decision rule `d`. -/
lemma policyStateActionOccupancy_deterministic_self {P : S → A → S → ℝ} {d : S → A}
    (hPd : (mdpPolicyTransitionMatrix P (deterministicPolicyMatrix d)).IsUnichain) (s : S) :
    policyStateActionOccupancy hPd (s, d s) = policyStationary hPd s := by
  simp

/-- Vanishing of `policyStateActionOccupancy` off the graph of a deterministic rule `d`. -/
lemma policyStateActionOccupancy_deterministic_of_ne {P : S → A → S → ℝ} {d : S → A}
    (hPd : (mdpPolicyTransitionMatrix P (deterministicPolicyMatrix d)).IsUnichain) {s : S}
    {a : A} (h : d s ≠ a) :
    policyStateActionOccupancy hPd (s, a) = 0 := by
  simp [deterministicPolicyMatrix_apply_of_ne d h]

/-- Marginalizing `policyStateActionOccupancy hPπ` over actions recovers `policyStationary hPπ`. -/
theorem sum_policyStateActionOccupancy_action {P : S → A → S → ℝ} {π : Matrix S A ℝ}
    (hπ : IsStochasticMatrix π) (hPπ : (mdpPolicyTransitionMatrix P π).IsUnichain) (s : S) :
    ∑ a : A, policyStateActionOccupancy hPπ (s, a) = policyStationary hPπ s := by
  simp_rw [policyStateActionOccupancy_apply, ← Finset.mul_sum, hπ.row_sum s, mul_one]

/-- Total mass of `policyStateActionOccupancy hPπ` over `S × A` equals `1`. -/
theorem sum_policyStateActionOccupancy {P : S → A → S → ℝ} {π : Matrix S A ℝ}
    (hπ : IsStochasticMatrix π) (hPπ : (mdpPolicyTransitionMatrix P π).IsUnichain) :
    ∑ sa : S × A, policyStateActionOccupancy hPπ sa = 1 := by
  rw [Fintype.sum_prod_type]
  simp_rw [sum_policyStateActionOccupancy_action hπ hPπ]
  exact (isProbDist_policyStationary hPπ).sum_eq_one

/-- LP objective identity `c ⬝ᵥ x^π = g_π` for every unichain stationary policy `π`. -/
theorem dotProduct_policyStateActionOccupancy {P : S → A → S → ℝ} (c : S → A → ℝ)
    {π : Matrix S A ℝ} (hPπ : (mdpPolicyTransitionMatrix P π).IsUnichain) :
    Function.uncurry c ⬝ᵥ policyStateActionOccupancy hPπ = policyAverageCost c hPπ := by
  rw [dotProduct, Fintype.sum_prod_type, policyAverageCost_def]
  refine Finset.sum_congr rfl fun s _ ↦ ?_
  rw [mdpPolicyCost_apply, Finset.mul_sum]
  refine Finset.sum_congr rfl fun a _ ↦ ?_
  rw [Function.uncurry_apply_pair, policyStateActionOccupancy_apply]
  ring

/-- Every unichain stationary policy induces a primal-feasible occupancy vector for the augmented
occupancy LP. -/
theorem isPrimalFeasible_policyStateActionOccupancy {P : S → A → S → ℝ}
    (hP : IsMDPTransitionKernel P) {π : Matrix S A ℝ} (hπ : IsStochasticMatrix π)
    (hPπ : (mdpPolicyTransitionMatrix P π).IsUnichain) :
    LinearProgramming.IsPrimalFeasible (unichainOccupancyLPMatrix P) (1 : S → ℝ)
      (policyStateActionOccupancy hPπ) := by
  have : Nonempty S := hPπ.nonempty
  rw [isPrimalFeasible_unichainOccupancyLPMatrix_iff hP]
  refine ⟨fun sa ↦ mul_nonneg ((isProbDist_policyStationary hPπ).nonneg sa.1)
      (hπ.nonneg sa.1 sa.2), fun i ↦ ?_, sum_policyStateActionOccupancy hπ hPπ⟩
  rw [sum_policyStateActionOccupancy_action hπ hPπ i]
  have hstat := congrFun (isStationaryMeasure_policyStationary hPπ) i
  rw [Matrix.vecMul, dotProduct] at hstat
  rw [← hstat]
  refine Finset.sum_congr rfl fun j _ ↦ ?_
  rw [mdpPolicyTransitionMatrix_apply, Finset.mul_sum]
  exact Finset.sum_congr rfl fun a _ ↦ by rw [policyStateActionOccupancy_apply]; ring

/-- **Policy realization of primal-feasible occupancies:** in a unichain MDP, every primal-feasible
solution `x` to the augmented occupancy LP arises as `policyStateActionOccupancy` of a stationary
randomized policy `π`. -/
theorem exists_isStochasticMatrix_occupancy_eq_of_isPrimalFeasible [Nonempty A]
    {P : S → A → S → ℝ} (hU : IsUnichainMDP P) {x : S × A → ℝ}
    (hx : LinearProgramming.IsPrimalFeasible (unichainOccupancyLPMatrix P) 1 x) :
    ∃ (π : Matrix S A ℝ) (hπ : IsStochasticMatrix π),
      policyStateActionOccupancy (hU.isUnichain_stochastic hπ) = x := by
  classical
  have : Nonempty S := hU.nonempty_state
  obtain ⟨hx_nn, hx_flow, hx_sum⟩ :=
    (isPrimalFeasible_unichainOccupancyLPMatrix_iff hU.isMDPTransitionKernel x).mp hx
  let ρ : S → ℝ := fun s ↦ ∑ a : A, x (s, a)
  have hρ_prob : IsProbDist ρ := isProbDist_iff.mpr
    ⟨fun s ↦ Finset.sum_nonneg fun a _ ↦ hx_nn (s, a), by
      simpa [ρ, Fintype.sum_prod_type] using hx_sum⟩
  let π : Matrix S A ℝ := Matrix.of fun s a ↦
    if ρ s = 0 then (Fintype.card A : ℝ)⁻¹ else x (s, a) / ρ s
  have hπ : IsStochasticMatrix π := by
    rw [isStochasticMatrix_iff]
    refine ⟨fun s a ↦ ?_, fun s ↦ ?_⟩
    · dsimp only [π, Matrix.of_apply]
      split_ifs
      · positivity
      · exact div_nonneg (hx_nn (s, a)) (hρ_prob.nonneg s)
    · dsimp only [π, Matrix.of_apply]
      by_cases hs : ρ s = 0
      · simp [hs, Fintype.card_ne_zero]
      · simp only [hs, ↓reduceIte, ← Finset.sum_div]
        exact div_self hs
  have hρ_mul (s : S) (a : A) : ρ s * π s a = x (s, a) := by
    dsimp only [π, Matrix.of_apply]
    by_cases hs : ρ s = 0
    · have hzero : x (s, a) = 0 :=
        (Finset.sum_eq_zero_iff_of_nonneg fun b _ ↦ hx_nn (s, b)).mp hs a (Finset.mem_univ a)
      simp [hs, hzero]
    · simp only [hs, ↓reduceIte]
      exact mul_div_cancel₀ _ hs
  have hρ_stat : IsStationaryMeasure (mdpPolicyTransitionMatrix P π) ρ := by
    rw [isStationaryMeasure_iff]
    ext i
    rw [Matrix.vecMul, dotProduct]
    calc ∑ j : S, ρ j * mdpPolicyTransitionMatrix P π j i
        = ∑ j : S, ∑ a : A, P j a i * (ρ j * π j a) := by
          refine Finset.sum_congr rfl fun j _ ↦ ?_
          rw [mdpPolicyTransitionMatrix_apply, Finset.mul_sum]
          exact Finset.sum_congr rfl fun a _ ↦ by ring
      _ = ∑ j : S, ∑ a : A, P j a i * x (j, a) := by
          refine Finset.sum_congr rfl fun j _ ↦ Finset.sum_congr rfl fun a _ ↦ by rw [hρ_mul]
      _ = ∑ a : A, x (i, a) := (hx_flow i).symm
      _ = ρ i := rfl
  let hPπ := hU.isUnichain_stochastic hπ
  have hstat_eq : ρ = policyStationary hPπ := eq_policyStationary hPπ hρ_prob hρ_stat
  refine ⟨π, hπ, funext fun sa ↦ ?_⟩
  rw [policyStateActionOccupancy_apply, ← hstat_eq, hρ_mul]

end PolicyOccupancy

section PolicyCostLinearity

variable {S A : Type*} [Fintype A]

private lemma mdpPolicyCost_add (c₁ c₂ : S → A → ℝ) (π : Matrix S A ℝ) :
    mdpPolicyCost (c₁ + c₂) π = mdpPolicyCost c₁ π + mdpPolicyCost c₂ π := by
  ext s; simp [mdpPolicyCost_apply, add_mul, Finset.sum_add_distrib]

private lemma mdpPolicyCost_sub (c₁ c₂ : S → A → ℝ) (π : Matrix S A ℝ) :
    mdpPolicyCost (c₁ - c₂) π = mdpPolicyCost c₁ π - mdpPolicyCost c₂ π := by
  ext s; simp [mdpPolicyCost_apply, sub_mul, Finset.sum_sub_distrib]

private lemma mdpPolicyCost_smul (r : ℝ) (c : S → A → ℝ) (π : Matrix S A ℝ) :
    mdpPolicyCost (r • c) π = r • mdpPolicyCost c π := by
  ext s; simp [mdpPolicyCost_apply, Finset.mul_sum, mul_assoc]

end PolicyCostLinearity

section ShiftedPotentialAndReducedCost

variable {S A : Type*} [Fintype S] [DecidableEq S]

section Potential

variable [Fintype A]

/-- Shifted Poisson potential `v_π = (I - P^π + 1 1ᵀ)⁻¹ *ᵥ c_π` of a unichain stationary policy `π`,
whose coordinate sum equals `policyAverageCost c hPπ` and which serves as a dual LP variable. -/
noncomputable def unichainPotential {P : S → A → S → ℝ} (c : S → A → ℝ) {π : Matrix S A ℝ}
    (_hPπ : (mdpPolicyTransitionMatrix P π).IsUnichain) : S → ℝ :=
  (1 - mdpPolicyTransitionMatrix P π + Matrix.of fun _ _ : S ↦ (1 : ℝ))⁻¹ *ᵥ mdpPolicyCost c π

/-- Definitional equality for `ProbabilityTheory.unichainPotential`. -/
lemma unichainPotential_def {P : S → A → S → ℝ} (c : S → A → ℝ) {π : Matrix S A ℝ}
    (hPπ : (mdpPolicyTransitionMatrix P π).IsUnichain) :
    unichainPotential c hPπ =
      (1 - mdpPolicyTransitionMatrix P π + Matrix.of fun _ _ : S ↦ (1 : ℝ))⁻¹ *ᵥ
        mdpPolicyCost c π :=
  rfl

/-- Pointwise evaluation of `ProbabilityTheory.unichainPotential`. -/
@[simp, grind =]
lemma unichainPotential_apply {P : S → A → S → ℝ} (c : S → A → ℝ) {π : Matrix S A ℝ}
    (hPπ : (mdpPolicyTransitionMatrix P π).IsUnichain) (s : S) :
    unichainPotential c hPπ s =
      ((1 - mdpPolicyTransitionMatrix P π + Matrix.of fun _ _ : S ↦ (1 : ℝ))⁻¹ *ᵥ
        mdpPolicyCost c π) s :=
  rfl

/-- Additivity of `unichainPotential` in the cost function `c`. -/
theorem unichainPotential_add {P : S → A → S → ℝ} (c₁ c₂ : S → A → ℝ) {π : Matrix S A ℝ}
    (hPπ : (mdpPolicyTransitionMatrix P π).IsUnichain) :
    unichainPotential (c₁ + c₂) hPπ = unichainPotential c₁ hPπ + unichainPotential c₂ hPπ := by
  rw [unichainPotential_def, mdpPolicyCost_add, Matrix.mulVec_add]; rfl

/-- Subtraction compatibility of `unichainPotential` in the cost function `c`. -/
theorem unichainPotential_sub {P : S → A → S → ℝ} (c₁ c₂ : S → A → ℝ) {π : Matrix S A ℝ}
    (hPπ : (mdpPolicyTransitionMatrix P π).IsUnichain) :
    unichainPotential (c₁ - c₂) hPπ = unichainPotential c₁ hPπ - unichainPotential c₂ hPπ := by
  rw [unichainPotential_def, mdpPolicyCost_sub, Matrix.mulVec_sub]; rfl

/-- Scalar homogeneity of `unichainPotential` in the cost function `c`. -/
theorem unichainPotential_smul {P : S → A → S → ℝ} (r : ℝ) (c : S → A → ℝ) {π : Matrix S A ℝ}
    (hPπ : (mdpPolicyTransitionMatrix P π).IsUnichain) :
    unichainPotential (r • c) hPπ = r • unichainPotential c hPπ := by
  rw [unichainPotential_def, mdpPolicyCost_smul, Matrix.mulVec_smul]; rfl

/-- The coordinate sum of `unichainPotential c hPπ` equals `policyAverageCost c hPπ`. -/
theorem sum_unichainPotential {P : S → A → S → ℝ} (c : S → A → ℝ) {π : Matrix S A ℝ}
    (hPπ : (mdpPolicyTransitionMatrix P π).IsUnichain) :
    ∑ s : S, unichainPotential c hPπ s = policyAverageCost c hPπ := by
  rw [unichainPotential_def, hPπ.sum_one_sub_add_ones_inv_mulVec, ← policyStationary_def hPπ,
    ← policyAverageCost_eq_dotProduct]

/-- Dual objective identity `(1 : S → ℝ) ⬝ᵥ unichainPotential c hPπ = policyAverageCost c hPπ`. -/
theorem dotProduct_one_unichainPotential {P : S → A → S → ℝ} (c : S → A → ℝ) {π : Matrix S A ℝ}
    (hPπ : (mdpPolicyTransitionMatrix P π).IsUnichain) :
    (1 : S → ℝ) ⬝ᵥ unichainPotential c hPπ = policyAverageCost c hPπ := by
  simpa [dotProduct] using sum_unichainPotential c hPπ

/-- Matrix-vector Poisson identity `(1 - P^π) *ᵥ v_π = c_π - g_π • 1` for `unichainPotential`. -/
theorem unichainPotential_poisson {P : S → A → S → ℝ} (c : S → A → ℝ) {π : Matrix S A ℝ}
    (hPπ : (mdpPolicyTransitionMatrix P π).IsUnichain) :
    (1 - mdpPolicyTransitionMatrix P π) *ᵥ unichainPotential c hPπ =
      mdpPolicyCost c π - (policyAverageCost c hPπ) • (1 : S → ℝ) :=
  one_sub_mulVec_one_sub_add_ones_inv_eq_sub_policyAverageCost c hPπ

/-- `(policyAverageCost c hPπ, unichainPotential c hPπ)` satisfies `IsPolicyPoisson`. -/
theorem isPolicyPoisson_unichainPotential {P : S → A → S → ℝ} (c : S → A → ℝ) {π : Matrix S A ℝ}
    (hPπ : (mdpPolicyTransitionMatrix P π).IsUnichain) :
    IsPolicyPoisson P c π (policyAverageCost c hPπ) (unichainPotential c hPπ) :=
  (isPolicyPoisson_iff_one_sub_mulVec P c π _ _).mpr (unichainPotential_poisson c hPπ)

/-- Canonical bias representation `h_π = v_π - (π_stat ⬝ᵥ v_π) • 1`. -/
theorem policyBias_eq_unichainPotential_sub_const {P : S → A → S → ℝ} (c : S → A → ℝ)
    {π : Matrix S A ℝ} (hPπ : (mdpPolicyTransitionMatrix P π).IsUnichain) :
    policyBias c hPπ =
      unichainPotential c hPπ - (policyStationary hPπ ⬝ᵥ unichainPotential c hPπ) • (1 : S → ℝ) :=
  (policyBias_eq_one_sub_add_ones_inv_sub_const c hPπ).1

end Potential

/-- Explicit evaluation of `((unichainOccupancyLPMatrix P)ᵀ *ᵥ g) (s, a)` for any dual vector
`g : S → ℝ`. -/
theorem transpose_unichainOccupancyLPMatrix_mulVec {P : S → A → S → ℝ} (g : S → ℝ) (sa : S × A) :
    ((unichainOccupancyLPMatrix P)ᵀ *ᵥ g) sa =
      g sa.1 + ∑ s' : S, g s' - ∑ s' : S, P sa.1 sa.2 s' * g s' := by
  rw [Matrix.mulVec, dotProduct]
  have hterm (i : S) : (unichainOccupancyLPMatrix P)ᵀ sa i * g i =
      (if i = sa.1 then g i else 0) - P sa.1 sa.2 i * g i + g i := by
    rw [Matrix.transpose_apply, unichainOccupancyLPMatrix_apply]
    split_ifs <;> ring
  simp_rw [hterm, Finset.sum_add_distrib, Finset.sum_sub_distrib]
  simp [Finset.sum_ite_eq']
  ring

/-- Explicit evaluation of the LP dual slack
`LinearProgramming.dualSlack (unichainOccupancyLPMatrix P) (Function.uncurry c) g sa`. -/
theorem dualSlack_unichainOccupancyLPMatrix {P : S → A → S → ℝ} (c : S → A → ℝ) (g : S → ℝ)
    (sa : S × A) :
    LinearProgramming.dualSlack (unichainOccupancyLPMatrix P) (Function.uncurry c) g sa =
      c sa.1 sa.2 + ∑ s' : S, P sa.1 sa.2 s' * g s' - (g sa.1 + ∑ s' : S, g s') := by
  rw [LinearProgramming.dualSlack_apply, Function.uncurry_apply_pair,
    transpose_unichainOccupancyLPMatrix_mulVec]
  ring

/-- Signed reduced-cost advantage vector `(Aᵀ *ᵥ g) - c` for the unichain occupancy LP. -/
def unichainReducedCost (P : S → A → S → ℝ) (c : S → A → ℝ) (g : S → ℝ) : S × A → ℝ :=
  (unichainOccupancyLPMatrix P)ᵀ *ᵥ g - Function.uncurry c

/-- Definitional equality for `ProbabilityTheory.unichainReducedCost`. -/
lemma unichainReducedCost_def (P : S → A → S → ℝ) (c : S → A → ℝ) (g : S → ℝ) :
    unichainReducedCost P c g = (unichainOccupancyLPMatrix P)ᵀ *ᵥ g - Function.uncurry c := rfl

/-- Pointwise evaluation of `ProbabilityTheory.unichainReducedCost`. -/
@[simp, grind =]
lemma unichainReducedCost_apply (P : S → A → S → ℝ) (c : S → A → ℝ) (g : S → ℝ) (sa : S × A) :
    unichainReducedCost P c g sa = ((unichainOccupancyLPMatrix P)ᵀ *ᵥ g) sa - c sa.1 sa.2 := rfl

/-- Reduced cost is the negation of `LinearProgramming.dualSlack`. -/
theorem unichainReducedCost_eq_neg_dualSlack (P : S → A → S → ℝ) (c : S → A → ℝ) (g : S → ℝ) :
    unichainReducedCost P c g =
      -LinearProgramming.dualSlack (unichainOccupancyLPMatrix P) (Function.uncurry c) g := by
  ext sa
  rw [Pi.neg_apply, LinearProgramming.dualSlack_apply, Function.uncurry_apply_pair,
    unichainReducedCost_apply, neg_sub]

/-- Explicit potential expansion of `unichainReducedCost P c g sa`. -/
theorem unichainReducedCost_eq (P : S → A → S → ℝ) (c : S → A → ℝ) (g : S → ℝ) (sa : S × A) :
    unichainReducedCost P c g sa =
      g sa.1 + ∑ s' : S, g s' - ∑ s' : S, P sa.1 sa.2 s' * g s' - c sa.1 sa.2 := by
  rw [unichainReducedCost_apply, transpose_unichainOccupancyLPMatrix_mulVec]

/-- Dual feasibility `IsDualFeasible A c g` is equivalent to nonpositivity of
`unichainReducedCost P c g`. -/
theorem isDualFeasible_iff_unichainReducedCost_nonpos (P : S → A → S → ℝ) (c : S → A → ℝ)
    (g : S → ℝ) :
    LinearProgramming.IsDualFeasible (unichainOccupancyLPMatrix P) (Function.uncurry c) g ↔
      ∀ sa, unichainReducedCost P c g sa ≤ 0 := by
  rw [LinearProgramming.isDualFeasible_iff]
  refine forall_congr' fun sa ↦ ?_
  rw [unichainReducedCost_apply, Function.uncurry_apply_pair, sub_nonpos]

/-- Joint additivity of `unichainReducedCost` in `(c, g)`. -/
theorem unichainReducedCost_add (P : S → A → S → ℝ) (c₁ c₂ : S → A → ℝ) (g₁ g₂ : S → ℝ) :
    unichainReducedCost P (c₁ + c₂) (g₁ + g₂) =
      unichainReducedCost P c₁ g₁ + unichainReducedCost P c₂ g₂ := by
  ext sa
  simp only [unichainReducedCost_apply, Matrix.mulVec_add, Pi.add_apply]
  ring

/-- Joint subtraction compatibility of `unichainReducedCost` in `(c, g)`. -/
theorem unichainReducedCost_sub (P : S → A → S → ℝ) (c₁ c₂ : S → A → ℝ) (g₁ g₂ : S → ℝ) :
    unichainReducedCost P (c₁ - c₂) (g₁ - g₂) =
      unichainReducedCost P c₁ g₁ - unichainReducedCost P c₂ g₂ := by
  ext sa
  simp only [unichainReducedCost_apply, Matrix.mulVec_sub, Pi.sub_apply]
  ring

/-- Joint scalar homogeneity of `unichainReducedCost` in `(c, g)`. -/
theorem unichainReducedCost_smul (P : S → A → S → ℝ) (r : ℝ) (c : S → A → ℝ) (g : S → ℝ) :
    unichainReducedCost P (r • c) (r • g) = r • unichainReducedCost P c g := by
  ext sa
  simp only [unichainReducedCost_apply, Matrix.mulVec_smul, Pi.smul_apply, smul_eq_mul]
  ring

/-- Joint linearity of `unichainReducedCost` under `(c₁ + y • c₂, g₁ + y • g₂)`. -/
theorem unichainReducedCost_linear (P : S → A → S → ℝ) (y : ℝ) (c₁ c₂ : S → A → ℝ)
    (g₁ g₂ : S → ℝ) :
    unichainReducedCost P (c₁ + y • c₂) (g₁ + y • g₂) =
      unichainReducedCost P c₁ g₁ + y • unichainReducedCost P c₂ g₂ := by
  rw [unichainReducedCost_add, unichainReducedCost_smul]

section DeterministicSlack

variable [Fintype A]

/-- For any unichain deterministic rule `d`, the LP dual slack of `unichainPotential c hPd`
vanishes along `(i, d i)`. -/
theorem dualSlack_unichainPotential_self {P : S → A → S → ℝ} (c : S → A → ℝ) {d : S → A}
    (hPd : (mdpPolicyTransitionMatrix P (deterministicPolicyMatrix d)).IsUnichain) (i : S) :
    LinearProgramming.dualSlack (unichainOccupancyLPMatrix P) (Function.uncurry c)
      (unichainPotential c hPd) (i, d i) = 0 := by
  rw [dualSlack_unichainOccupancyLPMatrix, sum_unichainPotential]
  have hPoiss := isPolicyPoisson_unichainPotential c hPd i
  rw [mdpPolicyCost_deterministicPolicyMatrix] at hPoiss
  have hP : (mdpPolicyTransitionMatrix P (deterministicPolicyMatrix d) *ᵥ
      unichainPotential c hPd) i = ∑ s' : S, P i (d i) s' * unichainPotential c hPd s' := by
    simp_rw [Matrix.mulVec, dotProduct, mdpPolicyTransitionMatrix_deterministicPolicyMatrix]
  rw [hP] at hPoiss
  linarith

/-- For any unichain deterministic rule `d`, the reduced cost `unichainReducedCost` of
`unichainPotential c hPd` vanishes along `(i, d i)`. -/
theorem unichainReducedCost_unichainPotential_self {P : S → A → S → ℝ} (c : S → A → ℝ) {d : S → A}
    (hPd : (mdpPolicyTransitionMatrix P (deterministicPolicyMatrix d)).IsUnichain) (i : S) :
    unichainReducedCost P c (unichainPotential c hPd) (i, d i) = 0 := by
  rw [unichainReducedCost_eq_neg_dualSlack, Pi.neg_apply, dualSlack_unichainPotential_self,
    neg_zero]

/-- **Complementary slackness** between the deterministic policy occupancy
`policyStateActionOccupancy hPd` and the dual potential `unichainPotential c hPd`. -/
theorem complementary_slackness_unichainPotential {P : S → A → S → ℝ} (c : S → A → ℝ)
    {d : S → A} (hPd : (mdpPolicyTransitionMatrix P (deterministicPolicyMatrix d)).IsUnichain)
    (sa : S × A) :
    LinearProgramming.dualSlack (unichainOccupancyLPMatrix P) (Function.uncurry c)
      (unichainPotential c hPd) sa * policyStateActionOccupancy hPd sa = 0 := by
  rcases eq_or_ne (d sa.1) sa.2 with hda | hda
  · have hpair : sa = (sa.1, d sa.1) := Prod.ext rfl hda.symm
    rw [hpair, dualSlack_unichainPotential_self c hPd sa.1, zero_mul]
  · rw [policyStateActionOccupancy_deterministic_of_ne hPd hda, mul_zero]

/-- Dual feasibility of `unichainPotential c hPd` is equivalent to the actionwise ACOE inequality
against `(policyAverageCost c hPd, unichainPotential c hPd)`. -/
theorem isDualFeasible_unichainPotential_iff {P : S → A → S → ℝ} (c : S → A → ℝ) {d : S → A}
    (hPd : (mdpPolicyTransitionMatrix P (deterministicPolicyMatrix d)).IsUnichain) :
    LinearProgramming.IsDualFeasible (unichainOccupancyLPMatrix P) (Function.uncurry c)
        (unichainPotential c hPd) ↔
      ∀ s a, policyAverageCost c hPd + unichainPotential c hPd s ≤
        c s a + ∑ s' : S, P s a s' * unichainPotential c hPd s' := by
  rw [isDualFeasible_iff_unichainReducedCost_nonpos, Prod.forall]
  refine forall₂_congr fun s a ↦ ?_
  rw [unichainReducedCost_eq, sum_unichainPotential]
  exact ⟨fun h ↦ by linarith, fun h ↦ by linarith⟩

/-- On a nonempty action space, dual feasibility of `unichainPotential c hPd` is equivalent to
`(policyAverageCost c hPd, unichainPotential c hPd)` solving `IsAvgBellmanSol`. -/
theorem isDualFeasible_unichainPotential_iff_isAvgBellmanSol [Nonempty A] {P : S → A → S → ℝ}
    (c : S → A → ℝ) {d : S → A}
    (hPd : (mdpPolicyTransitionMatrix P (deterministicPolicyMatrix d)).IsUnichain) :
    LinearProgramming.IsDualFeasible (unichainOccupancyLPMatrix P) (Function.uncurry c)
        (unichainPotential c hPd) ↔
      IsAvgBellmanSol P c (policyAverageCost c hPd) (unichainPotential c hPd) := by
  rw [isDualFeasible_unichainPotential_iff, isAvgBellmanSol_iff]
  refine ⟨fun h s ↦ le_antisymm (Finset.le_inf' _ _ fun a _ ↦ h s a) ?_,
    fun h s a ↦ (h s).symm ▸ Finset.inf'_le _ (Finset.mem_univ a)⟩
  have hPoiss := isPolicyPoisson_unichainPotential c hPd s
  rw [mdpPolicyCost_deterministicPolicyMatrix] at hPoiss
  have hP : (mdpPolicyTransitionMatrix P (deterministicPolicyMatrix d) *ᵥ
      unichainPotential c hPd) s = ∑ s' : S, P s (d s) s' * unichainPotential c hPd s' := by
    simp_rw [Matrix.mulVec, dotProduct, mdpPolicyTransitionMatrix_deterministicPolicyMatrix]
  rw [hP] at hPoiss
  rw [hPoiss]
  exact Finset.inf'_le (fun a ↦ c s a + ∑ s' : S, P s a s' * unichainPotential c hPd s')
    (Finset.mem_univ (d s))

end DeterministicSlack

end ShiftedPotentialAndReducedCost

section StrongLPDuality

variable {S A : Type*} [Fintype S] [DecidableEq S] [Fintype A]

/-- Any deterministic unichain policy `d` whose shifted potential `unichainPotential c hPd` is dual
feasible induces a primal-optimal occupancy `policyStateActionOccupancy hPd`. -/
theorem isPrimalOptimal_policyStateActionOccupancy_of_isDualFeasible {P : S → A → S → ℝ}
    (hP : IsMDPTransitionKernel P) (c : S → A → ℝ) {d : S → A}
    (hPd : (mdpPolicyTransitionMatrix P (deterministicPolicyMatrix d)).IsUnichain)
    (hd : LinearProgramming.IsDualFeasible (unichainOccupancyLPMatrix P) (Function.uncurry c)
      (unichainPotential c hPd)) :
    LinearProgramming.IsPrimalOptimal (unichainOccupancyLPMatrix P) (1 : S → ℝ)
      (Function.uncurry c) (policyStateActionOccupancy hPd) :=
  LinearProgramming.isPrimalOptimal_of_complementary_slackness
    (isPrimalFeasible_policyStateActionOccupancy hP (isStochasticMatrix_deterministicPolicyMatrix d)
      hPd)
    hd (complementary_slackness_unichainPotential c hPd)

/-- Any deterministic unichain policy `d` whose shifted potential `unichainPotential c hPd` is dual
feasible makes `unichainPotential c hPd` dual optimal. -/
theorem isDualOptimal_unichainPotential_of_isDualFeasible {P : S → A → S → ℝ}
    (hP : IsMDPTransitionKernel P) (c : S → A → ℝ) {d : S → A}
    (hPd : (mdpPolicyTransitionMatrix P (deterministicPolicyMatrix d)).IsUnichain)
    (hd : LinearProgramming.IsDualFeasible (unichainOccupancyLPMatrix P) (Function.uncurry c)
      (unichainPotential c hPd)) :
    LinearProgramming.IsDualOptimal (unichainOccupancyLPMatrix P) (1 : S → ℝ)
      (Function.uncurry c) (unichainPotential c hPd) :=
  LinearProgramming.isDualOptimal_of_complementary_slackness
    (isPrimalFeasible_policyStateActionOccupancy hP (isStochasticMatrix_deterministicPolicyMatrix d)
      hPd)
    hd (complementary_slackness_unichainPotential c hPd)

/-- If the shifted potential `unichainPotential c hPd` of a deterministic policy `d` is dual
feasible, then `d` attains `optimalAverageCost hU c`. -/
theorem policyAverageCost_eq_optimalAverageCost_of_isDualFeasible_unichainPotential [Nonempty A]
    {P : S → A → S → ℝ} (hU : IsUnichainMDP P) (c : S → A → ℝ) {d : S → A}
    (hd : LinearProgramming.IsDualFeasible (unichainOccupancyLPMatrix P) (Function.uncurry c)
      (unichainPotential c (hU.isUnichain_deterministic d))) :
    policyAverageCost c (hU.isUnichain_deterministic d) = optimalAverageCost hU c :=
  eq_optimalAverageCost_of_isAvgBellmanSol hU
    ((isDualFeasible_unichainPotential_iff_isAvgBellmanSol c
      (hU.isUnichain_deterministic d)).mp hd)

/-- The shifted potential of the ACOE greedy rule `optimalAvgGreedyRule hU c` is dual feasible for
the unichain occupancy LP. -/
theorem isDualFeasible_unichainPotential_optimalAvgGreedyRule [Nonempty A] {P : S → A → S → ℝ}
    (hU : IsUnichainMDP P) (c : S → A → ℝ) :
    LinearProgramming.IsDualFeasible (unichainOccupancyLPMatrix P) (Function.uncurry c)
      (unichainPotential c (hU.isUnichain_deterministic (optimalAvgGreedyRule hU c))) := by
  let dstar := optimalAvgGreedyRule hU c
  let hPdstar := hU.isUnichain_deterministic dstar
  obtain ⟨hg_eq, α, hα⟩ := sub_eq_const_of_isPolicyPoisson hPdstar
    (isPolicyPoisson_unichainPotential c hPdstar)
    (isPolicyPoisson_avgGreedyRule_of_isAvgBellmanSol (isAvgBellmanSol_optimalAverageCost hU c))
  rw [isDualFeasible_unichainPotential_iff]
  intro s a
  have hle := (isAvgBellmanSol_optimalAverageCost hU c).le_action s a
  have hpot (u : S) : unichainPotential c hPdstar u = optimalAverageBias hU c u + α := by
    linarith [hα u]
  have hsum : ∑ s' : S, P s a s' * unichainPotential c hPdstar s' =
      (∑ s' : S, P s a s' * optimalAverageBias hU c s') + α := by
    simp_rw [hpot, mul_add, Finset.sum_add_distrib, ← Finset.sum_mul,
      hU.isMDPTransitionKernel.sum_eq_one s a, one_mul]
  rw [hg_eq, hpot s, hsum]
  linarith

/-- **Strong occupancy LP duality for finite unichain MDPs:** the ACOE greedy deterministic rule
`d* = optimalAvgGreedyRule hU c` simultaneously produces a primal-optimal occupancy `x^{d*}` and a
dual-optimal potential `v^{d*}`, with zero duality gap `c ⬝ᵥ x^{d*} = 1 ⬝ᵥ v^{d*} = g*`. -/
theorem unichain_occupancy_strong_lp_duality [Nonempty A] {P : S → A → S → ℝ}
    (hU : IsUnichainMDP P) (c : S → A → ℝ) :
    let dstar := optimalAvgGreedyRule hU c
    let hPdstar := hU.isUnichain_deterministic dstar
    LinearProgramming.IsPrimalOptimal (unichainOccupancyLPMatrix P) (1 : S → ℝ)
        (Function.uncurry c) (policyStateActionOccupancy hPdstar) ∧
      LinearProgramming.IsDualOptimal (unichainOccupancyLPMatrix P) (1 : S → ℝ)
        (Function.uncurry c) (unichainPotential c hPdstar) ∧
      Function.uncurry c ⬝ᵥ policyStateActionOccupancy hPdstar = optimalAverageCost hU c ∧
      (1 : S → ℝ) ⬝ᵥ unichainPotential c hPdstar = optimalAverageCost hU c := by
  dsimp only
  let dstar := optimalAvgGreedyRule hU c
  let hPdstar := hU.isUnichain_deterministic dstar
  have hdual := isDualFeasible_unichainPotential_optimalAvgGreedyRule hU c
  have hcost := policyAverageCost_optimalAvgGreedyRule hU c
  refine ⟨isPrimalOptimal_policyStateActionOccupancy_of_isDualFeasible hU.isMDPTransitionKernel c
      hPdstar hdual,
    isDualOptimal_unichainPotential_of_isDualFeasible hU.isMDPTransitionKernel c hPdstar hdual,
    ?_, ?_⟩
  · rw [dotProduct_policyStateActionOccupancy, hcost]
  · rw [dotProduct_one_unichainPotential, hcost]

/-- `optimalAverageCost hU c` is the minimum of `c ⬝ᵥ x` over all primal-feasible occupancy vectors
for the augmented LP `unichainOccupancyLPMatrix P *ᵥ x = 1, x ≥ 0`. -/
theorem isLeast_dotProduct_unichainOccupancyLP [Nonempty A] {P : S → A → S → ℝ}
    (hU : IsUnichainMDP P) (c : S → A → ℝ) :
    IsLeast
      ((fun x : S × A → ℝ ↦ Function.uncurry c ⬝ᵥ x) ''
        {x : S × A → ℝ |
          LinearProgramming.IsPrimalFeasible (unichainOccupancyLPMatrix P) (1 : S → ℝ) x})
      (optimalAverageCost hU c) := by
  obtain ⟨hPrim, _, hObj, _⟩ := unichain_occupancy_strong_lp_duality hU c
  refine ⟨⟨_, hPrim.isPrimalFeasible, hObj⟩, ?_⟩
  rintro _ ⟨x, hx, rfl⟩
  exact hObj ▸ hPrim.le_dotProduct hx

/-- `optimalAverageCost hU c` is the maximum of `(1 : S → ℝ) ⬝ᵥ g` over all dual-feasible vectors
for the augmented occupancy LP. -/
theorem isGreatest_dotProduct_unichainOccupancyDualLP [Nonempty A] {P : S → A → S → ℝ}
    (hU : IsUnichainMDP P) (c : S → A → ℝ) :
    IsGreatest
      ((fun g : S → ℝ ↦ (1 : S → ℝ) ⬝ᵥ g) ''
        {g : S → ℝ |
          LinearProgramming.IsDualFeasible (unichainOccupancyLPMatrix P) (Function.uncurry c) g})
      (optimalAverageCost hU c) := by
  obtain ⟨_, hDual, _, hObj⟩ := unichain_occupancy_strong_lp_duality hU c
  refine ⟨⟨_, hDual.isDualFeasible, hObj⟩, ?_⟩
  rintro _ ⟨g, hg, rfl⟩
  exact hObj ▸ hDual.dotProduct_le hg

end StrongLPDuality

/-! ### Part 3: Concrete `[Nontrivial]` `Fin 2 × Bool` LP Witnesses -/

section Witnesses

private lemma unichainPotential_absorbent_eq (d : Fin 2 → Bool) (v0 : Fin 2 → ℝ)
    (hv0 : (1 - mdpPolicyTransitionMatrix absorbentUnichainMDP (deterministicPolicyMatrix d) +
        Matrix.of fun _ _ : Fin 2 ↦ (1 : ℝ)) *ᵥ v0 =
      mdpPolicyCost absorbentCost (deterministicPolicyMatrix d)) :
    let hU := isUnichainMDP_absorbentUnichainMDP.2.2
    unichainPotential absorbentCost (hU.isUnichain_deterministic d) = v0 := by
  dsimp only
  let hU := isUnichainMDP_absorbentUnichainMDP.2.2
  let hPd := hU.isUnichain_deterministic d
  let B := 1 - mdpPolicyTransitionMatrix absorbentUnichainMDP (deterministicPolicyMatrix d) +
    Matrix.of fun _ _ : Fin 2 ↦ (1 : ℝ)
  calc unichainPotential absorbentCost hPd
      = B⁻¹ *ᵥ (B *ᵥ v0) := by rw [unichainPotential_def, hv0]
    _ = (B⁻¹ * B) *ᵥ v0 := Matrix.mulVec_mulVec _ _ _
    _ = v0 := by rw [hPd.inv_mul_one_sub_add_ones, Matrix.one_mulVec]

private lemma unichainPotential_absorbent_true :
    let hU := isUnichainMDP_absorbentUnichainMDP.2.2
    let d : Fin 2 → Bool := fun _ ↦ true
    unichainPotential absorbentCost (hU.isUnichain_deterministic d) =
      fun s : Fin 2 ↦ if s = 0 then (5 / 2 : ℝ) else -3 / 2 := by
  refine unichainPotential_absorbent_eq (fun _ ↦ true)
    (fun s : Fin 2 ↦ if s = 0 then (5 / 2 : ℝ) else -3 / 2) ?_
  ext s
  fin_cases s <;> norm_num [Matrix.mulVec, dotProduct, Fin.sum_univ_two,
    mdpPolicyTransitionMatrix_deterministicPolicyMatrix, mdpPolicyCost_deterministicPolicyMatrix,
    absorbentUnichainMDP_apply, absorbentCost_apply]

private lemma unichainPotential_absorbent_false :
    let hU := isUnichainMDP_absorbentUnichainMDP.2.2
    let d : Fin 2 → Bool := fun _ ↦ false
    unichainPotential absorbentCost (hU.isUnichain_deterministic d) =
      fun s : Fin 2 ↦ if s = 0 then (9 : ℝ) else -7 := by
  refine unichainPotential_absorbent_eq (fun _ ↦ false)
    (fun s : Fin 2 ↦ if s = 0 then (9 : ℝ) else -7) ?_
  ext s
  fin_cases s <;> norm_num [Matrix.mulVec, dotProduct, Fin.sum_univ_two,
    mdpPolicyTransitionMatrix_deterministicPolicyMatrix, mdpPolicyCost_deterministicPolicyMatrix,
    absorbentUnichainMDP_apply, absorbentCost_apply]

/-- Positive `[Nontrivial]` LP optimality witness on `Fin 2 × Bool` using `absorbentUnichainMDP`
and `absorbentCost`: `d ≡ true` induces a dual-feasible potential `v = (5/2, -3/2)` with
`∑ s, v s = 1`, certifying primal optimality of `policyStateActionOccupancy hPd` and dual optimality
of `unichainPotential absorbentCost hPd`. -/
theorem absorbentUnichainMDP_lp_optimal_witness :
    let hU := isUnichainMDP_absorbentUnichainMDP.2.2
    let d : Fin 2 → Bool := fun _ ↦ true
    let hPd := hU.isUnichain_deterministic d
    Nontrivial (Fin 2) ∧ Nontrivial Bool ∧
      LinearProgramming.IsDualFeasible (unichainOccupancyLPMatrix absorbentUnichainMDP)
        (Function.uncurry absorbentCost) (unichainPotential absorbentCost hPd) ∧
      LinearProgramming.IsPrimalOptimal (unichainOccupancyLPMatrix absorbentUnichainMDP)
        (1 : Fin 2 → ℝ) (Function.uncurry absorbentCost)
        (policyStateActionOccupancy hPd) ∧
      LinearProgramming.IsDualOptimal (unichainOccupancyLPMatrix absorbentUnichainMDP)
        (1 : Fin 2 → ℝ) (Function.uncurry absorbentCost) (unichainPotential absorbentCost hPd) ∧
      ∑ s : Fin 2, unichainPotential absorbentCost hPd s = 1 := by
  dsimp only
  let hU := isUnichainMDP_absorbentUnichainMDP.2.2
  let d : Fin 2 → Bool := fun _ ↦ true
  let hPd := hU.isUnichain_deterministic d
  have hdual :
      LinearProgramming.IsDualFeasible (unichainOccupancyLPMatrix absorbentUnichainMDP)
        (Function.uncurry absorbentCost) (unichainPotential absorbentCost hPd) := by
    rw [isDualFeasible_iff_unichainReducedCost_nonpos]
    rintro ⟨s, a⟩
    rw [unichainReducedCost_eq, unichainPotential_absorbent_true]
    fin_cases s <;> cases a <;>
      norm_num [Fin.sum_univ_two, absorbentUnichainMDP_apply, absorbentCost_apply]
  have hsum : ∑ s : Fin 2, unichainPotential absorbentCost hPd s = 1 := by
    rw [unichainPotential_absorbent_true]
    norm_num [Fin.sum_univ_two]
  exact ⟨inferInstance, inferInstance, hdual,
    isPrimalOptimal_policyStateActionOccupancy_of_isDualFeasible hU.isMDPTransitionKernel
      absorbentCost hPd hdual,
    isDualOptimal_unichainPotential_of_isDualFeasible hU.isMDPTransitionKernel absorbentCost hPd
      hdual,
    hsum⟩

/-- Negative `[Nontrivial]` LP feasibility witness on `Fin 2 × Bool`: the suboptimal policy
`d ≡ false` in `absorbentUnichainMDP` has explicit reduced cost `1 > 0` at `(1, true)` and hence
fails `IsDualFeasible`. -/
theorem absorbentUnichainMDP_lp_suboptimal_witness :
    let hU := isUnichainMDP_absorbentUnichainMDP.2.2
    let d : Fin 2 → Bool := fun _ ↦ false
    let hPd := hU.isUnichain_deterministic d
    Nontrivial (Fin 2) ∧ Nontrivial Bool ∧
      unichainReducedCost absorbentUnichainMDP absorbentCost (unichainPotential absorbentCost hPd)
        (1, true) = 1 ∧
      ¬ LinearProgramming.IsDualFeasible (unichainOccupancyLPMatrix absorbentUnichainMDP)
        (Function.uncurry absorbentCost) (unichainPotential absorbentCost hPd) := by
  dsimp only
  let hU := isUnichainMDP_absorbentUnichainMDP.2.2
  let d : Fin 2 → Bool := fun _ ↦ false
  let hPd := hU.isUnichain_deterministic d
  have hrc : unichainReducedCost absorbentUnichainMDP absorbentCost
      (unichainPotential absorbentCost hPd) (1, true) = 1 := by
    rw [unichainReducedCost_eq, unichainPotential_absorbent_false]
    norm_num [Fin.sum_univ_two, absorbentUnichainMDP_apply, absorbentCost_apply]
  have hnot : ¬ LinearProgramming.IsDualFeasible (unichainOccupancyLPMatrix absorbentUnichainMDP)
      (Function.uncurry absorbentCost) (unichainPotential absorbentCost hPd) := by
    rw [isDualFeasible_iff_unichainReducedCost_nonpos]
    intro hle
    linarith [hle (1, true)]
  exact ⟨inferInstance, inferInstance, hrc, hnot⟩

end Witnesses

end ProbabilityTheory
