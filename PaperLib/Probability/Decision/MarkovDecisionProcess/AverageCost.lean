module

public import Mathlib.Algebra.Order.Archimedean.Real.Basic
public import Mathlib.Analysis.Convex.Function

import Mathlib.Algebra.Order.Group.CompleteLattice
import Mathlib.Analysis.Convex.Jensen
import Mathlib.Tactic.Positivity

/-!
# Continuous-Time Uniformization, Average-Cost MDPs, and Concave Resource Allocation

Foundations for finite-state continuous-time Markov chain (CTMC) uniformization, average-cost
Markov decision processes (MDPs), pinned relative value iteration, and concave resource allocation
on canonical `Mathlib` types (`Fintype`, `Finset`, `ConcaveOn`, `ℝ`).

## Main declarations

- `IsNonnegOffDiag`, `outgoingRate`, `maxOutgoingRate`, `IsUniformizationBound`,
  `uniformizedMatrix`, `IsRowStochasticKernel`, `isRowStochasticKernel_uniformizedMatrix`:
  finite-state CTMC rate kernels and uniformized transition matrices.
- `IsProbWeight`, `IsDTMCStationary`, `IsCTMCGlobalBalance`,
  `isDTMCStationary_uniformizedMatrix_iff_isCTMCGlobalBalance`, `stationaryAverageCost`,
  `IsOptimalCostPolicy`, `isOptimalCostPolicy_div_iff`: balance equivalence and average cost.
- `rateDiffSum`, `IsDiscreteAvgBellmanSol`, `IsRateDiffAvgBellmanSol`, `arrivalBellmanOp`,
  `departureBellmanOp`, `IsDecomposedAvgBellmanSol`, `sum_uniformizedMatrix_mul`,
  `isDiscreteAvgBellmanSol_uniformized_scale_iff_isRateDiffAvgBellmanSol`,
  `isDiscreteAvgBellmanSol_uniformized_scale_iff_isDecomposedAvgBellmanSol`: average-cost Bellman
  equations, general-$\nu > 0$ uniformization rescaling, and verification theorems.
- `pinnedValueIter`, `supNormDist`, `gain_add_eq_of_pinned_fixed`: relative value iteration.
- `equiShare`, `sum_le_card_mul_of_concaveOn`, `sum_speedUp_le_card_mul_equi_of_concaveOn`,
  `concaveOn_of_linear_on_Icc_zero_one`, `concaveOn_Ici_zero_of_linear_on_Icc_zero_one`,
  `concaveOn_Icc_of_linear_on_Icc_zero_one`: concave EQUI optimality and gluing.

## References

* Shreehari Anand Bodas, Jan-Pieter Dorsman, Michel Mandjes, Liron Ravner, *Dynamic Core
  Allocation for Malleable Jobs with Unknown Speed-up Parameters*, arXiv:2606.19789 (2026)
  (source licensed under CC BY 4.0).
-/

@[expose] public section
noncomputable section
open scoped BigOperators
namespace ProbabilityTheory

/-! ### Section 1: Finite-State CTMC Off-Diagonal Rate Kernels & Uniformization -/

section NonnegOffDiag
variable {S : Type*}
/-- Off-diagonal nonnegativity of a transition rate kernel $Q : S \to S \to \mathbb{R}$. -/
def IsNonnegOffDiag (Q : S → S → ℝ) : Prop := ∀ s t, s ≠ t → 0 ≤ Q s t

lemma isNonnegOffDiag_def (Q : S → S → ℝ) :
    IsNonnegOffDiag Q = ∀ s t, s ≠ t → 0 ≤ Q s t := (rfl)

@[simp, grind =] lemma isNonnegOffDiag_iff (Q : S → S → ℝ) :
    IsNonnegOffDiag Q ↔ ∀ s t, s ≠ t → 0 ≤ Q s t := Iff.rfl
end NonnegOffDiag

section RowStochastic
variable {S : Type*} [Fintype S]
/-- Row-stochasticity of a finite-state transition kernel $P : S \to S \to \mathbb{R}$. -/
def IsRowStochasticKernel (P : S → S → ℝ) : Prop :=
  (∀ s t, 0 ≤ P s t) ∧ ∀ s, ∑ t : S, P s t = 1

lemma isRowStochasticKernel_def (P : S → S → ℝ) :
    IsRowStochasticKernel P = ((∀ s t, 0 ≤ P s t) ∧ ∀ s, ∑ t : S, P s t = 1) := (rfl)

@[simp, grind =] lemma isRowStochasticKernel_iff (P : S → S → ℝ) :
    IsRowStochasticKernel P ↔ (∀ s t, 0 ≤ P s t) ∧ ∀ s, ∑ t : S, P s t = 1 := Iff.rfl
end RowStochastic

section Uniformization
variable {S : Type*} [Fintype S] [DecidableEq S]
/-- Total outgoing transition rate $\sum_{t \neq s} Q(s, t)$ from state $s$. -/
def outgoingRate (Q : S → S → ℝ) (s : S) : ℝ := ∑ t ∈ Finset.univ.erase s, Q s t

lemma outgoingRate_def (Q : S → S → ℝ) (s : S) :
    outgoingRate Q s = ∑ t ∈ Finset.univ.erase s, Q s t := (rfl)

/-- If $Q$ has nonnegative off-diagonal entries, then `outgoingRate Q s` is nonnegative. -/
lemma outgoingRate_nonneg {Q : S → S → ℝ} (hQ : IsNonnegOffDiag Q) (s : S) :
    0 ≤ outgoingRate Q s := Finset.sum_nonneg fun t ht ↦ hQ s t (Finset.ne_of_mem_erase ht).symm

/-- Additivity of `outgoingRate` in the transition rate kernel. -/
lemma outgoingRate_add (Q₁ Q₂ : S → S → ℝ) (s : S) :
    outgoingRate (fun u t ↦ Q₁ u t + Q₂ u t) s = outgoingRate Q₁ s + outgoingRate Q₂ s := by
  simp only [outgoingRate_def, Finset.sum_add_distrib]

/-- Maximum outgoing rate $\max_{s \in S} \sum_{t \neq s} Q(s, t)$ on a nonempty finite space. -/
def maxOutgoingRate [Nonempty S] (Q : S → S → ℝ) : ℝ :=
  Finset.univ.sup' Finset.univ_nonempty (outgoingRate Q)

lemma maxOutgoingRate_def [Nonempty S] (Q : S → S → ℝ) :
    maxOutgoingRate Q = Finset.univ.sup' Finset.univ_nonempty (outgoingRate Q) := (rfl)

/-- Every state's outgoing rate is bounded above by `maxOutgoingRate Q`. -/
lemma outgoingRate_le_maxOutgoingRate [Nonempty S] (Q : S → S → ℝ) (s : S) :
    outgoingRate Q s ≤ maxOutgoingRate Q := Finset.le_sup' (outgoingRate Q) (Finset.mem_univ s)

/-- Some state attains `maxOutgoingRate Q` on a nonempty finite state space. -/
lemma exists_outgoingRate_eq_maxOutgoingRate [Nonempty S] (Q : S → S → ℝ) :
    ∃ s : S, outgoingRate Q s = maxOutgoingRate Q := by
  obtain ⟨s, -, hs⟩ := Finset.exists_mem_eq_sup' Finset.univ_nonempty (outgoingRate Q)
  exact ⟨s, hs.symm⟩

/-- A real number $\nu$ is a uniformization bound for $Q$ if $\nu > 0$ and every state has
outgoing rate at most $\nu$. -/
def IsUniformizationBound (Q : S → S → ℝ) (ν : ℝ) : Prop := 0 < ν ∧ ∀ s, outgoingRate Q s ≤ ν

lemma isUniformizationBound_def (Q : S → S → ℝ) (ν : ℝ) :
    IsUniformizationBound Q ν = (0 < ν ∧ ∀ s, outgoingRate Q s ≤ ν) := (rfl)

@[simp, grind =] lemma isUniformizationBound_iff (Q : S → S → ℝ) (ν : ℝ) :
    IsUniformizationBound Q ν ↔ 0 < ν ∧ ∀ s, outgoingRate Q s ≤ ν := Iff.rfl

/-- Whenever `maxOutgoingRate Q` is strictly positive, it is a valid uniformization bound. -/
lemma isUniformizationBound_maxOutgoingRate [Nonempty S] {Q : S → S → ℝ}
    (hpos : 0 < maxOutgoingRate Q) : IsUniformizationBound Q (maxOutgoingRate Q) :=
  ⟨hpos, outgoingRate_le_maxOutgoingRate Q⟩

/-- Uniformized discrete-time transition matrix at rate $\nu$: off-diagonal entries $Q(s, t)/\nu$
and diagonal self-transition probability $1 - \mathrm{outgoingRate}(Q, s)/\nu$. -/
def uniformizedMatrix (Q : S → S → ℝ) (ν : ℝ) (s t : S) : ℝ :=
  if s = t then 1 - outgoingRate Q s / ν else Q s t / ν

lemma uniformizedMatrix_def (Q : S → S → ℝ) (ν : ℝ) (s t : S) :
    uniformizedMatrix Q ν s t = if s = t then 1 - outgoingRate Q s / ν else Q s t / ν := (rfl)

@[simp, grind =] lemma uniformizedMatrix_diag (Q : S → S → ℝ) (ν : ℝ) (s : S) :
    uniformizedMatrix Q ν s s = 1 - outgoingRate Q s / ν := by simp [uniformizedMatrix_def]

@[simp, grind =] lemma uniformizedMatrix_of_ne (Q : S → S → ℝ) (ν : ℝ) {s t : S}
    (hst : s ≠ t) : uniformizedMatrix Q ν s t = Q s t / ν := by simp [uniformizedMatrix_def, hst]

/-- When a state's outgoing rate equals a nonzero $\nu$, its self-transition entry vanishes. -/
lemma uniformizedMatrix_diag_eq_zero_of_outgoingRate_eq {Q : S → S → ℝ} {ν : ℝ} {s : S}
    (hEq : outgoingRate Q s = ν) (hν : ν ≠ 0) : uniformizedMatrix Q ν s s = 0 := by
  rw [uniformizedMatrix_diag, hEq, div_self hν, sub_self]

/-- The uniformized transition matrix of a nonnegative off-diagonal rate kernel under a valid
uniformization bound $\nu$ is row-stochastic. -/
theorem isRowStochasticKernel_uniformizedMatrix {Q : S → S → ℝ} {ν : ℝ}
    (hQ : IsNonnegOffDiag Q) (hν : IsUniformizationBound Q ν) :
    IsRowStochasticKernel (uniformizedMatrix Q ν) := by
  refine ⟨fun s t ↦ ?_, fun s ↦ ?_⟩
  · by_cases hst : s = t
    · subst hst; rw [uniformizedMatrix_diag, sub_nonneg, div_le_one hν.1]; exact hν.2 s
    · rw [uniformizedMatrix_of_ne Q ν hst]; exact div_nonneg (hQ s t hst) hν.1.le
  · rw [← Finset.add_sum_erase Finset.univ _ (Finset.mem_univ s), uniformizedMatrix_diag]
    have hsum : ∑ t ∈ Finset.univ.erase s, uniformizedMatrix Q ν s t = outgoingRate Q s / ν := by
      rw [outgoingRate_def, div_eq_mul_inv, Finset.sum_mul]
      exact Finset.sum_congr rfl fun t ht ↦ by
        rw [uniformizedMatrix_of_ne Q ν (Finset.ne_of_mem_erase ht).symm, div_eq_mul_inv]
    rw [hsum, sub_add_cancel]

end Uniformization

/-! ### Section 2: CTMC Global Balance, DTMC Stationarity, and Stationary Average Cost -/

section StationaryCost
variable {S : Type*} [Fintype S]

/-- A real-valued weight vector $\mu : S \to \mathbb{R}$ is a probability distribution on $S$. -/
def IsProbWeight (μ : S → ℝ) : Prop := (∀ s, 0 ≤ μ s) ∧ ∑ s : S, μ s = 1

lemma isProbWeight_def (μ : S → ℝ) :
    IsProbWeight μ = ((∀ s, 0 ≤ μ s) ∧ ∑ s : S, μ s = 1) := (rfl)

@[simp, grind =] lemma isProbWeight_iff (μ : S → ℝ) :
    IsProbWeight μ ↔ (∀ s, 0 ≤ μ s) ∧ ∑ s : S, μ s = 1 := Iff.rfl

/-- Stationarity of a probability weight $\mu$ for a discrete-time kernel $P$:
$\sum_{s \in S} \mu(s)\,P(s, t) = \mu(t)$ for all $t \in S$. -/
def IsDTMCStationary (P : S → S → ℝ) (μ : S → ℝ) : Prop :=
  IsProbWeight μ ∧ ∀ t, ∑ s : S, μ s * P s t = μ t

lemma isDTMCStationary_def (P : S → S → ℝ) (μ : S → ℝ) :
    IsDTMCStationary P μ = (IsProbWeight μ ∧ ∀ t, ∑ s : S, μ s * P s t = μ t) := (rfl)

@[simp, grind =] lemma isDTMCStationary_iff (P : S → S → ℝ) (μ : S → ℝ) :
    IsDTMCStationary P μ ↔ IsProbWeight μ ∧ ∀ t, ∑ s : S, μ s * P s t = μ t := Iff.rfl

/-- Global balance of a probability weight $\mu$ for a continuous-time rate kernel $Q$:
$\sum_{s \neq t} \mu(s)\,Q(s, t) = \mu(t)\,\mathrm{outgoingRate}(Q, t)$ for all $t \in S$. -/
def IsCTMCGlobalBalance [DecidableEq S] (Q : S → S → ℝ) (μ : S → ℝ) : Prop :=
  IsProbWeight μ ∧ ∀ t, ∑ s ∈ Finset.univ.erase t, μ s * Q s t = μ t * outgoingRate Q t

lemma isCTMCGlobalBalance_def [DecidableEq S] (Q : S → S → ℝ) (μ : S → ℝ) :
    IsCTMCGlobalBalance Q μ = (IsProbWeight μ ∧
      ∀ t, ∑ s ∈ Finset.univ.erase t, μ s * Q s t = μ t * outgoingRate Q t) := (rfl)

@[simp, grind =] lemma isCTMCGlobalBalance_iff [DecidableEq S] (Q : S → S → ℝ) (μ : S → ℝ) :
    IsCTMCGlobalBalance Q μ ↔ IsProbWeight μ ∧
      ∀ t, ∑ s ∈ Finset.univ.erase t, μ s * Q s t = μ t * outgoingRate Q t := Iff.rfl

/-- For any nonzero uniformization rate $\nu$, a weight vector $\mu$ is stationary for
`uniformizedMatrix Q ν` if and only if $\mu$ satisfies CTMC global balance for $Q$. -/
theorem isDTMCStationary_uniformizedMatrix_iff_isCTMCGlobalBalance [DecidableEq S]
    (Q : S → S → ℝ) {ν : ℝ} (hν : ν ≠ 0) (μ : S → ℝ) :
    IsDTMCStationary (uniformizedMatrix Q ν) μ ↔ IsCTMCGlobalBalance Q μ := by
  simp only [isDTMCStationary_iff, isCTMCGlobalBalance_iff]
  refine and_congr_right fun _ ↦ forall_congr' fun t ↦ ?_
  rw [← Finset.add_sum_erase Finset.univ _ (Finset.mem_univ t), uniformizedMatrix_diag]
  have hsum : ∑ s ∈ Finset.univ.erase t, μ s * uniformizedMatrix Q ν s t =
      (∑ s ∈ Finset.univ.erase t, μ s * Q s t) / ν := by
    rw [div_eq_mul_inv, Finset.sum_mul]
    exact Finset.sum_congr rfl fun s hs ↦ by
      rw [uniformizedMatrix_of_ne Q ν (Finset.ne_of_mem_erase hs), div_eq_mul_inv, mul_assoc]
  rw [hsum]
  constructor <;> intro h
  · have h' : (∑ s ∈ Finset.univ.erase t, μ s * Q s t - μ t * outgoingRate Q t) / ν = 0 := by
      have hid :
          μ t * (1 - outgoingRate Q t / ν) + (∑ s ∈ Finset.univ.erase t, μ s * Q s t) / ν =
            μ t + (∑ s ∈ Finset.univ.erase t, μ s * Q s t - μ t * outgoingRate Q t) / ν := by ring
      linarith
    exact sub_eq_zero.mp ((div_eq_zero_iff.mp h').resolve_right hν)
  · rw [h]; ring

/-- Stationary average cost $\sum_{s \in S} \mu(s)\,c(s)$ under state distribution $\mu$. -/
def stationaryAverageCost (μ : S → ℝ) (cost : S → ℝ) : ℝ := ∑ s : S, μ s * cost s

lemma stationaryAverageCost_def (μ : S → ℝ) (cost : S → ℝ) :
    stationaryAverageCost μ cost = ∑ s : S, μ s * cost s := (rfl)

/-- Monotonicity of `stationaryAverageCost` under a nonnegative weight vector $\mu$. -/
lemma stationaryAverageCost_mono {μ c₁ c₂ : S → ℝ} (hμ : ∀ s, 0 ≤ μ s) (hc : ∀ s, c₁ s ≤ c₂ s) :
    stationaryAverageCost μ c₁ ≤ stationaryAverageCost μ c₂ :=
  Finset.sum_le_sum fun s _ ↦ mul_le_mul_of_nonneg_left (hc s) (hμ s)

/-- Additivity of `stationaryAverageCost` in the state cost function. -/
lemma stationaryAverageCost_add (μ c₁ c₂ : S → ℝ) :
    stationaryAverageCost μ (fun s ↦ c₁ s + c₂ s) =
      stationaryAverageCost μ c₁ + stationaryAverageCost μ c₂ := by
  simp only [stationaryAverageCost_def, mul_add, Finset.sum_add_distrib]

/-- Scalar homogeneity of `stationaryAverageCost` in the state cost function. -/
lemma stationaryAverageCost_const_mul (μ cost : S → ℝ) (r : ℝ) :
    stationaryAverageCost μ (fun s ↦ r * cost s) = r * stationaryAverageCost μ cost := by
  simp only [stationaryAverageCost_def, Finset.mul_sum]
  exact Finset.sum_congr rfl fun _ _ ↦ by ring

/-- Under a probability weight $\mu$, a constant state cost $c$ has stationary average cost $c$. -/
lemma stationaryAverageCost_const {μ : S → ℝ} (hμ : IsProbWeight μ) (c : ℝ) :
    stationaryAverageCost μ (fun _ ↦ c) = c := by
  rw [stationaryAverageCost_def, ← Finset.sum_mul, hμ.2, one_mul]

end StationaryCost

section PolicyOptimality
variable {Pol : Type*}

/-- A policy $\pi^*$ is cost-optimal for `costFn` if `costFn πStar ≤ costFn π` for every $\pi$. -/
def IsOptimalCostPolicy (costFn : Pol → ℝ) (πStar : Pol) : Prop := ∀ π, costFn πStar ≤ costFn π

lemma isOptimalCostPolicy_def (costFn : Pol → ℝ) (πStar : Pol) :
    IsOptimalCostPolicy costFn πStar = ∀ π, costFn πStar ≤ costFn π := (rfl)

@[simp, grind =] lemma isOptimalCostPolicy_iff (costFn : Pol → ℝ) (πStar : Pol) :
    IsOptimalCostPolicy costFn πStar ↔ ∀ π, costFn πStar ≤ costFn π := Iff.rfl

/-- Little's Law scaling invariance: dividing a policy cost functional by a strictly positive
arrival rate preserves optimality of policies. -/
theorem isOptimalCostPolicy_div_iff (meanJobs : Pol → ℝ) {arrivalRate : ℝ}
    (hrate : 0 < arrivalRate) (πStar : Pol) :
    IsOptimalCostPolicy (fun π ↦ meanJobs π / arrivalRate) πStar ↔
      IsOptimalCostPolicy meanJobs πStar := by
  simp only [isOptimalCostPolicy_iff, div_le_div_iff_of_pos_right hrate]

end PolicyOptimality

/-! ### Section 3: Average-Cost Bellman Equations, Uniformization Rescaling, and Verification -/

section DiscreteBellman
variable {S A : Type*} [Fintype S]

/-- Discrete-time average-cost Bellman optimality equation: at every state $s$, the action-indexed
continuation values are bounded below and
$J + V(s) = c(s) + \inf_{a \in A} \sum_t P(t \mid s, a)\,V(t)$. -/
def IsDiscreteAvgBellmanSol (cost : S → ℝ) (P_act : S → A → S → ℝ) (J : ℝ) (V : S → ℝ) : Prop :=
  ∀ s, BddBelow (Set.range fun a ↦ ∑ t : S, P_act s a t * V t) ∧
    J + V s = cost s + ⨅ a : A, ∑ t : S, P_act s a t * V t

lemma isDiscreteAvgBellmanSol_def (cost : S → ℝ) (P_act : S → A → S → ℝ) (J : ℝ) (V : S → ℝ) :
    IsDiscreteAvgBellmanSol cost P_act J V =
      ∀ s, BddBelow (Set.range fun a ↦ ∑ t : S, P_act s a t * V t) ∧
        J + V s = cost s + ⨅ a : A, ∑ t : S, P_act s a t * V t := (rfl)

@[simp, grind =] lemma isDiscreteAvgBellmanSol_iff (cost : S → ℝ) (P_act : S → A → S → ℝ)
    (J : ℝ) (V : S → ℝ) :
    IsDiscreteAvgBellmanSol cost P_act J V ↔
      ∀ s, BddBelow (Set.range fun a ↦ ∑ t : S, P_act s a t * V t) ∧
        J + V s = cost s + ⨅ a : A, ∑ t : S, P_act s a t * V t := Iff.rfl

private lemma sum_mul_cost_add_kernel_eq {P : S → S → ℝ} {μ : S → ℝ}
    (hstat : IsDTMCStationary P μ) (cost V : S → ℝ) :
    ∑ s : S, μ s * (cost s + ∑ t : S, P s t * V t) =
      stationaryAverageCost μ cost + ∑ t : S, μ t * V t := by
  simp only [mul_add, Finset.sum_add_distrib, stationaryAverageCost_def]
  congr 1
  calc ∑ s : S, μ s * ∑ t : S, P s t * V t
      = ∑ s : S, ∑ t : S, μ s * P s t * V t := Finset.sum_congr rfl fun s _ ↦ by
        rw [Finset.mul_sum]; exact Finset.sum_congr rfl fun t _ ↦ (mul_assoc _ _ _).symm
    _ = ∑ t : S, (∑ s : S, μ s * P s t) * V t := by
        rw [Finset.sum_comm]; exact Finset.sum_congr rfl fun t _ ↦ (Finset.sum_mul ..).symm
    _ = ∑ t : S, μ t * V t := Finset.sum_congr rfl fun t _ ↦ by rw [hstat.2 t]

private lemma sum_mul_gain_add_eq {μ : S → ℝ} (hμ : IsProbWeight μ) (J : ℝ) (V : S → ℝ) :
    ∑ s : S, μ s * (J + V s) = J + ∑ s : S, μ s * V s := by
  simp only [mul_add, Finset.sum_add_distrib, ← Finset.sum_mul, hμ.2, one_mul]

/-- Discrete-time Bellman verification lower bound. -/
theorem le_stationaryAverageCost_of_isDiscreteAvgBellmanSol
    {cost : S → ℝ} {P_act : S → A → S → ℝ} {J : ℝ} {V : S → ℝ}
    (hsol : IsDiscreteAvgBellmanSol cost P_act J V)
    (π : S → A) {μ : S → ℝ} (hstat : IsDTMCStationary (fun s t ↦ P_act s (π s) t) μ) :
    J ≤ stationaryAverageCost μ cost := by
  have hsum : ∑ s : S, μ s * (J + V s) ≤
      ∑ s : S, μ s * (cost s + ∑ t : S, P_act s (π s) t * V t) :=
    Finset.sum_le_sum fun s _ ↦ mul_le_mul_of_nonneg_left
      (by rw [(hsol s).2]; exact add_le_add le_rfl (ciInf_le (hsol s).1 (π s))) (hstat.1.1 s)
  rw [sum_mul_gain_add_eq hstat.1 J V, sum_mul_cost_add_kernel_eq hstat cost V] at hsum; linarith

/-- Discrete-time Bellman verification equality for an infimum-attaining policy. -/
theorem stationaryAverageCost_eq_of_isDiscreteAvgBellmanSol
    {cost : S → ℝ} {P_act : S → A → S → ℝ} {J : ℝ} {V : S → ℝ}
    (hsol : IsDiscreteAvgBellmanSol cost P_act J V) {π : S → A}
    (hmin : ∀ s, ∑ t : S, P_act s (π s) t * V t = ⨅ a : A, ∑ t : S, P_act s a t * V t)
    {μ : S → ℝ} (hstat : IsDTMCStationary (fun s t ↦ P_act s (π s) t) μ) :
    stationaryAverageCost μ cost = J := by
  have hsum : ∑ s : S, μ s * (J + V s) =
      ∑ s : S, μ s * (cost s + ∑ t : S, P_act s (π s) t * V t) :=
    Finset.sum_congr rfl fun s _ ↦ by rw [(hsol s).2, hmin s]
  rw [sum_mul_gain_add_eq hstat.1 J V, sum_mul_cost_add_kernel_eq hstat cost V] at hsum; linarith

end DiscreteBellman

section AverageBellman
variable {S A : Type*} [Fintype S] [DecidableEq S]

/-- Continuous-time generator action (rate-difference sum)
$\sum_{t \neq s} Q(s, t)\,(V(t) - V(s))$ at state $s$. -/
def rateDiffSum (Q : S → S → ℝ) (V : S → ℝ) (s : S) : ℝ :=
  ∑ t ∈ Finset.univ.erase s, Q s t * (V t - V s)

lemma rateDiffSum_def (Q : S → S → ℝ) (V : S → ℝ) (s : S) :
    rateDiffSum Q V s = ∑ t ∈ Finset.univ.erase s, Q s t * (V t - V s) := (rfl)

/-- Splitting `rateDiffSum Q V s` into incoming-value sum minus `outgoingRate Q s * V s`. -/
lemma rateDiffSum_eq_sum_sub (Q : S → S → ℝ) (V : S → ℝ) (s : S) :
    rateDiffSum Q V s = (∑ t ∈ Finset.univ.erase s, Q s t * V t) - outgoingRate Q s * V s := by
  simp only [rateDiffSum_def, outgoingRate_def, mul_sub, Finset.sum_sub_distrib, Finset.sum_mul]

/-- Additivity of `rateDiffSum` in the transition rate kernel. -/
lemma rateDiffSum_add_kernel (Q₁ Q₂ : S → S → ℝ) (V : S → ℝ) (s : S) :
    rateDiffSum (fun u t ↦ Q₁ u t + Q₂ u t) V s = rateDiffSum Q₁ V s + rateDiffSum Q₂ V s := by
  simp only [rateDiffSum_def, add_mul, Finset.sum_add_distrib]

/-- Scalar homogeneity of `rateDiffSum` in the relative value function $V$. -/
lemma rateDiffSum_smul_val (Q : S → S → ℝ) (r : ℝ) (V : S → ℝ) (s : S) :
    rateDiffSum Q (r • V) s = r * rateDiffSum Q V s := by
  simp only [rateDiffSum_def, Pi.smul_apply, smul_eq_mul, Finset.mul_sum]
  exact Finset.sum_congr rfl fun _ _ ↦ by ring

/-- Under CTMC global balance for $Q$, the $\mu$-weighted expectation of `rateDiffSum Q V`
vanishes for every potential $V : S \to \mathbb{R}$. -/
theorem sum_mul_rateDiffSum_eq_zero {Q : S → S → ℝ} {μ : S → ℝ}
    (hbal : IsCTMCGlobalBalance Q μ) (V : S → ℝ) : ∑ s : S, μ s * rateDiffSum Q V s = 0 := by
  have hswap : ∑ s : S, ∑ t ∈ Finset.univ.erase s, μ s * (Q s t * V t) =
      ∑ t : S, ∑ s ∈ Finset.univ.erase t, μ s * Q s t * V t := by
    have h1 : ∑ s : S, ∑ t ∈ Finset.univ.erase s, μ s * (Q s t * V t) =
        ∑ s : S, ∑ t : S, if s = t then 0 else μ s * Q s t * V t :=
      Finset.sum_congr rfl fun s _ ↦ by
        rw [← Finset.add_sum_erase Finset.univ _ (Finset.mem_univ s), ite_eq_left rfl, zero_add]
        exact Finset.sum_congr rfl fun t ht ↦ by
          rw [ite_eq_right (Finset.ne_of_mem_erase ht).symm, mul_assoc]
    have h2 : ∑ t : S, ∑ s ∈ Finset.univ.erase t, μ s * Q s t * V t =
        ∑ t : S, ∑ s : S, if s = t then 0 else μ s * Q s t * V t :=
      Finset.sum_congr rfl fun t _ ↦ by
        rw [← Finset.add_sum_erase Finset.univ _ (Finset.mem_univ t), ite_eq_left rfl, zero_add]
        exact Finset.sum_congr rfl fun s hs ↦ by rw [ite_eq_right (Finset.ne_of_mem_erase hs)]
    rw [h1, h2, Finset.sum_comm]
  calc ∑ s : S, μ s * rateDiffSum Q V s
      = (∑ s : S, ∑ t ∈ Finset.univ.erase s, μ s * (Q s t * V t)) -
          ∑ s : S, μ s * (outgoingRate Q s * V s) := by
        rw [← Finset.sum_sub_distrib]
        exact Finset.sum_congr rfl fun s _ ↦ by rw [rateDiffSum_eq_sum_sub, mul_sub, Finset.mul_sum]
    _ = (∑ t : S, (μ t * outgoingRate Q t) * V t) - ∑ s : S, μ s * (outgoingRate Q s * V s) := by
        rw [hswap]; congr 1
        exact Finset.sum_congr rfl fun t _ ↦ by rw [← Finset.sum_mul, hbal.2 t]
    _ = 0 := by rw [sub_eq_zero]; exact Finset.sum_congr rfl fun _ _ ↦ mul_assoc _ _ _

/-- Key uniformized expectation identity: for any nonzero uniformization rate $\nu$,
$\sum_{t \in S} P_{Q,\nu}(s, t)\,V(t) = V(s) + \nu^{-1}\,\mathrm{rateDiffSum}(Q, V, s)$. -/
theorem sum_uniformizedMatrix_mul (Q : S → S → ℝ) {ν : ℝ} (hν : ν ≠ 0) (V : S → ℝ) (s : S) :
    ∑ t : S, uniformizedMatrix Q ν s t * V t = V s + ν⁻¹ * rateDiffSum Q V s := by
  rw [← Finset.add_sum_erase Finset.univ _ (Finset.mem_univ s), uniformizedMatrix_diag]
  have hsum : ∑ t ∈ Finset.univ.erase s, uniformizedMatrix Q ν s t * V t =
      ν⁻¹ * ∑ t ∈ Finset.univ.erase s, Q s t * V t := by
    rw [Finset.mul_sum]
    exact Finset.sum_congr rfl fun t ht ↦ by
      rw [uniformizedMatrix_of_ne Q ν (Finset.ne_of_mem_erase ht).symm]; ring
  rw [hsum, rateDiffSum_eq_sum_sub]; field_simp [hν]; ring

/-- Continuous-time rate-difference average-cost Bellman equation. -/
def IsRateDiffAvgBellmanSol (cost : S → ℝ) (Q_act : S → A → S → ℝ) (J : ℝ) (V : S → ℝ) : Prop :=
  ∀ s, BddBelow (Set.range fun a ↦ rateDiffSum (fun u t ↦ Q_act u a t) V s) ∧
    J = cost s + ⨅ a : A, rateDiffSum (fun u t ↦ Q_act u a t) V s

lemma isRateDiffAvgBellmanSol_def (cost : S → ℝ) (Q_act : S → A → S → ℝ) (J : ℝ) (V : S → ℝ) :
    IsRateDiffAvgBellmanSol cost Q_act J V =
      ∀ s, BddBelow (Set.range fun a ↦ rateDiffSum (fun u t ↦ Q_act u a t) V s) ∧
        J = cost s + ⨅ a : A, rateDiffSum (fun u t ↦ Q_act u a t) V s := (rfl)

@[simp, grind =] lemma isRateDiffAvgBellmanSol_iff (cost : S → ℝ) (Q_act : S → A → S → ℝ)
    (J : ℝ) (V : S → ℝ) :
    IsRateDiffAvgBellmanSol cost Q_act J V ↔
      ∀ s, BddBelow (Set.range fun a ↦ rateDiffSum (fun u t ↦ Q_act u a t) V s) ∧
        J = cost s + ⨅ a : A, rateDiffSum (fun u t ↦ Q_act u a t) V s := Iff.rfl

/-- Action-independent arrival Bellman operator
$c(s) + V(s) + \mathrm{rateDiffSum}(Q_{\mathrm{arr}}, V, s)$. -/
def arrivalBellmanOp (cost : S → ℝ) (Q_arr : S → S → ℝ) (V : S → ℝ) (s : S) : ℝ :=
  cost s + V s + rateDiffSum Q_arr V s

lemma arrivalBellmanOp_def (cost : S → ℝ) (Q_arr : S → S → ℝ) (V : S → ℝ) (s : S) :
    arrivalBellmanOp cost Q_arr V s = cost s + V s + rateDiffSum Q_arr V s := (rfl)

/-- Expanded uniformized-style form of `arrivalBellmanOp`. -/
theorem arrivalBellmanOp_eq (cost : S → ℝ) (Q_arr : S → S → ℝ) (V : S → ℝ) (s : S) :
    arrivalBellmanOp cost Q_arr V s =
      cost s + (1 - outgoingRate Q_arr s) * V s + ∑ t ∈ Finset.univ.erase s, Q_arr s t * V t := by
  rw [arrivalBellmanOp_def, rateDiffSum_eq_sum_sub]; ring

/-- Action-dependent departure Bellman operator
$\inf_{a \in A} \sum_{t \neq s} Q_{\mathrm{dep}}(t \mid s, a)\,(V(t) - V(s))$. -/
def departureBellmanOp (Q_dep : S → A → S → ℝ) (V : S → ℝ) (s : S) : ℝ :=
  ⨅ a : A, rateDiffSum (fun u t ↦ Q_dep u a t) V s

lemma departureBellmanOp_def (Q_dep : S → A → S → ℝ) (V : S → ℝ) (s : S) :
    departureBellmanOp Q_dep V s = ⨅ a : A, rateDiffSum (fun u t ↦ Q_dep u a t) V s := (rfl)

/-- Decomposed arrival--departure average-cost Bellman equation. -/
def IsDecomposedAvgBellmanSol (cost : S → ℝ) (Q_arr : S → S → ℝ) (Q_dep : S → A → S → ℝ)
    (J : ℝ) (V : S → ℝ) : Prop :=
  ∀ s, BddBelow (Set.range fun a ↦ rateDiffSum (fun u t ↦ Q_dep u a t) V s) ∧
    J + V s = arrivalBellmanOp cost Q_arr V s + departureBellmanOp Q_dep V s

lemma isDecomposedAvgBellmanSol_def (cost : S → ℝ) (Q_arr : S → S → ℝ) (Q_dep : S → A → S → ℝ)
    (J : ℝ) (V : S → ℝ) :
    IsDecomposedAvgBellmanSol cost Q_arr Q_dep J V =
      ∀ s, BddBelow (Set.range fun a ↦ rateDiffSum (fun u t ↦ Q_dep u a t) V s) ∧
        J + V s = arrivalBellmanOp cost Q_arr V s + departureBellmanOp Q_dep V s := (rfl)

@[simp, grind =] lemma isDecomposedAvgBellmanSol_iff (cost : S → ℝ) (Q_arr : S → S → ℝ)
    (Q_dep : S → A → S → ℝ) (J : ℝ) (V : S → ℝ) :
    IsDecomposedAvgBellmanSol cost Q_arr Q_dep J V ↔
      ∀ s, BddBelow (Set.range fun a ↦ rateDiffSum (fun u t ↦ Q_dep u a t) V s) ∧
        J + V s = arrivalBellmanOp cost Q_arr V s + departureBellmanOp Q_dep V s := Iff.rfl

private lemma bddBelow_range_const_add {ι : Type*} (c : ℝ) (f : ι → ℝ) :
    BddBelow (Set.range fun i ↦ c + f i) ↔ BddBelow (Set.range f) := by
  constructor <;> rintro ⟨m, hm⟩
  · exact ⟨m - c, by rintro _ ⟨i, rfl⟩; linarith [hm ⟨i, rfl⟩]⟩
  · exact ⟨c + m, by rintro _ ⟨i, rfl⟩; linarith [hm ⟨i, rfl⟩]⟩

/-- Equivalence between the decomposed arrival--departure Bellman equation and the combined
continuous-time rate-difference Bellman equation on a nonempty action space. -/
theorem isDecomposedAvgBellmanSol_iff_isRateDiffAvgBellmanSol [Nonempty A]
    (cost : S → ℝ) (Q_arr : S → S → ℝ) (Q_dep : S → A → S → ℝ) (J : ℝ) (V : S → ℝ) :
    IsDecomposedAvgBellmanSol cost Q_arr Q_dep J V ↔
      IsRateDiffAvgBellmanSol cost (fun s a t ↦ Q_arr s t + Q_dep s a t) J V := by
  simp only [isDecomposedAvgBellmanSol_iff, isRateDiffAvgBellmanSol_iff, arrivalBellmanOp_def,
    departureBellmanOp_def]
  refine forall_congr' fun s ↦ ?_
  have hfun : (fun a : A ↦ rateDiffSum (fun u t ↦ Q_arr u t + Q_dep u a t) V s) =
      fun a : A ↦ rateDiffSum Q_arr V s + rateDiffSum (fun u t ↦ Q_dep u a t) V s :=
    funext fun a ↦ rateDiffSum_add_kernel Q_arr (fun u t ↦ Q_dep u a t) V s
  rw [hfun, bddBelow_range_const_add]
  refine and_congr_right fun hbdd ↦ ?_
  rw [← add_ciInf hbdd]; constructor <;> intro h <;> linarith

/-- General-$\nu > 0$ uniformization rescaling equivalence: $(J, \nu \cdot V)$ solves the
discrete-time average-cost Bellman equation for the uniformized action kernel at rate $\nu$ if and
only if $(J, V)$ solves the continuous-time rate-difference Bellman equation. -/
theorem isDiscreteAvgBellmanSol_uniformized_scale_iff_isRateDiffAvgBellmanSol [Nonempty A]
    (cost : S → ℝ) (Q_act : S → A → S → ℝ) {ν : ℝ} (hν : 0 < ν) (J : ℝ) (V : S → ℝ) :
    IsDiscreteAvgBellmanSol cost
        (fun s a t ↦ uniformizedMatrix (fun u v ↦ Q_act u a v) ν s t) J (ν • V) ↔
      IsRateDiffAvgBellmanSol cost Q_act J V := by
  simp only [isDiscreteAvgBellmanSol_iff, isRateDiffAvgBellmanSol_iff]
  refine forall_congr' fun s ↦ ?_
  have hfun :
      (fun a : A ↦ ∑ t : S, uniformizedMatrix (fun u v ↦ Q_act u a v) ν s t * (ν • V) t) =
        fun a : A ↦ ν * V s + rateDiffSum (fun u t ↦ Q_act u a t) V s :=
    funext fun a ↦ by
      rw [sum_uniformizedMatrix_mul (fun u v ↦ Q_act u a v) hν.ne' (ν • V) s,
        rateDiffSum_smul_val, Pi.smul_apply, smul_eq_mul, inv_mul_cancel_left₀ hν.ne']
  rw [hfun, bddBelow_range_const_add]
  refine and_congr_right fun hbdd ↦ ?_
  rw [← add_ciInf hbdd, Pi.smul_apply, smul_eq_mul]; constructor <;> intro h <;> linarith

/-- General-$\nu > 0$ uniformization rescaling equivalence for decomposed arrival--departure
average-cost Bellman equations. -/
theorem isDiscreteAvgBellmanSol_uniformized_scale_iff_isDecomposedAvgBellmanSol [Nonempty A]
    (cost : S → ℝ) (Q_arr : S → S → ℝ) (Q_dep : S → A → S → ℝ) {ν : ℝ} (hν : 0 < ν)
    (J : ℝ) (V : S → ℝ) :
    IsDiscreteAvgBellmanSol cost
        (fun s a t ↦ uniformizedMatrix (fun u v ↦ Q_arr u v + Q_dep u a v) ν s t) J (ν • V) ↔
      IsDecomposedAvgBellmanSol cost Q_arr Q_dep J V :=
  (isDiscreteAvgBellmanSol_uniformized_scale_iff_isRateDiffAvgBellmanSol
    cost (fun s a t ↦ Q_arr s t + Q_dep s a t) hν J V).trans
    (isDecomposedAvgBellmanSol_iff_isRateDiffAvgBellmanSol cost Q_arr Q_dep J V).symm

/-- Unit-rate ($\nu = 1$) uniformization Bellman equivalence for rate-difference equations. -/
theorem isDiscreteAvgBellmanSol_uniformized_one_iff_isRateDiffAvgBellmanSol [Nonempty A]
    (cost : S → ℝ) (Q_act : S → A → S → ℝ) (J : ℝ) (V : S → ℝ) :
    IsDiscreteAvgBellmanSol cost
        (fun s a t ↦ uniformizedMatrix (fun u v ↦ Q_act u a v) 1 s t) J V ↔
      IsRateDiffAvgBellmanSol cost Q_act J V := by
  simpa only [one_smul] using
    isDiscreteAvgBellmanSol_uniformized_scale_iff_isRateDiffAvgBellmanSol
      cost Q_act zero_lt_one J V

/-- Unit-rate ($\nu = 1$) uniformization Bellman equivalence for decomposed equations. -/
theorem isDiscreteAvgBellmanSol_uniformized_one_iff_isDecomposedAvgBellmanSol [Nonempty A]
    (cost : S → ℝ) (Q_arr : S → S → ℝ) (Q_dep : S → A → S → ℝ) (J : ℝ) (V : S → ℝ) :
    IsDiscreteAvgBellmanSol cost
        (fun s a t ↦ uniformizedMatrix (fun u v ↦ Q_arr u v + Q_dep u a v) 1 s t) J V ↔
      IsDecomposedAvgBellmanSol cost Q_arr Q_dep J V := by
  simpa only [one_smul] using
    isDiscreteAvgBellmanSol_uniformized_scale_iff_isDecomposedAvgBellmanSol
      cost Q_arr Q_dep zero_lt_one J V

private lemma le_stationaryAverageCost_of_pointwise_rateDiff {Q : S → S → ℝ} {μ : S → ℝ}
    (hbal : IsCTMCGlobalBalance Q μ) {cost V : S → ℝ} {J : ℝ}
    (hpt : ∀ s, J ≤ cost s + rateDiffSum Q V s) : J ≤ stationaryAverageCost μ cost := by
  have hsum : ∑ s : S, μ s * J ≤ ∑ s : S, μ s * (cost s + rateDiffSum Q V s) :=
    Finset.sum_le_sum fun s _ ↦ mul_le_mul_of_nonneg_left (hpt s) (hbal.1.1 s)
  rw [← Finset.sum_mul, hbal.1.2, one_mul] at hsum
  simpa only [mul_add, Finset.sum_add_distrib, sum_mul_rateDiffSum_eq_zero hbal V, add_zero,
    stationaryAverageCost_def] using hsum

private lemma stationaryAverageCost_eq_of_pointwise_rateDiff {Q : S → S → ℝ} {μ : S → ℝ}
    (hbal : IsCTMCGlobalBalance Q μ) {cost V : S → ℝ} {J : ℝ}
    (hpt : ∀ s, J = cost s + rateDiffSum Q V s) : stationaryAverageCost μ cost = J := by
  have hsum : ∑ s : S, μ s * J = ∑ s : S, μ s * (cost s + rateDiffSum Q V s) :=
    Finset.sum_congr rfl fun s _ ↦ by rw [hpt s]
  rw [← Finset.sum_mul, hbal.1.2, one_mul] at hsum
  simpa only [mul_add, Finset.sum_add_distrib, sum_mul_rateDiffSum_eq_zero hbal V, add_zero,
    stationaryAverageCost_def] using hsum.symm

/-- Continuous-time rate-difference Bellman verification lower bound. -/
theorem le_stationaryAverageCost_of_isRateDiffAvgBellmanSol
    {cost : S → ℝ} {Q_act : S → A → S → ℝ} {J : ℝ} {V : S → ℝ}
    (hsol : IsRateDiffAvgBellmanSol cost Q_act J V) (π : S → A) {μ : S → ℝ}
    (hbal : IsCTMCGlobalBalance (fun s t ↦ Q_act s (π s) t) μ) :
    J ≤ stationaryAverageCost μ cost :=
  le_stationaryAverageCost_of_pointwise_rateDiff hbal fun s ↦ by
    rw [(hsol s).2]; exact add_le_add le_rfl (ciInf_le (hsol s).1 (π s))

/-- Continuous-time rate-difference Bellman verification equality for an infimum-attaining
policy. -/
theorem stationaryAverageCost_eq_of_isRateDiffAvgBellmanSol
    {cost : S → ℝ} {Q_act : S → A → S → ℝ} {J : ℝ} {V : S → ℝ}
    (hsol : IsRateDiffAvgBellmanSol cost Q_act J V) {π : S → A}
    (hmin : ∀ s, rateDiffSum (fun u t ↦ Q_act u (π s) t) V s =
      ⨅ a : A, rateDiffSum (fun u t ↦ Q_act u a t) V s)
    {μ : S → ℝ} (hbal : IsCTMCGlobalBalance (fun s t ↦ Q_act s (π s) t) μ) :
    stationaryAverageCost μ cost = J :=
  stationaryAverageCost_eq_of_pointwise_rateDiff hbal fun s ↦ by rw [(hsol s).2, ← hmin s]; rfl

/-- Decomposed arrival--departure Bellman verification lower bound. -/
theorem le_stationaryAverageCost_of_isDecomposedAvgBellmanSol
    {cost : S → ℝ} {Q_arr : S → S → ℝ} {Q_dep : S → A → S → ℝ} {J : ℝ} {V : S → ℝ}
    (hsol : IsDecomposedAvgBellmanSol cost Q_arr Q_dep J V) (π : S → A) {μ : S → ℝ}
    (hbal : IsCTMCGlobalBalance (fun s t ↦ Q_arr s t + Q_dep s (π s) t) μ) :
    J ≤ stationaryAverageCost μ cost :=
  le_stationaryAverageCost_of_pointwise_rateDiff hbal fun s ↦ by
    have hEq := (hsol s).2; rw [arrivalBellmanOp_def, departureBellmanOp_def] at hEq
    have hle := ciInf_le (hsol s).1 (π s)
    have hadd := rateDiffSum_add_kernel Q_arr (fun u t ↦ Q_dep u (π s) t) V s
    change J ≤ cost s + rateDiffSum (fun u t ↦ Q_arr u t + Q_dep u (π s) t) V s; linarith

/-- Decomposed arrival--departure Bellman verification equality for an infimum-attaining
policy. -/
theorem stationaryAverageCost_eq_of_isDecomposedAvgBellmanSol
    {cost : S → ℝ} {Q_arr : S → S → ℝ} {Q_dep : S → A → S → ℝ} {J : ℝ} {V : S → ℝ}
    (hsol : IsDecomposedAvgBellmanSol cost Q_arr Q_dep J V) {π : S → A}
    (hmin : ∀ s, rateDiffSum (fun u t ↦ Q_dep u (π s) t) V s = departureBellmanOp Q_dep V s)
    {μ : S → ℝ} (hbal : IsCTMCGlobalBalance (fun s t ↦ Q_arr s t + Q_dep s (π s) t) μ) :
    stationaryAverageCost μ cost = J :=
  stationaryAverageCost_eq_of_pointwise_rateDiff hbal fun s ↦ by
    have hEq := (hsol s).2; rw [arrivalBellmanOp_def, ← hmin s] at hEq
    have hadd := rateDiffSum_add_kernel Q_arr (fun u t ↦ Q_dep u (π s) t) V s
    change J = cost s + rateDiffSum (fun u t ↦ Q_arr u t + Q_dep u (π s) t) V s; linarith

end AverageBellman

/-! ### Section 4: Relative Value Iteration (Pinned & Shift-Normalized) -/

section RelativeValueIteration
variable {S : Type*}

/-- Pinned relative value iteration with reference state $s_0$: step $n + 1$ maps $V$ to
$s \mapsto T V(s) - T V(s_0)$. -/
def pinnedValueIter (T : (S → ℝ) → (S → ℝ)) (s₀ : S) : ℕ → (S → ℝ) → (S → ℝ)
  | 0, V => V
  | n + 1, V => fun s ↦ T (pinnedValueIter T s₀ n V) s - T (pinnedValueIter T s₀ n V) s₀

lemma pinnedValueIter_def (T : (S → ℝ) → (S → ℝ)) (s₀ : S) (n : ℕ) (V : S → ℝ) :
    pinnedValueIter T s₀ (n + 1) V =
      fun s ↦ T (pinnedValueIter T s₀ n V) s - T (pinnedValueIter T s₀ n V) s₀ := (rfl)

@[simp, grind =] lemma pinnedValueIter_zero (T : (S → ℝ) → (S → ℝ)) (s₀ : S) (V : S → ℝ) :
    pinnedValueIter T s₀ 0 V = V := (rfl)

@[simp, grind =] lemma pinnedValueIter_succ (T : (S → ℝ) → (S → ℝ)) (s₀ : S) (n : ℕ)
    (V : S → ℝ) (s : S) : pinnedValueIter T s₀ (n + 1) V s =
      T (pinnedValueIter T s₀ n V) s - T (pinnedValueIter T s₀ n V) s₀ := (rfl)

/-- After at least one step, `pinnedValueIter` vanishes at the reference state $s_0$. -/
lemma pinnedValueIter_ref_eq_zero (T : (S → ℝ) → (S → ℝ)) (s₀ : S) {n : ℕ} (hn : 1 ≤ n)
    (V : S → ℝ) : pinnedValueIter T s₀ n V s₀ = 0 := by
  cases n with | zero => omega | succ k => simp

/-- Gain recovery from a pinned fixed point: if $T V(s) - T V(s_0) = V(s)$ for all $s$, then
setting $J = T V(s_0)$ satisfies the average-cost equation $J + V(s) = T V(s)$. -/
theorem gain_add_eq_of_pinned_fixed {T : (S → ℝ) → (S → ℝ)} {s₀ : S} {V : S → ℝ}
    (hfix : ∀ s, T V s - T V s₀ = V s) (s : S) : T V s₀ + V s = T V s := by linarith [hfix s]

/-- Gain recovery and reference normalization from a fixed point of one step of
`pinnedValueIter`. -/
theorem gain_add_eq_of_pinnedValueIter_one_eq {T : (S → ℝ) → (S → ℝ)} {s₀ : S} {V : S → ℝ}
    (hfix : pinnedValueIter T s₀ 1 V = V) : V s₀ = 0 ∧ ∀ s, T V s₀ + V s = T V s := by
  refine ⟨?_, fun s ↦ gain_add_eq_of_pinned_fixed (fun u ↦ ?_) s⟩
  · have h := congrFun hfix s₀
    simp only [pinnedValueIter_succ, pinnedValueIter_zero, sub_self] at h; exact h.symm
  · simpa only [pinnedValueIter_succ, pinnedValueIter_zero] using congrFun hfix u

end RelativeValueIteration

section SupNormDist
variable {S : Type*} [Fintype S] [Nonempty S]

/-- Supremum-norm distance $\max_{s \in S} |V(s) - W(s)|$ between value functions on a nonempty
finite state space. -/
def supNormDist (V W : S → ℝ) : ℝ :=
  Finset.univ.sup' Finset.univ_nonempty (fun s ↦ |V s - W s|)

lemma supNormDist_def (V W : S → ℝ) :
    supNormDist V W = Finset.univ.sup' Finset.univ_nonempty (fun s ↦ |V s - W s|) := (rfl)

/-- Pointwise absolute differences are bounded above by `supNormDist`. -/
lemma abs_sub_le_supNormDist (V W : S → ℝ) (s : S) : |V s - W s| ≤ supNormDist V W :=
  Finset.le_sup' (fun u ↦ |V u - W u|) (Finset.mem_univ s)

/-- Upper-bound characterization of `supNormDist`. -/
lemma supNormDist_le_iff (V W : S → ℝ) (c : ℝ) : supNormDist V W ≤ c ↔ ∀ s, |V s - W s| ≤ c :=
  ⟨fun h s ↦ (abs_sub_le_supNormDist V W s).trans h,
    fun h ↦ Finset.sup'_le Finset.univ_nonempty _ fun s _ ↦ h s⟩

/-- `supNormDist` is nonnegative. -/
lemma supNormDist_nonneg (V W : S → ℝ) : 0 ≤ supNormDist V W := by
  obtain ⟨s⟩ := ‹Nonempty S›; exact (abs_nonneg _).trans (abs_sub_le_supNormDist V W s)

@[simp] lemma supNormDist_self (V : S → ℝ) : supNormDist V V = 0 :=
  le_antisymm ((supNormDist_le_iff V V 0).mpr fun s ↦ by simp) (supNormDist_nonneg V V)

/-- Symmetry of `supNormDist`. -/
lemma supNormDist_comm (V W : S → ℝ) : supNormDist V W = supNormDist W V :=
  Finset.sup'_congr Finset.univ_nonempty rfl fun s _ ↦ abs_sub_comm (V s) (W s)

/-- Triangle inequality for `supNormDist`. -/
lemma supNormDist_triangle (U V W : S → ℝ) :
    supNormDist U W ≤ supNormDist U V + supNormDist V W :=
  (supNormDist_le_iff ..).mpr fun s ↦ (abs_sub_le (U s) (V s) (W s)).trans
    (add_le_add (abs_sub_le_supNormDist U V s) (abs_sub_le_supNormDist V W s))

/-- Definiteness of `supNormDist`: `supNormDist V W = 0` if and only if `V = W`. -/
lemma supNormDist_eq_zero_iff (V W : S → ℝ) : supNormDist V W = 0 ↔ V = W :=
  ⟨fun h ↦ funext fun s ↦ sub_eq_zero.mp (abs_nonpos_iff.mp (h ▸ abs_sub_le_supNormDist V W s)),
    fun h ↦ h ▸ supNormDist_self V⟩

end SupNormDist

/-! ### Section 5: Concave Resource Allocation (EQUI Optimality) & Concavity Gluing -/

section ConcaveAllocation

/-- Equal-share allocation `totalCores / n` for $n > 0$, totalized to $0$ when $n = 0$. -/
def equiShare (totalCores : ℝ) (n : ℕ) : ℝ := if n = 0 then 0 else totalCores / (n : ℝ)

lemma equiShare_def (totalCores : ℝ) (n : ℕ) :
    equiShare totalCores n = if n = 0 then 0 else totalCores / (n : ℝ) := (rfl)

@[simp, grind =] lemma equiShare_zero (totalCores : ℝ) : equiShare totalCores 0 = 0 := by
  simp [equiShare_def]

/-- For $n > 0$, `equiShare totalCores n` equals `totalCores / n`. -/
lemma equiShare_of_pos (totalCores : ℝ) {n : ℕ} (hn : 0 < n) :
    equiShare totalCores n = totalCores / (n : ℝ) := by simp [equiShare_def, hn.ne']

/-- Nonnegativity of `equiShare` for a nonnegative resource budget. -/
lemma equiShare_nonneg {totalCores : ℝ} (hC : 0 ≤ totalCores) (n : ℕ) :
    0 ≤ equiShare totalCores n := by rw [equiShare_def]; split_ifs <;> positivity

/-- For $n > 0$, $n$ equal shares sum back to the total resource budget. -/
lemma mul_equiShare_eq (totalCores : ℝ) {n : ℕ} (hn : 0 < n) :
    (n : ℝ) * equiShare totalCores n = totalCores := by
  rw [equiShare_of_pos _ hn]; exact mul_div_cancel₀ _ (Nat.cast_ne_zero.mpr hn.ne')

/-- Finite concave Jensen bound: for any function $s$ concave on $D \subseteq \mathbb{R}$ and any
nonempty finite family $(x_i)_{i \in t}$ in $D$,
$\sum_{i \in t} s(x_i) \le |t|\,s\bigl(|t|^{-1} \sum_{i \in t} x_i\bigr)$. -/
theorem sum_le_card_mul_of_concaveOn {ι : Type*} {t : Finset ι} (ht : t.Nonempty)
    {D : Set ℝ} {s : ℝ → ℝ} (hs : ConcaveOn ℝ D s) {x : ι → ℝ} (hx : ∀ i ∈ t, x i ∈ D) :
    ∑ i ∈ t, s (x i) ≤ (t.card : ℝ) * s ((∑ i ∈ t, x i) / (t.card : ℝ)) := by
  have hcard_pos : (0 : ℝ) < (t.card : ℝ) := Nat.cast_pos.mpr ht.card_pos
  have hsum_w : ∑ _i ∈ t, (t.card : ℝ)⁻¹ = 1 := by
    rw [Finset.sum_const, nsmul_eq_mul, mul_inv_cancel₀ hcard_pos.ne']
  have hjensen := hs.le_map_sum (t := t) (w := fun _ ↦ (t.card : ℝ)⁻¹) (p := x)
    (fun _ _ ↦ inv_nonneg.mpr hcard_pos.le) hsum_w hx
  simp only [smul_eq_mul, ← Finset.mul_sum] at hjensen
  simp_rw [← div_eq_inv_mul] at hjensen
  have hmul := mul_le_mul_of_nonneg_left hjensen hcard_pos.le
  rwa [mul_div_cancel₀ _ hcard_pos.ne'] at hmul

/-- Equal-share (EQUI) optimality for concave speedup curves on `Fin n`. -/
theorem sum_speedUp_le_card_mul_equi_of_concaveOn {D : Set ℝ} {s : ℝ → ℝ} (hs : ConcaveOn ℝ D s)
    {n : ℕ} (hn : 0 < n) {B : ℝ} {x : Fin n → ℝ} (hx : ∀ i, x i ∈ D)
    (hsum : ∑ i : Fin n, x i = B) : ∑ i : Fin n, s (x i) ≤ (n : ℝ) * s (B / (n : ℝ)) := by
  have hne : (Finset.univ : Finset (Fin n)).Nonempty := Finset.univ_nonempty_iff.mpr ⟨⟨0, hn⟩⟩
  simpa only [Finset.card_univ, Fintype.card_fin, hsum] using
    sum_le_card_mul_of_concaveOn hne hs (fun i _ ↦ hx i)

/-- Equal-share (EQUI) optimality phrased directly with `equiShare B n`. -/
theorem sum_speedUp_le_card_mul_equiShare_of_concaveOn {D : Set ℝ} {s : ℝ → ℝ}
    (hs : ConcaveOn ℝ D s) {n : ℕ} (hn : 0 < n) {B : ℝ} {x : Fin n → ℝ}
    (hx : ∀ i, x i ∈ D) (hsum : ∑ i : Fin n, x i = B) :
    ∑ i : Fin n, s (x i) ≤ (n : ℝ) * s (equiShare B n) := by
  rw [equiShare_of_pos B hn]; exact sum_speedUp_le_card_mul_equi_of_concaveOn hs hn hx hsum

private lemma concave_step_of_linear_on_Icc_zero_one {D : Set ℝ} {s : ℝ → ℝ}
    (hD_nonneg : D ⊆ Set.Ici (0 : ℝ)) (h1 : (1 : ℝ) ∈ D)
    (hlin : ∀ z ∈ Set.Icc (0 : ℝ) 1, s z = z) (hconc : ConcaveOn ℝ (D ∩ Set.Ici (1 : ℝ)) s)
    (hle : ∀ z ∈ D ∩ Set.Ici (1 : ℝ), s z ≤ z) {x y a b : ℝ} (hx : x ∈ D) (hy : y ∈ D)
    (hxy : x ≤ y) (ha : 0 ≤ a) (hb : 0 ≤ b) (hab : a + b = 1) :
    a * s x + b * s y ≤ s (a * x + b * y) := by
  have hx0 : 0 ≤ x := hD_nonneg hx; have hy0 : 0 ≤ y := hD_nonneg hy
  by_cases hy1 : y ≤ 1
  · rw [hlin x ⟨hx0, hxy.trans hy1⟩, hlin y ⟨hy0, hy1⟩,
      hlin (a * x + b * y) ⟨by nlinarith, by nlinarith⟩]
  · push Not at hy1
    by_cases hx1 : 1 ≤ x
    · simpa only [smul_eq_mul] using hconc.2 ⟨hx, hx1⟩ ⟨hy, hy1.le⟩ ha hb hab
    · push Not at hx1
      have hsx : s x = x := hlin x ⟨hx0, hx1.le⟩
      have hsy : s y ≤ y := hle y ⟨hy, hy1.le⟩
      set z : ℝ := a * x + b * y
      by_cases hz1 : z ≤ 1
      · rw [hlin z ⟨by dsimp [z]; nlinarith, hz1⟩, hsx]; dsimp [z]; nlinarith
      · push Not at hz1
        set α : ℝ := (z - 1) / (y - 1)
        have hy1_pos : 0 < y - 1 := by linarith
        have hα0 : 0 ≤ α := div_nonneg (by linarith) hy1_pos.le
        have hα_le_b : α ≤ b := by rw [div_le_iff₀ hy1_pos]; dsimp [z]; nlinarith
        have hz_eq : (1 - α) * 1 + α * y = z := by dsimp [α]; field_simp [hy1_pos.ne']; ring
        have hseg := hconc.2 ⟨h1, le_rfl⟩ ⟨hy, hy1.le⟩
          (sub_nonneg.mpr (hα_le_b.trans (by linarith))) hα0 (sub_add_cancel 1 α)
        simp only [smul_eq_mul] at hseg
        rw [hz_eq, hlin 1 ⟨zero_le_one, le_rfl⟩] at hseg
        have hlin_id : 1 - α + α * s y - (a * x + b * s y) = (b - α) * (y - s y) := by
          have hz_rel : 1 + α * (y - 1) = a * x + b * y := by linarith [hz_eq]
          nlinarith
        have hgap : 0 ≤ (b - α) * (y - s y) := mul_nonneg (by linarith) (by linarith)
        rw [hsx]; linarith

/-- General linear--concave gluing lemma on any convex $D \subseteq [0, \infty)$ with $1 \in D$. -/
theorem concaveOn_of_linear_on_Icc_zero_one {D : Set ℝ} {s : ℝ → ℝ}
    (hD_conv : Convex ℝ D) (hD_nonneg : D ⊆ Set.Ici (0 : ℝ)) (h1 : (1 : ℝ) ∈ D)
    (hlin : ∀ z ∈ Set.Icc (0 : ℝ) 1, s z = z)
    (hconc : ConcaveOn ℝ (D ∩ Set.Ici (1 : ℝ)) s)
    (hle : ∀ z ∈ D ∩ Set.Ici (1 : ℝ), s z ≤ z) : ConcaveOn ℝ D s := by
  refine ⟨hD_conv, fun x hx y hy a b ha hb hab ↦ ?_⟩
  simp only [smul_eq_mul]
  rcases le_total x y with hxy | hyx
  · exact concave_step_of_linear_on_Icc_zero_one hD_nonneg h1 hlin hconc hle hx hy hxy ha hb hab
  · have h := concave_step_of_linear_on_Icc_zero_one hD_nonneg h1 hlin hconc hle
      hy hx hyx hb ha (by linarith)
    rw [add_comm (b * y)] at h; linarith

/-- Concavity gluing on $[0, \infty)$: a function equal to the identity on $[0, 1]$, concave on
$[1, \infty)$, and bounded above by the identity on $[1, \infty)$ is concave on $[0, \infty)$. -/
theorem concaveOn_Ici_zero_of_linear_on_Icc_zero_one {s : ℝ → ℝ}
    (hlin : ∀ z ∈ Set.Icc (0 : ℝ) 1, s z = z)
    (hconc : ConcaveOn ℝ (Set.Ici (1 : ℝ)) s) (hle : ∀ z ∈ Set.Ici (1 : ℝ), s z ≤ z) :
    ConcaveOn ℝ (Set.Ici (0 : ℝ)) s := by
  have hinter : Set.Ici (0 : ℝ) ∩ Set.Ici (1 : ℝ) = Set.Ici (1 : ℝ) := by
    ext z; simp only [Set.mem_inter_iff, Set.mem_Ici, and_iff_right_iff_imp]; intro hz; linarith
  exact concaveOn_of_linear_on_Icc_zero_one (convex_Ici 0) (Set.Subset.refl _) zero_le_one
    hlin (hinter.symm ▸ hconc) (fun z hz ↦ hle z hz.2)

/-- Concavity gluing on $[0, c]$ for $c \ge 1$: a function equal to the identity on $[0, 1]$,
concave on $[1, c]$, and bounded above by the identity on $[1, c]$ is concave on $[0, c]$. -/
theorem concaveOn_Icc_of_linear_on_Icc_zero_one {c : ℝ} (hc : 1 ≤ c) {s : ℝ → ℝ}
    (hlin : ∀ z ∈ Set.Icc (0 : ℝ) 1, s z = z)
    (hconc : ConcaveOn ℝ (Set.Icc (1 : ℝ) c) s) (hle : ∀ z ∈ Set.Icc (1 : ℝ) c, s z ≤ z) :
    ConcaveOn ℝ (Set.Icc (0 : ℝ) c) s := by
  have hinter : Set.Icc (0 : ℝ) c ∩ Set.Ici (1 : ℝ) = Set.Icc (1 : ℝ) c := by
    ext z; simp only [Set.mem_inter_iff, Set.mem_Icc, Set.mem_Ici]
    exact ⟨fun ⟨⟨_, hzc⟩, hz1⟩ ↦ ⟨hz1, hzc⟩, fun ⟨hz1, hzc⟩ ↦ ⟨⟨by linarith, hzc⟩, hz1⟩⟩
  exact concaveOn_of_linear_on_Icc_zero_one (convex_Icc 0 c) (fun z hz ↦ hz.1)
    ⟨zero_le_one, hc⟩ hlin (hinter.symm ▸ hconc) (fun z hz ↦ hle z ⟨hz.2, hz.1.2⟩)

end ConcaveAllocation

/-! ### Section 6: Non-Vacuity and Non-Tautology Witnesses on `Fin 2` -/

section Witnesses

private def twoStateFlipRate (s t : Fin 2) : ℝ := if s = t then 0 else 1

private lemma outgoingRate_twoStateFlipRate (s : Fin 2) :
    outgoingRate twoStateFlipRate s = 1 := by
  fin_cases s <;> simp [outgoingRate_def, twoStateFlipRate]

/-- Positive witness for `IsNonnegOffDiag` on `Fin 2`. -/
theorem exists_isNonnegOffDiag_fin_two : ∃ Q : Fin 2 → Fin 2 → ℝ, IsNonnegOffDiag Q :=
  ⟨twoStateFlipRate, fun s t hst ↦ by simp [twoStateFlipRate, hst]⟩

/-- Negative witness for `IsNonnegOffDiag` on `Fin 2`. -/
theorem exists_not_isNonnegOffDiag_fin_two : ∃ Q : Fin 2 → Fin 2 → ℝ, ¬ IsNonnegOffDiag Q :=
  ⟨fun s t ↦ if s = t then 0 else -1, fun h ↦ by have := h 0 1 (by decide); simp at this; linarith⟩

/-- Positive witness for `IsUniformizationBound` on `Fin 2`. -/
theorem exists_isUniformizationBound_fin_two :
    ∃ (Q : Fin 2 → Fin 2 → ℝ) (ν : ℝ), IsUniformizationBound Q ν :=
  ⟨twoStateFlipRate, 1, zero_lt_one, fun s ↦ by rw [outgoingRate_twoStateFlipRate]⟩

/-- Negative witness for `IsUniformizationBound` on `Fin 2`. -/
theorem exists_not_isUniformizationBound_fin_two :
    ∃ (Q : Fin 2 → Fin 2 → ℝ) (ν : ℝ), ¬ IsUniformizationBound Q ν :=
  ⟨twoStateFlipRate, 0, fun h ↦ lt_irrefl 0 h.1⟩

/-- Positive witness for `IsRowStochasticKernel` on `Fin 2`. -/
theorem exists_isRowStochasticKernel_fin_two : ∃ P : Fin 2 → Fin 2 → ℝ, IsRowStochasticKernel P :=
  ⟨uniformizedMatrix twoStateFlipRate 1,
    isRowStochasticKernel_uniformizedMatrix (fun s t hst ↦ by simp [twoStateFlipRate, hst])
      ⟨zero_lt_one, fun s ↦ by rw [outgoingRate_twoStateFlipRate]⟩⟩

/-- Negative witness for `IsRowStochasticKernel` on `Fin 2`. -/
theorem exists_not_isRowStochasticKernel_fin_two :
    ∃ P : Fin 2 → Fin 2 → ℝ, ¬ IsRowStochasticKernel P :=
  ⟨fun _ _ ↦ 0, fun h ↦ by have h0 := h.2 0; simp at h0⟩

/-- Positive witness for `IsProbWeight` on `Fin 2`. -/
theorem exists_isProbWeight_fin_two : ∃ μ : Fin 2 → ℝ, IsProbWeight μ :=
  ⟨fun _ ↦ 1 / 2, fun _ ↦ by norm_num, by simp⟩

/-- Negative witness for `IsProbWeight` on `Fin 2`. -/
theorem exists_not_isProbWeight_fin_two : ∃ μ : Fin 2 → ℝ, ¬ IsProbWeight μ :=
  ⟨fun _ ↦ 0, fun h ↦ by have hsum := h.2; simp at hsum⟩

/-- Positive witness for `IsCTMCGlobalBalance` on `Fin 2`. -/
theorem exists_isCTMCGlobalBalance_fin_two :
    ∃ (Q : Fin 2 → Fin 2 → ℝ) (μ : Fin 2 → ℝ), IsCTMCGlobalBalance Q μ :=
  ⟨twoStateFlipRate, fun _ ↦ 1 / 2, ⟨fun _ ↦ by norm_num, by simp⟩,
    fun t ↦ by rw [outgoingRate_twoStateFlipRate]; fin_cases t <;> simp [twoStateFlipRate]⟩

/-- Negative witness for `IsCTMCGlobalBalance` on `Fin 2`. -/
theorem exists_not_isCTMCGlobalBalance_fin_two :
    ∃ (Q : Fin 2 → Fin 2 → ℝ) (μ : Fin 2 → ℝ), ¬ IsCTMCGlobalBalance Q μ :=
  ⟨twoStateFlipRate, fun s ↦ if s = 0 then 1 else 0, fun h ↦ by
    have h0 := h.2 0; rw [outgoingRate_twoStateFlipRate] at h0; simp [twoStateFlipRate] at h0⟩

/-- Positive witness for `IsDTMCStationary` on `Fin 2`. -/
theorem exists_isDTMCStationary_fin_two :
    ∃ (P : Fin 2 → Fin 2 → ℝ) (μ : Fin 2 → ℝ), IsDTMCStationary P μ := by
  obtain ⟨Q, μ, hbal⟩ := exists_isCTMCGlobalBalance_fin_two
  exact ⟨uniformizedMatrix Q 1, μ,
    (isDTMCStationary_uniformizedMatrix_iff_isCTMCGlobalBalance Q one_ne_zero μ).mpr hbal⟩

/-- Negative witness for `IsDTMCStationary` on `Fin 2`. -/
theorem exists_not_isDTMCStationary_fin_two :
    ∃ (P : Fin 2 → Fin 2 → ℝ) (μ : Fin 2 → ℝ), ¬ IsDTMCStationary P μ :=
  ⟨uniformizedMatrix twoStateFlipRate 1, fun s ↦ if s = 0 then 1 else 0, fun h ↦ by
    have hbal := (isDTMCStationary_uniformizedMatrix_iff_isCTMCGlobalBalance
      twoStateFlipRate one_ne_zero _).mp h
    have h0 := hbal.2 0; rw [outgoingRate_twoStateFlipRate] at h0; simp [twoStateFlipRate] at h0⟩

/-- Positive witness for `IsOptimalCostPolicy` on `Fin 2`. -/
theorem exists_isOptimalCostPolicy_fin_two :
    ∃ (costFn : Fin 2 → ℝ) (πStar : Fin 2), IsOptimalCostPolicy costFn πStar :=
  ⟨fun i ↦ (i : ℝ), 0, fun i ↦ by fin_cases i <;> norm_num⟩

/-- Negative witness for `IsOptimalCostPolicy` on `Fin 2`. -/
theorem exists_not_isOptimalCostPolicy_fin_two :
    ∃ (costFn : Fin 2 → ℝ) (πStar : Fin 2), ¬ IsOptimalCostPolicy costFn πStar :=
  ⟨fun i ↦ (i : ℝ), 1, fun h ↦ by have h0 := h 0; norm_num at h0⟩

/-- Positive witness for `IsDiscreteAvgBellmanSol` on `Fin 2`. -/
theorem exists_isDiscreteAvgBellmanSol_fin_two :
    ∃ (cost : Fin 2 → ℝ) (P_act : Fin 2 → Fin 2 → Fin 2 → ℝ) (J : ℝ) (V : Fin 2 → ℝ),
      IsDiscreteAvgBellmanSol cost P_act J V :=
  ⟨fun _ ↦ 1, fun s _ t ↦ uniformizedMatrix twoStateFlipRate 1 s t, 1, fun _ ↦ 0, fun _ ↦ by simp⟩

/-- Negative witness for `IsDiscreteAvgBellmanSol` on `Fin 2`. -/
theorem exists_not_isDiscreteAvgBellmanSol_fin_two :
    ∃ (cost : Fin 2 → ℝ) (P_act : Fin 2 → Fin 2 → Fin 2 → ℝ) (J : ℝ) (V : Fin 2 → ℝ),
      ¬ IsDiscreteAvgBellmanSol cost P_act J V :=
  ⟨fun _ ↦ 1, fun s _ t ↦ uniformizedMatrix twoStateFlipRate 1 s t, 0, fun _ ↦ 0,
    fun h ↦ by have h0 := (h 0).2; simp at h0⟩

/-- Positive witness for `IsRateDiffAvgBellmanSol` on `Fin 2`. -/
theorem exists_isRateDiffAvgBellmanSol_fin_two :
    ∃ (cost : Fin 2 → ℝ) (Q_act : Fin 2 → Fin 2 → Fin 2 → ℝ) (J : ℝ) (V : Fin 2 → ℝ),
      IsRateDiffAvgBellmanSol cost Q_act J V :=
  ⟨fun _ ↦ 1, fun s _ t ↦ twoStateFlipRate s t, 1, fun _ ↦ 0, fun _ ↦ by simp [rateDiffSum_def]⟩

/-- Negative witness for `IsRateDiffAvgBellmanSol` on `Fin 2`. -/
theorem exists_not_isRateDiffAvgBellmanSol_fin_two :
    ∃ (cost : Fin 2 → ℝ) (Q_act : Fin 2 → Fin 2 → Fin 2 → ℝ) (J : ℝ) (V : Fin 2 → ℝ),
      ¬ IsRateDiffAvgBellmanSol cost Q_act J V :=
  ⟨fun _ ↦ 1, fun s _ t ↦ twoStateFlipRate s t, 0, fun _ ↦ 0,
    fun h ↦ by have h0 := (h 0).2; simp [rateDiffSum_def] at h0⟩

/-- Positive witness for `IsDecomposedAvgBellmanSol` on `Fin 2`. -/
theorem exists_isDecomposedAvgBellmanSol_fin_two :
    ∃ (cost : Fin 2 → ℝ) (Q_arr : Fin 2 → Fin 2 → ℝ) (Q_dep : Fin 2 → Fin 2 → Fin 2 → ℝ)
      (J : ℝ) (V : Fin 2 → ℝ), IsDecomposedAvgBellmanSol cost Q_arr Q_dep J V :=
  ⟨fun _ ↦ 1, fun s t ↦ if s = 0 ∧ t = 1 then 1 else 0,
    fun s _ t ↦ if s = 1 ∧ t = 0 then 1 else 0, 1, fun _ ↦ 0,
    fun _ ↦ by simp [arrivalBellmanOp_def, departureBellmanOp_def, rateDiffSum_def]⟩

/-- Negative witness for `IsDecomposedAvgBellmanSol` on `Fin 2`. -/
theorem exists_not_isDecomposedAvgBellmanSol_fin_two :
    ∃ (cost : Fin 2 → ℝ) (Q_arr : Fin 2 → Fin 2 → ℝ) (Q_dep : Fin 2 → Fin 2 → Fin 2 → ℝ)
      (J : ℝ) (V : Fin 2 → ℝ), ¬ IsDecomposedAvgBellmanSol cost Q_arr Q_dep J V :=
  ⟨fun _ ↦ 1, fun s t ↦ if s = 0 ∧ t = 1 then 1 else 0,
    fun s _ t ↦ if s = 1 ∧ t = 0 then 1 else 0, 0, fun _ ↦ 0, fun h ↦ by
      have h0 := (h 0).2
      simp [arrivalBellmanOp_def, departureBellmanOp_def, rateDiffSum_def] at h0⟩

end Witnesses

end ProbabilityTheory
