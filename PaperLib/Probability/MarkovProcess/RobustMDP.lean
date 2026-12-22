module

public import Mathlib.Analysis.Normed.Lp.PiLp
public import Mathlib.Data.Matrix.Basic
public import Mathlib.LinearAlgebra.Matrix.NonsingularInverse
public import Mathlib.LinearAlgebra.Matrix.Stochastic
public import Mathlib.Topology.Algebra.InfiniteSum.Defs
public import Mathlib.Topology.MetricSpace.Contracting
public import TauCeti.Analysis.Convex.StdSimplex.ProbabilitySimplex

import Mathlib.Analysis.Normed.Operator.ContinuousLinearMap
import Mathlib.Analysis.SpecificLimits.Normed
import Mathlib.LinearAlgebra.Matrix.ToLin
import Mathlib.Topology.Algebra.InfiniteSum.Module
import Mathlib.Topology.Order.Compact

/-!
# Discounted Rectangular Robust Markov Decision Processes

This module develops the theory of discounted $(s, a)$-rectangular Robust Markov Decision
Processes (RMDPs) and Robust Markov Chains (RMCs) over finite state spaces under standard
Lean axioms.

Given a finite state space `S`, an action space `A`, a per-step cost vector `c : S → ℝ`,
and compact nonempty rectangular uncertainty sets `P(s, a) ⊆ TauCeti.simplex S` of probability
distributions on `S`, the robust Bellman optimality operator maps `v : S → ℝ` to
`(T v) s = c s + γ * ⨅ a, sSup ((· ⬝ᵥ v) '' P(s, a))`. For discount factor `γ ∈ [0, 1)`,
`T` is monotone and `γ`-contractive in the supremum norm on `S → ℝ`, admitting a unique
fixed point `v*` that bounds every agent policy value from below (for RMDPs) and every
adversary policy value from above (for RMCs). Furthermore, exact policy evaluation resolves
via the invertible stochastic resolvent `(1 - γ • P)⁻¹ *ᵥ c = ∑' k, γ ^ k • ((P ^ k) *ᵥ c)`
for `P ∈ Matrix.rowStochastic ℝ S`, and robust policy iteration converges monotonically and
geometrically at rate `γ ^ t`.

## Main definitions

* `PaperLib.MarkovDecision.discountedValue`: infinite-horizon discounted Markov chain value
  `∑' k : ℕ, (γ ^ k) • ((P ^ k) *ᵥ c)`.
* `PaperLib.MarkovDecision.worstCaseExpect`: worst-case expected value `sup_{p ∈ U} p ⬝ᵥ v`.
* `PaperLib.MarkovDecision.RobustMarkovChain`: discounted robust Markov chains over a finite
  state space `S` with compact nonempty state-wise uncertainty sets in `TauCeti.simplex S`.
* `PaperLib.MarkovDecision.RobustMDP`: discounted $(s, a)$-rectangular robust Markov decision
  processes over finite state and action spaces.

## Main results

* `PaperLib.MarkovDecision.isUnit_one_sub_smul_of_mem_rowStochastic`: `1 - γ • P` is invertible
  for `0 ≤ γ < 1` and `P ∈ Matrix.rowStochastic ℝ S`.
* `PaperLib.MarkovDecision.le_of_one_sub_smul_mulVec_le`: discrete maximum principle (inverse
  positivity) `(1 - γ • P) *ᵥ u ≤ (1 - γ • P) *ᵥ v → u ≤ v`.
* `PaperLib.MarkovDecision.RobustMarkovChain.contractingWith_bellmanOp`: the robust Markov
  chain Bellman operator is `γ`-contractive in the supremum norm.
* `PaperLib.MarkovDecision.RobustMarkovChain.norm_policyIteration_sub_optimalValue_le`:
  monotonicity and `γ ^ t` convergence of adversary policy iteration on RMCs.
* `PaperLib.MarkovDecision.RobustMDP.contractingWith_bellmanOp`: the $(s, a)$-rectangular
  RMDP Bellman operator is `γ`-contractive in the supremum norm.
* `PaperLib.MarkovDecision.RobustMDP.norm_policyIteration_sub_optimalValue_le`:
  antitonicity and `γ ^ t` convergence of agent policy iteration on RMDPs.

## References

* M. L. Puterman, *Markov Decision Processes: Discrete Stochastic Dynamic Programming*,
  Wiley Series in Probability and Statistics, John Wiley & Sons, 1994, ISBN 978-0-471-61977-2.
* G. N. Iyengar, *Robust dynamic programming*, Mathematics of Operations Research 30(2),
  257–280, 2005, doi:10.1287/moor.1040.0129.
* A. Nilim and L. El Ghaoui, *Robust control of Markov decision processes with uncertain
  transition matrices*, Operations Research 53(5), 780–798, 2005, doi:10.1287/opre.1050.0216.
* Ali Asadi, Krishnendu Chatterjee, Alipasha Montaseri, Ali Shafiee, *On the Complexity of
  Discounted Robust MDPs with $L_p$ Uncertainty Sets*, arXiv:2605.07459 (2026) (source licensed
  under CC BY 4.0).
-/

public section

universe u v

namespace PaperLib.MarkovDecision

open Filter Finset Matrix Topology

section SimplexAndStochastic

variable {S : Type u} [Fintype S]

/-- For any probability distribution `p ∈ TauCeti.simplex S`, the inner product `p ⬝ᵥ v` is
bounded in magnitude by `‖v‖`. -/
theorem abs_dotProduct_le_norm_of_mem_simplex {p : S → ℝ} (hp : p ∈ TauCeti.simplex S)
    (v : S → ℝ) : |p ⬝ᵥ v| ≤ ‖v‖ := by
  have hp' := TauCeti.mem_simplex_iff.mp hp
  calc
    |p ⬝ᵥ v| = |∑ s, p s * v s| := rfl
    _ ≤ ∑ s, |p s * v s| := abs_sum_le_sum_abs _ _
    _ = ∑ s, p s * |v s| := by
      refine sum_congr rfl fun s _ ↦ ?_
      rw [abs_mul, abs_of_nonneg (hp'.1 s)]
    _ ≤ ∑ s, p s * ‖v‖ := by
      gcongr with s
      · exact hp'.1 s
      · simpa only [Real.norm_eq_abs] using norm_le_pi_norm v s
    _ = (∑ s, p s) * ‖v‖ := (sum_mul univ p ‖v‖).symm
    _ = ‖v‖ := by rw [hp'.2, one_mul]

/-- Monotonicity of expectation under a probability distribution `p ∈ TauCeti.simplex S`. -/
@[gcongr]
theorem dotProduct_mono_of_mem_simplex {p : S → ℝ} (hp : p ∈ TauCeti.simplex S) {u v : S → ℝ}
    (huv : u ≤ v) : p ⬝ᵥ u ≤ p ⬝ᵥ v := by
  have hp' := TauCeti.mem_simplex_iff.mp hp
  change ∑ s, p s * u s ≤ ∑ s, p s * v s
  gcongr with s
  · exact hp'.1 s
  · exact huv s

/-- A row-stochastic matrix is nonexpansive (`‖P *ᵥ v‖ ≤ ‖v‖`) in the `ℓ_∞` norm. -/
theorem norm_mulVec_le_of_mem_rowStochastic [DecidableEq S] {P : Matrix S S ℝ}
    (hP : P ∈ Matrix.rowStochastic ℝ S) (v : S → ℝ) : ‖P *ᵥ v‖ ≤ ‖v‖ := by
  rw [pi_norm_le_iff_of_nonneg (norm_nonneg v)]
  intro s
  have hrow : P s ∈ TauCeti.simplex S := TauCeti.mem_simplex_iff.mpr
    ⟨fun s' ↦ Matrix.nonneg_of_mem_rowStochastic hP, Matrix.sum_row_of_mem_rowStochastic hP s⟩
  simpa only [Real.norm_eq_abs, mulVec] using abs_dotProduct_le_norm_of_mem_simplex hrow v

/-- Monotonicity of `P *ᵥ ·` for row-stochastic `P ∈ Matrix.rowStochastic ℝ S`. -/
@[gcongr]
theorem mulVec_mono_of_mem_rowStochastic [DecidableEq S] {P : Matrix S S ℝ}
    (hP : P ∈ Matrix.rowStochastic ℝ S) {u v : S → ℝ} (huv : u ≤ v) : P *ᵥ u ≤ P *ᵥ v := by
  intro s
  have hrow : P s ∈ TauCeti.simplex S := TauCeti.mem_simplex_iff.mpr
    ⟨fun s' ↦ Matrix.nonneg_of_mem_rowStochastic hP, Matrix.sum_row_of_mem_rowStochastic hP s⟩
  exact dotProduct_mono_of_mem_simplex hrow huv

/-- **Discrete maximum principle (inverse positivity)** for `1 - γ • P`: if `0 ≤ γ < 1` and
`P ∈ Matrix.rowStochastic ℝ S`, then `(1 - γ • P) *ᵥ u ≤ (1 - γ • P) *ᵥ v` implies `u ≤ v`. -/
theorem le_of_one_sub_smul_mulVec_le [DecidableEq S] {P : Matrix S S ℝ}
    (hP : P ∈ Matrix.rowStochastic ℝ S) {γ : ℝ} (hγ₀ : 0 ≤ γ) (hγ₁ : γ < 1) {u v : S → ℝ}
    (h : (1 - γ • P) *ᵥ u ≤ (1 - γ • P) *ᵥ v) : u ≤ v := by
  intro s
  by_contra hlt
  push Not at hlt
  have hne : (univ : Finset S).Nonempty := ⟨s, mem_univ s⟩
  obtain ⟨s₀, -, hs₀⟩ := exists_max_image univ (fun s' ↦ u s' - v s') hne
  have hpos : 0 < u s₀ - v s₀ := lt_of_lt_of_le (sub_pos.mpr hlt) (hs₀ s (mem_univ s))
  have hPv : (P *ᵥ (u - v)) s₀ ≤ u s₀ - v s₀ := by
    calc
      (P *ᵥ (u - v)) s₀ = ∑ s', P s₀ s' * (u s' - v s') := rfl
      _ ≤ ∑ s', P s₀ s' * (u s₀ - v s₀) :=
        sum_le_sum fun s' _ ↦ mul_le_mul_of_nonneg_left (hs₀ s' (mem_univ s'))
          (Matrix.nonneg_of_mem_rowStochastic hP)
      _ = (∑ s', P s₀ s') * (u s₀ - v s₀) := (sum_mul univ (P s₀) _).symm
      _ = u s₀ - v s₀ := by rw [Matrix.sum_row_of_mem_rowStochastic hP s₀, one_mul]
  have hrow := h s₀
  have hexp : ∀ w : S → ℝ, ((1 - γ • P) *ᵥ w) s₀ = w s₀ - γ * (P *ᵥ w) s₀ := by
    intro w
    simp [sub_mulVec, one_mulVec, smul_mulVec]
  rw [hexp u, hexp v] at hrow
  have hdiff : u s₀ - v s₀ ≤ γ * (P *ᵥ (u - v)) s₀ := by
    rw [mulVec_sub, Pi.sub_apply]
    linarith
  have hstrict : γ * (P *ᵥ (u - v)) s₀ < u s₀ - v s₀ := by
    calc
      γ * (P *ᵥ (u - v)) s₀ ≤ γ * (u s₀ - v s₀) :=
        mul_le_mul_of_nonneg_left hPv hγ₀
      _ < 1 * (u s₀ - v s₀) := mul_lt_mul_of_pos_right hγ₁ hpos
      _ = u s₀ - v s₀ := one_mul _
  linarith

/-- Nonnegativity preservation under the resolvent equation: `(1 - γ • P) *ᵥ v ≥ 0 → v ≥ 0`. -/
theorem nonneg_of_one_sub_smul_mulVec_nonneg [DecidableEq S] {P : Matrix S S ℝ}
    (hP : P ∈ Matrix.rowStochastic ℝ S) {γ : ℝ} (hγ₀ : 0 ≤ γ) (hγ₁ : γ < 1) {v : S → ℝ}
    (hv : 0 ≤ (1 - γ • P) *ᵥ v) : 0 ≤ v := by
  have h0 : (1 - γ • P) *ᵥ (0 : S → ℝ) = 0 := mulVec_zero _
  exact le_of_one_sub_smul_mulVec_le hP hγ₀ hγ₁ (h0.symm ▸ hv)

/-- Contraction estimate `‖v‖ ≤ ‖(1 - γ • P) *ᵥ v‖ / (1 - γ)` for row-stochastic `P`. -/
theorem norm_le_div_one_sub_mul_norm_mulVec [DecidableEq S] {P : Matrix S S ℝ}
    (hP : P ∈ Matrix.rowStochastic ℝ S) {γ : ℝ} (hγ₀ : 0 ≤ γ) (hγ₁ : γ < 1) (v : S → ℝ) :
    ‖v‖ ≤ ‖(1 - γ • P) *ᵥ v‖ / (1 - γ) := by
  have h1 : 0 < 1 - γ := sub_pos.mpr hγ₁
  rw [le_div_iff₀ h1]
  have hid : v = (1 - γ • P) *ᵥ v + γ • (P *ᵥ v) := by
    simp [sub_mulVec, one_mulVec, smul_mulVec]
  have htri : ‖v‖ ≤ ‖(1 - γ • P) *ᵥ v‖ + ‖γ • (P *ᵥ v)‖ := by
    conv_lhs => rw [hid]
    exact norm_add_le _ _
  have hsmul : ‖γ • (P *ᵥ v)‖ ≤ γ * ‖v‖ := by
    rw [norm_smul, Real.norm_of_nonneg hγ₀]
    exact mul_le_mul_of_nonneg_left (norm_mulVec_le_of_mem_rowStochastic hP v) hγ₀
  linarith

/-- For `0 ≤ γ < 1` and `P ∈ Matrix.rowStochastic ℝ S`, the matrix `1 - γ • P` is invertible. -/
theorem isUnit_one_sub_smul_of_mem_rowStochastic [DecidableEq S] {P : Matrix S S ℝ}
    (hP : P ∈ Matrix.rowStochastic ℝ S) {γ : ℝ} (hγ₀ : 0 ≤ γ) (hγ₁ : γ < 1) :
    IsUnit (1 - γ • P) := by
  rw [← mulVec_injective_iff_isUnit]
  intro u v huv
  exact le_antisymm
    (le_of_one_sub_smul_mulVec_le hP hγ₀ hγ₁ huv.le)
    (le_of_one_sub_smul_mulVec_le hP hγ₀ hγ₁ huv.ge)

/-- Left-Right cancellation `(1 - γ • P) * (1 - γ • P)⁻¹ = 1` for row-stochastic `P`. -/
theorem mul_nonsing_inv_one_sub_smul_of_mem_rowStochastic [DecidableEq S] {P : Matrix S S ℝ}
    (hP : P ∈ Matrix.rowStochastic ℝ S) {γ : ℝ} (hγ₀ : 0 ≤ γ) (hγ₁ : γ < 1) :
    (1 - γ • P) * (1 - γ • P)⁻¹ = 1 :=
  mul_nonsing_inv (1 - γ • P)
    ((isUnit_iff_isUnit_det _).mp (isUnit_one_sub_smul_of_mem_rowStochastic hP hγ₀ hγ₁))

/-- Right-Left cancellation `(1 - γ • P)⁻¹ * (1 - γ • P) = 1` for row-stochastic `P`. -/
theorem nonsing_inv_mul_one_sub_smul_of_mem_rowStochastic [DecidableEq S] {P : Matrix S S ℝ}
    (hP : P ∈ Matrix.rowStochastic ℝ S) {γ : ℝ} (hγ₀ : 0 ≤ γ) (hγ₁ : γ < 1) :
    (1 - γ • P)⁻¹ * (1 - γ • P) = 1 :=
  nonsing_inv_mul (1 - γ • P)
    ((isUnit_iff_isUnit_det _).mp (isUnit_one_sub_smul_of_mem_rowStochastic hP hγ₀ hγ₁))

/-- Monotonicity of `(1 - γ • P)⁻¹ *ᵥ ·` on `S → ℝ` (equivalent to entrywise nonnegativity of
`(1 - γ • P)⁻¹`). -/
@[gcongr]
theorem one_sub_smul_inv_mulVec_mono [DecidableEq S] {P : Matrix S S ℝ}
    (hP : P ∈ Matrix.rowStochastic ℝ S) {γ : ℝ} (hγ₀ : 0 ≤ γ) (hγ₁ : γ < 1) {u v : S → ℝ}
    (huv : u ≤ v) : (1 - γ • P)⁻¹ *ᵥ u ≤ (1 - γ • P)⁻¹ *ᵥ v := by
  apply le_of_one_sub_smul_mulVec_le hP hγ₀ hγ₁
  rw [mulVec_mulVec, mul_nonsing_inv_one_sub_smul_of_mem_rowStochastic hP hγ₀ hγ₁, one_mulVec,
    mulVec_mulVec, mul_nonsing_inv_one_sub_smul_of_mem_rowStochastic hP hγ₀ hγ₁, one_mulVec]
  exact huv

/-- Nonnegativity of `(1 - γ • P)⁻¹ *ᵥ u` for nonnegative `u`. -/
theorem one_sub_smul_inv_mulVec_nonneg [DecidableEq S] {P : Matrix S S ℝ}
    (hP : P ∈ Matrix.rowStochastic ℝ S) {γ : ℝ} (hγ₀ : 0 ≤ γ) (hγ₁ : γ < 1) {u : S → ℝ}
    (hu : 0 ≤ u) : 0 ≤ (1 - γ • P)⁻¹ *ᵥ u := by
  simpa only [mulVec_zero] using one_sub_smul_inv_mulVec_mono hP hγ₀ hγ₁ hu

/-- Supremum-norm bound `‖(1 - γ • P)⁻¹ *ᵥ u‖ ≤ ‖u‖ / (1 - γ)` for row-stochastic `P`. -/
theorem norm_one_sub_smul_inv_mulVec_le [DecidableEq S] {P : Matrix S S ℝ}
    (hP : P ∈ Matrix.rowStochastic ℝ S) {γ : ℝ} (hγ₀ : 0 ≤ γ) (hγ₁ : γ < 1) (u : S → ℝ) :
    ‖(1 - γ • P)⁻¹ *ᵥ u‖ ≤ ‖u‖ / (1 - γ) := by
  have h := norm_le_div_one_sub_mul_norm_mulVec hP hγ₀ hγ₁ ((1 - γ • P)⁻¹ *ᵥ u)
  rwa [mulVec_mulVec, mul_nonsing_inv_one_sub_smul_of_mem_rowStochastic hP hγ₀ hγ₁,
    one_mulVec] at h

/-- Infinite-horizon discounted cost vector `∑' k : ℕ, (γ ^ k) • ((P ^ k) *ᵥ c)` of a Markov
chain with transition matrix `P` and cost vector `c`. -/
@[expose]
noncomputable def discountedValue [DecidableEq S] (P : Matrix S S ℝ) (γ : ℝ) (c : S → ℝ) :
    S → ℝ :=
  ∑' k : ℕ, (γ ^ k) • ((P ^ k) *ᵥ c)

/-- Summability of the discounted trajectory series for `0 ≤ γ < 1` and row-stochastic `P`. -/
theorem summable_discounted_term [DecidableEq S] {P : Matrix S S ℝ}
    (hP : P ∈ Matrix.rowStochastic ℝ S) {γ : ℝ} (hγ₀ : 0 ≤ γ) (hγ₁ : γ < 1) (c : S → ℝ) :
    Summable (fun k : ℕ ↦ (γ ^ k) • ((P ^ k) *ᵥ c)) := by
  refine Summable.of_norm_bounded ((summable_geometric_of_lt_one hγ₀ hγ₁).mul_right ‖c‖) fun k ↦ ?_
  rw [norm_smul, Real.norm_of_nonneg (pow_nonneg hγ₀ k)]
  exact mul_le_mul_of_nonneg_left
    (norm_mulVec_le_of_mem_rowStochastic ((Matrix.rowStochastic ℝ S).pow_mem hP k) c)
    (pow_nonneg hγ₀ k)

/-- The infinite-horizon discounted value satisfies the linear Bellman equation
`v = c + γ • (P *ᵥ v)`. -/
theorem discountedValue_bellman [DecidableEq S] {P : Matrix S S ℝ}
    (hP : P ∈ Matrix.rowStochastic ℝ S) {γ : ℝ} (hγ₀ : 0 ≤ γ) (hγ₁ : γ < 1) (c : S → ℝ) :
    discountedValue P γ c = c + γ • (P *ᵥ discountedValue P γ c) := by
  have hsum := summable_discounted_term hP hγ₀ hγ₁ c
  conv_lhs =>
    unfold discountedValue
    rw [hsum.tsum_eq_zero_add]
  simp only [pow_zero, one_smul, one_mulVec]
  congr 1
  let hlin : (S → ℝ) →L[ℝ] (S → ℝ) :=
    (γ • P.mulVecLin).mkContinuous |γ| (fun v ↦ by
      simp only [LinearMap.smul_apply, mulVecLin_apply, norm_smul, Real.norm_eq_abs]
      exact mul_le_mul_of_nonneg_left (norm_mulVec_le_of_mem_rowStochastic hP v) (abs_nonneg γ))
  have hmap := hlin.map_tsum hsum
  change (∑' k : ℕ, (γ ^ (k + 1)) • ((P ^ (k + 1)) *ᵥ c)) =
    hlin (∑' k : ℕ, (γ ^ k) • ((P ^ k) *ᵥ c))
  rw [hmap]
  refine tsum_congr fun k ↦ ?_
  simp [hlin, pow_succ', Matrix.mulVec_mulVec, smul_smul, mul_comm γ]

/-- The infinite-horizon discounted value coincides with the matrix resolvent formula
`(1 - γ • P)⁻¹ *ᵥ c`. -/
theorem discountedValue_eq_resolvent [DecidableEq S] {P : Matrix S S ℝ}
    (hP : P ∈ Matrix.rowStochastic ℝ S) {γ : ℝ} (hγ₀ : 0 ≤ γ) (hγ₁ : γ < 1) (c : S → ℝ) :
    discountedValue P γ c = (1 - γ • P)⁻¹ *ᵥ c := by
  have hb := discountedValue_bellman hP hγ₀ hγ₁ c
  have heq : (1 - γ • P) *ᵥ discountedValue P γ c = c := by
    ext s
    have hbs := congr_fun hb s
    simp only [sub_mulVec, one_mulVec, smul_mulVec, Pi.sub_apply, Pi.add_apply, Pi.smul_apply,
      smul_eq_mul] at hbs ⊢
    linarith
  calc
    discountedValue P γ c = ((1 - γ • P)⁻¹ * (1 - γ • P)) *ᵥ discountedValue P γ c := by
      rw [nonsing_inv_mul_one_sub_smul_of_mem_rowStochastic hP hγ₀ hγ₁, one_mulVec]
    _ = (1 - γ • P)⁻¹ *ᵥ ((1 - γ • P) *ᵥ discountedValue P γ c) := (mulVec_mulVec _ _ _).symm
    _ = (1 - γ • P)⁻¹ *ᵥ c := by rw [heq]

/-- Uniqueness of solutions to the linear Markov Bellman equation `v = c + γ • (P *ᵥ v)`. -/
theorem eq_discountedValue_of_bellman [DecidableEq S] {P : Matrix S S ℝ}
    (hP : P ∈ Matrix.rowStochastic ℝ S) {γ : ℝ} (hγ₀ : 0 ≤ γ) (hγ₁ : γ < 1) {c v : S → ℝ}
    (hv : v = c + γ • (P *ᵥ v)) : v = discountedValue P γ c := by
  rw [discountedValue_eq_resolvent hP hγ₀ hγ₁ c]
  have heq : (1 - γ • P) *ᵥ v = c := by
    ext s
    have hvs := congr_fun hv s
    simp only [sub_mulVec, one_mulVec, smul_mulVec, Pi.sub_apply, Pi.add_apply, Pi.smul_apply,
      smul_eq_mul] at hvs ⊢
    linarith
  calc
    v = ((1 - γ • P)⁻¹ * (1 - γ • P)) *ᵥ v := by
      rw [nonsing_inv_mul_one_sub_smul_of_mem_rowStochastic hP hγ₀ hγ₁, one_mulVec]
    _ = (1 - γ • P)⁻¹ *ᵥ ((1 - γ • P) *ᵥ v) := (mulVec_mulVec _ _ _).symm
    _ = (1 - γ • P)⁻¹ *ᵥ c := by rw [heq]

/-- Resolvent difference identity `(1 - γ • P)⁻¹ *ᵥ c - (1 - γ • Q)⁻¹ *ᵥ c =
γ • ((1 - γ • P)⁻¹ *ᵥ ((P - Q) *ᵥ ((1 - γ • Q)⁻¹ *ᵥ c)))`. -/
theorem resolvent_sub_resolvent [DecidableEq S] {P Q : Matrix S S ℝ}
    (hP : P ∈ Matrix.rowStochastic ℝ S) (hQ : Q ∈ Matrix.rowStochastic ℝ S) {γ : ℝ}
    (hγ₀ : 0 ≤ γ) (hγ₁ : γ < 1) (c : S → ℝ) :
    (1 - γ • P)⁻¹ *ᵥ c - (1 - γ • Q)⁻¹ *ᵥ c =
      γ • ((1 - γ • P)⁻¹ *ᵥ ((P - Q) *ᵥ ((1 - γ • Q)⁻¹ *ᵥ c))) := by
  set vQ := (1 - γ • Q)⁻¹ *ᵥ c
  have hvQ : (1 - γ • Q) *ᵥ vQ = c := by
    rw [mulVec_mulVec, mul_nonsing_inv_one_sub_smul_of_mem_rowStochastic hQ hγ₀ hγ₁, one_mulVec]
  have hdiff : c - (1 - γ • P) *ᵥ vQ = γ • ((P - Q) *ᵥ vQ) := by
    rw [← hvQ]
    ext s
    simp only [Pi.sub_apply, sub_mulVec, one_mulVec, smul_mulVec, Pi.smul_apply, smul_eq_mul]
    ring
  calc
    (1 - γ • P)⁻¹ *ᵥ c - vQ
      = (1 - γ • P)⁻¹ *ᵥ c - (1 - γ • P)⁻¹ *ᵥ ((1 - γ • P) *ᵥ vQ) := by
        rw [mulVec_mulVec, nonsing_inv_mul_one_sub_smul_of_mem_rowStochastic hP hγ₀ hγ₁, one_mulVec]
    _ = (1 - γ • P)⁻¹ *ᵥ (c - (1 - γ • P) *ᵥ vQ) := (mulVec_sub _ _ _).symm
    _ = (1 - γ • P)⁻¹ *ᵥ (γ • ((P - Q) *ᵥ vQ)) := by rw [hdiff]
    _ = γ • ((1 - γ • P)⁻¹ *ᵥ ((P - Q) *ᵥ vQ)) := mulVec_smul _ _ _

end SimplexAndStochastic

section SupportFunction

variable {S : Type u} [Fintype S]

/-- Worst-case expected value `sup_{p ∈ U} p ⬝ᵥ v` over a compact nonempty uncertainty set
`U ⊆ TauCeti.simplex S`. -/
@[expose]
noncomputable def worstCaseExpect (U : Set (S → ℝ)) (v : S → ℝ) : ℝ :=
  sSup ((fun p : S → ℝ ↦ p ⬝ᵥ v) '' U)

private theorem continuous_dotProduct_left (v : S → ℝ) : Continuous (fun p : S → ℝ ↦ p ⬝ᵥ v) := by
  unfold dotProduct
  fun_prop

/-- Attainment of the supremum `worstCaseExpect U v` on any compact nonempty `U`. -/
theorem exists_mem_worstCaseExpect {U : Set (S → ℝ)} (hcomp : IsCompact U) (hne : U.Nonempty)
    (v : S → ℝ) : ∃ p ∈ U, p ⬝ᵥ v = worstCaseExpect U v ∧ ∀ q ∈ U, q ⬝ᵥ v ≤ p ⬝ᵥ v := by
  obtain ⟨p, hpU, hpmax⟩ :=
    hcomp.exists_isMaxOn hne (continuous_dotProduct_left v).continuousOn
  have himg_comp : IsCompact ((fun q : S → ℝ ↦ q ⬝ᵥ v) '' U) :=
    hcomp.image (continuous_dotProduct_left v)
  have hb : BddAbove ((fun q : S → ℝ ↦ q ⬝ᵥ v) '' U) := himg_comp.bddAbove
  have hle : worstCaseExpect U v ≤ p ⬝ᵥ v :=
    csSup_le (hne.image _) (by rintro _ ⟨q, hq, rfl⟩; exact hpmax hq)
  have hge : p ⬝ᵥ v ≤ worstCaseExpect U v :=
    le_csSup hb ⟨p, hpU, rfl⟩
  exact ⟨p, hpU, le_antisymm hge hle, fun q hq ↦ hpmax hq⟩

/-- Upper-bound property `q ⬝ᵥ v ≤ worstCaseExpect U v` for `q ∈ U`. -/
theorem dotProduct_le_worstCaseExpect {U : Set (S → ℝ)} (hcomp : IsCompact U) {p : S → ℝ}
    (hp : p ∈ U) (v : S → ℝ) : p ⬝ᵥ v ≤ worstCaseExpect U v :=
  le_csSup (hcomp.image (continuous_dotProduct_left v)).bddAbove ⟨p, hp, rfl⟩

/-- Least-upper-bound characterization `worstCaseExpect U v ≤ M` from `∀ p ∈ U, p ⬝ᵥ v ≤ M`. -/
theorem worstCaseExpect_le_of_forall_le {U : Set (S → ℝ)} (hne : U.Nonempty) {v : S → ℝ} {M : ℝ}
    (hM : ∀ p ∈ U, p ⬝ᵥ v ≤ M) : worstCaseExpect U v ≤ M :=
  csSup_le (hne.image _) (by rintro _ ⟨p, hp, rfl⟩; exact hM p hp)

/-- On a singleton uncertainty set `{p}`, `worstCaseExpect {p} v = p ⬝ᵥ v`. -/
@[simp]
theorem worstCaseExpect_singleton (p : S → ℝ) (v : S → ℝ) :
    worstCaseExpect {p} v = p ⬝ᵥ v := by
  unfold worstCaseExpect
  rw [Set.image_singleton, csSup_singleton]

/-- Monotonicity of `worstCaseExpect U` when `U ⊆ TauCeti.simplex S`. -/
@[gcongr]
theorem worstCaseExpect_mono {U : Set (S → ℝ)} (hprob : U ⊆ TauCeti.simplex S)
    (hcomp : IsCompact U) (hne : U.Nonempty) {u v : S → ℝ} (huv : u ≤ v) :
    worstCaseExpect U u ≤ worstCaseExpect U v := by
  refine worstCaseExpect_le_of_forall_le hne fun p hp ↦ ?_
  exact (dotProduct_mono_of_mem_simplex (hprob hp) huv).trans
    (dotProduct_le_worstCaseExpect hcomp hp v)

/-- Nonexpansiveness `|worstCaseExpect U u - worstCaseExpect U v| ≤ ‖u - v‖` for a compact
nonempty set of probability distributions `U ⊆ TauCeti.simplex S`. -/
theorem abs_worstCaseExpect_sub_le {U : Set (S → ℝ)} (hprob : U ⊆ TauCeti.simplex S)
    (hcomp : IsCompact U) (hne : U.Nonempty) (u v : S → ℝ) :
    |worstCaseExpect U u - worstCaseExpect U v| ≤ ‖u - v‖ := by
  have half : ∀ a b : S → ℝ, worstCaseExpect U a - worstCaseExpect U b ≤ ‖a - b‖ := by
    intro a b
    obtain ⟨p, hpU, hpeq, -⟩ := exists_mem_worstCaseExpect hcomp hne a
    have hpb := dotProduct_le_worstCaseExpect hcomp hpU b
    calc
      worstCaseExpect U a - worstCaseExpect U b ≤ p ⬝ᵥ a - p ⬝ᵥ b := by linarith
      _ = p ⬝ᵥ (a - b) := (dotProduct_sub p a b).symm
      _ ≤ |p ⬝ᵥ (a - b)| := le_abs_self _
      _ ≤ ‖a - b‖ := abs_dotProduct_le_norm_of_mem_simplex (hprob hpU) (a - b)
  rw [abs_sub_le_iff]
  exact ⟨half u v, by simpa only [norm_sub_rev] using half v u⟩

end SupportFunction

section RobustMarkovChain

/-- A **Robust Markov Chain (RMC)** over a finite state space `S` consists of a cost vector
`cost : S → ℝ` and state-wise compact nonempty uncertainty sets
`uncertainty s ⊆ TauCeti.simplex S`. -/
@[ext]
structure RobustMarkovChain (S : Type u) [Fintype S] where
  /-- Per-step state cost vector `c : S → ℝ`. -/
  cost : S → ℝ
  /-- State-wise transition uncertainty set `P(s) ⊆ TauCeti.simplex S`. -/
  uncertainty : S → Set (S → ℝ)
  /-- Every distribution in `uncertainty s` belongs to `TauCeti.simplex S`. -/
  uncertainty_prob : ∀ s, uncertainty s ⊆ TauCeti.simplex S
  /-- Each uncertainty set `uncertainty s` is non-empty. -/
  uncertainty_nonempty : ∀ s, (uncertainty s).Nonempty
  /-- Each uncertainty set `uncertainty s` is compact in `S → ℝ`. -/
  uncertainty_compact : ∀ s, IsCompact (uncertainty s)

namespace RobustMarkovChain

variable {S : Type u} [Fintype S] (M : RobustMarkovChain S)

/-- A positional adversary policy `τ : S → S → ℝ` is feasible if `τ s ∈ M.uncertainty s` for
every state `s`. -/
@[expose]
def IsFeasiblePolicy (τ : S → S → ℝ) : Prop :=
  ∀ s, τ s ∈ M.uncertainty s

/-- Existence of at least one feasible positional adversary policy. -/
theorem exists_feasiblePolicy : ∃ τ : S → S → ℝ, M.IsFeasiblePolicy τ :=
  ⟨fun s ↦ (M.uncertainty_nonempty s).some, fun s ↦ (M.uncertainty_nonempty s).some_mem⟩

/-- The transition matrix `Matrix.of τ` of any feasible adversary policy `τ` belongs to
`Matrix.rowStochastic ℝ S`. -/
theorem IsFeasiblePolicy.mem_rowStochastic [DecidableEq S] {τ : S → S → ℝ}
    (hτ : M.IsFeasiblePolicy τ) : Matrix.of τ ∈ Matrix.rowStochastic ℝ S := by
  rw [Matrix.mem_rowStochastic_iff_sum]
  exact ⟨fun s s' ↦ (TauCeti.mem_simplex_iff.mp (M.uncertainty_prob s (hτ s))).1 s',
    fun s ↦ (TauCeti.mem_simplex_iff.mp (M.uncertainty_prob s (hτ s))).2⟩

/-- Value vector `v^τ = (1 - γ • P^τ)⁻¹ *ᵥ c` of a feasible adversary policy `τ` at discount
`γ`. -/
@[expose]
noncomputable def policyValue [DecidableEq S] (γ : ℝ) (τ : S → S → ℝ) : S → ℝ :=
  (1 - γ • Matrix.of τ)⁻¹ *ᵥ M.cost

/-- Bellman fixed-point equation `v^τ_s = c_s + γ (τ_s ⬝ᵥ v^τ)` for a feasible adversary policy
`τ`. -/
theorem policyValue_bellman [DecidableEq S] {γ : ℝ} (hγ₀ : 0 ≤ γ) (hγ₁ : γ < 1)
    {τ : S → S → ℝ} (hτ : M.IsFeasiblePolicy τ) :
    M.policyValue γ τ = M.cost + γ • (Matrix.of τ *ᵥ M.policyValue γ τ) := by
  rw [policyValue, ← discountedValue_eq_resolvent hτ.mem_rowStochastic hγ₀ hγ₁ M.cost]
  exact discountedValue_bellman hτ.mem_rowStochastic hγ₀ hγ₁ M.cost

/-- Componentwise Bellman equation `(v^τ) s = c s + γ * (τ s ⬝ᵥ v^τ)`. -/
theorem policyValue_apply_eq [DecidableEq S] {γ : ℝ} (hγ₀ : 0 ≤ γ) (hγ₁ : γ < 1)
    {τ : S → S → ℝ} (hτ : M.IsFeasiblePolicy τ) (s : S) :
    M.policyValue γ τ s = M.cost s + γ * (τ s ⬝ᵥ M.policyValue γ τ) := by
  have h := congr_fun (M.policyValue_bellman hγ₀ hγ₁ hτ) s
  simpa only [Pi.add_apply, Pi.smul_apply, smul_eq_mul, mulVec, of_apply] using h

/-- Robust Bellman optimality operator `(T v) s = c s + γ * sup_{p ∈ P(s)} p ⬝ᵥ v` of an RMC. -/
@[expose]
noncomputable def bellmanOp (γ : ℝ) (v : S → ℝ) : S → ℝ :=
  fun s ↦ M.cost s + γ * worstCaseExpect (M.uncertainty s) v

/-- Monotonicity of the RMC Bellman operator `T` for `0 ≤ γ`. -/
@[gcongr]
theorem bellmanOp_mono {γ : ℝ} (hγ₀ : 0 ≤ γ) {u v : S → ℝ} (huv : u ≤ v) :
    M.bellmanOp γ u ≤ M.bellmanOp γ v := by
  intro s
  dsimp only [bellmanOp]
  have hw := worstCaseExpect_mono (M.uncertainty_prob s) (M.uncertainty_compact s)
    (M.uncertainty_nonempty s) huv
  linarith [mul_le_mul_of_nonneg_left hw hγ₀]

/-- `γ`-Lipschitz bound `‖T u - T v‖ ≤ γ * ‖u - v‖` for the RMC Bellman operator in the
supremum norm. -/
theorem norm_bellmanOp_sub_le {γ : ℝ} (hγ₀ : 0 ≤ γ) (u v : S → ℝ) :
    ‖M.bellmanOp γ u - M.bellmanOp γ v‖ ≤ γ * ‖u - v‖ := by
  rw [pi_norm_le_iff_of_nonneg (mul_nonneg hγ₀ (norm_nonneg (u - v)))]
  intro s
  simp only [Pi.sub_apply, bellmanOp, Real.norm_eq_abs]
  have heq : (M.cost s + γ * worstCaseExpect (M.uncertainty s) u) -
      (M.cost s + γ * worstCaseExpect (M.uncertainty s) v) =
      γ * (worstCaseExpect (M.uncertainty s) u - worstCaseExpect (M.uncertainty s) v) := by ring
  rw [heq, abs_mul, abs_of_nonneg hγ₀]
  exact mul_le_mul_of_nonneg_left
    (abs_worstCaseExpect_sub_le (M.uncertainty_prob s) (M.uncertainty_compact s)
      (M.uncertainty_nonempty s) u v) hγ₀

/-- The RMC Bellman operator `T` is a `γ`-contraction on `S → ℝ` for `0 ≤ γ < 1`. -/
theorem contractingWith_bellmanOp {γ : ℝ} (hγ₀ : 0 ≤ γ) (hγ₁ : γ < 1) :
    ContractingWith (⟨γ, hγ₀⟩ : NNReal) (M.bellmanOp γ) := by
  refine ⟨NNReal.mk_lt_one.mpr hγ₁, LipschitzWith.of_dist_le_mul fun u v ↦ ?_⟩
  rw [dist_eq_norm]
  exact M.norm_bellmanOp_sub_le hγ₀ u v

/-- The unique optimal value vector `v*` of `M` at discount `γ ∈ [0, 1)`, obtained as the Banach
fixed point of `bellmanOp`. -/
noncomputable def optimalValue {γ : ℝ} (hγ₀ : 0 ≤ γ) (hγ₁ : γ < 1) : S → ℝ :=
  (M.contractingWith_bellmanOp hγ₀ hγ₁).fixedPoint (M.bellmanOp γ)

/-- Fixed-point equation `T v* = v*` for the optimal RMC value vector. -/
theorem bellmanOp_optimalValue {γ : ℝ} (hγ₀ : 0 ≤ γ) (hγ₁ : γ < 1) :
    M.bellmanOp γ (M.optimalValue hγ₀ hγ₁) = M.optimalValue hγ₀ hγ₁ :=
  (M.contractingWith_bellmanOp hγ₀ hγ₁).fixedPoint_isFixedPt

/-- Existence and uniqueness of the fixed point of `M.bellmanOp γ`. -/
theorem existsUnique_fixedPt_bellmanOp {γ : ℝ} (hγ₀ : 0 ≤ γ) (hγ₁ : γ < 1) :
    ∃! v : S → ℝ, M.bellmanOp γ v = v :=
  ⟨M.optimalValue hγ₀ hγ₁, M.bellmanOp_optimalValue hγ₀ hγ₁,
    fun _ hv ↦ (M.contractingWith_bellmanOp hγ₀ hγ₁).fixedPoint_unique hv⟩

/-- For any feasible adversary policy `τ`, `v^τ ≤ T(v^τ)`. -/
theorem policyValue_le_bellmanOp [DecidableEq S] {γ : ℝ} (hγ₀ : 0 ≤ γ) (hγ₁ : γ < 1)
    {τ : S → S → ℝ} (hτ : M.IsFeasiblePolicy τ) :
    M.policyValue γ τ ≤ M.bellmanOp γ (M.policyValue γ τ) := by
  intro s
  rw [M.policyValue_apply_eq hγ₀ hγ₁ hτ s]
  dsimp only [bellmanOp]
  have hle := dotProduct_le_worstCaseExpect (M.uncertainty_compact s) (hτ s) (M.policyValue γ τ)
  linarith [mul_le_mul_of_nonneg_left hle hγ₀]

/-- The optimal RMC value vector `v*` dominates `v^τ` entrywise for every feasible adversary
policy `τ`. -/
theorem policyValue_le_optimalValue [DecidableEq S] {γ : ℝ} (hγ₀ : 0 ≤ γ) (hγ₁ : γ < 1)
    {τ : S → S → ℝ} (hτ : M.IsFeasiblePolicy τ) :
    M.policyValue γ τ ≤ M.optimalValue hγ₀ hγ₁ := by
  have hstep := M.policyValue_le_bellmanOp hγ₀ hγ₁ hτ
  have hiter : ∀ k : ℕ, M.policyValue γ τ ≤ (M.bellmanOp γ)^[k] (M.policyValue γ τ) := by
    intro k
    induction k with
    | zero => exact le_rfl
    | succ k ih =>
      rw [Function.iterate_succ']
      exact hstep.trans (M.bellmanOp_mono hγ₀ ih)
  intro s
  have htend : Tendsto (fun k ↦ (M.bellmanOp γ)^[k] (M.policyValue γ τ) s) atTop
      (𝓝 (M.optimalValue hγ₀ hγ₁ s)) :=
    (continuous_apply s).continuousAt.tendsto.comp
      ((M.contractingWith_bellmanOp hγ₀ hγ₁).tendsto_iterate_fixedPoint (M.policyValue γ τ))
  exact ge_of_tendsto htend (Eventually.of_forall fun k ↦ hiter k s)

/-- Existence of an optimal positional adversary policy `τ*` attaining `v^(τ*) = v*`. -/
theorem exists_optimalPolicy [DecidableEq S] {γ : ℝ} (hγ₀ : 0 ≤ γ) (hγ₁ : γ < 1) :
    ∃ τ : S → S → ℝ, M.IsFeasiblePolicy τ ∧ M.policyValue γ τ = M.optimalValue hγ₀ hγ₁ ∧
      ∀ s, τ s ⬝ᵥ M.optimalValue hγ₀ hγ₁ =
        worstCaseExpect (M.uncertainty s) (M.optimalValue hγ₀ hγ₁) := by
  have hex : ∀ s, ∃ p ∈ M.uncertainty s,
      p ⬝ᵥ M.optimalValue hγ₀ hγ₁ =
        worstCaseExpect (M.uncertainty s) (M.optimalValue hγ₀ hγ₁) := by
    intro s
    obtain ⟨p, hp, heq, -⟩ := exists_mem_worstCaseExpect (M.uncertainty_compact s)
      (M.uncertainty_nonempty s) (M.optimalValue hγ₀ hγ₁)
    exact ⟨p, hp, heq⟩
  choose τ hτ_mem hτ_eq using hex
  have hbell : M.optimalValue hγ₀ hγ₁ =
      M.cost + γ • (Matrix.of τ *ᵥ M.optimalValue hγ₀ hγ₁) := by
    ext s
    have hfp := congr_fun (M.bellmanOp_optimalValue hγ₀ hγ₁) s
    dsimp only [bellmanOp] at hfp
    simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul, mulVec, of_apply, hτ_eq s]
    exact hfp.symm
  have hval : M.optimalValue hγ₀ hγ₁ = M.policyValue γ τ := by
    rw [policyValue, ← discountedValue_eq_resolvent (IsFeasiblePolicy.mem_rowStochastic M hτ_mem)
      hγ₀ hγ₁ M.cost]
    exact eq_discountedValue_of_bellman (IsFeasiblePolicy.mem_rowStochastic M hτ_mem) hγ₀ hγ₁ hbell
  exact ⟨τ, hτ_mem, hval.symm, hτ_eq⟩

/-- Greedy adversary policy improvement step: `τ'` greedily improves `v` if `τ' s ∈ P(s)` and
`τ' s ⬝ᵥ v = worstCaseExpect (P(s)) v` for all `s`. -/
@[expose]
def IsGreedyAdversaryStep (v : S → ℝ) (τ' : S → S → ℝ) : Prop :=
  M.IsFeasiblePolicy τ' ∧ ∀ s, τ' s ⬝ᵥ v = worstCaseExpect (M.uncertainty s) v

/-- One greedy adversary improvement step satisfies `T(v^τ) ≤ v^(τ')` and `v^τ ≤ v^(τ')`. -/
theorem bellmanOp_le_policyValue_of_greedyStep [DecidableEq S] {γ : ℝ} (hγ₀ : 0 ≤ γ)
    (hγ₁ : γ < 1) {τ τ' : S → S → ℝ} (hτ : M.IsFeasiblePolicy τ)
    (hstep : M.IsGreedyAdversaryStep (M.policyValue γ τ) τ') :
    M.bellmanOp γ (M.policyValue γ τ) ≤ M.policyValue γ τ' ∧
      M.policyValue γ τ ≤ M.policyValue γ τ' := by
  set v := M.policyValue γ τ
  set v' := M.policyValue γ τ'
  have hTv : M.cost + γ • (Matrix.of τ' *ᵥ v) = M.bellmanOp γ v := by
    ext s
    simp [Pi.add_apply, Pi.smul_apply, smul_eq_mul, mulVec, of_apply, hstep.2 s, bellmanOp]
  have hv_le_Tv : v ≤ M.bellmanOp γ v := M.policyValue_le_bellmanOp hγ₀ hγ₁ hτ
  have hres : (1 - γ • Matrix.of τ') *ᵥ v ≤ (1 - γ • Matrix.of τ') *ᵥ v' := by
    have hv'_eq : (1 - γ • Matrix.of τ') *ᵥ v' = M.cost := by
      dsimp only [v', policyValue]
      rw [mulVec_mulVec,
        mul_nonsing_inv_one_sub_smul_of_mem_rowStochastic hstep.1.mem_rowStochastic hγ₀ hγ₁,
        one_mulVec]
    rw [hv'_eq]
    intro s
    have hs := hv_le_Tv s
    rw [← hTv] at hs
    simp only [sub_mulVec, one_mulVec, smul_mulVec, Pi.sub_apply, Pi.add_apply,
      Pi.smul_apply, smul_eq_mul] at hs ⊢
    linarith
  have hv_le_v' : v ≤ v' :=
    le_of_one_sub_smul_mulVec_le hstep.1.mem_rowStochastic hγ₀ hγ₁ hres
  have hTv_le_v' : M.bellmanOp γ v ≤ v' := by
    change M.bellmanOp γ v ≤ M.policyValue γ τ'
    rw [← hTv, M.policyValue_bellman hγ₀ hγ₁ hstep.1]
    intro s
    simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul]
    have hm := mulVec_mono_of_mem_rowStochastic hstep.1.mem_rowStochastic hv_le_v' s
    linarith [mul_le_mul_of_nonneg_left hm hγ₀]
  exact ⟨hTv_le_v', hv_le_v'⟩

/-- Monotonicity and exponential `γ ^ t` convergence of any `RMC-PI` policy sequence. -/
theorem norm_policyIteration_sub_optimalValue_le [DecidableEq S] {γ : ℝ} (hγ₀ : 0 ≤ γ)
    (hγ₁ : γ < 1) {τ : ℕ → S → S → ℝ} (h0 : M.IsFeasiblePolicy (τ 0))
    (hstep : ∀ t, M.IsGreedyAdversaryStep (M.policyValue γ (τ t)) (τ (t + 1))) :
    (∀ t, M.policyValue γ (τ t) ≤ M.policyValue γ (τ (t + 1))) ∧
      ∀ t, ‖M.policyValue γ (τ t) - M.optimalValue hγ₀ hγ₁‖ ≤
        γ ^ t * ‖M.policyValue γ (τ 0) - M.optimalValue hγ₀ hγ₁‖ := by
  have hfeas : ∀ t, M.IsFeasiblePolicy (τ t) := by
    intro t
    induction t with
    | zero => exact h0
    | succ t _ => exact (hstep t).1
  have hboth : ∀ t, M.bellmanOp γ (M.policyValue γ (τ t)) ≤ M.policyValue γ (τ (t + 1)) ∧
      M.policyValue γ (τ t) ≤ M.policyValue γ (τ (t + 1)) :=
    fun t ↦ M.bellmanOp_le_policyValue_of_greedyStep hγ₀ hγ₁ (hfeas t) (hstep t)
  refine ⟨fun t ↦ (hboth t).2, fun t ↦ ?_⟩
  induction t with
  | zero => simp
  | succ t ih =>
    set v_star := M.optimalValue hγ₀ hγ₁
    have hle_star : M.policyValue γ (τ (t + 1)) ≤ v_star :=
      M.policyValue_le_optimalValue hγ₀ hγ₁ (hfeas (t + 1))
    have hTv_le : M.bellmanOp γ (M.policyValue γ (τ t)) ≤ M.policyValue γ (τ (t + 1)) :=
      (hboth t).1
    have hnorm_le : ‖M.policyValue γ (τ (t + 1)) - v_star‖ ≤
        ‖M.bellmanOp γ (M.policyValue γ (τ t)) - v_star‖ := by
      rw [pi_norm_le_iff_of_nonneg (norm_nonneg _)]
      intro s
      simp only [Pi.sub_apply, Real.norm_eq_abs]
      have h1 : 0 ≤ v_star s - M.policyValue γ (τ (t + 1)) s := sub_nonneg.mpr (hle_star s)
      have h2 : v_star s - M.policyValue γ (τ (t + 1)) s ≤
          v_star s - M.bellmanOp γ (M.policyValue γ (τ t)) s :=
        sub_le_sub_left (hTv_le s) _
      calc
        |M.policyValue γ (τ (t + 1)) s - v_star s|
          = v_star s - M.policyValue γ (τ (t + 1)) s := by rw [abs_sub_comm, abs_of_nonneg h1]
        _ ≤ v_star s - M.bellmanOp γ (M.policyValue γ (τ t)) s := h2
        _ ≤ |M.bellmanOp γ (M.policyValue γ (τ t)) s - v_star s| := by
          rw [abs_sub_comm]; exact le_abs_self _
        _ ≤ ‖M.bellmanOp γ (M.policyValue γ (τ t)) - v_star‖ :=
          by simpa only [Real.norm_eq_abs, Pi.sub_apply] using
            norm_le_pi_norm (M.bellmanOp γ (M.policyValue γ (τ t)) - v_star) s
    calc
      ‖M.policyValue γ (τ (t + 1)) - v_star‖
        ≤ ‖M.bellmanOp γ (M.policyValue γ (τ t)) - v_star‖ := hnorm_le
      _ = ‖M.bellmanOp γ (M.policyValue γ (τ t)) - M.bellmanOp γ v_star‖ := by
        rw [M.bellmanOp_optimalValue hγ₀ hγ₁]
      _ ≤ γ * ‖M.policyValue γ (τ t) - v_star‖ := M.norm_bellmanOp_sub_le hγ₀ _ _
      _ ≤ γ * (γ ^ t * ‖M.policyValue γ (τ 0) - v_star‖) :=
        mul_le_mul_of_nonneg_left ih hγ₀
      _ = γ ^ (t + 1) * ‖M.policyValue γ (τ 0) - v_star‖ := by rw [pow_succ', mul_assoc]

/-- Shift-invariant form `‖v^(τ l) - v*‖ ≤ γ ^ (l - t) * ‖v^(τ t) - v*‖` for `t ≤ l`. -/
theorem norm_policyIteration_sub_optimalValue_le_from [DecidableEq S] {γ : ℝ} (hγ₀ : 0 ≤ γ)
    (hγ₁ : γ < 1) {τ : ℕ → S → S → ℝ} (h0 : M.IsFeasiblePolicy (τ 0))
    (hstep : ∀ k, M.IsGreedyAdversaryStep (M.policyValue γ (τ k)) (τ (k + 1)))
    {t l : ℕ} (htl : t ≤ l) :
    ‖M.policyValue γ (τ l) - M.optimalValue hγ₀ hγ₁‖ ≤
      γ ^ (l - t) * ‖M.policyValue γ (τ t) - M.optimalValue hγ₀ hγ₁‖ := by
  have hfeas_t : M.IsFeasiblePolicy (τ t) := by
    cases t with
    | zero => exact h0
    | succ k => exact (hstep k).1
  have hshift := (M.norm_policyIteration_sub_optimalValue_le hγ₀ hγ₁
    (τ := fun k ↦ τ (t + k)) hfeas_t
    (fun k ↦ by simpa only [Nat.add_assoc] using hstep (t + k))).2 (l - t)
  simpa only [Nat.add_zero, Nat.add_sub_of_le htl] using hshift

end RobustMarkovChain

end RobustMarkovChain

section RobustMDP

/-- An **$(s, a)$-rectangular Robust Markov Decision Process (RMDP)** over finite state space `S`
and action space `A` consists of a cost vector `cost : S → ℝ` and compact nonempty uncertainty
sets `uncertainty s a ⊆ TauCeti.simplex S` for each state-action pair `(s, a)`. -/
@[ext]
structure RobustMDP (S : Type u) (A : Type v) [Fintype S] where
  /-- Per-step state cost vector `c : S → ℝ`. -/
  cost : S → ℝ
  /-- Rectangular transition uncertainty set `P(s, a) ⊆ TauCeti.simplex S` for each state-action
  pair. -/
  uncertainty : S → A → Set (S → ℝ)
  /-- Every distribution in `uncertainty s a` belongs to `TauCeti.simplex S`. -/
  uncertainty_prob : ∀ s a, uncertainty s a ⊆ TauCeti.simplex S
  /-- Each uncertainty set `uncertainty s a` is non-empty. -/
  uncertainty_nonempty : ∀ s a, (uncertainty s a).Nonempty
  /-- Each uncertainty set `uncertainty s a` is compact in `S → ℝ`. -/
  uncertainty_compact : ∀ s a, IsCompact (uncertainty s a)

namespace RobustMDP

variable {S : Type u} {A : Type v} [Fintype S] (R : RobustMDP S A)

/-- Fixing a positional agent policy `σ : S → A` in an RMDP `R` induces a Robust Markov Chain
`R^σ`. -/
@[expose]
def inducedRMC (σ : S → A) : RobustMarkovChain S where
  cost := R.cost
  uncertainty s := R.uncertainty s (σ s)
  uncertainty_prob s := R.uncertainty_prob s (σ s)
  uncertainty_nonempty s := R.uncertainty_nonempty s (σ s)
  uncertainty_compact s := R.uncertainty_compact s (σ s)

/-- Worst-case discounted value vector `v^σ` of a positional agent policy `σ : S → A`, defined as
the optimal value of the induced RMC `R^σ`. -/
@[expose]
noncomputable def agentPolicyValue {γ : ℝ} (hγ₀ : 0 ≤ γ) (hγ₁ : γ < 1) (σ : S → A) : S → ℝ :=
  (R.inducedRMC σ).optimalValue hγ₀ hγ₁

/-- Bellman equation `v^σ_s = c_s + γ * worstCaseExpect (P(s, σ s)) v^σ` for a fixed agent
policy `σ`. -/
theorem agentPolicyValue_bellman {γ : ℝ} (hγ₀ : 0 ≤ γ) (hγ₁ : γ < 1) (σ : S → A) (s : S) :
    R.agentPolicyValue hγ₀ hγ₁ σ s =
      R.cost s + γ * worstCaseExpect (R.uncertainty s (σ s)) (R.agentPolicyValue hγ₀ hγ₁ σ) := by
  have h := congr_fun ((R.inducedRMC σ).bellmanOp_optimalValue hγ₀ hγ₁) s
  exact h.symm

section FiniteActions

variable [Fintype A] [Nonempty A]

/-- Robust Bellman optimality operator
`(T v) s = c s + γ * min_{a ∈ A} sup_{p ∈ P(s, a)} p ⬝ᵥ v` of an RMDP. -/
@[expose]
noncomputable def bellmanOp (γ : ℝ) (v : S → ℝ) : S → ℝ :=
  fun s ↦ R.cost s + γ * univ.inf' univ_nonempty (fun a ↦ worstCaseExpect (R.uncertainty s a) v)

/-- Attainment of the minimum action in the RMDP Bellman operator. -/
theorem exists_action_bellmanOp (γ : ℝ) (v : S → ℝ) (s : S) :
    ∃ a : A, R.bellmanOp γ v s = R.cost s + γ * worstCaseExpect (R.uncertainty s a) v ∧
      ∀ b : A, worstCaseExpect (R.uncertainty s a) v ≤ worstCaseExpect (R.uncertainty s b) v := by
  obtain ⟨a, -, ha⟩ := exists_min_image univ (fun b ↦ worstCaseExpect (R.uncertainty s b) v)
    univ_nonempty
  have hinf : univ.inf' univ_nonempty (fun b ↦ worstCaseExpect (R.uncertainty s b) v) =
      worstCaseExpect (R.uncertainty s a) v :=
    le_antisymm (inf'_le _ (mem_univ a)) (le_inf' _ _ fun b _ ↦ ha b (mem_univ b))
  exact ⟨a, by simp [bellmanOp, hinf], fun b ↦ ha b (mem_univ b)⟩

/-- Upper bound `T v s ≤ c s + γ * worstCaseExpect (P(s, a)) v` for every action `a` when
`0 ≤ γ`. -/
theorem bellmanOp_le_action {γ : ℝ} (hγ₀ : 0 ≤ γ) (v : S → ℝ) (s : S) (a : A) :
    R.bellmanOp γ v s ≤ R.cost s + γ * worstCaseExpect (R.uncertainty s a) v := by
  dsimp only [bellmanOp]
  have hle : univ.inf' univ_nonempty (fun b ↦ worstCaseExpect (R.uncertainty s b) v) ≤
      worstCaseExpect (R.uncertainty s a) v :=
    inf'_le _ (mem_univ a)
  linarith [mul_le_mul_of_nonneg_left hle hγ₀]

/-- Monotonicity of the RMDP Bellman operator `T` for `0 ≤ γ`. -/
@[gcongr]
theorem bellmanOp_mono {γ : ℝ} (hγ₀ : 0 ≤ γ) {u v : S → ℝ} (huv : u ≤ v) :
    R.bellmanOp γ u ≤ R.bellmanOp γ v := by
  intro s
  dsimp only [bellmanOp]
  have hinf : univ.inf' univ_nonempty (fun a ↦ worstCaseExpect (R.uncertainty s a) u) ≤
      univ.inf' univ_nonempty (fun a ↦ worstCaseExpect (R.uncertainty s a) v) := by
    refine le_inf' _ _ fun a _ ↦ ?_
    exact (inf'_le _ (mem_univ a)).trans
      (worstCaseExpect_mono (R.uncertainty_prob s a) (R.uncertainty_compact s a)
        (R.uncertainty_nonempty s a) huv)
  linarith [mul_le_mul_of_nonneg_left hinf hγ₀]

/-- `γ`-Lipschitz bound `‖T u - T v‖ ≤ γ * ‖u - v‖` for the RMDP Bellman operator in the
supremum norm. -/
theorem norm_bellmanOp_sub_le {γ : ℝ} (hγ₀ : 0 ≤ γ) (u v : S → ℝ) :
    ‖R.bellmanOp γ u - R.bellmanOp γ v‖ ≤ γ * ‖u - v‖ := by
  rw [pi_norm_le_iff_of_nonneg (mul_nonneg hγ₀ (norm_nonneg (u - v)))]
  intro s
  simp only [Pi.sub_apply, Real.norm_eq_abs]
  have half : ∀ x y : S → ℝ, R.bellmanOp γ x s - R.bellmanOp γ y s ≤ γ * ‖x - y‖ := by
    intro x y
    obtain ⟨a, -, ha⟩ := R.exists_action_bellmanOp γ y s
    have hinf_y : univ.inf' univ_nonempty (fun b ↦ worstCaseExpect (R.uncertainty s b) y) =
        worstCaseExpect (R.uncertainty s a) y :=
      le_antisymm (inf'_le _ (mem_univ a)) (le_inf' _ _ fun b _ ↦ ha b)
    have hinf_x : univ.inf' univ_nonempty (fun b ↦ worstCaseExpect (R.uncertainty s b) x) ≤
        worstCaseExpect (R.uncertainty s a) x :=
      inf'_le _ (mem_univ a)
    have hw : worstCaseExpect (R.uncertainty s a) x - worstCaseExpect (R.uncertainty s a) y ≤
        ‖x - y‖ :=
      (le_abs_self _).trans (abs_worstCaseExpect_sub_le (R.uncertainty_prob s a)
        (R.uncertainty_compact s a) (R.uncertainty_nonempty s a) x y)
    dsimp only [bellmanOp]
    rw [hinf_y]
    have h1 := mul_le_mul_of_nonneg_left hinf_x hγ₀
    have h2 := mul_le_mul_of_nonneg_left hw hγ₀
    linarith
  rw [abs_sub_le_iff]
  exact ⟨half u v, by simpa only [norm_sub_rev] using half v u⟩

/-- The RMDP Bellman operator `T` is a `γ`-contraction on `S → ℝ` for `0 ≤ γ < 1`. -/
theorem contractingWith_bellmanOp {γ : ℝ} (hγ₀ : 0 ≤ γ) (hγ₁ : γ < 1) :
    ContractingWith (⟨γ, hγ₀⟩ : NNReal) (R.bellmanOp γ) := by
  refine ⟨NNReal.mk_lt_one.mpr hγ₁, LipschitzWith.of_dist_le_mul fun u v ↦ ?_⟩
  rw [dist_eq_norm]
  exact R.norm_bellmanOp_sub_le hγ₀ u v

/-- The unique optimal value vector `v*` of an RMDP at discount `γ ∈ [0, 1)`. -/
noncomputable def optimalValue {γ : ℝ} (hγ₀ : 0 ≤ γ) (hγ₁ : γ < 1) : S → ℝ :=
  (R.contractingWith_bellmanOp hγ₀ hγ₁).fixedPoint (R.bellmanOp γ)

/-- Fixed-point equation `T v* = v*` for the optimal RMDP value vector. -/
theorem bellmanOp_optimalValue {γ : ℝ} (hγ₀ : 0 ≤ γ) (hγ₁ : γ < 1) :
    R.bellmanOp γ (R.optimalValue hγ₀ hγ₁) = R.optimalValue hγ₀ hγ₁ :=
  (R.contractingWith_bellmanOp hγ₀ hγ₁).fixedPoint_isFixedPt

/-- Existence and uniqueness of the fixed point of `R.bellmanOp γ`. -/
theorem existsUnique_fixedPt_bellmanOp {γ : ℝ} (hγ₀ : 0 ≤ γ) (hγ₁ : γ < 1) :
    ∃! v : S → ℝ, R.bellmanOp γ v = v :=
  ⟨R.optimalValue hγ₀ hγ₁, R.bellmanOp_optimalValue hγ₀ hγ₁,
    fun _ hv ↦ (R.contractingWith_bellmanOp hγ₀ hγ₁).fixedPoint_unique hv⟩

/-- For every positional agent policy `σ`, `T(v^σ) ≤ v^σ`. -/
theorem bellmanOp_agentPolicyValue_le {γ : ℝ} (hγ₀ : 0 ≤ γ) (hγ₁ : γ < 1) (σ : S → A) :
    R.bellmanOp γ (R.agentPolicyValue hγ₀ hγ₁ σ) ≤ R.agentPolicyValue hγ₀ hγ₁ σ := by
  intro s
  exact (R.bellmanOp_le_action hγ₀ (R.agentPolicyValue hγ₀ hγ₁ σ) s (σ s)).trans_eq
    (R.agentPolicyValue_bellman hγ₀ hγ₁ σ s).symm

/-- For every positional agent policy `σ`, `v* ≤ v^σ` componentwise. -/
theorem optimalValue_le_agentPolicyValue {γ : ℝ} (hγ₀ : 0 ≤ γ) (hγ₁ : γ < 1) (σ : S → A) :
    R.optimalValue hγ₀ hγ₁ ≤ R.agentPolicyValue hγ₀ hγ₁ σ := by
  have hstep := R.bellmanOp_agentPolicyValue_le hγ₀ hγ₁ σ
  have hiter : ∀ k : ℕ, (R.bellmanOp γ)^[k] (R.agentPolicyValue hγ₀ hγ₁ σ) ≤
      R.agentPolicyValue hγ₀ hγ₁ σ := by
    intro k
    induction k with
    | zero => exact le_rfl
    | succ k ih =>
      rw [Function.iterate_succ']
      exact (R.bellmanOp_mono hγ₀ ih).trans hstep
  intro s
  have htend : Tendsto (fun k ↦ (R.bellmanOp γ)^[k] (R.agentPolicyValue hγ₀ hγ₁ σ) s) atTop
      (𝓝 (R.optimalValue hγ₀ hγ₁ s)) :=
    (continuous_apply s).continuousAt.tendsto.comp
      ((R.contractingWith_bellmanOp hγ₀ hγ₁).tendsto_iterate_fixedPoint
        (R.agentPolicyValue hγ₀ hγ₁ σ))
  exact le_of_tendsto htend (Eventually.of_forall fun k ↦ hiter k s)

/-- Existence of an optimal positional agent policy `σ*` attaining `v^(σ*) = v*`. -/
theorem exists_optimalAgentPolicy {γ : ℝ} (hγ₀ : 0 ≤ γ) (hγ₁ : γ < 1) :
    ∃ σ : S → A, R.agentPolicyValue hγ₀ hγ₁ σ = R.optimalValue hγ₀ hγ₁ ∧
      ∀ s b, worstCaseExpect (R.uncertainty s (σ s)) (R.optimalValue hγ₀ hγ₁) ≤
        worstCaseExpect (R.uncertainty s b) (R.optimalValue hγ₀ hγ₁) := by
  choose σ hσ_eq hσ_min using fun s ↦ R.exists_action_bellmanOp γ (R.optimalValue hγ₀ hγ₁) s
  have hfp_rmc : (R.inducedRMC σ).bellmanOp γ (R.optimalValue hγ₀ hγ₁) =
      R.optimalValue hγ₀ hγ₁ := by
    ext s
    change R.cost s + γ * worstCaseExpect (R.uncertainty s (σ s)) (R.optimalValue hγ₀ hγ₁) = _
    rw [← hσ_eq s]
    exact congr_fun (R.bellmanOp_optimalValue hγ₀ hγ₁) s
  have hval : R.optimalValue hγ₀ hγ₁ = R.agentPolicyValue hγ₀ hγ₁ σ :=
    ((R.inducedRMC σ).contractingWith_bellmanOp hγ₀ hγ₁).fixedPoint_unique hfp_rmc
  exact ⟨σ, hval.symm, hσ_min⟩

/-- Greedy agent policy improvement step: `σ'` greedily improves `v` if `σ' s` minimizes
`worstCaseExpect (P(s, a)) v` over `a ∈ A` at every state `s`. -/
@[expose]
def IsGreedyAgentStep (v : S → ℝ) (σ' : S → A) : Prop :=
  ∀ s b, worstCaseExpect (R.uncertainty s (σ' s)) v ≤ worstCaseExpect (R.uncertainty s b) v

/-- Under a greedy agent improvement step `σ'` from `v^σ`, we have `v^(σ') ≤ T(v^σ)` and
`v^(σ') ≤ v^σ`. -/
theorem agentPolicyValue_le_bellmanOp_of_greedyStep {γ : ℝ} (hγ₀ : 0 ≤ γ)
    (hγ₁ : γ < 1) {σ σ' : S → A} (hstep : R.IsGreedyAgentStep (R.agentPolicyValue hγ₀ hγ₁ σ) σ') :
    R.agentPolicyValue hγ₀ hγ₁ σ' ≤ R.bellmanOp γ (R.agentPolicyValue hγ₀ hγ₁ σ) ∧
      R.agentPolicyValue hγ₀ hγ₁ σ' ≤ R.agentPolicyValue hγ₀ hγ₁ σ := by
  classical
  set v := R.agentPolicyValue hγ₀ hγ₁ σ
  set v' := R.agentPolicyValue hγ₀ hγ₁ σ'
  obtain ⟨τ', hτ'_feas, hτ'_val, -⟩ := (R.inducedRMC σ').exists_optimalPolicy hγ₀ hγ₁
  have hv'_eq : v' = (R.inducedRMC σ').policyValue γ τ' := hτ'_val.symm
  have hTv_eq : ∀ s, R.bellmanOp γ v s =
      R.cost s + γ * worstCaseExpect (R.uncertainty s (σ' s)) v := by
    intro s
    dsimp only [bellmanOp]
    congr 2
    exact le_antisymm (inf'_le _ (mem_univ (σ' s))) (le_inf' _ _ fun b _ ↦ hstep s b)
  have hTv_le_v : R.bellmanOp γ v ≤ v := R.bellmanOp_agentPolicyValue_le hγ₀ hγ₁ σ
  have hP_le : R.cost + γ • (Matrix.of τ' *ᵥ v) ≤ R.bellmanOp γ v := by
    intro s
    rw [hTv_eq s]
    simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul, mulVec, of_apply]
    have hd := dotProduct_le_worstCaseExpect (R.uncertainty_compact s (σ' s)) (hτ'_feas s) v
    linarith [mul_le_mul_of_nonneg_left hd hγ₀]
  have hres : (1 - γ • Matrix.of τ') *ᵥ v' ≤ (1 - γ • Matrix.of τ') *ᵥ v := by
    have hv'_lhs : (1 - γ • Matrix.of τ') *ᵥ v' = R.cost := by
      rw [hv'_eq]
      dsimp only [RobustMarkovChain.policyValue, inducedRMC]
      rw [mulVec_mulVec,
        mul_nonsing_inv_one_sub_smul_of_mem_rowStochastic hτ'_feas.mem_rowStochastic hγ₀ hγ₁,
        one_mulVec]
    rw [hv'_lhs]
    intro s
    have hs := (hP_le.trans hTv_le_v) s
    simp only [sub_mulVec, one_mulVec, smul_mulVec, Pi.sub_apply, Pi.add_apply,
      Pi.smul_apply, smul_eq_mul] at hs ⊢
    linarith
  have hv'_le_v : v' ≤ v :=
    le_of_one_sub_smul_mulVec_le hτ'_feas.mem_rowStochastic hγ₀ hγ₁ hres
  have hv'_le_Tv : v' ≤ R.bellmanOp γ v := by
    have hv'_bell : v' = R.cost + γ • (Matrix.of τ' *ᵥ v') := by
      rw [hv'_eq]
      exact (R.inducedRMC σ').policyValue_bellman hγ₀ hγ₁ hτ'_feas
    intro s
    have hs := congr_fun hv'_bell s
    simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul] at hs
    rw [hs]
    have hm := mulVec_mono_of_mem_rowStochastic hτ'_feas.mem_rowStochastic hv'_le_v s
    have hp := hP_le s
    simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul] at hp
    linarith [mul_le_mul_of_nonneg_left hm hγ₀]
  exact ⟨hv'_le_Tv, hv'_le_v⟩

/-- Antitonicity (`v^(σ (t+1)) ≤ v^(σ t)`) and exponential `γ ^ t` convergence of any `RMDP-PI`
agent policy sequence. -/
theorem norm_policyIteration_sub_optimalValue_le {γ : ℝ} (hγ₀ : 0 ≤ γ)
    (hγ₁ : γ < 1) {σ : ℕ → S → A}
    (hstep : ∀ t, R.IsGreedyAgentStep (R.agentPolicyValue hγ₀ hγ₁ (σ t)) (σ (t + 1))) :
    (∀ t, R.agentPolicyValue hγ₀ hγ₁ (σ (t + 1)) ≤ R.agentPolicyValue hγ₀ hγ₁ (σ t)) ∧
      ∀ t, ‖R.agentPolicyValue hγ₀ hγ₁ (σ t) - R.optimalValue hγ₀ hγ₁‖ ≤
        γ ^ t * ‖R.agentPolicyValue hγ₀ hγ₁ (σ 0) - R.optimalValue hγ₀ hγ₁‖ := by
  have hboth : ∀ t,
      R.agentPolicyValue hγ₀ hγ₁ (σ (t + 1)) ≤
        R.bellmanOp γ (R.agentPolicyValue hγ₀ hγ₁ (σ t)) ∧
      R.agentPolicyValue hγ₀ hγ₁ (σ (t + 1)) ≤ R.agentPolicyValue hγ₀ hγ₁ (σ t) :=
    fun t ↦ R.agentPolicyValue_le_bellmanOp_of_greedyStep hγ₀ hγ₁ (hstep t)
  refine ⟨fun t ↦ (hboth t).2, fun t ↦ ?_⟩
  induction t with
  | zero => simp
  | succ t ih =>
    set v_star := R.optimalValue hγ₀ hγ₁
    have hge_star : v_star ≤ R.agentPolicyValue hγ₀ hγ₁ (σ (t + 1)) :=
      R.optimalValue_le_agentPolicyValue hγ₀ hγ₁ (σ (t + 1))
    have hv_le_Tv : R.agentPolicyValue hγ₀ hγ₁ (σ (t + 1)) ≤
        R.bellmanOp γ (R.agentPolicyValue hγ₀ hγ₁ (σ t)) :=
      (hboth t).1
    have hnorm_le : ‖R.agentPolicyValue hγ₀ hγ₁ (σ (t + 1)) - v_star‖ ≤
        ‖R.bellmanOp γ (R.agentPolicyValue hγ₀ hγ₁ (σ t)) - v_star‖ := by
      rw [pi_norm_le_iff_of_nonneg (norm_nonneg _)]
      intro s
      simp only [Pi.sub_apply, Real.norm_eq_abs]
      have h1 : 0 ≤ R.agentPolicyValue hγ₀ hγ₁ (σ (t + 1)) s - v_star s :=
        sub_nonneg.mpr (hge_star s)
      have h2 : R.agentPolicyValue hγ₀ hγ₁ (σ (t + 1)) s - v_star s ≤
          R.bellmanOp γ (R.agentPolicyValue hγ₀ hγ₁ (σ t)) s - v_star s :=
        sub_le_sub_right (hv_le_Tv s) _
      calc
        |R.agentPolicyValue hγ₀ hγ₁ (σ (t + 1)) s - v_star s|
          = R.agentPolicyValue hγ₀ hγ₁ (σ (t + 1)) s - v_star s := abs_of_nonneg h1
        _ ≤ R.bellmanOp γ (R.agentPolicyValue hγ₀ hγ₁ (σ t)) s - v_star s := h2
        _ ≤ |R.bellmanOp γ (R.agentPolicyValue hγ₀ hγ₁ (σ t)) s - v_star s| := le_abs_self _
        _ ≤ ‖R.bellmanOp γ (R.agentPolicyValue hγ₀ hγ₁ (σ t)) - v_star‖ :=
          by simpa only [Real.norm_eq_abs, Pi.sub_apply] using
            norm_le_pi_norm (R.bellmanOp γ (R.agentPolicyValue hγ₀ hγ₁ (σ t)) - v_star) s
    calc
      ‖R.agentPolicyValue hγ₀ hγ₁ (σ (t + 1)) - v_star‖
        ≤ ‖R.bellmanOp γ (R.agentPolicyValue hγ₀ hγ₁ (σ t)) - v_star‖ := hnorm_le
      _ = ‖R.bellmanOp γ (R.agentPolicyValue hγ₀ hγ₁ (σ t)) - R.bellmanOp γ v_star‖ := by
        rw [R.bellmanOp_optimalValue hγ₀ hγ₁]
      _ ≤ γ * ‖R.agentPolicyValue hγ₀ hγ₁ (σ t) - v_star‖ := R.norm_bellmanOp_sub_le hγ₀ _ _
      _ ≤ γ * (γ ^ t * ‖R.agentPolicyValue hγ₀ hγ₁ (σ 0) - v_star‖) :=
        mul_le_mul_of_nonneg_left ih hγ₀
      _ = γ ^ (t + 1) * ‖R.agentPolicyValue hγ₀ hγ₁ (σ 0) - v_star‖ := by
        rw [pow_succ', mul_assoc]

/-- Shift-invariant form `‖v^(σ k) - v*‖ ≤ γ ^ (k - l) * ‖v^(σ l) - v*‖` for `l ≤ k`. -/
theorem norm_policyIteration_sub_optimalValue_le_from {γ : ℝ} (hγ₀ : 0 ≤ γ)
    (hγ₁ : γ < 1) {σ : ℕ → S → A}
    (hstep : ∀ t, R.IsGreedyAgentStep (R.agentPolicyValue hγ₀ hγ₁ (σ t)) (σ (t + 1)))
    {l k : ℕ} (hlk : l ≤ k) :
    ‖R.agentPolicyValue hγ₀ hγ₁ (σ k) - R.optimalValue hγ₀ hγ₁‖ ≤
      γ ^ (k - l) * ‖R.agentPolicyValue hγ₀ hγ₁ (σ l) - R.optimalValue hγ₀ hγ₁‖ := by
  have hshift := (R.norm_policyIteration_sub_optimalValue_le hγ₀ hγ₁
    (σ := fun t ↦ σ (l + t))
    (fun t ↦ by simpa only [Nat.add_assoc] using hstep (l + t))).2 (k - l)
  simpa only [Nat.add_zero, Nat.add_sub_of_le hlk] using hshift

end FiniteActions

end RobustMDP

private example :
    ∃ R : RobustMDP (Fin 2) (Fin 2),
      ∃! v : Fin 2 → ℝ, R.bellmanOp (1 / 2) v = v := by
  let R : RobustMDP (Fin 2) (Fin 2) :=
    { cost := ![1, 2]
      uncertainty := fun _ a ↦ {Pi.single a 1}
      uncertainty_prob := by
        intro _ a p hp
        rw [Set.mem_singleton_iff.mp hp]
        exact TauCeti.single_mem_simplex a
      uncertainty_nonempty := fun _ a ↦ ⟨Pi.single a 1, Set.mem_singleton _⟩
      uncertainty_compact := fun _ a ↦ isCompact_singleton }
  exact ⟨R, R.existsUnique_fixedPt_bellmanOp (by norm_num) (by norm_num)⟩

end RobustMDP

end PaperLib.MarkovDecision
