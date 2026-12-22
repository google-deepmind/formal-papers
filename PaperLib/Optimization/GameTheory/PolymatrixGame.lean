module

public import PaperLib.Optimization.GameTheory.NashEquilibrium
public import PaperLib.Probability.ProbabilityMassFunction.Basic
public import Mathlib.Combinatorics.SimpleGraph.Finite
public import Mathlib.Data.Matrix.Basic

import Mathlib.Combinatorics.SimpleGraph.DegreeSum

/-!
# Polymatrix Games and Zero-Sum Constant-Sum Decomposition

This module develops polymatrix (separable network) strategic games over arbitrary finite player
types `V` and finite action families `S : V → Type*` on an undirected `SimpleGraph V`, bridging
their pure and mixed payoffs to `GameTheory.multilinearPayoff`, `ProbabilityTheory.IsProbDist`, and
`GameTheory.IsNashEquilibriumOn`, and proving the Cai–Candogan–Daskalakis–Papadimitriou
constant-sum decomposition theorem for global zero-sum polymatrix games under standard Lean axioms.

## Main declarations

* `GameTheory.PolymatrixGame`, `GameTheory.PolymatrixGame.purePayoff`,
  `GameTheory.PolymatrixGame.pureActionReward`, `GameTheory.PolymatrixGame.mixedPayoff`,
  `GameTheory.PolymatrixGame.IsMixedNash`: polymatrix game structure, pure payoffs, pure-action
  expected reward vectors, mixed expected payoffs, and mixed Nash equilibria on
  `Set.pi Set.univ (fun k ↦ {y : S k → ℝ | ProbabilityTheory.IsProbDist y})`.
* `GameTheory.PolymatrixGame.pureActionReward_update_self`,
  `GameTheory.PolymatrixGame.mixedPayoff_eq_dotProduct_pureActionReward`,
  `GameTheory.PolymatrixGame.mixedPayoff_update_single`,
  `GameTheory.PolymatrixGame.mixedPayoff_eq_multilinearPayoff`,
  `GameTheory.PolymatrixGame.isMixedNash_iff_pure`: loopless independence of `pureActionReward` from
  own strategy, dot-product factorization, multilinear extension agreement, and pure-deviation
  characterization of mixed Nash equilibria.
* `GameTheory.PolymatrixGame.IsZeroSum`, `GameTheory.PolymatrixGame.IsPairwiseConstantSumWith`,
  `GameTheory.PolymatrixGame.isZeroSum_iff_pure`,
  `GameTheory.PolymatrixGame.sum_mixedPayoff_eq_sum_edgeFinset`,
  `GameTheory.PolymatrixGame.isZeroSum_iff_edgeFinset`,
  `GameTheory.PolymatrixGame.exists_pairwiseConstantSum_of_isZeroSum`: global zero-sum and pairwise
  constant-sum predicates, pure-profile and unordered-edge equivalences, and the
  Cai–Candogan–Daskalakis–Papadimitriou constant-sum decomposition theorem.
* `GameTheory.exists_nontrivial_polymatrix_isZeroSum`,
  `GameTheory.exists_nontrivial_polymatrix_not_isZeroSum`: three-player path separation witnesses.

## References

* Stefanos Leonardos, Georgios Piliouras, Kelly Spendlove, *Exploration-Exploitation in
  Multi-Agent Competition: Convergence with Bounded Rationality*, arXiv:2106.12928 (2021)
  (source licensed under CC BY 4.0).
-/

public section

open scoped BigOperators
open Matrix ProbabilityTheory

namespace GameTheory

section Polymatrix

/-- A polymatrix (separable network) game on an undirected simple graph `graph : SimpleGraph V`,
assigning to each ordered pair `(k, l)` of players a real payoff matrix
`payoffMatrix k l : Matrix (S k) (S l) ℝ` evaluated along edges `{k, l}` of `graph`. -/
@[ext]
structure PolymatrixGame (V : Type*) (S : V → Type*) where
  /-- Underlying interaction network of players. -/
  graph : SimpleGraph V
  /-- Bilateral payoff matrix of player `k` against player `l`. -/
  payoffMatrix : ∀ k l, Matrix (S k) (S l) ℝ

namespace PolymatrixGame

section Payoffs

variable {V : Type*} [Fintype V] {S : V → Type*}

/-- Pure-strategy payoff $\sum_{l : G.\mathrm{Adj}\; k\; l} A_{kl}(s_k, s_l)$ of player `k` at
pure action profile `s : ∀ l, S l`. -/
noncomputable def purePayoff (Γ : PolymatrixGame V S) (k : V) (s : ∀ l, S l) : ℝ :=
  by classical exact ∑ l with Γ.graph.Adj k l, Γ.payoffMatrix k l (s k) (s l)

/-- Definitional unfolding of `PolymatrixGame.purePayoff` with decidable adjacency. -/
theorem purePayoff_def (Γ : PolymatrixGame V S) [DecidableRel Γ.graph.Adj]
    (k : V) (s : ∀ l, S l) :
    Γ.purePayoff k s = ∑ l with Γ.graph.Adj k l, Γ.payoffMatrix k l (s k) (s l) := by
  simp only [purePayoff]
  congr 1; ext l; simp only [Finset.mem_filter, Finset.mem_univ, true_and]

/-- Conditional-sum formula for `PolymatrixGame.purePayoff`. -/
theorem purePayoff_eq_sum_ite (Γ : PolymatrixGame V S) [DecidableRel Γ.graph.Adj]
    (k : V) (s : ∀ l, S l) :
    Γ.purePayoff k s = ∑ l, if Γ.graph.Adj k l then Γ.payoffMatrix k l (s k) (s l) else 0 := by
  rw [purePayoff_def, Finset.sum_filter]

variable [∀ k, Fintype (S k)]

/-- Pure-action expected reward vector $r_k(x) \in \mathbb{R}^{S_k}$ of player `k` against ambient
strategy profile `x : ∀ l, S l → ℝ`, with $i$-th entry
$\sum_{l : G.\mathrm{Adj}\; k\; l} (A_{kl} x_l)_i$. -/
noncomputable def pureActionReward (Γ : PolymatrixGame V S) (k : V)
    (x : ∀ l, S l → ℝ) (i : S k) : ℝ :=
  by classical exact ∑ l with Γ.graph.Adj k l, (Γ.payoffMatrix k l *ᵥ x l) i

/-- Definitional unfolding of `PolymatrixGame.pureActionReward` with decidable adjacency. -/
theorem pureActionReward_def (Γ : PolymatrixGame V S) [DecidableRel Γ.graph.Adj]
    (k : V) (x : ∀ l, S l → ℝ) (i : S k) :
    Γ.pureActionReward k x i = ∑ l with Γ.graph.Adj k l, (Γ.payoffMatrix k l *ᵥ x l) i := by
  simp only [pureActionReward]
  congr 1; ext l; simp only [Finset.mem_filter, Finset.mem_univ, true_and]

/-- Explicit double-sum formula for `PolymatrixGame.pureActionReward`. -/
theorem pureActionReward_eq_sum (Γ : PolymatrixGame V S) [DecidableRel Γ.graph.Adj]
    (k : V) (x : ∀ l, S l → ℝ) (i : S k) :
    Γ.pureActionReward k x i =
      ∑ l with Γ.graph.Adj k l, ∑ j : S l, Γ.payoffMatrix k l i j * x l j := by
  rw [pureActionReward_def]
  exact Finset.sum_congr rfl fun l _ ↦ rfl

/-- Continuity of `x ↦ Γ.pureActionReward k x` on the ambient profile space. -/
@[fun_prop]
theorem continuous_pureActionReward (Γ : PolymatrixGame V S) (k : V) :
    Continuous (fun x : ∀ l, S l → ℝ ↦ Γ.pureActionReward k x) := by
  classical
  refine continuous_pi fun i ↦ ?_
  have heq : (fun x : ∀ l, S l → ℝ ↦ Γ.pureActionReward k x i) =
      fun x ↦ ∑ l with Γ.graph.Adj k l, ∑ j : S l, Γ.payoffMatrix k l i j * x l j := by
    ext x; exact Γ.pureActionReward_eq_sum k x i
  rw [heq]; fun_prop

/-- Because `Γ.graph` is loopless, `Γ.pureActionReward k x` does not depend on `x k`. -/
@[simp, grind =]
theorem pureActionReward_update_self [DecidableEq V] (Γ : PolymatrixGame V S) (k : V)
    (x : ∀ l, S l → ℝ) (y : S k → ℝ) :
    Γ.pureActionReward k (Function.update x k y) = Γ.pureActionReward k x := by
  classical
  ext i
  simp only [pureActionReward_def]
  refine Finset.sum_congr rfl fun l hl ↦ ?_
  have hlk : l ≠ k := (Γ.graph.ne_of_adj (Finset.mem_filter.mp hl).2).symm
  rw [Function.update_of_ne hlk]

/-- Expected (mixed) payoff $u_k(x) = \sum_{l : G.\mathrm{Adj}\; k\; l} x_k^\top A_{kl} x_l$ of
player `k` at ambient profile `x : ∀ l, S l → ℝ`. -/
noncomputable def mixedPayoff (Γ : PolymatrixGame V S) (k : V) (x : ∀ l, S l → ℝ) : ℝ :=
  by classical exact ∑ l with Γ.graph.Adj k l, x k ⬝ᵥ (Γ.payoffMatrix k l *ᵥ x l)

/-- Definitional unfolding of `PolymatrixGame.mixedPayoff` with decidable adjacency. -/
theorem mixedPayoff_def (Γ : PolymatrixGame V S) [DecidableRel Γ.graph.Adj]
    (k : V) (x : ∀ l, S l → ℝ) :
    Γ.mixedPayoff k x = ∑ l with Γ.graph.Adj k l, x k ⬝ᵥ (Γ.payoffMatrix k l *ᵥ x l) := by
  simp only [mixedPayoff]
  congr 1; ext l; simp only [Finset.mem_filter, Finset.mem_univ, true_and]

/-- Dot-product factorization $u_k(x) = x_k^\top r_k(x)$. -/
theorem mixedPayoff_eq_dotProduct_pureActionReward (Γ : PolymatrixGame V S) (k : V)
    (x : ∀ l, S l → ℝ) :
    Γ.mixedPayoff k x = x k ⬝ᵥ Γ.pureActionReward k x := by
  classical
  simp only [mixedPayoff_def, dotProduct, pureActionReward_def, Finset.mul_sum]
  exact Finset.sum_comm

/-- Continuity of `Γ.mixedPayoff k` on the ambient profile space. -/
@[fun_prop]
theorem continuous_mixedPayoff (Γ : PolymatrixGame V S) (k : V) :
    Continuous (Γ.mixedPayoff k) := by
  have heq : Γ.mixedPayoff k = fun x ↦ ∑ i : S k, x k i * Γ.pureActionReward k x i := by
    ext x; exact Γ.mixedPayoff_eq_dotProduct_pureActionReward k x
  rw [heq]
  have hcoord (i : S k) : Continuous (fun x : ∀ l, S l → ℝ ↦ Γ.pureActionReward k x i) :=
    (continuous_apply i).comp (Γ.continuous_pureActionReward k)
  fun_prop

/-- Updating player `k`'s strategy to `y` evaluates as `y ⬝ᵥ Γ.pureActionReward k x`. -/
theorem mixedPayoff_update_eq_dotProduct [DecidableEq V] (Γ : PolymatrixGame V S) (k : V)
    (x : ∀ l, S l → ℝ) (y : S k → ℝ) :
    Γ.mixedPayoff k (Function.update x k y) = y ⬝ᵥ Γ.pureActionReward k x := by
  rw [mixedPayoff_eq_dotProduct_pureActionReward, Function.update_self,
    pureActionReward_update_self]

/-- Unilateral pure-action deviation `Pi.single i 1` evaluates `mixedPayoff` to
`pureActionReward k x i`. -/
@[simp, grind =]
theorem mixedPayoff_update_single [DecidableEq V] (Γ : PolymatrixGame V S) (k : V)
    [DecidableEq (S k)] (x : ∀ l, S l → ℝ) (i : S k) :
    Γ.mixedPayoff k (Function.update x k (Pi.single i 1)) = Γ.pureActionReward k x i := by
  rw [mixedPayoff_update_eq_dotProduct, single_dotProduct, one_mul]

/-- Evaluating `pureActionReward` on pure point-mass vectors `Pi.single (s l) 1`. -/
@[simp]
theorem pureActionReward_pi_single [∀ l, DecidableEq (S l)] (Γ : PolymatrixGame V S) (k : V)
    (s : ∀ l, S l) (i : S k) :
    Γ.pureActionReward k (fun l ↦ Pi.single (s l) (1 : ℝ)) i =
      (by classical exact ∑ l with Γ.graph.Adj k l, Γ.payoffMatrix k l i (s l)) := by
  classical
  simp only [pureActionReward_def, mulVec_single]
  exact Finset.sum_congr rfl fun l _ ↦ mul_one _

/-- Evaluating `mixedPayoff` on pure point-mass vectors recovers `purePayoff`. -/
@[simp]
theorem mixedPayoff_pi_single [∀ l, DecidableEq (S l)] (Γ : PolymatrixGame V S) (k : V)
    (s : ∀ l, S l) :
    Γ.mixedPayoff k (fun l ↦ Pi.single (s l) (1 : ℝ)) = Γ.purePayoff k s := by
  classical
  rw [mixedPayoff_eq_dotProduct_pureActionReward, single_dotProduct, one_mul,
    pureActionReward_pi_single, purePayoff_def]

/-- On the product of probability simplices $\prod_l \Delta(S_l)$, `Γ.mixedPayoff k x` coincides
with `GameTheory.multilinearPayoff Γ.purePayoff k x`. -/
theorem mixedPayoff_eq_multilinearPayoff (Γ : PolymatrixGame V S) (k : V)
    {x : ∀ l, S l → ℝ} (hx : ∀ l, IsProbDist (x l)) :
    Γ.mixedPayoff k x = multilinearPayoff Γ.purePayoff k x := by
  classical
  rw [multilinearPayoff_def]
  simp_rw [purePayoff_def, Finset.mul_sum]
  rw [Finset.sum_comm, mixedPayoff_def]
  refine Finset.sum_congr rfl fun l hl ↦ ?_
  have hkl : k ≠ l := Γ.graph.ne_of_adj (Finset.mem_filter.mp hl).2
  let u₀ : V → (∀ m, S m) → ℝ := fun _ s ↦ Γ.payoffMatrix k l (s k) (s l)
  change x k ⬝ᵥ (Γ.payoffMatrix k l *ᵥ x l) = multilinearPayoff u₀ k x
  have hx_upd : x = Function.update x k (x k) := (Function.update_eq_self k x).symm
  conv_rhs => rw [hx_upd, multilinearPayoff_update_any_eq_sum u₀ k k x (x k)]
  simp only [dotProduct, mulVec]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  rw [Finset.mul_sum]
  let w₁ := Function.update x k (Pi.single i (1 : ℝ))
  have hw₁_l : w₁ l = x l := Function.update_of_ne hkl.symm _ _
  have hw₁_upd : w₁ = Function.update w₁ l (x l) := by
    ext m; by_cases hml : m = l
    · subst hml; simp [hw₁_l]
    · simp [hml]
  change _ = x k i * multilinearPayoff u₀ k w₁
  rw [hw₁_upd, multilinearPayoff_update_any_eq_sum u₀ k l w₁ (x l), Finset.mul_sum]
  refine Finset.sum_congr rfl fun j _ ↦ ?_
  let w₂ := Function.update w₁ l (Pi.single j (1 : ℝ))
  have hw₂_eval : multilinearPayoff u₀ k w₂ = Γ.payoffMatrix k l i j := by
    rw [multilinearPayoff_def]
    have hterm : ∀ s : ∀ m, S m,
        (∏ m, w₂ m (s m)) * u₀ k s = (∏ m, w₂ m (s m)) * Γ.payoffMatrix k l i j := fun s ↦ by
      by_cases hsk : s k = i
      · by_cases hsl : s l = j
        · simp [u₀, hsk, hsl]
        · have h0 : ∏ m, w₂ m (s m) = 0 :=
            Finset.prod_eq_zero (Finset.mem_univ l) (by simp [w₂, Pi.single_eq_of_ne hsl])
          simp [h0]
      · have h0 : ∏ m, w₂ m (s m) = 0 :=
          Finset.prod_eq_zero (Finset.mem_univ k)
            (by simp [w₂, w₁, Function.update_of_ne hkl, Pi.single_eq_of_ne hsk])
        simp [h0]
    simp_rw [hterm, ← Finset.sum_mul, ← Fintype.prod_sum]
    have hprod1 : (∏ m : V, ∑ b : S m, w₂ m b) = 1 := by
      refine Finset.prod_eq_one fun m _ ↦ ?_
      by_cases hml : m = l
      · subst hml; simp [w₂]
      · by_cases hmk : m = k
        · subst hmk; simp [w₂, w₁, hml]
        · simp [w₂, w₁, hml, hmk, (hx m).sum_eq_one]
    rw [hprod1, one_mul]
  change _ = x k i * (x l j * multilinearPayoff u₀ k w₂)
  rw [hw₂_eval]; ring

/-- Mixed Nash equilibrium predicate on $\prod_k \Delta(S_k)$ for polymatrix game `Γ`, defined as
`GameTheory.IsNashEquilibriumOn (fun k ↦ {y : S k → ℝ | IsProbDist y}) Γ.mixedPayoff`. -/
def IsMixedNash [DecidableEq V] (Γ : PolymatrixGame V S) (p : ∀ k, S k → ℝ) : Prop :=
  IsNashEquilibriumOn (fun k ↦ {y : S k → ℝ | IsProbDist y}) Γ.mixedPayoff p

/-- Definitional equality for `PolymatrixGame.IsMixedNash`. -/
theorem isMixedNash_def [DecidableEq V] (Γ : PolymatrixGame V S) (p : ∀ k, S k → ℝ) :
    Γ.IsMixedNash p =
      IsNashEquilibriumOn (fun k ↦ {y : S k → ℝ | IsProbDist y}) Γ.mixedPayoff p := by
  rfl

/-- Unilateral mixed-deviation characterization of `PolymatrixGame.IsMixedNash`. -/
@[simp, grind =]
theorem isMixedNash_iff [DecidableEq V] {Γ : PolymatrixGame V S} {p : ∀ k, S k → ℝ} :
    Γ.IsMixedNash p ↔
      (∀ k, IsProbDist (p k)) ∧
        ∀ k (y : S k → ℝ), IsProbDist y →
          Γ.mixedPayoff k (Function.update p k y) ≤ Γ.mixedPayoff k p :=
  isNashEquilibriumOn_iff

/-- Pure-action deviation characterization of `PolymatrixGame.IsMixedNash`: a simplex profile `p`
is a mixed Nash equilibrium if and only if no pure action `i : S k` strictly exceeds `u_k(p)`. -/
theorem isMixedNash_iff_pure [DecidableEq V] {Γ : PolymatrixGame V S} {p : ∀ k, S k → ℝ} :
    Γ.IsMixedNash p ↔
      (∀ k, IsProbDist (p k)) ∧
        ∀ k (i : S k), Γ.pureActionReward k p i ≤ Γ.mixedPayoff k p := by
  classical
  rw [isMixedNash_iff]
  refine and_congr_right fun _ ↦ ⟨fun h k i ↦ ?_, fun h k y hy ↦ ?_⟩
  · simpa only [mixedPayoff_update_single] using h k (Pi.single i 1) (isProbDist_pi_single i)
  · rw [mixedPayoff_update_eq_dotProduct]
    calc y ⬝ᵥ Γ.pureActionReward k p
        = ∑ i : S k, y i * Γ.pureActionReward k p i := rfl
      _ ≤ ∑ i : S k, y i * Γ.mixedPayoff k p :=
          Finset.sum_le_sum fun i _ ↦ mul_le_mul_of_nonneg_left (h k i) (hy.nonneg i)
      _ = (∑ i : S k, y i) * Γ.mixedPayoff k p := (Finset.sum_mul _ _ _).symm
      _ = Γ.mixedPayoff k p := by rw [hy.sum_eq_one, one_mul]

end Payoffs

/-! ### Global zero-sum and pairwise constant-sum polymatrix games -/

section ZeroSumDecomposition

variable {V : Type*} [Fintype V] {S : V → Type*}

/-- A polymatrix game `Γ` is pairwise constant-sum with constants `c : V → V → ℝ` if `c` is
symmetric, every edge game `{k, l}` satisfies $A_{kl}(i, j) + A_{lk}(j, i) = c_{kl}$ for all
pure actions $i, j$, and $\sum_{\{k, l\} \in E} c_{kl} = 0$. -/
def IsPairwiseConstantSumWith (Γ : PolymatrixGame V S) (c : V → V → ℝ) : Prop :=
  ∃ hc_symm : ∀ k l, c k l = c l k,
    (∀ k l, Γ.graph.Adj k l → ∀ (i : S k) (j : S l),
      Γ.payoffMatrix k l i j + Γ.payoffMatrix l k j i = c k l) ∧
    (by classical exact ∑ e ∈ Γ.graph.edgeFinset, Sym2.lift ⟨c, hc_symm⟩ e) = (0 : ℝ)

/-- Unfolding of `PolymatrixGame.IsPairwiseConstantSumWith` with decidable adjacency. -/
theorem isPairwiseConstantSumWith_iff (Γ : PolymatrixGame V S) [DecidableRel Γ.graph.Adj]
    {c : V → V → ℝ} :
    Γ.IsPairwiseConstantSumWith c ↔
      ∃ hc_symm : ∀ k l, c k l = c l k,
        (∀ k l, Γ.graph.Adj k l → ∀ (i : S k) (j : S l),
          Γ.payoffMatrix k l i j + Γ.payoffMatrix l k j i = c k l) ∧
        ∑ e ∈ Γ.graph.edgeFinset, Sym2.lift ⟨c, hc_symm⟩ e = (0 : ℝ) := by
  simp only [IsPairwiseConstantSumWith]
  refine exists_congr fun hc_symm ↦ and_congr_right fun _ ↦ ?_
  exact Eq.congr_left
    (Finset.sum_congr (by ext e; simp only [SimpleGraph.mem_edgeFinset]) fun _ _ ↦ rfl)

section FiniteActions

variable [∀ k, Fintype (S k)]

/-- A polymatrix game `Γ` is globally zero-sum if $\sum_{k \in V} u_k(x) = 0$ for every mixed
strategy profile $x \in \prod_k \Delta(S_k)$. -/
def IsZeroSum (Γ : PolymatrixGame V S) : Prop :=
  ∀ x : ∀ k, S k → ℝ, (∀ k, IsProbDist (x k)) → ∑ k : V, Γ.mixedPayoff k x = 0

/-- Definitional equality for `PolymatrixGame.IsZeroSum`. -/
theorem isZeroSum_def (Γ : PolymatrixGame V S) :
    Γ.IsZeroSum =
      (∀ x : ∀ k, S k → ℝ, (∀ k, IsProbDist (x k)) → ∑ k : V, Γ.mixedPayoff k x = 0) := by
  rfl

/-- Logical characterization of `PolymatrixGame.IsZeroSum`. -/
@[simp, grind =]
theorem isZeroSum_iff {Γ : PolymatrixGame V S} :
    Γ.IsZeroSum ↔
      ∀ x : ∀ k, S k → ℝ, (∀ k, IsProbDist (x k)) → ∑ k : V, Γ.mixedPayoff k x = 0 :=
  Iff.rfl

/-- Pure-profile characterization of `PolymatrixGame.IsZeroSum`. -/
theorem isZeroSum_iff_pure {Γ : PolymatrixGame V S} :
    Γ.IsZeroSum ↔ ∀ s : ∀ k, S k, ∑ k : V, Γ.purePayoff k s = 0 := by
  classical
  refine ⟨fun h s ↦ ?_, fun h x hx ↦ ?_⟩
  · simpa only [mixedPayoff_pi_single] using
      h (fun k ↦ Pi.single (s k) 1) (fun k ↦ isProbDist_pi_single (s k))
  · simp_rw [Γ.mixedPayoff_eq_multilinearPayoff _ hx, multilinearPayoff_def]
    rw [Finset.sum_comm]
    refine Finset.sum_eq_zero fun s _ ↦ ?_
    rw [← Finset.mul_sum, h s, mul_zero]

private lemma sum_adj_eq_sum_edgeFinset {G : SimpleGraph V} [DecidableRel G.Adj]
    (g : V → V → ℝ) :
    (∑ k : V, ∑ l with G.Adj k l, g k l) =
      ∑ e ∈ G.edgeFinset,
        Sym2.lift (⟨fun k l ↦ g k l + g l k, fun _ _ ↦ add_comm _ _⟩ :
          {f : V → V → ℝ // ∀ a b, f a b = f b a}) e := by
  classical
  let f : Sym2 V → ℝ :=
    Sym2.lift (⟨fun k l ↦ g k l + g l k, fun _ _ ↦ add_comm _ _⟩ :
      {f : V → V → ℝ // ∀ a b, f a b = f b a})
  have hswap : (∑ k : V, ∑ l with G.Adj k l, g k l) =
      ∑ k : V, ∑ l with G.Adj k l, g l k := by
    simp_rw [Finset.sum_filter]
    rw [Finset.sum_comm]
    exact Finset.sum_congr rfl fun k _ ↦ Finset.sum_congr rfl fun l _ ↦ by
      simp only [G.adj_comm]
  have hdart : (∑ k : V, ∑ l with G.Adj k l, (g k l + g l k)) = ∑ d : G.Dart, f d.edge := by
    simp_rw [Finset.sum_filter]
    rw [← Fintype.sum_prod_type', ← Finset.sum_filter]
    refine Finset.sum_bij (fun p hp ↦ (⟨p, (Finset.mem_filter.mp hp).2⟩ : G.Dart))
      (fun _ _ ↦ Finset.mem_univ _) (fun _ _ _ _ h ↦ congrArg SimpleGraph.Dart.toProd h)
      (fun d _ ↦ ⟨d.toProd, Finset.mem_filter.mpr ⟨Finset.mem_univ _, d.adj⟩, rfl⟩)
      fun _ _ ↦ rfl
  have hfiber : ∑ d : G.Dart, f d.edge = 2 * ∑ e ∈ G.edgeFinset, f e := by
    rw [← Finset.sum_fiberwise_of_maps_to
      (g := SimpleGraph.Dart.edge) (t := G.edgeFinset)
      (fun d _ ↦ G.mem_edgeFinset.mpr d.edge_mem), Finset.mul_sum]
    refine Finset.sum_congr rfl fun e he ↦ ?_
    have hconst : ∑ d ∈ Finset.univ.filter (fun d : G.Dart ↦ d.edge = e), f d.edge =
        ∑ _d ∈ Finset.univ.filter (fun d : G.Dart ↦ d.edge = e), f e :=
      Finset.sum_congr rfl fun d hd ↦ by rw [(Finset.mem_filter.mp hd).2]
    rw [hconst, Finset.sum_const, G.dart_edge_fiber_card e (G.mem_edgeFinset.mp he), nsmul_eq_mul,
      Nat.cast_ofNat]
  have h2 : 2 * (∑ k : V, ∑ l with G.Adj k l, g k l) =
      ∑ k : V, ∑ l with G.Adj k l, (g k l + g l k) := by
    simp_rw [Finset.sum_add_distrib]
    linarith [hswap]
  linarith

/-- Partitioning total mixed payoffs across unordered edges `Γ.graph.edgeFinset`. -/
theorem sum_mixedPayoff_eq_sum_edgeFinset (Γ : PolymatrixGame V S) [DecidableRel Γ.graph.Adj]
    (x : ∀ k, S k → ℝ) :
    (∑ k : V, Γ.mixedPayoff k x) =
      ∑ e ∈ Γ.graph.edgeFinset,
        Sym2.lift (⟨fun k l ↦ x k ⬝ᵥ (Γ.payoffMatrix k l *ᵥ x l) +
          x l ⬝ᵥ (Γ.payoffMatrix l k *ᵥ x k), fun _ _ ↦ add_comm _ _⟩ :
          {f : V → V → ℝ // ∀ a b, f a b = f b a}) e := by
  simp_rw [mixedPayoff_def]
  exact sum_adj_eq_sum_edgeFinset _

/-- Unordered-edge sum characterization of `PolymatrixGame.IsZeroSum`. -/
theorem isZeroSum_iff_edgeFinset (Γ : PolymatrixGame V S) [DecidableRel Γ.graph.Adj] :
    Γ.IsZeroSum ↔
      ∀ x : ∀ k, S k → ℝ, (∀ k, IsProbDist (x k)) →
        ∑ e ∈ Γ.graph.edgeFinset,
          Sym2.lift (⟨fun k l ↦ x k ⬝ᵥ (Γ.payoffMatrix k l *ᵥ x l) +
            x l ⬝ᵥ (Γ.payoffMatrix l k *ᵥ x k), fun _ _ ↦ add_comm _ _⟩ :
            {f : V → V → ℝ // ∀ a b, f a b = f b a}) e = 0 := by
  simp_rw [isZeroSum_iff, ← sum_mixedPayoff_eq_sum_edgeFinset]

/-- **Cai–Candogan–Daskalakis–Papadimitriou constant-sum decomposition**: every global zero-sum
polymatrix game with nonempty finite action sets is payoff-equivalent (at the level of both
`pureActionReward` and `mixedPayoff` on $\prod_k \Delta(S_k)$) to a pairwise constant-sum
polymatrix game on the same graph whose edge constants sum to zero. -/
theorem exists_pairwiseConstantSum_of_isZeroSum [∀ k, Nonempty (S k)]
    {Γ : PolymatrixGame V S} (hzs : Γ.IsZeroSum) :
    ∃ (Γ' : PolymatrixGame V S) (c : V → V → ℝ),
      Γ'.graph = Γ.graph ∧
      Γ'.IsPairwiseConstantSumWith c ∧
      (∀ x : ∀ k, S k → ℝ, (∀ k, IsProbDist (x k)) →
        ∀ k, Γ'.pureActionReward k x = Γ.pureActionReward k x) ∧
      (∀ x : ∀ k, S k → ℝ, (∀ k, IsProbDist (x k)) →
        ∀ k, Γ'.mixedPayoff k x = Γ.mixedPayoff k x) := by
  classical
  have hpure := isZeroSum_iff_pure.mp hzs
  let s₀ : ∀ k, S k := fun k ↦ Classical.arbitrary (S k)
  let d (k l : V) (i : S k) (j : S l) : ℝ :=
    Γ.payoffMatrix k l i j + Γ.payoffMatrix l k j i
  have hd_symm (k l : V) (i : S k) (j : S l) : d k l i j = d l k j i := add_comm _ _
  have hsum_d (s : ∀ k, S k) :
      ∑ e ∈ Γ.graph.edgeFinset,
        Sym2.lift (⟨fun k l ↦ d k l (s k) (s l), fun k l ↦ hd_symm k l (s k) (s l)⟩ :
          {f : V → V → ℝ // ∀ a b, f a b = f b a}) e = 0 := by
    have h1 := sum_adj_eq_sum_edgeFinset (G := Γ.graph)
      (fun k l ↦ Γ.payoffMatrix k l (s k) (s l))
    simp_rw [← purePayoff_def] at h1
    simpa only [d] using h1.symm.trans (hpure s)
  have hdart_d (s : ∀ k, S k) :
      (∑ m : V, ∑ r with Γ.graph.Adj m r, d m r (s m) (s r)) = 0 := by
    have h1 := sum_adj_eq_sum_edgeFinset (G := Γ.graph)
      (fun m r ↦ Γ.payoffMatrix m r (s m) (s r))
    have h2 := sum_adj_eq_sum_edgeFinset (G := Γ.graph)
      (fun m r ↦ Γ.payoffMatrix r m (s r) (s m))
    simp_rw [← purePayoff_def] at h1
    have h10 : (∑ m : V, ∑ r with Γ.graph.Adj m r, Γ.payoffMatrix m r (s m) (s r)) = 0 := hpure s
    have h20 : (∑ m : V, ∑ r with Γ.graph.Adj m r, Γ.payoffMatrix r m (s r) (s m)) = 0 := by
      rw [h2, ← hsum_d s]
      refine Finset.sum_congr rfl fun e _ ↦ Sym2.ind (fun m r ↦ ?_) e
      simp only [Sym2.lift_mk, d]; ring
    simp_rw [d, Finset.sum_add_distrib]
    linarith
  have hstar1 (k : V) (i : S k) :
      (∑ l with Γ.graph.Adj k l, (d k l i (s₀ l) - d k l (s₀ k) (s₀ l))) = 0 := by
    let s₁ := Function.update s₀ k i
    have htwice : 2 * (∑ l with Γ.graph.Adj k l, (d k l i (s₀ l) - d k l (s₀ k) (s₀ l))) =
        ∑ m : V, ∑ r with Γ.graph.Adj m r, (d m r (s₁ m) (s₁ r) - d m r (s₀ m) (s₀ r)) := by
      have hexp : (∑ m : V, ∑ r with Γ.graph.Adj m r, (d m r (s₁ m) (s₁ r) - d m r (s₀ m) (s₀ r))) =
          (∑ r with Γ.graph.Adj k r, (d k r (s₁ k) (s₁ r) - d k r (s₀ k) (s₀ r))) +
          ∑ m ∈ Finset.univ.erase k,
            ∑ r with Γ.graph.Adj m r, (d m r (s₁ m) (s₁ r) - d m r (s₀ m) (s₀ r)) := by
        rw [← Finset.add_sum_erase Finset.univ _ (Finset.mem_univ k)]
      have hfirst : (∑ r with Γ.graph.Adj k r, (d k r (s₁ k) (s₁ r) - d k r (s₀ k) (s₀ r))) =
          ∑ l with Γ.graph.Adj k l, (d k l i (s₀ l) - d k l (s₀ k) (s₀ l)) := by
        refine Finset.sum_congr rfl fun l hl ↦ ?_
        have hlk : l ≠ k := (Γ.graph.ne_of_adj (Finset.mem_filter.mp hl).2).symm
        simp only [s₁, Function.update_self, Function.update_of_ne hlk]
      have hsecond : (∑ m ∈ Finset.univ.erase k,
          ∑ r with Γ.graph.Adj m r, (d m r (s₁ m) (s₁ r) - d m r (s₀ m) (s₀ r))) =
          ∑ l with Γ.graph.Adj k l, (d k l i (s₀ l) - d k l (s₀ k) (s₀ l)) := by
        have hinner (m : V) (hm : m ∈ Finset.univ.erase k) :
            (∑ r with Γ.graph.Adj m r, (d m r (s₁ m) (s₁ r) - d m r (s₀ m) (s₀ r))) =
              if Γ.graph.Adj k m then d k m i (s₀ m) - d k m (s₀ k) (s₀ m) else 0 := by
          have hmk : m ≠ k := Finset.ne_of_mem_erase hm
          by_cases hadj : Γ.graph.Adj k m
          · simp only [hadj, ↓reduceIte]
            rw [Finset.sum_eq_single k]
            · simp only [s₁, Function.update_of_ne hmk, Function.update_self, hd_symm m k]
            · intro r _ hrk
              simp only [s₁, Function.update_of_ne hmk, Function.update_of_ne hrk, sub_self]
            · intro hk; exact (hk (Finset.mem_filter.mpr ⟨Finset.mem_univ k, hadj.symm⟩)).elim
          · simp only [hadj, ↓reduceIte]
            refine Finset.sum_eq_zero fun r hr ↦ ?_
            have hrk : r ≠ k := fun h ↦ hadj (h ▸ (Finset.mem_filter.mp hr).2.symm)
            simp only [s₁, Function.update_of_ne hmk, Function.update_of_ne hrk, sub_self]
        have hno_loop : ¬ Γ.graph.Adj k k := Γ.graph.loopless.irrefl k
        rw [Finset.sum_congr rfl hinner,
          Finset.sum_erase_eq_sub (h := Finset.mem_univ k)]
        simp only [hno_loop, ↓reduceIte, sub_zero, ← Finset.sum_filter]
      linarith
    have hrhs0 : (∑ m : V, ∑ r with Γ.graph.Adj m r,
        (d m r (s₁ m) (s₁ r) - d m r (s₀ m) (s₀ r))) = 0 := by
      simp_rw [Finset.sum_sub_distrib, hdart_d s₁, hdart_d s₀, sub_self]
    linarith
  have hstar2 {k l : V} (hadj : Γ.graph.Adj k l) (i : S k) (j : S l) :
      d k l i j - d k l i (s₀ l) - d k l (s₀ k) j + d k l (s₀ k) (s₀ l) = 0 := by
    have hkl : k ≠ l := Γ.graph.ne_of_adj hadj
    let s₁ := Function.update s₀ k i
    let s₂ := Function.update s₀ l j
    let s₁₂ := Function.update s₁ l j
    have hs₁₂_k : s₁₂ k = i := by simp [s₁₂, s₁, Function.update_of_ne hkl]
    have hs₁₂_l : s₁₂ l = j := by simp [s₁₂]
    let φ (m r : V) : ℝ :=
      d m r (s₁₂ m) (s₁₂ r) - d m r (s₁ m) (s₁ r) - d m r (s₂ m) (s₂ r) + d m r (s₀ m) (s₀ r)
    have hφ_zero : (∑ m : V, ∑ r with Γ.graph.Adj m r, φ m r) = 0 := by
      simp only [φ, sub_eq_add_neg, Finset.sum_add_distrib, Finset.sum_neg_distrib,
        hdart_d s₁₂, hdart_d s₁, hdart_d s₂, hdart_d s₀, neg_zero, add_zero]
    have hφ_out {m r : V} (hm : m ≠ k ∧ m ≠ l) : φ m r = 0 := by
      have hm12 : s₁₂ m = s₀ m := by simp [s₁₂, s₁, hm.1, hm.2]
      have hm1 : s₁ m = s₀ m := by simp [s₁, hm.1]
      have hm2 : s₂ m = s₀ m := by simp [s₂, hm.2]
      by_cases hrk : r = k
      · subst hrk; simp [φ, hm12, hm1, hm2, hs₁₂_k, s₁, s₂, hkl]
      · by_cases hrl : r = l
        · subst hrl; simp [φ, hm12, hm1, hm2, hs₁₂_l, s₁, s₂, hkl.symm]
        · simp [φ, hm12, hm1, hm2, s₁₂, s₁, s₂, hrk, hrl]
    have hφ_k {r : V} (hrl : r ≠ l) : φ k r = 0 := by
      by_cases hrk : r = k
      · subst hrk; simp [φ, hs₁₂_k, s₁, s₂, hkl]
      · simp [φ, s₁₂, s₁, s₂, hkl, hrk, hrl]
    have hφ_l {r : V} (hrk : r ≠ k) : φ l r = 0 := by
      by_cases hrl : r = l
      · subst hrl; simp [φ, hs₁₂_l, s₁, s₂, hkl.symm]
      · simp [φ, s₁₂, s₁, s₂, hkl.symm, hrk, hrl]
    have hsum_eval : (∑ m : V, ∑ r with Γ.graph.Adj m r, φ m r) =
        2 * (d k l i j - d k l i (s₀ l) - d k l (s₀ k) j + d k l (s₀ k) (s₀ l)) := by
      rw [← Finset.add_sum_erase Finset.univ _ (Finset.mem_univ k),
        ← Finset.add_sum_erase (Finset.univ.erase k) _
          (Finset.mem_erase.mpr ⟨hkl.symm, Finset.mem_univ l⟩)]
      have hrest : (∑ m ∈ (Finset.univ.erase k).erase l, ∑ r with Γ.graph.Adj m r, φ m r) = 0 :=
        Finset.sum_eq_zero fun m hm ↦ Finset.sum_eq_zero fun r _ ↦
          hφ_out ⟨Finset.ne_of_mem_erase (Finset.mem_of_mem_erase hm), Finset.ne_of_mem_erase hm⟩
      have hk_sum : (∑ r with Γ.graph.Adj k r, φ k r) = φ k l :=
        Finset.sum_eq_single l (fun r _ hrl ↦ hφ_k hrl)
          (fun hl ↦ (hl (Finset.mem_filter.mpr ⟨Finset.mem_univ l, hadj⟩)).elim)
      have hl_sum : (∑ r with Γ.graph.Adj l r, φ l r) = φ l k :=
        Finset.sum_eq_single k (fun r _ hrk ↦ hφ_l hrk)
          (fun hk ↦ (hk (Finset.mem_filter.mpr ⟨Finset.mem_univ k, hadj.symm⟩)).elim)
      rw [hrest, add_zero, hk_sum, hl_sum]
      simp only [φ, hs₁₂_k, hs₁₂_l, s₁, s₂, Function.update_self, Function.update_of_ne hkl,
        Function.update_of_ne hkl.symm, hd_symm l k]
      ring
    linarith
  let c (k l : V) : ℝ := d k l (s₀ k) (s₀ l)
  let Γ' : PolymatrixGame V S :=
    { graph := Γ.graph
      payoffMatrix := fun k l ↦ Matrix.of fun i j ↦
        Γ.payoffMatrix k l i j - (d k l i (s₀ l) - d k l (s₀ k) (s₀ l)) }
  have hc_symm : ∀ k l, c k l = c l k := fun k l ↦ hd_symm k l (s₀ k) (s₀ l)
  have hrew : ∀ x : ∀ k, S k → ℝ, (∀ k, IsProbDist (x k)) →
      ∀ k, Γ'.pureActionReward k x = Γ.pureActionReward k x := by
    intro x hx k
    ext i
    rw [pureActionReward_eq_sum, pureActionReward_eq_sum]
    have hsplit : (∑ l with Γ.graph.Adj k l, ∑ j : S l, Γ'.payoffMatrix k l i j * x l j) =
        (∑ l with Γ.graph.Adj k l, ∑ j : S l, Γ.payoffMatrix k l i j * x l j) -
          ∑ l with Γ.graph.Adj k l, ∑ j : S l,
            (d k l i (s₀ l) - d k l (s₀ k) (s₀ l)) * x l j := by
      rw [← Finset.sum_sub_distrib]
      refine Finset.sum_congr rfl fun l _ ↦ ?_
      rw [← Finset.sum_sub_distrib]
      exact Finset.sum_congr rfl fun j _ ↦ by simp only [Γ', Matrix.of_apply, sub_mul]
    have hshift : (∑ l with Γ.graph.Adj k l,
        ∑ j : S l, (d k l i (s₀ l) - d k l (s₀ k) (s₀ l)) * x l j) = 0 := by
      have h1 : ∀ l, (∑ j : S l, (d k l i (s₀ l) - d k l (s₀ k) (s₀ l)) * x l j) =
          (d k l i (s₀ l) - d k l (s₀ k) (s₀ l)) := fun l ↦ by
        rw [← Finset.mul_sum, (hx l).sum_eq_one, mul_one]
      simp_rw [h1]
      exact hstar1 k i
    rw [hsplit, hshift, sub_zero]
  refine ⟨Γ', c, rfl, ?_, hrew, fun x hx k ↦ ?_⟩
  · rw [isPairwiseConstantSumWith_iff]
    refine ⟨hc_symm, fun k l hadj i j ↦ ?_, hsum_d s₀⟩
    simp only [Γ', Matrix.of_apply, c]
    have h2 := hstar2 hadj i j
    have hsym1 : d l k j (s₀ k) = d k l (s₀ k) j := hd_symm l k j (s₀ k)
    have hsym2 : d l k (s₀ l) (s₀ k) = d k l (s₀ k) (s₀ l) := hd_symm l k (s₀ l) (s₀ k)
    change (Γ.payoffMatrix k l i j - (d k l i (s₀ l) - d k l (s₀ k) (s₀ l))) +
      (Γ.payoffMatrix l k j i - (d l k j (s₀ k) - d l k (s₀ l) (s₀ k))) = d k l (s₀ k) (s₀ l)
    have hdef : Γ.payoffMatrix k l i j + Γ.payoffMatrix l k j i = d k l i j := rfl
    linarith
  · rw [mixedPayoff_eq_dotProduct_pureActionReward, mixedPayoff_eq_dotProduct_pureActionReward,
      hrew x hx k]

end FiniteActions

end ZeroSumDecomposition

end PolymatrixGame

/-! ### Three-player path separation witnesses -/

section Witnesses

private def pathThreeGraph : SimpleGraph (Fin 3) :=
  SimpleGraph.fromRel fun u v : Fin 3 ↦ (u = 0 ∧ v = 1) ∨ (u = 1 ∧ v = 2)

/-- Concrete three-player path polymatrix game whose individual edge encounters are non-zero-sum
($A_{01} + A_{10}^\top = 1 \neq 0$) yet which is globally zero-sum (`PolymatrixGame.IsZeroSum`) and
admits a pairwise constant-sum payoff-equivalent decomposition. -/
theorem exists_nontrivial_polymatrix_isZeroSum :
    ∃ Γ : PolymatrixGame (Fin 3) (fun _ ↦ Fin 2),
      Γ.IsZeroSum ∧
      Γ.graph.Adj 0 1 ∧
      Γ.payoffMatrix 0 1 0 0 + Γ.payoffMatrix 1 0 0 0 ≠ 0 := by
  let Γ : PolymatrixGame (Fin 3) (fun _ ↦ Fin 2) :=
    { graph := pathThreeGraph
      payoffMatrix := fun k l ↦
        if k = 0 ∧ l = 1 then Matrix.of fun _ _ ↦ (1 : ℝ)
        else if k = 1 ∧ l = 2 then Matrix.of fun _ _ ↦ (-1 : ℝ)
        else 0 }
  refine ⟨Γ, PolymatrixGame.isZeroSum_iff_pure.mpr fun s ↦ ?_, ?_, ?_⟩
  · classical
    simp only [Fin.sum_univ_three, PolymatrixGame.purePayoff_eq_sum_ite, Fin.isValue, Γ,
      pathThreeGraph, SimpleGraph.fromRel_adj]
    norm_num
  · simp [Γ, pathThreeGraph, SimpleGraph.fromRel_adj]
  · simp [Γ]

/-- Concrete three-player path polymatrix game failing `PolymatrixGame.IsZeroSum`. -/
theorem exists_nontrivial_polymatrix_not_isZeroSum :
    ∃ Γ : PolymatrixGame (Fin 3) (fun _ ↦ Fin 2), ¬ Γ.IsZeroSum := by
  let Γ : PolymatrixGame (Fin 3) (fun _ ↦ Fin 2) :=
    { graph := pathThreeGraph
      payoffMatrix := fun _ _ ↦ Matrix.of fun _ _ ↦ (1 : ℝ) }
  refine ⟨Γ, fun hzs ↦ ?_⟩
  have hp := PolymatrixGame.isZeroSum_iff_pure.mp hzs (fun _ ↦ 0)
  classical
  simp only [Fin.sum_univ_three, PolymatrixGame.purePayoff_eq_sum_ite, Fin.isValue, Γ,
    pathThreeGraph, SimpleGraph.fromRel_adj] at hp
  norm_num at hp

end Witnesses

end Polymatrix

end GameTheory

end
