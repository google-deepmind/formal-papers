module

public import PaperLib.Optimization.GameTheory.PotentialGame
public import Mathlib.Algebra.BigOperators.Group.Multiset.Defs
public import Mathlib.Order.Interval.Finset.Nat

import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Algebra.Order.BigOperators.Group.Multiset
import Mathlib.Data.Fintype.Pi
import Mathlib.Data.Fintype.Powerset
import Mathlib.Data.Set.Finite.Basic
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# Congestion Games, Approximate Cost Potentials, and Rosenthal's Theorem

This module develops cost-minimization strategic concepts, multiplicative $\rho$-approximate pure
Nash equilibria, Chen–Roughgarden $\rho$-approximate cost potential functions, atomic weighted
congestion games (`WeightedCongestionGame`), resource-load multiset calculus under unilateral and
bilateral deviations, social-cost decomposition across resources, and Rosenthal's exact potential
theorem for unweighted congestion games (Rosenthal, *Int. J. Game Theory* 2, 1973; Monderer and
Shapley, *Games Econ. Behav.* 14, 1996; Chen and Roughgarden, *Theory Comput.* 5, 2009).

## Main declarations

- `GameTheory.IsCostBestResponseOn`, `GameTheory.IsApproxCostNashEquilibriumOn`,
  `GameTheory.IsApproxCostMoveOn`: cost-minimizing best responses, multiplicative
  $\rho$-approximate pure Nash equilibria, and $\rho$-improving unilateral deviations.
- `GameTheory.IsApproxCostPotentialOn`,
  `GameTheory.IsApproxCostPotentialOn.isApproxCostNashEquilibriumOn_of_isMinOn`,
  `GameTheory.exists_isApproxCostNashEquilibriumOn_of_isApproxCostPotentialOn_finite`:
  $\rho$-approximate cost potentials and equilibrium existence at global potential minimizers under
  standard Lean axioms.
- `GameTheory.WeightedCongestionGame`: atomic weighted congestion game over arbitrary player type
  `ι` and resource type `E`, equipped with `users`, `userWeights`, `load`, `playerCost`,
  `socialCost`, and `IsUnweighted`.
- `GameTheory.WeightedCongestionGame.userWeights_update_le_cons_update`,
  `GameTheory.WeightedCongestionGame.load_update_le_add_weight`,
  `GameTheory.WeightedCongestionGame.socialCost_eq_sum_load_mul_latency`: unilateral and
  two-player multiset/load comparison bounds and resource-wise social-cost identity.
- `GameTheory.WeightedCongestionGame.rosenthalPotential`,
  `GameTheory.WeightedCongestionGame.isExactPotential_rosenthalPotential`,
  `GameTheory.WeightedCongestionGame.exists_isApproxCostNashEquilibriumOn_one_of_isUnweighted`:
  Rosenthal's potential function, exact potentiality on equal-weight congestion games, and pure
  Nash equilibrium existence on finite nonempty strategy families.
- `GameTheory.parallelLinkGame`, `GameTheory.exists_nontrivial_isApproxCostNashEquilibriumOn`,
  `GameTheory.exists_nontrivial_not_isApproxCostNashEquilibriumOn`: concrete two-player
  two-resource congestion game separating exact ($\rho = 1$) and $2$-approximate equilibria.

## References

* Ren Chunying, Wu Zijun, Xu Dachuan, Yang Xiaoguang, *$\frac{\rho}{1-\epsilon}$-approximate
  pure Nash equilibria algorithms for weighted congestion games and their runtimes*,
  arXiv:2208.11309 (2022) (source licensed under CC BY 4.0).
-/

public section

namespace GameTheory

section CostEquilibriaAndPotentials

variable {ι : Type*} {X : ι → Type*}

private lemma update_mem_univ_pi [DecidableEq ι] {S : ∀ i, Set (X i)} {x : ∀ j, X j}
    (hx : x ∈ Set.pi Set.univ S) {i : ι} {y : X i} (hy : y ∈ S i) :
    Function.update x i y ∈ Set.pi Set.univ S := by
  intro j _
  by_cases hji : j = i
  · subst hji; simpa only [Function.update_self] using hy
  · simpa only [Function.update_of_ne hji] using hx j trivial

/-- Strategy $y \in S_i$ is a constrained cost-minimizing best response for player $i$ against
profile $x$ on feasible sets $S$ if $y \in S_i$ and no unilateral replacement $z \in S_i$ yields a
strictly lower cost for player $i$. -/
def IsCostBestResponseOn [DecidableEq ι] (S : ∀ i, Set (X i))
    (c : ι → (∀ j, X j) → ℝ) (i : ι) (x : ∀ j, X j) (y : X i) : Prop :=
  y ∈ S i ∧ ∀ z ∈ S i, c i (Function.update x i y) ≤ c i (Function.update x i z)

/-- Definitional equality for `IsCostBestResponseOn`. -/
theorem isCostBestResponseOn_def [DecidableEq ι] (S : ∀ i, Set (X i))
    (c : ι → (∀ j, X j) → ℝ) (i : ι) (x : ∀ j, X j) (y : X i) :
    IsCostBestResponseOn S c i x y =
      (y ∈ S i ∧ ∀ z ∈ S i, c i (Function.update x i y) ≤ c i (Function.update x i z)) := by rfl

/-- Logical characterization of `IsCostBestResponseOn`. -/
@[simp, grind =]
theorem isCostBestResponseOn_iff [DecidableEq ι] {S : ∀ i, Set (X i)}
    {c : ι → (∀ j, X j) → ℝ} {i : ι} {x : ∀ j, X j} {y : X i} :
    IsCostBestResponseOn S c i x y ↔
      y ∈ S i ∧ ∀ z ∈ S i, c i (Function.update x i y) ≤ c i (Function.update x i z) := by rfl

/-- Feasibility of a constrained cost-minimizing best response. -/
theorem IsCostBestResponseOn.mem [DecidableEq ι] {S : ∀ i, Set (X i)}
    {c : ι → (∀ j, X j) → ℝ} {i : ι} {x : ∀ j, X j} {y : X i}
    (h : IsCostBestResponseOn S c i x y) : y ∈ S i := h.1

/-- Cost optimality inequality for a constrained cost-minimizing best response against $z \in S_i$.
-/
theorem IsCostBestResponseOn.le [DecidableEq ι] {S : ∀ i, Set (X i)}
    {c : ι → (∀ j, X j) → ℝ} {i : ι} {x : ∀ j, X j} {y z : X i}
    (h : IsCostBestResponseOn S c i x y) (hz : z ∈ S i) :
    c i (Function.update x i y) ≤ c i (Function.update x i z) := h.2 z hz

/-- Cost-minimizing best responses for $c$ coincide with payoff-maximizing best responses for the
negated cost profile $-c$. -/
theorem isCostBestResponseOn_iff_isBestResponseOn_neg [DecidableEq ι] {S : ∀ i, Set (X i)}
    {c : ι → (∀ j, X j) → ℝ} {i : ι} {x : ∀ j, X j} {y : X i} :
    IsCostBestResponseOn S c i x y ↔ IsBestResponseOn S (fun j z ↦ -c j z) i x y := by
  simp only [isCostBestResponseOn_iff, isBestResponseOn_iff, neg_le_neg_iff]

/-- Every finite nonempty strategy set $S_i$ admits a cost-minimizing best response against any
ambient profile $x$. -/
theorem exists_isCostBestResponseOn_of_finite [DecidableEq ι] {S : ∀ i, Set (X i)}
    (c : ι → (∀ j, X j) → ℝ) {i : ι} (x : ∀ j, X j) (hfin : (S i).Finite)
    (hne : (S i).Nonempty) :
    ∃ y, IsCostBestResponseOn S c i x y := by
  obtain ⟨y, hy_mem, hy_min⟩ :=
    Finset.exists_min_image hfin.toFinset (fun z ↦ c i (Function.update x i z))
      (hfin.toFinset_nonempty.mpr hne)
  exact ⟨y, hfin.mem_toFinset.mp hy_mem, fun z hz ↦ hy_min z (hfin.mem_toFinset.mpr hz)⟩

/-- Profile $x$ is a multiplicative $\rho$-approximate cost pure Nash equilibrium on $S$ if
$x_i \in S_i$ for every player $i$ and no unilateral deviation $y \in S_i$ reduces player $i$'s
cost below $\rho^{-1} c_i(x)$, written multiplicatively as $c_i(x) \le \rho \, c_i(x_{-i}, y)$. -/
def IsApproxCostNashEquilibriumOn [DecidableEq ι] (S : ∀ i, Set (X i))
    (c : ι → (∀ j, X j) → ℝ) (ρ : ℝ) (x : ∀ j, X j) : Prop :=
  (∀ i, x i ∈ S i) ∧ ∀ i, ∀ y ∈ S i, c i x ≤ ρ * c i (Function.update x i y)

/-- Definitional equality for `IsApproxCostNashEquilibriumOn`. -/
theorem isApproxCostNashEquilibriumOn_def [DecidableEq ι] (S : ∀ i, Set (X i))
    (c : ι → (∀ j, X j) → ℝ) (ρ : ℝ) (x : ∀ j, X j) :
    IsApproxCostNashEquilibriumOn S c ρ x =
      ((∀ i, x i ∈ S i) ∧ ∀ i, ∀ y ∈ S i, c i x ≤ ρ * c i (Function.update x i y)) := by rfl

/-- Logical characterization of `IsApproxCostNashEquilibriumOn`. -/
@[grind =]
theorem isApproxCostNashEquilibriumOn_iff [DecidableEq ι] {S : ∀ i, Set (X i)}
    {c : ι → (∀ j, X j) → ℝ} {ρ : ℝ} {x : ∀ j, X j} :
    IsApproxCostNashEquilibriumOn S c ρ x ↔
      (∀ i, x i ∈ S i) ∧ ∀ i, ∀ y ∈ S i, c i x ≤ ρ * c i (Function.update x i y) := by rfl

/-- Every coordinate of a $\rho$-approximate cost pure Nash equilibrium belongs to $S_i$. -/
theorem IsApproxCostNashEquilibriumOn.mem [DecidableEq ι] {S : ∀ i, Set (X i)}
    {c : ι → (∀ j, X j) → ℝ} {ρ : ℝ} {x : ∀ j, X j}
    (h : IsApproxCostNashEquilibriumOn S c ρ x) : ∀ i, x i ∈ S i := h.1

/-- Multiplicative unilateral stability bound for `IsApproxCostNashEquilibriumOn`. -/
theorem IsApproxCostNashEquilibriumOn.le [DecidableEq ι] {S : ∀ i, Set (X i)}
    {c : ι → (∀ j, X j) → ℝ} {ρ : ℝ} {x : ∀ j, X j}
    (h : IsApproxCostNashEquilibriumOn S c ρ x) {i : ι} {y : X i} (hy : y ∈ S i) :
    c i x ≤ ρ * c i (Function.update x i y) := h.2 i y hy

/-- Monotonicity of `IsApproxCostNashEquilibriumOn` in the approximation ratio $\rho$ when
unilateral deviation costs are nonnegative. -/
theorem IsApproxCostNashEquilibriumOn.mono_ratio [DecidableEq ι] {S : ∀ i, Set (X i)}
    {c : ι → (∀ j, X j) → ℝ} {ρ₁ ρ₂ : ℝ} {x : ∀ j, X j}
    (h : IsApproxCostNashEquilibriumOn S c ρ₁ x) (hρ : ρ₁ ≤ ρ₂)
    (hc : ∀ i, ∀ y ∈ S i, 0 ≤ c i (Function.update x i y)) :
    IsApproxCostNashEquilibriumOn S c ρ₂ x :=
  ⟨h.1, fun i y hy ↦ (h.2 i y hy).trans (mul_le_mul_of_nonneg_right hρ (hc i y hy))⟩

/-- A $1$-approximate cost pure Nash equilibrium for $c$ on $S$ coincides with an exact pure Nash
equilibrium for the negated payoff profile $-c$ on $S$. -/
@[simp]
theorem isApproxCostNashEquilibriumOn_one_iff [DecidableEq ι] {S : ∀ i, Set (X i)}
    {c : ι → (∀ j, X j) → ℝ} {x : ∀ j, X j} :
    IsApproxCostNashEquilibriumOn S c 1 x ↔ IsNashEquilibriumOn S (fun i y ↦ -c i y) x := by
  simp only [isApproxCostNashEquilibriumOn_iff, one_mul, isNashEquilibriumOn_iff, neg_le_neg_iff]

/-- A profile $x$ is a $1$-approximate cost pure Nash equilibrium on $S$ if and only if every
player's coordinate $x_i$ is a constrained cost-minimizing best response to $x$ on $S_i$. -/
theorem isApproxCostNashEquilibriumOn_one_iff_forall_isCostBestResponseOn [DecidableEq ι]
    {S : ∀ i, Set (X i)} {c : ι → (∀ j, X j) → ℝ} {x : ∀ j, X j} :
    IsApproxCostNashEquilibriumOn S c 1 x ↔ ∀ i, IsCostBestResponseOn S c i x (x i) := by
  rw [isApproxCostNashEquilibriumOn_one_iff, isNashEquilibriumOn_iff_forall_isBestResponseOn]
  exact forall_congr' fun _ ↦ isCostBestResponseOn_iff_isBestResponseOn_neg.symm

/-- Strategy $y \in S_i$ is a $\rho$-improving unilateral cost move for player $i$ from profile $x$
if $y \in S_i$ and $\rho \, c_i(x_{-i}, y) < c_i(x)$. -/
def IsApproxCostMoveOn [DecidableEq ι] (S : ∀ i, Set (X i))
    (c : ι → (∀ j, X j) → ℝ) (ρ : ℝ) (i : ι) (x : ∀ j, X j) (y : X i) : Prop :=
  y ∈ S i ∧ ρ * c i (Function.update x i y) < c i x

/-- Definitional equality for `IsApproxCostMoveOn`. -/
theorem isApproxCostMoveOn_def [DecidableEq ι] (S : ∀ i, Set (X i))
    (c : ι → (∀ j, X j) → ℝ) (ρ : ℝ) (i : ι) (x : ∀ j, X j) (y : X i) :
    IsApproxCostMoveOn S c ρ i x y = (y ∈ S i ∧ ρ * c i (Function.update x i y) < c i x) := by rfl

/-- Logical characterization of `IsApproxCostMoveOn`. -/
@[simp, grind =]
theorem isApproxCostMoveOn_iff [DecidableEq ι] {S : ∀ i, Set (X i)}
    {c : ι → (∀ j, X j) → ℝ} {ρ : ℝ} {i : ι} {x : ∀ j, X j} {y : X i} :
    IsApproxCostMoveOn S c ρ i x y ↔ y ∈ S i ∧ ρ * c i (Function.update x i y) < c i x := by rfl

/-- Feasibility of a $\rho$-improving unilateral move. -/
theorem IsApproxCostMoveOn.mem [DecidableEq ι] {S : ∀ i, Set (X i)}
    {c : ι → (∀ j, X j) → ℝ} {ρ : ℝ} {i : ι} {x : ∀ j, X j} {y : X i}
    (h : IsApproxCostMoveOn S c ρ i x y) : y ∈ S i := h.1

/-- Strict multiplicative cost reduction of a $\rho$-improving unilateral move. -/
theorem IsApproxCostMoveOn.lt [DecidableEq ι] {S : ∀ i, Set (X i)}
    {c : ι → (∀ j, X j) → ℝ} {ρ : ℝ} {i : ι} {x : ∀ j, X j} {y : X i}
    (h : IsApproxCostMoveOn S c ρ i x y) : ρ * c i (Function.update x i y) < c i x := h.2

/-- A feasible profile $x \in \prod_i S_i$ is a $\rho$-approximate cost pure Nash equilibrium if
and only if no player admits a $\rho$-improving unilateral move. -/
theorem isApproxCostNashEquilibriumOn_iff_not_exists_isApproxCostMoveOn [DecidableEq ι]
    {S : ∀ i, Set (X i)} {c : ι → (∀ j, X j) → ℝ} {ρ : ℝ} {x : ∀ j, X j}
    (hx : x ∈ Set.pi Set.univ S) :
    IsApproxCostNashEquilibriumOn S c ρ x ↔ ¬ ∃ i y, IsApproxCostMoveOn S c ρ i x y := by
  rw [isApproxCostNashEquilibriumOn_iff]
  constructor
  · rintro ⟨-, hle⟩ ⟨i, y, hy, hlt⟩
    exact not_lt_of_ge (hle i y hy) hlt
  · intro hno
    exact ⟨fun i ↦ hx i trivial, fun i y hy ↦ le_of_not_gt fun hlt ↦ hno ⟨i, y, hy, hlt⟩⟩

/-- When $y^* \in S_i$ is a cost-minimizing best response for player $i$ to $x$ and $\rho \ge 0$,
player $i$ admits a $\rho$-improving move from $x$ if and only if $y^*$ itself is $\rho$-improving.
-/
theorem exists_isApproxCostMoveOn_iff_of_isCostBestResponseOn [DecidableEq ι]
    {S : ∀ i, Set (X i)} {c : ι → (∀ j, X j) → ℝ} {ρ : ℝ} {i : ι} {x : ∀ j, X j}
    {yStar : X i} (hbr : IsCostBestResponseOn S c i x yStar) (hρ : 0 ≤ ρ) :
    (∃ y, IsApproxCostMoveOn S c ρ i x y) ↔ ρ * c i (Function.update x i yStar) < c i x := by
  constructor
  · rintro ⟨y, hy, hlt⟩
    exact (mul_le_mul_of_nonneg_left (hbr.le hy) hρ).trans_lt hlt
  · exact fun hlt ↦ ⟨yStar, hbr.mem, hlt⟩

/-- Map $\Phi$ is a Chen–Roughgarden $\rho$-approximate cost potential on $\prod_i S_i$ if every
unilateral deviation $y \in S_i$ from $x \in \prod_i S_i$ satisfies
$c_i(x) - \rho \, c_i(x_{-i}, y) \le \Phi(x) - \Phi(x_{-i}, y)$. -/
def IsApproxCostPotentialOn [DecidableEq ι] (S : ∀ i, Set (X i))
    (c : ι → (∀ j, X j) → ℝ) (ρ : ℝ) (Φ : (∀ j, X j) → ℝ) : Prop :=
  ∀ x ∈ Set.pi Set.univ S, ∀ i, ∀ y ∈ S i,
    c i x - ρ * c i (Function.update x i y) ≤ Φ x - Φ (Function.update x i y)

/-- Definitional equality for `IsApproxCostPotentialOn`. -/
theorem isApproxCostPotentialOn_def [DecidableEq ι] (S : ∀ i, Set (X i))
    (c : ι → (∀ j, X j) → ℝ) (ρ : ℝ) (Φ : (∀ j, X j) → ℝ) :
    IsApproxCostPotentialOn S c ρ Φ =
      (∀ x ∈ Set.pi Set.univ S, ∀ i, ∀ y ∈ S i,
        c i x - ρ * c i (Function.update x i y) ≤ Φ x - Φ (Function.update x i y)) := by rfl

/-- Logical characterization of `IsApproxCostPotentialOn`. -/
@[simp, grind =]
theorem isApproxCostPotentialOn_iff [DecidableEq ι] {S : ∀ i, Set (X i)}
    {c : ι → (∀ j, X j) → ℝ} {ρ : ℝ} {Φ : (∀ j, X j) → ℝ} :
    IsApproxCostPotentialOn S c ρ Φ ↔
      ∀ x ∈ Set.pi Set.univ S, ∀ i, ∀ y ∈ S i,
        c i x - ρ * c i (Function.update x i y) ≤ Φ x - Φ (Function.update x i y) := by rfl

/-- Every exact potential $\Phi$ for $c$ on $\prod_i S_i$ is a $1$-approximate cost potential for
$c$ on $\prod_i S_i$. -/
theorem isApproxCostPotentialOn_of_isExactPotentialOn [DecidableEq ι] {S : ∀ i, Set (X i)}
    {c : ι → (∀ j, X j) → ℝ} {Φ : (∀ j, X j) → ℝ} (h : IsExactPotentialOn S c Φ) :
    IsApproxCostPotentialOn S c 1 Φ := by
  intro x hx i y hy
  linarith [h x hx i y hy]

/-- Any global minimizer $x \in \prod_i S_i$ of a $\rho$-approximate cost potential $\Phi$ on
$\prod_i S_i$ is a $\rho$-approximate cost pure Nash equilibrium on $S$. -/
theorem IsApproxCostPotentialOn.isApproxCostNashEquilibriumOn_of_isMinOn [DecidableEq ι]
    {S : ∀ i, Set (X i)} {c : ι → (∀ j, X j) → ℝ} {ρ : ℝ} {Φ : (∀ j, X j) → ℝ}
    (hpot : IsApproxCostPotentialOn S c ρ Φ) {x : ∀ j, X j} (hx : x ∈ Set.pi Set.univ S)
    (hmin : IsMinOn Φ (Set.pi Set.univ S) x) :
    IsApproxCostNashEquilibriumOn S c ρ x := by
  rw [isApproxCostNashEquilibriumOn_iff]
  refine ⟨fun i ↦ hx i trivial, fun i y hy ↦ ?_⟩
  have hΦ : Φ x ≤ Φ (Function.update x i y) :=
    isMinOn_iff.mp hmin (Function.update x i y) (update_mem_univ_pi hx hy)
  linarith [hpot x hx i y hy]

/-- Every finite nonempty constrained game admitting a $\rho$-approximate cost potential $\Phi$
possesses a $\rho$-approximate cost pure Nash equilibrium attained at a global minimizer of $\Phi$
on $\prod_i S_i$. -/
theorem exists_isApproxCostNashEquilibriumOn_of_isApproxCostPotentialOn_finite [DecidableEq ι]
    {S : ∀ i, Set (X i)} {c : ι → (∀ j, X j) → ℝ} {ρ : ℝ} {Φ : (∀ j, X j) → ℝ}
    (hfin : (Set.pi Set.univ S).Finite) (hne : (Set.pi Set.univ S).Nonempty)
    (hpot : IsApproxCostPotentialOn S c ρ Φ) :
    ∃ x, IsApproxCostNashEquilibriumOn S c ρ x ∧ IsMinOn Φ (Set.pi Set.univ S) x := by
  obtain ⟨x, hx_mem, hx_min⟩ :=
    Finset.exists_min_image hfin.toFinset Φ (hfin.toFinset_nonempty.mpr hne)
  have hx : x ∈ Set.pi Set.univ S := hfin.mem_toFinset.mp hx_mem
  have hmin : IsMinOn Φ (Set.pi Set.univ S) x :=
    isMinOn_iff.mp (isMinOn_iff.mpr fun y hy ↦ hx_min y (hfin.mem_toFinset.mpr hy)) |>
      isMinOn_iff.mpr
  exact ⟨x, hpot.isApproxCostNashEquilibriumOn_of_isMinOn hx hmin, hmin⟩

end CostEquilibriaAndPotentials

/-! ### Weighted congestion games and Rosenthal's potential theorem -/

/-- An atomic weighted congestion game over player set `ι` and resource set `E`: each player
`u : ι` chooses a finite resource subset from `strategies u`, carries demand weight `weight u`, and
incurs weighted resource latency `latency e` evaluated at the aggregate load on each chosen
resource `e`. -/
@[ext]
structure WeightedCongestionGame (ι E : Type*) where
  /-- Feasible resource-subset strategies available to each player `u : ι`. -/
  strategies : ι → Set (Finset E)
  /-- Positive or nonnegative demand weight of each player `u : ι`. -/
  weight : ι → ℝ
  /-- Resource latency function mapping aggregate load to per-unit cost on `e : E`. -/
  latency : E → ℝ → ℝ

namespace WeightedCongestionGame

variable {ι E : Type*}

/-- Subset of players selecting resource `e` under strategy profile `S`. -/
noncomputable def users [Fintype ι] (_G : WeightedCongestionGame ι E) (S : ι → Finset E)
    (e : E) : Finset ι := by
  classical
  exact Finset.univ.filter fun u ↦ e ∈ S u

/-- Membership in `G.users S e` holds if and only if player `u` selects resource `e`. -/
@[simp, grind =]
theorem mem_users [Fintype ι] {G : WeightedCongestionGame ι E} {S : ι → Finset E} {e : E}
    {u : ι} : u ∈ G.users S e ↔ e ∈ S u := by
  classical
  simp [users]

/-- Unilateral update to a strategy containing `e` inserts `u` into `G.users S e`. -/
theorem users_update_of_mem [Fintype ι] [DecidableEq ι] {G : WeightedCongestionGame ι E}
    {S : ι → Finset E} {u : ι} {s' : Finset E} {e : E} (hs' : e ∈ s') :
    G.users (Function.update S u s') e = insert u (G.users S e) := by
  ext v
  simp only [mem_users, Finset.mem_insert]
  by_cases hvu : v = u
  · subst hvu; simp [hs']
  · simp [hvu]

/-- Unilateral update to a strategy omitting `e` erases `u` from `G.users S e`. -/
theorem users_update_of_notMem [Fintype ι] [DecidableEq ι] {G : WeightedCongestionGame ι E}
    {S : ι → Finset E} {u : ι} {s' : Finset E} {e : E} (hs' : e ∉ s') :
    G.users (Function.update S u s') e = (G.users S e).erase u := by
  ext v
  simp only [mem_users, Finset.mem_erase]
  by_cases hvu : v = u
  · subst hvu; simp [hs']
  · simp [hvu]

/-- Multiset of weights of players using resource `e` under strategy profile `S`. -/
noncomputable def userWeights [Fintype ι] (G : WeightedCongestionGame ι E) (S : ι → Finset E)
    (e : E) : Multiset ℝ :=
  (G.users S e).val.map G.weight

/-- Definitional equality for `userWeights`. -/
theorem userWeights_def [Fintype ι] (G : WeightedCongestionGame ι E) (S : ι → Finset E)
    (e : E) : G.userWeights S e = (G.users S e).val.map G.weight := by rfl

/-- Cardinality of `G.userWeights S e` equals `(G.users S e).card`. -/
@[simp]
theorem card_userWeights [Fintype ι] (G : WeightedCongestionGame ι E) (S : ι → Finset E)
    (e : E) : (G.userWeights S e).card = (G.users S e).card := by
  exact Multiset.card_map G.weight (G.users S e).val

/-- Characterization of membership in `G.userWeights S e`. -/
@[simp, grind =]
theorem mem_userWeights_iff [Fintype ι] {G : WeightedCongestionGame ι E} {S : ι → Finset E}
    {e : E} {x : ℝ} : x ∈ G.userWeights S e ↔ ∃ u : ι, e ∈ S u ∧ G.weight u = x := by
  simp [userWeights_def]

/-- Nonnegativity of all entries in `G.userWeights S e` under nonnegative player weights. -/
theorem userWeights_nonneg [Fintype ι] {G : WeightedCongestionGame ι E}
    (hw : ∀ u, 0 ≤ G.weight u) (S : ι → Finset E) (e : E) :
    ∀ x ∈ G.userWeights S e, 0 ≤ x := by
  rintro x hx
  rcases mem_userWeights_iff.mp hx with ⟨u, -, rfl⟩
  exact hw u

/-- If player `u` uses resource `e`, then `G.weight u` belongs to `G.userWeights S e`. -/
theorem weight_mem_userWeights_of_mem [Fintype ι] {G : WeightedCongestionGame ι E}
    {S : ι → Finset E} {u : ι} {e : E} (he : e ∈ S u) :
    G.weight u ∈ G.userWeights S e :=
  mem_userWeights_iff.mpr ⟨u, he, rfl⟩

/-- Joining resource `e` (`e ∉ S u`, `e ∈ s'`) adjoins `G.weight u` to `G.userWeights S e`. -/
theorem userWeights_update_of_notMem_of_mem [Fintype ι] [DecidableEq ι]
    {G : WeightedCongestionGame ι E} {S : ι → Finset E} {u : ι} {s' : Finset E} {e : E}
    (hu : e ∉ S u) (hs' : e ∈ s') :
    G.userWeights (Function.update S u s') e = G.weight u ::ₘ G.userWeights S e := by
  have hu' : u ∉ G.users S e := by simpa only [mem_users] using hu
  rw [userWeights_def, users_update_of_mem hs', Finset.insert_val_of_notMem hu',
    Multiset.map_cons, ← userWeights_def]

/-- Leaving resource `e` (`e ∈ S u`, `e ∉ s'`) removes one copy of `G.weight u` from
`G.userWeights S e`. -/
theorem userWeights_update_of_mem_of_notMem [Fintype ι] [DecidableEq ι]
    {G : WeightedCongestionGame ι E} {S : ι → Finset E} {u : ι} {s' : Finset E} {e : E}
    (hu : e ∈ S u) (hs' : e ∉ s') :
    G.weight u ::ₘ G.userWeights (Function.update S u s') e = G.userWeights S e := by
  have hu' : u ∈ G.users S e := mem_users.mpr hu
  have herase : u ∉ (G.users S e).erase u := Finset.notMem_erase u _
  rw [userWeights_def, users_update_of_notMem hs', ← Multiset.map_cons,
    ← Finset.insert_val_of_notMem herase, Finset.insert_erase hu', ← userWeights_def]

/-- Keeping resource `e` (`e ∈ S u`, `e ∈ s'`) leaves `G.userWeights S e` unchanged. -/
theorem userWeights_update_of_mem_of_mem [Fintype ι] [DecidableEq ι]
    {G : WeightedCongestionGame ι E} {S : ι → Finset E} {u : ι} {s' : Finset E} {e : E}
    (hu : e ∈ S u) (hs' : e ∈ s') :
    G.userWeights (Function.update S u s') e = G.userWeights S e := by
  rw [userWeights_def, users_update_of_mem hs', Finset.insert_eq_of_mem (mem_users.mpr hu),
    ← userWeights_def]

/-- Avoiding resource `e` before and after (`e ∉ S u`, `e ∉ s'`) leaves `G.userWeights S e`
unchanged. -/
theorem userWeights_update_of_notMem_of_notMem [Fintype ι] [DecidableEq ι]
    {G : WeightedCongestionGame ι E} {S : ι → Finset E} {u : ι} {s' : Finset E} {e : E}
    (hu : e ∉ S u) (hs' : e ∉ s') :
    G.userWeights (Function.update S u s') e = G.userWeights S e := by
  have hu' : u ∉ G.users S e := by simpa only [mem_users] using hu
  rw [userWeights_def, users_update_of_notMem hs', Finset.erase_eq_of_notMem hu',
    ← userWeights_def]

/-- Two-player unilateral comparison on a shared resource `e ∈ s`: the user-weight multiset on `e`
when `u` plays `s` is a submultiset of `G.weight u` adjoined to the user-weight multiset when `v`
plays `s`. -/
theorem userWeights_update_le_cons_update [Fintype ι] [DecidableEq ι]
    {G : WeightedCongestionGame ι E} {S : ι → Finset E} (u v : ι) {s : Finset E} {e : E}
    (hs : e ∈ s) :
    G.userWeights (Function.update S u s) e ≤
      G.weight u ::ₘ G.userWeights (Function.update S v s) e := by
  have hsub : (G.users S e).val ≤ (insert v (G.users S e)).val :=
    Finset.val_le_iff.mpr (Finset.subset_insert v (G.users S e))
  have hins : (insert u (G.users S e)).val ≤ u ::ₘ (insert v (G.users S e)).val := by
    by_cases hu : u ∈ G.users S e
    · rw [Finset.insert_eq_of_mem hu]
      exact hsub.trans (Multiset.le_cons_self _ _)
    · rw [Finset.insert_val_of_notMem hu]
      exact Multiset.cons_le_cons u hsub
  rw [userWeights_def, users_update_of_mem hs, userWeights_def, users_update_of_mem hs,
    ← Multiset.map_cons]
  exact Multiset.map_le_map hins

/-- Aggregate resource load on `e` under strategy profile `S`. -/
noncomputable def load [Fintype ι] (G : WeightedCongestionGame ι E) (S : ι → Finset E)
    (e : E) : ℝ :=
  (G.userWeights S e).sum

/-- Definitional equality for `load`. -/
theorem load_def [Fintype ι] (G : WeightedCongestionGame ι E) (S : ι → Finset E) (e : E) :
    G.load S e = (G.userWeights S e).sum := by rfl

/-- Resource load expressed as the finset sum of weights over `G.users S e`. -/
theorem load_eq_sum_users [Fintype ι] (G : WeightedCongestionGame ι E) (S : ι → Finset E)
    (e : E) : G.load S e = ∑ u ∈ G.users S e, G.weight u := by
  rw [load_def, userWeights_def, Finset.sum_map_val]

/-- Empty active-user set implies zero load on resource `e`. -/
theorem load_eq_zero_of_users_empty [Fintype ι] {G : WeightedCongestionGame ι E}
    {S : ι → Finset E} {e : E} (h : G.users S e = ∅) : G.load S e = 0 := by
  rw [load_eq_sum_users, h, Finset.sum_empty]

/-- Under nonnegative player weights, any user `u` of resource `e` contributes at most
`G.load S e`. -/
theorem weight_le_load_of_mem [Fintype ι] {G : WeightedCongestionGame ι E}
    (hw : ∀ v, 0 ≤ G.weight v) {S : ι → Finset E} {u : ι} {e : E} (he : e ∈ S u) :
    G.weight u ≤ G.load S e := by
  rw [load_eq_sum_users]
  exact Finset.single_le_sum (fun v _ ↦ hw v) (mem_users.mpr he)

/-- Nonnegativity of resource loads under nonnegative player weights. -/
theorem load_nonneg [Fintype ι] {G : WeightedCongestionGame ι E} (hw : ∀ v, 0 ≤ G.weight v)
    (S : ι → Finset E) (e : E) : 0 ≤ G.load S e := by
  rw [load_eq_sum_users]
  exact Finset.sum_nonneg fun v _ ↦ hw v

/-- Aggregate load on any resource is at most the total weight of all players when weights are
nonnegative. -/
theorem load_le_sum_weight [Fintype ι] {G : WeightedCongestionGame ι E}
    (hw : ∀ v, 0 ≤ G.weight v) (S : ι → Finset E) (e : E) :
    G.load S e ≤ ∑ v : ι, G.weight v := by
  rw [load_eq_sum_users]
  exact Finset.sum_le_univ_sum_of_nonneg hw

/-- Joining resource `e` increases `G.load S e` by `G.weight u`. -/
theorem load_update_of_notMem_of_mem [Fintype ι] [DecidableEq ι]
    {G : WeightedCongestionGame ι E} {S : ι → Finset E} {u : ι} {s' : Finset E} {e : E}
    (hu : e ∉ S u) (hs' : e ∈ s') :
    G.load (Function.update S u s') e = G.load S e + G.weight u := by
  rw [load_def, userWeights_update_of_notMem_of_mem hu hs', Multiset.sum_cons, ← load_def,
    add_comm]

/-- Leaving resource `e` decreases `G.load S e` by `G.weight u`. -/
theorem load_update_of_mem_of_notMem [Fintype ι] [DecidableEq ι]
    {G : WeightedCongestionGame ι E} {S : ι → Finset E} {u : ι} {s' : Finset E} {e : E}
    (hu : e ∈ S u) (hs' : e ∉ s') :
    G.load (Function.update S u s') e = G.load S e - G.weight u := by
  have h := congr_arg Multiset.sum (userWeights_update_of_mem_of_notMem (G := G) hu hs')
  rw [Multiset.sum_cons, ← load_def, ← load_def] at h
  linarith

/-- Keeping resource `e` preserves `G.load S e`. -/
theorem load_update_of_mem_of_mem [Fintype ι] [DecidableEq ι]
    {G : WeightedCongestionGame ι E} {S : ι → Finset E} {u : ι} {s' : Finset E} {e : E}
    (hu : e ∈ S u) (hs' : e ∈ s') :
    G.load (Function.update S u s') e = G.load S e := by
  rw [load_def, userWeights_update_of_mem_of_mem hu hs', ← load_def]

/-- Avoiding resource `e` before and after preserves `G.load S e`. -/
theorem load_update_of_notMem_of_notMem [Fintype ι] [DecidableEq ι]
    {G : WeightedCongestionGame ι E} {S : ι → Finset E} {u : ι} {s' : Finset E} {e : E}
    (hu : e ∉ S u) (hs' : e ∉ s') :
    G.load (Function.update S u s') e = G.load S e := by
  rw [load_def, userWeights_update_of_notMem_of_notMem hu hs', ← load_def]

/-- Two-player load bound on a shared resource `e ∈ s` under nonnegative weights:
`G.load (Function.update S u s) e ≤ G.load (Function.update S v s) e + G.weight u`. -/
theorem load_update_le_add_weight [Fintype ι] [DecidableEq ι] {G : WeightedCongestionGame ι E}
    (hw : ∀ z, 0 ≤ G.weight z) {S : ι → Finset E} (u v : ι) {s : Finset E} {e : E}
    (hs : e ∈ s) :
    G.load (Function.update S u s) e ≤ G.load (Function.update S v s) e + G.weight u := by
  obtain ⟨m, hm⟩ :=
    Multiset.le_iff_exists_add.mp (userWeights_update_le_cons_update (G := G) u v hs)
  have hm_nonneg : 0 ≤ m.sum := by
    refine Multiset.sum_nonneg fun x hx ↦ ?_
    have hmem : x ∈ G.weight u ::ₘ G.userWeights (Function.update S v s) e := by
      rw [hm]
      exact Multiset.mem_add.mpr (Or.inr hx)
    rcases Multiset.mem_cons.mp hmem with rfl | hmem'
    · exact hw u
    · exact G.userWeights_nonneg hw _ _ x hmem'
  have hsum := congr_arg Multiset.sum hm
  rw [Multiset.sum_cons, Multiset.sum_add, ← load_def, ← load_def] at hsum
  linarith

/-- Under uniform player weight `w₀`, the load on `e` equals `(G.users S e).card * w₀`. -/
theorem load_eq_card_mul_of_weight_eq [Fintype ι] {G : WeightedCongestionGame ι E} {w₀ : ℝ}
    (hw : ∀ u, G.weight u = w₀) (S : ι → Finset E) (e : E) :
    G.load S e = ((G.users S e).card : ℝ) * w₀ := by
  rw [load_eq_sum_users, Finset.sum_congr rfl fun u _ ↦ hw u, Finset.sum_const, nsmul_eq_mul]

/-- Individual cost incurred by player `u` under strategy profile `S`:
$c_u(S) = w_u \sum_{e \in S_u} \ell_e(\mathrm{load}_S(e))$. -/
noncomputable def playerCost [Fintype ι] (G : WeightedCongestionGame ι E) (u : ι)
    (S : ι → Finset E) : ℝ :=
  G.weight u * ∑ e ∈ S u, G.latency e (G.load S e)

/-- Definitional equality for `playerCost`. -/
theorem playerCost_def [Fintype ι] (G : WeightedCongestionGame ι E) :
    G.playerCost = fun u S ↦ G.weight u * ∑ e ∈ S u, G.latency e (G.load S e) := by rfl

/-- Pointwise evaluation of `playerCost`. -/
@[simp, grind =]
theorem playerCost_apply [Fintype ι] (G : WeightedCongestionGame ι E) (u : ι)
    (S : ι → Finset E) :
    G.playerCost u S = G.weight u * ∑ e ∈ S u, G.latency e (G.load S e) := by rfl

/-- Nonnegativity of `playerCost` when weights are nonnegative and latencies are nonnegative on
nonnegative loads. -/
theorem playerCost_nonneg [Fintype ι] {G : WeightedCongestionGame ι E}
    (hw : ∀ v, 0 ≤ G.weight v) (hℓ : ∀ e x, 0 ≤ x → 0 ≤ G.latency e x) (u : ι)
    (S : ι → Finset E) : 0 ≤ G.playerCost u S :=
  mul_nonneg (hw u) (Finset.sum_nonneg fun e _ ↦ hℓ e _ (G.load_nonneg hw S e))

/-- Utilitarian social cost summing all players' individual costs under profile `S`. -/
noncomputable def socialCost [Fintype ι] (G : WeightedCongestionGame ι E)
    (S : ι → Finset E) : ℝ :=
  ∑ u : ι, G.playerCost u S

/-- Definitional equality for `socialCost`. -/
theorem socialCost_def [Fintype ι] (G : WeightedCongestionGame ι E) :
    G.socialCost = fun S ↦ ∑ u : ι, G.playerCost u S := by rfl

/-- Pointwise evaluation of `socialCost`. -/
@[simp]
theorem socialCost_apply [Fintype ι] (G : WeightedCongestionGame ι E) (S : ι → Finset E) :
    G.socialCost S = ∑ u : ι, G.playerCost u S := by rfl

/-- Resource-wise decomposition of social cost:
$\sum_{u \in \iota} c_u(S) = \sum_{e \in E} \mathrm{load}_S(e) \, \ell_e(\mathrm{load}_S(e))$. -/
theorem socialCost_eq_sum_load_mul_latency [Fintype ι] [Fintype E]
    (G : WeightedCongestionGame ι E) (S : ι → Finset E) :
    G.socialCost S = ∑ e : E, G.load S e * G.latency e (G.load S e) := by
  classical
  rw [socialCost_apply]
  calc
    ∑ u : ι, G.playerCost u S
      = ∑ u : ι, ∑ e ∈ S u, G.weight u * G.latency e (G.load S e) :=
        Finset.sum_congr rfl fun u _ ↦ by rw [playerCost_apply, Finset.mul_sum]
    _ = ∑ u : ι, ∑ e : E, if e ∈ S u then G.weight u * G.latency e (G.load S e) else 0 :=
        Finset.sum_congr rfl fun u _ ↦ by
          rw [← Finset.sum_filter, Finset.filter_mem_eq_inter, Finset.univ_inter]
    _ = ∑ e : E, ∑ u : ι, if e ∈ S u then G.weight u * G.latency e (G.load S e) else 0 :=
        Finset.sum_comm
    _ = ∑ e : E, G.load S e * G.latency e (G.load S e) :=
        Finset.sum_congr rfl fun e _ ↦ by
          rw [load_eq_sum_users, Finset.sum_mul, ← Finset.sum_filter]
          exact Finset.sum_congr (by ext u; simp [mem_users]) fun _ _ ↦ rfl

/-- A weighted congestion game is unweighted (uniform-demand) if all players share the same weight.
-/
def IsUnweighted (G : WeightedCongestionGame ι E) : Prop :=
  ∀ u v : ι, G.weight u = G.weight v

/-- Definitional equality for `IsUnweighted`. -/
theorem isUnweighted_def (G : WeightedCongestionGame ι E) :
    G.IsUnweighted = (∀ u v : ι, G.weight u = G.weight v) := by rfl

/-- Logical characterization of `IsUnweighted`. -/
@[simp, grind =]
theorem isUnweighted_iff {G : WeightedCongestionGame ι E} :
    G.IsUnweighted ↔ ∀ u v : ι, G.weight u = G.weight v := by rfl

/-- Rosenthal's potential function for uniform player weight $w_0$:
$\Phi_{w_0}(S) = w_0 \sum_{e \in E} \sum_{m=1}^{|\mathrm{users}_S(e)|} \ell_e(m w_0)$. -/
noncomputable def rosenthalPotential [Fintype ι] [Fintype E] (G : WeightedCongestionGame ι E)
    (w₀ : ℝ) (S : ι → Finset E) : ℝ :=
  w₀ * ∑ e : E, ∑ m ∈ Finset.Icc 1 (G.users S e).card, G.latency e ((m : ℝ) * w₀)

/-- Definitional equality for `rosenthalPotential`. -/
theorem rosenthalPotential_def [Fintype ι] [Fintype E] (G : WeightedCongestionGame ι E)
    (w₀ : ℝ) : G.rosenthalPotential w₀ = fun S ↦
      w₀ * ∑ e : E, ∑ m ∈ Finset.Icc 1 (G.users S e).card, G.latency e ((m : ℝ) * w₀) := by rfl

/-- Pointwise evaluation of `rosenthalPotential`. -/
@[simp, grind =]
theorem rosenthalPotential_apply [Fintype ι] [Fintype E] (G : WeightedCongestionGame ι E)
    (w₀ : ℝ) (S : ι → Finset E) : G.rosenthalPotential w₀ S =
      w₀ * ∑ e : E, ∑ m ∈ Finset.Icc 1 (G.users S e).card, G.latency e ((m : ℝ) * w₀) := by rfl

private lemma sum_Icc_one_succ (f : ℕ → ℝ) (k : ℕ) :
    ∑ m ∈ Finset.Icc 1 (k + 1), f m = (∑ m ∈ Finset.Icc 1 k, f m) + f (k + 1) := by
  have hins : Finset.Icc 1 (k + 1) = insert (k + 1) (Finset.Icc 1 k) := by
    ext m
    simp only [Finset.mem_Icc, Finset.mem_insert]
    omega
  have hnotMem : k + 1 ∉ Finset.Icc 1 k := by simp
  rw [hins, Finset.sum_insert hnotMem, add_comm]

/-- Rosenthal's potential theorem: when every player has weight $w_0$, `G.rosenthalPotential w₀` is
an ambient exact potential for `G.playerCost` on $\iota \to \mathrm{Finset}\,E$. -/
theorem isExactPotential_rosenthalPotential [Fintype ι] [DecidableEq ι] [Fintype E]
    {G : WeightedCongestionGame ι E} {w₀ : ℝ} (hw : ∀ u, G.weight u = w₀) :
    IsExactPotential G.playerCost (G.rosenthalPotential w₀) := by
  classical
  intro S u s'
  let S' := Function.update S u s'
  have hS'u : S' u = s' := Function.update_self u s' S
  have hcost_S' : G.playerCost u S' =
      w₀ * ∑ e : E, if e ∈ s' then G.latency e (G.load S' e) else 0 := by
    rw [playerCost_apply, hw u, hS'u, ← Finset.sum_filter, Finset.filter_mem_eq_inter,
      Finset.univ_inter]
  have hcost_S : G.playerCost u S =
      w₀ * ∑ e : E, if e ∈ S u then G.latency e (G.load S e) else 0 := by
    rw [playerCost_apply, hw u, ← Finset.sum_filter, Finset.filter_mem_eq_inter,
      Finset.univ_inter]
  rw [hcost_S', hcost_S, rosenthalPotential_apply, rosenthalPotential_apply, ← mul_sub, ← mul_sub,
    ← Finset.sum_sub_distrib, ← Finset.sum_sub_distrib]
  congr 1
  refine Finset.sum_congr rfl fun e _ ↦ ?_
  by_cases hu : e ∈ S u <;> by_cases hs' : e ∈ s'
  · have husers : G.users S' e = G.users S e := by
      rw [users_update_of_mem hs', Finset.insert_eq_of_mem (mem_users.mpr hu)]
    simp only [hs', hu, ↓reduceIte]
    rw [load_update_of_mem_of_mem (G := G) hu hs', sub_self]
    change 0 =
      (∑ m ∈ Finset.Icc 1 (G.users S' e).card, G.latency e (↑m * w₀)) -
        ∑ m ∈ Finset.Icc 1 (G.users S e).card, G.latency e (↑m * w₀)
    rw [husers, sub_self]
  · have hu_mem : u ∈ G.users S e := mem_users.mpr hu
    have husers : G.users S' e = (G.users S e).erase u := users_update_of_notMem hs'
    have hcard : (G.users S e).card = (G.users S' e).card + 1 := by
      rw [husers, Finset.card_erase_add_one hu_mem]
    simp only [hs', hu, ↓reduceIte, zero_sub]
    rw [load_eq_card_mul_of_weight_eq hw S e, hcard]
    change -G.latency e (↑((G.users S' e).card + 1) * w₀) =
      (∑ m ∈ Finset.Icc 1 (G.users S' e).card, G.latency e (↑m * w₀)) -
        ∑ m ∈ Finset.Icc 1 ((G.users S' e).card + 1), G.latency e (↑m * w₀)
    rw [sum_Icc_one_succ, Nat.cast_add, Nat.cast_one]
    ring
  · have hu_notMem : u ∉ G.users S e := by simpa only [mem_users] using hu
    have husers : G.users S' e = insert u (G.users S e) := users_update_of_mem hs'
    have hcard : (G.users S' e).card = (G.users S e).card + 1 := by
      rw [husers, Finset.card_insert_of_notMem hu_notMem]
    simp only [hs', hu, ↓reduceIte, sub_zero]
    rw [load_eq_card_mul_of_weight_eq hw S' e]
    change G.latency e (↑(G.users S' e).card * w₀) =
      (∑ m ∈ Finset.Icc 1 (G.users S' e).card, G.latency e (↑m * w₀)) -
        ∑ m ∈ Finset.Icc 1 (G.users S e).card, G.latency e (↑m * w₀)
    rw [hcard, sum_Icc_one_succ, Nat.cast_add, Nat.cast_one]
    ring
  · have hu_notMem : u ∉ G.users S e := by simpa only [mem_users] using hu
    have husers : G.users S' e = G.users S e := by
      rw [users_update_of_notMem hs', Finset.erase_eq_of_notMem hu_notMem]
    simp only [hs', hu, ↓reduceIte, sub_self]
    change 0 =
      (∑ m ∈ Finset.Icc 1 (G.users S' e).card, G.latency e (↑m * w₀)) -
        ∑ m ∈ Finset.Icc 1 (G.users S e).card, G.latency e (↑m * w₀)
    rw [husers, sub_self]

/-- Pure Nash equilibrium existence for finite unweighted congestion games: if `ι` and `E` are
finite with `ι` nonempty, every player's feasible strategy set is nonempty, and `G` is unweighted,
then `G` admits an exact ($1$-approximate) cost pure Nash equilibrium on `G.strategies`. -/
theorem exists_isApproxCostNashEquilibriumOn_one_of_isUnweighted [Fintype ι] [Nonempty ι]
    [DecidableEq ι] [Finite E] {G : WeightedCongestionGame ι E}
    (hS : ∀ u, (G.strategies u).Nonempty) (huw : G.IsUnweighted) :
    ∃ S, IsApproxCostNashEquilibriumOn G.strategies G.playerCost 1 S := by
  classical
  cases nonempty_fintype E
  let u₀ : ι := Classical.arbitrary ι
  have hw : ∀ u, G.weight u = G.weight u₀ := fun u ↦ huw u u₀
  have hpot : IsApproxCostPotentialOn G.strategies G.playerCost 1
      (G.rosenthalPotential (G.weight u₀)) :=
    isApproxCostPotentialOn_of_isExactPotentialOn
      ((G.isExactPotential_rosenthalPotential hw).isExactPotentialOn G.strategies)
  have hfin : (Set.pi Set.univ G.strategies).Finite := Set.toFinite _
  have hne : (Set.pi Set.univ G.strategies).Nonempty :=
    ⟨fun u ↦ (hS u).choose, fun u _ ↦ (hS u).choose_spec⟩
  obtain ⟨S, hSeq, -⟩ :=
    exists_isApproxCostNashEquilibriumOn_of_isApproxCostPotentialOn_finite hfin hne hpot
  exact ⟨S, hSeq⟩

end WeightedCongestionGame

/-! ### Concrete two-player two-resource congestion game witnesses -/

section ParallelLinkWitnesses

/-- Two-player, two-link routing game with unit player weights, singleton-link strategies
`{{0}, {1}}`, and linear link latency $\ell_e(x) = x$. -/
def parallelLinkGame : WeightedCongestionGame (Fin 2) (Fin 2) where
  strategies := fun _ ↦ {{0}, {1}}
  weight := fun _ ↦ 1
  latency := fun _ x ↦ x

private lemma playerCost_parallelLinkGame_singleton {u : Fin 2}
    {S : Fin 2 → Finset (Fin 2)} {e : Fin 2} (hSu : S u = {e}) :
    parallelLinkGame.playerCost u S = parallelLinkGame.load S e := by
  rw [WeightedCongestionGame.playerCost_apply, hSu, Finset.sum_singleton]
  change 1 * parallelLinkGame.load S e = parallelLinkGame.load S e
  exact one_mul _

private lemma load_parallelLinkGame_split_zero :
    parallelLinkGame.load ![{0}, {1}] 0 = 1 := by
  have husers : parallelLinkGame.users ![{0}, {1}] 0 = {0} := by
    ext v; fin_cases v <;> simp
  rw [WeightedCongestionGame.load_eq_sum_users, husers, Finset.sum_singleton]
  rfl

private lemma load_parallelLinkGame_split_one :
    parallelLinkGame.load ![{0}, {1}] 1 = 1 := by
  have husers : parallelLinkGame.users ![{0}, {1}] 1 = {1} := by
    ext v; fin_cases v <;> simp
  rw [WeightedCongestionGame.load_eq_sum_users, husers, Finset.sum_singleton]
  rfl

private lemma load_parallelLinkGame_congested_zero :
    parallelLinkGame.load (fun _ ↦ {0}) 0 = 2 := by
  have husers : parallelLinkGame.users (fun _ ↦ {0}) 0 = Finset.univ := by
    ext v; simp
  rw [WeightedCongestionGame.load_eq_sum_users, husers]
  change ∑ _u : Fin 2, (1 : ℝ) = 2
  norm_num

private lemma load_parallelLinkGame_congested_one :
    parallelLinkGame.load (fun _ ↦ {0}) 1 = 0 := by
  have husers : parallelLinkGame.users (fun _ ↦ {0}) 1 = ∅ := by
    ext v; simp
  rw [WeightedCongestionGame.load_eq_sum_users, husers, Finset.sum_empty]

/-- Split routing `0 ↦ {0}`, `1 ↦ {1}` on `parallelLinkGame` is an exact ($1$-approximate) cost
pure Nash equilibrium. -/
theorem isApproxCostNashEquilibriumOn_parallelLinkGame_split :
    IsApproxCostNashEquilibriumOn parallelLinkGame.strategies parallelLinkGame.playerCost 1
      ![{0}, {1}] := by
  rw [isApproxCostNashEquilibriumOn_iff]
  refine ⟨?_, ?_⟩
  · intro i
    fin_cases i <;> simp [parallelLinkGame]
  · intro i y hy
    have hy' : y = {0} ∨ y = {1} := by simpa [parallelLinkGame] using hy
    rcases Fin.exists_fin_two.mp ⟨i, rfl⟩ with rfl | rfl
    · rcases hy' with rfl | rfl
      · have hupd :
            Function.update (![{0}, {1}] : Fin 2 → Finset (Fin 2)) 0 {0} = ![{0}, {1}] := by
          ext v; fin_cases v <;> rfl
        rw [hupd, one_mul]
      · have h1 : parallelLinkGame.playerCost 0 ![{0}, {1}] = 1 :=
          (playerCost_parallelLinkGame_singleton rfl).trans load_parallelLinkGame_split_zero
        have h2 : parallelLinkGame.playerCost 0
            (Function.update (![{0}, {1}] : Fin 2 → Finset (Fin 2)) 0 {1}) = 2 := by
          rw [playerCost_parallelLinkGame_singleton (e := 1) (Function.update_self _ _ _),
            WeightedCongestionGame.load_update_of_notMem_of_mem (G := parallelLinkGame)
              (by decide) (by decide),
            load_parallelLinkGame_split_one]
          change (1 : ℝ) + 1 = 2
          norm_num
        linarith
    · rcases hy' with rfl | rfl
      · have h1 : parallelLinkGame.playerCost 1 ![{0}, {1}] = 1 :=
          (playerCost_parallelLinkGame_singleton rfl).trans load_parallelLinkGame_split_one
        have h2 : parallelLinkGame.playerCost 1
            (Function.update (![{0}, {1}] : Fin 2 → Finset (Fin 2)) 1 {0}) = 2 := by
          rw [playerCost_parallelLinkGame_singleton (e := 0) (Function.update_self _ _ _),
            WeightedCongestionGame.load_update_of_notMem_of_mem (G := parallelLinkGame)
              (by decide) (by decide),
            load_parallelLinkGame_split_zero]
          change (1 : ℝ) + 1 = 2
          norm_num
        linarith
      · have hupd :
            Function.update (![{0}, {1}] : Fin 2 → Finset (Fin 2)) 1 {1} = ![{0}, {1}] := by
          ext v; fin_cases v <;> rfl
        rw [hupd, one_mul]

/-- Congested routing `_ ↦ {0}` on `parallelLinkGame` is a $2$-approximate cost pure Nash
equilibrium. -/
theorem isApproxCostNashEquilibriumOn_parallelLinkGame_congested :
    IsApproxCostNashEquilibriumOn parallelLinkGame.strategies parallelLinkGame.playerCost 2
      (fun _ ↦ {0}) := by
  rw [isApproxCostNashEquilibriumOn_iff]
  refine ⟨fun _ ↦ by simp [parallelLinkGame], fun i y hy ↦ ?_⟩
  have hy' : y = {0} ∨ y = {1} := by simpa [parallelLinkGame] using hy
  have hcur : parallelLinkGame.playerCost i (fun _ ↦ {0}) = 2 :=
    (playerCost_parallelLinkGame_singleton (u := i) (S := fun _ ↦ {0}) (e := 0) rfl).trans
      load_parallelLinkGame_congested_zero
  rcases hy' with rfl | rfl
  · have hupd : Function.update (fun _ : Fin 2 ↦ ({0} : Finset (Fin 2))) i {0} = fun _ ↦ {0} :=
      Function.update_eq_self i _
    rw [hupd, hcur]
    norm_num
  · have hdev : parallelLinkGame.playerCost i
        (Function.update (fun _ : Fin 2 ↦ ({0} : Finset (Fin 2))) i {1}) = 1 := by
      rw [playerCost_parallelLinkGame_singleton (e := 1) (Function.update_self _ _ _),
        WeightedCongestionGame.load_update_of_notMem_of_mem (G := parallelLinkGame)
          (by decide) (by decide),
        load_parallelLinkGame_congested_one]
      change (0 : ℝ) + 1 = 1
      norm_num
    linarith

/-- Congested routing `_ ↦ {0}` on `parallelLinkGame` fails to be a $\rho$-approximate cost pure
Nash equilibrium for every $\rho < 2$. -/
theorem not_isApproxCostNashEquilibriumOn_parallelLinkGame_congested {ρ : ℝ} (hρ : ρ < 2) :
    ¬ IsApproxCostNashEquilibriumOn parallelLinkGame.strategies parallelLinkGame.playerCost ρ
      (fun _ ↦ {0}) := by
  intro heq
  have hle := heq.le (i := 0) (y := {1}) (by simp [parallelLinkGame])
  have hcur : parallelLinkGame.playerCost 0 (fun _ ↦ {0}) = 2 :=
    (playerCost_parallelLinkGame_singleton (u := 0) (S := fun _ ↦ {0}) (e := 0) rfl).trans
      load_parallelLinkGame_congested_zero
  have hdev : parallelLinkGame.playerCost 0
      (Function.update (fun _ : Fin 2 ↦ ({0} : Finset (Fin 2))) 0 {1}) = 1 := by
    rw [playerCost_parallelLinkGame_singleton (e := 1) (Function.update_self _ _ _),
      WeightedCongestionGame.load_update_of_notMem_of_mem (G := parallelLinkGame)
        (by decide) (by decide),
      load_parallelLinkGame_congested_one]
    change (0 : ℝ) + 1 = 1
    norm_num
  rw [hcur, hdev] at hle
  linarith

/-- Nontrivial positive witness for `IsApproxCostNashEquilibriumOn` on a two-player two-resource
congestion game. -/
theorem exists_nontrivial_isApproxCostNashEquilibriumOn :
    ∃ (G : WeightedCongestionGame (Fin 2) (Fin 2)) (S : Fin 2 → Finset (Fin 2)),
      (∀ u, (G.strategies u).Nontrivial) ∧
        IsApproxCostNashEquilibriumOn G.strategies G.playerCost 1 S :=
  ⟨parallelLinkGame, ![{0}, {1}],
    fun _ ↦ ⟨{0}, by simp [parallelLinkGame], {1}, by simp [parallelLinkGame], by decide⟩,
    isApproxCostNashEquilibriumOn_parallelLinkGame_split⟩

/-- Nontrivial separation witness on a two-player two-resource congestion game: a feasible profile
that is a $2$-approximate cost pure Nash equilibrium yet not a $1$-approximate cost pure Nash
equilibrium. -/
theorem exists_nontrivial_not_isApproxCostNashEquilibriumOn :
    ∃ (G : WeightedCongestionGame (Fin 2) (Fin 2)) (S : Fin 2 → Finset (Fin 2)),
      S ∈ Set.pi Set.univ G.strategies ∧ (∀ u, (G.strategies u).Nontrivial) ∧
        IsApproxCostNashEquilibriumOn G.strategies G.playerCost 2 S ∧
        ¬ IsApproxCostNashEquilibriumOn G.strategies G.playerCost 1 S :=
  ⟨parallelLinkGame, fun _ ↦ {0}, fun _ _ ↦ by simp [parallelLinkGame],
    fun _ ↦ ⟨{0}, by simp [parallelLinkGame], {1}, by simp [parallelLinkGame], by decide⟩,
    isApproxCostNashEquilibriumOn_parallelLinkGame_congested,
    not_isApproxCostNashEquilibriumOn_parallelLinkGame_congested (by norm_num)⟩

end ParallelLinkWitnesses

end GameTheory

end
