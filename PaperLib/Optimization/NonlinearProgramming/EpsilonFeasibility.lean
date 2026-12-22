module

public import Mathlib.Topology.Algebra.Ring.Real

import Mathlib.Analysis.SpecialFunctions.Log.Basic

/-!
# $\varepsilon$-Feasibility, Minimal Infeasibility, and Variable-Partition Reformulations

Foundational theory of $\varepsilon$-feasible relaxations, finite extended-real lower boundedness,
minimal infeasibility, and variable-partition value-function reformulations for
inequality-constrained nonlinear programs:

1. **Squared $\ell_2$ constraint violation (`Optimization.l2SqViolation`)**:
   $\sum_{k \in \iota} \max(c_k(x), 0)^2$, nonnegativity, exact zero characterization, composition
   under pullbacks, and pointwise/setwise/global continuity.
2. **Extended-real finite lower boundedness (`Optimization.IsRealBddBelow`)**: because `EReal`
   carries a `CompleteLinearOrder` with bottom element `⊥ = -∞`, Mathlib's `BddBelow` holds
   trivially on every subset of `EReal`. `IsRealBddBelow s` captures existence of a finite real
   lower bound `(m : EReal) ≤ v` for all `v ∈ s`, characterized equivalently by `sInf s ≠ ⊥`,
   together with finite infimum criteria when `s` has an element strictly below `⊤`.
3. **$\varepsilon$-Feasibility, optimal solutions, and minimal infeasibility**: `epsilonFeasibleSet`
   (`ENNReal.ofReal (l2SqViolation c x) ≤ ε` for `ε : ℝ≥0∞`), `IsEpsilonFeasible` (`ε`-F),
   `IsEpsilonFeasibleDefined` (`ε`-FD), `IsEpsilonFeasibleWellDefined` (`ε`-FWD),
   `IsEpsilonOptimalSol`, `0`-feasible specializations (`IsInfeasible`, `IsFeasible`,
   `IsFeasibleDefined`, `IsFeasibleWellDefined`, `IsOptimalSol`), and `HasMinimalInfeasibility`
   with uniqueness, finiteness (`μ < ⊤`), and global `l2SqViolation` minimization equivalence.
4. **Variable-partition reformulation and equivalence transport**: for a partitioned space
   `E₁ × E₂`, the parametric subproblem constraint `partitionSubConstraint`, optimal value function
   `partitionSubValue`, outer feasible set `partitionFeasibleSet`, unconditional `EReal` infimum
   equalities, bidirectional `FWD` / optimal-solution transfer between the primal `(P)` and
   reformulation `(R)` (`partition_reformulation_fwd_of_primal`,
   `primal_fwd_of_partition_reformulation`), parametric minimal infeasibility and `⊤`-FD transfer,
   and transport along equivalences `e : E ≃ E'` and `e : E ≃ E₁ × E₂`.
5. **Concrete witnesses on `ℝ` and `ℝ × ℝ`**: infeasible constraint `c(x) = exp x` with no minimal
   infeasibility, positive attained minimal infeasibility witness, `φ(y, z) = exp(|y| + z)` showing
   `(R)` can be `FWD` at every `y` while `S(y)` and `(P)` are `FD` and not `FWD`, and a positive
   constrained `ℝ × ℝ` partition witness.

## Main declarations

- **Squared $\ell_2$ violation**: `Optimization.l2SqViolation`, `Optimization.l2SqViolation_def`,
  `Optimization.l2SqViolation_apply`, `Optimization.l2SqViolation_nonneg`,
  `Optimization.l2SqViolation_eq_zero_iff`, `Optimization.l2SqViolation_pos_iff`,
  `Optimization.l2SqViolation_comp`, `Optimization.continuousAt_l2SqViolation`,
  `Optimization.continuousOn_l2SqViolation`, `Optimization.continuous_l2SqViolation`.
- **Extended-real finite lower boundedness**: `Optimization.IsRealBddBelow`,
  `Optimization.isRealBddBelow_def`, `Optimization.isRealBddBelow_iff`,
  `Optimization.isRealBddBelow_coe_iff`, `Optimization.isRealBddBelow_iff_sInf_ne_bot`,
  `Optimization.IsRealBddBelow.mono`, `Optimization.IsRealBddBelow.le_sInf`,
  `Optimization.IsRealBddBelow.sInf_ne_bot`, `Optimization.IsRealBddBelow.bot_lt_sInf`,
  `Optimization.IsRealBddBelow.mem_ne_bot`, `Optimization.sInf_lt_top_of_exists_lt_top`,
  `Optimization.sInf_coe_lt_top_of_nonempty`,
  `Optimization.IsRealBddBelow.sInf_lt_top_of_nonempty`,
  `Optimization.IsRealBddBelow.exists_real_eq_sInf`.
- **$\varepsilon$-Feasibility and minimal infeasibility**: `Optimization.epsilonFeasibleSet`,
  `Optimization.epsilonFeasibleSet_zero`, `Optimization.epsilonFeasibleSet_top`,
  `Optimization.epsilonFeasibleSet_mono`, `Optimization.mem_epsilonFeasibleSet_l2SqViolation`,
  `Optimization.isClosed_epsilonFeasibleSet`, `Optimization.IsEpsilonFeasible`,
  `Optimization.IsEpsilonFeasibleDefined`, `Optimization.IsEpsilonFeasibleWellDefined`,
  `Optimization.IsEpsilonOptimalSol`,
  `Optimization.isEpsilonFeasibleWellDefined_iff_exists_isEpsilonOptimalSol`,
  `Optimization.isEpsilonFeasibleWellDefined_iff_attains_sInf`,
  `Optimization.isEpsilonOptimalSol_coe_iff`, `Optimization.IsInfeasible`,
  `Optimization.IsFeasible`, `Optimization.IsFeasibleDefined`,
  `Optimization.IsFeasibleWellDefined`, `Optimization.IsOptimalSol`,
  `Optimization.HasMinimalInfeasibility`,
  `Optimization.HasMinimalInfeasibility.eq`, `Optimization.HasMinimalInfeasibility.lt_top`,
  `Optimization.hasMinimalInfeasibility_iff_isMinOn_l2SqViolation`,
  `Optimization.hasMinimalInfeasibility_of_isMinOn_l2SqViolation`.
- **Variable-partition reformulation and equivalence transport**:
  `Optimization.partitionSubConstraint`, `Optimization.partitionSubValue`,
  `Optimization.partitionFeasibleSet`,
  `Optimization.sInf_image_epsilonFeasibleSet_eq_sInf_partitionSubValue_univ`,
  `Optimization.sInf_image_epsilonFeasibleSet_eq_sInf_partitionSubValue`,
  `Optimization.IsPartitionReformFeasible`, `Optimization.IsPartitionReformFeasibleDefined`,
  `Optimization.IsPartitionReformFeasibleWellDefined`, `Optimization.IsPartitionReformOptimalSol`,
  `Optimization.partition_reformulation_fwd_of_primal`,
  `Optimization.primal_fwd_of_partition_reformulation`,
  `Optimization.exists_minimalInfeasibility_partitionSubConstraint`,
  `Optimization.isEpsilonFeasibleDefined_minimalInfeasibility_of_top_feasibleDefined`,
  `Optimization.existsUnique_minimalInfeasibility_defined_partitionSubConstraint`,
  `Optimization.partition_reformulation_fwd_of_primal_equiv`,
  `Optimization.primal_fwd_of_partition_reformulation_equiv`.
- **Concrete witnesses**: `Optimization.exists_isInfeasible_not_exists_hasMinimalInfeasibility`,
  `Optimization.exists_isInfeasible_hasMinimalInfeasibility_witness_real`,
  `Optimization.exists_partition_reform_optimal_subproblem_not_fwd`,
  `Optimization.exists_partition_reform_fwd_witness_prod_real`.

## References

* P. -Y. Bouchet, C. Audet, L. Bourdin, *A derivative-free approach to optimal control problems
  with piecewise constant Mayer cost function*, arXiv:2112.00413 (2021) (source licensed under
  CC BY 4.0).
-/

@[expose] public section

open Set
open scoped BigOperators ENNReal

namespace Optimization

/-! ### 1. Squared $\ell_2$ Constraint Violation -/

section L2SqViolation

variable {E ι : Type*} [Fintype ι]

/-- Squared $\ell_2$ constraint violation $\sum_{k \in \iota} \max(c_k(x), 0)^2$ for inequality
constraints $c_k(x) \le 0$. -/
def l2SqViolation (c : ι → E → ℝ) (x : E) : ℝ :=
  ∑ k : ι, (max (c k x) 0) ^ 2

/-- Definitional unfolding of `Optimization.l2SqViolation`. -/
theorem l2SqViolation_def (c : ι → E → ℝ) :
    l2SqViolation c = fun x ↦ ∑ k : ι, (max (c k x) 0) ^ 2 := rfl

@[simp, grind =]
theorem l2SqViolation_apply (c : ι → E → ℝ) (x : E) :
    l2SqViolation c x = ∑ k : ι, (max (c k x) 0) ^ 2 := rfl

/-- The squared $\ell_2$ constraint violation is everywhere nonnegative. -/
theorem l2SqViolation_nonneg (c : ι → E → ℝ) (x : E) : 0 ≤ l2SqViolation c x :=
  Finset.sum_nonneg fun _ _ ↦ sq_nonneg _

/-- `l2SqViolation c x = 0` iff every constraint satisfies `c k x ≤ 0`. -/
theorem l2SqViolation_eq_zero_iff (c : ι → E → ℝ) (x : E) :
    l2SqViolation c x = 0 ↔ ∀ k, c k x ≤ 0 := by
  rw [l2SqViolation_apply, Finset.sum_eq_zero_iff_of_nonneg fun _ _ ↦ sq_nonneg _]
  simp only [Finset.mem_univ, forall_true_left, sq_eq_zero_iff, max_eq_right_iff]

/-- `0 < l2SqViolation c x` iff some constraint is strictly violated (`0 < c k x`). -/
theorem l2SqViolation_pos_iff (c : ι → E → ℝ) (x : E) :
    0 < l2SqViolation c x ↔ ∃ k, 0 < c k x := by
  rw [lt_iff_le_and_ne, and_iff_right (l2SqViolation_nonneg c x), ne_comm, ne_eq,
    l2SqViolation_eq_zero_iff]
  push Not
  rfl

/-- Pullback compatibility of `Optimization.l2SqViolation` along any map `g : E' → E`. -/
theorem l2SqViolation_comp {E' : Type*} (c : ι → E → ℝ) (g : E' → E) (x : E') :
    l2SqViolation (fun k y ↦ c k (g y)) x = l2SqViolation c (g x) := rfl

/-- Pointwise continuity of `Optimization.l2SqViolation`. -/
theorem continuousAt_l2SqViolation [TopologicalSpace E] {c : ι → E → ℝ} {x : E}
    (hc : ∀ k, ContinuousAt (c k) x) : ContinuousAt (l2SqViolation c) x := by
  rw [l2SqViolation_def]
  fun_prop

/-- Continuity of `Optimization.l2SqViolation` on a set `s`. -/
theorem continuousOn_l2SqViolation [TopologicalSpace E] {c : ι → E → ℝ} {s : Set E}
    (hc : ∀ k, ContinuousOn (c k) s) : ContinuousOn (l2SqViolation c) s := by
  rw [l2SqViolation_def]
  fun_prop

/-- Global continuity of `Optimization.l2SqViolation`. -/
theorem continuous_l2SqViolation [TopologicalSpace E] {c : ι → E → ℝ}
    (hc : ∀ k, Continuous (c k)) : Continuous (l2SqViolation c) := by
  rw [l2SqViolation_def]
  fun_prop

end L2SqViolation

/-! ### 2. Extended-Real Finite Lower Boundedness -/

section IsRealBddBelow

/-- Finite real lower boundedness on `EReal`: `s` has a finite real lower bound `m : ℝ` such that
`(m : EReal) ≤ v` for all `v ∈ s`. (Unlike Mathlib's `BddBelow`, which holds vacuously in `EReal`
via `⊥`.) -/
def IsRealBddBelow (s : Set EReal) : Prop :=
  ∃ m : ℝ, ∀ v ∈ s, (m : EReal) ≤ v

/-- Definitional unfolding of `Optimization.IsRealBddBelow`. -/
theorem isRealBddBelow_def (s : Set EReal) :
    IsRealBddBelow s = (∃ m : ℝ, ∀ v ∈ s, (m : EReal) ≤ v) := rfl

/-- Characterization of `Optimization.IsRealBddBelow` by existence of a real lower bound. -/
theorem isRealBddBelow_iff (s : Set EReal) :
    IsRealBddBelow s ↔ ∃ m : ℝ, ∀ v ∈ s, (m : EReal) ≤ v := Iff.rfl

/-- For a real-valued function `f : E → ℝ`, finite extended-real lower boundedness of the coerced
image coincides with `BddBelow (f '' s)`. -/
theorem isRealBddBelow_coe_iff {E : Type*} (f : E → ℝ) (s : Set E) :
    IsRealBddBelow ((fun x ↦ (f x : EReal)) '' s) ↔ BddBelow (f '' s) := by
  constructor
  · rintro ⟨m, hm⟩
    refine ⟨m, ?_⟩
    rintro _ ⟨x, hx, rfl⟩
    exact EReal.coe_le_coe_iff.mp (hm (f x : EReal) ⟨x, hx, rfl⟩)
  · rintro ⟨m, hm⟩
    refine ⟨m, ?_⟩
    rintro _ ⟨x, hx, rfl⟩
    exact EReal.coe_le_coe_iff.mpr (hm ⟨x, hx, rfl⟩)

/-- A subset `s : Set EReal` is finitely bounded below iff `sInf s ≠ ⊥`. -/
theorem isRealBddBelow_iff_sInf_ne_bot {s : Set EReal} :
    IsRealBddBelow s ↔ sInf s ≠ ⊥ := by
  constructor
  · rintro ⟨m, hm⟩
    exact ne_of_gt ((EReal.bot_lt_coe m).trans_le (le_sInf hm))
  · intro hne
    exact ⟨(sInf s).toReal, fun v hv ↦ (EReal.coe_toReal_le hne).trans (sInf_le hv)⟩

/-- Antitonicity of `Optimization.IsRealBddBelow` with respect to set inclusion. -/
theorem IsRealBddBelow.mono {s t : Set EReal} (ht : IsRealBddBelow t) (hst : s ⊆ t) :
    IsRealBddBelow s :=
  let ⟨m, hm⟩ := ht
  ⟨m, fun v hv ↦ hm v (hst hv)⟩

/-- Every finitely lower-bounded set in `EReal` has a finite real lower bound for `sInf s`. -/
theorem IsRealBddBelow.le_sInf {s : Set EReal} (hs : IsRealBddBelow s) :
    ∃ m : ℝ, (m : EReal) ≤ sInf s :=
  let ⟨m, hm⟩ := hs
  ⟨m, _root_.le_sInf hm⟩

/-- Every finitely lower-bounded set in `EReal` satisfies `sInf s ≠ ⊥`. -/
theorem IsRealBddBelow.sInf_ne_bot {s : Set EReal} (hs : IsRealBddBelow s) : sInf s ≠ ⊥ :=
  isRealBddBelow_iff_sInf_ne_bot.mp hs

/-- Every finitely lower-bounded set in `EReal` satisfies `⊥ < sInf s`. -/
theorem IsRealBddBelow.bot_lt_sInf {s : Set EReal} (hs : IsRealBddBelow s) : ⊥ < sInf s :=
  bot_lt_iff_ne_bot.mpr hs.sInf_ne_bot

/-- Every element of a finitely lower-bounded set in `EReal` is strictly above `⊥`. -/
theorem IsRealBddBelow.mem_ne_bot {s : Set EReal} (hs : IsRealBddBelow s) {v : EReal}
    (hv : v ∈ s) : v ≠ ⊥ :=
  let ⟨m, hm⟩ := hs
  ne_bot_of_le_ne_bot (EReal.coe_ne_bot m) (hm v hv)

/-- If `s : Set EReal` contains an element strictly below `⊤`, then `sInf s < ⊤`. -/
theorem sInf_lt_top_of_exists_lt_top {s : Set EReal} (hfin : ∃ v ∈ s, v < ⊤) : sInf s < ⊤ :=
  let ⟨_, hv, hvt⟩ := hfin
  (sInf_le hv).trans_lt hvt

/-- The infimum of a nonempty real-valued image in `EReal` is strictly below `⊤`. -/
theorem sInf_coe_lt_top_of_nonempty {E : Type*} (f : E → ℝ) {s : Set E} (hs : s.Nonempty) :
    sInf ((fun x ↦ (f x : EReal)) '' s) < ⊤ :=
  let ⟨x, hx⟩ := hs
  sInf_lt_top_of_exists_lt_top ⟨(f x : EReal), ⟨x, hx, rfl⟩, EReal.coe_lt_top _⟩

/-- If `s : Set EReal` is nonempty, finitely bounded below, and takes values strictly below `⊤`,
then `⊥ < sInf s ∧ sInf s < ⊤`. -/
theorem IsRealBddBelow.sInf_lt_top_of_nonempty {s : Set EReal} (hs : IsRealBddBelow s)
    (hne : s.Nonempty) (htop : ∀ v ∈ s, v < ⊤) : ⊥ < sInf s ∧ sInf s < ⊤ :=
  let ⟨v, hv⟩ := hne
  ⟨hs.bot_lt_sInf, sInf_lt_top_of_exists_lt_top ⟨v, hv, htop v hv⟩⟩

/-- A finitely lower-bounded set in `EReal` containing at least one element `< ⊤` has finite real
infimum. -/
theorem IsRealBddBelow.exists_real_eq_sInf {s : Set EReal} (hs : IsRealBddBelow s)
    (hfin : ∃ v ∈ s, v < ⊤) : ∃ r : ℝ, sInf s = (r : EReal) := by
  have hbot : sInf s ≠ ⊥ := hs.sInf_ne_bot
  have htop : sInf s ≠ ⊤ := (sInf_lt_top_of_exists_lt_top hfin).ne
  exact ⟨(sInf s).toReal, (EReal.coe_toReal htop hbot).symm⟩

end IsRealBddBelow

/-! ### 3. $\varepsilon$-Feasibility, Optimal Solutions, and Minimal Infeasibility -/

section EpsilonFeasibility

variable {E ι : Type*} [Fintype ι]

/-- The $\varepsilon$-feasible set `{x | ENNReal.ofReal (l2SqViolation c x) ≤ ε}` for `ε : ℝ≥0∞`. -/
def epsilonFeasibleSet (c : ι → E → ℝ) (ε : ℝ≥0∞) : Set E :=
  {x | ENNReal.ofReal (l2SqViolation c x) ≤ ε}

/-- Definitional unfolding of `Optimization.epsilonFeasibleSet`. -/
theorem epsilonFeasibleSet_def (c : ι → E → ℝ) (ε : ℝ≥0∞) :
    epsilonFeasibleSet c ε = {x | ENNReal.ofReal (l2SqViolation c x) ≤ ε} := rfl

@[simp, grind =]
theorem mem_epsilonFeasibleSet_iff (c : ι → E → ℝ) (ε : ℝ≥0∞) {x : E} :
    x ∈ epsilonFeasibleSet c ε ↔ ENNReal.ofReal (l2SqViolation c x) ≤ ε := Iff.rfl

/-- At `ε = 0`, `epsilonFeasibleSet c 0` is the exact feasible set `{x | ∀ k, c k x ≤ 0}`. -/
theorem epsilonFeasibleSet_zero (c : ι → E → ℝ) :
    epsilonFeasibleSet c 0 = {x | ∀ k, c k x ≤ 0} := by
  ext x
  simp only [mem_epsilonFeasibleSet_iff, nonpos_iff_eq_zero, ENNReal.ofReal_eq_zero,
    Set.mem_ofPred_eq]
  rw [← l2SqViolation_eq_zero_iff]
  exact ⟨fun h ↦ le_antisymm h (l2SqViolation_nonneg c x), fun h ↦ h.le⟩

/-- Membership in `epsilonFeasibleSet c 0` iff `∀ k, c k x ≤ 0`. -/
theorem mem_epsilonFeasibleSet_zero_iff (c : ι → E → ℝ) {x : E} :
    x ∈ epsilonFeasibleSet c 0 ↔ ∀ k, c k x ≤ 0 := by
  rw [epsilonFeasibleSet_zero]; rfl

/-- At `ε = ⊤`, every point of `E` is `⊤`-feasible: `epsilonFeasibleSet c ⊤ = Set.univ`. -/
theorem epsilonFeasibleSet_top (c : ι → E → ℝ) : epsilonFeasibleSet c ⊤ = Set.univ := by
  ext x
  simp

/-- Monotonicity of `Optimization.epsilonFeasibleSet` in the tolerance `ε`. -/
theorem epsilonFeasibleSet_mono (c : ι → E → ℝ) {ε₁ ε₂ : ℝ≥0∞} (h : ε₁ ≤ ε₂) :
    epsilonFeasibleSet c ε₁ ⊆ epsilonFeasibleSet c ε₂ :=
  fun _ hx ↦ le_trans hx h

/-- Every point `x` belongs to `epsilonFeasibleSet c (ENNReal.ofReal (l2SqViolation c x))`. -/
theorem mem_epsilonFeasibleSet_l2SqViolation (c : ι → E → ℝ) (x : E) :
    x ∈ epsilonFeasibleSet c (ENNReal.ofReal (l2SqViolation c x)) :=
  (mem_epsilonFeasibleSet_iff _ _).mpr le_rfl

/-- Real-tolerance characterization of `Optimization.epsilonFeasibleSet` for `0 ≤ r`. -/
theorem mem_epsilonFeasibleSet_ofReal_iff (c : ι → E → ℝ) {r : ℝ} (hr : 0 ≤ r) {x : E} :
    x ∈ epsilonFeasibleSet c (ENNReal.ofReal r) ↔ l2SqViolation c x ≤ r := by
  rw [mem_epsilonFeasibleSet_iff, ENNReal.ofReal_le_ofReal_iff hr]

/-- Finite-tolerance characterization `x ∈ epsilonFeasibleSet c ε ↔ l2SqViolation c x ≤ ε.toReal`
when `ε ≠ ⊤`. -/
theorem mem_epsilonFeasibleSet_iff_le_toReal (c : ι → E → ℝ) {ε : ℝ≥0∞} (hε : ε ≠ ⊤) {x : E} :
    x ∈ epsilonFeasibleSet c ε ↔ l2SqViolation c x ≤ ε.toReal := by
  rw [mem_epsilonFeasibleSet_iff, ENNReal.ofReal_le_iff_le_toReal hε]

/-- Closedness of `Optimization.epsilonFeasibleSet` under continuous constraints. -/
theorem isClosed_epsilonFeasibleSet [TopologicalSpace E] {c : ι → E → ℝ}
    (hc : ∀ k, Continuous (c k)) (ε : ℝ≥0∞) : IsClosed (epsilonFeasibleSet c ε) := by
  rcases eq_or_ne ε ⊤ with rfl | hε
  · rw [epsilonFeasibleSet_top]
    exact isClosed_univ
  · have hset : epsilonFeasibleSet c ε = l2SqViolation c ⁻¹' Set.Iic ε.toReal := by
      ext x
      exact mem_epsilonFeasibleSet_iff_le_toReal c hε
    rw [hset]
    exact isClosed_Iic.preimage (continuous_l2SqViolation hc)

/-- A constraint family `c` is *`ε`-feasible* (`ε`-F) if `epsilonFeasibleSet c ε` is nonempty. -/
def IsEpsilonFeasible (c : ι → E → ℝ) (ε : ℝ≥0∞) : Prop :=
  (epsilonFeasibleSet c ε).Nonempty

/-- Definitional unfolding of `Optimization.IsEpsilonFeasible`. -/
theorem isEpsilonFeasible_def (c : ι → E → ℝ) (ε : ℝ≥0∞) :
    IsEpsilonFeasible c ε = (epsilonFeasibleSet c ε).Nonempty := rfl

/-- Characterization of `Optimization.IsEpsilonFeasible`. -/
theorem isEpsilonFeasible_iff (c : ι → E → ℝ) (ε : ℝ≥0∞) :
    IsEpsilonFeasible c ε ↔ (epsilonFeasibleSet c ε).Nonempty := Iff.rfl

/-- Monotonicity of `Optimization.IsEpsilonFeasible` in the tolerance `ε`. -/
theorem IsEpsilonFeasible.mono {c : ι → E → ℝ} {ε₁ ε₂ : ℝ≥0∞} (h : ε₁ ≤ ε₂)
    (h1 : IsEpsilonFeasible c ε₁) : IsEpsilonFeasible c ε₂ :=
  Set.Nonempty.mono (epsilonFeasibleSet_mono c h) h1

/-- Every constraint family over a nonempty space is `⊤`-feasible. -/
theorem isEpsilonFeasible_top [Nonempty E] (c : ι → E → ℝ) : IsEpsilonFeasible c ⊤ := by
  rw [isEpsilonFeasible_iff, epsilonFeasibleSet_top]
  exact Set.univ_nonempty

/-- Every point `x : E` witnesses `ENNReal.ofReal (l2SqViolation c x)`-feasibility. -/
theorem isEpsilonFeasible_l2SqViolation (c : ι → E → ℝ) (x : E) :
    IsEpsilonFeasible c (ENNReal.ofReal (l2SqViolation c x)) :=
  ⟨x, mem_epsilonFeasibleSet_l2SqViolation c x⟩

/-- A problem `(φ, c)` is *`ε`-feasible-defined* (`ε`-FD) if `c` is `ε`-feasible and `φ` is
finitely bounded below on `epsilonFeasibleSet c ε`. -/
def IsEpsilonFeasibleDefined (φ : E → EReal) (c : ι → E → ℝ) (ε : ℝ≥0∞) : Prop :=
  IsEpsilonFeasible c ε ∧ IsRealBddBelow (φ '' epsilonFeasibleSet c ε)

/-- Definitional unfolding of `Optimization.IsEpsilonFeasibleDefined`. -/
theorem isEpsilonFeasibleDefined_def (φ : E → EReal) (c : ι → E → ℝ) (ε : ℝ≥0∞) :
    IsEpsilonFeasibleDefined φ c ε =
      (IsEpsilonFeasible c ε ∧ IsRealBddBelow (φ '' epsilonFeasibleSet c ε)) := rfl

/-- Characterization of `Optimization.IsEpsilonFeasibleDefined`. -/
theorem isEpsilonFeasibleDefined_iff (φ : E → EReal) (c : ι → E → ℝ) (ε : ℝ≥0∞) :
    IsEpsilonFeasibleDefined φ c ε ↔
      IsEpsilonFeasible c ε ∧ IsRealBddBelow (φ '' epsilonFeasibleSet c ε) := Iff.rfl

/-- Extraction of `IsEpsilonFeasible` from `IsEpsilonFeasibleDefined`. -/
theorem IsEpsilonFeasibleDefined.isEpsilonFeasible {φ : E → EReal} {c : ι → E → ℝ} {ε : ℝ≥0∞}
    (h : IsEpsilonFeasibleDefined φ c ε) : IsEpsilonFeasible c ε := h.1

/-- Extraction of `IsRealBddBelow` from `IsEpsilonFeasibleDefined`. -/
theorem IsEpsilonFeasibleDefined.isRealBddBelow {φ : E → EReal} {c : ι → E → ℝ} {ε : ℝ≥0∞}
    (h : IsEpsilonFeasibleDefined φ c ε) : IsRealBddBelow (φ '' epsilonFeasibleSet c ε) := h.2

/-- Under `IsEpsilonFeasibleDefined`, the infimum over `epsilonFeasibleSet c ε` is not `⊥`. -/
theorem IsEpsilonFeasibleDefined.sInf_ne_bot {φ : E → EReal} {c : ι → E → ℝ} {ε : ℝ≥0∞}
    (h : IsEpsilonFeasibleDefined φ c ε) : sInf (φ '' epsilonFeasibleSet c ε) ≠ ⊥ :=
  h.2.sInf_ne_bot

/-- Under `IsEpsilonFeasibleDefined`, the infimum over `epsilonFeasibleSet c ε` is strictly above
`⊥`. -/
theorem IsEpsilonFeasibleDefined.bot_lt_sInf {φ : E → EReal} {c : ι → E → ℝ} {ε : ℝ≥0∞}
    (h : IsEpsilonFeasibleDefined φ c ε) : ⊥ < sInf (φ '' epsilonFeasibleSet c ε) :=
  h.2.bot_lt_sInf

/-- Strengthening `ε` preserves `IsEpsilonFeasibleDefined` whenever the smaller relaxed set remains
nonempty. -/
theorem IsEpsilonFeasibleDefined.mono_of_isEpsilonFeasible {φ : E → EReal} {c : ι → E → ℝ}
    {ε₁ ε₂ : ℝ≥0∞} (hε : ε₁ ≤ ε₂) (h1 : IsEpsilonFeasible c ε₁)
    (h2 : IsEpsilonFeasibleDefined φ c ε₂) : IsEpsilonFeasibleDefined φ c ε₁ :=
  ⟨h1, h2.2.mono (Set.image_mono (epsilonFeasibleSet_mono c hε))⟩

/-- Real-valued objective specialization of `Optimization.IsEpsilonFeasibleDefined`. -/
theorem isEpsilonFeasibleDefined_coe_iff (f : E → ℝ) (c : ι → E → ℝ) (ε : ℝ≥0∞) :
    IsEpsilonFeasibleDefined (fun x ↦ (f x : EReal)) c ε ↔
      IsEpsilonFeasible c ε ∧ BddBelow (f '' epsilonFeasibleSet c ε) := by
  rw [isEpsilonFeasibleDefined_iff, isRealBddBelow_coe_iff]

/-- A problem `(φ, c)` is *`ε`-feasible-well-defined* (`ε`-FWD) if it is `ε`-FD and attains a
global minimum on `epsilonFeasibleSet c ε`. -/
def IsEpsilonFeasibleWellDefined (φ : E → EReal) (c : ι → E → ℝ) (ε : ℝ≥0∞) : Prop :=
  IsEpsilonFeasibleDefined φ c ε ∧
    ∃ x ∈ epsilonFeasibleSet c ε, ∀ y ∈ epsilonFeasibleSet c ε, φ x ≤ φ y

/-- Definitional unfolding of `Optimization.IsEpsilonFeasibleWellDefined`. -/
theorem isEpsilonFeasibleWellDefined_def (φ : E → EReal) (c : ι → E → ℝ) (ε : ℝ≥0∞) :
    IsEpsilonFeasibleWellDefined φ c ε =
      (IsEpsilonFeasibleDefined φ c ε ∧
        ∃ x ∈ epsilonFeasibleSet c ε, ∀ y ∈ epsilonFeasibleSet c ε, φ x ≤ φ y) := rfl

/-- Characterization of `Optimization.IsEpsilonFeasibleWellDefined`. -/
theorem isEpsilonFeasibleWellDefined_iff (φ : E → EReal) (c : ι → E → ℝ) (ε : ℝ≥0∞) :
    IsEpsilonFeasibleWellDefined φ c ε ↔
      IsEpsilonFeasibleDefined φ c ε ∧
        ∃ x ∈ epsilonFeasibleSet c ε, ∀ y ∈ epsilonFeasibleSet c ε, φ x ≤ φ y := Iff.rfl

/-- Extraction of `IsEpsilonFeasibleDefined` from `IsEpsilonFeasibleWellDefined`. -/
theorem IsEpsilonFeasibleWellDefined.isEpsilonFeasibleDefined {φ : E → EReal} {c : ι → E → ℝ}
    {ε : ℝ≥0∞} (h : IsEpsilonFeasibleWellDefined φ c ε) :
    IsEpsilonFeasibleDefined φ c ε := h.1

/-- A point `x : E` is an *`ε`-optimal solution* of `(φ, c)` if `x` is `ε`-feasible,
`⊥ < φ x`, and `φ x ≤ φ y` for all `y` in `epsilonFeasibleSet c ε`. -/
def IsEpsilonOptimalSol (φ : E → EReal) (c : ι → E → ℝ) (ε : ℝ≥0∞) (x : E) : Prop :=
  x ∈ epsilonFeasibleSet c ε ∧ ⊥ < φ x ∧ ∀ y ∈ epsilonFeasibleSet c ε, φ x ≤ φ y

/-- Definitional unfolding of `Optimization.IsEpsilonOptimalSol`. -/
theorem isEpsilonOptimalSol_def (φ : E → EReal) (c : ι → E → ℝ) (ε : ℝ≥0∞) (x : E) :
    IsEpsilonOptimalSol φ c ε x =
      (x ∈ epsilonFeasibleSet c ε ∧ ⊥ < φ x ∧ ∀ y ∈ epsilonFeasibleSet c ε, φ x ≤ φ y) := rfl

/-- Characterization of `Optimization.IsEpsilonOptimalSol`. -/
theorem isEpsilonOptimalSol_iff (φ : E → EReal) (c : ι → E → ℝ) (ε : ℝ≥0∞) (x : E) :
    IsEpsilonOptimalSol φ c ε x ↔
      x ∈ epsilonFeasibleSet c ε ∧ ⊥ < φ x ∧ ∀ y ∈ epsilonFeasibleSet c ε, φ x ≤ φ y := Iff.rfl

/-- Extraction of `ε`-feasibility from `IsEpsilonOptimalSol`. -/
theorem IsEpsilonOptimalSol.mem {φ : E → EReal} {c : ι → E → ℝ} {ε : ℝ≥0∞} {x : E}
    (h : IsEpsilonOptimalSol φ c ε x) : x ∈ epsilonFeasibleSet c ε := h.1

/-- Extraction of `⊥ < φ x` from `IsEpsilonOptimalSol`. -/
theorem IsEpsilonOptimalSol.bot_lt {φ : E → EReal} {c : ι → E → ℝ} {ε : ℝ≥0∞} {x : E}
    (h : IsEpsilonOptimalSol φ c ε x) : ⊥ < φ x := h.2.1

/-- Extraction of global optimality on `epsilonFeasibleSet c ε` from `IsEpsilonOptimalSol`. -/
theorem IsEpsilonOptimalSol.le_of_mem {φ : E → EReal} {c : ι → E → ℝ} {ε : ℝ≥0∞} {x y : E}
    (h : IsEpsilonOptimalSol φ c ε x) (hy : y ∈ epsilonFeasibleSet c ε) : φ x ≤ φ y := h.2.2 y hy

/-- Every `ε`-optimal solution attains the extended-real infimum over `epsilonFeasibleSet c ε`. -/
theorem IsEpsilonOptimalSol.eq_sInf {φ : E → EReal} {c : ι → E → ℝ} {ε : ℝ≥0∞} {x : E}
    (h : IsEpsilonOptimalSol φ c ε x) : φ x = sInf (φ '' epsilonFeasibleSet c ε) :=
  le_antisymm (le_sInf fun _ ⟨y, hy, heq⟩ ↦ heq ▸ h.2.2 y hy) (sInf_le ⟨x, h.1, rfl⟩)

/-- Characterization of `IsEpsilonOptimalSol` by attainment of `sInf (φ '' epsilonFeasibleSet c ε)`.
-/
theorem isEpsilonOptimalSol_iff_eq_sInf (φ : E → EReal) (c : ι → E → ℝ) (ε : ℝ≥0∞) (x : E) :
    IsEpsilonOptimalSol φ c ε x ↔
      x ∈ epsilonFeasibleSet c ε ∧ ⊥ < φ x ∧ φ x = sInf (φ '' epsilonFeasibleSet c ε) :=
  ⟨fun h ↦ ⟨h.1, h.2.1, h.eq_sInf⟩, fun ⟨hx, hbot, heq⟩ ↦
    ⟨hx, hbot, fun y hy ↦ heq ▸ sInf_le ⟨y, hy, rfl⟩⟩⟩

/-- A problem is `ε`-FWD iff it admits an `ε`-optimal solution. -/
theorem isEpsilonFeasibleWellDefined_iff_exists_isEpsilonOptimalSol
    (φ : E → EReal) (c : ι → E → ℝ) (ε : ℝ≥0∞) :
    IsEpsilonFeasibleWellDefined φ c ε ↔ ∃ x, IsEpsilonOptimalSol φ c ε x := by
  constructor
  · rintro ⟨⟨_, hbdd⟩, x, hx, hmin⟩
    exact ⟨x, hx, bot_lt_iff_ne_bot.mpr (hbdd.mem_ne_bot ⟨x, hx, rfl⟩), hmin⟩
  · rintro ⟨x, hx, hbot, hmin⟩
    refine ⟨⟨⟨x, hx⟩, (φ x).toReal, ?_⟩, x, hx, hmin⟩
    rintro _ ⟨y, hy, rfl⟩
    exact (EReal.coe_toReal_le hbot.ne').trans (hmin y hy)

/-- A problem is `ε`-FWD iff its infimum over `epsilonFeasibleSet c ε` is strictly above `⊥` and
is attained at an `ε`-feasible point. -/
theorem isEpsilonFeasibleWellDefined_iff_attains_sInf
    (φ : E → EReal) (c : ι → E → ℝ) (ε : ℝ≥0∞) :
    IsEpsilonFeasibleWellDefined φ c ε ↔
      ⊥ < sInf (φ '' epsilonFeasibleSet c ε) ∧
        ∃ x ∈ epsilonFeasibleSet c ε, φ x = sInf (φ '' epsilonFeasibleSet c ε) := by
  constructor
  · intro h
    obtain ⟨x, hx, hbot, hmin⟩ :=
      (isEpsilonFeasibleWellDefined_iff_exists_isEpsilonOptimalSol φ c ε).mp h
    exact ⟨h.1.bot_lt_sInf, x, hx, IsEpsilonOptimalSol.eq_sInf ⟨hx, hbot, hmin⟩⟩
  · rintro ⟨hbot, x, hx, heq⟩
    refine ⟨⟨⟨x, hx⟩, isRealBddBelow_iff_sInf_ne_bot.mpr hbot.ne'⟩, x, hx, fun y hy ↦ ?_⟩
    rw [heq]
    exact sInf_le ⟨y, hy, rfl⟩

/-- Real-valued objective specialization of `Optimization.IsEpsilonOptimalSol`. -/
theorem isEpsilonOptimalSol_coe_iff (f : E → ℝ) (c : ι → E → ℝ) (ε : ℝ≥0∞) (x : E) :
    IsEpsilonOptimalSol (fun y ↦ (f y : EReal)) c ε x ↔
      x ∈ epsilonFeasibleSet c ε ∧ ∀ y ∈ epsilonFeasibleSet c ε, f x ≤ f y := by
  simp only [isEpsilonOptimalSol_iff, EReal.bot_lt_coe, true_and, EReal.coe_le_coe_iff]

/-- Equivalence between `IsEpsilonOptimalSol` for a coerced real objective and `IsMinOn`. -/
theorem isEpsilonOptimalSol_coe_iff_isMinOn (f : E → ℝ) (c : ι → E → ℝ) (ε : ℝ≥0∞) (x : E) :
    IsEpsilonOptimalSol (fun y ↦ (f y : EReal)) c ε x ↔
      x ∈ epsilonFeasibleSet c ε ∧ IsMinOn f (epsilonFeasibleSet c ε) x :=
  (isEpsilonOptimalSol_coe_iff f c ε x).trans (by simp [isMinOn_iff])

/-! #### Exact (`0`-Feasible) Specializations -/

/-- Exact infeasibility of `c`: no point satisfies `c k x ≤ 0` for all `k`. -/
def IsInfeasible (c : ι → E → ℝ) : Prop :=
  ¬ IsEpsilonFeasible c 0

/-- Definitional unfolding of `Optimization.IsInfeasible`. -/
theorem isInfeasible_def (c : ι → E → ℝ) : IsInfeasible c = ¬ IsEpsilonFeasible c 0 := rfl

/-- Characterization of `Optimization.IsInfeasible`. -/
theorem isInfeasible_iff (c : ι → E → ℝ) : IsInfeasible c ↔ ¬ IsEpsilonFeasible c 0 := Iff.rfl

/-- `IsInfeasible c` iff `epsilonFeasibleSet c 0 = ∅`. -/
theorem isInfeasible_iff_epsilonFeasibleSet_eq_empty (c : ι → E → ℝ) :
    IsInfeasible c ↔ epsilonFeasibleSet c 0 = ∅ := by
  rw [isInfeasible_iff, isEpsilonFeasible_iff, Set.not_nonempty_iff_eq_empty]

/-- `IsInfeasible c` iff every point `x : E` strictly violates some constraint `0 < c k x`. -/
theorem isInfeasible_iff_forall_exists_pos (c : ι → E → ℝ) :
    IsInfeasible c ↔ ∀ x : E, ∃ k, 0 < c k x := by
  rw [isInfeasible_iff, isEpsilonFeasible_iff, epsilonFeasibleSet_zero]
  simp [Set.Nonempty]

/-- Exact feasibility (`F`) of `c`: `IsEpsilonFeasible c 0`. -/
def IsFeasible (c : ι → E → ℝ) : Prop :=
  IsEpsilonFeasible c 0

/-- Definitional unfolding of `Optimization.IsFeasible`. -/
theorem isFeasible_def (c : ι → E → ℝ) : IsFeasible c = IsEpsilonFeasible c 0 := rfl

/-- Characterization of `Optimization.IsFeasible`. -/
theorem isFeasible_iff (c : ι → E → ℝ) : IsFeasible c ↔ IsEpsilonFeasible c 0 := Iff.rfl

/-- `IsFeasible c` iff there exists `x : E` with `c k x ≤ 0` for all `k`. -/
theorem isFeasible_iff_exists (c : ι → E → ℝ) : IsFeasible c ↔ ∃ x : E, ∀ k, c k x ≤ 0 := by
  rw [isFeasible_iff, isEpsilonFeasible_iff, epsilonFeasibleSet_zero]
  rfl

/-- `IsFeasible c` iff `¬ IsInfeasible c`. -/
theorem isFeasible_iff_not_isInfeasible (c : ι → E → ℝ) : IsFeasible c ↔ ¬ IsInfeasible c :=
  (not_not).symm

/-- Exact feasible-definedness (`FD`) of `(φ, c)`: `IsEpsilonFeasibleDefined φ c 0`. -/
def IsFeasibleDefined (φ : E → EReal) (c : ι → E → ℝ) : Prop :=
  IsEpsilonFeasibleDefined φ c 0

/-- Definitional unfolding of `Optimization.IsFeasibleDefined`. -/
theorem isFeasibleDefined_def (φ : E → EReal) (c : ι → E → ℝ) :
    IsFeasibleDefined φ c = IsEpsilonFeasibleDefined φ c 0 := rfl

/-- Characterization of `Optimization.IsFeasibleDefined`. -/
theorem isFeasibleDefined_iff (φ : E → EReal) (c : ι → E → ℝ) :
    IsFeasibleDefined φ c ↔ IsEpsilonFeasibleDefined φ c 0 := Iff.rfl

/-- Real-valued objective specialization of `Optimization.IsFeasibleDefined`. -/
theorem isFeasibleDefined_coe_iff (f : E → ℝ) (c : ι → E → ℝ) :
    IsFeasibleDefined (fun x ↦ (f x : EReal)) c ↔
      IsFeasible c ∧ BddBelow (f '' epsilonFeasibleSet c 0) :=
  isEpsilonFeasibleDefined_coe_iff f c 0

/-- Exact feasible-well-definedness (`FWD`) of `(φ, c)`: `IsEpsilonFeasibleWellDefined φ c 0`. -/
def IsFeasibleWellDefined (φ : E → EReal) (c : ι → E → ℝ) : Prop :=
  IsEpsilonFeasibleWellDefined φ c 0

/-- Definitional unfolding of `Optimization.IsFeasibleWellDefined`. -/
theorem isFeasibleWellDefined_def (φ : E → EReal) (c : ι → E → ℝ) :
    IsFeasibleWellDefined φ c = IsEpsilonFeasibleWellDefined φ c 0 := rfl

/-- Characterization of `Optimization.IsFeasibleWellDefined`. -/
theorem isFeasibleWellDefined_iff (φ : E → EReal) (c : ι → E → ℝ) :
    IsFeasibleWellDefined φ c ↔ IsEpsilonFeasibleWellDefined φ c 0 := Iff.rfl

/-- Exact optimality of `x` for `(φ, c)`: `IsEpsilonOptimalSol φ c 0 x`. -/
def IsOptimalSol (φ : E → EReal) (c : ι → E → ℝ) (x : E) : Prop :=
  IsEpsilonOptimalSol φ c 0 x

/-- Definitional unfolding of `Optimization.IsOptimalSol`. -/
theorem isOptimalSol_def (φ : E → EReal) (c : ι → E → ℝ) (x : E) :
    IsOptimalSol φ c x = IsEpsilonOptimalSol φ c 0 x := rfl

/-- Characterization of `Optimization.IsOptimalSol`. -/
theorem isOptimalSol_iff (φ : E → EReal) (c : ι → E → ℝ) (x : E) :
    IsOptimalSol φ c x ↔ IsEpsilonOptimalSol φ c 0 x := Iff.rfl

/-- `(φ, c)` is `FWD` iff it admits an optimal solution. -/
theorem isFeasibleWellDefined_iff_exists_isOptimalSol (φ : E → EReal) (c : ι → E → ℝ) :
    IsFeasibleWellDefined φ c ↔ ∃ x, IsOptimalSol φ c x :=
  isEpsilonFeasibleWellDefined_iff_exists_isEpsilonOptimalSol φ c 0

/-- `(φ, c)` is `FWD` iff its infimum over `epsilonFeasibleSet c 0` is strictly above `⊥` and is
attained at a feasible point. -/
theorem isFeasibleWellDefined_iff_attains_sInf (φ : E → EReal) (c : ι → E → ℝ) :
    IsFeasibleWellDefined φ c ↔
      ⊥ < sInf (φ '' epsilonFeasibleSet c 0) ∧
        ∃ x ∈ epsilonFeasibleSet c 0, φ x = sInf (φ '' epsilonFeasibleSet c 0) :=
  isEpsilonFeasibleWellDefined_iff_attains_sInf φ c 0

/-- Real-valued objective specialization of `Optimization.IsOptimalSol`. -/
theorem isOptimalSol_coe_iff (f : E → ℝ) (c : ι → E → ℝ) (x : E) :
    IsOptimalSol (fun y ↦ (f y : EReal)) c x ↔
      x ∈ epsilonFeasibleSet c 0 ∧ ∀ y ∈ epsilonFeasibleSet c 0, f x ≤ f y :=
  isEpsilonOptimalSol_coe_iff f c 0 x

/-- Equivalence between `IsOptimalSol` for a coerced real objective and `IsMinOn`. -/
theorem isOptimalSol_coe_iff_isMinOn (f : E → ℝ) (c : ι → E → ℝ) (x : E) :
    IsOptimalSol (fun y ↦ (f y : EReal)) c x ↔
      x ∈ epsilonFeasibleSet c 0 ∧ IsMinOn f (epsilonFeasibleSet c 0) x :=
  isEpsilonOptimalSol_coe_iff_isMinOn f c 0 x

/-! #### Minimal Infeasibility -/

/-- `μ : ℝ≥0∞` is the *minimal infeasibility* of `c` if `c` is `μ`-feasible and `μ ≤ ε` for every
`ε` such that `c` is `ε`-feasible. -/
def HasMinimalInfeasibility (c : ι → E → ℝ) (μ : ℝ≥0∞) : Prop :=
  IsEpsilonFeasible c μ ∧ ∀ ε, IsEpsilonFeasible c ε → μ ≤ ε

/-- Definitional unfolding of `Optimization.HasMinimalInfeasibility`. -/
theorem hasMinimalInfeasibility_def (c : ι → E → ℝ) (μ : ℝ≥0∞) :
    HasMinimalInfeasibility c μ =
      (IsEpsilonFeasible c μ ∧ ∀ ε, IsEpsilonFeasible c ε → μ ≤ ε) := rfl

/-- Characterization of `Optimization.HasMinimalInfeasibility`. -/
theorem hasMinimalInfeasibility_iff (c : ι → E → ℝ) (μ : ℝ≥0∞) :
    HasMinimalInfeasibility c μ ↔
      IsEpsilonFeasible c μ ∧ ∀ ε, IsEpsilonFeasible c ε → μ ≤ ε := Iff.rfl

/-- Extraction of `IsEpsilonFeasible c μ` from `HasMinimalInfeasibility c μ`. -/
theorem HasMinimalInfeasibility.isEpsilonFeasible {c : ι → E → ℝ} {μ : ℝ≥0∞}
    (h : HasMinimalInfeasibility c μ) : IsEpsilonFeasible c μ := h.1

/-- Extraction of minimality from `HasMinimalInfeasibility c μ`. -/
theorem HasMinimalInfeasibility.le_of_isEpsilonFeasible {c : ι → E → ℝ} {μ ε : ℝ≥0∞}
    (h : HasMinimalInfeasibility c μ) (hε : IsEpsilonFeasible c ε) : μ ≤ ε := h.2 ε hε

/-- Uniqueness of minimal infeasibility. -/
theorem HasMinimalInfeasibility.eq {c : ι → E → ℝ} {μ₁ μ₂ : ℝ≥0∞}
    (h₁ : HasMinimalInfeasibility c μ₁) (h₂ : HasMinimalInfeasibility c μ₂) : μ₁ = μ₂ :=
  le_antisymm (h₁.2 μ₂ h₂.1) (h₂.2 μ₁ h₁.1)

/-- Every minimal infeasibility is strictly below `⊤`. -/
theorem HasMinimalInfeasibility.lt_top {c : ι → E → ℝ} {μ : ℝ≥0∞}
    (h : HasMinimalInfeasibility c μ) : μ < ⊤ :=
  let ⟨x, _⟩ := h.1
  (h.2 _ (isEpsilonFeasible_l2SqViolation c x)).trans_lt ENNReal.ofReal_lt_top

/-- Minimal infeasibility equals `0` iff `c` is exact-feasible (`IsFeasible c`). -/
theorem hasMinimalInfeasibility_zero_iff_isFeasible (c : ι → E → ℝ) :
    HasMinimalInfeasibility c 0 ↔ IsFeasible c :=
  ⟨fun h ↦ h.1, fun h ↦ ⟨h, fun _ _ ↦ zero_le⟩⟩

/-- Minimal infeasibility holds at `μ` iff `l2SqViolation c` attains a global minimum on `Set.univ`
whose `ENNReal.ofReal` image is `μ`. -/
theorem hasMinimalInfeasibility_iff_isMinOn_l2SqViolation (c : ι → E → ℝ) (μ : ℝ≥0∞) :
    HasMinimalInfeasibility c μ ↔
      ∃ x : E, IsMinOn (l2SqViolation c) Set.univ x ∧ μ = ENNReal.ofReal (l2SqViolation c x) := by
  constructor
  · intro h
    obtain ⟨x, hx⟩ := h.1
    have hx_le : ENNReal.ofReal (l2SqViolation c x) ≤ μ := hx
    have hμ_le : μ ≤ ENNReal.ofReal (l2SqViolation c x) :=
      h.2 _ (isEpsilonFeasible_l2SqViolation c x)
    have hμ_eq : μ = ENNReal.ofReal (l2SqViolation c x) := le_antisymm hμ_le hx_le
    refine ⟨x, isMinOn_univ_iff.mpr fun y ↦ ?_, hμ_eq⟩
    have hy : μ ≤ ENNReal.ofReal (l2SqViolation c y) :=
      h.2 _ (isEpsilonFeasible_l2SqViolation c y)
    rw [hμ_eq, ENNReal.ofReal_le_ofReal_iff (l2SqViolation_nonneg c y)] at hy
    exact hy
  · rintro ⟨x, hx, rfl⟩
    refine ⟨isEpsilonFeasible_l2SqViolation c x, fun ε hε ↦ ?_⟩
    obtain ⟨y, hy⟩ := hε
    have hle : ENNReal.ofReal (l2SqViolation c x) ≤ ENNReal.ofReal (l2SqViolation c y) :=
      ENNReal.ofReal_le_ofReal (isMinOn_univ_iff.mp hx y)
    exact hle.trans hy

/-- A global minimizer of `l2SqViolation c` yields `HasMinimalInfeasibility`. -/
theorem hasMinimalInfeasibility_of_isMinOn_l2SqViolation {c : ι → E → ℝ} {x : E}
    (hx : IsMinOn (l2SqViolation c) Set.univ x) :
    HasMinimalInfeasibility c (ENNReal.ofReal (l2SqViolation c x)) :=
  (hasMinimalInfeasibility_iff_isMinOn_l2SqViolation c _).mpr ⟨x, hx, rfl⟩

/-- Existence of minimal infeasibility iff `l2SqViolation c` attains its global minimum. -/
theorem exists_hasMinimalInfeasibility_iff_exists_isMinOn_l2SqViolation (c : ι → E → ℝ) :
    (∃ μ : ℝ≥0∞, HasMinimalInfeasibility c μ) ↔ ∃ x : E, IsMinOn (l2SqViolation c) Set.univ x := by
  constructor
  · rintro ⟨μ, hμ⟩
    obtain ⟨x, hx, _⟩ := (hasMinimalInfeasibility_iff_isMinOn_l2SqViolation c μ).mp hμ
    exact ⟨x, hx⟩
  · rintro ⟨x, hx⟩
    exact ⟨_, hasMinimalInfeasibility_of_isMinOn_l2SqViolation hx⟩

end EpsilonFeasibility

/-! ### 4. Variable-Partition Reformulation and Equivalence Transport -/

section VariablePartitionSub

variable {E₁ E₂ ι : Type*}

/-- Parametric subproblem constraint `z ↦ c k (y, z)` obtained by fixing `y : E₁`. -/
def partitionSubConstraint (c : ι → E₁ × E₂ → ℝ) (y : E₁) : ι → E₂ → ℝ :=
  fun k z ↦ c k (y, z)

/-- Definitional unfolding of `Optimization.partitionSubConstraint`. -/
theorem partitionSubConstraint_def (c : ι → E₁ × E₂ → ℝ) (y : E₁) :
    partitionSubConstraint c y = fun k z ↦ c k (y, z) := rfl

@[simp, grind =]
theorem partitionSubConstraint_apply (c : ι → E₁ × E₂ → ℝ) (y : E₁) (k : ι) (z : E₂) :
    partitionSubConstraint c y k z = c k (y, z) := rfl

end VariablePartitionSub

section VariablePartition

variable {E₁ E₂ ι : Type*} [Fintype ι]

/-- Membership in `epsilonFeasibleSet (partitionSubConstraint c y) ε` iff `(y, z)` is `ε`-feasible
for `c`. -/
theorem mem_epsilonFeasibleSet_partitionSubConstraint_iff (c : ι → E₁ × E₂ → ℝ) (y : E₁)
    (ε : ℝ≥0∞) (z : E₂) :
    z ∈ epsilonFeasibleSet (partitionSubConstraint c y) ε ↔ (y, z) ∈ epsilonFeasibleSet c ε :=
  Iff.rfl

/-- Value function `sInf {φ (y, z) | z ∈ epsilonFeasibleSet (partitionSubConstraint c y) 0}` in
`EReal` (equal to `⊤` when the subproblem at `y` is infeasible). -/
noncomputable def partitionSubValue (φ : E₁ × E₂ → EReal) (c : ι → E₁ × E₂ → ℝ)
    (y : E₁) : EReal :=
  sInf ((fun z ↦ φ (y, z)) '' epsilonFeasibleSet (partitionSubConstraint c y) 0)

/-- Definitional unfolding of `Optimization.partitionSubValue`. -/
theorem partitionSubValue_def (φ : E₁ × E₂ → EReal) (c : ι → E₁ × E₂ → ℝ) (y : E₁) :
    partitionSubValue φ c y =
      sInf ((fun z ↦ φ (y, z)) '' epsilonFeasibleSet (partitionSubConstraint c y) 0) := rfl

/-- Every feasible `z` at `y` upper-bounds `partitionSubValue φ c y`. -/
theorem partitionSubValue_le_of_mem {φ : E₁ × E₂ → EReal} {c : ι → E₁ × E₂ → ℝ} {y : E₁} {z : E₂}
    (hz : z ∈ epsilonFeasibleSet (partitionSubConstraint c y) 0) :
    partitionSubValue φ c y ≤ φ (y, z) :=
  sInf_le ⟨z, hz, rfl⟩

/-- Universal lower-bound characterization of `Optimization.partitionSubValue`. -/
theorem le_partitionSubValue_iff {φ : E₁ × E₂ → EReal} {c : ι → E₁ × E₂ → ℝ} {y : E₁}
    {v : EReal} :
    v ≤ partitionSubValue φ c y ↔
      ∀ z ∈ epsilonFeasibleSet (partitionSubConstraint c y) 0, v ≤ φ (y, z) := by
  rw [partitionSubValue_def, le_sInf_iff, Set.forall_mem_image]

/-- Outer feasible set `{y | IsEpsilonFeasible (partitionSubConstraint c y) 0}` of the
variable-partition reformulation `(R)`. -/
def partitionFeasibleSet (c : ι → E₁ × E₂ → ℝ) : Set E₁ :=
  {y | IsEpsilonFeasible (partitionSubConstraint c y) 0}

/-- Definitional unfolding of `Optimization.partitionFeasibleSet`. -/
theorem partitionFeasibleSet_def (c : ι → E₁ × E₂ → ℝ) :
    partitionFeasibleSet c = {y | IsEpsilonFeasible (partitionSubConstraint c y) 0} := rfl

@[simp, grind =]
theorem mem_partitionFeasibleSet_iff (c : ι → E₁ × E₂ → ℝ) {y : E₁} :
    y ∈ partitionFeasibleSet c ↔ IsEpsilonFeasible (partitionSubConstraint c y) 0 := Iff.rfl

/-- Membership in `partitionFeasibleSet c` iff `∃ z, (y, z) ∈ epsilonFeasibleSet c 0`. -/
theorem mem_partitionFeasibleSet_iff_exists (c : ι → E₁ × E₂ → ℝ) (y : E₁) :
    y ∈ partitionFeasibleSet c ↔ ∃ z : E₂, (y, z) ∈ epsilonFeasibleSet c 0 := Iff.rfl

/-- When `y ∉ partitionFeasibleSet c`, `partitionSubValue φ c y = ⊤`. -/
theorem partitionSubValue_eq_top_of_not_mem (φ : E₁ × E₂ → EReal) {c : ι → E₁ × E₂ → ℝ} {y : E₁}
    (hy : y ∉ partitionFeasibleSet c) : partitionSubValue φ c y = ⊤ := by
  rw [mem_partitionFeasibleSet_iff, isEpsilonFeasible_iff, Set.not_nonempty_iff_eq_empty] at hy
  simp [partitionSubValue_def, hy]

/-- Unconditional `EReal` infimum equality between `(P)` and unconstrained `partitionSubValue`. -/
theorem sInf_image_epsilonFeasibleSet_eq_sInf_partitionSubValue_univ
    (φ : E₁ × E₂ → EReal) (c : ι → E₁ × E₂ → ℝ) :
    sInf (φ '' epsilonFeasibleSet c 0) = sInf (partitionSubValue φ c '' Set.univ) := by
  refine le_antisymm ?_ ?_
  · rw [le_sInf_iff, Set.forall_mem_image]
    intro y _
    rw [le_partitionSubValue_iff]
    intro z hz
    exact sInf_le ⟨(y, z), hz, rfl⟩
  · rw [le_sInf_iff, Set.forall_mem_image]
    rintro ⟨y, z⟩ hyz
    have hle : sInf (partitionSubValue φ c '' Set.univ) ≤ partitionSubValue φ c y :=
      sInf_le ⟨y, Set.mem_univ y, rfl⟩
    exact hle.trans (partitionSubValue_le_of_mem hyz)

/-- Unconditional `EReal` infimum equality between `(P)` and the variable-partition reformulation
`(R)` over `partitionFeasibleSet c`. -/
theorem sInf_image_epsilonFeasibleSet_eq_sInf_partitionSubValue
    (φ : E₁ × E₂ → EReal) (c : ι → E₁ × E₂ → ℝ) :
    sInf (φ '' epsilonFeasibleSet c 0) =
      sInf (partitionSubValue φ c '' partitionFeasibleSet c) := by
  refine le_antisymm ?_ ?_
  · rw [le_sInf_iff, Set.forall_mem_image]
    intro y _
    rw [le_partitionSubValue_iff]
    intro z hz
    exact sInf_le ⟨(y, z), hz, rfl⟩
  · rw [le_sInf_iff, Set.forall_mem_image]
    rintro ⟨y, z⟩ hyz
    have hy : y ∈ partitionFeasibleSet c := ⟨z, hyz⟩
    have hle : sInf (partitionSubValue φ c '' partitionFeasibleSet c) ≤ partitionSubValue φ c y :=
      sInf_le ⟨y, hy, rfl⟩
    exact hle.trans (partitionSubValue_le_of_mem hyz)

/-- Feasibility (`F`) of the variable-partition reformulation `(R)`. -/
def IsPartitionReformFeasible (c : ι → E₁ × E₂ → ℝ) : Prop :=
  (partitionFeasibleSet c).Nonempty

/-- Definitional unfolding of `Optimization.IsPartitionReformFeasible`. -/
theorem isPartitionReformFeasible_def (c : ι → E₁ × E₂ → ℝ) :
    IsPartitionReformFeasible c = (partitionFeasibleSet c).Nonempty := rfl

/-- Characterization of `Optimization.IsPartitionReformFeasible`. -/
theorem isPartitionReformFeasible_iff (c : ι → E₁ × E₂ → ℝ) :
    IsPartitionReformFeasible c ↔ (partitionFeasibleSet c).Nonempty := Iff.rfl

/-- `(R)` is feasible iff `(P)` is feasible. -/
theorem isPartitionReformFeasible_iff_isFeasible (c : ι → E₁ × E₂ → ℝ) :
    IsPartitionReformFeasible c ↔ IsFeasible c :=
  ⟨fun ⟨y, z, hyz⟩ ↦ ⟨(y, z), hyz⟩, fun ⟨⟨y, z⟩, hyz⟩ ↦ ⟨y, z, hyz⟩⟩

/-- Feasible-definedness (`FD`) of the variable-partition reformulation `(R)`. -/
def IsPartitionReformFeasibleDefined (φ : E₁ × E₂ → EReal) (c : ι → E₁ × E₂ → ℝ) : Prop :=
  IsPartitionReformFeasible c ∧ IsRealBddBelow (partitionSubValue φ c '' partitionFeasibleSet c)

/-- Definitional unfolding of `Optimization.IsPartitionReformFeasibleDefined`. -/
theorem isPartitionReformFeasibleDefined_def (φ : E₁ × E₂ → EReal) (c : ι → E₁ × E₂ → ℝ) :
    IsPartitionReformFeasibleDefined φ c =
      (IsPartitionReformFeasible c ∧
        IsRealBddBelow (partitionSubValue φ c '' partitionFeasibleSet c)) := rfl

/-- Characterization of `Optimization.IsPartitionReformFeasibleDefined`. -/
theorem isPartitionReformFeasibleDefined_iff (φ : E₁ × E₂ → EReal) (c : ι → E₁ × E₂ → ℝ) :
    IsPartitionReformFeasibleDefined φ c ↔
      IsPartitionReformFeasible c ∧
        IsRealBddBelow (partitionSubValue φ c '' partitionFeasibleSet c) := Iff.rfl

/-- `(R)` is `FD` iff `(P)` is `FD`. -/
theorem isPartitionReformFeasibleDefined_iff_isFeasibleDefined
    (φ : E₁ × E₂ → EReal) (c : ι → E₁ × E₂ → ℝ) :
    IsPartitionReformFeasibleDefined φ c ↔ IsFeasibleDefined φ c := by
  rw [isPartitionReformFeasibleDefined_iff, isFeasibleDefined_iff, isEpsilonFeasibleDefined_iff,
    isPartitionReformFeasible_iff_isFeasible, isFeasible_iff, isRealBddBelow_iff_sInf_ne_bot,
    isRealBddBelow_iff_sInf_ne_bot, ← sInf_image_epsilonFeasibleSet_eq_sInf_partitionSubValue]

/-- Feasible-well-definedness (`FWD`) of the variable-partition reformulation `(R)`. -/
def IsPartitionReformFeasibleWellDefined (φ : E₁ × E₂ → EReal) (c : ι → E₁ × E₂ → ℝ) : Prop :=
  IsPartitionReformFeasibleDefined φ c ∧
    ∃ y ∈ partitionFeasibleSet c,
      ∀ y' ∈ partitionFeasibleSet c, partitionSubValue φ c y ≤ partitionSubValue φ c y'

/-- Definitional unfolding of `Optimization.IsPartitionReformFeasibleWellDefined`. -/
theorem isPartitionReformFeasibleWellDefined_def (φ : E₁ × E₂ → EReal) (c : ι → E₁ × E₂ → ℝ) :
    IsPartitionReformFeasibleWellDefined φ c =
      (IsPartitionReformFeasibleDefined φ c ∧
        ∃ y ∈ partitionFeasibleSet c,
          ∀ y' ∈ partitionFeasibleSet c,
            partitionSubValue φ c y ≤ partitionSubValue φ c y') := rfl

/-- Characterization of `Optimization.IsPartitionReformFeasibleWellDefined`. -/
theorem isPartitionReformFeasibleWellDefined_iff (φ : E₁ × E₂ → EReal) (c : ι → E₁ × E₂ → ℝ) :
    IsPartitionReformFeasibleWellDefined φ c ↔
      IsPartitionReformFeasibleDefined φ c ∧
        ∃ y ∈ partitionFeasibleSet c,
          ∀ y' ∈ partitionFeasibleSet c,
            partitionSubValue φ c y ≤ partitionSubValue φ c y' := Iff.rfl

/-- Optimal solution predicate for the variable-partition reformulation `(R)`. -/
def IsPartitionReformOptimalSol (φ : E₁ × E₂ → EReal) (c : ι → E₁ × E₂ → ℝ) (y : E₁) : Prop :=
  y ∈ partitionFeasibleSet c ∧ ⊥ < partitionSubValue φ c y ∧
    ∀ y' ∈ partitionFeasibleSet c, partitionSubValue φ c y ≤ partitionSubValue φ c y'

/-- Definitional unfolding of `Optimization.IsPartitionReformOptimalSol`. -/
theorem isPartitionReformOptimalSol_def (φ : E₁ × E₂ → EReal) (c : ι → E₁ × E₂ → ℝ) (y : E₁) :
    IsPartitionReformOptimalSol φ c y =
      (y ∈ partitionFeasibleSet c ∧ ⊥ < partitionSubValue φ c y ∧
        ∀ y' ∈ partitionFeasibleSet c,
          partitionSubValue φ c y ≤ partitionSubValue φ c y') := rfl

/-- Characterization of `Optimization.IsPartitionReformOptimalSol`. -/
theorem isPartitionReformOptimalSol_iff (φ : E₁ × E₂ → EReal) (c : ι → E₁ × E₂ → ℝ) (y : E₁) :
    IsPartitionReformOptimalSol φ c y ↔
      y ∈ partitionFeasibleSet c ∧ ⊥ < partitionSubValue φ c y ∧
        ∀ y' ∈ partitionFeasibleSet c,
          partitionSubValue φ c y ≤ partitionSubValue φ c y' := Iff.rfl

/-- `(R)` is `FWD` iff `(R)` admits an optimal solution. -/
theorem isPartitionReformFeasibleWellDefined_iff_exists_isPartitionReformOptimalSol
    (φ : E₁ × E₂ → EReal) (c : ι → E₁ × E₂ → ℝ) :
    IsPartitionReformFeasibleWellDefined φ c ↔ ∃ y, IsPartitionReformOptimalSol φ c y := by
  constructor
  · rintro ⟨⟨_, hbdd⟩, y, hy, hmin⟩
    exact ⟨y, hy, bot_lt_iff_ne_bot.mpr (hbdd.mem_ne_bot ⟨y, hy, rfl⟩), hmin⟩
  · rintro ⟨y, hy, hbot, hmin⟩
    refine ⟨⟨⟨y, hy⟩, (partitionSubValue φ c y).toReal, ?_⟩, y, hy, hmin⟩
    rintro _ ⟨y', hy', rfl⟩
    exact (EReal.coe_toReal_le hbot.ne').trans (hmin y' hy')

/-- Characterization of `IsPartitionReformOptimalSol` by attainment of the outer infimum. -/
theorem isPartitionReformOptimalSol_iff_eq_sInf
    (φ : E₁ × E₂ → EReal) (c : ι → E₁ × E₂ → ℝ) (y : E₁) :
    IsPartitionReformOptimalSol φ c y ↔
      y ∈ partitionFeasibleSet c ∧ ⊥ < partitionSubValue φ c y ∧
        partitionSubValue φ c y = sInf (partitionSubValue φ c '' partitionFeasibleSet c) :=
  ⟨fun h ↦ ⟨h.1, h.2.1, le_antisymm (le_sInf fun _ ⟨y', hy', heq⟩ ↦ heq ▸ h.2.2 y' hy')
      (sInf_le ⟨y, h.1, rfl⟩)⟩,
   fun ⟨hy, hbot, heq⟩ ↦ ⟨hy, hbot, fun y' hy' ↦ heq ▸ sInf_le ⟨y', hy', rfl⟩⟩⟩

/-- Forward variable-partition theorem: if `(P)` is `FWD` and `(yStar, zStar)` is an optimal
solution of `(P)`, then `(R)` is `FWD`, `yStar` is optimal for `(R)`, the subproblem at `yStar` is
`FWD`, and `zStar` is optimal for the subproblem at `yStar`. -/
theorem partition_reformulation_fwd_of_primal
    {φ : E₁ × E₂ → EReal} {c : ι → E₁ × E₂ → ℝ} {yStar : E₁} {zStar : E₂}
    (hFWD : IsFeasibleWellDefined φ c) (hOpt : IsOptimalSol φ c (yStar, zStar)) :
    IsPartitionReformFeasibleWellDefined φ c ∧
      IsPartitionReformOptimalSol φ c yStar ∧
      IsFeasibleWellDefined (fun z ↦ φ (yStar, z)) (partitionSubConstraint c yStar) ∧
      IsOptimalSol (fun z ↦ φ (yStar, z)) (partitionSubConstraint c yStar) zStar := by
  have hSubOpt : IsOptimalSol (fun z ↦ φ (yStar, z)) (partitionSubConstraint c yStar) zStar :=
    ⟨hOpt.1, hOpt.2.1, fun z hz ↦ hOpt.2.2 (yStar, z) hz⟩
  have hSubVal : partitionSubValue φ c yStar = φ (yStar, zStar) := hSubOpt.eq_sInf.symm
  have hSubFWD : IsFeasibleWellDefined (fun z ↦ φ (yStar, z)) (partitionSubConstraint c yStar) :=
    ⟨⟨⟨zStar, hOpt.1⟩,
        hFWD.1.2.mono (Set.image_subset_iff.mpr fun z hz ↦ ⟨(yStar, z), hz, rfl⟩)⟩,
      zStar, hOpt.1, hSubOpt.2.2⟩
  have hR_FD : IsPartitionReformFeasibleDefined φ c :=
    (isPartitionReformFeasibleDefined_iff_isFeasibleDefined φ c).mpr hFWD.1
  have hR_Opt : IsPartitionReformOptimalSol φ c yStar := by
    refine ⟨⟨zStar, hOpt.1⟩, hSubVal ▸ hOpt.2.1, fun y' hy' ↦ ?_⟩
    rw [hSubVal, le_partitionSubValue_iff]
    intro z hz
    exact hOpt.2.2 (y', z) hz
  have hR_FWD : IsPartitionReformFeasibleWellDefined φ c :=
    ⟨hR_FD, yStar, hR_Opt.1, hR_Opt.2.2⟩
  exact ⟨hR_FWD, hR_Opt, hSubFWD, hSubOpt⟩

/-- Backward variable-partition theorem: if `(R)` is `FWD`, `yStar` is optimal for `(R)`, and
`zStar` is optimal for the subproblem at `yStar`, then `(P)` is `FWD`, `(yStar, zStar)` is optimal
for `(P)`, and the subproblem at `yStar` is `FWD`. -/
theorem primal_fwd_of_partition_reformulation
    {φ : E₁ × E₂ → EReal} {c : ι → E₁ × E₂ → ℝ} {yStar : E₁} {zStar : E₂}
    (hR : IsPartitionReformFeasibleWellDefined φ c) (hy : IsPartitionReformOptimalSol φ c yStar)
    (hz : IsOptimalSol (fun z ↦ φ (yStar, z)) (partitionSubConstraint c yStar) zStar) :
    IsFeasibleWellDefined φ c ∧
      IsOptimalSol φ c (yStar, zStar) ∧
      IsFeasibleWellDefined (fun z ↦ φ (yStar, z)) (partitionSubConstraint c yStar) := by
  have hSubVal : partitionSubValue φ c yStar = φ (yStar, zStar) := hz.eq_sInf.symm
  have hP_FD : IsFeasibleDefined φ c :=
    (isPartitionReformFeasibleDefined_iff_isFeasibleDefined φ c).mp hR.1
  have hP_Opt : IsOptimalSol φ c (yStar, zStar) := by
    refine ⟨hz.1, hz.2.1, ?_⟩
    rintro ⟨y', z'⟩ hyz'
    have hy' : y' ∈ partitionFeasibleSet c := ⟨z', hyz'⟩
    calc φ (yStar, zStar)
        = partitionSubValue φ c yStar := hSubVal.symm
      _ ≤ partitionSubValue φ c y' := hy.2.2 y' hy'
      _ ≤ φ (y', z') := partitionSubValue_le_of_mem hyz'
  have hP_FWD : IsFeasibleWellDefined φ c := ⟨hP_FD, (yStar, zStar), hz.1, hP_Opt.2.2⟩
  have hSubFWD : IsFeasibleWellDefined (fun z ↦ φ (yStar, z)) (partitionSubConstraint c yStar) :=
    (isFeasibleWellDefined_iff_exists_isOptimalSol _ _).mpr ⟨zStar, hz⟩
  exact ⟨hP_FWD, hP_Opt, hSubFWD⟩

/-- If every `y`-subproblem attains a global minimum of `l2SqViolation`, then every `y`-subproblem
admits a unique minimal infeasibility `μ_y`. -/
theorem exists_minimalInfeasibility_partitionSubConstraint (c : ι → E₁ × E₂ → ℝ)
    (hmin : ∀ y : E₁, ∃ z : E₂, IsMinOn (l2SqViolation (partitionSubConstraint c y)) Set.univ z) :
    ∀ y : E₁, ∃! μ : ℝ≥0∞, HasMinimalInfeasibility (partitionSubConstraint c y) μ := by
  intro y
  obtain ⟨z, hz⟩ := hmin y
  refine ⟨ENNReal.ofReal (l2SqViolation (partitionSubConstraint c y) z),
    hasMinimalInfeasibility_of_isMinOn_l2SqViolation hz, fun μ' hμ' ↦ hμ'.eq
      (hasMinimalInfeasibility_of_isMinOn_l2SqViolation hz)⟩

/-- If `(φ, c)` is `⊤`-FD on `E₁ × E₂`, then for every `y : E₁` and any minimal infeasibility `μ`
of the `y`-subproblem, the `μ`-relaxed `y`-subproblem is `μ`-FD. -/
theorem isEpsilonFeasibleDefined_minimalInfeasibility_of_top_feasibleDefined
    {φ : E₁ × E₂ → EReal} {c : ι → E₁ × E₂ → ℝ}
    (htop : IsEpsilonFeasibleDefined φ c ⊤) {y : E₁} {μ : ℝ≥0∞}
    (hμ : HasMinimalInfeasibility (partitionSubConstraint c y) μ) :
    IsEpsilonFeasibleDefined (fun z ↦ φ (y, z)) (partitionSubConstraint c y) μ := by
  refine ⟨hμ.1, ?_⟩
  rw [isEpsilonFeasibleDefined_iff, epsilonFeasibleSet_top] at htop
  exact htop.2.mono (Set.image_subset_iff.mpr fun z _ ↦ ⟨(y, z), Set.mem_univ _, rfl⟩)

/-- Combined parametric minimal-infeasibility and `μ_y`-FD theorem under global violation attainment
for each `y`-subproblem and `⊤`-FD of `(φ, c)`. -/
theorem existsUnique_minimalInfeasibility_defined_partitionSubConstraint
    {φ : E₁ × E₂ → EReal} {c : ι → E₁ × E₂ → ℝ}
    (htop : IsEpsilonFeasibleDefined φ c ⊤)
    (hmin : ∀ y : E₁, ∃ z : E₂, IsMinOn (l2SqViolation (partitionSubConstraint c y)) Set.univ z) :
    ∀ y : E₁, ∃! μ : ℝ≥0∞,
      HasMinimalInfeasibility (partitionSubConstraint c y) μ ∧
        IsEpsilonFeasibleDefined (fun z ↦ φ (y, z)) (partitionSubConstraint c y) μ := by
  intro y
  obtain ⟨μ, hμ, huniq⟩ := exists_minimalInfeasibility_partitionSubConstraint c hmin y
  exact ⟨μ, ⟨hμ, isEpsilonFeasibleDefined_minimalInfeasibility_of_top_feasibleDefined htop hμ⟩,
    fun μ' hμ' ↦ huniq μ' hμ'.1⟩

end VariablePartition

section EquivalenceTransport

variable {E E' E₁ E₂ ι : Type*} [Fintype ι]

/-- Transport of `Optimization.l2SqViolation` along an equivalence `e : E ≃ E'`. -/
theorem l2SqViolation_equiv (e : E ≃ E') (c : ι → E → ℝ) (y : E') :
    l2SqViolation (fun k p ↦ c k (e.symm p)) y = l2SqViolation c (e.symm y) := rfl

/-- Evaluation of transported `Optimization.l2SqViolation` at `e x`. -/
theorem l2SqViolation_equiv_apply (e : E ≃ E') (c : ι → E → ℝ) (x : E) :
    l2SqViolation (fun k p ↦ c k (e.symm p)) (e x) = l2SqViolation c x := by
  rw [l2SqViolation_equiv, e.symm_apply_apply]

/-- Transport of `Optimization.epsilonFeasibleSet` membership along `e : E ≃ E'`. -/
theorem mem_epsilonFeasibleSet_equiv_iff (e : E ≃ E') (c : ι → E → ℝ) (ε : ℝ≥0∞) (y : E') :
    y ∈ epsilonFeasibleSet (fun k p ↦ c k (e.symm p)) ε ↔ e.symm y ∈ epsilonFeasibleSet c ε :=
  Iff.rfl

/-- Exact image invariance of `Optimization.epsilonFeasibleSet` along `e : E ≃ E'`. -/
theorem image_epsilonFeasibleSet_equiv (e : E ≃ E') (φ : E → EReal) (c : ι → E → ℝ) (ε : ℝ≥0∞) :
    (fun p ↦ φ (e.symm p)) '' epsilonFeasibleSet (fun k p ↦ c k (e.symm p)) ε =
      φ '' epsilonFeasibleSet c ε := by
  ext v
  constructor
  · rintro ⟨y, hy, rfl⟩
    exact ⟨e.symm y, hy, rfl⟩
  · rintro ⟨x, hx, rfl⟩
    exact ⟨e x, by simpa [mem_epsilonFeasibleSet_equiv_iff] using hx, by simp⟩

/-- Equivalence transport of `Optimization.IsEpsilonFeasible`. -/
theorem isEpsilonFeasible_equiv_iff (e : E ≃ E') (c : ι → E → ℝ) (ε : ℝ≥0∞) :
    IsEpsilonFeasible (fun k p ↦ c k (e.symm p)) ε ↔ IsEpsilonFeasible c ε := by
  constructor
  · rintro ⟨y, hy⟩
    exact ⟨e.symm y, hy⟩
  · rintro ⟨x, hx⟩
    exact ⟨e x, by simpa [mem_epsilonFeasibleSet_equiv_iff] using hx⟩

/-- Equivalence transport of `Optimization.IsEpsilonFeasibleDefined`. -/
theorem isEpsilonFeasibleDefined_equiv_iff (e : E ≃ E') (φ : E → EReal) (c : ι → E → ℝ)
    (ε : ℝ≥0∞) :
    IsEpsilonFeasibleDefined (fun p ↦ φ (e.symm p)) (fun k p ↦ c k (e.symm p)) ε ↔
      IsEpsilonFeasibleDefined φ c ε := by
  rw [isEpsilonFeasibleDefined_iff, isEpsilonFeasibleDefined_iff, isEpsilonFeasible_equiv_iff,
    image_epsilonFeasibleSet_equiv]

/-- Equivalence transport of `Optimization.IsEpsilonFeasibleWellDefined`. -/
theorem isEpsilonFeasibleWellDefined_equiv_iff (e : E ≃ E') (φ : E → EReal) (c : ι → E → ℝ)
    (ε : ℝ≥0∞) :
    IsEpsilonFeasibleWellDefined (fun p ↦ φ (e.symm p)) (fun k p ↦ c k (e.symm p)) ε ↔
      IsEpsilonFeasibleWellDefined φ c ε := by
  rw [isEpsilonFeasibleWellDefined_iff, isEpsilonFeasibleWellDefined_iff,
    isEpsilonFeasibleDefined_equiv_iff]
  refine and_congr_right fun _ ↦ ⟨fun ⟨y, hy, hmin⟩ ↦ ?_, fun ⟨x, hx, hmin⟩ ↦ ?_⟩
  · refine ⟨e.symm y, hy, fun x hx ↦ ?_⟩
    exact hmin (e x) (by simpa [mem_epsilonFeasibleSet_equiv_iff] using hx) |>.trans_eq (by simp)
  · exact ⟨e x, by simpa [mem_epsilonFeasibleSet_equiv_iff] using hx,
      fun y hy ↦ by simpa using hmin (e.symm y) hy⟩

/-- Equivalence transport of `Optimization.IsEpsilonOptimalSol` at `y : E'`. -/
theorem isEpsilonOptimalSol_equiv_iff (e : E ≃ E') (φ : E → EReal) (c : ι → E → ℝ) (ε : ℝ≥0∞)
    (y : E') :
    IsEpsilonOptimalSol (fun p ↦ φ (e.symm p)) (fun k p ↦ c k (e.symm p)) ε y ↔
      IsEpsilonOptimalSol φ c ε (e.symm y) := by
  rw [isEpsilonOptimalSol_iff, isEpsilonOptimalSol_iff, mem_epsilonFeasibleSet_equiv_iff]
  refine and_congr_right fun _ ↦ and_congr_right fun _ ↦ ?_
  exact ⟨fun h x hx ↦ by simpa using h (e x) (by simpa [mem_epsilonFeasibleSet_equiv_iff] using hx),
    fun h y' hy' ↦ h (e.symm y') hy'⟩

/-- Equivalence transport of `Optimization.IsEpsilonOptimalSol` at `e x`. -/
theorem isEpsilonOptimalSol_equiv_apply_iff (e : E ≃ E') (φ : E → EReal) (c : ι → E → ℝ)
    (ε : ℝ≥0∞) (x : E) :
    IsEpsilonOptimalSol (fun p ↦ φ (e.symm p)) (fun k p ↦ c k (e.symm p)) ε (e x) ↔
      IsEpsilonOptimalSol φ c ε x := by
  rw [isEpsilonOptimalSol_equiv_iff, e.symm_apply_apply]

/-- Equivalence transport of `Optimization.IsInfeasible`. -/
theorem isInfeasible_equiv_iff (e : E ≃ E') (c : ι → E → ℝ) :
    IsInfeasible (fun k p ↦ c k (e.symm p)) ↔ IsInfeasible c := by
  rw [isInfeasible_iff, isInfeasible_iff, isEpsilonFeasible_equiv_iff]

/-- Equivalence transport of `Optimization.IsFeasible`. -/
theorem isFeasible_equiv_iff (e : E ≃ E') (c : ι → E → ℝ) :
    IsFeasible (fun k p ↦ c k (e.symm p)) ↔ IsFeasible c :=
  isEpsilonFeasible_equiv_iff e c 0

/-- Equivalence transport of `Optimization.IsFeasibleDefined`. -/
theorem isFeasibleDefined_equiv_iff (e : E ≃ E') (φ : E → EReal) (c : ι → E → ℝ) :
    IsFeasibleDefined (fun p ↦ φ (e.symm p)) (fun k p ↦ c k (e.symm p)) ↔
      IsFeasibleDefined φ c :=
  isEpsilonFeasibleDefined_equiv_iff e φ c 0

/-- Equivalence transport of `Optimization.IsFeasibleWellDefined`. -/
theorem isFeasibleWellDefined_equiv_iff (e : E ≃ E') (φ : E → EReal) (c : ι → E → ℝ) :
    IsFeasibleWellDefined (fun p ↦ φ (e.symm p)) (fun k p ↦ c k (e.symm p)) ↔
      IsFeasibleWellDefined φ c :=
  isEpsilonFeasibleWellDefined_equiv_iff e φ c 0

/-- Equivalence transport of `Optimization.IsOptimalSol`. -/
theorem isOptimalSol_equiv_iff (e : E ≃ E') (φ : E → EReal) (c : ι → E → ℝ) (x : E) :
    IsOptimalSol (fun p ↦ φ (e.symm p)) (fun k p ↦ c k (e.symm p)) (e x) ↔
      IsOptimalSol φ c x :=
  isEpsilonOptimalSol_equiv_apply_iff e φ c 0 x

/-- Equivalence transport of `Optimization.HasMinimalInfeasibility`. -/
theorem hasMinimalInfeasibility_equiv_iff (e : E ≃ E') (c : ι → E → ℝ) (μ : ℝ≥0∞) :
    HasMinimalInfeasibility (fun k p ↦ c k (e.symm p)) μ ↔ HasMinimalInfeasibility c μ := by
  simp only [hasMinimalInfeasibility_iff, isEpsilonFeasible_equiv_iff]

/-- Forward variable-partition theorem along an equivalence `e : E ≃ E₁ × E₂`. -/
theorem partition_reformulation_fwd_of_primal_equiv (e : E ≃ E₁ × E₂)
    {φ : E → EReal} {c : ι → E → ℝ} {xStar : E}
    (hFWD : IsFeasibleWellDefined φ c) (hOpt : IsOptimalSol φ c xStar) :
    IsPartitionReformFeasibleWellDefined
        (fun p ↦ φ (e.symm p)) (fun k p ↦ c k (e.symm p)) ∧
      IsPartitionReformOptimalSol
        (fun p ↦ φ (e.symm p)) (fun k p ↦ c k (e.symm p)) (e xStar).1 ∧
      IsFeasibleWellDefined
        (fun z ↦ φ (e.symm ((e xStar).1, z)))
        (partitionSubConstraint (fun k p ↦ c k (e.symm p)) (e xStar).1) ∧
      IsOptimalSol
        (fun z ↦ φ (e.symm ((e xStar).1, z)))
        (partitionSubConstraint (fun k p ↦ c k (e.symm p)) (e xStar).1) (e xStar).2 := by
  have hFWD' := (isFeasibleWellDefined_equiv_iff e φ c).mpr hFWD
  have hOpt' : IsOptimalSol (fun p ↦ φ (e.symm p)) (fun k p ↦ c k (e.symm p))
      ((e xStar).1, (e xStar).2) := by
    simpa [Prod.mk.eta] using (isOptimalSol_equiv_iff e φ c xStar).mpr hOpt
  exact partition_reformulation_fwd_of_primal hFWD' hOpt'

/-- Backward variable-partition theorem along an equivalence `e : E ≃ E₁ × E₂`. -/
theorem primal_fwd_of_partition_reformulation_equiv (e : E ≃ E₁ × E₂)
    {φ : E → EReal} {c : ι → E → ℝ} {yStar : E₁} {zStar : E₂}
    (hR : IsPartitionReformFeasibleWellDefined (fun p ↦ φ (e.symm p)) (fun k p ↦ c k (e.symm p)))
    (hy : IsPartitionReformOptimalSol (fun p ↦ φ (e.symm p)) (fun k p ↦ c k (e.symm p)) yStar)
    (hz : IsOptimalSol (fun z ↦ φ (e.symm (yStar, z)))
      (partitionSubConstraint (fun k p ↦ c k (e.symm p)) yStar) zStar) :
    IsFeasibleWellDefined φ c ∧ IsOptimalSol φ c (e.symm (yStar, zStar)) := by
  obtain ⟨hFWD', hOpt', _⟩ := primal_fwd_of_partition_reformulation hR hy hz
  refine ⟨(isFeasibleWellDefined_equiv_iff e φ c).mp hFWD', ?_⟩
  exact (isEpsilonOptimalSol_equiv_iff e φ c 0 (yStar, zStar)).mp hOpt'

end EquivalenceTransport

/-! ### 5. Concrete Positive and Sharpness Witnesses on `ℝ` and `ℝ × ℝ` -/

section Witnesses

/-- Negative witness on `ℝ`: the continuous constraint `c(x) = exp x` (`ι = Fin 1`) is
infeasible (`IsInfeasible c`), yet admits no minimal infeasibility
(`¬ ∃ μ, HasMinimalInfeasibility c μ`). -/
theorem exists_isInfeasible_not_exists_hasMinimalInfeasibility :
    ∃ c : Fin 1 → ℝ → ℝ, (∀ k, Continuous (c k)) ∧ IsInfeasible c ∧
      ¬ ∃ μ : ℝ≥0∞, HasMinimalInfeasibility c μ := by
  let c : Fin 1 → ℝ → ℝ := fun _ x ↦ Real.exp x
  refine ⟨c, fun _ ↦ Real.continuous_exp, ?_, ?_⟩
  · rw [isInfeasible_iff_forall_exists_pos]
    exact fun x ↦ ⟨0, Real.exp_pos x⟩
  · rintro ⟨μ, hμ⟩
    have hμ_lt : μ < ⊤ := hμ.lt_top
    rcases eq_or_ne μ 0 with rfl | hμ_ne
    · exact absurd hμ.1 (by
        rw [← isInfeasible_iff, isInfeasible_iff_forall_exists_pos]
        exact fun x ↦ ⟨0, Real.exp_pos x⟩)
    · have hδ : 0 < μ.toReal := ENNReal.toReal_pos hμ_ne hμ_lt.ne
      let x : ℝ := Real.log (Real.sqrt (μ.toReal / 2))
      have hsq : 0 < Real.sqrt (μ.toReal / 2) := Real.sqrt_pos.mpr (half_pos hδ)
      have hexp : Real.exp x = Real.sqrt (μ.toReal / 2) := Real.exp_log hsq
      have hviol : l2SqViolation c x = μ.toReal / 2 := by
        rw [l2SqViolation_apply, Fin.sum_univ_one]
        simp only [c, hexp, max_eq_left hsq.le]
        exact Real.sq_sqrt (half_pos hδ).le
      have hε_lt : ENNReal.ofReal (l2SqViolation c x) < μ := by
        rw [hviol, ENNReal.ofReal_lt_iff_lt_toReal (half_pos hδ).le hμ_lt.ne]
        linarith
      exact hε_lt.not_ge (hμ.le_of_isEpsilonFeasible (isEpsilonFeasible_l2SqViolation c x))

/-- Positive witness on `ℝ`: the continuous conflicting constraints `c₀(x) = x` and
`c₁(x) = 2 - x` (`ι = Fin 2`) are infeasible, yet attain a unique minimal infeasibility `μ = 2` at
`x = 1`. -/
theorem exists_isInfeasible_hasMinimalInfeasibility_witness_real :
    ∃ c : Fin 2 → ℝ → ℝ, (∀ k, Continuous (c k)) ∧ IsInfeasible c ∧
      HasMinimalInfeasibility c 2 := by
  let c : Fin 2 → ℝ → ℝ := fun k x ↦ if k = 0 then x else 2 - x
  have hc : ∀ k, Continuous (c k) := fun k ↦ by
    fin_cases k
    · exact continuous_id
    · exact continuous_const.sub continuous_id
  have hinf : IsInfeasible c := by
    rw [isInfeasible_iff_forall_exists_pos]
    intro x
    by_cases hx : 0 < x
    · exact ⟨0, by simp [c, hx]⟩
    · exact ⟨1, by simp [c]; linarith⟩
  have hc0 (x : ℝ) : c 0 x = x := rfl
  have hc1 (x : ℝ) : c 1 x = 2 - x := by simp [c]
  have hmin : IsMinOn (l2SqViolation c) Set.univ 1 := by
    rw [isMinOn_univ_iff]
    intro x
    rw [l2SqViolation_apply, l2SqViolation_apply, Fin.sum_univ_two, Fin.sum_univ_two,
      hc0, hc1, hc0, hc1]
    have hsum : 2 ≤ max x 0 + max (2 - x) 0 := by
      linarith [le_max_left x 0, le_max_left (2 - x) 0]
    have hsq : 0 ≤ (max x 0 - max (2 - x) 0) ^ 2 := sq_nonneg _
    have h1 : (max (1 : ℝ) 0) ^ 2 = 1 := by norm_num
    have h2 : (max (2 - (1 : ℝ)) 0) ^ 2 = 1 := by norm_num
    rw [h1, h2]
    nlinarith
  have hviol : ENNReal.ofReal (l2SqViolation c 1) = 2 := by
    rw [l2SqViolation_apply, Fin.sum_univ_two, hc0, hc1]
    norm_num
  refine ⟨c, hc, hinf, ?_⟩
  rw [← hviol]
  exact hasMinimalInfeasibility_of_isMinOn_l2SqViolation hmin

/-- Sharpness witness on `ℝ × ℝ`: for `φ(y, z) = exp(|y| + z)` and `c ≡ 0`, the variable-partition
reformulation `(R)` has `partitionSubValue φ c y = 0` everywhere, so `(R)` is `FWD` and every `y`
is optimal for `(R)`, whereas every subproblem `S(y)` and the primal `(P)` are `FD` and not `FWD`.
-/
theorem exists_partition_reform_optimal_subproblem_not_fwd :
    ∃ (φ : ℝ × ℝ → EReal) (c : Fin 1 → ℝ × ℝ → ℝ),
      IsPartitionReformFeasibleWellDefined φ c ∧
      (∀ y : ℝ, IsPartitionReformOptimalSol φ c y) ∧
      (∀ y : ℝ, IsFeasibleDefined (fun z ↦ φ (y, z)) (partitionSubConstraint c y) ∧
        ¬ IsFeasibleWellDefined (fun z ↦ φ (y, z)) (partitionSubConstraint c y)) ∧
      IsFeasibleDefined φ c ∧ ¬ IsFeasibleWellDefined φ c := by
  let φ : ℝ × ℝ → EReal := fun p ↦ (Real.exp (|p.1| + p.2) : EReal)
  let c : Fin 1 → ℝ × ℝ → ℝ := fun _ _ ↦ 0
  have hfeasP : epsilonFeasibleSet c 0 = Set.univ := by
    ext p
    simp [c]
  have hfeasS (y : ℝ) : epsilonFeasibleSet (partitionSubConstraint c y) 0 = Set.univ := by
    ext z
    simp [c]
  have hfeasR : partitionFeasibleSet c = Set.univ := by
    ext y
    simp [mem_partitionFeasibleSet_iff, isEpsilonFeasible_iff, hfeasS y]
  have hval (y : ℝ) : partitionSubValue φ c y = 0 := by
    rw [partitionSubValue_def, hfeasS y, Set.image_univ]
    refine le_antisymm ?_ (le_sInf fun _ ⟨z, hz⟩ ↦
      hz ▸ EReal.coe_nonneg.mpr (Real.exp_pos _).le)
    rw [← not_lt]
    intro hpos
    obtain ⟨δ, hδ0, hδ_lt⟩ := EReal.exists_between_coe_real hpos
    have hδ_pos : 0 < δ := EReal.coe_pos.mp hδ0
    let z : ℝ := Real.log (δ / 2) - |y|
    have hz_lt : φ (y, z) < (δ : EReal) := by
      simp only [φ, z, add_sub_cancel, Real.exp_log (by linarith : 0 < δ / 2), EReal.coe_lt_coe_iff]
      linarith
    exact (sInf_le (Set.mem_range_self z)).trans_lt hz_lt |>.not_ge hδ_lt.le
  have hR_opt (y : ℝ) : IsPartitionReformOptimalSol φ c y := by
    refine ⟨by simp [hfeasR], ?_, ?_⟩
    · rw [hval y]
      exact EReal.bot_lt_zero
    · intro y' _
      rw [hval y, hval y']
  have hR_FWD : IsPartitionReformFeasibleWellDefined φ c :=
    (isPartitionReformFeasibleWellDefined_iff_exists_isPartitionReformOptimalSol φ c).mpr
      ⟨0, hR_opt 0⟩
  have hS (y : ℝ) : IsFeasibleDefined (fun z ↦ φ (y, z)) (partitionSubConstraint c y) ∧
      ¬ IsFeasibleWellDefined (fun z ↦ φ (y, z)) (partitionSubConstraint c y) := by
    refine ⟨⟨⟨0, by simp [hfeasS y]⟩, 0, fun _ ⟨z, _, hz⟩ ↦
        hz ▸ EReal.coe_nonneg.mpr (Real.exp_pos _).le⟩, ?_⟩
    rintro ⟨_, z, _, hmin⟩
    have hle := hmin (z - 1) (by simp [hfeasS y])
    simp only [φ, EReal.coe_le_coe_iff, Real.exp_le_exp] at hle
    linarith
  have hP_FD : IsFeasibleDefined φ c :=
    (isPartitionReformFeasibleDefined_iff_isFeasibleDefined φ c).mp hR_FWD.1
  have hP_not_FWD : ¬ IsFeasibleWellDefined φ c := by
    rintro ⟨_, ⟨y, z⟩, _, hmin⟩
    have hle := hmin (y, z - 1) (by simp [hfeasP])
    simp only [φ, EReal.coe_le_coe_iff, Real.exp_le_exp] at hle
    linarith
  exact ⟨φ, c, hR_FWD, hR_opt, hS, hP_FD, hP_not_FWD⟩

/-- Positive constrained witness on `ℝ × ℝ`: for `φ(y, z) = y ^ 2 + z ^ 2` subject to
`1 - y - z ≤ 0`, `(P)` is `FWD` with optimal solution `(1 / 2, 1 / 2)`, hence `(R)` and the
subproblem at `1 / 2` are `FWD` with optimal solutions `1 / 2` and `1 / 2`. -/
theorem exists_partition_reform_fwd_witness_prod_real :
    ∃ (φ : ℝ × ℝ → EReal) (c : Fin 1 → ℝ × ℝ → ℝ),
      IsFeasibleWellDefined φ c ∧ IsOptimalSol φ c (1 / 2, 1 / 2) ∧
      IsPartitionReformFeasibleWellDefined φ c ∧ IsPartitionReformOptimalSol φ c (1 / 2) ∧
      IsFeasibleWellDefined (fun z ↦ φ (1 / 2, z)) (partitionSubConstraint c (1 / 2)) ∧
      IsOptimalSol (fun z ↦ φ (1 / 2, z)) (partitionSubConstraint c (1 / 2)) (1 / 2) := by
  let φ : ℝ × ℝ → EReal := fun p ↦ ((p.1 ^ 2 + p.2 ^ 2 : ℝ) : EReal)
  let c : Fin 1 → ℝ × ℝ → ℝ := fun _ p ↦ 1 - p.1 - p.2
  have hmem : (1 / 2, 1 / 2) ∈ epsilonFeasibleSet c 0 := by
    rw [mem_epsilonFeasibleSet_zero_iff]
    intro _; simp [c]; norm_num
  have hmin : ∀ p ∈ epsilonFeasibleSet c 0, φ (1 / 2, 1 / 2) ≤ φ p := by
    rintro ⟨y, z⟩ hp
    rw [mem_epsilonFeasibleSet_zero_iff] at hp
    have hyz : 1 ≤ y + z := by linarith [hp 0]
    simp only [φ, EReal.coe_le_coe_iff]
    nlinarith [sq_nonneg (y - z)]
  have hOpt : IsOptimalSol φ c (1 / 2, 1 / 2) := ⟨hmem, EReal.bot_lt_coe _, hmin⟩
  have hFWD : IsFeasibleWellDefined φ c :=
    (isFeasibleWellDefined_iff_exists_isOptimalSol φ c).mpr ⟨(1 / 2, 1 / 2), hOpt⟩
  obtain ⟨hR_FWD, hR_Opt, hS_FWD, hS_Opt⟩ := partition_reformulation_fwd_of_primal hFWD hOpt
  exact ⟨φ, c, hFWD, hOpt, hR_FWD, hR_Opt, hS_FWD, hS_Opt⟩

end Witnesses

end Optimization
