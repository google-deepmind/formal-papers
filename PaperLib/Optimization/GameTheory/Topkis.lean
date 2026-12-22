/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The PaperLib contributors
-/
module

public import PaperLib.Optimization.GameTheory.SupermodularGame

/-!
# Topkis's Monotonicity Theorem, Extremal Nash Equilibria, and Best-Response Convergence

This module develops the core equilibrium and algorithmic theory of supermodular strategic-form
games under standard Lean axioms:

- **Topkis's monotonicity theorem**: lattice comparative statics for constrained best responses
  (`IsBestResponseOn.inf_mem_and_sup_mem`), sublattice closure of individual best-response sets
  (`IsBestResponseOn.inf_mem_of_same`, `IsBestResponseOn.sup_mem_of_same`), and monotonicity of
  single-valued best-response selections (`IsSupermodularGameOn.le_of_isBestResponseOn_of_unique`,
  `IsSupermodularGameOn.bestResponse_mono_of_unique`).
- **Topkis–Tarski existence and extremal Nash equilibria**: existence, closedness, and extremal
  selections of best responses on compact real boxes (`leastBestResponse`, `greatestBestResponse`,
  `isLeast_leastBestResponse_Icc`, `isGreatest_greatestBestResponse_Icc`,
  `monotoneOn_leastBestResponse_Icc`, `monotoneOn_greatestBestResponse_Icc`), and application of
  Knaster–Tarski's fixed-point theorem (`OrderHom.lfp`, `OrderHom.gfp`) on $\prod_i [a_i, b_i]$ to
  construct the least and greatest pure Nash equilibria $x_* \le x^*$ bounding all pure Nash
  equilibria (`IsSupermodularGameOn.exists_least_greatest_isNashEquilibriumOn_Icc`,
  `IsSupermodularGameOn.exists_isNashEquilibriumOn_Icc`).
- **Monotone convergence of best-response dynamics**: closed-graph continuity of constrained best
  responses (`isBestResponseOn_of_tendsto`) and monotone convergence from the bottom corner $a$ and
  top corner $b$ to pure Nash equilibria for both simultaneous best-response iteration
  (`simultaneousBRSeq`, `IsSupermodularGameOn.tendsto_simultaneousBR_of_unique`,
  `IsSupermodularGameOn.tendsto_simultaneousBR_top_of_unique`) and two-player alternating
  Gauss–Seidel best-response iteration (`alternatingBRStep`, `alternatingBRSeq`,
  `IsSupermodularGameOn.tendsto_alternatingBR_of_unique`,
  `IsSupermodularGameOn.tendsto_alternatingBR_top_of_unique`).
- **Damped coordination witness**: a concrete two-player game on $[0, 1]^2$ with unique best
  responses (`dampedCoordinationPayoff`, `dampedCoordinationBR`) instantiating extremal Nash
  equilibria and monotone best-response convergence.

## Main definitions

- `GameTheory.leastBestResponse`, `GameTheory.greatestBestResponse`: extremal constrained
  best-response selections on real strategy sets.
- `GameTheory.simultaneousBRSeq`, `GameTheory.alternatingBRStep`, `GameTheory.alternatingBRSeq`:
  simultaneous and two-player alternating Gauss–Seidel best-response dynamics.
- `GameTheory.dampedCoordinationPayoff`, `GameTheory.dampedCoordinationBR`: concrete two-player
  damped quadratic coordination game and its unique best-response operator.

## Main results

- `GameTheory.IsBestResponseOn.inf_mem_and_sup_mem`,
  `GameTheory.IsBestResponseOn.inf_mem_of_same`, `GameTheory.IsBestResponseOn.sup_mem_of_same`,
  `GameTheory.IsSupermodularGameOn.le_of_isBestResponseOn_of_unique`,
  `GameTheory.IsSupermodularGameOn.bestResponse_mono_of_unique`: Topkis's monotonicity theorem and
  sublattice structure of best responses.
- `GameTheory.isLeast_leastBestResponse_Icc`, `GameTheory.isGreatest_greatestBestResponse_Icc`,
  `GameTheory.monotoneOn_leastBestResponse_Icc`, `GameTheory.monotoneOn_greatestBestResponse_Icc`:
  extremal best-response selections and monotonicity on compact real boxes.
- `GameTheory.IsSupermodularGameOn.exists_least_greatest_isNashEquilibriumOn_Icc`,
  `GameTheory.IsSupermodularGameOn.exists_isNashEquilibriumOn_Icc`: Topkis–Tarski existence of
  least and greatest pure Nash equilibria.
- `GameTheory.isBestResponseOn_of_tendsto`,
  `GameTheory.IsSupermodularGameOn.tendsto_simultaneousBR_of_unique`,
  `GameTheory.IsSupermodularGameOn.tendsto_simultaneousBR_top_of_unique`,
  `GameTheory.IsSupermodularGameOn.tendsto_alternatingBR_of_unique`,
  `GameTheory.IsSupermodularGameOn.tendsto_alternatingBR_top_of_unique`: closed-graph continuity
  and monotone convergence of simultaneous and alternating best-response dynamics.
- `GameTheory.isSupermodularGameOn_dampedCoordinationPayoff`,
  `GameTheory.isBestResponseOn_dampedCoordinationBR`,
  `GameTheory.eq_dampedCoordinationBR_of_isBestResponseOn`,
  `GameTheory.tendsto_simultaneousBR_dampedCoordinationPayoff`: supermodularity, unique best
  responses, and convergence for the damped coordination game.

## References

* D. M. Topkis, *Equilibrium points in a nonzero-sum $n$-person submodular game*,
  *SIAM J. Control Optim.* **17** (1979), no. 6, 773--787, `doi:10.1137/0317054`.
* D. M. Topkis, *Supermodularity and Complementarity*, Princeton University Press,
  Princeton, NJ, 1998, ISBN 978-0-691-03244-3.
* A. Tarski, *A lattice-theoretical fixpoint theorem and its applications*,
  *Pacific J. Math.* **5** (1955), no. 2, 285--309.
* X. Vives, *Nash equilibrium with strategic complementarities*,
  *J. Math. Econom.* **19** (1990), no. 3, 305--321, `doi:10.1016/0304-4068(90)90005-T`.
* P. Milgrom and J. Roberts, *Rationalizability, learning, and equilibrium in games with
  strategic complementarities*, *Econometrica* **58** (1990), no. 6, 1255--1277,
  `doi:10.2307/2938316`.
* Zhongyu Wang, Tiejun Lv, Jie Zeng, Wei Ni, *Placement and Resource Allocation of
  Wireless-Powered Multiantenna UAV for Energy-Efficient Multiuser NOMA*, arXiv:2204.09350
  (2022) (source licensed under CC0 1.0).

## Tags

game theory, supermodular game, Topkis's theorem, Nash equilibrium, best-response dynamics
-/

public section

open scoped Topology

namespace GameTheory

section TopkisMonotonicity

variable {ι : Type*} {X : ι → Type*} {β : Type*}

/-- **Topkis's Monotonicity Theorem** (lattice comparative statics for best responses): in a
finite-player supermodular game on $S$, if $x \le x'$ in $\prod_j S_j$, $y$ is a constrained best
response for player $i$ against $x$, and $y'$ is a constrained best response for player $i$ against
$x'$, then $y \sqcap y'$ is a constrained best response against $x$ and $y \sqcup y'$ is a
constrained best response against $x'$. -/
theorem IsBestResponseOn.inf_mem_and_sup_mem [Finite ι] [DecidableEq ι]
    [∀ j, Lattice (X j)] [AddCommGroup β] [PartialOrder β] [IsOrderedAddMonoid β]
    {S : ∀ j, Set (X j)} {u : ι → (∀ j, X j) → β} {i : ι} {x x' : ∀ j, X j} {y y' : X i}
    (hy : IsBestResponseOn S u i x y) (hgame : IsSupermodularGameOn S u)
    (hx : x ∈ Set.pi Set.univ S) (hx' : x' ∈ Set.pi Set.univ S) (hxx' : x ≤ x')
    (hy' : IsBestResponseOn S u i x' y') :
    IsBestResponseOn S u i x (y ⊓ y') ∧ IsBestResponseOn S u i x' (y ⊔ y') := by
  -- Step 1: Sublattice closure of `S i` keeps both `y ⊓ y'` and `y ⊔ y'` feasible.
  have hinf_mem : y ⊓ y' ∈ S i := (hgame.sublattice i).inf_mem hy.mem hy'.mem
  have hsup_mem : y ⊔ y' ∈ S i := (hgame.sublattice i).sup_mem hy.mem hy'.mem
  -- Step 2: Increasing differences + optimality of `y'` gives `u i (x, y) ≤ u i (x, y ⊓ y')`.
  have hsub_sup : u i (Function.update x i (y ⊔ y')) - u i (Function.update x i y') ≤
      u i (Function.update x' i (y ⊔ y')) - u i (Function.update x' i y') := by
    rw [sub_le_sub_iff, add_comm (u i (Function.update x i (y ⊔ y'))),
      add_comm (u i (Function.update x' i (y ⊔ y')))]
    exact hgame.increasingDifferences_profile hx hx' hxx' hy'.mem hsup_mem le_sup_right
  have hu_sup : u i (Function.update x i (y ⊔ y')) ≤ u i (Function.update x i y') :=
    sub_nonpos.mp (hsub_sup.trans (sub_nonpos.mpr (hy'.le hsup_mem)))
  have hy_le_inf : u i (Function.update x i y) ≤ u i (Function.update x i (y ⊓ y')) := by
    have hsm := (hgame.supermodular hx y hy.mem y' hy'.mem).trans
      (add_le_add_left hu_sup (u i (Function.update x i (y ⊓ y'))))
    rw [add_comm (u i (Function.update x i y')) (u i (Function.update x i (y ⊓ y')))] at hsm
    exact le_of_add_le_add_right hsm
  -- Step 3: Symmetrically, optimality of `y` gives `u i (x', y') ≤ u i (x', y ⊔ y')`.
  have hu_inf : u i (Function.update x' i (y ⊓ y')) ≤ u i (Function.update x' i y) :=
    sub_nonpos.mp ((sub_le_sub_iff.mpr
      (hgame.increasingDifferences_profile hx hx' hxx' hinf_mem hy.mem inf_le_left)).trans
      (sub_nonpos.mpr (hy.le hinf_mem)))
  have hy'_le_sup : u i (Function.update x' i y') ≤ u i (Function.update x' i (y ⊔ y')) := by
    have hsm := (hgame.supermodular hx' y hy.mem y' hy'.mem).trans
      (add_le_add_right hu_inf (u i (Function.update x' i (y ⊔ y'))))
    rw [add_comm (u i (Function.update x' i y)) (u i (Function.update x' i y'))] at hsm
    exact le_of_add_le_add_right hsm
  exact ⟨⟨hinf_mem, fun z hz ↦ (hy.le hz).trans hy_le_inf⟩,
    ⟨hsup_mem, fun z hz ↦ (hy'.le hz).trans hy'_le_sup⟩⟩

/-- At any fixed profile $x \in \prod_j S_j$ in a finite-player supermodular game, player $i$'s
constrained best-response set is closed under pairwise meets. -/
theorem IsBestResponseOn.inf_mem_of_same [Finite ι] [DecidableEq ι]
    [∀ j, Lattice (X j)] [AddCommGroup β] [PartialOrder β] [IsOrderedAddMonoid β]
    {S : ∀ j, Set (X j)} {u : ι → (∀ j, X j) → β} {i : ι} {x : ∀ j, X j} {y y' : X i}
    (hy : IsBestResponseOn S u i x y) (hgame : IsSupermodularGameOn S u)
    (hx : x ∈ Set.pi Set.univ S) (hy' : IsBestResponseOn S u i x y') :
    IsBestResponseOn S u i x (y ⊓ y') :=
  (hy.inf_mem_and_sup_mem hgame hx hx le_rfl hy').1

/-- At any fixed profile $x \in \prod_j S_j$ in a finite-player supermodular game, player $i$'s
constrained best-response set is closed under pairwise joins. -/
theorem IsBestResponseOn.sup_mem_of_same [Finite ι] [DecidableEq ι]
    [∀ j, Lattice (X j)] [AddCommGroup β] [PartialOrder β] [IsOrderedAddMonoid β]
    {S : ∀ j, Set (X j)} {u : ι → (∀ j, X j) → β} {i : ι} {x : ∀ j, X j} {y y' : X i}
    (hy : IsBestResponseOn S u i x y) (hgame : IsSupermodularGameOn S u)
    (hx : x ∈ Set.pi Set.univ S) (hy' : IsBestResponseOn S u i x y') :
    IsBestResponseOn S u i x (y ⊔ y') :=
  (hy.inf_mem_and_sup_mem hgame hx hx le_rfl hy').2

/-- Pairwise monotonicity of best responses when either $x$ or $x'$ has a unique best response. -/
theorem IsSupermodularGameOn.le_of_isBestResponseOn_of_unique [Finite ι] [DecidableEq ι]
    [∀ j, Lattice (X j)] [AddCommGroup β] [PartialOrder β] [IsOrderedAddMonoid β]
    {S : ∀ j, Set (X j)} {u : ι → (∀ j, X j) → β}
    (hgame : IsSupermodularGameOn S u) {i : ι} {x x' : ∀ j, X j} {y y' : X i}
    (hx : x ∈ Set.pi Set.univ S) (hx' : x' ∈ Set.pi Set.univ S) (hxx' : x ≤ x')
    (hy : IsBestResponseOn S u i x y) (hy' : IsBestResponseOn S u i x' y')
    (huniq : (∀ z, IsBestResponseOn S u i x z → z = y) ∨
      (∀ z, IsBestResponseOn S u i x' z → z = y')) :
    y ≤ y' := by
  obtain ⟨hinf, hsup⟩ := hy.inf_mem_and_sup_mem hgame hx hx' hxx' hy'
  rcases huniq with hux | hux'
  · exact inf_eq_left.mp (hux (y ⊓ y') hinf)
  · exact sup_eq_right.mp (hux' (y ⊔ y') hsup)

/-- **Topkis's Monotonicity Theorem (Single-Valued Form)**: when every profile
$x \in \prod_j S_j$ admits a unique constrained best response `br x` for player $i$ in a
finite-player supermodular game, `br` is monotone nondecreasing on $\prod_j S_j$. -/
theorem IsSupermodularGameOn.bestResponse_mono_of_unique [Finite ι] [DecidableEq ι]
    [∀ j, Lattice (X j)] [AddCommGroup β] [PartialOrder β] [IsOrderedAddMonoid β]
    {S : ∀ j, Set (X j)} {u : ι → (∀ j, X j) → β}
    (hgame : IsSupermodularGameOn S u) (i : ι) (br : (∀ j, X j) → X i)
    (hbr : ∀ x ∈ Set.pi Set.univ S, IsBestResponseOn S u i x (br x))
    (huniq : ∀ x ∈ Set.pi Set.univ S, ∀ z, IsBestResponseOn S u i x z → z = br x) :
    MonotoneOn br (Set.pi Set.univ S) :=
  fun x hx x' hx' hxx' ↦
    hgame.le_of_isBestResponseOn_of_unique hx hx' hxx' (hbr x hx) (hbr x' hx')
      (Or.inl (huniq x hx))

end TopkisMonotonicity

section TopkisTarskiExistence

variable {ι : Type*}

/-- Least constrained best response $\inf \{y \in S_i \mid y \in \mathrm{BR}_i(x)\}$ for player $i$
against profile $x$ on real strategy sets $S$. -/
@[expose] noncomputable def leastBestResponse [DecidableEq ι] (S : ι → Set ℝ)
    (u : ι → (ι → ℝ) → ℝ) (x : ι → ℝ) (i : ι) : ℝ :=
  sInf {y : ℝ | IsBestResponseOn S u i x y}

/-- Definitional equality for `leastBestResponse`. -/
theorem leastBestResponse_def [DecidableEq ι] (S : ι → Set ℝ)
    (u : ι → (ι → ℝ) → ℝ) (x : ι → ℝ) (i : ι) :
    leastBestResponse S u x i = sInf {y : ℝ | IsBestResponseOn S u i x y} :=
  rfl

/-- Greatest constrained best response $\sup \{y \in S_i \mid y \in \mathrm{BR}_i(x)\}$ for player
$i$ against profile $x$ on real strategy sets $S$. -/
@[expose] noncomputable def greatestBestResponse [DecidableEq ι] (S : ι → Set ℝ)
    (u : ι → (ι → ℝ) → ℝ) (x : ι → ℝ) (i : ι) : ℝ :=
  sSup {y : ℝ | IsBestResponseOn S u i x y}

/-- Definitional equality for `greatestBestResponse`. -/
theorem greatestBestResponse_def [DecidableEq ι] (S : ι → Set ℝ)
    (u : ι → (ι → ℝ) → ℝ) (x : ι → ℝ) (i : ι) :
    greatestBestResponse S u x i = sSup {y : ℝ | IsBestResponseOn S u i x y} :=
  rfl

private lemma continuousOn_update_Icc [DecidableEq ι] (a b : ι → ℝ) {u : ι → (ι → ℝ) → ℝ}
    (hcont : ∀ i, ContinuousOn (u i) ((Set.univ : Set ι).pi fun j ↦ Set.Icc (a j) (b j)))
    {x : ι → ℝ} (hx : x ∈ (Set.univ : Set ι).pi fun j ↦ Set.Icc (a j) (b j)) (i : ι) :
    ContinuousOn (fun y : ℝ ↦ u i (Function.update x i y)) (Set.Icc (a i) (b i)) := by
  have hupd : Continuous (fun y : ℝ ↦ Function.update x i y) := continuous_pi fun j ↦ by
    by_cases hji : j = i
    · subst hji; simp_rw [Function.update_self]; exact continuous_id'
    · simp_rw [Function.update_of_ne hji]; exact continuous_const
  refine (hcont i).comp hupd.continuousOn fun y hy j _ ↦ ?_
  by_cases hji : j = i
  · subst hji; simpa only [Function.update_self] using hy
  · simpa only [Function.update_of_ne hji] using hx j trivial

private lemma nonempty_bestResponseSet_Icc [DecidableEq ι] {a b : ι → ℝ} (hab : ∀ i, a i ≤ b i)
    {u : ι → (ι → ℝ) → ℝ}
    (hcont : ∀ i, ContinuousOn (u i) ((Set.univ : Set ι).pi fun j ↦ Set.Icc (a j) (b j)))
    {x : ι → ℝ} (hx : x ∈ (Set.univ : Set ι).pi fun j ↦ Set.Icc (a j) (b j)) (i : ι) :
    {y : ℝ | IsBestResponseOn (fun j ↦ Set.Icc (a j) (b j)) u i x y}.Nonempty := by
  obtain ⟨y₀, hy₀_mem, hy₀_max⟩ := isCompact_Icc.exists_isMaxOn
    (Set.nonempty_Icc.mpr (hab i)) (continuousOn_update_Icc a b hcont hx i)
  exact ⟨y₀, hy₀_mem, fun z hz ↦ hy₀_max hz⟩

private lemma isClosed_bestResponseSet_Icc [DecidableEq ι] {a b : ι → ℝ} (hab : ∀ i, a i ≤ b i)
    {u : ι → (ι → ℝ) → ℝ}
    (hcont : ∀ i, ContinuousOn (u i) ((Set.univ : Set ι).pi fun j ↦ Set.Icc (a j) (b j)))
    {x : ι → ℝ} (hx : x ∈ (Set.univ : Set ι).pi fun j ↦ Set.Icc (a j) (b j)) (i : ι) :
    IsClosed {y : ℝ | IsBestResponseOn (fun j ↦ Set.Icc (a j) (b j)) u i x y} := by
  obtain ⟨y₀, hy₀⟩ := nonempty_bestResponseSet_Icc hab hcont hx i
  have hy₀_br : IsBestResponseOn (fun j ↦ Set.Icc (a j) (b j)) u i x y₀ := hy₀
  have heq : {y : ℝ | IsBestResponseOn (fun j ↦ Set.Icc (a j) (b j)) u i x y} =
      Set.Icc (a i) (b i) ∩ (fun y : ℝ ↦ u i (Function.update x i y)) ⁻¹'
        Set.Ici (u i (Function.update x i y₀)) := by
    ext y
    simp only [Set.mem_ofPred_eq, isBestResponseOn_iff, Set.mem_inter_iff, Set.mem_preimage,
      Set.mem_Ici]
    exact ⟨fun ⟨hm, ho⟩ ↦ ⟨hm, ho y₀ hy₀_br.mem⟩,
      fun ⟨hm, hl⟩ ↦ ⟨hm, fun z hz ↦ (hy₀_br.le hz).trans hl⟩⟩
  rw [heq]
  exact (continuousOn_update_Icc a b hcont hx i).preimage_isClosed_of_isClosed
    isClosed_Icc isClosed_Ici

/-- On compact real boxes $[a_i, b_i]$ with jointly continuous payoffs, `leastBestResponse` is the
least element of player $i$'s constrained best-response set against $x \in \prod_j [a_j, b_j]$. -/
theorem isLeast_leastBestResponse_Icc [DecidableEq ι] {a b : ι → ℝ} (hab : ∀ i, a i ≤ b i)
    {u : ι → (ι → ℝ) → ℝ}
    (hcont : ∀ i, ContinuousOn (u i) ((Set.univ : Set ι).pi fun j ↦ Set.Icc (a j) (b j)))
    {x : ι → ℝ} (hx : x ∈ (Set.univ : Set ι).pi fun j ↦ Set.Icc (a j) (b j)) (i : ι) :
    IsLeast {y : ℝ | IsBestResponseOn (fun j ↦ Set.Icc (a j) (b j)) u i x y}
      (leastBestResponse (fun j ↦ Set.Icc (a j) (b j)) u x i) := by
  rw [leastBestResponse_def]
  refine (isClosed_bestResponseSet_Icc hab hcont hx i).isLeast_csInf
    (nonempty_bestResponseSet_Icc hab hcont hx i) ⟨a i, fun _ hy ↦ ?_⟩
  rw [Set.mem_ofPred_eq, isBestResponseOn_iff] at hy
  exact hy.1.1

/-- On compact real boxes $[a_i, b_i]$ with jointly continuous payoffs, `greatestBestResponse` is
the greatest element of player $i$'s constrained best-response set against
$x \in \prod_j [a_j, b_j]$. -/
theorem isGreatest_greatestBestResponse_Icc [DecidableEq ι] {a b : ι → ℝ} (hab : ∀ i, a i ≤ b i)
    {u : ι → (ι → ℝ) → ℝ}
    (hcont : ∀ i, ContinuousOn (u i) ((Set.univ : Set ι).pi fun j ↦ Set.Icc (a j) (b j)))
    {x : ι → ℝ} (hx : x ∈ (Set.univ : Set ι).pi fun j ↦ Set.Icc (a j) (b j)) (i : ι) :
    IsGreatest {y : ℝ | IsBestResponseOn (fun j ↦ Set.Icc (a j) (b j)) u i x y}
      (greatestBestResponse (fun j ↦ Set.Icc (a j) (b j)) u x i) := by
  rw [greatestBestResponse_def]
  refine (isClosed_bestResponseSet_Icc hab hcont hx i).isGreatest_csSup
    (nonempty_bestResponseSet_Icc hab hcont hx i) ⟨b i, fun _ hy ↦ ?_⟩
  rw [Set.mem_ofPred_eq, isBestResponseOn_iff] at hy
  exact hy.1.2

/-- Monotonicity of the least best-response selection on $\prod_j [a_j, b_j]$ in a finite-player
supermodular game. -/
theorem monotoneOn_leastBestResponse_Icc [Finite ι] [DecidableEq ι] {a b : ι → ℝ}
    (hab : ∀ i, a i ≤ b i) {u : ι → (ι → ℝ) → ℝ}
    (hgame : IsSupermodularGameOn (fun i ↦ Set.Icc (a i) (b i)) u)
    (hcont : ∀ i, ContinuousOn (u i) ((Set.univ : Set ι).pi fun j ↦ Set.Icc (a j) (b j)))
    (i : ι) :
    MonotoneOn (fun x ↦ leastBestResponse (fun j ↦ Set.Icc (a j) (b j)) u x i)
      ((Set.univ : Set ι).pi fun j ↦ Set.Icc (a j) (b j)) := by
  intro x hx x' hx' hxx'
  have hleast := isLeast_leastBestResponse_Icc hab hcont hx i
  have hleast' := isLeast_leastBestResponse_Icc hab hcont hx' i
  exact (hleast.2 ((hleast.1 : IsBestResponseOn _ u i x _).inf_mem_and_sup_mem
    hgame hx hx' hxx' hleast'.1).1).trans inf_le_right

/-- Monotonicity of the greatest best-response selection on $\prod_j [a_j, b_j]$ in a
finite-player supermodular game. -/
theorem monotoneOn_greatestBestResponse_Icc [Finite ι] [DecidableEq ι] {a b : ι → ℝ}
    (hab : ∀ i, a i ≤ b i) {u : ι → (ι → ℝ) → ℝ}
    (hgame : IsSupermodularGameOn (fun i ↦ Set.Icc (a i) (b i)) u)
    (hcont : ∀ i, ContinuousOn (u i) ((Set.univ : Set ι).pi fun j ↦ Set.Icc (a j) (b j)))
    (i : ι) :
    MonotoneOn (fun x ↦ greatestBestResponse (fun j ↦ Set.Icc (a j) (b j)) u x i)
      ((Set.univ : Set ι).pi fun j ↦ Set.Icc (a j) (b j)) := by
  intro x hx x' hx' hxx'
  have hgreat := isGreatest_greatestBestResponse_Icc hab hcont hx i
  have hgreat' := isGreatest_greatestBestResponse_Icc hab hcont hx' i
  exact le_sup_left.trans (hgreat'.2 ((hgreat.1 : IsBestResponseOn _ u i x _).inf_mem_and_sup_mem
    hgame hx hx' hxx' hgreat'.1).2)

/-- **Topkis–Tarski Existence and Extremal Equilibria Theorem**: for a finite-player supermodular
game on nonempty compact real boxes $S_i = [a_i, b_i]$ ($a_i \le b_i$) with jointly continuous
payoffs $u_i$ on $\prod_j [a_j, b_j]$, there exist a least pure Nash equilibrium $x_*$ and a
greatest pure Nash equilibrium $x^*$ satisfying $x_* \le x^*$ and $x_* \le x \le x^*$ for every
constrained pure Nash equilibrium $x$ on $S$. -/
theorem IsSupermodularGameOn.exists_least_greatest_isNashEquilibriumOn_Icc
    [Finite ι] [DecidableEq ι] {a b : ι → ℝ} (hab : ∀ i, a i ≤ b i)
    {u : ι → (ι → ℝ) → ℝ}
    (hgame : IsSupermodularGameOn (fun i ↦ Set.Icc (a i) (b i)) u)
    (hcont : ∀ i, ContinuousOn (u i) ((Set.univ : Set ι).pi fun j ↦ Set.Icc (a j) (b j))) :
    ∃ xLeast xGreatest : ι → ℝ,
      IsNashEquilibriumOn (fun i ↦ Set.Icc (a i) (b i)) u xLeast ∧
      IsNashEquilibriumOn (fun i ↦ Set.Icc (a i) (b i)) u xGreatest ∧
      xLeast ≤ xGreatest ∧
      ∀ x, IsNashEquilibriumOn (fun i ↦ Set.Icc (a i) (b i)) u x →
        xLeast ≤ x ∧ x ≤ xGreatest := by
  let S : ι → Set ℝ := fun i ↦ Set.Icc (a i) (b i)
  let _ : ∀ i, Fact (a i ≤ b i) := fun i ↦ ⟨hab i⟩
  let TInf : (∀ i, Set.Icc (a i) (b i)) →o (∀ i, Set.Icc (a i) (b i)) :=
    { toFun := fun x i ↦ ⟨leastBestResponse S u (fun j ↦ (x j : ℝ)) i,
        IsBestResponseOn.mem (S := S)
          (isLeast_leastBestResponse_Icc hab hcont (fun j _ ↦ (x j).property) i).1⟩
      monotone' := fun x x' hxx' i ↦ monotoneOn_leastBestResponse_Icc hab hgame hcont i
        (fun j _ ↦ (x j).property) (fun j _ ↦ (x' j).property) hxx' }
  let TSup : (∀ i, Set.Icc (a i) (b i)) →o (∀ i, Set.Icc (a i) (b i)) :=
    { toFun := fun x i ↦ ⟨greatestBestResponse S u (fun j ↦ (x j : ℝ)) i,
        IsBestResponseOn.mem (S := S)
          (isGreatest_greatestBestResponse_Icc hab hcont (fun j _ ↦ (x j).property) i).1⟩
      monotone' := fun x x' hxx' i ↦ monotoneOn_greatestBestResponse_Icc hab hgame hcont i
        (fun j _ ↦ (x j).property) (fun j _ ↦ (x' j).property) hxx' }
  let xLeast : ι → ℝ := fun i ↦ (TInf.lfp i : ℝ)
  let xGreatest : ι → ℝ := fun i ↦ (TSup.gfp i : ℝ)
  have hxLeast_ne : IsNashEquilibriumOn S u xLeast := by
    rw [isNashEquilibriumOn_iff_forall_isBestResponseOn]; intro i
    have hfix : (TInf TInf.lfp i : ℝ) = xLeast i :=
      congrArg Subtype.val (congrFun TInf.map_lfp i)
    rw [← hfix]
    exact (isLeast_leastBestResponse_Icc hab hcont (fun j _ ↦ (TInf.lfp j).property) i).1
  have hxGreatest_ne : IsNashEquilibriumOn S u xGreatest := by
    rw [isNashEquilibriumOn_iff_forall_isBestResponseOn]; intro i
    have hfix : (TSup TSup.gfp i : ℝ) = xGreatest i :=
      congrArg Subtype.val (congrFun TSup.map_gfp i)
    rw [← hfix]
    exact (isGreatest_greatestBestResponse_Icc hab hcont (fun j _ ↦ (TSup.gfp j).property) i).1
  have hbound : ∀ x, IsNashEquilibriumOn S u x → xLeast ≤ x ∧ x ≤ xGreatest := by
    intro x hx
    have hx_br := isNashEquilibriumOn_iff_forall_isBestResponseOn.mp hx
    let xBox : ∀ i, Set.Icc (a i) (b i) := fun i ↦ ⟨x i, hx.mem i⟩
    exact ⟨TInf.lfp_le (a := xBox) fun i ↦
        (isLeast_leastBestResponse_Icc hab hcont (fun j _ ↦ hx.mem j) i).2 (hx_br i),
      TSup.le_gfp (a := xBox) fun i ↦
        (isGreatest_greatestBestResponse_Icc hab hcont (fun j _ ↦ hx.mem j) i).2 (hx_br i)⟩
  exact ⟨xLeast, xGreatest, hxLeast_ne, hxGreatest_ne, (hbound xGreatest hxGreatest_ne).1, hbound⟩

/-- Existence of at least one pure Nash equilibrium for a finite-player supermodular game on
nonempty compact real boxes $[a_i, b_i]$ with jointly continuous payoffs. -/
theorem IsSupermodularGameOn.exists_isNashEquilibriumOn_Icc
    [Finite ι] [DecidableEq ι] {a b : ι → ℝ} (hab : ∀ i, a i ≤ b i)
    {u : ι → (ι → ℝ) → ℝ}
    (hgame : IsSupermodularGameOn (fun i ↦ Set.Icc (a i) (b i)) u)
    (hcont : ∀ i, ContinuousOn (u i) ((Set.univ : Set ι).pi fun j ↦ Set.Icc (a j) (b j))) :
    ∃ x : ι → ℝ, IsNashEquilibriumOn (fun i ↦ Set.Icc (a i) (b i)) u x := by
  obtain ⟨xLeast, _, hxLeast, _⟩ :=
    hgame.exists_least_greatest_isNashEquilibriumOn_Icc hab hcont
  exact ⟨xLeast, hxLeast⟩

end TopkisTarskiExistence

section BestResponseConvergence

variable {ι : Type*} {X : ι → Type*}

/-- Simultaneous best-response trajectory $x^{(n+1)}_i = \mathrm{br}_i(x^{(n)})$ starting from
initial profile $x_0$. -/
@[expose] def simultaneousBRSeq (br : (∀ j, X j) → (∀ j, X j)) (x₀ : ∀ j, X j) (n : ℕ) :
    ∀ j, X j :=
  Nat.iterate br n x₀

/-- Initial state of `simultaneousBRSeq`. -/
@[simp]
theorem simultaneousBRSeq_zero (br : (∀ j, X j) → (∀ j, X j)) (x₀ : ∀ j, X j) :
    simultaneousBRSeq br x₀ 0 = x₀ :=
  rfl

/-- One-step recurrence for `simultaneousBRSeq`. -/
@[simp]
theorem simultaneousBRSeq_succ (br : (∀ j, X j) → (∀ j, X j)) (x₀ : ∀ j, X j) (n : ℕ) :
    simultaneousBRSeq br x₀ (n + 1) = br (simultaneousBRSeq br x₀ n) :=
  Function.iterate_succ_apply' br n x₀

/-- One full two-player Gauss–Seidel alternating best-response sweep: player $0$ updates to
$\mathrm{br}_0(x_0, x_1)$, and then player $1$ updates to
$\mathrm{br}_1(\mathrm{br}_0(x_0, x_1), x_1)$. -/
@[expose] def alternatingBRStep {Y : Fin 2 → Type*} (br : (∀ j, Y j) → (∀ j, Y j))
    (x : ∀ j, Y j) : ∀ j, Y j :=
  let xMid := Function.update x 0 (br x 0)
  Function.update xMid 1 (br xMid 1)

/-- Definitional equality for `alternatingBRStep`. -/
theorem alternatingBRStep_def {Y : Fin 2 → Type*} (br : (∀ j, Y j) → (∀ j, Y j))
    (x : ∀ j, Y j) :
    alternatingBRStep br x =
      let xMid := Function.update x 0 (br x 0)
      Function.update xMid 1 (br xMid 1) :=
  rfl

/-- Player $0$'s coordinate after one Gauss–Seidel sweep `alternatingBRStep`. -/
@[simp]
theorem alternatingBRStep_zero {Y : Fin 2 → Type*} (br : (∀ j, Y j) → (∀ j, Y j))
    (x : ∀ j, Y j) :
    alternatingBRStep br x 0 = br x 0 := by
  simp only [alternatingBRStep_def, Function.update_of_ne (by decide : (0 : Fin 2) ≠ 1),
    Function.update_self]

/-- Player $1$'s coordinate after one Gauss–Seidel sweep `alternatingBRStep`. -/
@[simp]
theorem alternatingBRStep_one {Y : Fin 2 → Type*} (br : (∀ j, Y j) → (∀ j, Y j))
    (x : ∀ j, Y j) :
    alternatingBRStep br x 1 = br (Function.update x 0 (br x 0)) 1 := by
  simp only [alternatingBRStep_def, Function.update_self]

/-- Two-player alternating Gauss–Seidel best-response trajectory $x^{(n+1)} = G(x^{(n)})$
starting from initial profile $x_0$. -/
@[expose] def alternatingBRSeq {Y : Fin 2 → Type*} (br : (∀ j, Y j) → (∀ j, Y j))
    (x₀ : ∀ j, Y j) (n : ℕ) : ∀ j, Y j :=
  Nat.iterate (alternatingBRStep br) n x₀

/-- Initial state of `alternatingBRSeq`. -/
@[simp]
theorem alternatingBRSeq_zero {Y : Fin 2 → Type*} (br : (∀ j, Y j) → (∀ j, Y j))
    (x₀ : ∀ j, Y j) :
    alternatingBRSeq br x₀ 0 = x₀ :=
  rfl

/-- One-step recurrence for `alternatingBRSeq`. -/
@[simp]
theorem alternatingBRSeq_succ {Y : Fin 2 → Type*} (br : (∀ j, Y j) → (∀ j, Y j))
    (x₀ : ∀ j, Y j) (n : ℕ) :
    alternatingBRSeq br x₀ (n + 1) = alternatingBRStep br (alternatingBRSeq br x₀ n) :=
  Function.iterate_succ_apply' (alternatingBRStep br) n x₀

private lemma tendsto_update_seq [DecidableEq ι] {xSeq : ℕ → ι → ℝ} {xStar : ι → ℝ}
    (htendX : Filter.Tendsto xSeq Filter.atTop (𝓝 xStar)) {ySeq : ℕ → ℝ} {yStar : ℝ}
    (htendY : Filter.Tendsto ySeq Filter.atTop (𝓝 yStar)) (i : ι) :
    Filter.Tendsto (fun n ↦ Function.update (xSeq n) i (ySeq n))
      Filter.atTop (𝓝 (Function.update xStar i yStar)) := by
  rw [tendsto_pi_nhds]; intro j
  by_cases hji : j = i
  · subst hji; simp only [Function.update_self]; exact htendY
  · simp only [Function.update_of_ne hji]; exact tendsto_pi_nhds.mp htendX j

private lemma update_mem_pi [DecidableEq ι] {S : ι → Set ℝ} {x : ι → ℝ}
    (hx : x ∈ (Set.univ : Set ι).pi S) {i : ι} {y : ℝ} (hy : y ∈ S i) :
    Function.update x i y ∈ (Set.univ : Set ι).pi S := fun j _ ↦ by
  by_cases hji : j = i
  · subst hji; simpa only [Function.update_self] using hy
  · simpa only [Function.update_of_ne hji] using hx j trivial

/-- Closed-graph continuity of constrained best responses on closed strategy sets $S$: if
$x^{(n)} \to x^*$ in $\prod_j S_j$, $y^{(n)} \to y^*$, and $y^{(n)} \in \mathrm{BR}_i(x^{(n)})$
for all $n$, then $y^* \in \mathrm{BR}_i(x^*)$. -/
theorem isBestResponseOn_of_tendsto [DecidableEq ι] {S : ι → Set ℝ}
    (hclosed : ∀ j, IsClosed (S j)) {u : ι → (ι → ℝ) → ℝ} {i : ι}
    (hcont : ContinuousOn (u i) ((Set.univ : Set ι).pi S))
    {xSeq : ℕ → ι → ℝ} (hx : ∀ n, xSeq n ∈ (Set.univ : Set ι).pi S)
    {xStar : ι → ℝ} (htendX : Filter.Tendsto xSeq Filter.atTop (𝓝 xStar))
    {ySeq : ℕ → ℝ} (hy : ∀ n, IsBestResponseOn S u i (xSeq n) (ySeq n))
    {yStar : ℝ} (htendY : Filter.Tendsto ySeq Filter.atTop (𝓝 yStar)) :
    IsBestResponseOn S u i xStar yStar := by
  have hyStar_mem : yStar ∈ S i :=
    (hclosed i).mem_of_tendsto htendY (Filter.Eventually.of_forall fun n ↦ (hy n).mem)
  have hxStar_mem : xStar ∈ (Set.univ : Set ι).pi S := fun j _ ↦
    (hclosed j).mem_of_tendsto (tendsto_pi_nhds.mp htendX j)
      (Filter.Eventually.of_forall fun n ↦ hx n j trivial)
  refine ⟨hyStar_mem, fun z hz ↦ le_of_tendsto_of_tendsto'
    ((hcont.continuousWithinAt (update_mem_pi hxStar_mem hz)).tendsto.comp
      (tendsto_nhdsWithin_of_tendsto_nhds_of_eventually_within _
        (tendsto_update_seq htendX tendsto_const_nhds i)
        (Filter.Eventually.of_forall fun n ↦ update_mem_pi (hx n) hz)))
    ((hcont.continuousWithinAt (update_mem_pi hxStar_mem hyStar_mem)).tendsto.comp
      (tendsto_nhdsWithin_of_tendsto_nhds_of_eventually_within _
        (tendsto_update_seq htendX htendY i)
        (Filter.Eventually.of_forall fun n ↦ update_mem_pi (hx n) (hy n).mem)))
    fun n ↦ (hy n).le hz⟩

private lemma iterate_mem_pi_Icc {a b : ι → ℝ} {step : (ι → ℝ) → (ι → ℝ)}
    (hmem : ∀ x ∈ (Set.univ : Set ι).pi (fun j ↦ Set.Icc (a j) (b j)),
      step x ∈ (Set.univ : Set ι).pi (fun j ↦ Set.Icc (a j) (b j)))
    {x₀ : ι → ℝ} (hx₀ : x₀ ∈ (Set.univ : Set ι).pi (fun j ↦ Set.Icc (a j) (b j))) (n : ℕ) :
    Nat.iterate step n x₀ ∈ (Set.univ : Set ι).pi (fun j ↦ Set.Icc (a j) (b j)) := by
  induction n with
  | zero => exact hx₀
  | succ n ih => rw [Function.iterate_succ_apply']; exact hmem _ ih

private lemma exists_tendsto_iterate_of_monotoneOn {a b : ι → ℝ} {step : (ι → ℝ) → (ι → ℝ)}
    (hmem : ∀ x ∈ (Set.univ : Set ι).pi (fun j ↦ Set.Icc (a j) (b j)),
      step x ∈ (Set.univ : Set ι).pi (fun j ↦ Set.Icc (a j) (b j)))
    (hmono : MonotoneOn step ((Set.univ : Set ι).pi (fun j ↦ Set.Icc (a j) (b j))))
    {x₀ : ι → ℝ} (hx₀ : x₀ ∈ (Set.univ : Set ι).pi (fun j ↦ Set.Icc (a j) (b j)))
    (hinit : x₀ ≤ step x₀) :
    Monotone (fun n ↦ Nat.iterate step n x₀) ∧
      (∀ n, Nat.iterate step n x₀ ∈ (Set.univ : Set ι).pi (fun j ↦ Set.Icc (a j) (b j))) ∧
      ∃ xStar ∈ (Set.univ : Set ι).pi (fun j ↦ Set.Icc (a j) (b j)),
        Filter.Tendsto (fun n ↦ Nat.iterate step n x₀) Filter.atTop (𝓝 xStar) := by
  have hseq_mem := iterate_mem_pi_Icc hmem hx₀
  have hseq_mono : Monotone (fun n ↦ Nat.iterate step n x₀) :=
    monotone_nat_of_le_succ fun n ↦ by
      induction n with
      | zero => exact hinit
      | succ n ih =>
        simpa only [Function.iterate_succ_apply'] using hmono (hseq_mem n) (hseq_mem (n + 1)) ih
  let xStar : ι → ℝ := fun j ↦ ⨆ n, Nat.iterate step n x₀ j
  have htend : Filter.Tendsto (fun n ↦ Nat.iterate step n x₀) Filter.atTop (𝓝 xStar) :=
    tendsto_pi_nhds.mpr fun j ↦ tendsto_atTop_ciSup (fun m n hmn ↦ hseq_mono hmn j)
      ⟨b j, by rintro _ ⟨n, rfl⟩; exact (hseq_mem n j trivial).2⟩
  exact ⟨hseq_mono, hseq_mem, xStar, fun j _ ↦ isClosed_Icc.mem_of_tendsto
    (tendsto_pi_nhds.mp htend j) (Filter.Eventually.of_forall fun n ↦ hseq_mem n j trivial), htend⟩

private lemma exists_tendsto_iterate_of_antitone {a b : ι → ℝ} {step : (ι → ℝ) → (ι → ℝ)}
    (hmem : ∀ x ∈ (Set.univ : Set ι).pi (fun j ↦ Set.Icc (a j) (b j)),
      step x ∈ (Set.univ : Set ι).pi (fun j ↦ Set.Icc (a j) (b j)))
    (hmono : MonotoneOn step ((Set.univ : Set ι).pi (fun j ↦ Set.Icc (a j) (b j))))
    {x₀ : ι → ℝ} (hx₀ : x₀ ∈ (Set.univ : Set ι).pi (fun j ↦ Set.Icc (a j) (b j)))
    (hinit : step x₀ ≤ x₀) :
    Antitone (fun n ↦ Nat.iterate step n x₀) ∧
      (∀ n, Nat.iterate step n x₀ ∈ (Set.univ : Set ι).pi (fun j ↦ Set.Icc (a j) (b j))) ∧
      ∃ xStar ∈ (Set.univ : Set ι).pi (fun j ↦ Set.Icc (a j) (b j)),
        Filter.Tendsto (fun n ↦ Nat.iterate step n x₀) Filter.atTop (𝓝 xStar) := by
  have hseq_mem := iterate_mem_pi_Icc hmem hx₀
  have hseq_anti : Antitone (fun n ↦ Nat.iterate step n x₀) :=
    antitone_nat_of_succ_le fun n ↦ by
      induction n with
      | zero => exact hinit
      | succ n ih =>
        simpa only [Function.iterate_succ_apply'] using hmono (hseq_mem (n + 1)) (hseq_mem n) ih
  let xStar : ι → ℝ := fun j ↦ ⨅ n, Nat.iterate step n x₀ j
  have htend : Filter.Tendsto (fun n ↦ Nat.iterate step n x₀) Filter.atTop (𝓝 xStar) :=
    tendsto_pi_nhds.mpr fun j ↦ tendsto_atTop_ciInf (fun m n hmn ↦ hseq_anti hmn j)
      ⟨a j, by rintro _ ⟨n, rfl⟩; exact (hseq_mem n j trivial).1⟩
  exact ⟨hseq_anti, hseq_mem, xStar, fun j _ ↦ isClosed_Icc.mem_of_tendsto
    (tendsto_pi_nhds.mp htend j) (Filter.Eventually.of_forall fun n ↦ hseq_mem n j trivial), htend⟩

private lemma isNashEquilibriumOn_of_tendsto_simultaneousBR [DecidableEq ι] {a b : ι → ℝ}
    {u : ι → (ι → ℝ) → ℝ}
    (hcont : ∀ i, ContinuousOn (u i) ((Set.univ : Set ι).pi fun j ↦ Set.Icc (a j) (b j)))
    (br : (ι → ℝ) → (ι → ℝ))
    (hbr : ∀ x ∈ (Set.univ : Set ι).pi (fun j ↦ Set.Icc (a j) (b j)),
      ∀ i, IsBestResponseOn (fun j ↦ Set.Icc (a j) (b j)) u i x (br x i))
    {x₀ : ι → ℝ}
    (hseq_mem : ∀ n,
      simultaneousBRSeq br x₀ n ∈ (Set.univ : Set ι).pi (fun j ↦ Set.Icc (a j) (b j)))
    {xStar : ι → ℝ}
    (htend : Filter.Tendsto (simultaneousBRSeq br x₀) Filter.atTop (𝓝 xStar)) :
    IsNashEquilibriumOn (fun i ↦ Set.Icc (a i) (b i)) u xStar := by
  rw [isNashEquilibriumOn_iff_forall_isBestResponseOn]; intro i
  have htend_succ : Filter.Tendsto (fun n ↦ br (simultaneousBRSeq br x₀ n) i)
      Filter.atTop (𝓝 (xStar i)) := by
    simpa only [simultaneousBRSeq_succ] using
      tendsto_pi_nhds.mp ((Filter.tendsto_add_atTop_iff_nat 1).mpr htend) i
  exact isBestResponseOn_of_tendsto (fun _ ↦ isClosed_Icc) (hcont i) hseq_mem htend
    (fun n ↦ hbr _ (hseq_mem n) i) htend_succ

private lemma br_monoOn_Icc [Finite ι] [DecidableEq ι] {a b : ι → ℝ} {u : ι → (ι → ℝ) → ℝ}
    (hgame : IsSupermodularGameOn (fun i ↦ Set.Icc (a i) (b i)) u)
    (br : (ι → ℝ) → (ι → ℝ))
    (hbr : ∀ x ∈ (Set.univ : Set ι).pi (fun j ↦ Set.Icc (a j) (b j)),
      ∀ i, IsBestResponseOn (fun j ↦ Set.Icc (a j) (b j)) u i x (br x i))
    (huniq : ∀ x ∈ (Set.univ : Set ι).pi (fun j ↦ Set.Icc (a j) (b j)),
      ∀ i z, IsBestResponseOn (fun j ↦ Set.Icc (a j) (b j)) u i x z → z = br x i) :
    MonotoneOn br ((Set.univ : Set ι).pi fun i ↦ Set.Icc (a i) (b i)) := by
  intro x hx x' hx' hxx' i
  exact hgame.bestResponse_mono_of_unique i (fun z ↦ br z i)
    (fun z hz ↦ hbr z hz i) (fun z hz ↦ huniq z hz i) hx hx' hxx'

/-- **Monotone Convergence of Simultaneous Best-Response Dynamics (Bottom Corner)**: starting from
the bottom corner $a$, simultaneous best-response iteration in a finite-player supermodular game on
compact real boxes $[a_i, b_i]$ with continuous payoffs and single-valued best responses is monotone
nondecreasing and converges to a pure Nash equilibrium $x^* \in \prod_i [a_i, b_i]$. -/
theorem IsSupermodularGameOn.tendsto_simultaneousBR_of_unique
    [Finite ι] [DecidableEq ι] {a b : ι → ℝ} (hab : ∀ i, a i ≤ b i)
    {u : ι → (ι → ℝ) → ℝ}
    (hgame : IsSupermodularGameOn (fun i ↦ Set.Icc (a i) (b i)) u)
    (hcont : ∀ i, ContinuousOn (u i) ((Set.univ : Set ι).pi fun j ↦ Set.Icc (a j) (b j)))
    (br : (ι → ℝ) → (ι → ℝ))
    (hbr : ∀ x ∈ (Set.univ : Set ι).pi (fun j ↦ Set.Icc (a j) (b j)),
      ∀ i, IsBestResponseOn (fun j ↦ Set.Icc (a j) (b j)) u i x (br x i))
    (huniq : ∀ x ∈ (Set.univ : Set ι).pi (fun j ↦ Set.Icc (a j) (b j)),
      ∀ i z, IsBestResponseOn (fun j ↦ Set.Icc (a j) (b j)) u i x z → z = br x i) :
    Monotone (simultaneousBRSeq br a) ∧
      ∃ xStar ∈ (Set.univ : Set ι).pi (fun i ↦ Set.Icc (a i) (b i)),
        IsNashEquilibriumOn (fun i ↦ Set.Icc (a i) (b i)) u xStar ∧
        Filter.Tendsto (simultaneousBRSeq br a) Filter.atTop (𝓝 xStar) := by
  obtain ⟨hmono, hseq_mem, xStar, hxStar_mem, htend⟩ :=
    exists_tendsto_iterate_of_monotoneOn (fun x hx i _ ↦ (hbr x hx i).mem)
      (br_monoOn_Icc hgame br hbr huniq) (fun i _ ↦ ⟨le_rfl, hab i⟩)
      (fun i ↦ (hbr _ (fun j _ ↦ ⟨le_rfl, hab j⟩) i).mem.1)
  exact ⟨hmono, xStar, hxStar_mem,
    isNashEquilibriumOn_of_tendsto_simultaneousBR hcont br hbr hseq_mem htend, htend⟩

/-- **Monotone Convergence of Simultaneous Best-Response Dynamics (Top Corner)**: starting from
the top corner $b$, simultaneous best-response iteration in a finite-player supermodular game on
compact real boxes $[a_i, b_i]$ with continuous payoffs and single-valued best responses is antitone
nonincreasing and converges to a pure Nash equilibrium $x^* \in \prod_i [a_i, b_i]$. -/
theorem IsSupermodularGameOn.tendsto_simultaneousBR_top_of_unique
    [Finite ι] [DecidableEq ι] {a b : ι → ℝ} (hab : ∀ i, a i ≤ b i)
    {u : ι → (ι → ℝ) → ℝ}
    (hgame : IsSupermodularGameOn (fun i ↦ Set.Icc (a i) (b i)) u)
    (hcont : ∀ i, ContinuousOn (u i) ((Set.univ : Set ι).pi fun j ↦ Set.Icc (a j) (b j)))
    (br : (ι → ℝ) → (ι → ℝ))
    (hbr : ∀ x ∈ (Set.univ : Set ι).pi (fun j ↦ Set.Icc (a j) (b j)),
      ∀ i, IsBestResponseOn (fun j ↦ Set.Icc (a j) (b j)) u i x (br x i))
    (huniq : ∀ x ∈ (Set.univ : Set ι).pi (fun j ↦ Set.Icc (a j) (b j)),
      ∀ i z, IsBestResponseOn (fun j ↦ Set.Icc (a j) (b j)) u i x z → z = br x i) :
    Antitone (simultaneousBRSeq br b) ∧
      ∃ xStar ∈ (Set.univ : Set ι).pi (fun i ↦ Set.Icc (a i) (b i)),
        IsNashEquilibriumOn (fun i ↦ Set.Icc (a i) (b i)) u xStar ∧
        Filter.Tendsto (simultaneousBRSeq br b) Filter.atTop (𝓝 xStar) := by
  obtain ⟨hanti, hseq_mem, xStar, hxStar_mem, htend⟩ :=
    exists_tendsto_iterate_of_antitone (fun x hx i _ ↦ (hbr x hx i).mem)
      (br_monoOn_Icc hgame br hbr huniq) (fun i _ ↦ ⟨hab i, le_rfl⟩)
      (fun i ↦ (hbr _ (fun j _ ↦ ⟨hab j, le_rfl⟩) i).mem.2)
  exact ⟨hanti, xStar, hxStar_mem,
    isNashEquilibriumOn_of_tendsto_simultaneousBR hcont br hbr hseq_mem htend, htend⟩

private lemma fin_two_eq_zero_or_one (i : Fin 2) : i = 0 ∨ i = 1 :=
  Fin.exists_fin_two.mp ⟨i, rfl⟩

private lemma alternatingBRStep_mem_and_mono {a b : Fin 2 → ℝ} {br : (Fin 2 → ℝ) → (Fin 2 → ℝ)}
    (hbr_mem : ∀ x ∈ (Set.univ : Set (Fin 2)).pi (fun i ↦ Set.Icc (a i) (b i)),
      ∀ i, br x i ∈ Set.Icc (a i) (b i))
    (hbr_mono : MonotoneOn br ((Set.univ : Set (Fin 2)).pi (fun i ↦ Set.Icc (a i) (b i)))) :
    (∀ x ∈ (Set.univ : Set (Fin 2)).pi (fun i ↦ Set.Icc (a i) (b i)),
      alternatingBRStep br x ∈ (Set.univ : Set (Fin 2)).pi (fun i ↦ Set.Icc (a i) (b i))) ∧
      MonotoneOn (alternatingBRStep br)
        ((Set.univ : Set (Fin 2)).pi (fun i ↦ Set.Icc (a i) (b i))) := by
  have hmid : ∀ x ∈ (Set.univ : Set (Fin 2)).pi (fun i ↦ Set.Icc (a i) (b i)),
      Function.update x 0 (br x 0) ∈ (Set.univ : Set (Fin 2)).pi (fun i ↦ Set.Icc (a i) (b i)) :=
    fun x hx ↦ update_mem_pi hx (hbr_mem x hx 0)
  refine ⟨fun x hx i _ ↦ ?_, fun x hx x' hx' hxx' i ↦ ?_⟩
  · obtain rfl | rfl := fin_two_eq_zero_or_one i
    · rw [alternatingBRStep_zero]; exact hbr_mem x hx 0
    · rw [alternatingBRStep_one]; exact hbr_mem _ (hmid x hx) 1
  · have hmid_le : Function.update x 0 (br x 0) ≤ Function.update x' 0 (br x' 0) := fun j ↦ by
      obtain rfl | rfl := fin_two_eq_zero_or_one j
      · simp only [Function.update_self]; exact hbr_mono hx hx' hxx' 0
      · simp only [Function.update_of_ne (by decide : (1 : Fin 2) ≠ 0)]; exact hxx' 1
    obtain rfl | rfl := fin_two_eq_zero_or_one i
    · rw [alternatingBRStep_zero, alternatingBRStep_zero]; exact hbr_mono hx hx' hxx' 0
    · rw [alternatingBRStep_one, alternatingBRStep_one]
      exact hbr_mono (hmid x hx) (hmid x' hx') hmid_le 1

private lemma isNashEquilibriumOn_of_tendsto_alternatingBR {a b : Fin 2 → ℝ}
    {u : Fin 2 → (Fin 2 → ℝ) → ℝ}
    (hcont : ∀ i, ContinuousOn (u i) ((Set.univ : Set (Fin 2)).pi fun j ↦ Set.Icc (a j) (b j)))
    (br : (Fin 2 → ℝ) → (Fin 2 → ℝ))
    (hbr : ∀ x ∈ (Set.univ : Set (Fin 2)).pi (fun j ↦ Set.Icc (a j) (b j)),
      ∀ i, IsBestResponseOn (fun j ↦ Set.Icc (a j) (b j)) u i x (br x i))
    {x₀ : Fin 2 → ℝ}
    (hseq_mem : ∀ n,
      alternatingBRSeq br x₀ n ∈ (Set.univ : Set (Fin 2)).pi (fun j ↦ Set.Icc (a j) (b j)))
    {xStar : Fin 2 → ℝ}
    (htend : Filter.Tendsto (alternatingBRSeq br x₀) Filter.atTop (𝓝 xStar)) :
    IsNashEquilibriumOn (fun i ↦ Set.Icc (a i) (b i)) u xStar := by
  let xMidSeq : ℕ → Fin 2 → ℝ := fun n ↦
    Function.update (alternatingBRSeq br x₀ n) 0 (br (alternatingBRSeq br x₀ n) 0)
  have hxMid_mem : ∀ n,
      xMidSeq n ∈ (Set.univ : Set (Fin 2)).pi (fun j ↦ Set.Icc (a j) (b j)) :=
    fun n ↦ update_mem_pi (hseq_mem n) (hbr _ (hseq_mem n) 0).mem
  have htend_succ : Filter.Tendsto (fun n ↦ alternatingBRSeq br x₀ (n + 1))
      Filter.atTop (𝓝 xStar) :=
    (Filter.tendsto_add_atTop_iff_nat 1).mpr htend
  have htend_mid : Filter.Tendsto xMidSeq Filter.atTop (𝓝 xStar) := by
    rw [tendsto_pi_nhds]; intro j
    obtain rfl | rfl := fin_two_eq_zero_or_one j
    · simpa only [xMidSeq, Function.update_self, alternatingBRSeq_succ, alternatingBRStep_zero]
        using tendsto_pi_nhds.mp htend_succ 0
    · simpa only [xMidSeq, Function.update_of_ne (by decide : (1 : Fin 2) ≠ 0)] using
        tendsto_pi_nhds.mp htend 1
  rw [isNashEquilibriumOn_iff_forall_isBestResponseOn]; intro i
  obtain rfl | rfl := fin_two_eq_zero_or_one i
  · exact isBestResponseOn_of_tendsto (fun _ ↦ isClosed_Icc) (hcont 0) hseq_mem htend
      (fun n ↦ hbr _ (hseq_mem n) 0) (by
        simpa only [alternatingBRSeq_succ, alternatingBRStep_zero] using
          tendsto_pi_nhds.mp htend_succ 0)
  · exact isBestResponseOn_of_tendsto (fun _ ↦ isClosed_Icc) (hcont 1) hxMid_mem htend_mid
      (fun n ↦ hbr _ (hxMid_mem n) 1) (by
        simpa only [xMidSeq, alternatingBRSeq_succ, alternatingBRStep_one] using
          tendsto_pi_nhds.mp htend_succ 1)

/-- **Monotone Convergence of Two-Player Alternating Gauss–Seidel Best-Response Dynamics
(Bottom Corner)**: starting from the bottom corner $a$, alternating Gauss–Seidel best-response
iteration in a two-player supermodular game on compact real boxes $[a_i, b_i]$ with continuous
payoffs and single-valued best responses is monotone nondecreasing and converges to a pure Nash
equilibrium $x^* \in \prod_{i \in \mathrm{Fin}\, 2} [a_i, b_i]$. -/
theorem IsSupermodularGameOn.tendsto_alternatingBR_of_unique
    {a b : Fin 2 → ℝ} (hab : ∀ i, a i ≤ b i) {u : Fin 2 → (Fin 2 → ℝ) → ℝ}
    (hgame : IsSupermodularGameOn (fun i ↦ Set.Icc (a i) (b i)) u)
    (hcont : ∀ i, ContinuousOn (u i) ((Set.univ : Set (Fin 2)).pi fun j ↦ Set.Icc (a j) (b j)))
    (br : (Fin 2 → ℝ) → (Fin 2 → ℝ))
    (hbr : ∀ x ∈ (Set.univ : Set (Fin 2)).pi (fun j ↦ Set.Icc (a j) (b j)),
      ∀ i, IsBestResponseOn (fun j ↦ Set.Icc (a j) (b j)) u i x (br x i))
    (huniq : ∀ x ∈ (Set.univ : Set (Fin 2)).pi (fun j ↦ Set.Icc (a j) (b j)),
      ∀ i z, IsBestResponseOn (fun j ↦ Set.Icc (a j) (b j)) u i x z → z = br x i) :
    Monotone (alternatingBRSeq br a) ∧
      ∃ xStar ∈ (Set.univ : Set (Fin 2)).pi (fun i ↦ Set.Icc (a i) (b i)),
        IsNashEquilibriumOn (fun i ↦ Set.Icc (a i) (b i)) u xStar ∧
        Filter.Tendsto (alternatingBRSeq br a) Filter.atTop (𝓝 xStar) := by
  obtain ⟨hstep_mem, hstep_mono⟩ := alternatingBRStep_mem_and_mono
    (fun x hx i ↦ (hbr x hx i).mem) (br_monoOn_Icc hgame br hbr huniq)
  obtain ⟨hmono, hseq_mem, xStar, hxStar_mem, htend⟩ :=
    exists_tendsto_iterate_of_monotoneOn hstep_mem hstep_mono (fun i _ ↦ ⟨le_rfl, hab i⟩)
      (fun i ↦ (hstep_mem a (fun j _ ↦ ⟨le_rfl, hab j⟩) i trivial).1)
  exact ⟨hmono, xStar, hxStar_mem,
    isNashEquilibriumOn_of_tendsto_alternatingBR hcont br hbr hseq_mem htend, htend⟩

/-- **Monotone Convergence of Two-Player Alternating Gauss–Seidel Best-Response Dynamics
(Top Corner)**: starting from the top corner $b$, alternating Gauss–Seidel best-response
iteration in a two-player supermodular game on compact real boxes $[a_i, b_i]$ with continuous
payoffs and single-valued best responses is antitone nonincreasing and converges to a pure Nash
equilibrium $x^* \in \prod_{i \in \mathrm{Fin}\, 2} [a_i, b_i]$. -/
theorem IsSupermodularGameOn.tendsto_alternatingBR_top_of_unique
    {a b : Fin 2 → ℝ} (hab : ∀ i, a i ≤ b i) {u : Fin 2 → (Fin 2 → ℝ) → ℝ}
    (hgame : IsSupermodularGameOn (fun i ↦ Set.Icc (a i) (b i)) u)
    (hcont : ∀ i, ContinuousOn (u i) ((Set.univ : Set (Fin 2)).pi fun j ↦ Set.Icc (a j) (b j)))
    (br : (Fin 2 → ℝ) → (Fin 2 → ℝ))
    (hbr : ∀ x ∈ (Set.univ : Set (Fin 2)).pi (fun j ↦ Set.Icc (a j) (b j)),
      ∀ i, IsBestResponseOn (fun j ↦ Set.Icc (a j) (b j)) u i x (br x i))
    (huniq : ∀ x ∈ (Set.univ : Set (Fin 2)).pi (fun j ↦ Set.Icc (a j) (b j)),
      ∀ i z, IsBestResponseOn (fun j ↦ Set.Icc (a j) (b j)) u i x z → z = br x i) :
    Antitone (alternatingBRSeq br b) ∧
      ∃ xStar ∈ (Set.univ : Set (Fin 2)).pi (fun i ↦ Set.Icc (a i) (b i)),
        IsNashEquilibriumOn (fun i ↦ Set.Icc (a i) (b i)) u xStar ∧
        Filter.Tendsto (alternatingBRSeq br b) Filter.atTop (𝓝 xStar) := by
  obtain ⟨hstep_mem, hstep_mono⟩ := alternatingBRStep_mem_and_mono
    (fun x hx i ↦ (hbr x hx i).mem) (br_monoOn_Icc hgame br hbr huniq)
  obtain ⟨hanti, hseq_mem, xStar, hxStar_mem, htend⟩ :=
    exists_tendsto_iterate_of_antitone hstep_mem hstep_mono (fun i _ ↦ ⟨hab i, le_rfl⟩)
      (fun i ↦ (hstep_mem b (fun j _ ↦ ⟨hab j, le_rfl⟩) i trivial).2)
  exact ⟨hanti, xStar, hxStar_mem,
    isNashEquilibriumOn_of_tendsto_alternatingBR hcont br hbr hseq_mem htend, htend⟩

end BestResponseConvergence

section DampedCoordinationWitness

/-- Two-player damped quadratic coordination payoff on $[0, 1]^2$:
$u_i(x) = x_i x_{1 - i} - x_i^2 + \frac{1}{2} x_i$. -/
@[expose] noncomputable def dampedCoordinationPayoff (i : Fin 2) (x : Fin 2 → ℝ) : ℝ :=
  x i * x (1 - i) - x i ^ 2 + x i / 2

/-- Pointwise evaluation of `dampedCoordinationPayoff`. -/
@[simp, grind =]
theorem dampedCoordinationPayoff_apply (i : Fin 2) (x : Fin 2 → ℝ) :
    dampedCoordinationPayoff i x = x i * x (1 - i) - x i ^ 2 + x i / 2 :=
  rfl

/-- Unique best-response operator $\mathrm{br}_i(x) = (x_{1 - i} + \frac{1}{2}) / 2$ for
`dampedCoordinationPayoff` on $[0, 1]^2$. -/
@[expose] noncomputable def dampedCoordinationBR (x : Fin 2 → ℝ) (i : Fin 2) : ℝ :=
  (x (1 - i) + 1 / 2) / 2

/-- Pointwise evaluation of `dampedCoordinationBR`. -/
@[simp, grind =]
theorem dampedCoordinationBR_apply (x : Fin 2 → ℝ) (i : Fin 2) :
    dampedCoordinationBR x i = (x (1 - i) + 1 / 2) / 2 :=
  rfl

/-- `dampedCoordinationPayoff` defines a supermodular game on $[0, 1]^2$. -/
theorem isSupermodularGameOn_dampedCoordinationPayoff :
    IsSupermodularGameOn (fun _ : Fin 2 ↦ Set.Icc (0 : ℝ) 1) dampedCoordinationPayoff := by
  refine ⟨fun _ ↦ isSublatticeOn_Icc 0 1,
    fun i _ _ ↦ isSupermodularOn_of_linearOrder _ _, ?_⟩
  rw [Fin.forall_fin_two]; refine ⟨?_, ?_⟩ <;> rw [Fin.forall_fin_two] <;> refine ⟨?_, ?_⟩
  · intro hij; exact absurd rfl hij
  · intro _ x _ y₁ _ y₂ _ hy z₁ _ z₂ _ hz
    simp only [dampedCoordinationPayoff_apply, show (1 - 0 : Fin 2) = 1 from rfl,
      Function.update_self, Function.update_of_ne (by decide : (1 : Fin 2) ≠ 0)]
    nlinarith
  · intro _ x _ y₁ _ y₂ _ hy z₁ _ z₂ _ hz
    simp only [dampedCoordinationPayoff_apply, show (1 - 1 : Fin 2) = 0 from rfl,
      Function.update_self, Function.update_of_ne (by decide : (0 : Fin 2) ≠ 1)]
    nlinarith
  · intro hij; exact absurd rfl hij

private lemma fin_two_one_sub_ne (i : Fin 2) : 1 - i ≠ i := by fin_cases i <;> decide

/-- `dampedCoordinationBR x i` is a constrained best response on $[0, 1]$ for every profile
$x \in [0, 1]^2$. -/
theorem isBestResponseOn_dampedCoordinationBR
    {x : Fin 2 → ℝ} (hx : x ∈ (Set.univ : Set (Fin 2)).pi (fun _ : Fin 2 ↦ Set.Icc (0 : ℝ) 1))
    (i : Fin 2) :
    IsBestResponseOn (fun _ : Fin 2 ↦ Set.Icc (0 : ℝ) 1) dampedCoordinationPayoff i x
      (dampedCoordinationBR x i) := by
  have hopp : x (1 - i) ∈ Set.Icc (0 : ℝ) 1 := hx (1 - i) trivial
  refine ⟨⟨by rw [dampedCoordinationBR_apply]; linarith [hopp.1],
    by rw [dampedCoordinationBR_apply]; linarith [hopp.2]⟩, fun z _ ↦ ?_⟩
  simp only [dampedCoordinationPayoff_apply, dampedCoordinationBR_apply, Function.update_self,
    Function.update_of_ne (fin_two_one_sub_ne i)]
  nlinarith [sq_nonneg (z - (x (1 - i) + 1 / 2) / 2)]

/-- `dampedCoordinationBR x i` is the unique constrained best response on $[0, 1]$ for every
$x \in [0, 1]^2$. -/
theorem eq_dampedCoordinationBR_of_isBestResponseOn
    {x : Fin 2 → ℝ} (hx : x ∈ (Set.univ : Set (Fin 2)).pi (fun _ : Fin 2 ↦ Set.Icc (0 : ℝ) 1))
    {i : Fin 2} {z : ℝ}
    (hz : IsBestResponseOn (fun _ : Fin 2 ↦ Set.Icc (0 : ℝ) 1) dampedCoordinationPayoff i x z) :
    z = dampedCoordinationBR x i := by
  have hle := hz.le (isBestResponseOn_dampedCoordinationBR hx i).mem
  simp only [dampedCoordinationPayoff_apply, dampedCoordinationBR_apply, Function.update_self,
    Function.update_of_ne (fin_two_one_sub_ne i)] at hle ⊢
  nlinarith [sq_nonneg (z - (x (1 - i) + 1 / 2) / 2)]

/-- Simultaneous best-response iteration from `(0, 0)` in `dampedCoordinationPayoff` is monotone
and converges to a pure Nash equilibrium on $[0, 1]^2$. -/
theorem tendsto_simultaneousBR_dampedCoordinationPayoff :
    Monotone (simultaneousBRSeq dampedCoordinationBR (fun _ ↦ 0)) ∧
      ∃ xStar ∈ (Set.univ : Set (Fin 2)).pi (fun _ : Fin 2 ↦ Set.Icc (0 : ℝ) 1),
        IsNashEquilibriumOn (fun _ : Fin 2 ↦ Set.Icc (0 : ℝ) 1) dampedCoordinationPayoff xStar ∧
        Filter.Tendsto (simultaneousBRSeq dampedCoordinationBR (fun _ ↦ 0))
          Filter.atTop (𝓝 xStar) := by
  refine isSupermodularGameOn_dampedCoordinationPayoff.tendsto_simultaneousBR_of_unique
    (fun _ ↦ zero_le_one) (fun i ↦ ?_) dampedCoordinationBR
    (fun x hx i ↦ isBestResponseOn_dampedCoordinationBR hx i)
    (fun x hx _ z hz ↦ eq_dampedCoordinationBR_of_isBestResponseOn hx hz)
  change ContinuousOn (fun x : Fin 2 → ℝ ↦ x i * x (1 - i) - x i ^ 2 + x i / 2) _
  fun_prop

end DampedCoordinationWitness

end GameTheory

end
