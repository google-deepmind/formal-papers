module

public import PaperLib.Optimization.GameTheory.ReplicatorMutator.Flow
public import Mathlib.Analysis.SpecialFunctions.Log.Deriv

import Mathlib.Analysis.Calculus.Deriv.MeanValue
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Replicator–Mutator Dynamics: Kullback–Leibler Global Stability and Attracting Mutation Limits

This module develops Lyapunov stability, global asymptotic stability via Kullback–Leibler (relative
entropy) Lyapunov functions, and attracting small-mutation limits for two-player shifted zero-sum
games under continuous-time replicator–mutator dynamics:

- **Stability notions and attracting mutation limits**: `GameTheory.IsRMDLyapunovStable`,
  `GameTheory.IsRMDAsympStable`, `GameTheory.IsRMDGloballyAsympStable`,
  `GameTheory.IsLocallyAttractingMutationLimit`, and `GameTheory.IsAttractingMutationLimit`,
  together with uniqueness of globally asymptotically stable RMD equilibria and the theorem that
  every locally attracting mutation limit is a mixed-strategy Nash equilibrium
  (`GameTheory.isMixedNashEquilibrium_of_isLocallyAttractingMutationLimit`).
- **Kullback–Leibler divergence on `JointSimplexInterior A`**: `GameTheory.rmdKLDivergence`,
  nonnegativity, exact zero characterization, Pinsker-type quadratic lower bound
  `‖x - x*‖² / 2 ≤ D_KL(x* ‖ x)`, and uniform quadratic upper bounds on compact interior subsets.
- **Two-player shifted zero-sum games and global KL dissipation**:
  `GameTheory.IsTwoPlayerShiftedZeroSum`, bilinear cross-product vanishing identity, exact
  time-derivative formula along `rmdFlow` (`GameTheory.hasDerivAt_rmdKLDivergence_rmdFlow`),
  exponential KL contraction (`GameTheory.rmdKLDivergence_rmdFlow_le_exp`), global asymptotic
  stability (`GameTheory.isRMDGloballyAsympStable_of_twoPlayerShiftedZeroSum`), and uniqueness of
  the replicator–mutator equilibrium for positive mutation
  (`GameTheory.eq_of_isRMDEquilibrium_twoPlayerShiftedZeroSum`).
- **Attracting mutation limits and conservation law**: the exact ratio conservation law
  `∑ i, ∑ h, c i h * x* i h / x_M i h = 2`
  (`GameTheory.sum_ratio_eq_two_of_twoPlayerShiftedZeroSum`), uniform boundary repulsion
  `x_M i h ≥ c i h * x* i h / 2`, the main theorem that every unique interior mixed Nash
  equilibrium of a two-player shifted zero-sum game is an attracting mutation limit
  (`GameTheory.isAttractingMutationLimit_of_unique_interior_nash_twoPlayerShiftedZeroSum`), and
  concrete `Fin 2` witnesses on standard Matching Pennies and shifted asymmetric Matching Pennies.

## Main declarations

- `GameTheory.IsRMDLyapunovStable`, `GameTheory.IsRMDAsympStable`,
  `GameTheory.IsRMDGloballyAsympStable`, `GameTheory.IsLocallyAttractingMutationLimit`,
  `GameTheory.IsAttractingMutationLimit`,
  `GameTheory.isMixedNashEquilibrium_of_isLocallyAttractingMutationLimit`: RMD stability predicates,
  attracting mutation limits, and Nash equilibrium characterization.
- `GameTheory.IsTwoPlayerShiftedZeroSum`, `GameTheory.rmdKLDivergence`,
  `GameTheory.rmdKLDivergence_nonneg`, `GameTheory.norm_sub_sq_le_two_mul_rmdKLDivergence`:
  two-player shifted zero-sum games and relative entropy estimates.
- `GameTheory.hasDerivAt_rmdKLDivergence_rmdFlow`,
  `GameTheory.rmdKLDivergence_rmdFlow_le_exp`,
  `GameTheory.isRMDGloballyAsympStable_of_twoPlayerShiftedZeroSum`,
  `GameTheory.eq_of_isRMDEquilibrium_twoPlayerShiftedZeroSum`: global KL Lyapunov decay, global
  asymptotic stability, and RMD equilibrium uniqueness.
- `GameTheory.sum_ratio_eq_two_of_twoPlayerShiftedZeroSum`,
  `GameTheory.isAttractingMutationLimit_of_unique_interior_nash_twoPlayerShiftedZeroSum`,
  `GameTheory.asymmetricMatchingPenniesPayoff`: conservation law, attracting mutation limit theorem
  for unique interior Nash equilibria, and concrete `Fin 2` positive/negative witnesses.

## References

* Johann Bauer, Sheldon West, Eduardo Alonso, Mark Broom, *Mutation-Bias Learning in Games*,
  arXiv:2405.18190 (2024) (source licensed under CC BY 4.0).
-/

@[expose] public section

open Filter Metric Set Topology
open scoped NNReal

namespace GameTheory

/-! ### 1. Stability notions and attracting mutation limits -/

section RMDStability

/-- A state $x^* \in \mathrm{JointSimplex}\,A$ is **Lyapunov stable** for `rmdFlow M c f hf` if
it is a replicator–mutator equilibrium and every neighborhood of $x^*$ traps forward trajectories
starting sufficiently close to $x^*$ inside `JointSimplex A`. -/
def IsRMDLyapunovStable {ι : Type*} [Fintype ι] {A : ι → Type*} [∀ i, Fintype (A i)]
    [∀ i, Nonempty (A i)] (M : ι → ℝ) (c : ∀ i, A i → ℝ)
    (f : (∀ i, A i → ℝ) → ∀ i, A i → ℝ)
    (hf : ∃ L : ℝ≥0, LipschitzOnWith L f (JointSimplex A))
    (xstar : ∀ i, A i → ℝ) : Prop :=
  IsRMDEquilibrium M c f xstar ∧
    ∀ ε > 0, ∃ δ > 0, ∀ x ∈ JointSimplex A, ‖x - xstar‖ < δ →
      ∀ t ≥ 0, ‖rmdFlow M c f hf t x - xstar‖ < ε

/-- Definitional equality for `IsRMDLyapunovStable`. -/
theorem isRMDLyapunovStable_def {ι : Type*} [Fintype ι] {A : ι → Type*} [∀ i, Fintype (A i)]
    [∀ i, Nonempty (A i)] (M : ι → ℝ) (c : ∀ i, A i → ℝ)
    (f : (∀ i, A i → ℝ) → ∀ i, A i → ℝ)
    (hf : ∃ L : ℝ≥0, LipschitzOnWith L f (JointSimplex A))
    (xstar : ∀ i, A i → ℝ) :
    IsRMDLyapunovStable M c f hf xstar =
      (IsRMDEquilibrium M c f xstar ∧
        ∀ ε > 0, ∃ δ > 0, ∀ x ∈ JointSimplex A, ‖x - xstar‖ < δ →
          ∀ t ≥ 0, ‖rmdFlow M c f hf t x - xstar‖ < ε) :=
  rfl

/-- Logical characterization of `IsRMDLyapunovStable`. -/
@[grind =]
theorem isRMDLyapunovStable_iff {ι : Type*} [Fintype ι] {A : ι → Type*} [∀ i, Fintype (A i)]
    [∀ i, Nonempty (A i)] {M : ι → ℝ} {c : ∀ i, A i → ℝ}
    {f : (∀ i, A i → ℝ) → ∀ i, A i → ℝ}
    {hf : ∃ L : ℝ≥0, LipschitzOnWith L f (JointSimplex A)}
    {xstar : ∀ i, A i → ℝ} :
    IsRMDLyapunovStable M c f hf xstar ↔
      IsRMDEquilibrium M c f xstar ∧
        ∀ ε > 0, ∃ δ > 0, ∀ x ∈ JointSimplex A, ‖x - xstar‖ < δ →
          ∀ t ≥ 0, ‖rmdFlow M c f hf t x - xstar‖ < ε :=
  Iff.rfl

/-- A state $x^* \in \mathrm{JointSimplex}\,A$ is **locally asymptotically stable** for
`rmdFlow M c f hf` if it is Lyapunov stable and attracts all trajectories starting in some
relative ball inside `JointSimplex A`. -/
def IsRMDAsympStable {ι : Type*} [Fintype ι] {A : ι → Type*} [∀ i, Fintype (A i)]
    [∀ i, Nonempty (A i)] (M : ι → ℝ) (c : ∀ i, A i → ℝ)
    (f : (∀ i, A i → ℝ) → ∀ i, A i → ℝ)
    (hf : ∃ L : ℝ≥0, LipschitzOnWith L f (JointSimplex A))
    (xstar : ∀ i, A i → ℝ) : Prop :=
  IsRMDLyapunovStable M c f hf xstar ∧
    ∃ δ₀ > 0, ∀ x ∈ JointSimplex A, ‖x - xstar‖ < δ₀ →
      Tendsto (fun t ↦ rmdFlow M c f hf t x) atTop (𝓝 xstar)

/-- Definitional equality for `IsRMDAsympStable`. -/
theorem isRMDAsympStable_def {ι : Type*} [Fintype ι] {A : ι → Type*} [∀ i, Fintype (A i)]
    [∀ i, Nonempty (A i)] (M : ι → ℝ) (c : ∀ i, A i → ℝ)
    (f : (∀ i, A i → ℝ) → ∀ i, A i → ℝ)
    (hf : ∃ L : ℝ≥0, LipschitzOnWith L f (JointSimplex A))
    (xstar : ∀ i, A i → ℝ) :
    IsRMDAsympStable M c f hf xstar =
      (IsRMDLyapunovStable M c f hf xstar ∧
        ∃ δ₀ > 0, ∀ x ∈ JointSimplex A, ‖x - xstar‖ < δ₀ →
          Tendsto (fun t ↦ rmdFlow M c f hf t x) atTop (𝓝 xstar)) :=
  rfl

/-- Logical characterization of `IsRMDAsympStable`. -/
@[grind =]
theorem isRMDAsympStable_iff {ι : Type*} [Fintype ι] {A : ι → Type*} [∀ i, Fintype (A i)]
    [∀ i, Nonempty (A i)] {M : ι → ℝ} {c : ∀ i, A i → ℝ}
    {f : (∀ i, A i → ℝ) → ∀ i, A i → ℝ}
    {hf : ∃ L : ℝ≥0, LipschitzOnWith L f (JointSimplex A)}
    {xstar : ∀ i, A i → ℝ} :
    IsRMDAsympStable M c f hf xstar ↔
      IsRMDLyapunovStable M c f hf xstar ∧
        ∃ δ₀ > 0, ∀ x ∈ JointSimplex A, ‖x - xstar‖ < δ₀ →
          Tendsto (fun t ↦ rmdFlow M c f hf t x) atTop (𝓝 xstar) :=
  Iff.rfl

/-- A state $x^* \in \mathrm{JointSimplex}\,A$ is **globally asymptotically stable** on
`JointSimplex A` for `rmdFlow M c f hf` if it is Lyapunov stable and attracts every trajectory
starting in `JointSimplex A`. -/
def IsRMDGloballyAsympStable {ι : Type*} [Fintype ι] {A : ι → Type*} [∀ i, Fintype (A i)]
    [∀ i, Nonempty (A i)] (M : ι → ℝ) (c : ∀ i, A i → ℝ)
    (f : (∀ i, A i → ℝ) → ∀ i, A i → ℝ)
    (hf : ∃ L : ℝ≥0, LipschitzOnWith L f (JointSimplex A))
    (xstar : ∀ i, A i → ℝ) : Prop :=
  IsRMDLyapunovStable M c f hf xstar ∧
    ∀ x ∈ JointSimplex A, Tendsto (fun t ↦ rmdFlow M c f hf t x) atTop (𝓝 xstar)

/-- Definitional equality for `IsRMDGloballyAsympStable`. -/
theorem isRMDGloballyAsympStable_def {ι : Type*} [Fintype ι] {A : ι → Type*}
    [∀ i, Fintype (A i)] [∀ i, Nonempty (A i)] (M : ι → ℝ) (c : ∀ i, A i → ℝ)
    (f : (∀ i, A i → ℝ) → ∀ i, A i → ℝ)
    (hf : ∃ L : ℝ≥0, LipschitzOnWith L f (JointSimplex A))
    (xstar : ∀ i, A i → ℝ) :
    IsRMDGloballyAsympStable M c f hf xstar =
      (IsRMDLyapunovStable M c f hf xstar ∧
        ∀ x ∈ JointSimplex A, Tendsto (fun t ↦ rmdFlow M c f hf t x) atTop (𝓝 xstar)) :=
  rfl

/-- Logical characterization of `IsRMDGloballyAsympStable`. -/
@[grind =]
theorem isRMDGloballyAsympStable_iff {ι : Type*} [Fintype ι] {A : ι → Type*}
    [∀ i, Fintype (A i)] [∀ i, Nonempty (A i)] {M : ι → ℝ} {c : ∀ i, A i → ℝ}
    {f : (∀ i, A i → ℝ) → ∀ i, A i → ℝ}
    {hf : ∃ L : ℝ≥0, LipschitzOnWith L f (JointSimplex A)}
    {xstar : ∀ i, A i → ℝ} :
    IsRMDGloballyAsympStable M c f hf xstar ↔
      IsRMDLyapunovStable M c f hf xstar ∧
        ∀ x ∈ JointSimplex A, Tendsto (fun t ↦ rmdFlow M c f hf t x) atTop (𝓝 xstar) :=
  Iff.rfl

/-- Global asymptotic stability on `JointSimplex A` implies local asymptotic stability. -/
theorem IsRMDGloballyAsympStable.isRMDAsympStable {ι : Type*} [Fintype ι] {A : ι → Type*}
    [∀ i, Fintype (A i)] [∀ i, Nonempty (A i)] {M : ι → ℝ} {c : ∀ i, A i → ℝ}
    {f : (∀ i, A i → ℝ) → ∀ i, A i → ℝ}
    {hf : ∃ L : ℝ≥0, LipschitzOnWith L f (JointSimplex A)} {xstar : ∀ i, A i → ℝ}
    (h : IsRMDGloballyAsympStable M c f hf xstar) :
    IsRMDAsympStable M c f hf xstar :=
  ⟨h.1, 1, one_pos, fun x hx _ ↦ h.2 x hx⟩

/-- Every replicator–mutator equilibrium is a fixed point of `rmdFlow` for all
$t \in \mathbb{R}$. -/
@[simp]
theorem rmdFlow_eq_self_of_isRMDEquilibrium {ι : Type*} [Fintype ι] {A : ι → Type*}
    [∀ i, Fintype (A i)] [∀ i, Nonempty (A i)] {M : ι → ℝ} {c : ∀ i, A i → ℝ}
    {f : (∀ i, A i → ℝ) → ∀ i, A i → ℝ}
    (hf : ∃ L : ℝ≥0, LipschitzOnWith L f (JointSimplex A)) {y : ∀ i, A i → ℝ}
    (hy : IsRMDEquilibrium M c f y) (t : ℝ) :
    rmdFlow M c f hf t y = y := by
  have hconst : IsIntegralCurveOn (fun _ : ℝ ↦ y) (fun _ z ↦ rmdField M c f z) (Set.uIcc 0 t) :=
    fun τ _ ↦ by simpa only [hy.rmdField_eq_zero] using hasDerivWithinAt_const τ (Set.uIcc 0 t) y
  exact (eq_rmdFlow_of_mem_jointSimplex M c f hf hconst Set.Subset.rfl
    fun _ _ ↦ hy.mem_jointSimplex).symm

/-- A globally asymptotically stable replicator–mutator equilibrium is the unique equilibrium in
`JointSimplex A`. -/
theorem IsRMDGloballyAsympStable.eq_of_isRMDEquilibrium {ι : Type*} [Fintype ι] {A : ι → Type*}
    [∀ i, Fintype (A i)] [∀ i, Nonempty (A i)] {M : ι → ℝ} {c : ∀ i, A i → ℝ}
    {f : (∀ i, A i → ℝ) → ∀ i, A i → ℝ}
    {hf : ∃ L : ℝ≥0, LipschitzOnWith L f (JointSimplex A)} {xstar y : ∀ i, A i → ℝ}
    (hgas : IsRMDGloballyAsympStable M c f hf xstar) (hy : IsRMDEquilibrium M c f y) :
    y = xstar := by
  have hconst : Tendsto (fun t ↦ rmdFlow M c f hf t y) atTop (𝓝 y) := by
    simpa only [rmdFlow_eq_self_of_isRMDEquilibrium hf hy] using tendsto_const_nhds
  exact tendsto_nhds_unique hconst (hgas.2 y hy.mem_jointSimplex)

/-- A state $x^* \in \mathrm{JointSimplex}\,A$ is a **locally attracting mutation limit** of the
game `u` if for every interior mutation target $c \in \mathrm{JointSimplexInterior}\,A$ and every
$\varepsilon > 0$, there exists $M_0 > 0$ such that for all $M \in (0, M_0)$, the perturbed
replicator–mutator dynamics with uniform mutation rate $M$ admits a locally asymptotically stable
equilibrium $x_M$ within distance $\varepsilon$ of $x^*$. -/
def IsLocallyAttractingMutationLimit {ι : Type*} [Fintype ι] {A : ι → Type*}
    [∀ i, Fintype (A i)] [∀ i, Nonempty (A i)] (u : ι → (∀ j, A j) → ℝ)
    (xstar : ∀ i, A i → ℝ) : Prop :=
  xstar ∈ JointSimplex A ∧
    ∀ c ∈ JointSimplexInterior A, ∀ ε > 0, ∃ M₀ > 0, ∀ M : ℝ, 0 < M → M < M₀ →
      ∃ xM, ∃ hfc,
        IsRMDEquilibrium (fun _ ↦ M) c (expectedPayoffFitness u) xM ∧
          ‖xM - xstar‖ < ε ∧
          IsRMDAsympStable (fun _ ↦ M) c (expectedPayoffFitness u) hfc xM

/-- Definitional equality for `IsLocallyAttractingMutationLimit`. -/
theorem isLocallyAttractingMutationLimit_def {ι : Type*} [Fintype ι] {A : ι → Type*}
    [∀ i, Fintype (A i)] [∀ i, Nonempty (A i)] (u : ι → (∀ j, A j) → ℝ)
    (xstar : ∀ i, A i → ℝ) :
    IsLocallyAttractingMutationLimit u xstar =
      (xstar ∈ JointSimplex A ∧
        ∀ c ∈ JointSimplexInterior A, ∀ ε > 0, ∃ M₀ > 0, ∀ M : ℝ, 0 < M → M < M₀ →
          ∃ xM, ∃ hfc,
            IsRMDEquilibrium (fun _ ↦ M) c (expectedPayoffFitness u) xM ∧
              ‖xM - xstar‖ < ε ∧
              IsRMDAsympStable (fun _ ↦ M) c (expectedPayoffFitness u) hfc xM) :=
  rfl

/-- A state $x^* \in \mathrm{JointSimplex}\,A$ is a **(globally) attracting mutation limit** of
the game `u` if for every interior mutation target $c \in \mathrm{JointSimplexInterior}\,A$ and
every $\varepsilon > 0$, there exists $M_0 > 0$ such that for all $M \in (0, M_0)$, the perturbed
replicator–mutator dynamics admits a globally asymptotically stable equilibrium $x_M$ within
distance $\varepsilon$ of $x^*$. -/
def IsAttractingMutationLimit {ι : Type*} [Fintype ι] {A : ι → Type*}
    [∀ i, Fintype (A i)] [∀ i, Nonempty (A i)] (u : ι → (∀ j, A j) → ℝ)
    (xstar : ∀ i, A i → ℝ) : Prop :=
  xstar ∈ JointSimplex A ∧
    ∀ c ∈ JointSimplexInterior A, ∀ ε > 0, ∃ M₀ > 0, ∀ M : ℝ, 0 < M → M < M₀ →
      ∃ xM, ∃ hfc,
        IsRMDEquilibrium (fun _ ↦ M) c (expectedPayoffFitness u) xM ∧
          ‖xM - xstar‖ < ε ∧
          IsRMDGloballyAsympStable (fun _ ↦ M) c (expectedPayoffFitness u) hfc xM

/-- Definitional equality for `IsAttractingMutationLimit`. -/
theorem isAttractingMutationLimit_def {ι : Type*} [Fintype ι] {A : ι → Type*}
    [∀ i, Fintype (A i)] [∀ i, Nonempty (A i)] (u : ι → (∀ j, A j) → ℝ)
    (xstar : ∀ i, A i → ℝ) :
    IsAttractingMutationLimit u xstar =
      (xstar ∈ JointSimplex A ∧
        ∀ c ∈ JointSimplexInterior A, ∀ ε > 0, ∃ M₀ > 0, ∀ M : ℝ, 0 < M → M < M₀ →
          ∃ xM, ∃ hfc,
            IsRMDEquilibrium (fun _ ↦ M) c (expectedPayoffFitness u) xM ∧
              ‖xM - xstar‖ < ε ∧
              IsRMDGloballyAsympStable (fun _ ↦ M) c (expectedPayoffFitness u) hfc xM) :=
  rfl

/-- Every globally attracting mutation limit is a locally attracting mutation limit. -/
theorem IsAttractingMutationLimit.isLocallyAttractingMutationLimit {ι : Type*} [Fintype ι]
    {A : ι → Type*} [∀ i, Fintype (A i)] [∀ i, Nonempty (A i)]
    {u : ι → (∀ j, A j) → ℝ} {xstar : ∀ i, A i → ℝ}
    (h : IsAttractingMutationLimit u xstar) :
    IsLocallyAttractingMutationLimit u xstar := by
  refine ⟨h.1, fun c hc ε hε ↦ ?_⟩
  obtain ⟨M₀, hM₀, hprop⟩ := h.2 c hc ε hε
  refine ⟨M₀, hM₀, fun M hM0 hMM₀ ↦ ?_⟩
  obtain ⟨xM, hfc, heq, hdist, hgas⟩ := hprop M hM0 hMM₀
  exact ⟨xM, hfc, heq, hdist, hgas.isRMDAsympStable⟩

private lemma continuous_sum_univ {α ι : Type*} [TopologicalSpace α] [Fintype ι]
    (f : ι → α → ℝ) (hf : ∀ i, Continuous (f i)) : Continuous (fun x ↦ ∑ i : ι, f i x) := by
  classical
  have hs : ∀ s : Finset ι, Continuous (fun x ↦ ∑ i ∈ s, f i x) := fun s ↦ by
    induction s using Finset.induction_on with
    | empty => simpa only [Finset.sum_empty] using continuous_const
    | insert a s ha ih =>
      have hadd : (fun x ↦ ∑ j ∈ insert a s, f j x) =
          (fun x ↦ f a x) + (fun x ↦ ∑ j ∈ s, f j x) :=
        funext fun x ↦ Finset.sum_insert ha
      rw [hadd]
      exact (hf a).add ih
  exact hs Finset.univ

/-- Continuity of the coordinatewise fitness advantage
$x \mapsto f^u_i(x)(h) - \sum_k x_i(k) f^u_i(x)(k)$. -/
private lemma continuous_expectedPayoffDiff {ι : Type*} [Fintype ι] {A : ι → Type*}
    [∀ i, Fintype (A i)] (u : ι → (∀ j, A j) → ℝ) (i : ι) (h : A i) :
    Continuous (fun x : ∀ j, A j → ℝ ↦
      expectedPayoffFitness u x i h - ∑ k, x i k * expectedPayoffFitness u x i k) :=
  ((continuous_apply h).comp ((continuous_apply i).comp (continuous_expectedPayoffFitness u))).sub
    (continuous_sum_univ _ fun k ↦ ((continuous_apply k).comp (continuous_apply i)).mul
      ((continuous_apply k).comp ((continuous_apply i).comp (continuous_expectedPayoffFitness u))))

/-- Every locally attracting mutation limit `ofStdSimplex σ` is a mixed-strategy Nash equilibrium
of `u`. -/
theorem isMixedNashEquilibrium_of_isLocallyAttractingMutationLimit {ι : Type*} [Fintype ι]
    [DecidableEq ι] {A : ι → Type*} [∀ i, Fintype (A i)] [∀ i, Nonempty (A i)]
    {u : ι → (∀ j, A j) → ℝ} {σ : ∀ i, Convexity.StdSimplex ℝ (A i)}
    (hlim : IsLocallyAttractingMutationLimit u (ofStdSimplex σ)) :
    IsMixedNashEquilibrium u σ := by
  rw [isMixedNashEquilibrium_iff_pure]
  intro i h
  by_contra hlt
  push Not at hlt
  let diff : (∀ j, A j → ℝ) → ℝ := fun x ↦
    expectedPayoffFitness u x i h - ∑ k, x i k * expectedPayoffFitness u x i k
  have hsum_eq : ∑ k, ofStdSimplex σ i k * expectedPayoffFitness u (ofStdSimplex σ) i k =
      mixedPayoff u i σ := by
    rw [sum_self_mul_expectedPayoffFitness_eq, mixedPayoff_eq_multilinearPayoff]
    rfl
  let δ : ℝ := diff (ofStdSimplex σ)
  have hδ_pos : 0 < δ := by
    dsimp only [δ, diff]
    rw [expectedPayoffFitness_ofStdSimplex, hsum_eq]
    linarith
  obtain ⟨ε, hε_pos, hε⟩ := Metric.continuousAt_iff.mp
    ((continuous_expectedPayoffDiff u i h).continuousAt (x := ofStdSimplex σ))
    (δ / 2) (half_pos hδ_pos)
  obtain ⟨M₀, hM₀, hprop⟩ :=
    hlim.2 (uniformJointSimplex A) (uniformJointSimplex_mem_interior A) ε hε_pos
  let M : ℝ := min (M₀ / 2) (δ / 4)
  have hM_pos : 0 < M := lt_min (half_pos hM₀) (by positivity)
  obtain ⟨xM, _, hEq, hdist, _⟩ :=
    hprop M hM_pos (lt_of_le_of_lt (min_le_left _ _) (half_lt_self hM₀))
  have hxM_int := hEq.mem_jointSimplexInterior (fun _ ↦ hM_pos) (uniformJointSimplex_mem_interior A)
  have hxM_diff_gt : δ / 2 < diff xM := by
    have hd0 : dist (diff xM) (diff (ofStdSimplex σ)) < δ / 2 :=
      hε (by simpa only [dist_eq_norm] using hdist)
    have hd := (abs_sub_lt_iff.mp (by simpa only [Real.dist_eq] using hd0)).2
    change diff (ofStdSimplex σ) - diff xM < δ / 2 at hd
    dsimp only [δ] at hd ⊢
    linarith
  have hzero := hEq.rmdField_apply_eq_zero i h
  simp only [rmdField_apply] at hzero
  have hxM_pos : 0 < xM i h := JointSimplexInterior.pos hxM_int i h
  have hc_pos : 0 < uniformJointSimplex A i h :=
    JointSimplexInterior.pos (uniformJointSimplex_mem_interior A) i h
  have hdiff_lt_M : diff xM < M := by
    have hprod : xM i h * (diff xM - M) < 0 := by
      have heq : xM i h * (diff xM - M) = -(M * uniformJointSimplex A i h) := by
        dsimp only [diff]
        linarith
      rw [heq, neg_lt_zero]
      exact mul_pos hM_pos hc_pos
    linarith [((mul_neg_iff.mp hprod).resolve_right fun ⟨h1, _⟩ ↦ lt_asymm hxM_pos h1).2]
  have hM_le : M ≤ δ / 4 := min_le_right _ _
  linarith

end RMDStability

/-! ### 2. Two-player shifted zero-sum games and KL divergence bounds -/

section ShiftedZeroSumAndKL

/-- A two-player game `u : Fin 2 → (∀ j, A j) → ℝ` is **shifted zero-sum** if there exist
opponent-only shift functions $g_0 : A_1 \to \mathbb{R}$ and $g_1 : A_0 \to \mathbb{R}$ such
that $u_0(a_0, a_1) + u_1(a_0, a_1) = g_0(a_1) + g_1(a_0)$ for every pure profile $a$. -/
def IsTwoPlayerShiftedZeroSum {A : Fin 2 → Type*} (u : Fin 2 → (∀ j, A j) → ℝ) : Prop :=
  ∃ (g₀ : A 1 → ℝ) (g₁ : A 0 → ℝ),
    ∀ a : ∀ j, A j, u 0 a + u 1 a = g₀ (a 1) + g₁ (a 0)

/-- Definitional equality for `IsTwoPlayerShiftedZeroSum`. -/
theorem isTwoPlayerShiftedZeroSum_def {A : Fin 2 → Type*} (u : Fin 2 → (∀ j, A j) → ℝ) :
    IsTwoPlayerShiftedZeroSum u =
      (∃ (g₀ : A 1 → ℝ) (g₁ : A 0 → ℝ),
        ∀ a : ∀ j, A j, u 0 a + u 1 a = g₀ (a 1) + g₁ (a 0)) :=
  rfl

/-- Logical characterization of `IsTwoPlayerShiftedZeroSum`. -/
@[grind =]
theorem isTwoPlayerShiftedZeroSum_iff {A : Fin 2 → Type*} {u : Fin 2 → (∀ j, A j) → ℝ} :
    IsTwoPlayerShiftedZeroSum u ↔
      ∃ (g₀ : A 1 → ℝ) (g₁ : A 0 → ℝ),
        ∀ a : ∀ j, A j, u 0 a + u 1 a = g₀ (a 1) + g₁ (a 0) :=
  Iff.rfl

/-- Every literal zero-sum two-player game ($u_0 + u_1 = 0$) is shifted zero-sum. -/
theorem isTwoPlayerShiftedZeroSum_of_add_eq_zero {A : Fin 2 → Type*} {u : Fin 2 → (∀ j, A j) → ℝ}
    (h0 : ∀ a, u 0 a + u 1 a = 0) :
    IsTwoPlayerShiftedZeroSum u :=
  ⟨0, 0, fun a ↦ by simpa only [Pi.zero_apply, add_zero] using h0 a⟩

/-- Total Kullback–Leibler divergence (relative entropy) between two joint distributions
$x^*, x \in \prod_i \mathbb{R}^{A_i}$:
$$D_{\mathrm{KL}}(x^* \Vert x) = \sum_{i \in \iota} \sum_{h \in A_i}
  x^*_i(h) \log\Bigl(\frac{x^*_i(h)}{x_i(h)}\Bigr).$$ -/
noncomputable def rmdKLDivergence {ι : Type*} [Fintype ι] {A : ι → Type*} [∀ i, Fintype (A i)]
    (xstar x : ∀ i, A i → ℝ) : ℝ :=
  ∑ i, ∑ h, xstar i h * Real.log (xstar i h / x i h)

/-- Definitional equality for `rmdKLDivergence`. -/
theorem rmdKLDivergence_def {ι : Type*} [Fintype ι] {A : ι → Type*} [∀ i, Fintype (A i)]
    (xstar x : ∀ i, A i → ℝ) :
    rmdKLDivergence xstar x = ∑ i, ∑ h, xstar i h * Real.log (xstar i h / x i h) :=
  rfl

/-- `rmdKLDivergence xstar xstar = 0` for any `xstar`. -/
@[simp]
theorem rmdKLDivergence_self {ι : Type*} [Fintype ι] {A : ι → Type*} [∀ i, Fintype (A i)]
    (xstar : ∀ i, A i → ℝ) :
    rmdKLDivergence xstar xstar = 0 := by
  simp [rmdKLDivergence]

private lemma sub_one_sub_log_nonneg {u : ℝ} (hu : 0 < u) : 0 ≤ u - 1 - Real.log u := by
  linarith [Real.log_le_sub_one_of_pos hu]

private lemma sub_one_sub_log_eq_zero_iff {u : ℝ} (hu : 0 < u) :
    u - 1 - Real.log u = 0 ↔ u = 1 :=
  ⟨fun heq ↦ by by_contra hne; linarith [Real.log_lt_sub_one_of_pos hu hne],
    fun h ↦ by simp [h]⟩

/-- Quadratic lower bound on scalar relative entropy: $(u - 1)^2 / (2R) \le u - 1 - \log u$ for
$0 < u \le R$ with $1 \le R$. -/
private lemma sub_one_sq_div_le_sub_one_sub_log {u R : ℝ} (hu : 0 < u) (huR : u ≤ R)
    (hR : 1 ≤ R) :
    (u - 1) ^ 2 / (2 * R) ≤ u - 1 - Real.log u := by
  let φ : ℝ → ℝ := fun t ↦ t - 1 - Real.log t - (t - 1) ^ 2 / (2 * R)
  have hR_pos : 0 < R := lt_of_lt_of_le zero_lt_one hR
  have hderiv : ∀ t : ℝ, 0 < t → HasDerivAt φ ((t - 1) * (R - t) / (t * R)) t := by
    intro t ht
    have h1 : HasDerivAt (fun s : ℝ ↦ s - 1) 1 t := (hasDerivAt_id' t).sub_const 1
    have hsq : HasDerivAt (fun s : ℝ ↦ (s - 1) ^ 2 / (2 * R)) ((t - 1) / R) t := by
      have h2 := (h1.pow 2).div_const (2 * R)
      convert h2 using 1
      field_simp [hR_pos.ne']
      norm_num; ring
    convert (h1.sub (Real.hasDerivAt_log ht.ne')).sub hsq using 1
    field_simp [ht.ne', hR_pos.ne']
  have hφ1 : φ 1 = 0 := by simp [φ]
  rcases le_or_gt u 1 with hu1 | h1u
  · have hanti : AntitoneOn φ (Set.Icc u 1) := by
      refine antitoneOn_of_hasDerivWithinAt_nonpos (convex_Icc u 1)
        (fun t ht ↦ (hderiv t (lt_of_lt_of_le hu ht.1)).continuousAt.continuousWithinAt)
        (fun t ht ↦ by
          rw [interior_Icc] at ht; exact (hderiv t (lt_trans hu ht.1)).hasDerivWithinAt)
        fun t ht ↦ ?_
      rw [interior_Icc] at ht
      exact div_nonpos_of_nonpos_of_nonneg
        (mul_nonpos_of_nonpos_of_nonneg (sub_nonpos.mpr ht.2.le)
          (sub_nonneg.mpr (ht.2.le.trans hR)))
        (mul_pos (lt_trans hu ht.1) hR_pos).le
    have hge := hanti (Set.left_mem_Icc.mpr hu1) (Set.right_mem_Icc.mpr hu1) hu1
    dsimp only [φ] at hφ1 hge
    linarith
  · have hmono : MonotoneOn φ (Set.Icc 1 u) := by
      refine monotoneOn_of_hasDerivWithinAt_nonneg (convex_Icc 1 u)
        (fun t ht ↦ (hderiv t (lt_of_lt_of_le zero_lt_one ht.1)).continuousAt.continuousWithinAt)
        (fun t ht ↦ by
          rw [interior_Icc] at ht; exact (hderiv t (lt_trans zero_lt_one ht.1)).hasDerivWithinAt)
        fun t ht ↦ ?_
      rw [interior_Icc] at ht
      exact div_nonneg
        (mul_nonneg (sub_nonneg.mpr ht.1.le) (sub_nonneg.mpr (ht.2.le.trans huR)))
        (mul_pos (lt_trans zero_lt_one ht.1) hR_pos).le
    have hge := hmono (Set.left_mem_Icc.mpr h1u.le) (Set.right_mem_Icc.mpr h1u.le) h1u.le
    dsimp only [φ] at hφ1 hge
    linarith

private lemma sum_sub_eq_zero_of_interior {ι : Type*} {A : ι → Type*} [∀ i, Fintype (A i)]
    {xstar x : ∀ i, A i → ℝ} (hxstar : xstar ∈ JointSimplexInterior A)
    (hx : x ∈ JointSimplexInterior A) (i : ι) :
    ∑ h : A i, (x i h - xstar i h) = 0 := by
  rw [Finset.sum_sub_distrib, JointSimplex.sum_eq_one (JointSimplexInterior.mem_jointSimplex hx) i,
    JointSimplex.sum_eq_one (JointSimplexInterior.mem_jointSimplex hxstar) i, sub_self]

private lemma rmdKLDivergence_eq_sum_sub_log {ι : Type*} [Fintype ι] {A : ι → Type*}
    [∀ i, Fintype (A i)] {xstar x : ∀ i, A i → ℝ} (hxstar : xstar ∈ JointSimplexInterior A)
    (hx : x ∈ JointSimplexInterior A) :
    rmdKLDivergence xstar x =
      ∑ i, ∑ h, xstar i h * (x i h / xstar i h - 1 - Real.log (x i h / xstar i h)) := by
  rw [rmdKLDivergence_def]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  calc
    ∑ h, xstar i h * Real.log (xstar i h / x i h)
      = ∑ h, (xstar i h * Real.log (xstar i h / x i h) + (x i h - xstar i h)) := by
        rw [Finset.sum_add_distrib, sum_sub_eq_zero_of_interior hxstar hx i, add_zero]
    _ = ∑ h, xstar i h * (x i h / xstar i h - 1 - Real.log (x i h / xstar i h)) := by
        refine Finset.sum_congr rfl fun h _ ↦ ?_
        have hxs := (JointSimplexInterior.pos hxstar i h).ne'
        have hx_pos := (JointSimplexInterior.pos hx i h).ne'
        have hlog : Real.log (xstar i h / x i h) = -Real.log (x i h / xstar i h) := by
          rw [← Real.log_inv, inv_div]
        rw [hlog]; field_simp [hxs, hx_pos]; ring

private lemma sum_kl_le_sum_sq_div_player {ι : Type*} {A : ι → Type*} [∀ i, Fintype (A i)]
    {xstar x : ∀ i, A i → ℝ} (hxstar : xstar ∈ JointSimplexInterior A)
    (hx : x ∈ JointSimplexInterior A) (i : ι) :
    ∑ h : A i, xstar i h * Real.log (xstar i h / x i h) ≤
      ∑ h : A i, (x i h - xstar i h) ^ 2 / x i h := by
  calc
    ∑ h : A i, xstar i h * Real.log (xstar i h / x i h)
      = ∑ h : A i, (xstar i h * Real.log (xstar i h / x i h) + (x i h - xstar i h)) := by
        rw [Finset.sum_add_distrib, sum_sub_eq_zero_of_interior hxstar hx i, add_zero]
    _ ≤ ∑ h : A i, (x i h - xstar i h) ^ 2 / x i h := by
        refine Finset.sum_le_sum fun h _ ↦ ?_
        have hxs_pos := JointSimplexInterior.pos hxstar i h
        have hx_pos := JointSimplexInterior.pos hx i h
        have hmul := mul_le_mul_of_nonneg_left
          (Real.log_le_sub_one_of_pos (div_pos hxs_pos hx_pos)) hxs_pos.le
        have hid : xstar i h * (xstar i h / x i h - 1) + (x i h - xstar i h) =
            (x i h - xstar i h) ^ 2 / x i h := by field_simp [hx_pos.ne']; ring
        linarith

/-- Nonnegativity of `rmdKLDivergence` on `JointSimplexInterior A`. -/
theorem rmdKLDivergence_nonneg {ι : Type*} [Fintype ι] {A : ι → Type*} [∀ i, Fintype (A i)]
    {xstar x : ∀ i, A i → ℝ} (hxstar : xstar ∈ JointSimplexInterior A)
    (hx : x ∈ JointSimplexInterior A) :
    0 ≤ rmdKLDivergence xstar x := by
  rw [rmdKLDivergence_eq_sum_sub_log hxstar hx]
  exact Finset.sum_nonneg fun i _ ↦ Finset.sum_nonneg fun h _ ↦
    mul_nonneg (JointSimplexInterior.pos hxstar i h).le
      (sub_one_sub_log_nonneg (div_pos (JointSimplexInterior.pos hx i h)
        (JointSimplexInterior.pos hxstar i h)))

/-- Exact zero characterization of `rmdKLDivergence` on `JointSimplexInterior A`:
`rmdKLDivergence xstar x = 0 ↔ x = xstar`. -/
theorem rmdKLDivergence_eq_zero_iff {ι : Type*} [Fintype ι] {A : ι → Type*} [∀ i, Fintype (A i)]
    {xstar x : ∀ i, A i → ℝ} (hxstar : xstar ∈ JointSimplexInterior A)
    (hx : x ∈ JointSimplexInterior A) :
    rmdKLDivergence xstar x = 0 ↔ x = xstar := by
  constructor
  · intro hzero
    rw [rmdKLDivergence_eq_sum_sub_log hxstar hx] at hzero
    have hnn_term (i : ι) (k : A i) :
        0 ≤ xstar i k * (x i k / xstar i k - 1 - Real.log (x i k / xstar i k)) :=
      mul_nonneg (JointSimplexInterior.pos hxstar i k).le
        (sub_one_sub_log_nonneg (div_pos (JointSimplexInterior.pos hx i k)
          (JointSimplexInterior.pos hxstar i k)))
    have hi_zero := (Finset.sum_eq_zero_iff_of_nonneg fun i _ ↦
      Finset.sum_nonneg fun k _ ↦ hnn_term i k).mp hzero
    ext i h
    have hterm := (Finset.sum_eq_zero_iff_of_nonneg fun k _ ↦ hnn_term i k).mp
      (hi_zero i (Finset.mem_univ i)) h (Finset.mem_univ h)
    rcases mul_eq_zero.mp hterm with hxs0 | hdiff0
    · exact False.elim ((JointSimplexInterior.pos hxstar i h).ne' hxs0)
    · have hdiv1 : x i h / xstar i h = 1 :=
        (sub_one_sub_log_eq_zero_iff (div_pos (JointSimplexInterior.pos hx i h)
          (JointSimplexInterior.pos hxstar i h))).mp hdiff0
      exact (div_eq_one_iff_eq (JointSimplexInterior.pos hxstar i h).ne').mp hdiv1
  · rintro rfl
    exact rmdKLDivergence_self x

/-- Coordinatewise $\ell^2$ Pinsker lower bound for `rmdKLDivergence` on `JointSimplexInterior A`:
$\frac{1}{2} \sum_{i, h} (x_i(h) - x^*_i(h))^2 \le D_{\mathrm{KL}}(x^* \Vert x)$. -/
theorem half_sum_sq_le_rmdKLDivergence {ι : Type*} [Fintype ι] {A : ι → Type*}
    [∀ i, Fintype (A i)] {xstar x : ∀ i, A i → ℝ} (hxstar : xstar ∈ JointSimplexInterior A)
    (hx : x ∈ JointSimplexInterior A) :
    (1 / 2 : ℝ) * ∑ i, ∑ h, (x i h - xstar i h) ^ 2 ≤ rmdKLDivergence xstar x := by
  rw [rmdKLDivergence_eq_sum_sub_log hxstar hx, Finset.mul_sum]
  refine Finset.sum_le_sum fun i _ ↦ ?_
  rw [Finset.mul_sum]
  refine Finset.sum_le_sum fun h _ ↦ ?_
  have hxs_pos := JointSimplexInterior.pos hxstar i h
  have hx_pos := JointSimplexInterior.pos hx i h
  let u : ℝ := x i h / xstar i h
  let R : ℝ := (xstar i h)⁻¹
  have hR_ge : 1 ≤ R := (one_le_inv₀ hxs_pos).mpr
    (JointSimplex.le_one (JointSimplexInterior.mem_jointSimplex hxstar) i h)
  have huR : u ≤ R := by
    dsimp only [u, R]; rw [div_eq_mul_inv]
    exact mul_le_of_le_one_left (inv_nonneg.mpr hxs_pos.le)
      (JointSimplex.le_one (JointSimplexInterior.mem_jointSimplex hx) i h)
  have hmul := mul_le_mul_of_nonneg_left
    (sub_one_sq_div_le_sub_one_sub_log (div_pos hx_pos hxs_pos) huR hR_ge) hxs_pos.le
  have hlhs : xstar i h * ((u - 1) ^ 2 / (2 * R)) = (1 / 2 : ℝ) * (x i h - xstar i h) ^ 2 := by
    dsimp only [u, R]
    field_simp [hxs_pos.ne']
  rwa [hlhs] at hmul

/-- Sup-norm Pinsker lower bound for `rmdKLDivergence` on `JointSimplexInterior A`:
$\frac{1}{2} \Vert x - x^* \Vert^2 \le D_{\mathrm{KL}}(x^* \Vert x)$. -/
theorem norm_sub_sq_le_two_mul_rmdKLDivergence {ι : Type*} [Fintype ι] {A : ι → Type*}
    [∀ i, Fintype (A i)] {xstar x : ∀ i, A i → ℝ} (hxstar : xstar ∈ JointSimplexInterior A)
    (hx : x ∈ JointSimplexInterior A) :
    ‖x - xstar‖ ^ 2 ≤ 2 * rmdKLDivergence xstar x := by
  have hnorm_sq : ‖x - xstar‖ ^ 2 ≤ ∑ i, ∑ h, (x i h - xstar i h) ^ 2 := by
    have hnn : 0 ≤ ∑ i, ∑ h, (x i h - xstar i h) ^ 2 :=
      Finset.sum_nonneg fun _ _ ↦ Finset.sum_nonneg fun _ _ ↦ sq_nonneg _
    have hnorm_le : ‖x - xstar‖ ≤ √(∑ i, ∑ h, (x i h - xstar i h) ^ 2) := by
      rw [pi_norm_le_iff_of_nonneg (Real.sqrt_nonneg _)]
      intro i
      rw [pi_norm_le_iff_of_nonneg (Real.sqrt_nonneg _)]
      intro h
      rw [Pi.sub_apply, Pi.sub_apply, Real.norm_eq_abs]
      refine Real.abs_le_sqrt ?_
      calc
        (x i h - xstar i h) ^ 2 ≤ ∑ k, (x i k - xstar i k) ^ 2 :=
          Finset.single_le_sum (f := fun k : A i ↦ (x i k - xstar i k) ^ 2)
            (fun _ _ ↦ sq_nonneg _) (Finset.mem_univ h)
        _ ≤ ∑ j, ∑ k, (x j k - xstar j k) ^ 2 :=
          Finset.single_le_sum (f := fun j : ι ↦ ∑ k : A j, (x j k - xstar j k) ^ 2)
            (fun j _ ↦ Finset.sum_nonneg fun _ _ ↦ sq_nonneg _) (Finset.mem_univ i)
    exact ((sq_le_sq₀ (norm_nonneg _) (Real.sqrt_nonneg _)).mpr hnorm_le).trans_eq
      (Real.sq_sqrt hnn)
  linarith [half_sum_sq_le_rmdKLDivergence hxstar hx]

/-- Quadratic upper bound for `rmdKLDivergence` when all coordinates of $x$ are bounded below by
$\delta > 0$. -/
theorem rmdKLDivergence_le_of_coord_ge {ι : Type*} [Fintype ι] {A : ι → Type*}
    [∀ i, Fintype (A i)] {xstar x : ∀ i, A i → ℝ} {δ : ℝ} (hδ : 0 < δ)
    (hxstar : xstar ∈ JointSimplexInterior A) (hx : x ∈ JointSimplexInterior A)
    (hcoord : ∀ i h, δ ≤ x i h) :
    rmdKLDivergence xstar x ≤
      ((∑ i : ι, (Fintype.card (A i) : ℝ)) / δ) * ‖x - xstar‖ ^ 2 := by
  have hdiff_sq (i : ι) (h : A i) : (x i h - xstar i h) ^ 2 ≤ ‖x - xstar‖ ^ 2 := by
    have h1 : |x i h - xstar i h| ≤ ‖(x - xstar) i‖ := by
      simpa only [Pi.sub_apply, Real.norm_eq_abs] using norm_le_pi_norm ((x - xstar) i) h
    have h2 : |x i h - xstar i h| ≤ ‖x - xstar‖ := h1.trans (norm_le_pi_norm (x - xstar) i)
    simpa only [sq_abs] using sq_le_sq' (by linarith [abs_nonneg (x i h - xstar i h)]) h2
  calc
    rmdKLDivergence xstar x ≤ ∑ i, ∑ h, (x i h - xstar i h) ^ 2 / x i h :=
        Finset.sum_le_sum fun i _ ↦ sum_kl_le_sum_sq_div_player hxstar hx i
    _ ≤ ∑ i : ι, ∑ h : A i, ‖x - xstar‖ ^ 2 / δ := by
        refine Finset.sum_le_sum fun i _ ↦ Finset.sum_le_sum fun h _ ↦ ?_
        exact div_le_div₀ (sq_nonneg _) (hdiff_sq i h) hδ (hcoord i h)
    _ = ((∑ i : ι, (Fintype.card (A i) : ℝ)) / δ) * ‖x - xstar‖ ^ 2 := by
        simp only [Finset.sum_const, Finset.card_univ, nsmul_eq_mul, ← Finset.sum_mul]
        ring

end ShiftedZeroSumAndKL

/-! ### 3. Global KL dissipation and asymptotic stability for shifted zero-sum games -/

section ShiftedZeroSumGlobalStability

/-- Reducing a two-player shifted zero-sum game to an equivalent literal zero-sum game whose
replicator–mutator vector field agrees identically on `JointSimplex A`. -/
private lemma exists_zeroSum_rmdField_eq {A : Fin 2 → Type*} [∀ i, Fintype (A i)]
    {u : Fin 2 → (∀ j, A j) → ℝ} (hu : IsTwoPlayerShiftedZeroSum u) :
    ∃ u' : Fin 2 → (∀ j, A j) → ℝ,
      (∀ a : ∀ j, A j, u' 0 a + u' 1 a = 0) ∧
        (∀ M c, ∀ x ∈ JointSimplex A,
          rmdField M c (expectedPayoffFitness u) x =
            rmdField M c (expectedPayoffFitness u') x) ∧
        (∀ x ∈ JointSimplexInterior A, ∀ i h,
          expectedPayoffFitness u x i h - ∑ k, x i k * expectedPayoffFitness u x i k =
            expectedPayoffFitness u' x i h - ∑ k, x i k * expectedPayoffFitness u' x i k) := by
  classical
  rcases hu with ⟨g₀, g₁, hsum⟩
  let u' : Fin 2 → (∀ j, A j) → ℝ := fun i a ↦
    if i = 0 then u 0 a - g₀ (a 1) else u 1 a - g₁ (a 0)
  have hu'_zs : ∀ a, u' 0 a + u' 1 a = 0 := fun a ↦ by
    simp only [u', ↓reduceIte, one_ne_zero]
    linarith [hsum a]
  let φ : Fin 2 → (∀ j, A j) → ℝ := fun i a ↦ if i = 0 then g₀ (a 1) else g₁ (a 0)
  have hshift_eq (a₀ : ∀ j, A j) :
      (fun i a ↦ u' i a + φ i (Function.update a i (a₀ i))) = u := by
    ext i a
    fin_cases i
    · have hne : (1 : Fin 2) ≠ 0 := by decide
      simp only [u', φ, Fin.zero_eta, Fin.isValue, ↓reduceIte, Function.update_of_ne hne]
      ring
    · have hne : (0 : Fin 2) ≠ 1 := by decide
      simp only [u', φ, Fin.mk_one, Fin.isValue, one_ne_zero, ↓reduceIte,
        Function.update_of_ne hne]
      ring
  have hrmd_eq : ∀ M c, ∀ x ∈ JointSimplex A,
      rmdField M c (expectedPayoffFitness u) x =
        rmdField M c (expectedPayoffFitness u') x := by
    intro M c x hx
    let a₀ : ∀ j, A j := fun j ↦ (JointSimplex.nonempty_action hx j).some
    have heq := rmdField_expectedPayoffFitness_shift M c u' φ a₀ hx
    rwa [hshift_eq a₀] at heq
  refine ⟨u', hu'_zs, hrmd_eq, fun x hx i h ↦ ?_⟩
  have hrmd := congrFun (congrFun
    (hrmd_eq (fun _ ↦ 0) (fun _ _ ↦ 0) x (JointSimplexInterior.mem_jointSimplex hx)) i) h
  simp only [rmdField_apply, zero_mul, add_zero] at hrmd
  exact mul_left_cancel₀ (JointSimplexInterior.pos hx i h).ne' hrmd

/-- Bilinear cross-symmetry identity for a literal two-player zero-sum game: for any
$x, y \in \mathrm{JointSimplex}\,A$,
$$\sum_{i=0}^1 \sum_{h \in A_i} y_i(h)\bigl(f_i(x)_h - \bar{f}_i(x)\bigr)
  + \sum_{i=0}^1 \sum_{h \in A_i} x_i(h)\bigl(f_i(y)_h - \bar{f}_i(y)\bigr) = 0.$$ -/
private lemma sum_bilinear_zeroSum_eq_zero {A : Fin 2 → Type*} [∀ i, Fintype (A i)]
    {u' : Fin 2 → (∀ j, A j) → ℝ} (hu' : ∀ a : ∀ j, A j, u' 0 a + u' 1 a = 0)
    (x y : ∀ i, A i → ℝ) (hx : x ∈ JointSimplex A) (hy : y ∈ JointSimplex A) :
    (∑ i : Fin 2, ∑ h : A i, y i h * (expectedPayoffFitness u' x i h -
        ∑ k, x i k * expectedPayoffFitness u' x i k)) +
      (∑ i : Fin 2, ∑ h : A i, x i h * (expectedPayoffFitness u' y i h -
        ∑ k, y i k * expectedPayoffFitness u' y i k)) = 0 := by
  classical
  have hplayer (z w : ∀ i, A i → ℝ) (hw : w ∈ JointSimplex A) (i : Fin 2) :
      ∑ h : A i, w i h * (expectedPayoffFitness u' z i h -
          ∑ k, z i k * expectedPayoffFitness u' z i k) =
        multilinearPayoff u' i (Function.update z i (w i)) - multilinearPayoff u' i z := by
    simp_rw [mul_sub, Finset.sum_sub_distrib, ← Finset.sum_mul,
      JointSimplex.sum_eq_one hw i, one_mul, sum_mul_expectedPayoffFitness_eq,
      Function.update_eq_self]
  have hzs_ml (z : ∀ i, A i → ℝ) :
      multilinearPayoff u' 0 z + multilinearPayoff u' 1 z = 0 := by
    simp only [multilinearPayoff_apply, ← Finset.sum_add_distrib]
    refine Finset.sum_eq_zero fun a _ ↦ ?_
    rw [← mul_add, hu' a, mul_zero]
  have hcross1 : Function.update x 0 (y 0) = Function.update y 1 (x 1) := by
    ext j b; fin_cases j <;> simp
  have hcross2 : Function.update x 1 (y 1) = Function.update y 0 (x 0) := by
    ext j b; fin_cases j <;> simp
  simp_rw [hplayer x y hy, hplayer y x hx, Fin.sum_univ_two]
  rw [hcross1, hcross2]
  linarith [hzs_ml (Function.update y 1 (x 1)), hzs_ml (Function.update y 0 (x 0)),
    hzs_ml x, hzs_ml y]

/-- **Exact Kullback–Leibler dissipation identity** for two-player shifted zero-sum games:
along any trajectory $x(t) = \mathrm{rmdFlow}(t, x_0)$ starting in `JointSimplexInterior A`, if
$x_M \in \mathrm{JointSimplexInterior}\,A$ is an RMD equilibrium, then at every $t \ge 0$,
$$\frac{d}{dt} D_{\mathrm{KL}}(x_M \Vert x(t))
  = -\sum_{i=0}^1 M_i \sum_{h \in A_i}
    c_i(h) \frac{(x_i(t)_h - x_{M,i}(h))^2}{x_i(t)_h x_{M,i}(h)}.$$ -/
theorem hasDerivAt_rmdKLDivergence_rmdFlow {A : Fin 2 → Type*} [∀ i, Fintype (A i)]
    [∀ i, Nonempty (A i)] {M : Fin 2 → ℝ} {c : ∀ i, A i → ℝ}
    {u : Fin 2 → (∀ j, A j) → ℝ} (hu : IsTwoPlayerShiftedZeroSum u)
    (hc : c ∈ JointSimplex A) (hM : ∀ i, 0 ≤ M i)
    (hfc : ∃ L : ℝ≥0, LipschitzOnWith L (expectedPayoffFitness u) (JointSimplex A))
    {xM x₀ : ∀ i, A i → ℝ} (hxM : IsRMDEquilibrium M c (expectedPayoffFitness u) xM)
    (hxM_int : xM ∈ JointSimplexInterior A) (hx₀ : x₀ ∈ JointSimplexInterior A)
    {t : ℝ} (ht : 0 ≤ t) :
    HasDerivAt (fun s ↦ rmdKLDivergence xM (rmdFlow M c (expectedPayoffFitness u) hfc s x₀))
      (-∑ i : Fin 2, M i * ∑ h : A i,
        c i h * (rmdFlow M c (expectedPayoffFitness u) hfc t x₀ i h - xM i h) ^ 2 /
          (rmdFlow M c (expectedPayoffFitness u) hfc t x₀ i h * xM i h)) t := by
  let x : ℝ → ∀ i, A i → ℝ := fun s ↦ rmdFlow M c (expectedPayoffFitness u) hfc s x₀
  have hxt_int := rmdFlow_mem_jointSimplexInterior_of_mem_interior hc hM hfc hx₀ ht
  have hxt_mem := JointSimplexInterior.mem_jointSimplex hxt_int
  have hx_deriv (i : Fin 2) (h : A i) :
      HasDerivAt (fun s ↦ x s i h) (rmdField M c (expectedPayoffFitness u) (x t) i h) t :=
    ((ContinuousLinearMap.proj (R := ℝ) (φ := fun _ ↦ ℝ) h).comp
      (ContinuousLinearMap.proj (R := ℝ) (φ := fun j ↦ A j → ℝ) i)).hasFDerivAt.comp_hasDerivAt t
      (hasDerivAt_rmdFlow M c (expectedPayoffFitness u) hfc hxt_mem)
  have hterm_deriv (i : Fin 2) (h : A i) :
      HasDerivAt (fun s ↦ xM i h * Real.log (xM i h / x s i h))
        (-(xM i h / x t i h) * rmdField M c (expectedPayoffFitness u) (x t) i h) t := by
    have hxt_pos := JointSimplexInterior.pos hxt_int i h
    have hxt_ne : x t i h ≠ 0 := hxt_pos.ne'
    have hxM_pos := JointSimplexInterior.pos hxM_int i h
    have hmul := (((hasDerivAt_const t (xM i h)).div (hx_deriv i h) hxt_ne).log
      (div_pos hxM_pos hxt_pos).ne').const_mul (xM i h)
    convert hmul using 1
    dsimp only [Pi.div_apply]
    field_simp [hxt_ne, hxM_pos.ne']
    ring
  have hsum_deriv :
      HasDerivAt (fun s ↦ rmdKLDivergence xM (x s))
        (∑ i : Fin 2, ∑ h : A i,
          -(xM i h / x t i h) * rmdField M c (expectedPayoffFitness u) (x t) i h) t := by
    have hsum_fn : (fun s ↦ rmdKLDivergence xM (x s)) =
        ∑ i : Fin 2, ∑ h : A i, fun s ↦ xM i h * Real.log (xM i h / x s i h) := by
      ext s
      simp [rmdKLDivergence_def]
    rw [hsum_fn]
    exact HasDerivAt.sum fun i _ ↦ HasDerivAt.sum fun h _ ↦ hterm_deriv i h
  obtain ⟨u', hu'_zs, hrmd_eq, _⟩ := exists_zeroSum_rmdField_eq hu
  let f' := expectedPayoffFitness u'
  have hxM_eq_zero : rmdField M c f' xM = 0 := by
    rw [← hrmd_eq M c xM hxM.mem_jointSimplex]
    exact hxM.rmdField_eq_zero
  have hf'_xt (i : Fin 2) (h : A i) :
      -(xM i h / x t i h) * rmdField M c (expectedPayoffFitness u) (x t) i h =
        -(xM i h * (f' (x t) i h - ∑ k, x t i k * f' (x t) i k) +
          M i * xM i h * (c i h / x t i h - 1)) := by
    have hxt_ne : x t i h ≠ 0 := (JointSimplexInterior.pos hxt_int i h).ne'
    rw [congrFun (congrFun (hrmd_eq M c (x t) hxt_mem) i) h]
    simp only [rmdField_apply, f']
    field_simp [hxt_ne]
  have hf'_xM (i : Fin 2) (h : A i) :
      f' xM i h - ∑ k, xM i k * f' xM i k = -M i * (c i h / xM i h - 1) := by
    have hxM_ne : xM i h ≠ 0 := (JointSimplexInterior.pos hxM_int i h).ne'
    have hz := congrFun (congrFun hxM_eq_zero i) h
    simp only [rmdField_apply, Pi.zero_apply] at hz
    field_simp [hxM_ne]
    linarith
  have hcross := sum_bilinear_zeroSum_eq_zero hu'_zs (x t) xM hxt_mem hxM.mem_jointSimplex
  have hderiv_val :
      (∑ i : Fin 2, ∑ h : A i,
          -(xM i h / x t i h) * rmdField M c (expectedPayoffFitness u) (x t) i h) =
        -∑ i : Fin 2, M i * ∑ h : A i,
          c i h * (x t i h - xM i h) ^ 2 / (x t i h * xM i h) := by
    simp_rw [hf'_xt, Finset.sum_neg_distrib, Finset.sum_add_distrib]
    have hrep_sub :
        (∑ i : Fin 2, ∑ h : A i, xM i h * (f' (x t) i h - ∑ k, x t i k * f' (x t) i k)) =
          ∑ i : Fin 2, M i * ∑ h : A i, x t i h * (c i h / xM i h - 1) := by
      have hmut : (∑ i : Fin 2, ∑ h : A i, x t i h * (f' xM i h - ∑ k, xM i k * f' xM i k)) =
          -∑ i : Fin 2, M i * ∑ h : A i, x t i h * (c i h / xM i h - 1) := by
        rw [← Finset.sum_neg_distrib]
        refine Finset.sum_congr rfl fun i _ ↦ ?_
        rw [Finset.mul_sum, ← Finset.sum_neg_distrib]
        exact Finset.sum_congr rfl fun h _ ↦ by rw [hf'_xM i h]; ring
      linarith
    rw [hrep_sub, ← Finset.sum_add_distrib]
    congr 1
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    have hsum_c : ∑ h : A i, 2 * c i h = 2 := by
      rw [← Finset.mul_sum, JointSimplex.sum_eq_one hc i, mul_one]
    have hsum_xm : ∑ h : A i, (x t i h + xM i h) = 2 := by
      rw [Finset.sum_add_distrib, JointSimplex.sum_eq_one hxt_mem i,
        JointSimplex.sum_eq_one hxM.mem_jointSimplex i]; norm_num
    have hfactor : (∑ h : A i, M i * xM i h * (c i h / x t i h - 1)) =
        M i * ∑ h : A i, xM i h * (c i h / x t i h - 1) := by
      rw [Finset.mul_sum]; exact Finset.sum_congr rfl fun _ _ ↦ by ring
    rw [hfactor, ← mul_add]; congr 1
    calc
      (∑ h : A i, x t i h * (c i h / xM i h - 1)) + ∑ h : A i, xM i h * (c i h / x t i h - 1)
        = ∑ h : A i, (x t i h * (c i h / xM i h) + xM i h * (c i h / x t i h) -
            (x t i h + xM i h)) := by
          rw [← Finset.sum_add_distrib]; exact Finset.sum_congr rfl fun _ _ ↦ by ring
      _ = ∑ h : A i, (x t i h * (c i h / xM i h) + xM i h * (c i h / x t i h) - 2 * c i h) := by
          simp_rw [Finset.sum_sub_distrib, hsum_xm, hsum_c]
      _ = ∑ h : A i, c i h * (x t i h - xM i h) ^ 2 / (x t i h * xM i h) :=
          Finset.sum_congr rfl fun h _ ↦ by
            have hxt_ne : x t i h ≠ 0 := (JointSimplexInterior.pos hxt_int i h).ne'
            have hxM_ne : xM i h ≠ 0 := (JointSimplexInterior.pos hxM_int i h).ne'
            field_simp [hxt_ne, hxM_ne]; ring
  rwa [hderiv_val] at hsum_deriv

/-- Uniform positive decay rate `α > 0` for the KL dissipation inequality in two-player shifted
zero-sum games when $M_i > 0$ and $c \in \mathrm{JointSimplexInterior}\,A$. -/
private lemma exists_kl_dissipation_rate {A : Fin 2 → Type*} [∀ i, Fintype (A i)]
    [∀ i, Nonempty (A i)] {M : Fin 2 → ℝ} {c : ∀ i, A i → ℝ}
    (hM : ∀ i, 0 < M i) (hc : c ∈ JointSimplexInterior A) {xM : ∀ i, A i → ℝ}
    (hxM : xM ∈ JointSimplexInterior A) :
    ∃ α : ℝ, 0 < α ∧ ∀ x ∈ JointSimplexInterior A,
      α * rmdKLDivergence xM x ≤
        ∑ i : Fin 2, M i * ∑ h : A i, c i h * (x i h - xM i h) ^ 2 / (x i h * xM i h) := by
  let S : Finset (Σ i : Fin 2, A i) := Finset.univ
  have hS_ne : S.Nonempty := ⟨⟨0, (inferInstance : Nonempty (A 0)).some⟩, Finset.mem_univ _⟩
  let α : ℝ := S.inf' hS_ne fun p ↦ M p.1 * c p.1 p.2
  have hα_pos : 0 < α :=
    (Finset.lt_inf'_iff (H := hS_ne)).mpr fun p _ ↦
      mul_pos (hM p.1) (JointSimplexInterior.pos hc p.1 p.2)
  refine ⟨α, hα_pos, fun x hx ↦ ?_⟩
  rw [rmdKLDivergence_def, Finset.mul_sum]
  refine Finset.sum_le_sum fun i _ ↦ ?_
  calc
    α * ∑ h : A i, xM i h * Real.log (xM i h / x i h)
      ≤ α * ∑ h : A i, (x i h - xM i h) ^ 2 / x i h :=
        mul_le_mul_of_nonneg_left (sum_kl_le_sum_sq_div_player hxM hx i) hα_pos.le
    _ = ∑ h : A i, α * ((x i h - xM i h) ^ 2 / x i h) := Finset.mul_sum _ _ _
    _ ≤ M i * ∑ h : A i, c i h * (x i h - xM i h) ^ 2 / (x i h * xM i h) := by
        rw [Finset.mul_sum]
        refine Finset.sum_le_sum fun h _ ↦ ?_
        have hxM_pos := JointSimplexInterior.pos hxM i h
        have hxM_le := JointSimplex.le_one (JointSimplexInterior.mem_jointSimplex hxM) i h
        have hx_pos := JointSimplexInterior.pos hx i h
        have hα_le : α ≤ M i * c i h :=
          Finset.inf'_le (f := fun p : Σ j : Fin 2, A j ↦ M p.1 * c p.1 p.2)
            (Finset.mem_univ (⟨i, h⟩ : Σ j : Fin 2, A j))
        have h1 : α * ((x i h - xM i h) ^ 2 / x i h) ≤
            (M i * c i h) * ((x i h - xM i h) ^ 2 / x i h) :=
          mul_le_mul_of_nonneg_right hα_le (div_nonneg (sq_nonneg _) hx_pos.le)
        have h2 : (M i * c i h) * ((x i h - xM i h) ^ 2 / x i h) ≤
            (M i * c i h) * ((x i h - xM i h) ^ 2 / (x i h * xM i h)) := by
          refine mul_le_mul_of_nonneg_left ?_ (mul_pos (hM i) (JointSimplexInterior.pos hc i h)).le
          rw [div_le_div_iff₀ hx_pos (mul_pos hx_pos hxM_pos)]
          nlinarith [mul_nonneg (sq_nonneg (x i h - xM i h)) hx_pos.le]
        calc
          α * ((x i h - xM i h) ^ 2 / x i h)
            ≤ (M i * c i h) * ((x i h - xM i h) ^ 2 / (x i h * xM i h)) := h1.trans h2
          _ = M i * (c i h * (x i h - xM i h) ^ 2 / (x i h * xM i h)) := by ring

/-- **Exponential Kullback–Leibler contraction** along interior trajectories of a two-player
shifted zero-sum game with positive mutation rates $M_i > 0$ and
$c \in \mathrm{JointSimplexInterior}\,A$. -/
theorem rmdKLDivergence_rmdFlow_le_exp {A : Fin 2 → Type*} [∀ i, Fintype (A i)]
    [∀ i, Nonempty (A i)] {M : Fin 2 → ℝ} {c : ∀ i, A i → ℝ}
    {u : Fin 2 → (∀ j, A j) → ℝ} (hu : IsTwoPlayerShiftedZeroSum u)
    (hc : c ∈ JointSimplexInterior A) (hM : ∀ i, 0 < M i)
    (hfc : ∃ L : ℝ≥0, LipschitzOnWith L (expectedPayoffFitness u) (JointSimplex A))
    {xM : ∀ i, A i → ℝ} (hxM : IsRMDEquilibrium M c (expectedPayoffFitness u) xM) :
    ∃ α : ℝ, 0 < α ∧ ∀ x₀ ∈ JointSimplexInterior A, ∀ t ≥ 0,
      rmdKLDivergence xM (rmdFlow M c (expectedPayoffFitness u) hfc t x₀) ≤
        rmdKLDivergence xM x₀ * Real.exp (-α * t) := by
  have hxM_int := hxM.mem_jointSimplexInterior hM hc
  obtain ⟨α, hα_pos, hα⟩ := exists_kl_dissipation_rate hM hc hxM_int
  refine ⟨α, hα_pos, fun x₀ hx₀ t ht ↦ ?_⟩
  rcases ht.eq_or_lt with rfl | ht_pos
  · simp
  let x : ℝ → ∀ i, A i → ℝ := fun s ↦ rmdFlow M c (expectedPayoffFitness u) hfc s x₀
  let E : ℝ → ℝ := fun s ↦ rmdKLDivergence xM (x s) * Real.exp (α * s)
  have hderiv : ∀ s ∈ Set.Icc 0 t,
      HasDerivAt (fun r ↦ rmdKLDivergence xM (x r))
        (-∑ i : Fin 2, M i * ∑ h : A i,
          c i h * (x s i h - xM i h) ^ 2 / (x s i h * xM i h)) s := fun s hs ↦
    hasDerivAt_rmdKLDivergence_rmdFlow hu (JointSimplexInterior.mem_jointSimplex hc)
      (fun i ↦ (hM i).le) hfc hxM hxM_int hx₀ hs.1
  have hE_cont : ContinuousOn E (Set.Icc 0 t) := fun s hs ↦
    ((hderiv s hs).continuousAt.mul
      (Real.continuous_exp.comp
        (continuous_const.mul continuous_id)).continuousAt).continuousWithinAt
  have hE_deriv : ∀ s ∈ interior (Set.Icc 0 t),
      HasDerivWithinAt E
        (((-∑ i : Fin 2, M i * ∑ h : A i,
            c i h * (x s i h - xM i h) ^ 2 / (x s i h * xM i h)) +
            α * rmdKLDivergence xM (x s)) * Real.exp (α * s))
        (interior (Set.Icc 0 t)) s := by
    intro s hs
    rw [interior_Icc] at hs
    have hd2 : HasDerivAt (fun r ↦ Real.exp (α * r)) (α * Real.exp (α * s)) s := by
      simpa only [mul_comm] using (hasDerivAt_const_mul (x := s) α).exp
    convert ((hderiv s ⟨hs.1.le, hs.2.le⟩).mul hd2).hasDerivWithinAt using 1
    ring
  have hE_nonpos : ∀ s ∈ interior (Set.Icc 0 t),
      ((-∑ i : Fin 2, M i * ∑ h : A i,
          c i h * (x s i h - xM i h) ^ 2 / (x s i h * xM i h)) +
          α * rmdKLDivergence xM (x s)) * Real.exp (α * s) ≤ 0 := by
    intro s hs
    rw [interior_Icc] at hs
    have hxs_int := rmdFlow_mem_jointSimplexInterior_of_mem_interior
      (JointSimplexInterior.mem_jointSimplex hc) (fun i ↦ (hM i).le) hfc hx₀ hs.1.le
    exact mul_nonpos_of_nonpos_of_nonneg (by linarith [hα (x s) hxs_int]) (Real.exp_pos _).le
  have hle := (antitoneOn_of_hasDerivWithinAt_nonpos (convex_Icc 0 t) hE_cont hE_deriv hE_nonpos)
    (Set.left_mem_Icc.mpr ht_pos.le) (Set.right_mem_Icc.mpr ht_pos.le) ht_pos.le
  dsimp only [E, x] at hle
  simp only [rmdFlow_zero, mul_zero, Real.exp_zero, mul_one] at hle
  calc
    rmdKLDivergence xM (rmdFlow M c (expectedPayoffFitness u) hfc t x₀)
      = (rmdKLDivergence xM (rmdFlow M c (expectedPayoffFitness u) hfc t x₀) *
          Real.exp (α * t)) * Real.exp (-α * t) := by
        rw [mul_assoc, ← Real.exp_add]
        simp
    _ ≤ rmdKLDivergence xM x₀ * Real.exp (-α * t) :=
        mul_le_mul_of_nonneg_right hle (Real.exp_pos _).le

/-- **Global asymptotic stability in two-player shifted zero-sum games**: when $M_i > 0$ for both
players and $c \in \mathrm{JointSimplexInterior}\,A$, every replicator–mutator equilibrium $x_M$
is globally asymptotically stable on `JointSimplex A`. -/
theorem isRMDGloballyAsympStable_of_twoPlayerShiftedZeroSum {A : Fin 2 → Type*}
    [∀ i, Fintype (A i)] [∀ i, Nonempty (A i)] {M : Fin 2 → ℝ} {c : ∀ i, A i → ℝ}
    {u : Fin 2 → (∀ j, A j) → ℝ} (hu : IsTwoPlayerShiftedZeroSum u)
    (hc : c ∈ JointSimplexInterior A) (hM : ∀ i, 0 < M i)
    (hfc : ∃ L : ℝ≥0, LipschitzOnWith L (expectedPayoffFitness u) (JointSimplex A))
    {xM : ∀ i, A i → ℝ} (hxM : IsRMDEquilibrium M c (expectedPayoffFitness u) xM) :
    IsRMDGloballyAsympStable M c (expectedPayoffFitness u) hfc xM := by
  have hxM_int := hxM.mem_jointSimplexInterior hM hc
  obtain ⟨α, hα_pos, hdecay⟩ := rmdKLDivergence_rmdFlow_le_exp hu hc hM hfc hxM
  have hM_nn : ∀ i, 0 ≤ M i := fun i ↦ (hM i).le
  refine ⟨⟨hxM, fun ε hε ↦ ?_⟩, fun x₀ hx₀ ↦ ?_⟩
  · let S : Finset (Σ i : Fin 2, A i) := Finset.univ
    have hS_ne : S.Nonempty := ⟨⟨0, (inferInstance : Nonempty (A 0)).some⟩, Finset.mem_univ _⟩
    let m_min : ℝ := S.inf' hS_ne fun p ↦ xM p.1 p.2
    have hm_pos : 0 < m_min :=
      (Finset.lt_inf'_iff (H := hS_ne)).mpr fun p _ ↦ JointSimplexInterior.pos hxM_int p.1 p.2
    let N_tot : ℝ := ∑ i : Fin 2, (Fintype.card (A i) : ℝ)
    have hN_pos : 0 < N_tot := by
      dsimp only [N_tot]
      rw [Fin.sum_univ_two]
      exact add_pos (Nat.cast_pos.mpr Fintype.card_pos) (Nat.cast_pos.mpr Fintype.card_pos)
    let C_up : ℝ := N_tot / (m_min / 2)
    have hC_pos : 0 < C_up := div_pos hN_pos (half_pos hm_pos)
    let δ : ℝ := min (m_min / 2) (ε / √(2 * C_up))
    refine ⟨δ, lt_min (half_pos hm_pos) (div_pos hε (Real.sqrt_pos.mpr (by positivity))),
      fun x hx hdist t ht ↦ ?_⟩
    have hx_coord_ge (i : Fin 2) (h : A i) : m_min / 2 ≤ x i h := by
      have h1 : |x i h - xM i h| ≤ ‖(x - xM) i‖ := by
        simpa only [Pi.sub_apply, Real.norm_eq_abs] using norm_le_pi_norm ((x - xM) i) h
      have h2 : |x i h - xM i h| < δ := (h1.trans (norm_le_pi_norm (x - xM) i)).trans_lt hdist
      have h3 : m_min ≤ xM i h :=
        Finset.inf'_le (f := fun p : Σ j : Fin 2, A j ↦ xM p.1 p.2)
          (Finset.mem_univ (⟨i, h⟩ : Σ j : Fin 2, A j))
      linarith [(abs_lt.mp h2).1, min_le_left (m_min / 2) (ε / √(2 * C_up))]
    have hx_int : x ∈ JointSimplexInterior A :=
      ⟨hx, fun i h ↦ lt_of_lt_of_le (half_pos hm_pos) (hx_coord_ge i h)⟩
    have hxt_int := rmdFlow_mem_jointSimplexInterior_of_mem_interior
      (JointSimplexInterior.mem_jointSimplex hc) hM_nn hfc hx_int ht
    have hexp_le : Real.exp (-α * t) ≤ 1 := Real.exp_le_one_iff.mpr (by nlinarith)
    have h2 : ‖x - xM‖ < ε / √(2 * C_up) := hdist.trans_le (min_le_right _ _)
    have h2_sq : ‖x - xM‖ ^ 2 < (ε / √(2 * C_up)) ^ 2 := by
      nlinarith [norm_nonneg (x - xM), div_pos hε (Real.sqrt_pos.mpr (by positivity))]
    have hnorm_sq_lt : ‖rmdFlow M c (expectedPayoffFitness u) hfc t x - xM‖ ^ 2 < ε ^ 2 := by
      have hkl_0 := rmdKLDivergence_le_of_coord_ge (half_pos hm_pos) hxM_int hx_int hx_coord_ge
      have hkl_x0_nn := rmdKLDivergence_nonneg hxM_int hx_int
      calc
        ‖rmdFlow M c (expectedPayoffFitness u) hfc t x - xM‖ ^ 2
          ≤ 2 * rmdKLDivergence xM (rmdFlow M c (expectedPayoffFitness u) hfc t x) :=
            norm_sub_sq_le_two_mul_rmdKLDivergence hxM_int hxt_int
        _ ≤ 2 * (rmdKLDivergence xM x * Real.exp (-α * t)) := by linarith [hdecay x hx_int t ht]
        _ ≤ 2 * (rmdKLDivergence xM x * 1) := by gcongr
        _ = 2 * rmdKLDivergence xM x := by ring
        _ ≤ 2 * (C_up * ‖x - xM‖ ^ 2) := by dsimp only [C_up, N_tot] at hkl_0 ⊢; linarith
        _ < 2 * (C_up * (ε / √(2 * C_up)) ^ 2) := by gcongr
        _ = ε ^ 2 := by rw [div_pow, Real.sq_sqrt (by positivity)]; field_simp [hC_pos.ne']
    exact lt_of_pow_lt_pow_left₀ 2 hε.le hnorm_sq_lt
  · let x₁ := rmdFlow M c (expectedPayoffFitness u) hfc 1 x₀
    have hx₁_int := rmdFlow_mem_jointSimplexInterior hc hM hfc hx₀ one_pos
    rw [Metric.tendsto_atTop]
    intro ε hε
    let V₁ : ℝ := rmdKLDivergence xM x₁
    have hV₁_nn := rmdKLDivergence_nonneg hxM_int hx₁_int
    have htend_exp : Tendsto (fun s ↦ 2 * V₁ * Real.exp (-α * s)) atTop (𝓝 0) := by
      simpa only [mul_zero, neg_mul, Function.comp_apply, id_eq] using
        (Real.tendsto_exp_atBot.comp
          (tendsto_id.const_mul_atTop_of_neg (neg_lt_zero.mpr hα_pos))).const_mul (2 * V₁)
    obtain ⟨T, hT⟩ := (Metric.tendsto_atTop.mp htend_exp) (ε ^ 2) (sq_pos_of_pos hε)
    refine ⟨max T 0 + 1, fun t ht ↦ ?_⟩
    let s : ℝ := t - 1
    have hsT : T ≤ s := by dsimp only [s]; linarith [le_max_left T 0]
    have hs0 : 0 ≤ s := by dsimp only [s]; linarith [le_max_right T 0]
    have hxs_int := rmdFlow_mem_jointSimplexInterior_of_mem_interior
      (JointSimplexInterior.mem_jointSimplex hc) hM_nn hfc hx₁_int hs0
    have hbound : 2 * V₁ * Real.exp (-α * s) < ε ^ 2 := by
      have h1 := hT s hsT
      rwa [Real.dist_eq, sub_zero, abs_of_nonneg (by positivity)] at h1
    have ht_eq : rmdFlow M c (expectedPayoffFitness u) hfc t x₀ =
        rmdFlow M c (expectedPayoffFitness u) hfc s x₁ := by
      have hsum : t = s + 1 := by dsimp only [s]; ring
      rw [hsum, rmdFlow_add]
    have hnorm_sq_lt : ‖rmdFlow M c (expectedPayoffFitness u) hfc t x₀ - xM‖ ^ 2 < ε ^ 2 := by
      rw [ht_eq]
      calc
        ‖rmdFlow M c (expectedPayoffFitness u) hfc s x₁ - xM‖ ^ 2
          ≤ 2 * rmdKLDivergence xM (rmdFlow M c (expectedPayoffFitness u) hfc s x₁) :=
            norm_sub_sq_le_two_mul_rmdKLDivergence hxM_int hxs_int
        _ ≤ 2 * (V₁ * Real.exp (-α * s)) := by linarith [hdecay x₁ hx₁_int s hs0]
        _ = 2 * V₁ * Real.exp (-α * s) := by ring
        _ < ε ^ 2 := hbound
    rw [dist_eq_norm]
    exact lt_of_pow_lt_pow_left₀ 2 hε.le hnorm_sq_lt

/-- **Uniqueness of RMD equilibrium**: in a two-player shifted zero-sum game with $M_i > 0$ and
$c \in \mathrm{JointSimplexInterior}\,A$, there is at most one replicator–mutator equilibrium in
`JointSimplex A`. -/
theorem eq_of_isRMDEquilibrium_twoPlayerShiftedZeroSum {A : Fin 2 → Type*} [∀ i, Fintype (A i)]
    [∀ i, Nonempty (A i)] {M : Fin 2 → ℝ} {c : ∀ i, A i → ℝ}
    {u : Fin 2 → (∀ j, A j) → ℝ} (hu : IsTwoPlayerShiftedZeroSum u)
    (hc : c ∈ JointSimplexInterior A) (hM : ∀ i, 0 < M i) {x₁ x₂ : ∀ i, A i → ℝ}
    (hx₁ : IsRMDEquilibrium M c (expectedPayoffFitness u) x₁)
    (hx₂ : IsRMDEquilibrium M c (expectedPayoffFitness u) x₂) :
    x₁ = x₂ :=
  (isRMDGloballyAsympStable_of_twoPlayerShiftedZeroSum hu hc hM
    (lipschitzOnWith_expectedPayoffFitness u) hx₂).eq_of_isRMDEquilibrium hx₁

end ShiftedZeroSumGlobalStability

/-! ### 4. Ratio conservation law and attracting mutation limits -/

section AttractingMutationLimit

/-- **Ratio conservation law**: if $u$ is a two-player shifted zero-sum game,
`xStar = ofStdSimplex σ ∈ JointSimplexInterior A` is a mixed-strategy Nash equilibrium of $u$,
$M > 0$, $c \in \mathrm{JointSimplexInterior}\,A$, and $x_M$ is an RMD equilibrium for
`(fun _ ↦ M)`, then
$$\sum_{i=0}^1 \sum_{h \in A_i} c_i(h) \frac{x^*_i(h)}{x_{M,i}(h)} = 2.$$ -/
theorem sum_ratio_eq_two_of_twoPlayerShiftedZeroSum {A : Fin 2 → Type*} [∀ i, Fintype (A i)]
    {u : Fin 2 → (∀ j, A j) → ℝ} (hu : IsTwoPlayerShiftedZeroSum u)
    {σ : ∀ i : Fin 2, Convexity.StdSimplex ℝ (A i)} (hσ : IsMixedNashEquilibrium u σ)
    (hxStar_int : ofStdSimplex σ ∈ JointSimplexInterior A) {M : ℝ} (hM : 0 < M)
    {c : ∀ i, A i → ℝ} (hc : c ∈ JointSimplexInterior A) {xM : ∀ i, A i → ℝ}
    (hxM : IsRMDEquilibrium (fun _ ↦ M) c (expectedPayoffFitness u) xM) :
    ∑ i : Fin 2, ∑ h : A i, c i h * (ofStdSimplex σ i h / xM i h) = 2 := by
  have hxM_int := hxM.mem_jointSimplexInterior (fun _ ↦ hM) hc
  obtain ⟨u', hu'_zs, hrmd_eq, hdiff_eq⟩ := exists_zeroSum_rmdField_eq hu
  let xStar := ofStdSimplex σ
  have hxStar_mem := JointSimplexInterior.mem_jointSimplex hxStar_int
  have hrmd_xM : rmdField (fun _ ↦ M) c (expectedPayoffFitness u') xM = 0 := by
    rw [← hrmd_eq (fun _ ↦ M) c xM hxM.mem_jointSimplex]
    exact hxM.rmdField_eq_zero
  have hxStar_indiff (i : Fin 2) (h : A i) :
      expectedPayoffFitness u' xStar i h - ∑ k, xStar i k * expectedPayoffFitness u' xStar i k =
        0 := by
    rw [← hdiff_eq xStar hxStar_int i h]
    have hind := hσ.mixedPayoff_update_single_eq_of_pos (JointSimplexInterior.pos hxStar_int i h)
    have hsum : ∑ k, xStar i k * expectedPayoffFitness u xStar i k = mixedPayoff u i σ := by
      rw [sum_self_mul_expectedPayoffFitness_eq, mixedPayoff_eq_multilinearPayoff]
      rfl
    rw [expectedPayoffFitness_ofStdSimplex, hsum, hind, sub_self]
  have hcross := sum_bilinear_zeroSum_eq_zero hu'_zs xM xStar hxM.mem_jointSimplex hxStar_mem
  have hsecond_zero :
      ∑ i : Fin 2, ∑ h : A i, xM i h * (expectedPayoffFitness u' xStar i h -
        ∑ k, xStar i k * expectedPayoffFitness u' xStar i k) = 0 :=
    Finset.sum_eq_zero fun i _ ↦ Finset.sum_eq_zero fun h _ ↦ by
      rw [hxStar_indiff i h, mul_zero]
  rw [hsecond_zero, add_zero] at hcross
  have hterm_eq (i : Fin 2) (h : A i) :
      xStar i h *
          (expectedPayoffFitness u' xM i h - ∑ k, xM i k * expectedPayoffFitness u' xM i k) =
        -M * (c i h * (xStar i h / xM i h) - xStar i h) := by
    have hxM_ne : xM i h ≠ 0 := (JointSimplexInterior.pos hxM_int i h).ne'
    have hz := congrFun (congrFun hrmd_xM i) h
    simp only [rmdField_apply, Pi.zero_apply] at hz
    have heq : xM i h * (expectedPayoffFitness u' xM i h -
        ∑ k, xM i k * expectedPayoffFitness u' xM i k) = -M * (c i h - xM i h) := by linarith
    field_simp [hxM_ne]
    calc
      xStar i h * (expectedPayoffFitness u' xM i h -
          ∑ k, xM i k * expectedPayoffFitness u' xM i k) * xM i h
        = xStar i h * (xM i h * (expectedPayoffFitness u' xM i h -
            ∑ k, xM i k * expectedPayoffFitness u' xM i k)) := by ring
      _ = xStar i h * (-M * (c i h - xM i h)) := by rw [heq]
      _ = -(xStar i h * M * (c i h - xM i h)) := by ring
  have hsum_neg :
      -M * ∑ i : Fin 2, ∑ h : A i, (c i h * (xStar i h / xM i h) - xStar i h) = 0 := by
    rw [Finset.mul_sum]
    simpa only [Finset.mul_sum, hterm_eq] using hcross
  have hsum_diff_zero :
      ∑ i : Fin 2, ∑ h : A i, (c i h * (xStar i h / xM i h) - xStar i h) = 0 :=
    (mul_eq_zero.mp hsum_neg).resolve_left (neg_ne_zero.mpr hM.ne')
  have hsum_xStar : ∑ i : Fin 2, ∑ h : A i, xStar i h = 2 := by
    rw [Fin.sum_univ_two, JointSimplex.sum_eq_one hxStar_mem 0,
      JointSimplex.sum_eq_one hxStar_mem 1]
    norm_num
  simp_rw [Finset.sum_sub_distrib] at hsum_diff_zero
  linarith

/-- Uniform boundary repulsion lower bound for two-player shifted zero-sum games: every RMD
equilibrium $x_M$ ($M > 0$) satisfies $x_{M,i}(h) \ge c_i(h) x^*_i(h) / 2 > 0$ independently of
$M$. -/
theorem coord_ge_half_mul_of_twoPlayerShiftedZeroSum {A : Fin 2 → Type*} [∀ i, Fintype (A i)]
    {u : Fin 2 → (∀ j, A j) → ℝ} (hu : IsTwoPlayerShiftedZeroSum u)
    {σ : ∀ i : Fin 2, Convexity.StdSimplex ℝ (A i)} (hσ : IsMixedNashEquilibrium u σ)
    (hxStar_int : ofStdSimplex σ ∈ JointSimplexInterior A) {M : ℝ} (hM : 0 < M)
    {c : ∀ i, A i → ℝ} (hc : c ∈ JointSimplexInterior A) {xM : ∀ i, A i → ℝ}
    (hxM : IsRMDEquilibrium (fun _ ↦ M) c (expectedPayoffFitness u) xM) (i : Fin 2) (h : A i) :
    c i h * ofStdSimplex σ i h / 2 ≤ xM i h := by
  have hxM_int := hxM.mem_jointSimplexInterior (fun _ ↦ hM) hc
  have hsum := sum_ratio_eq_two_of_twoPlayerShiftedZeroSum hu hσ hxStar_int hM hc hxM
  have hnn (j : Fin 2) (k : A j) : 0 ≤ c j k * (ofStdSimplex σ j k / xM j k) :=
    mul_nonneg (JointSimplexInterior.pos hc j k).le
      (div_nonneg (JointSimplexInterior.pos hxStar_int j k).le
        (JointSimplexInterior.pos hxM_int j k).le)
  have hle_term : c i h * (ofStdSimplex σ i h / xM i h) ≤ 2 := by
    calc
      c i h * (ofStdSimplex σ i h / xM i h)
        ≤ ∑ k : A i, c i k * (ofStdSimplex σ i k / xM i k) :=
          Finset.single_le_sum (fun k _ ↦ hnn i k) (Finset.mem_univ h)
      _ ≤ ∑ j : Fin 2, ∑ k : A j, c j k * (ofStdSimplex σ j k / xM j k) :=
          Finset.single_le_sum
            (fun j _ ↦ Finset.sum_nonneg (s := (Finset.univ : Finset (A j))) fun k _ ↦ hnn j k)
            (Finset.mem_univ i)
      _ = 2 := hsum
  rw [mul_div_assoc'] at hle_term
  linarith [(div_le_iff₀ (JointSimplexInterior.pos hxM_int i h)).mp hle_term]

/-- **Attracting mutation limit theorem**: if $u$ is a two-player shifted zero-sum game whose
mixed-strategy Nash equilibria are all equal to $\sigma$ and
`ofStdSimplex σ ∈ JointSimplexInterior A`, then `ofStdSimplex σ` is a (globally) attracting
mutation limit of $u$. -/
theorem isAttractingMutationLimit_of_unique_interior_nash_twoPlayerShiftedZeroSum
    {A : Fin 2 → Type*} [∀ i, Fintype (A i)] [∀ i, Nonempty (A i)]
    {u : Fin 2 → (∀ j, A j) → ℝ} (hu : IsTwoPlayerShiftedZeroSum u)
    {σ : ∀ i : Fin 2, Convexity.StdSimplex ℝ (A i)}
    (hxStar_int : ofStdSimplex σ ∈ JointSimplexInterior A)
    (huniq : ∀ τ : ∀ i : Fin 2, Convexity.StdSimplex ℝ (A i),
      IsMixedNashEquilibrium u τ → τ = σ) :
    IsAttractingMutationLimit u (ofStdSimplex σ) := by
  let xStar := ofStdSimplex σ
  refine ⟨JointSimplexInterior.mem_jointSimplex hxStar_int, fun c hc ε hε ↦ ?_⟩
  let g : (∀ i, A i → ℝ) → ℝ := fun x ↦ ∑ i : Fin 2, ∑ h : A i,
    max (expectedPayoffFitness u x i h - ∑ k, x i k * expectedPayoffFitness u x i k) 0
  have hg_cont : Continuous g :=
    continuous_sum_univ _ fun i ↦ continuous_sum_univ _ fun h ↦
      (continuous_expectedPayoffDiff u i h).max continuous_const
  have hg_pos_of_ne : ∀ x ∈ JointSimplex A, x ≠ xStar → 0 < g x := by
    intro x hx hne
    have hnn : 0 ≤ g x := Finset.sum_nonneg fun _ _ ↦ Finset.sum_nonneg fun _ _ ↦ le_max_right _ _
    rcases hnn.eq_or_lt with hg0 | hg_pos
    · exfalso
      obtain ⟨τ, rfl⟩ := exists_stdSimplex_eq_of_mem_jointSimplex hx
      refine hne (congrArg ofStdSimplex (huniq τ ?_))
      rw [isMixedNashEquilibrium_iff_pure]
      intro i h
      have hi0 := (Finset.sum_eq_zero_iff_of_nonneg fun j _ ↦
        Finset.sum_nonneg fun _ _ ↦ le_max_right _ _).mp hg0.symm i (Finset.mem_univ i)
      have hh0 := (Finset.sum_eq_zero_iff_of_nonneg fun _ _ ↦ le_max_right _ _).mp
        hi0 h (Finset.mem_univ h)
      have hle : expectedPayoffFitness u (ofStdSimplex τ) i h -
          ∑ k, ofStdSimplex τ i k * expectedPayoffFitness u (ofStdSimplex τ) i k ≤ 0 :=
        (le_max_left _ 0).trans_eq hh0
      have hsum : ∑ k, ofStdSimplex τ i k * expectedPayoffFitness u (ofStdSimplex τ) i k =
          mixedPayoff u i τ := by
        rw [sum_self_mul_expectedPayoffFitness_eq, mixedPayoff_eq_multilinearPayoff]
        rfl
      rw [expectedPayoffFitness_ofStdSimplex, hsum] at hle
      linarith
    · exact hg_pos
  let S_far : Set (∀ i, A i → ℝ) := {x ∈ JointSimplex A | ε ≤ ‖x - xStar‖}
  have hS_comp : IsCompact S_far :=
    (isCompact_jointSimplex A).of_isClosed_subset
      ((isClosed_jointSimplex A).inter
        (isClosed_le continuous_const (continuous_id.sub continuous_const).norm))
      fun _ hx ↦ hx.1
  let hfc := lipschitzOnWith_expectedPayoffFitness u
  by_cases hS_ne : S_far.Nonempty
  · obtain ⟨x_min, hx_min_mem, hx_min⟩ := hS_comp.exists_isMinOn hS_ne hg_cont.continuousOn
    have hm_pos : 0 < g x_min := hg_pos_of_ne x_min hx_min_mem.1 fun heq ↦ by
      have h0 := hx_min_mem.2; rw [heq, sub_self, norm_zero] at h0; linarith
    let N_tot : ℝ := ∑ i : Fin 2, (Fintype.card (A i) : ℝ)
    have hN_pos : 0 < N_tot := by
      dsimp only [N_tot]; rw [Fin.sum_univ_two]
      exact add_pos (Nat.cast_pos.mpr Fintype.card_pos) (Nat.cast_pos.mpr Fintype.card_pos)
    let M₀ : ℝ := g x_min / (N_tot + 1)
    refine ⟨M₀, div_pos hm_pos (by positivity), fun M hM0 hMM₀ ↦ ?_⟩
    obtain ⟨xM, hxM⟩ := exists_isRMDEquilibrium_expectedPayoffFitness u
      (JointSimplexInterior.mem_jointSimplex hc) (fun _ ↦ hM0.le)
    have hxM_int := hxM.mem_jointSimplexInterior (fun _ ↦ hM0) hc
    have hterm_le (i : Fin 2) (h : A i) :
        max (expectedPayoffFitness u xM i h - ∑ k, xM i k * expectedPayoffFitness u xM i k) 0 ≤
          M := by
      have hz := hxM.rmdField_apply_eq_zero i h
      simp only [rmdField_apply] at hz
      have hprod : xM i h * (expectedPayoffFitness u xM i h -
          ∑ k, xM i k * expectedPayoffFitness u xM i k - M) < 0 := by
        rw [show xM i h * (expectedPayoffFitness u xM i h -
            ∑ k, xM i k * expectedPayoffFitness u xM i k - M) = -(M * c i h) by linarith,
          neg_lt_zero]
        exact mul_pos hM0 (JointSimplexInterior.pos hc i h)
      have hsub := ((mul_neg_iff.mp hprod).resolve_right fun ⟨h1, _⟩ ↦
        lt_asymm (JointSimplexInterior.pos hxM_int i h) h1).2
      exact max_le (by linarith) hM0.le
    have hg_lt : g xM < g x_min := calc
      g xM ≤ ∑ i : Fin 2, ∑ _h : A i, M :=
          Finset.sum_le_sum fun i _ ↦ Finset.sum_le_sum fun h _ ↦ hterm_le i h
      _ = N_tot * M := by
          simp only [Finset.sum_const, Finset.card_univ, nsmul_eq_mul, ← Finset.sum_mul, N_tot]
      _ < N_tot * M₀ := mul_lt_mul_of_pos_left hMM₀ hN_pos
      _ = g x_min * (N_tot / (N_tot + 1)) := by dsimp only [M₀]; ring
      _ < g x_min * 1 := mul_lt_mul_of_pos_left ((div_lt_one (by positivity)).mpr (by linarith))
          hm_pos
      _ = g x_min := mul_one _
    have hdist_lt : ‖xM - xStar‖ < ε := by
      by_contra hge; exact hg_lt.not_ge (hx_min ⟨hxM.mem_jointSimplex, not_lt.mp hge⟩)
    exact ⟨xM, hfc, hxM, hdist_lt,
      isRMDGloballyAsympStable_of_twoPlayerShiftedZeroSum hu hc (fun _ ↦ hM0) hfc hxM⟩
  · refine ⟨1, one_pos, fun M hM0 _ ↦ ?_⟩
    obtain ⟨xM, hxM⟩ := exists_isRMDEquilibrium_expectedPayoffFitness u
      (JointSimplexInterior.mem_jointSimplex hc) (fun _ ↦ hM0.le)
    have hdist_lt : ‖xM - xStar‖ < ε := by
      by_contra hge
      exact hS_ne ⟨xM, hxM.mem_jointSimplex, not_lt.mp hge⟩
    exact ⟨xM, hfc, hxM, hdist_lt,
      isRMDGloballyAsympStable_of_twoPlayerShiftedZeroSum hu hc (fun _ ↦ hM0) hfc hxM⟩

end AttractingMutationLimit

/-! ### 5. Concrete `Fin 2` witnesses -/

section ConcreteWitnesses

/-- In standard Matching Pennies, the uniform distribution `uniformJointSimplex (fun _ ↦ Fin 2)`
is an attracting mutation limit. -/
theorem isAttractingMutationLimit_matchingPennies :
    IsAttractingMutationLimit matchingPenniesPayoff
      (uniformJointSimplex (fun _ : Fin 2 ↦ Fin 2)) := by
  have hu : IsTwoPlayerShiftedZeroSum matchingPenniesPayoff :=
    isTwoPlayerShiftedZeroSum_of_add_eq_zero fun a ↦ by
      simp only [matchingPenniesPayoff_zero, matchingPenniesPayoff_one]
      split_ifs <;> ring
  rw [← ofStdSimplex_barycenter_eq (fun _ : Fin 2 ↦ Fin 2)]
  refine isAttractingMutationLimit_of_unique_interior_nash_twoPlayerShiftedZeroSum hu ?_
    fun τ hτ ↦ (isMixedNashEquilibrium_matchingPennies_iff τ).mp hτ
  rw [ofStdSimplex_barycenter_eq]
  exact uniformJointSimplex_mem_interior _

/-- Asymmetric shifted Matching Pennies game on `Fin 2 → Fin 2`:
- Player $0$'s payoffs: $(4, 2; 1, 3)$;
- Player $1$'s payoffs: $(2, 5; 3, 2)$.
It is strictly shifted zero-sum with $u_0 + u_1 \neq 0$, and has a unique interior mixed Nash
equilibrium at $(1/4, 3/4)$ for both players. -/
def asymmetricMatchingPenniesPayoff (i : Fin 2) (a : Fin 2 → Fin 2) : ℝ :=
  if i = 0 then
    if a 0 = 0 then (if a 1 = 0 then 4 else 2) else (if a 1 = 0 then 1 else 3)
  else
    if a 0 = 0 then (if a 1 = 0 then 2 else 5) else (if a 1 = 0 then 3 else 2)

/-- Player $0$'s payoff evaluation in `asymmetricMatchingPenniesPayoff`. -/
@[simp, grind =]
theorem asymmetricMatchingPenniesPayoff_zero (a : Fin 2 → Fin 2) :
    asymmetricMatchingPenniesPayoff 0 a =
      if a 0 = 0 then (if a 1 = 0 then 4 else 2) else (if a 1 = 0 then 1 else 3) :=
  rfl

/-- Player $1$'s payoff evaluation in `asymmetricMatchingPenniesPayoff`. -/
@[simp, grind =]
theorem asymmetricMatchingPenniesPayoff_one (a : Fin 2 → Fin 2) :
    asymmetricMatchingPenniesPayoff 1 a =
      if a 0 = 0 then (if a 1 = 0 then 2 else 5) else (if a 1 = 0 then 3 else 2) :=
  rfl

/-- `asymmetricMatchingPenniesPayoff` is a shifted zero-sum two-player game. -/
theorem isTwoPlayerShiftedZeroSum_asymmetricMatchingPennies :
    IsTwoPlayerShiftedZeroSum asymmetricMatchingPenniesPayoff := by
  refine ⟨fun b ↦ if b = 0 then 1 else 2, fun a ↦ if a = 0 then 5 else 3, fun a ↦ ?_⟩
  have hfin2 (b : Fin 2) : b = 0 ∨ b = 1 := by
    rcases b with ⟨_ | _ | _, _⟩ <;> [left; right; exfalso] <;> first | rfl | omega
  rcases hfin2 (a 0) with ha0 | ha0 <;> rcases hfin2 (a 1) with ha1 | ha1 <;>
    simp [asymmetricMatchingPenniesPayoff_zero, asymmetricMatchingPenniesPayoff_one, ha0, ha1] <;>
    norm_num

/-- The non-uniform mixed strategy $(1/4, 3/4)$ on `Fin 2`. -/
noncomputable def asymQuarterSimplex : Convexity.StdSimplex ℝ (Fin 2) where
  weights := Finsupp.ofSupportFinite (fun b : Fin 2 ↦ if b = 0 then (1 / 4 : ℝ) else 3 / 4)
    (Set.toFinite _)
  nonneg b := by fin_cases b <;> norm_num
  total := by
    rw [Finsupp.sum_fintype _ _ (fun _ ↦ rfl)]
    simp only [Finsupp.ofSupportFinite_coe, Fin.sum_univ_two, Fin.isValue]
    norm_num

/-- Weight evaluation of `asymQuarterSimplex`. -/
@[simp]
theorem asymQuarterSimplex_weights (b : Fin 2) :
    asymQuarterSimplex.weights b = if b = 0 then (1 / 4 : ℝ) else 3 / 4 :=
  rfl

private lemma mixedPayoff_asym_zero_single (σ : Fin 2 → Convexity.StdSimplex ℝ (Fin 2))
    (b : Fin 2) :
    mixedPayoff asymmetricMatchingPenniesPayoff 0 (Function.update σ 0 (.single b)) =
      if b = 0 then 2 * (σ 1).weights 0 + 2 else 3 - 2 * (σ 1).weights 0 := by
  have h1 : Function.update σ 0 (.single b) =
      Function.update (Function.update σ 0 (.single b)) 1 (σ 1) := by ext k c; fin_cases k <;> simp
  rw [h1, mixedPayoff_update_any_eq_sum asymmetricMatchingPenniesPayoff 0 1, Fin.sum_univ_two]
  have hp (d : Fin 2) : Function.update (Function.update σ 0 (.single b)) 1 (.single d) =
      fun k : Fin 2 ↦ Convexity.StdSimplex.single (if k = 0 then b else d) := by
    ext k c; fin_cases k <;> simp
  rw [hp 0, hp 1, mixedPayoff_single, mixedPayoff_single]
  have htot := (σ 1).total_fin_two
  fin_cases b <;> simp [asymmetricMatchingPenniesPayoff_zero] <;> linarith

private lemma mixedPayoff_asym_one_single (σ : Fin 2 → Convexity.StdSimplex ℝ (Fin 2))
    (b : Fin 2) :
    mixedPayoff asymmetricMatchingPenniesPayoff 1 (Function.update σ 1 (.single b)) =
      if b = 0 then 3 - (σ 0).weights 0 else 3 * (σ 0).weights 0 + 2 := by
  have h0 : Function.update σ 1 (.single b) =
      Function.update (Function.update σ 1 (.single b)) 0 (σ 0) := by ext k c; fin_cases k <;> simp
  rw [h0, mixedPayoff_update_any_eq_sum asymmetricMatchingPenniesPayoff 1 0, Fin.sum_univ_two]
  have hp (d : Fin 2) : Function.update (Function.update σ 1 (.single b)) 0 (.single d) =
      fun k : Fin 2 ↦ Convexity.StdSimplex.single (if k = 0 then d else b) := by
    ext k c; fin_cases k <;> simp
  rw [hp 0, hp 1, mixedPayoff_single, mixedPayoff_single]
  have htot := (σ 0).total_fin_two
  fin_cases b <;> simp [asymmetricMatchingPenniesPayoff_one] <;> linarith

/-- **Unique interior mixed Nash equilibrium of `asymmetricMatchingPenniesPayoff`**: $\sigma$ is a
mixed Nash equilibrium if and only if both players play `asymQuarterSimplex` ($(1/4, 3/4)$). -/
theorem isMixedNashEquilibrium_asymmetricMatchingPennies_iff
    (σ : Fin 2 → Convexity.StdSimplex ℝ (Fin 2)) :
    IsMixedNashEquilibrium asymmetricMatchingPenniesPayoff σ ↔
      σ = fun _ ↦ asymQuarterSimplex := by
  constructor
  · intro h
    have hp0 := (σ 0).weights_nonneg 0; have hp1 := (σ 0).weights_nonneg 1
    have hptot := (σ 0).total_fin_two; have hq0 := (σ 1).weights_nonneg 0
    have hq1 := (σ 1).weights_nonneg 1; have hqtot := (σ 1).total_fin_two
    have hq_quarter : (σ 1).weights 0 = 1 / 4 := by
      rcases lt_trichotomy ((σ 1).weights 0) (1 / 4) with hlt | heq | hgt
      · have hp0_zero : (σ 0).weights 0 = 0 := by
          by_contra hp0_ne
          have hind := isMixedNashEquilibrium_iff_support.mp h 0 0 1
            (lt_of_le_of_ne hp0 (Ne.symm hp0_ne))
          rw [mixedPayoff_asym_zero_single, mixedPayoff_asym_zero_single] at hind
          simp only [↓reduceIte, one_ne_zero] at hind; linarith
        have h1 := isMixedNashEquilibrium_iff_support.mp h 1 1 0 (by linarith)
        rw [mixedPayoff_asym_one_single, mixedPayoff_asym_one_single] at h1
        simp only [one_ne_zero, ↓reduceIte] at h1; linarith
      · exact heq
      · have hp1_zero : (σ 0).weights 1 = 0 := by
          by_contra hp1_ne
          have hind := isMixedNashEquilibrium_iff_support.mp h 0 1 0
            (lt_of_le_of_ne hp1 (Ne.symm hp1_ne))
          rw [mixedPayoff_asym_zero_single, mixedPayoff_asym_zero_single] at hind
          simp only [one_ne_zero, ↓reduceIte] at hind; linarith
        have h1 := isMixedNashEquilibrium_iff_support.mp h 1 0 1 (by linarith)
        rw [mixedPayoff_asym_one_single, mixedPayoff_asym_one_single] at h1
        simp only [↓reduceIte, one_ne_zero] at h1; linarith
    have hp_quarter : (σ 0).weights 0 = 1 / 4 := by
      rcases lt_trichotomy ((σ 0).weights 0) (1 / 4) with hlt | heq | hgt
      · have h1 := isMixedNashEquilibrium_iff_support.mp h 1 1 0 (by linarith)
        rw [mixedPayoff_asym_one_single, mixedPayoff_asym_one_single] at h1
        simp only [one_ne_zero, ↓reduceIte] at h1; linarith
      · exact heq
      · have h1 := isMixedNashEquilibrium_iff_support.mp h 1 0 1 (by linarith)
        rw [mixedPayoff_asym_one_single, mixedPayoff_asym_one_single] at h1
        simp only [↓reduceIte, one_ne_zero] at h1; linarith
    ext i b; fin_cases i <;> fin_cases b <;> simp <;> linarith
  · rintro rfl; rw [isMixedNashEquilibrium_iff_support]; intro i a b _; fin_cases i
    · change mixedPayoff asymmetricMatchingPenniesPayoff 0 (Function.update _ 0 (.single b)) ≤
        mixedPayoff asymmetricMatchingPenniesPayoff 0 (Function.update _ 0 (.single a))
      rw [mixedPayoff_asym_zero_single, mixedPayoff_asym_zero_single, asymQuarterSimplex_weights]
      fin_cases a <;> fin_cases b <;> norm_num
    · change mixedPayoff asymmetricMatchingPenniesPayoff 1 (Function.update _ 1 (.single b)) ≤
        mixedPayoff asymmetricMatchingPenniesPayoff 1 (Function.update _ 1 (.single a))
      rw [mixedPayoff_asym_one_single, mixedPayoff_asym_one_single, asymQuarterSimplex_weights]
      fin_cases a <;> fin_cases b <;> norm_num

/-- Positive attracting mutation limit witness on shifted asymmetric Matching Pennies at
`ofStdSimplex (fun _ ↦ asymQuarterSimplex)` ($(1/4, 3/4)$ for each player). -/
theorem isAttractingMutationLimit_asymmetricMatchingPennies :
    IsAttractingMutationLimit asymmetricMatchingPenniesPayoff
      (ofStdSimplex (fun _ : Fin 2 ↦ asymQuarterSimplex)) :=
  isAttractingMutationLimit_of_unique_interior_nash_twoPlayerShiftedZeroSum
    isTwoPlayerShiftedZeroSum_asymmetricMatchingPennies
    ⟨ofStdSimplex_mem_jointSimplex _, fun _ h ↦ by fin_cases h <;> simp⟩
    fun τ hτ ↦ (isMixedNashEquilibrium_asymmetricMatchingPennies_iff τ).mp hτ

/-- Non-equilibrium witness: in shifted asymmetric Matching Pennies, the uniform strategy profile
`uniformJointSimplex (fun _ ↦ Fin 2)` is not a locally attracting mutation limit. -/
theorem not_isLocallyAttractingMutationLimit_uniform_asymmetricMatchingPennies :
    ¬ IsLocallyAttractingMutationLimit asymmetricMatchingPenniesPayoff
      (uniformJointSimplex (fun _ : Fin 2 ↦ Fin 2)) := by
  intro hlim
  rw [← ofStdSimplex_barycenter_eq (fun _ : Fin 2 ↦ Fin 2)] at hlim
  have hnash := isMixedNashEquilibrium_of_isLocallyAttractingMutationLimit hlim
  have heq := (isMixedNashEquilibrium_asymmetricMatchingPennies_iff _).mp hnash
  have h0 : (Convexity.StdSimplex.barycenter : Convexity.StdSimplex ℝ (Fin 2)).weights 0 =
      asymQuarterSimplex.weights 0 := congrArg (fun σ ↦ (σ 0).weights 0) heq
  rw [Convexity.StdSimplex.weights_barycenter_apply, asymQuarterSimplex_weights] at h0
  norm_num at h0

/-- Nontrivial positive witness for `IsAttractingMutationLimit` on shifted asymmetric Matching
Pennies. -/
theorem exists_nontrivial_isAttractingMutationLimit :
    ∃ (n m : ℕ) (u : Fin n → (Fin n → Fin (m + 1)) → ℝ)
      (xstar : Fin n → Fin (m + 1) → ℝ),
      Nontrivial (Fin n) ∧ Nontrivial (Fin (m + 1)) ∧
        xstar ∈ JointSimplexInterior (fun _ ↦ Fin (m + 1)) ∧
        IsAttractingMutationLimit u xstar :=
  ⟨2, 1, asymmetricMatchingPenniesPayoff, ofStdSimplex (fun _ : Fin 2 ↦ asymQuarterSimplex),
    inferInstance, inferInstance,
    ⟨ofStdSimplex_mem_jointSimplex _, fun _ h ↦ by fin_cases h <;> simp⟩,
    isAttractingMutationLimit_asymmetricMatchingPennies⟩

/-- Nontrivial negative witness for `IsLocallyAttractingMutationLimit` on an interior non-Nash
profile. -/
theorem exists_nontrivial_not_isLocallyAttractingMutationLimit :
    ∃ (n m : ℕ) (u : Fin n → (Fin n → Fin (m + 1)) → ℝ)
      (xstar : Fin n → Fin (m + 1) → ℝ),
      Nontrivial (Fin n) ∧ Nontrivial (Fin (m + 1)) ∧
        xstar ∈ JointSimplexInterior (fun _ ↦ Fin (m + 1)) ∧
        ¬ IsLocallyAttractingMutationLimit u xstar :=
  ⟨2, 1, asymmetricMatchingPenniesPayoff, uniformJointSimplex (fun _ : Fin 2 ↦ Fin 2),
    inferInstance, inferInstance, uniformJointSimplex_mem_interior _,
    not_isLocallyAttractingMutationLimit_uniform_asymmetricMatchingPennies⟩

end ConcreteWitnesses

end GameTheory

end
