module

public import Mathlib.Algebra.BigOperators.Group.Finset.Defs

import Mathlib.Algebra.BigOperators.Group.Finset.Basic

/-!
# Non-Autonomous Sequential Propagators and Parareal Predictor–Corrector Iteration

This module develops the discrete algebraic and finite-horizon theory of non-autonomous sequential
slice propagators, slicewise discrete Picard prefix-sum operators, and abstract parareal
predictor–corrector iterations:
1. **Non-autonomous sequential propagators (`seqTraj`, `IsSeqTrajOn`)**: recursive trajectory
   rollout over arbitrary state types, finite-horizon characterization on `{0, ..., N}`, horizon
   restriction, orbitwise and pointwise propagator congruence, non-autonomous cocycle (horizon
   splitting) identity, autonomous iterate specialization, intertwining equivariance, and
   non-vacuity and non-tautology witnesses.
2. **Slicewise discrete Picard operators (`discretePicardStep`)**: equivalence between horizontal
   additive slice recurrences and vertical prefix sums on commutative additive monoids, bi-iterative
   Picard recurrence equivalence, and cumulative telescoping differences on commutative additive
   groups.
3. **Parareal predictor–corrector iteration (`pararealStep`, `pararealIter`,
   `IsPararealFixedPointOn`)**: corrected coarse rollout representation, exact-coarse and
   identity-predictor specializations (recovering `discretePicardStep` for additive increments),
   unconditional coarse-propagator cancellation at fixed points, prefix exactness propagation, and
   unconditional exact finite-step convergence in at most `N` sweeps on commutative additive groups.

## Main declarations

- `seqTraj`, `IsSeqTrajOn`, `discretePicardStep`: non-autonomous sequential rollout, finite-horizon
  sequential trajectory predicate, and discrete slicewise Picard prefix-sum operator.
- `isSeqTrajOn_iff_eq_seqTraj`, `seqTraj_congr`, `seqTraj_add`, `seqTraj_const_eq_iterate`,
  `map_seqTraj`, `additive_recurrence_iff_eq_add_sum`,
  `slice_recurrence_iff_eq_discretePicardStep`, `add_sum_range_sub_eq_add_sub`: finite-horizon
  uniqueness, cocycle splitting, intertwining, and equivalence of horizontal recurrences with
  vertical slice sums.
- `pararealStep`, `pararealIter`, `IsPararealFixedPointOn`: parareal predictor–corrector sweep,
  multi-sweep iterate family, and finite-horizon fixed-point predicate.
- `pararealStep_id_add_eq_discretePicardStep`, `isPararealFixedPointOn_iff_isSeqTrajOn`,
  `isPararealFixedPointOn_iff_eq_seqTraj`, `pararealStep_eq_self_iff`: Picard recovery under the
  identity coarse predictor and unconditional fixed-point characterizations independent of `G`.
- `pararealStep_eq_seqTraj_of_le`, `pararealIter_eq_seqTraj_of_le`,
  `pararealIter_eq_seqTraj_of_horizon`, `isPararealFixedPointOn_pararealIter`,
  `pararealIter_succ_eq_seqTraj_of_le`: prefix exactness propagation and exact finite-step
  convergence to `seqTraj`.
-/

public section

section SequentialPropagators

variable {X Y : Type*}

/-- Non-autonomous sequential rollout trajectory starting at $y_0 \in X$ and evolving under slice
propagators $\Phi_n : X \to X$ via $\mathcal{T}_\Phi(y_0)(0) = y_0$ and
$\mathcal{T}_\Phi(y_0)(n + 1) = \Phi_n(\mathcal{T}_\Phi(y_0)(n))$. -/
@[expose] def seqTraj (Φ : ℕ → X → X) (y₀ : X) : ℕ → X
  | 0 => y₀
  | n + 1 => Φ n (seqTraj Φ y₀ n)

/-- Equational unfolding of `seqTraj` at slice index $n \in \mathbb{N}$. -/
lemma seqTraj_def (Φ : ℕ → X → X) (y₀ : X) (n : ℕ) :
    seqTraj Φ y₀ n =
      match n with
      | 0 => y₀
      | m + 1 => Φ m (seqTraj Φ y₀ m) := by
  cases n <;> rfl

/-- Initial condition $\mathcal{T}_\Phi(y_0)(0) = y_0$ of `seqTraj`. -/
@[simp, grind =]
lemma seqTraj_zero (Φ : ℕ → X → X) (y₀ : X) : seqTraj Φ y₀ 0 = y₀ := rfl

/-- One-step recurrence $\mathcal{T}_\Phi(y_0)(n + 1) = \Phi_n(\mathcal{T}_\Phi(y_0)(n))$ of
`seqTraj`. -/
@[simp, grind =]
lemma seqTraj_succ (Φ : ℕ → X → X) (y₀ : X) (n : ℕ) :
    seqTraj Φ y₀ (n + 1) = Φ n (seqTraj Φ y₀ n) := rfl

/-- Finite-horizon sequential trajectory predicate on $\{0, \dots, N\}$: a sequence
$y : \mathbb{N} \to X$ starts at $y(0) = y_0$ and satisfies $y(n + 1) = \Phi_n(y(n))$ for every
slice index $n < N$. -/
@[expose] def IsSeqTrajOn (Φ : ℕ → X → X) (y₀ : X) (N : ℕ) (y : ℕ → X) : Prop :=
  y 0 = y₀ ∧ ∀ n < N, y (n + 1) = Φ n (y n)

/-- Definitional unfolding of `IsSeqTrajOn`. -/
lemma isSeqTrajOn_def (Φ : ℕ → X → X) (y₀ : X) (N : ℕ) (y : ℕ → X) :
    IsSeqTrajOn Φ y₀ N y = (y 0 = y₀ ∧ ∀ n < N, y (n + 1) = Φ n (y n)) := rfl

/-- Unfolding characterization of `IsSeqTrajOn`. -/
@[grind =]
lemma isSeqTrajOn_iff (Φ : ℕ → X → X) (y₀ : X) (N : ℕ) (y : ℕ → X) :
    IsSeqTrajOn Φ y₀ N y ↔ y 0 = y₀ ∧ ∀ n < N, y (n + 1) = Φ n (y n) := Iff.rfl

/-- Initial-value projection $y(0) = y_0$ from `IsSeqTrajOn`. -/
lemma IsSeqTrajOn.zero {Φ : ℕ → X → X} {y₀ : X} {N : ℕ} {y : ℕ → X}
    (hy : IsSeqTrajOn Φ y₀ N y) : y 0 = y₀ := hy.1

/-- One-step transition projection $y(n + 1) = \Phi_n(y(n))$ for $n < N$ from `IsSeqTrajOn`. -/
lemma IsSeqTrajOn.succ {Φ : ℕ → X → X} {y₀ : X} {N : ℕ} {y : ℕ → X}
    (hy : IsSeqTrajOn Φ y₀ N y) {n : ℕ} (hn : n < N) : y (n + 1) = Φ n (y n) := hy.2 n hn

/-- The sequential rollout `seqTraj` satisfies `IsSeqTrajOn` on every finite horizon $N$. -/
lemma isSeqTrajOn_seqTraj (Φ : ℕ → X → X) (y₀ : X) (N : ℕ) :
    IsSeqTrajOn Φ y₀ N (seqTraj Φ y₀) :=
  ⟨rfl, fun _ _ ↦ rfl⟩

/-- Any sequence satisfying `IsSeqTrajOn` on $\{0, \dots, N\}$ agrees pointwise with `seqTraj` for
all $n \le N$. -/
theorem IsSeqTrajOn.eq_seqTraj {Φ : ℕ → X → X} {y₀ : X} {N : ℕ} {y : ℕ → X}
    (hy : IsSeqTrajOn Φ y₀ N y) {n : ℕ} (hn : n ≤ N) :
    y n = seqTraj Φ y₀ n := by
  induction n with
  | zero => exact hy.zero
  | succ n ih =>
    rw [hy.succ (Nat.lt_of_succ_le hn), ih (Nat.le_of_succ_le hn), seqTraj_succ]

/-- A sequence $y : \mathbb{N} \to X$ satisfies `IsSeqTrajOn` on $\{0, \dots, N\}$ if and only if
$y(n) = \mathcal{T}_\Phi(y_0)(n)$ for every $n \le N$. -/
theorem isSeqTrajOn_iff_eq_seqTraj (Φ : ℕ → X → X) (y₀ : X) (N : ℕ) (y : ℕ → X) :
    IsSeqTrajOn Φ y₀ N y ↔ ∀ n ≤ N, y n = seqTraj Φ y₀ n := by
  refine ⟨fun hy n hn ↦ hy.eq_seqTraj hn, fun h ↦ ⟨h 0 (Nat.zero_le N), fun n hn ↦ ?_⟩⟩
  rw [h (n + 1) (Nat.succ_le_of_lt hn), h n (Nat.le_of_lt hn), seqTraj_succ]

/-- Restriction of `IsSeqTrajOn` from horizon $N$ to any shorter horizon $M \le N$. -/
lemma IsSeqTrajOn.mono {Φ : ℕ → X → X} {y₀ : X} {M N : ℕ} {y : ℕ → X}
    (hMN : M ≤ N) (hy : IsSeqTrajOn Φ y₀ N y) :
    IsSeqTrajOn Φ y₀ M y :=
  ⟨hy.zero, fun _ hn ↦ hy.succ (lt_of_lt_of_le hn hMN)⟩

/-- On any nonempty state type $X$, every family of slice propagators $\Phi$ and horizon $N$ admit
an initial state $y_0$ and a trajectory satisfying `IsSeqTrajOn` on $\{0, \dots, N\}$. -/
theorem exists_isSeqTrajOn [Nonempty X] (Φ : ℕ → X → X) (N : ℕ) :
    ∃ (y₀ : X) (y : ℕ → X), IsSeqTrajOn Φ y₀ N y :=
  let ⟨y₀⟩ := ‹Nonempty X›
  ⟨y₀, seqTraj Φ y₀, isSeqTrajOn_seqTraj Φ y₀ N⟩

/-- On any nontrivial state type $X$, for every family of slice propagators $\Phi$, initial state
$y_0 \in X$, and horizon $N \in \mathbb{N}$, there exists a sequence $y : \mathbb{N} \to X$ that
does not satisfy `IsSeqTrajOn` on $\{0, \dots, N\}$. -/
theorem exists_not_isSeqTrajOn [Nontrivial X] (Φ : ℕ → X → X) (y₀ : X) (N : ℕ) :
    ∃ y : ℕ → X, ¬ IsSeqTrajOn Φ y₀ N y := by
  obtain ⟨z, hz⟩ := exists_ne y₀
  exact ⟨fun _ ↦ z, fun h ↦ hz h.zero⟩

/-- Trajectory congruence along the realized orbit: if $\Phi_1$ and $\Phi_2$ agree on
$\mathcal{T}_{\Phi_1}(y_0)(n)$ for all $n < N$, then their sequential rollouts agree on
$\{0, \dots, N\}$. -/
theorem seqTraj_congr {Φ₁ Φ₂ : ℕ → X → X} {y₀ : X} {N : ℕ}
    (h : ∀ n < N, Φ₁ n (seqTraj Φ₁ y₀ n) = Φ₂ n (seqTraj Φ₁ y₀ n)) {n : ℕ} (hn : n ≤ N) :
    seqTraj Φ₁ y₀ n = seqTraj Φ₂ y₀ n := by
  induction n with
  | zero => rfl
  | succ n ih =>
    have hn_lt : n < N := Nat.lt_of_succ_le hn
    rw [seqTraj_succ, h n hn_lt, ih (Nat.le_of_lt hn_lt), seqTraj_succ]

/-- Pointwise propagator congruence on slices $n < N$ implies trajectory equality on
$\{0, \dots, N\}$. -/
lemma seqTraj_congr_fun {Φ₁ Φ₂ : ℕ → X → X} {y₀ : X} {N : ℕ}
    (h : ∀ n < N, ∀ x : X, Φ₁ n x = Φ₂ n x) {n : ℕ} (hn : n ≤ N) :
    seqTraj Φ₁ y₀ n = seqTraj Φ₂ y₀ n :=
  seqTraj_congr (fun k hk ↦ h k hk _) hn

/-- Non-autonomous cocycle (horizon-splitting) identity for `seqTraj`: evolving for $m + n$ slices
equals evolving for $m$ slices and then evolving for $n$ shifted slices $k \mapsto \Phi_{m+k}$. -/
theorem seqTraj_add (Φ : ℕ → X → X) (y₀ : X) (m n : ℕ) :
    seqTraj Φ y₀ (m + n) = seqTraj (fun k ↦ Φ (m + k)) (seqTraj Φ y₀ m) n := by
  induction n with
  | zero => rfl
  | succ n ih => rw [Nat.add_succ, seqTraj_succ, ih, seqTraj_succ]

/-- Autonomous specialization: for a time-independent propagator $\varphi : X \to X$, `seqTraj`
coincides with $n$-fold function iteration $\varphi^{[n]}(y_0)$. -/
theorem seqTraj_const_eq_iterate (φ : X → X) (y₀ : X) (n : ℕ) :
    seqTraj (fun _ ↦ φ) y₀ n = φ^[n] y₀ := by
  induction n with
  | zero => rfl
  | succ n ih => rw [seqTraj_succ, ih, Function.iterate_succ_apply']

/-- Stationary specialization: when every slice propagator is the identity map, `seqTraj` remains
constant at $y_0$. -/
@[simp]
lemma seqTraj_id (y₀ : X) (n : ℕ) : seqTraj (fun _ ↦ id) y₀ n = y₀ := by
  rw [seqTraj_const_eq_iterate, Function.iterate_id, id_eq]

/-- Equivariance of `seqTraj` under a map $e : X \to Y$ intertwining slice propagators $\Phi_n$
and $\Psi_n$. -/
theorem map_seqTraj (e : X → Y) (Φ : ℕ → X → X) (Ψ : ℕ → Y → Y) (y₀ : X)
    (h : ∀ n x, e (Φ n x) = Ψ n (e x)) (n : ℕ) :
    e (seqTraj Φ y₀ n) = seqTraj Ψ (e y₀) n := by
  induction n with
  | zero => rfl
  | succ n ih => rw [seqTraj_succ, h, ih, seqTraj_succ]

end SequentialPropagators

section SlicewisePicardMonoid

variable {X : Type*} [AddCommMonoid X]

/-- Discrete slicewise Picard prefix-sum operator on a commutative additive monoid $X$, mapping an
iterate sequence $y : \mathbb{N} \to X$ to $y_0 + \sum_{j=0}^{n-1} \Delta_j(y(j))$. -/
@[expose] def discretePicardStep (Δ : ℕ → X → X) (y₀ : X) (y : ℕ → X) (n : ℕ) : X :=
  y₀ + ∑ j ∈ Finset.range n, Δ j (y j)

/-- Function-level unfolding of `discretePicardStep`. -/
lemma discretePicardStep_def (Δ : ℕ → X → X) (y₀ : X) (y : ℕ → X) :
    discretePicardStep Δ y₀ y = fun n ↦ y₀ + ∑ j ∈ Finset.range n, Δ j (y j) := rfl

/-- Pointwise evaluation of `discretePicardStep` at node $n \in \mathbb{N}$. -/
@[simp, grind =]
lemma discretePicardStep_apply (Δ : ℕ → X → X) (y₀ : X) (y : ℕ → X) (n : ℕ) :
    discretePicardStep Δ y₀ y n = y₀ + ∑ j ∈ Finset.range n, Δ j (y j) := rfl

/-- At node $n = 0$, `discretePicardStep` evaluates to $y_0$. -/
lemma discretePicardStep_zero (Δ : ℕ → X → X) (y₀ : X) (y : ℕ → X) :
    discretePicardStep Δ y₀ y 0 = y₀ := by
  simp only [discretePicardStep_apply, Finset.range_zero, Finset.sum_empty, add_zero]

/-- Horizontal one-step recurrence for `discretePicardStep`: advancing from $n$ to $n + 1$ adds the
slice increment $\Delta_n(y(n))$. -/
lemma discretePicardStep_succ (Δ : ℕ → X → X) (y₀ : X) (y : ℕ → X) (n : ℕ) :
    discretePicardStep Δ y₀ y (n + 1) = discretePicardStep Δ y₀ y n + Δ n (y n) := by
  simp only [discretePicardStep_apply, Finset.sum_range_succ, add_assoc]

/-- Sequential rollout of state-independent additive slice increments $x \mapsto x + d(j)$ equals
the prefix sum $y_0 + \sum_{j=0}^{n-1} d(j)$. -/
theorem seqTraj_add_const (d : ℕ → X) (y₀ : X) (n : ℕ) :
    seqTraj (fun j x ↦ x + d j) y₀ n = y₀ + ∑ j ∈ Finset.range n, d j := by
  induction n with
  | zero => simp only [seqTraj_zero, Finset.range_zero, Finset.sum_empty, add_zero]
  | succ n ih => rw [seqTraj_succ, ih, Finset.sum_range_succ, add_assoc]

/-- Equivalence between a horizontal additive recurrence $y(0) = y_0$, $y(n + 1) = y(n) + d(n)$ for
$n < N$ and the prefix-sum representation $y(n) = y_0 + \sum_{j=0}^{n-1} d(j)$ for $n \le N$. -/
theorem additive_recurrence_iff_eq_add_sum (d : ℕ → X) (y₀ : X) (N : ℕ) (y : ℕ → X) :
    (y 0 = y₀ ∧ ∀ n < N, y (n + 1) = y n + d n) ↔
      ∀ n ≤ N, y n = y₀ + ∑ j ∈ Finset.range n, d j := by
  rw [← isSeqTrajOn_iff (fun j x ↦ x + d j) y₀ N y, isSeqTrajOn_iff_eq_seqTraj]
  exact forall₂_congr fun n _ ↦ by rw [seqTraj_add_const]

/-- Sequential propagation of the horizontal slice increment $x \mapsto x + \Delta_j(y(j))$
coincides pointwise with `discretePicardStep`. -/
theorem seqTraj_add_slice_eq_discretePicardStep (Δ : ℕ → X → X) (y₀ : X) (y : ℕ → X) (n : ℕ) :
    seqTraj (fun j x ↦ x + Δ j (y j)) y₀ n = discretePicardStep Δ y₀ y n :=
  seqTraj_add_const (fun j ↦ Δ j (y j)) y₀ n

/-- Equivalence between the horizontal bi-iterative Picard recurrence $y(0) = y_0$,
$y(n + 1) = y(n) + \Delta_n(y_{\mathrm{prev}}(n))$ ($n < N$) and the vertical prefix-sum operator
`discretePicardStep` on $\{0, \dots, N\}$. -/
theorem slice_recurrence_iff_eq_discretePicardStep (Δ : ℕ → X → X) (y₀ : X) (N : ℕ)
    (yPrev y : ℕ → X) :
    (y 0 = y₀ ∧ ∀ n < N, y (n + 1) = y n + Δ n (yPrev n)) ↔
      ∀ n ≤ N, y n = discretePicardStep Δ y₀ yPrev n :=
  additive_recurrence_iff_eq_add_sum (fun j ↦ Δ j (yPrev j)) y₀ N y

end SlicewisePicardMonoid

section PararealPredictorCorrector

variable {X : Type*} [AddCommGroup X]

/-- Telescoping decomposition of cumulative increments on a commutative additive group: adding
adjacent slice differences $I(j + 1) - I(j)$ over $0 \le j < n$ recovers $y_0 + (I(n) - I(0))$. -/
theorem add_sum_range_sub_eq_add_sub (y₀ : X) (I : ℕ → X) (n : ℕ) :
    y₀ + ∑ j ∈ Finset.range n, (I (j + 1) - I j) = y₀ + (I n - I 0) := by
  rw [Finset.sum_range_sub]

/-- Single parareal predictor–corrector sweep $\Pi_{G, F, y_0}(y)$ on a commutative additive group
$X$ with coarse slice propagators $G_n : X \to X$, fine slice propagators $F_n : X \to X$, initial
state $y_0 \in X$, and iterate sequence $y : \mathbb{N} \to X$, defined recursively by
$z(0) = y_0$ and $z(n + 1) = G_n(z(n)) + (F_n(y(n)) - G_n(y(n)))$. -/
@[expose] def pararealStep (G F : ℕ → X → X) (y₀ : X) (y : ℕ → X) : ℕ → X
  | 0 => y₀
  | n + 1 => G n (pararealStep G F y₀ y n) + (F n (y n) - G n (y n))

/-- Equational unfolding of `pararealStep` at slice index $n \in \mathbb{N}$. -/
lemma pararealStep_def (G F : ℕ → X → X) (y₀ : X) (y : ℕ → X) (n : ℕ) :
    pararealStep G F y₀ y n =
      match n with
      | 0 => y₀
      | m + 1 => G m (pararealStep G F y₀ y m) + (F m (y m) - G m (y m)) := by
  cases n <;> rfl

/-- Initial value $\Pi_{G, F, y_0}(y)(0) = y_0$ of `pararealStep`. -/
@[simp, grind =]
lemma pararealStep_zero (G F : ℕ → X → X) (y₀ : X) (y : ℕ → X) :
    pararealStep G F y₀ y 0 = y₀ := rfl

/-- Predictor–corrector recurrence
$\Pi_{G, F, y_0}(y)(n + 1) = G_n(\Pi_{G, F, y_0}(y)(n)) + (F_n(y(n)) - G_n(y(n)))$ of
`pararealStep`. -/
@[simp, grind =]
lemma pararealStep_succ (G F : ℕ → X → X) (y₀ : X) (y : ℕ → X) (n : ℕ) :
    pararealStep G F y₀ y (n + 1) = G n (pararealStep G F y₀ y n) + (F n (y n) - G n (y n)) := rfl

/-- Parareal iterate family $y^k : \mathbb{N} \to X$ starting from an initial guess sequence
$y^0 = y_{\mathrm{init}}$ and applying `pararealStep` at each outer sweep $k$. -/
@[expose] def pararealIter (G F : ℕ → X → X) (y₀ : X) (yInit : ℕ → X) : ℕ → ℕ → X
  | 0 => yInit
  | k + 1 => pararealStep G F y₀ (pararealIter G F y₀ yInit k)

/-- Equational unfolding of `pararealIter` at outer iteration $k \in \mathbb{N}$. -/
lemma pararealIter_def (G F : ℕ → X → X) (y₀ : X) (yInit : ℕ → X) (k : ℕ) :
    pararealIter G F y₀ yInit k =
      match k with
      | 0 => yInit
      | m + 1 => pararealStep G F y₀ (pararealIter G F y₀ yInit m) := by
  cases k <;> rfl

/-- Zeroth iterate of `pararealIter` equals the initial guess sequence $y_{\mathrm{init}}$. -/
@[simp, grind =]
lemma pararealIter_zero (G F : ℕ → X → X) (y₀ : X) (yInit : ℕ → X) :
    pararealIter G F y₀ yInit 0 = yInit := rfl

/-- Successor iterate of `pararealIter` applies `pararealStep` to the previous iterate. -/
@[simp, grind =]
lemma pararealIter_succ (G F : ℕ → X → X) (y₀ : X) (yInit : ℕ → X) (k : ℕ) :
    pararealIter G F y₀ yInit (k + 1) = pararealStep G F y₀ (pararealIter G F y₀ yInit k) := rfl

/-- Finite-horizon parareal fixed-point predicate on $\{0, \dots, N\}$: `pararealStep` fixes $y$
at every node $n \le N$. -/
@[expose] def IsPararealFixedPointOn (G F : ℕ → X → X) (y₀ : X) (N : ℕ) (y : ℕ → X) : Prop :=
  ∀ n ≤ N, pararealStep G F y₀ y n = y n

/-- Definitional unfolding of `IsPararealFixedPointOn`. -/
lemma isPararealFixedPointOn_def (G F : ℕ → X → X) (y₀ : X) (N : ℕ) (y : ℕ → X) :
    IsPararealFixedPointOn G F y₀ N y = (∀ n ≤ N, pararealStep G F y₀ y n = y n) := rfl

/-- Unfolding characterization of `IsPararealFixedPointOn`. -/
@[grind =]
lemma isPararealFixedPointOn_iff (G F : ℕ → X → X) (y₀ : X) (N : ℕ) (y : ℕ → X) :
    IsPararealFixedPointOn G F y₀ N y ↔ ∀ n ≤ N, pararealStep G F y₀ y n = y n := Iff.rfl

/-- Expresses `pararealStep` as the sequential rollout `seqTraj` of the defect-corrected coarse
propagator $z \mapsto G_n(z) + (F_n(y(n)) - G_n(y(n)))$. -/
theorem pararealStep_eq_seqTraj (G F : ℕ → X → X) (y₀ : X) (y : ℕ → X) :
    pararealStep G F y₀ y = seqTraj (fun n z ↦ G n z + (F n (y n) - G n (y n))) y₀ := by
  ext n
  induction n with
  | zero => rfl
  | succ n ih => rw [pararealStep_succ, ih, seqTraj_succ]

/-- Expresses the $k$-th parareal iterate as the $k$-fold function iterate of `pararealStep`. -/
theorem pararealIter_eq_iterate (G F : ℕ → X → X) (y₀ : X) (yInit : ℕ → X) (k : ℕ) :
    pararealIter G F y₀ yInit k = (pararealStep G F y₀)^[k] yInit := by
  induction k with
  | zero => rfl
  | succ k ih => rw [pararealIter_succ, ih, Function.iterate_succ_apply']

/-- Every positive parareal iterate $y^{k+1}$ satisfies $y^{k+1}(0) = y_0$ regardless of the
initial guess sequence $y_{\mathrm{init}}$. -/
lemma pararealIter_succ_zero (G F : ℕ → X → X) (y₀ : X) (yInit : ℕ → X) (k : ℕ) :
    pararealIter G F y₀ yInit (k + 1) 0 = y₀ := rfl

/-- Exact-coarse specialization: when $G = F$, a single `pararealStep` produces the exact fine
rollout `seqTraj` at every node $n \in \mathbb{N}$. -/
@[simp]
theorem pararealStep_self (F : ℕ → X → X) (y₀ : X) (y : ℕ → X) (n : ℕ) :
    pararealStep F F y₀ y n = seqTraj F y₀ n := by
  induction n with
  | zero => rfl
  | succ n ih => rw [pararealStep_succ, sub_self, add_zero, ih, seqTraj_succ]

/-- Identity coarse predictor specialization ($G_n = \mathrm{id}_X$): `pararealStep` reduces to the
prefix sum $y_0 + \sum_{j=0}^{n-1} (F_j(y(j)) - y(j))$. -/
theorem pararealStep_id_eq_add_sum (F : ℕ → X → X) (y₀ : X) (y : ℕ → X) (n : ℕ) :
    pararealStep (fun _ ↦ id) F y₀ y n = y₀ + ∑ j ∈ Finset.range n, (F j (y j) - y j) := by
  rw [pararealStep_eq_seqTraj]
  simpa only [id_eq] using seqTraj_add_const (fun j ↦ F j (y j) - y j) y₀ n

/-- For a fine propagator in additive increment form $F_j(x) = x + \Delta_j(x)$, `pararealStep`
with the identity coarse predictor recovers `discretePicardStep` identically. -/
theorem pararealStep_id_add_eq_discretePicardStep (Δ : ℕ → X → X) (y₀ : X) (y : ℕ → X) (n : ℕ) :
    pararealStep (fun _ ↦ id) (fun j x ↦ x + Δ j x) y₀ y n = discretePicardStep Δ y₀ y n := by
  rw [pararealStep_id_eq_add_sum, discretePicardStep_apply]
  congr 1
  exact Finset.sum_congr rfl fun j _ ↦ add_sub_cancel_left (y j) (Δ j (y j))

/-- Finite-horizon coarse-propagator cancellation: `pararealStep` fixes $y$ on $\{0, \dots, N\}$
if and only if $y(0) = y_0$ and $y(n + 1) = F_n(y(n))$ for all $n < N$, completely independent of
the coarse propagator $G$. -/
theorem pararealStep_eq_iff_rec_on (G F : ℕ → X → X) (y₀ : X) (N : ℕ) (y : ℕ → X) :
    (∀ n ≤ N, pararealStep G F y₀ y n = y n) ↔ (y 0 = y₀ ∧ ∀ n < N, y (n + 1) = F n (y n)) := by
  constructor
  · intro h
    refine ⟨(h 0 (Nat.zero_le N)).symm, fun n hn ↦ ?_⟩
    have hn1 := h (n + 1) (Nat.succ_le_of_lt hn)
    rw [pararealStep_succ, h n (Nat.le_of_lt hn), add_sub_cancel] at hn1
    exact hn1.symm
  · rintro ⟨h0, hstep⟩ n hn
    induction n with
    | zero => exact h0.symm
    | succ n ih =>
      rw [pararealStep_succ, ih (Nat.le_of_succ_le hn), add_sub_cancel,
        hstep n (Nat.lt_of_succ_le hn)]

/-- `IsPararealFixedPointOn` on $\{0, \dots, N\}$ is equivalent to `IsSeqTrajOn` for the fine
propagator $F$, independently of the coarse propagator $G$. -/
theorem isPararealFixedPointOn_iff_isSeqTrajOn (G F : ℕ → X → X) (y₀ : X) (N : ℕ) (y : ℕ → X) :
    IsPararealFixedPointOn G F y₀ N y ↔ IsSeqTrajOn F y₀ N y :=
  pararealStep_eq_iff_rec_on G F y₀ N y

/-- `IsPararealFixedPointOn` holds on $\{0, \dots, N\}$ if and only if $y$ agrees with the fine
sequential rollout `seqTraj` on $\{0, \dots, N\}$. -/
theorem isPararealFixedPointOn_iff_eq_seqTraj (G F : ℕ → X → X) (y₀ : X) (N : ℕ) (y : ℕ → X) :
    IsPararealFixedPointOn G F y₀ N y ↔ ∀ n ≤ N, y n = seqTraj F y₀ n :=
  (isPararealFixedPointOn_iff_isSeqTrajOn G F y₀ N y).trans (isSeqTrajOn_iff_eq_seqTraj F y₀ N y)

/-- Global fixed-point characterization on $\mathbb{N}$: $\Pi_{G, F, y_0}(y) = y$ if and only if
$y = \mathcal{T}_F(y_0)$. -/
theorem pararealStep_eq_self_iff (G F : ℕ → X → X) (y₀ : X) (y : ℕ → X) :
    pararealStep G F y₀ y = y ↔ y = seqTraj F y₀ := by
  constructor
  · intro h
    ext n
    have hfp : IsPararealFixedPointOn G F y₀ n y := fun m _ ↦ congr_fun h m
    exact (isPararealFixedPointOn_iff_eq_seqTraj G F y₀ n y).mp hfp n le_rfl
  · rintro rfl
    ext n
    exact (isPararealFixedPointOn_iff_eq_seqTraj G F y₀ n (seqTraj F y₀)).mpr
      (fun _ _ ↦ rfl) n le_rfl

/-- The fine sequential trajectory `seqTraj` is a parareal fixed point on every finite horizon
$N$. -/
lemma isPararealFixedPointOn_seqTraj (G F : ℕ → X → X) (y₀ : X) (N : ℕ) :
    IsPararealFixedPointOn G F y₀ N (seqTraj F y₀) :=
  (isPararealFixedPointOn_iff_isSeqTrajOn G F y₀ N _).mpr (isSeqTrajOn_seqTraj F y₀ N)

/-- Existence of a parareal fixed point on $\{0, \dots, N\}$ for arbitrary coarse and fine
propagators $G, F$. -/
theorem exists_isPararealFixedPointOn (G F : ℕ → X → X) (y₀ : X) (N : ℕ) :
    ∃ y : ℕ → X, IsPararealFixedPointOn G F y₀ N y :=
  ⟨seqTraj F y₀, isPararealFixedPointOn_seqTraj G F y₀ N⟩

/-- On any nontrivial commutative additive group $X$, there exists a sequence that is not a
parareal fixed point on $\{0, \dots, N\}$. -/
theorem exists_not_isPararealFixedPointOn [Nontrivial X] (G F : ℕ → X → X) (y₀ : X) (N : ℕ) :
    ∃ y : ℕ → X, ¬ IsPararealFixedPointOn G F y₀ N y := by
  obtain ⟨y, hy⟩ := exists_not_isSeqTrajOn F y₀ N
  exact ⟨y, fun h ↦ hy ((isPararealFixedPointOn_iff_isSeqTrajOn G F y₀ N y).mp h)⟩

/-- One-step prefix extension of parareal exactness: if $y(n) = \mathcal{T}_F(y_0)(n)$ for all
$n \le k$, then $\Pi_{G, F, y_0}(y)(n) = \mathcal{T}_F(y_0)(n)$ for all $n \le k + 1$. -/
theorem pararealStep_eq_seqTraj_of_le (G F : ℕ → X → X) (y₀ : X) {y : ℕ → X} {k : ℕ}
    (hy : ∀ n ≤ k, y n = seqTraj F y₀ n) {n : ℕ} (hn : n ≤ k + 1) :
    pararealStep G F y₀ y n = seqTraj F y₀ n := by
  induction n with
  | zero => rfl
  | succ m ih =>
    have hm_le_k : m ≤ k := Nat.le_of_succ_le_succ hn
    rw [pararealStep_succ, ih (Nat.le_succ_of_le hm_le_k), hy m hm_le_k, add_sub_cancel,
      seqTraj_succ]

/-- Exact finite-step convergence of parareal iteration: for any initial guess sequence
$y_{\mathrm{init}}$ satisfying $y_{\mathrm{init}}(0) = y_0$, the $k$-th parareal iterate agrees
unconditionally with $\mathcal{T}_F(y_0)$ at every node $n \le k$. -/
theorem pararealIter_eq_seqTraj_of_le (G F : ℕ → X → X) (y₀ : X) {yInit : ℕ → X}
    (hy₀ : yInit 0 = y₀) {k n : ℕ} (hn : n ≤ k) :
    pararealIter G F y₀ yInit k n = seqTraj F y₀ n := by
  induction k generalizing n with
  | zero =>
    obtain rfl : n = 0 := Nat.eq_zero_of_le_zero hn
    exact hy₀
  | succ k ih =>
    exact pararealStep_eq_seqTraj_of_le G F y₀ (fun m hm ↦ ih hm) hn

/-- Unconditional finite-horizon convergence of parareal iteration: for any horizon $N$, sweep
$k \ge N$, and initial guess $y_{\mathrm{init}}$ with $y_{\mathrm{init}}(0) = y_0$, the iterate
$y^k$ equals $\mathcal{T}_F(y_0)$ at all $n \le N$. -/
theorem pararealIter_eq_seqTraj_of_horizon (G F : ℕ → X → X) (y₀ : X) {yInit : ℕ → X}
    (hy₀ : yInit 0 = y₀) {N k : ℕ} (hNk : N ≤ k) {n : ℕ} (hn : n ≤ N) :
    pararealIter G F y₀ yInit k n = seqTraj F y₀ n :=
  pararealIter_eq_seqTraj_of_le G F y₀ hy₀ (hn.trans hNk)

/-- At sweep $k = N$, `pararealIter` reaches an exact parareal fixed point on $\{0, \dots, N\}$
whenever $y_{\mathrm{init}}(0) = y_0$. -/
theorem isPararealFixedPointOn_pararealIter (G F : ℕ → X → X) (y₀ : X) {yInit : ℕ → X}
    (hy₀ : yInit 0 = y₀) (N : ℕ) :
    IsPararealFixedPointOn G F y₀ N (pararealIter G F y₀ yInit N) :=
  (isPararealFixedPointOn_iff_eq_seqTraj G F y₀ N _).mpr
    (fun _ hn ↦ pararealIter_eq_seqTraj_of_le G F y₀ hy₀ hn)

/-- Starting from the coarse rollout $y_{\mathrm{init}} = \mathcal{T}_G(y_0)$, the $k$-th parareal
iterate equals $\mathcal{T}_F(y_0)$ at every node $n \le k$. -/
theorem pararealIter_seqTraj_eq_seqTraj_of_le (G F : ℕ → X → X) (y₀ : X) {k n : ℕ} (hn : n ≤ k) :
    pararealIter G F y₀ (seqTraj G y₀) k n = seqTraj F y₀ n :=
  pararealIter_eq_seqTraj_of_le G F y₀ rfl hn

/-- Unconditional shifted-iterate convergence for arbitrary initial guesses $y_{\mathrm{init}}$
(without assuming $y_{\mathrm{init}}(0) = y_0$): iterate $k + 1$ agrees with $\mathcal{T}_F(y_0)$
at all $n \le k$. -/
theorem pararealIter_succ_eq_seqTraj_of_le (G F : ℕ → X → X) (y₀ : X) (yInit : ℕ → X)
    {k n : ℕ} (hn : n ≤ k) :
    pararealIter G F y₀ yInit (k + 1) n = seqTraj F y₀ n := by
  rw [pararealIter_eq_iterate, Function.iterate_succ_apply, ← pararealIter_eq_iterate]
  exact pararealIter_eq_seqTraj_of_le G F y₀ rfl hn

/-- When $G = F$, every positive parareal iterate $k + 1$ recovers `seqTraj F y₀` identically. -/
theorem pararealIter_self (F : ℕ → X → X) (y₀ : X) (yInit : ℕ → X) (k n : ℕ) :
    pararealIter F F y₀ yInit (k + 1) n = seqTraj F y₀ n :=
  pararealStep_self F y₀ (pararealIter F F y₀ yInit k) n

/-- Starting from `seqTraj G y₀`, every sweep $k \in \mathbb{N}$ satisfies $y^k(0) = y_0$. -/
@[simp]
lemma pararealIter_seqTraj_zero_right (G F : ℕ → X → X) (y₀ : X) (k : ℕ) :
    pararealIter G F y₀ (seqTraj G y₀) k 0 = y₀ := by
  cases k <;> rfl

/-- Pointwise congruence of `pararealStep` on active slices $m < n$. -/
theorem pararealStep_congr {G₁ G₂ F₁ F₂ : ℕ → X → X} (y₀ : X) {y₁ y₂ : ℕ → X} :
    ∀ {n : ℕ},
      (∀ m < n, ∀ v, G₁ m v = G₂ m v) →
      (∀ m < n, ∀ v, F₁ m v = F₂ m v) →
      (∀ m < n, y₁ m = y₂ m) →
      pararealStep G₁ F₁ y₀ y₁ n = pararealStep G₂ F₂ y₀ y₂ n
  | 0, _, _, _ => rfl
  | n + 1, hG, hF, hy => by
    have hn : n < n + 1 := Nat.lt_succ_self n
    rw [pararealStep_succ, pararealStep_succ,
      pararealStep_congr y₀ (fun r hr v ↦ hG r (hr.trans hn) v)
        (fun r hr v ↦ hF r (hr.trans hn) v) (fun r hr ↦ hy r (hr.trans hn)),
      hy n hn, hG n hn, hG n hn, hF n hn]

/-- Pointwise congruence of `pararealIter` on active slices $m < n$ under initial-guess
agreement on $m \le n$. -/
theorem pararealIter_congr {G₁ G₂ F₁ F₂ : ℕ → X → X} (y₀ : X) {yInit₁ yInit₂ : ℕ → X} :
    ∀ (k : ℕ) {n : ℕ},
      (∀ m < n, ∀ v, G₁ m v = G₂ m v) →
      (∀ m < n, ∀ v, F₁ m v = F₂ m v) →
      (∀ m ≤ n, yInit₁ m = yInit₂ m) →
      pararealIter G₁ F₁ y₀ yInit₁ k n = pararealIter G₂ F₂ y₀ yInit₂ k n
  | 0, _, _, _, hyInit => hyInit _ le_rfl
  | k + 1, _, hG, hF, hyInit =>
    pararealStep_congr y₀ hG hF fun _ hm ↦
      pararealIter_congr y₀ k
        (fun r hr v ↦ hG r (hr.trans hm) v)
        (fun r hr v ↦ hF r (hr.trans hm) v)
        (fun r hr ↦ hyInit r (hr.trans hm.le))

end PararealPredictorCorrector
