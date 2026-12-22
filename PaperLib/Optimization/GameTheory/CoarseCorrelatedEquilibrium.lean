module

public import PaperLib.Optimization.GameTheory.NashEquilibrium

import TauCeti.Analysis.Convex.StdSimplex

/-!
# Coarse Correlated Equilibria, Time-Average Regret, and Two-Action Equivalence

This module develops Moulin and Vial's theory of coarse correlated equilibria (also called
Hannan-consistent joint distributions) for finite strategic-form games under standard Lean axioms,
linking unilateral fixed-action obedience, independent product distributions, empirical
time-average regret minimization, and action-cardinality separation from correlated equilibria:

- **Approximate and exact coarse correlated equilibria**: unilateral fixed-action
  $\varepsilon$-regret and exact obedience inequalities on `Convexity.StdSimplex ℝ (∀ j, A j)`,
  zero-tolerance equivalence, and tolerance monotonicity.
- **Equilibrium hierarchy and product characterizations**: point-mass equivalences with pure
  Nash and $\varepsilon$-Nash equilibria, inclusion of Aumann correlated equilibria, equivalence
  between coarse correlated equilibrium of `GameTheory.productStdSimplex σ` and mixed Nash
  equilibrium of $\sigma$, and existence in finite games with nonempty action sets.
- **Convexity, closedness, and compactness**: binary convex-combination closure, convexity,
  closedness, and compactness of both $\varepsilon$-coarse and exact coarse correlated
  equilibrium sets in the joint probability simplex.
- **Empirical time-average simplex and no-external-regret convergence**: uniform empirical
  average `GameTheory.averageStdSimplex` over a nonempty finite index set and convergence of
  external-regret-bounded mixed-strategy sequences to $(R / |s|)$-coarse correlated equilibria.
- **Moulin–Vial two-action equivalence and three-action separation**: equivalence with Aumann
  correlated equilibria when $\lvert A_i \rvert \le 2$ for all players, and strict separation on
  two-player three-action games.

## Main declarations

- `GameTheory.IsEpsCoarseCorrelatedEquilibrium`, `GameTheory.IsCoarseCorrelatedEquilibrium`:
  approximate and exact coarse correlated equilibria.
- `GameTheory.IsCorrelatedEquilibrium.isCoarseCorrelatedEquilibrium`,
  `GameTheory.isCoarseCorrelatedEquilibrium_productStdSimplex_iff`,
  `GameTheory.exists_isCoarseCorrelatedEquilibrium`: hierarchy, product equivalence, existence.
- `GameTheory.isConvexSet_setOf_isCoarseCorrelatedEquilibrium`,
  `GameTheory.isCompact_setOf_isCoarseCorrelatedEquilibrium`: convexity and compactness.
- `GameTheory.averageStdSimplex`,
  `GameTheory.isEpsCoarseCorrelatedEquilibrium_averageStdSimplex_productStdSimplex`: empirical
  time-average simplex and external-regret-to-$\varepsilon$-CCE theorem.
- `GameTheory.isCoarseCorrelatedEquilibrium_iff_isCorrelatedEquilibrium_of_card_le_two`,
  `GameTheory.exists_isCoarseCorrelatedEquilibrium_not_isCorrelatedEquilibrium`: two-action
  equivalence and three-action strict separation.

## References

* Ashkan Soleymani, Georgios Piliouras, *Multiplicative Optimism for Constant Regret in Games*,
  arXiv:2609.21976 (2026) (source licensed under CC BY 4.0).
-/

public section

namespace GameTheory

/-! ### 1. Approximate and exact coarse correlated equilibria -/

section DefinitionsAndBasicAPI

/-- Joint probability distribution $\mu \in \Delta(\prod_j A_j)$ is an **$\varepsilon$-coarse
correlated equilibrium** of finite game $u$ if committing ex ante to any fixed action $b \in A_i$
improves player $i$'s expected payoff over following $\mu$ by at most $\varepsilon$. -/
def IsEpsCoarseCorrelatedEquilibrium {ι : Type*} [Fintype ι] [DecidableEq ι] {A : ι → Type*}
    [∀ i, Fintype (A i)] (u : ι → (∀ j, A j) → ℝ) (ε : ℝ)
    (μ : Convexity.StdSimplex ℝ (∀ j, A j)) : Prop :=
  ∀ i (b : A i),
    ∑ a : (∀ j, A j), μ.weights a * u i (Function.update a i b) ≤
      (∑ a : (∀ j, A j), μ.weights a * u i a) + ε

/-- Definitional equality for `IsEpsCoarseCorrelatedEquilibrium`. -/
theorem isEpsCoarseCorrelatedEquilibrium_def {ι : Type*} [Fintype ι] [DecidableEq ι]
    {A : ι → Type*} [∀ i, Fintype (A i)] (u : ι → (∀ j, A j) → ℝ) (ε : ℝ)
    (μ : Convexity.StdSimplex ℝ (∀ j, A j)) :
    IsEpsCoarseCorrelatedEquilibrium u ε μ =
      (∀ i (b : A i),
        ∑ a : (∀ j, A j), μ.weights a * u i (Function.update a i b) ≤
          (∑ a : (∀ j, A j), μ.weights a * u i a) + ε) := by
  rfl

/-- Logical characterization of `IsEpsCoarseCorrelatedEquilibrium`. -/
@[grind =]
theorem isEpsCoarseCorrelatedEquilibrium_iff {ι : Type*} [Fintype ι] [DecidableEq ι]
    {A : ι → Type*} [∀ i, Fintype (A i)] {u : ι → (∀ j, A j) → ℝ} {ε : ℝ}
    {μ : Convexity.StdSimplex ℝ (∀ j, A j)} :
    IsEpsCoarseCorrelatedEquilibrium u ε μ ↔
      ∀ i (b : A i),
        ∑ a : (∀ j, A j), μ.weights a * u i (Function.update a i b) ≤
          (∑ a : (∀ j, A j), μ.weights a * u i a) + ε := by
  rfl

/-- Joint probability distribution $\mu \in \Delta(\prod_j A_j)$ is a **coarse correlated
equilibrium** (Moulin–Vial equilibrium) of finite game $u$ if no player $i$ can strictly improve
expected payoff by committing unconditionally to a single fixed action $b \in A_i$ prior to
observing the realized draw from $\mu$. -/
def IsCoarseCorrelatedEquilibrium {ι : Type*} [Fintype ι] [DecidableEq ι] {A : ι → Type*}
    [∀ i, Fintype (A i)] (u : ι → (∀ j, A j) → ℝ)
    (μ : Convexity.StdSimplex ℝ (∀ j, A j)) : Prop :=
  ∀ i (b : A i),
    ∑ a : (∀ j, A j), μ.weights a * u i (Function.update a i b) ≤
      ∑ a : (∀ j, A j), μ.weights a * u i a

/-- Definitional equality for `IsCoarseCorrelatedEquilibrium`. -/
theorem isCoarseCorrelatedEquilibrium_def {ι : Type*} [Fintype ι] [DecidableEq ι]
    {A : ι → Type*} [∀ i, Fintype (A i)] (u : ι → (∀ j, A j) → ℝ)
    (μ : Convexity.StdSimplex ℝ (∀ j, A j)) :
    IsCoarseCorrelatedEquilibrium u μ =
      (∀ i (b : A i),
        ∑ a : (∀ j, A j), μ.weights a * u i (Function.update a i b) ≤
          ∑ a : (∀ j, A j), μ.weights a * u i a) := by
  rfl

/-- Logical characterization of `IsCoarseCorrelatedEquilibrium`. -/
@[grind =]
theorem isCoarseCorrelatedEquilibrium_iff {ι : Type*} [Fintype ι] [DecidableEq ι]
    {A : ι → Type*} [∀ i, Fintype (A i)] {u : ι → (∀ j, A j) → ℝ}
    {μ : Convexity.StdSimplex ℝ (∀ j, A j)} :
    IsCoarseCorrelatedEquilibrium u μ ↔
      ∀ i (b : A i),
        ∑ a : (∀ j, A j), μ.weights a * u i (Function.update a i b) ≤
          ∑ a : (∀ j, A j), μ.weights a * u i a := by
  rfl

/-- A $0$-coarse correlated equilibrium coincides with an exact coarse correlated equilibrium. -/
@[simp]
theorem isEpsCoarseCorrelatedEquilibrium_zero_iff {ι : Type*} [Fintype ι] [DecidableEq ι]
    {A : ι → Type*} [∀ i, Fintype (A i)] {u : ι → (∀ j, A j) → ℝ}
    {μ : Convexity.StdSimplex ℝ (∀ j, A j)} :
    IsEpsCoarseCorrelatedEquilibrium u 0 μ ↔ IsCoarseCorrelatedEquilibrium u μ := by
  simp only [isEpsCoarseCorrelatedEquilibrium_iff, add_zero, isCoarseCorrelatedEquilibrium_iff]

/-- Monotonicity of `IsEpsCoarseCorrelatedEquilibrium` in the regret tolerance $\varepsilon$. -/
theorem IsEpsCoarseCorrelatedEquilibrium.mono_eps {ι : Type*} [Fintype ι] [DecidableEq ι]
    {A : ι → Type*} [∀ i, Fintype (A i)] {u : ι → (∀ j, A j) → ℝ} {ε₁ ε₂ : ℝ}
    {μ : Convexity.StdSimplex ℝ (∀ j, A j)}
    (h : IsEpsCoarseCorrelatedEquilibrium u ε₁ μ) (hε : ε₁ ≤ ε₂) :
    IsEpsCoarseCorrelatedEquilibrium u ε₂ μ := by
  rw [isEpsCoarseCorrelatedEquilibrium_iff] at h ⊢
  intro i b
  linarith [h i b]

/-- Every exact coarse correlated equilibrium is an $\varepsilon$-coarse correlated equilibrium
for all nonnegative tolerances $0 \le \varepsilon$. -/
theorem IsCoarseCorrelatedEquilibrium.isEpsCoarseCorrelatedEquilibrium {ι : Type*} [Fintype ι]
    [DecidableEq ι] {A : ι → Type*} [∀ i, Fintype (A i)] {u : ι → (∀ j, A j) → ℝ} {ε : ℝ}
    {μ : Convexity.StdSimplex ℝ (∀ j, A j)}
    (h : IsCoarseCorrelatedEquilibrium u μ) (hε : 0 ≤ ε) :
    IsEpsCoarseCorrelatedEquilibrium u ε μ :=
  (isEpsCoarseCorrelatedEquilibrium_zero_iff.mpr h).mono_eps hε

end DefinitionsAndBasicAPI

/-! ### 2. Equilibrium hierarchy and product simplex characterizations -/

section HierarchyAndProduct

/-- Expectation of any real-valued function on a finite type against a point-mass simplex
`Convexity.StdSimplex.single a` evaluates at `a`. -/
private lemma sum_weights_single_mul {X : Type*} [Fintype X] (a : X) (f : X → ℝ) :
    ∑ x : X, (Convexity.StdSimplex.single (R := ℝ) a).weights x * f x = f a := by
  classical
  rw [Finset.sum_eq_single a]
  · simp
  · intro x _ hxa
    simp [Finsupp.single_eq_of_ne' (Ne.symm hxa)]
  · intro ha
    exact (ha (Finset.mem_univ a)).elim

/-- Expected payoff under the independent product simplex `productStdSimplex σ` coincides with
`mixedPayoff u i σ`. -/
private lemma sum_weights_productStdSimplex_payoff {ι : Type*} [Fintype ι] [DecidableEq ι]
    {A : ι → Type*} [∀ i, Fintype (A i)] (u : ι → (∀ j, A j) → ℝ)
    (σ : ∀ j, Convexity.StdSimplex ℝ (A j)) (i : ι) :
    ∑ a : (∀ j, A j), (productStdSimplex σ).weights a * u i a = mixedPayoff u i σ := by
  rw [mixedPayoff_apply]
  simp only [weights_productStdSimplex_apply]

/-- Expected unilateral fixed-action payoff under `productStdSimplex σ` equals
`mixedPayoff u i (Function.update σ i (.single b))`. -/
private lemma sum_weights_productStdSimplex_update_payoff {ι : Type*} [Fintype ι] [DecidableEq ι]
    {A : ι → Type*} [∀ i, Fintype (A i)] (u : ι → (∀ j, A j) → ℝ)
    (σ : ∀ j, Convexity.StdSimplex ℝ (A j)) (i : ι) (b : A i) :
    ∑ a : (∀ j, A j), (productStdSimplex σ).weights a * u i (Function.update a i b) =
      mixedPayoff u i (Function.update σ i (.single b)) := by
  classical
  rw [mixedPayoff_apply]
  have hfilter :
      (∑ a' : (∀ j, A j), (∏ j, (Function.update σ i (.single b) j).weights (a' j)) * u i a') =
        ∑ a' : (∀ j, A j) with a' i = b,
          (∏ j, (Function.update σ i (.single b) j).weights (a' j)) * u i a' := by
    refine (Finset.sum_subset (Finset.filter_subset _ Finset.univ) fun a' _ ha' ↦ ?_).symm
    have hne : a' i ≠ b := fun hb ↦ ha' (Finset.mem_filter.mpr ⟨Finset.mem_univ a', hb⟩)
    have h0 : ∏ j, (Function.update σ i (.single b) j).weights (a' j) = 0 :=
      Finset.prod_eq_zero (Finset.mem_univ i) (by simp [Finsupp.single_eq_of_ne' (Ne.symm hne)])
    rw [h0, zero_mul]
  have hunit :
      (1 : ℝ) * ∑ a' : (∀ j, A j) with a' i = b,
          (∏ j, (Function.update σ i (.single b) j).weights (a' j)) * u i a' =
        ∑ c : A i, ∑ a' : (∀ j, A j) with a' i = b,
          (σ i).weights c *
            ((∏ j, (Function.update σ i (.single b) j).weights (a' j)) * u i a') := by
    rw [← (σ i).total_of_fintype, Finset.sum_mul]
    exact Finset.sum_congr rfl fun c _ ↦ Finset.mul_sum _ _ _
  rw [one_mul] at hunit
  rw [hfilter, hunit, ← Finset.sum_product']
  refine Finset.sum_nbij' (fun a ↦ (a i, Function.update a i b))
    (fun p ↦ Function.update p.2 i p.1) ?_ ?_ ?_ ?_ ?_
  · intro a _
    exact Finset.mem_product.mpr
      ⟨Finset.mem_univ _, Finset.mem_filter.mpr ⟨Finset.mem_univ _, Function.update_self i b a⟩⟩
  · intro _ _; exact Finset.mem_univ _
  · intro a _; simp
  · intro p hp
    have hb : p.2 i = b := (Finset.mem_filter.mp (Finset.mem_product.mp hp).2).2
    refine Prod.ext (by simp) ?_
    simp only [Function.update_idem]
    rw [← hb]
    exact Function.update_eq_self i p.2
  · intro a _
    rw [weights_productStdSimplex_apply, ← mul_assoc]
    congr 1
    rw [← Finset.mul_prod_erase Finset.univ _ (Finset.mem_univ i),
      ← Finset.mul_prod_erase Finset.univ
        (fun j ↦ (Function.update σ i (.single b) j).weights (Function.update a i b j))
        (Finset.mem_univ i)]
    simp only [Function.update_self, Convexity.StdSimplex.weights_single,
      Finsupp.single_eq_same, one_mul]
    congr 1
    exact Finset.prod_congr rfl fun j hj ↦ by simp [Finset.ne_of_mem_erase hj]

/-- A deterministic point-mass distribution `Convexity.StdSimplex.single a` is a coarse correlated
equilibrium if and only if `a` is a pure-strategy Nash equilibrium of `u`. -/
@[simp]
theorem isCoarseCorrelatedEquilibrium_single_iff {ι : Type*} [Fintype ι] [DecidableEq ι]
    {A : ι → Type*} [∀ i, Fintype (A i)] {u : ι → (∀ j, A j) → ℝ} {a : ∀ j, A j} :
    IsCoarseCorrelatedEquilibrium u (Convexity.StdSimplex.single a) ↔ IsNashEquilibrium u a := by
  rw [isCoarseCorrelatedEquilibrium_iff, isNashEquilibrium_iff]
  refine forall_congr' fun i ↦ forall_congr' fun b ↦ ?_
  rw [sum_weights_single_mul, sum_weights_single_mul]

/-- A deterministic point-mass distribution `Convexity.StdSimplex.single a` is an
$\varepsilon$-coarse correlated equilibrium if and only if `a` is an unconstrained pure
$\varepsilon$-Nash equilibrium on `Set.univ`. -/
@[simp]
theorem isEpsCoarseCorrelatedEquilibrium_single_iff {ι : Type*} [Fintype ι] [DecidableEq ι]
    {A : ι → Type*} [∀ i, Fintype (A i)] {u : ι → (∀ j, A j) → ℝ} {ε : ℝ} {a : ∀ j, A j} :
    IsEpsCoarseCorrelatedEquilibrium u ε (Convexity.StdSimplex.single a) ↔
      IsEpsNashEquilibriumOn (fun _ ↦ Set.univ) u ε a := by
  rw [isEpsCoarseCorrelatedEquilibrium_iff, isEpsNashEquilibriumOn_iff]
  simp only [Set.mem_univ, implies_true, forall_const, true_and]
  refine forall_congr' fun i ↦ forall_congr' fun b ↦ ?_
  rw [sum_weights_single_mul, sum_weights_single_mul]

/-- **Inclusion of correlated equilibria in coarse correlated equilibria**: every Aumann
correlated equilibrium $\mu$ is a coarse correlated equilibrium, since every unconditional fixed
action $b \in A_i$ defines a constant departure map $a_i \mapsto b$. -/
theorem IsCorrelatedEquilibrium.isCoarseCorrelatedEquilibrium {ι : Type*} [Fintype ι]
    [DecidableEq ι] {A : ι → Type*} [∀ i, Fintype (A i)] {u : ι → (∀ j, A j) → ℝ}
    {μ : Convexity.StdSimplex ℝ (∀ j, A j)} (h : IsCorrelatedEquilibrium u μ) :
    IsCoarseCorrelatedEquilibrium u μ := by
  rw [isCorrelatedEquilibrium_iff] at h
  rw [isCoarseCorrelatedEquilibrium_iff]
  exact fun i b ↦ h i (fun _ ↦ b)

/-- **Product characterization of mixed Nash equilibria**: an independent product distribution
`productStdSimplex σ` is a coarse correlated equilibrium if and only if $\sigma$ is a
mixed-strategy Nash equilibrium. -/
theorem isCoarseCorrelatedEquilibrium_productStdSimplex_iff {ι : Type*} [Fintype ι]
    [DecidableEq ι] {A : ι → Type*} [∀ i, Fintype (A i)] {u : ι → (∀ j, A j) → ℝ}
    {σ : ∀ j, Convexity.StdSimplex ℝ (A j)} :
    IsCoarseCorrelatedEquilibrium u (productStdSimplex σ) ↔ IsMixedNashEquilibrium u σ := by
  rw [isCoarseCorrelatedEquilibrium_iff, isMixedNashEquilibrium_iff_pure]
  refine forall_congr' fun i ↦ forall_congr' fun b ↦ ?_
  rw [sum_weights_productStdSimplex_update_payoff, sum_weights_productStdSimplex_payoff]

/-- **Product embedding of mixed Nash equilibria into coarse correlated equilibria**: for every
mixed-strategy Nash equilibrium $\sigma$, `productStdSimplex σ` is a coarse correlated
equilibrium. -/
theorem IsMixedNashEquilibrium.isCoarseCorrelatedEquilibrium_productStdSimplex {ι : Type*}
    [Fintype ι] [DecidableEq ι] {A : ι → Type*} [∀ i, Fintype (A i)]
    {u : ι → (∀ j, A j) → ℝ} {σ : ∀ j, Convexity.StdSimplex ℝ (A j)}
    (h : IsMixedNashEquilibrium u σ) :
    IsCoarseCorrelatedEquilibrium u (productStdSimplex σ) :=
  isCoarseCorrelatedEquilibrium_productStdSimplex_iff.mpr h

/-- **Existence of coarse correlated equilibria**: every finite strategic-form game with nonempty
action sets admits at least one coarse correlated equilibrium. -/
theorem exists_isCoarseCorrelatedEquilibrium {ι : Type*} [Fintype ι] [DecidableEq ι]
    {A : ι → Type*} [∀ i, Fintype (A i)] [∀ i, Nonempty (A i)]
    (u : ι → (∀ j, A j) → ℝ) :
    ∃ μ : Convexity.StdSimplex ℝ (∀ j, A j), IsCoarseCorrelatedEquilibrium u μ := by
  obtain ⟨μ, hμ⟩ := exists_isCorrelatedEquilibrium u
  exact ⟨μ, hμ.isCoarseCorrelatedEquilibrium⟩

end HierarchyAndProduct

/-! ### 3. Convexity, closedness, and compactness -/

section ConvexityAndCompactness

/-- Linearity of finite expectation under `Convexity.convexCombPair`. -/
private lemma sum_weights_convexCombPair_mul {X : Type*} [Fintype X]
    {μ₁ μ₂ : Convexity.StdSimplex ℝ X} {s t : ℝ} (hs : 0 ≤ s) (ht : 0 ≤ t) (hst : s + t = 1)
    (f : X → ℝ) :
    ∑ x : X, (Convexity.convexCombPair s t hs ht hst μ₁ μ₂).weights x * f x =
      s * (∑ x : X, μ₁.weights x * f x) + t * (∑ x : X, μ₂.weights x * f x) := by
  simp only [Convexity.StdSimplex.weights_convexCombPair, FunLike.coe_add, FunLike.coe_smul,
    Pi.add_apply, Pi.smul_apply, smul_eq_mul, add_mul, mul_assoc, Finset.sum_add_distrib,
    Finset.mul_sum]

/-- Closure of `IsEpsCoarseCorrelatedEquilibrium` under binary convex combinations in
`Convexity.StdSimplex ℝ (∀ j, A j)`. -/
theorem IsEpsCoarseCorrelatedEquilibrium.convexCombPair {ι : Type*} [Fintype ι] [DecidableEq ι]
    {A : ι → Type*} [∀ i, Fintype (A i)] {u : ι → (∀ j, A j) → ℝ} {ε : ℝ}
    {μ₁ μ₂ : Convexity.StdSimplex ℝ (∀ j, A j)}
    (h₁ : IsEpsCoarseCorrelatedEquilibrium u ε μ₁)
    (h₂ : IsEpsCoarseCorrelatedEquilibrium u ε μ₂)
    {s t : ℝ} (hs : 0 ≤ s) (ht : 0 ≤ t) (hst : s + t = 1) :
    IsEpsCoarseCorrelatedEquilibrium u ε (Convexity.convexCombPair s t hs ht hst μ₁ μ₂) := by
  rw [isEpsCoarseCorrelatedEquilibrium_iff] at h₁ h₂ ⊢
  intro i b
  rw [sum_weights_convexCombPair_mul hs ht hst, sum_weights_convexCombPair_mul hs ht hst]
  calc
    s * (∑ a, μ₁.weights a * u i (Function.update a i b)) +
        t * (∑ a, μ₂.weights a * u i (Function.update a i b))
      ≤ s * ((∑ a, μ₁.weights a * u i a) + ε) + t * ((∑ a, μ₂.weights a * u i a) + ε) :=
        add_le_add (mul_le_mul_of_nonneg_left (h₁ i b) hs) (mul_le_mul_of_nonneg_left (h₂ i b) ht)
    _ = s * (∑ a, μ₁.weights a * u i a) + t * (∑ a, μ₂.weights a * u i a) + (s + t) * ε := by ring
    _ = s * (∑ a, μ₁.weights a * u i a) + t * (∑ a, μ₂.weights a * u i a) + ε := by
        rw [hst, one_mul]

/-- Closure of `IsCoarseCorrelatedEquilibrium` under binary convex combinations in
`Convexity.StdSimplex ℝ (∀ j, A j)`. -/
theorem IsCoarseCorrelatedEquilibrium.convexCombPair {ι : Type*} [Fintype ι] [DecidableEq ι]
    {A : ι → Type*} [∀ i, Fintype (A i)] {u : ι → (∀ j, A j) → ℝ}
    {μ₁ μ₂ : Convexity.StdSimplex ℝ (∀ j, A j)}
    (h₁ : IsCoarseCorrelatedEquilibrium u μ₁) (h₂ : IsCoarseCorrelatedEquilibrium u μ₂)
    {s t : ℝ} (hs : 0 ≤ s) (ht : 0 ≤ t) (hst : s + t = 1) :
    IsCoarseCorrelatedEquilibrium u (Convexity.convexCombPair s t hs ht hst μ₁ μ₂) := by
  rw [← isEpsCoarseCorrelatedEquilibrium_zero_iff] at h₁ h₂ ⊢
  exact h₁.convexCombPair h₂ hs ht hst

/-- The set of $\varepsilon$-coarse correlated equilibria is a convex subset of
`Convexity.StdSimplex ℝ (∀ j, A j)`. -/
theorem isConvexSet_setOf_isEpsCoarseCorrelatedEquilibrium {ι : Type*} [Fintype ι] [DecidableEq ι]
    {A : ι → Type*} [∀ i, Fintype (A i)] (u : ι → (∀ j, A j) → ℝ) (ε : ℝ) :
    Convexity.IsConvexSet ℝ
      {μ : Convexity.StdSimplex ℝ (∀ j, A j) | IsEpsCoarseCorrelatedEquilibrium u ε μ} :=
  Convexity.IsConvexSet.of_convexCombPair_mem fun _ _ hs ht hst _ h₁ _ h₂ ↦
    h₁.convexCombPair h₂ hs ht hst

/-- The set of coarse correlated equilibria is a convex subset of
`Convexity.StdSimplex ℝ (∀ j, A j)`. -/
theorem isConvexSet_setOf_isCoarseCorrelatedEquilibrium {ι : Type*} [Fintype ι] [DecidableEq ι]
    {A : ι → Type*} [∀ i, Fintype (A i)] (u : ι → (∀ j, A j) → ℝ) :
    Convexity.IsConvexSet ℝ
      {μ : Convexity.StdSimplex ℝ (∀ j, A j) | IsCoarseCorrelatedEquilibrium u μ} :=
  Convexity.IsConvexSet.of_convexCombPair_mem fun _ _ hs ht hst _ h₁ _ h₂ ↦
    h₁.convexCombPair h₂ hs ht hst

/-- The set of $\varepsilon$-coarse correlated equilibria is closed in
`Convexity.StdSimplex ℝ (∀ j, A j)`. -/
theorem isClosed_setOf_isEpsCoarseCorrelatedEquilibrium {ι : Type*} [Fintype ι] [DecidableEq ι]
    {A : ι → Type*} [∀ i, Fintype (A i)] (u : ι → (∀ j, A j) → ℝ) (ε : ℝ) :
    IsClosed
      {μ : Convexity.StdSimplex ℝ (∀ j, A j) | IsEpsCoarseCorrelatedEquilibrium u ε μ} := by
  have heq : {μ : Convexity.StdSimplex ℝ (∀ j, A j) | IsEpsCoarseCorrelatedEquilibrium u ε μ} =
      ⋂ (i : ι) (b : A i),
        {μ : Convexity.StdSimplex ℝ (∀ j, A j) |
          ∑ a : (∀ j, A j), μ.weights a * u i (Function.update a i b) ≤
            (∑ a : (∀ j, A j), μ.weights a * u i a) + ε} := by
    ext μ; simp [isEpsCoarseCorrelatedEquilibrium_iff]
  rw [heq]
  exact isClosed_iInter fun i ↦ isClosed_iInter fun b ↦ isClosed_le (by fun_prop) (by fun_prop)

/-- The set of coarse correlated equilibria is closed in `Convexity.StdSimplex ℝ (∀ j, A j)`. -/
theorem isClosed_setOf_isCoarseCorrelatedEquilibrium {ι : Type*} [Fintype ι] [DecidableEq ι]
    {A : ι → Type*} [∀ i, Fintype (A i)] (u : ι → (∀ j, A j) → ℝ) :
    IsClosed {μ : Convexity.StdSimplex ℝ (∀ j, A j) | IsCoarseCorrelatedEquilibrium u μ} := by
  simpa only [isEpsCoarseCorrelatedEquilibrium_zero_iff] using
    isClosed_setOf_isEpsCoarseCorrelatedEquilibrium u 0

/-- The set of $\varepsilon$-coarse correlated equilibria is compact in
`Convexity.StdSimplex ℝ (∀ j, A j)`. -/
theorem isCompact_setOf_isEpsCoarseCorrelatedEquilibrium {ι : Type*} [Fintype ι] [DecidableEq ι]
    {A : ι → Type*} [∀ i, Fintype (A i)] (u : ι → (∀ j, A j) → ℝ) (ε : ℝ) :
    IsCompact {μ : Convexity.StdSimplex ℝ (∀ j, A j) | IsEpsCoarseCorrelatedEquilibrium u ε μ} :=
  (isClosed_setOf_isEpsCoarseCorrelatedEquilibrium u ε).isCompact

/-- The set of coarse correlated equilibria is compact in `Convexity.StdSimplex ℝ (∀ j, A j)`. -/
theorem isCompact_setOf_isCoarseCorrelatedEquilibrium {ι : Type*} [Fintype ι] [DecidableEq ι]
    {A : ι → Type*} [∀ i, Fintype (A i)] (u : ι → (∀ j, A j) → ℝ) :
    IsCompact {μ : Convexity.StdSimplex ℝ (∀ j, A j) | IsCoarseCorrelatedEquilibrium u μ} :=
  (isClosed_setOf_isCoarseCorrelatedEquilibrium u).isCompact

end ConvexityAndCompactness

/-! ### 4. Empirical time-average simplex and external regret to approximate CCE -/

section RegretToCCE

/-- **Empirical time-average distribution** $|s|^{-1} \sum_{t \in s} \mu_t \in \Delta(X)$ of a
family $\mu : \alpha \to \Delta(X)$ indexed by a nonempty finite set $s$. -/
noncomputable def averageStdSimplex {α X : Type*} [Fintype X] (s : Finset α) (hs : s.Nonempty)
    (μ : α → Convexity.StdSimplex ℝ X) : Convexity.StdSimplex ℝ X where
  weights := Finsupp.equivFunOnFinite.symm fun x ↦ (s.card : ℝ)⁻¹ * ∑ t ∈ s, (μ t).weights x
  nonneg x := by
    simp only [Finsupp.equivFunOnFinite_symm_apply_apply]
    exact mul_nonneg (inv_nonneg.mpr (Nat.cast_nonneg _))
      (Finset.sum_nonneg fun t _ ↦ (μ t).weights_nonneg x)
  total := by
    classical
    rw [Finsupp.sum_fintype _ _ (by simp)]
    simp only [Finsupp.equivFunOnFinite_symm_apply_apply, ← Finset.mul_sum]
    rw [Finset.sum_comm]
    have hsum : ∑ t ∈ s, ∑ x : X, (μ t).weights x = (s.card : ℝ) := by
      simp [Convexity.StdSimplex.total_of_fintype]
    have hcard : (s.card : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr hs.card_ne_zero
    rw [hsum, inv_mul_cancel₀ hcard]

/-- Definitional formula for the `Finsupp` weights of `averageStdSimplex`. -/
theorem averageStdSimplex_def {α X : Type*} [Fintype X] (s : Finset α) (hs : s.Nonempty)
    (μ : α → Convexity.StdSimplex ℝ X) :
    (averageStdSimplex s hs μ).weights =
      Finsupp.equivFunOnFinite.symm fun x ↦ (s.card : ℝ)⁻¹ * ∑ t ∈ s, (μ t).weights x := by
  rfl

/-- Pointwise weight evaluation of `averageStdSimplex`. -/
@[simp, grind =]
theorem weights_averageStdSimplex_apply {α X : Type*} [Fintype X] (s : Finset α)
    (hs : s.Nonempty) (μ : α → Convexity.StdSimplex ℝ X) (x : X) :
    (averageStdSimplex s hs μ).weights x = (s.card : ℝ)⁻¹ * ∑ t ∈ s, (μ t).weights x := by
  rfl

/-- Expectation against `averageStdSimplex s hs μ` equals the empirical average over $t \in s$ of
expectations against $\mu_t$. -/
theorem sum_weights_averageStdSimplex_mul {α X : Type*} [Fintype X] (s : Finset α)
    (hs : s.Nonempty) (μ : α → Convexity.StdSimplex ℝ X) (f : X → ℝ) :
    ∑ x : X, (averageStdSimplex s hs μ).weights x * f x =
      (s.card : ℝ)⁻¹ * ∑ t ∈ s, ∑ x : X, (μ t).weights x * f x := by
  simp only [weights_averageStdSimplex_apply, mul_assoc, Finset.sum_mul, ← Finset.mul_sum]
  rw [Finset.sum_comm]

/-- **External regret to $\varepsilon$-coarse correlated equilibrium**: if a family of mixed
strategy profiles $(\sigma_t)_{t \in s}$ over a nonempty finite index set $s$ achieves cumulative
unilateral external regret at most $R$ for every player $i$ and fixed action $b \in A_i$, then the
empirical average of the joint product distributions `productStdSimplex (σ t)` is an
$(R / |s|)$-coarse correlated equilibrium. -/
theorem isEpsCoarseCorrelatedEquilibrium_averageStdSimplex_productStdSimplex
    {α ι : Type*} [Fintype ι] [DecidableEq ι] {A : ι → Type*} [∀ i, Fintype (A i)]
    (u : ι → (∀ j, A j) → ℝ) {s : Finset α} (hs : s.Nonempty)
    (σ : α → ∀ j, Convexity.StdSimplex ℝ (A j)) {R : ℝ}
    (hreg : ∀ i (b : A i),
      ∑ t ∈ s,
        (mixedPayoff u i (Function.update (σ t) i (.single b)) - mixedPayoff u i (σ t)) ≤ R) :
    IsEpsCoarseCorrelatedEquilibrium u (R / (s.card : ℝ))
      (averageStdSimplex s hs (fun t ↦ productStdSimplex (σ t))) := by
  rw [isEpsCoarseCorrelatedEquilibrium_iff]
  intro i b
  rw [sum_weights_averageStdSimplex_mul, sum_weights_averageStdSimplex_mul]
  simp_rw [sum_weights_productStdSimplex_update_payoff, sum_weights_productStdSimplex_payoff]
  have hle :
      ∑ t ∈ s, mixedPayoff u i (Function.update (σ t) i (.single b)) ≤
        (∑ t ∈ s, mixedPayoff u i (σ t)) + R := by
    have hsub := hreg i b
    rwa [Finset.sum_sub_distrib, sub_le_iff_le_add'] at hsub
  have hinv : 0 ≤ (s.card : ℝ)⁻¹ := inv_nonneg.mpr (Nat.cast_nonneg _)
  calc
    (s.card : ℝ)⁻¹ * ∑ t ∈ s, mixedPayoff u i (Function.update (σ t) i (.single b))
      ≤ (s.card : ℝ)⁻¹ * ((∑ t ∈ s, mixedPayoff u i (σ t)) + R) :=
        mul_le_mul_of_nonneg_left hle hinv
    _ = (s.card : ℝ)⁻¹ * ∑ t ∈ s, mixedPayoff u i (σ t) + R / (s.card : ℝ) := by ring

end RegretToCCE

/-! ### 5. Moulin–Vial two-action equivalence and three-action separation -/

section ActionCardinalitySeparation

/-- **Moulin–Vial two-action equivalence**: in any finite game where every player has at most two
actions ($\lvert A_i \rvert \le 2$), coarse correlated equilibria and Aumann correlated equilibria
coincide. -/
theorem isCoarseCorrelatedEquilibrium_iff_isCorrelatedEquilibrium_of_card_le_two
    {ι : Type*} [Fintype ι] [DecidableEq ι] {A : ι → Type*} [∀ i, Fintype (A i)]
    {u : ι → (∀ j, A j) → ℝ} {μ : Convexity.StdSimplex ℝ (∀ j, A j)}
    (hcard : ∀ i, Fintype.card (A i) ≤ 2) :
    IsCoarseCorrelatedEquilibrium u μ ↔ IsCorrelatedEquilibrium u μ := by
  refine ⟨fun hcce ↦ ?_, IsCorrelatedEquilibrium.isCoarseCorrelatedEquilibrium⟩
  classical
  rw [isCorrelatedEquilibrium_iff_pairwise]
  intro i b c
  by_cases hbc : b = c
  · subst hbc
    have hzero :
        (∑ a : (∀ j, A j) with a i = b, μ.weights a * (u i (Function.update a i b) - u i a)) =
          0 := by
      refine Finset.sum_eq_zero fun a ha ↦ ?_
      have hupd : Function.update a i b = a := by
        rw [← (Finset.mem_filter.mp ha).2]
        exact Function.update_eq_self i a
      simp [hupd]
    rw [hzero]
  · have htwo : ∀ x : A i, x = b ∨ x = c := by
      intro x
      by_contra hx
      push Not at hx
      rcases hx with ⟨hxb, hxc⟩
      have hsub : ({b, c, x} : Finset (A i)).card = 3 := by
        rw [Finset.card_insert_of_notMem (by simp [hbc, Ne.symm hxb]),
          Finset.card_insert_of_notMem (by simp [Ne.symm hxc]), Finset.card_singleton]
      have hle : ({b, c, x} : Finset (A i)).card ≤ 2 :=
        (Finset.card_le_univ _).trans (hcard i)
      omega
    have hsum_eq :
        (∑ a : (∀ j, A j) with a i = b, μ.weights a * (u i (Function.update a i c) - u i a)) =
          ∑ a : (∀ j, A j), μ.weights a * (u i (Function.update a i c) - u i a) := by
      refine Finset.sum_subset (Finset.filter_subset _ Finset.univ) fun a _ ha ↦ ?_
      have hab : a i ≠ b := fun h ↦ ha (Finset.mem_filter.mpr ⟨Finset.mem_univ a, h⟩)
      have hac : a i = c := (htwo (a i)).resolve_left hab
      have hupd : Function.update a i c = a := by
        rw [← hac]
        exact Function.update_eq_self i a
      simp [hupd]
    rw [hsum_eq]
    simpa only [mul_sub, Finset.sum_sub_distrib, sub_nonpos] using
      isCoarseCorrelatedEquilibrium_iff.mp hcce i c

/-- Symmetric two-player three-action Moulin–Vial payoff: matching actions yield payoff $2$,
advancing one modular step ahead of the opponent yields $3$, and falling one step behind yields
$0$. -/
private def moulinVialThreeActionPayoff (i : Fin 2) (a : Fin 2 → Fin 3) : ℝ :=
  if i = 0 then
    if a 0 = a 1 then 2 else if a 0 = a 1 + 1 then 3 else 0
  else
    if a 1 = a 0 then 2 else if a 1 = a 0 + 1 then 3 else 0

/-- Uniform joint distribution over the three diagonal profiles `(0, 0)`, `(1, 1)`, `(2, 2)` in
`Fin 2 → Fin 3`. -/
private noncomputable def moulinVialDiagSimplex : Convexity.StdSimplex ℝ (Fin 2 → Fin 3) :=
  averageStdSimplex (Finset.univ : Finset (Fin 3)) Finset.univ_nonempty
    (fun k ↦ Convexity.StdSimplex.single (fun _ ↦ k))

/-- Expectation under `moulinVialDiagSimplex` reduces to the three-point diagonal average. -/
private lemma sum_moulinVialDiagSimplex_mul (f : (Fin 2 → Fin 3) → ℝ) :
    ∑ a : Fin 2 → Fin 3, moulinVialDiagSimplex.weights a * f a =
      (f (fun _ ↦ 0) + f (fun _ ↦ 1) + f (fun _ ↦ 2)) / 3 := by
  dsimp only [moulinVialDiagSimplex]
  rw [sum_weights_averageStdSimplex_mul]
  simp only [sum_weights_single_mul, Finset.card_univ, Fintype.card_fin, Nat.cast_ofNat,
    Fin.sum_univ_three]
  ring

/-- **Strict separation of coarse correlated and correlated equilibria on three-action games**:
there exist a two-player game with three actions per player and a joint distribution $\mu$ that
is a coarse correlated equilibrium (every fixed action yields expected payoff $5 / 3 \le 2$) but
not an Aumann correlated equilibrium (cyclic departure $a_0 \mapsto a_0 + 1$ yields $3 > 2$). -/
theorem exists_isCoarseCorrelatedEquilibrium_not_isCorrelatedEquilibrium :
    ∃ (u : Fin 2 → (Fin 2 → Fin 3) → ℝ) (μ : Convexity.StdSimplex ℝ (Fin 2 → Fin 3)),
      IsCoarseCorrelatedEquilibrium u μ ∧ ¬ IsCorrelatedEquilibrium u μ := by
  refine ⟨moulinVialThreeActionPayoff, moulinVialDiagSimplex, ?_, ?_⟩
  · rw [isCoarseCorrelatedEquilibrium_iff]
    intro i b
    rw [sum_moulinVialDiagSimplex_mul, sum_moulinVialDiagSimplex_mul]
    fin_cases i <;> fin_cases b <;>
      norm_num [moulinVialThreeActionPayoff, Function.update_apply]
  · rw [isCorrelatedEquilibrium_iff]
    push Not
    refine ⟨0, fun x ↦ x + 1, ?_⟩
    rw [sum_moulinVialDiagSimplex_mul, sum_moulinVialDiagSimplex_mul]
    norm_num [moulinVialThreeActionPayoff, Function.update_apply]

end ActionCardinalitySeparation

end GameTheory
