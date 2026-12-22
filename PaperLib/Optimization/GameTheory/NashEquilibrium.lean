module

public import PaperLib.Optimization.GameTheory.Basic
public import Mathlib.Analysis.Convex.Quasiconvex
public import Mathlib.Analysis.Normed.Module.Basic
public import Mathlib.Geometry.Convex.ConvexSpace.Barycenter
public import Mathlib.Geometry.Convex.ConvexSpace.Topology
public import Mathlib.Geometry.Convex.Set
public import Mathlib.LinearAlgebra.FiniteDimensional.Defs

import PaperLib.Optimization.GameTheory.Kakutani
import TauCeti.Analysis.Convex.StdSimplex

/-!
# Debreu–Glicksberg–Fan Equilibrium, Mixed Extensions, and Correlated Equilibria

This module establishes pure Nash equilibrium existence in continuous quasiconcave games, Nash's
equilibrium theorem for finite mixed extensions, and Aumann's correlated equilibrium structure:

- **Debreu–Glicksberg–Fan pure equilibrium theorem**: on nonempty compact strategy sets
  `S : ∀ i, Set (E i)` in finite-dimensional real normed spaces `E i` with payoffs `u i` continuous
  on `Set.pi Set.univ S` and quasiconcave in each player's own variable, the pure Nash equilibrium
  set is nonempty and compact (`GameTheory.exists_isNashEquilibriumOn_of_quasiconcaveOn`,
  `GameTheory.debreu_glicksberg_fan`), proved by applying `GameTheory.kakutani_fixed_point` to the
  joint `argmaxOn` best-response correspondence.
- **Multilinear and mixed extensions**: multilinear expected payoffs on ambient weight profiles
  (`GameTheory.multilinearPayoff`) and standard probability simplices (`GameTheory.mixedPayoff`),
  point-mass agreement (`GameTheory.mixedPayoff_single`), coordinatewise linearity
  (`GameTheory.mixedPayoff_update_eq_sum`), mixed-strategy Nash equilibria
  (`GameTheory.IsMixedNashEquilibrium`), pure-deviation and support indifference characterizations
  (`GameTheory.isMixedNashEquilibrium_iff_pure`, `GameTheory.isMixedNashEquilibrium_iff_support`),
  and Nash's mixed equilibrium existence and compactness theorems
  (`GameTheory.exists_isMixedNashEquilibrium`, `GameTheory.isCompact_setOf_isMixedNashEquilibrium`).
- **Aumann correlated equilibria**: obedience characterization against all departure rules
  (`GameTheory.IsCorrelatedEquilibrium`) and pairwise recommendation switches
  (`GameTheory.isCorrelatedEquilibrium_iff_pairwise`,
  `GameTheory.isCorrelatedEquilibrium_iff_pairwise_le`), convex-combination closure, convexity,
  closedness, and compactness both in `Convexity.StdSimplex` and in ambient weight space
  (`GameTheory.IsCorrelatedEquilibrium.convexCombPair`,
  `GameTheory.isConvexSet_setOf_isCorrelatedEquilibrium`,
  `GameTheory.isCompact_setOf_isCorrelatedEquilibrium`,
  `GameTheory.convex_setOf_correlatedEquilibrium_weights`,
  `GameTheory.isCompact_setOf_correlatedEquilibrium_weights`), independent product distributions
  (`GameTheory.productStdSimplex`), embedding of mixed Nash equilibria into correlated equilibria
  (`GameTheory.IsMixedNashEquilibrium.isCorrelatedEquilibrium_productStdSimplex`), and correlated
  equilibrium existence (`GameTheory.exists_isCorrelatedEquilibrium`).
- **Matching Pennies mixed and correlated witnesses**: unique mixed Nash equilibrium at the uniform
  coin-flip profile `fun _ ↦ Convexity.StdSimplex.barycenter`
  (`GameTheory.isMixedNashEquilibrium_matchingPennies_iff`,
  `GameTheory.existsUnique_isMixedNashEquilibrium_matchingPennies`), uniform joint distribution on
  `Fin 2 → Fin 2`, non-equilibrium of all pure profiles, and `[Nontrivial]` positive and negative
  separation witnesses for `IsMixedNashEquilibrium` and `IsCorrelatedEquilibrium`.

## Main declarations

- `GameTheory.exists_isNashEquilibriumOn_of_quasiconcaveOn`, `GameTheory.debreu_glicksberg_fan`:
  pure Nash equilibrium existence and compactness for continuous quasiconcave games.
- `GameTheory.multilinearPayoff`, `GameTheory.mixedPayoff`, `GameTheory.mixedPayoff_single`,
  `GameTheory.mixedPayoff_update_eq_sum`: multilinear expected payoffs on weight spaces and
  standard simplices with pure agreement and unilateral linearity.
- `GameTheory.IsMixedNashEquilibrium`, `GameTheory.isMixedNashEquilibrium_iff_pure`,
  `GameTheory.isMixedNashEquilibrium_iff_support`, `GameTheory.exists_isMixedNashEquilibrium`,
  `GameTheory.isCompact_setOf_isMixedNashEquilibrium`: mixed-strategy Nash equilibria, support
  indifference, and Nash's theorem.
- `GameTheory.IsCorrelatedEquilibrium`, `GameTheory.isCorrelatedEquilibrium_iff_pairwise`,
  `GameTheory.productStdSimplex`,
  `GameTheory.IsMixedNashEquilibrium.isCorrelatedEquilibrium_productStdSimplex`,
  `GameTheory.exists_isCorrelatedEquilibrium`: Aumann correlated equilibria, pairwise switch
  characterization, product simplex embedding, convexity, compactness, and existence.
- `GameTheory.isMixedNashEquilibrium_matchingPennies_iff`,
  `GameTheory.existsUnique_isMixedNashEquilibrium_matchingPennies`: unique uniform mixed Nash
  equilibrium of Matching Pennies and `[Nontrivial]` separation witnesses.

## References

* Stefanos Leonardos, Georgios Piliouras, *Exploration-Exploitation in Multi-Agent Learning:
  Catastrophe Theory Meets Game Theory*, arXiv:2012.03083 (2020) (source licensed under CC BY
  4.0).
-/

@[expose] public section

namespace GameTheory

/-! ### Debreu–Glicksberg–Fan pure equilibrium theorem -/

section DebreuGlicksbergFan

/-- Continuity of `(x, y) ↦ Function.update x i y` on a product of topological spaces. -/
private lemma continuous_uncurry_update {ι : Type*} [DecidableEq ι] {X : ι → Type*}
    [∀ j, TopologicalSpace (X j)] (i : ι) :
    Continuous (fun p : (∀ j, X j) × X i ↦ Function.update p.1 i p.2) := by
  refine continuous_pi fun j ↦ ?_
  by_cases hji : j = i
  · subst hji; simp_rw [Function.update_self]; exact continuous_snd
  · simp_rw [Function.update_of_ne hji]; exact (continuous_apply j).comp continuous_fst

/-- **Debreu–Glicksberg–Fan pure equilibrium theorem**: let $\iota$ be a finite player set, let
$E_i$ be finite-dimensional real normed spaces with nonempty compact subsets $S_i \subseteq E_i$,
and let $u_i : \prod_j E_j \to \mathbb{R}$ be continuous on $\prod_j S_j$ such that for every
$i \in \iota$ and $x \in \prod_j S_j$, the unilateral section $y \mapsto u_i(x_{-i}, y)$ is
quasiconcave on $S_i$ (which automatically entails convexity of $S_i$). Then $u$ admits at least
one constrained pure Nash equilibrium on $S$. -/
theorem exists_isNashEquilibriumOn_of_quasiconcaveOn {ι : Type*} [Finite ι] [DecidableEq ι]
    {E : ι → Type*} [∀ i, NormedAddCommGroup (E i)] [∀ i, NormedSpace ℝ (E i)]
    [∀ i, FiniteDimensional ℝ (E i)] {S : ∀ i, Set (E i)} {u : ι → (∀ j, E j) → ℝ}
    (hne : ∀ i, (S i).Nonempty) (hcomp : ∀ i, IsCompact (S i))
    (hcont : ∀ i, ContinuousOn (u i) (Set.pi Set.univ S))
    (hqc : ∀ i, ∀ x ∈ Set.pi Set.univ S,
      QuasiconcaveOn ℝ (S i) (fun y ↦ u i (Function.update x i y))) :
    ∃ x, IsNashEquilibriumOn S u x := by
  let _ : Fintype ι := Fintype.ofFinite ι
  let K : Set (∀ i, E i) := Set.pi Set.univ S
  obtain ⟨x₀, hx₀⟩ := Classical.axiomOfChoice hne
  have hx₀K : x₀ ∈ K := fun i _ ↦ hx₀ i
  have hK_ne : K.Nonempty := ⟨x₀, hx₀K⟩
  have hK_comp : IsCompact K := isCompact_univ_pi hcomp
  have hK_conv : Convex ℝ K := convex_pi fun i _ ↦ (hqc i x₀ hx₀K).convex
  let f (i : ι) (x : ∀ j, E j) (y : E i) : ℝ := u i (Function.update x i y)
  let B (x : ∀ j, E j) : Set (∀ j, E j) := Set.pi Set.univ fun i ↦ argmaxOn (S i) (f i) x
  have hf_cont (i : ι) : ContinuousOn (Function.uncurry (f i)) (K ×ˢ S i) := by
    refine (hcont i).comp (continuous_uncurry_update i).continuousOn ?_
    rintro ⟨x, y⟩ ⟨hx, hy⟩ j -
    by_cases hji : j = i
    · subst hji; simpa only [Function.update_self] using hy
    · simpa only [Function.update_of_ne hji] using hx j (Set.mem_univ j)
  have hB_sub : ∀ x ∈ K, B x ⊆ K :=
    fun x _ y hy i _ ↦ argmaxOn_subset (hy i (Set.mem_univ i))
  have hB_ne : ∀ x ∈ K, (B x).Nonempty := by
    intro x hx
    obtain ⟨y, hy⟩ := Classical.axiomOfChoice fun i ↦
      nonempty_argmaxOn (hne i) (hcomp i)
        ((hf_cont i).comp (Continuous.prodMk_right x).continuousOn fun y hy ↦ ⟨hx, hy⟩)
    exact ⟨y, fun i _ ↦ hy i⟩
  have hB_conv : ∀ x ∈ K, Convex ℝ (B x) :=
    fun x hx ↦ convex_pi fun i _ ↦ convex_argmaxOn (hqc i x hx)
  have hB_closed : HasClosedGraphOn K K B :=
    HasClosedGraphOn.pi fun i ↦ hasClosedGraphOn_argmaxOn (hf_cont i)
  obtain ⟨x, -, hxB⟩ :=
    kakutani_fixed_point hK_ne hK_comp hK_conv hB_sub hB_ne hB_conv hB_closed
  refine ⟨x, isNashEquilibriumOn_iff_forall_isBestResponseOn.mpr fun i ↦ ?_⟩
  rw [isBestResponseOn_iff]
  simpa only [mem_argmaxOn_iff, f] using hxB i (Set.mem_univ i)

/-- **Debreu–Glicksberg–Fan theorem (nonemptiness and compactness)**: under the hypotheses of
`exists_isNashEquilibriumOn_of_quasiconcaveOn`, the set of constrained pure Nash equilibria on $S$
is both nonempty and compact. -/
theorem debreu_glicksberg_fan {ι : Type*} [Finite ι] [DecidableEq ι]
    {E : ι → Type*} [∀ i, NormedAddCommGroup (E i)] [∀ i, NormedSpace ℝ (E i)]
    [∀ i, FiniteDimensional ℝ (E i)] {S : ∀ i, Set (E i)} {u : ι → (∀ j, E j) → ℝ}
    (hne : ∀ i, (S i).Nonempty) (hcomp : ∀ i, IsCompact (S i))
    (hcont : ∀ i, ContinuousOn (u i) (Set.pi Set.univ S))
    (hqc : ∀ i, ∀ x ∈ Set.pi Set.univ S,
      QuasiconcaveOn ℝ (S i) (fun y ↦ u i (Function.update x i y))) :
    {x : ∀ i, E i | IsNashEquilibriumOn S u x}.Nonempty ∧
      IsCompact {x : ∀ i, E i | IsNashEquilibriumOn S u x} :=
  ⟨exists_isNashEquilibriumOn_of_quasiconcaveOn hne hcomp hcont hqc,
    isCompact_setOf_isNashEquilibriumOn hcomp hcont⟩

end DebreuGlicksbergFan

/-! ### Multilinear payoffs, mixed extensions, and Nash's theorem -/

section MixedExtension

/-- Multilinear extension $U_i(w) = \sum_{a \in \prod_j A_j} (\prod_j w_j(a_j))\, u_i(a)$ of player
$i$'s finite-game payoff to ambient real weight profiles $w \in \prod_j \mathbb{R}^{A_j}$. -/
noncomputable def multilinearPayoff {ι : Type*} [Fintype ι] {A : ι → Type*} [∀ i, Fintype (A i)]
    (u : ι → (∀ j, A j) → ℝ) (i : ι) (w : ∀ j, A j → ℝ) : ℝ :=
  let _ : DecidableEq ι := Classical.decEq ι
  ∑ a : (∀ j, A j), (∏ j, w j (a j)) * u i a

/-- Explicit summation formula for `multilinearPayoff`. -/
theorem multilinearPayoff_def {ι : Type*} [Fintype ι] [DecidableEq ι] {A : ι → Type*}
    [∀ i, Fintype (A i)] (u : ι → (∀ j, A j) → ℝ) (i : ι) (w : ∀ j, A j → ℝ) :
    multilinearPayoff u i w = ∑ a : (∀ j, A j), (∏ j, w j (a j)) * u i a := by
  dsimp only [multilinearPayoff]
  exact congrArg (fun inst : Fintype (∀ j, A j) ↦
    @Finset.sum (∀ j, A j) ℝ _ (@Finset.univ _ inst)
      (fun a ↦ (∏ j, w j (a j)) * u i a)) (Subsingleton.elim _ _)

/-- Pointwise evaluation formula for `multilinearPayoff`. -/
@[grind =]
theorem multilinearPayoff_apply {ι : Type*} [Fintype ι] [DecidableEq ι] {A : ι → Type*}
    [∀ i, Fintype (A i)] {u : ι → (∀ j, A j) → ℝ} {i : ι} {w : ∀ j, A j → ℝ} :
    multilinearPayoff u i w = ∑ a : (∀ j, A j), (∏ j, w j (a j)) * u i a :=
  multilinearPayoff_def u i w

/-- Continuity of the polynomial map `multilinearPayoff u i` on $\prod_j \mathbb{R}^{A_j}$. -/
@[fun_prop]
theorem continuous_multilinearPayoff {ι : Type*} [Fintype ι] {A : ι → Type*} [∀ i, Fintype (A i)]
    (u : ι → (∀ j, A j) → ℝ) (i : ι) :
    Continuous (multilinearPayoff u i) := by
  classical
  have heq : multilinearPayoff u i =
      fun w : ∀ j, A j → ℝ ↦ ∑ a : (∀ j, A j), (∏ j, w j (a j)) * u i a := by
    ext w; exact multilinearPayoff_apply
  rw [heq]; fun_prop

/-- Evaluating `multilinearPayoff` on coordinate point-mass vectors `Pi.single (a j) 1` recovers
the pure-strategy payoff `u i a`. -/
@[simp]
theorem multilinearPayoff_pi_single {ι : Type*} [Fintype ι] {A : ι → Type*} [∀ i, Fintype (A i)]
    [∀ j, DecidableEq (A j)] (u : ι → (∀ j, A j) → ℝ) (i : ι) (a : ∀ j, A j) :
    multilinearPayoff u i (fun j ↦ Pi.single (a j) (1 : ℝ)) = u i a := by
  classical
  rw [multilinearPayoff_apply, Finset.sum_eq_single a]
  · simp
  · intro c _ hca
    have ⟨j, hj⟩ : ∃ j, c j ≠ a j := by
      by_contra hall; push Not at hall; exact hca (funext hall)
    rw [Finset.prod_eq_zero (Finset.mem_univ j) (by simp [Pi.single_eq_of_ne hj]), zero_mul]
  · intro ha; exact (ha (Finset.mem_univ a)).elim

/-- Coordinatewise linearity of `multilinearPayoff` in any player $j$'s weight vector $v \in
\mathbb{R}^{A_j}$. -/
theorem multilinearPayoff_update_any_eq_sum {ι : Type*} [Fintype ι] [DecidableEq ι]
    {A : ι → Type*} [∀ k, Fintype (A k)] (u : ι → (∀ k, A k) → ℝ) (i j : ι) [DecidableEq (A j)]
    (w : ∀ k, A k → ℝ) (v : A j → ℝ) :
    multilinearPayoff u i (Function.update w j v) =
      ∑ b : A j, v b * multilinearPayoff u i (Function.update w j (Pi.single b 1)) := by
  simp_rw [multilinearPayoff_apply, Finset.mul_sum]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun a _ ↦ ?_
  rw [Finset.sum_eq_single (a j)]
  · rw [← mul_assoc]; congr 1
    rw [← Finset.mul_prod_erase Finset.univ _ (Finset.mem_univ j),
      ← Finset.mul_prod_erase Finset.univ
        (fun k ↦ Function.update w j (Pi.single (a j) (1 : ℝ)) k (a k)) (Finset.mem_univ j),
      ← mul_assoc]
    simp only [Function.update_self, Pi.single_eq_same, mul_one]; congr 1
    exact Finset.prod_congr rfl fun k hk ↦ by simp [Finset.ne_of_mem_erase hk]
  · intro b _ hba
    have h0 : ∏ k, Function.update w j (Pi.single b (1 : ℝ)) k (a k) = 0 :=
      Finset.prod_eq_zero (Finset.mem_univ j) (by simp [Pi.single_eq_of_ne' hba])
    rw [h0, zero_mul, mul_zero]
  · intro ha; exact (ha (Finset.mem_univ (a j))).elim

/-- Unilateral linearity of `multilinearPayoff` in player $i$'s own weight vector $v \in
\mathbb{R}^{A_i}$. -/
theorem multilinearPayoff_update_eq_sum {ι : Type*} [Fintype ι] [DecidableEq ι]
    {A : ι → Type*} [∀ k, Fintype (A k)] (u : ι → (∀ k, A k) → ℝ) (i : ι) [DecidableEq (A i)]
    (w : ∀ k, A k → ℝ) (v : A i → ℝ) :
    multilinearPayoff u i (Function.update w i v) =
      ∑ b : A i, v b * multilinearPayoff u i (Function.update w i (Pi.single b 1)) :=
  multilinearPayoff_update_any_eq_sum u i i w v

/-- Multilinear expected payoff $U_i(\sigma) = \sum_{a \in \prod_j A_j} (\prod_j \sigma_j(a_j))\,
u_i(a)$ of player $i$ under a mixed-strategy profile $\sigma \in \prod_j \Delta(A_j)$. -/
noncomputable def mixedPayoff {ι : Type*} [Fintype ι] {A : ι → Type*} [∀ i, Fintype (A i)]
    (u : ι → (∀ j, A j) → ℝ) (i : ι) (σ : ∀ j, Convexity.StdSimplex ℝ (A j)) : ℝ :=
  let _ : DecidableEq ι := Classical.decEq ι
  ∑ a : (∀ j, A j), (∏ j, (σ j).weights (a j)) * u i a

/-- Explicit summation formula for `mixedPayoff`. -/
theorem mixedPayoff_def {ι : Type*} [Fintype ι] [DecidableEq ι] {A : ι → Type*}
    [∀ i, Fintype (A i)] (u : ι → (∀ j, A j) → ℝ) (i : ι)
    (σ : ∀ j, Convexity.StdSimplex ℝ (A j)) :
    mixedPayoff u i σ = ∑ a : (∀ j, A j), (∏ j, (σ j).weights (a j)) * u i a := by
  dsimp only [mixedPayoff]
  exact congrArg (fun inst : Fintype (∀ j, A j) ↦
    @Finset.sum (∀ j, A j) ℝ _ (@Finset.univ _ inst)
      (fun a ↦ (∏ j, (σ j).weights (a j)) * u i a)) (Subsingleton.elim _ _)

/-- Pointwise evaluation formula for `mixedPayoff`. -/
@[grind =]
theorem mixedPayoff_apply {ι : Type*} [Fintype ι] [DecidableEq ι] {A : ι → Type*}
    [∀ i, Fintype (A i)] {u : ι → (∀ j, A j) → ℝ} {i : ι}
    {σ : ∀ j, Convexity.StdSimplex ℝ (A j)} :
    mixedPayoff u i σ = ∑ a : (∀ j, A j), (∏ j, (σ j).weights (a j)) * u i a :=
  mixedPayoff_def u i σ

/-- Compatibility of `mixedPayoff` with `multilinearPayoff` via simplex weight vectors. -/
theorem mixedPayoff_eq_multilinearPayoff {ι : Type*} [Fintype ι] {A : ι → Type*}
    [∀ i, Fintype (A i)] (u : ι → (∀ j, A j) → ℝ) (i : ι)
    (σ : ∀ j, Convexity.StdSimplex ℝ (A j)) :
    mixedPayoff u i σ = multilinearPayoff u i (fun j ↦ ⇑(σ j).weights) :=
  rfl

/-- Continuity of `mixedPayoff u i` on the product of standard simplices. -/
@[fun_prop]
theorem continuous_mixedPayoff {ι : Type*} [Fintype ι] {A : ι → Type*} [∀ i, Fintype (A i)]
    (u : ι → (∀ j, A j) → ℝ) (i : ι) :
    Continuous (mixedPayoff u i) := by
  have hw : Continuous (fun (σ : ∀ j, Convexity.StdSimplex ℝ (A j)) j (b : A j) ↦
      (σ j).weights b) :=
    continuous_pi fun j ↦ continuous_pi fun b ↦
      (Convexity.StdSimplex.continuous_weights_apply ℝ b).comp (continuous_apply j)
  exact (continuous_multilinearPayoff u i).comp hw

/-- Evaluating `mixedPayoff` on pure point-mass simplices `Convexity.StdSimplex.single (a j)`
recovers the pure-strategy payoff `u i a`. -/
@[simp]
theorem mixedPayoff_single {ι : Type*} [Fintype ι] {A : ι → Type*} [∀ i, Fintype (A i)]
    (u : ι → (∀ j, A j) → ℝ) (i : ι) (a : ∀ j, A j) :
    mixedPayoff u i (fun j ↦ Convexity.StdSimplex.single (a j)) = u i a := by
  classical
  rw [mixedPayoff_eq_multilinearPayoff]
  have hsingle : (fun j ↦ (⇑(Convexity.StdSimplex.single (R := ℝ) (a j)).weights : A j → ℝ)) =
      fun j ↦ Pi.single (a j) (1 : ℝ) := by
    ext j b
    simp [Convexity.StdSimplex.weights_single, Finsupp.single_apply, Pi.single_apply]
  rw [hsingle, multilinearPayoff_pi_single]

/-- Coordinatewise linearity of `mixedPayoff` in any player $j$'s mixed strategy $\tau \in
\Delta(A_j)$. -/
theorem mixedPayoff_update_any_eq_sum {ι : Type*} [Fintype ι] [DecidableEq ι]
    {A : ι → Type*} [∀ k, Fintype (A k)] (u : ι → (∀ k, A k) → ℝ) (i j : ι)
    (σ : ∀ k, Convexity.StdSimplex ℝ (A k)) (τ : Convexity.StdSimplex ℝ (A j)) :
    mixedPayoff u i (Function.update σ j τ) =
      ∑ b : A j, τ.weights b * mixedPayoff u i (Function.update σ j (.single b)) := by
  classical
  simp_rw [mixedPayoff_eq_multilinearPayoff]
  have hupd_τ : (fun k ↦ (⇑(Function.update σ j τ k).weights : A k → ℝ)) =
      Function.update (fun k ↦ ⇑(σ k).weights) j ⇑τ.weights := by
    ext k b
    by_cases hkj : k = j
    · subst hkj; simp
    · simp [hkj]
  have hupd_b (b : A j) :
      (fun k ↦ (⇑(Function.update σ j (.single b) k).weights : A k → ℝ)) =
        Function.update (fun k ↦ ⇑(σ k).weights) j (Pi.single b 1) := by
    ext k c
    by_cases hkj : k = j
    · subst hkj
      simp [Convexity.StdSimplex.weights_single, Finsupp.single_apply, Pi.single_apply]
    · simp [hkj]
  rw [hupd_τ, multilinearPayoff_update_any_eq_sum]
  exact Finset.sum_congr rfl fun b _ ↦ by rw [hupd_b]

/-- Unilateral linearity of `mixedPayoff`: player $i$'s expected payoff under unilateral replacement
$\tau \in \Delta(A_i)$ is the $\tau$-weighted average of pure-action deviation payoffs. -/
theorem mixedPayoff_update_eq_sum {ι : Type*} [Fintype ι] [DecidableEq ι]
    {A : ι → Type*} [∀ k, Fintype (A k)] (u : ι → (∀ k, A k) → ℝ) (i : ι)
    (σ : ∀ k, Convexity.StdSimplex ℝ (A k)) (τ : Convexity.StdSimplex ℝ (A i)) :
    mixedPayoff u i (Function.update σ i τ) =
      ∑ b : A i, τ.weights b * mixedPayoff u i (Function.update σ i (.single b)) :=
  mixedPayoff_update_any_eq_sum u i i σ τ

/-- Mixed-strategy profile $\sigma \in \prod_j \Delta(A_j)$ is a mixed-strategy Nash equilibrium of
finite game $u$ if $\sigma$ is a pure Nash equilibrium of the expected-payoff game
`mixedPayoff u`. -/
def IsMixedNashEquilibrium {ι : Type*} [Fintype ι] [DecidableEq ι] {A : ι → Type*}
    [∀ i, Fintype (A i)] (u : ι → (∀ j, A j) → ℝ)
    (σ : ∀ j, Convexity.StdSimplex ℝ (A j)) : Prop :=
  IsNashEquilibrium (mixedPayoff u) σ

/-- Definitional equality for `IsMixedNashEquilibrium`. -/
theorem isMixedNashEquilibrium_def {ι : Type*} [Fintype ι] [DecidableEq ι] {A : ι → Type*}
    [∀ i, Fintype (A i)] (u : ι → (∀ j, A j) → ℝ)
    (σ : ∀ j, Convexity.StdSimplex ℝ (A j)) :
    IsMixedNashEquilibrium u σ = IsNashEquilibrium (mixedPayoff u) σ :=
  rfl

/-- Logical equivalence between `IsMixedNashEquilibrium` and `IsNashEquilibrium (mixedPayoff u)`. -/
theorem isMixedNashEquilibrium_iff_isNashEquilibrium {ι : Type*} [Fintype ι] [DecidableEq ι]
    {A : ι → Type*} [∀ i, Fintype (A i)] {u : ι → (∀ j, A j) → ℝ}
    {σ : ∀ j, Convexity.StdSimplex ℝ (A j)} :
    IsMixedNashEquilibrium u σ ↔ IsNashEquilibrium (mixedPayoff u) σ :=
  Iff.rfl

/-- Unilateral mixed-deviation characterization of `IsMixedNashEquilibrium`. -/
@[grind =]
theorem isMixedNashEquilibrium_iff {ι : Type*} [Fintype ι] [DecidableEq ι] {A : ι → Type*}
    [∀ i, Fintype (A i)] {u : ι → (∀ j, A j) → ℝ}
    {σ : ∀ j, Convexity.StdSimplex ℝ (A j)} :
    IsMixedNashEquilibrium u σ ↔
      ∀ i (τ : Convexity.StdSimplex ℝ (A i)),
        mixedPayoff u i (Function.update σ i τ) ≤ mixedPayoff u i σ :=
  isNashEquilibrium_iff

/-- Equivalence between `IsMixedNashEquilibrium u σ` and constrained pure Nash equilibrium of
`multilinearPayoff u` on the embedded simplex weight sets in $\prod_i \mathbb{R}^{A_i}$. -/
theorem isNashEquilibriumOn_range_weights_multilinearPayoff_iff {ι : Type*} [Fintype ι]
    [DecidableEq ι] {A : ι → Type*} [∀ i, Fintype (A i)] {u : ι → (∀ j, A j) → ℝ}
    {σ : ∀ j, Convexity.StdSimplex ℝ (A j)} :
    IsNashEquilibriumOn
        (fun i ↦ Set.range fun s : Convexity.StdSimplex ℝ (A i) ↦ (⇑s.weights : A i → ℝ))
        (multilinearPayoff u) (fun i ↦ ⇑(σ i).weights) ↔
      IsMixedNashEquilibrium u σ := by
  rw [isNashEquilibriumOn_iff, isMixedNashEquilibrium_iff]
  have hmem : ∀ i, (⇑(σ i).weights : A i → ℝ) ∈
      Set.range fun s : Convexity.StdSimplex ℝ (A i) ↦ (⇑s.weights : A i → ℝ) :=
    fun i ↦ ⟨σ i, rfl⟩
  simp only [hmem, implies_true, true_and, Set.forall_mem_range]
  refine forall_congr' fun i ↦ forall_congr' fun τ ↦ ?_
  have hupd : Function.update (fun j ↦ (⇑(σ j).weights : A j → ℝ)) i ⇑τ.weights =
      fun j ↦ ⇑(Function.update σ i τ j).weights := by
    ext j b
    by_cases hji : j = i
    · subst hji; simp
    · simp [hji]
  rw [hupd, ← mixedPayoff_eq_multilinearPayoff, ← mixedPayoff_eq_multilinearPayoff]

/-- **Pure-deviation criterion for mixed Nash equilibrium**: $\sigma$ is a mixed-strategy Nash
equilibrium if and only if no player can profitably deviate to any pure point mass
`Convexity.StdSimplex.single b`. -/
theorem isMixedNashEquilibrium_iff_pure {ι : Type*} [Fintype ι] [DecidableEq ι]
    {A : ι → Type*} [∀ i, Fintype (A i)] {u : ι → (∀ j, A j) → ℝ}
    {σ : ∀ j, Convexity.StdSimplex ℝ (A j)} :
    IsMixedNashEquilibrium u σ ↔
      ∀ i (b : A i), mixedPayoff u i (Function.update σ i (.single b)) ≤ mixedPayoff u i σ := by
  rw [isMixedNashEquilibrium_iff]
  refine ⟨fun h i b ↦ h i (.single b), fun h i τ ↦ ?_⟩
  rw [mixedPayoff_update_eq_sum]
  calc
    ∑ b : A i, τ.weights b * mixedPayoff u i (Function.update σ i (.single b))
      ≤ ∑ b : A i, τ.weights b * mixedPayoff u i σ :=
        Finset.sum_le_sum fun b _ ↦ mul_le_mul_of_nonneg_left (h i b) (τ.weights_nonneg b)
    _ = (∑ b : A i, τ.weights b) * mixedPayoff u i σ := (Finset.sum_mul _ _ _).symm
    _ = mixedPayoff u i σ := by rw [τ.total_of_fintype, one_mul]

/-- A pure point-mass profile `fun i ↦ Convexity.StdSimplex.single (a i)` is a mixed-strategy Nash
equilibrium if and only if `a` is a pure-strategy Nash equilibrium of `u`. -/
@[simp]
theorem isMixedNashEquilibrium_single_iff {ι : Type*} [Fintype ι] [DecidableEq ι]
    {A : ι → Type*} [∀ i, Fintype (A i)] {u : ι → (∀ j, A j) → ℝ} {a : ∀ j, A j} :
    IsMixedNashEquilibrium u (fun i ↦ Convexity.StdSimplex.single (a i)) ↔
      IsNashEquilibrium u a := by
  rw [isMixedNashEquilibrium_iff_pure, isNashEquilibrium_iff]
  refine forall_congr' fun i ↦ forall_congr' fun b ↦ ?_
  have hupd : Function.update (fun j ↦ Convexity.StdSimplex.single (R := ℝ) (a j)) i (.single b) =
      fun j ↦ Convexity.StdSimplex.single (Function.update a i b j) := by
    ext j c
    by_cases hji : j = i
    · subst hji; simp
    · simp [hji]
  rw [hupd, mixedPayoff_single, mixedPayoff_single]

/-- **Active-support indifference identity**: at any mixed-strategy Nash equilibrium $\sigma$, every
pure action $a \in A_i$ played with positive probability $\sigma_i(a) > 0$ achieves player $i$'s
equilibrium expected payoff `mixedPayoff u i σ`. -/
theorem IsMixedNashEquilibrium.mixedPayoff_update_single_eq_of_pos {ι : Type*} [Fintype ι]
    [DecidableEq ι] {A : ι → Type*} [∀ i, Fintype (A i)] {u : ι → (∀ j, A j) → ℝ}
    {σ : ∀ j, Convexity.StdSimplex ℝ (A j)} (h : IsMixedNashEquilibrium u σ) {i : ι} {a : A i}
    (ha : 0 < (σ i).weights a) :
    mixedPayoff u i (Function.update σ i (.single a)) = mixedPayoff u i σ := by
  have hpure := isMixedNashEquilibrium_iff_pure.mp h i
  refine le_antisymm (hpure a) ?_
  by_contra hlt; push Not at hlt
  have hself : mixedPayoff u i σ =
      ∑ c : A i, (σ i).weights c * mixedPayoff u i (Function.update σ i (.single c)) := by
    simpa only [Function.update_eq_self] using mixedPayoff_update_eq_sum u i σ (σ i)
  have hstrict :
      ∑ c : A i, (σ i).weights c * mixedPayoff u i (Function.update σ i (.single c)) <
        ∑ c : A i, (σ i).weights c * mixedPayoff u i σ :=
    Finset.sum_lt_sum
      (fun c _ ↦ mul_le_mul_of_nonneg_left (hpure c) ((σ i).weights_nonneg c))
      ⟨a, Finset.mem_univ a, mul_lt_mul_of_pos_left hlt ha⟩
  have hrhs : ∑ c : A i, (σ i).weights c * mixedPayoff u i σ = mixedPayoff u i σ := by
    rw [← Finset.sum_mul, (σ i).total_of_fintype, one_mul]
  linarith

/-- **Support indifference characterization of mixed Nash equilibrium**: $\sigma$ is a
mixed-strategy Nash equilibrium if and only if every action $a \in A_i$ in the support of $\sigma_i$
($\sigma_i(a) > 0$) weakly outperforms every alternative pure action $b \in A_i$ against
$\sigma_{-i}$. -/
theorem isMixedNashEquilibrium_iff_support {ι : Type*} [Fintype ι] [DecidableEq ι]
    {A : ι → Type*} [∀ i, Fintype (A i)] {u : ι → (∀ j, A j) → ℝ}
    {σ : ∀ j, Convexity.StdSimplex ℝ (A j)} :
    IsMixedNashEquilibrium u σ ↔
      ∀ i (a b : A i), 0 < (σ i).weights a →
        mixedPayoff u i (Function.update σ i (.single b)) ≤
          mixedPayoff u i (Function.update σ i (.single a)) := by
  constructor
  · intro h i a b ha
    rw [h.mixedPayoff_update_single_eq_of_pos ha]
    exact isMixedNashEquilibrium_iff_pure.mp h i b
  · intro h
    rw [isMixedNashEquilibrium_iff_pure]
    intro i b
    have hself : mixedPayoff u i σ =
        ∑ a : A i, (σ i).weights a * mixedPayoff u i (Function.update σ i (.single a)) := by
      simpa only [Function.update_eq_self] using mixedPayoff_update_eq_sum u i σ (σ i)
    have hconst : mixedPayoff u i (Function.update σ i (.single b)) =
        ∑ a : A i, (σ i).weights a * mixedPayoff u i (Function.update σ i (.single b)) := by
      rw [← Finset.sum_mul, (σ i).total_of_fintype, one_mul]
    rw [hconst, hself]
    refine Finset.sum_le_sum fun a _ ↦ ?_
    by_cases ha0 : (σ i).weights a = 0
    · simp [ha0]
    · exact mul_le_mul_of_nonneg_left
        (h i a b (lt_of_le_of_ne ((σ i).weights_nonneg a) (Ne.symm ha0)))
        ((σ i).weights_nonneg a)

/-- **Nash's mixed-strategy equilibrium theorem**: every finite strategic-form game with finite
player set $\iota$ and finite nonempty action sets $A_i$ admits at least one mixed-strategy Nash
equilibrium. -/
theorem exists_isMixedNashEquilibrium {ι : Type*} [Fintype ι] [DecidableEq ι]
    {A : ι → Type*} [∀ i, Fintype (A i)] [∀ i, Nonempty (A i)]
    (u : ι → (∀ j, A j) → ℝ) :
    ∃ σ : ∀ j, Convexity.StdSimplex ℝ (A j), IsMixedNashEquilibrium u σ := by
  classical
  let S (i : ι) : Set (A i → ℝ) :=
    Set.range fun s : Convexity.StdSimplex ℝ (A i) ↦ (⇑s.weights : A i → ℝ)
  have hne (i : ι) : (S i).Nonempty := Set.range_nonempty _
  have hcomp (i : ι) : IsCompact (S i) :=
    isCompact_range (Convexity.StdSimplex.isEmbedding_toFun_comp_weights ℝ (A i)).continuous
  have hcont (i : ι) : ContinuousOn (multilinearPayoff u i) (Set.pi Set.univ S) :=
    (continuous_multilinearPayoff u i).continuousOn
  have hqc (i : ι) (w : ∀ j, A j → ℝ) :
      QuasiconcaveOn ℝ (S i) (fun v ↦ multilinearPayoff u i (Function.update w i v)) := by
    let L : (A i → ℝ) →ₗ[ℝ] ℝ :=
      { toFun := fun v ↦
          ∑ b : A i, v b * multilinearPayoff u i (Function.update w i (Pi.single b 1))
        map_add' := fun v₁ v₂ ↦ by simp [add_mul, Finset.sum_add_distrib]
        map_smul' := fun c v ↦ by simp [mul_assoc, Finset.mul_sum] }
    have hL : (fun v ↦ multilinearPayoff u i (Function.update w i v)) = ⇑L :=
      funext fun v ↦ multilinearPayoff_update_eq_sum u i w v
    rw [hL]
    have hconv := Convexity.StdSimplex.convex_range_toFun_comp_weights ℝ (A i)
    exact (L.concaveOn hconv).quasiconcaveOn
  obtain ⟨w, hw⟩ := exists_isNashEquilibriumOn_of_quasiconcaveOn hne hcomp hcont
    (fun i w _ ↦ hqc i w)
  obtain ⟨σ, hσ⟩ := Classical.axiomOfChoice fun i ↦ hw.mem i
  have hw_eq : w = fun i ↦ (⇑(σ i).weights : A i → ℝ) := funext fun i ↦ (hσ i).symm
  rw [hw_eq] at hw
  exact ⟨σ, isNashEquilibriumOn_range_weights_multilinearPayoff_iff.mp hw⟩

/-- Compactness of the set of mixed-strategy Nash equilibria of any finite game. -/
theorem isCompact_setOf_isMixedNashEquilibrium {ι : Type*} [Fintype ι] [DecidableEq ι]
    {A : ι → Type*} [∀ i, Fintype (A i)] (u : ι → (∀ j, A j) → ℝ) :
    IsCompact {σ : ∀ j, Convexity.StdSimplex ℝ (A j) | IsMixedNashEquilibrium u σ} := by
  have hcomp : IsCompact
      {σ : ∀ j, Convexity.StdSimplex ℝ (A j) |
        IsNashEquilibriumOn (fun _ ↦ Set.univ) (mixedPayoff u) σ} :=
    isCompact_setOf_isNashEquilibriumOn (fun _ ↦ isCompact_univ)
      (fun i ↦ (continuous_mixedPayoff u i).continuousOn)
  simpa only [isNashEquilibriumOn_univ_iff, ← isMixedNashEquilibrium_iff_isNashEquilibrium]
    using hcomp

end MixedExtension

/-! ### Aumann correlated equilibria: pairwise switches, convexity, and product simplices -/

section CorrelatedEquilibrium

/-- Joint probability distribution $\mu \in \Delta(\prod_j A_j)$ is an **Aumann correlated
equilibrium** of finite game $u$ if no player $i$ can strictly improve expected payoff by applying
any action-departure map $\varphi : A_i \to A_i$ to the recommended action $a_i$. -/
def IsCorrelatedEquilibrium {ι : Type*} [Fintype ι] [DecidableEq ι] {A : ι → Type*}
    [∀ i, Fintype (A i)] (u : ι → (∀ j, A j) → ℝ)
    (μ : Convexity.StdSimplex ℝ (∀ j, A j)) : Prop :=
  ∀ i (φ : A i → A i),
    ∑ a : (∀ j, A j), μ.weights a * u i (Function.update a i (φ (a i))) ≤
      ∑ a : (∀ j, A j), μ.weights a * u i a

/-- Definitional equality for `IsCorrelatedEquilibrium`. -/
theorem isCorrelatedEquilibrium_def {ι : Type*} [Fintype ι] [DecidableEq ι] {A : ι → Type*}
    [∀ i, Fintype (A i)] (u : ι → (∀ j, A j) → ℝ)
    (μ : Convexity.StdSimplex ℝ (∀ j, A j)) :
    IsCorrelatedEquilibrium u μ =
      (∀ i (φ : A i → A i),
        ∑ a : (∀ j, A j), μ.weights a * u i (Function.update a i (φ (a i))) ≤
          ∑ a : (∀ j, A j), μ.weights a * u i a) :=
  rfl

/-- Logical characterization of `IsCorrelatedEquilibrium`. -/
@[grind =]
theorem isCorrelatedEquilibrium_iff {ι : Type*} [Fintype ι] [DecidableEq ι] {A : ι → Type*}
    [∀ i, Fintype (A i)] {u : ι → (∀ j, A j) → ℝ}
    {μ : Convexity.StdSimplex ℝ (∀ j, A j)} :
    IsCorrelatedEquilibrium u μ ↔
      ∀ i (φ : A i → A i),
        ∑ a : (∀ j, A j), μ.weights a * u i (Function.update a i (φ (a i))) ≤
          ∑ a : (∀ j, A j), μ.weights a * u i a :=
  Iff.rfl

/-- A deterministic recommendation `Convexity.StdSimplex.single a` is a correlated equilibrium if
and only if `a` is a pure-strategy Nash equilibrium of `u`. -/
@[simp]
theorem isCorrelatedEquilibrium_single_iff {ι : Type*} [Fintype ι] [DecidableEq ι]
    {A : ι → Type*} [∀ i, Fintype (A i)] {u : ι → (∀ j, A j) → ℝ} {a : ∀ j, A j} :
    IsCorrelatedEquilibrium u (Convexity.StdSimplex.single a) ↔ IsNashEquilibrium u a := by
  classical
  rw [isCorrelatedEquilibrium_iff, isNashEquilibrium_iff]
  have heval (f : (∀ j, A j) → ℝ) :
      ∑ x : (∀ j, A j), (Convexity.StdSimplex.single (R := ℝ) a).weights x * f x = f a := by
    rw [Finset.sum_eq_single a]
    · simp
    · intro x _ hxa; simp [Finsupp.single_eq_of_ne' (Ne.symm hxa)]
    · intro ha; exact (ha (Finset.mem_univ a)).elim
  constructor
  · intro h i y
    have hφ := h i (fun _ ↦ y)
    rwa [heval, heval] at hφ
  · intro h i φ
    rw [heval, heval]
    exact h i (φ (a i))

/-- **Pairwise recommendation-switch characterization** of `IsCorrelatedEquilibrium` (gain-form):
$\mu$ is a correlated equilibrium if and only if for every player $i$ and every pair of actions
$b, c \in A_i$, switching from recommended action $b$ to $c$ yields nonpositive expected gain. -/
theorem isCorrelatedEquilibrium_iff_pairwise {ι : Type*} [Fintype ι] [DecidableEq ι]
    {A : ι → Type*} [∀ i, Fintype (A i)] [∀ i, DecidableEq (A i)]
    {u : ι → (∀ j, A j) → ℝ} {μ : Convexity.StdSimplex ℝ (∀ j, A j)} :
    IsCorrelatedEquilibrium u μ ↔
      ∀ i (b c : A i),
        ∑ a : (∀ j, A j) with a i = b, μ.weights a * (u i (Function.update a i c) - u i a) ≤ 0 := by
  rw [isCorrelatedEquilibrium_iff]
  constructor
  · intro h i b c
    let φ : A i → A i := Function.update id b c
    have hφ :
        ∑ a : (∀ j, A j), μ.weights a * (u i (Function.update a i (φ (a i))) - u i a) ≤ 0 := by
      simpa only [mul_sub, Finset.sum_sub_distrib, sub_nonpos] using h i φ
    have heq : (∑ a : (∀ j, A j) with a i = b,
        μ.weights a * (u i (Function.update a i c) - u i a)) =
          ∑ a : (∀ j, A j), μ.weights a * (u i (Function.update a i (φ (a i))) - u i a) := by
      rw [← Finset.sum_subset (Finset.filter_subset (fun a : ∀ j, A j ↦ a i = b) Finset.univ)]
      · refine Finset.sum_congr rfl fun a ha ↦ ?_
        have hab : a i = b := (Finset.mem_filter.mp ha).2
        simp [φ, hab]
      · intro a _ ha
        have hab : a i ≠ b := fun h' ↦ ha (Finset.mem_filter.mpr ⟨Finset.mem_univ a, h'⟩)
        simp [φ, hab]
    rwa [heq]
  · intro h i φ
    suffices ∑ a : (∀ j, A j), μ.weights a * (u i (Function.update a i (φ (a i))) - u i a) ≤ 0 by
      simpa only [mul_sub, Finset.sum_sub_distrib, sub_nonpos] using this
    rw [← Finset.sum_fiberwise_of_maps_to (g := fun a : (∀ j, A j) ↦ a i)
      (fun _ _ ↦ Finset.mem_univ _)]
    refine Finset.sum_nonpos fun b _ ↦ ?_
    have hcongr :
        (∑ a : (∀ j, A j) with a i = b,
          μ.weights a * (u i (Function.update a i (φ (a i))) - u i a)) =
        ∑ a : (∀ j, A j) with a i = b,
          μ.weights a * (u i (Function.update a i (φ b)) - u i a) :=
      Finset.sum_congr rfl fun a ha ↦ by rw [(Finset.mem_filter.mp ha).2]
    rw [hcongr]
    exact h i b (φ b)

/-- **Pairwise recommendation-switch characterization** of `IsCorrelatedEquilibrium` (two-sum
inequality form). -/
theorem isCorrelatedEquilibrium_iff_pairwise_le {ι : Type*} [Fintype ι] [DecidableEq ι]
    {A : ι → Type*} [∀ i, Fintype (A i)] [∀ i, DecidableEq (A i)]
    {u : ι → (∀ j, A j) → ℝ} {μ : Convexity.StdSimplex ℝ (∀ j, A j)} :
    IsCorrelatedEquilibrium u μ ↔
      ∀ i (b c : A i),
        ∑ a : (∀ j, A j) with a i = b, μ.weights a * u i (Function.update a i c) ≤
          ∑ a : (∀ j, A j) with a i = b, μ.weights a * u i a := by
  rw [isCorrelatedEquilibrium_iff_pairwise]
  refine forall_congr' fun i ↦ forall_congr' fun b ↦ forall_congr' fun c ↦ ?_
  simp only [mul_sub, Finset.sum_sub_distrib, sub_nonpos]

/-- Closure of `IsCorrelatedEquilibrium` under binary convex combinations in
`Convexity.StdSimplex ℝ (∀ j, A j)`. -/
theorem IsCorrelatedEquilibrium.convexCombPair {ι : Type*} [Fintype ι] [DecidableEq ι]
    {A : ι → Type*} [∀ i, Fintype (A i)] {u : ι → (∀ j, A j) → ℝ}
    {μ₁ μ₂ : Convexity.StdSimplex ℝ (∀ j, A j)}
    (h₁ : IsCorrelatedEquilibrium u μ₁) (h₂ : IsCorrelatedEquilibrium u μ₂)
    {s t : ℝ} (hs : 0 ≤ s) (ht : 0 ≤ t) (hst : s + t = 1) :
    IsCorrelatedEquilibrium u (Convexity.convexCombPair s t hs ht hst μ₁ μ₂) := by
  rw [isCorrelatedEquilibrium_iff] at h₁ h₂ ⊢
  intro i φ
  have hlin (f : (∀ j, A j) → ℝ) :
      ∑ a : (∀ j, A j), (Convexity.convexCombPair s t hs ht hst μ₁ μ₂).weights a * f a =
        s * (∑ a : (∀ j, A j), μ₁.weights a * f a) +
          t * (∑ a : (∀ j, A j), μ₂.weights a * f a) := by
    simp only [Convexity.StdSimplex.weights_convexCombPair, FunLike.coe_add, FunLike.coe_smul,
      Pi.add_apply, Pi.smul_apply, smul_eq_mul, add_mul, mul_assoc, Finset.sum_add_distrib,
      Finset.mul_sum]
  rw [hlin, hlin]
  exact add_le_add (mul_le_mul_of_nonneg_left (h₁ i φ) hs)
    (mul_le_mul_of_nonneg_left (h₂ i φ) ht)

/-- The set of correlated equilibria is a convex subset of `Convexity.StdSimplex ℝ (∀ j, A j)`. -/
theorem isConvexSet_setOf_isCorrelatedEquilibrium {ι : Type*} [Fintype ι] [DecidableEq ι]
    {A : ι → Type*} [∀ i, Fintype (A i)] (u : ι → (∀ j, A j) → ℝ) :
    Convexity.IsConvexSet ℝ
      {μ : Convexity.StdSimplex ℝ (∀ j, A j) | IsCorrelatedEquilibrium u μ} :=
  Convexity.IsConvexSet.of_convexCombPair_mem fun _ _ hs ht hst _ h₁ _ h₂ ↦
    h₁.convexCombPair h₂ hs ht hst

/-- The set of correlated equilibria is closed in `Convexity.StdSimplex ℝ (∀ j, A j)`. -/
theorem isClosed_setOf_isCorrelatedEquilibrium {ι : Type*} [Fintype ι] [DecidableEq ι]
    {A : ι → Type*} [∀ i, Fintype (A i)] (u : ι → (∀ j, A j) → ℝ) :
    IsClosed {μ : Convexity.StdSimplex ℝ (∀ j, A j) | IsCorrelatedEquilibrium u μ} := by
  have heq : {μ : Convexity.StdSimplex ℝ (∀ j, A j) | IsCorrelatedEquilibrium u μ} =
      ⋂ (i : ι) (φ : A i → A i),
        {μ : Convexity.StdSimplex ℝ (∀ j, A j) |
          ∑ a : (∀ j, A j), μ.weights a * u i (Function.update a i (φ (a i))) ≤
            ∑ a : (∀ j, A j), μ.weights a * u i a} := by
    ext μ; simp [isCorrelatedEquilibrium_iff]
  rw [heq]
  exact isClosed_iInter fun i ↦ isClosed_iInter fun φ ↦ isClosed_le (by fun_prop) (by fun_prop)

/-- The set of correlated equilibria is compact in `Convexity.StdSimplex ℝ (∀ j, A j)`. -/
theorem isCompact_setOf_isCorrelatedEquilibrium {ι : Type*} [Fintype ι] [DecidableEq ι]
    {A : ι → Type*} [∀ i, Fintype (A i)] (u : ι → (∀ j, A j) → ℝ) :
    IsCompact {μ : Convexity.StdSimplex ℝ (∀ j, A j) | IsCorrelatedEquilibrium u μ} :=
  (isClosed_setOf_isCorrelatedEquilibrium u).isCompact

/-- Characterization of the weight vectors of correlated equilibria as the intersection of the
standard simplex in $\mathbb{R}^{\prod_j A_j}$ with the linear obedience half-spaces. -/
theorem image_weights_setOf_isCorrelatedEquilibrium {ι : Type*} [Fintype ι] [DecidableEq ι]
    {A : ι → Type*} [∀ i, Fintype (A i)] (u : ι → (∀ j, A j) → ℝ) :
    (fun μ : Convexity.StdSimplex ℝ (∀ j, A j) ↦ (⇑μ.weights : (∀ j, A j) → ℝ)) ''
        {μ | IsCorrelatedEquilibrium u μ} =
      {w : (∀ j, A j) → ℝ |
        (∀ a, 0 ≤ w a) ∧ ∑ a, w a = 1 ∧
          ∀ i (φ : A i → A i),
            ∑ a, w a * u i (Function.update a i (φ (a i))) ≤ ∑ a, w a * u i a} := by
  ext w
  constructor
  · rintro ⟨μ, hμ, rfl⟩
    exact ⟨μ.weights_nonneg, μ.total_of_fintype, isCorrelatedEquilibrium_iff.mp hμ⟩
  · rintro ⟨hnonneg, hsum, hobey⟩
    obtain ⟨μ, hμw⟩ :=
      Convexity.StdSimplex.mem_range_toFun_comp_weights_iff.mpr ⟨hnonneg, hsum⟩
    refine ⟨μ, isCorrelatedEquilibrium_iff.mpr ?_, hμw⟩
    simpa only [hμw] using hobey

/-- Convexity of the correlated equilibrium weight polytope in $\mathbb{R}^{\prod_j A_j}$. -/
theorem convex_setOf_correlatedEquilibrium_weights {ι : Type*} [Fintype ι] [DecidableEq ι]
    {A : ι → Type*} [∀ i, Fintype (A i)] (u : ι → (∀ j, A j) → ℝ) :
    Convex ℝ
      {w : (∀ j, A j) → ℝ |
        (∀ a, 0 ≤ w a) ∧ ∑ a, w a = 1 ∧
          ∀ i (φ : A i → A i),
            ∑ a, w a * u i (Function.update a i (φ (a i))) ≤ ∑ a, w a * u i a} := by
  rintro w₁ ⟨hw₁_nn, hw₁_sum, hw₁_ob⟩ w₂ ⟨hw₂_nn, hw₂_sum, hw₂_ob⟩ s t hs ht hst
  refine ⟨fun a ↦ add_nonneg (mul_nonneg hs (hw₁_nn a)) (mul_nonneg ht (hw₂_nn a)), ?_,
    fun i φ ↦ ?_⟩
  · simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul, Finset.sum_add_distrib, ← Finset.mul_sum,
      hw₁_sum, hw₂_sum, mul_one, hst]
  · simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul, add_mul, mul_assoc,
      Finset.sum_add_distrib, ← Finset.mul_sum]
    exact add_le_add (mul_le_mul_of_nonneg_left (hw₁_ob i φ) hs)
      (mul_le_mul_of_nonneg_left (hw₂_ob i φ) ht)

/-- Closedness of the correlated equilibrium weight polytope in $\mathbb{R}^{\prod_j A_j}$. -/
theorem isClosed_setOf_correlatedEquilibrium_weights {ι : Type*} [Fintype ι] [DecidableEq ι]
    {A : ι → Type*} [∀ i, Fintype (A i)] (u : ι → (∀ j, A j) → ℝ) :
    IsClosed
      {w : (∀ j, A j) → ℝ |
        (∀ a, 0 ≤ w a) ∧ ∑ a, w a = 1 ∧
          ∀ i (φ : A i → A i),
            ∑ a, w a * u i (Function.update a i (φ (a i))) ≤ ∑ a, w a * u i a} := by
  rw [← image_weights_setOf_isCorrelatedEquilibrium]
  exact (Convexity.StdSimplex.isClosedEmbedding_toFun_comp_weights ℝ (∀ j, A j)).isClosedMap _
    (isClosed_setOf_isCorrelatedEquilibrium u)

/-- Compactness of the correlated equilibrium weight polytope in $\mathbb{R}^{\prod_j A_j}$. -/
theorem isCompact_setOf_correlatedEquilibrium_weights {ι : Type*} [Fintype ι] [DecidableEq ι]
    {A : ι → Type*} [∀ i, Fintype (A i)] (u : ι → (∀ j, A j) → ℝ) :
    IsCompact
      {w : (∀ j, A j) → ℝ |
        (∀ a, 0 ≤ w a) ∧ ∑ a, w a = 1 ∧
          ∀ i (φ : A i → A i),
            ∑ a, w a * u i (Function.update a i (φ (a i))) ≤ ∑ a, w a * u i a} := by
  rw [← image_weights_setOf_isCorrelatedEquilibrium]
  exact (isCompact_setOf_isCorrelatedEquilibrium u).image
    (Convexity.StdSimplex.isEmbedding_toFun_comp_weights ℝ (∀ j, A j)).continuous

/-- Independent product distribution $\bigotimes_{i \in \iota} \sigma_i \in \Delta(\prod_i A_i)$
associated to a mixed-strategy profile $\sigma \in \prod_i \Delta(A_i)$, assigning weight
$\prod_i \sigma_i(a_i)$ to each pure action profile $a$. -/
noncomputable def productStdSimplex {ι : Type*} [Fintype ι] {A : ι → Type*} [∀ i, Fintype (A i)]
    (σ : ∀ i, Convexity.StdSimplex ℝ (A i)) : Convexity.StdSimplex ℝ (∀ i, A i) where
  weights := Finsupp.equivFunOnFinite.symm fun a ↦ ∏ i, (σ i).weights (a i)
  nonneg a := by
    simpa using Finset.prod_nonneg fun i _ ↦ (σ i).weights_nonneg (a i)
  total := by
    classical
    rw [Finsupp.sum_fintype _ _ (by simp)]
    simp only [Finsupp.equivFunOnFinite_symm_apply_apply]
    rw [← Fintype.prod_sum]
    exact Finset.prod_eq_one fun i _ ↦ (σ i).total_of_fintype

/-- Definitional formula for the `Finsupp` weights of `productStdSimplex`. -/
theorem productStdSimplex_def {ι : Type*} [Fintype ι] {A : ι → Type*} [∀ i, Fintype (A i)]
    (σ : ∀ i, Convexity.StdSimplex ℝ (A i)) :
    (productStdSimplex σ).weights =
      Finsupp.equivFunOnFinite.symm fun a ↦ ∏ i, (σ i).weights (a i) :=
  rfl

/-- Pointwise weight evaluation of `productStdSimplex`. -/
@[simp, grind =]
theorem weights_productStdSimplex_apply {ι : Type*} [Fintype ι] {A : ι → Type*}
    [∀ i, Fintype (A i)] (σ : ∀ i, Convexity.StdSimplex ℝ (A i)) (a : ∀ i, A i) :
    (productStdSimplex σ).weights a = ∏ i, (σ i).weights (a i) :=
  rfl

/-- The product of point-mass simplices `Convexity.StdSimplex.single (a i)` is the joint point mass
`Convexity.StdSimplex.single a`. -/
@[simp]
theorem productStdSimplex_single {ι : Type*} [Fintype ι] {A : ι → Type*} [∀ i, Fintype (A i)]
    (a : ∀ i, A i) :
    productStdSimplex (fun i ↦ Convexity.StdSimplex.single (a i)) =
      Convexity.StdSimplex.single a := by
  classical
  ext x
  rw [weights_productStdSimplex_apply, Convexity.StdSimplex.weights_single]
  by_cases hxa : x = a
  · subst hxa; simp
  · have ⟨i, hi⟩ : ∃ i, x i ≠ a i := by
      by_contra hall; push Not at hall; exact hxa (funext hall)
    rw [Finsupp.single_eq_of_ne' (Ne.symm hxa)]
    exact Finset.prod_eq_zero (Finset.mem_univ i) (by simp [Finsupp.single_eq_of_ne' (Ne.symm hi)])

/-- The product of uniform barycenter distributions across players is the uniform barycenter
distribution on the joint action space $\prod_i A_i$. -/
@[simp]
theorem productStdSimplex_barycenter {ι : Type*} [Fintype ι] [DecidableEq ι] {A : ι → Type*}
    [∀ i, Fintype (A i)] [∀ i, Nonempty (A i)] :
    productStdSimplex (fun i ↦ (Convexity.StdSimplex.barycenter : Convexity.StdSimplex ℝ (A i))) =
      Convexity.StdSimplex.barycenter := by
  ext a
  rw [weights_productStdSimplex_apply, Convexity.StdSimplex.weights_barycenter_apply]
  simp_rw [Convexity.StdSimplex.weights_barycenter_apply]
  rw [Finset.prod_inv_distrib, Fintype.card_pi, Nat.cast_prod]

/-- Conditional expectation identity along fiber `{a | a i = b}` under `productStdSimplex σ`. -/
private lemma sum_filter_productStdSimplex_update {ι : Type*} [Fintype ι] [DecidableEq ι]
    {A : ι → Type*} [∀ k, Fintype (A k)] [∀ k, DecidableEq (A k)]
    (u : ι → (∀ k, A k) → ℝ) (σ : ∀ k, Convexity.StdSimplex ℝ (A k))
    (i : ι) (b c : A i) :
    (∑ a : (∀ j, A j) with a i = b,
        (productStdSimplex σ).weights a * u i (Function.update a i c)) =
      (σ i).weights b * mixedPayoff u i (Function.update σ i (.single c)) := by
  rw [mixedPayoff_apply]
  have hfilter :
      (∑ a' : (∀ j, A j), (∏ j, (Function.update σ i (.single c) j).weights (a' j)) * u i a') =
        ∑ a' : (∀ j, A j) with a' i = c,
          (∏ j, (Function.update σ i (.single c) j).weights (a' j)) * u i a' := by
    refine (Finset.sum_subset (Finset.filter_subset _ Finset.univ) fun a' _ ha' ↦ ?_).symm
    have hne : a' i ≠ c := fun hc ↦ ha' (Finset.mem_filter.mpr ⟨Finset.mem_univ a', hc⟩)
    have h0 : ∏ j, (Function.update σ i (.single c) j).weights (a' j) = 0 :=
      Finset.prod_eq_zero (Finset.mem_univ i) (by simp [Finsupp.single_eq_of_ne' (Ne.symm hne)])
    rw [h0, zero_mul]
  rw [hfilter, Finset.mul_sum]
  refine Finset.sum_nbij (fun a ↦ Function.update a i c) ?_ ?_ ?_ ?_
  · intro a _
    exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, Function.update_self i c a⟩
  · intro a₁ ha₁ a₂ ha₂ heq
    dsimp only at heq
    have hb₁ : a₁ i = b := (Finset.mem_filter.mp ha₁).2
    have hb₂ : a₂ i = b := (Finset.mem_filter.mp ha₂).2
    calc
      a₁ = Function.update (Function.update a₁ i c) i b := by simp [hb₁]
      _ = Function.update (Function.update a₂ i c) i b := by rw [heq]
      _ = a₂ := by simp [hb₂]
  · intro a' ha'
    have hc : a' i = c := (Finset.mem_filter.mp ha').2
    refine ⟨Function.update a' i b,
      Finset.mem_filter.mpr ⟨Finset.mem_univ _, Function.update_self i b a'⟩, ?_⟩
    simp [hc]
  · intro a ha
    have hb : a i = b := (Finset.mem_filter.mp ha).2
    rw [weights_productStdSimplex_apply, ← mul_assoc]
    congr 1
    rw [← Finset.mul_prod_erase Finset.univ _ (Finset.mem_univ i),
      ← Finset.mul_prod_erase Finset.univ
        (fun j ↦ (Function.update σ i (.single c) j).weights (Function.update a i c j))
        (Finset.mem_univ i)]
    simp only [hb, Function.update_self, Convexity.StdSimplex.weights_single,
      Finsupp.single_eq_same, one_mul]
    congr 1
    exact Finset.prod_congr rfl fun j hj ↦ by simp [Finset.ne_of_mem_erase hj]

/-- **Product embedding of mixed Nash equilibria into correlated equilibria**: for every
mixed-strategy Nash equilibrium $\sigma$, the independent product distribution
`productStdSimplex σ` is an Aumann correlated equilibrium. -/
theorem IsMixedNashEquilibrium.isCorrelatedEquilibrium_productStdSimplex {ι : Type*} [Fintype ι]
    [DecidableEq ι] {A : ι → Type*} [∀ i, Fintype (A i)] {u : ι → (∀ j, A j) → ℝ}
    {σ : ∀ j, Convexity.StdSimplex ℝ (A j)} (h : IsMixedNashEquilibrium u σ) :
    IsCorrelatedEquilibrium u (productStdSimplex σ) := by
  classical
  rw [isCorrelatedEquilibrium_iff_pairwise_le]
  intro i b c
  have hrhs :
      (∑ a : (∀ j, A j) with a i = b, (productStdSimplex σ).weights a * u i a) =
        ∑ a : (∀ j, A j) with a i = b,
          (productStdSimplex σ).weights a * u i (Function.update a i b) := by
    refine Finset.sum_congr rfl fun a ha ↦ ?_
    have hupd : Function.update a i b = a := by
      rw [← (Finset.mem_filter.mp ha).2]
      exact Function.update_eq_self i a
    rw [hupd]
  rw [sum_filter_productStdSimplex_update u σ i b c, hrhs,
    sum_filter_productStdSimplex_update u σ i b b]
  by_cases hb0 : (σ i).weights b = 0
  · simp [hb0]
  · exact mul_le_mul_of_nonneg_left
      (isMixedNashEquilibrium_iff_support.mp h i b c
        (lt_of_le_of_ne ((σ i).weights_nonneg b) (Ne.symm hb0)))
      ((σ i).weights_nonneg b)

/-- **Existence of correlated equilibria**: every finite strategic-form game with finite nonempty
action sets admits at least one correlated equilibrium. -/
theorem exists_isCorrelatedEquilibrium {ι : Type*} [Fintype ι] [DecidableEq ι]
    {A : ι → Type*} [∀ i, Fintype (A i)] [∀ i, Nonempty (A i)]
    (u : ι → (∀ j, A j) → ℝ) :
    ∃ μ : Convexity.StdSimplex ℝ (∀ j, A j), IsCorrelatedEquilibrium u μ := by
  obtain ⟨σ, hσ⟩ := exists_isMixedNashEquilibrium u
  exact ⟨productStdSimplex σ, hσ.isCorrelatedEquilibrium_productStdSimplex⟩

/-- Nonemptiness of the correlated equilibrium weight polytope in $\mathbb{R}^{\prod_j A_j}$ for
any finite game with nonempty action sets. -/
theorem nonempty_setOf_correlatedEquilibrium_weights {ι : Type*} [Fintype ι] [DecidableEq ι]
    {A : ι → Type*} [∀ i, Fintype (A i)] [∀ i, Nonempty (A i)]
    (u : ι → (∀ j, A j) → ℝ) :
    {w : (∀ j, A j) → ℝ |
      (∀ a, 0 ≤ w a) ∧ ∑ a, w a = 1 ∧
        ∀ i (φ : A i → A i),
          ∑ a, w a * u i (Function.update a i (φ (a i))) ≤ ∑ a, w a * u i a}.Nonempty := by
  rw [← image_weights_setOf_isCorrelatedEquilibrium]
  obtain ⟨μ, hμ⟩ := exists_isCorrelatedEquilibrium u
  exact ⟨⇑μ.weights, ⟨μ, hμ, rfl⟩⟩

end CorrelatedEquilibrium

/-! ### Matching Pennies mixed equilibrium and nontrivial separation witnesses -/

section MatchingPenniesWitnesses

/-- Closed-form pure-deviation expected payoffs for player $0$ in Matching Pennies. -/
private lemma mixedPayoff_matchingPennies_zero_single
    (σ : Fin 2 → Convexity.StdSimplex ℝ (Fin 2)) (b : Fin 2) :
    mixedPayoff matchingPenniesPayoff 0 (Function.update σ 0 (.single b)) =
      if b = 0 then 2 * (σ 1).weights 0 - 1 else 1 - 2 * (σ 1).weights 0 := by
  have h1 : Function.update σ 0 (.single b) =
      Function.update (Function.update σ 0 (.single b)) 1 (σ 1) := by
    ext k c; fin_cases k <;> simp
  rw [h1, mixedPayoff_update_any_eq_sum matchingPenniesPayoff 0 1, Fin.sum_univ_two]
  have hp (d : Fin 2) : Function.update (Function.update σ 0 (.single b)) 1 (.single d) =
      fun k : Fin 2 ↦ Convexity.StdSimplex.single (if k = 0 then b else d) := by
    ext k c; fin_cases k <;> simp
  rw [hp 0, hp 1, mixedPayoff_single, mixedPayoff_single]
  have htot := (σ 1).total_fin_two
  fin_cases b <;> simp [matchingPenniesPayoff_zero] <;> linarith

/-- Closed-form pure-deviation expected payoffs for player $1$ in Matching Pennies. -/
private lemma mixedPayoff_matchingPennies_one_single
    (σ : Fin 2 → Convexity.StdSimplex ℝ (Fin 2)) (b : Fin 2) :
    mixedPayoff matchingPenniesPayoff 1 (Function.update σ 1 (.single b)) =
      if b = 0 then 1 - 2 * (σ 0).weights 0 else 2 * (σ 0).weights 0 - 1 := by
  have h0 : Function.update σ 1 (.single b) =
      Function.update (Function.update σ 1 (.single b)) 0 (σ 0) := by
    ext k c; fin_cases k <;> simp
  rw [h0, mixedPayoff_update_any_eq_sum matchingPenniesPayoff 1 0, Fin.sum_univ_two]
  have hp (d : Fin 2) : Function.update (Function.update σ 1 (.single b)) 0 (.single d) =
      fun k : Fin 2 ↦ Convexity.StdSimplex.single (if k = 0 then d else b) := by
    ext k c; fin_cases k <;> simp
  rw [hp 0, hp 1, mixedPayoff_single, mixedPayoff_single]
  have htot := (σ 0).total_fin_two
  fin_cases b <;> simp [matchingPenniesPayoff_one] <;> linarith

/-- Support implication for player $0$ in Matching Pennies. -/
private lemma matchingPennies_support_zero {σ : Fin 2 → Convexity.StdSimplex ℝ (Fin 2)}
    (h : IsMixedNashEquilibrium matchingPenniesPayoff σ)
    (a : Fin 2) (ha : 0 < (σ 0).weights a) :
    if a = 0 then (1 : ℝ) / 2 ≤ (σ 1).weights 0 else (σ 1).weights 0 ≤ 1 / 2 := by
  have hineq := isMixedNashEquilibrium_iff_support.mp h 0 a (1 - a) ha
  rw [mixedPayoff_matchingPennies_zero_single, mixedPayoff_matchingPennies_zero_single] at hineq
  fin_cases a <;> simp only [Fin.zero_eta, Fin.mk_one, Fin.isValue, sub_zero, sub_self,
    one_ne_zero, ↓reduceIte] at hineq ⊢ <;> linarith

/-- Support implication for player $1$ in Matching Pennies. -/
private lemma matchingPennies_support_one {σ : Fin 2 → Convexity.StdSimplex ℝ (Fin 2)}
    (h : IsMixedNashEquilibrium matchingPenniesPayoff σ)
    (a : Fin 2) (ha : 0 < (σ 1).weights a) :
    if a = 0 then (σ 0).weights 0 ≤ (1 : ℝ) / 2 else 1 / 2 ≤ (σ 0).weights 0 := by
  have hineq := isMixedNashEquilibrium_iff_support.mp h 1 a (1 - a) ha
  rw [mixedPayoff_matchingPennies_one_single, mixedPayoff_matchingPennies_one_single] at hineq
  fin_cases a <;> simp only [Fin.zero_eta, Fin.mk_one, Fin.isValue, sub_zero, sub_self,
    one_ne_zero, ↓reduceIte] at hineq ⊢ <;> linarith

/-- Each weight of `Convexity.StdSimplex.barycenter` on `Fin 2` equals $1/2$. -/
private lemma weights_barycenter_fin_two (b : Fin 2) :
    (Convexity.StdSimplex.barycenter : Convexity.StdSimplex ℝ (Fin 2)).weights b = 1 / 2 := by
  rw [Convexity.StdSimplex.weights_barycenter_apply]
  norm_num

/-- Uniform randomization `fun _ ↦ Convexity.StdSimplex.barycenter` ($(1/2, 1/2)$ for each player)
is a mixed-strategy Nash equilibrium of Matching Pennies. -/
theorem isMixedNashEquilibrium_barycenter_matchingPennies :
    IsMixedNashEquilibrium matchingPenniesPayoff
      (fun _ ↦ Convexity.StdSimplex.barycenter) := by
  rw [isMixedNashEquilibrium_iff_support]
  intro i a b _
  fin_cases i
  · change mixedPayoff matchingPenniesPayoff 0 (Function.update _ 0 (.single b)) ≤
      mixedPayoff matchingPenniesPayoff 0 (Function.update _ 0 (.single a))
    rw [mixedPayoff_matchingPennies_zero_single, mixedPayoff_matchingPennies_zero_single,
      weights_barycenter_fin_two]
    fin_cases a <;> fin_cases b <;> norm_num
  · change mixedPayoff matchingPenniesPayoff 1 (Function.update _ 1 (.single b)) ≤
      mixedPayoff matchingPenniesPayoff 1 (Function.update _ 1 (.single a))
    rw [mixedPayoff_matchingPennies_one_single, mixedPayoff_matchingPennies_one_single,
      weights_barycenter_fin_two]
    fin_cases a <;> fin_cases b <;> norm_num

/-- **Unique mixed Nash equilibrium of Matching Pennies**: a profile $\sigma$ is a mixed-strategy
Nash equilibrium of Matching Pennies if and only if both players randomize uniformly via
`Convexity.StdSimplex.barycenter`. -/
theorem isMixedNashEquilibrium_matchingPennies_iff
    (σ : Fin 2 → Convexity.StdSimplex ℝ (Fin 2)) :
    IsMixedNashEquilibrium matchingPenniesPayoff σ ↔
      σ = fun _ ↦ Convexity.StdSimplex.barycenter := by
  constructor
  · intro h
    have hp0 := (σ 0).weights_nonneg 0
    have hp1 := (σ 0).weights_nonneg 1
    have hptot := (σ 0).total_fin_two
    have hq0 := (σ 1).weights_nonneg 0
    have hq1 := (σ 1).weights_nonneg 1
    have hqtot := (σ 1).total_fin_two
    have hq_half : (σ 1).weights 0 = 1 / 2 := by
      rcases lt_trichotomy ((σ 1).weights 0) (1 / 2) with hq_lt | hq_eq | hq_gt
      · exfalso
        have hp_zero : (σ 0).weights 0 = 0 := by
          by_contra hp_ne
          have h0 := matchingPennies_support_zero h 0 (lt_of_le_of_ne hp0 (Ne.symm hp_ne))
          simp only [↓reduceIte] at h0; linarith
        have h1 := matchingPennies_support_one h 1 (by linarith)
        simp only [one_ne_zero, ↓reduceIte] at h1; linarith
      · exact hq_eq
      · exfalso
        have hp1_zero : (σ 0).weights 1 = 0 := by
          by_contra hp1_ne
          have h0 := matchingPennies_support_zero h 1 (lt_of_le_of_ne hp1 (Ne.symm hp1_ne))
          simp only [one_ne_zero, ↓reduceIte] at h0; linarith
        have h1 := matchingPennies_support_one h 0 (by linarith)
        simp only [↓reduceIte] at h1; linarith
    have hp_half : (σ 0).weights 0 = 1 / 2 := by
      have h10 := matchingPennies_support_one h 0 (by linarith)
      have h11 := matchingPennies_support_one h 1 (by linarith)
      simp only [one_ne_zero, ↓reduceIte] at h10 h11
      linarith
    ext i b
    fin_cases i <;> fin_cases b <;>
      simp only [Fin.zero_eta, Fin.isValue, Fin.mk_one, weights_barycenter_fin_two] <;>
      linarith
  · rintro rfl
    exact isMixedNashEquilibrium_barycenter_matchingPennies

/-- Existence and uniqueness of a mixed-strategy Nash equilibrium in Matching Pennies. -/
theorem existsUnique_isMixedNashEquilibrium_matchingPennies :
    ∃! σ : Fin 2 → Convexity.StdSimplex ℝ (Fin 2),
      IsMixedNashEquilibrium matchingPenniesPayoff σ :=
  ⟨fun _ ↦ Convexity.StdSimplex.barycenter,
    isMixedNashEquilibrium_barycenter_matchingPennies,
    fun _ hσ ↦ (isMixedNashEquilibrium_matchingPennies_iff _).mp hσ⟩

/-- No pure strategy profile in Matching Pennies is a mixed-strategy Nash equilibrium when embedded
via point masses. -/
theorem not_isMixedNashEquilibrium_single_matchingPennies (a : Fin 2 → Fin 2) :
    ¬ IsMixedNashEquilibrium matchingPenniesPayoff
        (fun i ↦ Convexity.StdSimplex.single (a i)) := by
  rw [isMixedNashEquilibrium_single_iff]
  exact fun ha ↦ not_exists_isNashEquilibrium_matchingPennies ⟨a, ha⟩

/-- Each of the four joint action profiles in `Fin 2 → Fin 2` has probability $1/4$ under the
product distribution of the Matching Pennies mixed Nash equilibrium. -/
theorem weights_productStdSimplex_barycenter_matchingPennies (a : Fin 2 → Fin 2) :
    (productStdSimplex
        (fun _ : Fin 2 ↦
          (Convexity.StdSimplex.barycenter : Convexity.StdSimplex ℝ (Fin 2)))).weights a =
      1 / 4 := by
  rw [weights_productStdSimplex_apply, Fin.prod_univ_two, weights_barycenter_fin_two,
    weights_barycenter_fin_two]
  norm_num

/-- The uniform joint distribution `Convexity.StdSimplex.barycenter` on `Fin 2 → Fin 2` is a
correlated equilibrium of Matching Pennies. -/
theorem isCorrelatedEquilibrium_barycenter_matchingPennies :
    IsCorrelatedEquilibrium matchingPenniesPayoff Convexity.StdSimplex.barycenter := by
  rw [← productStdSimplex_barycenter]
  exact isMixedNashEquilibrium_barycenter_matchingPennies.isCorrelatedEquilibrium_productStdSimplex

/-- No deterministic joint action profile `Convexity.StdSimplex.single a` is a correlated
equilibrium of Matching Pennies. -/
theorem not_isCorrelatedEquilibrium_single_matchingPennies (a : Fin 2 → Fin 2) :
    ¬ IsCorrelatedEquilibrium matchingPenniesPayoff (Convexity.StdSimplex.single a) := by
  rw [isCorrelatedEquilibrium_single_iff]
  exact fun ha ↦ not_exists_isNashEquilibrium_matchingPennies ⟨a, ha⟩

/-- Nontrivial positive witness for `IsMixedNashEquilibrium` on a two-player binary-action game
having no pure-strategy Nash equilibrium. -/
theorem exists_nontrivial_isMixedNashEquilibrium :
    ∃ (n m : ℕ) (u : Fin n → (Fin n → Fin m) → ℝ)
      (σ : Fin n → Convexity.StdSimplex ℝ (Fin m)),
      Nontrivial (Fin n) ∧ Nontrivial (Fin m) ∧
        (¬ ∃ a, IsNashEquilibrium u a) ∧ IsMixedNashEquilibrium u σ :=
  ⟨2, 2, matchingPenniesPayoff, fun _ ↦ Convexity.StdSimplex.barycenter, inferInstance,
    inferInstance, not_exists_isNashEquilibrium_matchingPennies,
    isMixedNashEquilibrium_barycenter_matchingPennies⟩

/-- Nontrivial negative witness for `IsMixedNashEquilibrium` on a two-player binary-action game. -/
theorem exists_nontrivial_not_isMixedNashEquilibrium :
    ∃ (n m : ℕ) (u : Fin n → (Fin n → Fin m) → ℝ)
      (σ : Fin n → Convexity.StdSimplex ℝ (Fin m)),
      Nontrivial (Fin n) ∧ Nontrivial (Fin m) ∧ ¬ IsMixedNashEquilibrium u σ :=
  ⟨2, 2, matchingPenniesPayoff, fun _ ↦ Convexity.StdSimplex.single 0, inferInstance,
    inferInstance, not_isMixedNashEquilibrium_single_matchingPennies (fun _ ↦ 0)⟩

/-- Nontrivial positive witness for `IsCorrelatedEquilibrium` on a two-player binary-action game. -/
theorem exists_nontrivial_isCorrelatedEquilibrium :
    ∃ (n m : ℕ) (u : Fin n → (Fin n → Fin m) → ℝ)
      (μ : Convexity.StdSimplex ℝ (Fin n → Fin m)),
      Nontrivial (Fin n) ∧ Nontrivial (Fin m) ∧ IsCorrelatedEquilibrium u μ :=
  ⟨2, 2, matchingPenniesPayoff, Convexity.StdSimplex.barycenter, inferInstance, inferInstance,
    isCorrelatedEquilibrium_barycenter_matchingPennies⟩

/-- Nontrivial negative witness for `IsCorrelatedEquilibrium` on a two-player binary-action game. -/
theorem exists_nontrivial_not_isCorrelatedEquilibrium :
    ∃ (n m : ℕ) (u : Fin n → (Fin n → Fin m) → ℝ)
      (μ : Convexity.StdSimplex ℝ (Fin n → Fin m)),
      Nontrivial (Fin n) ∧ Nontrivial (Fin m) ∧ ¬ IsCorrelatedEquilibrium u μ :=
  ⟨2, 2, matchingPenniesPayoff, Convexity.StdSimplex.single (fun _ ↦ 0), inferInstance,
    inferInstance, not_isCorrelatedEquilibrium_single_matchingPennies (fun _ ↦ 0)⟩

end MatchingPenniesWitnesses

end GameTheory

end
