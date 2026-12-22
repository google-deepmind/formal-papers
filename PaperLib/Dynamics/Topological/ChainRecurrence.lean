module

public import PaperLib.Dynamics.Topological.Recurrence
public import Mathlib.Algebra.Module.LinearMap.Defs
public import Mathlib.Dynamics.Transitive
public import Mathlib.Topology.UniformSpace.Basic

import Mathlib.Analysis.Normed.Group.AddCircle
import Mathlib.Topology.UniformSpace.DiscreteUniformity
import Mathlib.Topology.UniformSpace.HeineCantor

/-!
# Limit Sets, Stability, Nilpotency, Chain Recurrence, and Mixing Group Actions

This module develops discrete-time limit sets, stability, nilpotency, pointwise nilpotency,
uniform-space chain recurrence, and topological transitivity and mixing for monoid and group
actions:
1. Limit sets $\Lambda(f) = \bigcap_{n \in \mathbb{N}} f^{[n]}(X)$ (`Dynamics.limitSet`),
   backward-orbit invariance, and range stabilization (`Dynamics.IsStable`).
2. Global and pointwise nilpotency (`Dynamics.IsNilpotentMap`, `Dynamics.IsPointwiseNilpotent`)
   and their specializations to $R$-linear endomorphisms $f : M \to_R M$.
3. Uniform-space chain recurrence (`Dynamics.IsChainRecurrentPt`, `Dynamics.chainRecurrentSet`),
   closedness of $\mathcal{CR}(f)$, and the hierarchy
   $\mathrm{Per}(f) \subseteq \mathrm{Rec}(f) \subseteq \Omega(f) \subseteq \mathcal{CR}(f)
   \subseteq \Lambda(f)$ for uniformly continuous maps with closed iterated ranges.
4. Cofinite topological mixing for monoid and group actions (`MulAction.IsTopologicallyMixing`),
   its implication to `MulAction.IsTopologicallyTransitive` for infinite acting monoids, and the
   density/full-space criterion for closed invariant subsets with nonempty interior.
5. Concrete `[Nontrivial]` separation witnesses on $\mathrm{ZMod}\,2$, $\mathbb{N}$,
   $\mathbb{R} / \mathbb{Z}$, and $\{0, 1\}^{\mathbb{Z}}$.

## Main declarations

- `Dynamics.limitSet`, `Dynamics.limitSet_eq_iInter_pos`, `Dynamics.mapsTo_limitSet`,
  `Dynamics.periodicPts_subset_limitSet`, `Dynamics.limitSet_iterate_of_pos`,
  `Dynamics.limitSet_eq_univ_iff_surjective`,
  `Dynamics.image_limitSet_eq_iff_forall_backwardOrbit`: limit sets and backward orbits.
- `Dynamics.IsStable`, `Dynamics.IsStable.range_eq_of_ge`, `Dynamics.IsStable.range_eq_limitSet`,
  `Dynamics.isStable_iff_exists_range_eq_limitSet`, `Dynamics.IsStable.image_limitSet_eq`:
  stability of iterated ranges.
- `Dynamics.IsNilpotentMap`, `Dynamics.IsNilpotentMap.iterate_eq_of_ge`,
  `Dynamics.IsNilpotentMap.isFixedPt`, `Dynamics.IsNilpotentMap.limitSet_eq_singleton`,
  `Dynamics.IsNilpotentMap.isPointwiseNilpotent`, `Dynamics.IsPointwiseNilpotent`,
  `Dynamics.isNilpotentMap_iff_exists_iterate_eq_zero`, `Dynamics.isPointwiseNilpotent_iff_zero`:
  nilpotent and pointwise nilpotent maps and linear specializations.
- `Dynamics.IsChainRecurrentPt`, `Dynamics.chainRecurrentSet`,
  `Dynamics.isClosed_chainRecurrentSet`, `Dynamics.nonwanderingSet_subset_chainRecurrentSet`,
  `Dynamics.chainRecurrentSet_subset_limitSet`, `Dynamics.recurrence_hierarchy_subset_limitSet`:
  uniform-space chain recurrence and the full recurrence hierarchy.
- `MulAction.isTopologicallyTransitive_iff_inter_smul`, `MulAction.IsTopologicallyMixing`,
  `MulAction.IsTopologicallyMixing.isTopologicallyTransitive`,
  `MulAction.eq_univ_of_isClosed_isInvariant_nonempty_interior`: action transitivity and mixing.
- `Dynamics.limitSet_zero_zmod_two`, `Dynamics.isNilpotentMap_zero_zmod_two`,
  `Dynamics.isPointwiseNilpotent_nat_pred`, `Dynamics.not_isNilpotentMap_nat_pred`,
  `Dynamics.limitSet_nat_pred`, `Dynamics.limitSet_nat_succ`, `Dynamics.not_isStable_nat_succ`,
  `Dynamics.chainRecurrentSet_nat_succ`,
  `Dynamics.exists_nontrivial_isPointwiseNilpotent_not_isNilpotentMap`,
  `Dynamics.exists_nontrivial_chainRecurrent_not_nonwandering`,
  `Dynamics.exists_nontrivial_isTopologicallyMixing_groupAction`,
  `Dynamics.exists_nontrivial_isTopologicallyTransitive_not_isTopologicallyMixing`: concrete
  computations and `[Nontrivial]` separation witnesses.

## References

* Tullio Ceccherini-Silberstein, Michel Coornaert, Xuan Kien Phung, *On linear shifts of finite
  type and their endomorphisms*, arXiv:2011.14191 (2020) (source licensed under CC0 1.0).
-/

@[expose] public section

open Set Function Filter
open scoped Topology Uniformity Pointwise

namespace Dynamics

section LimitSetAndStability

variable {X : Type*}

/-- The limit set $\Lambda(f) = \bigcap_{n \in \mathbb{N}} f^{[n]}(X)$ of a self-map
$f : X \to X$, consisting of all points that admit preimages of arbitrarily high order. -/
def limitSet (f : X → X) : Set X :=
  ⋂ n : ℕ, Set.range (f^[n])

lemma limitSet_def (f : X → X) : limitSet f = ⋂ n : ℕ, Set.range (f^[n]) :=
  rfl

@[simp, grind =]
lemma mem_limitSet_iff {f : X → X} {x : X} : x ∈ limitSet f ↔ ∀ n : ℕ, x ∈ Set.range (f^[n]) := by
  simp [limitSet_def]

/-- The sequence of iterated ranges $n \mapsto \mathrm{range}(f^{[n]})$ is antitone. -/
theorem range_iterate_antitone (f : X → X) : Antitone (fun n : ℕ ↦ Set.range (f^[n])) := by
  rintro m n hmn _ ⟨y, rfl⟩
  exact ⟨f^[n - m] y, by rw [← Function.iterate_add_apply, Nat.add_sub_of_le hmn]⟩

/-- Each iterated range $\mathrm{range}(f^{[n + 1]})$ is contained in
$\mathrm{range}(f^{[n]})$. -/
theorem range_iterate_succ_subset (f : X → X) (n : ℕ) :
    Set.range (f^[n + 1]) ⊆ Set.range (f^[n]) :=
  range_iterate_antitone f (Nat.le_succ n)

/-- The limit set $\Lambda(f)$ equals the intersection of $\mathrm{range}(f^{[n]})$ over all
positive integers $n \ge 1$. -/
theorem limitSet_eq_iInter_pos (f : X → X) :
    limitSet f = ⋂ n : ℕ, ⋂ (_ : 1 ≤ n), Set.range (f^[n]) := by
  ext x; simp only [mem_limitSet_iff, mem_iInter]
  refine ⟨fun h n _ ↦ h n, fun h n ↦ ?_⟩
  cases n with
  | zero => exact ⟨x, rfl⟩
  | succ k => exact h (k + 1) (Nat.succ_le_succ (Nat.zero_le k))

/-- The limit set $\Lambda(f)$ is forward invariant under $f$. -/
theorem mapsTo_limitSet (f : X → X) : Set.MapsTo f (limitSet f) (limitSet f) := by
  intro x hx; rw [mem_limitSet_iff] at hx ⊢; intro n
  rcases hx n with ⟨y, rfl⟩
  exact ⟨f y, by rw [← Function.iterate_succ_apply f n y, Function.iterate_succ_apply' f n y]⟩

/-- Every periodic point of $f$ belongs to the limit set $\Lambda(f)$. -/
theorem periodicPts_subset_limitSet (f : X → X) : Function.periodicPts f ⊆ limitSet f := by
  rintro x ⟨p, hp, hpx⟩; rw [mem_limitSet_iff]; intro n
  refine ⟨f^[n * p - n] x, ?_⟩
  rw [← Function.iterate_add_apply, Nat.add_sub_of_le (Nat.le_mul_of_pos_right n hp)]
  exact (hpx.trans_dvd (dvd_mul_left p n)).eq

/-- For every positive integer $n \ge 1$, the limit set of the iterate $f^{[n]}$ coincides with
the limit set of $f$. -/
theorem limitSet_iterate_of_pos (f : X → X) {n : ℕ} (hn : 1 ≤ n) :
    limitSet (f^[n]) = limitSet f := by
  ext x; simp only [mem_limitSet_iff]
  refine ⟨fun h m ↦ range_iterate_antitone f (Nat.le_mul_of_pos_left m hn)
    (by simpa only [Function.iterate_mul] using h m),
    fun h k ↦ by simpa only [Function.iterate_mul] using h (n * k)⟩

/-- The limit set $\Lambda(f)$ equals `Set.univ` if and only if $f$ is surjective. -/
theorem limitSet_eq_univ_iff_surjective (f : X → X) :
    limitSet f = Set.univ ↔ Function.Surjective f := by
  refine ⟨fun h y ↦ ?_, fun hf ↦ ?_⟩
  · have hy1 : y ∈ Set.range f := by
      simpa only [Function.iterate_one] using mem_limitSet_iff.mp (h ▸ mem_univ y) 1
    exact hy1
  · ext x; simp only [mem_limitSet_iff, mem_univ, iff_true]; exact fun n ↦ (hf.iterate n) x

/-- Strict invariance $f(\Lambda(f)) = \Lambda(f)$ holds if and only if every point of
$\Lambda(f)$ admits a complete backward orbit under $f$. -/
theorem image_limitSet_eq_iff_forall_backwardOrbit (f : X → X) :
    f '' limitSet f = limitSet f ↔
      ∀ x ∈ limitSet f, ∃ s : ℕ → X, s 0 = x ∧ ∀ i, f (s (i + 1)) = s i := by
  constructor
  · intro h x hx
    have hstep : ∀ y : {z // z ∈ limitSet f}, ∃ w : {z // z ∈ limitSet f}, f w.val = y.val := by
      rintro ⟨y, hy⟩; rcases (h.symm ▸ hy) with ⟨w, hw, hfw⟩; exact ⟨⟨w, hw⟩, hfw⟩
    choose g hg using hstep
    refine ⟨fun i ↦ (g^[i] ⟨x, hx⟩).val, rfl, fun i ↦ ?_⟩
    simpa only [Function.iterate_succ_apply'] using hg (g^[i] ⟨x, hx⟩)
  · intro h
    refine Subset.antisymm (image_subset_iff.mpr (mapsTo_limitSet f)) fun x hx ↦ ?_
    rcases h x hx with ⟨s, hs0, hstep⟩
    have hiter : ∀ n k : ℕ, f^[n] (s (k + n)) = s k := by
      intro n; induction n with
      | zero => intro k; simp
      | succ n ih =>
        intro k; rw [Function.iterate_succ_apply, show k + (n + 1) = (k + n) + 1 by omega,
          hstep, ih]
    refine ⟨s 1, mem_limitSet_iff.mpr fun n ↦ ⟨s (1 + n), hiter n 1⟩, by rw [hstep 0, hs0]⟩

/-- A self-map $f : X \to X$ is stable if its decreasing sequence of iterated ranges stabilizes
at some positive index $n \ge 1$, i.e., $\mathrm{range}(f^{[n + 1]}) = \mathrm{range}(f^{[n]})$.
-/
def IsStable (f : X → X) : Prop :=
  ∃ n : ℕ, 1 ≤ n ∧ Set.range (f^[n + 1]) = Set.range (f^[n])

lemma isStable_def (f : X → X) :
    IsStable f = (∃ n : ℕ, 1 ≤ n ∧ Set.range (f^[n + 1]) = Set.range (f^[n])) :=
  rfl

@[simp, grind =]
lemma isStable_iff {f : X → X} :
    IsStable f ↔ ∃ n : ℕ, 1 ≤ n ∧ Set.range (f^[n + 1]) = Set.range (f^[n]) :=
  Iff.rfl

/-- If $\mathrm{range}(f^{[n + 1]}) = \mathrm{range}(f^{[n]})$, then
$\mathrm{range}(f^{[m]}) = \mathrm{range}(f^{[n]})$ for every $m \ge n$. -/
theorem range_iterate_eq_of_succ_eq {f : X → X} {n m : ℕ}
    (h : Set.range (f^[n + 1]) = Set.range (f^[n])) (hnm : n ≤ m) :
    Set.range (f^[m]) = Set.range (f^[n]) := by
  have hk : ∀ k : ℕ, Set.range (f^[n + k]) = Set.range (f^[n]) := by
    intro k
    induction k with
    | zero => simp
    | succ k ih =>
      have hsucc : Set.range (f^[n + (k + 1)]) = f '' Set.range (f^[n + k]) := by
        rw [show n + (k + 1) = (n + k) + 1 by omega, Function.iterate_succ', Set.range_comp]
      rw [hsucc, ih, ← Set.range_comp, ← Function.iterate_succ', h]
  simpa only [Nat.add_sub_of_le hnm] using hk (m - n)

/-- If $\mathrm{range}(f^{[n + 1]}) = \mathrm{range}(f^{[n]})$, then
$\mathrm{range}(f^{[n]}) = \Lambda(f)$. -/
theorem range_iterate_eq_limitSet_of_succ_eq {f : X → X} {n : ℕ}
    (h : Set.range (f^[n + 1]) = Set.range (f^[n])) :
    Set.range (f^[n]) = limitSet f := by
  ext x
  rw [mem_limitSet_iff]
  refine ⟨fun hx m ↦ ?_, fun hx ↦ hx n⟩
  rcases le_total n m with hnm | hmn
  · rwa [range_iterate_eq_of_succ_eq h hnm]
  · exact range_iterate_antitone f hmn hx

/-- A stable map admits a threshold $n \ge 1$ beyond which all iterated ranges coincide. -/
theorem IsStable.range_eq_of_ge {f : X → X} (hf : IsStable f) :
    ∃ n : ℕ, 1 ≤ n ∧ ∀ m ≥ n, Set.range (f^[m]) = Set.range (f^[n]) := by
  rcases hf with ⟨n, hn, h⟩
  exact ⟨n, hn, fun _ hnm ↦ range_iterate_eq_of_succ_eq h hnm⟩

/-- A stable map admits a positive index $n \ge 1$ at which $\mathrm{range}(f^{[n]}) = \Lambda(f)$.
-/
theorem IsStable.range_eq_limitSet {f : X → X} (hf : IsStable f) :
    ∃ n : ℕ, 1 ≤ n ∧ Set.range (f^[n]) = limitSet f := by
  rcases hf with ⟨n, hn, h⟩
  exact ⟨n, hn, range_iterate_eq_limitSet_of_succ_eq h⟩

/-- Stability of $f$ is equivalent to the existence of $n \ge 1$ such that
$\mathrm{range}(f^{[n]}) = \Lambda(f)$. -/
theorem isStable_iff_exists_range_eq_limitSet {f : X → X} :
    IsStable f ↔ ∃ n : ℕ, 1 ≤ n ∧ Set.range (f^[n]) = limitSet f := by
  refine ⟨fun hf ↦ hf.range_eq_limitSet, ?_⟩
  rintro ⟨n, hn, h⟩
  refine ⟨n, hn, Subset.antisymm (range_iterate_succ_subset f n) ?_⟩
  rw [h]
  exact iInter_subset (fun k : ℕ ↦ Set.range (f^[k])) (n + 1)

/-- For any stable map $f : X \to X$, the limit set is strictly invariant:
$f(\Lambda(f)) = \Lambda(f)$. -/
theorem IsStable.image_limitSet_eq {f : X → X} (hf : IsStable f) :
    f '' limitSet f = limitSet f := by
  rcases hf with ⟨n, _, h⟩
  have hlim : Set.range (f^[n]) = limitSet f := range_iterate_eq_limitSet_of_succ_eq h
  rw [← hlim, ← Set.range_comp, ← Function.iterate_succ', h]

end LimitSetAndStability

section Nilpotency

variable {X : Type*}

/-- A self-map $f : X \to X$ is nilpotent if there exist a terminal point $x_0 \in X$ and an
integer $n_0 \ge 1$ such that $f^{[n_0]}(x) = x_0$ for all $x \in X$. -/
def IsNilpotentMap (f : X → X) : Prop :=
  ∃ (x₀ : X) (n₀ : ℕ), 1 ≤ n₀ ∧ ∀ x : X, f^[n₀] x = x₀

lemma isNilpotentMap_def (f : X → X) :
    IsNilpotentMap f = (∃ (x₀ : X) (n₀ : ℕ), 1 ≤ n₀ ∧ ∀ x : X, f^[n₀] x = x₀) :=
  rfl

@[simp, grind =]
lemma isNilpotentMap_iff {f : X → X} :
    IsNilpotentMap f ↔ ∃ (x₀ : X) (n₀ : ℕ), 1 ≤ n₀ ∧ ∀ x : X, f^[n₀] x = x₀ :=
  Iff.rfl

/-- For a nilpotent map $f : X \to X$, there exist $x_0 \in X$ and $n_0 \ge 1$ such that
$f^{[n]}(x) = x_0$ for every $n \ge n_0$ and every $x \in X$. -/
theorem IsNilpotentMap.iterate_eq_of_ge {f : X → X} (hf : IsNilpotentMap f) :
    ∃ (x₀ : X) (n₀ : ℕ), 1 ≤ n₀ ∧ ∀ n ≥ n₀, ∀ x : X, f^[n] x = x₀ := by
  rcases hf with ⟨x₀, n₀, hn₀, h⟩
  refine ⟨x₀, n₀, hn₀, fun n hn x ↦ ?_⟩
  rw [← Nat.add_sub_of_le hn, Function.iterate_add_apply, h]

/-- The terminal point $x_0$ of a nilpotent map $f : X \to X$ is a fixed point of $f$ with
$f^{[n]}(x) = x_0$ for all $n \ge n_0$ and $x \in X$. -/
theorem IsNilpotentMap.isFixedPt {f : X → X} (hf : IsNilpotentMap f) :
    ∃ x₀ : X, Function.IsFixedPt f x₀ ∧
      ∃ n₀ : ℕ, 1 ≤ n₀ ∧ ∀ n ≥ n₀, ∀ x : X, f^[n] x = x₀ := by
  rcases hf.iterate_eq_of_ge with ⟨x₀, n₀, hn₀, h⟩
  refine ⟨x₀, ?_, n₀, hn₀, h⟩
  change f x₀ = x₀
  calc
    f x₀ = f (f^[n₀] x₀) := by rw [h n₀ le_rfl x₀]
    _ = f^[n₀ + 1] x₀ := (Function.iterate_succ_apply' f n₀ x₀).symm
    _ = x₀ := h (n₀ + 1) (Nat.le_succ n₀) x₀

/-- The limit set of a nilpotent map $f : X \to X$ is a singleton $\{x_0\}$. -/
theorem IsNilpotentMap.limitSet_eq_singleton {f : X → X} (hf : IsNilpotentMap f) :
    ∃ x₀ : X, limitSet f = {x₀} := by
  rcases hf.isFixedPt with ⟨x₀, hfix, n₀, _, h⟩
  refine ⟨x₀, ?_⟩
  ext y; rw [mem_limitSet_iff, mem_singleton_iff]
  exact ⟨fun hy ↦ by rcases hy n₀ with ⟨z, rfl⟩; exact h n₀ le_rfl z,
    fun hy n ↦ ⟨x₀, by rw [hy, (hfix.iterate n).eq]⟩⟩

/-- Every nilpotent map is stable. -/
theorem IsNilpotentMap.isStable {f : X → X} (hf : IsNilpotentMap f) : IsStable f := by
  rcases hf.iterate_eq_of_ge with ⟨x₀, n₀, hn₀, h⟩
  refine ⟨n₀, hn₀, ?_⟩; ext y; simp only [mem_range]
  exact ⟨fun ⟨z, hz⟩ ↦ ⟨z, by rw [h n₀ le_rfl z, ← h (n₀ + 1) (Nat.le_succ n₀) z, hz]⟩,
    fun ⟨z, hz⟩ ↦ ⟨z, by rw [h (n₀ + 1) (Nat.le_succ n₀) z, ← h n₀ le_rfl z, hz]⟩⟩

/-- A self-map $f : X \to X$ is pointwise nilpotent if there exists a terminal point $x_0 \in X$
such that every $x \in X$ eventually maps to $x_0$ at all sufficiently large iterates. -/
def IsPointwiseNilpotent (f : X → X) : Prop :=
  ∃ x₀ : X, ∀ x : X, ∃ n₀ : ℕ, 1 ≤ n₀ ∧ ∀ n ≥ n₀, f^[n] x = x₀

lemma isPointwiseNilpotent_def (f : X → X) :
    IsPointwiseNilpotent f =
      (∃ x₀ : X, ∀ x : X, ∃ n₀ : ℕ, 1 ≤ n₀ ∧ ∀ n ≥ n₀, f^[n] x = x₀) :=
  rfl

@[simp, grind =]
lemma isPointwiseNilpotent_iff {f : X → X} :
    IsPointwiseNilpotent f ↔ ∃ x₀ : X, ∀ x : X, ∃ n₀ : ℕ, 1 ≤ n₀ ∧ ∀ n ≥ n₀, f^[n] x = x₀ :=
  Iff.rfl

/-- Every nilpotent map is pointwise nilpotent. -/
theorem IsNilpotentMap.isPointwiseNilpotent {f : X → X} (hf : IsNilpotentMap f) :
    IsPointwiseNilpotent f := by
  rcases hf.iterate_eq_of_ge with ⟨x₀, n₀, hn₀, h⟩
  exact ⟨x₀, fun x ↦ ⟨n₀, hn₀, fun n hn ↦ h n hn x⟩⟩

/-- The terminal point $x_0$ of a pointwise nilpotent map $f : X \to X$ is a fixed point of $f$. -/
theorem IsPointwiseNilpotent.isFixedPt {f : X → X} (hf : IsPointwiseNilpotent f) :
    ∃ x₀ : X, Function.IsFixedPt f x₀ ∧
      ∀ x : X, ∃ n₀ : ℕ, 1 ≤ n₀ ∧ ∀ n ≥ n₀, f^[n] x = x₀ := by
  rcases hf with ⟨x₀, h⟩
  rcases h x₀ with ⟨n₀, _, hn₀⟩
  refine ⟨x₀, ?_, h⟩
  change f x₀ = x₀
  calc
    f x₀ = f (f^[n₀] x₀) := by rw [hn₀ n₀ le_rfl]
    _ = f^[n₀ + 1] x₀ := (Function.iterate_succ_apply' f n₀ x₀).symm
    _ = x₀ := hn₀ (n₀ + 1) (Nat.le_succ n₀)

end Nilpotency

section LinearNilpotency

variable {R M : Type*} [Semiring R] [AddCommMonoid M] [Module R M]

/-- A linear endomorphism $f : M \to_R M$ is a nilpotent map if and only if $f^{[n_0]} = 0$ for
some integer $n_0 \ge 1$ (since $f^{[n_0]}(0) = 0$ forces the terminal point to be $0$). -/
theorem isNilpotentMap_iff_exists_iterate_eq_zero (f : M →ₗ[R] M) :
    IsNilpotentMap f ↔ ∃ n₀ : ℕ, 1 ≤ n₀ ∧ f^[n₀] = 0 := by
  refine ⟨fun ⟨x₀, n₀, hn₀, h⟩ ↦ ?_, fun ⟨n₀, hn₀, h⟩ ↦ ⟨0, n₀, hn₀, fun x ↦ congr_fun h x⟩⟩
  have hx₀ : x₀ = 0 := by rw [← h 0, (Function.IsFixedPt.iterate (map_zero f) n₀).eq]
  exact ⟨n₀, hn₀, funext fun x ↦ by rw [h x, hx₀]; rfl⟩

/-- A linear endomorphism $f : M \to_R M$ is pointwise nilpotent if and only if every $x \in M$
satisfies $f^{[n]}(x) = 0$ for all sufficiently large $n$. -/
theorem isPointwiseNilpotent_iff_zero (f : M →ₗ[R] M) :
    IsPointwiseNilpotent f ↔ ∀ x : M, ∃ n₀ : ℕ, 1 ≤ n₀ ∧ ∀ n ≥ n₀, f^[n] x = 0 := by
  refine ⟨fun ⟨x₀, h⟩ ↦ ?_, fun h ↦ ⟨0, h⟩⟩
  rcases h 0 with ⟨k, _, hk⟩
  have hx₀ : x₀ = 0 := by rw [← hk k le_rfl, (Function.IsFixedPt.iterate (map_zero f) k).eq]
  exact hx₀ ▸ h

end LinearNilpotency

section ChainRecurrence

variable {X : Type*} [UniformSpace X]

/-- A point $x \in X$ in a uniform space is chain recurrent for $f : X \to X$ if for every
entourage $E \in \mathcal{U}_X$ there exist $n \ge 1$ and a finite chain
$s_0, s_1, \dots, s_n \in X$ with $s_0 = s_n = x$ and $(f(s_i), s_{i+1}) \in E$ for all
$0 \le i < n$. -/
def IsChainRecurrentPt (f : X → X) (x : X) : Prop :=
  ∀ E ∈ uniformity X, ∃ n : ℕ, 1 ≤ n ∧ ∃ s : Fin (n + 1) → X,
    s 0 = x ∧ s (Fin.last n) = x ∧ ∀ i : Fin n, (f (s i.castSucc), s i.succ) ∈ E

lemma isChainRecurrentPt_def (f : X → X) (x : X) :
    IsChainRecurrentPt f x =
      (∀ E ∈ uniformity X, ∃ n : ℕ, 1 ≤ n ∧ ∃ s : Fin (n + 1) → X,
        s 0 = x ∧ s (Fin.last n) = x ∧ ∀ i : Fin n, (f (s i.castSucc), s i.succ) ∈ E) :=
  rfl

@[simp, grind =]
lemma isChainRecurrentPt_iff {f : X → X} {x : X} :
    IsChainRecurrentPt f x ↔
      ∀ E ∈ uniformity X, ∃ n : ℕ, 1 ≤ n ∧ ∃ s : Fin (n + 1) → X,
        s 0 = x ∧ s (Fin.last n) = x ∧ ∀ i : Fin n, (f (s i.castSucc), s i.succ) ∈ E :=
  Iff.rfl

/-- The chain-recurrent set $\mathcal{CR}(f) = \{x \in X \mid \mathrm{IsChainRecurrentPt}\,f\,x\}$
of a self-map $f : X \to X$ on a uniform space. -/
def chainRecurrentSet (f : X → X) : Set X :=
  {x : X | IsChainRecurrentPt f x}

lemma chainRecurrentSet_def (f : X → X) :
    chainRecurrentSet f = {x : X | IsChainRecurrentPt f x} :=
  rfl

@[simp, grind =]
lemma mem_chainRecurrentSet_iff {f : X → X} {x : X} :
    x ∈ chainRecurrentSet f ↔ IsChainRecurrentPt f x :=
  Iff.rfl

/-- For any continuous map $f : X \to X$ on a uniform space, the chain-recurrent set
$\mathcal{CR}(f)$ is closed in $X$. -/
theorem isClosed_chainRecurrentSet {f : X → X} (hf : Continuous f) :
    IsClosed (chainRecurrentSet f) := by
  classical
  rw [← closure_subset_iff_isClosed]
  intro x hx E hE
  rcases comp_mem_uniformity_sets hE with ⟨U, hU, hUE⟩
  rcases comp_symm_of_uniformity hU with ⟨V, hV, hVsymm, hVU⟩
  have hV_sub_U : V ⊆ U := fun p hp ↦ hVU ⟨p.1, refl_mem_uniformity hV, hp⟩
  rcases mem_closure_iff_nhds.mp hx _ (inter_mem (SetRel.ball_mem_nhds x hV)
    (hf.continuousAt (SetRel.ball_mem_nhds (f x) hV))) with ⟨y, ⟨hyx, hfyfx⟩, hyCR⟩
  rcases hyCR V hV with ⟨n, hn, t, ht0, htn, htstep⟩
  let s : Fin (n + 1) → X := fun j ↦ if j = 0 ∨ j = Fin.last n then x else t j
  refine ⟨n, hn, s, by simp [s], by simp [s], fun i ↦ ?_⟩
  have hfs : (f (s i.castSucc), f (t i.castSucc)) ∈ V := by
    by_cases h0 : i.castSucc = 0 ∨ i.castSucc = Fin.last n
    · simp only [s, h0, ↓reduceIte]
      rcases h0 with h0 | hlast
      · rw [h0, ht0]; exact hVsymm hfyfx
      · rw [hlast, htn]; exact hVsymm hfyfx
    · simp only [s, h0, ↓reduceIte]; exact refl_mem_uniformity hV
  have hts : (t i.succ, s i.succ) ∈ V := by
    by_cases h0 : i.succ = 0 ∨ i.succ = Fin.last n
    · simp only [s, h0, ↓reduceIte]
      rcases h0 with h0 | hlast
      · rw [h0, ht0]; exact hyx
      · rw [hlast, htn]; exact hyx
    · simp only [s, h0, ↓reduceIte]; exact refl_mem_uniformity hV
  exact hUE ⟨t i.succ, hVU ⟨f (t i.castSucc), hfs, htstep i⟩, hV_sub_U hts⟩

/-- Every nonwandering point of a continuous map $f : X \to X$ on a uniform space is chain
recurrent: $\Omega(f) \subseteq \mathcal{CR}(f)$. -/
theorem nonwanderingSet_subset_chainRecurrentSet {f : X → X} (hf : Continuous f) :
    nonwanderingSet f ⊆ chainRecurrentSet f := by
  classical
  intro x hx E hE
  rcases comp_symm_of_uniformity hE with ⟨V, hV, hVsymm, hVE⟩
  rcases isNonwanderingPt_iff.mp hx (SetRel.ball V x ∩ f ⁻¹' SetRel.ball V (f x))
    (inter_mem (SetRel.ball_mem_nhds x hV) (hf.continuousAt (SetRel.ball_mem_nhds (f x) hV)))
    with ⟨n, hn, y, hyW, hfyW⟩
  let t : Fin (n + 1) → X := fun j ↦ f^[j.val] y
  let s : Fin (n + 1) → X := fun j ↦ if j = 0 ∨ j = Fin.last n then x else t j
  refine ⟨n, hn, s, by simp [s], by simp [s], fun i ↦ ?_⟩
  have hcast_ne_last : i.castSucc ≠ Fin.last n := fun h ↦
    Nat.ne_of_lt i.isLt (by simpa only [Fin.val_castSucc, Fin.val_last] using congrArg Fin.val h)
  have hstep₁ : (f (s i.castSucc), f (t i.castSucc)) ∈ V := by
    by_cases h0 : i.castSucc = 0
    · simp only [s, h0, true_or, ↓reduceIte, t, Fin.val_zero, Function.iterate_zero_apply]
      exact hVsymm hyW.2
    · simp only [s, not_or.mpr ⟨h0, hcast_ne_last⟩, ↓reduceIte]; exact refl_mem_uniformity hV
  have hft : f (t i.castSucc) = t i.succ := by
    simp only [t, Fin.val_castSucc, Fin.val_succ, ← Function.iterate_succ_apply' f i.val y]
  have hstep₂ : (t i.succ, s i.succ) ∈ V := by
    by_cases hlast : i.succ = Fin.last n
    · simp only [s, hlast, or_true, ↓reduceIte, t, Fin.val_last]; exact hfyW.1
    · simp only [s, not_or.mpr ⟨Fin.succ_ne_zero i, hlast⟩, ↓reduceIte]
      exact refl_mem_uniformity hV
  exact hVE ⟨t i.succ, hft ▸ hstep₁, hstep₂⟩

private lemma exists_entourage_iterate_chain {f : X → X} (hf : UniformContinuous f) :
    ∀ (m : ℕ) {E : Set (X × X)}, E ∈ uniformity X →
      ∃ F ∈ uniformity X, ∀ p : ℕ → X,
        (∀ k < m, (f (p k), p (k + 1)) ∈ F) → (f^[m] (p 0), p m) ∈ E := by
  intro m
  induction m with
  | zero => intro E hE; exact ⟨Set.univ, Filter.univ_mem, fun _ _ ↦ refl_mem_uniformity hE⟩
  | succ m ih =>
    intro E hE
    rcases comp_mem_uniformity_sets hE with ⟨U, hU, hUE⟩
    rcases ih (hf hU) with ⟨F₁, hF₁, hih⟩
    refine ⟨F₁ ∩ U, Filter.inter_mem hF₁ hU, fun p hp ↦ ?_⟩
    rw [Function.iterate_succ_apply']
    exact hUE ⟨f (p m), hih p fun k hk ↦ (hp k (Nat.lt_succ_of_lt hk)).1,
      (hp m (Nat.lt_succ_self m)).2⟩

/-- For a uniformly continuous map $f : X \to X$ on a uniform space whose iterated ranges
$\mathrm{range}(f^{[n]})$ are all closed, the chain-recurrent set is contained in the limit set:
$\mathcal{CR}(f) \subseteq \Lambda(f)$. -/
theorem chainRecurrentSet_subset_limitSet {f : X → X} (hf : UniformContinuous f)
    (hclosed : ∀ n : ℕ, IsClosed (Set.range (f^[n]))) :
    chainRecurrentSet f ⊆ limitSet f := by
  intro x hx
  rw [mem_limitSet_iff]
  intro m
  rw [← (hclosed m).closure_eq, mem_closure_iff_nhds]
  intro W hW
  rcases UniformSpace.mem_nhds_iff.mp hW with ⟨E, hE, hEW⟩
  rcases exists_entourage_iterate_chain hf m hE with ⟨F, hF, hchain⟩
  rcases hx F hF with ⟨n, hn, s, hs0, hsn, hsstep⟩
  have hn_pos : 0 < n := Nat.lt_of_lt_of_le Nat.zero_lt_one hn
  let p : ℕ → X := fun k ↦ s ⟨k % n, Nat.lt_succ_of_lt (Nat.mod_lt k hn_pos)⟩
  have hp_step : ∀ k : ℕ, (f (p k), p (k + 1)) ∈ F := by
    intro k
    let i : Fin n := ⟨k % n, Nat.mod_lt k hn_pos⟩
    have hpk1 : p (k + 1) = s i.succ := by
      by_cases hlt : k % n + 1 < n
      · have hmod : (k + 1) % n = k % n + 1 := by
          rw [Nat.add_mod, Nat.mod_eq_of_lt (by omega : 1 < n), Nat.mod_eq_of_lt hlt]
        simp only [p, hmod]; rfl
      · have heq : k % n + 1 = n := by have := Nat.mod_lt k hn_pos; omega
        have hmod : (k + 1) % n = 0 := Nat.mod_eq_zero_of_dvd
          ⟨k / n + 1, by have := Nat.div_add_mod k n; linarith⟩
        simp only [p, hmod, show i.succ = Fin.last n from Fin.ext heq, hsn]
        exact hs0
    rw [show p k = s i.castSucc from rfl, hpk1]
    exact hsstep i
  have hle : m ≤ m * n := Nat.le_mul_of_pos_right m hn_pos
  let q : ℕ → X := fun j ↦ p (m * n - m + j)
  have hqm : q m = x := by simp only [q, Nat.sub_add_cancel hle, p, Nat.mul_mod_left]; exact hs0
  refine ⟨f^[m] (q 0), hEW ?_, ⟨q 0, rfl⟩⟩
  rw [← hqm]
  exact hchain q fun k _ ↦ hp_step (m * n - m + k)

/-- Full discrete-time recurrence hierarchy on uniform spaces: for a uniformly continuous map
$f : X \to X$ with closed iterated ranges,
$\mathrm{Per}(f) \subseteq \mathrm{Rec}(f) \subseteq \Omega(f) \subseteq \mathcal{CR}(f)
\subseteq \Lambda(f)$. -/
theorem recurrence_hierarchy_subset_limitSet {f : X → X} (hf : UniformContinuous f)
    (hclosed : ∀ n : ℕ, IsClosed (Set.range (f^[n]))) :
    Function.periodicPts f ⊆ recurrentSet f ∧
      recurrentSet f ⊆ nonwanderingSet f ∧
      nonwanderingSet f ⊆ chainRecurrentSet f ∧
      chainRecurrentSet f ⊆ limitSet f :=
  ⟨(periodicPts_subset_uniformlyRecurrentSet f).trans (uniformlyRecurrentSet_subset_recurrentSet f),
    recurrentSet_subset_nonwanderingSet f,
    nonwanderingSet_subset_chainRecurrentSet hf.continuous,
    chainRecurrentSet_subset_limitSet hf hclosed⟩

end ChainRecurrence

end Dynamics

namespace MulAction

section TopologicalTransitivityAndMixing

/-- Right-translate characterization of Mathlib's `MulAction.IsTopologicallyTransitive`: an action
of a monoid $M$ on $X$ is topologically transitive if and only if for all nonempty open sets
$U, V \subseteq X$ there exists $g \in M$ with $(U \cap g \cdot V)$ nonempty. -/
theorem isTopologicallyTransitive_iff_inter_smul (M X : Type*) [Monoid M] [TopologicalSpace X]
    [MulAction M X] :
    IsTopologicallyTransitive M X ↔
      ∀ U V : Set X, IsOpen U → U.Nonempty → IsOpen V → V.Nonempty →
        ∃ g : M, (U ∩ g • V).Nonempty := by
  rw [isTopologicallyTransitive_iff]
  constructor
  · intro h U V hUo hUne hVo hVne
    rcases h hVo hVne hUo hUne with ⟨g, hg⟩
    exact ⟨g, by rwa [Set.inter_comm]⟩
  · intro h U V hUo hUne hVo hVne
    rcases h V U hVo hVne hUo hUne with ⟨g, hg⟩
    exact ⟨g, by rwa [Set.inter_comm]⟩

/-- An action of a monoid $M$ on a topological space $X$ is topologically mixing if for all
nonempty open sets $U, V \subseteq X$, the set of elements $g \in M$ failing
$(U \cap g \cdot V) \neq \emptyset$ is finite. -/
def IsTopologicallyMixing (M X : Type*) [Monoid M] [TopologicalSpace X] [MulAction M X] : Prop :=
  ∀ U V : Set X, IsOpen U → U.Nonempty → IsOpen V → V.Nonempty →
    ∃ F : Finset M, ∀ g : M, g ∉ F → (U ∩ g • V).Nonempty

lemma isTopologicallyMixing_def (M X : Type*) [Monoid M] [TopologicalSpace X] [MulAction M X] :
    IsTopologicallyMixing M X =
      (∀ U V : Set X, IsOpen U → U.Nonempty → IsOpen V → V.Nonempty →
        ∃ F : Finset M, ∀ g : M, g ∉ F → (U ∩ g • V).Nonempty) :=
  rfl

@[simp, grind =]
lemma isTopologicallyMixing_iff (M X : Type*) [Monoid M] [TopologicalSpace X] [MulAction M X] :
    IsTopologicallyMixing M X ↔
      ∀ U V : Set X, IsOpen U → U.Nonempty → IsOpen V → V.Nonempty →
        ∃ F : Finset M, ∀ g : M, g ∉ F → (U ∩ g • V).Nonempty :=
  Iff.rfl

/-- Left-translate characterization of `MulAction.IsTopologicallyMixing`: an action is topologically
mixing if and only if for all nonempty open $U, V \subseteq X$, $(g \cdot U \cap V)$ is nonempty
for all but finitely many $g \in M$. -/
theorem isTopologicallyMixing_iff_smul_inter (M X : Type*) [Monoid M] [TopologicalSpace X]
    [MulAction M X] :
    IsTopologicallyMixing M X ↔
      ∀ U V : Set X, IsOpen U → U.Nonempty → IsOpen V → V.Nonempty →
        ∃ F : Finset M, ∀ g : M, g ∉ F → (g • U ∩ V).Nonempty := by
  rw [isTopologicallyMixing_iff]
  constructor
  · intro h U V hUo hUne hVo hVne
    rcases h V U hVo hVne hUo hUne with ⟨F, hF⟩
    exact ⟨F, fun g hg ↦ by simpa only [Set.inter_comm] using hF g hg⟩
  · intro h U V hUo hUne hVo hVne
    rcases h V U hVo hVne hUo hUne with ⟨F, hF⟩
    exact ⟨F, fun g hg ↦ by simpa only [Set.inter_comm] using hF g hg⟩

/-- Every topologically mixing action of an infinite monoid $M$ is topologically transitive. -/
theorem IsTopologicallyMixing.isTopologicallyTransitive {M X : Type*} [Monoid M] [Infinite M]
    [TopologicalSpace X] [MulAction M X] (hM : IsTopologicallyMixing M X) :
    IsTopologicallyTransitive M X := by
  refine (isTopologicallyTransitive_iff_inter_smul M X).mpr fun U V hUo hUne hVo hVne ↦ ?_
  rcases hM U V hUo hUne hVo hVne with ⟨F, hF⟩
  rcases Infinite.exists_notMem_finset F with ⟨g, hg⟩
  exact ⟨g, hF g hg⟩

/-- Under a topologically transitive action of a monoid $M$ on a topological space $X$, every closed
forward-invariant subset $S \subseteq X$ with nonempty interior equals `Set.univ`. -/
theorem eq_univ_of_isClosed_isInvariant_nonempty_interior {M X : Type*} [Monoid M]
    [TopologicalSpace X] [MulAction M X] (hT : IsTopologicallyTransitive M X) {S : Set X}
    (hScl : IsClosed S) (hSinv : ∀ g : M, g • S ⊆ S) (hSint : (interior S).Nonempty) :
    S = Set.univ := by
  have hsub : ⋃ g : M, g • interior S ⊆ S :=
    Set.iUnion_subset fun g ↦ (Set.smul_set_mono interior_subset).trans (hSinv g)
  have hdense : Dense S := (isOpen_interior.dense_iUnion_smul M hSint).mono hsub
  rw [← hScl.closure_eq, hdense.closure_eq]

end TopologicalTransitivityAndMixing

end MulAction

namespace Dynamics

section Witnesses

/-- The zero map on $\mathrm{ZMod}\,2$ is nilpotent with index $1$ and terminal point $0$. -/
theorem isNilpotentMap_zero_zmod_two : IsNilpotentMap (fun _ : ZMod 2 ↦ (0 : ZMod 2)) :=
  ⟨0, 1, le_rfl, fun _ ↦ rfl⟩

/-- The zero map on $\mathrm{ZMod}\,2$ is stable. -/
theorem isStable_zero_zmod_two : IsStable (fun _ : ZMod 2 ↦ (0 : ZMod 2)) :=
  isNilpotentMap_zero_zmod_two.isStable

/-- The limit set of the zero map on $\mathrm{ZMod}\,2$ is $\{0\}$. -/
theorem limitSet_zero_zmod_two :
    limitSet (fun _ : ZMod 2 ↦ (0 : ZMod 2)) = {(0 : ZMod 2)} := by
  ext x
  rw [mem_limitSet_iff, mem_singleton_iff]
  refine ⟨fun h ↦ ?_, fun hx n ↦ ?_⟩
  · rcases h 1 with ⟨y, hy⟩
    exact hy.symm
  · subst hx
    cases n with
    | zero => exact ⟨0, rfl⟩
    | succ k => exact ⟨0, by simp [Function.iterate_succ_apply']⟩

private lemma nat_pred_iterate (n x : ℕ) : Nat.pred^[n] x = x - n := by
  induction n with
  | zero => simp
  | succ k ih =>
    rw [Function.iterate_succ_apply', ih, Nat.pred_eq_sub_one]
    omega

/-- The predecessor map `Nat.pred` on $\mathbb{N}$ is pointwise nilpotent with terminal point $0$.
-/
theorem isPointwiseNilpotent_nat_pred : IsPointwiseNilpotent Nat.pred := by
  refine ⟨0, fun x ↦ ⟨x + 1, Nat.succ_le_succ (Nat.zero_le x), fun n hn ↦ ?_⟩⟩
  rw [nat_pred_iterate]
  omega

/-- The predecessor map `Nat.pred` on $\mathbb{N}$ is not nilpotent. -/
theorem not_isNilpotentMap_nat_pred : ¬ IsNilpotentMap Nat.pred := by
  rintro ⟨x₀, n₀, _, h⟩
  have h1 := h (x₀ + n₀ + 1)
  rw [nat_pred_iterate] at h1
  omega

/-- The limit set of `Nat.pred` on $\mathbb{N}$ is `Set.univ` because `Nat.pred` is surjective. -/
theorem limitSet_nat_pred : limitSet Nat.pred = Set.univ :=
  (limitSet_eq_univ_iff_surjective Nat.pred).mpr fun x ↦ ⟨x + 1, rfl⟩

private lemma nat_succ_iterate (n x : ℕ) : Nat.succ^[n] x = x + n := by
  induction n with
  | zero => simp
  | succ k ih =>
    rw [Function.iterate_succ_apply', ih]
    omega

/-- The limit set of `Nat.succ` on $\mathbb{N}$ is empty. -/
theorem limitSet_nat_succ : limitSet Nat.succ = ∅ := by
  ext x
  simp only [mem_limitSet_iff, mem_empty_iff_false, iff_false]
  intro h
  rcases h (x + 1) with ⟨y, hy⟩
  rw [nat_succ_iterate] at hy
  omega

/-- The successor map `Nat.succ` on $\mathbb{N}$ is not stable. -/
theorem not_isStable_nat_succ : ¬ IsStable Nat.succ := by
  rintro ⟨n, _, h⟩
  have hmem : n ∈ Set.range (Nat.succ^[n]) := ⟨0, by rw [nat_succ_iterate]; omega⟩
  rw [← h] at hmem
  rcases hmem with ⟨y, hy⟩
  rw [nat_succ_iterate] at hy
  omega

/-- The successor map `Nat.succ` on $\mathbb{N}$ is not pointwise nilpotent. -/
theorem not_isPointwiseNilpotent_nat_succ : ¬ IsPointwiseNilpotent Nat.succ := by
  rintro ⟨x₀, h⟩
  rcases h 0 with ⟨n₀, _, hn₀⟩
  have h1 := hn₀ n₀ le_rfl
  have h2 := hn₀ (n₀ + 1) (Nat.le_succ n₀)
  rw [nat_succ_iterate] at h1 h2
  omega

/-- On $\mathbb{N}$ with its canonical discrete uniformity, the chain-recurrent set of `Nat.succ`
is empty. -/
theorem chainRecurrentSet_nat_succ : chainRecurrentSet Nat.succ = ∅ := by
  have hsub : chainRecurrentSet Nat.succ ⊆ limitSet Nat.succ :=
    chainRecurrentSet_subset_limitSet (DiscreteUniformity.uniformContinuous ℕ Nat.succ)
      fun _ ↦ isClosed_discrete _
  rw [limitSet_nat_succ] at hsub
  exact subset_empty_iff.mp hsub

/-- `[Nontrivial]` separation witness showing that pointwise nilpotency is strictly weaker than
nilpotency (`Nat.pred` on $\mathbb{N}$). -/
theorem exists_nontrivial_isPointwiseNilpotent_not_isNilpotentMap :
    ∃ (X : Type) (_ : Nontrivial X) (f : X → X),
      IsPointwiseNilpotent f ∧ ¬ IsNilpotentMap f :=
  ⟨ℕ, inferInstance, Nat.pred, isPointwiseNilpotent_nat_pred, not_isNilpotentMap_nat_pred⟩

private noncomputable def circleShear (x : AddCircle (1 : ℝ)) : AddCircle (1 : ℝ) :=
  x + (((1 / 2 : ℝ) * ‖x‖ : ℝ) : AddCircle (1 : ℝ))

private lemma continuous_circleShear : Continuous circleShear :=
  continuous_id.add (continuous_quotient_mk'.comp (continuous_const.mul continuous_norm))

private lemma circleShear_coe_le {t : ℝ} (ht0 : 0 ≤ t) (ht1 : t ≤ 1 / 2) :
    circleShear (t : AddCircle (1 : ℝ)) = ((3 / 2 * t : ℝ) : AddCircle (1 : ℝ)) := by
  have hnorm : ‖(t : AddCircle (1 : ℝ))‖ = t := by
    rw [(AddCircle.norm_coe_eq_abs_iff (1 : ℝ) one_ne_zero).mpr
      (by rw [abs_of_nonneg ht0, abs_one]; linarith), abs_of_nonneg ht0]
  simp only [circleShear, hnorm, ← QuotientAddGroup.mk_add]; congr 1; ring

private lemma circleShear_coe_ge {t : ℝ} (ht0 : 1 / 2 ≤ t) (ht1 : t ≤ 1) :
    circleShear (t : AddCircle (1 : ℝ)) = (((1 + t) / 2 : ℝ) : AddCircle (1 : ℝ)) := by
  have hcoe : (t : AddCircle (1 : ℝ)) = ((t - 1 : ℝ) : AddCircle (1 : ℝ)) := by
    rw [QuotientAddGroup.mk_sub, AddCircle.coe_period, sub_zero]
  have hnorm : ‖(t : AddCircle (1 : ℝ))‖ = 1 - t := by
    rw [hcoe, (AddCircle.norm_coe_eq_abs_iff (1 : ℝ) one_ne_zero).mpr
      (by rw [abs_of_nonpos (by linarith), abs_one]; linarith), abs_of_nonpos (by linarith)]; ring
  simp only [circleShear, hnorm, ← QuotientAddGroup.mk_add]; congr 1; ring

private lemma circleShear_iter_half (m : ℕ) :
    circleShear^[m] (((1 / 2 : ℝ) : AddCircle (1 : ℝ))) =
      ((1 - (1 / 2 : ℝ) ^ (m + 1) : ℝ) : AddCircle (1 : ℝ)) := by
  induction m with
  | zero => simp only [Function.iterate_zero_apply, zero_add, pow_one]; congr 1; norm_num
  | succ m ih =>
    rw [Function.iterate_succ_apply', ih]
    have hp : (0 : ℝ) < (1 / 2 : ℝ) ^ (m + 1) := by positivity
    have hle : (1 / 2 : ℝ) ^ (m + 1) ≤ 1 / 2 :=
      (pow_le_pow_of_le_one (by norm_num) (by norm_num) (Nat.succ_le_succ (Nat.zero_le m))).trans_eq
        (pow_one _)
    rw [circleShear_coe_ge (by linarith) (by linarith)]; congr 1; rw [pow_succ]; ring

private lemma circleShear_iter_back (k j : ℕ) (hjk : j ≤ k) :
    circleShear^[j] ((((2 / 3 : ℝ) ^ k * (1 / 2 : ℝ) : ℝ) : AddCircle (1 : ℝ))) =
      ((((2 / 3 : ℝ) ^ (k - j) * (1 / 2 : ℝ) : ℝ) : AddCircle (1 : ℝ))) := by
  induction j with
  | zero => simp
  | succ j ih =>
    rw [Function.iterate_succ_apply', ih (Nat.le_of_succ_le hjk)]
    have h0 : (0 : ℝ) ≤ (2 / 3 : ℝ) ^ (k - j) := by positivity
    have h1 : (2 / 3 : ℝ) ^ (k - j) ≤ 1 := pow_le_one₀ (by norm_num) (by norm_num)
    rw [circleShear_coe_le (by nlinarith) (by nlinarith)]
    congr 1; rw [show k - j = (k - (j + 1)) + 1 by omega, pow_succ]; ring

private lemma half_mem_chainRecurrentSet_circleShear :
    (((1 / 2 : ℝ) : AddCircle (1 : ℝ))) ∈ chainRecurrentSet circleShear := by
  intro E hE
  rcases Metric.mem_uniformity_dist.mp hE with ⟨ε, hε, hεE⟩
  rcases Metric.tendsto_atTop.mp ((tendsto_pow_atTop_nhds_zero_of_lt_one (r := (1 / 2 : ℝ))
    (by norm_num) (by norm_num)).comp (tendsto_add_atTop_nat 2)) (ε / 2) (half_pos hε) with ⟨m, hm⟩
  have h2 : Tendsto (fun k : ℕ ↦ (2 / 3 : ℝ) ^ k * (1 / 2 : ℝ)) atTop (𝓝 0) := by
    simpa only [zero_mul] using
      (tendsto_pow_atTop_nhds_zero_of_lt_one (by norm_num) (by norm_num)).mul_const (1 / 2 : ℝ)
  rcases Metric.tendsto_atTop.mp h2 (ε / 2) (half_pos hε) with ⟨k, hk⟩
  have hm_lt : (1 / 2 : ℝ) ^ (m + 2) < ε / 2 := by
    have := hm m le_rfl; rwa [Function.comp_apply, Real.dist_eq, sub_zero,
      abs_of_pos (by positivity)] at this
  have hk_lt : (2 / 3 : ℝ) ^ k * (1 / 2 : ℝ) < ε / 2 := by
    have := hk k le_rfl; rwa [Real.dist_eq, sub_zero, abs_of_pos (by positivity)] at this
  let b : AddCircle (1 : ℝ) := (((2 / 3 : ℝ) ^ k * (1 / 2 : ℝ) : ℝ) : AddCircle (1 : ℝ))
  let s : Fin (m + 1 + k + 1) → AddCircle (1 : ℝ) := fun j ↦
    if j.val ≤ m then circleShear^[j.val] (((1 / 2 : ℝ) : AddCircle (1 : ℝ)))
    else circleShear^[j.val - (m + 1)] b
  refine ⟨m + 1 + k, by omega, s, by simp [s], ?_, fun i ↦ ?_⟩
  · simp only [s, Fin.val_last, show ¬ (m + 1 + k ≤ m) by omega, ↓reduceIte,
      show m + 1 + k - (m + 1) = k by omega]
    simpa only [b, Nat.sub_self, pow_zero, one_mul] using circleShear_iter_back k k le_rfl
  · by_cases hi : i.val < m
    · rw [show s i.castSucc = circleShear^[i.val] (((1 / 2 : ℝ) : AddCircle (1 : ℝ))) by
        simp only [s, Fin.val_castSucc]; exact ite_eq_left (by omega),
        show s i.succ = circleShear^[i.val + 1] (((1 / 2 : ℝ) : AddCircle (1 : ℝ))) by
          simp only [s, Fin.val_succ]; exact ite_eq_left (by omega), Function.iterate_succ_apply']
      exact hεE (by rw [dist_self]; exact hε)
    · by_cases hieq : i.val = m
      · rw [show s i.castSucc = circleShear^[m] (((1 / 2 : ℝ) : AddCircle (1 : ℝ))) by
          simp only [s, Fin.val_castSucc, hieq, le_rfl, ↓reduceIte],
          show s i.succ = b by
            simp only [s, Fin.val_succ, hieq]
            rw [ite_eq_right (by omega), Nat.sub_self, Function.iterate_zero_apply],
          ← Function.iterate_succ_apply' circleShear m, circleShear_iter_half (m + 1),
          sub_eq_add_neg, QuotientAddGroup.mk_add, AddCircle.coe_period, zero_add]
        refine hεE ?_
        rw [dist_eq_norm, ← QuotientAddGroup.mk_sub, AddCircle.norm_eq]
        set d : ℝ := -(1 / 2 : ℝ) ^ (m + 2) - (2 / 3 : ℝ) ^ k * (1 / 2 : ℝ) with hd_def
        have hle : |d - round ((1 : ℝ)⁻¹ * d) * 1| ≤ |d - 0| := by
          simpa only [inv_one, one_mul, mul_one, Int.cast_zero] using round_le d 0
        have hneg : d ≤ 0 := by
          have hp1 : (0 : ℝ) ≤ (1 / 2 : ℝ) ^ (m + 2) := by positivity
          have hp2 : (0 : ℝ) ≤ (2 / 3 : ℝ) ^ k * (1 / 2 : ℝ) := by positivity
          linarith [hd_def]
        have habs : |d - 0| = (1 / 2 : ℝ) ^ (m + 2) + (2 / 3 : ℝ) ^ k * (1 / 2 : ℝ) := by
          rw [sub_zero, abs_of_nonpos hneg, hd_def]; ring
        linarith
      · rw [show s i.castSucc = circleShear^[i.val - (m + 1)] b by
          simp only [s, Fin.val_castSucc]; exact ite_eq_right (by omega),
          show s i.succ = circleShear^[(i.val - (m + 1)) + 1] b by
            simp only [s, Fin.val_succ]
            rw [ite_eq_right (by omega), show i.val + 1 - (m + 1) = (i.val - (m + 1)) + 1 by omega],
          Function.iterate_succ_apply']
        exact hεE (by rw [dist_self]; exact hε)

private lemma half_notMem_nonwanderingSet_circleShear :
    (((1 / 2 : ℝ) : AddCircle (1 : ℝ))) ∉ nonwanderingSet circleShear := by
  intro hnw
  let x₀ : AddCircle (1 : ℝ) := ((1 / 2 : ℝ) : AddCircle (1 : ℝ))
  rcases isNonwanderingPt_iff.mp hnw (Metric.ball x₀ (1 / 16))
    (Metric.isOpen_ball.mem_nhds (Metric.mem_ball_self (by norm_num))) with ⟨n, hn, y, hyU, hfyU⟩
  obtain ⟨t, htIco, rfl⟩ : ∃ t ∈ Set.Ico (0 : ℝ) 1, (t : AddCircle (1 : ℝ)) = y := by
    refine ⟨Int.fract (Quotient.out y), ⟨Int.fract_nonneg _, Int.fract_lt_one _⟩, ?_⟩
    rw [Int.fract, QuotientAddGroup.mk_sub,
      show (⌊Quotient.out y⌋ : ℝ) = ⌊Quotient.out y⌋ • (1 : ℝ) by simp,
      AddCircle.coe_zsmul, AddCircle.coe_period, smul_zero, sub_zero]
    exact Quotient.out_eq y
  have ht_abs : |t - 1 / 2| < 1 / 16 := by
    have hnorm : ‖((t - 1 / 2 : ℝ) : AddCircle (1 : ℝ))‖ = |t - 1 / 2| :=
      (AddCircle.norm_coe_eq_abs_iff (1 : ℝ) one_ne_zero).mpr
        (by rw [abs_one, abs_le]; exact ⟨by linarith [htIco.1], by linarith [htIco.2]⟩)
    simpa only [x₀, Metric.mem_ball, dist_eq_norm, ← QuotientAddGroup.mk_sub, hnorm] using hyU
  have ht_lo : 7 / 16 < t := by linarith [(abs_lt.mp ht_abs).1]
  have ht_hi : t < 9 / 16 := by linarith [(abs_lt.mp ht_abs).2]
  have hstep1 : ∃ u : ℝ, 9 / 16 < u ∧ u < 1 ∧
      circleShear (t : AddCircle (1 : ℝ)) = (u : AddCircle (1 : ℝ)) := by
    rcases le_or_gt t (1 / 2) with hle | hgt
    · exact ⟨3 / 2 * t, by linarith, by linarith, circleShear_coe_le (by linarith) hle⟩
    · exact ⟨(1 + t) / 2, by linarith, by linarith,
        circleShear_coe_ge (le_of_lt hgt) (le_of_lt htIco.2)⟩
  have hiter : ∀ k : ℕ, 1 ≤ k → ∃ u : ℝ, 9 / 16 < u ∧ u < 1 ∧
      circleShear^[k] (t : AddCircle (1 : ℝ)) = (u : AddCircle (1 : ℝ)) := by
    intro k hk; obtain ⟨k', rfl⟩ := Nat.exists_eq_add_of_le' hk
    induction k' with
    | zero => simpa only [zero_add, Function.iterate_one] using hstep1
    | succ k' ih =>
      rcases ih (Nat.succ_le_succ (Nat.zero_le k')) with ⟨u, hu1, hu2, hu_eq⟩
      rw [show k' + 1 + 1 = (k' + 1) + 1 by omega, Function.iterate_succ_apply', hu_eq]
      exact ⟨(1 + u) / 2, by linarith, by linarith, circleShear_coe_ge (by linarith) (le_of_lt hu2)⟩
  rcases hiter n hn with ⟨u, hu1, hu2, hu_eq⟩
  have hfu : dist (circleShear^[n] (t : AddCircle (1 : ℝ))) x₀ < 1 / 16 := hfyU
  rw [hu_eq, dist_eq_norm, ← QuotientAddGroup.mk_sub,
    (AddCircle.norm_coe_eq_abs_iff (1 : ℝ) one_ne_zero).mpr
      (by rw [abs_of_pos (by linarith), abs_one]; linarith), abs_of_pos (by linarith)] at hfu
  linarith

/-- `[Nontrivial]` separation witness showing that the nonwandering set is strictly contained in
the chain-recurrent set even for a uniformly continuous map on a compact metric space with closed
iterated ranges (the circle shear on $\mathbb{R} / \mathbb{Z}$). -/
theorem exists_nontrivial_chainRecurrent_not_nonwandering :
    ∃ (X : Type) (_ : Nontrivial X) (_ : UniformSpace X) (f : X → X),
      UniformContinuous f ∧ (∀ n : ℕ, IsClosed (Set.range (f^[n]))) ∧
        nonwanderingSet f ⊂ chainRecurrentSet f := by
  have : Fact (0 < (1 : ℝ)) := ⟨by norm_num⟩
  have hnt : Nontrivial (AddCircle (1 : ℝ)) := by
    refine ⟨((0 : ℝ) : AddCircle (1 : ℝ)), ((1 / 2 : ℝ) : AddCircle (1 : ℝ)), fun h ↦ ?_⟩
    have hnorm := congrArg norm h
    have h0 : ‖((0 : ℝ) : AddCircle (1 : ℝ))‖ = 0 := by simp
    have hhalf : ‖((1 / 2 : ℝ) : AddCircle (1 : ℝ))‖ = 1 / 2 := by
      rw [(AddCircle.norm_coe_eq_abs_iff (1 : ℝ) one_ne_zero).mpr (by norm_num)]; norm_num
    linarith
  refine ⟨AddCircle (1 : ℝ), hnt, inferInstance, circleShear,
    CompactSpace.uniformContinuous_of_continuous continuous_circleShear,
    fun n ↦ by rw [← Set.image_univ]; exact (isCompact_univ.image
      (continuous_circleShear.iterate n)).isClosed,
    nonwanderingSet_subset_chainRecurrentSet continuous_circleShear,
    fun hsub ↦ half_notMem_nonwanderingSet_circleShear
      (hsub half_mem_chainRecurrentSet_circleShear)⟩

/-- `[Nontrivial]` witness of a topologically mixing (hence topologically transitive) group action
of an infinite group on a compact Hausdorff space: the shift action of `Multiplicative ℤ` on
`ℤ → Bool`. -/
theorem exists_nontrivial_isTopologicallyMixing_groupAction :
    ∃ (G X : Type) (_ : Group G) (_ : Infinite G) (_ : Nontrivial X) (_ : TopologicalSpace X)
      (_ : MulAction G X), MulAction.IsTopologicallyMixing G X := by
  let instAct : MulAction (Multiplicative ℤ) (ℤ → Bool) :=
    { smul := fun g x k ↦ x (k + Multiplicative.toAdd g)
      one_smul := fun x ↦ by funext k; change x (k + 0) = x k; rw [add_zero]
      mul_smul := fun g h x ↦ by
        funext k
        change x (k + (Multiplicative.toAdd g + Multiplicative.toAdd h)) =
          x (k + Multiplicative.toAdd g + Multiplicative.toAdd h)
        rw [add_assoc] }
  refine ⟨Multiplicative ℤ, ℤ → Bool, inferInstance, inferInstance,
    ⟨fun _ ↦ false, fun _ ↦ true, fun h ↦ by simpa using congr_fun h 0⟩,
    inferInstance, instAct, ?_⟩
  intro U V hUo ⟨u, hu⟩ hVo ⟨v, hv⟩
  classical
  rcases isOpen_pi_iff.mp hUo u hu with ⟨I, s, hs, hIU⟩
  rcases isOpen_pi_iff.mp hVo v hv with ⟨J, t, ht, hJV⟩
  let F : Finset (Multiplicative ℤ) :=
    (I ×ˢ J).image (fun p ↦ Multiplicative.ofAdd (p.2 - p.1))
  refine ⟨F, fun g hg ↦ ?_⟩
  let y : ℤ → Bool := fun k ↦ if k ∈ J then v k else u (k - Multiplicative.toAdd g)
  have hyV : y ∈ V := hJV fun j hj ↦ by
    have hjJ : j ∈ J := Finset.mem_coe.mp hj
    rw [show y j = v j from ite_eq_left hjJ]; exact (ht j hjJ).2
  have hgyU : instAct.smul g y ∈ U := hIU fun i hi ↦ by
    have hiI : i ∈ I := Finset.mem_coe.mp hi
    have hnotJ : i + Multiplicative.toAdd g ∉ J := fun hmem ↦ hg <| Finset.mem_image.mpr
      ⟨(i, i + Multiplicative.toAdd g), Finset.mem_product.mpr ⟨hiI, hmem⟩, by simp⟩
    have hgyi : instAct.smul g y i = u i := by
      change (if i + Multiplicative.toAdd g ∈ J then v (i + Multiplicative.toAdd g)
        else u (i + Multiplicative.toAdd g - Multiplicative.toAdd g)) = u i
      rw [ite_eq_right hnotJ, add_sub_cancel_right]
    rw [hgyi]; exact (hs i hiI).2
  exact ⟨instAct.smul g y, hgyU, ⟨y, hyV, rfl⟩⟩

/-- `[Nontrivial]` separation witness showing that an infinite group action can be topologically
transitive without being topologically mixing: `Multiplicative ℤ` acting on `ZMod 2` by parity
translation. -/
theorem exists_nontrivial_isTopologicallyTransitive_not_isTopologicallyMixing :
    ∃ (G X : Type) (_ : Group G) (_ : Infinite G) (_ : Nontrivial X) (_ : TopologicalSpace X)
      (_ : MulAction G X),
      MulAction.IsTopologicallyTransitive G X ∧ ¬ MulAction.IsTopologicallyMixing G X := by
  let instAct : MulAction (Multiplicative ℤ) (ZMod 2) :=
    { smul := fun g x ↦ ((Multiplicative.toAdd g : ℤ) : ZMod 2) + x
      one_smul := fun x ↦ by change ((0 : ℤ) : ZMod 2) + x = x; simp
      mul_smul := fun g h x ↦ by
        change (((Multiplicative.toAdd g + Multiplicative.toAdd h : ℤ) : ZMod 2)) + x =
          ((Multiplicative.toAdd g : ℤ) : ZMod 2) + (((Multiplicative.toAdd h : ℤ) : ZMod 2) + x)
        rw [Int.cast_add, add_assoc] }
  refine ⟨Multiplicative ℤ, ZMod 2, inferInstance, inferInstance, ⟨0, 1, by decide⟩,
    inferInstance, instAct, ?_, ?_⟩
  · refine (MulAction.isTopologicallyTransitive_iff_inter_smul (Multiplicative ℤ) (ZMod 2)).mpr
      fun U V _ ⟨u, hu⟩ _ ⟨v, hv⟩ ↦ ?_
    have hcases : ∀ a b : ZMod 2, a = b ∨ a = 1 + b := by decide
    rcases hcases u v with rfl | rfl
    · refine ⟨Multiplicative.ofAdd 0, u, hu, ⟨u, hv, ?_⟩⟩
      change ((0 : ℤ) : ZMod 2) + u = u; simp
    · refine ⟨Multiplicative.ofAdd 1, 1 + v, hu, ⟨v, hv, ?_⟩⟩
      change ((1 : ℤ) : ZMod 2) + v = 1 + v; simp
  · intro hmix
    rcases hmix {(0 : ZMod 2)} {(0 : ZMod 2)} (isOpen_discrete _) (singleton_nonempty 0)
      (isOpen_discrete _) (singleton_nonempty 0) with ⟨F, hF⟩
    let M : ℕ := F.sup (fun g ↦ (Multiplicative.toAdd g).natAbs)
    let k : ℤ := 2 * (M : ℤ) + 1
    let g : Multiplicative ℤ := Multiplicative.ofAdd k
    have hg : g ∉ F := fun hmem ↦ by
      have hle : k.natAbs ≤ M := Finset.le_sup (f := fun h ↦ (Multiplicative.toAdd h).natAbs) hmem
      omega
    rcases hF g hg with ⟨z, hz0, ⟨w, hw0, hgw⟩⟩
    rw [mem_singleton_iff] at hz0 hw0
    subst hz0 hw0
    have hgw' : (k : ZMod 2) + 0 = 0 := hgw
    rw [add_zero, ZMod.intCast_zmod_eq_zero_iff_dvd] at hgw'
    rcases hgw' with ⟨q, hq⟩
    omega

end Witnesses

end Dynamics
