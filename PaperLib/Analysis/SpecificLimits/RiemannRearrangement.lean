module

public import Mathlib.Analysis.Normed.Group.InfiniteSum
public import Mathlib.Analysis.Normed.Module.FiniteDimension
public import Mathlib.Data.PNat.Defs

import Mathlib.Analysis.PSeries
import Mathlib.Analysis.SpecificLimits.Normed
import Mathlib.Data.Nat.Nth
import Mathlib.Data.PNat.Equiv
import Mathlib.Topology.Algebra.InfiniteSum.Real

/-!
# Conditional Convergence and the Riemann Series Rearrangement Theorem

In `Mathlib`, `Summable` and `HasSum` over `ℕ` express unconditional summability with respect to
the `atTop` filter of finite subsets of `ℕ`. For signed or vector-valued series whose partial sums
converge only because of cancellation in the natural order of summation, one must distinguish
ordinary ordered partial-sum convergence from absolute and unconditional summability.

This module introduces `Filter.IsSeriesConvergent`, `Filter.IsAbsolutelyConvergent`, and
`Filter.IsConditionallyConvergent` under standard Lean axioms, proves rearrangement invariance for
absolutely convergent series in complete seminormed additive groups, proves divergence of both the
positive and negative parts of any conditionally convergent real series, establishes all four
regimes of Riemann's series rearrangement theorem (arbitrary finite real limit, divergence to
`+∞`, divergence to `-∞`, and non-convergence in `ℝ` or `±∞`) together with a `1`-indexed `ℕ+`
bridge, and provides the alternating harmonic series as a canonical non-vacuity witness.

## Main declarations

* `Filter.IsSeriesConvergent`, `Filter.isSeriesConvergent_def`, `Filter.isSeriesConvergent_iff`:
  ordinary ordered convergence of `∑ k, a k` via `Tendsto (fun N ↦ ∑ k ∈ Finset.range N, a k)
  atTop (𝓝 l)`, together with algebraic closure lemmas, vanishing of the general term
  (`Filter.IsSeriesConvergent.tendsto_zero`), and `Filter.isSeriesConvergent_of_hasSum` /
  `Filter.isSeriesConvergent_of_summable`.
* `Filter.IsAbsolutelyConvergent`, `Filter.isAbsolutelyConvergent_def`,
  `Filter.isAbsolutelyConvergent_iff`, `Filter.isAbsolutelyConvergent_iff_summable_norm`,
  `Filter.IsAbsolutelyConvergent.summable`, `Filter.isAbsolutelyConvergent_iff_summable`,
  `Filter.IsAbsolutelyConvergent.isSeriesConvergent`,
  `Filter.IsAbsolutelyConvergent.hasSum_comp_perm`,
  `Filter.IsAbsolutelyConvergent.tendsto_sum_range_comp_perm`: absolute series convergence and
  invariance under arbitrary permutations `Equiv.Perm ℕ`.
* `Filter.IsConditionallyConvergent`, `Filter.isConditionallyConvergent_def`,
  `Filter.isConditionallyConvergent_iff`,
  `Filter.IsConditionallyConvergent.not_summable_posPart`,
  `Filter.IsConditionallyConvergent.not_summable_negPart`,
  `Filter.IsConditionallyConvergent.tendsto_sum_posPart_atTop`,
  `Filter.IsConditionallyConvergent.tendsto_sum_negPart_atTop`,
  `Filter.IsConditionallyConvergent.infinite_pos`,
  `Filter.IsConditionallyConvergent.infinite_neg`: conditional series convergence and divergence
  of positive and negative parts.
* `Filter.IsConditionallyConvergent.exists_perm_tendsto_sum_range`,
  `Filter.IsConditionallyConvergent.exists_perm_tendsto_atTop`,
  `Filter.IsConditionallyConvergent.exists_perm_tendsto_atBot`,
  `Filter.IsConditionallyConvergent.exists_perm_not_tendsto`,
  `Filter.IsConditionallyConvergent.riemann_rearrangement`: Riemann's series rearrangement theorem
  over `ℕ`.
* `Filter.IsConditionallyConvergent.exists_perm_pnat_tendsto`,
  `Filter.IsConditionallyConvergent.exists_perm_pnat_tendsto_atTop`,
  `Filter.IsConditionallyConvergent.exists_perm_pnat_tendsto_atBot`,
  `Filter.IsConditionallyConvergent.exists_perm_pnat_not_tendsto`,
  `Filter.IsConditionallyConvergent.riemann_rearrangement_pnat`: `1`-indexed `ℕ+` bridge via
  `Nat.succPNat`.
* `Filter.isConditionallyConvergent_alternating_harmonic`,
  `Filter.exists_isSeriesConvergent_not_summable`: conditional convergence of the alternating
  harmonic series `(-1)^n / (n + 1)` and strict separation between `Filter.IsSeriesConvergent` and
  `Summable`.

## References

* Shaocong Ma, Heng Huang, *On the Optimal Construction of Unbiased Gradient Estimators for
  Zeroth-Order Optimization*, arXiv:2510.19953 (2025) (source licensed under CC BY 4.0).
-/

public section

open scoped Topology

namespace Filter

/-! ### Ordinary partial-sum series convergence -/

section AddCommMonoid

variable {E : Type*} [AddCommMonoid E] [TopologicalSpace E]

/-- A `ℕ`-indexed series `∑ k, a k` in a topological additive commutative monoid converges in the
ordinary ordered sense if its finite partial sums `N ↦ ∑ k ∈ Finset.range N, a k` converge to some
limit `l : E` as `N → ∞`. -/
def IsSeriesConvergent (a : ℕ → E) : Prop :=
  ∃ l : E, Tendsto (fun N ↦ ∑ k ∈ Finset.range N, a k) atTop (𝓝 l)

/-- Definitional expansion of `Filter.IsSeriesConvergent`. -/
theorem isSeriesConvergent_def (a : ℕ → E) :
    IsSeriesConvergent a = ∃ l : E, Tendsto (fun N ↦ ∑ k ∈ Finset.range N, a k) atTop (𝓝 l) := by
  rfl

/-- Characterization of `Filter.IsSeriesConvergent` via convergence of `Finset.range` partial
sums. -/
theorem isSeriesConvergent_iff {a : ℕ → E} :
    IsSeriesConvergent a ↔ ∃ l : E, Tendsto (fun N ↦ ∑ k ∈ Finset.range N, a k) atTop (𝓝 l) := by
  rfl

/-- The identically zero sequence forms a convergent series with limit `0`. -/
theorem isSeriesConvergent_zero : IsSeriesConvergent (0 : ℕ → E) :=
  ⟨0, by simpa using (tendsto_const_nhds : Tendsto (fun _ : ℕ ↦ (0 : E)) atTop (𝓝 0))⟩

/-- Any unconditionally convergent series with `HasSum a l` converges in the sense of ordered
partial sums. -/
theorem isSeriesConvergent_of_hasSum {a : ℕ → E} {l : E} (h : HasSum a l) :
    IsSeriesConvergent a :=
  ⟨l, h.tendsto_sum_nat⟩

/-- Any unconditionally `Summable` `ℕ`-indexed series converges in the sense of ordered partial
sums. -/
theorem isSeriesConvergent_of_summable {a : ℕ → E} (ha : Summable a) :
    IsSeriesConvergent a :=
  let ⟨_, hl⟩ := ha
  isSeriesConvergent_of_hasSum hl

/-- Ordinary series convergence is closed under termwise addition when addition is continuous. -/
theorem IsSeriesConvergent.add [ContinuousAdd E] {a b : ℕ → E}
    (ha : IsSeriesConvergent a) (hb : IsSeriesConvergent b) :
    IsSeriesConvergent (a + b) := by
  rcases ha with ⟨la, hla⟩
  rcases hb with ⟨lb, hlb⟩
  refine ⟨la + lb, ?_⟩
  simpa only [Pi.add_apply, Finset.sum_add_distrib] using hla.add hlb

end AddCommMonoid

section AddCommGroup

variable {E : Type*} [AddCommGroup E] [TopologicalSpace E]

/-- Ordinary series convergence is preserved under termwise negation when negation is
continuous. -/
theorem IsSeriesConvergent.neg [ContinuousNeg E] {a : ℕ → E} (ha : IsSeriesConvergent a) :
    IsSeriesConvergent (-a) := by
  rcases ha with ⟨l, hl⟩
  refine ⟨-l, ?_⟩
  simpa only [Pi.neg_apply, Finset.sum_neg_distrib] using hl.neg

/-- Negating a sequence preserves `Filter.IsSeriesConvergent`. -/
theorem isSeriesConvergent_neg_iff [ContinuousNeg E] {a : ℕ → E} :
    IsSeriesConvergent (-a) ↔ IsSeriesConvergent a :=
  ⟨fun h ↦ neg_neg a ▸ h.neg, IsSeriesConvergent.neg⟩

/-- Ordinary series convergence is closed under termwise subtraction in a topological additive
group. -/
theorem IsSeriesConvergent.sub [IsTopologicalAddGroup E] {a b : ℕ → E}
    (ha : IsSeriesConvergent a) (hb : IsSeriesConvergent b) :
    IsSeriesConvergent (a - b) := by
  rw [sub_eq_add_neg]
  exact ha.add hb.neg

/-- If `∑ k, a k` converges in a topological additive group, then `a n → 0` as `n → ∞`. -/
theorem IsSeriesConvergent.tendsto_zero [IsTopologicalAddGroup E] {a : ℕ → E}
    (ha : IsSeriesConvergent a) : Tendsto a atTop (𝓝 0) := by
  rcases ha with ⟨l, hl⟩
  have hshift : Tendsto (fun N ↦ ∑ k ∈ Finset.range (N + 1), a k) atTop (𝓝 l) :=
    hl.comp (tendsto_add_atTop_nat 1)
  have hdiff : Tendsto (fun N ↦ (∑ k ∈ Finset.range (N + 1), a k) -
      ∑ k ∈ Finset.range N, a k) atTop (𝓝 (l - l)) := hshift.sub hl
  simpa only [Finset.sum_range_succ, add_sub_cancel_left, sub_self] using hdiff

end AddCommGroup

/-! ### Absolute convergence and permutation invariance -/

section AbsoluteConvergence

variable {E : Type*} [SeminormedAddCommGroup E]

/-- A `ℕ`-indexed series `∑ k, a k` in a seminormed additive commutative group converges
absolutely if the real series of norms `∑ k, ‖a k‖` converges in the sense of partial sums. -/
def IsAbsolutelyConvergent (a : ℕ → E) : Prop :=
  IsSeriesConvergent (fun n ↦ ‖a n‖)

/-- Definitional expansion of `Filter.IsAbsolutelyConvergent`. -/
theorem isAbsolutelyConvergent_def (a : ℕ → E) :
    IsAbsolutelyConvergent a = IsSeriesConvergent (fun n ↦ ‖a n‖) := by
  rfl

/-- Characterization of `Filter.IsAbsolutelyConvergent` via convergence of norm partial sums. -/
theorem isAbsolutelyConvergent_iff {a : ℕ → E} :
    IsAbsolutelyConvergent a ↔
      ∃ l : ℝ, Tendsto (fun N ↦ ∑ k ∈ Finset.range N, ‖a k‖) atTop (𝓝 l) := by
  rfl

/-- Because norms are nonnegative, partial-sum convergence of `∑ k, ‖a k‖` is equivalent to
unconditional summability `Summable (fun n ↦ ‖a n‖)`. -/
theorem isAbsolutelyConvergent_iff_summable_norm {a : ℕ → E} :
    IsAbsolutelyConvergent a ↔ Summable (fun n ↦ ‖a n‖) := by
  rw [isAbsolutelyConvergent_iff, Summable]
  exact exists_congr fun l ↦
    (hasSum_iff_tendsto_nat_of_nonneg (fun n ↦ norm_nonneg (a n)) l).symm

/-- In a complete seminormed additive commutative group, every absolutely convergent series is
unconditionally `Summable`. -/
theorem IsAbsolutelyConvergent.summable [CompleteSpace E] {a : ℕ → E}
    (ha : IsAbsolutelyConvergent a) : Summable a :=
  Summable.of_norm (isAbsolutelyConvergent_iff_summable_norm.mp ha)

/-- In a complete seminormed additive commutative group, every absolutely convergent series
converges in the sense of ordered partial sums. -/
theorem IsAbsolutelyConvergent.isSeriesConvergent [CompleteSpace E] {a : ℕ → E}
    (ha : IsAbsolutelyConvergent a) : IsSeriesConvergent a :=
  isSeriesConvergent_of_summable ha.summable

/-- Termwise negation preserves `Filter.IsAbsolutelyConvergent`. -/
theorem IsAbsolutelyConvergent.neg {a : ℕ → E} (ha : IsAbsolutelyConvergent a) :
    IsAbsolutelyConvergent (-a) := by
  simpa only [isAbsolutelyConvergent_iff, Pi.neg_apply, norm_neg] using ha

/-- Negating a sequence preserves `Filter.IsAbsolutelyConvergent`. -/
theorem isAbsolutelyConvergent_neg_iff {a : ℕ → E} :
    IsAbsolutelyConvergent (-a) ↔ IsAbsolutelyConvergent a :=
  ⟨fun h ↦ neg_neg a ▸ h.neg, IsAbsolutelyConvergent.neg⟩

/-- Absolute convergence is preserved under arbitrary index permutations `σ : Equiv.Perm ℕ`. -/
theorem IsAbsolutelyConvergent.comp_perm {a : ℕ → E} (ha : IsAbsolutelyConvergent a)
    (σ : Equiv.Perm ℕ) : IsAbsolutelyConvergent (fun n ↦ a (σ n)) := by
  rw [isAbsolutelyConvergent_iff_summable_norm] at ha ⊢
  exact σ.summable_iff.mpr ha

/-- **Rearrangement invariance (`HasSum` form).** In a complete seminormed additive commutative
group, rearranging an absolutely convergent series by any bijection `σ : Equiv.Perm ℕ` yields an
unconditionally summable series with the same sum `∑' n, a n`. -/
theorem IsAbsolutelyConvergent.hasSum_comp_perm [CompleteSpace E] {a : ℕ → E}
    (ha : IsAbsolutelyConvergent a) (σ : Equiv.Perm ℕ) :
    HasSum (fun n ↦ a (σ n)) (∑' n, a n) :=
  σ.hasSum_iff.mpr ha.summable.hasSum

/-- **Rearrangement invariance (partial-sum form).** In a complete seminormed additive commutative
group, for any absolutely convergent series `a` and any permutation `σ : Equiv.Perm ℕ`, the
rearranged partial sums `∑ k ∈ Finset.range N, a (σ k)` converge to `∑' n, a n`. -/
theorem IsAbsolutelyConvergent.tendsto_sum_range_comp_perm [CompleteSpace E] {a : ℕ → E}
    (ha : IsAbsolutelyConvergent a) (σ : Equiv.Perm ℕ) :
    Tendsto (fun N ↦ ∑ k ∈ Finset.range N, a (σ k)) atTop (𝓝 (∑' n, a n)) :=
  (ha.hasSum_comp_perm σ).tendsto_sum_nat

end AbsoluteConvergence

section FiniteDimensional

/-- In a finite-dimensional real normed space, absolute convergence coincides with `Mathlib`'s
unconditional `Summable` predicate. -/
theorem isAbsolutelyConvergent_iff_summable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [FiniteDimensional ℝ E] {a : ℕ → E} :
    IsAbsolutelyConvergent a ↔ Summable a :=
  isAbsolutelyConvergent_iff_summable_norm.trans summable_norm_iff

end FiniteDimensional

/-! ### Conditional convergence and divergence of positive and negative parts -/

section ConditionalConvergence

variable {E : Type*} [SeminormedAddCommGroup E]

/-- A `ℕ`-indexed series `∑ k, a k` in a seminormed additive commutative group converges
conditionally if its ordered partial sums converge while the series of norms diverges. -/
def IsConditionallyConvergent (a : ℕ → E) : Prop :=
  IsSeriesConvergent a ∧ ¬ IsAbsolutelyConvergent a

/-- Definitional expansion of `Filter.IsConditionallyConvergent`. -/
theorem isConditionallyConvergent_def (a : ℕ → E) :
    IsConditionallyConvergent a = (IsSeriesConvergent a ∧ ¬ IsAbsolutelyConvergent a) := by
  rfl

/-- Characterization of `Filter.IsConditionallyConvergent` in terms of partial sums of `a` and
`‖a‖`. -/
theorem isConditionallyConvergent_iff {a : ℕ → E} :
    IsConditionallyConvergent a ↔
      (∃ l : E, Tendsto (fun N ↦ ∑ k ∈ Finset.range N, a k) atTop (𝓝 l)) ∧
        ¬ ∃ l : ℝ, Tendsto (fun N ↦ ∑ k ∈ Finset.range N, ‖a k‖) atTop (𝓝 l) := by
  rfl

/-- A conditionally convergent series converges in the sense of ordered partial sums. -/
theorem IsConditionallyConvergent.isSeriesConvergent {a : ℕ → E}
    (ha : IsConditionallyConvergent a) : IsSeriesConvergent a :=
  ha.1

/-- A conditionally convergent series is not absolutely convergent. -/
theorem IsConditionallyConvergent.not_isAbsolutelyConvergent {a : ℕ → E}
    (ha : IsConditionallyConvergent a) : ¬ IsAbsolutelyConvergent a :=
  ha.2

/-- If `∑ k, a k` converges conditionally, then `a n → 0` as `n → ∞`. -/
theorem IsConditionallyConvergent.tendsto_zero {a : ℕ → E}
    (ha : IsConditionallyConvergent a) : Tendsto a atTop (𝓝 0) :=
  ha.isSeriesConvergent.tendsto_zero

/-- Conditional convergence is preserved under termwise negation. -/
theorem IsConditionallyConvergent.neg {a : ℕ → E} (ha : IsConditionallyConvergent a) :
    IsConditionallyConvergent (-a) :=
  ⟨ha.isSeriesConvergent.neg, mt isAbsolutelyConvergent_neg_iff.mp ha.not_isAbsolutelyConvergent⟩

/-- Negating a sequence preserves `Filter.IsConditionallyConvergent`. -/
theorem isConditionallyConvergent_neg_iff {a : ℕ → E} :
    IsConditionallyConvergent (-a) ↔ IsConditionallyConvergent a :=
  ⟨fun h ↦ neg_neg a ▸ h.neg, IsConditionallyConvergent.neg⟩

end ConditionalConvergence

section RealParts

private lemma max_sub_max_neg (x : ℝ) : max x 0 - max (-x) 0 = x := by
  rcases le_total x 0 with hx | hx
  · rw [max_eq_right hx, max_eq_left (neg_nonneg.mpr hx)]; ring
  · rw [max_eq_left hx, max_eq_right (neg_nonpos.mpr hx)]; ring

private lemma max_add_max_neg (x : ℝ) : max x 0 + max (-x) 0 = ‖x‖ := by
  rw [Real.norm_eq_abs]
  rcases le_total x 0 with hx | hx
  · rw [max_eq_right hx, max_eq_left (neg_nonneg.mpr hx), abs_of_nonpos hx]; ring
  · rw [max_eq_left hx, max_eq_right (neg_nonpos.mpr hx), abs_of_nonneg hx]; ring

/-- For a conditionally convergent real series `∑ n, a n`, the positive-part series
`∑ n, max (a n) 0` is not summable. -/
theorem IsConditionallyConvergent.not_summable_posPart {a : ℕ → ℝ}
    (ha : IsConditionallyConvergent a) : ¬ Summable (fun n ↦ max (a n) 0) := by
  intro hpos
  rcases ha.isSeriesConvergent with ⟨l, hl⟩
  have hneg_tendsto : Tendsto (fun N ↦ ∑ k ∈ Finset.range N, max (-a k) 0) atTop
      (𝓝 ((∑' n, max (a n) 0) - l)) := by
    refine (hpos.tendsto_sum_tsum_nat.sub hl).congr fun N ↦ ?_
    rw [← Finset.sum_sub_distrib]
    exact Finset.sum_congr rfl fun k _ ↦ by linarith [max_sub_max_neg (a k)]
  have hneg : Summable (fun n ↦ max (-a n) 0) :=
    ⟨(∑' n, max (a n) 0) - l,
      (hasSum_iff_tendsto_nat_of_nonneg (fun n ↦ le_max_right _ _) _).mpr hneg_tendsto⟩
  have hnorm : Summable (fun n ↦ ‖a n‖) := by simpa only [max_add_max_neg] using hpos.add hneg
  exact ha.not_isAbsolutelyConvergent (isAbsolutelyConvergent_iff_summable_norm.mpr hnorm)

/-- For a conditionally convergent real series `∑ n, a n`, the negative-part series
`∑ n, max (-a n) 0` is not summable. -/
theorem IsConditionallyConvergent.not_summable_negPart {a : ℕ → ℝ}
    (ha : IsConditionallyConvergent a) : ¬ Summable (fun n ↦ max (-a n) 0) := by
  simpa only [Pi.neg_apply, neg_neg] using ha.neg.not_summable_posPart

/-- For a conditionally convergent real series `∑ n, a n`, the partial sums of positive parts
`∑ k ∈ Finset.range N, max (a k) 0` diverge to `+∞`. -/
theorem IsConditionallyConvergent.tendsto_sum_posPart_atTop {a : ℕ → ℝ}
    (ha : IsConditionallyConvergent a) :
    Tendsto (fun N ↦ ∑ k ∈ Finset.range N, max (a k) 0) atTop atTop :=
  (not_summable_iff_tendsto_nat_atTop_of_nonneg (fun n ↦ le_max_right (a n) 0)).mp
    ha.not_summable_posPart

/-- For a conditionally convergent real series `∑ n, a n`, the partial sums of negative parts
`∑ k ∈ Finset.range N, max (-a k) 0` diverge to `+∞`. -/
theorem IsConditionallyConvergent.tendsto_sum_negPart_atTop {a : ℕ → ℝ}
    (ha : IsConditionallyConvergent a) :
    Tendsto (fun N ↦ ∑ k ∈ Finset.range N, max (-a k) 0) atTop atTop :=
  (not_summable_iff_tendsto_nat_atTop_of_nonneg (fun n ↦ le_max_right (-a n) 0)).mp
    ha.not_summable_negPart

/-- Every conditionally convergent real series has infinitely many strictly positive terms
along `atTop`. -/
theorem IsConditionallyConvergent.frequently_pos {a : ℕ → ℝ}
    (ha : IsConditionallyConvergent a) : ∃ᶠ n in atTop, 0 < a n := by
  by_contra hnot
  rw [Filter.not_frequently] at hnot
  rcases Filter.eventually_atTop.mp hnot with ⟨N₀, hle⟩
  apply ha.not_summable_posPart
  refine summable_of_ne_finset_zero (s := Finset.range N₀) fun n hn ↦ ?_
  have hge : N₀ ≤ n := Nat.le_of_not_lt (Finset.mem_range.not.mp hn)
  exact max_eq_right (not_lt.mp (hle n hge))

/-- Every conditionally convergent real series has infinitely many strictly negative terms
along `atTop`. -/
theorem IsConditionallyConvergent.frequently_neg {a : ℕ → ℝ}
    (ha : IsConditionallyConvergent a) : ∃ᶠ n in atTop, a n < 0 := by
  simpa only [Pi.neg_apply, Left.neg_pos_iff] using ha.neg.frequently_pos

/-- For a conditionally convergent real series, the set `{n : ℕ | 0 < a n}` is infinite. -/
theorem IsConditionallyConvergent.infinite_pos {a : ℕ → ℝ}
    (ha : IsConditionallyConvergent a) : {n : ℕ | 0 < a n}.Infinite :=
  Nat.frequently_atTop_iff_infinite.mp ha.frequently_pos

/-- For a conditionally convergent real series, the set `{n : ℕ | a n < 0}` is infinite. -/
theorem IsConditionallyConvergent.infinite_neg {a : ℕ → ℝ}
    (ha : IsConditionallyConvergent a) : {n : ℕ | a n < 0}.Infinite :=
  Nat.frequently_atTop_iff_infinite.mp ha.frequently_neg

end RealParts

/-! ### Unified block-alternating rearrangement machine and Riemann's theorem -/

section RiemannRearrangement

private noncomputable def posIdx (a : ℕ → ℝ) (i : ℕ) : ℕ :=
  Nat.nth (fun n ↦ 0 ≤ a n) i

private noncomputable def negIdx (a : ℕ → ℝ) (j : ℕ) : ℕ :=
  Nat.nth (fun n ↦ a n < 0) j

private lemma infinite_nonneg {a : ℕ → ℝ} (ha : IsConditionallyConvergent a) :
    (Set.ofPred fun n ↦ 0 ≤ a n).Infinite :=
  ha.infinite_pos.mono fun _ hn ↦ Set.mem_ofPred.mpr (le_of_lt (Set.mem_ofPred.mp hn))

private lemma infinite_lt_zero {a : ℕ → ℝ} (ha : IsConditionallyConvergent a) :
    (Set.ofPred fun n ↦ a n < 0).Infinite :=
  ha.infinite_neg

private lemma posIdx_nonneg {a : ℕ → ℝ} (ha : IsConditionallyConvergent a) (i : ℕ) :
    0 ≤ a (posIdx a i) :=
  Nat.nth_mem_of_infinite (infinite_nonneg ha) i

private lemma negIdx_neg {a : ℕ → ℝ} (ha : IsConditionallyConvergent a) (j : ℕ) :
    a (negIdx a j) < 0 :=
  Nat.nth_mem_of_infinite (infinite_lt_zero ha) j

private lemma posIdx_strictMono {a : ℕ → ℝ} (ha : IsConditionallyConvergent a) :
    StrictMono (posIdx a) :=
  Nat.nth_strictMono (infinite_nonneg ha)

private lemma negIdx_strictMono {a : ℕ → ℝ} (ha : IsConditionallyConvergent a) :
    StrictMono (negIdx a) :=
  Nat.nth_strictMono (infinite_lt_zero ha)

private lemma range_posIdx {a : ℕ → ℝ} (ha : IsConditionallyConvergent a) :
    Set.range (posIdx a) = {n : ℕ | 0 ≤ a n} :=
  Nat.range_nth_of_infinite (infinite_nonneg ha)

private lemma range_negIdx {a : ℕ → ℝ} (ha : IsConditionallyConvergent a) :
    Set.range (negIdx a) = {n : ℕ | a n < 0} :=
  Nat.range_nth_of_infinite (infinite_lt_zero ha)

private lemma posIdx_ne_negIdx {a : ℕ → ℝ} (ha : IsConditionallyConvergent a) (i j : ℕ) :
    posIdx a i ≠ negIdx a j := by
  intro h
  have h1 := posIdx_nonneg ha i
  have h2 := negIdx_neg ha j
  rw [h] at h1
  linarith

private lemma tendsto_sum_posIdx_atTop {a : ℕ → ℝ} (ha : IsConditionallyConvergent a) :
    Tendsto (fun M ↦ ∑ i ∈ Finset.range M, a (posIdx a i)) atTop atTop := by
  classical
  refine tendsto_atTop_mono (fun M ↦ ?_) ha.tendsto_sum_posPart_atTop
  have hfilter : ∑ n ∈ Finset.range M, max (a n) 0 =
      ∑ n ∈ (Finset.range M).filter (fun n ↦ 0 ≤ a n), a n := by
    rw [Finset.sum_filter]
    refine Finset.sum_congr rfl fun n _ ↦ ?_
    split_ifs with h
    · exact max_eq_left h
    · exact max_eq_right (le_of_not_ge h)
  rw [hfilter, ← Finset.sum_image (fun _ _ _ _ h ↦ (posIdx_strictMono ha).injective h)]
  refine Finset.sum_le_sum_of_subset_of_nonneg (fun n hn ↦ ?_) (fun n hn _ ↦ ?_)
  · rcases Finset.mem_filter.mp hn with ⟨hnM, hna⟩
    have hn_range : n ∈ Set.range (posIdx a) := by rw [range_posIdx ha]; exact hna
    rcases hn_range with ⟨i, rfl⟩
    refine Finset.mem_image.mpr ⟨i, Finset.mem_range.mpr ?_, rfl⟩
    exact lt_of_le_of_lt ((posIdx_strictMono ha).id_le i) (Finset.mem_range.mp hnM)
  · rcases Finset.mem_image.mp hn with ⟨i, _, rfl⟩
    exact posIdx_nonneg ha i

private lemma tendsto_sum_neg_negIdx_atTop {a : ℕ → ℝ} (ha : IsConditionallyConvergent a) :
    Tendsto (fun M ↦ ∑ j ∈ Finset.range M, -a (negIdx a j)) atTop atTop := by
  classical
  refine tendsto_atTop_mono (fun M ↦ ?_) ha.tendsto_sum_negPart_atTop
  have hfilter : ∑ n ∈ Finset.range M, max (-a n) 0 =
      ∑ n ∈ (Finset.range M).filter (fun n ↦ a n < 0), (-a n) := by
    rw [Finset.sum_filter]
    refine Finset.sum_congr rfl fun n _ ↦ ?_
    split_ifs with h
    · exact max_eq_left (neg_nonneg.mpr (le_of_lt h))
    · exact max_eq_right (neg_nonpos.mpr (not_lt.mp h))
  rw [hfilter,
    ← Finset.sum_image (f := fun n ↦ -a n) (fun _ _ _ _ h ↦ (negIdx_strictMono ha).injective h)]
  refine Finset.sum_le_sum_of_subset_of_nonneg (fun n hn ↦ ?_) (fun n hn _ ↦ ?_)
  · rcases Finset.mem_filter.mp hn with ⟨hnM, hna⟩
    have hn_range : n ∈ Set.range (negIdx a) := by rw [range_negIdx ha]; exact hna
    rcases hn_range with ⟨j, rfl⟩
    refine Finset.mem_image.mpr ⟨j, Finset.mem_range.mpr ?_, rfl⟩
    exact lt_of_le_of_lt ((negIdx_strictMono ha).id_le j) (Finset.mem_range.mp hnM)
  · rcases Finset.mem_image.mp hn with ⟨j, _, rfl⟩
    exact neg_nonneg.mpr (le_of_lt (negIdx_neg ha j))

private structure RearrangeState where
  i : ℕ
  j : ℕ
  m : ℕ
  up : Bool

private noncomputable def rearrangeStep (a α β : ℕ → ℝ) (st : RearrangeState) :
    RearrangeState :=
  let curSum :=
    (∑ u ∈ Finset.range st.i, a (posIdx a u)) + ∑ v ∈ Finset.range st.j, a (negIdx a v)
  if st.up then
    if β st.m < curSum + a (posIdx a st.i) then ⟨st.i + 1, st.j, st.m, false⟩
    else ⟨st.i + 1, st.j, st.m, true⟩
  else
    if curSum + a (negIdx a st.j) < α st.m then ⟨st.i, st.j + 1, st.m + 1, true⟩
    else ⟨st.i, st.j + 1, st.m, false⟩

private noncomputable def rearrangeState (a α β : ℕ → ℝ) : ℕ → RearrangeState
  | 0 => ⟨0, 0, 0, true⟩
  | k + 1 => rearrangeStep a α β (rearrangeState a α β k)

private noncomputable def rearrangeFun (a α β : ℕ → ℝ) (k : ℕ) : ℕ :=
  let st := rearrangeState a α β k
  if st.up then posIdx a st.i else negIdx a st.j

private lemma rearrangeState_step_up_true {a α β : ℕ → ℝ} {k : ℕ}
    (hup : (rearrangeState a α β k).up = true) :
    (rearrangeState a α β (k + 1)).i = (rearrangeState a α β k).i + 1 ∧
      (rearrangeState a α β (k + 1)).j = (rearrangeState a α β k).j ∧
      (rearrangeState a α β (k + 1)).m = (rearrangeState a α β k).m := by
  simp only [rearrangeState, rearrangeStep, hup, ↓reduceIte]
  split_ifs <;> simp

private lemma rearrangeState_step_up_false {a α β : ℕ → ℝ} {k : ℕ}
    (hup : (rearrangeState a α β k).up = false) :
    (rearrangeState a α β (k + 1)).i = (rearrangeState a α β k).i ∧
      (rearrangeState a α β (k + 1)).j = (rearrangeState a α β k).j + 1 ∧
      ((rearrangeState a α β (k + 1)).m = (rearrangeState a α β k).m ∨
        (rearrangeState a α β (k + 1)).m = (rearrangeState a α β k).m + 1) := by
  simp only [rearrangeState, rearrangeStep, hup, Bool.false_eq_true, ↓reduceIte]
  split_ifs <;> simp

private lemma sum_rearrangeFun (a α β : ℕ → ℝ) (N : ℕ) :
    ∑ k ∈ Finset.range N, a (rearrangeFun a α β k) =
      (∑ u ∈ Finset.range (rearrangeState a α β N).i, a (posIdx a u)) +
        ∑ v ∈ Finset.range (rearrangeState a α β N).j, a (negIdx a v) := by
  induction N with
  | zero => simp [rearrangeState]
  | succ N ih =>
    rw [Finset.sum_range_succ, ih]
    cases hup : (rearrangeState a α β N).up
    · rcases rearrangeState_step_up_false hup with ⟨hi, hj, _⟩
      have hf : rearrangeFun a α β N = negIdx a (rearrangeState a α β N).j := by
        simp [rearrangeFun, hup]
      rw [hf, hi, hj, Finset.sum_range_succ]; ring
    · rcases rearrangeState_step_up_true hup with ⟨hi, hj, _⟩
      have hf : rearrangeFun a α β N = posIdx a (rearrangeState a α β N).i := by
        simp [rearrangeFun, hup]
      rw [hf, hi, hj, Finset.sum_range_succ]; ring

private lemma rearrangeState_up_true_succ {a α β : ℕ → ℝ} {k : ℕ}
    (hup : (rearrangeState a α β k).up = true) :
    ((rearrangeState a α β (k + 1)).up = false ↔
      β (rearrangeState a α β k).m < ∑ t ∈ Finset.range (k + 1), a (rearrangeFun a α β t)) := by
  rw [sum_rearrangeFun a α β (k + 1)]
  rcases rearrangeState_step_up_true hup with ⟨hi, hj, _⟩
  rw [hi, hj, Finset.sum_range_succ]
  simp only [rearrangeState, rearrangeStep, hup, ↓reduceIte]
  split_ifs with hlt
  · simp only [true_iff]; linarith
  · simp only [false_iff]; linarith

private lemma rearrangeState_up_false_succ {a α β : ℕ → ℝ} {k : ℕ}
    (hup : (rearrangeState a α β k).up = false) :
    ((rearrangeState a α β (k + 1)).up = true ↔
      ∑ t ∈ Finset.range (k + 1), a (rearrangeFun a α β t) < α (rearrangeState a α β k).m) := by
  rw [sum_rearrangeFun a α β (k + 1)]
  rcases rearrangeState_step_up_false hup with ⟨hi, hj, _⟩
  rw [hi, hj, Finset.sum_range_succ]
  simp only [rearrangeState, rearrangeStep, hup, Bool.false_eq_true, ↓reduceIte]
  split_ifs with hlt
  · simp only [true_iff]; linarith
  · simp only [false_iff]; linarith

private lemma rearrangeState_m_succ_of_flip {a α β : ℕ → ℝ} {k : ℕ}
    (hup : (rearrangeState a α β k).up = false)
    (hnext : (rearrangeState a α β (k + 1)).up = true) :
    (rearrangeState a α β (k + 1)).m = (rearrangeState a α β k).m + 1 := by
  simp only [rearrangeState, rearrangeStep, hup, Bool.false_eq_true, ↓reduceIte] at hnext ⊢
  split_ifs at hnext ⊢; simp_all

private lemma rearrangeState_m_succ_of_stay_false {a α β : ℕ → ℝ} {k : ℕ}
    (hup : (rearrangeState a α β k).up = false)
    (hnext : (rearrangeState a α β (k + 1)).up = false) :
    (rearrangeState a α β (k + 1)).m = (rearrangeState a α β k).m := by
  simp only [rearrangeState, rearrangeStep, hup, Bool.false_eq_true, ↓reduceIte] at hnext ⊢
  split_ifs at hnext ⊢; simp_all

private lemma rearrangeState_i_mono (a α β : ℕ → ℝ) :
    Monotone (fun k ↦ (rearrangeState a α β k).i) :=
  monotone_nat_of_le_succ fun k ↦ by
    cases hup : (rearrangeState a α β k).up
    · rw [(rearrangeState_step_up_false hup).1]
    · rw [(rearrangeState_step_up_true hup).1]; omega

private lemma rearrangeState_j_mono (a α β : ℕ → ℝ) :
    Monotone (fun k ↦ (rearrangeState a α β k).j) :=
  monotone_nat_of_le_succ fun k ↦ by
    cases hup : (rearrangeState a α β k).up
    · rw [(rearrangeState_step_up_false hup).2.1]; omega
    · rw [(rearrangeState_step_up_true hup).2.1]

private lemma rearrangeFun_injective {a : ℕ → ℝ} (ha : IsConditionallyConvergent a)
    (α β : ℕ → ℝ) : Function.Injective (rearrangeFun a α β) := by
  have hlt_ne : ∀ {k₁ k₂ : ℕ}, k₁ < k₂ → rearrangeFun a α β k₁ ≠ rearrangeFun a α β k₂ := by
    intro k₁ k₂ hk
    cases hup1 : (rearrangeState a α β k₁).up
    · have hj : (rearrangeState a α β k₁).j < (rearrangeState a α β k₂).j := by
        calc (rearrangeState a α β k₁).j
            < (rearrangeState a α β (k₁ + 1)).j := by
              rw [(rearrangeState_step_up_false hup1).2.1]; omega
          _ ≤ (rearrangeState a α β k₂).j := rearrangeState_j_mono a α β hk
      cases hup2 : (rearrangeState a α β k₂).up
      · simp only [rearrangeFun, hup1, hup2, Bool.false_eq_true, ↓reduceIte]
        exact (negIdx_strictMono ha).injective.ne hj.ne
      · simp only [rearrangeFun, hup1, hup2, Bool.false_eq_true, ↓reduceIte]
        exact (posIdx_ne_negIdx ha _ _).symm
    · have hi : (rearrangeState a α β k₁).i < (rearrangeState a α β k₂).i := by
        calc (rearrangeState a α β k₁).i
            < (rearrangeState a α β (k₁ + 1)).i := by
              rw [(rearrangeState_step_up_true hup1).1]; omega
          _ ≤ (rearrangeState a α β k₂).i := rearrangeState_i_mono a α β hk
      cases hup2 : (rearrangeState a α β k₂).up
      · simp only [rearrangeFun, hup1, hup2, Bool.false_eq_true, ↓reduceIte]
        exact posIdx_ne_negIdx ha _ _
      · simp only [rearrangeFun, hup1, hup2, ↓reduceIte]
        exact (posIdx_strictMono ha).injective.ne hi.ne
  intro k₁ k₂ heq
  rcases lt_trichotomy k₁ k₂ with h | rfl | h
  · exact absurd heq (hlt_ne h)
  · rfl
  · exact absurd heq.symm (hlt_ne h)

private lemma exists_up_false {a : ℕ → ℝ} (ha : IsConditionallyConvergent a)
    (α β : ℕ → ℝ) (K : ℕ) : ∃ k ≥ K, (rearrangeState a α β k).up = false := by
  by_contra! htrue
  have htrue' : ∀ k ≥ K, (rearrangeState a α β k).up = true := fun k hk ↦
    Bool.eq_true_of_not_eq_false (htrue k hk)
  have hiter : ∀ d : ℕ,
      (rearrangeState a α β (K + d)).i = (rearrangeState a α β K).i + d ∧
        (rearrangeState a α β (K + d)).j = (rearrangeState a α β K).j ∧
        (rearrangeState a α β (K + d)).m = (rearrangeState a α β K).m := by
    intro d
    induction d with
    | zero => simp
    | succ d ih =>
      rw [← Nat.add_assoc]
      rcases rearrangeState_step_up_true (htrue' (K + d) (by omega)) with ⟨hi, hj, hm⟩
      exact ⟨by omega, by omega, by omega⟩
  have hdiv := (tendsto_atTop.mp (tendsto_sum_posIdx_atTop ha))
    (β (rearrangeState a α β K).m -
      (∑ v ∈ Finset.range (rearrangeState a α β K).j, a (negIdx a v)) + 1)
  rcases Filter.eventually_atTop.mp hdiv with ⟨M₀, hM₀⟩
  let d := max M₀ ((rearrangeState a α β K).i + 1) - (rearrangeState a α β K).i - 1
  have hd_eq : (rearrangeState a α β K).i + (d + 1) =
      max M₀ ((rearrangeState a α β K).i + 1) := by omega
  have hstay : (rearrangeState a α β (K + d + 1)).up = true := htrue' (K + d + 1) (by omega)
  have hnot_lt : ¬ (β (rearrangeState a α β (K + d)).m <
      ∑ t ∈ Finset.range (K + d + 1), a (rearrangeFun a α β t)) := by
    rw [← rearrangeState_up_true_succ (htrue' (K + d) (by omega)), hstay]; decide
  rcases hiter (d + 1) with ⟨hi1, hj1, _⟩
  rcases hiter d with ⟨_, _, hm0⟩
  rw [hm0, show K + d + 1 = K + (d + 1) by omega, sum_rearrangeFun, hi1, hj1, hd_eq] at hnot_lt
  have hbig := hM₀ (max M₀ ((rearrangeState a α β K).i + 1)) (le_max_left _ _)
  linarith

private lemma exists_up_true {a : ℕ → ℝ} (ha : IsConditionallyConvergent a)
    (α β : ℕ → ℝ) (K : ℕ) : ∃ k ≥ K, (rearrangeState a α β k).up = true := by
  by_contra! hfalse
  have hfalse' : ∀ k ≥ K, (rearrangeState a α β k).up = false := fun k hk ↦
    Bool.eq_false_iff.mpr (hfalse k hk)
  have hiter : ∀ d : ℕ,
      (rearrangeState a α β (K + d)).i = (rearrangeState a α β K).i ∧
        (rearrangeState a α β (K + d)).j = (rearrangeState a α β K).j + d ∧
        (rearrangeState a α β (K + d)).m = (rearrangeState a α β K).m := by
    intro d
    induction d with
    | zero => simp
    | succ d ih =>
      rw [← Nat.add_assoc]
      have hcur := hfalse' (K + d) (by omega)
      have hnxt := hfalse' (K + d + 1) (by omega)
      rcases rearrangeState_step_up_false hcur with ⟨hi, hj, _⟩
      have hm := rearrangeState_m_succ_of_stay_false hcur hnxt
      exact ⟨by omega, by omega, by omega⟩
  have hdiv := (tendsto_atTop.mp (tendsto_sum_neg_negIdx_atTop ha))
    ((∑ u ∈ Finset.range (rearrangeState a α β K).i, a (posIdx a u)) -
      α (rearrangeState a α β K).m + 1)
  rcases Filter.eventually_atTop.mp hdiv with ⟨M₀, hM₀⟩
  let d := max M₀ ((rearrangeState a α β K).j + 1) - (rearrangeState a α β K).j - 1
  have hd_eq : (rearrangeState a α β K).j + (d + 1) =
      max M₀ ((rearrangeState a α β K).j + 1) := by omega
  have hstay : (rearrangeState a α β (K + d + 1)).up = false := hfalse' (K + d + 1) (by omega)
  have hnot_lt : ¬ (∑ t ∈ Finset.range (K + d + 1), a (rearrangeFun a α β t) <
      α (rearrangeState a α β (K + d)).m) := by
    rw [← rearrangeState_up_false_succ (hfalse' (K + d) (by omega)), hstay]; decide
  rcases hiter (d + 1) with ⟨hi1, hj1, _⟩
  rcases hiter d with ⟨_, _, hm0⟩
  rw [hm0, show K + d + 1 = K + (d + 1) by omega, sum_rearrangeFun, hi1, hj1, hd_eq] at hnot_lt
  have hbig := hM₀ (max M₀ ((rearrangeState a α β K).j + 1)) (le_max_left _ _)
  rw [Finset.sum_neg_distrib] at hbig
  linarith

private lemma exists_bool_flip {g : ℕ → Bool} {b : Bool} {k₁ k₂ : ℕ}
    (hk : k₁ ≤ k₂) (h1 : g k₁ = b) (h2 : g k₂ = !b) :
    ∃ k, k₁ ≤ k ∧ k < k₂ ∧ g k = b ∧ g (k + 1) = !b := by
  obtain ⟨d, rfl⟩ := Nat.exists_eq_add_of_le hk
  clear hk
  induction d with
  | zero => rw [Nat.add_zero, h1] at h2; cases b <;> simp at h2
  | succ d ih =>
    cases hmid : g (k₁ + d) with
    | false =>
      cases b with
      | false => exact ⟨k₁ + d, by omega, by omega, hmid, h2⟩
      | true => rcases ih hmid with ⟨k, hk1, _, hb1, hb2⟩; exact ⟨k, hk1, by omega, hb1, hb2⟩
    | true =>
      cases b with
      | false => rcases ih hmid with ⟨k, hk1, _, hb1, hb2⟩; exact ⟨k, hk1, by omega, hb1, hb2⟩
      | true => exact ⟨k₁ + d, by omega, by omega, hmid, h2⟩

private lemma exists_flip_true_false {a : ℕ → ℝ} (ha : IsConditionallyConvergent a)
    (α β : ℕ → ℝ) (K : ℕ) :
    ∃ k ≥ K, (rearrangeState a α β k).up = true ∧
      (rearrangeState a α β (k + 1)).up = false := by
  rcases exists_up_true ha α β K with ⟨k₁, hk₁, h1⟩
  rcases exists_up_false ha α β k₁ with ⟨k₂, hk₂, h2⟩
  rcases exists_bool_flip (g := fun k ↦ (rearrangeState a α β k).up) (b := true) hk₂ h1 h2 with
    ⟨k, hk1, _, hb1, hb2⟩
  exact ⟨k, le_trans hk₁ hk1, hb1, hb2⟩

private lemma exists_flip_false_true {a : ℕ → ℝ} (ha : IsConditionallyConvergent a)
    (α β : ℕ → ℝ) (K : ℕ) :
    ∃ k ≥ K, (rearrangeState a α β k).up = false ∧
      (rearrangeState a α β (k + 1)).up = true := by
  rcases exists_up_false ha α β K with ⟨k₁, hk₁, h1⟩
  rcases exists_up_true ha α β k₁ with ⟨k₂, hk₂, h2⟩
  rcases exists_bool_flip (g := fun k ↦ (rearrangeState a α β k).up) (b := false) hk₂ h1 h2 with
    ⟨k, hk1, _, hb1, hb2⟩
  exact ⟨k, le_trans hk₁ hk1, hb1, hb2⟩

private lemma exists_unit_step_hit {u : ℕ → ℕ} (hu0 : u 0 = 0)
    (hstep : ∀ k, u (k + 1) = u k ∨ u (k + 1) = u k + 1)
    (hfreq : ∀ K, ∃ k ≥ K, u (k + 1) = u k + 1) :
    (∀ n, ∃ k, u k = n ∧ u (k + 1) = n + 1) ∧ Tendsto u atTop atTop := by
  have hmono : Monotone u := monotone_nat_of_le_succ fun k ↦ by
    rcases hstep k with h | h <;> omega
  have hunb : ∀ n, ∃ K, n ≤ u K := by
    intro n
    induction n with
    | zero => exact ⟨0, Nat.zero_le _⟩
    | succ n ih =>
      rcases ih with ⟨K, hK⟩
      rcases hfreq K with ⟨k, hkK, hinc⟩
      exact ⟨k + 1, by have := hmono hkK; omega⟩
  refine ⟨fun n ↦ ?_, tendsto_atTop_atTop.mpr fun n ↦ ?_⟩
  · rcases hunb (n + 1) with ⟨K, hK⟩
    have haux : ∀ M, n + 1 ≤ u M → ∃ k < M, u k = n ∧ u (k + 1) = n + 1 := by
      intro M
      induction M with
      | zero => intro h0; rw [hu0] at h0; omega
      | succ M ih =>
        intro hM1
        by_cases hM : n + 1 ≤ u M
        · rcases ih hM with ⟨k, hkM, h1, h2⟩
          exact ⟨k, by omega, h1, h2⟩
        · rcases hstep M with h | h <;> refine ⟨M, by omega, by omega, by omega⟩
    rcases haux K hK with ⟨k, _, h1, h2⟩
    exact ⟨k, h1, h2⟩
  · rcases hunb n with ⟨K, hK⟩
    exact ⟨K, fun k hk ↦ le_trans hK (hmono hk)⟩

private lemma rearrangeFun_bijective {a : ℕ → ℝ} (ha : IsConditionallyConvergent a)
    (α β : ℕ → ℝ) : Function.Bijective (rearrangeFun a α β) := by
  refine ⟨rearrangeFun_injective ha α β, fun n ↦ ?_⟩
  by_cases hna : 0 ≤ a n
  · have hn_mem : n ∈ Set.range (posIdx a) := by rw [range_posIdx ha]; exact hna
    rcases hn_mem with ⟨I, rfl⟩
    have hi_hit := (exists_unit_step_hit (u := fun k ↦ (rearrangeState a α β k).i) rfl
      (fun k ↦ by
        cases hup : (rearrangeState a α β k).up
        · exact Or.inl (rearrangeState_step_up_false hup).1
        · exact Or.inr (rearrangeState_step_up_true hup).1)
      (fun K ↦ by
        rcases exists_up_true ha α β K with ⟨k, hk, hup⟩
        exact ⟨k, hk, (rearrangeState_step_up_true hup).1⟩)).1 I
    rcases hi_hit with ⟨k, hki, hki1⟩
    have hup : (rearrangeState a α β k).up = true := by
      cases h : (rearrangeState a α β k).up
      · have := (rearrangeState_step_up_false h).1; omega
      · rfl
    exact ⟨k, by simp [rearrangeFun, hup, hki]⟩
  · have hlt : a n < 0 := lt_of_not_ge hna
    have hn_mem : n ∈ Set.range (negIdx a) := by rw [range_negIdx ha]; exact hlt
    rcases hn_mem with ⟨J, rfl⟩
    have hj_hit := (exists_unit_step_hit (u := fun k ↦ (rearrangeState a α β k).j) rfl
      (fun k ↦ by
        cases hup : (rearrangeState a α β k).up
        · exact Or.inr (rearrangeState_step_up_false hup).2.1
        · exact Or.inl (rearrangeState_step_up_true hup).2.1)
      (fun K ↦ by
        rcases exists_up_false ha α β K with ⟨k, hk, hup⟩
        exact ⟨k, hk, (rearrangeState_step_up_false hup).2.1⟩)).1 J
    rcases hj_hit with ⟨k, hkj, hkj1⟩
    have hup : (rearrangeState a α β k).up = false := by
      cases h : (rearrangeState a α β k).up
      · rfl
      · have := (rearrangeState_step_up_true h).2.1; omega
    exact ⟨k, by simp [rearrangeFun, hup, hkj]⟩

private noncomputable def rearrangePerm {a : ℕ → ℝ} (ha : IsConditionallyConvergent a)
    (α β : ℕ → ℝ) : Equiv.Perm ℕ :=
  Equiv.ofBijective (rearrangeFun a α β) (rearrangeFun_bijective ha α β)

@[simp]
private lemma rearrangePerm_apply {a : ℕ → ℝ} (ha : IsConditionallyConvergent a)
    (α β : ℕ → ℝ) (k : ℕ) :
    rearrangePerm ha α β k = rearrangeFun a α β k :=
  rfl

private lemma tendsto_comp_perm_zero {a : ℕ → ℝ} (ha : IsConditionallyConvergent a)
    (σ : Equiv.Perm ℕ) : Tendsto (fun k ↦ a (σ k)) atTop (𝓝 0) :=
  ha.tendsto_zero.comp (Nat.cofinite_eq_atTop ▸ σ.injective.tendsto_cofinite)

private lemma rearrangeState_tendsto_m_atTop {a : ℕ → ℝ} (ha : IsConditionallyConvergent a)
    (α β : ℕ → ℝ) : Tendsto (fun k ↦ (rearrangeState a α β k).m) atTop atTop :=
  (exists_unit_step_hit (u := fun k ↦ (rearrangeState a α β k).m) rfl
    (fun k ↦ by
      cases hup : (rearrangeState a α β k).up
      · exact (rearrangeState_step_up_false hup).2.2
      · exact Or.inl (rearrangeState_step_up_true hup).2.2)
    (fun K ↦ by
      rcases exists_flip_false_true ha α β K with ⟨k, hk, h1, h2⟩
      exact ⟨k, hk, rearrangeState_m_succ_of_flip h1 h2⟩)).2

private lemma alpha_le_sum_of_up_false {a α β : ℕ → ℝ} (hαβ : ∀ m, α m ≤ β m) :
    ∀ k : ℕ, (rearrangeState a α β k).up = false →
      α (rearrangeState a α β k).m ≤ ∑ t ∈ Finset.range k, a (rearrangeFun a α β t)
  | 0, h0 => by simp [rearrangeState] at h0
  | k + 1, hk1 => by
    cases hup : (rearrangeState a α β k).up
    · have hm := rearrangeState_m_succ_of_stay_false hup hk1
      have hnot_lt : ¬ (∑ t ∈ Finset.range (k + 1), a (rearrangeFun a α β t) <
          α (rearrangeState a α β k).m) := by
        rw [← rearrangeState_up_false_succ hup, hk1]; decide
      rw [hm]; linarith
    · rcases rearrangeState_step_up_true hup with ⟨_, _, hm⟩
      have hgt : β (rearrangeState a α β k).m <
          ∑ t ∈ Finset.range (k + 1), a (rearrangeFun a α β t) :=
        (rearrangeState_up_true_succ hup).mp hk1
      rw [hm]; exact le_trans (hαβ _) (le_of_lt hgt)

/-- **Riemann series rearrangement theorem (arbitrary finite real limit).** For any conditionally
convergent real series `∑ n, a n` and any target `r : ℝ`, there exists a bijection
`σ : Equiv.Perm ℕ` such that the rearranged partial sums `∑ k ∈ Finset.range N, a (σ k)` converge
to `r`. -/
theorem IsConditionallyConvergent.exists_perm_tendsto_sum_range {a : ℕ → ℝ}
    (ha : IsConditionallyConvergent a) (r : ℝ) :
    ∃ σ : Equiv.Perm ℕ, Tendsto (fun N ↦ ∑ k ∈ Finset.range N, a (σ k)) atTop (𝓝 r) := by
  let α : ℕ → ℝ := fun _ ↦ r
  let β : ℕ → ℝ := fun _ ↦ r
  refine ⟨rearrangePerm ha α β, ?_⟩
  simp only [rearrangePerm_apply]
  refine Metric.tendsto_atTop.mpr fun ε hε ↦ ?_
  let S : ℕ → ℝ := fun N ↦ ∑ k ∈ Finset.range N, a (rearrangeFun a α β k)
  rcases exists_flip_true_false ha α β 0 with ⟨K₀, _, hK₀_true, hK₀_false⟩
  have hinv : ∀ k ≥ K₀ + 1,
      ((rearrangeState a α β k).up = true → S k ≤ r) ∧
        ((rearrangeState a α β k).up = false → r ≤ S k) := by
    refine Nat.le_induction ?_ fun n _ _ ↦ ?_
    · refine ⟨fun h ↦ by rw [hK₀_false] at h; simp at h, fun _ ↦ ?_⟩
      exact le_of_lt ((rearrangeState_up_true_succ hK₀_true).mp hK₀_false)
    · cases hup : (rearrangeState a α β n).up
      · cases hnext : (rearrangeState a α β (n + 1)).up
        · refine ⟨fun h ↦ by simp at h, fun _ ↦ ?_⟩
          have hnot_lt : ¬ (S (n + 1) < r) := by
            rw [← rearrangeState_up_false_succ hup, hnext]; decide
          linarith
        · refine ⟨fun _ ↦ ?_, fun h ↦ by simp at h⟩
          exact le_of_lt ((rearrangeState_up_false_succ hup).mp hnext)
      · cases hnext : (rearrangeState a α β (n + 1)).up
        · refine ⟨fun h ↦ by simp at h, fun _ ↦ ?_⟩
          exact le_of_lt ((rearrangeState_up_true_succ hup).mp hnext)
        · refine ⟨fun _ ↦ ?_, fun h ↦ by simp at h⟩
          have hnot_gt : ¬ (r < S (n + 1)) := by
            rw [← rearrangeState_up_true_succ hup, hnext]; decide
          linarith
  have hterm0 := Metric.tendsto_atTop.mp (tendsto_comp_perm_zero ha (rearrangePerm ha α β)) ε hε
  simp only [rearrangePerm_apply, dist_zero_right, Real.norm_eq_abs] at hterm0
  rcases hterm0 with ⟨K₁, hK₁⟩
  rcases exists_flip_true_false ha α β (max (K₀ + 1) K₁) with ⟨K₂, hK₂, h2_true, h2_false⟩
  refine ⟨K₂ + 1, ?_⟩
  refine Nat.le_induction ?_ fun n hn ih ↦ ?_
  · change dist (S (K₂ + 1)) r < ε
    rw [Real.dist_eq, abs_lt]
    have hle : S K₂ ≤ r := (hinv K₂ (le_trans (le_max_left _ _) hK₂)).1 h2_true
    have hgt : r < S (K₂ + 1) := (rearrangeState_up_true_succ h2_true).mp h2_false
    have hstep_eq : S (K₂ + 1) = S K₂ + a (rearrangeFun a α β K₂) := Finset.sum_range_succ _ K₂
    have habs : |a (rearrangeFun a α β K₂)| < ε := hK₁ K₂ (le_trans (le_max_right _ _) hK₂)
    rw [abs_lt] at habs
    exact ⟨by linarith, by linarith⟩
  · change dist (S n) r < ε at ih
    change dist (S (n + 1)) r < ε
    rw [Real.dist_eq, abs_lt] at ih ⊢
    have hn_K0 : K₀ + 1 ≤ n := by have := le_trans (le_max_left _ _) hK₂; omega
    have hn_K1 : K₁ ≤ n := by have := le_trans (le_max_right _ _) hK₂; omega
    have hstep_eq : S (n + 1) = S n + a (rearrangeFun a α β n) := Finset.sum_range_succ _ n
    have habs : |a (rearrangeFun a α β n)| < ε := hK₁ n hn_K1
    rw [abs_lt] at habs
    cases hup : (rearrangeState a α β n).up
    · have hge : r ≤ S n := (hinv n hn_K0).2 hup
      have hneg : a (rearrangeFun a α β n) < 0 := by
        simp only [rearrangeFun, hup, Bool.false_eq_true, ↓reduceIte]; exact negIdx_neg ha _
      exact ⟨by linarith, by linarith⟩
    · have hle : S n ≤ r := (hinv n hn_K0).1 hup
      have hnonneg : 0 ≤ a (rearrangeFun a α β n) := by
        simp only [rearrangeFun, hup, ↓reduceIte]; exact posIdx_nonneg ha _
      exact ⟨by linarith, by linarith⟩

/-- **Riemann series rearrangement theorem (divergence to `+∞`).** For any conditionally
convergent real series `∑ n, a n`, there exists a bijection `σ : Equiv.Perm ℕ` such that the
rearranged partial sums `∑ k ∈ Finset.range N, a (σ k)` diverge to `+∞`. -/
theorem IsConditionallyConvergent.exists_perm_tendsto_atTop {a : ℕ → ℝ}
    (ha : IsConditionallyConvergent a) :
    ∃ σ : Equiv.Perm ℕ, Tendsto (fun N ↦ ∑ k ∈ Finset.range N, a (σ k)) atTop atTop := by
  let α : ℕ → ℝ := fun m ↦ (m : ℝ)
  let β : ℕ → ℝ := fun m ↦ (m : ℝ) + 1
  refine ⟨rearrangePerm ha α β, ?_⟩
  simp only [rearrangePerm_apply]
  let S : ℕ → ℝ := fun N ↦ ∑ k ∈ Finset.range N, a (rearrangeFun a α β k)
  have hαβ : ∀ m, α m ≤ β m := fun m ↦ by dsimp [α, β]; linarith
  have hterm0 := Metric.tendsto_atTop.mp (tendsto_comp_perm_zero ha (rearrangePerm ha α β)) 1
    zero_lt_one
  simp only [rearrangePerm_apply, dist_zero_right, Real.norm_eq_abs] at hterm0
  rcases hterm0 with ⟨K₁, hK₁⟩
  rcases exists_up_false ha α β K₁ with ⟨K₂, hK₂, hK₂_false⟩
  have hlow : ∀ k ≥ K₂, ((rearrangeState a α β k).m : ℝ) - 2 ≤ S k := by
    refine Nat.le_induction ?_ fun n hn ih ↦ ?_
    · have hge := alpha_le_sum_of_up_false hαβ K₂ hK₂_false
      dsimp [α] at hge; linarith
    · have hstep_eq : S (n + 1) = S n + a (rearrangeFun a α β n) := Finset.sum_range_succ _ n
      have habs : |a (rearrangeFun a α β n)| < 1 := hK₁ n (le_trans hK₂ hn)
      rw [abs_lt] at habs
      cases hup : (rearrangeState a α β n).up
      · have hge : ((rearrangeState a α β n).m : ℝ) ≤ S n :=
          alpha_le_sum_of_up_false hαβ n hup
        rcases (rearrangeState_step_up_false hup).2.2 with hm | hm
        · rw [hm, hstep_eq]; linarith
        · rw [hm, Nat.cast_add, Nat.cast_one, hstep_eq]; linarith
      · rcases rearrangeState_step_up_true hup with ⟨_, _, hm⟩
        have hnonneg : 0 ≤ a (rearrangeFun a α β n) := by
          simp only [rearrangeFun, hup, ↓reduceIte]; exact posIdx_nonneg ha _
        rw [hm, hstep_eq]; linarith
  have hm_top : Tendsto (fun k ↦ ((rearrangeState a α β k).m : ℝ) - 2) atTop atTop :=
    (tendsto_natCast_atTop_atTop.comp (rearrangeState_tendsto_m_atTop ha α β)).atTop_add
      tendsto_const_nhds
  exact tendsto_atTop_mono' atTop (Filter.eventually_atTop.mpr ⟨K₂, hlow⟩) hm_top

/-- **Riemann series rearrangement theorem (divergence to `-∞`).** For any conditionally
convergent real series `∑ n, a n`, there exists a bijection `σ : Equiv.Perm ℕ` such that the
rearranged partial sums `∑ k ∈ Finset.range N, a (σ k)` diverge to `-∞`. -/
theorem IsConditionallyConvergent.exists_perm_tendsto_atBot {a : ℕ → ℝ}
    (ha : IsConditionallyConvergent a) :
    ∃ σ : Equiv.Perm ℕ, Tendsto (fun N ↦ ∑ k ∈ Finset.range N, a (σ k)) atTop atBot := by
  rcases ha.neg.exists_perm_tendsto_atTop with ⟨σ, hσ⟩
  refine ⟨σ, ?_⟩
  have hneg := tendsto_neg_atTop_atBot.comp hσ
  simpa only [Function.comp_def, Pi.neg_apply, Finset.sum_neg_distrib, neg_neg] using hneg

/-- **Riemann series rearrangement theorem (oscillatory divergence).** For any conditionally
convergent real series `∑ n, a n`, there exists a bijection `σ : Equiv.Perm ℕ` such that the
rearranged partial sums `∑ k ∈ Finset.range N, a (σ k)` neither converge to any real number nor
diverge to `+∞` or `-∞`. -/
theorem IsConditionallyConvergent.exists_perm_not_tendsto {a : ℕ → ℝ}
    (ha : IsConditionallyConvergent a) :
    ∃ σ : Equiv.Perm ℕ,
      (∀ r : ℝ, ¬ Tendsto (fun N ↦ ∑ k ∈ Finset.range N, a (σ k)) atTop (𝓝 r)) ∧
        ¬ Tendsto (fun N ↦ ∑ k ∈ Finset.range N, a (σ k)) atTop atTop ∧
        ¬ Tendsto (fun N ↦ ∑ k ∈ Finset.range N, a (σ k)) atTop atBot := by
  let α : ℕ → ℝ := fun _ ↦ -1
  let β : ℕ → ℝ := fun _ ↦ 1
  refine ⟨rearrangePerm ha α β, ?_⟩
  simp only [rearrangePerm_apply]
  refine ⟨?_, ?_, ?_⟩
  · intro r hr
    by_cases hr0 : 0 ≤ r
    · have hev : ∀ᶠ N in atTop, -1 < ∑ k ∈ Finset.range N, a (rearrangeFun a α β k) :=
        hr.eventually (isOpen_Ioi.mem_nhds (Set.mem_Ioi.mpr (by linarith)))
      rcases Filter.eventually_atTop.mp hev with ⟨K, hK⟩
      rcases exists_flip_false_true ha α β K with ⟨k, hk, h1, h2⟩
      have hlt : ∑ t ∈ Finset.range (k + 1), a (rearrangeFun a α β t) < -1 :=
        (rearrangeState_up_false_succ h1).mp h2
      have hgt := hK (k + 1) (by omega)
      linarith
    · have hev : ∀ᶠ N in atTop, ∑ k ∈ Finset.range N, a (rearrangeFun a α β k) < 1 :=
        hr.eventually (isOpen_Iio.mem_nhds (Set.mem_Iio.mpr (by linarith)))
      rcases Filter.eventually_atTop.mp hev with ⟨K, hK⟩
      rcases exists_flip_true_false ha α β K with ⟨k, hk, h1, h2⟩
      have hgt : 1 < ∑ t ∈ Finset.range (k + 1), a (rearrangeFun a α β t) :=
        (rearrangeState_up_true_succ h1).mp h2
      have hlt := hK (k + 1) (by omega)
      linarith
  · intro htop
    rcases Filter.eventually_atTop.mp (tendsto_atTop.mp htop 0) with ⟨K, hK⟩
    rcases exists_flip_false_true ha α β K with ⟨k, hk, h1, h2⟩
    have hlt : ∑ t ∈ Finset.range (k + 1), a (rearrangeFun a α β t) < -1 :=
      (rearrangeState_up_false_succ h1).mp h2
    have hge := hK (k + 1) (by omega)
    linarith
  · intro hbot
    rcases Filter.eventually_atTop.mp (tendsto_atBot.mp hbot 0) with ⟨K, hK⟩
    rcases exists_flip_true_false ha α β K with ⟨k, hk, h1, h2⟩
    have hgt : 1 < ∑ t ∈ Finset.range (k + 1), a (rearrangeFun a α β t) :=
      (rearrangeState_up_true_succ h1).mp h2
    have hle := hK (k + 1) (by omega)
    linarith

/-- **Complete four-regime Riemann series rearrangement theorem.** Every conditionally convergent
real series admits permutations converging to any prescribed `r : ℝ`, diverging to `+∞`, diverging
to `-∞`, and oscillating without limit in `ℝ` or `±∞`. -/
theorem IsConditionallyConvergent.riemann_rearrangement {a : ℕ → ℝ}
    (ha : IsConditionallyConvergent a) :
    (∀ r : ℝ, ∃ σ : Equiv.Perm ℕ,
      Tendsto (fun N ↦ ∑ k ∈ Finset.range N, a (σ k)) atTop (𝓝 r)) ∧
      (∃ σ : Equiv.Perm ℕ, Tendsto (fun N ↦ ∑ k ∈ Finset.range N, a (σ k)) atTop atTop) ∧
      (∃ σ : Equiv.Perm ℕ, Tendsto (fun N ↦ ∑ k ∈ Finset.range N, a (σ k)) atTop atBot) ∧
      (∃ σ : Equiv.Perm ℕ,
        (∀ r : ℝ, ¬ Tendsto (fun N ↦ ∑ k ∈ Finset.range N, a (σ k)) atTop (𝓝 r)) ∧
          ¬ Tendsto (fun N ↦ ∑ k ∈ Finset.range N, a (σ k)) atTop atTop ∧
          ¬ Tendsto (fun N ↦ ∑ k ∈ Finset.range N, a (σ k)) atTop atBot) :=
  ⟨ha.exists_perm_tendsto_sum_range, ha.exists_perm_tendsto_atTop,
    ha.exists_perm_tendsto_atBot, ha.exists_perm_not_tendsto⟩

end RiemannRearrangement

/-! ### `1`-indexed (`ℕ+`) rearrangement bridge and alternating harmonic witness -/

section PNatAndWitness

private def liftPermPNat (τ : Equiv.Perm ℕ) : Equiv.Perm ℕ+ :=
  Equiv.pnatEquivNat.trans (τ.trans Equiv.pnatEquivNat.symm)

@[simp]
private lemma liftPermPNat_succPNat (τ : Equiv.Perm ℕ) (k : ℕ) :
    liftPermPNat τ ⟨k + 1, Nat.succ_pos k⟩ = ⟨τ k + 1, Nat.succ_pos (τ k)⟩ := by
  change Equiv.pnatEquivNat.symm (τ (Equiv.pnatEquivNat (Equiv.pnatEquivNat.symm k))) =
    Equiv.pnatEquivNat.symm (τ k)
  rw [Equiv.pnatEquivNat.apply_symm_apply]

/-- **`1`-indexed (`ℕ+`) Riemann rearrangement theorem (arbitrary finite real limit).** For any
sequence `b : ℕ+ → ℝ` whose shifted `0`-indexed series `k ↦ b ⟨k + 1, _⟩` is conditionally
convergent and any `r : ℝ`, there exists `σ : Equiv.Perm ℕ+` such that the rearranged `N`-term
partial sums `∑ k ∈ Finset.range N, b (σ ⟨k + 1, _⟩)` converge to `r`. -/
theorem IsConditionallyConvergent.exists_perm_pnat_tendsto {b : ℕ+ → ℝ}
    (hb : IsConditionallyConvergent (fun k : ℕ ↦ b ⟨k + 1, Nat.succ_pos k⟩)) (r : ℝ) :
    ∃ σ : Equiv.Perm ℕ+,
      Tendsto (fun N ↦ ∑ k ∈ Finset.range N, b (σ ⟨k + 1, Nat.succ_pos k⟩)) atTop (𝓝 r) := by
  rcases hb.exists_perm_tendsto_sum_range r with ⟨τ, hτ⟩
  exact ⟨liftPermPNat τ, by simpa only [liftPermPNat_succPNat] using hτ⟩

/-- **`1`-indexed (`ℕ+`) Riemann rearrangement theorem (divergence to `+∞`).** -/
theorem IsConditionallyConvergent.exists_perm_pnat_tendsto_atTop {b : ℕ+ → ℝ}
    (hb : IsConditionallyConvergent (fun k : ℕ ↦ b ⟨k + 1, Nat.succ_pos k⟩)) :
    ∃ σ : Equiv.Perm ℕ+,
      Tendsto (fun N ↦ ∑ k ∈ Finset.range N, b (σ ⟨k + 1, Nat.succ_pos k⟩)) atTop atTop := by
  rcases hb.exists_perm_tendsto_atTop with ⟨τ, hτ⟩
  exact ⟨liftPermPNat τ, by simpa only [liftPermPNat_succPNat] using hτ⟩

/-- **`1`-indexed (`ℕ+`) Riemann rearrangement theorem (divergence to `-∞`).** -/
theorem IsConditionallyConvergent.exists_perm_pnat_tendsto_atBot {b : ℕ+ → ℝ}
    (hb : IsConditionallyConvergent (fun k : ℕ ↦ b ⟨k + 1, Nat.succ_pos k⟩)) :
    ∃ σ : Equiv.Perm ℕ+,
      Tendsto (fun N ↦ ∑ k ∈ Finset.range N, b (σ ⟨k + 1, Nat.succ_pos k⟩)) atTop atBot := by
  rcases hb.exists_perm_tendsto_atBot with ⟨τ, hτ⟩
  exact ⟨liftPermPNat τ, by simpa only [liftPermPNat_succPNat] using hτ⟩

/-- **`1`-indexed (`ℕ+`) Riemann rearrangement theorem (oscillatory divergence).** -/
theorem IsConditionallyConvergent.exists_perm_pnat_not_tendsto {b : ℕ+ → ℝ}
    (hb : IsConditionallyConvergent (fun k : ℕ ↦ b ⟨k + 1, Nat.succ_pos k⟩)) :
    ∃ σ : Equiv.Perm ℕ+,
      (∀ r : ℝ,
        ¬ Tendsto (fun N ↦ ∑ k ∈ Finset.range N, b (σ ⟨k + 1, Nat.succ_pos k⟩)) atTop (𝓝 r)) ∧
        ¬ Tendsto (fun N ↦ ∑ k ∈ Finset.range N, b (σ ⟨k + 1, Nat.succ_pos k⟩)) atTop atTop ∧
        ¬ Tendsto (fun N ↦ ∑ k ∈ Finset.range N, b (σ ⟨k + 1, Nat.succ_pos k⟩)) atTop atBot := by
  rcases hb.exists_perm_not_tendsto with ⟨τ, h1, h2, h3⟩
  refine ⟨liftPermPNat τ, fun r ↦ ?_, ?_, ?_⟩
  · simpa only [liftPermPNat_succPNat] using h1 r
  · simpa only [liftPermPNat_succPNat] using h2
  · simpa only [liftPermPNat_succPNat] using h3

/-- **Complete four-regime `1`-indexed (`ℕ+`) Riemann series rearrangement theorem.** -/
theorem IsConditionallyConvergent.riemann_rearrangement_pnat {b : ℕ+ → ℝ}
    (hb : IsConditionallyConvergent (fun k : ℕ ↦ b ⟨k + 1, Nat.succ_pos k⟩)) :
    (∀ r : ℝ, ∃ σ : Equiv.Perm ℕ+,
      Tendsto (fun N ↦ ∑ k ∈ Finset.range N, b (σ ⟨k + 1, Nat.succ_pos k⟩)) atTop (𝓝 r)) ∧
      (∃ σ : Equiv.Perm ℕ+,
        Tendsto (fun N ↦ ∑ k ∈ Finset.range N, b (σ ⟨k + 1, Nat.succ_pos k⟩)) atTop atTop) ∧
      (∃ σ : Equiv.Perm ℕ+,
        Tendsto (fun N ↦ ∑ k ∈ Finset.range N, b (σ ⟨k + 1, Nat.succ_pos k⟩)) atTop atBot) ∧
      (∃ σ : Equiv.Perm ℕ+,
        (∀ r : ℝ,
          ¬ Tendsto (fun N ↦ ∑ k ∈ Finset.range N, b (σ ⟨k + 1, Nat.succ_pos k⟩)) atTop (𝓝 r)) ∧
          ¬ Tendsto (fun N ↦ ∑ k ∈ Finset.range N, b (σ ⟨k + 1, Nat.succ_pos k⟩)) atTop atTop ∧
          ¬ Tendsto (fun N ↦ ∑ k ∈ Finset.range N, b (σ ⟨k + 1, Nat.succ_pos k⟩)) atTop atBot) :=
  ⟨hb.exists_perm_pnat_tendsto, hb.exists_perm_pnat_tendsto_atTop,
    hb.exists_perm_pnat_tendsto_atBot, hb.exists_perm_pnat_not_tendsto⟩

/-- The alternating harmonic series `n ↦ (-1)^n / (n + 1)` is conditionally convergent: its
ordered partial sums converge by Leibniz's alternating series criterion while its norm series is
the divergent harmonic series. -/
theorem isConditionallyConvergent_alternating_harmonic :
    IsConditionallyConvergent (fun n : ℕ ↦ (-1 : ℝ) ^ n / (n + 1 : ℝ)) := by
  refine ⟨?_, ?_⟩
  · have hant : Antitone (fun n : ℕ ↦ 1 / (n + 1 : ℝ)) := fun m n hmn ↦
      one_div_le_one_div_of_le (by positivity) (by exact_mod_cast Nat.add_le_add_right hmn 1)
    have hzero : Tendsto (fun n : ℕ ↦ 1 / (n + 1 : ℝ)) atTop (𝓝 0) :=
      tendsto_one_div_add_atTop_nhds_zero_nat
    rcases hant.tendsto_alternating_series_of_tendsto_zero hzero with ⟨l, hl⟩
    refine ⟨l, ?_⟩
    simpa only [mul_one_div] using hl
  · rw [isAbsolutelyConvergent_iff_summable_norm]
    intro hsum
    have hharm : Summable (fun n : ℕ ↦ 1 / ((n + 1 : ℕ) : ℝ)) := by
      refine hsum.congr fun n ↦ ?_
      rw [norm_div, norm_pow, norm_neg, norm_one, one_pow, Nat.cast_add, Nat.cast_one,
        Real.norm_of_nonneg (by positivity)]
    exact Real.not_summable_one_div_natCast ((summable_nat_add_iff 1).mp hharm)

/-- Ordinary partial-sum series convergence (`Filter.IsSeriesConvergent`) is strictly weaker than
`Summable` even on `ℝ`, witnessed by the alternating harmonic series. -/
theorem exists_isSeriesConvergent_not_summable :
    ∃ a : ℕ → ℝ, IsSeriesConvergent a ∧ ¬ Summable a :=
  ⟨fun n : ℕ ↦ (-1 : ℝ) ^ n / (n + 1 : ℝ),
    isConditionallyConvergent_alternating_harmonic.isSeriesConvergent,
    mt isAbsolutelyConvergent_iff_summable.mpr
      isConditionallyConvergent_alternating_harmonic.not_isAbsolutelyConvergent⟩

end PNatAndWitness

end Filter
