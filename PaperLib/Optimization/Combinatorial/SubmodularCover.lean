module

public import PaperLib.Optimization.Combinatorial.Submodular
public import Mathlib.Analysis.SpecialFunctions.Log.Basic

import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Analysis.Complex.ExponentialBounds
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Wolsey's Submodular Set Cover and Target-Truncated Greedy Approximation

Foundational theory and logarithmic approximation guarantees for Wolsey's submodular set cover
problem via target truncation:

1. **Target truncation and multi-constraint truncated sums**: `Optimization.truncateSetFn`,
   preservation of monotonicity (`Optimization.monotone_truncateSetFn`), submodularity
   (`Optimization.isSubmodular_truncateSetFn`), and polymatroidity
   (`Optimization.isPolymatroidFn_truncateSetFn`), the monotone submodular difference bound
   `Optimization.sub_le_sum_marginalReturn_of_monotone`, a `Fin 2` counterexample showing
   monotonicity is necessary for truncation to preserve submodularity, and the per-component
   truncated sum `Optimization.sumTruncateSetFn` with polymatroid closure and saturation
   characterizations.
2. **Greedy submodular cover trajectories and constructive algorithm**:
   `Optimization.IsGreedyCoverStep`, prefix sets `Optimization.greedyPrefix`,
   relational trajectories `Optimization.IsGreedyCoverRun` with duplicate-freeness
   (`Optimization.nodup_of_isGreedyCoverRun`), and the constructive greedy cover
   operators `Optimization.greedyCoverList` and `Optimization.greedyCoverSet` with
   completeness (`Optimization.isGreedyCoverRun_greedyCoverList`).
3. **Wolsey's logarithmic approximation theorems**: positivity of step gains, monotonicity of
   price-to-gain ratios (`Optimization.stepRatio_mono_of_isGreedyCoverRun`), Wolsey's logarithmic
   cost bound (`Optimization.wolsey_greedy_cover_cost_le`), maximum-singleton and
   cardinality-scaled corollaries (`Optimization.wolsey_greedy_cover_cost_le_of_le_maxInit`,
   `Optimization.wolsey_greedy_cover_cost_le_card_mul_maxInit`), and concrete `Fin 2` and `Fin 3`
   witnesses (`Optimization.wolsey_fin2_witness`, `Optimization.wolsey_harmonic_fin3_witness`).

## Main declarations

* `Optimization.truncateSetFn`, `Optimization.monotone_truncateSetFn`,
  `Optimization.isSubmodular_truncateSetFn`, `Optimization.isPolymatroidFn_truncateSetFn`,
  `Optimization.sub_le_sum_marginalReturn_of_subset`,
  `Optimization.sub_le_sum_marginalReturn_of_monotone`,
  `Optimization.sumTruncateSetFn`, `Optimization.isPolymatroidFn_sumTruncateSetFn`,
  `Optimization.sumTruncateSetFn_le`, `Optimization.sumTruncateSetFn_eq_iff`.
* `Optimization.IsGreedyCoverStep`, `Optimization.greedyPrefix`,
  `Optimization.nodup_of_isGreedyCoverRun`, `Optimization.IsGreedyCoverRun`,
  `Optimization.greedyCoverList`, `Optimization.greedyCoverSet`,
  `Optimization.isGreedyCoverRun_greedyCoverList`, `Optimization.cover_le_greedyCoverSet`.
* `Optimization.stepRatio_mono_of_isGreedyCoverRun`, `Optimization.wolsey_greedy_cover_cost_le`,
  `Optimization.wolsey_greedy_cover_cost_le_of_le_maxInit`,
  `Optimization.wolsey_greedy_cover_cost_le_card_mul_maxInit`,
  `Optimization.greedyCoverSet_cost_le`, `Optimization.wolsey_fin2_witness`,
  `Optimization.wolsey_harmonic_fin3_witness`.

## References

* Jiguang Yu, Nicholas Brendle, Joel T. Johnson, David Starobinski, *Physics-grounded Mechanism
  Design for Spectrum Sharing between Passive and Active Users*, arXiv:2603.18776 (2026) (source
  licensed under CC BY 4.0).
-/

@[expose] public section

namespace Optimization

/-! ### Target truncation and multi-constraint truncated sums -/

section Truncation

/-- Target-truncated set function `S ↦ min (f S) Γ` capping `f` at threshold `Γ`. -/
def truncateSetFn {E : Type*} (f : Finset E → ℝ) (Γ : ℝ) (S : Finset E) : ℝ :=
  min (f S) Γ

/-- Definitional formula for `truncateSetFn`. -/
theorem truncateSetFn_def {E : Type*} (f : Finset E → ℝ) (Γ : ℝ) (S : Finset E) :
    truncateSetFn f Γ S = min (f S) Γ := rfl

/-- Pointwise evaluation of `truncateSetFn`. -/
@[simp, grind =] theorem truncateSetFn_apply {E : Type*} (f : Finset E → ℝ) (Γ : ℝ)
    (S : Finset E) : truncateSetFn f Γ S = min (f S) Γ := rfl

/-- Every value of `truncateSetFn f Γ` is bounded above by the target `Γ`. -/
theorem truncateSetFn_le {E : Type*} (f : Finset E → ℝ) (Γ : ℝ) (S : Finset E) :
    truncateSetFn f Γ S ≤ Γ := min_le_right _ _

/-- Every value of `truncateSetFn f Γ` is bounded above by `f S`. -/
theorem truncateSetFn_le_self {E : Type*} (f : Finset E → ℝ) (Γ : ℝ) (S : Finset E) :
    truncateSetFn f Γ S ≤ f S := min_le_left _ _

/-- Once `Γ ≤ f S`, the target-truncated set function equals `Γ`. -/
theorem truncateSetFn_eq_of_le {E : Type*} {f : Finset E → ℝ} {Γ : ℝ} {S : Finset E}
    (h : Γ ≤ f S) : truncateSetFn f Γ S = Γ := min_eq_right h

/-- When `f S ≤ Γ`, the target-truncated set function agrees with `f S`. -/
theorem truncateSetFn_eq_self_of_le {E : Type*} {f : Finset E → ℝ} {Γ : ℝ} {S : Finset E}
    (h : f S ≤ Γ) : truncateSetFn f Γ S = f S := min_eq_left h

/-- If `f ∅ = 0` and `0 ≤ Γ`, then `truncateSetFn f Γ ∅ = 0`. -/
theorem truncateSetFn_empty_of_nonneg {E : Type*} {f : Finset E → ℝ} (h0 : f ∅ = 0)
    {Γ : ℝ} (hΓ : 0 ≤ Γ) : truncateSetFn f Γ ∅ = 0 := by
  simp [h0, hΓ]

/-- Target truncation preserves monotonicity of set functions. -/
theorem monotone_truncateSetFn {E : Type*} {f : Finset E → ℝ} (hf : Monotone f)
    (Γ : ℝ) : Monotone (truncateSetFn f Γ) :=
  fun _ _ hST ↦ min_le_min_right Γ (hf hST)

/-- Target truncation preserves submodularity whenever the underlying set function `f` is also
monotone. -/
theorem isSubmodular_truncateSetFn {E : Type*} [DecidableEq E]
    {f : Finset E → ℝ} (hf : TauCeti.IsSubmodular f) (hmono : Monotone f) (Γ : ℝ) :
    TauCeti.IsSubmodular (truncateSetFn f Γ) := by
  rw [isSubmodular_iff_marginalReturn_antitone]
  intro S T hST e he
  simp only [marginalReturn_def, truncateSetFn_apply]
  have hsub := hf.marginalReturn_le_of_subset hST he
  simp only [marginalReturn_def] at hsub
  have hfST : f S ≤ f T := hmono hST
  have hfSe : f S ≤ f (insert e S) := hmono (Finset.subset_insert e S)
  have hfTe : f T ≤ f (insert e T) := hmono (Finset.subset_insert e T)
  by_cases hTΓ : Γ ≤ f T
  · have hTeΓ : Γ ≤ f (insert e T) := hTΓ.trans hfTe
    rw [min_eq_right hTeΓ, min_eq_right hTΓ, sub_self]
    exact sub_nonneg.mpr (min_le_min_right Γ hfSe)
  · push Not at hTΓ
    have hSΓ : f S ≤ Γ := hfST.trans hTΓ.le
    rw [min_eq_left hTΓ.le, min_eq_left hSΓ]
    by_cases hSeΓ : Γ ≤ f (insert e S)
    · rw [min_eq_right hSeΓ]
      exact sub_le_sub (min_le_right _ _) hfST
    · push Not at hSeΓ
      rw [min_eq_left hSeΓ.le]
      exact (sub_le_sub_right (min_le_left _ _) (f T)).trans hsub

/-- Target truncation at a nonnegative threshold `0 ≤ Γ` preserves polymatroid rank functions. -/
theorem isPolymatroidFn_truncateSetFn {E : Type*} [DecidableEq E]
    {f : Finset E → ℝ} (hf : IsPolymatroidFn f) {Γ : ℝ} (hΓ : 0 ≤ Γ) :
    IsPolymatroidFn (truncateSetFn f Γ) :=
  ⟨truncateSetFn_empty_of_nonneg hf.map_empty hΓ, monotone_truncateSetFn hf.monotone Γ,
    isSubmodular_truncateSetFn hf.submodular hf.monotone Γ⟩

/-- Submodular difference bound on nested finite subsets `S ⊆ T`. -/
theorem sub_le_sum_marginalReturn_of_subset {E K : Type*}
    [DecidableEq E] [AddCommGroup K] [PartialOrder K] [IsOrderedAddMonoid K]
    {f : Finset E → K} (hf : TauCeti.IsSubmodular f) {S T : Finset E} (hST : S ⊆ T) :
    f T - f S ≤ ∑ x ∈ T \ S, marginalReturn f x S := by
  simpa only [Finset.union_eq_right.mpr hST, marginalReturn_def] using
    hf.sub_le_sum_insert_sub S T

/-- **Monotone Submodular Difference Bound**: for any monotone submodular function `f` into an
ordered abelian group and any two finite sets `S` and `T`,
`f T - f S ≤ ∑ x ∈ T \ S, marginalReturn f x S`. -/
theorem sub_le_sum_marginalReturn_of_monotone {E K : Type*}
    [DecidableEq E] [AddCommGroup K] [PartialOrder K] [IsOrderedAddMonoid K]
    {f : Finset E → K} (hf : TauCeti.IsSubmodular f) (hmono : Monotone f) (S T : Finset E) :
    f T - f S ≤ ∑ x ∈ T \ S, marginalReturn f x S :=
  (sub_le_sub_right (hmono Finset.subset_union_right) (f S)).trans
    (hf.sub_le_sum_insert_sub S T)

/-- Counterexample showing that monotonicity is necessary for `truncateSetFn` to preserve
submodularity: on `Fin 2`, `f S = if S = {0} then 0 else if S = {1} then 2 else 1` is submodular
yet non-monotone, and `truncateSetFn f 1` violates submodularity at `{0}` and `{1}`. -/
theorem exists_isSubmodular_not_isSubmodular_truncateSetFn :
    ∃ (f : Finset (Fin 2) → ℝ) (Γ : ℝ),
      TauCeti.IsSubmodular f ∧ ¬ TauCeti.IsSubmodular (truncateSetFn f Γ) := by
  let f0 : Finset (Fin 2) → ℤ := fun S ↦ if S = {0} then 0 else if S = {1} then 2 else 1
  have hsub0 : ∀ A ∈ (Finset.univ : Finset (Fin 2)).powerset,
      ∀ B ∈ (Finset.univ : Finset (Fin 2)).powerset,
      f0 (A ∪ B) + f0 (A ∩ B) ≤ f0 A + f0 B := by decide
  let f : Finset (Fin 2) → ℝ := fun S ↦ (f0 S : ℝ)
  refine ⟨f, 1, ?_, fun hsub ↦ ?_⟩
  · rw [TauCeti.isSubmodular_def]
    intro A B
    have hAB := hsub0 A (Finset.mem_powerset.mpr (Finset.subset_univ A))
      B (Finset.mem_powerset.mpr (Finset.subset_univ B))
    change ((f0 (A ∪ B) : ℝ) + (f0 (A ∩ B) : ℝ)) ≤ (f0 A : ℝ) + (f0 B : ℝ)
    exact_mod_cast hAB
  · have h := hsub.apply ({0} : Finset (Fin 2)) {1}
    have h01 : ({0} : Finset (Fin 2)) ⊔ {1} = {0, 1} := by decide
    have hinter : ({0} : Finset (Fin 2)) ⊓ {1} = ∅ := by decide
    have h01_val : f0 {0, 1} = 1 := by decide
    have hif1 : f {0, 1} = 1 := by simp only [f, h01_val, Int.cast_one]
    have h0_val : f0 ∅ = 1 := by decide
    have hif2 : f ∅ = 1 := by simp only [f, h0_val, Int.cast_one]
    have hif3 : f {0} = 0 := by simp [f, f0]
    have hif4 : f {1} = 2 := by simp [f, f0]
    rw [h01, hinter] at h
    simp only [truncateSetFn_apply, hif1, hif2, hif3, hif4] at h
    norm_num at h

end Truncation

section MultiConstraint

/-- Weighted per-component truncated sum `S ↦ ∑ k ∈ s, w k * min (g k S) (γ k)` for reducing
multiple covering constraints `γ k ≤ g k S` to a single submodular cover constraint. -/
def sumTruncateSetFn {ι E : Type*} (s : Finset ι) (w : ι → ℝ) (g : ι → Finset E → ℝ)
    (γ : ι → ℝ) (S : Finset E) : ℝ :=
  ∑ k ∈ s, w k * min (g k S) (γ k)

/-- Definitional formula for `sumTruncateSetFn`. -/
theorem sumTruncateSetFn_def {ι E : Type*} (s : Finset ι) (w : ι → ℝ) (g : ι → Finset E → ℝ)
    (γ : ι → ℝ) (S : Finset E) :
    sumTruncateSetFn s w g γ S = ∑ k ∈ s, w k * min (g k S) (γ k) := rfl

/-- Pointwise evaluation of `sumTruncateSetFn`. -/
@[simp, grind =] theorem sumTruncateSetFn_apply {ι E : Type*} (s : Finset ι) (w : ι → ℝ)
    (g : ι → Finset E → ℝ) (γ : ι → ℝ) (S : Finset E) :
    sumTruncateSetFn s w g γ S = ∑ k ∈ s, w k * min (g k S) (γ k) := rfl

/-- Nonnegative weighted combinations of target-truncated polymatroid rank functions form a
polymatroid rank function. -/
theorem isPolymatroidFn_sumTruncateSetFn {ι E : Type*} [DecidableEq E] (s : Finset ι)
    (w : ι → ℝ) (g : ι → Finset E → ℝ) (γ : ι → ℝ)
    (hg : ∀ k ∈ s, 0 ≤ w k ∧ IsPolymatroidFn (g k) ∧ 0 ≤ γ k) :
    IsPolymatroidFn (sumTruncateSetFn s w g γ) := by
  refine ⟨?_, ?_, ?_⟩
  · simp only [sumTruncateSetFn_apply]
    refine Finset.sum_eq_zero fun k hk ↦ ?_
    rcases hg k hk with ⟨_, hgk, hγk⟩
    simp [hgk.map_empty, hγk]
  · intro S T hST
    simp only [sumTruncateSetFn_apply]
    refine Finset.sum_le_sum fun k hk ↦ ?_
    rcases hg k hk with ⟨hwk, hgk, _⟩
    exact mul_le_mul_of_nonneg_left (monotone_truncateSetFn hgk.monotone (γ k) hST) hwk
  · rw [TauCeti.isSubmodular_def]
    intro A B
    simp only [sumTruncateSetFn_apply, ← Finset.sum_add_distrib]
    refine Finset.sum_le_sum fun k hk ↦ ?_
    rcases hg k hk with ⟨hwk, hgk, _⟩
    rw [← mul_add, ← mul_add]
    exact mul_le_mul_of_nonneg_left
      ((isSubmodular_truncateSetFn hgk.submodular hgk.monotone (γ k)).apply A B) hwk

/-- Under nonnegative weights `0 ≤ w k`, `sumTruncateSetFn s w g γ S` is bounded above by the
combined target `∑ k ∈ s, w k * γ k`. -/
theorem sumTruncateSetFn_le {ι E : Type*} (s : Finset ι) (w : ι → ℝ) (g : ι → Finset E → ℝ)
    (γ : ι → ℝ) (hw : ∀ k ∈ s, 0 ≤ w k) (S : Finset E) :
    sumTruncateSetFn s w g γ S ≤ ∑ k ∈ s, w k * γ k := by
  simp only [sumTruncateSetFn_apply]
  exact Finset.sum_le_sum fun k hk ↦ mul_le_mul_of_nonneg_left (min_le_right _ _) (hw k hk)

/-- Under strictly positive weights `0 < w k`, `sumTruncateSetFn s w g γ S` attains its target
`∑ k ∈ s, w k * γ k` if and only if every component constraint `γ k ≤ g k S` holds. -/
theorem sumTruncateSetFn_eq_iff {ι E : Type*} (s : Finset ι) (w : ι → ℝ) (g : ι → Finset E → ℝ)
    (γ : ι → ℝ) (hw : ∀ k ∈ s, 0 < w k) (S : Finset E) :
    sumTruncateSetFn s w g γ S = ∑ k ∈ s, w k * γ k ↔ ∀ k ∈ s, γ k ≤ g k S := by
  refine ⟨fun heq k hk ↦ ?_, fun hsat ↦ ?_⟩
  · have hle : ∀ j ∈ s, w j * min (g j S) (γ j) ≤ w j * γ j := fun j hj ↦
      mul_le_mul_of_nonneg_left (min_le_right _ _) (hw j hj).le
    have hterm := (Finset.sum_eq_sum_iff_of_le hle).mp heq k hk
    exact min_eq_right_iff.mp (mul_left_cancel₀ (hw k hk).ne' hterm)
  · simp only [sumTruncateSetFn_apply]
    exact Finset.sum_congr rfl fun k hk ↦ by rw [min_eq_right (hsat k hk)]

end MultiConstraint

/-! ### Greedy submodular cover trajectories and constructive algorithm -/

section GreedyTrajectory

/-- An element `x` is a valid greedy submodular cover step at state `S` under objective `f` and
item costs `p` if `x ∉ S` and `x` maximizes the marginal-gain-to-cost ratio
`marginalReturn f y S / p y` among all `y ∉ S`. -/
def IsGreedyCoverStep {E : Type*} [DecidableEq E] (f : Finset E → ℝ) (p : E → ℝ)
    (S : Finset E) (x : E) : Prop :=
  x ∉ S ∧ ∀ y ∉ S, marginalReturn f y S / p y ≤ marginalReturn f x S / p x

/-- Definitional formula for `IsGreedyCoverStep`. -/
theorem isGreedyCoverStep_def {E : Type*} [DecidableEq E] (f : Finset E → ℝ) (p : E → ℝ)
    (S : Finset E) (x : E) :
    IsGreedyCoverStep f p S x =
      (x ∉ S ∧ ∀ y ∉ S, marginalReturn f y S / p y ≤ marginalReturn f x S / p x) := rfl

/-- Characterization of `IsGreedyCoverStep`. -/
@[simp, grind =] theorem isGreedyCoverStep_iff {E : Type*} [DecidableEq E] (f : Finset E → ℝ)
    (p : E → ℝ) (S : Finset E) (x : E) :
    IsGreedyCoverStep f p S x ↔
      x ∉ S ∧ ∀ y ∉ S, marginalReturn f y S / p y ≤ marginalReturn f x S / p x := Iff.rfl

/-- The chosen element in an `IsGreedyCoverStep` is not already in `S`. -/
theorem IsGreedyCoverStep.notMem {E : Type*} [DecidableEq E] {f : Finset E → ℝ} {p : E → ℝ}
    {S : Finset E} {x : E} (h : IsGreedyCoverStep f p S x) : x ∉ S := h.1

/-- Every element outside `S` has marginal-gain-to-cost ratio at most that of the greedy choice
`x`. -/
theorem IsGreedyCoverStep.ratio_le {E : Type*} [DecidableEq E] {f : Finset E → ℝ} {p : E → ℝ}
    {S : Finset E} {x : E} (h : IsGreedyCoverStep f p S x) {y : E} (hy : y ∉ S) :
    marginalReturn f y S / p y ≤ marginalReturn f x S / p x := h.2 y hy

/-- The `k`-step prefix finite set `(xs.take k).toFinset` of a trajectory list `xs`. -/
def greedyPrefix {E : Type*} [DecidableEq E] (xs : List E) (k : ℕ) : Finset E :=
  (xs.take k).toFinset

/-- Definitional formula for `greedyPrefix`. -/
theorem greedyPrefix_def {E : Type*} [DecidableEq E] (xs : List E) (k : ℕ) :
    greedyPrefix xs k = (xs.take k).toFinset := rfl

/-- The `0`-step greedy prefix is the empty set. -/
@[simp] theorem greedyPrefix_zero {E : Type*} [DecidableEq E] (xs : List E) :
    greedyPrefix xs 0 = ∅ := rfl

/-- For `k < xs.length`, advancing from `k` to `k + 1` inserts `xs[k]` into `greedyPrefix xs k`. -/
theorem greedyPrefix_succ {E : Type*} [DecidableEq E] (xs : List E) {k : ℕ}
    (hk : k < xs.length) :
    greedyPrefix xs (k + 1) = insert xs[k] (greedyPrefix xs k) := by
  simp only [greedyPrefix_def, List.take_add_one, List.getElem?_eq_getElem hk, Option.toList_some,
    List.toFinset_append, List.toFinset_cons, List.toFinset_nil, insert_empty_eq]
  rw [Finset.union_comm, Finset.singleton_union]

/-- Once `xs.length ≤ k`, `greedyPrefix xs k` equals `xs.toFinset`. -/
theorem greedyPrefix_of_length_le {E : Type*} [DecidableEq E] (xs : List E) {k : ℕ}
    (hk : xs.length ≤ k) : greedyPrefix xs k = xs.toFinset := by
  simp [greedyPrefix_def, List.take_of_length_le hk]

/-- At `k = xs.length`, `greedyPrefix xs xs.length` equals `xs.toFinset`. -/
@[simp] theorem greedyPrefix_length {E : Type*} [DecidableEq E] (xs : List E) :
    greedyPrefix xs xs.length = xs.toFinset :=
  greedyPrefix_of_length_le xs le_rfl

/-- `greedyPrefix xs` is monotone in the prefix length `k`. -/
theorem greedyPrefix_mono {E : Type*} [DecidableEq E] (xs : List E) :
    Monotone (greedyPrefix xs) := by
  intro a b hab x hx
  simp only [greedyPrefix_def, List.mem_toFinset, List.mem_take_iff_getElem] at hx ⊢
  obtain ⟨i, hi, rfl⟩ := hx
  exact ⟨i, by omega, rfl⟩

/-- Every `greedyPrefix xs k` is a subset of `xs.toFinset`. -/
theorem greedyPrefix_subset {E : Type*} [DecidableEq E] (xs : List E) (k : ℕ) :
    greedyPrefix xs k ⊆ xs.toFinset := by
  intro x hx
  simp only [greedyPrefix_def, List.mem_toFinset] at hx ⊢
  exact List.mem_of_mem_take hx

/-- A list `xs : List E` is a valid *greedy submodular cover run* for `(f, p, Γ)` if every strict
prefix has `f`-value strictly below `Γ`, every step satisfies `IsGreedyCoverStep f p`, and the
final set `xs.toFinset` covers `Γ ≤ f xs.toFinset`. -/
def IsGreedyCoverRun {E : Type*} [DecidableEq E] (f : Finset E → ℝ) (p : E → ℝ) (Γ : ℝ)
    (xs : List E) : Prop :=
  (∀ k < xs.length, f (greedyPrefix xs k) < Γ) ∧
    (∀ k (hk : k < xs.length), IsGreedyCoverStep f p (greedyPrefix xs k) xs[k]) ∧
    Γ ≤ f xs.toFinset

/-- Definitional formula for `IsGreedyCoverRun`. -/
theorem isGreedyCoverRun_def {E : Type*} [DecidableEq E] (f : Finset E → ℝ) (p : E → ℝ) (Γ : ℝ)
    (xs : List E) :
    IsGreedyCoverRun f p Γ xs =
      ((∀ k < xs.length, f (greedyPrefix xs k) < Γ) ∧
        (∀ k (hk : k < xs.length), IsGreedyCoverStep f p (greedyPrefix xs k) xs[k]) ∧
        Γ ≤ f xs.toFinset) := rfl

/-- Characterization of `IsGreedyCoverRun`. -/
@[simp, grind =] theorem isGreedyCoverRun_iff {E : Type*} [DecidableEq E] (f : Finset E → ℝ)
    (p : E → ℝ) (Γ : ℝ) (xs : List E) :
    IsGreedyCoverRun f p Γ xs ↔
      (∀ k < xs.length, f (greedyPrefix xs k) < Γ) ∧
        (∀ k (hk : k < xs.length), IsGreedyCoverStep f p (greedyPrefix xs k) xs[k]) ∧
        Γ ≤ f xs.toFinset := Iff.rfl

/-- Every strict prefix of an `IsGreedyCoverRun` has objective value strictly below `Γ`. -/
theorem IsGreedyCoverRun.prefix_lt {E : Type*} [DecidableEq E] {f : Finset E → ℝ} {p : E → ℝ}
    {Γ : ℝ} {xs : List E} (hrun : IsGreedyCoverRun f p Γ xs) {k : ℕ} (hk : k < xs.length) :
    f (greedyPrefix xs k) < Γ := hrun.1 k hk

/-- Every step `k < xs.length` of an `IsGreedyCoverRun` satisfies `IsGreedyCoverStep`. -/
theorem IsGreedyCoverRun.step {E : Type*} [DecidableEq E] {f : Finset E → ℝ} {p : E → ℝ}
    {Γ : ℝ} {xs : List E} (hrun : IsGreedyCoverRun f p Γ xs) {k : ℕ} (hk : k < xs.length) :
    IsGreedyCoverStep f p (greedyPrefix xs k) xs[k] := hrun.2.1 k hk

/-- The terminal set `xs.toFinset` of an `IsGreedyCoverRun` covers `Γ ≤ f xs.toFinset`. -/
theorem IsGreedyCoverRun.cover_le {E : Type*} [DecidableEq E] {f : Finset E → ℝ} {p : E → ℝ}
    {Γ : ℝ} {xs : List E} (hrun : IsGreedyCoverRun f p Γ xs) : Γ ≤ f xs.toFinset := hrun.2.2

/-- Every greedy submodular cover run is duplicate-free (`xs.Nodup`). -/
theorem nodup_of_isGreedyCoverRun {E : Type*} [DecidableEq E] {f : Finset E → ℝ} {p : E → ℝ}
    {Γ : ℝ} {xs : List E} (hrun : IsGreedyCoverRun f p Γ xs) : xs.Nodup := by
  rw [List.nodup_iff_injective_getElem]
  intro i j hij
  rcases lt_trichotomy i.val j.val with hlt | heq | hgt
  · have hmem : xs[i.val] ∈ greedyPrefix xs j.val := by
      rw [greedyPrefix_def, List.mem_toFinset, List.mem_take_iff_getElem]
      exact ⟨i.val, Nat.lt_min.mpr ⟨hlt, hlt.trans j.isLt⟩, rfl⟩
    have hij' : xs[i.val] = xs[j.val] := hij
    rw [hij'] at hmem
    exact False.elim ((hrun.step j.isLt).notMem hmem)
  · exact Fin.ext heq
  · have hmem : xs[j.val] ∈ greedyPrefix xs i.val := by
      rw [greedyPrefix_def, List.mem_toFinset, List.mem_take_iff_getElem]
      exact ⟨j.val, Nat.lt_min.mpr ⟨hgt, hgt.trans i.isLt⟩, rfl⟩
    have hij' : xs[i.val] = xs[j.val] := hij
    rw [← hij'] at hmem
    exact False.elim ((hrun.step i.isLt).notMem hmem)

/-- Dot-notation alias for `nodup_of_isGreedyCoverRun`. -/
theorem IsGreedyCoverRun.nodup {E : Type*} [DecidableEq E] {f : Finset E → ℝ} {p : E → ℝ}
    {Γ : ℝ} {xs : List E} (hrun : IsGreedyCoverRun f p Γ xs) : xs.Nodup :=
  nodup_of_isGreedyCoverRun hrun

/-- Recursive greedy cover suffix starting from an already selected subset `S : Finset E`. -/
noncomputable def greedyCoverFrom {E : Type*} [Fintype E] [DecidableEq E]
    (f : Finset E → ℝ) (p : E → ℝ) (Γ : ℝ) (S : Finset E) : List E :=
  if _hΓ : Γ ≤ f S then []
  else if hrem : (Finset.univ \ S).Nonempty then
    let x := Classical.choose
      (Finset.exists_max_image (Finset.univ \ S) (fun y ↦ marginalReturn f y S / p y) hrem)
    x :: greedyCoverFrom f p Γ (insert x S)
  else []
termination_by (Finset.univ \ S).card
decreasing_by
  have hx : Classical.choose
      (Finset.exists_max_image (Finset.univ \ S) (fun y ↦ marginalReturn f y S / p y) hrem) ∈
      Finset.univ \ S :=
    (Classical.choose_spec
      (Finset.exists_max_image (Finset.univ \ S)
        (fun y ↦ marginalReturn f y S / p y) hrem)).1
  rw [Finset.sdiff_insert]
  exact Finset.card_erase_lt_of_mem hx

/-- Constructive greedy submodular cover trajectory starting from `∅`, repeatedly selecting an
unselected element maximizing `marginalReturn f y S / p y` until `Γ ≤ f S`. -/
noncomputable def greedyCoverList {E : Type*} [Fintype E] [DecidableEq E]
    (f : Finset E → ℝ) (p : E → ℝ) (Γ : ℝ) : List E :=
  greedyCoverFrom f p Γ ∅

/-- Constructive greedy submodular cover finite set `(greedyCoverList f p Γ).toFinset`. -/
noncomputable def greedyCoverSet {E : Type*} [Fintype E] [DecidableEq E]
    (f : Finset E → ℝ) (p : E → ℝ) (Γ : ℝ) : Finset E :=
  (greedyCoverList f p Γ).toFinset

/-- Definitional formula for `greedyCoverSet`. -/
theorem greedyCoverSet_def {E : Type*} [Fintype E] [DecidableEq E]
    (f : Finset E → ℝ) (p : E → ℝ) (Γ : ℝ) :
    greedyCoverSet f p Γ = (greedyCoverList f p Γ).toFinset := rfl

private def IsGreedyCoverRunFrom {E : Type*} [DecidableEq E] (f : Finset E → ℝ) (p : E → ℝ)
    (Γ : ℝ) (S : Finset E) (xs : List E) : Prop :=
  (∀ k < xs.length, f (S ∪ greedyPrefix xs k) < Γ) ∧
    (∀ k (hk : k < xs.length), IsGreedyCoverStep f p (S ∪ greedyPrefix xs k) xs[k]) ∧
    Γ ≤ f (S ∪ xs.toFinset)

private lemma isGreedyCoverRunFrom_greedyCoverFrom {E : Type*} [Fintype E] [DecidableEq E]
    (f : Finset E → ℝ) (p : E → ℝ) (Γ : ℝ) (hΓ : Γ ≤ f Finset.univ) (S : Finset E) :
    IsGreedyCoverRunFrom f p Γ S (greedyCoverFrom f p Γ S) := by
  induction S using (measure (fun T : Finset E ↦ (Finset.univ \ T).card)).wf.induction with
  | h S ih =>
    rw [greedyCoverFrom]
    split_ifs with hS hrem
    · refine ⟨fun k hk ↦ by simp at hk, fun k hk ↦ by simp at hk, ?_⟩
      simpa using hS
    · set x := Classical.choose
        (Finset.exists_max_image (Finset.univ \ S) (fun y ↦ marginalReturn f y S / p y) hrem)
      have hx_spec := Classical.choose_spec
        (Finset.exists_max_image (Finset.univ \ S) (fun y ↦ marginalReturn f y S / p y) hrem)
      have hx_notMem : x ∉ S := (Finset.mem_sdiff.mp hx_spec.1).2
      have hstep_x : IsGreedyCoverStep f p S x :=
        ⟨hx_notMem, fun y hy ↦ hx_spec.2 y (Finset.mem_sdiff.mpr ⟨Finset.mem_univ y, hy⟩)⟩
      have hdec : (Finset.univ \ insert x S).card < (Finset.univ \ S).card := by
        rw [Finset.sdiff_insert]
        exact Finset.card_erase_lt_of_mem hx_spec.1
      obtain ⟨ih_lt, ih_step, ih_cov⟩ := ih (insert x S) hdec
      have hunion_prefix : ∀ j : ℕ,
          S ∪ greedyPrefix (x :: greedyCoverFrom f p Γ (insert x S)) (j + 1) =
            insert x S ∪ greedyPrefix (greedyCoverFrom f p Γ (insert x S)) j := by
        intro j
        simp only [greedyPrefix_def, List.take_succ_cons, List.toFinset_cons]
        ext z
        simp only [Finset.mem_union, Finset.mem_insert]
        tauto
      refine ⟨?_, ?_, ?_⟩
      · intro k hk
        cases k with
        | zero =>
          simp only [greedyPrefix_zero, Finset.union_empty]
          exact lt_of_not_ge hS
        | succ j =>
          rw [hunion_prefix j]
          exact ih_lt j (Nat.succ_lt_succ_iff.mp hk)
      · intro k hk
        cases k with
        | zero =>
          simpa only [greedyPrefix_zero, Finset.union_empty, List.getElem_cons_zero] using hstep_x
        | succ j =>
          simp only [List.getElem_cons_succ, hunion_prefix j]
          exact ih_step j (Nat.succ_lt_succ_iff.mp hk)
      · have hunion_tot :
            S ∪ (x :: greedyCoverFrom f p Γ (insert x S)).toFinset =
              insert x S ∪ (greedyCoverFrom f p Γ (insert x S)).toFinset := by
          ext z
          simp only [List.toFinset_cons, Finset.mem_union, Finset.mem_insert]
          tauto
        rwa [hunion_tot]
    · rw [Finset.not_nonempty_iff_eq_empty, Finset.sdiff_eq_empty_iff_subset,
        Finset.univ_subset_iff] at hrem
      subst hrem
      exact False.elim (hS hΓ)

/-- Whenever `Γ ≤ f Finset.univ`, the constructive trajectory `greedyCoverList f p Γ` is a valid
`IsGreedyCoverRun f p Γ`. -/
theorem isGreedyCoverRun_greedyCoverList {E : Type*} [Fintype E] [DecidableEq E]
    {f : Finset E → ℝ} {p : E → ℝ} {Γ : ℝ} (hΓ : Γ ≤ f Finset.univ) :
    IsGreedyCoverRun f p Γ (greedyCoverList f p Γ) := by
  obtain ⟨h1, h2, h3⟩ := isGreedyCoverRunFrom_greedyCoverFrom f p Γ hΓ ∅
  simp only [Finset.empty_union] at h1 h2 h3
  exact ⟨h1, h2, h3⟩

/-- Whenever `Γ ≤ f Finset.univ`, the constructive greedy cover set `greedyCoverSet f p Γ`
achieves `Γ ≤ f (greedyCoverSet f p Γ)`. -/
theorem cover_le_greedyCoverSet {E : Type*} [Fintype E] [DecidableEq E]
    {f : Finset E → ℝ} {p : E → ℝ} {Γ : ℝ} (hΓ : Γ ≤ f Finset.univ) :
    Γ ≤ f (greedyCoverSet f p Γ) :=
  (isGreedyCoverRun_greedyCoverList hΓ).cover_le

/-- For a monotone function `f` and any feasible set `S_opt` with `Γ ≤ f S_opt`, the constructive
target-truncated trajectory `greedyCoverList (truncateSetFn f Γ) p Γ` is a valid greedy cover
run. -/
theorem isGreedyCoverRun_greedyCoverList_truncate {E : Type*} [Fintype E] [DecidableEq E]
    {f : Finset E → ℝ} (hf : Monotone f) (p : E → ℝ) {Γ : ℝ} {S_opt : Finset E}
    (hopt : Γ ≤ f S_opt) :
    IsGreedyCoverRun (truncateSetFn f Γ) p Γ (greedyCoverList (truncateSetFn f Γ) p Γ) :=
  isGreedyCoverRun_greedyCoverList
    (by rw [truncateSetFn_eq_of_le (hopt.trans (hf (Finset.subset_univ S_opt)))])

end GreedyTrajectory

/-! ### Wolsey's logarithmic approximation theorems -/

section WolseyApproximation

/-- When `f ∅ = 0` and `0 < Γ`, any greedy cover run `xs` has strictly positive length. -/
theorem length_pos_of_isGreedyCoverRun {E : Type*} [DecidableEq E] {f : Finset E → ℝ}
    (h0 : f ∅ = 0) {p : E → ℝ} {Γ : ℝ} (hΓ : 0 < Γ) {xs : List E}
    (hrun : IsGreedyCoverRun f p Γ xs) : 0 < xs.length := by
  by_contra hlen
  have hnil : xs = [] := List.eq_nil_of_length_eq_zero (Nat.le_zero.mp (Nat.le_of_not_gt hlen))
  have hcov := hrun.cover_le
  rw [hnil, List.toFinset_nil, h0] at hcov
  linarith

/-- For any submodular function `f` and positive item costs `0 < p`, every step of an
`IsGreedyCoverRun` achieves a strictly positive marginal return. -/
theorem marginalReturn_pos_of_isGreedyCoverRun {E : Type*} [DecidableEq E] {f : Finset E → ℝ}
    (hf : TauCeti.IsSubmodular f) {p : E → ℝ} (hp : ∀ x, 0 < p x) {Γ : ℝ} {xs : List E}
    (hrun : IsGreedyCoverRun f p Γ xs) {k : ℕ} (hk : k < xs.length) :
    0 < marginalReturn f xs[k] (greedyPrefix xs k) := by
  have hsub := sub_le_sum_marginalReturn_of_subset hf (greedyPrefix_subset xs k)
  have hdiff_pos : 0 < f xs.toFinset - f (greedyPrefix xs k) :=
    sub_pos.mpr ((hrun.prefix_lt hk).trans_le hrun.cover_le)
  have hsum_pos : 0 < ∑ y ∈ xs.toFinset \ greedyPrefix xs k,
      marginalReturn f y (greedyPrefix xs k) :=
    hdiff_pos.trans_le hsub
  have hex : ∃ y ∈ xs.toFinset \ greedyPrefix xs k, 0 < marginalReturn f y (greedyPrefix xs k) := by
    by_contra! hle
    have hsum_nonpos : ∑ y ∈ xs.toFinset \ greedyPrefix xs k,
        marginalReturn f y (greedyPrefix xs k) ≤ 0 := Finset.sum_nonpos hle
    linarith
  obtain ⟨y, hy_mem, hy_pos⟩ := hex
  have hy_notMem : y ∉ greedyPrefix xs k := (Finset.mem_sdiff.mp hy_mem).2
  have hratio_pos : 0 < marginalReturn f y (greedyPrefix xs k) / p y :=
    div_pos hy_pos (hp y)
  have hratio_le := (hrun.step hk).ratio_le hy_notMem
  exact (div_pos_iff_of_pos_right (hp xs[k])).mp (hratio_pos.trans_le hratio_le)

/-- **Monotonicity of Step Price-to-Gain Ratios**: for a submodular set function `f` and positive
costs `0 < p`, the price-to-gain ratio `p xs[k] / marginalReturn f xs[k] (greedyPrefix xs k)` along
any greedy cover run is non-decreasing in `k`. -/
theorem stepRatio_mono_of_isGreedyCoverRun {E : Type*} [DecidableEq E] {f : Finset E → ℝ}
    (hf : TauCeti.IsSubmodular f) {p : E → ℝ} (hp : ∀ x, 0 < p x) {Γ : ℝ} {xs : List E}
    (hrun : IsGreedyCoverRun f p Γ xs) {i j : ℕ} (hij : i ≤ j) (hj : j < xs.length) :
    p xs[i] / marginalReturn f xs[i] (greedyPrefix xs i) ≤
      p xs[j] / marginalReturn f xs[j] (greedyPrefix xs j) := by
  have hi : i < xs.length := Nat.lt_of_le_of_lt hij hj
  have hΔi_pos : 0 < marginalReturn f xs[i] (greedyPrefix xs i) :=
    marginalReturn_pos_of_isGreedyCoverRun hf hp hrun hi
  have hΔj_pos : 0 < marginalReturn f xs[j] (greedyPrefix xs j) :=
    marginalReturn_pos_of_isGreedyCoverRun hf hp hrun hj
  have hxj_notMem_j : xs[j] ∉ greedyPrefix xs j := (hrun.step hj).notMem
  have hsub_ij : greedyPrefix xs i ⊆ greedyPrefix xs j := greedyPrefix_mono xs hij
  have hxj_notMem_i : xs[j] ∉ greedyPrefix xs i := fun h ↦ hxj_notMem_j (hsub_ij h)
  have hdim : marginalReturn f xs[j] (greedyPrefix xs j) ≤
      marginalReturn f xs[j] (greedyPrefix xs i) :=
    hf.marginalReturn_le_of_subset hsub_ij hxj_notMem_j
  have hratio_le : marginalReturn f xs[j] (greedyPrefix xs j) / p xs[j] ≤
      marginalReturn f xs[i] (greedyPrefix xs i) / p xs[i] :=
    (div_le_div_of_nonneg_right hdim (hp xs[j]).le).trans
      ((hrun.step hi).ratio_le hxj_notMem_i)
  have hinv := one_div_le_one_div_of_le (div_pos hΔj_pos (hp xs[j])) hratio_le
  simpa only [one_div_div] using hinv

/-- When `f ∅ = 0`, `0 < Γ`, and `Γ ≤ f S`, the finite ground set `E` is nonempty. -/
theorem univ_nonempty_of_le_of_map_empty {E : Type*} [Fintype E] {f : Finset E → ℝ}
    (h0 : f ∅ = 0) {Γ : ℝ} (hΓ : 0 < Γ) {S : Finset E} (hS : Γ ≤ f S) :
    (Finset.univ : Finset E).Nonempty := by
  by_contra hne
  rw [Finset.not_nonempty_iff_eq_empty] at hne
  have hS_empty : S = ∅ := Finset.subset_empty.mp (hne ▸ Finset.subset_univ S)
  rw [hS_empty, h0] at hS
  linarith

private lemma list_sum_eq_sum_fin {E : Type*} (xs : List E) (p : E → ℝ) :
    (xs.map p).sum = ∑ k : Fin xs.length, p xs[k] := by
  have hmap : xs.map p = List.ofFn (fun k : Fin xs.length ↦ p xs[k]) := by
    refine List.ext_getElem (by simp) fun i hi1 hi2 ↦ ?_
    simp
  rw [hmap, List.sum_ofFn]

/-- **Wolsey's Submodular Set Cover Approximation Theorem**: for a polymatroid rank function `f`,
positive item weights `p > 0`, target `Γ > 0`, any greedy cover run `xs` of the target-truncated
function `truncateSetFn f Γ`, and any feasible cover `S_opt` (`Γ ≤ f S_opt`),
`∑ x ∈ xs.toFinset, p x ≤ (1 + Real.log (Γ / Δ_min)) * ∑ x ∈ S_opt, p x`,
where `Δ_min` is the minimum step marginal gain of `truncateSetFn f Γ` along `xs`. -/
theorem wolsey_greedy_cover_cost_le {E : Type*} [DecidableEq E] {f : Finset E → ℝ}
    (hf : IsPolymatroidFn f) {p : E → ℝ} (hp : ∀ x, 0 < p x) {Γ : ℝ} (hΓ : 0 < Γ)
    {xs : List E} (hrun : IsGreedyCoverRun (truncateSetFn f Γ) p Γ xs)
    {S_opt : Finset E} (hopt : Γ ≤ f S_opt) :
    let hlen : (Finset.univ : Finset (Fin xs.length)).Nonempty :=
      ⟨⟨0, length_pos_of_isGreedyCoverRun
        (truncateSetFn_empty_of_nonneg hf.map_empty hΓ.le) hΓ hrun⟩, Finset.mem_univ _⟩
    let Δ_min := Finset.univ.inf' hlen
      (fun k : Fin xs.length ↦ marginalReturn (truncateSetFn f Γ) xs[k] (greedyPrefix xs k))
    ∑ x ∈ xs.toFinset, p x ≤ (1 + Real.log (Γ / Δ_min)) * ∑ x ∈ S_opt, p x := by
  intro hlen Δ_min
  set g := truncateSetFn f Γ
  have hg : IsPolymatroidFn g := isPolymatroidFn_truncateSetFn hf hΓ.le
  have hm_pos : 0 < xs.length := length_pos_of_isGreedyCoverRun hg.map_empty hΓ hrun
  obtain ⟨r, hr⟩ := Nat.exists_eq_succ_of_ne_zero hm_pos.ne'
  have hΔ_pos : ∀ k (hk : k < xs.length), 0 < marginalReturn g xs[k] (greedyPrefix xs k) :=
    fun k hk ↦ marginalReturn_pos_of_isGreedyCoverRun hg.submodular hp hrun hk
  have hg_opt : g S_opt = Γ := truncateSetFn_eq_of_le hopt
  have hg_end : g xs.toFinset = Γ := le_antisymm (truncateSetFn_le f Γ xs.toFinset) hrun.cover_le
  have hopt_nonneg : 0 ≤ ∑ y ∈ S_opt, p y := Finset.sum_nonneg fun y _ ↦ (hp y).le
  have hstep_charge : ∀ k (hk : k < xs.length),
      (p xs[k] / marginalReturn g xs[k] (greedyPrefix xs k)) * (Γ - g (greedyPrefix xs k)) ≤
        ∑ y ∈ S_opt, p y := by
    intro k hk
    have hΔk_pos : 0 < marginalReturn g xs[k] (greedyPrefix xs k) := hΔ_pos k hk
    have hratio_pos : 0 < p xs[k] / marginalReturn g xs[k] (greedyPrefix xs k) :=
      div_pos (hp xs[k]) hΔk_pos
    have hsub := sub_le_sum_marginalReturn_of_monotone hg.submodular hg.monotone
      (greedyPrefix xs k) S_opt
    rw [hg_opt] at hsub
    calc
      (p xs[k] / marginalReturn g xs[k] (greedyPrefix xs k)) * (Γ - g (greedyPrefix xs k))
          ≤ (p xs[k] / marginalReturn g xs[k] (greedyPrefix xs k)) *
              ∑ y ∈ S_opt \ greedyPrefix xs k, marginalReturn g y (greedyPrefix xs k) :=
        mul_le_mul_of_nonneg_left hsub hratio_pos.le
      _ = ∑ y ∈ S_opt \ greedyPrefix xs k,
            (p xs[k] / marginalReturn g xs[k] (greedyPrefix xs k)) *
              marginalReturn g y (greedyPrefix xs k) := Finset.mul_sum ..
      _ ≤ ∑ y ∈ S_opt \ greedyPrefix xs k, p y := by
        refine Finset.sum_le_sum fun y hy ↦ ?_
        have hy_notMem : y ∉ greedyPrefix xs k := (Finset.mem_sdiff.mp hy).2
        have hstep_le := (hrun.step hk).ratio_le hy_notMem
        rw [div_le_div_iff₀ (hp y) (hp xs[k])] at hstep_le
        rw [div_mul_eq_mul_div, div_le_iff₀ hΔk_pos]
        linarith
      _ ≤ ∑ y ∈ S_opt, p y :=
        Finset.sum_le_sum_of_subset_of_nonneg Finset.sdiff_subset fun y _ _ ↦ (hp y).le
  have hr_lt : r < xs.length := by omega
  have hlast_rem :
      Γ - g (greedyPrefix xs r) = marginalReturn g xs[r] (greedyPrefix xs r) := by
    rw [marginalReturn_def, ← greedyPrefix_succ xs hr_lt]
    have hlen_eq : r + 1 = xs.length := hr.symm
    rw [hlen_eq, greedyPrefix_length, hg_end]
  have hlast_cost : p xs[r] ≤ ∑ y ∈ S_opt, p y := by
    have hch := hstep_charge r hr_lt
    rw [hlast_rem, div_mul_cancel₀ _ (hΔ_pos r hr_lt).ne'] at hch
    exact hch
  have hprefix_cost : ∀ k (hk : k < r),
      p xs[k] ≤ (∑ y ∈ S_opt, p y) *
        (Real.log (Γ - g (greedyPrefix xs k)) - Real.log (Γ - g (greedyPrefix xs (k + 1)))) := by
    intro k hk
    have hk_m : k < xs.length := by omega
    have hk1_m : k + 1 < xs.length := by omega
    have ha_pos : 0 < Γ - g (greedyPrefix xs k) := sub_pos.mpr (hrun.prefix_lt hk_m)
    have hb_pos : 0 < Γ - g (greedyPrefix xs (k + 1)) := sub_pos.mpr (hrun.prefix_lt hk1_m)
    have hΔk_pos : 0 < marginalReturn g xs[k] (greedyPrefix xs k) := hΔ_pos k hk_m
    have hsub_ab : (Γ - g (greedyPrefix xs k)) - (Γ - g (greedyPrefix xs (k + 1))) =
        marginalReturn g xs[k] (greedyPrefix xs k) := by
      rw [marginalReturn_def, ← greedyPrefix_succ xs hk_m]
      ring
    have hlog_step : marginalReturn g xs[k] (greedyPrefix xs k) / (Γ - g (greedyPrefix xs k)) ≤
        Real.log (Γ - g (greedyPrefix xs k)) - Real.log (Γ - g (greedyPrefix xs (k + 1))) := by
      have h1 := Real.one_sub_inv_le_log_of_pos (div_pos ha_pos hb_pos)
      rw [Real.log_div ha_pos.ne' hb_pos.ne', inv_div] at h1
      have hdiv_eq : 1 - (Γ - g (greedyPrefix xs (k + 1))) / (Γ - g (greedyPrefix xs k)) =
          marginalReturn g xs[k] (greedyPrefix xs k) / (Γ - g (greedyPrefix xs k)) := by
        rw [one_sub_div ha_pos.ne', hsub_ab]
      rwa [hdiv_eq] at h1
    have hch := hstep_charge k hk_m
    have hpk_le : p xs[k] ≤
        (∑ y ∈ S_opt, p y) *
          (marginalReturn g xs[k] (greedyPrefix xs k) / (Γ - g (greedyPrefix xs k))) := by
      have hdiv_le : p xs[k] / marginalReturn g xs[k] (greedyPrefix xs k) ≤
          (∑ y ∈ S_opt, p y) / (Γ - g (greedyPrefix xs k)) :=
        (le_div_iff₀ ha_pos).mpr hch
      calc
        p xs[k] = (p xs[k] / marginalReturn g xs[k] (greedyPrefix xs k)) *
            marginalReturn g xs[k] (greedyPrefix xs k) :=
          (div_mul_cancel₀ _ hΔk_pos.ne').symm
        _ ≤ ((∑ y ∈ S_opt, p y) / (Γ - g (greedyPrefix xs k))) *
            marginalReturn g xs[k] (greedyPrefix xs k) :=
          mul_le_mul_of_nonneg_right hdiv_le hΔk_pos.le
        _ = (∑ y ∈ S_opt, p y) *
            (marginalReturn g xs[k] (greedyPrefix xs k) / (Γ - g (greedyPrefix xs k))) := by ring
    exact hpk_le.trans (mul_le_mul_of_nonneg_left hlog_step hopt_nonneg)
  have hsum_prefix : ∑ k : Fin r, p xs[k.val] ≤ Real.log (Γ / Δ_min) * ∑ y ∈ S_opt, p y := by
    have hsum_le : ∑ k : Fin r, p xs[k.val] ≤
        ∑ k ∈ Finset.range r, (∑ y ∈ S_opt, p y) *
          (Real.log (Γ - g (greedyPrefix xs k)) -
            Real.log (Γ - g (greedyPrefix xs (k + 1)))) := by
      rw [← Fin.sum_univ_eq_sum_range]
      exact Finset.sum_le_sum fun k _ ↦ hprefix_cost k.val k.isLt
    rw [← Finset.mul_sum, Finset.sum_range_sub' (fun k ↦ Real.log (Γ - g (greedyPrefix xs k))),
      greedyPrefix_zero, hg.map_empty, sub_zero, hlast_rem] at hsum_le
    have hΔmin_pos : 0 < Δ_min := by
      rw [Finset.lt_inf'_iff]
      intro k _
      exact hΔ_pos k.val k.isLt
    have hΔmin_le : Δ_min ≤ marginalReturn g xs[r] (greedyPrefix xs r) :=
      Finset.inf'_le
        (fun k : Fin xs.length ↦ marginalReturn (truncateSetFn f Γ) xs[k] (greedyPrefix xs k))
        (Finset.mem_univ ⟨r, hr_lt⟩)
    have hlog_le : Real.log Γ - Real.log (marginalReturn g xs[r] (greedyPrefix xs r)) ≤
        Real.log (Γ / Δ_min) := by
      rw [← Real.log_div hΓ.ne' (hΔ_pos r hr_lt).ne']
      exact Real.log_le_log (div_pos hΓ (hΔ_pos r hr_lt))
        (div_le_div_of_nonneg_left hΓ.le hΔmin_pos hΔmin_le)
    calc
      ∑ k : Fin r, p xs[k.val]
          ≤ (∑ y ∈ S_opt, p y) *
              (Real.log Γ - Real.log (marginalReturn g xs[r] (greedyPrefix xs r))) := hsum_le
      _ ≤ (∑ y ∈ S_opt, p y) * Real.log (Γ / Δ_min) :=
        mul_le_mul_of_nonneg_left hlog_le hopt_nonneg
      _ = Real.log (Γ / Δ_min) * ∑ y ∈ S_opt, p y := mul_comm _ _
  have hsum_tot : ∑ x ∈ xs.toFinset, p x = (∑ k : Fin r, p xs[k.val]) + p xs[r] := by
    rw [List.sum_toFinset _ (nodup_of_isGreedyCoverRun hrun), list_sum_eq_sum_fin]
    have hfin : ∑ k : Fin xs.length, p xs[k] = ∑ k : Fin (r + 1), p xs[k.val] :=
      Finset.sum_bij (fun k _ ↦ ⟨k.val, Nat.lt_of_lt_of_eq k.isLt hr⟩)
        (fun _ _ ↦ Finset.mem_univ _) (fun _ _ _ _ h ↦ Fin.ext (Fin.mk.inj h))
        (fun b _ ↦ ⟨⟨b.val, Nat.lt_of_lt_of_eq b.isLt hr.symm⟩, Finset.mem_univ _, rfl⟩)
        (fun _ _ ↦ rfl)
    rw [hfin, Fin.sum_univ_castSucc]
    rfl
  rw [hsum_tot]
  calc
    (∑ k : Fin r, p xs[k.val]) + p xs[r]
        ≤ Real.log (Γ / Δ_min) * (∑ y ∈ S_opt, p y) + ∑ y ∈ S_opt, p y :=
      add_le_add hsum_prefix hlast_cost
    _ = (1 + Real.log (Γ / Δ_min)) * ∑ y ∈ S_opt, p y := by ring

/-- When `Γ ≤ Δ_max` where `Δ_max` is the maximum singleton value `truncateSetFn f Γ {x}` over
`x ∈ Finset.univ` (for instance, when some singleton `{x₀}` covers `Γ ≤ f {x₀}`), Wolsey's bound
holds with `Δ_max / Δ_min` inside the logarithm. -/
theorem wolsey_greedy_cover_cost_le_of_le_maxInit {E : Type*} [Fintype E] [DecidableEq E]
    {f : Finset E → ℝ} (hf : IsPolymatroidFn f) {p : E → ℝ} (hp : ∀ x, 0 < p x)
    {Γ : ℝ} (hΓ : 0 < Γ) {xs : List E}
    (hrun : IsGreedyCoverRun (truncateSetFn f Γ) p Γ xs)
    {S_opt : Finset E} (hopt : Γ ≤ f S_opt)
    (hΓ_le : Γ ≤ Finset.univ.sup' (univ_nonempty_of_le_of_map_empty hf.map_empty hΓ hopt)
      (fun x : E ↦ truncateSetFn f Γ {x})) :
    let hlen : (Finset.univ : Finset (Fin xs.length)).Nonempty :=
      ⟨⟨0, length_pos_of_isGreedyCoverRun
        (truncateSetFn_empty_of_nonneg hf.map_empty hΓ.le) hΓ hrun⟩, Finset.mem_univ _⟩
    let huniv : (Finset.univ : Finset E).Nonempty :=
      univ_nonempty_of_le_of_map_empty hf.map_empty hΓ hopt
    let Δ_min := Finset.univ.inf' hlen
      (fun k : Fin xs.length ↦ marginalReturn (truncateSetFn f Γ) xs[k] (greedyPrefix xs k))
    let Δ_max := Finset.univ.sup' huniv (fun x : E ↦ truncateSetFn f Γ {x})
    ∑ x ∈ xs.toFinset, p x ≤ (1 + Real.log (Δ_max / Δ_min)) * ∑ x ∈ S_opt, p x := by
  intro hlen huniv Δ_min Δ_max
  have hg : IsPolymatroidFn (truncateSetFn f Γ) := isPolymatroidFn_truncateSetFn hf hΓ.le
  have hΔmin_pos : 0 < Δ_min := by
    rw [Finset.lt_inf'_iff]
    intro k _
    exact marginalReturn_pos_of_isGreedyCoverRun hg.submodular hp hrun k.isLt
  have hlog_le : Real.log (Γ / Δ_min) ≤ Real.log (Δ_max / Δ_min) :=
    Real.log_le_log (div_pos hΓ hΔmin_pos) (div_le_div_of_nonneg_right hΓ_le hΔmin_pos.le)
  have hopt_nonneg : 0 ≤ ∑ x ∈ S_opt, p x := Finset.sum_nonneg fun x _ ↦ (hp x).le
  have hbase := wolsey_greedy_cover_cost_le hf hp hΓ hrun hopt
  exact hbase.trans (mul_le_mul_of_nonneg_right (add_le_add le_rfl hlog_le) hopt_nonneg)

/-- General cardinality-scaled Wolsey approximation theorem on `[Fintype E]`: since
`Γ ≤ f S_opt` implies `Γ ≤ S_opt.card * Δ_max` where `Δ_max` is the maximum singleton value of
`truncateSetFn f Γ`, the greedy cover cost satisfies
`∑ x ∈ xs.toFinset, p x ≤ (1 + Real.log ((S_opt.card : ℝ) * Δ_max / Δ_min)) * ∑ x ∈ S_opt, p x`.
-/
theorem wolsey_greedy_cover_cost_le_card_mul_maxInit {E : Type*} [Fintype E] [DecidableEq E]
    {f : Finset E → ℝ} (hf : IsPolymatroidFn f) {p : E → ℝ} (hp : ∀ x, 0 < p x)
    {Γ : ℝ} (hΓ : 0 < Γ) {xs : List E}
    (hrun : IsGreedyCoverRun (truncateSetFn f Γ) p Γ xs)
    {S_opt : Finset E} (hopt : Γ ≤ f S_opt) :
    let hlen : (Finset.univ : Finset (Fin xs.length)).Nonempty :=
      ⟨⟨0, length_pos_of_isGreedyCoverRun
        (truncateSetFn_empty_of_nonneg hf.map_empty hΓ.le) hΓ hrun⟩, Finset.mem_univ _⟩
    let huniv : (Finset.univ : Finset E).Nonempty :=
      univ_nonempty_of_le_of_map_empty hf.map_empty hΓ hopt
    let Δ_min := Finset.univ.inf' hlen
      (fun k : Fin xs.length ↦ marginalReturn (truncateSetFn f Γ) xs[k] (greedyPrefix xs k))
    let Δ_max := Finset.univ.sup' huniv (fun x : E ↦ truncateSetFn f Γ {x})
    ∑ x ∈ xs.toFinset, p x ≤
      (1 + Real.log ((S_opt.card : ℝ) * Δ_max / Δ_min)) * ∑ x ∈ S_opt, p x := by
  intro hlen huniv Δ_min Δ_max
  have hg : IsPolymatroidFn (truncateSetFn f Γ) := isPolymatroidFn_truncateSetFn hf hΓ.le
  have hΔmin_pos : 0 < Δ_min := by
    rw [Finset.lt_inf'_iff]
    intro k _
    exact marginalReturn_pos_of_isGreedyCoverRun hg.submodular hp hrun k.isLt
  have hΓ_le : Γ ≤ (S_opt.card : ℝ) * Δ_max := by
    calc
      Γ = truncateSetFn f Γ S_opt := (truncateSetFn_eq_of_le hopt).symm
      _ ≤ ∑ x ∈ S_opt, truncateSetFn f Γ {x} := hg.le_sum_singleton S_opt
      _ ≤ ∑ _x ∈ S_opt, Δ_max := Finset.sum_le_sum fun x _ ↦
        Finset.le_sup' (fun y ↦ truncateSetFn f Γ {y}) (Finset.mem_univ x)
      _ = (S_opt.card : ℝ) * Δ_max := by rw [Finset.sum_const, nsmul_eq_mul]
  have hlog_le : Real.log (Γ / Δ_min) ≤ Real.log ((S_opt.card : ℝ) * Δ_max / Δ_min) :=
    Real.log_le_log (div_pos hΓ hΔmin_pos) (div_le_div_of_nonneg_right hΓ_le hΔmin_pos.le)
  have hopt_nonneg : 0 ≤ ∑ x ∈ S_opt, p x := Finset.sum_nonneg fun x _ ↦ (hp x).le
  have hbase := wolsey_greedy_cover_cost_le hf hp hΓ hrun hopt
  exact hbase.trans (mul_le_mul_of_nonneg_right (add_le_add le_rfl hlog_le) hopt_nonneg)

/-- Cost guarantee directly for the constructive target-truncated greedy cover set
`greedyCoverSet (truncateSetFn f Γ) p Γ`. -/
theorem greedyCoverSet_cost_le {E : Type*} [Fintype E] [DecidableEq E] {f : Finset E → ℝ}
    (hf : IsPolymatroidFn f) {p : E → ℝ} (hp : ∀ x, 0 < p x) {Γ : ℝ} (hΓ : 0 < Γ)
    {S_opt : Finset E} (hopt : Γ ≤ f S_opt) :
    let xs := greedyCoverList (truncateSetFn f Γ) p Γ
    let hrun := isGreedyCoverRun_greedyCoverList_truncate hf.monotone p hopt
    let hlen : (Finset.univ : Finset (Fin xs.length)).Nonempty :=
      ⟨⟨0, length_pos_of_isGreedyCoverRun
        (truncateSetFn_empty_of_nonneg hf.map_empty hΓ.le) hΓ hrun⟩, Finset.mem_univ _⟩
    let Δ_min := Finset.univ.inf' hlen
      (fun k : Fin xs.length ↦ marginalReturn (truncateSetFn f Γ) xs[k] (greedyPrefix xs k))
    ∑ x ∈ greedyCoverSet (truncateSetFn f Γ) p Γ, p x ≤
      (1 + Real.log (Γ / Δ_min)) * ∑ x ∈ S_opt, p x :=
  wolsey_greedy_cover_cost_le hf hp hΓ
    (isGreedyCoverRun_greedyCoverList_truncate hf.monotone p hopt) hopt

end WolseyApproximation

/-! ### Concrete `Fin 2` and `Fin 3` positive and sharpness witnesses -/

section Witnesses

/-- Concrete `Fin 2` witness demonstrating target-truncated greedy optimality and the necessity of
truncation: for `f S = ∑ x ∈ S, ![10, 2] x`, `p = ![4, 1]`, and `Γ = 2`, target-truncated greedy
selects `[1]` at optimal cost `1` (`Δ_min = 2`), whereas untruncated greedy selects `0` at cost
`4 > (1 + Real.log 2) * 1`. -/
theorem wolsey_fin2_witness :
    ∃ (f : Finset (Fin 2) → ℝ) (p : Fin 2 → ℝ) (Γ : ℝ) (S_opt : Finset (Fin 2)),
      IsPolymatroidFn f ∧ (∀ x, 0 < p x) ∧ 0 < Γ ∧ Γ ≤ f S_opt ∧
        IsGreedyCoverRun (truncateSetFn f Γ) p Γ [1] ∧
        ∑ x ∈ ([1] : List (Fin 2)).toFinset, p x = 1 ∧
        ∑ x ∈ S_opt, p x = 1 ∧
        IsGreedyCoverStep f p ∅ 0 ∧ Γ ≤ f {0} ∧
        (1 + Real.log 2) * (∑ x ∈ S_opt, p x) < ∑ x ∈ ({0} : Finset (Fin 2)), p x := by
  let w : Fin 2 → ℝ := ![10, 2]
  let f : Finset (Fin 2) → ℝ := fun S ↦ ∑ x ∈ S, w x
  let p : Fin 2 → ℝ := ![4, 1]
  have hf : IsPolymatroidFn f := isPolymatroidFn_finsetSum fun x ↦ by
    fin_cases x
    · norm_num [w]
    · norm_num [w]
  have hp : ∀ x, 0 < p x := fun x ↦ by
    fin_cases x
    · norm_num [p]
    · norm_num [p]
  refine ⟨f, p, 2, {1}, hf, hp, by norm_num, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · simp [f, w]
  · refine ⟨fun k hk ↦ ?_, fun k hk ↦ ?_, ?_⟩
    · have hk0 : k = 0 := Nat.lt_one_iff.mp hk
      subst hk0
      simp [f, w]
    · have hk0 : k = 0 := Nat.lt_one_iff.mp hk
      subst hk0
      refine ⟨by simp, fun y _ ↦ ?_⟩
      fin_cases y
      · simp [marginalReturn_def, f, w, p]; norm_num
      · simp [marginalReturn_def, f, w, p]
    · simp [f, w]
  · simp [p]
  · simp [p]
  · refine ⟨by simp, fun y _ ↦ ?_⟩
    fin_cases y
    · simp [marginalReturn_def, f, w, p]
    · simp [marginalReturn_def, f, w, p]; norm_num
  · simp [f, w]; norm_num
  · have hlog2 : Real.log 2 < 1 := by
      rw [Real.log_lt_iff_lt_exp (by norm_num)]
      linarith [Real.exp_one_gt_d9]
    simp only [Finset.sum_singleton, p, Matrix.cons_val_one, Matrix.cons_val_zero, mul_one]
    linarith

/-- Concrete 3-step harmonic witness on `Fin 3`: for `f S = ∑ x ∈ S, ![1, 1, 3] x`,
`p = ![1 / 3, 1 / 2, 1]`, and `Γ = 3`, the trajectory `[0, 1, 2]` is a valid target-truncated
greedy cover run with unit step gains `Δ_k = 1`, `Δ_min = 1`, `Δ_max = 3`, greedy cost
`1 / 3 + 1 / 2 + 1 = 11 / 6 = H_3`, optimal cost `1` (`S_opt = {2}`), and strictly increasing
price-to-gain ratios `2 < 3 < 6`, saturating Wolsey's `11 / 6 ≤ 1 + Real.log 3` bound. -/
theorem wolsey_harmonic_fin3_witness :
    ∃ (f : Finset (Fin 3) → ℝ) (p : Fin 3 → ℝ) (Γ : ℝ) (S_opt : Finset (Fin 3)),
      IsPolymatroidFn f ∧ (∀ x, 0 < p x) ∧ 0 < Γ ∧ Γ ≤ f S_opt ∧
        IsGreedyCoverRun (truncateSetFn f Γ) p Γ [0, 1, 2] ∧
        ∑ x ∈ ([0, 1, 2] : List (Fin 3)).toFinset, p x = 11 / 6 ∧
        ∑ x ∈ S_opt, p x = 1 ∧
        (∀ k (hk : k < ([0, 1, 2] : List (Fin 3)).length),
          marginalReturn (truncateSetFn f Γ) ([0, 1, 2] : List (Fin 3))[k]
            (greedyPrefix [0, 1, 2] k) = 1) ∧
        (11 : ℝ) / 6 ≤ 1 + Real.log 3 := by
  let w : Fin 3 → ℝ := ![1, 1, 3]
  let f : Finset (Fin 3) → ℝ := fun S ↦ ∑ x ∈ S, w x
  let p : Fin 3 → ℝ := ![1 / 3, 1 / 2, 1]
  have hf : IsPolymatroidFn f := isPolymatroidFn_finsetSum fun x ↦ by
    fin_cases x
    · norm_num [w]
    · norm_num [w]
    · norm_num [w]
  have hp : ∀ x, 0 < p x := fun x ↦ by
    fin_cases x
    · norm_num [p]
    · norm_num [p]
    · norm_num [p]
  have hf_eval : ∀ S : Finset (Fin 3),
      f S = (if (0 : Fin 3) ∈ S then 1 else 0) + (if (1 : Fin 3) ∈ S then 1 else 0) +
        (if (2 : Fin 3) ∈ S then 3 else 0) := by
    intro S
    dsimp only [f]
    rw [← Finset.univ_inter S, ← Finset.sum_ite_mem Finset.univ S w, Finset.univ_inter,
      Fin.sum_univ_three]
    simp [w]
  have hopt : (3 : ℝ) ≤ f {2} := by rw [hf_eval]; norm_num
  have hmr : ∀ k (hk : k < ([0, 1, 2] : List (Fin 3)).length),
      marginalReturn (truncateSetFn f 3) ([0, 1, 2] : List (Fin 3))[k]
        (greedyPrefix [0, 1, 2] k) = 1 := by
    intro k hk
    simp only [List.length_cons, List.length_nil, Nat.reduceAdd] at hk
    rcases (by omega : k = 0 ∨ k = 1 ∨ k = 2) with rfl | rfl | rfl <;>
      simp [greedyPrefix_def, marginalReturn_def, hf_eval] <;> norm_num
  have hrun : IsGreedyCoverRun (truncateSetFn f 3) p 3 [0, 1, 2] := by
    refine ⟨fun k hk ↦ ?_, fun k hk ↦ ?_, ?_⟩
    · simp only [List.length_cons, List.length_nil, Nat.reduceAdd] at hk
      rcases (by omega : k = 0 ∨ k = 1 ∨ k = 2) with rfl | rfl | rfl
      · simp [greedyPrefix_def, hf_eval]
      · simp [greedyPrefix_def, hf_eval]
      · simp [greedyPrefix_def, hf_eval]; norm_num
    · simp only [List.length_cons, List.length_nil, Nat.reduceAdd] at hk
      rcases (by omega : k = 0 ∨ k = 1 ∨ k = 2) with rfl | rfl | rfl
      · refine ⟨by simp, fun y _ ↦ ?_⟩
        fin_cases y
        · exact le_rfl
        · simp [marginalReturn_def, hf_eval, p]; norm_num
        · simp [marginalReturn_def, hf_eval, p]
      · refine ⟨by simp [greedyPrefix_def], fun y hy ↦ ?_⟩
        fin_cases y
        · simp [greedyPrefix_def] at hy
        · exact le_rfl
        · simp [greedyPrefix_def, marginalReturn_def, hf_eval, p]; norm_num
      · refine ⟨by simp [greedyPrefix_def], fun y hy ↦ ?_⟩
        fin_cases y <;> simp [greedyPrefix_def] at hy ⊢
    · simp [hf_eval]
  have hcost_greedy : ∑ x ∈ ([0, 1, 2] : List (Fin 3)).toFinset, p x = 11 / 6 := by
    have h012 : ([0, 1, 2] : List (Fin 3)).toFinset = Finset.univ := by decide
    rw [h012, Fin.sum_univ_three]
    simp [p]
    norm_num
  have hcost_opt : ∑ x ∈ ({2} : Finset (Fin 3)), p x = 1 := by simp [p]
  have hbound := wolsey_greedy_cover_cost_le hf hp (by norm_num) hrun hopt
  have hlen : (Finset.univ : Finset (Fin ([0, 1, 2] : List (Fin 3)).length)).Nonempty :=
    ⟨⟨0, by simp⟩, Finset.mem_univ _⟩
  have hΔmin : Finset.univ.inf' hlen
      (fun k : Fin ([0, 1, 2] : List (Fin 3)).length ↦
        marginalReturn (truncateSetFn f 3) ([0, 1, 2] : List (Fin 3))[k]
          (greedyPrefix [0, 1, 2] k)) = 1 := by
    refine le_antisymm ?_ ?_
    · exact (Finset.inf'_le _ (Finset.mem_univ ⟨0, by simp⟩)).trans_eq (hmr 0 (by simp))
    · rw [Finset.le_inf'_iff]
      intro k _
      exact (hmr k.val k.isLt).ge
  have hbound_clean : ∑ x ∈ ([0, 1, 2] : List (Fin 3)).toFinset, p x ≤
      (1 + Real.log (3 / Finset.univ.inf' hlen
        (fun k : Fin ([0, 1, 2] : List (Fin 3)).length ↦
          marginalReturn (truncateSetFn f 3) ([0, 1, 2] : List (Fin 3))[k]
            (greedyPrefix [0, 1, 2] k)))) * ∑ x ∈ ({2} : Finset (Fin 3)), p x :=
    hbound
  rw [hΔmin, hcost_greedy, hcost_opt, div_one, mul_one] at hbound_clean
  exact ⟨f, p, 3, {2}, hf, hp, by norm_num, hopt, hrun, hcost_greedy, hcost_opt, hmr, hbound_clean⟩

end Witnesses

end Optimization

end
