module

public import Mathlib.Basic.Real.Basic
public import Mathlib.Data.Fin.Tuple.Sort
public import Mathlib.Data.Fin.VecNotation

import Mathlib.Data.Fintype.Fin
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring
import TauCeti.Data.Fin.Tuple.OrderStatistic

/-!
# Odd-Window Median Operators and One-Dimensional Spatial Median Filters

Reusable order-statistic and nonlinear digital-filtering theory for odd-window median operators
and one-dimensional discrete and continuous spatial median filters:

1. **Odd-Window Median Operator (`NumericalAnalysis.oddMedian`)**:
   Defined on any linear order `α` and half-window radius `m : ℕ` for tuples
   `v : Fin (2 * m + 1) → α` via `Tuple.sort`, with rank characterization (`oddMedian_eq_iff`),
   upper/lower half-sample counting inequalities (`card_le_oddMedian_ge`, `card_ge_oddMedian_ge`),
   permutation invariance (`oddMedian_comp_equiv`), monotone equivariance
   (`oddMedian_comp_monotone`), pointwise monotonicity (`oddMedian_monotone`), extrema bounds
   (`inf'_le_oddMedian`, `oddMedian_le_sup'`, `oddMedian_mem_Icc`), real shift/scale/negation
   equivariance, $\ell_\infty$ $1$-Lipschitz non-expansiveness (`abs_oddMedian_sub_le`), and
   majority outlier immunity (`oddMedian_eq_of_card_ne_le`).
2. **One-Dimensional Discrete and Spatial Median Filters**:
   Bi-infinite integer-grid filter `discreteMedianFilter`, boundary-guarded finite-vector filter
   `finMedianFilter` (agreeing with `discreteMedianFilter` on interior indices `m ≤ i.1` and
   `i.1 + m < N`), and continuous-space slice filter `spatialMedianFilter` at spacing `h : ℝ`,
   with range preservation (`spatialMedianFilter_mem_Icc`), monotonicity
   (`spatialMedianFilter_monotone`), and uniform $1$-Lipschitz stability
   (`abs_spatialMedianFilter_sub_le`).
3. **Exact Step-Edge Preservation vs. Impulsive and Narrow-Feature Filtering**:
   Exact preservation of arbitrary step profiles (`discreteMedianFilter_heaviside_eq`,
   `spatialMedianFilter_heaviside_eq`) and one-sided local plateaus
   (`discreteMedianFilter_plateau_eq`, `spatialMedianFilter_plateau_eq`), complete erasure of
   arbitrary-amplitude outlier spikes supported on at most `m` stencil nodes
   (`discreteMedianFilter_impulse_erasure`, `spatialMedianFilter_impulse_erasure`), and concrete
   `m = 1` positive and negative benchmark witnesses demonstrating single-node spike removal
   alongside narrow physical spike clipping.

## Main declarations

* `NumericalAnalysis.oddMedian`, `NumericalAnalysis.oddMedian_eq_iff`,
  `NumericalAnalysis.card_le_oddMedian_ge`, `NumericalAnalysis.card_ge_oddMedian_ge`,
  `NumericalAnalysis.oddMedian_mem_range`.
* `NumericalAnalysis.oddMedian_comp_equiv`, `NumericalAnalysis.oddMedian_comp_monotone`,
  `NumericalAnalysis.oddMedian_monotone`, `NumericalAnalysis.oddMedian_of_monotone`,
  `NumericalAnalysis.inf'_le_oddMedian`, `NumericalAnalysis.oddMedian_le_sup'`,
  `NumericalAnalysis.oddMedian_mem_Icc`.
* `NumericalAnalysis.oddMedian_add_const`, `NumericalAnalysis.oddMedian_const_mul`,
  `NumericalAnalysis.oddMedian_neg`, `NumericalAnalysis.abs_oddMedian_sub_le`,
  `NumericalAnalysis.oddMedian_eq_of_card_ne_le`.
* `NumericalAnalysis.discreteMedianFilter`, `NumericalAnalysis.finMedianFilter`,
  `NumericalAnalysis.finMedianFilter_eq_discreteMedianFilter`,
  `NumericalAnalysis.spatialMedianFilter`, `NumericalAnalysis.spatialMedianFilter_mem_Icc`,
  `NumericalAnalysis.spatialMedianFilter_monotone`,
  `NumericalAnalysis.abs_spatialMedianFilter_sub_le`.
* `NumericalAnalysis.discreteMedianFilter_heaviside_eq`,
  `NumericalAnalysis.spatialMedianFilter_heaviside_eq`,
  `NumericalAnalysis.discreteMedianFilter_plateau_eq`,
  `NumericalAnalysis.spatialMedianFilter_plateau_eq`,
  `NumericalAnalysis.discreteMedianFilter_impulse_erasure`,
  `NumericalAnalysis.spatialMedianFilter_impulse_erasure`,
  `NumericalAnalysis.oddMedian_fin_three`,
  `NumericalAnalysis.discreteMedianFilter_one_singleSpike_erasure`,
  `NumericalAnalysis.discreteMedianFilter_one_twoNodePlateau_preserved`,
  `NumericalAnalysis.discreteMedianFilter_one_narrowPhysicalSpike_clipped`,
  `NumericalAnalysis.spatialMedianFilter_one_narrowPhysicalSpike_clipped`.

## References

* Omid Khosravi, Mehdi Tatari, *Characteristic-Based Physics-Informed Neural Networks for
  Advection Equations with a Focus on Discontinuous Solutions*, arXiv:2601.20978 (2026) (source
  licensed under CC BY 4.0).
-/

@[expose] public section

namespace NumericalAnalysis

/-! ### 1. Odd-Window Median Operator -/

section LinearOrder

variable {α : Type*} [LinearOrder α] {m : ℕ}

/-- **Odd-window median operator**: for a tuple `v : Fin (2 * m + 1) → α` of odd length
`2 * m + 1` in a linear order `α`, selects the central index `m` after sorting `v` in
nondecreasing order via `Tuple.sort`. -/
def oddMedian (v : Fin (2 * m + 1) → α) : α :=
  v (Tuple.sort v ⟨m, by omega⟩)

/-- Definitional unfolding of `NumericalAnalysis.oddMedian`. -/
theorem oddMedian_def (v : Fin (2 * m + 1) → α) :
    oddMedian v = v (Tuple.sort v ⟨m, by omega⟩) :=
  rfl

private lemma oddMedian_eq_orderStatistic (v : Fin (2 * m + 1) → α) :
    oddMedian v = TauCeti.orderStatistic ⟨m, by omega⟩ v := by
  rw [oddMedian_def, TauCeti.orderStatistic_def]

/-- On a trivial window of radius `m = 0` (length `1`), `oddMedian v` evaluates to `v 0`. -/
@[simp, grind =]
theorem oddMedian_zero (v : Fin (2 * 0 + 1) → α) : oddMedian v = v 0 := by
  rw [oddMedian_def]
  congr 1
  ext
  omega

/-- The odd-window median of a constant tuple `fun _ ↦ c` is `c`. -/
@[simp]
theorem oddMedian_const (c : α) : oddMedian (fun _ : Fin (2 * m + 1) ↦ c) = c :=
  rfl

/-- `Function.const` form of `oddMedian_const` for `grind` equality instantiation. -/
@[grind =]
theorem oddMedian_function_const (c : α) :
    oddMedian (Function.const (Fin (2 * m + 1)) c) = c :=
  rfl

/-- Every odd-window median value belongs to `Set.range v`. -/
theorem oddMedian_mem_range (v : Fin (2 * m + 1) → α) : oddMedian v ∈ Set.range v :=
  ⟨Tuple.sort v ⟨m, by omega⟩, rfl⟩

/-- Upper-bound counting characterization: `oddMedian v ≤ y` if and only if at least `m + 1`
entries of `v` are at most `y`. -/
theorem oddMedian_le_iff_card (v : Fin (2 * m + 1) → α) (y : α) :
    oddMedian v ≤ y ↔ m + 1 ≤ (Finset.univ.filter fun j ↦ v j ≤ y).card := by
  classical
  have h := TauCeti.orderStatistic_le_iff (⟨m, by omega⟩ : Fin (2 * m + 1)) v y
  rw [← oddMedian_eq_orderStatistic, Nat.lt_iff_add_one_le] at h
  exact h

/-- Strict upper-bound counting characterization: `oddMedian v < y` if and only if at least
`m + 1` entries of `v` are strictly less than `y`. -/
theorem oddMedian_lt_iff_card (v : Fin (2 * m + 1) → α) (y : α) :
    oddMedian v < y ↔ m + 1 ≤ (Finset.univ.filter fun j ↦ v j < y).card := by
  classical
  have h := TauCeti.orderStatistic_lt_iff (⟨m, by omega⟩ : Fin (2 * m + 1)) v y
  rw [← oddMedian_eq_orderStatistic, Nat.lt_iff_add_one_le] at h
  exact h

/-- Lower-bound counting characterization: `y ≤ oddMedian v` if and only if at least `m + 1`
entries of `v` are at least `y`. -/
theorem le_oddMedian_iff_card (v : Fin (2 * m + 1) → α) (y : α) :
    y ≤ oddMedian v ↔ m + 1 ≤ (Finset.univ.filter fun j ↦ y ≤ v j).card := by
  classical
  have hpart : (Finset.univ.filter fun j : Fin (2 * m + 1) ↦ v j < y).card +
      (Finset.univ.filter fun j : Fin (2 * m + 1) ↦ y ≤ v j).card = 2 * m + 1 := by
    have h := Finset.card_filter_add_card_filter_not
      (s := (Finset.univ : Finset (Fin (2 * m + 1)))) (p := fun j ↦ v j < y)
    simpa [not_lt] using h
  rw [← not_lt, oddMedian_lt_iff_card]
  omega

/-- Strict lower-bound counting characterization: `y < oddMedian v` if and only if at least
`m + 1` entries of `v` are strictly greater than `y`. -/
theorem lt_oddMedian_iff_card (v : Fin (2 * m + 1) → α) (y : α) :
    y < oddMedian v ↔ m + 1 ≤ (Finset.univ.filter fun j ↦ y < v j).card := by
  classical
  have hpart : (Finset.univ.filter fun j : Fin (2 * m + 1) ↦ v j ≤ y).card +
      (Finset.univ.filter fun j : Fin (2 * m + 1) ↦ y < v j).card = 2 * m + 1 := by
    have h := Finset.card_filter_add_card_filter_not
      (s := (Finset.univ : Finset (Fin (2 * m + 1)))) (p := fun j ↦ v j ≤ y)
    simpa [not_le] using h
  rw [← not_le, oddMedian_le_iff_card]
  omega

/-- At least `m + 1` entries of `v` are less than or equal to `oddMedian v`. -/
theorem card_le_oddMedian_ge (v : Fin (2 * m + 1) → α) :
    m + 1 ≤ (Finset.univ.filter fun j ↦ v j ≤ oddMedian v).card := by
  classical
  exact (oddMedian_le_iff_card v (oddMedian v)).mp le_rfl

/-- At least `m + 1` entries of `v` are greater than or equal to `oddMedian v`. -/
theorem card_ge_oddMedian_ge (v : Fin (2 * m + 1) → α) :
    m + 1 ≤ (Finset.univ.filter fun j ↦ oddMedian v ≤ v j).card := by
  classical
  exact (le_oddMedian_iff_card v (oddMedian v)).mp le_rfl

/-- **Unique rank characterization of the odd-window median**: `oddMedian v = y` if and only if
at most `m` entries of `v` are strictly smaller than `y` and at most `m` entries of `v` are
strictly larger than `y`. -/
theorem oddMedian_eq_iff (v : Fin (2 * m + 1) → α) (y : α) :
    oddMedian v = y ↔
      (Finset.univ.filter fun j ↦ v j < y).card ≤ m ∧
        (Finset.univ.filter fun j ↦ y < v j).card ≤ m := by
  classical
  rw [le_antisymm_iff, ← not_lt (a := y), ← not_lt (a := oddMedian v),
    oddMedian_lt_iff_card, lt_oddMedian_iff_card]
  omega

/-- Permutation invariance: reindexing `v` by any bijection `e : Fin (2 * m + 1) ≃ Fin (2 * m + 1)`
leaves `oddMedian` unchanged. -/
@[simp]
theorem oddMedian_comp_equiv (v : Fin (2 * m + 1) → α)
    (e : Fin (2 * m + 1) ≃ Fin (2 * m + 1)) :
    oddMedian (v ∘ e) = oddMedian v := by
  rw [oddMedian_eq_orderStatistic, oddMedian_eq_orderStatistic]
  exact TauCeti.orderStatistic_comp_perm ⟨m, by omega⟩ v e

/-- Monotone equivariance: any monotone map `f : α → β` between linear orders commutes with
`oddMedian`. -/
theorem oddMedian_comp_monotone {β : Type*} [LinearOrder β] {f : α → β} (hf : Monotone f)
    (v : Fin (2 * m + 1) → α) :
    oddMedian (f ∘ v) = f (oddMedian v) := by
  rw [oddMedian_eq_orderStatistic, oddMedian_eq_orderStatistic]
  exact TauCeti.orderStatistic_comp_of_monotone f hf ⟨m, by omega⟩ v

/-- Antitone equivariance: any antitone map `f : α → β` between linear orders commutes with
`oddMedian` (since the odd window is symmetric under order reversal). -/
theorem oddMedian_comp_antitone {β : Type*} [LinearOrder β] {f : α → β} (hf : Antitone f)
    (v : Fin (2 * m + 1) → α) :
    oddMedian (f ∘ v) = f (oddMedian v) := by
  classical
  rw [oddMedian_eq_iff]
  have hmed := (oddMedian_eq_iff v (oddMedian v)).mp rfl
  refine ⟨?_, ?_⟩
  · refine le_trans (Finset.card_le_card fun j hj ↦ ?_) hmed.2
    simp only [Finset.mem_filter, Finset.mem_univ, true_and, Function.comp_apply] at hj ⊢
    by_contra hle
    exact not_le_of_gt hj (hf (le_of_not_gt hle))
  · refine le_trans (Finset.card_le_card fun j hj ↦ ?_) hmed.1
    simp only [Finset.mem_filter, Finset.mem_univ, true_and, Function.comp_apply] at hj ⊢
    by_contra hle
    exact not_le_of_gt hj (hf (le_of_not_gt hle))

/-- Pointwise monotonicity of `oddMedian`: if `u j ≤ v j` for all `j`, then
`oddMedian u ≤ oddMedian v`. -/
theorem oddMedian_monotone {u v : Fin (2 * m + 1) → α} (h : ∀ j, u j ≤ v j) :
    oddMedian u ≤ oddMedian v := by
  classical
  rw [oddMedian_le_iff_card]
  refine le_trans (card_le_oddMedian_ge v) (Finset.card_le_card fun j hj ↦ ?_)
  simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hj ⊢
  exact (h j).trans hj

/-- If `v : Fin (2 * m + 1) → α` is already sorted (`Monotone v`), its odd-window median is the
middle element `v ⟨m, _⟩`. -/
theorem oddMedian_of_monotone {v : Fin (2 * m + 1) → α} (hv : Monotone v) :
    oddMedian v = v ⟨m, by omega⟩ := by
  rw [oddMedian_def, Tuple.sort_eq_refl_iff_monotone.mpr hv, Equiv.refl_apply]

/-- If `v : Fin (2 * m + 1) → α` is nonincreasing (`Antitone v`), its odd-window median is also
the middle element `v ⟨m, _⟩`. -/
theorem oddMedian_of_antitone {v : Fin (2 * m + 1) → α} (hv : Antitone v) :
    oddMedian v = v ⟨m, by omega⟩ := by
  have hrev : oddMedian v = oddMedian (v ∘ Fin.revPerm) :=
    (oddMedian_comp_equiv v Fin.revPerm).symm
  have hmono : Monotone (v ∘ (Fin.revPerm : Fin (2 * m + 1) ≃ Fin (2 * m + 1))) :=
    hv.comp Fin.rev_anti
  rw [hrev, oddMedian_of_monotone hmono]
  change v (Fin.rev ⟨m, by omega⟩) = v ⟨m, by omega⟩
  congr 1
  ext
  simp [Fin.rev]
  omega

/-- Lower extremal bound: `oddMedian v` is at least the minimum of `v` over `Finset.univ`. -/
theorem inf'_le_oddMedian (v : Fin (2 * m + 1) → α) :
    Finset.univ.inf' Finset.univ_nonempty v ≤ oddMedian v :=
  Finset.inf'_le v (Finset.mem_univ (Tuple.sort v ⟨m, by omega⟩))

/-- Upper extremal bound: `oddMedian v` is at most the maximum of `v` over `Finset.univ`. -/
theorem oddMedian_le_sup' (v : Fin (2 * m + 1) → α) :
    oddMedian v ≤ Finset.univ.sup' Finset.univ_nonempty v :=
  Finset.le_sup' v (Finset.mem_univ (Tuple.sort v ⟨m, by omega⟩))

/-- Interval preservation: if every entry `v j` belongs to `Set.Icc a b`, then
`oddMedian v ∈ Set.Icc a b`. -/
theorem oddMedian_mem_Icc {a b : α} {v : Fin (2 * m + 1) → α}
    (hv : ∀ j, v j ∈ Set.Icc a b) :
    oddMedian v ∈ Set.Icc a b :=
  hv (Tuple.sort v ⟨m, by omega⟩)

/-- **Majority outlier immunity**: if `v j ≠ c` for at most `m` indices `j` in a window of size
`2 * m + 1`, then `oddMedian v = c` regardless of the magnitudes of the corrupted entries. -/
theorem oddMedian_eq_of_card_ne_le {c : α} {v : Fin (2 * m + 1) → α}
    (h : (Finset.univ.filter fun j ↦ v j ≠ c).card ≤ m) :
    oddMedian v = c := by
  classical
  rw [oddMedian_eq_iff]
  refine ⟨?_, ?_⟩
  · exact le_trans (Finset.card_le_card fun j hj ↦ by
      simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hj ⊢
      exact ne_of_lt hj) h
  · exact le_trans (Finset.card_le_card fun j hj ↦ by
      simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hj ⊢
      exact ne_of_gt hj) h

end LinearOrder

/-! ### 2. Algebraic Equivariance and $\ell_\infty$ $1$-Lipschitz Continuity on $\mathbb{R}$ -/

section RealOddMedian

variable {m : ℕ}

/-- Translation equivariance of `oddMedian` on `ℝ`: adding a constant `c` to every entry shifts
the median by `c`. -/
@[simp]
theorem oddMedian_add_const (v : Fin (2 * m + 1) → ℝ) (c : ℝ) :
    oddMedian (fun j ↦ v j + c) = oddMedian v + c :=
  oddMedian_comp_monotone (f := fun t ↦ t + c) (fun _ _ hab ↦ add_le_add_left hab c) v

/-- Nonnegative homogeneous scaling of `oddMedian` on `ℝ`: for `0 ≤ c`, multiplying every entry
by `c` scales the median by `c`. -/
theorem oddMedian_const_mul {c : ℝ} (hc : 0 ≤ c) (v : Fin (2 * m + 1) → ℝ) :
    oddMedian (fun j ↦ c * v j) = c * oddMedian v :=
  oddMedian_comp_monotone (f := fun t ↦ c * t) (fun _ _ hab ↦ mul_le_mul_of_nonneg_left hab hc) v

/-- Oddness (negation equivariance) of `oddMedian` on `ℝ`: `oddMedian (-v) = -oddMedian v`. -/
@[simp]
theorem oddMedian_neg (v : Fin (2 * m + 1) → ℝ) :
    oddMedian (fun j ↦ -v j) = -oddMedian v :=
  oddMedian_comp_antitone (f := fun t : ℝ ↦ -t) (fun _ _ hab ↦ neg_le_neg hab) v

/-- Nonpositive homogeneous scaling of `oddMedian` on `ℝ`: for `c ≤ 0`, multiplying every entry
by `c` also scales the median by `c`. -/
theorem oddMedian_const_mul_of_nonpos {c : ℝ} (hc : c ≤ 0) (v : Fin (2 * m + 1) → ℝ) :
    oddMedian (fun j ↦ c * v j) = c * oddMedian v :=
  oddMedian_comp_antitone (f := fun t ↦ c * t)
    (fun _ _ hab ↦ mul_le_mul_of_nonpos_left hab hc) v

/-- Unrestricted scalar equivariance of `oddMedian` on `ℝ` for every `c : ℝ`. -/
@[simp]
theorem oddMedian_const_mul_real (c : ℝ) (v : Fin (2 * m + 1) → ℝ) :
    oddMedian (fun j ↦ c * v j) = c * oddMedian v := by
  rcases le_total 0 c with hc | hc
  · exact oddMedian_const_mul hc v
  · exact oddMedian_const_mul_of_nonpos hc v

/-- **$\ell_\infty$ $1$-Lipschitz non-expansiveness of `oddMedian`**: the absolute difference
between the medians of `u` and `v` is bounded by the maximum entrywise discrepancy
`max_j |u j - v j|`. -/
theorem abs_oddMedian_sub_le (u v : Fin (2 * m + 1) → ℝ) :
    |oddMedian u - oddMedian v| ≤
      Finset.univ.sup' Finset.univ_nonempty fun j ↦ |u j - v j| := by
  set M : ℝ := Finset.univ.sup' Finset.univ_nonempty fun j ↦ |u j - v j|
  have h1 : oddMedian u ≤ oddMedian v + M := by
    rw [← oddMedian_add_const v M]
    refine oddMedian_monotone fun j ↦ ?_
    have hj : |u j - v j| ≤ M :=
      Finset.le_sup' (fun k ↦ |u k - v k|) (Finset.mem_univ j)
    linarith [(abs_le.mp hj).2]
  have h2 : oddMedian v ≤ oddMedian u + M := by
    rw [← oddMedian_add_const u M]
    refine oddMedian_monotone fun j ↦ ?_
    have hj : |u j - v j| ≤ M :=
      Finset.le_sup' (fun k ↦ |u k - v k|) (Finset.mem_univ j)
    linarith [(abs_le.mp hj).1]
  exact abs_sub_le_iff.mpr ⟨by linarith, by linarith⟩

end RealOddMedian

/-! ### 3. One-Dimensional Discrete and Continuous Spatial Median Filters -/

section SpatialFilters

variable {α : Type*} [LinearOrder α]

/-- **One-dimensional bi-infinite discrete median filter** of half-window radius `m : ℕ` on an
integer-indexed sequence `x : ℤ → α`, replacing `x i` with the median over `[i - m, i + m]`. -/
def discreteMedianFilter (m : ℕ) (x : ℤ → α) (i : ℤ) : α :=
  oddMedian (fun j : Fin (2 * m + 1) ↦ x (i - (m : ℤ) + (j : ℤ)))

/-- Definitional unfolding of `NumericalAnalysis.discreteMedianFilter`. -/
theorem discreteMedianFilter_def (m : ℕ) (x : ℤ → α) (i : ℤ) :
    discreteMedianFilter m x i =
      oddMedian (fun j : Fin (2 * m + 1) ↦ x (i - (m : ℤ) + (j : ℤ))) :=
  rfl

/-- At radius `m = 0`, `discreteMedianFilter 0 x` is the identity on `ℤ → α`. -/
@[simp, grind =]
theorem discreteMedianFilter_zero (x : ℤ → α) (i : ℤ) :
    discreteMedianFilter 0 x i = x i := by
  simp [discreteMedianFilter_def]

/-- `discreteMedianFilter` preserves constant sequences. -/
@[simp]
theorem discreteMedianFilter_const (m : ℕ) (c : α) (i : ℤ) :
    discreteMedianFilter m (fun _ ↦ c) i = c :=
  rfl

/-- Pointwise monotonicity of `discreteMedianFilter`. -/
theorem discreteMedianFilter_monotone (m : ℕ) {x y : ℤ → α} (h : ∀ k, x k ≤ y k) (i : ℤ) :
    discreteMedianFilter m x i ≤ discreteMedianFilter m y i :=
  oddMedian_monotone fun j ↦ h (i - (m : ℤ) + (j : ℤ))

/-- Interval invariance of `discreteMedianFilter`. -/
theorem discreteMedianFilter_mem_Icc (m : ℕ) {a b : α} {x : ℤ → α}
    (hx : ∀ k, x k ∈ Set.Icc a b) (i : ℤ) :
    discreteMedianFilter m x i ∈ Set.Icc a b :=
  oddMedian_mem_Icc fun j ↦ hx (i - (m : ℤ) + (j : ℤ))

/-- **Boundary-guarded finite-vector median filter** on `x : Fin N → α`: on interior indices
satisfying `m ≤ i.1` and `i.1 + m < N`, it computes the `(2 * m + 1)`-point median over
`x ⟨i.1 - m + j.1, _⟩`, while leaving boundary indices within distance `< m` of `0` or `N - 1`
unfiltered as `x i`. -/
def finMedianFilter {N : ℕ} (m : ℕ) (x : Fin N → α) (i : Fin N) : α :=
  if h : m ≤ i.val ∧ i.val + m < N then
    oddMedian (fun j : Fin (2 * m + 1) ↦ x ⟨i.val - m + j.val, by omega⟩)
  else
    x i

/-- Definitional unfolding of `NumericalAnalysis.finMedianFilter`. -/
theorem finMedianFilter_def {N : ℕ} (m : ℕ) (x : Fin N → α) (i : Fin N) :
    finMedianFilter m x i =
      if h : m ≤ i.val ∧ i.val + m < N then
        oddMedian (fun j : Fin (2 * m + 1) ↦ x ⟨i.val - m + j.val, by omega⟩)
      else
        x i :=
  rfl

/-- At radius `m = 0`, `finMedianFilter 0 x` is the identity on `Fin N → α`. -/
@[simp, grind =]
theorem finMedianFilter_zero {N : ℕ} (x : Fin N → α) (i : Fin N) :
    finMedianFilter 0 x i = x i := by
  rw [finMedianFilter_def]
  simp [i.isLt]

/-- On constant finite vectors, `finMedianFilter` returns the constant everywhere. -/
@[simp]
theorem finMedianFilter_const {N : ℕ} (m : ℕ) (c : α) (i : Fin N) :
    finMedianFilter m (fun _ : Fin N ↦ c) i = c := by
  rw [finMedianFilter_def]
  split_ifs <;> simp

/-- Boundary preservation: when `i` is not an interior node (`¬ (m ≤ i.1 ∧ i.1 + m < N)`),
`finMedianFilter m x i` leaves `x i` unchanged. -/
theorem finMedianFilter_of_not_interior {N : ℕ} (m : ℕ) (x : Fin N → α) (i : Fin N)
    (hi : ¬ (m ≤ i.val ∧ i.val + m < N)) :
    finMedianFilter m x i = x i := by
  rw [finMedianFilter_def]
  simp [hi]

/-- Interior agreement with `discreteMedianFilter`: whenever `X : ℤ → α` extends `x : Fin N → α`
on `{0, …, N - 1}` and `i : Fin N` is an interior index (`m ≤ i.1 ∧ i.1 + m < N`),
`finMedianFilter m x i` coincides with `discreteMedianFilter m X (i.1 : ℤ)`. -/
theorem finMedianFilter_eq_discreteMedianFilter {N : ℕ} (m : ℕ) (x : Fin N → α) (X : ℤ → α)
    (hX : ∀ k : Fin N, X (k.val : ℤ) = x k) (i : Fin N) (hi : m ≤ i.val ∧ i.val + m < N) :
    finMedianFilter m x i = discreteMedianFilter m X (i.val : ℤ) := by
  rw [finMedianFilter_def, discreteMedianFilter_def]
  simp only [hi, and_self, ↓reduceDIte]
  congr 1
  ext j
  have hj : ((i.val - m + j.val : ℕ) : ℤ) = (i.val : ℤ) - (m : ℤ) + (j.val : ℤ) := by omega
  rw [← hX ⟨i.val - m + j.val, by omega⟩, hj]

/-- **One-dimensional continuous-space median filter** at fixed time `t : ℝ` and spatial stencil
spacing `h : ℝ`, replacing `u x t` by the median of
`u (x - m h, t), …, u (x, t), …, u (x + m h, t)`. -/
def spatialMedianFilter (m : ℕ) (h : ℝ) (u : ℝ → ℝ → α) (x t : ℝ) : α :=
  oddMedian (fun j : Fin (2 * m + 1) ↦ u (x + (((j : ℕ) : ℤ) - (m : ℤ) : ℝ) * h) t)

/-- Definitional unfolding of `NumericalAnalysis.spatialMedianFilter`. -/
theorem spatialMedianFilter_def (m : ℕ) (h : ℝ) (u : ℝ → ℝ → α) (x t : ℝ) :
    spatialMedianFilter m h u x t =
      oddMedian (fun j : Fin (2 * m + 1) ↦ u (x + (((j : ℕ) : ℤ) - (m : ℤ) : ℝ) * h) t) :=
  rfl

/-- At window radius `m = 0`, `spatialMedianFilter` reproduces `u x t` identically. -/
@[simp, grind =]
theorem spatialMedianFilter_zero (h : ℝ) (u : ℝ → ℝ → α) (x t : ℝ) :
    spatialMedianFilter 0 h u x t = u x t := by
  simp [spatialMedianFilter_def]

/-- At zero spatial step `h = 0`, `spatialMedianFilter m 0 u x t = u x t`. -/
@[simp, grind =]
theorem spatialMedianFilter_zero_step (m : ℕ) (u : ℝ → ℝ → α) (x t : ℝ) :
    spatialMedianFilter m 0 u x t = u x t := by
  simp [spatialMedianFilter_def]

/-- `spatialMedianFilter` preserves spatially constant fields at time `t`. -/
@[simp]
theorem spatialMedianFilter_const (m : ℕ) (h : ℝ) (c : α) (x t : ℝ) :
    spatialMedianFilter m h (fun _ _ ↦ c) x t = c :=
  rfl

/-- Range invariance of `spatialMedianFilter`: if `u y t ∈ Set.Icc a b` across the spatial slice
at time `t`, then `spatialMedianFilter m h u x t ∈ Set.Icc a b`. -/
theorem spatialMedianFilter_mem_Icc (m : ℕ) (h : ℝ) {a b : α} {u : ℝ → ℝ → α} {t : ℝ}
    (hu : ∀ y, u y t ∈ Set.Icc a b) (x : ℝ) :
    spatialMedianFilter m h u x t ∈ Set.Icc a b :=
  oddMedian_mem_Icc fun j ↦ hu (x + (((j : ℕ) : ℤ) - (m : ℤ) : ℝ) * h)

/-- Spatial monotonicity of `spatialMedianFilter`: if `u y t ≤ v y t` for all `y : ℝ` at fixed
time `t`, then `spatialMedianFilter m h u x t ≤ spatialMedianFilter m h v x t`. -/
theorem spatialMedianFilter_monotone (m : ℕ) (h : ℝ) {u v : ℝ → ℝ → α} {t : ℝ}
    (huv : ∀ y, u y t ≤ v y t) (x : ℝ) :
    spatialMedianFilter m h u x t ≤ spatialMedianFilter m h v x t :=
  oddMedian_monotone fun j ↦ huv (x + (((j : ℕ) : ℤ) - (m : ℤ) : ℝ) * h)

end SpatialFilters

section RealSpatialFilters

/-- **Uniform $1$-Lipschitz stability of `spatialMedianFilter`** on real-valued fields: at fixed
time `t`, the pointwise discrepancy between `spatialMedianFilter m h u x t` and
`spatialMedianFilter m h v x t` is bounded by the stencil $\ell_\infty$ discrepancy. -/
theorem abs_spatialMedianFilter_sub_le (m : ℕ) (h : ℝ) (u v : ℝ → ℝ → ℝ) (x t : ℝ) :
    |spatialMedianFilter m h u x t - spatialMedianFilter m h v x t| ≤
      Finset.univ.sup' Finset.univ_nonempty
        fun j : Fin (2 * m + 1) ↦
          |u (x + (((j : ℕ) : ℤ) - (m : ℤ) : ℝ) * h) t -
            v (x + (((j : ℕ) : ℤ) - (m : ℤ) : ℝ) * h) t| :=
  abs_oddMedian_sub_le _ _

/-- Uniform-bound corollary for `spatialMedianFilter`: if `|u y t - v y t| ≤ ε` for all `y : ℝ`,
then `|spatialMedianFilter m h u x t - spatialMedianFilter m h v x t| ≤ ε` for all `x : ℝ`. -/
theorem abs_spatialMedianFilter_sub_le_of_forall_le (m : ℕ) (h : ℝ) {u v : ℝ → ℝ → ℝ}
    {t ε : ℝ} (hε : ∀ y, |u y t - v y t| ≤ ε) (x : ℝ) :
    |spatialMedianFilter m h u x t - spatialMedianFilter m h v x t| ≤ ε :=
  (abs_spatialMedianFilter_sub_le m h u v x t).trans
    (Finset.sup'_le Finset.univ_nonempty _ fun j _ ↦
      hε (x + (((j : ℕ) : ℤ) - (m : ℤ) : ℝ) * h))

/-- Uniform-bound corollary for `discreteMedianFilter` on `ℤ → ℝ`. -/
theorem abs_discreteMedianFilter_sub_le (m : ℕ) (x y : ℤ → ℝ) (i : ℤ) :
    |discreteMedianFilter m x i - discreteMedianFilter m y i| ≤
      Finset.univ.sup' Finset.univ_nonempty
        fun j : Fin (2 * m + 1) ↦ |x (i - (m : ℤ) + (j : ℤ)) - y (i - (m : ℤ) + (j : ℤ))| :=
  abs_oddMedian_sub_le _ _

end RealSpatialFilters

/-! ### 4. Step-Edge Preservation, Local Plateaus, and Impulsive Noise Erasure -/

section StepAndImpulse

variable {α : Type*} [LinearOrder α]

/-- **Exact discrete step-edge preservation**: for any jump location `i₀ : ℤ` and arbitrary left
and right states `a b : α` (whether `a ≤ b` or `b ≤ a`), the discrete median filter preserves the
Heaviside step profile `fun i ↦ if i ≤ i₀ then a else b` identically at every `i : ℤ`. -/
theorem discreteMedianFilter_heaviside_eq (m : ℕ) (i₀ : ℤ) (a b : α) (i : ℤ) :
    discreteMedianFilter m (fun k ↦ if k ≤ i₀ then a else b) i =
      if i ≤ i₀ then a else b := by
  classical
  rw [discreteMedianFilter_def]
  set v : Fin (2 * m + 1) → α :=
    fun j ↦ if i - (m : ℤ) + (j : ℤ) ≤ i₀ then a else b
  rcases le_total a b with hab | hba
  · have hv : Monotone v := by
      intro j₁ j₂ hj
      dsimp only [v]
      have hjz : (j₁.val : ℤ) ≤ (j₂.val : ℤ) := Nat.cast_le.mpr hj
      split_ifs with h₁ h₂
      · exact le_rfl
      · exact hab
      · omega
      · exact le_rfl
    rw [oddMedian_of_monotone hv]
    dsimp only [v]
    have hmid : i - (m : ℤ) + ((⟨m, by omega⟩ : Fin (2 * m + 1)) : ℤ) = i := by simp
    rw [hmid]
  · have hv : Antitone v := by
      intro j₁ j₂ hj
      dsimp only [v]
      have hjz : (j₁.val : ℤ) ≤ (j₂.val : ℤ) := Nat.cast_le.mpr hj
      split_ifs with h₁ h₂
      · exact le_rfl
      · omega
      · exact hba
      · exact le_rfl
    rw [oddMedian_of_antitone hv]
    dsimp only [v]
    have hmid : i - (m : ℤ) + ((⟨m, by omega⟩ : Fin (2 * m + 1)) : ℤ) = i := by simp
    rw [hmid]

/-- **Exact continuous step-edge preservation**: for any nonnegative spatial step `0 ≤ h`, shock
location `x₀ : ℝ`, and arbitrary states `a b : α`, `spatialMedianFilter m h` preserves the spatial
step profile `fun x _ ↦ if x ≤ x₀ then a else b` identically at every `(x, t) : ℝ × ℝ` without
numerical smearing or Gibbs overshoot. -/
theorem spatialMedianFilter_heaviside_eq (m : ℕ) {h : ℝ} (hh : 0 ≤ h)
    (x₀ : ℝ) (a b : α) (x t : ℝ) :
    spatialMedianFilter m h (fun y _ ↦ if y ≤ x₀ then a else b) x t =
      if x ≤ x₀ then a else b := by
  classical
  rw [spatialMedianFilter_def]
  set v : Fin (2 * m + 1) → α :=
    fun j ↦ if x + (((j : ℕ) : ℤ) - (m : ℤ) : ℝ) * h ≤ x₀ then a else b
  have node_mono :
      Monotone (fun j : Fin (2 * m + 1) ↦ x + (((j : ℕ) : ℤ) - (m : ℤ) : ℝ) * h) := by
    intro j₁ j₂ hj
    have hjr : ((((j₁ : ℕ) : ℤ) - (m : ℤ) : ℝ)) ≤ (((j₂ : ℕ) : ℤ) - (m : ℤ) : ℝ) := by
      have hj₁₂ : (j₁ : ℕ) ≤ (j₂ : ℕ) := hj
      have hcast1 : ((((j₁ : ℕ) : ℤ) - (m : ℤ) : ℝ)) = (j₁ : ℝ) - (m : ℝ) := by push_cast; rfl
      have hcast2 : ((((j₂ : ℕ) : ℤ) - (m : ℤ) : ℝ)) = (j₂ : ℝ) - (m : ℝ) := by push_cast; rfl
      rw [hcast1, hcast2]
      exact sub_le_sub_right (Nat.cast_le.mpr hj₁₂) (m : ℝ)
    exact add_le_add_right (mul_le_mul_of_nonneg_right hjr hh) x
  rcases le_total a b with hab | hba
  · have hv : Monotone v := by
      intro j₁ j₂ hj
      dsimp only [v]
      have hle := node_mono hj
      split_ifs with h₁ h₂
      · exact le_rfl
      · exact hab
      · linarith
      · exact le_rfl
    rw [oddMedian_of_monotone hv]
    dsimp only [v]
    simp
  · have hv : Antitone v := by
      intro j₁ j₂ hj
      dsimp only [v]
      have hle := node_mono hj
      split_ifs with h₁ h₂
      · exact le_rfl
      · linarith
      · exact hba
      · exact le_rfl
    rw [oddMedian_of_antitone hv]
    dsimp only [v]
    simp

private lemma card_fin_gt_mid (m : ℕ) :
    (Finset.univ.filter fun j : Fin (2 * m + 1) ↦ m < j.val).card = m := by
  have hpart := Finset.card_filter_add_card_filter_not
    (s := (Finset.univ : Finset (Fin (2 * m + 1)))) (p := fun j : Fin (2 * m + 1) ↦ j.val ≤ m)
  have hle_eq : (Finset.univ.filter fun j : Fin (2 * m + 1) ↦ j.val ≤ m) =
      Finset.Iic ⟨m, by omega⟩ := by
    ext j; simp [Fin.le_def]
  simp only [hle_eq, Fin.card_Iic, Finset.card_univ, Fintype.card_fin, not_le] at hpart
  omega

private lemma card_fin_lt_mid (m : ℕ) :
    (Finset.univ.filter fun j : Fin (2 * m + 1) ↦ j.val < m).card = m := by
  have hlt_eq : (Finset.univ.filter fun j : Fin (2 * m + 1) ↦ j.val < m) =
      Finset.Iio ⟨m, by omega⟩ := by
    ext j; simp [Fin.lt_def]
  simp [hlt_eq]

/-- **Local discrete plateau preservation**: if `x : ℤ → α` is constant on either the left half
window `[i - m, i]` or the right half window `[i, i + m]`, then
`discreteMedianFilter m x i = x i`. This guarantees exact preservation of multi-step piecewise
constant profiles whenever consecutive jumps are separated by at least `m + 1` grid nodes. -/
theorem discreteMedianFilter_plateau_eq (m : ℕ) (x : ℤ → α) (i : ℤ)
    (hplat : (∀ k : ℤ, i - (m : ℤ) ≤ k → k ≤ i → x k = x i) ∨
      (∀ k : ℤ, i ≤ k → k ≤ i + (m : ℤ) → x k = x i)) :
    discreteMedianFilter m x i = x i := by
  classical
  rw [discreteMedianFilter_def]
  apply oddMedian_eq_of_card_ne_le
  rcases hplat with hleft | hright
  · have hsub : (Finset.univ.filter fun j : Fin (2 * m + 1) ↦
        x (i - (m : ℤ) + (j : ℤ)) ≠ x i) ⊆
        Finset.univ.filter fun j : Fin (2 * m + 1) ↦ m < j.val := by
      intro j hj
      simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hj ⊢
      by_contra hle
      exact hj (hleft (i - (m : ℤ) + (j.val : ℤ)) (by omega) (by omega))
    exact (Finset.card_le_card hsub).trans (card_fin_gt_mid m).le
  · have hsub : (Finset.univ.filter fun j : Fin (2 * m + 1) ↦
        x (i - (m : ℤ) + (j : ℤ)) ≠ x i) ⊆
        Finset.univ.filter fun j : Fin (2 * m + 1) ↦ j.val < m := by
      intro j hj
      simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hj ⊢
      by_contra hge
      exact hj (hright (i - (m : ℤ) + (j.val : ℤ)) (by omega) (by omega))
    exact (Finset.card_le_card hsub).trans (card_fin_lt_mid m).le

/-- **Local continuous plateau preservation**: for `0 ≤ h`, if `u (·, t)` equals `u x t` on either
`Set.Icc (x - m * h) x` or `Set.Icc x (x + m * h)`, then `spatialMedianFilter m h u x t = u x t`. -/
theorem spatialMedianFilter_plateau_eq (m : ℕ) {h : ℝ} (hh : 0 ≤ h)
    (u : ℝ → ℝ → α) (x t : ℝ)
    (hplat : (∀ y ∈ Set.Icc (x - (m : ℝ) * h) x, u y t = u x t) ∨
      (∀ y ∈ Set.Icc x (x + (m : ℝ) * h), u y t = u x t)) :
    spatialMedianFilter m h u x t = u x t := by
  classical
  rw [spatialMedianFilter_def]
  apply oddMedian_eq_of_card_ne_le
  rcases hplat with hleft | hright
  · have hsub : (Finset.univ.filter fun j : Fin (2 * m + 1) ↦
        u (x + (((j : ℕ) : ℤ) - (m : ℤ) : ℝ) * h) t ≠ u x t) ⊆
        Finset.univ.filter fun j : Fin (2 * m + 1) ↦ m < j.val := by
      intro j hj
      simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hj ⊢
      by_contra hle
      push Not at hle
      have hj0 : (0 : ℝ) ≤ (j.val : ℝ) := Nat.cast_nonneg j.val
      have hjm : (j.val : ℝ) ≤ (m : ℝ) := Nat.cast_le.mpr hle
      have hcast : ((((j : ℕ) : ℤ) - (m : ℤ) : ℝ)) = (j.val : ℝ) - (m : ℝ) := by push_cast; rfl
      have hmem : x + (((j : ℕ) : ℤ) - (m : ℤ) : ℝ) * h ∈ Set.Icc (x - (m : ℝ) * h) x := by
        rw [hcast]
        exact ⟨by nlinarith, by nlinarith⟩
      exact hj (hleft _ hmem)
    exact (Finset.card_le_card hsub).trans (card_fin_gt_mid m).le
  · have hsub : (Finset.univ.filter fun j : Fin (2 * m + 1) ↦
        u (x + (((j : ℕ) : ℤ) - (m : ℤ) : ℝ) * h) t ≠ u x t) ⊆
        Finset.univ.filter fun j : Fin (2 * m + 1) ↦ j.val < m := by
      intro j hj
      simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hj ⊢
      by_contra hge
      push Not at hge
      have hjm1 : (m : ℝ) ≤ (j.val : ℝ) := Nat.cast_le.mpr hge
      have hjm2 : (j.val : ℝ) ≤ 2 * (m : ℝ) := by
        have hj2 : j.val ≤ 2 * m := by omega
        exact_mod_cast hj2
      have hcast : ((((j : ℕ) : ℤ) - (m : ℤ) : ℝ)) = (j.val : ℝ) - (m : ℝ) := by push_cast; rfl
      have hmem : x + (((j : ℕ) : ℤ) - (m : ℤ) : ℝ) * h ∈ Set.Icc x (x + (m : ℝ) * h) := by
        rw [hcast]
        exact ⟨by nlinarith, by nlinarith⟩
      exact hj (hright _ hmem)
    exact (Finset.card_le_card hsub).trans (card_fin_lt_mid m).le

/-- **Discrete impulse-spike erasure**: if `x : ℤ → α` differs from a constant background `c` on
a finite spike set `S : Finset ℤ` of cardinality `S.card ≤ m` (in particular, any contiguous pulse
of width `≤ m`), then `discreteMedianFilter m x i = c` identically for **every** `i : ℤ`. -/
theorem discreteMedianFilter_impulse_erasure (m : ℕ) {c : α} {x : ℤ → α} (S : Finset ℤ)
    (hS_card : S.card ≤ m) (hx : ∀ k : ℤ, k ∉ S → x k = c) (i : ℤ) :
    discreteMedianFilter m x i = c := by
  classical
  rw [discreteMedianFilter_def]
  apply oddMedian_eq_of_card_ne_le
  let emb : Fin (2 * m + 1) ↪ ℤ :=
    ⟨fun j ↦ i - (m : ℤ) + (j.val : ℤ), fun j₁ j₂ heq ↦ by
      dsimp only at heq
      have hj : (j₁.val : ℤ) = (j₂.val : ℤ) := by linarith
      exact Fin.ext (Nat.cast_injective hj)⟩
  have hsub : (Finset.univ.filter fun j : Fin (2 * m + 1) ↦
      x (i - (m : ℤ) + (j : ℤ)) ≠ c).map emb ⊆ S := by
    intro k hk
    rcases Finset.mem_map.mp hk with ⟨j, hj, rfl⟩
    simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hj
    by_contra hkS
    exact hj (hx (emb j) hkS)
  have hmap_card : ((Finset.univ.filter fun j : Fin (2 * m + 1) ↦
      x (i - (m : ℤ) + (j : ℤ)) ≠ c).map emb).card ≤ S.card :=
    Finset.card_le_card hsub
  rw [Finset.card_map] at hmap_card
  exact hmap_card.trans hS_card

/-- **Continuous spatial impulse-spike erasure**: for any step `h : ℝ`, if `u (·, t)` equals `c`
outside an interval `Set.Icc a b` of width `b - a < (m : ℝ) * |h|` (so `m ≥ 1`, `h ≠ 0`, and at
most `m` stencil nodes can fall inside `Set.Icc a b`), then `spatialMedianFilter m h u x t = c`
identically at every `x : ℝ`. -/
theorem spatialMedianFilter_impulse_erasure (m : ℕ) (h : ℝ)
    {c : α} {u : ℝ → ℝ → α} {t a b : ℝ} (hab : b - a < (m : ℝ) * |h|)
    (hu : ∀ y, y ∉ Set.Icc a b → u y t = c) (x : ℝ) :
    spatialMedianFilter m h u x t = c := by
  classical
  rw [spatialMedianFilter_def]
  apply oddMedian_eq_of_card_ne_le
  set B : Finset (Fin (2 * m + 1)) :=
    Finset.univ.filter fun j : Fin (2 * m + 1) ↦
      u (x + (((j : ℕ) : ℤ) - (m : ℤ) : ℝ) * h) t ≠ c
  by_contra hgt
  push Not at hgt
  have hB_nonempty : B.Nonempty := Finset.card_pos.mp (by omega)
  let j_min : Fin (2 * m + 1) := B.min' hB_nonempty
  let j_max : Fin (2 * m + 1) := B.max' hB_nonempty
  have hj_min_mem : j_min ∈ B := Finset.min'_mem B hB_nonempty
  have hj_max_mem : j_max ∈ B := Finset.max'_mem B hB_nonempty
  have hsub_Icc : B ⊆ Finset.Icc j_min j_max := fun j hj ↦
    Finset.mem_Icc.mpr ⟨Finset.min'_le B j hj, Finset.le_max' B j hj⟩
  have hcard_Icc : B.card ≤ (Finset.Icc j_min j_max).card := Finset.card_le_card hsub_Icc
  rw [Fin.card_Icc] at hcard_Icc
  have hj_le : j_min.val + m ≤ j_max.val := by omega
  have hmem_Icc : ∀ j ∈ B, x + (((j : ℕ) : ℤ) - (m : ℤ) : ℝ) * h ∈ Set.Icc a b := by
    intro j hj
    have hne : u (x + (((j : ℕ) : ℤ) - (m : ℤ) : ℝ) * h) t ≠ c := (Finset.mem_filter.mp hj).2
    by_contra hnot
    exact hne (hu _ hnot)
  have hmin_ab := hmem_Icc j_min hj_min_mem
  have hmax_ab := hmem_Icc j_max hj_max_mem
  have hspan_nat : (m : ℝ) ≤ (j_max.val : ℝ) - (j_min.val : ℝ) := by
    have : (j_min.val : ℝ) + (m : ℝ) ≤ (j_max.val : ℝ) := by exact_mod_cast hj_le
    linarith
  have hdiff_eq :
      |(x + (((j_max : ℕ) : ℤ) - (m : ℤ) : ℝ) * h) -
        (x + (((j_min : ℕ) : ℤ) - (m : ℤ) : ℝ) * h)| =
        ((j_max.val : ℝ) - (j_min.val : ℝ)) * |h| := by
    have hsub_eq : (x + (((j_max : ℕ) : ℤ) - (m : ℤ) : ℝ) * h) -
        (x + (((j_min : ℕ) : ℤ) - (m : ℤ) : ℝ) * h) =
        ((j_max.val : ℝ) - (j_min.val : ℝ)) * h := by push_cast; ring
    rw [hsub_eq, abs_mul, abs_of_nonneg (by linarith)]
  have habs_le :
      |(x + (((j_max : ℕ) : ℤ) - (m : ℤ) : ℝ) * h) -
        (x + (((j_min : ℕ) : ℤ) - (m : ℤ) : ℝ) * h)| ≤ b - a := by
    rw [abs_sub_le_iff]
    exact ⟨by linarith [hmax_ab.2, hmin_ab.1], by linarith [hmin_ab.2, hmax_ab.1]⟩
  have hm_le : (m : ℝ) * |h| ≤ ((j_max.val : ℝ) - (j_min.val : ℝ)) * |h| :=
    mul_le_mul_of_nonneg_right hspan_nat (abs_nonneg h)
  linarith

/-! ### 5. Concrete `m = 1` Three-Point Window Formula and Benchmark Witnesses -/

private lemma card_fin3_le_one_of_not_all {p : Fin 3 → Prop} [DecidablePred p]
    (h01 : ¬ (p 0 ∧ p 1)) (h02 : ¬ (p 0 ∧ p 2)) (h12 : ¬ (p 1 ∧ p 2)) :
    (Finset.univ.filter p).card ≤ 1 := by
  rw [Finset.card_le_one]
  intro i hi j hj
  simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hi hj
  fin_cases i <;> fin_cases j
  · rfl
  · exact False.elim (h01 ⟨hi, hj⟩)
  · exact False.elim (h02 ⟨hi, hj⟩)
  · exact False.elim (h01 ⟨hj, hi⟩)
  · rfl
  · exact False.elim (h12 ⟨hi, hj⟩)
  · exact False.elim (h02 ⟨hj, hi⟩)
  · exact False.elim (h12 ⟨hj, hi⟩)
  · rfl

/-- Closed-form lattice expression for the three-point (`m = 1`) median:
`oddMedian (m := 1) ![a, b, c] = max (min a b) (min (max a b) c)`. -/
theorem oddMedian_fin_three (a b c : α) :
    oddMedian (m := 1) ![a, b, c] = max (min a b) (min (max a b) c) := by
  classical
  rw [oddMedian_eq_iff]
  set μ := max (min a b) (min (max a b) c)
  have hmin_le_max : min a b ≤ max a b := (min_le_left a b).trans (le_max_left a b)
  rcases le_total c (min a b) with hc1 | hc1
  · have hμ : μ = min a b := by
      dsimp only [μ]
      rw [min_eq_right (hc1.trans hmin_le_max), max_eq_left hc1]
    rw [hμ]
    refine ⟨card_fin3_le_one_of_not_all ?_ ?_ ?_, card_fin3_le_one_of_not_all ?_ ?_ ?_⟩
    · rintro ⟨h0, _⟩; exact not_lt_of_ge (min_le_left a b) h0
    · rintro ⟨h0, _⟩; exact not_lt_of_ge (min_le_left a b) h0
    · rintro ⟨h1, _⟩; exact not_lt_of_ge (min_le_right a b) h1
    · rintro ⟨h0, h1⟩
      change min a b < a at h0
      change min a b < b at h1
      rcases min_cases a b with ⟨heq, _⟩ | ⟨heq, _⟩
      · rw [heq] at h0; exact lt_irrefl a h0
      · rw [heq] at h1; exact lt_irrefl b h1
    · rintro ⟨_, h2⟩; exact not_lt_of_ge hc1 h2
    · rintro ⟨_, h2⟩; exact not_lt_of_ge hc1 h2
  · rcases le_total c (max a b) with hc2 | hc2
    · have hμ : μ = c := by
        dsimp only [μ]
        rw [min_eq_right hc2, max_eq_right hc1]
      rw [hμ]
      refine ⟨card_fin3_le_one_of_not_all ?_ ?_ ?_, card_fin3_le_one_of_not_all ?_ ?_ ?_⟩
      · rintro ⟨h0, h1⟩
        have hlt : max a b < c := max_lt h0 h1
        exact not_lt_of_ge hc2 hlt
      · rintro ⟨_, h2⟩; exact lt_irrefl c h2
      · rintro ⟨_, h2⟩; exact lt_irrefl c h2
      · rintro ⟨h0, h1⟩
        have hgt : c < min a b := lt_min h0 h1
        exact not_lt_of_ge hc1 hgt
      · rintro ⟨_, h2⟩; exact lt_irrefl c h2
      · rintro ⟨_, h2⟩; exact lt_irrefl c h2
    · have hμ : μ = max a b := by
        dsimp only [μ]
        rw [min_eq_left hc2, max_eq_right hmin_le_max]
      rw [hμ]
      refine ⟨card_fin3_le_one_of_not_all ?_ ?_ ?_, card_fin3_le_one_of_not_all ?_ ?_ ?_⟩
      · rintro ⟨h0, h1⟩
        change a < max a b at h0
        change b < max a b at h1
        rcases max_cases a b with ⟨heq, _⟩ | ⟨heq, _⟩
        · rw [heq] at h0; exact lt_irrefl a h0
        · rw [heq] at h1; exact lt_irrefl b h1
      · rintro ⟨_, h2⟩; exact not_lt_of_ge hc2 h2
      · rintro ⟨_, h2⟩; exact not_lt_of_ge hc2 h2
      · rintro ⟨h0, _⟩; exact not_lt_of_ge (le_max_left a b) h0
      · rintro ⟨h0, _⟩; exact not_lt_of_ge (le_max_left a b) h0
      · rintro ⟨h1, _⟩; exact not_lt_of_ge (le_max_right a b) h1

end StepAndImpulse

section BenchmarkWitnesses

/-- **Positive `m = 1` witness (single-node impulse erasure)**: any single-node impulse
`fun k ↦ if k = i₀ then c + A else c` of arbitrary amplitude `A : ℝ` on `ℤ` is completely removed
by `discreteMedianFilter 1`, recovering `c` at every `i : ℤ`. -/
theorem discreteMedianFilter_one_singleSpike_erasure (c A : ℝ) (i₀ i : ℤ) :
    discreteMedianFilter 1 (fun k : ℤ ↦ if k = i₀ then c + A else c) i = c := by
  refine discreteMedianFilter_impulse_erasure 1 {i₀} (by simp) (fun k hk ↦ ?_) i
  have hne : k ≠ i₀ := Finset.notMem_singleton.mp hk
  simp [hne]

/-- **Positive `m = 1` witness (two-node plateau preservation)**: a rectangular pulse supported on
two adjacent nodes `{0, 1} ⊆ ℤ` has width `m + 1 = 2` and is preserved identically by
`discreteMedianFilter 1` at every `i : ℤ`. -/
theorem discreteMedianFilter_one_twoNodePlateau_preserved (i : ℤ) :
    discreteMedianFilter 1 (fun k : ℤ ↦ if k = 0 ∨ k = 1 then (1 : ℝ) else 0) i =
      if i = 0 ∨ i = 1 then (1 : ℝ) else 0 := by
  apply discreteMedianFilter_plateau_eq 1
  by_cases hi0 : i ≤ -1
  · left
    intro k hk1 hk2
    have hk : ¬ (k = 0 ∨ k = 1) := by omega
    have hi : ¬ (i = 0 ∨ i = 1) := by omega
    simp [hk, hi]
  · by_cases hi1 : i = 0
    · subst hi1
      right
      intro k hk1 hk2
      have hk : k = 0 ∨ k = 1 := by omega
      simp [hk]
    · by_cases hi2 : i = 1
      · subst hi2
        left
        intro k hk1 hk2
        have hk : k = 0 ∨ k = 1 := by omega
        simp [hk]
      · right
        intro k hk1 hk2
        have hk : ¬ (k = 0 ∨ k = 1) := by omega
        have hi : ¬ (i = 0 ∨ i = 1) := by omega
        simp [hk, hi]

/-- **Negative `m = 1` witness (clipping of a narrow discrete physical feature)**: if the true
physical signal is a genuine narrow pulse `q k = if k = 0 then 1 else 0` of width `1 ≤ m`, then
`discreteMedianFilter 1` clips its peak from `1` down to `0` at `i = 0`, producing unit error. -/
theorem discreteMedianFilter_one_narrowPhysicalSpike_clipped :
    let q : ℤ → ℝ := fun k ↦ if k = 0 then 1 else 0
    discreteMedianFilter 1 q 0 = 0 ∧ q 0 = 1 ∧ |discreteMedianFilter 1 q 0 - q 0| = 1 := by
  dsimp only
  have h0 : discreteMedianFilter 1 (fun k : ℤ ↦ if k = 0 then (1 : ℝ) else 0) 0 = 0 := by
    simpa using discreteMedianFilter_one_singleSpike_erasure 0 1 0 0
  refine ⟨h0, by simp, ?_⟩
  rw [h0]
  norm_num

/-- **Negative `m = 1` witness (clipping of a narrow continuous physical feature)**: for `0 < h`,
if the true spatial profile `w y _ = if y ∈ Set.Icc (-h / 3) (h / 3) then 1 else 0` has genuine
support width `2 h / 3 < h`, then `spatialMedianFilter 1 h` completely clips the peak at `x = 0`
(`spatialMedianFilter 1 h w 0 t = 0` while `w 0 t = 1`). -/
theorem spatialMedianFilter_one_narrowPhysicalSpike_clipped {h : ℝ} (hh : 0 < h) (t : ℝ) :
    let w : ℝ → ℝ → ℝ := fun y _ ↦ if y ∈ Set.Icc (-h / 3) (h / 3) then 1 else 0
    spatialMedianFilter 1 h w 0 t = 0 ∧ w 0 t = 1 ∧
      |spatialMedianFilter 1 h w 0 t - w 0 t| = 1 := by
  dsimp only
  have hwidth : h / 3 - (-h / 3) < ((1 : ℕ) : ℝ) * |h| := by
    rw [Nat.cast_one, abs_of_pos hh]
    linarith
  have hfilt : spatialMedianFilter 1 h
      (fun y _ ↦ if y ∈ Set.Icc (-h / 3) (h / 3) then (1 : ℝ) else 0) 0 t = 0 :=
    spatialMedianFilter_impulse_erasure 1 h hwidth (fun y hy ↦ by simp [hy]) 0
  have hw0 : (if (0 : ℝ) ∈ Set.Icc (-h / 3) (h / 3) then (1 : ℝ) else 0) = 1 := by
    have hmem : (0 : ℝ) ∈ Set.Icc (-h / 3) (h / 3) := ⟨by linarith, by linarith⟩
    simp [hmem]
  refine ⟨hfilt, hw0, ?_⟩
  rw [hfilt, hw0]
  norm_num

end BenchmarkWitnesses

end NumericalAnalysis
