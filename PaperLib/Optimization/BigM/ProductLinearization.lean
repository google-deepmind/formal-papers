module

public import PaperLib.Optimization.BigM.BilinearProduct
public import PaperLib.Optimization.BigM.IntervalIndicator
public import Mathlib.Algebra.BigOperators.Group.Finset.Basic
public import Mathlib.Data.Fintype.Pi

import Mathlib.Algebra.BigOperators.GroupWithZero.Finset
import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Algebra.Order.BigOperators.GroupWithZero.Finset
import Mathlib.Data.Fintype.Fin
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# Fortet, McCormick, and Multilinear Binary-Product Linearizations

Reusable optimization infrastructure for mixed-integer linear programming (MILP) product
linearizations over `ℝ`:

- **Fortet linearization of two binary variables**: `Optimization.IsFortetLinearized`,
  exactness on `{0, 1}` (`Optimization.isFortetLinearized_iff_eq_mul`), uniqueness
  (`Optimization.existsUnique_isFortetLinearized`), implication to `Optimization.IsConjLinearized`,
  and a fractional LP-relaxation gap witness (`Optimization.exists_isFortetLinearized_fractional`).
- **McCormick linearization of a binary and a bounded continuous variable**:
  `Optimization.IsMcCormickLinearized` (factored onto `Optimization.IsBinaryBoxMcCormick` via
  `Optimization.isMcCormickLinearized_iff_isBinaryBoxMcCormick`), exactness
  (`Optimization.isMcCormickLinearized_iff_eq_mul`), uniqueness
  (`Optimization.existsUnique_isMcCormickLinearized`), bound monotonicity, and sharpness
  witnesses (`Optimization.exists_isMcCormickLinearized_fractional`,
  `Optimization.not_isMcCormickLinearized_of_gt_upper`).
- **Generalized Fortet / Adams–Sherali–Forrester multilinear binary products**:
  `Optimization.IsMultiBinaryLinearized`, redundancy of `z ≤ 1` for nonempty `s`
  (`Optimization.isMultiBinaryLinearized_of_nonempty`), exactness for arbitrary `s : Finset ι`
  including `s = ∅` (`Optimization.isMultiBinaryLinearized_iff_eq_prod`), uniqueness, and
  pair specialization (`Optimization.isMultiBinaryLinearized_pair_iff`).
- **Generalized McCormick / Adams–Forrester mixed continuous-binary products**:
  `Optimization.IsMultiMixedLinearized`, exactness for arbitrary `s : Finset ι` including `s = ∅`
  (`Optimization.isMultiMixedLinearized_iff_eq_mul_prod`), uniqueness, singleton reduction to
  McCormick (`Optimization.isMultiMixedLinearized_singleton_iff`), and a fractional gap witness
  (`Optimization.exists_isMultiMixedLinearized_fractional`).
- **Binary multilinear collapse and polynomial expansion**:
  `Optimization.prod_binary_eq_prod_image`, `Optimization.pow_sum_mul_binary`, and
  `Optimization.sum_mul_pow_sum_mul_binary`, reducing arbitrary powers and linear-form products of
  binary variables to linear combinations of squarefree binary monomials.

## References

* Miguel Lejeune, Wenbo Ma, *Drone-Delivery Network for Opioid Overdose -- Nonlinear Integer
  Queueing-Optimization Models and Methods*, arXiv:2206.14340 (2022) (source licensed under CC
  BY 4.0).
-/

public section

namespace Optimization

/-! ### Fortet linearization of two binary variables -/

section Fortet

/-- Three-inequality Fortet linearization of `z = y₁ * y₂` (together with `0 ≤ z`):
`0 ≤ z`, `y₁ + y₂ - 1 ≤ z`, `z ≤ y₁`, and `z ≤ y₂`. -/
@[expose]
def IsFortetLinearized (y₁ y₂ z : ℝ) : Prop :=
  0 ≤ z ∧ y₁ + y₂ - 1 ≤ z ∧ z ≤ y₁ ∧ z ≤ y₂

lemma isFortetLinearized_def (y₁ y₂ z : ℝ) :
    IsFortetLinearized y₁ y₂ z = (0 ≤ z ∧ y₁ + y₂ - 1 ≤ z ∧ z ≤ y₁ ∧ z ≤ y₂) := rfl

@[simp, grind =]
lemma isFortetLinearized_iff (y₁ y₂ z : ℝ) :
    IsFortetLinearized y₁ y₂ z ↔ 0 ≤ z ∧ y₁ + y₂ - 1 ≤ z ∧ z ≤ y₁ ∧ z ≤ y₂ := Iff.rfl

/-- `IsFortetLinearized` is symmetric in its first two arguments. -/
theorem isFortetLinearized_comm {y₁ y₂ z : ℝ} :
    IsFortetLinearized y₁ y₂ z ↔ IsFortetLinearized y₂ y₁ z := by
  simp only [isFortetLinearized_iff]
  constructor <;> rintro ⟨h0, h1, h2, h3⟩ <;> exact ⟨h0, by linarith, h3, h2⟩

/-- Any `z` satisfying `IsFortetLinearized y₁ y₂ z` is nonnegative. -/
theorem IsFortetLinearized.nonneg {y₁ y₂ z : ℝ} (h : IsFortetLinearized y₁ y₂ z) : 0 ≤ z :=
  h.1

/-- Any `z` satisfying `IsFortetLinearized y₁ y₂ z` is at most `y₁`. -/
theorem IsFortetLinearized.le_left {y₁ y₂ z : ℝ} (h : IsFortetLinearized y₁ y₂ z) : z ≤ y₁ :=
  h.2.2.1

/-- Any `z` satisfying `IsFortetLinearized y₁ y₂ z` is at most `y₂`. -/
theorem IsFortetLinearized.le_right {y₁ y₂ z : ℝ} (h : IsFortetLinearized y₁ y₂ z) : z ≤ y₂ :=
  h.2.2.2

/-- If `y₁ ≤ 1` (or symmetrically `y₂ ≤ 1`), then `IsFortetLinearized y₁ y₂ z` implies `z ≤ 1`. -/
theorem IsFortetLinearized.le_one_of_le_one {y₁ y₂ z : ℝ}
    (h : IsFortetLinearized y₁ y₂ z) (hy₁ : y₁ ≤ 1) : z ≤ 1 :=
  h.le_left.trans hy₁

/-- If `y₁ ≤ 1`, then `IsFortetLinearized y₁ y₂ z` places `z` in `[0, 1]`. -/
theorem IsFortetLinearized.mem_Icc_of_le_one {y₁ y₂ z : ℝ}
    (h : IsFortetLinearized y₁ y₂ z) (hy₁ : y₁ ≤ 1) : z ∈ Set.Icc (0 : ℝ) 1 :=
  ⟨h.nonneg, h.le_one_of_le_one hy₁⟩

/-- The Fortet system implies the two-inequality conjunction linearization `IsConjLinearized`. -/
theorem IsFortetLinearized.isConjLinearized {y₁ y₂ z : ℝ} (h : IsFortetLinearized y₁ y₂ z) :
    IsConjLinearized y₁ y₂ z :=
  isConjLinearized_of_fortet h.2.1 h.le_left h.le_right

/-- Exactness of the Fortet linearization: for binary `y₁` and `y₂`, `IsFortetLinearized y₁ y₂ z`
holds if and only if `z = y₁ * y₂` (integrality of `z` is automatic). -/
theorem isFortetLinearized_iff_eq_mul {y₁ y₂ z : ℝ}
    (hy₁ : IsBinary y₁) (hy₂ : IsBinary y₂) :
    IsFortetLinearized y₁ y₂ z ↔ z = y₁ * y₂ := by
  rcases hy₁ with rfl | rfl <;> rcases hy₂ with rfl | rfl <;>
    simp only [isFortetLinearized_iff] <;> norm_num <;>
    exact ⟨fun h ↦ by linarith, fun h ↦ by subst h; norm_num⟩

/-- Any real scalar `z` satisfying `IsFortetLinearized y₁ y₂ z` for binary `y₁, y₂` is itself
binary. -/
theorem IsFortetLinearized.isBinary_of_isBinary {y₁ y₂ z : ℝ}
    (hy₁ : IsBinary y₁) (hy₂ : IsBinary y₂) (h : IsFortetLinearized y₁ y₂ z) :
    IsBinary z := by
  rw [(isFortetLinearized_iff_eq_mul hy₁ hy₂).mp h]
  exact hy₁.mul hy₂

/-- For any binary `y₁, y₂`, there exists a unique `z : ℝ` satisfying
`IsFortetLinearized y₁ y₂ z`, namely `z = y₁ * y₂`. -/
theorem existsUnique_isFortetLinearized {y₁ y₂ : ℝ} (hy₁ : IsBinary y₁) (hy₂ : IsBinary y₂) :
    ∃! z : ℝ, IsFortetLinearized y₁ y₂ z :=
  ⟨y₁ * y₂, (isFortetLinearized_iff_eq_mul hy₁ hy₂).mpr rfl,
    fun _ hz ↦ (isFortetLinearized_iff_eq_mul hy₁ hy₂).mp hz⟩

/-- For binary `y₁, y₂`, the product `y₁ * y₂` always satisfies `IsFortetLinearized y₁ y₂`. -/
theorem isFortetLinearized_mul {y₁ y₂ : ℝ} (hy₁ : IsBinary y₁) (hy₂ : IsBinary y₂) :
    IsFortetLinearized y₁ y₂ (y₁ * y₂) :=
  (isFortetLinearized_iff_eq_mul hy₁ hy₂).mpr rfl

/-- Fractional LP-relaxation gap for Fortet linearization: `(1 / 2, 1 / 2, 0)` satisfies
`IsFortetLinearized` while `0 ≠ (1 / 2) * (1 / 2)`. -/
theorem exists_isFortetLinearized_fractional :
    ∃ y₁ y₂ z : ℝ, 0 ≤ y₁ ∧ y₁ ≤ 1 ∧ 0 ≤ y₂ ∧ y₂ ≤ 1 ∧
      IsFortetLinearized y₁ y₂ z ∧ z ≠ y₁ * y₂ := by
  refine ⟨1 / 2, 1 / 2, 0, ?_⟩
  simp only [isFortetLinearized_iff]
  norm_num

end Fortet

/-! ### McCormick linearization of binary × bounded continuous variables -/

section McCormick

/-- Four-inequality McCormick / Glover linearization of the product `z = y * x` for binary `y` and
bounded continuous `x ∈ [l, u]`, factored onto `IsBinaryBoxMcCormick l u x y z`:
`l * y ≤ z`, `u * (y - 1) + x ≤ z`, `z ≤ u * y`, and `z ≤ l * (y - 1) + x`. -/
@[expose]
def IsMcCormickLinearized (l u y x z : ℝ) : Prop :=
  IsBinaryBoxMcCormick l u x y z

/-- Direct identification with the canonical two-sided binary box McCormick envelope
`IsBinaryBoxMcCormick l u x y z`. -/
theorem isMcCormickLinearized_iff_isBinaryBoxMcCormick (l u y x z : ℝ) :
    IsMcCormickLinearized l u y x z ↔ IsBinaryBoxMcCormick l u x y z := Iff.rfl

@[simp, grind =]
lemma isMcCormickLinearized_iff (l u y x z : ℝ) :
    IsMcCormickLinearized l u y x z ↔
      l * y ≤ z ∧ u * (y - 1) + x ≤ z ∧ z ≤ u * y ∧ z ≤ l * (y - 1) + x := by
  rw [IsMcCormickLinearized, isBinaryBoxMcCormick_iff]
  constructor
  · rintro ⟨h1, h2, h3, h4⟩
    exact ⟨h1, by linarith, h2, by linarith⟩
  · rintro ⟨h1, h2, h3, h4⟩
    exact ⟨h1, h3, by linarith, by linarith⟩

lemma isMcCormickLinearized_def (l u y x z : ℝ) :
    IsMcCormickLinearized l u y x z =
      (l * y ≤ z ∧ u * (y - 1) + x ≤ z ∧ z ≤ u * y ∧ z ≤ l * (y - 1) + x) :=
  propext (isMcCormickLinearized_iff l u y x z)

/-- Exactness of the McCormick linearization: when `y` is binary and `l ≤ x ≤ u`,
`IsMcCormickLinearized l u y x z` holds if and only if `z = y * x`. -/
theorem isMcCormickLinearized_iff_eq_mul {l u y x z : ℝ}
    (hy : IsBinary y) (hl : l ≤ x) (hu : x ≤ u) :
    IsMcCormickLinearized l u y x z ↔ z = y * x := by
  rw [IsMcCormickLinearized, isBinaryBoxMcCormick_iff_eq_mul hl hu hy, mul_comm]

/-- Existence and uniqueness for McCormick linearization when `y` is binary and `l ≤ x ≤ u`. -/
theorem existsUnique_isMcCormickLinearized {l u y x : ℝ}
    (hy : IsBinary y) (hl : l ≤ x) (hu : x ≤ u) :
    ∃! z : ℝ, IsMcCormickLinearized l u y x z :=
  existsUnique_isBinaryBoxMcCormick hl hu hy

/-- For binary `y` and `l ≤ x ≤ u`, `y * x` satisfies `IsMcCormickLinearized l u y x`. -/
theorem isMcCormickLinearized_mul {l u y x : ℝ}
    (hy : IsBinary y) (hl : l ≤ x) (hu : x ≤ u) :
    IsMcCormickLinearized l u y x (y * x) := by
  rw [mul_comm]
  exact isBinaryBoxMcCormick_mul_self hl hu hy.mem_Icc

/-- When the lower bound is `l = 0`, any feasible `z` is nonnegative. -/
theorem IsMcCormickLinearized.nonneg_of_zero {u y x z : ℝ}
    (h : IsMcCormickLinearized 0 u y x z) : 0 ≤ z := by
  simpa using h.1

/-- When `l = 0` and `y ≤ 1`, any feasible `z` with `0 ≤ u` satisfies `z ≤ u`. -/
theorem IsMcCormickLinearized.le_upper_of_zero {u y x z : ℝ}
    (h : IsMcCormickLinearized 0 u y x z) (hu : 0 ≤ u) (hy : y ≤ 1) : z ≤ u :=
  h.2.1.trans (mul_le_of_le_one_right hu hy)

/-- Relaxing the box `[l, u]` to `[l', u']` with `l' ≤ l` and `u ≤ u'` preserves
`IsMcCormickLinearized` whenever `y ∈ [0, 1]`. -/
theorem IsMcCormickLinearized.mono_bounds {l l' u u' y x z : ℝ}
    (h : IsMcCormickLinearized l u y x z) (hy0 : 0 ≤ y) (hy1 : y ≤ 1)
    (hl : l' ≤ l) (hu : u ≤ u') :
    IsMcCormickLinearized l' u' y x z :=
  IsBinaryBoxMcCormick.mono_bounds h hy0 hy1 hl hu

/-- Fractional LP-relaxation gap for McCormick linearization: `(0, 2, 1 / 2, 1, 0)` satisfies
`IsMcCormickLinearized` while `0 ≠ (1 / 2) * 1`. -/
theorem exists_isMcCormickLinearized_fractional :
    ∃ l u y x z : ℝ, l ≤ x ∧ x ≤ u ∧ 0 ≤ y ∧ y ≤ 1 ∧
      IsMcCormickLinearized l u y x z ∧ z ≠ y * x := by
  obtain ⟨x, y, z, hy, hglov, hne⟩ := exists_isGloverBigM_fractional_gap (M := 2) (by norm_num)
  exact ⟨0, 2, y, x, z, hglov.nonneg_left, hglov.le_bigM, hy.1.le, hy.2.le,
    isGloverBigM_iff_isBinaryBoxMcCormick.mp hglov, by rwa [mul_comm]⟩

/-- Sharpness of `x ≤ u`: at `(l, u, y, x) = (0, 1, 1, 2)` with `x > u`, no `z : ℝ` satisfies
`IsMcCormickLinearized 0 1 1 2 z`. -/
theorem not_isMcCormickLinearized_of_gt_upper (z : ℝ) :
    ¬ IsMcCormickLinearized 0 1 1 2 z := fun h ↦
  not_exists_isGloverBigM_of_lt isBinary_one (by norm_num : (1 : ℝ) < 2)
    ⟨z, isGloverBigM_iff_isBinaryBoxMcCormick.mpr h⟩

end McCormick

/-! ### Generalized Fortet / Adams–Sherali–Forrester multilinear binary products -/

section MultiBinary

/-- Generalized Fortet / Adams–Sherali–Forrester linearization of the multilinear binary product
`z = ∏ i ∈ s, y i`:
`0 ≤ z`, `z ≤ 1`, `(∑ i ∈ s, y i) - (s.card : ℝ) + 1 ≤ z`, and `∀ i ∈ s, z ≤ y i`. -/
@[expose]
def IsMultiBinaryLinearized {ι : Type*} (s : Finset ι) (y : ι → ℝ) (z : ℝ) : Prop :=
  0 ≤ z ∧ z ≤ 1 ∧ (∑ i ∈ s, y i) - (s.card : ℝ) + 1 ≤ z ∧ ∀ i ∈ s, z ≤ y i

lemma isMultiBinaryLinearized_def {ι : Type*} (s : Finset ι) (y : ι → ℝ) (z : ℝ) :
    IsMultiBinaryLinearized s y z =
      (0 ≤ z ∧ z ≤ 1 ∧ (∑ i ∈ s, y i) - (s.card : ℝ) + 1 ≤ z ∧ ∀ i ∈ s, z ≤ y i) := rfl

@[simp, grind =]
lemma isMultiBinaryLinearized_iff {ι : Type*} (s : Finset ι) (y : ι → ℝ) (z : ℝ) :
    IsMultiBinaryLinearized s y z ↔
      0 ≤ z ∧ z ≤ 1 ∧ (∑ i ∈ s, y i) - (s.card : ℝ) + 1 ≤ z ∧ ∀ i ∈ s, z ≤ y i := Iff.rfl

/-- When `s` is nonempty and `y i ≤ 1` for all `i ∈ s`, the constraint `z ≤ 1` is redundant:
`0 ≤ z`, `(∑ i ∈ s, y i) - (s.card : ℝ) + 1 ≤ z`, and `∀ i ∈ s, z ≤ y i` imply
`IsMultiBinaryLinearized s y z`. -/
theorem isMultiBinaryLinearized_of_nonempty {ι : Type*} {s : Finset ι} (hs : s.Nonempty)
    {y : ι → ℝ} {z : ℝ} (hy1 : ∀ i ∈ s, y i ≤ 1)
    (hz0 : 0 ≤ z) (hsum : (∑ i ∈ s, y i) - (s.card : ℝ) + 1 ≤ z) (hle : ∀ i ∈ s, z ≤ y i) :
    IsMultiBinaryLinearized s y z := by
  obtain ⟨i₀, hi₀⟩ := hs
  exact ⟨hz0, (hle i₀ hi₀).trans (hy1 i₀ hi₀), hsum, hle⟩

private lemma sum_sub_card_add_one_le_zero_of_exists_zero {ι : Type*} {s : Finset ι} {y : ι → ℝ}
    (hy1 : ∀ i ∈ s, y i ≤ 1) {i₀ : ι} (hi₀ : i₀ ∈ s) (hy₀ : y i₀ = 0) :
    (∑ i ∈ s, y i) - (s.card : ℝ) + 1 ≤ 0 := by
  classical
  have hsplit : ∑ i ∈ s, y i = y i₀ + ∑ i ∈ s.erase i₀, y i :=
    (Finset.add_sum_erase s y hi₀).symm
  have hle : ∑ i ∈ s.erase i₀, y i ≤ ∑ _i ∈ s.erase i₀, (1 : ℝ) :=
    Finset.sum_le_sum fun i hi ↦ hy1 i (Finset.mem_of_mem_erase hi)
  simp only [Finset.sum_const, nsmul_eq_mul, mul_one] at hle
  have hcard : ((s.erase i₀).card : ℝ) = (s.card : ℝ) - 1 := by
    have h1 : 1 ≤ s.card := Finset.card_pos.mpr ⟨i₀, hi₀⟩
    rw [Finset.card_erase_of_mem hi₀, Nat.cast_sub h1, Nat.cast_one]
  linarith

/-- Exactness of the generalized Fortet / Adams–Sherali–Forrester multilinear linearization for all
finite index sets `s : Finset ι` (including `s = ∅`): when `∀ i ∈ s, IsBinary (y i)`,
`IsMultiBinaryLinearized s y z ↔ z = ∏ i ∈ s, y i`. -/
theorem isMultiBinaryLinearized_iff_eq_prod {ι : Type*} (s : Finset ι) {y : ι → ℝ} {z : ℝ}
    (hy : ∀ i ∈ s, IsBinary (y i)) :
    IsMultiBinaryLinearized s y z ↔ z = ∏ i ∈ s, y i := by
  constructor
  · rintro ⟨hz0, hz1, hsum, hle⟩
    by_cases hall : ∀ i ∈ s, y i = 1
    · have hprod : ∏ i ∈ s, y i = 1 := Finset.prod_eq_one hall
      have hcard : ∑ i ∈ s, y i = (s.card : ℝ) := by
        rw [Finset.sum_congr rfl hall]
        simp
      linarith
    · push Not at hall
      obtain ⟨i₀, hi₀, hne1⟩ := hall
      have hy0 : y i₀ = 0 := (hy i₀ hi₀).eq_zero_of_ne_one hne1
      have hle0 : z ≤ 0 := (hle i₀ hi₀).trans_eq hy0
      have hz_eq0 : z = 0 := le_antisymm hle0 hz0
      have hprod0 : ∏ i ∈ s, y i = 0 := Finset.prod_eq_zero hi₀ hy0
      exact hz_eq0.trans hprod0.symm
  · rintro rfl
    have hy0 : ∀ i ∈ s, 0 ≤ y i := fun i hi ↦ (hy i hi).nonneg
    have hy1 : ∀ i ∈ s, y i ≤ 1 := fun i hi ↦ (hy i hi).le_one
    refine ⟨Finset.prod_nonneg hy0, Finset.prod_le_one₀ hy0 hy1, ?_, ?_⟩
    · by_cases hall : ∀ i ∈ s, y i = 1
      · rw [Finset.prod_eq_one hall, Finset.sum_congr rfl hall]
        simp
      · push Not at hall
        obtain ⟨i₀, hi₀, hne1⟩ := hall
        have hy0' : y i₀ = 0 := (hy i₀ hi₀).eq_zero_of_ne_one hne1
        rw [Finset.prod_eq_zero hi₀ hy0']
        exact sum_sub_card_add_one_le_zero_of_exists_zero hy1 hi₀ hy0'
    · intro i hi
      by_cases hi1 : y i = 1
      · rw [hi1]
        exact Finset.prod_le_one₀ hy0 hy1
      · have hy0' : y i = 0 := (hy i hi).eq_zero_of_ne_one hi1
        rw [hy0', Finset.prod_eq_zero hi hy0']

/-- Existence and uniqueness for `IsMultiBinaryLinearized` when all `y i` (`i ∈ s`) are binary. -/
theorem existsUnique_isMultiBinaryLinearized {ι : Type*} (s : Finset ι) {y : ι → ℝ}
    (hy : ∀ i ∈ s, IsBinary (y i)) :
    ∃! z : ℝ, IsMultiBinaryLinearized s y z :=
  ⟨∏ i ∈ s, y i, (isMultiBinaryLinearized_iff_eq_prod s hy).mpr rfl,
    fun _ hz ↦ (isMultiBinaryLinearized_iff_eq_prod s hy).mp hz⟩

/-- For binary `y i` (`i ∈ s`), the product `∏ i ∈ s, y i` satisfies `IsMultiBinaryLinearized`. -/
theorem isMultiBinaryLinearized_prod {ι : Type*} (s : Finset ι) {y : ι → ℝ}
    (hy : ∀ i ∈ s, IsBinary (y i)) :
    IsMultiBinaryLinearized s y (∏ i ∈ s, y i) :=
  (isMultiBinaryLinearized_iff_eq_prod s hy).mpr rfl

/-- On a two-element set `s = {a, b}` (`a ≠ b`) with `y a ≤ 1`, `IsMultiBinaryLinearized`
reduces identically to `IsFortetLinearized (y a) (y b) z`. -/
theorem isMultiBinaryLinearized_pair_iff {ι : Type*} [DecidableEq ι] {a b : ι} (hab : a ≠ b)
    {y : ι → ℝ} {z : ℝ} (hya : y a ≤ 1) :
    IsMultiBinaryLinearized ({a, b} : Finset ι) y z ↔ IsFortetLinearized (y a) (y b) z := by
  simp only [isMultiBinaryLinearized_iff, isFortetLinearized_iff,
    Finset.sum_pair hab, Finset.card_pair hab, Finset.mem_insert, Finset.mem_singleton]
  constructor
  · rintro ⟨hz0, _, hsum, hle⟩
    exact ⟨hz0, by norm_num at hsum; linarith, hle a (Or.inl rfl), hle b (Or.inr rfl)⟩
  · rintro ⟨hz0, hsum, ha, hb⟩
    refine ⟨hz0, ha.trans hya, by norm_num; linarith, fun i hi ↦ ?_⟩
    rcases hi with rfl | rfl <;> assumption

end MultiBinary

/-! ### Generalized McCormick / Adams–Forrester mixed continuous-binary products -/

section MultiMixed

/-- Generalized McCormick / Adams–Forrester linearization of the mixed product
`z = x * ∏ i ∈ s, y i` for nonnegative bounded `x ∈ [0, u]` and binary variables `(y i)ᵢ∈ₛ`:
`0 ≤ z`, `x - u * ((s.card : ℝ) - ∑ i ∈ s, y i) ≤ z`, `z ≤ x`, and `∀ i ∈ s, z ≤ u * y i`. -/
@[expose]
def IsMultiMixedLinearized {ι : Type*} (s : Finset ι) (u x : ℝ) (y : ι → ℝ) (z : ℝ) : Prop :=
  0 ≤ z ∧ x - u * ((s.card : ℝ) - ∑ i ∈ s, y i) ≤ z ∧ z ≤ x ∧ ∀ i ∈ s, z ≤ u * y i

lemma isMultiMixedLinearized_def {ι : Type*} (s : Finset ι) (u x : ℝ) (y : ι → ℝ) (z : ℝ) :
    IsMultiMixedLinearized s u x y z =
      (0 ≤ z ∧ x - u * ((s.card : ℝ) - ∑ i ∈ s, y i) ≤ z ∧ z ≤ x ∧ ∀ i ∈ s, z ≤ u * y i) := rfl

@[simp, grind =]
lemma isMultiMixedLinearized_iff {ι : Type*} (s : Finset ι) (u x : ℝ) (y : ι → ℝ) (z : ℝ) :
    IsMultiMixedLinearized s u x y z ↔
      0 ≤ z ∧ x - u * ((s.card : ℝ) - ∑ i ∈ s, y i) ≤ z ∧ z ≤ x ∧ ∀ i ∈ s, z ≤ u * y i := Iff.rfl

/-- When `x ≤ u`, any `z` satisfying `IsMultiMixedLinearized s u x y z` satisfies `z ≤ u`. -/
theorem IsMultiMixedLinearized.le_upper {ι : Type*} {s : Finset ι} {u x z : ℝ} {y : ι → ℝ}
    (h : IsMultiMixedLinearized s u x y z) (hxu : x ≤ u) : z ≤ u :=
  h.2.2.1.trans hxu

private lemma card_sub_sum_ge_one_of_exists_zero {ι : Type*} {s : Finset ι} {y : ι → ℝ}
    (hy1 : ∀ i ∈ s, y i ≤ 1) {i₀ : ι} (hi₀ : i₀ ∈ s) (hy₀ : y i₀ = 0) :
    1 ≤ (s.card : ℝ) - ∑ i ∈ s, y i := by
  have h := sum_sub_card_add_one_le_zero_of_exists_zero hy1 hi₀ hy₀
  linarith

/-- Exactness of the generalized McCormick / Adams–Forrester mixed product linearization for all
finite index sets `s : Finset ι` (including `s = ∅`): when `0 ≤ x ≤ u` and
`∀ i ∈ s, IsBinary (y i)`, `IsMultiMixedLinearized s u x y z ↔ z = x * ∏ i ∈ s, y i`. -/
theorem isMultiMixedLinearized_iff_eq_mul_prod {ι : Type*} (s : Finset ι) {u x z : ℝ}
    {y : ι → ℝ} (hx0 : 0 ≤ x) (hxu : x ≤ u) (hy : ∀ i ∈ s, IsBinary (y i)) :
    IsMultiMixedLinearized s u x y z ↔ z = x * ∏ i ∈ s, y i := by
  have hu0 : 0 ≤ u := hx0.trans hxu
  constructor
  · rintro ⟨hz0, hsum, hzx, hle⟩
    by_cases hall : ∀ i ∈ s, y i = 1
    · have hprod : ∏ i ∈ s, y i = 1 := Finset.prod_eq_one hall
      have hcard : ∑ i ∈ s, y i = (s.card : ℝ) := by
        rw [Finset.sum_congr rfl hall]
        simp
      rw [hprod, mul_one]
      rw [hcard, sub_self, mul_zero, sub_zero] at hsum
      exact le_antisymm hzx hsum
    · push Not at hall
      obtain ⟨i₀, hi₀, hne1⟩ := hall
      have hy0 : y i₀ = 0 := (hy i₀ hi₀).eq_zero_of_ne_one hne1
      have hle0 : z ≤ 0 := by
        have h := hle i₀ hi₀
        rw [hy0, mul_zero] at h
        exact h
      have hz_eq0 : z = 0 := le_antisymm hle0 hz0
      have hprod0 : ∏ i ∈ s, y i = 0 := Finset.prod_eq_zero hi₀ hy0
      rw [hprod0, mul_zero]
      exact hz_eq0
  · rintro rfl
    have hy0 : ∀ i ∈ s, 0 ≤ y i := fun i hi ↦ (hy i hi).nonneg
    have hy1 : ∀ i ∈ s, y i ≤ 1 := fun i hi ↦ (hy i hi).le_one
    have hprod_nonneg : 0 ≤ ∏ i ∈ s, y i := Finset.prod_nonneg hy0
    have hprod_le_one : ∏ i ∈ s, y i ≤ 1 := Finset.prod_le_one₀ hy0 hy1
    refine ⟨mul_nonneg hx0 hprod_nonneg, ?_, mul_le_of_le_one_right hx0 hprod_le_one, ?_⟩
    · by_cases hall : ∀ i ∈ s, y i = 1
      · have hprod : ∏ i ∈ s, y i = 1 := Finset.prod_eq_one hall
        have hcard : ∑ i ∈ s, y i = (s.card : ℝ) := by
          rw [Finset.sum_congr rfl hall]
          simp
        rw [hprod, mul_one, hcard, sub_self, mul_zero, sub_zero]
      · push Not at hall
        obtain ⟨i₀, hi₀, hne1⟩ := hall
        have hy0' : y i₀ = 0 := (hy i₀ hi₀).eq_zero_of_ne_one hne1
        rw [Finset.prod_eq_zero hi₀ hy0', mul_zero]
        have hge1 : 1 ≤ (s.card : ℝ) - ∑ i ∈ s, y i :=
          card_sub_sum_ge_one_of_exists_zero hy1 hi₀ hy0'
        have hu_le : u ≤ u * ((s.card : ℝ) - ∑ i ∈ s, y i) := le_mul_of_one_le_right hu0 hge1
        linarith
    · intro i hi
      by_cases hi1 : y i = 1
      · rw [hi1, mul_one]
        exact (mul_le_of_le_one_right hx0 hprod_le_one).trans hxu
      · have hy0' : y i = 0 := (hy i hi).eq_zero_of_ne_one hi1
        rw [hy0', Finset.prod_eq_zero hi hy0', mul_zero, mul_zero]

/-- Existence and uniqueness for `IsMultiMixedLinearized` when `0 ≤ x ≤ u` and all `y i`
(`i ∈ s`) are binary. -/
theorem existsUnique_isMultiMixedLinearized {ι : Type*} (s : Finset ι) {u x : ℝ}
    {y : ι → ℝ} (hx0 : 0 ≤ x) (hxu : x ≤ u) (hy : ∀ i ∈ s, IsBinary (y i)) :
    ∃! z : ℝ, IsMultiMixedLinearized s u x y z :=
  ⟨x * ∏ i ∈ s, y i, (isMultiMixedLinearized_iff_eq_mul_prod s hx0 hxu hy).mpr rfl,
    fun _ hz ↦ (isMultiMixedLinearized_iff_eq_mul_prod s hx0 hxu hy).mp hz⟩

/-- For `0 ≤ x ≤ u` and binary `y i` (`i ∈ s`), `x * ∏ i ∈ s, y i` satisfies
`IsMultiMixedLinearized s u x y`. -/
theorem isMultiMixedLinearized_mul_prod {ι : Type*} (s : Finset ι) {u x : ℝ} {y : ι → ℝ}
    (hx0 : 0 ≤ x) (hxu : x ≤ u) (hy : ∀ i ∈ s, IsBinary (y i)) :
    IsMultiMixedLinearized s u x y (x * ∏ i ∈ s, y i) :=
  (isMultiMixedLinearized_iff_eq_mul_prod s hx0 hxu hy).mpr rfl

/-- On a singleton set `s = {a}`, `IsMultiMixedLinearized {a} u x y z` reduces identically to
`IsMcCormickLinearized 0 u (y a) x z`. -/
theorem isMultiMixedLinearized_singleton_iff {ι : Type*} (a : ι) (u x : ℝ) (y : ι → ℝ) (z : ℝ) :
    IsMultiMixedLinearized ({a} : Finset ι) u x y z ↔ IsMcCormickLinearized 0 u (y a) x z := by
  simp only [isMultiMixedLinearized_iff, isMcCormickLinearized_iff, Finset.sum_singleton,
    Finset.card_singleton, Nat.cast_one, Finset.mem_singleton, forall_eq, zero_mul]
  constructor
  · rintro ⟨hz0, hsum, hzx, hzu⟩
    exact ⟨hz0, by linarith, hzu, by linarith⟩
  · rintro ⟨hz0, hsum, hzu, hzx⟩
    exact ⟨hz0, by linarith, by linarith, hzu⟩

/-- Fractional LP-relaxation gap for `IsMultiMixedLinearized`: on a 2-element set `{0, 1}` with
`u = 2`, `x = 1`, `y = ![1 / 2, 1 / 2]`, and `z = 0`, all linear inequalities hold while
`0 ≠ 1 * ((1 / 2) * (1 / 2))`. -/
theorem exists_isMultiMixedLinearized_fractional :
    ∃ (u x z : ℝ) (y : Fin 2 → ℝ), 0 ≤ x ∧ x ≤ u ∧ (∀ i, 0 ≤ y i ∧ y i ≤ 1) ∧
      IsMultiMixedLinearized (Finset.univ : Finset (Fin 2)) u x y z ∧
      z ≠ x * ∏ i : Fin 2, y i := by
  refine ⟨2, 1, 0, fun _ ↦ 1 / 2, ?_, ?_, ?_, ?_, ?_⟩
  · norm_num
  · norm_num
  · intro _; norm_num
  · simp only [isMultiMixedLinearized_iff, Finset.card_univ, Fintype.card_fin,
      Finset.sum_const, nsmul_eq_mul, Finset.mem_univ, forall_true_left]
    norm_num
  · simp only [Finset.prod_const, Finset.card_univ, Fintype.card_fin]
    norm_num

end MultiMixed

/-! ### Binary multilinear collapse and polynomial expansion helpers -/

section BinaryPolynomialCollapse

/-- Collapse of repeated binary factors in an arbitrary finite product: if every `y (f j)`
(`j : Fin k`) is binary, then `∏ j : Fin k, y (f j) = ∏ i ∈ Finset.univ.image f, y i`. -/
theorem prod_binary_eq_prod_image {ι : Type*} [DecidableEq ι] {k : ℕ} {f : Fin k → ι}
    {y : ι → ℝ} (hy : ∀ j, IsBinary (y (f j))) :
    ∏ j : Fin k, y (f j) = ∏ i ∈ Finset.univ.image f, y i := by
  by_cases h0 : ∃ j : Fin k, y (f j) = 0
  · obtain ⟨j₀, hj₀⟩ := h0
    have hmem : f j₀ ∈ Finset.univ.image f := Finset.mem_image_of_mem f (Finset.mem_univ j₀)
    rw [Finset.prod_eq_zero (Finset.mem_univ j₀) hj₀, Finset.prod_eq_zero hmem hj₀]
  · push Not at h0
    have h1 : ∀ j : Fin k, y (f j) = 1 := fun j ↦ (hy j).eq_one_of_ne_zero (h0 j)
    have h1_img : ∀ i ∈ Finset.univ.image f, y i = 1 := by
      intro i hi
      rcases Finset.mem_image.mp hi with ⟨j, _, rfl⟩
      exact h1 j
    rw [Finset.prod_eq_one fun j _ ↦ h1 j, Finset.prod_eq_one h1_img]

/-- Multilinear collapse of powers of a binary-weighted linear form: when `∀ i ∈ s, IsBinary (y i)`,
`(∑ i ∈ s, c i * y i) ^ k` expands as a sum over `Fintype.piFinset (fun _ : Fin k ↦ s)` of
`(∏ j : Fin k, c (f j)) * ∏ i ∈ Finset.univ.image f, y i`. -/
theorem pow_sum_mul_binary {ι : Type*} [DecidableEq ι] (s : Finset ι) (c y : ι → ℝ) (k : ℕ)
    (hy : ∀ i ∈ s, IsBinary (y i)) :
    (∑ i ∈ s, c i * y i) ^ k =
      ∑ f ∈ Fintype.piFinset (fun _ : Fin k ↦ s),
        (∏ j : Fin k, c (f j)) * ∏ i ∈ Finset.univ.image f, y i := by
  rw [Finset.sum_pow']
  refine Finset.sum_congr rfl fun f hf ↦ ?_
  have hf_mem : ∀ j : Fin k, f j ∈ s := Fintype.mem_piFinset.mp hf
  rw [Finset.prod_mul_distrib,
    prod_binary_eq_prod_image (fun j ↦ hy (f j) (hf_mem j))]

/-- Multilinear collapse of `(∑ i ∈ s, a i * y i) * (∑ i ∈ s, c i * y i) ^ k`: when
`∀ i ∈ s, IsBinary (y i)`, every term collapses onto the squarefree binary monomial
`∏ t ∈ insert i (Finset.univ.image f), y t`. -/
theorem sum_mul_pow_sum_mul_binary {ι : Type*} [DecidableEq ι] (s : Finset ι)
    (a c y : ι → ℝ) (k : ℕ) (hy : ∀ i ∈ s, IsBinary (y i)) :
    (∑ i ∈ s, a i * y i) * (∑ i ∈ s, c i * y i) ^ k =
      ∑ i ∈ s, ∑ f ∈ Fintype.piFinset (fun _ : Fin k ↦ s),
        (a i * ∏ j : Fin k, c (f j)) * ∏ t ∈ insert i (Finset.univ.image f), y t := by
  rw [pow_sum_mul_binary s c y k hy, Finset.sum_mul]
  refine Finset.sum_congr rfl fun i hi ↦ ?_
  rw [Finset.mul_sum]
  refine Finset.sum_congr rfl fun f _ ↦ ?_
  by_cases his : i ∈ Finset.univ.image f
  · rw [Finset.insert_eq_of_mem his]
    have hprod_mul : y i * ∏ t ∈ Finset.univ.image f, y t = ∏ t ∈ Finset.univ.image f, y t := by
      rw [← Finset.mul_prod_erase (Finset.univ.image f) y his, ← mul_assoc,
        (hy i hi).mul_self]
    calc
      (a i * y i) * ((∏ j : Fin k, c (f j)) * ∏ t ∈ Finset.univ.image f, y t)
          = (a i * ∏ j : Fin k, c (f j)) * (y i * ∏ t ∈ Finset.univ.image f, y t) := by ring
      _ = (a i * ∏ j : Fin k, c (f j)) * ∏ t ∈ Finset.univ.image f, y t := by rw [hprod_mul]
  · rw [Finset.prod_insert his]
    ring

end BinaryPolynomialCollapse

/-! ### Non-vacuity and concrete sharpness witnesses -/

section Witnesses

/-- Concrete Fortet, McCormick, and multilinear product witnesses across exactness, fractional
relaxation gaps, and upper-bound violation infeasibility. -/
private theorem product_linearization_witnesses :
    (IsFortetLinearized 1 1 1 ∧ IsFortetLinearized 1 0 0 ∧
      IsFortetLinearized (1 / 2) (1 / 2) 0) ∧
    (IsMcCormickLinearized 0 5 1 3 3 ∧ IsMcCormickLinearized 0 5 0 3 0 ∧
      IsMcCormickLinearized 0 2 (1 / 2) 1 0 ∧ ¬ IsMcCormickLinearized 0 1 1 2 2) ∧
    IsMultiBinaryLinearized (∅ : Finset ℕ) (fun _ ↦ 0) 1 ∧
    IsMultiMixedLinearized (∅ : Finset ℕ) 5 3 (fun _ ↦ 0) 3 := by
  refine ⟨⟨?_, ?_, ?_⟩, ⟨?_, ?_, ?_, ?_⟩, ?_, ?_⟩
  · simp only [isFortetLinearized_iff]; norm_num
  · simp only [isFortetLinearized_iff]; norm_num
  · simp only [isFortetLinearized_iff]; norm_num
  · simp only [isMcCormickLinearized_iff]; norm_num
  · simp only [isMcCormickLinearized_iff]; norm_num
  · simp only [isMcCormickLinearized_iff]; norm_num
  · exact not_isMcCormickLinearized_of_gt_upper 2
  · simp only [isMultiBinaryLinearized_iff, Finset.sum_empty, Finset.card_empty, Nat.cast_zero,
      Finset.notMem_empty, IsEmpty.forall_iff, implies_true]
    norm_num
  · simp only [isMultiMixedLinearized_iff, Finset.sum_empty, Finset.card_empty, Nat.cast_zero,
      Finset.notMem_empty, IsEmpty.forall_iff, implies_true]
    norm_num

end Witnesses

end Optimization
