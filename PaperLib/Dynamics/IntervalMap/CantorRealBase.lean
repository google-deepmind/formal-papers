/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Mathlib.Order.PiLex
public import Mathlib.Topology.Algebra.InfiniteSum.Real

import Mathlib.Analysis.SpecificLimits.Basic

/-!
# Cantor Real Bases and Greedy Expansions

This module develops the theory of Cantor real bases $\boldsymbol{\beta} = (\beta_k)_{k \in
\mathbb{N}}$ with $\beta_k > 1$, divergent prefix products, positional $\boldsymbol{\beta}$-series
representations, and the greedy expansion algorithm on $[0, 1]$, generalizing both classical
integer-radix Cantor series and Rényi $\beta$-expansions.

## Main declarations

* `Numeration.IsCantorBase`, `Numeration.shiftBase`, `Numeration.shiftSeq`,
  `Numeration.baseProd`, `Numeration.HasDivergentProd`, `Numeration.IsCantorRep`,
  `Numeration.IsFiniteSeq`, `Numeration.IsEventuallyPeriodicSeq`,
  `Numeration.IsPurelyPeriodicSeq`.
* `Numeration.greedyRem`, `Numeration.greedyDigit`, `Numeration.greedyDigit_sum_range_add_rem`,
  `Numeration.isCantorRep_greedyDigit`, `Numeration.toLex_le_greedyDigit_of_isCantorRep`,
  `Numeration.monotone_toLex_greedyDigit`, `Numeration.strictMonoOn_toLex_greedyDigit`,
  `Numeration.injOn_greedyDigit_Icc`.
* `Numeration.greedyDigit_div_baseProd`, `Numeration.greedyDigit_inv_baseProd`,
  `Numeration.exists_Ioo_subset_Ico_with_prefix`.
* `Numeration.isCantorBase_const_two`, `Numeration.hasDivergentProd_const_two`.

## References

* Zuzana Masáková, Edita Pelantová, *Periodicity and pure periodicity in alternate base
  systems*, arXiv:2402.01367 (2024) (source licensed under CC BY 4.0).
-/

@[expose] public section

open Filter Finset
open scoped Topology

namespace Numeration

/-! ### 1. Cantor Real Bases, Shifts, Prefix Products, and Representations -/

/-- A sequence `β : ℕ → ℝ` is a *Cantor real base* if `1 < β k` for every `k : ℕ`. -/
def IsCantorBase (β : ℕ → ℝ) : Prop :=
  ∀ k, 1 < β k

/-- Definitional expansion of `Numeration.IsCantorBase`. -/
theorem isCantorBase_def {β : ℕ → ℝ} : IsCantorBase β ↔ ∀ k, 1 < β k := Iff.rfl

@[simp, grind =] theorem isCantorBase_iff {β : ℕ → ℝ} : IsCantorBase β ↔ ∀ k, 1 < β k := Iff.rfl

/-- Every term of a Cantor real base is strictly greater than `1`. -/
theorem IsCantorBase.one_lt {β : ℕ → ℝ} (hβ : IsCantorBase β) (k : ℕ) : 1 < β k := hβ k

/-- Every term of a Cantor real base is strictly positive. -/
theorem IsCantorBase.pos {β : ℕ → ℝ} (hβ : IsCantorBase β) (k : ℕ) : 0 < β k :=
  zero_lt_one.trans (hβ k)

/-- Every term of a Cantor real base is nonzero. -/
theorem IsCantorBase.ne_zero {β : ℕ → ℝ} (hβ : IsCantorBase β) (k : ℕ) : β k ≠ 0 :=
  (hβ.pos k).ne'

/-- The `i`-th shift `k ↦ β (i + k)` of a base sequence `β : ℕ → ℝ`. -/
def shiftBase (β : ℕ → ℝ) (i : ℕ) : ℕ → ℝ :=
  fun k ↦ β (i + k)

/-- Definitional expansion of `Numeration.shiftBase`. -/
theorem shiftBase_def (β : ℕ → ℝ) (i : ℕ) : shiftBase β i = fun k ↦ β (i + k) := by rfl

@[simp, grind =] theorem shiftBase_apply (β : ℕ → ℝ) (i k : ℕ) : shiftBase β i k = β (i + k) := by
  rfl

@[simp] theorem shiftBase_zero (β : ℕ → ℝ) : shiftBase β 0 = β := by
  ext k; simp

@[simp] theorem shiftBase_shiftBase (β : ℕ → ℝ) (i j : ℕ) :
    shiftBase (shiftBase β i) j = shiftBase β (i + j) := by
  ext k; simp [add_assoc]

/-- Shifting a Cantor real base yields a Cantor real base. -/
theorem IsCantorBase.shiftBase {β : ℕ → ℝ} (hβ : IsCantorBase β) (i : ℕ) :
    IsCantorBase (shiftBase β i) :=
  fun k ↦ hβ (i + k)

/-- The `i`-th left shift `k ↦ a (i + k)` of a sequence `a : ℕ → α`. -/
def shiftSeq {α : Type*} (a : ℕ → α) (i : ℕ) : ℕ → α :=
  fun k ↦ a (i + k)

/-- Definitional expansion of `Numeration.shiftSeq`. -/
theorem shiftSeq_def {α : Type*} (a : ℕ → α) (i : ℕ) : shiftSeq a i = fun k ↦ a (i + k) := by rfl

@[simp, grind =] theorem shiftSeq_apply {α : Type*} (a : ℕ → α) (i k : ℕ) :
    shiftSeq a i k = a (i + k) := by rfl

@[simp] theorem shiftSeq_zero {α : Type*} (a : ℕ → α) : shiftSeq a 0 = a := by
  ext k; simp

@[simp] theorem shiftSeq_shiftSeq {α : Type*} (a : ℕ → α) (i j : ℕ) :
    shiftSeq (shiftSeq a i) j = shiftSeq a (i + j) := by
  ext k; simp [add_assoc]

/-- Prefix product `∏ i ∈ Finset.range n, β i` of the first `n` base elements. -/
def baseProd (β : ℕ → ℝ) (n : ℕ) : ℝ :=
  ∏ i ∈ Finset.range n, β i

/-- Definitional expansion of `Numeration.baseProd`. -/
theorem baseProd_def (β : ℕ → ℝ) (n : ℕ) : baseProd β n = ∏ i ∈ Finset.range n, β i := by rfl

@[simp, grind =] theorem baseProd_zero (β : ℕ → ℝ) : baseProd β 0 = 1 := by
  exact Finset.prod_range_zero β

@[simp, grind =] theorem baseProd_succ (β : ℕ → ℝ) (n : ℕ) :
    baseProd β (n + 1) = baseProd β n * β n := by
  exact Finset.prod_range_succ β n

/-- Multiplicativity of `baseProd` across prefix addition via `shiftBase`. -/
theorem baseProd_add (β : ℕ → ℝ) (m n : ℕ) :
    baseProd β (m + n) = baseProd β m * baseProd (shiftBase β m) n := by
  exact Finset.prod_range_add β m n

/-- For a Cantor real base `β`, every prefix product `baseProd β n` is strictly positive. -/
theorem IsCantorBase.baseProd_pos {β : ℕ → ℝ} (hβ : IsCantorBase β) (n : ℕ) : 0 < baseProd β n :=
  Finset.prod_pos fun i _ ↦ hβ.pos i

/-- For a Cantor real base `β`, every prefix product `baseProd β n` is nonzero. -/
theorem IsCantorBase.baseProd_ne_zero {β : ℕ → ℝ} (hβ : IsCantorBase β) (n : ℕ) :
    baseProd β n ≠ 0 :=
  (hβ.baseProd_pos n).ne'

/-- For a Cantor real base `β`, `1 ≤ baseProd β n` for all `n : ℕ`. -/
theorem IsCantorBase.one_le_baseProd {β : ℕ → ℝ} (hβ : IsCantorBase β) (n : ℕ) :
    1 ≤ baseProd β n :=
  Finset.one_le_prod₀ fun i _ ↦ (hβ i).le

/-- For a Cantor real base `β`, `1 < baseProd β n` whenever `0 < n`. -/
theorem IsCantorBase.one_lt_baseProd {β : ℕ → ℝ} (hβ : IsCantorBase β) {n : ℕ} (hn : 0 < n) :
    1 < baseProd β n := by
  induction n with
  | zero => omega
  | succ k ih =>
    rw [baseProd_succ]
    rcases Nat.eq_zero_or_pos k with rfl | hk
    · simpa using hβ 0
    · exact one_lt_mul_of_lt_of_le (ih hk) (hβ k).le

/-- For a Cantor real base `β`, `baseProd β` is strictly increasing. -/
theorem IsCantorBase.strictMono_baseProd {β : ℕ → ℝ} (hβ : IsCantorBase β) :
    StrictMono (baseProd β) := by
  refine strictMono_nat_of_lt_succ fun n ↦ ?_
  rw [baseProd_succ]
  exact lt_mul_of_one_lt_right (hβ.baseProd_pos n) (hβ n)

/-- A base sequence `β : ℕ → ℝ` has a *divergent infinite product* if `baseProd β n → +∞` as
`n → ∞`. -/
def HasDivergentProd (β : ℕ → ℝ) : Prop :=
  Tendsto (baseProd β) atTop atTop

/-- Definitional expansion of `Numeration.HasDivergentProd`. -/
theorem hasDivergentProd_def {β : ℕ → ℝ} :
    HasDivergentProd β ↔ Tendsto (baseProd β) atTop atTop := Iff.rfl

@[simp, grind =] theorem hasDivergentProd_iff {β : ℕ → ℝ} :
    HasDivergentProd β ↔ Tendsto (baseProd β) atTop atTop := Iff.rfl

/-- Under `HasDivergentProd β`, `c / baseProd β n → 0` as `n → ∞` for any constant `c : ℝ`. -/
theorem HasDivergentProd.tendsto_div_nhds_zero {β : ℕ → ℝ} (hdiv : HasDivergentProd β) (c : ℝ) :
    Tendsto (fun n : ℕ ↦ c / baseProd β n) atTop (𝓝 0) := by
  simpa [div_eq_mul_inv] using tendsto_const_nhds.mul (tendsto_inv_atTop_zero.comp hdiv)

/-- Shifting a Cantor real base preserves `HasDivergentProd`. -/
theorem HasDivergentProd.shiftBase {β : ℕ → ℝ} (hβ : IsCantorBase β) (hdiv : HasDivergentProd β)
    (i : ℕ) : HasDivergentProd (shiftBase β i) := by
  have h1 : Tendsto (fun n : ℕ ↦ baseProd β (i + n)) atTop atTop :=
    hdiv.comp ((tendsto_add_atTop_nat i).congr fun n ↦ add_comm n i)
  have h2 : Tendsto (fun n : ℕ ↦ (baseProd β i)⁻¹ * baseProd β (i + n)) atTop atTop :=
    Filter.Tendsto.const_mul_atTop (inv_pos.mpr (hβ.baseProd_pos i)) h1
  refine h2.congr fun n ↦ ?_
  rw [baseProd_add, inv_mul_cancel_left₀ (hβ.baseProd_ne_zero i)]

/-- A sequence `a : ℕ → ℕ` is a *`β`-representation* of `x : ℝ` if
`∑_{k=0}^∞ a_k / ∏_{i=0}^k β_i = x`. -/
def IsCantorRep (β : ℕ → ℝ) (x : ℝ) (a : ℕ → ℕ) : Prop :=
  HasSum (fun k : ℕ ↦ (a k : ℝ) / baseProd β (k + 1)) x

/-- Definitional expansion of `Numeration.IsCantorRep`. -/
theorem isCantorRep_def {β : ℕ → ℝ} {x : ℝ} {a : ℕ → ℕ} :
    IsCantorRep β x a ↔ HasSum (fun k : ℕ ↦ (a k : ℝ) / baseProd β (k + 1)) x := Iff.rfl

@[simp, grind =] theorem isCantorRep_iff {β : ℕ → ℝ} {x : ℝ} {a : ℕ → ℕ} :
    IsCantorRep β x a ↔ HasSum (fun k : ℕ ↦ (a k : ℝ) / baseProd β (k + 1)) x := Iff.rfl

/-- Any number admitting a `β`-representation in a Cantor real base `β` is nonnegative. -/
theorem IsCantorRep.nonneg {β : ℕ → ℝ} {x : ℝ} {a : ℕ → ℕ} (hβ : IsCantorBase β)
    (ha : IsCantorRep β x a) : 0 ≤ x :=
  ge_of_tendsto' ha fun _ ↦ Finset.sum_nonneg fun k _ ↦
    div_nonneg (Nat.cast_nonneg _) (hβ.baseProd_pos (k + 1)).le

/-- A sequence `a : ℕ → ℕ` is *finite* if it is eventually zero. -/
def IsFiniteSeq (a : ℕ → ℕ) : Prop :=
  ∀ᶠ k in atTop, a k = 0

/-- Definitional expansion of `Numeration.IsFiniteSeq`. -/
theorem isFiniteSeq_def {a : ℕ → ℕ} : IsFiniteSeq a ↔ ∀ᶠ k in atTop, a k = 0 := Iff.rfl

@[simp, grind =] theorem isFiniteSeq_iff {a : ℕ → ℕ} :
    IsFiniteSeq a ↔ ∀ᶠ k in atTop, a k = 0 := Iff.rfl

/-- A sequence `a : ℕ → ℕ` is *eventually periodic* if there exist a preperiod `r` and positive
period `s > 0` such that `a (k + s) = a k` for all `k ≥ r`. -/
def IsEventuallyPeriodicSeq (a : ℕ → ℕ) : Prop :=
  ∃ r s : ℕ, 0 < s ∧ ∀ k ≥ r, a (k + s) = a k

/-- Definitional expansion of `Numeration.IsEventuallyPeriodicSeq`. -/
theorem isEventuallyPeriodicSeq_def {a : ℕ → ℕ} :
    IsEventuallyPeriodicSeq a ↔ ∃ r s : ℕ, 0 < s ∧ ∀ k ≥ r, a (k + s) = a k := Iff.rfl

@[simp, grind =] theorem isEventuallyPeriodicSeq_iff {a : ℕ → ℕ} :
    IsEventuallyPeriodicSeq a ↔ ∃ r s : ℕ, 0 < s ∧ ∀ k ≥ r, a (k + s) = a k := Iff.rfl

/-- A sequence `a : ℕ → ℕ` is *purely periodic* if there exists a positive period `s > 0` such
that `a (k + s) = a k` for all `k : ℕ`. -/
def IsPurelyPeriodicSeq (a : ℕ → ℕ) : Prop :=
  ∃ s : ℕ, 0 < s ∧ ∀ k, a (k + s) = a k

/-- Definitional expansion of `Numeration.IsPurelyPeriodicSeq`. -/
theorem isPurelyPeriodicSeq_def {a : ℕ → ℕ} :
    IsPurelyPeriodicSeq a ↔ ∃ s : ℕ, 0 < s ∧ ∀ k, a (k + s) = a k := Iff.rfl

@[simp, grind =] theorem isPurelyPeriodicSeq_iff {a : ℕ → ℕ} :
    IsPurelyPeriodicSeq a ↔ ∃ s : ℕ, 0 < s ∧ ∀ k, a (k + s) = a k := Iff.rfl

/-- Every purely periodic sequence is eventually periodic (with preperiod `0`). -/
theorem IsPurelyPeriodicSeq.isEventuallyPeriodicSeq {a : ℕ → ℕ} (h : IsPurelyPeriodicSeq a) :
    IsEventuallyPeriodicSeq a := by
  obtain ⟨s, hs, hk⟩ := h
  exact ⟨0, s, hs, fun k _ ↦ hk k⟩

/-- Every finite (eventually zero) sequence is eventually periodic (with period `1`). -/
theorem IsFiniteSeq.isEventuallyPeriodicSeq {a : ℕ → ℕ} (h : IsFiniteSeq a) :
    IsEventuallyPeriodicSeq a := by
  obtain ⟨r, hr⟩ := eventually_atTop.mp h
  exact ⟨r, 1, Nat.one_pos, fun k hk ↦ (hr (k + 1) (by omega)).trans (hr k hk).symm⟩

/-! ### 2. Greedy Expansions and Lexicographic Maximality -/

/-- Greedy remainder sequence `r_k` for `x : ℝ` in base `β : ℕ → ℝ`, defined recursively by
`r_0 = x` and `r_{k+1} = β_k r_k - ⌊β_k r_k⌋₊`. -/
noncomputable def greedyRem (β : ℕ → ℝ) (x : ℝ) : ℕ → ℝ
  | 0 => x
  | k + 1 => β k * greedyRem β x k - (⌊β k * greedyRem β x k⌋₊ : ℝ)

/-- Greedy digit sequence `d_β(x)_k = ⌊β_k r_k⌋₊` of `x : ℝ` in base `β : ℕ → ℝ`. -/
noncomputable def greedyDigit (β : ℕ → ℝ) (x : ℝ) (k : ℕ) : ℕ :=
  ⌊β k * greedyRem β x k⌋₊

/-- Definitional characterization of `Numeration.greedyDigit`. -/
theorem greedyDigit_def (β : ℕ → ℝ) (x : ℝ) (k : ℕ) :
    greedyDigit β x k = ⌊β k * greedyRem β x k⌋₊ := by rfl

@[simp, grind =] theorem greedyRem_zero (β : ℕ → ℝ) (x : ℝ) : greedyRem β x 0 = x := by rfl

@[simp, grind =] theorem greedyRem_succ (β : ℕ → ℝ) (x : ℝ) (k : ℕ) :
    greedyRem β x (k + 1) = β k * greedyRem β x k - (greedyDigit β x k : ℝ) := by rfl

/-- Addition law for greedy remainders under `shiftBase`. -/
theorem greedyRem_add (β : ℕ → ℝ) (x : ℝ) (i k : ℕ) :
    greedyRem β x (i + k) = greedyRem (shiftBase β i) (greedyRem β x i) k := by
  induction k with
  | zero => simp
  | succ k ih =>
    rw [Nat.add_succ, greedyRem_succ, greedyRem_succ, shiftBase_apply, ih, greedyDigit_def,
      greedyDigit_def, shiftBase_apply, ih]

@[simp] theorem shiftSeq_greedyRem (β : ℕ → ℝ) (x : ℝ) (i : ℕ) :
    shiftSeq (greedyRem β x) i = greedyRem (shiftBase β i) (greedyRem β x i) := by
  ext k; exact greedyRem_add β x i k

/-- Addition law for greedy digits under `shiftBase`. -/
theorem greedyDigit_add (β : ℕ → ℝ) (x : ℝ) (i k : ℕ) :
    greedyDigit β x (i + k) = greedyDigit (shiftBase β i) (greedyRem β x i) k := by
  rw [greedyDigit_def, greedyDigit_def, shiftBase_apply, greedyRem_add]

@[simp] theorem shiftSeq_greedyDigit (β : ℕ → ℝ) (x : ℝ) (i : ℕ) :
    shiftSeq (greedyDigit β x) i = greedyDigit (shiftBase β i) (greedyRem β x i) := by
  ext k; exact greedyDigit_add β x i k

/-- For `0 ≤ x` and `IsCantorBase β`, every greedy remainder `greedyRem β x k` is nonnegative. -/
theorem greedyRem_nonneg {β : ℕ → ℝ} (hβ : IsCantorBase β) {x : ℝ} (hx : 0 ≤ x) (k : ℕ) :
    0 ≤ greedyRem β x k := by
  induction k with
  | zero => exact hx
  | succ k ih =>
    rw [greedyRem_succ, greedyDigit_def, sub_nonneg]
    exact Nat.floor_le (mul_nonneg (hβ.pos k).le ih)

/-- Every greedy remainder at a positive index `k + 1` is strictly less than `1`. -/
theorem greedyRem_succ_lt_one (β : ℕ → ℝ) (x : ℝ) (k : ℕ) : greedyRem β x (k + 1) < 1 := by
  rw [greedyRem_succ, greedyDigit_def, sub_lt_iff_lt_add']
  exact Nat.lt_floor_add_one _

/-- If `x < 1`, then `greedyRem β x k < 1` for every `k : ℕ`. -/
theorem greedyRem_lt_one (β : ℕ → ℝ) {x : ℝ} (hx : x < 1) : ∀ k : ℕ, greedyRem β x k < 1
  | 0 => hx
  | k + 1 => greedyRem_succ_lt_one β x k

/-- For `x ∈ [0, 1)` and `IsCantorBase β`, `greedyRem β x k ∈ [0, 1)` for every `k : ℕ`. -/
theorem greedyRem_mem_Ico {β : ℕ → ℝ} (hβ : IsCantorBase β) {x : ℝ} (hx : x ∈ Set.Ico 0 1)
    (k : ℕ) : greedyRem β x k ∈ Set.Ico 0 1 :=
  ⟨greedyRem_nonneg hβ hx.1 k, greedyRem_lt_one β hx.2 k⟩

/-- For `1 ≤ k` and `IsCantorBase β`, `greedyRem β 1 k ∈ [0, 1)`. -/
theorem greedyRem_one_mem_Ico {β : ℕ → ℝ} (hβ : IsCantorBase β) {k : ℕ} (hk : 1 ≤ k) :
    greedyRem β 1 k ∈ Set.Ico 0 1 := by
  obtain ⟨m, rfl⟩ := Nat.exists_eq_add_of_le' hk
  exact ⟨greedyRem_nonneg hβ zero_le_one (m + 1), greedyRem_succ_lt_one β 1 m⟩

/-- For `x ∈ [0, 1)` and `IsCantorBase β`, every greedy digit satisfies `(d_β(x)_k : ℝ) < β_k`. -/
theorem greedyDigit_lt_base {β : ℕ → ℝ} (hβ : IsCantorBase β) {x : ℝ} (hx : x ∈ Set.Ico 0 1)
    (k : ℕ) : (greedyDigit β x k : ℝ) < β k := by
  have hr := greedyRem_mem_Ico hβ hx k
  rw [greedyDigit_def]
  exact (Nat.floor_le (mul_nonneg (hβ.pos k).le hr.1)).trans_lt
    (mul_lt_of_lt_one_right (hβ.pos k) hr.2)

/-- For `1 ≤ k` and `IsCantorBase β`, `(greedyDigit β 1 k : ℝ) < β k`. -/
theorem greedyDigit_one_lt_base {β : ℕ → ℝ} (hβ : IsCantorBase β) {k : ℕ} (hk : 1 ≤ k) :
    (greedyDigit β 1 k : ℝ) < β k := by
  have hr := greedyRem_one_mem_Ico hβ hk
  rw [greedyDigit_def]
  exact (Nat.floor_le (mul_nonneg (hβ.pos k).le hr.1)).trans_lt
    (mul_lt_of_lt_one_right (hβ.pos k) hr.2)

/-- For `IsCantorBase β`, the initial greedy digit of `1` satisfies `1 ≤ greedyDigit β 1 0`. -/
theorem one_le_greedyDigit_one_zero {β : ℕ → ℝ} (hβ : IsCantorBase β) : 1 ≤ greedyDigit β 1 0 := by
  rw [greedyDigit_def, greedyRem_zero, mul_one]
  exact (Nat.one_le_floor_iff (β 0)).mpr (hβ 0).le

/-- Finite telescoping identity for the greedy expansion in a Cantor real base `β`. -/
theorem greedyDigit_sum_range_add_rem {β : ℕ → ℝ} (hβ : IsCantorBase β) (x : ℝ) (n : ℕ) :
    x = ∑ k ∈ Finset.range n, (greedyDigit β x k : ℝ) / baseProd β (k + 1) +
      greedyRem β x n / baseProd β n := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [Finset.sum_range_succ]
    have hb : β n ≠ 0 := hβ.ne_zero n
    have hp : baseProd β n ≠ 0 := hβ.baseProd_ne_zero n
    have hrem : greedyRem β x (n + 1) = β n * greedyRem β x n - (greedyDigit β x n : ℝ) :=
      greedyRem_succ β x n
    have hbp : baseProd β (n + 1) = baseProd β n * β n := baseProd_succ β n
    rw [hrem, hbp]
    calc x = ∑ k ∈ Finset.range n, (greedyDigit β x k : ℝ) / baseProd β (k + 1) +
            greedyRem β x n / baseProd β n := ih
      _ = ∑ k ∈ Finset.range n, (greedyDigit β x k : ℝ) / baseProd β (k + 1) +
            (greedyDigit β x n : ℝ) / (baseProd β n * β n) +
            (β n * greedyRem β x n - (greedyDigit β x n : ℝ)) / (baseProd β n * β n) := by
          field_simp [hb, hp]; ring

/-- Under `IsCantorBase β` and `HasDivergentProd β`, the greedy expansion of every `x ∈ [0, 1]`
is a `β`-representation of `x`. -/
theorem isCantorRep_greedyDigit {β : ℕ → ℝ} (hβ : IsCantorBase β) (hdiv : HasDivergentProd β)
    {x : ℝ} (hx : x ∈ Set.Icc 0 1) : IsCantorRep β x (greedyDigit β x) := by
  rw [isCantorRep_iff, hasSum_iff_tendsto_nat_of_nonneg fun k ↦
    div_nonneg (Nat.cast_nonneg _) (hβ.baseProd_pos (k + 1)).le]
  have hrem_tendsto : Tendsto (fun n : ℕ ↦ greedyRem β x n / baseProd β n) atTop (𝓝 0) := by
    refine squeeze_zero' (eventually_atTop.mpr ⟨1, fun n _ ↦ div_nonneg
      (greedyRem_nonneg hβ hx.1 n) (hβ.baseProd_pos n).le⟩)
      (eventually_atTop.mpr ⟨1, fun n hn ↦ ?_⟩) (hdiv.tendsto_div_nhds_zero 1)
    obtain ⟨m, rfl⟩ := Nat.exists_eq_add_of_le' hn
    exact div_le_div_of_nonneg_right (greedyRem_succ_lt_one β x m).le (hβ.baseProd_pos _).le
  have hsum : (fun n : ℕ ↦ ∑ k ∈ Finset.range n, (greedyDigit β x k : ℝ) / baseProd β (k + 1)) =
      fun n : ℕ ↦ x - greedyRem β x n / baseProd β n := by
    ext n; linarith [greedyDigit_sum_range_add_rem hβ x n]
  rw [hsum]
  simpa using tendsto_const_nhds.sub hrem_tendsto

/-- Lexicographic maximality of `greedyDigit`: every `β`-representation `b` of `x` satisfies
`toLex b ≤ toLex (greedyDigit β x)`. -/
theorem toLex_le_greedyDigit_of_isCantorRep {β : ℕ → ℝ} (hβ : IsCantorBase β) {x : ℝ} {b : ℕ → ℕ}
    (hb : IsCantorRep β x b) : toLex b ≤ toLex (greedyDigit β x) := by
  by_contra! hlt
  obtain ⟨m, hpre, hm⟩ := hlt
  change ∀ j < m, greedyDigit β x j = b j at hpre
  change greedyDigit β x m < b m at hm
  have hsum_le : ∑ j ∈ Finset.range (m + 1), (b j : ℝ) / baseProd β (j + 1) ≤ x :=
    sum_le_hasSum (Finset.range (m + 1)) (fun k _ ↦
      div_nonneg (Nat.cast_nonneg _) (hβ.baseProd_pos (k + 1)).le) hb
  rw [Finset.sum_range_succ] at hsum_le
  have hpre_sum : ∑ j ∈ Finset.range m, (b j : ℝ) / baseProd β (j + 1) =
      ∑ j ∈ Finset.range m, (greedyDigit β x j : ℝ) / baseProd β (j + 1) :=
    Finset.sum_congr rfl fun j hj ↦ by rw [hpre j (Finset.mem_range.mp hj)]
  have hdiv_le : (b m : ℝ) / baseProd β (m + 1) ≤ greedyRem β x m / baseProd β m := by
    linarith [greedyDigit_sum_range_add_rem hβ x m, hsum_le, hpre_sum]
  rw [baseProd_succ] at hdiv_le
  have hmul_le : (b m : ℝ) ≤ β m * greedyRem β x m := by
    have hmul := mul_le_mul_of_nonneg_right hdiv_le (hβ.baseProd_pos m).le
    rw [div_mul_cancel₀ _ (hβ.baseProd_ne_zero m)] at hmul
    have hbm_eq : (b m : ℝ) / (baseProd β m * β m) * baseProd β m = (b m : ℝ) / β m := by
      field_simp [hβ.baseProd_ne_zero m, hβ.ne_zero m]
    rw [hbm_eq, div_le_iff₀ (hβ.pos m)] at hmul
    linarith
  have hbm_ge : (greedyDigit β x m : ℝ) + 1 ≤ (b m : ℝ) := by exact_mod_cast hm
  have hlt_fl : β m * greedyRem β x m < (greedyDigit β x m : ℝ) + 1 :=
    Nat.lt_floor_add_one (β m * greedyRem β x m)
  linarith

/-- Weak lexicographic monotonicity of `x ↦ toLex (greedyDigit β x)` on `ℝ` for a Cantor real base
`β`. -/
theorem monotone_toLex_greedyDigit {β : ℕ → ℝ} (hβ : IsCantorBase β) :
    Monotone (fun x : ℝ ↦ toLex (greedyDigit β x)) := by
  intro x y hxy
  by_contra! hlt
  obtain ⟨m, hpre, hm⟩ := hlt
  change ∀ j < m, greedyDigit β y j = greedyDigit β x j at hpre
  change greedyDigit β y m < greedyDigit β x m at hm
  have hpre_sum : ∑ j ∈ Finset.range m, (greedyDigit β y j : ℝ) / baseProd β (j + 1) =
      ∑ j ∈ Finset.range m, (greedyDigit β x j : ℝ) / baseProd β (j + 1) :=
    Finset.sum_congr rfl fun j hj ↦ by rw [hpre j (Finset.mem_range.mp hj)]
  have hrem_div : greedyRem β x m / baseProd β m ≤ greedyRem β y m / baseProd β m := by
    linarith [greedyDigit_sum_range_add_rem hβ x m, greedyDigit_sum_range_add_rem hβ y m, hpre_sum]
  have hrem_le : greedyRem β x m ≤ greedyRem β y m :=
    (div_le_div_iff_of_pos_right (hβ.baseProd_pos m)).mp hrem_div
  have hfl_le : greedyDigit β x m ≤ greedyDigit β y m :=
    Nat.floor_mono (mul_le_mul_of_nonneg_left hrem_le (hβ.pos m).le)
  omega

/-- Strict lexicographic monotonicity of `x ↦ toLex (greedyDigit β x)` on `[0, 1]` under
`IsCantorBase β` and `HasDivergentProd β`. -/
theorem strictMonoOn_toLex_greedyDigit {β : ℕ → ℝ} (hβ : IsCantorBase β)
    (hdiv : HasDivergentProd β) :
    StrictMonoOn (fun x : ℝ ↦ toLex (greedyDigit β x)) (Set.Icc 0 1) := by
  intro x hx y hy hxy
  refine lt_of_le_of_ne (monotone_toLex_greedyDigit hβ hxy.le) fun heq ↦ ?_
  have hd_eq : greedyDigit β x = greedyDigit β y := toLex.injective heq
  have hx_rep := isCantorRep_greedyDigit hβ hdiv hx
  have hy_rep := isCantorRep_greedyDigit hβ hdiv hy
  rw [hd_eq] at hx_rep
  exact hxy.ne (hx_rep.unique hy_rep)

/-- Injectivity of `greedyDigit β` on `[0, 1]` under `IsCantorBase β` and `HasDivergentProd β`. -/
theorem injOn_greedyDigit_Icc {β : ℕ → ℝ} (hβ : IsCantorBase β) (hdiv : HasDivergentProd β) :
    Set.InjOn (greedyDigit β) (Set.Icc 0 1) :=
  (strictMonoOn_toLex_greedyDigit hβ hdiv).injOn.of_comp (g := toLex)

/-! ### 3. Explicit Greedy Expansions, Cylinder Intervals, and Constant-Base Witness -/

@[simp, grind =] theorem greedyRem_zero_left (β : ℕ → ℝ) (k : ℕ) : greedyRem β 0 k = 0 := by
  induction k with
  | zero => rfl
  | succ k ih => simp [greedyDigit_def, ih]

@[simp, grind =] theorem greedyDigit_zero (β : ℕ → ℝ) : greedyDigit β 0 = 0 := by
  ext k; simp [greedyDigit_def]

/-- Dividing `t ∈ [0, 1)` by `baseProd β n` stays in `[0, 1)`. -/
theorem div_baseProd_mem_Ico {β : ℕ → ℝ} (hβ : IsCantorBase β) {t : ℝ} (ht : t ∈ Set.Ico 0 1)
    (n : ℕ) : t / baseProd β n ∈ Set.Ico 0 1 :=
  ⟨div_nonneg ht.1 (hβ.baseProd_pos n).le,
    (div_le_self ht.1 (hβ.one_le_baseProd n)).trans_lt ht.2⟩

private lemma greedyRem_div_baseProd_aux {β : ℕ → ℝ} (hβ : IsCantorBase β) {t : ℝ}
    (ht : t ∈ Set.Ico 0 1) :
    ∀ (n k : ℕ), k ≤ n →
      greedyRem β (t / baseProd β n) k = t / baseProd (shiftBase β k) (n - k) ∧
        (k < n → greedyDigit β (t / baseProd β n) k = 0)
  | n, 0, _ => by
    refine ⟨by simp, fun hn ↦ ?_⟩
    rw [greedyDigit_def, greedyRem_zero]
    have hbp : baseProd β n = β 0 * baseProd (shiftBase β 1) (n - 1) := by
      have := baseProd_add β 1 (n - 1)
      rw [Nat.add_sub_of_le hn, baseProd_succ, baseProd_zero, one_mul] at this
      exact this
    have hmul : β 0 * (t / baseProd β n) = t / baseProd (shiftBase β 1) (n - 1) := by
      rw [hbp]
      field_simp [hβ.ne_zero 0, (hβ.shiftBase 1).baseProd_ne_zero (n - 1)]
    rw [hmul]
    exact Nat.floor_eq_zero.mpr (div_baseProd_mem_Ico (hβ.shiftBase 1) ht (n - 1)).2
  | n, k + 1, hkn => by
    obtain ⟨hrem_k, hdig_k⟩ := greedyRem_div_baseProd_aux hβ ht n k (Nat.le_of_succ_le hkn)
    have hd0 : greedyDigit β (t / baseProd β n) k = 0 := hdig_k (Nat.lt_of_succ_le hkn)
    have hbp : baseProd (shiftBase β k) (n - k) =
        β k * baseProd (shiftBase β (k + 1)) (n - (k + 1)) := by
      have h1 := baseProd_add (shiftBase β k) 1 (n - (k + 1))
      have hsub : 1 + (n - (k + 1)) = n - k := by omega
      rw [hsub, baseProd_succ, baseProd_zero, one_mul, shiftBase_apply, add_zero,
        shiftBase_shiftBase] at h1
      exact h1
    have hrem_succ : greedyRem β (t / baseProd β n) (k + 1) =
        t / baseProd (shiftBase β (k + 1)) (n - (k + 1)) := by
      rw [greedyRem_succ, hd0, Nat.cast_zero, sub_zero, hrem_k, hbp]
      field_simp [hβ.ne_zero k, (hβ.shiftBase (k + 1)).baseProd_ne_zero (n - (k + 1))]
    refine ⟨hrem_succ, fun hlt ↦ ?_⟩
    rw [greedyDigit_def, hrem_succ]
    have hbp2 : baseProd (shiftBase β (k + 1)) (n - (k + 1)) =
        β (k + 1) * baseProd (shiftBase β (k + 2)) (n - (k + 2)) := by
      have h1 := baseProd_add (shiftBase β (k + 1)) 1 (n - (k + 2))
      have hsub : 1 + (n - (k + 2)) = n - (k + 1) := by omega
      rw [hsub, baseProd_succ, baseProd_zero, one_mul, shiftBase_apply, add_zero,
        shiftBase_shiftBase] at h1
      exact h1
    rw [hbp2]
    have hmul2 : β (k + 1) * (t / (β (k + 1) * baseProd (shiftBase β (k + 2)) (n - (k + 2)))) =
        t / baseProd (shiftBase β (k + 2)) (n - (k + 2)) := by
      field_simp [hβ.ne_zero (k + 1), (hβ.shiftBase (k + 2)).baseProd_ne_zero (n - (k + 2))]
    rw [hmul2]
    exact Nat.floor_eq_zero.mpr (div_baseProd_mem_Ico (hβ.shiftBase (k + 2)) ht (n - (k + 2))).2

/-- For `t ∈ [0, 1)` and any `n : ℕ`, `t / baseProd β n` has greedy digit `0` for `k < n` and
`greedyDigit (shiftBase β n) t (k - n)` for `k ≥ n`. -/
theorem greedyDigit_div_baseProd {β : ℕ → ℝ} (hβ : IsCantorBase β) {t : ℝ} (ht : t ∈ Set.Ico 0 1)
    (n k : ℕ) :
    greedyDigit β (t / baseProd β n) k =
      if k < n then 0 else greedyDigit (shiftBase β n) t (k - n) := by
  split_ifs with hkn
  · exact (greedyRem_div_baseProd_aux hβ ht n k hkn.le).2 hkn
  · have hrem_n : greedyRem β (t / baseProd β n) n = t := by
      simpa using (greedyRem_div_baseProd_aux hβ ht n n le_rfl).1
    rw [show k = n + (k - n) by omega, greedyDigit_add, hrem_n, Nat.add_sub_cancel_left]

/-- For `1 ≤ n` and `IsCantorBase β`, `1 / baseProd β n ∈ (0, 1)`. -/
theorem inv_baseProd_mem_Ioo {β : ℕ → ℝ} (hβ : IsCantorBase β) {n : ℕ} (hn : 1 ≤ n) :
    1 / baseProd β n ∈ Set.Ioo 0 1 :=
  ⟨div_pos zero_lt_one (hβ.baseProd_pos n), div_lt_one (hβ.baseProd_pos n) |>.mpr
    (hβ.one_lt_baseProd hn)⟩

/-- For `1 ≤ n` and `IsCantorBase β`, `1 / baseProd β n` has greedy digit `1` at `n - 1` and `0`
at every other index. -/
theorem greedyDigit_inv_baseProd {β : ℕ → ℝ} (hβ : IsCantorBase β) {n : ℕ} (hn : 1 ≤ n) (k : ℕ) :
    greedyDigit β (1 / baseProd β n) k = if k = n - 1 then 1 else 0 := by
  obtain ⟨m, rfl⟩ := Nat.exists_eq_add_of_le' hn
  have h1 : 1 / baseProd β (m + 1) = (1 / β m) / baseProd β m := by
    rw [baseProd_succ, div_div, mul_comm]
  have ht : 1 / β m ∈ Set.Ico 0 1 :=
    ⟨div_nonneg zero_le_one (hβ.pos m).le, (div_lt_one (hβ.pos m)).mpr (hβ m)⟩
  rw [h1, greedyDigit_div_baseProd hβ ht m k, Nat.add_sub_cancel]
  by_cases hkm : k < m
  · have hne : k ≠ m := by omega
    rw [ite_eq_left hkm, ite_eq_right hne]
  · rw [ite_eq_right hkm]
    by_cases hkeq : k = m
    · subst hkeq
      rw [ite_eq_left rfl, Nat.sub_self, greedyDigit_def, greedyRem_zero, shiftBase_apply, add_zero,
        mul_one_div_cancel (hβ.ne_zero k), Nat.floor_one]
    · rw [ite_eq_right hkeq]
      obtain ⟨j, hj⟩ : ∃ j, k - m = j + 1 := Nat.exists_eq_succ_of_ne_zero (by omega)
      have hr1 : greedyRem (shiftBase β m) (1 / β m) 1 = 0 := by
        rw [greedyRem_succ, greedyDigit_def, greedyRem_zero, shiftBase_apply, add_zero,
          mul_one_div_cancel (hβ.ne_zero m), Nat.floor_one, Nat.cast_one, sub_self]
      rw [hj, show j + 1 = 1 + j by omega, greedyDigit_add, hr1, greedyDigit_zero, Pi.zero_apply]

/-- For `IsCantorBase β` and any `k, ℓ : ℕ`, setting `a = 1 / baseProd β (k + 1)`, there exists
`b` with `a < b < 1` such that every `x ∈ [a, b)` has greedy prefix `0^k 1 0^ℓ`. -/
theorem exists_Ioo_subset_Ico_with_prefix {β : ℕ → ℝ} (hβ : IsCantorBase β) (k ℓ : ℕ) :
    ∃ b : ℝ, 1 / baseProd β (k + 1) < b ∧ b < 1 ∧
      ∀ x ∈ Set.Ico (1 / baseProd β (k + 1)) b,
        (∀ j < k, greedyDigit β x j = 0) ∧
          greedyDigit β x k = 1 ∧
          (∀ j, k < j → j ≤ k + ℓ → greedyDigit β x j = 0) := by
  let δ₀ : ℝ := min ((β k - 1) / 2) (1 / baseProd (shiftBase β (k + 1)) ℓ)
  have hδ₀_pos : 0 < δ₀ := lt_min (by linarith [hβ k])
    (div_pos zero_lt_one ((hβ.shiftBase (k + 1)).baseProd_pos ℓ))
  have hδ₀_le_one : δ₀ ≤ 1 := (min_le_right _ _).trans
    (div_le_one ((hβ.shiftBase (k + 1)).baseProd_pos ℓ) |>.mpr
      ((hβ.shiftBase (k + 1)).one_le_baseProd ℓ))
  let b : ℝ := (1 + δ₀) / baseProd β (k + 1)
  have hb_gt : 1 / baseProd β (k + 1) < b :=
    div_lt_div_of_pos_right (by linarith) (hβ.baseProd_pos (k + 1))
  have hb_lt : b < 1 := by
    have h1 : 1 + δ₀ < β k := by
      have := min_le_left ((β k - 1) / 2) (1 / baseProd (shiftBase β (k + 1)) ℓ)
      linarith [hβ k]
    have h2 : β k ≤ baseProd β (k + 1) := by
      rw [baseProd_succ]
      exact le_mul_of_one_le_left (hβ.pos k).le (hβ.one_le_baseProd k)
    exact (div_lt_one (hβ.baseProd_pos (k + 1))).mpr (h1.trans_le h2)
  refine ⟨b, hb_gt, hb_lt, fun x hx ↦ ?_⟩
  let u : ℝ := x * baseProd β (k + 1) - 1
  have hu0 : 0 ≤ u := by
    have := (div_le_iff₀ (hβ.baseProd_pos (k + 1))).mp hx.1
    linarith
  have hu_lt : u < δ₀ := by
    have := (lt_div_iff₀ (hβ.baseProd_pos (k + 1))).mp hx.2
    linarith
  let t : ℝ := (1 + u) / β k
  have ht_mem : t ∈ Set.Ico 0 1 := by
    refine ⟨div_nonneg (by linarith) (hβ.pos k).le, (div_lt_one (hβ.pos k)).mpr ?_⟩
    have := min_le_left ((β k - 1) / 2) (1 / baseProd (shiftBase β (k + 1)) ℓ)
    linarith [hβ k]
  have hx_eq : x = t / baseProd β k := by
    have hxp : x = (1 + u) / baseProd β (k + 1) := by
      dsimp [u]
      rw [add_sub_cancel, mul_div_cancel_right₀ _ (hβ.baseProd_ne_zero (k + 1))]
    rw [hxp, baseProd_succ, div_div, mul_comm (baseProd β k)]
  have hdk : greedyDigit (shiftBase β k) t 0 = 1 := by
    rw [greedyDigit_def, greedyRem_zero, shiftBase_apply, add_zero,
      mul_div_cancel₀ _ (hβ.ne_zero k)]
    exact Nat.floor_eq_iff (by linarith) |>.mpr
      ⟨by norm_num; linarith, by norm_num; linarith [hu_lt, hδ₀_le_one]⟩
  have hrk : greedyRem (shiftBase β k) t 1 = u := by
    rw [greedyRem_succ, hdk, Nat.cast_one, greedyRem_zero, shiftBase_apply, add_zero,
      mul_div_cancel₀ _ (hβ.ne_zero k)]
    ring
  refine ⟨fun j hj ↦ ?_, ?_, fun j hjk hjℓ ↦ ?_⟩
  · rw [hx_eq, greedyDigit_div_baseProd hβ ht_mem k j, ite_eq_left hj]
  · rw [hx_eq, greedyDigit_div_baseProd hβ ht_mem k k, ite_eq_right (lt_irrefl k),
      Nat.sub_self, hdk]
  · let w : ℝ := u * baseProd (shiftBase β (k + 1)) ℓ
    have hw_mem : w ∈ Set.Ico 0 1 := by
      refine ⟨mul_nonneg hu0 ((hβ.shiftBase (k + 1)).baseProd_pos ℓ).le, ?_⟩
      have hu_div : u < 1 / baseProd (shiftBase β (k + 1)) ℓ := hu_lt.trans_le (min_le_right _ _)
      exact (lt_div_iff₀ ((hβ.shiftBase (k + 1)).baseProd_pos ℓ)).mp hu_div
    have hu_eq : u = w / baseProd (shiftBase β (k + 1)) ℓ := by
      dsimp [w]
      rw [mul_div_cancel_right₀ _ ((hβ.shiftBase (k + 1)).baseProd_ne_zero ℓ)]
    rw [hx_eq, greedyDigit_div_baseProd hβ ht_mem k j, ite_eq_right (by omega),
      show j - k = 1 + (j - (k + 1)) by omega, greedyDigit_add, hrk, shiftBase_shiftBase, hu_eq,
      greedyDigit_div_baseProd (hβ.shiftBase (k + 1)) hw_mem ℓ (j - (k + 1)),
      ite_eq_left (by omega)]

/-- The constant binary base `β k = 2` is a Cantor real base. -/
theorem isCantorBase_const_two : IsCantorBase (fun _ : ℕ ↦ (2 : ℝ)) :=
  fun _ ↦ one_lt_two

/-- The constant binary base `β k = 2` has a divergent infinite product. -/
theorem hasDivergentProd_const_two : HasDivergentProd (fun _ : ℕ ↦ (2 : ℝ)) := by
  rw [hasDivergentProd_iff]
  refine (tendsto_pow_atTop_atTop_of_one_lt one_lt_two).congr fun n ↦ ?_
  simp [baseProd_def]

end Numeration
