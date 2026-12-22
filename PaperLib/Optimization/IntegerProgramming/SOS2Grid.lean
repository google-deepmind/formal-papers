/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import PaperLib.Optimization.Benders.IntegerLShaped
public import PaperLib.Optimization.IntegerProgramming.BlockFixing
public import PaperLib.Optimization.IntegerProgramming.Sos2.Basic
public import Mathlib.Algebra.Order.Floor.Ring
public import Mathlib.Analysis.Convex.Hull
public import Mathlib.Data.Set.Card
public import Mathlib.Topology.Instances.Real.Lemmas

import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Data.Fin.VecNotation
import Mathlib.Data.Fintype.Pi
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum

/-!
# Special Ordered Sets of Type 2 (`SOS2`) and One-Dimensional Breakpoint Grids

Reusable mixed-integer optimization infrastructure for Special Ordered Sets of type 2 (`SOS2`),
binary `SOS2` selector families, and non-uniform one-dimensional breakpoint grids over `ℝ`,
factored onto the canonical `PaperLib.Optimization.IsSos2`, `PaperLib.Optimization.BreakpointGrid`,
`PaperLib.Optimization.IsGridWeights`, and `PaperLib.Optimization.BreakpointGrid.gridWeights`
carriers in `PaperLib.Optimization.IntegerProgramming.Sos2.Basic`:

1. **`SOS2` vectors and integer ceiling**: `IsSOS2` on `Fin m → ℝ` (defined via
   `PaperLib.Optimization.IsSos2 (fun k ↦ |v k|)` and sign-equivalent to `IsSos2` on nonnegative
   vectors via `isSOS2_iff_isSos2`), adjacent-pair support bounds (`ncard ≤ 2`), coordinatewise
   integer ceiling `ceilVec`, least-binary-dominator property `ceilVec_le_of_le_isBinaryVec`, and
   binary domination characterization `IsUnitIntervalVec v ∧ IsSOS2 v ↔ ∃ ζ, IsBinaryVec ζ ∧
   IsSOS2 ζ ∧ v ≤ ζ` for nonnegative `v`.
2. **Binary `SOS2` selector families**: `IsSOS2Selector`, finiteness of selector and joint
   selector-binary pools (`finite_sos2Selector`, `finite_sos2Selector_prod_binary`), and
   preservation under coordinatewise ceilings (`isSOS2Selector_ceilVec`).
3. **One-dimensional breakpoint grids and barycentric weights**: `BreakpointGrid m`,
   `IsGridWeights g x ξ`, and `BreakpointGrid.gridWeights` aliased directly to the canonical
   `PaperLib.Optimization` carriers, with global existence and uniqueness on
   `[g.minPoint, g.maxPoint]`, nodal and affine segment formulas, continuity on
   `[g.minPoint, g.maxPoint]`, convex-hull identity `convexHull ℝ (Set.range g.point) =
   Set.Icc g.minPoint g.maxPoint`, and adjacent-cell localization under `ξ ≤ ζ`.
4. **Non-vacuity witness**: private `3`-breakpoint non-uniform grid witness `[0, 1, 4]` verifying
   unique fractional barycentric weights and `SOS2` binary ceiling at an interior point.

## Main declarations

- **`SOS2` vectors & ceiling**: `IsSOS2`, `isSOS2_def`, `isSOS2_iff`, `isSOS2_iff_isSos2`,
  `isSOS2_zero`, `isSOS2_single`, `isSOS2_pair_succ`, `IsSOS2.exists_adjacent_pair`,
  `IsSOS2.exists_pair_lt`, `IsSOS2.ncard_support_le_two`, `ceilVec`, `ceilVec_def`,
  `ceilVec_apply`, `le_ceilVec`, `ceilVec_eq_ite_of_mem_Icc`, `isBinaryVec_ceilVec`,
  `ceilVec_le_of_le_isBinaryVec`, `isSOS2_ceilVec`, `isSOS2_iff_exists_binary_ge`.
- **Binary `SOS2` selectors**: `IsSOS2Selector`, `isSOS2Selector_def`, `isSOS2Selector_iff`,
  `finite_sos2Selector`, `finite_sos2Selector_prod_binary`, `isSOS2Selector_ceilVec`,
  `isSOS2Selector_has_one_of_sum_eq_one`, `IsSOS2Selector.exists_pair_succ`.
- **1D grids & weights**: `BreakpointGrid`, `BreakpointGrid.minPoint`, `BreakpointGrid.maxPoint`,
  `BreakpointGrid.minPoint_le_maxPoint`, `BreakpointGrid.point_mem_Icc`, `IsGridWeights`,
  `isGridWeights_def`, `isGridWeights_iff`, `IsGridWeights.unique`,
  `exists_isGridWeights_of_mem_Icc`, `existsUnique_isGridWeights_of_mem_Icc`,
  `BreakpointGrid.gridWeights`, `BreakpointGrid.gridWeights_def`, `isGridWeights_gridWeights`,
  `gridWeights_eq_of_isGridWeights`, `BreakpointGrid.gridWeights_point`, `gridWeights_segment`,
  `continuousOn_gridWeights`, `IsGridWeights.mem_cell_of_le_sos2`,
  `BreakpointGrid.convexHull_point_eq_Icc`.

## References

- L. Wolsey, *Integer Programming*, Wiley, 2020, `doi:10.1002/9781119606475`.
-/

public section

namespace Optimization.MultilinearInterp

/-! ### 1. `SOS2` vectors and binary ceiling characterization -/

section SOS2

/-- A vector `v : Fin m → ℝ` satisfies the Special Ordered Set of type 2 (`SOS2`) condition if
any two indices with nonzero entries are consecutive (at distance at most `1`). Factored onto
`PaperLib.Optimization.IsSos2` via coordinatewise absolute values (`0 < |v k| ↔ v k ≠ 0`). -/
@[expose]
def IsSOS2 {m : ℕ} (v : Fin m → ℝ) : Prop :=
  match m with
  | 0 => True
  | _ + 1 => PaperLib.Optimization.IsSos2 (fun k ↦ |v k|)

/-- Definitional equality for `IsSOS2`. -/
lemma isSOS2_def {m : ℕ} (v : Fin m → ℝ) :
    IsSOS2 v =
      (∀ k₁ k₂ : Fin m, v k₁ ≠ 0 → v k₂ ≠ 0 →
        (k₁ : ℕ) ≤ (k₂ : ℕ) + 1 ∧ (k₂ : ℕ) ≤ (k₁ : ℕ) + 1) := by
  cases m with
  | zero => exact propext (by simp [IsSOS2])
  | succ m => exact propext (PaperLib.Optimization.isSos2_abs_iff v)

@[simp, grind =]
lemma isSOS2_iff {m : ℕ} {v : Fin m → ℝ} :
    IsSOS2 v ↔
      ∀ k₁ k₂ : Fin m, v k₁ ≠ 0 → v k₂ ≠ 0 →
        (k₁ : ℕ) ≤ (k₂ : ℕ) + 1 ∧ (k₂ : ℕ) ≤ (k₁ : ℕ) + 1 :=
  (isSOS2_def v).to_iff

/-- Sign-equivalence bridge: on nonnegative vectors `v : Fin (m + 1) → ℝ`, `IsSOS2 v` coincides
with the canonical `PaperLib.Optimization.IsSos2 v` predicate. -/
theorem isSOS2_iff_isSos2 {m : ℕ} {v : Fin (m + 1) → ℝ} (hv : ∀ k, 0 ≤ v k) :
    IsSOS2 v ↔ PaperLib.Optimization.IsSos2 v :=
  PaperLib.Optimization.isSos2_abs_iff_of_nonneg hv

/-- The zero vector satisfies `IsSOS2`. -/
theorem isSOS2_zero (m : ℕ) : IsSOS2 (0 : Fin m → ℝ) := by
  cases m with
  | zero => trivial
  | succ m =>
    have h : (fun k : Fin (m + 1) ↦ |(0 : Fin (m + 1) → ℝ) k|) = (0 : Fin (m + 1) → ℝ) := by
      ext k; simp
    change PaperLib.Optimization.IsSos2 (fun k : Fin (m + 1) ↦ |(0 : Fin (m + 1) → ℝ) k|)
    rw [h]
    exact PaperLib.Optimization.isSos2_zero m

/-- A vector supported at a single coordinate satisfies `IsSOS2`. -/
theorem isSOS2_single {m : ℕ} (k : Fin m) (a : ℝ) : IsSOS2 (Pi.single k a) := by
  cases m with
  | zero => exact k.elim0
  | succ m =>
    have h : (fun j : Fin (m + 1) ↦ |((Pi.single k a : Fin (m + 1) → ℝ) j)|) =
        (Pi.single k |a| : Fin (m + 1) → ℝ) := by
      ext j
      by_cases hj : j = k <;> simp [hj]
    simpa [IsSOS2, h] using PaperLib.Optimization.isSos2_pi_single k |a|

/-- A linear combination of two consecutive coordinate basis vectors satisfies `IsSOS2`. -/
theorem isSOS2_pair_succ {m : ℕ} (k : Fin m) (a b : ℝ) :
    IsSOS2 (fun j : Fin (m + 1) ↦ (if j = k.castSucc then a else 0) +
      (if j = k.succ then b else 0)) := by
  have hne : k.castSucc ≠ k.succ := Fin.ne_of_lt k.castSucc_lt_succ
  have h : (fun j : Fin (m + 1) ↦
      |(if j = k.castSucc then a else 0) + (if j = k.succ then b else 0)|) =
      (fun j : Fin (m + 1) ↦ (if j = k.castSucc then |a| else 0) +
        (if j = k.succ then |b| else 0)) := by
    ext j
    by_cases h1 : j = k.castSucc
    · subst h1; simp [hne]
    · by_cases h2 : j = k.succ
      · subst h2; simp [h1]
      · simp [h1, h2]
  simpa [IsSOS2, h] using PaperLib.Optimization.isSos2_pair_succ k |a| |b|

/-- Every `SOS2` vector on `Fin (m + 1)` has all nonzero entries contained in `{k, k + 1}` for
some `k : Fin (m + 1)`. -/
theorem IsSOS2.exists_adjacent_pair {m : ℕ} {v : Fin (m + 1) → ℝ} (hv : IsSOS2 v) :
    ∃ k : Fin (m + 1), ∀ j : Fin (m + 1), v j ≠ 0 → j = k ∨ (j : ℕ) = (k : ℕ) + 1 := by
  obtain ⟨k, hk⟩ := PaperLib.Optimization.IsSos2.exists_adjacent_pair (fun _ ↦ abs_nonneg _) hv
  exact ⟨k, fun j hj ↦ hk j (abs_ne_zero.mpr hj)⟩

/-- When the ambient dimension is `m + 2`, every `SOS2` vector has all nonzero entries contained in
`{k.castSucc, k.succ}` for some `k : Fin (m + 1)`. -/
theorem IsSOS2.exists_pair_lt {m : ℕ} {v : Fin (m + 2) → ℝ} (hv : IsSOS2 v) :
    ∃ k : Fin (m + 1), ∀ j : Fin (m + 2), v j ≠ 0 →
      (j : ℕ) = (k : ℕ) ∨ (j : ℕ) = (k : ℕ) + 1 := by
  obtain ⟨k, hk⟩ := PaperLib.Optimization.IsSos2.exists_adjacent_support
    (Nat.succ_pos m) (fun _ ↦ abs_nonneg _) hv
  refine ⟨k, fun j hj ↦ ?_⟩
  by_cases h1 : j = k.castSucc
  · left; simp [h1]
  · by_cases h2 : j = k.succ
    · right; simp [h2]
    · exact absurd (abs_eq_zero.mp (hk j h1 h2)) hj

/-- Every `SOS2` vector has at most `2` nonzero entries. -/
theorem IsSOS2.ncard_support_le_two {m : ℕ} {v : Fin m → ℝ} (hv : IsSOS2 v) :
    {k : Fin m | v k ≠ 0}.ncard ≤ 2 := by
  cases m with
  | zero =>
    have hempty : {k : Fin 0 | v k ≠ 0} = ∅ := by
      ext k; exact k.elim0
    rw [hempty, Set.ncard_empty]
    omega
  | succ m =>
    have hset : {k : Fin (m + 1) | v k ≠ 0} = {k : Fin (m + 1) | |v k| ≠ 0} := by
      ext k; exact abs_ne_zero.symm
    rw [hset]
    exact PaperLib.Optimization.IsSos2.ncard_support_le_two (fun _ ↦ abs_nonneg _) hv

/-- Coordinatewise integer ceiling `ceilVec v k = ⌈v k⌉` cast to `ℝ`. -/
noncomputable def ceilVec {m : ℕ} (v : Fin m → ℝ) (k : Fin m) : ℝ :=
  ((⌈v k⌉ : ℤ) : ℝ)

/-- Definitional equality for `ceilVec`. -/
lemma ceilVec_def {m : ℕ} (v : Fin m → ℝ) (k : Fin m) :
    ceilVec v k = ((⌈v k⌉ : ℤ) : ℝ) :=
  by rfl

@[simp, grind =]
lemma ceilVec_apply {m : ℕ} (v : Fin m → ℝ) (k : Fin m) :
    ceilVec v k = ((⌈v k⌉ : ℤ) : ℝ) :=
  by rfl

/-- Every vector lies coordinatewise below its integer ceiling `ceilVec v`. -/
theorem le_ceilVec {m : ℕ} (v : Fin m → ℝ) : v ≤ ceilVec v :=
  fun k ↦ Int.le_ceil (v k)

/-- On `[0, 1]`, `ceilVec v k` equals `0` when `v k = 0` and `1` otherwise. -/
theorem ceilVec_eq_ite_of_mem_Icc {m : ℕ} {v : Fin m → ℝ} {k : Fin m}
    (hk : v k ∈ Set.Icc (0 : ℝ) 1) :
    ceilVec v k = if v k = 0 then 0 else 1 := by
  rw [ceilVec_apply]
  by_cases h0 : v k = 0
  · simp [h0]
  · rw [ite_eq_right h0]
    have hpos : (0 : ℝ) < v k := lt_of_le_of_ne hk.1 (Ne.symm h0)
    have hceil : ⌈v k⌉ = 1 :=
      Int.ceil_eq_iff.mpr ⟨by norm_num; exact hpos, by norm_num; exact hk.2⟩
    simp [hceil]

/-- The ceiling of any vector in `[0, 1]^m` is binary. -/
theorem isBinaryVec_ceilVec {m : ℕ} {v : Fin m → ℝ} (hv : IsUnitIntervalVec v) :
    IsBinaryVec (ceilVec v) := by
  intro k
  rw [ceilVec_eq_ite_of_mem_Icc (hv k)]
  split_ifs
  · exact isBinary_zero
  · exact isBinary_one

/-- For `v ∈ [0, 1]^m` and any binary dominating vector `ζ` (`v ≤ ζ`), `ceilVec v ≤ ζ`:
`ceilVec v` is the coordinatewise least binary vector dominating `v`. -/
theorem ceilVec_le_of_le_isBinaryVec {m : ℕ} {v ζ : Fin m → ℝ} (hv : IsUnitIntervalVec v)
    (hbin : IsBinaryVec ζ) (hle : v ≤ ζ) :
    ceilVec v ≤ ζ := by
  intro k
  rw [ceilVec_eq_ite_of_mem_Icc (hv k)]
  split_ifs with h0
  · exact (hbin.isUnitIntervalVec k).1
  · have hpos : (0 : ℝ) < v k := lt_of_le_of_ne (hv k).1 (Ne.symm h0)
    have hζ1 : ζ k = 1 := (hbin k).resolve_left (lt_of_lt_of_le hpos (hle k)).ne'
    rw [hζ1]

/-- For `v ∈ [0, 1]^m`, `ceilVec v` preserves the `SOS2` condition. -/
theorem isSOS2_ceilVec {m : ℕ} {v : Fin m → ℝ} (hv : IsUnitIntervalVec v) (hsos : IsSOS2 v) :
    IsSOS2 (ceilVec v) := by
  rw [isSOS2_iff] at hsos ⊢
  intro k₁ k₂ h₁ h₂
  have hv₁ : v k₁ ≠ 0 := by
    intro hz
    apply h₁
    rw [ceilVec_eq_ite_of_mem_Icc (hv k₁), ite_eq_left hz]
  have hv₂ : v k₂ ≠ 0 := by
    intro hz
    apply h₂
    rw [ceilVec_eq_ite_of_mem_Icc (hv k₂), ite_eq_left hz]
  exact hsos k₁ k₂ hv₁ hv₂

/-- Binary `SOS2` domination characterization: for a nonnegative vector `v : Fin m → ℝ`,
`IsUnitIntervalVec v ∧ IsSOS2 v` holds if and only if there exists a binary `SOS2` vector
`ζ` satisfying `v ≤ ζ`. -/
theorem isSOS2_iff_exists_binary_ge {m : ℕ} {v : Fin m → ℝ} (hv0 : ∀ k, 0 ≤ v k) :
    (IsUnitIntervalVec v ∧ IsSOS2 v) ↔
      ∃ ζ : Fin m → ℝ, IsBinaryVec ζ ∧ IsSOS2 ζ ∧ v ≤ ζ := by
  refine ⟨fun ⟨hv, hsos⟩ ↦ ⟨ceilVec v, isBinaryVec_ceilVec hv, isSOS2_ceilVec hv hsos,
      le_ceilVec v⟩, ?_⟩
  rintro ⟨ζ, hbin, hsos, hle⟩
  rw [isSOS2_iff] at hsos
  refine ⟨fun k ↦ ⟨hv0 k, le_trans (hle k) (hbin.isUnitIntervalVec k).2⟩,
    isSOS2_iff.mpr fun k₁ k₂ h₁ h₂ ↦ ?_⟩
  have hz₁ : ζ k₁ ≠ 0 := fun hz ↦ h₁ (le_antisymm (hz ▸ hle k₁) (hv0 k₁))
  have hz₂ : ζ k₂ ≠ 0 := fun hz ↦ h₂ (le_antisymm (hz ▸ hle k₂) (hv0 k₂))
  exact hsos k₁ k₂ hz₁ hz₂

end SOS2

/-! ### 2. Binary `SOS2` selector families -/

section Selectors

/-- Family of binary `SOS2` selector vectors `ζ j : Fin (dims j + 1) → ℝ` across `j : Fin n`. -/
def IsSOS2Selector {n : ℕ} {dims : Fin n → ℕ}
    (ζ : ∀ j : Fin n, Fin (dims j + 1) → ℝ) : Prop :=
  ∀ j : Fin n, IsBinaryVec (ζ j) ∧ IsSOS2 (ζ j)

/-- Definitional equality for `IsSOS2Selector`. -/
lemma isSOS2Selector_def {n : ℕ} {dims : Fin n → ℕ}
    (ζ : ∀ j : Fin n, Fin (dims j + 1) → ℝ) :
    IsSOS2Selector ζ = (∀ j : Fin n, IsBinaryVec (ζ j) ∧ IsSOS2 (ζ j)) :=
  by rfl

@[simp, grind =]
lemma isSOS2Selector_iff {n : ℕ} {dims : Fin n → ℕ}
    {ζ : ∀ j : Fin n, Fin (dims j + 1) → ℝ} :
    IsSOS2Selector ζ ↔ ∀ j : Fin n, IsBinaryVec (ζ j) ∧ IsSOS2 (ζ j) :=
  by rfl

/-- Every coordinate vector of an `IsSOS2Selector` is binary. -/
theorem IsSOS2Selector.isBinaryVec {n : ℕ} {dims : Fin n → ℕ}
    {ζ : ∀ j : Fin n, Fin (dims j + 1) → ℝ} (hζ : IsSOS2Selector ζ) (j : Fin n) :
    IsBinaryVec (ζ j) :=
  (hζ j).1

/-- Every coordinate vector of an `IsSOS2Selector` satisfies `IsSOS2`. -/
theorem IsSOS2Selector.isSOS2 {n : ℕ} {dims : Fin n → ℕ}
    {ζ : ∀ j : Fin n, Fin (dims j + 1) → ℝ} (hζ : IsSOS2Selector ζ) (j : Fin n) :
    IsSOS2 (ζ j) :=
  (hζ j).2

/-- The set of binary `SOS2` selectors `ζ : ∀ j : Fin n, Fin (dims j + 1) → ℝ` is finite. -/
theorem finite_sos2Selector {n : ℕ} (dims : Fin n → ℕ) :
    {ζ : ∀ j : Fin n, Fin (dims j + 1) → ℝ | IsSOS2Selector ζ}.Finite := by
  have hbin : {ζ : ∀ j : Fin n, Fin (dims j + 1) → ℝ | ∀ j, IsBinaryVec (ζ j)}.Finite :=
    Set.Finite.pi' fun j ↦ Optimization.finite_isBinaryVec (Fin (dims j + 1))
  exact hbin.subset fun _ h j ↦ (h j).1

/-- The joint set of binary `SOS2` selector and binary variable pairs `(ζ, y)` is finite. -/
theorem finite_sos2Selector_prod_binary {n : ℕ} (dims : Fin n → ℕ) (p : ℕ) :
    {q : (∀ j : Fin n, Fin (dims j + 1) → ℝ) × (Fin p → ℝ) |
      IsSOS2Selector q.1 ∧ IsBinaryVec q.2}.Finite :=
  ((finite_sos2Selector dims).prod (Optimization.finite_isBinaryVec (Fin p))).subset fun _ h ↦ h

/-- Taking coordinatewise ceilings on unit-interval `SOS2` axis weights preserves `IsSOS2Selector`.
-/
theorem isSOS2Selector_ceilVec {n : ℕ} {dims : Fin n → ℕ}
    {ξ : ∀ j : Fin n, Fin (dims j + 1) → ℝ}
    (hunit : ∀ j, IsUnitIntervalVec (ξ j)) (hsos : ∀ j, IsSOS2 (ξ j)) :
    IsSOS2Selector (fun j ↦ ceilVec (ξ j)) :=
  fun j ↦ ⟨isBinaryVec_ceilVec (hunit j), isSOS2_ceilVec (hunit j) (hsos j)⟩

/-- Any binary selector dominating normalized axis weights `ξ` has at least one entry equal to `1`
along every axis. -/
theorem isSOS2Selector_has_one_of_sum_eq_one {n : ℕ} {dims : Fin n → ℕ}
    {ξ ζ : ∀ j : Fin n, Fin (dims j + 1) → ℝ} (hsum : ∀ j, ∑ i, ξ j i = 1)
    (hbin : IsSOS2Selector ζ) (hle : ∀ j, ξ j ≤ ζ j) (j : Fin n) :
    ∃ i : Fin (dims j + 1), ζ j i = 1 := by
  by_contra hnone
  push Not at hnone
  have hzero : ∀ i : Fin (dims j + 1), ζ j i = 0 := fun i ↦
    (hbin.isBinaryVec j i).resolve_right (hnone i)
  have hsumLe : ∑ i : Fin (dims j + 1), ξ j i ≤ ∑ i : Fin (dims j + 1), (0 : ℝ) :=
    Finset.sum_le_sum fun i _ ↦ (hzero i) ▸ hle j i
  simp only [Finset.sum_const_zero, hsum j] at hsumLe
  linarith

/-- On any axis with `0 < dims j`, an `IsSOS2Selector` concentrates its `1` entries in a pair of
consecutive indices `{k, k + 1}`. -/
theorem IsSOS2Selector.exists_pair_succ {n : ℕ} {dims : Fin n → ℕ}
    {ζ : ∀ j : Fin n, Fin (dims j + 1) → ℝ} (hζ : IsSOS2Selector ζ) (j : Fin n)
    (hd : 0 < dims j) :
    ∃ k : Fin (dims j), ∀ i : Fin (dims j + 1), ζ j i = 1 →
      (i : ℕ) = (k : ℕ) ∨ (i : ℕ) = (k : ℕ) + 1 := by
  rcases (hζ.isSOS2 j).exists_adjacent_pair with ⟨k₀, hk₀⟩
  by_cases hlt : (k₀ : ℕ) < dims j
  · refine ⟨⟨k₀, hlt⟩, fun i hi ↦ ?_⟩
    rcases hk₀ i (by simp [hi]) with rfl | hsucc
    · left; rfl
    · right; exact hsucc
  · have hk₀Eq : (k₀ : ℕ) = dims j := by
      have hklt : (k₀ : ℕ) < dims j + 1 := k₀.isLt
      omega
    refine ⟨⟨dims j - 1, Nat.sub_lt hd zero_lt_one⟩, fun i hi ↦ ?_⟩
    rcases hk₀ i (by simp [hi]) with rfl | hsucc
    · right
      dsimp only
      omega
    · exfalso
      have hilt : (i : ℕ) < dims j + 1 := i.isLt
      omega

end Selectors

/-! ### 3. One-dimensional breakpoint grids and barycentric weights -/

section BreakpointGridSection

/-- A non-uniform one-dimensional grid of `m + 1` strictly increasing real breakpoints,
unified with the canonical `PaperLib.Optimization.BreakpointGrid` carrier. -/
abbrev BreakpointGrid := PaperLib.Optimization.BreakpointGrid

namespace BreakpointGrid

/-- Extensionality for `BreakpointGrid`. -/
theorem ext {m : ℕ} {x y : BreakpointGrid m} (h : x.point = y.point) : x = y :=
  PaperLib.Optimization.BreakpointGrid.ext h

/-- Extensionality equivalence for `BreakpointGrid`. -/
theorem ext_iff {m : ℕ} {x y : BreakpointGrid m} : x = y ↔ x.point = y.point :=
  PaperLib.Optimization.BreakpointGrid.ext_iff

variable {m : ℕ} (g : BreakpointGrid m)

/-- Smallest breakpoint in `g`. -/
abbrev minPoint : ℝ := PaperLib.Optimization.BreakpointGrid.minPoint g

/-- Largest breakpoint in `g`. -/
abbrev maxPoint : ℝ := PaperLib.Optimization.BreakpointGrid.maxPoint g

/-- Definitional equality for `BreakpointGrid.minPoint`. -/
lemma minPoint_def : g.minPoint = g.point 0 :=
  PaperLib.Optimization.BreakpointGrid.minPoint_def g

/-- Definitional equality for `BreakpointGrid.maxPoint`. -/
lemma maxPoint_def : g.maxPoint = g.point (Fin.last m) :=
  PaperLib.Optimization.BreakpointGrid.maxPoint_def g

/-- `g.minPoint ≤ g.maxPoint`. -/
theorem minPoint_le_maxPoint : g.minPoint ≤ g.maxPoint :=
  PaperLib.Optimization.BreakpointGrid.minPoint_le_maxPoint g

/-- Every breakpoint of `g` lies in `[g.minPoint, g.maxPoint]`. -/
theorem point_mem_Icc (k : Fin (m + 1)) : g.point k ∈ Set.Icc g.minPoint g.maxPoint :=
  PaperLib.Optimization.BreakpointGrid.point_mem_Icc g k

/-- Monotonicity of `g.point`. -/
theorem point_mono : Monotone g.point :=
  PaperLib.Optimization.BreakpointGrid.point_mono g

end BreakpointGrid

/-- Predicate asserting that `ξ : Fin (m + 1) → ℝ` gives nonnegative `SOS2` barycentric weights
representing `x` on `g : BreakpointGrid m`, unified with `PaperLib.Optimization.IsGridWeights`. -/
abbrev IsGridWeights {m : ℕ} (g : BreakpointGrid m) (x : ℝ) (ξ : Fin (m + 1) → ℝ) : Prop :=
  PaperLib.Optimization.IsGridWeights g x ξ

@[grind =]
lemma isGridWeights_iff {m : ℕ} {g : BreakpointGrid m} {x : ℝ} {ξ : Fin (m + 1) → ℝ} :
    IsGridWeights g x ξ ↔
      (∀ k, 0 ≤ ξ k) ∧ (∑ k, ξ k = 1) ∧ (∑ k, ξ k * g.point k = x) ∧ IsSOS2 ξ := by
  change PaperLib.Optimization.IsGridWeights g x ξ ↔ _
  rw [PaperLib.Optimization.isGridWeights_iff]
  exact ⟨fun ⟨hnn, hsum, hpt, hsos⟩ ↦ ⟨hnn, hsum, hpt, (isSOS2_iff_isSos2 hnn).mpr hsos⟩,
    fun ⟨hnn, hsum, hpt, hsos⟩ ↦ ⟨hnn, hsum, hpt, (isSOS2_iff_isSos2 hnn).mp hsos⟩⟩

/-- Definitional equality for `IsGridWeights`. -/
lemma isGridWeights_def {m : ℕ} (g : BreakpointGrid m) (x : ℝ) (ξ : Fin (m + 1) → ℝ) :
    IsGridWeights g x ξ =
      ((∀ k, 0 ≤ ξ k) ∧ (∑ k, ξ k = 1) ∧ (∑ k, ξ k * g.point k = x) ∧ IsSOS2 ξ) :=
  propext isGridWeights_iff

/-- Nonnegativity of `IsGridWeights` coordinates. -/
theorem IsGridWeights.nonneg {m : ℕ} {g : BreakpointGrid m} {x : ℝ}
    {ξ : Fin (m + 1) → ℝ} (hξ : IsGridWeights g x ξ) (k : Fin (m + 1)) : 0 ≤ ξ k :=
  PaperLib.Optimization.IsGridWeights.nonneg hξ k

/-- Normalization `∑ k, ξ k = 1` for `IsGridWeights`. -/
theorem IsGridWeights.sum_eq_one {m : ℕ} {g : BreakpointGrid m} {x : ℝ}
    {ξ : Fin (m + 1) → ℝ} (hξ : IsGridWeights g x ξ) : ∑ k, ξ k = 1 :=
  PaperLib.Optimization.IsGridWeights.sum_eq_one hξ

/-- Barycentric coordinate identity `∑ k, ξ k * g.point k = x` for `IsGridWeights`. -/
theorem IsGridWeights.sum_mul_point {m : ℕ} {g : BreakpointGrid m} {x : ℝ}
    {ξ : Fin (m + 1) → ℝ} (hξ : IsGridWeights g x ξ) : ∑ k, ξ k * g.point k = x :=
  PaperLib.Optimization.IsGridWeights.sum_mul_point hξ

/-- `SOS2` property for `IsGridWeights`. -/
theorem IsGridWeights.isSOS2 {m : ℕ} {g : BreakpointGrid m} {x : ℝ}
    {ξ : Fin (m + 1) → ℝ} (hξ : IsGridWeights g x ξ) : IsSOS2 ξ :=
  (isSOS2_iff_isSos2 hξ.nonneg).mpr (PaperLib.Optimization.IsGridWeights.isSos2 hξ)

/-- Every grid-weight vector lies in `[0, 1]^(m + 1)`. -/
theorem IsGridWeights.isUnitIntervalVec {m : ℕ} {g : BreakpointGrid m} {x : ℝ}
    {ξ : Fin (m + 1) → ℝ} (hξ : IsGridWeights g x ξ) : IsUnitIntervalVec ξ := by
  intro k
  refine ⟨hξ.nonneg k, ?_⟩
  rw [← hξ.sum_eq_one]
  exact Finset.single_le_sum (fun j _ ↦ hξ.nonneg j) (Finset.mem_univ k)

/-- If `IsGridWeights g x ξ`, then `x` lies in `[g.minPoint, g.maxPoint]`. -/
theorem IsGridWeights.mem_Icc {m : ℕ} {g : BreakpointGrid m} {x : ℝ}
    {ξ : Fin (m + 1) → ℝ} (hξ : IsGridWeights g x ξ) :
    x ∈ Set.Icc g.minPoint g.maxPoint :=
  PaperLib.Optimization.IsGridWeights.mem_Icc hξ

/-- Existence of nonnegative `SOS2` barycentric weights for any `x ∈ [g.minPoint, g.maxPoint]`. -/
theorem exists_isGridWeights_of_mem_Icc {m : ℕ} (g : BreakpointGrid m) {x : ℝ}
    (hx : x ∈ Set.Icc g.minPoint g.maxPoint) :
    ∃ ξ : Fin (m + 1) → ℝ, IsGridWeights g x ξ :=
  PaperLib.Optimization.exists_isGridWeights_of_mem_Icc g hx

/-- Global uniqueness of nonnegative `SOS2` barycentric weights on any `BreakpointGrid m`,
including at exact breakpoints. -/
theorem IsGridWeights.unique {m : ℕ} {g : BreakpointGrid m} {x : ℝ} {ξ₁ ξ₂ : Fin (m + 1) → ℝ}
    (h₁ : IsGridWeights g x ξ₁) (h₂ : IsGridWeights g x ξ₂) :
    ξ₁ = ξ₂ :=
  PaperLib.Optimization.IsGridWeights.unique h₁ h₂

/-- Existence and uniqueness of nonnegative `SOS2` barycentric weights for any
`x ∈ [g.minPoint, g.maxPoint]`. -/
theorem existsUnique_isGridWeights_of_mem_Icc {m : ℕ} (g : BreakpointGrid m) {x : ℝ}
    (hx : x ∈ Set.Icc g.minPoint g.maxPoint) :
    ∃! ξ : Fin (m + 1) → ℝ, IsGridWeights g x ξ :=
  PaperLib.Optimization.existsUnique_isGridWeights_of_mem_Icc g hx

namespace BreakpointGrid

/-- Canonical nonnegative `SOS2` barycentric weights representing `x ∈ [g.minPoint, g.maxPoint]` on
`g : BreakpointGrid m` (defaulting to `0` off `[g.minPoint, g.maxPoint]`). -/
noncomputable abbrev gridWeights {m : ℕ} (g : BreakpointGrid m) (x : ℝ) : Fin (m + 1) → ℝ :=
  PaperLib.Optimization.BreakpointGrid.gridWeights g x

/-- Definitional equality for `BreakpointGrid.gridWeights`. -/
lemma gridWeights_def {m : ℕ} (g : BreakpointGrid m) (x : ℝ) :
    g.gridWeights x =
      if hx : x ∈ Set.Icc g.minPoint g.maxPoint then
        Classical.choose (exists_isGridWeights_of_mem_Icc g hx)
      else 0 :=
  rfl

end BreakpointGrid

/-- For `x ∈ [g.minPoint, g.maxPoint]`, `g.gridWeights x` satisfies `IsGridWeights g x`. -/
theorem isGridWeights_gridWeights {m : ℕ} (g : BreakpointGrid m) {x : ℝ}
    (hx : x ∈ Set.Icc g.minPoint g.maxPoint) :
    IsGridWeights g x (g.gridWeights x) :=
  PaperLib.Optimization.isGridWeights_gridWeights g hx

/-- Uniqueness characterization: any `ξ` satisfying `IsGridWeights g x ξ` equals
`g.gridWeights x`. -/
theorem gridWeights_eq_of_isGridWeights {m : ℕ} {g : BreakpointGrid m} {x : ℝ}
    {ξ : Fin (m + 1) → ℝ} (hξ : IsGridWeights g x ξ) :
    g.gridWeights x = ξ :=
  PaperLib.Optimization.gridWeights_eq_of_isGridWeights hξ

/-- At every breakpoint `g.point k`, `g.gridWeights (g.point k) = Pi.single k 1`. -/
theorem BreakpointGrid.gridWeights_point {m : ℕ} (g : BreakpointGrid m) (k : Fin (m + 1)) :
    g.gridWeights (g.point k) = Pi.single k 1 :=
  PaperLib.Optimization.BreakpointGrid.gridWeights_point g k

/-- Explicit closed-form formula for `gridWeights` on any consecutive breakpoint interval
`[g.point k.castSucc, g.point k.succ]`. -/
theorem gridWeights_segment {m : ℕ} (g : BreakpointGrid (m + 1)) (k : Fin (m + 1)) {x : ℝ}
    (hx : x ∈ Set.Icc (g.point k.castSucc) (g.point k.succ)) :
    g.gridWeights x = fun j : Fin (m + 2) ↦
      (if j = k.castSucc then
        (g.point k.succ - x) / (g.point k.succ - g.point k.castSucc) else 0) +
      (if j = k.succ then
        (x - g.point k.castSucc) / (g.point k.succ - g.point k.castSucc) else 0) :=
  PaperLib.Optimization.gridWeights_segment g k hx

/-- The barycentric weight map `x ↦ g.gridWeights x` is continuous on `[g.minPoint, g.maxPoint]`. -/
theorem continuousOn_gridWeights {m : ℕ} (g : BreakpointGrid m) :
    ContinuousOn g.gridWeights (Set.Icc g.minPoint g.maxPoint) :=
  PaperLib.Optimization.continuousOn_gridWeights g

/-- For any `SOS2` dominating vector `ζ : Fin (m + 2) → ℝ` with `ξ ≤ ζ` and
`IsGridWeights g x ξ`, `x` lies in `[g.point k.castSucc, g.point k.succ]` for some adjacent cell
`k : Fin (m + 1)`. -/
theorem IsGridWeights.mem_cell_of_le_sos2 {m : ℕ} {g : BreakpointGrid (m + 1)} {x : ℝ}
    {ξ ζ : Fin (m + 2) → ℝ} (hξ : IsGridWeights g x ξ) (hsos : IsSOS2 ζ) (hle : ξ ≤ ζ) :
    ∃ k : Fin (m + 1), x ∈ Set.Icc (g.point k.castSucc) (g.point k.succ) :=
  PaperLib.Optimization.IsGridWeights.mem_cell_of_le_sos2 hξ
    ((isSOS2_iff_isSos2 (fun j ↦ (hξ.nonneg j).trans (hle j))).mp hsos) hle

/-- The convex hull of the breakpoints of `g` equals the closed interval
`[g.minPoint, g.maxPoint]`. -/
theorem BreakpointGrid.convexHull_point_eq_Icc {m : ℕ} (g : BreakpointGrid m) :
    convexHull ℝ (Set.range g.point) = Set.Icc g.minPoint g.maxPoint :=
  PaperLib.Optimization.BreakpointGrid.convexHull_point_eq_Icc g

end BreakpointGridSection

/-! ### 4. Non-vacuity witness -/

section Witnesses

/-- Concrete non-uniform `3`-breakpoint grid `[0, 1, 4]` verifying unique fractional `SOS2`
barycentric weights `![0, 2 / 3, 1 / 3]` and binary ceiling `![0, 1, 1]` at `x = 2`. -/
private theorem exists_nontrivial_sos2_gridWeights_witness :
    ∃ (g : BreakpointGrid 2),
      g.gridWeights 2 = ![0, 2 / 3, 1 / 3] ∧
      ceilVec (g.gridWeights 2) = ![0, 1, 1] ∧
      IsBinaryVec (ceilVec (g.gridWeights 2)) ∧
      IsSOS2 (ceilVec (g.gridWeights 2)) := by
  let g : BreakpointGrid 2 :=
    { point := ![0, 1, 4]
      strictMono := fun i j hij ↦ by
        fin_cases i <;> fin_cases j <;> simp_all }
  have hw : g.gridWeights 2 = ![0, 2 / 3, 1 / 3] := by
    refine gridWeights_eq_of_isGridWeights (isGridWeights_iff.mpr
      ⟨fun k ↦ by fin_cases k <;> norm_num, ?_, ?_, ?_⟩)
    · simp [Fin.sum_univ_three]; norm_num
    · simp [Fin.sum_univ_three, g]; norm_num
    · have hvec : (![0, 2 / 3, 1 / 3] : Fin 3 → ℝ) = fun j : Fin 3 ↦
          (if j = (1 : Fin 2).castSucc then (2 / 3 : ℝ) else 0) +
            (if j = (1 : Fin 2).succ then 1 / 3 else 0) := by
        ext j; fin_cases j <;> norm_num
      rw [hvec]
      exact isSOS2_pair_succ (1 : Fin 2) (2 / 3) (1 / 3)
  have hunit : IsUnitIntervalVec (g.gridWeights 2) := by
    rw [hw]; intro k; fin_cases k <;> simp <;> norm_num
  have hceil : ceilVec (g.gridWeights 2) = ![0, 1, 1] := by
    ext k
    rw [ceilVec_eq_ite_of_mem_Icc (hunit k), hw]
    fin_cases k <;> norm_num
  have hsos : IsSOS2 (g.gridWeights 2) :=
    (isGridWeights_iff.mp (isGridWeights_gridWeights g
      ⟨by simp [g, BreakpointGrid.minPoint_def],
       by simp [g, BreakpointGrid.maxPoint_def]; norm_num⟩)).2.2.2
  exact ⟨g, hw, hceil, isBinaryVec_ceilVec hunit, isSOS2_ceilVec hunit hsos⟩

end Witnesses

end Optimization.MultilinearInterp
