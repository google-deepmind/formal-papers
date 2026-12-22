/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import TauCeti.Analysis.Matrix.UnitaryGroup.SchurHorn
public import TauCeti.Analysis.Matrix.UnitaryGroup.Torus

import Mathlib.Analysis.Complex.Polynomial.Basic
import Mathlib.Data.Finset.Powerset
import Mathlib.LinearAlgebra.Matrix.Charpoly.Eigs
import TauCeti.LinearAlgebra.Matrix.UnitaryGroup.Basic
import TauCeti.Topology.Algebra.UnitaryGroup

/-!
# Hessenberg Functions, Staircase Hermitian Matrices, and Isospectral Manifolds

Theory of `0`-indexed Hessenberg functions `h : Fin n → Fin n` (`1`-indexed `(h₁, …, hₙ)` maps to
`i ↦ ⟨h_{i+1} - 1, _⟩` via `Matrix.ofOneIndexed`), staircase Hermitian matrices, isospectral
Hermitian unitary orbits `Matrix.IsospectralHermitian Λ`, isospectral staircase spaces
`Matrix.IsospectralStaircase h Λ`, diagonal torus conjugation via `TauCeti.unitaryTorusHom`,
Schur–Horn moment-map images (`TauCeti`), fixed-point characterizations, reducible block splitting
and non-convexity, and root-weight tangent relations.

## Main declarations

* **Hessenberg functions**: `IsHessenbergFunction`, `ofOneIndexed`, `diagonalHessenberg`,
  `tridiagonalHessenberg`, `fullHessenberg`, `bumpHessenberg`, `IsIrreducibleHessenberg`,
  `hessenbergEdges`, `hessenbergDim`, `hessenbergComplexity`, `hessenbergComplexityNat`,
  `hessenbergComplexity_eq_zero_iff`, `hessenbergComplexity_eq_one_iff`,
  `card_irreducible_hessenbergComplexity_eq_one`.
* **Staircase & isospectral spaces**: `IsHessenbergMatrix`, `IsHermitianStaircase`, `diagReal`,
  `permutohedron`, `IsospectralHermitian`, `IsospectralStaircase`,
  `instCompactSpaceIsospectralStaircase`, `image_diagReal_isospectralHermitian`,
  `diagonal_mem_isospectralHermitian_iff`, `isospectralStaircase_diagonalHessenberg`,
  `isospectralStaircase_fullHessenberg`.
* **Torus action, block splitting, roots, witnesses**: `diagTorusConj`,
  `forall_diagTorusConj_eq_iff_isDiag`, `fixedPoint_isospectralStaircase_iff`,
  `exists_subset_sum_eq_of_mem_isospectralStaircase`,
  `not_convex_image_diagReal_of_not_isIrreducible`, `rootWeight`, `hessenbergRootWeights`,
  `exists_triangle_of_not_tridiagonal`, `exists_edge_outside_triangle_of_not_tridiagonal`,
  `fullHessenberg_three_witness`, `bumpHessenberg_four_witnesses`, `bumpHessenberg_five_witnesses`,
  `diagonalHessenberg_two_witness`, `reducible_six_complexity_zero_witness`.
-/

@[expose] public section

open scoped Matrix
open Finset Polynomial

namespace Matrix

/-! ### 1. Hessenberg functions, irreducibility, dimension, and complexity -/

section HessenbergFunction

variable {n : ℕ}

/-- A `0`-indexed **Hessenberg function** on `Fin n`: monotone `h : Fin n → Fin n` with
`∀ i, i ≤ h i`. -/
def IsHessenbergFunction (h : Fin n → Fin n) : Prop := Monotone h ∧ ∀ i, i ≤ h i

theorem isHessenbergFunction_def (h : Fin n → Fin n) :
    IsHessenbergFunction h ↔ Monotone h ∧ ∀ i, i ≤ h i := Iff.rfl

/-- Decidability of `IsHessenbergFunction` on `Fin n`. -/
instance instDecidableIsHessenbergFunction (h : Fin n → Fin n) :
    Decidable (IsHessenbergFunction h) :=
  decidable_of_iff ((∀ i j, i ≤ j → h i ≤ h j) ∧ ∀ i, i ≤ h i) Iff.rfl

/-- Converts a `1`-indexed tuple `v : Fin n → ℕ` with `1 ≤ v i ≤ n` to `0`-indexed
`Fin n → Fin n`. -/
def ofOneIndexed (v : Fin n → ℕ) (hv : ∀ i, 1 ≤ v i ∧ v i ≤ n) : Fin n → Fin n :=
  fun i ↦ ⟨v i - 1, by have := hv i; omega⟩

@[simp] theorem ofOneIndexed_apply_val (v : Fin n → ℕ) (hv : ∀ i, 1 ≤ v i ∧ v i ≤ n) (i : Fin n) :
    (ofOneIndexed v hv i).val = v i - 1 := rfl

namespace IsHessenbergFunction
theorem mono {h : Fin n → Fin n} (hh : IsHessenbergFunction h) : Monotone h := hh.1

theorem le_apply {h : Fin n → Fin n} (hh : IsHessenbergFunction h) (i : Fin n) : i ≤ h i := hh.2 i

theorem val_le {h : Fin n → Fin n} (hh : IsHessenbergFunction h) (i : Fin n) : i.val ≤ (h i).val :=
  hh.2 i

theorem apply_eq_self_of_last {h : Fin n → Fin n} (hh : IsHessenbergFunction h) {i : Fin n}
    (hi : i.val + 1 = n) : h i = i := by ext; have := hh.val_le i; have := (h i).isLt; omega

theorem apply_last {m : ℕ} {h : Fin (m + 1) → Fin (m + 1)} (hh : IsHessenbergFunction h) :
    h (Fin.last m) = Fin.last m := hh.apply_eq_self_of_last rfl
end IsHessenbergFunction

/-- The diagonal Hessenberg function `h(i) = i` (`1`-indexed `(1, 2, …, n)`). -/
def diagonalHessenberg (n : ℕ) : Fin n → Fin n := id

@[simp] theorem diagonalHessenberg_apply (i : Fin n) : diagonalHessenberg n i = i := rfl

theorem isHessenbergFunction_diagonalHessenberg (n : ℕ) :
    IsHessenbergFunction (diagonalHessenberg n) := ⟨monotone_id, fun _ ↦ le_rfl⟩

/-- The tridiagonal Hessenberg function `h(i) = min(i + 1, n - 1)`. -/
def tridiagonalHessenberg (n : ℕ) : Fin n → Fin n :=
  fun i ↦ ⟨min (i.val + 1) (n - 1), by have := i.isLt; omega⟩

@[simp] theorem tridiagonalHessenberg_apply_val (i : Fin n) :
    (tridiagonalHessenberg n i).val = min (i.val + 1) (n - 1) := rfl

theorem tridiagonalHessenberg_apply_of_lt {i : Fin n} (hi : i.val + 1 < n) :
    (tridiagonalHessenberg n i).val = i.val + 1 := by
      simp only [tridiagonalHessenberg_apply_val]; omega

theorem isHessenbergFunction_tridiagonalHessenberg (n : ℕ) :
    IsHessenbergFunction (tridiagonalHessenberg n) :=
  ⟨fun i j hij ↦ by
    change min (i.val + 1) (n - 1) ≤ min (j.val + 1) (n - 1); have : i.val ≤ j.val := hij; omega,
   fun i ↦ by change i.val ≤ min (i.val + 1) (n - 1); have := i.isLt; omega⟩

/-- The full Hessenberg function `h(i) = n - 1` (`1`-indexed `(n, …, n)`). -/
def fullHessenberg (n : ℕ) : Fin n → Fin n := fun i ↦ ⟨n - 1, by have := i.isLt; omega⟩

@[simp] theorem fullHessenberg_apply_val (i : Fin n) : (fullHessenberg n i).val = n - 1 := rfl

theorem isHessenbergFunction_fullHessenberg (n : ℕ) : IsHessenbergFunction (fullHessenberg n) :=
  ⟨fun _ _ _ ↦ le_rfl, fun i ↦ by change i.val ≤ n - 1; have := i.isLt; omega⟩

/-- Single-bump almost-tridiagonal Hessenberg function at `k : Fin n`: raises `h(k)` to
`min(k + 2, n - 1)` while keeping all other rows tridiagonal. -/
def bumpHessenberg (k : Fin n) : Fin n → Fin n :=
  fun i ↦ ⟨if i = k then min (k.val + 2) (n - 1) else min (i.val + 1) (n - 1), by
    have := i.isLt; have := k.isLt; split_ifs <;> omega⟩

@[simp] theorem bumpHessenberg_apply_val (k i : Fin n) :
    (bumpHessenberg k i).val =
      if i = k then min (k.val + 2) (n - 1) else min (i.val + 1) (n - 1) := rfl

theorem bumpHessenberg_apply_self {k : Fin n} (hk : k.val + 2 < n) :
    (bumpHessenberg k k).val = k.val + 2 := by
      simp only [bumpHessenberg_apply_val, ↓reduceIte]; omega

theorem bumpHessenberg_apply_ne {k i : Fin n} (hi : i ≠ k) :
    (bumpHessenberg k i).val = min (i.val + 1) (n - 1) := by simp [bumpHessenberg_apply_val, hi]

theorem isHessenbergFunction_bumpHessenberg (k : Fin n) :
    IsHessenbergFunction (bumpHessenberg k) := by
  refine ⟨fun i j hij ↦ ?_, fun i ↦ ?_⟩
  · change (bumpHessenberg k i).val ≤ (bumpHessenberg k j).val
    have hle : i.val ≤ j.val := hij; simp only [bumpHessenberg_apply_val]
    by_cases hi : i = k <;> by_cases hj : j = k <;> simp only [hi, hj, ↓reduceIte]
    · exact le_rfl
    · have := congrArg Fin.val hi; have : j.val ≠ k.val := fun h ↦ hj (Fin.ext h); omega
    · have := congrArg Fin.val hj; have : i.val ≠ k.val := fun h ↦ hi (Fin.ext h); omega
    · omega
  · change i.val ≤ (bumpHessenberg k i).val; have := i.isLt; simp only [bumpHessenberg_apply_val]
    by_cases hi : i = k <;> simp only [hi, ↓reduceIte]
    · have := congrArg Fin.val hi; omega
    · omega

/-- Irreducibility predicate: `h(i) > i` for every `0 ≤ i < n - 1` (no block-diagonal split). -/
def IsIrreducibleHessenberg (h : Fin n → Fin n) : Prop := ∀ i : Fin n, i.val + 1 < n → i < h i

theorem isIrreducibleHessenberg_def (h : Fin n → Fin n) :
    IsIrreducibleHessenberg h ↔ ∀ i : Fin n, i.val + 1 < n → i < h i := Iff.rfl

/-- Decidability of `IsIrreducibleHessenberg` on `Fin n`. -/
instance instDecidableIsIrreducibleHessenberg (h : Fin n → Fin n) :
    Decidable (IsIrreducibleHessenberg h) :=
  decidable_of_iff (∀ i : Fin n, i.val + 1 < n → i < h i) Iff.rfl

/-- A Hessenberg function is irreducible iff it dominates `tridiagonalHessenberg n` pointwise. -/
theorem isIrreducibleHessenberg_iff_tridiagonalHessenberg_le {h : Fin n → Fin n}
    (hh : IsHessenbergFunction h) : IsIrreducibleHessenberg h ↔ tridiagonalHessenberg n ≤ h := by
  refine ⟨fun hirr i ↦ ?_, fun hle i hi ↦ ?_⟩
  · change min (i.val + 1) (n - 1) ≤ (h i).val
    by_cases hi : i.val + 1 < n
    · have := Fin.lt_def.mp (hirr i hi); omega
    · have := hh.val_le i; omega
  · have : min (i.val + 1) (n - 1) ≤ (h i).val := hle i; exact Fin.lt_def.mpr (by omega)

/-- Block-split characterization: a Hessenberg function fails to be irreducible iff there is an
interior index `k` with `k.1 + 1 < n` and `h k = k`. -/
theorem not_isIrreducibleHessenberg_iff {h : Fin n → Fin n} (hh : IsHessenbergFunction h) :
    ¬ IsIrreducibleHessenberg h ↔ ∃ k : Fin n, k.val + 1 < n ∧ h k = k := by
  simp only [IsIrreducibleHessenberg, not_forall, not_lt]
  exact ⟨fun ⟨k, hk, hle⟩ ↦ ⟨k, hk, le_antisymm hle (hh.le_apply k)⟩,
    fun ⟨k, hk, heq⟩ ↦ ⟨k, hk, heq.le⟩⟩

theorem isIrreducibleHessenberg_tridiagonalHessenberg (n : ℕ) :
    IsIrreducibleHessenberg (tridiagonalHessenberg n) :=
  (isIrreducibleHessenberg_iff_tridiagonalHessenberg_le
    (isHessenbergFunction_tridiagonalHessenberg n)).mpr le_rfl

theorem isIrreducibleHessenberg_fullHessenberg (n : ℕ) :
    IsIrreducibleHessenberg (fullHessenberg n) :=
  fun i hi ↦ Fin.lt_def.mpr (by simp only [fullHessenberg_apply_val]; omega)

theorem isIrreducibleHessenberg_bumpHessenberg (k : Fin n) :
    IsIrreducibleHessenberg (bumpHessenberg k) := fun i hi ↦ by
  refine Fin.lt_def.mpr ?_; simp only [bumpHessenberg_apply_val]
  by_cases h : i = k <;> simp only [h, ↓reduceIte]
  · have := congrArg Fin.val h; omega
  · omega

theorem not_isIrreducibleHessenberg_diagonalHessenberg (hn : 2 ≤ n) :
    ¬ IsIrreducibleHessenberg (diagonalHessenberg n) := by
  rw [not_isIrreducibleHessenberg_iff (isHessenbergFunction_diagonalHessenberg n)]
  exact ⟨⟨0, by omega⟩, by change 0 + 1 < n; omega, rfl⟩

/-- Active strictly upper-triangular pairs `(i, j)` with `i < j ≤ h(i)`. -/
def hessenbergEdges (h : Fin n → Fin n) : Finset (Fin n × Fin n) :=
  Finset.univ.filter fun p ↦ p.1 < p.2 ∧ p.2 ≤ h p.1

@[simp] theorem mem_hessenbergEdges_iff {h : Fin n → Fin n} {p : Fin n × Fin n} :
    p ∈ hessenbergEdges h ↔ p.1 < p.2 ∧ p.2 ≤ h p.1 := by simp [hessenbergEdges]

/-- Complex dimension `∑ i, (h i - i)` of the isospectral staircase manifold `M_h(Λ)`. -/
def hessenbergDim (h : Fin n → Fin n) : ℕ := ∑ i : Fin n, ((h i).val - i.val)

theorem hessenbergDim_def (h : Fin n → Fin n) :
    hessenbergDim h = ∑ i : Fin n, ((h i).val - i.val) := rfl

/-- The cardinality of `hessenbergEdges h` equals `hessenbergDim h` unconditionally. -/
theorem card_hessenbergEdges_eq_hessenbergDim (h : Fin n → Fin n) :
    (hessenbergEdges h).card = hessenbergDim h := by
  have hpart : hessenbergEdges h =
      Finset.univ.biUnion fun i : Fin n ↦ (Finset.Ioc i (h i)).image fun j ↦ (i, j) := by
    ext ⟨i, j⟩; simp [mem_hessenbergEdges_iff]
  rw [hpart, Finset.card_biUnion]
  · refine Finset.sum_congr rfl fun i _ ↦ ?_
    rw [Finset.card_image_of_injective _ (fun _ _ h ↦ (Prod.mk.inj h).2)]
    have himg : (Finset.Ioc i (h i)).image Fin.val = Finset.Ioc i.val (h i).val := by
      ext m; simp only [Finset.mem_image, Finset.mem_Ioc]
      exact ⟨fun ⟨_, hm, hr⟩ ↦ hr ▸ hm,
        fun ⟨h1, h2⟩ ↦ ⟨⟨m, lt_of_le_of_lt h2 (h i).isLt⟩, ⟨h1, h2⟩, rfl⟩⟩
    rw [← Finset.card_image_of_injective _ Fin.val_injective, himg, Nat.card_Ioc]
  · intro i _ j _ hij; change Disjoint _ _; rw [Finset.disjoint_left]
    rintro ⟨_, _⟩ ha hb; simp only [Finset.mem_image, Prod.mk.injEq] at ha hb
    obtain ⟨_, _, rfl, _⟩ := ha; obtain ⟨_, _, hji, _⟩ := hb; exact hij hji.symm

@[simp] theorem hessenbergDim_diagonalHessenberg (n : ℕ) :
    hessenbergDim (diagonalHessenberg n) = 0 := by simp [hessenbergDim_def]

@[simp] theorem hessenbergDim_tridiagonalHessenberg (n : ℕ) :
    hessenbergDim (tridiagonalHessenberg n) = n - 1 := by
  cases n with
  | zero => simp [hessenbergDim_def]
  | succ m =>
    rw [hessenbergDim_def, Fin.sum_univ_castSucc]
    have hlast : (tridiagonalHessenberg (m + 1) (Fin.last m)).val - (Fin.last m).val = 0 := by
      simp [tridiagonalHessenberg_apply_val]
    have hbody : ∀ i : Fin m, (tridiagonalHessenberg (m + 1) i.castSucc).val - i.castSucc.val = 1 :=
      fun i ↦ by simp only [tridiagonalHessenberg_apply_val, Fin.val_castSucc]; omega
    rw [hlast, add_zero, Finset.sum_congr rfl fun i _ ↦ hbody i]; simp

theorem hessenbergDim_fullHessenberg (n : ℕ) :
    hessenbergDim (fullHessenberg n) = n * (n - 1) / 2 := by
  cases n with
  | zero => simp [hessenbergDim_def]
  | succ m =>
    rw [hessenbergDim_def]
    have hrev : ∑ i : Fin (m + 1), ((fullHessenberg (m + 1) i).val - i.val) =
        ∑ i : Fin (m + 1), i.val :=
      Fintype.sum_equiv Fin.revPerm _ _ fun i ↦ by simp [fullHessenberg_apply_val, Fin.val_rev]
    rw [hrev, Fin.sum_univ_eq_sum_range (fun k ↦ k) (m + 1)]
    simpa [Nat.mul_comm] using Finset.sum_range_id (m + 1)

theorem hessenbergDim_bumpHessenberg {k : Fin n} (hk : k.val + 2 < n) :
    hessenbergDim (bumpHessenberg k) = n := by
  have hdiff : hessenbergDim (bumpHessenberg k) = hessenbergDim (tridiagonalHessenberg n) + 1 := by
    rw [hessenbergDim_def, hessenbergDim_def, ← Finset.add_sum_erase _ _ (Finset.mem_univ k),
      ← Finset.add_sum_erase _ _ (Finset.mem_univ k)]
    have hrest : ∑ i ∈ Finset.univ.erase k, ((bumpHessenberg k i).val - i.val) =
        ∑ i ∈ Finset.univ.erase k, ((tridiagonalHessenberg n i).val - i.val) :=
      Finset.sum_congr rfl fun i hi ↦ by
        rw [bumpHessenberg_apply_ne (Finset.ne_of_mem_erase hi), tridiagonalHessenberg_apply_val]
    rw [hrest, bumpHessenberg_apply_self hk, tridiagonalHessenberg_apply_of_lt (by omega)]; omega
  rw [hdiff, hessenbergDim_tridiagonalHessenberg]; omega

/-- Effective torus-action complexity `(∑ i, (h(i) - i)) - (n - 1)` in `ℤ`. -/
def hessenbergComplexity (h : Fin n → Fin n) : ℤ := (hessenbergDim h : ℤ) - ((n : ℤ) - 1)

theorem hessenbergComplexity_def (h : Fin n → Fin n) :
    hessenbergComplexity h = (hessenbergDim h : ℤ) - ((n : ℤ) - 1) := rfl

/-- Natural-number complexity `(∑ i, (h(i) - i)) - (n - 1)`. -/
def hessenbergComplexityNat (h : Fin n → Fin n) : ℕ := hessenbergDim h - (n - 1)

theorem hessenbergComplexityNat_def (h : Fin n → Fin n) :
    hessenbergComplexityNat h = hessenbergDim h - (n - 1) := rfl

theorem coe_hessenbergComplexityNat {h : Fin n → Fin n} (hn : 1 ≤ n)
    (hdim : n - 1 ≤ hessenbergDim h) :
    (hessenbergComplexityNat h : ℤ) = hessenbergComplexity h := by
  rw [hessenbergComplexityNat_def, hessenbergComplexity_def]; omega

/-- Every irreducible function `h : Fin n → Fin n` satisfies `n - 1 ≤ hessenbergDim h`. -/
theorem sub_one_le_hessenbergDim_of_isIrreducible {h : Fin n → Fin n}
    (hirr : IsIrreducibleHessenberg h) : n - 1 ≤ hessenbergDim h := by
  cases n with
  | zero => simp
  | succ m =>
    rw [Nat.add_sub_cancel, hessenbergDim_def, Fin.sum_univ_castSucc]
    have hle : ∑ _ : Fin m, 1 ≤ ∑ i : Fin m, ((h i.castSucc).val - i.castSucc.val) :=
      Finset.sum_le_sum fun i _ ↦ by
        have := Fin.lt_def.mp (hirr i.castSucc (by simp)); omega
    simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, smul_eq_mul, mul_one] at hle
    omega

theorem hessenbergComplexity_nonneg_of_isIrreducible (hn : 1 ≤ n) {h : Fin n → Fin n}
    (hirr : IsIrreducibleHessenberg h) : 0 ≤ hessenbergComplexity h := by
  have := sub_one_le_hessenbergDim_of_isIrreducible hirr; rw [hessenbergComplexity_def]; omega

/-- Complexity-`0` classification: an irreducible Hessenberg function has `hessenbergDim h = n - 1`
if and only if `h = tridiagonalHessenberg n`. -/
theorem hessenbergDim_eq_sub_one_iff {h : Fin n → Fin n} (hh : IsHessenbergFunction h)
    (hirr : IsIrreducibleHessenberg h) :
    hessenbergDim h = n - 1 ↔ h = tridiagonalHessenberg n := by
  refine ⟨fun hdim ↦ ?_, fun heq ↦ heq ▸ hessenbergDim_tridiagonalHessenberg n⟩
  have hle := (isIrreducibleHessenberg_iff_tridiagonalHessenberg_le hh).mp hirr
  have hsum : ∑ i : Fin n, ((tridiagonalHessenberg n i).val - i.val) =
      ∑ i : Fin n, ((h i).val - i.val) := by
    rw [← hessenbergDim_def, ← hessenbergDim_def, hessenbergDim_tridiagonalHessenberg, hdim]
  have hall := (Finset.sum_eq_sum_iff_of_le fun i _ ↦ Nat.sub_le_sub_right (hle i) i.val).mp hsum
  funext i; have := hall i (Finset.mem_univ i)
  have := (isHessenbergFunction_tridiagonalHessenberg n).val_le i; have := hh.val_le i
  exact Fin.ext (by omega)

/-- Complexity-`0` classification in `ℤ` for `1 ≤ n`. -/
theorem hessenbergComplexity_eq_zero_iff (hn : 1 ≤ n) {h : Fin n → Fin n}
    (hh : IsHessenbergFunction h) (hirr : IsIrreducibleHessenberg h) :
    hessenbergComplexity h = 0 ↔ h = tridiagonalHessenberg n := by
  rw [← hessenbergDim_eq_sub_one_iff hh hirr, hessenbergComplexity_def]; omega

private lemma exists_unique_one_of_sum_eq_one {α : Type*} {s : Finset α} {f : α → ℕ}
    (h : ∑ i ∈ s, f i = 1) : ∃ k ∈ s, f k = 1 ∧ ∀ i ∈ s, i ≠ k → f i = 0 := by
  classical
  obtain ⟨k, hks, _⟩ : ∃ k ∈ s, f k ≠ 0 := by
    by_contra! h0; have : ∑ i ∈ s, f i = 0 := Finset.sum_eq_zero h0; omega
  rw [← Finset.add_sum_erase _ _ hks] at h
  exact ⟨k, hks, by omega, fun i his hik ↦
    Finset.sum_eq_zero_iff.mp (by omega) i (Finset.mem_erase.mpr ⟨hik, his⟩)⟩

/-- Complexity-`1` classification: for `1 ≤ n`, an irreducible Hessenberg function has
`hessenbergDim h = n` iff it is `bumpHessenberg k` for some `k` with `k.1 + 2 < n`. -/
theorem hessenbergDim_eq_self_iff (hn : 1 ≤ n) {h : Fin n → Fin n}
    (hh : IsHessenbergFunction h) (hirr : IsIrreducibleHessenberg h) :
    hessenbergDim h = n ↔ ∃ k : Fin n, k.val + 2 < n ∧ h = bumpHessenberg k := by
  refine ⟨fun hdim ↦ ?_, fun ⟨k, hk, heq⟩ ↦ heq ▸ hessenbergDim_bumpHessenberg hk⟩
  have hle := (isIrreducibleHessenberg_iff_tridiagonalHessenberg_le hh).mp hirr
  have hsum_d : ∑ i : Fin n, ((h i).val - (tridiagonalHessenberg n i).val) = 1 := by
    have hadd : hessenbergDim h = hessenbergDim (tridiagonalHessenberg n) +
        ∑ i : Fin n, ((h i).val - (tridiagonalHessenberg n i).val) := by
      rw [hessenbergDim_def, hessenbergDim_def, ← Finset.sum_add_distrib]
      refine Finset.sum_congr rfl fun i _ ↦ ?_
      have := (isHessenbergFunction_tridiagonalHessenberg n).val_le i
      have : (tridiagonalHessenberg n i).val ≤ (h i).val := hle i; omega
    rw [hessenbergDim_tridiagonalHessenberg, hdim] at hadd; omega
  obtain ⟨k, _, hk1, hk0⟩ := exists_unique_one_of_sum_eq_one hsum_d
  have hk_lt : k.val + 2 < n := by
    have := (h k).isLt; have h2 : (tridiagonalHessenberg n k).val ≤ (h k).val := hle k
    simp only [tridiagonalHessenberg_apply_val] at h2 hk1; omega
  refine ⟨k, hk_lt, funext fun i ↦ Fin.ext ?_⟩
  have h2 : (tridiagonalHessenberg n i).val ≤ (h i).val := hle i
  by_cases hik : i = k
  · subst hik; rw [bumpHessenberg_apply_self hk_lt]
    have := tridiagonalHessenberg_apply_of_lt (by omega : i.val + 1 < n); omega
  · rw [bumpHessenberg_apply_ne hik]; have h0 := hk0 i (Finset.mem_univ i) hik
    simp only [tridiagonalHessenberg_apply_val] at h0 h2; omega

/-- Complexity-`1` classification in `ℤ` for `1 ≤ n`. -/
theorem hessenbergComplexity_eq_one_iff (hn : 1 ≤ n) {h : Fin n → Fin n}
    (hh : IsHessenbergFunction h) (hirr : IsIrreducibleHessenberg h) :
    hessenbergComplexity h = 1 ↔ ∃ k : Fin n, k.val + 2 < n ∧ h = bumpHessenberg k := by
  rw [← hessenbergDim_eq_self_iff hn hh hirr, hessenbergComplexity_def]; omega

theorem bumpHessenberg_injOn :
    Set.InjOn (bumpHessenberg (n := n)) {k : Fin n | k.val + 2 < n} := fun k₁ hk₁ _ _ heq ↦ by
  by_contra hne; have h1 := congr_arg (fun f ↦ (f k₁).val) heq
  rw [bumpHessenberg_apply_self hk₁, bumpHessenberg_apply_ne hne] at h1; omega

/-- Exact count: for `1 ≤ n`, there are precisely `n - 2` irreducible Hessenberg functions of
complexity `1` on `Fin n`. -/
theorem card_irreducible_hessenbergComplexity_eq_one (hn : 1 ≤ n) :
    (Finset.univ.filter fun h : Fin n → Fin n ↦
      IsHessenbergFunction h ∧ IsIrreducibleHessenberg h ∧ hessenbergComplexity h = 1).card =
      n - 2 := by
  let idx : Finset (Fin n) := Finset.univ.filter fun k : Fin n ↦ k.val + 2 < n
  have himg : idx.image bumpHessenberg = Finset.univ.filter fun h : Fin n → Fin n ↦
      IsHessenbergFunction h ∧ IsIrreducibleHessenberg h ∧ hessenbergComplexity h = 1 := by
    ext h; simp only [Finset.mem_image, Finset.mem_filter, Finset.mem_univ, true_and, idx]
    refine ⟨fun ⟨k, hk, heq⟩ ↦ heq ▸ ⟨isHessenbergFunction_bumpHessenberg k,
      isIrreducibleHessenberg_bumpHessenberg k,
      by rw [hessenbergComplexity_def, hessenbergDim_bumpHessenberg hk]; omega⟩,
      fun ⟨hh, hirr, hc⟩ ↦ ?_⟩
    obtain ⟨k, hk, rfl⟩ := (hessenbergComplexity_eq_one_iff hn hh hirr).mp hc; exact ⟨k, hk, rfl⟩
  have hinj : Set.InjOn bumpHessenberg (idx : Set (Fin n)) := fun _ hk₁ _ hk₂ h ↦
    bumpHessenberg_injOn (Finset.mem_filter.mp (Finset.mem_coe.mp hk₁)).2
      (Finset.mem_filter.mp (Finset.mem_coe.mp hk₂)).2 h
  rw [← himg, Finset.card_image_of_injOn hinj]
  have hval : idx.image Fin.val = Finset.range (n - 2) := by
    ext m; simp only [Finset.mem_image, Finset.mem_filter, Finset.mem_univ, true_and,
      Finset.mem_range, idx]
    exact ⟨fun ⟨_, hk, hr⟩ ↦ by omega,
      fun hm ↦ ⟨⟨m, by omega⟩, by change m + 2 < n; omega, rfl⟩⟩
  rw [← Finset.card_image_of_injective _ Fin.val_injective, hval, Finset.card_range]

end HessenbergFunction

/-! ### 2. Staircase matrices, isospectral Hermitian orbits, and Schur–Horn -/

section StaircaseMatrices

variable {n : ℕ}

/-- A matrix `A` is a **Hessenberg (staircase) matrix** for `h : Fin n → Fin n` if `A j i = 0`
whenever `h i < j` (matching the flag condition `A(V_i) ⊆ V_{h(i)}`). -/
def IsHessenbergMatrix {R : Type*} [Zero R] (h : Fin n → Fin n)
    (A : Matrix (Fin n) (Fin n) R) : Prop := ∀ i j, h i < j → A j i = 0

theorem isHessenbergMatrix_def {R : Type*} [Zero R] (h : Fin n → Fin n)
    (A : Matrix (Fin n) (Fin n) R) :
    IsHessenbergMatrix h A ↔ ∀ i j, h i < j → A j i = 0 := Iff.rfl

/-- A matrix `A` is a **Hermitian staircase matrix** for `h` if `A.IsHermitian` and
`IsHessenbergMatrix h A`. -/
def IsHermitianStaircase {R : Type*} [Zero R] [Star R] (h : Fin n → Fin n)
    (A : Matrix (Fin n) (Fin n) R) : Prop := A.IsHermitian ∧ IsHessenbergMatrix h A

theorem isHermitianStaircase_def {R : Type*} [Zero R] [Star R] (h : Fin n → Fin n)
    (A : Matrix (Fin n) (Fin n) R) :
    IsHermitianStaircase h A ↔ A.IsHermitian ∧ IsHessenbergMatrix h A := Iff.rfl

theorem isHessenbergMatrix_mono {R : Type*} [Zero R] {h₁ h₂ : Fin n → Fin n} (hle : h₁ ≤ h₂)
    {A : Matrix (Fin n) (Fin n) R} (hA : IsHessenbergMatrix h₁ A) : IsHessenbergMatrix h₂ A :=
  fun i j hij ↦ hA i j (lt_of_le_of_lt (hle i) hij)

theorem isHessenbergMatrix_fullHessenberg {R : Type*} [Zero R] (A : Matrix (Fin n) (Fin n) R) :
    IsHessenbergMatrix (fullHessenberg n) A := fun _ j hij ↦ by
  exfalso; have : n - 1 < j.val := hij; have := j.isLt; omega

theorem isHessenbergMatrix_of_isDiag {R : Type*} [Zero R] {h : Fin n → Fin n}
    (hh : ∀ i, i ≤ h i) {A : Matrix (Fin n) (Fin n) R} (hA : A.IsDiag) :
    IsHessenbergMatrix h A := fun i _ hij ↦ hA (ne_of_gt (lt_of_le_of_lt (hh i) hij))

/-- For a Hermitian matrix over a `*`-additive monoid, `A j i = 0 ↔ A i j = 0`. -/
theorem IsHermitian.apply_eq_zero_iff_swap {ι R : Type*} [AddMonoid R] [StarAddMonoid R]
    {A : Matrix ι ι R} (hA : A.IsHermitian) (i j : ι) : A j i = 0 ↔ A i j = 0 := by
  have hij : A j i = star (A i j) := by
    simpa [conjTranspose_apply] using (congr_fun₂ hA.eq j i).symm
  rw [hij, star_eq_zero]

/-- For Hermitian matrices, vanishing below the staircase is equivalent to vanishing above it. -/
theorem isHermitianStaircase_iff_upper {R : Type*} [AddMonoid R] [StarAddMonoid R]
    {h : Fin n → Fin n} {A : Matrix (Fin n) (Fin n) R} :
    IsHermitianStaircase h A ↔ A.IsHermitian ∧ ∀ i j, h i < j → A i j = 0 :=
  ⟨fun ⟨hH, hS⟩ ↦ ⟨hH, fun i j hij ↦ (hH.apply_eq_zero_iff_swap i j).mp (hS i j hij)⟩,
   fun ⟨hH, hU⟩ ↦ ⟨hH, fun i j hij ↦ (hH.apply_eq_zero_iff_swap i j).mpr (hU i j hij)⟩⟩

theorem IsHermitianStaircase.apply_eq_zero_of_lt {R : Type*} [AddMonoid R] [StarAddMonoid R]
    {h : Fin n → Fin n} {A : Matrix (Fin n) (Fin n) R} (hA : IsHermitianStaircase h A)
    {i j : Fin n} (hband : h i < j ∨ h j < i) : A i j = 0 :=
  hband.elim (fun hij ↦ (isHermitianStaircase_iff_upper.mp hA).2 i j hij) (fun hji ↦ hA.2 j i hji)

theorem isHermitianStaircase_diagonalHessenberg_iff {R : Type*} [AddMonoid R] [StarAddMonoid R]
    {A : Matrix (Fin n) (Fin n) R} :
    IsHermitianStaircase (diagonalHessenberg n) A ↔ A.IsHermitian ∧ A.IsDiag :=
  ⟨fun hA ↦ ⟨hA.1, fun _ _ hij ↦ (lt_or_gt_of_ne hij).elim
    (fun h ↦ hA.apply_eq_zero_of_lt (Or.inl h)) (fun h ↦ hA.apply_eq_zero_of_lt (Or.inr h))⟩,
   fun ⟨hH, hD⟩ ↦ ⟨hH, isHessenbergMatrix_of_isDiag (fun _ ↦ le_rfl) hD⟩⟩

theorem isClosed_isHessenbergMatrix {R : Type*} [Zero R] [TopologicalSpace R] [T1Space R]
    (h : Fin n → Fin n) : IsClosed {A : Matrix (Fin n) (Fin n) R | IsHessenbergMatrix h A} := by
  have heq : {A : Matrix (Fin n) (Fin n) R | IsHessenbergMatrix h A} =
      ⋂ (p : {p : Fin n × Fin n // h p.1 < p.2}), {A | A p.val.2 p.val.1 = 0} := by
    ext A; simp [IsHessenbergMatrix]
  rw [heq]; exact isClosed_iInter fun p ↦
    isClosed_singleton.preimage ((continuous_apply p.val.1).comp (continuous_apply p.val.2))

end StaircaseMatrices

section IsospectralOrbit

variable {ι : Type*}

/-- The real-part diagonal map `A ↦ (i ↦ (A i i).re)` on complex matrices. -/
def diagReal (A : Matrix ι ι ℂ) : ι → ℝ := fun i ↦ (A i i).re

@[simp] theorem diagReal_apply (A : Matrix ι ι ℂ) (i : ι) : diagReal A i = (A i i).re := rfl

@[simp] theorem diagReal_diagonal [DecidableEq ι] (w : ι → ℝ) :
    diagReal (diagonal fun i ↦ (w i : ℂ)) = w := by ext i; simp [diagReal]

/-- The **permutohedron** of `Λ : ι → ℝ`: the convex hull of `{Λ ∘ σ | σ ∈ Equiv.Perm ι}`. -/
def permutohedron (Λ : ι → ℝ) : Set (ι → ℝ) :=
  convexHull ℝ (Set.range fun σ : Equiv.Perm ι ↦ Λ ∘ σ)

theorem permutohedron_def (Λ : ι → ℝ) :
    permutohedron Λ = convexHull ℝ (Set.range fun σ : Equiv.Perm ι ↦ Λ ∘ σ) := rfl

theorem diag_perm_injective_of_injective [DecidableEq ι] {Λ : ι → ℝ} (hΛ : Function.Injective Λ) :
    Function.Injective (fun σ : Equiv.Perm ι ↦ diagonal (fun i ↦ (Λ (σ i) : ℂ))) := by
  intro σ₁ σ₂ heq; ext i
  have hi := congr_fun₂ heq i i; simp only [diagonal_apply_eq, Complex.ofReal_inj] at hi
  exact hΛ hi

private lemma roots_prod_X_sub_C_univ [Fintype ι] (f : ι → ℂ) :
    (∏ i : ι, (X - C (f i))).roots = Finset.univ.val.map f := by
  have hprod : (∏ i : ι, (X - C (f i))) =
      ((Finset.univ.val.map f).map fun a ↦ X - C a).prod := by
    rw [Finset.prod_eq_multiset_prod, Multiset.map_map]; rfl
  rw [hprod, Polynomial.roots_multiset_prod_X_sub_C]

private lemma exists_perm_of_multiset_map_eq [Fintype ι] {β : Type*} {f g : ι → β}
    (h : Finset.univ.val.map f = Finset.univ.val.map g) : ∃ σ : Equiv.Perm ι, f = g ∘ σ := by
  classical
  have hcount (u : ι → β) (y : β) :
      Fintype.card {i : ι // u i = y} = Multiset.count y (Finset.univ.val.map u) := by
    rw [Fintype.card_subtype, Finset.card_def, Multiset.count_map]
    simp [Finset.filter_val, eq_comm]
  let eFiber (y : β) : {i : ι // f i = y} ≃ {i : ι // g i = y} :=
    Fintype.equivOfCardEq (by rw [hcount f y, hcount g y, h])
  exact ⟨(Equiv.sigmaFiberEquiv f).symm.trans
    ((Equiv.sigmaCongrRight eFiber).trans (Equiv.sigmaFiberEquiv g)),
    funext fun i ↦ (eFiber (f i) ⟨i, rfl⟩).property.symm⟩

variable [Fintype ι] [DecidableEq ι]

/-- The **isospectral Hermitian manifold** `Herm(Λ)`: the unitary conjugation orbit of
`diagonal (fun i ↦ (Λ i : ℂ))`. -/
def IsospectralHermitian (Λ : ι → ℝ) : Set (Matrix ι ι ℂ) :=
  {A | ∃ U : unitaryGroup ι ℂ,
    A = (U : Matrix ι ι ℂ) * diagonal (fun i ↦ (Λ i : ℂ)) * star (U : Matrix ι ι ℂ)}

theorem mem_isospectralHermitian_iff {Λ : ι → ℝ} {A : Matrix ι ι ℂ} :
    A ∈ IsospectralHermitian Λ ↔ ∃ U : unitaryGroup ι ℂ,
      A = (U : Matrix ι ι ℂ) * diagonal (fun i ↦ (Λ i : ℂ)) * star (U : Matrix ι ι ℂ) := Iff.rfl

theorem diagonal_mem_isospectralHermitian (Λ : ι → ℝ) :
    diagonal (fun i ↦ (Λ i : ℂ)) ∈ IsospectralHermitian Λ := ⟨1, by simp⟩

theorem isospectralHermitian_nonempty (Λ : ι → ℝ) : (IsospectralHermitian Λ).Nonempty :=
  ⟨diagonal fun i ↦ (Λ i : ℂ), diagonal_mem_isospectralHermitian Λ⟩

private lemma permMatrix_mul_diagonal_mul_star (σ : Equiv.Perm ι) (d : ι → ℂ) :
    σ.permMatrix ℂ * diagonal d * star (σ.permMatrix ℂ) = diagonal (d ∘ σ) := by
  apply Matrix.toLin'.injective; refine LinearMap.ext fun v ↦ funext fun i ↦ ?_
  have h1 : (σ.permMatrix ℂ * diagonal d * star (σ.permMatrix ℂ)) *ᵥ v =
      σ.permMatrix ℂ *ᵥ (diagonal d *ᵥ (σ⁻¹.permMatrix ℂ *ᵥ v)) := by
    rw [star_eq_conjTranspose, conjTranspose_permMatrix, ← mulVec_mulVec, ← mulVec_mulVec]
  change ((σ.permMatrix ℂ * diagonal d * star (σ.permMatrix ℂ)) *ᵥ v) i =
    (diagonal (d ∘ σ) *ᵥ v) i
  rw [h1, permMatrix_mulVec, Function.comp_apply, mulVec_diagonal, permMatrix_mulVec,
    Function.comp_apply, mulVec_diagonal, Function.comp_apply]
  have : σ⁻¹ (σ i) = i := by simp
  rw [this]

/-- Every permutation of `Λ` produces a diagonal matrix in `IsospectralHermitian Λ`. -/
theorem diagonal_comp_perm_mem_isospectralHermitian (Λ : ι → ℝ) (σ : Equiv.Perm ι) :
    diagonal (fun i ↦ (Λ (σ i) : ℂ)) ∈ IsospectralHermitian Λ :=
  ⟨⟨σ.permMatrix ℂ, permMatrix_mem_unitary σ⟩,
    (permMatrix_mul_diagonal_mul_star σ (fun i ↦ (Λ i : ℂ))).symm⟩

/-- Every matrix in `IsospectralHermitian Λ` is Hermitian. -/
theorem isHermitian_of_mem_isospectralHermitian {Λ : ι → ℝ} {A : Matrix ι ι ℂ}
    (hA : A ∈ IsospectralHermitian Λ) : A.IsHermitian := by
  obtain ⟨U, rfl⟩ := hA
  rw [IsHermitian, ← star_eq_conjTranspose, star_mul, star_mul, star_star, star_eq_conjTranspose,
    diagonal_conjTranspose, Matrix.mul_assoc]
  have hd : diagonal (star fun i ↦ (Λ i : ℂ)) = diagonal fun i ↦ (Λ i : ℂ) := by
    congr 1; ext i; simp
  rw [hd]

/-- Every matrix in `IsospectralHermitian Λ` has real diagonal entries. -/
theorem im_diag_eq_zero_of_mem_isospectralHermitian {Λ : ι → ℝ} {A : Matrix ι ι ℂ}
    (hA : A ∈ IsospectralHermitian Λ) (i : ι) : (A i i).im = 0 := by
  have hself : star (A i i) = A i i := by
    simpa [conjTranspose_apply] using congr_fun₂ (isHermitian_of_mem_isospectralHermitian hA).eq i i
  rwa [Complex.star_def, Complex.conj_eq_iff_im] at hself

/-- `IsospectralHermitian Λ` is invariant under conjugation by any unitary matrix. -/
theorem unitary_conj_mem_isospectralHermitian_iff {Λ : ι → ℝ} {A : Matrix ι ι ℂ}
    (V : unitaryGroup ι ℂ) :
    (V : Matrix ι ι ℂ) * A * star (V : Matrix ι ι ℂ) ∈ IsospectralHermitian Λ ↔
      A ∈ IsospectralHermitian Λ := by
  have hfwd (W : unitaryGroup ι ℂ) {M : Matrix ι ι ℂ} (hM : M ∈ IsospectralHermitian Λ) :
      (W : Matrix ι ι ℂ) * M * star (W : Matrix ι ι ℂ) ∈ IsospectralHermitian Λ := by
    obtain ⟨U, rfl⟩ := hM; exact ⟨W * U, by simp [Matrix.mul_assoc, star_mul]⟩
  refine ⟨fun h ↦ ?_, hfwd V⟩
  have hback := hfwd V⁻¹ h
  have hV1 : ((V⁻¹ : unitaryGroup ι ℂ) : Matrix ι ι ℂ) = star (V : Matrix ι ι ℂ) := by
    rw [← Unitary.star_eq_inv, Unitary.coe_star]
  have heq : ((V⁻¹ : unitaryGroup ι ℂ) : Matrix ι ι ℂ) *
      ((V : Matrix ι ι ℂ) * A * star (V : Matrix ι ι ℂ)) *
      star ((V⁻¹ : unitaryGroup ι ℂ) : Matrix ι ι ℂ) = A := by
    rw [hV1, star_star]
    calc _ = (star (V : Matrix ι ι ℂ) * (V : Matrix ι ι ℂ)) * A *
              (star (V : Matrix ι ι ℂ) * (V : Matrix ι ι ℂ)) := by simp only [Matrix.mul_assoc]
      _ = A := by rw [mem_unitaryGroup_iff'.mp V.property, Matrix.one_mul, Matrix.mul_one]
  exact heq ▸ hback

/-- Every matrix in `IsospectralHermitian Λ` has characteristic polynomial
`∏ i, (X - C (Λ i : ℂ))`. -/
theorem charpoly_eq_of_mem_isospectralHermitian {Λ : ι → ℝ} {A : Matrix ι ι ℂ}
    (hA : A ∈ IsospectralHermitian Λ) :
    A.charpoly = ∏ i : ι, (Polynomial.X - Polynomial.C (Λ i : ℂ)) := by
  obtain ⟨U, rfl⟩ := hA
  rw [Matrix.charpoly_mul_comm, ← Matrix.mul_assoc, mem_unitaryGroup_iff'.mp U.property,
    Matrix.one_mul,
    Matrix.charpoly_diagonal]

theorem trace_eq_of_mem_isospectralHermitian {Λ : ι → ℝ} {A : Matrix ι ι ℂ}
    (hA : A ∈ IsospectralHermitian Λ) : A.trace = ∑ i : ι, (Λ i : ℂ) := by
  obtain ⟨U, rfl⟩ := hA
  rw [Matrix.trace_mul_comm, ← Matrix.mul_assoc, mem_unitaryGroup_iff'.mp U.property,
    Matrix.one_mul,
    Matrix.trace_diagonal]

/-- A diagonal matrix `diagonal d` belongs to `IsospectralHermitian Λ` iff `d` is a permutation
of `fun i ↦ (Λ i : ℂ)`. -/
theorem diagonal_mem_isospectralHermitian_iff {Λ : ι → ℝ} {d : ι → ℂ} :
    diagonal d ∈ IsospectralHermitian Λ ↔ ∃ σ : Equiv.Perm ι, d = fun i ↦ (Λ (σ i) : ℂ) := by
  refine ⟨fun hd ↦ ?_, fun ⟨σ, hσ⟩ ↦ hσ ▸ diagonal_comp_perm_mem_isospectralHermitian Λ σ⟩
  have hcp := charpoly_eq_of_mem_isospectralHermitian hd; rw [Matrix.charpoly_diagonal] at hcp
  have hroots : Finset.univ.val.map d = Finset.univ.val.map (fun i ↦ (Λ i : ℂ)) := by
    rw [← roots_prod_X_sub_C_univ d, hcp, roots_prod_X_sub_C_univ]
  exact exists_perm_of_multiset_map_eq hroots

/-- A matrix `A` is both diagonal and in `IsospectralHermitian Λ` iff it is `diagonal (Λ ∘ σ)`. -/
theorem isDiag_and_mem_isospectralHermitian_iff {Λ : ι → ℝ} {A : Matrix ι ι ℂ} :
    A ∈ IsospectralHermitian Λ ∧ A.IsDiag ↔
      ∃ σ : Equiv.Perm ι, A = diagonal (fun i ↦ (Λ (σ i) : ℂ)) := by
  refine ⟨fun ⟨hA, hdiag⟩ ↦ ?_, fun ⟨σ, hσ⟩ ↦ hσ ▸
    ⟨diagonal_comp_perm_mem_isospectralHermitian Λ σ, isDiag_diagonal _⟩⟩
  have hAd : diagonal (diag A) = A := hdiag.diagonal_diag
  obtain ⟨σ, hσ⟩ := diagonal_mem_isospectralHermitian_iff.mp (hAd.symm ▸ hA)
  exact ⟨σ, by rw [← hAd, hσ]⟩

/-- `IsospectralHermitian Λ` is compact, being the continuous image of the compact unitary group. -/
theorem isCompact_isospectralHermitian (Λ : ι → ℝ) : IsCompact (IsospectralHermitian Λ) := by
  let f : unitaryGroup ι ℂ → Matrix ι ι ℂ :=
    fun U ↦ (U : Matrix ι ι ℂ) * diagonal (fun i ↦ (Λ i : ℂ)) * star (U : Matrix ι ι ℂ)
  have hrange : Set.range f = IsospectralHermitian Λ := by
    ext A; simp [f, IsospectralHermitian, eq_comm]
  rw [← hrange]
  exact isCompact_range
    ((continuous_subtypeVal.mul continuous_const).mul continuous_subtypeVal.star)

/-- `IsospectralHermitian Λ` is closed in `Matrix ι ι ℂ`. -/
theorem isClosed_isospectralHermitian (Λ : ι → ℝ) : IsClosed (IsospectralHermitian Λ) :=
  (isCompact_isospectralHermitian Λ).isClosed

/-- **Schur–Horn theorem for `IsospectralHermitian Λ`.** The image of `IsospectralHermitian Λ`
under `diagReal` equals `permutohedron Λ`. -/
theorem image_diagReal_isospectralHermitian (Λ : ι → ℝ) :
    diagReal '' IsospectralHermitian Λ = permutohedron Λ := by
  rw [permutohedron_def, ← range_re_diag_unitary_mul_diagonal_mul_star (𝕜 := ℂ) Λ]
  ext d
  simp only [Set.mem_image, mem_isospectralHermitian_iff, Set.mem_range, RCLike.re_to_complex]
  exact ⟨fun ⟨_, ⟨U, rfl⟩, hd⟩ ↦ ⟨U, by rw [← hd]; rfl⟩,
    fun ⟨U, hd⟩ ↦ ⟨_, ⟨U, rfl⟩, by rw [← hd]; rfl⟩⟩

end IsospectralOrbit

section IsospectralStaircaseSpace

variable {n : ℕ}

/-- The **isospectral staircase space** `M_h(Λ) ⊆ Herm(Λ)`. -/
def IsospectralStaircase (h : Fin n → Fin n) (Λ : Fin n → ℝ) :
    Set (Matrix (Fin n) (Fin n) ℂ) := {A ∈ IsospectralHermitian Λ | IsHessenbergMatrix h A}

@[simp] theorem mem_isospectralStaircase_iff {h : Fin n → Fin n} {Λ : Fin n → ℝ}
    {A : Matrix (Fin n) (Fin n) ℂ} :
    A ∈ IsospectralStaircase h Λ ↔ A ∈ IsospectralHermitian Λ ∧ IsHessenbergMatrix h A := Iff.rfl

theorem isHermitianStaircase_of_mem_isospectralStaircase {h : Fin n → Fin n} {Λ : Fin n → ℝ}
    {A : Matrix (Fin n) (Fin n) ℂ} (hA : A ∈ IsospectralStaircase h Λ) :
    IsHermitianStaircase h A := ⟨isHermitian_of_mem_isospectralHermitian hA.1, hA.2⟩

/-- `IsospectralStaircase h Λ` is closed in `Matrix (Fin n) (Fin n) ℂ`. -/
theorem isClosed_isospectralStaircase (h : Fin n → Fin n) (Λ : Fin n → ℝ) :
    IsClosed (IsospectralStaircase h Λ) :=
  (isClosed_isospectralHermitian Λ).inter (isClosed_isHessenbergMatrix h)

/-- `IsospectralStaircase h Λ` is compact as a closed subset of `IsospectralHermitian Λ`. -/
theorem isCompact_isospectralStaircase (h : Fin n → Fin n) (Λ : Fin n → ℝ) :
    IsCompact (IsospectralStaircase h Λ) :=
  (isCompact_isospectralHermitian Λ).of_isClosed_subset
    (isClosed_isospectralStaircase h Λ) (fun _ hA ↦ hA.1)

/-- Compactness of `Matrix.IsospectralStaircase h Λ`. -/
instance instCompactSpaceIsospectralStaircase (h : Fin n → Fin n) (Λ : Fin n → ℝ) :
    CompactSpace (IsospectralStaircase h Λ) :=
  isCompact_iff_compactSpace.mp (isCompact_isospectralStaircase h Λ)

theorem isospectralStaircase_mono {h₁ h₂ : Fin n → Fin n} (hle : h₁ ≤ h₂) (Λ : Fin n → ℝ) :
    IsospectralStaircase h₁ Λ ⊆ IsospectralStaircase h₂ Λ :=
  fun _ hA ↦ ⟨hA.1, isHessenbergMatrix_mono hle hA.2⟩

theorem diagonal_comp_perm_mem_isospectralStaircase {h : Fin n → Fin n} (hh : ∀ i, i ≤ h i)
    (Λ : Fin n → ℝ) (σ : Equiv.Perm (Fin n)) :
    diagonal (fun i ↦ (Λ (σ i) : ℂ)) ∈ IsospectralStaircase h Λ :=
  ⟨diagonal_comp_perm_mem_isospectralHermitian Λ σ,
    isHessenbergMatrix_of_isDiag hh (isDiag_diagonal _)⟩

theorem isospectralStaircase_nonempty {h : Fin n → Fin n} (hh : ∀ i, i ≤ h i) (Λ : Fin n → ℝ) :
    (IsospectralStaircase h Λ).Nonempty :=
  ⟨diagonal fun i ↦ (Λ i : ℂ), diagonal_comp_perm_mem_isospectralStaircase hh Λ 1⟩

/-- For `diagonalHessenberg n`, `IsospectralStaircase` equals the `S_n`-orbit of `diagonal Λ`. -/
theorem isospectralStaircase_diagonalHessenberg (Λ : Fin n → ℝ) :
    IsospectralStaircase (diagonalHessenberg n) Λ =
      Set.range fun σ : Equiv.Perm (Fin n) ↦ diagonal (fun i ↦ (Λ (σ i) : ℂ)) := by
  ext A; simp only [mem_isospectralStaircase_iff, Set.mem_range]
  refine ⟨fun ⟨hspec, hhess⟩ ↦ ?_, fun ⟨σ, hσ⟩ ↦ hσ ▸
    diagonal_comp_perm_mem_isospectralStaircase (fun _ ↦ le_rfl) Λ σ⟩
  have hdiag := (isHermitianStaircase_diagonalHessenberg_iff.mp
    ⟨isHermitian_of_mem_isospectralHermitian hspec, hhess⟩).2
  obtain ⟨σ, rfl⟩ := isDiag_and_mem_isospectralHermitian_iff.mp ⟨hspec, hdiag⟩; exact ⟨σ, rfl⟩

/-- For injective `Λ`, the diagonal staircase space (and torus fixed-point set) has
exact cardinality `n!`. -/
theorem natCard_isospectralStaircase_diagonalHessenberg {Λ : Fin n → ℝ}
    (hΛ : Function.Injective Λ) :
    Nat.card (IsospectralStaircase (diagonalHessenberg n) Λ) = n.factorial := by
  rw [isospectralStaircase_diagonalHessenberg,
    Nat.card_congr (Equiv.ofInjective _ (diag_perm_injective_of_injective hΛ)).symm,
    Nat.card_eq_fintype_card, Fintype.card_perm, Fintype.card_fin]

/-- The diagonal image of `IsospectralStaircase (diagonalHessenberg n) Λ` is the permutation
orbit `{Λ ∘ σ | σ ∈ Equiv.Perm (Fin n)}`. -/
theorem image_diagReal_isospectralStaircase_diagonalHessenberg (Λ : Fin n → ℝ) :
    diagReal '' IsospectralStaircase (diagonalHessenberg n) Λ =
      Set.range fun σ : Equiv.Perm (Fin n) ↦ Λ ∘ σ := by
  rw [isospectralStaircase_diagonalHessenberg, ← Set.range_comp]
  congr 1; funext σ; ext i; simp

/-- For `fullHessenberg n`, `IsospectralStaircase` equals `IsospectralHermitian Λ`. -/
theorem isospectralStaircase_fullHessenberg (Λ : Fin n → ℝ) :
    IsospectralStaircase (fullHessenberg n) Λ = IsospectralHermitian Λ := by
  ext A; simp [isHessenbergMatrix_fullHessenberg]

theorem image_diagReal_isospectralStaircase_subset (h : Fin n → Fin n) (Λ : Fin n → ℝ) :
    diagReal '' IsospectralStaircase h Λ ⊆ permutohedron Λ := by
  rw [← image_diagReal_isospectralHermitian Λ]; exact Set.image_mono fun _ hA ↦ hA.1

theorem image_diagReal_isospectralStaircase_fullHessenberg (Λ : Fin n → ℝ) :
    diagReal '' IsospectralStaircase (fullHessenberg n) Λ = permutohedron Λ := by
  rw [isospectralStaircase_fullHessenberg, image_diagReal_isospectralHermitian]

end IsospectralStaircaseSpace

/-! ### 3. Diagonal torus conjugation action, invariance, and fixed points -/

section TorusAction

variable {ι : Type*} [Fintype ι] [DecidableEq ι]

/-- Conjugation action of `ι → Circle` on `Matrix ι ι ℂ` via `TauCeti.unitaryTorusHom`. -/
noncomputable def diagTorusConj (t : ι → Circle) (A : Matrix ι ι ℂ) : Matrix ι ι ℂ :=
  (TauCeti.unitaryTorusHom ι t : Matrix ι ι ℂ) * A *
    star (TauCeti.unitaryTorusHom ι t : Matrix ι ι ℂ)

theorem diagTorusConj_def (t : ι → Circle) (A : Matrix ι ι ℂ) :
    diagTorusConj t A = (TauCeti.unitaryTorusHom ι t : Matrix ι ι ℂ) * A *
      star (TauCeti.unitaryTorusHom ι t : Matrix ι ι ℂ) := rfl

@[simp] theorem diagTorusConj_apply (t : ι → Circle) (A : Matrix ι ι ℂ) (i j : ι) :
    diagTorusConj t A i j = (t i : ℂ) * A i j * star (t j : ℂ) := by
  rw [diagTorusConj_def, TauCeti.coe_unitaryTorusHom, star_eq_conjTranspose,
    diagonal_conjTranspose]
  simp [diagonal_mul, mul_diagonal]

@[simp] theorem diagTorusConj_one (A : Matrix ι ι ℂ) : diagTorusConj 1 A = A := by ext i j; simp

theorem diagTorusConj_mul (t₁ t₂ : ι → Circle) (A : Matrix ι ι ℂ) :
    diagTorusConj (t₁ * t₂) A = diagTorusConj t₁ (diagTorusConj t₂ A) := by
  ext i j; simp only [diagTorusConj_apply, Pi.mul_apply, Circle.coe_mul, star_mul']; ring

theorem continuous_diagTorusConj :
    Continuous (fun p : (ι → Circle) × Matrix ι ι ℂ ↦ diagTorusConj p.1 p.2) := by
  have hT : Continuous (fun t : ι → Circle ↦ (TauCeti.unitaryTorusHom ι t : Matrix ι ι ℂ)) :=
    continuous_subtypeVal.comp (TauCeti.continuous_unitaryTorusHom (n := ι))
  exact ((hT.comp continuous_fst).mul continuous_snd).mul (hT.comp continuous_fst).star

private lemma circle_mul_star_self (z : Circle) : (z : ℂ) * star (z : ℂ) = 1 := by
  rw [Complex.star_def, Complex.mul_conj]; norm_cast; simp

/-- The diagonal subtorus `Δ = {const z | z : Circle}` acts trivially on every matrix. -/
@[simp] theorem diagTorusConj_const (z : Circle) (A : Matrix ι ι ℂ) :
    diagTorusConj (fun _ ↦ z) A = A := by
  ext i j; rw [diagTorusConj_apply, mul_right_comm, circle_mul_star_self, one_mul]

/-- Shifting by a global circle factor preserves `diagTorusConj` (factors through `T^n / Δ`). -/
theorem diagTorusConj_const_mul (z : Circle) (t : ι → Circle) (A : Matrix ι ι ℂ) :
    diagTorusConj (fun i ↦ z * t i) A = diagTorusConj t A := by
  ext i j; simp only [diagTorusConj_apply, Circle.coe_mul, star_mul']
  linear_combination ((t i : ℂ) * A i j * star (t j : ℂ)) * circle_mul_star_self z

theorem diagTorusConj_mem_isospectralHermitian_iff {Λ : ι → ℝ} (t : ι → Circle)
    {A : Matrix ι ι ℂ} :
    diagTorusConj t A ∈ IsospectralHermitian Λ ↔ A ∈ IsospectralHermitian Λ :=
  unitary_conj_mem_isospectralHermitian_iff (TauCeti.unitaryTorusHom ι t)

theorem diagTorusConj_apply_self (t : ι → Circle) (A : Matrix ι ι ℂ) (i : ι) :
    diagTorusConj t A i i = A i i := by
  rw [diagTorusConj_apply, mul_right_comm, circle_mul_star_self, one_mul]

/-- `diagReal` is invariant under diagonal torus conjugation. -/
@[simp] theorem diagReal_diagTorusConj (t : ι → Circle) (A : Matrix ι ι ℂ) :
    diagReal (diagTorusConj t A) = diagReal A := by
  ext i; rw [diagReal_apply, diagTorusConj_apply_self, diagReal_apply]

/-- A matrix is fixed by the diagonal torus conjugation action iff it is diagonal. -/
theorem forall_diagTorusConj_eq_iff_isDiag (A : Matrix ι ι ℂ) :
    (∀ t : ι → Circle, diagTorusConj t A = A) ↔ A.IsDiag := by
  refine ⟨fun hfix i j hij ↦ ?_, fun hdiag t ↦ ?_⟩
  · let t : ι → Circle := Pi.mulSingle i (Circle.exp Real.pi)
    have heq := congr_fun₂ (hfix t) i j
    have hti : (t i : ℂ) = -1 := by simp [t, Circle.coe_exp, Complex.exp_pi_mul_I]
    have htj : (t j : ℂ) = 1 := by simp [t, Pi.mulSingle_eq_of_ne hij.symm]
    rw [diagTorusConj_apply, hti, htj, star_one, mul_one, neg_one_mul] at heq
    exact add_self_eq_zero.mp (by linear_combination -heq)
  · ext i j; by_cases hij : i = j
    · subst hij; exact diagTorusConj_apply_self t A i
    · rw [diagTorusConj_apply, hdiag hij, mul_zero, zero_mul]

/-- Fixed points of the diagonal torus action on `IsospectralHermitian Λ`. -/
theorem fixedPoint_isospectralHermitian_iff {Λ : ι → ℝ} {A : Matrix ι ι ℂ} :
    (A ∈ IsospectralHermitian Λ ∧ ∀ t : ι → Circle, diagTorusConj t A = A) ↔
      ∃ σ : Equiv.Perm ι, A = diagonal (fun i ↦ (Λ (σ i) : ℂ)) := by
  rw [forall_diagTorusConj_eq_iff_isDiag, isDiag_and_mem_isospectralHermitian_iff]

theorem isHessenbergMatrix_diagTorusConj_iff {n : ℕ} {h : Fin n → Fin n} (t : Fin n → Circle)
    {A : Matrix (Fin n) (Fin n) ℂ} :
    IsHessenbergMatrix h (diagTorusConj t A) ↔ IsHessenbergMatrix h A := by
  refine ⟨fun hT i j hij ↦ ?_, fun hA i j hij ↦ by simp [hA i j hij]⟩
  have h0 := hT i j hij; rw [diagTorusConj_apply] at h0
  rcases mul_eq_zero.mp h0 with h1 | h2
  · exact (mul_eq_zero.mp h1).resolve_left (Circle.coe_ne_zero (t j))
  · exact absurd h2 (star_ne_zero.mpr (Circle.coe_ne_zero (t i)))

/-- Diagonal torus conjugation preserves `IsospectralStaircase h Λ`. -/
theorem diagTorusConj_mem_isospectralStaircase_iff {n : ℕ} {h : Fin n → Fin n} {Λ : Fin n → ℝ}
    (t : Fin n → Circle) {A : Matrix (Fin n) (Fin n) ℂ} :
    diagTorusConj t A ∈ IsospectralStaircase h Λ ↔ A ∈ IsospectralStaircase h Λ := by
  simp only [mem_isospectralStaircase_iff, diagTorusConj_mem_isospectralHermitian_iff,
    isHessenbergMatrix_diagTorusConj_iff]

/-- Fixed points of the diagonal torus action on `IsospectralStaircase h Λ`. -/
theorem fixedPoint_isospectralStaircase_iff {n : ℕ} {h : Fin n → Fin n} (hh : ∀ i, i ≤ h i)
    {Λ : Fin n → ℝ} {A : Matrix (Fin n) (Fin n) ℂ} :
    (A ∈ IsospectralStaircase h Λ ∧ ∀ t : Fin n → Circle, diagTorusConj t A = A) ↔
      ∃ σ : Equiv.Perm (Fin n), A = diagonal (fun i ↦ (Λ (σ i) : ℂ)) := by
  rw [mem_isospectralStaircase_iff, forall_diagTorusConj_eq_iff_isDiag]
  exact ⟨fun ⟨⟨hspec, _⟩, hdiag⟩ ↦ isDiag_and_mem_isospectralHermitian_iff.mp ⟨hspec, hdiag⟩,
    fun ⟨σ, hσ⟩ ↦ hσ ▸ ⟨diagonal_comp_perm_mem_isospectralStaircase hh Λ σ, isDiag_diagonal _⟩⟩

end TorusAction

/-! ### 4. Reducible block splitting and non-convexity of the diagonal image -/

section ReducibleBlockSplitting

variable {n : ℕ}

/-- When `h` is a Hessenberg function with a split `h k = k`, every Hermitian staircase matrix `A`
is block-diagonal across `{i | i ≤ k}` and `{j | k < j}`. -/
theorem block_zero_of_isHermitianStaircase_eq_self {R : Type*} [AddMonoid R] [StarAddMonoid R]
    {h : Fin n → Fin n} (hh : IsHessenbergFunction h) {k : Fin n} (hk : h k = k)
    {A : Matrix (Fin n) (Fin n) R} (hA : IsHermitianStaircase h A) {i j : Fin n} (hi : i ≤ k)
    (hj : k < j) : A j i = 0 ∧ A i j = 0 := by
  have hlt : h i < j := lt_of_le_of_lt ((hh.mono hi).trans_eq hk) hj
  exact ⟨hA.2 i j hlt, hA.apply_eq_zero_of_lt (Or.inl hlt)⟩

private lemma exists_subset_map_eq {α β : Type*} (f : α → β) :
    ∀ (s : Finset α) (m : Multiset β), m ≤ s.val.map f →
      ∃ S : Finset α, S ⊆ s ∧ S.val.map f = m := by
  classical
  intro s; induction s using Finset.induction_on with
  | empty => intro m hm; exact ⟨∅, Finset.Subset.refl _, (Multiset.le_zero.mp hm).symm⟩
  | @insert a s ha ih =>
    intro m hm
    rw [Finset.insert_val, Multiset.ndinsert_of_notMem ha, Multiset.map_cons] at hm
    by_cases hmem : f a ∈ m
    · obtain ⟨m', rfl⟩ := Multiset.exists_cons_of_mem hmem
      obtain ⟨S, hSs, hSm⟩ := ih m' ((Multiset.cons_le_cons_iff (f a)).mp hm)
      refine ⟨insert a S, Finset.insert_subset_insert a hSs, ?_⟩
      rw [Finset.insert_val, Multiset.ndinsert_of_notMem (fun h ↦ ha (hSs h)),
        Multiset.map_cons, hSm]
    · have hm' : m ≤ s.val.map f := Multiset.le_iff_count.mpr fun x ↦ by
        by_cases hxa : x = f a
        · subst hxa; simp [Multiset.count_eq_zero.mpr hmem]
        · simpa [Multiset.count_cons_of_ne hxa] using Multiset.le_iff_count.mp hm x
      obtain ⟨S, hSs, hSm⟩ := ih m hm'
      exact ⟨S, hSs.trans (Finset.subset_insert a s), hSm⟩

/-- **Hyperplane constraint for reducible staircase spaces.** If `h` is a Hessenberg function with
a split `h k = k`, then for every `A ∈ IsospectralStaircase h Λ`, the partial diagonal sum
`∑ i ≤ k, diagReal A i` equals `∑ j ∈ S, Λ j` for some `(k.1 + 1)`-subset `S ⊆ Fin n`. -/
theorem exists_subset_sum_eq_of_mem_isospectralStaircase {h : Fin n → Fin n}
    (hh : IsHessenbergFunction h) {k : Fin n} (hk : h k = k) {Λ : Fin n → ℝ}
    {A : Matrix (Fin n) (Fin n) ℂ} (hA : A ∈ IsospectralStaircase h Λ) :
    ∃ S : Finset (Fin n), S.card = k.val + 1 ∧
      ∑ i ∈ Finset.Iic k, diagReal A i = ∑ j ∈ S, Λ j := by
  let splitEquiv : {i : Fin n // i ≤ k} ⊕ {j : Fin n // k < j} ≃ Fin n :=
    { toFun := Sum.elim Subtype.val Subtype.val
      invFun := fun i ↦ if hi : i ≤ k then Sum.inl ⟨i, hi⟩ else Sum.inr ⟨i, not_le.mp hi⟩
      left_inv := fun x ↦ by
        rcases x with ⟨i, hi⟩ | ⟨j, hj⟩
        exacts [by simp [hi], by simp [not_le.mpr hj]]
      right_inv := fun i ↦ by by_cases hi : i ≤ k <;> simp [hi] }
  let A₁ : Matrix {i : Fin n // i ≤ k} {i : Fin n // i ≤ k} ℂ := A.submatrix Subtype.val Subtype.val
  let A₂ : Matrix {j : Fin n // k < j} {j : Fin n // k < j} ℂ := A.submatrix Subtype.val Subtype.val
  have hzero : A.reindex splitEquiv.symm splitEquiv.symm = Matrix.fromBlocks A₁ 0 0 A₂ := by
    have hS := isHermitianStaircase_of_mem_isospectralStaircase hA
    ext x y; rcases x with ⟨i, hi⟩ | ⟨i, hi⟩ <;> rcases y with ⟨j, hj⟩ | ⟨j, hj⟩
    · simp [splitEquiv, A₁]
    · simp [splitEquiv, (block_zero_of_isHermitianStaircase_eq_self hh hk hS hi hj).2]
    · simp [splitEquiv, (block_zero_of_isHermitianStaircase_eq_self hh hk hS hj hi).1]
    · simp [splitEquiv, A₂]
  have hcp_mul : A.charpoly = A₁.charpoly * A₂.charpoly := by
    rw [← Matrix.charpoly_reindex splitEquiv.symm A, hzero, Matrix.charpoly_fromBlocks_zero₁₂]
  have hcp_A := charpoly_eq_of_mem_isospectralHermitian hA.1
  have hne : A₁.charpoly * A₂.charpoly ≠ 0 := by
    rw [← hcp_mul, hcp_A]; exact Finset.prod_ne_zero_iff.mpr fun _ _ ↦ Polynomial.X_sub_C_ne_zero _
  have hle_roots : A₁.charpoly.roots ≤ Finset.univ.val.map (fun i : Fin n ↦ (Λ i : ℂ)) := by
    rw [← roots_prod_X_sub_C_univ (fun i : Fin n ↦ (Λ i : ℂ)), ← hcp_A, hcp_mul,
      Polynomial.roots_mul hne]
    exact Multiset.le_add_right _ _
  obtain ⟨S, _, hSmap⟩ := exists_subset_map_eq (fun i : Fin n ↦ (Λ i : ℂ)) Finset.univ
    A₁.charpoly.roots hle_roots
  have hcardS : S.card = k.val + 1 := by
    have h1 := congr_arg Multiset.card hSmap
    have hsub : Fintype.card {i : Fin n // i ≤ k} = k.val + 1 := by
      rw [Fintype.card_subtype]
      have : (Finset.univ.filter fun i : Fin n ↦ i ≤ k) = Finset.Iic k := by ext i; simp
      rw [this, Fin.card_Iic]
    rw [Multiset.card_map, ← (IsAlgClosed.splits A₁.charpoly).natDegree_eq_card_roots,
      Matrix.charpoly_natDegree_eq_dim, hsub] at h1
    exact h1
  have htr : A₁.trace = ∑ j ∈ S, (Λ j : ℂ) := by
    rw [Matrix.trace_eq_sum_roots_charpoly, ← hSmap, Finset.sum_eq_multiset_sum]
  have htr_eq : A₁.trace = ∑ i ∈ Finset.Iic k, A i i := by
    simp only [Matrix.trace, Matrix.diag, A₁, submatrix_apply]
    rw [← Finset.sum_coe_sort (Finset.Iic k)]
    let eSub : {i : Fin n // i ≤ k} ≃ Finset.Iic k :=
      { toFun := fun x ↦ ⟨x.val, Finset.mem_Iic.mpr x.property⟩,
        invFun := fun x ↦ ⟨x.val, Finset.mem_Iic.mp x.property⟩,
        left_inv := fun _ ↦ rfl, right_inv := fun _ ↦ rfl }
    exact Fintype.sum_equiv eSub _ _ (fun _ ↦ rfl)
  refine ⟨S, hcardS, ?_⟩
  simpa [diagReal, Complex.re_sum] using congr_arg Complex.re (htr_eq.symm.trans htr)

private lemma exists_perm_image_Iic_eq (k : Fin n) {S : Finset (Fin n)} (hS : S.card = k.val + 1) :
    ∃ σ : Equiv.Perm (Fin n), (Finset.Iic k).image σ = S := by
  have hc1 : (Finset.Iic k).card = S.card := by rw [Fin.card_Iic, hS]
  let e₁ : {i // i ∈ Finset.Iic k} ≃ {i // i ∈ S} :=
    Fintype.equivOfCardEq (by rw [Fintype.card_coe, Fintype.card_coe, hc1])
  let e₂ : {i // i ∉ Finset.Iic k} ≃ {i // i ∉ S} := Fintype.equivOfCardEq (by
    simp only [Fintype.card_subtype_compl, Fintype.card_coe, hc1])
  let σ : Equiv.Perm (Fin n) := (Equiv.sumCompl (· ∈ Finset.Iic k)).symm.trans
    ((Equiv.sumCongr e₁ e₂).trans (Equiv.sumCompl (· ∈ S)))
  refine ⟨σ, Finset.ext fun j ↦ ?_⟩; simp only [Finset.mem_image]
  refine ⟨fun ⟨i, hi, heq⟩ ↦ heq ▸ ?_, fun hj ↦ ⟨(e₁.symm ⟨j, hj⟩).val, (e₁.symm ⟨j, hj⟩).property,
    ?_⟩⟩
  · have : σ i = (e₁ ⟨i, hi⟩).val := by simp [σ, Equiv.sumCompl_symm_apply_of_pos hi]
    exact this ▸ (e₁ ⟨i, hi⟩).property
  · simp [σ, Equiv.sumCompl_symm_apply_of_pos (e₁.symm ⟨j, hj⟩).property]

/-- **Non-convexity of the diagonal image for reducible Hessenberg functions.** If `h` is a
reducible Hessenberg function and `Λ : Fin n → ℝ` is non-constant (`∃ a b, Λ a ≠ Λ b`), then
`diagReal '' IsospectralStaircase h Λ` is not convex. -/
theorem not_convex_image_diagReal_of_not_isIrreducible {h : Fin n → Fin n}
    (hh : IsHessenbergFunction h) (hred : ¬ IsIrreducibleHessenberg h) {Λ : Fin n → ℝ}
    (hnc : ∃ a b : Fin n, Λ a ≠ Λ b) : ¬ Convex ℝ (diagReal '' IsospectralStaircase h Λ) := by
  obtain ⟨k, hk_lt, hk_eq⟩ := (not_isIrreducibleHessenberg_iff hh).mp hred
  obtain ⟨a₀, b₀, hab₀⟩ := hnc
  obtain ⟨a, b, hab⟩ : ∃ a b : Fin n, Λ a < Λ b :=
    (lt_or_gt_of_ne hab₀).elim (fun h ↦ ⟨a₀, b₀, h⟩) (fun h ↦ ⟨b₀, a₀, h⟩)
  have hne : a ≠ b := fun h ↦ ne_of_lt hab (congrArg Λ h)
  let rest : Finset (Fin n) := (Finset.univ.erase a).erase b
  have hrest_card : k.val ≤ rest.card := by
    have hb : b ∈ Finset.univ.erase a := Finset.mem_erase.mpr ⟨hne.symm, Finset.mem_univ b⟩
    have : rest.card = n - 2 := by
      rw [Finset.card_erase_of_mem hb, Finset.card_erase_of_mem (Finset.mem_univ a),
        Finset.card_univ, Fintype.card_fin]; omega
    omega
  obtain ⟨T, hTsub, hTcard⟩ := Finset.exists_subset_card_eq hrest_card
  have haT : a ∉ T := fun h ↦ (Finset.mem_erase.mp (Finset.mem_of_mem_erase (hTsub h))).1 rfl
  have hbT : b ∉ T := fun h ↦ (Finset.mem_erase.mp (hTsub h)).1 rfl
  obtain ⟨σ₁, hσ₁⟩ := exists_perm_image_Iic_eq k (S := insert a T)
    (by rw [Finset.card_insert_of_notMem haT, hTcard])
  obtain ⟨σ₂, hσ₂⟩ := exists_perm_image_Iic_eq k (S := insert b T)
    (by rw [Finset.card_insert_of_notMem hbT, hTcard])
  let x₁ : Fin n → ℝ := Λ ∘ σ₁; let x₂ : Fin n → ℝ := Λ ∘ σ₂
  have hx₁ : x₁ ∈ diagReal '' IsospectralStaircase h Λ :=
    ⟨diagonal fun i ↦ (Λ (σ₁ i) : ℂ), diagonal_comp_perm_mem_isospectralStaircase hh.le_apply Λ σ₁,
      by ext i; simp [x₁]⟩
  have hx₂ : x₂ ∈ diagReal '' IsospectralStaircase h Λ :=
    ⟨diagonal fun i ↦ (Λ (σ₂ i) : ℂ), diagonal_comp_perm_mem_isospectralStaircase hh.le_apply Λ σ₂,
      by ext i; simp [x₂]⟩
  let L : (Fin n → ℝ) → ℝ := fun x ↦ ∑ i ∈ Finset.Iic k, x i
  have hLx (σ : Equiv.Perm (Fin n)) (c : Fin n) (hc : c ∉ T)
      (hσ : (Finset.Iic k).image σ = insert c T) : L (Λ ∘ σ) = Λ c + ∑ j ∈ T, Λ j := by
    change ∑ i ∈ Finset.Iic k, Λ (σ i) = _
    rw [← Finset.sum_image (f := Λ) (fun _ _ _ _ huv ↦ σ.injective huv), hσ, Finset.sum_insert hc]
  have hlt : L x₁ < L x₂ := by rw [hLx σ₁ a haT hσ₁, hLx σ₂ b hbT hσ₂]; linarith
  intro hconv
  let vals : Finset ℝ :=
    (Finset.powersetCard (k.val + 1) (Finset.univ : Finset (Fin n))).image fun S ↦ ∑ j ∈ S, Λ j
  have hsub_vals : L '' (diagReal '' IsospectralStaircase h Λ) ⊆ (vals : Set ℝ) := by
    rintro _ ⟨_, ⟨A, hA, rfl⟩, rfl⟩
    obtain ⟨S, hScard, hSsum⟩ := exists_subset_sum_eq_of_mem_isospectralStaircase hh hk_eq hA
    exact Finset.mem_coe.mpr (Finset.mem_image.mpr
      ⟨S, Finset.mem_powersetCard.mpr ⟨Finset.subset_univ S, hScard⟩, hSsum.symm⟩)
  have hIcc_sub : Set.Icc (L x₁) (L x₂) ⊆ L '' (diagReal '' IsospectralStaircase h Λ) := by
    intro r hr; have hden : 0 < L x₂ - L x₁ := sub_pos.mpr hlt
    let t : ℝ := (r - L x₁) / (L x₂ - L x₁)
    have ht0 : 0 ≤ t := div_nonneg (sub_nonneg.mpr hr.1) hden.le
    have ht1 : t ≤ 1 := (div_le_one hden).mpr (by linarith [hr.2])
    refine ⟨(1 - t) • x₁ + t • x₂, hconv hx₁ hx₂ (sub_nonneg.mpr ht1) ht0 (by ring), ?_⟩
    have hlin : L ((1 - t) • x₁ + t • x₂) = (1 - t) * L x₁ + t * L x₂ := by
      simp only [L, Pi.add_apply, Pi.smul_apply, smul_eq_mul, Finset.sum_add_distrib,
        ← Finset.mul_sum]
    rw [hlin]; dsimp only [t]; field_simp [ne_of_gt hden]; ring
  exact (Set.Icc_infinite hlt) (vals.finite_toSet.subset (hIcc_sub.trans hsub_vals))

/-- **Proper subset theorem for reducible staircase spaces.** -/
theorem image_diagReal_isospectralStaircase_ne_permutohedron {h : Fin n → Fin n}
    (hh : IsHessenbergFunction h) (hred : ¬ IsIrreducibleHessenberg h) {Λ : Fin n → ℝ}
    (hnc : ∃ a b : Fin n, Λ a ≠ Λ b) :
    diagReal '' IsospectralStaircase h Λ ≠ permutohedron Λ := fun heq ↦
  not_convex_image_diagReal_of_not_isIrreducible hh hred hnc (heq ▸ convex_convexHull ℝ _)

theorem image_diagReal_isospectralStaircase_ssubset_permutohedron {h : Fin n → Fin n}
    (hh : IsHessenbergFunction h) (hred : ¬ IsIrreducibleHessenberg h) {Λ : Fin n → ℝ}
    (hnc : ∃ a b : Fin n, Λ a ≠ Λ b) :
    diagReal '' IsospectralStaircase h Λ ⊂ permutohedron Λ :=
  ssubset_iff_subset_ne.mpr ⟨image_diagReal_isospectralStaircase_subset h Λ,
    image_diagReal_isospectralStaircase_ne_permutohedron hh hred hnc⟩

end ReducibleBlockSplitting

/-! ### 5. Torus tangent weights (root weights `e_i - e_j`) and linear relations -/

section RootWeights

variable {ι : Type*} [DecidableEq ι]

/-- The integer root weight `α_{i,j} = e_i - e_j` in `ι → ℤ`. -/
def rootWeight (i j : ι) : ι → ℤ := Pi.single i (1 : ℤ) - Pi.single j (1 : ℤ)

theorem rootWeight_def (i j : ι) : rootWeight i j = Pi.single i (1 : ℤ) - Pi.single j (1 : ℤ) := rfl

@[simp] theorem rootWeight_apply (i j k : ι) :
    rootWeight i j k = (if k = i then (1 : ℤ) else 0) - (if k = j then (1 : ℤ) else 0) := by
  simp [rootWeight_def, Pi.single_apply]

@[simp] theorem rootWeight_self (i : ι) : rootWeight i i = 0 := by ext k; simp

theorem rootWeight_neg (i j : ι) : -rootWeight i j = rootWeight j i := by ext k; simp

/-- Triangle additive identity: `α_{i,j} + α_{j,k} = α_{i,k}`. -/
theorem rootWeight_add_rootWeight (i j k : ι) : rootWeight i j + rootWeight j k = rootWeight i k :=
  by ext l; simp [rootWeight_apply]

theorem rootWeight_sum [Fintype ι] (i j : ι) : ∑ k : ι, rootWeight i j k = 0 := by
  simp [Finset.sum_sub_distrib]

theorem rootWeight_ne_zero {i j : ι} (hij : i ≠ j) : rootWeight i j ≠ 0 := fun h0 ↦ by
  have := congr_fun h0 i; simp [hij] at this

/-- Pairing a torus element `t : ι → Circle` with `rootWeight i j` gives `t i * (t j)⁻¹`. -/
theorem prod_zpow_rootWeight [Fintype ι] (t : ι → Circle) (i j : ι) :
    ∏ k : ι, (t k) ^ (rootWeight i j k) = t i * (t j)⁻¹ := by
  have hsplit (k : ι) : (t k) ^ (rootWeight i j k) =
      (t k) ^ ((Pi.single i (1 : ℤ) : ι → ℤ) k) *
        ((t k) ^ ((Pi.single j (1 : ℤ) : ι → ℤ) k))⁻¹ := by
    by_cases h1 : k = i <;> by_cases h2 : k = j <;> simp_all [rootWeight_apply]
  simp_rw [hsplit, Finset.prod_mul_distrib, Finset.prod_inv_distrib]
  have hsingle (a : ι) : ∏ k : ι, (t k) ^ ((Pi.single a (1 : ℤ) : ι → ℤ) k) = t a := by
    rw [Finset.prod_eq_single a (fun k _ hk ↦ by simp [Pi.single_eq_of_ne hk])
      (fun h ↦ absurd (Finset.mem_univ a) h)]; simp
  rw [hsingle i, hsingle j]

/-- Diagonal torus conjugation scales `Matrix.single i j c` by the root character
`∏ k, (t k) ^ (rootWeight i j k)`. -/
theorem diagTorusConj_single [Fintype ι] (t : ι → Circle) (i j : ι) (c : ℂ) :
    diagTorusConj t (Matrix.single i j c) =
      ((∏ k : ι, (t k) ^ (rootWeight i j k) : Circle) : ℂ) • Matrix.single i j c := by
  rw [prod_zpow_rootWeight]; ext a b
  by_cases ha : i = a <;> by_cases hb : j = b
  · subst ha hb
    have hinv : ((t i * (t j)⁻¹ : Circle) : ℂ) = (t i : ℂ) * star (t j : ℂ) := by
      rw [Circle.coe_mul, Circle.coe_inv_eq_conj, Complex.star_def]
    simp only [diagTorusConj_apply, Matrix.single_apply, true_and, ↓reduceIte, Matrix.smul_apply,
      smul_eq_mul, hinv]; ring
  · simp [ha, hb]
  · simp [ha, hb]
  · simp [ha, hb]

theorem rootWeight_injOn_lt {n : ℕ} :
    Set.InjOn (fun p : Fin n × Fin n ↦ rootWeight p.1 p.2) {p | p.1 < p.2} := by
  rintro ⟨i₁, j₁⟩ h₁ ⟨i₂, j₂⟩ h₂ heq
  have h1 : i₁ ≠ j₁ := ne_of_lt h₁
  have hi : i₁ = i₂ := by
    by_contra hne; have := congr_fun heq i₁
    simp only [rootWeight_apply, ↓reduceIte, h1, hne] at this; split_ifs at this <;> omega
  subst hi
  have hj : j₁ = j₂ := by
    by_contra hne; have := congr_fun heq j₁
    simp only [rootWeight_apply, h1.symm, ↓reduceIte, hne] at this; omega
  exact Prod.ext rfl hj

/-- The finite set of root weights `α_{i,j} = e_i - e_j` over all active edges `(i, j)` of `h`. -/
def hessenbergRootWeights {n : ℕ} (h : Fin n → Fin n) : Finset (Fin n → ℤ) :=
  (hessenbergEdges h).image fun p ↦ rootWeight p.1 p.2

theorem hessenbergRootWeights_def {n : ℕ} (h : Fin n → Fin n) :
    hessenbergRootWeights h = (hessenbergEdges h).image fun p ↦ rootWeight p.1 p.2 := rfl

/-- The number of distinct root weights equals `hessenbergDim h`. -/
theorem card_hessenbergRootWeights {n : ℕ} (h : Fin n → Fin n) :
    (hessenbergRootWeights h).card = hessenbergDim h := by
  rw [hessenbergRootWeights_def, Finset.card_image_of_injOn
    (fun _ hp _ hq ↦ rootWeight_injOn_lt (mem_hessenbergEdges_iff.mp hp).1
      (mem_hessenbergEdges_iff.mp hq).1), card_hessenbergEdges_eq_hessenbergDim]

/-- Whenever an irreducible Hessenberg function is not tridiagonal, its active edge set contains
a triangle `(i₀, i₁), (i₁, i₂), (i₀, i₂)` with `α_{i₀,i₁} + α_{i₁,i₂} - α_{i₀,i₂} = 0`. -/
theorem exists_triangle_of_not_tridiagonal {n : ℕ} {h : Fin n → Fin n}
    (hh : IsHessenbergFunction h) (hirr : IsIrreducibleHessenberg h)
    (hne : h ≠ tridiagonalHessenberg n) :
    ∃ (i₀ i₁ i₂ : Fin n), i₀ < i₁ ∧ i₁ < i₂ ∧
      (i₀, i₁) ∈ hessenbergEdges h ∧ (i₁, i₂) ∈ hessenbergEdges h ∧
      (i₀, i₂) ∈ hessenbergEdges h ∧
      rootWeight i₀ i₁ + rootWeight i₁ i₂ - rootWeight i₀ i₂ = 0 := by
  have hle := (isIrreducibleHessenberg_iff_tridiagonalHessenberg_le hh).mp hirr
  obtain ⟨i₀, hi₀⟩ : ∃ i₀ : Fin n, tridiagonalHessenberg n i₀ < h i₀ := by
    by_contra hno; push Not at hno; exact hne (funext fun i ↦ le_antisymm (hno i) (hle i))
  have h2 : min (i₀.val + 1) (n - 1) < (h i₀).val := hi₀
  have hlt_n : i₀.val + 2 < n := by have := (h i₀).isLt; omega
  let i₁ : Fin n := ⟨i₀.val + 1, by omega⟩; let i₂ : Fin n := ⟨i₀.val + 2, hlt_n⟩
  have h01 : i₀ < i₁ := Fin.lt_def.mpr (by dsimp [i₁]; omega)
  have h12 : i₁ < i₂ := Fin.lt_def.mpr (by dsimp [i₁, i₂]; omega)
  have hi₂_le : i₂ ≤ h i₀ := Fin.le_def.mpr (by dsimp [i₂]; omega)
  refine ⟨i₀, i₁, i₂, h01, h12, mem_hessenbergEdges_iff.mpr ⟨h01, h12.le.trans hi₂_le⟩,
    mem_hessenbergEdges_iff.mpr ⟨h12, hi₂_le.trans (hh.mono h01.le)⟩,
    mem_hessenbergEdges_iff.mpr ⟨h01.trans h12, hi₂_le⟩,
    by rw [rootWeight_add_rootWeight, sub_self]⟩

/-- **Failure of general position for `n ≥ 4`.** For any irreducible non-tridiagonal Hessenberg
function on `Fin n` with `4 ≤ n`, there is a 3-edge triangle relation AND an additional active
edge outside that triangle (so the linear relation has a zero coefficient on some root weight). -/
theorem exists_edge_outside_triangle_of_not_tridiagonal {n : ℕ} (hn : 4 ≤ n) {h : Fin n → Fin n}
    (hh : IsHessenbergFunction h) (hirr : IsIrreducibleHessenberg h)
    (hne : h ≠ tridiagonalHessenberg n) :
    ∃ (i₀ i₁ i₂ : Fin n) (e : Fin n × Fin n),
      (i₀, i₁) ∈ hessenbergEdges h ∧ (i₁, i₂) ∈ hessenbergEdges h ∧
      (i₀, i₂) ∈ hessenbergEdges h ∧
      rootWeight i₀ i₁ + rootWeight i₁ i₂ - rootWeight i₀ i₂ = 0 ∧
      e ∈ hessenbergEdges h ∧ e ≠ (i₀, i₁) ∧ e ≠ (i₁, i₂) ∧ e ≠ (i₀, i₂) := by
  obtain ⟨i₀, i₁, i₂, _, _, h01, h12, h02, hrel⟩ := exists_triangle_of_not_tridiagonal hh hirr hne
  have hge : 4 ≤ (hessenbergEdges h).card := by
    rw [card_hessenbergEdges_eq_hessenbergDim]
    have hlow := sub_one_le_hessenbergDim_of_isIrreducible hirr
    have hne_dim : hessenbergDim h ≠ n - 1 :=
      mt (hessenbergDim_eq_sub_one_iff hh hirr).mp hne
    omega
  have hsub : ({(i₀, i₁), (i₁, i₂), (i₀, i₂)} : Finset (Fin n × Fin n)).card ≤ 3 :=
    (Finset.card_insert_le _ _).trans (Nat.succ_le_succ
      ((Finset.card_insert_le _ _).trans (by simp)))
  have hlt : ({(i₀, i₁), (i₁, i₂), (i₀, i₂)} : Finset (Fin n × Fin n)).card <
      (hessenbergEdges h).card := by omega
  obtain ⟨e, he_in, he_not⟩ := Finset.exists_mem_notMem_of_card_lt_card hlt
  simp only [Finset.mem_insert, Finset.mem_singleton, not_or] at he_not
  exact ⟨i₀, i₁, i₂, e, h01, h12, h02, hrel, he_in, he_not.1, he_not.2.1, he_not.2.2⟩

/-- For `n = 3` and `fullHessenberg 3`, the unique linear relation among the three roots
`α_{0,1}, α_{1,2}, α_{0,2}` has `c₂ = c₁` and `c₃ = -c₁` (general position). -/
theorem fullHessenberg_three_rootWeight_kernel_iff (c₁ c₂ c₃ : ℤ) :
    c₁ • rootWeight (0 : Fin 3) 1 + c₂ • rootWeight (1 : Fin 3) 2 +
      c₃ • rootWeight (0 : Fin 3) 2 = 0 ↔ c₂ = c₁ ∧ c₃ = -c₁ := by
  refine ⟨fun h ↦ ?_, fun ⟨h2, h3⟩ ↦ ?_⟩
  · have h0 := congr_fun h 0; have h1 := congr_fun h 1
    simp [rootWeight_apply] at h0 h1; omega
  · subst h2 h3; ext k; fin_cases k <;> simp [rootWeight_apply]

end RootWeights

/-! ### 6. Concrete low-dimensional positive and negative witnesses -/

section Witnesses

/-- Positive witness (`n = 3`): `tridiagonalHessenberg 3 = ![1, 2, 2]`, and `fullHessenberg 3`
is irreducible with dimension `3`, complexity `1`, and `3` root weights. -/
theorem fullHessenberg_three_witness :
    tridiagonalHessenberg 3 = ![1, 2, 2] ∧
    IsHessenbergFunction (fullHessenberg 3) ∧ IsIrreducibleHessenberg (fullHessenberg 3) ∧
    hessenbergDim (fullHessenberg 3) = 3 ∧ hessenbergComplexity (fullHessenberg 3) = 1 ∧
    (hessenbergRootWeights (fullHessenberg 3)).card = 3 :=
  ⟨by funext i; fin_cases i <;> decide,
    isHessenbergFunction_fullHessenberg 3, isIrreducibleHessenberg_fullHessenberg 3,
    by rw [hessenbergDim_fullHessenberg],
    by rw [hessenbergComplexity_def, hessenbergDim_fullHessenberg]; norm_num,
    by rw [card_hessenbergRootWeights, hessenbergDim_fullHessenberg]⟩

/-- Positive witness (`n = 4`): the two irreducible complexity-`1` Hessenberg functions are
`![2, 2, 3, 3]` and `![1, 3, 3, 3]`, and the count is `2`. -/
theorem bumpHessenberg_four_witnesses :
    bumpHessenberg (0 : Fin 4) = ![2, 2, 3, 3] ∧ bumpHessenberg (1 : Fin 4) = ![1, 3, 3, 3] ∧
    IsHessenbergFunction (![2, 2, 3, 3] : Fin 4 → Fin 4) ∧
    IsIrreducibleHessenberg (![2, 2, 3, 3] : Fin 4 → Fin 4) ∧
    hessenbergDim (![2, 2, 3, 3] : Fin 4 → Fin 4) = 4 ∧
    hessenbergComplexity (![2, 2, 3, 3] : Fin 4 → Fin 4) = 1 ∧
    (Finset.univ.filter fun h : Fin 4 → Fin 4 ↦
      IsHessenbergFunction h ∧ IsIrreducibleHessenberg h ∧ hessenbergComplexity h = 1).card =
      2 := by
  have h0 : bumpHessenberg (0 : Fin 4) = ![2, 2, 3, 3] := by funext i; fin_cases i <;> decide
  have h1 : bumpHessenberg (1 : Fin 4) = ![1, 3, 3, 3] := by funext i; fin_cases i <;> decide
  exact ⟨h0, h1, h0 ▸ isHessenbergFunction_bumpHessenberg 0,
    h0 ▸ isIrreducibleHessenberg_bumpHessenberg 0,
    by rw [← h0, hessenbergDim_bumpHessenberg (by decide)],
    by rw [hessenbergComplexity_def, ← h0, hessenbergDim_bumpHessenberg (by decide)]; norm_num,
    card_irreducible_hessenbergComplexity_eq_one (n := 4) (by norm_num)⟩

/-- Positive witness (`n = 5`): the three irreducible complexity-`1` Hessenberg functions are
`![2, 2, 3, 4, 4]`, `![1, 3, 3, 4, 4]`, and `![1, 2, 4, 4, 4]`, and the count is `3`. -/
theorem bumpHessenberg_five_witnesses :
    bumpHessenberg (0 : Fin 5) = ![2, 2, 3, 4, 4] ∧
    bumpHessenberg (1 : Fin 5) = ![1, 3, 3, 4, 4] ∧
    bumpHessenberg (2 : Fin 5) = ![1, 2, 4, 4, 4] ∧
    (Finset.univ.filter fun h : Fin 5 → Fin 5 ↦
      IsHessenbergFunction h ∧ IsIrreducibleHessenberg h ∧ hessenbergComplexity h = 1).card =
      3 :=
  ⟨by funext i; fin_cases i <;> decide, by funext i; fin_cases i <;> decide,
    by funext i; fin_cases i <;> decide,
    card_irreducible_hessenbergComplexity_eq_one (n := 5) (by norm_num)⟩

/-- Negative witness (`n = 2`, diagonal): for `Λ = ![0, 1]`, the diagonal image is
`{![0, 1], ![1, 0]}`, missing `![1/2, 1/2] ∈ permutohedron Λ`, hence not convex. -/
theorem diagonalHessenberg_two_witness :
    let Λ : Fin 2 → ℝ := ![0, 1]
    ¬ IsIrreducibleHessenberg (diagonalHessenberg 2) ∧
    diagReal '' IsospectralStaircase (diagonalHessenberg 2) Λ = {![0, 1], ![1, 0]} ∧
    (![(1 / 2 : ℝ), 1 / 2] : Fin 2 → ℝ) ∈ permutohedron Λ ∧
    (![(1 / 2 : ℝ), 1 / 2] : Fin 2 → ℝ) ∉
      diagReal '' IsospectralStaircase (diagonalHessenberg 2) Λ ∧
    ¬ Convex ℝ (diagReal '' IsospectralStaircase (diagonalHessenberg 2) Λ) := by
  intro Λ
  have himg : diagReal '' IsospectralStaircase (diagonalHessenberg 2) Λ = {![0, 1], ![1, 0]} := by
    rw [isospectralStaircase_diagonalHessenberg]
    ext x; simp only [Set.mem_image, Set.mem_range, Set.mem_insert_iff, Set.mem_singleton_iff]
    refine ⟨?_, fun h ↦ h.elim (fun hr ↦ hr ▸ ⟨_, ⟨1, rfl⟩, by ext i; fin_cases i <;> simp [Λ]⟩)
      (fun hr ↦ hr ▸ ⟨_, ⟨Equiv.swap 0 1, rfl⟩, by ext i; fin_cases i <;> simp [Λ]⟩)⟩
    rintro ⟨_, ⟨σ, rfl⟩, rfl⟩
    have hx : diagReal (diagonal fun i ↦ (Λ (σ i) : ℂ)) = Λ ∘ σ := by ext i; simp
    rw [hx]
    have h0 : σ 0 = 0 ∨ σ 0 = 1 := by omega
    have h1 : σ 1 = 0 ∨ σ 1 = 1 := by omega
    have hne : σ 0 ≠ σ 1 := fun h ↦ absurd (σ.injective h) (by decide)
    rcases h0 with h0 | h0 <;> rcases h1 with h1 | h1
    · exact absurd (h0.trans h1.symm) hne
    · left; ext i; fin_cases i <;> simp [Λ, h0, h1]
    · right; ext i; fin_cases i <;> simp [Λ, h0, h1]
    · exact absurd (h0.trans h1.symm) hne
  have hmid_mem : (![(1 / 2 : ℝ), 1 / 2] : Fin 2 → ℝ) ∈ permutohedron Λ := by
    have h1 : (![0, 1] : Fin 2 → ℝ) ∈ permutohedron Λ :=
      subset_convexHull ℝ _ ⟨1, by ext i; fin_cases i <;> simp [Λ]⟩
    have h2 : (![1, 0] : Fin 2 → ℝ) ∈ permutohedron Λ :=
      subset_convexHull ℝ _ ⟨Equiv.swap 0 1, by ext i; fin_cases i <;> simp [Λ]⟩
    have hc : (1 / 2 : ℝ) • (![0, 1] : Fin 2 → ℝ) + (1 / 2 : ℝ) • ![1, 0] = ![1 / 2, 1 / 2] := by
      ext i; fin_cases i <;> norm_num
    exact hc ▸ (convex_convexHull ℝ _) h1 h2 (by norm_num) (by norm_num) (by norm_num)
  have hmid_not : (![(1 / 2 : ℝ), 1 / 2] : Fin 2 → ℝ) ∉
      diagReal '' IsospectralStaircase (diagonalHessenberg 2) Λ := by
    rw [himg]; rintro (h | h) <;> (have := congr_fun h 0; norm_num at this)
  exact ⟨not_isIrreducibleHessenberg_diagonalHessenberg le_rfl, himg, hmid_mem, hmid_not,
    not_convex_image_diagReal_of_not_isIrreducible (isHessenbergFunction_diagonalHessenberg 2)
      (not_isIrreducibleHessenberg_diagonalHessenberg le_rfl) ⟨0, 1, by simp [Λ]⟩⟩

/-- Sharpness witness (`n = 6`): `h = ![1, 2, 2, 5, 5, 5]` (`(2, 3, 3, 6, 6, 6)`) splits at `k = 2`
into two `3 × 3` blocks, has `hessenbergDim h = 5` and `hessenbergComplexity h = 0`, yet
`h ≠ tridiagonalHessenberg 6`. -/
theorem reducible_six_complexity_zero_witness :
    let h : Fin 6 → Fin 6 := ![1, 2, 2, 5, 5, 5]
    IsHessenbergFunction h ∧ ¬ IsIrreducibleHessenberg h ∧ h 2 = 2 ∧
    hessenbergDim h = 5 ∧ hessenbergComplexity h = 0 ∧ h ≠ tridiagonalHessenberg 6 := by
  intro h; have hh : IsHessenbergFunction h := by decide
  have hdim : hessenbergDim h = 5 := by rw [hessenbergDim_def]; decide
  refine ⟨hh, (not_isIrreducibleHessenberg_iff hh).mpr ⟨2, by decide, by decide⟩, by decide,
    hdim, by rw [hessenbergComplexity_def, hdim]; norm_num, fun heq ↦ ?_⟩
  have htr : (tridiagonalHessenberg 6 2).val = 3 := by decide
  have hh2 : (h 2).val = 2 := by decide
  have := congr_arg Fin.val (congr_fun heq 2)
  omega

end Witnesses

end Matrix
