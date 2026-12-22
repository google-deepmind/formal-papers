/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The PaperLib contributors
-/
module

public import Mathlib.Analysis.Convex.Combination
public import Mathlib.Basic.Real.Basic

import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Module
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Tetrahedral Subdivision and Triangular-Prism Covering Engine

General convex-geometry infrastructure for certifying that a tetrahedron or triangular prism with
rational coordinates over a common positive integer denominator is covered by a finite family of
convex sets via decidable binary edge-subdivision trees.

## Main definitions

- `PaperLib.Convex.scaleGrid`, `PaperLib.Convex.evalScaledPoint`: scaled integer-grid evaluation
  in an arbitrary real vector space `V`.
- `PaperLib.Convex.TetTree`, `PaperLib.Convex.splitLeftGrid`, `PaperLib.Convex.splitRightGrid`,
  `PaperLib.Convex.evalTet4`, `PaperLib.Convex.splitTet4`, `PaperLib.Convex.checkTetVertices`,
  `PaperLib.Convex.checkTetTree`: decidable binary edge-subdivision trees on tetrahedra over
  `ℤ × ℤ × ℤ`.
- `PaperLib.Convex.verticalPrismSet`, `PaperLib.Convex.checkPrismTrees`: translated triangular
  prisms and three-tetrahedron subdivision certificates.

## Main results

- `PaperLib.Convex.evalScaledPoint_scale`, `PaperLib.Convex.evalScaledPoint_scaleGrid`,
  `PaperLib.Convex.evalScaledPoint_affine`, `PaperLib.Convex.evalScaledPoint_affine_scaleGrid`:
  denominator-scaling and affine-combination identities for integer-scaled points.
- `PaperLib.Convex.convexHull_range_subset_union_update`: general edge-split decomposition for
  convex hulls.
- `PaperLib.Convex.convexHull_subset_iUnion_of_checkTetTree`: soundness of tetrahedral subdivision
  trees certifying coverings by convex sets.
- `PaperLib.Convex.convex_verticalPrismSet`,
  `PaperLib.Convex.verticalPrismSet_subset_union_three_convexHull`,
  `PaperLib.Convex.verticalPrismSet_eq_convexHull_six`,
  `PaperLib.Convex.verticalPrismSet_eq_union_three_convexHull`,
  `PaperLib.Convex.verticalPrismSet_subset_iUnion_of_checkPrismTrees`: canonical three-tetrahedron
  triangulation of a translated triangular prism and soundness of three-tree covering certificates.

## References

- R. T. Rockafellar (1970), *Convex Analysis*, Princeton University Press, ISBN `0-691-08069-0`.
- W. M. Goldman (1999), *Complex Hyperbolic Geometry*, Oxford University Press,
  ISBN `0-19-853793-X`.
* Tiehong Zhao, *Generators for the Euclidean Picard Modular Groups*, arXiv:1006.3331 (2010)
  (source licensed under CC-PDDC).

## Tags

convex hull, tetrahedron, triangular prism, subdivision tree, covering certificate
-/

public section

open Function Set

namespace PaperLib.Convex

/-! ### 1. Scaled Integer Grid Evaluation -/

section GridEvaluation

/-- Scales an integer lattice triple `p : ℤ × ℤ × ℤ` by a natural number `k : ℕ`. -/
@[expose] def scaleGrid (k : ℕ) (p : ℤ × ℤ × ℤ) : ℤ × ℤ × ℤ :=
  ((k : ℤ) * p.1, (k : ℤ) * p.2.1, (k : ℤ) * p.2.2)

theorem scaleGrid_def (k : ℕ) (p : ℤ × ℤ × ℤ) :
    scaleGrid k p = ((k : ℤ) * p.1, (k : ℤ) * p.2.1, (k : ℤ) * p.2.2) := rfl

@[simp, grind =]
theorem scaleGrid_fst (k : ℕ) (p : ℤ × ℤ × ℤ) :
    (scaleGrid k p).1 = (k : ℤ) * p.1 := rfl

@[simp, grind =]
theorem scaleGrid_snd_fst (k : ℕ) (p : ℤ × ℤ × ℤ) :
    (scaleGrid k p).2.1 = (k : ℤ) * p.2.1 := rfl

@[simp, grind =]
theorem scaleGrid_snd_snd (k : ℕ) (p : ℤ × ℤ × ℤ) :
    (scaleGrid k p).2.2 = (k : ℤ) * p.2.2 := rfl

/-- Scaling a triple with `scaleGrid` agrees with natural-number scalar multiplication. -/
theorem scaleGrid_eq_nsmul (k : ℕ) (p : ℤ × ℤ × ℤ) : scaleGrid k p = k • p := by
  ext <;> simp [nsmul_eq_mul]

@[simp, grind =]
theorem scaleGrid_zero (p : ℤ × ℤ × ℤ) : scaleGrid 0 p = 0 := by
  ext <;> simp

@[simp, grind =]
theorem scaleGrid_one (p : ℤ × ℤ × ℤ) : scaleGrid 1 p = p := by
  ext <;> simp

section VectorSpace

variable {V : Type*} [AddCommGroup V] [Module ℝ V]

/-- Evaluates an integer triple `p : ℤ × ℤ × ℤ` at denominator `d : ℕ` with respect to reference
vectors `e₀ e₁ e₂ : V`. -/
@[expose] noncomputable def evalScaledPoint (e₀ e₁ e₂ : V) (d : ℕ) (p : ℤ × ℤ × ℤ) : V :=
  ((d : ℝ)⁻¹) • ((p.1 : ℝ) • e₀ + (p.2.1 : ℝ) • e₁ + (p.2.2 : ℝ) • e₂)

theorem evalScaledPoint_def (e₀ e₁ e₂ : V) (d : ℕ) (p : ℤ × ℤ × ℤ) :
    evalScaledPoint e₀ e₁ e₂ d p =
      ((d : ℝ)⁻¹) • ((p.1 : ℝ) • e₀ + (p.2.1 : ℝ) • e₁ + (p.2.2 : ℝ) • e₂) := rfl

@[simp, grind =]
theorem evalScaledPoint_zero_point {e₀ e₁ e₂ : V} {d : ℕ} :
    evalScaledPoint e₀ e₁ e₂ d (0 : ℤ × ℤ × ℤ) = 0 := by
  simp [evalScaledPoint]

@[simp, grind =]
theorem evalScaledPoint_zero_denom {e₀ e₁ e₂ : V} {p : ℤ × ℤ × ℤ} :
    evalScaledPoint e₀ e₁ e₂ 0 p = 0 := by
  simp [evalScaledPoint]

@[simp, grind =]
theorem evalScaledPoint_add {e₀ e₁ e₂ : V} {d : ℕ} (p q : ℤ × ℤ × ℤ) :
    evalScaledPoint e₀ e₁ e₂ d (p + q) =
      evalScaledPoint e₀ e₁ e₂ d p + evalScaledPoint e₀ e₁ e₂ d q := by
  simp only [evalScaledPoint, Prod.fst_add, Prod.snd_add, Int.cast_add]
  module

@[simp, grind =]
theorem evalScaledPoint_neg {e₀ e₁ e₂ : V} {d : ℕ} (p : ℤ × ℤ × ℤ) :
    evalScaledPoint e₀ e₁ e₂ d (-p) = -evalScaledPoint e₀ e₁ e₂ d p := by
  simp only [evalScaledPoint, Prod.fst_neg, Prod.snd_neg, Int.cast_neg]
  module

@[simp, grind =]
theorem evalScaledPoint_sub {e₀ e₁ e₂ : V} {d : ℕ} (p q : ℤ × ℤ × ℤ) :
    evalScaledPoint e₀ e₁ e₂ d (p - q) =
      evalScaledPoint e₀ e₁ e₂ d p - evalScaledPoint e₀ e₁ e₂ d q := by
  simp only [evalScaledPoint, Prod.fst_sub, Prod.snd_sub, Int.cast_sub]
  module

@[grind =]
theorem evalScaledPoint_nsmul {e₀ e₁ e₂ : V} {d : ℕ} (k : ℕ) (p : ℤ × ℤ × ℤ) :
    evalScaledPoint e₀ e₁ e₂ d (k • p) = (k : ℝ) • evalScaledPoint e₀ e₁ e₂ d p := by
  rw [← scaleGrid_eq_nsmul]
  simp only [evalScaledPoint, scaleGrid_fst, scaleGrid_snd_fst, scaleGrid_snd_snd, Int.cast_mul,
    Int.cast_natCast]
  module

@[grind =]
theorem evalScaledPoint_zsmul {e₀ e₁ e₂ : V} {d : ℕ} (k : ℤ) (p : ℤ × ℤ × ℤ) :
    evalScaledPoint e₀ e₁ e₂ d (k • p) = (k : ℝ) • evalScaledPoint e₀ e₁ e₂ d p := by
  have h1 : (k • p).1 = k * p.1 := zsmul_eq_mul ..
  have h2 : (k • p).2.1 = k * p.2.1 := zsmul_eq_mul ..
  have h3 : (k • p).2.2 = k * p.2.2 := zsmul_eq_mul ..
  simp only [evalScaledPoint, h1, h2, h3, Int.cast_mul]
  module

/-- Scaling both the integer coordinates and the denominator by a positive natural number `k`
preserves `evalScaledPoint`. -/
theorem evalScaledPoint_scale {e₀ e₁ e₂ : V} {d k : ℕ} (hk : 0 < k) (p : ℤ × ℤ × ℤ) :
    evalScaledPoint e₀ e₁ e₂ (k * d) ((k : ℤ) * p.1, (k : ℤ) * p.2.1, (k : ℤ) * p.2.2) =
      evalScaledPoint e₀ e₁ e₂ d p := by
  by_cases hd : d = 0
  · subst hd
    simp
  have hk_ne : (k : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr hk.ne'
  have hd_ne : (d : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr hd
  simp only [evalScaledPoint, Nat.cast_mul, Int.cast_mul, Int.cast_natCast]
  rw [smul_add, smul_add, smul_add, smul_add]
  simp only [smul_smul]
  match_scalars <;> field_simp

/-- `evalScaledPoint` is invariant under simultaneous `scaleGrid` and denominator multiplication by
a positive natural number `k`. -/
theorem evalScaledPoint_scaleGrid {e₀ e₁ e₂ : V} {d k : ℕ} (hk : 0 < k) (p : ℤ × ℤ × ℤ) :
    evalScaledPoint e₀ e₁ e₂ (k * d) (scaleGrid k p) = evalScaledPoint e₀ e₁ e₂ d p := by
  simpa [scaleGrid_def] using evalScaledPoint_scale hk p

/-- Evaluating `a • p + b • q` at denominator `(a + b) * d` yields the convex combination of the
evaluated points `p` and `q` with weights `a / (a + b)` and `1 - a / (a + b)`. -/
theorem evalScaledPoint_affine {e₀ e₁ e₂ : V} {d a b : ℕ} (ha : 0 < a) (hb : 0 < b)
    (p q : ℤ × ℤ × ℤ) :
    evalScaledPoint e₀ e₁ e₂ ((a + b) * d) (a • p + b • q) =
      ((a : ℝ) / ((a + b : ℕ) : ℝ)) • evalScaledPoint e₀ e₁ e₂ d p +
        (1 - (a : ℝ) / ((a + b : ℕ) : ℝ)) • evalScaledPoint e₀ e₁ e₂ d q := by
  by_cases hd : d = 0
  · subst hd
    simp
  have hwt : 1 - (a : ℝ) / ((a + b : ℕ) : ℝ) = (b : ℝ) / ((a + b : ℕ) : ℝ) := by
    rw [Nat.cast_add]
    field_simp
    ring
  rw [hwt, ← scaleGrid_eq_nsmul a p, ← scaleGrid_eq_nsmul b q]
  simp only [evalScaledPoint, Prod.fst_add, Prod.snd_add, scaleGrid_fst, scaleGrid_snd_fst,
    scaleGrid_snd_snd, Int.cast_add, Int.cast_mul, Int.cast_natCast, Nat.cast_mul, Nat.cast_add]
  rw [smul_add, smul_add, smul_add, smul_add, smul_add, smul_add]
  simp only [smul_smul, add_smul]
  match_scalars <;> field_simp

/-- Grid-scaled form of `evalScaledPoint_affine`. -/
theorem evalScaledPoint_affine_scaleGrid {e₀ e₁ e₂ : V} {d a b : ℕ} (ha : 0 < a) (hb : 0 < b)
    (p q : ℤ × ℤ × ℤ) :
    evalScaledPoint e₀ e₁ e₂ ((a + b) * d) (scaleGrid a p + scaleGrid b q) =
      ((a : ℝ) / ((a + b : ℕ) : ℝ)) • evalScaledPoint e₀ e₁ e₂ d p +
        (1 - (a : ℝ) / ((a + b : ℕ) : ℝ)) • evalScaledPoint e₀ e₁ e₂ d q := by
  simpa [scaleGrid_eq_nsmul] using evalScaledPoint_affine ha hb p q

end VectorSpace

end GridEvaluation

/-! ### 2. Convex-Hull Edge Split Lemma -/

section EdgeSplit

variable {V : Type*} [AddCommGroup V] [Module ℝ V]

private lemma mem_convexHull_update_of_le {ι : Type*} [DecidableEq ι] (T : ι → V)
    {i j : ι} (hij : i ≠ j) {r : ℝ} (hr₁ : r ≤ 1) {s : Finset ι} (hi : i ∈ s) (hj : j ∈ s)
    {w : ι → ℝ} (hw₀ : ∀ k ∈ s, 0 ≤ w k) (hw₁ : s.sum w = 1) (hle : r * w j ≤ (1 - r) * w i) :
    s.affineCombination ℝ T w ∈
      convexHull ℝ (Set.range (Function.update T j (r • T i + (1 - r) • T j))) := by
  let mPt : V := r • T i + (1 - r) • T j
  let T' : ι → V := Function.update T j mPt
  by_cases hr1_eq : r = 1
  · subst hr1_eq
    have hwj0 : w j = 0 := by
      have hwj_le : w j ≤ 0 := by linarith
      exact le_antisymm hwj_le (hw₀ j hj)
    have heq : s.affineCombination ℝ T w = s.affineCombination ℝ T' w := by
      rw [Finset.affineCombination_eq_linear_combination s T w hw₁,
        Finset.affineCombination_eq_linear_combination s T' w hw₁]
      refine Finset.sum_congr rfl fun k _ ↦ ?_
      by_cases hkj : k = j
      · subst hkj
        simp [hwj0]
      · simp [T', hkj]
    rw [heq]
    exact affineCombination_mem_convexHull hw₀ hw₁
  · have hr1_pos : 0 < 1 - r := sub_pos.mpr (lt_of_le_of_ne hr₁ hr1_eq)
    let w' : ι → ℝ := fun k ↦
      if k = j then w j / (1 - r)
      else if k = i then w i - r * w j / (1 - r)
      else w k
    have hw'₀ : ∀ k ∈ s, 0 ≤ w' k := by
      intro k hk
      dsimp only [w']
      split_ifs with hkj hki
      · exact div_nonneg (hw₀ j hj) hr1_pos.le
      · rw [sub_nonneg, div_le_iff₀ hr1_pos, mul_comm (w i)]
        exact hle
      · exact hw₀ k hk
    have hw'₁ : s.sum w' = 1 := by
      have hj_erase : j ∈ s.erase i := Finset.mem_erase.mpr ⟨hij.symm, hj⟩
      rw [← Finset.add_sum_erase s w' hi, ← Finset.add_sum_erase (s.erase i) w' hj_erase]
      have hsum_rest :
          ∑ k ∈ (s.erase i).erase j, w' k = ∑ k ∈ (s.erase i).erase j, w k := by
        refine Finset.sum_congr rfl fun k hk ↦ ?_
        have hkj : k ≠ j := (Finset.mem_erase.mp hk).1
        have hki : k ≠ i := (Finset.mem_erase.mp (Finset.mem_erase.mp hk).2).1
        simp [w', hkj, hki]
      have hwi' : w' i = w i - r * w j / (1 - r) := by simp [w', hij]
      have hwj' : w' j = w j / (1 - r) := by simp [w']
      have hpair : w' i + w' j = w i + w j := by
        rw [hwi', hwj']
        field_simp
        ring
      rw [hsum_rest, ← add_assoc, hpair, add_assoc]
      have hsum_orig : w i + (w j + ∑ k ∈ (s.erase i).erase j, w k) = s.sum w := by
        rw [Finset.add_sum_erase (s.erase i) w hj_erase, Finset.add_sum_erase s w hi]
      linarith
    have heq : s.affineCombination ℝ T w = s.affineCombination ℝ T' w' := by
      rw [Finset.affineCombination_eq_linear_combination s T w hw₁,
        Finset.affineCombination_eq_linear_combination s T' w' hw'₁]
      have hj_erase : j ∈ s.erase i := Finset.mem_erase.mpr ⟨hij.symm, hj⟩
      rw [← Finset.add_sum_erase s _ hi, ← Finset.add_sum_erase (s.erase i) _ hj_erase,
        ← Finset.add_sum_erase s _ hi, ← Finset.add_sum_erase (s.erase i) _ hj_erase]
      have hsum_rest :
          ∑ k ∈ (s.erase i).erase j, w k • T k =
            ∑ k ∈ (s.erase i).erase j, w' k • T' k := by
        refine Finset.sum_congr rfl fun k hk ↦ ?_
        have hkj : k ≠ j := (Finset.mem_erase.mp hk).1
        have hki : k ≠ i := (Finset.mem_erase.mp (Finset.mem_erase.mp hk).2).1
        simp [w', T', hkj, hki]
      have hTi : T' i = T i := Function.update_of_ne hij mPt T
      have hTj : T' j = r • T i + (1 - r) • T j := Function.update_self j mPt T
      have hwi' : w' i = w i - r * w j / (1 - r) := by simp [w', hij]
      have hwj' : w' j = w j / (1 - r) := by simp [w']
      have hc1 : (w i - r * w j / (1 - r)) + (w j / (1 - r)) * r = w i := by
        field_simp
        ring
      have hc2 : (w j / (1 - r)) * (1 - r) = w j := by
        field_simp
      have hpair : w i • T i + w j • T j = w' i • T' i + w' j • T' j := by
        rw [hTi, hTj, hwi', hwj', smul_add, smul_smul, smul_smul, ← add_assoc, ← add_smul,
          hc1, hc2]
      rw [hsum_rest, ← add_assoc, ← add_assoc (w' i • T' i), hpair]
    rw [heq]
    exact affineCombination_mem_convexHull hw'₀ hw'₁

/-- Splitting an edge `(i, j)` (`i ≠ j`) of an indexed vertex family `T : ι → V` at
`r • T i + (1 - r) • T j` (`0 ≤ r ≤ 1`) decomposes `convexHull ℝ (Set.range T)` into the union of
the two convex hulls obtained by replacing `T j` or `T i` with the split point. -/
theorem convexHull_range_subset_union_update {ι : Type*} [DecidableEq ι] (T : ι → V)
    {i j : ι} (hij : i ≠ j) {r : ℝ} (hr₀ : 0 ≤ r) (hr₁ : r ≤ 1) :
    convexHull ℝ (Set.range T) ⊆
      convexHull ℝ (Set.range (Function.update T j (r • T i + (1 - r) • T j))) ∪
      convexHull ℝ (Set.range (Function.update T i (r • T i + (1 - r) • T j))) := by
  intro x hx
  rw [convexHull_range_eq_exists_affineCombination] at hx
  obtain ⟨s, w, hw₀, hw₁, rfl⟩ := hx
  let s' : Finset ι := insert i (insert j s)
  let w' : ι → ℝ := fun k ↦ if k ∈ s then w k else 0
  have hsub : s ⊆ s' := Finset.subset_insert j s |>.trans (Finset.subset_insert i _)
  have hw'₀ : ∀ k ∈ s', 0 ≤ w' k := fun k _ ↦ by
    dsimp only [w']
    split_ifs with hks
    exacts [hw₀ k hks, le_rfl]
  have hw'₁ : s'.sum w' = 1 := by
    rw [← hw₁, Eq.symm (Finset.sum_subset hsub fun k _ hks ↦ by simp [hks])]
    exact Finset.sum_congr rfl fun k hk ↦ by simp [hk]
  have heq : s.affineCombination ℝ T w = s'.affineCombination ℝ T w' := by
    rw [Finset.affineCombination_eq_linear_combination s T w hw₁,
      Finset.affineCombination_eq_linear_combination s' T w' hw'₁,
      ← Finset.sum_subset hsub fun k _ hks ↦ by simp [w', hks]]
    exact Finset.sum_congr rfl fun k hk ↦ by simp [w', hk]
  rw [heq]
  have hi : i ∈ s' := Finset.mem_insert_self i _
  have hj : j ∈ s' := Finset.mem_insert_of_mem (Finset.mem_insert_self j _)
  rcases le_total (r * w' j) ((1 - r) * w' i) with hle | hle
  · exact Or.inl (mem_convexHull_update_of_le T hij hr₁ hi hj hw'₀ hw'₁ hle)
  · have hr'₁ : 1 - r ≤ 1 := sub_le_self 1 hr₀
    have hm_eq : (1 - r) • T j + (1 - (1 - r)) • T i = r • T i + (1 - r) • T j := by
      rw [sub_sub_cancel, add_comm]
    have hle' : (1 - r) * w' i ≤ (1 - (1 - r)) * w' j := by
      simpa [sub_sub_cancel] using hle
    refine Or.inr ?_
    rw [← hm_eq]
    exact mem_convexHull_update_of_le T hij.symm hr'₁ hj hi hw'₀ hw'₁ hle'

end EdgeSplit

/-! ### 3. Decidable Tetrahedral Subdivision Tree -/

section TetTreeEngine

/-- Binary subdivision tree for certifying that a tetrahedron over `ℤ × ℤ × ℤ` is covered by `m`
convex regions. A leaf `leaf idx` certifies the tetrahedron lies in region `idx : Fin m`; an
internal node `split i j a b left right` subdivides edge `(i, j)` in positive ratio `a : b`. -/
inductive TetTree (m : ℕ) : Type
  | leaf (idx : Fin m) : TetTree m
  | split (i j : Fin 4) (a b : ℕ) (left right : TetTree m) : TetTree m
  deriving DecidableEq

/-- Left child tetrahedron in `ℤ × ℤ × ℤ` obtained by replacing vertex `j` with `a • T i + b • T j`
and scaling the remaining vertices by `a + b`. -/
@[expose] def splitLeftGrid (i j : Fin 4) (a b : ℕ) (T : Fin 4 → ℤ × ℤ × ℤ) : Fin 4 → ℤ × ℤ × ℤ :=
  Function.update (fun k ↦ scaleGrid (a + b) (T k)) j (scaleGrid a (T i) + scaleGrid b (T j))

/-- Right child tetrahedron in `ℤ × ℤ × ℤ` obtained by replacing vertex `i` with `a • T i + b • T j`
and scaling the remaining vertices by `a + b`. -/
@[expose] def splitRightGrid (i j : Fin 4) (a b : ℕ) (T : Fin 4 → ℤ × ℤ × ℤ) : Fin 4 → ℤ × ℤ × ℤ :=
  Function.update (fun k ↦ scaleGrid (a + b) (T k)) i (scaleGrid a (T i) + scaleGrid b (T j))

theorem splitLeftGrid_def (i j : Fin 4) (a b : ℕ) (T : Fin 4 → ℤ × ℤ × ℤ) :
    splitLeftGrid i j a b T =
      Function.update (fun k ↦ scaleGrid (a + b) (T k)) j
        (scaleGrid a (T i) + scaleGrid b (T j)) := rfl

theorem splitRightGrid_def (i j : Fin 4) (a b : ℕ) (T : Fin 4 → ℤ × ℤ × ℤ) :
    splitRightGrid i j a b T =
      Function.update (fun k ↦ scaleGrid (a + b) (T k)) i
        (scaleGrid a (T i) + scaleGrid b (T j)) := rfl

@[simp, grind =]
theorem splitLeftGrid_self (i j : Fin 4) (a b : ℕ) (T : Fin 4 → ℤ × ℤ × ℤ) :
    splitLeftGrid i j a b T j = scaleGrid a (T i) + scaleGrid b (T j) :=
  Function.update_self j _ _

@[simp, grind =]
theorem splitLeftGrid_of_ne (i j : Fin 4) (a b : ℕ) (T : Fin 4 → ℤ × ℤ × ℤ) {k : Fin 4}
    (hk : k ≠ j) :
    splitLeftGrid i j a b T k = scaleGrid (a + b) (T k) :=
  Function.update_of_ne hk _ _

@[simp, grind =]
theorem splitRightGrid_self (i j : Fin 4) (a b : ℕ) (T : Fin 4 → ℤ × ℤ × ℤ) :
    splitRightGrid i j a b T i = scaleGrid a (T i) + scaleGrid b (T j) :=
  Function.update_self i _ _

@[simp, grind =]
theorem splitRightGrid_of_ne (i j : Fin 4) (a b : ℕ) (T : Fin 4 → ℤ × ℤ × ℤ) {k : Fin 4}
    (hk : k ≠ i) :
    splitRightGrid i j a b T k = scaleGrid (a + b) (T k) :=
  Function.update_of_ne hk _ _

/-- `splitLeftGrid` at `j` expressed with natural-number scalar multiplication. -/
theorem splitLeftGrid_self_nsmul (i j : Fin 4) (a b : ℕ) (T : Fin 4 → ℤ × ℤ × ℤ) :
    splitLeftGrid i j a b T j = a • T i + b • T j := by
  simp [scaleGrid_eq_nsmul]

/-- `splitRightGrid` at `i` expressed with natural-number scalar multiplication. -/
theorem splitRightGrid_self_nsmul (i j : Fin 4) (a b : ℕ) (T : Fin 4 → ℤ × ℤ × ℤ) :
    splitRightGrid i j a b T i = a • T i + b • T j := by
  simp [scaleGrid_eq_nsmul]

/-- Packages four grid points `(p₀, p₁, p₂, p₃)` as a map `Fin 4 → ℤ × ℤ × ℤ`. -/
@[expose] def evalTet4 (p₀ p₁ p₂ p₃ : ℤ × ℤ × ℤ) : Fin 4 → ℤ × ℤ × ℤ
  | 0 => p₀
  | 1 => p₁
  | 2 => p₂
  | 3 => p₃

@[simp, grind =]
theorem evalTet4_zero (p₀ p₁ p₂ p₃ : ℤ × ℤ × ℤ) : evalTet4 p₀ p₁ p₂ p₃ 0 = p₀ := rfl

@[simp, grind =]
theorem evalTet4_one (p₀ p₁ p₂ p₃ : ℤ × ℤ × ℤ) : evalTet4 p₀ p₁ p₂ p₃ 1 = p₁ := rfl

@[simp, grind =]
theorem evalTet4_two (p₀ p₁ p₂ p₃ : ℤ × ℤ × ℤ) : evalTet4 p₀ p₁ p₂ p₃ 2 = p₂ := rfl

@[simp, grind =]
theorem evalTet4_three (p₀ p₁ p₂ p₃ : ℤ × ℤ × ℤ) : evalTet4 p₀ p₁ p₂ p₃ 3 = p₃ := rfl

/-- Updates slot `k : Fin 4` of `(p₀, p₁, p₂, p₃)` with `m` while scaling the remaining three
vertices by `s`. -/
@[expose] def splitTet4 (s : ℕ) (p₀ p₁ p₂ p₃ m : ℤ × ℤ × ℤ) :
    Fin 4 → (ℤ × ℤ × ℤ) × (ℤ × ℤ × ℤ) × (ℤ × ℤ × ℤ) × (ℤ × ℤ × ℤ)
  | 0 => (m, scaleGrid s p₁, scaleGrid s p₂, scaleGrid s p₃)
  | 1 => (scaleGrid s p₀, m, scaleGrid s p₂, scaleGrid s p₃)
  | 2 => (scaleGrid s p₀, scaleGrid s p₁, m, scaleGrid s p₃)
  | 3 => (scaleGrid s p₀, scaleGrid s p₁, scaleGrid s p₂, m)

@[simp, grind =]
theorem splitTet4_zero (s : ℕ) (p₀ p₁ p₂ p₃ m : ℤ × ℤ × ℤ) :
    splitTet4 s p₀ p₁ p₂ p₃ m 0 = (m, scaleGrid s p₁, scaleGrid s p₂, scaleGrid s p₃) := rfl

@[simp, grind =]
theorem splitTet4_one (s : ℕ) (p₀ p₁ p₂ p₃ m : ℤ × ℤ × ℤ) :
    splitTet4 s p₀ p₁ p₂ p₃ m 1 = (scaleGrid s p₀, m, scaleGrid s p₂, scaleGrid s p₃) := rfl

@[simp, grind =]
theorem splitTet4_two (s : ℕ) (p₀ p₁ p₂ p₃ m : ℤ × ℤ × ℤ) :
    splitTet4 s p₀ p₁ p₂ p₃ m 2 = (scaleGrid s p₀, scaleGrid s p₁, m, scaleGrid s p₃) := rfl

@[simp, grind =]
theorem splitTet4_three (s : ℕ) (p₀ p₁ p₂ p₃ m : ℤ × ℤ × ℤ) :
    splitTet4 s p₀ p₁ p₂ p₃ m 3 = (scaleGrid s p₀, scaleGrid s p₁, scaleGrid s p₂, m) := rfl

private lemma evalTet4_apply (T : Fin 4 → ℤ × ℤ × ℤ) :
    evalTet4 (T 0) (T 1) (T 2) (T 3) = T := by
  funext k
  fin_cases k <;> rfl

private lemma evalTet4_splitTet4_left (i j : Fin 4) (a b : ℕ) (p₀ p₁ p₂ p₃ : ℤ × ℤ × ℤ) :
    let T := evalTet4 p₀ p₁ p₂ p₃
    let m := scaleGrid a (T i) + scaleGrid b (T j)
    let q := splitTet4 (a + b) p₀ p₁ p₂ p₃ m j
    evalTet4 q.1 q.2.1 q.2.2.1 q.2.2.2 = splitLeftGrid i j a b T := by
  funext k
  fin_cases j <;> fin_cases k <;> simp

private lemma evalTet4_splitTet4_right (i j : Fin 4) (a b : ℕ) (p₀ p₁ p₂ p₃ : ℤ × ℤ × ℤ) :
    let T := evalTet4 p₀ p₁ p₂ p₃
    let m := scaleGrid a (T i) + scaleGrid b (T j)
    let q := splitTet4 (a + b) p₀ p₁ p₂ p₃ m i
    evalTet4 q.1 q.2.1 q.2.2.1 q.2.2.2 = splitRightGrid i j a b T := by
  funext k
  fin_cases i <;> fin_cases k <;> simp

/-- Unchecked four-vertex recursive evaluator underlying `checkTetTree` for fast kernel
verification without repeated `Function.update` closures. -/
@[expose] def checkTetVertices {m : ℕ} (pred : Fin m → ℕ → ℤ × ℤ × ℤ → Bool) (d : ℕ)
    (p₀ p₁ p₂ p₃ : ℤ × ℤ × ℤ) : TetTree m → Bool
  | .leaf idx => pred idx d p₀ && pred idx d p₁ && pred idx d p₂ && pred idx d p₃
  | .split i j a b left right =>
    (i != j) && (a != 0) && (b != 0) &&
      let s := a + b
      let d' := s * d
      let T := evalTet4 p₀ p₁ p₂ p₃
      let mPt := scaleGrid a (T i) + scaleGrid b (T j)
      let l := splitTet4 s p₀ p₁ p₂ p₃ mPt j
      let r := splitTet4 s p₀ p₁ p₂ p₃ mPt i
      checkTetVertices pred d' l.1 l.2.1 l.2.2.1 l.2.2.2 left &&
        checkTetVertices pred d' r.1 r.2.1 r.2.2.1 r.2.2.2 right

/-- Decidably verifies that a tetrahedral subdivision tree `tree : TetTree m` certifies vertex
membership in convex regions via `pred` starting from denominator `d` and tetrahedron `T`. -/
@[expose] def checkTetTree {m : ℕ} (pred : Fin m → ℕ → ℤ × ℤ × ℤ → Bool) (d : ℕ)
    (T : Fin 4 → ℤ × ℤ × ℤ) (tree : TetTree m) : Bool :=
  (d != 0) && checkTetVertices pred d (T 0) (T 1) (T 2) (T 3) tree

theorem checkTetTree_def {m : ℕ} (pred : Fin m → ℕ → ℤ × ℤ × ℤ → Bool) (d : ℕ)
    (T : Fin 4 → ℤ × ℤ × ℤ) (tree : TetTree m) :
    checkTetTree pred d T tree =
      ((d != 0) && checkTetVertices pred d (T 0) (T 1) (T 2) (T 3) tree) := rfl

private lemma checkTetVertices_congr {m : ℕ} (pred : Fin m → ℕ → ℤ × ℤ × ℤ → Bool) (d : ℕ)
    {p₀ p₁ p₂ p₃ : ℤ × ℤ × ℤ} {T : Fin 4 → ℤ × ℤ × ℤ}
    (hT : evalTet4 p₀ p₁ p₂ p₃ = T) (tree : TetTree m) :
    checkTetVertices pred d p₀ p₁ p₂ p₃ tree =
      checkTetVertices pred d (T 0) (T 1) (T 2) (T 3) tree := by
  have h0 : p₀ = T 0 := congrFun hT 0
  have h1 : p₁ = T 1 := congrFun hT 1
  have h2 : p₂ = T 2 := congrFun hT 2
  have h3 : p₃ = T 3 := congrFun hT 3
  subst h0; subst h1; subst h2; subst h3
  rfl

@[simp, grind =]
theorem checkTetTree_leaf {m : ℕ} (pred : Fin m → ℕ → ℤ × ℤ × ℤ → Bool) (d : ℕ)
    (T : Fin 4 → ℤ × ℤ × ℤ) (idx : Fin m) :
    checkTetTree pred d T (.leaf idx) =
      ((d != 0) && pred idx d (T 0) && pred idx d (T 1) && pred idx d (T 2) &&
        pred idx d (T 3)) := by
  simp [checkTetTree, checkTetVertices, Bool.and_assoc]

@[simp, grind =]
theorem checkTetTree_split {m : ℕ} (pred : Fin m → ℕ → ℤ × ℤ × ℤ → Bool) (d : ℕ)
    (T : Fin 4 → ℤ × ℤ × ℤ) (i j : Fin 4) (a b : ℕ) (left right : TetTree m) :
    checkTetTree pred d T (.split i j a b left right) =
      ((i != j) && (a != 0) && (b != 0) &&
        checkTetTree pred ((a + b) * d) (splitLeftGrid i j a b T) left &&
        checkTetTree pred ((a + b) * d) (splitRightGrid i j a b T) right) := by
  by_cases hd : d = 0
  · subst hd
    simp [checkTetTree]
  have hd_ne : (d != 0) = true := bne_iff_ne.mpr hd
  by_cases ha : a = 0
  · subst ha
    simp [checkTetTree, checkTetVertices, hd_ne]
  have ha_ne : (a != 0) = true := bne_iff_ne.mpr ha
  by_cases hb : b = 0
  · subst hb
    simp [checkTetTree, checkTetVertices, hd_ne, ha_ne]
  have hb_ne : (b != 0) = true := bne_iff_ne.mpr hb
  have hab_ne : ((a + b) * d != 0) = true :=
    bne_iff_ne.mpr (mul_ne_zero (Nat.add_pos_left (Nat.pos_of_ne_zero ha) b).ne' hd)
  simp only [checkTetTree, hd_ne, Bool.true_and, checkTetVertices, ha_ne, hb_ne,
    Bool.and_true, hab_ne]
  have hL_eq := evalTet4_splitTet4_left i j a b (T 0) (T 1) (T 2) (T 3)
  have hR_eq := evalTet4_splitTet4_right i j a b (T 0) (T 1) (T 2) (T 3)
  rw [checkTetVertices_congr pred ((a + b) * d) hL_eq left,
    checkTetVertices_congr pred ((a + b) * d) hR_eq right,
    evalTet4_apply, Bool.and_assoc]

private lemma evalScaledPoint_splitLeftGrid {V : Type*} [AddCommGroup V] [Module ℝ V]
    {e₀ e₁ e₂ : V} {d a b : ℕ} (ha : 0 < a) (hb : 0 < b) (i j : Fin 4) (T : Fin 4 → ℤ × ℤ × ℤ) :
    (fun k ↦ evalScaledPoint e₀ e₁ e₂ ((a + b) * d) (splitLeftGrid i j a b T k)) =
      Function.update (fun k ↦ evalScaledPoint e₀ e₁ e₂ d (T k)) j
        (((a : ℝ) / ((a + b : ℕ) : ℝ)) • evalScaledPoint e₀ e₁ e₂ d (T i) +
          (1 - (a : ℝ) / ((a + b : ℕ) : ℝ)) • evalScaledPoint e₀ e₁ e₂ d (T j)) := by
  ext k
  by_cases hkj : k = j
  · subst hkj
    simp [evalScaledPoint_affine_scaleGrid ha hb]
  · have hab : 0 < a + b := Nat.add_pos_left ha b
    simp [hkj, evalScaledPoint_scaleGrid hab]

private lemma evalScaledPoint_splitRightGrid {V : Type*} [AddCommGroup V] [Module ℝ V]
    {e₀ e₁ e₂ : V} {d a b : ℕ} (ha : 0 < a) (hb : 0 < b) (i j : Fin 4) (T : Fin 4 → ℤ × ℤ × ℤ) :
    (fun k ↦ evalScaledPoint e₀ e₁ e₂ ((a + b) * d) (splitRightGrid i j a b T k)) =
      Function.update (fun k ↦ evalScaledPoint e₀ e₁ e₂ d (T k)) i
        (((a : ℝ) / ((a + b : ℕ) : ℝ)) • evalScaledPoint e₀ e₁ e₂ d (T i) +
          (1 - (a : ℝ) / ((a + b : ℕ) : ℝ)) • evalScaledPoint e₀ e₁ e₂ d (T j)) := by
  ext k
  by_cases hki : k = i
  · subst hki
    simp [evalScaledPoint_affine_scaleGrid ha hb]
  · have hab : 0 < a + b := Nat.add_pos_left ha b
    simp [hki, evalScaledPoint_scaleGrid hab]

/-- **Soundness of tetrahedral subdivision trees**: if `S : Fin m → Set V` is a family of convex
sets, every accepted leaf predicate implies membership in `S idx` at positive denominators, and
`checkTetTree pred d T tree = true`, then the evaluated tetrahedron is contained in `⋃ idx, S idx`.
-/
theorem convexHull_subset_iUnion_of_checkTetTree {V : Type*} [AddCommGroup V] [Module ℝ V]
    {e₀ e₁ e₂ : V} {m : ℕ} {S : Fin m → Set V} (hconv : ∀ idx, Convex ℝ (S idx))
    {pred : Fin m → ℕ → ℤ × ℤ × ℤ → Bool}
    (hpred : ∀ idx d p, 0 < d → pred idx d p = true →
      evalScaledPoint e₀ e₁ e₂ d p ∈ S idx)
    {d : ℕ} {T : Fin 4 → ℤ × ℤ × ℤ} {tree : TetTree m}
    (hcheck : checkTetTree pred d T tree = true) :
    convexHull ℝ (Set.range fun k ↦ evalScaledPoint e₀ e₁ e₂ d (T k)) ⊆ ⋃ idx, S idx := by
  induction tree generalizing d T with
  | leaf idx =>
    rw [checkTetTree_leaf] at hcheck
    simp only [Bool.and_eq_true, bne_iff_ne] at hcheck
    obtain ⟨⟨⟨⟨hd, h0⟩, h1⟩, h2⟩, h3⟩ := hcheck
    have hd_pos : 0 < d := Nat.pos_of_ne_zero hd
    refine Set.Subset.trans (convexHull_min ?_ (hconv idx)) (Set.subset_iUnion S idx)
    rintro _ ⟨k, rfl⟩
    fin_cases k
    · exact hpred idx d (T 0) hd_pos h0
    · exact hpred idx d (T 1) hd_pos h1
    · exact hpred idx d (T 2) hd_pos h2
    · exact hpred idx d (T 3) hd_pos h3
  | split i j a b left right ihL ihR =>
    rw [checkTetTree_split] at hcheck
    simp only [Bool.and_eq_true, bne_iff_ne] at hcheck
    obtain ⟨⟨⟨⟨hij, ha0⟩, hb0⟩, hL⟩, hR⟩ := hcheck
    have ha : 0 < a := Nat.pos_of_ne_zero ha0
    have hb : 0 < b := Nat.pos_of_ne_zero hb0
    have hab_pos : (0 : ℝ) < ((a + b : ℕ) : ℝ) := Nat.cast_pos.mpr (Nat.add_pos_left ha b)
    let r : ℝ := (a : ℝ) / ((a + b : ℕ) : ℝ)
    have hr₀ : 0 ≤ r := div_nonneg (Nat.cast_nonneg a) hab_pos.le
    have hr₁ : r ≤ 1 := by
      rw [div_le_one hab_pos, Nat.cast_add]
      linarith [Nat.cast_nonneg (α := ℝ) b]
    have hsplit := convexHull_range_subset_union_update
      (fun k ↦ evalScaledPoint e₀ e₁ e₂ d (T k)) hij hr₀ hr₁
    refine Set.Subset.trans hsplit (Set.union_subset ?_ ?_)
    · rw [← evalScaledPoint_splitLeftGrid ha hb i j T]
      exact ihL hL
    · rw [← evalScaledPoint_splitRightGrid ha hb i j T]
      exact ihR hR

end TetTreeEngine

/-! ### 4. Vertical / Translated Triangular Prism Decomposition -/

section PrismDecomposition

variable {V : Type*} [AddCommGroup V] [Module ℝ V]

/-- Translated triangular prism spanned by the base triangle `(b₀, b₁, b₂)` and translation vector
`δ`: `{α₀ • b₀ + α₁ • b₁ + α₂ • b₂ + s • δ | αᵢ ≥ 0, ∑ αᵢ = 1, 0 ≤ s ≤ 1}`. -/
@[expose] def verticalPrismSet (b₀ b₁ b₂ δ : V) : Set V :=
  { x | ∃ (α₀ α₁ α₂ s : ℝ),
      0 ≤ α₀ ∧ 0 ≤ α₁ ∧ 0 ≤ α₂ ∧ α₀ + α₁ + α₂ = 1 ∧ 0 ≤ s ∧ s ≤ 1 ∧
      x = α₀ • b₀ + α₁ • b₁ + α₂ • b₂ + s • δ }

theorem verticalPrismSet_def (b₀ b₁ b₂ δ : V) :
    verticalPrismSet b₀ b₁ b₂ δ =
      { x | ∃ (α₀ α₁ α₂ s : ℝ),
          0 ≤ α₀ ∧ 0 ≤ α₁ ∧ 0 ≤ α₂ ∧ α₀ + α₁ + α₂ = 1 ∧ 0 ≤ s ∧ s ≤ 1 ∧
          x = α₀ • b₀ + α₁ • b₁ + α₂ • b₂ + s • δ } := rfl

@[grind =]
theorem mem_verticalPrismSet_iff {b₀ b₁ b₂ δ x : V} :
    x ∈ verticalPrismSet b₀ b₁ b₂ δ ↔
      ∃ (α₀ α₁ α₂ s : ℝ),
        0 ≤ α₀ ∧ 0 ≤ α₁ ∧ 0 ≤ α₂ ∧ α₀ + α₁ + α₂ = 1 ∧ 0 ≤ s ∧ s ≤ 1 ∧
        x = α₀ • b₀ + α₁ • b₁ + α₂ • b₂ + s • δ := Iff.rfl

/-- `verticalPrismSet b₀ b₁ b₂ δ` is convex. -/
theorem convex_verticalPrismSet (b₀ b₁ b₂ δ : V) : Convex ℝ (verticalPrismSet b₀ b₁ b₂ δ) := by
  rintro x ⟨α₀, α₁, α₂, s, hα₀, hα₁, hα₂, hα, hs₀, hs₁, rfl⟩
    y ⟨β₀, β₁, β₂, t, hβ₀, hβ₁, hβ₂, hβ, ht₀, ht₁, rfl⟩ a b ha hb hab
  refine ⟨a * α₀ + b * β₀, a * α₁ + b * β₁, a * α₂ + b * β₂, a * s + b * t,
    by positivity, by positivity, by positivity, ?_, by positivity, ?_, ?_⟩
  · linear_combination a * hα + b * hβ + hab
  · nlinarith
  · module

/-- Every translated triangular prism is covered by the canonical 3-tetrahedron triangulation
`![b₀, b₁, b₂, b₂ + δ]`, `![b₀, b₁, b₁ + δ, b₂ + δ]`, `![b₀, b₀ + δ, b₁ + δ, b₂ + δ]`. -/
theorem verticalPrismSet_subset_union_three_convexHull (b₀ b₁ b₂ δ : V) :
    verticalPrismSet b₀ b₁ b₂ δ ⊆
      convexHull ℝ (Set.range ![b₀, b₁, b₂, b₂ + δ]) ∪
      convexHull ℝ (Set.range ![b₀, b₁, b₁ + δ, b₂ + δ]) ∪
      convexHull ℝ (Set.range ![b₀, b₀ + δ, b₁ + δ, b₂ + δ]) := by
  rintro x ⟨α₀, α₁, α₂, s, hα₀, hα₁, hα₂, hα, hs₀, hs₁, rfl⟩
  by_cases h₁ : s ≤ α₂
  · refine Or.inl (Or.inl ?_)
    refine mem_convexHull_of_exists_fintype ![α₀, α₁, α₂ - s, s] ![b₀, b₁, b₂, b₂ + δ]
      (fun k ↦ by fin_cases k <;> dsimp <;> linarith)
      (by simp [Fin.sum_univ_four]; linarith) (fun k ↦ Set.mem_range_self k) ?_
    simp [Fin.sum_univ_four]
    module
  · by_cases h₂ : s ≤ α₁ + α₂
    · refine Or.inl (Or.inr ?_)
      refine mem_convexHull_of_exists_fintype ![α₀, α₁ + α₂ - s, s - α₂, α₂]
        ![b₀, b₁, b₁ + δ, b₂ + δ]
        (fun k ↦ by fin_cases k <;> dsimp <;> linarith)
        (by simp [Fin.sum_univ_four]; linarith) (fun k ↦ Set.mem_range_self k) ?_
      simp [Fin.sum_univ_four]
      module
    · refine Or.inr ?_
      refine mem_convexHull_of_exists_fintype ![1 - s, s - α₁ - α₂, α₁, α₂]
        ![b₀, b₀ + δ, b₁ + δ, b₂ + δ]
        (fun k ↦ by fin_cases k <;> dsimp <;> linarith)
        (by simp [Fin.sum_univ_four]; linarith) (fun k ↦ Set.mem_range_self k) ?_
      have hα₀_eq : α₀ = 1 - α₁ - α₂ := by linarith
      simp [Fin.sum_univ_four, hα₀_eq]
      module

/-- The translated triangular prism `verticalPrismSet b₀ b₁ b₂ δ` equals the convex hull of its
six vertices `{b₀, b₁, b₂, b₀ + δ, b₁ + δ, b₂ + δ}`. -/
theorem verticalPrismSet_eq_convexHull_six (b₀ b₁ b₂ δ : V) :
    verticalPrismSet b₀ b₁ b₂ δ = convexHull ℝ {b₀, b₁, b₂, b₀ + δ, b₁ + δ, b₂ + δ} := by
  apply Set.Subset.antisymm
  · refine Set.Subset.trans (verticalPrismSet_subset_union_three_convexHull b₀ b₁ b₂ δ) ?_
    refine Set.union_subset (Set.union_subset ?_ ?_) ?_ <;> refine convexHull_mono ?_ <;>
      rintro _ ⟨k, rfl⟩ <;> fin_cases k <;> simp
  · refine convexHull_min ?_ (convex_verticalPrismSet b₀ b₁ b₂ δ)
    simp only [Set.insert_subset_iff, Set.singleton_subset_iff, mem_verticalPrismSet_iff]
    refine ⟨⟨1, 0, 0, 0, zero_le_one, le_rfl, le_rfl, by norm_num, le_rfl, zero_le_one, by module⟩,
      ⟨0, 1, 0, 0, le_rfl, zero_le_one, le_rfl, by norm_num, le_rfl, zero_le_one, by module⟩,
      ⟨0, 0, 1, 0, le_rfl, le_rfl, zero_le_one, by norm_num, le_rfl, zero_le_one, by module⟩,
      ⟨1, 0, 0, 1, zero_le_one, le_rfl, le_rfl, by norm_num, zero_le_one, le_rfl, by module⟩,
      ⟨0, 1, 0, 1, le_rfl, zero_le_one, le_rfl, by norm_num, zero_le_one, le_rfl, by module⟩,
      ⟨0, 0, 1, 1, le_rfl, le_rfl, zero_le_one, by norm_num, zero_le_one, le_rfl, by module⟩⟩

/-- Exact equality of a translated triangular prism with the union of its three canonical
tetrahedra. -/
theorem verticalPrismSet_eq_union_three_convexHull (b₀ b₁ b₂ δ : V) :
    verticalPrismSet b₀ b₁ b₂ δ =
      convexHull ℝ (Set.range ![b₀, b₁, b₂, b₂ + δ]) ∪
      convexHull ℝ (Set.range ![b₀, b₁, b₁ + δ, b₂ + δ]) ∪
      convexHull ℝ (Set.range ![b₀, b₀ + δ, b₁ + δ, b₂ + δ]) := by
  refine Set.Subset.antisymm (verticalPrismSet_subset_union_three_convexHull b₀ b₁ b₂ δ) ?_
  rw [verticalPrismSet_eq_convexHull_six]
  refine Set.union_subset (Set.union_subset ?_ ?_) ?_ <;> refine convexHull_mono ?_ <;>
    rintro _ ⟨k, rfl⟩ <;> fin_cases k <;> simp

/-- Decidably verifies three tetrahedral subdivision trees covering the canonical three-tetrahedron
triangulation of the triangular prism `(b₀, b₁, b₂, δ)` over `ℤ × ℤ × ℤ` at denominator `d`. -/
@[expose] def checkPrismTrees {m : ℕ} (pred : Fin m → ℕ → ℤ × ℤ × ℤ → Bool) (d : ℕ)
    (b₀ b₁ b₂ δ : ℤ × ℤ × ℤ) (t₀ t₁ t₂ : TetTree m) : Bool :=
  checkTetTree pred d ![b₀, b₁, b₂, b₂ + δ] t₀ &&
  checkTetTree pred d ![b₀, b₁, b₁ + δ, b₂ + δ] t₁ &&
  checkTetTree pred d ![b₀, b₀ + δ, b₁ + δ, b₂ + δ] t₂

theorem checkPrismTrees_def {m : ℕ} (pred : Fin m → ℕ → ℤ × ℤ × ℤ → Bool) (d : ℕ)
    (b₀ b₁ b₂ δ : ℤ × ℤ × ℤ) (t₀ t₁ t₂ : TetTree m) :
    checkPrismTrees pred d b₀ b₁ b₂ δ t₀ t₁ t₂ =
      (checkTetTree pred d ![b₀, b₁, b₂, b₂ + δ] t₀ &&
        checkTetTree pred d ![b₀, b₁, b₁ + δ, b₂ + δ] t₁ &&
        checkTetTree pred d ![b₀, b₀ + δ, b₁ + δ, b₂ + δ] t₂) := rfl

@[grind =]
theorem checkPrismTrees_eq_true_iff {m : ℕ} (pred : Fin m → ℕ → ℤ × ℤ × ℤ → Bool) (d : ℕ)
    (b₀ b₁ b₂ δ : ℤ × ℤ × ℤ) (t₀ t₁ t₂ : TetTree m) :
    checkPrismTrees pred d b₀ b₁ b₂ δ t₀ t₁ t₂ = true ↔
      checkTetTree pred d ![b₀, b₁, b₂, b₂ + δ] t₀ = true ∧
        checkTetTree pred d ![b₀, b₁, b₁ + δ, b₂ + δ] t₁ = true ∧
        checkTetTree pred d ![b₀, b₀ + δ, b₁ + δ, b₂ + δ] t₂ = true := by
  simp [checkPrismTrees_def, Bool.and_assoc]

/-- **Soundness of triangular-prism 3-tree covering**: if `checkPrismTrees` accepts `(t₀, t₁, t₂)`
at denominator `d`, then the evaluated prism `verticalPrismSet` is contained in `⋃ idx, S idx`. -/
theorem verticalPrismSet_subset_iUnion_of_checkPrismTrees
    {e₀ e₁ e₂ : V} {m : ℕ} {S : Fin m → Set V} (hconv : ∀ idx, Convex ℝ (S idx))
    {pred : Fin m → ℕ → ℤ × ℤ × ℤ → Bool}
    (hpred : ∀ idx d p, 0 < d → pred idx d p = true →
      evalScaledPoint e₀ e₁ e₂ d p ∈ S idx)
    {d : ℕ} {b₀ b₁ b₂ δ : ℤ × ℤ × ℤ} {t₀ t₁ t₂ : TetTree m}
    (hcheck : checkPrismTrees pred d b₀ b₁ b₂ δ t₀ t₁ t₂ = true) :
    verticalPrismSet
      (evalScaledPoint e₀ e₁ e₂ d b₀)
      (evalScaledPoint e₀ e₁ e₂ d b₁)
      (evalScaledPoint e₀ e₁ e₂ d b₂)
      (evalScaledPoint e₀ e₁ e₂ d δ) ⊆ ⋃ idx, S idx := by
  rw [checkPrismTrees_eq_true_iff] at hcheck
  obtain ⟨ht0, ht1, ht2⟩ := hcheck
  have hc0 := convexHull_subset_iUnion_of_checkTetTree hconv hpred ht0
  have hc1 := convexHull_subset_iUnion_of_checkTetTree hconv hpred ht1
  have hc2 := convexHull_subset_iUnion_of_checkTetTree hconv hpred ht2
  have heq0 :
      (fun k ↦ evalScaledPoint e₀ e₁ e₂ d (![b₀, b₁, b₂, b₂ + δ] k)) =
        ![evalScaledPoint e₀ e₁ e₂ d b₀, evalScaledPoint e₀ e₁ e₂ d b₁,
          evalScaledPoint e₀ e₁ e₂ d b₂,
          evalScaledPoint e₀ e₁ e₂ d b₂ + evalScaledPoint e₀ e₁ e₂ d δ] := by
    ext k
    fin_cases k <;> simp [evalScaledPoint_add]
  have heq1 :
      (fun k ↦ evalScaledPoint e₀ e₁ e₂ d (![b₀, b₁, b₁ + δ, b₂ + δ] k)) =
        ![evalScaledPoint e₀ e₁ e₂ d b₀, evalScaledPoint e₀ e₁ e₂ d b₁,
          evalScaledPoint e₀ e₁ e₂ d b₁ + evalScaledPoint e₀ e₁ e₂ d δ,
          evalScaledPoint e₀ e₁ e₂ d b₂ + evalScaledPoint e₀ e₁ e₂ d δ] := by
    ext k
    fin_cases k <;> simp [evalScaledPoint_add]
  have heq2 :
      (fun k ↦ evalScaledPoint e₀ e₁ e₂ d (![b₀, b₀ + δ, b₁ + δ, b₂ + δ] k)) =
        ![evalScaledPoint e₀ e₁ e₂ d b₀,
          evalScaledPoint e₀ e₁ e₂ d b₀ + evalScaledPoint e₀ e₁ e₂ d δ,
          evalScaledPoint e₀ e₁ e₂ d b₁ + evalScaledPoint e₀ e₁ e₂ d δ,
          evalScaledPoint e₀ e₁ e₂ d b₂ + evalScaledPoint e₀ e₁ e₂ d δ] := by
    ext k
    fin_cases k <;> simp [evalScaledPoint_add]
  rw [heq0] at hc0
  rw [heq1] at hc1
  rw [heq2] at hc2
  exact Set.Subset.trans (verticalPrismSet_subset_union_three_convexHull _ _ _ _)
    (Set.union_subset (Set.union_subset hc0 hc1) hc2)

end PrismDecomposition

end PaperLib.Convex
