/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import PaperLib.Combinatorics.Network.BipartiteCoupling
public import Mathlib.Analysis.Convex.DoublyStochasticMatrix
public import TauCeti.Combinatorics.Network.Nonnegative

import Mathlib.Analysis.Convex.Birkhoff
import TauCeti.LinearAlgebra.Matrix.Permutation

/-!
# Balanced Weightings, Crossed Squares, and Flow Feasibility

Given a binary relation `R : P → Q → Prop` between finite types `P` and `Q`, a *balanced weighting*
with positive constants `a, b > 0` is a nonnegative matrix `w : P → Q → ℝ` supported on `R` whose
row sums equal `a` and column sums equal `b`. Double counting forces `a * |P| = b * |Q|`, so when
`P` and `Q` are nonempty any balanced weighting normalizes to constants `|Q|` and `|P|`.

By Birkhoff's theorem, a balanced weighting yields a permutation `σ : Equiv.Perm (P × Q)` in the
symmetric *crossed-square* relation `crossedSquare R`, and conversely fiber counts `fiberWeight σ`
recover a balanced weighting. Modeling the normalized problem on a four-layer flow network
(`WeightingVertex`, `WeightingArrow`, `weightingCap`) and applying max-flow/min-cut
(`TauCeti.NonnegFlow.exists_val_eq_coe_arrowSum`) characterizes `HasBalancedWeighting R` by the
Hall-type inequality `|Q| * |X| ≤ |P| * |leftImage R X|` for all `X : Finset P`, bridging to
`TauCeti.IsEdgeSupportedCoupling`.

## Main declarations

* `Relation.crossedSquare`, `Relation.leftImage` API (`_def`, `_iff`, `_symm`,
  `symmetric_crossedSquare`).
* `Relation.IsBalancedWeighting`, `Relation.HasBalancedWeighting` API (`card_mul_eq`, `smul`,
  `smul_div`, `flip`, `isBalancedWeighting_iff_isEdgeSupportedCoupling`, `congr`).
* `Matrix.exists_eq_sum_perm_pos_of_mem_doublyStochastic`,
  `Matrix.exists_perm_subset_of_mem_doublyStochastic`, `Relation.exists_perm_of_doublyStochastic`:
  strictly positive Birkhoff decomposition and permutation support extraction.
* `Relation.exists_perm_crossedSquare_of_isBalancedWeighting`, `Relation.fiberWeight` API,
  `Relation.isBalancedWeighting_fiberWeight`,
  `Relation.hasBalancedWeighting_iff_exists_perm_crossedSquare`:
  equivalence between balanced weightings and crossed-square permutations.
* `TauCeti.WeightingVertex`, `TauCeti.WeightingArrow`, `TauCeti.weightingCap`,
  `TauCeti.weightingCap_isBalancedWeighting_of_flow`,
  `TauCeti.weightingFlow_of_isBalancedWeighting`, `TauCeti.card_mul_le_arrowSum_weightingCap`,
  `Relation.hasBalancedWeighting_iff_forall_card_le`,
  `Relation.hasBalancedWeighting_iff_exists_isEdgeSupportedCoupling`,
  `Relation.exists_isEdgeSupportedCoupling_card_iff_forall_card_le`:
  four-layer flow network and Hall-type criterion.
* `Relation.exFailRel`, `Relation.exFailRel_rows_nonempty`, `Relation.exFailRel_cols_nonempty`,
  `Relation.exFailRel_crossedSquare_nonempty`, `Relation.not_hasBalancedWeighting_exFailRel`,
  `Relation.not_exists_perm_crossedSquare_exFailRel`, `Relation.exPassRel`, `Relation.exPassWeight`,
  `Relation.isBalancedWeighting_exPassRel`, `Relation.exists_perm_crossedSquare_exPassRel`:
  concrete negative and positive benchmark witnesses.

## References

* Peter M. Higgins, *Balanced weightings and permutation matchings applied to the monoid of
  order-preserving mappings*, arXiv:2610.01912 (2026) (source licensed under CC0 1.0).
-/

@[expose] public section

open Finset

/-! ### 1. Crossed square and neighborhoods -/

namespace Relation

section CrossedSquare

variable {P Q : Type*} (R : P → Q → Prop)

/-- The symmetric crossed-square relation on `P × Q` induced by `R : P → Q → Prop`: pairs
`(A, B)` and `(C, D)` are related when `R A D` and `R C B` both hold. -/
def crossedSquare (u v : P × Q) : Prop := R u.1 v.2 ∧ R v.1 u.2

/-- Definitional unfolding of `Relation.crossedSquare`. -/
theorem crossedSquare_def (u v : P × Q) : crossedSquare R u v = (R u.1 v.2 ∧ R v.1 u.2) := rfl

/-- Characterization of `Relation.crossedSquare`. -/
@[simp, grind =]
theorem crossedSquare_iff {R : P → Q → Prop} {u v : P × Q} :
    crossedSquare R u v ↔ R u.1 v.2 ∧ R v.1 u.2 := Iff.rfl

/-- Symmetry of `Relation.crossedSquare` on a given pair. -/
theorem crossedSquare_symm {R : P → Q → Prop} {u v : P × Q}
    (h : crossedSquare R u v) : crossedSquare R v u := ⟨h.2, h.1⟩

/-- The relation `Relation.crossedSquare R` is symmetric. -/
theorem symmetric_crossedSquare : Std.Symm (crossedSquare R) :=
  ⟨fun _ _ h ↦ crossedSquare_symm h⟩

/-- The image of a finite subset `X : Finset P` under `R : P → Q → Prop`, consisting of all
elements `y : Q` related to at least one `x ∈ X`. -/
noncomputable def leftImage [Fintype Q] (R : P → Q → Prop) (X : Finset P) : Finset Q := by
  classical exact X.biUnion fun a ↦ Finset.univ.filter (R a)

/-- Definitional finite-union formula for `Relation.leftImage`. -/
theorem leftImage_def [Fintype Q] [DecidableEq Q] (R : P → Q → Prop) [DecidableRel R]
    (X : Finset P) : leftImage R X = X.biUnion fun a ↦ Finset.univ.filter (R a) := by
  classical
  ext y; simp [leftImage]

/-- Membership characterization for `Relation.leftImage`. -/
@[simp, grind =]
theorem mem_leftImage_iff [Fintype Q] {R : P → Q → Prop} {X : Finset P} {y : Q} :
    y ∈ leftImage R X ↔ ∃ x ∈ X, R x y := by
  classical
  simp [leftImage]

end CrossedSquare

/-! ### 2. Balanced weightings -/

section BalancedWeighting

variable {P Q : Type*} [Fintype P] [Fintype Q]

/-- A real weight matrix `w : P → Q → ℝ` is a *balanced weighting* of `R : P → Q → Prop` with
positive row and column sums `a, b > 0` if `w` is pointwise nonnegative, vanishes off `R`, has
every row sum equal to `a`, and has every column sum equal to `b`. -/
def IsBalancedWeighting (R : P → Q → Prop) (a b : ℝ) (w : P → Q → ℝ) : Prop :=
  0 < a ∧ 0 < b ∧ (∀ i j, 0 ≤ w i j) ∧ (∀ i j, ¬ R i j → w i j = 0) ∧
    (∀ i, ∑ j, w i j = a) ∧ (∀ j, ∑ i, w i j = b)

/-- Definitional unfolding of `Relation.IsBalancedWeighting`. -/
theorem isBalancedWeighting_def (R : P → Q → Prop) (a b : ℝ) (w : P → Q → ℝ) :
    IsBalancedWeighting R a b w =
      (0 < a ∧ 0 < b ∧ (∀ i j, 0 ≤ w i j) ∧ (∀ i j, ¬ R i j → w i j = 0) ∧
        (∀ i, ∑ j, w i j = a) ∧ (∀ j, ∑ i, w i j = b)) := rfl

/-- Characterization of `Relation.IsBalancedWeighting`. -/
@[simp, grind =]
theorem isBalancedWeighting_iff {R : P → Q → Prop} {a b : ℝ} {w : P → Q → ℝ} :
    IsBalancedWeighting R a b w ↔
      0 < a ∧ 0 < b ∧ (∀ i j, 0 ≤ w i j) ∧ (∀ i j, ¬ R i j → w i j = 0) ∧
        (∀ i, ∑ j, w i j = a) ∧ (∀ j, ∑ i, w i j = b) := Iff.rfl

namespace IsBalancedWeighting

variable {R : P → Q → Prop} {a b : ℝ} {w : P → Q → ℝ}

/-- The left marginal constant `a` of a balanced weighting is strictly positive. -/
theorem pos_left (hw : IsBalancedWeighting R a b w) : 0 < a := hw.1

/-- The right marginal constant `b` of a balanced weighting is strictly positive. -/
theorem pos_right (hw : IsBalancedWeighting R a b w) : 0 < b := hw.2.1

/-- Every entry of a balanced weighting is nonnegative. -/
theorem nonneg (hw : IsBalancedWeighting R a b w) (i : P) (j : Q) : 0 ≤ w i j := hw.2.2.1 i j

/-- A balanced weighting vanishes on every pair outside `R`. -/
theorem eq_zero_of_not_rel (hw : IsBalancedWeighting R a b w) {i : P} {j : Q} (h : ¬ R i j) :
    w i j = 0 := hw.2.2.2.1 i j h

/-- Every row sum of a balanced weighting equals `a`. -/
theorem sum_row (hw : IsBalancedWeighting R a b w) (i : P) : ∑ j, w i j = a := hw.2.2.2.2.1 i

/-- Every column sum of a balanced weighting equals `b`. -/
theorem sum_col (hw : IsBalancedWeighting R a b w) (j : Q) : ∑ i, w i j = b := hw.2.2.2.2.2 j

/-- Double-counting mass balance for any balanced weighting: `a * |P| = b * |Q|`. -/
theorem card_mul_eq (hw : IsBalancedWeighting R a b w) :
    a * Fintype.card P = b * Fintype.card Q := by
  calc a * Fintype.card P = ∑ _i : P, a := by
        rw [Finset.sum_const, Finset.card_univ, nsmul_eq_mul, mul_comm]
    _ = ∑ i : P, ∑ j : Q, w i j := Finset.sum_congr rfl fun i _ ↦ (hw.sum_row i).symm
    _ = ∑ j : Q, ∑ i : P, w i j := Finset.sum_comm
    _ = b * Fintype.card Q := by
        simp_rw [hw.sum_col, Finset.sum_const, Finset.card_univ, nsmul_eq_mul, mul_comm]

/-- Scaling a balanced weighting by a positive factor `c` scales both marginal constants by `c`. -/
theorem smul (hw : IsBalancedWeighting R a b w) {c : ℝ} (hc : 0 < c) :
    IsBalancedWeighting R (c * a) (c * b) (fun i j ↦ c * w i j) :=
  ⟨mul_pos hc hw.pos_left, mul_pos hc hw.pos_right,
    fun i j ↦ mul_nonneg hc.le (hw.nonneg i j),
    fun i j h ↦ by dsimp only; rw [hw.eq_zero_of_not_rel h, mul_zero],
    fun i ↦ by rw [← Finset.mul_sum, hw.sum_row i],
    fun j ↦ by rw [← Finset.mul_sum, hw.sum_col j]⟩

/-- When `P` and `Q` are nonempty, normalizing a balanced weighting by `|Q| / a` produces a
balanced weighting with row sums `(Fintype.card Q : ℝ)` and column sums `(Fintype.card P : ℝ)`. -/
theorem smul_div [Nonempty P] [Nonempty Q] (hw : IsBalancedWeighting R a b w) :
    IsBalancedWeighting R (Fintype.card Q : ℝ) (Fintype.card P : ℝ)
      (fun i j ↦ (Fintype.card Q : ℝ) / a * w i j) := by
  have hq : (0 : ℝ) < Fintype.card Q := Nat.cast_pos.mpr Fintype.card_pos
  have ha : a ≠ 0 := hw.pos_left.ne'
  have hscaled := hw.smul (div_pos hq hw.pos_left)
  have hright : (Fintype.card Q : ℝ) / a * b = Fintype.card P := by
    calc (Fintype.card Q : ℝ) / a * b = (b * Fintype.card Q) / a := by ring
      _ = (a * Fintype.card P) / a := by rw [hw.card_mul_eq]
      _ = Fintype.card P := by field_simp [ha]
  rwa [div_mul_cancel₀ _ ha, hright] at hscaled

/-- Transposing a balanced weighting swaps the marginal constants and flips the relation. -/
theorem flip (hw : IsBalancedWeighting R a b w) :
    IsBalancedWeighting (_root_.flip R) b a (_root_.flip w) :=
  ⟨hw.pos_right, hw.pos_left, fun _ _ ↦ hw.nonneg _ _,
    fun _ _ h ↦ hw.eq_zero_of_not_rel h, hw.sum_col, hw.sum_row⟩

/-- Transporting a balanced weighting along equivalences of the two sides preserving `R`. -/
theorem congr {P' Q' : Type*} [Fintype P'] [Fintype Q'] (hw : IsBalancedWeighting R a b w)
    (e₁ : P ≃ P') (e₂ : Q ≃ Q') {R' : P' → Q' → Prop}
    (hR : ∀ i j, R i j ↔ R' (e₁ i) (e₂ j)) :
    IsBalancedWeighting R' a b (fun i' j' ↦ w (e₁.symm i') (e₂.symm j')) := by
  refine ⟨hw.pos_left, hw.pos_right, fun i' j' ↦ hw.nonneg _ _, fun i' j' h ↦ ?_,
    fun i' ↦ ?_, fun j' ↦ ?_⟩
  · exact hw.eq_zero_of_not_rel fun hr ↦ h (by simpa using (hR (e₁.symm i') (e₂.symm j')).1 hr)
  · simpa [Equiv.sum_comp e₂.symm (fun j ↦ w (e₁.symm i') j)] using hw.sum_row (e₁.symm i')
  · simpa [Equiv.sum_comp e₁.symm (fun i ↦ w i (e₂.symm j'))] using hw.sum_col (e₂.symm j')

end IsBalancedWeighting

/-- Transposing a weighting preserves `Relation.IsBalancedWeighting` in both directions. -/
theorem isBalancedWeighting_flip_iff (R : P → Q → Prop) (a b : ℝ) (w : P → Q → ℝ) :
    IsBalancedWeighting (_root_.flip R) b a (_root_.flip w) ↔ IsBalancedWeighting R a b w :=
  ⟨fun h ↦ IsBalancedWeighting.flip h, fun h ↦ IsBalancedWeighting.flip h⟩

/-- A balanced weighting is precisely a positive-constant edge-supported coupling in the sense of
`TauCeti.IsEdgeSupportedCoupling`. -/
theorem isBalancedWeighting_iff_isEdgeSupportedCoupling (R : P → Q → Prop) (a b : ℝ)
    (w : P → Q → ℝ) :
    IsBalancedWeighting R a b w ↔
      0 < a ∧ 0 < b ∧ TauCeti.IsEdgeSupportedCoupling R (fun _ ↦ a) (fun _ ↦ b) w := by
  simp only [isBalancedWeighting_iff, TauCeti.isEdgeSupportedCoupling_iff]

/-- A relation `R : P → Q → Prop` *has a balanced weighting* if there exist positive constants
`a, b > 0` and a matrix `w : P → Q → ℝ` satisfying `Relation.IsBalancedWeighting R a b w`. -/
def HasBalancedWeighting (R : P → Q → Prop) : Prop := ∃ a b w, IsBalancedWeighting R a b w

/-- Definitional unfolding of `Relation.HasBalancedWeighting`. -/
theorem hasBalancedWeighting_def (R : P → Q → Prop) :
    HasBalancedWeighting R = ∃ a b w, IsBalancedWeighting R a b w := rfl

/-- Characterization of `Relation.HasBalancedWeighting`. -/
@[simp, grind =]
theorem hasBalancedWeighting_iff {R : P → Q → Prop} :
    HasBalancedWeighting R ↔ ∃ a b w, IsBalancedWeighting R a b w := Iff.rfl

/-- Flipping a relation preserves `Relation.HasBalancedWeighting`. -/
theorem hasBalancedWeighting_flip_iff (R : P → Q → Prop) :
    HasBalancedWeighting (_root_.flip R) ↔ HasBalancedWeighting R :=
  ⟨fun ⟨b, a, w, hw⟩ ↦ ⟨a, b, _root_.flip w, IsBalancedWeighting.flip hw⟩,
    fun ⟨a, b, w, hw⟩ ↦ ⟨b, a, _root_.flip w, IsBalancedWeighting.flip hw⟩⟩

/-- `Relation.HasBalancedWeighting` is invariant under bijective relabeling of both sides. -/
theorem hasBalancedWeighting_congr {P' Q' : Type*} [Fintype P'] [Fintype Q']
    {R : P → Q → Prop} {R' : P' → Q' → Prop} (e₁ : P ≃ P') (e₂ : Q ≃ Q')
    (hR : ∀ i j, R i j ↔ R' (e₁ i) (e₂ j)) :
    HasBalancedWeighting R ↔ HasBalancedWeighting R' :=
  ⟨fun ⟨a, b, w, hw⟩ ↦ ⟨a, b, _, hw.congr e₁ e₂ hR⟩,
    fun ⟨a, b, w, hw⟩ ↦ ⟨a, b, _, hw.congr e₁.symm e₂.symm fun i' j' ↦ by
      simpa using (hR (e₁.symm i') (e₂.symm j')).symm⟩⟩

/-- When `P` and `Q` are nonempty, existence of a balanced weighting implies existence of one with
canonical marginal constants `|Q|` and `|P|`. -/
theorem HasBalancedWeighting.exists_isBalancedWeighting_card [Nonempty P] [Nonempty Q]
    {R : P → Q → Prop} (hR : HasBalancedWeighting R) :
    ∃ w : P → Q → ℝ, IsBalancedWeighting R (Fintype.card Q : ℝ) (Fintype.card P : ℝ) w :=
  let ⟨_, _, _, hw⟩ := hR; ⟨_, hw.smul_div⟩

end BalancedWeighting

end Relation

/-! ### 3. Birkhoff positive convex combination and support -/

namespace Matrix

/-- **Strictly positive Birkhoff decomposition.** Every doubly stochastic matrix over a linearly
ordered field is a finite convex combination of permutation matrices with strictly positive
weights. -/
theorem exists_eq_sum_perm_pos_of_mem_doublyStochastic {R n : Type*} [Fintype n] [DecidableEq n]
    [Field R] [LinearOrder R] [IsStrictOrderedRing R] {M : Matrix n n R}
    (hM : M ∈ doublyStochastic R n) :
    ∃ (s : Finset (Equiv.Perm n)) (w : Equiv.Perm n → R),
      (∀ σ ∈ s, 0 < w σ) ∧ ∑ σ ∈ s, w σ = 1 ∧ ∑ σ ∈ s, w σ • σ.permMatrix R = M := by
  classical
  obtain ⟨w, hw0, hw1, hwM⟩ := exists_eq_sum_perm_of_mem_doublyStochastic hM
  let s : Finset (Equiv.Perm n) := Finset.univ.filter fun σ ↦ w σ ≠ 0
  have hzero : ∀ σ : Equiv.Perm n, σ ∉ s → w σ = 0 := fun σ hσ ↦
    by_contra fun hne ↦ hσ (Finset.mem_filter.mpr ⟨Finset.mem_univ σ, hne⟩)
  refine ⟨s, w, fun σ hσ ↦ lt_of_le_of_ne (hw0 σ) (Finset.mem_filter.mp hσ).2.symm,
    (Finset.sum_subset (Finset.filter_subset _ _) fun σ _ hσ ↦ hzero σ hσ).trans hw1,
    (Finset.sum_subset (Finset.filter_subset _ _) fun σ _ hσ ↦ by simp [hzero σ hσ]).trans hwM⟩

/-- **Doubly stochastic support permutation.** Every doubly stochastic matrix whose nonzero entries
are supported on a relation `N : V → V → Prop` dominates at least one permutation supported on
`N`. -/
theorem exists_perm_subset_of_mem_doublyStochastic {V R : Type*} [Fintype V] [DecidableEq V]
    [Field R] [LinearOrder R] [IsStrictOrderedRing R] {N : V → V → Prop}
    {M : Matrix V V R} (hM : M ∈ doublyStochastic R V) (hN : ∀ u v, M u v ≠ 0 → N u v) :
    ∃ σ : Equiv.Perm V, ∀ u, N u (σ u) := by
  obtain ⟨s, w, hwpos, hwsum, hwM⟩ := exists_eq_sum_perm_pos_of_mem_doublyStochastic hM
  obtain ⟨σ, hσ⟩ : s.Nonempty := by_contra fun hne ↦ by
    rw [Finset.not_nonempty_iff_eq_empty.mp hne, Finset.sum_empty] at hwsum
    exact zero_ne_one hwsum
  refine ⟨σ, fun u ↦ hN u (σ u) (ne_of_gt ?_)⟩
  calc 0 < w σ := hwpos σ hσ
    _ ≤ (∑ τ ∈ s, w τ • τ.permMatrix R) u (σ u) :=
        weight_le_sum_permMatrix s w (fun τ hτ ↦ (hwpos τ hτ).le) hσ u
    _ = M u (σ u) := by rw [hwM]

end Matrix

namespace Relation

/-- A nonnegative real kernel `M : V → V → ℝ` with all row and column sums equal to `1` and
support contained in `N : V → V → Prop` admits a permutation `σ : Equiv.Perm V` supported on `N`,
without requiring `DecidableEq V`. -/
theorem exists_perm_of_doublyStochastic {V : Type*} [Fintype V] {N : V → V → Prop}
    {M : V → V → ℝ} (h0 : ∀ u v, 0 ≤ M u v) (hr : ∀ u, ∑ v, M u v = 1)
    (hc : ∀ v, ∑ u, M u v = 1) (hN : ∀ u v, M u v ≠ 0 → N u v) :
    ∃ σ : Equiv.Perm V, ∀ u, N u (σ u) := by
  classical
  exact Matrix.exists_perm_subset_of_mem_doublyStochastic
    (mem_doublyStochastic_iff_sum.mpr ⟨h0, hr, hc⟩) hN

/-! ### 4. Crossed-square matching equivalence -/

section CrossedSquareEquiv

variable {P Q : Type*} [Fintype P] [Fintype Q]

/-- Every balanced weighting of `R : P → Q → Prop` induces a permutation `σ : Equiv.Perm (P × Q)`
supported on `Relation.crossedSquare R`. -/
theorem exists_perm_crossedSquare_of_isBalancedWeighting {R : P → Q → Prop} {a b : ℝ}
    {w : P → Q → ℝ} (hw : IsBalancedWeighting R a b w) :
    ∃ σ : Equiv.Perm (P × Q), ∀ u, crossedSquare R u (σ u) := by
  let M : P × Q → P × Q → ℝ := fun u v ↦ w u.1 v.2 * w v.1 u.2 / (a * b)
  have hab : 0 < a * b := mul_pos hw.pos_left hw.pos_right
  refine exists_perm_of_doublyStochastic (M := M) (fun u v ↦ ?_) (fun u ↦ ?_) (fun v ↦ ?_)
    fun u v hne ↦ ?_
  · exact div_nonneg (mul_nonneg (hw.nonneg u.1 v.2) (hw.nonneg v.1 u.2)) hab.le
  · calc ∑ v : P × Q, M u v
        = (∑ C : P, ∑ D : Q, w u.1 D * w C u.2) / (a * b) := by
            dsimp only [M]; rw [Fintype.sum_prod_type]; simp_rw [← Finset.sum_div]
      _ = ((∑ C : P, w C u.2) * (∑ D : Q, w u.1 D)) / (a * b) := by
            congr 1; rw [Finset.sum_mul]
            exact Finset.sum_congr rfl fun C _ ↦ by rw [← Finset.sum_mul, mul_comm]
      _ = 1 := by
            rw [hw.sum_col u.2, hw.sum_row u.1]; field_simp [hw.pos_left.ne', hw.pos_right.ne']
  · calc ∑ u : P × Q, M u v
        = (∑ A : P, ∑ B : Q, w A v.2 * w v.1 B) / (a * b) := by
            dsimp only [M]; rw [Fintype.sum_prod_type]; simp_rw [← Finset.sum_div]
      _ = ((∑ A : P, w A v.2) * (∑ B : Q, w v.1 B)) / (a * b) := by
            congr 1; rw [Finset.sum_mul]
            exact Finset.sum_congr rfl fun A _ ↦ by rw [← Finset.mul_sum]
      _ = 1 := by
            rw [hw.sum_col v.2, hw.sum_row v.1]; field_simp [hw.pos_left.ne', hw.pos_right.ne']
  · refine ⟨?_, ?_⟩ <;> by_contra hnot
    · exact hne (by simp [M, hw.eq_zero_of_not_rel hnot])
    · exact hne (by simp [M, hw.eq_zero_of_not_rel hnot])

end CrossedSquareEquiv

section FiberWeight

variable {P Q : Type*} [Fintype Q]

/-- The fiber weight of `f : P × Q → P × Q` at `(A, D)`: the number of `B : Q` whose image
`f (A, B)` has second coordinate `D`. -/
noncomputable def fiberWeight (f : P × Q → P × Q) (A : P) (D : Q) : ℝ := by
  classical exact (((Finset.univ : Finset Q).filter fun B ↦ (f (A, B)).2 = D).card : ℝ)

/-- Definitional cardinality formula for `Relation.fiberWeight`. -/
theorem fiberWeight_def [DecidableEq Q] (f : P × Q → P × Q) (A : P) (D : Q) :
    fiberWeight f A D =
      (((Finset.univ : Finset Q).filter fun B ↦ (f (A, B)).2 = D).card : ℝ) := by
  classical
  dsimp only [fiberWeight]; congr 2; ext B; simp

/-- Every entry of `Relation.fiberWeight` is nonnegative. -/
theorem fiberWeight_nonneg (f : P × Q → P × Q) (A : P) (D : Q) : 0 ≤ fiberWeight f A D :=
  Nat.cast_nonneg _

/-- If `f` maps every pair into a `Relation.crossedSquare R`-neighbor, then `Relation.fiberWeight f`
vanishes off `R`. -/
theorem fiberWeight_eq_zero_of_not_rel {R : P → Q → Prop} {f : P × Q → P × Q}
    (hf : ∀ u, crossedSquare R u (f u)) {A : P} {D : Q} (h : ¬ R A D) :
    fiberWeight f A D = 0 := by
  classical
  have hempty : ((Finset.univ : Finset Q).filter fun B ↦ (f (A, B)).2 = D) = ∅ := by
    rw [Finset.filter_eq_empty_iff]; intro B _ hBD; exact h (hBD ▸ (hf (A, B)).1)
  rw [fiberWeight_def, hempty]; simp

/-- For any map `f : P × Q → P × Q`, every row sum of `Relation.fiberWeight f` equals `|Q|`. -/
theorem sum_fiberWeight_row (f : P × Q → P × Q) (A : P) :
    ∑ D : Q, fiberWeight f A D = (Fintype.card Q : ℝ) := by
  classical
  have hnat : ∑ D : Q, ((Finset.univ : Finset Q).filter fun B ↦ (f (A, B)).2 = D).card =
      Fintype.card Q := by simp_rw [Finset.card_filter]; rw [Finset.sum_comm]; simp
  rw [← hnat, Nat.cast_sum]; exact Finset.sum_congr rfl fun D _ ↦ fiberWeight_def f A D

end FiberWeight

section CrossedSquareBijection

variable {P Q : Type*} [Fintype P] [Fintype Q]

/-- For any bijective map `f : P × Q → P × Q`, every column sum of `Relation.fiberWeight f` equals
`|P|`. -/
theorem sum_fiberWeight_col {f : P × Q → P × Q} (hf : Function.Bijective f) (D : Q) :
    ∑ A : P, fiberWeight f A D = (Fintype.card P : ℝ) := by
  classical
  have hnat : ∑ A : P, ((Finset.univ : Finset Q).filter fun B ↦ (f (A, B)).2 = D).card =
      Fintype.card P := by
    simp_rw [Finset.card_filter]
    rw [← Fintype.sum_prod_type (fun u : P × Q ↦ if (f u).2 = D then (1 : ℕ) else 0),
      Fintype.sum_bijective f hf _ (fun v : P × Q ↦ if v.2 = D then 1 else 0) (fun _ ↦ rfl),
      Fintype.sum_prod_type (fun v : P × Q ↦ if v.2 = D then 1 else 0)]
    simp
  rw [← hnat, Nat.cast_sum]; exact Finset.sum_congr rfl fun A _ ↦ fiberWeight_def f A D

/-- On nonempty finite types `P` and `Q`, the fiber weights of any bijection `f : P × Q → P × Q`
supported in `Relation.crossedSquare R` form a balanced weighting of `R` with constants `|Q|` and
`|P|`. -/
theorem isBalancedWeighting_fiberWeight [Nonempty P] [Nonempty Q] {R : P → Q → Prop}
    {f : P × Q → P × Q} (hf_bij : Function.Bijective f) (hf_rel : ∀ u, crossedSquare R u (f u)) :
    IsBalancedWeighting R (Fintype.card Q : ℝ) (Fintype.card P : ℝ) (fiberWeight f) :=
  ⟨Nat.cast_pos.mpr Fintype.card_pos, Nat.cast_pos.mpr Fintype.card_pos,
    fiberWeight_nonneg f, fun _ _ h ↦ fiberWeight_eq_zero_of_not_rel hf_rel h,
    sum_fiberWeight_row f, sum_fiberWeight_col hf_bij⟩

/-- On nonempty finite types `P` and `Q`, a relation `R : P → Q → Prop` admits a balanced
weighting if and only if `Relation.crossedSquare R` admits a perfect permutation matching
`σ : Equiv.Perm (P × Q)`. -/
theorem hasBalancedWeighting_iff_exists_perm_crossedSquare [Nonempty P] [Nonempty Q]
    (R : P → Q → Prop) :
    HasBalancedWeighting R ↔ ∃ σ : Equiv.Perm (P × Q), ∀ u, crossedSquare R u (σ u) :=
  ⟨fun ⟨_, _, _, hw⟩ ↦ exists_perm_crossedSquare_of_isBalancedWeighting hw,
    fun ⟨σ, hσ⟩ ↦ ⟨_, _, _, isBalancedWeighting_fiberWeight σ.bijective hσ⟩⟩

end CrossedSquareBijection

end Relation

/-! ### 5. Four-layer flow network and Hall-type numerical criterion -/

namespace TauCeti

universe u v

/-- The vertex type of the four-layer flow network associated with a relation `R : P → Q → Prop`:
`source`, left layer `left a` (`a : P`), right layer `right d` (`d : Q`), and `sink`. -/
inductive WeightingVertex (P : Type u) (Q : Type v) : Type (max u v)
  | source : WeightingVertex P Q
  | left (a : P) : WeightingVertex P Q
  | right (d : Q) : WeightingVertex P Q
  | sink : WeightingVertex P Q
  deriving DecidableEq

namespace WeightingVertex

/-- Canonical equivalence between `WeightingVertex P Q` and `Option P ⊕ Option Q`. -/
def equivOptionSum (P : Type u) (Q : Type v) : WeightingVertex P Q ≃ Option P ⊕ Option Q where
  toFun | .source => Sum.inl none | .left a => Sum.inl (some a)
        | .right d => Sum.inr (some d) | .sink => Sum.inr none
  invFun | Sum.inl none => .source | Sum.inl (some a) => .left a
         | Sum.inr (some d) => .right d | Sum.inr none => .sink
  left_inv x := by cases x <;> rfl
  right_inv x := by rcases x with (_ | _) | (_ | _) <;> rfl

instance instFintype {P : Type u} {Q : Type v} [Fintype P] [Fintype Q] :
    Fintype (WeightingVertex P Q) :=
  Fintype.ofEquiv (Option P ⊕ Option Q) (equivOptionSum P Q).symm

end WeightingVertex

/-- The directed arrow family of the four-layer network for `R : P → Q → Prop`:
`source → left a`, `left a → right d` (inhabited precisely when `R a d`), and `right d → sink`. -/
inductive WeightingArrow {P : Type u} {Q : Type v} (R : P → Q → Prop) :
    WeightingVertex P Q → WeightingVertex P Q → Type (max u v)
  | sourceLeft (a : P) : WeightingArrow R .source (.left a)
  | leftRight {a : P} {d : Q} (h : R a d) : WeightingArrow R (.left a) (.right d)
  | rightSink (d : Q) : WeightingArrow R (.right d) .sink

namespace WeightingArrow

noncomputable instance instFintype {P : Type u} {Q : Type v} (R : P → Q → Prop)
    (x y : WeightingVertex P Q) : Fintype (WeightingArrow R x y) := by
  classical
  cases x with
  | source =>
    cases y with
    | left a =>
      exact Fintype.ofEquiv PUnit.{1}
        ⟨fun _ ↦ .sourceLeft a, fun _ ↦ .unit, fun ⟨⟩ ↦ rfl, fun e ↦ by cases e; rfl⟩
    | _ => exact ⟨∅, fun e ↦ by cases e⟩
  | left a =>
    cases y with
    | right d =>
      exact if h : R a d then ⟨{.leftRight h}, fun e ↦ by cases e; simp⟩
        else ⟨∅, fun e ↦ by cases e with | leftRight h' => exact absurd h' h⟩
    | _ => exact ⟨∅, fun e ↦ by cases e⟩
  | right d =>
    cases y with
    | sink =>
      exact Fintype.ofEquiv PUnit.{1}
        ⟨fun _ ↦ .rightSink d, fun _ ↦ .unit, fun ⟨⟩ ↦ rfl, fun e ↦ by cases e; rfl⟩
    | _ => exact ⟨∅, fun e ↦ by cases e⟩
  | sink => exact ⟨∅, fun e ↦ by cases e⟩

end WeightingArrow

section WeightingArrowSums

variable {P : Type u} {Q : Type v}

private instance instSubsingletonWeightingArrow {R : P → Q → Prop}
    (x y : WeightingVertex P Q) : Subsingleton (WeightingArrow R x y) :=
  ⟨fun e₁ e₂ ↦ by cases e₁ <;> cases e₂ <;> rfl⟩

private instance instIsEmptyToSource {R : P → Q → Prop} (x : WeightingVertex P Q) :
    IsEmpty (WeightingArrow R x .source) := ⟨fun e ↦ by cases e⟩

private instance instIsEmptyFromSink {R : P → Q → Prop} (y : WeightingVertex P Q) :
    IsEmpty (WeightingArrow R .sink y) := ⟨fun e ↦ by cases e⟩

private instance instIsEmptySourceRight {R : P → Q → Prop} (d : Q) :
    IsEmpty (WeightingArrow R .source (.right d)) := ⟨fun e ↦ by cases e⟩

private instance instIsEmptySourceSink {R : P → Q → Prop} :
    IsEmpty (WeightingArrow R (.source : WeightingVertex P Q) .sink) := ⟨fun e ↦ by cases e⟩

private instance instIsEmptyLeftLeft {R : P → Q → Prop} (a₁ a₂ : P) :
    IsEmpty (WeightingArrow R (.left a₁) (.left a₂)) := ⟨fun e ↦ by cases e⟩

private instance instIsEmptyLeftSink {R : P → Q → Prop} (a : P) :
    IsEmpty (WeightingArrow R (.left a) .sink) := ⟨fun e ↦ by cases e⟩

private instance instIsEmptyRightLeft {R : P → Q → Prop} (d : Q) (a : P) :
    IsEmpty (WeightingArrow R (.right d) (.left a)) := ⟨fun e ↦ by cases e⟩

private instance instIsEmptyRightRight {R : P → Q → Prop} (d₁ d₂ : Q) :
    IsEmpty (WeightingArrow R (.right d₁) (.right d₂)) := ⟨fun e ↦ by cases e⟩

private lemma sum_weightingArrow_sourceLeft {R : P → Q → Prop} {M : Type*} [AddCommMonoid M]
    {a : P} (g : WeightingArrow R .source (.left a) → M) : (∑ e, g e) = g (.sourceLeft a) :=
  Fintype.sum_subsingleton g (.sourceLeft a)

private lemma sum_weightingArrow_leftRight {R : P → Q → Prop} {M : Type*} [AddCommMonoid M]
    {a : P} {d : Q} [Decidable (R a d)] (g : WeightingArrow R (.left a) (.right d) → M) :
    (∑ e, g e) = if h : R a d then g (.leftRight h) else 0 := by
  by_cases h : R a d
  · rw [dite_eq_left h]; exact Fintype.sum_subsingleton g (.leftRight h)
  · rw [dite_eq_right h]
    have hempty : IsEmpty (WeightingArrow R (.left a) (.right d)) :=
      ⟨fun e ↦ by cases e with | leftRight h' => exact h h'⟩
    exact Fintype.sum_empty _

private lemma sum_weightingArrow_rightSink {R : P → Q → Prop} {M : Type*} [AddCommMonoid M]
    {d : Q} (g : WeightingArrow R (.right d) .sink → M) : (∑ e, g e) = g (.rightSink d) :=
  Fintype.sum_subsingleton g (.rightSink d)

end WeightingArrowSums

section WeightingNetwork

variable {P : Type u} {Q : Type v} [Fintype P] [Fintype Q]

/-- Capacities on the four-layer network for `R : P → Q → Prop`: `|Q|` on `source → left a`,
`|P| * |Q|` on `left a → right d`, and `|P|` on `right d → sink`. -/
def weightingCap (R : P → Q → Prop) : Assignment (WeightingArrow R) (Nonneg ℝ)
  | _, _, .sourceLeft _ => ⟨(Fintype.card Q : ℝ), Nat.cast_nonneg _⟩
  | _, _, .leftRight _ => ⟨(Fintype.card P : ℝ) * (Fintype.card Q : ℝ), by positivity⟩
  | _, _, .rightSink _ => ⟨(Fintype.card P : ℝ), Nat.cast_nonneg _⟩

/-- Capacity of a `source → left a` arc in `TauCeti.weightingCap`. -/
@[simp] theorem weightingCap_sourceLeft (R : P → Q → Prop) (a : P) :
    (weightingCap R (.sourceLeft a) : ℝ) = Fintype.card Q := rfl

/-- Capacity of a `left a → right d` arc in `TauCeti.weightingCap`. -/
@[simp] theorem weightingCap_leftRight {R : P → Q → Prop} {a : P} {d : Q} (h : R a d) :
    (weightingCap R (.leftRight h) : ℝ) = (Fintype.card P : ℝ) * (Fintype.card Q : ℝ) := rfl

/-- Capacity of a `right d → sink` arc in `TauCeti.weightingCap`. -/
@[simp] theorem weightingCap_rightSink (R : P → Q → Prop) (d : Q) :
    (weightingCap R (.rightSink d) : ℝ) = Fintype.card P := rfl

private lemma sum_weightingVertex {M : Type*} [AddCommMonoid M]
    (φ : WeightingVertex P Q → M) :
    (∑ w : WeightingVertex P Q, φ w) =
      φ .source + (∑ a : P, φ (.left a)) + (∑ d : Q, φ (.right d)) + φ .sink := by
  rw [← Equiv.sum_comp (WeightingVertex.equivOptionSum P Q).symm, Fintype.sum_sum_type,
    Fintype.sum_option, Fintype.sum_option]
  simp only [WeightingVertex.equivOptionSum, Equiv.coe_fn_symm_mk]; abel

private lemma excess_source {R : P → Q → Prop} (g : Assignment (WeightingArrow R) ℝ) :
    excessAt g .source = -∑ a : P, g (.sourceLeft a) := by
  rw [excessAt_def, sum_weightingVertex, sum_weightingVertex]; simp [sum_weightingArrow_sourceLeft]

private lemma excess_left {R : P → Q → Prop} (g : Assignment (WeightingArrow R) ℝ) (a : P) :
    excessAt g (.left a) = g (.sourceLeft a) -
      ∑ d : Q, @dite ℝ (R a d) (Classical.propDecidable _)
        (fun h ↦ g (.leftRight h)) (fun _ ↦ 0) := by
  classical
  rw [excessAt_def, sum_weightingVertex, sum_weightingVertex]
  simp [sum_weightingArrow_sourceLeft, sum_weightingArrow_leftRight]

private lemma excess_right {R : P → Q → Prop} (g : Assignment (WeightingArrow R) ℝ) (d : Q) :
    excessAt g (.right d) = (∑ a : P, @dite ℝ (R a d) (Classical.propDecidable _)
      (fun h ↦ g (.leftRight h)) (fun _ ↦ 0)) - g (.rightSink d) := by
  classical
  rw [excessAt_def, sum_weightingVertex, sum_weightingVertex]
  simp [sum_weightingArrow_rightSink, sum_weightingArrow_leftRight]

private lemma excess_sink {R : P → Q → Prop} (g : Assignment (WeightingArrow R) ℝ) :
    excessAt g .sink = ∑ d : Q, g (.rightSink d) := by
  rw [excessAt_def, sum_weightingVertex, sum_weightingVertex]; simp [sum_weightingArrow_rightSink]

/-- A flow of full value `|P| * |Q|` on the four-layer network for `R` induces a balanced
weighting of `R` with constants `|Q|` and `|P|`. -/
theorem weightingCap_isBalancedWeighting_of_flow [Nonempty P] [Nonempty Q]
    {R : P → Q → Prop} (f : NonnegFlow (weightingCap R) .source .sink)
    (hf : f.val = (Fintype.card P : ℝ) * (Fintype.card Q : ℝ)) :
    ∃ w : P → Q → ℝ,
      Relation.IsBalancedWeighting R (Fintype.card Q : ℝ) (Fintype.card P : ℝ) w := by
  classical
  have hval_sink : ∑ d : Q, f.toFun (.rightSink d) = ∑ _d : Q, (Fintype.card P : ℝ) := by
    rw [← excess_sink f.toFun, ← BoundedFlow.val_def, hf]
    simp [Finset.sum_const, nsmul_eq_mul, mul_comm]
  have hsat_sink : ∀ d : Q, f.toFun (.rightSink d) = (Fintype.card P : ℝ) := fun d ↦
    (Finset.sum_eq_sum_iff_of_le fun d' _ ↦
      by simpa using f.le_upper (.rightSink d')).mp hval_sink d (mem_univ d)
  have hval_src : ∑ a : P, f.toFun (.sourceLeft a) = ∑ _a : P, (Fintype.card Q : ℝ) := by
    have hsrc := f.excessAt_source
    rw [excess_source, hf, neg_inj] at hsrc; rw [hsrc]; simp [Finset.sum_const, nsmul_eq_mul]
  have hsat_src : ∀ a : P, f.toFun (.sourceLeft a) = (Fintype.card Q : ℝ) := fun a ↦
    (Finset.sum_eq_sum_iff_of_le fun a' _ ↦
      by simpa using f.le_upper (.sourceLeft a')).mp hval_src a (mem_univ a)
  let w : P → Q → ℝ := fun a d ↦ if h : R a d then f.toFun (.leftRight h) else 0
  refine ⟨w, Nat.cast_pos.mpr Fintype.card_pos, Nat.cast_pos.mpr Fintype.card_pos,
    fun a d ↦ by dsimp only [w]; split_ifs with h <;> [exact f.nonneg (.leftRight h); exact le_rfl],
    fun _ _ h ↦ dite_eq_right h, fun a ↦ ?_, fun d ↦ ?_⟩
  · have hex := f.conserve (.left a) (by intro h; cases h) (by intro h; cases h)
    rw [excess_left, hsat_src a] at hex; exact (sub_eq_zero.mp hex).symm
  · have hex := f.conserve (.right d) (by intro h; cases h) (by intro h; cases h)
    rw [excess_right, hsat_sink d] at hex; exact sub_eq_zero.mp hex

/-- Every balanced weighting of `R` lifts to a saturating flow of value `|P| * |Q|` on the
four-layer network. -/
theorem weightingFlow_of_isBalancedWeighting [Nonempty P] [Nonempty Q]
    {R : P → Q → Prop} {a b : ℝ} {w : P → Q → ℝ}
    (hw : Relation.IsBalancedWeighting R a b w) :
    ∃ f : NonnegFlow (weightingCap R) .source .sink,
      f.val = (Fintype.card P : ℝ) * (Fintype.card Q : ℝ) := by
  classical
  have hwn := hw.smul_div
  let wn := fun i j ↦ (Fintype.card Q : ℝ) / a * w i j
  let g : Assignment (WeightingArrow R) ℝ
    | _, _, .sourceLeft _ => (Fintype.card Q : ℝ)
    | _, _, .leftRight (a := i) (d := j) _ => wn i j
    | _, _, .rightSink _ => (Fintype.card P : ℝ)
  have hmem : g ∈ Set.Icc 0 ((weightingCap R).map Nonneg.val) := by
    refine ⟨fun _ _ e ↦ ?_, fun x y e ↦ ?_⟩
    · cases e <;> [exact Nat.cast_nonneg _; exact hwn.nonneg _ _; exact Nat.cast_nonneg _]
    · rw [Assignment.map_apply]
      match x, y, e with
      | _, _, .sourceLeft _ => simp [g]
      | _, _, .leftRight (a := i) (d := j) _ =>
        have hle_q : wn i j ≤ (Fintype.card Q : ℝ) :=
          (Finset.single_le_sum (fun d _ ↦ hwn.nonneg i d) (mem_univ j)).trans_eq (hwn.sum_row i)
        have hp1 : (1 : ℝ) ≤ Fintype.card P := by exact_mod_cast Fintype.card_pos (α := P)
        have hq0 : (0 : ℝ) ≤ Fintype.card Q := Nat.cast_nonneg _
        simpa [g] using hle_q.trans (by nlinarith)
      | _, _, .rightSink _ => simp [g]
  have hterm : ∀ i j, @dite ℝ (R i j) (Classical.propDecidable _)
      (fun h ↦ g (.leftRight h)) (fun _ ↦ 0) = wn i j := fun i j ↦ by
    by_cases hr : R i j
    · rw [dite_eq_left hr]
    · rw [dite_eq_right hr]; exact (hwn.eq_zero_of_not_rel hr).symm
  have hcons : ∀ v : WeightingVertex P Q, v ≠ .source → v ≠ .sink → excessAt g v = 0 := by
    intro v hvs hvt
    cases v with
    | source => exact absurd rfl hvs
    | sink => exact absurd rfl hvt
    | left i =>
      rw [excess_left, Finset.sum_congr rfl fun j _ ↦ hterm i j, hwn.sum_row i]; simp [g]
    | right j =>
      rw [excess_right, Finset.sum_congr rfl fun i _ ↦ hterm i j, hwn.sum_col j]; simp [g]
  refine ⟨⟨⟨g, hmem, hcons⟩, ?_⟩, ?_⟩
  · rw [excess_sink]; exact Finset.sum_nonneg fun _ _ ↦ Nat.cast_nonneg _
  · rw [BoundedFlow.val_def, excess_sink]; simp [g, mul_comm]

/-- **Cut lower bound on the four-layer network.** If `|Q| * |X| ≤ |P| * |leftImage R X|` holds
for all `X : Finset P`, then every `source`–`sink` cut has capacity at least `|P| * |Q|`. -/
theorem card_mul_le_arrowSum_weightingCap [DecidableEq (WeightingVertex P Q)]
    {R : P → Q → Prop}
    (hHall : ∀ X : Finset P,
      Fintype.card Q * X.card ≤ Fintype.card P * (Relation.leftImage R X).card)
    {S : Finset (WeightingVertex P Q)} (hs : WeightingVertex.source ∈ S)
    (ht : WeightingVertex.sink ∉ S) :
    (Fintype.card P : ℝ) * (Fintype.card Q : ℝ) ≤ (↑(arrowSum (weightingCap R) S Sᶜ) : ℝ) := by
  classical
  let A : Finset P := Finset.univ.filter fun a ↦ WeightingVertex.left a ∈ S
  let B : Finset Q := Finset.univ.filter fun d ↦ WeightingVertex.right d ∈ S
  rw [coe_arrowSum_nonneg]
  by_cases hcross : ∃ a ∈ A, ∃ d ∉ B, R a d
  · obtain ⟨a, ha, d, hd, hR⟩ := hcross
    have hdSc : WeightingVertex.right d ∈ Sᶜ :=
      Finset.mem_compl.mpr fun hdS ↦ hd (Finset.mem_filter.mpr ⟨Finset.mem_univ d, hdS⟩)
    simpa [Assignment.map_apply] using apply_le_arrowSum (f := (weightingCap R).map Nonneg.val)
      (fun _ _ e ↦ (weightingCap R e).val_nonneg) (Finset.mem_filter.mp ha).2 hdSc
      (WeightingArrow.leftRight hR)
  · push Not at hcross
    have hsub : Relation.leftImage R A ⊆ B := fun d hd ↦ by
      obtain ⟨a, ha, hR⟩ := Relation.mem_leftImage_iff.mp hd
      exact by_contra fun hdB ↦ hcross a ha d hdB hR
    have hreal : (Fintype.card Q : ℝ) * (A.card : ℝ) ≤ (Fintype.card P : ℝ) * (B.card : ℝ) := by
      exact_mod_cast (hHall A).trans (Nat.mul_le_mul_left _ (Finset.card_le_card hsub))
    have hpart_sub : insert (WeightingVertex.source : WeightingVertex P Q)
        (B.image WeightingVertex.right) ⊆ S := fun v hv ↦ by
      rcases Finset.mem_insert.mp hv with rfl | hvB
      · exact hs
      · obtain ⟨_, hd, rfl⟩ := Finset.mem_image.mp hvB; exact (Finset.mem_filter.mp hd).2
    have hsrc : (WeightingVertex.source : WeightingVertex P Q) ∉
        B.image WeightingVertex.right := fun hmem ↦ by
      obtain ⟨_, _, hd⟩ := Finset.mem_image.mp hmem; cases hd
    have hAc_sub : Aᶜ.image WeightingVertex.left ⊆ Sᶜ := fun v hv ↦ by
      obtain ⟨a, ha, rfl⟩ := Finset.mem_image.mp hv
      exact Finset.mem_compl.mpr fun haS ↦
        (Finset.mem_compl.mp ha) (Finset.mem_filter.mpr ⟨Finset.mem_univ a, haS⟩)
    have hsum_src : (Aᶜ.card : ℝ) * (Fintype.card Q : ℝ) ≤
        ∑ v ∈ Sᶜ, ∑ e : WeightingArrow R .source v, (weightingCap R e : ℝ) := by
      have h1 : (Aᶜ.card : ℝ) * (Fintype.card Q : ℝ) = ∑ v ∈ Aᶜ.image WeightingVertex.left,
          ∑ e : WeightingArrow R .source v, (weightingCap R e : ℝ) := by
        rw [Finset.sum_image (fun _ _ _ _ h ↦ by cases h; rfl)]
        simp [sum_weightingArrow_sourceLeft, nsmul_eq_mul]
      exact h1 ▸ Finset.sum_le_sum_of_subset_of_nonneg hAc_sub fun _ _ _ ↦
        Finset.sum_nonneg fun e _ ↦ (weightingCap R e).val_nonneg
    have hsum_right : (B.card : ℝ) * (Fintype.card P : ℝ) ≤ ∑ v ∈ B.image WeightingVertex.right,
        ∑ w ∈ Sᶜ, ∑ e : WeightingArrow R v w, (weightingCap R e : ℝ) := by
      rw [Finset.sum_image (fun _ _ _ _ h ↦ by cases h; rfl)]
      have h1 : (B.card : ℝ) * (Fintype.card P : ℝ) =
          ∑ d ∈ B, ∑ e : WeightingArrow R (.right d) .sink, (weightingCap R e : ℝ) := by
        simp [sum_weightingArrow_rightSink, nsmul_eq_mul]
      exact h1 ▸ Finset.sum_le_sum fun d _ ↦ Finset.single_le_sum
        (f := fun w ↦ ∑ e : WeightingArrow R (.right d) w, (weightingCap R e : ℝ))
        (fun w _ ↦ Finset.sum_nonneg fun e _ ↦ (weightingCap R e).val_nonneg)
        (Finset.mem_compl.mpr ht)
    have hsum_le : (Aᶜ.card : ℝ) * (Fintype.card Q : ℝ) + (B.card : ℝ) * (Fintype.card P : ℝ) ≤
        arrowSum ((weightingCap R).map Nonneg.val) S Sᶜ := by
      let f_cut : WeightingVertex P Q → ℝ :=
        fun u ↦ ∑ w ∈ Sᶜ, ∑ e : WeightingArrow R u w, ((weightingCap R).map Nonneg.val) e
      have hadd : (Aᶜ.card : ℝ) * (Fintype.card Q : ℝ) + (B.card : ℝ) * (Fintype.card P : ℝ) ≤
          f_cut .source + ∑ u ∈ B.image WeightingVertex.right, f_cut u :=
        add_le_add hsum_src hsum_right
      rw [← Finset.sum_insert hsrc] at hadd
      refine hadd.trans ?_
      rw [arrowSum_def]
      exact Finset.sum_le_sum_of_subset_of_nonneg hpart_sub fun u _ _ ↦
        Finset.sum_nonneg fun v _ ↦ Finset.sum_nonneg fun e _ ↦ (weightingCap R e).val_nonneg
    have hcompl : (Aᶜ.card : ℝ) + (A.card : ℝ) = (Fintype.card P : ℝ) := by
      exact_mod_cast Finset.card_compl_add_card A
    exact le_trans (by nlinarith) hsum_le

end WeightingNetwork

end TauCeti

namespace Relation

section HallCriterion

variable {P Q : Type*} [Fintype P] [Fintype Q]

/-- **Hall-type numerical criterion for balanced weightings.** On nonempty finite types `P` and
`Q`, a relation `R : P → Q → Prop` admits a balanced weighting if and only if
`|Q| * |X| ≤ |P| * |leftImage R X|` for every `X : Finset P`. -/
theorem hasBalancedWeighting_iff_forall_card_le [Nonempty P] [Nonempty Q] (R : P → Q → Prop) :
    HasBalancedWeighting R ↔
      ∀ X : Finset P, Fintype.card Q * X.card ≤ Fintype.card P * (leftImage R X).card := by
  refine ⟨fun ⟨_, _, _, hw⟩ X ↦ ?_, fun hHall ↦ ?_⟩
  · have hcoup := ((isBalancedWeighting_iff_isEdgeSupportedCoupling R _ _ _).mp hw.smul_div).2.2
    have hle := hcoup.sum_le_of_closed (A := X) (B := leftImage R X)
      fun x hx y hxy ↦ mem_leftImage_iff.mpr ⟨x, hx, hxy⟩
    simp only [Finset.sum_const, nsmul_eq_mul] at hle
    exact_mod_cast (by linarith : (Fintype.card Q : ℝ) * X.card ≤
      (Fintype.card P : ℝ) * (leftImage R X).card)
  · classical
    obtain ⟨f, S, hs, ht, hval⟩ := TauCeti.NonnegFlow.exists_val_eq_coe_arrowSum
      (s := (.source : TauCeti.WeightingVertex P Q)) (t := .sink)
      (TauCeti.weightingCap R) (fun h ↦ by cases h)
    have hlo : (Fintype.card P : ℝ) * (Fintype.card Q : ℝ) ≤ f.val :=
      hval ▸ TauCeti.card_mul_le_arrowSum_weightingCap hHall hs ht
    have hhi : f.val ≤ (Fintype.card P : ℝ) * (Fintype.card Q : ℝ) := by
      refine (f.val_le_coe_arrowSum
        (S := ({TauCeti.WeightingVertex.source} : Finset (TauCeti.WeightingVertex P Q)))
        (Finset.mem_singleton_self _) (by simp)).trans_eq ?_
      rw [TauCeti.coe_arrowSum_nonneg, TauCeti.arrowSum_def, Finset.sum_singleton]
      have hcomp : ({TauCeti.WeightingVertex.source}ᶜ : Finset (TauCeti.WeightingVertex P Q)) =
          Finset.univ.erase .source := by ext v; simp
      have herase := Finset.add_sum_erase Finset.univ
        (fun v ↦ ∑ e : TauCeti.WeightingArrow R .source v,
          ((TauCeti.weightingCap R).map Nonneg.val) e)
        (Finset.mem_univ (TauCeti.WeightingVertex.source : TauCeti.WeightingVertex P Q))
      simp only [Fintype.sum_empty, zero_add] at herase
      rw [hcomp, herase, TauCeti.sum_weightingVertex]; simp [TauCeti.sum_weightingArrow_sourceLeft]
    obtain ⟨w, hw⟩ := TauCeti.weightingCap_isBalancedWeighting_of_flow f (le_antisymm hhi hlo)
    exact ⟨_, _, w, hw⟩

/-- On nonempty finite types `P` and `Q`, `Relation.HasBalancedWeighting R` is equivalent to the
existence of a real `TauCeti.IsEdgeSupportedCoupling` with constant marginals `|Q|` and `|P|`. -/
theorem hasBalancedWeighting_iff_exists_isEdgeSupportedCoupling [Nonempty P] [Nonempty Q]
    (R : P → Q → Prop) :
    HasBalancedWeighting R ↔
      ∃ w : P → Q → ℝ,
        TauCeti.IsEdgeSupportedCoupling R (fun _ ↦ (Fintype.card Q : ℝ))
          (fun _ ↦ (Fintype.card P : ℝ)) w :=
  ⟨fun ⟨_, _, _, hw⟩ ↦
      ⟨_, ((isBalancedWeighting_iff_isEdgeSupportedCoupling R _ _ _).mp hw.smul_div).2.2⟩,
    fun ⟨w, hw⟩ ↦ ⟨(Fintype.card Q : ℝ), (Fintype.card P : ℝ), w,
      (isBalancedWeighting_iff_isEdgeSupportedCoupling R _ _ _).mpr
        ⟨Nat.cast_pos.mpr Fintype.card_pos, Nat.cast_pos.mpr Fintype.card_pos, hw⟩⟩⟩

/-- Specialization of `TauCeti.exists_isEdgeSupportedCoupling_iff` to constant marginals `|Q|`
and `|P|`, recovering the numerical Hall condition `|Q| * |X| ≤ |P| * |leftImage R X|` even when
`P` or `Q` may be empty. -/
theorem exists_isEdgeSupportedCoupling_card_iff_forall_card_le (R : P → Q → Prop) :
    (∃ w : P → Q → ℝ,
      TauCeti.IsEdgeSupportedCoupling R (fun _ ↦ (Fintype.card Q : ℝ))
        (fun _ ↦ (Fintype.card P : ℝ)) w) ↔
      ∀ X : Finset P, Fintype.card Q * X.card ≤ Fintype.card P * (leftImage R X).card := by
  rw [TauCeti.exists_isEdgeSupportedCoupling_iff (R := R)
    (fun _ ↦ Nat.cast_nonneg _) (fun _ ↦ Nat.cast_nonneg _)]
  have hsum : ∑ _x : P, (Fintype.card Q : ℝ) = ∑ _y : Q, (Fintype.card P : ℝ) := by simp [mul_comm]
  rw [eq_iff_iff.mpr ⟨fun _ ↦ True.intro, fun _ ↦ hsum⟩, true_and]
  refine ⟨fun h X ↦ ?_, fun h A B hAB ↦ ?_⟩
  · have hle := h X (leftImage R X) fun x hx y hxy ↦ mem_leftImage_iff.mpr ⟨x, hx, hxy⟩
    simp only [Finset.sum_const, nsmul_eq_mul] at hle
    exact_mod_cast (by linarith : (Fintype.card Q : ℝ) * X.card ≤
      (Fintype.card P : ℝ) * (leftImage R X).card)
  · have hsub : leftImage R A ⊆ B := fun y hy ↦ by
      obtain ⟨x, hx, hxy⟩ := mem_leftImage_iff.mp hy; exact hAB x hx y hxy
    simpa [Finset.sum_const, nsmul_eq_mul, mul_comm] using show (Fintype.card Q : ℝ) *
      (A.card : ℝ) ≤ (Fintype.card P : ℝ) * (B.card : ℝ) from by
        exact_mod_cast (h A).trans (Nat.mul_le_mul_left _ (Finset.card_le_card hsub))

end HallCriterion

/-! ### 6. Concrete positive and negative benchmark witnesses -/

section Witnesses

/-- Negative benchmark relation on `Fin 3 × Fin 2` supported on `{(0, 1), (1, 1), (2, 0)}`:
every row and column is nonempty and every pair has a crossed-square neighbor, yet `{0, 1}`
violates the numerical Hall inequality `2 * 2 ≤ 3 * 1`. -/
def exFailRel (i : Fin 3) (j : Fin 2) : Prop :=
  (i = 0 ∧ j = 1) ∨ (i = 1 ∧ j = 1) ∨ (i = 2 ∧ j = 0)

/-- Definitional unfolding of `Relation.exFailRel`. -/
theorem exFailRel_def (i : Fin 3) (j : Fin 2) :
    exFailRel i j = ((i = 0 ∧ j = 1) ∨ (i = 1 ∧ j = 1) ∨ (i = 2 ∧ j = 0)) := rfl

/-- Characterization of `Relation.exFailRel`. -/
@[simp, grind =]
theorem exFailRel_iff {i : Fin 3} {j : Fin 2} :
    exFailRel i j ↔ (i = 0 ∧ j = 1) ∨ (i = 1 ∧ j = 1) ∨ (i = 2 ∧ j = 0) := Iff.rfl

/-- Every row of `Relation.exFailRel` is nonempty. -/
theorem exFailRel_rows_nonempty : ∀ i : Fin 3, ∃ j : Fin 2, exFailRel i j := by
  intro i; fin_cases i <;> [exact ⟨1, by simp⟩; exact ⟨1, by simp⟩; exact ⟨0, by simp⟩]

/-- Every column of `Relation.exFailRel` is nonempty. -/
theorem exFailRel_cols_nonempty : ∀ j : Fin 2, ∃ i : Fin 3, exFailRel i j := by
  intro j; fin_cases j <;> [exact ⟨2, by simp⟩; exact ⟨0, by simp⟩]

/-- Every vertex in `Fin 3 × Fin 2` has at least one `Relation.crossedSquare exFailRel`
neighbor. -/
theorem exFailRel_crossedSquare_nonempty :
    ∀ u : Fin 3 × Fin 2, ∃ v : Fin 3 × Fin 2, crossedSquare exFailRel u v := by
  rintro ⟨i, j⟩
  fin_cases i <;> fin_cases j
  · exact ⟨(2, 1), by simp⟩
  · exact ⟨(0, 1), by simp⟩
  · exact ⟨(2, 1), by simp⟩
  · exact ⟨(1, 1), by simp⟩
  · exact ⟨(2, 0), by simp⟩
  · exact ⟨(0, 0), by simp⟩

/-- `Relation.exFailRel` admits no balanced weighting because `X = {0, 1}` violates the numerical
Hall criterion. -/
theorem not_hasBalancedWeighting_exFailRel : ¬ HasBalancedWeighting exFailRel := by
  rw [hasBalancedWeighting_iff_forall_card_le]
  intro hHall
  have hX := hHall ({0, 1} : Finset (Fin 3))
  have himg : leftImage exFailRel {0, 1} = {1} := by ext j; fin_cases j <;> simp
  rw [himg] at hX; norm_num at hX

/-- Consequently, `Relation.crossedSquare exFailRel` admits no permutation matching. -/
theorem not_exists_perm_crossedSquare_exFailRel :
    ¬ ∃ σ : Equiv.Perm (Fin 3 × Fin 2), ∀ u, crossedSquare exFailRel u (σ u) :=
  mt (hasBalancedWeighting_iff_exists_perm_crossedSquare exFailRel).mpr
    not_hasBalancedWeighting_exFailRel

/-- Positive benchmark relation on `Fin 2 × Fin 3` supported on
`{(0, 0), (0, 1), (1, 1), (1, 2)}`. -/
def exPassRel (i : Fin 2) (j : Fin 3) : Prop :=
  (i = 0 ∧ (j = 0 ∨ j = 1)) ∨ (i = 1 ∧ (j = 1 ∨ j = 2))

/-- Definitional unfolding of `Relation.exPassRel`. -/
theorem exPassRel_def (i : Fin 2) (j : Fin 3) :
    exPassRel i j = ((i = 0 ∧ (j = 0 ∨ j = 1)) ∨ (i = 1 ∧ (j = 1 ∨ j = 2))) := rfl

/-- Characterization of `Relation.exPassRel`. -/
@[simp, grind =]
theorem exPassRel_iff {i : Fin 2} {j : Fin 3} :
    exPassRel i j ↔ (i = 0 ∧ (j = 0 ∨ j = 1)) ∨ (i = 1 ∧ (j = 1 ∨ j = 2)) := Iff.rfl

/-- Explicit balanced weighting on `Fin 2 × Fin 3` with weights `2` on `(0, 0)` and `(1, 2)`,
`1` on `(0, 1)` and `(1, 1)`, and `0` elsewhere, giving row sums `3` and column sums `2`. -/
def exPassWeight (i : Fin 2) (j : Fin 3) : ℝ :=
  if i = 0 ∧ j = 0 then 2 else if i = 0 ∧ j = 1 then 1
  else if i = 1 ∧ j = 1 then 1 else if i = 1 ∧ j = 2 then 2 else 0

/-- Definitional unfolding of `Relation.exPassWeight`. -/
theorem exPassWeight_def (i : Fin 2) (j : Fin 3) :
    exPassWeight i j = (if i = 0 ∧ j = 0 then 2 else if i = 0 ∧ j = 1 then 1
      else if i = 1 ∧ j = 1 then 1 else if i = 1 ∧ j = 2 then 2 else 0) := rfl

/-- `Relation.exPassWeight` is a balanced weighting of `Relation.exPassRel` with marginal
constants `(3, 2)`. -/
theorem isBalancedWeighting_exPassRel : IsBalancedWeighting exPassRel 3 2 exPassWeight := by
  refine ⟨by norm_num, by norm_num, ?_, ?_, ?_, ?_⟩
  · intro i j; fin_cases i <;> fin_cases j <;> norm_num [exPassWeight]
  · intro i j h; fin_cases i <;> fin_cases j <;> simp at h <;> norm_num [exPassWeight]
  · intro i; fin_cases i <;> norm_num [exPassWeight, Fin.sum_univ_three]
  · intro j; fin_cases j <;> norm_num [exPassWeight, Fin.sum_univ_two]

/-- Consequently, `Relation.crossedSquare exPassRel` admits a permutation matching on
`Fin 2 × Fin 3`. -/
theorem exists_perm_crossedSquare_exPassRel :
    ∃ σ : Equiv.Perm (Fin 2 × Fin 3), ∀ u, crossedSquare exPassRel u (σ u) :=
  exists_perm_crossedSquare_of_isBalancedWeighting isBalancedWeighting_exPassRel

end Witnesses

end Relation
