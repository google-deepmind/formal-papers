/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The PaperLib contributors
-/
module

public import Mathlib.Algebra.Order.Floor.Ring
public import Mathlib.Analysis.Normed.Ring.Basic
public import Mathlib.Data.Fintype.Pi
public import Mathlib.LinearAlgebra.Matrix.Defs

import Mathlib.Algebra.BigOperators.Field
import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Algebra.Order.BigOperators.Ring.Finset
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# The Midpoint Locally Correctable Code over Abelian Groups

Over an arbitrary additive commutative group `G`, the *midpoint code* encodes a tuple
`(α, g) ∈ G^n × G` as the affine evaluation table `x ↦ g + ∑ i, x_i • α_i` on the discrete integer
box `Grid n k₁ := Fin n → Fin (k₁ + 1)` (identifying `{0, …, k₁}^n`). Unlike classical locally
testable codes over finite fields (Blum–Luby–Rubinfeld 1993), a table `A : Grid n k₁ → G` over a
torsion-free group such as `(ℝ, +)` may pass the 4-query midpoint interpolation test
`A(x₁) + A(k₁ + z - x₁) = A(y₁) + A(k₁ + z - y₁)` (`z ∈ {-k₂, …, k₂}^n`, `k₂ ≪ k₁`) with high
probability while remaining `1/2`-far in Hamming distance from every affine codeword. Nevertheless,
whenever `k₂ ≥ 4 ⌈δ⁻¹⌉₊ r` and `k₁ ≥ 8 ⌈δ⁻¹⌉₊ n k₂`, high acceptance probability (`≥ 1 - δ / 4`)
guarantees self-correction of directional differences:
1. For every integer shift `d` with `‖d‖₁ ≤ r`, the plurality difference `B(d)` agrees with
   `A(x + d) - A(x)` (with `x + d` in bounds) on at least a `1 - δ` fraction of `x ∈ Grid n k₁`.
2. When `δ ≤ 1 / 4`, `B` is `ℤ`-linear on `{d ∈ ℤ^n | ‖d‖₁ ≤ r}`, so `B(d) = ∑ i, d_i • B(e_i)`.
3. Coupling the midpoint test (weight `1/2`) with a random row-consistency query
   `α_i + A(x) = A(x + M_{i,•})` (weight `1/2`) yields a constant-query *linear test* certifying
   that `α ∈ G^m` agrees on at least a `1 - 4ε` fraction of coordinates with an element in the
   image of `g ↦ M • g` whenever the test passes with probability `1 - ε` (`0 ≤ ε ≤ 1 / 32`).

All results are proved under standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`).

## Main definitions

* `PaperLib.InformationTheory.Grid`: the discrete box `Fin n → Fin (k + 1)` representing
  `{0, …, k}^n`.
* `PaperLib.InformationTheory.vecL1`: the `ℓ₁`-norm `∑ i, |d i|` of an integer vector `d`.
* `PaperLib.InformationTheory.inGrid`: predicate asserting that an integer vector lies in
  `{0, …, k}^n`.
* `PaperLib.InformationTheory.midpointK2`, `PaperLib.InformationTheory.midpointK1`: canonical inner
  and outer grid scales `k₂ = 4 ⌈δ⁻¹⌉₊ r` and `k₁ = 8 ⌈δ⁻¹⌉₊ n k₂`.
* `PaperLib.InformationTheory.midpointPassProb`: acceptance probability of the 4-query midpoint
  interpolation test on `A : Grid n k₁ → G`.
* `PaperLib.InformationTheory.diffCount`, `PaperLib.InformationTheory.pluralityDiff`: directional
  difference frequency count and plurality directional difference `B(d) ∈ G`.
* `PaperLib.InformationTheory.linearTestPassProb`: acceptance probability of the combined midpoint
  and row-consistency test for membership of `α ∈ G^m` in the `ℤ`-image of `M : Matrix (Fin m)
  (Fin d) ℤ`.

## Main results

* `PaperLib.InformationTheory.grid_shift_inGrid_card_ge`: at least a `1 - ‖d‖₁ / (k + 1)` fraction
  of `x ∈ Grid n k` satisfy `inGrid k (gridToInt x + d)`.
* `PaperLib.InformationTheory.midpointPassProb_affine_eq_one`: completeness of the midpoint test on
  every affine codeword `x ↦ g + ∑ i, (x i : ℤ) • α i`.
* `PaperLib.InformationTheory.pluralityDiff_good_card_ge`: soundness of directional difference
  decoding (`≥ 1 - δ` agreement with `pluralityDiff A d` whenever `midpointPassProb ≥ 1 - δ / 4`).
* `PaperLib.InformationTheory.pluralityDiff_add` and
  `PaperLib.InformationTheory.pluralityDiff_eq_sum_zsmul`: `ℤ`-linearity of `pluralityDiff A` on
  `{d | vecL1 d ≤ r}` for `0 < δ ≤ 1 / 4`.
* `PaperLib.InformationTheory.linearTest_exists_image_close`: soundness of the local linear test
  (`≥ 1 - 4ε` coordinate agreement with an element in the image of `M` when acceptance is
  `≥ 1 - ε` with `0 ≤ ε ≤ 1 / 32`).

## References

* [M. Blum, M. Luby, and R. Rubinfeld, *Self-testing/correcting with applications to numerical
  problems*][blum1993] (1993), Journal of Computer and System Sciences **47**(3), 549–595,
  doi:10.1016/0022-0000(93)90044-W.
* [J. Stade, *Probabilistically checkable proofs for the Existential Theory of the
  Reals*][stade2026] (2026).

## Tags

locally correctable codes, midpoint test, linearity testing, abelian groups, self-correction
-/

public section

namespace PaperLib.InformationTheory

section GridGeometry

/-- The discrete integer grid `{0, …, k}^n`, represented canonically as `Fin n → Fin (k + 1)`. -/
abbrev Grid (n k : ℕ) : Type := Fin n → Fin (k + 1)

/-- Embedding of `x : Grid n k` into `Fin n → ℤ`. -/
@[expose]
def gridToInt {n k : ℕ} (x : Grid n k) : Fin n → ℤ :=
  fun i ↦ (x i : ℤ)

/-- Embedding of `z : Grid n (2 * k)` into the symmetric box `{-k, …, k}^n ⊆ Fin n → ℤ`. -/
@[expose]
def symGridToInt {n k : ℕ} (z : Grid n (2 * k)) : Fin n → ℤ :=
  fun i ↦ (z i : ℤ) - (k : ℤ)

/-- The `ℓ₁`-norm `∑ i, |d i|` of an integer vector `d : Fin n → ℤ`. -/
@[expose]
def vecL1 {n : ℕ} (d : Fin n → ℤ) : ℤ :=
  ∑ i : Fin n, |d i|

/-- `vecL1 d` is always nonnegative. -/
theorem vecL1_nonneg {n : ℕ} (d : Fin n → ℤ) : 0 ≤ vecL1 d :=
  Finset.sum_nonneg fun _ _ ↦ abs_nonneg _

/-- `vecL1 d = 0` if and only if `d = 0`. -/
@[simp]
theorem vecL1_eq_zero_iff {n : ℕ} {d : Fin n → ℤ} : vecL1 d = 0 ↔ d = 0 := by
  simp only [vecL1]
  rw [Finset.sum_eq_zero_iff_of_nonneg fun _ _ ↦ abs_nonneg _]
  simp [funext_iff]

/-- Predicate asserting that `v : Fin n → ℤ` lies in `{0, …, k}^n`. -/
@[expose]
def inGrid (k : ℕ) {n : ℕ} (v : Fin n → ℤ) : Prop :=
  ∀ i : Fin n, 0 ≤ v i ∧ v i ≤ (k : ℤ)

instance instDecidablePredInGrid (k n : ℕ) : DecidablePred (inGrid k (n := n)) :=
  fun _ ↦ inferInstanceAs (Decidable (∀ _, _))

/-- Predicate asserting that `v : Fin n → ℤ` lies in `{-k, …, k}^n`. -/
@[expose]
def inSymGrid (k : ℕ) {n : ℕ} (v : Fin n → ℤ) : Prop :=
  ∀ i : Fin n, -(k : ℤ) ≤ v i ∧ v i ≤ (k : ℤ)

instance instDecidablePredInSymGrid (k n : ℕ) : DecidablePred (inSymGrid k (n := n)) :=
  fun _ ↦ inferInstanceAs (Decidable (∀ _, _))

/-- Convert an in-bounds integer vector `v : Fin n → ℤ` back to `Grid n k`. -/
@[expose]
def gridOfInt {n k : ℕ} (v : Fin n → ℤ) (hv : inGrid k v) : Grid n k :=
  fun i ↦ ⟨(v i).toNat, by have := (hv i).1; have := (hv i).2; omega⟩

@[simp]
theorem gridToInt_gridOfInt {n k : ℕ} (v : Fin n → ℤ) (hv : inGrid k v) :
    gridToInt (gridOfInt v hv) = v := by
  ext i
  simp only [gridToInt, gridOfInt]
  have := (hv i).1
  omega

@[simp]
theorem inGrid_gridToInt {n k : ℕ} (x : Grid n k) : inGrid k (gridToInt x) := by
  intro i
  simp only [gridToInt]
  have := (x i).isLt
  omega

@[simp]
theorem gridOfInt_gridToInt {n k : ℕ} (x : Grid n k) (hx : inGrid k (gridToInt x)) :
    gridOfInt (gridToInt x) hx = x := by
  ext i
  simp [gridOfInt, gridToInt]

theorem card_grid (n k : ℕ) : Fintype.card (Grid n k) = (k + 1) ^ n := by
  simp [Grid]

private def finModShift (m : ℕ) (hm : 0 < m) (s : ℤ) (x : Fin m) : Fin m :=
  ⟨(((x.val : ℤ) + s) % (m : ℤ)).toNat, by
    have h0 : 0 ≤ ((x.val : ℤ) + s) % (m : ℤ) := Int.emod_nonneg _ (by omega)
    have hlt : ((x.val : ℤ) + s) % (m : ℤ) < (m : ℤ) := Int.emod_lt_of_pos _ (by omega)
    omega⟩

private theorem finModShift_coe (m : ℕ) (hm : 0 < m) (s : ℤ) (x : Fin m) :
    ((finModShift m hm s x).val : ℤ) = ((x.val : ℤ) + s) % (m : ℤ) := by
  dsimp [finModShift]
  have h0 : 0 ≤ ((x.val : ℤ) + s) % (m : ℤ) := Int.emod_nonneg _ (by omega)
  omega

private def finModShiftEquiv (m : ℕ) (hm : 0 < m) (s : ℤ) : Equiv.Perm (Fin m) where
  toFun := finModShift m hm s
  invFun := finModShift m hm (-s)
  left_inv x := by
    apply Fin.ext
    have h1 := finModShift_coe m hm (-s) (finModShift m hm s x)
    have h2 := finModShift_coe m hm s x
    have hmod : (((x.val : ℤ) + s) % (m : ℤ) + -s) % (m : ℤ) = (x.val : ℤ) := by
      rw [Int.emod_add_emod, add_neg_cancel_right]
      exact Int.emod_eq_of_lt (by omega) (by omega)
    rw [h2, hmod] at h1
    omega
  right_inv x := by
    apply Fin.ext
    have h1 := finModShift_coe m hm s (finModShift m hm (-s) x)
    have h2 := finModShift_coe m hm (-s) x
    have hmod : (((x.val : ℤ) + -s) % (m : ℤ) + s) % (m : ℤ) = (x.val : ℤ) := by
      rw [Int.emod_add_emod, neg_add_cancel_right]
      exact Int.emod_eq_of_lt (by omega) (by omega)
    rw [h2, hmod] at h1
    omega

private def gridShiftEquiv {n : ℕ} (k : ℕ) (d : Fin n → ℤ) : Equiv.Perm (Grid n k) :=
  Equiv.piCongrRight fun i ↦ finModShiftEquiv (k + 1) (by omega) (d i)

private theorem gridShiftEquiv_eq_gridOfInt {n k : ℕ} {x : Grid n k} {d : Fin n → ℤ}
    (h : inGrid k (gridToInt x + d)) :
    gridShiftEquiv k d x = gridOfInt (gridToInt x + d) h := by
  ext i
  change (finModShift (k + 1) (by omega) (d i) (x i)).val = _
  have hcoe := finModShift_coe (k + 1) (by omega) (d i) (x i)
  rcases h i with ⟨hlo, hhi⟩
  simp only [Pi.add_apply, gridToInt] at hlo hhi
  have hmod : ((x i : ℤ) + d i) % ((k + 1 : ℕ) : ℤ) = (x i : ℤ) + d i :=
    Int.emod_eq_of_lt hlo (by omega)
  rw [hmod] at hcoe
  simp only [gridOfInt, Pi.add_apply, gridToInt]
  omega

private def symGridShiftEquiv {n : ℕ} (k : ℕ) (d : Fin n → ℤ) : Equiv.Perm (Grid n (2 * k)) :=
  gridShiftEquiv (2 * k) d

private theorem symGridToInt_symGridShiftEquiv {n k : ℕ} {z : Grid n (2 * k)} {d : Fin n → ℤ}
    (h : inSymGrid k (symGridToInt z + d)) :
    symGridToInt (symGridShiftEquiv k d z) = symGridToInt z + d := by
  have hin : inGrid (2 * k) (gridToInt z + d) := by
    intro i
    rcases h i with ⟨hlo, hhi⟩
    simp only [Pi.add_apply, symGridToInt] at hlo hhi
    simp only [Pi.add_apply, gridToInt]
    omega
  rw [symGridShiftEquiv, gridShiftEquiv_eq_gridOfInt hin]
  ext i
  have hgi := congrFun (gridToInt_gridOfInt (gridToInt z + d) hin) i
  simp only [symGridToInt, gridToInt, Pi.add_apply] at hgi ⊢
  omega

private def gridFlipEquiv (n k : ℕ) : Equiv.Perm (Grid n k) where
  toFun x i := ⟨k - (x i).val, by omega⟩
  invFun x i := ⟨k - (x i).val, by omega⟩
  left_inv x := by ext i; dsimp; have := (x i).isLt; omega
  right_inv x := by ext i; dsimp; have := (x i).isLt; omega

private theorem one_sub_sum_le_prod {ι : Type*} (s : Finset ι) (q : ι → ℝ)
    (hq0 : ∀ i ∈ s, 0 ≤ q i) (hq1 : ∀ i ∈ s, q i ≤ 1) :
    1 - ∑ i ∈ s, q i ≤ ∏ i ∈ s, (1 - q i) := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | @insert a s ha ih =>
    rw [Finset.sum_insert ha, Finset.prod_insert ha]
    have hih := ih (fun i hi ↦ hq0 i (Finset.mem_insert_of_mem hi))
      (fun i hi ↦ hq1 i (Finset.mem_insert_of_mem hi))
    have ha0 : 0 ≤ q a := hq0 a (Finset.mem_insert_self a s)
    have ha1 : 0 ≤ 1 - q a := sub_nonneg.mpr (hq1 a (Finset.mem_insert_self a s))
    have hsum0 : 0 ≤ ∑ i ∈ s, q i :=
      Finset.sum_nonneg fun i hi ↦ hq0 i (Finset.mem_insert_of_mem hi)
    have hmul : (1 - q a) * (1 - ∑ i ∈ s, q i) ≤ (1 - q a) * ∏ i ∈ s, (1 - q i) :=
      mul_le_mul_of_nonneg_left hih ha1
    nlinarith

private theorem card_1d_shift_ge (k : ℕ) (s : ℤ) :
    ((k + 1 : ℝ) - |(s : ℝ)|) ≤
      ((Finset.univ.filter fun x : Fin (k + 1) ↦
        0 ≤ (x : ℤ) + s ∧ (x : ℤ) + s ≤ (k : ℤ)).card : ℝ) := by
  let emb : Fin (k + 1) ↪ ℕ := ⟨Fin.val, Fin.val_injective⟩
  by_cases habs : s.natAbs ≤ k + 1
  · by_cases hs0 : 0 ≤ s
    · have hs_nat : s = (s.natAbs : ℤ) := (Int.natAbs_of_nonneg hs0).symm
      have himg : ((Finset.univ.filter fun x : Fin (k + 1) ↦
          0 ≤ (x : ℤ) + s ∧ (x : ℤ) + s ≤ (k : ℤ)).map emb) =
          Finset.range (k + 1 - s.natAbs) := by
        ext m
        simp only [Finset.mem_map, Finset.mem_filter, Finset.mem_univ, true_and,
          Finset.mem_range, emb]
        constructor
        · rintro ⟨x, hx, rfl⟩
          change x.val < k + 1 - s.natAbs
          omega
        · intro hm
          exact ⟨⟨m, by omega⟩, by dsimp; omega, rfl⟩
      have hcard : (Finset.univ.filter fun x : Fin (k + 1) ↦
          0 ≤ (x : ℤ) + s ∧ (x : ℤ) + s ≤ (k : ℤ)).card = k + 1 - s.natAbs := by
        rw [← Finset.card_map emb, himg, Finset.card_range]
      rw [hcard, abs_of_nonneg (by exact_mod_cast hs0), Nat.cast_sub habs, Nat.cast_add,
        Nat.cast_one]
      have hsR : (s : ℝ) = ((s.natAbs : ℤ) : ℝ) := congrArg Int.cast hs_nat
      rw [Int.cast_natCast] at hsR
      linarith
    · push Not at hs0
      have hs_neg : s = -(s.natAbs : ℤ) := Int.eq_neg_natAbs_of_nonpos hs0.le
      have himg : ((Finset.univ.filter fun x : Fin (k + 1) ↦
          0 ≤ (x : ℤ) + s ∧ (x : ℤ) + s ≤ (k : ℤ)).map emb) =
          (Finset.range (k + 1)).filter (fun m ↦ s.natAbs ≤ m) := by
        ext m
        simp only [Finset.mem_map, Finset.mem_filter, Finset.mem_univ, true_and,
          Finset.mem_range, emb]
        constructor
        · rintro ⟨x, hx, rfl⟩
          refine ⟨x.isLt, ?_⟩
          change 0 ≤ (x.val : ℤ) + s ∧ _ at hx
          change s.natAbs ≤ x.val
          omega
        · rintro ⟨hm, hge⟩
          exact ⟨⟨m, hm⟩, by dsimp; omega, rfl⟩
      have hpart := Finset.card_filter_add_card_filter_not
        (s := Finset.range (k + 1)) (p := fun m : ℕ ↦ s.natAbs ≤ m)
      have hnot : ((Finset.range (k + 1)).filter (fun m ↦ ¬(s.natAbs ≤ m))) =
          Finset.range s.natAbs := by
        ext m
        simp only [Finset.mem_filter, Finset.mem_range]
        omega
      rw [hnot, Finset.card_range, Finset.card_range] at hpart
      have hcard : (Finset.univ.filter fun x : Fin (k + 1) ↦
          0 ≤ (x : ℤ) + s ∧ (x : ℤ) + s ≤ (k : ℤ)).card = k + 1 - s.natAbs := by
        rw [← Finset.card_map emb, himg]
        omega
      have hs_lt0 : (s : ℝ) < 0 := by exact_mod_cast hs0
      rw [hcard, abs_of_neg hs_lt0, Nat.cast_sub habs, Nat.cast_add, Nat.cast_one]
      have hsR : (s : ℝ) = -(s.natAbs : ℝ) := by
        have h1 := congrArg (Int.cast (R := ℝ)) hs_neg
        simpa using h1
      linarith
  · push Not at habs
    have hlt : (k + 1 : ℝ) < |(s : ℝ)| := by
      have h1 : ((k + 1 : ℕ) : ℤ) < |s| := by
        rw [← Int.natCast_natAbs]
        exact_mod_cast habs
      exact_mod_cast h1
    have hnonneg : (0 : ℝ) ≤ ((Finset.univ.filter fun x : Fin (k + 1) ↦
        0 ≤ (x : ℤ) + s ∧ (x : ℤ) + s ≤ (k : ℤ)).card : ℝ) := Nat.cast_nonneg _
    linarith

/-- **Grid shift intersection bound**: for every `n, k : ℕ` and shift `d : Fin n → ℤ`, at least a
`1 - ‖d‖₁ / (k + 1)` fraction of points `x ∈ Grid n k` satisfy `inGrid k (gridToInt x + d)`. -/
theorem grid_shift_inGrid_card_ge (n k : ℕ) (d : Fin n → ℤ) :
    (1 - (vecL1 d : ℝ) / (k + 1 : ℝ)) * (Fintype.card (Grid n k) : ℝ) ≤
      ((Finset.univ.filter fun x : Grid n k ↦ inGrid k (gridToInt x + d)).card : ℝ) := by
  let S1 : Fin n → Finset (Fin (k + 1)) := fun i ↦
    Finset.univ.filter fun c : Fin (k + 1) ↦ 0 ≤ (c : ℤ) + d i ∧ (c : ℤ) + d i ≤ (k : ℤ)
  have hpi : (Finset.univ.filter fun x : Grid n k ↦ inGrid k (gridToInt x + d)) =
      Fintype.piFinset S1 := by
    ext x
    rw [Finset.mem_filter, Fintype.mem_piFinset]
    simp only [Finset.mem_univ, true_and, S1, Finset.mem_filter, inGrid, gridToInt, Pi.add_apply]
  rw [hpi, Fintype.card_piFinset, card_grid, Nat.cast_prod, Nat.cast_pow, Nat.cast_add,
    Nat.cast_one]
  by_cases hbig : (k + 1 : ℝ) < (vecL1 d : ℝ)
  · have hneg : 1 - (vecL1 d : ℝ) / (k + 1 : ℝ) < 0 := by
      rw [sub_lt_zero, lt_div_iff₀ (by positivity)]
      linarith
    have hlhs : (1 - (vecL1 d : ℝ) / (k + 1 : ℝ)) * (k + 1 : ℝ) ^ n ≤ 0 :=
      mul_nonpos_of_nonpos_of_nonneg hneg.le (by positivity)
    exact hlhs.trans (Finset.prod_nonneg fun _ _ ↦ Nat.cast_nonneg _)
  · push Not at hbig
    have hdi_le : ∀ i : Fin n, |(d i : ℝ)| ≤ (k + 1 : ℝ) := by
      intro i
      have hle : |d i| ≤ vecL1 d :=
        Finset.single_le_sum (fun j _ ↦ abs_nonneg (d j)) (Finset.mem_univ i)
      have hleR : |(d i : ℝ)| ≤ (vecL1 d : ℝ) := by exact_mod_cast hle
      exact hleR.trans hbig
    let q : Fin n → ℝ := fun i ↦ |(d i : ℝ)| / (k + 1 : ℝ)
    have hq0 : ∀ i ∈ (Finset.univ : Finset (Fin n)), 0 ≤ q i := fun i _ ↦ by positivity
    have hq1 : ∀ i ∈ (Finset.univ : Finset (Fin n)), q i ≤ 1 := by
      intro i _
      dsimp [q]
      rw [div_le_one (by positivity)]
      exact hdi_le i
    have hbern := one_sub_sum_le_prod Finset.univ q hq0 hq1
    have hsum_q : (∑ i : Fin n, q i) = (vecL1 d : ℝ) / (k + 1 : ℝ) := by
      dsimp [q, vecL1]
      rw [← Finset.sum_div, Int.cast_sum]
      congr 1
      refine Finset.sum_congr rfl fun i _ ↦ ?_
      exact Int.cast_abs.symm
    rw [hsum_q] at hbern
    calc
      (1 - (vecL1 d : ℝ) / (k + 1 : ℝ)) * (k + 1 : ℝ) ^ n
          ≤ (∏ i : Fin n, (1 - q i)) * (∏ _i : Fin n, (k + 1 : ℝ)) := by
            rw [Finset.prod_const, Finset.card_univ, Fintype.card_fin]
            exact mul_le_mul_of_nonneg_right hbern (by positivity)
      _ = ∏ i : Fin n, ((1 - q i) * (k + 1 : ℝ)) := Finset.prod_mul_distrib.symm
      _ ≤ ∏ i : Fin n, ((S1 i).card : ℝ) := by
            refine Finset.prod_le_prod₀ (fun i _ ↦ ?_) (fun i _ ↦ ?_)
            · exact mul_nonneg (sub_nonneg.mpr (hq1 i (Finset.mem_univ i))) (by positivity)
            · have h1 : (1 - q i) * (k + 1 : ℝ) = (k + 1 : ℝ) - |(d i : ℝ)| := by
                dsimp [q]
                field_simp
              rw [h1]
              exact card_1d_shift_ge k (d i)

end GridGeometry

section MidpointTesterAndDecoder

/-- Inner midpoint grid parameter `k₂ = 4 ⌈δ⁻¹⌉₊ r`. -/
@[expose]
noncomputable def midpointK2 (δ : ℝ) (r : ℕ) : ℕ :=
  4 * Nat.ceil (1 / δ) * r

/-- Outer midpoint grid parameter `k₁ = 8 ⌈δ⁻¹⌉₊ n k₂`. -/
@[expose]
noncomputable def midpointK1 (δ : ℝ) (n r : ℕ) : ℕ :=
  8 * Nat.ceil (1 / δ) * n * midpointK2 δ r

/-- Canonical scale admissibility for `midpointK2` and `midpointK1`. -/
theorem midpointK2_K1_valid (δ : ℝ) (n r : ℕ) :
    4 * Nat.ceil (1 / δ) * r ≤ midpointK2 δ r ∧
      8 * Nat.ceil (1 / δ) * n * midpointK2 δ r ≤ midpointK1 δ n r :=
  ⟨le_rfl, le_rfl⟩

/-- Reflected partner vector `k₁ + z - x` in `Fin n → ℤ` for `x : Grid n k₁` and
`z : Grid n (2 * k₂)`. -/
@[expose]
def midpointPartner {n k₁ k₂ : ℕ} (x : Grid n k₁) (z : Grid n (2 * k₂)) : Fin n → ℤ :=
  fun i ↦ (k₁ : ℤ) + symGridToInt z i - gridToInt x i

/-- Proposition asserting that the 4-query midpoint test passes on `(x₁, y₁, z)`:
if either partner `k₁ + z - x₁` or `k₁ + z - y₁` falls outside `{0, …, k₁}^n`, the test passes
automatically; otherwise it checks `A(x₁) + A(x₂) = A(y₁) + A(y₂)`. -/
@[expose]
def midpointTriplePasses {G : Type*} [AddCommGroup G] {n k₁ k₂ : ℕ}
    (A : Grid n k₁ → G) (x₁ y₁ : Grid n k₁) (z : Grid n (2 * k₂)) : Prop :=
  ∀ (hx₂ : inGrid k₁ (midpointPartner x₁ z)) (hy₂ : inGrid k₁ (midpointPartner y₁ z)),
    A x₁ + A (gridOfInt (midpointPartner x₁ z) hx₂) =
      A y₁ + A (gridOfInt (midpointPartner y₁ z) hy₂)

instance instDecidableMidpointTriplePasses {G : Type*} [AddCommGroup G] [DecidableEq G]
    {n k₁ k₂ : ℕ} (A : Grid n k₁ → G) (x₁ y₁ : Grid n k₁) (z : Grid n (2 * k₂)) :
    Decidable (midpointTriplePasses A x₁ y₁ z) := by
  by_cases hx₂ : inGrid k₁ (midpointPartner x₁ z)
  · by_cases hy₂ : inGrid k₁ (midpointPartner y₁ z)
    · exact decidable_of_iff
        (A x₁ + A (gridOfInt (midpointPartner x₁ z) hx₂) =
          A y₁ + A (gridOfInt (midpointPartner y₁ z) hy₂))
        ⟨fun h _ _ ↦ h, fun h ↦ h hx₂ hy₂⟩
    · exact isTrue fun _ h ↦ absurd h hy₂
  · exact isTrue fun h _ ↦ absurd h hx₂

/-- Acceptance probability of the 4-query midpoint test on `A : Grid n k₁ → G` over uniform
`((x₁, y₁), z) ∈ (Grid n k₁ × Grid n k₁) × Grid n (2 * k₂)`. -/
@[expose]
noncomputable def midpointPassProb {G : Type*} [AddCommGroup G] [DecidableEq G] {n k₁ : ℕ}
    (k₂ : ℕ) (A : Grid n k₁ → G) : ℝ :=
  ((Finset.univ.filter fun t : (Grid n k₁ × Grid n k₁) × Grid n (2 * k₂) ↦
    midpointTriplePasses A t.1.1 t.1.2 t.2).card : ℝ) /
    (Fintype.card ((Grid n k₁ × Grid n k₁) × Grid n (2 * k₂)) : ℝ)

/-- Affine codeword `(x ↦ g + ∑ i, (x i : ℤ) • α i)` on `Grid n k₁`. -/
@[expose]
def affineCodeword {G : Type*} [AddCommGroup G] {n : ℕ} (k₁ : ℕ) (α : Fin n → G) (g : G) :
    Grid n k₁ → G :=
  fun x ↦ g + ∑ i : Fin n, (x i : ℤ) • α i

/-- **Midpoint test completeness**: every affine codeword passes the midpoint test with probability
`1`. -/
@[simp]
theorem midpointPassProb_affine_eq_one {G : Type*} [AddCommGroup G] [DecidableEq G]
    {n k₁ : ℕ} (k₂ : ℕ) (α : Fin n → G) (g : G) :
    midpointPassProb k₂ (affineCodeword k₁ α g) = 1 := by
  unfold midpointPassProb
  have hfilter : (Finset.univ.filter fun t : (Grid n k₁ × Grid n k₁) × Grid n (2 * k₂) ↦
      midpointTriplePasses (affineCodeword k₁ α g) t.1.1 t.1.2 t.2) = Finset.univ := by
    ext ⟨⟨x₁, y₁⟩, z⟩
    simp only [Finset.mem_filter, Finset.mem_univ, true_and, iff_true]
    intro hx₂ hy₂
    have hgx₂ := gridToInt_gridOfInt (midpointPartner x₁ z) hx₂
    have hgy₂ := gridToInt_gridOfInt (midpointPartner y₁ z) hy₂
    simp only [affineCodeword]
    have hsum_eq : (∑ i : Fin n, (x₁ i : ℤ) • α i) +
        (∑ i : Fin n, (gridOfInt (midpointPartner x₁ z) hx₂ i : ℤ) • α i) =
        (∑ i : Fin n, (y₁ i : ℤ) • α i) +
        (∑ i : Fin n, (gridOfInt (midpointPartner y₁ z) hy₂ i : ℤ) • α i) := by
      rw [← Finset.sum_add_distrib, ← Finset.sum_add_distrib]
      refine Finset.sum_congr rfl fun i _ ↦ ?_
      have hx₂i : (gridOfInt (midpointPartner x₁ z) hx₂ i : ℤ) = midpointPartner x₁ z i :=
        congrFun hgx₂ i
      have hy₂i : (gridOfInt (midpointPartner y₁ z) hy₂ i : ℤ) = midpointPartner y₁ z i :=
        congrFun hgy₂ i
      rw [hx₂i, hy₂i, ← add_zsmul, ← add_zsmul]
      congr 1
      simp only [midpointPartner, gridToInt]
      ring
    calc
      (g + ∑ i : Fin n, (x₁ i : ℤ) • α i) +
          (g + ∑ i : Fin n, (gridOfInt (midpointPartner x₁ z) hx₂ i : ℤ) • α i)
          = (g + g) + ((∑ i : Fin n, (x₁ i : ℤ) • α i) +
              ∑ i : Fin n, (gridOfInt (midpointPartner x₁ z) hx₂ i : ℤ) • α i) := by abel
      _ = (g + g) + ((∑ i : Fin n, (y₁ i : ℤ) • α i) +
              ∑ i : Fin n, (gridOfInt (midpointPartner y₁ z) hy₂ i : ℤ) • α i) := by rw [hsum_eq]
      _ = (g + ∑ i : Fin n, (y₁ i : ℤ) • α i) +
          (g + ∑ i : Fin n, (gridOfInt (midpointPartner y₁ z) hy₂ i : ℤ) • α i) := by abel
  have hpos : (0 : ℝ) < (Fintype.card ((Grid n k₁ × Grid n k₁) × Grid n (2 * k₂)) : ℝ) := by
    simp only [Fintype.card_prod, card_grid]
    positivity
  rw [hfilter, Finset.card_univ, div_self hpos.ne']

/-- Number of points `x ∈ Grid n k₁` such that `x + d` lies in `Grid n k₁` and
`A(x + d) - A(x) = g`. -/
def diffCount {G : Type*} [AddCommGroup G] [DecidableEq G] {n k₁ : ℕ}
    (A : Grid n k₁ → G) (d : Fin n → ℤ) (g : G) : ℕ :=
  (Finset.univ.filter fun x : Grid n k₁ ↦
    if hx : inGrid k₁ (gridToInt x + d) then
      decide (A (gridOfInt (gridToInt x + d) hx) - A x = g)
    else false).card

private theorem mem_diffFilter_iff {G : Type*} [AddCommGroup G] [DecidableEq G] {n k₁ : ℕ}
    (A : Grid n k₁ → G) (d : Fin n → ℤ) (g : G) (x : Grid n k₁) :
    (if hx : inGrid k₁ (gridToInt x + d) then
      decide (A (gridOfInt (gridToInt x + d) hx) - A x = g)
    else false) = true ↔
      ∃ hx : inGrid k₁ (gridToInt x + d), A (gridOfInt (gridToInt x + d) hx) - A x = g := by
  split_ifs with hx
  · simp [hx]
  · simp [hx]

/-- The decoded directional difference `B(d) ∈ G`, defined as a group element maximizing
`diffCount A d g` (defaulting to `0` when no in-range points exist). -/
noncomputable def pluralityDiff {G : Type*} [AddCommGroup G] [DecidableEq G] {n k₁ : ℕ}
    (A : Grid n k₁ → G) (d : Fin n → ℤ) : G :=
  let candidates : Finset G :=
    insert 0 (Finset.univ.biUnion fun x : Grid n k₁ ↦
      if hx : inGrid k₁ (gridToInt x + d) then
        {A (gridOfInt (gridToInt x + d) hx) - A x}
      else ∅)
  (candidates.exists_max_image (diffCount A d) (Finset.insert_nonempty 0 _)).choose

private theorem diffCount_le_pluralityDiff {G : Type*} [AddCommGroup G] [DecidableEq G]
    {n k₁ : ℕ} (A : Grid n k₁ → G) (d : Fin n → ℤ) (g : G) :
    diffCount A d g ≤ diffCount A d (pluralityDiff A d) := by
  unfold pluralityDiff
  let candidates : Finset G :=
    insert 0 (Finset.univ.biUnion fun x : Grid n k₁ ↦
      if hx : inGrid k₁ (gridToInt x + d) then
        {A (gridOfInt (gridToInt x + d) hx) - A x}
      else ∅)
  have hspec :=
    (candidates.exists_max_image (diffCount A d) (Finset.insert_nonempty 0 _)).choose_spec
  by_cases hmem : g ∈ candidates
  · exact hspec.2 g hmem
  · have hzero : diffCount A d g = 0 := by
      rw [diffCount, Finset.card_eq_zero, Finset.filter_eq_empty_iff]
      intro x _ htrue
      rcases (mem_diffFilter_iff A d g x).mp htrue with ⟨hx, rfl⟩
      apply hmem
      refine Finset.mem_insert_of_mem (Finset.mem_biUnion.mpr ⟨x, Finset.mem_univ x, ?_⟩)
      simp [hx]
    rw [hzero]
    exact Nat.zero_le _

attribute [local irreducible] pluralityDiff

/-- At shift `0`, `pluralityDiff A 0 = 0` unconditionally. -/
@[simp]
theorem pluralityDiff_zero {G : Type*} [AddCommGroup G] [DecidableEq G] {n k₁ : ℕ}
    (A : Grid n k₁ → G) : pluralityDiff A 0 = 0 := by
  have h0 : diffCount A 0 0 = Fintype.card (Grid n k₁) := by
    rw [diffCount]
    have hfilt : (Finset.univ.filter fun x : Grid n k₁ ↦
        (if hx : inGrid k₁ (gridToInt x + 0) then
          decide (A (gridOfInt (gridToInt x + 0) hx) - A x = 0)
        else false) = true) = Finset.univ := by
      ext x
      simp only [Finset.mem_filter, Finset.mem_univ, true_and, iff_true, mem_diffFilter_iff]
      have hx0 : inGrid k₁ (gridToInt x + 0) := by
        rw [add_zero]
        exact inGrid_gridToInt x
      refine ⟨hx0, ?_⟩
      have hgx : gridOfInt (gridToInt x + 0) hx0 = x := by
        ext i
        simp [gridOfInt, gridToInt]
      rw [hgx, sub_self]
    rw [hfilt, Finset.card_univ]
  have hle := diffCount_le_pluralityDiff A 0 0
  rw [h0] at hle
  have hpos : 0 < Fintype.card (Grid n k₁) := by rw [card_grid]; positivity
  have hne : (Finset.univ.filter fun x : Grid n k₁ ↦
      (if hx : inGrid k₁ (gridToInt x + 0) then
        decide (A (gridOfInt (gridToInt x + 0) hx) - A x = pluralityDiff A 0)
      else false) = true).Nonempty := by
    rw [← Finset.ne_empty_iff_nonempty]
    intro hemp
    have hc0 : diffCount A 0 (pluralityDiff A 0) = 0 := by
      rw [diffCount, hemp, Finset.card_empty]
    omega
  obtain ⟨x, hx⟩ := hne
  rcases (mem_diffFilter_iff A 0 (pluralityDiff A 0) x).mp (Finset.mem_filter.mp hx).2 with
    ⟨hx0, heq⟩
  have hgx : gridOfInt (gridToInt x + 0) hx0 = x := by
    ext i
    simp [gridOfInt, gridToInt]
  rw [hgx, sub_self] at heq
  exact heq.symm

/-- **Midpoint code self-correction soundness**: if `0 < δ ≤ 1`, `k₂ ≥ 4 ⌈δ⁻¹⌉₊ r`,
`k₁ ≥ 8 ⌈δ⁻¹⌉₊ n k₂`, and `A : Grid n k₁ → G` passes the midpoint test with probability at least
`1 - δ / 4`, then for every shift `d : Fin n → ℤ` with `vecL1 d ≤ r`, at least a `1 - δ` fraction
of `x ∈ Grid n k₁` satisfy `x + d ∈ Grid n k₁` and `A(x + d) - A(x) = pluralityDiff A d`. -/
theorem pluralityDiff_good_card_ge {G : Type*} [AddCommGroup G] [DecidableEq G]
    {n r k₁ k₂ : ℕ} {δ : ℝ} (hδ0 : 0 < δ) (_hδ1 : δ ≤ 1)
    (hk₂ : 4 * Nat.ceil (1 / δ) * r ≤ k₂)
    (hk₁ : 8 * Nat.ceil (1 / δ) * n * k₂ ≤ k₁)
    (A : Grid n k₁ → G)
    (hpass : 1 - δ / 4 ≤ midpointPassProb k₂ A)
    {d : Fin n → ℤ} (hd : vecL1 d ≤ (r : ℤ)) :
    (1 - δ) * (Fintype.card (Grid n k₁) : ℝ) ≤
      (diffCount A d (pluralityDiff A d) : ℝ) := by
  by_cases hd0 : d = 0
  · subst hd0
    rw [pluralityDiff_zero]
    have h0 : diffCount A 0 0 = Fintype.card (Grid n k₁) := by
      rw [diffCount]
      have hfilt : (Finset.univ.filter fun x : Grid n k₁ ↦
          (if hx : inGrid k₁ (gridToInt x + 0) then
            decide (A (gridOfInt (gridToInt x + 0) hx) - A x = 0)
          else false) = true) = Finset.univ := by
        ext x
        simp only [Finset.mem_filter, Finset.mem_univ, true_and, iff_true, mem_diffFilter_iff]
        have hx0 : inGrid k₁ (gridToInt x + 0) := by
          rw [add_zero]; exact inGrid_gridToInt x
        refine ⟨hx0, ?_⟩
        have hgx : gridOfInt (gridToInt x + 0) hx0 = x := by ext i; simp [gridOfInt, gridToInt]
        rw [hgx, sub_self]
      rw [hfilt, Finset.card_univ]
    rw [h0]
    have hcard_nonneg : (0 : ℝ) ≤ (Fintype.card (Grid n k₁) : ℝ) := Nat.cast_nonneg _
    nlinarith
  have hr_pos : 1 ≤ r := by
    by_contra hr0
    have hr_eq : r = 0 := by omega
    rw [hr_eq, Nat.cast_zero] at hd
    exact hd0 (vecL1_eq_zero_iff.mp (le_antisymm hd (vecL1_nonneg d)))
  have hn_pos : 1 ≤ n := by
    by_contra hn0
    have hn_eq : n = 0 := by omega
    subst hn_eq
    exact hd0 (Subsingleton.elim d 0)
  let M : ℕ := Nat.ceil (1 / δ)
  have hM_ge : (1 / δ : ℝ) ≤ (M : ℝ) := Nat.le_ceil (1 / δ)
  have hM_pos : 1 ≤ M := Nat.ceil_pos.mpr (by positivity)
  have hMinv_le : (1 : ℝ) / (M : ℝ) ≤ δ := by
    rw [div_le_iff₀ (by positivity)]
    have := (div_le_iff₀ hδ0).mp hM_ge
    linarith
  have hk₂_pos : 1 ≤ k₂ := by
    have h4 : 4 ≤ 4 * Nat.ceil (1 / δ) * r :=
      Nat.mul_le_mul (Nat.mul_le_mul_left 4 hM_pos) hr_pos
    exact le_trans (by decide : 1 ≤ 4) (h4.trans hk₂)
  have hk₁_pos : 1 ≤ k₁ := by
    have h8 : 8 ≤ 8 * Nat.ceil (1 / δ) * n * k₂ :=
      Nat.mul_le_mul (Nat.mul_le_mul (Nat.mul_le_mul_left 8 hM_pos) hn_pos) hk₂_pos
    exact le_trans (by decide : 1 ≤ 8) (h8.trans hk₁)
  let Ω := (Grid n k₁ × Grid n k₁) × Grid n (2 * k₂)
  let N : ℝ := (Fintype.card Ω : ℝ)
  have hN_pos : 0 < N := by
    dsimp [N, Ω]
    simp only [Fintype.card_prod, card_grid]
    positivity
  let E1 : Finset Ω := Finset.univ.filter fun t ↦ midpointTriplePasses A t.1.1 t.1.2 t.2
  have hE1 : (1 - δ / 4) * N ≤ (E1.card : ℝ) :=
    (le_div_iff₀ hN_pos).mp hpass
  let shiftPerm : Equiv.Perm Ω :=
    Equiv.prodCongr (Equiv.prodCongr (gridShiftEquiv k₁ d) (gridShiftEquiv k₁ d))
      (symGridShiftEquiv k₂ d)
  let E3 : Finset Ω := Finset.univ.filter fun t ↦
    midpointTriplePasses A (shiftPerm t).1.1 (shiftPerm t).1.2 (shiftPerm t).2
  have hE3 : (1 - δ / 4) * N ≤ (E3.card : ℝ) := by
    have hcard_eq : E3.card = E1.card := by
      have hmap : E3.map shiftPerm.toEmbedding = E1 := by
        ext t
        simp only [Finset.mem_map, Equiv.toEmbedding_apply, E3, E1, Finset.mem_filter,
          Finset.mem_univ, true_and]
        exact ⟨by rintro ⟨s, hs, rfl⟩; exact hs,
          fun ht ↦ ⟨shiftPerm.symm t, by simpa using ht, shiftPerm.apply_symm_apply t⟩⟩
      rw [← hmap, Finset.card_map]
    rwa [hcard_eq]
  let E2x : Finset Ω := Finset.univ.filter fun t ↦ inGrid k₁ (midpointPartner t.1.1 t.2)
  let E2y : Finset Ω := Finset.univ.filter fun t ↦ inGrid k₁ (midpointPartner t.1.2 t.2)
  have hpartner_card : ∀ z : Grid n (2 * k₂),
      (1 - (n * k₂ : ℝ) / (k₁ + 1 : ℝ)) * (Fintype.card (Grid n k₁) : ℝ) ≤
        ((Finset.univ.filter fun x : Grid n k₁ ↦ inGrid k₁ (midpointPartner x z)).card : ℝ) := by
    intro z
    have hbij : (Finset.univ.filter fun x : Grid n k₁ ↦ inGrid k₁ (midpointPartner x z)).card =
        (Finset.univ.filter fun u : Grid n k₁ ↦ inGrid k₁ (gridToInt u + symGridToInt z)).card := by
      have hmap : (Finset.univ.filter fun x : Grid n k₁ ↦
          inGrid k₁ (midpointPartner x z)).map (gridFlipEquiv n k₁).toEmbedding =
          Finset.univ.filter fun u : Grid n k₁ ↦ inGrid k₁ (gridToInt u + symGridToInt z) := by
        ext u
        simp only [Finset.mem_map, Equiv.toEmbedding_apply, Finset.mem_filter, Finset.mem_univ,
          true_and]
        constructor
        · rintro ⟨x, hx, rfl⟩ i
          rcases hx i with ⟨hlo, hhi⟩
          change 0 ≤ (k₁ : ℤ) + symGridToInt z i - (x i : ℤ) at hlo
          change (k₁ : ℤ) + symGridToInt z i - (x i : ℤ) ≤ (k₁ : ℤ) at hhi
          change 0 ≤ ((k₁ - (x i).val : ℕ) : ℤ) + symGridToInt z i ∧
            ((k₁ - (x i).val : ℕ) : ℤ) + symGridToInt z i ≤ (k₁ : ℤ)
          have := (x i).isLt
          omega
        · intro hu
          refine ⟨gridFlipEquiv n k₁ u, ?_, (gridFlipEquiv n k₁).left_inv u⟩
          intro i
          rcases hu i with ⟨hlo, hhi⟩
          change 0 ≤ (u i : ℤ) + symGridToInt z i at hlo
          change (u i : ℤ) + symGridToInt z i ≤ (k₁ : ℤ) at hhi
          change 0 ≤ (k₁ : ℤ) + symGridToInt z i - ((k₁ - (u i).val : ℕ) : ℤ) ∧
            (k₁ : ℤ) + symGridToInt z i - ((k₁ - (u i).val : ℕ) : ℤ) ≤ (k₁ : ℤ)
          have := (u i).isLt
          omega
      rw [← hmap, Finset.card_map]
    rw [hbij]
    have hnorm_z : (vecL1 (symGridToInt z) : ℝ) ≤ (n * k₂ : ℝ) := by
      have hz_int : vecL1 (symGridToInt z) ≤ (n : ℤ) * (k₂ : ℤ) := by
        calc
          ∑ i : Fin n, |symGridToInt z i| ≤ ∑ _i : Fin n, (k₂ : ℤ) := by
            refine Finset.sum_le_sum fun i _ ↦ ?_
            rw [abs_le]
            simp only [symGridToInt]
            have := (z i).isLt
            omega
          _ = (n : ℤ) * (k₂ : ℤ) := by simp
      exact_mod_cast hz_int
    have hfrac : 1 - (n * k₂ : ℝ) / (k₁ + 1 : ℝ) ≤
        1 - (vecL1 (symGridToInt z) : ℝ) / (k₁ + 1 : ℝ) := by
      have : (vecL1 (symGridToInt z) : ℝ) / (k₁ + 1 : ℝ) ≤ (n * k₂ : ℝ) / (k₁ + 1 : ℝ) :=
        div_le_div_of_nonneg_right hnorm_z (by positivity)
      linarith
    exact (mul_le_mul_of_nonneg_right hfrac (Nat.cast_nonneg _)).trans
      (grid_shift_inGrid_card_ge n k₁ (symGridToInt z))
  have hnk2_div : (n * k₂ : ℝ) / (k₁ + 1 : ℝ) ≤ δ / 8 := by
    have hk1_ge : 8 * (M : ℝ) * (n * k₂ : ℝ) ≤ (k₁ : ℝ) := by
      have : ((8 * M * n * k₂ : ℕ) : ℝ) ≤ (k₁ : ℝ) := by exact_mod_cast hk₁
      push_cast at this
      linarith
    have h1 : (n * k₂ : ℝ) / (k₁ + 1 : ℝ) ≤ (n * k₂ : ℝ) / (8 * (M : ℝ) * (n * k₂ : ℝ)) :=
      div_le_div_of_nonneg_left (by positivity) (by positivity) (by linarith)
    have hnk2_ne : (n * k₂ : ℝ) ≠ 0 := by positivity
    have h2 : (n * k₂ : ℝ) / (8 * (M : ℝ) * (n * k₂ : ℝ)) = (1 / (M : ℝ)) / 8 := by
      field_simp [hnk2_ne]
    linarith [h1, h2, hMinv_le]
  have hE2x : (1 - δ / 8) * N ≤ (E2x.card : ℝ) := by
    let reord : Ω ≃ (Grid n (2 * k₂) × Grid n k₁) × Grid n k₁ :=
      { toFun := fun t ↦ ((t.2, t.1.1), t.1.2)
        invFun := fun p ↦ ((p.1.2, p.2), p.1.1)
        left_inv := fun ⟨⟨_, _⟩, _⟩ ↦ rfl
        right_inv := fun ⟨⟨_, _⟩, _⟩ ↦ rfl }
    let ZX : Finset (Grid n (2 * k₂) × Grid n k₁) :=
      Finset.univ.biUnion fun z : Grid n (2 * k₂) ↦
        (Finset.univ.filter fun x : Grid n k₁ ↦ inGrid k₁ (midpointPartner x z)).map
          ⟨fun x ↦ (z, x), fun x₁ x₂ h ↦ (Prod.ext_iff.mp h).2⟩
    have hZX_card : ZX.card = ∑ z : Grid n (2 * k₂),
        (Finset.univ.filter fun x : Grid n k₁ ↦ inGrid k₁ (midpointPartner x z)).card := by
      rw [Finset.card_biUnion]
      · refine Finset.sum_congr rfl fun z _ ↦ Finset.card_map _
      · intro z₁ _ z₂ _ hne
        simp only [Function.onFun, Finset.disjoint_left, Finset.mem_map]
        rintro p ⟨x₁, _, rfl⟩ ⟨x₂, _, hp₂⟩
        exact hne (Prod.ext_iff.mp hp₂).1.symm
    have hE2x_card : E2x.card = ZX.card * Fintype.card (Grid n k₁) := by
      have hmap : E2x.map reord.toEmbedding = ZX ×ˢ (Finset.univ : Finset (Grid n k₁)) := by
        ext ⟨⟨z, x⟩, y⟩
        simp only [Finset.mem_map, Equiv.toEmbedding_apply, E2x, Finset.mem_filter,
          Finset.mem_univ, true_and, Finset.mem_product, and_true, ZX, Finset.mem_biUnion, reord]
        constructor
        · rintro ⟨⟨⟨x', y'⟩, z'⟩, hx', hp⟩
          simp only [Equiv.coe_fn_mk, Prod.mk.injEq] at hp
          rcases hp with ⟨⟨rfl, rfl⟩, rfl⟩
          exact ⟨z', ⟨x', hx', rfl⟩⟩
        · rintro ⟨z', ⟨x', hx', hp⟩⟩
          change (z', x') = (z, x) at hp
          rcases Prod.ext_iff.mp hp with ⟨rfl, rfl⟩
          exact ⟨((x', y), z'), hx', rfl⟩
      rw [← Finset.card_map reord.toEmbedding, hmap, Finset.card_product, Finset.card_univ]
    rw [hE2x_card, hZX_card, Nat.cast_mul, Nat.cast_sum]
    have hsum_ge : (∑ _z : Grid n (2 * k₂),
        (1 - δ / 8) * (Fintype.card (Grid n k₁) : ℝ)) ≤
        ∑ z : Grid n (2 * k₂),
          ((Finset.univ.filter fun x : Grid n k₁ ↦ inGrid k₁ (midpointPartner x z)).card : ℝ) := by
      refine Finset.sum_le_sum fun z _ ↦ ?_
      have h1 : 1 - δ / 8 ≤ 1 - (n * k₂ : ℝ) / (k₁ + 1 : ℝ) := by linarith [hnk2_div]
      exact (mul_le_mul_of_nonneg_right h1 (Nat.cast_nonneg _)).trans (hpartner_card z)
    rw [Finset.sum_const, Finset.card_univ, nsmul_eq_mul] at hsum_ge
    have hmul := mul_le_mul_of_nonneg_right hsum_ge
      (Nat.cast_nonneg (Fintype.card (Grid n k₁)))
    have hN_eq : N = (Fintype.card (Grid n (2 * k₂)) : ℝ) *
        (Fintype.card (Grid n k₁) : ℝ) * (Fintype.card (Grid n k₁) : ℝ) := by
      dsimp [N, Ω]
      rw [Fintype.card_prod, Fintype.card_prod]
      push_cast
      ring
    nlinarith [hmul, hN_eq]
  have hE2y : (1 - δ / 8) * N ≤ (E2y.card : ℝ) := by
    let sw : Equiv.Perm Ω :=
      { toFun := fun t ↦ ((t.1.2, t.1.1), t.2)
        invFun := fun t ↦ ((t.1.2, t.1.1), t.2)
        left_inv := fun ⟨⟨_, _⟩, _⟩ ↦ rfl
        right_inv := fun ⟨⟨_, _⟩, _⟩ ↦ rfl }
    have hmap : E2y.map sw.toEmbedding = E2x := by
      ext ⟨⟨x, y⟩, z⟩
      simp [E2x, E2y, sw]
    have hcard_eq : E2y.card = E2x.card := by
      rw [← Finset.card_map sw.toEmbedding, hmap]
    rwa [hcard_eq]
  let E4x : Finset Ω := Finset.univ.filter fun t ↦ inGrid k₁ (gridToInt t.1.1 + d)
  let E4y : Finset Ω := Finset.univ.filter fun t ↦ inGrid k₁ (gridToInt t.1.2 + d)
  let E4z : Finset Ω := Finset.univ.filter fun t ↦ inSymGrid k₂ (symGridToInt t.2 + d)
  have hrd_k1 : (vecL1 d : ℝ) / (k₁ + 1 : ℝ) ≤ δ / 16 := by
    have hdR : (vecL1 d : ℝ) ≤ (r : ℝ) := by exact_mod_cast hd
    have hk1_ge : 16 * (M : ℝ) * (r : ℝ) ≤ (k₁ + 1 : ℝ) := by
      have h16 : 16 * M * r ≤ k₁ := by
        have hMn : 1 ≤ M * n := Nat.mul_pos hM_pos hn_pos
        nlinarith [hk₁, hk₂]
      have hR : ((16 * M * r : ℕ) : ℝ) ≤ (k₁ : ℝ) := by exact_mod_cast h16
      push_cast at hR
      linarith
    have h1 : (vecL1 d : ℝ) / (k₁ + 1 : ℝ) ≤ (r : ℝ) / (16 * (M : ℝ) * (r : ℝ)) := by
      calc
        (vecL1 d : ℝ) / (k₁ + 1 : ℝ) ≤ (r : ℝ) / (k₁ + 1 : ℝ) :=
          div_le_div_of_nonneg_right hdR (by positivity)
        _ ≤ (r : ℝ) / (16 * (M : ℝ) * (r : ℝ)) :=
          div_le_div_of_nonneg_left (by positivity) (by positivity) hk1_ge
    have hr_ne : (r : ℝ) ≠ 0 := by positivity
    have h2 : (r : ℝ) / (16 * (M : ℝ) * (r : ℝ)) = (1 / (M : ℝ)) / 16 := by field_simp [hr_ne]
    linarith [h1, h2, hMinv_le]
  have hrd_k2 : (vecL1 d : ℝ) / (2 * (k₂ : ℝ) + 1) ≤ δ / 8 := by
    have hdR : (vecL1 d : ℝ) ≤ (r : ℝ) := by exact_mod_cast hd
    have hk2_ge : 8 * (M : ℝ) * (r : ℝ) ≤ 2 * (k₂ : ℝ) := by
      have : ((4 * M * r : ℕ) : ℝ) ≤ (k₂ : ℝ) := by exact_mod_cast hk₂
      push_cast at this
      linarith
    have h1 : (vecL1 d : ℝ) / (2 * (k₂ : ℝ) + 1) ≤ (r : ℝ) / (8 * (M : ℝ) * (r : ℝ)) := by
      calc
        (vecL1 d : ℝ) / (2 * (k₂ : ℝ) + 1) ≤ (r : ℝ) / (2 * (k₂ : ℝ) + 1) :=
          div_le_div_of_nonneg_right hdR (by positivity)
        _ ≤ (r : ℝ) / (8 * (M : ℝ) * (r : ℝ)) :=
          div_le_div_of_nonneg_left (by positivity) (by positivity) (by linarith)
    have hr_ne : (r : ℝ) ≠ 0 := by positivity
    have h2 : (r : ℝ) / (8 * (M : ℝ) * (r : ℝ)) = (1 / (M : ℝ)) / 8 := by field_simp [hr_ne]
    linarith [h1, h2, hMinv_le]
  have hE4x : (1 - δ / 16) * N ≤ (E4x.card : ℝ) := by
    have heq : E4x = (((Finset.univ.filter fun x : Grid n k₁ ↦ inGrid k₁ (gridToInt x + d)) ×ˢ
        (Finset.univ : Finset (Grid n k₁))) ×ˢ (Finset.univ : Finset (Grid n (2 * k₂)))) := by
      ext ⟨⟨x, y⟩, z⟩
      dsimp only [E4x]
      rw [Finset.mem_filter, Finset.mem_product, Finset.mem_product, Finset.mem_filter]
      simp
    rw [heq, Finset.card_product, Finset.card_product, Finset.card_univ, Finset.card_univ,
      Nat.cast_mul, Nat.cast_mul]
    have hbase := grid_shift_inGrid_card_ge n k₁ d
    have h1 : 1 - δ / 16 ≤ 1 - (vecL1 d : ℝ) / (k₁ + 1 : ℝ) := by linarith [hrd_k1]
    have h2 := (mul_le_mul_of_nonneg_right h1 (Nat.cast_nonneg _)).trans hbase
    have hmul := mul_le_mul_of_nonneg_right
      (mul_le_mul_of_nonneg_right h2 (Nat.cast_nonneg (Fintype.card (Grid n k₁))))
      (Nat.cast_nonneg (Fintype.card (Grid n (2 * k₂))))
    have hN_eq : N = (Fintype.card (Grid n k₁) : ℝ) *
        (Fintype.card (Grid n k₁) : ℝ) * (Fintype.card (Grid n (2 * k₂)) : ℝ) := by
      dsimp [N, Ω]; rw [Fintype.card_prod, Fintype.card_prod]; push_cast; ring
    nlinarith [hmul, hN_eq]
  have hE4y : (1 - δ / 16) * N ≤ (E4y.card : ℝ) := by
    let sw : Equiv.Perm Ω :=
      { toFun := fun t ↦ ((t.1.2, t.1.1), t.2)
        invFun := fun t ↦ ((t.1.2, t.1.1), t.2)
        left_inv := fun ⟨⟨_, _⟩, _⟩ ↦ rfl
        right_inv := fun ⟨⟨_, _⟩, _⟩ ↦ rfl }
    have hmap : E4y.map sw.toEmbedding = E4x := by ext ⟨⟨x, y⟩, z⟩; simp [E4x, E4y, sw]
    rw [← Finset.card_map sw.toEmbedding, hmap]
    exact hE4x
  have hE4z : (1 - δ / 8) * N ≤ (E4z.card : ℝ) := by
    have hsym_eq : (Finset.univ.filter fun z : Grid n (2 * k₂) ↦
        inSymGrid k₂ (symGridToInt z + d)) =
        Finset.univ.filter fun z : Grid n (2 * k₂) ↦ inGrid (2 * k₂) (gridToInt z + d) := by
      ext z
      rw [Finset.mem_filter, Finset.mem_filter]
      simp only [Finset.mem_univ, true_and, inSymGrid, inGrid, symGridToInt, gridToInt,
        Pi.add_apply]
      exact ⟨fun h i ↦ by have := h i; omega, fun h i ↦ by have := h i; omega⟩
    have heq : E4z = (Finset.univ : Finset (Grid n k₁ × Grid n k₁)) ×ˢ
        (Finset.univ.filter fun z : Grid n (2 * k₂) ↦ inSymGrid k₂ (symGridToInt z + d)) := by
      ext ⟨⟨x, y⟩, z⟩
      dsimp only [E4z]
      rw [Finset.mem_filter, Finset.mem_product, Finset.mem_filter]
      simp
    rw [heq, Finset.card_product, Finset.card_univ, hsym_eq, Nat.cast_mul]
    have hbase := grid_shift_inGrid_card_ge n (2 * k₂) d
    have hcast : (((2 * k₂ : ℕ) : ℝ) + 1) = 2 * (k₂ : ℝ) + 1 := by push_cast; ring
    rw [hcast] at hbase
    have h1 : 1 - δ / 8 ≤ 1 - (vecL1 d : ℝ) / (2 * (k₂ : ℝ) + 1) := by linarith [hrd_k2]
    have h2 := (mul_le_mul_of_nonneg_right h1 (Nat.cast_nonneg _)).trans hbase
    have hmul := mul_le_mul_of_nonneg_left h2
      (Nat.cast_nonneg (Fintype.card (Grid n k₁ × Grid n k₁)))
    have hN_eq : N = (Fintype.card (Grid n k₁ × Grid n k₁) : ℝ) *
        (Fintype.card (Grid n (2 * k₂)) : ℝ) := by
      dsimp [N, Ω]; rw [Fintype.card_prod]; push_cast; rfl
    nlinarith [hmul, hN_eq]
  let Egood : Finset Ω := E1 ∩ E2x ∩ E2y ∩ E3 ∩ E4x ∩ E4y ∩ E4z
  have hunion_bound : ∀ A₁ A₂ : Finset Ω,
      ((A₁.card : ℝ) + (A₂.card : ℝ) - N) ≤ ((A₁ ∩ A₂).card : ℝ) := by
    intro A₁ A₂
    have hu : ((A₁ ∪ A₂).card : ℝ) ≤ N := by
      dsimp [N]
      exact_mod_cast Finset.card_le_univ _
    have hiu : ((A₁ ∪ A₂).card : ℝ) + ((A₁ ∩ A₂).card : ℝ) = (A₁.card : ℝ) + (A₂.card : ℝ) := by
      exact_mod_cast Finset.card_union_add_card_inter A₁ A₂
    linarith
  have hEgood : (1 - δ) * N ≤ (Egood.card : ℝ) := by
    have h12 := hunion_bound E1 E2x
    have h123 := hunion_bound (E1 ∩ E2x) E2y
    have h1234 := hunion_bound (E1 ∩ E2x ∩ E2y) E3
    have h12345 := hunion_bound (E1 ∩ E2x ∩ E2y ∩ E3) E4x
    have h123456 := hunion_bound (E1 ∩ E2x ∩ E2y ∩ E3 ∩ E4x) E4y
    have h1234567 := hunion_bound (E1 ∩ E2x ∩ E2y ∩ E3 ∩ E4x ∩ E4y) E4z
    dsimp [Egood]
    linarith [hE1, hE2x, hE2y, hE3, hE4x, hE4y, hE4z,
      h12, h123, h1234, h12345, h123456, h1234567]
  have hEgood_imp : ∀ t ∈ Egood,
      ∃ (hx : inGrid k₁ (gridToInt t.1.1 + d)) (hy : inGrid k₁ (gridToInt t.1.2 + d)),
        A (gridOfInt (gridToInt t.1.1 + d) hx) - A t.1.1 =
          A (gridOfInt (gridToInt t.1.2 + d) hy) - A t.1.2 := by
    rintro ⟨⟨x₁, y₁⟩, z⟩ ht
    simp only [Egood, Finset.mem_inter, E1, E2x, E2y, E3, E4x, E4y, E4z,
      Finset.mem_filter, Finset.mem_univ, true_and] at ht
    rcases ht with ⟨⟨⟨⟨⟨⟨hp1, hx2⟩, hy2⟩, hp3⟩, hx1d⟩, hy1d⟩, hzd⟩
    refine ⟨hx1d, hy1d, ?_⟩
    have heq1 := hp1 hx2 hy2
    have hsh_x1 : (shiftPerm ((x₁, y₁), z)).1.1 = gridOfInt (gridToInt x₁ + d) hx1d :=
      gridShiftEquiv_eq_gridOfInt hx1d
    have hsh_y1 : (shiftPerm ((x₁, y₁), z)).1.2 = gridOfInt (gridToInt y₁ + d) hy1d :=
      gridShiftEquiv_eq_gridOfInt hy1d
    have hsh_z : symGridToInt (shiftPerm ((x₁, y₁), z)).2 = symGridToInt z + d :=
      symGridToInt_symGridShiftEquiv hzd
    have hpart_x : midpointPartner (shiftPerm ((x₁, y₁), z)).1.1 (shiftPerm ((x₁, y₁), z)).2 =
        midpointPartner x₁ z := by
      ext i
      rw [midpointPartner, hsh_z, hsh_x1, gridToInt_gridOfInt]
      simp only [midpointPartner, Pi.add_apply]
      ring
    have hpart_y : midpointPartner (shiftPerm ((x₁, y₁), z)).1.2 (shiftPerm ((x₁, y₁), z)).2 =
        midpointPartner y₁ z := by
      ext i
      rw [midpointPartner, hsh_z, hsh_y1, gridToInt_gridOfInt]
      simp only [midpointPartner, Pi.add_apply]
      ring
    have hx2' : inGrid k₁
        (midpointPartner (shiftPerm ((x₁, y₁), z)).1.1 (shiftPerm ((x₁, y₁), z)).2) := by
      rwa [hpart_x]
    have hy2' : inGrid k₁
        (midpointPartner (shiftPerm ((x₁, y₁), z)).1.2 (shiftPerm ((x₁, y₁), z)).2) := by
      rwa [hpart_y]
    have heq2 := hp3 hx2' hy2'
    have hg_x2 : gridOfInt (midpointPartner (shiftPerm ((x₁, y₁), z)).1.1
        (shiftPerm ((x₁, y₁), z)).2) hx2' = gridOfInt (midpointPartner x₁ z) hx2 := by
      ext i; simp [gridOfInt, hpart_x]
    have hg_y2 : gridOfInt (midpointPartner (shiftPerm ((x₁, y₁), z)).1.2
        (shiftPerm ((x₁, y₁), z)).2) hy2' = gridOfInt (midpointPartner y₁ z) hy2 := by
      ext i; simp [gridOfInt, hpart_y]
    rw [hg_x2, hg_y2, hsh_x1, hsh_y1] at heq2
    dsimp only
    have hsub := congrArg₂ (· - ·) heq2 heq1
    abel_nf at hsub ⊢
    exact hsub
  have hfiber_bound : Egood.card ≤
      diffCount A d (pluralityDiff A d) * Fintype.card (Grid n k₁ × Grid n (2 * k₂)) := by
    let projYZ : Ω → Grid n k₁ × Grid n (2 * k₂) := fun t ↦ (t.1.2, t.2)
    have hfib : Egood.card = ∑ yz : Grid n k₁ × Grid n (2 * k₂),
        (Egood.filter fun t ↦ projYZ t = yz).card := by
      rw [← Finset.card_biUnion]
      · congr 1; ext t; simp [projYZ]
      · intro a _ b _ hab
        simp only [Function.onFun, Finset.disjoint_left, Finset.mem_filter]
        exact fun t hta htb ↦ hab (hta.2.symm.trans htb.2)
    rw [hfib]
    calc
      ∑ yz : Grid n k₁ × Grid n (2 * k₂), (Egood.filter fun t ↦ projYZ t = yz).card
          ≤ ∑ _yz : Grid n k₁ × Grid n (2 * k₂), diffCount A d (pluralityDiff A d) := by
            refine Finset.sum_le_sum fun yz _ ↦ ?_
            rcases yz with ⟨y₁, z⟩
            by_cases hy : inGrid k₁ (gridToInt y₁ + d)
            · let g_y : G := A (gridOfInt (gridToInt y₁ + d) hy) - A y₁
              refine le_trans ?_ (diffCount_le_pluralityDiff A d g_y)
              let embX : Grid n k₁ ↪ Ω :=
                ⟨fun x₁ ↦ ((x₁, y₁), z), fun a b hab ↦ (Prod.ext_iff.mp (Prod.ext_iff.mp hab).1).1⟩
              have hsub : Egood.filter (fun t ↦ projYZ t = (y₁, z)) ⊆
                  (Finset.univ.filter fun x₁ : Grid n k₁ ↦
                    (if hx : inGrid k₁ (gridToInt x₁ + d) then
                      decide (A (gridOfInt (gridToInt x₁ + d) hx) - A x₁ = g_y)
                    else false) = true).map embX := by
                rintro ⟨⟨x₁, y'⟩, z'⟩ ht
                simp only [Finset.mem_filter, projYZ, Prod.mk.injEq] at ht
                rcases ht with ⟨ht_good, hy', hz'⟩
                subst hy' hz'
                rcases hEgood_imp ((x₁, y'), z') ht_good with ⟨hx, _, heq⟩
                simp only [Finset.mem_map, Finset.mem_filter, Finset.mem_univ, true_and,
                  mem_diffFilter_iff, embX]
                exact ⟨x₁, ⟨hx, heq⟩, rfl⟩
              exact (Finset.card_le_card hsub).trans (by rw [Finset.card_map]; rfl)
            · have hemp : Egood.filter (fun t ↦ projYZ t = (y₁, z)) = ∅ := by
                ext ⟨⟨x₁, y'⟩, z'⟩
                simp only [Finset.mem_filter, projYZ, Prod.mk.injEq, Finset.notMem_empty,
                  iff_false, not_and]
                rintro ht_good hy' hz'
                subst hy' hz'
                rcases hEgood_imp ((x₁, y'), z') ht_good with ⟨_, hy'', _⟩
                exact hy hy''
              rw [hemp, Finset.card_empty]
              exact Nat.zero_le _
      _ = diffCount A d (pluralityDiff A d) * Fintype.card (Grid n k₁ × Grid n (2 * k₂)) := by
            rw [Finset.sum_const, Finset.card_univ, smul_eq_mul, mul_comm]
  have hfibR : (Egood.card : ℝ) ≤
      (diffCount A d (pluralityDiff A d) : ℝ) *
        (Fintype.card (Grid n k₁ × Grid n (2 * k₂)) : ℝ) := by
    exact_mod_cast hfiber_bound
  have hYZ_pos : (0 : ℝ) < (Fintype.card (Grid n k₁ × Grid n (2 * k₂)) : ℝ) := by
    rw [Fintype.card_prod, card_grid, card_grid]
    positivity
  have hN_split : N = (Fintype.card (Grid n k₁) : ℝ) *
      (Fintype.card (Grid n k₁ × Grid n (2 * k₂)) : ℝ) := by
    dsimp [N, Ω]
    rw [Fintype.card_prod, Fintype.card_prod, Fintype.card_prod]
    push_cast
    ring
  have hcomb : (1 - δ) * (Fintype.card (Grid n k₁) : ℝ) *
      (Fintype.card (Grid n k₁ × Grid n (2 * k₂)) : ℝ) ≤
      (diffCount A d (pluralityDiff A d) : ℝ) *
      (Fintype.card (Grid n k₁ × Grid n (2 * k₂)) : ℝ) := by
    nlinarith [hEgood, hfibR, hN_split]
  exact le_of_mul_le_mul_right hcomb hYZ_pos

/-- **Additivity of `pluralityDiff`**: when `0 < δ ≤ 1 / 4`, `k₂ ≥ 4 ⌈δ⁻¹⌉₊ r`,
`k₁ ≥ 8 ⌈δ⁻¹⌉₊ n k₂`, and the midpoint test passes with probability at least `1 - δ / 4`,
`pluralityDiff A` satisfies `B(d₁) + B(d₂) = B(d₃)` whenever `d₁ + d₂ = d₃` and
`‖d₁‖₁, ‖d₂‖₁, ‖d₃‖₁ ≤ r`. -/
theorem pluralityDiff_add {G : Type*} [AddCommGroup G] [DecidableEq G]
    {n r k₁ k₂ : ℕ} {δ : ℝ} (hδ0 : 0 < δ) (hδ4 : δ ≤ 1 / 4)
    (hk₂ : 4 * Nat.ceil (1 / δ) * r ≤ k₂)
    (hk₁ : 8 * Nat.ceil (1 / δ) * n * k₂ ≤ k₁)
    (A : Grid n k₁ → G)
    (hpass : 1 - δ / 4 ≤ midpointPassProb k₂ A)
    {d₁ d₂ d₃ : Fin n → ℤ} (hsum : d₁ + d₂ = d₃)
    (hd₁ : vecL1 d₁ ≤ (r : ℤ)) (hd₂ : vecL1 d₂ ≤ (r : ℤ)) (hd₃ : vecL1 d₃ ≤ (r : ℤ)) :
    pluralityDiff A d₁ + pluralityDiff A d₂ = pluralityDiff A d₃ := by
  have hδ1 : δ ≤ 1 := by linarith
  let S1 : Finset (Grid n k₁) := Finset.univ.filter fun x ↦
    (if hx : inGrid k₁ (gridToInt x + d₁) then
      decide (A (gridOfInt (gridToInt x + d₁) hx) - A x = pluralityDiff A d₁)
    else false) = true
  let S2_raw : Finset (Grid n k₁) := Finset.univ.filter fun y ↦
    (if hy : inGrid k₁ (gridToInt y + d₂) then
      decide (A (gridOfInt (gridToInt y + d₂) hy) - A y = pluralityDiff A d₂)
    else false) = true
  let S2 : Finset (Grid n k₁) := Finset.univ.filter fun x ↦ gridShiftEquiv k₁ d₁ x ∈ S2_raw
  let S3 : Finset (Grid n k₁) := Finset.univ.filter fun x ↦
    (if hx : inGrid k₁ (gridToInt x + d₃) then
      decide (A (gridOfInt (gridToInt x + d₃) hx) - A x = pluralityDiff A d₃)
    else false) = true
  let K : ℝ := (Fintype.card (Grid n k₁) : ℝ)
  have hK_pos : 0 < K := by dsimp [K]; rw [card_grid]; positivity
  have h1 : (3 / 4 : ℝ) * K ≤ (S1.card : ℝ) := by
    have := pluralityDiff_good_card_ge hδ0 hδ1 hk₂ hk₁ A hpass hd₁
    have h1' : (3 / 4 : ℝ) ≤ 1 - δ := by linarith
    exact (mul_le_mul_of_nonneg_right h1' hK_pos.le).trans this
  have h3 : (3 / 4 : ℝ) * K ≤ (S3.card : ℝ) := by
    have := pluralityDiff_good_card_ge hδ0 hδ1 hk₂ hk₁ A hpass hd₃
    have h1' : (3 / 4 : ℝ) ≤ 1 - δ := by linarith
    exact (mul_le_mul_of_nonneg_right h1' hK_pos.le).trans this
  have h2_card : S2.card = S2_raw.card := by
    have hmap : S2.map (gridShiftEquiv k₁ d₁).toEmbedding = S2_raw := by
      ext y
      simp only [Finset.mem_map, Equiv.toEmbedding_apply, S2, Finset.mem_filter, Finset.mem_univ,
        true_and]
      exact ⟨by rintro ⟨x, hx, rfl⟩; exact hx,
        fun hy ↦ ⟨(gridShiftEquiv k₁ d₁).symm y, by simpa using hy,
          (gridShiftEquiv k₁ d₁).apply_symm_apply y⟩⟩
    rw [← hmap, Finset.card_map]
  have h2 : (3 / 4 : ℝ) * K ≤ (S2.card : ℝ) := by
    rw [h2_card]
    have := pluralityDiff_good_card_ge hδ0 hδ1 hk₂ hk₁ A hpass hd₂
    have h1' : (3 / 4 : ℝ) ≤ 1 - δ := by linarith
    exact (mul_le_mul_of_nonneg_right h1' hK_pos.le).trans this
  have hinter_pos : 0 < ((S1 ∩ S2 ∩ S3).card : ℝ) := by
    have hu12 : ((S1 ∪ S2).card : ℝ) ≤ K := by dsimp [K]; exact_mod_cast Finset.card_le_univ _
    have hiu12 : ((S1 ∪ S2).card : ℝ) + ((S1 ∩ S2).card : ℝ) = (S1.card : ℝ) + (S2.card : ℝ) := by
      exact_mod_cast Finset.card_union_add_card_inter S1 S2
    have hu123 : (((S1 ∩ S2) ∪ S3).card : ℝ) ≤ K := by
      dsimp [K]
      exact_mod_cast Finset.card_le_univ _
    have hiu123 : (((S1 ∩ S2) ∪ S3).card : ℝ) + ((S1 ∩ S2 ∩ S3).card : ℝ) =
        ((S1 ∩ S2).card : ℝ) + (S3.card : ℝ) := by
      exact_mod_cast Finset.card_union_add_card_inter (S1 ∩ S2) S3
    linarith
  have hne : (S1 ∩ S2 ∩ S3).Nonempty := by
    rw [← Finset.ne_empty_iff_nonempty]
    intro hemp
    rw [hemp, Finset.card_empty, Nat.cast_zero] at hinter_pos
    exact lt_irrefl 0 hinter_pos
  obtain ⟨x, hx_mem⟩ := hne
  simp only [Finset.mem_inter, S1, S2, S2_raw, S3, Finset.mem_filter, Finset.mem_univ,
    true_and, mem_diffFilter_iff] at hx_mem
  rcases hx_mem with ⟨⟨⟨hx1, heq1⟩, ⟨hx2, heq2⟩⟩, ⟨hx3, heq3⟩⟩
  have hsh : gridShiftEquiv k₁ d₁ x = gridOfInt (gridToInt x + d₁) hx1 :=
    gridShiftEquiv_eq_gridOfInt hx1
  have hpt_eq : gridOfInt (gridToInt (gridShiftEquiv k₁ d₁ x) + d₂) hx2 =
      gridOfInt (gridToInt x + d₃) hx3 := by
    ext i
    have hgi := congrFun (gridToInt_gridOfInt (gridToInt x + d₁) hx1) i
    have hsum_i := congrFun hsum i
    simp only [gridOfInt, hsh, Pi.add_apply] at hgi hsum_i ⊢
    omega
  rw [hpt_eq, hsh] at heq2
  rw [← heq1, ← heq2, ← heq3]
  abel

/-- **`ℤ`-linearity of `pluralityDiff`**: when `0 < δ ≤ 1 / 4`, `k₂ ≥ 4 ⌈δ⁻¹⌉₊ r`,
`k₁ ≥ 8 ⌈δ⁻¹⌉₊ n k₂`, and the midpoint test passes with probability at least `1 - δ / 4`, for
every `d : Fin n → ℤ` with `vecL1 d ≤ r`,
`pluralityDiff A d = ∑ i, d i • pluralityDiff A (Pi.single i 1)`. -/
theorem pluralityDiff_eq_sum_zsmul {G : Type*} [AddCommGroup G] [DecidableEq G]
    {n r k₁ k₂ : ℕ} {δ : ℝ} (hδ0 : 0 < δ) (hδ4 : δ ≤ 1 / 4)
    (hk₂ : 4 * Nat.ceil (1 / δ) * r ≤ k₂)
    (hk₁ : 8 * Nat.ceil (1 / δ) * n * k₂ ≤ k₁)
    (A : Grid n k₁ → G)
    (hpass : 1 - δ / 4 ≤ midpointPassProb k₂ A) :
    ∀ {d : Fin n → ℤ}, vecL1 d ≤ (r : ℤ) →
      pluralityDiff A d = ∑ i : Fin n, d i • pluralityDiff A (Pi.single i 1) := by
  have hind : ∀ m : ℕ, ∀ d : Fin n → ℤ, vecL1 d = (m : ℤ) → (m : ℤ) ≤ (r : ℤ) →
      pluralityDiff A d = ∑ i : Fin n, d i • pluralityDiff A (Pi.single i 1) := by
    intro m
    induction m with
    | zero =>
      intro d hd0 _
      have hdz : d = 0 := vecL1_eq_zero_iff.mp (by simpa using hd0)
      subst hdz
      simp
    | succ m ih =>
      intro d hdm hmr
      have hd_ne : d ≠ 0 := by
        intro h0
        rw [h0, vecL1_eq_zero_iff.mpr rfl] at hdm
        omega
      obtain ⟨i₀, hi₀⟩ := Function.ne_iff.mp hd_ne
      let stdE : Fin n → (Fin n → ℤ) := fun j ↦ Pi.single j (1 : ℤ)
      have he_norm : ∀ j : Fin n, vecL1 (stdE j) = 1 := by
        intro j
        simp only [vecL1, stdE]
        rw [Finset.sum_eq_single j]
        · simp
        · intro c _ hcj; simp [Pi.single_eq_of_ne hcj]
        · intro h; exact absurd (Finset.mem_univ j) h
      have hne_norm : ∀ j : Fin n, vecL1 (-stdE j) = 1 := by
        intro j
        simp only [vecL1, Pi.neg_apply, abs_neg]
        exact he_norm j
      have hr1 : (1 : ℤ) ≤ (r : ℤ) := by omega
      rcases lt_or_gt_of_ne hi₀ with hneg | hpos
      · change d i₀ < 0 at hneg
        let d' : Fin n → ℤ := d + stdE i₀
        have hd'_norm : vecL1 d' = (m : ℤ) := by
          simp only [vecL1, d'] at hdm ⊢
          rw [← Finset.add_sum_erase _ _ (Finset.mem_univ i₀)] at hdm ⊢
          have hrest : ∑ x ∈ Finset.univ.erase i₀, |(d + stdE i₀) x| =
              ∑ x ∈ Finset.univ.erase i₀, |d x| :=
            Finset.sum_congr rfl fun x hx ↦ by
              simp [stdE, Pi.single_eq_of_ne (Finset.ne_of_mem_erase hx)]
          rw [hrest]; simp only [stdE, Pi.add_apply, Pi.single_eq_same]
          rw [abs_of_neg hneg] at hdm; rw [abs_of_nonpos (by omega)]; omega
        have hdecomp : (-stdE i₀) + d' = d := by ext j; simp [d']
        have hneg_e : pluralityDiff A (-stdE i₀) = -pluralityDiff A (stdE i₀) := by
          have h0 := pluralityDiff_add hδ0 hδ4 hk₂ hk₁ A hpass (neg_add_cancel (stdE i₀))
            ((hne_norm i₀).le.trans hr1) ((he_norm i₀).le.trans hr1)
            (by rw [vecL1_eq_zero_iff.mpr rfl]; positivity)
          rw [pluralityDiff_zero] at h0; exact eq_neg_of_add_eq_zero_left h0
        have hstep := pluralityDiff_add hδ0 hδ4 hk₂ hk₁ A hpass hdecomp
          ((hne_norm i₀).le.trans hr1) (by omega) (by omega)
        change pluralityDiff A d = ∑ i : Fin n, d i • pluralityDiff A (stdE i)
        have hih : pluralityDiff A d' = ∑ i : Fin n, d' i • pluralityDiff A (stdE i) :=
          ih d' hd'_norm (by omega)
        rw [← hstep, hneg_e, hih, ← Finset.add_sum_erase _ _ (Finset.mem_univ i₀),
          ← Finset.add_sum_erase _ _ (Finset.mem_univ i₀)]
        have hrest : ∑ x ∈ Finset.univ.erase i₀, d' x • pluralityDiff A (stdE x) =
            ∑ x ∈ Finset.univ.erase i₀, d x • pluralityDiff A (stdE x) :=
          Finset.sum_congr rfl fun x hx ↦ by
            simp [d', stdE, Pi.single_eq_of_ne (Finset.ne_of_mem_erase hx)]
        rw [hrest, ← add_assoc]; congr 1
        simp only [d', stdE, Pi.add_apply, Pi.single_eq_same, add_zsmul, one_zsmul]; abel
      · change 0 < d i₀ at hpos
        let d' : Fin n → ℤ := d - stdE i₀
        have hd'_norm : vecL1 d' = (m : ℤ) := by
          simp only [vecL1, d'] at hdm ⊢
          rw [← Finset.add_sum_erase _ _ (Finset.mem_univ i₀)] at hdm ⊢
          have hrest : ∑ x ∈ Finset.univ.erase i₀, |(d - stdE i₀) x| =
              ∑ x ∈ Finset.univ.erase i₀, |d x| :=
            Finset.sum_congr rfl fun x hx ↦ by
              simp [stdE, Pi.single_eq_of_ne (Finset.ne_of_mem_erase hx)]
          rw [hrest]; simp only [stdE, Pi.sub_apply, Pi.single_eq_same]
          rw [abs_of_pos hpos] at hdm; rw [abs_of_nonneg (by omega)]; omega
        have hdecomp : stdE i₀ + d' = d := by ext j; simp [d']
        have hstep := pluralityDiff_add hδ0 hδ4 hk₂ hk₁ A hpass hdecomp
          ((he_norm i₀).le.trans hr1) (by omega) (by omega)
        change pluralityDiff A d = ∑ i : Fin n, d i • pluralityDiff A (stdE i)
        have hih : pluralityDiff A d' = ∑ i : Fin n, d' i • pluralityDiff A (stdE i) :=
          ih d' hd'_norm (by omega)
        rw [← hstep, hih, ← Finset.add_sum_erase _ _ (Finset.mem_univ i₀),
          ← Finset.add_sum_erase _ _ (Finset.mem_univ i₀)]
        have hrest : ∑ x ∈ Finset.univ.erase i₀, d' x • pluralityDiff A (stdE x) =
            ∑ x ∈ Finset.univ.erase i₀, d x • pluralityDiff A (stdE x) :=
          Finset.sum_congr rfl fun x hx ↦ by
            simp [d', stdE, Pi.single_eq_of_ne (Finset.ne_of_mem_erase hx)]
        rw [hrest, ← add_assoc]; congr 1
        simp only [d', stdE, Pi.sub_apply, Pi.single_eq_same, sub_zsmul, one_zsmul]; abel
  intro d hd
  have hm : vecL1 d = ((vecL1 d).toNat : ℤ) := (Int.toNat_of_nonneg (vecL1_nonneg d)).symm
  exact hind (vecL1 d).toNat d hm (hm ▸ hd)

end MidpointTesterAndDecoder

section LinearConstraintTest

/-- Conditional row-consistency pass probability for row `i : Fin m`: fraction of valid points
`x ∈ Grid d k₁` (with `x + M i ∈ Grid d k₁`) satisfying `α i + A x = A (x + M i)` (equal to `1`
if the valid set is empty). -/
@[expose]
noncomputable def rowConsistencyProb {G : Type*} [AddCommGroup G] [DecidableEq G] {m d k₁ : ℕ}
    (M : _root_.Matrix (Fin m) (Fin d) ℤ) (α : Fin m → G) (A : Grid d k₁ → G) (i : Fin m) : ℝ :=
  let valid : Finset (Grid d k₁) :=
    Finset.univ.filter fun x : Grid d k₁ ↦ inGrid k₁ (gridToInt x + M i)
  if valid.card = 0 then 1
  else
    ((valid.filter fun x ↦
      if hx : inGrid k₁ (gridToInt x + M i) then
        decide (α i + A x = A (gridOfInt (gridToInt x + M i) hx))
      else false).card : ℝ) / (valid.card : ℝ)

/-- Combined acceptance probability of the *linear test* (`1/2` midpoint test on `A`, `1/2` uniform
row-consistency test over `i : Fin m`; equal to `midpointPassProb` when `m = 0`). -/
@[expose]
noncomputable def linearTestPassProb {G : Type*} [AddCommGroup G] [DecidableEq G]
    {m d k₁ : ℕ} (k₂ : ℕ) (M : _root_.Matrix (Fin m) (Fin d) ℤ) (α : Fin m → G)
    (A : Grid d k₁ → G) : ℝ :=
  if m = 0 then
    midpointPassProb k₂ A
  else
    (1 / 2 : ℝ) * midpointPassProb k₂ A +
      (1 / 2 : ℝ) * ((∑ i : Fin m, rowConsistencyProb M α A i) / (m : ℝ))

/-- Completeness of the linear test: if `α i = ∑ j, M i j • g j` for all `i : Fin m` and `A` is an
affine codeword encoding `g`, then `linearTestPassProb k₂ M α A = 1`. -/
theorem linearTestPassProb_eq_one_of_affine {G : Type*} [AddCommGroup G] [DecidableEq G]
    {m d k₁ : ℕ} (k₂ : ℕ) (M : _root_.Matrix (Fin m) (Fin d) ℤ) (g : Fin d → G) (g₀ : G) :
    linearTestPassProb k₂ M (fun i ↦ ∑ j : Fin d, M i j • g j)
      (affineCodeword k₁ g g₀) = 1 := by
  unfold linearTestPassProb
  rw [midpointPassProb_affine_eq_one]
  split_ifs with hm0
  · rfl
  · have hrow : ∀ i : Fin m, rowConsistencyProb M (fun i ↦ ∑ j : Fin d, M i j • g j)
        (affineCodeword k₁ g g₀) i = 1 := by
      intro i
      unfold rowConsistencyProb
      dsimp only
      split_ifs with hcard0
      · rfl
      · have hfilt_eq : ((Finset.univ.filter fun x : Grid d k₁ ↦
            inGrid k₁ (gridToInt x + M i)).filter fun x ↦
              (if hx : inGrid k₁ (gridToInt x + M i) then
                decide ((∑ j : Fin d, M i j • g j) + affineCodeword k₁ g g₀ x =
                  affineCodeword k₁ g g₀ (gridOfInt (gridToInt x + M i) hx))
              else false) = true) =
            Finset.univ.filter fun x : Grid d k₁ ↦ inGrid k₁ (gridToInt x + M i) := by
          ext x
          simp only [Finset.mem_filter, Finset.mem_univ, true_and, and_iff_left_iff_imp]
          intro hx
          split_ifs
          rw [decide_eq_true_eq]
          have hgx := gridToInt_gridOfInt (gridToInt x + M i) hx
          simp only [affineCodeword]
          have hsum : (∑ j : Fin d, M i j • g j) + (∑ j : Fin d, (x j : ℤ) • g j) =
              ∑ j : Fin d, (gridOfInt (gridToInt x + M i) hx j : ℤ) • g j := by
            rw [← Finset.sum_add_distrib]
            refine Finset.sum_congr rfl fun j _ ↦ ?_
            have hxj : (gridOfInt (gridToInt x + M i) hx j : ℤ) = (x j : ℤ) + M i j :=
              congrFun hgx j
            rw [hxj, add_comm (x j : ℤ), add_zsmul]
          calc
            (∑ j : Fin d, M i j • g j) + (g₀ + ∑ j : Fin d, (x j : ℤ) • g j)
                = g₀ + ((∑ j : Fin d, M i j • g j) + ∑ j : Fin d, (x j : ℤ) • g j) := by abel
            _ = g₀ + ∑ j : Fin d, (gridOfInt (gridToInt x + M i) hx j : ℤ) • g j := by rw [hsum]
        rw [hfilt_eq, div_self (Nat.cast_ne_zero.mpr hcard0)]
    simp_rw [hrow]
    have hm_ne : (m : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr hm0
    rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
    field_simp [hm_ne]
    norm_num

private theorem midpointPassProb_le_one {G : Type*} [AddCommGroup G] [DecidableEq G]
    {n k₁ : ℕ} (k₂ : ℕ) (A : Grid n k₁ → G) : midpointPassProb k₂ A ≤ 1 := by
  unfold midpointPassProb
  have hpos : (0 : ℝ) < (Fintype.card ((Grid n k₁ × Grid n k₁) × Grid n (2 * k₂)) : ℝ) := by
    simp only [Fintype.card_prod, card_grid]
    positivity
  rw [div_le_one hpos]
  exact_mod_cast Finset.card_le_univ _

private theorem rowConsistencyProb_le_one {G : Type*} [AddCommGroup G] [DecidableEq G]
    {m d k₁ : ℕ} (M : _root_.Matrix (Fin m) (Fin d) ℤ) (α : Fin m → G) (A : Grid d k₁ → G)
    (i : Fin m) : rowConsistencyProb M α A i ≤ 1 := by
  unfold rowConsistencyProb
  dsimp only
  split_ifs with h0
  · exact le_rfl
  · rw [div_le_one (Nat.cast_pos.mpr (Nat.pos_of_ne_zero h0))]
    exact_mod_cast Finset.card_filter_le _ _

/-- **Local linear test soundness**: suppose every row `M i` of `M : Matrix (Fin m) (Fin d) ℤ` has
`vecL1 (M i) ≤ r`, `k₂ ≥ 16 * r`, `k₁ ≥ 32 * d * k₂`, and the linear test on `(M, α, A)` passes
with probability at least `1 - ε` where `0 ≤ ε ≤ 1 / 32`. Then there exists `g : Fin d → G` such
that `α i = ∑ j, M i j • g j` holds for at least `(1 - 4ε) m` indices `i : Fin m`. -/
theorem linearTest_exists_image_close {G : Type*} [AddCommGroup G] [DecidableEq G]
    {m d r k₁ k₂ : ℕ} (hk₂ : 16 * r ≤ k₂) (hk₁ : 32 * d * k₂ ≤ k₁)
    (M : _root_.Matrix (Fin m) (Fin d) ℤ) (α : Fin m → G) (A : Grid d k₁ → G)
    (hM : ∀ i : Fin m, vecL1 (M i) ≤ (r : ℤ))
    {ε : ℝ} (_hε0 : 0 ≤ ε) (hε : ε ≤ 1 / 32)
    (hpass : 1 - ε ≤ linearTestPassProb k₂ M α A) :
    ∃ g : Fin d → G,
      (1 - 4 * ε) * (m : ℝ) ≤
        ((Finset.univ.filter fun i : Fin m ↦ α i = ∑ j : Fin d, M i j • g j).card : ℝ) := by
  by_cases hm0 : m = 0
  · subst hm0
    refine ⟨0, ?_⟩
    simp
  have hm_pos : 0 < (m : ℝ) := Nat.cast_pos.mpr (Nat.pos_of_ne_zero hm0)
  unfold linearTestPassProb at hpass
  simp only [hm0, ↓reduceIte] at hpass
  have hmp_le1 : midpointPassProb k₂ A ≤ 1 := midpointPassProb_le_one k₂ A
  have hrc_avg_le1 : (∑ i : Fin m, rowConsistencyProb M α A i) / (m : ℝ) ≤ 1 := by
    rw [div_le_one hm_pos]
    calc
      ∑ i : Fin m, rowConsistencyProb M α A i ≤ ∑ _i : Fin m, (1 : ℝ) :=
        Finset.sum_le_sum fun i _ ↦ rowConsistencyProb_le_one M α A i
      _ = (m : ℝ) := by simp
  have hmp_ge : 1 - (1 / 4 : ℝ) / 4 ≤ midpointPassProb k₂ A := by linarith
  have hrc_ge : 1 - 2 * ε ≤ (∑ i : Fin m, rowConsistencyProb M α A i) / (m : ℝ) := by linarith
  have hceil4 : Nat.ceil (1 / (1 / 4 : ℝ)) = 4 := by norm_num
  have hk₂' : 4 * Nat.ceil (1 / (1 / 4 : ℝ)) * r ≤ k₂ := by rw [hceil4]; exact hk₂
  have hk₁' : 8 * Nat.ceil (1 / (1 / 4 : ℝ)) * d * k₂ ≤ k₁ := by rw [hceil4]; exact hk₁
  let g : Fin d → G := fun j ↦ pluralityDiff A (Pi.single j 1)
  refine ⟨g, ?_⟩
  let S : Finset (Fin m) := Finset.univ.filter fun i : Fin m ↦ 1 / 2 ≤ rowConsistencyProb M α A i
  have hS_card : (1 - 4 * ε) * (m : ℝ) ≤ (S.card : ℝ) := by
    have hsum_split : (∑ i : Fin m, rowConsistencyProb M α A i) ≤
        (S.card : ℝ) * 1 + ((m : ℝ) - (S.card : ℝ)) * (1 / 2) := by
      rw [← Finset.sum_filter_add_sum_filter_not Finset.univ
        (fun i : Fin m ↦ 1 / 2 ≤ rowConsistencyProb M α A i)]
      have h1 : ∑ i ∈ S, rowConsistencyProb M α A i ≤ (S.card : ℝ) * 1 := by
        calc
          ∑ i ∈ S, rowConsistencyProb M α A i ≤ ∑ _i ∈ S, (1 : ℝ) :=
            Finset.sum_le_sum fun i _ ↦ rowConsistencyProb_le_one M α A i
          _ = (S.card : ℝ) * 1 := by simp
      have hcomp_card :
          ((Finset.univ.filter fun i : Fin m ↦ ¬(1 / 2 ≤ rowConsistencyProb M α A i)).card : ℝ) =
            (m : ℝ) - (S.card : ℝ) := by
        have hadd := Finset.card_filter_add_card_filter_not
          (s := (Finset.univ : Finset (Fin m)))
          (p := fun i : Fin m ↦ 1 / 2 ≤ rowConsistencyProb M α A i)
        rw [Finset.card_univ, Fintype.card_fin] at hadd
        have haddR : (S.card : ℝ) +
            ((Finset.univ.filter fun i : Fin m ↦
              ¬(1 / 2 ≤ rowConsistencyProb M α A i)).card : ℝ) = (m : ℝ) := by
          exact_mod_cast hadd
        linarith
      have h2 : ∑ i ∈ Finset.univ.filter (fun i : Fin m ↦ ¬(1 / 2 ≤ rowConsistencyProb M α A i)),
          rowConsistencyProb M α A i ≤ ((m : ℝ) - (S.card : ℝ)) * (1 / 2) := by
        calc
          ∑ i ∈ Finset.univ.filter (fun i : Fin m ↦ ¬(1 / 2 ≤ rowConsistencyProb M α A i)),
              rowConsistencyProb M α A i
              ≤ ∑ _i ∈ Finset.univ.filter (fun i : Fin m ↦ ¬(1 / 2 ≤ rowConsistencyProb M α A i)),
                  (1 / 2 : ℝ) := by
                refine Finset.sum_le_sum fun i hi ↦ ?_
                have hnot := (Finset.mem_filter.mp hi).2
                linarith
          _ = ((m : ℝ) - (S.card : ℝ)) * (1 / 2) := by
                rw [Finset.sum_const, nsmul_eq_mul, hcomp_card]
      linarith
    have hsum_ge : (1 - 2 * ε) * (m : ℝ) ≤ ∑ i : Fin m, rowConsistencyProb M α A i :=
      (le_div_iff₀ hm_pos).mp hrc_ge
    linarith
  have hS_sub : S ⊆ Finset.univ.filter fun i : Fin m ↦ α i = ∑ j : Fin d, M i j • g j := by
    intro i hi
    rw [Finset.mem_filter]
    refine ⟨Finset.mem_univ i, ?_⟩
    have hrc_i : 1 / 2 ≤ rowConsistencyProb M α A i := (Finset.mem_filter.mp hi).2
    let rowVec : Fin d → ℤ := fun j ↦ M i j
    have hrow_norm : vecL1 rowVec ≤ (r : ℤ) := hM i
    let valid : Finset (Grid d k₁) :=
      Finset.univ.filter fun x : Grid d k₁ ↦ inGrid k₁ (gridToInt x + rowVec)
    let K : ℝ := (Fintype.card (Grid d k₁) : ℝ)
    have hK_pos : 0 < K := by dsimp [K]; rw [card_grid]; positivity
    have hvalid_ge : (7 / 8 : ℝ) * K ≤ (valid.card : ℝ) := by
      by_cases hMi0 : rowVec = 0
      · have hv_all : valid = Finset.univ := by ext x; simp [valid, hMi0, inGrid_gridToInt]
        rw [hv_all, Finset.card_univ]
        dsimp [K]
        linarith
      · have hr_pos : 1 ≤ r := by
          by_contra hr0
          have hr_eq : r = 0 := by omega
          rw [hr_eq, Nat.cast_zero] at hrow_norm
          exact hMi0 (vecL1_eq_zero_iff.mp (le_antisymm hrow_norm (vecL1_nonneg _)))
        have hd_pos : 1 ≤ d := by
          by_contra hd0
          have hd_eq : d = 0 := by omega
          subst hd_eq
          exact hMi0 (Subsingleton.elim rowVec 0)
        have hk1_ge : 8 * r ≤ k₁ := by nlinarith [hk₁, hk₂]
        have hfrac : (7 / 8 : ℝ) ≤ 1 - (vecL1 rowVec : ℝ) / (k₁ + 1 : ℝ) := by
          have h1 : (vecL1 rowVec : ℝ) ≤ (r : ℝ) := by exact_mod_cast hrow_norm
          have h2 : 8 * (r : ℝ) ≤ (k₁ + 1 : ℝ) := by
            have : ((8 * r : ℕ) : ℝ) ≤ (k₁ : ℝ) := by exact_mod_cast hk1_ge
            push_cast at this; linarith
          have h3 : (vecL1 rowVec : ℝ) / (k₁ + 1 : ℝ) ≤ (r : ℝ) / (8 * (r : ℝ)) := by
            calc
              (vecL1 rowVec : ℝ) / (k₁ + 1 : ℝ) ≤ (r : ℝ) / (k₁ + 1 : ℝ) :=
                div_le_div_of_nonneg_right h1 (by positivity)
              _ ≤ (r : ℝ) / (8 * (r : ℝ)) :=
                div_le_div_of_nonneg_left (by positivity) (by positivity) h2
          have hr_ne : (r : ℝ) ≠ 0 := by positivity
          have h4 : (r : ℝ) / (8 * (r : ℝ)) = 1 / 8 := by field_simp [hr_ne]
          linarith
        exact (mul_le_mul_of_nonneg_right hfrac hK_pos.le).trans
          (grid_shift_inGrid_card_ge d k₁ rowVec)
    have hvalid_ne : valid.card ≠ 0 := by
      intro h0; rw [h0, Nat.cast_zero] at hvalid_ge; linarith
    let A_alpha : Finset (Grid d k₁) := valid.filter fun x ↦
      (if hx : inGrid k₁ (gridToInt x + rowVec) then
        decide (α i + A x = A (gridOfInt (gridToInt x + rowVec) hx))
      else false) = true
    have hA_alpha : (7 / 16 : ℝ) * K ≤ (A_alpha.card : ℝ) := by
      have hrc_eq : rowConsistencyProb M α A i = (A_alpha.card : ℝ) / (valid.card : ℝ) := by
        unfold rowConsistencyProb
        change (if valid.card = 0 then 1 else (A_alpha.card : ℝ) / (valid.card : ℝ)) = _
        split_ifs with hz
        · exact absurd hz hvalid_ne
        · rfl
      rw [hrc_eq] at hrc_i
      have hmul := (le_div_iff₀ (Nat.cast_pos.mpr (Nat.pos_of_ne_zero hvalid_ne))).mp hrc_i
      linarith
    let A_beta : Finset (Grid d k₁) := Finset.univ.filter fun x ↦
      (if hx : inGrid k₁ (gridToInt x + rowVec) then
        decide (A (gridOfInt (gridToInt x + rowVec) hx) - A x = pluralityDiff A rowVec)
      else false) = true
    have hA_beta : (3 / 4 : ℝ) * K ≤ (A_beta.card : ℝ) := by
      have hgood := pluralityDiff_good_card_ge (by norm_num : (0 : ℝ) < 1 / 4) (by norm_num)
        hk₂' hk₁' A hmp_ge hrow_norm
      change (1 - 1 / 4) * K ≤ (A_beta.card : ℝ) at hgood
      linarith
    have hinter_pos : 0 < ((A_alpha ∩ A_beta).card : ℝ) := by
      have hu : ((A_alpha ∪ A_beta).card : ℝ) ≤ K := by
        dsimp [K]
        exact_mod_cast Finset.card_le_univ _
      have hiu : ((A_alpha ∪ A_beta).card : ℝ) + ((A_alpha ∩ A_beta).card : ℝ) =
          (A_alpha.card : ℝ) + (A_beta.card : ℝ) := by
        exact_mod_cast Finset.card_union_add_card_inter A_alpha A_beta
      linarith
    have hne : (A_alpha ∩ A_beta).Nonempty := by
      rw [← Finset.ne_empty_iff_nonempty]
      intro hemp
      rw [hemp, Finset.card_empty, Nat.cast_zero] at hinter_pos
      exact lt_irrefl 0 hinter_pos
    obtain ⟨x, hx_mem⟩ := hne
    simp only [Finset.mem_inter, A_alpha, A_beta, Finset.mem_filter] at hx_mem
    rcases hx_mem with ⟨⟨hx_valid, htrue1⟩, ⟨_, htrue2⟩⟩
    have hx1 : inGrid k₁ (gridToInt x + rowVec) := (Finset.mem_filter.mp hx_valid).2
    have htrue1' : α i + A x = A (gridOfInt (gridToInt x + rowVec) hx1) := by
      simpa [hx1] using htrue1
    rcases (mem_diffFilter_iff A rowVec (pluralityDiff A rowVec) x).mp htrue2 with ⟨hx2, heq2⟩
    have hgx_eq : gridOfInt (gridToInt x + rowVec) hx1 =
        gridOfInt (gridToInt x + rowVec) hx2 := rfl
    rw [hgx_eq] at htrue1'
    have halpha_eq_plur : α i = pluralityDiff A rowVec := by
      rw [← heq2, ← htrue1']
      abel
    have hlin := pluralityDiff_eq_sum_zsmul (by norm_num : (0 : ℝ) < 1 / 4) le_rfl
      hk₂' hk₁' A hmp_ge hrow_norm
    rw [halpha_eq_plur, hlin]
  exact hS_card.trans (by exact_mod_cast Finset.card_le_card hS_sub)

private example :
    let α : Fin 2 → ℤ := ![3, -5]
    midpointPassProb 2 (affineCodeword 4 α 7) = 1 :=
  midpointPassProb_affine_eq_one 2 ![3, -5] 7

end LinearConstraintTest

end PaperLib.InformationTheory
