/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Mathlib.Analysis.SpecialFunctions.Pow.Real

import PaperLib.Analysis.Real.CauchyFunctional
import Mathlib.Analysis.SpecialFunctions.Pow.Continuity

/-!
# Positive Cone Homomorphisms, Projections, and Extensions

This module develops the Radó–Baker and Kuczma functional-equation theory on the nonnegative cone
`Real.posOrthant ι = {x : ι → ℝ | ∀ i, 0 ≤ x i}`, the open positive cone
`Real.openPosOrthant ι = {x : ι → ℝ | ∀ i, 0 < x i}`, and the open unit cube
`Real.unitOpenBox ι = {x : ι → ℝ | ∀ i, x i ∈ Set.Ioo (0 : ℝ) 1}` under componentwise addition
and multiplication.

We establish the partial-domain pair sets (`Real.additivePairs`, `Real.multiplicativePairs`,
`Real.logarithmicPairs`) and functional predicates (`Real.IsAdditiveOn`, `Real.IsMultiplicativeOn`,
`Real.IsLogarithmicOn`, `Real.IsProjectionOn`), unique multiplicative and logarithmic extensions
from `unitOpenBox ι` to `openPosOrthant ι` (together with non-uniqueness on `posOrthant ι` and a
counterexample showing `[Finite ι]` is sharp for multiplicative extension), reflection-symmetry
cancellation laws on `unitOpenBox ι`, coordinate factorizations on finite orthants, continuous
power and logarithmic classifications, and the complete algebraic classification of projections on
both `openPosOrthant ι` and `unitOpenBox ι` without regularity hypotheses.

## Main declarations

- `Real.posOrthant`, `Real.openPosOrthant`, `Real.unitOpenBox`, `Real.div_add_mem_unitOpenBox`,
  `Real.one_sub_div_add_eq`: positive cones, open unit box, and fractional closure identities.
- `Real.additivePairs`, `Real.multiplicativePairs`, `Real.logarithmicPairs`, `Real.IsAdditiveOn`,
  `Real.IsMultiplicativeOn`, `Real.IsLogarithmicOn`, `Real.IsProjectionOn`: Radó–Baker
  partial-domain pair sets and functional-equation predicates, with congruence and witness API.
- `Real.extendMultiplicative`, `Real.existsUnique_isMultiplicativeOn_openPosOrthant`,
  `Real.not_exists_isMultiplicativeOn_openPosOrthant_nat`,
  `Real.exists_two_isMultiplicativeOn_posOrthant_eqOn_unitOpenBox`,
  `Real.extendLogarithmic`, `Real.existsUnique_isLogarithmicOn_openPosOrthant`: unique extension
  from `unitOpenBox ι` to `openPosOrthant ι`, sharpness of `[Finite ι]`, and boundary
  non-uniqueness on `posOrthant ι`.
- `Real.eq_zero_or_one_of_isMultiplicativeOn_sym`, `Real.eq_zero_of_isLogarithmicOn_sym`:
  symmetry cancellation lemmas for `x ↦ 1 - x` invariant multiplicative and logarithmic maps on
  `unitOpenBox ι`.
- `Real.isMultiplicativeOn_posOrthant_iff_prod`,
  `Real.isMultiplicativeOn_openPosOrthant_iff_prod`, `Real.isLogarithmicOn_openPosOrthant_iff_sum`,
  `Real.continuousOn_Ici_zero_multiplicative_iff`, `Real.continuousOn_Ioi_multiplicative_iff`,
  `Real.continuousOn_Ioi_logarithmic_iff`, `Real.continuousOn_openPosOrthant_logarithmic_iff`:
  coordinate factorizations and continuous classifications.
- `Real.isProjectionOn_openPosOrthant_iff`, `Real.isProjectionOn_unitOpenBox_iff`: complete
  algebraic classification of projections as identically zero or a coordinate projection `x ↦ x i₀`.

## References

* Eszter Gselmann, *On the modified entropy equation*, arXiv:1307.0655 (2013) (source licensed
  under CC BY 3.0).
-/

@[expose] public section

open Set

namespace Real

section Cones

/-- The closed nonnegative orthant `{x : ι → ℝ | ∀ i, 0 ≤ x i}`. -/
def posOrthant (ι : Type*) : Set (ι → ℝ) := {x | ∀ i, 0 ≤ x i}

/-- Definitional equality for `Real.posOrthant`. -/
theorem posOrthant_def (ι : Type*) : posOrthant ι = {x : ι → ℝ | ∀ i, 0 ≤ x i} := rfl

/-- Membership characterization for `Real.posOrthant`. -/
@[simp, grind =]
theorem mem_posOrthant_iff {ι : Type*} {x : ι → ℝ} : x ∈ posOrthant ι ↔ ∀ i, 0 ≤ x i := Iff.rfl

/-- The open positive orthant `{x : ι → ℝ | ∀ i, 0 < x i}`. -/
def openPosOrthant (ι : Type*) : Set (ι → ℝ) := {x | ∀ i, 0 < x i}

/-- Definitional equality for `Real.openPosOrthant`. -/
theorem openPosOrthant_def (ι : Type*) : openPosOrthant ι = {x : ι → ℝ | ∀ i, 0 < x i} := rfl

/-- Membership characterization for `Real.openPosOrthant`. -/
@[simp, grind =]
theorem mem_openPosOrthant_iff {ι : Type*} {x : ι → ℝ} :
    x ∈ openPosOrthant ι ↔ ∀ i, 0 < x i := Iff.rfl

/-- The open unit cube `{x : ι → ℝ | ∀ i, x i ∈ Set.Ioo (0 : ℝ) 1}`. -/
def unitOpenBox (ι : Type*) : Set (ι → ℝ) := {x | ∀ i, x i ∈ Set.Ioo (0 : ℝ) 1}

/-- Definitional equality for `Real.unitOpenBox`. -/
theorem unitOpenBox_def (ι : Type*) :
    unitOpenBox ι = {x : ι → ℝ | ∀ i, x i ∈ Set.Ioo (0 : ℝ) 1} := rfl

/-- Membership characterization for `Real.unitOpenBox`. -/
@[simp, grind =]
theorem mem_unitOpenBox_iff {ι : Type*} {x : ι → ℝ} :
    x ∈ unitOpenBox ι ↔ ∀ i, 0 < x i ∧ x i < 1 := by simp [unitOpenBox_def]

/-- `Real.unitOpenBox ι` is contained in `Real.openPosOrthant ι`. -/
theorem unitOpenBox_subset_openPosOrthant (ι : Type*) : unitOpenBox ι ⊆ openPosOrthant ι :=
  fun _ hx i ↦ ((mem_unitOpenBox_iff.mp hx) i).1

/-- `Real.openPosOrthant ι` is contained in `Real.posOrthant ι`. -/
theorem openPosOrthant_subset_posOrthant (ι : Type*) : openPosOrthant ι ⊆ posOrthant ι :=
  fun _ hx i ↦ (hx i).le

/-- `Real.unitOpenBox ι` is contained in `Real.posOrthant ι`. -/
theorem unitOpenBox_subset_posOrthant (ι : Type*) : unitOpenBox ι ⊆ posOrthant ι :=
  (unitOpenBox_subset_openPosOrthant ι).trans (openPosOrthant_subset_posOrthant ι)

/-- The zero vector belongs to `Real.posOrthant ι`. -/
theorem zero_mem_posOrthant (ι : Type*) : (0 : ι → ℝ) ∈ posOrthant ι := fun _ ↦ le_rfl

/-- The all-ones vector belongs to `Real.openPosOrthant ι`. -/
theorem one_mem_openPosOrthant (ι : Type*) : (1 : ι → ℝ) ∈ openPosOrthant ι := fun _ ↦ zero_lt_one

/-- The all-ones vector belongs to `Real.posOrthant ι`. -/
theorem one_mem_posOrthant (ι : Type*) : (1 : ι → ℝ) ∈ posOrthant ι :=
  openPosOrthant_subset_posOrthant ι (one_mem_openPosOrthant ι)

/-- The constant `1 / 2` vector belongs to `Real.unitOpenBox ι`. -/
theorem half_mem_unitOpenBox (ι : Type*) : (fun _ : ι ↦ (1 / 2 : ℝ)) ∈ unitOpenBox ι :=
  fun _ ↦ ⟨by norm_num, by norm_num⟩

/-- `Real.posOrthant ι` is nonempty. -/
theorem nonempty_posOrthant (ι : Type*) : (posOrthant ι).Nonempty := ⟨0, zero_mem_posOrthant ι⟩

/-- `Real.openPosOrthant ι` is nonempty. -/
theorem nonempty_openPosOrthant (ι : Type*) : (openPosOrthant ι).Nonempty :=
  ⟨1, one_mem_openPosOrthant ι⟩

/-- `Real.unitOpenBox ι` is nonempty. -/
theorem nonempty_unitOpenBox (ι : Type*) : (unitOpenBox ι).Nonempty := ⟨_, half_mem_unitOpenBox ι⟩

/-- For nonempty `ι`, `0` does not belong to `Real.openPosOrthant ι`. -/
theorem zero_notMem_openPosOrthant (ι : Type*) [Nonempty ι] :
    (0 : ι → ℝ) ∉ openPosOrthant ι := by
  obtain ⟨i⟩ := ‹Nonempty ι›; exact fun h ↦ lt_irrefl (0 : ℝ) (h i)

/-- For nonempty `ι`, `0` does not belong to `Real.unitOpenBox ι`. -/
theorem zero_notMem_unitOpenBox (ι : Type*) [Nonempty ι] : (0 : ι → ℝ) ∉ unitOpenBox ι :=
  fun h ↦ zero_notMem_openPosOrthant ι (unitOpenBox_subset_openPosOrthant ι h)

/-- `Real.unitOpenBox ι` is invariant under reflection `x ↦ 1 - x`. -/
theorem one_sub_mem_unitOpenBox {ι : Type*} {x : ι → ℝ} (hx : x ∈ unitOpenBox ι) :
    1 - x ∈ unitOpenBox ι := by
  rw [mem_unitOpenBox_iff] at hx ⊢
  exact fun i ↦ ⟨sub_pos.mpr (hx i).2, sub_lt_self 1 (hx i).1⟩

/-- `Real.posOrthant ι` is closed under componentwise multiplication. -/
theorem mul_mem_posOrthant {ι : Type*} {x y : ι → ℝ}
    (hx : x ∈ posOrthant ι) (hy : y ∈ posOrthant ι) : x * y ∈ posOrthant ι :=
  fun i ↦ mul_nonneg (hx i) (hy i)

/-- `Real.openPosOrthant ι` is closed under componentwise multiplication. -/
theorem mul_mem_openPosOrthant {ι : Type*} {x y : ι → ℝ}
    (hx : x ∈ openPosOrthant ι) (hy : y ∈ openPosOrthant ι) : x * y ∈ openPosOrthant ι :=
  fun i ↦ mul_pos (hx i) (hy i)

/-- `Real.unitOpenBox ι` is closed under componentwise multiplication. -/
theorem mul_mem_unitOpenBox {ι : Type*} {x y : ι → ℝ}
    (hx : x ∈ unitOpenBox ι) (hy : y ∈ unitOpenBox ι) : x * y ∈ unitOpenBox ι := by
  rw [mem_unitOpenBox_iff] at hx hy ⊢
  exact fun i ↦ ⟨mul_pos (hx i).1 (hy i).1,
    (mul_lt_mul_of_pos_left (hy i).2 (hx i).1).trans (by linarith [(hx i).2])⟩

/-- `Real.posOrthant ι` is closed under componentwise division. -/
theorem div_mem_posOrthant {ι : Type*} {x y : ι → ℝ}
    (hx : x ∈ posOrthant ι) (hy : y ∈ posOrthant ι) : x / y ∈ posOrthant ι :=
  fun i ↦ div_nonneg (hx i) (hy i)

/-- `Real.openPosOrthant ι` is closed under componentwise division. -/
theorem div_mem_openPosOrthant {ι : Type*} {x y : ι → ℝ}
    (hx : x ∈ openPosOrthant ι) (hy : y ∈ openPosOrthant ι) : x / y ∈ openPosOrthant ι :=
  fun i ↦ div_pos (hx i) (hy i)

/-- `Real.openPosOrthant ι` is closed under componentwise inversion. -/
theorem inv_mem_openPosOrthant {ι : Type*} {x : ι → ℝ} (hx : x ∈ openPosOrthant ι) :
    x⁻¹ ∈ openPosOrthant ι := fun i ↦ inv_pos.mpr (hx i)

/-- `Real.posOrthant ι` is closed under componentwise addition. -/
theorem add_mem_posOrthant {ι : Type*} {x y : ι → ℝ}
    (hx : x ∈ posOrthant ι) (hy : y ∈ posOrthant ι) : x + y ∈ posOrthant ι :=
  fun i ↦ add_nonneg (hx i) (hy i)

/-- `Real.openPosOrthant ι` is closed under componentwise addition. -/
theorem add_mem_openPosOrthant {ι : Type*} {x y : ι → ℝ}
    (hx : x ∈ openPosOrthant ι) (hy : y ∈ openPosOrthant ι) : x + y ∈ openPosOrthant ι :=
  fun i ↦ add_pos (hx i) (hy i)

/-- For `x, y ∈ Real.openPosOrthant ι`, `x / (x + y)` lies in `Real.unitOpenBox ι`. -/
theorem div_add_mem_unitOpenBox {ι : Type*} {x y : ι → ℝ}
    (hx : x ∈ openPosOrthant ι) (hy : y ∈ openPosOrthant ι) : x / (x + y) ∈ unitOpenBox ι := by
  rw [mem_unitOpenBox_iff]
  exact fun i ↦ ⟨div_pos (hx i) (add_pos (hx i) (hy i)),
    (div_lt_one (add_pos (hx i) (hy i))).mpr (lt_add_of_pos_right (x i) (hy i))⟩

/-- For `x, y ∈ Real.openPosOrthant ι`, `1 - x / (x + y) = y / (x + y)`. -/
theorem one_sub_div_add_eq {ι : Type*} {x y : ι → ℝ}
    (hx : x ∈ openPosOrthant ι) (hy : y ∈ openPosOrthant ι) :
    1 - x / (x + y) = y / (x + y) := by
  ext i; have hne : x i + y i ≠ 0 := (add_pos (hx i) (hy i)).ne'
  simp only [Pi.sub_apply, Pi.one_apply, Pi.div_apply, Pi.add_apply]; field_simp [hne]; ring

end Cones

section RadoBaker

/-- The Radó–Baker additive pair domain `{(x, y) | x, y ∈ posOrthant ι ∧ x, y, x + y ∈ I}`. -/
def additivePairs {ι : Type*} (I : Set (ι → ℝ)) : Set ((ι → ℝ) × (ι → ℝ)) :=
  {p | p.1 ∈ posOrthant ι ∧ p.2 ∈ posOrthant ι ∧ p.1 ∈ I ∧ p.2 ∈ I ∧ p.1 + p.2 ∈ I}

/-- Definitional equality for `Real.additivePairs`. -/
theorem additivePairs_def {ι : Type*} (I : Set (ι → ℝ)) :
    additivePairs I =
      {p | p.1 ∈ posOrthant ι ∧ p.2 ∈ posOrthant ι ∧ p.1 ∈ I ∧ p.2 ∈ I ∧ p.1 + p.2 ∈ I} := rfl

/-- Membership characterization for `Real.additivePairs`. -/
@[simp, grind =]
theorem mem_additivePairs_iff {ι : Type*} {I : Set (ι → ℝ)} {p : (ι → ℝ) × (ι → ℝ)} :
    p ∈ additivePairs I ↔
      (∀ i, 0 ≤ p.1 i) ∧ (∀ i, 0 ≤ p.2 i) ∧ p.1 ∈ I ∧ p.2 ∈ I ∧ p.1 + p.2 ∈ I := Iff.rfl

/-- The Radó–Baker multiplicative pair domain
`{(x, y) | x, y ∈ posOrthant ι ∧ x, y, x * y ∈ I}`. -/
def multiplicativePairs {ι : Type*} (I : Set (ι → ℝ)) : Set ((ι → ℝ) × (ι → ℝ)) :=
  {p | p.1 ∈ posOrthant ι ∧ p.2 ∈ posOrthant ι ∧ p.1 ∈ I ∧ p.2 ∈ I ∧ p.1 * p.2 ∈ I}

/-- Definitional equality for `Real.multiplicativePairs`. -/
theorem multiplicativePairs_def {ι : Type*} (I : Set (ι → ℝ)) :
    multiplicativePairs I =
      {p | p.1 ∈ posOrthant ι ∧ p.2 ∈ posOrthant ι ∧ p.1 ∈ I ∧ p.2 ∈ I ∧ p.1 * p.2 ∈ I} := rfl

/-- Membership characterization for `Real.multiplicativePairs`. -/
@[simp, grind =]
theorem mem_multiplicativePairs_iff {ι : Type*} {I : Set (ι → ℝ)} {p : (ι → ℝ) × (ι → ℝ)} :
    p ∈ multiplicativePairs I ↔
      (∀ i, 0 ≤ p.1 i) ∧ (∀ i, 0 ≤ p.2 i) ∧ p.1 ∈ I ∧ p.2 ∈ I ∧ p.1 * p.2 ∈ I := Iff.rfl

/-- The Radó–Baker logarithmic pair domain
`{(x, y) | x, y ∈ openPosOrthant ι ∧ x, y, x * y ∈ I}`. -/
def logarithmicPairs {ι : Type*} (I : Set (ι → ℝ)) : Set ((ι → ℝ) × (ι → ℝ)) :=
  {p | p.1 ∈ openPosOrthant ι ∧ p.2 ∈ openPosOrthant ι ∧ p.1 ∈ I ∧ p.2 ∈ I ∧ p.1 * p.2 ∈ I}

/-- Definitional equality for `Real.logarithmicPairs`. -/
theorem logarithmicPairs_def {ι : Type*} (I : Set (ι → ℝ)) :
    logarithmicPairs I =
      {p | p.1 ∈ openPosOrthant ι ∧ p.2 ∈ openPosOrthant ι ∧ p.1 ∈ I ∧ p.2 ∈ I ∧ p.1 * p.2 ∈ I} :=
  rfl

/-- Membership characterization for `Real.logarithmicPairs`. -/
@[simp, grind =]
theorem mem_logarithmicPairs_iff {ι : Type*} {I : Set (ι → ℝ)} {p : (ι → ℝ) × (ι → ℝ)} :
    p ∈ logarithmicPairs I ↔
      (∀ i, 0 < p.1 i) ∧ (∀ i, 0 < p.2 i) ∧ p.1 ∈ I ∧ p.2 ∈ I ∧ p.1 * p.2 ∈ I := Iff.rfl

/-- A map `a : (ι → ℝ) → ℝ` is additive on `I` if `a (x + y) = a x + a y` for every
`(x, y) ∈ Real.additivePairs I`. -/
def IsAdditiveOn {ι : Type*} (I : Set (ι → ℝ)) (a : (ι → ℝ) → ℝ) : Prop :=
  ∀ ⦃x y : ι → ℝ⦄, (x, y) ∈ additivePairs I → a (x + y) = a x + a y

/-- Definitional equality for `Real.IsAdditiveOn`. -/
theorem isAdditiveOn_def {ι : Type*} (I : Set (ι → ℝ)) (a : (ι → ℝ) → ℝ) :
    IsAdditiveOn I a = ∀ ⦃x y : ι → ℝ⦄, (x, y) ∈ additivePairs I → a (x + y) = a x + a y := rfl

/-- Characterization of `Real.IsAdditiveOn` by componentwise inequalities. -/
@[simp, grind =]
theorem isAdditiveOn_iff {ι : Type*} {I : Set (ι → ℝ)} {a : (ι → ℝ) → ℝ} :
    IsAdditiveOn I a ↔
      ∀ ⦃x y : ι → ℝ⦄, (∀ i, 0 ≤ x i) → (∀ i, 0 ≤ y i) →
        x ∈ I → y ∈ I → x + y ∈ I → a (x + y) = a x + a y :=
  ⟨fun ha _ _ hx0 hy0 hxI hyI hxy ↦ ha ⟨hx0, hy0, hxI, hyI, hxy⟩,
   fun h _ _ hp ↦ h hp.1 hp.2.1 hp.2.2.1 hp.2.2.2.1 hp.2.2.2.2⟩

/-- Congruence for `Real.IsAdditiveOn` under pointwise equality on `I`. -/
theorem isAdditiveOn_congr {ι : Type*} {I : Set (ι → ℝ)} {a₁ a₂ : (ι → ℝ) → ℝ}
    (h : ∀ x ∈ I, a₁ x = a₂ x) : IsAdditiveOn I a₁ ↔ IsAdditiveOn I a₂ :=
  ⟨fun ha _ _ hp ↦ by rw [← h _ hp.2.2.2.2, ← h _ hp.2.2.1, ← h _ hp.2.2.2.1]; exact ha hp,
   fun ha _ _ hp ↦ by rw [h _ hp.2.2.2.2, h _ hp.2.2.1, h _ hp.2.2.2.1]; exact ha hp⟩

/-- A map `μ : (ι → ℝ) → ℝ` is multiplicative on `I` if `μ (x * y) = μ x * μ y` for every
`(x, y) ∈ Real.multiplicativePairs I`. -/
def IsMultiplicativeOn {ι : Type*} (I : Set (ι → ℝ)) (μ : (ι → ℝ) → ℝ) : Prop :=
  ∀ ⦃x y : ι → ℝ⦄, (x, y) ∈ multiplicativePairs I → μ (x * y) = μ x * μ y

/-- Definitional equality for `Real.IsMultiplicativeOn`. -/
theorem isMultiplicativeOn_def {ι : Type*} (I : Set (ι → ℝ)) (μ : (ι → ℝ) → ℝ) :
    IsMultiplicativeOn I μ =
      ∀ ⦃x y : ι → ℝ⦄, (x, y) ∈ multiplicativePairs I → μ (x * y) = μ x * μ y := rfl

/-- Characterization of `Real.IsMultiplicativeOn` by componentwise inequalities. -/
@[simp, grind =]
theorem isMultiplicativeOn_iff {ι : Type*} {I : Set (ι → ℝ)} {μ : (ι → ℝ) → ℝ} :
    IsMultiplicativeOn I μ ↔
      ∀ ⦃x y : ι → ℝ⦄, (∀ i, 0 ≤ x i) → (∀ i, 0 ≤ y i) →
        x ∈ I → y ∈ I → x * y ∈ I → μ (x * y) = μ x * μ y :=
  ⟨fun hμ _ _ hx0 hy0 hxI hyI hxy ↦ hμ ⟨hx0, hy0, hxI, hyI, hxy⟩,
   fun h _ _ hp ↦ h hp.1 hp.2.1 hp.2.2.1 hp.2.2.2.1 hp.2.2.2.2⟩

/-- Congruence for `Real.IsMultiplicativeOn` under pointwise equality on `I`. -/
theorem isMultiplicativeOn_congr {ι : Type*} {I : Set (ι → ℝ)} {μ₁ μ₂ : (ι → ℝ) → ℝ}
    (h : ∀ x ∈ I, μ₁ x = μ₂ x) : IsMultiplicativeOn I μ₁ ↔ IsMultiplicativeOn I μ₂ :=
  ⟨fun hμ _ _ hp ↦ by rw [← h _ hp.2.2.2.2, ← h _ hp.2.2.1, ← h _ hp.2.2.2.1]; exact hμ hp,
   fun hμ _ _ hp ↦ by rw [h _ hp.2.2.2.2, h _ hp.2.2.1, h _ hp.2.2.2.1]; exact hμ hp⟩

/-- A map `l : (ι → ℝ) → ℝ` is logarithmic on `I` if `l (x * y) = l x + l y` for every
`(x, y) ∈ Real.logarithmicPairs I`. -/
def IsLogarithmicOn {ι : Type*} (I : Set (ι → ℝ)) (l : (ι → ℝ) → ℝ) : Prop :=
  ∀ ⦃x y : ι → ℝ⦄, (x, y) ∈ logarithmicPairs I → l (x * y) = l x + l y

/-- Definitional equality for `Real.IsLogarithmicOn`. -/
theorem isLogarithmicOn_def {ι : Type*} (I : Set (ι → ℝ)) (l : (ι → ℝ) → ℝ) :
    IsLogarithmicOn I l =
      ∀ ⦃x y : ι → ℝ⦄, (x, y) ∈ logarithmicPairs I → l (x * y) = l x + l y := rfl

/-- Characterization of `Real.IsLogarithmicOn` by componentwise strict positivity. -/
@[simp, grind =]
theorem isLogarithmicOn_iff {ι : Type*} {I : Set (ι → ℝ)} {l : (ι → ℝ) → ℝ} :
    IsLogarithmicOn I l ↔
      ∀ ⦃x y : ι → ℝ⦄, (∀ i, 0 < x i) → (∀ i, 0 < y i) →
        x ∈ I → y ∈ I → x * y ∈ I → l (x * y) = l x + l y :=
  ⟨fun hl _ _ hx0 hy0 hxI hyI hxy ↦ hl ⟨hx0, hy0, hxI, hyI, hxy⟩,
   fun h _ _ hp ↦ h hp.1 hp.2.1 hp.2.2.1 hp.2.2.2.1 hp.2.2.2.2⟩

/-- Congruence for `Real.IsLogarithmicOn` under pointwise equality on `I`. -/
theorem isLogarithmicOn_congr {ι : Type*} {I : Set (ι → ℝ)} {l₁ l₂ : (ι → ℝ) → ℝ}
    (h : ∀ x ∈ I, l₁ x = l₂ x) : IsLogarithmicOn I l₁ ↔ IsLogarithmicOn I l₂ :=
  ⟨fun hl _ _ hp ↦ by rw [← h _ hp.2.2.2.2, ← h _ hp.2.2.1, ← h _ hp.2.2.2.1]; exact hl hp,
   fun hl _ _ hp ↦ by rw [h _ hp.2.2.2.2, h _ hp.2.2.1, h _ hp.2.2.2.1]; exact hl hp⟩

/-- A map `p : (ι → ℝ) → ℝ` is a projection on `I` if it is simultaneously additive and
multiplicative on `Real.additivePairs I ∩ Real.multiplicativePairs I`. -/
def IsProjectionOn {ι : Type*} (I : Set (ι → ℝ)) (p : (ι → ℝ) → ℝ) : Prop :=
  ∀ ⦃x y : ι → ℝ⦄, (x, y) ∈ additivePairs I ∩ multiplicativePairs I →
    p (x + y) = p x + p y ∧ p (x * y) = p x * p y

/-- Definitional equality for `Real.IsProjectionOn`. -/
theorem isProjectionOn_def {ι : Type*} (I : Set (ι → ℝ)) (p : (ι → ℝ) → ℝ) :
    IsProjectionOn I p =
      ∀ ⦃x y : ι → ℝ⦄, (x, y) ∈ additivePairs I ∩ multiplicativePairs I →
        p (x + y) = p x + p y ∧ p (x * y) = p x * p y := rfl

/-- Characterization of `Real.IsProjectionOn` by componentwise inequalities. -/
@[simp, grind =]
theorem isProjectionOn_iff {ι : Type*} {I : Set (ι → ℝ)} {p : (ι → ℝ) → ℝ} :
    IsProjectionOn I p ↔
      ∀ ⦃x y : ι → ℝ⦄, (∀ i, 0 ≤ x i) → (∀ i, 0 ≤ y i) →
        x ∈ I → y ∈ I → x + y ∈ I → x * y ∈ I →
        p (x + y) = p x + p y ∧ p (x * y) = p x * p y :=
  ⟨fun hp _ _ hx0 hy0 hxI hyI ha hm ↦ hp ⟨⟨hx0, hy0, hxI, hyI, ha⟩, ⟨hx0, hy0, hxI, hyI, hm⟩⟩,
   fun h _ _ hp ↦ h hp.1.1 hp.1.2.1 hp.1.2.2.1 hp.1.2.2.2.1 hp.1.2.2.2.2 hp.2.2.2.2.2⟩

/-- Congruence for `Real.IsProjectionOn` under pointwise equality on `I`. -/
theorem isProjectionOn_congr {ι : Type*} {I : Set (ι → ℝ)} {p₁ p₂ : (ι → ℝ) → ℝ}
    (h : ∀ x ∈ I, p₁ x = p₂ x) : IsProjectionOn I p₁ ↔ IsProjectionOn I p₂ :=
  ⟨fun hp _ _ h' ↦ by
    rw [← h _ h'.1.2.2.2.2, ← h _ h'.2.2.2.2.2, ← h _ h'.1.2.2.1, ← h _ h'.1.2.2.2.1]
    exact hp h',
   fun hp _ _ h' ↦ by
    rw [h _ h'.1.2.2.2.2, h _ h'.2.2.2.2.2, h _ h'.1.2.2.1, h _ h'.1.2.2.2.1]
    exact hp h'⟩

/-- Any function that is both additive and multiplicative on `I` is a projection on `I`. -/
theorem isProjectionOn_of_isAdditiveOn_of_isMultiplicativeOn {ι : Type*} {I : Set (ι → ℝ)}
    {p : (ι → ℝ) → ℝ} (ha : IsAdditiveOn I p) (hμ : IsMultiplicativeOn I p) :
    IsProjectionOn I p := fun _ _ h ↦ ⟨ha h.1, hμ h.2⟩

/-- Characterization of `Real.IsMultiplicativeOn` on `Real.openPosOrthant ι`. -/
theorem isMultiplicativeOn_openPosOrthant_iff {ι : Type*} {μ : (ι → ℝ) → ℝ} :
    IsMultiplicativeOn (openPosOrthant ι) μ ↔
      ∀ ⦃x y : ι → ℝ⦄, x ∈ openPosOrthant ι → y ∈ openPosOrthant ι →
        μ (x * y) = μ x * μ y :=
  ⟨fun hμ _ _ hx hy ↦ hμ ⟨openPosOrthant_subset_posOrthant ι hx,
      openPosOrthant_subset_posOrthant ι hy, hx, hy, mul_mem_openPosOrthant hx hy⟩,
   fun h _ _ hp ↦ h hp.2.2.1 hp.2.2.2.1⟩

/-- Characterization of `Real.IsMultiplicativeOn` on `Real.unitOpenBox ι`. -/
theorem isMultiplicativeOn_unitOpenBox_iff {ι : Type*} {μ : (ι → ℝ) → ℝ} :
    IsMultiplicativeOn (unitOpenBox ι) μ ↔
      ∀ ⦃x y : ι → ℝ⦄, x ∈ unitOpenBox ι → y ∈ unitOpenBox ι → μ (x * y) = μ x * μ y :=
  ⟨fun hμ _ _ hx hy ↦ hμ ⟨unitOpenBox_subset_posOrthant ι hx,
      unitOpenBox_subset_posOrthant ι hy, hx, hy, mul_mem_unitOpenBox hx hy⟩,
   fun h _ _ hp ↦ h hp.2.2.1 hp.2.2.2.1⟩

/-- Characterization of `Real.IsLogarithmicOn` on `Real.openPosOrthant ι`. -/
theorem isLogarithmicOn_openPosOrthant_iff {ι : Type*} {l : (ι → ℝ) → ℝ} :
    IsLogarithmicOn (openPosOrthant ι) l ↔
      ∀ ⦃x y : ι → ℝ⦄, x ∈ openPosOrthant ι → y ∈ openPosOrthant ι →
        l (x * y) = l x + l y :=
  ⟨fun hl _ _ hx hy ↦ hl ⟨hx, hy, hx, hy, mul_mem_openPosOrthant hx hy⟩,
   fun h _ _ hp ↦ h hp.1 hp.2.1⟩

/-- Characterization of `Real.IsLogarithmicOn` on `Real.unitOpenBox ι`. -/
theorem isLogarithmicOn_unitOpenBox_iff {ι : Type*} {l : (ι → ℝ) → ℝ} :
    IsLogarithmicOn (unitOpenBox ι) l ↔
      ∀ ⦃x y : ι → ℝ⦄, x ∈ unitOpenBox ι → y ∈ unitOpenBox ι → l (x * y) = l x + l y :=
  ⟨fun hl _ _ hx hy ↦ hl ⟨unitOpenBox_subset_openPosOrthant ι hx,
      unitOpenBox_subset_openPosOrthant ι hy, hx, hy, mul_mem_unitOpenBox hx hy⟩,
   fun h _ _ hp ↦ h hp.2.2.1 hp.2.2.2.1⟩

/-- Positive witness: `0` is additive, multiplicative, logarithmic, and a projection on `I`. -/
theorem isProjectionOn_zero {ι : Type*} (I : Set (ι → ℝ)) :
    IsAdditiveOn I (fun _ ↦ 0) ∧ IsMultiplicativeOn I (fun _ ↦ 0) ∧
      IsLogarithmicOn I (fun _ ↦ 0) ∧ IsProjectionOn I (fun _ ↦ 0) := by
  refine ⟨?_, ?_, ?_, ?_⟩ <;> simp

/-- Positive witness: `1` is multiplicative on every subset `I`. -/
theorem isMultiplicativeOn_one {ι : Type*} (I : Set (ι → ℝ)) :
    IsMultiplicativeOn I (fun _ ↦ 1) := by simp

/-- Positive witness: `x ↦ x i` is additive, multiplicative, and a projection on `I`. -/
theorem isProjectionOn_coord {ι : Type*} (I : Set (ι → ℝ)) (i : ι) :
    IsAdditiveOn I (fun x ↦ x i) ∧ IsMultiplicativeOn I (fun x ↦ x i) ∧
      IsProjectionOn I (fun x ↦ x i) := by
  refine ⟨?_, ?_, ?_⟩ <;> simp

/-- Positive witness: `x ↦ Real.log (x i)` is logarithmic on every subset `I`. -/
theorem isLogarithmicOn_log_coord {ι : Type*} (I : Set (ι → ℝ)) (i : ι) :
    IsLogarithmicOn I (fun x ↦ Real.log (x i)) :=
  fun _ _ hp ↦ Real.log_mul (hp.1 i).ne' (hp.2.1 i).ne'

/-- Negative witness: `1` is neither additive, logarithmic, nor a projection on
`Real.unitOpenBox ι`. -/
theorem not_isAdditiveOn_one_unitOpenBox (ι : Type*) :
    ¬ IsAdditiveOn (unitOpenBox ι) (fun _ ↦ 1) ∧
      ¬ IsLogarithmicOn (unitOpenBox ι) (fun _ ↦ 1) ∧
      ¬ IsProjectionOn (unitOpenBox ι) (fun _ ↦ 1) := by
  let q : ι → ℝ := fun _ ↦ 1 / 4
  have hq : q ∈ unitOpenBox ι := fun _ ↦ ⟨by norm_num, by norm_num⟩
  have hqq : q + q ∈ unitOpenBox ι := fun _ ↦ ⟨by norm_num, by norm_num⟩
  have hqqm := mul_mem_unitOpenBox hq hq
  have hq0 := unitOpenBox_subset_posOrthant ι hq
  have hqp := unitOpenBox_subset_openPosOrthant ι hq
  refine ⟨fun h ↦ by have := h ⟨hq0, hq0, hq, hq, hqq⟩; norm_num at this,
    fun h ↦ by have := h ⟨hqp, hqp, hq, hq, hqqm⟩; norm_num at this,
    fun h ↦ by have := (h ⟨⟨hq0, hq0, hq, hq, hqq⟩, ⟨hq0, hq0, hq, hq, hqqm⟩⟩).1; norm_num at this⟩

/-- Negative witness on `Fin 2`: `x ↦ x 0 + x 1` is additive but not a projection on
`Real.unitOpenBox (Fin 2)`, while `x ↦ x 0 * x 1` is multiplicative but not a projection. -/
theorem not_isProjectionOn_sum_and_prod_fin2 :
    IsAdditiveOn (unitOpenBox (Fin 2)) (fun x ↦ x 0 + x 1) ∧
      ¬ IsProjectionOn (unitOpenBox (Fin 2)) (fun x ↦ x 0 + x 1) ∧
      IsMultiplicativeOn (unitOpenBox (Fin 2)) (fun x ↦ x 0 * x 1) ∧
      ¬ IsProjectionOn (unitOpenBox (Fin 2)) (fun x ↦ x 0 * x 1) := by
  let q : Fin 2 → ℝ := fun _ ↦ 1 / 4
  have hq : q ∈ unitOpenBox (Fin 2) := fun _ ↦ ⟨by norm_num, by norm_num⟩
  have hqq : q + q ∈ unitOpenBox (Fin 2) := fun _ ↦ ⟨by norm_num, by norm_num⟩
  have hqqm := mul_mem_unitOpenBox hq hq
  have hq0 := unitOpenBox_subset_posOrthant (Fin 2) hq
  refine ⟨fun x y _ ↦ by simp [Pi.add_apply]; ring,
    fun h ↦ by have := (h ⟨⟨hq0, hq0, hq, hq, hqq⟩, ⟨hq0, hq0, hq, hq, hqqm⟩⟩).2
               norm_num [q] at this,
    fun x y _ ↦ by simp [Pi.mul_apply]; ring,
    fun h ↦ by have := (h ⟨⟨hq0, hq0, hq, hq, hqq⟩, ⟨hq0, hq0, hq, hq, hqqm⟩⟩).1
               norm_num [q] at this⟩

end RadoBaker

section Extension

private lemma div_mem_unitOpenBox_of_lt {ι : Type*} {a b : ι → ℝ}
    (h : ∀ i, 0 < a i ∧ a i < b i) : a / b ∈ unitOpenBox ι := by
  rw [mem_unitOpenBox_iff]
  exact fun i ↦ ⟨div_pos (h i).1 ((h i).1.trans (h i).2),
    (div_lt_one ((h i).1.trans (h i).2)).mpr (h i).2⟩

private lemma mul_one_div_eq_div {ι : Type*} (a b : ι → ℝ) : (1 / b) * a = a / b := by
  ext i; simp only [Pi.mul_apply, Pi.div_apply, Pi.one_apply]; ring

private lemma inv_one_add_mem_unitOpenBox {ι : Type*} {x : ι → ℝ} (hx : x ∈ openPosOrthant ι) :
    1 / (1 + x) ∈ unitOpenBox ι :=
  div_mem_unitOpenBox_of_lt fun i ↦ ⟨zero_lt_one, lt_add_of_pos_right 1 (hx i)⟩

private lemma div_one_add_mem_unitOpenBox {ι : Type*} {x : ι → ℝ} (hx : x ∈ openPosOrthant ι) :
    x / (1 + x) ∈ unitOpenBox ι :=
  div_mem_unitOpenBox_of_lt fun i ↦ ⟨hx i, lt_one_add (x i)⟩

private lemma extend_aux_mem {ι : Type*} {x y : ι → ℝ}
    (hx : x ∈ openPosOrthant ι) (hy : y ∈ openPosOrthant ι) :
    (1 / (1 + x + x * y)) ∈ unitOpenBox ι ∧
      (1 / (1 + x + x * y)) * x ∈ unitOpenBox ι ∧
      (1 / (1 + x + x * y)) * (x * y) ∈ unitOpenBox ι ∧
      (1 / (1 + x)) * x ∈ unitOpenBox ι ∧
      (1 / (1 + y)) * y ∈ unitOpenBox ι ∧
      (1 / (1 + x * y)) * (x * y) ∈ unitOpenBox ι := by
  refine ⟨div_mem_unitOpenBox_of_lt fun i ↦ ⟨zero_lt_one, ?_⟩, ?_, ?_, ?_, ?_, ?_⟩
  · change (1 : ℝ) < 1 + x i + x i * y i; linarith [hx i, mul_pos (hx i) (hy i)]
  · rw [mul_one_div_eq_div]
    exact div_mem_unitOpenBox_of_lt fun i ↦ ⟨hx i, by
      change x i < 1 + x i + x i * y i; linarith [mul_pos (hx i) (hy i)]⟩
  · rw [mul_one_div_eq_div]
    exact div_mem_unitOpenBox_of_lt fun i ↦ ⟨mul_pos (hx i) (hy i), by
      change x i * y i < 1 + x i + x i * y i; linarith [hx i]⟩
  · rw [mul_one_div_eq_div]; exact div_one_add_mem_unitOpenBox hx
  · rw [mul_one_div_eq_div]; exact div_one_add_mem_unitOpenBox hy
  · rw [mul_one_div_eq_div]; exact div_one_add_mem_unitOpenBox (mul_mem_openPosOrthant hx hy)

private lemma unitOpenBox_pow_succ_mem {ι : Type*} {b : ι → ℝ} (hb : b ∈ unitOpenBox ι) :
    ∀ m : ℕ, b ^ (m + 1) ∈ unitOpenBox ι := by
  intro m; induction m with
  | zero => simpa using hb
  | succ m ihm => rw [pow_succ]; exact mul_mem_unitOpenBox ihm hb

private lemma isMultiplicativeOn_unitOpenBox_pow_succ {ι : Type*} {μ : (ι → ℝ) → ℝ}
    (hμ : IsMultiplicativeOn (unitOpenBox ι) μ) {b : ι → ℝ} (hb : b ∈ unitOpenBox ι) :
    ∀ m : ℕ, μ (b ^ (m + 1)) = μ b ^ (m + 1) := by
  intro m; induction m with
  | zero => simp
  | succ m ihm =>
    conv_lhs => rw [pow_succ]
    rw [(isMultiplicativeOn_unitOpenBox_iff.mp hμ) (unitOpenBox_pow_succ_mem hb m) hb, ihm]; rfl

private lemma eq_zero_on_unitOpenBox_of_exists_zero {ι : Type*} [Finite ι] {μ : (ι → ℝ) → ℝ}
    (hμ : IsMultiplicativeOn (unitOpenBox ι) μ) {a₀ : ι → ℝ} (ha₀ : a₀ ∈ unitOpenBox ι)
    (hzero : μ a₀ = 0) : ∀ b ∈ unitOpenBox ι, μ b = 0 := by
  intro b hb
  by_cases hne : Nonempty ι
  · have hpow : ∀ i : ι, ∃ n : ℕ, (b i) ^ n < a₀ i := fun i ↦
      exists_pow_lt_of_lt_one ((mem_unitOpenBox_iff.mp ha₀) i).1
        ((mem_unitOpenBox_iff.mp hb) i).2
    let n : ι → ℕ := fun i ↦ Classical.choose (hpow i)
    obtain ⟨N, hN⟩ := (Set.finite_range n).bddAbove
    let N' : ℕ := N + 1
    let c : ι → ℝ := fun i ↦ (b i) ^ N' / a₀ i
    have hc : c ∈ unitOpenBox ι := div_mem_unitOpenBox_of_lt fun i ↦ by
      have hb_mem := (mem_unitOpenBox_iff.mp hb) i
      have hle := pow_le_pow_of_le_one hb_mem.1.le hb_mem.2.le
        ((hN ⟨i, rfl⟩).trans (Nat.le_succ N))
      exact ⟨pow_pos hb_mem.1 N', hle.trans_lt (Classical.choose_spec (hpow i))⟩
    have hac : a₀ * c = b ^ N' := by
      ext i; have ha_ne : a₀ i ≠ 0 := ((mem_unitOpenBox_iff.mp ha₀) i).1.ne'
      simp only [Pi.mul_apply, Pi.pow_apply, c]; field_simp [ha_ne]
    have hmul := (isMultiplicativeOn_unitOpenBox_iff.mp hμ) ha₀ hc
    rw [hac, hzero, zero_mul, isMultiplicativeOn_unitOpenBox_pow_succ hμ hb N] at hmul
    by_contra hb0; exact pow_ne_zero (N + 1) hb0 hmul
  · have hba : b = a₀ := funext fun i ↦ False.elim (hne ⟨i⟩)
    rw [hba, hzero]

/-- Canonical extension of a multiplicative map `μ` on `Real.unitOpenBox ι` to
`Real.openPosOrthant ι`. -/
noncomputable def extendMultiplicative {ι : Type*} (μ : (ι → ℝ) → ℝ) (x : ι → ℝ) : ℝ :=
  by classical exact if ∀ a ∈ unitOpenBox ι, μ a ≠ 0 then μ (x / (1 + x)) / μ (1 / (1 + x)) else 0

/-- Definitional equality for `Real.extendMultiplicative`. -/
theorem extendMultiplicative_def {ι : Type*} (μ : (ι → ℝ) → ℝ) (x : ι → ℝ) :
    extendMultiplicative μ x =
      by classical exact
        if ∀ a ∈ unitOpenBox ι, μ a ≠ 0 then μ (x / (1 + x)) / μ (1 / (1 + x)) else 0 := rfl

private lemma multiplicative_div_ratio_eq {ι : Type*} {μ : (ι → ℝ) → ℝ}
    (hμ : IsMultiplicativeOn (unitOpenBox ι) μ) (hne : ∀ a ∈ unitOpenBox ι, μ a ≠ 0)
    {x u₁ u₂ : ι → ℝ} (hu₁ : u₁ ∈ unitOpenBox ι) (hu₂ : u₂ ∈ unitOpenBox ι)
    (hux₁ : u₁ * x ∈ unitOpenBox ι) (hux₂ : u₂ * x ∈ unitOpenBox ι) :
    μ (u₁ * x) / μ u₁ = μ (u₂ * x) / μ u₂ := by
  have h12 : μ u₁ * μ (u₂ * x) = μ u₂ * μ (u₁ * x) := by
    calc μ u₁ * μ (u₂ * x)
        = μ (u₁ * (u₂ * x)) := ((isMultiplicativeOn_unitOpenBox_iff.mp hμ) hu₁ hux₂).symm
      _ = μ (u₂ * (u₁ * x)) := by congr 1; ring
      _ = μ u₂ * μ (u₁ * x) := (isMultiplicativeOn_unitOpenBox_iff.mp hμ) hu₂ hux₁
  rw [div_eq_div_iff (hne u₁ hu₁) (hne u₂ hu₂)]; linarith

/-- `Real.extendMultiplicative μ` is multiplicative on `Real.openPosOrthant ι` whenever `μ` is
multiplicative on `Real.unitOpenBox ι`. -/
theorem isMultiplicativeOn_extendMultiplicative {ι : Type*} {μ : (ι → ℝ) → ℝ}
    (hμ : IsMultiplicativeOn (unitOpenBox ι) μ) :
    IsMultiplicativeOn (openPosOrthant ι) (extendMultiplicative μ) := by
  classical
  rw [isMultiplicativeOn_openPosOrthant_iff]; intro x y hx hy
  dsimp only [extendMultiplicative]; split_ifs with hne
  · let uy := 1 / (1 + y); let u := 1 / (1 + x + x * y)
    obtain ⟨hu, hu_x, hu_xy, hux_x, huy_y, huxy_xy⟩ := extend_aux_mem hx hy
    have hrx : μ (x / (1 + x)) / μ (1 / (1 + x)) = μ (u * x) / μ u := by
      simpa only [← mul_one_div_eq_div x (1 + x)] using
        multiplicative_div_ratio_eq hμ hne (inv_one_add_mem_unitOpenBox hx) hu hux_x hu_x
    have hrxy : μ ((x * y) / (1 + x * y)) / μ (1 / (1 + x * y)) = μ (u * (x * y)) / μ u := by
      simpa only [← mul_one_div_eq_div (x * y) (1 + x * y)] using
        multiplicative_div_ratio_eq hμ hne
          (inv_one_add_mem_unitOpenBox (mul_mem_openPosOrthant hx hy)) hu huxy_xy hu_xy
    have hmid : μ (u * x) * μ (uy * y) = μ uy * μ (u * (x * y)) := by
      rw [← (isMultiplicativeOn_unitOpenBox_iff.mp hμ) hu_x huy_y,
        show (u * x) * (uy * y) = uy * (u * (x * y)) by ring,
        (isMultiplicativeOn_unitOpenBox_iff.mp hμ) (inv_one_add_mem_unitOpenBox hy) hu_xy]
    rw [hrx, hrxy, ← mul_one_div_eq_div y (1 + y), div_mul_div_comm,
      div_eq_div_iff (hne u hu) (mul_ne_zero (hne u hu) (hne uy (inv_one_add_mem_unitOpenBox hy)))]
    calc μ (u * (x * y)) * (μ u * μ uy) = (μ uy * μ (u * (x * y))) * μ u := by ring
      _ = (μ (u * x) * μ (uy * y)) * μ u := by rw [← hmid]
  · rw [mul_zero]

/-- On `Real.unitOpenBox ι`, `Real.extendMultiplicative μ` agrees with `μ` for finite `ι`. -/
theorem extendMultiplicative_eq_of_mem_unitOpenBox {ι : Type*} [Finite ι] {μ : (ι → ℝ) → ℝ}
    (hμ : IsMultiplicativeOn (unitOpenBox ι) μ) {x : ι → ℝ} (hx : x ∈ unitOpenBox ι) :
    extendMultiplicative μ x = μ x := by
  classical
  dsimp only [extendMultiplicative]; split_ifs with hne
  · have h1x := inv_one_add_mem_unitOpenBox (unitOpenBox_subset_openPosOrthant ι hx)
    have hmul := (isMultiplicativeOn_unitOpenBox_iff.mp hμ) h1x hx
    rw [mul_one_div_eq_div] at hmul; rw [hmul]; exact mul_div_cancel_left₀ (μ x) (hne _ h1x)
  · push Not at hne; obtain ⟨a₀, ha₀, hzero⟩ := hne
    exact (eq_zero_on_unitOpenBox_of_exists_zero hμ ha₀ hzero x hx).symm

/-- Bundled specification of `Real.extendMultiplicative` for finite `ι`. -/
theorem extendMultiplicative_spec {ι : Type*} [Finite ι] {μ : (ι → ℝ) → ℝ}
    (hμ : IsMultiplicativeOn (unitOpenBox ι) μ) :
    IsMultiplicativeOn (openPosOrthant ι) (extendMultiplicative μ) ∧
      ∀ x ∈ unitOpenBox ι, extendMultiplicative μ x = μ x :=
  ⟨isMultiplicativeOn_extendMultiplicative hμ,
    fun _ hx ↦ extendMultiplicative_eq_of_mem_unitOpenBox hμ hx⟩

private lemma eq_zero_on_openPosOrthant_of_exists_zero {ι : Type*} {μ : (ι → ℝ) → ℝ}
    (hμ : IsMultiplicativeOn (openPosOrthant ι) μ) {a : ι → ℝ} (ha : a ∈ openPosOrthant ι)
    (hzero : μ a = 0) : ∀ x ∈ openPosOrthant ι, μ x = 0 := by
  have h1 : μ 1 = 0 := by
    have hmul := (isMultiplicativeOn_openPosOrthant_iff.mp hμ) ha (inv_mem_openPosOrthant ha)
    have ha_inv : a * a⁻¹ = 1 := by ext i; exact mul_inv_cancel₀ (ha i).ne'
    rw [ha_inv, hzero, zero_mul] at hmul; exact hmul
  intro x hx
  have hmul := (isMultiplicativeOn_openPosOrthant_iff.mp hμ) (one_mem_openPosOrthant ι) hx
  rwa [one_mul, h1, zero_mul] at hmul

/-- Any multiplicative map on `Real.openPosOrthant ι` agreeing with `μ` on `Real.unitOpenBox ι`
coincides with `Real.extendMultiplicative μ` on `Real.openPosOrthant ι`. -/
theorem extendMultiplicative_eq {ι : Type*} {μ μ' : (ι → ℝ) → ℝ}
    (hμ' : IsMultiplicativeOn (openPosOrthant ι) μ')
    (heq : ∀ x ∈ unitOpenBox ι, μ' x = μ x) :
    ∀ x ∈ openPosOrthant ι, μ' x = extendMultiplicative μ x := by
  classical
  dsimp only [extendMultiplicative]; split_ifs with hne
  · intro x hx
    have h1x := inv_one_add_mem_unitOpenBox hx
    have hm := (isMultiplicativeOn_openPosOrthant_iff.mp hμ')
      (unitOpenBox_subset_openPosOrthant ι h1x) hx
    rw [mul_one_div_eq_div, heq _ h1x, heq _ (div_one_add_mem_unitOpenBox hx)] at hm
    exact eq_div_of_mul_eq (hne _ h1x) (by rw [mul_comm, ← hm])
  · push Not at hne; obtain ⟨a₀, ha₀, ha0⟩ := hne
    exact eq_zero_on_openPosOrthant_of_exists_zero hμ'
      (unitOpenBox_subset_openPosOrthant ι ha₀) ((heq a₀ ha₀).trans ha0)

/-- Uniqueness of multiplicative extensions from `Real.unitOpenBox ι` to `Real.openPosOrthant ι`
for arbitrary index types `ι`. -/
theorem eqOn_openPosOrthant_of_isMultiplicativeOn {ι : Type*} {μ₁ μ₂ : (ι → ℝ) → ℝ}
    (h₁ : IsMultiplicativeOn (openPosOrthant ι) μ₁)
    (h₂ : IsMultiplicativeOn (openPosOrthant ι) μ₂)
    (heq : ∀ x ∈ unitOpenBox ι, μ₁ x = μ₂ x) :
    ∀ x ∈ openPosOrthant ι, μ₁ x = μ₂ x := fun x hx ↦
  (extendMultiplicative_eq h₁ (fun _ _ ↦ rfl) x hx).trans
    (extendMultiplicative_eq h₂ (fun y hy ↦ (heq y hy).symm) x hx).symm

/-- **Existence and uniqueness of multiplicative extensions** from `Real.unitOpenBox ι` to
`Real.openPosOrthant ι` for finite `ι`. -/
theorem existsUnique_isMultiplicativeOn_openPosOrthant {ι : Type*} [Finite ι]
    {μ : (ι → ℝ) → ℝ} (hμ : IsMultiplicativeOn (unitOpenBox ι) μ) :
    (∃ tildeμ : (ι → ℝ) → ℝ,
      IsMultiplicativeOn (openPosOrthant ι) tildeμ ∧ ∀ x ∈ unitOpenBox ι, tildeμ x = μ x) ∧
    ∀ μ₁ μ₂, IsMultiplicativeOn (openPosOrthant ι) μ₁ →
      IsMultiplicativeOn (openPosOrthant ι) μ₂ →
      (∀ x ∈ unitOpenBox ι, μ₁ x = μ₂ x) → ∀ x ∈ openPosOrthant ι, μ₁ x = μ₂ x :=
  ⟨⟨extendMultiplicative μ, extendMultiplicative_spec hμ⟩,
    fun _ _ h₁ h₂ heq ↦ eqOn_openPosOrthant_of_isMultiplicativeOn h₁ h₂ heq⟩

/-- Sharpness witness: on `ι = ℕ` (infinite index set), there exists a multiplicative map on
`Real.unitOpenBox ℕ` that admits no multiplicative extension to `Real.openPosOrthant ℕ`. -/
theorem not_exists_isMultiplicativeOn_openPosOrthant_nat :
    ∃ μ : (ℕ → ℝ) → ℝ, IsMultiplicativeOn (unitOpenBox ℕ) μ ∧
      ¬ ∃ tildeμ : (ℕ → ℝ) → ℝ,
        IsMultiplicativeOn (openPosOrthant ℕ) tildeμ ∧ ∀ x ∈ unitOpenBox ℕ, tildeμ x = μ x := by
  classical
  let μ : (ℕ → ℝ) → ℝ := fun x ↦ if ∃ δ : ℝ, 0 < δ ∧ ∀ n : ℕ, δ ≤ x n then 1 else 0
  refine ⟨μ, ?_, ?_⟩
  · rw [isMultiplicativeOn_unitOpenBox_iff]; intro x y hx hy
    rw [mem_unitOpenBox_iff] at hx hy
    have hiff : (∃ δ : ℝ, 0 < δ ∧ ∀ n : ℕ, δ ≤ (x * y) n) ↔
        (∃ δ : ℝ, 0 < δ ∧ ∀ n : ℕ, δ ≤ x n) ∧ (∃ δ : ℝ, 0 < δ ∧ ∀ n : ℕ, δ ≤ y n) :=
      ⟨fun ⟨δ, hδ, h⟩ ↦ ⟨⟨δ, hδ, fun n ↦ (h n).trans (by
          simp only [Pi.mul_apply]; nlinarith [hx n, hy n])⟩,
        ⟨δ, hδ, fun n ↦ (h n).trans (by
          simp only [Pi.mul_apply]; nlinarith [hx n, hy n])⟩⟩,
       fun ⟨⟨δ₁, hδ₁, h1⟩, ⟨δ₂, hδ₂, h2⟩⟩ ↦ ⟨δ₁ * δ₂, mul_pos hδ₁ hδ₂,
         fun n ↦ mul_le_mul (h1 n) (h2 n) hδ₂.le (hx n).1.le⟩⟩
    dsimp only [μ]; rw [hiff]
    by_cases hx' : ∃ δ : ℝ, 0 < δ ∧ ∀ n : ℕ, δ ≤ x n <;>
      by_cases hy' : ∃ δ : ℝ, 0 < δ ∧ ∀ n : ℕ, δ ≤ y n <;> simp [hx', hy']
  · rintro ⟨tildeμ, htilde, heq⟩
    have hμh : μ (fun _ ↦ 1 / 2) = 1 := by
      dsimp only [μ]; rw [ite_eq_left_iff]
      exact fun h ↦ absurd ⟨1 / 2, by norm_num, fun _ ↦ le_rfl⟩ h
    have ht1 : tildeμ 1 = 1 := by
      have hm := (isMultiplicativeOn_openPosOrthant_iff.mp htilde)
        (one_mem_openPosOrthant ℕ) (unitOpenBox_subset_openPosOrthant ℕ (half_mem_unitOpenBox ℕ))
      rw [one_mul, heq _ (half_mem_unitOpenBox ℕ), hμh] at hm; linarith
    let x : ℕ → ℝ := fun n ↦ 1 / (n + 2 : ℝ); let y : ℕ → ℝ := fun n ↦ (n + 2 : ℝ)
    have hx : x ∈ unitOpenBox ℕ := div_mem_unitOpenBox_of_lt fun n ↦
      ⟨zero_lt_one, by exact_mod_cast (by omega : 1 < n + 2)⟩
    have hy : y ∈ openPosOrthant ℕ := fun n ↦ by dsimp [y]; positivity
    have hμx : μ x = 0 := by
      dsimp only [μ]; rw [ite_eq_right_iff]
      rintro ⟨δ, hδ, hxδ⟩; obtain ⟨n, hn⟩ := exists_nat_gt (1 / δ)
      have hlt : x n < δ := by
        dsimp [x]; rw [div_lt_iff₀ (by positivity)]
        calc (1 : ℝ) = δ * (1 / δ) := (mul_div_cancel₀ 1 hδ.ne').symm
          _ < δ * (n + 2 : ℝ) := mul_lt_mul_of_pos_left (hn.trans (by linarith)) hδ
      linarith [hxδ n]
    have hxy : x * y = 1 := by
      ext n; have : (n + 2 : ℝ) ≠ 0 := by positivity
      simp only [Pi.mul_apply, Pi.one_apply, x, y]; field_simp [this]
    have hm := (isMultiplicativeOn_openPosOrthant_iff.mp htilde)
      (unitOpenBox_subset_openPosOrthant ℕ hx) hy
    rw [hxy, ht1, heq x hx, hμx, zero_mul] at hm; exact one_ne_zero hm

/-- Non-uniqueness witness on `Real.posOrthant ι`: for nonempty `ι`, both `1` and the indicator
of `Real.openPosOrthant ι` are multiplicative on `Real.posOrthant ι` and equal on
`Real.unitOpenBox ι`, yet disagree at `0`. -/
theorem exists_two_isMultiplicativeOn_posOrthant_eqOn_unitOpenBox (ι : Type*) [Nonempty ι] :
    ∃ μ₁ μ₂ : (ι → ℝ) → ℝ,
      IsMultiplicativeOn (posOrthant ι) μ₁ ∧ IsMultiplicativeOn (posOrthant ι) μ₂ ∧
      (∀ x ∈ unitOpenBox ι, μ₁ x = μ₂ x) ∧ ∃ x ∈ posOrthant ι, μ₁ x ≠ μ₂ x := by
  classical
  let μ₁ : (ι → ℝ) → ℝ := fun _ ↦ 1
  let μ₂ : (ι → ℝ) → ℝ := fun x ↦ if x ∈ openPosOrthant ι then 1 else 0
  have hmul_open : ∀ {x y : ι → ℝ}, x ∈ posOrthant ι → y ∈ posOrthant ι →
      (x * y ∈ openPosOrthant ι ↔ x ∈ openPosOrthant ι ∧ y ∈ openPosOrthant ι) := fun hx hy ↦
    ⟨fun hxy ↦ ⟨fun i ↦ lt_of_le_of_ne (hx i) fun h0 ↦ by have := hxy i; simp [← h0] at this,
      fun i ↦ lt_of_le_of_ne (hy i) fun h0 ↦ by have := hxy i; simp [← h0] at this⟩,
     fun ⟨hx', hy'⟩ ↦ mul_mem_openPosOrthant hx' hy'⟩
  refine ⟨μ₁, μ₂, isMultiplicativeOn_one (posOrthant ι), ?_, ?_, 0, zero_mem_posOrthant ι, ?_⟩
  · intro x y hp; dsimp only [μ₂]; rw [hmul_open hp.1 hp.2.1]
    by_cases hx : x ∈ openPosOrthant ι <;> by_cases hy : y ∈ openPosOrthant ι <;> simp [hx, hy]
  · intro x hx; dsimp only [μ₁, μ₂]; split_ifs with h
    · rfl
    · exact absurd (unitOpenBox_subset_openPosOrthant ι hx) h
  · dsimp only [μ₁, μ₂]; split_ifs with h
    · exact absurd h (zero_notMem_openPosOrthant ι)
    · norm_num

/-- Canonical extension of a logarithmic map `l` on `Real.unitOpenBox ι` to
`Real.openPosOrthant ι`. -/
noncomputable def extendLogarithmic {ι : Type*} (l : (ι → ℝ) → ℝ) (x : ι → ℝ) : ℝ :=
  l (x / (1 + x)) - l (1 / (1 + x))

/-- Definitional equality for `Real.extendLogarithmic`. -/
theorem extendLogarithmic_def {ι : Type*} (l : (ι → ℝ) → ℝ) (x : ι → ℝ) :
    extendLogarithmic l x = l (x / (1 + x)) - l (1 / (1 + x)) := rfl

private lemma logarithmic_sub_diff_eq {ι : Type*} {l : (ι → ℝ) → ℝ}
    (hl : IsLogarithmicOn (unitOpenBox ι) l) {x u₁ u₂ : ι → ℝ}
    (hu₁ : u₁ ∈ unitOpenBox ι) (hu₂ : u₂ ∈ unitOpenBox ι)
    (hux₁ : u₁ * x ∈ unitOpenBox ι) (hux₂ : u₂ * x ∈ unitOpenBox ι) :
    l (u₁ * x) - l u₁ = l (u₂ * x) - l u₂ := by
  have h12 : l u₁ + l (u₂ * x) = l u₂ + l (u₁ * x) := by
    calc l u₁ + l (u₂ * x)
        = l (u₁ * (u₂ * x)) := ((isLogarithmicOn_unitOpenBox_iff.mp hl) hu₁ hux₂).symm
      _ = l (u₂ * (u₁ * x)) := by congr 1; ring
      _ = l u₂ + l (u₁ * x) := (isLogarithmicOn_unitOpenBox_iff.mp hl) hu₂ hux₁
  linarith

/-- `Real.extendLogarithmic l` is logarithmic on `Real.openPosOrthant ι` whenever `l` is
logarithmic on `Real.unitOpenBox ι` (for arbitrary `ι`). -/
theorem isLogarithmicOn_extendLogarithmic {ι : Type*} {l : (ι → ℝ) → ℝ}
    (hl : IsLogarithmicOn (unitOpenBox ι) l) :
    IsLogarithmicOn (openPosOrthant ι) (extendLogarithmic l) := by
  rw [isLogarithmicOn_openPosOrthant_iff]; intro x y hx hy
  let uy := 1 / (1 + y); let u := 1 / (1 + x + x * y)
  obtain ⟨hu, hu_x, hu_xy, hux_x, huy_y, huxy_xy⟩ := extend_aux_mem hx hy
  have hrx : l (x / (1 + x)) - l (1 / (1 + x)) = l (u * x) - l u := by
    simpa only [← mul_one_div_eq_div x (1 + x)] using
      logarithmic_sub_diff_eq hl (inv_one_add_mem_unitOpenBox hx) hu hux_x hu_x
  have hrxy : l ((x * y) / (1 + x * y)) - l (1 / (1 + x * y)) = l (u * (x * y)) - l u := by
    simpa only [← mul_one_div_eq_div (x * y) (1 + x * y)] using
      logarithmic_sub_diff_eq hl (inv_one_add_mem_unitOpenBox (mul_mem_openPosOrthant hx hy))
        hu huxy_xy hu_xy
  have hmid : l (u * x) + l (uy * y) = l uy + l (u * (x * y)) := by
    rw [← (isLogarithmicOn_unitOpenBox_iff.mp hl) hu_x huy_y,
      show (u * x) * (uy * y) = uy * (u * (x * y)) by ring,
      (isLogarithmicOn_unitOpenBox_iff.mp hl) (inv_one_add_mem_unitOpenBox hy) hu_xy]
  simp only [extendLogarithmic]; rw [hrx, hrxy, ← mul_one_div_eq_div y (1 + y)]; linarith

/-- On `Real.unitOpenBox ι`, `Real.extendLogarithmic l` agrees with `l`. -/
theorem extendLogarithmic_eq_of_mem_unitOpenBox {ι : Type*} {l : (ι → ℝ) → ℝ}
    (hl : IsLogarithmicOn (unitOpenBox ι) l) {x : ι → ℝ} (hx : x ∈ unitOpenBox ι) :
    extendLogarithmic l x = l x := by
  have h1x := inv_one_add_mem_unitOpenBox (unitOpenBox_subset_openPosOrthant ι hx)
  have hadd := (isLogarithmicOn_unitOpenBox_iff.mp hl) h1x hx
  rw [mul_one_div_eq_div] at hadd; simp only [extendLogarithmic, hadd]; ring

/-- Bundled specification of `Real.extendLogarithmic`. -/
theorem extendLogarithmic_spec {ι : Type*} {l : (ι → ℝ) → ℝ}
    (hl : IsLogarithmicOn (unitOpenBox ι) l) :
    IsLogarithmicOn (openPosOrthant ι) (extendLogarithmic l) ∧
      ∀ x ∈ unitOpenBox ι, extendLogarithmic l x = l x :=
  ⟨isLogarithmicOn_extendLogarithmic hl, fun _ hx ↦ extendLogarithmic_eq_of_mem_unitOpenBox hl hx⟩

/-- Any logarithmic map on `Real.openPosOrthant ι` agreeing with `l` on `Real.unitOpenBox ι`
coincides with `Real.extendLogarithmic l` on `Real.openPosOrthant ι`. -/
theorem extendLogarithmic_eq {ι : Type*} {l l' : (ι → ℝ) → ℝ}
    (hl' : IsLogarithmicOn (openPosOrthant ι) l')
    (heq : ∀ x ∈ unitOpenBox ι, l' x = l x) :
    ∀ x ∈ openPosOrthant ι, l' x = extendLogarithmic l x := by
  intro x hx; have h1x := inv_one_add_mem_unitOpenBox hx
  have hm := (isLogarithmicOn_openPosOrthant_iff.mp hl')
    (unitOpenBox_subset_openPosOrthant ι h1x) hx
  rw [mul_one_div_eq_div, heq _ h1x, heq _ (div_one_add_mem_unitOpenBox hx)] at hm
  simp only [extendLogarithmic]; linarith

/-- Uniqueness of logarithmic extensions from `Real.unitOpenBox ι` to `Real.openPosOrthant ι`. -/
theorem eqOn_openPosOrthant_of_isLogarithmicOn {ι : Type*} {l₁ l₂ : (ι → ℝ) → ℝ}
    (h₁ : IsLogarithmicOn (openPosOrthant ι) l₁)
    (h₂ : IsLogarithmicOn (openPosOrthant ι) l₂)
    (heq : ∀ x ∈ unitOpenBox ι, l₁ x = l₂ x) :
    ∀ x ∈ openPosOrthant ι, l₁ x = l₂ x := fun x hx ↦
  (extendLogarithmic_eq h₁ (fun _ _ ↦ rfl) x hx).trans
    (extendLogarithmic_eq h₂ (fun y hy ↦ (heq y hy).symm) x hx).symm

/-- **Existence and uniqueness of logarithmic extensions** from `Real.unitOpenBox ι` to
`Real.openPosOrthant ι` for arbitrary index types `ι`. -/
theorem existsUnique_isLogarithmicOn_openPosOrthant {ι : Type*} {l : (ι → ℝ) → ℝ}
    (hl : IsLogarithmicOn (unitOpenBox ι) l) :
    (∃ tildel : (ι → ℝ) → ℝ,
      IsLogarithmicOn (openPosOrthant ι) tildel ∧ ∀ x ∈ unitOpenBox ι, tildel x = l x) ∧
    ∀ l₁ l₂, IsLogarithmicOn (openPosOrthant ι) l₁ →
      IsLogarithmicOn (openPosOrthant ι) l₂ →
      (∀ x ∈ unitOpenBox ι, l₁ x = l₂ x) → ∀ x ∈ openPosOrthant ι, l₁ x = l₂ x :=
  ⟨⟨extendLogarithmic l, extendLogarithmic_spec hl⟩,
    fun _ _ h₁ h₂ heq ↦ eqOn_openPosOrthant_of_isLogarithmicOn h₁ h₂ heq⟩

end Extension

section Symmetry

private lemma unitOpenBox_half_decomp {ι : Type*} {x y : ι → ℝ}
    (hx : x ∈ unitOpenBox ι) (hy : y ∈ unitOpenBox ι) :
    ∃ s t : ι → ℝ, s ∈ unitOpenBox ι ∧ t ∈ unitOpenBox ι ∧ 1 - t ∈ unitOpenBox ι ∧
      s * t = (fun _ ↦ 1 / 2) * x ∧ s * (1 - t) = (fun _ ↦ 1 / 2) * y := by
  have hxo := unitOpenBox_subset_openPosOrthant ι hx
  have hyo := unitOpenBox_subset_openPosOrthant ι hy
  let s : ι → ℝ := (x + y) / 2; let t : ι → ℝ := x / (x + y)
  have hs : s ∈ unitOpenBox ι := by
    rw [mem_unitOpenBox_iff] at hx hy ⊢; intro i
    simp only [s, Pi.div_apply, Pi.add_apply, Pi.ofNat_apply]
    exact ⟨by linarith [(hx i).1, (hy i).1], by linarith [(hx i).2, (hy i).2]⟩
  have ht := div_add_mem_unitOpenBox hxo hyo
  refine ⟨s, t, hs, ht, one_sub_mem_unitOpenBox ht, ?_, ?_⟩
  · ext i; have hne : x i + y i ≠ 0 := (add_pos (hxo i) (hyo i)).ne'
    simp only [s, t, Pi.mul_apply, Pi.div_apply, Pi.add_apply, Pi.ofNat_apply]; field_simp [hne]
  · ext i; have hne : x i + y i ≠ 0 := (add_pos (hxo i) (hyo i)).ne'
    have hsub := congrFun (one_sub_div_add_eq hxo hyo) i
    simp only [s, t, Pi.mul_apply, Pi.div_apply, Pi.add_apply, Pi.sub_apply,
      Pi.ofNat_apply] at hsub ⊢
    rw [hsub]; field_simp [hne]

/-- **Symmetry cancellation for multiplicative maps on `Real.unitOpenBox ι`**: if `μ` is
multiplicative on `Real.unitOpenBox ι` and symmetric under `x ↦ 1 - x`, then either `μ ≡ 0` or
`μ ≡ 1` on `Real.unitOpenBox ι`. -/
theorem eq_zero_or_one_of_isMultiplicativeOn_sym {ι : Type*} {μ : (ι → ℝ) → ℝ}
    (hμ : IsMultiplicativeOn (unitOpenBox ι) μ)
    (hsym : ∀ x ∈ unitOpenBox ι, μ (1 - x) = μ x) :
    (∀ x ∈ unitOpenBox ι, μ x = 0) ∨ (∀ x ∈ unitOpenBox ι, μ x = 1) := by
  let h : ι → ℝ := fun _ ↦ 1 / 2; have hh := half_mem_unitOpenBox ι
  have hmul_eq : ∀ x ∈ unitOpenBox ι, ∀ y ∈ unitOpenBox ι, μ h * μ x = μ h * μ y := by
    intro x hx y hy; obtain ⟨s, t, hs, ht, h1t, hst, hs1t⟩ := unitOpenBox_half_decomp hx hy
    have m := isMultiplicativeOn_unitOpenBox_iff.mp hμ
    rw [← m hh hx]; dsimp only [h]
    rw [← hst, m hs ht, ← hsym t ht, ← m hs h1t, hs1t, m hh hy]
  by_cases hh0 : μ h = 0
  · left; intro x hx; let w := 2 * (x * (1 - x))
    have hw : w ∈ unitOpenBox ι := by
      rw [mem_unitOpenBox_iff] at hx ⊢; intro i
      have hsq : 0 ≤ (x i - 1 / 2) ^ 2 := sq_nonneg _
      simp only [w, Pi.mul_apply, Pi.ofNat_apply, Pi.sub_apply]
      exact ⟨mul_pos two_pos (mul_pos (hx i).1 (sub_pos.mpr (hx i).2)), by linarith⟩
    have hhw : h * w = x * (1 - x) := by
      ext i; simp only [h, w, Pi.mul_apply, Pi.ofNat_apply, Pi.sub_apply]; ring
    have m := isMultiplicativeOn_unitOpenBox_iff.mp hμ
    have hm1 := m hx (one_sub_mem_unitOpenBox hx)
    rw [hsym x hx, ← hhw, m hh hw, hh0, zero_mul] at hm1
    exact mul_self_eq_zero.mp hm1.symm
  · right
    have hh1 : μ h = 1 := by
      have hhh := (isMultiplicativeOn_unitOpenBox_iff.mp hμ) hh hh
      have h_sq := mul_left_cancel₀ hh0 (hmul_eq (h * h) (mul_mem_unitOpenBox hh hh) h hh)
      exact mul_left_cancel₀ hh0 (by linarith)
    intro x hx; rw [mul_left_cancel₀ hh0 (hmul_eq x hx h hh), hh1]

/-- **Symmetry cancellation for logarithmic maps on `Real.unitOpenBox ι`**: if `l` is
logarithmic on `Real.unitOpenBox ι` and symmetric under `x ↦ 1 - x`, then `l ≡ 0` on
`Real.unitOpenBox ι`. -/
theorem eq_zero_of_isLogarithmicOn_sym {ι : Type*} {l : (ι → ℝ) → ℝ}
    (hl : IsLogarithmicOn (unitOpenBox ι) l)
    (hsym : ∀ x ∈ unitOpenBox ι, l (1 - x) = l x) :
    ∀ x ∈ unitOpenBox ι, l x = 0 := by
  let h : ι → ℝ := fun _ ↦ 1 / 2; have hh := half_mem_unitOpenBox ι
  have hadd_eq : ∀ x ∈ unitOpenBox ι, ∀ y ∈ unitOpenBox ι, l h + l x = l h + l y := by
    intro x hx y hy; obtain ⟨s, t, hs, ht, h1t, hst, hs1t⟩ := unitOpenBox_half_decomp hx hy
    have m := isLogarithmicOn_unitOpenBox_iff.mp hl
    rw [← m hh hx]; dsimp only [h]
    rw [← hst, m hs ht, ← hsym t ht, ← m hs h1t, hs1t, m hh hy]
  have hh0 : l h = 0 := by
    have heq := hadd_eq (h * h) (mul_mem_unitOpenBox hh hh) h hh
    have hhh := (isLogarithmicOn_unitOpenBox_iff.mp hl) hh hh; linarith
  intro x hx; linarith [hadd_eq x hx h hh]

end Symmetry

section FactorizationAndContinuity

private lemma update_one_mem_posOrthant {ι : Type*} [DecidableEq ι] (i : ι) {t : ℝ} (ht : 0 ≤ t) :
    Function.update (1 : ι → ℝ) i t ∈ posOrthant ι :=
  fun j ↦ by by_cases hji : j = i <;> simp [hji, ht]

private lemma update_one_mem_openPosOrthant {ι : Type*} [DecidableEq ι] (i : ι) {t : ℝ}
    (ht : 0 < t) : Function.update (1 : ι → ℝ) i t ∈ openPosOrthant ι :=
  fun j ↦ by by_cases hji : j = i <;> simp [hji, ht]

private lemma update_one_mul {ι : Type*} [DecidableEq ι] (i : ι) (a b : ℝ) :
    Function.update (1 : ι → ℝ) i (a * b) =
      Function.update (1 : ι → ℝ) i a * Function.update (1 : ι → ℝ) i b := by
  ext j; by_cases hji : j = i <;> simp [hji]

private lemma prod_update_one_eq {ι : Type*} [Fintype ι] [DecidableEq ι] (x : ι → ℝ) :
    (∏ i : ι, Function.update (1 : ι → ℝ) i (x i)) = x := by
  ext j; rw [Finset.prod_apply]
  calc (∏ i : ι, Function.update (1 : ι → ℝ) i (x i) j)
      = ∏ i : ι, (if j = i then x j else 1) :=
          Finset.prod_congr rfl fun i _ ↦ by by_cases hij : j = i <;> simp [hij]
    _ = x j := by simp

private lemma isMultiplicativeOn_finset_prod {ι : Type*} {I : Set (ι → ℝ)} {μ : (ι → ℝ) → ℝ}
    (hμ : IsMultiplicativeOn I μ) (h1I : (1 : ι → ℝ) ∈ I) (h1μ : μ 1 = 1)
    (hI_mul : ∀ ⦃x y : ι → ℝ⦄, x ∈ I → y ∈ I → x * y ∈ I)
    (hI_pos : ∀ ⦃x : ι → ℝ⦄, x ∈ I → x ∈ posOrthant ι) {κ : Type*} (s : Finset κ)
    (f : κ → ι → ℝ) (hf : ∀ k ∈ s, f k ∈ I) :
    (∏ k ∈ s, f k) ∈ I ∧ μ (∏ k ∈ s, f k) = ∏ k ∈ s, μ (f k) := by
  classical
  induction s using Finset.induction with
  | empty => simp [h1I, h1μ]
  | @insert a s has ih =>
    have haI := hf a (Finset.mem_insert_self a s)
    obtain ⟨hsI, hsμ⟩ := ih fun k hk ↦ hf k (Finset.mem_insert_of_mem hk)
    rw [Finset.prod_insert has, Finset.prod_insert has]
    have hm : μ (f a * ∏ k ∈ s, f k) = μ (f a) * μ (∏ k ∈ s, f k) :=
      hμ ⟨hI_pos haI, hI_pos hsI, haI, hsI, hI_mul haI hsI⟩
    exact ⟨hI_mul haI hsI, by rw [hm, hsμ]⟩

private lemma isLogarithmicOn_eq_sum_update {ι : Type*} [Fintype ι] [DecidableEq ι]
    {l : (ι → ℝ) → ℝ} (hl : IsLogarithmicOn (openPosOrthant ι) l) :
    ∀ x ∈ openPosOrthant ι, l x = ∑ i, l (Function.update (1 : ι → ℝ) i (x i)) := by
  classical
  have hl1 : l 1 = 0 := by
    have hm := (isLogarithmicOn_openPosOrthant_iff.mp hl)
      (one_mem_openPosOrthant ι) (one_mem_openPosOrthant ι)
    rw [one_mul] at hm; linarith
  have hprod : ∀ s : Finset ι, ∀ f : ι → ι → ℝ, (∀ i ∈ s, f i ∈ openPosOrthant ι) →
      (∏ i ∈ s, f i) ∈ openPosOrthant ι ∧ l (∏ i ∈ s, f i) = ∑ i ∈ s, l (f i) := by
    intro s f hf; induction s using Finset.induction with
    | empty => simp [one_mem_openPosOrthant ι, hl1]
    | @insert a s has ih =>
      have ha := hf a (Finset.mem_insert_self a s)
      obtain ⟨hs, hls⟩ := ih fun i hi ↦ hf i (Finset.mem_insert_of_mem hi)
      rw [Finset.prod_insert has, Finset.sum_insert has]
      exact ⟨mul_mem_openPosOrthant ha hs,
        ((isLogarithmicOn_openPosOrthant_iff.mp hl) ha hs).trans (by rw [hls])⟩
  intro x hx
  have hres := (hprod Finset.univ (fun i ↦ Function.update (1 : ι → ℝ) i (x i))
    fun i _ ↦ update_one_mem_openPosOrthant i (hx i)).2
  rwa [prod_update_one_eq x] at hres

private lemma isMultiplicativeOn_coord_prod {ι : Type*} [Fintype ι] [Nonempty ι]
    [DecidableEq ι] {I : Set (ι → ℝ)} {μ : (ι → ℝ) → ℝ} (hμ : IsMultiplicativeOn I μ)
    (h1I : (1 : ι → ℝ) ∈ I) (hI_mul : ∀ ⦃x y : ι → ℝ⦄, x ∈ I → y ∈ I → x * y ∈ I)
    (hI_pos : ∀ ⦃x : ι → ℝ⦄, x ∈ I → x ∈ posOrthant ι)
    (hI_upd : ∀ x ∈ I, ∀ i : ι, Function.update (1 : ι → ℝ) i (x i) ∈ I)
    (h_one : μ 1 = 0 ∨ μ 1 = 1) :
    ∃ μ_coord : ι → ℝ → ℝ, (∀ i ⦃a b : ℝ⦄, Function.update (1 : ι → ℝ) i a ∈ I →
        Function.update (1 : ι → ℝ) i b ∈ I →
        μ_coord i (a * b) = μ_coord i a * μ_coord i b) ∧
      ∀ x ∈ I, μ x = ∏ i, μ_coord i (x i) := by
  rcases h_one with h0 | h11
  · refine ⟨fun _ _ ↦ 0, fun _ _ _ _ _ ↦ by simp, fun x hx ↦ ?_⟩
    have hm := hμ ⟨hI_pos h1I, hI_pos hx, h1I, hx, by simpa only [one_mul] using hx⟩
    rw [one_mul, h0, zero_mul] at hm; simp [hm]
  · refine ⟨fun i t ↦ μ (Function.update (1 : ι → ℝ) i t), fun i a b ha hb ↦ ?_, fun x hx ↦ ?_⟩
    · dsimp only; rw [update_one_mul]
      exact hμ ⟨hI_pos ha, hI_pos hb, ha, hb, hI_mul ha hb⟩
    · have hp := (isMultiplicativeOn_finset_prod hμ h1I h11 hI_mul hI_pos Finset.univ
        (fun i ↦ Function.update (1 : ι → ℝ) i (x i)) fun i _ ↦ hI_upd x hx i).2
      rwa [prod_update_one_eq x] at hp

/-- **Coordinate factorization of multiplicative maps on `Real.posOrthant ι`** for finite
nonempty `ι`. -/
theorem isMultiplicativeOn_posOrthant_iff_prod {ι : Type*} [Fintype ι] [Nonempty ι]
    {μ : (ι → ℝ) → ℝ} :
    IsMultiplicativeOn (posOrthant ι) μ ↔
      ∃ μ_coord : ι → ℝ → ℝ,
        (∀ i ⦃a b : ℝ⦄, 0 ≤ a → 0 ≤ b → μ_coord i (a * b) = μ_coord i a * μ_coord i b) ∧
        ∀ x ∈ posOrthant ι, μ x = ∏ i, μ_coord i (x i) := by
  classical
  constructor
  · intro hμ
    have h1 : μ 1 = 0 ∨ μ 1 = 1 := by
      have hm := hμ ⟨one_mem_posOrthant ι, one_mem_posOrthant ι, one_mem_posOrthant ι,
        one_mem_posOrthant ι, by simpa only [one_mul] using one_mem_posOrthant ι⟩
      rw [one_mul] at hm
      exact (mul_eq_zero.mp (show μ 1 * (μ 1 - 1) = 0 by linarith)).imp id sub_eq_zero.mp
    obtain ⟨μ_coord, hc, heq⟩ := isMultiplicativeOn_coord_prod hμ (one_mem_posOrthant ι)
      (fun _ _ ha hb ↦ mul_mem_posOrthant ha hb) (fun _ h ↦ h)
      (fun x hx i ↦ update_one_mem_posOrthant i (hx i)) h1
    exact ⟨μ_coord, fun i a b ha hb ↦
      hc i (update_one_mem_posOrthant i ha) (update_one_mem_posOrthant i hb), heq⟩
  · rintro ⟨μ_coord, hcoord, heq⟩ x y hp
    rw [heq _ hp.2.2.2.2, heq _ hp.2.2.1, heq _ hp.2.2.2.1, ← Finset.prod_mul_distrib]
    exact Finset.prod_congr rfl fun i _ ↦ hcoord i (hp.1 i) (hp.2.1 i)

/-- Sharpness witness: coordinate product factorization fails for `ι = Empty` when `μ ≡ 0`. -/
theorem not_isMultiplicativeOn_posOrthant_iff_prod_empty :
    IsMultiplicativeOn (posOrthant Empty) (fun _ ↦ 0) ∧
      ¬ ∃ μ_coord : Empty → ℝ → ℝ,
        ∀ x ∈ posOrthant Empty, (0 : ℝ) = ∏ i, μ_coord i (x i) := by
  refine ⟨by simp, fun ⟨_, h⟩ ↦ ?_⟩
  have h0 := h 0 (zero_mem_posOrthant Empty); simp at h0

/-- **Coordinate factorization of multiplicative maps on `Real.openPosOrthant ι`** for finite
nonempty `ι`. -/
theorem isMultiplicativeOn_openPosOrthant_iff_prod {ι : Type*} [Fintype ι] [Nonempty ι]
    {μ : (ι → ℝ) → ℝ} :
    IsMultiplicativeOn (openPosOrthant ι) μ ↔
      ∃ μ_coord : ι → ℝ → ℝ,
        (∀ i ⦃a b : ℝ⦄, 0 < a → 0 < b → μ_coord i (a * b) = μ_coord i a * μ_coord i b) ∧
        ∀ x ∈ openPosOrthant ι, μ x = ∏ i, μ_coord i (x i) := by
  classical
  constructor
  · intro hμ
    have h1 : μ 1 = 0 ∨ μ 1 = 1 := by
      have hm := (isMultiplicativeOn_openPosOrthant_iff.mp hμ)
        (one_mem_openPosOrthant ι) (one_mem_openPosOrthant ι)
      rw [one_mul] at hm
      exact (mul_eq_zero.mp (show μ 1 * (μ 1 - 1) = 0 by linarith)).imp id sub_eq_zero.mp
    obtain ⟨μ_coord, hc, heq⟩ := isMultiplicativeOn_coord_prod hμ (one_mem_openPosOrthant ι)
      (fun _ _ ha hb ↦ mul_mem_openPosOrthant ha hb)
      (fun _ h ↦ openPosOrthant_subset_posOrthant ι h)
      (fun x hx i ↦ update_one_mem_openPosOrthant i (hx i)) h1
    exact ⟨μ_coord, fun i a b ha hb ↦
      hc i (update_one_mem_openPosOrthant i ha) (update_one_mem_openPosOrthant i hb), heq⟩
  · rintro ⟨μ_coord, hcoord, heq⟩
    rw [isMultiplicativeOn_openPosOrthant_iff]; intro x y hx hy
    rw [heq _ (mul_mem_openPosOrthant hx hy), heq _ hx, heq _ hy, ← Finset.prod_mul_distrib]
    exact Finset.prod_congr rfl fun i _ ↦ hcoord i (hx i) (hy i)

/-- **Coordinate factorization of logarithmic maps on `Real.openPosOrthant ι`** for finite `ι`. -/
theorem isLogarithmicOn_openPosOrthant_iff_sum {ι : Type*} [Fintype ι] {l : (ι → ℝ) → ℝ} :
    IsLogarithmicOn (openPosOrthant ι) l ↔
      ∃ l_coord : ι → ℝ → ℝ,
        (∀ i ⦃a b : ℝ⦄, 0 < a → 0 < b → l_coord i (a * b) = l_coord i a + l_coord i b) ∧
        ∀ x ∈ openPosOrthant ι, l x = ∑ i, l_coord i (x i) := by
  classical
  constructor
  · intro hl
    refine ⟨fun i t ↦ l (Function.update (1 : ι → ℝ) i t), fun i a b ha hb ↦ ?_,
      isLogarithmicOn_eq_sum_update hl⟩
    dsimp only; rw [update_one_mul]
    exact (isLogarithmicOn_openPosOrthant_iff.mp hl)
      (update_one_mem_openPosOrthant i ha) (update_one_mem_openPosOrthant i hb)
  · rintro ⟨l_coord, hcoord, heq⟩
    rw [isLogarithmicOn_openPosOrthant_iff]; intro x y hx hy
    rw [heq _ (mul_mem_openPosOrthant hx hy), heq _ hx, heq _ hy, ← Finset.sum_add_distrib]
    exact Finset.sum_congr rfl fun i _ ↦ hcoord i (hx i) (hy i)

/-- **Continuous 1D logarithmic Cauchy equation on `(0, ∞)`**: `l` is continuous on `Set.Ioi 0`
and satisfies `l (a * b) = l a + l b` for `0 < a, b` if and only if `l x = c * Real.log x` on
`(0, ∞)` for some `c : ℝ`. -/
theorem continuousOn_Ioi_logarithmic_iff {l : ℝ → ℝ} :
    (ContinuousOn l (Set.Ioi (0 : ℝ)) ∧ ∀ ⦃a b : ℝ⦄, 0 < a → 0 < b → l (a * b) = l a + l b) ↔
      ∃ c : ℝ, ∀ x : ℝ, 0 < x → l x = c * Real.log x := by
  simp [Real.log_cauchy_continuousOn_iff]

/-- **Continuous 1D multiplicative Cauchy equation on `(0, ∞)`**: `μ` is continuous on `Set.Ioi 0`
and satisfies `μ (a * b) = μ a * μ b` for `0 < a, b` if and only if either `μ ≡ 0` on `(0, ∞)` or
`μ x = x ^ α` on `(0, ∞)` for some `α : ℝ`. -/
theorem continuousOn_Ioi_multiplicative_iff {μ : ℝ → ℝ} :
    (ContinuousOn μ (Set.Ioi (0 : ℝ)) ∧ ∀ ⦃a b : ℝ⦄, 0 < a → 0 < b → μ (a * b) = μ a * μ b) ↔
      (∀ x > 0, μ x = 0) ∨ ∃ α : ℝ, ∀ x > 0, μ x = x ^ α := by
  constructor
  · rintro ⟨hc, hmul⟩
    by_cases hall : ∀ x > 0, μ x ≠ 0
    · right
      have hpos : ∀ x > 0, 0 < μ x := fun x hx ↦ by
        have hsq : μ x = μ (√x) * μ (√x) := by
          rw [← hmul (Real.sqrt_pos.mpr hx) (Real.sqrt_pos.mpr hx), Real.mul_self_sqrt hx.le]
        exact lt_of_le_of_ne (by rw [hsq]; exact mul_self_nonneg _) (hall x hx).symm
      have hlog_c : ContinuousOn (fun x ↦ Real.log (μ x)) (Set.Ioi 0) :=
        Real.continuousOn_log.comp hc fun x hx ↦ (hpos x hx).ne'
      have hlog_mul : ∀ ⦃a b : ℝ⦄, 0 < a → 0 < b →
          Real.log (μ (a * b)) = Real.log (μ a) + Real.log (μ b) := fun a b ha hb ↦ by
        rw [hmul ha hb, Real.log_mul (hpos a ha).ne' (hpos b hb).ne']
      obtain ⟨α, hα⟩ := continuousOn_Ioi_logarithmic_iff.mp ⟨hlog_c, hlog_mul⟩
      refine ⟨α, fun x hx ↦ ?_⟩
      calc μ x = Real.exp (Real.log (μ x)) := (Real.exp_log (hpos x hx)).symm
        _ = Real.exp (α * Real.log x) := by rw [hα x hx]
        _ = x ^ α := by rw [Real.rpow_def_of_pos hx α, mul_comm]
    · left; push Not at hall; obtain ⟨x₀, hx₀, hx₀0⟩ := hall; intro x hx
      have hmul' := hmul hx₀ (div_pos hx hx₀)
      rwa [mul_div_cancel₀ x hx₀.ne', hx₀0, zero_mul] at hmul'
  · rintro (hz | ⟨α, hpow⟩)
    · exact ⟨continuousOn_const.congr fun x hx ↦ hz x hx, fun a b ha hb ↦ by
        rw [hz (a * b) (mul_pos ha hb), hz a ha, hz b hb, mul_zero]⟩
    · refine ⟨ContinuousOn.congr (fun x hx ↦ (Real.continuousAt_rpow_const x α
          (Or.inl (Set.mem_Ioi.mp hx).ne')).continuousWithinAt) (fun x hx ↦ hpow x hx),
        fun a b ha hb ↦ by rw [hpow (a * b) (mul_pos ha hb), hpow a ha, hpow b hb,
          Real.mul_rpow ha.le hb.le]⟩

/-- **Continuous 1D multiplicative Cauchy equation on `[0, ∞)`**: `μ` is continuous on `Set.Ici 0`
and satisfies `μ (a * b) = μ a * μ b` for `0 ≤ a, b` if and only if either `μ ≡ 0` on `[0, ∞)` or
`μ x = x ^ α` on `[0, ∞)` for some `α ≥ 0`. -/
theorem continuousOn_Ici_zero_multiplicative_iff {μ : ℝ → ℝ} :
    (ContinuousOn μ (Set.Ici (0 : ℝ)) ∧ ∀ ⦃a b : ℝ⦄, 0 ≤ a → 0 ≤ b → μ (a * b) = μ a * μ b) ↔
      (∀ x ≥ 0, μ x = 0) ∨ ∃ α : ℝ, 0 ≤ α ∧ ∀ x ≥ 0, μ x = x ^ α := by
  constructor
  · rintro ⟨hc, hmul⟩
    rcases continuousOn_Ioi_multiplicative_iff.mp ⟨hc.mono Set.Ioi_subset_Ici_self,
        fun _ _ ha hb ↦ hmul ha.le hb.le⟩ with hz | ⟨α, hpow⟩
    · left; intro x hx
      rcases eq_or_lt_of_le hx with rfl | hx_pos
      · have hm := hmul le_rfl zero_le_one; rwa [zero_mul, hz 1 zero_lt_one, mul_zero] at hm
      · exact hz x hx_pos
    · right
      have hc0 := (hc 0 (Set.mem_Ici.mpr le_rfl)).tendsto.mono_left
        (nhdsWithin_mono 0 Set.Ioi_subset_Ici_self)
      have hα_nonneg : 0 ≤ α := by
        by_contra hα_neg; push Not at hα_neg
        let M : ℝ := |μ 0| + 2; have hMpos : 0 < M := by positivity
        have hev0 : ∀ᶠ x in nhdsWithin (0 : ℝ) (Set.Ioi 0), x ∈ Set.Ioi (0 : ℝ) :=
          self_mem_nhdsWithin
        have hev2 : ∀ᶠ x in nhdsWithin (0 : ℝ) (Set.Ioi 0), x < M ^ (α⁻¹) :=
          (nhdsWithin_le_nhds : nhdsWithin (0 : ℝ) (Set.Ioi 0) ≤ nhds 0)
            (Iio_mem_nhds (Real.rpow_pos_of_pos hMpos _))
        obtain ⟨x, hxpos, hxM, hxdist⟩ :=
          (hev0.and (hev2.and (hc0 (Metric.ball_mem_nhds (μ 0) zero_lt_one)))).exists
        have hrpow_gt : M < x ^ α := by
          have hinv := Real.rpow_lt_rpow_of_neg hxpos hxM hα_neg
          rwa [← Real.rpow_mul hMpos.le, inv_mul_cancel₀ hα_neg.ne, Real.rpow_one] at hinv
        rw [Metric.mem_ball, Real.dist_eq, hpow x hxpos, abs_sub_lt_iff] at hxdist
        linarith [le_abs_self (μ 0)]
      refine ⟨α, hα_nonneg, fun x hx ↦ ?_⟩
      rcases eq_or_lt_of_le hx with rfl | hx_pos
      · have h2 : Filter.Tendsto (fun t : ℝ ↦ t ^ α) (nhdsWithin 0 (Set.Ioi 0)) (nhds (0 ^ α)) :=
          (Real.continuousAt_rpow_const 0 α (Or.inr hα_nonneg)).continuousWithinAt.tendsto
        exact tendsto_nhds_unique hc0
          (h2.congr' (Filter.eventuallyEq_of_mem self_mem_nhdsWithin fun t ht ↦ (hpow t ht).symm))
      · exact hpow x hx_pos
  · rintro (hz | ⟨α, hα, hpow⟩)
    · exact ⟨continuousOn_const.congr fun x hx ↦ hz x hx, fun a b ha hb ↦ by
        rw [hz (a * b) (mul_nonneg ha hb), hz a ha, hz b hb, mul_zero]⟩
    · exact ⟨(Real.continuous_rpow_const hα).continuousOn.congr fun x hx ↦ hpow x hx,
        fun a b ha hb ↦ by rw [hpow (a * b) (mul_nonneg ha hb), hpow a ha, hpow b hb,
          Real.mul_rpow ha hb]⟩

/-- **Continuous logarithmic classification on `Real.openPosOrthant ι`** for finite `ι`:
`l` is continuous and logarithmic on `Real.openPosOrthant ι` if and only if
`l x = ∑ i, c i * Real.log (x i)` for some coefficient vector `c : ι → ℝ`. -/
theorem continuousOn_openPosOrthant_logarithmic_iff {ι : Type*} [Fintype ι]
    {l : (ι → ℝ) → ℝ} :
    (ContinuousOn l (openPosOrthant ι) ∧ IsLogarithmicOn (openPosOrthant ι) l) ↔
      ∃ c : ι → ℝ, ∀ x ∈ openPosOrthant ι, l x = ∑ i, c i * Real.log (x i) := by
  classical
  constructor
  · rintro ⟨hc, hl⟩
    have hcoord_c : ∀ i : ι, ∃ c_i : ℝ, ∀ t : ℝ, 0 < t →
        l (Function.update (1 : ι → ℝ) i t) = c_i * Real.log t := by
      intro i; let φ : ℝ → ι → ℝ := fun t ↦ Function.update (1 : ι → ℝ) i t
      have hφ_cont : Continuous φ := continuous_const.update i continuous_id
      have hli_log : ∀ ⦃a b : ℝ⦄, 0 < a → 0 < b → l (φ (a * b)) = l (φ a) + l (φ b) := by
        intro a b ha hb; dsimp only [φ]; rw [update_one_mul]
        exact (isLogarithmicOn_openPosOrthant_iff.mp hl)
          (update_one_mem_openPosOrthant i ha) (update_one_mem_openPosOrthant i hb)
      exact continuousOn_Ioi_logarithmic_iff.mp
        ⟨hc.comp hφ_cont.continuousOn (fun t ht ↦ update_one_mem_openPosOrthant i ht), hli_log⟩
    refine ⟨fun i ↦ Classical.choose (hcoord_c i), fun x hx ↦ ?_⟩
    rw [isLogarithmicOn_eq_sum_update hl x hx]
    exact Finset.sum_congr rfl fun i _ ↦ Classical.choose_spec (hcoord_c i) (x i) (hx i)
  · rintro ⟨c, hc⟩
    refine ⟨(continuousOn_finsetSum Finset.univ fun i _ ↦ continuousOn_const.mul
      (Real.continuousOn_log.comp (continuous_apply i).continuousOn
        fun x hx ↦ (hx i).ne')).congr fun x hx ↦ hc x hx, ?_⟩
    rw [isLogarithmicOn_openPosOrthant_iff]; intro x y hx hy
    rw [hc _ (mul_mem_openPosOrthant hx hy), hc _ hx, hc _ hy, ← Finset.sum_add_distrib]
    exact Finset.sum_congr rfl fun i _ ↦ by
      rw [Pi.mul_apply, Real.log_mul (hx i).ne' (hy i).ne', mul_add]

end FactorizationAndContinuity

section Projections

private lemma isProjectionOn_openPosOrthant_eval {ι : Type*} {p : (ι → ℝ) → ℝ}
    (hp : IsProjectionOn (openPosOrthant ι) p) {x y : ι → ℝ}
    (hx : x ∈ openPosOrthant ι) (hy : y ∈ openPosOrthant ι) :
    p (x + y) = p x + p y ∧ p (x * y) = p x * p y :=
  hp ⟨⟨openPosOrthant_subset_posOrthant ι hx, openPosOrthant_subset_posOrthant ι hy,
    hx, hy, add_mem_openPosOrthant hx hy⟩,
    ⟨openPosOrthant_subset_posOrthant ι hx, openPosOrthant_subset_posOrthant ι hy,
    hx, hy, mul_mem_openPosOrthant hx hy⟩⟩

private lemma isProjectionOn_openPosOrthant_scalar_eq {ι : Type*} {p : (ι → ℝ) → ℝ}
    (hp : IsProjectionOn (openPosOrthant ι) p) (h1 : p 1 = 1) :
    ∀ t : ℝ, 0 < t → p (fun _ ↦ t) = t := by
  have hnonneg : ∀ x ∈ openPosOrthant ι, 0 ≤ p x := by
    intro x hx; let s : ι → ℝ := fun i ↦ Real.sqrt (x i)
    have hs : s ∈ openPosOrthant ι := fun i ↦ Real.sqrt_pos.mpr (hx i)
    have hss : s * s = x := by ext i; exact Real.mul_self_sqrt (hx i).le
    have hmul := (isProjectionOn_openPosOrthant_eval hp hs hs).2
    rw [hss] at hmul; rw [hmul]; exact mul_self_nonneg _
  have hnat : ∀ n : ℕ, 0 < n → p (fun _ ↦ (n : ℝ)) = n := by
    intro n hn; induction n with
    | zero => omega
    | succ n ih =>
      rcases eq_or_lt_of_le (Nat.zero_le n) with rfl | hn_pos
      · have h_one : (fun _ : ι ↦ ((0 + 1 : ℕ) : ℝ)) = (1 : ι → ℝ) := by ext _; simp
        rw [h_one, h1]; norm_num
      · have h_eq : (fun _ : ι ↦ ((n + 1 : ℕ) : ℝ)) = (fun _ ↦ (n : ℝ)) + (1 : ι → ℝ) := by
          ext _; push_cast; rfl
        rw [h_eq, (isProjectionOn_openPosOrthant_eval hp (fun _ ↦ Nat.cast_pos.mpr hn_pos)
          (one_mem_openPosOrthant ι)).1, ih hn_pos, h1]
        push_cast; rfl
  have hrat : ∀ q : ℚ, 0 < q → p (fun _ ↦ (q : ℝ)) = q := by
    intro q hq; have hq_pos : (0 : ℝ) < q := Rat.cast_pos.mpr hq
    have hden_pos : (0 : ℝ) < q.den := Nat.cast_pos.mpr q.pos
    have hnum_eq : (q.num.natAbs : ℝ) = (q.num : ℝ) := by
      rw [← Int.cast_natCast, Int.natAbs_of_nonneg (Rat.num_nonneg.mpr hq.le)]
    have hqden : (q : ℝ) * (q.den : ℝ) = (q.num : ℝ) := by exact_mod_cast Rat.mul_den_eq_num q
    have h_eq : (fun _ : ι ↦ (q : ℝ)) * (fun _ ↦ (q.den : ℝ)) =
        (fun _ ↦ (q.num.natAbs : ℝ)) := by ext _; simp only [Pi.mul_apply, hnum_eq, hqden]
    have hmul := (isProjectionOn_openPosOrthant_eval hp (fun _ ↦ hq_pos) (fun _ ↦ hden_pos)).2
    have hnum_pos : 0 < q.num.natAbs := by have : 0 < q.num := Rat.num_pos.mpr hq; omega
    rw [h_eq, hnat q.den q.pos, hnat q.num.natAbs hnum_pos, hnum_eq, ← hqden] at hmul
    exact mul_right_cancel₀ hden_pos.ne' hmul.symm
  intro t ht; apply le_antisymm
  · by_contra hgt; push Not at hgt; obtain ⟨q, hqt, hqπ⟩ := exists_rat_btwn hgt
    have hsub : (fun _ : ι ↦ (q : ℝ)) = (fun _ ↦ t) + (fun _ ↦ (q : ℝ) - t) := by
      ext _; simp only [Pi.add_apply]; ring
    have hps : (fun _ : ι ↦ (q : ℝ) - t) ∈ openPosOrthant ι := fun _ ↦ sub_pos.mpr hqt
    rw [← hrat q (Rat.cast_pos.mp (ht.trans hqt)), hsub,
      (isProjectionOn_openPosOrthant_eval hp (fun _ ↦ ht) hps).1] at hqπ
    linarith [hnonneg _ hps]
  · by_contra hlt; push Not at hlt; obtain ⟨q, hπq, hqt⟩ := exists_rat_btwn hlt
    by_cases hq_pos : 0 < q
    · have hsub : (fun _ : ι ↦ t) = (fun _ ↦ (q : ℝ)) + (fun _ ↦ t - q) := by
        ext _; simp only [Pi.add_apply]; ring
      have hps : (fun _ : ι ↦ t - (q : ℝ)) ∈ openPosOrthant ι := fun _ ↦ sub_pos.mpr hqt
      rw [hsub, (isProjectionOn_openPosOrthant_eval hp (fun _ ↦ Rat.cast_pos.mpr hq_pos)
        hps).1, hrat q hq_pos] at hπq
      linarith [hnonneg _ hps]
    · have : (q : ℝ) ≤ 0 := Rat.cast_nonpos.mpr (not_lt.mp hq_pos)
      linarith [hnonneg _ (fun _ ↦ ht)]

private def posShift {ι : Type*} (v : ι → ℝ) : ι → ℝ := fun i ↦ max 0 (-v i) + 1

private lemma posShift_mem {ι : Type*} (v : ι → ℝ) : posShift v ∈ openPosOrthant ι :=
  fun i ↦ by dsimp [posShift]; linarith [le_max_left 0 (-v i)]

private lemma add_posShift_mem {ι : Type*} (v : ι → ℝ) : v + posShift v ∈ openPosOrthant ι :=
  fun i ↦ by change 0 < v i + (max 0 (-v i) + 1); linarith [le_max_right 0 (-v i)]

private noncomputable def projExt {ι : Type*} (p : (ι → ℝ) → ℝ) (v : ι → ℝ) : ℝ :=
  p (v + posShift v) - p (posShift v)

private lemma projExt_well {ι : Type*} {p : (ι → ℝ) → ℝ}
    (hp : IsProjectionOn (openPosOrthant ι) p) (v c : ι → ℝ)
    (hc : c ∈ openPosOrthant ι) (hvc : v + c ∈ openPosOrthant ι) :
    projExt p v = p (v + c) - p c := by
  have h1 := (isProjectionOn_openPosOrthant_eval hp (add_posShift_mem v) hc).1
  have h2 := (isProjectionOn_openPosOrthant_eval hp hvc (posShift_mem v)).1
  rw [show (v + posShift v) + c = (v + c) + posShift v by ring] at h1; dsimp [projExt]; linarith

private lemma projExt_add {ι : Type*} {p : (ι → ℝ) → ℝ}
    (hp : IsProjectionOn (openPosOrthant ι) p) (v w : ι → ℝ) :
    projExt p (v + w) = projExt p v + projExt p w := by
  have hvwc : (v + w) + (posShift v + posShift w) ∈ openPosOrthant ι := by
    rw [show (v + w) + (posShift v + posShift w) = (v + posShift v) + (w + posShift w) by ring]
    exact add_mem_openPosOrthant (add_posShift_mem v) (add_posShift_mem w)
  rw [projExt_well hp (v + w) (posShift v + posShift w)
      (add_mem_openPosOrthant (posShift_mem v) (posShift_mem w)) hvwc,
    show (v + w) + (posShift v + posShift w) = (v + posShift v) + (w + posShift w) by ring,
    (isProjectionOn_openPosOrthant_eval hp (add_posShift_mem v) (add_posShift_mem w)).1,
    (isProjectionOn_openPosOrthant_eval hp (posShift_mem v) (posShift_mem w)).1]
  dsimp [projExt]; ring

private lemma projExt_mul {ι : Type*} {p : (ι → ℝ) → ℝ}
    (hp : IsProjectionOn (openPosOrthant ι) p) (v w : ι → ℝ) :
    projExt p (v * w) = projExt p v * projExt p w := by
  let y₁ := posShift v; let x₁ := v + y₁; let y₂ := posShift w; let x₂ := w + y₂
  have hx₁ := add_posShift_mem v; have hx₂ := add_posShift_mem w
  have hy₁ := posShift_mem v; have hy₂ := posShift_mem w
  have hA := add_mem_openPosOrthant
    (mul_mem_openPosOrthant hx₁ hx₂) (mul_mem_openPosOrthant hy₁ hy₂)
  have hB := add_mem_openPosOrthant
    (mul_mem_openPosOrthant hx₁ hy₂) (mul_mem_openPosOrthant hy₁ hx₂)
  have hvw : v * w + (x₁ * y₂ + y₁ * x₂) = x₁ * x₂ + y₁ * y₂ := by dsimp [x₁, x₂]; ring
  rw [projExt_well hp (v * w) (x₁ * y₂ + y₁ * x₂) hB (by rw [hvw]; exact hA), hvw,
    (isProjectionOn_openPosOrthant_eval hp (mul_mem_openPosOrthant hx₁ hx₂)
      (mul_mem_openPosOrthant hy₁ hy₂)).1,
    (isProjectionOn_openPosOrthant_eval hp (mul_mem_openPosOrthant hx₁ hy₂)
      (mul_mem_openPosOrthant hy₁ hx₂)).1,
    (isProjectionOn_openPosOrthant_eval hp hx₁ hx₂).2,
    (isProjectionOn_openPosOrthant_eval hp hy₁ hy₂).2,
    (isProjectionOn_openPosOrthant_eval hp hx₁ hy₂).2,
    (isProjectionOn_openPosOrthant_eval hp hy₁ hx₂).2]
  dsimp [projExt, x₁, x₂, y₁, y₂]; ring

/-- **Complete algebraic classification of projections on `Real.openPosOrthant ι`** for finite `ι`:
without any continuity hypothesis, `p` is a projection on `Real.openPosOrthant ι` if and only if
either `p ≡ 0` on `Real.openPosOrthant ι` or `p x = x i₀` on `Real.openPosOrthant ι` for some
coordinate `i₀ : ι`. -/
theorem isProjectionOn_openPosOrthant_iff {ι : Type*} [Finite ι] {p : (ι → ℝ) → ℝ} :
    IsProjectionOn (openPosOrthant ι) p ↔
      (∀ x ∈ openPosOrthant ι, p x = 0) ∨ ∃ i₀ : ι, ∀ x ∈ openPosOrthant ι, p x = x i₀ := by
  classical
  constructor
  · intro hp
    by_cases h1 : p 1 = 0
    · left; intro x hx
      have hm := (isProjectionOn_openPosOrthant_eval hp (one_mem_openPosOrthant ι) hx).2
      rwa [one_mul, h1, zero_mul] at hm
    · right
      have h11 : p 1 = 1 := by
        have hm := (isProjectionOn_openPosOrthant_eval hp
          (one_mem_openPosOrthant ι) (one_mem_openPosOrthant ι)).2
        rw [one_mul] at hm; exact mul_left_cancel₀ h1 (by linarith)
      let _inst := Fintype.ofFinite ι
      have hP_eq : ∀ x ∈ openPosOrthant ι, projExt p x = p x := fun x hx ↦ by
        rw [projExt_well hp x 1 (one_mem_openPosOrthant ι)
          (add_mem_openPosOrthant hx (one_mem_openPosOrthant ι)),
          (isProjectionOn_openPosOrthant_eval hp hx (one_mem_openPosOrthant ι)).1]; ring
      have hP0 : projExt p 0 = 0 := by have := projExt_add hp 0 0; rw [zero_add] at this; linarith
      have hP_sum : ∀ s : Finset ι, ∀ f : ι → ι → ℝ,
          projExt p (∑ i ∈ s, f i) = ∑ i ∈ s, projExt p (f i) := by
        intro s f; induction s using Finset.induction with
        | empty => simp [hP0]
        | @insert a s has ih =>
          rw [Finset.sum_insert has, Finset.sum_insert has, projExt_add hp, ih]
      let e : ι → ι → ℝ := fun i ↦ Pi.single i (1 : ℝ)
      have he_sum : ∑ i : ι, e i = 1 := by ext j; simp [e, Finset.sum_apply, Pi.single_apply]
      have hsum_e : ∑ i : ι, projExt p (e i) = 1 := by
        rw [← hP_sum Finset.univ e, he_sum, hP_eq 1 (one_mem_openPosOrthant ι), h11]
      have hPe_idemp : ∀ i : ι, projExt p (e i) = 0 ∨ projExt p (e i) = 1 := fun i ↦ by
        have hee : e i * e i = e i := by ext j; by_cases hji : j = i <;> simp [e, hji]
        have hm := projExt_mul hp (e i) (e i); rw [hee] at hm
        exact (mul_eq_zero.mp (show projExt p (e i) * (projExt p (e i) - 1) = 0 by linarith)).imp
          id sub_eq_zero.mp
      obtain ⟨i₀, hi₀⟩ : ∃ i₀ : ι, projExt p (e i₀) = 1 := by
        by_contra hall; push Not at hall
        have hsum0 : ∑ i : ι, projExt p (e i) = 0 :=
          Finset.sum_eq_zero fun i _ ↦ (hPe_idemp i).resolve_right (hall i)
        linarith
      refine ⟨i₀, fun x hx ↦ ?_⟩
      have hex_eq : e i₀ * x = (fun _ : ι ↦ x i₀) * e i₀ := by
        ext j; by_cases hji : j = i₀ <;> simp [e, hji]
      have hm := projExt_mul hp (e i₀) x
      rw [hi₀, one_mul, hex_eq, projExt_mul hp, hi₀, mul_one, hP_eq x hx,
        hP_eq _ (fun _ ↦ hx i₀),
        isProjectionOn_openPosOrthant_scalar_eq hp h11 (x i₀) (hx i₀)] at hm
      exact hm.symm
  · rintro (hz | ⟨i₀, hi₀⟩)
    · exact (isProjectionOn_congr hz).mpr (isProjectionOn_zero (openPosOrthant ι)).2.2.2
    · exact (isProjectionOn_congr hi₀).mpr (isProjectionOn_coord (openPosOrthant ι) i₀).2.2

/-- Every projection on `Real.unitOpenBox ι` is additive on `Real.unitOpenBox ι`. -/
theorem isAdditiveOn_of_isProjectionOn_unitOpenBox {ι : Type*} {p : (ι → ℝ) → ℝ}
    (hp : IsProjectionOn (unitOpenBox ι) p) : IsAdditiveOn (unitOpenBox ι) p :=
  fun _ _ h ↦ (hp ⟨h, ⟨h.1, h.2.1, h.2.2.1, h.2.2.2.1,
    mul_mem_unitOpenBox h.2.2.1 h.2.2.2.1⟩⟩).1

/-- Every projection on `Real.unitOpenBox ι` is multiplicative on `Real.unitOpenBox ι`. -/
theorem isMultiplicativeOn_of_isProjectionOn_unitOpenBox {ι : Type*} {p : (ι → ℝ) → ℝ}
    (hp : IsProjectionOn (unitOpenBox ι) p) : IsMultiplicativeOn (unitOpenBox ι) p := by
  have half_box : ∀ {z : ι → ℝ}, z ∈ unitOpenBox ι → z / 2 ∈ unitOpenBox ι := fun {z} hz ↦ by
    rw [mem_unitOpenBox_iff] at hz ⊢; intro i; simp only [Pi.div_apply, Pi.ofNat_apply]
    exact ⟨by linarith [(hz i).1], by linarith [(hz i).2]⟩
  have hhalf : ∀ z ∈ unitOpenBox ι, p (z / 2) = p z / 2 := fun z hz ↦ by
    have hz_sum : z / 2 + z / 2 = z := by
      ext i; simp only [Pi.add_apply, Pi.div_apply, Pi.ofNat_apply]; ring
    have hz0 := unitOpenBox_subset_posOrthant ι (half_box hz)
    have hadd := (hp ⟨⟨hz0, hz0, half_box hz, half_box hz, by rw [hz_sum]; exact hz⟩,
      ⟨hz0, hz0, half_box hz, half_box hz, mul_mem_unitOpenBox (half_box hz) (half_box hz)⟩⟩).1
    rw [hz_sum] at hadd; linarith
  rw [isMultiplicativeOn_unitOpenBox_iff]; intro x y hx hy
  have hxy2 : x / 2 + y / 2 ∈ unitOpenBox ι := by
    rw [mem_unitOpenBox_iff] at hx hy ⊢; intro i
    simp only [Pi.add_apply, Pi.div_apply, Pi.ofNat_apply]
    exact ⟨by linarith [(hx i).1, (hy i).1], by linarith [(hx i).2, (hy i).2]⟩
  have hmul := (hp ⟨⟨unitOpenBox_subset_posOrthant ι (half_box hx),
    unitOpenBox_subset_posOrthant ι (half_box hy), half_box hx, half_box hy, hxy2⟩,
    ⟨unitOpenBox_subset_posOrthant ι (half_box hx), unitOpenBox_subset_posOrthant ι (half_box hy),
    half_box hx, half_box hy, mul_mem_unitOpenBox (half_box hx) (half_box hy)⟩⟩).2
  have hprod_eq : (x / 2) * (y / 2) = ((x * y) / 2) / 2 := by
    ext i; simp only [Pi.mul_apply, Pi.div_apply, Pi.ofNat_apply]; ring
  rw [hprod_eq, hhalf _ (half_box (mul_mem_unitOpenBox hx hy)),
    hhalf _ (mul_mem_unitOpenBox hx hy), hhalf x hx, hhalf y hy] at hmul; linarith

private lemma isAdditiveOn_extendMultiplicative_of_isProjectionOn_unitOpenBox
    {ι : Type*} [Finite ι] {p : (ι → ℝ) → ℝ} (hp : IsProjectionOn (unitOpenBox ι) p) :
    IsAdditiveOn (openPosOrthant ι) (extendMultiplicative p) := by
  classical
  have hadd_box := isAdditiveOn_of_isProjectionOn_unitOpenBox hp
  have hmul_box := isMultiplicativeOn_of_isProjectionOn_unitOpenBox hp
  have htilde_mul := isMultiplicativeOn_extendMultiplicative hmul_box
  have htilde_eq : ∀ x ∈ unitOpenBox ι, extendMultiplicative p x = p x :=
    fun x hx ↦ extendMultiplicative_eq_of_mem_unitOpenBox hmul_box hx
  intro x y hxy; have hx := hxy.2.2.1; have hy := hxy.2.2.2.1
  rcases isEmpty_or_nonempty ι with hEmpty | hne
  · have hbox : ∀ z : ι → ℝ, z ∈ unitOpenBox ι := fun _ i ↦ hEmpty.elim i
    have hxy_eq : x + y = x := funext fun i ↦ hEmpty.elim i
    have hy_eq : y = x := funext fun i ↦ hEmpty.elim i
    have ha := hadd_box ⟨unitOpenBox_subset_posOrthant ι (hbox x),
      unitOpenBox_subset_posOrthant ι (hbox x), hbox x, hbox x, hbox (x + x)⟩
    rw [show x + x = x from funext fun i ↦ hEmpty.elim i] at ha
    rw [hxy_eq, hy_eq, htilde_eq x (hbox x)]; linarith
  · let _inst := Fintype.ofFinite ι
    let m : ℝ := Finset.univ.sup' (@Finset.univ_nonempty ι _ hne) (fun i ↦ x i + y i) + 1
    have hm_gt : ∀ i : ι, x i + y i < m := fun i ↦
      lt_of_le_of_lt (Finset.le_sup' (f := fun j ↦ x j + y j) (Finset.mem_univ i)) (lt_add_one _)
    have hm_pos : 1 < m := by
      obtain ⟨i₀⟩ := hne
      have hle := Finset.le_sup' (f := fun i ↦ x i + y i) (Finset.mem_univ i₀)
      dsimp [m]; linarith [hx i₀, hy i₀]
    let c : ι → ℝ := 1 / (fun _ ↦ m)
    have hc : c ∈ unitOpenBox ι := div_mem_unitOpenBox_of_lt fun _ ↦ ⟨zero_lt_one, hm_pos⟩
    have hcx : c * x ∈ unitOpenBox ι := by
      rw [mul_one_div_eq_div]
      exact div_mem_unitOpenBox_of_lt fun i ↦ ⟨hx i, by linarith [hy i, hm_gt i]⟩
    have hcy : c * y ∈ unitOpenBox ι := by
      rw [mul_one_div_eq_div]
      exact div_mem_unitOpenBox_of_lt fun i ↦ ⟨hy i, by linarith [hx i, hm_gt i]⟩
    have hcxy : c * x + c * y ∈ unitOpenBox ι := by
      rw [← mul_add, mul_one_div_eq_div]
      exact div_mem_unitOpenBox_of_lt fun i ↦ ⟨add_pos (hx i) (hy i), hm_gt i⟩
    by_cases htc0 : extendMultiplicative p c = 0
    · have hz := eq_zero_on_openPosOrthant_of_exists_zero htilde_mul
        (unitOpenBox_subset_openPosOrthant ι hc) htc0
      rw [hz (x + y) (add_mem_openPosOrthant hx hy), hz x hx, hz y hy, add_zero]
    · have hco := unitOpenBox_subset_openPosOrthant ι hc
      have hadd := hadd_box ⟨unitOpenBox_subset_posOrthant ι hcx,
        unitOpenBox_subset_posOrthant ι hcy, hcx, hcy, hcxy⟩
      rw [← htilde_eq _ hcxy, ← htilde_eq _ hcx, ← htilde_eq _ hcy, ← mul_add c x y,
        (isMultiplicativeOn_openPosOrthant_iff.mp htilde_mul) hco (add_mem_openPosOrthant hx hy),
        (isMultiplicativeOn_openPosOrthant_iff.mp htilde_mul) hco hx,
        (isMultiplicativeOn_openPosOrthant_iff.mp htilde_mul) hco hy] at hadd
      exact mul_left_cancel₀ htc0 (by linarith)

/-- **Complete algebraic classification of projections on `Real.unitOpenBox ι`** for finite `ι`:
without any continuity hypothesis, `p` is a projection on `Real.unitOpenBox ι` if and only if
either `p ≡ 0` on `Real.unitOpenBox ι` or `p x = x i₀` on `Real.unitOpenBox ι` for some
coordinate `i₀ : ι`. -/
theorem isProjectionOn_unitOpenBox_iff {ι : Type*} [Finite ι] {p : (ι → ℝ) → ℝ} :
    IsProjectionOn (unitOpenBox ι) p ↔
      (∀ x ∈ unitOpenBox ι, p x = 0) ∨ ∃ i₀ : ι, ∀ x ∈ unitOpenBox ι, p x = x i₀ := by
  constructor
  · intro hp
    have hmul_box := isMultiplicativeOn_of_isProjectionOn_unitOpenBox hp
    have htilde_proj : IsProjectionOn (openPosOrthant ι) (extendMultiplicative p) :=
      isProjectionOn_of_isAdditiveOn_of_isMultiplicativeOn
        (isAdditiveOn_extendMultiplicative_of_isProjectionOn_unitOpenBox hp)
        (isMultiplicativeOn_extendMultiplicative hmul_box)
    have htilde_eq : ∀ x ∈ unitOpenBox ι, extendMultiplicative p x = p x :=
      fun x hx ↦ extendMultiplicative_eq_of_mem_unitOpenBox hmul_box hx
    rcases isProjectionOn_openPosOrthant_iff.mp htilde_proj with hz | ⟨i₀, hi₀⟩
    · left; intro x hx; rw [← htilde_eq x hx]; exact hz x (unitOpenBox_subset_openPosOrthant ι hx)
    · right; refine ⟨i₀, fun x hx ↦ ?_⟩
      rw [← htilde_eq x hx]; exact hi₀ x (unitOpenBox_subset_openPosOrthant ι hx)
  · rintro (hz | ⟨i₀, hi₀⟩)
    · exact (isProjectionOn_congr hz).mpr (isProjectionOn_zero (unitOpenBox ι)).2.2.2
    · exact (isProjectionOn_congr hi₀).mpr (isProjectionOn_coord (unitOpenBox ι) i₀).2.2

end Projections

end Real
