/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The PaperLib contributors
-/
module

public import Mathlib.Analysis.Fourier.AddCircle
public import Mathlib.MeasureTheory.Integral.IntervalIntegral.Basic
public import PaperLib.Combinatorics.Additive.AdditiveDimension

import Mathlib.Analysis.SpecialFunctions.Log.Basic
import Mathlib.Analysis.SpecialFunctions.Pow.Real

/-!
# Integer Arithmetic Progressions, Fourier $L^1$ Norm, and Inverse Littlewood Conjectures

This module develops finite integer arithmetic progressions (`Finset.intArithProg` and
`Finset.IsIntArithProgOfLen`), the discrete Fourier $L^1$ norm on the unit additive circle
(`Finset.intFourierL1Norm`), and the canonical Bloom–Green structural and additive-dimension
conjectures (`Finset.BloomGreenStructureConjecture` and `Finset.BloomGreenDimensionConjecture`),
all proved under standard Lean axioms.

## Main declarations

* `Finset.intArithProg`, `Finset.intArithProg_def`, `Finset.mem_intArithProg_iff`,
  `Finset.intArithProg_zero`, `Finset.card_intArithProg_of_pos`, `Finset.intArithProg_add_shift`:
  finite arithmetic progressions in `ℤ` and their basic membership, cardinality, and shift laws.
* `Finset.IsIntArithProgOfLen`, `Finset.isIntArithProgOfLen_def`,
  `Finset.isIntArithProgOfLen_iff`, `Finset.IsIntArithProgOfLen.card_eq`,
  `Finset.isIntArithProgOfLen_intArithProg`, `Finset.isIntArithProgOfLen_image_add`:
  length-`L` integer arithmetic progression predicate and basic structural properties.
* `Finset.intFourierL1Norm`, `Finset.intFourierL1Norm_def`,
  `Finset.intFourierL1Norm_eq_integral_unitAddCircle`, `Finset.intFourierL1Norm_nonneg`,
  `Finset.intFourierL1Norm_empty`, `Finset.intFourierL1Norm_singleton`,
  `Finset.intFourierL1Norm_le_sqrt`: discrete Fourier $L^1$ norm of a finite set of integers,
  bridge to Haar integration on `UnitAddCircle`, base values, and the $L^2$ upper bound
  `A.intFourierL1Norm ≤ Real.sqrt (A.card : ℝ)`.
* `Finset.BloomGreenStructureConjecture`, `Finset.bloomGreenStructureConjecture_def`,
  `Finset.bloomGreenStructureConjecture_iff`: the Bloom–Green structural conjecture asserting
  that sets with logarithmic Fourier $L^1$ norm are signed sums of boundedly many arithmetic
  progressions up to a small error set.
* `Finset.BloomGreenDimensionConjecture`, `Finset.bloomGreenDimensionConjecture_def`,
  `Finset.bloomGreenDimensionConjecture_iff`: the Bloom–Green additive-dimension conjecture
  asserting logarithmic-squared additive dimension and a linearly dense logarithmic-dimension
  subset for sets with logarithmic Fourier $L^1$ norm.

## References

* Thomas F. Bloom, Ben Green, *Remarks on the inverse Littlewood conjecture*, arXiv:2602.16482
  (2026) (source licensed under CC BY 4.0).
-/

public section

open scoped ComplexConjugate

namespace Finset

section IntArithProg

/-- The finite integer arithmetic progression of length `L` starting at `a` with common
difference `d`, namely `{a, a + d, ..., a + (L - 1) * d}`. -/
@[expose] def intArithProg (a d : ℤ) (L : ℕ) : Finset ℤ :=
  (Finset.range L).image fun i : ℕ ↦ a + (i : ℤ) * d

/-- Definitional unfolding of `Finset.intArithProg`. -/
theorem intArithProg_def (a d : ℤ) (L : ℕ) :
    intArithProg a d L = (Finset.range L).image fun i : ℕ ↦ a + (i : ℤ) * d :=
  rfl

/-- Membership characterization for `Finset.intArithProg`. -/
@[simp, grind =]
theorem mem_intArithProg_iff {a d : ℤ} {L : ℕ} {x : ℤ} :
    x ∈ intArithProg a d L ↔ ∃ i : ℕ, i < L ∧ a + (i : ℤ) * d = x := by
  simp [intArithProg_def]

/-- The zero-length integer arithmetic progression is empty. -/
@[simp, grind =]
theorem intArithProg_zero (a d : ℤ) : intArithProg a d 0 = ∅ := by
  simp [intArithProg_def]

/-- When the common difference `d` is positive, `intArithProg a d L` has cardinality `L`. -/
theorem card_intArithProg_of_pos {a d : ℤ} (hd : 0 < d) (L : ℕ) :
    (intArithProg a d L).card = L := by
  rw [intArithProg_def, card_image_of_injective, card_range]
  intro i j hij
  have hmul : ((i : ℤ) - (j : ℤ)) * d = 0 := by linarith
  rcases mul_eq_zero.mp hmul with hsub | hd0
  · exact Nat.cast_injective (sub_eq_zero.mp hsub)
  · exact absurd hd0 hd.ne'

/-- Translating `intArithProg a d L` by `c` produces `intArithProg (a + c) d L`. -/
theorem intArithProg_add_shift (a d c : ℤ) (L : ℕ) :
    (intArithProg a d L).image (· + c) = intArithProg (a + c) d L := by
  rw [intArithProg_def, intArithProg_def, image_image]
  refine image_congr fun i _ ↦ ?_
  rw [Function.comp_apply]
  ring

/-- Predicate asserting that `P : Finset ℤ` is an integer arithmetic progression of length `L`
with a positive common difference. -/
@[expose] def IsIntArithProgOfLen (P : Finset ℤ) (L : ℕ) : Prop :=
  ∃ a d : ℤ, 0 < d ∧ P = intArithProg a d L

/-- Definitional unfolding of `Finset.IsIntArithProgOfLen`. -/
theorem isIntArithProgOfLen_def (P : Finset ℤ) (L : ℕ) :
    IsIntArithProgOfLen P L = ∃ a d : ℤ, 0 < d ∧ P = intArithProg a d L :=
  rfl

/-- Characterization of `Finset.IsIntArithProgOfLen`. -/
@[simp, grind =]
theorem isIntArithProgOfLen_iff {P : Finset ℤ} {L : ℕ} :
    IsIntArithProgOfLen P L ↔ ∃ a d : ℤ, 0 < d ∧ P = intArithProg a d L :=
  Iff.rfl

/-- Any integer arithmetic progression of length `L` has cardinality `L`. -/
theorem IsIntArithProgOfLen.card_eq {P : Finset ℤ} {L : ℕ} (hP : IsIntArithProgOfLen P L) :
    P.card = L := by
  rcases isIntArithProgOfLen_iff.mp hP with ⟨a, d, hd, rfl⟩
  exact card_intArithProg_of_pos hd L

/-- Every `intArithProg a d L` with `0 < d` satisfies `IsIntArithProgOfLen _ L`. -/
theorem isIntArithProgOfLen_intArithProg {a d : ℤ} (hd : 0 < d) (L : ℕ) :
    IsIntArithProgOfLen (intArithProg a d L) L :=
  isIntArithProgOfLen_iff.mpr ⟨a, d, hd, rfl⟩

/-- Translating an integer arithmetic progression of length `L` preserves its length. -/
theorem isIntArithProgOfLen_image_add {P : Finset ℤ} {L : ℕ} (hP : IsIntArithProgOfLen P L)
    (c : ℤ) : IsIntArithProgOfLen (P.image (· + c)) L := by
  rcases isIntArithProgOfLen_iff.mp hP with ⟨a, d, hd, rfl⟩
  exact isIntArithProgOfLen_iff.mpr ⟨a + c, d, hd, intArithProg_add_shift a d c L⟩

end IntArithProg

section IntFourierL1Norm

/-- The discrete Fourier $L^1$ norm of a finite set of integers `A`, given by
`∫ θ in (0 : ℝ)..1, ‖∑ n ∈ A, AddCircle.fourier (-n) (θ : UnitAddCircle)‖`. -/
@[expose] noncomputable def intFourierL1Norm (A : Finset ℤ) : ℝ :=
  ∫ θ in (0 : ℝ)..1, ‖∑ n ∈ A, AddCircle.fourier (-n) (θ : UnitAddCircle)‖

/-- Definitional unfolding of `Finset.intFourierL1Norm`. -/
theorem intFourierL1Norm_def (A : Finset ℤ) :
    A.intFourierL1Norm =
      ∫ θ in (0 : ℝ)..1, ‖∑ n ∈ A, AddCircle.fourier (-n) (θ : UnitAddCircle)‖ :=
  rfl

/-- Expressing `Finset.intFourierL1Norm` as an integral over `UnitAddCircle` with respect to
normalized Haar measure `AddCircle.haarAddCircle`. -/
theorem intFourierL1Norm_eq_integral_unitAddCircle (A : Finset ℤ) :
    A.intFourierL1Norm =
      ∫ θ : UnitAddCircle, ‖∑ n ∈ A, AddCircle.fourier (-n) θ‖ ∂AddCircle.haarAddCircle := by
  rw [intFourierL1Norm_def]
  have h1 :
      ∫ θ in (0 : ℝ)..(0 + 1), ‖∑ n ∈ A, AddCircle.fourier (-n) (θ : UnitAddCircle)‖ =
        ∫ θ : UnitAddCircle, ‖∑ n ∈ A, AddCircle.fourier (-n) θ‖ :=
    UnitAddCircle.intervalIntegral_preimage 0
      (fun θ : UnitAddCircle ↦ ‖∑ n ∈ A, AddCircle.fourier (-n) θ‖)
  rw [zero_add] at h1
  rw [h1, AddCircle.integral_haarAddCircle, inv_one, one_smul]

/-- The discrete Fourier $L^1$ norm is always nonnegative. -/
theorem intFourierL1Norm_nonneg (A : Finset ℤ) : 0 ≤ A.intFourierL1Norm := by
  rw [intFourierL1Norm_def]
  exact intervalIntegral.integral_nonneg zero_le_one fun _ _ ↦ norm_nonneg _

/-- The empty set has discrete Fourier $L^1$ norm `0`. -/
theorem intFourierL1Norm_empty : (∅ : Finset ℤ).intFourierL1Norm = 0 := by
  simp [intFourierL1Norm_def]

/-- Any singleton set of integers has discrete Fourier $L^1$ norm `1`. -/
theorem intFourierL1Norm_singleton (n : ℤ) : ({n} : Finset ℤ).intFourierL1Norm = 1 := by
  rw [intFourierL1Norm_def]
  have h1 : ∀ θ : ℝ,
      ‖∑ m ∈ ({n} : Finset ℤ), AddCircle.fourier (-m) (θ : UnitAddCircle)‖ = 1 := by
    intro θ
    rw [sum_singleton, AddCircle.fourier_apply, Circle.norm_coe]
  simp_rw [h1]
  simp

private lemma integral_fourier_haarAddCircle (k : ℤ) :
    ∫ θ : UnitAddCircle, AddCircle.fourier k θ ∂AddCircle.haarAddCircle =
      if k = 0 then 1 else 0 := by
  have hc := congrFun (AddCircle.fourierCoeff_const (T := (1 : ℝ)) (1 : ℂ)) (-k)
  simpa [AddCircle.fourierCoeff, Pi.single_apply, eq_comm] using hc

private lemma integral_norm_sum_fourier_sq (A : Finset ℤ) :
    ∫ θ : UnitAddCircle, ‖∑ n ∈ A, AddCircle.fourier (-n) θ‖ ^ 2 ∂AddCircle.haarAddCircle =
      (A.card : ℝ) := by
  let μ : MeasureTheory.Measure UnitAddCircle := AddCircle.haarAddCircle
  have hint_prod : ∀ n ∈ A, ∀ m ∈ A,
      MeasureTheory.Integrable (fun θ : UnitAddCircle ↦ AddCircle.fourier (m - n) θ) μ :=
    fun n _ m _ ↦
      (AddCircle.fourier (m - n)).continuous.integrable_of_hasCompactSupport
        (HasCompactSupport.of_compactSpace _)
  have hpt : ∀ θ : UnitAddCircle,
      (‖∑ n ∈ A, AddCircle.fourier (-n) θ‖ ^ 2 : ℝ) =
        RCLike.re (∑ n ∈ A, ∑ m ∈ A, AddCircle.fourier (m - n) θ) := by
    intro θ
    have hmul :
        (∑ n ∈ A, AddCircle.fourier (-n) θ) * conj (∑ m ∈ A, AddCircle.fourier (-m) θ) =
          ∑ n ∈ A, ∑ m ∈ A, AddCircle.fourier (m - n) θ := by
      rw [map_sum, sum_mul_sum]
      refine sum_congr rfl fun n _ ↦ sum_congr rfl fun m _ ↦ ?_
      rw [← AddCircle.fourier_neg, neg_neg, ← AddCircle.fourier_add, sub_eq_neg_add]
    have hsq : ((‖∑ n ∈ A, AddCircle.fourier (-n) θ‖ ^ 2 : ℝ) : ℂ) =
        (∑ n ∈ A, AddCircle.fourier (-n) θ) * conj (∑ m ∈ A, AddCircle.fourier (-m) θ) := by
      rw [Complex.mul_conj', Complex.ofReal_pow]
    have hre := congrArg Complex.re hsq
    rw [Complex.ofReal_re, hmul] at hre
    exact hre
  simp_rw [hpt]
  have hint_sum : MeasureTheory.Integrable
      (fun θ : UnitAddCircle ↦ ∑ n ∈ A, ∑ m ∈ A, AddCircle.fourier (m - n) θ) μ :=
    MeasureTheory.integrable_finsetSum _ fun n hn ↦
      MeasureTheory.integrable_finsetSum _ fun m hm ↦ hint_prod n hn m hm
  rw [integral_re hint_sum, MeasureTheory.integral_finsetSum _ fun n hn ↦
    MeasureTheory.integrable_finsetSum _ fun m hm ↦ hint_prod n hn m hm]
  have hinner :
      ∑ n ∈ A, (∫ θ : UnitAddCircle, ∑ m ∈ A, AddCircle.fourier (m - n) θ ∂μ) =
        (A.card : ℂ) := by
    calc
      ∑ n ∈ A, (∫ θ : UnitAddCircle, ∑ m ∈ A, AddCircle.fourier (m - n) θ ∂μ)
          = ∑ n ∈ A, ∑ m ∈ A, ∫ θ : UnitAddCircle, AddCircle.fourier (m - n) θ ∂μ := by
            refine sum_congr rfl fun n hn ↦ ?_
            exact MeasureTheory.integral_finsetSum _ fun m hm ↦ hint_prod n hn m hm
      _ = ∑ n ∈ A, ∑ m ∈ A, (if m = n then (1 : ℂ) else 0) := by
            refine sum_congr rfl fun n _ ↦ sum_congr rfl fun m _ ↦ ?_
            change ∫ θ : UnitAddCircle, AddCircle.fourier (m - n) θ ∂AddCircle.haarAddCircle =
              if m = n then 1 else 0
            rw [integral_fourier_haarAddCircle]
            simp [sub_eq_zero]
      _ = ∑ n ∈ A, (1 : ℂ) := by
            refine sum_congr rfl fun n hn ↦ ?_
            simp [hn]
      _ = (A.card : ℂ) := by simp
  rw [hinner]
  simp

/-- Cauchy–Schwarz / $L^2$ upper bound for the discrete Fourier $L^1$ norm:
`A.intFourierL1Norm ≤ Real.sqrt (A.card : ℝ)`. -/
theorem intFourierL1Norm_le_sqrt (A : Finset ℤ) :
    A.intFourierL1Norm ≤ Real.sqrt (A.card : ℝ) := by
  rw [intFourierL1Norm_eq_integral_unitAddCircle]
  let μ : MeasureTheory.Measure UnitAddCircle := AddCircle.haarAddCircle
  let g : UnitAddCircle → ℝ := fun θ ↦ ‖∑ n ∈ A, AddCircle.fourier (-n) θ‖
  let m : ℝ := ∫ θ : UnitAddCircle, g θ ∂μ
  have hg_cont : Continuous g :=
    (continuous_finsetSum _ fun _ _ ↦ (AddCircle.fourier _).continuous).norm
  have hg_int : MeasureTheory.Integrable g μ :=
    hg_cont.integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _)
  have hg2_int : MeasureTheory.Integrable (fun θ ↦ g θ ^ 2) μ :=
    (hg_cont.pow 2).integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _)
  have hsq_nonneg : ∀ θ : UnitAddCircle, 0 ≤ g θ ^ 2 - 2 * m * g θ + m ^ 2 := by
    intro θ
    have h : 0 ≤ (g θ - m) ^ 2 := sq_nonneg _
    linarith
  have hint_nonneg : 0 ≤ ∫ θ : UnitAddCircle, (g θ ^ 2 - 2 * m * g θ + m ^ 2) ∂μ :=
    MeasureTheory.integral_nonneg hsq_nonneg
  have hint_eval : ∫ θ : UnitAddCircle, (g θ ^ 2 - 2 * m * g θ + m ^ 2) ∂μ =
      (∫ θ : UnitAddCircle, g θ ^ 2 ∂μ) - m ^ 2 := by
    have h1 : ∫ θ : UnitAddCircle, ((g θ ^ 2 - 2 * m * g θ) + m ^ 2) ∂μ =
        (∫ θ : UnitAddCircle, (g θ ^ 2 - 2 * m * g θ) ∂μ) +
          ∫ _ : UnitAddCircle, m ^ 2 ∂μ :=
      MeasureTheory.integral_add (hg2_int.sub (hg_int.const_mul (2 * m)))
        (MeasureTheory.integrable_const (m ^ 2))
    have h2 : ∫ θ : UnitAddCircle, (g θ ^ 2 - 2 * m * g θ) ∂μ =
        (∫ θ : UnitAddCircle, g θ ^ 2 ∂μ) - ∫ θ : UnitAddCircle, 2 * m * g θ ∂μ :=
      MeasureTheory.integral_sub hg2_int (hg_int.const_mul (2 * m))
    have h3 : ∫ θ : UnitAddCircle, 2 * m * g θ ∂μ = 2 * m * m :=
      MeasureTheory.integral_const_mul (2 * m) g
    have h4 : ∫ _ : UnitAddCircle, m ^ 2 ∂μ = m ^ 2 := by
      rw [MeasureTheory.integral_const, MeasureTheory.probReal_univ, one_smul]
    change ∫ θ : UnitAddCircle, ((g θ ^ 2 - 2 * m * g θ) + m ^ 2) ∂μ =
      (∫ θ : UnitAddCircle, g θ ^ 2 ∂μ) - m ^ 2
    rw [h1, h2, h3, h4]
    ring
  have hm_sq : m ^ 2 ≤ (A.card : ℝ) := by
    have h1 : m ^ 2 ≤ ∫ θ : UnitAddCircle, g θ ^ 2 ∂μ := by linarith
    exact h1.trans_eq (integral_norm_sum_fourier_sq A)
  exact Real.le_sqrt_of_sq_le hm_sq

end IntFourierL1Norm

section Conjectures

/-- The Bloom–Green structural conjecture for integer sets with logarithmic Fourier $L^1$ norm:
for every `K > 0`, there exist `M, R : ℕ` such that for every `ε > 0`, every sufficiently large
finite set `A ⊆ ℤ` with `A.intFourierL1Norm ≤ K * Real.log (A.card : ℝ)` has indicator function
expressible as a `±1`-signed sum of at most `M` integer arithmetic progressions of length at most
`A.card` together with a `±1`-signed sum of at most `R` error sets whose union has size at most
`ε * A.card`. -/
@[expose] def BloomGreenStructureConjecture : Prop :=
  ∀ K : ℝ, 0 < K → ∃ M R : ℕ, ∀ ε : ℝ, 0 < ε → ∃ N₀ : ℕ, ∀ A : Finset ℤ,
    N₀ ≤ A.card → A.intFourierL1Norm ≤ K * Real.log (A.card : ℝ) →
      ∃ (m r : ℕ) (P : Fin m → Finset ℤ) (X : Fin r → Finset ℤ)
        (ε' : Fin m → ℤ) (η' : Fin r → ℤ),
        m ≤ M ∧ r ≤ R ∧
        (∀ i : Fin m, ∃ L ≤ A.card, IsIntArithProgOfLen (P i) L) ∧
        ((Finset.univ.biUnion X).card : ℝ) ≤ ε * (A.card : ℝ) ∧
        (∀ i : Fin m, ε' i = -1 ∨ ε' i = 1) ∧
        (∀ j : Fin r, η' j = -1 ∨ η' j = 1) ∧
        ∀ x : ℤ, (if x ∈ A then (1 : ℤ) else 0) =
          (∑ i : Fin m, ε' i * (if x ∈ P i then 1 else 0)) +
            ∑ j : Fin r, η' j * (if x ∈ X j then 1 else 0)

/-- Definitional unfolding of `Finset.BloomGreenStructureConjecture`. -/
theorem bloomGreenStructureConjecture_def :
    BloomGreenStructureConjecture =
      ∀ K : ℝ, 0 < K → ∃ M R : ℕ, ∀ ε : ℝ, 0 < ε → ∃ N₀ : ℕ, ∀ A : Finset ℤ,
        N₀ ≤ A.card → A.intFourierL1Norm ≤ K * Real.log (A.card : ℝ) →
          ∃ (m r : ℕ) (P : Fin m → Finset ℤ) (X : Fin r → Finset ℤ)
            (ε' : Fin m → ℤ) (η' : Fin r → ℤ),
            m ≤ M ∧ r ≤ R ∧
            (∀ i : Fin m, ∃ L ≤ A.card, IsIntArithProgOfLen (P i) L) ∧
            ((Finset.univ.biUnion X).card : ℝ) ≤ ε * (A.card : ℝ) ∧
            (∀ i : Fin m, ε' i = -1 ∨ ε' i = 1) ∧
            (∀ j : Fin r, η' j = -1 ∨ η' j = 1) ∧
            ∀ x : ℤ, (if x ∈ A then (1 : ℤ) else 0) =
              (∑ i : Fin m, ε' i * (if x ∈ P i then 1 else 0)) +
                ∑ j : Fin r, η' j * (if x ∈ X j then 1 else 0) :=
  rfl

/-- Characterization of `Finset.BloomGreenStructureConjecture`. -/
@[simp, grind =]
theorem bloomGreenStructureConjecture_iff :
    BloomGreenStructureConjecture ↔
      ∀ K : ℝ, 0 < K → ∃ M R : ℕ, ∀ ε : ℝ, 0 < ε → ∃ N₀ : ℕ, ∀ A : Finset ℤ,
        N₀ ≤ A.card → A.intFourierL1Norm ≤ K * Real.log (A.card : ℝ) →
          ∃ (m r : ℕ) (P : Fin m → Finset ℤ) (X : Fin r → Finset ℤ)
            (ε' : Fin m → ℤ) (η' : Fin r → ℤ),
            m ≤ M ∧ r ≤ R ∧
            (∀ i : Fin m, ∃ L ≤ A.card, IsIntArithProgOfLen (P i) L) ∧
            ((Finset.univ.biUnion X).card : ℝ) ≤ ε * (A.card : ℝ) ∧
            (∀ i : Fin m, ε' i = -1 ∨ ε' i = 1) ∧
            (∀ j : Fin r, η' j = -1 ∨ η' j = 1) ∧
            ∀ x : ℤ, (if x ∈ A then (1 : ℤ) else 0) =
              (∑ i : Fin m, ε' i * (if x ∈ P i then 1 else 0)) +
                ∑ j : Fin r, η' j * (if x ∈ X j then 1 else 0) :=
  Iff.rfl

/-- The Bloom–Green additive-dimension conjecture for integer sets with logarithmic Fourier $L^1$
norm: for every `K > 0`, there exist `C₁, C₂, c > 0` and `N₀ ≥ 1` such that every finite set
`A ⊆ ℤ` with `N₀ ≤ A.card` and `A.intFourierL1Norm ≤ K * Real.log (A.card : ℝ)` has additive
dimension at most `C₁ * (Real.log (A.card : ℝ)) ^ 2` and contains a subset `B ⊆ A` with
`c * A.card ≤ B.card` and `B.addDim ≤ C₂ * Real.log (A.card : ℝ)`. -/
@[expose] def BloomGreenDimensionConjecture : Prop :=
  ∀ K : ℝ, 0 < K → ∃ (C₁ C₂ c : ℝ) (N₀ : ℕ),
    0 < C₁ ∧ 0 < C₂ ∧ 0 < c ∧ 1 ≤ N₀ ∧
      ∀ (A : Finset ℤ), N₀ ≤ A.card → A.intFourierL1Norm ≤ K * Real.log (A.card : ℝ) →
        (A.addDim : ℝ) ≤ C₁ * (Real.log (A.card : ℝ)) ^ 2 ∧
          ∃ B : Finset ℤ, B ⊆ A ∧ c * (A.card : ℝ) ≤ (B.card : ℝ) ∧
            (B.addDim : ℝ) ≤ C₂ * Real.log (A.card : ℝ)

/-- Definitional unfolding of `Finset.BloomGreenDimensionConjecture`. -/
theorem bloomGreenDimensionConjecture_def :
    BloomGreenDimensionConjecture =
      ∀ K : ℝ, 0 < K → ∃ (C₁ C₂ c : ℝ) (N₀ : ℕ),
        0 < C₁ ∧ 0 < C₂ ∧ 0 < c ∧ 1 ≤ N₀ ∧
          ∀ (A : Finset ℤ), N₀ ≤ A.card → A.intFourierL1Norm ≤ K * Real.log (A.card : ℝ) →
            (A.addDim : ℝ) ≤ C₁ * (Real.log (A.card : ℝ)) ^ 2 ∧
              ∃ B : Finset ℤ, B ⊆ A ∧ c * (A.card : ℝ) ≤ (B.card : ℝ) ∧
                (B.addDim : ℝ) ≤ C₂ * Real.log (A.card : ℝ) :=
  rfl

/-- Characterization of `Finset.BloomGreenDimensionConjecture`. -/
@[simp, grind =]
theorem bloomGreenDimensionConjecture_iff :
    BloomGreenDimensionConjecture ↔
      ∀ K : ℝ, 0 < K → ∃ (C₁ C₂ c : ℝ) (N₀ : ℕ),
        0 < C₁ ∧ 0 < C₂ ∧ 0 < c ∧ 1 ≤ N₀ ∧
          ∀ (A : Finset ℤ), N₀ ≤ A.card → A.intFourierL1Norm ≤ K * Real.log (A.card : ℝ) →
            (A.addDim : ℝ) ≤ C₁ * (Real.log (A.card : ℝ)) ^ 2 ∧
              ∃ B : Finset ℤ, B ⊆ A ∧ c * (A.card : ℝ) ≤ (B.card : ℝ) ∧
                (B.addDim : ℝ) ≤ C₂ * Real.log (A.card : ℝ) :=
  Iff.rfl

end Conjectures

end Finset
