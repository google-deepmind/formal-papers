module

public import PaperLib.Statistics.SurveySampling.HorvitzThompson
public import Mathlib.Data.Finset.Powerset
public import Mathlib.Analysis.Matrix.PosDef
public import Mathlib.MeasureTheory.Integral.Bochner.Basic

import TauCeti.Probability.Distributions.Uniform.Finite.Basic
import TauCeti.Probability.Distributions.Uniform.Finite.Hoeffding
import TauCeti.Probability.Distributions.Uniform.Finite.Inclusion
import TauCeti.Probability.Distributions.Uniform.Finite.Moments
import TauCeti.Probability.Distributions.Uniform.Finite.TotalVariation

/-!
# Combinatorial Incidence Counts and Matrix Moments for Uniform Subset Sampling

This module provides first- and second-order element inclusion counts on `Finset.powersetCard`
together with diagonal projection matrices `ProbabilityTheory.diagProjMatrix` and their first-
and second-order matrix moments under `ProbabilityTheory.uniformSubsetMeasure U q`.

## References

* Atish Agarwala, Jeffrey Pennington, *High dimensional analysis reveals conservative sharpening
  and a stochastic edge of stability*, arXiv:2404.19261 (2024) (source licensed under CC BY
  4.0).
-/

public section

open scoped BigOperators

namespace Finset

section PowersetCardIncidence

variable {U : Type*} [Fintype U]

/-- Number of `q`-element subsets of `Finset.univ` containing a fixed element `i` (`1 ≤ q`). -/
theorem card_powersetCard_filter_mem [DecidableEq U] {q : ℕ} (hq : 1 ≤ q) (i : U) :
    ((Finset.univ.powersetCard q : Finset (Finset U)).filter fun S ↦ i ∈ S).card =
      Nat.choose (Fintype.card U - 1) (q - 1) := by
  have hfilter : ((Finset.univ.powersetCard q : Finset (Finset U)).filter fun S ↦ i ∈ S) =
      ((Finset.univ : Finset U).powersetCard q).filter ({i} ⊆ ·) := by
    ext S; simp [Finset.singleton_subset_iff]
  rw [hfilter, Finset.card_filter_powersetCard_subset {i} Finset.univ q
    (Finset.subset_univ _) (by simpa using hq), Finset.card_singleton, Finset.card_univ]

/-- Number of `q`-element subsets of `Finset.univ` containing two distinct elements `i ≠ j`
(`2 ≤ q`). -/
theorem card_powersetCard_filter_mem_pair [DecidableEq U] {q : ℕ} (hq : 2 ≤ q)
    {i j : U} (hij : i ≠ j) :
    ((Finset.univ.powersetCard q : Finset (Finset U)).filter fun S ↦ i ∈ S ∧ j ∈ S).card =
      Nat.choose (Fintype.card U - 2) (q - 2) := by
  have hfilter : ((Finset.univ.powersetCard q : Finset (Finset U)).filter
      fun S ↦ i ∈ S ∧ j ∈ S) =
      ((Finset.univ : Finset U).powersetCard q).filter ({i, j} ⊆ ·) := by
    ext S
    simp only [Finset.mem_filter, Finset.mem_powersetCard, Finset.subset_univ, true_and,
      Finset.insert_subset_iff, Finset.singleton_subset_iff]
  rw [hfilter, Finset.card_filter_powersetCard_subset {i, j} Finset.univ q
    (Finset.subset_univ _) (by rw [Finset.card_pair hij]; exact hq),
    Finset.card_pair hij, Finset.card_univ]

/-- When `q ≤ 1`, no `q`-element subset contains two distinct elements `i ≠ j`. -/
theorem card_powersetCard_filter_mem_pair_of_le_one [DecidableEq U] {q : ℕ} (hq : q ≤ 1)
    {i j : U} (hij : i ≠ j) :
    ((Finset.univ.powersetCard q : Finset (Finset U)).filter fun S ↦ i ∈ S ∧ j ∈ S).card = 0 := by
  rw [Finset.card_eq_zero, Finset.filter_eq_empty_iff]
  intro S hS
  rw [Finset.mem_powersetCard] at hS
  rintro ⟨hiS, hjS⟩
  have hle : ({i, j} : Finset U).card ≤ S.card :=
    Finset.card_le_card (Finset.insert_subset_iff.mpr ⟨hiS, Finset.singleton_subset_iff.mpr hjS⟩)
  rw [Finset.card_pair hij, hS.2] at hle
  omega

end PowersetCardIncidence

end Finset

namespace ProbabilityTheory

open MeasureTheory Matrix

section DiagProjMatrix

variable {U : Type*} [DecidableEq U]

/-- Diagonal coordinate projection matrix associated with a subset `S : Finset U`, having entry `1`
at `(i, i)` for `i ∈ S` and `0` elsewhere. -/
def diagProjMatrix (S : Finset U) : Matrix U U ℝ :=
  Matrix.diagonal fun i ↦ if i ∈ S then 1 else 0

/-- Definitional unfolding of `ProbabilityTheory.diagProjMatrix`. -/
theorem diagProjMatrix_def (S : Finset U) :
    diagProjMatrix S = Matrix.diagonal fun i ↦ if i ∈ S then 1 else 0 := by rfl

@[simp]
theorem diagProjMatrix_apply_same (S : Finset U) (i : U) :
    diagProjMatrix S i i = if i ∈ S then 1 else 0 := by
  simp [diagProjMatrix_def]

@[simp]
theorem diagProjMatrix_apply_of_ne (S : Finset U) {i j : U} (hij : i ≠ j) :
    diagProjMatrix S i j = 0 := by
  simp [diagProjMatrix_def, hij]

@[simp]
theorem diagProjMatrix_transpose (S : Finset U) :
    (diagProjMatrix S)ᵀ = diagProjMatrix S := by
  simp [diagProjMatrix_def]

@[simp]
theorem diagProjMatrix_mul_self [Fintype U] (S : Finset U) :
    diagProjMatrix S * diagProjMatrix S = diagProjMatrix S := by
  ext i j
  by_cases hij : i = j
  · subst hij
    rw [diagProjMatrix_def, Matrix.diagonal_mul_diagonal, Matrix.diagonal_apply_eq]
    by_cases hi : i ∈ S <;> simp [hi]
  · rw [diagProjMatrix_def, Matrix.diagonal_mul_diagonal,
      Matrix.diagonal_apply_ne _ hij, Matrix.diagonal_apply_ne _ hij]

@[simp]
theorem diagProjMatrix_univ [Fintype U] :
    diagProjMatrix (Finset.univ : Finset U) = 1 := by
  ext i j
  by_cases hij : i = j
  · subst hij; simp
  · simp [hij]

end DiagProjMatrix

section UniformSubsetMatrixMoments

variable {U : Type*} [Fintype U]

private lemma integral_uniformSubsetMeasure_eq (q : ℕ) (g : Finset U → ℝ) :
    ∫ S, g S ∂(uniformSubsetMeasure U q) =
      (Nat.choose (Fintype.card U) q : ℝ)⁻¹ * ∑ S ∈ Finset.univ.powersetCard q, g S := by
  classical
  rw [uniformSubsetMeasure_def, integral_fintype Integrable.of_finite]
  have hcard : (Finset.univ.powersetCard q : Finset (Finset U)).card =
      Nat.choose (Fintype.card U) q := by
    simp [Finset.card_powersetCard]
  have hmass : ∀ S : Finset U,
      (uniformOn ((Finset.univ : Finset U).powersetCard q : Set (Finset U))).real {S} =
        if S ∈ (Finset.univ : Finset U).powersetCard q then
          (Nat.choose (Fintype.card U) q : ℝ)⁻¹
        else 0 := by
    intro S
    rw [Measure.real,
      show ({S} : Set (Finset U)) = (({S} : Finset (Finset U)) : Set (Finset U)) by simp,
      uniformOn_apply_finset, ENNReal.toReal_div, ENNReal.toReal_natCast, ENNReal.toReal_natCast,
      hcard]
    by_cases hS : S ∈ (Finset.univ : Finset U).powersetCard q
    · have hinter : (Finset.univ : Finset U).powersetCard q ∩ {S} = {S} :=
        Finset.inter_eq_right.mpr (Finset.singleton_subset_iff.mpr hS)
      rw [hinter]; simp [hS, div_eq_inv_mul]
    · simp [hS]
  calc ∑ S : Finset U,
          (uniformOn ((Finset.univ : Finset U).powersetCard q : Set (Finset U))).real {S} • g S
      = ∑ S : Finset U, if S ∈ (Finset.univ : Finset U).powersetCard q then
          (Nat.choose (Fintype.card U) q : ℝ)⁻¹ * g S else 0 :=
        Finset.sum_congr rfl fun S _ ↦ by rw [smul_eq_mul, hmass S]; split_ifs <;> simp
    _ = ∑ S ∈ (Finset.univ : Finset U).powersetCard q,
          (Nat.choose (Fintype.card U) q : ℝ)⁻¹ * g S := by
        rw [← Finset.sum_filter]; congr 1; ext S; simp
    _ = (Nat.choose (Fintype.card U) q : ℝ)⁻¹ *
          ∑ S ∈ (Finset.univ : Finset U).powersetCard q, g S := by rw [Finset.mul_sum]

private lemma choose_sub_one_mul_inv_choose {D B : ℕ} (hB : 1 ≤ B) (hBD : B ≤ D) :
    (Nat.choose (D - 1) (B - 1) : ℝ) * (Nat.choose D B : ℝ)⁻¹ = (B : ℝ) / (D : ℝ) := by
  have hD1 : 1 ≤ D := hB.trans hBD
  have hD_ne : (D : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
  have hch_ne : (Nat.choose D B : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.choose_pos hBD).ne'
  have hnat : D * Nat.choose (D - 1) (B - 1) = B * Nat.choose D B := by
    have h := Nat.add_one_mul_choose_eq (D - 1) (B - 1)
    rw [Nat.sub_add_cancel hD1, Nat.sub_add_cancel hB] at h
    linarith
  have hreal : (D : ℝ) * (Nat.choose (D - 1) (B - 1) : ℝ) = (B : ℝ) * (Nat.choose D B : ℝ) := by
    exact_mod_cast hnat
  field_simp [hD_ne, hch_ne]
  linarith

private lemma choose_sub_two_mul_inv_choose {D B : ℕ} (hB : 2 ≤ B) (hBD : B ≤ D) :
    (Nat.choose (D - 2) (B - 2) : ℝ) * (Nat.choose D B : ℝ)⁻¹ =
      ((B : ℝ) / (D : ℝ)) * (((B : ℝ) - 1) / ((D : ℝ) - 1)) := by
  have hD2 : 2 ≤ D := hB.trans hBD
  have hD1 : 1 ≤ D := by omega
  have hB1 : 1 ≤ B := by omega
  have hD_ne : (D : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
  have hDm1_ne : (D : ℝ) - 1 ≠ 0 := sub_ne_zero.mpr (by exact_mod_cast (by omega : D ≠ 1))
  have hch_ne : (Nat.choose D B : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.choose_pos hBD).ne'
  have hnat1 : D * Nat.choose (D - 1) (B - 1) = B * Nat.choose D B := by
    have h := Nat.add_one_mul_choose_eq (D - 1) (B - 1)
    rw [Nat.sub_add_cancel hD1, Nat.sub_add_cancel hB1] at h
    linarith
  have hnat2 : (D - 1) * Nat.choose (D - 2) (B - 2) = (B - 1) * Nat.choose (D - 1) (B - 1) := by
    have h := Nat.add_one_mul_choose_eq (D - 2) (B - 2)
    have hD_sub2 : D - 2 + 1 = D - 1 := by omega
    have hB_sub2 : B - 2 + 1 = B - 1 := by omega
    rw [hD_sub2, hB_sub2] at h
    linarith
  have hnat : D * (D - 1) * Nat.choose (D - 2) (B - 2) = B * (B - 1) * Nat.choose D B := by
    calc D * (D - 1) * Nat.choose (D - 2) (B - 2)
        = D * ((D - 1) * Nat.choose (D - 2) (B - 2)) := by ring
      _ = D * ((B - 1) * Nat.choose (D - 1) (B - 1)) := by rw [hnat2]
      _ = (B - 1) * (D * Nat.choose (D - 1) (B - 1)) := by ring
      _ = (B - 1) * (B * Nat.choose D B) := by rw [hnat1]
      _ = B * (B - 1) * Nat.choose D B := by ring
  have hreal : (D : ℝ) * ((D : ℝ) - 1) * (Nat.choose (D - 2) (B - 2) : ℝ) =
      (B : ℝ) * ((B : ℝ) - 1) * (Nat.choose D B : ℝ) := by
    have hD_sub : ((D - 1 : ℕ) : ℝ) = (D : ℝ) - 1 := by rw [Nat.cast_sub hD1, Nat.cast_one]
    have hB_sub : ((B - 1 : ℕ) : ℝ) = (B : ℝ) - 1 := by rw [Nat.cast_sub hB1, Nat.cast_one]
    rw [← hD_sub, ← hB_sub]
    exact_mod_cast hnat
  field_simp [hD_ne, hDm1_ne, hch_ne]
  linarith

variable [DecidableEq U]

/-- Entrywise first moment of `diagProjMatrix S` under `uniformSubsetMeasure U q`. -/
theorem integral_diagProjMatrix_entry_uniformSubsetMeasure {q : ℕ} (hq : q ≤ Fintype.card U)
    (i j : U) :
    ∫ S, diagProjMatrix S i j ∂(uniformSubsetMeasure U q) =
      if i = j then (q : ℝ) / (Fintype.card U : ℝ) else 0 := by
  by_cases hij : i = j
  · subst hij
    simp only [↓reduceIte, diagProjMatrix_apply_same]
    rcases Nat.eq_zero_or_pos q with rfl | hq_pos
    · simp [integral_uniformSubsetMeasure_eq]
    · rw [integral_uniformSubsetMeasure_eq]
      have hsum : (∑ S ∈ (Finset.univ : Finset U).powersetCard q,
          (if i ∈ S then (1 : ℝ) else 0)) =
          (Nat.choose (Fintype.card U - 1) (q - 1) : ℝ) := by
        rw [Finset.sum_boole, Finset.card_powersetCard_filter_mem hq_pos i]
      rw [hsum, mul_comm]
      exact choose_sub_one_mul_inv_choose hq_pos hq
  · simp [hij]

/-- Second-order diagonal entry moment `∫ S, diagProjMatrix S i i * diagProjMatrix S j j` under
`uniformSubsetMeasure U q`. -/
theorem integral_diagProjMatrix_pair_uniformSubsetMeasure {q : ℕ} (hq : q ≤ Fintype.card U)
    (i j : U) :
    ∫ S, diagProjMatrix S i i * diagProjMatrix S j j ∂(uniformSubsetMeasure U q) =
      if i = j then (q : ℝ) / (Fintype.card U : ℝ)
      else ((q : ℝ) / (Fintype.card U : ℝ)) *
        (((q : ℝ) - 1) / ((Fintype.card U : ℝ) - 1)) := by
  by_cases hij : i = j
  · subst hij
    simp only [↓reduceIte, diagProjMatrix_apply_same]
    have hmul : (fun S : Finset U ↦
        (if i ∈ S then (1 : ℝ) else 0) * (if i ∈ S then (1 : ℝ) else 0)) =
        fun S : Finset U ↦ diagProjMatrix S i i := by
      ext S; by_cases hi : i ∈ S <;> simp [hi]
    rw [hmul]
    simpa using integral_diagProjMatrix_entry_uniformSubsetMeasure hq i i
  · simp only [hij, ↓reduceIte, diagProjMatrix_apply_same]
    rcases le_or_gt q 1 with hq1 | hq2
    · have hsum : (∑ S ∈ (Finset.univ : Finset U).powersetCard q,
          (if i ∈ S then (1 : ℝ) else 0) * (if j ∈ S then (1 : ℝ) else 0)) = 0 := by
        have hite : ∀ S : Finset U,
            (if i ∈ S then (1 : ℝ) else 0) * (if j ∈ S then (1 : ℝ) else 0) =
              if i ∈ S ∧ j ∈ S then 1 else 0 := fun S ↦ by
          by_cases hi : i ∈ S <;> by_cases hj : j ∈ S <;> simp [hi, hj]
        simp_rw [hite, Finset.sum_boole,
          Finset.card_powersetCard_filter_mem_pair_of_le_one hq1 hij, Nat.cast_zero]
      rw [integral_uniformSubsetMeasure_eq, hsum, mul_zero]
      rcases Nat.eq_zero_or_pos q with rfl | hq_pos
      · simp
      · have hq_eq : q = 1 := by omega
        subst hq_eq
        simp
    · rw [integral_uniformSubsetMeasure_eq]
      have hite : ∀ S : Finset U,
          (if i ∈ S then (1 : ℝ) else 0) * (if j ∈ S then (1 : ℝ) else 0) =
            if i ∈ S ∧ j ∈ S then 1 else 0 := fun S ↦ by
        by_cases hi : i ∈ S <;> by_cases hj : j ∈ S <;> simp [hi, hj]
      have hsum : (∑ S ∈ (Finset.univ : Finset U).powersetCard q,
          (if i ∈ S then (1 : ℝ) else 0) * (if j ∈ S then (1 : ℝ) else 0)) =
          (Nat.choose (Fintype.card U - 2) (q - 2) : ℝ) := by
        simp_rw [hite, Finset.sum_boole, Finset.card_powersetCard_filter_mem_pair hq2 hij]
      rw [hsum, mul_comm]
      exact choose_sub_two_mul_inv_choose hq2 hq

/-- Matrix first moment `𝔼[diagProjMatrix S] = (q / |U|) • I` under
`uniformSubsetMeasure U q`. -/
theorem integral_diagProjMatrix_uniformSubsetMeasure {q : ℕ} (hq : q ≤ Fintype.card U) :
    (Matrix.of fun i j ↦ ∫ S, diagProjMatrix S i j ∂(uniformSubsetMeasure U q)) =
      ((q : ℝ) / (Fintype.card U : ℝ)) • (1 : Matrix U U ℝ) := by
  ext i j
  rw [Matrix.of_apply, integral_diagProjMatrix_entry_uniformSubsetMeasure hq i j]
  by_cases hij : i = j
  · subst hij; simp
  · simp [hij]

/-- Matrix second moment `𝔼[diagProjMatrix S * M * diagProjMatrix S]` under
`uniformSubsetMeasure U q` for `q ≤ Fintype.card U`. -/
theorem integral_diagProjMatrix_mul_self_uniformSubsetMeasure {q : ℕ}
    (hqN : q ≤ Fintype.card U) (M : Matrix U U ℝ) :
    (Matrix.of fun i j ↦
        ∫ S, (diagProjMatrix S * M * diagProjMatrix S) i j ∂(uniformSubsetMeasure U q)) =
      (((q : ℝ) / (Fintype.card U : ℝ)) * (((q : ℝ) - 1) / ((Fintype.card U : ℝ) - 1))) • M +
        (((q : ℝ) / (Fintype.card U : ℝ)) -
          ((q : ℝ) / (Fintype.card U : ℝ)) * (((q : ℝ) - 1) / ((Fintype.card U : ℝ) - 1))) •
          Matrix.diagonal (Matrix.diag M) := by
  ext i j
  have hentry : ∀ S : Finset U, (diagProjMatrix S * M * diagProjMatrix S) i j =
      (diagProjMatrix S i i * diagProjMatrix S j j) * M i j := fun S ↦ by
    have hleft : (diagProjMatrix S * (M * diagProjMatrix S)) i j =
        diagProjMatrix S i i * (M * diagProjMatrix S) i j := by
      rw [Matrix.mul_apply, Finset.sum_eq_single i]
      · intro k _ hki
        rw [diagProjMatrix_apply_of_ne S hki.symm, zero_mul]
      · intro hi; exact absurd (Finset.mem_univ i) hi
    have hright : (M * diagProjMatrix S) i j = M i j * diagProjMatrix S j j := by
      rw [Matrix.mul_apply, Finset.sum_eq_single j]
      · intro k _ hkj
        rw [diagProjMatrix_apply_of_ne S hkj, mul_zero]
      · intro hj; exact absurd (Finset.mem_univ j) hj
    rw [Matrix.mul_assoc, hleft, hright]
    ring
  simp_rw [Matrix.of_apply, hentry, integral_mul_const,
    integral_diagProjMatrix_pair_uniformSubsetMeasure hqN i j]
  by_cases hij : i = j
  · subst hij
    simp only [↓reduceIte, Matrix.add_apply, Matrix.smul_apply, smul_eq_mul,
      Matrix.diagonal_apply_eq, Matrix.diag_apply]
    ring
  · simp only [hij, ↓reduceIte, Matrix.add_apply, Matrix.smul_apply, smul_eq_mul,
      Matrix.diagonal_apply_ne _ hij]
    ring

end UniformSubsetMatrixMoments

end ProbabilityTheory
