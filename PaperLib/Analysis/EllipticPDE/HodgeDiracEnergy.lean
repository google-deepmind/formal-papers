/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The PaperLib contributors
-/
module

public import PaperLib.Analysis.EllipticPDE.DiracBeltrami
public import Mathlib.Analysis.InnerProductSpace.Laplacian

import Mathlib.Analysis.Calculus.FDeriv.Symmetric
import TauCeti.Analysis.Calculus.Gradient
import TauCeti.Analysis.Distribution.TestFunction.LineDeriv
import TauCeti.Analysis.InnerProductSpace.Laplacian.Basic
import TauCeti.Analysis.Sobolev.W1p.Density
import TauCeti.Analysis.Sobolev.WeakDeriv.Laplacian
import TauCeti.MeasureTheory.Function.Lp.Norm

/-!
# Clifford Symbol Isometries, Hodge--Laplacian Identities, and Global Energy

Clifford anticommutation and principal symbol isometries for the Hodge--Dirac operators
`𝓓⁺ = d + δ` and `𝓓⁻ = d - δ`, componentwise Hodge--Laplacian identities `𝓓⁺² = -(𝓓⁻)² = Δ`,
and global `L²(ℝⁿ)` energy identities `‖𝓓⁺ G‖² = ‖𝓓⁻ G‖² = ∑ s, ‖∇ G_s‖²` under standard
Lean axioms.

## Main declarations

* `EllipticPDE.wedgeBasisCLM_contractBasisCLM_add`, `EllipticPDE.diracPlusSymbol`,
  `EllipticPDE.diracPlusSymbol_def`, `EllipticPDE.diracPlusSymbol_apply`,
  `EllipticPDE.diracMinusSymbol`, `EllipticPDE.diracMinusSymbol_def`,
  `EllipticPDE.diracMinusSymbol_apply`, `EllipticPDE.norm_diracPlusSymbol`,
  `EllipticPDE.norm_diracMinusSymbol`: Clifford relation and symbol norm isometries.
* `EllipticPDE.smoothHodgeDiracPlus_sq_apply`, `EllipticPDE.neg_smoothHodgeDiracMinus_sq_apply`,
  `EllipticPDE.norm_hodgeDiracPlusL_top_sq`, `EllipticPDE.norm_hodgeDiracMinusL_top_sq`:
  componentwise Hodge--Laplacian formulas and whole-space `L²(ℝⁿ)` energy identities.

## References

* Erik Duse, *A generalized Montel theorem for a class of first order elliptic equations with
  measurable coefficients*, arXiv:2011.12185 (2020) (source licensed under CC BY 4.0).
-/

public section

noncomputable section

namespace EllipticPDE

open Filter MeasureTheory Metric Set TopologicalSpace
open scoped ContDiff Distributions ENNReal Gradient InnerProductSpace Laplacian Topology

/-! ### Section 1: Clifford Relation and Symbol Norm Isometries -/

section CliffordAndSymbols

variable {n : ℕ}

private lemma basisEraseSign_insert_of_notMem {I : Type*} [LinearOrder I]
    {i : I} {s : Finset I} (_ : i ∉ s) :
    TauCeti.ExteriorAlgebra.basisEraseSign i (insert i s) =
      TauCeti.ExteriorAlgebra.basisEraseSign i s := by
  simp only [TauCeti.ExteriorAlgebra.basisEraseSign_eq_neg_one_pow_card_filter_lt]
  congr 2; ext j; simp only [Finset.mem_filter, Finset.mem_insert]
  exact ⟨fun ⟨h, hlt⟩ ↦ ⟨h.resolve_left fun hji ↦ (lt_irrefl j (hji ▸ hlt)).elim, hlt⟩,
    fun ⟨hj, hlt⟩ ↦ ⟨Or.inr hj, hlt⟩⟩

private lemma basisEraseSign_cast_sq {n : ℕ} (i : Fin n) (s : Finset (Fin n)) :
    (TauCeti.ExteriorAlgebra.basisEraseSign i s : ℝ) *
      (TauCeti.ExteriorAlgebra.basisEraseSign i s : ℝ) = 1 := by
  rcases Int.units_eq_one_or (TauCeti.ExteriorAlgebra.basisEraseSign i s) with h | h <;>
    rw [h] <;> norm_num

private lemma basisEraseSign_erase_of_lt {I : Type*} [LinearOrder I]
    {i j : I} {s : Finset I} (hi : i ∈ s) (hij : i < j) :
    (TauCeti.ExteriorAlgebra.basisEraseSign j (s.erase i) : ℝ) =
      -(TauCeti.ExteriorAlgebra.basisEraseSign j s : ℝ) := by
  simp only [TauCeti.ExteriorAlgebra.basisEraseSign_eq_neg_one_pow_card_filter_lt]
  have hsub : (s.filter (· < j)).erase i = (s.erase i).filter (· < j) := by
    ext k; simp only [Finset.mem_erase, Finset.mem_filter]; tauto
  have hmem : i ∈ s.filter (· < j) := Finset.mem_filter.mpr ⟨hi, hij⟩
  have hcard : ((s.erase i).filter (· < j)).card + 1 = (s.filter (· < j)).card := by
    rw [← hsub]; exact Finset.card_erase_add_one hmem
  rw [← hcard, pow_succ]; simp

private lemma basisEraseSign_erase_of_gt {I : Type*} [LinearOrder I]
    {i j : I} {s : Finset I} (hji : j < i) :
    (TauCeti.ExteriorAlgebra.basisEraseSign j (s.erase i) : ℝ) =
      (TauCeti.ExteriorAlgebra.basisEraseSign j s : ℝ) := by
  simp only [TauCeti.ExteriorAlgebra.basisEraseSign_eq_neg_one_pow_card_filter_lt]
  have hsub : (s.erase i).filter (· < j) = s.filter (· < j) := by
    ext k; simp only [Finset.mem_filter, Finset.mem_erase]
    exact ⟨fun ⟨⟨_, hk⟩, hlt⟩ ↦ ⟨hk, hlt⟩,
      fun ⟨hk, hlt⟩ ↦ ⟨⟨fun hki ↦ lt_asymm hji (hki ▸ hlt), hk⟩, hlt⟩⟩
  rw [hsub]

private lemma basisEraseSign_insert_of_lt {I : Type*} [LinearOrder I]
    {i j : I} {s : Finset I} (hj : j ∉ s) (hji : j < i) :
    (TauCeti.ExteriorAlgebra.basisEraseSign i (insert j s) : ℝ) =
      -(TauCeti.ExteriorAlgebra.basisEraseSign i s : ℝ) := by
  simp only [TauCeti.ExteriorAlgebra.basisEraseSign_eq_neg_one_pow_card_filter_lt]
  have hsub : (insert j s).filter (· < i) = insert j (s.filter (· < i)) := by
    ext k; simp only [Finset.mem_filter, Finset.mem_insert]
    exact ⟨fun ⟨h, hlt⟩ ↦ h.elim (fun hk ↦ Or.inl hk) (fun hk ↦ Or.inr ⟨hk, hlt⟩),
      fun h ↦ h.elim (fun hk ↦ ⟨Or.inl hk, hk ▸ hji⟩) (fun ⟨hk, hlt⟩ ↦ ⟨Or.inr hk, hlt⟩)⟩
  have hnot : j ∉ s.filter (· < i) := fun h ↦ hj (Finset.mem_filter.mp h).1
  rw [hsub, Finset.card_insert_of_notMem hnot, pow_succ]; simp

private lemma basisEraseSign_insert_of_gt {I : Type*} [LinearOrder I]
    {i j : I} {s : Finset I} (hij : i < j) :
    (TauCeti.ExteriorAlgebra.basisEraseSign i (insert j s) : ℝ) =
      (TauCeti.ExteriorAlgebra.basisEraseSign i s : ℝ) := by
  simp only [TauCeti.ExteriorAlgebra.basisEraseSign_eq_neg_one_pow_card_filter_lt]
  have hsub : (insert j s).filter (· < i) = s.filter (· < i) := by
    ext k; simp only [Finset.mem_filter, Finset.mem_insert]
    exact ⟨fun ⟨h, hlt⟩ ↦ ⟨h.resolve_left fun hkj ↦ lt_asymm hij (hkj ▸ hlt), hlt⟩,
      fun ⟨hk, hlt⟩ ↦ ⟨Or.inr hk, hlt⟩⟩
  rw [hsub]

/-- **Clifford anticommutation relation** between coordinate wedge multiplication `W_i` and
coordinate interior contraction `C_j`: `W_i (C_j α) + C_j (W_i α) = δ_{ij} α`. -/
theorem wedgeBasisCLM_contractBasisCLM_add (i j : Fin n) (α : ExteriorFormFiber n) :
    wedgeBasisCLM i (contractBasisCLM j α) + contractBasisCLM j (wedgeBasisCLM i α) =
      if i = j then α else 0 := by
  ext s
  simp only [PiLp.add_apply, wedgeBasisCLM_apply, contractBasisCLM_apply]
  by_cases hij : i = j
  · subst hij
    rw [ite_eq_left_iff.mpr fun h ↦ (h rfl).elim]
    by_cases his : i ∈ s
    · have his_e : i ∉ s.erase i := Finset.notMem_erase i s
      have hsign : TauCeti.ExteriorAlgebra.basisEraseSign i (s.erase i) =
          TauCeti.ExteriorAlgebra.basisEraseSign i s := by
        conv_rhs => rw [← Finset.insert_erase his]
        exact (basisEraseSign_insert_of_notMem his_e).symm
      simp only [his, his_e, ↓reduceIte, not_true_eq_false, not_false_eq_true, add_zero,
        Finset.insert_erase his, hsign]
      rw [← mul_assoc, basisEraseSign_cast_sq, one_mul]
    · have his_i : i ∈ insert i s := Finset.mem_insert_self i s
      simp only [his, his_i, ↓reduceIte, not_false_eq_true, zero_add, Finset.erase_insert his,
        basisEraseSign_insert_of_notMem his]
      rw [← mul_assoc, basisEraseSign_cast_sq, one_mul]
  · rw [ite_eq_right_iff.mpr fun h ↦ (hij h).elim, PiLp.zero_apply]
    by_cases his : i ∈ s <;> by_cases hjs : j ∈ s
    · have hji_e : j ∈ s.erase i := Finset.mem_erase.mpr ⟨Ne.symm hij, hjs⟩
      simp [his, hjs, hji_e]
    · have hj_e : j ∉ s.erase i := fun h ↦ hjs (Finset.erase_subset i s h)
      have hi_ins : i ∈ insert j s := Finset.mem_insert_of_mem his
      have hins_e : insert j (s.erase i) = (insert j s).erase i := by
        ext k; simp only [Finset.mem_insert, Finset.mem_erase]
        exact ⟨by rintro (rfl | ⟨h1, h2⟩); exacts [⟨Ne.symm hij, Or.inl rfl⟩, ⟨h1, Or.inr h2⟩],
          by rintro ⟨h1, rfl | h2⟩; exacts [Or.inl rfl, Or.inr ⟨h1, h2⟩]⟩
      simp only [his, hjs, hj_e, hi_ins, hins_e, ↓reduceIte, not_false_eq_true]
      rcases lt_or_gt_of_ne hij with hlt | hgt
      · rw [basisEraseSign_erase_of_lt his hlt, basisEraseSign_insert_of_gt hlt]; ring
      · rw [basisEraseSign_erase_of_gt hgt, basisEraseSign_insert_of_lt hjs hgt]; ring
    · simp [his, hjs]
    · have hi_ins : i ∉ insert j s := fun h ↦
        (Finset.mem_insert.mp h).elim (fun h1 ↦ hij h1) (fun h1 ↦ his h1)
      simp [his, hjs, hi_ins]

/-- Principal symbol of `𝓓⁺ = d + δ` on `ℝⁿ`: `ξ ↦ (α ↦ ∑ i, ξ_i (W_i α + C_i α))`. -/
def diracPlusSymbol (n : ℕ) :
    EuclideanSpace ℝ (Fin n) →L[ℝ] (ExteriorFormFiber n →L[ℝ] ExteriorFormFiber n) :=
  ∑ i : Fin n, (EuclideanSpace.proj i : EuclideanSpace ℝ (Fin n) →L[ℝ] ℝ).smulRight
    (wedgeBasisCLM i + contractBasisCLM i)

/-- Definitional unfolding of `diracPlusSymbol`. -/
theorem diracPlusSymbol_def (n : ℕ) :
    diracPlusSymbol n = ∑ i : Fin n,
      (EuclideanSpace.proj i : EuclideanSpace ℝ (Fin n) →L[ℝ] ℝ).smulRight
        (wedgeBasisCLM i + contractBasisCLM i) := by rfl

@[simp, grind =] theorem diracPlusSymbol_apply (n : ℕ) (ξ : EuclideanSpace ℝ (Fin n))
    (α : ExteriorFormFiber n) :
    diracPlusSymbol n ξ α = ∑ i : Fin n, ξ i • (wedgeBasisCLM i α + contractBasisCLM i α) := by
  simp [diracPlusSymbol]

/-- Principal symbol of `𝓓⁻ = d - δ` on `ℝⁿ`: `ξ ↦ (α ↦ ∑ i, ξ_i (W_i α - C_i α))`. -/
def diracMinusSymbol (n : ℕ) :
    EuclideanSpace ℝ (Fin n) →L[ℝ] (ExteriorFormFiber n →L[ℝ] ExteriorFormFiber n) :=
  ∑ i : Fin n, (EuclideanSpace.proj i : EuclideanSpace ℝ (Fin n) →L[ℝ] ℝ).smulRight
    (wedgeBasisCLM i - contractBasisCLM i)

/-- Definitional unfolding of `diracMinusSymbol`. -/
theorem diracMinusSymbol_def (n : ℕ) :
    diracMinusSymbol n = ∑ i : Fin n,
      (EuclideanSpace.proj i : EuclideanSpace ℝ (Fin n) →L[ℝ] ℝ).smulRight
        (wedgeBasisCLM i - contractBasisCLM i) := by rfl

@[simp, grind =] theorem diracMinusSymbol_apply (n : ℕ) (ξ : EuclideanSpace ℝ (Fin n))
    (α : ExteriorFormFiber n) :
    diracMinusSymbol n ξ α = ∑ i : Fin n, ξ i • (wedgeBasisCLM i α - contractBasisCLM i α) := by
  simp [diracMinusSymbol]

private lemma diracPlusBasis_inner (i : Fin n) (α β : ExteriorFormFiber n) :
    ⟪wedgeBasisCLM i α + contractBasisCLM i α, β⟫_ℝ =
      ⟪α, wedgeBasisCLM i β + contractBasisCLM i β⟫_ℝ := by
  rw [inner_add_left, inner_add_right, inner_contractBasisCLM_eq_inner_wedgeBasisCLM, add_comm]
  congr 1
  rw [real_inner_comm, ← inner_contractBasisCLM_eq_inner_wedgeBasisCLM, real_inner_comm]

private lemma diracMinusBasis_inner (i : Fin n) (α β : ExteriorFormFiber n) :
    ⟪wedgeBasisCLM i α - contractBasisCLM i α, β⟫_ℝ =
      -⟪α, wedgeBasisCLM i β - contractBasisCLM i β⟫_ℝ := by
  rw [inner_sub_left, inner_sub_right, inner_contractBasisCLM_eq_inner_wedgeBasisCLM]
  have h1 : ⟪wedgeBasisCLM i α, β⟫_ℝ = ⟪α, contractBasisCLM i β⟫_ℝ := by
    rw [real_inner_comm, ← inner_contractBasisCLM_eq_inner_wedgeBasisCLM, real_inner_comm]
  rw [h1]; ring

private lemma diracPlusBasis_anticomm (i j : Fin n) (α : ExteriorFormFiber n) :
    (wedgeBasisCLM i + contractBasisCLM i) ((wedgeBasisCLM j + contractBasisCLM j) α) +
      (wedgeBasisCLM j + contractBasisCLM j) ((wedgeBasisCLM i + contractBasisCLM i) α) =
      if i = j then (2 : ℝ) • α else 0 := by
  simp only [add_apply, map_add]
  have hw := wedgeBasisCLM_anticomm i j α
  have hc := contractBasisCLM_anticomm i j α
  have hwc1 := wedgeBasisCLM_contractBasisCLM_add i j α
  have hwc2 := wedgeBasisCLM_contractBasisCLM_add j i α
  by_cases hij : i = j
  · subst hij
    rw [ite_eq_left_iff.mpr fun h ↦ (h rfl).elim] at hwc1 ⊢
    calc _ = (wedgeBasisCLM i (wedgeBasisCLM i α) + wedgeBasisCLM i (wedgeBasisCLM i α)) +
          (contractBasisCLM i (contractBasisCLM i α) +
            contractBasisCLM i (contractBasisCLM i α)) +
          ((wedgeBasisCLM i (contractBasisCLM i α) +
            contractBasisCLM i (wedgeBasisCLM i α)) +
            (wedgeBasisCLM i (contractBasisCLM i α) +
              contractBasisCLM i (wedgeBasisCLM i α))) := by abel
      _ = (2 : ℝ) • α := by rw [hw, hc, hwc1, zero_add, zero_add, two_smul]
  · rw [ite_eq_right_iff.mpr fun h ↦ (hij h).elim] at hwc1 ⊢
    rw [ite_eq_right_iff.mpr fun h ↦ (hij h.symm).elim] at hwc2
    calc _ = (wedgeBasisCLM i (wedgeBasisCLM j α) + wedgeBasisCLM j (wedgeBasisCLM i α)) +
          (contractBasisCLM i (contractBasisCLM j α) +
            contractBasisCLM j (contractBasisCLM i α)) +
          ((wedgeBasisCLM i (contractBasisCLM j α) +
            contractBasisCLM j (wedgeBasisCLM i α)) +
            (wedgeBasisCLM j (contractBasisCLM i α) +
              contractBasisCLM i (wedgeBasisCLM j α))) := by abel
      _ = 0 := by rw [hw, hc, hwc1, hwc2]; simp

private lemma diracMinusBasis_anticomm (i j : Fin n) (α : ExteriorFormFiber n) :
    (wedgeBasisCLM i - contractBasisCLM i) ((wedgeBasisCLM j - contractBasisCLM j) α) +
      (wedgeBasisCLM j - contractBasisCLM j) ((wedgeBasisCLM i - contractBasisCLM i) α) =
      if i = j then -((2 : ℝ) • α) else 0 := by
  simp only [sub_apply, map_sub]
  have hw := wedgeBasisCLM_anticomm i j α
  have hc := contractBasisCLM_anticomm i j α
  have hwc1 := wedgeBasisCLM_contractBasisCLM_add i j α
  have hwc2 := wedgeBasisCLM_contractBasisCLM_add j i α
  by_cases hij : i = j
  · subst hij
    rw [ite_eq_left_iff.mpr fun h ↦ (h rfl).elim] at hwc1 ⊢
    calc _ = (wedgeBasisCLM i (wedgeBasisCLM i α) + wedgeBasisCLM i (wedgeBasisCLM i α)) +
          (contractBasisCLM i (contractBasisCLM i α) +
            contractBasisCLM i (contractBasisCLM i α)) -
          ((wedgeBasisCLM i (contractBasisCLM i α) +
            contractBasisCLM i (wedgeBasisCLM i α)) +
            (wedgeBasisCLM i (contractBasisCLM i α) +
              contractBasisCLM i (wedgeBasisCLM i α))) := by abel
      _ = -((2 : ℝ) • α) := by rw [hw, hc, hwc1, zero_add, zero_sub, two_smul]
  · rw [ite_eq_right_iff.mpr fun h ↦ (hij h).elim] at hwc1 ⊢
    rw [ite_eq_right_iff.mpr fun h ↦ (hij h.symm).elim] at hwc2
    calc _ = (wedgeBasisCLM i (wedgeBasisCLM j α) + wedgeBasisCLM j (wedgeBasisCLM i α)) +
          (contractBasisCLM i (contractBasisCLM j α) +
            contractBasisCLM j (contractBasisCLM i α)) -
          ((wedgeBasisCLM i (contractBasisCLM j α) +
            contractBasisCLM j (wedgeBasisCLM i α)) +
            (wedgeBasisCLM j (contractBasisCLM i α) +
              contractBasisCLM i (wedgeBasisCLM j α))) := by abel
      _ = 0 := by rw [hw, hc, hwc1, hwc2]; simp

private lemma inner_diracPlusSymbol_self (ξ : EuclideanSpace ℝ (Fin n))
    (α : ExteriorFormFiber n) :
    ⟪diracPlusSymbol n ξ α, diracPlusSymbol n ξ α⟫_ℝ = ⟪ξ, ξ⟫_ℝ * ⟪α, α⟫_ℝ := by
  refine mul_left_cancel₀ (two_ne_zero : (2 : ℝ) ≠ 0) ?_
  have hterm (i j : Fin n) :
      ⟪wedgeBasisCLM i α + contractBasisCLM i α,
        wedgeBasisCLM j α + contractBasisCLM j α⟫_ℝ =
      ⟪(wedgeBasisCLM i + contractBasisCLM i)
        ((wedgeBasisCLM j + contractBasisCLM j) α), α⟫_ℝ := by
    rw [diracPlusBasis_inner, real_inner_comm]; rfl
  rw [diracPlusSymbol_apply, sum_inner]
  simp_rw [inner_sum, real_inner_smul_left, real_inner_smul_right, hterm]
  have hdiag (i j : Fin n) :
      ⟪if i = j then (2 : ℝ) • α else 0, α⟫_ℝ = if i = j then 2 * ⟪α, α⟫_ℝ else 0 := by
    split_ifs <;> simp [real_inner_smul_left]
  calc 2 * ∑ i : Fin n, ∑ j : Fin n, ξ i * (ξ j *
        ⟪(wedgeBasisCLM i + contractBasisCLM i) ((wedgeBasisCLM j + contractBasisCLM j) α),
          α⟫_ℝ)
      = ∑ i : Fin n, ∑ j : Fin n, (ξ i * ξ j) *
        (⟪(wedgeBasisCLM i + contractBasisCLM i) ((wedgeBasisCLM j + contractBasisCLM j) α),
          α⟫_ℝ +
         ⟪(wedgeBasisCLM j + contractBasisCLM j) ((wedgeBasisCLM i + contractBasisCLM i) α),
          α⟫_ℝ) := by
        have hswap : (∑ i : Fin n, ∑ j : Fin n, ξ i * (ξ j *
            ⟪(wedgeBasisCLM i + contractBasisCLM i) ((wedgeBasisCLM j + contractBasisCLM j) α),
              α⟫_ℝ)) = ∑ i : Fin n, ∑ j : Fin n, (ξ i * ξ j) *
            ⟪(wedgeBasisCLM j + contractBasisCLM j) ((wedgeBasisCLM i + contractBasisCLM i) α),
              α⟫_ℝ := by
          rw [Finset.sum_comm]; refine Finset.sum_congr rfl fun i _ ↦
            Finset.sum_congr rfl fun j _ ↦ by ring
        rw [two_mul]; conv_lhs => arg 2; rw [hswap]
        simp_rw [← Finset.sum_add_distrib]; refine Finset.sum_congr rfl fun i _ ↦
          Finset.sum_congr rfl fun j _ ↦ by ring
    _ = ∑ i : Fin n, ∑ j : Fin n, (ξ i * ξ j) *
          ⟪if i = j then (2 : ℝ) • α else 0, α⟫_ℝ := by
        refine Finset.sum_congr rfl fun i _ ↦ Finset.sum_congr rfl fun j _ ↦ ?_
        rw [← inner_add_left, diracPlusBasis_anticomm]
    _ = 2 * (⟪ξ, ξ⟫_ℝ * ⟪α, α⟫_ℝ) := by
        simp_rw [hdiag, mul_ite, mul_zero, Finset.sum_ite_eq, Finset.mem_univ]
        simp only [↓reduceIte, ← Finset.sum_mul]
        simp_rw [PiLp.inner_apply, RCLike.inner_apply, conj_trivial]; ring

private lemma inner_diracMinusSymbol_self (ξ : EuclideanSpace ℝ (Fin n))
    (α : ExteriorFormFiber n) :
    ⟪diracMinusSymbol n ξ α, diracMinusSymbol n ξ α⟫_ℝ = ⟪ξ, ξ⟫_ℝ * ⟪α, α⟫_ℝ := by
  refine mul_left_cancel₀ (two_ne_zero : (2 : ℝ) ≠ 0) ?_
  have hterm (i j : Fin n) :
      ⟪wedgeBasisCLM i α - contractBasisCLM i α,
        wedgeBasisCLM j α - contractBasisCLM j α⟫_ℝ =
      -⟪(wedgeBasisCLM i - contractBasisCLM i)
        ((wedgeBasisCLM j - contractBasisCLM j) α), α⟫_ℝ := by
    rw [diracMinusBasis_inner, real_inner_comm]; rfl
  rw [diracMinusSymbol_apply, sum_inner]
  simp_rw [inner_sum, real_inner_smul_left, real_inner_smul_right, hterm]
  have hdiag (i j : Fin n) :
      ⟪if i = j then -((2 : ℝ) • α) else 0, α⟫_ℝ = if i = j then -(2 * ⟪α, α⟫_ℝ) else 0 := by
    split_ifs <;> simp [real_inner_smul_left]
  calc 2 * ∑ i : Fin n, ∑ j : Fin n, ξ i * (ξ j *
        -⟪(wedgeBasisCLM i - contractBasisCLM i) ((wedgeBasisCLM j - contractBasisCLM j) α),
          α⟫_ℝ)
      = ∑ i : Fin n, ∑ j : Fin n, -(ξ i * ξ j) *
        (⟪(wedgeBasisCLM i - contractBasisCLM i) ((wedgeBasisCLM j - contractBasisCLM j) α),
          α⟫_ℝ +
         ⟪(wedgeBasisCLM j - contractBasisCLM j) ((wedgeBasisCLM i - contractBasisCLM i) α),
          α⟫_ℝ) := by
        have hswap : (∑ i : Fin n, ∑ j : Fin n, ξ i * (ξ j *
            -⟪(wedgeBasisCLM i - contractBasisCLM i) ((wedgeBasisCLM j - contractBasisCLM j) α),
              α⟫_ℝ)) = ∑ i : Fin n, ∑ j : Fin n, -(ξ i * ξ j) *
            ⟪(wedgeBasisCLM j - contractBasisCLM j) ((wedgeBasisCLM i - contractBasisCLM i) α),
              α⟫_ℝ := by
          rw [Finset.sum_comm]; refine Finset.sum_congr rfl fun i _ ↦
            Finset.sum_congr rfl fun j _ ↦ by ring
        rw [two_mul]; conv_lhs => arg 2; rw [hswap]
        simp_rw [← Finset.sum_add_distrib]; refine Finset.sum_congr rfl fun i _ ↦
          Finset.sum_congr rfl fun j _ ↦ by ring
    _ = ∑ i : Fin n, ∑ j : Fin n, -(ξ i * ξ j) *
          ⟪if i = j then -((2 : ℝ) • α) else 0, α⟫_ℝ := by
        refine Finset.sum_congr rfl fun i _ ↦ Finset.sum_congr rfl fun j _ ↦ ?_
        rw [← inner_add_left, diracMinusBasis_anticomm]
    _ = 2 * (⟪ξ, ξ⟫_ℝ * ⟪α, α⟫_ℝ) := by
        simp_rw [hdiag, mul_ite, mul_zero, Finset.sum_ite_eq, Finset.mem_univ]
        simp only [↓reduceIte, neg_mul, mul_neg, neg_neg, ← Finset.sum_mul]
        simp_rw [PiLp.inner_apply, RCLike.inner_apply, conj_trivial]; ring

/-- **Principal symbol isometry for `𝓓⁺`**: `‖diracPlusSymbol n ξ α‖ = ‖ξ‖ * ‖α‖`. -/
theorem norm_diracPlusSymbol (ξ : EuclideanSpace ℝ (Fin n)) (α : ExteriorFormFiber n) :
    ‖diracPlusSymbol n ξ α‖ = ‖ξ‖ * ‖α‖ := by
  refine le_antisymm ?_ ?_ <;> refine le_of_sq_le_sq ?_ (by positivity) <;>
    rw [mul_pow, ← real_inner_self_eq_norm_sq, ← real_inner_self_eq_norm_sq,
      ← real_inner_self_eq_norm_sq, inner_diracPlusSymbol_self]

/-- **Principal symbol isometry for `𝓓⁻`**: `‖diracMinusSymbol n ξ α‖ = ‖ξ‖ * ‖α‖`. -/
theorem norm_diracMinusSymbol (ξ : EuclideanSpace ℝ (Fin n)) (α : ExteriorFormFiber n) :
    ‖diracMinusSymbol n ξ α‖ = ‖ξ‖ * ‖α‖ := by
  refine le_antisymm ?_ ?_ <;> refine le_of_sq_le_sq ?_ (by positivity) <;>
    rw [mul_pow, ← real_inner_self_eq_norm_sq, ← real_inner_self_eq_norm_sq,
      ← real_inner_self_eq_norm_sq, inner_diracMinusSymbol_self]

end CliffordAndSymbols

/-! ### Section 2: Hodge--Laplacian Identity and Global `L²(ℝⁿ)` Energy Identity -/

section HodgeLaplacianAndEnergy

variable {n : ℕ} {Ω : Opens (EuclideanSpace ℝ (Fin n))}

private lemma tendsto_finset_sum' {ι α M : Type*} [AddCommMonoid M] [TopologicalSpace M]
    [ContinuousAdd M] {l : Filter α} (s : Finset ι) {f : ι → α → M} {a : ι → M}
    (h : ∀ i ∈ s, Filter.Tendsto (f i) l (𝓝 (a i))) :
    Filter.Tendsto (fun x ↦ ∑ i ∈ s, f i x) l (𝓝 (∑ i ∈ s, a i)) := by
  classical
  induction s using Finset.induction_on with
  | empty => simp [tendsto_const_nhds]
  | @insert i s hi ih =>
    simp only [Finset.sum_insert hi]
    exact (h i (Finset.mem_insert_self i s)).add (ih fun j hj ↦ h j (Finset.mem_insert_of_mem hj))

private lemma testFunction_sum_apply {E F : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [NormedAddCommGroup F] [NormedSpace ℝ F] {Ω' : Opens E} {ι : Type*} (s : Finset ι)
    (f : ι → 𝓓(Ω', F)) (x : E) : (∑ i ∈ s, f i) x = ∑ i ∈ s, f i x := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | @insert a s ha ih => simp [Finset.sum_insert ha, ih]

private lemma lineDeriv_lineDeriv_comm_of_contDiff
    {f : EuclideanSpace ℝ (Fin n) → ExteriorFormFiber n} (hf : ContDiff ℝ (⊤ : ℕ∞) f)
    (v w x : EuclideanSpace ℝ (Fin n)) :
    lineDeriv ℝ (fun y ↦ lineDeriv ℝ f y w) x v =
      lineDeriv ℝ (fun y ↦ lineDeriv ℝ f y v) x w := by
  have h1 : ∀ u y, lineDeriv ℝ f y u = fderiv ℝ f y u := fun u y ↦
    (hf.contDiffAt.differentiableAt (by simp)).lineDeriv_eq_fderiv
  simp_rw [h1]
  have hdf2 : DifferentiableAt ℝ (fderiv ℝ f) x :=
    (hf.fderiv_right (m := 1) (by simp)).contDiffAt.differentiableAt (by simp)
  have hfd (u) :
      HasFDerivAt (fun y ↦ fderiv ℝ f y u) ((fderiv ℝ (fderiv ℝ f) x).flip u) x := by
    simpa using hdf2.hasFDerivAt.clm_apply (hasFDerivAt_const u x)
  rw [(hfd w).differentiableAt.lineDeriv_eq_fderiv,
    (hfd v).differentiableAt.lineDeriv_eq_fderiv,
    (hfd w).fderiv, (hfd v).fderiv, ContinuousLinearMap.flip_apply,
    ContinuousLinearMap.flip_apply]
  exact (hf.contDiffAt.isSymmSndFDerivAt (by simp)).eq v w

private lemma smoothHodgeDiracPlus_eq_sum (φ : 𝓓(Ω, ExteriorFormFiber n)) :
    smoothHodgeDiracPlus φ = ∑ i : Fin n,
      (TestFunction.postcompCLM (n := ⊤) (wedgeBasisCLM i + contractBasisCLM i)).comp
        (TestFunction.lineDerivCLM (n := ⊤) (k := ⊤) ℝ
          (EuclideanSpace.single i (1 : ℝ))) φ := by
  ext x s
  rw [smoothHodgeDiracPlus_apply, FunLike.coe_add, Pi.add_apply, PiLp.add_apply,
    smoothExteriorDeriv_apply, smoothCodifferential_apply, testFunction_sum_apply,
    WithLp.ofLp_sum, Finset.sum_apply]
  simp only [ContinuousLinearMap.comp_apply, TestFunction.postcompCLM_apply,
    Function.comp_apply, TestFunction.lineDerivCLM_apply_of_le le_top, add_apply,
    PiLp.add_apply, wedgeBasisCLM_apply, contractBasisCLM_apply]
  rw [Finset.sum_add_distrib]
  have hdiff : DifferentiableAt ℝ (φ : EuclideanSpace ℝ (Fin n) → ExteriorFormFiber n) x :=
    φ.contDiff.contDiffAt.differentiableAt (by simp)
  have hld (i : Fin n) (t : Finset (Fin n)) : lineDeriv ℝ
      (φ : EuclideanSpace ℝ (Fin n) → ExteriorFormFiber n) x
        (EuclideanSpace.single i (1 : ℝ)) t =
      lineDeriv ℝ (fun y ↦ φ y t) x (EuclideanSpace.single i (1 : ℝ)) := by
    rw [(hdiff.hasFDerivAt.hasLineDerivAt _).lineDeriv]
    exact (((PiLp.proj 2 (fun _ : Finset (Fin n) ↦ ℝ) t : ExteriorFormFiber n →L[ℝ]
      ℝ).hasFDerivAt.comp x hdiff.hasFDerivAt).hasLineDerivAt _).lineDeriv.symm
  congr 1
  · rw [← Finset.sum_filter]
    refine Finset.sum_congr (by ext i; simp only [Finset.mem_filter, Finset.mem_univ, true_and])
      fun i _ ↦ ?_
    rw [hld i (s.erase i)]
  · rw [Finset.sum_filter]; refine Finset.sum_congr rfl fun i _ ↦ ?_
    split_ifs <;> first | rfl | rw [hld]

/-- **Componentwise Hodge--Laplacian identity for `(𝓓⁺)²`**:
`𝓓⁺ (𝓓⁺ φ) x s = Δ (fun y ↦ φ y s) x`. -/
theorem smoothHodgeDiracPlus_sq_apply (φ : 𝓓(Ω, ExteriorFormFiber n))
    (x : EuclideanSpace ℝ (Fin n)) (s : Finset (Fin n)) :
    smoothHodgeDiracPlus (smoothHodgeDiracPlus φ) x s = Δ (fun y ↦ φ y s) x := by
  let A (i : Fin n) : ExteriorFormFiber n →L[ℝ] ExteriorFormFiber n :=
    wedgeBasisCLM i + contractBasisCLM i
  let D (j : Fin n) := TestFunction.lineDerivCLM (n := ⊤) (k := ⊤) ℝ
    (EuclideanSpace.single j (1 : ℝ)) φ
  have hD (j : Fin n) : (D j : EuclideanSpace ℝ (Fin n) → ExteriorFormFiber n) =
      fun y ↦ lineDeriv ℝ (φ : EuclideanSpace ℝ (Fin n) → ExteriorFormFiber n) y
        (EuclideanSpace.single j 1) :=
    TestFunction.coe_lineDerivCLM φ le_top _
  have hg (j : Fin n) : HasFDerivAt (fun y ↦ A j (D j y)) ((A j).comp
      (fderiv ℝ (D j : EuclideanSpace ℝ (Fin n) → ExteriorFormFiber n) x)) x :=
    (A j).hasFDerivAt.comp x ((D j).contDiff.contDiffAt.differentiableAt (by simp)).hasFDerivAt
  let S : ExteriorFormFiber n := ∑ i : Fin n, ∑ j : Fin n, A i (A j (lineDeriv ℝ
    (D j : EuclideanSpace ℝ (Fin n) → ExteriorFormFiber n) x (EuclideanSpace.single i 1)))
  have hval : smoothHodgeDiracPlus (smoothHodgeDiracPlus φ) x = S := by
    rw [smoothHodgeDiracPlus_eq_sum (smoothHodgeDiracPlus φ), testFunction_sum_apply]
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    simp only [ContinuousLinearMap.comp_apply, TestFunction.postcompCLM_apply,
      Function.comp_apply, TestFunction.lineDerivCLM_apply_of_le le_top]
    have hinner : ((smoothHodgeDiracPlus φ : 𝓓(Ω, ExteriorFormFiber n)) :
        EuclideanSpace ℝ (Fin n) → ExteriorFormFiber n) =
        ∑ j : Fin n, fun y ↦ A j (D j y) := by
      ext y; rw [smoothHodgeDiracPlus_eq_sum φ, testFunction_sum_apply]; simp [A, D]
    rw [hinner, ((HasFDerivAt.sum fun j _ ↦ hg j).hasLineDerivAt _).lineDeriv]
    simp only [sum_apply, ContinuousLinearMap.comp_apply, map_sum]
    refine Finset.sum_congr rfl fun j _ ↦ ?_
    rw [← ((D j).contDiff.contDiffAt.differentiableAt (by simp)).lineDeriv_eq_fderiv]
  have hS2 : (2 : ℝ) • S = (2 : ℝ) • ∑ i : Fin n, lineDeriv ℝ
      (D i : EuclideanSpace ℝ (Fin n) → ExteriorFormFiber n) x (EuclideanSpace.single i 1) := by
    have hswap : S = ∑ i : Fin n, ∑ j : Fin n, A j (A i (lineDeriv ℝ
        (D j : EuclideanSpace ℝ (Fin n) → ExteriorFormFiber n) x
          (EuclideanSpace.single i 1))) := by
      dsimp only [S]; rw [Finset.sum_comm]
      refine Finset.sum_congr rfl fun i _ ↦ Finset.sum_congr rfl fun j _ ↦ ?_
      simp_rw [hD, lineDeriv_lineDeriv_comm_of_contDiff φ.contDiff]
    rw [two_smul]; conv_lhs => arg 2; rw [hswap]
    dsimp only [S, A]; simp_rw [← Finset.sum_add_distrib, diracPlusBasis_anticomm]
    simp only [Finset.sum_ite_eq, Finset.mem_univ, ↓reduceIte, Finset.smul_sum]
  have hS : S = ∑ i : Fin n, lineDeriv ℝ
      (D i : EuclideanSpace ℝ (Fin n) → ExteriorFormFiber n) x (EuclideanSpace.single i 1) :=
    smul_right_injective _ (two_ne_zero : (2 : ℝ) ≠ 0) hS2
  rw [hval, hS, WithLp.ofLp_sum, Finset.sum_apply]
  let π := (PiLp.proj 2 (fun _ : Finset (Fin n) ↦ ℝ) s : ExteriorFormFiber n →L[ℝ] ℝ)
  have hdiff : DifferentiableAt ℝ (fderiv ℝ (fun y ↦ π (φ y))) x :=
    ((π.contDiff.comp φ.contDiff).fderiv_right (m := 1) (by simp)).contDiffAt.differentiableAt
      (by simp)
  have hΔ : Δ (fun y ↦ φ y s) x = ∑ i : Fin n, fderiv ℝ (fun y ↦
      fderiv ℝ (fun z ↦ π (φ z)) y (EuclideanSpace.single i 1)) x (EuclideanSpace.single i 1) := by
    simpa [π, EuclideanSpace.basisFun_apply] using
      TauCeti.laplacian_eq_sum_fderiv_fderiv_apply (EuclideanSpace.basisFun (Fin n) ℝ) hdiff
  rw [hΔ]; refine Finset.sum_congr rfl fun i _ ↦ ?_
  have hD_diff : DifferentiableAt ℝ (D i : EuclideanSpace ℝ (Fin n) → ExteriorFormFiber n) x :=
    (D i).contDiff.contDiffAt.differentiableAt (by simp)
  rw [(hD_diff.hasFDerivAt.hasLineDerivAt _).lineDeriv]
  have h1 : (fun y ↦ fderiv ℝ (fun z ↦ π (φ z)) y (EuclideanSpace.single i 1)) =
      fun y ↦ π (D i y) := by
    ext y; rw [hD]; dsimp only
    have hy : DifferentiableAt ℝ (φ : EuclideanSpace ℝ (Fin n) → ExteriorFormFiber n) y :=
      φ.contDiff.contDiffAt.differentiableAt (by simp)
    have hcompφ : (fun z ↦ π (φ z)) = ⇑π ∘ ⇑φ := rfl
    rw [(hy.hasFDerivAt.hasLineDerivAt _).lineDeriv, hcompφ,
      (π.hasFDerivAt.comp y hy.hasFDerivAt).fderiv]; rfl
  have hcompD : (fun y ↦ π (D i y)) = ⇑π ∘ ⇑(D i) := rfl
  rw [h1, hcompD, (π.hasFDerivAt.comp x hD_diff.hasFDerivAt).fderiv]; rfl

/-- **Componentwise Hodge--Laplacian identity for `-(𝓓⁻)²`**:
`-(𝓓⁻ (𝓓⁻ φ)) x s = Δ (fun y ↦ φ y s) x`. -/
theorem neg_smoothHodgeDiracMinus_sq_apply (φ : 𝓓(Ω, ExteriorFormFiber n))
    (x : EuclideanSpace ℝ (Fin n)) (s : Finset (Fin n)) :
    -(smoothHodgeDiracMinus (smoothHodgeDiracMinus φ)) x s = Δ (fun y ↦ φ y s) x := by
  have heq : -smoothHodgeDiracMinus (smoothHodgeDiracMinus φ) =
      smoothHodgeDiracPlus (smoothHodgeDiracPlus φ) :=
    (neg_smoothHodgeDiracMinus_smoothHodgeDiracMinus φ).trans
      (smoothHodgeDiracPlus_smoothHodgeDiracPlus φ).symm
  have heq_x := congrArg (fun f : 𝓓(Ω, ExteriorFormFiber n) ↦ f x s) heq
  rw [FunLike.coe_neg, Pi.neg_apply, PiLp.neg_apply] at heq_x
  exact heq_x.trans (smoothHodgeDiracPlus_sq_apply φ x s)

private def piLpSingleFormL_aux {n : ℕ} (s : Finset (Fin n)) :
    ℝ →L[ℝ] ExteriorFormFiber n :=
  LinearMap.mkContinuous
    { toFun := fun r ↦ WithLp.toLp 2 (fun t : Finset (Fin n) ↦ if t = s then r else 0)
      map_add' := fun a b ↦ PiLp.ext fun t ↦ by
        simp only [PiLp.add_apply]; split_ifs <;> simp
      map_smul' := fun c a ↦ PiLp.ext fun t ↦ by
        simp only [PiLp.smul_apply, smul_eq_mul, RingHom.id_apply]; split_ifs <;> simp }
    1 fun r ↦ by
      rw [one_mul]; refine le_of_sq_le_sq ?_ (norm_nonneg r)
      rw [PiLp.norm_sq_eq_of_L2]
      simp [Real.norm_eq_abs, sq_abs]

private lemma piLpSingleFormL_apply {n : ℕ} (s t : Finset (Fin n)) (r : ℝ) :
    piLpSingleFormL_aux s r t = if t = s then r else 0 := by
  rw [piLpSingleFormL_aux, LinearMap.mkContinuous_apply]; rfl

private def coordTestFunction (φ : 𝓓(Ω, ExteriorFormFiber n)) (s : Finset (Fin n)) :
    𝓓(Ω, ℝ) :=
  TestFunction.postcompCLM (n := ⊤)
    (PiLp.proj 2 (fun _ : Finset (Fin n) ↦ ℝ) s : ExteriorFormFiber n →L[ℝ] ℝ) φ

private lemma coordTestFunction_apply (φ : 𝓓(Ω, ExteriorFormFiber n)) (s : Finset (Fin n))
    (x : EuclideanSpace ℝ (Fin n)) : coordTestFunction φ s x = φ x s := by
  simp [coordTestFunction, TestFunction.postcompCLM_apply]

private def assembleTestForm {Ω' : Opens (EuclideanSpace ℝ (Fin n))}
    (ψ : Finset (Fin n) → 𝓓(Ω', ℝ)) : 𝓓(Ω', ExteriorFormFiber n) :=
  ∑ s : Finset (Fin n), TestFunction.postcompCLM (n := ⊤) (piLpSingleFormL_aux s) (ψ s)

private lemma assembleTestForm_apply {Ω' : Opens (EuclideanSpace ℝ (Fin n))}
    (ψ : Finset (Fin n) → 𝓓(Ω', ℝ)) (x : EuclideanSpace ℝ (Fin n)) (s : Finset (Fin n)) :
    assembleTestForm ψ x s = ψ s x := by
  rw [assembleTestForm, testFunction_sum_apply, WithLp.ofLp_sum, Finset.sum_apply]
  simp only [TestFunction.postcompCLM_apply, Function.comp_apply, piLpSingleFormL_apply]
  rw [Finset.sum_eq_single s (fun t _ hts ↦ by simp [hts.symm]) (by simp), ite_eq_left_iff]
  exact fun h ↦ (h rfl).elim

private def ofTestForm {Ω' : Opens (EuclideanSpace ℝ (Fin n))}
    (φ : 𝓓(Ω', ExteriorFormFiber n)) : ExteriorFormH1 Ω' :=
  WithLp.toLp 2 (fun s ↦ TauCeti.W1p.ofTestFunctionₗ volume Ω' 2 (coordTestFunction φ s))

private lemma ofTestForm_apply {Ω' : Opens (EuclideanSpace ℝ (Fin n))}
    (φ : 𝓓(Ω', ExteriorFormFiber n)) (s : Finset (Fin n)) :
    ofTestForm φ s = TauCeti.W1p.ofTestFunctionₗ volume Ω' 2 (coordTestFunction φ s) := rfl

private lemma exteriorFormH1ToFun_ofTestForm_ae {Ω' : Opens (EuclideanSpace ℝ (Fin n))}
    (φ : 𝓓(Ω', ExteriorFormFiber n)) :
    ∀ᵐ x ∂volume.restrict (Ω' : Set (EuclideanSpace ℝ (Fin n))),
      exteriorFormH1ToFun (ofTestForm φ) x = φ x := by
  have h1 (s : Finset (Fin n)) :=
    TauCeti.W1p.value_ofTestFunctionₗ_ae (mu := volume) (Omega := Ω') (p := 2)
      (coordTestFunction φ s)
  filter_upwards [Filter.eventually_all.mpr h1] with x hx
  ext s; rw [exteriorFormH1ToFun_apply, ofTestForm_apply, hx s, coordTestFunction_apply]

private lemma hodgeDirac_ofTestForm_ae {Ω' : Opens (EuclideanSpace ℝ (Fin n))}
    (φ : 𝓓(Ω', ExteriorFormFiber n)) :
    ∀ᵐ x ∂volume.restrict (Ω' : Set (EuclideanSpace ℝ (Fin n))),
      exteriorFormL2ToFun (hodgeDiracPlusL (ofTestForm φ)) x = smoothHodgeDiracPlus φ x ∧
      exteriorFormL2ToFun (hodgeDiracMinusL (ofTestForm φ)) x = smoothHodgeDiracMinus φ x := by
  have hpd (i : Fin n) (s : Finset (Fin n)) :
      (TauCeti.PDE.w1pPartialDerivL (Ω := Ω') i
          (TauCeti.W1p.ofTestFunctionₗ volume Ω' 2 (coordTestFunction φ s)) :
        EuclideanSpace ℝ (Fin n) → ℝ) =ᵐ[volume.restrict ↑Ω']
        fun x ↦ lineDeriv ℝ (fun y ↦ φ y s) x (EuclideanSpace.single i (1 : ℝ)) := by
    filter_upwards [TauCeti.PDE.w1pPartialDerivL_apply_ae (Ω := Ω') i
        (TauCeti.W1p.ofTestFunctionₗ volume Ω' 2 (coordTestFunction φ s)),
      (TauCeti.gradientTestFunctionLp_apply_ae (mu := volume) (Omega := Ω') 2
        (coordTestFunction φ s))] with x hx1 hx2
    rw [hx1, TauCeti.W1p.gradient_ofTestFunctionₗ, hx2, inner_gradient_left]
    have hdiff : DifferentiableAt ℝ (coordTestFunction φ s : EuclideanSpace ℝ (Fin n) → ℝ) x :=
      (coordTestFunction φ s).contDiff.contDiffAt.differentiableAt (by simp)
    rw [← hdiff.lineDeriv_eq_fderiv]
    refine congrArg (fun f ↦ lineDeriv ℝ f x (EuclideanSpace.single i 1)) ?_
    ext y; exact coordTestFunction_apply φ s y
  have hd (t : Finset (Fin n)) :
      (exteriorDerivFormL (ofTestForm φ) t : EuclideanSpace ℝ (Fin n) → ℝ) =ᵐ[
        volume.restrict ↑Ω'] fun x ↦ smoothExteriorDeriv φ x t := by
    rw [exteriorDerivFormL_apply]
    filter_upwards [Lp.coeFn_fun_finsetSum t fun i ↦
        (TauCeti.ExteriorAlgebra.basisEraseSign i t : ℝ) •
          TauCeti.PDE.w1pPartialDerivL (Ω := Ω') i (ofTestForm φ (t.erase i)),
      Filter.eventually_all.mpr fun i ↦ Lp.coeFn_smul
        (TauCeti.ExteriorAlgebra.basisEraseSign i t : ℝ)
        (TauCeti.PDE.w1pPartialDerivL (Ω := Ω') i (ofTestForm φ (t.erase i))),
      Filter.eventually_all.mpr fun i ↦ hpd i (t.erase i)] with x hsum hsmul hline
    rw [hsum, smoothExteriorDeriv_apply]
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    rw [hsmul i, Pi.smul_apply, smul_eq_mul, ofTestForm_apply, hline i]
  have hdel (s : Finset (Fin n)) :
      (codifferentialFormL (ofTestForm φ) s : EuclideanSpace ℝ (Fin n) → ℝ) =ᵐ[
        volume.restrict ↑Ω'] fun x ↦ smoothCodifferential φ x s := by
    rw [codifferentialFormL_apply]
    filter_upwards [Lp.coeFn_fun_finsetSum (Finset.univ.filter (fun i : Fin n ↦ i ∉ s)) fun i ↦
        (TauCeti.ExteriorAlgebra.basisEraseSign i s : ℝ) •
          TauCeti.PDE.w1pPartialDerivL (Ω := Ω') i (ofTestForm φ (insert i s)),
      Filter.eventually_all.mpr fun i ↦ Lp.coeFn_smul
        (TauCeti.ExteriorAlgebra.basisEraseSign i s : ℝ)
        (TauCeti.PDE.w1pPartialDerivL (Ω := Ω') i (ofTestForm φ (insert i s))),
      Filter.eventually_all.mpr fun i ↦ hpd i (insert i s)] with x hsum hsmul hline
    rw [hsum, smoothCodifferential_apply]
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    rw [hsmul i, Pi.smul_apply, smul_eq_mul, ofTestForm_apply, hline i]
  have hcomp (s : Finset (Fin n)) :
      ∀ᵐ x ∂volume.restrict (Ω' : Set (EuclideanSpace ℝ (Fin n))),
        (hodgeDiracPlusL (ofTestForm φ) s : EuclideanSpace ℝ (Fin n) → ℝ) x =
          smoothHodgeDiracPlus φ x s ∧
        (hodgeDiracMinusL (ofTestForm φ) s : EuclideanSpace ℝ (Fin n) → ℝ) x =
          smoothHodgeDiracMinus φ x s := by
    filter_upwards [Lp.coeFn_add (exteriorDerivFormL (ofTestForm φ) s)
        (codifferentialFormL (ofTestForm φ) s),
      Lp.coeFn_sub (exteriorDerivFormL (ofTestForm φ) s)
        (codifferentialFormL (ofTestForm φ) s),
      hd s, hdel s] with x ha hs hdx hdelx
    rw [hodgeDiracPlusL_apply, PiLp.add_apply, ha, Pi.add_apply, hdx, hdelx,
      hodgeDiracMinusL_apply, PiLp.sub_apply, hs, Pi.sub_apply, hdx, hdelx,
      smoothHodgeDiracPlus_apply, smoothHodgeDiracMinus_apply,
      FunLike.coe_add, FunLike.coe_sub, Pi.add_apply, Pi.sub_apply]
    exact ⟨rfl, rfl⟩
  filter_upwards [Filter.eventually_all.mpr hcomp] with x hx
  exact ⟨PiLp.ext fun s ↦ by rw [exteriorFormL2ToFun_apply, (hx s).1],
    PiLp.ext fun s ↦ by rw [exteriorFormL2ToFun_apply, (hx s).2]⟩

private lemma norm_exteriorFormL2_sq (G : ExteriorFormL2 Ω) :
    ‖G‖ ^ 2 = ∫ x in (Ω : Set (EuclideanSpace ℝ (Fin n))), ‖exteriorFormL2ToFun G x‖ ^ 2 := by
  rw [PiLp.norm_sq_eq_of_L2]
  simp_rw [← Lp.integral_norm_sq_eq_norm_sq (G _)]
  rw [← integral_finsetSum _ fun s _ ↦ (Lp.memLp (G s)).norm.integrable_sq]
  refine integral_congr_ae (Filter.Eventually.of_forall fun x ↦ ?_)
  dsimp only; rw [PiLp.norm_sq_eq_of_L2]; simp_rw [exteriorFormL2ToFun_apply]

private lemma integral_smoothTestForm_laplacian_eq (φ : 𝓓((⊤ : Opens (EuclideanSpace ℝ (Fin n))),
    ExteriorFormFiber n)) (s : Finset (Fin n)) :
    -∫ x : EuclideanSpace ℝ (Fin n), φ x s * Δ (fun y ↦ φ y s) x =
      ‖TauCeti.W1p.gradient (ofTestForm φ s)‖ ^ 2 := by
  let ψ : 𝓓((⊤ : Opens (EuclideanSpace ℝ (Fin n))), ℝ) := coordTestFunction φ s
  have hψy (y : EuclideanSpace ℝ (Fin n)) : ψ y = φ y s := coordTestFunction_apply φ s y
  have hgreen :=
    (ψ.contDiff.of_le (by simp)).contDiffOn.integral_laplacian_smul_eq_integral_smul_laplacian
      (μ := volume) (Ω := ⊤) ψ
  have hibp := (TauCeti.W1p.hasWeakFDerivOn
    (ofTestForm φ s)).integral_laplacian_smul_eq_neg_integral_inner (μ := volume) (Ω := ⊤) ψ
  simp only [Opens.coe_top, smul_eq_mul] at hgreen hibp
  have h1 : ∫ x, φ x s * Δ (fun y ↦ φ y s) x =
      ∫ x, Δ (ψ : EuclideanSpace ℝ (Fin n) → ℝ) x *
        TauCeti.W1p.value (ofTestForm φ s) x := by
    simp_rw [← hψy]; rw [← hgreen]
    refine integral_congr_ae ?_
    filter_upwards [TauCeti.W1p.value_ofTestFunctionₗ_top_ae (mu := volume) (p := 2) ψ] with
      x hx
    rw [ofTestForm_apply, hx]
  have h2 : ∫ x, ⟪gradient (ψ : EuclideanSpace ℝ (Fin n) → ℝ) x,
        TauCeti.W1p.gradient (ofTestForm φ s) x⟫_ℝ =
      ‖TauCeti.W1p.gradient (ofTestForm φ s)‖ ^ 2 := by
    rw [← TauCeti.W1p.integral_norm_gradient_sq_eq_norm_gradient_sq]
    simp only [Opens.coe_top, Measure.restrict_univ]
    refine integral_congr_ae ?_
    filter_upwards [TauCeti.W1p.gradient_ofTestFunctionₗ_top_ae (mu := volume) (p := 2) ψ] with
      x hx
    rw [ofTestForm_apply, hx, real_inner_self_eq_norm_sq]
  rw [h1, hibp, h2, neg_neg]

private lemma norm_hodgeDiracPlusL_ofTestForm_sq
    (φ : 𝓓((⊤ : Opens (EuclideanSpace ℝ (Fin n))), ExteriorFormFiber n)) :
    ‖hodgeDiracPlusL (ofTestForm φ)‖ ^ 2 =
      ∑ s : Finset (Fin n), ‖TauCeti.W1p.gradient (ofTestForm φ s)‖ ^ 2 := by
  have hL2 : ‖hodgeDiracPlusL (ofTestForm φ)‖ ^ 2 =
      ∫ x in ((⊤ : Opens (EuclideanSpace ℝ (Fin n))) : Set (EuclideanSpace ℝ (Fin n))),
        ⟪exteriorFormL2ToFun (hodgeDiracPlusL (ofTestForm φ)) x, smoothHodgeDiracPlus φ x⟫_ℝ := by
    rw [norm_exteriorFormL2_sq]
    refine integral_congr_ae ?_
    filter_upwards [hodgeDirac_ofTestForm_ae φ] with x hx
    rw [← real_inner_self_eq_norm_sq]; exact congrArg (⟪_, ·⟫_ℝ) hx.1
  rw [hL2, integral_inner_hodgeDiracPlusL_eq_neg]
  have hrhs : -∫ x in ((⊤ : Opens (EuclideanSpace ℝ (Fin n))) : Set _),
        ⟪exteriorFormH1ToFun (ofTestForm φ) x,
          smoothHodgeDiracPlus (smoothHodgeDiracPlus φ) x⟫_ℝ =
      -∑ s : Finset (Fin n), ∫ x : EuclideanSpace ℝ (Fin n), φ x s * Δ (fun y ↦ φ y s) x := by
    congr 1
    simp only [Opens.coe_top, Measure.restrict_univ]
    have hae_top := exteriorFormH1ToFun_ofTestForm_ae φ
    simp only [Opens.coe_top, Measure.restrict_univ] at hae_top
    have hae : (fun x ↦ ⟪exteriorFormH1ToFun (ofTestForm φ) x,
        smoothHodgeDiracPlus (smoothHodgeDiracPlus φ) x⟫_ℝ) =ᵐ[volume]
        fun x ↦ ∑ s : Finset (Fin n), φ x s * Δ (fun y ↦ φ y s) x := by
      filter_upwards [hae_top] with x hx
      rw [hx, PiLp.inner_apply]
      refine Finset.sum_congr rfl fun s _ ↦ ?_
      rw [RCLike.inner_apply, conj_trivial, smoothHodgeDiracPlus_sq_apply, mul_comm]
    rw [integral_congr_ae hae]
    exact integral_finsetSum _ fun s _ ↦ by
      have hcs : ContDiff ℝ ∞ (fun y ↦ φ y s) :=
        (PiLp.proj 2 (fun _ : Finset (Fin n) ↦ ℝ) s : ExteriorFormFiber n →L[ℝ]
          ℝ).contDiff.comp φ.contDiff
      have hsupp : HasCompactSupport (fun y ↦ φ y s) :=
        φ.hasCompactSupport.comp_left (g := fun v : ExteriorFormFiber n ↦ v s) rfl
      refine Continuous.integrable_of_hasCompactSupport
        (hcs.continuous.mul ((hcs.of_le (by simp)).continuous_laplacian))
        hsupp.mul_right
  rw [hrhs, ← Finset.sum_neg_distrib]
  exact Finset.sum_congr rfl fun s _ ↦ integral_smoothTestForm_laplacian_eq φ s

private lemma norm_hodgeDiracMinusL_ofTestForm_sq
    (φ : 𝓓((⊤ : Opens (EuclideanSpace ℝ (Fin n))), ExteriorFormFiber n)) :
    ‖hodgeDiracMinusL (ofTestForm φ)‖ ^ 2 =
      ∑ s : Finset (Fin n), ‖TauCeti.W1p.gradient (ofTestForm φ s)‖ ^ 2 := by
  have hL2 : ‖hodgeDiracMinusL (ofTestForm φ)‖ ^ 2 =
      ∫ x in ((⊤ : Opens (EuclideanSpace ℝ (Fin n))) : Set (EuclideanSpace ℝ (Fin n))),
        ⟪exteriorFormL2ToFun (hodgeDiracMinusL (ofTestForm φ)) x,
          smoothHodgeDiracMinus φ x⟫_ℝ := by
    rw [norm_exteriorFormL2_sq]
    refine integral_congr_ae ?_
    filter_upwards [hodgeDirac_ofTestForm_ae φ] with x hx
    rw [← real_inner_self_eq_norm_sq]; exact congrArg (⟪_, ·⟫_ℝ) hx.2
  rw [hL2, integral_inner_hodgeDiracMinusL_eq]
  have hrhs : ∫ x in ((⊤ : Opens (EuclideanSpace ℝ (Fin n))) : Set _),
        ⟪exteriorFormH1ToFun (ofTestForm φ) x,
          smoothHodgeDiracMinus (smoothHodgeDiracMinus φ) x⟫_ℝ =
      -∑ s : Finset (Fin n), ∫ x : EuclideanSpace ℝ (Fin n), φ x s * Δ (fun y ↦ φ y s) x := by
    simp only [Opens.coe_top, Measure.restrict_univ]
    rw [← neg_neg (∫ x : EuclideanSpace ℝ (Fin n), _), ← integral_neg]
    congr 1
    have hae_top := exteriorFormH1ToFun_ofTestForm_ae φ
    simp only [Opens.coe_top, Measure.restrict_univ] at hae_top
    have hae : (fun x ↦ -⟪exteriorFormH1ToFun (ofTestForm φ) x,
        smoothHodgeDiracMinus (smoothHodgeDiracMinus φ) x⟫_ℝ) =ᵐ[volume]
        fun x ↦ ∑ s : Finset (Fin n), φ x s * Δ (fun y ↦ φ y s) x := by
      filter_upwards [hae_top] with x hx
      rw [hx, ← inner_neg_right, PiLp.inner_apply]
      refine Finset.sum_congr rfl fun s _ ↦ ?_
      rw [RCLike.inner_apply, conj_trivial]
      change -(smoothHodgeDiracMinus (smoothHodgeDiracMinus φ)) x s * φ x s = _
      rw [neg_smoothHodgeDiracMinus_sq_apply, mul_comm]
    rw [integral_congr_ae hae]
    exact integral_finsetSum _ fun s _ ↦ by
      have hcs : ContDiff ℝ ∞ (fun y ↦ φ y s) :=
        (PiLp.proj 2 (fun _ : Finset (Fin n) ↦ ℝ) s : ExteriorFormFiber n →L[ℝ]
          ℝ).contDiff.comp φ.contDiff
      have hsupp : HasCompactSupport (fun y ↦ φ y s) :=
        φ.hasCompactSupport.comp_left (g := fun v : ExteriorFormFiber n ↦ v s) rfl
      refine Continuous.integrable_of_hasCompactSupport
        (hcs.continuous.mul ((hcs.of_le (by simp)).continuous_laplacian))
        hsupp.mul_right
  rw [hrhs, ← Finset.sum_neg_distrib]
  exact Finset.sum_congr rfl fun s _ ↦ integral_smoothTestForm_laplacian_eq φ s

private lemma tendsto_ofTestForm_to_h1
    (G : ExteriorFormH1 (⊤ : Opens (EuclideanSpace ℝ (Fin n)))) :
    ∃ ψ : ℕ → 𝓓((⊤ : Opens (EuclideanSpace ℝ (Fin n))), ExteriorFormFiber n),
      Filter.Tendsto (fun k ↦ ofTestForm (ψ k)) Filter.atTop (𝓝 G) := by
  have hdense : DenseRange (TauCeti.W1p.ofTestFunctionₗ volume
      (⊤ : Opens (EuclideanSpace ℝ (Fin n))) 2) :=
    TauCeti.W1p.denseRange_ofTestFunctionₗ_top (by simp)
  have happrox : ∀ (s : Finset (Fin n)) (k : ℕ),
      ∃ f : 𝓓((⊤ : Opens (EuclideanSpace ℝ (Fin n))), ℝ),
        dist (TauCeti.W1p.ofTestFunctionₗ volume ⊤ 2 f) (G s) < 1 / ((k : ℝ) + 1) :=
    fun s k ↦ by
      obtain ⟨y, ⟨f, rfl⟩, hy⟩ :=
        Metric.mem_closure_iff.mp (hdense (G s)) (1 / ((k : ℝ) + 1)) (by positivity)
      exact ⟨f, dist_comm (G s) _ ▸ hy⟩
  choose f hf using happrox
  refine ⟨fun k ↦ assembleTestForm (fun s ↦ f s k), ?_⟩
  rw [tendsto_iff_norm_sub_tendsto_zero]
  have hcomp : ∀ s : Finset (Fin n),
      Filter.Tendsto (fun k ↦ ‖ofTestForm (assembleTestForm (fun t ↦ f t k)) s - G s‖ ^ 2)
        Filter.atTop (𝓝 0) := fun s ↦ by
    have heq (k : ℕ) : ofTestForm (assembleTestForm (fun t ↦ f t k)) s =
        TauCeti.W1p.ofTestFunctionₗ volume ⊤ 2 (f s k) := by
      refine TauCeti.W1p.ext_value (Lp.ext ?_)
      simp only [Opens.coe_top, Measure.restrict_univ]
      filter_upwards [TauCeti.W1p.value_ofTestFunctionₗ_top_ae (mu := volume) (p := 2)
          (coordTestFunction (assembleTestForm (fun t ↦ f t k)) s),
        TauCeti.W1p.value_ofTestFunctionₗ_top_ae (mu := volume) (p := 2) (f s k)] with x hx1 hx2
      rw [ofTestForm_apply, hx1, coordTestFunction_apply, assembleTestForm_apply, hx2]
    have h0 : Filter.Tendsto (fun k : ℕ ↦ (1 / ((k : ℝ) + 1)) ^ 2) Filter.atTop (𝓝 0) := by
      simpa using (tendsto_one_div_add_atTop_nhds_zero_nat (𝕜 := ℝ)).pow 2
    refine squeeze_zero (fun _ ↦ sq_nonneg _) (fun k ↦ ?_) h0
    rw [heq k, ← dist_eq_norm]
    exact pow_le_pow_left₀ dist_nonneg (hf s k).le 2
  have hsum : Filter.Tendsto
      (fun k ↦ ‖ofTestForm (assembleTestForm (fun t ↦ f t k)) - G‖ ^ 2) Filter.atTop (𝓝 0) := by
    simp_rw [PiLp.norm_sq_eq_of_L2, PiLp.sub_apply]
    simpa using tendsto_finset_sum' (Finset.univ : Finset (Finset (Fin n))) fun s _ ↦ hcomp s
  simpa using hsum.sqrt

private lemma tendsto_piLp_coord {ι : Type*} {X : ι → Type*}
    [∀ i, TopologicalSpace (X i)]
    {u : ℕ → PiLp 2 X} {u₀ : PiLp 2 X} (hu : Filter.Tendsto u Filter.atTop (𝓝 u₀)) (i : ι) :
    Filter.Tendsto (fun k ↦ u k i) Filter.atTop (𝓝 (u₀ i)) :=
  ((PiLp.continuous_apply 2 X i).tendsto u₀).comp hu

private lemma tendsto_norm_sq_of_clm {E F : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [NormedAddCommGroup F] [NormedSpace ℝ F] (T : E →L[ℝ] F) {u : ℕ → E} {u₀ : E}
    (hu : Filter.Tendsto u Filter.atTop (𝓝 u₀)) :
    Filter.Tendsto (fun k ↦ ‖T (u k)‖ ^ 2) Filter.atTop (𝓝 (‖T u₀‖ ^ 2)) := by
  have hT : Filter.Tendsto (fun k ↦ ‖T (u k) - T u₀‖) Filter.atTop (𝓝 0) :=
    squeeze_zero (fun _ ↦ norm_nonneg _) (g := fun k ↦ ‖T‖ * ‖u k - u₀‖)
      (fun k ↦ by rw [← map_sub]; exact T.le_opNorm (u k - u₀))
      (by simpa using (tendsto_iff_norm_sub_tendsto_zero.mp hu).const_mul ‖T‖)
  have hnorm : Filter.Tendsto (fun k ↦ ‖T (u k)‖) Filter.atTop (𝓝 ‖T u₀‖) := by
    rw [tendsto_iff_norm_sub_tendsto_zero]
    exact squeeze_zero (fun _ ↦ norm_nonneg _) (g := fun k ↦ ‖T (u k) - T u₀‖)
      (fun k ↦ abs_norm_sub_norm_le _ _) hT
  simpa only [sq] using hnorm.mul hnorm

/-- **Global `L²(ℝⁿ)` Hodge--Dirac energy identity for `𝓓⁺`**:
`‖𝓓⁺ G‖_{L²(ℝⁿ)}² = ∑ s, ‖∇ G_s‖_{L²(ℝⁿ)}²`. -/
theorem norm_hodgeDiracPlusL_top_sq
    (G : ExteriorFormH1 (⊤ : Opens (EuclideanSpace ℝ (Fin n)))) :
    ‖hodgeDiracPlusL G‖ ^ 2 =
      ∑ s : Finset (Fin n), ‖TauCeti.W1p.gradient (G s)‖ ^ 2 := by
  obtain ⟨ψ, hψ⟩ := tendsto_ofTestForm_to_h1 G
  have hL : Filter.Tendsto
      (fun k ↦ ∑ s : Finset (Fin n), ‖TauCeti.W1p.gradient (ofTestForm (ψ k) s)‖ ^ 2)
      Filter.atTop (𝓝 (‖hodgeDiracPlusL G‖ ^ 2)) :=
    (tendsto_norm_sq_of_clm hodgeDiracPlusL hψ).congr fun k ↦
      norm_hodgeDiracPlusL_ofTestForm_sq (ψ k)
  have hR : Filter.Tendsto
      (fun k ↦ ∑ s : Finset (Fin n), ‖TauCeti.W1p.gradient (ofTestForm (ψ k) s)‖ ^ 2)
      Filter.atTop (𝓝 (∑ s : Finset (Fin n), ‖TauCeti.W1p.gradient (G s)‖ ^ 2)) :=
    tendsto_finset_sum' _ fun s _ ↦ tendsto_norm_sq_of_clm
      (TauCeti.W1p.gradient (mu := volume) (Omega := (⊤ : Opens (EuclideanSpace ℝ (Fin n))))
        (p := 2)) (tendsto_piLp_coord hψ s)
  exact tendsto_nhds_unique hL hR

/-- **Global `L²(ℝⁿ)` Hodge--Dirac energy identity for `𝓓⁻`**:
`‖𝓓⁻ G‖_{L²(ℝⁿ)}² = ∑ s, ‖∇ G_s‖_{L²(ℝⁿ)}²`. -/
theorem norm_hodgeDiracMinusL_top_sq
    (G : ExteriorFormH1 (⊤ : Opens (EuclideanSpace ℝ (Fin n)))) :
    ‖hodgeDiracMinusL G‖ ^ 2 =
      ∑ s : Finset (Fin n), ‖TauCeti.W1p.gradient (G s)‖ ^ 2 := by
  obtain ⟨ψ, hψ⟩ := tendsto_ofTestForm_to_h1 G
  have hL : Filter.Tendsto
      (fun k ↦ ∑ s : Finset (Fin n), ‖TauCeti.W1p.gradient (ofTestForm (ψ k) s)‖ ^ 2)
      Filter.atTop (𝓝 (‖hodgeDiracMinusL G‖ ^ 2)) :=
    (tendsto_norm_sq_of_clm hodgeDiracMinusL hψ).congr fun k ↦
      norm_hodgeDiracMinusL_ofTestForm_sq (ψ k)
  have hR : Filter.Tendsto
      (fun k ↦ ∑ s : Finset (Fin n), ‖TauCeti.W1p.gradient (ofTestForm (ψ k) s)‖ ^ 2)
      Filter.atTop (𝓝 (∑ s : Finset (Fin n), ‖TauCeti.W1p.gradient (G s)‖ ^ 2)) :=
    tendsto_finset_sum' _ fun s _ ↦ tendsto_norm_sq_of_clm
      (TauCeti.W1p.gradient (mu := volume) (Omega := (⊤ : Opens (EuclideanSpace ℝ (Fin n))))
        (p := 2)) (tendsto_piLp_coord hψ s)
  exact tendsto_nhds_unique hL hR

end HodgeLaplacianAndEnergy

end EllipticPDE
end
