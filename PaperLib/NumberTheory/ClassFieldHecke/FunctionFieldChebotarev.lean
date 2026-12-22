/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The PaperLib contributors
-/
module

public import PaperLib.NumberTheory.ClassFieldHecke.FunctionFieldFiber

import Mathlib.Analysis.SpecialFunctions.Pow.Real
import Mathlib.FieldTheory.Finite.Basic
import TauCeti.FieldTheory.FunctionField.ConstantExtension.Basis
import TauCeti.FieldTheory.FunctionField.ConstantExtension.GaloisDescent
import TauCeti.FieldTheory.FunctionField.ConstantExtension.Genus.Basic
import TauCeti.FieldTheory.FunctionField.ConstantField
import TauCeti.FieldTheory.FunctionField.Place.BoundedDegree
import TauCeti.FieldTheory.FunctionField.Place.Extension.Degree
import TauCeti.FieldTheory.FunctionField.Place.Extension.Fibre
import TauCeti.FieldTheory.FunctionField.Place.Extension.Independence
import TauCeti.FieldTheory.FunctionField.Place.Extension.Tower

/-!
# Effective Chebotarev Density Theorem for Algebraic Function Fields

This module proves the effective Chebotarev density theorem for finite Galois extensions
`L / K` of one-variable algebraic function fields over a finite field `Fq` by combining the
Hasse–Weil theorem (`FunctionFieldTwist`) with the fiber-product Galois-descent twist
`L_twist / K_n` (`FunctionFieldFiber`).
-/

public section

open scoped BigOperators IntermediateField

namespace TauCeti.FunctionField

section EffectiveChebotarev

private lemma chebotarev_assemble_bound.{u, v, w}
    {Fq : Type u} [Field Fq] [Fintype Fq]
    {K : Type v} [Field K] [Algebra Fq K] (hK : IsFunctionField Fq K)
    {L : Type w} [Field L] [Algebra Fq L] [Algebra K L] [IsScalarTower Fq K L]
    [FiniteDimensional K L] [IsGalois K L]
    (σ : L ≃ₐ[K] L) {n : ℕ} (hn : 1 ≤ n)
    (hfK_dvd : Module.finrank Fq (algebraicClosure Fq K) ∣ n)
    (fibCard : Place Fq K → ℕ) (N₁ : ℕ)
    (hDivP_fin : ({P : Place Fq K | P.degree ∣ n}).Finite)
    (hpart_N₁ : N₁ = ∑ P ∈ hDivP_fin.toFinset, fibCard P)
    (hHW_qn : |(N₁ : ℝ) - (Nat.card Fq : ℝ) ^ n| ≤
      (1 + 2 * (genus (algebraicClosure Fq L) L : ℝ)) * (Nat.card Fq : ℝ) ^ ((n : ℝ) / 2))
    (hGood_in : ∀ P : Place Fq K, P.degree = n → P.IsUnramified (k' := Fq) (F' := L) →
      P ∈ placeFrobeniusSet Fq K L (ConjClasses.mk σ) →
      Module.finrank Fq (algebraicClosure Fq L) * fibCard P =
        n * ({g : L ≃ₐ[K] L | g * σ * g⁻¹ = σ}).ncard)
    (hGood_out : ∀ P : Place Fq K, P.degree = n → P.IsUnramified (k' := Fq) (F' := L) →
      P ∉ placeFrobeniusSet Fq K L (ConjClasses.mk σ) →
      Module.finrank Fq (algebraicClosure Fq L) * fibCard P = 0)
    (hFiber_le : ∀ P : Place Fq K,
      fibCard P ≤ Module.finrank K L * Module.finrank K L * P.degree) :
    |(chebotarevPlaceCount Fq K L ∅ (ConjClasses.mk σ) n : ℝ) -
      ((Module.finrank Fq (algebraicClosure Fq L) : ℝ) *
        (Nat.card (ConjClasses.carrier (ConjClasses.mk σ)) : ℝ) /
        (Module.finrank K L : ℝ)) * ((Nat.card Fq : ℝ) ^ n / (n : ℝ))| ≤
      ((Module.finrank Fq (algebraicClosure Fq L) : ℝ) *
          (1 + 2 * (genus (algebraicClosure Fq L) L : ℝ)) +
        (Module.finrank Fq (algebraicClosure Fq L) : ℝ) * (Module.finrank K L : ℝ) ^ 2 *
          ((Place.branchPlaces (k := Fq) (F := K) Fq L).ncard : ℝ) +
        (Module.finrank Fq (algebraicClosure Fq L) : ℝ) * (Module.finrank K L : ℝ) ^ 2 *
          (2 * (Module.finrank Fq (algebraicClosure Fq K) : ℝ) *
            (2 + 2 * (genus (algebraicClosure Fq K) K : ℝ)))) *
        (Nat.card Fq : ℝ) ^ ((n : ℝ) / 2) := by
  classical
  let k_K := algebraicClosure Fq K
  let k_L := algebraicClosure Fq L
  let f_K : ℕ := Module.finrank Fq k_K
  let f_L : ℕ := Module.finrank Fq k_L
  let N : ℕ := Module.finrank K L
  let g_K : ℕ := genus k_K K
  let g_L : ℕ := genus k_L L
  let B : Set (Place Fq K) := Place.branchPlaces (k := Fq) (F := K) Fq L
  have hB_fin : B.Finite := finite_branchPlaces hK
  let z_σ : ℕ := ({g : L ≃ₐ[K] L | g * σ * g⁻¹ = σ}).ncard
  have hzσ_pos : 1 ≤ z_σ := by
    have hfin : ({g : L ≃ₐ[K] L | g * σ * g⁻¹ = σ}).Finite := Set.toFinite _
    exact (Set.ncard_pos hfin).mpr ⟨1, by simp⟩
  have hq1 : (1 : ℝ) ≤ (Nat.card Fq : ℝ) := by
    exact_mod_cast (Finite.one_lt_card (α := Fq)).le
  have hqhalf1 : (1 : ℝ) ≤ (Nat.card Fq : ℝ) ^ ((n : ℝ) / 2) :=
    Real.one_le_rpow hq1 (by positivity)
  let Good : Finset (Place Fq K) :=
    hDivP_fin.toFinset.filter fun P ↦ P.degree = n ∧ P.IsUnramified (k' := Fq) (F' := L)
  let Bad_eq : Finset (Place Fq K) :=
    hDivP_fin.toFinset.filter fun P ↦ P.degree = n ∧ ¬ P.IsUnramified (k' := Fq) (F' := L)
  let Strict : Finset (Place Fq K) :=
    hDivP_fin.toFinset.filter fun P ↦ P.degree < n
  have hsplit : ∑ P ∈ hDivP_fin.toFinset, f_L * fibCard P =
      (∑ P ∈ Good, f_L * fibCard P) +
      (∑ P ∈ Bad_eq, f_L * fibCard P) +
      (∑ P ∈ Strict, f_L * fibCard P) := by
    let F_val : Place Fq K → ℕ := fun P ↦ f_L * fibCard P
    have h1 : ∑ P ∈ hDivP_fin.toFinset, F_val P =
        (∑ P ∈ hDivP_fin.toFinset.filter (fun P ↦ P.degree = n), F_val P) +
        (∑ P ∈ Strict, F_val P) := by
      have hcompl : hDivP_fin.toFinset.filter (fun P ↦ ¬ P.degree = n) = Strict := by
        ext P
        simp only [Finset.mem_filter, Set.Finite.mem_toFinset, Set.mem_ofPred_eq, Strict]
        exact ⟨fun ⟨hdvd, hne⟩ ↦ ⟨hdvd, lt_of_le_of_ne (Nat.le_of_dvd hn hdvd) hne⟩,
          fun ⟨hdvd, hlt⟩ ↦ ⟨hdvd, hlt.ne⟩⟩
      rw [← hcompl, Finset.sum_filter_add_sum_filter_not]
    have h2 : ∑ P ∈ hDivP_fin.toFinset.filter (fun P ↦ P.degree = n), F_val P =
        (∑ P ∈ Good, F_val P) + (∑ P ∈ Bad_eq, F_val P) := by
      rw [← Finset.sum_filter_add_sum_filter_not (p := fun P : Place Fq K ↦
        P.IsUnramified (k' := Fq) (F' := L))]
      congr 1 <;> (congr 1; ext P; simp [Good, Bad_eq, and_assoc])
    rw [h1, h2]
  have hGood_sum : ∑ P ∈ Good, f_L * fibCard P =
      n * z_σ * chebotarevPlaceCount Fq K L ∅ (ConjClasses.mk σ) n := by
    have hcongr : ∑ P ∈ Good, f_L * fibCard P =
        ∑ P ∈ Good,
          if P ∈ placeFrobeniusSet Fq K L (ConjClasses.mk σ) then n * z_σ else 0 :=
      Finset.sum_congr rfl fun P hP ↦ by
        by_cases hmem : P ∈ placeFrobeniusSet Fq K L (ConjClasses.mk σ)
        · simp only [hmem, ↓reduceIte]
          exact hGood_in P (Finset.mem_filter.mp hP).2.1 (Finset.mem_filter.mp hP).2.2 hmem
        · simp only [hmem, ↓reduceIte]
          exact hGood_out P (Finset.mem_filter.mp hP).2.1 (Finset.mem_filter.mp hP).2.2 hmem
    rw [hcongr, Finset.sum_ite, Finset.sum_const_zero, add_zero, Finset.sum_const, smul_eq_mul,
      mul_comm]
    congr 1
    have hCheb_fin : ({P : Place Fq K | P ∉ (∅ : Set _) ∧ P.degree = n ∧
        P ∈ placeFrobeniusSet Fq K L (ConjClasses.mk σ)}).Finite :=
      (Place.finite_setOf_degree_le hK n).subset fun _ h ↦ h.2.1.le
    rw [chebotarevPlaceCount_def, Set.ncard_eq_toFinset_card _ hCheb_fin]
    congr 1
    ext P
    simp only [Finset.mem_filter, Set.Finite.mem_toFinset, Set.mem_ofPred_eq,
      Set.mem_empty_iff_false, not_false_eq_true, true_and, Good]
    exact ⟨fun ⟨⟨_, hdeg, _⟩, hf⟩ ↦ ⟨hdeg, hf⟩, fun ⟨hdeg, hf⟩ ↦
      ⟨⟨hdeg ▸ dvd_refl n, hdeg,
        (mem_placeFrobeniusSet_mk_iff Fq K L).mp hf |>.isUnramified⟩, hf⟩⟩
  have hBad_bound : ((∑ P ∈ Bad_eq, f_L * fibCard P : ℕ) : ℝ) ≤
      (n : ℝ) * ((f_L : ℝ) * (N : ℝ) ^ 2 * (B.ncard : ℝ)) := by
    have hsub : Bad_eq ⊆ hB_fin.toFinset := fun P hP ↦ by
      rw [hB_fin.mem_toFinset]
      exact (Place.mem_branchPlaces_iff (k' := Fq) (F' := L)).mpr (Finset.mem_filter.mp hP).2.2
    have hnat : ∑ P ∈ Bad_eq, f_L * fibCard P ≤ n * (f_L * N ^ 2 * B.ncard) := by
      calc ∑ P ∈ Bad_eq, f_L * fibCard P
          ≤ ∑ _ ∈ Bad_eq, f_L * (N * N * n) := Finset.sum_le_sum fun P hP ↦ by
            have hdeg := (Finset.mem_filter.mp hP).2.1
            exact Nat.mul_le_mul_left f_L (hdeg ▸ hFiber_le P)
        _ = Bad_eq.card * (f_L * (N * N * n)) := by rw [Finset.sum_const, smul_eq_mul]
        _ ≤ hB_fin.toFinset.card * (f_L * (N * N * n)) :=
            Nat.mul_le_mul_right _ (Finset.card_le_card hsub)
        _ = n * (f_L * N ^ 2 * B.ncard) := by
            rw [← Set.ncard_eq_toFinset_card B hB_fin]; ring
    exact_mod_cast hnat
  have hStrict_bound : ((∑ P ∈ Strict, f_L * fibCard P : ℕ) : ℝ) ≤
      (f_L : ℝ) * (N : ℝ) ^ 2 *
        (2 * (f_K : ℝ) * (2 + 2 * (g_K : ℝ)) * (Nat.card Fq : ℝ) ^ ((n : ℝ) / 2)) := by
    have hS_fin : ({P : Place Fq K | P.degree ∣ n ∧ P.degree < n}).Finite :=
      hDivP_fin.subset fun _ h ↦ h.1
    have hStrict_eq : Strict = hS_fin.toFinset := by
      ext P
      simp [Strict]
    have h1 : ((∑ P ∈ Strict, f_L * fibCard P : ℕ) : ℝ) ≤
        (f_L : ℝ) * (N : ℝ) ^ 2 * ∑ P ∈ hS_fin.toFinset, (P.degree : ℝ) := by
      rw [hStrict_eq, Nat.cast_sum, Finset.mul_sum]
      refine Finset.sum_le_sum fun P _ ↦ ?_
      have hle := Nat.mul_le_mul_left f_L (hFiber_le P)
      have hler : ((f_L * fibCard P : ℕ) : ℝ) ≤ ((f_L * (N * N * P.degree) : ℕ) : ℝ) := by
        exact_mod_cast hle
      simpa only [Nat.cast_mul, sq, mul_assoc] using hler
    exact h1.trans (mul_le_mul_of_nonneg_left
      (sum_strict_divisors_degree_le hK hn hfK_dvd hS_fin) (by positivity))
  have hN₁_split : f_L * N₁ =
      n * z_σ * chebotarevPlaceCount Fq K L ∅ (ConjClasses.mk σ) n +
        (∑ P ∈ Bad_eq, f_L * fibCard P) + (∑ P ∈ Strict, f_L * fibCard P) := by
    rw [hpart_N₁, Finset.mul_sum, hsplit, hGood_sum]
  have hnz_pos : (0 : ℝ) < (n : ℝ) * (z_σ : ℝ) := by
    have hn_r : (1 : ℝ) ≤ (n : ℝ) := by exact_mod_cast hn
    have hz_r : (1 : ℝ) ≤ (z_σ : ℝ) := by exact_mod_cast hzσ_pos
    positivity
  have hnz_ge1 : (1 : ℝ) ≤ (n : ℝ) * (z_σ : ℝ) := by
    have hn_r : (1 : ℝ) ≤ (n : ℝ) := by exact_mod_cast hn
    have hz_r : (1 : ℝ) ≤ (z_σ : ℝ) := by exact_mod_cast hzσ_pos
    nlinarith
  have hdens :
      ((f_L : ℝ) * (Nat.card (ConjClasses.carrier (ConjClasses.mk σ)) : ℝ) / (N : ℝ)) *
          ((Nat.card Fq : ℝ) ^ n / (n : ℝ)) =
        (f_L : ℝ) * (Nat.card Fq : ℝ) ^ n / ((n : ℝ) * (z_σ : ℝ)) := by
    have hcz : Nat.card (ConjClasses.carrier (ConjClasses.mk σ)) * z_σ = N := by
      have h := card_conjClass_mul_centralizer σ
      rwa [IsGalois.card_aut_eq_finrank K L] at h
    have hcz_r :
        (Nat.card (ConjClasses.carrier (ConjClasses.mk σ)) : ℝ) * (z_σ : ℝ) = (N : ℝ) := by
      exact_mod_cast hcz
    have hN_ne : (N : ℝ) ≠ 0 := by exact_mod_cast (Module.finrank_pos (R := K) (M := L)).ne'
    have hn_ne : (n : ℝ) ≠ 0 := by exact_mod_cast (show 0 < n by omega).ne'
    have hz_ne : (z_σ : ℝ) ≠ 0 := by exact_mod_cast (show 0 < z_σ by omega).ne'
    rw [div_mul_div_comm, div_eq_div_iff (mul_ne_zero hN_ne hn_ne) (mul_ne_zero hn_ne hz_ne)]
    linear_combination (f_L : ℝ) * (Nat.card Fq : ℝ) ^ n * (n : ℝ) * hcz_r
  change |(chebotarevPlaceCount Fq K L ∅ (ConjClasses.mk σ) n : ℝ) -
      ((f_L : ℝ) * (Nat.card (ConjClasses.carrier (ConjClasses.mk σ)) : ℝ) / (N : ℝ)) *
        ((Nat.card Fq : ℝ) ^ n / (n : ℝ))| ≤
      ((f_L : ℝ) * (1 + 2 * (g_L : ℝ)) +
        (f_L : ℝ) * (N : ℝ) ^ 2 * (B.ncard : ℝ) +
        (f_L : ℝ) * (N : ℝ) ^ 2 * (2 * (f_K : ℝ) * (2 + 2 * (g_K : ℝ)))) *
        (Nat.card Fq : ℝ) ^ ((n : ℝ) / 2)
  rw [hdens]
  let E_bad : ℝ := ((∑ P ∈ Bad_eq, f_L * fibCard P : ℕ) : ℝ)
  let E_str : ℝ := ((∑ P ∈ Strict, f_L * fibCard P : ℕ) : ℝ)
  have hdiff_eq :
      (chebotarevPlaceCount Fq K L ∅ (ConjClasses.mk σ) n : ℝ) -
          (f_L : ℝ) * (Nat.card Fq : ℝ) ^ n / ((n : ℝ) * (z_σ : ℝ)) =
        ((f_L : ℝ) * ((N₁ : ℝ) - (Nat.card Fq : ℝ) ^ n) - E_bad - E_str) /
          ((n : ℝ) * (z_σ : ℝ)) := by
    have hsplit_r : (f_L : ℝ) * (N₁ : ℝ) =
        (n : ℝ) * (z_σ : ℝ) * (chebotarevPlaceCount Fq K L ∅ (ConjClasses.mk σ) n : ℝ) +
          E_bad + E_str := by
      dsimp only [E_bad, E_str]
      exact_mod_cast hN₁_split
    have hnz_ne : (n : ℝ) * (z_σ : ℝ) ≠ 0 := hnz_pos.ne'
    field_simp
    linarith
  rw [hdiff_eq, abs_div, abs_of_pos hnz_pos, div_le_iff₀ hnz_pos]
  have hEbad_nn : 0 ≤ E_bad := Nat.cast_nonneg _
  have hEstr_nn : 0 ≤ E_str := Nat.cast_nonneg _
  have htri : |(f_L : ℝ) * ((N₁ : ℝ) - (Nat.card Fq : ℝ) ^ n) - E_bad - E_str| ≤
      (f_L : ℝ) * |(N₁ : ℝ) - (Nat.card Fq : ℝ) ^ n| + E_bad + E_str := by
    have h1 : |(f_L : ℝ) * ((N₁ : ℝ) - (Nat.card Fq : ℝ) ^ n) - E_bad - E_str| ≤
        |(f_L : ℝ) * ((N₁ : ℝ) - (Nat.card Fq : ℝ) ^ n) - E_bad| + |E_str| := abs_sub _ _
    have h2 : |(f_L : ℝ) * ((N₁ : ℝ) - (Nat.card Fq : ℝ) ^ n) - E_bad| ≤
        |(f_L : ℝ) * ((N₁ : ℝ) - (Nat.card Fq : ℝ) ^ n)| + |E_bad| := abs_sub _ _
    have h2a : |(f_L : ℝ) * ((N₁ : ℝ) - (Nat.card Fq : ℝ) ^ n)| =
        (f_L : ℝ) * |(N₁ : ℝ) - (Nat.card Fq : ℝ) ^ n| := by
      rw [abs_mul, abs_of_nonneg (Nat.cast_nonneg f_L)]
    rw [abs_of_nonneg hEstr_nn] at h1
    rw [h2a, abs_of_nonneg hEbad_nn] at h2
    linarith
  have hterm1 : (f_L : ℝ) * |(N₁ : ℝ) - (Nat.card Fq : ℝ) ^ n| ≤
      (f_L : ℝ) * (1 + 2 * (g_L : ℝ)) * (Nat.card Fq : ℝ) ^ ((n : ℝ) / 2) *
        ((n : ℝ) * (z_σ : ℝ)) := by
    have h1 := mul_le_mul_of_nonneg_left hHW_qn (Nat.cast_nonneg f_L)
    have h2 : (f_L : ℝ) * ((1 + 2 * (g_L : ℝ)) * (Nat.card Fq : ℝ) ^ ((n : ℝ) / 2)) ≤
        (f_L : ℝ) * (1 + 2 * (g_L : ℝ)) * (Nat.card Fq : ℝ) ^ ((n : ℝ) / 2) *
          ((n : ℝ) * (z_σ : ℝ)) := by
      rw [← mul_assoc]
      exact le_mul_of_one_le_right (by positivity) hnz_ge1
    linarith
  have hterm2 : E_bad ≤
      (f_L : ℝ) * (N : ℝ) ^ 2 * (B.ncard : ℝ) * (Nat.card Fq : ℝ) ^ ((n : ℝ) / 2) *
        ((n : ℝ) * (z_σ : ℝ)) := by
    have hz_r : (1 : ℝ) ≤ (z_σ : ℝ) := by exact_mod_cast hzσ_pos
    have h1 : (n : ℝ) * ((f_L : ℝ) * (N : ℝ) ^ 2 * (B.ncard : ℝ)) ≤
        (f_L : ℝ) * (N : ℝ) ^ 2 * (B.ncard : ℝ) * (Nat.card Fq : ℝ) ^ ((n : ℝ) / 2) *
          ((n : ℝ) * (z_σ : ℝ)) := by
      have hnz : (n : ℝ) ≤ (n : ℝ) * (z_σ : ℝ) :=
        le_mul_of_one_le_right (Nat.cast_nonneg n) hz_r
      have hmul :
          (n : ℝ) ≤ (Nat.card Fq : ℝ) ^ ((n : ℝ) / 2) * ((n : ℝ) * (z_σ : ℝ)) :=
        hnz.trans (le_mul_of_one_le_left (by positivity) hqhalf1)
      nlinarith [show (0 : ℝ) ≤ (f_L : ℝ) * (N : ℝ) ^ 2 * (B.ncard : ℝ) by positivity]
    exact hBad_bound.trans h1
  have hterm3 : E_str ≤
      (f_L : ℝ) * (N : ℝ) ^ 2 * (2 * (f_K : ℝ) * (2 + 2 * (g_K : ℝ))) *
        (Nat.card Fq : ℝ) ^ ((n : ℝ) / 2) * ((n : ℝ) * (z_σ : ℝ)) := by
    have h1 : (f_L : ℝ) * (N : ℝ) ^ 2 *
        (2 * (f_K : ℝ) * (2 + 2 * (g_K : ℝ)) * (Nat.card Fq : ℝ) ^ ((n : ℝ) / 2)) ≤
        (f_L : ℝ) * (N : ℝ) ^ 2 * (2 * (f_K : ℝ) * (2 + 2 * (g_K : ℝ))) *
          (Nat.card Fq : ℝ) ^ ((n : ℝ) / 2) * ((n : ℝ) * (z_σ : ℝ)) := by
      have h0 :
          (0 : ℝ) ≤ (f_L : ℝ) * (N : ℝ) ^ 2 * (2 * (f_K : ℝ) * (2 + 2 * (g_K : ℝ))) *
            (Nat.card Fq : ℝ) ^ ((n : ℝ) / 2) := by positivity
      have h := le_mul_of_one_le_right h0 hnz_ge1
      linarith
    exact hStrict_bound.trans h1
  linarith

private lemma chebotarev_fiber_card_le.{u, v, w}
    {Fq : Type u} [Field Fq]
    {K : Type v} [Field K] [Algebra Fq K] (hK : IsFunctionField Fq K)
    {L : Type w} [Field L] [Algebra Fq L] [Algebra K L] [IsScalarTower Fq K L]
    [FiniteDimensional K L]
    {k_L K' L' : Type w} [Field k_L] [Field K'] [Field L']
    [Algebra Fq k_L] [Finite k_L] [Algebra k_L L] [IsScalarTower Fq k_L L]
    [Algebra Fq K'] [Finite K'] [Algebra Fq L']
    [Algebra K L'] [Algebra L L'] [Algebra K' L'] [Algebra k_L L']
    [IsScalarTower Fq K L'] [IsScalarTower K L L'] [IsScalarTower Fq L L']
    [IsScalarTower Fq K' L'] [FiniteDimensional K L']
    [Algebra k_L K']
    [IsScalarTower k_L L L'] [IsScalarTower k_L K' L']
    [FiniteDimensional k_L K']
    (hex_kL : IsIntegrallyClosedIn k_L L)
    (hL'_top : constantCompositum L K' L' = ⊤)
    (L_twist : IntermediateField K L') [Algebra Fq L_twist] [IsScalarTower Fq K L_twist]
    [IsScalarTower Fq Fq L_twist]
    (n : ℕ) (P : Place Fq K) :
    ({R : Place Fq L_twist | R.restrict Fq K = P ∧ R.degree = n}).ncard ≤
      Module.finrank K L * Module.finrank K L * P.degree := by
  classical
  have hL : IsFunctionField Fq L := hK.finite_extension
  have _ : FiniteDimensional Fq k_L := Module.Finite.of_finite
  have _ : Algebra.IsAlgebraic Fq k_L := Algebra.IsAlgebraic.of_finite Fq k_L
  have _ : Algebra.IsAlgebraic Fq K' := Algebra.IsAlgebraic.of_finite Fq K'
  have _ : FiniteDimensional L L' := FiniteDimensional.right K L L'
  have hL_kL : IsFunctionField k_L L := hL.of_isAlgebraic
  have htwist_fd_K : FiniteDimensional K L_twist := FiniteDimensional.left K L_twist L'
  have htwist_fn_Fq : IsFunctionField Fq L_twist := hK.finite_extension
  have hL'_fn : IsFunctionField Fq L' := hK.finite_extension
  have _ : IsScalarTower Fq L_twist L' := IsScalarTower.of_algebraMap_eq fun c ↦ by
    rw [IsScalarTower.algebraMap_apply Fq K L_twist,
      ← IsScalarTower.algebraMap_apply K L_twist L',
      ← IsScalarTower.algebraMap_apply Fq K L']
  have hQ'_fin : ({Q' : Place Fq L' | Q'.restrict Fq K = P}).Finite :=
    Place.finite_setOf_restrict_eq Fq K P
  have hsurj : {R : Place Fq L_twist | R.restrict Fq K = P ∧ R.degree = n} ⊆
      (fun Q' : Place Fq L' ↦ Q'.restrict Fq L_twist) ''
        {Q' : Place Fq L' | Q'.restrict Fq K = P} := by
    intro R hR
    obtain ⟨Q', hQ'⟩ := Place.restrict_surjective_of_finiteDimensional (k := Fq) (k' := Fq)
      htwist_fn_Fq hL'_fn R
    change Q'.restrict Fq L_twist = R at hQ'
    refine ⟨Q', ?_, hQ'⟩
    rw [Set.mem_ofPred_eq,
      ← Place.restrict_restrict (k₁ := Fq) (F₁ := L_twist) Q', hQ', hR.1]
  have hle1 : ({R : Place Fq L_twist | R.restrict Fq K = P ∧ R.degree = n}).ncard ≤
      ({Q' : Place Fq L' | Q'.restrict Fq K = P}).ncard :=
    (Set.ncard_le_ncard hsurj (hQ'_fin.image _)).trans (Set.ncard_image_le hQ'_fin)
  have hQ_fin : ({Q : Place Fq L | Q.restrict Fq K = P}).Finite :=
    Place.finite_setOf_restrict_eq Fq K P
  have hsum_Q' : ({Q' : Place Fq L' | Q'.restrict Fq K = P}).ncard =
      ∑ Q ∈ hQ_fin.toFinset, ({Q' : Place Fq L' | Q'.restrict Fq L = Q}).ncard := by
    rw [Set.ncard_eq_toFinset_card _ hQ'_fin,
      Finset.card_eq_sum_card_fiberwise (f := fun Q' : Place Fq L' ↦ Q'.restrict Fq L)
        (t := hQ_fin.toFinset) fun Q' hQ' ↦ by
          rw [Finset.mem_coe, hQ_fin.mem_toFinset]
          dsimp only [Set.mem_ofPred_eq]
          rw [Place.restrict_restrict]
          exact hQ'_fin.mem_toFinset.mp hQ']
    refine Finset.sum_congr rfl fun Q hQ ↦ ?_
    have hfib_fin : ({Q' : Place Fq L' | Q'.restrict Fq L = Q}).Finite :=
      Place.finite_setOf_restrict_eq Fq L Q
    rw [Set.ncard_eq_toFinset_card _ hfib_fin]
    congr 1
    ext Q'
    simp only [Finset.mem_filter, Set.Finite.mem_toFinset, Set.mem_ofPred_eq]
    refine ⟨fun ⟨_, h⟩ ↦ h, fun h ↦ ⟨?_, h⟩⟩
    rw [← Place.restrict_restrict (k₁ := Fq) (F₁ := L) Q', h]
    exact hQ_fin.mem_toFinset.mp hQ
  have hfib_Q : ∀ Q ∈ hQ_fin.toFinset,
      ({Q' : Place Fq L' | Q'.restrict Fq L = Q}).ncard ≤ Module.finrank K L * P.degree := by
    intro Q hQ
    let eL' := placeChangeConst (k := Fq) K' (F := L')
    let eL := placeChangeConst (k := Fq) k_L (F := L)
    have hbij : Set.BijOn eL' {Q' : Place Fq L' | Q'.restrict Fq L = Q}
        {Q' : Place K' L' | Q'.restrict k_L L = eL Q} := by
      refine ⟨fun Q' hQ' ↦ ?_, fun _ _ _ _ h ↦ eL'.injective h, fun Q'' hQ'' ↦ ?_⟩
      · dsimp only [Set.mem_ofPred_eq] at hQ' ⊢
        rw [placeChangeConst_restrict_field (k := Fq) (k₁ := k_L) (k₂ := K') Q', hQ']
      · refine ⟨eL'.symm Q'', ?_, eL'.apply_symm_apply Q''⟩
        apply eL.injective
        rw [← placeChangeConst_restrict_field
          (k := Fq) (k₁ := k_L) (k₂ := K') (eL'.symm Q''),
          eL'.apply_symm_apply]
        exact hQ''
    rw [hbij.ncard_eq, ncard_fiber_constantCompositum hL_kL hex_kL hL'_top (eL Q)]
    have _ : FiniteDimensional k_L (eL Q).ResidueField :=
      (eL Q).finiteDimensional_residueField hL_kL
    have hdeg_pos : 0 < (eL Q).degree := by
      rw [Place.degree_eq_finrank]
      exact Module.finrank_pos
    have h1 : Nat.gcd (Module.finrank k_L K') (eL Q).degree ≤ (eL Q).degree :=
      Nat.gcd_le_right _ hdeg_pos
    have h2 : (eL Q).degree ≤ Q.degree := by
      have hd := placeChangeConst_degree (k := Fq) k_L Q
      have hfL_pos : 1 ≤ Module.finrank Fq k_L := Module.finrank_pos
      nlinarith
    have h3 : Q.degree ≤ Module.finrank K L * P.degree := by
      rw [Place.degree_eq_degree_restrict_mul_relativeDegree Fq K Q,
        hQ_fin.mem_toFinset.mp hQ, mul_comm]
      exact Nat.mul_le_mul_right P.degree (Place.relativeDegree_le_finrank Fq K Q)
    exact h1.trans (h2.trans h3)
  have hQ_card : hQ_fin.toFinset.card ≤ Module.finrank K L := by
    rw [← Set.ncard_eq_toFinset_card _ hQ_fin]
    exact Place.ncard_setOf_restrict_eq_le_finrank Fq K P
  calc ({R : Place Fq L_twist | R.restrict Fq K = P ∧ R.degree = n}).ncard
      ≤ ∑ Q ∈ hQ_fin.toFinset, ({Q' : Place Fq L' | Q'.restrict Fq L = Q}).ncard := by
        rw [← hsum_Q']; exact hle1
    _ ≤ ∑ _ ∈ hQ_fin.toFinset, (Module.finrank K L * P.degree) := Finset.sum_le_sum hfib_Q
    _ = hQ_fin.toFinset.card * (Module.finrank K L * P.degree) := by
        rw [Finset.sum_const, smul_eq_mul]
    _ ≤ Module.finrank K L * (Module.finrank K L * P.degree) := Nat.mul_le_mul_right _ hQ_card
    _ = Module.finrank K L * Module.finrank K L * P.degree := by ring

private lemma chebotarev_hw_on_twist.{u, v, w}
    {Fq : Type u} [Field Fq] [Finite Fq]
    {K : Type v} [Field K] [Algebra Fq K] (hK : IsFunctionField Fq K)
    {K_n K' L' : Type w} [Field K_n] [Field K'] [Field L']
    [Algebra Fq K_n] [Algebra Fq L']
    [Algebra K L'] [Algebra K_n K'] [Algebra K' L'] [Algebra K_n L']
    [IsScalarTower Fq K L'] [IsScalarTower K_n K' L']
    [IsScalarTower Fq K_n L']
    [Finite K_n] [Finite K'] [FiniteDimensional K L']
    {n : ℕ} (hn : 1 ≤ n)
    (hKn_rank : Module.finrank Fq K_n = n) (hKn_card : Nat.card K_n = Nat.card Fq ^ n)
    (hL'_ex_K' : IsIntegrallyClosedIn K' L') {g_L : ℕ} (hL'_genus : genus K' L' = g_L)
    (ρ : (K' ≃ₐ[K_n] K') →* (L' ≃ₐ[K] L'))
    (hρ_semi : ∀ α c, ρ α (algebraMap K' L' c) = algebraMap K' L' (α c))
    (L_twist : IntermediateField K L') (hL_twist : L_twist = IntermediateField.fixedField ρ.range)
    [Algebra Fq L_twist] [IsScalarTower Fq K L_twist] :
    |((({R : Place Fq L_twist | R.degree = n}).ncard : ℕ) : ℝ) - (Nat.card Fq : ℝ) ^ n| ≤
      (1 + 2 * (g_L : ℝ)) * (Nat.card Fq : ℝ) ^ ((n : ℝ) / 2) := by
  classical
  have hKn_in_twist (c : K_n) : algebraMap K_n L' c ∈ L_twist := by
    rw [hL_twist, IntermediateField.mem_fixedField_iff]
    rintro _ ⟨α, rfl⟩
    rw [IsScalarTower.algebraMap_apply K_n K' L', hρ_semi, α.commutes]
  let i_Kn_twist : K_n →+* L_twist :=
    { toFun := fun c ↦ ⟨algebraMap K_n L' c, hKn_in_twist c⟩
      map_one' := Subtype.ext (map_one _), map_mul' := fun _ _ ↦ Subtype.ext (map_mul _ _ _)
      map_zero' := Subtype.ext (map_zero _), map_add' := fun _ _ ↦ Subtype.ext (map_add _ _ _) }
  let _ : Algebra K_n L_twist := i_Kn_twist.toAlgebra
  have _ : IsScalarTower K_n L_twist L' := IsScalarTower.of_algebraMap_eq fun _ ↦ rfl
  have _ : IsScalarTower Fq K_n L_twist :=
    IsScalarTower.of_algebraMap_eq fun c ↦ Subtype.ext <| by
      change algebraMap L_twist L' (algebraMap Fq L_twist c) =
        algebraMap K_n L' (algebraMap Fq K_n c)
      rw [IsScalarTower.algebraMap_apply Fq K L_twist,
        ← IsScalarTower.algebraMap_apply K L_twist L',
        ← IsScalarTower.algebraMap_apply Fq K L',
        ← IsScalarTower.algebraMap_apply Fq K_n L']
  have _ : IsScalarTower Fq Fq L_twist :=
    ⟨fun a b x ↦ by simp [Algebra.smul_def, mul_assoc]⟩
  have _ : IsScalarTower K_n K_n L_twist :=
    ⟨fun a b x ↦ by simp [Algebra.smul_def, mul_assoc]⟩
  have _ : FiniteDimensional K_n K' := Module.Finite.of_finite
  have _ : IsGalois K_n K' := isGalois_of_finite
  let ρKn : (K' ≃ₐ[K_n] K') →* (L' ≃ₐ[K_n] L') :=
    { toFun := fun α ↦
        AlgEquiv.ofCommutes (ρ α).toRingEquiv fun c ↦ by
          change ρ α (algebraMap K_n L' c) = algebraMap K_n L' c
          have hmem : algebraMap K_n L' c ∈ IntermediateField.fixedField ρ.range :=
            hL_twist ▸ hKn_in_twist c
          exact (IntermediateField.mem_fixedField_iff ρ.range _).mp hmem (ρ α) ⟨α, rfl⟩
      map_one' := AlgEquiv.ext fun z ↦ congrFun (congrArg DFunLike.coe (map_one ρ)) z
      map_mul' := fun α₁ α₂ ↦ AlgEquiv.ext fun z ↦
        congrFun (congrArg DFunLike.coe (map_mul ρ α₁ α₂)) z }
  have hρKn_semi : ∀ α c, ρKn α (algebraMap K' L' c) = algebraMap K' L' (α c) := hρ_semi
  let L_twist_Kn : IntermediateField K_n L' := IntermediateField.fixedField ρKn.range
  have htwist_set : (L_twist : Set L') = (L_twist_Kn : Set L') := by
    ext z
    simp only [hL_twist, L_twist_Kn, SetLike.mem_coe, IntermediateField.mem_fixedField_iff,
      MonoidHom.mem_range]
    exact ⟨fun hz _ ⟨α, hα⟩ ↦ hα ▸ hz (ρ α) ⟨α, rfl⟩,
      fun hz _ ⟨α, hα⟩ ↦ hα ▸ hz (ρKn α) ⟨α, rfl⟩⟩
  have htwist_comp : constantCompositum L_twist K' L' = ⊤ := by
    have hcompKn := GaloisDescent.constantCompositum_fixedField_eq_top hρKn_semi
    refine (constantCompositum_eq_top_iff_of_range_eq (E := L_twist) (F := L_twist_Kn)
      (k' := K') (F' := L') ?_).mpr hcompKn
    ext z
    simp only [RingHom.mem_range]
    exact ⟨fun ⟨⟨x, hx⟩, h⟩ ↦ ⟨⟨x, (Set.ext_iff.mp htwist_set x).mp hx⟩, h⟩,
      fun ⟨⟨x, hx⟩, h⟩ ↦ ⟨⟨x, (Set.ext_iff.mp htwist_set x).mpr hx⟩, h⟩⟩
  have htwist_ex : IsIntegrallyClosedIn K_n L_twist := by
    have hexKn := GaloisDescent.isIntegrallyClosedIn_fixedField hρKn_semi hL'_ex_K'
    refine (isIntegrallyClosedIn_iff).mpr
      ⟨(algebraMap K_n L_twist).injective, fun {z} hz ↦ ?_⟩
    let zKn : L_twist_Kn := ⟨z.val, (Set.ext_iff.mp htwist_set z.val).mp z.property⟩
    have hzKn : IsIntegral K_n zKn :=
      (isIntegral_algebraMap_iff (R := K_n) (A := L_twist_Kn) (B := L')).mp
        (hz.map (IsScalarTower.toAlgHom K_n L_twist L'))
    obtain ⟨c, hc⟩ := hexKn.isIntegral_iff.mp hzKn
    have hval : (algebraMap K_n L_twist c : L') = z.val := congrArg (fun x : L_twist_Kn ↦ x.val) hc
    exact ⟨c, Subtype.ext hval⟩
  have _ : FiniteDimensional K L_twist := FiniteDimensional.left K L_twist L'
  have htwist_fn_Fq : IsFunctionField Fq L_twist := hK.finite_extension
  have _ : Algebra.IsAlgebraic Fq K_n := Algebra.IsAlgebraic.of_finite Fq K_n
  have htwist_fn_Kn : IsFunctionField K_n L_twist := htwist_fn_Fq.of_isAlgebraic
  have _ : Algebra.IsSeparable K_n K' := Algebra.IsAlgebraic.isSeparable_of_perfectField
  have htwist_genus : genus K_n L_twist = g_L := by
    rw [← genus_eq_genus_of_constantCompositum_eq_top htwist_fn_Kn htwist_ex htwist_comp,
      hL'_genus]
  have hHW := abs_ncard_degree_one_sub_le htwist_fn_Kn htwist_ex
  rw [htwist_genus, hKn_card] at hHW
  have hN₁_eq : ({R : Place K_n L_twist | R.degree = 1}).ncard =
      ({R : Place Fq L_twist | R.degree = n}).ncard := by
    let eT := placeChangeConst (k := Fq) K_n (F := L_twist)
    have hbij : Set.BijOn eT {R : Place Fq L_twist | R.degree = n}
        {R : Place K_n L_twist | R.degree = 1} := by
      refine ⟨fun R hR ↦ ?_, fun _ _ _ _ h ↦ eT.injective h, fun R' hR' ↦ ?_⟩
      · have hd := placeChangeConst_degree (k := Fq) K_n R
        rw [hKn_rank, hR] at hd
        exact Nat.eq_of_mul_eq_mul_left hn (hd.trans (mul_one n).symm)
      · refine ⟨eT.symm R', ?_, eT.apply_symm_apply R'⟩
        have hd := placeChangeConst_degree (k := Fq) K_n (eT.symm R')
        rw [hKn_rank, eT.apply_symm_apply, hR', mul_one] at hd
        exact hd.symm
    exact hbij.ncard_eq.symm
  rw [hN₁_eq] at hHW
  have hq1 : (1 : ℝ) ≤ (Nat.card Fq : ℝ) := by
    exact_mod_cast (Finite.one_lt_card (α := Fq)).le
  have hqhalf1 : (1 : ℝ) ≤ (Nat.card Fq : ℝ) ^ ((n : ℝ) / 2) :=
    Real.one_le_rpow hq1 (by positivity)
  have hsqrt :
      Real.sqrt ((Nat.card Fq ^ n : ℕ) : ℝ) = (Nat.card Fq : ℝ) ^ ((n : ℝ) / 2) := by
    rw [Nat.cast_pow, Real.sqrt_eq_rpow, ← Real.rpow_natCast,
      ← Real.rpow_mul (Nat.cast_nonneg _)]
    ring_nf
  rw [hsqrt, Nat.cast_pow] at hHW
  have htri : |((({R : Place Fq L_twist | R.degree = n}).ncard : ℕ) : ℝ) - (Nat.card Fq : ℝ) ^ n| ≤
      |((({R : Place Fq L_twist | R.degree = n}).ncard : ℕ) : ℝ) - ((Nat.card Fq : ℝ) ^ n + 1)| +
        1 := by
    have : ((({R : Place Fq L_twist | R.degree = n}).ncard : ℕ) : ℝ) - (Nat.card Fq : ℝ) ^ n =
        (((({R : Place Fq L_twist | R.degree = n}).ncard : ℕ) : ℝ) -
          ((Nat.card Fq : ℝ) ^ n + 1)) + 1 := by ring
    rw [this]
    exact (abs_add_le _ _).trans (by rw [abs_one])
  nlinarith

private lemma chebotarev_unramified_fiber_count.{u, v, w}
    {Fq : Type u} [Field Fq] [Fintype Fq]
    {K : Type v} [Field K] [Algebra Fq K] (hK : IsFunctionField Fq K)
    {L : Type w} [Field L] [Algebra Fq L] [Algebra K L] [IsScalarTower Fq K L]
    [FiniteDimensional K L] [IsGalois K L]
    {k_K : Type v} [Field k_K] [Finite k_K]
    {k_L K_n K' L' : Type w} [Field k_L] [Field K_n] [Field K'] [Field L']
    [Finite k_L] [Finite K']
    [Algebra Fq k_L] [Algebra Fq K'] [Algebra Fq L']
    [Algebra k_L L] [Algebra K_n K'] [Algebra K L'] [Algebra L L'] [Algebra K' L']
    [Algebra k_K K_n] [Algebra k_K K'] [Algebra k_L K'] [Algebra k_L L']
    [IsScalarTower Fq K L'] [IsScalarTower K L L'] [IsScalarTower Fq L L']
    [IsScalarTower Fq K' L'] [IsScalarTower k_L L L'] [IsScalarTower k_L K' L']
    [IsScalarTower Fq k_L L] [IsScalarTower k_K K_n K']
    [FiniteDimensional K L'] [IsGalois K L']
    (hL'_top : constantCompositum L K' L' = ⊤)
    {Γ : Subgroup ((K' ≃ₐ[k_K] K') × (L ≃ₐ[K] L))}
    (hΓ_mem : ∀ p, p ∈ Γ ↔ ∀ c : k_L,
      algebraMap K' L' (p.1 (algebraMap k_L K' c)) =
        algebraMap L L' (p.2 (algebraMap k_L L c)))
    (act : Γ ≃* (L' ≃ₐ[K] L'))
    (hact_L : ∀ p : Γ, ∀ e : L, act p (algebraMap L L' e) = algebraMap L L' (p.val.2 e))
    (hact_K' : ∀ p : Γ, ∀ c : K', act p (algebraMap K' L' c) = algebraMap K' L' (p.val.1 c))
    (hfib_Γ : ∀ g : L ≃ₐ[K] L,
      ({p : Γ | p.val.2 = g}).ncard = Module.finrank k_L K')
    (hkL_alg : ∀ c : k_L, algebraMap k_L L c ∈ algebraicClosure Fq L)
    (σ : L ≃ₐ[K] L) {n d : ℕ} (hd_pos : 1 ≤ d)
    (hfL_mul_rank : Module.finrank Fq k_L * Module.finrank k_L K' = n * d)
    (φ : K' ≃ₐ[K_n] K') (hφ_apply : ∀ c : K', φ c = c ^ (Nat.card Fq ^ n))
    (ψ : (K' ≃ₐ[K_n] K') →* (L ≃ₐ[K] L)) (hψ_φ : ψ φ = σ)
    (ρ : (K' ≃ₐ[K_n] K') →* (L' ≃ₐ[K] L'))
    (hρ_mem : ∀ α : K' ≃ₐ[K_n] K', (α.restrictScalars k_K, ψ α) ∈ Γ)
    (hρ_eq : ∀ α : K' ≃ₐ[K_n] K',
      ρ α = act ⟨(α.restrictScalars k_K, ψ α), hρ_mem α⟩)
    (L_twist : IntermediateField K L')
    (hfix_twist : L_twist.fixingSubgroup = ρ.range)
    (hcard_fix : Nat.card L_twist.fixingSubgroup = d)
    (P : Place Fq K) (hP_deg : P.degree = n)
    (hP_unram : P.IsUnramified (k' := Fq) (F' := L)) :
    (P ∈ placeFrobeniusSet Fq K L (ConjClasses.mk σ) →
      Module.finrank Fq k_L *
          ({R : Place Fq L_twist | R.restrict Fq K = P ∧ R.degree = n}).ncard =
        n * ({g : L ≃ₐ[K] L | g * σ * g⁻¹ = σ}).ncard) ∧
    (P ∉ placeFrobeniusSet Fq K L (ConjClasses.mk σ) →
      Module.finrank Fq k_L *
          ({R : Place Fq L_twist | R.restrict Fq K = P ∧ R.degree = n}).ncard = 0) := by
  classical
  let f_L : ℕ := Module.finrank Fq k_L
  let z_σ : ℕ := ({g : L ≃ₐ[K] L | g * σ * g⁻¹ = σ}).ncard
  let fibP : ℕ := ({R : Place Fq L_twist | R.restrict Fq K = P ∧ R.degree = n}).ncard
  obtain ⟨φ₀, hφ₀_art⟩ := exists_hasUnramifiedPlaceArtinSymbol hK hP_unram
  have ⟨_, Q₀, hQ₀, hφ₀_mem, hφ₀_frob⟩ := hφ₀_art
  have hφ₀_frob' : ∀ x : Q₀.ResidueField,
      Place.residueAut K Q₀ ⟨φ₀, hφ₀_mem⟩ x =
        x ^ (Nat.card Fq ^ P.degree) := fun x ↦ by
    rw [hφ₀_frob x, Nat.card_eq_fintype_card]
  have hpair_mem : (φ.restrictScalars k_K, φ₀) ∈ Γ := by
    rw [hΓ_mem]
    intro c
    have hfrob_c := hφ₀_art.isFrobeniusCompatibleAtDeg
    rw [isFrobeniusCompatibleAtDeg_iff, hP_deg] at hfrob_c
    let c₀ : algebraicClosure Fq L := ⟨algebraMap k_L L c, hkL_alg c⟩
    have hφ₀_c : φ₀ (algebraMap k_L L c) = (algebraMap k_L L c) ^ (Nat.card Fq ^ n) := by
      have h := congrArg (fun f : algebraicClosure Fq L ≃ₐ[Fq] algebraicClosure Fq L ↦ (f c₀ : L))
        hfrob_c
      rw [galRestrictConstantField_apply_coe, zpow_natCast] at h
      have hpow : ∀ m : ℕ, (((constantFieldFrobenius Fq L) ^ m) c₀ : L) =
          c₀.val ^ (Nat.card Fq ^ m) := by
        intro m
        induction m with
        | zero => simp
        | succ k ih =>
          rw [pow_succ', AlgEquiv.mul_apply, constantFieldFrobenius_apply,
            SubmonoidClass.coe_pow, ih, ← pow_mul, pow_succ, Nat.card_eq_fintype_card]
      rwa [hpow n] at h
    simp only [AlgEquiv.restrictScalars_apply, hφ_apply]
    rw [map_pow, hφ₀_c, map_pow]
    have hmap : algebraMap K' L' (algebraMap k_L K' c) = algebraMap L L' (algebraMap k_L L c) := by
      have h1 := (hΓ_mem 1).mp Γ.one_mem c
      simpa using h1
    rw [hmap]
  obtain ⟨Q''₀, hQ''₀_K, hP_unram_L', hτ_mem, hτ_frob⟩ :=
    frobenius_fiberProd_eq (k_L := k_L) hK hL'_top act hact_L hact_K' hP_unram hQ₀ hφ₀_mem hφ₀_frob'
      (φ_P := φ.restrictScalars k_K)
      (fun c ↦ by rw [AlgEquiv.restrictScalars_apply, hφ_apply, hP_deg]) hpair_mem
  have hfib := card_fixingSubgroup_mul_ncard_degree_eq_fiber hK L_twist hP_unram_L' hQ''₀_K
    hτ_mem hτ_frob
  rw [hcard_fix, hP_deg] at hfib
  have _ : FiniteDimensional k_K K' := Module.Finite.of_finite
  let _ : Fintype k_K := Fintype.ofFinite k_K
  have hcomm_K' (α : K' ≃ₐ[k_K] K') :
      α * φ.restrictScalars k_K * α⁻¹ = φ.restrictScalars k_K := by
    obtain ⟨j₁, hj₁⟩ :=
      (FiniteField.bijective_frobeniusAlgEquivOfAlgebraic_pow k_K K').2 α
    obtain ⟨j₂, hj₂⟩ :=
      (FiniteField.bijective_frobeniusAlgEquivOfAlgebraic_pow k_K K').2 (φ.restrictScalars k_K)
    rw [← hj₁, ← hj₂, ← pow_add, add_comm, pow_add, mul_assoc, mul_inv_cancel, mul_one]
  have hmem_W (p : Γ) :
      act p * act ⟨(φ.restrictScalars k_K, φ₀), hpair_mem⟩ * (act p)⁻¹ ∈
        L_twist.fixingSubgroup ↔ p.val.2 * φ₀ * p.val.2⁻¹ = σ := by
    have hconj_mem : (φ.restrictScalars k_K, p.val.2 * φ₀ * p.val.2⁻¹) ∈ Γ := by
      rw [hΓ_mem]
      intro c
      have h1 := (hΓ_mem _).mp (p * ⟨(φ.restrictScalars k_K, φ₀), hpair_mem⟩ * p⁻¹).property c
      simpa only [Subgroup.coe_mul, Subgroup.coe_inv, Prod.fst_mul, Prod.snd_mul,
        Prod.fst_inv, Prod.snd_inv, hcomm_K' p.val.1] using h1
    have hconj : act p * act ⟨(φ.restrictScalars k_K, φ₀), hpair_mem⟩ * (act p)⁻¹ =
        act ⟨(φ.restrictScalars k_K, p.val.2 * φ₀ * p.val.2⁻¹), hconj_mem⟩ := by
      rw [← map_inv, ← map_mul, ← map_mul]
      congr 1
      apply Subtype.ext
      exact Prod.ext (hcomm_K' p.val.1) rfl
    rw [hconj, hfix_twist]
    simp only [MonoidHom.mem_range]
    constructor
    · rintro ⟨β, hβ⟩
      rw [hρ_eq β] at hβ
      have hpair := act.injective hβ
      have hβφ : β = φ := AlgEquiv.ext fun c ↦
        congrFun (congrArg DFunLike.coe (congrArg (fun x ↦ x.val.1) hpair)) c
      have hψβ : ψ β = p.val.2 * φ₀ * p.val.2⁻¹ := congrArg (fun x ↦ x.val.2) hpair
      rw [← hψβ, hβφ, hψ_φ]
    · intro h
      refine ⟨φ, ?_⟩
      rw [hρ_eq φ]
      congr 1
      apply Subtype.ext
      exact Prod.ext rfl (hψ_φ.trans h.symm)
  let W₁ : Set (L' ≃ₐ[K] L') :=
    {γ | γ * act ⟨(φ.restrictScalars k_K, φ₀), hpair_mem⟩ * γ⁻¹ ∈ L_twist.fixingSubgroup}
  have hW_card : W₁.ncard =
      Module.finrank k_L K' * ({g : L ≃ₐ[K] L | g * φ₀ * g⁻¹ = σ}).ncard := by
    let SΓ : Set Γ := {p | p.val.2 * φ₀ * p.val.2⁻¹ = σ}
    have hbij : Set.BijOn act SΓ W₁ := by
      refine ⟨fun p hp ↦ (hmem_W p).mpr hp,
        fun _ _ _ _ h ↦ act.injective h, fun γ hγ ↦ ?_⟩
      obtain ⟨p, rfl⟩ := act.surjective γ
      exact ⟨p, (hmem_W p).mp hγ, rfl⟩
    rw [← hbij.ncard_eq]
    have hSΓ_fin : SΓ.Finite := Set.toFinite _
    have hSG_fin : ({g : L ≃ₐ[K] L | g * φ₀ * g⁻¹ = σ}).Finite := Set.toFinite _
    rw [Set.ncard_eq_toFinset_card SΓ hSΓ_fin, Set.ncard_eq_toFinset_card _ hSG_fin]
    rw [Finset.card_eq_sum_card_fiberwise (f := fun p : Γ ↦ p.val.2) (t := hSG_fin.toFinset)
      (fun p hp ↦ by
        rw [Finset.mem_coe, hSG_fin.mem_toFinset]
        exact hSΓ_fin.mem_toFinset.mp hp)]
    have hterm : ∀ g ∈ hSG_fin.toFinset,
        (hSΓ_fin.toFinset.filter fun p : Γ ↦ p.val.2 = g).card = Module.finrank k_L K' := by
      intro g hg
      rw [← hfib_Γ g, Set.ncard_eq_toFinset_card _ (Set.toFinite _)]
      congr 1
      ext p
      simp only [Finset.mem_filter, Set.Finite.mem_toFinset, Set.mem_ofPred_eq, SΓ]
      have hgg : g * φ₀ * g⁻¹ = σ := hSG_fin.mem_toFinset.mp hg
      exact ⟨fun ⟨_, h⟩ ↦ h, fun h ↦ ⟨h ▸ hgg, h⟩⟩
    rw [Finset.sum_congr rfl hterm, Finset.sum_const, smul_eq_mul, mul_comm]
  have hmul_eq : d * (f_L * fibP) =
      d * (n * ({g : L ≃ₐ[K] L | g * φ₀ * g⁻¹ = σ}).ncard) := by
    calc d * (f_L * fibP)
        = f_L * (d * fibP) := by ring
      _ = f_L * W₁.ncard := by rw [hfib]
      _ = (f_L * Module.finrank k_L K') *
            ({g : L ≃ₐ[K] L | g * φ₀ * g⁻¹ = σ}).ncard := by
          rw [hW_card, mul_assoc]
      _ = d * (n * ({g : L ≃ₐ[K] L | g * φ₀ * g⁻¹ = σ}).ncard) := by
          rw [hfL_mul_rank]; ring
  have hcancel : f_L * fibP = n * ({g : L ≃ₐ[K] L | g * φ₀ * g⁻¹ = σ}).ncard :=
    Nat.eq_of_mul_eq_mul_left hd_pos hmul_eq
  constructor
  · intro hPfrob
    rw [hcancel]
    have hσ_art := (mem_placeFrobeniusSet_mk_iff Fq K L).mp hPfrob
    obtain ⟨c, hc⟩ := isConj_iff.mp (hφ₀_art.isConj hσ_art)
    have hconj_card : ({g : L ≃ₐ[K] L | g * φ₀ * g⁻¹ = σ}).ncard = z_σ := by
      let f : (L ≃ₐ[K] L) → (L ≃ₐ[K] L) := fun g ↦ g * c⁻¹
      have hbij : Set.BijOn f {g : L ≃ₐ[K] L | g * φ₀ * g⁻¹ = σ}
          {g : L ≃ₐ[K] L | g * σ * g⁻¹ = σ} := by
        refine ⟨fun g hg ↦ ?_, fun _ _ _ _ h ↦ mul_right_cancel h, fun g hg ↦ ?_⟩
        · dsimp only [f, Set.mem_ofPred_eq] at hg ⊢
          calc g * c⁻¹ * σ * (g * c⁻¹)⁻¹
              = g * c⁻¹ * (c * φ₀ * c⁻¹) * (g * c⁻¹)⁻¹ := by rw [← hc]
            _ = g * φ₀ * g⁻¹ := by group
            _ = σ := hg
        · refine ⟨g * c, ?_, by simp [f]⟩
          dsimp only [Set.mem_ofPred_eq] at hg ⊢
          calc g * c * φ₀ * (g * c)⁻¹ = g * (c * φ₀ * c⁻¹) * g⁻¹ := by group
            _ = g * σ * g⁻¹ := by rw [hc]
            _ = σ := hg
      exact hbij.ncard_eq
    rw [hconj_card]
  · intro hPfrob
    rw [hcancel]
    have hempty : {g : L ≃ₐ[K] L | g * φ₀ * g⁻¹ = σ} = ∅ :=
      Set.eq_empty_of_forall_notMem fun g hg ↦ hPfrob <|
        (mem_placeFrobeniusSet_mk_iff Fq K L).mpr (hg ▸ hφ₀_art.conj g)
    rw [hempty, Set.ncard_empty, mul_zero]

private lemma chebotarev_twist_bound.{u, v, w}
    {Fq : Type u} [Field Fq] [Fintype Fq]
    {K : Type v} [Field K] [Algebra Fq K] (hK : IsFunctionField Fq K)
    {L : Type w} [Field L] [Algebra Fq L] [Algebra K L] [IsScalarTower Fq K L]
    [FiniteDimensional K L] [IsGalois K L]
    {k_K : Type v} [Field k_K] [Finite k_K]
    [Algebra k_K K] [Algebra k_K L]
    [IsScalarTower k_K K L]
    {k_L K_n K' L' : Type w} [Field k_L] [Field K_n] [Field K'] [Field L']
    [Finite k_L] [Finite K_n] [Finite K']
    [Algebra Fq k_L] [Algebra Fq K_n] [Algebra Fq K'] [Algebra Fq L']
    [Algebra k_L L] [Algebra K_n K'] [Algebra K L'] [Algebra L L'] [Algebra K' L'] [Algebra K_n L']
    [Algebra k_K k_L] [Algebra k_K K_n] [Algebra k_K K'] [Algebra k_L K'] [Algebra k_L L']
    [IsScalarTower Fq K L'] [IsScalarTower K L L']
    [IsScalarTower Fq L L'] [IsScalarTower Fq K' L'] [IsScalarTower K_n K' L']
    [IsScalarTower Fq K_n L']
    [IsScalarTower k_K k_L L] [IsScalarTower k_K k_L K']
    [IsScalarTower k_K K_n K'] [IsScalarTower Fq k_L L]
    [IsScalarTower k_L L L'] [IsScalarTower k_L K' L']
    (hex_kL : IsIntegrallyClosedIn k_L L)
    (hkL_alg : ∀ c : k_L, algebraMap k_L L c ∈ algebraicClosure Fq L)
    (hfL_eq : Module.finrank Fq k_L = Module.finrank Fq (algebraicClosure Fq L))
    (hgL_eq : genus k_L L = genus (algebraicClosure Fq L) L)
    (hL'_top : constantCompositum L K' L' = ⊤)
    (σ : L ≃ₐ[K] L) {n : ℕ} (hn : 1 ≤ n)
    (hKn_rank : Module.finrank Fq K_n = n)
    (hKn_card : Nat.card K_n = Nat.card Fq ^ n)
    (hK'_rank_Kn : Module.finrank K_n K' = orderOf σ)
    (hfK_dvd : Module.finrank Fq (algebraicClosure Fq K) ∣ n)
    (hfL_mul_rank : Module.finrank Fq k_L * Module.finrank k_L K' = n * orderOf σ)
    (hσ_pow : ∀ m : ℕ, ∀ c : k_L,
      (σ ^ m) (algebraMap k_L L c) = (algebraMap k_L L c) ^ (Nat.card Fq ^ (n * m)))
    (hmap_kL : ∀ c : k_L,
      algebraMap K' L' (algebraMap k_L K' c) = algebraMap L L' (algebraMap k_L L c)) :
    |(chebotarevPlaceCount Fq K L ∅ (ConjClasses.mk σ) n : ℝ) -
      ((Module.finrank Fq (algebraicClosure Fq L) : ℝ) *
        (Nat.card (ConjClasses.carrier (ConjClasses.mk σ)) : ℝ) /
        (Module.finrank K L : ℝ)) * ((Nat.card Fq : ℝ) ^ n / (n : ℝ))| ≤
      ((Module.finrank Fq (algebraicClosure Fq L) : ℝ) *
          (1 + 2 * (genus (algebraicClosure Fq L) L : ℝ)) +
        (Module.finrank Fq (algebraicClosure Fq L) : ℝ) * (Module.finrank K L : ℝ) ^ 2 *
          ((Place.branchPlaces (k := Fq) (F := K) Fq L).ncard : ℝ) +
        (Module.finrank Fq (algebraicClosure Fq L) : ℝ) * (Module.finrank K L : ℝ) ^ 2 *
          (2 * (Module.finrank Fq (algebraicClosure Fq K) : ℝ) *
            (2 + 2 * (genus (algebraicClosure Fq K) K : ℝ)))) *
        (Nat.card Fq : ℝ) ^ ((n : ℝ) / 2) := by
  classical
  have _ : FiniteDimensional Fq k_L := Module.Finite.of_finite
  have _ : Algebra.IsAlgebraic Fq k_L := Algebra.IsAlgebraic.of_finite Fq k_L
  have _ : FiniteDimensional k_L K' := Module.Finite.of_finite
  have _ : Algebra.IsSeparable k_L K' := Algebra.IsAlgebraic.isSeparable_of_perfectField
  have hL_kL : IsFunctionField k_L L := hK.finite_extension.of_isAlgebraic
  let f_L : ℕ := Module.finrank Fq k_L
  let N : ℕ := Module.finrank K L
  let g_L : ℕ := genus k_L L
  let d : ℕ := orderOf σ
  have hd_pos : 1 ≤ d := orderOf_pos σ
  have hL'_ex_K' : IsIntegrallyClosedIn K' L' :=
    IsIntegrallyClosedIn.of_constantCompositum_eq_top (k := k_L) hex_kL hL'_top
  have hL'_genus : genus K' L' = g_L :=
    genus_eq_genus_of_constantCompositum_eq_top hL_kL hex_kL hL'_top
  obtain ⟨act, hL'_fd_K, hL'_gal_K, hact_L, hact_K', hfib_Γ⟩ :=
    constantCompositum_galois_fiberProd (k_K := k_K) (k_L := k_L) (K' := K')
      (K := K) (L := L) (L' := L') hex_kL hL'_top
  let _ : Fintype K_n := Fintype.ofFinite K_n
  have _ : FiniteDimensional K_n K' := Module.Finite.of_finite
  have _ : IsGalois K_n K' := isGalois_of_finite
  let φ : K' ≃ₐ[K_n] K' := FiniteField.frobeniusAlgEquivOfAlgebraic K_n K'
  have hφ_apply (c : K') : φ c = c ^ (Nat.card Fq ^ n) := by
    change c ^ Fintype.card K_n = c ^ (Nat.card Fq ^ n)
    rw [← Nat.card_eq_fintype_card, hKn_card]
  have hφ_ord : orderOf φ = d :=
    (FiniteField.orderOf_frobeniusAlgEquivOfAlgebraic K_n K').trans hK'_rank_Kn
  have hφ_gen : ∀ α : K' ≃ₐ[K_n] K', ∃ j : ℕ, φ ^ j = α := fun α ↦ by
    obtain ⟨j, hj⟩ := (FiniteField.bijective_frobeniusAlgEquivOfAlgebraic_pow K_n K').2 α
    exact ⟨j.val, hj⟩
  obtain ⟨ψ, hψ_φ⟩ := exists_hom_of_orderOf_dvd φ hφ_gen σ (hφ_ord.symm ▸ dvd_refl d)
  have hφ_pow : ∀ m : ℕ, ∀ x : K', (φ ^ m) x = x ^ (Nat.card Fq ^ (n * m)) := by
    intro m x
    induction m with
    | zero => simp
    | succ m ih =>
      rw [pow_succ', AlgEquiv.mul_apply, hφ_apply, ih, ← pow_mul, ← pow_add, Nat.mul_succ,
        add_comm]
  have hρ_mem (α : K' ≃ₐ[K_n] K') :
      ∀ c : k_L, algebraMap K' L' ((α.restrictScalars k_K) (algebraMap k_L K' c)) =
        algebraMap L L' (ψ α (algebraMap k_L L c)) := by
    obtain ⟨j, rfl⟩ := hφ_gen α
    intro c
    rw [map_pow, hψ_φ]
    change algebraMap K' L' ((φ ^ j) (algebraMap k_L K' c)) = _
    rw [hφ_pow, map_pow, hmap_kL, ← map_pow, ← hσ_pow]
  let ρ : (K' ≃ₐ[K_n] K') →* (L' ≃ₐ[K] L') :=
    { toFun := fun α ↦ act ⟨(α.restrictScalars k_K, ψ α), hρ_mem α⟩
      map_one' := by
        rw [← map_one act]
        congr 1
        apply Subtype.ext; apply Prod.ext
        · rfl
        · exact map_one ψ
      map_mul' := fun α₁ α₂ ↦ by
        rw [← map_mul act]
        congr 1
        apply Subtype.ext; apply Prod.ext
        · rfl
        · exact map_mul ψ α₁ α₂ }
  let L_twist : IntermediateField K L' := IntermediateField.fixedField ρ.range
  have _ : IsScalarTower Fq K L_twist := IsScalarTower.of_algebraMap_eq fun c ↦ Subtype.ext <| by
    change algebraMap Fq L' c = algebraMap K L' (algebraMap Fq K c)
    rw [← IsScalarTower.algebraMap_apply Fq K L']
  have _ : IsScalarTower Fq Fq L_twist :=
    ⟨fun a b x ↦ by simp [Algebra.smul_def, mul_assoc]⟩
  have htwist_fd_K : FiniteDimensional K L_twist := FiniteDimensional.left K L_twist L'
  have htwist_fn_Fq : IsFunctionField Fq L_twist := hK.finite_extension
  let N₁ : ℕ := ({R : Place Fq L_twist | R.degree = n}).ncard
  have hHW_qn : |(N₁ : ℝ) - (Nat.card Fq : ℝ) ^ n| ≤
      (1 + 2 * (genus (algebraicClosure Fq L) L : ℝ)) * (Nat.card Fq : ℝ) ^ ((n : ℝ) / 2) := by
    rw [← hgL_eq]
    exact chebotarev_hw_on_twist hK hn hKn_rank hKn_card hL'_ex_K' hL'_genus ρ
      (fun α c ↦ hact_K' ⟨(α.restrictScalars k_K, ψ α), hρ_mem α⟩ c) L_twist rfl
  have hfix_twist : L_twist.fixingSubgroup = ρ.range :=
    IntermediateField.fixingSubgroup_fixedField ρ.range
  have hρ_inj : Function.Injective ρ := fun α₁ α₂ h ↦ by
    have h1 : α₁.restrictScalars k_K = α₂.restrictScalars k_K :=
      congrArg (fun p ↦ p.val.1) (act.injective h)
    exact AlgEquiv.ext fun c ↦ congrFun (congrArg DFunLike.coe h1) c
  have hcard_fix : Nat.card L_twist.fixingSubgroup = d := by
    have hbij : Function.Bijective (fun α ↦ (⟨ρ α, ⟨α, rfl⟩⟩ : ρ.range)) :=
      ⟨fun _ _ h ↦ hρ_inj (congrArg Subtype.val h),
        fun ⟨_, ⟨α, hα⟩⟩ ↦ ⟨α, Subtype.ext hα⟩⟩
    rw [hfix_twist, ← Nat.card_congr (Equiv.ofBijective _ hbij),
      IsGalois.card_aut_eq_finrank K_n K', hK'_rank_Kn]
  let AllR : Set (Place Fq L_twist) := {R : Place Fq L_twist | R.degree = n}
  have hAllR_fin : AllR.Finite :=
    (Place.finite_setOf_degree_le htwist_fn_Fq n).subset fun _ h ↦ h.le
  let DivP : Set (Place Fq K) := {P : Place Fq K | P.degree ∣ n}
  have hDivP_fin : DivP.Finite :=
    (Place.finite_setOf_degree_le hK n).subset fun P hP ↦ Nat.le_of_dvd hn hP
  let fibCard : Place Fq K → ℕ :=
    fun P ↦ ({R : Place Fq L_twist | R.restrict Fq K = P ∧ R.degree = n}).ncard
  have hpart_N₁ : N₁ = ∑ P ∈ hDivP_fin.toFinset, fibCard P := by
    rw [show N₁ = hAllR_fin.toFinset.card from Set.ncard_eq_toFinset_card AllR hAllR_fin]
    have hfib := Finset.card_eq_sum_card_fiberwise
      (f := fun R : Place Fq L_twist ↦ R.restrict Fq K)
      (s := hAllR_fin.toFinset) (t := hDivP_fin.toFinset) fun R hR ↦ by
        rw [Finset.mem_coe, hDivP_fin.mem_toFinset]
        dsimp only [DivP, Set.mem_ofPred_eq]
        have hRn : R.degree = n := hAllR_fin.mem_toFinset.mp hR
        rw [← hRn, Place.degree_eq_degree_restrict_mul_relativeDegree Fq K R]
        exact dvd_mul_right _ _
    rw [hfib]
    refine Finset.sum_congr rfl fun P _ ↦ ?_
    have hP_fin : ({R : Place Fq L_twist | R.restrict Fq K = P ∧ R.degree = n}).Finite :=
      hAllR_fin.subset fun _ h ↦ h.2
    dsimp only [fibCard]
    rw [Set.ncard_eq_toFinset_card _ hP_fin]
    congr 1
    ext R
    simp only [Finset.mem_filter, Set.Finite.mem_toFinset, Set.mem_ofPred_eq, AllR]
    exact ⟨fun ⟨h1, h2⟩ ↦ ⟨h2, h1⟩, fun ⟨h1, h2⟩ ↦ ⟨h2, h1⟩⟩
  have hGood_in : ∀ P : Place Fq K, P.degree = n → P.IsUnramified (k' := Fq) (F' := L) →
      P ∈ placeFrobeniusSet Fq K L (ConjClasses.mk σ) →
      Module.finrank Fq (algebraicClosure Fq L) * fibCard P =
        n * ({g : L ≃ₐ[K] L | g * σ * g⁻¹ = σ}).ncard := fun P hP_deg hP_unram ↦ by
    rw [← hfL_eq]
    exact (chebotarev_unramified_fiber_count hK hL'_top (fun _ ↦ Iff.rfl) act hact_L hact_K' hfib_Γ
      hkL_alg σ hd_pos hfL_mul_rank φ hφ_apply ψ hψ_φ ρ hρ_mem (fun _ ↦ rfl) L_twist hfix_twist
      hcard_fix P hP_deg hP_unram).1
  have hGood_out : ∀ P : Place Fq K, P.degree = n → P.IsUnramified (k' := Fq) (F' := L) →
      P ∉ placeFrobeniusSet Fq K L (ConjClasses.mk σ) →
      Module.finrank Fq (algebraicClosure Fq L) * fibCard P = 0 := fun P hP_deg hP_unram ↦ by
    rw [← hfL_eq]
    exact (chebotarev_unramified_fiber_count hK hL'_top (fun _ ↦ Iff.rfl) act hact_L hact_K' hfib_Γ
      hkL_alg σ hd_pos hfL_mul_rank φ hφ_apply ψ hψ_φ ρ hρ_mem (fun _ ↦ rfl) L_twist hfix_twist
      hcard_fix P hP_deg hP_unram).2
  have hFiber_le : ∀ P : Place Fq K, fibCard P ≤ N * N * P.degree := fun P ↦
    chebotarev_fiber_card_le hK hex_kL hL'_top L_twist n P
  exact chebotarev_assemble_bound hK σ hn hfK_dvd fibCard N₁ hDivP_fin hpart_N₁ hHW_qn
    hGood_in hGood_out hFiber_le

private lemma chebotarev_empty_of_isAlgClosed.{u, v, w}
    {Fq : Type u} [Field Fq] [Fintype Fq]
    {K : Type v} [Field K] [Algebra Fq K] (hK : IsFunctionField Fq K)
    {L : Type w} [Field L] [Algebra Fq L] [Algebra K L] [IsScalarTower Fq K L]
    [FiniteDimensional K L] [IsGalois K L]
    (Ω : Type w) [Field Ω] [IsAlgClosed Ω]
    [Algebra Fq Ω] [Algebra K Ω] [Algebra L Ω]
    [IsScalarTower Fq K Ω] [IsScalarTower K L Ω] [IsScalarTower Fq L Ω]
    (σ : L ≃ₐ[K] L) {n : ℕ} (hn : 1 ≤ n)
    (hcomp : IsFrobeniusCompatibleAtDeg Fq K L σ (n : ℤ)) :
    |(chebotarevPlaceCount Fq K L ∅ (ConjClasses.mk σ) n : ℝ) -
      ((Module.finrank Fq (algebraicClosure Fq L) : ℝ) *
        (Nat.card (ConjClasses.carrier (ConjClasses.mk σ)) : ℝ) /
        (Module.finrank K L : ℝ)) * ((Nat.card Fq : ℝ) ^ n / (n : ℝ))| ≤
      ((Module.finrank Fq (algebraicClosure Fq L) : ℝ) *
          (1 + 2 * (genus (algebraicClosure Fq L) L : ℝ)) +
        (Module.finrank Fq (algebraicClosure Fq L) : ℝ) * (Module.finrank K L : ℝ) ^ 2 *
          ((Place.branchPlaces (k := Fq) (F := K) Fq L).ncard : ℝ) +
        (Module.finrank Fq (algebraicClosure Fq L) : ℝ) * (Module.finrank K L : ℝ) ^ 2 *
          (2 * (Module.finrank Fq (algebraicClosure Fq K) : ℝ) *
            (2 + 2 * (genus (algebraicClosure Fq K) K : ℝ)))) *
        (Nat.card Fq : ℝ) ^ ((n : ℝ) / 2) := by
  classical
  have hL : IsFunctionField Fq L := hK.finite_extension
  let k_K := algebraicClosure Fq K
  let k_L := algebraicClosure Fq L
  have _ : FiniteDimensional Fq k_K := hK.finiteDimensional_algebraicClosure
  have _ : FiniteDimensional Fq k_L := hL.finiteDimensional_algebraicClosure
  have _ : Finite k_K := Module.finite_of_finite Fq
  have _ : Finite k_L := Module.finite_of_finite Fq
  let d : ℕ := orderOf σ
  have hd_pos : 1 ≤ d := orderOf_pos σ
  have hnd_pos : 1 ≤ n * d := Nat.mul_pos hn hd_pos
  let K_n : IntermediateField Fq Ω := finiteConstSubfield Fq Ω n
  let K' : IntermediateField Fq Ω := finiteConstSubfield Fq Ω (n * d)
  have _ : Finite K_n := finite_finiteConstSubfield Fq Ω hn
  have _ : Finite K' := finite_finiteConstSubfield Fq Ω hnd_pos
  have _ : FiniteDimensional Fq K_n := finiteDimensional_finiteConstSubfield Fq Ω hn
  have _ : FiniteDimensional Fq K' := finiteDimensional_finiteConstSubfield Fq Ω hnd_pos
  have hKn_rank : Module.finrank Fq K_n = n := finrank_finiteConstSubfield Fq Ω hn
  have hK'_rank : Module.finrank Fq K' = n * d := finrank_finiteConstSubfield Fq Ω hnd_pos
  have hKn_card : Nat.card K_n = Nat.card Fq ^ n := natCard_finiteConstSubfield Fq Ω hn
  have hKn_le_K' : K_n ≤ K' := finiteConstSubfield_le_of_dvd Fq Ω (dvd_mul_right n d)
  let _ : Algebra K_n K' := (IntermediateField.inclusion hKn_le_K').toRingHom.toAlgebra
  have _ : IsScalarTower Fq K_n K' := IsScalarTower.of_algebraMap_eq fun _ ↦ Subtype.ext rfl
  have _ : IsScalarTower K_n K' Ω := IsScalarTower.of_algebraMap_eq fun _ ↦ rfl
  have _ : FiniteDimensional K_n K' := Module.Finite.of_finite
  have hK'_rank_Kn : Module.finrank K_n K' = d := by
    have h := Module.finrank_mul_finrank Fq K_n K'
    rw [hKn_rank, hK'_rank] at h
    exact Nat.eq_of_mul_eq_mul_left hn h
  have hσ_const (c : k_L) : σ c.val = c.val ^ (Nat.card Fq ^ n) := by
    have h := congrArg (fun f : k_L ≃ₐ[Fq] k_L ↦ (f c : L))
      (isFrobeniusCompatibleAtDeg_iff Fq K L σ (n : ℤ) |>.mp hcomp)
    rw [galRestrictConstantField_apply_coe, zpow_natCast] at h
    have hpow : ∀ m : ℕ, (((constantFieldFrobenius Fq L) ^ m) c : L) =
        c.val ^ (Nat.card Fq ^ m) := by
      intro m
      induction m with
      | zero => simp
      | succ k ih =>
        rw [pow_succ', AlgEquiv.mul_apply, constantFieldFrobenius_apply,
          SubmonoidClass.coe_pow, ih, ← pow_mul, pow_succ, Nat.card_eq_fintype_card]
    rwa [hpow n] at h
  have hσ_pow (m : ℕ) (c : k_L) : (σ ^ m) c.val = c.val ^ (Nat.card Fq ^ (n * m)) := by
    induction m with
    | zero => simp
    | succ k ih =>
      rw [pow_succ', AlgEquiv.mul_apply, ih, map_pow, hσ_const c, ← pow_mul, ← pow_add,
        Nat.mul_succ, add_comm]
  have hkK_to_kL (c : k_K) : algebraMap K L c.val ∈ k_L :=
    mem_algebraicClosure_iff.mpr <| by
      have halg : IsAlgebraic Fq c.val := mem_algebraicClosure_iff.mp c.property
      exact halg.algebraMap
  have hkK_mem_Kn (c : k_K) : algebraMap K Ω c.val ∈ K_n := by
    rw [mem_finiteConstSubfield_iff]
    let cL : k_L := ⟨algebraMap K L c.val, hkK_to_kL c⟩
    have hfix : σ cL.val = cL.val := σ.commutes c.val
    have hpow := (hσ_const cL).symm.trans hfix
    rw [IsScalarTower.algebraMap_apply K L Ω]
    change (algebraMap L Ω cL.val) ^ (Nat.card Fq ^ n) = algebraMap L Ω cL.val
    rw [← map_pow, hpow]
  have hkL_mem_K' (c : k_L) : algebraMap L Ω c.val ∈ K' := by
    rw [mem_finiteConstSubfield_iff]
    have hd1 : (σ ^ d) c.val = c.val := by rw [pow_orderOf_eq_one σ]; rfl
    have hpow := (hσ_pow d c).symm.trans hd1
    rw [← map_pow, hpow]
  let i_kK_kL : k_K →+* k_L :=
    { toFun := fun c ↦ ⟨algebraMap K L c.val, hkK_to_kL c⟩
      map_one' := Subtype.ext (map_one _), map_mul' := fun _ _ ↦ Subtype.ext (map_mul _ _ _)
      map_zero' := Subtype.ext (map_zero _), map_add' := fun _ _ ↦ Subtype.ext (map_add _ _ _) }
  let _ : Algebra k_K k_L := i_kK_kL.toAlgebra
  have _ : IsScalarTower Fq k_K k_L := IsScalarTower.of_algebraMap_eq fun c ↦ Subtype.ext <| by
    change algebraMap Fq L c = algebraMap K L (algebraMap Fq K c)
    rw [IsScalarTower.algebraMap_apply Fq K L]
  have _ : IsScalarTower k_K k_L L :=
    ⟨fun a b x ↦ by
      change (algebraMap K L a.val * b.val) * x = a.val • (b.val * x)
      rw [Algebra.smul_def, mul_assoc]⟩
  let i_kK_Kn : k_K →+* K_n :=
    { toFun := fun c ↦ ⟨algebraMap K Ω c.val, hkK_mem_Kn c⟩
      map_one' := Subtype.ext (map_one _), map_mul' := fun _ _ ↦ Subtype.ext (map_mul _ _ _)
      map_zero' := Subtype.ext (map_zero _), map_add' := fun _ _ ↦ Subtype.ext (map_add _ _ _) }
  let _ : Algebra k_K K_n := i_kK_Kn.toAlgebra
  have _ : IsScalarTower Fq k_K K_n := IsScalarTower.of_algebraMap_eq fun c ↦ Subtype.ext <| by
    change algebraMap Fq Ω c = algebraMap K Ω (algebraMap Fq K c)
    rw [← IsScalarTower.algebraMap_apply Fq K Ω]
  have hfK_dvd : Module.finrank Fq k_K ∣ n := by
    have _ : FiniteDimensional k_K K_n := Module.Finite.of_finite
    have h := Module.finrank_mul_finrank Fq k_K K_n
    rw [hKn_rank] at h
    exact ⟨Module.finrank k_K K_n, h.symm⟩
  let i_kL_K' : k_L →+* K' :=
    { toFun := fun c ↦ ⟨algebraMap L Ω c.val, hkL_mem_K' c⟩
      map_one' := Subtype.ext (map_one _), map_mul' := fun _ _ ↦ Subtype.ext (map_mul _ _ _)
      map_zero' := Subtype.ext (map_zero _), map_add' := fun _ _ ↦ Subtype.ext (map_add _ _ _) }
  let _ : Algebra k_L K' := i_kL_K'.toAlgebra
  let _ : Algebra k_K K' := RingHom.toAlgebra ((algebraMap K_n K').comp (algebraMap k_K K_n))
  have _ : IsScalarTower Fq k_L K' := IsScalarTower.of_algebraMap_eq fun c ↦ Subtype.ext <| by
    change algebraMap Fq Ω c = algebraMap L Ω (algebraMap Fq L c)
    rw [← IsScalarTower.algebraMap_apply Fq L Ω]
  have _ : IsScalarTower k_K K_n K' := IsScalarTower.of_algebraMap_eq fun _ ↦ rfl
  have _ : IsScalarTower k_K k_L K' := IsScalarTower.of_algebraMap_eq fun c ↦ Subtype.ext <| by
    change algebraMap K Ω c.val = algebraMap L Ω (algebraMap K L c.val)
    rw [← IsScalarTower.algebraMap_apply K L Ω]
  have _ : FiniteDimensional k_L K' := Module.Finite.of_finite
  have hfL_mul_rank : Module.finrank Fq k_L * Module.finrank k_L K' = n * d := by
    rw [Module.finrank_mul_finrank Fq k_L K', hK'_rank]
  let L' : IntermediateField L Ω := constantCompositum L K' Ω
  let _ : Algebra K' L' := constantCompositumAlgebra L K' Ω
  have _ : IsScalarTower K' L' Ω := isScalarTower_constantCompositum L K' Ω
  have _ : IsScalarTower Fq K' L' := isScalarTower_base_constantCompositum Fq L K' Ω
  have hkL_map_L' (a : k_L) : algebraMap k_L L' a = algebraMap K' L' (algebraMap k_L K' a) := by
    apply Subtype.ext
    change algebraMap L Ω a.val = algebraMap L' Ω (algebraMap K' L' (algebraMap k_L K' a))
    rw [← IsScalarTower.algebraMap_apply K' L' Ω]
    rfl
  have _ : IsScalarTower k_L K' L' :=
    ⟨fun a b x ↦ by
      rw [Algebra.smul_def, Algebra.smul_def, Algebra.smul_def, Algebra.smul_def,
        map_mul, ← hkL_map_L', mul_assoc]⟩
  let _ : Algebra K_n L' := RingHom.toAlgebra ((algebraMap K' L').comp (algebraMap K_n K'))
  have _ : IsScalarTower K_n K' L' := IsScalarTower.of_algebraMap_eq fun _ ↦ rfl
  have _ : IsScalarTower Fq K_n L' := IsScalarTower.of_algebraMap_eq fun c ↦ Subtype.ext <| by
    change algebraMap Fq Ω c = algebraMap K' Ω (algebraMap Fq K' c)
    rw [← IsScalarTower.algebraMap_apply Fq K' Ω]
  have _ : IsScalarTower Fq K L' := IsScalarTower.of_algebraMap_eq fun c ↦ Subtype.ext <| by
    change algebraMap Fq Ω c = algebraMap K Ω (algebraMap Fq K c)
    rw [← IsScalarTower.algebraMap_apply Fq K Ω]
  have hL'_top : constantCompositum L K' L' = ⊤ :=
    (constantCompositum_eq_top_iff L K' Ω L').mpr rfl
  exact chebotarev_twist_bound hK (k_K := k_K) (k_L := k_L) (K_n := K_n) (K' := K') (L' := L')
    isIntegrallyClosedIn_algebraicClosure
        (fun c ↦ c.property) rfl rfl hL'_top σ hn hKn_rank hKn_card
    hK'_rank_Kn hfK_dvd hfL_mul_rank hσ_pow fun c ↦ (hkL_map_L' c).symm

/-- **Explicit Effective Function-Field Chebotarev Density Theorem**: for any finite Galois
extension `L / K` of one-variable algebraic function fields over a finite field `Fq`, finite
excluded set `S`, `σ ∈ Gal(L / K)`, and `n ≥ 1` with `IsFrobeniusCompatibleAtDeg Fq K L σ n`,
the error term is bounded explicitly in terms of `[𝔽_L : 𝔽_q]`, `[L : K]`, the genera of `L`
and `K`, the number of branch places of `L / K`, and `|S|`. -/
public theorem effective_chebotarev_functionField_explicit.{u, v, w}
    {Fq : Type u} [Field Fq] [Fintype Fq]
    {K : Type v} [Field K] [Algebra Fq K] (hK : IsFunctionField Fq K)
    {L : Type w} [Field L] [Algebra Fq L] [Algebra K L] [IsScalarTower Fq K L]
    [FiniteDimensional K L] [IsGalois K L]
    {S : Set (Place Fq K)} (hS : S.Finite) (σ : L ≃ₐ[K] L)
    {n : ℕ} (hn : 1 ≤ n)
    (hcomp : IsFrobeniusCompatibleAtDeg Fq K L σ (n : ℤ)) :
    |(chebotarevPlaceCount Fq K L S (ConjClasses.mk σ) n : ℝ) -
      ((Module.finrank Fq (algebraicClosure Fq L) : ℝ) *
        (Nat.card (ConjClasses.carrier (ConjClasses.mk σ)) : ℝ) /
        (Module.finrank K L : ℝ)) * ((Nat.card Fq : ℝ) ^ n / (n : ℝ))| ≤
      ((Module.finrank Fq (algebraicClosure Fq L) : ℝ) *
          (1 + 2 * (genus (algebraicClosure Fq L) L : ℝ)) +
        (Module.finrank Fq (algebraicClosure Fq L) : ℝ) * (Module.finrank K L : ℝ) ^ 2 *
          ((Place.branchPlaces (k := Fq) (F := K) Fq L).ncard : ℝ) +
        (Module.finrank Fq (algebraicClosure Fq L) : ℝ) * (Module.finrank K L : ℝ) ^ 2 *
          (2 * (Module.finrank Fq (algebraicClosure Fq K) : ℝ) *
            (2 + 2 * (genus (algebraicClosure Fq K) K : ℝ))) +
        (S.ncard : ℝ)) *
        (Nat.card Fq : ℝ) ^ ((n : ℝ) / 2) := by
  have hq1 : (1 : ℝ) ≤ (Nat.card Fq : ℝ) := by
    exact_mod_cast (Finite.one_lt_card (α := Fq)).le
  have hqhalf1 : (1 : ℝ) ≤ (Nat.card Fq : ℝ) ^ ((n : ℝ) / 2) :=
    Real.one_le_rpow hq1 (by positivity)
  have hshift :
      |(chebotarevPlaceCount Fq K L S (ConjClasses.mk σ) n : ℝ) -
        (chebotarevPlaceCount Fq K L ∅ (ConjClasses.mk σ) n : ℝ)| ≤
        (S.ncard : ℝ) * (Nat.card Fq : ℝ) ^ ((n : ℝ) / 2) := by
    have hsd : symmDiff S (∅ : Set (Place Fq K)) = S := by simp
    have h1 := abs_chebotarevPlaceCount_sub_le_ncard hK (S₁ := S) (S₂ := ∅)
      (by rwa [hsd]) (ConjClasses.mk σ) n
    rw [hsd] at h1
    exact h1.trans (le_mul_of_one_le_right (Nat.cast_nonneg _) hqhalf1)
  have hmain := chebotarev_empty_of_isAlgClosed hK (AlgebraicClosure L) σ hn hcomp
  exact (abs_sub_le _ _ _).trans ((add_le_add hshift hmain).trans_eq (by ring))

/-- **Effective Function-Field Chebotarev Density Theorem**: for any finite Galois extension
`L / K` of one-variable algebraic function fields over a finite field `Fq`, finite excluded set
`S`, and `σ ∈ Gal(L / K)`, there exists a constant `C ≥ 0` such that for all `n ≥ 1` with
`IsFrobeniusCompatibleAtDeg Fq K L σ n`,
`|chebotarevPlaceCount Fq K L S (ConjClasses.mk σ) n`
`  - ([𝔽_L : 𝔽_q] |C_σ| / [L : K]) (q^n / n)| ≤ C q^{n/2}`. -/
public theorem effective_chebotarev_functionField.{u, v, w}
    {Fq : Type u} [Field Fq] [Fintype Fq]
    {K : Type v} [Field K] [Algebra Fq K] (hK : IsFunctionField Fq K)
    {L : Type w} [Field L] [Algebra Fq L] [Algebra K L] [IsScalarTower Fq K L]
    [FiniteDimensional K L] [IsGalois K L]
    {S : Set (Place Fq K)} (hS : S.Finite) (σ : L ≃ₐ[K] L) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ n : ℕ, 1 ≤ n →
      IsFrobeniusCompatibleAtDeg Fq K L σ (n : ℤ) →
      |(chebotarevPlaceCount Fq K L S (ConjClasses.mk σ) n : ℝ) -
        ((Module.finrank Fq (algebraicClosure Fq L) : ℝ) *
          (Nat.card (ConjClasses.carrier (ConjClasses.mk σ)) : ℝ) /
          (Module.finrank K L : ℝ)) * ((Nat.card Fq : ℝ) ^ n / (n : ℝ))| ≤
        C * (Nat.card Fq : ℝ) ^ ((n : ℝ) / 2) :=
  ⟨_, by positivity, fun _ hn hcomp ↦
    effective_chebotarev_functionField_explicit hK hS σ hn hcomp⟩

end EffectiveChebotarev

end TauCeti.FunctionField
