/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import PaperLib.LinearAlgebra.JordanNormalForm.Real

import PaperLib.LinearAlgebra.JordanNormalForm.Decomposition
import Mathlib.Analysis.Complex.Basic
import Mathlib.Analysis.Complex.Polynomial.Basic
import Mathlib.LinearAlgebra.Eigenspace.Triangularizable
import Mathlib.LinearAlgebra.Matrix.ToLin
import TauCeti.LinearAlgebra.End.JordanChain.Basic

/-!
# Existence of the Real Jordan Normal Form

This module proves the existence of the real Jordan normal form for arbitrary square real
matrices: every `n × n` matrix `A : Matrix (Fin n) (Fin n) ℝ` is similar over `ℝ` to a
`Matrix.realJordanNormalMatrix r lam s α β hsum` with strictly positive block sizes `r i > 0`,
`s j > 0` and strictly positive imaginary parts `β j > 0`.

## Main declarations

* `Matrix.exists_isSimilar_realJordanNormalMatrix`: every `n × n` real matrix is similar over `ℝ`
  to a real Jordan normal matrix with positive block sizes and positive imaginary parts.

## References

* Balázs Szegedy, Domonkos Czifra, Péter Kőrösi-Szabó, *Dynamic Memory Based Adaptive
  Optimization*, arXiv:2402.15262 (2024) (source licensed under CC BY 4.0).
-/

open Finset

namespace Matrix

section RealExistence

private def embedRealVec {n : ℕ} : (Fin n → ℝ) →ₗ[ℝ] (Fin n → ℂ) where
  toFun v k := (v k : ℂ)
  map_add' _ _ := funext fun _ ↦ Complex.ofReal_add _ _
  map_smul' _ _ := funext fun _ ↦ Complex.ofReal_mul _ _

private theorem embedRealVec_injective {n : ℕ} :
    Function.Injective (embedRealVec (n := n)) := by
  intro v w h
  ext k
  exact Complex.ofReal_inj.mp (congrFun h k)

private def reVec {n : ℕ} : (Fin n → ℂ) →ₗ[ℝ] (Fin n → ℝ) where
  toFun u k := (u k).re
  map_add' _ _ := rfl
  map_smul' c u := funext fun k ↦ by
    change ((c : ℂ) * u k).re = c * (u k).re
    simp

private def negImVec {n : ℕ} : (Fin n → ℂ) →ₗ[ℝ] (Fin n → ℝ) where
  toFun u k := -(u k).im
  map_add' _ _ := funext fun _ ↦ neg_add _ _
  map_smul' c u := funext fun k ↦ by
    change -((c : ℂ) * u k).im = c * -(u k).im
    simp

private def conjVec {n : ℕ} (u : Fin n → ℂ) : Fin n → ℂ :=
  fun k ↦ star (u k)

private theorem conjVec_conjVec {n : ℕ} (u : Fin n → ℂ) : conjVec (conjVec u) = u :=
  funext fun k ↦ star_star (u k)

private theorem embedRealVec_re_negIm {n : ℕ} (p q : ℝ) (u : Fin n → ℂ) :
    p • embedRealVec (reVec u) + q • embedRealVec (negImVec u) =
      (((p : ℂ) + Complex.I * (q : ℂ)) / 2) • u +
        (((p : ℂ) - Complex.I * (q : ℂ)) / 2) • conjVec u := by
  ext k
  simp only [Pi.add_apply, Pi.smul_apply, embedRealVec, reVec, negImVec, conjVec,
    LinearMap.coe_mk, AddHom.coe_mk, Complex.real_smul, smul_eq_mul, Complex.star_def]
  apply Complex.ext
  · simp [Complex.add_re, Complex.sub_re, Complex.mul_re, Complex.conj_re, Complex.conj_im,
      Complex.I_re, Complex.I_im, Complex.ofReal_re, Complex.ofReal_im]
    ring
  · simp [Complex.add_im, Complex.sub_im, Complex.mul_im, Complex.conj_re, Complex.conj_im,
      Complex.I_re, Complex.I_im, Complex.ofReal_re, Complex.ofReal_im]
    ring

private theorem fC_embedRealVec {n : ℕ} (A : Matrix (Fin n) (Fin n) ℝ) (v : Fin n → ℝ) :
    (A.map (algebraMap ℝ ℂ)).mulVecLin (embedRealVec v) = embedRealVec (A.mulVecLin v) := by
  ext i
  simp [Matrix.mulVec, dotProduct, embedRealVec, Complex.ofReal_sum]

private theorem reVec_fC {n : ℕ} (A : Matrix (Fin n) (Fin n) ℝ) (u : Fin n → ℂ) :
    reVec ((A.map (algebraMap ℝ ℂ)).mulVecLin u) = A.mulVecLin (reVec u) := by
  ext i
  simp [Matrix.mulVec, dotProduct, reVec, Complex.re_sum]

private theorem negImVec_fC {n : ℕ} (A : Matrix (Fin n) (Fin n) ℝ) (u : Fin n → ℂ) :
    negImVec ((A.map (algebraMap ℝ ℂ)).mulVecLin u) = A.mulVecLin (negImVec u) := by
  ext i
  simp [Matrix.mulVec, dotProduct, negImVec, Complex.im_sum, Finset.sum_neg_distrib]

private theorem conjVec_fC {n : ℕ} (A : Matrix (Fin n) (Fin n) ℝ) (u : Fin n → ℂ) :
    (A.map (algebraMap ℝ ℂ)).mulVecLin (conjVec u) =
      conjVec ((A.map (algebraMap ℝ ℂ)).mulVecLin u) := by
  ext i
  simp [Matrix.mulVec, dotProduct, conjVec]

private theorem reVec_smul_add {n : ℕ} (γ : ℂ) (u w : Fin n → ℂ) :
    reVec (γ • u + w) = γ.re • reVec u + γ.im • negImVec u + reVec w := by
  ext k
  simp only [reVec, negImVec, LinearMap.coe_mk, AddHom.coe_mk, Pi.add_apply, Pi.smul_apply,
    smul_eq_mul, Complex.add_re, Complex.mul_re]
  ring

private theorem negImVec_smul_add {n : ℕ} (γ : ℂ) (u w : Fin n → ℂ) :
    negImVec (γ • u + w) = (-γ.im) • reVec u + γ.re • negImVec u + negImVec w := by
  ext k
  simp only [reVec, negImVec, LinearMap.coe_mk, AddHom.coe_mk, Pi.add_apply, Pi.smul_apply,
    smul_eq_mul, Complex.add_im, Complex.mul_im]
  ring

private theorem fC_sub_ofReal_pow_embed {n : ℕ} (A : Matrix (Fin n) (Fin n) ℝ) (μ : ℝ)
    (m : ℕ) (v : Fin n → ℝ) :
    (((A.map (algebraMap ℝ ℂ)).mulVecLin - (μ : ℂ) • 1) ^ m) (embedRealVec v) =
      embedRealVec (((A.mulVecLin - μ • 1) ^ m) v) := by
  induction m with
  | zero => rfl
  | succ m ih =>
    rw [pow_succ', pow_succ', mul_apply_eq_comp, mul_apply_eq_comp, ih]
    simp only [LinearMap.sub_apply, LinearMap.smul_apply, one_apply_eq_self,
      fC_embedRealVec, map_sub]
    congr 1
    ext k
    simp [embedRealVec]

private theorem reVec_fC_sub_ofReal_pow {n : ℕ} (A : Matrix (Fin n) (Fin n) ℝ) (μ : ℝ)
    (m : ℕ) (u : Fin n → ℂ) :
    reVec ((((A.map (algebraMap ℝ ℂ)).mulVecLin - (μ : ℂ) • 1) ^ m) u) =
      ((A.mulVecLin - μ • 1) ^ m) (reVec u) := by
  induction m with
  | zero => rfl
  | succ m ih =>
    rw [pow_succ', pow_succ', mul_apply_eq_comp, mul_apply_eq_comp, ← ih]
    simp only [LinearMap.sub_apply, LinearMap.smul_apply, one_apply_eq_self, map_sub, reVec_fC]
    congr 1
    ext k
    simp [reVec]

private theorem negImVec_fC_sub_ofReal_pow {n : ℕ} (A : Matrix (Fin n) (Fin n) ℝ) (μ : ℝ)
    (m : ℕ) (u : Fin n → ℂ) :
    negImVec ((((A.map (algebraMap ℝ ℂ)).mulVecLin - (μ : ℂ) • 1) ^ m) u) =
      ((A.mulVecLin - μ • 1) ^ m) (negImVec u) := by
  induction m with
  | zero => rfl
  | succ m ih =>
    rw [pow_succ', pow_succ', mul_apply_eq_comp, mul_apply_eq_comp, ← ih]
    simp only [LinearMap.sub_apply, LinearMap.smul_apply, one_apply_eq_self, map_sub,
      negImVec_fC]
    congr 1
    ext k
    simp [negImVec]

private theorem fC_sub_star_pow_conj {n : ℕ} (A : Matrix (Fin n) (Fin n) ℝ) (γ : ℂ)
    (m : ℕ) (u : Fin n → ℂ) :
    (((A.map (algebraMap ℝ ℂ)).mulVecLin - (star γ) • 1) ^ m) (conjVec u) =
      conjVec ((((A.map (algebraMap ℝ ℂ)).mulVecLin - γ • 1) ^ m) u) := by
  induction m with
  | zero => rfl
  | succ m ih =>
    have hstep (w : Fin n → ℂ) :
        (((A.map (algebraMap ℝ ℂ)).mulVecLin - (star γ) • 1) (conjVec w)) =
          conjVec (((A.map (algebraMap ℝ ℂ)).mulVecLin - γ • 1) w) := by
      ext k
      have hf := congrFun (conjVec_fC A w) k
      simp only [LinearMap.sub_apply, LinearMap.smul_apply, one_apply_eq_self, Pi.sub_apply,
        Pi.smul_apply, smul_eq_mul]
      rw [hf]
      simp [conjVec, sub_eq_add_neg]
    rw [pow_succ', pow_succ', mul_apply_eq_comp, mul_apply_eq_comp, ih, hstep]

private theorem mem_maxGenEigenspace_ofReal_iff {n : ℕ} (A : Matrix (Fin n) (Fin n) ℝ) (μ : ℝ)
    (v : Fin n → ℝ) :
    embedRealVec v ∈
        Module.End.maxGenEigenspace (A.map (algebraMap ℝ ℂ)).mulVecLin (μ : ℂ) ↔
      v ∈ Module.End.maxGenEigenspace A.mulVecLin μ := by
  simp only [Module.End.mem_maxGenEigenspace]
  constructor
  · rintro ⟨m, hm⟩
    refine ⟨m, ?_⟩
    have hre := congrArg reVec hm
    rw [reVec_fC_sub_ofReal_pow, map_zero] at hre
    have hrv : reVec (embedRealVec v) = v := by ext k; simp [reVec, embedRealVec]
    rwa [hrv] at hre
  · rintro ⟨m, hm⟩
    exact ⟨m, by rw [fC_sub_ofReal_pow_embed, hm, map_zero]⟩

private theorem mem_maxGenEigenspace_star_iff {n : ℕ} (A : Matrix (Fin n) (Fin n) ℝ) (γ : ℂ)
    (u : Fin n → ℂ) :
    conjVec u ∈ Module.End.maxGenEigenspace (A.map (algebraMap ℝ ℂ)).mulVecLin (star γ) ↔
      u ∈ Module.End.maxGenEigenspace (A.map (algebraMap ℝ ℂ)).mulVecLin γ := by
  simp only [Module.End.mem_maxGenEigenspace]
  constructor
  · rintro ⟨m, hm⟩
    refine ⟨m, ?_⟩
    rw [fC_sub_star_pow_conj] at hm
    have hc := congrArg conjVec hm
    rw [conjVec_conjVec] at hc
    exact hc.trans (funext fun _ ↦ star_zero _)
  · rintro ⟨m, hm⟩
    refine ⟨m, ?_⟩
    rw [fC_sub_star_pow_conj, hm]
    exact funext fun _ ↦ star_zero _

private theorem finrank_maxGenEigenspace_ofReal {n : ℕ} (A : Matrix (Fin n) (Fin n) ℝ) (μ : ℝ) :
    Module.finrank ℂ (Module.End.maxGenEigenspace (A.map (algebraMap ℝ ℂ)).mulVecLin (μ : ℂ)) =
      Module.finrank ℝ (Module.End.maxGenEigenspace A.mulVecLin μ) := by
  let W_r := Module.End.maxGenEigenspace A.mulVecLin μ
  let W_c := Module.End.maxGenEigenspace (A.map (algebraMap ℝ ℂ)).mulVecLin (μ : ℂ)
  let b := Module.finBasis ℝ W_r
  let v : Fin (Module.finrank ℝ W_r) → W_c := fun i ↦
    ⟨embedRealVec (b i : Fin n → ℝ), (mem_maxGenEigenspace_ofReal_iff A μ (b i)).mpr (b i).property⟩
  have hv_ind : LinearIndependent ℂ v := by
    refine Fintype.linearIndependent_iff.mpr fun c hc i ↦ ?_
    have hc' : ∑ j, c j • embedRealVec (b j : Fin n → ℝ) = 0 := by
      simpa [v, Submodule.coe_sum, Submodule.coe_smul] using congrArg Subtype.val hc
    have hre : ∑ j, (c j).re • (b j : Fin n → ℝ) = 0 := by
      have h1 := congrArg reVec hc'
      rw [map_sum, map_zero] at h1
      convert h1 using 2 with j _
      ext k
      simp [reVec, embedRealVec]
    have him : ∑ j, (c j).im • (b j : Fin n → ℝ) = 0 := by
      have h1 := congrArg negImVec hc'
      rw [map_sum, map_zero] at h1
      have h2 : ∑ j, (c j).im • (b j : Fin n → ℝ) = -∑ j, negImVec (c j • embedRealVec (b j)) := by
        rw [← Finset.sum_neg_distrib]
        refine Finset.sum_congr rfl fun j _ ↦ ?_
        ext k
        simp [negImVec, embedRealVec]
      rw [h2, h1, neg_zero]
    exact Complex.ext
      (Fintype.linearIndependent_iff.mp b.linearIndependent (fun j ↦ (c j).re)
        (Subtype.ext (by simpa [Submodule.coe_sum, Submodule.coe_smul] using hre)) i)
      (Fintype.linearIndependent_iff.mp b.linearIndependent (fun j ↦ (c j).im)
        (Subtype.ext (by simpa [Submodule.coe_sum, Submodule.coe_smul] using him)) i)
  have hv_span : ⊤ ≤ Submodule.span ℂ (Set.range v) := by
    rintro ⟨u, hu⟩ _
    obtain ⟨m, hm⟩ := (Module.End.mem_maxGenEigenspace _ _ _).mp hu
    have hre_mem : reVec u ∈ W_r :=
      (Module.End.mem_maxGenEigenspace _ _ _).mpr
        ⟨m, by rw [← reVec_fC_sub_ofReal_pow, hm, map_zero]⟩
    have him_mem : negImVec u ∈ W_r :=
      (Module.End.mem_maxGenEigenspace _ _ _).mpr
        ⟨m, by rw [← negImVec_fC_sub_ofReal_pow, hm, map_zero]⟩
    have hu_eq :
        (⟨u, hu⟩ : W_c) =
          ∑ j, (b.repr ⟨reVec u, hre_mem⟩ j : ℂ) • v j -
            Complex.I • ∑ j, (b.repr ⟨negImVec u, him_mem⟩ j : ℂ) • v j := by
      apply Subtype.ext
      have hk1 := congrArg Subtype.val (b.sum_repr ⟨reVec u, hre_mem⟩)
      have hk2 := congrArg Subtype.val (b.sum_repr ⟨negImVec u, him_mem⟩)
      ext k
      have hk1' := congrFun hk1 k
      have hk2' := congrFun hk2 k
      simp only [Submodule.coe_sum, Submodule.coe_smul, Finset.sum_apply, Pi.smul_apply,
        smul_eq_mul] at hk1' hk2'
      simp only [Submodule.coe_sub, Submodule.coe_sum, Submodule.coe_smul, Pi.sub_apply,
        Pi.smul_apply, Finset.sum_apply, smul_eq_mul, v, embedRealVec, LinearMap.coe_mk,
        AddHom.coe_mk]
      simp_rw [← Complex.ofReal_mul, ← Complex.ofReal_sum]
      rw [hk1', hk2']
      simp only [reVec, negImVec, LinearMap.coe_mk, AddHom.coe_mk, Complex.ofReal_neg, mul_neg,
        sub_neg_eq_add]
      rw [mul_comm Complex.I]
      exact (Complex.re_add_im (u k)).symm
    rw [hu_eq]
    exact Submodule.sub_mem _
      (Submodule.sum_mem _ fun j _ ↦ Submodule.smul_mem _ _ (Submodule.subset_span ⟨j, rfl⟩))
      (Submodule.smul_mem _ _
        (Submodule.sum_mem _ fun j _ ↦ Submodule.smul_mem _ _ (Submodule.subset_span ⟨j, rfl⟩)))
  let bc : Module.Basis (Fin (Module.finrank ℝ W_r)) ℂ W_c := Module.Basis.mk hv_ind hv_span
  exact (Module.finrank_eq_card_basis bc).trans (Fintype.card_fin _)

private theorem finrank_maxGenEigenspace_star {n : ℕ} (A : Matrix (Fin n) (Fin n) ℝ) (γ : ℂ) :
    Module.finrank ℂ (Module.End.maxGenEigenspace (A.map (algebraMap ℝ ℂ)).mulVecLin (star γ)) =
      Module.finrank ℂ (Module.End.maxGenEigenspace (A.map (algebraMap ℝ ℂ)).mulVecLin γ) := by
  let W₁ := Module.End.maxGenEigenspace (A.map (algebraMap ℝ ℂ)).mulVecLin γ
  let W₂ := Module.End.maxGenEigenspace (A.map (algebraMap ℝ ℂ)).mulVecLin (star γ)
  let b := Module.finBasis ℂ W₁
  let v : Fin (Module.finrank ℂ W₁) → W₂ := fun i ↦
    ⟨conjVec (b i : Fin n → ℂ), (mem_maxGenEigenspace_star_iff A γ (b i)).mpr (b i).property⟩
  have hv_ind : LinearIndependent ℂ v := by
    refine Fintype.linearIndependent_iff.mpr fun c hc i ↦ ?_
    have hc' : ∑ j, c j • conjVec (b j : Fin n → ℂ) = 0 := by
      simpa [v, Submodule.coe_sum, Submodule.coe_smul] using congrArg Subtype.val hc
    have hconj : ∑ j, star (c j) • (b j : Fin n → ℂ) = 0 := by
      have h1 := congrArg conjVec hc'
      ext k
      have hk := congrFun h1 k
      simp only [conjVec, Finset.sum_apply, Pi.smul_apply, smul_eq_mul, star_sum, star_mul',
        star_star, Pi.zero_apply, star_zero] at hk ⊢
      exact hk
    exact star_eq_zero.mp (Fintype.linearIndependent_iff.mp b.linearIndependent
      (fun j ↦ star (c j))
      (Subtype.ext (by simpa [Submodule.coe_sum, Submodule.coe_smul] using hconj)) i)
  have hv_span : ⊤ ≤ Submodule.span ℂ (Set.range v) := by
    rintro ⟨u, hu⟩ _
    have hcu : conjVec u ∈ W₁ := by
      have h := (mem_maxGenEigenspace_star_iff A (star γ) u).mpr
      rw [star_star] at h
      exact h hu
    have hu_eq : (⟨u, hu⟩ : W₂) = ∑ j, star (b.repr ⟨conjVec u, hcu⟩ j) • v j := by
      apply Subtype.ext
      ext k
      have hk := congrFun (congrArg Subtype.val (b.sum_repr ⟨conjVec u, hcu⟩)) k
      simp only [Submodule.coe_sum, Submodule.coe_smul, Finset.sum_apply, Pi.smul_apply,
        smul_eq_mul, conjVec] at hk
      have hk' := congrArg star hk
      simp only [star_sum, star_mul', star_star] at hk'
      simpa [Submodule.coe_sum, Submodule.coe_smul, Finset.sum_apply, Pi.smul_apply, smul_eq_mul,
        v, conjVec] using hk'.symm
    rw [hu_eq]
    exact Submodule.sum_mem _ fun j _ ↦ Submodule.smul_mem _ _ (Submodule.subset_span ⟨j, rfl⟩)
  let bc : Module.Basis (Fin (Module.finrank ℂ W₁)) ℂ W₂ := Module.Basis.mk hv_ind hv_span
  exact (Module.finrank_eq_card_basis bc).trans (Fintype.card_fin _)

private theorem complexRealJordanBlock_col_sum {R : Type*} [Ring R]
    (s : ℕ) (α β : R) (t₂ : Fin (2 * s)) :
    ∑ t₁ : Fin (2 * s),
        complexRealJordanBlock s α β t₁ t₂ • (Pi.single t₁ (1 : R) : Fin (2 * s) → R) =
      let m₂ : ℕ := (t₂ : ℕ) / 2
      if (t₂ : ℕ) % 2 = 0 then
        α • Pi.single ⟨2 * m₂, by have := t₂.isLt; omega⟩ 1 +
          β • Pi.single ⟨2 * m₂ + 1, by have := t₂.isLt; omega⟩ 1 +
          if hm : 0 < m₂ then Pi.single ⟨2 * (m₂ - 1), by have := t₂.isLt; omega⟩ 1 else 0
      else
        (-β) • Pi.single ⟨2 * m₂, by have := t₂.isLt; omega⟩ 1 +
          α • Pi.single ⟨2 * m₂ + 1, by have := t₂.isLt; omega⟩ 1 +
          if hm : 0 < m₂ then Pi.single ⟨2 * (m₂ - 1) + 1, by have := t₂.isLt; omega⟩ 1 else 0 := by
  ext t₁
  simp only [Finset.sum_apply, Pi.add_apply, Pi.smul_apply,
    apply_dite (fun f : Fin (2 * s) → R ↦ f t₁), apply_ite (fun f : Fin (2 * s) → R ↦ f t₁),
    Pi.single_apply, smul_eq_mul, mul_ite, mul_one, mul_zero, Finset.sum_ite_eq, Finset.mem_univ,
    ↓reduceIte]
  simp only [Fin.ext_iff]
  have ht1 : (t₁ : ℕ) < 2 * s := t₁.isLt
  have ht2 : (t₂ : ℕ) < 2 * s := t₂.isLt
  rw [complexRealJordanBlock_apply]
  simp (config := { zeta := true }) only [complexRealRotationBlock_apply, Fin.ext_iff, Fin.val_zero]
  split_ifs <;> (try simp only [Pi.zero_apply, add_zero, zero_add]) <;> exfalso <;> omega

private noncomputable def realGenEigenspaceSubmodule {n : ℕ} (A : Matrix (Fin n) (Fin n) ℝ) :
    Submodule ℝ (Fin n → ℝ) :=
  ⨆ μ ∈ (Submodule.finite_ne_bot_of_iSupIndep
    (Module.End.independent_maxGenEigenspace A.mulVecLin)).toFinset,
    Module.End.maxGenEigenspace A.mulVecLin μ

private theorem finrank_realGenEigenspaceSubmodule {n : ℕ} (A : Matrix (Fin n) (Fin n) ℝ) :
    Module.finrank ℝ (realGenEigenspaceSubmodule A) =
      ∑ μ ∈ (Submodule.finite_ne_bot_of_iSupIndep
          (Module.End.independent_maxGenEigenspace A.mulVecLin)).toFinset,
        Module.finrank ℝ (Module.End.maxGenEigenspace A.mulVecLin μ) := by
  classical
  let Vr := realGenEigenspaceSubmodule A
  change Module.finrank ℝ Vr = _
  have hVr_eq : Vr = ⨆ μ ∈ (Submodule.finite_ne_bot_of_iSupIndep
      (Module.End.independent_maxGenEigenspace A.mulVecLin)).toFinset,
      Module.End.maxGenEigenspace A.mulVecLin μ := rfl
  generalize (Submodule.finite_ne_bot_of_iSupIndep
    (Module.End.independent_maxGenEigenspace A.mulVecLin)).toFinset = FR at hVr_eq ⊢
  let W : FR → Submodule ℝ Vr := fun μ ↦
    (Module.End.maxGenEigenspace A.mulVecLin μ.val).comap Vr.subtype
  have hW_indep : iSupIndep W := by
    rw [iSupIndep_def]
    intro μ
    rw [Submodule.disjoint_def]
    intro x hx1 hx2
    have hx1' : (x : Fin n → ℝ) ∈ Module.End.maxGenEigenspace A.mulVecLin μ.val := hx1
    have hx2' : (x : Fin n → ℝ) ∈ ⨆ (j : FR) (_ : j ≠ μ),
        Module.End.maxGenEigenspace A.mulVecLin j.val := by
      have hmap : Submodule.map Vr.subtype (⨆ (j : FR) (_ : j ≠ μ), W j) ≤
          ⨆ (j : FR) (_ : j ≠ μ), Module.End.maxGenEigenspace A.mulVecLin j.val := by
        rw [Submodule.map_iSup]
        refine iSup_le fun j ↦ ?_
        rw [Submodule.map_iSup]
        refine iSup_le fun hj ↦ ?_
        exact (Submodule.map_comap_le _ _).trans
          (le_iSup_of_le j
            (le_iSup (fun _ : j ≠ μ ↦ Module.End.maxGenEigenspace A.mulVecLin j.val) hj))
      exact hmap ⟨x, hx2, rfl⟩
    have hdisj := iSupIndep_def.mp ((Module.End.independent_maxGenEigenspace A.mulVecLin).comp
      Subtype.coe_injective) μ
    exact Subtype.ext ((Submodule.disjoint_def.mp hdisj) (x : Fin n → ℝ) hx1' hx2')
  have hW_top : ⨆ μ : FR, W μ = ⊤ := by
    rw [eq_top_iff]
    rintro ⟨x, hx⟩ _
    have hx_le : x ∈ ⨆ μ : FR, (W μ).map Vr.subtype := by
      have hsub : Vr ≤ ⨆ μ : FR, (W μ).map Vr.subtype := by
        conv_lhs => rw [hVr_eq]
        refine iSup_le fun μ ↦ iSup_le fun hμ y hy ↦ ?_
        have hyVr : y ∈ Vr := by
          rw [hVr_eq]
          exact le_iSup₂ (f := fun μ _ ↦ Module.End.maxGenEigenspace A.mulVecLin μ) μ hμ hy
        exact Submodule.mem_iSup_of_mem ⟨μ, hμ⟩ ⟨⟨y, hyVr⟩, hy, rfl⟩
      exact hsub hx
    rw [← Submodule.map_iSup] at hx_le
    rcases hx_le with ⟨z, hz, hzx⟩
    have hzx' : z = ⟨x, hx⟩ := Subtype.ext hzx
    rwa [← hzx']
  let eFR := hW_indep.linearEquiv hW_top
  let ePi : (∀ μ : FR, W μ) ≃ₗ[ℝ] (Π₀ μ : FR, W μ) :=
    { toFun := DFinsupp.equivFunOnFintype.symm
      invFun := DFinsupp.equivFunOnFintype
      left_inv := DFinsupp.equivFunOnFintype.right_inv
      right_inv := DFinsupp.equivFunOnFintype.left_inv
      map_add' := fun _ _ ↦ by ext; rfl
      map_smul' := fun _ _ ↦ by ext; rfl }
  have hfr := (ePi.trans eFR).finrank_eq
  rw [Module.finrank_pi_fintype] at hfr
  rw [← hfr,
    ← Finset.sum_coe_sort FR (fun μ ↦ Module.finrank ℝ (Module.End.maxGenEigenspace A.mulVecLin μ))]
  refine Finset.sum_congr rfl fun μ _ ↦ ?_
  have hle : Module.End.maxGenEigenspace A.mulVecLin μ.val ≤ Vr.subtype.range := by
    rw [Submodule.range_subtype, hVr_eq]
    exact le_iSup₂ (f := fun μ _ ↦ Module.End.maxGenEigenspace A.mulVecLin μ) μ.val μ.property
  have hmap : (W μ).map Vr.subtype = Module.End.maxGenEigenspace A.mulVecLin μ.val :=
    Submodule.map_comap_eq_of_le hle
  rw [← hmap]
  exact ((W μ).equivMapOfInjective Vr.subtype Subtype.val_injective).finrank_eq

private theorem exists_realGenEigenspace_jordanBasis {n : ℕ} (A : Matrix (Fin n) (Fin n) ℝ) :
    let Vr := realGenEigenspaceSubmodule A
    let nr := Module.finrank ℝ Vr
    ∃ (p_r : ℕ) (r : Fin p_r → ℕ) (lam : Fin p_r → ℝ) (hsum_r : ∑ i, r i = nr)
      (br : Module.Basis (Fin nr) ℝ Vr),
      (∀ i, 0 < r i) ∧
        ∀ a₂ : Fin nr,
          A.mulVecLin (br a₂ : Fin n → ℝ) =
            ∑ a : Fin nr, jordanNormalMatrix r lam hsum_r a a₂ • (br a : Fin n → ℝ) := by
  classical
  intro Vr nr
  let f : Module.End ℝ (Fin n → ℝ) := A.mulVecLin
  have hVr_map : Set.MapsTo f Vr Vr := by
    have hle : Submodule.map f Vr ≤ Vr := by
      dsimp only [Vr]
      unfold realGenEigenspaceSubmodule
      generalize (Submodule.finite_ne_bot_of_iSupIndep
        (Module.End.independent_maxGenEigenspace A.mulVecLin)).toFinset = FR
      rw [Submodule.map_iSup]
      refine iSup_le fun μ ↦ ?_
      rw [Submodule.map_iSup]
      refine iSup_le fun hμ ↦ ?_
      have hinv : Submodule.map f (Module.End.maxGenEigenspace f μ) ≤
          Module.End.maxGenEigenspace f μ := by
        rintro _ ⟨y, hy, rfl⟩
        exact Module.End.mapsTo_maxGenEigenspace_of_comm (Commute.refl f) μ hy
      exact hinv.trans (le_iSup₂ (f := fun μ _ ↦ Module.End.maxGenEigenspace f μ) μ hμ)
    exact fun _ hx ↦ hle ⟨_, hx, rfl⟩
  let fr : Module.End ℝ Vr := f.restrict hVr_map
  have hfr_top : ⨆ μ : ℝ, Module.End.maxGenEigenspace fr μ = ⊤ := by
    rw [eq_top_iff]
    rintro ⟨x, hx⟩ _
    have hx_le : x ∈ ⨆ μ : ℝ, (Module.End.maxGenEigenspace fr μ).map Vr.subtype := by
      have hsub : Vr ≤ ⨆ μ : ℝ, (Module.End.maxGenEigenspace fr μ).map Vr.subtype := by
        refine iSup_le fun μ ↦ iSup_le fun hμ y hy ↦ ?_
        have hyVr : y ∈ Vr := le_iSup₂ (f := fun μ _ ↦ Module.End.maxGenEigenspace f μ) μ hμ hy
        have hy_fr : (⟨y, hyVr⟩ : Vr) ∈ Module.End.maxGenEigenspace fr μ := by
          simp only [Module.End.mem_maxGenEigenspace] at hy ⊢
          obtain ⟨m, hm⟩ := hy
          refine ⟨m, Subtype.ext ?_⟩
          have hsub_pow : ∀ k : ℕ, (((fr - μ • 1) ^ k) ⟨y, hyVr⟩ : Fin n → ℝ) =
              ((f - μ • 1) ^ k) y := fun k ↦ by
            induction k with
            | zero => rfl
            | succ k ih =>
              rw [pow_succ', pow_succ', mul_apply_eq_comp, mul_apply_eq_comp]
              change f (((fr - μ • 1) ^ k) ⟨y, hyVr⟩ : Fin n → ℝ) -
                μ • (((fr - μ • 1) ^ k) ⟨y, hyVr⟩ : Fin n → ℝ) =
                f (((f - μ • 1) ^ k) y) - μ • (((f - μ • 1) ^ k) y)
              rw [ih]
          rw [hsub_pow m, hm]
          rfl
        exact Submodule.mem_iSup_of_mem μ ⟨⟨y, hyVr⟩, hy_fr, rfl⟩
      exact hsub hx
    rw [← Submodule.map_iSup] at hx_le
    rcases hx_le with ⟨z, hz, hzx⟩
    have hzx' : z = ⟨x, hx⟩ := Subtype.ext hzx
    rwa [← hzx']
  let bVr : Module.Basis (Fin nr) ℝ Vr := Module.finBasis ℝ Vr
  let Mr : Matrix (Fin nr) (Fin nr) ℝ := LinearMap.toMatrix bVr bVr fr
  have hMr_split :
      ⨆ μ : ℝ, Module.End.maxGenEigenspace (Mr.mulVecLin : Module.End ℝ (Fin nr → ℝ)) μ = ⊤ := by
    rw [eq_top_iff]
    intro w _
    let v : Vr := bVr.equivFun.symm w
    have hv : v ∈ ⨆ μ : ℝ, Module.End.maxGenEigenspace fr μ := by rw [hfr_top]; trivial
    have hcomm : ∀ z : Vr,
        (Mr.mulVecLin : Module.End ℝ (Fin nr → ℝ)) (bVr.equivFun z) = bVr.equivFun (fr z) :=
      fun z ↦ by
        have h1 := LinearMap.toMatrix_mulVec_repr bVr bVr fr z
        ext i
        exact congrFun h1 i
    have hmap_le :
        (⨆ μ : ℝ, Module.End.maxGenEigenspace fr μ).map bVr.equivFun.toLinearMap ≤
          ⨆ μ : ℝ, Module.End.maxGenEigenspace (Mr.mulVecLin : Module.End ℝ (Fin nr → ℝ)) μ := by
      rw [Submodule.map_iSup]
      refine iSup_le fun μ ↦ ?_
      rintro _ ⟨y, hy, rfl⟩
      rw [SetLike.mem_coe, Module.End.mem_maxGenEigenspace] at hy
      rcases hy with ⟨m, hm⟩
      refine Submodule.mem_iSup_of_mem μ ((Module.End.mem_maxGenEigenspace _ _ _).mpr ⟨m, ?_⟩)
      have hpow : ∀ k : ℕ, ∀ z : Vr,
          ((((Mr.mulVecLin : Module.End ℝ (Fin nr → ℝ)) - μ • 1) ^ k)
              (bVr.equivFun.toLinearMap z)) =
            bVr.equivFun (((fr - μ • 1) ^ k) z) := fun k ↦ by
        induction k with
        | zero => intro z; rfl
        | succ k ih =>
          intro z
          rw [pow_succ', pow_succ', mul_apply_eq_comp, mul_apply_eq_comp, ih]
          change Mr.mulVecLin (bVr.equivFun (((fr - μ • 1) ^ k) z)) -
              μ • bVr.equivFun (((fr - μ • 1) ^ k) z) =
            bVr.equivFun (fr (((fr - μ • 1) ^ k) z) - μ • (((fr - μ • 1) ^ k) z))
          rw [hcomm, map_sub, map_smul]
      rw [hpow m y, hm, map_zero]
    have hw : bVr.equivFun v ∈
        (⨆ μ : ℝ, Module.End.maxGenEigenspace fr μ).map bVr.equivFun.toLinearMap :=
      Submodule.mem_map_of_mem hv
    rw [bVr.equivFun.apply_symm_apply] at hw
    exact hmap_le hw
  obtain ⟨p_r, r, lam, hsum_r, hr_pos, hsim_r⟩ :=
    exists_isSimilar_jordanNormalMatrix_of_iSup_maxGenEigenspace_eq_top Mr hMr_split
  obtain ⟨er_mat, her_mat⟩ := IsSimilar.linearEquiv_conj.mp hsim_r
  let er : Vr ≃ₗ[ℝ] (Fin nr → ℝ) := bVr.equivFun.trans er_mat
  have her_conj : er.conj fr = (jordanNormalMatrix r lam hsum_r).mulVecLin := by
    apply LinearMap.ext
    intro w
    ext i
    rw [LinearEquiv.conj_apply_apply]
    have hcomm : bVr.equivFun (fr (bVr.equivFun.symm (er_mat.symm w))) =
        Mr.mulVecLin (er_mat.symm w) := by
      have h0 := LinearMap.toMatrix_mulVec_repr bVr bVr fr (bVr.equivFun.symm (er_mat.symm w))
      change Mr *ᵥ bVr.equivFun (bVr.equivFun.symm (er_mat.symm w)) =
        bVr.equivFun (fr (bVr.equivFun.symm (er_mat.symm w))) at h0
      rw [bVr.equivFun.apply_symm_apply] at h0
      exact h0.symm
    have h2 := LinearMap.congr_fun her_mat w
    rw [LinearEquiv.conj_apply_apply] at h2
    have h3 : er (fr (er.symm w)) =
        er_mat (bVr.equivFun (fr (bVr.equivFun.symm (er_mat.symm w)))) := rfl
    rw [h3, hcomm]
    exact congrFun h2 i
  let br : Module.Basis (Fin nr) ℝ Vr := (Pi.basisFun ℝ (Fin nr)).map er.symm
  refine ⟨p_r, r, lam, hsum_r, br, hr_pos, fun a₂ ↦ ?_⟩
  have her_b (a : Fin nr) : er (br a) = Pi.basisFun ℝ (Fin nr) a := by
    dsimp only [br]
    rw [Module.Basis.map_apply, er.apply_symm_apply]
  have h1 : er (fr (br a₂)) = (jordanNormalMatrix r lam hsum_r).mulVecLin (er (br a₂)) := by
    have h2 := LinearMap.congr_fun her_conj (er (br a₂))
    simpa [LinearEquiv.conj_apply_apply] using h2
  rw [her_b a₂] at h1
  have hfr_eq : fr (br a₂) = ∑ a : Fin nr, jordanNormalMatrix r lam hsum_r a a₂ • br a := by
    apply er.injective
    rw [h1, map_sum, Finset.sum_congr rfl fun a _ ↦ by rw [map_smul, her_b a]]
    ext k
    simp [Matrix.mulVec, dotProduct, Pi.basisFun_apply, Pi.single_apply]
  change (fr (br a₂) : Fin n → ℝ) = _
  rw [hfr_eq, Submodule.coe_sum]
  rfl

private theorem isSimilar_realJordanNormalMatrix_of_basis {n : ℕ}
    (A : Matrix (Fin n) (Fin n) ℝ)
    {p_r p_c : ℕ} {r : Fin p_r → ℕ} {lam : Fin p_r → ℝ}
    {s : Fin p_c → ℕ} {α β : Fin p_c → ℝ}
    {nr : ℕ} (hsum_r : ∑ i, r i = nr)
    (hsum : (∑ i, r i) + (∑ j, 2 * s j) = n)
    (fam : (Fin nr ⊕ Σ j : Fin p_c, Fin (2 * s j)) → Fin n → ℝ)
    (hfam_ind : LinearIndependent ℝ fam)
    (hreal : ∀ a₂ : Fin nr,
      A.mulVecLin (fam (Sum.inl a₂)) =
        ∑ a : Fin nr, jordanNormalMatrix r lam hsum_r a a₂ • fam (Sum.inl a))
    (hcomplex : ∀ (j : Fin p_c) (t₂ : Fin (2 * s j)),
      A.mulVecLin (fam (Sum.inr ⟨j, t₂⟩)) =
        ∑ t₁ : Fin (2 * s j),
          complexRealJordanBlock (s j) (α j) (β j) t₁ t₂ • fam (Sum.inr ⟨j, t₁⟩)) :
    IsSimilar A (realJordanNormalMatrix r lam s α β hsum) := by
  classical
  let f : Module.End ℝ (Fin n → ℝ) := A.mulVecLin
  let Idx := Fin nr ⊕ Σ j : Fin p_c, Fin (2 * s j)
  have hcardIdx : Fintype.card Idx = Module.finrank ℝ (Fin n → ℝ) := by
    rw [Fintype.card_sum, Fintype.card_fin, Fintype.card_sigma, Module.finrank_fin_fun]
    simp only [Fintype.card_fin]
    rw [← hsum_r, hsum]
  have hfam_span : ⊤ ≤ Submodule.span ℝ (Set.range fam) :=
    (Submodule.eq_top_of_finrank_eq ((finrank_span_eq_card hfam_ind).trans hcardIdx)).ge
  let bIdx : Module.Basis Idx ℝ (Fin n → ℝ) := Module.Basis.mk hfam_ind hfam_span
  let eIdx : Idx ≃ Fin n :=
    (Equiv.sumCongr (finCongr hsum_r.symm) finSigmaFinEquiv).trans
      (finSumFinEquiv.trans (finCongr hsum))
  let b : Module.Basis (Fin n) ℝ (Fin n → ℝ) := bIdx.reindex eIdx
  have hmat : LinearMap.toMatrix b b f = realJordanNormalMatrix r lam s α β hsum := by
    ext x y
    obtain ⟨z₁, rfl⟩ := eIdx.surjective x
    obtain ⟨z₂, rfl⟩ := eIdx.surjective y
    rw [LinearMap.toMatrix_apply]
    have hb_apply (z : Idx) : b (eIdx z) = fam z := by
      dsimp only [b]
      rw [Module.Basis.reindex_apply, Equiv.symm_apply_apply]
      exact Module.Basis.mk_apply hfam_ind hfam_span z
    have hfinsupp_sum (S : Finset Idx) (g : Idx → (Fin n →₀ ℝ)) (k : Fin n) :
        (∑ z' ∈ S, g z') k = ∑ z' ∈ S, g z' k := by
      induction S using Finset.induction_on with
      | empty => simp
      | insert a s ha ih => simp [Finset.sum_insert ha]
    have hrepr_sum (c : Idx → ℝ) (z₁ : Idx) :
        b.repr (∑ z', c z' • fam z') (eIdx z₁) = c z₁ := by
      rw [map_sum, hfinsupp_sum]
      simp_rw [map_smul, ← hb_apply, b.repr_self, smul_apply, smul_eq_mul,
        Finsupp.single_apply]
      rw [Finset.sum_eq_single z₁]
      · simp
      · intro z' _ hz'; simp [hz'.symm]
      · intro hmem; exact False.elim (hmem (Finset.mem_univ z₁))
    have hsum_inl (a₂ : Fin nr) :
        (∑ a : Fin nr, jordanNormalMatrix r lam hsum_r a a₂ • fam (Sum.inl a)) =
          ∑ z' : Idx,
            (match z' with
              | Sum.inl a => jordanNormalMatrix r lam hsum_r a a₂
              | Sum.inr _ => 0) • fam z' := by
      rw [Fintype.sum_sum_type]; simp
    have hsum_inr (j₂ : Fin p_c) (t₂ : Fin (2 * s j₂)) :
        (∑ t : Fin (2 * s j₂),
            complexRealJordanBlock (s j₂) (α j₂) (β j₂) t t₂ • fam (Sum.inr ⟨j₂, t⟩)) =
          ∑ z' : Idx,
            (match z' with
              | Sum.inl _ => 0
              | Sum.inr ⟨j, t⟩ =>
                if hj : j = j₂ then
                  complexRealJordanBlock (s j₂) (α j₂) (β j₂) (finCongr (by rw [hj]) t) t₂
                else 0) • fam z' := by
      rw [Fintype.sum_sum_type, Fintype.sum_sigma]
      simp only [zero_smul, Finset.sum_const_zero, zero_add]
      rw [Finset.sum_eq_single j₂]
      · exact Finset.sum_congr rfl fun t _ ↦ by simp
      · intro j _ hj; exact Finset.sum_eq_zero fun t _ ↦ by simp [hj]
      · intro hmem; exact False.elim (hmem (Finset.mem_univ j₂))
    rw [hb_apply]
    rcases z₁ with a₁ | ⟨j₁, t₁⟩ <;> rcases z₂ with a₂ | ⟨j₂, t₂⟩
    · change b.repr (f (fam (Sum.inl a₂))) (eIdx (Sum.inl a₁)) =
        realJordanNormalMatrix r lam s α β hsum
          (finCongr hsum (finSumFinEquiv (Sum.inl (finCongr hsum_r.symm a₁))))
          (finCongr hsum (finSumFinEquiv (Sum.inl (finCongr hsum_r.symm a₂))))
      rw [realJordanNormalMatrix_apply_real, hreal a₂, hsum_inl, hrepr_sum]
      simp only [jordanNormalMatrix_def, sigmaBlockDiag_def, Matrix.reindex_apply,
        Matrix.submatrix_apply]
      congr 1
    · change b.repr (f (fam (Sum.inr ⟨j₂, t₂⟩))) (eIdx (Sum.inl a₁)) =
        realJordanNormalMatrix r lam s α β hsum
          (finCongr hsum (finSumFinEquiv (Sum.inl (finCongr hsum_r.symm a₁))))
          (finCongr hsum (finSumFinEquiv (Sum.inr (finSigmaFinEquiv ⟨j₂, t₂⟩))))
      rw [realJordanNormalMatrix_apply_real_complex, hcomplex j₂ t₂, hsum_inr, hrepr_sum]
    · change b.repr (f (fam (Sum.inl a₂))) (eIdx (Sum.inr ⟨j₁, t₁⟩)) =
        realJordanNormalMatrix r lam s α β hsum
          (finCongr hsum (finSumFinEquiv (Sum.inr (finSigmaFinEquiv ⟨j₁, t₁⟩))))
          (finCongr hsum (finSumFinEquiv (Sum.inl (finCongr hsum_r.symm a₂))))
      rw [realJordanNormalMatrix_apply_complex_real, hreal a₂, hsum_inl, hrepr_sum]
    · change b.repr (f (fam (Sum.inr ⟨j₂, t₂⟩))) (eIdx (Sum.inr ⟨j₁, t₁⟩)) =
        realJordanNormalMatrix r lam s α β hsum
          (finCongr hsum (finSumFinEquiv (Sum.inr (finSigmaFinEquiv ⟨j₁, t₁⟩))))
          (finCongr hsum (finSumFinEquiv (Sum.inr (finSigmaFinEquiv ⟨j₂, t₂⟩))))
      rw [realJordanNormalMatrix_apply_complex, hcomplex j₂ t₂, hsum_inr, hrepr_sum]
      by_cases hj : j₁ = j₂
      · subst hj
        simp [sigmaBlockDiag_def, Matrix.reindex_apply, Matrix.submatrix_apply]
      · simp [sigmaBlockDiag_def, Matrix.reindex_apply, Matrix.submatrix_apply,
          Matrix.blockDiagonal'_apply_ne, hj]
  let e : (Fin n → ℝ) ≃ₗ[ℝ] (Fin n → ℝ) := b.equiv (Pi.basisFun ℝ (Fin n)) (Equiv.refl _)
  have he_conj : e.conj f = (realJordanNormalMatrix r lam s α β hsum).mulVecLin := by
    apply (Pi.basisFun ℝ (Fin n)).ext
    intro j
    rw [LinearEquiv.conj_apply_apply]
    have he_symm : e.symm (Pi.basisFun ℝ (Fin n) j) = b j := by
      dsimp only [e]; rw [Module.Basis.equiv_symm, Module.Basis.equiv_apply]; rfl
    rw [he_symm]
    have hrepr := LinearMap.toMatrix_mulVec_repr b b f (b j)
    rw [hmat, b.repr_self] at hrepr
    have hmul_b : f (b j) = ∑ i, realJordanNormalMatrix r lam s α β hsum i j • b i := by
      rw [← b.sum_repr (f (b j))]
      refine Finset.sum_congr rfl fun i _ ↦ ?_
      rw [← hrepr, Matrix.mulVec, dotProduct, Finset.sum_eq_single j]
      · simp
      · intro l _ hl; simp [Finsupp.single_eq_of_ne hl]
      · intro hmem; exact False.elim (hmem (Finset.mem_univ j))
    rw [hmul_b, map_sum]
    simp_rw [map_smul]
    have he_b (i : Fin n) : e (b i) = Pi.basisFun ℝ (Fin n) i := by
      dsimp only [e]; rw [Module.Basis.equiv_apply]; rfl
    simp_rw [he_b]
    ext i
    simp [Matrix.mulVec, dotProduct, Pi.basisFun_apply, Pi.single_apply]
  exact IsSimilar.linearEquiv_conj.mpr ⟨e, he_conj⟩

private theorem linearIndependent_realJordanBasis {n : ℕ} (A : Matrix (Fin n) (Fin n) ℝ)
    {FC : Finset ℂ}
    (hFC_mem : ∀ γ : ℂ, γ ∈ FC ↔
      Module.End.maxGenEigenspace (A.map (algebraMap ℝ ℂ)).mulVecLin γ ≠ ⊥)
    {FR : Finset ℝ}
    (hFR_mem : ∀ μ : ℝ, μ ∈ FR ↔ Module.End.maxGenEigenspace A.mulVecLin μ ≠ ⊥)
    {nr : ℕ} (br : Fin nr → Fin n → ℝ) (hbr_ind : LinearIndependent ℝ br)
    (hbr_mem : ∀ a : Fin nr, br a ∈ ⨆ μ ∈ FR, Module.End.maxGenEigenspace A.mulVecLin μ)
    {p_c : ℕ} (s : Fin p_c → ℕ) (γc : Fin p_c → ℂ)
    (hγc_FC : ∀ j : Fin p_c, γc j ∈ FC) (hγc_im : ∀ j : Fin p_c, 0 < (γc j).im)
    (uVec : ∀ j : Fin p_c, Fin (s j) → Fin n → ℂ)
    (huVec_mem : ∀ (j : Fin p_c) (m : Fin (s j)),
      uVec j m ∈ Module.End.maxGenEigenspace (A.map (algebraMap ℝ ℂ)).mulVecLin (γc j))
    (huVec_indep : ∀ γ : ℂ, γ ∈ FC → 0 < γ.im →
      LinearIndependent ℂ
        (fun x : Sigma (fun p : {j : Fin p_c // γc j = γ} ↦ Fin (s p.val)) ↦ uVec x.1.val x.2)) :
    LinearIndependent ℝ
      (fun z : Fin nr ⊕ Σ j : Fin p_c, Fin (2 * s j) ↦
        match z with
        | Sum.inl a => br a
        | Sum.inr ⟨j, t⟩ =>
          let m : Fin (s j) := ⟨(t : ℕ) / 2, by have := t.isLt; omega⟩
          if (t : ℕ) % 2 = 0 then reVec (uVec j m) else negImVec (uVec j m)) := by
  classical
  let f : Module.End ℝ (Fin n → ℝ) := A.mulVecLin
  let fC : Module.End ℂ (Fin n → ℂ) := (A.map (algebraMap ℝ ℂ)).mulVecLin
  have hfC_indep : iSupIndep (Module.End.maxGenEigenspace fC) :=
    Module.End.independent_maxGenEigenspace fC
  have hfC_top : ⨆ γ : ℂ, Module.End.maxGenEigenspace fC γ = ⊤ :=
    Module.End.iSup_maxGenEigenspace_eq_top fC
  have hFC_indep : iSupIndep (fun γ : FC ↦ Module.End.maxGenEigenspace fC γ.val) :=
    hfC_indep.comp Subtype.coe_injective
  have hFC_top : ⨆ γ : FC, Module.End.maxGenEigenspace fC γ.val = ⊤ := by
    rw [eq_top_iff]
    calc
      (⊤ : Submodule ℂ (Fin n → ℂ)) = ⨆ γ : ℂ, Module.End.maxGenEigenspace fC γ := hfC_top.symm
      _ ≤ ⨆ γ : FC, Module.End.maxGenEigenspace fC γ.val := by
        refine iSup_le fun γ ↦ ?_
        by_cases hbot : Module.End.maxGenEigenspace fC γ = ⊥
        · rw [hbot]; exact bot_le
        · exact le_iSup (fun x : FC ↦ Module.End.maxGenEigenspace fC x.val) ⟨γ,
            (hFC_mem γ).mpr hbot⟩
  let eC := hFC_indep.linearEquiv hFC_top
  refine Fintype.linearIndependent_iff.mpr fun g hg ↦ ?_
  have hg_emb :
      embedRealVec
        (∑ z : Fin nr ⊕ Σ j : Fin p_c, Fin (2 * s j),
          g z •
            match z with
            | Sum.inl a => br a
            | Sum.inr ⟨j, t⟩ =>
              let m : Fin (s j) := ⟨(t : ℕ) / 2, by have := t.isLt; omega⟩
              if (t : ℕ) % 2 = 0 then reVec (uVec j m) else negImVec (uVec j m)) = 0 := by
    rw [hg, map_zero]
  rw [map_sum] at hg_emb
  simp_rw [map_smul] at hg_emb
  rw [Fintype.sum_sum_type, Fintype.sum_sigma] at hg_emb
  let wr : Fin n → ℝ := ∑ a : Fin nr, g (Sum.inl a) • br a
  have hwr_val :
      ∑ a : Fin nr, g (Sum.inl a) • embedRealVec (br a) = embedRealVec wr := by
    dsimp only [wr]
    rw [map_sum]
    exact Finset.sum_congr rfl fun a _ ↦ (embedRealVec.map_smul (g (Sum.inl a)) (br a)).symm
  have hwr_iSup : wr ∈ ⨆ μ : FR, Module.End.maxGenEigenspace f μ.val := by
    have hmem1 : wr ∈ ⨆ μ ∈ FR, Module.End.maxGenEigenspace f μ :=
      Submodule.sum_mem _ fun a _ ↦ Submodule.smul_mem _ _ (hbr_mem a)
    have hsup_eq :
        (⨆ μ ∈ FR, Module.End.maxGenEigenspace f μ) =
            ⨆ μ : FR, Module.End.maxGenEigenspace f μ.val :=
      le_antisymm
        (iSup_le fun μ ↦ iSup_le fun hμ ↦
          le_iSup (fun x : FR ↦ Module.End.maxGenEigenspace f x.val) ⟨μ, hμ⟩)
        (iSup_le fun μ ↦ le_iSup₂ (f := fun μ _ ↦ Module.End.maxGenEigenspace f μ) μ.val μ.property)
    rwa [hsup_eq] at hmem1
  rw [Submodule.mem_iSup_iff_exists_dfinsupp] at hwr_iSup
  obtain ⟨c_wr, hc_wr0⟩ := hwr_iSup
  rw [DFinsupp.lsum_apply_apply, DFinsupp.sumAddHom_apply] at hc_wr0
  change ∑ μ ∈ c_wr.support, (c_wr μ : Fin n → ℝ) = wr at hc_wr0
  have hc_wr : ∑ μ : FR, (c_wr μ : Fin n → ℝ) = wr := by
    symm
    rw [← hc_wr0]
    exact Finset.sum_subset (Finset.subset_univ _) fun μ _ hμ ↦ by
      rw [DFinsupp.notMem_support_iff.mp hμ, Submodule.coe_zero]
  let p_coeff (j : Fin p_c) (m : Fin (s j)) : ℝ :=
    g (Sum.inr ⟨j, ⟨2 * (m : ℕ), by have := m.isLt; omega⟩⟩)
  let q_coeff (j : Fin p_c) (m : Fin (s j)) : ℝ :=
    g (Sum.inr ⟨j, ⟨2 * (m : ℕ) + 1, by have := m.isLt; omega⟩⟩)
  have hpair_sum (j : Fin p_c) :
      ∑ t : Fin (2 * s j),
        g (Sum.inr ⟨j, t⟩) •
          embedRealVec
            (let m : Fin (s j) := ⟨(t : ℕ) / 2, by have := t.isLt; omega⟩
            if (t : ℕ) % 2 = 0 then reVec (uVec j m) else negImVec (uVec j m)) =
        ∑ m : Fin (s j),
          ((((p_coeff j m : ℂ) + Complex.I * (q_coeff j m : ℂ)) / 2) • uVec j m +
            (((p_coeff j m : ℂ) - Complex.I * (q_coeff j m : ℂ)) / 2) •
              conjVec (uVec j m)) := by
    let e2 : Fin (s j) × Fin 2 ≃ Fin (2 * s j) :=
      finProdFinEquiv.trans (finCongr (mul_comm (s j) 2))
    rw [← e2.sum_comp, Fintype.sum_prod_type]
    refine Finset.sum_congr rfl fun m _ ↦ ?_
    rw [Fin.sum_univ_two]
    have h0 : (e2 (m, 0) : ℕ) = 2 * (m : ℕ) := by simp [e2, mul_comm]
    have h1 : (e2 (m, 1) : ℕ) = 2 * (m : ℕ) + 1 := by simp [e2, mul_comm, add_comm]
    have hfam0 :
        (let m' : Fin (s j) := ⟨(e2 (m, 0) : ℕ) / 2, by have := (e2 (m, 0)).isLt; omega⟩
        if (e2 (m, 0) : ℕ) % 2 = 0 then reVec (uVec j m') else negImVec (uVec j m')) =
          reVec (uVec j m) := by
      dsimp only
      have hmod : (e2 (m, 0) : ℕ) % 2 = 0 := by omega
      have hdiv : (⟨(e2 (m, 0) : ℕ) / 2, by have := (e2 (m, 0)).isLt; omega⟩ : Fin (s j)) = m :=
        Fin.ext (by dsimp only; omega)
      simp [hmod, hdiv]
    have hfam1 :
        (let m' : Fin (s j) := ⟨(e2 (m, 1) : ℕ) / 2, by have := (e2 (m, 1)).isLt; omega⟩
        if (e2 (m, 1) : ℕ) % 2 = 0 then reVec (uVec j m') else negImVec (uVec j m')) =
          negImVec (uVec j m) := by
      dsimp only
      have hmod : (e2 (m, 1) : ℕ) % 2 ≠ 0 := by omega
      have hdiv : (⟨(e2 (m, 1) : ℕ) / 2, by have := (e2 (m, 1)).isLt; omega⟩ : Fin (s j)) = m :=
        Fin.ext (by dsimp only; omega)
      simp [hmod, hdiv]
    have hg0 : g (Sum.inr ⟨j, e2 (m, 0)⟩) = p_coeff j m :=
      congrArg (fun t ↦ g (Sum.inr ⟨j, t⟩)) (Fin.ext h0)
    have hg1 : g (Sum.inr ⟨j, e2 (m, 1)⟩) = q_coeff j m :=
      congrArg (fun t ↦ g (Sum.inr ⟨j, t⟩)) (Fin.ext h1)
    rw [hfam0, hfam1, hg0, hg1, embedRealVec_re_negIm]
  have hstar_ne_bot (γ : ℂ) (hγ : Module.End.maxGenEigenspace fC γ ≠ ⊥) :
      Module.End.maxGenEigenspace fC (star γ) ≠ ⊥ := by
    intro hbot
    apply hγ
    rw [eq_bot_iff]
    intro u hu
    have hcu := (mem_maxGenEigenspace_star_iff A γ u).mpr hu
    rw [hbot] at hcu
    have hcu0 : conjVec u = 0 := (Submodule.mem_bot ℂ).mp hcu
    have hu0 := congrArg conjVec hcu0
    rw [conjVec_conjVec] at hu0
    exact (Submodule.mem_bot ℂ).mpr (hu0.trans (funext fun _ ↦ star_zero _))
  have hμFC (μ : FR) : ((μ.val : ℝ) : ℂ) ∈ FC := by
    rw [hFC_mem]
    intro hbot
    apply (hFR_mem μ.val).mp μ.property
    rw [eq_bot_iff]
    intro v hv
    have hcv := (mem_maxGenEigenspace_ofReal_iff A μ.val v).mpr hv
    change embedRealVec v ∈ Module.End.maxGenEigenspace fC (μ.val : ℂ) at hcv
    rw [hbot] at hcv
    have hcv0 : embedRealVec v = 0 := (Submodule.mem_bot ℂ).mp hcv
    exact (Submodule.mem_bot ℝ).mpr (embedRealVec_injective (hcv0.trans (map_zero _).symm))
  have hstarFC (j : Fin p_c) : star (γc j) ∈ FC :=
    (hFC_mem _).mpr (hstar_ne_bot _ ((hFC_mem _).mp (hγc_FC j)))
  let v_r (μ : FR) : Module.End.maxGenEigenspace fC (μ.val : ℂ) :=
    ⟨embedRealVec (c_wr μ : Fin n → ℝ),
      (mem_maxGenEigenspace_ofReal_iff A μ.val _).mpr (c_wr μ).property⟩
  let v_pos (j : Fin p_c) (m : Fin (s j)) : Module.End.maxGenEigenspace fC (γc j) :=
    ⟨(((p_coeff j m : ℂ) + Complex.I * (q_coeff j m : ℂ)) / 2) • uVec j m,
      Submodule.smul_mem _ _ (huVec_mem j m)⟩
  let v_neg (j : Fin p_c) (m : Fin (s j)) : Module.End.maxGenEigenspace fC (star (γc j)) :=
    ⟨(((p_coeff j m : ℂ) - Complex.I * (q_coeff j m : ℂ)) / 2) • conjVec (uVec j m),
      Submodule.smul_mem _ _ ((mem_maxGenEigenspace_star_iff A (γc j) _).mpr (huVec_mem j m))⟩
  let φ_r : Π₀ δ : FC, Module.End.maxGenEigenspace fC δ.val :=
    ∑ μ : FR, DFinsupp.single ⟨(μ.val : ℂ), hμFC μ⟩ (v_r μ)
  let φ_pos : Π₀ δ : FC, Module.End.maxGenEigenspace fC δ.val :=
    ∑ j : Fin p_c, ∑ m : Fin (s j), DFinsupp.single ⟨γc j, hγc_FC j⟩ (v_pos j m)
  let φ_neg : Π₀ δ : FC, Module.End.maxGenEigenspace fC δ.val :=
    ∑ j : Fin p_c, ∑ m : Fin (s j), DFinsupp.single ⟨star (γc j), hstarFC j⟩ (v_neg j m)
  have heC_single (δ : FC) (v : Module.End.maxGenEigenspace fC δ.val) :
      eC (DFinsupp.single δ v) = (v : Fin n → ℂ) := by
    dsimp only [eC]
    rw [iSupIndep.linearEquiv_apply]
    simp
  have heC_φ : eC (φ_r + φ_pos + φ_neg) = 0 := by
    rw [map_add, map_add]
    have hr_eq : eC φ_r = embedRealVec wr := by
      dsimp only [φ_r]
      rw [map_sum]
      refine (Finset.sum_congr rfl fun μ _ ↦ heC_single _ _).trans ?_
      rw [← map_sum, hc_wr]
    have hpos_eq :
        eC φ_pos =
          ∑ j : Fin p_c, ∑ m : Fin (s j),
            (((p_coeff j m : ℂ) + Complex.I * (q_coeff j m : ℂ)) / 2) • uVec j m := by
      dsimp only [φ_pos]
      rw [map_sum]
      exact Finset.sum_congr rfl fun j _ ↦ by
        rw [map_sum]
        exact Finset.sum_congr rfl fun m _ ↦ heC_single _ _
    have hneg_eq :
        eC φ_neg =
          ∑ j : Fin p_c, ∑ m : Fin (s j),
            (((p_coeff j m : ℂ) - Complex.I * (q_coeff j m : ℂ)) / 2) • conjVec (uVec j m) := by
      dsimp only [φ_neg]
      rw [map_sum]
      exact Finset.sum_congr rfl fun j _ ↦ by
        rw [map_sum]
        exact Finset.sum_congr rfl fun m _ ↦ heC_single _ _
    rw [hr_eq, hpos_eq, hneg_eq, ← hwr_val]
    simp only [add_assoc, ← Finset.sum_add_distrib]
    simp_rw [← hpair_sum]
    exact hg_emb
  have hφ_zero : φ_r + φ_pos + φ_neg = 0 := eC.injective (heC_φ.trans (map_zero eC).symm)
  have hsum_FR (S : Finset FR)
      (h : FR → Π₀ δ : FC, Module.End.maxGenEigenspace fC δ.val) (δ : FC) :
      (∑ i ∈ S, h i) δ = ∑ i ∈ S, h i δ := by
    induction S using Finset.induction_on with
    | empty => simp
    | insert a s ha _ => simp [Finset.sum_insert ha]
  have hsum_pc (S : Finset (Fin p_c))
      (h : Fin p_c → Π₀ δ : FC, Module.End.maxGenEigenspace fC δ.val) (δ : FC) :
      (∑ i ∈ S, h i) δ = ∑ i ∈ S, h i δ := by
    induction S using Finset.induction_on with
    | empty => simp
    | insert a s ha _ => simp [Finset.sum_insert ha]
  have hsum_s (j : Fin p_c) (S : Finset (Fin (s j)))
      (h : Fin (s j) → Π₀ δ : FC, Module.End.maxGenEigenspace fC δ.val) (δ : FC) :
      (∑ i ∈ S, h i) δ = ∑ i ∈ S, h i δ := by
    induction S using Finset.induction_on with
    | empty => simp
    | insert a s ha _ => simp [Finset.sum_insert ha]
  have hwr_zero : wr = 0 := by
    have hc_zero : ∀ μ : FR, (c_wr μ : Fin n → ℝ) = 0 := by
      intro μ
      let δμ : FC := ⟨(μ.val : ℂ), hμFC μ⟩
      have hδ := DFinsupp.ext_iff.mp hφ_zero δμ
      dsimp only [φ_r, φ_pos, φ_neg] at hδ
      rw [DFinsupp.add_apply, DFinsupp.add_apply, DFinsupp.zero_apply,
        hsum_FR, hsum_pc, hsum_pc] at hδ
      have hpos0 :
          ∑ j : Fin p_c, (∑ m : Fin (s j), DFinsupp.single ⟨γc j, hγc_FC j⟩ (v_pos j m)) δμ = 0 :=
        Finset.sum_eq_zero fun j _ ↦ by
          rw [hsum_s]
          refine Finset.sum_eq_zero fun m _ ↦ ?_
          rw [DFinsupp.single_eq_of_ne]
          intro h
          have him := congrArg (fun x : FC ↦ x.val.im) h
          dsimp only [δμ] at him
          rw [Complex.ofReal_im] at him
          have := hγc_im j
          linarith
      have hneg0 :
          ∑ j : Fin p_c,
            (∑ m : Fin (s j), DFinsupp.single ⟨star (γc j), hstarFC j⟩ (v_neg j m)) δμ = 0 :=
        Finset.sum_eq_zero fun j _ ↦ by
          rw [hsum_s]
          refine Finset.sum_eq_zero fun m _ ↦ ?_
          rw [DFinsupp.single_eq_of_ne]
          intro h
          have him := congrArg (fun x : FC ↦ x.val.im) h
          dsimp only [δμ] at him
          rw [Complex.star_def, Complex.conj_im, Complex.ofReal_im] at him
          have := hγc_im j
          linarith
      rw [hpos0, hneg0, add_zero, add_zero, Finset.sum_eq_single μ] at hδ
      · rw [DFinsupp.single_eq_same] at hδ
        have hval : embedRealVec (c_wr μ : Fin n → ℝ) = 0 := congrArg Subtype.val hδ
        exact embedRealVec_injective (hval.trans (map_zero _).symm)
      · intro μ' _ hne
        rw [DFinsupp.single_eq_of_ne]
        intro h
        exact hne (Subtype.ext (Complex.ofReal_inj.mp (congrArg Subtype.val h.symm)))
      · intro hmem
        exact False.elim (hmem (Finset.mem_univ μ))
    rw [← hc_wr]
    exact Finset.sum_eq_zero fun μ _ ↦ hc_zero μ
  have hpq_zero : ∀ (j : Fin p_c) (m : Fin (s j)), p_coeff j m = 0 ∧ q_coeff j m = 0 := by
    intro j m
    let γ := γc j
    let δγ : FC := ⟨γ, hγc_FC j⟩
    have hδ := DFinsupp.ext_iff.mp hφ_zero δγ
    dsimp only [φ_r, φ_pos, φ_neg] at hδ
    rw [DFinsupp.add_apply, DFinsupp.add_apply, DFinsupp.zero_apply,
      hsum_FR, hsum_pc, hsum_pc] at hδ
    have hr0 :
        ∑ μ : FR,
          (@DFinsupp.single FC (fun δ ↦ Module.End.maxGenEigenspace fC δ.val) _ _
            ⟨(μ.val : ℂ), hμFC μ⟩ (v_r μ)) δγ = 0 :=
      Finset.sum_eq_zero fun μ _ ↦ by
        rw [DFinsupp.single_eq_of_ne]
        intro h
        have him := congrArg (fun x : FC ↦ x.val.im) h
        dsimp only [δγ] at him
        rw [Complex.ofReal_im] at him
        have := hγc_im j
        linarith
    have hneg0 :
        ∑ j' : Fin p_c,
          (∑ m' : Fin (s j'), DFinsupp.single ⟨star (γc j'), hstarFC j'⟩ (v_neg j' m')) δγ = 0 :=
      Finset.sum_eq_zero fun j' _ ↦ by
        rw [hsum_s]
        refine Finset.sum_eq_zero fun m' _ ↦ ?_
        rw [DFinsupp.single_eq_of_ne]
        intro h
        have him := congrArg (fun x : FC ↦ x.val.im) h
        dsimp only [δγ] at him
        rw [Complex.star_def, Complex.conj_im] at him
        have := hγc_im j'
        have := hγc_im j
        linarith
    rw [hr0, hneg0, zero_add, add_zero] at hδ
    have hsum_γ :
        (∑ x : Sigma (fun p : {j' : Fin p_c // γc j' = γ} ↦ Fin (s p.val)),
          (((p_coeff x.1.val x.2 : ℂ) + Complex.I * (q_coeff x.1.val x.2 : ℂ)) / 2) •
            uVec x.1.val x.2) = 0 := by
      have hval := congrArg Subtype.val hδ
      rw [Submodule.coe_sum, Submodule.coe_zero] at hval
      rw [Fintype.sum_sigma, ← hval,
        ← Finset.sum_filter_add_sum_filter_not Finset.univ (fun j' : Fin p_c ↦ γc j' = γ)]
      have hother :
          ∑ j' ∈ Finset.univ.filter (fun j' : Fin p_c ↦ ¬ γc j' = γ),
            ((∑ m' : Fin (s j'),
              (@DFinsupp.single FC (fun δ ↦ Module.End.maxGenEigenspace fC δ.val) _ _
                ⟨γc j', hγc_FC j'⟩ (v_pos j' m'))) δγ : Fin n → ℂ) = 0 := by
        refine Finset.sum_eq_zero fun j' hj' ↦ ?_
        have hne : γc j' ≠ γ := (Finset.mem_filter.mp hj').2
        rw [hsum_s, Submodule.coe_sum]
        refine Finset.sum_eq_zero fun m' _ ↦ ?_
        rw [DFinsupp.single_eq_of_ne]
        · rfl
        · intro h
          exact hne (congrArg Subtype.val h.symm)
      rw [hother, add_zero]
      refine Finset.sum_nbij Subtype.val
        (fun p _ ↦ Finset.mem_filter.mpr ⟨Finset.mem_univ _, p.property⟩)
        (fun _ _ _ _ h ↦ Subtype.ext h)
        (fun x hx ↦ ⟨⟨x, (Finset.mem_filter.mp hx).2⟩, Finset.mem_coe.mpr (Finset.mem_univ _), rfl⟩)
        (fun p _ ↦ ?_)
      rcases p with ⟨j', hj⟩
      rw [hsum_s, Submodule.coe_sum]
      refine Finset.sum_congr rfl fun m' _ ↦ ?_
      have hγeq : (⟨γc j', hγc_FC j'⟩ : FC) = δγ := Subtype.ext hj
      rw [← hγeq, DFinsupp.single_eq_same]
    have hlin :=
      Fintype.linearIndependent_iff.mp (huVec_indep γ (hγc_FC j) (hγc_im j)) _ hsum_γ
        ⟨⟨j, rfl⟩, m⟩
    have hzero2 : ((p_coeff j m : ℂ) + Complex.I * (q_coeff j m : ℂ)) = 0 := by
      have hlin2 := congrArg (· * 2) hlin
      ring_nf at hlin2
      exact hlin2
    have hre0 := congrArg Complex.re hzero2
    have him0 := congrArg Complex.im hzero2
    simp only [Complex.add_re, Complex.ofReal_re, Complex.mul_re, Complex.I_re,
      zero_mul, Complex.I_im, Complex.ofReal_im, sub_self, add_zero, Complex.zero_re,
      Complex.add_im, Complex.mul_im, one_mul, zero_add, Complex.zero_im] at hre0 him0
    exact ⟨hre0, him0⟩
  intro z
  rcases z with a | ⟨j, t⟩
  · exact Fintype.linearIndependent_iff.mp hbr_ind (fun a' ↦ g (Sum.inl a')) hwr_zero a
  · let m : Fin (s j) := ⟨(t : ℕ) / 2, by have := t.isLt; omega⟩
    rcases Nat.mod_two_eq_zero_or_one (t : ℕ) with hmod | hmod
    · rw [show t = ⟨2 * (m : ℕ), by have := m.isLt; omega⟩ from Fin.ext (by dsimp [m]; omega)]
      exact (hpq_zero j m).1
    · rw [show t = ⟨2 * (m : ℕ) + 1, by have := m.isLt; omega⟩ from
        Fin.ext (by dsimp [m]; omega)]
      exact (hpq_zero j m).2

/-- **Existence of the real Jordan normal form.** Every `n × n` matrix `A` over `ℝ` is similar
over `ℝ` to a `Matrix.realJordanNormalMatrix` with positive block sizes `r i > 0`, `s j > 0`
and strictly positive imaginary parts `β j > 0`. -/
public theorem exists_isSimilar_realJordanNormalMatrix {n : ℕ} (A : Matrix (Fin n) (Fin n) ℝ) :
    ∃ (p_r p_c : ℕ) (r : Fin p_r → ℕ) (lam : Fin p_r → ℝ)
      (s : Fin p_c → ℕ) (α β : Fin p_c → ℝ)
      (hsum : (∑ i, r i) + (∑ j, 2 * s j) = n),
      (∀ i, 0 < r i) ∧ (∀ j, 0 < s j) ∧ (∀ j, 0 < β j) ∧
        IsSimilar A (realJordanNormalMatrix r lam s α β hsum) := by
  classical
  let AC : Matrix (Fin n) (Fin n) ℂ := A.map (algebraMap ℝ ℂ)
  let f : Module.End ℝ (Fin n → ℝ) := A.mulVecLin
  let fC : Module.End ℂ (Fin n → ℂ) := AC.mulVecLin
  have hfC_indep : iSupIndep (Module.End.maxGenEigenspace fC) :=
    Module.End.independent_maxGenEigenspace fC
  have hfC_top : ⨆ γ : ℂ, Module.End.maxGenEigenspace fC γ = ⊤ :=
    Module.End.iSup_maxGenEigenspace_eq_top fC
  have hfinC : {γ : ℂ | Module.End.maxGenEigenspace fC γ ≠ ⊥}.Finite :=
    Submodule.finite_ne_bot_of_iSupIndep hfC_indep
  generalize hFC_def : hfinC.toFinset = FC
  have hFC_mem (γ : ℂ) : γ ∈ FC ↔ Module.End.maxGenEigenspace fC γ ≠ ⊥ := by
    simp only [← hFC_def, Set.Finite.mem_toFinset, Set.mem_ofPred_eq]
  have hFC_indep : iSupIndep (fun γ : FC ↦ Module.End.maxGenEigenspace fC γ.val) :=
    hfC_indep.comp Subtype.coe_injective
  have hFC_top : ⨆ γ : FC, Module.End.maxGenEigenspace fC γ.val = ⊤ := by
    rw [eq_top_iff]
    calc
      (⊤ : Submodule ℂ (Fin n → ℂ)) = ⨆ γ : ℂ, Module.End.maxGenEigenspace fC γ := hfC_top.symm
      _ ≤ ⨆ γ : FC, Module.End.maxGenEigenspace fC γ.val := by
        refine iSup_le fun γ ↦ ?_
        by_cases hbot : Module.End.maxGenEigenspace fC γ = ⊥
        · rw [hbot]; exact bot_le
        · exact le_iSup (fun x : FC ↦ Module.End.maxGenEigenspace fC x.val) ⟨γ,
            (hFC_mem γ).mpr hbot⟩
  let eC := hFC_indep.linearEquiv hFC_top
  have hdimC : ∑ γ ∈ FC, Module.finrank ℂ (Module.End.maxGenEigenspace fC γ) = n := by
    let ePiC : (∀ γ : FC, Module.End.maxGenEigenspace fC γ.val) ≃ₗ[ℂ]
        (Π₀ γ : FC, Module.End.maxGenEigenspace fC γ.val) :=
      { toFun := DFinsupp.equivFunOnFintype.symm
        invFun := DFinsupp.equivFunOnFintype
        left_inv := DFinsupp.equivFunOnFintype.right_inv
        right_inv := DFinsupp.equivFunOnFintype.left_inv
        map_add' := fun _ _ ↦ by ext; rfl
        map_smul' := fun _ _ ↦ by ext; rfl }
    have hfr := (ePiC.trans eC).finrank_eq
    rw [Module.finrank_pi_fintype] at hfr
    simp only [Module.finrank_fin_fun] at hfr
    rw [← Finset.sum_coe_sort FC (fun γ ↦ Module.finrank ℂ (Module.End.maxGenEigenspace fC γ))]
    exact hfr
  let F0 : Finset ℂ := FC.filter (fun γ ↦ γ.im = 0)
  let Fpos : Finset ℂ := FC.filter (fun γ ↦ 0 < γ.im)
  let Fneg : Finset ℂ := FC.filter (fun γ ↦ γ.im < 0)
  have hpartC :
      ∑ γ ∈ FC, Module.finrank ℂ (Module.End.maxGenEigenspace fC γ) =
        (∑ γ ∈ F0, Module.finrank ℂ (Module.End.maxGenEigenspace fC γ)) +
          (∑ γ ∈ Fpos, Module.finrank ℂ (Module.End.maxGenEigenspace fC γ)) +
          (∑ γ ∈ Fneg, Module.finrank ℂ (Module.End.maxGenEigenspace fC γ)) := by
    have h1 := (Finset.sum_filter_add_sum_filter_not FC (fun γ ↦ γ.im ≤ 0)
      (fun γ ↦ Module.finrank ℂ (Module.End.maxGenEigenspace fC γ))).symm
    have h2 := (Finset.sum_filter_add_sum_filter_not (FC.filter (fun γ ↦ γ.im ≤ 0))
      (fun γ ↦ γ.im = 0) (fun γ ↦ Module.finrank ℂ (Module.End.maxGenEigenspace fC γ))).symm
    have h2a : FC.filter (fun γ ↦ γ.im ≤ 0 ∧ γ.im = 0) = F0 :=
      Finset.filter_congr fun _ _ ↦ ⟨fun h ↦ h.2, fun h ↦ ⟨le_of_eq h, h⟩⟩
    have h2b : FC.filter (fun γ ↦ γ.im ≤ 0 ∧ ¬ γ.im = 0) = Fneg :=
      Finset.filter_congr fun _ _ ↦
        ⟨fun h ↦ lt_of_le_of_ne h.1 h.2, fun h ↦ ⟨le_of_lt h, ne_of_lt h⟩⟩
    have hpos_eq : FC.filter (fun γ ↦ ¬ γ.im ≤ 0) = Fpos :=
      Finset.filter_congr fun _ _ ↦ not_le
    rw [Finset.filter_filter, Finset.filter_filter, h2a, h2b] at h2
    rw [h1, h2, hpos_eq, add_assoc, add_comm (∑ _ ∈ Fneg, _), ← add_assoc]
  have hstar_ne_bot (γ : ℂ) (hγ : Module.End.maxGenEigenspace fC γ ≠ ⊥) :
      Module.End.maxGenEigenspace fC (star γ) ≠ ⊥ := by
    intro hbot
    apply hγ
    rw [eq_bot_iff]
    intro u hu
    have hcu := (mem_maxGenEigenspace_star_iff A γ u).mpr hu
    rw [hbot] at hcu
    have hcu0 : conjVec u = 0 := (Submodule.mem_bot ℂ).mp hcu
    have hu0 := congrArg conjVec hcu0
    rw [conjVec_conjVec] at hu0
    exact (Submodule.mem_bot ℂ).mpr (hu0.trans (funext fun _ ↦ star_zero _))
  have hneg_eq_pos :
      ∑ γ ∈ Fneg, Module.finrank ℂ (Module.End.maxGenEigenspace fC γ) =
        ∑ γ ∈ Fpos, Module.finrank ℂ (Module.End.maxGenEigenspace fC γ) := by
    refine Finset.sum_nbij star ?_ ?_ ?_ ?_
    · intro γ hγ
      dsimp only [Fpos, Fneg] at hγ ⊢
      simp only [Finset.mem_filter, hFC_mem] at hγ ⊢
      exact ⟨hstar_ne_bot γ hγ.1, by simpa using hγ.2⟩
    · intro _ _ _ _ h
      exact star_injective h
    · intro δ hδ
      dsimp only [Fpos] at hδ
      simp only [Finset.mem_coe, Finset.mem_filter, hFC_mem] at hδ
      refine ⟨star δ, ?_, star_star δ⟩
      dsimp only [Fneg]
      simp only [Finset.mem_coe, Finset.mem_filter, hFC_mem]
      exact ⟨hstar_ne_bot δ hδ.1, by simpa using hδ.2⟩
    · intro γ _
      exact (finrank_maxGenEigenspace_star A γ).symm
  -- Real generalized eigenspace sector
  have hf_indep : iSupIndep (Module.End.maxGenEigenspace f) :=
    Module.End.independent_maxGenEigenspace f
  have hfinR : {μ : ℝ | Module.End.maxGenEigenspace f μ ≠ ⊥}.Finite :=
    Submodule.finite_ne_bot_of_iSupIndep hf_indep
  let Vr : Submodule ℝ (Fin n → ℝ) := realGenEigenspaceSubmodule A
  let nr : ℕ := Module.finrank ℝ Vr
  obtain ⟨p_r, r, lam, hsum_r, br, hr_pos, hfr_br_base⟩ := exists_realGenEigenspace_jordanBasis A
  have hnr_eq_raw : nr = ∑ μ ∈ hfinR.toFinset, Module.finrank ℝ (Module.End.maxGenEigenspace f μ) :=
    finrank_realGenEigenspaceSubmodule A
  have hVr_def : Vr = ⨆ μ ∈ hfinR.toFinset, Module.End.maxGenEigenspace f μ := rfl
  generalize hFR_def : hfinR.toFinset = FR at hnr_eq_raw hVr_def
  have hFR_mem (μ : ℝ) : μ ∈ FR ↔ Module.End.maxGenEigenspace f μ ≠ ⊥ := by
    simp only [← hFR_def, Set.Finite.mem_toFinset, Set.mem_ofPred_eq]
  have hF0_eq_FR :
      ∑ γ ∈ F0, Module.finrank ℂ (Module.End.maxGenEigenspace fC γ) =
        ∑ μ ∈ FR, Module.finrank ℝ (Module.End.maxGenEigenspace f μ) := by
    symm
    refine Finset.sum_nbij (fun μ : ℝ ↦ (μ : ℂ)) ?_ ?_ ?_ ?_
    · intro μ hμ
      simp only [hFR_mem] at hμ
      dsimp only [F0]
      simp only [Finset.mem_filter, hFC_mem]
      refine ⟨fun hbot ↦ hμ ?_, Complex.ofReal_im μ⟩
      rw [eq_bot_iff]
      intro v hv
      have hcv := (mem_maxGenEigenspace_ofReal_iff A μ v).mpr hv
      change embedRealVec v ∈ Module.End.maxGenEigenspace fC (μ : ℂ) at hcv
      rw [hbot] at hcv
      have hcv0 : embedRealVec v = 0 := (Submodule.mem_bot ℂ).mp hcv
      exact (Submodule.mem_bot ℝ).mpr (embedRealVec_injective (hcv0.trans (map_zero _).symm))
    · intro _ _ _ _ h
      exact Complex.ofReal_inj.mp h
    · intro γ hγ
      dsimp only [F0] at hγ
      simp only [Finset.mem_coe, Finset.mem_filter, hFC_mem] at hγ
      have hγ_re : ((γ.re : ℝ) : ℂ) = γ := Complex.ext rfl hγ.2.symm
      refine ⟨γ.re, ?_, hγ_re⟩
      simp only [Finset.mem_coe, hFR_mem]
      intro hbot
      apply hγ.1
      rw [eq_bot_iff]
      intro u hu
      simp only [Module.End.mem_maxGenEigenspace] at hu
      obtain ⟨m, hm⟩ := hu
      rw [← hγ_re] at hm
      have hre_mem : reVec u ∈ Module.End.maxGenEigenspace f γ.re := by
        simp only [Module.End.mem_maxGenEigenspace]
        exact ⟨m, by rw [← reVec_fC_sub_ofReal_pow, hm, map_zero]⟩
      have him_mem : negImVec u ∈ Module.End.maxGenEigenspace f γ.re := by
        simp only [Module.End.mem_maxGenEigenspace]
        exact ⟨m, by rw [← negImVec_fC_sub_ofReal_pow, hm, map_zero]⟩
      rw [hbot] at hre_mem him_mem
      have hre0 : reVec u = 0 := (Submodule.mem_bot ℝ).mp hre_mem
      have him0 : negImVec u = 0 := (Submodule.mem_bot ℝ).mp him_mem
      apply (Submodule.mem_bot ℂ).mpr
      ext k
      exact Complex.ext (congrFun hre0 k) (neg_eq_zero.mp (congrFun him0 k))
    · intro μ _
      exact (finrank_maxGenEigenspace_ofReal A μ).symm
  -- Complex-conjugate-pair sector
  have hmapC (γ : Fpos) :
      Set.MapsTo (fC - algebraMap ℂ (Module.End ℂ (Fin n → ℂ)) γ.val)
        (Module.End.maxGenEigenspace fC γ.val) (Module.End.maxGenEigenspace fC γ.val) :=
    Module.End.mapsTo_maxGenEigenspace_of_comm (Algebra.mul_sub_algebraMap_commutes fC γ.val) γ.val
  have hnilC (γ : Fpos) :
      IsNilpotent
        ((fC - algebraMap ℂ (Module.End ℂ (Fin n → ℂ)) γ.val).restrict (hmapC γ)) :=
    Module.End.isNilpotent_restrict_maxGenEigenspace_sub_algebraMap fC γ.val (hmapC γ)
  let ιC : Fpos → Type := fun γ ↦ (Module.End.exists_jordanChainBasis (hnilC γ)).choose
  let instFC : ∀ γ : Fpos, Fintype (ιC γ) :=
    fun γ ↦ (Module.End.exists_jordanChainBasis (hnilC γ)).choose_spec.choose
  let cC : ∀ γ : Fpos,
      Module.End.JordanChainBasis
        ((fC - algebraMap ℂ (Module.End ℂ (Fin n → ℂ)) γ.val).restrict (hmapC γ)) (ιC γ) :=
    fun γ ↦ Classical.choice
      (Module.End.exists_jordanChainBasis (hnilC γ)).choose_spec.choose_spec
  let Ωc := Σ γ : Fpos, ιC γ
  let p_c : ℕ := Fintype.card Ωc
  let eΩc : Fin p_c ≃ Ωc := (Fintype.equivFin Ωc).symm
  let s : Fin p_c → ℕ := fun j ↦ (cC (eΩc j).1).len (eΩc j).2
  let α : Fin p_c → ℝ := fun j ↦ (eΩc j).1.val.re
  let β : Fin p_c → ℝ := fun j ↦ (eΩc j).1.val.im
  have hs_pos (j : Fin p_c) : 0 < s j := (cC (eΩc j).1).len_pos (eΩc j).2
  have hβ_pos (j : Fin p_c) : 0 < β j := (Finset.mem_filter.mp (eΩc j).1.property).2
  let nc : ℕ := ∑ j : Fin p_c, 2 * s j
  have hnc_eq : nc = ∑ γ ∈ Fpos, 2 * Module.finrank ℂ (Module.End.maxGenEigenspace fC γ) := by
    dsimp only [nc]
    rw [← Finset.mul_sum]
    conv_rhs => rw [← Finset.mul_sum]
    congr 1
    dsimp only [s]
    rw [Equiv.sum_comp eΩc (fun x : Ωc ↦ (cC x.1).len x.2), Fintype.sum_sigma,
      ← Finset.sum_coe_sort Fpos (fun γ ↦ Module.finrank ℂ (Module.End.maxGenEigenspace fC γ))]
    exact Finset.sum_congr rfl fun γ _ ↦ ((cC γ).finrank_eq_sum_len).symm
  have hsum : (∑ i, r i) + (∑ j, 2 * s j) = n := by
    calc
      (∑ i, r i) + (∑ j, 2 * s j) = nr + nc := by rw [hsum_r]
      _ = (∑ μ ∈ FR, Module.finrank ℝ (Module.End.maxGenEigenspace f μ)) +
            ∑ γ ∈ Fpos, 2 * Module.finrank ℂ (Module.End.maxGenEigenspace fC γ) := by
          rw [hnr_eq_raw, hnc_eq]
      _ = (∑ γ ∈ F0, Module.finrank ℂ (Module.End.maxGenEigenspace fC γ)) +
            ∑ γ ∈ Fpos, 2 * Module.finrank ℂ (Module.End.maxGenEigenspace fC γ) := by
          rw [← hF0_eq_FR]
      _ = (∑ γ ∈ F0, Module.finrank ℂ (Module.End.maxGenEigenspace fC γ)) +
            (∑ γ ∈ Fpos, Module.finrank ℂ (Module.End.maxGenEigenspace fC γ)) +
            (∑ γ ∈ Fneg, Module.finrank ℂ (Module.End.maxGenEigenspace fC γ)) := by
          rw [hneg_eq_pos]
          simp only [two_mul]
          rw [Finset.sum_add_distrib, ← add_assoc]
      _ = ∑ γ ∈ FC, Module.finrank ℂ (Module.End.maxGenEigenspace fC γ) := hpartC.symm
      _ = n := hdimC
  -- Assemble combined basis of `Fin n → ℝ`
  let uVec (j : Fin p_c) (m : Fin (s j)) : Fin n → ℂ :=
    (((cC (eΩc j).1).basis ⟨(eΩc j).2, Fin.rev m⟩ : Module.End.maxGenEigenspace fC (eΩc j).1.val) :
      Fin n → ℂ)
  have huVec_act (j : Fin p_c) (m : Fin (s j)) :
      fC (uVec j m) =
        (eΩc j).1.val • uVec j m +
          if hm : 0 < (m : ℕ) then uVec j ⟨(m : ℕ) - 1, by have := m.isLt; omega⟩ else 0 := by
    let γ := (eΩc j).1
    let idx := (eΩc j).2
    let fγ := (fC - algebraMap ℂ (Module.End ℂ (Fin n → ℂ)) γ.val).restrict (hmapC γ)
    let x : Module.End.maxGenEigenspace fC γ.val := (cC γ).basis ⟨idx, Fin.rev m⟩
    have hx_sub : (fγ x : Fin n → ℂ) = fC (x : Fin n → ℂ) - γ.val • (x : Fin n → ℂ) := by
      change (fC - algebraMap ℂ (Module.End ℂ (Fin n → ℂ)) γ.val) (x : Fin n → ℂ) = _
      simp [Module.algebraMap_end_apply]
    change fC (x : Fin n → ℂ) = γ.val • (x : Fin n → ℂ) + _
    rw [← add_sub_cancel (γ.val • (x : Fin n → ℂ)) (fC (x : Fin n → ℂ)), ← hx_sub]
    congr 1
    have happ := (cC γ).apply_basis idx (Fin.rev m)
    change fγ x = _ at happ
    rw [happ]
    have hmlt : (m : ℕ) < s j := m.isLt
    have hlen_sj : (cC γ).len idx = s j := rfl
    split_ifs with hlt hm
    · have h1 : (Fin.rev m : ℕ) + 1 =
          ((Fin.rev ⟨(m : ℕ) - 1, by omega⟩ : Fin ((cC γ).len idx)) : ℕ) := by
        simp only [Fin.val_rev, hlen_sj]
        omega
      exact congrArg (fun z ↦ (((cC γ).basis ⟨idx, z⟩ :
        Module.End.maxGenEigenspace fC γ.val) : Fin n → ℂ)) (Fin.ext h1)
    · have hlt' : s j - ((m : ℕ) + 1) + 1 < s j := by simpa only [Fin.val_rev, hlen_sj] using hlt
      omega
    · have hlt' : ¬ (s j - ((m : ℕ) + 1) + 1 < s j) := by
        simpa only [Fin.val_rev, hlen_sj] using hlt
      omega
    · rfl
  let Idx := Fin nr ⊕ Σ j : Fin p_c, Fin (2 * s j)
  let fam : Idx → Fin n → ℝ
    | Sum.inl a => (br a : Fin n → ℝ)
    | Sum.inr ⟨j, t⟩ =>
      let m : Fin (s j) := ⟨(t : ℕ) / 2, by have := t.isLt; omega⟩
      if (t : ℕ) % 2 = 0 then reVec (uVec j m) else negImVec (uVec j m)
  have huVec_indep (γ : ℂ) (hγ_FC : γ ∈ FC) (hγ_im : 0 < γ.im) :
      LinearIndependent ℂ
        (fun x : Sigma (fun p : {j : Fin p_c // (eΩc j).1.val = γ} ↦ Fin (s p.val)) ↦
          uVec x.1.val x.2) := by
    let γF : Fpos := ⟨γ, Finset.mem_filter.mpr ⟨hγ_FC, hγ_im⟩⟩
    let castΩc (ω : Ωc) (h : ω.1 = γF) : ιC γF := by
      rcases ω with ⟨γ', idx⟩
      dsimp only at h
      cases h
      exact idx
    have castΩc_spec (ω : Ωc) (h : ω.1 = γF) : (⟨γF, castΩc ω h⟩ : Ωc) = ω := by
      rcases ω with ⟨γ', idx⟩; dsimp only at h; cases h; rfl
    have castΩc_len (ω : Ωc) (h : ω.1 = γF) :
        (cC γF).len (castΩc ω h) = (cC ω.1).len ω.2 := by
      rcases ω with ⟨γ', idx⟩; dsimp only at h; cases h; rfl
    have castΩc_basis (ω : Ωc) (h : ω.1 = γF) (k : Fin ((cC γF).len (castΩc ω h))) :
        (((cC γF).basis ⟨castΩc ω h, k⟩ : Module.End.maxGenEigenspace fC γF.val) : Fin n → ℂ) =
          (((cC ω.1).basis ⟨ω.2, finCongr (castΩc_len ω h) k⟩ :
            Module.End.maxGenEigenspace fC ω.1.val) : Fin n → ℂ) := by
      rcases ω with ⟨γ', idx⟩; dsimp only at h; cases h; rfl
    let φ :
        Sigma (fun p : {j : Fin p_c // (eΩc j).1.val = γ} ↦ Fin (s p.val)) →
          Sigma (fun idx : ιC γF ↦ Fin ((cC γF).len idx)) :=
      fun ⟨⟨j, hj⟩, m⟩ ↦
        ⟨castΩc (eΩc j) (Subtype.ext hj),
          (finCongr (castΩc_len (eΩc j) (Subtype.ext hj))).symm (Fin.rev m)⟩
    have hφ_inj : Function.Injective φ := by
      rintro ⟨⟨j₁, hj₁⟩, m₁⟩ ⟨⟨j₂, hj₂⟩, m₂⟩ h
      have hidx : castΩc (eΩc j₁) (Subtype.ext hj₁) = castΩc (eΩc j₂) (Subtype.ext hj₂) :=
        congrArg Sigma.fst h
      have hj_eq : j₁ = j₂ := eΩc.injective (by
        rw [← castΩc_spec (eΩc j₁) (Subtype.ext hj₁), ← castΩc_spec (eΩc j₂) (Subtype.ext hj₂),
          hidx])
      subst hj_eq
      have hk :
          (finCongr (castΩc_len (eΩc j₁) (Subtype.ext hj₁))).symm (Fin.rev m₁) =
            (finCongr (castΩc_len (eΩc j₁) (Subtype.ext hj₁))).symm (Fin.rev m₂) :=
        eq_of_heq (Sigma.mk.inj_iff.mp h).2
      have hm_eq : m₁ = m₂ := Fin.rev_injective ((finCongr _).symm.injective hk)
      subst hm_eq
      rfl
    have hcomp :
        (fun x : Sigma (fun p : {j : Fin p_c // (eΩc j).1.val = γ} ↦ Fin (s p.val)) ↦
            uVec x.1.val x.2) =
          (fun y : Sigma (fun idx : ιC γF ↦ Fin ((cC γF).len idx)) ↦
            ((Module.End.maxGenEigenspace fC γF.val).subtype ((cC γF).basis y))) ∘ φ := by
      funext ⟨⟨j, hj⟩, m⟩
      dsimp only [Function.comp_apply, φ, uVec, Submodule.coe_subtype]
      rw [castΩc_basis (eΩc j) (Subtype.ext hj), Equiv.apply_symm_apply]
    rw [hcomp]
    exact ((cC γF).basis.linearIndependent.map' _ (Submodule.ker_subtype _)).comp φ hφ_inj
  have hfam_ind : LinearIndependent ℝ fam :=
    linearIndependent_realJordanBasis A hFC_mem hFR_mem
      (fun a ↦ (br a : Fin n → ℝ))
      (br.linearIndependent.map' Vr.subtype (Submodule.ker_subtype Vr))
      (fun a ↦ by rw [← hVr_def]; exact (br a).property)
      s (fun j ↦ (eΩc j).1.val)
      (fun j ↦ (Finset.mem_filter.mp (eΩc j).1.property).1)
      (fun j ↦ (Finset.mem_filter.mp (eΩc j).1.property).2)
      uVec
      (fun j m ↦ ((cC (eΩc j).1).basis ⟨(eΩc j).2, Fin.rev m⟩).property)
      huVec_indep
  have hcomplex_act (j : Fin p_c) (t₂ : Fin (2 * s j)) :
      f (fam (Sum.inr ⟨j, t₂⟩)) =
        ∑ t₁ : Fin (2 * s j),
          complexRealJordanBlock (s j) (α j) (β j) t₁ t₂ • fam (Sum.inr ⟨j, t₁⟩) := by
    let lin : (Fin (2 * s j) → ℝ) →ₗ[ℝ] (Fin n → ℝ) :=
      { toFun := fun w ↦ ∑ t₁ : Fin (2 * s j), w t₁ • fam (Sum.inr ⟨j, t₁⟩)
        map_add' := fun _ _ ↦ by simp [add_smul, Finset.sum_add_distrib]
        map_smul' := fun _ _ ↦ by simp [smul_smul, Finset.smul_sum] }
    have hlin_single (t₁ : Fin (2 * s j)) :
        lin (Pi.single t₁ 1) = fam (Sum.inr ⟨j, t₁⟩) := by
      change (∑ t : Fin (2 * s j),
        (Pi.single t₁ (1 : ℝ) : Fin (2 * s j) → ℝ) t • fam (Sum.inr ⟨j, t⟩)) = _
      rw [Finset.sum_eq_single t₁]
      · simp
      · intro t _ ht; simp [Pi.single_eq_of_ne ht]
      · intro hmem; exact False.elim (hmem (Finset.mem_univ t₁))
    have hcol := congrArg lin (complexRealJordanBlock_col_sum (s j) (α j) (β j) t₂)
    have hcol_lhs :
        lin (∑ t₁ : Fin (2 * s j),
          complexRealJordanBlock (s j) (α j) (β j) t₁ t₂ • (Pi.single t₁ (1 : ℝ) :
            Fin (2 * s j) → ℝ)) =
          ∑ t₁ : Fin (2 * s j),
            complexRealJordanBlock (s j) (α j) (β j) t₁ t₂ • fam (Sum.inr ⟨j, t₁⟩) := by
      rw [map_sum]
      exact Finset.sum_congr rfl fun t₁ _ ↦ by rw [map_smul, hlin_single]
    rw [hcol_lhs] at hcol
    rw [hcol]
    let m₂ : Fin (s j) := ⟨(t₂ : ℕ) / 2, by have := t₂.isLt; omega⟩
    have hfam_even (k : Fin (s j)) :
        fam (Sum.inr ⟨j, ⟨2 * (k : ℕ), by have := k.isLt; omega⟩⟩) = reVec (uVec j k) := by
      dsimp only [fam]
      have hmod : (2 * (k : ℕ)) % 2 = 0 := by omega
      have hdiv : (⟨(2 * (k : ℕ)) / 2, by have := k.isLt; omega⟩ : Fin (s j)) = k :=
        Fin.ext (by dsimp only; omega)
      simp [hmod]
    have hfam_odd (k : Fin (s j)) :
        fam (Sum.inr ⟨j, ⟨2 * (k : ℕ) + 1, by have := k.isLt; omega⟩⟩) = negImVec (uVec j k) := by
      dsimp only [fam]
      have hmod : (2 * (k : ℕ) + 1) % 2 ≠ 0 := by omega
      have hdiv : (⟨(2 * (k : ℕ) + 1) / 2, by have := k.isLt; omega⟩ : Fin (s j)) = k :=
        Fin.ext (by dsimp only; omega)
      simp [hdiv]
    rcases Nat.mod_two_eq_zero_or_one (t₂ : ℕ) with hmod₂ | hmod₂
    · have hfam_t₂ : fam (Sum.inr ⟨j, t₂⟩) = reVec (uVec j m₂) := by
        dsimp only [fam]; simp [hmod₂, m₂]
      have hre := congrArg reVec (huVec_act j m₂)
      rw [reVec_fC, reVec_smul_add] at hre
      change f (reVec (uVec j m₂)) =
        α j • reVec (uVec j m₂) + β j • negImVec (uVec j m₂) +
          reVec (if hm : 0 < (m₂ : ℕ) then uVec j ⟨(m₂ : ℕ) - 1, by have := m₂.isLt; omega⟩ else 0)
        at hre
      rw [hfam_t₂, hre]
      simp only [hmod₂, ↓reduceIte, map_add, map_smul, hlin_single]
      rw [hfam_even m₂, hfam_odd m₂]
      congr 1
      split_ifs with hm
      · rw [hlin_single]
        exact (hfam_even ⟨(m₂ : ℕ) - 1, by have := m₂.isLt; omega⟩).symm
      · simp
    · have hne0 : (t₂ : ℕ) % 2 ≠ 0 := by omega
      have hfam_t₂ : fam (Sum.inr ⟨j, t₂⟩) = negImVec (uVec j m₂) := by
        dsimp only [fam]; simp [hne0, m₂]
      have him := congrArg negImVec (huVec_act j m₂)
      rw [negImVec_fC, negImVec_smul_add] at him
      change f (negImVec (uVec j m₂)) =
        (-β j) • reVec (uVec j m₂) + α j • negImVec (uVec j m₂) +
          negImVec
            (if hm : 0 < (m₂ : ℕ) then uVec j ⟨(m₂ : ℕ) - 1, by have := m₂.isLt; omega⟩ else 0)
        at him
      rw [hfam_t₂, him]
      simp only [hne0, ↓reduceIte, map_add, map_smul, hlin_single]
      rw [hfam_even m₂, hfam_odd m₂]
      congr 1
      split_ifs with hm
      · rw [hlin_single]
        exact (hfam_odd ⟨(m₂ : ℕ) - 1, by have := m₂.isLt; omega⟩).symm
      · simp
  exact ⟨p_r, p_c, r, lam, s, α, β, hsum, hr_pos, hs_pos, hβ_pos,
    isSimilar_realJordanNormalMatrix_of_basis A hsum_r hsum fam hfam_ind hfr_br_base hcomplex_act⟩

end RealExistence

end Matrix
