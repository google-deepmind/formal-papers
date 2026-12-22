/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The PaperLib contributors
-/
module

public import PaperLib.Analysis.StarAlgebra.PositiveSquareRoot
public import Mathlib.LinearAlgebra.Complex.Module

import Mathlib.Analysis.CStarAlgebra.GelfandDuality
import Mathlib.Analysis.SpecialFunctions.Exponential
import PaperLib.Analysis.StarAlgebra.LieTrotter
import TauCeti.Analysis.Normed.Algebra.BCH.FirstOrder
import TauCeti.Analysis.Normed.Algebra.Exponential.IdentityComponent

/-!
# Touré–Schulz–Brits Character-Generating Theorem for Unital Hermitian Banach `⋆`-Algebras

This module formalizes the Touré–Schulz–Brits character-generating theorem
(`StarAlgebra.characterGeneratingAlgHom`) on unital Hermitian complex Banach `⋆`-algebras
**without** assuming `[ContinuousStar A]`:

* `StarAlgebra.IsSpectrallyMultiplicative`: predicate asserting `φ x * φ y ∈ spectrum ℂ (x * y)`
  for all `x, y : A`.
* `StarAlgebra.characterGenerating`: the candidate functional
  `ψ x := φ (realPart x : A) + Complex.I * φ (imaginaryPart x : A)`.
* `StarAlgebra.characterGeneratingAlgHom`: for any continuous spectrally multiplicative function
  `φ : A → ℂ` with `φ 1 = 1` on a unital Hermitian complex Banach `⋆`-algebra (with possibly
  discontinuous involution), `characterGenerating φ` is a continuous character `A →ₐ[ℂ] ℂ`.
* `StarAlgebra.characterGeneratingAlgHom_eq_of_isSelfAdjoint` and
  `StarAlgebra.characterGeneratingAlgHom_eq_of_mem_connectedComponent`: agreement of
  `characterGeneratingAlgHom` with `φ` on all self-adjoint elements and on the identity component
  `connectedComponent (1 : Aˣ)`.

## References

* Rudi Brits, Muhammad Hassen, Cheick Toure, *The Multiplicative Kowalski-Slodkowski Theorem for
  Hermitian Algebras*, arXiv:2509.03663 (2025) (source licensed under CC BY 4.0).
-/

@[expose] public section

open Filter Topology
open scoped ENNReal NNReal

namespace StarAlgebra

/-! ### Spectrally multiplicative functionals -/

section SpectrallyMultiplicative

variable {A : Type*}

/-- A complex-valued function `φ : A → ℂ` on a unital complex algebra is *spectrally
multiplicative* if `φ x * φ y ∈ spectrum ℂ (x * y)` for all `x, y : A`. -/
def IsSpectrallyMultiplicative [Ring A] [Algebra ℂ A] (φ : A → ℂ) : Prop :=
  ∀ x y : A, φ x * φ y ∈ spectrum ℂ (x * y)

@[simp, grind =] theorem isSpectrallyMultiplicative_iff [Ring A] [Algebra ℂ A] (φ : A → ℂ) :
    IsSpectrallyMultiplicative φ ↔ ∀ x y : A, φ x * φ y ∈ spectrum ℂ (x * y) :=
  Iff.rfl

theorem isSpectrallyMultiplicative_neg [Ring A] [Algebra ℂ A] {φ : A → ℂ}
    (hφ : IsSpectrallyMultiplicative φ) : IsSpectrallyMultiplicative (-φ) := by
  intro x y
  simpa only [Pi.neg_apply, neg_mul_neg] using hφ x y

theorem nontrivial_of_isSpectrallyMultiplicative [Ring A] [Algebra ℂ A] {φ : A → ℂ}
    (hφ : IsSpectrallyMultiplicative φ) : Nontrivial A := by
  by_contra h
  rw [not_nontrivial_iff_subsingleton] at h
  have hmem := hφ 1 1
  rw [spectrum.of_subsingleton] at hmem
  exact hmem

theorem mem_spectrum_of_isSpectrallyMultiplicative [Ring A] [Algebra ℂ A] {φ : A → ℂ}
    (hφ : IsSpectrallyMultiplicative φ) (hone : φ 1 = 1) (x : A) :
    φ x ∈ spectrum ℂ x := by
  simpa only [mul_one, hone] using hφ x 1

theorem map_zero_of_isSpectrallyMultiplicative [Ring A] [Algebra ℂ A] {φ : A → ℂ}
    (hφ : IsSpectrallyMultiplicative φ) (hone : φ 1 = 1) : φ 0 = 0 := by
  have : Nontrivial A := nontrivial_of_isSpectrallyMultiplicative hφ
  have hmem := mem_spectrum_of_isSpectrallyMultiplicative hφ hone 0
  rwa [spectrum.zero_eq, Set.mem_singleton_iff] at hmem

theorem mul_inv_eq_one_of_isSpectrallyMultiplicative [Ring A] [Algebra ℂ A] {φ : A → ℂ}
    (hφ : IsSpectrallyMultiplicative φ) (u : Aˣ) :
    φ (u : A) * φ ((u⁻¹ : Aˣ) : A) = 1 := by
  have : Nontrivial A := nontrivial_of_isSpectrallyMultiplicative hφ
  have hmem := hφ (u : A) ((u⁻¹ : Aˣ) : A)
  rw [Units.mul_inv, spectrum.one_eq, Set.mem_singleton_iff] at hmem
  exact hmem

theorem ne_zero_of_isSpectrallyMultiplicative_of_unit [Ring A] [Algebra ℂ A] {φ : A → ℂ}
    (hφ : IsSpectrallyMultiplicative φ) (u : Aˣ) :
    φ (u : A) ≠ 0 := by
  intro hz
  have h1 := mul_inv_eq_one_of_isSpectrallyMultiplicative hφ u
  rw [hz, zero_mul] at h1
  exact zero_ne_one h1

theorem im_eq_zero_of_isSpectrallyMultiplicative [Ring A] [StarRing A] [Algebra ℂ A]
    [IsHermitianStarAlgebra A] {φ : A → ℂ} (hφ : IsSpectrallyMultiplicative φ) (hone : φ 1 = 1)
    {h : A} (hh : IsSelfAdjoint h) : (φ h).im = 0 :=
  IsHermitianStarAlgebra.im_eq_zero_of_isSelfAdjoint hh _
    (mem_spectrum_of_isSpectrallyMultiplicative hφ hone h)

end SpectrallyMultiplicative

/-! ### Symmetric spectral-multiplication pairs and unit-shift exponential laws -/

section UnitShiftExponential

private lemma spectrum_unit_conj {A : Type*} [Ring A] [Algebra ℂ A] (u : Aˣ) (a : A) :
    spectrum ℂ ((u : A) * a * ((u⁻¹ : Aˣ) : A)) = spectrum ℂ a := by
  ext z
  simp only [spectrum.mem_iff]
  have hid : algebraMap ℂ A z - (u : A) * a * ((u⁻¹ : Aˣ) : A) =
      (u : A) * (algebraMap ℂ A z - a) * ((u⁻¹ : Aˣ) : A) := by
    rw [mul_sub, sub_mul, ← Algebra.commutes, mul_assoc (algebraMap ℂ A z) (u : A), Units.mul_inv,
      mul_one]
  rw [hid, (u⁻¹ : Aˣ).isUnit.mul_right_iff, u.isUnit.mul_left_iff]

private def IsSpecMulPair {A : Type*} [Ring A] [Algebra ℂ A] (f g : A → ℂ) : Prop :=
  (∀ x y : A, f x * g y ∈ spectrum ℂ (x * y)) ∧
    (∀ x y : A, g x * f y ∈ spectrum ℂ (x * y)) ∧ f 1 = 1 ∧ g 1 = 1

private lemma IsSpecMulPair.symm {A : Type*} [Ring A] [Algebra ℂ A] {f g : A → ℂ}
    (h : IsSpecMulPair f g) : IsSpecMulPair g f :=
  ⟨h.2.1, h.1, h.2.2.2, h.2.2.1⟩

private lemma IsSpecMulPair.mem_spectrum_left {A : Type*} [Ring A] [Algebra ℂ A] {f g : A → ℂ}
    (h : IsSpecMulPair f g) (x : A) : f x ∈ spectrum ℂ x := by
  simpa only [mul_one, h.2.2.2] using h.1 x 1

private lemma IsSpecMulPair.im_eq_zero_left {A : Type*} [Ring A] [StarRing A] [Algebra ℂ A]
    [IsHermitianStarAlgebra A] {f g : A → ℂ} (h : IsSpecMulPair f g) {m : A}
    (hm : IsSelfAdjoint m) : (f m).im = 0 :=
  IsHermitianStarAlgebra.im_eq_zero_of_isSelfAdjoint hm _ (h.mem_spectrum_left m)

private noncomputable def bicommutantValAlgHom {A : Type*} [NormedRing A] [NormedAlgebra ℂ A]
    {S : Set A} (hS : ∀ a ∈ S, ∀ b ∈ S, a * b = b * a) :
    Subalgebra.CommBicommutant hS →ₐ[ℂ] A where
  toFun := Subalgebra.CommBicommutant.val
  map_one' := rfl
  map_mul' _ _ := rfl
  map_zero' := rfl
  map_add' _ _ := rfl
  commutes' _ := rfl

private lemma continuous_bicommutantValAlgHom {A : Type*} [NormedRing A] [NormedAlgebra ℂ A]
    {S : Set A} (hS : ∀ a ∈ S, ∀ b ∈ S, a * b = b * a) :
    Continuous (bicommutantValAlgHom hS) :=
  Metric.continuous_iff.mpr fun _ ε hε ↦ ⟨ε, hε, fun _ hy ↦ hy⟩

private lemma singleton_commute {A : Type*} [Mul A] (h : A) :
    ∀ a ∈ ({h} : Set A), ∀ b ∈ ({h} : Set A), a * b = b * a :=
  fun _ ha _ hb ↦ ha ▸ hb ▸ rfl

private abbrev SingleBicommutant {A : Type*} [NormedRing A] [NormedAlgebra ℂ A] (h : A) : Type _ :=
  Subalgebra.CommBicommutant (singleton_commute h)

private noncomputable def singleBicommutantElem {A : Type*} [NormedRing A] [NormedAlgebra ℂ A]
    (h : A) : SingleBicommutant h :=
  ⟨h, Subalgebra.subset_bicommutant (singleton_commute h) rfl⟩

private lemma exists_real_character_on_bicommutant {A : Type*} [NormedRing A] [StarRing A]
    [NormedAlgebra ℂ A] [CompleteSpace A] [IsHermitianStarAlgebra A] {h : A}
    (hh : IsSelfAdjoint h) (b : SingleBicommutant h) {z : ℂ} (hz : z ∈ spectrum ℂ b.val) :
    ∃ (χ : WeakDual.characterSpace ℂ (SingleBicommutant h)) (γ : ℝ),
      χ b = z ∧ χ (singleBicommutantElem h) = (γ : ℂ) := by
  rw [← Subalgebra.CommBicommutant.spectrum_eq b] at hz
  obtain ⟨χ, hχb⟩ := WeakDual.CharacterSpace.mem_spectrum_iff_exists.mp hz
  have hh_spec : χ (singleBicommutantElem h) ∈ spectrum ℂ h := by
    change χ (singleBicommutantElem h) ∈ spectrum ℂ (singleBicommutantElem h).val
    rw [← Subalgebra.CommBicommutant.spectrum_eq (singleBicommutantElem h)]
    exact WeakDual.CharacterSpace.mem_spectrum_iff_exists.mpr ⟨χ, rfl⟩
  have hh_im := IsHermitianStarAlgebra.im_eq_zero_of_isSelfAdjoint hh _ hh_spec
  refine ⟨χ, (χ (singleBicommutantElem h)).re, hχb, Complex.ext rfl (by simpa using hh_im)⟩

private lemma characterSpace_map_exp {B : Type*} [NormedCommRing B] [NormedAlgebra ℂ B]
    [CompleteSpace B] (χ : WeakDual.characterSpace ℂ B) (u : B) :
    χ (NormedSpace.exp u) = Complex.exp (χ u) := by
  let +nondep : NormedAlgebra ℚ B := RestrictScalars.normedAlgebra ℚ ℂ B
  rw [Complex.exp_eq_exp_ℂ]
  exact NormedSpace.map_exp χ (map_continuous χ) u

private lemma val_exp_bicommutant {A : Type*} [NormedRing A] [NormedAlgebra ℂ A]
    [CompleteSpace A] {S : Set A} (hS : ∀ a ∈ S, ∀ b ∈ S, a * b = b * a)
    (u : Subalgebra.CommBicommutant hS) :
    (NormedSpace.exp u).val = NormedSpace.exp u.val := by
  let +nondep : NormedAlgebra ℚ A := RestrictScalars.normedAlgebra ℚ ℂ A
  let +nondep : NormedAlgebra ℚ (Subalgebra.CommBicommutant hS) :=
    RestrictScalars.normedAlgebra ℚ ℂ (Subalgebra.CommBicommutant hS)
  exact NormedSpace.map_exp (bicommutantValAlgHom hS) (continuous_bicommutantValAlgHom hS) u

private noncomputable def singleBicommutantExp {A : Type*} [NormedRing A] [NormedAlgebra ℂ A]
    (h : A) (c : ℂ) : SingleBicommutant h := by
  let +nondep : NormedAlgebra ℚ (SingleBicommutant h) :=
    RestrictScalars.normedAlgebra ℚ ℂ (SingleBicommutant h)
  exact NormedSpace.exp (c • singleBicommutantElem h)

private lemma val_singleBicommutantExp {A : Type*} [NormedRing A] [NormedAlgebra ℂ A]
    [CompleteSpace A] (h : A) (c : ℂ) :
    (singleBicommutantExp h c).val =
      let +nondep : NormedAlgebra ℚ A := RestrictScalars.normedAlgebra ℚ ℂ A
      NormedSpace.exp (c • h) := by
  let +nondep : NormedAlgebra ℚ A := RestrictScalars.normedAlgebra ℚ ℂ A
  let +nondep : NormedAlgebra ℚ (SingleBicommutant h) :=
    RestrictScalars.normedAlgebra ℚ ℂ (SingleBicommutant h)
  dsimp only [singleBicommutantExp]; rw [val_exp_bicommutant]; rfl

private lemma characterSpace_singleBicommutantExp {A : Type*} [NormedRing A] [NormedAlgebra ℂ A]
    [CompleteSpace A] {h : A} (χ : WeakDual.characterSpace ℂ (SingleBicommutant h)) (c : ℂ) :
    χ (singleBicommutantExp h c) = Complex.exp (c * χ (singleBicommutantElem h)) := by
  let +nondep : NormedAlgebra ℚ (SingleBicommutant h) :=
    RestrictScalars.normedAlgebra ℚ ℂ (SingleBicommutant h)
  change χ (NormedSpace.exp (c • singleBicommutantElem h)) = _
  rw [characterSpace_map_exp, map_smul, smul_eq_mul]

private lemma IsSpecMulPair.im_add_real_mul_I_smul_one {A : Type*} [NormedRing A] [StarRing A]
    [NormedAlgebra ℂ A] [CompleteSpace A] [IsHermitianStarAlgebra A] {f g : A → ℂ}
    (hfg : IsSpecMulPair f g) {h : A} (hh : IsSelfAdjoint h) (r : ℝ) :
    (f (h + ((r : ℂ) * Complex.I) • (1 : A))).im = r := by
  let b : SingleBicommutant h :=
    singleBicommutantElem h + ((r : ℂ) * Complex.I) • (1 : SingleBicommutant h)
  have hz : f (h + ((r : ℂ) * Complex.I) • (1 : A)) ∈ spectrum ℂ b.val := hfg.mem_spectrum_left _
  obtain ⟨χ, γ, hχb, hχh⟩ := exists_real_character_on_bicommutant hh b hz
  have hcalc : f (h + ((r : ℂ) * Complex.I) • (1 : A)) = (γ : ℂ) + (r : ℂ) * Complex.I := by
    rw [← hχb]; dsimp only [b]; simp only [map_add, map_smul, map_one, hχh, smul_eq_mul, mul_one]
  rw [hcalc]; simp

private lemma IsSpecMulPair.apply_exp_real_smul {A : Type*} [NormedRing A] [StarRing A]
    [NormedAlgebra ℂ A] [CompleteSpace A] [IsHermitianStarAlgebra A] {f g : A → ℂ}
    (hfg : IsSpecMulPair f g) {h : A} (hh : IsSelfAdjoint h) (t : ℝ) :
    f (NormedSpace.exp ((t : ℂ) • h)) =
      Complex.exp ((t : ℂ) * ((g (h + Complex.I • (1 : A))).re : ℂ)) := by
  let +nondep : NormedAlgebra ℚ A := RestrictScalars.normedAlgebra ℚ ℂ A
  let b₁ : SingleBicommutant h := singleBicommutantExp h (t : ℂ)
  have hz₁ : f (NormedSpace.exp ((t : ℂ) • h)) ∈ spectrum ℂ b₁.val := by
    rw [show b₁.val = NormedSpace.exp ((t : ℂ) • h) from val_singleBicommutantExp h (t : ℂ)]
    exact hfg.mem_spectrum_left _
  obtain ⟨χ₀, γ₀, hχ₀b, hχ₀h⟩ := exists_real_character_on_bicommutant hh b₁ hz₁
  have hf_eq : f (NormedSpace.exp ((t : ℂ) • h)) = (Real.exp (t * γ₀) : ℂ) := by
    rw [← hχ₀b]
    dsimp only [b₁]
    rw [characterSpace_singleBicommutantExp, hχ₀h, ← Complex.ofReal_mul, Complex.ofReal_exp]
  set α : ℝ := Real.exp (t * γ₀)
  have hα_pos : 0 < α := Real.exp_pos _
  let b₂ : SingleBicommutant h :=
    singleBicommutantExp h (t : ℂ) *
      (singleBicommutantElem h + Complex.I • (1 : SingleBicommutant h))
  have hz₂ : f (NormedSpace.exp ((t : ℂ) • h)) * g (h + Complex.I • (1 : A)) ∈
      spectrum ℂ b₂.val := by
    rw [show b₂.val = NormedSpace.exp ((t : ℂ) • h) * (h + Complex.I • (1 : A)) by
      dsimp only [b₂]
      rw [Subalgebra.CommBicommutant.val_mul, val_singleBicommutantExp]
      rfl]
    exact hfg.1 _ _
  obtain ⟨χ, γ, hχb, hχh⟩ := exists_real_character_on_bicommutant hh b₂ hz₂
  have hprod : (α : ℂ) * g (h + Complex.I • (1 : A)) =
      (Real.exp (t * γ) : ℂ) * ((γ : ℂ) + Complex.I) := by
    rw [← hf_eq, ← hχb]
    dsimp only [b₂]
    rw [map_mul, characterSpace_singleBicommutantExp, map_add, map_smul, map_one, hχh,
      smul_eq_mul, mul_one, ← Complex.ofReal_mul, Complex.ofReal_exp]
  have hg_im : (g (h + Complex.I • (1 : A))).im = 1 := by
    simpa only [Complex.ofReal_one, one_mul] using
      hfg.symm.im_add_real_mul_I_smul_one hh 1
  set cR : ℝ := (g (h + Complex.I • (1 : A))).re
  have hg_eq : g (h + Complex.I • (1 : A)) = (cR : ℂ) + Complex.I :=
    Complex.ext (by simp [cR]) (by simpa [cR] using hg_im)
  rw [hg_eq] at hprod
  have him := congrArg Complex.im hprod
  have hre := congrArg Complex.re hprod
  simp only [Complex.mul_im, Complex.ofReal_re, Complex.ofReal_im, Complex.add_im, Complex.I_im,
    mul_one, add_zero, zero_mul, zero_add] at him
  simp only [Complex.mul_re, Complex.ofReal_re, Complex.ofReal_im, Complex.add_re, Complex.I_re,
    sub_zero, add_zero, zero_mul] at hre
  have hγ_eq : γ = cR := by
    rw [← him] at hre
    exact (mul_left_cancel₀ hα_pos.ne' hre).symm
  rw [hf_eq, him, hγ_eq, ← Complex.ofReal_mul, Complex.ofReal_exp]

private lemma IsSpecMulPair.apply_add_nonzero_real_mul_I_smul_one {A : Type*} [NormedRing A]
    [StarRing A] [NormedAlgebra ℂ A] [CompleteSpace A] [IsHermitianStarAlgebra A] {f g : A → ℂ}
    (hfg : IsSpecMulPair f g) {h : A} (hh : IsSelfAdjoint h) {r : ℝ} (hr : r ≠ 0) :
    f (h + ((r : ℂ) * Complex.I) • (1 : A)) =
      ((f (h + Complex.I • (1 : A))).re : ℂ) + (r : ℂ) * Complex.I := by
  let +nondep : NormedAlgebra ℚ A := RestrictScalars.normedAlgebra ℚ ℂ A
  let b : SingleBicommutant h :=
    (singleBicommutantElem h + ((r : ℂ) * Complex.I) • (1 : SingleBicommutant h)) *
      singleBicommutantExp h 1
  have hz : f (h + ((r : ℂ) * Complex.I) • (1 : A)) * g (NormedSpace.exp ((1 : ℂ) • h)) ∈
      spectrum ℂ b.val := by
    rw [show b.val = (h + ((r : ℂ) * Complex.I) • (1 : A)) * NormedSpace.exp ((1 : ℂ) • h) by
      dsimp only [b]
      rw [Subalgebra.CommBicommutant.val_mul, val_singleBicommutantExp]
      rfl]
    exact hfg.1 _ _
  obtain ⟨χ, γ, hχb, hχh⟩ := exists_real_character_on_bicommutant hh b hz
  set cL : ℝ := (f (h + Complex.I • (1 : A))).re
  have hg_exp : g (NormedSpace.exp ((1 : ℂ) • h)) = (Real.exp cL : ℂ) := by
    have h1 := hfg.symm.apply_exp_real_smul hh 1
    simpa [cL, ← Complex.ofReal_exp] using h1
  set d : ℝ := (f (h + ((r : ℂ) * Complex.I) • (1 : A))).re
  have hf_eq : f (h + ((r : ℂ) * Complex.I) • (1 : A)) = (d : ℂ) + (r : ℂ) * Complex.I :=
    Complex.ext (by simp [d]) (by simpa [d] using hfg.im_add_real_mul_I_smul_one hh r)
  have hprod : ((d : ℂ) + (r : ℂ) * Complex.I) * (Real.exp cL : ℂ) =
      ((γ : ℂ) + (r : ℂ) * Complex.I) * (Real.exp γ : ℂ) := by
    rw [← hf_eq, ← hg_exp, ← hχb]
    dsimp only [b]
    rw [map_mul, map_add, map_smul, map_one, characterSpace_singleBicommutantExp, hχh, smul_eq_mul,
      one_mul, mul_one, ← Complex.ofReal_exp]
  have him := congrArg Complex.im hprod
  have hre := congrArg Complex.re hprod
  simp only [Complex.mul_im, Complex.add_im, Complex.ofReal_im, Complex.ofReal_re, Complex.I_im,
    Complex.I_re, mul_one, mul_zero, add_zero, zero_add] at him
  simp only [Complex.mul_re, Complex.add_re, Complex.ofReal_re, Complex.ofReal_im, Complex.I_re,
    Complex.I_im, mul_zero, sub_zero, add_zero, zero_mul] at hre
  have hγ_eq : γ = cL := by
    have hexp : Real.exp cL = Real.exp γ := mul_left_cancel₀ hr him
    exact (Real.exp_injective hexp).symm
  have hd_eq : d = cL := by
    rw [hγ_eq] at hre
    exact mul_right_cancel₀ (Real.exp_pos cL).ne' hre
  rw [hf_eq, hd_eq]

private lemma IsSpecMulPair.apply_selfAdjoint_eq_re {A : Type*} [NormedRing A] [StarRing A]
    [NormedAlgebra ℂ A] [CompleteSpace A] [IsHermitianStarAlgebra A] {f g : A → ℂ}
    (hfg : IsSpecMulPair f g) (hf : Continuous f) {h : A} (hh : IsSelfAdjoint h) :
    f h = ((f (h + Complex.I • (1 : A))).re : ℂ) := by
  have htend_in : Tendsto
      (fun n : ℕ ↦ h + (((((n + 1 : ℕ) : ℝ)⁻¹ : ℝ) : ℂ) * Complex.I) • (1 : A))
      atTop (𝓝 h) := by
    have h0 : Tendsto (fun n : ℕ ↦ ((((n + 1 : ℕ) : ℝ)⁻¹ : ℝ) : ℂ)) atTop (𝓝 (0 : ℂ)) :=
      Complex.continuous_ofReal.continuousAt.tendsto.comp
        (tendsto_inv_atTop_nhds_zero_nat.comp (tendsto_add_atTop_nat 1))
    simpa only [zero_mul, zero_smul, add_zero] using
      tendsto_const_nhds.add ((h0.mul_const Complex.I).smul_const (1 : A))
  have htend_f := (hf.tendsto h).comp htend_in
  have htend_val : Tendsto
      (fun n : ℕ ↦ ((f (h + Complex.I • (1 : A))).re : ℂ) +
        ((((n + 1 : ℕ) : ℝ)⁻¹ : ℝ) : ℂ) * Complex.I)
      atTop (𝓝 ((f (h + Complex.I • (1 : A))).re : ℂ)) := by
    have h0 : Tendsto (fun n : ℕ ↦ ((((n + 1 : ℕ) : ℝ)⁻¹ : ℝ) : ℂ)) atTop (𝓝 (0 : ℂ)) :=
      Complex.continuous_ofReal.continuousAt.tendsto.comp
        (tendsto_inv_atTop_nhds_zero_nat.comp (tendsto_add_atTop_nat 1))
    simpa only [zero_mul, add_zero] using tendsto_const_nhds.add (h0.mul_const Complex.I)
  have hcongr : ∀ n : ℕ,
      f (h + (((((n + 1 : ℕ) : ℝ)⁻¹ : ℝ) : ℂ) * Complex.I) • (1 : A)) =
        ((f (h + Complex.I • (1 : A))).re : ℂ) + ((((n + 1 : ℕ) : ℝ)⁻¹ : ℝ) : ℂ) * Complex.I :=
    fun n ↦ hfg.apply_add_nonzero_real_mul_I_smul_one hh
      (inv_ne_zero (Nat.cast_ne_zero.mpr (Nat.succ_ne_zero n)))
  exact tendsto_nhds_unique (htend_f.congr hcongr) htend_val

private lemma IsSpecMulPair.apply_selfAdjoint_eq {A : Type*} [NormedRing A] [StarRing A]
    [NormedAlgebra ℂ A] [CompleteSpace A] [IsHermitianStarAlgebra A] {f g : A → ℂ}
    (hfg : IsSpecMulPair f g) (hf : Continuous f) (hg : Continuous g) {h : A}
    (hh : IsSelfAdjoint h) : f h = g h := by
  let b : SingleBicommutant h :=
    (singleBicommutantElem h + Complex.I • (1 : SingleBicommutant h)) ^ 2
  have hb_val : b.val = (h + Complex.I • (1 : A)) * (h + Complex.I • (1 : A)) := by
    dsimp only [b]
    rw [sq, Subalgebra.CommBicommutant.val_mul]
    rfl
  have hz : f (h + Complex.I • (1 : A)) * g (h + Complex.I • (1 : A)) ∈ spectrum ℂ b.val := by
    rw [hb_val]
    exact hfg.1 _ _
  obtain ⟨χ, γ, hχb, hχh⟩ := exists_real_character_on_bicommutant hh b hz
  set cL : ℝ := (f (h + Complex.I • (1 : A))).re
  set cR : ℝ := (g (h + Complex.I • (1 : A))).re
  have hf_add : f (h + Complex.I • (1 : A)) = (cL : ℂ) + Complex.I :=
    Complex.ext (by simp [cL]) (by
      simp only [Complex.add_im, Complex.ofReal_im, Complex.I_im, zero_add]
      simpa only [Complex.ofReal_one, one_mul] using hfg.im_add_real_mul_I_smul_one hh 1)
  have hg_add : g (h + Complex.I • (1 : A)) = (cR : ℂ) + Complex.I :=
    Complex.ext (by simp [cR]) (by
      simp only [Complex.add_im, Complex.ofReal_im, Complex.I_im, zero_add]
      simpa only [Complex.ofReal_one, one_mul] using hfg.symm.im_add_real_mul_I_smul_one hh 1)
  have hprod : ((cL : ℂ) + Complex.I) * ((cR : ℂ) + Complex.I) =
      ((γ : ℂ) + Complex.I) ^ 2 := by
    rw [← hf_add, ← hg_add, ← hχb]
    dsimp only [b]
    rw [map_pow, map_add, map_smul, map_one, hχh, smul_eq_mul, mul_one]
  have him : cL + cR = 2 * γ := by
    have h := congrArg Complex.im hprod
    simp [sq] at h
    linarith
  have hre : cL * cR - 1 = γ ^ 2 - 1 := by
    have h := congrArg Complex.re hprod
    simp [sq] at h
    linarith
  have hsq_diff : (cL - cR) ^ 2 = 0 := by
    linear_combination (cL + cR + 2 * γ) * him - 4 * hre
  have hc_eq : cL = cR := sub_eq_zero.mp (sq_eq_zero_iff.mp hsq_diff)
  dsimp only [cL, cR] at hc_eq
  rw [hfg.apply_selfAdjoint_eq_re hf hh, hfg.symm.apply_selfAdjoint_eq_re hg hh, hc_eq]

private lemma IsSpecMulPair.apply_exp_real_smul' {A : Type*} [NormedRing A] [StarRing A]
    [NormedAlgebra ℂ A] [CompleteSpace A] [IsHermitianStarAlgebra A] {f g : A → ℂ}
    (hfg : IsSpecMulPair f g) (hf : Continuous f) (hg : Continuous g) {h : A}
    (hh : IsSelfAdjoint h) (t : ℝ) :
    f (NormedSpace.exp ((t : ℂ) • h)) = Complex.exp ((t : ℂ) * f h) := by
  rw [hfg.apply_selfAdjoint_eq hf hg hh, hfg.symm.apply_selfAdjoint_eq_re hg hh]
  exact hfg.apply_exp_real_smul hh t

private lemma IsSpecMulPair.apply_exp_I_mul_real_smul {A : Type*} [NormedRing A] [StarRing A]
    [NormedAlgebra ℂ A] [CompleteSpace A] [IsHermitianStarAlgebra A] {f g : A → ℂ}
    (hfg : IsSpecMulPair f g) (hf : Continuous f) (hg : Continuous g) {h : A}
    (hh : IsSelfAdjoint h) (t : ℝ) :
    f (NormedSpace.exp ((Complex.I * (t : ℂ)) • h)) =
      Complex.exp ((Complex.I * (t : ℂ)) * f h) := by
  let +nondep : NormedAlgebra ℚ A := RestrictScalars.normedAlgebra ℚ ℂ A
  set w : ℂ := f (NormedSpace.exp ((Complex.I * (t : ℂ)) • h))
  let b₀ : SingleBicommutant h := singleBicommutantExp h (Complex.I * (t : ℂ))
  have hz₀ : f (NormedSpace.exp ((Complex.I * (t : ℂ)) • h)) ∈ spectrum ℂ b₀.val := by
    rw [show b₀.val = NormedSpace.exp ((Complex.I * (t : ℂ)) • h) from
      val_singleBicommutantExp h (Complex.I * (t : ℂ))]
    exact hfg.mem_spectrum_left _
  obtain ⟨χ₀, γ₀, hχ₀b, hχ₀h⟩ := exists_real_character_on_bicommutant hh b₀ hz₀
  have hw_norm : ‖w‖ = 1 := by
    have hw_eq : w = Complex.exp ((t * γ₀ : ℝ) * Complex.I) := by
      dsimp only [w]
      rw [← hχ₀b]
      dsimp only [b₀]
      rw [characterSpace_singleBicommutantExp, hχ₀h]
      push_cast
      ring_nf
    rw [hw_eq, Complex.norm_exp_ofReal_mul_I]
  set r : ℝ := (f h).re
  have hfh_eq : f h = (r : ℂ) :=
    Complex.ext rfl (by simpa [r] using hfg.im_eq_zero_left hh)
  have hg_exp : g (NormedSpace.exp ((1 : ℂ) • h)) = (Real.exp r : ℂ) := by
    have h1 := hfg.symm.apply_exp_real_smul' hg hf hh 1
    rw [← hfg.apply_selfAdjoint_eq hf hg hh, hfh_eq, Complex.ofReal_one, one_mul,
      ← Complex.ofReal_exp] at h1
    exact h1
  let b₁ : SingleBicommutant h :=
    singleBicommutantExp h (Complex.I * (t : ℂ)) * singleBicommutantExp h 1
  have hz₁ : w * g (NormedSpace.exp ((1 : ℂ) • h)) ∈ spectrum ℂ b₁.val := by
    rw [show b₁.val = NormedSpace.exp ((Complex.I * (t : ℂ)) • h) * NormedSpace.exp ((1 : ℂ) • h) by
      dsimp only [b₁]
      rw [Subalgebra.CommBicommutant.val_mul, val_singleBicommutantExp, val_singleBicommutantExp]]
    exact hfg.1 _ _
  obtain ⟨χ₁, γ₁, hχ₁b, hχ₁h⟩ := exists_real_character_on_bicommutant hh b₁ hz₁
  have hprod : w * (Real.exp r : ℂ) =
      Complex.exp ((t * γ₁ : ℝ) * Complex.I) * (Real.exp γ₁ : ℂ) := by
    rw [← hg_exp, ← hχ₁b]
    dsimp only [b₁]
    rw [map_mul, characterSpace_singleBicommutantExp, characterSpace_singleBicommutantExp, hχ₁h,
      one_mul, Complex.ofReal_exp]
    congr 2
    push_cast
    ring
  have hnorm_eq := congrArg norm hprod
  rw [norm_mul, norm_mul, hw_norm, one_mul, Complex.norm_exp_ofReal_mul_I, one_mul,
    Complex.norm_real, Complex.norm_real, Real.norm_of_nonneg (Real.exp_pos r).le,
    Real.norm_of_nonneg (Real.exp_pos γ₁).le] at hnorm_eq
  have hγ₁_eq : γ₁ = r := (Real.exp_injective hnorm_eq).symm
  rw [hγ₁_eq] at hprod
  have hexp_ne : (Real.exp r : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr (Real.exp_pos r).ne'
  have hw_final : w = Complex.exp ((t * r : ℝ) * Complex.I) := mul_right_cancel₀ hexp_ne hprod
  rw [hw_final, hfh_eq]
  congr 1
  push_cast
  ring

private lemma unitShift_isSpecMulPair {A : Type*} [NormedRing A] [Algebra ℂ A]
    {φ : A → ℂ} (hφ : IsSpectrallyMultiplicative φ) (u : Aˣ) :
    IsSpecMulPair (fun x ↦ φ ((u : A) * x) / φ (u : A))
      (fun y ↦ φ (y * ((u⁻¹ : Aˣ) : A)) / φ ((u⁻¹ : Aˣ) : A)) := by
  have hu_inv : φ (u : A) * φ ((u⁻¹ : Aˣ) : A) = 1 :=
    mul_inv_eq_one_of_isSpectrallyMultiplicative hφ u
  refine ⟨fun x y ↦ ?_, fun x y ↦ ?_,
    by simp [ne_zero_of_isSpectrallyMultiplicative_of_unit hφ u],
    by simp [ne_zero_of_isSpectrallyMultiplicative_of_unit hφ u⁻¹]⟩
  · have hdiv : (φ ((u : A) * x) / φ (u : A)) *
        (φ (y * ((u⁻¹ : Aˣ) : A)) / φ ((u⁻¹ : Aˣ) : A)) =
        φ ((u : A) * x) * φ (y * ((u⁻¹ : Aˣ) : A)) := by
      rw [div_mul_div_comm, hu_inv, div_one]
    rw [hdiv]
    have hspec := hφ ((u : A) * x) (y * ((u⁻¹ : Aˣ) : A))
    have hcomm : spectrum ℂ (((u : A) * x) * (y * ((u⁻¹ : Aˣ) : A))) = spectrum ℂ (x * y) := by
      rw [mul_assoc (u : A) x (y * ((u⁻¹ : Aˣ) : A)), ← mul_assoc x y ((u⁻¹ : Aˣ) : A),
        ← mul_assoc (u : A) (x * y) ((u⁻¹ : Aˣ) : A)]
      exact spectrum_unit_conj u (x * y)
    rwa [← hcomm]
  · have hdiv : (φ (x * ((u⁻¹ : Aˣ) : A)) / φ ((u⁻¹ : Aˣ) : A)) *
        (φ ((u : A) * y) / φ (u : A)) =
        φ (x * ((u⁻¹ : Aˣ) : A)) * φ ((u : A) * y) := by
      rw [div_mul_div_comm, mul_comm (φ ((u⁻¹ : Aˣ) : A)) (φ (u : A)), hu_inv, div_one]
    rw [hdiv]
    have hspec := hφ (x * ((u⁻¹ : Aˣ) : A)) ((u : A) * y)
    have hid : (x * ((u⁻¹ : Aˣ) : A)) * ((u : A) * y) = x * y := by
      rw [mul_assoc, ← mul_assoc ((u⁻¹ : Aˣ) : A) (u : A) y, Units.inv_mul, one_mul]
    rwa [← hid]

end UnitShiftExponential

/-! ### Touré–Schulz–Brits character-generating theorem -/

section CharacterGeneratingTheorem

variable {A : Type*} [NormedRing A] [StarRing A] [NormedAlgebra ℂ A] [CompleteSpace A]
  [StarModule ℂ A] [IsHermitianStarAlgebra A]

/-- The Touré–Schulz–Brits candidate character
`φ (realPart x : A) + Complex.I * φ (imaginaryPart x : A)` associated to a complex-valued
function `φ : A → ℂ`. -/
noncomputable def characterGenerating (φ : A → ℂ) (x : A) : ℂ :=
  φ (realPart x : A) + Complex.I * φ (imaginaryPart x : A)

private def GoodUnit (φ : A → ℂ) : Set Aˣ :=
  {u : Aˣ | ∀ m : A, IsSelfAdjoint m → φ ((u : A) * m) = φ (u : A) * φ m}

omit [NormedAlgebra ℂ A] [CompleteSpace A] [StarModule ℂ A] [IsHermitianStarAlgebra A] in
private lemma one_mem_goodUnit {φ : A → ℂ} (hone : φ 1 = 1) : (1 : Aˣ) ∈ GoodUnit φ :=
  fun _ _ ↦ by simp [hone]

omit [StarModule ℂ A] in
private lemma unit_shift_exp_of_goodUnit {φ : A → ℂ} (hcont : Continuous φ)
    (hφ : IsSpectrallyMultiplicative φ) {u : Aˣ} (hu : u ∈ GoodUnit φ)
    {h : A} (hh : IsSelfAdjoint h) (t : ℝ) :
    φ ((u : A) * NormedSpace.exp ((t : ℂ) • h)) = φ (u : A) * Complex.exp ((t : ℂ) * φ h) ∧
    φ ((u : A) * NormedSpace.exp ((Complex.I * (t : ℂ)) • h)) =
      φ (u : A) * Complex.exp ((Complex.I * (t : ℂ)) * φ h) := by
  let f : A → ℂ := fun x ↦ φ ((u : A) * x) / φ (u : A)
  let g : A → ℂ := fun y ↦ φ (y * ((u⁻¹ : Aˣ) : A)) / φ ((u⁻¹ : Aˣ) : A)
  have hpair := unitShift_isSpecMulPair hφ u
  have hf_cont : Continuous f := (hcont.comp (continuous_const.mul continuous_id)).div_const _
  have hg_cont : Continuous g := (hcont.comp (continuous_id.mul continuous_const)).div_const _
  have hu_ne := ne_zero_of_isSpectrallyMultiplicative_of_unit hφ u
  have hfh : f h = φ h := by dsimp only [f]; rw [hu h hh, mul_div_cancel_left₀ _ hu_ne]
  constructor
  · have h1 := hpair.apply_exp_real_smul' hf_cont hg_cont hh t
    change φ ((u : A) * NormedSpace.exp ((t : ℂ) • h)) / φ (u : A) =
      Complex.exp ((t : ℂ) * f h) at h1
    rw [hfh] at h1
    exact ((div_eq_iff hu_ne).mp h1).trans (mul_comm _ _)
  · have h2 := hpair.apply_exp_I_mul_real_smul hf_cont hg_cont hh t
    change φ ((u : A) * NormedSpace.exp ((Complex.I * (t : ℂ)) • h)) / φ (u : A) =
      Complex.exp ((Complex.I * (t : ℂ)) * f h) at h2
    rw [hfh] at h2
    exact ((div_eq_iff hu_ne).mp h2).trans (mul_comm _ _)

omit [StarModule ℂ A] in
private lemma mul_unit_mem_goodUnit {φ : A → ℂ} (hcont : Continuous φ)
    (hφ : IsSpectrallyMultiplicative φ) (hone : φ 1 = 1) {u v : Aˣ} (hu : u ∈ GoodUnit φ)
    (huv : φ ((u : A) * (v : A)) = φ (u : A) * φ (v : A)) :
    u * v ∈ GoodUnit φ := by
  intro m hm
  have hu_ne := ne_zero_of_isSpectrallyMultiplicative_of_unit hφ u
  have hv_ne := ne_zero_of_isSpectrallyMultiplicative_of_unit hφ v
  have huv_ne := ne_zero_of_isSpectrallyMultiplicative_of_unit hφ (u * v)
  let f_uv : A → ℂ := fun x ↦ φ (((u * v : Aˣ) : A) * x) / φ ((u * v : Aˣ) : A)
  let g_uv : A → ℂ := fun y ↦ φ (y * (((u * v)⁻¹ : Aˣ) : A)) / φ (((u * v)⁻¹ : Aˣ) : A)
  have hpair_uv := unitShift_isSpecMulPair hφ (u * v)
  have hf_uv_cont : Continuous f_uv := (hcont.comp (continuous_const.mul continuous_id)).div_const _
  have hg_uv_cont : Continuous g_uv := (hcont.comp (continuous_id.mul continuous_const)).div_const _
  let f_u : A → ℂ := fun x ↦ φ ((u : A) * x) / φ (u : A)
  let g_u : A → ℂ := fun y ↦ φ (y * ((u⁻¹ : Aˣ) : A)) / φ ((u⁻¹ : Aˣ) : A)
  have hpair_u := unitShift_isSpecMulPair hφ u
  have hf_u_cont : Continuous f_u := (hcont.comp (continuous_const.mul continuous_id)).div_const _
  have hg_u_cont : Continuous g_u := (hcont.comp (continuous_id.mul continuous_const)).div_const _
  have hgu_m : φ (m * ((u⁻¹ : Aˣ) : A)) / φ ((u⁻¹ : Aˣ) : A) = φ m := by
    rw [← hpair_u.apply_selfAdjoint_eq hf_u_cont hg_u_cont hm, hu m hm,
      mul_div_cancel_left₀ _ hu_ne]
  have h_all : ∀ s : ℝ,
      φ (v : A) * Complex.exp ((s : ℂ) * (f_uv m - φ m)) ∈ spectrum ℂ (v : A) := by
    intro s
    have hexp_uv : φ (((u * v : Aˣ) : A) * NormedSpace.exp ((s : ℂ) • m)) =
        φ ((u * v : Aˣ) : A) * Complex.exp ((s : ℂ) * f_uv m) := by
      have h := hpair_uv.apply_exp_real_smul' hf_uv_cont hg_uv_cont hm s
      change φ (((u * v : Aˣ) : A) * NormedSpace.exp ((s : ℂ) • m)) / φ ((u * v : Aˣ) : A) =
        Complex.exp ((s : ℂ) * f_uv m) at h
      exact ((div_eq_iff huv_ne).mp h).trans (mul_comm _ _)
    have hexp_u : φ (NormedSpace.exp (((-s : ℝ) : ℂ) • m) * ((u⁻¹ : Aˣ) : A)) =
        φ ((u⁻¹ : Aˣ) : A) * Complex.exp (((-s : ℝ) : ℂ) * φ m) := by
      have h := hpair_u.symm.apply_exp_real_smul' hg_u_cont hf_u_cont hm (-s)
      change φ (NormedSpace.exp (((-s : ℝ) : ℂ) • m) * ((u⁻¹ : Aˣ) : A)) / φ ((u⁻¹ : Aˣ) : A) =
        Complex.exp (((-s : ℝ) : ℂ) * (φ (m * ((u⁻¹ : Aˣ) : A)) / φ ((u⁻¹ : Aˣ) : A))) at h
      rw [hgu_m] at h
      exact ((div_eq_iff (ne_zero_of_isSpectrallyMultiplicative_of_unit hφ u⁻¹)).mp h).trans
        (mul_comm _ _)
    have hprod : φ (((u * v : Aˣ) : A) * NormedSpace.exp ((s : ℂ) • m)) *
        φ (NormedSpace.exp (((-s : ℝ) : ℂ) • m) * ((u⁻¹ : Aˣ) : A)) =
        φ (v : A) * Complex.exp ((s : ℂ) * (f_uv m - φ m)) := by
      rw [hexp_uv, hexp_u, Units.val_mul, huv]
      have hu1 := mul_inv_eq_one_of_isSpectrallyMultiplicative hφ u
      calc (φ (u : A) * φ (v : A) * Complex.exp ((s : ℂ) * f_uv m)) *
            (φ ((u⁻¹ : Aˣ) : A) * Complex.exp (((-s : ℝ) : ℂ) * φ m))
          = (φ (u : A) * φ ((u⁻¹ : Aˣ) : A)) * φ (v : A) *
              (Complex.exp ((s : ℂ) * f_uv m) * Complex.exp (-((s : ℂ) * φ m))) := by
            rw [Complex.ofReal_neg, neg_mul]; ring
        _ = φ (v : A) * Complex.exp ((s : ℂ) * (f_uv m - φ m)) := by
            rw [hu1, one_mul, ← Complex.exp_add]; congr 2; ring
    rw [← hprod]
    have hspec := hφ (((u * v : Aˣ) : A) * NormedSpace.exp ((s : ℂ) • m))
      (NormedSpace.exp (((-s : ℝ) : ℂ) • m) * ((u⁻¹ : Aˣ) : A))
    have hcomm : spectrum ℂ ((((u * v : Aˣ) : A) * NormedSpace.exp ((s : ℂ) • m)) *
        (NormedSpace.exp (((-s : ℝ) : ℂ) • m) * ((u⁻¹ : Aˣ) : A))) = spectrum ℂ (v : A) := by
      have hid : (((u * v : Aˣ) : A) * NormedSpace.exp ((s : ℂ) • m)) *
          (NormedSpace.exp (((-s : ℝ) : ℂ) • m) * ((u⁻¹ : Aˣ) : A)) =
          (u : A) * (v : A) * ((u⁻¹ : Aˣ) : A) := by
        have h1 : NormedSpace.exp ((s : ℂ) • m) * NormedSpace.exp (((-s : ℝ) : ℂ) • m) = 1 := by
          rw [← NormedSpace.exp_add_smul]; simp
        calc (((u * v : Aˣ) : A) * NormedSpace.exp ((s : ℂ) • m)) *
              (NormedSpace.exp (((-s : ℝ) : ℂ) • m) * ((u⁻¹ : Aˣ) : A))
            = (u : A) * (v : A) *
                (NormedSpace.exp ((s : ℂ) • m) * NormedSpace.exp (((-s : ℝ) : ℂ) • m)) *
                ((u⁻¹ : Aˣ) : A) := by rw [Units.val_mul]; simp only [mul_assoc]
          _ = (u : A) * (v : A) * ((u⁻¹ : Aˣ) : A) := by rw [h1, mul_one]
      rw [hid, spectrum_unit_conj u (v : A)]
    rwa [← hcomm]
  have him_diff : (f_uv m - φ m).im = 0 := by
    rw [Complex.sub_im, hpair_uv.im_eq_zero_left hm,
      im_eq_zero_of_isSpectrallyMultiplicative hφ hone hm, sub_zero]
  set Δ : ℝ := (f_uv m - φ m).re
  have hΔ_eq : f_uv m - φ m = (Δ : ℂ) :=
    Complex.ext (by simp [Δ]) (by simpa [Δ] using him_diff)
  obtain ⟨M, hM⟩ := (spectrum.isCompact (𝕜 := ℂ) (v : A)).isBounded.exists_norm_le
  have hbound : ∀ s : ℝ, ‖φ (v : A)‖ * Real.exp (s * Δ) ≤ M := fun s ↦ by
    have hs := hM _ (h_all s)
    rwa [hΔ_eq, ← Complex.ofReal_mul s Δ, ← Complex.ofReal_exp, norm_mul, Complex.norm_real,
      Real.norm_of_nonneg (Real.exp_pos _).le] at hs
  have hΔ_zero : Δ = 0 := by
    by_contra hnz
    obtain ⟨n, hn⟩ := exists_nat_gt (M / (‖φ (v : A)‖ * |Δ|))
    have hpos : 0 < ‖φ (v : A)‖ * |Δ| := mul_pos (norm_pos_iff.mpr hv_ne) (abs_pos.mpr hnz)
    have hlt : M < ‖φ (v : A)‖ * ((n : ℝ) * |Δ| + 1) := by
      have h1 : M / (‖φ (v : A)‖ * |Δ|) < n := hn
      rw [div_lt_iff₀ hpos] at h1
      nlinarith [norm_pos_iff.mpr hv_ne]
    have hexp_le : ‖φ (v : A)‖ * Real.exp ((n : ℝ) * |Δ|) ≤ M := by
      rcases le_total 0 Δ with h0 | h0
      · rw [abs_of_nonneg h0]; exact hbound n
      · rw [abs_of_nonpos h0, mul_neg, ← neg_mul]; exact hbound (-n)
    linarith [Real.add_one_le_exp ((n : ℝ) * |Δ|),
      mul_le_mul_of_nonneg_left (Real.add_one_le_exp ((n : ℝ) * |Δ|)) (norm_nonneg (φ (v : A)))]
  have hf_uv_eq : f_uv m = φ m := by rw [← sub_eq_zero, hΔ_eq, hΔ_zero, Complex.ofReal_zero]
  change φ (((u * v : Aˣ) : A) * m) / φ ((u * v : Aˣ) : A) = φ m at hf_uv_eq
  exact ((div_eq_iff huv_ne).mp hf_uv_eq).trans (mul_comm _ _)

private lemma phi_mul_exp_of_goodUnit {φ : A → ℂ} (hcont : Continuous φ)
    (hφ : IsSpectrallyMultiplicative φ) (hone : φ 1 = 1) {u : Aˣ} (hu : u ∈ GoodUnit φ) (a : A) :
    φ ((u : A) * NormedSpace.exp a) = φ (u : A) * Complex.exp (characterGenerating φ a) := by
  let +nondep : NormedAlgebra ℚ A := RestrictScalars.normedAlgebra ℚ ℂ A
  set R : A := (realPart a : A)
  set J : A := (imaginaryPart a : A)
  have hR : IsSelfAdjoint R := (realPart a).property
  have hJ : IsSelfAdjoint J := (imaginaryPart a).property
  have ha : R + Complex.I • J = a := realPart_add_I_smul_imaginaryPart a
  have hstep : ∀ (n : ℕ) (_hn : 1 ≤ n) (k : ℕ),
      let w : Aˣ := TauCeti.expUnit ((((n : ℝ)⁻¹ : ℝ) : ℂ) • R) *
        TauCeti.expUnit ((Complex.I * (((n : ℝ)⁻¹ : ℝ) : ℂ)) • J)
      u * w ^ k ∈ GoodUnit φ ∧
        φ (((u * w ^ k : Aˣ) : A)) =
          φ (u : A) * Complex.exp ((k : ℂ) * (((n : ℝ)⁻¹ : ℝ) : ℂ) * characterGenerating φ a) := by
    intro n _ k
    dsimp only
    induction k with
    | zero => simpa using hu
    | succ k ih =>
      obtain ⟨ih_good, ih_val⟩ := ih
      set w₁ : Aˣ := TauCeti.expUnit ((((n : ℝ)⁻¹ : ℝ) : ℂ) • R)
      set w₂ : Aˣ := TauCeti.expUnit ((Complex.I * (((n : ℝ)⁻¹ : ℝ) : ℂ)) • J)
      have hw₁_coe : (w₁ : A) = NormedSpace.exp ((((n : ℝ)⁻¹ : ℝ) : ℂ) • R) :=
        TauCeti.expUnit_coe _
      have hw₂_coe : (w₂ : A) =
          NormedSpace.exp ((Complex.I * (((n : ℝ)⁻¹ : ℝ) : ℂ)) • J) := TauCeti.expUnit_coe _
      have hw₁_val : φ (w₁ : A) = Complex.exp ((((n : ℝ)⁻¹ : ℝ) : ℂ) * φ R) := by
        have h := (unit_shift_exp_of_goodUnit hcont hφ (one_mem_goodUnit hone) hR (n : ℝ)⁻¹).1
        simp only [Units.val_one, hone, one_mul] at h; rwa [← hw₁_coe] at h
      have hw₁ : φ (((u * (w₁ * w₂) ^ k : Aˣ) : A) * (w₁ : A)) =
          φ ((u * (w₁ * w₂) ^ k : Aˣ) : A) * φ (w₁ : A) := by
        have h := (unit_shift_exp_of_goodUnit hcont hφ ih_good hR (n : ℝ)⁻¹).1
        rwa [← hw₁_coe, ← hw₁_val] at h
      have hw₁_mem : (u * (w₁ * w₂) ^ k) * w₁ ∈ GoodUnit φ :=
        mul_unit_mem_goodUnit hcont hφ hone ih_good hw₁
      have hw₂_val : φ (w₂ : A) =
          Complex.exp ((Complex.I * (((n : ℝ)⁻¹ : ℝ) : ℂ)) * φ J) := by
        have h := (unit_shift_exp_of_goodUnit hcont hφ (one_mem_goodUnit hone) hJ (n : ℝ)⁻¹).2
        simp only [Units.val_one, hone, one_mul] at h; rwa [← hw₂_coe] at h
      have hw₂ : φ ((((u * (w₁ * w₂) ^ k) * w₁ : Aˣ) : A) * (w₂ : A)) =
          φ (((u * (w₁ * w₂) ^ k) * w₁ : Aˣ) : A) * φ (w₂ : A) := by
        have h := (unit_shift_exp_of_goodUnit hcont hφ hw₁_mem hJ (n : ℝ)⁻¹).2
        rwa [← hw₂_coe, ← hw₂_val] at h
      have hassoc : u * (w₁ * w₂) ^ (k + 1) = ((u * (w₁ * w₂) ^ k) * w₁) * w₂ := by
        rw [pow_succ, ← mul_assoc, ← mul_assoc]
      rw [hassoc]
      refine ⟨mul_unit_mem_goodUnit hcont hφ hone hw₁_mem hw₂, ?_⟩
      rw [Units.val_mul, hw₂, Units.val_mul, hw₁, ih_val, hw₁_val, hw₂_val,
        mul_assoc (φ (u : A)), mul_assoc (φ (u : A)), ← Complex.exp_add, ← Complex.exp_add]
      congr 2; dsimp only [characterGenerating, R, J]; push_cast; ring
  have htend_seq : Tendsto
      (fun n : ℕ ↦ (NormedSpace.exp ((((n : ℝ)⁻¹ : ℝ) : ℂ) • R) *
        NormedSpace.exp ((Complex.I * (((n : ℝ)⁻¹ : ℝ) : ℂ)) • J)) ^ n)
      atTop (𝓝 (NormedSpace.exp a)) := by
    have hlt := NormedSpace.tendsto_exp_div_mul_exp_div_pow R (Complex.I • J)
    rw [ha] at hlt
    exact hlt.congr fun n ↦ by rw [smul_smul, Complex.ofReal_inv, mul_comm]
  have htend1 : Tendsto
      (fun n : ℕ ↦ φ ((u : A) * (NormedSpace.exp ((((n : ℝ)⁻¹ : ℝ) : ℂ) • R) *
        NormedSpace.exp ((Complex.I * (((n : ℝ)⁻¹ : ℝ) : ℂ)) • J)) ^ n))
      atTop (𝓝 (φ ((u : A) * NormedSpace.exp a))) :=
    (hcont.tendsto _).comp ((continuous_const.mul continuous_id).tendsto _ |>.comp htend_seq)
  have htend2 : Tendsto
      (fun _ : ℕ ↦ φ (u : A) * Complex.exp (characterGenerating φ a))
      atTop (𝓝 (φ (u : A) * Complex.exp (characterGenerating φ a))) :=
    tendsto_const_nhds
  have hev : ∀ᶠ n : ℕ in atTop,
      φ ((u : A) * (NormedSpace.exp ((((n : ℝ)⁻¹ : ℝ) : ℂ) • R) *
        NormedSpace.exp ((Complex.I * (((n : ℝ)⁻¹ : ℝ) : ℂ)) • J)) ^ n) =
      φ (u : A) * Complex.exp (characterGenerating φ a) := by
    filter_upwards [eventually_ge_atTop 1] with n hn
    have hs := (hstep n hn n).2
    have hsimp : (n : ℂ) * (((n : ℝ)⁻¹ : ℝ) : ℂ) * characterGenerating φ a =
        characterGenerating φ a := by
      rw [← Complex.ofReal_natCast, ← Complex.ofReal_mul,
        mul_inv_cancel₀ (Nat.cast_ne_zero.mpr (by omega)), Complex.ofReal_one, one_mul]
    rw [hsimp] at hs
    simpa [TauCeti.expUnit_coe] using hs
  exact tendsto_nhds_unique (htend1.congr' hev) htend2

private lemma goodUnit_exp_and_mem [NormedAlgebra ℚ A] {φ : A → ℂ} (hcont : Continuous φ)
    (hφ : IsSpectrallyMultiplicative φ) (hone : φ 1 = 1) {u : Aˣ} (hu : u ∈ GoodUnit φ) (a : A) :
    u * TauCeti.expUnit a ∈ GoodUnit φ ∧
      φ ((u : A) * NormedSpace.exp a) = φ (u : A) * Complex.exp (characterGenerating φ a) := by
  have hval_eq := phi_mul_exp_of_goodUnit hcont hφ hone hu a
  have h1 := phi_mul_exp_of_goodUnit hcont hφ hone (one_mem_goodUnit hone) a
  simp only [Units.val_one, hone, one_mul] at h1
  have hval_unit : φ ((u : A) * (TauCeti.expUnit a : A)) = φ (u : A) * φ (TauCeti.expUnit a : A) :=
    by rw [TauCeti.expUnit_coe, hval_eq, h1]
  exact ⟨mul_unit_mem_goodUnit hcont hφ hone hu hval_unit, hval_eq⟩

private lemma goodUnit_closure_exp [NormedAlgebra ℚ A] {φ : A → ℂ} (hcont : Continuous φ)
    (hφ : IsSpectrallyMultiplicative φ) (hone : φ 1 = 1) :
    ∀ {u v : Aˣ}, u ∈ GoodUnit φ → v ∈ Submonoid.closure (Set.range (TauCeti.expUnit (R := A))) →
      u * v ∈ GoodUnit φ ∧ φ ((u : A) * (v : A)) = φ (u : A) * φ (v : A) := by
  intro u v hu hv
  induction hv using Submonoid.closure_induction generalizing u with
  | mem x hx =>
    obtain ⟨a, rfl⟩ := hx
    obtain ⟨hgood, hval⟩ := goodUnit_exp_and_mem hcont hφ hone hu a
    have h1 := (goodUnit_exp_and_mem hcont hφ hone (one_mem_goodUnit hone) a).2
    simp only [Units.val_one, hone, one_mul] at h1
    rw [← h1] at hval
    simpa only [TauCeti.expUnit_coe] using And.intro hgood hval
  | one =>
    simpa [hone] using hu
  | mul x y _ _ ihx ihy =>
    obtain ⟨hx_good, hx_val⟩ := ihx hu
    obtain ⟨hx1_good, _⟩ := ihx (one_mem_goodUnit hone)
    rw [one_mul] at hx1_good
    obtain ⟨hxy_good, hxy_val⟩ := ihy hx_good
    obtain ⟨_, hxy_base⟩ := ihy hx1_good
    refine ⟨(mul_assoc u x y).symm ▸ hxy_good, ?_⟩
    rw [Units.val_mul] at hxy_val
    rw [Units.val_mul x y, ← mul_assoc (u : A) (x : A) (y : A), hxy_val, hx_val, hxy_base,
      mul_assoc]

private lemma phi_add_of_isSelfAdjoint {φ : A → ℂ} (hcont : Continuous φ)
    (hφ : IsSpectrallyMultiplicative φ) (hone : φ 1 = 1) {h k : A} (hh : IsSelfAdjoint h)
    (hk : IsSelfAdjoint k) : φ (h + k) = φ h + φ k := by
  let +nondep : NormedAlgebra ℚ A := RestrictScalars.normedAlgebra ℚ ℂ A
  have him_lhs := im_eq_zero_of_isSpectrallyMultiplicative hφ hone (hh.add hk)
  have him_rhs : (φ h + φ k).im = 0 := by
    rw [Complex.add_im, im_eq_zero_of_isSpectrallyMultiplicative hφ hone hh,
      im_eq_zero_of_isSpectrallyMultiplicative hφ hone hk, add_zero]
  set r₁ : ℝ := (φ (h + k)).re
  set r₂ : ℝ := (φ h + φ k).re
  have hr₁ : φ (h + k) = (r₁ : ℂ) := Complex.ext (by simp [r₁]) (by simpa [r₁] using him_lhs)
  have hr₂ : φ h + φ k = (r₂ : ℂ) := Complex.ext (by simp [r₂]) (by simpa [r₂] using him_rhs)
  have hexp_lhs : φ (NormedSpace.exp (h + k)) = (Real.exp r₁ : ℂ) := by
    have h := (unit_shift_exp_of_goodUnit hcont hφ (one_mem_goodUnit hone) (hh.add hk) 1).1
    simpa [hone, hr₁, ← Complex.ofReal_exp] using h
  have hexp_rhs : φ (NormedSpace.exp (h + k)) = (Real.exp r₂ : ℂ) := by
    have hseq : ∀ n : ℕ, 1 ≤ n →
        φ ((NormedSpace.exp ((((n : ℝ)⁻¹ : ℝ) : ℂ) • h) *
          NormedSpace.exp ((((n : ℝ)⁻¹ : ℝ) : ℂ) • k)) ^ n) = (Real.exp r₂ : ℂ) := by
      intro n hn
      have hk_step : ∀ m : ℕ,
          φ (((TauCeti.expUnit ((((n : ℝ)⁻¹ : ℝ) : ℂ) • h) *
            TauCeti.expUnit ((((n : ℝ)⁻¹ : ℝ) : ℂ) • k)) ^ m : Aˣ)) =
            Complex.exp ((m : ℂ) * (((n : ℝ)⁻¹ : ℝ) : ℂ) * (φ h + φ k)) := by
        intro m
        induction m with
        | zero => simp [hone]
        | succ m ihm =>
          set u_m : Aˣ := (TauCeti.expUnit ((((n : ℝ)⁻¹ : ℝ) : ℂ) • h) *
            TauCeti.expUnit ((((n : ℝ)⁻¹ : ℝ) : ℂ) • k)) ^ m
          have hu_m_mem : u_m ∈ Submonoid.closure (Set.range (TauCeti.expUnit (R := A))) :=
            let M : Submonoid Aˣ := Submonoid.closure (Set.range (TauCeti.expUnit (R := A)))
            M.pow_mem (M.mul_mem
              (Submonoid.subset_closure ⟨_, rfl⟩) (Submonoid.subset_closure ⟨_, rfl⟩)) m
          have hu_m_good :=
            (goodUnit_closure_exp hcont hφ hone (one_mem_goodUnit hone) hu_m_mem).1
          rw [one_mul] at hu_m_good
          have h1 : φ ((u_m : A) * (TauCeti.expUnit ((((n : ℝ)⁻¹ : ℝ) : ℂ) • h) : A)) =
              φ (u_m : A) * Complex.exp ((((n : ℝ)⁻¹ : ℝ) : ℂ) * φ h) := by
            simpa only [TauCeti.expUnit_coe] using
              (unit_shift_exp_of_goodUnit hcont hφ hu_m_good hh (n : ℝ)⁻¹).1
          have h1_unit : φ ((u_m : A) * (TauCeti.expUnit ((((n : ℝ)⁻¹ : ℝ) : ℂ) • h) : A)) =
              φ (u_m : A) * φ (TauCeti.expUnit ((((n : ℝ)⁻¹ : ℝ) : ℂ) • h) : A) := by
            have h1b := (unit_shift_exp_of_goodUnit hcont hφ
              (one_mem_goodUnit hone) hh (n : ℝ)⁻¹).1
            simp only [Units.val_one, hone, one_mul, ← TauCeti.expUnit_coe] at h1b
            rwa [← h1b] at h1
          have hu_mh_good : u_m * TauCeti.expUnit ((((n : ℝ)⁻¹ : ℝ) : ℂ) • h) ∈ GoodUnit φ :=
            mul_unit_mem_goodUnit hcont hφ hone hu_m_good h1_unit
          have h2 : φ (((u_m * TauCeti.expUnit ((((n : ℝ)⁻¹ : ℝ) : ℂ) • h) : Aˣ) : A) *
              (TauCeti.expUnit ((((n : ℝ)⁻¹ : ℝ) : ℂ) • k) : A)) =
              φ ((u_m * TauCeti.expUnit ((((n : ℝ)⁻¹ : ℝ) : ℂ) • h) : Aˣ) : A) *
                Complex.exp ((((n : ℝ)⁻¹ : ℝ) : ℂ) * φ k) := by
            simpa only [TauCeti.expUnit_coe] using
              (unit_shift_exp_of_goodUnit hcont hφ hu_mh_good hk (n : ℝ)⁻¹).1
          rw [pow_succ, ← mul_assoc, Units.val_mul, h2, Units.val_mul, h1, ihm,
            mul_assoc (Complex.exp _), ← Complex.exp_add, ← Complex.exp_add]
          congr 1
          push_cast
          ring
      have hn_ne : (n : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
      have hsimp : (n : ℂ) * (((n : ℝ)⁻¹ : ℝ) : ℂ) * (φ h + φ k) = φ h + φ k := by
        rw [← Complex.ofReal_natCast, ← Complex.ofReal_mul, mul_inv_cancel₀ hn_ne,
          Complex.ofReal_one, one_mul]
      have hm := hk_step n
      rw [hsimp, hr₂, ← Complex.ofReal_exp] at hm
      simpa [TauCeti.expUnit_coe] using hm
    have htend_in : Tendsto
        (fun n : ℕ ↦ (NormedSpace.exp ((((n : ℝ)⁻¹ : ℝ) : ℂ) • h) *
          NormedSpace.exp ((((n : ℝ)⁻¹ : ℝ) : ℂ) • k)) ^ n)
        atTop (𝓝 (NormedSpace.exp (h + k))) := by
      refine (NormedSpace.tendsto_exp_div_mul_exp_div_pow h k).congr fun n ↦ ?_
      rw [Complex.ofReal_inv]
    have htend1 : Tendsto
        (fun n : ℕ ↦ φ ((NormedSpace.exp ((((n : ℝ)⁻¹ : ℝ) : ℂ) • h) *
          NormedSpace.exp ((((n : ℝ)⁻¹ : ℝ) : ℂ) • k)) ^ n))
        atTop (𝓝 (φ (NormedSpace.exp (h + k)))) :=
      (hcont.tendsto _).comp htend_in
    have htend2 : Tendsto (fun _ : ℕ ↦ (Real.exp r₂ : ℂ)) atTop (𝓝 (Real.exp r₂ : ℂ)) :=
      tendsto_const_nhds
    have hev : ∀ᶠ n : ℕ in atTop,
        φ ((NormedSpace.exp ((((n : ℝ)⁻¹ : ℝ) : ℂ) • h) *
          NormedSpace.exp ((((n : ℝ)⁻¹ : ℝ) : ℂ) • k)) ^ n) = (Real.exp r₂ : ℂ) := by
      filter_upwards [eventually_ge_atTop 1] with n hn
      exact hseq n hn
    exact tendsto_nhds_unique (htend1.congr' hev) htend2
  have hexp_eq : Real.exp r₁ = Real.exp r₂ :=
    Complex.ofReal_injective (hexp_lhs.symm.trans hexp_rhs)
  rw [hr₁, hr₂, Real.exp_injective hexp_eq]

private lemma phi_real_smul_of_isSelfAdjoint {φ : A → ℂ} (hcont : Continuous φ)
    (hφ : IsSpectrallyMultiplicative φ) (hone : φ 1 = 1) (r : ℝ) {h : A}
    (hh : IsSelfAdjoint h) : φ (r • h) = r * φ h := by
  have hsa_rh : IsSelfAdjoint (r • h) := IsSelfAdjoint.smul (star_trivial r) hh
  have him_lhs := im_eq_zero_of_isSpectrallyMultiplicative hφ hone hsa_rh
  have him_rhs : ((r : ℂ) * φ h).im = 0 := by
    rw [Complex.mul_im, Complex.ofReal_re, Complex.ofReal_im,
      im_eq_zero_of_isSpectrallyMultiplicative hφ hone hh, mul_zero, zero_mul, add_zero]
  set r₁ : ℝ := (φ (r • h)).re
  set r₂ : ℝ := ((r : ℂ) * φ h).re
  have hr₁ : φ (r • h) = (r₁ : ℂ) := Complex.ext (by simp [r₁]) (by simpa [r₁] using him_lhs)
  have hr₂ : (r : ℂ) * φ h = (r₂ : ℂ) := Complex.ext (by simp [r₂]) (by simpa [r₂] using him_rhs)
  have hexp1 : φ (NormedSpace.exp ((r : ℂ) • h)) = Complex.exp ((r : ℂ) * φ h) := by
    have h := (unit_shift_exp_of_goodUnit hcont hφ (one_mem_goodUnit hone) hh r).1
    simpa [hone] using h
  have hexp2 : φ (NormedSpace.exp (r • h)) = Complex.exp (φ (r • h)) := by
    have h := (unit_shift_exp_of_goodUnit hcont hφ (one_mem_goodUnit hone) hsa_rh 1).1
    simpa [hone, Complex.ofReal_one, one_smul, one_mul] using h
  rw [hr₁, ← Complex.ofReal_exp, ← Complex.coe_smul r h] at hexp2
  rw [hr₂, ← Complex.ofReal_exp] at hexp1
  have hexp_eq : Real.exp r₁ = Real.exp r₂ :=
    Complex.ofReal_injective (hexp2.symm.trans hexp1)
  rw [hr₁, hr₂, Real.exp_injective hexp_eq]

private lemma spectrum_norm_le_norm {B : Type*} [NormedRing B] [NormedAlgebra ℂ B]
    [CompleteSpace B] (y : B) {z : ℂ} (hz : z ∈ spectrum ℂ y) : ‖z‖ ≤ ‖y‖ := by
  by_contra! hlt
  have hzne : z ≠ 0 := norm_ne_zero_iff.mp ((norm_nonneg y).trans_lt hlt).ne'
  have hw_lt : ‖z⁻¹ • y‖ < 1 := by
    rw [norm_smul, norm_inv]
    exact (inv_mul_lt_one₀ (norm_pos_iff.mpr hzne)).mpr hlt
  set u : Bˣ := Units.map (algebraMap ℂ B).toMonoidHom (Units.mk0 z hzne) *
    Units.oneSub (z⁻¹ • y) hw_lt
  have hu_val : (u : B) = algebraMap ℂ B z - y := by
    change algebraMap ℂ B z * (1 - z⁻¹ • y) = algebraMap ℂ B z - y
    rw [mul_sub, mul_one, ← Algebra.smul_def, smul_smul, mul_inv_cancel₀ hzne, one_smul]
  exact (spectrum.mem_iff.mp hz) (hu_val ▸ u.isUnit)

omit [IsHermitianStarAlgebra A] in
private lemma continuous_characterGenerating {φ : A → ℂ}
    (hφ : IsSpectrallyMultiplicative φ) (hone : φ 1 = 1)
    (hadd : ∀ x y : A, characterGenerating φ (x + y) =
      characterGenerating φ x + characterGenerating φ y)
    (hsmul : ∀ (c : ℂ) (x : A), characterGenerating φ (c • x) = c * characterGenerating φ x) :
    Continuous (characterGenerating φ) := by
  let ψ : A →ₗ[ℂ] ℂ :=
    { toFun := characterGenerating φ
      map_add' := hadd
      map_smul' := hsmul }
  obtain ⟨C, _, hC⟩ : ∃ C : ℝ, 0 < C ∧ ∀ b : JacobsonQuotient A, ‖star b‖ ≤ C * ‖b‖ := by
    obtain ⟨δ, hδ_pos, hδ⟩ :=
      Metric.continuousAt_iff.mp (continuous_star.continuousAt (x := (0 : JacobsonQuotient A)))
        1 zero_lt_one
    refine ⟨2 / δ, by positivity, fun b ↦ ?_⟩
    by_cases hb : b = 0
    · subst hb; simp
    · have hb_pos : 0 < ‖b‖ := norm_pos_iff.mpr hb
      set t : ℝ := (δ / 2) / ‖b‖
      have ht_pos : 0 < t := by positivity
      have htb_dist : dist ((t : ℂ) • b) 0 < δ := by
        rw [dist_zero_right, Complex.coe_smul, norm_smul, Real.norm_of_nonneg ht_pos.le]
        dsimp only [t]
        rw [div_mul_cancel₀ _ hb_pos.ne']
        linarith
      have hstar_lt : ‖star ((t : ℂ) • b)‖ < 1 := by
        simpa only [star_zero, dist_zero_right] using hδ htb_dist
      rw [star_smul, Complex.star_def, Complex.conj_ofReal, Complex.coe_smul, norm_smul,
        Real.norm_of_nonneg ht_pos.le] at hstar_lt
      calc ‖star b‖ = t⁻¹ * (t * ‖star b‖) := by
            rw [← mul_assoc, inv_mul_cancel₀ ht_pos.ne', one_mul]
        _ ≤ t⁻¹ * 1 := mul_le_mul_of_nonneg_left hstar_lt.le (inv_nonneg.mpr ht_pos.le)
        _ = (2 / δ) * ‖b‖ := by rw [mul_one]; dsimp only [t]; field_simp
  set π := JacobsonQuotient.mkStarAlgHom (A := A)
  have hbound : ∀ x : A, ‖ψ x‖ ≤ (1 + C) * ‖x‖ := by
    intro x
    have hre_spec : φ (realPart x : A) ∈ spectrum ℂ (π (realPart x : A)) := by
      rw [JacobsonQuotient.coe_mkStarAlgHom, JacobsonQuotient.spectrum_mkRingHom_eq]
      exact mem_spectrum_of_isSpectrallyMultiplicative hφ hone _
    have him_spec : φ (imaginaryPart x : A) ∈ spectrum ℂ (π (imaginaryPart x : A)) := by
      rw [JacobsonQuotient.coe_mkStarAlgHom, JacobsonQuotient.spectrum_mkRingHom_eq]
      exact mem_spectrum_of_isSpectrallyMultiplicative hφ hone _
    have hre_norm : ‖φ (realPart x : A)‖ ≤ 2⁻¹ * (1 + C) * ‖x‖ := by
      calc ‖φ (realPart x : A)‖
          ≤ ‖π (realPart x : A)‖ := spectrum_norm_le_norm _ hre_spec
        _ = ‖(((2 : ℝ)⁻¹ : ℝ) : ℂ) • (π x + star (π x))‖ := by
            congr 1
            rw [realPart_apply_coe, ← Complex.coe_smul, map_smul, map_add, map_star]
        _ = 2⁻¹ * ‖π x + star (π x)‖ := by rw [norm_smul, Complex.norm_real]; norm_num
        _ ≤ 2⁻¹ * (‖π x‖ + ‖star (π x)‖) := by gcongr; exact norm_add_le _ _
        _ ≤ 2⁻¹ * (‖π x‖ + C * ‖π x‖) := by gcongr; exact hC (π x)
        _ = 2⁻¹ * (1 + C) * ‖π x‖ := by ring
        _ ≤ 2⁻¹ * (1 + C) * ‖x‖ := by gcongr; exact JacobsonQuotient.norm_mkRingHom_le x
    have him_norm : ‖φ (imaginaryPart x : A)‖ ≤ 2⁻¹ * (1 + C) * ‖x‖ := by
      calc ‖φ (imaginaryPart x : A)‖
          ≤ ‖π (imaginaryPart x : A)‖ := spectrum_norm_le_norm _ him_spec
        _ = ‖-Complex.I • (((2 : ℝ)⁻¹ : ℝ) : ℂ) • (π x - star (π x))‖ := by
            congr 1
            rw [imaginaryPart_apply_coe, ← Complex.coe_smul]
            simp only [map_smul, map_sub, map_star]
        _ = 2⁻¹ * ‖π x - star (π x)‖ := by
            simp only [norm_neg, norm_smul, Complex.norm_I, one_mul, Complex.norm_real]
            norm_num
        _ ≤ 2⁻¹ * (‖π x‖ + ‖star (π x)‖) := by gcongr; exact norm_sub_le _ _
        _ ≤ 2⁻¹ * (‖π x‖ + C * ‖π x‖) := by gcongr; exact hC (π x)
        _ = 2⁻¹ * (1 + C) * ‖π x‖ := by ring
        _ ≤ 2⁻¹ * (1 + C) * ‖x‖ := by gcongr; exact JacobsonQuotient.norm_mkRingHom_le x
    calc ‖ψ x‖ = ‖φ (realPart x : A) + Complex.I * φ (imaginaryPart x : A)‖ := rfl
      _ ≤ ‖φ (realPart x : A)‖ + ‖Complex.I * φ (imaginaryPart x : A)‖ := norm_add_le _ _
      _ = ‖φ (realPart x : A)‖ + ‖φ (imaginaryPart x : A)‖ := by
          rw [norm_mul, Complex.norm_I, one_mul]
      _ ≤ 2⁻¹ * (1 + C) * ‖x‖ + 2⁻¹ * (1 + C) * ‖x‖ := add_le_add hre_norm him_norm
      _ = (1 + C) * ‖x‖ := by ring
  exact AddMonoidHomClass.continuous_of_bound ψ (1 + C) hbound

private lemma characterGenerating_commutator_eq_zero {φ : A → ℂ} (hcont : Continuous φ)
    (hφ : IsSpectrallyMultiplicative φ) (hone : φ 1 = 1) (ψ : A →L[ℂ] ℂ)
    (hψ_def : ∀ x : A, ψ x = characterGenerating φ x) (x y : A) :
    ψ (x * y - y * x) = 0 := by
  let +nondep : NormedAlgebra ℚ A := RestrictScalars.normedAlgebra ℚ ℂ A
  have hexp_mul : Tendsto
      (fun t : ℝ ↦ NormedSpace.exp ((t : ℂ) • x) * NormedSpace.exp ((t : ℂ) • y))
      (𝓝 0) (𝓝 (1 : A)) := by
    have hx0 : Tendsto (fun t : ℝ ↦ NormedSpace.exp ((t : ℂ) • x)) (𝓝 0) (𝓝 1) := by
      have hc : Continuous (fun t : ℝ ↦ NormedSpace.exp ((t : ℂ) • x)) :=
        NormedSpace.exp_continuous.comp (Complex.continuous_ofReal.smul continuous_const)
      simpa only [Complex.ofReal_zero, zero_smul, NormedSpace.exp_zero] using hc.tendsto 0
    have hy0 : Tendsto (fun t : ℝ ↦ NormedSpace.exp ((t : ℂ) • y)) (𝓝 0) (𝓝 1) := by
      have hc : Continuous (fun t : ℝ ↦ NormedSpace.exp ((t : ℂ) • y)) :=
        NormedSpace.exp_continuous.comp (Complex.continuous_ofReal.smul continuous_const)
      simpa only [Complex.ofReal_zero, zero_smul, NormedSpace.exp_zero] using hc.tendsto 0
    simpa only [one_mul] using hx0.mul hy0
  have hz1_tend : Tendsto
      (fun t : ℝ ↦
        ψ (NormedSpace.log (NormedSpace.exp ((t : ℂ) • x) * NormedSpace.exp ((t : ℂ) • y))))
      (𝓝 0) (𝓝 0) := by
    have hlog1 : ContinuousAt (NormedSpace.log : A → A) 1 :=
      (NormedSpace.analyticAt_log_one ℚ A).continuousAt
    have hcomp : Tendsto
        (fun t : ℝ ↦
          ψ (NormedSpace.log (NormedSpace.exp ((t : ℂ) • x) * NormedSpace.exp ((t : ℂ) • y))))
        (𝓝 0) (𝓝 (ψ (NormedSpace.log 1))) :=
      (ψ.continuous.tendsto _).comp (hlog1.tendsto.comp hexp_mul)
    simpa only [NormedSpace.log_one, map_zero] using hcomp
  have hz2_tend : Tendsto (fun t : ℝ ↦ (t : ℂ) * (ψ x + ψ y)) (𝓝 0) (𝓝 0) := by
    simpa only [Complex.ofReal_zero, zero_mul] using
      (Complex.continuous_ofReal.tendsto 0).mul_const (ψ x + ψ y)
  have hexp_eq : ∀ᶠ t : ℝ in 𝓝 0,
      ψ (NormedSpace.log (NormedSpace.exp ((t : ℂ) • x) * NormedSpace.exp ((t : ℂ) • y))) =
        (t : ℂ) * (ψ x + ψ y) := by
    have hev_log := hexp_mul.eventually (NormedSpace.eventually_exp_log A)
    have hev1 := hz1_tend.eventually (NormedSpace.eventually_log_exp ℂ)
    have hev2 := hz2_tend.eventually (NormedSpace.eventually_log_exp ℂ)
    filter_upwards [hev_log, hev1, hev2] with t ht hlog1 hlog2
    have hcexp1 : Complex.exp
        (ψ (NormedSpace.log (NormedSpace.exp ((t : ℂ) • x) * NormedSpace.exp ((t : ℂ) • y)))) =
        Complex.exp ((t : ℂ) * (ψ x + ψ y)) := by
      have h1 := (goodUnit_exp_and_mem hcont hφ hone (one_mem_goodUnit hone)
        (NormedSpace.log (NormedSpace.exp ((t : ℂ) • x) * NormedSpace.exp ((t : ℂ) • y)))).2
      simp only [Units.val_one, hone, one_mul, ← hψ_def] at h1
      rw [← h1, ht]
      have hux : TauCeti.expUnit ((t : ℂ) • x) ∈ GoodUnit φ := by
        simpa only [one_mul] using
          (goodUnit_exp_and_mem hcont hφ hone (one_mem_goodUnit hone) ((t : ℂ) • x)).1
      have huy := (goodUnit_exp_and_mem hcont hφ hone hux ((t : ℂ) • y)).2
      have hx := (goodUnit_exp_and_mem hcont hφ hone (one_mem_goodUnit hone) ((t : ℂ) • x)).2
      simp only [Units.val_one, hone, one_mul, TauCeti.expUnit_coe, ← hψ_def] at huy hx
      rw [huy, hx, ← Complex.exp_add]
      congr 1
      rw [map_smul, map_smul, smul_eq_mul, smul_eq_mul, mul_add]
    rw [Complex.exp_eq_exp_ℂ] at hcexp1
    have hcexp2 : NormedSpace.exp
        (ψ (NormedSpace.log (NormedSpace.exp ((t : ℂ) • x) * NormedSpace.exp ((t : ℂ) • y)))) =
        NormedSpace.exp ((t : ℂ) * (ψ x + ψ y)) := hcexp1
    rw [← hlog1, hcexp2, hlog2]
  have hp_tend : Tendsto (fun t : ℝ ↦ ((t : ℂ) • x, (t : ℂ) • y)) (𝓝 0) (𝓝 ((0, 0) : A × A)) := by
    have hx0 : Tendsto (fun t : ℝ ↦ (t : ℂ) • x) (𝓝 0) (𝓝 0) := by
      simpa only [Complex.ofReal_zero, zero_smul] using
        (Complex.continuous_ofReal.tendsto 0).smul_const x
    have hy0 : Tendsto (fun t : ℝ ↦ (t : ℂ) • y) (𝓝 0) (𝓝 0) := by
      simpa only [Complex.ofReal_zero, zero_smul] using
        (Complex.continuous_ofReal.tendsto 0).smul_const y
    exact hx0.prodMk_nhds hy0
  have hbch :
      (fun t : ℝ ↦ NormedSpace.log (NormedSpace.exp ((t : ℂ) • x) * NormedSpace.exp ((t : ℂ) • y)) -
        ((t : ℂ) • x + (t : ℂ) • y +
          (2⁻¹ : ℂ) • (((t : ℂ) • x) * ((t : ℂ) • y) - ((t : ℂ) • y) * ((t : ℂ) • x))))
        =O[𝓝 0] fun t : ℝ ↦ ‖((t : ℂ) • x, (t : ℂ) • y)‖ ^ 3 := by
    let +nondep : NormedAlgebra ℝ A := RestrictScalars.normedAlgebra ℝ ℂ A
    have hhalf_eq (z : A) : (2⁻¹ : ℝ) • z = (2⁻¹ : ℂ) • z := by
      rw [Algebra.smul_def, Algebra.smul_def]
      congr 1
      have hL : algebraMap ℝ A (2⁻¹ : ℝ) * (2 : A) = 1 := by
        rw [← map_ofNat (algebraMap ℝ A) 2, ← map_mul]
        norm_num
      have hR : (2 : A) * algebraMap ℂ A (2⁻¹ : ℂ) = 1 := by
        rw [← map_ofNat (algebraMap ℂ A) 2, ← map_mul]
        norm_num
      calc algebraMap ℝ A (2⁻¹ : ℝ)
          = algebraMap ℝ A (2⁻¹ : ℝ) * ((2 : A) * algebraMap ℂ A (2⁻¹ : ℂ)) := by
              rw [hR, mul_one]
        _ = (algebraMap ℝ A (2⁻¹ : ℝ) * (2 : A)) * algebraMap ℂ A (2⁻¹ : ℂ) := by
              rw [mul_assoc]
        _ = algebraMap ℂ A (2⁻¹ : ℂ) := by rw [hL, one_mul]
    have hraw := (NormedSpace.isBigO_log_exp_mul_exp_sub_firstOrder A).comp_tendsto hp_tend
    refine hraw.congr' (.of_forall fun t ↦ ?_) EventuallyEq.rfl
    dsimp only [Function.comp_def]
    rw [hhalf_eq]
  obtain ⟨C, hC_pos, hC⟩ := hbch.exists_pos
  rw [Asymptotics.isBigOWith_iff] at hC
  set K : ℝ := ‖ψ‖ + 1
  have hK_pos : 0 < K := by positivity
  have hK : ∀ z : A, ‖ψ z‖ ≤ K * ‖z‖ := fun z ↦
    (ψ.le_opNorm z).trans (mul_le_mul_of_nonneg_right (by linarith) (norm_nonneg z))
  have hseq : ∀ᶠ n : ℕ in atTop,
      ‖ψ (x * y - y * x)‖ ≤ (2 * K * C * (max ‖x‖ ‖y‖) ^ 3) * (n : ℝ)⁻¹ := by
    have hinv : Tendsto (fun n : ℕ ↦ (n : ℝ)⁻¹) atTop (𝓝 0) :=
      tendsto_inv_atTop_nhds_zero_nat
    filter_upwards [eventually_ge_atTop 1, hinv.eventually hexp_eq, hinv.eventually hC]
      with n hn ht hcb
    rw [Real.norm_of_nonneg (pow_nonneg (norm_nonneg _) 3)] at hcb
    set t : ℝ := (n : ℝ)⁻¹
    have ht_pos : 0 < t := inv_pos.mpr (Nat.cast_pos.mpr (by omega))
    have hcomm_eq :
        ψ (NormedSpace.log (NormedSpace.exp ((t : ℂ) • x) * NormedSpace.exp ((t : ℂ) • y)) -
          ((t : ℂ) • x + (t : ℂ) • y +
            (2⁻¹ : ℂ) • (((t : ℂ) • x) * ((t : ℂ) • y) - ((t : ℂ) • y) * ((t : ℂ) • x)))) =
          -((2⁻¹ * t ^ 2 : ℝ) : ℂ) * ψ (x * y - y * x) := by
      have hid : ((t : ℂ) • x) * ((t : ℂ) • y) - ((t : ℂ) • y) * ((t : ℂ) • x) =
          ((t : ℂ) ^ 2) • (x * y - y * x) := by
        rw [Algebra.mul_smul_comm, Algebra.smul_mul_assoc, smul_smul,
          Algebra.mul_smul_comm, Algebra.smul_mul_assoc, smul_smul, mul_comm (t : ℂ) (t : ℂ),
          ← sq, ← smul_sub]
      rw [map_sub, map_add, map_add, ht, hid, smul_smul,
        map_smul, map_smul, map_smul, smul_eq_mul, smul_eq_mul, smul_eq_mul]
      push_cast
      ring
    have hnorm_lhs :
        ‖ψ (NormedSpace.log (NormedSpace.exp ((t : ℂ) • x) * NormedSpace.exp ((t : ℂ) • y)) -
          ((t : ℂ) • x + (t : ℂ) • y +
            (2⁻¹ : ℂ) • (((t : ℂ) • x) * ((t : ℂ) • y) - ((t : ℂ) • y) * ((t : ℂ) • x))))‖ =
          (2⁻¹ * t ^ 2) * ‖ψ (x * y - y * x)‖ := by
      rw [hcomm_eq, norm_mul, norm_neg, Complex.norm_real,
        Real.norm_of_nonneg (by positivity)]
    have hp_cube : ‖((t : ℂ) • x, (t : ℂ) • y)‖ ^ 3 ≤ (max ‖x‖ ‖y‖) ^ 3 * t ^ 3 := by
      have hp_le : ‖((t : ℂ) • x, (t : ℂ) • y)‖ ≤ t * max ‖x‖ ‖y‖ := by
        rw [Prod.norm_def, norm_smul, norm_smul, Complex.norm_real,
          Real.norm_of_nonneg ht_pos.le, ← mul_max_of_nonneg _ _ ht_pos.le]
      calc ‖((t : ℂ) • x, (t : ℂ) • y)‖ ^ 3
          ≤ (t * max ‖x‖ ‖y‖) ^ 3 := pow_le_pow_left₀ (norm_nonneg _) hp_le 3
        _ = (max ‖x‖ ‖y‖) ^ 3 * t ^ 3 := by ring
    have hquad_le : (2⁻¹ * t ^ 2) * ‖ψ (x * y - y * x)‖ ≤
        K * C * (max ‖x‖ ‖y‖) ^ 3 * t ^ 3 := by
      calc (2⁻¹ * t ^ 2) * ‖ψ (x * y - y * x)‖
          = ‖ψ (NormedSpace.log (NormedSpace.exp ((t : ℂ) • x) * NormedSpace.exp ((t : ℂ) • y)) -
              ((t : ℂ) • x + (t : ℂ) • y +
                (2⁻¹ : ℂ) • (((t : ℂ) • x) * ((t : ℂ) • y) -
                  ((t : ℂ) • y) * ((t : ℂ) • x))))‖ := hnorm_lhs.symm
        _ ≤ K * ‖NormedSpace.log (NormedSpace.exp ((t : ℂ) • x) * NormedSpace.exp ((t : ℂ) • y)) -
              ((t : ℂ) • x + (t : ℂ) • y +
                (2⁻¹ : ℂ) • (((t : ℂ) • x) * ((t : ℂ) • y) -
                  ((t : ℂ) • y) * ((t : ℂ) • x)))‖ := hK _
        _ ≤ K * (C * ‖((t : ℂ) • x, (t : ℂ) • y)‖ ^ 3) :=
              mul_le_mul_of_nonneg_left hcb hK_pos.le
        _ ≤ K * (C * ((max ‖x‖ ‖y‖) ^ 3 * t ^ 3)) :=
              mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left hp_cube hC_pos.le) hK_pos.le
        _ = K * C * (max ‖x‖ ‖y‖) ^ 3 * t ^ 3 := by ring
    have hcoeff_pos : 0 < 2⁻¹ * t ^ 2 := by positivity
    have hle : (2⁻¹ * t ^ 2) * ‖ψ (x * y - y * x)‖ ≤
        (2⁻¹ * t ^ 2) * ((2 * K * C * (max ‖x‖ ‖y‖) ^ 3) * t) :=
      hquad_le.trans_eq (by ring)
    exact le_of_mul_le_mul_left hle hcoeff_pos
  have htend0 : Tendsto (fun n : ℕ ↦ (2 * K * C * (max ‖x‖ ‖y‖) ^ 3) * (n : ℝ)⁻¹)
      atTop (𝓝 0) := by
    have h := tendsto_inv_atTop_nhds_zero_nat.const_mul (2 * K * C * (max ‖x‖ ‖y‖) ^ 3)
    rwa [mul_zero] at h
  exact norm_le_zero_iff.mp (le_of_tendsto_of_tendsto tendsto_const_nhds htend0 hseq)

private lemma characterGenerating_sq_of_isSelfAdjoint {φ : A → ℂ} (hcont : Continuous φ)
    (hφ : IsSpectrallyMultiplicative φ) (hone : φ 1 = 1) (ψ : A →L[ℂ] ℂ)
    (hψ_def : ∀ x : A, ψ x = characterGenerating φ x) {h : A} (hh : IsSelfAdjoint h) :
    ψ (h ^ 2) = ψ h ^ 2 := by
  let +nondep : NormedAlgebra ℚ A := RestrictScalars.normedAlgebra ℚ ℂ A
  have hψ_sa : ∀ {m : A}, IsSelfAdjoint m → ψ m = φ m := by
    intro m hm
    rw [hψ_def m, characterGenerating, hm.coe_realPart, imaginaryPart_eq_zero_iff.mpr hm,
      ZeroMemClass.coe_zero, map_zero_of_isSpectrallyMultiplicative hφ hone, mul_zero, add_zero]
  have hψ1 : ψ 1 = 1 := by rw [hψ_sa (.one A), hone]
  have h1tA : Tendsto (fun t : ℝ ↦ 1 + (t : ℂ) • h) (𝓝 0) (𝓝 (1 : A)) := by
    simpa only [Complex.ofReal_zero, zero_smul, add_zero] using
      tendsto_const_nhds.add ((Complex.continuous_ofReal.tendsto 0).smul_const h)
  have h1tC : Tendsto (fun t : ℝ ↦ 1 + (t : ℂ) * ψ h) (𝓝 0) (𝓝 (1 : ℂ)) := by
    simpa only [Complex.ofReal_zero, zero_mul, add_zero] using
      tendsto_const_nhds.add ((Complex.continuous_ofReal.tendsto 0).mul_const (ψ h))
  have hw1 : Tendsto (fun t : ℝ ↦ ψ (NormedSpace.log (1 + (t : ℂ) • h))) (𝓝 0) (𝓝 0) := by
    have hlog1 : ContinuousAt (NormedSpace.log : A → A) 1 :=
      (NormedSpace.analyticAt_log_one ℚ A).continuousAt
    have hcomp : Tendsto (fun t : ℝ ↦ ψ (NormedSpace.log (1 + (t : ℂ) • h)))
        (𝓝 0) (𝓝 (ψ (NormedSpace.log 1))) :=
      (ψ.continuous.tendsto _).comp (hlog1.tendsto.comp h1tA)
    simpa only [NormedSpace.log_one, map_zero] using hcomp
  have hw2 : Tendsto (fun t : ℝ ↦ NormedSpace.log (1 + (t : ℂ) * ψ h)) (𝓝 0) (𝓝 0) := by
    have hlog1 : ContinuousAt (NormedSpace.log : ℂ → ℂ) 1 :=
      (NormedSpace.analyticAt_log_one ℚ ℂ).continuousAt
    have hcomp : Tendsto (fun t : ℝ ↦ NormedSpace.log (1 + (t : ℂ) * ψ h))
        (𝓝 0) (𝓝 (NormedSpace.log 1)) :=
      hlog1.tendsto.comp h1tC
    simpa only [NormedSpace.log_one] using hcomp
  have hlog_eq : ∀ᶠ t : ℝ in 𝓝 0,
      ψ (NormedSpace.log (1 + (t : ℂ) • h)) = NormedSpace.log (1 + (t : ℂ) * ψ h) := by
    have hevA := h1tA.eventually (NormedSpace.eventually_exp_log A)
    have hevC := h1tC.eventually (NormedSpace.eventually_exp_log ℂ)
    have hev1 := hw1.eventually (NormedSpace.eventually_log_exp ℂ)
    have hev2 := hw2.eventually (NormedSpace.eventually_log_exp ℂ)
    filter_upwards [hevA, hevC, hev1, hev2] with t htA htC hlog1 hlog2
    have hsa_t : IsSelfAdjoint (1 + (t : ℂ) • h) := by
      rw [Complex.coe_smul t h]
      exact (IsSelfAdjoint.one A).add (IsSelfAdjoint.smul (star_trivial t) hh)
    have hcexp := (goodUnit_exp_and_mem hcont hφ hone (one_mem_goodUnit hone)
      (NormedSpace.log (1 + (t : ℂ) • h))).2
    simp only [Units.val_one, hone, one_mul, ← hψ_def] at hcexp
    rw [htA, ← hψ_sa hsa_t, map_add, hψ1, map_smul, smul_eq_mul, ← htC] at hcexp
    rw [Complex.exp_eq_exp_ℂ] at hcexp
    rw [← hlog1, ← hcexp, hlog2]
  have huA : Tendsto (fun t : ℝ ↦ (t : ℂ) • h) (𝓝 0) (𝓝 (0 : A)) := by
    simpa only [Complex.ofReal_zero, zero_smul] using
      (Complex.continuous_ofReal.tendsto 0).smul_const h
  have huC : Tendsto (fun t : ℝ ↦ (t : ℂ) * ψ h) (𝓝 0) (𝓝 (0 : ℂ)) := by
    simpa only [Complex.ofReal_zero, zero_mul] using
      (Complex.continuous_ofReal.tendsto 0).mul_const (ψ h)
  have hqA := (NormedSpace.isBigO_log_one_add_sub_quadratic ℂ A).comp_tendsto huA
  have hqC := (NormedSpace.isBigO_log_one_add_sub_quadratic ℂ ℂ).comp_tendsto huC
  obtain ⟨C₁, hC₁_pos, hC₁⟩ := hqA.exists_pos
  obtain ⟨C₂, hC₂_pos, hC₂⟩ := hqC.exists_pos
  rw [Asymptotics.isBigOWith_iff] at hC₁ hC₂
  set K : ℝ := ‖ψ‖ + 1
  have hK_pos : 0 < K := by positivity
  have hK : ∀ z : A, ‖ψ z‖ ≤ K * ‖z‖ := fun z ↦
    (ψ.le_opNorm z).trans (mul_le_mul_of_nonneg_right (by linarith) (norm_nonneg z))
  set M : ℝ := 2 * (C₂ * ‖ψ h‖ ^ 3 + K * C₁ * ‖h‖ ^ 3)
  have hseq : ∀ᶠ n : ℕ in atTop, ‖ψ (h ^ 2) - ψ h ^ 2‖ ≤ M * (n : ℝ)⁻¹ := by
    have hinv : Tendsto (fun n : ℕ ↦ (n : ℝ)⁻¹) atTop (𝓝 0) :=
      tendsto_inv_atTop_nhds_zero_nat
    filter_upwards [eventually_ge_atTop 1, hinv.eventually hlog_eq, hinv.eventually hC₁,
      hinv.eventually hC₂] with n hn ht hc1 hc2
    dsimp only [Function.comp_def] at hc1 hc2
    rw [Real.norm_of_nonneg (pow_nonneg (norm_nonneg _) 3)] at hc1 hc2
    set t : ℝ := (n : ℝ)⁻¹
    have ht_pos : 0 < t := inv_pos.mpr (Nat.cast_pos.mpr (by omega))
    have hdiff_id :
        (NormedSpace.log (1 + (t : ℂ) * ψ h) -
          ((t : ℂ) * ψ h - (2⁻¹ : ℂ) • ((t : ℂ) * ψ h) ^ 2)) -
        ψ (NormedSpace.log (1 + (t : ℂ) • h) -
          ((t : ℂ) • h - (2⁻¹ : ℂ) • ((t : ℂ) • h) ^ 2)) =
        -((2⁻¹ * t ^ 2 : ℝ) : ℂ) * (ψ (h ^ 2) - ψ h ^ 2) := by
      rw [map_sub, map_sub, smul_pow, mul_pow, smul_eq_mul, map_smul, map_smul, map_smul,
        smul_eq_mul, smul_eq_mul, smul_eq_mul, ht]
      push_cast; ring
    have hnorm_lhs :
        ‖(NormedSpace.log (1 + (t : ℂ) * ψ h) -
          ((t : ℂ) * ψ h - (2⁻¹ : ℂ) • ((t : ℂ) * ψ h) ^ 2)) -
        ψ (NormedSpace.log (1 + (t : ℂ) • h) -
          ((t : ℂ) • h - (2⁻¹ : ℂ) • ((t : ℂ) • h) ^ 2))‖ =
        (2⁻¹ * t ^ 2) * ‖ψ (h ^ 2) - ψ h ^ 2‖ := by
      rw [hdiff_id, norm_mul, norm_neg, Complex.norm_real, Real.norm_of_nonneg (by positivity)]
    have hc1' : ‖ψ (NormedSpace.log (1 + (t : ℂ) • h) -
        ((t : ℂ) • h - (2⁻¹ : ℂ) • ((t : ℂ) • h) ^ 2))‖ ≤ K * C₁ * ‖h‖ ^ 3 * t ^ 3 := by
      calc ‖ψ (NormedSpace.log (1 + (t : ℂ) • h) -
              ((t : ℂ) • h - (2⁻¹ : ℂ) • ((t : ℂ) • h) ^ 2))‖
          ≤ K * ‖NormedSpace.log (1 + (t : ℂ) • h) -
              ((t : ℂ) • h - (2⁻¹ : ℂ) • ((t : ℂ) • h) ^ 2)‖ := hK _
        _ ≤ K * (C₁ * ‖(t : ℂ) • h‖ ^ 3) := mul_le_mul_of_nonneg_left hc1 hK_pos.le
        _ = K * C₁ * ‖h‖ ^ 3 * t ^ 3 := by
            rw [norm_smul, Complex.norm_real, Real.norm_of_nonneg ht_pos.le]; ring
    have hc2' : ‖NormedSpace.log (1 + (t : ℂ) * ψ h) -
        ((t : ℂ) * ψ h - (2⁻¹ : ℂ) • ((t : ℂ) * ψ h) ^ 2)‖ ≤ C₂ * ‖ψ h‖ ^ 3 * t ^ 3 := by
      refine hc2.trans_eq ?_
      rw [norm_mul, Complex.norm_real, Real.norm_of_nonneg ht_pos.le]; ring
    have hquad_le : (2⁻¹ * t ^ 2) * ‖ψ (h ^ 2) - ψ h ^ 2‖ ≤
        (C₂ * ‖ψ h‖ ^ 3 + K * C₁ * ‖h‖ ^ 3) * t ^ 3 := by
      calc (2⁻¹ * t ^ 2) * ‖ψ (h ^ 2) - ψ h ^ 2‖
          = ‖(NormedSpace.log (1 + (t : ℂ) * ψ h) -
              ((t : ℂ) * ψ h - (2⁻¹ : ℂ) • ((t : ℂ) * ψ h) ^ 2)) -
            ψ (NormedSpace.log (1 + (t : ℂ) • h) -
              ((t : ℂ) • h - (2⁻¹ : ℂ) • ((t : ℂ) • h) ^ 2))‖ := hnorm_lhs.symm
        _ ≤ ‖NormedSpace.log (1 + (t : ℂ) * ψ h) -
              ((t : ℂ) * ψ h - (2⁻¹ : ℂ) • ((t : ℂ) * ψ h) ^ 2)‖ +
            ‖ψ (NormedSpace.log (1 + (t : ℂ) • h) -
              ((t : ℂ) • h - (2⁻¹ : ℂ) • ((t : ℂ) • h) ^ 2))‖ := norm_sub_le _ _
        _ ≤ C₂ * ‖ψ h‖ ^ 3 * t ^ 3 + K * C₁ * ‖h‖ ^ 3 * t ^ 3 := add_le_add hc2' hc1'
        _ = (C₂ * ‖ψ h‖ ^ 3 + K * C₁ * ‖h‖ ^ 3) * t ^ 3 := by ring
    have hcoeff_pos : 0 < 2⁻¹ * t ^ 2 := by positivity
    have hle : (2⁻¹ * t ^ 2) * ‖ψ (h ^ 2) - ψ h ^ 2‖ ≤ (2⁻¹ * t ^ 2) * (M * t) :=
      hquad_le.trans_eq (by dsimp only [M]; ring)
    exact le_of_mul_le_mul_left hle hcoeff_pos
  have htend0 : Tendsto (fun n : ℕ ↦ M * (n : ℝ)⁻¹) atTop (𝓝 0) := by
    simpa only [mul_zero] using tendsto_inv_atTop_nhds_zero_nat.const_mul M
  exact sub_eq_zero.mp (norm_le_zero_iff.mp
    (le_of_tendsto_of_tendsto tendsto_const_nhds htend0 hseq))

/-- Additivity of `characterGenerating φ` for a continuous spectrally multiplicative functional
satisfying `φ 1 = 1`. -/
theorem characterGenerating_add {φ : A → ℂ} (hcont : Continuous φ)
    (hφ : IsSpectrallyMultiplicative φ) (hone : φ 1 = 1) (x y : A) :
    characterGenerating φ (x + y) = characterGenerating φ x + characterGenerating φ y := by
  dsimp only [characterGenerating]
  rw [map_add, AddSubgroup.coe_add, map_add, AddSubgroup.coe_add,
    phi_add_of_isSelfAdjoint hcont hφ hone (realPart x).property (realPart y).property,
    phi_add_of_isSelfAdjoint hcont hφ hone (imaginaryPart x).property (imaginaryPart y).property]
  ring

private lemma characterGenerating_real_smul {φ : A → ℂ} (hcont : Continuous φ)
    (hφ : IsSpectrallyMultiplicative φ) (hone : φ 1 = 1) (r : ℝ) (x : A) :
    characterGenerating φ (r • x) = r * characterGenerating φ x := by
  dsimp only [characterGenerating]
  rw [map_smul, selfAdjoint.val_smul, map_smul, selfAdjoint.val_smul,
    phi_real_smul_of_isSelfAdjoint hcont hφ hone r (realPart x).property,
    phi_real_smul_of_isSelfAdjoint hcont hφ hone r (imaginaryPart x).property]
  ring

private lemma characterGenerating_I_smul {φ : A → ℂ} (hcont : Continuous φ)
    (hφ : IsSpectrallyMultiplicative φ) (hone : φ 1 = 1) (x : A) :
    characterGenerating φ (Complex.I • x) = Complex.I * characterGenerating φ x := by
  dsimp only [characterGenerating]
  rw [realPart_I_smul, imaginaryPart_I_smul, AddSubgroup.coe_neg,
    show -(imaginaryPart x : A) = (-1 : ℝ) • (imaginaryPart x : A) by simp,
    phi_real_smul_of_isSelfAdjoint hcont hφ hone (-1) (imaginaryPart x).property]
  push_cast
  linear_combination -(φ (imaginaryPart x : A)) * Complex.I_sq

/-- Complex homogeneity of `characterGenerating φ` for a continuous spectrally multiplicative
functional satisfying `φ 1 = 1`. -/
theorem characterGenerating_smul {φ : A → ℂ} (hcont : Continuous φ)
    (hφ : IsSpectrallyMultiplicative φ) (hone : φ 1 = 1) (c : ℂ) (x : A) :
    characterGenerating φ (c • x) = c * characterGenerating φ x := by
  have hc : c • x = c.re • x + c.im • (Complex.I • x) := by
    rw [← Complex.coe_smul c.re x, ← Complex.coe_smul c.im (Complex.I • x), smul_smul,
      ← add_smul, Complex.re_add_im]
  rw [hc, characterGenerating_add hcont hφ hone, characterGenerating_real_smul hcont hφ hone,
    characterGenerating_real_smul hcont hφ hone, characterGenerating_I_smul hcont hφ hone]
  nth_rw 3 [← Complex.re_add_im c]
  ring

omit [CompleteSpace A] [IsHermitianStarAlgebra A] in
/-- Unitality `characterGenerating φ 1 = 1` when `φ 1 = 1` and `φ` is spectrally multiplicative. -/
theorem characterGenerating_one {φ : A → ℂ} (hφ : IsSpectrallyMultiplicative φ)
    (hone : φ 1 = 1) : characterGenerating φ 1 = 1 := by
  dsimp only [characterGenerating]
  rw [(IsSelfAdjoint.one A).coe_realPart, imaginaryPart_eq_zero_iff.mpr (.one A),
    ZeroMemClass.coe_zero, hone, map_zero_of_isSpectrallyMultiplicative hφ hone, mul_zero,
    add_zero]

/-- Multiplicativity of `characterGenerating φ` for a continuous spectrally multiplicative
functional satisfying `φ 1 = 1` on a unital Hermitian Banach `⋆`-algebra. -/
theorem characterGenerating_mul {φ : A → ℂ} (hcont : Continuous φ)
    (hφ : IsSpectrallyMultiplicative φ) (hone : φ 1 = 1) (x y : A) :
    characterGenerating φ (x * y) = characterGenerating φ x * characterGenerating φ y := by
  have hadd := characterGenerating_add hcont hφ hone
  have hsmul := characterGenerating_smul hcont hφ hone
  let ψ : A →L[ℂ] ℂ :=
    { toFun := characterGenerating φ
      map_add' := hadd
      map_smul' := hsmul
      cont := continuous_characterGenerating hφ hone hadd hsmul }
  have hψ_sa_mul : ∀ {h k : A}, IsSelfAdjoint h → IsSelfAdjoint k → ψ (h * k) = ψ h * ψ k := by
    intro h k hh hk
    have hsq_sum :=
      characterGenerating_sq_of_isSelfAdjoint hcont hφ hone ψ (fun _ ↦ rfl) (hh.add hk)
    have hsq_h := characterGenerating_sq_of_isSelfAdjoint hcont hφ hone ψ (fun _ ↦ rfl) hh
    have hsq_k := characterGenerating_sq_of_isSelfAdjoint hcont hφ hone ψ (fun _ ↦ rfl) hk
    have hcomm := characterGenerating_commutator_eq_zero hcont hφ hone ψ (fun _ ↦ rfl) h k
    have hid : (h + k) ^ 2 = h ^ 2 + (2 : ℂ) • (h * k) - (h * k - k * h) + k ^ 2 := by
      rw [two_smul]; noncomm_ring
    rw [hid, map_add, map_sub, map_add, map_smul, smul_eq_mul, hsq_h, hsq_k, hcomm, sub_zero,
      map_add, add_sq] at hsq_sum
    have h2 : (2 : ℂ) * ψ (h * k) = (2 : ℂ) * (ψ h * ψ k) := by linear_combination hsq_sum
    exact mul_left_cancel₀ two_ne_zero h2
  change ψ (x * y) = ψ x * ψ y
  have hid : x * y =
      (realPart x : A) * (realPart y : A) +
      Complex.I • ((realPart x : A) * (imaginaryPart y : A)) +
      Complex.I • ((imaginaryPart x : A) * (realPart y : A)) +
      (Complex.I * Complex.I) • ((imaginaryPart x : A) * (imaginaryPart y : A)) := by
    conv_lhs =>
      rw [← realPart_add_I_smul_imaginaryPart x, ← realPart_add_I_smul_imaginaryPart y]
    simp only [add_mul, mul_add, Algebra.mul_smul_comm, Algebra.smul_mul_assoc, smul_add,
      smul_smul]
    abel
  rw [hid, map_add, map_add, map_add, map_smul, map_smul, map_smul, smul_eq_mul, smul_eq_mul,
    smul_eq_mul, hψ_sa_mul (realPart x).property (realPart y).property,
    hψ_sa_mul (realPart x).property (imaginaryPart y).property,
    hψ_sa_mul (imaginaryPart x).property (realPart y).property,
    hψ_sa_mul (imaginaryPart x).property (imaginaryPart y).property]
  conv_rhs =>
    rw [← realPart_add_I_smul_imaginaryPart x, ← realPart_add_I_smul_imaginaryPart y]
  simp only [map_add, map_smul, smul_eq_mul]
  ring

/-- **Touré–Schulz–Brits Character-Generating Theorem**: if `φ : A → ℂ` is continuous and
spectrally multiplicative with `φ 1 = 1` on a unital Hermitian complex Banach `⋆`-algebra `A`
(without assuming `[ContinuousStar A]`), then `characterGenerating φ` defines a unital `ℂ`-algebra
character `characterGeneratingAlgHom φ hcont hφ hone : A →ₐ[ℂ] ℂ`. -/
noncomputable def characterGeneratingAlgHom (φ : A → ℂ) (hcont : Continuous φ)
    (hφ : IsSpectrallyMultiplicative φ) (hone : φ 1 = 1) : A →ₐ[ℂ] ℂ where
  toFun := characterGenerating φ
  map_one' := characterGenerating_one hφ hone
  map_mul' := characterGenerating_mul hcont hφ hone
  map_zero' := by simpa only [zero_smul, zero_mul] using characterGenerating_smul hcont hφ hone 0 0
  map_add' := characterGenerating_add hcont hφ hone
  commutes' c := by
    rw [Algebra.algebraMap_eq_smul_one, characterGenerating_smul hcont hφ hone,
      characterGenerating_one hφ hone, mul_one, Algebra.algebraMap_self, RingHom.id_apply]

@[simp, grind =] theorem coe_characterGeneratingAlgHom (φ : A → ℂ) (hcont : Continuous φ)
    (hφ : IsSpectrallyMultiplicative φ) (hone : φ 1 = 1) :
    (characterGeneratingAlgHom φ hcont hφ hone : A → ℂ) = characterGenerating φ :=
  rfl

@[simp, grind =] theorem characterGeneratingAlgHom_apply (φ : A → ℂ) (hcont : Continuous φ)
    (hφ : IsSpectrallyMultiplicative φ) (hone : φ 1 = 1) (x : A) :
    characterGeneratingAlgHom φ hcont hφ hone x = characterGenerating φ x :=
  rfl

@[fun_prop] theorem continuous_characterGeneratingAlgHom (φ : A → ℂ) (hcont : Continuous φ)
    (hφ : IsSpectrallyMultiplicative φ) (hone : φ 1 = 1) :
    Continuous (characterGeneratingAlgHom φ hcont hφ hone) := by
  have hfn : (characterGeneratingAlgHom φ hcont hφ hone : A → ℂ) = characterGenerating φ :=
    coe_characterGeneratingAlgHom φ hcont hφ hone
  rw [hfn]
  exact continuous_characterGenerating hφ hone
    (fun x y ↦ by
      simpa only [← hfn] using map_add (characterGeneratingAlgHom φ hcont hφ hone) x y)
    (fun c x ↦ by
      have h := map_mul (characterGeneratingAlgHom φ hcont hφ hone) (algebraMap ℂ A c) x
      simpa only [← hfn, Algebra.smul_def, AlgHom.commutes, Algebra.algebraMap_self,
        RingHom.id_apply, smul_eq_mul] using h)

theorem characterGeneratingAlgHom_eq_of_isSelfAdjoint (φ : A → ℂ) (hcont : Continuous φ)
    (hφ : IsSpectrallyMultiplicative φ) (hone : φ 1 = 1) {h : A} (hh : IsSelfAdjoint h) :
    characterGeneratingAlgHom φ hcont hφ hone h = φ h := by
  rw [characterGeneratingAlgHom_apply, characterGenerating, hh.coe_realPart,
    imaginaryPart_eq_zero_iff.mpr hh, ZeroMemClass.coe_zero,
    map_zero_of_isSpectrallyMultiplicative hφ hone, mul_zero, add_zero]

theorem characterGeneratingAlgHom_eq_of_mem_connectedComponent (φ : A → ℂ) (hcont : Continuous φ)
    (hφ : IsSpectrallyMultiplicative φ) (hone : φ 1 = 1) {u : Aˣ}
    (hu : u ∈ connectedComponent (1 : Aˣ)) :
    characterGeneratingAlgHom φ hcont hφ hone (u : A) = φ (u : A) := by
  let : NormedAlgebra ℝ A := RestrictScalars.normedAlgebra ℝ ℂ A
  let : NormedAlgebra ℚ A := TauCeti.normedAlgebraRatOfReal
  obtain ⟨l, rfl⟩ := TauCeti.mem_connectedComponentOfOne_iff_exists_prod_expUnit.mp
    (Subgroup.mem_connectedComponentOfOne_iff.mpr hu)
  have hu' : (l.map (TauCeti.expUnit (R := A))).prod ∈
      Submonoid.closure (Set.range (TauCeti.expUnit (R := A))) :=
    Submonoid.list_prod_mem _ fun x hx ↦ by
      obtain ⟨a, _, rfl⟩ := List.mem_map.mp hx
      exact Submonoid.subset_closure ⟨a, rfl⟩
  set ψ := characterGeneratingAlgHom φ hcont hφ hone
  have hψ_cont : Continuous ψ := continuous_characterGeneratingAlgHom φ hcont hφ hone
  have hclosure : ∀ v ∈ Submonoid.closure (Set.range (TauCeti.expUnit (R := A))),
      ψ (v : A) = φ (v : A) := by
    intro v hv
    induction hv using Submonoid.closure_induction with
    | mem x hx =>
      obtain ⟨a, rfl⟩ := hx
      rw [TauCeti.expUnit_coe]
      have h1 : ψ (NormedSpace.exp a) = Complex.exp (ψ a) := by
        rw [Complex.exp_eq_exp_ℂ]
        exact NormedSpace.map_exp ψ hψ_cont a
      have h2 := (goodUnit_exp_and_mem hcont hφ hone (one_mem_goodUnit hone) a).2
      simp only [Units.val_one, hone, one_mul] at h2
      rw [← characterGeneratingAlgHom_apply φ hcont hφ hone a] at h2
      exact h1.trans h2.symm
    | one =>
      simpa only [Units.val_one, map_one] using hone.symm
    | mul x y hx hy ihx ihy =>
      have hx_good : x ∈ GoodUnit φ := by
        have h := (goodUnit_closure_exp hcont hφ hone (one_mem_goodUnit hone) hx).1
        rwa [one_mul] at h
      have hmul_φ := (goodUnit_closure_exp hcont hφ hone hx_good hy).2
      rw [Units.val_mul, map_mul, ihx, ihy, hmul_φ]
  exact hclosure _ hu'

end CharacterGeneratingTheorem

end StarAlgebra
