/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The PaperLib contributors
-/
module

public import PaperLib.Analysis.StarAlgebra.SymmetricBanach
public import Mathlib.Analysis.CStarAlgebra.Matrix

import Mathlib.Algebra.Algebra.Spectrum.Pi
import Mathlib.Analysis.Normed.Algebra.GelfandFormula

/-!
# Hulanicki's Lemma for Symmetric Banach `⋆`-Algebras

Spectral characterizations of Hermitian and symmetric unital complex `⋆`-algebras, spectral
inclusion and inverse-closedness criteria for unital algebra homomorphisms, and **Hulanicki's
lemma** (Hulanicki 1972): for any unital `⋆`-algebra homomorphism `φ : A →⋆ₐ[ℂ] B` from a unital
complex `⋆`-algebra `A` into a symmetric unital complex Banach `⋆`-algebra `B` (with no
injectivity or continuity assumption on `φ`), spectral-radius domination
`∀ h : A, IsSelfAdjoint h → spectralRadius ℂ h ≤ spectralRadius ℂ (φ h)` on self-adjoint elements
implies inverse-closedness `∀ a : A, IsUnit (φ a) → IsUnit a`, full spectral invariance
`∀ a : A, spectrum ℂ (φ a) = spectrum ℂ a`, spectral-radius preservation on all elements of `A`,
and inherited symmetry `IsSymmetricStarAlgebra A`.

When `A` is itself a unital complex Banach `⋆`-algebra, Gelfand's spectral radius formula yields
the equivalent formulation in terms of `gelfandRadius`. We also record the direct specialization
to a `StarSubalgebra ℂ B` and establish non-vacuity and sharpness witnesses: the `⋆`-subalgebra of
`2 × 2` complex diagonal matrices inside `Matrix (Fin 2) (Fin 2) ℂ`, the swap-involution Banach
`⋆`-algebra `StarAlgebra.SwapComplexProd` showing that symmetry of `B` cannot be omitted for the
symmetry conclusion, and the coordinate projection `StarAlgHom.fst ℂ ℂ ℂ` showing that
spectral-radius domination on self-adjoint elements cannot be omitted for inverse-closedness.

All theorems in this module are proved purely under standard Lean axioms.

## Main declarations

* `StarAlgebra.isHermitianStarAlgebra_iff_spectrum_im_eq_zero`,
  `StarAlgebra.isHermitianStarAlgebra_iff_forall_mem_spectrum_eq_re`,
  `StarAlgebra.isSymmetricStarAlgebra_iff_spectrum_star_mul_self_nonneg`,
  `StarAlgebra.isSymmetricStarAlgebra_iff_forall_star_mul_self_mem_spectralNonnegCone`: spectral
  characterizations of Hermitian and symmetric unital complex `⋆`-algebras.
* `StarAlgebra.spectrum_subset_of_algHom`, `StarAlgebra.isUnit_imp_iff_spectrum_eq_of_algHom`,
  `StarAlgebra.spectralRadius_map_le_of_algHom`, `StarAlgebra.gelfandRadius_map_le_of_algHom`:
  spectral inclusion, inverse-closedness equivalence, and spectral/Gelfand radius monotonicity.
* `StarAlgebra.isUnit_of_isUnit_map_of_spectralRadius_le`,
  `StarAlgebra.isSymmetricStarAlgebra_of_isUnit_map`,
  `StarAlgebra.isSymmetricStarAlgebra_of_spectralRadius_le`,
  `StarAlgebra.spectrum_map_eq_of_spectralRadius_le`,
  `StarAlgebra.spectralRadius_map_eq_of_spectralRadius_le`,
  `StarAlgebra.hulanicki_lemma_tfae`: Hulanicki's lemma and its `TFAE` characterization.
* `StarAlgebra.isUnit_of_isUnit_map_of_gelfandRadius_le`,
  `StarAlgebra.isSymmetricStarAlgebra_of_gelfandRadius_le`,
  `StarAlgebra.spectrum_map_eq_of_gelfandRadius_le`,
  `StarAlgebra.hulanicki_lemma_gelfandRadius_tfae`,
  `StarSubalgebra.isUnit_coe_iff_of_spectralRadius_le`,
  `StarSubalgebra.spectrum_coe_eq_of_spectralRadius_le`,
  `StarSubalgebra.isSymmetricStarAlgebra_of_spectralRadius_le`,
  `StarSubalgebra.hulanicki_lemma_tfae`: Gelfand-radius Banach formulation and `⋆`-subalgebra
  specializations.
* `StarAlgebra.diagMatrixSubalgebra`, `StarAlgebra.diagMatrixSubalgebra_spectralRadius_le`,
  `StarAlgebra.diagMatrixSubalgebra_isUnit_coe_iff`,
  `StarAlgebra.diagMatrixSubalgebra_spectrum_coe`,
  `StarAlgebra.diagMatrixSubalgebra_isSymmetricStarAlgebra`,
  `StarAlgebra.diagMatrixSubalgebra_hulanicki_tfae_holds`,
  `StarAlgebra.swapComplexProd_id_spectralRadius_and_not_isSymmetric`,
  `StarAlgebra.fstProd_not_isUnit_imp_and_not_spectralRadius_le`: positive and sharpness
  witnesses.

## References

* Lukas Köhldorfer, Peter Balazs, *Wiener pairs of Banach algebras of operator-valued matrices*,
  arXiv:2407.16416 (2024) (source licensed under CC BY 4.0).
-/

public section

open scoped ENNReal NNReal

namespace StarAlgebra

/-! ### Hermitian and symmetric spectral characterizations -/

section Characterizations

variable {A : Type*} [Ring A] [StarRing A] [Algebra ℂ A]

/-- Characterization of Hermitian unital complex `⋆`-algebras by purely real spectra of
self-adjoint elements (`z.im = 0` for all `z ∈ spectrum ℂ h`). -/
theorem isHermitianStarAlgebra_iff_spectrum_im_eq_zero :
    IsHermitianStarAlgebra A ↔
      ∀ {h : A}, IsSelfAdjoint h → ∀ z ∈ spectrum ℂ h, z.im = 0 :=
  isHermitianStarAlgebra_iff

/-- Characterization of Hermitian unital complex `⋆`-algebras via `z = (z.re : ℂ)` on the
complex spectrum of every self-adjoint element. -/
theorem isHermitianStarAlgebra_iff_forall_mem_spectrum_eq_re :
    IsHermitianStarAlgebra A ↔
      ∀ {h : A}, IsSelfAdjoint h → ∀ z ∈ spectrum ℂ h, z = (z.re : ℂ) := by
  rw [isHermitianStarAlgebra_iff]
  refine ⟨fun H _ hh z hz ↦ Complex.ext rfl (by simpa using H hh z hz), fun H _ hh z hz ↦ ?_⟩
  simpa using congrArg Complex.im (H hh z hz)

/-- Characterization of symmetric unital complex `⋆`-algebras by nonnegative real spectrum of
every algebraic square `star a * a`. -/
theorem isSymmetricStarAlgebra_iff_spectrum_star_mul_self_nonneg [StarModule ℂ A] :
    IsSymmetricStarAlgebra A ↔
      ∀ a : A, ∀ z ∈ spectrum ℂ (star a * a), z.im = 0 ∧ 0 ≤ z.re := by
  refine ⟨fun H a _ hz ↦ ?_, fun H ↦ ?_⟩
  · have : IsSymmetricStarAlgebra A := H
    exact im_eq_zero_and_re_nonneg_of_mem_spectrum_star_mul_self a hz
  · rw [isSymmetricStarAlgebra_iff]
    intro a hm
    have hre := (H a (-1) hm).2
    norm_num at hre

/-- Characterization of symmetric unital complex `⋆`-algebras via membership of every algebraic
square `star a * a` in `spectralNonnegCone A`. -/
theorem isSymmetricStarAlgebra_iff_forall_star_mul_self_mem_spectralNonnegCone
    [StarModule ℂ A] :
    IsSymmetricStarAlgebra A ↔ ∀ a : A, star a * a ∈ spectralNonnegCone A := by
  rw [isSymmetricStarAlgebra_iff_spectrum_star_mul_self_nonneg]
  exact ⟨fun H a ↦ ⟨.star_mul_self a, H a⟩, fun H a z hz ↦ (H a).2 z hz⟩

end Characterizations

/-! ### Spectral inclusion and invariance for unital algebra homomorphisms -/

section AlgHomSpectrum

variable {𝕜 A B : Type*}

/-- Every unital algebra homomorphism `φ : A →ₐ[𝕜] B` shrinks spectra:
`spectrum 𝕜 (φ a) ⊆ spectrum 𝕜 a`. -/
theorem spectrum_subset_of_algHom [CommSemiring 𝕜] [Ring A] [Algebra 𝕜 A]
    [Ring B] [Algebra 𝕜 B] (φ : A →ₐ[𝕜] B) (a : A) :
    spectrum 𝕜 (φ a) ⊆ spectrum 𝕜 a :=
  AlgHom.spectrum_apply_subset φ a

/-- A unital algebra homomorphism `φ : A →ₐ[𝕜] B` is inverse-closed
(`∀ a : A, IsUnit (φ a) → IsUnit a`) if and only if it preserves the full spectrum of every
element (`∀ a : A, spectrum 𝕜 (φ a) = spectrum 𝕜 a`). -/
theorem isUnit_imp_iff_spectrum_eq_of_algHom [CommSemiring 𝕜] [Ring A] [Algebra 𝕜 A]
    [Ring B] [Algebra 𝕜 B] (φ : A →ₐ[𝕜] B) :
    (∀ a : A, IsUnit (φ a) → IsUnit a) ↔ ∀ a : A, spectrum 𝕜 (φ a) = spectrum 𝕜 a := by
  refine ⟨fun hinv a ↦ Set.Subset.antisymm (spectrum_subset_of_algHom φ a) fun r hr ↦ ?_,
    fun hspec a ha ↦ ?_⟩
  · intro hr'
    rw [spectrum.mem_resolventSet_iff, ← AlgHom.commutes φ r, ← map_sub] at hr'
    exact hr (hinv _ hr')
  · rw [← spectrum.zero_notMem_iff 𝕜, ← hspec a, spectrum.zero_notMem_iff 𝕜]
    exact ha

/-- Every unital algebra homomorphism `φ : A →ₐ[𝕜] B` does not increase spectral radii:
`spectralRadius 𝕜 (φ a) ≤ spectralRadius 𝕜 a`. -/
theorem spectralRadius_map_le_of_algHom [NormedField 𝕜] [Ring A] [Algebra 𝕜 A]
    [Ring B] [Algebra 𝕜 B] (φ : A →ₐ[𝕜] B) (a : A) :
    spectralRadius 𝕜 (φ a) ≤ spectralRadius 𝕜 a := by
  simp only [spectralRadius_eq_of_unital]
  exact biSup_mono (spectrum_subset_of_algHom φ a)

/-- Every unital algebra homomorphism `φ : A →ₐ[ℂ] B` between complex Banach algebras does not
increase the Gelfand spectral radius: `gelfandRadius (φ a) ≤ gelfandRadius a`. -/
theorem gelfandRadius_map_le_of_algHom [NormedRing A] [CompleteSpace A] [NormedAlgebra ℂ A]
    [NormedRing B] [CompleteSpace B] [NormedAlgebra ℂ B] (φ : A →ₐ[ℂ] B) (a : A) :
    gelfandRadius (φ a) ≤ gelfandRadius a := by
  rw [← ENNReal.ofReal_le_ofReal_iff (gelfandRadius_nonneg a),
    ← spectrum.spectralRadius_eq_gelfandRadius, ← spectrum.spectralRadius_eq_gelfandRadius]
  exact spectralRadius_map_le_of_algHom φ a

end AlgHomSpectrum

/-! ### Hulanicki's lemma -/

section Hulanicki

private lemma isUnit_star_mul_self_of_isUnit_map_of_spectralRadius_le
    {A B : Type*} [Ring A] [StarRing A] [Algebra ℂ A] [StarModule ℂ A]
    [NormedRing B] [CompleteSpace B] [StarRing B] [NormedAlgebra ℂ B] [StarModule ℂ B]
    [IsSymmetricStarAlgebra B] (φ : A →⋆ₐ[ℂ] B)
    (hspec : ∀ h : A, IsSelfAdjoint h → spectralRadius ℂ h ≤ spectralRadius ℂ (φ h))
    {a : A} (ha : IsUnit (φ a)) :
    IsUnit (star a * a) := by
  by_cases hA : Subsingleton A
  · have h1 : star a * a = 1 := Subsingleton.elim _ 1
    exact h1 ▸ isUnit_one
  have : Nontrivial A := not_subsingleton_iff_nontrivial.mp hA
  by_cases hB : Subsingleton B
  · have h1 := hspec 1 (.one A)
    simp only [map_one, spectralRadius_one,
      spectralRadius_of_subsingleton] at h1
    exact absurd h1 (by simp)
  have : Nontrivial B := not_subsingleton_iff_nontrivial.mp hB
  set h : A := star a * a
  have hh : IsSelfAdjoint h := .star_mul_self a
  have hφh_unit : IsUnit (φ h) := by
    rw [map_mul, map_star]
    exact ha.star.mul ha
  have h0_notMem : (0 : ℂ) ∉ spectrum ℂ (φ h) := (spectrum.zero_notMem_iff ℂ).mpr hφh_unit
  have hsp_pos : ∀ z ∈ spectrum ℂ (φ h), z.im = 0 ∧ 0 < z.re := by
    intro z hz
    have hz' : z ∈ spectrum ℂ (star (φ a) * φ a) := by
      simpa only [h, map_mul, map_star] using hz
    obtain ⟨him, hre⟩ := im_eq_zero_and_re_nonneg_of_mem_spectrum_star_mul_self (φ a) hz'
    refine ⟨him, lt_of_le_of_ne hre fun h0 ↦ h0_notMem ?_⟩
    have hz0 : z = 0 := Complex.ext h0.symm (by simpa using him)
    exact hz0 ▸ hz
  obtain ⟨z₀, hz₀, hmin⟩ := (spectrum.isCompact ℂ (φ h)).exists_isMinOn
    (spectrum.nonempty (φ h)) Complex.continuous_re.continuousOn
  obtain ⟨z₁, hz₁, hmax⟩ := (spectrum.isCompact ℂ (φ h)).exists_isMaxOn
    (spectrum.nonempty (φ h)) Complex.continuous_re.continuousOn
  set ε : ℝ := z₀.re
  set M : ℝ := z₁.re
  have hε_pos : 0 < ε := (hsp_pos z₀ hz₀).2
  have hεM : ε ≤ M := hmin hz₁
  have hM_pos : 0 < M := hε_pos.trans_le hεM
  set y : A := (M : ℂ) • (1 : A) - h
  have hy_sa : IsSelfAdjoint y := by
    rw [IsSelfAdjoint, star_sub, star_smul, star_one, Complex.star_def, Complex.conj_ofReal,
      hh.star_eq]
  have hφy : φ y = algebraMap ℂ B (M : ℂ) - φ h := by
    rw [show y = (M : ℂ) • (1 : A) - h from rfl, map_sub, map_smul, map_one,
      Algebra.algebraMap_eq_smul_one]
  have hrad_φy : spectralRadius ℂ (φ y) ≤ ENNReal.ofReal (M - ε) := by
    rw [spectralRadius_eq_of_unital]
    refine iSup₂_le fun w hw ↦ ?_
    rw [hφy, ← spectrum.singleton_sub_eq] at hw
    obtain ⟨_, rfl, z, hz, rfl⟩ := hw
    obtain ⟨hz_im, _⟩ := hsp_pos z hz
    have hεz : ε ≤ z.re := hmin hz
    have hzM : z.re ≤ M := hmax hz
    have hw_eq : (M : ℂ) - z = ((M - z.re : ℝ) : ℂ) :=
      Complex.ext (by simp) (by simp [hz_im])
    have hnorm_le : ‖(M : ℂ) - z‖ ≤ M - ε := by
      rw [hw_eq, Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg (sub_nonneg.mpr hzM)]
      linarith
    rw [eNorm_eq_nnNorm, ← ENNReal.ofReal_coe_nnreal, coe_nnNorm]
    exact ENNReal.ofReal_le_ofReal hnorm_le
  have hrad_y_lt : spectralRadius ℂ y < ‖(M : ℂ)‖ₑ := by
    have h1 : ENNReal.ofReal (M - ε) < ENNReal.ofReal M :=
      (ENNReal.ofReal_lt_ofReal_iff hM_pos).mpr (by linarith)
    have h2 : ‖(M : ℂ)‖ₑ = ENNReal.ofReal M := by
      rw [eNorm_eq_nnNorm, ← ENNReal.ofReal_coe_nnreal, coe_nnNorm, Complex.norm_real,
        Real.norm_eq_abs, abs_of_pos hM_pos]
    exact (hspec y hy_sa).trans_lt (hrad_φy.trans_lt (h2 ▸ h1))
  have hres := spectrum.mem_resolventSet_of_spectralRadius_lt hrad_y_lt
  rw [spectrum.mem_resolventSet_iff, Algebra.algebraMap_eq_smul_one] at hres
  have heq : (M : ℂ) • (1 : A) - y = h := by simp [y]
  exact heq ▸ hres

section AlgebraicDomain

variable {A B : Type*} [Ring A] [StarRing A] [Algebra ℂ A]

/-- An inverse-closed unital `⋆`-homomorphism into a symmetric unital complex `⋆`-algebra forces
the domain algebra to be symmetric. -/
theorem isSymmetricStarAlgebra_of_isUnit_map [Ring B] [StarRing B] [Algebra ℂ B]
    [IsSymmetricStarAlgebra B] (φ : A →⋆ₐ[ℂ] B)
    (hinv : ∀ a : A, IsUnit (φ a) → IsUnit a) :
    IsSymmetricStarAlgebra A := by
  rw [isSymmetricStarAlgebra_iff_forall_isUnit_one_add_star_mul_self]
  intro a
  refine hinv (1 + star a * a) ?_
  rw [map_add, map_one, map_mul, map_star]
  exact isUnit_one_add_star_mul_self (φ a)

variable [StarModule ℂ A]
variable [NormedRing B] [CompleteSpace B] [StarRing B] [NormedAlgebra ℂ B] [StarModule ℂ B]
variable [IsSymmetricStarAlgebra B]

/-- **Hulanicki's Lemma (1972)**: let `φ : A →⋆ₐ[ℂ] B` be a unital `⋆`-algebra homomorphism from
a unital complex `⋆`-algebra `A` into a symmetric unital complex Banach `⋆`-algebra `B` (with no
injectivity or continuity assumption on `φ`). If `spectralRadius ℂ h ≤ spectralRadius ℂ (φ h)`
for every self-adjoint `h : A`, then `φ` is inverse-closed: `IsUnit (φ a) → IsUnit a` for every
`a : A`. -/
theorem isUnit_of_isUnit_map_of_spectralRadius_le (φ : A →⋆ₐ[ℂ] B)
    (hspec : ∀ h : A, IsSelfAdjoint h → spectralRadius ℂ h ≤ spectralRadius ℂ (φ h))
    {a : A} (ha : IsUnit (φ a)) :
    IsUnit a := by
  obtain ⟨u, hu⟩ := isUnit_star_mul_self_of_isUnit_map_of_spectralRadius_le φ hspec ha
  have ha_star : IsUnit (φ (star a)) := by
    rw [map_star]
    exact ha.star
  obtain ⟨v, hv⟩ := isUnit_star_mul_self_of_isUnit_map_of_spectralRadius_le φ hspec ha_star
  rw [star_star] at hv
  refine isUnit_iff_exists_and_exists.mpr ⟨⟨star a * (↑v⁻¹ : A), ?_⟩, ⟨(↑u⁻¹ : A) * star a, ?_⟩⟩
  · calc a * (star a * (↑v⁻¹ : A)) = (a * star a) * (↑v⁻¹ : A) := (mul_assoc _ _ _).symm
      _ = 1 := hv ▸ v.mul_inv
  · calc ((↑u⁻¹ : A) * star a) * a = (↑u⁻¹ : A) * (star a * a) := mul_assoc _ _ _
      _ = 1 := hu ▸ u.inv_mul

/-- Under the spectral-radius domination hypothesis of Hulanicki's lemma, the domain algebra `A`
inherits symmetry from `B`. -/
theorem isSymmetricStarAlgebra_of_spectralRadius_le (φ : A →⋆ₐ[ℂ] B)
    (hspec : ∀ h : A, IsSelfAdjoint h → spectralRadius ℂ h ≤ spectralRadius ℂ (φ h)) :
    IsSymmetricStarAlgebra A :=
  isSymmetricStarAlgebra_of_isUnit_map φ fun _ ha ↦
    isUnit_of_isUnit_map_of_spectralRadius_le φ hspec ha

/-- Under the spectral-radius domination hypothesis of Hulanicki's lemma, `φ` preserves the full
complex spectrum of every element `a : A`. -/
theorem spectrum_map_eq_of_spectralRadius_le (φ : A →⋆ₐ[ℂ] B)
    (hspec : ∀ h : A, IsSelfAdjoint h → spectralRadius ℂ h ≤ spectralRadius ℂ (φ h)) (a : A) :
    spectrum ℂ (φ a) = spectrum ℂ a :=
  (isUnit_imp_iff_spectrum_eq_of_algHom φ.toAlgHom).mp
    (fun _ ha ↦ isUnit_of_isUnit_map_of_spectralRadius_le φ hspec ha) a

/-- Under the spectral-radius domination hypothesis on self-adjoint elements, `φ` preserves the
spectral radius of every (not necessarily self-adjoint) element `a : A`. -/
theorem spectralRadius_map_eq_of_spectralRadius_le (φ : A →⋆ₐ[ℂ] B)
    (hspec : ∀ h : A, IsSelfAdjoint h → spectralRadius ℂ h ≤ spectralRadius ℂ (φ h)) (a : A) :
    spectralRadius ℂ (φ a) = spectralRadius ℂ a := by
  simp only [spectralRadius_eq_of_unital, spectrum_map_eq_of_spectralRadius_le φ hspec a]

/-- **Hulanicki's Lemma (`TFAE`)**: for any unital `⋆`-algebra homomorphism `φ : A →⋆ₐ[ℂ] B` from
a unital complex `⋆`-algebra `A` into a symmetric unital complex Banach `⋆`-algebra `B`, the
following are equivalent:
1. `φ` is inverse-closed (`∀ a : A, IsUnit (φ a) → IsUnit a`);
2. `φ` preserves spectral radii of self-adjoint elements;
3. `spectralRadius ℂ h ≤ spectralRadius ℂ (φ h)` for all self-adjoint `h : A`. -/
theorem hulanicki_lemma_tfae (φ : A →⋆ₐ[ℂ] B) :
    List.TFAE [
      ∀ a : A, IsUnit (φ a) → IsUnit a,
      ∀ h : A, IsSelfAdjoint h → spectralRadius ℂ h = spectralRadius ℂ (φ h),
      ∀ h : A, IsSelfAdjoint h → spectralRadius ℂ h ≤ spectralRadius ℂ (φ h)] := by
  tfae_have 1 → 2 := fun hinv h _ ↦ by
    have hsp : spectrum ℂ (φ h) = spectrum ℂ h :=
      (isUnit_imp_iff_spectrum_eq_of_algHom φ.toAlgHom).mp hinv h
    rw [spectralRadius_eq_of_unital, spectralRadius_eq_of_unital, hsp]
  tfae_have 2 → 3 := fun heq h hh ↦ le_of_eq (heq h hh)
  tfae_have 3 → 1 := fun hle _ ha ↦ isUnit_of_isUnit_map_of_spectralRadius_le φ hle ha
  tfae_finish

end AlgebraicDomain

section GelfandRadiusFormulation

variable {A B : Type*}
  [NormedRing A] [CompleteSpace A] [StarRing A] [NormedAlgebra ℂ A] [StarModule ℂ A]
  [NormedRing B] [CompleteSpace B] [StarRing B] [NormedAlgebra ℂ B] [StarModule ℂ B]
  [IsSymmetricStarAlgebra B]

/-- Banach-algebra Gelfand-radius form of Hulanicki's lemma: if `φ : A →⋆ₐ[ℂ] B` satisfies
`gelfandRadius h ≤ gelfandRadius (φ h)` for all self-adjoint `h : A`, then `φ` is
inverse-closed. -/
theorem isUnit_of_isUnit_map_of_gelfandRadius_le (φ : A →⋆ₐ[ℂ] B)
    (hg : ∀ h : A, IsSelfAdjoint h → gelfandRadius h ≤ gelfandRadius (φ h))
    {a : A} (ha : IsUnit (φ a)) :
    IsUnit a := by
  refine isUnit_of_isUnit_map_of_spectralRadius_le φ (fun h hh ↦ ?_) ha
  rw [spectrum.spectralRadius_eq_gelfandRadius, spectrum.spectralRadius_eq_gelfandRadius]
  exact ENNReal.ofReal_le_ofReal (hg h hh)

/-- Banach-algebra Gelfand-radius form of Hulanicki's symmetry inheritance: if `φ : A →⋆ₐ[ℂ] B`
satisfies `gelfandRadius h ≤ gelfandRadius (φ h)` for all self-adjoint `h : A`, then `A` is
symmetric. -/
theorem isSymmetricStarAlgebra_of_gelfandRadius_le (φ : A →⋆ₐ[ℂ] B)
    (hg : ∀ h : A, IsSelfAdjoint h → gelfandRadius h ≤ gelfandRadius (φ h)) :
    IsSymmetricStarAlgebra A :=
  isSymmetricStarAlgebra_of_isUnit_map φ fun _ ha ↦
    isUnit_of_isUnit_map_of_gelfandRadius_le φ hg ha

/-- Banach-algebra Gelfand-radius form of Hulanicki's spectral permanence: if `φ : A →⋆ₐ[ℂ] B`
satisfies `gelfandRadius h ≤ gelfandRadius (φ h)` for all self-adjoint `h : A`, then
`spectrum ℂ (φ a) = spectrum ℂ a` for all `a : A`. -/
theorem spectrum_map_eq_of_gelfandRadius_le (φ : A →⋆ₐ[ℂ] B)
    (hg : ∀ h : A, IsSelfAdjoint h → gelfandRadius h ≤ gelfandRadius (φ h)) (a : A) :
    spectrum ℂ (φ a) = spectrum ℂ a :=
  (isUnit_imp_iff_spectrum_eq_of_algHom φ.toAlgHom).mp
    (fun _ ha ↦ isUnit_of_isUnit_map_of_gelfandRadius_le φ hg ha) a

/-- **Hulanicki's Lemma (`TFAE`, Gelfand-radius form)** for unital complex Banach `⋆`-algebras `A`
and `B` with `B` symmetric. -/
theorem hulanicki_lemma_gelfandRadius_tfae (φ : A →⋆ₐ[ℂ] B) :
    List.TFAE [
      ∀ a : A, IsUnit (φ a) → IsUnit a,
      ∀ h : A, IsSelfAdjoint h → gelfandRadius h = gelfandRadius (φ h),
      ∀ h : A, IsSelfAdjoint h → gelfandRadius h ≤ gelfandRadius (φ h)] := by
  tfae_have 1 → 2 := fun hinv h _ ↦ by
    have hsp : spectrum ℂ (φ h) = spectrum ℂ h :=
      (isUnit_imp_iff_spectrum_eq_of_algHom φ.toAlgHom).mp hinv h
    have hrad : spectralRadius ℂ h = spectralRadius ℂ (φ h) := by
      rw [spectralRadius_eq_of_unital, spectralRadius_eq_of_unital, hsp]
    rw [spectrum.spectralRadius_eq_gelfandRadius,
      spectrum.spectralRadius_eq_gelfandRadius] at hrad
    exact (ENNReal.ofReal_eq_ofReal_iff (gelfandRadius_nonneg h)
      (gelfandRadius_nonneg (φ h))).mp hrad
  tfae_have 2 → 3 := fun heq h hh ↦ le_of_eq (heq h hh)
  tfae_have 3 → 1 := fun hle _ ha ↦ isUnit_of_isUnit_map_of_gelfandRadius_le φ hle ha
  tfae_finish

end GelfandRadiusFormulation

end Hulanicki

end StarAlgebra

/-! ### `StarSubalgebra` convenience specialization -/

namespace StarSubalgebra

section Hulanicki

variable {B : Type*} [NormedRing B] [CompleteSpace B] [StarRing B] [NormedAlgebra ℂ B]
  [StarModule ℂ B] [StarAlgebra.IsSymmetricStarAlgebra B] (S : StarSubalgebra ℂ B)

/-- Hulanicki inverse-closedness for a unital `⋆`-subalgebra `S : StarSubalgebra ℂ B` of a
symmetric unital complex Banach `⋆`-algebra `B`. -/
theorem isUnit_coe_iff_of_spectralRadius_le
    (hspec : ∀ h : S, IsSelfAdjoint h → spectralRadius ℂ h ≤ spectralRadius ℂ (h : B)) (a : S) :
    IsUnit (a : B) ↔ IsUnit a :=
  ⟨fun ha ↦ StarAlgebra.isUnit_of_isUnit_map_of_spectralRadius_le S.subtype hspec ha,
    IsUnit.map S.subtype⟩

/-- Hulanicki spectral permanence for a unital `⋆`-subalgebra `S : StarSubalgebra ℂ B` of a
symmetric unital complex Banach `⋆`-algebra `B`. -/
theorem spectrum_coe_eq_of_spectralRadius_le
    (hspec : ∀ h : S, IsSelfAdjoint h → spectralRadius ℂ h ≤ spectralRadius ℂ (h : B)) (a : S) :
    spectrum ℂ (a : B) = spectrum ℂ a :=
  StarAlgebra.spectrum_map_eq_of_spectralRadius_le S.subtype hspec a

/-- Hulanicki symmetry inheritance for a unital `⋆`-subalgebra `S : StarSubalgebra ℂ B` of a
symmetric unital complex Banach `⋆`-algebra `B`. -/
theorem isSymmetricStarAlgebra_of_spectralRadius_le
    (hspec : ∀ h : S, IsSelfAdjoint h → spectralRadius ℂ h ≤ spectralRadius ℂ (h : B)) :
    StarAlgebra.IsSymmetricStarAlgebra S :=
  StarAlgebra.isSymmetricStarAlgebra_of_spectralRadius_le S.subtype hspec

/-- Hulanicki's `TFAE` equivalence specialized to a unital `⋆`-subalgebra `S : StarSubalgebra ℂ B`
of a symmetric unital complex Banach `⋆`-algebra `B`. -/
theorem hulanicki_lemma_tfae :
    List.TFAE [
      ∀ a : S, IsUnit (a : B) → IsUnit a,
      ∀ h : S, IsSelfAdjoint h → spectralRadius ℂ h = spectralRadius ℂ (h : B),
      ∀ h : S, IsSelfAdjoint h → spectralRadius ℂ h ≤ spectralRadius ℂ (h : B)] :=
  StarAlgebra.hulanicki_lemma_tfae S.subtype

end Hulanicki

end StarSubalgebra

/-! ### Positive witness and sharpness counterexamples -/

namespace StarAlgebra

section Witnesses

/-- The unital `ℂ`-`⋆`-subalgebra of `2 × 2` diagonal matrices inside
`Matrix (Fin 2) (Fin 2) ℂ`. -/
def diagMatrixSubalgebra : StarSubalgebra ℂ (Matrix (Fin 2) (Fin 2) ℂ) where
  carrier := {M : Matrix (Fin 2) (Fin 2) ℂ | M 0 1 = 0 ∧ M 1 0 = 0}
  zero_mem' := ⟨rfl, rfl⟩
  add_mem' ha hb := ⟨by simp [ha.1, hb.1], by simp [ha.2, hb.2]⟩
  one_mem' := ⟨by simp, by simp⟩
  mul_mem' ha hb := by
    refine ⟨?_, ?_⟩
    · simp [Matrix.mul_apply, Fin.sum_univ_two, ha.1, hb.1]
    · simp [Matrix.mul_apply, Fin.sum_univ_two, ha.2, hb.2]
  algebraMap_mem' c := by
    rw [Algebra.algebraMap_eq_smul_one]
    exact ⟨by simp, by simp⟩
  star_mem' ha := ⟨by simp [ha.2], by simp [ha.1]⟩

/-- Underlying carrier set of `diagMatrixSubalgebra`. -/
theorem coe_diagMatrixSubalgebra :
    (diagMatrixSubalgebra : Set (Matrix (Fin 2) (Fin 2) ℂ)) =
      {M : Matrix (Fin 2) (Fin 2) ℂ | M 0 1 = 0 ∧ M 1 0 = 0} := by
  rw [diagMatrixSubalgebra]; rfl

/-- Membership characterization for `diagMatrixSubalgebra`. -/
@[simp, grind =]
theorem mem_diagMatrixSubalgebra_iff {M : Matrix (Fin 2) (Fin 2) ℂ} :
    M ∈ diagMatrixSubalgebra ↔ M 0 1 = 0 ∧ M 1 0 = 0 := by
  rw [← SetLike.mem_coe, coe_diagMatrixSubalgebra]; rfl

private lemma mem_spectrum_matrix_of_mem_spectrum_diag (a : diagMatrixSubalgebra) {z : ℂ}
    (hz : z ∈ spectrum ℂ a) :
    z ∈ spectrum ℂ (a : Matrix (Fin 2) (Fin 2) ℂ) := by
  have hdiag_mem :
      Matrix.diagonal (fun i : Fin 2 ↦ (z - (a : Matrix (Fin 2) (Fin 2) ℂ) i i)⁻¹) ∈
        diagMatrixSubalgebra := by
    rw [mem_diagMatrixSubalgebra_iff]
    exact ⟨Matrix.diagonal_apply_ne _ (by decide), Matrix.diagonal_apply_ne _ (by decide)⟩
  have hza_diag :
      algebraMap ℂ (Matrix (Fin 2) (Fin 2) ℂ) z - (a : Matrix (Fin 2) (Fin 2) ℂ) =
        Matrix.diagonal (fun i : Fin 2 ↦ z - (a : Matrix (Fin 2) (Fin 2) ℂ) i i) := by
    have ha_off := (mem_diagMatrixSubalgebra_iff).mp a.property
    rw [Algebra.algebraMap_eq_smul_one]
    ext i j
    fin_cases i <;> fin_cases j <;> simp [ha_off.1, ha_off.2]
  have hroot :
      z = (a : Matrix (Fin 2) (Fin 2) ℂ) 0 0 ∨ z = (a : Matrix (Fin 2) (Fin 2) ℂ) 1 1 := by
    by_contra hne
    push Not at hne
    have hz0 : z - (a : Matrix (Fin 2) (Fin 2) ℂ) 0 0 ≠ 0 := sub_ne_zero.mpr hne.1
    have hz1 : z - (a : Matrix (Fin 2) (Fin 2) ℂ) 1 1 ≠ 0 := sub_ne_zero.mpr hne.2
    let invMat : diagMatrixSubalgebra :=
      ⟨Matrix.diagonal (fun i : Fin 2 ↦ (z - (a : Matrix (Fin 2) (Fin 2) ℂ) i i)⁻¹), hdiag_mem⟩
    have hmul_eq :
        (algebraMap ℂ (Matrix (Fin 2) (Fin 2) ℂ) z - (a : Matrix (Fin 2) (Fin 2) ℂ)) *
          (invMat : Matrix (Fin 2) (Fin 2) ℂ) = 1 := by
      rw [hza_diag]
      ext i j
      fin_cases i <;> fin_cases j <;> simp [invMat, hz0, hz1]
    have hmul_eq' :
        (invMat : Matrix (Fin 2) (Fin 2) ℂ) *
          (algebraMap ℂ (Matrix (Fin 2) (Fin 2) ℂ) z - (a : Matrix (Fin 2) (Fin 2) ℂ)) = 1 := by
      rw [hza_diag]
      ext i j
      fin_cases i <;> fin_cases j <;> simp [invMat, hz0, hz1]
    have hu : IsUnit (algebraMap ℂ diagMatrixSubalgebra z - a) :=
      ⟨⟨algebraMap ℂ diagMatrixSubalgebra z - a, invMat,
        Subtype.ext hmul_eq, Subtype.ext hmul_eq'⟩, rfl⟩
    exact hz hu
  intro hunit
  obtain ⟨U, hU⟩ := hunit
  have hU1 :
      (algebraMap ℂ (Matrix (Fin 2) (Fin 2) ℂ) z - (a : Matrix (Fin 2) (Fin 2) ℂ)) *
        (↑U⁻¹ : Matrix (Fin 2) (Fin 2) ℂ) = 1 :=
    hU ▸ U.mul_inv
  rw [hza_diag] at hU1
  rcases hroot with h0 | h1
  · have h00 := congrArg (fun M : Matrix (Fin 2) (Fin 2) ℂ ↦ M 0 0) hU1
    simp [Matrix.diagonal_mul, h0] at h00
  · have h11 := congrArg (fun M : Matrix (Fin 2) (Fin 2) ℂ ↦ M 1 1) hU1
    simp [Matrix.diagonal_mul, h1] at h11

/-- Direct spectral-radius domination for self-adjoint elements of `diagMatrixSubalgebra` embedded
into `Matrix (Fin 2) (Fin 2) ℂ`. -/
theorem diagMatrixSubalgebra_spectralRadius_le (h : diagMatrixSubalgebra) (_ : IsSelfAdjoint h) :
    spectralRadius ℂ h ≤ spectralRadius ℂ (h : Matrix (Fin 2) (Fin 2) ℂ) := by
  simp only [spectralRadius_eq_of_unital]
  exact biSup_mono fun _ hz ↦ mem_spectrum_matrix_of_mem_spectrum_diag h hz

open scoped Matrix.Norms.L2Operator in
/-- **Positive witness (inverse-closedness)**: `diagMatrixSubalgebra` is inverse-closed inside
`Matrix (Fin 2) (Fin 2) ℂ`, deduced from Hulanicki's lemma. -/
theorem diagMatrixSubalgebra_isUnit_coe_iff (a : diagMatrixSubalgebra) :
    IsUnit (a : Matrix (Fin 2) (Fin 2) ℂ) ↔ IsUnit a :=
  diagMatrixSubalgebra.isUnit_coe_iff_of_spectralRadius_le
    diagMatrixSubalgebra_spectralRadius_le a

open scoped Matrix.Norms.L2Operator in
/-- **Positive witness (spectral permanence)**: every diagonal `2 × 2` matrix has the same complex
spectrum in `diagMatrixSubalgebra` as in `Matrix (Fin 2) (Fin 2) ℂ`. -/
theorem diagMatrixSubalgebra_spectrum_coe (a : diagMatrixSubalgebra) :
    spectrum ℂ (a : Matrix (Fin 2) (Fin 2) ℂ) = spectrum ℂ a :=
  diagMatrixSubalgebra.spectrum_coe_eq_of_spectralRadius_le
    diagMatrixSubalgebra_spectralRadius_le a

open scoped Matrix.Norms.L2Operator in
/-- **Positive witness (inherited symmetry)**: `diagMatrixSubalgebra` is a symmetric unital
complex `⋆`-algebra, deduced from Hulanicki's lemma. -/
theorem diagMatrixSubalgebra_isSymmetricStarAlgebra :
    IsSymmetricStarAlgebra diagMatrixSubalgebra :=
  diagMatrixSubalgebra.isSymmetricStarAlgebra_of_spectralRadius_le
    diagMatrixSubalgebra_spectralRadius_le

open scoped Matrix.Norms.L2Operator in
/-- **Positive witness (`TFAE` realization)**: `diagMatrixSubalgebra.subtype` satisfies all three
equivalent Hulanicki conditions inside the symmetric Banach `⋆`-algebra
`Matrix (Fin 2) (Fin 2) ℂ`. -/
theorem diagMatrixSubalgebra_hulanicki_tfae_holds :
    (∀ a : diagMatrixSubalgebra, IsUnit (a : Matrix (Fin 2) (Fin 2) ℂ) → IsUnit a) ∧
    (∀ h : diagMatrixSubalgebra, IsSelfAdjoint h →
      spectralRadius ℂ h = spectralRadius ℂ (h : Matrix (Fin 2) (Fin 2) ℂ)) ∧
    (∀ h : diagMatrixSubalgebra, IsSelfAdjoint h →
      spectralRadius ℂ h ≤ spectralRadius ℂ (h : Matrix (Fin 2) (Fin 2) ℂ)) := by
  have htfae := diagMatrixSubalgebra.hulanicki_lemma_tfae
  have h3 := diagMatrixSubalgebra_spectralRadius_le
  exact ⟨htfae.out 3 1 |>.mp h3, htfae.out 3 2 |>.mp h3, h3⟩

/-- **Sharpness counterexample (symmetry of `B` is essential)**: `StarAlgHom.id ℂ SwapComplexProd`
is inverse-closed and preserves spectral radii identically on self-adjoint elements (indeed on all
elements), yet `SwapComplexProd` fails to be symmetric
(`¬ IsSymmetricStarAlgebra SwapComplexProd`). -/
theorem swapComplexProd_id_spectralRadius_and_not_isSymmetric :
    (∀ a : SwapComplexProd, IsUnit (StarAlgHom.id ℂ SwapComplexProd a) → IsUnit a) ∧
    (∀ h : SwapComplexProd, IsSelfAdjoint h →
      spectralRadius ℂ h = spectralRadius ℂ (StarAlgHom.id ℂ SwapComplexProd h)) ∧
    (∀ h : SwapComplexProd, IsSelfAdjoint h →
      spectralRadius ℂ h ≤ spectralRadius ℂ (StarAlgHom.id ℂ SwapComplexProd h)) ∧
    ¬ IsSymmetricStarAlgebra SwapComplexProd :=
  ⟨fun _ h ↦ h, fun _ _ ↦ rfl, fun _ _ ↦ le_rfl, SwapComplexProd.not_isSymmetricStarAlgebra⟩

/-- **Sharpness counterexample (spectral-radius domination is essential)**: the coordinate
projection `StarAlgHom.fst ℂ ℂ ℂ : ℂ × ℂ →⋆ₐ[ℂ] ℂ` maps between commutative `C⋆`-algebras
(hence symmetric Banach `⋆`-algebras), yet fails both inverse-closedness and self-adjoint
spectral-radius domination. -/
theorem fstProd_not_isUnit_imp_and_not_spectralRadius_le :
    ¬ (∀ a : ℂ × ℂ, IsUnit (StarAlgHom.fst ℂ ℂ ℂ a) → IsUnit a) ∧
    ¬ (∀ h : ℂ × ℂ, IsSelfAdjoint h →
      spectralRadius ℂ h ≤ spectralRadius ℂ (StarAlgHom.fst ℂ ℂ ℂ h)) := by
  refine ⟨fun hinv ↦ ?_, fun hspec ↦ ?_⟩
  · have hu : IsUnit ((1 : ℂ), (0 : ℂ)) := hinv (1, 0) (by simp)
    obtain ⟨u, hu_eq⟩ := hu
    have hmul : (((u : ℂ × ℂ) * (↑u⁻¹ : ℂ × ℂ)).2) = 1 :=
      congrArg Prod.snd u.mul_inv
    rw [hu_eq] at hmul
    simp at hmul
  · have hsa : IsSelfAdjoint ((0 : ℂ), (1 : ℂ)) := by
      rw [IsSelfAdjoint, Prod.star_def]; simp
    have hle := hspec (0, 1) hsa
    have hrad0 : spectralRadius ℂ (StarAlgHom.fst ℂ ℂ ℂ (0, 1)) = 0 := by simp
    have hrad1 : spectralRadius ℂ ((0 : ℂ), (1 : ℂ)) = 1 := by
      have h1mem : (1 : ℂ) ∈ spectrum ℂ ((0 : ℂ), (1 : ℂ)) := by
        rw [Prod.spectrum_eq]; simp
      have hge : 1 ≤ spectralRadius ℂ ((0 : ℂ), (1 : ℂ)) := by
        rw [spectralRadius_eq_of_unital]
        exact le_iSup₂_of_le (1 : ℂ) h1mem (by simp)
      have hle1 : spectralRadius ℂ ((0 : ℂ), (1 : ℂ)) ≤ 1 := by
        rw [spectralRadius_eq_of_unital]
        refine iSup₂_le fun z hz ↦ ?_
        rw [Prod.spectrum_eq, spectrum.zero_eq, spectrum.one_eq, Set.mem_union,
          Set.mem_singleton_iff, Set.mem_singleton_iff] at hz
        rcases hz with rfl | rfl <;> simp
      exact le_antisymm hle1 hge
    rw [hrad0, hrad1] at hle
    exact absurd hle (by simp)

end Witnesses

end StarAlgebra
