/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The PaperLib contributors
-/
module

public import PaperLib.Analysis.BanachAlgebra.KowalskiSlodkowski.Basic

import PaperLib.Analysis.BanachAlgebra.KowalskiSlodkowski

/-!
# The Kowalski–Słodkowski Theorem in Complex Banach Algebras

This module packages the Kowalski–Słodkowski theorem (S. Kowalski and Z. Słodkowski,
*A characterization of multiplicative linear functionals in Banach algebras*, Studia Math. 67
(1980), 215–223) on the `NormedAlgebra.IsAdditiveSpectral` carrier under standard Lean axioms,
delegating the analytic proof to `PaperLib.Analysis.BanachAlgebra.KowalskiSlodkowski`:

* `NormedAlgebra.IsAdditiveSpectral.toAlgHom` bundles an additive-spectral functional `F : A → ℂ`
  on a unital complex Banach algebra (without assuming `‖(1 : A)‖ = 1`) as a unital `ℂ`-algebra
  homomorphism `A →ₐ[ℂ] ℂ`.
* `NormedAlgebra.kowalski_slodkowski` gives the componentwise additivity, `ℂ`-homogeneity, and
  multiplicativity statement from `F 0 = 0` and `¬ IsUnit (algebraMap ℂ A (F x - F y) - (x - y))`.

## Main declarations

* `NormedAlgebra.IsAdditiveSpectral.toAlgHom`,
  `NormedAlgebra.IsAdditiveSpectral.toAlgHom_apply`,
  `NormedAlgebra.kowalski_slodkowski`.

## References

* Jaikishan, Sneh Lata, Dinesh Singh, *A several variables Kowalski-Słodkowski theorem for
  topological spaces*, arXiv:2410.04131 (2025) (source licensed under CC BY 4.0).
-/

public section

namespace NormedAlgebra

variable {A : Type*} [NormedRing A] [NormedAlgebra ℂ A] [CompleteSpace A]

private lemma isAdditiveSpectral_algHom_props {F : A → ℂ} (hF : IsAdditiveSpectral F) :
    (∀ x y : A, F (x + y) = F x + F y) ∧ (∀ x y : A, F (x * y) = F x * F y) :=
  let h := NormedSpace.map_one_and_linear_and_mul_of_sub_mem_spectrum
    hF.map_zero hF.sub_mem_spectrum
  ⟨h.2.1, h.2.2.2⟩

/-- **Kowalski–Słodkowski theorem (bundled character)**: every additive-spectral function
`F : A → ℂ` on a unital complex Banach algebra is a unital `ℂ`-algebra homomorphism `A →ₐ[ℂ] ℂ`. -/
def IsAdditiveSpectral.toAlgHom {F : A → ℂ} (hF : IsAdditiveSpectral F) :
    A →ₐ[ℂ] ℂ where
  toFun := F
  map_one' := hF.map_one
  map_mul' := (isAdditiveSpectral_algHom_props hF).2
  map_zero' := hF.map_zero
  map_add' := (isAdditiveSpectral_algHom_props hF).1
  commutes' := hF.map_algebraMap

@[simp, grind =]
theorem IsAdditiveSpectral.toAlgHom_apply {F : A → ℂ} (hF : IsAdditiveSpectral F) (a : A) :
    hF.toAlgHom a = F a := by
  rfl

/-- **Kowalski–Słodkowski theorem**: on any unital complex Banach algebra `A`, a function
`F : A → ℂ` satisfying `F 0 = 0` and `¬ IsUnit (algebraMap ℂ A (F x - F y) - (x - y))` for all
`x, y : A` is additive, `ℂ`-homogeneous, and multiplicative. -/
theorem kowalski_slodkowski {F : A → ℂ} (h0 : F 0 = 0)
    (hspec : ∀ x y : A, ¬ IsUnit (algebraMap ℂ A (F x - F y) - (x - y))) :
    (∀ x y : A, F (x + y) = F x + F y) ∧
      (∀ (c : ℂ) (x : A), F (c • x) = c * F x) ∧
      (∀ x y : A, F (x * y) = F x * F y) := by
  have hF : IsAdditiveSpectral F := ⟨h0, fun x y ↦ spectrum.mem_iff.mpr (hspec x y)⟩
  exact ⟨fun x y ↦ by
      simpa only [IsAdditiveSpectral.toAlgHom_apply] using map_add hF.toAlgHom x y,
    fun c x ↦ by
      simpa only [IsAdditiveSpectral.toAlgHom_apply, smul_eq_mul] using map_smul hF.toAlgHom c x,
    fun x y ↦ by
      simpa only [IsAdditiveSpectral.toAlgHom_apply] using map_mul hF.toAlgHom x y⟩

end NormedAlgebra
