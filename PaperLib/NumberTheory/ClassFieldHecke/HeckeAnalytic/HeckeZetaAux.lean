/-
Copyright (c) 2026 The PaperLib Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import PaperLib.NumberTheory.ClassFieldHecke.HeckeContinuation

import TauCeti.NumberTheory.LSeries.RiemannZeta.Basic
import Mathlib.NumberTheory.LSeries.RiemannZeta
import TauCeti.NumberTheory.NumberField.DedekindZeta

/-!
# Auxiliary Properties of `dedekindZetaC` (under standard Lean axioms)

Small (under standard Lean axioms) helper theorems on `dedekindZetaC` shared between
`HeckeZeroExplicit` and the
analytic proof modules under `HeckeAnalytic`:
- `TauCeti.LFunctions.dedekindZetaC_rat_ne_zero_of_Ioo`: `dedekindZetaC ℚ` has no real zeros in
  `(0, 1)`.
- `TauCeti.LFunctions.dedekindZetaC_eq_of_ringEquiv`: ring-isomorphism invariance of
  `dedekindZetaC`.
-/

public noncomputable section

open Complex IsDedekindDomain _root_.NumberField Set
open scoped NumberField

namespace TauCeti.LFunctions

/-- **Base-case (under standard Lean axioms) witness over `ℚ`**: `dedekindZetaC ℚ` has no real zeros
in `(0, 1)`. -/
theorem dedekindZetaC_rat_ne_zero_of_Ioo {β : ℝ} (hβ₀ : 0 < β) (hβ₁ : β < 1) :
    dedekindZetaC ℚ (β : ℂ) ≠ 0 := by
  open scoped ComplexOrder in
  rw [dedekindZetaC_rat_eq_riemannZeta (fun h ↦ hβ₁.ne (Complex.ofReal_inj.mp (by simpa using h)))]
  exact ne_of_lt (TauCeti.riemannZeta_lt_zero hβ₀ hβ₁)

private lemma absNorm_map_ringEquiv {R₁ R₂ : Type*} [CommRing R₁] [IsDedekindDomain R₁]
    [Infinite R₁] [CommRing R₂] [IsDedekindDomain R₂] [Infinite R₂] (f : R₁ ≃+* R₂) (I : Ideal R₁) :
    Ideal.absNorm (Ideal.map (f : R₁ →+* R₂) I) = Ideal.absNorm I := by
  rw [Ideal.absNorm_apply, Ideal.absNorm_apply, Submodule.cardQuot_apply, Submodule.cardQuot_apply]
  exact Nat.card_congr (Ideal.quotientEquiv I _ f rfl).symm.toEquiv

/-- **Ring-isomorphism invariance of `dedekindZetaC` (under standard Lean axioms)**. -/
theorem dedekindZetaC_eq_of_ringEquiv {K₁ K₂ : Type*} [Field K₁] [NumberField K₁]
    [Field K₂] [NumberField K₂] (e : K₁ ≃+* K₂) : dedekindZetaC K₁ = dedekindZetaC K₂ := by
  have hdir : NumberField.dedekindZeta K₁ = NumberField.dedekindZeta K₂ := by
    let eO : 𝓞 K₁ ≃+* 𝓞 K₂ := NumberField.RingOfIntegers.mapRingEquiv e
    let mapNZ (I : nonZeroDivisors (Ideal (𝓞 K₁))) : nonZeroDivisors (Ideal (𝓞 K₂)) :=
      ⟨Ideal.map (eO : 𝓞 K₁ →+* 𝓞 K₂) I.val, by
        rw [← Ideal.absNorm_ne_zero_iff_mem_nonZeroDivisors, absNorm_map_ringEquiv,
          Ideal.absNorm_ne_zero_iff_mem_nonZeroDivisors]; exact I.property⟩
    let invNZ (J : nonZeroDivisors (Ideal (𝓞 K₂))) : nonZeroDivisors (Ideal (𝓞 K₁)) :=
      ⟨Ideal.map (eO.symm : 𝓞 K₂ →+* 𝓞 K₁) J.val, by
        rw [← Ideal.absNorm_ne_zero_iff_mem_nonZeroDivisors, absNorm_map_ringEquiv,
          Ideal.absNorm_ne_zero_iff_mem_nonZeroDivisors]; exact J.property⟩
    let eNZ : nonZeroDivisors (Ideal (𝓞 K₁)) ≃ nonZeroDivisors (Ideal (𝓞 K₂)) :=
      { toFun := mapNZ, invFun := invNZ
        left_inv := fun ⟨I, _⟩ ↦ Subtype.ext (by
          dsimp only [mapNZ, invNZ]; rw [Ideal.map_map, show (eO.symm : 𝓞 K₂ →+* 𝓞 K₁).comp
            (eO : 𝓞 K₁ →+* 𝓞 K₂) = RingHom.id _ by ext; simp, Ideal.map_id])
        right_inv := fun ⟨J, _⟩ ↦ Subtype.ext (by
          dsimp only [mapNZ, invNZ]; rw [Ideal.map_map, show (eO : 𝓞 K₁ →+* 𝓞 K₂).comp
            (eO.symm : 𝓞 K₂ →+* 𝓞 K₁) = RingHom.id _ by ext; simp, Ideal.map_id]) }
    ext s
    rw [TauCeti.dedekindZeta_eq_LSeries_normCoeff_one,
      TauCeti.dedekindZeta_eq_LSeries_normCoeff_one]
    refine LSeries_congr (fun {n} _ ↦ ?_) s
    rw [TauCeti.normCoeff_apply, TauCeti.normCoeff_apply]
    refine finsum_eq_of_bijective eNZ eNZ.bijective fun I ↦ ?_
    have hnorm : Ideal.absNorm ((eNZ I : Ideal (𝓞 K₂))) = Ideal.absNorm (I : Ideal (𝓞 K₁)) :=
      absNorm_map_ringEquiv eO I.val
    by_cases hI : Ideal.absNorm (I : Ideal (𝓞 K₁)) = n
    · simp [hnorm, hI]
    · simp [hnorm, hI]
  rw [dedekindZetaC_def, dedekindZetaC_def, hdir]

end TauCeti.LFunctions
