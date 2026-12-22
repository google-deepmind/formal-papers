module

public import PaperLib.NumberTheory.ClassFieldHecke.DirichletHeckeBridge
public import PaperLib.NumberTheory.ClassFieldHecke.HeckeZeroExplicit
public import PaperLib.NumberTheory.RiemannHypothesis.Dedekind
public import TauCeti.NumberTheory.ClassFieldTheory.ClassFields.KroneckerWeber

import TauCeti.NumberTheory.DirichletCharacter.LFunction.ChangeLevel

/-!
# Cyclotomic Takagi–Artin Factorization and Dedekind RH Implies GRH

This module bridges Dirichlet characters modulo `q ≥ 1` with abelian Artin characters of
cyclotomic fields `ℚ(ζ_q) / ℚ` under standard Lean axioms, and deduces the Generalized Riemann
Hypothesis
for all Dirichlet `L`-functions from the Dedekind Riemann Hypothesis for all number fields.

## Main declarations

- `DirichletCharacter.toCyclotomicGaloisChar`,
  `DirichletCharacter.artinRayClassCharacter_toCyclotomicGaloisChar`,
  `DirichletCharacter.primitiveArtinCharacter_toCyclotomicGaloisChar`: pulling a Dirichlet
  character `χ : DirichletCharacter ℂ q` back along `IsCyclotomicExtension.Rat.galEquivZMod q F`
  produces a Galois character `Gal(F/ℚ) →* ℂˣ` whose `primitiveArtinCharacter ℚ F` equals
  `χ.toPrimitiveRayClassRat` (and `χ.primitiveCharacter.toPrimitiveRayClassRat`).
- `DirichletCharacter.heckeLFunctionC_primitiveArtinCharacter_toCyclotomicGaloisChar`,
  `DirichletCharacter.heckeLFunctionC_primitiveArtinCharacter_toCyclotomicGaloisChar_of_ne_one`,
  `DirichletCharacter.dedekindZetaC_eq_LFunction_mul_prod`,
  `DirichletCharacter.exists_analyticOnNhd_dedekindZetaC_eq_LFunction_mul`,
  `DirichletCharacter.dedekindZetaC_eq_zero_of_LFunction_eq_zero`: exact identification of the
  Hecke `L`-function of the cyclotomic Artin character with `χ.LFunction` (for primitive `χ`) or
  `χ.primitiveCharacter.LFunction` (for `χ ≠ 1`), analytic divisibility of `χ.LFunction` into
  `dedekindZetaC F` on `ℂ \ {1}`, and critical-strip zero transfer to `dedekindZetaC F`.
- `NumberField.RiemannHypothesis.rat_of_isAbelianGalois`,
  `NumberField.RiemannHypothesis.dirichletCharacter_riemannHypothesis_of_isCyclotomicExtension`,
  `NumberField.RiemannHypothesis.dirichletCharacter_riemannHypothesis`,
  `DedekindRiemannHypothesis.generalizedRiemannHypothesis`: `NumberField.RiemannHypothesis ℚ`
  follows from `NumberField.RiemannHypothesis L` for any finite abelian extension `L / ℚ`,
  `NumberField.RiemannHypothesis (CyclotomicField q ℚ)` implies `χ.RiemannHypothesis` for every
  `χ : DirichletCharacter ℂ q`, and `DedekindRiemannHypothesis` implies
  `GeneralizedRiemannHypothesis`.
- `NumberField.RiemannHypothesis.rat_iff_cyclotomicField_one`,
  `NumberField.RiemannHypothesis.rat_iff_cyclotomicField_two`,
  `NumberField.RiemannHypothesis.forall_dirichletCharacter_one`,
  `NumberField.RiemannHypothesis.forall_dirichletCharacter_two`,
  `DirichletCharacter.exists_primitive_cyclotomicFour_LFunction_one_ne_zero`: proved in Lean with
  standard axioms, base-case
  verifications at `q = 1, 2` and `s = 1` boundary-sharpness witness on `CyclotomicField 4 ℚ`.

## References

* Péter P. Varjú, Max Wenqiang Xu, *A random polynomial with multiplicative coefficients is
  almost surely irreducible*, arXiv:2511.04240 (2025) (source licensed under CC BY 4.0).
-/

public section

open Complex IsDedekindDomain NumberField TauCeti TauCeti.ClassFieldTheory
open TauCeti.GlobalNumberFields TauCeti.LFunctions
open scoped NumberField

/-! ### 1. Cyclotomic Galois–Dirichlet Character Bridge and Analytic Divisibility -/

namespace DirichletCharacter

section CyclotomicBridge

/-- The complex Galois character of a cyclotomic extension `F / ℚ` of level `q` obtained by
pulling back a Dirichlet character `χ : DirichletCharacter ℂ q` along
`IsCyclotomicExtension.Rat.galEquivZMod q F`. -/
@[expose]
noncomputable def toCyclotomicGaloisChar {q : ℕ} [NeZero q]
    (F : Type*) [Field F] [NumberField F] [IsCyclotomicExtension {q} ℚ F]
    (χ : DirichletCharacter ℂ q) : Gal(F/ℚ) →* ℂˣ :=
  χ.toUnitHom.comp (IsCyclotomicExtension.Rat.galEquivZMod q F).toMonoidHom

/-- Definitional expansion of `DirichletCharacter.toCyclotomicGaloisChar`. -/
theorem toCyclotomicGaloisChar_def {q : ℕ} [NeZero q]
    (F : Type*) [Field F] [NumberField F] [IsCyclotomicExtension {q} ℚ F]
    (χ : DirichletCharacter ℂ q) :
    χ.toCyclotomicGaloisChar F =
      χ.toUnitHom.comp (IsCyclotomicExtension.Rat.galEquivZMod q F).toMonoidHom :=
  rfl

@[simp]
theorem toCyclotomicGaloisChar_apply {q : ℕ} [NeZero q]
    (F : Type*) [Field F] [NumberField F] [IsCyclotomicExtension {q} ℚ F]
    (χ : DirichletCharacter ℂ q) (σ : Gal(F/ℚ)) :
    χ.toCyclotomicGaloisChar F σ =
      χ.toUnitHom (IsCyclotomicExtension.Rat.galEquivZMod q F σ) :=
  rfl

@[simp]
theorem toCyclotomicGaloisChar_one {q : ℕ} [NeZero q]
    (F : Type*) [Field F] [NumberField F] [IsCyclotomicExtension {q} ℚ F] :
    (1 : DirichletCharacter ℂ q).toCyclotomicGaloisChar F = 1 := by
  ext σ; simp

@[simp]
theorem toCyclotomicGaloisChar_mul {q : ℕ} [NeZero q]
    (F : Type*) [Field F] [NumberField F] [IsCyclotomicExtension {q} ℚ F]
    (χ₁ χ₂ : DirichletCharacter ℂ q) :
    (χ₁ * χ₂).toCyclotomicGaloisChar F =
      χ₁.toCyclotomicGaloisChar F * χ₂.toCyclotomicGaloisChar F := by
  ext σ; simp

@[simp]
theorem toCyclotomicGaloisChar_inv {q : ℕ} [NeZero q]
    (F : Type*) [Field F] [NumberField F] [IsCyclotomicExtension {q} ℚ F]
    (χ : DirichletCharacter ℂ q) :
    χ⁻¹.toCyclotomicGaloisChar F = (χ.toCyclotomicGaloisChar F)⁻¹ :=
  eq_inv_of_mul_eq_one_right
    (by rw [← toCyclotomicGaloisChar_mul (q := q) F χ χ⁻¹, mul_inv_cancel,
      toCyclotomicGaloisChar_one])

/-- Pulling back a Dirichlet character to `Gal(F/ℚ)` along `galEquivZMod q F` is injective. -/
theorem toCyclotomicGaloisChar_injective {q : ℕ} [NeZero q]
    (F : Type*) [Field F] [NumberField F] [IsCyclotomicExtension {q} ℚ F] :
    Function.Injective (toCyclotomicGaloisChar (q := q) F) := by
  intro χ₁ χ₂ h
  refine MulChar.ext fun u ↦ ?_
  obtain ⟨σ, rfl⟩ := (IsCyclotomicExtension.Rat.galEquivZMod q F).surjective u
  have hσ := congrArg Units.val (DFunLike.congr_fun h σ)
  simpa using hσ

@[simp]
theorem toCyclotomicGaloisChar_eq_one_iff {q : ℕ} [NeZero q]
    (F : Type*) [Field F] [NumberField F] [IsCyclotomicExtension {q} ℚ F]
    (χ : DirichletCharacter ℂ q) :
    χ.toCyclotomicGaloisChar F = 1 ↔ χ = 1 :=
  (toCyclotomicGaloisChar_injective F).eq_iff' (toCyclotomicGaloisChar_one F)

/-- Passing to the primitive character of `χ` preserves `toPrimitiveRayClassRat`. -/
@[simp]
theorem toPrimitiveRayClassRat_primitiveCharacter {q : ℕ} [NeZero q]
    (χ : DirichletCharacter ℂ q) :
    @toPrimitiveRayClassRat χ.conductor ⟨χ.conductor_ne_zero⟩ χ.primitiveCharacter =
      χ.toPrimitiveRayClassRat := by
  have hcond : χ.conductor ≠ 0 := χ.conductor_ne_zero
  let _ : NeZero χ.conductor := ⟨hcond⟩
  have hmod : ratModulus χ.conductor hcond ∣ ratModulus q (NeZero.ne q) :=
    ratModulus_dvd_ratModulus_iff.mpr χ.conductor_dvd_level
  have hdir : ((ratDirichletEquiv χ.conductor hcond).symm χ.primitiveCharacter).induced hmod =
      (ratDirichletEquiv q (NeZero.ne q)).symm χ := by
    apply (ratDirichletEquiv q (NeZero.ne q)).injective
    rw [ratDirichletEquiv_induced, MulEquiv.apply_symm_apply, MulEquiv.apply_symm_apply,
      χ.changeLevel_primitiveCharacter]
  rw [toPrimitiveRayClassRat_def, toPrimitiveRayClassRat_def, ← hdir,
    PrimitiveRayClassCharacter.of_induced]

/-- Under cyclotomic Artin reciprocity at modulus `(q)·∞`, the ray-class pullback of
`χ.toCyclotomicGaloisChar F` equals the ray-class character attached to `χ`. -/
theorem artinRayClassCharacter_toCyclotomicGaloisChar {q : ℕ} [NeZero q]
    (F : Type) [Field F] [NumberField F] [IsCyclotomicExtension {q} ℚ F]
    [IsAbelianGalois ℚ F] (χ : DirichletCharacter ℂ q) :
    artinRayClassCharacter (isAdmissibleModulus_ratModulus q F)
        (χ.toCyclotomicGaloisChar F) =
      (ratDirichletEquiv q (NeZero.ne q)).symm χ := by
  refine MonoidHom.ext fun c ↦ ?_
  rw [artinRayClassCharacter_apply, rayClassArtinMap_ratModulus, toCyclotomicGaloisChar_apply,
    ratModulusEquivGal_apply, MulEquiv.apply_symm_apply, ratDirichletEquiv_symm_apply]

/-- The primitive Artin character of `χ.toCyclotomicGaloisChar F` equals
`χ.toPrimitiveRayClassRat`. -/
theorem primitiveArtinCharacter_toCyclotomicGaloisChar {q : ℕ} [NeZero q]
    (F : Type) [Field F] [NumberField F] [IsCyclotomicExtension {q} ℚ F]
    [IsAbelianGalois ℚ F] (χ : DirichletCharacter ℂ q) :
    primitiveArtinCharacter ℚ F (χ.toCyclotomicGaloisChar F) = χ.toPrimitiveRayClassRat := by
  rw [← of_artinRayClassCharacter (isAdmissibleModulus_ratModulus q F),
    artinRayClassCharacter_toCyclotomicGaloisChar, toPrimitiveRayClassRat_def]

/-- For a primitive Dirichlet character `χ` of modulus `q ≥ 2`, the Hecke `L`-function of
`primitiveArtinCharacter ℚ F (χ.toCyclotomicGaloisChar F)` equals `χ.LFunction` everywhere on
`ℂ`. -/
theorem heckeLFunctionC_primitiveArtinCharacter_toCyclotomicGaloisChar {q : ℕ} [NeZero q]
    (F : Type) [Field F] [NumberField F] [IsCyclotomicExtension {q} ℚ F]
    [IsAbelianGalois ℚ F] {χ : DirichletCharacter ℂ q} (hq : 2 ≤ q) (hprim : χ.IsPrimitive)
    (s : ℂ) :
    heckeLFunctionC (primitiveArtinCharacter ℚ F (χ.toCyclotomicGaloisChar F)).character s =
      χ.LFunction s := by
  rw [primitiveArtinCharacter_toCyclotomicGaloisChar]
  exact heckeLFunctionC_toPrimitiveRayClassRat hq hprim s

/-- For any nonprincipal Dirichlet character `χ ≠ 1` of modulus `q ≥ 1`, the Hecke `L`-function of
`primitiveArtinCharacter ℚ F (χ.toCyclotomicGaloisChar F)` equals `χ.primitiveCharacter.LFunction`
everywhere on `ℂ`. -/
theorem heckeLFunctionC_primitiveArtinCharacter_toCyclotomicGaloisChar_of_ne_one {q : ℕ}
    [NeZero q] (F : Type) [Field F] [NumberField F] [IsCyclotomicExtension {q} ℚ F]
    [IsAbelianGalois ℚ F] {χ : DirichletCharacter ℂ q} (hχ : χ ≠ 1) (s : ℂ) :
    heckeLFunctionC (primitiveArtinCharacter ℚ F (χ.toCyclotomicGaloisChar F)).character s =
      @LFunction _ ⟨χ.conductor_ne_zero⟩ χ.primitiveCharacter s := by
  have hcond : χ.conductor ≠ 0 := χ.conductor_ne_zero
  have hcond_ne1 : χ.conductor ≠ 1 := fun h1 ↦ hχ (eq_one_iff_conductor_eq_one.mpr h1)
  have h2 : 2 ≤ χ.conductor := by omega
  let _ : NeZero χ.conductor := ⟨hcond⟩
  rw [primitiveArtinCharacter_toCyclotomicGaloisChar, ← toPrimitiveRayClassRat_primitiveCharacter]
  exact heckeLFunctionC_toPrimitiveRayClassRat h2 χ.primitiveCharacter_isPrimitive s

/-- **Takagi–Artin cyclotomic product factorization for primitive Dirichlet characters**: for
`q ≥ 2`, `χ` primitive modulo `q`, and `s ≠ 1`, `χ.LFunction s` appears as an explicit factor of
`dedekindZetaC F s`. -/
theorem dedekindZetaC_eq_LFunction_mul_prod {q : ℕ} [NeZero q]
    (F : Type) [Field F] [NumberField F] [IsCyclotomicExtension {q} ℚ F]
    [IsAbelianGalois ℚ F] [DecidableEq (Gal(F/ℚ) →* ℂˣ)]
    {χ : DirichletCharacter ℂ q} (hq : 2 ≤ q) (hprim : χ.IsPrimitive)
    {s : ℂ} (hs : s ≠ 1) :
    dedekindZetaC F s =
      χ.LFunction s *
        ∏ η ∈ Finset.univ.erase (χ.toCyclotomicGaloisChar F),
          heckeLFunctionC (primitiveArtinCharacter ℚ F η).character s := by
  have hTA := heckeContinuation_and_zeroExplicit_corollaries.{0, 0}.2.2.2.2.1 ℚ F hs
  rw [hTA, ← Finset.mul_prod_erase Finset.univ _ (Finset.mem_univ (χ.toCyclotomicGaloisChar F)),
    heckeLFunctionC_primitiveArtinCharacter_toCyclotomicGaloisChar F hq hprim s]

/-- **Analytic divisibility on `ℂ \ {1}`**: for a primitive Dirichlet character `χ` of modulus
`q ≥ 2` and a cyclotomic field `F` of level `q` over `ℚ`, there exists a function `Q : ℂ → ℂ`
holomorphic on `ℂ \ {1}` such that `dedekindZetaC F s = χ.LFunction s * Q s` for all `s ≠ 1`. -/
theorem exists_analyticOnNhd_dedekindZetaC_eq_LFunction_mul {q : ℕ} [NeZero q]
    (F : Type) [Field F] [NumberField F] [IsCyclotomicExtension {q} ℚ F]
    [IsAbelianGalois ℚ F] {χ : DirichletCharacter ℂ q} (hq : 2 ≤ q) (hprim : χ.IsPrimitive) :
    ∃ Q : ℂ → ℂ, AnalyticOnNhd ℂ Q {(1 : ℂ)}ᶜ ∧
      ∀ s : ℂ, s ≠ 1 → dedekindZetaC F s = χ.LFunction s * Q s := by
  classical
  let Q : ℂ → ℂ := fun s ↦ ∏ η ∈ Finset.univ.erase (χ.toCyclotomicGaloisChar F),
    heckeLFunctionC (primitiveArtinCharacter ℚ F η).character s
  have hQ : AnalyticOnNhd ℂ Q {(1 : ℂ)}ᶜ := by
    refine Finset.analyticOnNhd_fun_prod _ fun η _ ↦ ?_
    by_cases hη : η = 1
    · subst hη
      have heq : heckeLFunctionC (primitiveArtinCharacter ℚ F 1).character =
          dedekindZetaC ℚ := by
        ext z
        rw [← abelianHeckeL_def, abelianHeckeL_one]
      rw [heq]
      exact heckeContinuation_and_zeroExplicit_corollaries.{0, 0}.1 ℚ
    · have hprim_ne : (primitiveArtinCharacter ℚ F η).character ≠ 1 := by
        intro h1
        apply hη
        apply primitiveArtinCharacter_injective
        rw [primitiveArtinCharacter_one]
        exact (PrimitiveRayClassCharacter.character_eq_one_iff _).mp h1
      have hdiff : Differentiable ℂ
          (heckeLFunctionC (primitiveArtinCharacter ℚ F η).character) :=
        heckeContinuation_and_zeroExplicit_corollaries.{0, 0}.2.2.1 hprim_ne
      exact (hdiff.differentiableOn.analyticOnNhd isOpen_univ).mono (Set.subset_univ _)
  exact ⟨Q, hQ, fun s hs ↦ dedekindZetaC_eq_LFunction_mul_prod F hq hprim hs⟩

/-- **Critical-strip zero transfer from Dirichlet `L`-functions to cyclotomic Dedekind zeta
functions**: for every `q ≥ 1`, every cyclotomic field `F` of level `q` over `ℚ`, every Dirichlet
character `χ` modulo `q` (principal or nonprincipal, primitive or imprimitive), and every `s : ℂ` in
`0 < Re(s) < 1`, if `χ.LFunction s = 0` then `dedekindZetaC F s = 0`. -/
theorem dedekindZetaC_eq_zero_of_LFunction_eq_zero {q : ℕ} [NeZero q]
    (F : Type) [Field F] [NumberField F] [IsCyclotomicExtension {q} ℚ F]
    {χ : DirichletCharacter ℂ q} {s : ℂ} (hs0 : 0 < s.re) (hs1 : s.re < 1)
    (hL : χ.LFunction s = 0) :
    dedekindZetaC F s = 0 := by
  classical
  have _ : IsAbelianGalois ℚ F := IsCyclotomicExtension.isAbelianGalois {q} ℚ F
  have hs_ne1 : s ≠ 1 := fun h ↦ by simp [h] at hs1
  have hTA := heckeContinuation_and_zeroExplicit_corollaries.{0, 0}.2.2.2.2.1 ℚ F hs_ne1
  by_cases hχ : χ = 1
  · subst hχ
    have hL1 : (1 : DirichletCharacter ℂ q).LFunction s = 0 ↔
        (1 : DirichletCharacter ℂ 1).LFunction s = 0 := by
      rw [← changeLevel_one (one_dvd q)]
      exact LFunction_changeLevel_eq_zero_iff 1 (one_dvd q) hs0.ne' (.inr hs_ne1)
    have hζ : riemannZeta s = 0 := by
      rw [← LFunction_modOne_eq]
      exact hL1.mp hL
    have hQ : dedekindZetaC ℚ s = 0 := by
      rwa [dedekindZetaC_rat_eq_riemannZeta hs_ne1]
    rw [hTA, ← Finset.mul_prod_erase Finset.univ _ (Finset.mem_univ (1 : Gal(F/ℚ) →* ℂˣ)),
      ← abelianHeckeL_def, abelianHeckeL_one, hQ, zero_mul]
  · have hprim_zero : @LFunction _ ⟨χ.conductor_ne_zero⟩ χ.primitiveCharacter s = 0 :=
      (LFunction_primitiveCharacter_eq_zero_iff χ hs0 (.inr hs_ne1)).mpr hL
    have hhecke_zero :
        heckeLFunctionC (primitiveArtinCharacter ℚ F (χ.toCyclotomicGaloisChar F)).character s =
          0 := by
      rw [heckeLFunctionC_primitiveArtinCharacter_toCyclotomicGaloisChar_of_ne_one F hχ s]
      exact hprim_zero
    rw [hTA, ← Finset.mul_prod_erase Finset.univ _ (Finset.mem_univ (χ.toCyclotomicGaloisChar F)),
      hhecke_zero, zero_mul]

end CyclotomicBridge

end DirichletCharacter

/-! ### 2. Main Theorems: Dedekind RH Implies Dirichlet and Generalized RH -/

namespace NumberField

/-- **Descent of Dedekind RH to `ℚ` from any finite abelian extension**: if `L / ℚ` is a finite
abelian extension of number fields satisfying `NumberField.RiemannHypothesis L`, then
`NumberField.RiemannHypothesis ℚ` holds. -/
theorem RiemannHypothesis.rat_of_isAbelianGalois {L : Type} [Field L] [NumberField L]
    [Algebra ℚ L] [IsAbelianGalois ℚ L] (h : NumberField.RiemannHypothesis L) :
    NumberField.RiemannHypothesis ℚ := by
  classical
  intro s hs0 hs1 hℚ
  have hs_ne1 : s ≠ 1 := fun h1 ↦ by simp [h1] at hs1
  have hTA := heckeContinuation_and_zeroExplicit_corollaries.{0, 0}.2.2.2.2.1 ℚ L hs_ne1
  have hL0 : dedekindZetaC L s = 0 := by
    rw [hTA, ← Finset.mul_prod_erase Finset.univ _ (Finset.mem_univ (1 : Gal(L/ℚ) →* ℂˣ)),
      ← abelianHeckeL_def, abelianHeckeL_one, hℚ, zero_mul]
  exact h s hs0 hs1 hL0

/-- **Cyclotomic RH implies Dirichlet RH (general cyclotomic field)**: for any `q ≥ 1` and any
cyclotomic field `F` of level `q` over `ℚ`, `NumberField.RiemannHypothesis F` implies
`χ.RiemannHypothesis` for every Dirichlet character `χ` modulo `q`. -/
theorem RiemannHypothesis.dirichletCharacter_riemannHypothesis_of_isCyclotomicExtension
    {q : ℕ} [NeZero q] {F : Type} [Field F] [NumberField F] [IsCyclotomicExtension {q} ℚ F]
    (h : NumberField.RiemannHypothesis F) (χ : DirichletCharacter ℂ q) :
    χ.RiemannHypothesis := by
  intro s hs0 hs1 hL
  exact h s hs0 hs1 (DirichletCharacter.dedekindZetaC_eq_zero_of_LFunction_eq_zero F hs0 hs1 hL)

/-- **Cyclotomic RH implies Dirichlet RH**: for every `q ≥ 1`,
`NumberField.RiemannHypothesis (CyclotomicField q ℚ)` implies `χ.RiemannHypothesis` for every
Dirichlet character `χ` modulo `q`. -/
theorem RiemannHypothesis.dirichletCharacter_riemannHypothesis {q : ℕ} [NeZero q]
    (h : NumberField.RiemannHypothesis (CyclotomicField q ℚ)) (χ : DirichletCharacter ℂ q) :
    χ.RiemannHypothesis :=
  have _ : IsCyclotomicExtension {q} ℚ (CyclotomicField q ℚ) :=
    CyclotomicField.isCyclotomicExtension q ℚ
  h.dirichletCharacter_riemannHypothesis_of_isCyclotomicExtension χ

end NumberField

/-- **Main theorem (`DedekindRiemannHypothesis → GeneralizedRiemannHypothesis`)**: the Dedekind
Riemann Hypothesis for all number fields implies the Generalized Riemann Hypothesis for all
Dirichlet `L`-functions (proved under standard Lean axioms). -/
theorem DedekindRiemannHypothesis.generalizedRiemannHypothesis
    (h : DedekindRiemannHypothesis) : GeneralizedRiemannHypothesis :=
  fun q _ χ ↦ (h (CyclotomicField q ℚ)).dirichletCharacter_riemannHypothesis χ

/-! ### 3. Base-Case (under standard Lean axioms) Witnesses (`q = 1, 2`) and `s = 1` Sharpness
Witness -/

namespace NumberField

private lemma riemannHypothesis_iff_of_finrank_eq_one (K : Type) [Field K] [NumberField K]
    (hdeg : Module.finrank ℚ K = 1) :
    NumberField.RiemannHypothesis ℚ ↔ NumberField.RiemannHypothesis K := by
  have hsurj : Function.Surjective (Algebra.linearMap ℚ K) :=
    (LinearMap.injective_iff_surjective_of_finrank_eq_finrank
      (by rw [Module.finrank_self, hdeg])).mp (Algebra.ofId ℚ K).injective
  let e : ℚ ≃+* K := RingEquiv.ofBijective (Algebra.ofId ℚ K)
    ⟨(Algebra.ofId ℚ K).injective, hsurj⟩
  have heq : dedekindZetaC ℚ = dedekindZetaC K := dedekindZetaC_eq_of_ringEquiv e
  simp only [NumberField.riemannHypothesis_iff, heq]

/-- **Base-case equivalence at `q = 1`**: `NumberField.RiemannHypothesis ℚ` is equivalent to
`NumberField.RiemannHypothesis (CyclotomicField 1 ℚ)` via `ℚ ≃+* CyclotomicField 1 ℚ`. -/
theorem RiemannHypothesis.rat_iff_cyclotomicField_one :
    NumberField.RiemannHypothesis ℚ ↔ NumberField.RiemannHypothesis (CyclotomicField 1 ℚ) := by
  have _ : IsCyclotomicExtension {1} ℚ (CyclotomicField 1 ℚ) :=
    CyclotomicField.isCyclotomicExtension 1 ℚ
  refine riemannHypothesis_iff_of_finrank_eq_one (CyclotomicField 1 ℚ) ?_
  rw [IsCyclotomicExtension.finrank (CyclotomicField 1 ℚ)
    (Polynomial.cyclotomic.irreducible_rat one_pos)]
  norm_num

/-- **Base-case equivalence at `q = 2`**: `NumberField.RiemannHypothesis ℚ` is equivalent to
`NumberField.RiemannHypothesis (CyclotomicField 2 ℚ)` via `ℚ ≃+* CyclotomicField 2 ℚ`. -/
theorem RiemannHypothesis.rat_iff_cyclotomicField_two :
    NumberField.RiemannHypothesis ℚ ↔ NumberField.RiemannHypothesis (CyclotomicField 2 ℚ) := by
  have _ : IsCyclotomicExtension {2} ℚ (CyclotomicField 2 ℚ) :=
    CyclotomicField.isCyclotomicExtension 2 ℚ
  refine riemannHypothesis_iff_of_finrank_eq_one (CyclotomicField 2 ℚ) ?_
  rw [IsCyclotomicExtension.finrank (CyclotomicField 2 ℚ)
    (Polynomial.cyclotomic.irreducible_rat two_pos)]
  norm_num

/-- **Unconditional base-case verification for `q = 1`**: `NumberField.RiemannHypothesis ℚ` implies
`χ.RiemannHypothesis` for every Dirichlet character `χ` modulo `1`. -/
theorem RiemannHypothesis.forall_dirichletCharacter_one (h : NumberField.RiemannHypothesis ℚ)
    (χ : DirichletCharacter ℂ 1) : χ.RiemannHypothesis := by
  rw [Subsingleton.elim χ 1, DirichletCharacter.riemannHypothesis_one_iff 1]
  exact NumberField.riemannHypothesis_rat_iff.mp h

/-- **Unconditional base-case verification for `q = 2`**: `NumberField.RiemannHypothesis ℚ` implies
`χ.RiemannHypothesis` for every Dirichlet character `χ` modulo `2`. -/
theorem RiemannHypothesis.forall_dirichletCharacter_two (h : NumberField.RiemannHypothesis ℚ)
    (χ : DirichletCharacter ℂ 2) : χ.RiemannHypothesis := by
  have htriv : χ = 1 := by
    ext u
    have hu : u = 1 := Subsingleton.elim u 1
    simp [hu]
  rw [htriv, DirichletCharacter.riemannHypothesis_one_iff 2]
  exact NumberField.riemannHypothesis_rat_iff.mp h

end NumberField

namespace DirichletCharacter

/-- **Sharpness witness at `s = 1` on `CyclotomicField 4 ℚ`**: the primitive odd Dirichlet
character `χ₄` modulo `4` is nonprincipal and satisfies `χ₄.LFunction 1 ≠ 0` (and
`heckeLFunctionC (primitiveArtinCharacter ℚ (CyclotomicField 4 ℚ) _).character 1 ≠ 0`), even
though `dedekindZetaC ℚ 1 = 0` and `dedekindZetaC (CyclotomicField 4 ℚ) 1 = 0` in meromorphic
normal form. This shows that the restriction `s ≠ 1` (or `0 < Re(s) < 1`) is essential when
transferring zeros across Takagi–Artin factors. -/
theorem exists_primitive_cyclotomicFour_LFunction_one_ne_zero :
    have _ : IsCyclotomicExtension {4} ℚ (CyclotomicField 4 ℚ) :=
      CyclotomicField.isCyclotomicExtension 4 ℚ
    have _ : IsAbelianGalois ℚ (CyclotomicField 4 ℚ) :=
      IsCyclotomicExtension.isAbelianGalois {4} ℚ (CyclotomicField 4 ℚ)
    ∃ χ : DirichletCharacter ℂ 4,
      χ.IsPrimitive ∧
      χ ≠ 1 ∧
      χ.LFunction 1 ≠ 0 ∧
      heckeLFunctionC
        (primitiveArtinCharacter ℚ (CyclotomicField 4 ℚ)
          (χ.toCyclotomicGaloisChar (CyclotomicField 4 ℚ))).character 1 ≠ 0 ∧
      dedekindZetaC ℚ 1 = 0 ∧
      dedekindZetaC (CyclotomicField 4 ℚ) 1 = 0 := by
  have _ : IsCyclotomicExtension {4} ℚ (CyclotomicField 4 ℚ) :=
    CyclotomicField.isCyclotomicExtension 4 ℚ
  have _ : IsAbelianGalois ℚ (CyclotomicField 4 ℚ) :=
    IsCyclotomicExtension.isAbelianGalois {4} ℚ (CyclotomicField 4 ℚ)
  let χ : DirichletCharacter ℂ 4 := ZMod.χ₄.ringHomComp (Int.castRingHom ℂ)
  have hχ_three : χ (3 : ZMod 4) = -1 := by
    have h4 : ZMod.χ₄ ((3 : ℤ) : ZMod 4) = -1 := ZMod.χ₄_int_three_mod_four (by decide)
    rw [Int.cast_ofNat] at h4
    simp [χ, h4]
  have hχ_ne1 : χ ≠ 1 := by
    intro h1
    have hval : χ (3 : ZMod 4) = 1 := by
      have hu : IsUnit (3 : ZMod 4) := by decide
      rw [h1]
      exact MulChar.one_apply hu
    norm_num [hχ_three] at hval
  have hprim : χ.IsPrimitive := by
    rw [isPrimitive_def]
    have hdvd : χ.conductor ∣ 4 := χ.conductor_dvd_level
    have hne0 : χ.conductor ≠ 0 := χ.conductor_ne_zero
    have hne1 : χ.conductor ≠ 1 := fun h1 ↦ hχ_ne1 (eq_one_iff_conductor_eq_one.mpr h1)
    have hne2 : χ.conductor ≠ 2 := by
      intro h2
      have hfac : χ.FactorsThrough 2 := h2 ▸ χ.factorsThrough_conductor
      obtain ⟨_, ψ, hψ⟩ := hfac
      have hψ1 : ψ = 1 := by
        ext u
        have hu : u = 1 := Subsingleton.elim u 1
        simp [hu]
      rw [hψ1, map_one] at hψ
      exact hχ_ne1 hψ
    have hle : χ.conductor ≤ 4 := Nat.le_of_dvd (by decide) hdvd
    interval_cases h : χ.conductor <;> omega
  have hL1 : χ.LFunction 1 ≠ 0 := LFunction_apply_one_ne_zero hχ_ne1
  have hHecke1 :
      heckeLFunctionC
        (primitiveArtinCharacter ℚ (CyclotomicField 4 ℚ)
          (χ.toCyclotomicGaloisChar (CyclotomicField 4 ℚ))).character 1 ≠ 0 := by
    rw [heckeLFunctionC_primitiveArtinCharacter_toCyclotomicGaloisChar
      (CyclotomicField 4 ℚ) (by decide) hprim 1]
    exact hL1
  exact ⟨χ, hprim, hχ_ne1, hL1, hHecke1, NumberField.dedekindZetaC_one_eq_zero ℚ,
    NumberField.dedekindZetaC_one_eq_zero (CyclotomicField 4 ℚ)⟩

end DirichletCharacter
