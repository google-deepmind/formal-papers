/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The PaperLib contributors
-/
module

public import Mathlib.Algebra.Module.LocalizedModule.AtPrime
public import Mathlib.LinearAlgebra.TensorProduct.Quotient
public import Mathlib.RingTheory.Localization.AtPrime.Basic
public import TauCeti.Algebra.Module.Torsion.Localization
public import TauCeti.Algebra.Module.Torsion.QuotientLinearMap

/-!
# Localization of Quotient Tensors, Ideal Annihilators, and Cyclic Quotient Hom

This module establishes localization commutation formulas for quotient tensor products,
ideal-annihilator submodules, and cyclic-quotient `Hom` modules over commutative rings, together
with an explicit counterexample over `ℕ → ZMod 2` demonstrating sharpness of finite generation of
the ideal in the annihilator and `Hom` formulas. All results are proved under standard Lean axioms.

1. **Unconditional localization of quotient tensors**:
   - Exact submodule localization identity `Submodule.localized'_ideal_smul_top` proving
     `(I • (⊤ : Submodule R M)).localized' Rₛ S f = I.map (algebraMap R Rₛ) • ⊤` unconditionally for
     every ideal `I`.
   - Canonical `Rₛ`-linear equivalences `IsLocalizedModule.localizedQuotSMulEquiv` and
     `IsLocalizedModule.localizedQuotTensorEquiv` across arbitrary module localizations of
     `M ⧸ (I • ⊤)` and `(R ⧸ I) ⊗[R] M`, together with `LocalizedModule S` equivalences
     `LocalizedModule.quotSMulEquiv` and `LocalizedModule.quotTensorEquiv` and prime-localization
     (`Localization.AtPrime P` / `LocalizedModule P.primeCompl M`) specializations
     `LocalizedModule.quotSMulEquivAtPrime` and `LocalizedModule.quotTensorEquivAtPrime`.
2. **Localization of ideal annihilators and cyclic quotient Hom**:
   - Unconditional inclusion `Submodule.localized'_torsionBySet_le` (complementing TauCeti's exact
     equality `Submodule.localized'_torsionBySet_ideal` under `hI : I.FG`).
   - Canonical `Rₛ`-linear equivalences `IsLocalizedModule.localizedTorsionBySetEquiv` and
     `IsLocalizedModule.localizedQuotientHomEquiv` under `hI : I.FG`, plus `LocalizedModule S`
     equivalences `LocalizedModule.torsionBySetEquiv` and `LocalizedModule.quotientHomEquiv` and
     `AtPrime P` specializations `LocalizedModule.torsionBySetEquivAtPrime` and
     `LocalizedModule.quotientHomEquivAtPrime`.
3. **Sharpness counterexample for non-finitely-generated ideals**:
   - Explicit counterexample over `ℕ → ZMod 2` (`Module.HomLocalizationCounterexample`) proving that
     finite generation of `I` cannot be omitted in the localization isomorphism for
     `(R ⧸ I) →ₗ[R] M`.

## Main definitions

* `IsLocalizedModule.localizedQuotSMulEquiv`, `IsLocalizedModule.localizedQuotTensorEquiv`:
  unconditional `Rₛ`-linear equivalences for localized `M ⧸ (I • ⊤)` and `(R ⧸ I) ⊗[R] M`.
* `LocalizedModule.quotSMulEquiv`, `LocalizedModule.quotTensorEquiv`,
  `LocalizedModule.quotSMulEquivAtPrime`, `LocalizedModule.quotTensorEquivAtPrime`:
  canonical `LocalizedModule S` and prime-localization specializations.
* `IsLocalizedModule.localizedTorsionBySetEquiv`, `IsLocalizedModule.localizedQuotientHomEquiv`:
  `Rₛ`-linear equivalences for localized ideal-annihilator submodules and `(R ⧸ I) →ₗ[R] M` when
  `I.FG`.
* `LocalizedModule.torsionBySetEquiv`, `LocalizedModule.quotientHomEquiv`,
  `LocalizedModule.torsionBySetEquivAtPrime`, `LocalizedModule.quotientHomEquivAtPrime`:
  canonical `LocalizedModule S` and prime-localization specializations for finitely generated `I`.
* `Module.HomLocalizationCounterexample.SeqRing`,
  `Module.HomLocalizationCounterexample.finitelySupportedIdeal`,
  `Module.HomLocalizationCounterexample.eventuallyOneSubmonoid`: sequence-ring counterexample data.

## Main results

* `Submodule.localized'_ideal_smul_top`: unconditional equality
  `(I • ⊤).localized' Rₛ S f = I.map (algebraMap R Rₛ) • ⊤`.
* `Submodule.localized'_torsionBySet_le`: unconditional inclusion for localized ideal-annihilator
  submodules.
* `Module.HomLocalizationCounterexample.not_fg_finitelySupportedIdeal`,
  `Module.HomLocalizationCounterexample.torsionBySet_eq_bot`,
  `Module.HomLocalizationCounterexample.nontrivial_localization`,
  `Module.HomLocalizationCounterexample.map_finitelySupportedIdeal_eq_bot`,
  `Module.HomLocalizationCounterexample.subsingleton_localized_quotientHom`,
  `Module.HomLocalizationCounterexample.nontrivial_localizedRing_quotientHom`,
  `Module.HomLocalizationCounterexample.isEmpty_localized_quotientHom_linearEquiv`: sharpness of
  finite generation in the `Hom` localization formula.

## References

* [N. Bourbaki, *Commutative Algebra, Chapters 1--7*][bourbaki1989b] (1989), Elements of
  Mathematics, 2nd printing, Springer-Verlag, Berlin, ISBN 3-540-19371-5, Zbl 0666.13001.
* [H. Matsumura, *Commutative Ring Theory*][matsumura1987] (1987), Cambridge University Press,
  doi:10.1017/cbo9781139171762, ISBN 9781139171762.
* J. J. Rotman, *An Introduction to Homological Algebra*, 2nd ed., Springer, New York, 2009,
  Proposition 4.84 and Lemma 4.87.
* Sholastica Luambano, David Ssevviiri, *Locally prime modules*, arXiv:2602.18804 (2026) (source
  licensed under CC BY 4.0).

## Tags

localization, quotient module, tensor product, ideal annihilator, torsion, Hom
-/

public section

noncomputable section

open scoped TensorProduct

/-! ### 1. Rotman's Unconditional Localization of Quotient Tensors -/

section RotmanTensorLocalization

variable {R : Type*} [CommRing R] (S : Submonoid R)

/-- **Unconditional localization of `I • ⊤`.** For any ideal `I` of `R` (not necessarily finitely
generated) and any module localization `f : M →ₗ[R] Mₛ` at `S` over a ring localization `Rₛ` of `R`
at `S`, localizing `I • ⊤` yields `(I.map (algebraMap R Rₛ)) • ⊤` inside `Mₛ`. -/
theorem Submodule.localized'_ideal_smul_top
    (Rₛ : Type*) [CommRing Rₛ] [Algebra R Rₛ] [IsLocalization S Rₛ]
    {M Mₛ : Type*} [AddCommMonoid M] [Module R M]
    [AddCommMonoid Mₛ] [Module R Mₛ] [Module Rₛ Mₛ] [IsScalarTower R Rₛ Mₛ]
    (f : M →ₗ[R] Mₛ) [IsLocalizedModule S f] (I : Ideal R) :
    (I • (⊤ : Submodule R M)).localized' Rₛ S f =
      I.map (algebraMap R Rₛ) • (⊤ : Submodule Rₛ Mₛ) := by
  rw [Submodule.localized'_smul, Ideal.localized'_eq_map, Submodule.localized'_top]

namespace IsLocalizedModule

private lemma mk'_comp_symm
    (Rₛ : Type*) [CommRing Rₛ] [Algebra R Rₛ] [IsLocalization S Rₛ]
    {A B C : Type*} [AddCommMonoid A] [Module R A] [AddCommMonoid B] [Module R B]
    [AddCommMonoid C] [Module R C] [Module Rₛ C] [IsScalarTower R Rₛ C]
    (g : A →ₗ[R] C) [IsLocalizedModule S g] (e : A ≃ₗ[R] B) (a : A) (s : S) :
    IsLocalizedModule.mk' g a s =
      IsLocalizedModule.mk' (g ∘ₗ e.symm.toLinearMap) (e a) s := by
  apply (IsLocalization.map_units Rₛ s).smul_left_cancel.mp
  rw [algebraMap_smul Rₛ, algebraMap_smul Rₛ, ← Submonoid.smul_def, ← Submonoid.smul_def,
    IsLocalizedModule.mk'_cancel', IsLocalizedModule.mk'_cancel', LinearMap.comp_apply,
    LinearEquiv.coe_toLinearMap, LinearEquiv.symm_apply_apply]

section GeneralRₛ

variable (Rₛ : Type*) [CommRing Rₛ] [Algebra R Rₛ] [IsLocalization S Rₛ]
  {M Mₛ : Type*} [AddCommGroup M] [Module R M]
  [AddCommGroup Mₛ] [Module R Mₛ] [Module Rₛ Mₛ] [IsScalarTower R Rₛ Mₛ]
  (f : M →ₗ[R] Mₛ) [IsLocalizedModule S f]

section QuotSMul

variable (I : Ideal R)
  {Qₛ : Type*} [AddCommMonoid Qₛ] [Module R Qₛ] [Module Rₛ Qₛ] [IsScalarTower R Rₛ Qₛ]
  (g : (M ⧸ (I • (⊤ : Submodule R M))) →ₗ[R] Qₛ) [IsLocalizedModule S g]

/-- **Rotman's unconditional localization of `M ⧸ (I • ⊤)` (Rotman 2009, quotient form).**
For every ideal `I` of `R`, any module localization `f : M →ₗ[R] Mₛ` at `S`, and any module
localization `g : M ⧸ (I • ⊤) →ₗ[R] Qₛ` at `S` into an `Rₛ`-module `Qₛ`, there is a canonical
`Rₛ`-linear isomorphism `Qₛ ≃ₗ[Rₛ] Mₛ ⧸ (I.map (algebraMap R Rₛ) • ⊤)`. -/
def localizedQuotSMulEquiv :
    Qₛ ≃ₗ[Rₛ] (Mₛ ⧸ (I.map (algebraMap R Rₛ) • (⊤ : Submodule Rₛ Mₛ))) :=
  ((IsLocalizedModule.linearEquiv S g
      ((I • (⊤ : Submodule R M)).toLocalizedQuotient' Rₛ S f)).extendScalarsOfIsLocalization
      S Rₛ) ≪≫ₗ
    Submodule.quotEquivOfEq _ _ (Submodule.localized'_ideal_smul_top S Rₛ f I)

/-- Explicit definition of `IsLocalizedModule.localizedQuotSMulEquiv`. -/
theorem localizedQuotSMulEquiv_def :
    localizedQuotSMulEquiv S Rₛ f I g =
      (((IsLocalizedModule.linearEquiv S g
          ((I • (⊤ : Submodule R M)).toLocalizedQuotient' Rₛ S f)).extendScalarsOfIsLocalization
          S Rₛ) ≪≫ₗ
        Submodule.quotEquivOfEq _ _ (Submodule.localized'_ideal_smul_top S Rₛ f I)) := by rfl

/-- Action of `IsLocalizedModule.localizedQuotSMulEquiv` on fractions. -/
@[simp, grind =]
theorem localizedQuotSMulEquiv_mk' (m : M) (s : S) :
    localizedQuotSMulEquiv S Rₛ f I g
        (IsLocalizedModule.mk' g (Submodule.Quotient.mk m) s) =
      Submodule.Quotient.mk (IsLocalizedModule.mk' f m s) := by
  apply (IsLocalization.map_units Rₛ s).smul_left_cancel.mp
  rw [← map_smul, algebraMap_smul Rₛ, ← Submonoid.smul_def, IsLocalizedModule.mk'_cancel',
    ← Submodule.Quotient.mk_smul, algebraMap_smul Rₛ, ← Submonoid.smul_def,
    IsLocalizedModule.mk'_cancel']
  simp [localizedQuotSMulEquiv]

/-- Action of `(IsLocalizedModule.localizedQuotSMulEquiv S Rₛ f I g).symm` on quotient classes of
fractions. -/
@[simp]
theorem localizedQuotSMulEquiv_symm_mk_mk' (m : M) (s : S) :
    (localizedQuotSMulEquiv S Rₛ f I g).symm
        (Submodule.Quotient.mk (IsLocalizedModule.mk' f m s)) =
      IsLocalizedModule.mk' g (Submodule.Quotient.mk m) s :=
  (localizedQuotSMulEquiv S Rₛ f I g).symm_apply_eq.mpr
    (localizedQuotSMulEquiv_mk' S Rₛ f I g m s).symm

end QuotSMul

section QuotTensor

variable (I : Ideal R)
  {Tₛ : Type*} [AddCommMonoid Tₛ] [Module R Tₛ] [Module Rₛ Tₛ] [IsScalarTower R Rₛ Tₛ]
  (g : ((R ⧸ I) ⊗[R] M) →ₗ[R] Tₛ) [IsLocalizedModule S g]

/-- **Rotman's unconditional localization of `(R ⧸ I) ⊗[R] M` (Rotman 2009, tensor form).**
For every ideal `I` of `R` (not necessarily finitely generated), any module localization
`f : M →ₗ[R] Mₛ` at `S`, and any module localization `g : ((R ⧸ I) ⊗[R] M) →ₗ[R] Tₛ` at `S` into an
`Rₛ`-module `Tₛ`, there is a canonical `Rₛ`-linear isomorphism
`Tₛ ≃ₗ[Rₛ] ((Rₛ ⧸ I.map (algebraMap R Rₛ)) ⊗[Rₛ] Mₛ)`. -/
def localizedQuotTensorEquiv :
    Tₛ ≃ₗ[Rₛ] ((Rₛ ⧸ I.map (algebraMap R Rₛ)) ⊗[Rₛ] Mₛ) :=
  localizedQuotSMulEquiv S Rₛ f I
      (g ∘ₗ (TensorProduct.quotTensorEquivQuotSMul M I).symm.toLinearMap) ≪≫ₗ
    (TensorProduct.quotTensorEquivQuotSMul Mₛ (I.map (algebraMap R Rₛ))).symm

/-- Explicit definition of `IsLocalizedModule.localizedQuotTensorEquiv`. -/
theorem localizedQuotTensorEquiv_def :
    localizedQuotTensorEquiv S Rₛ f I g =
      (localizedQuotSMulEquiv S Rₛ f I
          (g ∘ₗ (TensorProduct.quotTensorEquivQuotSMul M I).symm.toLinearMap) ≪≫ₗ
        (TensorProduct.quotTensorEquivQuotSMul Mₛ (I.map (algebraMap R Rₛ))).symm) := by rfl

/-- Action of `IsLocalizedModule.localizedQuotTensorEquiv` on fractions of pure tensors. -/
@[simp, grind =]
theorem localizedQuotTensorEquiv_mk'_tmul (r : R) (m : M) (s : S) :
    localizedQuotTensorEquiv S Rₛ f I g
        (IsLocalizedModule.mk' g (Ideal.Quotient.mk I r ⊗ₜ[R] m) s) =
      Ideal.Quotient.mk (I.map (algebraMap R Rₛ)) (algebraMap R Rₛ r) ⊗ₜ[Rₛ]
        IsLocalizedModule.mk' f m s := by
  have hmk : IsLocalizedModule.mk' g (Ideal.Quotient.mk I r ⊗ₜ[R] m) s =
      IsLocalizedModule.mk'
        (g ∘ₗ (TensorProduct.quotTensorEquivQuotSMul M I).symm.toLinearMap)
        (Submodule.Quotient.mk (r • m)) s := by
    rw [mk'_comp_symm S Rₛ g (TensorProduct.quotTensorEquivQuotSMul M I)]
    rfl
  rw [hmk, localizedQuotTensorEquiv_def, LinearEquiv.trans_apply,
    localizedQuotSMulEquiv_mk', TensorProduct.quotTensorEquivQuotSMul_symm_mk,
    IsLocalizedModule.mk'_smul, ← algebraMap_smul Rₛ, ← TensorProduct.smul_tmul,
    Algebra.smul_def, mul_one, Ideal.Quotient.algebraMap_eq]

/-- Action of `(IsLocalizedModule.localizedQuotTensorEquiv S Rₛ f I g).symm` on pure tensors over
`Rₛ`. -/
theorem localizedQuotTensorEquiv_symm_mk_tmul_mk' (r : R) (m : M) (s : S) :
    (localizedQuotTensorEquiv S Rₛ f I g).symm
        (Ideal.Quotient.mk (I.map (algebraMap R Rₛ)) (algebraMap R Rₛ r) ⊗ₜ[Rₛ]
          IsLocalizedModule.mk' f m s) =
      IsLocalizedModule.mk' g (Ideal.Quotient.mk I r ⊗ₜ[R] m) s :=
  (localizedQuotTensorEquiv S Rₛ f I g).symm_apply_eq.mpr
    (localizedQuotTensorEquiv_mk'_tmul S Rₛ f I g r m s).symm

/-- Simp-normal-form action of `(IsLocalizedModule.localizedQuotTensorEquiv S Rₛ f I g).symm` on
`(algebraMap R _) r ⊗ₜ[Rₛ] mk' f m s`. -/
@[simp]
theorem localizedQuotTensorEquiv_symm_algebraMap_tmul_mk' (r : R) (m : M) (s : S) :
    (localizedQuotTensorEquiv S Rₛ f I g).symm
        (algebraMap R (Rₛ ⧸ I.map (algebraMap R Rₛ)) r ⊗ₜ[Rₛ]
          IsLocalizedModule.mk' f m s) =
      IsLocalizedModule.mk' g (Ideal.Quotient.mk I r ⊗ₜ[R] m) s :=
  localizedQuotTensorEquiv_symm_mk_tmul_mk' S Rₛ f I g r m s

end QuotTensor

end GeneralRₛ

end IsLocalizedModule

namespace LocalizedModule

/-- Canonical `Localization S`-linear isomorphism
`LocalizedModule S (M ⧸ (I • ⊤)) ≃ₗ[Localization S]
  LocalizedModule S M ⧸ (I.map (algebraMap R (Localization S)) • ⊤)`
valid unconditionally for every ideal `I` of `R`. -/
def quotSMulEquiv (M : Type*) [AddCommGroup M] [Module R M] (I : Ideal R) :
    LocalizedModule S (M ⧸ (I • (⊤ : Submodule R M))) ≃ₗ[Localization S]
      (LocalizedModule S M ⧸
        (I.map (algebraMap R (Localization S)) •
          (⊤ : Submodule (Localization S) (LocalizedModule S M)))) :=
  IsLocalizedModule.localizedQuotSMulEquiv S (Localization S) (LocalizedModule.mkLinearMap S M) I
    (LocalizedModule.mkLinearMap S (M ⧸ (I • (⊤ : Submodule R M))))

/-- Explicit definition of `LocalizedModule.quotSMulEquiv`. -/
theorem quotSMulEquiv_def (M : Type*) [AddCommGroup M] [Module R M] (I : Ideal R) :
    quotSMulEquiv S M I =
      IsLocalizedModule.localizedQuotSMulEquiv S (Localization S)
        (LocalizedModule.mkLinearMap S M) I
        (LocalizedModule.mkLinearMap S (M ⧸ (I • (⊤ : Submodule R M)))) := by rfl

private lemma mkLinearMap_mk' {X : Type*} [AddCommGroup X] [Module R X] (x : X) (s : S) :
    IsLocalizedModule.mk' (LocalizedModule.mkLinearMap S X) x s = LocalizedModule.mk x s := by
  refine IsLocalizedModule.smul_injective (LocalizedModule.mkLinearMap S X) s ?_
  dsimp only
  rw [IsLocalizedModule.mk'_cancel', Submonoid.smul_def, LocalizedModule.smul'_mk,
    ← Submonoid.smul_def, LocalizedModule.mk_cancel, LocalizedModule.mkLinearMap_apply]

/-- Action of `LocalizedModule.quotSMulEquiv` on fractions. -/
@[simp, grind =]
theorem quotSMulEquiv_mk {M : Type*} [AddCommGroup M] [Module R M] (I : Ideal R)
    (m : M) (s : S) :
    quotSMulEquiv S M I (LocalizedModule.mk (Submodule.Quotient.mk m) s) =
      Submodule.Quotient.mk (LocalizedModule.mk m s) := by
  rw [quotSMulEquiv_def, ← mkLinearMap_mk' S (Submodule.Quotient.mk m) s,
    IsLocalizedModule.localizedQuotSMulEquiv_mk', mkLinearMap_mk']

/-- Canonical `Localization S`-linear isomorphism
`LocalizedModule S ((R ⧸ I) ⊗[R] M) ≃ₗ[Localization S]
  ((Localization S ⧸ I.map (algebraMap R (Localization S))) ⊗[Localization S] LocalizedModule S M)`
valid unconditionally for every ideal `I` of `R`. -/
def quotTensorEquiv (M : Type*) [AddCommGroup M] [Module R M] (I : Ideal R) :
    LocalizedModule S ((R ⧸ I) ⊗[R] M) ≃ₗ[Localization S]
      ((Localization S ⧸ I.map (algebraMap R (Localization S))) ⊗[Localization S]
        LocalizedModule S M) :=
  IsLocalizedModule.localizedQuotTensorEquiv S (Localization S) (LocalizedModule.mkLinearMap S M) I
    (LocalizedModule.mkLinearMap S ((R ⧸ I) ⊗[R] M))

/-- Explicit definition of `LocalizedModule.quotTensorEquiv`. -/
theorem quotTensorEquiv_def (M : Type*) [AddCommGroup M] [Module R M] (I : Ideal R) :
    quotTensorEquiv S M I =
      IsLocalizedModule.localizedQuotTensorEquiv S (Localization S)
        (LocalizedModule.mkLinearMap S M) I
        (LocalizedModule.mkLinearMap S ((R ⧸ I) ⊗[R] M)) := by rfl

/-- Action of `LocalizedModule.quotTensorEquiv` on fractions of pure tensors. -/
@[simp, grind =]
theorem quotTensorEquiv_mk_tmul {M : Type*} [AddCommGroup M] [Module R M] (I : Ideal R)
    (r : R) (m : M) (s : S) :
    quotTensorEquiv S M I (LocalizedModule.mk (Ideal.Quotient.mk I r ⊗ₜ[R] m) s) =
      Ideal.Quotient.mk (I.map (algebraMap R (Localization S)))
        (algebraMap R (Localization S) r) ⊗ₜ[Localization S] LocalizedModule.mk m s := by
  rw [quotTensorEquiv_def, ← mkLinearMap_mk' S (Ideal.Quotient.mk I r ⊗ₜ[R] m) s,
    IsLocalizedModule.localizedQuotTensorEquiv_mk'_tmul, mkLinearMap_mk']

/-- Prime-localization specialization of `LocalizedModule.quotSMulEquiv` at `P : Ideal R`
(`P.IsPrime`). -/
def quotSMulEquivAtPrime (P : Ideal R) [P.IsPrime] (M : Type*) [AddCommGroup M] [Module R M]
    (I : Ideal R) :
    LocalizedModule P.primeCompl (M ⧸ (I • (⊤ : Submodule R M))) ≃ₗ[Localization.AtPrime P]
      (LocalizedModule P.primeCompl M ⧸
        (I.map (algebraMap R (Localization.AtPrime P)) •
          (⊤ : Submodule (Localization.AtPrime P) (LocalizedModule P.primeCompl M)))) :=
  quotSMulEquiv P.primeCompl M I

/-- Explicit definition of `LocalizedModule.quotSMulEquivAtPrime`. -/
theorem quotSMulEquivAtPrime_def (P : Ideal R) [P.IsPrime] (M : Type*) [AddCommGroup M]
    [Module R M] (I : Ideal R) :
    quotSMulEquivAtPrime P M I = quotSMulEquiv P.primeCompl M I := by rfl

/-- Action of `LocalizedModule.quotSMulEquivAtPrime` on fractions. -/
@[simp, grind =]
theorem quotSMulEquivAtPrime_mk (P : Ideal R) [P.IsPrime] {M : Type*} [AddCommGroup M]
    [Module R M] (I : Ideal R) (m : M) (s : P.primeCompl) :
    quotSMulEquivAtPrime P M I (LocalizedModule.mk (Submodule.Quotient.mk m) s) =
      Submodule.Quotient.mk (LocalizedModule.mk m s) := by
  rw [quotSMulEquivAtPrime_def, quotSMulEquiv_mk]

/-- Prime-localization specialization of `LocalizedModule.quotTensorEquiv` at `P : Ideal R`
(`P.IsPrime`), giving `((R ⧸ I) ⊗[R] M)_P ≃ₗ[R_P] (R_P ⧸ I_P) ⊗[R_P] M_P`. -/
def quotTensorEquivAtPrime (P : Ideal R) [P.IsPrime] (M : Type*) [AddCommGroup M] [Module R M]
    (I : Ideal R) :
    LocalizedModule P.primeCompl ((R ⧸ I) ⊗[R] M) ≃ₗ[Localization.AtPrime P]
      ((Localization.AtPrime P ⧸ I.map (algebraMap R (Localization.AtPrime P))) ⊗[
        Localization.AtPrime P] LocalizedModule P.primeCompl M) :=
  quotTensorEquiv P.primeCompl M I

/-- Explicit definition of `LocalizedModule.quotTensorEquivAtPrime`. -/
theorem quotTensorEquivAtPrime_def (P : Ideal R) [P.IsPrime] (M : Type*) [AddCommGroup M]
    [Module R M] (I : Ideal R) :
    quotTensorEquivAtPrime P M I = quotTensorEquiv P.primeCompl M I := by rfl

/-- Action of `LocalizedModule.quotTensorEquivAtPrime` on fractions of pure tensors. -/
@[simp, grind =]
theorem quotTensorEquivAtPrime_mk_tmul (P : Ideal R) [P.IsPrime] {M : Type*} [AddCommGroup M]
    [Module R M] (I : Ideal R) (r : R) (m : M) (s : P.primeCompl) :
    quotTensorEquivAtPrime P M I (LocalizedModule.mk (Ideal.Quotient.mk I r ⊗ₜ[R] m) s) =
      Ideal.Quotient.mk (I.map (algebraMap R (Localization.AtPrime P)))
        (algebraMap R (Localization.AtPrime P) r) ⊗ₜ[Localization.AtPrime P]
        LocalizedModule.mk m s := by
  rw [quotTensorEquivAtPrime_def, quotTensorEquiv_mk_tmul]

end LocalizedModule

end RotmanTensorLocalization

/-! ### 2. Rotman's Localization of Ideal Annihilators and Cyclic Quotient Hom -/

section RotmanHomLocalization

variable {R : Type*} [CommRing R] (S : Submonoid R)

section SubmoduleTorsion

variable (Rₛ : Type*) [CommRing Rₛ] [Algebra R Rₛ] [IsLocalization S Rₛ]
  {M Mₛ : Type*} [AddCommGroup M] [Module R M]
  [AddCommGroup Mₛ] [Module R Mₛ] [Module Rₛ Mₛ] [IsScalarTower R Rₛ Mₛ]
  (f : M →ₗ[R] Mₛ) [IsLocalizedModule S f]

/-- **Unconditional inclusion of localized ideal-annihilator submodules.** For any ideal `I` of `R`
(not necessarily finitely generated), localizing `Submodule.torsionBySet R M I` is contained in
`Submodule.torsionBySet Rₛ Mₛ (I.map (algebraMap R Rₛ))`. -/
theorem Submodule.localized'_torsionBySet_le (I : Ideal R) :
    (Submodule.torsionBySet R M I).localized' Rₛ S f ≤
      Submodule.torsionBySet Rₛ Mₛ (I.map (algebraMap R Rₛ)) := by
  rintro _ ⟨m, hm, s, rfl⟩
  rw [Submodule.mem_torsionBySet_iff]
  rintro ⟨y, hy⟩
  have hy_span : y ∈ Submodule.span Rₛ (algebraMap R Rₛ '' (I : Set R)) := by
    rw [SetLike.mem_coe, Ideal.map, Ideal.span] at hy
    exact hy
  suffices ∀ w ∈ Submodule.span Rₛ (algebraMap R Rₛ '' (I : Set R)),
      w • IsLocalizedModule.mk' f m s = 0 from
    this y hy_span
  intro w hw
  induction hw using Submodule.span_induction with
  | mem z hz =>
    obtain ⟨a, ha, rfl⟩ := hz
    rw [algebraMap_smul, ← IsLocalizedModule.mk'_smul]
    have ha0 : a • m = 0 := (Submodule.mem_torsionBySet_iff _ _).mp hm ⟨a, ha⟩
    rw [ha0, IsLocalizedModule.mk'_zero]
  | zero => exact zero_smul Rₛ _
  | add c d _ _ hc hd => rw [add_smul, hc, hd, add_zero]
  | smul r c _ hc => rw [smul_eq_mul, mul_smul, hc, smul_zero]

namespace IsLocalizedModule

section TorsionEquiv

variable {I : Ideal R} (hI : I.FG)
  {Aₛ : Type*} [AddCommMonoid Aₛ] [Module R Aₛ] [Module Rₛ Aₛ] [IsScalarTower R Rₛ Aₛ]
  (g : Submodule.torsionBySet R M I →ₗ[R] Aₛ) [IsLocalizedModule S g]

/-- **Rotman's localization of `(0 :_M I)` as an `Rₛ`-linear isomorphism.** When `I : Ideal R` is
finitely generated (`hI : I.FG`), any module localization
`g : Submodule.torsionBySet R M I →ₗ[R] Aₛ` at `S` into an `Rₛ`-module `Aₛ` is canonically
`Rₛ`-linearly isomorphic to `Submodule.torsionBySet Rₛ Mₛ (I.map (algebraMap R Rₛ))`. -/
def localizedTorsionBySetEquiv :
    Aₛ ≃ₗ[Rₛ] Submodule.torsionBySet Rₛ Mₛ (I.map (algebraMap R Rₛ)) :=
  ((IsLocalizedModule.linearEquiv S g
      ((Submodule.torsionBySet R M I).toLocalized' Rₛ S f)).extendScalarsOfIsLocalization
      S Rₛ) ≪≫ₗ
    LinearEquiv.ofEq _ _ (Submodule.localized'_torsionBySet_ideal S f I hI)

/-- Explicit definition of `IsLocalizedModule.localizedTorsionBySetEquiv`. -/
theorem localizedTorsionBySetEquiv_def :
    localizedTorsionBySetEquiv S Rₛ f hI g =
      (((IsLocalizedModule.linearEquiv S g
          ((Submodule.torsionBySet R M I).toLocalized' Rₛ S f)).extendScalarsOfIsLocalization
          S Rₛ) ≪≫ₗ
        LinearEquiv.ofEq _ _ (Submodule.localized'_torsionBySet_ideal S f I hI)) := by rfl

/-- Underlying element of `IsLocalizedModule.localizedTorsionBySetEquiv` evaluated on a fraction. -/
@[simp, grind =]
theorem coe_localizedTorsionBySetEquiv_mk' (x : Submodule.torsionBySet R M I) (s : S) :
    (localizedTorsionBySetEquiv S Rₛ f hI g (IsLocalizedModule.mk' g x s) : Mₛ) =
      IsLocalizedModule.mk' f x.val s := by
  apply (IsLocalization.map_units Rₛ s).smul_left_cancel.mp
  rw [← SetLike.val_smul, ← map_smul, algebraMap_smul Rₛ, ← Submonoid.smul_def,
    IsLocalizedModule.mk'_cancel', algebraMap_smul Rₛ, ← Submonoid.smul_def,
    IsLocalizedModule.mk'_cancel']
  simp [localizedTorsionBySetEquiv]

end TorsionEquiv

section QuotientHomEquiv

variable {I : Ideal R} (hI : I.FG)
  {Hₛ : Type*} [AddCommMonoid Hₛ] [Module R Hₛ] [Module Rₛ Hₛ] [IsScalarTower R Rₛ Hₛ]
  (g : ((R ⧸ I) →ₗ[R] M) →ₗ[R] Hₛ) [IsLocalizedModule S g]

/-- **Rotman's localization of `Hom_R(R ⧸ I, M)` for finitely generated `I` (Rotman 2009).**
When `I : Ideal R` is finitely generated (`hI : I.FG`), `f : M →ₗ[R] Mₛ` is a module localization at
`S`, and `g : ((R ⧸ I) →ₗ[R] M) →ₗ[R] Hₛ` is a module localization at `S` into an `Rₛ`-module `Hₛ`,
there is a canonical `Rₛ`-linear isomorphism
`Hₛ ≃ₗ[Rₛ] ((Rₛ ⧸ I.map (algebraMap R Rₛ)) →ₗ[Rₛ] Mₛ)`. -/
def localizedQuotientHomEquiv :
    Hₛ ≃ₗ[Rₛ] ((Rₛ ⧸ I.map (algebraMap R Rₛ)) →ₗ[Rₛ] Mₛ) :=
  localizedTorsionBySetEquiv S Rₛ f hI
      (g ∘ₗ (I.quotientLinearMapEquivTorsionBySet M).symm.toLinearMap) ≪≫ₗ
    ((I.map (algebraMap R Rₛ)).quotientLinearMapEquivTorsionBySet Mₛ).symm

/-- Explicit definition of `IsLocalizedModule.localizedQuotientHomEquiv`. -/
theorem localizedQuotientHomEquiv_def :
    localizedQuotientHomEquiv S Rₛ f hI g =
      (localizedTorsionBySetEquiv S Rₛ f hI
          (g ∘ₗ (I.quotientLinearMapEquivTorsionBySet M).symm.toLinearMap) ≪≫ₗ
        ((I.map (algebraMap R Rₛ)).quotientLinearMapEquivTorsionBySet Mₛ).symm) := by rfl

/-- Evaluation of `IsLocalizedModule.localizedQuotientHomEquiv` on a fraction `φ / s` at a quotient
class `(r / t) + I Rₛ`. -/
@[simp, grind =]
theorem localizedQuotientHomEquiv_mk'_apply_mk (φ : (R ⧸ I) →ₗ[R] M) (s : S) (r : R) (t : S) :
    localizedQuotientHomEquiv S Rₛ f hI g (IsLocalizedModule.mk' g φ s)
        (Ideal.Quotient.mk (I.map (algebraMap R Rₛ)) (IsLocalization.mk' Rₛ r t)) =
      IsLocalizedModule.mk' f (φ (Ideal.Quotient.mk I r)) (t * s) := by
  rw [mk'_comp_symm S Rₛ g (I.quotientLinearMapEquivTorsionBySet M),
    localizedQuotientHomEquiv_def, LinearEquiv.trans_apply,
    Ideal.quotientLinearMapEquivTorsionBySet_symm_apply_mk,
    coe_localizedTorsionBySetEquiv_mk', Ideal.coe_quotientLinearMapEquivTorsionBySet_apply,
    IsLocalizedModule.mk'_smul_mk', φ.apply_quotient_mk_eq_smul_apply_one]

/-- Evaluation of `IsLocalizedModule.localizedQuotientHomEquiv` on `φ / s` at `1`. -/
@[simp]
theorem localizedQuotientHomEquiv_mk'_apply_one (φ : (R ⧸ I) →ₗ[R] M) (s : S) :
    localizedQuotientHomEquiv S Rₛ f hI g (IsLocalizedModule.mk' g φ s) 1 =
      IsLocalizedModule.mk' f (φ 1) s := by
  have h1 : (1 : Rₛ ⧸ I.map (algebraMap R Rₛ)) =
      Ideal.Quotient.mk (I.map (algebraMap R Rₛ)) (IsLocalization.mk' Rₛ 1 (1 : S)) := by
    rw [IsLocalization.mk'_one, map_one, map_one]
  rw [h1, localizedQuotientHomEquiv_mk'_apply_mk, map_one, one_mul]

end QuotientHomEquiv

end IsLocalizedModule

end SubmoduleTorsion

namespace LocalizedModule

/-- Canonical `Localization S`-linear isomorphism
`LocalizedModule S (Submodule.torsionBySet R M I) ≃ₗ[Localization S]
  Submodule.torsionBySet (Localization S) (LocalizedModule S M)
    (I.map (algebraMap R (Localization S)))` for finitely generated `I`. -/
def torsionBySetEquiv (M : Type*) [AddCommGroup M] [Module R M] {I : Ideal R} (hI : I.FG) :
    LocalizedModule S (Submodule.torsionBySet R M I) ≃ₗ[Localization S]
      Submodule.torsionBySet (Localization S) (LocalizedModule S M)
        (I.map (algebraMap R (Localization S))) :=
  IsLocalizedModule.localizedTorsionBySetEquiv S (Localization S)
    (LocalizedModule.mkLinearMap S M) hI
    (LocalizedModule.mkLinearMap S (Submodule.torsionBySet R M I))

/-- Explicit definition of `LocalizedModule.torsionBySetEquiv`. -/
theorem torsionBySetEquiv_def (M : Type*) [AddCommGroup M] [Module R M] {I : Ideal R}
    (hI : I.FG) :
    torsionBySetEquiv S M hI =
      IsLocalizedModule.localizedTorsionBySetEquiv S (Localization S)
        (LocalizedModule.mkLinearMap S M) hI
        (LocalizedModule.mkLinearMap S (Submodule.torsionBySet R M I)) := by rfl

/-- Underlying element of `LocalizedModule.torsionBySetEquiv` on a fraction. -/
@[simp, grind =]
theorem coe_torsionBySetEquiv_mk {M : Type*} [AddCommGroup M] [Module R M] {I : Ideal R}
    (hI : I.FG) (x : Submodule.torsionBySet R M I) (s : S) :
    (torsionBySetEquiv S M hI (LocalizedModule.mk x s) : LocalizedModule S M) =
      LocalizedModule.mk x.val s := by
  rw [torsionBySetEquiv_def, ← mkLinearMap_mk' S x s,
    IsLocalizedModule.coe_localizedTorsionBySetEquiv_mk', mkLinearMap_mk']

/-- Canonical `Localization S`-linear isomorphism
`LocalizedModule S ((R ⧸ I) →ₗ[R] M) ≃ₗ[Localization S]
  ((Localization S ⧸ I.map (algebraMap R (Localization S))) →ₗ[Localization S] LocalizedModule S M)`
for finitely generated `I`. -/
def quotientHomEquiv (M : Type*) [AddCommGroup M] [Module R M] {I : Ideal R} (hI : I.FG) :
    LocalizedModule S ((R ⧸ I) →ₗ[R] M) ≃ₗ[Localization S]
      ((Localization S ⧸ I.map (algebraMap R (Localization S))) →ₗ[Localization S]
        LocalizedModule S M) :=
  IsLocalizedModule.localizedQuotientHomEquiv S (Localization S)
    (LocalizedModule.mkLinearMap S M) hI
    (LocalizedModule.mkLinearMap S ((R ⧸ I) →ₗ[R] M))

/-- Explicit definition of `LocalizedModule.quotientHomEquiv`. -/
theorem quotientHomEquiv_def (M : Type*) [AddCommGroup M] [Module R M] {I : Ideal R}
    (hI : I.FG) :
    quotientHomEquiv S M hI =
      IsLocalizedModule.localizedQuotientHomEquiv S (Localization S)
        (LocalizedModule.mkLinearMap S M) hI
        (LocalizedModule.mkLinearMap S ((R ⧸ I) →ₗ[R] M)) := by rfl

/-- Evaluation of `LocalizedModule.quotientHomEquiv` on `φ / s` at
`(r / t) + I (Localization S)`. -/
@[simp, grind =]
theorem quotientHomEquiv_mk_apply_mk {M : Type*} [AddCommGroup M] [Module R M] {I : Ideal R}
    (hI : I.FG) (φ : (R ⧸ I) →ₗ[R] M) (s : S) (r : R) (t : S) :
    quotientHomEquiv S M hI (LocalizedModule.mk φ s)
        (Ideal.Quotient.mk (I.map (algebraMap R (Localization S))) (Localization.mk r t)) =
      LocalizedModule.mk (φ (Ideal.Quotient.mk I r)) (t * s) := by
  rw [quotientHomEquiv_def, Localization.mk_eq_mk', ← mkLinearMap_mk' S φ s,
    IsLocalizedModule.localizedQuotientHomEquiv_mk'_apply_mk, mkLinearMap_mk']

/-- Evaluation of `LocalizedModule.quotientHomEquiv` on `φ / s` at `1`. -/
@[simp]
theorem quotientHomEquiv_mk_apply_one {M : Type*} [AddCommGroup M] [Module R M] {I : Ideal R}
    (hI : I.FG) (φ : (R ⧸ I) →ₗ[R] M) (s : S) :
    quotientHomEquiv S M hI (LocalizedModule.mk φ s) 1 =
      LocalizedModule.mk (φ 1) s := by
  rw [quotientHomEquiv_def, ← mkLinearMap_mk' S φ s,
    IsLocalizedModule.localizedQuotientHomEquiv_mk'_apply_one, mkLinearMap_mk']

/-- Prime-localization specialization of `LocalizedModule.torsionBySetEquiv` at `P : Ideal R`
(`P.IsPrime`) for finitely generated `I`. -/
def torsionBySetEquivAtPrime (P : Ideal R) [P.IsPrime] (M : Type*) [AddCommGroup M] [Module R M]
    {I : Ideal R} (hI : I.FG) :
    LocalizedModule P.primeCompl (Submodule.torsionBySet R M I) ≃ₗ[Localization.AtPrime P]
      Submodule.torsionBySet (Localization.AtPrime P) (LocalizedModule P.primeCompl M)
        (I.map (algebraMap R (Localization.AtPrime P))) :=
  torsionBySetEquiv P.primeCompl M hI

/-- Explicit definition of `LocalizedModule.torsionBySetEquivAtPrime`. -/
theorem torsionBySetEquivAtPrime_def (P : Ideal R) [P.IsPrime] (M : Type*) [AddCommGroup M]
    [Module R M] {I : Ideal R} (hI : I.FG) :
    torsionBySetEquivAtPrime P M hI = torsionBySetEquiv P.primeCompl M hI := by rfl

/-- Underlying element of `LocalizedModule.torsionBySetEquivAtPrime` on a fraction. -/
@[simp, grind =]
theorem coe_torsionBySetEquivAtPrime_mk (P : Ideal R) [P.IsPrime] {M : Type*} [AddCommGroup M]
    [Module R M] {I : Ideal R} (hI : I.FG) (x : Submodule.torsionBySet R M I)
    (s : P.primeCompl) :
    (torsionBySetEquivAtPrime P M hI (LocalizedModule.mk x s) :
        LocalizedModule P.primeCompl M) =
      LocalizedModule.mk x.val s := by
  rw [torsionBySetEquivAtPrime_def, coe_torsionBySetEquiv_mk]

/-- Prime-localization specialization of `LocalizedModule.quotientHomEquiv` at `P : Ideal R`
(`P.IsPrime`) for finitely generated `I`, giving
`Hom_R(R ⧸ I, M)_P ≃ₗ[R_P] Hom_{R_P}(R_P ⧸ I_P, M_P)`. -/
def quotientHomEquivAtPrime (P : Ideal R) [P.IsPrime] (M : Type*) [AddCommGroup M] [Module R M]
    {I : Ideal R} (hI : I.FG) :
    LocalizedModule P.primeCompl ((R ⧸ I) →ₗ[R] M) ≃ₗ[Localization.AtPrime P]
      ((Localization.AtPrime P ⧸ I.map (algebraMap R (Localization.AtPrime P))) →ₗ[
        Localization.AtPrime P] LocalizedModule P.primeCompl M) :=
  quotientHomEquiv P.primeCompl M hI

/-- Explicit definition of `LocalizedModule.quotientHomEquivAtPrime`. -/
theorem quotientHomEquivAtPrime_def (P : Ideal R) [P.IsPrime] (M : Type*) [AddCommGroup M]
    [Module R M] {I : Ideal R} (hI : I.FG) :
    quotientHomEquivAtPrime P M hI = quotientHomEquiv P.primeCompl M hI := by rfl

/-- Evaluation of `LocalizedModule.quotientHomEquivAtPrime` on `φ / s` at
`(r / t) + I (Localization.AtPrime P)`. -/
@[simp, grind =]
theorem quotientHomEquivAtPrime_mk_apply_mk (P : Ideal R) [P.IsPrime] {M : Type*}
    [AddCommGroup M] [Module R M] {I : Ideal R} (hI : I.FG) (φ : (R ⧸ I) →ₗ[R] M)
    (s : P.primeCompl) (r : R) (t : P.primeCompl) :
    quotientHomEquivAtPrime P M hI (LocalizedModule.mk φ s)
        (Ideal.Quotient.mk (I.map (algebraMap R (Localization.AtPrime P)))
          (Localization.mk r t)) =
      LocalizedModule.mk (φ (Ideal.Quotient.mk I r)) (t * s) := by
  rw [quotientHomEquivAtPrime_def, quotientHomEquiv_mk_apply_mk]

/-- Evaluation of `LocalizedModule.quotientHomEquivAtPrime` on `φ / s` at `1`. -/
@[simp]
theorem quotientHomEquivAtPrime_mk_apply_one (P : Ideal R) [P.IsPrime] {M : Type*}
    [AddCommGroup M] [Module R M] {I : Ideal R} (hI : I.FG) (φ : (R ⧸ I) →ₗ[R] M)
    (s : P.primeCompl) :
    quotientHomEquivAtPrime P M hI (LocalizedModule.mk φ s) 1 =
      LocalizedModule.mk (φ 1) s := by
  rw [quotientHomEquivAtPrime_def, quotientHomEquiv_mk_apply_one]

end LocalizedModule

end RotmanHomLocalization

/-! ### 3. Sharpness Counterexample for Non-Finitely-Generated Ideals -/

namespace Module.HomLocalizationCounterexample

/-- The countable product ring `∏_{n : ℕ} 𝔽₂` used to witness sharpness of `I.FG` in Rotman's
localization theorem for ideal annihilators and `Hom_R(R ⧸ I, M)`. -/
abbrev SeqRing : Type := ℕ → ZMod 2

/-- The direct-sum ideal `⨁_{n : ℕ} 𝔽₂ ⊆ ∏_{n : ℕ} 𝔽₂` consisting of finitely supported
sequences. -/
def finitelySupportedIdeal : Ideal SeqRing where
  carrier := {a : SeqRing | (Function.support a).Finite}
  zero_mem' := by simp
  add_mem' {a b} ha hb := (ha.union hb).subset (Function.support_add a b)
  smul_mem' r {a} ha := ha.subset fun n hn ↦ by
    rw [Function.mem_support] at hn ⊢
    exact fun han ↦ hn (by simp [han])

/-- Membership criterion for `Module.HomLocalizationCounterexample.finitelySupportedIdeal`. -/
@[simp, grind =]
theorem mem_finitelySupportedIdeal_iff {a : SeqRing} :
    a ∈ finitelySupportedIdeal ↔ (Function.support a).Finite := by rfl

/-- The multiplicative submonoid of sequences in `ℕ → ZMod 2` eventually equal to `1`. -/
def eventuallyOneSubmonoid : Submonoid SeqRing where
  carrier := {u : SeqRing | ∃ N : ℕ, ∀ n ≥ N, u n = 1}
  one_mem' := ⟨0, fun _ _ ↦ rfl⟩
  mul_mem' := by
    rintro u v ⟨N₁, h₁⟩ ⟨N₂, h₂⟩
    refine ⟨max N₁ N₂, fun n hn ↦ ?_⟩
    simp [h₁ n (le_of_max_le_left hn), h₂ n (le_of_max_le_right hn)]

/-- Membership criterion for `Module.HomLocalizationCounterexample.eventuallyOneSubmonoid`. -/
@[simp, grind =]
theorem mem_eventuallyOneSubmonoid_iff {u : SeqRing} :
    u ∈ eventuallyOneSubmonoid ↔ ∃ N : ℕ, ∀ n ≥ N, u n = 1 := by rfl

private def basisVec (k : ℕ) : SeqRing :=
  fun n ↦ if n = k then 1 else 0

private lemma basisVec_mem_finitelySupportedIdeal (k : ℕ) :
    basisVec k ∈ finitelySupportedIdeal := by
  rw [mem_finitelySupportedIdeal_iff]
  refine (Set.finite_singleton k).subset fun n hn ↦ ?_
  rw [Function.mem_support] at hn
  rw [Set.mem_singleton_iff]
  by_contra hnk
  exact hn (ite_eq_right_iff.mpr fun h ↦ absurd h hnk)

/-- **Non-finite generation of the finitely supported ideal.** The ideal `finitelySupportedIdeal` in
`ℕ → ZMod 2` is not finitely generated. -/
theorem not_fg_finitelySupportedIdeal : ¬ finitelySupportedIdeal.FG := by
  rintro ⟨s, hs⟩
  have hfin : (⋃ g ∈ (s : Set SeqRing), Function.support g).Finite :=
    s.finite_toSet.biUnion fun g hg ↦ by
      have hmem : g ∈ finitelySupportedIdeal := hs ▸ Submodule.subset_span hg
      exact hmem
  obtain ⟨B, hB⟩ := hfin.bddAbove
  have hb : basisVec (B + 1) ∈ Ideal.span (s : Set SeqRing) := by
    rw [hs]
    exact basisVec_mem_finitelySupportedIdeal (B + 1)
  have hvanish : ∀ x ∈ Ideal.span (s : Set SeqRing), x (B + 1) = 0 := by
    intro x hx
    induction hx using Submodule.span_induction with
    | mem g hg =>
      by_contra hne
      have hle : B + 1 ≤ B := hB (Set.mem_biUnion hg hne)
      omega
    | zero => rfl
    | add c d _ _ hc hd => simp [hc, hd]
    | smul r c _ hc => simp [hc]
  have h10 : (1 : ZMod 2) = 0 := by
    simpa [basisVec] using hvanish (basisVec (B + 1)) hb
  exact one_ne_zero h10

/-- The annihilator `(0 :_R I)` of `finitelySupportedIdeal` in `SeqRing` is `⊥`. -/
theorem torsionBySet_eq_bot :
    Submodule.torsionBySet SeqRing SeqRing finitelySupportedIdeal = ⊥ := by
  rw [eq_bot_iff]
  intro x hx
  rw [Submodule.mem_bot]
  ext k
  have hk := (Submodule.mem_torsionBySet_iff _ _).mp hx
    ⟨basisVec k, basisVec_mem_finitelySupportedIdeal k⟩
  simpa [basisVec] using congrFun hk k

private abbrev LocSeqRing : Type := Localization eventuallyOneSubmonoid

/-- The localized ring `Localization eventuallyOneSubmonoid` is nontrivial because `0` is not
eventually `1`. -/
theorem nontrivial_localization : Nontrivial (Localization eventuallyOneSubmonoid) :=
  ⟨⟨0, 1, fun h01 ↦ by
    rw [← map_zero (algebraMap SeqRing LocSeqRing), ← map_one (algebraMap SeqRing LocSeqRing),
      IsLocalization.eq_iff_exists eventuallyOneSubmonoid] at h01
    obtain ⟨⟨c, N, hN⟩, hc⟩ := h01
    have hN1 := congrFun hc N
    simp [hN N le_rfl] at hN1⟩⟩

/-- Every element of `finitelySupportedIdeal` is killed by an element of `eventuallyOneSubmonoid`,
so the extended ideal `finitelySupportedIdeal.map (algebraMap _ _)` in the localized ring is `⊥`. -/
theorem map_finitelySupportedIdeal_eq_bot :
    finitelySupportedIdeal.map
        (algebraMap SeqRing (Localization eventuallyOneSubmonoid)) = ⊥ := by
  rw [eq_bot_iff, Ideal.map_le_iff_le_comap]
  intro a ha
  obtain ⟨B, hB⟩ := ha.bddAbove
  let u : SeqRing := fun n ↦ if n ≤ B then 0 else 1
  have hu : u ∈ eventuallyOneSubmonoid :=
    ⟨B + 1, fun n hn ↦ ite_eq_right_iff.mpr (by omega)⟩
  have hua : u * a = 0 := by
    ext n
    by_cases hn : n ≤ B
    · simp [u, hn]
    · have han : a n = 0 := by by_contra hne; exact hn (hB hne)
      simp [u, hn, han]
  exact (IsLocalization.map_eq_zero_iff eventuallyOneSubmonoid _ a).mpr ⟨⟨u, hu⟩, hua⟩

/-- Consequently, `LocalizedModule S ((R ⧸ I) →ₗ[R] R)` is a subsingleton. -/
theorem subsingleton_localized_quotientHom :
    Subsingleton
      (LocalizedModule eventuallyOneSubmonoid
        ((SeqRing ⧸ finitelySupportedIdeal) →ₗ[SeqRing] SeqRing)) := by
  have : Subsingleton (Submodule.torsionBySet SeqRing SeqRing finitelySupportedIdeal) := by
    rw [torsionBySet_eq_bot]; infer_instance
  have := (finitelySupportedIdeal.quotientLinearMapEquivTorsionBySet SeqRing).toEquiv.subsingleton
  infer_instance

/-- By contrast, `Hom_{S⁻¹R}(S⁻¹R ⧸ S⁻¹I, S⁻¹R)` is nontrivial because `S⁻¹I = ⊥` and `S⁻¹R` is
nontrivial. -/
theorem nontrivial_localizedRing_quotientHom :
    Nontrivial
      ((Localization eventuallyOneSubmonoid ⧸
          finitelySupportedIdeal.map (algebraMap SeqRing (Localization eventuallyOneSubmonoid))) →ₗ[
        Localization eventuallyOneSubmonoid] Localization eventuallyOneSubmonoid) := by
  have : Nontrivial LocSeqRing := nontrivial_localization
  have htop : Submodule.torsionBySet LocSeqRing LocSeqRing
      (finitelySupportedIdeal.map (algebraMap SeqRing LocSeqRing)) = ⊤ :=
    eq_top_iff.mpr fun x _ ↦ (Submodule.mem_torsionBySet_iff _ _).mpr fun ⟨b, hb⟩ ↦ by
      have hb0 : b = 0 := by
        rwa [SetLike.mem_coe, map_finitelySupportedIdeal_eq_bot, Submodule.mem_bot] at hb
      change b • x = 0; rw [smul_eq_mul, hb0, zero_mul]
  have : Nontrivial (Submodule.torsionBySet LocSeqRing LocSeqRing
      (finitelySupportedIdeal.map (algebraMap SeqRing LocSeqRing))) :=
    (LinearEquiv.ofTop _ htop).toEquiv.nontrivial
  exact ((finitelySupportedIdeal.map
      (algebraMap SeqRing LocSeqRing)).quotientLinearMapEquivTorsionBySet
    LocSeqRing).toEquiv.nontrivial

/-- **Failure of Rotman's Hom-localization isomorphism without finite generation of `I`.** There is
no `Localization S`-linear equivalence between `LocalizedModule S ((R ⧸ I) →ₗ[R] R)` and
`(Localization S ⧸ I.map (algebraMap R (Localization S))) →ₗ[Localization S] Localization S`. -/
theorem isEmpty_localized_quotientHom_linearEquiv :
    IsEmpty
      (LocalizedModule eventuallyOneSubmonoid
          ((SeqRing ⧸ finitelySupportedIdeal) →ₗ[SeqRing] SeqRing) ≃ₗ[
            Localization eventuallyOneSubmonoid]
        ((Localization eventuallyOneSubmonoid ⧸
            finitelySupportedIdeal.map
              (algebraMap SeqRing (Localization eventuallyOneSubmonoid))) →ₗ[
          Localization eventuallyOneSubmonoid] Localization eventuallyOneSubmonoid)) :=
  ⟨fun e ↦ by
    have := subsingleton_localized_quotientHom
    have := nontrivial_localizedRing_quotientHom
    have := e.toEquiv.nontrivial
    exact false_of_nontrivial_of_subsingleton
      (LocalizedModule eventuallyOneSubmonoid
        ((SeqRing ⧸ finitelySupportedIdeal) →ₗ[SeqRing] SeqRing))⟩

end Module.HomLocalizationCounterexample
