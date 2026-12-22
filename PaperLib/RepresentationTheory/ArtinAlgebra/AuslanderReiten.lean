/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The PaperLib contributors
-/
module

public import Mathlib.Algebra.Category.FGModuleCat.Abelian
public import Mathlib.Algebra.Category.ModuleCat.EnoughInjectives
public import TauCeti.Algebra.Category.ModuleCat.Algebra
public import TauCeti.Algebra.Category.ModuleCat.HomCocycle
public import TauCeti.Algebra.Category.ModuleCat.Indecomposable
public import TauCeti.Algebra.Module.AuslanderReiten.FinitePresentation
public import TauCeti.Algebra.Module.Projective.FinitePresentation
public import TauCeti.CategoryTheory.AlmostSplit.Sequence
public import TauCeti.CategoryTheory.Exact.Stable.Injective
public import TauCeti.LinearAlgebra.TensorProduct.Balanced.DualHom
public import TauCeti.RingTheory.MatlisDuality.ArtinAlgebra

import Mathlib.RingTheory.ZMod.LocalRing
import TauCeti.Algebra.Category.FGModuleCat.AlmostSplit.Basic
import TauCeti.Algebra.Category.FGModuleCat.AlmostSplit.Duality
import TauCeti.Algebra.Category.FGModuleCat.AlmostSplit.Functor
import TauCeti.Algebra.Category.FGModuleCat.AlmostSplit.Irreducible
import TauCeti.Algebra.Category.FGModuleCat.AlmostSplit.Sequence
import TauCeti.Algebra.Category.FGModuleCat.AlmostSplit.SourceSink
import TauCeti.Algebra.Category.FGModuleCat.Basic
import TauCeti.Algebra.Category.FGModuleCat.KrullSchmidt
import TauCeti.Algebra.Homology.Ext.Realization
import TauCeti.Algebra.Module.AuslanderReiten.Indecomposable
import TauCeti.Algebra.Module.MinimalProjectivePresentation.Finite
import TauCeti.CategoryTheory.AlmostSplit.Ext
import TauCeti.CategoryTheory.AlmostSplit.Minimal
import TauCeti.CategoryTheory.Functor.RingEquivEnd
import TauCeti.LinearAlgebra.Submodule.Quotient
import TauCeti.RingTheory.Artinian.FiniteLength
import TauCeti.RingTheory.Noetherian.LinearMap

/-!
# Auslander–Reiten duality and almost-split sequences over Artin algebras

Let `R` be a commutative Artinian ring, `ι : R ⧸ Ring.jacobson R →ₗ[R] E` an injective hull,
and `A` an Artin `R`-algebra (`[Ring A] [Algebra R A] [Module.Finite R A]`). This file generalizes
`TauCeti`'s Auslander–Reiten duality and existence of almost-split sequences from
finite-dimensional algebras over a field to arbitrary Artin `R`-algebras via `TauCeti.MatlisDual`.

## Main declarations

* `matlisNakayamaHomEquiv`: natural `R`-linear equivalence
  `(N →ₗ[A] MatlisDual R E (Module.Dual A P)) ≃ₗ[R] MatlisDual R E (P →ₗ[A] N)` with
  dual-basis formula `matlisNakayamaHomEquiv_apply_of_dualBasis` and naturality in `P` and `N`.
* `MatlisARTranslate`, `matlisARTranslateToNakayama`, `matlisARCocyclePairing`: the Matlis
  translate `D_R Tr f` and its natural cocycle pairing, with surjectivity and injective-stable
  kernel characterization.
* `matlisARExtEquiv`: Auslander–Reiten duality
  `Hom(F N, F (D_R Tr f)) ≃ₗ[R] D_R Ext¹_A(coker f, N)` with naturality.
* `exists_matlisARExt_of_functional`, `exists_matlisARFunctional`: explicit functional realization
  of the almost-split extension class in `Ext¹_A(coker f, D_R Tr f)`.
* `isIndecomposable_matlisARTranslate`, `not_injective_matlisARTranslate`: indecomposability and
  non-injectivity of `D_R Tr f` for a finite minimal projective presentation of an indecomposable
  non-projective module.
* `exists_isAlmostSplit_of_not_projective`: existence of almost-split sequences in `ModuleCat A`
  (see also `TauCeti`'s `FGModuleCat.exists_right_minimal_isRightAlmostSplit` for sink maps in
  `FGModuleCat A`).
-/

public section

noncomputable section

namespace TauCeti.ArtinAlgebra

open CategoryTheory CategoryTheory.Abelian MulOpposite TauCeti TauCeti.MatlisDual
open scoped ModuleCat.Algebra

universe u

/-! ### 1. Matlis Nakayama Hom equivalence -/

section Nakayama

variable (R : Type u) [CommRing R] (E : Type u) [AddCommGroup E] [Module R E]
  (A : Type u) [Ring A] [Algebra R A]

/-- The covariant Matlis Nakayama map `D_R Hom_A(P, A) →ₗ[A] D_R Hom_A(Q, A)` induced by
`f : P →ₗ[A] Q`. -/
def matlisNakayamaMap {P Q : Type u} [AddCommMonoid P] [Module A P]
    [AddCommMonoid Q] [Module A Q] (f : P →ₗ[A] Q) :
    MatlisDual R E (Module.Dual A P) →ₗ[A] MatlisDual R E (Module.Dual A Q) :=
  MatlisDual.mapOp (f.lcomp Aᵐᵒᵖ A)

@[simp]
theorem matlisNakayamaMap_apply {P Q : Type u} [AddCommMonoid P] [Module A P]
    [AddCommMonoid Q] [Module A Q] (f : P →ₗ[A] Q)
    (φ : MatlisDual R E (Module.Dual A P)) (ψ : Module.Dual A Q) :
    equivLinearMap R E (Module.Dual A Q) (matlisNakayamaMap R E A f φ) ψ =
      equivLinearMap R E (Module.Dual A P) φ (ψ.comp f) :=
  MatlisDual.mapOp_apply (f.lcomp Aᵐᵒᵖ A) φ ψ

private def matlisTensorDualEquiv (P N : Type u) [AddCommMonoid P] [Module A P]
    [AddCommGroup N] [Module A N] [Module R N] [IsScalarTower R A N] :
    (N →ₗ[A] MatlisDual R E (Module.Dual A P)) ≃ₗ[R]
      MatlisDual R E (BalancedTensorProduct R A (Module.Dual A P) N) where
  toFun g := (equivLinearMap R E _).symm <| BalancedTensorProduct.lift
    { toFun := fun ψ ↦
        { toFun := fun n ↦ equivLinearMap R E (Module.Dual A P) (g n) ψ
          map_add' := fun _ _ ↦ by simp
          map_smul' := fun _ _ ↦ by simp }
      map_add' := fun _ _ ↦ by ext; simp
      map_smul' := fun _ _ ↦ by ext; simp }
    (fun _ _ _ ↦ by simp [MatlisDual.smul_apply])
  invFun χ :=
    { toFun := fun n ↦ (equivLinearMap R E (Module.Dual A P)).symm
        { toFun := fun ψ ↦ equivLinearMap R E _ χ (BalancedTensorProduct.tmul R A ψ n)
          map_add' := fun _ _ ↦ by simp [BalancedTensorProduct.add_tmul]
          map_smul' := fun _ _ ↦ by simp }
      map_add' := fun _ _ ↦ by ext; simp [BalancedTensorProduct.tmul_add]
      map_smul' := fun _ _ ↦ by ext; simp [MatlisDual.smul_apply, BalancedTensorProduct.balance] }
  left_inv _ := by ext; simp
  right_inv _ := by
    apply (equivLinearMap R E _).injective; apply BalancedTensorProduct.hom_ext; intro _ _; simp
  map_add' _ _ := by
    apply (equivLinearMap R E _).injective; apply BalancedTensorProduct.hom_ext; intro _ _; simp
  map_smul' _ _ := by
    apply (equivLinearMap R E _).injective; apply BalancedTensorProduct.hom_ext; intro _ _; simp

/-- For a finite projective left `A`-module `P` and an `A`-module `N`, the Matlis Nakayama Hom
equivalence identifies `Hom_A(N, D_R Hom_A(P, A))` with `D_R Hom_A(P, N)` as `R`-modules. -/
def matlisNakayamaHomEquiv (P N : Type u) [AddCommMonoid P] [Module A P]
    [Module.Finite A P] [Module.Projective A P]
    [AddCommGroup N] [Module A N] [Module R N] [IsScalarTower R A N] :
    (N →ₗ[A] MatlisDual R E (Module.Dual A P)) ≃ₗ[R] MatlisDual R E (P →ₗ[A] N) :=
  (matlisTensorDualEquiv R E A P N).trans
    ((equivLinearMap R E _).trans
      (((balancedDualTensorHomEquiv R A P N).arrowCongr (LinearEquiv.refl R E)).trans
        (equivLinearMap R E _).symm))

/-- Forward evaluation of `matlisNakayamaHomEquiv` on an elementary map `x ↦ ψ x • n`. -/
@[simp]
theorem matlisNakayamaHomEquiv_apply_tmul (P N : Type u) [AddCommMonoid P] [Module A P]
    [Module.Finite A P] [Module.Projective A P]
    [AddCommGroup N] [Module A N] [Module R N] [IsScalarTower R A N]
    (g : N →ₗ[A] MatlisDual R E (Module.Dual A P)) (ψ : Module.Dual A P) (n : N) :
    equivLinearMap R E (P →ₗ[A] N) (matlisNakayamaHomEquiv R E A P N g)
        (balancedDualTensorHom R A P N (BalancedTensorProduct.tmul R A ψ n)) =
      equivLinearMap R E (Module.Dual A P) (g n) ψ := by
  simp [matlisNakayamaHomEquiv, matlisTensorDualEquiv]

/-- Inverse evaluation of `matlisNakayamaHomEquiv` at `n : N` and `ψ : Module.Dual A P`. -/
@[simp]
theorem matlisNakayamaHomEquiv_symm_apply (P N : Type u) [AddCommMonoid P] [Module A P]
    [Module.Finite A P] [Module.Projective A P]
    [AddCommGroup N] [Module A N] [Module R N] [IsScalarTower R A N]
    (χ : MatlisDual R E (P →ₗ[A] N)) (n : N) (ψ : Module.Dual A P) :
    equivLinearMap R E (Module.Dual A P) ((matlisNakayamaHomEquiv R E A P N).symm χ n) ψ =
      equivLinearMap R E (P →ₗ[A] N) χ
        (balancedDualTensorHom R A P N (BalancedTensorProduct.tmul R A ψ n)) := by
  simpa only [matlisNakayamaHomEquiv_apply_tmul] using
    congrArg (fun ξ ↦ equivLinearMap R E (P →ₗ[A] N) ξ
      (balancedDualTensorHom R A P N (BalancedTensorProduct.tmul R A ψ n)))
      ((matlisNakayamaHomEquiv R E A P N).apply_symm_apply χ)

/-- Explicit evaluation formula for `matlisNakayamaHomEquiv` in terms of any finite dual basis
`{b_i}, {φ_i}` of `P` satisfying `∑ i, φ i x • b i = x`. -/
theorem matlisNakayamaHomEquiv_apply_of_dualBasis {P N : Type u} [AddCommMonoid P] [Module A P]
    [Module.Finite A P] [Module.Projective A P]
    [AddCommGroup N] [Module A N] [Module R N] [IsScalarTower R A N]
    {ι : Type*} [Fintype ι] (b : ι → P) (φ : ι → Module.Dual A P)
    (hsum : ∀ x : P, ∑ i, φ i x • b i = x)
    (g : N →ₗ[A] MatlisDual R E (Module.Dual A P)) (h : P →ₗ[A] N) :
    equivLinearMap R E (P →ₗ[A] N) (matlisNakayamaHomEquiv R E A P N g) h =
      ∑ i, equivLinearMap R E (Module.Dual A P) (g (h (b i))) (φ i) := by
  have hh : h = ∑ i, balancedDualTensorHom R A P N
      (BalancedTensorProduct.tmul R A (φ i) (h (b i))) := by
    ext x; simp only [LinearMap.sum_apply, balancedDualTensorHom_tmul]
    simpa [map_sum, map_smul] using (congrArg h (hsum x)).symm
  conv_lhs => rw [hh]
  simp only [map_sum, matlisNakayamaHomEquiv_apply_tmul]

/-- Naturality of `matlisNakayamaHomEquiv` in the projective module `P`: postcomposition by
`matlisNakayamaMap R E A f` corresponds to precomposition by `f.lcomp R N`. -/
theorem matlisNakayamaHomEquiv_comp_matlisNakayamaMap {P Q N : Type u}
    [AddCommMonoid P] [Module A P] [Module.Finite A P] [Module.Projective A P]
    [AddCommMonoid Q] [Module A Q] [Module.Finite A Q] [Module.Projective A Q]
    [AddCommGroup N] [Module A N] [Module R N] [IsScalarTower R A N]
    (f : P →ₗ[A] Q) (g : N →ₗ[A] MatlisDual R E (Module.Dual A P)) (h : Q →ₗ[A] N) :
    equivLinearMap R E (Q →ₗ[A] N)
        (matlisNakayamaHomEquiv R E A Q N ((matlisNakayamaMap R E A f).comp g)) h =
      equivLinearMap R E (P →ₗ[A] N) (matlisNakayamaHomEquiv R E A P N g) (h.comp f) := by
  obtain ⟨z, rfl⟩ := (balancedDualTensorHomEquiv R A Q N).surjective h
  induction z using BalancedTensorProduct.induction_on with
  | ht ψ n =>
    have hcomp : (balancedDualTensorHom R A Q N (BalancedTensorProduct.tmul R A ψ n)).comp f =
        balancedDualTensorHom R A P N (BalancedTensorProduct.tmul R A (ψ.comp f) n) := by
      ext x; simp
    rw [balancedDualTensorHomEquiv_apply, hcomp, matlisNakayamaHomEquiv_apply_tmul,
      matlisNakayamaHomEquiv_apply_tmul, LinearMap.comp_apply, matlisNakayamaMap_apply]
  | ha _ _ hz₁ hz₂ =>
    simp only [map_add, LinearMap.add_comp] at hz₁ hz₂ ⊢; rw [hz₁, hz₂]

/-- Naturality of `matlisNakayamaHomEquiv` in the coefficient module `N`: precomposition by
`g : N →ₗ[A] N'` corresponds to postcomposition on `P →ₗ[A] N`. -/
theorem matlisNakayamaHomEquiv_comp_right {P N N' : Type u}
    [AddCommMonoid P] [Module A P] [Module.Finite A P] [Module.Projective A P]
    [AddCommGroup N] [Module A N] [Module R N] [IsScalarTower R A N]
    [AddCommGroup N'] [Module A N'] [Module R N'] [IsScalarTower R A N']
    (g : N →ₗ[A] N') (u : N' →ₗ[A] MatlisDual R E (Module.Dual A P)) (h : P →ₗ[A] N) :
    equivLinearMap R E (P →ₗ[A] N) (matlisNakayamaHomEquiv R E A P N (u.comp g)) h =
      equivLinearMap R E (P →ₗ[A] N') (matlisNakayamaHomEquiv R E A P N' u) (g.comp h) := by
  obtain ⟨z, rfl⟩ := (balancedDualTensorHomEquiv R A P N).surjective h
  induction z using BalancedTensorProduct.induction_on with
  | ht ψ n =>
    have hcomp : g.comp (balancedDualTensorHom R A P N (BalancedTensorProduct.tmul R A ψ n)) =
        balancedDualTensorHom R A P N' (BalancedTensorProduct.tmul R A ψ (g n)) := by
      ext x; simp
    rw [balancedDualTensorHomEquiv_apply, hcomp, matlisNakayamaHomEquiv_apply_tmul,
      matlisNakayamaHomEquiv_apply_tmul, LinearMap.comp_apply]
  | ha _ _ hz₁ hz₂ =>
    simp only [map_add, LinearMap.comp_add] at hz₁ hz₂ ⊢; rw [hz₁, hz₂]

end Nakayama

/-! ### 2. Matlis Auslander–Reiten translate and cocycle pairing -/

section TranslateAndPairing

variable (R : Type u) [CommRing R] (E : Type u) [AddCommGroup E] [Module R E]
  {A : Type u} [Ring A] [Algebra R A]
  {P₀ P₁ : Type u} [AddCommGroup P₀] [Module A P₀] [AddCommGroup P₁] [Module A P₁]

/-- The **Matlis Auslander–Reiten translate** `D_R Tr(f) = Hom_R(Tr(f), E)` attached to a linear
map `f : P₁ →ₗ[A] P₀`. -/
abbrev MatlisARTranslate (f : P₁ →ₗ[A] P₀) : Type u :=
  MatlisDual R E (AuslanderReitenTranspose f)

/-- Canonical `A`-linear embedding `MatlisARTranslate R E f →ₗ[A] D_R Hom_A(P₁, A)` obtained
by dualizing the quotient map `Hom_A(P₁, A) ↠ Tr(f)`. -/
def matlisARTranslateToNakayama (f : P₁ →ₗ[A] P₀) :
    MatlisARTranslate R E f →ₗ[A] MatlisDual R E (Module.Dual A P₁) :=
  MatlisDual.mapOp (AuslanderReitenTranspose.mk f)

@[simp]
theorem matlisARTranslateToNakayama_apply (f : P₁ →ₗ[A] P₀)
    (φ : MatlisARTranslate R E f) (ψ : Module.Dual A P₁) :
    equivLinearMap R E (Module.Dual A P₁) (matlisARTranslateToNakayama R E f φ) ψ =
      equivLinearMap R E (AuslanderReitenTranspose f) φ (AuslanderReitenTranspose.mk f ψ) :=
  MatlisDual.mapOp_apply (AuslanderReitenTranspose.mk f) φ ψ

/-- Dualizing the transpose quotient is injective. -/
theorem matlisARTranslateToNakayama_injective (f : P₁ →ₗ[A] P₀) :
    Function.Injective (matlisARTranslateToNakayama R E f) := by
  intro φ₁ φ₂ h; ext x
  obtain ⟨ψ, rfl⟩ := AuslanderReitenTranspose.mk_surjective f x
  simpa only [matlisARTranslateToNakayama_apply] using
    congrArg (fun χ ↦ equivLinearMap R E (Module.Dual A P₁) χ ψ) h

/-- Exactness of `0 → D_R Tr(f) → D_R Hom_A(P₁, A) → D_R Hom_A(P₀, A)`. -/
theorem exact_matlisARTranslateToNakayama_matlisNakayamaMap (f : P₁ →ₗ[A] P₀) :
    Function.Exact (matlisARTranslateToNakayama R E f) (matlisNakayamaMap R E A f) := by
  intro φ; constructor
  · intro hφ
    let qR := (AuslanderReitenTranspose.mk f).restrictScalars R
    have hker :
        LinearMap.ker qR ≤ LinearMap.ker (equivLinearMap R E (Module.Dual A P₁) φ) := by
      intro ψ hψ
      obtain ⟨ξ, rfl⟩ :=
        (AuslanderReitenTranspose.mk_eq_zero_iff f ψ).mp (LinearMap.mem_ker.mp hψ)
      rw [LinearMap.mem_ker]; simpa [matlisNakayamaMap_apply, LinearMap.lcomp_apply'] using
        congrArg (fun χ ↦ equivLinearMap R E (Module.Dual A P₀) χ ξ) hφ
    let eQ := qR.quotKerEquivOfSurjective (AuslanderReitenTranspose.mk_surjective f)
    refine ⟨(equivLinearMap R E _).symm
      (((LinearMap.ker qR).liftQ (equivLinearMap R E (Module.Dual A P₁) φ) hker).comp
        eQ.symm.toLinearMap), ?_⟩
    ext ψ
    have hq : eQ ((LinearMap.ker qR).mkQ ψ) = AuslanderReitenTranspose.mk f ψ :=
      LinearMap.quotKerEquivOfSurjective_apply_mk qR (AuslanderReitenTranspose.mk_surjective f) ψ
    rw [matlisARTranslateToNakayama_apply, ← hq]; simp [eQ]
  · rintro ⟨χ, rfl⟩; ext ψ
    simp only [matlisNakayamaMap_apply, matlisARTranslateToNakayama_apply, map_zero,
      LinearMap.zero_apply]
    simpa only [LinearMap.lcomp_apply', map_zero] using
      congrArg (equivLinearMap R E (AuslanderReitenTranspose f) χ)
        (AuslanderReitenTranspose.mk_lcomp f ψ)

/-- Canonical `A`-linear equivalence `MatlisARTranslate R E f ≃ₗ[A] ker (matlisNakayamaMap f)`.
-/
def matlisARTranslateEquivKerNakayama (f : P₁ →ₗ[A] P₀) :
    MatlisARTranslate R E f ≃ₗ[A] LinearMap.ker (matlisNakayamaMap R E A f) :=
  LinearEquiv.ofBijective
    ((matlisARTranslateToNakayama R E f).codRestrict _ fun φ ↦
      LinearMap.mem_ker.mpr
        ((exact_matlisARTranslateToNakayama_matlisNakayamaMap R E f).apply_apply_eq_zero φ))
    ⟨fun _ _ h ↦ matlisARTranslateToNakayama_injective R E f (congrArg Subtype.val h),
      fun φ ↦ by
        obtain ⟨χ, hχ⟩ :=
          (exact_matlisARTranslateToNakayama_matlisNakayamaMap R E f φ.val).mp
            (LinearMap.mem_ker.mp φ.property)
        exact ⟨χ, Subtype.ext hχ⟩⟩

@[simp]
theorem matlisARTranslateEquivKerNakayama_apply_val (f : P₁ →ₗ[A] P₀)
    (φ : MatlisARTranslate R E f) :
    (matlisARTranslateEquivKerNakayama R E f φ).val = matlisARTranslateToNakayama R E f φ := by
  change ((matlisARTranslateToNakayama R E f).codRestrict _ _ φ).val = _
  rfl

private theorem matlisNakayamaMap_comp_translateToNakayama (f : P₁ →ₗ[A] P₀) {N : Type u}
    [AddCommGroup N] [Module A N] (g : N →ₗ[A] MatlisARTranslate R E f) :
    (matlisNakayamaMap R E A f).comp ((matlisARTranslateToNakayama R E f).comp g) = 0 := by
  ext n ψ
  exact congrArg (fun τ ↦ equivLinearMap R E (Module.Dual A P₀) τ ψ)
    ((exact_matlisARTranslateToNakayama_matlisNakayamaMap R E f).apply_apply_eq_zero (g n))

private def liftFromKerNakayama (f : P₁ →ₗ[A] P₀) {N : Type u} [AddCommGroup N] [Module A N]
    (H : N →ₗ[A] MatlisDual R E (Module.Dual A P₁))
    (hH : (matlisNakayamaMap R E A f).comp H = 0) :
    {g : N →ₗ[A] MatlisARTranslate R E f // (matlisARTranslateToNakayama R E f).comp g = H} :=
  ⟨(matlisARTranslateEquivKerNakayama R E f).symm.toLinearMap.comp
      (H.codRestrict _ fun n ↦ LinearMap.mem_ker.mpr (LinearMap.congr_fun hH n)), by
    ext n ξ
    exact congrArg (fun τ ↦ equivLinearMap R E (Module.Dual A P₁) τ ξ)
      (congrArg Subtype.val ((matlisARTranslateEquivKerNakayama R E f).apply_symm_apply
        ⟨H n, LinearMap.mem_ker.mpr (LinearMap.congr_fun hH n)⟩))⟩

variable [Module.Finite A P₀] [Module.Projective A P₀]
  [Module.Finite A P₁] [Module.Projective A P₁]

/-- The Matlis Auslander–Reiten cocycle pairing: sends `g : N →ₗ[A] D_R Tr(f)` to the
`R`-linear functional `HomCocycleQuotient f N →ₗ[R] E` obtained by restricting
`matlisNakayamaHomEquiv` to cocycles and descending modulo coboundaries. -/
def matlisARCocyclePairing (f : P₁ →ₗ[A] P₀) {N : Type u}
    [AddCommGroup N] [Module A N] [Module R N] [IsScalarTower R A N] :
    (N →ₗ[A] MatlisARTranslate R E f) →ₗ[R]
      MatlisDual R E (LinearMap.HomCocycleQuotient (k := R) f N) where
  toFun g := (equivLinearMap R E _).symm <| Submodule.liftQ _
    ((equivLinearMap R E (P₁ →ₗ[A] N)
      (matlisNakayamaHomEquiv R E A P₁ N ((matlisARTranslateToNakayama R E f).comp g))).comp
        (LinearMap.ker ((LinearMap.ker f).subtype.lcomp R N)).subtype)
    (by
      rintro h ⟨a, ha⟩
      simp only [LinearMap.mem_ker, LinearMap.comp_apply, Submodule.subtype_apply]
      have ha' : h.val = a.comp f := ha.symm
      rw [ha', ← matlisNakayamaHomEquiv_comp_matlisNakayamaMap R E A f,
        matlisNakayamaMap_comp_translateToNakayama R E f g, map_zero, map_zero,
        LinearMap.zero_apply])
  map_add' _ _ := by
    ext x; induction x using Submodule.Quotient.induction_on with | _ _ => simp [LinearMap.comp_add]
  map_smul' r g := by
    ext x; induction x using Submodule.Quotient.induction_on with
    | _ _ =>
      have hsmul : (matlisARTranslateToNakayama R E f).comp (r • g) =
          r • ((matlisARTranslateToNakayama R E f).comp g) := by
        ext n ψ; simp [LinearMap.smul_apply, map_smul]
      simp [hsmul]

/-- Evaluation of `matlisARCocyclePairing` on a cocycle class `⟦h⟧`. -/
@[simp]
theorem matlisARCocyclePairing_apply_mk (f : P₁ →ₗ[A] P₀) {N : Type u}
    [AddCommGroup N] [Module A N] [Module R N] [IsScalarTower R A N]
    (g : N →ₗ[A] MatlisARTranslate R E f)
    (h : LinearMap.ker ((LinearMap.ker f).subtype.lcomp R N)) :
    equivLinearMap R E _ (matlisARCocyclePairing R E f g) (Submodule.Quotient.mk h) =
      equivLinearMap R E (P₁ →ₗ[A] N)
        (matlisNakayamaHomEquiv R E A P₁ N
          ((matlisARTranslateToNakayama R E f).comp g)) h.val := by
  simp [matlisARCocyclePairing]

/-- Contravariant naturality of `matlisARCocyclePairing` in the coefficient module `N`. -/
theorem matlisARCocyclePairing_naturality (f : P₁ →ₗ[A] P₀) {N N' : Type u}
    [AddCommGroup N] [Module A N] [Module R N] [IsScalarTower R A N]
    [AddCommGroup N'] [Module A N'] [Module R N'] [IsScalarTower R A N']
    (g : N →ₗ[A] N') (u : N' →ₗ[A] MatlisARTranslate R E f)
    (x : LinearMap.HomCocycleQuotient (k := R) f N) :
    equivLinearMap R E _ (matlisARCocyclePairing R E f (u.comp g)) x =
      equivLinearMap R E _ (matlisARCocyclePairing R E f u)
        (LinearMap.homCocycleQuotientMap (k := R) f g x) := by
  induction x using Submodule.Quotient.induction_on with
  | _ h =>
    simp only [LinearMap.homCocycleQuotientMap_mk, matlisARCocyclePairing_apply_mk,
      ← LinearMap.comp_assoc]
    exact matlisNakayamaHomEquiv_comp_right R E A g
      ((matlisARTranslateToNakayama R E f).comp u) h.val

/-- Every `R`-linear functional `HomCocycleQuotient f N →ₗ[R] E` is realized by the Matlis
Auslander–Reiten cocycle pairing whenever `E` is an injective `R`-module. -/
theorem matlisARCocyclePairing_surjective [Module.Injective R E] (f : P₁ →ₗ[A] P₀)
    {N : Type u} [AddCommGroup N] [Module A N] [Module R N] [IsScalarTower R A N] :
    Function.Surjective (matlisARCocyclePairing R E f (N := N)) := by
  intro φ
  let Z := LinearMap.ker ((LinearMap.ker f).subtype.lcomp R N)
  let B := (LinearMap.range (f.lcomp R N)).comap Z.subtype
  let ψ : Z →ₗ[R] E := (equivLinearMap R E _ φ).comp B.mkQ
  obtain ⟨χ₀, hχ₀⟩ := Module.Injective.extension_property R E Z (P₁ →ₗ[A] N)
    Z.subtype Z.injective_subtype ψ
  let χ : MatlisDual R E (P₁ →ₗ[A] N) := (equivLinearMap R E _).symm χ₀
  let H := (matlisNakayamaHomEquiv R E A P₁ N).symm χ
  have hH : (matlisNakayamaMap R E A f).comp H = 0 := by
    apply (matlisNakayamaHomEquiv R E A P₀ N).injective
    rw [map_zero]; ext a; rw [matlisNakayamaHomEquiv_comp_matlisNakayamaMap]
    have hZ : a.comp f ∈ Z := by
      rw [LinearMap.mem_ker]; ext x; simp [LinearMap.lcomp_apply', LinearMap.mem_ker.mp x.property]
    have hval :
        equivLinearMap R E (P₁ →ₗ[A] N) (matlisNakayamaHomEquiv R E A P₁ N H) (a.comp f) =
          χ₀ (Z.subtype ⟨a.comp f, hZ⟩) := by simp [H, χ]
    rw [hval, ← LinearMap.comp_apply, hχ₀]
    simp [ψ, (Submodule.Quotient.mk_eq_zero B).mpr (⟨a, rfl⟩ : (⟨a.comp f, hZ⟩ : Z) ∈ B)]
  obtain ⟨g, hg⟩ := liftFromKerNakayama R E f H hH
  refine ⟨g, ?_⟩; ext x
  induction x using Submodule.Quotient.induction_on with
  | _ h =>
    rw [matlisARCocyclePairing_apply_mk, hg]; simpa [H, χ, ψ] using LinearMap.congr_fun hχ₀ h

/-- A morphism `g : N →ₗ[A] MatlisARTranslate R E f` has zero Matlis cocycle pairing if and only
if it extends across a given embedding `j : N →ₗ[A] I` into an injective `A`-module `I`. -/
theorem matlisARCocyclePairing_eq_zero_iff_exists_extension [Module.Injective R E]
    (f : P₁ →ₗ[A] P₀) {N I : Type u}
    [AddCommGroup N] [Module A N] [Module R N] [IsScalarTower R A N]
    [AddCommGroup I] [Module A I] [Module.Injective A I]
    (j : N →ₗ[A] I) (hj : Function.Injective j) (g : N →ₗ[A] MatlisARTranslate R E f) :
    matlisARCocyclePairing R E f g = 0 ↔
      ∃ u : I →ₗ[A] MatlisARTranslate R E f, u.comp j = g := by
  let : Module R I := Module.restrictScalars R A I
  have : IsScalarTower R A I := IsScalarTower.restrictScalars R A I
  constructor
  · intro hg
    let d : (P₀ →ₗ[A] I) →ₗ[R] (P₁ →ₗ[A] I) := f.lcomp R I
    let q := (LinearMap.range d).mkQ
    let bbar : (P₁ →ₗ[A] N) →ₗ[R] ((P₁ →ₗ[A] I) ⧸ LinearMap.range d) :=
      q.comp (j.compRight R)
    have hker : LinearMap.ker bbar = LinearMap.ker ((LinearMap.ker f).subtype.lcomp R N) := by
      rw [LinearMap.ker_comp, Submodule.ker_mkQ]; exact LinearMap.comap_range_lcomp_compRight f j hj
    let θ : (P₁ →ₗ[A] N) →ₗ[R] E := equivLinearMap R E (P₁ →ₗ[A] N)
      (matlisNakayamaHomEquiv R E A P₁ N ((matlisARTranslateToNakayama R E f).comp g))
    have hθ : LinearMap.ker bbar ≤ LinearMap.ker θ := by
      intro h hh; rw [hker] at hh; rw [LinearMap.mem_ker]
      simpa [θ, matlisARCocyclePairing_apply_mk] using
        congrArg (fun φ ↦ equivLinearMap R E _ φ (Submodule.Quotient.mk ⟨h, hh⟩)) hg
    let θbar : LinearMap.range bbar →ₗ[R] E :=
      ((LinearMap.ker bbar).liftQ θ hθ).comp bbar.quotKerEquivRange.symm.toLinearMap
    obtain ⟨ξbar, hξbar⟩ := Module.Injective.extension_property R E
      (LinearMap.range bbar) ((P₁ →ₗ[A] I) ⧸ LinearMap.range d)
      (LinearMap.range bbar).subtype (LinearMap.range bbar).injective_subtype θbar
    let χ : MatlisDual R E (P₁ →ₗ[A] I) := (equivLinearMap R E _).symm (ξbar.comp q)
    let H := (matlisNakayamaHomEquiv R E A P₁ I).symm χ
    have hH : (matlisNakayamaMap R E A f).comp H = 0 := by
      apply (matlisNakayamaHomEquiv R E A P₀ I).injective
      rw [map_zero]; ext a; rw [matlisNakayamaHomEquiv_comp_matlisNakayamaMap]
      have hq : q (a.comp f) = 0 :=
        (Submodule.Quotient.mk_eq_zero (LinearMap.range d)).mpr ⟨a, rfl⟩
      simp [H, χ, hq]
    obtain ⟨u, hu⟩ := liftFromKerNakayama R E f H hH
    refine ⟨u, LinearMap.ext fun n ↦ matlisARTranslateToNakayama_injective R E f ?_⟩
    have hHj : H.comp j = (matlisARTranslateToNakayama R E f).comp g := by
      apply (matlisNakayamaHomEquiv R E A P₁ N).injective
      ext h; rw [matlisNakayamaHomEquiv_comp_right]
      have hξ := LinearMap.congr_fun hξbar ⟨bbar h, LinearMap.mem_range_self bbar h⟩
      have hsymm := bbar.quotKerEquivRange_symm_apply_image h (LinearMap.mem_range_self bbar h)
      have hval : ξbar (bbar h) = θ h := by
        calc ξbar (bbar h) = θbar ⟨bbar h, LinearMap.mem_range_self bbar h⟩ := hξ
          _ = (LinearMap.ker bbar).liftQ θ hθ ((LinearMap.ker bbar).mkQ h) := by
            simp only [θbar, LinearMap.comp_apply, LinearEquiv.coe_toLinearMap, hsymm]
          _ = θ h := Submodule.liftQ_apply _ θ h
      simpa [H, χ, bbar, θ] using hval
    have hcomp : (matlisARTranslateToNakayama R E f).comp (u.comp j) =
        (matlisARTranslateToNakayama R E f).comp g := by rw [← LinearMap.comp_assoc, hu, hHj]
    exact LinearMap.congr_fun hcomp n
  · rintro ⟨u, rfl⟩; ext x
    induction x using Submodule.Quotient.induction_on with
    | _ h =>
      rw [matlisARCocyclePairing_apply_mk, ← LinearMap.comp_assoc,
        matlisNakayamaHomEquiv_comp_right]
      have hcomp_ker : LinearMap.ker f ≤ LinearMap.ker (j.comp h.val) := by
        rw [LinearMap.le_ker_iff_comp_subtype_eq_zero, LinearMap.comp_assoc]
        have hker_h : h.val.comp (LinearMap.ker f).subtype = 0 := LinearMap.mem_ker.mp h.property
        rw [hker_h, LinearMap.comp_zero]
      obtain ⟨a, ha⟩ := (LinearMap.exists_comp_eq_iff_ker_le f (j.comp h.val)).mpr hcomp_ker
      rw [← ha, ← matlisNakayamaHomEquiv_comp_matlisNakayamaMap R E A f,
        matlisNakayamaMap_comp_translateToNakayama R E f u]; simp

/-- The Matlis cocycle pairing kills precisely the morphisms killed by the injective stable
quotient functor on `ModuleCat.{u} A`. -/
theorem matlisARCocyclePairing_eq_zero_iff_injectiveStableFunctor_map_eq_zero
    [Module.Injective R E] (f : P₁ →ₗ[A] P₀) (N : ModuleCat.{u} A)
    (g : N →ₗ[A] MatlisARTranslate R E f) :
    matlisARCocyclePairing R E f g = 0 ↔
      (ExactStructure.abelian (ModuleCat.{u} A)).injectiveStableFunctor.map
        (ModuleCat.ofHom g) = 0 := by
  let I := Injective.under N; let j := Injective.ι N
  have : Module.Injective A I :=
    (Module.injective_iff_injective_object A I).mpr (inferInstance : Injective I)
  rw [matlisARCocyclePairing_eq_zero_iff_exists_extension R E f j.hom
    ((ModuleCat.mono_iff_injective j).mp inferInstance) g,
    ExactStructure.injectiveStableFunctor_map_eq_zero_iff,
    ExactStructure.factorsThrough_injective_iff_exists_extension
      (ExactStructure.abelian (ModuleCat.{u} A)) j
      ((ExactStructure.abelian_isInflation_iff j).mpr inferInstance)
      ((ExactStructure.abelian_isInjective_iff I).mpr inferInstance)]
  exact ⟨fun ⟨u, hu⟩ ↦ ⟨ModuleCat.ofHom u, ModuleCat.hom_ext hu⟩,
    fun ⟨u, hu⟩ ↦ ⟨u.hom, congrArg ModuleCat.Hom.hom hu⟩⟩

end TranslateAndPairing

/-! ### 3. Matlis Auslander–Reiten duality -/

section ARDuality

variable {R : Type u} [CommRing R] {E : Type u} [AddCommGroup E] [Module R E]
  {ι : R ⧸ Ring.jacobson R →ₗ[R] E} {A : Type u} [Ring A] [Algebra R A] {P₀ P₁ : Type u}
  [AddCommGroup P₀] [Module A P₀] [Module.Finite A P₀] [Module.Projective A P₀]
  [AddCommGroup P₁] [Module A P₁] [Module.Finite A P₁] [Module.Projective A P₁]

/-- Injective stable Hom into `MatlisARTranslate R E f` is `R`-linearly equivalent to the Matlis
dual of `HomCocycleQuotient f N`. -/
def matlisARStableHomEquiv (hι : IsInjectiveEnvelope ι) (f : P₁ →ₗ[A] P₀)
    (N : ModuleCat.{u} A) :
    ((ExactStructure.abelian (ModuleCat.{u} A)).injectiveStableFunctor.obj N ⟶
      (ExactStructure.abelian (ModuleCat.{u} A)).injectiveStableFunctor.obj
        (ModuleCat.of A (MatlisARTranslate R E f))) ≃ₗ[R]
      MatlisDual R E (LinearMap.HomCocycleQuotient (k := R) f N) := by
  have := hι.moduleInjective
  let F := (ExactStructure.abelian (ModuleCat.{u} A)).injectiveStableFunctor
  let : Module R (N ⟶ ModuleCat.of A (MatlisARTranslate R E f)) :=
    Linear.homModule (R := R) N (ModuleCat.of A (MatlisARTranslate R E f))
  let q := F.mapLinearMap R (X := N) (Y := ModuleCat.of A (MatlisARTranslate R E f))
  let p : (N ⟶ ModuleCat.of A (MatlisARTranslate R E f)) →ₗ[R]
      MatlisDual R E (LinearMap.HomCocycleQuotient (k := R) f N) :=
    { toFun := fun g ↦ matlisARCocyclePairing R E f g.hom
      map_add' := fun _ _ ↦ by simp
      map_smul' := fun r g ↦ by
        rw [RingHom.id_apply, ← map_smul]; congr 1; apply LinearMap.ext; intro x
        exact IsScalarTower.algebraMap_smul A r (g.hom x) }
  exact q.equivOfSurjectiveOfKerEq p F.map_surjective
    (fun χ ↦ by
      obtain ⟨g, hg⟩ := matlisARCocyclePairing_surjective R E f χ
      exact ⟨ModuleCat.ofHom g, hg⟩)
    (by ext g; exact (matlisARCocyclePairing_eq_zero_iff_injectiveStableFunctor_map_eq_zero
      R E f N g.hom).symm)

@[simp]
theorem matlisARStableHomEquiv_map (hι : IsInjectiveEnvelope ι) (f : P₁ →ₗ[A] P₀)
    (N : ModuleCat.{u} A) (g : N ⟶ ModuleCat.of A (MatlisARTranslate R E f)) :
    matlisARStableHomEquiv hι f N
        ((ExactStructure.abelian (ModuleCat.{u} A)).injectiveStableFunctor.map g) =
      matlisARCocyclePairing R E f g.hom := by
  let : Module R (N ⟶ ModuleCat.of A (MatlisARTranslate R E f)) :=
    Linear.homModule (R := R) N (ModuleCat.of A (MatlisARTranslate R E f))
  exact LinearMap.equivOfSurjectiveOfKerEq_apply _ _ _ _ _ g

@[simp]
theorem matlisARStableHomEquiv_symm_pairing (hι : IsInjectiveEnvelope ι) (f : P₁ →ₗ[A] P₀)
    (N : ModuleCat.{u} A) (g : N ⟶ ModuleCat.of A (MatlisARTranslate R E f)) :
    (matlisARStableHomEquiv hι f N).symm (matlisARCocyclePairing R E f g.hom) =
      (ExactStructure.abelian (ModuleCat.{u} A)).injectiveStableFunctor.map g := by
  let : Module R (N ⟶ ModuleCat.of A (MatlisARTranslate R E f)) :=
    Linear.homModule (R := R) N (ModuleCat.of A (MatlisARTranslate R E f))
  exact LinearMap.equivOfSurjectiveOfKerEq_symm_apply _ _ _ _ _ g

/-- Contravariant naturality of `matlisARStableHomEquiv` in `N`. -/
theorem matlisARStableHomEquiv_naturality (hι : IsInjectiveEnvelope ι) (f : P₁ →ₗ[A] P₀)
    {N N' : ModuleCat.{u} A} (g : N ⟶ N')
    (h : (ExactStructure.abelian (ModuleCat.{u} A)).injectiveStableFunctor.obj N' ⟶
      (ExactStructure.abelian (ModuleCat.{u} A)).injectiveStableFunctor.obj
        (ModuleCat.of A (MatlisARTranslate R E f)))
    (x : LinearMap.HomCocycleQuotient (k := R) f N) :
    equivLinearMap R E _ (matlisARStableHomEquiv hι f N
        ((ExactStructure.abelian (ModuleCat.{u} A)).injectiveStableFunctor.map g ≫ h)) x =
      equivLinearMap R E _ (matlisARStableHomEquiv hι f N' h)
        (LinearMap.homCocycleQuotientMap (k := R) f g.hom x) := by
  obtain ⟨u, rfl⟩ :=
    (ExactStructure.abelian (ModuleCat.{u} A)).injectiveStableFunctor.map_surjective h
  rw [← Functor.map_comp, matlisARStableHomEquiv_map, matlisARStableHomEquiv_map]
  exact matlisARCocyclePairing_naturality R E f g.hom u.hom x

/-- **Matlis Auslander–Reiten duality** for an Artin `R`-algebra: injective stable Hom into
`MatlisARTranslate R E f` is `R`-linearly equivalent to the Matlis dual of `Ext¹(coker f, N)`. -/
def matlisARExtEquiv (hι : IsInjectiveEnvelope ι) (f : P₁ →ₗ[A] P₀)
    (N : ModuleCat.{u} A) :
    ((ExactStructure.abelian (ModuleCat.{u} A)).injectiveStableFunctor.obj N ⟶
      (ExactStructure.abelian (ModuleCat.{u} A)).injectiveStableFunctor.obj
        (ModuleCat.of A (MatlisARTranslate R E f))) ≃ₗ[R]
      MatlisDual R E (Ext (ModuleCat.of A (P₀ ⧸ LinearMap.range f)) N 1) :=
  (matlisARStableHomEquiv hι f N).trans ((equivLinearMap R E _).trans
    (((LinearMap.homCocycleQuotientEquivExt (k := R) f N).arrowCongr
      (LinearEquiv.refl R E)).trans (equivLinearMap R E _).symm))

/-- Evaluation of `matlisARExtEquiv` on the extension class attached to a cocycle class. -/
@[simp]
theorem matlisARExtEquiv_apply (hι : IsInjectiveEnvelope ι) (f : P₁ →ₗ[A] P₀)
    (N : ModuleCat.{u} A)
    (h : (ExactStructure.abelian (ModuleCat.{u} A)).injectiveStableFunctor.obj N ⟶
      (ExactStructure.abelian (ModuleCat.{u} A)).injectiveStableFunctor.obj
        (ModuleCat.of A (MatlisARTranslate R E f)))
    (x : LinearMap.HomCocycleQuotient (k := R) f N) :
    equivLinearMap R E _ (matlisARExtEquiv hι f N h)
        (LinearMap.homCocycleQuotientEquivExt (k := R) f N x) =
      equivLinearMap R E _ (matlisARStableHomEquiv hι f N h) x := by simp [matlisARExtEquiv]

/-- Naturality of `matlisARExtEquiv` in `N`: precomposition in the injective stable category is
Matlis-dual to pushforward of extension classes. -/
theorem matlisARExtEquiv_naturality (hι : IsInjectiveEnvelope ι) (f : P₁ →ₗ[A] P₀)
    {N N' : ModuleCat.{u} A} (g : N ⟶ N')
    (h : (ExactStructure.abelian (ModuleCat.{u} A)).injectiveStableFunctor.obj N' ⟶
      (ExactStructure.abelian (ModuleCat.{u} A)).injectiveStableFunctor.obj
        (ModuleCat.of A (MatlisARTranslate R E f)))
    (α : Ext (ModuleCat.of A (P₀ ⧸ LinearMap.range f)) N 1) :
    equivLinearMap R E _ (matlisARExtEquiv hι f N
        ((ExactStructure.abelian (ModuleCat.{u} A)).injectiveStableFunctor.map g ≫ h)) α =
      equivLinearMap R E _ (matlisARExtEquiv hι f N' h) (α.comp (Ext.mk₀ g) (add_zero 1)) := by
  obtain ⟨x, rfl⟩ := (LinearMap.homCocycleQuotientEquivExt (k := R) f N).surjective α
  rw [← LinearMap.homCocycleQuotientEquivExt_naturality, matlisARExtEquiv_apply,
    matlisARExtEquiv_apply]
  exact matlisARStableHomEquiv_naturality hι f g h x

end ARDuality

/-! ### 4. Extension class construction and translate properties -/

section ExtensionClass

variable {R : Type u} [CommRing R] [IsArtinianRing R] {E : Type u} [AddCommGroup E] [Module R E]
  {ι : R ⧸ Ring.jacobson R →ₗ[R] E} {A : Type u} [Ring A] [Algebra R A]

private theorem isIndecomposableModule_matlisDual_of_finiteLength (hι : IsInjectiveEnvelope ι)
    {N : Type u} [AddCommGroup N] [Module Aᵐᵒᵖ N] [Module R N] [IsScalarTower R Aᵐᵒᵖ N]
    (hN : IsFiniteLength R N) :
    IsIndecomposableModule A (MatlisDual R E N) ↔ IsIndecomposableModule Aᵐᵒᵖ N := by
  have := hι.moduleInjective
  have hnon : Nontrivial (MatlisDual R E N) ↔ Nontrivial N := by
    rw [← not_subsingleton_iff_nontrivial, ← not_subsingleton_iff_nontrivial, not_iff_not]
    refine ⟨fun _ ↦ ?_,
      fun _ ↦ ⟨fun _ _ ↦ by ext x; rw [Subsingleton.elim x 0, map_zero, map_zero]⟩⟩
    have : Subsingleton (MatlisDual R E (MatlisDual R E N)) :=
      ⟨fun _ _ ↦ by ext φ; rw [Subsingleton.elim φ 0, map_zero, map_zero]⟩
    exact (MatlisDual.evalEquivOp (A := A)
      hι.length_quotient_linearMap_eq_one hN).toEquiv.subsingleton
  rw [isIndecomposableModule_iff_nontrivial_and_forall_isIdempotentElem,
    isIndecomposableModule_iff_nontrivial_and_forall_isIdempotentElem]
  refine and_congr hnon ?_
  let ev := MatlisDual.evalEquivOp (A := A) hι.length_quotient_linearMap_eq_one hN
  let d : (Module.End Aᵐᵒᵖ N)ᵐᵒᵖ →+* Module.End A (MatlisDual R E N) :=
    { toFun := fun f ↦ MatlisDual.mapOp f.unop
      map_one' := by ext; simp [MatlisDual.mapOp_apply]
      map_mul' := fun _ _ ↦ by ext; simp [MatlisDual.mapOp_apply]
      map_zero' := by ext; simp [MatlisDual.mapOp_apply]
      map_add' := fun _ _ ↦ by ext; simp [MatlisDual.mapOp_apply] }
  let d_inv : Module.End A (MatlisDual R E N) → (Module.End Aᵐᵒᵖ N)ᵐᵒᵖ :=
    fun g ↦ MulOpposite.op (ev.symm.toLinearMap.comp ((MatlisDual.map g).comp ev.toLinearMap))
  have hd_left : Function.LeftInverse d_inv d := fun f ↦ by
    apply MulOpposite.unop_injective; ext x; apply ev.injective; ext φ; simp [d, d_inv, ev]
  have hd_right : Function.RightInverse d_inv d := fun g ↦ by
    ext φ x
    have h1 := congrArg (fun τ ↦ equivLinearMap R E _ τ φ)
      (ev.apply_symm_apply (MatlisDual.map g (ev x)))
    rw [MatlisDual.evalEquivOp_apply, MatlisDual.map_apply,
      MatlisDual.evalEquivOp_apply] at h1
    simpa [d, d_inv, ev] using h1
  let e : (Module.End Aᵐᵒᵖ N)ᵐᵒᵖ ≃+* Module.End A (MatlisDual R E N) :=
    RingEquiv.ofBijective d ⟨hd_left.injective, hd_right.surjective⟩
  exact ⟨fun h f hf ↦ by
    have hop : IsIdempotentElem (MulOpposite.op f) := congrArg MulOpposite.op hf
    simpa using (h (e (MulOpposite.op f)) (hop.map e)).imp
      (fun h0 ↦ congrArg (fun g ↦ (e.symm g).unop) h0)
      (fun h1 ↦ congrArg (fun g ↦ (e.symm g).unop) h1),
    fun h g hg ↦ by
      simpa using (h (e.symm g).unop (congrArg MulOpposite.unop (hg.map e.symm))).imp
        (fun h0 ↦ congrArg (fun f ↦ e (MulOpposite.op f)) h0)
        (fun h1 ↦ congrArg (fun f ↦ e (MulOpposite.op f)) h1)⟩

variable [Module.Finite R A]

private theorem isFiniteLength_ext_cokernel {P₀ P₁ : Type u} [AddCommGroup P₀] [Module A P₀]
    [Module.Projective A P₀] [AddCommGroup P₁] [Module A P₁] [Module.Finite A P₁]
    (f : P₁ →ₗ[A] P₀) (N : ModuleCat.{u} A) [Module.Finite A N] :
    IsFiniteLength R (Ext (ModuleCat.of A (P₀ ⧸ LinearMap.range f)) N 1) := by
  have : Module.Finite R N := Module.Finite.trans A N
  have : IsNoetherian R N := isNoetherian_of_isNoetherianRing_of_finite R N
  have : IsNoetherian R (P₁ →ₗ[A] N) := isNoetherian_linearMap_of_finite
  have : Module.Finite R (LinearMap.ker ((LinearMap.ker f).subtype.lcomp R N)) :=
    Module.Finite.iff_fg.mpr (IsNoetherian.noetherian _)
  have : Module.Finite R (LinearMap.HomCocycleQuotient (k := R) f N) := inferInstance
  have : Module.Finite R (Ext (ModuleCat.of A (P₀ ⧸ LinearMap.range f)) N 1) :=
    Module.Finite.equiv (LinearMap.homCocycleQuotientEquivExt (k := R) f N)
  exact isFiniteLength_of_finite R _

private theorem finite_matlisARTranslate (hι : IsInjectiveEnvelope ι) {P₀ P₁ : Type u}
    [AddCommGroup P₀] [Module A P₀] [AddCommGroup P₁] [Module A P₁] [Module.Finite A P₁]
    [Module.Projective A P₁] (f : P₁ →ₗ[A] P₀) :
    Module.Finite A (MatlisARTranslate R E f) :=
  hι.finite_matlisDual_of_finite_op (A := A) (N := AuslanderReitenTranspose f)

/-- Given a Matlis translate `T = D_R Tr(f)` with local endomorphism ring and any functional
`φ : D_R End_{\overline{\mathrm{Mod}}}(T)` nonvanishing on `𝟙 T` and killing the image of
`jacobsonRadical T T`, there exists a unique extension class `α : Ext¹(coker f, T)` representing
`φ` under `matlisARExtEquiv`. Moreover, `α ≠ 0` and `α` is annihilated by pushforward along
every non-split monomorphism out of `T`. -/
theorem exists_matlisARExt_of_functional (hι : IsInjectiveEnvelope ι) {P₀ P₁ : Type u}
    [AddCommGroup P₀] [Module A P₀] [Module.Finite A P₀] [Module.Projective A P₀]
    [AddCommGroup P₁] [Module A P₁] [Module.Finite A P₁] [Module.Projective A P₁]
    (f : P₁ →ₗ[A] P₀) [IsLocalRing (End (ModuleCat.of A (MatlisARTranslate R E f)))]
    (φ : MatlisDual R E
      ((ExactStructure.abelian (ModuleCat.{u} A)).injectiveStableFunctor.obj
          (ModuleCat.of A (MatlisARTranslate R E f)) ⟶
        (ExactStructure.abelian (ModuleCat.{u} A)).injectiveStableFunctor.obj
          (ModuleCat.of A (MatlisARTranslate R E f))))
    (hφ_id : equivLinearMap R E _ φ
      ((ExactStructure.abelian (ModuleCat.{u} A)).injectiveStableFunctor.map
        (𝟙 (ModuleCat.of A (MatlisARTranslate R E f)))) ≠ 0)
    (hφ_rad : ∀ r ∈ jacobsonRadical (ModuleCat.of A (MatlisARTranslate R E f))
        (ModuleCat.of A (MatlisARTranslate R E f)),
      equivLinearMap R E _ φ
        ((ExactStructure.abelian (ModuleCat.{u} A)).injectiveStableFunctor.map r) = 0) :
    ∃! α : Ext (ModuleCat.of A (P₀ ⧸ LinearMap.range f))
        (ModuleCat.of A (MatlisARTranslate R E f)) 1,
      (∀ h : (ExactStructure.abelian (ModuleCat.{u} A)).injectiveStableFunctor.obj
            (ModuleCat.of A (MatlisARTranslate R E f)) ⟶
          (ExactStructure.abelian (ModuleCat.{u} A)).injectiveStableFunctor.obj
            (ModuleCat.of A (MatlisARTranslate R E f)),
        equivLinearMap R E _ (matlisARExtEquiv hι f _ h) α =
          equivLinearMap R E _ φ h) ∧
      α ≠ 0 ∧
      ∀ (N : ModuleCat.{u} A) (g : ModuleCat.of A (MatlisARTranslate R E f) ⟶ N),
        ¬ IsSplitMono g → α.comp (Ext.mk₀ g) (add_zero 1) = 0 := by
  let T := ModuleCat.of A (MatlisARTranslate R E f)
  let F := (ExactStructure.abelian (ModuleCat.{u} A)).injectiveStableFunctor
  have := hι.moduleInjective
  have : Module.Finite A T := finite_matlisARTranslate hι f
  have hfl : IsFiniteLength R (Ext (ModuleCat.of A (P₀ ⧸ LinearMap.range f)) T 1) :=
    isFiniteLength_ext_cokernel f T
  let ev := LinearEquiv.ofBijective (MatlisDual.evalₗ R E _)
    (MatlisDual.bijective_evalₗ hι.length_quotient_linearMap_eq_one hfl)
  let e := matlisARExtEquiv hι f T
  let Φ :
      MatlisDual R E (MatlisDual R E (Ext (ModuleCat.of A (P₀ ⧸ LinearMap.range f)) T 1)) :=
    (equivLinearMap R E _).symm ((equivLinearMap R E _ φ).comp e.symm.toLinearMap)
  let α : Ext (ModuleCat.of A (P₀ ⧸ LinearMap.range f)) T 1 := ev.symm Φ
  have hα (h : F.obj T ⟶ F.obj T) :
      equivLinearMap R E _ (e h) α = equivLinearMap R E _ φ h := by
    have h1 := congrArg (fun ξ ↦ equivLinearMap R E _ ξ (e h)) (ev.apply_symm_apply Φ)
    have h2 : equivLinearMap R E _ (ev α) (e h) = equivLinearMap R E _ (e h) α :=
      MatlisDual.evalₗ_apply (R := R) (E := E) _ α (e h)
    rw [← h2]; simp [α, Φ]
  have hne : α ≠ 0 := fun hz ↦ by
    have h := hα (F.map (𝟙 T)); simp only [hz, map_zero] at h; exact hφ_id h.symm
  have hkill : ∀ (N : ModuleCat.{u} A) (g : T ⟶ N),
      ¬ IsSplitMono g → α.comp (Ext.mk₀ g) (add_zero 1) = 0 := fun N g hg ↦ by
    have := hι.moduleInjective
    have hcogen := injective_applyₗ_of_forall_isMaximal (R := R) (E := E) (fun 𝔪 h𝔪 ↦ by
      have : IsSimpleModule R (R ⧸ 𝔪) :=
        isSimpleModule_iff_quot_maximal.mpr ⟨𝔪, h𝔪, ⟨.refl _ _⟩⟩
      exact Module.length_pos_iff.mp (by
        rw [hι.length_linearMap_quotient_jacobson, Module.length_eq_one R (R ⧸ 𝔪)]
        exact zero_lt_one)) (M := Ext (ModuleCat.of A (P₀ ⧸ LinearMap.range f)) N 1)
    apply hcogen; ext ψ
    simp only [LinearMap.applyₗ_apply_apply, map_zero, LinearMap.zero_apply]
    let eN := matlisARExtEquiv hι f N
    let h := eN.symm ((equivLinearMap R E _).symm ψ)
    have hh : equivLinearMap R E _ (eN h) = ψ := by simp [h]
    rw [← hh, ← matlisARExtEquiv_naturality hι f g h α, hα]
    obtain ⟨a, ha⟩ := F.map_surjective h; rw [← ha, ← Functor.map_comp]
    exact hφ_rad _ (comp_mem_jacobsonRadical_right
      (mem_jacobsonRadical_iff_not_isSplitMono.mpr hg) a)
  refine ⟨α, ⟨hα, hne, hkill⟩, fun β hβ ↦
    (MatlisDual.bijective_evalₗ hι.length_quotient_linearMap_eq_one hfl).1 ?_⟩
  ext ψ; obtain ⟨h, rfl⟩ := e.surjective ψ
  simpa [MatlisDual.evalₗ_apply] using (hβ.1 h).trans (hα h).symm

/-- Existence of a Matlis functional on `End_{\overline{\mathrm{Mod}}}(T)` nonvanishing on `𝟙 T`
and killing the image of `jacobsonRadical T T`, whenever `T = D_R Tr(f)` is not injective. -/
theorem exists_matlisARFunctional (hι : IsInjectiveEnvelope ι) {P₀ P₁ : Type u}
    [AddCommGroup P₀] [Module A P₀]
    [AddCommGroup P₁] [Module A P₁] [Module.Finite A P₁] [Module.Projective A P₁]
    (f : P₁ →ₗ[A] P₀)
    (hi : ¬ Injective (ModuleCat.of A (MatlisARTranslate R E f))) :
    ∃ φ : MatlisDual R E
      ((ExactStructure.abelian (ModuleCat.{u} A)).injectiveStableFunctor.obj
          (ModuleCat.of A (MatlisARTranslate R E f)) ⟶
        (ExactStructure.abelian (ModuleCat.{u} A)).injectiveStableFunctor.obj
          (ModuleCat.of A (MatlisARTranslate R E f))),
      equivLinearMap R E _ φ ((ExactStructure.abelian (ModuleCat.{u} A)).injectiveStableFunctor.map
          (𝟙 (ModuleCat.of A (MatlisARTranslate R E f)))) ≠ 0 ∧
      ∀ r ∈ jacobsonRadical (ModuleCat.of A (MatlisARTranslate R E f))
          (ModuleCat.of A (MatlisARTranslate R E f)),
        equivLinearMap R E _ φ
          ((ExactStructure.abelian (ModuleCat.{u} A)).injectiveStableFunctor.map r) = 0 := by
  let T := ModuleCat.of A (MatlisARTranslate R E f)
  let F := (ExactStructure.abelian (ModuleCat.{u} A)).injectiveStableFunctor
  have : Module.Finite A T := finite_matlisARTranslate hι f
  let : Module R (T ⟶ T) := Linear.homModule (R := R) T T
  let q := F.mapLinearMap R (X := T) (Y := T)
  let Rrad := (jacobsonRadicalSubmodule R T T).map q
  have hid : Rrad.mkQ (F.map (𝟙 T)) ≠ 0 := fun hzero ↦ by
    obtain ⟨r, hr, heq⟩ := Submodule.mem_map.mp ((Submodule.Quotient.mk_eq_zero Rrad).mp hzero)
    have : IsIso (𝟙 T - r) := by
      simpa using (mem_jacobsonRadical_iff_isIso_id_sub_comp_right.mp
        (mem_jacobsonRadicalSubmodule.mp hr)) (𝟙 T)
    have : IsIso (0 : F.obj T ⟶ F.obj T) :=
      (F.map_sub.trans (sub_eq_zero.mpr heq.symm)) ▸ F.map_isIso (𝟙 T - r)
    exact hi ((ExactStructure.abelian_isInjective_iff T).mp
      ((ExactStructure.isZero_injectiveStableFunctor_obj_iff _ T).mp
        ((Limits.IsZero.iff_id_eq_zero _).mpr (Limits.isIsoZeroSelfEquiv _ this))))
  have : Module.Finite R (T ⟶ T) := ModuleCat.finite_hom_of_finite T T
  have : Module.Finite R (F.obj T ⟶ F.obj T) := Module.Finite.of_surjective q F.map_surjective
  have hflQ : IsFiniteLength R ((F.obj T ⟶ F.obj T) ⧸ Rrad) := isFiniteLength_of_finite R _
  obtain ⟨χ, hχ⟩ : ∃ χ : MatlisDual R E ((F.obj T ⟶ F.obj T) ⧸ Rrad),
      equivLinearMap R E _ χ (Rrad.mkQ (F.map (𝟙 T))) ≠ 0 := by
    by_contra hall; push Not at hall
    have := hι.moduleInjective
    exact hid ((MatlisDual.bijective_evalₗ hι.length_quotient_linearMap_eq_one hflQ).1 (by
      ext χ; simpa [MatlisDual.evalₗ_apply] using hall χ))
  refine ⟨(equivLinearMap R E _).symm ((equivLinearMap R E _ χ).comp Rrad.mkQ),
    by simpa using hχ, fun r hr ↦ ?_⟩
  have hmem : F.map r ∈ Rrad := ⟨r, mem_jacobsonRadicalSubmodule.mpr hr, rfl⟩
  simp only [LinearEquiv.apply_symm_apply, LinearMap.comp_apply, Submodule.mkQ_apply]
  change equivLinearMap R E _ χ (Submodule.Quotient.mk (F.map r)) = 0
  rw [(Submodule.Quotient.mk_eq_zero Rrad).mpr hmem, map_zero]

/-- For a finite minimal projective presentation of a finitely generated indecomposable
non-projective module `M` over an Artin `R`-algebra `A`, its Matlis Auslander–Reiten translate
is indecomposable. -/
theorem isIndecomposable_matlisARTranslate (hι : IsInjectiveEnvelope ι)
    {M : ModuleCat.{u} A} [Module.Finite A M] (hiM : Indecomposable M) (hpM : ¬ Projective M)
    (P : FiniteProjectivePresentation M) (hP : IsMinimalProjectivePresentation P.p P.π) :
    Indecomposable (ModuleCat.of A (MatlisARTranslate R E P.p)) := by
  have : IsArtinianRing A := IsArtinianRing.of_finite R A
  have htr : IsIndecomposableModule Aᵐᵒᵖ (AuslanderReitenTranspose P.p) :=
    (P.isIndecomposableModule_auslanderReitenTranspose_iff hP (isFiniteLength_of_finite A M)
      ((indecomposable_iff_isIndecomposableModule M).mp hiM)).mpr
      (fun h ↦ hpM ((IsProjective.iff_projective (R := A) M).mp h))
  exact (indecomposable_iff_isIndecomposableModule _).mpr
    ((isIndecomposableModule_matlisDual_of_finiteLength hι
      (isFiniteLength_of_finite_trans R Aᵐᵒᵖ (AuslanderReitenTranspose P.p))).mpr htr)

/-- For a finite minimal projective presentation of a finitely generated non-projective module `M`
over an Artin `R`-algebra `A`, its Matlis Auslander–Reiten translate is not injective. -/
theorem not_injective_matlisARTranslate (hι : IsInjectiveEnvelope ι) {M : ModuleCat.{u} A}
    (hpM : ¬ Projective M) (P : FiniteProjectivePresentation M)
    (hP : IsMinimalProjectivePresentation P.p P.π) :
    ¬ Injective (ModuleCat.of A (MatlisARTranslate R E P.p)) := fun hinj ↦
  hpM ((IsProjective.iff_projective (R := A) M).mp
    (hP.subsingleton_auslanderReitenTranspose_iff_projective.mp
      (hP.isSuperfluous_ker.projective_auslanderReitenTranspose_iff_subsingleton.mp
        ((hι.moduleInjective_matlisDual_iff_projective_op
          (A := A) (N := AuslanderReitenTranspose P.p)).mp
          ((Module.injective_iff_injective_object A _).mpr hinj)))))

end ExtensionClass

/-! ### 5. Existence of almost-split sequences and right almost split morphisms -/

section AlmostSplit

variable {R : Type u} [CommRing R] [IsArtinianRing R]
  {A : Type u} [Ring A] [Algebra R A] [Module.Finite R A]

include R in
/-- **Existence of almost-split sequences over an Artin algebra.** Every finitely generated
indecomposable non-projective module `M` over an Artin `R`-algebra `A` ends an almost-split
sequence `0 → T → E → M → 0` in `ModuleCat.{u} A` with finitely generated terms. -/
theorem exists_isAlmostSplit_of_not_projective (M : ModuleCat.{u} A) [Module.Finite A M]
    (hiM : Indecomposable M) (hpM : ¬ Projective M) :
    ∃ (T E : ModuleCat.{u} A) (_ : Module.Finite A T) (_ : Module.Finite A E)
      (i : T ⟶ E) (p : E ⟶ M) (h : i ≫ p = 0), (ShortComplex.mk i p h).IsAlmostSplit := by
  have : IsArtinianRing A := IsArtinianRing.of_finite R A
  have : Module.FinitePresentation A M := Module.finitePresentation_of_finite A M
  obtain ⟨I, _, _, ι, hι, -⟩ := exists_isInjectiveEnvelope_quotient_jacobson R
  obtain ⟨P, hP⟩ := FiniteProjectivePresentation.exists_isMinimal (M := M)
  let T : ModuleCat.{u} A := ModuleCat.of A (MatlisARTranslate R I P.p)
  have hfinT : Module.Finite A T := finite_matlisARTranslate hι P.p
  have hiT : Indecomposable T := isIndecomposable_matlisARTranslate hι hiM hpM P hP
  have hinjT : ¬ Injective T := not_injective_matlisARTranslate hι hpM P hP
  have : IsLocalRing (End T) := isLocalRing_end_of_indecomposable (R := R) hiT
  obtain ⟨φ, hφ_id, hφ_rad⟩ := exists_matlisARFunctional hι P.p hinjT
  obtain ⟨α, ⟨-, hα_ne, hα_kill⟩, -⟩ :=
    exists_matlisARExt_of_functional hι P.p φ hφ_id hφ_rad
  obtain ⟨E, i, p, h, hS, heq⟩ :=
    (LinearMap.range P.p).shortExact_quotientShortComplex.exists_extClass_eq T α
  have hleft : IsLeftAlmostSplit i :=
    hS.isLeftAlmostSplit_f_iff_extClass.mpr ⟨heq ▸ hα_ne, by simpa only [heq] using hα_kill⟩
  have hfinE : Module.Finite A E := Module.Finite.of_exact (f := i.hom) (g := p.hom)
    ((ShortComplex.ShortExact.moduleCat_exact_iff_function_exact _).mp hS.exact)
    hS.moduleCat_surjective_g
  let c : ModuleCat.of A (P.P₀ ⧸ LinearMap.range P.p) ≅ M :=
    (P.exact.linearEquivOfSurjective P.surjective).toModuleIso
  have hS' : (ShortComplex.mk i (p ≫ c.hom) (by simp [reassoc_of% h])).ShortExact :=
    ShortComplex.shortExact_of_iso (S₁ := ShortComplex.mk i p h)
      (ShortComplex.isoMk (Iso.refl _) (Iso.refl _) c) hS
  have : IsLocalRing (End M) := isLocalRing_end_of_indecomposable (R := R) hiM
  exact ⟨T, E, hfinT, hfinE, i, p ≫ c.hom, by simp [reassoc_of% h],
    hS'.isAlmostSplit_iff_isLeftAlmostSplit.mpr hleft⟩

end AlmostSplit

/-! ### 6. Concrete `[Nontrivial]` witness -/

section Witness

/-- Concrete nontrivial witness: over the Artin algebra `ZMod 4` (as a `ZMod 4`-algebra, which is
not a field), the indecomposable projective regular module `ZMod 4` admits a right almost split
morphism in `FGModuleCat (ZMod 4)`. -/
theorem exists_isRightAlmostSplit_zmodFour :
    ∃ (Y : FGModuleCat.{0} (ZMod 4)) (ϑ : Y ⟶ FGModuleCat.of (ZMod 4) (ZMod 4)),
      IsRightAlmostSplit ϑ := by
  have : Fact (Nat.Prime 2) := ⟨Nat.prime_two⟩
  have : IsLocalRing (ZMod 4) := inferInstanceAs (IsLocalRing (ZMod (2 ^ 2)))
  have : IsLocalRing (ZMod 4)ᵐᵒᵖ := IsLocalRing.of_isUnit_or_isUnit_one_sub_self fun a ↦
    (IsLocalRing.isUnit_or_isUnit_one_sub_self a.unop).imp (fun h ↦ by simpa using h.op)
      (fun h ↦ by
        rw [← MulOpposite.op_unop a, ← MulOpposite.op_one, ← MulOpposite.op_sub]; exact h.op)
  have : IsLocalRing (Module.End (ZMod 4) (ZMod 4)) :=
    (RingEquiv.moduleEndSelf (R := ZMod 4)).isLocalRing
  have : IsLocalRing (End ((ObjectProperty.ι (ModuleCat.isFG (ZMod 4))).obj
      (FGModuleCat.of (ZMod 4) (ZMod 4)))) :=
    (ModuleCat.endRingEquiv (FGModuleCat.of (ZMod 4) (ZMod 4)).obj).symm.isLocalRing
  have : IsLocalRing (End (FGModuleCat.of (ZMod 4) (ZMod 4))) :=
    ((ObjectProperty.fullyFaithfulι _).ringEquivEnd _).symm.isLocalRing
  obtain ⟨Y, ϑ, hϑ, -⟩ :=
    FGModuleCat.exists_right_minimal_isRightAlmostSplit (ZMod 4)
      (M := FGModuleCat.of (ZMod 4) (ZMod 4)) indecomposable_of_isLocalRing_end
  exact ⟨Y, ϑ, hϑ⟩

end Witness

end TauCeti.ArtinAlgebra
