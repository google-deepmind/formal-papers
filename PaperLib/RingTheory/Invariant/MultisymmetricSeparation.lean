/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The PaperLib contributors
-/
module

public import PaperLib.RingTheory.Invariant.SeparatingSet
public import Mathlib.Algebra.GCDMonoid.Finset
public import Mathlib.Algebra.Polynomial.Coeff
public import Mathlib.Data.Finsupp.Weight
public import Mathlib.RingTheory.MvPolynomial.Symmetric.Defs

import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.RingTheory.MvPolynomial.Homogeneous
import Mathlib.RingTheory.MvPolynomial.Symmetric.FundamentalTheorem
import Mathlib.RingTheory.MvPolynomial.WeightedHomogeneous
import Mathlib.RingTheory.MvPowerSeries.Basic
import Mathlib.RingTheory.MvPowerSeries.Inverse
import Mathlib.RingTheory.MvPowerSeries.Order
import Mathlib.RingTheory.MvPowerSeries.Trunc
import TauCeti.RingTheory.MvPolynomial.WeightedHomogeneous

/-!
# Multisymmetric Separating Sets: Polarizations and Monomial Generators

This module develops multisymmetric polynomials in `MvPolynomial (σ × τ) R`, multisymmetric
separating sets under diagonal coordinate permutations of `σ`, Draisma–Kemper–Wehlau cheap
polarizations of elementary symmetric polynomials, and the Amitsur–Domokos separating set of
monomial-elementary symmetric polynomials `esymmMonomial` over arbitrary fields. All results are
proved under standard Lean axioms.

## Main declarations

* `MvPolynomial.IsMultisymmetric`, `MvPolynomial.multisymmetricSubalgebra`,
  `MvPolynomial.MultisymmetricAction.domMulAct_prod_smul_apply`,
  `MvPolynomial.MultisymmetricAction.aeval_domMulAct_prod_smul`
* `MvPolynomial.IsMultisymmSeparating`, `MvPolynomial.IsMultisymmMinimalSeparating`,
  `MvPolynomial.isMultisymmSeparating_iff_isSeparating`,
  `MvPolynomial.isMultisymmSeparating_iff_curry`,
  `MvPolynomial.exists_finite_isMultisymmSeparating_subset`,
  `MvPolynomial.exists_isMultisymmMinimalSeparating_subset`,
  `MvPolynomial.IsMultisymmMinimalSeparating.finite`
* `MvPolynomial.multidegree`, `MvPolynomial.polarizedEsymm`, `MvPolynomial.cheapPolarizedEsymm`,
  `MvPolynomial.isMultisymmSeparating_cheapPolarizedEsymm_of_isDomain`,
  `MvPolynomial.isMultisymmSeparating_cheapPolarizedEsymm`
* `MvPolynomial.esymmMonomial`, `MvPolynomial.esymmMonomial_smul_mem_adjoin`,
  `MvPolynomial.isMultisymmSeparating_esymmMonomial`
* Concrete witnesses over `ZMod 2`:
  `MvPolynomial.isMultisymmSeparating_cheapPolarizedEsymm_zmod_two`,
  `MvPolynomial.isMultisymmSeparating_esymmMonomial_zmod_two`,
  `MvPolynomial.not_isMultisymmSeparating_uncoupled_zmod_two`

## References

* Mátyás Domokos, Botond Miklósi, *Symmetric polynomials over finite fields*, arXiv:2211.08124
  (2022) (source licensed under CC BY 4.0).
-/

public section

namespace MvPolynomial

/-! ### 1. Multisymmetric Polynomials, Actions, and Separating Sets -/

section MultisymmetricBasics

/-- A polynomial `f : MvPolynomial (σ × τ) R` is multisymmetric if it is invariant under every
diagonal coordinate permutation `Equiv.prodCongr π (Equiv.refl τ)`. -/
def IsMultisymmetric (σ τ R : Type*) [CommSemiring R] (f : MvPolynomial (σ × τ) R) : Prop :=
  ∀ π : Equiv.Perm σ, rename (Equiv.prodCongr π (Equiv.refl τ)) f = f

/-- Definitional unfolding of `MvPolynomial.IsMultisymmetric`. -/
theorem isMultisymmetric_def (σ τ R : Type*) [CommSemiring R] (f : MvPolynomial (σ × τ) R) :
    IsMultisymmetric σ τ R f =
      ∀ π : Equiv.Perm σ, rename (Equiv.prodCongr π (Equiv.refl τ)) f = f := by rfl

@[simp, grind =]
theorem isMultisymmetric_iff {σ τ R : Type*} [CommSemiring R] {f : MvPolynomial (σ × τ) R} :
    IsMultisymmetric σ τ R f ↔
      ∀ π : Equiv.Perm σ, rename (Equiv.prodCongr π (Equiv.refl τ)) f = f := Iff.rfl

/-- The `R`-subalgebra of multisymmetric polynomials in `MvPolynomial (σ × τ) R`. -/
noncomputable def multisymmetricSubalgebra (σ τ R : Type*) [CommSemiring R] :
    Subalgebra R (MvPolynomial (σ × τ) R) where
  carrier := {f | IsMultisymmetric σ τ R f}
  mul_mem' ha hb π := by rw [map_mul, ha π, hb π]
  one_mem' _ := map_one _
  add_mem' ha hb π := by rw [map_add, ha π, hb π]
  zero_mem' _ := map_zero _
  algebraMap_mem' r _ := by rw [algebraMap_eq, rename_C]

/-- Definitional unfolding of `MvPolynomial.multisymmetricSubalgebra` membership. -/
theorem multisymmetricSubalgebra_def (σ τ R : Type*) [CommSemiring R] :
    (multisymmetricSubalgebra σ τ R : Set (MvPolynomial (σ × τ) R)) =
      {f | IsMultisymmetric σ τ R f} := by rfl

@[simp]
theorem mem_multisymmetricSubalgebra_iff {σ τ R : Type*} [CommSemiring R]
    {f : MvPolynomial (σ × τ) R} :
    f ∈ multisymmetricSubalgebra σ τ R ↔ IsMultisymmetric σ τ R f := Iff.rfl

theorem IsMultisymmetric.C {σ τ R : Type*} [CommSemiring R] (r : R) :
    IsMultisymmetric σ τ R (C r) := fun _ ↦ rename_C _ _

theorem IsMultisymmetric.zero {σ τ R : Type*} [CommSemiring R] :
    IsMultisymmetric σ τ R (0 : MvPolynomial (σ × τ) R) :=
  (multisymmetricSubalgebra σ τ R).zero_mem

theorem IsMultisymmetric.one {σ τ R : Type*} [CommSemiring R] :
    IsMultisymmetric σ τ R (1 : MvPolynomial (σ × τ) R) :=
  (multisymmetricSubalgebra σ τ R).one_mem

theorem IsMultisymmetric.add {σ τ R : Type*} [CommSemiring R] {f g : MvPolynomial (σ × τ) R}
    (hf : IsMultisymmetric σ τ R f) (hg : IsMultisymmetric σ τ R g) :
    IsMultisymmetric σ τ R (f + g) := (multisymmetricSubalgebra σ τ R).add_mem hf hg

theorem IsMultisymmetric.mul {σ τ R : Type*} [CommSemiring R] {f g : MvPolynomial (σ × τ) R}
    (hf : IsMultisymmetric σ τ R f) (hg : IsMultisymmetric σ τ R g) :
    IsMultisymmetric σ τ R (f * g) := (multisymmetricSubalgebra σ τ R).mul_mem hf hg

theorem IsMultisymmetric.smul {σ τ R : Type*} [CommSemiring R] (r : R)
    {f : MvPolynomial (σ × τ) R} (hf : IsMultisymmetric σ τ R f) :
    IsMultisymmetric σ τ R (r • f) := (multisymmetricSubalgebra σ τ R).smul_mem hf r

theorem IsMultisymmetric.pow {σ τ R : Type*} [CommSemiring R] {f : MvPolynomial (σ × τ) R}
    (hf : IsMultisymmetric σ τ R f) (n : ℕ) : IsMultisymmetric σ τ R (f ^ n) :=
  (multisymmetricSubalgebra σ τ R).pow_mem hf n

theorem IsMultisymmetric.sum {σ τ R ι : Type*} [CommSemiring R] (s : Finset ι)
    (f : ι → MvPolynomial (σ × τ) R) (hf : ∀ i ∈ s, IsMultisymmetric σ τ R (f i)) :
    IsMultisymmetric σ τ R (∑ i ∈ s, f i) := (multisymmetricSubalgebra σ τ R).sum_mem hf

end MultisymmetricBasics

namespace MultisymmetricAction

/-- Diagonal `(Equiv.Perm σ)ᵈᵐᵃ`-action on `σ × τ → R`, permuting the first coordinate. -/
scoped instance instMulActionDomMulActProd (σ τ R : Type*) :
    MulAction (Equiv.Perm σ)ᵈᵐᵃ (σ × τ → R) where
  smul g v p := v ((DomMulAct.mk.symm g : Equiv.Perm σ) p.1, p.2)
  one_smul _ := rfl
  mul_smul g₁ g₂ v := by
    ext p
    change v ((DomMulAct.mk.symm (g₁ * g₂) : Equiv.Perm σ) p.1, p.2) = _
    rw [DomMulAct.symm_mk_mul]; rfl

/-- Evaluation of the diagonal `(Equiv.Perm σ)ᵈᵐᵃ`-action on `σ × τ → R`. -/
theorem domMulAct_prod_smul_apply {σ τ R : Type*} (g : (Equiv.Perm σ)ᵈᵐᵃ) (v : σ × τ → R)
    (p : σ × τ) :
    (g • v) p = v ((DomMulAct.mk.symm g : Equiv.Perm σ) p.1, p.2) := by rfl

/-- Diagonal `MulSemiringAction` of `(Equiv.Perm σ)ᵈᵐᵃ` on `MvPolynomial (σ × τ) R`. -/
noncomputable scoped instance instMulSemiringActionDomMulActProd (σ τ R : Type*)
    [CommSemiring R] : MulSemiringAction (Equiv.Perm σ)ᵈᵐᵃ (MvPolynomial (σ × τ) R) where
  smul g f := rename (Equiv.prodCongr (DomMulAct.mk.symm g : Equiv.Perm σ)⁻¹ (Equiv.refl τ)) f
  one_smul f := by
    change rename (Equiv.prodCongr (DomMulAct.mk.symm (1 : (Equiv.Perm σ)ᵈᵐᵃ) : Equiv.Perm σ)⁻¹
      (Equiv.refl τ)) f = f
    have h1 : (DomMulAct.mk.symm (1 : (Equiv.Perm σ)ᵈᵐᵃ) : Equiv.Perm σ)⁻¹ = 1 := by simp
    have he : ⇑(Equiv.prodCongr (1 : Equiv.Perm σ) (Equiv.refl τ)) = id := by ext p <;> simp
    rw [h1, he, rename_id_apply]
  mul_smul g₁ g₂ f := by
    change rename (Equiv.prodCongr (DomMulAct.mk.symm (g₁ * g₂) : Equiv.Perm σ)⁻¹ (Equiv.refl τ))
        f = rename (Equiv.prodCongr (DomMulAct.mk.symm g₁ : Equiv.Perm σ)⁻¹ (Equiv.refl τ))
      (rename (Equiv.prodCongr (DomMulAct.mk.symm g₂ : Equiv.Perm σ)⁻¹ (Equiv.refl τ)) f)
    rw [DomMulAct.symm_mk_mul, mul_inv_rev, rename_rename]; rfl
  smul_zero _ := map_zero _
  smul_add _ := map_add _
  smul_one _ := map_one _
  smul_mul _ := map_mul _

/-- Scalar commutation of `instMulSemiringActionDomMulActProd` with `R`. -/
scoped instance instSMulCommClassDomMulActProd (σ τ R : Type*) [CommSemiring R] :
    SMulCommClass (Equiv.Perm σ)ᵈᵐᵃ R (MvPolynomial (σ × τ) R) where
  smul_comm g r f := map_smul
    (rename (Equiv.prodCongr (DomMulAct.mk.symm g : Equiv.Perm σ)⁻¹ (Equiv.refl τ))) r f

/-- Evaluation compatibility for `(Equiv.Perm σ)ᵈᵐᵃ` acting diagonally on `σ × τ → R` and
`MvPolynomial (σ × τ) R`. -/
theorem aeval_domMulAct_prod_smul {σ τ R : Type*} [CommSemiring R] (g : (Equiv.Perm σ)ᵈᵐᵃ)
    (v : σ × τ → R) (f : MvPolynomial (σ × τ) R) : aeval v (g • f) = aeval (g⁻¹ • v) f := by
  change aeval v (rename (Equiv.prodCongr
    (DomMulAct.mk.symm g : Equiv.Perm σ)⁻¹ (Equiv.refl τ)) f) = _
  rw [aeval_rename]; rfl

/-- Fixed points of `instMulSemiringActionDomMulActProd` are multisymmetric polynomials. -/
theorem mem_fixedPoints_subalgebra_domMulAct_prod_iff {σ τ R : Type*} [CommSemiring R]
    (f : MvPolynomial (σ × τ) R) :
    f ∈ FixedPoints.subalgebra R (MvPolynomial (σ × τ) R) (Equiv.Perm σ)ᵈᵐᵃ ↔
      IsMultisymmetric σ τ R f := by
  rw [FixedPoints.mem_subalgebra]
  refine ⟨fun h π ↦ ?_, fun h g ↦ h (DomMulAct.mk.symm g : Equiv.Perm σ)⁻¹⟩
  have hsm : (DomMulAct.mk π⁻¹ : (Equiv.Perm σ)ᵈᵐᵃ) • f =
      rename (Equiv.prodCongr π (Equiv.refl τ)) f := by
    change rename (Equiv.prodCongr
      (DomMulAct.mk.symm (DomMulAct.mk π⁻¹) : Equiv.Perm σ)⁻¹ (Equiv.refl τ)) f = _
    simp
  exact hsm ▸ h (DomMulAct.mk π⁻¹)

end MultisymmetricAction

section MultisymmSeparating

/-- A subset `T : Set (MvPolynomial (σ × τ) R)` is multisymmetric separating if every `f ∈ T`
is multisymmetric and any two `v, w : σ × τ → R` agreeing on `T` lie in the same
`(Equiv.Perm σ)`-orbit. -/
def IsMultisymmSeparating (σ τ R : Type*) [CommSemiring R]
    (T : Set (MvPolynomial (σ × τ) R)) : Prop :=
  (∀ f ∈ T, IsMultisymmetric σ τ R f) ∧
    ∀ v w : σ × τ → R, (∀ f ∈ T, aeval v f = aeval w f) →
      ∃ π : Equiv.Perm σ, (fun p : σ × τ ↦ v (π p.1, p.2)) = w

/-- Definitional unfolding of `MvPolynomial.IsMultisymmSeparating`. -/
theorem isMultisymmSeparating_def (σ τ R : Type*) [CommSemiring R]
    (T : Set (MvPolynomial (σ × τ) R)) :
    IsMultisymmSeparating σ τ R T =
      ((∀ f ∈ T, IsMultisymmetric σ τ R f) ∧
        ∀ v w : σ × τ → R, (∀ f ∈ T, aeval v f = aeval w f) →
          ∃ π : Equiv.Perm σ, (fun p : σ × τ ↦ v (π p.1, p.2)) = w) := by rfl

@[simp, grind =]
theorem isMultisymmSeparating_iff {σ τ R : Type*} [CommSemiring R]
    {T : Set (MvPolynomial (σ × τ) R)} :
    IsMultisymmSeparating σ τ R T ↔
      (∀ f ∈ T, IsMultisymmetric σ τ R f) ∧
        ∀ v w : σ × τ → R, (∀ f ∈ T, aeval v f = aeval w f) →
          ∃ π : Equiv.Perm σ, (fun p : σ × τ ↦ v (π p.1, p.2)) = w := Iff.rfl

section Bridge
open scoped MultisymmetricAction

/-- Bridge between `MvPolynomial.IsMultisymmSeparating` and `MulAction.IsSeparating` under
`(Equiv.Perm σ)ᵈᵐᵃ`. -/
theorem isMultisymmSeparating_iff_isSeparating {σ τ R : Type*} [CommSemiring R]
    {T : Set (MvPolynomial (σ × τ) R)} :
    IsMultisymmSeparating σ τ R T ↔ (∀ f ∈ T, IsMultisymmetric σ τ R f) ∧
      MulAction.IsSeparating (Equiv.Perm σ)ᵈᵐᵃ
        (fun (v : σ × τ → R) (f : MvPolynomial (σ × τ) R) ↦ aeval v f) T := by
  refine and_congr_right fun _ ↦ ?_
  rw [MulAction.isSeparating_iff]
  refine forall₂_congr fun v w ↦ imp_congr_right fun _ ↦ ⟨?_, ?_⟩
  · rintro ⟨π, hπ⟩; exact ⟨DomMulAct.mk π, funext fun p ↦ by
      simpa [MultisymmetricAction.domMulAct_prod_smul_apply] using congrFun hπ p⟩
  · rintro ⟨g, hg⟩; exact ⟨DomMulAct.mk.symm g, funext fun p ↦ by
      simpa [MultisymmetricAction.domMulAct_prod_smul_apply] using congrFun hg p⟩

end Bridge

/-- Curried characterization of `MvPolynomial.IsMultisymmSeparating` on `σ → τ → R`. -/
theorem isMultisymmSeparating_iff_curry {σ τ R : Type*} [CommSemiring R]
    {T : Set (MvPolynomial (σ × τ) R)} :
    IsMultisymmSeparating σ τ R T ↔
      (∀ f ∈ T, IsMultisymmetric σ τ R f) ∧
        ∀ v w : σ → τ → R,
          (∀ f ∈ T, aeval (Function.uncurry v) f = aeval (Function.uncurry w) f) →
          ∃ π : Equiv.Perm σ, v ∘ ⇑π = w := by
  refine and_congr_right fun _ ↦ ⟨fun h v w heq ↦ ?_, fun h v w heq ↦ ?_⟩
  · obtain ⟨π, hπ⟩ := h (Function.uncurry v) (Function.uncurry w) heq
    exact ⟨π, funext₂ fun i j ↦ congrFun hπ (i, j)⟩
  · obtain ⟨π, hπ⟩ := h (Function.curry v) (Function.curry w) heq
    exact ⟨π, funext fun ⟨i, j⟩ ↦ congrFun (congrFun hπ i) j⟩

/-- Enlarging a multisymmetric separating set by multisymmetric polynomials preserves
separation. -/
theorem isMultisymmSeparating_mono {σ τ R : Type*} [CommSemiring R]
    {T₁ T₂ : Set (MvPolynomial (σ × τ) R)} (hsub : T₁ ⊆ T₂)
    (hsym : ∀ f ∈ T₂, IsMultisymmetric σ τ R f) (hsep : IsMultisymmSeparating σ τ R T₁) :
    IsMultisymmSeparating σ τ R T₂ :=
  ⟨hsym, fun v w heq ↦ hsep.2 v w fun f hf ↦ heq f (hsub hf)⟩

/-- A subset `T : Set (MvPolynomial (σ × τ) R)` is minimal multisymmetric separating if it is
multisymmetric separating and no proper subset `T' ⊂ T` is multisymmetric separating. -/
def IsMultisymmMinimalSeparating (σ τ R : Type*) [CommSemiring R]
    (T : Set (MvPolynomial (σ × τ) R)) : Prop :=
  IsMultisymmSeparating σ τ R T ∧
    ∀ T' : Set (MvPolynomial (σ × τ) R), T' ⊂ T → ¬ IsMultisymmSeparating σ τ R T'

/-- Definitional unfolding of `MvPolynomial.IsMultisymmMinimalSeparating`. -/
theorem isMultisymmMinimalSeparating_def (σ τ R : Type*) [CommSemiring R]
    (T : Set (MvPolynomial (σ × τ) R)) :
    IsMultisymmMinimalSeparating σ τ R T =
      (IsMultisymmSeparating σ τ R T ∧
        ∀ T' : Set (MvPolynomial (σ × τ) R), T' ⊂ T → ¬ IsMultisymmSeparating σ τ R T') := by rfl

theorem isMultisymmMinimalSeparating_iff {σ τ R : Type*} [CommSemiring R]
    {T : Set (MvPolynomial (σ × τ) R)} :
    IsMultisymmMinimalSeparating σ τ R T ↔
      IsMultisymmSeparating σ τ R T ∧
        ∀ T' : Set (MvPolynomial (σ × τ) R), T' ⊂ T → ¬ IsMultisymmSeparating σ τ R T' := Iff.rfl

/-- A multisymmetric separating set `T` is minimal if and only if removing any single element
destroys multisymmetric separation. -/
theorem isMultisymmMinimalSeparating_iff_sdiff_singleton {σ τ R : Type*} [CommSemiring R]
    {T : Set (MvPolynomial (σ × τ) R)} :
    IsMultisymmMinimalSeparating σ τ R T ↔
      IsMultisymmSeparating σ τ R T ∧ ∀ f ∈ T, ¬ IsMultisymmSeparating σ τ R (T \ {f}) := by
  refine ⟨fun ⟨hsep, hmin⟩ ↦ ⟨hsep, fun f hf ↦ hmin (T \ {f}) ⟨Set.sdiff_subset,
      fun hsub ↦ (hsub hf).2 rfl⟩⟩, fun ⟨hsep, hsdiff⟩ ↦ ⟨hsep, fun T' hsub hsep' ↦ ?_⟩⟩
  obtain ⟨f, hfT, hfT'⟩ := Set.not_subset.mp hsub.2
  exact hsdiff f hfT (isMultisymmSeparating_mono (Set.subset_sdiff_singleton hsub.1 hfT')
    (fun g hg ↦ hsep.1 g hg.1) hsep')

section MinimalBridge
open scoped MultisymmetricAction

/-- Bridge between `MvPolynomial.IsMultisymmMinimalSeparating` and
`MulAction.IsMinimalSeparating` under `(Equiv.Perm σ)ᵈᵐᵃ`. -/
theorem isMultisymmMinimalSeparating_iff_isMinimalSeparating {σ τ R : Type*} [CommSemiring R]
    {T : Set (MvPolynomial (σ × τ) R)} :
    IsMultisymmMinimalSeparating σ τ R T ↔ (∀ f ∈ T, IsMultisymmetric σ τ R f) ∧
      MulAction.IsMinimalSeparating (Equiv.Perm σ)ᵈᵐᵃ
        (fun (v : σ × τ → R) (f : MvPolynomial (σ × τ) R) ↦ aeval v f) T := by
  rw [isMultisymmMinimalSeparating_iff, MulAction.isMinimalSeparating_iff,
    isMultisymmSeparating_iff_isSeparating]
  exact ⟨fun ⟨⟨hsym, hsep⟩, hmin⟩ ↦ ⟨hsym, hsep, fun T' hsub hsep' ↦ hmin T' hsub
      (isMultisymmSeparating_iff_isSeparating.mpr ⟨fun g hg ↦ hsym g (hsub.1 hg), hsep'⟩)⟩,
    fun ⟨hsym, hsep, hmin⟩ ↦ ⟨⟨hsym, hsep⟩, fun T' hsub hsep' ↦ hmin T' hsub
      (isMultisymmSeparating_iff_isSeparating.mp hsep').2⟩⟩

/-- Every multisymmetric separating set over a Noetherian ring and finite index types contains a
finite multisymmetric separating subset. -/
theorem exists_finite_isMultisymmSeparating_subset {σ τ R : Type*} [CommRing R]
    [IsNoetherianRing R] [Finite σ] [Finite τ] {T : Set (MvPolynomial (σ × τ) R)}
    (hT : IsMultisymmSeparating σ τ R T) :
    ∃ T' : Set (MvPolynomial (σ × τ) R),
      T'.Finite ∧ T' ⊆ T ∧ IsMultisymmSeparating σ τ R T' :=
  let ⟨T', hfin, hsub, heq⟩ := exists_finite_subset_forall_aeval_eq T
  ⟨T', hfin, hsub, ⟨fun f hf ↦ hT.1 f (hsub hf), fun v w hvw ↦ hT.2 v w (heq v w hvw)⟩⟩

/-- Every multisymmetric separating set over a Noetherian ring and finite index types contains a
minimal multisymmetric separating subset. -/
theorem exists_isMultisymmMinimalSeparating_subset {σ τ R : Type*} [CommRing R]
    [IsNoetherianRing R] [Finite σ] [Finite τ] {T : Set (MvPolynomial (σ × τ) R)}
    (hT : IsMultisymmSeparating σ τ R T) :
    ∃ T' : Set (MvPolynomial (σ × τ) R), T' ⊆ T ∧ IsMultisymmMinimalSeparating σ τ R T' :=
  let ⟨hsym, hsep⟩ := isMultisymmSeparating_iff_isSeparating.mp hT
  let ⟨T', hsub, hmin⟩ := exists_isMinimalSeparating_subset hsep
  ⟨T', hsub, isMultisymmMinimalSeparating_iff_isMinimalSeparating.mpr
    ⟨fun f hf ↦ hsym f (hsub hf), hmin⟩⟩

/-- Every minimal multisymmetric separating set over a Noetherian ring and finite index types is
finite. -/
theorem IsMultisymmMinimalSeparating.finite {σ τ R : Type*} [CommRing R]
    [IsNoetherianRing R] [Finite σ] [Finite τ] {T : Set (MvPolynomial (σ × τ) R)}
    (hT : IsMultisymmMinimalSeparating σ τ R T) : T.Finite :=
  finite_of_isMinimalSeparating (isMultisymmMinimalSeparating_iff_isMinimalSeparating.mp hT).2

end MinimalBridge
end MultisymmSeparating

/-! ### 2. Polarizations and Draisma–Kemper–Wehlau Cheap Polarizations -/

section Polarizations

/-- The `j`-th column multidegree of an exponent vector `d : σ × τ →₀ ℕ`. -/
noncomputable def multidegree {σ τ : Type*} (d : σ × τ →₀ ℕ) (j : τ) : ℕ :=
  let _ := Classical.decEq τ
  d.sum (fun p c ↦ if p.2 = j then c else 0)

/-- Definitional unfolding of `MvPolynomial.multidegree`. -/
theorem multidegree_def {σ τ : Type*} (d : σ × τ →₀ ℕ) (j : τ) :
    multidegree d j = let _ := Classical.decEq τ; d.sum (fun p c ↦ if p.2 = j then c else 0) :=
  by rfl

@[simp] theorem multidegree_zero {σ τ : Type*} (j : τ) : multidegree (0 : σ × τ →₀ ℕ) j = 0 := by
  simp [multidegree_def]

@[simp] theorem multidegree_add {σ τ : Type*} (d₁ d₂ : σ × τ →₀ ℕ) (j : τ) :
    multidegree (d₁ + d₂) j = multidegree d₁ j + multidegree d₂ j := by
  let _ := Classical.decEq τ; simp only [multidegree_def]
  exact Finsupp.sum_add_index' (fun _ ↦ by simp) fun p a b ↦ by split_ifs <;> simp

@[simp] theorem multidegree_single_self {σ τ : Type*} (i : σ) (j : τ) (c : ℕ) :
    multidegree (Finsupp.single (i, j) c) j = c := by
  let _ := Classical.decEq τ; rw [multidegree_def, Finsupp.sum_single_index (by simp)]; simp

@[simp] theorem multidegree_single_ne {σ τ : Type*} {i : σ} {j j' : τ} (h : j' ≠ j) (c : ℕ) :
    multidegree (Finsupp.single (i, j') c) j = 0 := by
  let _ := Classical.decEq τ; rw [multidegree_def, Finsupp.sum_single_index (by simp)]; simp [h]

theorem multidegree_mapDomain_prodCongr {σ τ : Type*} (π : Equiv.Perm σ) (d : σ × τ →₀ ℕ)
    (j : τ) :
    multidegree (d.mapDomain (Equiv.prodCongr π (Equiv.refl τ))) j = multidegree d j := by
  let _ := Classical.decEq τ
  rw [multidegree_def, multidegree_def, Finsupp.sum_mapDomain_index (fun _ ↦ by simp)
    (fun _ _ _ ↦ by split_ifs <;> simp)]; rfl

theorem sum_multidegree_eq_degree {σ τ : Type*} [Fintype τ] (d : σ × τ →₀ ℕ) :
    ∑ j : τ, multidegree d j = d.degree := by
  let _ := Classical.decEq τ
  simp only [multidegree_def, Finsupp.sum, Finset.sum_comm (s := Finset.univ) (t := d.support)]
  simp [Finsupp.degree_apply]

/-- The multidegree-`α` polarization of `esymm σ R k`, obtained by extracting the terms of
`aeval (fun i ↦ ∑ j : Fin m, X (i, j)) (esymm σ R k)` with column multidegree `α`. -/
noncomputable def polarizedEsymm (σ : Type*) [Fintype σ] (m : ℕ) (R : Type*) [CommSemiring R]
    (k : ℕ) (α : Fin m → ℕ) : MvPolynomial (σ × Fin m) R :=
  let p := aeval (fun i : σ ↦ ∑ j : Fin m, X (i, j)) (esymm σ R k)
  ∑ d ∈ p.support with (∀ j : Fin m, multidegree d j = α j), monomial d (p.coeff d)

/-- Definitional unfolding of `MvPolynomial.polarizedEsymm`. -/
theorem polarizedEsymm_def (σ : Type*) [Fintype σ] (m : ℕ) (R : Type*) [CommSemiring R]
    (k : ℕ) (α : Fin m → ℕ) :
    polarizedEsymm σ m R k α =
      let p := aeval (fun i : σ ↦ ∑ j : Fin m, X (i, j)) (esymm σ R k)
      ∑ d ∈ p.support with (∀ j : Fin m, multidegree d j = α j), monomial d (p.coeff d) := by
  rfl

@[simp]
theorem coeff_polarizedEsymm {σ : Type*} [Fintype σ] {m : ℕ} {R : Type*} [CommSemiring R]
    {k : ℕ} {α : Fin m → ℕ} (c : σ × Fin m →₀ ℕ) :
    (polarizedEsymm σ m R k α).coeff c =
      if ∀ j : Fin m, multidegree c j = α j then
        (aeval (fun i : σ ↦ ∑ j : Fin m, X (i, j)) (esymm σ R k)).coeff c
      else 0 := by
  classical
  let p : MvPolynomial (σ × Fin m) R :=
    aeval (fun i : σ ↦ ∑ j : Fin m, (X (i, j) : MvPolynomial (σ × Fin m) R)) (esymm σ R k)
  simp only [polarizedEsymm_def, coeff_sum, coeff_monomial]
  split_ifs with hc
  · by_cases hmem : c ∈ p.support
    · rw [Finset.sum_eq_single c]
      · simp
      · intro d _ hdc; rw [ite_eq_right hdc.symm]
      · intro hnot; exact False.elim (hnot (Finset.mem_filter.mpr ⟨hmem, hc⟩))
    · rw [show p.coeff c = 0 from notMem_support_iff.mp hmem]
      refine Finset.sum_eq_zero fun d _ ↦ ?_
      split_ifs with hdc
      · subst hdc; exact notMem_support_iff.mp hmem
      · rfl
  · refine Finset.sum_eq_zero fun d hd ↦ ?_
    split_ifs with hdc
    · subst hdc; exact False.elim (hc (Finset.mem_filter.mp hd).2)
    · rfl

private lemma coeff_sum_polarizedEsymm {σ : Type*} [Fintype σ] {m : ℕ} {R : Type*}
    [CommSemiring R] {k : ℕ} (S : Finset (Fin m → ℕ)) (c : σ × Fin m →₀ ℕ) :
    (∑ α ∈ S, polarizedEsymm σ m R k α).coeff c =
      if (fun j : Fin m ↦ multidegree c j) ∈ S then
        (aeval (fun i : σ ↦ ∑ j : Fin m, (X (i, j) : MvPolynomial (σ × Fin m) R))
          (esymm σ R k)).coeff c
      else 0 := by
  classical
  rw [coeff_sum]; simp only [coeff_polarizedEsymm]
  split_ifs with hmem
  · rw [Finset.sum_eq_single (fun j : Fin m ↦ multidegree c j)]
    · simp
    · intro α _ hne; split_ifs with h
      · exact False.elim (hne (funext fun j ↦ (h j).symm))
      · rfl
    · intro h; exact False.elim (h hmem)
  · refine Finset.sum_eq_zero fun α hα ↦ ?_
    split_ifs with h
    · exact False.elim (hmem (by convert hα using 1; exact funext fun j ↦ h j))
    · rfl

private lemma isHomogeneous_esymm {σ R : Type*} [Fintype σ] [CommSemiring R] (k : ℕ) :
    (esymm σ R k).IsHomogeneous k := by
  classical
  rw [esymm_eq_sum_monomial]
  refine IsHomogeneous.sum _ _ _ fun t ht ↦ isHomogeneous_monomial 1 ?_
  rw [map_sum]; simp [(Finset.mem_powersetCard.mp ht).2]

private lemma isHomogeneous_aeval_sum_esymm {σ R : Type*} [Fintype σ] [CommSemiring R]
    (m k : ℕ) :
    (aeval (fun i : σ ↦ ∑ j : Fin m, (X (i, j) : MvPolynomial (σ × Fin m) R))
      (esymm σ R k)).IsHomogeneous k := by
  simpa only [one_mul] using (isHomogeneous_esymm k).aeval _
    fun i ↦ IsHomogeneous.sum _ _ _ fun j _ ↦ isHomogeneous_X (R := R) (i, j)

private lemma isMultisymmetric_aeval_sum_esymm {σ R : Type*} [Fintype σ] [CommSemiring R]
    (m k : ℕ) :
    IsMultisymmetric σ (Fin m) R
      (aeval (fun i : σ ↦ ∑ j : Fin m, X (i, j)) (esymm σ R k)) := fun π ↦ by
  rw [comp_aeval_apply]
  simp only [map_sum, rename_X, Equiv.prodCongr_apply, Equiv.refl_apply, Prod.map_apply]
  rw [← Function.comp_def (fun i : σ ↦ ∑ j : Fin m, X (i, j)) π, ← aeval_rename,
    esymm_isSymmetric σ R k π]

/-- Every `polarizedEsymm σ m R k α` is multisymmetric. -/
theorem isMultisymmetric_polarizedEsymm (σ : Type*) [Fintype σ] (m : ℕ) (R : Type*)
    [CommSemiring R] (k : ℕ) (α : Fin m → ℕ) :
    IsMultisymmetric σ (Fin m) R (polarizedEsymm σ m R k α) := by
  intro π; ext c
  let e : σ × Fin m ≃ σ × Fin m := Equiv.prodCongr π (Equiv.refl (Fin m))
  have hc : c = (c.mapDomain e.symm).mapDomain e := by
    rw [← Finsupp.mapDomain_comp, show ⇑e ∘ ⇑e.symm = id from by ext ⟨i, j⟩ <;> simp [e],
      Finsupp.mapDomain_id]
  conv_lhs => rw [hc, coeff_rename_mapDomain _ e.injective]
  rw [coeff_polarizedEsymm, coeff_polarizedEsymm]
  have hmd : (∀ j : Fin m, multidegree (c.mapDomain e.symm) j = α j) ↔
      (∀ j : Fin m, multidegree c j = α j) := by
    have hsym : e.symm = Equiv.prodCongr π⁻¹ (Equiv.refl (Fin m)) := by ext ⟨i, j⟩ <;> rfl
    simp only [hsym, multidegree_mapDomain_prodCongr]
  have hcoeff : (aeval (fun i : σ ↦ ∑ j : Fin m, (X (i, j) : MvPolynomial (σ × Fin m) R))
      (esymm σ R k)).coeff (c.mapDomain e.symm) =
      (aeval (fun i : σ ↦ ∑ j : Fin m, (X (i, j) : MvPolynomial (σ × Fin m) R))
        (esymm σ R k)).coeff c := by
    conv_rhs =>
      rw [← isMultisymmetric_aeval_sum_esymm (σ := σ) (R := R) m k π, hc,
        coeff_rename_mapDomain _ e.injective]
  simp only [hmd, hcoeff]

/-- `polarizedEsymm σ m R k α` vanishes whenever `∑ j : Fin m, α j ≠ k`. -/
theorem polarizedEsymm_eq_zero_of_sum_ne {σ : Type*} [Fintype σ] {m : ℕ} {R : Type*}
    [CommSemiring R] {k : ℕ} {α : Fin m → ℕ} (hne : ∑ j : Fin m, α j ≠ k) :
    polarizedEsymm σ m R k α = 0 := by
  ext c; rw [coeff_polarizedEsymm]
  split_ifs with hc
  · apply (isHomogeneous_aeval_sum_esymm (σ := σ) (R := R) m k).coeff_eq_zero
    rw [← sum_multidegree_eq_degree]; simpa [hc] using hne
  · rfl

/-- Decomposition of `aeval (fun i ↦ ∑ j : Fin m, X (i, j)) (esymm σ R k)` into its
multidegree-`α` polarizations `polarizedEsymm σ m R k α`. -/
theorem aeval_sum_esymm_eq_sum_polarizedEsymm (σ : Type*) [Fintype σ] (m : ℕ) (R : Type*)
    [CommSemiring R] (k : ℕ) :
    aeval (fun i : σ ↦ ∑ j : Fin m, X (i, j)) (esymm σ R k) =
      ∑ α ∈ (Fintype.piFinset fun _ : Fin m ↦ Finset.range (k + 1)).filter
          (fun α ↦ ∑ j : Fin m, α j = k),
        polarizedEsymm σ m R k α := by
  classical
  let p := aeval (fun i : σ ↦ ∑ j : Fin m, (X (i, j) : MvPolynomial (σ × Fin m) R))
    (esymm σ R k)
  ext c; rw [coeff_sum_polarizedEsymm]
  by_cases hpc : p.coeff c = 0
  · simp [p, hpc]
  · have hdeg : c.degree = k := by
      by_contra hne
      exact hpc ((isHomogeneous_aeval_sum_esymm (σ := σ) (R := R) m k).coeff_eq_zero hne)
    have hsum : ∑ j : Fin m, multidegree c j = k := by
      simpa [sum_multidegree_eq_degree] using hdeg
    split_ifs with hmem
    · rfl
    · exfalso; apply hmem
      exact Finset.mem_filter.mpr ⟨Fintype.mem_piFinset.mpr fun j ↦ Finset.mem_range.mpr
        (Nat.lt_succ_of_le (hsum ▸ Finset.single_le_sum (fun _ _ ↦ Nat.zero_le _)
          (Finset.mem_univ j))), hsum⟩

/-- Draisma–Kemper–Wehlau cheap polarization of `esymm σ R k` of weight `d`: the sum of
`polarizedEsymm σ m R k α` over `α : Fin m → ℕ` with `∀ j, α j ≤ k` and
`∑ j : Fin m, (j : ℕ) * α j = d`. -/
noncomputable def cheapPolarizedEsymm (σ : Type*) [Fintype σ] (m : ℕ) (R : Type*) [CommSemiring R]
    (k d : ℕ) : MvPolynomial (σ × Fin m) R :=
  ∑ α ∈ (Fintype.piFinset fun _ : Fin m ↦ Finset.range (k + 1)).filter
      (fun α ↦ ∑ j : Fin m, (j : ℕ) * α j = d),
    polarizedEsymm σ m R k α

/-- Definitional unfolding of `MvPolynomial.cheapPolarizedEsymm`. -/
theorem cheapPolarizedEsymm_def (σ : Type*) [Fintype σ] (m : ℕ) (R : Type*) [CommSemiring R]
    (k d : ℕ) :
    cheapPolarizedEsymm σ m R k d =
      ∑ α ∈ (Fintype.piFinset fun _ : Fin m ↦ Finset.range (k + 1)).filter
          (fun α ↦ ∑ j : Fin m, (j : ℕ) * α j = d),
        polarizedEsymm σ m R k α := by rfl

/-- Every `cheapPolarizedEsymm σ m R k d` is multisymmetric. -/
theorem isMultisymmetric_cheapPolarizedEsymm (σ : Type*) [Fintype σ] (m : ℕ) (R : Type*)
    [CommSemiring R] (k d : ℕ) :
    IsMultisymmetric σ (Fin m) R (cheapPolarizedEsymm σ m R k d) := by
  rw [cheapPolarizedEsymm_def]
  exact IsMultisymmetric.sum _ _ fun α _ ↦ isMultisymmetric_polarizedEsymm σ m R k α

/-- `cheapPolarizedEsymm σ m R k d` vanishes whenever `(m - 1) * k < d` (including `m = 0`). -/
theorem cheapPolarizedEsymm_eq_zero_of_lt {σ : Type*} [Fintype σ] {m : ℕ} {R : Type*}
    [CommSemiring R] {k d : ℕ} (h : (m - 1) * k < d) :
    cheapPolarizedEsymm σ m R k d = 0 := by
  rw [cheapPolarizedEsymm_def]
  refine Finset.sum_eq_zero fun α hα ↦ polarizedEsymm_eq_zero_of_sum_ne fun hsum ↦ ?_
  have hd : ∑ j : Fin m, (j : ℕ) * α j = d := (Finset.mem_filter.mp hα).2
  have hle : ∑ j : Fin m, (j : ℕ) * α j ≤ (m - 1) * k := calc
    ∑ j : Fin m, (j : ℕ) * α j ≤ ∑ j : Fin m, (m - 1) * α j :=
      Finset.sum_le_sum fun j _ ↦ Nat.mul_le_mul_right _ (Nat.le_pred_of_lt j.isLt)
    _ = (m - 1) * k := by rw [← Finset.mul_sum, hsum]
  omega

/-- `cheapPolarizedEsymm σ m R k d` equals the `Polynomial.X ^ d` coefficient of `esymm σ R k`
evaluated at `∑ j : Fin m, Polynomial.C (X (i, j)) * Polynomial.X ^ j`. -/
theorem cheapPolarizedEsymm_eq_coeff_eval₂ (σ : Type*) [Fintype σ] (m : ℕ) (R : Type*)
    [CommSemiring R] (k d : ℕ) :
    cheapPolarizedEsymm σ m R k d =
      (eval₂ (Polynomial.C.comp (C : R →+* MvPolynomial (σ × Fin m) R))
        (fun i : σ ↦ ∑ j : Fin m, Polynomial.C (X (i, j)) * Polynomial.X ^ (j : ℕ))
        (esymm σ R k)).coeff d := by
  classical
  let p : MvPolynomial (σ × Fin m) R :=
    aeval (fun i : σ ↦ ∑ j : Fin m, X (i, j)) (esymm σ R k)
  let w : σ × Fin m → ℕ := fun q ↦ (q.2 : ℕ)
  have hcomp : eval₂ (Polynomial.C.comp (C : R →+* MvPolynomial (σ × Fin m) R))
      (fun i : σ ↦ ∑ j : Fin m, Polynomial.C (X (i, j)) * Polynomial.X ^ (j : ℕ))
      (esymm σ R k) =
      aeval (fun q : σ × Fin m ↦ Polynomial.C (X q) * Polynomial.X ^ w q) p := by
    dsimp only [p]; rw [comp_aeval_apply, aeval_def]
    refine congr_arg₂ (fun f g ↦ eval₂ f g (esymm σ R k)) (by ext r; simp) (funext fun i ↦ ?_)
    simp [w]
  rw [hcomp, coeff_aeval_C_X_mul_X_pow w p d, cheapPolarizedEsymm_def]
  ext c; rw [coeff_sum_polarizedEsymm, coeff_weightedHomogeneousComponent]
  by_cases hpc : p.coeff c = 0
  · simp [p, hpc]
  · have hdeg : c.degree = k := by
      by_contra hne
      exact hpc ((isHomogeneous_aeval_sum_esymm (σ := σ) (R := R) m k).coeff_eq_zero hne)
    have hsum : ∑ j : Fin m, multidegree c j = k := by
      simpa [sum_multidegree_eq_degree] using hdeg
    have hweight : Finsupp.weight w c = ∑ j : Fin m, (j : ℕ) * multidegree c j := by
      simp only [multidegree_def, Finsupp.weight_apply, Finsupp.sum, w, Finset.mul_sum]
      rw [Finset.sum_comm (s := Finset.univ) (t := c.support)]
      exact Finset.sum_congr rfl fun q _ ↦ by simp [mul_comm]
    rw [hweight]
    simp only [Finset.mem_filter, Fintype.mem_piFinset, Finset.mem_range]
    have hbd : ∀ j : Fin m, multidegree c j < k + 1 := fun j ↦ Nat.lt_succ_of_le
      (hsum ▸ Finset.single_le_sum (fun _ _ ↦ Nat.zero_le _) (Finset.mem_univ j))
    split_ifs with h1 h2 h2
    · rfl
    · exact absurd h1.2 h2
    · exact absurd ⟨hbd, h2⟩ h1
    · rfl

/-- Variant of `cheapPolarizedEsymm_eq_coeff_eval₂` for `esymm σ (MvPolynomial (σ × Fin m) R) k`
with scalar map `Polynomial.C`. -/
theorem cheapPolarizedEsymm_eq_coeff_eval₂_esymm (σ : Type*) [Fintype σ] (m : ℕ) (R : Type*)
    [CommSemiring R] (k d : ℕ) :
    cheapPolarizedEsymm σ m R k d =
      (eval₂ Polynomial.C
        (fun i : σ ↦ ∑ j : Fin m, Polynomial.C (X (i, j)) * Polynomial.X ^ (j : ℕ))
        (esymm σ (MvPolynomial (σ × Fin m) R) k)).coeff d := by
  rw [cheapPolarizedEsymm_eq_coeff_eval₂,
    ← map_esymm σ R k (C : R →+* MvPolynomial (σ × Fin m) R), eval₂_map]

private lemma aeval_cheapPolarizedEsymm_eq_coeff {σ : Type*} [Fintype σ] {m : ℕ} {R : Type*}
    [CommSemiring R] (v : σ × Fin m → R) (k d : ℕ) :
    aeval v (cheapPolarizedEsymm σ m R k d) =
      (aeval (fun i : σ ↦ ∑ j : Fin m, Polynomial.C (v (i, j)) * Polynomial.X ^ (j : ℕ))
        (esymm σ R k)).coeff d := by
  rw [cheapPolarizedEsymm_eq_coeff_eval₂]
  have hev : aeval v ((eval₂ (Polynomial.C.comp (C : R →+* MvPolynomial (σ × Fin m) R))
      (fun i : σ ↦ ∑ j : Fin m, Polynomial.C (X (i, j)) * Polynomial.X ^ (j : ℕ))
      (esymm σ R k)).coeff d) =
      ((eval₂ (Polynomial.C.comp (C : R →+* MvPolynomial (σ × Fin m) R))
        (fun i : σ ↦ ∑ j : Fin m, Polynomial.C (X (i, j)) * Polynomial.X ^ (j : ℕ))
        (esymm σ R k)).map (aeval v : MvPolynomial (σ × Fin m) R →ₐ[R] R).toRingHom).coeff d := by
    rw [Polynomial.coeff_map]; rfl
  rw [hev, ← Polynomial.coe_mapRingHom, hom_eval₂, aeval_def]
  refine congrArg (fun p : Polynomial R ↦ p.coeff d)
    (congr_arg₂ (fun f g ↦ eval₂ f g (esymm σ R k)) (by ext r; simp [Polynomial.algebraMap_eq])
      (funext fun i ↦ by simp))

/-- **Draisma–Kemper–Wehlau cheap polarization separation (integral domains)**: over any
commutative integral domain `R`, the cheap polarizations `cheapPolarizedEsymm σ m R k d` for
`1 ≤ k ≤ Fintype.card σ` and `0 ≤ d ≤ (m - 1) * Fintype.card σ` form a multisymmetric
separating set. -/
theorem isMultisymmSeparating_cheapPolarizedEsymm_of_isDomain (σ : Type*) [Fintype σ] (m : ℕ)
    (R : Type*) [CommRing R] [IsDomain R] :
    IsMultisymmSeparating σ (Fin m) R
      {cheapPolarizedEsymm σ m R k d |
        (k ∈ Set.Icc 1 (Fintype.card σ)) (d ∈ Set.Icc 0 ((m - 1) * Fintype.card σ))} := by
  refine ⟨?_, fun v w heq ↦ ?_⟩
  · rintro _ ⟨k, -, d, -, rfl⟩; exact isMultisymmetric_cheapPolarizedEsymm σ m R k d
  · let P : σ → Polynomial R :=
      fun i ↦ ∑ j : Fin m, Polynomial.C (v (i, j)) * Polynomial.X ^ (j : ℕ)
    let Q : σ → Polynomial R :=
      fun i ↦ ∑ j : Fin m, Polynomial.C (w (i, j)) * Polynomial.X ^ (j : ℕ)
    have hpoly : ∀ k ∈ Set.Icc 1 (Fintype.card σ),
        aeval P (esymm σ R k) = aeval Q (esymm σ R k) := fun k hk ↦ by
      ext d
      rw [← aeval_cheapPolarizedEsymm_eq_coeff v k d, ← aeval_cheapPolarizedEsymm_eq_coeff w k d]
      by_cases hd : d ≤ (m - 1) * k
      · exact heq _ ⟨k, hk, d, ⟨Nat.zero_le d, hd.trans (Nat.mul_le_mul_left _ hk.2)⟩, rfl⟩
      · rw [cheapPolarizedEsymm_eq_zero_of_lt (Nat.lt_of_not_ge hd)]; simp
    let e : σ ≃ Fin (Fintype.card σ) := Fintype.equivFin σ
    have hfin : ∀ f ∈ ({esymm (Fin (Fintype.card σ)) (Polynomial R) k |
          k ∈ Set.Icc 1 (Fintype.card σ)} :
          Set (MvPolynomial (Fin (Fintype.card σ)) (Polynomial R))),
        aeval (P ∘ e.symm) f = aeval (Q ∘ e.symm) f := by
      rintro _ ⟨k, hk, rfl⟩
      rw [← rename_esymm σ (Polynomial R) k e, aeval_rename, aeval_rename]
      have hes : esymm σ (Polynomial R) k =
          MvPolynomial.map (algebraMap R (Polynomial R)) (esymm σ R k) :=
        (map_esymm σ R k (algebraMap R (Polynomial R))).symm
      change aeval ((P ∘ ⇑e.symm) ∘ ⇑e) (esymm σ (Polynomial R) k) =
        aeval ((Q ∘ ⇑e.symm) ∘ ⇑e) (esymm σ (Polynomial R) k)
      rw [show (P ∘ ⇑e.symm) ∘ ⇑e = P from by ext i; simp,
        show (Q ∘ ⇑e.symm) ∘ ⇑e = Q from by ext i; simp, hes, aeval_def, eval₂_map,
        aeval_def, eval₂_map, Algebra.algebraMap_self, RingHom.id_comp, ← aeval_def, ← aeval_def]
      exact hpoly k hk
    obtain ⟨π₀, hπ₀⟩ := (isSymmSeparating_esymm_Icc_of_isDomain (R := Polynomial R)
      (Fintype.card σ)).2 (P ∘ e.symm) (Q ∘ e.symm) hfin
    refine ⟨(e.trans π₀).trans e.symm, funext fun ⟨i, j⟩ ↦ ?_⟩
    have hPi : P (e.symm (π₀ (e i))) = Q i := by simpa using congrFun hπ₀ (e i)
    have hcoeff_eq : ∀ u : σ × Fin m → R, ∀ a : σ,
        (∑ l : Fin m, Polynomial.C (u (a, l)) * Polynomial.X ^ (l : ℕ)).coeff (j : ℕ) =
          u (a, j) := fun u a ↦ by
      rw [← Polynomial.lcoeff_apply, map_sum]
      simp only [Polynomial.lcoeff_apply, Polynomial.coeff_C_mul_X_pow]
      rw [Finset.sum_eq_single j]
      · simp
      · intro l _ hlj; split_ifs with h
        · exact absurd (Fin.ext h.symm) hlj
        · rfl
      · intro hnot; exact False.elim (hnot (Finset.mem_univ j))
    have hcoeff_Pi := congrArg (fun f : Polynomial R ↦ f.coeff (j : ℕ)) hPi
    dsimp only [P, Q] at hcoeff_Pi
    rwa [hcoeff_eq v, hcoeff_eq w] at hcoeff_Pi

/-- **Draisma–Kemper–Wehlau cheap polarization separation (fields)**: over any field `F`, the
cheap polarizations `cheapPolarizedEsymm σ m F k d` for `1 ≤ k ≤ Fintype.card σ` and
`0 ≤ d ≤ (m - 1) * Fintype.card σ` form a multisymmetric separating set. -/
theorem isMultisymmSeparating_cheapPolarizedEsymm (σ : Type*) [Fintype σ] (m : ℕ) (F : Type*)
    [Field F] :
    IsMultisymmSeparating σ (Fin m) F
      {cheapPolarizedEsymm σ m F k d |
        (k ∈ Set.Icc 1 (Fintype.card σ)) (d ∈ Set.Icc 0 ((m - 1) * Fintype.card σ))} :=
  isMultisymmSeparating_cheapPolarizedEsymm_of_isDomain σ m F

end Polarizations

/-! ### 3. Amitsur–Domokos Monomial-Elementary Symmetric Separating Sets -/

section MonomialEsymm

/-- Monomial-elementary symmetric polynomial `esymmMonomial σ m R k α`: the elementary symmetric
polynomial `esymm σ R k` evaluated at the monomials `∏ j : Fin m, X (i, j) ^ α j`. -/
noncomputable def esymmMonomial (σ : Type*) [Fintype σ] (m : ℕ) (R : Type*) [CommSemiring R]
    (k : ℕ) (α : Fin m → ℕ) : MvPolynomial (σ × Fin m) R :=
  aeval (fun i : σ ↦ ∏ j : Fin m, X (i, j) ^ α j) (esymm σ R k)

/-- Definitional unfolding of `MvPolynomial.esymmMonomial`. -/
theorem esymmMonomial_def (σ : Type*) [Fintype σ] (m : ℕ) (R : Type*) [CommSemiring R]
    (k : ℕ) (α : Fin m → ℕ) :
    esymmMonomial σ m R k α =
      aeval (fun i : σ ↦ ∏ j : Fin m, X (i, j) ^ α j) (esymm σ R k) := by rfl

/-- Every `esymmMonomial σ m R k α` is multisymmetric. -/
theorem isMultisymmetric_esymmMonomial (σ : Type*) [Fintype σ] (m : ℕ) (R : Type*)
    [CommSemiring R] (k : ℕ) (α : Fin m → ℕ) :
    IsMultisymmetric σ (Fin m) R (esymmMonomial σ m R k α) := fun π ↦ by
  rw [esymmMonomial_def, comp_aeval_apply]
  simp only [map_prod, map_pow, rename_X, Equiv.prodCongr_apply, Equiv.refl_apply, Prod.map_apply]
  rw [← Function.comp_def (fun i : σ ↦ ∏ j : Fin m, X (i, j) ^ α j) π, ← aeval_rename,
    esymm_isSymmetric σ R k π]

@[simp]
theorem aeval_esymmMonomial {σ : Type*} [Fintype σ] {m : ℕ} {R S : Type*} [CommSemiring R]
    [CommSemiring S] [Algebra R S] (v : σ × Fin m → S) (k : ℕ) (α : Fin m → ℕ) :
    aeval v (esymmMonomial σ m R k α) =
      (Finset.univ.val.map (fun i : σ ↦ ∏ j : Fin m, v (i, j) ^ α j)).esymm k := by
  rw [esymmMonomial_def, comp_aeval_apply]; simp [aeval_esymm_eq_multiset_esymm]

@[simp]
theorem esymmMonomial_zero (σ : Type*) [Fintype σ] (m : ℕ) (R : Type*) [CommSemiring R]
    (α : Fin m → ℕ) : esymmMonomial σ m R 0 α = 1 := by
  rw [esymmMonomial_def, esymm_zero, map_one]

theorem esymmMonomial_eq_zero_of_lt {σ : Type*} [Fintype σ] {m : ℕ} {R : Type*} [CommSemiring R]
    {k : ℕ} (hk : Fintype.card σ < k) (α : Fin m → ℕ) :
    esymmMonomial σ m R k α = 0 := by
  rw [esymmMonomial_def, esymm_eq_sum_monomial,
    Finset.powersetCard_eq_empty.mpr (by simpa using hk), Finset.sum_empty, map_zero]

/-- **GCD reduction lemma**: for any `t, d : ℕ` and exponent `γ : Fin m → ℕ`,
`esymmMonomial σ m R t (fun j ↦ d * γ j)` lies in the `R`-subalgebra generated by
`{esymmMonomial σ m R u γ | u ∈ Set.Icc 1 (t * d)}`. -/
theorem esymmMonomial_smul_mem_adjoin (σ : Type*) [Fintype σ] (m : ℕ) (R : Type*) [CommRing R]
    (t d : ℕ) (γ : Fin m → ℕ) :
    esymmMonomial σ m R t (fun j ↦ d * γ j) ∈
      Algebra.adjoin R {esymmMonomial σ m R u γ | u ∈ Set.Icc 1 (t * d)} := by
  classical
  let n := Fintype.card σ
  let f : MvPolynomial σ ℤ := aeval (fun i : σ ↦ X i ^ d) (esymm σ ℤ t)
  have hf_sym : f.IsSymmetric := fun π ↦ by
    rw [comp_aeval_apply]; simp only [map_pow, rename_X]
    rw [← Function.comp_def (fun i : σ ↦ (X i : MvPolynomial σ ℤ) ^ d) π, ← aeval_rename,
      esymm_isSymmetric σ ℤ t π]
  let P : MvPolynomial (Fin n) ℤ := (esymmAlgEquiv σ ℤ rfl).symm ⟨f, hf_sym⟩
  have hP : aeval (fun j : Fin n ↦ esymm σ ℤ ((j : ℕ) + 1)) P = f := by
    have h1 := congrArg Subtype.val ((esymmAlgEquiv σ ℤ rfl).apply_symm_apply ⟨f, hf_sym⟩)
    rwa [esymmAlgEquiv_apply, esymmAlgHom_apply] at h1
  let w : Fin n → ℕ := fun j ↦ (j : ℕ) + 1
  have hhom_f : f.IsWeightedHomogeneous (1 : σ → ℕ) (t * d) := by
    have h3 : f.IsHomogeneous (d * t) :=
      (isHomogeneous_esymm t).aeval _ fun i ↦ isHomogeneous_X_pow i d
    rwa [mul_comm d t] at h3
  have hhom_es : ∀ j : Fin n, (esymm σ ℤ ((j : ℕ) + 1)).IsWeightedHomogeneous 1 (w j) :=
    fun j ↦ isHomogeneous_esymm ((j : ℕ) + 1)
  let Q : MvPolynomial (Fin n) ℤ := weightedHomogeneousComponent w (t * d) P
  have hQ : aeval (fun j : Fin n ↦ esymm σ ℤ ((j : ℕ) + 1)) Q = f := by
    rw [← weightedHomogeneousComponent_aeval hhom_es P (t * d), hP,
      hhom_f.weightedHomogeneousComponent_same]
  let ψ : MvPolynomial σ ℤ →+* MvPolynomial (σ × Fin m) R :=
    eval₂Hom (C.comp (Int.castRingHom R)) (fun i : σ ↦ ∏ j : Fin m, X (i, j) ^ γ j)
  have hψ_esymm : ∀ u : ℕ, ψ (esymm σ ℤ u) = esymmMonomial σ m R u γ := fun u ↦ by
    rw [esymmMonomial_def, aeval_eq_eval₂Hom, ← map_esymm σ ℤ u (Int.castRingHom R),
      eval₂Hom_map_hom]; rfl
  have hψ_f : ψ f = esymmMonomial σ m R t (fun j ↦ d * γ j) := by
    dsimp only [f]
    rw [aeval_eq_eval₂Hom, map_eval₂Hom, esymmMonomial_def, aeval_eq_eval₂Hom,
      ← map_esymm σ ℤ t (Int.castRingHom R), eval₂Hom_map_hom, algebraMap_eq]
    refine congr_arg₂ (fun a b ↦ eval₂Hom a b (esymm σ ℤ t)) ?_ ?_
    · ext z; simp [ψ]
    · funext i; simp [ψ, ← Finset.prod_pow, ← pow_mul, mul_comm]
  rw [← hψ_f, ← hQ, Q.as_sum, map_sum, map_sum]
  refine Subalgebra.sum_mem _ fun c hc ↦ ?_
  have hwc : Finsupp.weight w c = t * d :=
    (mem_weightedHomogeneousSubmodule _ _ _ _).mp (weightedHomogeneousComponent_mem w P (t * d))
      (mem_support_iff.mp hc)
  rw [aeval_monomial, map_mul, map_finsuppProd]
  refine Subalgebra.mul_mem _ (by rw [algebraMap_eq]; simp [ψ]) ?_
  refine Subalgebra.prod_mem _ fun j hj ↦ ?_
  dsimp only; rw [map_pow, hψ_esymm]
  refine Subalgebra.pow_mem _
    (Algebra.subset_adjoin (Set.mem_ofPred.mpr ⟨(j : ℕ) + 1, ⟨Nat.succ_pos _, ?_⟩, rfl⟩)) _
  calc (j : ℕ) + 1 = 1 * w j := (one_mul _).symm
    _ ≤ c j * w j := Nat.mul_le_mul_right _ (Nat.pos_of_ne_zero (Finsupp.mem_support_iff.mp hj))
    _ ≤ ∑ l ∈ c.support, c l * w l :=
      Finset.single_le_sum (f := fun l ↦ c l * w l) (fun _ _ ↦ Nat.zero_le _) hj
    _ = t * d := by simpa [Finsupp.weight_apply, Finsupp.sum] using hwc

private lemma gcd_div_gcd_eq_one {m : ℕ} {α : Fin m → ℕ} (hne : ∑ j : Fin m, α j ≠ 0) :
    Finset.univ.gcd (fun j : Fin m ↦ α j / Finset.univ.gcd α) = 1 := by
  let d := Finset.univ.gcd α
  have hd_pos : 0 < d := Nat.pos_of_ne_zero fun hd0 ↦ hne <| Finset.sum_eq_zero fun j _ ↦ by
    have hdvd : d ∣ α j := Finset.gcd_dvd (Finset.mem_univ j)
    simpa [hd0] using hdvd
  refine Nat.eq_one_of_dvd_one ((Nat.mul_dvd_mul_iff_left hd_pos).mp ?_)
  simpa only [mul_one] using Finset.dvd_gcd fun j _ ↦ by
    have hmul : d * (α j / d) = α j := Nat.mul_div_cancel' (Finset.gcd_dvd (Finset.mem_univ j))
    conv_rhs => rw [← hmul]
    exact Nat.mul_dvd_mul_left d (Finset.gcd_dvd (Finset.mem_univ j))

section PowerSeriesConstruction

private noncomputable def evalSeriesHom {m : ℕ} {F : Type*} [CommRing F] (a : Fin m → F) :
    MvPowerSeries (Fin m) ℤ →+* MvPowerSeries (Fin m) F where
  toFun f β := (f.coeff β : F) * ∏ j : Fin m, a j ^ β j
  map_one' := by
    classical
    ext β
    change ((1 : MvPowerSeries (Fin m) ℤ).coeff β : F) * ∏ j : Fin m, a j ^ β j =
      (1 : MvPowerSeries (Fin m) F).coeff β
    rw [MvPowerSeries.coeff_one, MvPowerSeries.coeff_one]
    split_ifs with h <;> simp [h]
  map_zero' := by
    ext β
    change ((0 : MvPowerSeries (Fin m) ℤ).coeff β : F) * ∏ j : Fin m, a j ^ β j =
      (0 : MvPowerSeries (Fin m) F).coeff β
    simp
  map_add' f g := by
    ext β
    change ((f + g).coeff β : F) * ∏ j : Fin m, a j ^ β j =
      ((f.coeff β : F) * ∏ j : Fin m, a j ^ β j) + (g.coeff β : F) * ∏ j : Fin m, a j ^ β j
    simp [add_mul]
  map_mul' f g := by
    classical
    ext β
    let f' : MvPowerSeries (Fin m) F := fun γ ↦ (f.coeff γ : F) * ∏ j : Fin m, a j ^ γ j
    let g' : MvPowerSeries (Fin m) F := fun γ ↦ (g.coeff γ : F) * ∏ j : Fin m, a j ^ γ j
    change ((f * g).coeff β : F) * ∏ j : Fin m, a j ^ β j = (f' * g').coeff β
    rw [MvPowerSeries.coeff_mul, Int.cast_sum, Finset.sum_mul, MvPowerSeries.coeff_mul]
    refine Finset.sum_congr rfl fun p hp ↦ ?_
    have hpβ : p.1 + p.2 = β := Finset.mem_antidiagonal.mp hp
    have hprod : ∏ j : Fin m, a j ^ β j =
        (∏ j : Fin m, a j ^ p.1 j) * ∏ j : Fin m, a j ^ p.2 j := by
      rw [← Finset.prod_mul_distrib]
      exact Finset.prod_congr rfl fun j _ ↦ by rw [← pow_add, ← add_apply, hpβ]
    change ↑(f.coeff p.1 * g.coeff p.2) * ∏ j : Fin m, a j ^ β j =
      ((f.coeff p.1 : F) * ∏ j : Fin m, a j ^ p.1 j) *
        ((g.coeff p.2 : F) * ∏ j : Fin m, a j ^ p.2 j)
    rw [Int.cast_mul, hprod]; ring

private lemma evalSeriesHom_apply_coeff {m : ℕ} {F : Type*} [CommRing F] (a : Fin m → F)
    (f : MvPowerSeries (Fin m) ℤ) (β : Fin m →₀ ℕ) :
    (evalSeriesHom a f).coeff β = (f.coeff β : F) * ∏ j : Fin m, a j ^ β j := by rfl

private lemma evalSeriesHom_monomial {m : ℕ} {F : Type*} [CommRing F] (a : Fin m → F)
    (β : Fin m →₀ ℕ) :
    evalSeriesHom a (MvPowerSeries.monomial β 1) =
      MvPowerSeries.monomial β (∏ j : Fin m, a j ^ β j) := by
  classical
  ext γ
  rw [evalSeriesHom_apply_coeff, MvPowerSeries.coeff_monomial, MvPowerSeries.coeff_monomial]
  split_ifs with h <;> simp [h]

private lemma evalSeriesHom_X {m : ℕ} {F : Type*} [CommRing F] (a : Fin m → F) (j : Fin m) :
    evalSeriesHom a (MvPowerSeries.X j) = MvPowerSeries.C (a j) * MvPowerSeries.X j := by
  classical
  rw [MvPowerSeries.X_def, evalSeriesHom_monomial]
  have hprod : (∏ l : Fin m, a l ^ (Finsupp.single j 1 l)) = a j := by
    rw [Finset.prod_eq_single j]
    · simp
    · intro l _ hlj; simp [hlj.symm]
    · intro hnot; exact False.elim (hnot (Finset.mem_univ j))
  rw [hprod, MvPowerSeries.X_def, ← MvPowerSeries.monomial_zero_eq_C_apply,
    MvPowerSeries.monomial_mul_monomial, zero_add, mul_one]

private lemma coeff_mul_one_add_monomial {m : ℕ} (F : MvPowerSeries (Fin m) ℤ)
    (h0 : F.coeff 0 = 1) {β γ : Fin m →₀ ℕ} (hγ : γ.degree ≤ β.degree) :
    (F * (1 + MvPowerSeries.monomial β 1)).coeff γ = F.coeff γ + if γ = β then 1 else 0 := by
  classical
  rw [mul_add, mul_one, map_add, MvPowerSeries.coeff_mul_monomial]; congr 1
  by_cases hγβ : γ = β
  · subst hγβ; simp [h0]
  · split_ifs with hle
    · exfalso; apply hγβ
      have hsum := map_add (Finsupp.degree (σ := Fin m) (R := ℕ)) β (γ - β)
      rw [add_tsub_cancel_of_le hle] at hsum
      rw [← add_tsub_cancel_of_le hle, (Finsupp.degree_eq_zero_iff (γ - β)).mp (by omega),
        add_zero]
    · rfl

private lemma coeff_mul_one_add_monomial_pow' {m : ℕ} (F : MvPowerSeries (Fin m) ℤ)
    (h0 : F.coeff 0 = 1) {β : Fin m →₀ ℕ} (hβ : 0 < β.degree) (k : ℕ) :
    (F * (1 + MvPowerSeries.monomial β 1) ^ k).coeff 0 = 1 ∧
      ∀ γ : Fin m →₀ ℕ, γ.degree ≤ β.degree →
        (F * (1 + MvPowerSeries.monomial β 1) ^ k).coeff γ =
          F.coeff γ + if γ = β then (k : ℤ) else 0 := by
  induction k with
  | zero => simp [h0]
  | succ k ih =>
    have h0' : (F * (1 + MvPowerSeries.monomial β 1) ^ k *
        (1 + MvPowerSeries.monomial β 1)).coeff 0 = 1 := by
      rw [coeff_mul_one_add_monomial _ ih.1 (Nat.zero_le _)]
      have h0ne : (0 : Fin m →₀ ℕ) ≠ β := fun h ↦ by simp [← h] at hβ
      simp [h0ne, ih.1]
    refine ⟨by simpa [pow_succ, mul_assoc] using h0', fun γ hγ ↦ ?_⟩
    rw [pow_succ, ← mul_assoc, coeff_mul_one_add_monomial _ ih.1 hγ, ih.2 γ hγ]
    split_ifs <;> push_cast <;> ring

private lemma coeff_mul_prod_one_add_monomial {m : ℕ} (F : MvPowerSeries (Fin m) ℤ)
    (h0 : F.coeff 0 = 1) (T : Finset (Fin m →₀ ℕ)) (k : (Fin m →₀ ℕ) → ℕ) {d : ℕ}
    (hd : 0 < d) (hT : ∀ β ∈ T, β.degree = d) :
    (F * ∏ β ∈ T, (1 + MvPowerSeries.monomial β 1) ^ k β).coeff 0 = 1 ∧
      ∀ γ : Fin m →₀ ℕ, γ.degree ≤ d →
        (F * ∏ β ∈ T, (1 + MvPowerSeries.monomial β 1) ^ k β).coeff γ =
          F.coeff γ + if γ ∈ T then (k γ : ℤ) else 0 := by
  classical
  induction T using Finset.induction with
  | empty => simp [h0]
  | insert β T hnot ih =>
    have hβ : β.degree = d := hT β (Finset.mem_insert_self β T)
    have ih' := ih fun b hb ↦ hT b (Finset.mem_insert_of_mem hb)
    have hpow := coeff_mul_one_add_monomial_pow'
      (F * ∏ b ∈ T, (1 + MvPowerSeries.monomial b 1) ^ k b) ih'.1 (hβ ▸ hd) (k β)
    have hrew : F * ∏ b ∈ insert β T, (1 + MvPowerSeries.monomial b 1) ^ k b =
        (F * ∏ b ∈ T, (1 + MvPowerSeries.monomial b 1) ^ k b) *
          (1 + MvPowerSeries.monomial β 1) ^ k β := by
      rw [Finset.prod_insert hnot, mul_comm ((1 + MvPowerSeries.monomial β 1) ^ k β), mul_assoc]
    refine ⟨hrew ▸ hpow.1, fun γ hγ ↦ ?_⟩
    rw [hrew, hpow.2 γ (hβ ▸ hγ), ih'.2 γ hγ]
    by_cases hγβ : γ = β
    · subst hγβ; simp [hnot]
    · simp [hγβ]

private lemma constantCoeff_prod_one_add_monomial {m : ℕ} (S : Finset (Fin m →₀ ℕ))
    (c : (Fin m →₀ ℕ) → ℕ) (hS : ∀ β ∈ S, 1 ≤ β.degree) :
    (∏ β ∈ S, (1 + MvPowerSeries.monomial β (1 : ℤ)) ^ c β).constantCoeff = 1 := by
  rw [map_prod]
  refine Finset.prod_eq_one fun β hβ ↦ ?_
  rw [map_pow, map_add, map_one]
  have hβ0 : β ≠ 0 := fun h0 ↦ by have := hS β hβ; simp [h0] at this
  have hm0 : (MvPowerSeries.monomial β (1 : ℤ)).constantCoeff = 0 :=
    MvPowerSeries.coeff_monomial_ne (Ne.symm hβ0) 1
  rw [hm0, add_zero, one_pow]

private lemma exists_linear_factorization_trunc (m n : ℕ) :
    ∃ (S : Finset (Fin m →₀ ℕ)) (cPos cNeg : (Fin m →₀ ℕ) → ℕ),
      (∀ β ∈ S, 1 ≤ β.degree ∧ β.degree ≤ n) ∧
      ∀ γ : Fin m →₀ ℕ, γ.degree ≤ n →
        ((1 + ∑ j : Fin m, (MvPowerSeries.X j : MvPowerSeries (Fin m) ℤ)) *
            ∏ β ∈ S, (1 + (MvPowerSeries.monomial β (1 : ℤ))) ^ cNeg β).coeff γ =
          (∏ β ∈ S, (1 + (MvPowerSeries.monomial β (1 : ℤ))) ^ cPos β).coeff γ := by
  classical
  let L : MvPowerSeries (Fin m) ℤ := 1 + ∑ j : Fin m, MvPowerSeries.X j
  induction n with
  | zero =>
    refine ⟨∅, fun _ ↦ 0, fun _ ↦ 0, fun _ h ↦ False.elim (Finset.notMem_empty _ h),
      fun γ hγ ↦ ?_⟩
    rw [(Finsupp.degree_eq_zero_iff γ).mp (Nat.eq_zero_of_le_zero hγ)]; simp
  | succ d ih =>
    obtain ⟨S, cPos, cNeg, hSdeg, heq⟩ := ih
    let S_eq : Finset (Fin m →₀ ℕ) :=
      ((Fintype.piFinset fun _ : Fin m ↦ Finset.range (d + 2)).image
        Finsupp.equivFunOnFinite.symm).filter (fun β ↦ β.degree = d + 1)
    have hS_eq_mem : ∀ β : Fin m →₀ ℕ, β ∈ S_eq ↔ β.degree = d + 1 := fun β ↦ by
      simp only [S_eq, Finset.mem_filter, Finset.mem_image, Fintype.mem_piFinset,
        Finset.mem_range]
      refine ⟨fun h ↦ h.2, fun hdeg ↦ ⟨⟨fun j ↦ β j, fun j ↦ Nat.lt_succ_of_le ?_, ?_⟩, hdeg⟩⟩
      · exact hdeg ▸ Finsupp.le_degree j β
      · ext j; simp
    have hdisj : Disjoint S S_eq := Finset.disjoint_left.mpr fun β hβS hβeq ↦ by
      have h1 := (hSdeg β hβS).2; have h2 := (hS_eq_mem β).mp hβeq; omega
    let P : MvPowerSeries (Fin m) ℤ := L * ∏ β ∈ S, (1 + MvPowerSeries.monomial β 1) ^ cNeg β
    let Q : MvPowerSeries (Fin m) ℤ := ∏ β ∈ S, (1 + MvPowerSeries.monomial β 1) ^ cPos β
    let cPos' : (Fin m →₀ ℕ) → ℕ := fun β ↦
      if β ∈ S_eq then (P.coeff β - Q.coeff β).toNat else cPos β
    let cNeg' : (Fin m →₀ ℕ) → ℕ := fun β ↦
      if β ∈ S_eq then (Q.coeff β - P.coeff β).toNat else cNeg β
    refine ⟨S ∪ S_eq, cPos', cNeg', fun β hβ ↦ ?_, fun γ hγ ↦ ?_⟩
    · rcases Finset.mem_union.mp hβ with hβS | hβeq
      · exact ⟨(hSdeg β hβS).1, (hSdeg β hβS).2.trans (Nat.le_succ d)⟩
      · rw [(hS_eq_mem β).mp hβeq]; omega
    · have hsplit : ∀ c c' : (Fin m →₀ ℕ) → ℕ, (∀ β ∈ S, c' β = c β) →
          ∏ β ∈ S ∪ S_eq, (1 + MvPowerSeries.monomial β (1 : ℤ)) ^ c' β =
            (∏ β ∈ S, (1 + MvPowerSeries.monomial β 1) ^ c β) *
              ∏ β ∈ S_eq, (1 + MvPowerSeries.monomial β 1) ^ c' β := fun c c' hc ↦ by
        rw [Finset.prod_union hdisj]; congr 1
        exact Finset.prod_congr rfl fun β hβ ↦ by rw [hc β hβ]
      rw [hsplit cNeg cNeg' (fun β hβ ↦ by
          dsimp only [cNeg']; split_ifs with h
          · exact False.elim (Finset.disjoint_left.mp hdisj hβ h)
          · rfl),
        hsplit cPos cPos' (fun β hβ ↦ by
          dsimp only [cPos']; split_ifs with h
          · exact False.elim (Finset.disjoint_left.mp hdisj hβ h)
          · rfl), ← mul_assoc]
      change (P * ∏ β ∈ S_eq, (1 + MvPowerSeries.monomial β 1) ^ cNeg' β).coeff γ =
        (Q * ∏ β ∈ S_eq, (1 + MvPowerSeries.monomial β 1) ^ cPos' β).coeff γ
      have hQ0 : Q.coeff 0 = 1 :=
        constantCoeff_prod_one_add_monomial S cPos (fun β hβ ↦ (hSdeg β hβ).1)
      have hP0 : P.coeff 0 = 1 := (heq 0 (Nat.zero_le d)).trans hQ0
      have hTdeg : ∀ β ∈ S_eq, β.degree = d + 1 := fun β hβ ↦ (hS_eq_mem β).mp hβ
      rw [(coeff_mul_prod_one_add_monomial P hP0 S_eq cNeg' (Nat.succ_pos d) hTdeg).2 γ hγ,
        (coeff_mul_prod_one_add_monomial Q hQ0 S_eq cPos' (Nat.succ_pos d) hTdeg).2 γ hγ]
      by_cases hγmem : γ ∈ S_eq
      · dsimp only [cNeg', cPos']; split_ifs; omega
      · split_ifs
        rw [add_zero, add_zero]
        exact heq γ (Nat.lt_succ_iff.mp (lt_of_le_of_ne hγ fun he ↦ hγmem ((hS_eq_mem γ).mpr he)))

end PowerSeriesConstruction

private lemma prod_one_add_eq_sum_esymm {ι R : Type*} [Fintype ι] [CommSemiring R]
    (f : ι → R) :
    ∏ i : ι, (1 + f i) = ∑ k ∈ Finset.range (Fintype.card ι + 1),
      (Finset.univ.val.map f).esymm k := by
  classical
  rw [Finset.prod_one_add]
  have hp : (Finset.univ : Finset ι).powerset =
      (Finset.range (Fintype.card ι + 1)).biUnion
        (fun k ↦ (Finset.univ : Finset ι).powersetCard k) := by
    ext t
    simp only [Finset.mem_powerset, Finset.mem_biUnion, Finset.mem_range, Finset.mem_powersetCard,
      Finset.subset_univ, true_and]
    exact ⟨fun _ ↦ ⟨t.card, Nat.lt_succ_of_le (Finset.card_le_univ t), rfl⟩, fun _ ↦ trivial⟩
  rw [hp, Finset.sum_biUnion]
  · refine Finset.sum_congr rfl fun k _ ↦ ?_; rw [Finset.esymm_map_val]
  · intro a _ b _ hab; dsimp [Function.onFun]; rw [Finset.disjoint_left]; intro t hta htb
    exact hab ((Finset.mem_powersetCard.mp hta).2.symm.trans (Finset.mem_powersetCard.mp htb).2)

private lemma truncTotal_prod_one_add_monomial {σ : Type*} [Fintype σ] {m n : ℕ} {F : Type*}
    [Field F] (v w : σ × Fin m → F)
    (heq_mono : ∀ (k : ℕ) (α : Fin m → ℕ), 1 ≤ k → 1 ≤ ∑ j : Fin m, α j →
      k * (∑ j : Fin m, α j) ≤ Fintype.card σ →
      aeval v (esymmMonomial σ m F k α) = aeval w (esymmMonomial σ m F k α))
    (hcard : n = Fintype.card σ) {β : Fin m →₀ ℕ} (hβ1 : 1 ≤ β.degree) :
    (∏ i : σ, evalSeriesHom (fun j ↦ v (i, j)) (1 + MvPowerSeries.monomial β 1)).truncTotal
        (n + 1) =
      (∏ i : σ, evalSeriesHom (fun j ↦ w (i, j)) (1 + MvPowerSeries.monomial β 1)).truncTotal
        (n + 1) := by
  classical
  have hprod : ∀ u : σ × Fin m → F,
      ∏ i : σ, evalSeriesHom (fun j ↦ u (i, j)) (1 + MvPowerSeries.monomial β 1) =
        ∑ k ∈ Finset.range (Fintype.card σ + 1),
          MvPowerSeries.monomial (k • β) (aeval u (esymmMonomial σ m F k β)) := fun u ↦ by
    have hfac : ∀ i : σ, evalSeriesHom (fun j ↦ u (i, j)) (1 + MvPowerSeries.monomial β 1) =
          1 + MvPowerSeries.monomial β (∏ j : Fin m, u (i, j) ^ β j) := fun i ↦ by
      rw [map_add, map_one, evalSeriesHom_monomial]
    simp_rw [hfac, prod_one_add_eq_sum_esymm, Finset.esymm_map_val, aeval_esymmMonomial,
      Finset.esymm_map_val]
    refine Finset.sum_congr rfl fun k _ ↦ ?_; rw [map_sum]
    refine Finset.sum_congr rfl fun t ht ↦ ?_
    rw [MvPowerSeries.prod_monomial, Finset.sum_const, (Finset.mem_powersetCard.mp ht).2]
  rw [hprod v, hprod w, map_sum, map_sum]
  refine Finset.sum_congr rfl fun k _ ↦ ?_
  ext γ; rw [MvPowerSeries.coeff_truncTotal_eq_ite, MvPowerSeries.coeff_truncTotal_eq_ite]
  split_ifs with hγ
  · by_cases hk0 : k = 0
    · subst hk0; simp
    · have hdeg : β.degree = ∑ j : Fin m, β j := Finsupp.degree_eq_sum β
      by_cases hle : k * (∑ j : Fin m, β j) ≤ Fintype.card σ
      · rw [heq_mono k β (Nat.one_le_iff_ne_zero.mpr hk0) (by omega) hle]
      · have hgt : n + 1 ≤ (k • β).degree := by rw [map_nsmul, smul_eq_mul, hdeg]; omega
        rw [MvPowerSeries.coeff_monomial, MvPowerSeries.coeff_monomial]
        split_ifs with heqγ
        · exfalso; subst heqγ; omega
        · rfl
  · rfl

private lemma truncTotal_mul_eq {m n : ℕ} {R : Type*} [CommSemiring R]
    {f₁ f₂ g₁ g₂ : MvPowerSeries (Fin m) R}
    (h1 : f₁.truncTotal (n + 1) = g₁.truncTotal (n + 1))
    (h2 : f₂.truncTotal (n + 1) = g₂.truncTotal (n + 1)) :
    (f₁ * f₂).truncTotal (n + 1) = (g₁ * g₂).truncTotal (n + 1) := by
  ext γ; rw [MvPowerSeries.coeff_truncTotal_eq_ite, MvPowerSeries.coeff_truncTotal_eq_ite]
  split_ifs with hγ
  · rw [← MvPowerSeries.coeff_truncTotal_mul_truncTotal_eq_coeff_mul f₁ f₂ hγ,
      ← MvPowerSeries.coeff_truncTotal_mul_truncTotal_eq_coeff_mul g₁ g₂ hγ, h1, h2]
  · rfl

private lemma truncTotal_finset_prod_eq {α : Type*} {m n : ℕ} {R : Type*} [CommSemiring R]
    {s : Finset α} (f g : α → MvPowerSeries (Fin m) R)
    (h : ∀ x ∈ s, (f x).truncTotal (n + 1) = (g x).truncTotal (n + 1)) :
    (∏ x ∈ s, f x).truncTotal (n + 1) = (∏ x ∈ s, g x).truncTotal (n + 1) := by
  classical
  induction s using Finset.induction with
  | empty => simp
  | insert a s hnot ih =>
    rw [Finset.prod_insert hnot, Finset.prod_insert hnot]
    exact truncTotal_mul_eq (h a (Finset.mem_insert_self a s))
      (ih fun x hx ↦ h x (Finset.mem_insert_of_mem hx))

private lemma truncTotal_cancel_unit {m n : ℕ} {F : Type*} [Field F]
    {f g u : MvPowerSeries (Fin m) F} (hu : u.constantCoeff ≠ 0)
    (hmul : (f * u).truncTotal (n + 1) = (g * u).truncTotal (n + 1)) :
    f.truncTotal (n + 1) = g.truncTotal (n + 1) := by
  have hord : ((n + 1 : ℕ) : ℕ∞) ≤ ((f - g) * u).order := by
    refine MvPowerSeries.nat_le_order fun γ hγ ↦ ?_
    rw [sub_mul, map_sub]
    have hc := congrArg (fun p : MvPolynomial (Fin m) F ↦ p.coeff γ) hmul
    rw [MvPowerSeries.coeff_truncTotal _ hγ, MvPowerSeries.coeff_truncTotal _ hγ] at hc
    exact sub_eq_zero.mpr hc
  have hfg : ((n + 1 : ℕ) : ℕ∞) ≤ (f - g).order := by
    rw [show f - g = ((f - g) * u) * u⁻¹ by
      rw [mul_assoc, MvPowerSeries.mul_inv_cancel u hu, mul_one]]
    exact hord.trans (le_trans (le_add_of_nonneg_right bot_le) MvPowerSeries.le_order_mul)
  ext γ; rw [MvPowerSeries.coeff_truncTotal_eq_ite, MvPowerSeries.coeff_truncTotal_eq_ite]
  split_ifs with hγ
  · exact sub_eq_zero.mp (by simpa using
      MvPowerSeries.coeff_of_lt_order (lt_of_lt_of_le (Nat.cast_lt.mpr hγ) hfg))
  · rfl

private lemma aeval_sum_eq_prod_linear_coeff {σ : Type*} [Fintype σ] {m : ℕ} {F : Type*} [Field F]
    (v : σ × Fin m → F) (α : Fin m → ℕ) (hle : ∑ j : Fin m, α j ≤ Fintype.card σ) :
    (∏ i : σ, evalSeriesHom (fun j ↦ v (i, j)) (1 + ∑ j : Fin m, MvPowerSeries.X j)).coeff
        (Finsupp.equivFunOnFinite.symm α) =
      aeval v (polarizedEsymm σ m F (∑ j : Fin m, α j) α) := by
  classical
  let k := ∑ j : Fin m, α j
  let ψ : MvPolynomial (σ × Fin m) F →ₐ[F] MvPowerSeries (Fin m) F :=
    aeval (fun p : σ × Fin m ↦ MvPowerSeries.C (v p) * MvPowerSeries.X p.2)
  have hL : ∏ i : σ, evalSeriesHom (fun j ↦ v (i, j)) (1 + ∑ j : Fin m, MvPowerSeries.X j) =
      ∑ r ∈ Finset.range (Fintype.card σ + 1),
        ψ (aeval (fun i : σ ↦ ∑ j : Fin m, (X (i, j) : MvPolynomial (σ × Fin m) F))
          (esymm σ F r)) := by
    have hfac : ∀ i : σ, evalSeriesHom (fun j ↦ v (i, j)) (1 + ∑ j : Fin m, MvPowerSeries.X j) =
        1 + ∑ j : Fin m, MvPowerSeries.C (v (i, j)) * MvPowerSeries.X j := fun i ↦ by
      simp [evalSeriesHom_X]
    simp_rw [hfac, prod_one_add_eq_sum_esymm]
    refine Finset.sum_congr rfl fun r _ ↦ ?_
    rw [comp_aeval_apply, aeval_esymm_eq_multiset_esymm]; simp [ψ]
  have hψ_pol : ∀ (r : ℕ) (β : Fin m → ℕ),
      ψ (polarizedEsymm σ m F r β) =
        MvPowerSeries.monomial (Finsupp.equivFunOnFinite.symm β)
          (aeval v (polarizedEsymm σ m F r β)) := fun r β ↦ by
    let p_r : MvPolynomial (σ × Fin m) F :=
      aeval (fun i : σ ↦ ∑ j : Fin m, X (i, j)) (esymm σ F r)
    rw [polarizedEsymm_def, map_sum, map_sum]
    have hterm : ∀ d ∈ p_r.support.filter (fun d ↦ ∀ j : Fin m, multidegree d j = β j),
        ψ (monomial d (p_r.coeff d)) =
          MvPowerSeries.monomial (Finsupp.equivFunOnFinite.symm β)
            (aeval v (monomial d (p_r.coeff d))) := fun d hd ↦ by
      have hmd := (Finset.mem_filter.mp hd).2
      rw [monomial_eq, map_mul, map_mul, aeval_C, aeval_C, map_finsuppProd, map_finsuppProd,
        Finsupp.prod, Finsupp.prod]
      simp only [ψ, map_pow, aeval_X, mul_pow, Finset.prod_mul_distrib, MvPowerSeries.X_pow_eq]
      have hsum_single : ∑ p ∈ d.support, Finsupp.single p.2 (d p) =
          Finsupp.equivFunOnFinite.symm β := by
        ext j; rw [sum_apply]
        simp only [Finsupp.single_apply, Finsupp.equivFunOnFinite_symm_apply_apply]
        rw [← hmd j, multidegree_def, Finsupp.sum]
        exact Finset.sum_congr rfl fun p _ ↦ by
          by_cases h : p.2 = j
          · rw [ite_eq_left h.symm, ite_eq_left h]
          · rw [ite_eq_right (Ne.symm h), ite_eq_right h]
      rw [MvPowerSeries.prod_monomial, hsum_single, MvPowerSeries.algebraMap_apply,
        Algebra.algebraMap_self, RingHom.id_apply, Finset.prod_const_one]
      simp_rw [← map_pow]
      rw [← map_prod, ← MvPowerSeries.monomial_zero_eq_C_apply,
        ← MvPowerSeries.monomial_zero_eq_C_apply, MvPowerSeries.monomial_mul_monomial,
        MvPowerSeries.monomial_mul_monomial, zero_add, zero_add, mul_one]
    rw [Finset.sum_congr rfl hterm, ← map_sum]
  rw [hL, map_sum, Finset.sum_eq_single k]
  · rw [aeval_sum_esymm_eq_sum_polarizedEsymm, map_sum, map_sum]
    simp_rw [hψ_pol]
    have hmem : α ∈ (Fintype.piFinset fun _ : Fin m ↦ Finset.range (k + 1)).filter
        (fun β ↦ ∑ j : Fin m, β j = k) :=
      Finset.mem_filter.mpr ⟨Fintype.mem_piFinset.mpr fun j ↦ Finset.mem_range.mpr
        (Nat.lt_succ_of_le (Finset.single_le_sum (fun _ _ ↦ Nat.zero_le _)
          (Finset.mem_univ j))), rfl⟩
    rw [Finset.sum_eq_single α]
    · dsimp only [k]; simp
    · intro β _ hne; rw [MvPowerSeries.coeff_monomial_ne]
      exact fun hsym ↦ hne (Finsupp.equivFunOnFinite.symm.injective hsym).symm
    · intro hnot; exact False.elim (hnot hmem)
  · intro r _ hrk
    rw [aeval_sum_esymm_eq_sum_polarizedEsymm, map_sum, map_sum]
    simp_rw [hψ_pol, MvPowerSeries.coeff_monomial]
    refine Finset.sum_eq_zero fun β hβ ↦ ?_
    split_ifs with heq
    · exact absurd (Finsupp.equivFunOnFinite.symm.injective heq.symm)
        fun hβα ↦ hrk (by rw [← (Finset.mem_filter.mp hβ).2, hβα])
    · rfl
  · intro hnot; exact False.elim (hnot (Finset.mem_range.mpr (Nat.lt_succ_of_le hle)))

/-- **Amitsur–Domokos separating theorem**: over any field `F`, the monomial-elementary symmetric
polynomials `esymmMonomial σ m F k α` with `1 ≤ k`, `Finset.univ.gcd α = 1`, and
`k * (∑ j : Fin m, α j) ≤ Fintype.card σ` form a multisymmetric separating set. -/
theorem isMultisymmSeparating_esymmMonomial (σ : Type*) [Fintype σ] (m : ℕ) (F : Type*)
    [Field F] :
    IsMultisymmSeparating σ (Fin m) F
      {esymmMonomial σ m F k α |
        (k : ℕ) (α : Fin m → ℕ) (_ : 1 ≤ k) (_ : Finset.univ.gcd α = 1)
          (_ : k * (∑ j : Fin m, α j) ≤ Fintype.card σ)} := by
  refine ⟨?_, fun v w heq ↦ ?_⟩
  · rintro _ ⟨k, α, -, -, -, rfl⟩; exact isMultisymmetric_esymmMonomial σ m F k α
  · have heq_mono : ∀ (k : ℕ) (α : Fin m → ℕ), 1 ≤ k → 1 ≤ ∑ j : Fin m, α j →
        k * (∑ j : Fin m, α j) ≤ Fintype.card σ →
        aeval v (esymmMonomial σ m F k α) = aeval w (esymmMonomial σ m F k α) := by
      intro k α hk hsum hle
      let d := Finset.univ.gcd α; let γ : Fin m → ℕ := fun j ↦ α j / d
      have hα_eq : α = fun j ↦ d * γ j := funext fun j ↦
        (Nat.mul_div_cancel' (Finset.gcd_dvd (Finset.mem_univ j))).symm
      have hgcdγ : Finset.univ.gcd γ = 1 := gcd_div_gcd_eq_one (by omega)
      have hsum_eq : ∑ j : Fin m, α j = d * ∑ j : Fin m, γ j := by
        conv_lhs => rw [hα_eq]
        rw [← Finset.mul_sum]
      have hsub : Algebra.adjoin F {esymmMonomial σ m F u γ | u ∈ Set.Icc 1 (k * d)} ≤
          AlgHom.equalizer (aeval v : MvPolynomial (σ × Fin m) F →ₐ[F] F) (aeval w) := by
        refine Algebra.adjoin_le ?_; rintro _ ⟨u, hu, rfl⟩
        refine heq _ ⟨u, γ, hu.1, hgcdγ, ?_, rfl⟩
        calc u * (∑ j : Fin m, γ j) ≤ (k * d) * (∑ j : Fin m, γ j) :=
              Nat.mul_le_mul_right _ hu.2
          _ = k * (∑ j : Fin m, α j) := by rw [mul_assoc, ← hsum_eq]
          _ ≤ Fintype.card σ := hle
      rw [hα_eq]; exact hsub (esymmMonomial_smul_mem_adjoin σ m F k d γ)
    let n := Fintype.card σ
    obtain ⟨S, cPos, cNeg, hSdeg, htrunc⟩ := exists_linear_factorization_trunc m n
    let L : MvPowerSeries (Fin m) ℤ := 1 + ∑ j : Fin m, MvPowerSeries.X j
    let mkProd (c : (Fin m →₀ ℕ) → ℕ) (u : σ × Fin m → F) : MvPowerSeries (Fin m) F :=
      ∏ i : σ, evalSeriesHom (fun j ↦ u (i, j))
        (∏ β ∈ S, (1 + MvPowerSeries.monomial β 1) ^ c β)
    let prodL (u : σ × Fin m → F) : MvPowerSeries (Fin m) F :=
      ∏ i : σ, evalSeriesHom (fun j ↦ u (i, j)) L
    have hLHS : ∀ u : σ × Fin m → F,
        (prodL u * mkProd cNeg u).truncTotal (n + 1) = (mkProd cPos u).truncTotal (n + 1) :=
      fun u ↦ by
        have hprod : prodL u * mkProd cNeg u =
            ∏ i : σ, evalSeriesHom (fun j ↦ u (i, j))
              (L * ∏ β ∈ S, (1 + MvPowerSeries.monomial β 1) ^ cNeg β) := by
          simp only [prodL, mkProd, ← Finset.prod_mul_distrib, map_mul]
        rw [hprod]
        refine truncTotal_finset_prod_eq _ _ fun i _ ↦ ?_
        ext γ; rw [MvPowerSeries.coeff_truncTotal_eq_ite, MvPowerSeries.coeff_truncTotal_eq_ite]
        split_ifs with hγ
        · simp only [evalSeriesHom_apply_coeff]
          rw [show L = 1 + ∑ j : Fin m, MvPowerSeries.X j from rfl,
            htrunc γ (Nat.lt_succ_iff.mp hγ)]
        · rfl
    have hProd_eq : ∀ c : (Fin m →₀ ℕ) → ℕ,
        (mkProd c v).truncTotal (n + 1) = (mkProd c w).truncTotal (n + 1) := fun c ↦ by
      have hswap : ∀ u : σ × Fin m → F, mkProd c u = ∏ β ∈ S, (∏ i : σ,
            evalSeriesHom (fun j ↦ u (i, j)) (1 + MvPowerSeries.monomial β 1)) ^ c β :=
        fun u ↦ by
          dsimp only [mkProd]; simp_rw [map_prod, map_pow]
          rw [Finset.prod_comm]; simp_rw [← Finset.prod_pow]
      rw [hswap v, hswap w]
      refine truncTotal_finset_prod_eq _ _ fun β hβ ↦ ?_
      have hpow : ∀ k : ℕ, ∀ f g : MvPowerSeries (Fin m) F,
          f.truncTotal (n + 1) = g.truncTotal (n + 1) →
          (f ^ k).truncTotal (n + 1) = (g ^ k).truncTotal (n + 1) := fun k f g hfg ↦ by
        induction k with
        | zero => simp
        | succ k ih => rw [pow_succ, pow_succ]; exact truncTotal_mul_eq ih hfg
      exact hpow (c β) _ _ (truncTotal_prod_one_add_monomial v w heq_mono rfl (hSdeg β hβ).1)
    have hmul_eq : (prodL v * mkProd cNeg v).truncTotal (n + 1) =
        (prodL w * mkProd cNeg v).truncTotal (n + 1) := by
      rw [hLHS v, hProd_eq cPos, ← hLHS w]; exact truncTotal_mul_eq rfl (hProd_eq cNeg).symm
    have hunit : (mkProd cNeg v).constantCoeff ≠ 0 := by
      have hcc : (mkProd cNeg v).constantCoeff = 1 := by
        dsimp only [mkProd]
        simp only [map_prod, map_pow, map_add, map_one, evalSeriesHom_monomial]
        refine Finset.prod_eq_one fun i _ ↦ Finset.prod_eq_one fun β hβ ↦ ?_
        have hβ0 : β ≠ 0 := fun h0 ↦ by have := (hSdeg β hβ).1; simp [h0] at this
        have hm0 : (MvPowerSeries.monomial β (∏ j : Fin m, v (i, j) ^ β j)).constantCoeff = 0 :=
          MvPowerSeries.coeff_monomial_ne (Ne.symm hβ0) _
        rw [hm0, add_zero, one_pow]
      rw [hcc]; exact one_ne_zero
    have hL_eq : (prodL v).truncTotal (n + 1) = (prodL w).truncTotal (n + 1) :=
      truncTotal_cancel_unit hunit hmul_eq
    refine (isMultisymmSeparating_cheapPolarizedEsymm σ m F).2 v w ?_
    rintro _ ⟨k, hk, d, _, rfl⟩
    rw [cheapPolarizedEsymm_def, map_sum, map_sum]
    refine Finset.sum_congr rfl fun α _ ↦ ?_
    by_cases hsum : ∑ j : Fin m, α j = k
    · have hle : ∑ j : Fin m, α j ≤ Fintype.card σ := hsum ▸ hk.2
      have hdeg_lt : (Finsupp.equivFunOnFinite.symm α).degree < n + 1 := by
        rw [Finsupp.degree_eq_sum]; simp; omega
      have hc := congrArg (fun p : MvPolynomial (Fin m) F ↦
          p.coeff (Finsupp.equivFunOnFinite.symm α)) hL_eq
      rw [MvPowerSeries.coeff_truncTotal _ hdeg_lt,
        MvPowerSeries.coeff_truncTotal _ hdeg_lt] at hc
      rw [← hsum]
      rwa [aeval_sum_eq_prod_linear_coeff v α hle, aeval_sum_eq_prod_linear_coeff w α hle] at hc
    · rw [polarizedEsymm_eq_zero_of_sum_ne hsum, map_zero, map_zero]

end MonomialEsymm

/-! ### 4. Concrete Non-Degenerate Witnesses over `ZMod 2` -/

section Witnesses

private lemma witness_matrices_ne_orbit :
    ∀ π : Equiv.Perm (Fin 2),
      (fun p : Fin 2 × Fin 2 ↦
        Function.uncurry ![![(1 : ZMod 2), 0], ![0, 1]] (π p.1, p.2)) ≠
        Function.uncurry ![![(1 : ZMod 2), 1], ![0, 0]] := by
  intro π h
  have h00 := congrFun h (0, 0); have h01 := congrFun h (0, 1)
  rcases (by omega : (π 0).val = 0 ∨ (π 0).val = 1) with h0 | h1
  · have : π 0 = 0 := Fin.ext h0; revert h01; simp [this]
  · have : π 0 = 1 := Fin.ext h1; revert h00; simp [this]

/-- **Concrete `[Nontrivial]` separation witness for `cheapPolarizedEsymm` over `ZMod 2`**:
for `n = 2, m = 2`, the cheap polarizations separate `Fin 2 × Fin 2 → ZMod 2`, and in particular
`cheapPolarizedEsymm (Fin 2) 2 (ZMod 2) 2 1` distinguishes `![![1, 0], ![0, 1]]` and
`![![1, 1], ![0, 0]]`. -/
theorem isMultisymmSeparating_cheapPolarizedEsymm_zmod_two :
    IsMultisymmSeparating (Fin 2) (Fin 2) (ZMod 2)
      {cheapPolarizedEsymm (Fin 2) 2 (ZMod 2) k d |
        (k ∈ Set.Icc 1 2) (d ∈ Set.Icc 0 2)} ∧
      aeval (Function.uncurry ![![(1 : ZMod 2), 0], ![0, 1]])
          (cheapPolarizedEsymm (Fin 2) 2 (ZMod 2) 2 1) ≠
        aeval (Function.uncurry ![![(1 : ZMod 2), 1], ![0, 0]])
          (cheapPolarizedEsymm (Fin 2) 2 (ZMod 2) 2 1) := by
  have _ : Fact (Nat.Prime 2) := ⟨Nat.prime_two⟩
  refine ⟨by simpa using isMultisymmSeparating_cheapPolarizedEsymm (Fin 2) 2 (ZMod 2), ?_⟩
  rw [aeval_cheapPolarizedEsymm_eq_coeff _ 2 1, aeval_cheapPolarizedEsymm_eq_coeff _ 2 1,
    aeval_esymm_eq_multiset_esymm, aeval_esymm_eq_multiset_esymm,
    Finset.val_univ_fin, List.finRange_succ, List.finRange_succ, List.finRange_zero]
  simp only [Nat.succ_eq_add_one, Nat.reduceAdd, Fin.isValue, List.map_nil, List.map_cons,
    Fin.succ_zero_eq_one, Function.uncurry_apply_pair, Fin.sum_univ_two, Fin.coe_ofNat_eq_mod,
    Nat.zero_mod, pow_zero, mul_one, Nat.mod_succ, pow_one, Multiset.map_coe,
    Matrix.cons_val_zero, map_one, Matrix.cons_val_one, Matrix.cons_val_fin_one, map_zero,
    zero_mul, add_zero, one_mul, zero_add, ne_eq]
  change (((1 : Polynomial (ZMod 2)) ::ₘ {Polynomial.X}).esymm 2).coeff 1 ≠
    (((1 + Polynomial.X : Polynomial (ZMod 2)) ::ₘ {0}).esymm 2).coeff 1
  rw [Multiset.esymm_pair_two, Multiset.esymm_pair_two]; simp

/-- **Concrete `[Nontrivial]` separation witness for `esymmMonomial` over `ZMod 2`**:
for `n = 2, m = 2`, the coprime monomial-elementary symmetric polynomials separate
`Fin 2 × Fin 2 → ZMod 2`, and in particular `esymmMonomial (Fin 2) 2 (ZMod 2) 1 ![1, 1]`
distinguishes `![![1, 0], ![0, 1]]` and `![![1, 1], ![0, 0]]`. -/
theorem isMultisymmSeparating_esymmMonomial_zmod_two :
    IsMultisymmSeparating (Fin 2) (Fin 2) (ZMod 2)
      {esymmMonomial (Fin 2) 2 (ZMod 2) k α |
        (k : ℕ) (α : Fin 2 → ℕ) (_ : 1 ≤ k) (_ : Finset.univ.gcd α = 1)
          (_ : k * (∑ j : Fin 2, α j) ≤ 2)} ∧
      aeval (Function.uncurry ![![(1 : ZMod 2), 0], ![0, 1]])
          (esymmMonomial (Fin 2) 2 (ZMod 2) 1 ![1, 1]) ≠
        aeval (Function.uncurry ![![(1 : ZMod 2), 1], ![0, 0]])
          (esymmMonomial (Fin 2) 2 (ZMod 2) 1 ![1, 1]) := by
  have _ : Fact (Nat.Prime 2) := ⟨Nat.prime_two⟩
  refine ⟨by simpa using isMultisymmSeparating_esymmMonomial (Fin 2) 2 (ZMod 2), ?_⟩
  simp only [aeval_esymmMonomial, Fin.prod_univ_two]
  rw [Finset.val_univ_fin, List.finRange_succ, List.finRange_succ, List.finRange_zero]
  simp only [Nat.succ_eq_add_one, Nat.reduceAdd, Fin.isValue, List.map_nil, List.map_cons,
    Fin.succ_zero_eq_one, Function.uncurry_apply_pair, Matrix.cons_val_zero, pow_one,
    Matrix.cons_val_one, Matrix.cons_val_fin_one, Multiset.map_coe, mul_zero, mul_one, ne_eq]
  change (((0 : ZMod 2) ::ₘ {0}).esymm 1) ≠ (((1 : ZMod 2) ::ₘ {0}).esymm 1)
  rw [Multiset.esymm_pair_one, Multiset.esymm_pair_one]; simp

/-- **Sharpness witness for mixed multidegrees**: over `ZMod 2` for `n = 2, m = 2`, uncoupled
symmetric polynomials (those depending on a single column `j : Fin 2`) agree on
`![![1, 0], ![0, 1]]` and `![![1, 1], ![0, 0]]` and therefore fail to be multisymmetric
separating. -/
theorem not_isMultisymmSeparating_uncoupled_zmod_two :
    ¬ IsMultisymmSeparating (Fin 2) (Fin 2) (ZMod 2)
      {rename (fun i : Fin 2 ↦ (i, j)) f |
        (j : Fin 2) (f : MvPolynomial (Fin 2) (ZMod 2)) (_ : f.IsSymmetric)} := by
  rintro ⟨_, hsep⟩
  let v : Fin 2 × Fin 2 → ZMod 2 := Function.uncurry ![![1, 0], ![0, 1]]
  let w : Fin 2 × Fin 2 → ZMod 2 := Function.uncurry ![![1, 1], ![0, 0]]
  have heq : ∀ p ∈ ({rename (fun i : Fin 2 ↦ (i, j)) f |
        (j : Fin 2) (f : MvPolynomial (Fin 2) (ZMod 2)) (_ : f.IsSymmetric)} :
        Set (MvPolynomial (Fin 2 × Fin 2) (ZMod 2))), aeval v p = aeval w p := by
    rintro _ ⟨j, f, hf, rfl⟩
    rw [aeval_rename, aeval_rename]
    fin_cases j
    · have hcol : (v ∘ fun i : Fin 2 ↦ (i, (0 : Fin 2))) = (w ∘ fun i : Fin 2 ↦ (i, 0)) := by
        ext i; fin_cases i <;> rfl
      simpa using congrArg (fun g ↦ aeval g f) hcol
    · have hcol : (v ∘ fun i : Fin 2 ↦ (i, (1 : Fin 2))) =
          (w ∘ fun i : Fin 2 ↦ (i, 1)) ∘ ⇑(Equiv.swap (0 : Fin 2) 1) := by
        ext i; fin_cases i <;> rfl
      simpa [← aeval_rename, hf (Equiv.swap 0 1)] using congrArg (fun g ↦ aeval g f) hcol
  obtain ⟨π, hπ⟩ := hsep v w heq
  exact witness_matrices_ne_orbit π hπ

end Witnesses

end MvPolynomial
