/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import PaperLib.CategoryTheory.Abelian.CotorsionPair
public import PaperLib.CategoryTheory.Abelian.TorsionPair
public import PaperLib.CategoryTheory.Localization.ObjectProperty.Approximation
public import PaperLib.CategoryTheory.Semisimple.Permanence.Prod

/-!
# Support $\tau$-Tilting Subcategories and $\tau$-Cotorsion Torsion Triples

This module formalizes the quotient closure `CategoryTheory.ObjectProperty.fac` ($\mathrm{Fac}(M)$),
weak support $\tau$-tilting and support $\tau$-tilting subcategories
(`CategoryTheory.Abelian.IsWeakSupportTauTilting`, `CategoryTheory.Abelian.IsSupportTauTilting`),
$\tau$-cotorsion torsion triples (`CategoryTheory.Abelian.IsTauCotorsionTorsionTriple`), the
Asadollahi–Sadeghi–Treffinger bijection between isomorphism- and retract-closed support
$\tau$-tilting subcategories and $\tau$-cotorsion torsion triples in an abelian category with
enough projectives, and concrete positive and sharpness witnesses over `ModuleCat.{0} ℚ` and
`ModuleCat.{0} ℚ × ModuleCat.{0} ℚ`. All results are proved under standard Lean axioms
(`propext`, `Classical.choice`, `Quot.sound`).

## Main definitions

* `CategoryTheory.ObjectProperty.fac`: quotient closure $\mathrm{Fac}(M)$ of an object property
  `M : ObjectProperty C`.
* `CategoryTheory.Abelian.IsWeakSupportTauTilting`, `CategoryTheory.Abelian.IsSupportTauTilting`,
  `CategoryTheory.Abelian.IsTauCotorsionTorsionTriple`: weak support $\tau$-tilting and support
  $\tau$-tilting subcategories and $\tau$-cotorsion torsion triples.
* `CategoryTheory.Abelian.tauCotorsionTorsionTripleEquivSupportTauTilting`:
  Asadollahi–Sadeghi–Treffinger's Theorem 5.7 equivalence between isomorphism- and retract-closed
  support $\tau$-tilting subcategories and $\tau$-cotorsion torsion triples.
* `CategoryTheory.Abelian.zeroSndProdRat`, `CategoryTheory.Abelian.zeroFstProdRat`,
  `CategoryTheory.Abelian.diagZeroProdRat`: concrete witnesses on
  `ModuleCat.{0} ℚ × ModuleCat.{0} ℚ`.

## Main results

* `CategoryTheory.ObjectProperty.fac_isoClosure`,
  `CategoryTheory.ObjectProperty.fac_eq_self_of_isClosedUnderQuotients`,
  `CategoryTheory.ObjectProperty.fac_fac`, `CategoryTheory.ObjectProperty.rightOrthogonal_fac`,
  `CategoryTheory.ObjectProperty.fac_strictMap_le`, `CategoryTheory.ObjectProperty.fac_map_le`,
  `CategoryTheory.ObjectProperty.IsLeftApproximation.fac_of_projective`: closure, orthogonality,
  functoriality, and projective left-approximation API for `ObjectProperty.fac`.
* `CategoryTheory.Abelian.IsSupportTauTilting.isDicksonTorsionPair_fac`,
  `CategoryTheory.Abelian.IsSupportTauTilting.extLeftOrthogonal_one_fac_inf_fac_eq_retractClosure`,
  `CategoryTheory.Abelian.IsSupportTauTilting.extLeftOrthogonal_one_fac_inf_fac_eq`,
  `CategoryTheory.Abelian.IsSupportTauTilting.isTauCotorsionTorsionTriple_fac`: forward direction
  of the Asadollahi–Sadeghi–Treffinger bijection.
* `CategoryTheory.Abelian.IsTauCotorsionTorsionTriple.isSupportTauTilting_inf`,
  `CategoryTheory.Abelian.IsTauCotorsionTorsionTriple.fac_inf_eq`,
  `CategoryTheory.Abelian.IsTauCotorsionTorsionTriple.rightOrthogonal_inf_eq`: converse
  direction of the Asadollahi–Sadeghi–Treffinger bijection.
* `CategoryTheory.Abelian.isSupportTauTilting_top_rat`,
  `CategoryTheory.Abelian.isTauCotorsionTorsionTriple_top_top_isZero_rat`,
  `CategoryTheory.Abelian.isSupportTauTilting_zeroSndProdRat`,
  `CategoryTheory.Abelian.isTauCotorsionTorsionTriple_zeroSndProdRat`,
  `CategoryTheory.Abelian.isSupportTauTilting_diagZeroProdRat`,
  `CategoryTheory.Abelian.extLeftOrthogonal_one_fac_inf_fac_ne_diagZeroProdRat`: positive
  witnesses and sharpness counterexample showing `IsStableUnderRetracts` cannot be omitted.

## References

* [J. Asadollahi, S. Sadeghi, and H. Treffinger, *On $\tau$-tilting subcategories*][AST2024]
  (2024), Canadian Journal of Mathematics, Theorem 5.7, doi:10.4153/s0008414x24000221.
* [T. Adachi, O. Iyama, and I. Reiten, *$\tau$-tilting theory*][AIR2014] (2014), Compositio
  Mathematica 150(3), 415--452, arXiv:1210.1036.
* [H. Krause, *Homological Theory of Representations*][Krause2021] (2021), Cambridge University
  Press, doi:10.1017/9781108979108.
* [M. Auslander, I. Reiten, and S. O. Smalø, *Representation Theory of Artin Algebras*][ARS1995]
  (1995), Cambridge University Press, doi:10.1017/cbo9780511623608.
* [Y. Wang, H. Luo, Y.-Z. Liu, J. He, and D. Wu, *Wakamatsu tilting subcategories and weak
  support $\tau$-tilting subcategories in recollements*][Wang2024] (2024), arXiv:2409.07026.

## Tags

abelian category, support tau-tilting, tau-cotorsion torsion triple, Dickson torsion pair, Ext
-/

public section

universe w v v' u u'

namespace CategoryTheory

open Category Limits ZeroObject

attribute [local instance] CategoryTheory.Abelian.hasFiniteBiproducts
attribute [local instance] CategoryTheory.Limits.hasBinaryBiproducts_of_finite_biproducts

/-! ### Quotient closure `ObjectProperty.fac` -/

namespace ObjectProperty

section FacGeneral
variable {C : Type u} [Category.{v} C]

/-- The quotient closure $\mathrm{Fac}(M)$ of an object property `M : ObjectProperty C`:
objects `X : C` admitting an epimorphism `p : A ⟶ X` from some `A : C` satisfying `M A`. -/
@[expose] def fac (M : ObjectProperty C) : ObjectProperty C :=
  fun X ↦ ∃ A : C, M A ∧ ∃ p : A ⟶ X, Epi p

/-- Definitional equality unfolding `M.fac`. -/
lemma fac_def (M : ObjectProperty C) :
    M.fac = fun X ↦ ∃ A : C, M A ∧ ∃ p : A ⟶ X, Epi p := rfl

/-- Characterization of membership in `M.fac` as admission of an epimorphism from an object in
`M`. -/
@[simp, grind =]
lemma fac_iff (M : ObjectProperty C) (X : C) :
    M.fac X ↔ ∃ A : C, M A ∧ ∃ p : A ⟶ X, Epi p := Iff.rfl

/-- Every object in `M` belongs to `M.fac` via `𝟙 X`. -/
lemma le_fac (M : ObjectProperty C) : M ≤ M.fac :=
  fun X hX ↦ ⟨X, hX, 𝟙 X, inferInstance⟩

/-- Monotonicity of `ObjectProperty.fac`. -/
lemma fac_mono {M N : ObjectProperty C} (h : M ≤ N) : M.fac ≤ N.fac :=
  fun _ ⟨A, hA, p, hp⟩ ↦ ⟨A, h A hA, p, hp⟩

/-- `M.fac` is closed under quotients (epimorphisms). -/
instance instIsClosedUnderQuotientsFac (M : ObjectProperty C) :
    M.fac.IsClosedUnderQuotients where
  prop_of_epi {X Y} f _ hX := by
    obtain ⟨A, hA, p, hp⟩ := hX
    exact ⟨A, hA, p ≫ f, epi_comp p f⟩

/-- `M.fac` is closed under isomorphisms. -/
instance instIsClosedUnderIsomorphismsFac (M : ObjectProperty C) :
    M.fac.IsClosedUnderIsomorphisms :=
  inferInstance

/-- Replacing `M` by `M.isoClosure` does not change `M.fac`. -/
@[simp]
theorem fac_isoClosure (M : ObjectProperty C) : M.isoClosure.fac = M.fac := by
  refine le_antisymm ?_ (fac_mono M.le_isoClosure)
  rintro X ⟨A, ⟨B, hB, ⟨e⟩⟩, p, hp⟩
  exact ⟨B, hB, e.inv ≫ p, epi_comp e.inv p⟩

/-- If `M` is already closed under quotients, then `M.fac = M`. -/
theorem fac_eq_self_of_isClosedUnderQuotients (M : ObjectProperty C)
    [M.IsClosedUnderQuotients] : M.fac = M :=
  le_antisymm (fun _ ⟨_, hA, p, _⟩ ↦ M.prop_of_epi p hA) M.le_fac

/-- `ObjectProperty.fac` is idempotent: `M.fac.fac = M.fac`. -/
@[simp]
theorem fac_fac (M : ObjectProperty C) : M.fac.fac = M.fac :=
  fac_eq_self_of_isClosedUnderQuotients M.fac

/-- If `M ≤ N` and `N` is closed under quotients, then `M.fac ≤ N`. -/
theorem fac_le_of_le_of_isClosedUnderQuotients {M N : ObjectProperty C}
    [N.IsClosedUnderQuotients] (h : M ≤ N) : M.fac ≤ N :=
  (fac_mono h).trans (fac_eq_self_of_isClosedUnderQuotients N).le

/-- If `M` contains a zero object, so does `M.fac`. -/
instance instContainsZeroFac (M : ObjectProperty C) [M.ContainsZero] :
    M.fac.ContainsZero :=
  let ⟨Z, hZ, hMZ⟩ := M.exists_prop_of_containsZero
  ⟨Z, hZ, M.le_fac Z hMZ⟩

/-- In a category with zero morphisms, `M.fac` has the same right Hom-orthogonal as `M`. -/
@[simp]
theorem rightOrthogonal_fac [HasZeroMorphisms C] (M : ObjectProperty C) :
    M.fac.rightOrthogonal = M.rightOrthogonal := by
  refine le_antisymm (antitone_rightOrthogonal M.le_fac) (fun Y hY X φ hX ↦ ?_)
  obtain ⟨A, hA, p, hp⟩ := hX
  exact (cancel_epi p).mp (by rw [comp_zero]; exact hY (p ≫ φ) hA)

/-- If `M` is closed under binary biproducts, then `M.fac` is closed under binary biproducts. -/
theorem fac_biprod [HasZeroMorphisms C] [HasBinaryBiproducts C] {M : ObjectProperty C}
    (hbiprod : ∀ ⦃A B : C⦄, M A → M B → M (A ⊞ B)) {X Y : C}
    (hX : M.fac X) (hY : M.fac Y) : M.fac (X ⊞ Y) := by
  obtain ⟨A₁, hA₁, p₁, hp₁⟩ := hX
  obtain ⟨A₂, hA₂, p₂, hp₂⟩ := hY
  exact ⟨A₁ ⊞ A₂, hbiprod hA₁ hA₂, biprod.map p₁ p₂, inferInstance⟩

/-- If `M` is closed under binary products in a category with zero morphisms and binary
biproducts, then `M.fac` is closed under binary biproducts. -/
theorem fac_biprod_of_isClosedUnderBinaryProducts [HasZeroMorphisms C] [HasBinaryBiproducts C]
    (M : ObjectProperty C) [M.IsClosedUnderBinaryProducts] {X Y : C}
    (hX : M.fac X) (hY : M.fac Y) : M.fac (X ⊞ Y) :=
  fac_biprod (fun _ _ h₁ h₂ ↦ M.prop_biprod_of_isClosedUnderBinaryProducts h₁ h₂) hX hY

/-- If `M` is closed under binary products in a category with zero morphisms and binary
biproducts, then `M.fac` is closed under binary products. -/
instance instIsClosedUnderBinaryProductsFac [HasZeroMorphisms C] [HasBinaryBiproducts C]
    (M : ObjectProperty C) [M.IsClosedUnderBinaryProducts] :
    M.fac.IsClosedUnderBinaryProducts :=
  M.fac.isClosedUnderBinaryProducts_of_prop_biprod fun _ _ h₁ h₂ ↦
    M.fac_biprod_of_isClosedUnderBinaryProducts h₁ h₂

/-- If `M` contains a zero object and is closed under binary products in a category with zero
morphisms and binary biproducts, then `M.fac` is closed under finite products. -/
instance instIsClosedUnderFiniteProductsFac [HasZeroMorphisms C]
    [HasBinaryBiproducts C] [HasFiniteProducts C] (M : ObjectProperty C)
    [M.ContainsZero] [M.IsClosedUnderBinaryProducts] :
    M.fac.IsClosedUnderFiniteProducts :=
  IsClosedUnderFiniteProducts.mk'

/-- Any epimorphism-preserving functor (in particular, any finite-colimit-preserving functor when
`C` has pushouts) maps `M.fac.strictMap F` into `(M.strictMap F).fac`. -/
theorem fac_strictMap_le {D : Type u'} [Category.{v'} D] (M : ObjectProperty C) (F : C ⥤ D)
    [F.PreservesEpimorphisms] : M.fac.strictMap F ≤ (M.strictMap F).fac := by
  rintro _ ⟨X, ⟨A, hA, p, hp⟩⟩
  exact ⟨F.obj A, M.strictMap_obj F hA, F.map p, inferInstance⟩

/-- Any epimorphism-preserving functor maps `M.fac.map F` into `(M.map F).fac`. -/
theorem fac_map_le {D : Type u'} [Category.{v'} D] (M : ObjectProperty C) (F : C ⥤ D)
    [F.PreservesEpimorphisms] : M.fac.map F ≤ (M.map F).fac := by
  rw [← isoClosure_strictMap, isoClosure_le_iff]
  exact (M.fac_strictMap_le F).trans (fac_mono (M.strictMap_le_map F))

end FacGeneral

section FacApproximation
variable {C : Type u} [Category.{v} C]

/-- A left `M`-approximation out of a projective object `P` is automatically a left
`M.fac`-approximation. -/
theorem IsLeftApproximation.fac_of_projective {M : ObjectProperty C} {P M₀ : C} [Projective P]
    {m : P ⟶ M₀} (hm : PaperLib.CategoryTheory.ObjectProperty.IsLeftApproximation M m) :
    PaperLib.CategoryTheory.ObjectProperty.IsLeftApproximation M.fac m := by
  refine ⟨M.le_fac M₀ hm.prop, fun B' hB' g ↦ ?_⟩
  obtain ⟨A, hA, p, hp⟩ := (M.fac_iff B').mp hB'
  refine ⟨hm.desc hA (Projective.factorThru g p) ≫ p, ?_⟩
  rw [← Category.assoc, hm.comp_desc, Projective.factorThru_comp]

end FacApproximation

end ObjectProperty

/-! ### Weak support $\tau$-tilting, support $\tau$-tilting, and $\tau$-cotorsion torsion triples -/

namespace Abelian

open PaperLib.CategoryTheory.ObjectProperty (IsLeftApproximation IsRightApproximation
  IsContravariantlyFinite exists_isRightApproximation isLeftApproximation_id
  isRightApproximation_id isContravariantlyFinite_isoClosure_iff)

section Definitions
variable {C : Type u} [Category.{v} C] [Abelian C] [HasExt.{w} C]

/-- An object property `M : ObjectProperty C` is **weak support $\tau$-tilting** if
`M ≤ M.fac.extLeftOrthogonal 1` ($\mathrm{Ext}^1(M, \mathrm{Fac}(M)) = 0$) and every projective
object `P : C` admits a right exact sequence `P ⟶ M₀ ⟶ M₁ ⟶ 0` with `M₀, M₁ ∈ M` such that
`P ⟶ M₀` is a left `M`-approximation. -/
@[expose] def IsWeakSupportTauTilting (M : ObjectProperty C) : Prop :=
  M ≤ M.fac.extLeftOrthogonal.{w} 1 ∧
    ∀ P : C, Projective P →
      ∃ (M₀ M₁ : C) (m : P ⟶ M₀) (q : M₀ ⟶ M₁) (hz : m ≫ q = 0),
        M M₀ ∧ M M₁ ∧ (ShortComplex.mk m q hz).Exact ∧ Epi q ∧ IsLeftApproximation M m

/-- Definitional formula for `IsWeakSupportTauTilting M`. -/
lemma isWeakSupportTauTilting_def (M : ObjectProperty C) :
    IsWeakSupportTauTilting.{w} M =
      (M ≤ M.fac.extLeftOrthogonal.{w} 1 ∧
        ∀ P : C, Projective P →
          ∃ (M₀ M₁ : C) (m : P ⟶ M₀) (q : M₀ ⟶ M₁) (hz : m ≫ q = 0),
            M M₀ ∧ M M₁ ∧ (ShortComplex.mk m q hz).Exact ∧ Epi q ∧
              IsLeftApproximation M m) := rfl

/-- Characterization of `IsWeakSupportTauTilting M`. -/
@[grind =]
theorem isWeakSupportTauTilting_iff {M : ObjectProperty C} :
    IsWeakSupportTauTilting.{w} M ↔
      M ≤ M.fac.extLeftOrthogonal.{w} 1 ∧
        ∀ P : C, Projective P →
          ∃ (M₀ M₁ : C) (m : P ⟶ M₀) (q : M₀ ⟶ M₁) (hz : m ≫ q = 0),
            M M₀ ∧ M M₁ ∧ (ShortComplex.mk m q hz).Exact ∧ Epi q ∧
              IsLeftApproximation M m := Iff.rfl

/-- First projection of `IsWeakSupportTauTilting M`: `M ≤ M.fac.extLeftOrthogonal 1`. -/
lemma IsWeakSupportTauTilting.le_extLeftOrthogonal_one_fac {M : ObjectProperty C}
    (hM : IsWeakSupportTauTilting.{w} M) : M ≤ M.fac.extLeftOrthogonal.{w} 1 := hM.1

/-- `Ext¹(X, Y) = 0` for `X ∈ M` and `Y ∈ M.fac` when `M` is weak support $\tau$-tilting. -/
theorem IsWeakSupportTauTilting.ext_one_fac_eq_zero {M : ObjectProperty C}
    (hM : IsWeakSupportTauTilting.{w} M) {X Y : C} (hX : M X) (hY : M.fac Y)
    (e : Ext.{w} X Y 1) : e = 0 :=
  (ObjectProperty.extLeftOrthogonal_iff.mp (hM.1 X hX)) hY e

/-- Second projection of `IsWeakSupportTauTilting M`: existence of the projective right-exact
left `M`-approximation sequence. -/
lemma IsWeakSupportTauTilting.exists_exact_of_projective {M : ObjectProperty C}
    (hM : IsWeakSupportTauTilting.{w} M) (P : C) [Projective P] :
    ∃ (M₀ M₁ : C) (m : P ⟶ M₀) (q : M₀ ⟶ M₁) (hz : m ≫ q = 0),
      M M₀ ∧ M M₁ ∧ (ShortComplex.mk m q hz).Exact ∧ Epi q ∧ IsLeftApproximation M m :=
  hM.2 P inferInstance

/-- Invariance of `IsWeakSupportTauTilting` under isomorphism closure. -/
@[simp]
theorem isWeakSupportTauTilting_isoClosure_iff (M : ObjectProperty C) :
    IsWeakSupportTauTilting.{w} M.isoClosure ↔ IsWeakSupportTauTilting.{w} M := by
  rw [isWeakSupportTauTilting_iff, isWeakSupportTauTilting_iff, ObjectProperty.fac_isoClosure,
    ObjectProperty.isoClosure_le_iff]
  refine and_congr_right fun _ ↦ ⟨fun h P hP ↦ ?_, fun h P hP ↦ ?_⟩
  · obtain ⟨M₀', M₁', m', q', hz', ⟨M₀, hM₀, ⟨e₀⟩⟩, ⟨M₁, hM₁, ⟨e₁⟩⟩, hEx, hq, hm⟩ := h P hP
    let m : P ⟶ M₀ := m' ≫ e₀.hom
    let q : M₀ ⟶ M₁ := e₀.inv ≫ q' ≫ e₁.hom
    have hz : m ≫ q = 0 := by
      dsimp [m, q]
      rw [Category.assoc, Iso.hom_inv_id_assoc, reassoc_of% hz', zero_comp]
    have hEx' : (ShortComplex.mk m q hz).Exact :=
      ShortComplex.exact_of_iso
        (ShortComplex.isoMk (Iso.refl P) e₀ e₁ (by simp [m]) (by simp [q])) hEx
    refine ⟨M₀, M₁, m, q, hz, hM₀, hM₁, hEx', epi_comp e₀.inv (q' ≫ e₁.hom), hM₀,
      fun B' hB' g ↦ ?_⟩
    obtain ⟨h', hh'⟩ := hm.exists_comp_eq (M.le_isoClosure B' hB') g
    exact ⟨e₀.inv ≫ h', by dsimp [m]; rw [Category.assoc, Iso.hom_inv_id_assoc, hh']⟩
  · obtain ⟨M₀, M₁, m, q, hz, hM₀, hM₁, hEx, hq, hm⟩ := h P hP
    refine ⟨M₀, M₁, m, q, hz, M.le_isoClosure M₀ hM₀, M.le_isoClosure M₁ hM₁, hEx, hq,
      M.le_isoClosure M₀ hM₀, fun B' hB' g ↦ ?_⟩
    obtain ⟨B, hB, ⟨e⟩⟩ := (M.prop_isoClosure_iff B').mp hB'
    exact ⟨hm.desc hB (g ≫ e.hom) ≫ e.inv,
      by rw [← Category.assoc, hm.comp_desc, Category.assoc, e.hom_inv_id, Category.comp_id]⟩

/-- An object property `M : ObjectProperty C` is **support $\tau$-tilting** if it is weak support
$\tau$-tilting and contravariantly finite. -/
@[expose] def IsSupportTauTilting (M : ObjectProperty C) : Prop :=
  IsWeakSupportTauTilting.{w} M ∧ IsContravariantlyFinite M

/-- Definitional formula for `IsSupportTauTilting M`. -/
lemma isSupportTauTilting_def (M : ObjectProperty C) :
    IsSupportTauTilting.{w} M =
      (IsWeakSupportTauTilting.{w} M ∧ IsContravariantlyFinite M) := rfl

/-- Characterization of `IsSupportTauTilting M`. -/
@[grind =]
theorem isSupportTauTilting_iff {M : ObjectProperty C} :
    IsSupportTauTilting.{w} M ↔
      IsWeakSupportTauTilting.{w} M ∧ IsContravariantlyFinite M := Iff.rfl

/-- Every support $\tau$-tilting property is weak support $\tau$-tilting. -/
lemma IsSupportTauTilting.isWeakSupportTauTilting {M : ObjectProperty C}
    (hM : IsSupportTauTilting.{w} M) : IsWeakSupportTauTilting.{w} M := hM.1

/-- Every support $\tau$-tilting property is contravariantly finite. -/
lemma IsSupportTauTilting.isContravariantlyFinite {M : ObjectProperty C}
    (hM : IsSupportTauTilting.{w} M) : IsContravariantlyFinite M := hM.2

/-- Invariance of `IsSupportTauTilting` under isomorphism closure. -/
@[simp]
theorem isSupportTauTilting_isoClosure_iff (M : ObjectProperty C) :
    IsSupportTauTilting.{w} M.isoClosure ↔ IsSupportTauTilting.{w} M := by
  rw [isSupportTauTilting_iff, isSupportTauTilting_iff, isWeakSupportTauTilting_isoClosure_iff,
    isContravariantlyFinite_isoClosure_iff]

/-- A triple `(L, D, F)` of object properties in `C` is a **$\tau$-cotorsion torsion triple** if
`L = D.extLeftOrthogonal 1`, every projective `P : C` admits a right exact sequence
`P ⟶ D₀ ⟶ C₀ ⟶ 0` with `D₀ ∈ L ⊓ D`, `C₀ ∈ L`, and `P ⟶ D₀` a left `D`-approximation,
`L ⊓ D` is contravariantly finite, and `(D, F)` is a Dickson torsion pair. -/
@[expose] def IsTauCotorsionTorsionTriple (L D F : ObjectProperty C) : Prop :=
  L = D.extLeftOrthogonal.{w} 1 ∧
    (∀ P : C, Projective P →
      ∃ (D₀ C₀ : C) (f : P ⟶ D₀) (q : D₀ ⟶ C₀) (hz : f ≫ q = 0),
        (L D₀ ∧ D D₀) ∧ L C₀ ∧ (ShortComplex.mk f q hz).Exact ∧ Epi q ∧
          IsLeftApproximation D f) ∧
    IsContravariantlyFinite (L ⊓ D) ∧ IsDicksonTorsionPair D F

/-- Definitional formula for `IsTauCotorsionTorsionTriple L D F`. -/
lemma isTauCotorsionTorsionTriple_def (L D F : ObjectProperty C) :
    IsTauCotorsionTorsionTriple.{w} L D F =
      (L = D.extLeftOrthogonal.{w} 1 ∧
        (∀ P : C, Projective P →
          ∃ (D₀ C₀ : C) (f : P ⟶ D₀) (q : D₀ ⟶ C₀) (hz : f ≫ q = 0),
            (L D₀ ∧ D D₀) ∧ L C₀ ∧ (ShortComplex.mk f q hz).Exact ∧ Epi q ∧
              IsLeftApproximation D f) ∧
        IsContravariantlyFinite (L ⊓ D) ∧ IsDicksonTorsionPair D F) := rfl

/-- Characterization of `IsTauCotorsionTorsionTriple L D F`. -/
@[grind =]
theorem isTauCotorsionTorsionTriple_iff {L D F : ObjectProperty C} :
    IsTauCotorsionTorsionTriple.{w} L D F ↔
      L = D.extLeftOrthogonal.{w} 1 ∧
        (∀ P : C, Projective P →
          ∃ (D₀ C₀ : C) (f : P ⟶ D₀) (q : D₀ ⟶ C₀) (hz : f ≫ q = 0),
            (L D₀ ∧ D D₀) ∧ L C₀ ∧ (ShortComplex.mk f q hz).Exact ∧ Epi q ∧
              IsLeftApproximation D f) ∧
        IsContravariantlyFinite (L ⊓ D) ∧ IsDicksonTorsionPair D F := Iff.rfl

section TripleProjections
variable {L D F : ObjectProperty C} (h : IsTauCotorsionTorsionTriple.{w} L D F)
include h

/-- Left equality `L = D.extLeftOrthogonal 1` of a $\tau$-cotorsion torsion triple. -/
lemma IsTauCotorsionTorsionTriple.eq_extLeftOrthogonal_one :
    L = D.extLeftOrthogonal.{w} 1 := h.1

/-- Projective approximation property of a $\tau$-cotorsion torsion triple. -/
lemma IsTauCotorsionTorsionTriple.exists_exact_of_projective (P : C) [Projective P] :
    ∃ (D₀ C₀ : C) (f : P ⟶ D₀) (q : D₀ ⟶ C₀) (hz : f ≫ q = 0),
      (L D₀ ∧ D D₀) ∧ L C₀ ∧ (ShortComplex.mk f q hz).Exact ∧ Epi q ∧
        IsLeftApproximation D f :=
  h.2.1 P inferInstance

/-- Contravariant finiteness of `L ⊓ D` in a $\tau$-cotorsion torsion triple. -/
lemma IsTauCotorsionTorsionTriple.isContravariantlyFinite_inf :
    IsContravariantlyFinite (L ⊓ D) := h.2.2.1

/-- Underlying Dickson torsion pair `(D, F)` of a $\tau$-cotorsion torsion triple. -/
lemma IsTauCotorsionTorsionTriple.isDicksonTorsionPair : IsDicksonTorsionPair D F := h.2.2.2

/-- `L` is closed under isomorphisms in a $\tau$-cotorsion torsion triple. -/
theorem IsTauCotorsionTorsionTriple.isClosedUnderIsomorphisms_left :
    L.IsClosedUnderIsomorphisms :=
  h.eq_extLeftOrthogonal_one ▸ inferInstance

/-- `D` is closed under isomorphisms in a $\tau$-cotorsion torsion triple. -/
theorem IsTauCotorsionTorsionTriple.isClosedUnderIsomorphisms_mid :
    D.IsClosedUnderIsomorphisms :=
  h.isDicksonTorsionPair.closedUnderIsomorphisms_left

/-- `F` is closed under isomorphisms in a $\tau$-cotorsion torsion triple. -/
theorem IsTauCotorsionTorsionTriple.isClosedUnderIsomorphisms_right :
    F.IsClosedUnderIsomorphisms :=
  h.isDicksonTorsionPair.closedUnderIsomorphisms_right

/-- `L` is stable under retracts in a $\tau$-cotorsion torsion triple. -/
theorem IsTauCotorsionTorsionTriple.isStableUnderRetracts_left :
    L.IsStableUnderRetracts :=
  h.eq_extLeftOrthogonal_one ▸ inferInstance

/-- `D` is stable under retracts in a $\tau$-cotorsion torsion triple. -/
theorem IsTauCotorsionTorsionTriple.isStableUnderRetracts_mid :
    D.IsStableUnderRetracts :=
  h.isDicksonTorsionPair.leftOrthogonal_eq ▸ inferInstance

/-- `D` is closed under quotients in a $\tau$-cotorsion torsion triple. -/
theorem IsTauCotorsionTorsionTriple.isClosedUnderQuotients_mid :
    D.IsClosedUnderQuotients :=
  h.isDicksonTorsionPair.leftOrthogonal_eq ▸ inferInstance

/-- `L` is closed under binary products in a $\tau$-cotorsion torsion triple. -/
theorem IsTauCotorsionTorsionTriple.isClosedUnderBinaryProducts_left :
    L.IsClosedUnderBinaryProducts :=
  h.eq_extLeftOrthogonal_one ▸ inferInstance

/-- `D` is closed under binary products in a $\tau$-cotorsion torsion triple. -/
theorem IsTauCotorsionTorsionTriple.isClosedUnderBinaryProducts_mid :
    D.IsClosedUnderBinaryProducts := by
  have _ := h.isClosedUnderIsomorphisms_mid
  refine D.isClosedUnderBinaryProducts_of_prop_biprod fun X Y hX hY ↦ ?_
  rw [← h.isDicksonTorsionPair.leftOrthogonal_eq, ObjectProperty.leftOrthogonal_iff]
  rw [← h.isDicksonTorsionPair.leftOrthogonal_eq] at hX hY
  rw [ObjectProperty.leftOrthogonal_iff] at hX hY
  intro Z φ hZ
  apply biprod.hom_ext'
  · rw [comp_zero]
    exact hX (biprod.inl ≫ φ) hZ
  · rw [comp_zero]
    exact hY (biprod.inr ≫ φ) hZ

/-- Every component of a $\tau$-cotorsion torsion triple coincides with its isomorphism closure. -/
theorem IsTauCotorsionTorsionTriple.isoClosure_eq :
    L.isoClosure = L ∧ D.isoClosure = D ∧ F.isoClosure = F :=
  have _ := h.isClosedUnderIsomorphisms_left
  have _ := h.isClosedUnderIsomorphisms_mid
  have _ := h.isClosedUnderIsomorphisms_right
  ⟨L.isoClosure_eq_self, D.isoClosure_eq_self, F.isoClosure_eq_self⟩

end TripleProjections

/-- Isomorphism-closure invariance of `IsTauCotorsionTorsionTriple` for isomorphism-closed
object properties. -/
theorem isTauCotorsionTorsionTriple_isoClosure_iff {L D F : ObjectProperty C}
    [L.IsClosedUnderIsomorphisms] [D.IsClosedUnderIsomorphisms] [F.IsClosedUnderIsomorphisms] :
    IsTauCotorsionTorsionTriple.{w} L.isoClosure D.isoClosure F.isoClosure ↔
      IsTauCotorsionTorsionTriple.{w} L D F := by
  rw [L.isoClosure_eq_self, D.isoClosure_eq_self, F.isoClosure_eq_self]

end Definitions

/-! ### Asadollahi–Sadeghi–Treffinger bijection (Theorem 5.7) -/

section ASTTheorem
variable {C : Type u} [Category.{v} C] [Abelian C] [HasExt.{w} C]

private lemma exists_comp_g_eq_of_ext_eq_zero {S : ShortComplex C} (hS : S.ShortExact) {X : C}
    (h : ∀ e : Ext.{w} X S.X₁ 1, e = 0) (φ : X ⟶ S.X₃) :
    ∃ g : X ⟶ S.X₂, g ≫ S.g = φ := by
  obtain ⟨x, hx⟩ := Ext.covariant_sequence_exact₃ X hS (Ext.mk₀ φ) (zero_add 1) (h _)
  refine ⟨Ext.addEquiv₀ x, Ext.homEquiv₀.symm.injective ?_⟩
  rw [← Ext.mk₀_addEquiv₀_apply x, Ext.mk₀_comp_mk₀] at hx
  exact hx

private lemma rightOrthogonal_cokernel_image_ι {M : ObjectProperty C}
    (hM : IsWeakSupportTauTilting.{w} M) {A X : C} {f : A ⟶ X}
    (hf : IsRightApproximation M f) : M.rightOrthogonal (cokernel (Limits.image.ι f)) := by
  let ι : Limits.image f ⟶ X := Limits.image.ι f
  let π : X ⟶ cokernel ι := cokernel.π ι
  have hS : (ShortComplex.mk ι π (cokernel.condition ι)).ShortExact :=
    TauCeti.cokernelSequence_shortExact ι
  have him : M.fac (Limits.image f) := ⟨A, hf.prop, Limits.factorThruImage f, inferInstance⟩
  rw [ObjectProperty.rightOrthogonal_iff]
  intro A' φ hA'
  obtain ⟨g, hg⟩ := exists_comp_g_eq_of_ext_eq_zero hS (hM.ext_one_fac_eq_zero hA' him) φ
  obtain ⟨u, hu⟩ := hf.exists_comp_eq hA' g
  calc φ = g ≫ π := hg.symm
    _ = (u ≫ f) ≫ π := by rw [hu]
    _ = u ≫ Limits.factorThruImage f ≫ (ι ≫ π) := by simp [ι]
    _ = 0 := by simp [π]

/-- If `M` is support $\tau$-tilting, then `(M.fac, M.rightOrthogonal)` is a Dickson torsion
pair. -/
theorem IsSupportTauTilting.isDicksonTorsionPair_fac {M : ObjectProperty C}
    (hM : IsSupportTauTilting.{w} M) : IsDicksonTorsionPair M.fac M.rightOrthogonal := by
  refine IsDicksonTorsionPair.of_exists_shortExact ?_ fun X ↦ ?_
  · intro _ _ φ hX hY
    rw [← M.rightOrthogonal_fac, ObjectProperty.rightOrthogonal_iff] at hY
    exact hY φ hX
  · have := hM.isContravariantlyFinite
    obtain ⟨A, f, hf⟩ := exists_isRightApproximation M X
    let ι : Limits.image f ⟶ X := Limits.image.ι f
    exact ⟨Limits.image f, cokernel ι, ι, cokernel.π ι, cokernel.condition ι,
      TauCeti.cokernelSequence_shortExact ι,
      ⟨A, hf.prop, Limits.factorThruImage f, inferInstance⟩,
      rightOrthogonal_cokernel_image_ι hM.isWeakSupportTauTilting hf⟩

private lemma epi_of_isRightApproximation_of_fac {M : ObjectProperty C}
    (hM : IsSupportTauTilting.{w} M) {A X : C} {f : A ⟶ X}
    (hf : IsRightApproximation M f) (hX : M.fac X) : Epi f := by
  let ι : Limits.image f ⟶ X := Limits.image.ι f
  have hS : (ShortComplex.mk ι (cokernel.π ι) (cokernel.condition ι)).ShortExact :=
    TauCeti.cokernelSequence_shortExact ι
  have hπzero : cokernel.π ι = 0 :=
    hM.isDicksonTorsionPair_fac.hom_eq_zero (cokernel.π ι) hX
      (rightOrthogonal_cokernel_image_ι hM.isWeakSupportTauTilting hf)
  have : IsIso ι := hS.isIso_f_of_g_eq_zero hπzero
  rw [← Limits.image.fac f]
  exact epi_comp (Limits.factorThruImage f) ι

/-- If `M` is support $\tau$-tilting in an abelian category with enough projectives, then
`M.fac.extLeftOrthogonal 1 ⊓ M.fac = M.retractClosure`. -/
theorem IsSupportTauTilting.extLeftOrthogonal_one_fac_inf_fac_eq_retractClosure
    [EnoughProjectives C] {M : ObjectProperty C} (hM : IsSupportTauTilting.{w} M) :
    M.fac.extLeftOrthogonal.{w} 1 ⊓ M.fac = M.retractClosure := by
  refine le_antisymm ?_ ?_
  · rintro X ⟨hXorth, hXfac⟩
    have := hM.isContravariantlyFinite
    obtain ⟨A, f, hf⟩ := exists_isRightApproximation M X
    have hepi_f : Epi f := epi_of_isRightApproximation_of_fac hM hf hXfac
    let K : C := kernel f
    let k : K ⟶ A := kernel.ι f
    have hS : (ShortComplex.mk k f (kernel.condition f)).ShortExact :=
      TauCeti.kernelSequence_shortExact f
    let P : C := Projective.over K
    let πK : P ⟶ K := Projective.π K
    obtain ⟨M₀, M₁, m, q, hz, hM₀, hM₁, hEx, hq, hm⟩ :=
      hM.isWeakSupportTauTilting.exists_exact_of_projective P
    obtain ⟨u, hu⟩ := hm.exists_comp_eq hf.prop (πK ≫ k)
    have hmf : m ≫ (u ≫ f) = 0 := by
      rw [← Category.assoc, hu, Category.assoc, kernel.condition, comp_zero]
    obtain ⟨v, hv⟩ := CokernelCofork.IsColimit.desc' hEx.gIsCokernel (u ≫ f) hmf
    change q ≫ v = u ≫ f at hv
    obtain ⟨w, hw⟩ := hf.exists_comp_eq hM₁ v
    have huqw : (u - q ≫ w) ≫ f = 0 := by
      rw [Preadditive.sub_comp, Category.assoc, hw, hv, sub_self]
    let t : M₀ ⟶ K := kernel.lift f (u - q ≫ w) huqw
    have hmt : m ≫ t = πK := (cancel_mono k).mp <| by
      rw [Category.assoc, kernel.lift_ι, Preadditive.comp_sub, hu,
        ← Category.assoc m q w, hz, zero_comp, sub_zero]
    have hepi_t : Epi t := epi_of_epi_fac hmt
    have hKfac : M.fac K := ⟨M₀, hM₀, t, hepi_t⟩
    have hExtXK : IsExtOrthogonal.{w} X K 1 :=
      fun e ↦ (ObjectProperty.extLeftOrthogonal_iff.mp hXorth) hKfac e
    have hsplit : IsSplitEpi f := hS.isSplitEpi_g_of_isExtOrthogonal_one hExtXK
    exact ⟨A, hf.prop, ⟨{ i := section_ f, r := f, retract := IsSplitEpi.id f }⟩⟩
  · have : (M.fac.extLeftOrthogonal.{w} 1 ⊓ M.fac).IsStableUnderRetracts :=
      ⟨fun r hY ↦ ⟨(M.fac.extLeftOrthogonal.{w} 1).prop_of_retract r hY.1,
        M.fac.prop_of_epi r.r hY.2⟩⟩
    rw [ObjectProperty.retractClosure_le_iff]
    exact fun X hX ↦ ⟨hM.isWeakSupportTauTilting.le_extLeftOrthogonal_one_fac X hX, M.le_fac X hX⟩

/-- If `M` is support $\tau$-tilting and stable under retracts in an abelian category with enough
projectives, then `M.fac.extLeftOrthogonal 1 ⊓ M.fac = M`. -/
theorem IsSupportTauTilting.extLeftOrthogonal_one_fac_inf_fac_eq [EnoughProjectives C]
    {M : ObjectProperty C} [M.IsStableUnderRetracts]
    (hM : IsSupportTauTilting.{w} M) :
    M.fac.extLeftOrthogonal.{w} 1 ⊓ M.fac = M :=
  hM.extLeftOrthogonal_one_fac_inf_fac_eq_retractClosure.trans M.retractClosure_eq_self

/-- Forward direction of AST Theorem 5.7: if `M` is support $\tau$-tilting in an abelian category
with enough projectives, then `(M.fac.extLeftOrthogonal 1, M.fac, M.rightOrthogonal)` is a
$\tau$-cotorsion torsion triple. -/
theorem IsSupportTauTilting.isTauCotorsionTorsionTriple_fac [EnoughProjectives C]
    {M : ObjectProperty C} (hM : IsSupportTauTilting.{w} M) :
    IsTauCotorsionTorsionTriple.{w}
      (M.fac.extLeftOrthogonal.{w} 1) M.fac M.rightOrthogonal := by
  refine ⟨rfl, fun P hP ↦ ?_, ?_, hM.isDicksonTorsionPair_fac⟩
  · obtain ⟨M₀, M₁, m, q, hz, hM₀, hM₁, hEx, hq, hm⟩ :=
      hM.isWeakSupportTauTilting.exists_exact_of_projective P
    exact ⟨M₀, M₁, m, q, hz,
      ⟨hM.isWeakSupportTauTilting.le_extLeftOrthogonal_one_fac M₀ hM₀, M.le_fac M₀ hM₀⟩,
      hM.isWeakSupportTauTilting.le_extLeftOrthogonal_one_fac M₁ hM₁,
      hEx, hq, ObjectProperty.IsLeftApproximation.fac_of_projective hm⟩
  · rw [hM.extLeftOrthogonal_one_fac_inf_fac_eq_retractClosure]
    have := hM.isContravariantlyFinite
    infer_instance

section ConverseTriple
variable {L D F : ObjectProperty C} (h : IsTauCotorsionTorsionTriple.{w} L D F)

include h in
/-- In a $\tau$-cotorsion torsion triple `(L, D, F)`, `L ⊓ D` is closed under isomorphisms. -/
theorem IsTauCotorsionTorsionTriple.isClosedUnderIsomorphisms_inf :
    (L ⊓ D).IsClosedUnderIsomorphisms :=
  have _ := h.isClosedUnderIsomorphisms_left
  have _ := h.isClosedUnderIsomorphisms_mid
  inferInstance

include h in
/-- In a $\tau$-cotorsion torsion triple `(L, D, F)`, `L ⊓ D` is closed under binary products. -/
theorem IsTauCotorsionTorsionTriple.isClosedUnderBinaryProducts_inf :
    (L ⊓ D).IsClosedUnderBinaryProducts := by
  have _ := h.isClosedUnderIsomorphisms_inf
  have _ := h.isClosedUnderBinaryProducts_left
  have _ := h.isClosedUnderBinaryProducts_mid
  exact (L ⊓ D).isClosedUnderBinaryProducts_of_prop_biprod fun X Y hX hY ↦
    ⟨L.prop_biprod_of_isClosedUnderBinaryProducts hX.1 hY.1,
      D.prop_biprod_of_isClosedUnderBinaryProducts hX.2 hY.2⟩

include h in
/-- In a $\tau$-cotorsion torsion triple `(L, D, F)`, `L ⊓ D` is stable under retracts. -/
theorem IsTauCotorsionTorsionTriple.isStableUnderRetracts_inf :
    (L ⊓ D).IsStableUnderRetracts :=
  have _ := h.isStableUnderRetracts_left
  have _ := h.isStableUnderRetracts_mid
  ⟨fun r hY ↦ ⟨L.prop_of_retract r hY.1, D.prop_of_retract r hY.2⟩⟩

end ConverseTriple

section ConverseTripleProjectives
variable [EnoughProjectives C] {L D F : ObjectProperty C}
  (h : IsTauCotorsionTorsionTriple.{w} L D F)
include h

/-- In a $\tau$-cotorsion torsion triple `(L, D, F)` with enough projectives,
`(L ⊓ D).fac = D`. -/
theorem IsTauCotorsionTorsionTriple.fac_inf_eq : (L ⊓ D).fac = D := by
  have _ := h.isClosedUnderQuotients_mid
  refine le_antisymm (ObjectProperty.fac_le_of_le_of_isClosedUnderQuotients inf_le_right) ?_
  intro X hX
  obtain ⟨D₀, C₀, f, q, hz, hD₀, hC₀, hEx, hq, hf⟩ :=
    h.exists_exact_of_projective (Projective.over X)
  obtain ⟨p, hp⟩ := hf.exists_comp_eq hX (Projective.π X)
  exact ⟨D₀, hD₀, p, epi_of_epi_fac hp⟩

/-- In a $\tau$-cotorsion torsion triple `(L, D, F)` with enough projectives,
`(L ⊓ D).rightOrthogonal = F`. -/
theorem IsTauCotorsionTorsionTriple.rightOrthogonal_inf_eq : (L ⊓ D).rightOrthogonal = F := by
  rw [← (L ⊓ D).rightOrthogonal_fac, h.fac_inf_eq, h.isDicksonTorsionPair.rightOrthogonal_eq]

/-- In a $\tau$-cotorsion torsion triple `(L, D, F)` with enough projectives, `L ⊓ D` is
support $\tau$-tilting. -/
theorem IsTauCotorsionTorsionTriple.isSupportTauTilting_inf :
    IsSupportTauTilting.{w} (L ⊓ D) := by
  refine ⟨⟨?_, fun P hP ↦ ?_⟩, h.isContravariantlyFinite_inf⟩
  · rw [h.fac_inf_eq, ← h.eq_extLeftOrthogonal_one]
    exact inf_le_left
  · obtain ⟨D₀, C₀, f, q, hz, ⟨hLD₀, hDD₀⟩, hLC₀, hEx, hq, hf⟩ := h.exists_exact_of_projective P
    have _ := h.isClosedUnderQuotients_mid
    have hDC₀ : D C₀ := D.prop_of_epi q hDD₀
    exact ⟨D₀, C₀, f, q, hz, ⟨hLD₀, hDD₀⟩, ⟨hLC₀, hDC₀⟩, hEx, hq,
      ⟨⟨hLD₀, hDD₀⟩, fun B' hB' g ↦ hf.exists_comp_eq hB'.2 g⟩⟩

end ConverseTripleProjectives

/-- **Asadollahi–Sadeghi–Treffinger (Theorem 5.7)**: in an abelian category with `Ext` and enough
projectives, the assignments `M ↦ (M.fac.extLeftOrthogonal 1, M.fac, M.rightOrthogonal)` and
`(L, D, F) ↦ L ⊓ D` form a bijection between isomorphism- and retract-closed support
$\tau$-tilting subcategories and $\tau$-cotorsion torsion triples. -/
@[expose] noncomputable def tauCotorsionTorsionTripleEquivSupportTauTilting [EnoughProjectives C] :
    { M : ObjectProperty C //
      M.IsClosedUnderIsomorphisms ∧ M.IsStableUnderRetracts ∧ IsSupportTauTilting.{w} M } ≃
    { t : ObjectProperty C × ObjectProperty C × ObjectProperty C //
      IsTauCotorsionTorsionTriple.{w} t.1 t.2.1 t.2.2 } where
  toFun M :=
    ⟨(M.val.fac.extLeftOrthogonal.{w} 1, M.val.fac, M.val.rightOrthogonal),
      M.property.2.2.isTauCotorsionTorsionTriple_fac⟩
  invFun t :=
    ⟨t.val.1 ⊓ t.val.2.1,
      t.property.isClosedUnderIsomorphisms_inf,
      t.property.isStableUnderRetracts_inf,
      t.property.isSupportTauTilting_inf⟩
  left_inv M := by
    apply Subtype.ext
    have _ := M.property.2.1
    exact M.property.2.2.extLeftOrthogonal_one_fac_inf_fac_eq
  right_inv t := by
    apply Subtype.ext
    ext1
    · dsimp
      rw [t.property.fac_inf_eq, ← t.property.eq_extLeftOrthogonal_one]
    · ext1
      · exact t.property.fac_inf_eq
      · exact t.property.rightOrthogonal_inf_eq

/-- Forward evaluation formula for `tauCotorsionTorsionTripleEquivSupportTauTilting`. -/
@[simp, grind =]
lemma tauCotorsionTorsionTripleEquivSupportTauTilting_apply [EnoughProjectives C]
    (M : { M : ObjectProperty C //
      M.IsClosedUnderIsomorphisms ∧ M.IsStableUnderRetracts ∧ IsSupportTauTilting.{w} M }) :
    (tauCotorsionTorsionTripleEquivSupportTauTilting.{w} M).val =
      (M.val.fac.extLeftOrthogonal.{w} 1, M.val.fac, M.val.rightOrthogonal) := rfl

/-- Inverse evaluation formula for `tauCotorsionTorsionTripleEquivSupportTauTilting`. -/
@[simp, grind =]
lemma tauCotorsionTorsionTripleEquivSupportTauTilting_symm_apply [EnoughProjectives C]
    (t : { t : ObjectProperty C × ObjectProperty C × ObjectProperty C //
      IsTauCotorsionTorsionTriple.{w} t.1 t.2.1 t.2.2 }) :
    ((tauCotorsionTorsionTripleEquivSupportTauTilting.{w}).symm t).val =
      t.val.1 ⊓ t.val.2.1 := rfl

end ASTTheorem

/-! ### Concrete positive witnesses and sharpness counterexample over `ℚ` -/

section ConcreteWitnesses

private instance instProjectiveModuleCatRat (V : ModuleCat.{0} ℚ) : Projective V :=
  have _ : Module.Free ℚ V := Module.Free.of_divisionRing ℚ V
  have _ : Module.Projective ℚ V := Module.Projective.of_free
  ModuleCat.projective_of_categoryTheory_projective V

private lemma projective_prod_of_components {C : Type u} {D : Type u'} [Category.{v} C]
    [Category.{v'} D] {X : C × D} [Projective X.1] [Projective X.2] : Projective X where
  factors f e _ := by
    obtain ⟨_, _⟩ := (epi_prod_iff e).mp inferInstance
    exact ⟨(Projective.factorThru f.1 e.1, Projective.factorThru f.2 e.2),
      Prod.hom_ext (Projective.factorThru_comp _ _) (Projective.factorThru_comp _ _)⟩

private instance instProjectiveProdRat (X : ModuleCat.{0} ℚ × ModuleCat.{0} ℚ) :
    Projective X :=
  projective_prod_of_components

/-- `ModuleCat.{0} ℚ × ModuleCat.{0} ℚ` has enough projectives. -/
scoped instance instEnoughProjectivesProdRat :
    EnoughProjectives (ModuleCat.{0} ℚ × ModuleCat.{0} ℚ) where
  presentation X := ⟨{ p := X, f := 𝟙 X }⟩

/-- Canonical `HasExt.{0}` instance on the locally `0`-small abelian product category
`ModuleCat.{0} ℚ × ModuleCat.{0} ℚ`. -/
scoped instance instHasExtModuleCatRatProd :
    HasExt.{0} (ModuleCat.{0} ℚ × ModuleCat.{0} ℚ) :=
  hasExt_of_enoughProjectives.{0} (ModuleCat.{0} ℚ × ModuleCat.{0} ℚ)

private lemma extLeftOrthogonal_one_eq_top_of_forall_projective {C : Type u} [Category.{v} C]
    [Abelian C] [HasExt.{w} C] (hProj : ∀ X : C, Projective X) (D : ObjectProperty C) :
    D.extLeftOrthogonal.{w} 1 = ⊤ := by
  refine top_unique fun X _ ↦ ?_
  have := hProj X
  exact D.extLeftOrthogonal_of_projective X 0

private lemma rightOrthogonal_top_eq_isZero {C : Type u} [Category.{v} C] [HasZeroMorphisms C] :
    (⊤ : ObjectProperty C).rightOrthogonal = IsZero (C := C) := by
  ext Y
  rw [ObjectProperty.rightOrthogonal_iff]
  exact ⟨fun h ↦ (IsZero.iff_id_eq_zero Y).mpr (h (𝟙 Y) trivial),
    fun hY _ f _ ↦ hY.eq_of_tgt f 0⟩

private lemma exact_of_epi_zero {C : Type u} [Category.{v} C] [Abelian C] {X Y Z : C}
    (f : X ⟶ Y) [Epi f] :
    (ShortComplex.mk f (0 : Y ⟶ Z) comp_zero).Exact :=
  ((ShortComplex.mk f (0 : Y ⟶ Z) comp_zero).exact_iff_epi rfl).mpr inferInstance

private lemma epi_of_isZero_target {C : Type u} [Category.{v} C] [HasZeroMorphisms C]
    {X Z : C} (hZ : IsZero Z) : Epi (0 : X ⟶ Z) :=
  hZ.epi (0 : X ⟶ Z)

/-- Positive witness 1: in `ModuleCat.{0} ℚ`, `⊤` is support $\tau$-tilting. -/
theorem isSupportTauTilting_top_rat :
    IsSupportTauTilting.{0} (⊤ : ObjectProperty (ModuleCat.{0} ℚ)) := by
  refine ⟨⟨fun _ _ ↦ ?_, fun P _ ↦ ?_⟩, inferInstance⟩
  · rw [extLeftOrthogonal_one_eq_top_of_forall_projective instProjectiveModuleCatRat]
    trivial
  · exact ⟨P, 0, 𝟙 P, 0, comp_zero, trivial, trivial, exact_of_epi_zero (𝟙 P),
      (isZero_zero _).epi 0, isLeftApproximation_id trivial⟩

/-- Positive witness 1: in `ModuleCat.{0} ℚ`, `(⊤, ⊤, IsZero)` is a $\tau$-cotorsion torsion
triple. -/
theorem isTauCotorsionTorsionTriple_top_top_isZero_rat :
    IsTauCotorsionTorsionTriple.{0} (⊤ : ObjectProperty (ModuleCat.{0} ℚ)) ⊤
      (IsZero (C := ModuleCat.{0} ℚ)) := by
  have h := isSupportTauTilting_top_rat.isTauCotorsionTorsionTriple_fac
  rwa [extLeftOrthogonal_one_eq_top_of_forall_projective instProjectiveModuleCatRat,
    ObjectProperty.fac_eq_self_of_isClosedUnderQuotients, rightOrthogonal_top_eq_isZero] at h

/-- Positive witness 1: under AST Theorem 5.7 on `ModuleCat.{0} ℚ`, `⊤` corresponds to
`(⊤, ⊤, IsZero)`. -/
theorem tauCotorsionTorsionTripleEquivSupportTauTilting_top_rat :
    (tauCotorsionTorsionTripleEquivSupportTauTilting.{0}
      ⟨(⊤ : ObjectProperty (ModuleCat.{0} ℚ)), inferInstance, inferInstance,
        isSupportTauTilting_top_rat⟩).val =
      ((⊤ : ObjectProperty (ModuleCat.{0} ℚ)), ⊤, IsZero (C := ModuleCat.{0} ℚ)) := by
  simp only [tauCotorsionTorsionTripleEquivSupportTauTilting_apply]
  rw [ObjectProperty.fac_eq_self_of_isClosedUnderQuotients,
    extLeftOrthogonal_one_eq_top_of_forall_projective instProjectiveModuleCatRat,
    rightOrthogonal_top_eq_isZero]

/-- Positive witness 2 object property on `ModuleCat.{0} ℚ × ModuleCat.{0} ℚ`: pairs `(V, 0)`
whose second coordinate is a zero object. -/
@[expose] def zeroSndProdRat : ObjectProperty (ModuleCat.{0} ℚ × ModuleCat.{0} ℚ) :=
  fun p ↦ IsZero p.2

/-- Definitional equality for `zeroSndProdRat`. -/
lemma zeroSndProdRat_def :
    zeroSndProdRat = fun p : ModuleCat.{0} ℚ × ModuleCat.{0} ℚ ↦ IsZero p.2 := rfl

/-- Membership characterization for `zeroSndProdRat`. -/
@[simp, grind =]
lemma zeroSndProdRat_iff (p : ModuleCat.{0} ℚ × ModuleCat.{0} ℚ) :
    zeroSndProdRat p ↔ IsZero p.2 := Iff.rfl

/-- Orthogonal complement object property on `ModuleCat.{0} ℚ × ModuleCat.{0} ℚ`: pairs `(0, W)`
whose first coordinate is a zero object. -/
@[expose] def zeroFstProdRat : ObjectProperty (ModuleCat.{0} ℚ × ModuleCat.{0} ℚ) :=
  fun p ↦ IsZero p.1

/-- Definitional equality for `zeroFstProdRat`. -/
lemma zeroFstProdRat_def :
    zeroFstProdRat = fun p : ModuleCat.{0} ℚ × ModuleCat.{0} ℚ ↦ IsZero p.1 := rfl

/-- Membership characterization for `zeroFstProdRat`. -/
@[simp, grind =]
lemma zeroFstProdRat_iff (p : ModuleCat.{0} ℚ × ModuleCat.{0} ℚ) :
    zeroFstProdRat p ↔ IsZero p.1 := Iff.rfl

private instance : (Prod.snd (ModuleCat.{0} ℚ) (ModuleCat.{0} ℚ)).PreservesEpimorphisms where
  preserves f _ := ((epi_prod_iff f).mp inferInstance).2

/-- `zeroSndProdRat` is closed under quotients. -/
instance instIsClosedUnderQuotientsZeroSndProdRat :
    zeroSndProdRat.IsClosedUnderQuotients :=
  inferInstanceAs
    (ObjectProperty.inverseImage (IsZero (C := ModuleCat.{0} ℚ))
      (Prod.snd (ModuleCat.{0} ℚ) (ModuleCat.{0} ℚ))).IsClosedUnderQuotients

/-- `zeroSndProdRat` is stable under retracts. -/
instance instIsStableUnderRetractsZeroSndProdRat :
    zeroSndProdRat.IsStableUnderRetracts :=
  inferInstanceAs
    (ObjectProperty.inverseImage (IsZero (C := ModuleCat.{0} ℚ))
      (Prod.snd (ModuleCat.{0} ℚ) (ModuleCat.{0} ℚ))).IsStableUnderRetracts

private lemma not_isZero_moduleCat_rat : ¬ IsZero (ModuleCat.of ℚ ℚ) := fun h ↦
  one_ne_zero (ModuleCat.isZero_iff_subsingleton.mp h |>.elim (1 : ℚ) 0)

/-- The right Hom-orthogonal of `zeroSndProdRat` is `zeroFstProdRat`. -/
@[simp]
theorem rightOrthogonal_zeroSndProdRat :
    zeroSndProdRat.rightOrthogonal = zeroFstProdRat := by
  ext Y
  rw [ObjectProperty.rightOrthogonal_iff, zeroFstProdRat_iff]
  refine ⟨fun h ↦ (IsZero.iff_id_eq_zero Y.1).mpr ?_, fun hY X φ hX ↦ ?_⟩
  · have hφ : ((𝟙 Y.1, (0 : (0 : ModuleCat.{0} ℚ) ⟶ Y.2)) :
        (Y.1, (0 : ModuleCat.{0} ℚ)) ⟶ Y) = 0 :=
      h _ ((zeroSndProdRat_iff _).mpr (isZero_zero _))
    exact congrArg _root_.Prod.fst hφ
  · exact Prod.hom_ext (hY.eq_of_tgt φ.1 0) (((zeroSndProdRat_iff X).mp hX).eq_of_src φ.2 0)

/-- `zeroSndProdRat` is neither `⊥` nor `⊤`. -/
theorem zeroSndProdRat_ne_bot_and_ne_top :
    zeroSndProdRat ≠ ⊥ ∧ zeroSndProdRat ≠ ⊤ := by
  refine ⟨fun h ↦ ?_, fun h ↦ not_isZero_moduleCat_rat ?_⟩
  · have hmem : zeroSndProdRat (ModuleCat.of ℚ ℚ, (0 : ModuleCat.{0} ℚ)) := isZero_zero _
    rw [h] at hmem
    exact hmem
  · have hmem : (⊤ : ObjectProperty (ModuleCat.{0} ℚ × ModuleCat.{0} ℚ))
        ((0 : ModuleCat.{0} ℚ), ModuleCat.of ℚ ℚ) := trivial
    rw [← h] at hmem
    exact hmem

/-- Positive witness 2: in `ModuleCat.{0} ℚ × ModuleCat.{0} ℚ`, `zeroSndProdRat` is support
$\tau$-tilting. -/
theorem isSupportTauTilting_zeroSndProdRat :
    IsSupportTauTilting.{0} zeroSndProdRat := by
  refine ⟨⟨fun _ _ ↦ ?_, fun P _ ↦ ?_⟩, ⟨fun X ↦ ?_⟩⟩
  · rw [extLeftOrthogonal_one_eq_top_of_forall_projective instProjectiveProdRat]
    trivial
  · let M₀ : ModuleCat.{0} ℚ × ModuleCat.{0} ℚ := (P.1, 0)
    let m : P ⟶ M₀ := (𝟙 P.1, 0)
    have hm_epi : Epi m :=
      (epi_prod_iff m).mpr ⟨inferInstance, (isZero_zero _).epi _⟩
    have h0 : IsZero (0 : ModuleCat.{0} ℚ × ModuleCat.{0} ℚ) :=
      (isZero_prod_iff _).mpr ⟨isZero_zero _, isZero_zero _⟩
    refine ⟨M₀, 0, m, 0, comp_zero, isZero_zero _, isZero_zero _,
      exact_of_epi_zero m, epi_of_isZero_target h0, isZero_zero _, fun B' hB' g ↦ ?_⟩
    exact ⟨(g.1, 0),
      Prod.hom_ext (Category.id_comp g.1) (((zeroSndProdRat_iff B').mp hB').eq_of_tgt _ _)⟩
  · refine ⟨(X.1, 0), (𝟙 X.1, 0), isZero_zero _, fun A' hA' g ↦ ?_⟩
    exact ⟨(g.1, 0),
      Prod.hom_ext (Category.comp_id g.1) (((zeroSndProdRat_iff A').mp hA').eq_of_src _ _)⟩

/-- Positive witness 2: `(⊤, zeroSndProdRat, zeroFstProdRat)` is a $\tau$-cotorsion torsion
triple in `ModuleCat.{0} ℚ × ModuleCat.{0} ℚ`. -/
theorem isTauCotorsionTorsionTriple_zeroSndProdRat :
    IsTauCotorsionTorsionTriple.{0} ⊤ zeroSndProdRat zeroFstProdRat := by
  have h := isSupportTauTilting_zeroSndProdRat.isTauCotorsionTorsionTriple_fac
  rwa [extLeftOrthogonal_one_eq_top_of_forall_projective instProjectiveProdRat,
    ObjectProperty.fac_eq_self_of_isClosedUnderQuotients, rightOrthogonal_zeroSndProdRat] at h

/-- Positive witness 2: under AST Theorem 5.7 on `ModuleCat.{0} ℚ × ModuleCat.{0} ℚ`,
`zeroSndProdRat` corresponds to `(⊤, zeroSndProdRat, zeroFstProdRat)`. -/
theorem tauCotorsionTorsionTripleEquivSupportTauTilting_zeroSndProdRat :
    (tauCotorsionTorsionTripleEquivSupportTauTilting.{0}
      ⟨zeroSndProdRat, inferInstance, inferInstance, isSupportTauTilting_zeroSndProdRat⟩).val =
      (⊤, zeroSndProdRat, zeroFstProdRat) := by
  simp only [tauCotorsionTorsionTripleEquivSupportTauTilting_apply]
  rw [ObjectProperty.fac_eq_self_of_isClosedUnderQuotients,
    extLeftOrthogonal_one_eq_top_of_forall_projective instProjectiveProdRat,
    rightOrthogonal_zeroSndProdRat]

/-- Negative sharpness witness object property on `ModuleCat.{0} ℚ × ModuleCat.{0} ℚ`:
pairs `(V₁, V₂)` that are either both zero or both nonzero. -/
@[expose] def diagZeroProdRat : ObjectProperty (ModuleCat.{0} ℚ × ModuleCat.{0} ℚ) :=
  fun p ↦ (IsZero p.1 ∧ IsZero p.2) ∨ (¬ IsZero p.1 ∧ ¬ IsZero p.2)

/-- Definitional equality for `diagZeroProdRat`. -/
lemma diagZeroProdRat_def :
    diagZeroProdRat = fun p : ModuleCat.{0} ℚ × ModuleCat.{0} ℚ ↦
      (IsZero p.1 ∧ IsZero p.2) ∨ (¬ IsZero p.1 ∧ ¬ IsZero p.2) := rfl

/-- Membership characterization for `diagZeroProdRat`. -/
@[simp, grind =]
lemma diagZeroProdRat_iff (p : ModuleCat.{0} ℚ × ModuleCat.{0} ℚ) :
    diagZeroProdRat p ↔ (IsZero p.1 ∧ IsZero p.2) ∨ (¬ IsZero p.1 ∧ ¬ IsZero p.2) := Iff.rfl

/-- `diagZeroProdRat` is closed under isomorphisms. -/
instance instIsClosedUnderIsomorphismsDiagZeroProdRat :
    diagZeroProdRat.IsClosedUnderIsomorphisms where
  of_iso {X Y} e hX := by
    have h₁ : IsZero X.1 ↔ IsZero Y.1 :=
      ⟨fun h ↦ h.of_iso ((Prod.fst _ _).mapIso e.symm),
        fun h ↦ h.of_iso ((Prod.fst _ _).mapIso e)⟩
    have h₂ : IsZero X.2 ↔ IsZero Y.2 :=
      ⟨fun h ↦ h.of_iso ((Prod.snd _ _).mapIso e.symm),
        fun h ↦ h.of_iso ((Prod.snd _ _).mapIso e)⟩
    rcases (diagZeroProdRat_iff X).mp hX with ⟨hx₁, hx₂⟩ | ⟨hx₁, hx₂⟩
    · exact Or.inl ⟨h₁.mp hx₁, h₂.mp hx₂⟩
    · exact Or.inr ⟨fun hy₁ ↦ hx₁ (h₁.mpr hy₁), fun hy₂ ↦ hx₂ (h₂.mpr hy₂)⟩

private lemma isZero_of_biproduct_split {C : Type u} [Category.{v} C] [Preadditive C]
    {A B Z : C} (ι₁ : A ⟶ Z) (ι₂ : B ⟶ Z) (π₁ : Z ⟶ A) (π₂ : Z ⟶ B)
    [Mono ι₁] [Mono ι₂] (htot : π₁ ≫ ι₁ + π₂ ≫ ι₂ = 𝟙 Z) :
    IsZero Z ↔ IsZero A ∧ IsZero B := by
  refine ⟨fun h ↦ ⟨h.of_mono ι₁, h.of_mono ι₂⟩, fun ⟨hA, hB⟩ ↦ (IsZero.iff_id_eq_zero Z).mpr ?_⟩
  rw [← htot, hA.eq_of_tgt π₁ 0, hB.eq_of_tgt π₂ 0, zero_comp, zero_comp, add_zero]

private lemma isZero_biprod_fst_iff {X Y : ModuleCat.{0} ℚ × ModuleCat.{0} ℚ} :
    IsZero (X ⊞ Y).1 ↔ IsZero X.1 ∧ IsZero Y.1 := by
  have : Mono (biprod.inl : X ⟶ X ⊞ Y).1 :=
    ((mono_prod_iff (biprod.inl : X ⟶ X ⊞ Y)).mp inferInstance).1
  have : Mono (biprod.inr : Y ⟶ X ⊞ Y).1 :=
    ((mono_prod_iff (biprod.inr : Y ⟶ X ⊞ Y)).mp inferInstance).1
  exact isZero_of_biproduct_split (biprod.inl : X ⟶ X ⊞ Y).1 (biprod.inr : Y ⟶ X ⊞ Y).1
    (biprod.fst : X ⊞ Y ⟶ X).1 (biprod.snd : X ⊞ Y ⟶ Y).1
    (congrArg _root_.Prod.fst (biprod.total (X := X) (Y := Y)))

private lemma isZero_biprod_snd_iff {X Y : ModuleCat.{0} ℚ × ModuleCat.{0} ℚ} :
    IsZero (X ⊞ Y).2 ↔ IsZero X.2 ∧ IsZero Y.2 := by
  have : Mono (biprod.inl : X ⟶ X ⊞ Y).2 :=
    ((mono_prod_iff (biprod.inl : X ⟶ X ⊞ Y)).mp inferInstance).2
  have : Mono (biprod.inr : Y ⟶ X ⊞ Y).2 :=
    ((mono_prod_iff (biprod.inr : Y ⟶ X ⊞ Y)).mp inferInstance).2
  exact isZero_of_biproduct_split (biprod.inl : X ⟶ X ⊞ Y).2 (biprod.inr : Y ⟶ X ⊞ Y).2
    (biprod.fst : X ⊞ Y ⟶ X).2 (biprod.snd : X ⊞ Y ⟶ Y).2
    (congrArg _root_.Prod.snd (biprod.total (X := X) (Y := Y)))

/-- `diagZeroProdRat` is closed under binary products. -/
instance instIsClosedUnderBinaryProductsDiagZeroProdRat :
    diagZeroProdRat.IsClosedUnderBinaryProducts := by
  refine diagZeroProdRat.isClosedUnderBinaryProducts_of_prop_biprod fun X Y hX hY ↦ ?_
  rw [diagZeroProdRat_iff, isZero_biprod_fst_iff, isZero_biprod_snd_iff]
  rcases (diagZeroProdRat_iff X).mp hX with ⟨hx₁, hx₂⟩ | ⟨hx₁, hx₂⟩
  · rcases (diagZeroProdRat_iff Y).mp hY with ⟨hy₁, hy₂⟩ | ⟨hy₁, hy₂⟩
    · exact Or.inl ⟨⟨hx₁, hy₁⟩, ⟨hx₂, hy₂⟩⟩
    · exact Or.inr ⟨fun h ↦ hy₁ h.2, fun h ↦ hy₂ h.2⟩
  · exact Or.inr ⟨fun h ↦ hx₁ h.1, fun h ↦ hx₂ h.1⟩

private lemma exists_exact_diagZeroProdRat_of_isZero_fst
    {P : ModuleCat.{0} ℚ × ModuleCat.{0} ℚ} (h1 : IsZero P.1) (h2 : ¬ IsZero P.2) :
    ∃ (M₀ M₁ : ModuleCat.{0} ℚ × ModuleCat.{0} ℚ) (m : P ⟶ M₀) (q : M₀ ⟶ M₁) (hz : m ≫ q = 0),
      diagZeroProdRat M₀ ∧ diagZeroProdRat M₁ ∧ (ShortComplex.mk m q hz).Exact ∧ Epi q ∧
        IsLeftApproximation diagZeroProdRat m := by
  let Q : ModuleCat.{0} ℚ := ModuleCat.of ℚ ℚ
  let M₀ : ModuleCat.{0} ℚ × ModuleCat.{0} ℚ := (Q, P.2 ⊞ P.2)
  let M₁ : ModuleCat.{0} ℚ × ModuleCat.{0} ℚ := (Q, P.2)
  let m : P ⟶ M₀ := (0, biprod.inl)
  let q : M₀ ⟶ M₁ := (𝟙 Q, biprod.snd)
  have hz : m ≫ q = 0 := Prod.hom_ext zero_comp biprod.inl_snd
  let sp : (ShortComplex.mk m q hz).Splitting :=
    { r := (0, biprod.fst)
      s := (𝟙 Q, biprod.inr)
      s_g := Prod.hom_ext (Category.id_comp _) biprod.inr_snd
      f_r := Prod.hom_ext (h1.eq_of_src _ _) biprod.inl_fst
      id := Prod.hom_ext (by dsimp [q]; rw [zero_comp, Category.id_comp, zero_add])
        (by dsimp [m, q]; exact biprod.total) }
  have hM₀ : diagZeroProdRat M₀ :=
    Or.inr ⟨not_isZero_moduleCat_rat, fun h ↦ h2 (h.of_mono (biprod.inl : P.2 ⟶ _))⟩
  have hM₁ : diagZeroProdRat M₁ := Or.inr ⟨not_isZero_moduleCat_rat, h2⟩
  refine ⟨M₀, M₁, m, q, hz, hM₀, hM₁, sp.exact, sp.epi_g, hM₀, fun B' _ g ↦ ?_⟩
  exact ⟨(0, biprod.desc g.2 0), Prod.hom_ext (h1.eq_of_src _ _) (by dsimp [m]; simp)⟩

private lemma exists_exact_diagZeroProdRat_of_isZero_snd
    {P : ModuleCat.{0} ℚ × ModuleCat.{0} ℚ} (h1 : ¬ IsZero P.1) (h2 : IsZero P.2) :
    ∃ (M₀ M₁ : ModuleCat.{0} ℚ × ModuleCat.{0} ℚ) (m : P ⟶ M₀) (q : M₀ ⟶ M₁) (hz : m ≫ q = 0),
      diagZeroProdRat M₀ ∧ diagZeroProdRat M₁ ∧ (ShortComplex.mk m q hz).Exact ∧ Epi q ∧
        IsLeftApproximation diagZeroProdRat m := by
  let Q : ModuleCat.{0} ℚ := ModuleCat.of ℚ ℚ
  let M₀ : ModuleCat.{0} ℚ × ModuleCat.{0} ℚ := (P.1 ⊞ P.1, Q)
  let M₁ : ModuleCat.{0} ℚ × ModuleCat.{0} ℚ := (P.1, Q)
  let m : P ⟶ M₀ := (biprod.inl, 0)
  let q : M₀ ⟶ M₁ := (biprod.snd, 𝟙 Q)
  have hz : m ≫ q = 0 := Prod.hom_ext biprod.inl_snd zero_comp
  let sp : (ShortComplex.mk m q hz).Splitting :=
    { r := (biprod.fst, 0)
      s := (biprod.inr, 𝟙 Q)
      s_g := Prod.hom_ext biprod.inr_snd (Category.id_comp _)
      f_r := Prod.hom_ext biprod.inl_fst (h2.eq_of_src _ _)
      id := Prod.hom_ext (by dsimp [m, q]; exact biprod.total)
        (by dsimp [q]; rw [zero_comp, Category.id_comp, zero_add]) }
  have hM₀ : diagZeroProdRat M₀ :=
    Or.inr ⟨fun h ↦ h1 (h.of_mono (biprod.inl : P.1 ⟶ _)), not_isZero_moduleCat_rat⟩
  have hM₁ : diagZeroProdRat M₁ := Or.inr ⟨h1, not_isZero_moduleCat_rat⟩
  refine ⟨M₀, M₁, m, q, hz, hM₀, hM₁, sp.exact, sp.epi_g, hM₀, fun B' _ g ↦ ?_⟩
  exact ⟨(biprod.desc g.1 0, 0), Prod.hom_ext (by dsimp [m]; simp) (h2.eq_of_src _ _)⟩

/-- Negative sharpness witness: `diagZeroProdRat` is support $\tau$-tilting on
`ModuleCat.{0} ℚ × ModuleCat.{0} ℚ`. -/
theorem isSupportTauTilting_diagZeroProdRat :
    IsSupportTauTilting.{0} diagZeroProdRat := by
  let Q : ModuleCat.{0} ℚ := ModuleCat.of ℚ ℚ
  have hQ : ¬ IsZero Q := not_isZero_moduleCat_rat
  refine ⟨⟨fun _ _ ↦ ?_, fun P _ ↦ ?_⟩, ⟨fun X ↦ ?_⟩⟩
  · rw [extLeftOrthogonal_one_eq_top_of_forall_projective instProjectiveProdRat]
    trivial
  · by_cases h1 : IsZero P.1 <;> by_cases h2 : IsZero P.2
    · have hP : diagZeroProdRat P := Or.inl ⟨h1, h2⟩
      have h0 : IsZero (0 : ModuleCat.{0} ℚ × ModuleCat.{0} ℚ) :=
        (isZero_prod_iff _).mpr ⟨isZero_zero _, isZero_zero _⟩
      exact ⟨P, 0, 𝟙 P, 0, comp_zero, hP, Or.inl ⟨isZero_zero _, isZero_zero _⟩,
        exact_of_epi_zero (𝟙 P), epi_of_isZero_target h0, isLeftApproximation_id hP⟩
    · exact exists_exact_diagZeroProdRat_of_isZero_fst h1 h2
    · exact exists_exact_diagZeroProdRat_of_isZero_snd h1 h2
    · have hP : diagZeroProdRat P := Or.inr ⟨h1, h2⟩
      have h0 : IsZero (0 : ModuleCat.{0} ℚ × ModuleCat.{0} ℚ) :=
        (isZero_prod_iff _).mpr ⟨isZero_zero _, isZero_zero _⟩
      exact ⟨P, 0, 𝟙 P, 0, comp_zero, hP, Or.inl ⟨isZero_zero _, isZero_zero _⟩,
        exact_of_epi_zero (𝟙 P), epi_of_isZero_target h0, isLeftApproximation_id hP⟩
  · by_cases h1 : IsZero X.1 <;> by_cases h2 : IsZero X.2
    · exact ⟨X, 𝟙 X, isRightApproximation_id (Or.inl ⟨h1, h2⟩)⟩
    · refine ⟨(Q, X.2), (0, 𝟙 X.2), Or.inr ⟨hQ, h2⟩, fun A' _ g ↦ ?_⟩
      exact ⟨(0, g.2), Prod.hom_ext (h1.eq_of_tgt _ _) (Category.comp_id _)⟩
    · refine ⟨(X.1, Q), (𝟙 X.1, 0), Or.inr ⟨h1, hQ⟩, fun A' _ g ↦ ?_⟩
      exact ⟨(g.1, 0), Prod.hom_ext (Category.comp_id _) (h2.eq_of_tgt _ _)⟩
    · exact ⟨X, 𝟙 X, isRightApproximation_id (Or.inr ⟨h1, h2⟩)⟩

/-- The pair `(ModuleCat.of ℚ ℚ, 0)` belongs to `diagZeroProdRat.fac.extLeftOrthogonal 1 ⊓
diagZeroProdRat.fac`. -/
theorem mem_extLeftOrthogonal_one_fac_inf_fac_diagZeroProdRat :
    (diagZeroProdRat.fac.extLeftOrthogonal.{0} 1 ⊓ diagZeroProdRat.fac)
      (ModuleCat.of ℚ ℚ, (0 : ModuleCat.{0} ℚ)) := by
  refine ⟨diagZeroProdRat.fac.extLeftOrthogonal_of_projective _ 0, ?_⟩
  let Q : ModuleCat.{0} ℚ := ModuleCat.of ℚ ℚ
  have hQ : ¬ IsZero Q := not_isZero_moduleCat_rat
  refine ⟨(Q, Q), Or.inr ⟨hQ, hQ⟩, (𝟙 Q, (0 : Q ⟶ 0)), ?_⟩
  exact (epi_prod_iff ((𝟙 Q, (0 : Q ⟶ 0)) : (Q, Q) ⟶ (Q, 0))).mpr
    ⟨inferInstance, (isZero_zero _).epi _⟩

/-- The pair `(ModuleCat.of ℚ ℚ, 0)` does not belong to `diagZeroProdRat`. -/
theorem not_diagZeroProdRat_rat_zero :
    ¬ diagZeroProdRat (ModuleCat.of ℚ ℚ, (0 : ModuleCat.{0} ℚ)) := by
  rintro (⟨h₁, _⟩ | ⟨_, h₂⟩)
  · exact not_isZero_moduleCat_rat h₁
  · exact h₂ (isZero_zero _)

/-- `diagZeroProdRat` is not stable under retracts. -/
theorem not_isStableUnderRetracts_diagZeroProdRat :
    ¬ diagZeroProdRat.IsStableUnderRetracts := fun _ ↦ by
  let Q : ModuleCat.{0} ℚ := ModuleCat.of ℚ ℚ
  have r : Retract (Q, (0 : ModuleCat.{0} ℚ)) (Q, Q) :=
    { i := (𝟙 Q, 0), r := (𝟙 Q, 0)
      retract := Prod.hom_ext (Category.id_comp _) ((isZero_zero _).eq_of_src _ _) }
  exact not_diagZeroProdRat_rat_zero
    (diagZeroProdRat.prop_of_retract r
      (Or.inr ⟨not_isZero_moduleCat_rat, not_isZero_moduleCat_rat⟩))

/-- Negative sharpness witness: `diagZeroProdRat` satisfies `IsClosedUnderIsomorphisms`,
`IsClosedUnderBinaryProducts`, and `IsSupportTauTilting`, yet
`diagZeroProdRat.fac.extLeftOrthogonal 1 ⊓ diagZeroProdRat.fac ≠ diagZeroProdRat`, showing that
`IsStableUnderRetracts` cannot be dropped from AST Theorem 5.7. -/
theorem extLeftOrthogonal_one_fac_inf_fac_ne_diagZeroProdRat :
    diagZeroProdRat.fac.extLeftOrthogonal.{0} 1 ⊓ diagZeroProdRat.fac ≠ diagZeroProdRat := by
  intro heq
  have hmem := mem_extLeftOrthogonal_one_fac_inf_fac_diagZeroProdRat
  rw [heq] at hmem
  exact not_diagZeroProdRat_rat_zero hmem

end ConcreteWitnesses

end Abelian

end CategoryTheory
