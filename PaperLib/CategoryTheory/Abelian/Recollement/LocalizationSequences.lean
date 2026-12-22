/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The PaperLib contributors
-/
module

public import PaperLib.CategoryTheory.Abelian.Recollement.Basic

/-!
# Localization Exact Sequences in Abelian Recollements

This module proves Psaroudakis–Vitória's four-term localization exact sequences
(Psaroudakis and Vitória, 2014, Proposition 2.8) for an arbitrary abelian recollement
`CategoryTheory.Abelian.Recollement A B C`, without assuming exactness of `iStar` or `iShriek`
(`Recollement.IsGood`):

1. For every `X : B`, the unit `R.adjIStarILowerStar.unit.app X : X ⟶ i_* i^* X` is an
   epimorphism, the counit `R.adjILowerStarIShriek.counit.app X : i_* i^! X ⟶ X` is a
   monomorphism, and the middle pairs `j_! j^* X ⟶ X ⟶ i_* i^* X` and
   `i_* i^! X ⟶ X ⟶ j_* j^* X` are exact.
2. Consequently, there exist objects `M', N' : A` and exact four-term sequences
   `0 ⟶ i_* M' ⟶ j_! j^* X ⟶ X ⟶ i_* i^* X ⟶ 0` and
   `0 ⟶ i_* i^! X ⟶ X ⟶ j_* j^* X ⟶ i_* N' ⟶ 0`.
3. A general separation theorem in `Recollement.arrow D` (specialized to `ModuleCat.{0} ℚ`) shows
   that `M'` is necessarily nonzero for `X = (Q₀ ⟶ 0)` whenever `¬ IsZero Q₀`, demonstrating that
   the four-term sequence does not collapse to three terms when the recollement is not good.

## Main results

* `CategoryTheory.Abelian.Recollement.epi_iStar_unit`,
  `CategoryTheory.Abelian.Recollement.mono_iShriek_counit`: universal epimorphism and
  monomorphism properties of the closed-functor unit and counit.
* `CategoryTheory.Abelian.Recollement.exact_jShriek_counit_iStar_unit`,
  `CategoryTheory.Abelian.Recollement.exact_iShriek_counit_jStar_unit`: exactness of the
  canonical three-term sequences in any abelian recollement.
* `CategoryTheory.Abelian.Recollement.isZero_jStar_kernel_jShriek_counit`,
  `CategoryTheory.Abelian.Recollement.isZero_jStar_cokernel_jStar_unit`,
  `CategoryTheory.Abelian.Recollement.exists_exact_jShriek_jStar_iStar`,
  `CategoryTheory.Abelian.Recollement.exists_exact_iShriek_jStar_jLowerStar`:
  Psaroudakis–Vitória's four-term localization exact sequences.
* `PaperLib.CategoryTheory.Abelian.Recollement.not_isZero_of_exact_jShriek_counit_arrow`,
  `PaperLib.CategoryTheory.Abelian.Recollement.exists_nonzero_kernel_arrow_of_not_isZero`,
  `CategoryTheory.Abelian.Recollement.exists_nonzero_kernel_arrow_moduleCat_rat`:
  non-good separation theorems on `Fin 2 ⥤ D` and `Fin 2 ⥤ ModuleCat.{0} ℚ`.

## References

* C. Psaroudakis and J. Vitória, *Recollements of Module Categories*, Appl. Categor. Struct.
  **22** (2014), 579–593 (online 2013), Proposition 2.8, `doi:10.1007/s10485-013-9323-x`.
* V. Franjou and T. Pirashvili, *Comparison of abelian categories recollements*, Doc. Math. **9**
  (2004), 41–56, `doi:10.4171/dm/156`.
* A. A. Beilinson, J. Bernstein, P. Deligne, and O. Gabber, *Faisceaux pervers*, Astérisque
  **100**, Soc. Math. France, Paris, 1982, MR751966.
* H. Krause, *Homological Theory of Representations*, Cambridge University Press, 2021,
  `doi:10.1017/9781108979108`.
* M. Kashiwara and P. Schapira, *Categories and Sheaves*, Springer, Berlin, 2006,
  `doi:10.1007/3-540-27950-4`.
* Yingying Zhang, *Reduction of wide subcategories and recollements*, arXiv:1801.04410 (2018)
  (source licensed under CC BY 4.0).

## Tags

abelian category, recollement, localization exact sequence, Psaroudakis-Vitória
-/

public section

universe v₁ v₂ v₃ u₁ u₂ u₃

namespace CategoryTheory.Abelian.Recollement

open CategoryTheory CategoryTheory.Category CategoryTheory.Limits ZeroObject

section LocalizationSequences

variable {A : Type u₁} [Category.{v₁} A] [Abelian A]
  {B : Type u₂} [Category.{v₂} B] [Abelian B]
  {C : Type u₃} [Category.{v₃} C] [Abelian C]
  (R : Recollement A B C)

private lemma isIso_left_map_unit {D E : Type*} [Category* D] [Category* E]
    {L : D ⥤ E} {G : E ⥤ D} (adj : L ⊣ G) [IsIso adj.counit] (X : D) :
    IsIso (L.map (adj.unit.app X)) := by
  have hComp : IsIso (L.map (adj.unit.app X) ≫ adj.counit.app (L.obj X)) := by
    rw [adj.left_triangle_components X]
    exact inferInstanceAs (IsIso (𝟙 (L.obj X)))
  exact IsIso.of_isIso_comp_right (L.map (adj.unit.app X)) (adj.counit.app (L.obj X))

private lemma isIso_right_map_counit {D E : Type*} [Category* D] [Category* E]
    {L : D ⥤ E} {G : E ⥤ D} (adj : L ⊣ G) [IsIso adj.unit] (Y : E) :
    IsIso (G.map (adj.counit.app Y)) := by
  have hComp : IsIso (adj.unit.app (G.obj Y) ≫ G.map (adj.counit.app Y)) := by
    rw [adj.right_triangle_components Y]
    exact inferInstanceAs (IsIso (𝟙 (G.obj Y)))
  exact IsIso.of_isIso_comp_left (adj.unit.app (G.obj Y)) (G.map (adj.counit.app Y))

/-- In any abelian recollement `R`, the unit `R.adjIStarILowerStar.unit.app X : X ⟶ i_* i^* X`
is an epimorphism for every `X : B`. -/
theorem epi_iStar_unit (X : B) : Epi (R.adjIStarILowerStar.unit.app X) := by
  let u : X ⟶ R.iLowerStar.obj (R.iStar.obj X) := R.adjIStarILowerStar.unit.app X
  have hIsIsoIStarU : IsIso (R.iStar.map u) := isIso_left_map_unit R.adjIStarILowerStar X
  let Q := cokernel u
  have hjQ : IsZero (R.jStar.obj Q) := by
    have hEpiMap : Epi (R.jStar.map (cokernel.π u)) := inferInstance
    rw [IsZero.iff_id_eq_zero, ← cancel_epi (R.jStar.map (cokernel.π u)), comp_zero]
    exact (R.isZero_jStar_iLowerStar (R.iStar.obj X)).eq_of_src _ _
  have hiQ : IsZero (R.iStar.obj Q) :=
    (isZero_cokernel_of_epi (R.iStar.map u)).of_iso (PreservesCokernel.iso R.iStar u)
  have hQ : IsZero Q := (R.isZero_iff_jStar_and_iStar Q).mpr ⟨hjQ, hiQ⟩
  exact Abelian.epi_of_cokernel_π_eq_zero u (hQ.eq_of_tgt _ _)

/-- In any abelian recollement `R`, the counit
`R.adjILowerStarIShriek.counit.app X : i_* i^! X ⟶ X` is a monomorphism for every `X : B`. -/
theorem mono_iShriek_counit (X : B) : Mono (R.adjILowerStarIShriek.counit.app X) := by
  have hEpi : Epi (R.op.adjIStarILowerStar.unit.app (Opposite.op X)) :=
    epi_iStar_unit R.op (Opposite.op X)
  exact unop_mono_of_epi (R.op.adjIStarILowerStar.unit.app (Opposite.op X))

/-- In any abelian recollement `R`, the sequence `j_! j^* X ⟶ X ⟶ i_* i^* X` is exact for every
`X : B` (without assuming `i^*` is left exact). -/
theorem exact_jShriek_counit_iStar_unit (X : B) :
    (ShortComplex.mk (R.adjJShriekJStar.counit.app X) (R.adjIStarILowerStar.unit.app X)
      (R.jShriekCounit_comp_iStarUnit X)).Exact := by
  let ε : R.jShriek.obj (R.jStar.obj X) ⟶ X := R.adjJShriekJStar.counit.app X
  let u : X ⟶ R.iLowerStar.obj (R.iStar.obj X) := R.adjIStarILowerStar.unit.app X
  let q : cokernel ε ⟶ R.iLowerStar.obj (R.iStar.obj X) :=
    cokernel.desc ε u (R.jShriekCounit_comp_iStarUnit X)
  -- Step 1: `j^*(coker ε) = 0`, so `coker ε ≅ i_*(M₀)` for some `M₀ : A`.
  have hIsIsoJStarEps : IsIso (R.jStar.map ε) := isIso_right_map_counit R.adjJShriekJStar X
  have hjCok : IsZero (R.jStar.obj (cokernel ε)) :=
    (isZero_cokernel_of_epi (R.jStar.map ε)).of_iso (PreservesCokernel.iso R.jStar ε)
  obtain ⟨M₀, ⟨e⟩⟩ := (R.essImage_iLowerStar_iff_isZero_jStar (cokernel ε)).mpr hjCok
  -- Step 2: `i^*(π_ε)` and `i^*(u)` are isomorphisms, hence `i^*(q)` is an isomorphism.
  have hIsIsoIStarU : IsIso (R.iStar.map u) := isIso_left_map_unit R.adjIStarILowerStar X
  have hIsIsoIStarPi : IsIso (R.iStar.map (cokernel.π ε)) := by
    have hColim : IsColimit (CokernelCofork.ofπ (R.iStar.map (cokernel.π ε))
        (by rw [← R.iStar.map_comp, cokernel.condition, R.iStar.map_zero])) :=
      isColimitCoforkMapOfIsColimit' R.iStar (cokernel.condition ε) (cokernelIsCokernel ε)
    have hEps0 : R.iStar.map ε = 0 := (R.isZero_iStar_jShriek (R.jStar.obj X)).eq_of_src _ _
    let cf : CokernelCofork (R.iStar.map ε) :=
      CokernelCofork.ofπ (𝟙 (R.iStar.obj X)) (by rw [hEps0, zero_comp])
    let invPi : R.iStar.obj (cokernel ε) ⟶ R.iStar.obj X := hColim.desc cf
    have hFacPi : R.iStar.map (cokernel.π ε) ≫ invPi = 𝟙 (R.iStar.obj X) :=
      hColim.fac cf WalkingParallelPair.one
    refine ⟨⟨invPi, hFacPi, ?_⟩⟩
    rw [← cancel_epi (R.iStar.map (cokernel.π ε)), reassoc_of% hFacPi, comp_id]
  have hFac : R.iStar.map (cokernel.π ε) ≫ R.iStar.map q = R.iStar.map u := by
    rw [← R.iStar.map_comp, cokernel.π_desc]
  have hIsIsoIStarQ : IsIso (R.iStar.map q) := by
    have : IsIso (R.iStar.map (cokernel.π ε) ≫ R.iStar.map q) := by
      rw [hFac]
      exact hIsIsoIStarU
    exact IsIso.of_isIso_comp_left (R.iStar.map (cokernel.π ε)) (R.iStar.map q)
  -- Step 3: Lift `e.hom ≫ q` along fully faithful `i_*` and invert via `i^* ∘ i_* ≅ id`.
  let r : M₀ ⟶ R.iStar.obj X := R.iLowerStar.preimage (e.hom ≫ q)
  have hr : R.iLowerStar.map r = e.hom ≫ q := R.iLowerStar.map_preimage (e.hom ≫ q)
  have hIsIsoIStarMapR : IsIso (R.iStar.map (R.iLowerStar.map r)) := by
    rw [hr, R.iStar.map_comp]
    infer_instance
  have hNatR : R.iStar.map (R.iLowerStar.map r) ≫ R.iStarCompILowerStarIso.hom.app (R.iStar.obj X) =
      R.iStarCompILowerStarIso.hom.app M₀ ≫ r :=
    R.iStarCompILowerStarIso.hom.naturality r
  have hIsIsoR : IsIso r := by
    have hEq : r = R.iStarCompILowerStarIso.inv.app M₀ ≫
        R.iStar.map (R.iLowerStar.map r) ≫ R.iStarCompILowerStarIso.hom.app (R.iStar.obj X) := by
      rw [hNatR, Iso.inv_hom_id_app_assoc]
    rw [hEq]
    infer_instance
  have hIsIsoEq : IsIso (e.hom ≫ q) := by
    rw [← hr]
    infer_instance
  have hIsIsoQ : IsIso q := IsIso.of_isIso_comp_left e.hom q
  have hCok : IsColimit (CokernelCofork.ofπ u (R.jShriekCounit_comp_iStarUnit X)) := by
    refine IsColimit.ofIsoColimit (cokernelIsCokernel ε) (Cofork.ext (asIso q) ?_)
    exact cokernel.π_desc ε u (R.jShriekCounit_comp_iStarUnit X)
  exact ShortComplex.exact_of_g_is_cokernel _ hCok

/-- In any abelian recollement `R`, the sequence `i_* i^! X ⟶ X ⟶ j_* j^* X` is exact for every
`X : B` (without assuming `i^!` is right exact). -/
theorem exact_iShriek_counit_jStar_unit (X : B) :
    (ShortComplex.mk (R.adjILowerStarIShriek.counit.app X) (R.adjJStarJLowerStar.unit.app X)
      (R.iShriekCounit_comp_jStarUnit X)).Exact := by
  have hOp : (ShortComplex.mk (R.op.adjJShriekJStar.counit.app (Opposite.op X))
      (R.op.adjIStarILowerStar.unit.app (Opposite.op X))
      (R.op.jShriekCounit_comp_iStarUnit (Opposite.op X))).Exact :=
    exact_jShriek_counit_iStar_unit R.op (Opposite.op X)
  exact (ShortComplex.exact_op_iff _).mp hOp

/-- For every `X : B`, `j^* (kernel (R.adjJShriekJStar.counit.app X))` is a zero object. -/
theorem isZero_jStar_kernel_jShriek_counit (X : B) :
    IsZero (R.jStar.obj (kernel (R.adjJShriekJStar.counit.app X))) := by
  let ε := R.adjJShriekJStar.counit.app X
  have hIsIsoJStarEps : IsIso (R.jStar.map ε) := isIso_right_map_counit R.adjJShriekJStar X
  exact (isZero_kernel_of_mono (R.jStar.map ε)).of_iso (PreservesKernel.iso R.jStar ε)

/-- For every `X : B`, `j^* (cokernel (R.adjJStarJLowerStar.unit.app X))` is a zero object. -/
theorem isZero_jStar_cokernel_jStar_unit (X : B) :
    IsZero (R.jStar.obj (cokernel (R.adjJStarJLowerStar.unit.app X))) := by
  let u := R.adjJStarJLowerStar.unit.app X
  have hIsIsoJStarU : IsIso (R.jStar.map u) := isIso_left_map_unit R.adjJStarJLowerStar X
  exact (isZero_cokernel_of_epi (R.jStar.map u)).of_iso (PreservesCokernel.iso R.jStar u)

/-- **Psaroudakis–Vitória Proposition 2.8 (left localization sequence)**: for every `X : B` in an
arbitrary abelian recollement `R`, there exists `M' : A` and an exact sequence
`0 ⟶ i_* M' ⟶ j_! j^* X ⟶ X ⟶ i_* i^* X ⟶ 0`. -/
theorem exists_exact_jShriek_jStar_iStar (X : B) :
    ∃ (M' : A) (ι : R.iLowerStar.obj M' ⟶ R.jShriek.obj (R.jStar.obj X))
      (hι : ι ≫ R.adjJShriekJStar.counit.app X = 0),
      Mono ι ∧
      (ShortComplex.mk ι (R.adjJShriekJStar.counit.app X) hι).Exact ∧
      (ShortComplex.mk (R.adjJShriekJStar.counit.app X) (R.adjIStarILowerStar.unit.app X)
        (R.jShriekCounit_comp_iStarUnit X)).Exact ∧
      Epi (R.adjIStarILowerStar.unit.app X) := by
  let ε := R.adjJShriekJStar.counit.app X
  obtain ⟨M', ⟨e⟩⟩ :=
    (R.essImage_iLowerStar_iff_isZero_jStar (kernel ε)).mpr
      (isZero_jStar_kernel_jShriek_counit R X)
  let ι : R.iLowerStar.obj M' ⟶ R.jShriek.obj (R.jStar.obj X) := e.hom ≫ kernel.ι ε
  have hι : ι ≫ ε = 0 := by simp [ι]
  have hExactLeft : (ShortComplex.mk ι ε hι).Exact := by
    have hKerExact : (ShortComplex.mk (kernel.ι ε) ε (kernel.condition ε)).Exact :=
      ShortComplex.exact_of_f_is_kernel _ (kernelIsKernel ε)
    have hIso : ShortComplex.mk (kernel.ι ε) ε (kernel.condition ε) ≅
        ShortComplex.mk ι ε hι :=
      ShortComplex.isoMk e.symm (Iso.refl _) (Iso.refl _) (by simp [ι]) (by simp)
    exact ShortComplex.exact_of_iso hIso hKerExact
  exact ⟨M', ι, hι, inferInstance, hExactLeft,
    exact_jShriek_counit_iStar_unit R X, epi_iStar_unit R X⟩

/-- **Psaroudakis–Vitória Proposition 2.8 (right localization sequence)**: for every `X : B` in an
arbitrary abelian recollement `R`, there exists `N' : A` and an exact sequence
`0 ⟶ i_* i^! X ⟶ X ⟶ j_* j^* X ⟶ i_* N' ⟶ 0`. -/
theorem exists_exact_iShriek_jStar_jLowerStar (X : B) :
    ∃ (N' : A) (π : R.jLowerStar.obj (R.jStar.obj X) ⟶ R.iLowerStar.obj N')
      (hπ : R.adjJStarJLowerStar.unit.app X ≫ π = 0),
      Mono (R.adjILowerStarIShriek.counit.app X) ∧
      (ShortComplex.mk (R.adjILowerStarIShriek.counit.app X) (R.adjJStarJLowerStar.unit.app X)
        (R.iShriekCounit_comp_jStarUnit X)).Exact ∧
      (ShortComplex.mk (R.adjJStarJLowerStar.unit.app X) π hπ).Exact ∧
      Epi π := by
  obtain ⟨N'op, ιOp, hιOp, hMonoOp, hEx1Op, _, _⟩ :=
    exists_exact_jShriek_jStar_iStar R.op (Opposite.op X)
  let N' : A := N'op.unop
  let π : R.jLowerStar.obj (R.jStar.obj X) ⟶ R.iLowerStar.obj N' := ιOp.unop
  have hπ : R.adjJStarJLowerStar.unit.app X ≫ π = 0 := congrArg Quiver.Hom.unop hιOp
  have hEx2 : (ShortComplex.mk (R.adjJStarJLowerStar.unit.app X) π hπ).Exact :=
    (ShortComplex.exact_op_iff _).mp hEx1Op
  have hEpiPi : Epi π := unop_epi_of_mono ιOp
  exact ⟨N', π, hπ, mono_iShriek_counit R X,
    exact_iShriek_counit_jStar_unit R X, hEx2, hEpiPi⟩

end LocalizationSequences

end CategoryTheory.Abelian.Recollement

namespace PaperLib

open CategoryTheory CategoryTheory.Category CategoryTheory.Limits ZeroObject
  CategoryTheory.Abelian CategoryTheory.Abelian.Recollement

namespace CategoryTheory.Abelian.Recollement

section Separation

/-- For any abelian category `D` and nonzero object `Q₀ : D`, any object `M' : D` fitting into an
exact sequence `i_* M' ⟶ j_! j^* X ⟶ X` at `X := ComposableArrows.mk₁ (0 : Q₀ ⟶ (0 : D))` in
`Recollement.arrow D` must be nonzero (`¬ IsZero M'`). -/
theorem not_isZero_of_exact_jShriek_counit_arrow {D : Type u₁} [Category.{v₁} D] [Abelian D]
    {Q₀ : D} (hQ₀ : ¬ IsZero Q₀) (M' : D)
    (ι : (Recollement.arrow D).iLowerStar.obj M' ⟶
      (Recollement.arrow D).jShriek.obj
        ((Recollement.arrow D).jStar.obj (ComposableArrows.mk₁ (0 : Q₀ ⟶ (0 : D)))))
    (hι : ι ≫ (Recollement.arrow D).adjJShriekJStar.counit.app
      (ComposableArrows.mk₁ (0 : Q₀ ⟶ (0 : D))) = 0)
    (hEx : (ShortComplex.mk ι
      ((Recollement.arrow D).adjJShriekJStar.counit.app
        (ComposableArrows.mk₁ (0 : Q₀ ⟶ (0 : D)))) hι).Exact) :
    ¬ IsZero M' := by
  let R := Recollement.arrow D
  let X : Fin 2 ⥤ D := ComposableArrows.mk₁ (0 : Q₀ ⟶ (0 : D))
  intro hM'
  have hExact1 := hEx.map ((evaluation (Fin 2) D).obj 1)
  have hZeroLeft : IsZero (((evaluation (Fin 2) D).obj 1).obj (R.iLowerStar.obj M')) := hM'
  have hZeroRight : IsZero (((evaluation (Fin 2) D).obj 1).obj X) := isZero_zero _
  have hSrcZero :
      IsZero (((evaluation (Fin 2) D).obj 1).obj (R.jShriek.obj (R.jStar.obj X))) :=
    hExact1.isZero_of_both_isZero hZeroLeft hZeroRight
  exact hQ₀ hSrcZero

/-- Separation theorem in `Recollement.arrow D`: for any nonzero object `Q₀ : D` (`¬ IsZero Q₀`),
at `X := ComposableArrows.mk₁ (0 : Q₀ ⟶ (0 : D))`, the kernel object `M'` in the four-term exact
sequence `0 ⟶ i_* M' ⟶ j_! j^* X ⟶ X ⟶ i_* i^* X ⟶ 0` exists and is nonzero (`¬ IsZero M'`). -/
theorem exists_nonzero_kernel_arrow_of_not_isZero {D : Type u₁} [Category.{v₁} D] [Abelian D]
    {Q₀ : D} (hQ₀ : ¬ IsZero Q₀) :
    ∃ (M' : D)
      (ι : (Recollement.arrow D).iLowerStar.obj M' ⟶
        (Recollement.arrow D).jShriek.obj
          ((Recollement.arrow D).jStar.obj (ComposableArrows.mk₁ (0 : Q₀ ⟶ (0 : D)))))
      (hι : ι ≫ (Recollement.arrow D).adjJShriekJStar.counit.app
        (ComposableArrows.mk₁ (0 : Q₀ ⟶ (0 : D))) = 0),
      Mono ι ∧
      (ShortComplex.mk ι
        ((Recollement.arrow D).adjJShriekJStar.counit.app
          (ComposableArrows.mk₁ (0 : Q₀ ⟶ (0 : D)))) hι).Exact ∧
      (ShortComplex.mk
        ((Recollement.arrow D).adjJShriekJStar.counit.app
          (ComposableArrows.mk₁ (0 : Q₀ ⟶ (0 : D))))
        ((Recollement.arrow D).adjIStarILowerStar.unit.app
          (ComposableArrows.mk₁ (0 : Q₀ ⟶ (0 : D))))
        ((Recollement.arrow D).jShriekCounit_comp_iStarUnit
          (ComposableArrows.mk₁ (0 : Q₀ ⟶ (0 : D))))).Exact ∧
      Epi ((Recollement.arrow D).adjIStarILowerStar.unit.app
        (ComposableArrows.mk₁ (0 : Q₀ ⟶ (0 : D)))) ∧
      ¬ IsZero M' := by
  obtain ⟨M', ι, hι, hMono, hEx1, hEx2, hEpi⟩ :=
    exists_exact_jShriek_jStar_iStar (Recollement.arrow D)
      (ComposableArrows.mk₁ (0 : Q₀ ⟶ (0 : D)))
  exact ⟨M', ι, hι, hMono, hEx1, hEx2, hEpi,
    not_isZero_of_exact_jShriek_counit_arrow hQ₀ M' ι hι hEx1⟩

end Separation

end CategoryTheory.Abelian.Recollement

end PaperLib

namespace CategoryTheory.Abelian.Recollement

open CategoryTheory CategoryTheory.Category CategoryTheory.Limits ZeroObject

section Separation

/-- Separation theorem on `Fin 2 ⥤ ModuleCat.{0} ℚ`: in the non-good arrow recollement
`Recollement.arrow (ModuleCat.{0} ℚ)`, at `X := ComposableArrows.mk₁ (0 : ModuleCat.of ℚ ℚ ⟶ 0)`,
the kernel object `M'` in the four-term exact sequence
`0 ⟶ i_* M' ⟶ j_! j^* X ⟶ X ⟶ i_* i^* X ⟶ 0` exists and is nonzero (`¬ IsZero M'`). -/
theorem exists_nonzero_kernel_arrow_moduleCat_rat :
    ∃ (X : Fin 2 ⥤ ModuleCat.{0} ℚ) (M' : ModuleCat.{0} ℚ)
      (ι : (Recollement.arrow (ModuleCat.{0} ℚ)).iLowerStar.obj M' ⟶
        (Recollement.arrow (ModuleCat.{0} ℚ)).jShriek.obj
          ((Recollement.arrow (ModuleCat.{0} ℚ)).jStar.obj X))
      (hι : ι ≫ (Recollement.arrow (ModuleCat.{0} ℚ)).adjJShriekJStar.counit.app X = 0),
      Mono ι ∧
      (ShortComplex.mk ι
        ((Recollement.arrow (ModuleCat.{0} ℚ)).adjJShriekJStar.counit.app X) hι).Exact ∧
      (ShortComplex.mk
        ((Recollement.arrow (ModuleCat.{0} ℚ)).adjJShriekJStar.counit.app X)
        ((Recollement.arrow (ModuleCat.{0} ℚ)).adjIStarILowerStar.unit.app X)
        ((Recollement.arrow (ModuleCat.{0} ℚ)).jShriekCounit_comp_iStarUnit X)).Exact ∧
      Epi ((Recollement.arrow (ModuleCat.{0} ℚ)).adjIStarILowerStar.unit.app X) ∧
      ¬ IsZero M' := by
  obtain ⟨M', ι, hι, hMono, hEx1, hEx2, hEpi, hNZ⟩ :=
    PaperLib.CategoryTheory.Abelian.Recollement.exists_nonzero_kernel_arrow_of_not_isZero
      (Q₀ := ModuleCat.of ℚ ℚ) fun h ↦
        not_subsingleton ℚ (ModuleCat.isZero_of_iff_subsingleton.mp h)
  exact ⟨ComposableArrows.mk₁ (0 : ModuleCat.of ℚ ℚ ⟶ (0 : ModuleCat.{0} ℚ)),
    M', ι, hι, hMono, hEx1, hEx2, hEpi, hNZ⟩

end Separation

end CategoryTheory.Abelian.Recollement
