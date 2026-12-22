module

public import PaperLib.AlgebraicGeometry.Picard.Basic
public import TauCeti.AlgebraicGeometry.EffectiveCartierDivisor.Characterization
public import TauCeti.AlgebraicGeometry.IdealSheaf.Image.Basic
public import TauCeti.AlgebraicGeometry.IdealSheaf.Image.Pullback

import TauCeti.Algebra.Category.ModuleCat.Sheaf.Invertible.FinitePresentation
import TauCeti.AlgebraicGeometry.LineBundle.Hom.Basic
import TauCeti.AlgebraicGeometry.LineBundle.Hom.Lifting
import TauCeti.CategoryTheory.Monoidal.Closed.Basic
import TauCeti.CategoryTheory.Monoidal.Rigid.DoubleDual

/-!
# Divisor Line Bundles, Canonical Global Sections, and Regular Global Sections

On an arbitrary scheme `X`, every effective Cartier divisor cut out by `I : X.IdealSheafData`
(`hI : I.IsEffectiveCartier`) determines an invertible ideal sheaf `I.sheaf`. Dualizing produces
the **divisor line bundle** `𝒪_X(D)` (`IsEffectiveCartier.divisorLineBundle`), whose Picard class
is `[I.sheaf]⁻¹`, together with a **canonical global section** `s_D ∈ Γ(𝒪_X(D), ⊤)`
(`IsEffectiveCartier.canonicalSection`) transpose to the canonical inclusion `I.sheaf ⟶ 𝒪_X`.

Conversely, for any invertible sheaf `L : InvertibleSheaf X` and global section `s ∈ Γ(L.obj, ⊤)`,
internal-Hom evaluation defines `L.dualEvaluationHom s : L.dual.obj ⟶ 𝒪_X` whose image ideal sheaf
`L.zeroLocusIdealSheaf s` cuts out a closed subscheme with complement equal to the nonvanishing
locus `L.obj.nonvanishingLocus s` for every `s`. A global section `s` is **regular**
(`L.IsRegularSection s`) when `Mono (L.dualEvaluationHom s)` — equivalently `r ↦ r • s|_U` is
injective on all opens `U`, or `L.obj.unitHomEquivTop.symm s` is a monomorphism, or local
trivialization coordinates are regular elements on affine charts, or `s ≠ 0` when `X` is integral.
The canonical global section `s_D` of `𝒪_X(D)` is always regular and its zero-locus ideal sheaf
recovers `I`.

## Main declarations

* `IsEffectiveCartier.divisorLineBundle`, `IsEffectiveCartier.canonicalSection`: divisor line
  bundle `𝒪_X(D) = I.sheaf^∨` and canonical global section `s_D`, with reciprocity
  `isRegularSection_canonicalSection`, `zeroLocusIdealSheaf_canonicalSection`,
  `nonvanishingLocus_canonicalSection`, and `isNowhereVanishing_canonicalSection_iff`.
* `InvertibleSheaf.dualEvaluationHom`, `InvertibleSheaf.zeroLocusIdealSheaf`,
  `InvertibleSheaf.IsRegularSection`, and `compl_support_zeroLocusIdealSheaf`: dual evaluation,
  zero-locus ideal sheaf, regular global sections, and global/local/integral characterizations.
-/

public section

open CategoryTheory AlgebraicGeometry Opposite TopologicalSpace MonoidalCategory MonoidalClosed

universe u

/-! ### 1. Divisor line bundle `𝒪_X(D)` and canonical global section `s_D` -/

namespace AlgebraicGeometry.Scheme.IdealSheafData

section DivisorLineBundle

variable {X : Scheme.{u}} {I : X.IdealSheafData}

/-- The **divisor line bundle** `𝒪_X(D)` associated to an effective Cartier divisor `D` cut out by
`I : X.IdealSheafData`, defined as the internal-Hom dual of the invertible ideal sheaf `I.sheaf`. -/
noncomputable def IsEffectiveCartier.divisorLineBundle (hI : I.IsEffectiveCartier) :
    TauCeti.AlgebraicGeometry.InvertibleSheaf X :=
  TauCeti.AlgebraicGeometry.InvertibleSheaf.dual hI.toInvertibleSheaf

/-- Definitional unfolding of `IsEffectiveCartier.divisorLineBundle` as the dual of
`hI.toInvertibleSheaf`. -/
theorem IsEffectiveCartier.divisorLineBundle_def (hI : I.IsEffectiveCartier) :
    hI.divisorLineBundle = TauCeti.AlgebraicGeometry.InvertibleSheaf.dual hI.toInvertibleSheaf := by
  rfl

/-- The underlying `𝒪_X`-module of `hI.divisorLineBundle` is `I.sheaf.dual`. -/
@[simp, grind =]
theorem IsEffectiveCartier.divisorLineBundle_obj (hI : I.IsEffectiveCartier) :
    hI.divisorLineBundle.obj = I.sheaf.dual := by
  rw [divisorLineBundle_def, TauCeti.AlgebraicGeometry.InvertibleSheaf.dual_obj,
    hI.toInvertibleSheaf_obj]

/-- In `Pic(X)`, the class of `𝒪_X(D)` is the inverse of the class of the ideal sheaf `𝒪_X(-D)`. -/
@[simp, grind =]
theorem IsEffectiveCartier.mk_divisorLineBundle (hI : I.IsEffectiveCartier) :
    TauCeti.AlgebraicGeometry.LineBundleClass.mk hI.divisorLineBundle =
      (TauCeti.AlgebraicGeometry.LineBundleClass.mk hI.toInvertibleSheaf)⁻¹ := by
  rw [divisorLineBundle_def, ← TauCeti.AlgebraicGeometry.LineBundleClass.inv_mk]

/-- Identification of `hI.divisorLineBundle.obj` with `(ihom I.sheaf).obj (𝟙_ X.Modules)` in
`X.Modules`. -/
theorem IsEffectiveCartier.divisorLineBundle_obj_eq_ihom (hI : I.IsEffectiveCartier) :
    (hI.divisorLineBundle.obj : X.Modules) = (ihom I.sheaf).obj (𝟙_ X.Modules) :=
  hI.divisorLineBundle_obj

/-- The **canonical global section** `s_D ∈ Γ(𝒪_X(D), ⊤)` of an effective Cartier divisor `D`,
corresponding under the internal-Hom adjunction to the canonical inclusion `I.sheaf ⟶ 𝒪_X`. -/
noncomputable def IsEffectiveCartier.canonicalSection (hI : I.IsEffectiveCartier) :
    Γ(hI.divisorLineBundle.obj, ⊤) :=
  let φ : 𝟙_ X.Modules ⟶ hI.divisorLineBundle.obj :=
    curry ((ρ_ I.sheaf).hom ≫ (I.sheafι : I.sheaf ⟶ 𝟙_ X.Modules)) ≫
      eqToHom hI.divisorLineBundle_obj_eq_ihom.symm
  hI.divisorLineBundle.obj.unitHomEquivTop φ

/-- Definitional unfolding of `IsEffectiveCartier.canonicalSection`. -/
theorem IsEffectiveCartier.canonicalSection_def (hI : I.IsEffectiveCartier) :
    hI.canonicalSection =
      hI.divisorLineBundle.obj.unitHomEquivTop
        ((curry ((ρ_ I.sheaf).hom ≫ (I.sheafι : I.sheaf ⟶ 𝟙_ X.Modules)) ≫
          eqToHom hI.divisorLineBundle_obj_eq_ihom.symm :
            𝟙_ X.Modules ⟶ hI.divisorLineBundle.obj)) := by
  rfl

/-- Under `unitHomEquivTop.symm`, `hI.canonicalSection` corresponds to the curried inclusion
`I.sheaf ⟶ 𝟙_ X.Modules`. -/
@[simp, grind =]
theorem IsEffectiveCartier.unitHomEquivTop_symm_canonicalSection (hI : I.IsEffectiveCartier) :
    (show 𝟙_ X.Modules ⟶ hI.divisorLineBundle.obj from
      hI.divisorLineBundle.obj.unitHomEquivTop.symm hI.canonicalSection) =
      (curry ((ρ_ I.sheaf).hom ≫ (I.sheafι : I.sheaf ⟶ 𝟙_ X.Modules)) ≫
        eqToHom hI.divisorLineBundle_obj_eq_ihom.symm :
          𝟙_ X.Modules ⟶ hI.divisorLineBundle.obj) := by
  rw [canonicalSection_def]
  exact Equiv.symm_apply_apply _ _

end DivisorLineBundle

end AlgebraicGeometry.Scheme.IdealSheafData

/-! ### 2. Dual evaluation, zero-locus ideal sheaf, and regular global sections -/

namespace TauCeti.AlgebraicGeometry.InvertibleSheaf

open _root_.AlgebraicGeometry

section DualEvaluationAndZeroLocus

variable {X : Scheme.{u}}

/-- Identification of `(InvertibleSheaf.dual L).obj` with `(ihom L.obj).obj (𝟙_ X.Modules)` in
`X.Modules`. -/
theorem dual_obj_eq_ihom (L : InvertibleSheaf X) :
    ((InvertibleSheaf.dual L).obj : X.Modules) = (ihom L.obj).obj (𝟙_ X.Modules) :=
  dual_obj L

private noncomputable def dualObjIsoIhom (L : InvertibleSheaf X) :
    (InvertibleSheaf.dual L).obj ≅ (ihom L.obj).obj (𝟙_ X.Modules) :=
  eqToIso (dual_obj_eq_ihom L)

private lemma mono_iff_forall_injective_val_app {M N : _root_.SheafOfModules X.ringCatSheaf}
    (φ : M ⟶ N) :
    Mono φ ↔ ∀ U : X.Opens, Function.Injective (φ.val.app (op U)) := by
  constructor
  · intro hφ U
    have hval : Mono φ.val := (_root_.SheafOfModules.forget X.ringCatSheaf).map_mono φ
    exact PresheafOfModules.injective_of_mono φ.val (op U)
  · intro hφ
    exact (_root_.SheafOfModules.forget X.ringCatSheaf).mono_of_mono_map
      (PresheafOfModules.mono_of_injective fun U ↦ hφ U.unop)

private lemma mono_iff_forall_injective_app {M N : X.Modules} (φ : M ⟶ N) :
    Mono φ ↔ ∀ U : X.Opens, Function.Injective (φ.app U) :=
  mono_iff_forall_injective_val_app φ

private noncomputable def restrictCoordIso (M : X.Modules) {V W : X.Opens}
    (t : _root_.SheafOfModules.free (R := X.ringCatSheaf.over V) PUnit ≅ M.over V) (i : W ⟶ V) :
    M.over W ≅ (𝟙_ X.Modules).over W :=
  let cV := Scheme.Modules.trivializationCoordinateIso M t
  { hom.val :=
      { app Z := cV.hom.val.app (op (Over.mk (Z.unop.hom ≫ i)))
        naturality {Z₁ Z₂} g := by
          have hw : g.unop.left ≫ Z₁.unop.hom ≫ i = Z₂.unop.hom ≫ i := by
            rw [← Category.assoc, Over.w g.unop]
          exact cV.hom.val.naturality
            (Over.homMk g.unop.left hw :
              Over.mk (Z₂.unop.hom ≫ i) ⟶ Over.mk (Z₁.unop.hom ≫ i)).op }
    inv.val :=
      { app Z := cV.inv.val.app (op (Over.mk (Z.unop.hom ≫ i)))
        naturality {Z₁ Z₂} g := by
          have hw : g.unop.left ≫ Z₁.unop.hom ≫ i = Z₂.unop.hom ≫ i := by
            rw [← Category.assoc, Over.w g.unop]
          exact cV.inv.val.naturality
            (Over.homMk g.unop.left hw :
              Over.mk (Z₂.unop.hom ≫ i) ⟶ Over.mk (Z₁.unop.hom ≫ i)).op }
    hom_inv_id := _root_.SheafOfModules.hom_ext <| PresheafOfModules.hom_ext fun Z ↦
      congr($(cV.hom_inv_id).val.app (op (Over.mk (Z.unop.hom ≫ i))))
    inv_hom_id := _root_.SheafOfModules.hom_ext <| PresheafOfModules.hom_ext fun Z ↦
      congr($(cV.inv_hom_id).val.app (op (Over.mk (Z.unop.hom ≫ i)))) }

/-- The `𝒪_X`-module morphism `L^∨ ⟶ 𝒪_X` given by evaluating local linear functionals on an
invertible sheaf `L` at a global section `s ∈ Γ(L.obj, ⊤)`. -/
noncomputable def dualEvaluationHom (L : InvertibleSheaf X) (s : Γ(L.obj, ⊤)) :
    (InvertibleSheaf.dual L).obj ⟶ 𝟙_ X.Modules :=
  (dualObjIsoIhom L).hom ≫
    (Scheme.Modules.dualHomUnitEquiv L.obj).symm
      (show 𝟙_ X.Modules ⟶ L.obj from L.obj.unitHomEquivTop.symm s)

/-- Definitional unfolding of `InvertibleSheaf.dualEvaluationHom`. -/
theorem dualEvaluationHom_def (L : InvertibleSheaf X) (s : Γ(L.obj, ⊤)) :
    L.dualEvaluationHom s =
      eqToHom (dual_obj_eq_ihom L) ≫
        (Scheme.Modules.dualHomUnitEquiv L.obj).symm
          (show 𝟙_ X.Modules ⟶ L.obj from L.obj.unitHomEquivTop.symm s) := by
  rfl

/-- Evaluating functionals at the zero global section yields the zero morphism `L^∨ ⟶ 𝒪_X`. -/
@[simp, grind =]
theorem dualEvaluationHom_zero (L : InvertibleSheaf X) :
    L.dualEvaluationHom 0 = 0 := by
  rw [dualEvaluationHom_def]
  have hz1 : (show 𝟙_ X.Modules ⟶ L.obj from L.obj.unitHomEquivTop.symm 0) = 0 :=
    L.obj.unitHomEquivTop.injective
      ((Equiv.apply_symm_apply _ _).trans L.obj.unitHomEquivTop_zero.symm)
  have hz2 : (Scheme.Modules.dualHomUnitEquiv L.obj).symm 0 = 0 :=
    (Scheme.Modules.dualHomUnitEquiv L.obj).injective
      ((Equiv.apply_symm_apply _ _).trans (Scheme.Modules.dualHomUnitEquiv_zero L.obj).symm)
  rw [hz1, hz2, Limits.comp_zero]

/-- `dualEvaluationHom` is injective: distinct global sections of `L` induce distinct evaluation
morphisms `L^∨ ⟶ 𝒪_X`. -/
theorem dualEvaluationHom_injective (L : InvertibleSheaf X) :
    Function.Injective L.dualEvaluationHom := by
  intro s₁ s₂ h
  have h' : (Scheme.Modules.dualHomUnitEquiv L.obj).symm
        (show 𝟙_ X.Modules ⟶ L.obj from L.obj.unitHomEquivTop.symm s₁) =
      (Scheme.Modules.dualHomUnitEquiv L.obj).symm
        (show 𝟙_ X.Modules ⟶ L.obj from L.obj.unitHomEquivTop.symm s₂) :=
    (cancel_epi (dualObjIsoIhom L).hom).mp h
  exact L.obj.unitHomEquivTop.symm.injective
    ((Scheme.Modules.dualHomUnitEquiv L.obj).symm.injective h')

/-- Naturality of `dualEvaluationHom` along any `𝒪_X`-module morphism `b : L.obj ⟶ K.obj`. -/
theorem dualEvaluationHom_hom_app {L K : InvertibleSheaf X} (b : L.obj ⟶ K.obj)
    (s : Γ(L.obj, ⊤)) :
    K.dualEvaluationHom (b.app ⊤ s) =
      eqToHom (dual_obj_eq_ihom K) ≫ (pre b).app (𝟙_ X.Modules) ≫
        eqToHom (dual_obj_eq_ihom L).symm ≫ L.dualEvaluationHom s := by
  have hb : (show 𝟙_ X.Modules ⟶ K.obj from K.obj.unitHomEquivTop.symm (b.app ⊤ s)) =
      (show 𝟙_ X.Modules ⟶ L.obj from L.obj.unitHomEquivTop.symm s) ≫ b := by
    apply K.obj.unitHomEquivTop.injective
    refine (Equiv.apply_symm_apply _ _).trans ?_
    exact (congrArg (b.app ⊤) (Equiv.apply_symm_apply L.obj.unitHomEquivTop s)).symm.trans
      (L.obj.unitHomEquivTop_comp (L.obj.unitHomEquivTop.symm s) b).symm
  rw [dualEvaluationHom_def, dualEvaluationHom_def, hb,
    Scheme.Modules.dualHomUnitEquiv_symm_comp, eqToHom_trans_assoc, eqToHom_refl,
    Category.id_comp]

/-- Scaling a global section `s` by `r ∈ Γ(X, ⊤)` precomposes `L.dualEvaluationHom s` with scalar
multiplication by `r` on `L^∨`. -/
theorem dualEvaluationHom_smul (L : InvertibleSheaf X) (r : Γ(X, ⊤)) (s : Γ(L.obj, ⊤)) :
    L.dualEvaluationHom (r • s) =
      (InvertibleSheaf.dual L).obj.globalSectionsSmul r ≫ L.dualEvaluationHom s := by
  have hsmul : (L.obj.globalSectionsSmul r).app ⊤ s = r • s := by
    rw [Scheme.Modules.globalSectionsSmul_app, Scheme.Modules.smul_apply,
      Subsingleton.elim (⊤ : X.Opens).leTop (𝟙 ⊤), op_id, X.presheaf.map_id,
      ConcreteCategory.id_apply]
  rw [← hsmul, dualEvaluationHom_hom_app (L.obj.globalSectionsSmul r) s,
    Scheme.Modules.pre_globalSectionsSmul, Scheme.Modules.ihom_map_globalSectionsSmul]
  let eqIso := dualObjIsoIhom L
  have hnat := Scheme.Modules.globalSectionsSmul_naturality eqIso.hom r
  have heq : eqIso.hom ≫
      Scheme.Modules.globalSectionsSmul ((ihom L.obj).obj (𝟙_ X.Modules)) r ≫ eqIso.inv =
      (InvertibleSheaf.dual L).obj.globalSectionsSmul r := by
    rw [← reassoc_of% hnat, Iso.hom_inv_id, Category.comp_id]
  change eqIso.hom ≫
      Scheme.Modules.globalSectionsSmul ((ihom L.obj).obj (𝟙_ X.Modules)) r ≫
        eqIso.inv ≫ L.dualEvaluationHom s = _
  rw [← Category.assoc (Scheme.Modules.globalSectionsSmul _ r), ← Category.assoc eqIso.hom, heq]

private lemma exists_bijective_dualEvaluationHom_app (L : InvertibleSheaf X) {V W : X.Opens}
    (t : _root_.SheafOfModules.free (R := X.ringCatSheaf.over V) PUnit ≅ L.obj.over V)
    (i : W ⟶ V) :
    ∃ Φ : Γ((InvertibleSheaf.dual L).obj, W) → Γ(X, W),
      Function.Bijective Φ ∧
      ∀ (s : Γ(L.obj, ⊤)) (α : Γ((InvertibleSheaf.dual L).obj, W)),
        (L.dualEvaluationHom s).app W α =
          Scheme.Modules.trivializationCoordinate L.obj t i (L.obj.presheaf.map W.leTop.op s) *
            Φ α := by
  let U0 : X.Modules := 𝟙_ X.Modules
  let U0Inv : InvertibleSheaf X := ⟨U0, SheafOfModules.isInvertible_tensorUnit X⟩
  have : U0.IsLocallyFree := inferInstance
  have : U0.IsFiniteType := inferInstance
  let e0 : (ihom U0).obj U0 ⟶ U0 := (Scheme.Modules.dualHomUnitEquiv U0).symm (𝟙 U0)
  have he0_iso : IsIso e0 := by
    change IsIso ((Scheme.Modules.dualHomUnitEquiv U0).symm (𝟙 U0))
    rw [Scheme.Modules.dualHomUnitEquiv_symm_apply, id_whiskerRight, Category.id_comp]
    let _ : TauCeti.SheafOfModules.IsInvertible (R := X.ringCatSheaf) U0 := U0Inv.property
    let M0 : _root_.SheafOfModules X.ringCatSheaf := U0
    have : IsIso ((ihom.ev M0).app (_root_.SheafOfModules.unit X.ringCatSheaf)) :=
      _root_.SheafOfModules.isIso_evaluation_dual_of_isInvertible (R := X.sheaf) M0
    have : IsIso ((ihom.ev U0).app U0) := this
    exact IsIso.comp_isIso
  let cW : L.obj.over W ≅ U0.over W := restrictCoordIso L.obj t i
  let eqIso := dualObjIsoIhom L
  let eL := _root_.SheafOfModules.ihomObjEquiv (R := X.sheaf) L.obj U0 W
  let e1 := _root_.SheafOfModules.ihomObjEquiv (R := X.sheaf) U0 U0 W
  let Φ : Γ((InvertibleSheaf.dual L).obj, W) → Γ(X, W) :=
    fun α ↦ e0.app W (e1.symm (cW.inv ≫ eL (eqIso.hom.app W α)))
  have hΦ_bij : Function.Bijective Φ := by
    have h1 : Function.Bijective (e0.app W) := ConcreteCategory.bijective_of_isIso (e0.app W)
    have h2 : Function.Bijective (fun ψ : L.obj.over W ⟶ U0.over W ↦ cW.inv ≫ ψ) :=
      ⟨fun ψ₁ ψ₂ h ↦ by simpa using congrArg (cW.hom ≫ ·) h,
        fun θ ↦ ⟨cW.hom ≫ θ, Iso.inv_hom_id_assoc cW θ⟩⟩
    have h3 : Function.Bijective (eqIso.hom.app W) :=
      ConcreteCategory.bijective_of_isIso (eqIso.hom.app W)
    exact h1.comp (e1.symm.bijective.comp (h2.comp (eL.bijective.comp h3)))
  refine ⟨Φ, hΦ_bij, fun s α ↦ ?_⟩
  let gs : U0 ⟶ L.obj := L.obj.unitHomEquivTop.symm s
  have hfac : L.dualEvaluationHom s = eqIso.hom ≫ (pre gs).app U0 ≫ e0 := by
    rw [dualEvaluationHom_def]
    change eqIso.hom ≫ (Scheme.Modules.dualHomUnitEquiv L.obj).symm gs = _
    have hgs : 𝟙 U0 ≫ gs = gs := Category.id_comp gs
    rw [← hgs, Scheme.Modules.dualHomUnitEquiv_symm_comp, Category.id_comp]
  have happ : (L.dualEvaluationHom s).app W α =
      e0.app W (((pre gs).app U0).app W (eqIso.hom.app W α)) := by
    rw [hfac, Scheme.Modules.Hom.comp_app, Scheme.Modules.Hom.comp_app]
    rfl
  rw [happ]
  let aW : Γ(X, W) := Scheme.Modules.trivializationCoordinate L.obj t i
    (L.obj.presheaf.map W.leTop.op s)
  let y0 : Γ((ihom U0).obj U0, W) := e1.symm (cW.inv ≫ eL (eqIso.hom.app W α))
  have hkey : ((pre gs).app U0).app W (eqIso.hom.app W α) = aW • y0 := by
    apply e1.injective
    have hLHS := _root_.SheafOfModules.ihomObjEquiv_pre_app_app (R := X.sheaf) L.obj U0 gs W
      (eqIso.hom.app W α)
    refine hLHS.trans ?_
    refine _root_.SheafOfModules.hom_ext <| PresheafOfModules.hom_ext fun ⟨Z⟩ ↦ ?_
    obtain ⟨Z, ⟨⟨⟩⟩, j⟩ := Z
    let Z' : X.Opens := Z
    let j' : Z' ⟶ W := j
    refine ModuleCat.hom_ext <| LinearMap.ext fun r ↦ ?_
    have hRHS := _root_.SheafOfModules.ihomObjEquiv_smul_app (R := X.sheaf) U0 U0 W aW y0 j' r
    rw [Equiv.apply_symm_apply] at hRHS
    refine Eq.trans ?_ hRHS.symm
    let ψ := eL (eqIso.hom.app W α)
    let rRing : X.ringCatSheaf.obj.obj (op Z') := X.presheaf.map j'.op aW
    let rOpen : Γ(X, Z') := X.presheaf.map j'.op aW
    let rZ : Γ(X, Z') := r
    have hlin :=
      (ψ.val.app (op (Over.mk j'))).hom.map_smul rRing (cW.inv.val.app (op (Over.mk j')) r)
    refine Eq.trans ?_ hlin
    have hinj_cW : Function.Injective (cW.hom.val.app (op (Over.mk j'))) := fun m₁ m₂ hm ↦ by
      have hm' := congrArg (cW.inv.val.app (op (Over.mk j'))) hm
      exact (congr($(cW.hom_inv_id).val.app (op (Over.mk j')) m₁)).symm.trans
        (hm'.trans (congr($(cW.hom_inv_id).val.app (op (Over.mk j')) m₂)))
    let rOver : (X.ringCatSheaf.over W).obj.obj (op (Over.mk j')) := X.presheaf.map j'.op aW
    have hRHS_cW : cW.hom.val.app (op (Over.mk j'))
        (rOver • cW.inv.val.app (op (Over.mk j')) r) = (rOpen * rZ : Γ(X, Z')) := by
      refine ((cW.hom.val.app (op (Over.mk j'))).hom.map_smul rOver _).trans ?_
      have hinv_hom : cW.hom.val.app (op (Over.mk j')) (cW.inv.val.app (op (Over.mk j')) r) = r :=
        congr($(cW.inv_hom_id).val.app (op (Over.mk j')) r)
      rw [hinv_hom]
      exact Scheme.Modules.unit_smul_eq_mul X Z' rOpen r
    have hLHS_cW : cW.hom.val.app (op (Over.mk j')) ((gs.over W).val.app (op (Over.mk j')) r) =
        (rOpen * rZ : Γ(X, Z')) := by
      have hgsZ : ((gs.over W).val.app (op (Over.mk j')) r : Γ(L.obj, Z')) =
          rZ • L.obj.presheaf.map Z'.leTop.op s :=
        L.obj.unitHomEquivTop_symm_val_app s Z' r
      have hcoord_def : (cW.hom.val.app (op (Over.mk j'))
          ((gs.over W).val.app (op (Over.mk j')) r) : Γ(X, Z')) =
          Scheme.Modules.trivializationCoordinate L.obj t (j' ≫ i)
            ((gs.over W).val.app (op (Over.mk j')) r : Γ(L.obj, Z')) :=
        (Scheme.Modules.trivializationCoordinate_apply L.obj t (j' ≫ i) _).symm
      refine hcoord_def.trans ?_
      rw [hgsZ, LinearEquiv.map_smul, smul_eq_mul]
      have haZ : Scheme.Modules.trivializationCoordinate L.obj t (j' ≫ i)
          (L.obj.presheaf.map Z'.leTop.op s) = rOpen := by
        have hres : L.obj.presheaf.map Z'.leTop.op s =
            L.obj.presheaf.map j'.op (L.obj.presheaf.map W.leTop.op s) := by
          rw [← ConcreteCategory.comp_apply, ← L.obj.presheaf.map_comp]
          rfl
        rw [hres, Scheme.Modules.trivializationCoordinate_map]
      rw [haZ, mul_comm]
    exact congrArg (ψ.val.app (op (Over.mk j'))) (hinj_cW (hLHS_cW.trans hRHS_cW.symm))
  rw [hkey, Scheme.Modules.Hom.app_smul]
  exact Scheme.Modules.unit_smul_eq_mul X W aW _

/-- The **zero-locus ideal sheaf** of a global section `s ∈ Γ(L.obj, ⊤)` of an invertible sheaf `L`,
defined as the image ideal sheaf of `L.dualEvaluationHom s : L^∨ ⟶ 𝒪_X`. -/
noncomputable def zeroLocusIdealSheaf (L : InvertibleSheaf X) (s : Γ(L.obj, ⊤)) :
    X.IdealSheafData :=
  (L.dualEvaluationHom s).imageIdealSheaf

/-- Definitional unfolding of `InvertibleSheaf.zeroLocusIdealSheaf` as the image ideal sheaf of
`L.dualEvaluationHom s`. -/
theorem zeroLocusIdealSheaf_def (L : InvertibleSheaf X) (s : Γ(L.obj, ⊤)) :
    L.zeroLocusIdealSheaf s = (L.dualEvaluationHom s).imageIdealSheaf := by
  rfl

/-- The zero global section cuts out the bottom ideal sheaf `⊥` (the whole scheme `X`). -/
@[simp, grind =]
theorem zeroLocusIdealSheaf_zero (L : InvertibleSheaf X) :
    L.zeroLocusIdealSheaf 0 = ⊥ := by
  ext U r
  simp only [zeroLocusIdealSheaf_def, dualEvaluationHom_zero,
    Scheme.Modules.Hom.imageIdealSheaf_ideal, Scheme.Modules.Hom.mem_imageIdeal,
    Scheme.IdealSheafData.ideal_bot, Pi.bot_apply, Ideal.mem_bot]
  change (∃ t, (0 : (InvertibleSheaf.dual L).obj ⟶ 𝟙_ X.Modules).app U.val t = r) ↔ r = 0
  rw [Scheme.Modules.Hom.zero_app]
  exact ⟨fun ⟨t, ht⟩ ↦ ht.symm, fun hr ↦ ⟨0, hr.symm⟩⟩

/-- On any open `W ≤ V` inside a rank-one trivialization `t` of `L.obj` over `V`, the image ideal of
`L.dualEvaluationHom s` is generated by the local coordinate of `s|_W`. -/
theorem imageIdeal_dualEvaluationHom_eq_span (L : InvertibleSheaf X) {V W : X.Opens}
    (t : _root_.SheafOfModules.free (R := X.ringCatSheaf.over V) PUnit ≅ L.obj.over V)
    (i : W ⟶ V) (s : Γ(L.obj, ⊤)) :
    (L.dualEvaluationHom s).imageIdeal W =
      Ideal.span
        {Scheme.Modules.trivializationCoordinate L.obj t i (L.obj.presheaf.map W.leTop.op s)} := by
  obtain ⟨Φ, hΦ, happ⟩ := exists_bijective_dualEvaluationHom_app L t i
  ext r
  rw [Scheme.Modules.Hom.mem_imageIdeal, Ideal.mem_span_singleton]
  exact ⟨fun ⟨α, hα⟩ ↦ ⟨Φ α, hα.symm.trans (happ s α)⟩,
    fun ⟨q, hq⟩ ↦ let ⟨α, hα⟩ := hΦ.2 q; ⟨α, (happ s α).trans (by rw [hα]; exact hq.symm)⟩⟩

/-- On any affine open `U` contained in a trivializing open `V` of `L.obj`, the ideal of
`L.zeroLocusIdealSheaf s` on `U` is generated by the local coordinate of `s|_U`. -/
theorem zeroLocusIdealSheaf_ideal_eq_span (L : InvertibleSheaf X) {V : X.Opens}
    (t : _root_.SheafOfModules.free (R := X.ringCatSheaf.over V) PUnit ≅ L.obj.over V)
    (U : X.affineOpens) (hUV : U.val ≤ V) (s : Γ(L.obj, ⊤)) :
    (L.zeroLocusIdealSheaf s).ideal U =
      Ideal.span
        {Scheme.Modules.trivializationCoordinate L.obj t (homOfLE hUV)
          (L.obj.presheaf.map U.val.leTop.op s)} := by
  rw [zeroLocusIdealSheaf_def, Scheme.Modules.Hom.imageIdealSheaf_ideal]
  exact imageIdeal_dualEvaluationHom_eq_span L t (homOfLE hUV) s

/-- Transporting a global section along an isomorphism `L.obj ≅ K.obj` preserves its zero-locus
ideal sheaf. -/
@[simp, grind =]
theorem zeroLocusIdealSheaf_iso_app {L K : InvertibleSheaf X} (e : L.obj ≅ K.obj)
    (s : Γ(L.obj, ⊤)) :
    K.zeroLocusIdealSheaf (e.hom.app ⊤ s) = L.zeroLocusIdealSheaf s := by
  have hpre : IsIso ((pre e.hom).app (𝟙_ X.Modules)) :=
    (NatTrans.isIso_iff_isIso_app (pre e.hom)).mp inferInstance (𝟙_ X.Modules)
  let αIso : (InvertibleSheaf.dual K).obj ≅ (InvertibleSheaf.dual L).obj :=
    dualObjIsoIhom K ≪≫ asIso ((pre e.hom).app (𝟙_ X.Modules)) ≪≫ (dualObjIsoIhom L).symm
  have hcomp : K.dualEvaluationHom (e.hom.app ⊤ s) = αIso.hom ≫ L.dualEvaluationHom s := by
    dsimp only [αIso, dualObjIsoIhom, Iso.trans_hom, Iso.symm_hom,
      CategoryTheory.eqToIso.hom, CategoryTheory.eqToIso.inv, asIso_hom]
    simp only [Category.assoc]
    exact dualEvaluationHom_hom_app e.hom s
  rw [zeroLocusIdealSheaf_def, zeroLocusIdealSheaf_def, hcomp]
  exact (L.dualEvaluationHom s).imageIdealSheaf_comp_iso αIso

/-- For every global section `s ∈ Γ(L.obj, ⊤)` of an invertible sheaf `L` on an arbitrary scheme
`X`, the complement of the support of `L.zeroLocusIdealSheaf s` is `L.obj.nonvanishingLocus s`. -/
@[simp, grind =]
theorem compl_support_zeroLocusIdealSheaf (L : InvertibleSheaf X) (s : Γ(L.obj, ⊤)) :
    (L.zeroLocusIdealSheaf s).support.compl = L.obj.nonvanishingLocus s := by
  ext x
  obtain ⟨V, t, hxV⟩ := Scheme.Modules.exists_mem_trivialization L.obj x
  obtain ⟨_, ⟨U, hU, rfl⟩, hxU, hUV⟩ :=
    X.isBasis_affineOpens.exists_subset_of_mem_open hxV V.isOpen
  let U' : X.affineOpens := ⟨U, hU⟩
  have hU'V : U'.val ≤ V := hUV
  let a : Γ(X, U') := Scheme.Modules.trivializationCoordinate L.obj t (homOfLE hU'V)
    (L.obj.presheaf.map U'.val.leTop.op s)
  have hsupp : x ∈ (L.zeroLocusIdealSheaf s).support.compl ↔ x ∈ X.basicOpen a := by
    change x ∉ (L.zeroLocusIdealSheaf s).support ↔ x ∈ X.basicOpen a
    rw [Scheme.IdealSheafData.mem_support_iff_of_mem (U := U') hxU,
      L.zeroLocusIdealSheaf_ideal_eq_span t U' hU'V s, X.zeroLocus_span]
    simp only [Scheme.mem_zeroLocus_iff, Set.mem_singleton_iff, forall_eq, Classical.not_not]
    exact Iff.rfl
  have hnonvan : x ∈ L.obj.nonvanishingLocus s ↔ x ∈ X.basicOpen a := by
    have hmap := Scheme.Modules.nonvanishingLocus_map (M := L.obj) U.leTop s
    have hbasic := Scheme.Modules.nonvanishingLocus_eq_basicOpen t (homOfLE hUV)
      (L.obj.presheaf.map U.leTop.op s)
    have heq : U ⊓ L.obj.nonvanishingLocus s = X.basicOpen a := hmap.symm.trans hbasic
    have hmem := SetLike.ext_iff.mp heq x
    exact ⟨fun hx ↦ hmem.mp ⟨hxU, hx⟩, fun ha ↦ (hmem.mpr ha).2⟩
  exact hsupp.trans hnonvan.symm

/-- For every global section `s ∈ Γ(L.obj, ⊤)`, the support of `L.zeroLocusIdealSheaf s` is the
closed complement of `L.obj.nonvanishingLocus s`. -/
theorem support_zeroLocusIdealSheaf (L : InvertibleSheaf X) (s : Γ(L.obj, ⊤)) :
    (L.zeroLocusIdealSheaf s).support = (L.obj.nonvanishingLocus s).compl := by
  rw [← compl_support_zeroLocusIdealSheaf, Closeds.compl_compl]

/-- A global section `s ∈ Γ(L.obj, ⊤)` cuts out the unit ideal sheaf `⊤` if and only if `s` is
nowhere vanishing on `X`. -/
@[simp, grind =]
theorem zeroLocusIdealSheaf_eq_top_iff (L : InvertibleSheaf X) (s : Γ(L.obj, ⊤)) :
    L.zeroLocusIdealSheaf s = ⊤ ↔ L.obj.IsNowhereVanishing s := by
  rw [← Scheme.IdealSheafData.support_eq_bot_iff, Scheme.Modules.isNowhereVanishing_iff,
    ← compl_support_zeroLocusIdealSheaf]
  refine ⟨fun h ↦ SetLike.ext fun x ↦ ?_, fun h ↦ SetLike.ext fun x ↦ ?_⟩
  · rw [h]; exact ⟨fun _ ↦ Opens.mem_top x, fun _ hx ↦ hx⟩
  · refine ⟨fun hx ↦ ?_, False.elim⟩
    have hmem : x ∈ (L.zeroLocusIdealSheaf s).support.compl :=
      (SetLike.ext_iff.mp h x).mpr (Opens.mem_top x)
    exact hmem hx

/-! ### Characterizations of regular global sections -/

/-- A global section `s ∈ Γ(L.obj, ⊤)` of an invertible sheaf `L` on a scheme `X` is **regular** if
its dual evaluation morphism `L.dualEvaluationHom s : L^∨ ⟶ 𝒪_X` is a monomorphism. -/
def IsRegularSection (L : InvertibleSheaf X) (s : Γ(L.obj, ⊤)) : Prop :=
  Mono (L.dualEvaluationHom s)

/-- Propositional unfolding of `InvertibleSheaf.IsRegularSection`. -/
theorem isRegularSection_def (L : InvertibleSheaf X) (s : Γ(L.obj, ⊤)) :
    L.IsRegularSection s = Mono (L.dualEvaluationHom s) := by
  rfl

/-- A global section `s` of `L` is regular if and only if `L.dualEvaluationHom s` is a
monomorphism. -/
theorem isRegularSection_iff {L : InvertibleSheaf X} {s : Γ(L.obj, ⊤)} :
    L.IsRegularSection s ↔ Mono (L.dualEvaluationHom s) :=
  Iff.rfl

/-- Regularity of global sections is preserved and reflected under isomorphisms `L.obj ≅ K.obj`. -/
@[simp, grind =]
theorem isRegularSection_iso_app_iff {L K : InvertibleSheaf X} (e : L.obj ≅ K.obj)
    (s : Γ(L.obj, ⊤)) :
    K.IsRegularSection (e.hom.app ⊤ s) ↔ L.IsRegularSection s := by
  have hpre : IsIso ((pre e.hom).app (𝟙_ X.Modules)) :=
    (NatTrans.isIso_iff_isIso_app (pre e.hom)).mp inferInstance (𝟙_ X.Modules)
  let αIso : (InvertibleSheaf.dual K).obj ≅ (InvertibleSheaf.dual L).obj :=
    dualObjIsoIhom K ≪≫ asIso ((pre e.hom).app (𝟙_ X.Modules)) ≪≫ (dualObjIsoIhom L).symm
  have hcomp : K.dualEvaluationHom (e.hom.app ⊤ s) = αIso.hom ≫ L.dualEvaluationHom s := by
    dsimp only [αIso, dualObjIsoIhom, Iso.trans_hom, Iso.symm_hom,
      CategoryTheory.eqToIso.hom, CategoryTheory.eqToIso.inv, asIso_hom]
    simp only [Category.assoc]
    exact dualEvaluationHom_hom_app e.hom s
  rw [isRegularSection_iff, isRegularSection_iff, hcomp]
  exact ⟨fun h ↦ by
      have h' : Mono (αIso.inv ≫ αIso.hom ≫ L.dualEvaluationHom s) := mono_comp _ _
      rwa [Iso.inv_hom_id_assoc] at h',
    fun h ↦ mono_comp _ _⟩

/-- On any open `W ≤ V` inside a rank-one trivialization `t` of `L.obj` over `V`, a regular global
section `s` has `IsSMulRegular` local coordinate in `Γ(X, W)`. -/
theorem IsRegularSection.isSMulRegular_trivializationCoordinate {L : InvertibleSheaf X}
    {s : Γ(L.obj, ⊤)} (hs : L.IsRegularSection s) {V W : X.Opens}
    (t : _root_.SheafOfModules.free (R := X.ringCatSheaf.over V) PUnit ≅ L.obj.over V)
    (i : W ⟶ V) :
    IsSMulRegular Γ(X, W)
      (Scheme.Modules.trivializationCoordinate L.obj t i (L.obj.presheaf.map W.leTop.op s)) := by
  obtain ⟨Φ, hΦ, happ⟩ := exists_bijective_dualEvaluationHom_app L t i
  have hinj := (mono_iff_forall_injective_app (L.dualEvaluationHom s)).mp hs W
  intro r₁ r₂ h
  obtain ⟨α₁, rfl⟩ := hΦ.2 r₁
  obtain ⟨α₂, rfl⟩ := hΦ.2 r₂
  refine congrArg Φ (hinj ?_)
  rw [happ s α₁, happ s α₂]
  exact h

private lemma isRegularSection_of_exists_affineOpens_isSMulRegular {L : InvertibleSheaf X}
    {s : Γ(L.obj, ⊤)}
    (h : ∀ x : X, ∃ (V : X.Opens)
      (t : _root_.SheafOfModules.free (R := X.ringCatSheaf.over V) PUnit ≅ L.obj.over V)
      (U : X.affineOpens) (hUV : U.val ≤ V), x ∈ U.val ∧
      IsSMulRegular Γ(X, U) (Scheme.Modules.trivializationCoordinate L.obj t (homOfLE hUV)
        (L.obj.presheaf.map U.val.leTop.op s))) :
    L.IsRegularSection s := by
  rw [isRegularSection_iff, mono_iff_forall_injective_app]
  intro W α₁ α₂ hα
  apply TopCat.Presheaf.section_ext
    (⟨(InvertibleSheaf.dual L).obj.presheaf, (InvertibleSheaf.dual L).obj.isSheaf⟩ :
      TopCat.Sheaf AddCommGrpCat X) W α₁ α₂
  intro x hxW
  obtain ⟨V, t, U, hUV, hxU, haU⟩ := h x
  obtain ⟨_, ⟨Z, hZ, rfl⟩, hxZ, hZWU⟩ :=
    X.isBasis_affineOpens.exists_subset_of_mem_open (⟨hxW, hxU⟩ : x ∈ W ⊓ U.val) (W ⊓ U.val).isOpen
  have hZW : Z ≤ W := hZWU.trans inf_le_left
  have hZU : Z ≤ U.val := hZWU.trans inf_le_right
  have hZV : Z ≤ V := hZU.trans hUV
  have haZ : IsSMulRegular Γ(X, Z)
      (Scheme.Modules.trivializationCoordinate L.obj t (homOfLE hZV)
        (L.obj.presheaf.map Z.leTop.op s)) := by
    have hcoord : Scheme.Modules.trivializationCoordinate L.obj t (homOfLE hZV)
        (L.obj.presheaf.map Z.leTop.op s) =
        X.presheaf.map (homOfLE hZU).op
          (Scheme.Modules.trivializationCoordinate L.obj t (homOfLE hUV)
            (L.obj.presheaf.map U.val.leTop.op s)) := by
      have hres : L.obj.presheaf.map Z.leTop.op s =
          L.obj.presheaf.map (homOfLE hZU).op (L.obj.presheaf.map U.val.leTop.op s) := by
        rw [← ConcreteCategory.comp_apply, ← L.obj.presheaf.map_comp]
        rfl
      rw [hres, ← Scheme.Modules.trivializationCoordinate_map]
      rfl
    rw [hcoord]
    exact U.property.isSMulRegular_map hZU haU
  obtain ⟨Φ, hΦ, happ⟩ := exists_bijective_dualEvaluationHom_app L t (homOfLE hZV)
  have hnat (α : Γ((InvertibleSheaf.dual L).obj, W)) :
      (L.dualEvaluationHom s).app Z
        ((InvertibleSheaf.dual L).obj.presheaf.map (homOfLE hZW).op α) =
        X.presheaf.map (homOfLE hZW).op ((L.dualEvaluationHom s).app W α) :=
    (L.dualEvaluationHom s).mapPresheaf.naturality_apply (homOfLE hZW).op α
  have heqZ : (L.dualEvaluationHom s).app Z
      ((InvertibleSheaf.dual L).obj.presheaf.map (homOfLE hZW).op α₁) =
      (L.dualEvaluationHom s).app Z
        ((InvertibleSheaf.dual L).obj.presheaf.map (homOfLE hZW).op α₂) :=
    (hnat α₁).trans ((congrArg (X.presheaf.map (homOfLE hZW).op) hα).trans (hnat α₂).symm)
  rw [happ, happ] at heqZ
  have hαZ := hΦ.1 (haZ heqZ)
  rw [← TopCat.Presheaf.germ_res_apply (InvertibleSheaf.dual L).obj.presheaf
    (homOfLE hZW) x hxZ α₁,
    ← TopCat.Presheaf.germ_res_apply (InvertibleSheaf.dual L).obj.presheaf
      (homOfLE hZW) x hxZ α₂, hαZ]

/-- A global section `s ∈ Γ(L.obj, ⊤)` is regular if and only if for every open `U : X.Opens`,
scalar multiplication `r ↦ r • s|_U` from `Γ(X, U)` to `Γ(L.obj, U)` is injective. -/
theorem isRegularSection_iff_forall_injective_smul (L : InvertibleSheaf X) (s : Γ(L.obj, ⊤)) :
    L.IsRegularSection s ↔
      ∀ U : X.Opens, Function.Injective fun r : Γ(X, U) ↦ r • L.obj.presheaf.map U.leTop.op s := by
  constructor
  · intro hs W r₁ r₂ hr
    dsimp only at hr
    apply X.IsSheaf.section_ext
    intro x hxW
    obtain ⟨V, t, hxV⟩ := Scheme.Modules.exists_mem_trivialization L.obj x
    let j : W ⊓ V ⟶ W := homOfLE inf_le_left
    let i : W ⊓ V ⟶ V := homOfLE inf_le_right
    have hrWV : X.presheaf.map j.op r₁ • L.obj.presheaf.map (W ⊓ V).leTop.op s =
        X.presheaf.map j.op r₂ • L.obj.presheaf.map (W ⊓ V).leTop.op s := by
      have hres : L.obj.presheaf.map (W ⊓ V).leTop.op s =
          L.obj.presheaf.map j.op (L.obj.presheaf.map W.leTop.op s) := by
        rw [← ConcreteCategory.comp_apply, ← L.obj.presheaf.map_comp]
        rfl
      rw [hres, ← L.obj.map_smul, ← L.obj.map_smul, hr]
    have hc := congrArg (Scheme.Modules.trivializationCoordinate L.obj t i) hrWV
    rw [LinearEquiv.map_smul, LinearEquiv.map_smul, smul_eq_mul, smul_eq_mul,
      mul_comm (X.presheaf.map j.op r₁), mul_comm (X.presheaf.map j.op r₂)] at hc
    exact ⟨W ⊓ V, inf_le_left, ⟨hxW, hxV⟩,
      hs.isSMulRegular_trivializationCoordinate t i hc⟩
  · intro hinj
    refine isRegularSection_of_exists_affineOpens_isSMulRegular fun x ↦ ?_
    obtain ⟨V, t, hxV⟩ := Scheme.Modules.exists_mem_trivialization L.obj x
    obtain ⟨_, ⟨U, hU, rfl⟩, hxU, hUV⟩ :=
      X.isBasis_affineOpens.exists_subset_of_mem_open hxV V.isOpen
    refine ⟨V, t, ⟨U, hU⟩, hUV, hxU, fun r₁ r₂ hr ↦ hinj U ?_⟩
    apply (Scheme.Modules.trivializationCoordinate L.obj t (homOfLE hUV)).injective
    rw [LinearEquiv.map_smul, LinearEquiv.map_smul, smul_eq_mul, smul_eq_mul, mul_comm r₁,
      mul_comm r₂]
    exact hr

/-- A global section `s ∈ Γ(L.obj, ⊤)` is regular if and only if the associated morphism
`𝒪_X ⟶ L.obj` (`L.obj.unitHomEquivTop.symm s`) is a monomorphism. -/
theorem isRegularSection_iff_mono_unitHomEquivTop_symm (L : InvertibleSheaf X)
    (s : Γ(L.obj, ⊤)) :
    L.IsRegularSection s ↔ Mono (L.obj.unitHomEquivTop.symm s) := by
  rw [isRegularSection_iff_forall_injective_smul,
    mono_iff_forall_injective_val_app (L.obj.unitHomEquivTop.symm s)]
  refine forall_congr' fun U ↦ ?_
  have happ : (((L.obj.unitHomEquivTop.symm s).val.app (op U)) :
      X.ringCatSheaf.obj.obj (op U) → Γ(L.obj, U)) =
      fun r ↦ (r : Γ(X, U)) • L.obj.presheaf.map U.leTop.op s :=
    funext (L.obj.unitHomEquivTop_symm_val_app s U)
  rw [happ]
  exact Iff.rfl

/-- A global section `s ∈ Γ(L.obj, ⊤)` is regular if and only if its local coordinate is
`IsSMulRegular` on every affine open inside every rank-one trivialization of `L.obj`. -/
theorem isRegularSection_iff_forall_isSMulRegular_coord (L : InvertibleSheaf X)
    (s : Γ(L.obj, ⊤)) :
    L.IsRegularSection s ↔
      ∀ (V : X.Opens)
        (t : _root_.SheafOfModules.free (R := X.ringCatSheaf.over V) PUnit ≅ L.obj.over V)
        (U : X.affineOpens) (hUV : U.val ≤ V),
        IsSMulRegular Γ(X, U) (Scheme.Modules.trivializationCoordinate L.obj t (homOfLE hUV)
          (L.obj.presheaf.map U.val.leTop.op s)) := by
  refine ⟨fun hs V t U hUV ↦ hs.isSMulRegular_trivializationCoordinate t (homOfLE hUV),
    fun h ↦ isRegularSection_of_exists_affineOpens_isSMulRegular fun x ↦ ?_⟩
  obtain ⟨V, t, hxV⟩ := Scheme.Modules.exists_mem_trivialization L.obj x
  obtain ⟨_, ⟨U, hU, rfl⟩, hxU, hUV⟩ :=
    X.isBasis_affineOpens.exists_subset_of_mem_open hxV V.isOpen
  exact ⟨V, t, ⟨U, hU⟩, hUV, hxU, h V t ⟨U, hU⟩ hUV⟩

/-- Local chart characterization of `IsRegularSection`: `s` is regular if and only if every point
of `X` lies in an affine open trivializing chart on which the coordinate of `s` is regular. -/
theorem isRegularSection_iff_affineOpens_isSMulRegular (L : InvertibleSheaf X)
    (s : Γ(L.obj, ⊤)) :
    L.IsRegularSection s ↔
      ∀ x : X, ∃ (V : X.Opens)
        (t : _root_.SheafOfModules.free (R := X.ringCatSheaf.over V) PUnit ≅ L.obj.over V)
        (U : X.affineOpens) (hUV : U.val ≤ V), x ∈ U.val ∧
        IsSMulRegular Γ(X, U) (Scheme.Modules.trivializationCoordinate L.obj t (homOfLE hUV)
          (L.obj.presheaf.map U.val.leTop.op s)) := by
  refine ⟨fun hs x ↦ ?_, isRegularSection_of_exists_affineOpens_isSMulRegular⟩
  obtain ⟨V, t, hxV⟩ := Scheme.Modules.exists_mem_trivialization L.obj x
  obtain ⟨_, ⟨U, hU, rfl⟩, hxU, hUV⟩ :=
    X.isBasis_affineOpens.exists_subset_of_mem_open hxV V.isOpen
  exact ⟨V, t, ⟨U, hU⟩, hUV, hxU, hs.isSMulRegular_trivializationCoordinate t (homOfLE hUV)⟩

/-- Every nowhere-vanishing global section of an invertible sheaf is a regular global section. -/
theorem isRegularSection_of_isNowhereVanishing {L : InvertibleSheaf X} {s : Γ(L.obj, ⊤)}
    (hs : L.obj.IsNowhereVanishing s) : L.IsRegularSection s := by
  rw [isRegularSection_iff_mono_unitHomEquivTop_symm]
  have hIso : IsIso (L.obj.unitHomEquivTop.symm s) :=
    (Scheme.Modules.isIso_unitHomEquivTop_symm_iff_isNowhereVanishing L.obj s).mpr hs
  exact @IsIso.mono_of_iso _ _ _ _ _ hIso

/-- On any nonempty scheme `X`, the zero global section of an invertible sheaf is not regular. -/
theorem not_isRegularSection_zero [Nonempty X] (L : InvertibleSheaf X) :
    ¬ L.IsRegularSection 0 := by
  intro hs
  obtain ⟨x⟩ := ‹Nonempty X›
  obtain ⟨V, t, U, hUV, hxU, haU⟩ := (isRegularSection_iff_affineOpens_isSMulRegular L 0).mp hs x
  have : Nonempty U.val := ⟨⟨x, hxU⟩⟩
  rw [map_zero, map_zero] at haU
  have h01 : (0 : Γ(X, U)) • (0 : Γ(X, U)) = (0 : Γ(X, U)) • (1 : Γ(X, U)) := by simp
  exact zero_ne_one (α := Γ(X, U)) (haU h01)

/-- **Integral specialization.** On an integral scheme `X`, a global section `s ∈ Γ(L.obj, ⊤)` of
an invertible sheaf `L` is regular if and only if `s ≠ 0`. -/
@[simp, grind =]
theorem isRegularSection_iff_ne_zero [IsIntegral X] {L : InvertibleSheaf X} {s : Γ(L.obj, ⊤)} :
    L.IsRegularSection s ↔ s ≠ 0 := by
  constructor
  · rintro hs rfl
    exact not_isRegularSection_zero L hs
  · intro hs
    rw [isRegularSection_iff]
    refine (InvertibleSheaf.dual L).mono_of_ne_zero_to_unit (L.dualEvaluationHom s) ?_
    intro hz
    exact hs (L.dualEvaluationHom_injective (hz.trans L.dualEvaluationHom_zero.symm))

end DualEvaluationAndZeroLocus

end TauCeti.AlgebraicGeometry.InvertibleSheaf

/-! ### Reciprocity between `(divisorLineBundle, canonicalSection)` and `zeroLocusIdealSheaf` -/

namespace AlgebraicGeometry.Scheme.IdealSheafData

section CanonicalSectionReciprocity

variable {X : Scheme.{u}} {I : X.IdealSheafData}

private lemma doubleDualMap_comp_dualHomUnitEquiv_symm_curry
    (M : X.Modules)
    [((ihom M).obj (𝟙_ X.Modules)).IsLocallyFree]
    [((ihom M).obj (𝟙_ X.Modules)).IsFiniteType]
    (φ : M ⟶ 𝟙_ X.Modules) :
    TauCeti.doubleDualMap M ≫
      (Scheme.Modules.dualHomUnitEquiv ((ihom M).obj (𝟙_ X.Modules))).symm
        (curry ((ρ_ M).hom ≫ φ)) = φ := by
  let N : X.Modules := (ihom M).obj (𝟙_ X.Modules)
  let ψ : 𝟙_ X.Modules ⟶ N := curry ((ρ_ M).hom ≫ φ)
  rw [Scheme.Modules.dualHomUnitEquiv_symm_apply]
  change TauCeti.doubleDualMap M ≫ (λ_ _).inv ≫ ψ ▷ _ ≫ (ihom.ev N).app (𝟙_ X.Modules) = φ
  rw [leftUnitor_inv_naturality_assoc, ← tensorHom_def'_assoc]
  have hexch : (ψ ⊗ₘ TauCeti.doubleDualMap M) =
      (ψ ⊗ₘ 𝟙 M) ≫ (N ◁ TauCeti.doubleDualMap M) := by
    rw [← id_tensorHom, tensorHom_comp_tensorHom, Category.id_comp, Category.comp_id]
  rw [hexch, Category.assoc, TauCeti.whiskerLeft_doubleDualMap_comp_ev]
  rw [← Category.assoc (ψ ⊗ₘ 𝟙 M), BraidedCategory.braiding_naturality]
  have h1 : (𝟙 M ⊗ₘ ψ) ≫ (ihom.ev M).app (𝟙_ X.Modules) = (ρ_ M).hom ≫ φ := by
    rw [id_tensorHom]
    exact uncurry_curry ((ρ_ M).hom ≫ φ)
  rw [Category.assoc, h1]
  have hbr : (λ_ M).inv ≫ (β_ (𝟙_ X.Modules) M).hom = (ρ_ M).inv := by
    rw [CategoryTheory.braiding_tensorUnit_left, Iso.inv_hom_id_assoc]
  rw [← Category.assoc, hbr, Iso.inv_hom_id_assoc]

private lemma eqToHom_dual_pre_eqToHom {M N : X.Modules} (h : M = N) :
    (pre (eqToHom h.symm)).app (𝟙_ X.Modules) =
      eqToHom (congrArg (fun P : X.Modules ↦ (ihom P).obj (𝟙_ X.Modules)) h) := by
  subst h; simp

private noncomputable def bidualSheafIso (hI : I.IsEffectiveCartier) :
    I.sheaf ≅ (TauCeti.AlgebraicGeometry.InvertibleSheaf.dual hI.divisorLineBundle).obj := by
  have : I.sheaf.IsLocallyFree :=
    hI.toInvertibleSheaf_obj ▸
      inferInstanceAs hI.toInvertibleSheaf.obj.IsLocallyFree
  have : I.sheaf.IsFiniteType :=
    hI.toInvertibleSheaf_obj ▸
      TauCeti.AlgebraicGeometry.InvertibleSheaf.isFiniteType_obj hI.toInvertibleSheaf
  let _ : ExactPairing ((ihom I.sheaf).obj (𝟙_ X.Modules)) I.sheaf :=
    TauCeti.exactPairingOfIsIsoDualTensorIhom (Y := I.sheaf)
  have : IsIso (TauCeti.doubleDualMap I.sheaf) :=
    TauCeti.isIso_doubleDualMap_of_exactPairing ((ihom I.sheaf).obj (𝟙_ X.Modules))
  have heq : ((ihom ((ihom I.sheaf).obj (𝟙_ X.Modules))).obj (𝟙_ X.Modules) : X.Modules) =
      (TauCeti.AlgebraicGeometry.InvertibleSheaf.dual hI.divisorLineBundle).obj := by
    rw [TauCeti.AlgebraicGeometry.InvertibleSheaf.dual_obj, hI.divisorLineBundle_obj]
    rfl
  exact asIso (TauCeti.doubleDualMap I.sheaf) ≪≫ eqToIso heq

private lemma bidualSheafIso_hom_comp_dualEvaluationHom_canonicalSection
    (hI : I.IsEffectiveCartier) :
    (bidualSheafIso hI).hom ≫
        hI.divisorLineBundle.dualEvaluationHom hI.canonicalSection =
      (I.sheafι : I.sheaf ⟶ 𝟙_ X.Modules) := by
  let N : X.Modules := (ihom I.sheaf).obj (𝟙_ X.Modules)
  have hL : hI.divisorLineBundle.obj = N := hI.divisorLineBundle_obj
  have : N.IsLocallyFree :=
    hL ▸ inferInstanceAs hI.divisorLineBundle.obj.IsLocallyFree
  have : N.IsFiniteType :=
    hL ▸ TauCeti.AlgebraicGeometry.InvertibleSheaf.isFiniteType_obj hI.divisorLineBundle
  let ι : I.sheaf ⟶ 𝟙_ X.Modules := I.sheafι
  let ψ : 𝟙_ X.Modules ⟶ N := curry ((ρ_ I.sheaf).hom ≫ ι)
  have hdd : ((ihom N).obj (𝟙_ X.Modules) : X.Modules) =
      (TauCeti.AlgebraicGeometry.InvertibleSheaf.dual hI.divisorLineBundle).obj := by
    rw [TauCeti.AlgebraicGeometry.InvertibleSheaf.dual_obj, hI.divisorLineBundle_obj]; rfl
  have hcomp : hI.divisorLineBundle.dualEvaluationHom hI.canonicalSection =
      eqToHom hdd.symm ≫ (Scheme.Modules.dualHomUnitEquiv N).symm ψ := by
    rw [TauCeti.AlgebraicGeometry.InvertibleSheaf.dualEvaluationHom_def]
    have hsymm : (show 𝟙_ X.Modules ⟶ hI.divisorLineBundle.obj from
        hI.divisorLineBundle.obj.unitHomEquivTop.symm hI.canonicalSection) =
        ψ ≫ eqToHom hL.symm := hI.unitHomEquivTop_symm_canonicalSection
    rw [hsymm, Scheme.Modules.dualHomUnitEquiv_symm_comp, eqToHom_dual_pre_eqToHom hL,
      eqToHom_trans_assoc]
  rw [hcomp]
  dsimp only [bidualSheafIso, Iso.trans_hom, asIso_hom, eqToIso.hom]
  rw [Category.assoc, eqToHom_trans_assoc, eqToHom_refl, Category.id_comp]
  exact doubleDualMap_comp_dualHomUnitEquiv_symm_curry I.sheaf ι

/-- The canonical global section `s_D` of the divisor line bundle `𝒪_X(D)` is a regular global
section on every scheme `X`. -/
@[simp, grind .]
theorem IsEffectiveCartier.isRegularSection_canonicalSection (hI : I.IsEffectiveCartier) :
    hI.divisorLineBundle.IsRegularSection hI.canonicalSection := by
  rw [TauCeti.AlgebraicGeometry.InvertibleSheaf.isRegularSection_iff]
  have hfac := bidualSheafIso_hom_comp_dualEvaluationHom_canonicalSection hI
  have hmono : Mono ((bidualSheafIso hI).hom ≫
      hI.divisorLineBundle.dualEvaluationHom hI.canonicalSection) := hfac.symm ▸ inferInstance
  have h' : Mono ((bidualSheafIso hI).inv ≫ (bidualSheafIso hI).hom ≫
      hI.divisorLineBundle.dualEvaluationHom hI.canonicalSection) := mono_comp _ _
  rwa [Iso.inv_hom_id_assoc] at h'

/-- **Reciprocity for canonical sections.** The zero-locus ideal sheaf of `hI.canonicalSection` in
`hI.divisorLineBundle` recovers `I` itself. -/
@[simp, grind =]
theorem IsEffectiveCartier.zeroLocusIdealSheaf_canonicalSection (hI : I.IsEffectiveCartier) :
    hI.divisorLineBundle.zeroLocusIdealSheaf hI.canonicalSection = I := by
  have hfac := bidualSheafIso_hom_comp_dualEvaluationHom_canonicalSection hI
  ext U r
  rw [TauCeti.AlgebraicGeometry.InvertibleSheaf.zeroLocusIdealSheaf_def,
    Scheme.Modules.Hom.imageIdealSheaf_ideal, Scheme.Modules.Hom.mem_imageIdeal,
    ← I.sections_eq_ideal U, ← SetLike.mem_coe, ← I.range_sheafι_app U]
  exact ⟨fun ⟨α, hα⟩ ↦ ⟨(bidualSheafIso hI).inv.app U α,
      (congrArg (·.app U ((bidualSheafIso hI).inv.app U α)) hfac.symm).trans
        ((congrArg ((hI.divisorLineBundle.dualEvaluationHom hI.canonicalSection).app U)
          (congr($((bidualSheafIso hI).inv_hom_id).app U α))).trans hα)⟩,
    fun ⟨m, hm⟩ ↦ ⟨(bidualSheafIso hI).hom.app U m,
      (congrArg (·.app U m) hfac).trans hm⟩⟩

/-- The nonvanishing locus of the canonical section `s_D ∈ Γ(𝒪_X(D), ⊤)` is the open complement
`X \ supp(D)` of the closed subscheme support of `I`. -/
@[simp, grind =]
theorem IsEffectiveCartier.nonvanishingLocus_canonicalSection (hI : I.IsEffectiveCartier) :
    hI.divisorLineBundle.obj.nonvanishingLocus hI.canonicalSection = I.support.compl := by
  rw [← hI.divisorLineBundle.compl_support_zeroLocusIdealSheaf hI.canonicalSection,
    hI.zeroLocusIdealSheaf_canonicalSection]

/-- The canonical global section `s_D` of `𝒪_X(D)` is nowhere vanishing on `X` if and only if `D`
is the empty effective Cartier divisor (`I = ⊤`). -/
@[grind =]
theorem IsEffectiveCartier.isNowhereVanishing_canonicalSection_iff (hI : I.IsEffectiveCartier) :
    hI.divisorLineBundle.obj.IsNowhereVanishing hI.canonicalSection ↔ I = ⊤ := by
  rw [← hI.divisorLineBundle.zeroLocusIdealSheaf_eq_top_iff hI.canonicalSection,
    hI.zeroLocusIdealSheaf_canonicalSection]

end CanonicalSectionReciprocity

end AlgebraicGeometry.Scheme.IdealSheafData


end
