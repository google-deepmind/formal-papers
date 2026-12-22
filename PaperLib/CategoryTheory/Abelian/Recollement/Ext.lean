module

public import PaperLib.CategoryTheory.Abelian.CotorsionPair
public import PaperLib.CategoryTheory.Abelian.Recollement.Basic

/-!
# Ext Transfer, Canonical Splittings, and Complex Horseshoe Lemmas

This module develops homological properties of abelian recollements
`CategoryTheory.Abelian.Recollement`: preservation of projective objects, degree-$n$
$\mathrm{Ext}$ equivalences and vanishing along the recollement adjunctions, canonical
biproduct splittings of the localization short exact sequences in a good recollement, and the
one-sided complex horseshoe lemmas in arbitrary abelian categories with $\mathrm{Ext}$ groups.

## Main declarations

- `CategoryTheory.Abelian.Recollement.instPreservesProjectiveObjectsIStar`,
  `CategoryTheory.Abelian.Recollement.instPreservesProjectiveObjectsJShriek`,
  `Recollement.preservesProjectiveObjects_jStar_of_preservesFiniteColimits_iShriek`,
  `Recollement.preservesProjectiveObjects_iLowerStar_of_preservesFiniteColimits_iShriek`:
  preservation of projective objects across recollement functors.
- `CategoryTheory.Abelian.Recollement.IsGood.preservesFiniteLimits_jShriek`,
  `CategoryTheory.Abelian.Recollement.IsGood.preservesFiniteColimits_jLowerStar`,
  `CategoryTheory.Abelian.Recollement.iStarIsoIShriek`,
  `CategoryTheory.Abelian.Recollement.jShriekIsoJLowerStar`,
  `CategoryTheory.Abelian.Recollement.inverseImage_iStar_eq_inverseImage_iShriek`:
  exactness propagation and canonical functor isomorphisms in a good recollement.
- `CategoryTheory.Abelian.Recollement.extEquivIStar`,
  `CategoryTheory.Abelian.Recollement.extEquivIShriek`,
  `CategoryTheory.Abelian.Recollement.extEquivJShriek`,
  `CategoryTheory.Abelian.Recollement.extEquivJLowerStar`:
  additive $\mathrm{Ext}^n$ adjunction equivalences and vanishing criteria.
- `CategoryTheory.Abelian.Recollement.nonempty_splitting_jShriek_iStar`,
  `CategoryTheory.Abelian.Recollement.nonempty_splitting_iShriek_jStar`,
  `CategoryTheory.Abelian.Recollement.biprodJShriekIStarIso`,
  `CategoryTheory.Abelian.Recollement.biprodIShriekJStarIso`:
  canonical biproduct splittings of the two recollement short exact sequences in a good
  recollement.
- `CategoryTheory.Abelian.horseshoe_complex_right`,
  `CategoryTheory.Abelian.horseshoe_complex_left`:
  Peng–Zhu–Huang complex horseshoe lemmas for semi-infinite cochain and chain complexes under
  $\mathrm{Ext}^1$-vanishing hypotheses.

## References

* Yongduo Wang, Hongyang Luo, Yu-Zhe Liu, Jian He, Dejun Wu, *Wakamatsu tilting subcategories
  and weak support tau-tilting subcategories in recollements*, arXiv:2409.07026 (2024) (source
  licensed under CC BY 4.0).
-/

@[expose] public section

namespace CategoryTheory.Abelian

open CategoryTheory CategoryTheory.Category CategoryTheory.Limits ZeroObject TauCeti

universe w₁ w₂ w₃ w v₁ v₂ v₃ v u₁ u₂ u₃ u

namespace Recollement

section ProjectivesAndGood

variable {A : Type u₁} [Category.{v₁} A] [Abelian A]
  {B : Type u₂} [Category.{v₂} B] [Abelian B]
  {C : Type u₃} [Category.{v₃} C] [Abelian C]
  (R : Recollement A B C)

/-- Because `R.iLowerStar` is exact (hence preserves epimorphisms), its left adjoint `R.iStar`
preserves projective objects. -/
instance instPreservesProjectiveObjectsIStar : R.iStar.PreservesProjectiveObjects :=
  Functor.preservesProjectiveObjects_of_adjunction_of_preservesEpimorphisms R.adjIStarILowerStar

/-- Because `R.jStar` is exact (hence preserves epimorphisms), its left adjoint `R.jShriek`
preserves projective objects. -/
instance instPreservesProjectiveObjectsJShriek : R.jShriek.PreservesProjectiveObjects :=
  Functor.preservesProjectiveObjects_of_adjunction_of_preservesEpimorphisms R.adjJShriekJStar

/-- When `R.iShriek` preserves finite colimits, `R.jLowerStar` is exact, so its left adjoint
`R.jStar` preserves projective objects. -/
theorem preservesProjectiveObjects_jStar_of_preservesFiniteColimits_iShriek
    [PreservesFiniteColimits R.iShriek] : R.jStar.PreservesProjectiveObjects :=
  have : PreservesFiniteColimits R.jLowerStar :=
    R.preservesFiniteColimits_jLowerStar_of_preservesFiniteColimits_iShriek
  Functor.preservesProjectiveObjects_of_adjunction_of_preservesEpimorphisms R.adjJStarJLowerStar

/-- When `R.iShriek` preserves finite colimits (hence preserves epimorphisms), its left adjoint
`R.iLowerStar` preserves projective objects. -/
theorem preservesProjectiveObjects_iLowerStar_of_preservesFiniteColimits_iShriek
    [PreservesFiniteColimits R.iShriek] : R.iLowerStar.PreservesProjectiveObjects :=
  Functor.preservesProjectiveObjects_of_adjunction_of_preservesEpimorphisms R.adjILowerStarIShriek

/-- In a good recollement `R`, `R.jShriek` preserves finite limits (hence is exact). -/
instance IsGood.preservesFiniteLimits_jShriek [R.IsGood] : PreservesFiniteLimits R.jShriek :=
  R.preservesFiniteLimits_jShriek_of_preservesFiniteLimits_iStar

/-- In a good recollement `R`, `R.jLowerStar` preserves finite colimits (hence is exact). -/
instance IsGood.preservesFiniteColimits_jLowerStar [R.IsGood] :
    PreservesFiniteColimits R.jLowerStar :=
  R.preservesFiniteColimits_jLowerStar_of_preservesFiniteColimits_iShriek

/-- In a good recollement `R`, `R.iStar` preserves homology (is exact). -/
instance IsGood.preservesHomology_iStar [R.IsGood] : R.iStar.PreservesHomology :=
  Functor.preservesHomologyOfExact R.iStar

/-- In a good recollement `R`, `R.iShriek` preserves homology (is exact). -/
instance IsGood.preservesHomology_iShriek [R.IsGood] : R.iShriek.PreservesHomology :=
  Functor.preservesHomologyOfExact R.iShriek

/-- In a good recollement `R`, `R.jShriek` preserves homology (is exact). -/
instance IsGood.preservesHomology_jShriek [R.IsGood] : R.jShriek.PreservesHomology :=
  Functor.preservesHomologyOfExact R.jShriek

/-- In a good recollement `R`, `R.jLowerStar` preserves homology (is exact). -/
instance IsGood.preservesHomology_jLowerStar [R.IsGood] : R.jLowerStar.PreservesHomology :=
  Functor.preservesHomologyOfExact R.jLowerStar

/-- In a good recollement `R`, `R.jStar` preserves projective objects. -/
instance IsGood.preservesProjectiveObjects_jStar [R.IsGood] :
    R.jStar.PreservesProjectiveObjects :=
  R.preservesProjectiveObjects_jStar_of_preservesFiniteColimits_iShriek

/-- In a good recollement `R`, `R.iLowerStar` preserves projective objects. -/
instance IsGood.preservesProjectiveObjects_iLowerStar [R.IsGood] :
    R.iLowerStar.PreservesProjectiveObjects :=
  R.preservesProjectiveObjects_iLowerStar_of_preservesFiniteColimits_iShriek

/-- In a good recollement `R`, `R.iStar` and `R.iShriek` are naturally isomorphic, since applying
`R.iShriek` to `0 ⟶ j_! j^* X ⟶ X ⟶ i_* i^* X ⟶ 0` kills `j_! j^* X` and `i^! i_* ≅ 𝟭 A`. -/
noncomputable def iStarIsoIShriek [R.IsGood] : R.iStar ≅ R.iShriek :=
  NatIso.ofComponents
    (fun X ↦
      have hSE := (R.shortExact_jShriek_iStar X).map_of_exact R.iShriek
      have : IsIso (R.iShriek.map (R.adjIStarILowerStar.unit.app X)) :=
        hSE.isIso_g_iff.mpr (R.isZero_iShriek_jShriek (R.jStar.obj X))
      (R.idIsoILowerStarCompIShriek.app (R.iStar.obj X)) ≪≫
        (asIso (R.iShriek.map (R.adjIStarILowerStar.unit.app X))).symm)
    (fun {X Y} f ↦ by
      have hSE_X := (R.shortExact_jShriek_iStar X).map_of_exact R.iShriek
      have hSE_Y := (R.shortExact_jShriek_iStar Y).map_of_exact R.iShriek
      have : IsIso (R.iShriek.map (R.adjIStarILowerStar.unit.app X)) :=
        hSE_X.isIso_g_iff.mpr (R.isZero_iShriek_jShriek (R.jStar.obj X))
      have : IsIso (R.iShriek.map (R.adjIStarILowerStar.unit.app Y)) :=
        hSE_Y.isIso_g_iff.mpr (R.isZero_iShriek_jShriek (R.jStar.obj Y))
      have hMid : inv (R.iShriek.map (R.adjIStarILowerStar.unit.app X)) ≫ R.iShriek.map f =
          R.iShriek.map (R.iLowerStar.map (R.iStar.map f)) ≫
            inv (R.iShriek.map (R.adjIStarILowerStar.unit.app Y)) := by
        have hNat : f ≫ R.adjIStarILowerStar.unit.app Y =
            R.adjIStarILowerStar.unit.app X ≫ R.iLowerStar.map (R.iStar.map f) :=
          R.adjIStarILowerStar.unit.naturality f
        rw [IsIso.inv_comp_eq, ← assoc, IsIso.eq_comp_inv, ← R.iShriek.map_comp,
          ← R.iShriek.map_comp, hNat]
      dsimp
      rw [assoc, hMid, ← assoc]
      have hNat := R.idIsoILowerStarCompIShriek.hom.naturality (R.iStar.map f)
      dsimp at hNat
      rw [hNat, assoc])

/-- In a good recollement `R`, `R.jShriek` and `R.jLowerStar` are naturally isomorphic, since
`0 ⟶ i_* i^! (j_! C₀) ⟶ j_! C₀ ⟶ j_* j^* (j_! C₀) ⟶ 0` has vanishing kernel when
`R.iStar` and `R.iShriek` are exact. -/
noncomputable def jShriekIsoJLowerStar [R.IsGood] : R.jShriek ≅ R.jLowerStar :=
  NatIso.ofComponents
    (fun C₀ ↦
      have hSE := R.shortExact_iShriek_jStar (R.jShriek.obj C₀)
      have : IsIso (R.adjJStarJLowerStar.unit.app (R.jShriek.obj C₀)) :=
        hSE.isIso_g_iff.mpr
          (R.iLowerStar.map_isZero (R.isZero_iShriek_jShriek C₀))
      (asIso (R.adjJStarJLowerStar.unit.app (R.jShriek.obj C₀))) ≪≫
        R.jLowerStar.mapIso (R.idIsoJShriekCompJStar.app C₀).symm)
    (fun {X Y} f ↦ by
      have hSE_X := R.shortExact_iShriek_jStar (R.jShriek.obj X)
      have hSE_Y := R.shortExact_iShriek_jStar (R.jShriek.obj Y)
      have : IsIso (R.adjJStarJLowerStar.unit.app (R.jShriek.obj X)) :=
        hSE_X.isIso_g_iff.mpr (R.iLowerStar.map_isZero (R.isZero_iShriek_jShriek X))
      have : IsIso (R.adjJStarJLowerStar.unit.app (R.jShriek.obj Y)) :=
        hSE_Y.isIso_g_iff.mpr (R.iLowerStar.map_isZero (R.isZero_iShriek_jShriek Y))
      have hMid : R.idIsoJShriekCompJStar.inv.app X ≫ f =
          R.jStar.map (R.jShriek.map f) ≫ R.idIsoJShriekCompJStar.inv.app Y :=
        (R.idIsoJShriekCompJStar.inv.naturality f).symm
      have hNat : R.jShriek.map f ≫ R.adjJStarJLowerStar.unit.app (R.jShriek.obj Y) =
          R.adjJStarJLowerStar.unit.app (R.jShriek.obj X) ≫
            R.jLowerStar.map (R.jStar.map (R.jShriek.map f)) :=
        R.adjJStarJLowerStar.unit.naturality (R.jShriek.map f)
      dsimp
      rw [assoc, ← R.jLowerStar.map_comp, hMid, R.jLowerStar.map_comp, ← assoc, hNat, assoc])

/-- Canonical composition equation for `R.iStarIsoIShriek.hom.app X`. -/
@[reassoc (attr := simp)]
theorem iStarIsoIShriek_hom_app_comp [R.IsGood] (X : B) :
    R.iStarIsoIShriek.hom.app X ≫ R.iShriek.map (R.adjIStarILowerStar.unit.app X) =
      R.adjILowerStarIShriek.unit.app (R.iStar.obj X) := by
  have hSE := (R.shortExact_jShriek_iStar X).map_of_exact R.iShriek
  have : IsIso (R.iShriek.map (R.adjIStarILowerStar.unit.app X)) :=
    hSE.isIso_g_iff.mpr (R.isZero_iShriek_jShriek (R.jStar.obj X))
  dsimp [iStarIsoIShriek]
  rw [assoc, IsIso.inv_hom_id, comp_id]

/-- Canonical composition equation for `R.jShriekIsoJLowerStar.hom.app C₀`. -/
@[reassoc (attr := simp)]
theorem jShriekIsoJLowerStar_hom_app_comp [R.IsGood] (C₀ : C) :
    R.jShriekIsoJLowerStar.hom.app C₀ ≫ R.jLowerStar.map (R.adjJShriekJStar.unit.app C₀) =
      R.adjJStarJLowerStar.unit.app (R.jShriek.obj C₀) := by
  have hSE := R.shortExact_iShriek_jStar (R.jShriek.obj C₀)
  have : IsIso (R.adjJStarJLowerStar.unit.app (R.jShriek.obj C₀)) :=
    hSE.isIso_g_iff.mpr (R.iLowerStar.map_isZero (R.isZero_iShriek_jShriek C₀))
  dsimp [jShriekIsoJLowerStar]
  rw [assoc, ← R.jLowerStar.map_comp, R.idIsoJShriekCompJStar_inv_app,
    IsIso.inv_hom_id, R.jLowerStar.map_id, comp_id]

/-- For any isomorphism-closed `P : ObjectProperty A` in a good recollement `R`,
`P.inverseImage R.iStar = P.inverseImage R.iShriek`. -/
theorem inverseImage_iStar_eq_inverseImage_iShriek [R.IsGood] (P : ObjectProperty A)
    [P.IsClosedUnderIsomorphisms] : P.inverseImage R.iStar = P.inverseImage R.iShriek := by
  ext X
  exact ⟨fun hX ↦ P.prop_of_iso (R.iStarIsoIShriek.app X) hX,
    fun hX ↦ P.prop_of_iso (R.iStarIsoIShriek.app X).symm hX⟩

end ProjectivesAndGood

section ExtTransferAB

variable {A : Type u₁} [Category.{v₁} A] [Abelian A] [HasExt.{w₁} A]
  {B : Type u₂} [Category.{v₂} B] [Abelian B] [HasExt.{w₂} B]
  {C : Type u₃} [Category.{v₃} C] [Abelian C]
  (R : Recollement A B C)

/-- When `R.iStar` preserves finite limits (hence is exact), the adjunction `i^* ⊣ i_*` induces
additive equivalences `Ext^n_A(i^* X, A₀) ≃+ Ext^n_B(X, i_* A₀)`. -/
noncomputable def extEquivIStar [PreservesFiniteLimits R.iStar]
    (X : B) (A₀ : A) (n : ℕ) :
    Ext.{w₁} (R.iStar.obj X) A₀ n ≃+ Ext.{w₂} X (R.iLowerStar.obj A₀) n :=
  R.adjIStarILowerStar.extEquiv

/-- Forward evaluation formula for `R.extEquivIStar`. -/
@[simp, grind =]
lemma extEquivIStar_apply [PreservesFiniteLimits R.iStar] (X : B) (A₀ : A) (n : ℕ)
    (e : Ext.{w₁} (R.iStar.obj X) A₀ n) :
    R.extEquivIStar X A₀ n e = R.adjIStarILowerStar.extEquiv e := rfl

/-- Inverse evaluation formula for `R.extEquivIStar`. -/
@[simp, grind =]
lemma extEquivIStar_symm_apply [PreservesFiniteLimits R.iStar] (X : B) (A₀ : A) (n : ℕ)
    (e : Ext.{w₂} X (R.iLowerStar.obj A₀) n) :
    (R.extEquivIStar X A₀ n).symm e = R.adjIStarILowerStar.extEquiv.symm e := rfl

/-- When `R.iShriek` preserves finite colimits (hence is exact), the adjunction `i_* ⊣ i^!` induces
additive equivalences `Ext^n_B(i_* A₀, X) ≃+ Ext^n_A(A₀, i^! X)`. -/
noncomputable def extEquivIShriek [PreservesFiniteColimits R.iShriek]
    (A₀ : A) (X : B) (n : ℕ) :
    Ext.{w₂} (R.iLowerStar.obj A₀) X n ≃+ Ext.{w₁} A₀ (R.iShriek.obj X) n :=
  R.adjILowerStarIShriek.extEquiv

/-- Forward evaluation formula for `R.extEquivIShriek`. -/
@[simp, grind =]
lemma extEquivIShriek_apply [PreservesFiniteColimits R.iShriek] (A₀ : A) (X : B) (n : ℕ)
    (e : Ext.{w₂} (R.iLowerStar.obj A₀) X n) :
    R.extEquivIShriek A₀ X n e = R.adjILowerStarIShriek.extEquiv e := rfl

/-- Inverse evaluation formula for `R.extEquivIShriek`. -/
@[simp, grind =]
lemma extEquivIShriek_symm_apply [PreservesFiniteColimits R.iShriek] (A₀ : A) (X : B) (n : ℕ)
    (e : Ext.{w₁} A₀ (R.iShriek.obj X) n) :
    (R.extEquivIShriek A₀ X n).symm e = R.adjILowerStarIShriek.extEquiv.symm e := rfl

/-- `Ext^n`-orthogonality equivalence along `i^* ⊣ i_*`. -/
theorem isExtOrthogonal_iStar_iff [PreservesFiniteLimits R.iStar]
    (X : B) (A₀ : A) (n : ℕ) :
    IsExtOrthogonal.{w₁} (R.iStar.obj X) A₀ n ↔
      IsExtOrthogonal.{w₂} X (R.iLowerStar.obj A₀) n :=
  R.adjIStarILowerStar.isExtOrthogonal_iff X A₀ n

/-- `Ext^n`-orthogonality equivalence along `i_* ⊣ i^!`. -/
theorem isExtOrthogonal_iLowerStar_iff [PreservesFiniteColimits R.iShriek]
    (A₀ : A) (X : B) (n : ℕ) :
    IsExtOrthogonal.{w₂} (R.iLowerStar.obj A₀) X n ↔
      IsExtOrthogonal.{w₁} A₀ (R.iShriek.obj X) n :=
  R.adjILowerStarIShriek.isExtOrthogonal_iff A₀ X n

/-- When `R.iShriek` preserves finite colimits, `Ext^n_B(i_* A₀, j_* C₀) = 0` for all `n : ℕ`. -/
theorem isExtOrthogonal_iLowerStar_jLowerStar [PreservesFiniteColimits R.iShriek]
    (A₀ : A) (C₀ : C) (n : ℕ) :
    IsExtOrthogonal.{w₂} (R.iLowerStar.obj A₀) (R.jLowerStar.obj C₀) n := by
  rw [R.isExtOrthogonal_iLowerStar_iff]
  intro e
  exact (subsingleton_ext_of_isZero_right A₀ (R.isZero_iShriek_jLowerStar C₀) n).elim e 0

/-- In a good recollement, `Ext^n_B(i_* A₀, j_! C₀) = 0` for all `n : ℕ`. -/
theorem isExtOrthogonal_iLowerStar_jShriek [R.IsGood] (A₀ : A) (C₀ : C) (n : ℕ) :
    IsExtOrthogonal.{w₂} (R.iLowerStar.obj A₀) (R.jShriek.obj C₀) n := by
  rw [R.isExtOrthogonal_iLowerStar_iff]
  intro e
  exact (subsingleton_ext_of_isZero_right A₀ (R.isZero_iShriek_jShriek C₀) n).elim e 0

/-- In a good recollement, `Ext^n_B(j_* C₀, i_* A₀) = 0` for all `n : ℕ`. -/
theorem isExtOrthogonal_jLowerStar_iLowerStar [R.IsGood] (C₀ : C) (A₀ : A) (n : ℕ) :
    IsExtOrthogonal.{w₂} (R.jLowerStar.obj C₀) (R.iLowerStar.obj A₀) n := by
  rw [← R.isExtOrthogonal_iStar_iff]
  intro e
  exact (subsingleton_ext_of_isZero_left (R.isZero_iStar_jLowerStar C₀) A₀ n).elim e 0

/-- `Ext^n_B(i_* A₁, i_* A₂) ≃+ Ext^n_A(A₁, A₂)` when `R.iStar` preserves finite limits. -/
noncomputable def extEquivILowerStarOfPreservesLimits [PreservesFiniteLimits R.iStar]
    (A₁ A₂ : A) (n : ℕ) :
    Ext.{w₂} (R.iLowerStar.obj A₁) (R.iLowerStar.obj A₂) n ≃+ Ext.{w₁} A₁ A₂ n :=
  (R.extEquivIStar (R.iLowerStar.obj A₁) A₂ n).symm.trans
    (extAddEquivOfIso (R.iStarCompILowerStarIso.app A₁) (Iso.refl A₂) n)

/-- `Ext^n_B(i_* A₁, i_* A₂) ≃+ Ext^n_A(A₁, A₂)` when `R.iShriek` preserves finite colimits. -/
noncomputable def extEquivILowerStarOfPreservesColimits [PreservesFiniteColimits R.iShriek]
    (A₁ A₂ : A) (n : ℕ) :
    Ext.{w₂} (R.iLowerStar.obj A₁) (R.iLowerStar.obj A₂) n ≃+ Ext.{w₁} A₁ A₂ n :=
  (R.extEquivIShriek A₁ (R.iLowerStar.obj A₂) n).trans
    (extAddEquivOfIso (Iso.refl A₁) (R.idIsoILowerStarCompIShriek.app A₂).symm n)

end ExtTransferAB

section ExtTransferBC

variable {A : Type u₁} [Category.{v₁} A] [Abelian A]
  {B : Type u₂} [Category.{v₂} B] [Abelian B] [HasExt.{w₂} B]
  {C : Type u₃} [Category.{v₃} C] [Abelian C] [HasExt.{w₃} C]
  (R : Recollement A B C)

/-- When `R.iStar` preserves finite limits (so `R.jShriek` is exact), the adjunction `j_! ⊣ j^*`
induces additive equivalences `Ext^n_B(j_! C₀, X) ≃+ Ext^n_C(C₀, j^* X)`. -/
noncomputable def extEquivJShriek [PreservesFiniteLimits R.iStar]
    (C₀ : C) (X : B) (n : ℕ) :
    Ext.{w₂} (R.jShriek.obj C₀) X n ≃+ Ext.{w₃} C₀ (R.jStar.obj X) n :=
  have : PreservesFiniteLimits R.jShriek :=
    R.preservesFiniteLimits_jShriek_of_preservesFiniteLimits_iStar
  R.adjJShriekJStar.extEquiv

/-- Forward evaluation formula for `R.extEquivJShriek`. -/
@[simp, grind =]
lemma extEquivJShriek_apply [PreservesFiniteLimits R.iStar] (C₀ : C) (X : B) (n : ℕ)
    (e : Ext.{w₂} (R.jShriek.obj C₀) X n) :
    R.extEquivJShriek C₀ X n e =
      have : PreservesFiniteLimits R.jShriek :=
        R.preservesFiniteLimits_jShriek_of_preservesFiniteLimits_iStar
      R.adjJShriekJStar.extEquiv e := rfl

/-- When `R.iShriek` preserves finite colimits (so `R.jLowerStar` is exact), the adjunction
`j^* ⊣ j_*` induces additive equivalences `Ext^n_C(j^* X, C₀) ≃+ Ext^n_B(X, j_* C₀)`. -/
noncomputable def extEquivJLowerStar [PreservesFiniteColimits R.iShriek]
    (X : B) (C₀ : C) (n : ℕ) :
    Ext.{w₃} (R.jStar.obj X) C₀ n ≃+ Ext.{w₂} X (R.jLowerStar.obj C₀) n :=
  have : PreservesFiniteColimits R.jLowerStar :=
    R.preservesFiniteColimits_jLowerStar_of_preservesFiniteColimits_iShriek
  R.adjJStarJLowerStar.extEquiv

/-- Forward evaluation formula for `R.extEquivJLowerStar`. -/
@[simp, grind =]
lemma extEquivJLowerStar_apply [PreservesFiniteColimits R.iShriek] (X : B) (C₀ : C) (n : ℕ)
    (e : Ext.{w₃} (R.jStar.obj X) C₀ n) :
    R.extEquivJLowerStar X C₀ n e =
      have : PreservesFiniteColimits R.jLowerStar :=
        R.preservesFiniteColimits_jLowerStar_of_preservesFiniteColimits_iShriek
      R.adjJStarJLowerStar.extEquiv e := rfl

/-- `Ext^n`-orthogonality equivalence along `j_! ⊣ j^*`. -/
theorem isExtOrthogonal_jShriek_iff [PreservesFiniteLimits R.iStar]
    (C₀ : C) (X : B) (n : ℕ) :
    IsExtOrthogonal.{w₂} (R.jShriek.obj C₀) X n ↔
      IsExtOrthogonal.{w₃} C₀ (R.jStar.obj X) n :=
  have : PreservesFiniteLimits R.jShriek :=
    R.preservesFiniteLimits_jShriek_of_preservesFiniteLimits_iStar
  R.adjJShriekJStar.isExtOrthogonal_iff C₀ X n

/-- `Ext^n`-orthogonality equivalence along `j^* ⊣ j_*`. -/
theorem isExtOrthogonal_jStar_iff [PreservesFiniteColimits R.iShriek]
    (X : B) (C₀ : C) (n : ℕ) :
    IsExtOrthogonal.{w₃} (R.jStar.obj X) C₀ n ↔
      IsExtOrthogonal.{w₂} X (R.jLowerStar.obj C₀) n :=
  have : PreservesFiniteColimits R.jLowerStar :=
    R.preservesFiniteColimits_jLowerStar_of_preservesFiniteColimits_iShriek
  R.adjJStarJLowerStar.isExtOrthogonal_iff X C₀ n

/-- When `R.iStar` preserves finite limits, `Ext^n_B(j_! C₀, i_* A₀) = 0` for all `n : ℕ`. -/
theorem isExtOrthogonal_jShriek_iLowerStar [PreservesFiniteLimits R.iStar]
    (C₀ : C) (A₀ : A) (n : ℕ) :
    IsExtOrthogonal.{w₂} (R.jShriek.obj C₀) (R.iLowerStar.obj A₀) n := by
  rw [R.isExtOrthogonal_jShriek_iff]
  intro e
  exact (subsingleton_ext_of_isZero_right C₀ (R.isZero_jStar_iLowerStar A₀) n).elim e 0

/-- `Ext^n_B(j_! C₁, j_! C₂) ≃+ Ext^n_C(C₁, C₂)` when `R.iStar` preserves finite limits. -/
noncomputable def extEquivJShriekSelf [PreservesFiniteLimits R.iStar]
    (C₁ C₂ : C) (n : ℕ) :
    Ext.{w₂} (R.jShriek.obj C₁) (R.jShriek.obj C₂) n ≃+ Ext.{w₃} C₁ C₂ n :=
  (R.extEquivJShriek C₁ (R.jShriek.obj C₂) n).trans
    (extAddEquivOfIso (Iso.refl C₁) (R.idIsoJShriekCompJStar.app C₂).symm n)

/-- `Ext^n_B(j_* C₁, j_* C₂) ≃+ Ext^n_C(C₁, C₂)` when `R.iShriek` preserves finite colimits. -/
noncomputable def extEquivJLowerStarSelf [PreservesFiniteColimits R.iShriek]
    (C₁ C₂ : C) (n : ℕ) :
    Ext.{w₂} (R.jLowerStar.obj C₁) (R.jLowerStar.obj C₂) n ≃+ Ext.{w₃} C₁ C₂ n :=
  (R.extEquivJLowerStar (R.jLowerStar.obj C₁) C₂ n).symm.trans
    (extAddEquivOfIso (R.jStarCompJLowerStarIso.app C₁) (Iso.refl C₂) n)

end ExtTransferBC

section GoodSplitting

variable {A : Type u₁} [Category.{v₁} A] [Abelian A]
  {B : Type u₂} [Category.{v₂} B] [Abelian B]
  {C : Type u₃} [Category.{v₃} C] [Abelian C]
  (R : Recollement A B C)

/-- In a good recollement `R`, `Ext^n_B(i_* i^* X, j_! j^* X) = 0` for all `X : B` and `n : ℕ`. -/
theorem isExtOrthogonal_iLowerStar_iStar_jShriek_jStar [HasExt.{w₁} A] [HasExt.{w₂} B]
    [R.IsGood] (X : B) (n : ℕ) :
    IsExtOrthogonal.{w₂}
      (R.iLowerStar.obj (R.iStar.obj X)) (R.jShriek.obj (R.jStar.obj X)) n :=
  R.isExtOrthogonal_iLowerStar_jShriek (R.iStar.obj X) (R.jStar.obj X) n

/-- In a good recollement `R`, `Ext^n_B(j_* j^* X, i_* i^! X) = 0` for all `X : B` and `n : ℕ`. -/
theorem isExtOrthogonal_jLowerStar_jStar_iLowerStar_iShriek [HasExt.{w₁} A] [HasExt.{w₂} B]
    [R.IsGood] (X : B) (n : ℕ) :
    IsExtOrthogonal.{w₂}
      (R.jLowerStar.obj (R.jStar.obj X)) (R.iLowerStar.obj (R.iShriek.obj X)) n :=
  R.isExtOrthogonal_jLowerStar_iLowerStar (R.jStar.obj X) (R.iShriek.obj X) n

/-- In a good recollement `R`, the canonical short exact sequence
`0 ⟶ j_! j^* X ⟶ X ⟶ i_* i^* X ⟶ 0` splits for every `X : B`. -/
theorem nonempty_splitting_jShriek_iStar [R.IsGood] (X : B) :
    Nonempty (ShortComplex.mk (R.adjJShriekJStar.counit.app X) (R.adjIStarILowerStar.unit.app X)
      (R.jShriekCounit_comp_iStarUnit X)).Splitting := by
  let _ := HasExt.standard.{v₁, u₁} A
  let _ := HasExt.standard.{v₂, u₂} B
  have hExt : IsExtOrthogonal.{max u₂ v₂}
      (R.iLowerStar.obj (R.iStar.obj X)) (R.jShriek.obj (R.jStar.obj X)) 1 :=
    R.isExtOrthogonal_iLowerStar_iStar_jShriek_jStar X 1
  have := (R.shortExact_jShriek_iStar X).isSplitMono_f_of_isExtOrthogonal_one hExt
  exact ⟨ShortComplex.Splitting.ofExactOfRetraction _ (R.shortExact_jShriek_iStar X).exact
    (retraction _) (IsSplitMono.id _) (R.shortExact_jShriek_iStar X).epi_g⟩

/-- In a good recollement `R`, the canonical short exact sequence
`0 ⟶ i_* i^! X ⟶ X ⟶ j_* j^* X ⟶ 0` splits for every `X : B`. -/
theorem nonempty_splitting_iShriek_jStar [R.IsGood] (X : B) :
    Nonempty (ShortComplex.mk (R.adjILowerStarIShriek.counit.app X)
      (R.adjJStarJLowerStar.unit.app X) (R.iShriekCounit_comp_jStarUnit X)).Splitting := by
  let _ := HasExt.standard.{v₁, u₁} A
  let _ := HasExt.standard.{v₂, u₂} B
  have hExt : IsExtOrthogonal.{max u₂ v₂}
      (R.jLowerStar.obj (R.jStar.obj X)) (R.iLowerStar.obj (R.iShriek.obj X)) 1 :=
    R.isExtOrthogonal_jLowerStar_jStar_iLowerStar_iShriek X 1
  have := (R.shortExact_iShriek_jStar X).isSplitMono_f_of_isExtOrthogonal_one hExt
  exact ⟨ShortComplex.Splitting.ofExactOfRetraction _ (R.shortExact_iShriek_jStar X).exact
    (retraction _) (IsSplitMono.id _) (R.shortExact_iShriek_jStar X).epi_g⟩

/-- Canonical isomorphism `j_! j^* X ⊞ i_* i^* X ≅ X` in a good recollement `R`. -/
noncomputable def biprodJShriekIStarIso [R.IsGood] (X : B) :
    R.jShriek.obj (R.jStar.obj X) ⊞ R.iLowerStar.obj (R.iStar.obj X) ≅ X :=
  have := CategoryTheory.Abelian.hasFiniteBiproducts (C := B)
  have := CategoryTheory.Limits.hasBinaryBiproducts_of_finite_biproducts (C := B)
  (Classical.choice (R.nonempty_splitting_jShriek_iStar X)).isoBinaryBiproduct.symm

/-- Canonical isomorphism `i_* i^! X ⊞ j_* j^* X ≅ X` in a good recollement `R`. -/
noncomputable def biprodIShriekJStarIso [R.IsGood] (X : B) :
    R.iLowerStar.obj (R.iShriek.obj X) ⊞ R.jLowerStar.obj (R.jStar.obj X) ≅ X :=
  have := CategoryTheory.Abelian.hasFiniteBiproducts (C := B)
  have := CategoryTheory.Limits.hasBinaryBiproducts_of_finite_biproducts (C := B)
  (Classical.choice (R.nonempty_splitting_iShriek_jStar X)).isoBinaryBiproduct.symm

/-- Precomposing `(R.biprodJShriekIStarIso X).hom` with `biprod.inl` recovers
`R.adjJShriekJStar.counit.app X`. -/
@[reassoc (attr := simp)]
theorem inl_biprodJShriekIStarIso_hom [R.IsGood] (X : B) :
    biprod.inl ≫ (R.biprodJShriekIStarIso X).hom = R.adjJShriekJStar.counit.app X := by
  dsimp [biprodJShriekIStarIso]
  exact biprod.inl_desc _ _

/-- Postcomposing `(R.biprodJShriekIStarIso X).inv` with `biprod.snd` recovers
`R.adjIStarILowerStar.unit.app X`. -/
@[reassoc (attr := simp)]
theorem biprodJShriekIStarIso_inv_snd [R.IsGood] (X : B) :
    (R.biprodJShriekIStarIso X).inv ≫ biprod.snd = R.adjIStarILowerStar.unit.app X := by
  dsimp [biprodJShriekIStarIso]
  exact biprod.lift_snd _ _

/-- Precomposing `(R.biprodIShriekJStarIso X).hom` with `biprod.inl` recovers
`R.adjILowerStarIShriek.counit.app X`. -/
@[reassoc (attr := simp)]
theorem inl_biprodIShriekJStarIso_hom [R.IsGood] (X : B) :
    biprod.inl ≫ (R.biprodIShriekJStarIso X).hom = R.adjILowerStarIShriek.counit.app X := by
  dsimp [biprodIShriekJStarIso]
  exact biprod.inl_desc _ _

/-- Postcomposing `(R.biprodIShriekJStarIso X).inv` with `biprod.snd` recovers
`R.adjJStarJLowerStar.unit.app X`. -/
@[reassoc (attr := simp)]
theorem biprodIShriekJStarIso_inv_snd [R.IsGood] (X : B) :
    (R.biprodIShriekJStarIso X).inv ≫ biprod.snd = R.adjJStarJLowerStar.unit.app X := by
  dsimp [biprodIShriekJStarIso]
  exact biprod.lift_snd _ _

end GoodSplitting

end Recollement

section Horseshoe

open Preadditive

attribute [local instance] CategoryTheory.Abelian.hasFiniteBiproducts
attribute [local instance] CategoryTheory.Limits.hasBinaryBiproducts_of_finite_biproducts

/-- Dual extension criterion along a short exact sequence `S`: if `Ext¹(X, S.X₁) = 0`, every
morphism `X ⟶ S.X₃` lifts along `S.g`. -/
theorem exists_comp_g_eq_of_ext_eq_zero {D : Type u} [Category.{v} D] [Abelian D]
    [HasExt.{w} D] {S : ShortComplex D} (hS : S.ShortExact) {X : D}
    (h : IsExtOrthogonal.{w} X S.X₁ 1) (φ : X ⟶ S.X₃) :
    ∃ g : X ⟶ S.X₂, g ≫ S.g = φ := by
  obtain ⟨x, hx⟩ := Ext.covariant_sequence_exact₃ X hS (Ext.mk₀ φ) (zero_add 1) (h _)
  refine ⟨Ext.addEquiv₀ x, Ext.homEquiv₀.symm.injective ?_⟩
  rw [← Ext.mk₀_addEquiv₀_apply x, Ext.mk₀_comp_mk₀] at hx
  exact hx

private lemma kernel_shortExact_of_exact {D : Type*} [Category* D] [Abelian D]
    {X₀ X₁ X₂ : D} (f : X₀ ⟶ X₁) (g : X₁ ⟶ X₂) (hfg : f ≫ g = 0)
    (hEx : (ShortComplex.mk f g hfg).Exact) :
    (ShortComplex.mk (kernel.ι f) (kernel.lift g f hfg) (by
      rw [← cancel_mono (kernel.ι g), assoc, kernel.lift_ι,
        kernel.condition, zero_comp])).ShortExact := by
  refine
    { exact := ?_
      mono_f := inferInstance
      epi_g := hEx.epi_kernelLift }
  refine ShortComplex.exact_of_f_is_kernel _ (KernelFork.IsLimit.ofι' _ _ fun {A} k hk ↦ ?_)
  have hk' : k ≫ f = 0 := by
    have := hk =≫ kernel.ι g
    simpa using this
  exact ⟨kernel.lift f k hk', kernel.lift_ι f k hk'⟩

private lemma cokernel_shortExact_of_exact {D : Type*} [Category* D] [Abelian D]
    {X₀ X₁ X₂ : D} (f : X₀ ⟶ X₁) (g : X₁ ⟶ X₂) (hfg : f ≫ g = 0)
    (hEx : (ShortComplex.mk f g hfg).Exact) :
    (ShortComplex.mk (cokernel.desc f g hfg) (cokernel.π g) (by
      rw [← cancel_epi (cokernel.π f), cokernel.π_desc_assoc,
        cokernel.condition, comp_zero])).ShortExact := by
  refine
    { exact := ?_
      mono_f := hEx.mono_cokernelDesc
      epi_g := inferInstance }
  refine ShortComplex.exact_of_g_is_cokernel _
    (CokernelCofork.IsColimit.ofπ' _ _ fun {A} k hk ↦ ?_)
  have hk' : g ≫ k = 0 := by
    have := cokernel.π f ≫= hk
    simpa using this
  exact ⟨cokernel.desc g k hk', cokernel.π_desc g k hk'⟩

private structure HorseRightState {D : Type u} [Category.{v} D] [Abelian D]
    {Xseq Zseq : ℕ → D} (aStep : ∀ n, Xseq n ⟶ Xseq (n + 1))
    (bStep : ∀ n, Zseq n ⟶ Zseq (n + 1)) (n : ℕ) where
  u : kernel (bStep n) ⟶ Xseq (n + 1)
  zero : u ≫ aStep (n + 1) = 0

private noncomputable def buildHorseRight {D : Type u} [Category.{v} D] [Abelian D]
    [HasExt.{w} D] {Xseq Zseq : ℕ → D}
    (aStep : ∀ n, Xseq n ⟶ Xseq (n + 1)) (haStep : ∀ n, aStep n ≫ aStep (n + 1) = 0)
    (bStep : ∀ n, Zseq n ⟶ Zseq (n + 1)) (hbStep : ∀ n, bStep n ≫ bStep (n + 1) = 0)
    (hbExact : ∀ n, (ShortComplex.mk (bStep n) (bStep (n + 1)) (hbStep n)).Exact)
    (hExt : ∀ n, IsExtOrthogonal.{w} (kernel (bStep n)) (Xseq n) 1)
    (s0 : HorseRightState aStep bStep 0) :
    (n : ℕ) → Σ st : HorseRightState aStep bStep n,
      { h : Zseq n ⟶ Xseq (n + 1) // kernel.ι (bStep n) ≫ h = st.u }
  | 0 =>
    let hS0 := kernel_shortExact_of_exact (bStep 0) (bStep 1) (hbStep 0) (hbExact 0)
    have hex := hS0.exists_f_comp_eq_of_ext_eq_zero (hExt 1) s0.u
    ⟨s0, ⟨hex.choose, hex.choose_spec⟩⟩
  | n + 1 =>
    let prev := buildHorseRight aStep haStep bStep hbStep hbExact hExt s0 n
    let hSn := kernel_shortExact_of_exact (bStep n) (bStep (n + 1)) (hbStep n) (hbExact n)
    have hcond : kernel.ι (bStep n) ≫ (-(prev.2.val ≫ aStep (n + 1))) = 0 := by
      rw [Preadditive.comp_neg, reassoc_of% prev.2.property, prev.1.zero, neg_zero]
    let u' : kernel (bStep (n + 1)) ⟶ Xseq (n + 2) :=
      hSn.gIsCokernel.desc (CokernelCofork.ofπ (-(prev.2.val ≫ aStep (n + 1))) hcond)
    have hu'_fac : kernel.lift (bStep (n + 1)) (bStep n) (hbStep n) ≫ u' =
        -(prev.2.val ≫ aStep (n + 1)) :=
      hSn.gIsCokernel.fac (CokernelCofork.ofπ (-(prev.2.val ≫ aStep (n + 1))) hcond)
        WalkingParallelPair.one
    have hu' : u' ≫ aStep (n + 2) = 0 := by
      have : Epi (kernel.lift (bStep (n + 1)) (bStep n) (hbStep n)) := hSn.epi_g
      rw [← cancel_epi (kernel.lift (bStep (n + 1)) (bStep n) (hbStep n)), comp_zero,
        reassoc_of% hu'_fac, Preadditive.neg_comp, assoc, haStep (n + 1), comp_zero, neg_zero]
    let st : HorseRightState aStep bStep (n + 1) := ⟨u', hu'⟩
    let hSnext := kernel_shortExact_of_exact
      (bStep (n + 1)) (bStep (n + 2)) (hbStep (n + 1)) (hbExact (n + 1))
    have hex := hSnext.exists_f_comp_eq_of_ext_eq_zero (hExt (n + 2)) st.u
    ⟨st, ⟨hex.choose, hex.choose_spec⟩⟩

private structure HorseLeftState {D : Type u} [Category.{v} D] [Abelian D]
    {Xseq Zseq : ℕ → D} (aStep : ∀ n, Xseq (n + 1) ⟶ Xseq n)
    (bStep : ∀ n, Zseq (n + 1) ⟶ Zseq n) (n : ℕ) where
  u : Zseq (n + 1) ⟶ cokernel (aStep n)
  zero : bStep (n + 1) ≫ u = 0

private noncomputable def buildHorseLeft {D : Type u} [Category.{v} D] [Abelian D]
    [HasExt.{w} D] {Xseq Zseq : ℕ → D}
    (aStep : ∀ n, Xseq (n + 1) ⟶ Xseq n) (haStep : ∀ n, aStep (n + 1) ≫ aStep n = 0)
    (haExact : ∀ n, (ShortComplex.mk (aStep (n + 1)) (aStep n) (haStep n)).Exact)
    (bStep : ∀ n, Zseq (n + 1) ⟶ Zseq n) (hbStep : ∀ n, bStep (n + 1) ≫ bStep n = 0)
    (hExt : ∀ n, IsExtOrthogonal.{w} (Zseq n) (cokernel (aStep n)) 1)
    (s0 : HorseLeftState aStep bStep 0) :
    (n : ℕ) → Σ st : HorseLeftState aStep bStep n,
      { h : Zseq (n + 1) ⟶ Xseq n // h ≫ cokernel.π (aStep n) = st.u }
  | 0 =>
    let hS0 := cokernel_shortExact_of_exact (aStep 1) (aStep 0) (haStep 0) (haExact 0)
    have hex := exists_comp_g_eq_of_ext_eq_zero hS0 (hExt 1) s0.u
    ⟨s0, ⟨hex.choose, hex.choose_spec⟩⟩
  | n + 1 =>
    let prev := buildHorseLeft aStep haStep haExact bStep hbStep hExt s0 n
    let hSn := cokernel_shortExact_of_exact (aStep (n + 1)) (aStep n) (haStep n) (haExact n)
    have hcond : (-(bStep (n + 1) ≫ prev.2.val)) ≫ cokernel.π (aStep n) = 0 := by
      rw [Preadditive.neg_comp, assoc, prev.2.property, prev.1.zero, neg_zero]
    let u' : Zseq (n + 2) ⟶ cokernel (aStep (n + 1)) :=
      hSn.fIsKernel.lift (KernelFork.ofι (-(bStep (n + 1) ≫ prev.2.val)) hcond)
    have hu'_fac : u' ≫ cokernel.desc (aStep (n + 1)) (aStep n) (haStep n) =
        -(bStep (n + 1) ≫ prev.2.val) :=
      Fork.IsLimit.lift_ι hSn.fIsKernel
    have hu' : bStep (n + 2) ≫ u' = 0 := by
      have : Mono (cokernel.desc (aStep (n + 1)) (aStep n) (haStep n)) := hSn.mono_f
      rw [← cancel_mono (cokernel.desc (aStep (n + 1)) (aStep n) (haStep n)), zero_comp, assoc,
        hu'_fac, Preadditive.comp_neg, ← assoc, hbStep (n + 1), zero_comp, neg_zero]
    let st : HorseLeftState aStep bStep (n + 1) := ⟨u', hu'⟩
    let hSnext := cokernel_shortExact_of_exact
      (aStep (n + 2)) (aStep (n + 1)) (haStep (n + 1)) (haExact (n + 1))
    have hex := exists_comp_g_eq_of_ext_eq_zero hSnext (hExt (n + 2)) st.u
    ⟨st, ⟨hex.choose, hex.choose_spec⟩⟩

private noncomputable def mkCochainRight {D : Type*} [Category* D] [Abelian D]
    {X₀ : D} {Xseq : ℕ → D} (d0 : X₀ ⟶ Xseq 0) (dStep : ∀ n, Xseq n ⟶ Xseq (n + 1))
    (hd0 : d0 ≫ dStep 0 = 0) (hdStep : ∀ n, dStep n ≫ dStep (n + 1) = 0) :
    CochainComplex D ℕ :=
  CochainComplex.of (fun n ↦ match n with | 0 => X₀ | n + 1 => Xseq n)
    (fun n ↦ match n with | 0 => d0 | n + 1 => dStep n)
    (fun n ↦ match n with | 0 => hd0 | n + 1 => hdStep n)

private lemma mkCochainRight_d_zero {D : Type*} [Category* D] [Abelian D]
    {X₀ : D} {Xseq : ℕ → D} (d0 : X₀ ⟶ Xseq 0) (dStep : ∀ n, Xseq n ⟶ Xseq (n + 1))
    (hd0 : d0 ≫ dStep 0 = 0) (hdStep : ∀ n, dStep n ≫ dStep (n + 1) = 0) :
    (mkCochainRight d0 dStep hd0 hdStep).d 0 1 = d0 := by
  dsimp [mkCochainRight]
  exact CochainComplex.of_d _ _ 0

private lemma mkCochainRight_d_succ {D : Type*} [Category* D] [Abelian D]
    {X₀ : D} {Xseq : ℕ → D} (d0 : X₀ ⟶ Xseq 0) (dStep : ∀ n, Xseq n ⟶ Xseq (n + 1))
    (hd0 : d0 ≫ dStep 0 = 0) (hdStep : ∀ n, dStep n ≫ dStep (n + 1) = 0) (n : ℕ) :
    (mkCochainRight d0 dStep hd0 hdStep).d (n + 1) (n + 2) = dStep n := by
  dsimp [mkCochainRight]
  exact CochainComplex.of_d _ _ (n + 1)

private lemma cochainRight_exactAt_iff {D : Type*} [Category* D] [Abelian D]
    {X₀ : D} {Xseq : ℕ → D} (d0 : X₀ ⟶ Xseq 0) (dStep : ∀ n, Xseq n ⟶ Xseq (n + 1))
    (hd0 : d0 ≫ dStep 0 = 0) (hdStep : ∀ n, dStep n ≫ dStep (n + 1) = 0) :
    (∀ i : ℕ, IsZero ((mkCochainRight d0 dStep hd0 hdStep).homology i)) ↔
      (Mono d0 ∧ (ShortComplex.mk d0 (dStep 0) hd0).Exact ∧
        ∀ n : ℕ, (ShortComplex.mk (dStep n) (dStep (n + 1)) (hdStep n)).Exact) := by
  let K := mkCochainRight d0 dStep hd0 hdStep
  have h00 : K.d 0 0 = 0 := K.shape 0 0 (by simp)
  have h01 : K.d 0 1 = d0 := mkCochainRight_d_zero d0 dStep hd0 hdStep
  have hS : ∀ n : ℕ, K.d (n + 1) (n + 2) = dStep n :=
    mkCochainRight_d_succ d0 dStep hd0 hdStep
  have hsc0 : K.sc 0 ≅ ShortComplex.mk (0 : X₀ ⟶ X₀) d0 zero_comp :=
    (K.isoSc' 0 0 1 (by simp) (by simp)) ≪≫
      ShortComplex.isoMk (Iso.refl X₀) (Iso.refl X₀) (Iso.refl (Xseq 0))
        ((id_comp (0 : X₀ ⟶ X₀)).trans (h00.symm.trans (comp_id (K.d 0 0)).symm))
        ((id_comp d0).trans (h01.symm.trans (comp_id (K.d 0 1)).symm))
  have hsc1 : K.sc 1 ≅ ShortComplex.mk d0 (dStep 0) hd0 :=
    (K.isoSc' 0 1 2 (by simp) (by simp)) ≪≫
      ShortComplex.isoMk (Iso.refl X₀) (Iso.refl (Xseq 0)) (Iso.refl (Xseq 1))
        ((id_comp d0).trans (h01.symm.trans (comp_id (K.d 0 1)).symm))
        ((id_comp (dStep 0)).trans ((hS 0).symm.trans (comp_id (K.d 1 2)).symm))
  have hscN : ∀ n : ℕ, K.sc (n + 2) ≅ ShortComplex.mk (dStep n) (dStep (n + 1)) (hdStep n) :=
    fun n ↦ (K.isoSc' (n + 1) (n + 2) (n + 3) (by simp) (by simp)) ≪≫
      ShortComplex.isoMk (Iso.refl (Xseq n)) (Iso.refl (Xseq (n + 1)))
        (Iso.refl (Xseq (n + 2)))
        ((id_comp (dStep n)).trans ((hS n).symm.trans (comp_id (K.d (n + 1) (n + 2))).symm))
        ((id_comp (dStep (n + 1))).trans
          ((hS (n + 1)).symm.trans (comp_id (K.d (n + 2) (n + 3))).symm))
  constructor
  · intro h
    refine ⟨?_, ?_, fun n ↦ ?_⟩
    · have h0 : (ShortComplex.mk (0 : X₀ ⟶ X₀) d0 zero_comp).Exact :=
        ShortComplex.exact_of_iso hsc0 ((ShortComplex.exact_iff_isZero_homology _).mpr (h 0))
      exact (ShortComplex.exact_iff_mono _ rfl).mp h0
    · exact ShortComplex.exact_of_iso hsc1 ((ShortComplex.exact_iff_isZero_homology _).mpr (h 1))
    · exact ShortComplex.exact_of_iso (hscN n)
        ((ShortComplex.exact_iff_isZero_homology _).mpr (h (n + 2)))
  · rintro ⟨_, h1, hN⟩ (_ | _ | n)
    · have h0 : (ShortComplex.mk (0 : X₀ ⟶ X₀) d0 zero_comp).Exact :=
        (ShortComplex.exact_iff_mono _ rfl).mpr inferInstance
      exact (ShortComplex.exact_iff_isZero_homology _).mp (ShortComplex.exact_of_iso hsc0.symm h0)
    · exact (ShortComplex.exact_iff_isZero_homology _).mp (ShortComplex.exact_of_iso hsc1.symm h1)
    · exact (ShortComplex.exact_iff_isZero_homology _).mp
        (ShortComplex.exact_of_iso (hscN n).symm (hN n))

private lemma homology_iso_of_shortExact_acyclic_right {D : Type*} [Category* D] [Abelian D]
    {S : ShortComplex (CochainComplex D ℕ)} (hS : S.ShortExact)
    (hR : ∀ i : ℕ, IsZero (S.X₃.homology i)) (i : ℕ) :
    IsZero (S.X₁.homology i) ↔ IsZero (S.X₂.homology i) := by
  cases i with
  | zero =>
    have hMonoF0 : Mono (S.f.f 0) :=
      ((HomologicalComplex.shortExact_iff_degreewise_shortExact S).mp hS 0).mono_f
    have hMonoCyc : Mono (HomologicalComplex.cyclesMap S.f 0) :=
      mono_of_mono_fac (HomologicalComplex.cyclesMap_i S.f 0)
    have hCyc : (ShortComplex.mk (HomologicalComplex.cyclesMap S.f 0)
        (HomologicalComplex.cyclesMap S.g 0) (by
          rw [← HomologicalComplex.cyclesMap_comp, S.zero,
            HomologicalComplex.cyclesMap_zero])).ShortExact := by
      refine
        { exact := ?_
          mono_f := hMonoCyc
          epi_g := ?_ }
      · have := hS.mono_f
        exact HomologicalComplex.cycles_left_exact S hS.exact 0
      · have : IsZero (S.X₃.cycles 0) :=
          (hR 0).of_iso (CochainComplex.isoHomologyπ₀ S.X₃)
        exact this.epi _
    have : IsIso (HomologicalComplex.cyclesMap S.f 0) :=
      hCyc.isIso_f_iff.mpr ((hR 0).of_iso (CochainComplex.isoHomologyπ₀ S.X₃))
    have hComm : HomologicalComplex.homologyMap S.f 0 =
        (CochainComplex.isoHomologyπ₀ S.X₁).inv ≫
          HomologicalComplex.cyclesMap S.f 0 ≫ (CochainComplex.isoHomologyπ₀ S.X₂).hom := by
      rw [← cancel_mono S.X₂.isoHomologyπ₀.inv, assoc, assoc, Iso.hom_inv_id, comp_id,
        CochainComplex.isoHomologyπ₀_inv_naturality]
    have : IsIso (HomologicalComplex.homologyMap S.f 0) := by
      rw [hComm]
      infer_instance
    exact (asIso (HomologicalComplex.homologyMap S.f 0)).isZero_iff
  | succ n =>
    have hij : (ComplexShape.up ℕ).Rel n (n + 1) := rfl
    have hEx1 := hS.homology_exact₁ n (n + 1) hij
    have hEx2 := hS.homology_exact₂ (n + 1)
    have hMono : Mono (HomologicalComplex.homologyMap S.f (n + 1)) :=
      hEx1.mono_g ((hR n).eq_of_src _ _)
    have hEpi : Epi (HomologicalComplex.homologyMap S.f (n + 1)) :=
      hEx2.epi_f ((hR (n + 1)).eq_of_tgt _ _)
    have : IsIso (HomologicalComplex.homologyMap S.f (n + 1)) := isIso_of_mono_of_epi _
    exact (asIso (HomologicalComplex.homologyMap S.f (n + 1))).isZero_iff

private noncomputable def mkChainLeft {D : Type*} [Category* D] [Abelian D]
    {X₀ : D} {Xseq : ℕ → D} (d0 : Xseq 0 ⟶ X₀) (dStep : ∀ n, Xseq (n + 1) ⟶ Xseq n)
    (hd0 : dStep 0 ≫ d0 = 0) (hdStep : ∀ n, dStep (n + 1) ≫ dStep n = 0) :
    ChainComplex D ℕ :=
  ChainComplex.of (fun n ↦ match n with | 0 => X₀ | n + 1 => Xseq n)
    (fun n ↦ match n with | 0 => d0 | n + 1 => dStep n)
    (fun n ↦ match n with | 0 => hd0 | n + 1 => hdStep n)

private lemma mkChainLeft_d_zero {D : Type*} [Category* D] [Abelian D]
    {X₀ : D} {Xseq : ℕ → D} (d0 : Xseq 0 ⟶ X₀) (dStep : ∀ n, Xseq (n + 1) ⟶ Xseq n)
    (hd0 : dStep 0 ≫ d0 = 0) (hdStep : ∀ n, dStep (n + 1) ≫ dStep n = 0) :
    (mkChainLeft d0 dStep hd0 hdStep).d 1 0 = d0 := by
  dsimp [mkChainLeft]
  exact ChainComplex.of_d _ _ 0

private lemma mkChainLeft_d_succ {D : Type*} [Category* D] [Abelian D]
    {X₀ : D} {Xseq : ℕ → D} (d0 : Xseq 0 ⟶ X₀) (dStep : ∀ n, Xseq (n + 1) ⟶ Xseq n)
    (hd0 : dStep 0 ≫ d0 = 0) (hdStep : ∀ n, dStep (n + 1) ≫ dStep n = 0) (n : ℕ) :
    (mkChainLeft d0 dStep hd0 hdStep).d (n + 2) (n + 1) = dStep n := by
  dsimp [mkChainLeft]
  exact ChainComplex.of_d _ _ (n + 1)

private lemma chainLeft_exactAt_iff {D : Type*} [Category* D] [Abelian D]
    {X₀ : D} {Xseq : ℕ → D} (d0 : Xseq 0 ⟶ X₀) (dStep : ∀ n, Xseq (n + 1) ⟶ Xseq n)
    (hd0 : dStep 0 ≫ d0 = 0) (hdStep : ∀ n, dStep (n + 1) ≫ dStep n = 0) :
    (∀ i : ℕ, IsZero ((mkChainLeft d0 dStep hd0 hdStep).homology i)) ↔
      (Epi d0 ∧ (ShortComplex.mk (dStep 0) d0 hd0).Exact ∧
        ∀ n : ℕ, (ShortComplex.mk (dStep (n + 1)) (dStep n) (hdStep n)).Exact) := by
  let K := mkChainLeft d0 dStep hd0 hdStep
  have h00 : K.d 0 0 = 0 := K.shape 0 0 (by simp)
  have h10 : K.d 1 0 = d0 := mkChainLeft_d_zero d0 dStep hd0 hdStep
  have hS : ∀ n : ℕ, K.d (n + 2) (n + 1) = dStep n :=
    mkChainLeft_d_succ d0 dStep hd0 hdStep
  have hsc0 : K.sc 0 ≅ ShortComplex.mk d0 (0 : X₀ ⟶ X₀) comp_zero :=
    (K.isoSc' 1 0 0 (by simp) (by simp)) ≪≫
      ShortComplex.isoMk (Iso.refl (Xseq 0)) (Iso.refl X₀) (Iso.refl X₀)
        ((id_comp d0).trans (h10.symm.trans (comp_id (K.d 1 0)).symm))
        ((id_comp (0 : X₀ ⟶ X₀)).trans (h00.symm.trans (comp_id (K.d 0 0)).symm))
  have hsc1 : K.sc 1 ≅ ShortComplex.mk (dStep 0) d0 hd0 :=
    (K.isoSc' 2 1 0 (by simp) (by simp)) ≪≫
      ShortComplex.isoMk (Iso.refl (Xseq 1)) (Iso.refl (Xseq 0)) (Iso.refl X₀)
        ((id_comp (dStep 0)).trans ((hS 0).symm.trans (comp_id (K.d 2 1)).symm))
        ((id_comp d0).trans (h10.symm.trans (comp_id (K.d 1 0)).symm))
  have hscN : ∀ n : ℕ, K.sc (n + 2) ≅ ShortComplex.mk (dStep (n + 1)) (dStep n) (hdStep n) :=
    fun n ↦ (K.isoSc' (n + 3) (n + 2) (n + 1) (by simp) (by simp)) ≪≫
      ShortComplex.isoMk (Iso.refl (Xseq (n + 2))) (Iso.refl (Xseq (n + 1)))
        (Iso.refl (Xseq n))
        ((id_comp (dStep (n + 1))).trans
          ((hS (n + 1)).symm.trans (comp_id (K.d (n + 3) (n + 2))).symm))
        ((id_comp (dStep n)).trans ((hS n).symm.trans (comp_id (K.d (n + 2) (n + 1))).symm))
  constructor
  · intro h
    refine ⟨?_, ?_, fun n ↦ ?_⟩
    · have h0 : (ShortComplex.mk d0 (0 : X₀ ⟶ X₀) comp_zero).Exact :=
        ShortComplex.exact_of_iso hsc0 ((ShortComplex.exact_iff_isZero_homology _).mpr (h 0))
      exact (ShortComplex.exact_iff_epi _ rfl).mp h0
    · exact ShortComplex.exact_of_iso hsc1 ((ShortComplex.exact_iff_isZero_homology _).mpr (h 1))
    · exact ShortComplex.exact_of_iso (hscN n)
        ((ShortComplex.exact_iff_isZero_homology _).mpr (h (n + 2)))
  · rintro ⟨_, h1, hN⟩ (_ | _ | n)
    · have h0 : (ShortComplex.mk d0 (0 : X₀ ⟶ X₀) comp_zero).Exact :=
        (ShortComplex.exact_iff_epi _ rfl).mpr inferInstance
      exact (ShortComplex.exact_iff_isZero_homology _).mp (ShortComplex.exact_of_iso hsc0.symm h0)
    · exact (ShortComplex.exact_iff_isZero_homology _).mp (ShortComplex.exact_of_iso hsc1.symm h1)
    · exact (ShortComplex.exact_iff_isZero_homology _).mp
        (ShortComplex.exact_of_iso (hscN n).symm (hN n))

private lemma homology_iso_of_shortExact_acyclic_left {D : Type*} [Category* D] [Abelian D]
    {S : ShortComplex (ChainComplex D ℕ)} (hS : S.ShortExact)
    (hL : ∀ i : ℕ, IsZero (S.X₁.homology i)) (i : ℕ) :
    IsZero (S.X₂.homology i) ↔ IsZero (S.X₃.homology i) := by
  cases i with
  | zero =>
    have hEpiOpc : Epi (HomologicalComplex.opcyclesMap S.g 0) := by
      have := hS.epi_g
      have hfac : S.X₂.pOpcycles 0 ≫ HomologicalComplex.opcyclesMap S.g 0 =
          S.g.f 0 ≫ S.X₃.pOpcycles 0 := by simp
      have : Epi (S.X₂.pOpcycles 0 ≫ HomologicalComplex.opcyclesMap S.g 0) := by
        rw [hfac]
        exact epi_comp _ _
      exact epi_of_epi (S.X₂.pOpcycles 0) _
    have hOpc : (ShortComplex.mk (HomologicalComplex.opcyclesMap S.f 0)
        (HomologicalComplex.opcyclesMap S.g 0) (by
          rw [← HomologicalComplex.opcyclesMap_comp, S.zero,
            HomologicalComplex.opcyclesMap_zero])).ShortExact := by
      refine
        { exact := ?_
          mono_f := ?_
          epi_g := hEpiOpc }
      · have := hS.epi_g
        exact HomologicalComplex.opcycles_right_exact S hS.exact 0
      · have : IsZero (S.X₁.opcycles 0) :=
          (hL 0).of_iso (ChainComplex.isoHomologyι₀ S.X₁).symm
        exact this.mono _
    have : IsIso (HomologicalComplex.opcyclesMap S.g 0) :=
      hOpc.isIso_g_iff.mpr ((hL 0).of_iso (ChainComplex.isoHomologyι₀ S.X₁).symm)
    have hComm : HomologicalComplex.homologyMap S.g 0 =
        (ChainComplex.isoHomologyι₀ S.X₂).hom ≫
          HomologicalComplex.opcyclesMap S.g 0 ≫ (ChainComplex.isoHomologyι₀ S.X₃).inv := by
      rw [← cancel_mono S.X₃.isoHomologyι₀.hom, assoc, assoc, Iso.inv_hom_id, comp_id]
      change HomologicalComplex.homologyMap S.g 0 ≫ S.X₃.homologyι 0 =
        S.X₂.homologyι 0 ≫ HomologicalComplex.opcyclesMap S.g 0
      simp
    have : IsIso (HomologicalComplex.homologyMap S.g 0) := by
      rw [hComm]
      infer_instance
    exact (asIso (HomologicalComplex.homologyMap S.g 0)).isZero_iff
  | succ n =>
    have hij : (ComplexShape.down ℕ).Rel (n + 1) n := rfl
    have hEx2 := hS.homology_exact₂ (n + 1)
    have hEx3 := hS.homology_exact₃ (n + 1) n hij
    have hMono : Mono (HomologicalComplex.homologyMap S.g (n + 1)) :=
      hEx2.mono_g ((hL (n + 1)).eq_of_src _ _)
    have hEpi : Epi (HomologicalComplex.homologyMap S.g (n + 1)) :=
      hEx3.epi_f ((hL n).eq_of_tgt _ _)
    have : IsIso (HomologicalComplex.homologyMap S.g (n + 1)) := isIso_of_mono_of_epi _
    exact (asIso (HomologicalComplex.homologyMap S.g (n + 1))).isZero_iff

private noncomputable def biprodInrFstSplitting {D : Type*} [Category* D] [Preadditive D]
    [HasBinaryBiproducts D] (Z X : D) :
    (ShortComplex.mk (biprod.inr : X ⟶ Z ⊞ X) (biprod.fst : Z ⊞ X ⟶ Z)
      biprod.inr_fst).Splitting where
  r := biprod.snd
  s := biprod.inl
  s_g := biprod.inl_fst
  f_r := biprod.inr_snd
  id := by rw [← biprod.total, add_comm]

private noncomputable def isoKernelOfMonoExact {D : Type*} [Category* D] [Abelian D]
    {X Y Z : D} (f : X ⟶ Y) (g : Y ⟶ Z) (hfg : f ≫ g = 0)
    [Mono f] (hEx : (ShortComplex.mk f g hfg).Exact) : X ≅ kernel g where
  hom := kernel.lift g f hfg
  inv := hEx.fIsKernel.lift (KernelFork.ofι (kernel.ι g) (kernel.condition g))
  hom_inv_id := by
    have hfac : hEx.fIsKernel.lift (KernelFork.ofι (kernel.ι g) (kernel.condition g)) ≫ f =
        kernel.ι g := Fork.IsLimit.lift_ι hEx.fIsKernel
    rw [← cancel_mono f, assoc, hfac, kernel.lift_ι, id_comp]
  inv_hom_id := by
    have hfac : hEx.fIsKernel.lift (KernelFork.ofι (kernel.ι g) (kernel.condition g)) ≫ f =
        kernel.ι g := Fork.IsLimit.lift_ι hEx.fIsKernel
    rw [← cancel_mono (kernel.ι g), assoc, kernel.lift_ι, hfac, id_comp]

private noncomputable def isoCokernelOfEpiExact {D : Type*} [Category* D] [Abelian D]
    {X Y Z : D} (f : X ⟶ Y) (g : Y ⟶ Z) (hfg : f ≫ g = 0)
    [Epi g] (hEx : (ShortComplex.mk f g hfg).Exact) : cokernel f ≅ Z where
  hom := cokernel.desc f g hfg
  inv := hEx.gIsCokernel.desc (CokernelCofork.ofπ (cokernel.π f) (cokernel.condition f))
  hom_inv_id := by
    have hfac : g ≫ hEx.gIsCokernel.desc
        (CokernelCofork.ofπ (cokernel.π f) (cokernel.condition f)) = cokernel.π f :=
      Cofork.IsColimit.π_desc hEx.gIsCokernel
    rw [← cancel_epi (cokernel.π f), cokernel.π_desc_assoc, hfac, comp_id]
  inv_hom_id := by
    have hfac : g ≫ hEx.gIsCokernel.desc
        (CokernelCofork.ofπ (cokernel.π f) (cokernel.condition f)) = cokernel.π f :=
      Cofork.IsColimit.π_desc hEx.gIsCokernel
    rw [← cancel_epi g, ← assoc, hfac, cokernel.π_desc, comp_id]

/-- **Peng–Zhu–Huang complex horseshoe lemma (1)**: given a short exact sequence
`0 ⟶ X ⟶ Y ⟶ Z ⟶ 0`, a right complex `0 ⟶ X ⟶ X₀ ⟶ X₁ ⟶ ⋯`, and a right exact sequence
`0 ⟶ Z ⟶ Z₀ ⟶ Z₁ ⟶ ⋯` such that `Ext¹(ker(Zₙ ⟶ Zₙ₊₁), Xₙ) = 0` for all `n`, there exist
maps assembling `0 ⟶ Y ⟶ Z₀ ⊕ X₀ ⟶ Z₁ ⊕ X₁ ⟶ ⋯` into a commutative diagram with split exact
rows whose middle column is exact if and only if the left column is exact. -/
theorem horseshoe_complex_right {D : Type u} [Category.{v} D] [Abelian D] [HasExt.{w} D]
    {S : ShortComplex D} (hS : S.ShortExact)
    {Xseq : ℕ → D} (a : S.X₁ ⟶ Xseq 0) (aStep : ∀ n : ℕ, Xseq n ⟶ Xseq (n + 1))
    (ha : a ≫ aStep 0 = 0) (haStep : ∀ n : ℕ, aStep n ≫ aStep (n + 1) = 0)
    {Zseq : ℕ → D} (b : S.X₃ ⟶ Zseq 0) (bStep : ∀ n : ℕ, Zseq n ⟶ Zseq (n + 1))
    (hb : b ≫ bStep 0 = 0) (hbStep : ∀ n : ℕ, bStep n ≫ bStep (n + 1) = 0)
    [Mono b] (hbExact0 : (ShortComplex.mk b (bStep 0) hb).Exact)
    (hbExact : ∀ n : ℕ, (ShortComplex.mk (bStep n) (bStep (n + 1)) (hbStep n)).Exact)
    (hExt : ∀ n : ℕ, IsExtOrthogonal.{w} (kernel (bStep n)) (Xseq n) 1) :
    ∃ (c : S.X₂ ⟶ Zseq 0 ⊞ Xseq 0)
      (cStep : ∀ n : ℕ, Zseq n ⊞ Xseq n ⟶ Zseq (n + 1) ⊞ Xseq (n + 1))
      (hc : c ≫ cStep 0 = 0) (hcStep : ∀ n : ℕ, cStep n ≫ cStep (n + 1) = 0),
      S.f ≫ c = a ≫ biprod.inr ∧
      c ≫ biprod.fst = S.g ≫ b ∧
      (∀ n : ℕ, biprod.inr ≫ cStep n = aStep n ≫ biprod.inr) ∧
      (∀ n : ℕ, cStep n ≫ biprod.fst = biprod.fst ≫ bStep n) ∧
      ((Mono c ∧ (ShortComplex.mk c (cStep 0) hc).Exact ∧
          ∀ n : ℕ, (ShortComplex.mk (cStep n) (cStep (n + 1)) (hcStep n)).Exact) ↔
        (Mono a ∧ (ShortComplex.mk a (aStep 0) ha).Exact ∧
          ∀ n : ℕ, (ShortComplex.mk (aStep n) (aStep (n + 1)) (haStep n)).Exact)) := by
  let eK0 : S.X₃ ≅ kernel (bStep 0) := isoKernelOfMonoExact b (bStep 0) hb hbExact0
  have heK0 : eK0.hom ≫ kernel.ι (bStep 0) = b := kernel.lift_ι (bStep 0) b hb
  have hExt0 : IsExtOrthogonal.{w} S.X₃ (Xseq 0) 1 :=
    fun e ↦ ext_eq_zero_of_iso eK0 (fun e' ↦ hExt 0 e') e
  obtain ⟨φ, hφ⟩ := hS.exists_f_comp_eq_of_ext_eq_zero hExt0 a
  have hk0_cond : S.f ≫ (-(φ ≫ aStep 0)) = 0 := by
    rw [Preadditive.comp_neg, reassoc_of% hφ, ha, neg_zero]
  let k0 : S.X₃ ⟶ Xseq 1 :=
    hS.gIsCokernel.desc (CokernelCofork.ofπ (-(φ ≫ aStep 0)) hk0_cond)
  have hk0_spec : S.g ≫ k0 = -(φ ≫ aStep 0) :=
    Cofork.IsColimit.π_desc hS.gIsCokernel
  let u0 : kernel (bStep 0) ⟶ Xseq 1 := eK0.inv ≫ k0
  have hk0_a : k0 ≫ aStep 1 = 0 := by
    have := hS.epi_g
    rw [← cancel_epi S.g, comp_zero, ← assoc, hk0_spec, Preadditive.neg_comp, assoc,
      haStep 0, comp_zero, neg_zero]
  have hu0 : u0 ≫ aStep 1 = 0 := by
    dsimp [u0]
    rw [assoc, hk0_a, comp_zero]
  let built := buildHorseRight aStep haStep bStep hbStep hbExact hExt ⟨u0, hu0⟩
  let h : ∀ n : ℕ, Zseq n ⟶ Xseq (n + 1) := fun n ↦ (built n).2.val
  let c : S.X₂ ⟶ Zseq 0 ⊞ Xseq 0 := biprod.lift (S.g ≫ b) φ
  let cStep : ∀ n : ℕ, Zseq n ⊞ Xseq n ⟶ Zseq (n + 1) ⊞ Xseq (n + 1) :=
    fun n ↦ biprod.desc (bStep n ≫ biprod.inl + h n ≫ biprod.inr) (aStep n ≫ biprod.inr)
  have hb0_h0 : b ≫ h 0 = k0 := by
    calc b ≫ h 0 = eK0.hom ≫ kernel.ι (bStep 0) ≫ h 0 := by rw [← assoc, heK0]
      _ = eK0.hom ≫ u0 := by rw [(built 0).2.property]; rfl
      _ = k0 := by dsimp [u0]; rw [← assoc, eK0.hom_inv_id, id_comp]
  have hc : c ≫ cStep 0 = 0 := by
    dsimp [c, cStep]
    rw [biprod.lift_desc, assoc, comp_add, comp_add, ← assoc b (bStep 0) _, hb, zero_comp,
      comp_zero]
    simp only [zero_add]
    rw [← assoc b (h 0) _, hb0_h0, ← assoc S.g k0, hk0_spec, Preadditive.neg_comp,
      ← assoc φ (aStep 0) biprod.inr, neg_add_cancel]
  have hcStep : ∀ n : ℕ, cStep n ≫ cStep (n + 1) = 0 := fun n ↦ by
    apply biprod.hom_ext'
    · dsimp [cStep]
      rw [biprod.inl_desc_assoc, add_comp, assoc, assoc, biprod.inl_desc, biprod.inr_desc,
        comp_add, ← assoc (bStep n) (bStep (n + 1)) _, hbStep n, zero_comp, zero_add]
      have hspec : kernel.ι (bStep (n + 1)) ≫ h (n + 1) = (built (n + 1)).1.u :=
        (built (n + 1)).2.property
      have hb_h : bStep n ≫ h (n + 1) = -(h n ≫ aStep (n + 1)) := by
        let hSn := kernel_shortExact_of_exact (bStep n) (bStep (n + 1)) (hbStep n) (hbExact n)
        have hlift : kernel.lift (bStep (n + 1)) (bStep n) (hbStep n) ≫
            kernel.ι (bStep (n + 1)) = bStep n := kernel.lift_ι _ _ _
        calc bStep n ≫ h (n + 1)
          _ = kernel.lift (bStep (n + 1)) (bStep n) (hbStep n) ≫
                kernel.ι (bStep (n + 1)) ≫ h (n + 1) := by rw [← assoc, hlift]
          _ = kernel.lift (bStep (n + 1)) (bStep n) (hbStep n) ≫
                (built (n + 1)).1.u := by rw [hspec]
          _ = -(h n ≫ aStep (n + 1)) := Cofork.IsColimit.π_desc hSn.gIsCokernel
      rw [← assoc (bStep n) (h (n + 1)) _, hb_h, Preadditive.neg_comp,
        ← assoc (h n) (aStep (n + 1)) biprod.inr, neg_add_cancel]
      exact comp_zero.symm
    · dsimp [cStep]
      rw [biprod.inr_desc_assoc, assoc, biprod.inr_desc, ← assoc, haStep n, zero_comp, comp_zero]
  have hfc : S.f ≫ c = a ≫ biprod.inr := by
    apply biprod.hom_ext
    · simp [c]
    · simp [c, hφ]
  have hcb : c ≫ biprod.fst = S.g ≫ b := by simp [c]
  have hcInr : ∀ n : ℕ, biprod.inr ≫ cStep n = aStep n ≫ biprod.inr := fun n ↦ by simp [cStep]
  have hcFst : ∀ n : ℕ, cStep n ≫ biprod.fst = biprod.fst ≫ bStep n := fun n ↦ by
    apply biprod.hom_ext'
    · dsimp [cStep]
      rw [← assoc, biprod.inl_desc, add_comp, assoc, assoc, biprod.inl_fst, biprod.inr_fst,
        comp_id, comp_zero, add_zero, ← assoc, biprod.inl_fst, id_comp]
    · dsimp [cStep]
      rw [← assoc, biprod.inr_desc, assoc, biprod.inr_fst, comp_zero, ← assoc, biprod.inr_fst,
        zero_comp]
  refine ⟨c, cStep, hc, hcStep, hfc, hcb, hcInr, hcFst, ?_⟩
  · let KL := mkCochainRight (Xseq := Xseq) a aStep ha haStep
    let KM := mkCochainRight (Xseq := fun n ↦ Zseq n ⊞ Xseq n) c cStep hc hcStep
    let KR := mkCochainRight (Xseq := Zseq) b bStep hb hbStep
    let fMap : KL ⟶ KM := CochainComplex.ofHom
      (fun n ↦ match n with | 0 => S.f | _ + 1 => biprod.inr)
      (fun n ↦ by
        cases n with
        | zero =>
          have hL : KL.d 0 1 = a := mkCochainRight_d_zero (Xseq := Xseq) a aStep ha haStep
          have hM : KM.d 0 1 = c :=
            mkCochainRight_d_zero (Xseq := fun n ↦ Zseq n ⊞ Xseq n) c cStep hc hcStep
          change KL.d 0 1 ≫ biprod.inr = S.f ≫ KM.d 0 1
          rw [hL, hM]
          exact hfc.symm
        | succ n =>
          have hL : KL.d (n + 1) (n + 1 + 1) = aStep n :=
            mkCochainRight_d_succ (Xseq := Xseq) a aStep ha haStep n
          have hM : KM.d (n + 1) (n + 1 + 1) = cStep n :=
            mkCochainRight_d_succ (Xseq := fun n ↦ Zseq n ⊞ Xseq n) c cStep hc hcStep n
          change KL.d (n + 1) (n + 1 + 1) ≫ biprod.inr =
            biprod.inr ≫ KM.d (n + 1) (n + 1 + 1)
          rw [hL, hM]
          exact (hcInr n).symm)
    let gMap : KM ⟶ KR := CochainComplex.ofHom
      (fun n ↦ match n with | 0 => S.g | _ + 1 => biprod.fst)
      (fun n ↦ by
        cases n with
        | zero =>
          have hM : KM.d 0 1 = c :=
            mkCochainRight_d_zero (Xseq := fun n ↦ Zseq n ⊞ Xseq n) c cStep hc hcStep
          have hR : KR.d 0 1 = b := mkCochainRight_d_zero (Xseq := Zseq) b bStep hb hbStep
          change KM.d 0 1 ≫ biprod.fst = S.g ≫ KR.d 0 1
          rw [hM, hR]
          exact hcb
        | succ n =>
          have hM : KM.d (n + 1) (n + 1 + 1) = cStep n :=
            mkCochainRight_d_succ (Xseq := fun n ↦ Zseq n ⊞ Xseq n) c cStep hc hcStep n
          have hR : KR.d (n + 1) (n + 1 + 1) = bStep n :=
            mkCochainRight_d_succ (Xseq := Zseq) b bStep hb hbStep n
          change KM.d (n + 1) (n + 1 + 1) ≫ biprod.fst =
            biprod.fst ≫ KR.d (n + 1) (n + 1 + 1)
          rw [hM, hR]
          exact hcFst n)
    have hfg : fMap ≫ gMap = 0 := by
      ext n
      cases n with
      | zero => exact S.zero
      | succ n => exact biprod.inr_fst
    let SComp : ShortComplex (CochainComplex D ℕ) := ShortComplex.mk fMap gMap hfg
    have hSComp : SComp.ShortExact := by
      refine HomologicalComplex.shortExact_of_degreewise_shortExact SComp fun n ↦ ?_
      cases n with
      | zero => exact hS
      | succ n => exact (biprodInrFstSplitting (Zseq n) (Xseq n)).shortExact
    have hKR : ∀ i : ℕ, IsZero (KR.homology i) :=
      (cochainRight_exactAt_iff (Xseq := Zseq) b bStep hb hbStep).mpr
        ⟨inferInstance, hbExact0, hbExact⟩
    have hEquiv : (∀ i : ℕ, IsZero (KM.homology i)) ↔ (∀ i : ℕ, IsZero (KL.homology i)) :=
      forall_congr' fun i ↦ (homology_iso_of_shortExact_acyclic_right hSComp hKR i).symm
    exact (cochainRight_exactAt_iff (Xseq := fun n ↦ Zseq n ⊞ Xseq n) c cStep hc hcStep).symm.trans
      (hEquiv.trans (cochainRight_exactAt_iff (Xseq := Xseq) a aStep ha haStep))

/-- **Peng–Zhu–Huang complex horseshoe lemma (2)**: given a short exact sequence
`0 ⟶ X ⟶ Y ⟶ Z ⟶ 0`, a left exact sequence `⋯ ⟶ X₁ ⟶ X₀ ⟶ X ⟶ 0`, and a left complex
`⋯ ⟶ Z₁ ⟶ Z₀ ⟶ Z ⟶ 0` such that `Ext¹(Zₙ, cokernel(Xₙ₊₁ ⟶ Xₙ)) = 0` for all `n` (where
`cokernel(X₁ ⟶ X₀) ≅ X` and `cokernel(Xₙ₊₂ ⟶ Xₙ₊₁) ≅ Im(Xₙ₊₁ ⟶ Xₙ)`), there exist maps
assembling `⋯ ⟶ Z₁ ⊕ X₁ ⟶ Z₀ ⊕ X₀ ⟶ Y ⟶ 0` into a commutative diagram with split exact rows
whose middle column is exact if and only if the right column is exact. -/
theorem horseshoe_complex_left {D : Type u} [Category.{v} D] [Abelian D] [HasExt.{w} D]
    {S : ShortComplex D} (hS : S.ShortExact)
    {Xseq : ℕ → D} (a : Xseq 0 ⟶ S.X₁) (aStep : ∀ n : ℕ, Xseq (n + 1) ⟶ Xseq n)
    (ha : aStep 0 ≫ a = 0) (haStep : ∀ n : ℕ, aStep (n + 1) ≫ aStep n = 0)
    [Epi a] (haExact0 : (ShortComplex.mk (aStep 0) a ha).Exact)
    (haExact : ∀ n : ℕ, (ShortComplex.mk (aStep (n + 1)) (aStep n) (haStep n)).Exact)
    {Zseq : ℕ → D} (b : Zseq 0 ⟶ S.X₃) (bStep : ∀ n : ℕ, Zseq (n + 1) ⟶ Zseq n)
    (hb : bStep 0 ≫ b = 0) (hbStep : ∀ n : ℕ, bStep (n + 1) ≫ bStep n = 0)
    (hExt : ∀ n : ℕ, IsExtOrthogonal.{w} (Zseq n) (cokernel (aStep n)) 1) :
    ∃ (c : Zseq 0 ⊞ Xseq 0 ⟶ S.X₂)
      (cStep : ∀ n : ℕ, Zseq (n + 1) ⊞ Xseq (n + 1) ⟶ Zseq n ⊞ Xseq n)
      (hc : cStep 0 ≫ c = 0) (hcStep : ∀ n : ℕ, cStep (n + 1) ≫ cStep n = 0),
      biprod.inr ≫ c = a ≫ S.f ∧
      c ≫ S.g = biprod.fst ≫ b ∧
      (∀ n : ℕ, biprod.inr ≫ cStep n = aStep n ≫ biprod.inr) ∧
      (∀ n : ℕ, cStep n ≫ biprod.fst = biprod.fst ≫ bStep n) ∧
      ((Epi c ∧ (ShortComplex.mk (cStep 0) c hc).Exact ∧
          ∀ n : ℕ, (ShortComplex.mk (cStep (n + 1)) (cStep n) (hcStep n)).Exact) ↔
        (Epi b ∧ (ShortComplex.mk (bStep 0) b hb).Exact ∧
          ∀ n : ℕ, (ShortComplex.mk (bStep (n + 1)) (bStep n) (hbStep n)).Exact)) := by
  let eC0 : cokernel (aStep 0) ≅ S.X₁ := isoCokernelOfEpiExact (aStep 0) a ha haExact0
  have heC0 : cokernel.π (aStep 0) ≫ eC0.hom = a := cokernel.π_desc (aStep 0) a ha
  have hExt0 : IsExtOrthogonal.{w} (Zseq 0) S.X₁ 1 := by
    intro e
    exact (extAddEquivOfIso (Iso.refl (Zseq 0)) eC0.symm 1).map_eq_zero_iff.mp (hExt 0 _)
  obtain ⟨φ, hφ⟩ := exists_comp_g_eq_of_ext_eq_zero hS hExt0 b
  have hk0_cond : (-(bStep 0 ≫ φ)) ≫ S.g = 0 := by
    rw [Preadditive.neg_comp, assoc, hφ, hb, neg_zero]
  let k0 : Zseq 1 ⟶ S.X₁ :=
    hS.fIsKernel.lift (KernelFork.ofι (-(bStep 0 ≫ φ)) hk0_cond)
  have hk0_spec : k0 ≫ S.f = -(bStep 0 ≫ φ) :=
    Fork.IsLimit.lift_ι hS.fIsKernel
  let u0 : Zseq 1 ⟶ cokernel (aStep 0) := k0 ≫ eC0.inv
  have hk0_b : bStep 1 ≫ k0 = 0 := by
    have := hS.mono_f
    rw [← cancel_mono S.f, zero_comp, assoc, hk0_spec, Preadditive.comp_neg, ← assoc, hbStep 0,
      zero_comp, neg_zero]
  have hu0 : bStep 1 ≫ u0 = 0 := by
    dsimp [u0]
    rw [← assoc, hk0_b, zero_comp]
  let built := buildHorseLeft aStep haStep haExact bStep hbStep hExt ⟨u0, hu0⟩
  let h : ∀ n : ℕ, Zseq (n + 1) ⟶ Xseq n := fun n ↦ (built n).2.val
  let c : Zseq 0 ⊞ Xseq 0 ⟶ S.X₂ := biprod.desc φ (a ≫ S.f)
  let cStep : ∀ n : ℕ, Zseq (n + 1) ⊞ Xseq (n + 1) ⟶ Zseq n ⊞ Xseq n :=
    fun n ↦ biprod.desc (bStep n ≫ biprod.inl + h n ≫ biprod.inr) (aStep n ≫ biprod.inr)
  have hh0_a : h 0 ≫ a = k0 := by
    calc h 0 ≫ a = h 0 ≫ cokernel.π (aStep 0) ≫ eC0.hom := by rw [heC0]
      _ = u0 ≫ eC0.hom := by rw [← assoc, (built 0).2.property]; rfl
      _ = k0 := by dsimp [u0]; rw [assoc, eC0.inv_hom_id, comp_id]
  have hc : cStep 0 ≫ c = 0 := by
    apply biprod.hom_ext'
    · dsimp [cStep, c]
      rw [biprod.inl_desc_assoc, add_comp, assoc, assoc, biprod.inl_desc, biprod.inr_desc,
        ← assoc (h 0) a S.f, hh0_a, hk0_spec, add_neg_cancel, comp_zero]
    · dsimp [cStep, c]
      rw [biprod.inr_desc_assoc, assoc, biprod.inr_desc, ← assoc, ha, zero_comp, comp_zero]
  have hcStep : ∀ n : ℕ, cStep (n + 1) ≫ cStep n = 0 := fun n ↦ by
    apply biprod.hom_ext'
    · dsimp [cStep]
      rw [biprod.inl_desc_assoc, add_comp, assoc, assoc, biprod.inl_desc, biprod.inr_desc,
        comp_add, ← assoc (bStep (n + 1)) (bStep n) _, hbStep n, zero_comp, zero_add]
      have hspec : h (n + 1) ≫ cokernel.π (aStep (n + 1)) = (built (n + 1)).1.u :=
        (built (n + 1)).2.property
      have hh_a : h (n + 1) ≫ aStep n = -(bStep (n + 1) ≫ h n) := by
        let hSn := cokernel_shortExact_of_exact (aStep (n + 1)) (aStep n) (haStep n) (haExact n)
        have hdesc : cokernel.π (aStep (n + 1)) ≫
            cokernel.desc (aStep (n + 1)) (aStep n) (haStep n) = aStep n :=
          cokernel.π_desc _ _ _
        calc h (n + 1) ≫ aStep n
          _ = (h (n + 1) ≫ cokernel.π (aStep (n + 1))) ≫
                cokernel.desc (aStep (n + 1)) (aStep n) (haStep n) := by rw [assoc, hdesc]
          _ = (built (n + 1)).1.u ≫
                cokernel.desc (aStep (n + 1)) (aStep n) (haStep n) := by rw [hspec]
          _ = -(bStep (n + 1) ≫ h n) := Fork.IsLimit.lift_ι hSn.fIsKernel
      rw [← assoc (h (n + 1)) (aStep n) _, hh_a, Preadditive.neg_comp, assoc, add_neg_cancel]
      exact comp_zero.symm
    · dsimp [cStep]
      rw [biprod.inr_desc_assoc, assoc, biprod.inr_desc, ← assoc, haStep n, zero_comp, comp_zero]
  have hfc : biprod.inr ≫ c = a ≫ S.f := by simp [c]
  have hcb : c ≫ S.g = biprod.fst ≫ b := by
    apply biprod.hom_ext'
    · simp [c, hφ]
    · simp [c]
  have hcInr : ∀ n : ℕ, biprod.inr ≫ cStep n = aStep n ≫ biprod.inr := fun n ↦ by simp [cStep]
  have hcFst : ∀ n : ℕ, cStep n ≫ biprod.fst = biprod.fst ≫ bStep n := fun n ↦ by
    apply biprod.hom_ext'
    · dsimp [cStep]
      rw [← assoc, biprod.inl_desc, add_comp, assoc, assoc, biprod.inl_fst, biprod.inr_fst,
        comp_id, comp_zero, add_zero, ← assoc, biprod.inl_fst, id_comp]
    · dsimp [cStep]
      rw [← assoc, biprod.inr_desc, assoc, biprod.inr_fst, comp_zero, ← assoc, biprod.inr_fst,
        zero_comp]
  refine ⟨c, cStep, hc, hcStep, hfc, hcb, hcInr, hcFst, ?_⟩
  · let KL := mkChainLeft (Xseq := Xseq) a aStep ha haStep
    let KM := mkChainLeft (Xseq := fun n ↦ Zseq n ⊞ Xseq n) c cStep hc hcStep
    let KR := mkChainLeft (Xseq := Zseq) b bStep hb hbStep
    let fMap : KL ⟶ KM := ChainComplex.ofHom
      (fun n ↦ match n with | 0 => S.f | _ + 1 => biprod.inr)
      (fun n ↦ by
        cases n with
        | zero =>
          have hL : KL.d 1 0 = a := mkChainLeft_d_zero (Xseq := Xseq) a aStep ha haStep
          have hM : KM.d 1 0 = c :=
            mkChainLeft_d_zero (Xseq := fun n ↦ Zseq n ⊞ Xseq n) c cStep hc hcStep
          change biprod.inr ≫ KM.d 1 0 = KL.d 1 0 ≫ S.f
          rw [hL, hM]
          exact hfc
        | succ n =>
          have hL : KL.d (n + 1 + 1) (n + 1) = aStep n :=
            mkChainLeft_d_succ (Xseq := Xseq) a aStep ha haStep n
          have hM : KM.d (n + 1 + 1) (n + 1) = cStep n :=
            mkChainLeft_d_succ (Xseq := fun n ↦ Zseq n ⊞ Xseq n) c cStep hc hcStep n
          change biprod.inr ≫ KM.d (n + 1 + 1) (n + 1) =
            KL.d (n + 1 + 1) (n + 1) ≫ biprod.inr
          rw [hL, hM]
          exact hcInr n)
    let gMap : KM ⟶ KR := ChainComplex.ofHom
      (fun n ↦ match n with | 0 => S.g | _ + 1 => biprod.fst)
      (fun n ↦ by
        cases n with
        | zero =>
          have hM : KM.d 1 0 = c :=
            mkChainLeft_d_zero (Xseq := fun n ↦ Zseq n ⊞ Xseq n) c cStep hc hcStep
          have hR : KR.d 1 0 = b := mkChainLeft_d_zero (Xseq := Zseq) b bStep hb hbStep
          change biprod.fst ≫ KR.d 1 0 = KM.d 1 0 ≫ S.g
          rw [hM, hR]
          exact hcb.symm
        | succ n =>
          have hM : KM.d (n + 1 + 1) (n + 1) = cStep n :=
            mkChainLeft_d_succ (Xseq := fun n ↦ Zseq n ⊞ Xseq n) c cStep hc hcStep n
          have hR : KR.d (n + 1 + 1) (n + 1) = bStep n :=
            mkChainLeft_d_succ (Xseq := Zseq) b bStep hb hbStep n
          change biprod.fst ≫ KR.d (n + 1 + 1) (n + 1) =
            KM.d (n + 1 + 1) (n + 1) ≫ biprod.fst
          rw [hM, hR]
          exact (hcFst n).symm)
    have hfg : fMap ≫ gMap = 0 := by
      ext n
      cases n with
      | zero => exact S.zero
      | succ n => exact biprod.inr_fst
    let SComp : ShortComplex (ChainComplex D ℕ) := ShortComplex.mk fMap gMap hfg
    have hSComp : SComp.ShortExact := by
      refine HomologicalComplex.shortExact_of_degreewise_shortExact SComp fun n ↦ ?_
      cases n with
      | zero => exact hS
      | succ n => exact (biprodInrFstSplitting (Zseq n) (Xseq n)).shortExact
    have hKL : ∀ i : ℕ, IsZero (KL.homology i) :=
      (chainLeft_exactAt_iff (Xseq := Xseq) a aStep ha haStep).mpr
        ⟨inferInstance, haExact0, haExact⟩
    have hEquiv : (∀ i : ℕ, IsZero (KM.homology i)) ↔ (∀ i : ℕ, IsZero (KR.homology i)) :=
      forall_congr' fun i ↦ homology_iso_of_shortExact_acyclic_left hSComp hKL i
    exact (chainLeft_exactAt_iff (Xseq := fun n ↦ Zseq n ⊞ Xseq n) c cStep hc hcStep).symm.trans
      (hEquiv.trans (chainLeft_exactAt_iff (Xseq := Zseq) b bStep hb hbStep))

/-- Variant of `horseshoe_complex_left` phrased directly in terms of `S.X₁` (for `n = 0`) and
`Abelian.image (aStep n)` (for `n + 1`). -/
theorem horseshoe_complex_left_of_image {D : Type u} [Category.{v} D] [Abelian D] [HasExt.{w} D]
    {S : ShortComplex D} (hS : S.ShortExact)
    {Xseq : ℕ → D} (a : Xseq 0 ⟶ S.X₁) (aStep : ∀ n : ℕ, Xseq (n + 1) ⟶ Xseq n)
    (ha : aStep 0 ≫ a = 0) (haStep : ∀ n : ℕ, aStep (n + 1) ≫ aStep n = 0)
    [Epi a] (haExact0 : (ShortComplex.mk (aStep 0) a ha).Exact)
    (haExact : ∀ n : ℕ, (ShortComplex.mk (aStep (n + 1)) (aStep n) (haStep n)).Exact)
    {Zseq : ℕ → D} (b : Zseq 0 ⟶ S.X₃) (bStep : ∀ n : ℕ, Zseq (n + 1) ⟶ Zseq n)
    (hb : bStep 0 ≫ b = 0) (hbStep : ∀ n : ℕ, bStep (n + 1) ≫ bStep n = 0)
    (hExt0 : IsExtOrthogonal.{w} (Zseq 0) S.X₁ 1)
    (hExt : ∀ n : ℕ, IsExtOrthogonal.{w} (Zseq (n + 1)) (Abelian.image (aStep n)) 1) :
    ∃ (c : Zseq 0 ⊞ Xseq 0 ⟶ S.X₂)
      (cStep : ∀ n : ℕ, Zseq (n + 1) ⊞ Xseq (n + 1) ⟶ Zseq n ⊞ Xseq n)
      (hc : cStep 0 ≫ c = 0) (hcStep : ∀ n : ℕ, cStep (n + 1) ≫ cStep n = 0),
      biprod.inr ≫ c = a ≫ S.f ∧
      c ≫ S.g = biprod.fst ≫ b ∧
      (∀ n : ℕ, biprod.inr ≫ cStep n = aStep n ≫ biprod.inr) ∧
      (∀ n : ℕ, cStep n ≫ biprod.fst = biprod.fst ≫ bStep n) ∧
      ((Epi c ∧ (ShortComplex.mk (cStep 0) c hc).Exact ∧
          ∀ n : ℕ, (ShortComplex.mk (cStep (n + 1)) (cStep n) (hcStep n)).Exact) ↔
        (Epi b ∧ (ShortComplex.mk (bStep 0) b hb).Exact ∧
          ∀ n : ℕ, (ShortComplex.mk (bStep (n + 1)) (bStep n) (hbStep n)).Exact)) := by
  refine horseshoe_complex_left hS a aStep ha haStep haExact0 haExact b bStep hb hbStep ?_
  intro n e
  cases n with
  | zero =>
    let eC0 : cokernel (aStep 0) ≅ S.X₁ := isoCokernelOfEpiExact (aStep 0) a ha haExact0
    exact (extAddEquivOfIso (Iso.refl (Zseq 0)) eC0 1).injective
      (by rw [map_zero]; exact hExt0 _)
  | succ k =>
    let d := cokernel.desc (aStep (k + 1)) (aStep k) (haStep k)
    have : Mono d := (haExact k).mono_cokernelDesc
    have hcond : aStep (k + 1) ≫ Abelian.factorThruImage (aStep k) = 0 := by
      rw [← cancel_mono (Abelian.image.ι (aStep k)), assoc, Abelian.image.fac,
        haStep k, zero_comp]
    let toIm : cokernel (aStep (k + 1)) ⟶ Abelian.image (aStep k) :=
      cokernel.desc (aStep (k + 1)) (Abelian.factorThruImage (aStep k)) hcond
    have hfac : toIm ≫ Abelian.image.ι (aStep k) = d := by
      apply coequalizer.hom_ext
      simp [toIm, d]
    have hMonoToIm : Mono toIm := mono_of_mono_fac hfac
    have hEpiToIm : Epi toIm := epi_of_epi_fac (cokernel.π_desc _ _ _)
    have : IsIso toIm := isIso_of_mono_of_epi toIm
    exact (extAddEquivOfIso (Iso.refl (Zseq (k + 1))) (asIso toIm) 1).injective
      (by rw [map_zero]; exact hExt k _)

end Horseshoe

end CategoryTheory.Abelian
