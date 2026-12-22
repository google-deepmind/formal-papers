module

public import PaperLib.AlgebraicGeometry.HilbertScheme.SubmoduleIdeal
public import Mathlib.AlgebraicGeometry.Morphisms.FlatRank
public import Mathlib.AlgebraicGeometry.Morphisms.Proper
public import TauCeti.AlgebraicGeometry.Grassmannian.IdealLocus
public import TauCeti.AlgebraicGeometry.Grassmannian.UniversalQuotient
public import TauCeti.LinearAlgebra.Determinant.Projective.Basic
public import TauCeti.LinearAlgebra.Determinant.Projective.Operations
public import TauCeti.LinearAlgebra.Determinant.Projective.TensorProduct

import PaperLib.AlgebraicGeometry.Grassmannian.ProjectiveSpace.Duality
import PaperLib.AlgebraicGeometry.Grassmannian.ProjectiveSpace.ExtremeRank
import PaperLib.AlgebraicGeometry.Grassmannian.ProjectiveSpace.RankOne
import Mathlib.RingTheory.Finiteness.ModuleFinitePresentation
import TauCeti.AlgebraicGeometry.Grassmannian.Proper
import TauCeti.AlgebraicGeometry.IdealSheaf.OfIdealTop
import TauCeti.LinearAlgebra.Determinant.ConstantRank

/-!
# The Affine Hilbert Scheme of Points, Universal Family, and Extreme Ranks

For a commutative `R`-algebra `S` in the same universe and `k : ℕ`, gluing
`Module.Grassmannian.hilbIdealLocus` across affine opens of `Module.Grassmannian.scheme R S k` cuts
out the **affine Hilbert scheme of `k` points** `Module.Grassmannian.hilbScheme R S k`.

1. **Representability, separatedness, and properness**: `schemeHilbIdealLocus R S k` cuts out
   `hilbScheme R S k` via `hilbToGrassmannian R S k` over `hilbToSpec R S k`, representing
   ideal-locus points (`schemeHilbIdealLocusHomEquiv`) and ideals `I ⊆ A ⊗[R] S` of finite
   projective constant-rank-`k` quotient (`hilbSchemeIdealEquiv`); `hilbToSpec` is separated
   unconditionally and proper when `S` is module-finite over `R`.
2. **Universal family**: `hilbFamily R S k` is finite, flat, locally of finite presentation, and of
   constant fiber rank `k` over `hilbScheme R S k`, closed inside
   `hilbScheme R S k ×_{Spec R} Spec S`, with fiber `Spec ((A ⊗[R] S) ⧸ N.hilbIdeal hN)`.
3. **Extreme ranks & strictness**: `hilbScheme R S 0 ≅ scheme R S 0 ≅ Spec (.of R)` and
   `hilbScheme R S 1 ≅ Spec (.of S)` over `Spec (.of R)`, while `intPolyCoeffOnePoint` witnesses
   `¬ IsIso (hilbToGrassmannian ℤ ℤ[X] 1)`.

## Main declarations

* `Module.Grassmannian.schemeHilbIdealLocus`, `Module.Grassmannian.hilbScheme`,
  `Module.Grassmannian.hilbToGrassmannian`, `Module.Grassmannian.hilbToSpec`,
  `Module.Grassmannian.schemeHilbIdealLocusHomEquiv`, `Module.Grassmannian.hilbSchemeIdealEquiv`
* `Module.Grassmannian.isSeparated_hilbToSpec`, `Module.Grassmannian.isProper_hilbToSpec`
* `Module.Grassmannian.hilbFamily`, `Module.Grassmannian.hilbFamilyHom`,
  `Module.Grassmannian.hilbFamilyι`, `Module.Grassmannian.hilbFamilyToAmbient`,
  `Module.Grassmannian.toHilbFamily`, `Module.Grassmannian.isPullback_hilbFamilyHom`,
  `Module.Grassmannian.finrank_hilbFamilyHom`
* `Module.Grassmannian.schemeHilbIdealLocus_zero`, `Module.Grassmannian.hilbZeroIsoGrassmannian`,
  `Module.Grassmannian.hilbZeroIsoSpec`
* `Module.Grassmannian.augPoint`, `Module.Grassmannian.bijective_algebraMap_quotient_hilbIdeal`,
  `Module.Grassmannian.quotHilbIdealOneAlgEquiv`, `Module.Grassmannian.rankOneHilbPointEquiv`,
  `Module.Grassmannian.specToHilbOne`, `Module.Grassmannian.hilbOneToSpec`,
  `Module.Grassmannian.hilbOneIsoSpec`, `Module.Grassmannian.hilbOneOverIsoSpec`
* `Module.Grassmannian.intPolyCoeffOnePoint`,
  `Module.Grassmannian.schemeHilbIdealLocus_int_polynomial_one_ne_bot`,
  `Module.Grassmannian.not_isIso_hilbToGrassmannian_int_polynomial_one`,
  `Module.Grassmannian.isIso_hilbToGrassmannian_int_one`
-/

public section

universe u v w

open CategoryTheory Limits AlgebraicGeometry TensorProduct Scheme.IdealSheafData

namespace Module.Grassmannian

private theorem rankAtStalk_self_apply {A : Type*} [CommRing A] (p : PrimeSpectrum A) :
    Module.rankAtStalk A p = 1 := by
  have : Nontrivial A :=
    ⟨0, 1, fun h ↦ p.isPrime.ne_top ((Ideal.eq_top_iff_one p.asIdeal).2 (h ▸ p.asIdeal.zero_mem))⟩
  exact congrFun Module.rankAtStalk_self p

/-! ### 1. Affine Hilbert scheme, representability, separatedness, and properness -/

section HilbScheme

variable {R S : Type u} [CommRing R] [CommRing S] [Algebra R S] {k : ℕ}

section Defs
variable (R S k)

/-- The **Hilbert ideal-locus sheaf** on `scheme R S k`, glued from `N ↦ N.hilbIdealLocus`. -/
@[expose] noncomputable def schemeHilbIdealLocus : (scheme R S k).IdealSheafData :=
  schemeIdealLocus (R := R) (M := S) (k := k) (fun N ↦ N.hilbIdealLocus) hilbIdealLocus_map

/-- Definitional expansion of `Module.Grassmannian.schemeHilbIdealLocus`. -/
theorem schemeHilbIdealLocus_def : schemeHilbIdealLocus R S k =
    schemeIdealLocus (R := R) (M := S) (k := k) (fun N ↦ N.hilbIdealLocus) hilbIdealLocus_map :=
  (rfl)

/-- The **affine Hilbert scheme of `k` points** `Hilb^k_{S/R}` of `Spec S` over `Spec R`. -/
@[expose] noncomputable def hilbScheme : Scheme.{u} := (schemeHilbIdealLocus R S k).subscheme

/-- Definitional identification of `Module.Grassmannian.hilbScheme`. -/
theorem hilbScheme_def : hilbScheme R S k = (schemeHilbIdealLocus R S k).subscheme := (rfl)

/-- The canonical closed immersion `Hilb^k_{S/R} ↪ Gr_R(k, S)` into the Grassmannian. -/
@[expose] noncomputable def hilbToGrassmannian : hilbScheme R S k ⟶ scheme R S k :=
  (schemeHilbIdealLocus R S k).subschemeι

/-- Definitional identification of `Module.Grassmannian.hilbToGrassmannian` with `subschemeι`. -/
theorem hilbToGrassmannian_def :
    hilbToGrassmannian R S k = (schemeHilbIdealLocus R S k).subschemeι := (rfl)

/-- The structure morphism `Hilb^k_{S/R} ⟶ Spec R` of the affine Hilbert scheme. -/
@[expose] noncomputable def hilbToSpec : hilbScheme R S k ⟶ Spec (.of R) :=
  hilbToGrassmannian R S k ≫ toSpec R S k

/-- Definitional expansion of `Module.Grassmannian.hilbToSpec`. -/
theorem hilbToSpec_def : hilbToSpec R S k = hilbToGrassmannian R S k ≫ toSpec R S k := (rfl)

end Defs

/-- The canonical inclusion `hilbToGrassmannian R S k` is a closed immersion. -/
instance isClosedImmersion_hilbToGrassmannian : IsClosedImmersion (hilbToGrassmannian R S k) :=
  inferInstanceAs (IsClosedImmersion (schemeHilbIdealLocus R S k).subschemeι)

/-- The kernel ideal sheaf of `hilbToGrassmannian R S k` is `schemeHilbIdealLocus R S k`. -/
@[simp] theorem ker_hilbToGrassmannian :
    (hilbToGrassmannian R S k).ker = schemeHilbIdealLocus R S k := ker_subschemeι _

/-- `hilbToGrassmannian R S k` is an isomorphism iff `schemeHilbIdealLocus R S k = ⊥`. -/
theorem isIso_hilbToGrassmannian_iff :
    IsIso (hilbToGrassmannian R S k) ↔ schemeHilbIdealLocus R S k = ⊥ :=
  IsClosedImmersion.isIso_iff_ker_eq_bot.trans (by rw [ker_hilbToGrassmannian])

/-- Composing `hilbToGrassmannian R S k` with `toSpec R S k` equals `hilbToSpec R S k`. -/
@[reassoc (attr := simp)] theorem hilbToGrassmannian_toSpec :
    hilbToGrassmannian R S k ≫ toSpec R S k = hilbToSpec R S k := (rfl)

/-- **Unconditional separatedness of the affine Hilbert scheme** over `Spec R`. -/
instance isSeparated_hilbToSpec : IsSeparated (hilbToSpec R S k) :=
  inferInstanceAs (IsSeparated (hilbToGrassmannian R S k ≫ toSpec R S k))

/-- **Properness of the affine Hilbert scheme** when `S` is module-finite over `R`. -/
instance isProper_hilbToSpec [Module.Finite R S] : IsProper (hilbToSpec R S k) :=
  inferInstanceAs (IsProper (hilbToGrassmannian R S k ≫ toSpec R S k))

/-- **Inverse image of `schemeHilbIdealLocus` along a Grassmannian point.** -/
theorem comap_toSchemeHom_schemeHilbIdealLocus {A : Type u} [CommRing A] [Algebra R A]
    (N : G(k, A ⊗[R] S; A)) :
    (schemeHilbIdealLocus R S k).comap (toSchemeHom N) =
      ofIdealTop (N.hilbIdealLocus.map (Scheme.ΓSpecIso (.of A)).inv.hom) :=
  comap_toSchemeHom_schemeIdealLocus (R := R) (M := S) (k := k) (fun N ↦ N.hilbIdealLocus)
    hilbIdealLocus_map N

/-- **Universal property of `schemeHilbIdealLocus`.** -/
theorem schemeHilbIdealLocus_le_ker_toSchemeHom_iff {A : Type u} [CommRing A] [Algebra R A]
    (N : G(k, A ⊗[R] S; A)) :
    schemeHilbIdealLocus R S k ≤ (toSchemeHom N).ker ↔ N.hilbIdealLocus = ⊥ :=
  schemeIdealLocus_le_ker_toSchemeHom_iff (R := R) (M := S) (k := k) (fun N ↦ N.hilbIdealLocus)
    hilbIdealLocus_map N

/-- **Factorization characterization of `hilbScheme R S k`.** `toSchemeHom N` factors through
`hilbToGrassmannian R S k` if and only if `N.hilbIdealLocus = ⊥`. -/
theorem exists_comp_hilbToGrassmannian_eq_toSchemeHom_iff {A : Type u} [CommRing A] [Algebra R A]
    (N : G(k, A ⊗[R] S; A)) :
    (∃ h : Spec (.of A) ⟶ hilbScheme R S k, h ≫ hilbToGrassmannian R S k = toSchemeHom N) ↔
      N.hilbIdealLocus = ⊥ := by
  rw [← schemeHilbIdealLocus_le_ker_toSchemeHom_iff]
  refine ⟨fun ⟨h, hh⟩ ↦ ?_, fun hle ↦ ⟨IsClosedImmersion.lift (hilbToGrassmannian R S k)
    (toSchemeHom N) (by rwa [ker_hilbToGrassmannian]), IsClosedImmersion.lift_fac _ _ _⟩⟩
  rw [← hh, ← ker_hilbToGrassmannian]; exact Scheme.Hom.le_ker_comp h (hilbToGrassmannian R S k)

variable (R S k) in
/-- **Representability of the ideal locus by `hilbScheme R S k`.** -/
noncomputable def schemeHilbIdealLocusHomEquiv (A : Type u) [CommRing A] [Algebra R A] :
    {N : G(k, A ⊗[R] S; A) // N.hilbIdealLocus = ⊥} ≃
      {h : Spec (.of A) ⟶ hilbScheme R S k //
        h ≫ hilbToSpec R S k = Spec.map (CommRingCat.ofHom (algebraMap R A))} :=
  schemeIdealLocusHomEquiv (R := R) (M := S) (k := k) (fun N ↦ N.hilbIdealLocus)
    hilbIdealLocus_map A

/-- Definitional expansion of `Module.Grassmannian.schemeHilbIdealLocusHomEquiv`. -/
theorem schemeHilbIdealLocusHomEquiv_def {A : Type u} [CommRing A] [Algebra R A] :
    schemeHilbIdealLocusHomEquiv R S k A =
      schemeIdealLocusHomEquiv (R := R) (M := S) (k := k) (fun N ↦ N.hilbIdealLocus)
        hilbIdealLocus_map A := (rfl)

/-- Postcomposing `schemeHilbIdealLocusHomEquiv R S k A N` with `hilbToGrassmannian R S k` recovers
`toSchemeHom N.1`. -/
@[reassoc (attr := simp)]
theorem schemeHilbIdealLocusHomEquiv_apply_comp_hilbToGrassmannian {A : Type u} [CommRing A]
    [Algebra R A] (N : {N : G(k, A ⊗[R] S; A) // N.hilbIdealLocus = ⊥}) :
    (schemeHilbIdealLocusHomEquiv R S k A N).val ≫ hilbToGrassmannian R S k = toSchemeHom N.val :=
  schemeIdealLocusHomEquiv_apply_comp_subschemeι (R := R) (M := S) (k := k)
    (fun N ↦ N.hilbIdealLocus) hilbIdealLocus_map N

/-- Postcomposing `schemeHilbIdealLocusHomEquiv R S k A N` with `hilbToSpec R S k` recovers
`Spec.map (algebraMap R A)`. -/
@[reassoc (attr := simp)]
theorem schemeHilbIdealLocusHomEquiv_apply_comp_hilbToSpec {A : Type u} [CommRing A] [Algebra R A]
    (N : {N : G(k, A ⊗[R] S; A) // N.hilbIdealLocus = ⊥}) :
    (schemeHilbIdealLocusHomEquiv R S k A N).val ≫ hilbToSpec R S k =
      Spec.map (CommRingCat.ofHom (algebraMap R A)) :=
          (schemeHilbIdealLocusHomEquiv R S k A N).property

/-- The Grassmannian morphism of `(schemeHilbIdealLocusHomEquiv R S k A).symm h` is
`h.1 ≫ hilbToGrassmannian R S k`. -/
@[simp]
theorem toSchemeHom_schemeHilbIdealLocusHomEquiv_symm_apply {A : Type u} [CommRing A] [Algebra R A]
    (h : {h : Spec (.of A) ⟶ hilbScheme R S k //
      h ≫ hilbToSpec R S k = Spec.map (CommRingCat.ofHom (algebraMap R A))}) :
    toSchemeHom ((schemeHilbIdealLocusHomEquiv R S k A).symm h).val =
      h.val ≫ hilbToGrassmannian R S k :=
  toSchemeHom_schemeIdealLocusHomEquiv_symm_apply (R := R) (M := S) (k := k)
    (fun N ↦ N.hilbIdealLocus) hilbIdealLocus_map h

/-- **Naturality of `schemeHilbIdealLocusHomEquiv` in `A`.** -/
theorem schemeHilbIdealLocusHomEquiv_map {A B : Type u} [CommRing A] [Algebra R A] [CommRing B]
    [Algebra R B] (f : A →ₐ[R] B) (N : {N : G(k, A ⊗[R] S; A) // N.hilbIdealLocus = ⊥}) :
    (schemeHilbIdealLocusHomEquiv R S k B ⟨map f N.val, hilbIdealLocus_map_eq_bot N.property
        f⟩).val =
      Spec.map (CommRingCat.ofHom (f : A →+* B)) ≫
          (schemeHilbIdealLocusHomEquiv R S k A N).val := by
  apply (cancel_mono (hilbToGrassmannian R S k)).1
  rw [schemeHilbIdealLocusHomEquiv_apply_comp_hilbToGrassmannian, Category.assoc,
    schemeHilbIdealLocusHomEquiv_apply_comp_hilbToGrassmannian, toSchemeHom_map]

variable (R S k) in
/-- **Representability of the affine Hilbert functor of `k` points** by ideals `I ⊆ A ⊗[R] S` of
finite projective constant-rank-`k` quotient. -/
noncomputable def hilbSchemeIdealEquiv (A : Type u) [CommRing A] [Algebra R A] :
    {I : Ideal (A ⊗[R] S) //
      Module.Finite A ((A ⊗[R] S) ⧸ I) ∧ Module.Projective A ((A ⊗[R] S) ⧸ I) ∧
        ∀ p : PrimeSpectrum A, Module.rankAtStalk ((A ⊗[R] S) ⧸ I) p = k} ≃
      {h : Spec (.of A) ⟶ hilbScheme R S k //
        h ≫ hilbToSpec R S k = Spec.map (CommRingCat.ofHom (algebraMap R A))} :=
  hilbIdealLocusEquiv.symm.trans (schemeHilbIdealLocusHomEquiv R S k A)

/-- Definitional expansion of `Module.Grassmannian.hilbSchemeIdealEquiv`. -/
theorem hilbSchemeIdealEquiv_def {A : Type u} [CommRing A] [Algebra R A] :
    hilbSchemeIdealEquiv R S k A =
      hilbIdealLocusEquiv.symm.trans (schemeHilbIdealLocusHomEquiv R S k A) := (rfl)

/-- Forward evaluation of `hilbSchemeIdealEquiv R S k A` via `schemeHilbIdealLocusHomEquiv`. -/
@[simp] theorem hilbSchemeIdealEquiv_apply {A : Type u} [CommRing A] [Algebra R A]
    (I : {I : Ideal (A ⊗[R] S) //
      Module.Finite A ((A ⊗[R] S) ⧸ I) ∧ Module.Projective A ((A ⊗[R] S) ⧸ I) ∧
        ∀ p : PrimeSpectrum A, Module.rankAtStalk ((A ⊗[R] S) ⧸ I) p = k}) :
    hilbSchemeIdealEquiv R S k A I =
      schemeHilbIdealLocusHomEquiv R S k A (hilbIdealLocusEquiv.symm I) := (rfl)

/-- Underlying ideal of `(hilbSchemeIdealEquiv R S k A).symm h`. -/
@[simp] theorem hilbSchemeIdealEquiv_symm_apply_coe {A : Type u} [CommRing A] [Algebra R A]
    (h : {h : Spec (.of A) ⟶ hilbScheme R S k //
      h ≫ hilbToSpec R S k = Spec.map (CommRingCat.ofHom (algebraMap R A))}) :
    ((hilbSchemeIdealEquiv R S k A).symm h).val =
      ((schemeHilbIdealLocusHomEquiv R S k A).symm h).val.hilbIdeal
        ((schemeHilbIdealLocusHomEquiv R S k A).symm h).property := by
  rw [hilbSchemeIdealEquiv_def, Equiv.symm_trans_apply, Equiv.symm_symm,
    hilbIdealLocusEquiv_apply_coe]

/-- **Naturality of `hilbSchemeIdealEquiv` in `A`** along any scalar tower `R → A → B`. -/
theorem hilbSchemeIdealEquiv_symm_specMap_comp {A B : Type u} [CommRing A] [Algebra R A]
    [CommRing B] [Algebra R B] [Algebra A B] [IsScalarTower R A B]
    (h : {h : Spec (.of A) ⟶ hilbScheme R S k //
      h ≫ hilbToSpec R S k = Spec.map (CommRingCat.ofHom (algebraMap R A))}) :
    ((hilbSchemeIdealEquiv R S k B).symm
      ⟨Spec.map (CommRingCat.ofHom (algebraMap A B)) ≫ h.val, by
        rw [Category.assoc, h.property, ← Spec.map_comp, ← CommRingCat.ofHom_comp,
          ← IsScalarTower.algebraMap_eq]⟩).val =
      ((hilbSchemeIdealEquiv R S k A).symm h).val.map
        (Algebra.TensorProduct.map (IsScalarTower.toAlgHom R A B) (AlgHom.id R S)) := by
  let N := (schemeHilbIdealLocusHomEquiv R S k A).symm h
  have hB : (schemeHilbIdealLocusHomEquiv R S k B).symm
      ⟨Spec.map (CommRingCat.ofHom (algebraMap A B)) ≫ h.val, by
        rw [Category.assoc, h.property, ← Spec.map_comp, ← CommRingCat.ofHom_comp,
          ← IsScalarTower.algebraMap_eq]⟩ =
      ⟨map (IsScalarTower.toAlgHom R A B) N.val, hilbIdealLocus_map_eq_bot N.property _⟩ := by
    apply (schemeHilbIdealLocusHomEquiv R S k B).injective
    rw [Equiv.apply_symm_apply]; ext1; rw [schemeHilbIdealLocusHomEquiv_map]
    simp only [N, Equiv.apply_symm_apply, IsScalarTower.coe_toAlgHom]
  rw [hilbSchemeIdealEquiv_symm_apply_coe, hilbSchemeIdealEquiv_symm_apply_coe,
    map_hilbIdeal (B := B) N.property]
  exact congrArg (fun M : {M : G(k, B ⊗[R] S; B) // M.hilbIdealLocus =
      ⊥} ↦ M.val.hilbIdeal M.property) hB

end HilbScheme

/-! ### 2. Universal closed subscheme family and finite locally free rank-`k` projection -/

section UniversalFamily

variable {R S : Type u} [CommRing R] [CommRing S] [Algebra R S] {k : ℕ}

section FamilyDefs
variable (R S k)

/-- The **universal Hilbert closed subscheme family** over `hilbScheme R S k`. -/
@[expose] noncomputable def hilbFamily : Scheme.{u} :=
  pullback ((schemeUniversalIdeal R S k).subschemeι ≫ pullback.fst _ _) (hilbToGrassmannian R S k)

/-- Definitional expansion of `Module.Grassmannian.hilbFamily`. -/
theorem hilbFamily_def : hilbFamily R S k =
    pullback ((schemeUniversalIdeal R S k).subschemeι ≫ pullback.fst _ _)
      (hilbToGrassmannian R S k) := (rfl)

/-- The projection `p^{univ}_{R, S, k} : hilbFamily R S k ⟶ hilbScheme R S k`. -/
@[expose] noncomputable def hilbFamilyHom : hilbFamily R S k ⟶ hilbScheme R S k := pullback.snd _ _

/-- Definitional expansion of `Module.Grassmannian.hilbFamilyHom`. -/
theorem hilbFamilyHom_def : hilbFamilyHom R S k = pullback.snd _ _ := (rfl)

/-- The canonical closed immersion `hilbFamily R S k ⟶ (schemeUniversalIdeal R S k).subscheme`. -/
@[expose] noncomputable def hilbFamilyι :
    hilbFamily R S k ⟶ (schemeUniversalIdeal R S k).subscheme := pullback.fst _ _

/-- Definitional expansion of `Module.Grassmannian.hilbFamilyι`. -/
theorem hilbFamilyι_def : hilbFamilyι R S k = pullback.fst _ _ := (rfl)

/-- `hilbFamily R S k` is the base change of `(schemeUniversalIdeal R S k).subscheme` along
`hilbToGrassmannian R S k`. -/
theorem isPullback_hilbFamily :
    IsPullback (hilbFamilyι R S k) (hilbFamilyHom R S k)
      ((schemeUniversalIdeal R S k).subschemeι ≫ pullback.fst _ _) (hilbToGrassmannian R S k) :=
  IsPullback.of_hasPullback _ _

end FamilyDefs

/-- `hilbFamilyι R S k` is a closed immersion. -/
instance isClosedImmersion_hilbFamilyι : IsClosedImmersion (hilbFamilyι R S k) :=
  MorphismProperty.of_isPullback (isPullback_hilbFamily R S k).flip inferInstance

section AmbientImmersion

variable (R S k) in
/-- The canonical closed immersion of `hilbFamily R S k` into `hilbScheme R S k ×_{Spec R} Spec S`
over `hilbScheme R S k` and `Spec (.of S)`. -/
noncomputable def hilbFamilyToAmbient :
    hilbFamily R S k ⟶
      pullback (hilbToSpec R S k) (Spec.map (CommRingCat.ofHom (algebraMap R S))) :=
  pullback.lift (hilbFamilyHom R S k)
    (hilbFamilyι R S k ≫ (schemeUniversalIdeal R S k).subschemeι ≫ pullback.snd _ _) <| by
    rw [← hilbToGrassmannian_toSpec, ← (isPullback_hilbFamily R S k).w_assoc]
    simp only [Category.assoc, pullback.condition]

variable (R S k) in
/-- Definitional expansion of `Module.Grassmannian.hilbFamilyToAmbient`. -/
theorem hilbFamilyToAmbient_def :
    hilbFamilyToAmbient R S k =
      pullback.lift (hilbFamilyHom R S k)
        (hilbFamilyι R S k ≫ (schemeUniversalIdeal R S k).subschemeι ≫ pullback.snd _ _)
        (by
          rw [← hilbToGrassmannian_toSpec, ← (isPullback_hilbFamily R S k).w_assoc]
          simp only [Category.assoc, pullback.condition]) := (rfl)

/-- First projection of `hilbFamilyToAmbient R S k` onto `hilbScheme R S k`. -/
@[reassoc (attr := simp)] theorem hilbFamilyToAmbient_fst :
    hilbFamilyToAmbient R S k ≫ pullback.fst _ _ = hilbFamilyHom R S k := pullback.lift_fst _ _ _

/-- Second projection of `hilbFamilyToAmbient R S k` onto `Spec (.of S)`. -/
@[reassoc (attr := simp)] theorem hilbFamilyToAmbient_snd :
    hilbFamilyToAmbient R S k ≫ pullback.snd _ _ =
      hilbFamilyι R S k ≫ (schemeUniversalIdeal R S k).subschemeι ≫ pullback.snd _ _ :=
  pullback.lift_snd _ _ _

private noncomputable def ambientToGrassmannian :
    pullback (hilbToSpec R S k) (Spec.map (CommRingCat.ofHom (algebraMap R S))) ⟶
      pullback (toSpec R S k) (Spec.map (CommRingCat.ofHom (algebraMap R S))) :=
  pullback.lift (pullback.fst _ _ ≫ hilbToGrassmannian R S k) (pullback.snd _ _)
    ((Category.assoc _ _ _).trans pullback.condition)

private instance : IsClosedImmersion (ambientToGrassmannian (R := R) (S := S) (k := k)) := by
  have h : IsPullback (ambientToGrassmannian (R := R) (S := S) (k := k)) (pullback.fst _ _)
      (pullback.fst _ _) (hilbToGrassmannian R S k) := by
    refine IsPullback.of_right ?_ (pullback.lift_fst _ _ _) (IsPullback.of_hasPullback _ _).flip
    rw [ambientToGrassmannian, pullback.lift_snd]; exact (IsPullback.of_hasPullback _ _).flip
  exact MorphismProperty.of_isPullback h.flip inferInstance

/-- `hilbFamilyToAmbient R S k` is a closed immersion into `hilbScheme R S k ×_{Spec R} Spec S`. -/
instance isClosedImmersion_hilbFamilyToAmbient :
    IsClosedImmersion (hilbFamilyToAmbient R S k) := by
  have hfac : hilbFamilyToAmbient R S k ≫ ambientToGrassmannian =
      hilbFamilyι R S k ≫ (schemeUniversalIdeal R S k).subschemeι := by
    refine pullback.hom_ext ?_ ?_
    · rw [Category.assoc, ambientToGrassmannian, pullback.lift_fst, hilbFamilyToAmbient_fst_assoc,
        Category.assoc]
      exact (isPullback_hilbFamily R S k).w.symm
    · simp only [Category.assoc, ambientToGrassmannian, pullback.lift_snd, hilbFamilyToAmbient_snd]
  have : IsClosedImmersion (hilbFamilyToAmbient R S k ≫ ambientToGrassmannian) := by
    rw [hfac]; infer_instance
  exact IsClosedImmersion.of_comp (hilbFamilyToAmbient R S k) ambientToGrassmannian

end AmbientImmersion

section Fiber

variable {A : Type u} [CommRing A] [Algebra R A] (N : G(k, A ⊗[R] S; A))
  (hN : N.hilbIdealLocus = ⊥)

/-- Over `(N, hN)`, `schemeUniversalIdeal R S k` pulls back on `Spec (A ⊗[R] S)` to the affine
ideal sheaf of `N.hilbIdeal hN`. -/
theorem comap_toPullbackHom_map_includeLeft_of_hilbIdealLocus :
    (schemeUniversalIdeal R S k).comap (toPullbackHom (map Algebra.TensorProduct.includeLeft N)
        Algebra.TensorProduct.includeRight) =
      ofIdealTop ((N.hilbIdeal hN).map (Scheme.ΓSpecIso (.of (A ⊗[R] S))).inv.hom) := by
  rw [comap_toPullbackHom_map_includeLeft, span_toSubmodule_eq_hilbIdeal]

private noncomputable abbrev hilbQuotientMk :
    CommRingCat.of (A ⊗[R] S) ⟶ CommRingCat.of ((A ⊗[R] S) ⧸ N.hilbIdeal hN) :=
  CommRingCat.ofHom (Ideal.Quotient.mk (N.hilbIdeal hN))

private instance : IsClosedImmersion (Spec.map (hilbQuotientMk N hN)) :=
  .spec_of_surjective _ Ideal.Quotient.mk_surjective

private theorem comap_schemeUniversalIdeal_eq_ker_hilbQuotientMk :
    (schemeUniversalIdeal R S k).comap (toPullbackHom (map Algebra.TensorProduct.includeLeft N)
        Algebra.TensorProduct.includeRight) =
      (Spec.map (hilbQuotientMk N hN)).ker := by
  rw [comap_toPullbackHom_map_includeLeft_of_hilbIdealLocus N hN, Scheme.Hom.ker_Spec_map,
    CommRingCat.hom_ofHom, Ideal.mk_ker]

private noncomputable def toUniversalQuotientOfHilb :
    Spec (.of ((A ⊗[R] S) ⧸ N.hilbIdeal hN)) ⟶ (schemeUniversalIdeal R S k).subscheme :=
  IsClosedImmersion.lift (schemeUniversalIdeal R S k).subschemeι
    (Spec.map (hilbQuotientMk N hN) ≫ toPullbackHom (map Algebra.TensorProduct.includeLeft N)
      Algebra.TensorProduct.includeRight) <| by
    rw [ker_subschemeι, Scheme.Hom.ker_comp,
      ← comap_schemeUniversalIdeal_eq_ker_hilbQuotientMk N hN]
    exact le_map_comap _ _

private theorem isPullback_toUniversalQuotientOfHilb :
    IsPullback (toUniversalQuotientOfHilb N hN)
      (Spec.map (CommRingCat.ofHom (algebraMap A ((A ⊗[R] S) ⧸ N.hilbIdeal hN))))
      ((schemeUniversalIdeal R S k).subschemeι ≫ pullback.fst _ _) (toSchemeHom N) := by
  have hcomp : Spec.map (hilbQuotientMk N hN) ≫
      Spec.map (CommRingCat.ofHom (Algebra.TensorProduct.includeLeftRingHom : A →+* A ⊗[R] S)) =
      Spec.map (CommRingCat.ofHom (algebraMap A ((A ⊗[R] S) ⧸ N.hilbIdeal hN))) := by
    rw [← Spec.map_comp, ← CommRingCat.ofHom_comp]
  rw [← hcomp]
  refine IsPullback.paste_vert ?_ (isPullback_toPullbackHom_map_includeLeft N)
  refine (isPullback_of_isClosedImmersion _ _ _ _ (IsClosedImmersion.lift_fac _ _ _).symm ?_).flip
  rw [ker_subschemeι, comap_schemeUniversalIdeal_eq_ker_hilbQuotientMk N hN]

/-- The canonical morphism from `Spec ((A ⊗[R] S) ⧸ N.hilbIdeal hN)` to `hilbFamily R S k`. -/
noncomputable def toHilbFamily :
    Spec (.of ((A ⊗[R] S) ⧸ N.hilbIdeal hN)) ⟶ hilbFamily R S k :=
  pullback.lift (toUniversalQuotientOfHilb N hN)
    (Spec.map (CommRingCat.ofHom (algebraMap A ((A ⊗[R] S) ⧸ N.hilbIdeal hN))) ≫
      (schemeHilbIdealLocusHomEquiv R S k A ⟨N, hN⟩).val) <| by
    rw [(isPullback_toUniversalQuotientOfHilb N hN).w, Category.assoc,
      schemeHilbIdealLocusHomEquiv_apply_comp_hilbToGrassmannian]

/-- Compatibility of `toHilbFamily N hN` with the universal closed immersion into
`scheme R S k ×_{Spec R} Spec S`. -/
@[reassoc (attr := simp)] theorem toHilbFamily_ι_subschemeι :
    toHilbFamily N hN ≫ hilbFamilyι R S k ≫ (schemeUniversalIdeal R S k).subschemeι =
      Spec.map (CommRingCat.ofHom (Ideal.Quotient.mk (N.hilbIdeal hN))) ≫
        toPullbackHom (map Algebra.TensorProduct.includeLeft N)
          Algebra.TensorProduct.includeRight := by
  have hι : toHilbFamily N hN ≫ hilbFamilyι R S k = toUniversalQuotientOfHilb N hN :=
    pullback.lift_fst _ _ _
  rw [reassoc_of% hι, toUniversalQuotientOfHilb, IsClosedImmersion.lift_fac]

/-- Compatibility of `toHilbFamily N hN` with `hilbFamilyHom R S k` over `hilbScheme R S k`. -/
@[reassoc (attr := simp)] theorem toHilbFamily_hilbFamilyHom :
    toHilbFamily N hN ≫ hilbFamilyHom R S k =
      Spec.map (CommRingCat.ofHom (algebraMap A ((A ⊗[R] S) ⧸ N.hilbIdeal hN))) ≫
        (schemeHilbIdealLocusHomEquiv R S k A ⟨N, hN⟩).val := pullback.lift_snd _ _ _

/-- **Cartesian fiber of the universal Hilbert family over an ideal-locus point.** -/
theorem isPullback_hilbFamilyHom :
    IsPullback (toHilbFamily N hN)
      (Spec.map (CommRingCat.ofHom (algebraMap A ((A ⊗[R] S) ⧸ N.hilbIdeal hN))))
      (hilbFamilyHom R S k) (schemeHilbIdealLocusHomEquiv R S k A ⟨N, hN⟩).val := by
  have hι : toHilbFamily N hN ≫ hilbFamilyι R S k = toUniversalQuotientOfHilb N hN :=
    pullback.lift_fst _ _ _
  refine IsPullback.of_right ?_ (toHilbFamily_hilbFamilyHom N hN) (isPullback_hilbFamily R S k)
  rw [hι, schemeHilbIdealLocusHomEquiv_apply_comp_hilbToGrassmannian]
  exact isPullback_toUniversalQuotientOfHilb N hN

end Fiber

private theorem exists_isPullback_spec (C : CommRingCat.{u}) (g : Spec C ⟶ hilbScheme R S k) :
    ∃ (_ : Algebra R C) (N : G(k, C ⊗[R] S; C)) (hN : N.hilbIdealLocus = ⊥)
      (t : Spec (.of ((C ⊗[R] S) ⧸ N.hilbIdeal hN)) ⟶ hilbFamily R S k),
      IsPullback t (Spec.map (CommRingCat.ofHom (algebraMap C ((C ⊗[R] S) ⧸ N.hilbIdeal hN))))
        (hilbFamilyHom R S k) g := by
  let _ : Algebra R C := (Spec.preimage (g ≫ hilbToSpec R S k)).hom.toAlgebra
  let N := (schemeHilbIdealLocusHomEquiv R S k C).symm ⟨g, (Spec.map_preimage _).symm⟩
  have hgN : (schemeHilbIdealLocusHomEquiv R S k C ⟨N.val, N.property⟩).val = g := by
    rw [Subtype.coe_eta, Equiv.apply_symm_apply]
  exact ⟨_, N.val, N.property, _, hgN ▸ isPullback_hilbFamilyHom N.val N.property⟩

private theorem hilbFamilyHom_of_forall (P : MorphismProperty Scheme.{u})
    [IsZariskiLocalAtTarget P]
    (hP : ∀ (A : Type u) [CommRing A] [Algebra R A] (N : G(k, A ⊗[R] S; A))
      (hN : N.hilbIdealLocus = ⊥),
      P (Spec.map (CommRingCat.ofHom (algebraMap A ((A ⊗[R] S) ⧸ N.hilbIdeal hN))))) :
    P (hilbFamilyHom R S k) := by
  refine IsZariskiLocalAtTarget.of_openCover (hilbScheme R S k).affineCover fun i ↦ ?_
  obtain ⟨_, N, hN, _, h⟩ := exists_isPullback_spec _ ((hilbScheme R S k).affineCover.f i)
  have hPN := hP _ N hN; rw [← h.isoPullback_hom_snd] at hPN
  exact (P.cancel_left_of_respectsIso h.isoPullback.hom _).1 hPN

/-- **Flatness of the universal Hilbert family.** -/
instance flat_hilbFamilyHom : AlgebraicGeometry.Flat (hilbFamilyHom R S k) := by
  have := HasRingHomProperty.instIsZariskiLocalAtTarget @AlgebraicGeometry.Flat
  refine hilbFamilyHom_of_forall @AlgebraicGeometry.Flat fun _ _ _ _ _ ↦ ?_
  rw [AlgebraicGeometry.Flat.SpecMap_iff, CommRingCat.hom_ofHom, RingHom.flat_algebraMap_iff]
  infer_instance

/-- **Local finite presentation of the universal Hilbert family.** -/
instance locallyOfFinitePresentation_hilbFamilyHom :
    LocallyOfFinitePresentation (hilbFamilyHom R S k) := by
  have := HasRingHomProperty.instIsZariskiLocalAtTarget @LocallyOfFinitePresentation
  refine hilbFamilyHom_of_forall @LocallyOfFinitePresentation fun A _ _ N hN ↦ ?_
  rw [LocallyOfFinitePresentation.SpecMap_iff, CommRingCat.hom_ofHom,
    RingHom.finitePresentation_algebraMap]
  exact (Module.FinitePresentation.iff_finitePresentation_of_finite _ _).1
    (Module.finitePresentation_of_projective A ((A ⊗[R] S) ⧸ N.hilbIdeal hN))

/-- **Finiteness of the universal Hilbert family.** -/
instance isFinite_hilbFamilyHom : IsFinite (hilbFamilyHom R S k) := by
  have hAff : IsAffineHom (hilbFamilyHom R S k) := ⟨fun U hU ↦ by
    have : IsAffine U.toScheme := hU
    let g : Spec Γ(U.toScheme, ⊤) ⟶ hilbScheme R S k := U.toScheme.isoSpec.inv ≫ U.ι
    obtain ⟨_, _, _, _, h⟩ := exists_isPullback_spec Γ(U.toScheme, ⊤) g
    have hW : IsPullback (hilbFamilyHom R S k ⁻¹ᵁ U).ι
        ((hilbFamilyHom R S k ∣_ U) ≫ U.toScheme.isoSpec.hom) (hilbFamilyHom R S k) g := by
      simpa only [Category.comp_id] using
        (isPullback_morphismRestrict (hilbFamilyHom R S k) U).flip.paste_vert
          (IsPullback.of_vert_isIso (fst := U.ι) (snd := U.toScheme.isoSpec.hom)
            (f := 𝟙 _) (g := g) ⟨by simp [g]⟩)
    exact .of_isIso (IsPullback.isoIsPullback _ _ hW h).hom⟩
  have hUC : UniversallyClosed (hilbFamilyHom R S k) := by
    refine hilbFamilyHom_of_forall @UniversallyClosed fun A _ _ N hN ↦ ?_
    have : IsFinite
        (Spec.map (CommRingCat.ofHom (algebraMap A ((A ⊗[R] S) ⧸ N.hilbIdeal hN)))) := by
      rw [IsFinite.SpecMap_iff, CommRingCat.hom_ofHom, RingHom.finite_algebraMap]; infer_instance
    infer_instance
  exact (IsFinite.iff_isIntegralHom_and_locallyOfFiniteType _).2
    ⟨IsIntegralHom.iff_universallyClosed_and_isAffineHom.2 ⟨hUC, hAff⟩, inferInstance⟩

/-- **Constant fiber rank `k` of the universal Hilbert family.** -/
@[simp] theorem finrank_hilbFamilyHom (x : hilbScheme R S k) :
    Scheme.Hom.finrank (hilbFamilyHom R S k) x = k := by
  obtain ⟨C, g, -, y, rfl⟩ := Scheme.exists_Spec_apply_eq x
  obtain ⟨_, N, hN, _, h⟩ := exists_isPullback_spec C g
  rw [← Scheme.Hom.finrank_of_isPullback _ _ _ _ h]
  exact (Scheme.Hom.finrank_SpecMap_algebraMap _ _ y).trans (rankAtStalk_quotient_hilbIdeal N hN y)

end UniversalFamily

/-! ### 3. Extreme rank `k = 0`: `hilbScheme R S 0 ≅ scheme R S 0 ≅ Spec R` -/

section RankZero

variable (R S : Type u) [CommRing R] [CommRing S] [Algebra R S]

/-- At rank `k = 0`, `schemeHilbIdealLocus R S 0` vanishes identically. -/
@[simp] theorem schemeHilbIdealLocus_zero : schemeHilbIdealLocus R S 0 = ⊥ := by
  have hker : schemeHilbIdealLocus R S 0 ≤ (toSchemeHom (topPoint R (R ⊗[R] S))).ker :=
    (schemeHilbIdealLocus_le_ker_toSchemeHom_iff _).2 (hilbIdealLocus_of_zero _)
  have hid : toSpec R S 0 ≫ toSchemeHom (topPoint R (R ⊗[R] S)) = 𝟙 (scheme R S 0) := by
    rw [← rankZeroIsoSpec_hom, ← rankZeroIsoSpec_inv, Iso.hom_inv_id]
  refine le_bot_iff.1 ((hker.trans (Scheme.Hom.le_ker_comp (toSpec R S 0) _)).trans ?_)
  rw [hid, Scheme.Hom.ker_eq_bot_of_isIso]

/-- At rank `k = 0`, `hilbToGrassmannian R S 0` is an isomorphism. -/
instance isIso_hilbToGrassmannian_zero : IsIso (hilbToGrassmannian R S 0) :=
  (isIso_hilbToGrassmannian_iff (R := R) (S := S) (k := 0)).2 (schemeHilbIdealLocus_zero R S)

/-- Canonical scheme isomorphism `hilbScheme R S 0 ≅ scheme R S 0`. -/
noncomputable def hilbZeroIsoGrassmannian : hilbScheme R S 0 ≅ scheme R S 0 :=
  asIso (hilbToGrassmannian R S 0)

/-- Forward morphism of `hilbZeroIsoGrassmannian R S`. -/
@[simp] theorem hilbZeroIsoGrassmannian_hom :
    (hilbZeroIsoGrassmannian R S).hom = hilbToGrassmannian R S 0 := (rfl)

/-- At rank `k = 0`, `hilbToSpec R S 0 : hilbScheme R S 0 ⟶ Spec (.of R)` is an isomorphism. -/
instance isIso_hilbToSpec_zero : IsIso (hilbToSpec R S 0) :=
  inferInstanceAs (IsIso (hilbToGrassmannian R S 0 ≫ toSpec R S 0))

/-- Canonical scheme isomorphism `hilbScheme R S 0 ≅ Spec (.of R)` induced by `hilbToSpec R S 0`. -/
noncomputable def hilbZeroIsoSpec : hilbScheme R S 0 ≅ Spec (.of R) :=
  hilbZeroIsoGrassmannian R S ≪≫ rankZeroIsoSpec R S

/-- Forward morphism of `hilbZeroIsoSpec R S`. -/
@[simp] theorem hilbZeroIsoSpec_hom : (hilbZeroIsoSpec R S).hom = hilbToSpec R S 0 := by
  rw [hilbZeroIsoSpec, Iso.trans_hom, hilbZeroIsoGrassmannian_hom, rankZeroIsoSpec_hom,
    hilbToGrassmannian_toSpec]

/-- Compatibility of `hilbZeroIsoGrassmannian R S` and `hilbZeroIsoSpec R S` over `toSpec`. -/
@[reassoc] theorem hilbZeroIsoGrassmannian_hom_toSpec :
    (hilbZeroIsoGrassmannian R S).hom ≫ toSpec R S 0 = (hilbZeroIsoSpec R S).hom := by
  rw [hilbZeroIsoGrassmannian_hom, hilbZeroIsoSpec_hom, hilbToGrassmannian_toSpec]

end RankZero

/-! ### 4. Rank `k = 1`: augmentation points, `hilbScheme R S 1 ≅ Spec S`, and `ℤ[X]` witness -/

section RankOnePoints

variable {R : Type u} [CommRing R] {S : Type v} [CommRing S] [Algebra R S]
  {A B : Type w} [CommRing A] [Algebra R A] [CommRing B] [Algebra R B]

private theorem productLeftAlgHom_surjective (σ : S →ₐ[R] A) :
    Function.Surjective
      (Algebra.TensorProduct.productLeftAlgHom (Algebra.ofId A A) σ).toLinearMap :=
  fun a ↦ ⟨a ⊗ₜ[R] 1, by simp⟩

/-- The rank-`1` Grassmannian point `K_σ = ker(id_A · σ : A ⊗[R] S →ₐ[A] A)` associated to an
`R`-algebra homomorphism `σ : S →ₐ[R] A`. -/
noncomputable def augPoint (σ : S →ₐ[R] A) : G(1, A ⊗[R] S; A) :=
  ofSurjective (Algebra.TensorProduct.productLeftAlgHom (Algebra.ofId A A) σ).toLinearMap
    (productLeftAlgHom_surjective σ) rankAtStalk_self_apply

/-- Underlying `A`-submodule of `augPoint σ` as `RingHom.ker (id_A · σ)`. -/
@[simp] theorem toSubmodule_augPoint (σ : S →ₐ[R] A) :
    (augPoint σ).toSubmodule =
      (RingHom.ker (Algebra.TensorProduct.productLeftAlgHom (Algebra.ofId A A) σ :
        A ⊗[R] S →+* A)).restrictScalars A := by
  rw [augPoint, toSubmodule_ofSurjective]; rfl

/-- Membership characterization of `augPoint σ`: `z ∈ augPoint σ` iff `(id_A · σ)(z) = 0`. -/
@[grind =] theorem mem_augPoint_iff {σ : S →ₐ[R] A} {z : A ⊗[R] S} :
    z ∈ (augPoint σ).toSubmodule ↔
      Algebra.TensorProduct.productLeftAlgHom (Algebra.ofId A A) σ z = 0 := by
  rw [toSubmodule_augPoint]; rfl

/-- The generator `1 ⊗ₜ s - σ(s) ⊗ₜ 1` belongs to `augPoint σ`. -/
theorem one_tmul_sub_tmul_one_mem_augPoint (σ : S →ₐ[R] A) (s : S) :
    (1 : A) ⊗ₜ[R] s - σ s ⊗ₜ[R] (1 : S) ∈ (augPoint σ).toSubmodule := by simp

/-- Every augmentation point `augPoint σ` underlies an ideal of `A ⊗[R] S`, so its
`hilbIdealLocus` vanishes. -/
@[simp] theorem hilbIdealLocus_augPoint (σ : S →ₐ[R] A) : (augPoint σ).hilbIdealLocus = ⊥ :=
  (hilbIdealLocus_eq_bot_iff _).2
    ⟨RingHom.ker (Algebra.TensorProduct.productLeftAlgHom (Algebra.ofId A A) σ : A ⊗[R] S →+* A),
      (toSubmodule_augPoint σ).symm⟩

/-- Ideal of `A ⊗[R] S` underlying `augPoint σ`. -/
@[simp] theorem hilbIdeal_augPoint (σ : S →ₐ[R] A) :
    (augPoint σ).hilbIdeal (hilbIdealLocus_augPoint σ) =
      RingHom.ker (Algebra.TensorProduct.productLeftAlgHom (Algebra.ofId A A) σ :
        A ⊗[R] S →+* A) :=
  hilbIdeal_eq _ _ (toSubmodule_augPoint σ).symm

/-- **Naturality of `augPoint` under base change.** -/
@[simp] theorem map_augPoint (f : A →ₐ[R] B) (σ : S →ₐ[R] A) :
    map f (augPoint σ) = augPoint (f.comp σ) := by
  apply Grassmannian.ext
  rw [← restrictScalars_hilbIdeal (map f (augPoint σ))
      (hilbIdealLocus_map_eq_bot (hilbIdealLocus_augPoint σ) f),
    ← restrictScalars_hilbIdeal (augPoint (f.comp σ)) (hilbIdealLocus_augPoint (f.comp σ))]
  congr 1
  rw [← span_toSubmodule_eq_hilbIdeal (map f (augPoint σ)) _,
    span_toSubmodule_map, span_toSubmodule_eq_hilbIdeal (augPoint σ) (hilbIdealLocus_augPoint σ),
    hilbIdeal_augPoint, hilbIdeal_augPoint]
  refine le_antisymm (Ideal.map_le_iff_le_comap.2 fun z hz ↦ ?_) fun w hw ↦ ?_
  · rw [RingHom.mem_ker, AlgHom.coe_toRingHom] at hz
    rw [Ideal.mem_comap, RingHom.mem_ker, AlgHom.coe_toRingHom, AlgHom.coe_toRingHom]
    have hcomp (x : A ⊗[R] S) :
        Algebra.TensorProduct.productLeftAlgHom (Algebra.ofId B B) (f.comp σ)
          (Algebra.TensorProduct.map f (AlgHom.id R S) x) =
        f (Algebra.TensorProduct.productLeftAlgHom (Algebra.ofId A A) σ x) := by
      induction x using TensorProduct.inductionOn with
      | tmul a s => simp
      | add u v hu hv => rw [map_add, map_add, map_add, map_add, hu, hv]
    rw [hcomp, hz, map_zero]
  · rw [RingHom.mem_ker, AlgHom.coe_toRingHom] at hw
    have hmem :
        w - Algebra.TensorProduct.productLeftAlgHom (Algebra.ofId B B) (f.comp σ) w ⊗ₜ[R] (1 : S) ∈
          Ideal.map (Algebra.TensorProduct.map f (AlgHom.id R S) : A ⊗[R] S →+* B ⊗[R] S)
            (RingHom.ker (Algebra.TensorProduct.productLeftAlgHom (Algebra.ofId A A) σ :
              A ⊗[R] S →+* A)) := by
      clear hw
      induction w using TensorProduct.inductionOn with
      | tmul b s =>
        have hs : (1 : B) ⊗ₜ[R] s - f (σ s) ⊗ₜ[R] (1 : S) ∈
            Ideal.map (Algebra.TensorProduct.map f (AlgHom.id R S) : A ⊗[R] S →+* B ⊗[R] S)
              (RingHom.ker (Algebra.TensorProduct.productLeftAlgHom (Algebra.ofId A A) σ :
                A ⊗[R] S →+* A)) := by
          simpa using Ideal.mem_map_of_mem
            (Algebra.TensorProduct.map f (AlgHom.id R S) : A ⊗[R] S →+* B ⊗[R] S)
            (by simp : (1 : A) ⊗ₜ[R] s - σ s ⊗ₜ[R] (1 : S) ∈
              RingHom.ker (Algebra.TensorProduct.productLeftAlgHom (Algebra.ofId A A) σ :
                A ⊗[R] S →+* A))
        simpa [mul_sub, Algebra.TensorProduct.tmul_mul_tmul] using
          Ideal.mul_mem_left _ (b ⊗ₜ[R] (1 : S)) hs
      | add x y hx hy =>
        simpa [map_add, add_tmul, add_sub_add_comm] using Ideal.add_mem _ hx hy
    rwa [hw, zero_tmul, sub_zero] at hmem

private noncomputable def rankOneAlgInv {Q : Type*} [CommRing Q] [Algebra A Q]
    [Module.Finite A Q] [Module.Projective A Q] (q : Q) : A :=
  LinearMap.projectiveDet (LinearMap.mulLeft A q)

private theorem rankOneAlgInv_algebraMap {Q : Type*} [CommRing Q] [Algebra A Q]
    [Module.Finite A Q] [Module.Projective A Q]
    (hQ : ∀ p : PrimeSpectrum A, Module.rankAtStalk (R := A) Q p = 1) (a : A) :
    rankOneAlgInv (algebraMap A Q a) = a := by
  have hmul : LinearMap.mulLeft A (algebraMap A Q a) = a • LinearMap.id := by
    ext x; simp [Algebra.smul_def]
  rw [rankOneAlgInv, hmul, LinearMap.projectiveDet_smul_id hQ, pow_one]

private theorem algebraMap_rankOneAlgInv {Q : Type*} [CommRing Q] [Algebra A Q]
    [Module.Finite A Q] [Module.Projective A Q]
    (hQ : ∀ p : PrimeSpectrum A, Module.rankAtStalk (R := A) Q p = 1) (q : Q) :
    algebraMap A Q (rankOneAlgInv q) = q := by
  simpa [rankOneAlgInv, Algebra.smul_def] using
    congr($(LinearMap.eq_projectiveDet_smul_id hQ (LinearMap.mulLeft A q)) 1).symm

/-- **Structure map bijectivity at rank `1`.** For any `N : G(1, A ⊗[R] S; A)` with
`N.hilbIdealLocus = ⊥`, `algebraMap A ((A ⊗[R] S) ⧸ N.hilbIdeal hN)` is bijective. -/
theorem bijective_algebraMap_quotient_hilbIdeal (N : G(1, A ⊗[R] S; A))
    (hN : N.hilbIdealLocus = ⊥) :
    Function.Bijective (algebraMap A ((A ⊗[R] S) ⧸ N.hilbIdeal hN)) :=
  ⟨Function.LeftInverse.injective
      (rankOneAlgInv_algebraMap (rankAtStalk_quotient_hilbIdeal N hN)),
    Function.RightInverse.surjective
      (algebraMap_rankOneAlgInv (rankAtStalk_quotient_hilbIdeal N hN))⟩

/-- Canonical `A`-algebra isomorphism `A ≃ₐ[A] ((A ⊗[R] S) ⧸ N.hilbIdeal hN)` for a rank-`1`
ideal-locus point `(N, hN)`, with explicit inverse given by `LinearMap.projectiveDet`. -/
noncomputable def quotHilbIdealOneAlgEquiv (N : G(1, A ⊗[R] S; A)) (hN : N.hilbIdealLocus = ⊥) :
    A ≃ₐ[A] ((A ⊗[R] S) ⧸ N.hilbIdeal hN) where
  __ := Algebra.ofId A ((A ⊗[R] S) ⧸ N.hilbIdeal hN)
  invFun := rankOneAlgInv
  left_inv := rankOneAlgInv_algebraMap (rankAtStalk_quotient_hilbIdeal N hN)
  right_inv := algebraMap_rankOneAlgInv (rankAtStalk_quotient_hilbIdeal N hN)

/-- Forward evaluation of `quotHilbIdealOneAlgEquiv N hN` as `algebraMap`. -/
@[simp] theorem quotHilbIdealOneAlgEquiv_apply (N : G(1, A ⊗[R] S; A)) (hN : N.hilbIdealLocus = ⊥)
    (a : A) :
    quotHilbIdealOneAlgEquiv N hN a = algebraMap A ((A ⊗[R] S) ⧸ N.hilbIdeal hN) a := (rfl)

/-- Explicit formula for `(quotHilbIdealOneAlgEquiv N hN).symm` via `LinearMap.projectiveDet`. -/
theorem quotHilbIdealOneAlgEquiv_symm_apply (N : G(1, A ⊗[R] S; A)) (hN : N.hilbIdealLocus = ⊥)
    (q : (A ⊗[R] S) ⧸ N.hilbIdeal hN) :
    (quotHilbIdealOneAlgEquiv N hN).symm q =
      LinearMap.projectiveDet (LinearMap.mulLeft A q) := (rfl)

/-- **Natural bijection between `R`-algebra homomorphisms `S →ₐ[R] A` and rank-`1` ideal-locus
points of `G(1, A ⊗[R] S; A)`.** -/
noncomputable def rankOneHilbPointEquiv :
    (S →ₐ[R] A) ≃ {N : G(1, A ⊗[R] S; A) // N.hilbIdealLocus = ⊥} where
  toFun σ := ⟨augPoint σ, hilbIdealLocus_augPoint σ⟩
  invFun N :=
    ((quotHilbIdealOneAlgEquiv N.val N.property).symm.toAlgHom.restrictScalars R).comp
      ((Ideal.Quotient.mkₐ R (N.val.hilbIdeal N.property)).comp Algebra.TensorProduct.includeRight)
  left_inv σ := by
    ext s; apply (quotHilbIdealOneAlgEquiv (augPoint σ) (hilbIdealLocus_augPoint σ)).injective
    simp only [AlgHom.comp_apply, AlgHom.restrictScalars_apply, AlgEquiv.coe_toAlgHom,
      AlgEquiv.apply_symm_apply, Ideal.Quotient.mkₐ_eq_mk, Algebra.TensorProduct.includeRight_apply,
      quotHilbIdealOneAlgEquiv_apply, Algebra.algebraMap_eq_smul_one]
    change Ideal.Quotient.mk _ ((1 : A) ⊗ₜ[R] s) = Ideal.Quotient.mk _ (σ s • (1 : A ⊗[R] S))
    rw [Ideal.Quotient.eq, Algebra.TensorProduct.one_def, smul_tmul', smul_eq_mul, mul_one,
      mem_hilbIdeal]
    exact one_tmul_sub_tmul_one_mem_augPoint σ s
  right_inv N := by
    ext1; apply Grassmannian.ext; ext z
    let e := quotHilbIdealOneAlgEquiv N.val N.property
    let σN : S →ₐ[R] A := (e.symm.toAlgHom.restrictScalars R).comp
      ((Ideal.Quotient.mkₐ R (N.val.hilbIdeal N.property)).comp Algebra.TensorProduct.includeRight)
    have hcomp : e.toAlgHom.comp (Algebra.TensorProduct.productLeftAlgHom (Algebra.ofId A A) σN) =
        Ideal.Quotient.mkₐ A (N.val.hilbIdeal N.property) := by
      apply Algebra.TensorProduct.ext
      · ext
      · ext s; simp [σN, e]
    have hz : e (Algebra.TensorProduct.productLeftAlgHom (Algebra.ofId A A) σN z) =
        Ideal.Quotient.mk (N.val.hilbIdeal N.property) z := congrFun (congrArg DFunLike.coe hcomp) z
    rw [mem_augPoint_iff, ← map_eq_zero_iff e e.injective, hz, Ideal.Quotient.eq_zero_iff_mem,
      mem_hilbIdeal]

/-- Definitional forward map of `Module.Grassmannian.rankOneHilbPointEquiv`. -/
theorem rankOneHilbPointEquiv_def (σ : S →ₐ[R] A) :
    rankOneHilbPointEquiv σ = ⟨augPoint σ, hilbIdealLocus_augPoint σ⟩ := (rfl)

/-- Underlying Grassmannian point of `rankOneHilbPointEquiv σ`. -/
@[simp] theorem rankOneHilbPointEquiv_apply_coe (σ : S →ₐ[R] A) :
    (rankOneHilbPointEquiv σ).val = augPoint σ := (rfl)

/-- Image of `rankOneHilbPointEquiv.symm N s` in the rank-`1` quotient algebra is `[1 ⊗ₜ[R] s]`. -/
@[simp] theorem algebraMap_rankOneHilbPointEquiv_symm_apply
    (N : {N : G(1, A ⊗[R] S; A) // N.hilbIdealLocus = ⊥}) (s : S) :
    algebraMap A ((A ⊗[R] S) ⧸ N.val.hilbIdeal N.property) (rankOneHilbPointEquiv.symm N s) =
      Ideal.Quotient.mk (N.val.hilbIdeal N.property) ((1 : A) ⊗ₜ[R] s) :=
  AlgEquiv.apply_symm_apply (quotHilbIdealOneAlgEquiv N.val N.property) _

/-- **Naturality of `rankOneHilbPointEquiv.symm` under base change.** -/
@[simp] theorem rankOneHilbPointEquiv_symm_map (f : A →ₐ[R] B)
    (N : {N : G(1, A ⊗[R] S; A) // N.hilbIdealLocus = ⊥}) :
    rankOneHilbPointEquiv.symm ⟨map f N.val, hilbIdealLocus_map_eq_bot N.property f⟩ =
      f.comp (rankOneHilbPointEquiv.symm N) := by
  apply rankOneHilbPointEquiv.injective; ext1
  rw [Equiv.apply_symm_apply, rankOneHilbPointEquiv_apply_coe, ← map_augPoint]
  exact congrArg (map f) (congrArg Subtype.val (rankOneHilbPointEquiv.apply_symm_apply N)).symm

end RankOnePoints

section RankOneScheme

variable (R S : Type u) [CommRing R] [CommRing S] [Algebra R S]

/-- The canonical morphism `Ψ : Spec S ⟶ hilbScheme R S 1` classifying
`augPoint (AlgHom.id R S)`. -/
noncomputable def specToHilbOne : Spec (.of S) ⟶ hilbScheme R S 1 :=
  (schemeHilbIdealLocusHomEquiv R S 1 S ⟨augPoint (AlgHom.id R S), hilbIdealLocus_augPoint _⟩).val

/-- Definitional expansion of `Module.Grassmannian.specToHilbOne`. -/
theorem specToHilbOne_def : specToHilbOne R S =
    (schemeHilbIdealLocusHomEquiv R S 1 S
      ⟨augPoint (AlgHom.id R S), hilbIdealLocus_augPoint _⟩).val := (rfl)

/-- Postcomposing `specToHilbOne R S` with `hilbToGrassmannian R S 1` gives
`toSchemeHom (augPoint (AlgHom.id R S))`. -/
@[reassoc (attr := simp)] theorem specToHilbOne_hilbToGrassmannian :
    specToHilbOne R S ≫ hilbToGrassmannian R S 1 = toSchemeHom (augPoint (AlgHom.id R S)) :=
  schemeHilbIdealLocusHomEquiv_apply_comp_hilbToGrassmannian _

/-- Compatibility of `specToHilbOne R S` with structure morphisms over `Spec R`. -/
@[reassoc (attr := simp)] theorem specToHilbOne_hilbToSpec :
    specToHilbOne R S ≫ hilbToSpec R S 1 = Spec.map (CommRingCat.ofHom (algebraMap R S)) :=
  schemeHilbIdealLocusHomEquiv_apply_comp_hilbToSpec _

/-- Precomposing `specToHilbOne R S` with `Spec.map σ` classifies `augPoint σ`. -/
theorem specMap_comp_specToHilbOne {A : Type u} [CommRing A] [Algebra R A] (σ : S →ₐ[R] A) :
    Spec.map (CommRingCat.ofHom (σ : S →+* A)) ≫ specToHilbOne R S =
      (schemeHilbIdealLocusHomEquiv R S 1 A ⟨augPoint σ, hilbIdealLocus_augPoint σ⟩).val := by
  apply (cancel_mono (hilbToGrassmannian R S 1)).1
  rw [Category.assoc, specToHilbOne_hilbToGrassmannian,
    schemeHilbIdealLocusHomEquiv_apply_comp_hilbToGrassmannian, ← toSchemeHom_map, map_augPoint,
    AlgHom.comp_id]

private noncomputable def specLiftOfHilbOne {C : CommRingCat.{u}}
    (h : Spec C ⟶ hilbScheme R S 1) : Spec C ⟶ Spec (.of S) :=
  let inst : Algebra R C := (Spec.preimage (h ≫ hilbToSpec R S 1)).hom.toAlgebra
  let hh : @Eq (Spec C ⟶ Spec (.of R)) (h ≫ hilbToSpec R S 1)
      (@Spec.map (.of R) C (@CommRingCat.ofHom R C _ _ (@algebraMap R C _ _ inst))) :=
    (Spec.map_preimage _).symm
  let N := @schemeHilbIdealLocusHomEquiv R S _ _ _ 1 C _ inst |>.symm ⟨h, hh⟩
  Spec.map (CommRingCat.ofHom (@rankOneHilbPointEquiv R _ S _ _ C _ inst |>.symm N).toRingHom)

private theorem specLiftOfHilbOne_comp {C : CommRingCat.{u}} (h : Spec C ⟶ hilbScheme R S 1) :
    specLiftOfHilbOne R S h ≫ specToHilbOne R S = h := by
  let inst : Algebra R C := (Spec.preimage (h ≫ hilbToSpec R S 1)).hom.toAlgebra
  let hh : @Eq (Spec C ⟶ Spec (.of R)) (h ≫ hilbToSpec R S 1)
      (@Spec.map (.of R) C (@CommRingCat.ofHom R C _ _ (@algebraMap R C _ _ inst))) :=
    (Spec.map_preimage _).symm
  let N := @schemeHilbIdealLocusHomEquiv R S _ _ _ 1 C _ inst |>.symm ⟨h, hh⟩
  let σ : @AlgHom R S C _ _ _ _ inst := @rankOneHilbPointEquiv R _ S _ _ C _ inst |>.symm N
  change Spec.map (CommRingCat.ofHom σ.toRingHom) ≫ specToHilbOne R S = h
  exact (@specMap_comp_specToHilbOne R S _ _ _ C _ inst σ).trans <|
    (congrArg (fun M ↦ (@schemeHilbIdealLocusHomEquiv R S _ _ _ 1 C _ inst M).val)
      ((@rankOneHilbPointEquiv R _ S _ _ C _ inst).apply_symm_apply N)).trans <|
    congrArg Subtype.val ((@schemeHilbIdealLocusHomEquiv R S _ _ _ 1 C _ inst).apply_symm_apply _)

private theorem specToHilbOne_cancel_right {C : CommRingCat.{u}}
    (g₁ g₂ : Spec C ⟶ Spec (.of S)) (h : g₁ ≫ specToHilbOne R S = g₂ ≫ specToHilbOne R S) :
    g₁ = g₂ := by
  let inst : Algebra R C :=
    (Spec.preimage ((g₁ ≫ specToHilbOne R S) ≫ hilbToSpec R S 1)).hom.toAlgebra
  have hR : (g₁ ≫ specToHilbOne R S) ≫ hilbToSpec R S 1 =
      @Spec.map (.of R) C (@CommRingCat.ofHom R C _ _ (@algebraMap R C _ _ inst)) :=
    (Spec.map_preimage _).symm
  obtain ⟨φ₁, rfl⟩ := Spec.map_surjective g₁
  obtain ⟨φ₂, rfl⟩ := Spec.map_surjective g₂
  have hφ₁ : CommRingCat.ofHom (algebraMap R S) ≫ φ₁ =
      @CommRingCat.ofHom R C _ _ (@algebraMap R C _ _ inst) :=
    Spec.map_injective (by rw [Spec.map_comp, ← specToHilbOne_hilbToSpec, ← Category.assoc, hR])
  have hφ₂ : CommRingCat.ofHom (algebraMap R S) ≫ φ₂ =
      @CommRingCat.ofHom R C _ _ (@algebraMap R C _ _ inst) :=
    Spec.map_injective
      (by rw [Spec.map_comp, ← specToHilbOne_hilbToSpec, ← Category.assoc, ← h, hR])
  let σ₁ : @AlgHom R S C _ _ _ _ inst :=
    { toRingHom := φ₁.hom
      commutes' := fun r ↦ congr(($hφ₁).hom r) }
  let σ₂ : @AlgHom R S C _ _ _ _ inst :=
    { toRingHom := φ₂.hom
      commutes' := fun r ↦ congr(($hφ₂).hom r) }
  have heq : (@schemeHilbIdealLocusHomEquiv R S _ _ _ 1 C _ inst
      (@rankOneHilbPointEquiv R _ S _ _ C _ inst σ₁)).val =
      (@schemeHilbIdealLocusHomEquiv R S _ _ _ 1 C _ inst
        (@rankOneHilbPointEquiv R _ S _ _ C _ inst σ₂)).val :=
    (@specMap_comp_specToHilbOne R S _ _ _ C _ inst σ₁).symm.trans
      (h.trans (@specMap_comp_specToHilbOne R S _ _ _ C _ inst σ₂))
  have hσ : σ₁ = σ₂ := (@rankOneHilbPointEquiv R _ S _ _ C _ inst).injective
    ((@schemeHilbIdealLocusHomEquiv R S _ _ _ 1 C _ inst).injective (Subtype.ext heq))
  rw [show φ₁ = φ₂ from CommRingCat.Hom.ext (congrArg AlgHom.toRingHom hσ)]

/-- The canonical morphism `Φ : hilbScheme R S 1 ⟶ Spec (.of S)` glued across the affine open cover
of `hilbScheme R S 1` from `rankOneHilbPointEquiv.symm`. -/
noncomputable def hilbOneToSpec : hilbScheme R S 1 ⟶ Spec (.of S) :=
  (hilbScheme R S 1).affineCover.glueMorphisms
    (fun i ↦ specLiftOfHilbOne R S ((hilbScheme R S 1).affineCover.f i))
    fun (i j : (hilbScheme R S 1).affineCover.I₀) ↦
      let f₁ := (hilbScheme R S 1).affineCover.f i
      let f₂ := (hilbScheme R S 1).affineCover.f j
      let O : Scheme.{u} := pullback f₁ f₂
      have heq : (pullback.fst f₁ f₂ ≫ specLiftOfHilbOne R S f₁) ≫ specToHilbOne R S =
          (pullback.snd f₁ f₂ ≫ specLiftOfHilbOne R S f₂) ≫ specToHilbOne R S :=
        (Category.assoc _ _ _).trans <|
          (congrArg (pullback.fst f₁ f₂ ≫ ·) (specLiftOfHilbOne_comp R S f₁)).trans <|
            pullback.condition.trans <|
              (congrArg (pullback.snd f₁ f₂ ≫ ·) (specLiftOfHilbOne_comp R S f₂).symm).trans
                (Category.assoc _ _ _).symm
      O.affineCover.hom_ext _ _ fun l ↦ specToHilbOne_cancel_right R S _ _ <|
        (Category.assoc _ _ _).trans <|
          (congrArg (O.affineCover.f l ≫ ·) heq).trans (Category.assoc _ _ _).symm

/-- `hilbOneToSpec R S` is left-inverse to `specToHilbOne R S`. -/
@[reassoc (attr := simp)] theorem hilbOneToSpec_specToHilbOne :
    hilbOneToSpec R S ≫ specToHilbOne R S = 𝟙 (hilbScheme R S 1) :=
  (hilbScheme R S 1).affineCover.hom_ext _ _ fun i ↦
    (Category.assoc _ _ _).symm.trans <|
      (congrArg (· ≫ specToHilbOne R S)
        ((hilbScheme R S 1).affineCover.ι_glueMorphisms _ _ i)).trans <|
        (specLiftOfHilbOne_comp R S _).trans (Category.comp_id _).symm

/-- `specToHilbOne R S` is left-inverse to `hilbOneToSpec R S`. -/
@[reassoc (attr := simp)] theorem specToHilbOne_hilbOneToSpec :
    specToHilbOne R S ≫ hilbOneToSpec R S = 𝟙 (Spec (.of S)) := by
  refine specToHilbOne_cancel_right R S _ _ ?_
  rw [Category.assoc, hilbOneToSpec_specToHilbOne, Category.comp_id, Category.id_comp]

/-- Compatibility of `hilbOneToSpec R S` with structure morphisms over `Spec R`. -/
@[reassoc (attr := simp)] theorem hilbOneToSpec_specMap_algebraMap :
    hilbOneToSpec R S ≫ Spec.map (CommRingCat.ofHom (algebraMap R S)) = hilbToSpec R S 1 := by
  rw [← specToHilbOne_hilbToSpec, hilbOneToSpec_specToHilbOne_assoc]

/-- **Canonical scheme isomorphism `Hilb^1_{S/R} ≅ Spec S`.** -/
noncomputable def hilbOneIsoSpec : hilbScheme R S 1 ≅ Spec (.of S) :=
  ⟨hilbOneToSpec R S, specToHilbOne R S, hilbOneToSpec_specToHilbOne R S,
    specToHilbOne_hilbOneToSpec R S⟩

/-- Forward morphism of `hilbOneIsoSpec R S`. -/
@[simp] theorem hilbOneIsoSpec_hom : (hilbOneIsoSpec R S).hom = hilbOneToSpec R S := (rfl)

/-- Inverse morphism of `hilbOneIsoSpec R S`. -/
@[simp] theorem hilbOneIsoSpec_inv : (hilbOneIsoSpec R S).inv = specToHilbOne R S := (rfl)

/-- `hilbOneToSpec R S : hilbScheme R S 1 ⟶ Spec (.of S)` is an isomorphism. -/
instance isIso_hilbOneToSpec : IsIso (hilbOneToSpec R S) := (hilbOneIsoSpec R S).isIso_hom

/-- `specToHilbOne R S : Spec (.of S) ⟶ hilbScheme R S 1` is an isomorphism. -/
instance isIso_specToHilbOne : IsIso (specToHilbOne R S) := (hilbOneIsoSpec R S).isIso_inv

/-- **Canonical isomorphism `Hilb^1_{S/R} ≅ Spec S` in `Over (Spec R)`.** -/
noncomputable def hilbOneOverIsoSpec :
    Over.mk (hilbToSpec R S 1) ≅ Over.mk (Spec.map (CommRingCat.ofHom (algebraMap R S))) :=
  Over.isoMk (hilbOneIsoSpec R S) (hilbOneToSpec_specMap_algebraMap R S)

/-- Underlying forward scheme morphism of `hilbOneOverIsoSpec R S`. -/
@[simp] theorem hilbOneOverIsoSpec_hom_left :
    (hilbOneOverIsoSpec R S).hom.left = hilbOneToSpec R S := (rfl)

/-- Underlying inverse scheme morphism of `hilbOneOverIsoSpec R S`. -/
@[simp] theorem hilbOneOverIsoSpec_inv_left :
    (hilbOneOverIsoSpec R S).inv.left = specToHilbOne R S := (rfl)

/-- When `S = R`, `hilbToGrassmannian R R 1` is an isomorphism. -/
instance isIso_hilbToGrassmannian_self_one : IsIso (hilbToGrassmannian R R 1) := by
  have hSpec : IsIso (toSpec R R 1) := by
    rw [← topRankIsoSpec_hom (R := R) (M := R) (n := 1) rankAtStalk_self_apply]; infer_instance
  have hHilb : IsIso (hilbToGrassmannian R R 1 ≫ toSpec R R 1) := by
    rw [hilbToGrassmannian_toSpec, ← hilbOneToSpec_specMap_algebraMap]
    have hid : CommRingCat.ofHom (algebraMap R R) = 𝟙 (CommRingCat.of R) :=
      CommRingCat.Hom.ext (RingHom.ext fun _ ↦ rfl)
    rw [hid, Spec.map_id, Category.comp_id]; infer_instance
  exact IsIso.of_isIso_comp_right (hilbToGrassmannian R R 1) (toSpec R R 1)

/-- When `S = R`, the Hilbert ideal-locus sheaf `schemeHilbIdealLocus R R 1` vanishes. -/
@[simp] theorem schemeHilbIdealLocus_self_one : schemeHilbIdealLocus R R 1 = ⊥ :=
  (isIso_hilbToGrassmannian_iff (R := R) (S := R) (k := 1)).1 inferInstance

end RankOneScheme

section RankOneStrictnessWitness

open Polynomial

private noncomputable def coeffOneIntMap : ℤ ⊗[ℤ] ℤ[X] →ₗ[ℤ] ℤ :=
  (lcoeff ℤ 1).comp (Algebra.TensorProduct.lid ℤ ℤ[X]).toLinearMap

private theorem coeffOneIntMap_tmul (a : ℤ) (f : ℤ[X]) :
    coeffOneIntMap (a ⊗ₜ[ℤ] f) = a * f.coeff 1 := by
  change (lcoeff ℤ 1) (a • f) = a * f.coeff 1; rw [map_smul, lcoeff_apply, smul_eq_mul]

private theorem coeffOneIntMap_surjective : Function.Surjective coeffOneIntMap :=
  fun a ↦ ⟨a ⊗ₜ[ℤ] X, by simp [coeffOneIntMap_tmul]⟩

/-- Rank-`1` non-ideal witness in `G(1, ℤ ⊗[ℤ] ℤ[X]; ℤ)`: the kernel of `1 ⊗ₜ f ↦ f.coeff 1`. -/
noncomputable def intPolyCoeffOnePoint : G(1, ℤ ⊗[ℤ] ℤ[X]; ℤ) :=
  ofSurjective coeffOneIntMap coeffOneIntMap_surjective rankAtStalk_self_apply

/-- Membership characterization for `intPolyCoeffOnePoint`: `z` lies in its underlying submodule
iff the degree-`1` coefficient of its image in `ℤ[X]` vanishes. -/
@[simp] theorem mem_intPolyCoeffOnePoint_iff {z : ℤ ⊗[ℤ] ℤ[X]} :
    z ∈ intPolyCoeffOnePoint.toSubmodule ↔
      (Algebra.TensorProduct.lid ℤ ℤ[X] z).coeff 1 = 0 := by
  rw [intPolyCoeffOnePoint, toSubmodule_ofSurjective, LinearMap.mem_ker]; rfl

/-- `intPolyCoeffOnePoint` has unit ideal-multiplication content locus `hilbIdealLocus = ⊤`. -/
@[simp] theorem hilbIdealLocus_intPolyCoeffOnePoint : intPolyCoeffOnePoint.hilbIdealLocus = ⊤ := by
  rw [Ideal.eq_top_iff_one]
  have hker : intPolyCoeffOnePoint.toSubmodule ≤ LinearMap.ker coeffOneIntMap := by
    rw [intPolyCoeffOnePoint, toSubmodule_ofSurjective]
  let φ : Module.Dual ℤ ((ℤ ⊗[ℤ] ℤ[X]) ⧸ intPolyCoeffOnePoint.toSubmodule) :=
    intPolyCoeffOnePoint.toSubmodule.liftQ coeffOneIntMap hker
  let z : ℤ ⊗[ℤ] ℤ[X] := (1 : ℤ) ⊗ₜ[ℤ] (1 : ℤ[X])
  have hz : z ∈ intPolyCoeffOnePoint.toSubmodule := by simp [z, coeff_one]
  have heval : φ (intPolyCoeffOnePoint.toSubmodule.mkQ (((1 : ℤ) ⊗ₜ[ℤ] X) * z)) = 1 := by
    change coeffOneIntMap (((1 : ℤ) ⊗ₜ[ℤ] X) * z) = 1
    rw [Algebra.TensorProduct.tmul_mul_tmul, one_mul, mul_one, coeffOneIntMap_tmul, coeff_X_one,
      mul_one]
  exact heval ▸ apply_mkQ_mul_mem_hilbIdealLocus φ X hz

/-- The ideal-multiplication content locus of `intPolyCoeffOnePoint` is nonzero (`≠ ⊥`). -/
theorem hilbIdealLocus_intPolyCoeffOnePoint_ne_bot :
    intPolyCoeffOnePoint.hilbIdealLocus ≠ ⊥ := by
  rw [hilbIdealLocus_intPolyCoeffOnePoint]; exact top_ne_bot

/-- Over `R = ℤ` and `S = ℤ[X]`, `schemeHilbIdealLocus ℤ ℤ[X] 1 ≠ ⊥`. -/
theorem schemeHilbIdealLocus_int_polynomial_one_ne_bot :
    schemeHilbIdealLocus ℤ ℤ[X] 1 ≠ ⊥ :=
  fun hbot ↦ hilbIdealLocus_intPolyCoeffOnePoint_ne_bot
    ((schemeHilbIdealLocus_le_ker_toSchemeHom_iff (R := ℤ) (S := ℤ[X]) intPolyCoeffOnePoint).1
      (hbot ▸ bot_le))

/-- **Strictness of `Hilb^1_{ℤ[X]/ℤ} ↪ Gr_ℤ(1, ℤ[X])`.** -/
theorem not_isIso_hilbToGrassmannian_int_polynomial_one :
    ¬ IsIso (hilbToGrassmannian ℤ ℤ[X] 1) := by
  rw [isIso_hilbToGrassmannian_iff]; exact schemeHilbIdealLocus_int_polynomial_one_ne_bot

/-- Positive rank-`1` witness over `ℤ`: when `S = ℤ`, `hilbToGrassmannian ℤ ℤ 1` is an
isomorphism. -/
theorem isIso_hilbToGrassmannian_int_one : IsIso (hilbToGrassmannian ℤ ℤ 1) :=
  inferInstance

end RankOneStrictnessWitness

end Module.Grassmannian
