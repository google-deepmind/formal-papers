module

public import PaperLib.AlgebraicGeometry.ResolutionOfSingularities.MarkedIdeal
public import TauCeti.AlgebraicGeometry.SmoothPair.AlgebraicChart.Map

import Mathlib.Algebra.Polynomial.SpecificDegree
import TauCeti.Algebra.Regular.SMul
import TauCeti.AlgebraicGeometry.IdealSheaf.Reduced
import TauCeti.AlgebraicGeometry.Morphisms.Smooth.EtaleCoordinates
import TauCeti.RingTheory.Derivation.FormallyEtale
import TauCeti.RingTheory.Derivation.Localization

/-!
# Normal Crossings Divisors, Log Resolutions, and Coordinate Hyperplane Blowup Charts

This module develops algebraic normal crossings divisors
  (`Scheme.IdealSheafData.IsNormalCrossings`)
and logarithmic resolutions (`IsLogResolution`) on schemes over a field
  `K`,
  proves their Cartier,
reduced-subscheme, smooth-locus, étale-pullback, and open-restriction properties, constructs the
explicit polynomial presentation (`coordBlowupAlgEquiv`) and normal crossings chart
(`coordBlowupAlgebraicChart`) on every affine Rees chart of a coordinate subspace blowup of `𝔸ⁿ_K`
with respect to a coordinate hyperplane boundary, and gives concrete witnesses on `𝔸²_ℚ`.

## Main declarations

* `AlgebraicGeometry.Scheme.IdealSheafData`: `IsNormalCrossings`, `isEffectiveCartier`,
  `isReduced_subscheme`, `radical_eq`, `smooth_over`, `isRegular`, `isNormalCrossings_top_iff`,
  `comap_of_etale`, `comap_of_isOpenImmersion`.
* `AlgebraicGeometry`: `IsLogResolution`, `isLogResolution_top_iff`,
  `IsPrincipalization.morphismRestrict`,
    `IsLogResolution.morphismRestrict`,
    `coordBoundaryIdeal`,
  `coordCenterIdeal`, `coordBlowupAlgEquiv`, `coordBlowupAlgebraicChart`,
  `affinePlanePrincipalIdealSheafRat`, `isNormalCrossings_coordCross_affinePlaneRat`,
  `not_isNormalCrossings_doubledAxis_affinePlaneRat`,
  `not_isNormalCrossings_cuspidalCubic_affinePlaneRat`.
-/

public section
universe u
open CategoryTheory CategoryTheory.Limits IsLocalRing TopologicalSpace
open TauCeti.AlgebraicGeometry TauCeti.Localization TauCeti.SmoothPair

namespace AlgebraicGeometry
private lemma map_ringEquiv_eq_comap_symm {R S : Type*} [CommRing R] [CommRing S]
    (e : R ≃+* S) (I : Ideal R) : I.map e.toRingHom = I.comap e.symm.toRingHom := by
  ext a; exact ⟨fun ha ↦ by
    have hmem := Ideal.mem_map_of_mem e.symm.toRingHom ha
    rwa [Ideal.map_map, e.symm_toRingHom_comp_toRingHom, Ideal.map_id] at hmem,
    fun ha ↦ by simpa using Ideal.mem_map_of_mem e.toRingHom (Ideal.mem_comap.mp ha)⟩

namespace Scheme.IdealSheafData
section Definitions
variable (K : Type u) [Field K] {X : Scheme.{u}} [Scheme.Over X (Spec (.of K))]
/-- A quasi-coherent ideal sheaf `D` on a `K`-scheme `X` is an *algebraic normal crossings divisor*
over `K` if every `x : X` admits an affine open `U ∋ x` and an `AlgebraicChart` for `D.ideal U`. -/
def _root_.PaperLib.AlgebraicGeometry.ResolutionOfSingularities.IsNormalCrossings
  (D : X.IdealSheafData) : Prop :=
  ∀ x : X, ∃ U : X.affineOpens, x ∈ U.val ∧ Nonempty (AlgebraicChart K
    (((Scheme.ΓSpecIso (.of K)).inv ≫ (X ↘ Spec (.of K)).appLE ⊤ U.val le_top).hom) (D.ideal U))

/-- Definitional unfolding of `Scheme.IdealSheafData.IsNormalCrossings`. -/
theorem isNormalCrossings_def (D : X.IdealSheafData) :
    (PaperLib.AlgebraicGeometry.ResolutionOfSingularities.IsNormalCrossings K D) = ∀ x : X,
      ∃ U : X.affineOpens, x ∈ U.val ∧ Nonempty (AlgebraicChart K
      (((Scheme.ΓSpecIso (.of K)).inv ≫ (X ↘ Spec (.of K)).appLE ⊤ U.val le_top).hom)
          (D.ideal U)) :=
  by rfl

/-- Characterization of `Scheme.IdealSheafData.IsNormalCrossings`. -/
@[grind =] theorem
  _root_.PaperLib.AlgebraicGeometry.ResolutionOfSingularities.isNormalCrossings_iff
  (D : X.IdealSheafData) :
    (PaperLib.AlgebraicGeometry.ResolutionOfSingularities.IsNormalCrossings K D) ↔ ∀ x : X,
      ∃ U : X.affineOpens, x ∈ U.val ∧ Nonempty (AlgebraicChart K
      (((Scheme.ΓSpecIso (.of K)).inv ≫ (X ↘ Spec (.of K)).appLE ⊤ U.val le_top).hom)
          (D.ideal U)) :=
  Iff.rfl

/-- Characterization of `D.IsNormalCrossings K` via `Scheme.baseRingToStructurePresheaf K`. -/
theorem isNormalCrossings_iff_baseRingToStructurePresheaf (D : X.IdealSheafData) :
    (PaperLib.AlgebraicGeometry.ResolutionOfSingularities.IsNormalCrossings K D) ↔ ∀ x : X,
      ∃ U : X.affineOpens, x ∈ U.val ∧
      Nonempty (AlgebraicChart K (((X.baseRingToStructurePresheaf K).app (.op U.val)).hom)
        (D.ideal U)) := by
  simp only [PaperLib.AlgebraicGeometry.ResolutionOfSingularities.isNormalCrossings_iff,
    X.baseRingToStructurePresheaf_app_eq_appLE K]
end Definitions

end Scheme.IdealSheafData
end AlgebraicGeometry
namespace PaperLib.AlgebraicGeometry.ResolutionOfSingularities.IsNormalCrossings
open _root_.AlgebraicGeometry
section
variable {K : Type u} [Field K] {X : Scheme.{u}} [Scheme.Over X (Spec (.of K))]
/-- Local refinement of normal crossings charts into any prescribed open neighborhood `W`
of `x`. -/
theorem exists_algebraicChart_le
  {D : X.IdealSheafData}
    (hD : (PaperLib.AlgebraicGeometry.ResolutionOfSingularities.IsNormalCrossings K D))
      (W : X.Opens) {x : X} (hx : x ∈ W) :
    ∃ U : X.affineOpens, U.val ≤ W ∧ x ∈ U.val ∧ Nonempty (AlgebraicChart K
      (((Scheme.ΓSpecIso (.of K)).inv ≫ (X ↘ Spec (.of K)).appLE ⊤ U.val le_top).hom)
          (D.ideal U)) :=
  by
  obtain ⟨U, hxU, ⟨c⟩⟩ := hD x; obtain ⟨r, hrW, hxr⟩ := U.property.exists_basicOpen_le ⟨x, hx⟩ hxU
  let U' : X.affineOpens := X.affineBasicOpen r
  let res := (X.presheaf.map (homOfLE (X.basicOpen_le r)).op).hom
  have : IsLocalization.Away r Γ(X, X.basicOpen r) := U.property.isLocalization_basicOpen r
  have het : res.Etale := (RingHom.etale_algebraMap (R := Γ(X, U)) (S := Γ(X, X.basicOpen r))).mpr
    (Algebra.Etale.of_isLocalizationAway r)
  have hσ : res.comp (((Scheme.ΓSpecIso (.of K)).inv ≫ (X ↘ Spec
      (.of K)).appLE ⊤ U.val le_top).hom) =
      (((Scheme.ΓSpecIso (.of K)).inv ≫ (X ↘ Spec (.of K)).appLE ⊤ U'.val le_top).hom) := by
    rw [← X.baseRingToStructurePresheaf_app_eq_appLE K,
      ← X.baseRingToStructurePresheaf_app_eq_appLE K, ← CommRingCat.hom_comp,
      ← (X.baseRingToStructurePresheaf K).naturality]; rfl
  exact ⟨U', hrW, hxr, ⟨hσ ▸ c.map res het (D.map_ideal_basicOpen U r)⟩⟩
end
end PaperLib.AlgebraicGeometry.ResolutionOfSingularities.IsNormalCrossings
namespace AlgebraicGeometry
namespace Scheme.IdealSheafData
section Properties
variable {K : Type u} [Field K] {X : Scheme.{u}} [Scheme.Over X (Spec (.of K))]

/-- Every algebraic normal crossings divisor over `K` is an effective Cartier divisor. -/
theorem
  _root_.PaperLib.AlgebraicGeometry.ResolutionOfSingularities.IsNormalCrossings.isEffectiveCartier
  {D : X.IdealSheafData}
    (hD : (PaperLib.AlgebraicGeometry.ResolutionOfSingularities.IsNormalCrossings K D)) :
      D.IsEffectiveCartier := by
  rw [isEffectiveCartier_iff]; intro x; obtain ⟨U, hxU, ⟨c⟩⟩ := hD x
  exact ⟨U, hxU, c.generator, (isRegular_iff_mem_nonZeroDivisors.mpr
    c.generator_mem_nonZeroDivisors).isSMulRegular, c.ideal_eq_span_generator⟩

/-- The closed subscheme `D.subscheme` of an algebraic normal crossings divisor is reduced. -/
theorem
  _root_.PaperLib.AlgebraicGeometry.ResolutionOfSingularities.IsNormalCrossings.isReduced_subscheme
  {D : X.IdealSheafData}
    (hD : (PaperLib.AlgebraicGeometry.ResolutionOfSingularities.IsNormalCrossings K D)) : IsReduced
      D.subscheme := by
  rw [D.isReduced_subscheme_iff_isRadical_ideal]; intro V; rw [← Ideal.radical_eq_iff]
  refine V.property.ideal_ext_iff.mpr fun x hxV ↦ ?_
  obtain
    ⟨U,
    hUV,
    hxU,
    ⟨c⟩⟩
    :=
      (open _root_.PaperLib.AlgebraicGeometry.ResolutionOfSingularities.IsNormalCrossings in
        exists_algebraicChart_le
    hD) V.val hxV
  have hgerm : (X.presheaf.germ V.val x hxV).hom =
      (X.presheaf.germ U.val x hxU).hom.comp (X.presheaf.map (homOfLE hUV).op).hom := by
    rw [← CommRingCat.hom_comp, X.presheaf.germ_res]
  rw [D.map_radical_ideal_germ V x hxV, hgerm, ← Ideal.map_map, D.map_ideal' (homOfLE hUV).op,
    ← D.map_radical_ideal_germ U x hxU, Ideal.radical_eq_iff.mpr c.isRadical]

/-- Every algebraic normal crossings divisor is radical (`D.radical = D`). -/
theorem _root_.PaperLib.AlgebraicGeometry.ResolutionOfSingularities.IsNormalCrossings.radical_eq
  {D : X.IdealSheafData}
    (hD : (PaperLib.AlgebraicGeometry.ResolutionOfSingularities.IsNormalCrossings K D)) : D.radical
      = D :=
  D.isReduced_subscheme_iff_radical_eq.mp hD.isReduced_subscheme

/-- Any `K`-scheme carrying an algebraic normal crossings divisor over `K` is smooth over `K`. -/
theorem _root_.PaperLib.AlgebraicGeometry.ResolutionOfSingularities.IsNormalCrossings.smooth_over
  {D : X.IdealSheafData}
    (hD : (PaperLib.AlgebraicGeometry.ResolutionOfSingularities.IsNormalCrossings K D)) : Smooth
      (X ↘ Spec (.of K)) := by
  choose U hxU hc using hD
  refine HasRingHomProperty.of_iSup_eq_top (P := @Smooth) U
    (eq_top_iff.mpr fun x _ ↦ Opens.mem_iSup.mpr ⟨x, hxU x⟩) fun x ↦ ?_
  obtain ⟨c⟩ := hc x; let e := (Scheme.ΓSpecIso (.of K)).symm.commRingCatIsoToRingEquiv
  have hC : (MvPolynomial.C : K →+* MvPolynomial (Fin c.n) K).IsStandardSmooth := by
    change (algebraMap K (MvPolynomial (Fin c.n) K)).IsStandardSmooth
    rw [RingHom.isStandardSmooth_algebraMap]; infer_instance
  have hK := (RingHom.etale_iff_isStandardSmoothOfRelativeDimension_zero.mp
    c.etale).isStandardSmooth.comp hC
  have heq : ((X ↘ Spec (.of K)).appLE ⊤ (U x).val le_top).hom =
      (c.coord.comp MvPolynomial.C).comp e.symm.toRingHom := by
    rw [c.coord_comp_C]; ext z
    change _ = ((X ↘ Spec (.of K)).appLE ⊤ (U x).val le_top).hom
      ((Scheme.ΓSpecIso (.of K)).inv ((Scheme.ΓSpecIso (.of K)).hom z))
    rw [Iso.hom_inv_id_apply]
  rw [heq]; exact (RingHom.isStandardSmooth_respectsIso.right _ e.symm hK).smooth

/-- Any `K`-scheme carrying an algebraic normal crossings divisor over `K` is regular. -/
theorem _root_.PaperLib.AlgebraicGeometry.ResolutionOfSingularities.IsNormalCrossings.isRegular
  {D : X.IdealSheafData}
    (hD : (PaperLib.AlgebraicGeometry.ResolutionOfSingularities.IsNormalCrossings K D)) : IsRegular
      X :=
  have := hD.smooth_over; IsRegular.of_smooth (X ↘ Spec (.of K))

variable (K) in
/-- On a scheme `X` smooth over `Spec (.of K)`, `⊤` is an algebraic normal crossings divisor. -/
theorem isNormalCrossings_top_of_smooth [Smooth (X ↘ Spec (.of K))] :
    (PaperLib.AlgebraicGeometry.ResolutionOfSingularities.IsNormalCrossings K
      (⊤ : X.IdealSheafData)) := by
  intro x; obtain ⟨U, hU, hxU, -⟩ := exists_isAffineOpen_mem_and_subset (Opens.mem_top x)
  have hsm : (((Scheme.ΓSpecIso (.of K)).inv ≫
      (X ↘ Spec (.of K)).appLE ⊤ U le_top).hom).Smooth := by
    rw [CommRingCat.hom_comp]
    exact RingHom.Smooth.comp (RingHom.IsStandardSmoothOfRelativeDimension.equiv
      (Scheme.ΓSpecIso (.of K)).symm.commRingCatIsoToRingEquiv).isStandardSmooth.smooth
      ((X ↘ Spec (.of K)).smooth_appLE (isAffineOpen_top _) hU le_top)
  obtain ⟨s, hs, hstd⟩ := hsm.locally_isStandardSmooth
  obtain ⟨r, hxr⟩ := Opens.mem_iSup.mp
    ((hU.iSup_basicOpen_eq_self_iff.mpr (by simpa using hs)).symm ▸ hxU :
      x ∈ (⨆ r : s, X.basicOpen r.val : X.Opens))
  let U' : X.affineOpens := ⟨X.basicOpen r.val, hU.basicOpen r.val⟩
  have := hU.isLocalization_basicOpen r.val
  let e : Localization.Away r.val ≃+* Γ(X, X.basicOpen r.val) :=
    (IsLocalization.algEquiv (.powers r.val) _ _).toRingEquiv
  have hstd' := RingHom.isStandardSmooth_respectsIso.left _ e (hstd r.val r.property)
  have halg : e.toRingHom.comp (algebraMap Γ(X, U) (Localization.Away r.val)) =
      (X.presheaf.map (homOfLE (X.basicOpen_le r.val)).op).hom :=
    RingHom.ext fun a ↦ (IsLocalization.algEquiv (.powers r.val) _ _).commutes a
  have hcomp : e.toRingHom.comp ((algebraMap Γ(X, U) (Localization.Away r.val)).comp
      (((Scheme.ΓSpecIso (.of K)).inv ≫ (X ↘ Spec (.of K)).appLE ⊤ U le_top).hom)) =
      ((Scheme.ΓSpecIso (.of K)).inv ≫ (X ↘ Spec (.of K)).appLE ⊤ U'.val le_top).hom := by
    rw [← RingHom.comp_assoc, halg, ← X.baseRingToStructurePresheaf_app_eq_appLE K,
      ← X.baseRingToStructurePresheaf_app_eq_appLE K, ← CommRingCat.hom_comp,
      ← (X.baseRingToStructurePresheaf K).naturality]; rfl
  rw [hcomp] at hstd'; obtain ⟨m, φ, hφC, hφ⟩ := hstd'.exists_etale_mvPolynomial
  exact ⟨U', hxr, ⟨⟨m, 0, Nat.zero_le m, φ, hφC, hφ, by simp⟩⟩⟩

variable (K) in
/-- `⊤ : X.IdealSheafData` is normal crossings over `K` iff `X` is smooth over `Spec (.of K)`. -/
@[simp, grind =] theorem isNormalCrossings_top_iff :
    (PaperLib.AlgebraicGeometry.ResolutionOfSingularities.IsNormalCrossings K
      (⊤ : X.IdealSheafData)) ↔ Smooth (X ↘ Spec (.of K)) :=
  ⟨fun h ↦ h.smooth_over, fun _ ↦ isNormalCrossings_top_of_smooth K⟩

/-- **Étale permanence**: pulling back along an étale `K`-morphism preserves normal crossings. -/
theorem
  _root_.PaperLib.AlgebraicGeometry.ResolutionOfSingularities.IsNormalCrossings.comap_of_etale
  {X' : Scheme.{u}} [Scheme.Over X' (Spec (.of K))]
    {D :
      X.IdealSheafData}
      (hD : (PaperLib.AlgebraicGeometry.ResolutionOfSingularities.IsNormalCrossings K D))
      (g : X' ⟶ X) [g.IsOver (Spec (.of K))]
    [Etale g] :
    (PaperLib.AlgebraicGeometry.ResolutionOfSingularities.IsNormalCrossings K (D.comap g)) := by
  intro x'; obtain ⟨U, hxU, ⟨c⟩⟩ := hD (g x')
  obtain ⟨_, ⟨V, hV, rfl⟩, hxV, hVU⟩ :=
    X'.isBasis_affineOpens.exists_subset_of_mem_open hxU (g ⁻¹ᵁ U.val).isOpen
  let V' : X'.affineOpens := ⟨V, hV⟩
  have het : ((g.appLE U.val V'.val hVU).hom).Etale :=
      HasRingHomProperty.appLE @Etale g ‹_› U V' hVU
  have hσ : ((g.appLE U.val V'.val hVU).hom).comp (((Scheme.ΓSpecIso (.of K)).inv ≫
      (X ↘ Spec (.of K)).appLE ⊤ U.val le_top).hom) =
      (((Scheme.ΓSpecIso (.of K)).inv ≫ (X' ↘ Spec (.of K)).appLE ⊤ V'.val le_top).hom) := by
    rw [← X.baseRingToStructurePresheaf_app_eq_appLE K,
      ← X'.baseRingToStructurePresheaf_app_eq_appLE K]; ext a
    have h1 : g.appLE U.val V'.val hVU = g.app U.val ≫ X'.presheaf.map (homOfLE hVU).op := rfl
    rw [RingHom.comp_apply, h1, CommRingCat.hom_comp, RingHom.comp_apply,
      Scheme.Modules.app_baseRingToStructurePresheaf K g U.val a]
    exact (ConcreteCategory.congr_hom
      ((X'.baseRingToStructurePresheaf K).naturality (homOfLE hVU).op) a).symm
  exact ⟨V', hxV, ⟨hσ ▸ c.map _ het (D.ideal_comap_of_le g U V' hVU).symm⟩⟩

/-- **Open-immersion permanence**: open immersions preserve algebraic normal crossings divisors. -/
theorem
  _root_.Scheme.IdealSheafData.IsNormalCrossings.comap_of_isOpenImmersion
  {X' : Scheme.{u}}
    [Scheme.Over
      X' (Spec
      (.of
      K))]
      {D :
      X.IdealSheafData}
      (hD : (PaperLib.AlgebraicGeometry.ResolutionOfSingularities.IsNormalCrossings K D))
    (g : X' ⟶ X) [g.IsOver (Spec (.of K))] [IsOpenImmersion g] :
    (PaperLib.AlgebraicGeometry.ResolutionOfSingularities.IsNormalCrossings K (D.comap g)) :=
      (PaperLib.AlgebraicGeometry.ResolutionOfSingularities.IsNormalCrossings.comap_of_etale hD) g
end Properties
end Scheme.IdealSheafData

section LogResolution
/-- A *log resolution* of `(X, I)` over `K` is a `K`-morphism `f : Y ⟶ X` principalizing `I` with
`(I.comap f).radical` normal crossings on `Y` over `K`. -/
class IsLogResolution (K : Type u) [Field K] {X Y : Scheme.{u}}
    [Scheme.Over X (Spec (.of K))] [Scheme.Over Y (Spec (.of K))] (I : X.IdealSheafData)
    (f : Y ⟶ X) [f.IsOver (Spec (.of K))] : Prop
    extends IsPrincipalization I f where
  /-- The reduced pullback `(I.comap f).radical` is normal crossings over `K`. -/
  isNormalCrossings_radical_comap
    : (PaperLib.AlgebraicGeometry.ResolutionOfSingularities.IsNormalCrossings K (I.comap
      f).radical)

/-- Characterization of `IsLogResolution` in terms of `IsPrincipalization` and normal crossings of
the reduced pullback. -/
@[simp, grind =] theorem isLogResolution_iff (K : Type u) [Field K] {X Y : Scheme.{u}}
    [Scheme.Over X (Spec (.of K))] [Scheme.Over Y (Spec (.of K))]
    (I : X.IdealSheafData) (f : Y ⟶ X) [f.IsOver (Spec (.of K))] :
    IsLogResolution
      K I
      f ↔
      IsPrincipalization
      I f ∧ (PaperLib.AlgebraicGeometry.ResolutionOfSingularities.IsNormalCrossings K
        (I.comap f).radical) :=
  ⟨fun h ↦ ⟨h.toIsPrincipalization, h.isNormalCrossings_radical_comap⟩,
    fun ⟨hp, hnc⟩ ↦ { toIsPrincipalization := hp, isNormalCrossings_radical_comap := hnc }⟩

/-- For `Y` smooth over `Spec (.of K)`, `IsLogResolution K ⊤ f` iff `IsStrongResolution f`. -/
theorem isLogResolution_top_iff (K : Type u) [Field K] {X Y : Scheme.{u}}
    [Scheme.Over X (Spec (.of K))] [Scheme.Over Y (Spec (.of K))] [Smooth (Y ↘ Spec (.of K))]
    (f : Y ⟶ X) [f.IsOver (Spec (.of K))] :
    IsLogResolution K (⊤ : X.IdealSheafData) f ↔ IsStrongResolution f := by
  rw [isLogResolution_iff, isPrincipalization_top_iff, Scheme.IdealSheafData.comap_top,
    Scheme.IdealSheafData.radical_top, Scheme.IdealSheafData.isNormalCrossings_top_iff]
  exact and_iff_left ‹_›

/-- Restricting an `S`-morphism `f : Y ⟶ X` to `W : X.Opens` produces an `S`-morphism `f ∣_ W`. -/
instance instIsOverMorphismRestrict {S X Y : Scheme.{u}} [Scheme.Over X S] [Scheme.Over Y S]
    (f : Y ⟶ X) [f.IsOver S] (W : X.Opens) : (f ∣_ W).IsOver S where
  comp_over := by
    rw [← Scheme.Opens.ι_comp_over, morphismRestrict_ι_assoc, CategoryTheory.comp_over,
      Scheme.Opens.ι_comp_over]

/-- Pulling back the radical of an ideal sheaf along an open immersion commutes with taking
radicals. -/
theorem comap_radical_of_isOpenImmersion {X Y : Scheme.{u}} (I : Y.IdealSheafData)
    (g : X ⟶ Y) [IsOpenImmersion g] : I.radical.comap g = (I.comap g).radical := by
  ext U : 2
  rw [Scheme.IdealSheafData.radical_ideal, Scheme.IdealSheafData.ideal_comap_of_isOpenImmersion,
    Scheme.IdealSheafData.ideal_comap_of_isOpenImmersion, Scheme.IdealSheafData.radical_ideal,
    Ideal.comap_radical]

/-- Restricting a principalization `f` of `I` to `W` with `f ∣_ W` birational principalizes
`I.comap W.ι`. -/
theorem IsPrincipalization.morphismRestrict {X Y : Scheme.{u}} {I : X.IdealSheafData}
    (f : Y ⟶ X) (W : X.Opens) [IsPrincipalization I f] [IsBirational (f ∣_ W)] :
    IsPrincipalization (I.comap W.ι) (f ∣_ W) where
  toIsDesingularization := IsDesingularization.morphismRestrict f W
  isEffectiveCartier_comap := by
    rw [← Scheme.IdealSheafData.comap_comp, morphismRestrict_ι, Scheme.IdealSheafData.comap_comp]
    exact (IsPrincipalization.isEffectiveCartier_comap (I := I) (f := f)).comap (f ⁻¹ᵁ W).ι
  isIso_morphismRestrict_of_subset_regularLocus_diff_support V hV := by
    have hV' : ((W.ι ''ᵁ V : X.Opens) : Set X) ⊆ X.regularLocus ∩ (I.support : Set X)ᶜ := by
      rintro _ ⟨v, hv, rfl⟩; have hv2 := (hV hv).2
      rw [Set.mem_compl_iff, SetLike.mem_coe, Scheme.IdealSheafData.support_comap,
        ← SetLike.mem_coe, Closeds.coe_preimage] at hv2
      exact ⟨Scheme.mem_regularLocus.mpr
        ((isRegularLocalRing_stalk_iff_of_isOpenImmersion W.ι v).mpr
          (Scheme.mem_regularLocus.mp (hV hv).1)), hv2⟩
    exact (MorphismProperty.isomorphisms.iff _).mp
      (((MorphismProperty.isomorphisms Scheme).arrow_mk_iso_iff
        (morphismRestrictRestrict f W V)).mpr ((MorphismProperty.isomorphisms.iff _).mpr
          (IsPrincipalization.isIso_morphismRestrict_of_subset_regularLocus_diff_support
            (I := I) (f := f) (W.ι ''ᵁ V) hV')))

/-- **Open-subscheme restriction of log resolutions**: if `f` is a log resolution of `(X, I)` over
`K` and `f ∣_ W` is birational, then `f ∣_ W` is a log resolution of `(W, I.comap W.ι)` over
  `K`. -/
theorem IsLogResolution.morphismRestrict (K : Type u) [Field K] {X Y : Scheme.{u}}
    [Scheme.Over X (Spec (.of K))] [Scheme.Over Y (Spec (.of K))] (I : X.IdealSheafData) (f : Y
      ⟶ X)
    [f.IsOver (Spec (.of K))] (W : X.Opens) [IsLogResolution K I f] [IsBirational (f ∣_ W)] :
    IsLogResolution K (I.comap W.ι) (f ∣_ W) where
  toIsPrincipalization := IsPrincipalization.morphismRestrict f W
  isNormalCrossings_radical_comap := by
    rw [← Scheme.IdealSheafData.comap_comp, morphismRestrict_ι,
      Scheme.IdealSheafData.comap_comp, ← comap_radical_of_isOpenImmersion]
    exact
      (Scheme.IdealSheafData.IsNormalCrossings.comap_of_isOpenImmersion
      (IsLogResolution.isNormalCrossings_radical_comap (K := K) (I := I)
      (f := f))) (f ⁻¹ᵁ W).ι

namespace IsLogResolution

/-- On an irreducible `K`-scheme `X`, restricting any log resolution `f` of `(X, I)` to a nonempty
open subscheme `W` yields a log resolution of `(W, I.comap W.ι)` over `K`. -/
instance morphismRestrict_of_irreducibleSpace (K : Type u) [Field K]
    {X Y : Scheme.{u}} [Scheme.Over X (Spec (.of K))] [Scheme.Over Y (Spec (.of K))]
    [IrreducibleSpace X] (I : X.IdealSheafData) (f : Y ⟶ X) [f.IsOver (Spec (.of K))]
    (W : X.Opens) [Nonempty W] [IsLogResolution K I f] : IsLogResolution K (I.comap W.ι) (f ∣_
      W) :=
  IsLogResolution.morphismRestrict K I f W

end IsLogResolution
end LogResolution

/-! ### 3. Coordinate Hyperplane Blowup Charts on `𝔸ⁿ_K` -/
section CoordBlowupChart
variable (K : Type u) [Field K] {n r s : ℕ}
/-- Coordinate boundary ideal `D_{n, s} = (∏_{m < s} X_m)` in `MvPolynomial (Fin n) K`. -/
noncomputable def coordBoundaryIdeal (hs : s ≤ n) : Ideal (MvPolynomial (Fin n) K) :=
  Ideal.span {∏ m : Fin s, MvPolynomial.X (Fin.castLE hs m)}

/-- Definitional unfolding of `coordBoundaryIdeal`. -/
theorem coordBoundaryIdeal_def (hs : s ≤ n) :
    coordBoundaryIdeal K hs = Ideal.span {∏ m : Fin s, MvPolynomial.X (Fin.castLE hs m)} := by rfl

/-- Coordinate center ideal `I_{n, r} = (X_0, …, X_{r - 1})` in `MvPolynomial (Fin n) K`. -/
noncomputable def coordCenterIdeal (hr : r ≤ n) : Ideal (MvPolynomial (Fin n) K) :=
  Ideal.span (Set.range fun j : Fin r ↦ MvPolynomial.X (Fin.castLE hr j))

/-- Definitional unfolding of `coordCenterIdeal`. -/
theorem coordCenterIdeal_def (hr : r ≤ n) :
    coordCenterIdeal K hr =
      Ideal.span (Set.range fun j : Fin r ↦ MvPolynomial.X (Fin.castLE hr j)) := by rfl

private noncomputable def coordBlowupForwardGen (hr : r ≤ n) (i₀ : Fin r) (k : Fin n) :
    (coordCenterIdeal K hr).affineBlowup (MvPolynomial.X (R := K) (Fin.castLE hr i₀))
      (Localization.Away (MvPolynomial.X (R := K) (Fin.castLE hr i₀))) :=
  if hk : (k : ℕ) < r then
    if k = Fin.castLE hr i₀ then
      algebraMap (MvPolynomial (Fin n) K) _ (MvPolynomial.X (Fin.castLE hr i₀))
    else ⟨divBy (MvPolynomial.X k) (MvPolynomial.X (Fin.castLE hr i₀)),
      Ideal.divBy_mem_affineBlowup (Ideal.subset_span ⟨⟨k.val, hk⟩, rfl⟩)⟩
  else algebraMap (MvPolynomial (Fin n) K) _ (MvPolynomial.X k)

private noncomputable def coordBlowupBaseSubst (hr : r ≤ n) (i₀ : Fin r) (k : Fin n) :
    MvPolynomial (Fin n) K :=
  if (k : ℕ) < r then
    if k = Fin.castLE hr i₀ then MvPolynomial.X (Fin.castLE hr i₀)
    else MvPolynomial.X (Fin.castLE hr i₀) * MvPolynomial.X k
  else MvPolynomial.X k

private lemma fwd_comp_subst (hr : r ≤ n) (i₀ : Fin r) :
    (MvPolynomial.aeval (coordBlowupForwardGen K hr i₀)).comp
        (MvPolynomial.aeval (coordBlowupBaseSubst K hr i₀)) =
      IsScalarTower.toAlgHom K (MvPolynomial (Fin n) K)
        ((coordCenterIdeal K hr).affineBlowup (MvPolynomial.X (R := K) (Fin.castLE hr i₀))
          (Localization.Away (MvPolynomial.X (R := K) (Fin.castLE hr i₀)))) := by
  refine MvPolynomial.algHom_ext fun k ↦ ?_
  rw [AlgHom.comp_apply, MvPolynomial.aeval_X, IsScalarTower.toAlgHom_apply]
  dsimp [coordBlowupBaseSubst]; split_ifs with hkr hki
  · subst hki; rw [MvPolynomial.aeval_X]; simp [coordBlowupForwardGen, i₀.isLt]
  · rw [map_mul, MvPolynomial.aeval_X, MvPolynomial.aeval_X]
    have hx₀ : coordBlowupForwardGen K hr i₀ (Fin.castLE hr i₀) =
        algebraMap (MvPolynomial (Fin n) K) _ (MvPolynomial.X (Fin.castLE hr i₀)) := by
      simp [coordBlowupForwardGen, i₀.isLt]
    rw [hx₀]; simp only [coordBlowupForwardGen, hkr, hki, ↓reduceDIte]
    ext; exact algebraMap_mul_divBy _ _
  · rw [MvPolynomial.aeval_X]; simp [coordBlowupForwardGen, hkr]

private lemma coordBlowupAlgEquiv_bijective (hr : r ≤ n) (i₀ : Fin r) :
    Function.Bijective (MvPolynomial.aeval (coordBlowupForwardGen K hr i₀) :
      MvPolynomial (Fin n) K →ₐ[K]
        (coordCenterIdeal K hr).affineBlowup (MvPolynomial.X (R := K) (Fin.castLE hr i₀))
          (Localization.Away (MvPolynomial.X (R := K) (Fin.castLE hr i₀)))) := by
  set A := MvPolynomial (Fin n) K; set x₀ : A := MvPolynomial.X (Fin.castLE hr i₀)
  let S := Localization.Away x₀; let B := (coordCenterIdeal K hr).affineBlowup x₀ S
  let fwd : A →ₐ[K] B := MvPolynomial.aeval (coordBlowupForwardGen K hr i₀)
  let ψ : A →ₐ[K] A := MvPolynomial.aeval (coordBlowupBaseSubst K hr i₀)
  have hx₀ψ : ψ x₀ = x₀ := by
    rw [show ψ x₀ = coordBlowupBaseSubst K hr i₀ (Fin.castLE hr i₀) from MvPolynomial.aeval_X _ _]
    simp [coordBlowupBaseSubst, i₀.isLt, x₀]
  let φ : A →+* S := (algebraMap A S).comp ψ.toRingHom
  have hu : IsUnit (φ x₀) := by
    change IsUnit (algebraMap A S (ψ x₀)); rw [hx₀ψ]; exact
      IsLocalization.Away.algebraMap_isUnit x₀
  let liftS : S →+* S := IsLocalization.Away.lift x₀ hu
  have hcomp_id : liftS.comp ((B.val.restrictScalars K).comp fwd).toRingHom = algebraMap A S := by
    refine MvPolynomial.ringHom_ext (fun c ↦ ?_) (fun k ↦ ?_)
    · change liftS (((B.val.restrictScalars K).comp fwd) (algebraMap K A c)) =
        algebraMap A S (algebraMap K A c)
      rw [AlgHom.commutes, IsScalarTower.algebraMap_apply K A S, IsLocalization.Away.lift_eq]
      change algebraMap A S (ψ (algebraMap K A c)) = _; rw [ψ.commutes]
    · rw [RingHom.comp_apply, AlgHom.toRingHom_eq_coe, AlgHom.coe_toRingHom, AlgHom.comp_apply,
        AlgHom.restrictScalars_apply, Subalgebra.coe_val,
        show fwd (MvPolynomial.X k) = coordBlowupForwardGen K hr i₀ k from MvPolynomial.aeval_X
          _ k]
      have hkψ : ψ (MvPolynomial.X k) = coordBlowupBaseSubst K hr i₀ k := MvPolynomial.aeval_X _ k
      dsimp [coordBlowupForwardGen]; split_ifs with hkr hki
      · subst hki; change liftS (algebraMap A S x₀) = algebraMap A S x₀
        rw [IsLocalization.Away.lift_eq]; change algebraMap A S (ψ x₀) = _; rw [hx₀ψ]
      · change liftS (divBy (MvPolynomial.X k) x₀) = algebraMap A S (MvPolynomial.X k)
        apply hu.mul_left_cancel
        have h1 : φ x₀ * liftS (divBy (MvPolynomial.X k) x₀) = φ (MvPolynomial.X k) := by
          rw [← IsLocalization.Away.lift_eq (S := S) (x := x₀) hu, ← map_mul,
            algebraMap_mul_divBy (S := S), IsLocalization.Away.lift_eq]
        rw [h1]; change algebraMap A S (ψ (MvPolynomial.X k)) =
          algebraMap A S (ψ x₀) * algebraMap A S (MvPolynomial.X k)
        rw [hkψ, hx₀ψ, ← map_mul]; simp [coordBlowupBaseSubst, hkr, hki, x₀]
      · change liftS (algebraMap A S (MvPolynomial.X k)) = algebraMap A S (MvPolynomial.X k)
        rw [IsLocalization.Away.lift_eq]; change algebraMap A S (ψ (MvPolynomial.X k)) = _
        rw [hkψ]; simp [coordBlowupBaseSubst, hkr]
  have hinj : Function.Injective fwd := fun a₁ a₂ h ↦
    IsLocalization.injective S (M := Submonoid.powers x₀) (Submonoid.powers_le.mpr
      (mem_nonZeroDivisors_of_ne_zero (MvPolynomial.X_ne_zero (Fin.castLE hr i₀))))
      ((RingHom.congr_fun hcomp_id a₁).symm.trans
        ((congrArg (fun b : B ↦ liftS b.val) h).trans (RingHom.congr_fun hcomp_id a₂)))
  let R_sub : Subalgebra K S := ((B.val.restrictScalars K).comp fwd).range
  let R_algA : Subalgebra A S :=
    { carrier := R_sub, mul_mem' := R_sub.mul_mem', one_mem' := R_sub.one_mem',
      add_mem' := R_sub.add_mem', zero_mem' := R_sub.zero_mem',
      algebraMap_mem' := fun a ↦ ⟨ψ a, congrArg Subtype.val (AlgHom.congr_fun
        (fwd_comp_subst K hr i₀) a)⟩ }
  have hB_le : (coordCenterIdeal K hr).affineBlowup x₀ S ≤ R_algA := by
    rw [Ideal.affineBlowup_eq_adjoin_of_span_eq (I := coordCenterIdeal K hr) rfl,
      Algebra.adjoin_le_iff]
    rintro _ ⟨_, ⟨j, rfl⟩, rfl⟩; change divBy (MvPolynomial.X (Fin.castLE hr j)) x₀ ∈ R_sub
    by_cases hj : j = i₀
    · subst hj; rw [show MvPolynomial.X (Fin.castLE hr j) = x₀ from rfl, divBy_self]
      exact R_sub.one_mem
    · have hjne : Fin.castLE hr j ≠ Fin.castLE hr i₀ := fun h ↦ hj (Fin.castLE_injective hr h)
      refine ⟨MvPolynomial.X (Fin.castLE hr j), ?_⟩
      change (fwd (MvPolynomial.X (Fin.castLE hr j)) : S) = _
      rw [show fwd (MvPolynomial.X (Fin.castLE hr j)) =
        coordBlowupForwardGen K hr i₀ (Fin.castLE hr j) from MvPolynomial.aeval_X _ _]
      simp [coordBlowupForwardGen, j.isLt, hjne, x₀]
  exact ⟨hinj, fun b ↦ let ⟨a, ha⟩ := hB_le b.property; ⟨a, Subtype.ext ha⟩⟩

/-- **Polynomial presentation of the `i₀`-th affine coordinate blowup chart**: for `r ≤ n` and
`i₀ : Fin r`, `K[X][I_{n, r} / X_{i₀}] ≃ₐ[K] MvPolynomial (Fin n) K` sends `Y_{i₀} ↦ X_{i₀}`,
`Y_j ↦ X_j / X_{i₀}` (`j < r, j ≠ i₀`), and `Y_k ↦ X_k` (`r ≤ k < n`). -/
noncomputable def coordBlowupAlgEquiv (hr : r ≤ n) (i₀ : Fin r) :
    MvPolynomial (Fin n) K ≃ₐ[K]
      (coordCenterIdeal K hr).affineBlowup (MvPolynomial.X (R := K) (Fin.castLE hr i₀))
        (Localization.Away (MvPolynomial.X (R := K) (Fin.castLE hr i₀))) :=
  AlgEquiv.ofBijective _ (coordBlowupAlgEquiv_bijective K hr i₀)

/-- Explicit evaluation of `coordBlowupAlgEquiv` on every variable `X k` (`k : Fin n`). -/
theorem coordBlowupAlgEquiv_apply_X (hr : r ≤ n) (i₀ : Fin r) (k : Fin n) :
    coordBlowupAlgEquiv K hr i₀ (MvPolynomial.X k) =
      if hk : (k : ℕ) < r then
        if k = Fin.castLE hr i₀ then
          algebraMap (MvPolynomial (Fin n) K) _ (MvPolynomial.X (Fin.castLE hr i₀))
        else ⟨divBy (MvPolynomial.X k) (MvPolynomial.X (Fin.castLE hr i₀)),
          Ideal.divBy_mem_affineBlowup (coordCenterIdeal_def K hr ▸
            Ideal.subset_span ⟨⟨k.val, hk⟩, rfl⟩)⟩
      else algebraMap (MvPolynomial (Fin n) K) _ (MvPolynomial.X k) := by
  change MvPolynomial.aeval (coordBlowupForwardGen K hr i₀) (MvPolynomial.X k) = _
  rw [MvPolynomial.aeval_X]; rfl

/-- Evaluation of `coordBlowupAlgEquiv` on the distinguished chart variable `X i₀`. -/
@[simp] theorem coordBlowupAlgEquiv_apply_X_eq_of_eq (hr : r ≤ n) (i₀ : Fin r) :
    coordBlowupAlgEquiv K hr i₀ (MvPolynomial.X (Fin.castLE hr i₀)) =
      algebraMap (MvPolynomial (Fin n) K) _ (MvPolynomial.X (Fin.castLE hr i₀)) := by
  rw [coordBlowupAlgEquiv_apply_X]; simp [i₀.isLt]

/-- Evaluation of `coordBlowupAlgEquiv` on a center variable `X j` (`j < r`, `j ≠ i₀`). -/
theorem coordBlowupAlgEquiv_apply_X_eq_divBy (hr : r ≤ n) (i₀ j : Fin r) (hj : j ≠ i₀) :
    coordBlowupAlgEquiv K hr i₀ (MvPolynomial.X (Fin.castLE hr j)) =
      ⟨divBy (MvPolynomial.X (Fin.castLE hr j)) (MvPolynomial.X (Fin.castLE hr i₀)),
        Ideal.divBy_mem_affineBlowup (coordCenterIdeal_def K hr ▸ Ideal.subset_span ⟨j, rfl⟩)⟩
          := by
  have hjne : Fin.castLE hr j ≠ Fin.castLE hr i₀ := fun h ↦ hj (Fin.castLE_injective hr h)
  rw [coordBlowupAlgEquiv_apply_X]; simp [j.isLt, hjne]

/-- Evaluation of `coordBlowupAlgEquiv` on a non-center variable `X k` (`r ≤ k < n`). -/
theorem coordBlowupAlgEquiv_apply_X_eq_of_not_lt (hr : r ≤ n) (i₀ : Fin r) {k : Fin n}
    (hk : ¬ (k : ℕ) < r) : coordBlowupAlgEquiv K hr i₀ (MvPolynomial.X k) =
      algebraMap (MvPolynomial (Fin n) K) _ (MvPolynomial.X k) := by
  rw [coordBlowupAlgEquiv_apply_X]; simp [hk]

/-- Inverse evaluation of `coordBlowupAlgEquiv` on the distinguished chart variable `X i₀`. -/
@[simp] theorem coordBlowupAlgEquiv_symm_algebraMap_X_self (hr : r ≤ n) (i₀ : Fin r) :
    (coordBlowupAlgEquiv K hr i₀).symm
        (algebraMap (MvPolynomial (Fin n) K) _ (MvPolynomial.X (Fin.castLE hr i₀))) =
      MvPolynomial.X (Fin.castLE hr i₀) :=
  (coordBlowupAlgEquiv K hr i₀).symm_apply_eq.mpr
    (coordBlowupAlgEquiv_apply_X_eq_of_eq K hr i₀).symm

/-- Inverse evaluation of `coordBlowupAlgEquiv` on the Rees generator `X j / X i₀` (`j ≠ i₀`). -/
theorem coordBlowupAlgEquiv_symm_divBy_X (hr : r ≤ n) (i₀ j : Fin r) (hj : j ≠ i₀) :
    (coordBlowupAlgEquiv K hr i₀).symm
        ⟨divBy (MvPolynomial.X (Fin.castLE hr j)) (MvPolynomial.X (Fin.castLE hr i₀)),
          Ideal.divBy_mem_affineBlowup (coordCenterIdeal_def K hr ▸ Ideal.subset_span ⟨j, rfl⟩)⟩ =
      MvPolynomial.X (Fin.castLE hr j) :=
  (coordBlowupAlgEquiv K hr i₀).symm_apply_eq.mpr
    (coordBlowupAlgEquiv_apply_X_eq_divBy K hr i₀ j hj).symm

/-- Inverse evaluation of `coordBlowupAlgEquiv` on an unblown-up variable `X k` (`r ≤ k < n`). -/
theorem coordBlowupAlgEquiv_symm_algebraMap_X_of_not_lt (hr : r ≤ n) (i₀ : Fin r) {k : Fin n}
    (hk : ¬ (k : ℕ) < r) : (coordBlowupAlgEquiv K hr i₀).symm
        (algebraMap (MvPolynomial (Fin n) K) _ (MvPolynomial.X k)) = MvPolynomial.X k :=
  (coordBlowupAlgEquiv K hr i₀).symm_apply_eq.mpr
    (coordBlowupAlgEquiv_apply_X_eq_of_not_lt K hr i₀ hk).symm

private noncomputable def coordBlowupTargetPoly (hr : r ≤ n) (hs : s ≤ n) (i₀ : Fin r) :
    MvPolynomial (Fin n) K :=
  if (i₀ : ℕ) < s then ∏ m : Fin s, MvPolynomial.X (Fin.castLE hs m)
  else (∏ m : Fin s, MvPolynomial.X (Fin.castLE hs m)) * MvPolynomial.X (Fin.castLE hr i₀)

private lemma squarefree_coordBlowupTargetPoly (hr : r ≤ n) (hs : s ≤ n) (i₀ : Fin r) :
    Squarefree (coordBlowupTargetPoly K hr hs i₀) := by
  classical
  dsimp [coordBlowupTargetPoly]; split_ifs with his
  · exact TauCeti.MvPolynomial.squarefree_prod_X_of_injective (Fin.castLE_injective hs) Finset.univ
  · let f : Fin (s + 1) → Fin n := Fin.snoc (fun m : Fin s ↦ Fin.castLE hs m) (Fin.castLE hr i₀)
    have hf : Function.Injective f := fun a b hab ↦ by
      cases a using Fin.lastCases <;> cases b using Fin.lastCases <;>
        simp only [f, Fin.snoc_last, Fin.snoc_castSucc] at hab
      · rfl
      · exact absurd ((congrArg Fin.val hab) ▸ ‹Fin s›.isLt : (i₀ : ℕ) < s) his
      · exact absurd ((congrArg Fin.val hab).symm ▸ ‹Fin s›.isLt : (i₀ : ℕ) < s) his
      · exact congrArg Fin.castSucc (Fin.castLE_injective hs hab)
    exact (show ∏ m : Fin (s + 1), MvPolynomial.X (R := K) (f m) =
        (∏ m : Fin s, MvPolynomial.X (Fin.castLE hs m)) * MvPolynomial.X (Fin.castLE hr i₀) by
          rw [Fin.prod_univ_castSucc]; simp [f]) ▸
      TauCeti.MvPolynomial.squarefree_prod_X_of_injective hf Finset.univ

private lemma radical_coordBlowupSubst_span (hr : r ≤ n) (hs : s ≤ n) (i₀ : Fin r) :
    (Ideal.span {(∏ m : Fin s, coordBlowupBaseSubst K hr i₀ (Fin.castLE hs m)) *
      MvPolynomial.X (Fin.castLE hr i₀)}).radical =
      Ideal.span {coordBlowupTargetPoly K hr hs i₀} := by
  have hrad : (Ideal.span {coordBlowupTargetPoly K hr hs i₀}).IsRadical :=
    isRadical_iff_span_singleton.mp (squarefree_coordBlowupTargetPoly K hr hs i₀).isRadical
  have hqp : coordBlowupTargetPoly K hr hs i₀ ∣
      (∏ m : Fin s, coordBlowupBaseSubst K hr i₀ (Fin.castLE hs m)) *
        MvPolynomial.X (Fin.castLE hr i₀) := by
    have hprod_dvd : (∏ m : Fin s, MvPolynomial.X (Fin.castLE hs m)) ∣
        ∏ m : Fin s, coordBlowupBaseSubst K hr i₀ (Fin.castLE hs m) :=
      Finset.prod_dvd_prod_of_dvd _ _ fun m _ ↦ by
        dsimp [coordBlowupBaseSubst]; split_ifs with h1 h2 <;>
          [rw [← h2]; exact dvd_mul_left _ _; exact dvd_rfl]
    dsimp [coordBlowupTargetPoly]; split_ifs <;>
      [exact hprod_dvd.trans (dvd_mul_right _ _); exact mul_dvd_mul_right hprod_dvd _]
  have hx₀_q : MvPolynomial.X (R := K) (Fin.castLE hr i₀) ∣ coordBlowupTargetPoly K hr hs i₀ := by
    dsimp [coordBlowupTargetPoly]; split_ifs with his
    · exact (show Fin.castLE hs ⟨i₀.val, his⟩ = Fin.castLE hr i₀ by ext; rfl) ▸
        Finset.dvd_prod_of_mem _ (Finset.mem_univ _)
    · exact dvd_mul_left _ _
  have hprod_q : (∏ m : Fin s, MvPolynomial.X (R := K) (Fin.castLE hs m)) ∣
      coordBlowupTargetPoly K hr hs i₀ := by
    dsimp [coordBlowupTargetPoly]; split_ifs <;> [exact dvd_rfl; exact dvd_mul_right _ _]
  have hd : (∏ m : Fin s, coordBlowupBaseSubst K hr i₀ (Fin.castLE hs m)) ∣
      ∏ m : Fin s, (MvPolynomial.X (Fin.castLE hr i₀) * MvPolynomial.X (Fin.castLE hs m)) :=
    Finset.prod_dvd_prod_of_dvd _ _ fun m _ ↦ by
      dsimp [coordBlowupBaseSubst]; split_ifs with h1 h2
      · rw [← h2]; exact dvd_mul_right _ _
      · exact dvd_rfl
      · exact dvd_mul_left _ _
  rw [Finset.prod_mul_distrib, Finset.prod_const, Finset.card_univ, Fintype.card_fin] at hd
  have hpq : (∏ m : Fin s, coordBlowupBaseSubst K hr i₀ (Fin.castLE hs m)) *
      MvPolynomial.X (Fin.castLE hr i₀) ∣ coordBlowupTargetPoly K hr hs i₀ ^ (s + 2) :=
    (mul_dvd_mul_right hd _).trans (by
      rw [show (MvPolynomial.X (Fin.castLE hr i₀) ^ s * ∏ m : Fin s,
        MvPolynomial.X (Fin.castLE hs m)) * MvPolynomial.X (Fin.castLE hr i₀) =
        MvPolynomial.X (Fin.castLE hr i₀) ^ (s + 1) *
          ∏ m : Fin s, MvPolynomial.X (Fin.castLE hs m) by ring, pow_succ _ (s + 1)]
      exact mul_dvd_mul (pow_dvd_pow_of_dvd hx₀_q (s + 1)) hprod_q)
  exact le_antisymm ((Ideal.radical_eq_iff.mpr hrad) ▸ Ideal.radical_mono
      ((Ideal.span_singleton_le_iff_mem _).mpr (Ideal.mem_span_singleton.mpr hqp)))
    ((Ideal.span_singleton_le_iff_mem _).mpr ⟨s + 2, Ideal.mem_span_singleton.mpr hpq⟩)

private noncomputable def coordBlowupChartAut (hr : r ≤ n) (i₀ : Fin r) :
    MvPolynomial (Fin n) K ≃ₐ[K] MvPolynomial (Fin n) K :=
  if his : (i₀ : ℕ) < s then AlgEquiv.refl
  else MvPolynomial.renameEquiv K
    (Equiv.swap (⟨s, by have := i₀.isLt; omega⟩ : Fin n) (Fin.castLE hr i₀))

private lemma prod_X_cast_fin {a b : ℕ} (hab : a = b) (ha : a ≤ n) (hb : b ≤ n) :
    (∏ i : Fin a, MvPolynomial.X (R := K) (Fin.castLE ha i)) =
      ∏ i : Fin b, MvPolynomial.X (R := K) (Fin.castLE hb i) :=
  Finset.prod_bij (fun i _ ↦ Fin.cast hab i) (fun _ _ ↦ Finset.mem_univ _)
    (fun x _ y _ h ↦ Fin.ext (by simpa using congrArg Fin.val h))
    (fun y _ ↦ ⟨Fin.cast hab.symm y, Finset.mem_univ _, by ext; simp⟩)
    fun _ _ ↦ congrArg MvPolynomial.X (Fin.ext rfl)

private lemma coordBlowupChartAut_prod (hr : r ≤ n) (hs : s ≤ n) (i₀ : Fin r)
    (hle : (if (i₀ : ℕ) < s then s else s + 1) ≤ n) :
    coordBlowupChartAut K (s := s) hr i₀
      (∏ i : Fin (if (i₀ : ℕ) < s then s else s + 1), MvPolynomial.X (Fin.castLE hle i)) =
      coordBlowupTargetPoly K hr hs i₀ := by
  dsimp [coordBlowupChartAut, coordBlowupTargetPoly]; split_ifs with his
  · exact prod_X_cast_fin K (ite_eq_left_iff.mpr fun h ↦ absurd his h) hle hs
  · have hs1 : s + 1 ≤ n := by have := i₀.isLt; omega
    rw [prod_X_cast_fin K (ite_eq_right_iff.mpr fun h ↦ absurd h his) hle hs1,
      MvPolynomial.renameEquiv_apply, map_prod, Fin.prod_univ_castSucc]
    simp only [MvPolynomial.rename_X]; congr 1
    · refine Finset.prod_congr rfl fun m _ ↦ congrArg MvPolynomial.X ?_
      rw [show Fin.castLE hs1 m.castSucc = Fin.castLE hs m by ext; rfl]
      exact Equiv.swap_apply_of_ne_of_ne (fun h ↦ Nat.ne_of_lt m.isLt (congrArg Fin.val h))
        (fun h ↦ his (congrArg Fin.val h ▸ m.isLt))
    · rw [show Fin.castLE hs1 (Fin.last s) = ⟨s, by have := i₀.isLt; omega⟩ by ext; rfl,
        Equiv.swap_apply_left]

private lemma coordBlowup_radical_ideal_eq (hr : r ≤ n) (hs : s ≤ n) (i₀ : Fin r) :
    (((coordBoundaryIdeal K hs) * (coordCenterIdeal K hr)).map
      (algebraMap (MvPolynomial (Fin n) K)
        ((coordCenterIdeal K hr).affineBlowup (MvPolynomial.X (R := K) (Fin.castLE hr i₀))
          (Localization.Away (MvPolynomial.X (R := K) (Fin.castLE hr i₀)))))).radical =
      Ideal.span {coordBlowupAlgEquiv K hr i₀ (coordBlowupTargetPoly K hr hs i₀)} := by
  let B := (coordCenterIdeal K hr).affineBlowup (MvPolynomial.X (R := K) (Fin.castLE hr i₀))
    (Localization.Away (MvPolynomial.X (R := K) (Fin.castLE hr i₀)))
  have hcenter_map : (coordCenterIdeal K hr).map (algebraMap (MvPolynomial (Fin n) K) B) =
      Ideal.span {algebraMap (MvPolynomial (Fin n) K) B (MvPolynomial.X (Fin.castLE hr i₀))} :=
    Ideal.map_algebraMap_affineBlowup (Ideal.subset_span ⟨i₀, rfl⟩)
  let bGen : B := algebraMap (MvPolynomial (Fin n) K) B
    (∏ m : Fin s, MvPolynomial.X (Fin.castLE hs m))
  have hbound_map : (coordBoundaryIdeal K hs).map (algebraMap (MvPolynomial (Fin n) K) B) =
      Ideal.span {bGen} := by rw [coordBoundaryIdeal, Ideal.map_span, Set.image_singleton]
  have hsub : coordBlowupAlgEquiv K hr i₀
      (∏ m : Fin s, coordBlowupBaseSubst K hr i₀ (Fin.castLE hs m)) = bGen := by
    have h := AlgHom.congr_fun (fwd_comp_subst K hr i₀)
      (∏ m : Fin s, MvPolynomial.X (Fin.castLE hs m))
    rw [AlgHom.comp_apply, map_prod] at h; simp only [MvPolynomial.aeval_X] at h; exact h
  have hx₀' := coordBlowupAlgEquiv_apply_X_eq_of_eq K hr i₀
  have hgen_eq : bGen *
      algebraMap (MvPolynomial (Fin n) K) B (MvPolynomial.X (Fin.castLE hr i₀)) =
      (coordBlowupAlgEquiv K hr i₀).toRingEquiv.toRingHom
        ((∏ m : Fin s, coordBlowupBaseSubst K hr i₀ (Fin.castLE hs m)) *
          MvPolynomial.X (Fin.castLE hr i₀)) := by
    dsimp only [B] at hx₀' ⊢; rw [← hsub, ← hx₀', ← map_mul]; rfl
  let e := (coordBlowupAlgEquiv K hr i₀).toRingEquiv
  have hmap_prod : ((coordBoundaryIdeal K hs) * (coordCenterIdeal K hr)).map
      (algebraMap (MvPolynomial (Fin n) K) B) =
      (Ideal.span {(∏ m : Fin s, coordBlowupBaseSubst K hr i₀ (Fin.castLE hs m)) *
        MvPolynomial.X (Fin.castLE hr i₀)}).map e.toRingHom := by
    rw [Ideal.map_mul, hbound_map, hcenter_map, Ideal.span_singleton_mul_span_singleton, hgen_eq,
      Ideal.map_span, Set.image_singleton]
  rw [hmap_prod, map_ringEquiv_eq_comap_symm e, ← Ideal.comap_radical,
    ← map_ringEquiv_eq_comap_symm e, radical_coordBlowupSubst_span, Ideal.map_span,
    Set.image_singleton]; rfl

/-- **Explicit normal crossings chart on the `i₀`-th affine blowup chart**: in
`B = K[X][I_{n, r} / X_{i₀}]`, `√((D_{n, s} · I_{n, r}) B)` admits an explicit `AlgebraicChart`
over `K` of dimension `n` and boundary rank `s` (`i₀ < s`) or `s + 1` (`s ≤ i₀`). -/
noncomputable def coordBlowupAlgebraicChart (hr : r ≤ n) (hs : s ≤ n) (i₀ : Fin r) :
    AlgebraicChart K
      (algebraMap K ((coordCenterIdeal K hr).affineBlowup
        (MvPolynomial.X (R := K) (Fin.castLE hr i₀))
        (Localization.Away (MvPolynomial.X (R := K) (Fin.castLE hr i₀)))))
      ((((coordBoundaryIdeal K hs) * (coordCenterIdeal K hr)).map
        (algebraMap (MvPolynomial (Fin n) K)
          ((coordCenterIdeal K hr).affineBlowup (MvPolynomial.X (R := K) (Fin.castLE hr i₀))
            (Localization.Away (MvPolynomial.X (R := K) (Fin.castLE hr i₀)))))).radical) where
  n := n
  r := if (i₀ : ℕ) < s then s else s + 1
  le := by split_ifs <;> omega
  coord := ((coordBlowupChartAut K (s := s) hr i₀).trans (coordBlowupAlgEquiv K hr i₀)).toRingHom
  coord_comp_C := RingHom.ext fun c ↦
    ((coordBlowupChartAut K (s := s) hr i₀).trans (coordBlowupAlgEquiv K hr i₀)).commutes c
  etale := RingHom.Etale.of_bijective
    (((coordBlowupChartAut K (s := s) hr i₀).trans (coordBlowupAlgEquiv K hr i₀)).bijective)
  ideal_eq := by
    rw [coordBlowup_radical_ideal_eq]; congr 1; congr 1
    change _ = coordBlowupAlgEquiv K hr i₀ (coordBlowupChartAut K (s := s) hr i₀ _)
    rw [coordBlowupChartAut_prod]

/-- The ambient dimension of `coordBlowupAlgebraicChart` is `n`. -/
@[simp] theorem coordBlowupAlgebraicChart_n (hr : r ≤ n) (hs : s ≤ n) (i₀ : Fin r) :
    (coordBlowupAlgebraicChart K hr hs i₀).n = n := by rfl

/-- The boundary rank of `coordBlowupAlgebraicChart` is `s` when `i₀ < s` and `s + 1` otherwise. -/
@[simp] theorem coordBlowupAlgebraicChart_r (hr : r ≤ n) (hs : s ≤ n) (i₀ : Fin r) :
    (coordBlowupAlgebraicChart K hr hs i₀).r = if (i₀ : ℕ) < s then s else s + 1 := by rfl

/-- Evaluation of `(coordBlowupAlgebraicChart K hr hs i₀).coord` on `p`. -/
theorem coordBlowupAlgebraicChart_coord_apply (hr : r ≤ n) (hs : s ≤ n) (i₀ : Fin r)
    (p : MvPolynomial (Fin (coordBlowupAlgebraicChart K hr hs i₀).n) K) :
    (coordBlowupAlgebraicChart K hr hs i₀).coord p =
      coordBlowupAlgEquiv K hr i₀
        (if his : (i₀ : ℕ) < s then
          MvPolynomial.rename (Fin.cast (coordBlowupAlgebraicChart_n K hr hs i₀)) p
        else MvPolynomial.rename
          ((Equiv.swap (⟨s, by have := i₀.isLt; omega⟩ : Fin n) (Fin.castLE hr i₀)) ∘
            Fin.cast (coordBlowupAlgebraicChart_n K hr hs i₀)) p) := by
  change coordBlowupAlgEquiv K hr i₀ (coordBlowupChartAut K (s := s) hr i₀ p) = _
  congr 1; dsimp [coordBlowupChartAut]; split_ifs with his
  · change p = MvPolynomial.rename (id : Fin n → Fin n) p; rw [MvPolynomial.rename_id]; rfl
  · rfl
end CoordBlowupChart

/-! ### 4. Concrete Normal Crossings and Log Resolution Witnesses on `𝔸²_ℚ` -/
section Witnesses
private lemma localOrder_le_one_of_algebraicChart_prime
    {K R : Type*} [Field K] [CommRing R] {σ : K →+* R} {I : Ideal R}
    (c : AlgebraicChart K σ I) (P : Ideal R) [P.IsPrime]
    (hprime : (I.map (algebraMap R (Localization.AtPrime P))).IsPrime) :
    (I.map (algebraMap R (Localization.AtPrime P))).localOrder ≤ 1 := by
  classical
  let loc : R →+* Localization.AtPrime P := algebraMap R (Localization.AtPrime P)
  have hmap_eq : I.map loc = Ideal.span {loc c.generator} := by
    simpa only [Ideal.map_span, Set.image_singleton] using
      congrArg (Ideal.map loc) c.ideal_eq_span_generator
  have hmem_prod : ∏ i : Fin c.r, loc (c.boundaryCoord i) ∈ Ideal.span {loc c.generator} := by
    rw [← map_prod, ← c.generator_eq_prod]; exact Ideal.mem_span_singleton_self _
  obtain ⟨i₀, _, hi₀⟩ :=
    (hmap_eq ▸ hprime : (Ideal.span {loc c.generator}).IsPrime).prod_mem_iff.mp hmem_prod
  let A := MvPolynomial (Fin c.n) K; let k₀ : Fin c.n := Fin.castLE c.le i₀
  let _ : Algebra K R := σ.toAlgebra; let _ : Algebra A R := c.coord.toAlgebra
  have : IsScalarTower K A R := IsScalarTower.of_algebraMap_eq fun a ↦ (c.coord_C a).symm
  have : Algebra.Etale A R := c.etale
  let D₀ : Derivation K A R := (Algebra.linearMap A R).compDer (MvPolynomial.pderiv k₀)
  let δ : Derivation K R R := D₀.extendOfFormallyEtale R
  have hδ_notMem : δ (c.coord (MvPolynomial.X k₀)) ∉ P := by
    rw [show δ (c.coord (MvPolynomial.X k₀)) = D₀ (MvPolynomial.X k₀) from
      D₀.extendOfFormallyEtale_algebraMap (T := R) (MvPolynomial.X k₀)]
    change algebraMap A R (MvPolynomial.pderiv k₀ (MvPolynomial.X k₀)) ∉ P
    rw [MvPolynomial.pderiv_X_self, map_one]; exact P.one_notMem
  by_contra hnot_le
  have h2 : ((2 : ℕ) : ℕ∞) ≤ (I.map loc).localOrder :=
    ENat.natCast_add_one_le_iff.mpr (not_le.mp hnot_le)
  rw [Ideal.natCast_le_localOrder_iff, hmap_eq] at h2
  rw [c.boundaryCoord_def] at hi₀
  exact δ.algebraMap_notMem_maximalIdeal_sq hδ_notMem (h2 hi₀)

private lemma stalkOrder_le_one_of_isNormalCrossings_of_isPrime_stalkIdeal
    {K : Type u} [Field K] {X : Scheme.{u}} [Scheme.Over X (Spec (.of K))]
    {D :
      X.IdealSheafData}
      (hD : (PaperLib.AlgebraicGeometry.ResolutionOfSingularities.IsNormalCrossings K D)) (x : X)
    (hprime : (D.stalkIdeal x).IsPrime) : D.stalkOrder x ≤ 1 := by
  obtain ⟨U, hxU, ⟨c⟩⟩ := hD x
  let hU : IsAffineOpen U.val := U.property; let P := (hU.primeIdealOf ⟨x, hxU⟩).asIdeal
  let _ : Algebra Γ(X, U) (X.presheaf.stalk x) := (X.presheaf.germ U.val x hxU).hom.toAlgebra
  have : IsLocalization.AtPrime (X.presheaf.stalk x) P := hU.isLocalization_stalk ⟨x, hxU⟩
  let ae := IsLocalization.algEquiv P.primeCompl (Localization.AtPrime P) (X.presheaf.stalk x)
  have he : ae.toRingEquiv.toRingHom.comp (algebraMap Γ(X, U) (Localization.AtPrime P)) =
      (X.presheaf.germ U.val x hxU).hom := RingHom.ext ae.commutes
  have hmap_stalk : (D.stalkIdeal x).comap ae.toRingEquiv.toRingHom =
      (D.ideal U).map (algebraMap Γ(X, U) (Localization.AtPrime P)) := by
    rw [D.stalkIdeal_eq_map U x hxU, ← he, ← Ideal.map_map,
      Ideal.comap_map_of_bijective ae.toRingEquiv.toRingHom ae.bijective]
  rw [D.stalkOrder_eq_orderAt U x hxU, Ideal.orderAt_def]
  exact localOrder_le_one_of_algebraicChart_prime c P (hmap_stalk ▸ Ideal.IsPrime.comap _)

/-- Principal ideal sheaf on `𝔸²_ℚ = Spec (.of (MvPolynomial (Fin 2) ℚ))` generated by `f`. -/
noncomputable def affinePlanePrincipalIdealSheafRat (f : MvPolynomial (Fin 2) ℚ) :
    (Spec (.of (MvPolynomial (Fin 2) ℚ))).IdealSheafData :=
  Scheme.IdealSheafData.ofIdealTop
    ((Ideal.span {f}).map (Scheme.ΓSpecIso (.of (MvPolynomial (Fin 2) ℚ))).inv.hom)

/-- Definitional unfolding of `affinePlanePrincipalIdealSheafRat`. -/
theorem affinePlanePrincipalIdealSheafRat_def (f : MvPolynomial (Fin 2) ℚ) :
    affinePlanePrincipalIdealSheafRat f = Scheme.IdealSheafData.ofIdealTop
      ((Ideal.span {f}).map (Scheme.ΓSpecIso (.of (MvPolynomial (Fin 2) ℚ))).inv.hom) := by rfl

/-- The global-section ideal of `affinePlanePrincipalIdealSheafRat f` on `⊤` is the image of `(f)`
under `ΓSpecIso.inv`. -/
@[simp] theorem ideal_top_affinePlanePrincipalIdealSheafRat (f : MvPolynomial (Fin 2) ℚ) :
    (affinePlanePrincipalIdealSheafRat f).ideal
      ⟨⊤, isAffineOpen_top (Spec (.of (MvPolynomial (Fin 2) ℚ)))⟩ =
      (Ideal.span {f}).map (Scheme.ΓSpecIso (.of (MvPolynomial (Fin 2) ℚ))).inv.hom := by
  simp only [affinePlanePrincipalIdealSheafRat_def, Scheme.IdealSheafData.ofIdealTop_ideal,
    homOfLE_refl, op_id, CategoryTheory.Functor.map_id, CommRingCat.hom_id, Ideal.map_id]

private lemma isEffectiveCartier_affinePlanePrincipalIdealSheafRat_of_ne_zero
    {f : MvPolynomial (Fin 2) ℚ} (hf : f ≠ 0) :
    (affinePlanePrincipalIdealSheafRat f).IsEffectiveCartier := by
  let R := CommRingCat.of (MvPolynomial (Fin 2) ℚ)
  let e := (Scheme.ΓSpecIso R).commRingCatIsoToRingEquiv
  rw [affinePlanePrincipalIdealSheafRat_def, Ideal.map_span, Set.image_singleton]
  exact Scheme.IdealSheafData.isEffectiveCartier_ofIdealTop_span_singleton _ fun U ↦
    (isAffineOpen_top (Spec R)).isSMulRegular_map le_top
      ((TauCeti.isSMulRegular_map_iff e ((Scheme.ΓSpecIso R).inv f)).mp
        ((e.apply_symm_apply f).symm ▸ IsSMulRegular.of_ne_zero hf))

/-- **Coordinate cross witness on `𝔸²_ℚ`**: `(X 0 * X 1)` is normal crossings over `ℚ`. -/
theorem isNormalCrossings_coordCross_affinePlaneRat :
    PaperLib.AlgebraicGeometry.ResolutionOfSingularities.IsNormalCrossings ℚ
      (affinePlanePrincipalIdealSheafRat (MvPolynomial.X 0 * MvPolynomial.X 1)) := by
  let Utop : (Spec (.of (MvPolynomial (Fin 2) ℚ))).affineOpens := ⟨⊤, isAffineOpen_top _⟩
  let φ : MvPolynomial (Fin 2) ℚ →+* Γ(Spec (.of (MvPolynomial (Fin 2) ℚ)), Utop) :=
    (Scheme.ΓSpecIso (.of (MvPolynomial (Fin 2) ℚ))).inv.hom
  have het : φ.Etale := RingHom.Etale.of_bijective
    (Scheme.ΓSpecIso (.of (MvPolynomial (Fin 2) ℚ))).symm.commRingCatIsoToRingEquiv.bijective
  intro x; refine ⟨Utop, trivial, ?_⟩
  have hideal : (affinePlanePrincipalIdealSheafRat
      (MvPolynomial.X 0 * MvPolynomial.X 1)).ideal Utop =
      (Ideal.span {∏ i : Fin 2, MvPolynomial.X (Fin.castLE le_rfl i)}).map φ := by
    rw [Fin.prod_univ_two, Fin.castLE_rfl, id_eq, id_eq]
    exact ideal_top_affinePlanePrincipalIdealSheafRat _
  have hσ : φ.comp MvPolynomial.C = (((Scheme.ΓSpecIso (.of ℚ)).inv ≫
      (Spec (.of (MvPolynomial (Fin 2) ℚ)) ↘ Spec (.of ℚ)).appLE ⊤ Utop.val le_top).hom) := by
    let g := Spec.map (CommRingCat.ofHom (algebraMap ℚ (MvPolynomial (Fin 2) ℚ)))
    have hover : Spec (.of (MvPolynomial (Fin 2) ℚ)) ↘ Spec (.of ℚ) = g := specOverSpec_over
    rw [hover, show g.appLE ⊤ Utop.val le_top = g.appTop by
      simp [Utop, Scheme.Hom.appTop, Scheme.Hom.app_eq_appLE], ← Scheme.ΓSpecIso_inv_naturality]
    rfl
  exact ⟨hσ ▸ (modelAlgebraicChart ℚ 2 2 le_rfl).map φ het hideal.symm⟩

/-- The doubled coordinate axis `(X 0 ^ 2)` on `𝔸²_ℚ` is an effective Cartier divisor. -/
theorem isEffectiveCartier_doubledAxis_affinePlaneRat :
    (affinePlanePrincipalIdealSheafRat (MvPolynomial.X 0 ^ 2)).IsEffectiveCartier :=
  isEffectiveCartier_affinePlanePrincipalIdealSheafRat_of_ne_zero
    (pow_ne_zero 2 (MvPolynomial.X_ne_zero 0))

/-- The closed subscheme cut out by `(X 0 ^ 2)` on `𝔸²_ℚ` is not reduced. -/
theorem not_isReduced_subscheme_doubledAxis_affinePlaneRat :
    ¬ IsReduced (affinePlanePrincipalIdealSheafRat (MvPolynomial.X 0 ^ 2)).subscheme := by
  rw [Scheme.IdealSheafData.isReduced_subscheme_iff_isRadical_ideal]; push Not
  let Utop : (Spec (.of (MvPolynomial (Fin 2) ℚ))).affineOpens := ⟨⊤, isAffineOpen_top _⟩
  refine ⟨Utop, fun hrad ↦ ?_⟩
  let e := (Scheme.ΓSpecIso (.of (MvPolynomial (Fin 2) ℚ))).symm.commRingCatIsoToRingEquiv
  have hideal : (affinePlanePrincipalIdealSheafRat (MvPolynomial.X 0 ^ 2)).ideal Utop =
      (Ideal.span {MvPolynomial.X (R := ℚ) (0 : Fin 2) ^ 2}).map e.toRingHom :=
    ideal_top_affinePlanePrincipalIdealSheafRat _
  have hmem := hrad (x := e (MvPolynomial.X (0 : Fin 2))) ⟨2, by
    rw [hideal, ← map_pow]; exact Ideal.mem_map_of_mem _ (Ideal.mem_span_singleton_self _)⟩
  rw [hideal, map_ringEquiv_eq_comap_symm e] at hmem
  obtain ⟨q, hq⟩ := Ideal.mem_span_singleton.mp (by simpa using hmem :
    MvPolynomial.X (R := ℚ) (0 : Fin 2) ∈ Ideal.span {MvPolynomial.X (R := ℚ) (0 : Fin 2) ^ 2})
  exact MvPolynomial.prime_X.not_isUnit (IsUnit.of_mul_eq_one q
    (mul_left_cancel₀ (MvPolynomial.X_ne_zero (0 : Fin 2)) (by linear_combination -hq)))

/-- **Doubled axis negative witness on `𝔸²_ℚ`**: `(X 0 ^ 2)` is not normal crossings over `ℚ`. -/
theorem not_isNormalCrossings_doubledAxis_affinePlaneRat :
    ¬ (PaperLib.AlgebraicGeometry.ResolutionOfSingularities.IsNormalCrossings ℚ
      (affinePlanePrincipalIdealSheafRat (MvPolynomial.X 0 ^ 2))) :=
  fun h ↦ not_isReduced_subscheme_doubledAxis_affinePlaneRat h.isReduced_subscheme

private lemma prime_cuspidal_mvPoly :
    Prime (MvPolynomial.X 1 ^ 2 - MvPolynomial.X 0 ^ 3 : MvPolynomial (Fin 2) ℚ) := by
  let f : Polynomial (Polynomial ℚ) :=
    Polynomial.X ^ 2 - Polynomial.C ((Polynomial.X : Polynomial ℚ) ^ 3)
  have hf_monic : f.Monic := Polynomial.monic_X_pow_sub_C _ (by decide : 2 ≠ 0)
  have hdeg : f.natDegree = 2 := Polynomial.natDegree_eq_of_degree_eq_some
    (Polynomial.degree_X_pow_sub_C (by decide) ((Polynomial.X : Polynomial ℚ) ^ 3))
  have hf_irred : Irreducible f := by
    rw [hf_monic.irreducible_iff_roots_eq_zero_of_degree_le_three (by omega) (by omega),
      Multiset.eq_zero_iff_forall_notMem]
    intro g hg; have hev := (Polynomial.mem_roots_iff_aeval_eq_zero hf_monic.ne_zero).mp hg
    have hnd := congrArg Polynomial.natDegree (sub_eq_zero.mp (by
      rwa [Polynomial.aeval_def, Polynomial.eval₂_sub, Polynomial.eval₂_X_pow,
        Polynomial.eval₂_C] at hev) : g ^ 2 = (Polynomial.X : Polynomial ℚ) ^ 3)
    rw [Polynomial.natDegree_pow g 2, Polynomial.natDegree_X_pow] at hnd; omega
  let e := Polynomial.Bivariate.equivMvPolynomial ℚ
  exact (show e f = MvPolynomial.X 1 ^ 2 - MvPolynomial.X 0 ^ 3 by
      simp [e, f, Polynomial.Bivariate.equivMvPolynomial]) ▸
    (MulEquiv.prime_iff e.toMulEquiv).mpr
      (UniqueFactorizationMonoid.irreducible_iff_prime.mp hf_irred)

/-- The cuspidal cubic `(X 1 ^ 2 - X 0 ^ 3)` on `𝔸²_ℚ` is an effective Cartier divisor. -/
theorem isEffectiveCartier_cuspidalCubic_affinePlaneRat :
    (affinePlanePrincipalIdealSheafRat
      (MvPolynomial.X 1 ^ 2 - MvPolynomial.X 0 ^ 3)).IsEffectiveCartier :=
  isEffectiveCartier_affinePlanePrincipalIdealSheafRat_of_ne_zero prime_cuspidal_mvPoly.ne_zero

/-- The closed subscheme of the cuspidal cubic `(X 1 ^ 2 - X 0 ^ 3)` on `𝔸²_ℚ` is reduced. -/
theorem isReduced_subscheme_cuspidalCubic_affinePlaneRat :
    IsReduced (affinePlanePrincipalIdealSheafRat
      (MvPolynomial.X 1 ^ 2 - MvPolynomial.X 0 ^ 3)).subscheme := by
  let e := (Scheme.ΓSpecIso (.of (MvPolynomial (Fin 2) ℚ))).symm.commRingCatIsoToRingEquiv
  let f : MvPolynomial (Fin 2) ℚ := MvPolynomial.X 1 ^ 2 - MvPolynomial.X 0 ^ 3
  rw [Scheme.IdealSheafData.isReduced_subscheme_iff_radical_eq]
  refine Scheme.IdealSheafData.ext_of_isAffine ?_
  let Utop : (Spec (.of (MvPolynomial (Fin 2) ℚ))).affineOpens := ⟨⊤, isAffineOpen_top _⟩
  change ((affinePlanePrincipalIdealSheafRat f).ideal Utop).radical =
    (affinePlanePrincipalIdealSheafRat f).ideal Utop
  have he : (Scheme.ΓSpecIso (.of (MvPolynomial (Fin 2) ℚ))).inv.hom = e.toRingHom := rfl
  rw [ideal_top_affinePlanePrincipalIdealSheafRat, he, map_ringEquiv_eq_comap_symm e,
    ← Ideal.comap_radical, Ideal.radical_eq_iff.mpr
      ((Ideal.span_singleton_prime prime_cuspidal_mvPoly.ne_zero).mpr
        prime_cuspidal_mvPoly).isRadical]

private noncomputable def originPrimePlaneRat :
    PrimeSpectrum (CommRingCat.of (MvPolynomial (Fin 2) ℚ)) :=
  ⟨RingHom.ker (MvPolynomial.constantCoeff : MvPolynomial (Fin 2) ℚ →+* ℚ), RingHom.ker_isPrime _⟩

/-- **Cuspidal cubic negative witness on `𝔸²_ℚ`**: although `(X 1 ^ 2 - X 0 ^ 3)` is a reduced
effective Cartier divisor on `𝔸²_ℚ`, it is not an algebraic normal crossings divisor over `ℚ`. -/
theorem not_isNormalCrossings_cuspidalCubic_affinePlaneRat :
    ¬ (PaperLib.AlgebraicGeometry.ResolutionOfSingularities.IsNormalCrossings ℚ
      (affinePlanePrincipalIdealSheafRat
        (MvPolynomial.X 1 ^ 2 - MvPolynomial.X 0 ^ 3))) := by
  intro hnc; let f : MvPolynomial (Fin 2) ℚ := MvPolynomial.X 1 ^ 2 - MvPolynomial.X 0 ^ 3
  let D := affinePlanePrincipalIdealSheafRat f
  let x : PrimeSpectrum (CommRingCat.of (MvPolynomial (Fin 2) ℚ)) := originPrimePlaneRat
  have hx_mem {p : MvPolynomial (Fin 2) ℚ} (hp : MvPolynomial.constantCoeff p = 0) :
      p ∈ x.asIdeal := hp
  have hprime_stalk : (D.stalkIdeal (x : Spec (.of (MvPolynomial (Fin 2) ℚ)))).IsPrime := by
    let Utop : (Spec (.of (MvPolynomial (Fin 2) ℚ))).affineOpens := ⟨⊤, isAffineOpen_top _⟩
    let e := (Spec.stalkIso (.of (MvPolynomial (Fin 2) ℚ)) x).symm.commRingCatIsoToRingEquiv
    have hst_eq : D.stalkIdeal (x : Spec (.of (MvPolynomial (Fin 2) ℚ))) =
        ((Ideal.span {f}).map (algebraMap (CommRingCat.of (MvPolynomial (Fin 2) ℚ))
          (Localization.AtPrime x.asIdeal))).comap e.symm.toRingHom := by
      rw [D.stalkIdeal_eq_map Utop (x : Spec (.of (MvPolynomial (Fin 2) ℚ))) trivial,
        ideal_top_affinePlanePrincipalIdealSheafRat, Ideal.map_map, ← CommRingCat.hom_comp,
        ← Spec.algebraMap_stalkIso_inv x, CommRingCat.hom_comp, CommRingCat.hom_ofHom,
        ← Ideal.map_map]
      exact map_ringEquiv_eq_comap_symm e _
    have : ((Ideal.span {f}).map (algebraMap (CommRingCat.of (MvPolynomial (Fin 2) ℚ))
        (Localization.AtPrime x.asIdeal))).IsPrime :=
      IsLocalization.isPrime_of_isPrime_disjoint x.asIdeal.primeCompl _ (Ideal.span {f})
        ((Ideal.span_singleton_prime prime_cuspidal_mvPoly.ne_zero).mpr prime_cuspidal_mvPoly)
        (Set.disjoint_left.mpr fun a ha haf ↦
          ha (((Ideal.span_singleton_le_iff_mem x.asIdeal).mpr (hx_mem (by simp [f]))) haf))
    rw [hst_eq]; exact Ideal.IsPrime.comap e.symm.toRingHom
  have hle1 := stalkOrder_le_one_of_isNormalCrossings_of_isPrime_stalkIdeal hnc
    (x : Spec (.of (MvPolynomial (Fin 2) ℚ))) hprime_stalk
  have hge2 : (2 : ℕ∞) ≤ D.stalkOrder (x : Spec (.of (MvPolynomial (Fin 2) ℚ))) := by
    rw [show D = _ from affinePlanePrincipalIdealSheafRat_def f,
      Scheme.IdealSheafData.stalkOrder_ofIdealTop_map_ΓSpecIso_inv
        (R := .of (MvPolynomial (Fin 2) ℚ)) (Ideal.span {f}) x]
    change ((2 : ℕ) : ℕ∞) ≤ (Ideal.span {f}).orderAt x
    rw [Ideal.natCast_le_orderAt_iff, ← Localization.AtPrime.map_eq_maximalIdeal, ← Ideal.map_pow]
    refine Ideal.map_mono ((Ideal.span_singleton_le_iff_mem _).mpr ?_)
    rw [show f = MvPolynomial.X 1 ^ 2 - MvPolynomial.X 0 * MvPolynomial.X 0 ^ 2 by ring]
    exact sub_mem (Ideal.pow_mem_pow (hx_mem (by simp)) 2)
      (Ideal.mul_mem_left _ _ (Ideal.pow_mem_pow (hx_mem (by simp)) 2))
  exact absurd (hge2.trans hle1) (by decide)

private lemma nontrivial_affinePlaneRat :
    Nontrivial (Spec (.of (MvPolynomial (Fin 2) ℚ))) :=
  ⟨⟨(⊥ : PrimeSpectrum (CommRingCat.of (MvPolynomial (Fin 2) ℚ))), originPrimePlaneRat, fun h ↦
    MvPolynomial.X_ne_zero (0 : Fin 2) (Ideal.mem_bot.mp ((congrArg PrimeSpectrum.asIdeal h).symm ▸
      (by change MvPolynomial.constantCoeff (MvPolynomial.X 0) = 0; simp :
        (MvPolynomial.X 0 : MvPolynomial (Fin 2) ℚ) ∈ originPrimePlaneRat.asIdeal)))⟩⟩

private lemma isPrincipalization_id_of_isEffectiveCartier {X : Scheme.{u}} [IsRegular X]
    {D : X.IdealSheafData} (hD : D.IsEffectiveCartier) : IsPrincipalization D (𝟙 X) where
  toIsDesingularization := IsDesingularization.of_isIso (𝟙 X)
  isEffectiveCartier_comap := by rw [Scheme.IdealSheafData.comap_id]; exact hD
  isIso_morphismRestrict_of_subset_regularLocus_diff_support _ _ := inferInstance

/-- Positive non-vacuity witness for `Scheme.IdealSheafData.IsNormalCrossings`. -/
theorem exists_nontrivial_isNormalCrossings :
    ∃ (X : Scheme.{0}) (_ : X.Over (Spec (.of ℚ))) (D : X.IdealSheafData),
      Nontrivial X ∧ D ≠ ⊤ ∧
        (PaperLib.AlgebraicGeometry.ResolutionOfSingularities.IsNormalCrossings
        ℚ D) := by
  let D := affinePlanePrincipalIdealSheafRat (MvPolynomial.X 0 * MvPolynomial.X 1)
  have hne_top : D ≠ ⊤ := fun htop ↦ by
    let e := (Scheme.ΓSpecIso (.of (MvPolynomial (Fin 2) ℚ))).symm.commRingCatIsoToRingEquiv
    have h := congrArg (fun I : (Spec (.of (MvPolynomial (Fin 2) ℚ))).IdealSheafData ↦
      I.ideal ⟨⊤, isAffineOpen_top _⟩) htop
    rw [show D = _ from rfl, ideal_top_affinePlanePrincipalIdealSheafRat] at h
    have h1 : e 1 ∈ (Ideal.span {MvPolynomial.X (R := ℚ) 0 * MvPolynomial.X 1}).map e.toRingHom :=
      h ▸ Submodule.mem_top
    rw [map_ringEquiv_eq_comap_symm e] at h1
    obtain ⟨q, hq⟩ := Ideal.mem_span_singleton.mp (by simpa using Ideal.mem_comap.mp h1)
    have hc := congrArg MvPolynomial.constantCoeff hq; simp at hc
  exact ⟨Spec (.of (MvPolynomial (Fin 2) ℚ)), inferInstance, D, nontrivial_affinePlaneRat, hne_top,
    isNormalCrossings_coordCross_affinePlaneRat⟩

/-- Negative non-vacuity witness for `Scheme.IdealSheafData.IsNormalCrossings`. -/
theorem exists_nontrivial_isEffectiveCartier_isReduced_not_isNormalCrossings :
    ∃ (X : Scheme.{0}) (_ : X.Over (Spec (.of ℚ))) (D : X.IdealSheafData),
      Nontrivial X ∧ Smooth (X ↘ Spec (.of ℚ)) ∧ D.IsEffectiveCartier ∧
        IsReduced
          D.subscheme
          ∧ ¬ (PaperLib.AlgebraicGeometry.ResolutionOfSingularities.IsNormalCrossings ℚ D) :=
  ⟨Spec (.of (MvPolynomial (Fin 2) ℚ)), inferInstance,
    affinePlanePrincipalIdealSheafRat (MvPolynomial.X 1 ^ 2 - MvPolynomial.X 0 ^ 3),
    nontrivial_affinePlaneRat, isNormalCrossings_coordCross_affinePlaneRat.smooth_over,
    isEffectiveCartier_cuspidalCubic_affinePlaneRat,
    isReduced_subscheme_cuspidalCubic_affinePlaneRat,
    not_isNormalCrossings_cuspidalCubic_affinePlaneRat⟩

/-- Positive non-vacuity witness for `IsLogResolution`. -/
theorem exists_nontrivial_isLogResolution :
    ∃ (X Y : Scheme.{0}) (_ : X.Over (Spec (.of ℚ))) (_ : Y.Over (Spec (.of ℚ)))
      (I : X.IdealSheafData) (f : Y ⟶ X) (_ : f.IsOver (Spec (.of ℚ))),
      Nontrivial X ∧ I ≠ ⊤ ∧ IsLogResolution ℚ I f := by
  obtain ⟨X, _, D, hnt, hne, hnc⟩ := exists_nontrivial_isNormalCrossings
  have : IsRegular X := hnc.isRegular
  exact ⟨X, X, inferInstance, inferInstance, D, 𝟙 X, inferInstance, hnt, hne,
    { toIsPrincipalization := isPrincipalization_id_of_isEffectiveCartier hnc.isEffectiveCartier
      isNormalCrossings_radical_comap := by
        rw [Scheme.IdealSheafData.comap_id, hnc.radical_eq]; exact hnc }⟩

/-- Negative non-vacuity witness for `IsLogResolution`. -/
theorem exists_nontrivial_isPrincipalization_not_isLogResolution :
    ∃ (X : Scheme.{0}) (_ : X.Over (Spec (.of ℚ))) (D : X.IdealSheafData)
      (f : X ⟶ X) (_ : f.IsOver (Spec (.of ℚ))),
      Nontrivial X ∧ Smooth (X ↘ Spec (.of ℚ)) ∧ IsPrincipalization D f ∧
        ¬ IsLogResolution ℚ D f := by
  obtain ⟨X, _, D, hnt, hsm, hecd, hred, hnot_nc⟩ :=
    exists_nontrivial_isEffectiveCartier_isReduced_not_isNormalCrossings
  have : IsRegular X := IsRegular.of_smooth (X ↘ Spec (.of ℚ))
  have hnot_log : ¬ IsLogResolution ℚ D (𝟙 X) := by
    rw [isLogResolution_iff, Scheme.IdealSheafData.comap_id,
      D.isReduced_subscheme_iff_radical_eq.mp hred]
    exact fun ⟨_, h⟩ ↦ hnot_nc h
  exact ⟨X, inferInstance, D, 𝟙 X, inferInstance, hnt, hsm,
    isPrincipalization_id_of_isEffectiveCartier hecd, hnot_log⟩
end Witnesses
end AlgebraicGeometry
