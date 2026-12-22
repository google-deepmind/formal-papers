module

public import PaperLib.AlgebraicGeometry.ResolutionOfSingularities.TangentCone.Basic
public import PaperLib.AlgebraicGeometry.ResolutionOfSingularities.TangentCone.RegularBlowup
public import TauCeti.AlgebraicGeometry.Blowup.Node

import Mathlib.RingTheory.MvPolynomial.Ideal
import TauCeti.Algebra.Polynomial.Laurent.Coeff
import TauCeti.AlgebraicGeometry.Birational.Irreducible
import TauCeti.AlgebraicGeometry.Blowup.Exceptional
import TauCeti.AlgebraicGeometry.Blowup.Extension
import TauCeti.AlgebraicGeometry.Blowup.Restriction
import TauCeti.AlgebraicGeometry.Morphisms.Modification.Composition

/-!
# Iterated Origin-Blowup Strong Resolution of $A_{n-1}$ Double Points

Inductive desingularization of $A_{n-1}$ double points $\mathcal{X}_n =
\mathrm{Spec}(R[x, y] / (x y - \pi^n))$ over a discrete valuation ring $(R, (\pi))$ by iterated
origin blowups, finite modification blowup towers (`AlgebraicGeometry.IsBlowupTower`), and concrete
witnesses over $\mathbb{Q}[T]_{(T)}$ (`ratPolyLocX`).

## Main declarations

* `TauCeti.NodeAlgebra`: `isDomain_of_ne_zero`, `isDomain_pow`,
  `originIdeal_eq_map_comap_maximalIdeal`.
* `AlgebraicGeometry`: `isIntegral_spec_nodeAlgebra_pow`, `isRegular_spec_nodeAlgebra_pow_iff`,
  `nodeOriginPoint`, `compl_regularLocus_spec_nodeAlgebra_pow`, `regularLocus_spec_nodeAlgebra_pow`,
  `nodeOriginBlowupMulProj`, `nodeOriginBlowupProj`, `isModification_nodeOriginBlowupProj`,
  `isIso_morphismRestrict_of_subset_regularLocus_nodeOriginBlowupProj`,
  `isRegular_proj_originIdeal_iff`, `isStrongResolution_nodeOriginBlowupProj_iff`,
  `compl_regularLocus_proj_originIdeal`, `IsBlowupTower`,
  `exists_blowupTower_strongResolution_nodeAlgebra_pow`,
  `admitsStrongResolution_spec_nodeAlgebra_pow`, `exists_nodal_strongResolution_nodeAlgebra_pow`,
  `ratPolyUniformizer`, `exists_two_step_blowupTower_strongResolution_ratPolyUniformizer_four`.
-/
@[expose] public section
universe u
open CategoryTheory CategoryTheory.Limits MorphismProperty TopologicalSpace
open TauCeti TauCeti.AlgebraicGeometry TauCeti.NodeAlgebra reesAlgebra
open scoped Polynomial

namespace TauCeti.NodeAlgebra
/-! ### 1. Domain and Origin-Ideal Properties of Nodal Algebras -/
section Domain
variable {R : Type*} [CommRing R] [IsDomain R]
/-- For `a ≠ 0` in a domain `R`, `NodeAlgebra R a` embeds into `LaurentPolynomial R` via `x ↦ T`,
`y ↦ a T⁻¹` and hence is an integral domain. -/
theorem isDomain_of_ne_zero {a : R} (ha : a ≠ 0) : IsDomain (NodeAlgebra R a) := by
  let S := Localization.Away (coord a 0); let L := LaurentPolynomial R
  have hc0 : coord a 0 ∈ nonZeroDivisors (NodeAlgebra R a) :=
    coord_mem_nonZeroDivisors (mem_nonZeroDivisors_of_ne_zero ha) 0
  have hunit : (LaurentPolynomial.T 1 : L) * (LaurentPolynomial.C a * LaurentPolynomial.T (-1)) =
      algebraMap R L a := by
    rw [← mul_assoc, mul_comm (LaurentPolynomial.T 1), mul_assoc, ← LaurentPolynomial.T_add,
      add_neg_cancel, LaurentPolynomial.T_zero, mul_one]; rfl
  let φ : NodeAlgebra R a →ₐ[R] L :=
    lift a (LaurentPolynomial.T 1) (LaurentPolynomial.C a * LaurentPolynomial.T (-1)) hunit
  have huS : IsUnit (algebraMap (NodeAlgebra R a) S (coord a 0)) :=
    IsLocalization.Away.algebraMap_isUnit (S := S) (coord a 0)
  let uS : Sˣ := huS.unit
  let β : L →ₐ[R] S :=
    { toRingHom := LaurentPolynomial.eval₂ (algebraMap R S) uS
      commutes' := fun r ↦ LaurentPolynomial.eval₂_C _ _ r }
  have hβφ : β.comp φ = IsScalarTower.toAlgHom R (NodeAlgebra R a) S := by
    apply hom_ext
    · rw [AlgHom.comp_apply, IsScalarTower.coe_toAlgHom', lift_coord_zero]
      change LaurentPolynomial.eval₂ (algebraMap R S) uS (LaurentPolynomial.T 1) = _
      rw [LaurentPolynomial.eval₂_T, zpow_one]; rfl
    · rw [AlgHom.comp_apply, IsScalarTower.coe_toAlgHom', lift_coord_one]
      change LaurentPolynomial.eval₂ (algebraMap R S) uS
        (LaurentPolynomial.C a * LaurentPolynomial.T (-1)) = _
      rw [map_mul, LaurentPolynomial.eval₂_C, LaurentPolynomial.eval₂_T, zpow_neg_one]
      refine huS.mul_left_cancel ?_
      change (uS : S) * (algebraMap R S a * ↑uS⁻¹) =
        algebraMap (NodeAlgebra R a) S (coord a 0) * algebraMap (NodeAlgebra R a) S (coord a 1)
      rw [← mul_assoc, mul_comm (uS : S), mul_assoc, Units.mul_inv, mul_one, ← map_mul,
        coord_zero_mul_coord_one, IsScalarTower.algebraMap_apply R (NodeAlgebra R a) S]
  have hinj : Function.Injective φ := fun x y hxy ↦
    IsLocalization.injective S (Submonoid.powers_le.mpr hc0) <| by
      have h1 : (β.comp φ) x = (β.comp φ) y := by simp [hxy]
      rwa [hβφ, IsScalarTower.coe_toAlgHom'] at h1
  exact hinj.isDomain φ.toRingHom

/-- For `π ≠ 0` in an integral domain `R` and `n : ℕ`, `NodeAlgebra R (π ^ n)` is a domain. -/
theorem isDomain_pow {π : R} (hπ : π ≠ 0) (n : ℕ) : IsDomain (NodeAlgebra R (π ^ n)) :=
  isDomain_of_ne_zero (pow_ne_zero n hπ)
end Domain

section OriginIdeal
variable {R : Type*} [CommRing R] [IsDomain R] [IsDiscreteValuationRing R]
/-- Over a DVR `R`, `originIdeal π a = ((𝔪_R).comap constantCoeff).map (mk a)`. -/
theorem originIdeal_eq_map_comap_maximalIdeal {π : R} (hπ : Irreducible π) (a : R) :
    originIdeal π a =
      ((IsLocalRing.maximalIdeal R).comap
        (MvPolynomial.constantCoeff : MvPolynomial (Fin 2) R →+* R)).map (mk a) := by
  refine le_antisymm ?_ ?_
  · rw [originIdeal_def, Ideal.span_le]
    rintro _ (rfl | rfl | rfl)
    · rw [← AlgHom.commutes (mk a)]
      exact Ideal.mem_map_of_mem _ (by
        rw [Ideal.mem_comap, MvPolynomial.algebraMap_eq, MvPolynomial.constantCoeff_C]
        exact hπ.not_isUnit)
    · rw [← mk_X]; exact Ideal.mem_map_of_mem _ (by simp)
    · rw [← mk_X]; exact Ideal.mem_map_of_mem _ (by simp)
  · rw [Ideal.map_le_iff_le_comap]; intro p hp; rw [Ideal.mem_comap]
    have hm := (IsDiscreteValuationRing.irreducible_iff_uniformizer π).mp hπ
    obtain ⟨r, hr⟩ := Ideal.mem_span_singleton'.mp
      (hm ▸ (show MvPolynomial.constantCoeff p ∈ IsLocalRing.maximalIdeal R from hp))
    have hX : p - MvPolynomial.C (MvPolynomial.constantCoeff p) ∈
        MvPolynomial.idealOfVars (Fin 2) R := by
      rw [← pow_one (MvPolynomial.idealOfVars (Fin 2) R), MvPolynomial.mem_pow_idealOfVars_iff']
      intro x hx
      obtain rfl : x = 0 := (Finsupp.degree_eq_zero_iff x).mp (by omega)
      simp [MvPolynomial.constantCoeff_eq]
    have hvars : MvPolynomial.idealOfVars (Fin 2) R ≤ (originIdeal π a).comap (mk a) :=
      Ideal.span_le.mpr (Set.range_subset_iff.mpr fun i ↦ by simp [coord_mem_originIdeal])
    have hC : (mk a : MvPolynomial (Fin 2) R →+* NodeAlgebra R a)
        (MvPolynomial.C (MvPolynomial.constantCoeff p)) =
        algebraMap R _ r * algebraMap R _ π := by
      rw [← hr, ← map_mul]; simp [← MvPolynomial.algebraMap_eq]
    rw [← sub_add_cancel p (MvPolynomial.C (MvPolynomial.constantCoeff p)), map_add, hC]
    exact add_mem (hvars hX) ((originIdeal π a).mul_mem_left _ (algebraMap_mem_originIdeal π a))

/-- Over a DVR `R` with uniformizer `π` and `1 ≤ n`, `originIdeal π (π ^ n)` is maximal. -/
theorem isMaximal_originIdeal_pow {π : R} (hπ : Irreducible π) {n : ℕ} (hn : 1 ≤ n) :
    (originIdeal π (π ^ n)).IsMaximal := by
  rw [originIdeal_eq_map_comap_maximalIdeal hπ (π ^ n)]
  exact isMaximal_map_quotient_X_mul_X_sub_C (Ideal.pow_mem_of_mem _ hπ.not_isUnit n hn)
end OriginIdeal
end TauCeti.NodeAlgebra

namespace AlgebraicGeometry
/-! ### 2. Regularity Dichotomy and Singular Locus of Nodal Models over a DVR -/
section NodeSingularLocus
variable {R : Type u} [CommRing R] [IsDomain R]
/-- For `a ≠ 0` in an integral domain `R`, `Spec (.of (NodeAlgebra R a))` is an integral scheme. -/
theorem isIntegral_spec_nodeAlgebra_of_ne_zero {a : R} (ha : a ≠ 0) :
    IsIntegral (Spec (.of (NodeAlgebra R a))) :=
  have := isDomain_of_ne_zero ha
  (affine_isIntegral_iff (.of (NodeAlgebra R a))).mpr inferInstance

/-- For `π ≠ 0` in a domain `R` and `n : ℕ`, `Spec (.of (NodeAlgebra R (π ^ n)))` is integral. -/
theorem isIntegral_spec_nodeAlgebra_pow {π : R} (hπ : π ≠ 0) (n : ℕ) :
    IsIntegral (Spec (.of (NodeAlgebra R (π ^ n)))) :=
  isIntegral_spec_nodeAlgebra_of_ne_zero (pow_ne_zero n hπ)

section DVR
variable [IsDiscreteValuationRing R] {π : R}
/-- Over a DVR `R`, `Spec (.of (NodeAlgebra R (π ^ n)))` is regular iff `n ≤ 1`. -/
theorem isRegular_spec_nodeAlgebra_pow_iff (hπ : Irreducible π) (n : ℕ) :
    IsRegular (Spec (.of (NodeAlgebra R (π ^ n)))) ↔ n ≤ 1 :=
  (isRegular_Spec_iff (.of (NodeAlgebra R (π ^ n)))).trans (isRegularRing_pow_iff hπ n)

/-- The closed origin point `o_n = V(π, x, y)` of `Spec (.of (NodeAlgebra R (π ^ n)))` (`1 ≤ n`). -/
noncomputable def nodeOriginPoint (hπ : Irreducible π) {n : ℕ} (hn : 1 ≤ n) :
    Spec (.of (NodeAlgebra R (π ^ n))) :=
  (⟨originIdeal π (π ^ n), (isMaximal_originIdeal_pow hπ hn).isPrime⟩ :
    PrimeSpectrum (NodeAlgebra R (π ^ n)))

/-- Definitional unfolding of `nodeOriginPoint hπ hn`. -/
theorem nodeOriginPoint_def (hπ : Irreducible π) {n : ℕ} (hn : 1 ≤ n) : nodeOriginPoint hπ hn =
    (⟨originIdeal π (π ^ n), (isMaximal_originIdeal_pow hπ hn).isPrime⟩ : PrimeSpectrum _) := rfl

/-- The underlying prime ideal of `nodeOriginPoint hπ hn` is `originIdeal π (π ^ n)`. -/
@[simp, grind =] theorem asIdeal_nodeOriginPoint (hπ : Irreducible π) {n : ℕ} (hn : 1 ≤ n) :
    (nodeOriginPoint hπ hn).asIdeal = originIdeal π (π ^ n) := rfl

/-- For `1 ≤ n`, `{nodeOriginPoint hπ hn}` is closed in `Spec (.of (NodeAlgebra R (π ^ n)))`. -/
theorem isClosed_singleton_nodeOriginPoint (hπ : Irreducible π) {n : ℕ} (hn : 1 ≤ n) :
    IsClosed ({nodeOriginPoint hπ hn} : Set (Spec (.of (NodeAlgebra R (π ^ n))))) :=
  (PrimeSpectrum.isClosed_singleton_iff_isMaximal (nodeOriginPoint hπ hn)).mpr
    (isMaximal_originIdeal_pow hπ hn)

/-- On `Spec (.of (NodeAlgebra R (π ^ n)))` (`1 ≤ n`), `D(x) ∪ D(y) = {nodeOriginPoint hπ hn}ᶜ`. -/
theorem coe_iSup_basicOpen_coord_eq_compl_nodeOriginPoint (hπ : Irreducible π) {n : ℕ}
    (hn : 1 ≤ n) : ((⨆ i, PrimeSpectrum.basicOpen (coord (π ^ n) i) :
      (Spec (.of (NodeAlgebra R (π ^ n)))).Opens) : Set _) = {nodeOriginPoint hπ hn}ᶜ := by
  ext p; refine ⟨fun hp heq ↦ ?_, fun hne ↦ ?_⟩
  · obtain ⟨i, hi⟩ := Opens.mem_iSup.mp hp
    exact hi (heq ▸ coord_mem_originIdeal π (π ^ n) i)
  · by_contra hnot
    have hall : ∀ i : Fin 2, coord (π ^ n) i ∈ p.asIdeal := fun i ↦ by
      by_contra hi; exact hnot (Opens.mem_iSup.mpr ⟨i, hi⟩)
    refine hne (PrimeSpectrum.ext ?_)
    have hπnP : algebraMap R (NodeAlgebra R (π ^ n)) (π ^ n) ∈ p.asIdeal := by
      rw [← coord_zero_mul_coord_one]; exact p.asIdeal.mul_mem_right _ (hall 0)
    have hπP : algebraMap R (NodeAlgebra R (π ^ n)) π ∈ p.asIdeal :=
      p.isPrime.mem_of_pow_mem n (by rwa [map_pow] at hπnP)
    have hle : originIdeal π (π ^ n) ≤ p.asIdeal := originIdeal_def π _ ▸ Ideal.span_le.mpr
      (by rintro _ (rfl | rfl | rfl) <;> [exact hπP; exact hall 0; exact hall 1])
    exact ((isMaximal_originIdeal_pow hπ hn).eq_of_le p.isPrime.ne_top hle).symm

/-- For `2 ≤ n`, `(Spec (.of (NodeAlgebra R (π ^ n)))).regularLocusᶜ = {nodeOriginPoint hπ _}`. -/
theorem compl_regularLocus_spec_nodeAlgebra_pow (hπ : Irreducible π) {n : ℕ} (hn : 2 ≤ n) :
    (Spec (.of (NodeAlgebra R (π ^ n)))).regularLocusᶜ = {nodeOriginPoint hπ (by omega)} := by
  ext p; have : p.asIdeal.IsPrime := p.isPrime
  rw [Set.mem_compl_iff, Scheme.mem_regularLocus,
    isRegularLocalRing_stalk_Spec_iff (.of (NodeAlgebra R (π ^ n))) p,
    isRegularLocalRing_localization_iff_ne hπ hn p.asIdeal, not_ne_iff,
    ← originIdeal_eq_map_comap_maximalIdeal hπ (π ^ n), Set.mem_singleton_iff]
  exact ⟨fun h ↦ PrimeSpectrum.ext h, fun h ↦ congrArg PrimeSpectrum.asIdeal h⟩

/-- For `2 ≤ n`, the regular locus of `Spec (.of (NodeAlgebra R (π ^ n)))` equals `D(x) ∪ D(y)`. -/
theorem regularLocus_spec_nodeAlgebra_pow (hπ : Irreducible π) {n : ℕ} (hn : 2 ≤ n) :
    (Spec (.of (NodeAlgebra R (π ^ n)))).regularLocus =
      ((⨆ i, PrimeSpectrum.basicOpen (coord (π ^ n) i) :
        (Spec (.of (NodeAlgebra R (π ^ n)))).Opens) : Set _) := by
  rw [coe_iSup_basicOpen_coord_eq_compl_nodeOriginPoint hπ (by omega),
    ← compl_regularLocus_spec_nodeAlgebra_pow hπ hn, compl_compl]

/-- For every `n : ℕ`, `(Spec (.of (NodeAlgebra R (π ^ n)))).regularLocus` is Zariski open. -/
theorem isOpen_regularLocus_spec_nodeAlgebra_pow (hπ : Irreducible π) (n : ℕ) :
    IsOpen (Spec (.of (NodeAlgebra R (π ^ n)))).regularLocus := by
  by_cases hn : n ≤ 1
  · have := (isRegular_spec_nodeAlgebra_pow_iff hπ n).mpr hn
    rw [Scheme.regularLocus_eq_univ]; exact isOpen_univ
  · rw [regularLocus_spec_nodeAlgebra_pow hπ (by omega)]
    exact (⨆ i, PrimeSpectrum.basicOpen (coord (π ^ n) i) :
      (Spec (.of (NodeAlgebra R (π ^ n)))).Opens).isOpen
end DVR
end NodeSingularLocus

/-! ### 3. Single Origin-Blowup Modification and Chart Structure -/
section SingleBlowup
private noncomputable def projIdealSheafIso {A : Type u} [CommRing A] (I : Ideal A) :
    Proj (grade I) ≅
      (Scheme.IdealSheafData.ofIdealTop (I.map (Scheme.ΓSpecIso (.of A)).inv.hom)).blowup := by
  set πI := Proj.toSpecZero (grade I) ≫ Spec.map (gradeZeroEquiv I).toCommRingCatIso.hom
  let C := Scheme.IdealSheafData.ofIdealTop (I.map (Scheme.ΓSpecIso (.of A)).inv.hom)
  have hCart₁ : (C.comap πI).IsEffectiveCartier :=
    affineBlowupExceptionalIdeal_eq_comap_toSpecZero I ▸
      isEffectiveCartier_affineBlowupExceptionalIdeal I
  have hCart₂ : (C.comap C.blowupToBase).IsEffectiveCartier :=
    C.isEffectiveCartier_comap_blowupToBase
  exact
    { hom := C.blowupLift πI hCart₁, inv := projReesAlgebraLift I C.blowupToBase hCart₂
      hom_inv_id := projReesAlgebra_hom_ext
        (by rw [Category.assoc, projReesAlgebraLift_toSpecZero, C.blowupLift_blowupToBase,
              Category.id_comp])
        (by rw [Category.assoc, projReesAlgebraLift_toSpecZero, C.blowupLift_blowupToBase]
            exact hCart₁)
      inv_hom_id := C.blowup_hom_ext
        (by rw [Category.assoc, C.blowupLift_blowupToBase, projReesAlgebraLift_toSpecZero,
              Category.id_comp])
        (by rw [Category.assoc, C.blowupLift_blowupToBase, projReesAlgebraLift_toSpecZero]
            exact hCart₂) }

private lemma projIdealSheafIso_hom_blowupToBase {A : Type u} [CommRing A] (I : Ideal A) :
    (projIdealSheafIso I).hom ≫ (Scheme.IdealSheafData.ofIdealTop
      (I.map (Scheme.ΓSpecIso (.of A)).inv.hom)).blowupToBase =
      Proj.toSpecZero (grade I) ≫ Spec.map (gradeZeroEquiv I).toCommRingCatIso.hom :=
  Scheme.IdealSheafData.blowupLift_blowupToBase _ _ _

private lemma disjoint_support_ofIdealTop_of_disjoint_zeroLocus {A : Type u} [CommRing A]
    {I : Ideal A} {U : (Spec (.of A)).Opens}
    (hdisj : Disjoint (α := Set (PrimeSpectrum A)) (U : Set (Spec (.of A)))
      (PrimeSpectrum.zeroLocus (I : Set A))) :
    Disjoint (U : Set (Spec (.of A))) ((Scheme.IdealSheafData.ofIdealTop
      (I.map (Scheme.ΓSpecIso (.of A)).inv.hom)).support : Set (Spec (.of A))) := by
  let X := Spec (.of A)
  let C : X.IdealSheafData :=
    Scheme.IdealSheafData.ofIdealTop (I.map (Scheme.ΓSpecIso (.of A)).inv.hom)
  let q : CommRingCat.of A ⟶ .of (A ⧸ I) := CommRingCat.ofHom (Ideal.Quotient.mk I)
  have hker : (Spec.map q).ker = C := by
    rw [Scheme.Hom.ker_Spec_map, CommRingCat.hom_ofHom, Ideal.mk_ker]
  have : IsClosedImmersion (Spec.map q) :=
    IsClosedImmersion.spec_of_surjective q Ideal.Quotient.mk_surjective
  refine Set.disjoint_left.mpr fun p hpU hpC ↦ ?_
  have hmem : p ∈ (C.support : Set X) := hpC
  rw [← hker, Scheme.Hom.support_ker] at hmem
  have hcl : p ∈ closure (Set.range (Spec.map q)) := hmem
  rw [(Spec.map q).isClosedEmbedding.isClosed_range.closure_eq] at hcl
  obtain ⟨z, rfl⟩ := hcl
  refine Set.disjoint_left.mp hdisj hpU fun r hr ↦ ?_
  change Ideal.Quotient.mk I r ∈ z.asIdeal
  rw [Ideal.Quotient.eq_zero_iff_mem.mpr hr]; exact z.asIdeal.zero_mem

private lemma isModification_originIdeal_blowup {R : Type u} [CommRing R] [IsDomain R] {π b : R}
    (hb : b ≠ 0) :
    IsModification (Proj.toSpecZero (grade (originIdeal π b)) ≫
      Spec.map (gradeZeroEquiv (originIdeal π b)).toCommRingCatIso.hom) := by
  have : IsDomain (NodeAlgebra R b) := isDomain_of_ne_zero hb
  let A := NodeAlgebra R b; let I := originIdeal π b; let X := Spec (.of A)
  let C : X.IdealSheafData :=
    Scheme.IdealSheafData.ofIdealTop (I.map (Scheme.ΓSpecIso (.of A)).inv.hom)
  let U : X.Opens := ⨆ i, PrimeSpectrum.basicOpen (coord b i)
  have hc0_ne : coord b 0 ≠ 0 :=
    mem_nonZeroDivisors_iff_ne_zero.mp
      (coord_mem_nonZeroDivisors (mem_nonZeroDivisors_of_ne_zero hb) 0)
  have hp0 : (⊥ : PrimeSpectrum A) ∈ U :=
    Opens.mem_iSup.mpr ⟨0, fun hmem ↦ hc0_ne (Ideal.mem_bot.mp hmem)⟩
  have hdisj : Disjoint (U : Set X) (C.support : Set X) :=
    disjoint_support_ofIdealTop_of_disjoint_zeroLocus <| Set.disjoint_left.mpr fun p hp hz ↦ by
      obtain ⟨i, hi⟩ := Opens.mem_iSup.mp hp; exact hi (hz (coord_mem_originIdeal π b i))
  have : IsProper (Proj.toSpecZero (grade I) ≫ Spec.map (gradeZeroEquiv I).toCommRingCatIso.hom) :=
    isProper_blowup π b
  have : MorphismProperty.ContainsIdentities @IsProper :=
    MorphismProperty.IsMultiplicative.toContainsIdentities
  have : IsProper C.blowupToBase := by
    have hinv : (projIdealSheafIso I).inv ≫
        (Proj.toSpecZero (grade I) ≫ Spec.map (gradeZeroEquiv I).toCommRingCatIso.hom) =
        C.blowupToBase := by rw [← projIdealSheafIso_hom_blowupToBase, Iso.inv_hom_id_assoc]
    rw [← hinv]
    exact MorphismProperty.comp_mem (W := @IsProper) _ _ (MorphismProperty.of_isIso _ _) ‹_›
  have : IsIntegral X := (affine_isIntegral_iff (.of A)).mpr inferInstance
  have : IsModification C.blowupToBase := C.isModification_blowupToBase_of_isProper
    (C.support.compl.isOpen.dense ⟨(⊥ : PrimeSpectrum A), Set.disjoint_left.mp hdisj hp0⟩)
  rw [← projIdealSheafIso_hom_blowupToBase I]; infer_instance

variable {R : Type u} [CommRing R]
/-- Affine Rees blowup projection of `x y = π ^ 2 * a` along `originIdeal π (π ^ 2 * a)`. -/
noncomputable def nodeOriginBlowupMulProj (π a : R) :
    Proj (grade (originIdeal π (π ^ 2 * a))) ⟶ Spec (.of (NodeAlgebra R (π ^ 2 * a))) :=
  Proj.toSpecZero (grade (originIdeal π (π ^ 2 * a))) ≫
    Spec.map (gradeZeroEquiv (originIdeal π (π ^ 2 * a))).toCommRingCatIso.hom

/-- Definitional unfolding of `nodeOriginBlowupMulProj π a`. -/
theorem nodeOriginBlowupMulProj_def (π a : R) : nodeOriginBlowupMulProj π a =
    Proj.toSpecZero (grade (originIdeal π (π ^ 2 * a))) ≫
      Spec.map (gradeZeroEquiv (originIdeal π (π ^ 2 * a))).toCommRingCatIso.hom := rfl

/-- Affine Rees blowup projection `β_n` of `x y = π ^ (n + 2)` along `(π, x, y)`. -/
noncomputable def nodeOriginBlowupProj (π : R) (n : ℕ) :
    Proj (grade (originIdeal π (π ^ (n + 2)))) ⟶ Spec (.of (NodeAlgebra R (π ^ (n + 2)))) :=
  Proj.toSpecZero (grade (originIdeal π (π ^ (n + 2)))) ≫
    Spec.map (gradeZeroEquiv (originIdeal π (π ^ (n + 2)))).toCommRingCatIso.hom

/-- Definitional unfolding of `nodeOriginBlowupProj π n`. -/
theorem nodeOriginBlowupProj_def (π : R) (n : ℕ) : nodeOriginBlowupProj π n =
    Proj.toSpecZero (grade (originIdeal π (π ^ (n + 2)))) ≫
      Spec.map (gradeZeroEquiv (originIdeal π (π ^ (n + 2)))).toCommRingCatIso.hom := rfl

/-- `nodeOriginBlowupMulProj π a` followed by `Spec (algebraMap R _)` is `blowupToSpec π a`. -/
@[reassoc (attr := simp)]
theorem nodeOriginBlowupMulProj_comp_spec_algebraMap (π a : R) : nodeOriginBlowupMulProj π a ≫
    Spec.map (CommRingCat.ofHom (algebraMap R _)) = blowupToSpec π a := by
  rw [blowupToSpec_def, nodeOriginBlowupMulProj_def, Category.assoc]

/-- `nodeOriginBlowupMulProj π a` is proper over any commutative ring `R`. -/
instance isProper_nodeOriginBlowupMulProj (π a : R) : IsProper (nodeOriginBlowupMulProj π a) :=
  isProper_blowup π (π ^ 2 * a)

/-- `nodeOriginBlowupProj π n` is proper over any commutative ring `R`. -/
instance isProper_nodeOriginBlowupProj (π : R) (n : ℕ) : IsProper (nodeOriginBlowupProj π n) :=
  isProper_blowup π (π ^ (n + 2))

/-- Over a domain `R` with `π ≠ 0` and `a ≠ 0`, `nodeOriginBlowupMulProj π a` is a modification. -/
theorem isModification_nodeOriginBlowupMulProj [IsDomain R] {π a : R} (hπ : π ≠ 0) (ha : a ≠ 0) :
    IsModification (nodeOriginBlowupMulProj π a) :=
  isModification_originIdeal_blowup (mul_ne_zero (pow_ne_zero 2 hπ) ha)

/-- Over a domain `R` with `π ≠ 0`, `nodeOriginBlowupProj π n` is a modification. -/
theorem isModification_nodeOriginBlowupProj [IsDomain R] {π : R} (hπ : π ≠ 0) (n : ℕ) :
    IsModification (nodeOriginBlowupProj π n) :=
  isModification_originIdeal_blowup (pow_ne_zero (n + 2) hπ)

section DVRBlowup
variable [IsDomain R] [IsDiscreteValuationRing R] {π : R}
/-- `nodeOriginBlowupProj π n` is an isomorphism over every open inside `regularLocus`. -/
theorem isIso_morphismRestrict_of_subset_regularLocus_nodeOriginBlowupProj (hπ : Irreducible π)
    (n : ℕ) {W : (Spec (.of (NodeAlgebra R (π ^ (n + 2))))).Opens}
    (hW : (W : Set _) ⊆ (Spec (.of (NodeAlgebra R (π ^ (n + 2))))).regularLocus) :
    IsIso (nodeOriginBlowupProj π n ∣_ W) :=
  IsZariskiLocalAtTarget.restrict_of_le (MorphismProperty.isomorphisms Scheme)
    (isIso_morphismRestrict_iSup_basicOpen_coord π (π ^ (n + 2)))
    (hW.trans_eq (regularLocus_spec_nodeAlgebra_pow hπ (by omega)))

/-- The coordinate charts `Spec (.of (NodeAlgebra R π))` of the origin blowup are regular. -/
theorem isRegular_spec_nodeAlgebra_uniformizer (hπ : Irreducible π) :
    IsRegular (Spec (.of (NodeAlgebra R π))) := by
  have h1 := (isRegular_spec_nodeAlgebra_pow_iff hπ 1).mpr le_rfl; rwa [pow_one] at h1

/-- `Proj (grade (originIdeal π (π ^ (n + 2))))` is regular iff `n ≤ 1`. -/
theorem isRegular_proj_originIdeal_iff (hπ : Irreducible π) (n : ℕ) :
    IsRegular (Proj (grade (originIdeal π (π ^ (n + 2))))) ↔ n ≤ 1 := by
  have : IsNoetherianRing (NodeAlgebra R (π ^ (n + 2))) := Algebra.FiniteType.isNoetherianRing R _
  have : LocallyOfFiniteType (nodeOriginBlowupProj π n) :=
    (inferInstance : IsProper (nodeOriginBlowupProj π n)).toLocallyOfFiniteType
  have : IsLocallyNoetherian (Proj (grade (originIdeal π (π ^ (n + 2))))) :=
    LocallyOfFiniteType.isLocallyNoetherian (nodeOriginBlowupProj π n)
  rw [isRegular_iff_forall_stalk]
  exact ⟨fun ⟨_, h⟩ ↦ (isRegularLocalRing_stalk_blowup_iff n hπ).mp h,
    fun hn ↦ ⟨inferInstance, (isRegularLocalRing_stalk_blowup_iff n hπ).mpr hn⟩⟩

/-- `nodeOriginBlowupProj π n` is a strong resolution iff `n ≤ 1`. -/
theorem isStrongResolution_nodeOriginBlowupProj_iff (hπ : Irreducible π) (n : ℕ) :
    IsStrongResolution (nodeOriginBlowupProj π n) ↔ n ≤ 1 := by
  rw [isStrongResolution_iff, isDesingularization_iff, isRegular_proj_originIdeal_iff hπ n]
  exact ⟨fun ⟨⟨_, hn⟩, _⟩ ↦ hn, fun hn ↦
    ⟨⟨isModification_nodeOriginBlowupProj hπ.ne_zero n, hn⟩, fun _ hW ↦
      isIso_morphismRestrict_of_subset_regularLocus_nodeOriginBlowupProj hπ n hW⟩⟩

/-- `nodeOriginBlowupProj π 0` is a strong resolution of `x y = π ^ 2`. -/
theorem isStrongResolution_nodeOriginBlowupProj_zero (hπ : Irreducible π) :
    IsStrongResolution (nodeOriginBlowupProj π 0) :=
  (isStrongResolution_nodeOriginBlowupProj_iff hπ 0).mpr (Nat.zero_le 1)

/-- `nodeOriginBlowupProj π 1` is a strong resolution of `x y = π ^ 3`. -/
theorem isStrongResolution_nodeOriginBlowupProj_one (hπ : Irreducible π) :
    IsStrongResolution (nodeOriginBlowupProj π 1) :=
  (isStrongResolution_nodeOriginBlowupProj_iff hπ 1).mpr le_rfl

/-- For `2 ≤ n`, `(Proj (grade (originIdeal π (π ^ 2 * π ^ n)))).regularLocusᶜ` is the base-chart
origin singleton `{blowupBaseChartOrigin hπ0 ha}`. -/
theorem compl_regularLocus_proj_originIdeal (hπ : Irreducible π) {n : ℕ} (hn : 2 ≤ n)
    (hπ0 : π ∈ nonZeroDivisors R) (ha : π ^ n ∈ IsLocalRing.maximalIdeal R) :
    (Proj (grade (originIdeal π (π ^ 2 * π ^ n)))).regularLocusᶜ = {blowupBaseChartOrigin hπ0 ha} :=
  Set.ext fun x ↦ by rw [Set.mem_compl_iff, Scheme.mem_regularLocus,
    isRegularLocalRing_stalk_blowup_iff_ne hπ hn hπ0 ha x, not_ne_iff, Set.mem_singleton_iff]
end DVRBlowup
end SingleBlowup

/-! ### 4. Modification Blowup Towers and Iterated $\lfloor n / 2 \rfloor$-Step Resolution -/
section BlowupTower
/-- `IsBlowupTower k f` expresses that `f : Y ⟶ X` factors as a tower of `k` proper birational
blowup modifications `C.blowupToBase : C.blowup ⟶ ·` followed at the top by an isomorphism. -/
inductive IsBlowupTower : ℕ → ∀ {Y X : Scheme.{u}}, (Y ⟶ X) → Prop
  | zero {Y X : Scheme.{u}} (f : Y ⟶ X) [IsIso f] : IsBlowupTower 0 f
  | succ {k : ℕ} {Y X : Scheme.{u}} (C : X.IdealSheafData) (g : Y ⟶ C.blowup)
      [IsModification C.blowupToBase] (hg : IsBlowupTower k g) :
      IsBlowupTower (k + 1) (g ≫ C.blowupToBase)

/-- A morphism `f : Y ⟶ X` is a `0`-step blowup tower if and only if `f` is an isomorphism. -/
@[simp, grind =] theorem isBlowupTower_zero_iff {Y X : Scheme.{u}} (f : Y ⟶ X) :
    IsBlowupTower 0 f ↔ IsIso f := ⟨fun h ↦ by cases h; infer_instance, fun _ ↦ .zero f⟩

/-- A morphism `f : Y ⟶ X` is a `(k + 1)`-step blowup tower if and only if it factors as a
`k`-step blowup tower `g : Y ⟶ C.blowup` followed by a modification blowup `C.blowupToBase`. -/
@[grind =] theorem isBlowupTower_succ_iff {k : ℕ} {Y X : Scheme.{u}} (f : Y ⟶ X) :
    IsBlowupTower (k + 1) f ↔
      ∃ (C : X.IdealSheafData) (g : Y ⟶ C.blowup),
        IsModification C.blowupToBase ∧ IsBlowupTower k g ∧ f = g ≫ C.blowupToBase := by
  refine ⟨fun h ↦ ?_, fun ⟨C, g, hmod, hg, hfg⟩ ↦ hfg ▸ @IsBlowupTower.succ _ _ _ C g hmod hg⟩
  cases h with | succ C g hg => exact ⟨C, g, inferInstance, hg, rfl⟩

/-- The identity morphism `𝟙 X` is a `0`-step blowup tower on any scheme `X`. -/
theorem IsBlowupTower.id (X : Scheme.{u}) : IsBlowupTower 0 (𝟙 X) := .zero (𝟙 X)

/-- Every morphism in `IsBlowupTower k f` is a proper birational modification. -/
theorem IsBlowupTower.isModification {k : ℕ} {Y X : Scheme.{u}} {f : Y ⟶ X}
    (hf : IsBlowupTower k f) : IsModification f := by
  induction hf with
  | zero _ => infer_instance
  | succ _ g _ ih => have : IsModification g := ih; infer_instance

/-- Precomposing a `k`-step blowup tower with a source isomorphism preserves `IsBlowupTower k`. -/
theorem IsBlowupTower.comp_iso_left {k : ℕ} {Z Y X : Scheme.{u}} (e : Z ⟶ Y) [IsIso e]
    {f : Y ⟶ X} (hf : IsBlowupTower k f) : IsBlowupTower k (e ≫ f) := by
  induction hf generalizing Z with
  | zero f => exact .zero (e ≫ f)
  | succ C g _ ih => rw [← Category.assoc]; exact .succ C (e ≫ g) (ih e)

private noncomputable def blowupComapInvIso {X Z : Scheme.{u}} (C : X.IdealSheafData)
    (e : X ⟶ Z) [IsIso e] : C.blowup ≅ (C.comap (inv e)).blowup := by
  let C' : Z.IdealSheafData := C.comap (inv e)
  have hC : C'.comap e = C := by
    dsimp [C']
    rw [← Scheme.IdealSheafData.comap_comp, IsIso.hom_inv_id, Scheme.IdealSheafData.comap_id]
  have hCart₁ : (C'.comap (C.blowupToBase ≫ e)).IsEffectiveCartier := by
    rw [Scheme.IdealSheafData.comap_comp, hC]; exact C.isEffectiveCartier_comap_blowupToBase
  have hCart₂ : (C.comap (C'.blowupToBase ≫ inv e)).IsEffectiveCartier := by
    rw [Scheme.IdealSheafData.comap_comp]; exact C'.isEffectiveCartier_comap_blowupToBase
  exact
    { hom := C'.blowupLift (C.blowupToBase ≫ e) hCart₁
      inv := C.blowupLift (C'.blowupToBase ≫ inv e) hCart₂
      hom_inv_id := C.blowup_hom_ext
        (by rw [Category.assoc, C.blowupLift_blowupToBase,
              reassoc_of% (C'.blowupLift_blowupToBase (C.blowupToBase ≫ e) hCart₁),
              IsIso.hom_inv_id, Category.comp_id, Category.id_comp])
        (by rw [Category.assoc, C.blowupLift_blowupToBase,
              reassoc_of% (C'.blowupLift_blowupToBase (C.blowupToBase ≫ e) hCart₁),
              IsIso.hom_inv_id, Category.comp_id]
            exact C.isEffectiveCartier_comap_blowupToBase)
      inv_hom_id := C'.blowup_hom_ext
        (by rw [Category.assoc, C'.blowupLift_blowupToBase,
              reassoc_of% (C.blowupLift_blowupToBase (C'.blowupToBase ≫ inv e) hCart₂),
              IsIso.inv_hom_id, Category.comp_id, Category.id_comp])
        (by rw [Category.assoc, C'.blowupLift_blowupToBase,
              reassoc_of% (C.blowupLift_blowupToBase (C'.blowupToBase ≫ inv e) hCart₂),
              IsIso.inv_hom_id, Category.comp_id]
            exact C'.isEffectiveCartier_comap_blowupToBase) }

private lemma blowupComapInvIso_hom_blowupToBase {X Z : Scheme.{u}} (C : X.IdealSheafData)
    (e : X ⟶ Z) [IsIso e] :
    (blowupComapInvIso C e).hom ≫ (C.comap (inv e)).blowupToBase = C.blowupToBase ≫ e :=
  Scheme.IdealSheafData.blowupLift_blowupToBase _ _ _

/-- Postcomposing a `k`-step blowup tower with a target isomorphism preserves `IsBlowupTower k`. -/
theorem IsBlowupTower.comp_iso_right {k : ℕ} {Y X Z : Scheme.{u}} {f : Y ⟶ X}
    (hf : IsBlowupTower k f) (e : X ⟶ Z) [IsIso e] : IsBlowupTower k (f ≫ e) := by
  induction hf generalizing Z with
  | zero f => exact .zero (f ≫ e)
  | succ C g _ ih =>
    let C' : Z.IdealSheafData := C.comap (inv e)
    have hcomm := blowupComapInvIso_hom_blowupToBase C e
    have : IsModification C'.blowupToBase := by
      have h1 : C'.blowupToBase = (blowupComapInvIso C e).inv ≫ C.blowupToBase ≫ e := by
        rw [← hcomm, Iso.inv_hom_id_assoc]
      rw [h1]; infer_instance
    rw [Category.assoc, ← hcomm, ← Category.assoc]
    exact .succ C' (g ≫ (blowupComapInvIso C e).hom) (ih (blowupComapInvIso C e).hom)

/-- Composing `k`-step and `m`-step blowup towers yields a `(k + m)`-step blowup tower. -/
theorem IsBlowupTower.comp {k m : ℕ} {Z Y X : Scheme.{u}} {g : Z ⟶ Y} {f : Y ⟶ X}
    (hg : IsBlowupTower k g) (hf : IsBlowupTower m f) :
    IsBlowupTower (k + m) (g ≫ f) := by
  induction hf generalizing Z k with
  | zero f => rw [Nat.add_zero]; exact hg.comp_iso_right f
  | succ C h _ ih => rw [← Category.assoc, ← Nat.add_assoc]; exact .succ C (g ≫ h) (ih hg)

/-- Any single modification blowup `C.blowupToBase` is a `1`-step blowup tower. -/
theorem isBlowupTower_one_blowupToBase {X : Scheme.{u}} (C : X.IdealSheafData)
    [IsModification C.blowupToBase] : IsBlowupTower 1 C.blowupToBase := by
  simpa only [Category.id_comp] using IsBlowupTower.succ C (𝟙 C.blowup) (.zero (𝟙 C.blowup))

private lemma isBlowupTower_one_originIdeal {R : Type u} [CommRing R] [IsDomain R] {π b : R}
    (hb : b ≠ 0) :
    IsBlowupTower 1 (Proj.toSpecZero (grade (originIdeal π b)) ≫
      Spec.map (gradeZeroEquiv (originIdeal π b)).toCommRingCatIso.hom) := by
  have := isModification_originIdeal_blowup (π := π) hb
  let C : (Spec (.of (NodeAlgebra R b))).IdealSheafData :=
    Scheme.IdealSheafData.ofIdealTop
      ((originIdeal π b).map (Scheme.ΓSpecIso (.of (NodeAlgebra R b))).inv.hom)
  have hinv : (projIdealSheafIso (originIdeal π b)).inv ≫
      (Proj.toSpecZero (grade (originIdeal π b)) ≫
        Spec.map (gradeZeroEquiv (originIdeal π b)).toCommRingCatIso.hom) = C.blowupToBase := by
    rw [← projIdealSheafIso_hom_blowupToBase, Iso.inv_hom_id_assoc]
  have : IsModification C.blowupToBase := by rw [← hinv]; infer_instance
  rw [← projIdealSheafIso_hom_blowupToBase]
  exact .succ C (projIdealSheafIso (originIdeal π b)).hom (.zero _)

/-- Over a domain `R` (`π ≠ 0`, `a ≠ 0`), `nodeOriginBlowupMulProj π a` has `IsBlowupTower 1`. -/
theorem isBlowupTower_one_nodeOriginBlowupMulProj {R : Type u} [CommRing R] [IsDomain R] {π a : R}
    (hπ : π ≠ 0) (ha : a ≠ 0) : IsBlowupTower 1 (nodeOriginBlowupMulProj π a) :=
  isBlowupTower_one_originIdeal (mul_ne_zero (pow_ne_zero 2 hπ) ha)

/-- Over a domain `R` with `π ≠ 0`, `nodeOriginBlowupProj π n` has `IsBlowupTower 1`. -/
theorem isBlowupTower_one_nodeOriginBlowupProj {R : Type u} [CommRing R] [IsDomain R] {π : R}
    (hπ : π ≠ 0) (n : ℕ) : IsBlowupTower 1 (nodeOriginBlowupProj π n) :=
  isBlowupTower_one_originIdeal (pow_ne_zero (n + 2) hπ)

private inductive IsBlowupTowerAway :
    ℕ → ∀ {Y X : Scheme.{u}}, X.Opens → (Y ⟶ X) → Prop
  | zero {Y X : Scheme.{u}} (U : X.Opens) (f : Y ⟶ X) [IsIso f] : IsBlowupTowerAway 0 U f
  | succ {k : ℕ} {Y X : Scheme.{u}} (U : X.Opens) (C : X.IdealSheafData) (g : Y ⟶ C.blowup)
      (hdisj : Disjoint (U : Set X) (C.support : Set X)) [IsModification C.blowupToBase]
      (hg : IsBlowupTowerAway k (C.blowupToBase ⁻¹ᵁ U) g) :
      IsBlowupTowerAway (k + 1) U (g ≫ C.blowupToBase)

private lemma IsBlowupTowerAway.toIsBlowupTower {k : ℕ} {Y X : Scheme.{u}} {U : X.Opens}
    {f : Y ⟶ X} (h : IsBlowupTowerAway k U f) : IsBlowupTower k f := by
  induction h with
  | zero _ f => exact .zero f
  | succ _ C g _ _ ih => exact .succ C g ih

private lemma IsBlowupTowerAway.isIso_morphismRestrict {k : ℕ} {Y X : Scheme.{u}} {U : X.Opens}
    {f : Y ⟶ X} (h : IsBlowupTowerAway k U f) : IsIso (f ∣_ U) := by
  induction h with
  | zero _ _ => infer_instance
  | succ U C _ hdisj _ ih =>
    rw [morphismRestrict_comp]
    exact IsIso.comp_isIso' ih (C.isIso_blowupToBase_restrict_of_disjoint_support hdisj)

private lemma IsBlowupTowerAway.comp_iso_right_of_le {k : ℕ} {Z X₀ : Scheme.{u}} {V₀ : X₀.Opens}
    {h : Z ⟶ X₀} (hh : IsBlowupTowerAway k V₀ h) {W₀ : Scheme.{u}} {U₀ : W₀.Opens}
    (e : X₀ ⟶ W₀) [IsIso e] (hle : e ⁻¹ᵁ U₀ ≤ V₀) : IsBlowupTowerAway k U₀ (h ≫ e) := by
  induction hh generalizing W₀ U₀ with
  | zero _ h => exact .zero U₀ (h ≫ e)
  | succ V₁ C₁ g₁ hdisj₁ _ ih =>
    let C₁' : W₀.IdealSheafData := C₁.comap (inv e)
    have hcomm := blowupComapInvIso_hom_blowupToBase C₁ e
    have : IsModification C₁'.blowupToBase := by
      have h1 : C₁'.blowupToBase = (blowupComapInvIso C₁ e).inv ≫ C₁.blowupToBase ≫ e := by
        rw [← hcomm, Iso.inv_hom_id_assoc]
      rw [h1]; infer_instance
    have hdisj₁' : Disjoint (U₀ : Set W₀) (C₁'.support : Set W₀) := by
      dsimp [C₁']; rw [Scheme.IdealSheafData.support_comap]
      refine Set.disjoint_left.mpr fun w hwU hwS ↦ Set.disjoint_left.mp hdisj₁ (hle ?_) hwS
      change e (inv e w) ∈ U₀; rw [← Scheme.Hom.comp_apply, IsIso.inv_hom_id]; exact hwU
    have hle₁ : (blowupComapInvIso C₁ e).hom ⁻¹ᵁ (C₁'.blowupToBase ⁻¹ᵁ U₀) ≤
        C₁.blowupToBase ⁻¹ᵁ V₁ := by
      rw [← Scheme.Hom.comp_preimage, hcomm, Scheme.Hom.comp_preimage]
      exact C₁.blowupToBase.preimage_mono hle
    rw [Category.assoc, ← hcomm, ← Category.assoc]
    exact .succ U₀ C₁' (g₁ ≫ (blowupComapInvIso C₁ e).hom) hdisj₁'
      (ih (blowupComapInvIso C₁ e).hom hle₁)

private lemma IsBlowupTowerAway.exists_extension {k : ℕ} {U B Y : Scheme.{u}}
    (j : U ⟶ B) [IsOpenImmersion j] [IsLocallyNoetherian B] [IrreducibleSpace B]
    (V : B.Opens) [Nonempty V] (hcov : j.opensRange ⊔ V = ⊤)
    {f : Y ⟶ U} (hf : IsBlowupTowerAway k (j ⁻¹ᵁ V) f) :
    ∃ (Y' : Scheme.{u}) (ι : Y ⟶ Y') (f' : Y' ⟶ B) (_ : IsOpenImmersion ι),
      IsPullback f ι j f' ∧ IsBlowupTowerAway k V f' ∧ ι.opensRange ⊔ f' ⁻¹ᵁ V = ⊤ := by
  induction k generalizing U B Y V with
  | zero =>
    cases hf with | zero _ f =>
      refine ⟨B, f ≫ j, 𝟙 B, inferInstance, IsPullback.of_horiz_isIso ⟨by simp⟩, .zero V (𝟙 B), ?_⟩
      rw [Scheme.Hom.opensRange_comp_of_isIso f j, Scheme.Hom.id_preimage, hcov]
  | succ k ih =>
    cases hf with | succ _ C g hdisj hg =>
      obtain ⟨J, b, hJC, hdisjJ, _, hpb₁, _⟩ := C.exists_blowup_extension j V hdisj
      have : IsOpenImmersion b := by
        cases hJC; rw [J.eq_blowupMap j hpb₁.w.symm]; infer_instance
      have hb_range : b.opensRange = J.blowupToBase ⁻¹ᵁ j.opensRange := by
        cases hJC; have hb := J.eq_blowupMap j hpb₁.w.symm; subst hb; exact J.opensRange_blowupMap j
      obtain ⟨v₀⟩ := ‹Nonempty V›
      have : IsModification J.blowupToBase := J.isModification_blowupToBase_of_isLocallyNoetherian
        (J.support.compl.isOpen.dense ⟨v₀.val, Set.disjoint_left.mp hdisjJ v₀.property⟩)
      have : IsLocallyNoetherian J.blowup := LocallyOfFiniteType.isLocallyNoetherian J.blowupToBase
      have : IrreducibleSpace J.blowup :=
        (IsModification.birational J.blowupToBase).irreducibleSpace
      let V' : J.blowup.Opens := J.blowupToBase ⁻¹ᵁ V
      have : IsIso (J.blowupToBase ∣_ V) :=
        J.isIso_blowupToBase_restrict_of_disjoint_support hdisjJ
      have : Nonempty V' := ⟨(inv (J.blowupToBase ∣_ V)) v₀⟩
      have hcov' : b.opensRange ⊔ V' = ⊤ := by
        rw [hb_range]; dsimp [V']; rw [← Scheme.Hom.preimage_sup, hcov, Scheme.Hom.preimage_top]
      have hbV' : b ⁻¹ᵁ V' = C.blowupToBase ⁻¹ᵁ (j ⁻¹ᵁ V) := by
        dsimp [V']; rw [← Scheme.Hom.comp_preimage, ← hpb₁.w, Scheme.Hom.comp_preimage]
      obtain ⟨Y', ι, g', _, hpb₂, hg'_tower, _⟩ := ih b V' hcov' (hbV' ▸ hg)
      refine ⟨Y', ι, g' ≫ J.blowupToBase, inferInstance, hpb₂.paste_horiz hpb₁,
        .succ V J g' hdisjJ hg'_tower, ?_⟩
      rwa [Scheme.Hom.comp_preimage]

section InductiveNodeResolution
variable {R : Type u} [CommRing R] [IsDomain R] [IsDiscreteValuationRing R] {π : R}
/-- For `n ≤ 1`, `𝟙 _` is a `0`-step strong resolution of `Spec (.of (NodeAlgebra R (π ^ n)))`. -/
theorem isStrongResolution_id_spec_nodeAlgebra_pow_of_le_one (hπ : Irreducible π) {n : ℕ}
    (hn : n ≤ 1) : IsStrongResolution (𝟙 (Spec (.of (NodeAlgebra R (π ^ n))))) :=
  have := (isRegular_spec_nodeAlgebra_pow_iff hπ n).mpr hn
  IsStrongResolution.of_isIso (𝟙 _)

private def HasBlowupTowerNodalAux (a : R) (k : ℕ) : Prop :=
  ∃ (Y : Scheme.{u}) (f : Y ⟶ Spec (.of (NodeAlgebra R a))), IsRegular Y ∧
    IsBlowupTowerAway k
      (⨆ i, PrimeSpectrum.basicOpen (coord a i) : (Spec (.of (NodeAlgebra R a))).Opens) f ∧
    AtWorstNodalOfRelativeDimensionOne (f ≫ Spec.map (CommRingCat.ofHom (algebraMap R _)))

private lemma hasBlowupTowerNodalAux_step (hπ : Irreducible π) {a : R} {k : ℕ} (ha_ne : a ≠ 0)
    (h : HasBlowupTowerNodalAux a k) : HasBlowupTowerNodalAux (π ^ 2 * a) (k + 1) := by
  obtain ⟨Y, f, hregY, hf, hnodal⟩ := h
  have hπ0 : π ∈ nonZeroDivisors R := mem_nonZeroDivisors_of_ne_zero hπ.ne_zero
  let b := π ^ 2 * a; let B := Proj (grade (originIdeal π b))
  let j := blowupBaseChartι a hπ0
  let V : B.Opens := ⨆ i, (blowupCoordChartι a i hπ0).opensRange
  have hcov : j.opensRange ⊔ V = ⊤ :=
    opensRange_blowupBaseChartι_sup_iSup_opensRange_blowupCoordChartι a hπ0
  have hjV : j ⁻¹ᵁ V =
      (⨆ i, PrimeSpectrum.basicOpen (coord a i) : (Spec (.of (NodeAlgebra R a))).Opens) := by
    simp only [V, j, Scheme.Hom.preimage_iSup,
      blowupBaseChartι_preimage_opensRange_blowupCoordChartι]
  have : IsModification (nodeOriginBlowupMulProj π a) :=
    isModification_nodeOriginBlowupMulProj hπ.ne_zero ha_ne
  have : IsNoetherianRing (NodeAlgebra R b) := Algebra.FiniteType.isNoetherianRing R _
  have : LocallyOfFiniteType (nodeOriginBlowupMulProj π a) :=
    (inferInstance : IsProper (nodeOriginBlowupMulProj π a)).toLocallyOfFiniteType
  have : IsLocallyNoetherian B :=
    LocallyOfFiniteType.isLocallyNoetherian (nodeOriginBlowupMulProj π a)
  have : IsIntegral (Spec (.of (NodeAlgebra R b))) :=
    isIntegral_spec_nodeAlgebra_of_ne_zero (mul_ne_zero (pow_ne_zero 2 hπ.ne_zero) ha_ne)
  have : IrreducibleSpace B :=
    (IsModification.birational (nodeOriginBlowupMulProj π a)).irreducibleSpace
  have : Nonempty V := by
    have : IsDomain (NodeAlgebra R π) := isDomain_of_ne_zero hπ.ne_zero
    let p₀ : Spec (.of (NodeAlgebra R π)) := (⊥ : PrimeSpectrum (NodeAlgebra R π))
    exact ⟨⟨blowupCoordChartι a 0 hπ0 p₀, Opens.mem_iSup.mpr ⟨0, p₀, rfl⟩⟩⟩
  obtain ⟨Y', ι, f', _, hpb, hf'_tower, hcovY'⟩ :=
    IsBlowupTowerAway.exists_extension j V hcov (hjV.symm ▸ hf)
  have : IsModification f' := hf'_tower.toIsBlowupTower.isModification
  have : LocallyOfFiniteType f' := (inferInstance : IsProper f').toLocallyOfFiniteType
  have : IsLocallyNoetherian Y' := LocallyOfFiniteType.isLocallyNoetherian f'
  have : IsIso (f' ∣_ V) := hf'_tower.isIso_morphismRestrict
  have : IsRegular (Spec (.of (NodeAlgebra R π))) := isRegular_spec_nodeAlgebra_uniformizer hπ
  have hregY' : IsRegular Y' := IsRegular.of_isIso_morphismRestrict ι f' V hcovY' fun x hx ↦ by
    obtain ⟨i, q, rfl⟩ := Opens.mem_iSup.mp hx
    exact (isRegularLocalRing_stalk_iff_of_isOpenImmersion _ q).mpr inferInstance
  let X_mul := Spec (.of (NodeAlgebra R b)); let I_mul := originIdeal π b
  let U_mul : X_mul.Opens := ⨆ i, PrimeSpectrum.basicOpen (coord b i)
  let C : X_mul.IdealSheafData :=
    Scheme.IdealSheafData.ofIdealTop (I_mul.map (Scheme.ΓSpecIso (.of (NodeAlgebra R b))).inv.hom)
  have hinv : (projIdealSheafIso I_mul).inv ≫ nodeOriginBlowupMulProj π a = C.blowupToBase := by
    rw [nodeOriginBlowupMulProj_def, ← projIdealSheafIso_hom_blowupToBase, Iso.inv_hom_id_assoc]
  have : IsModification C.blowupToBase := by rw [← hinv]; infer_instance
  have hdisjC : Disjoint (U_mul : Set X_mul) (C.support : Set X_mul) :=
    disjoint_support_ofIdealTop_of_disjoint_zeroLocus <| Set.disjoint_left.mpr fun p hp hz ↦ by
      obtain ⟨i, hi⟩ := Opens.mem_iSup.mp hp; exact hi (hz (coord_mem_originIdeal π b i))
  have hle_V : (nodeOriginBlowupMulProj π a) ⁻¹ᵁ U_mul ≤ V := fun x hx ↦ by
    obtain ⟨i, hi⟩ := Opens.mem_iSup.mp hx
    exact Opens.mem_iSup.mpr
      ⟨i, preimage_basicOpen_coord_le_opensRange_blowupCoordChartι a i hπ0 hi⟩
  have hf'_φ : IsBlowupTowerAway k (C.blowupToBase ⁻¹ᵁ U_mul)
      (f' ≫ (projIdealSheafIso I_mul).hom) :=
    hf'_tower.comp_iso_right_of_le (projIdealSheafIso I_mul).hom <| by
      rw [← Scheme.Hom.comp_preimage, projIdealSheafIso_hom_blowupToBase,
        ← nodeOriginBlowupMulProj_def]; exact hle_V
  have hcomp_mul : IsBlowupTowerAway (k + 1) U_mul (f' ≫ nodeOriginBlowupMulProj π a) := by
    rw [nodeOriginBlowupMulProj_def, ← projIdealSheafIso_hom_blowupToBase, ← Category.assoc]
    exact .succ U_mul C (f' ≫ (projIdealSheafIso I_mul).hom) hdisjC hf'_φ
  have hnodal_mul : AtWorstNodalOfRelativeDimensionOne
      ((f' ≫ nodeOriginBlowupMulProj π a) ≫
        Spec.map (CommRingCat.ofHom (algebraMap R (NodeAlgebra R b)))) := by
    rw [Category.assoc, nodeOriginBlowupMulProj_comp_spec_algebraMap]
    refine IsZariskiLocalAtSource.of_iSup_eq_top (fun t ↦ cond t ι.opensRange (f' ⁻¹ᵁ V))
      (by rwa [iSup_bool_eq]) fun t ↦ ?_
    cases t
    · dsimp only [Bool.cond_false]
      rw [← morphismRestrict_ι_assoc,
        MorphismProperty.cancel_left_of_respectsIso (P := @AtWorstNodalOfRelativeDimensionOne)]
      exact IsZariskiLocalAtSource.comp (atWorstNodalOfRelativeDimensionOne_blowup a hπ0) _
    · rw [← MorphismProperty.cancel_left_of_respectsIso
        (P := @AtWorstNodalOfRelativeDimensionOne) ι.isoOpensRange.hom]
      dsimp only [Bool.cond_true]
      rw [Scheme.Hom.isoOpensRange_hom_ι_assoc, ← hpb.w_assoc, blowupBaseChartι_blowupToSpec]
      exact hnodal
  exact ⟨Y', f' ≫ nodeOriginBlowupMulProj π a, hregY', hcomp_mul, hnodal_mul⟩

private lemma hasBlowupTowerNodalAux_pow (hπ : Irreducible π) :
    ∀ n : ℕ, HasBlowupTowerNodalAux (π ^ n) (n / 2)
  | 0 => have := (isRegular_spec_nodeAlgebra_pow_iff hπ 0).mpr (Nat.zero_le 1)
    ⟨_, 𝟙 _, inferInstance, .zero _ (𝟙 _), by
      rw [Category.id_comp]; exact atWorstNodalOfRelativeDimensionOne (π ^ 0)⟩
  | 1 => have := (isRegular_spec_nodeAlgebra_pow_iff hπ 1).mpr le_rfl
    ⟨_, 𝟙 _, inferInstance, .zero _ (𝟙 _), by
      rw [Category.id_comp]; exact atWorstNodalOfRelativeDimensionOne (π ^ 1)⟩
  | n + 2 => by
    rw [pow_add, mul_comm, Nat.add_div_right n two_pos]
    exact hasBlowupTowerNodalAux_step hπ (pow_ne_zero n hπ.ne_zero)
      (hasBlowupTowerNodalAux_pow hπ n)

/-- Every `Spec (.of (NodeAlgebra R (π ^ n)))` admits an `⌊n / 2⌋`-step blowup strong resolution
that remains at worst nodal of relative dimension one over `Spec (.of R)`. -/
theorem exists_nodal_strongResolution_nodeAlgebra_pow (hπ : Irreducible π) (n : ℕ) :
    ∃ (Y : Scheme.{u}) (f : Y ⟶ Spec (.of (NodeAlgebra R (π ^ n)))),
      IsStrongResolution f ∧ IsBlowupTower (n / 2) f ∧
        AtWorstNodalOfRelativeDimensionOne (f ≫ Spec.map (CommRingCat.ofHom (algebraMap R _))) := by
  obtain ⟨Y, f, hregY, hf, hnodal⟩ := hasBlowupTowerNodalAux_pow hπ n
  refine ⟨Y, f, ?_, hf.toIsBlowupTower, hnodal⟩
  by_cases hn : n ≤ 1
  · have := (isRegular_spec_nodeAlgebra_pow_iff hπ n).mpr hn
    have hdiv : n / 2 = 0 := Nat.div_eq_of_lt (by omega)
    have : IsIso f := (isBlowupTower_zero_iff f).mp (hdiv ▸ hf.toIsBlowupTower)
    exact IsStrongResolution.of_isIso f
  · exact
      { toIsDesingularization :=
          { toIsModification := hf.toIsBlowupTower.isModification, isRegular_source := hregY }
        isIso_morphismRestrict_of_subset_regularLocus := fun W hW ↦
          IsZariskiLocalAtTarget.restrict_of_le (MorphismProperty.isomorphisms Scheme)
            hf.isIso_morphismRestrict
            (hW.trans_eq (regularLocus_spec_nodeAlgebra_pow hπ (by omega))) }

/-- **Iterated Origin-Blowup Strong Resolution of $A_{n-1}$ Double Points**: every
`Spec (.of (NodeAlgebra R (π ^ n)))` admits an `⌊n / 2⌋`-step blowup strong resolution. -/
theorem exists_blowupTower_strongResolution_nodeAlgebra_pow (hπ : Irreducible π) (n : ℕ) :
    ∃ (Y : Scheme.{u}) (f : Y ⟶ Spec (.of (NodeAlgebra R (π ^ n)))),
      IsStrongResolution f ∧ IsBlowupTower (n / 2) f :=
  let ⟨Y, f, hf, htower, _⟩ := exists_nodal_strongResolution_nodeAlgebra_pow hπ n
  ⟨Y, f, hf, htower⟩

/-- Every `Spec (.of (NodeAlgebra R (π ^ n)))` admits a strong resolution of singularities. -/
theorem admitsStrongResolution_spec_nodeAlgebra_pow (hπ : Irreducible π) (n : ℕ) :
    AdmitsStrongResolution (Spec (.of (NodeAlgebra R (π ^ n)))) :=
  let ⟨Y, f, hf, _⟩ := exists_blowupTower_strongResolution_nodeAlgebra_pow hπ n
  ⟨Y, f, hf⟩
end InductiveNodeResolution
end BlowupTower

/-! ### 5. Concrete DVR Witnesses over $\mathbb{Q}[T]_{(T)}$ -/
section Witnesses
/-- `ratPolyLocX = ℚ[X]_{(X)}` is a discrete valuation ring. -/
scoped instance instIsDiscreteValuationRingRatPolyLocX : IsDiscreteValuationRing ratPolyLocX := by
  rw [TauCeti.IsRegularLocalRing.isDiscreteValuationRing_iff_ringKrullDim_eq_one,
    ← IsRegularLocalRing.spanFinrank_maximalIdeal, spanFinrank_maximalIdeal_ratPolyLocX]; rfl

/-- The canonical uniformizer `T := algebraMap ℚ[X] ratPolyLocX Polynomial.X` of `ratPolyLocX`. -/
noncomputable def ratPolyUniformizer : ratPolyLocX := algebraMap ℚ[X] ratPolyLocX Polynomial.X

/-- Definitional unfolding of `ratPolyUniformizer` as `algebraMap ℚ[X] ratPolyLocX Polynomial.X`. -/
theorem ratPolyUniformizer_def :
    ratPolyUniformizer = algebraMap ℚ[X] ratPolyLocX Polynomial.X := rfl

/-- `ratPolyUniformizer` is an irreducible element (uniformizer) of `ratPolyLocX`. -/
theorem irreducible_ratPolyUniformizer : Irreducible ratPolyUniformizer := by
  rw [IsDiscreteValuationRing.irreducible_iff_uniformizer]
  refine Localization.AtPrime.map_eq_maximalIdeal.symm.trans ?_
  exact (congrArg (Ideal.map (algebraMap ℚ[X] ratPolyLocX)) ratPolyOriginPrime_def).trans <| by
    rw [Ideal.map_span, Set.image_singleton, ratPolyUniformizer_def]

/-- Over `ℚ[T]_{(T)}`, a single origin blowup strongly resolves `x y = T ^ 2`. -/
theorem isStrongResolution_nodeOriginBlowupProj_ratPolyUniformizer_zero :
    IsStrongResolution (nodeOriginBlowupProj ratPolyUniformizer 0) :=
  isStrongResolution_nodeOriginBlowupProj_zero irreducible_ratPolyUniformizer

/-- Over `ℚ[T]_{(T)}`, a single origin blowup strongly resolves `x y = T ^ 3`. -/
theorem isStrongResolution_nodeOriginBlowupProj_ratPolyUniformizer_one :
    IsStrongResolution (nodeOriginBlowupProj ratPolyUniformizer 1) :=
  isStrongResolution_nodeOriginBlowupProj_one irreducible_ratPolyUniformizer

/-- Over `ℚ[T]_{(T)}`, the thickness-`4` nodal scheme `x y = T ^ 4` is not regular. -/
theorem not_isRegular_spec_nodeAlgebra_ratPolyUniformizer_four :
    ¬ IsRegular (Spec (.of (NodeAlgebra ratPolyLocX (ratPolyUniformizer ^ 4)))) := by
  rw [isRegular_spec_nodeAlgebra_pow_iff irreducible_ratPolyUniformizer 4]; omega

/-- Over `ℚ[T]_{(T)}`, the single origin blowup of `x y = T ^ 4` is not a regular scheme. -/
theorem not_isRegular_proj_originIdeal_ratPolyUniformizer_four :
    ¬ IsRegular (Proj (grade (originIdeal ratPolyUniformizer (ratPolyUniformizer ^ 4)))) := by
  change ¬ IsRegular (Proj (grade (originIdeal ratPolyUniformizer (ratPolyUniformizer ^ (2 + 2)))))
  rw [isRegular_proj_originIdeal_iff irreducible_ratPolyUniformizer 2]; omega

/-- Over `ℚ[T]_{(T)}`, a single origin blowup does not resolve `x y = T ^ 4`. -/
theorem not_isStrongResolution_nodeOriginBlowupProj_ratPolyUniformizer_two :
    ¬ IsStrongResolution (nodeOriginBlowupProj ratPolyUniformizer 2) := by
  rw [isStrongResolution_nodeOriginBlowupProj_iff irreducible_ratPolyUniformizer 2]; omega

/-- On the blowup of `x y = T ^ 2 * T ^ 2`, the stalk at `blowupBaseChartOrigin` is non-regular. -/
theorem not_isRegularLocalRing_stalk_blowupBaseChartOrigin_ratPolyUniformizer_four :
    ¬ IsRegularLocalRing ((Proj (grade (originIdeal ratPolyUniformizer
        (ratPolyUniformizer ^ 2 * ratPolyUniformizer ^ 2)))).presheaf.stalk
      (blowupBaseChartOrigin
        (mem_nonZeroDivisors_of_ne_zero irreducible_ratPolyUniformizer.ne_zero)
        (Ideal.pow_mem_of_mem _ irreducible_ratPolyUniformizer.not_isUnit 2 two_pos))) := by
  rw [isRegularLocalRing_stalk_blowupBaseChartOrigin_iff irreducible_ratPolyUniformizer]
  omega

private lemma nontrivial_spec_nodeAlgebra_ratPolyUniformizer_pow {n : ℕ} (hn : 1 ≤ n) :
    Nontrivial (Spec (.of (NodeAlgebra ratPolyLocX (ratPolyUniformizer ^ n)))) := by
  have : IsDomain (NodeAlgebra ratPolyLocX (ratPolyUniformizer ^ n)) :=
    isDomain_pow irreducible_ratPolyUniformizer.ne_zero n
  let p₀ : Spec (.of (NodeAlgebra ratPolyLocX (ratPolyUniformizer ^ n))) :=
    (⊥ : PrimeSpectrum (NodeAlgebra ratPolyLocX (ratPolyUniformizer ^ n)))
  let p₁ := nodeOriginPoint irreducible_ratPolyUniformizer hn
  refine ⟨⟨p₀, p₁, fun h ↦ ?_⟩⟩
  have hId : (⊥ : Ideal _) = originIdeal ratPolyUniformizer (ratPolyUniformizer ^ n) :=
    congrArg PrimeSpectrum.asIdeal h
  have hc0 : coord (ratPolyUniformizer ^ n) 0 ≠ 0 :=
    mem_nonZeroDivisors_iff_ne_zero.mp (coord_mem_nonZeroDivisors
      (mem_nonZeroDivisors_of_ne_zero (pow_ne_zero n irreducible_ratPolyUniformizer.ne_zero)) 0)
  exact hc0 (Ideal.mem_bot.mp (hId.symm ▸ coord_mem_originIdeal _ _ 0))

/-- `Spec (.of (NodeAlgebra ratPolyLocX (ratPolyUniformizer ^ 4)))` is nontrivial. -/
scoped instance instNontrivialSpecNodeAlgebraRatPolyUniformizerFour :
    Nontrivial (Spec (.of (NodeAlgebra ratPolyLocX (ratPolyUniformizer ^ 4)))) :=
  nontrivial_spec_nodeAlgebra_ratPolyUniformizer_pow (by omega)

/-- `x y = T ^ 4` over `ℚ[T]_{(T)}` is nontrivial, non-regular, unresolved in `1` step, and resolved
in `2` blowup steps. -/
theorem exists_two_step_blowupTower_strongResolution_ratPolyUniformizer_four :
    Nontrivial (Spec (.of (NodeAlgebra ratPolyLocX (ratPolyUniformizer ^ 4)))) ∧
      ¬ IsRegular (Spec (.of (NodeAlgebra ratPolyLocX (ratPolyUniformizer ^ 4)))) ∧
      ¬ IsStrongResolution (nodeOriginBlowupProj ratPolyUniformizer 2) ∧
      ∃ (Y : Scheme.{0}) (f : Y ⟶ Spec (.of (NodeAlgebra ratPolyLocX (ratPolyUniformizer ^ 4)))),
        IsStrongResolution f ∧ IsBlowupTower 2 f :=
  ⟨inferInstance, not_isRegular_spec_nodeAlgebra_ratPolyUniformizer_four,
    not_isStrongResolution_nodeOriginBlowupProj_ratPolyUniformizer_two,
    exists_blowupTower_strongResolution_nodeAlgebra_pow irreducible_ratPolyUniformizer 4⟩

/-- Positive nontrivial witness: a `1`-step blowup tower that is not a `0`-step blowup tower. -/
theorem exists_nontrivial_isBlowupTower_one_not_zero :
    ∃ (Y X : Scheme.{0}) (f : Y ⟶ X),
      Nontrivial Y ∧ Nontrivial X ∧ IsBlowupTower 1 f ∧ ¬ IsBlowupTower 0 f := by
  let f := nodeOriginBlowupProj ratPolyUniformizer 0
  have : IsStrongResolution f := isStrongResolution_nodeOriginBlowupProj_ratPolyUniformizer_zero
  let X := Spec (.of (NodeAlgebra ratPolyLocX (ratPolyUniformizer ^ 2)))
  obtain ⟨p₀, p₁, hne_p⟩ := nontrivial_spec_nodeAlgebra_ratPolyUniformizer_pow (n := 2) (by omega)
  obtain ⟨y₀, hy₀⟩ := (inferInstance : Surjective f).surj p₀
  obtain ⟨y₁, hy₁⟩ := (inferInstance : Surjective f).surj p₁
  refine ⟨_, X, f, ⟨⟨y₀, y₁, fun h ↦ hne_p (hy₀.symm.trans ((congrArg f h).trans hy₁))⟩⟩,
    ⟨⟨p₀, p₁, hne_p⟩⟩,
    isBlowupTower_one_nodeOriginBlowupProj irreducible_ratPolyUniformizer.ne_zero 0, ?_⟩
  rw [isBlowupTower_zero_iff]; intro hiso
  have : IsRegular X := IsStrongResolution.isRegular_of_isIso f
  exact ((isRegular_spec_nodeAlgebra_pow_iff irreducible_ratPolyUniformizer 2).mp this).not_gt
    (by omega)

/-- Negative nontrivial witness: `affineLinePuncturedRatι` is not a `k`-step blowup tower. -/
theorem exists_nontrivial_not_isBlowupTower :
    ∃ (Y X : Scheme.{0}) (f : Y ⟶ X),
      Nontrivial Y ∧ Nontrivial X ∧ ∀ k : ℕ, ¬ IsBlowupTower k f := by
  let q₁ : Spec (.of ℚ[X]) :=
    ⟨Ideal.span {Polynomial.X - 1}, (Ideal.span_singleton_prime
      (Polynomial.X_sub_C_ne_zero 1)).mpr (Polynomial.prime_X_sub_C 1)⟩
  let q₂ : Spec (.of ℚ[X]) := (⊥ : PrimeSpectrum ℚ[X])
  have hq₁ : q₁ ∈ affineLineBasicOpenXRat := fun hmem ↦ by
    obtain ⟨g, hg⟩ := Ideal.mem_span_singleton.mp hmem
    have hev := congrArg (Polynomial.eval 1) hg; simp at hev
  have hq₂ : q₂ ∈ affineLineBasicOpenXRat := fun hmem ↦
    Polynomial.X_ne_zero (Ideal.mem_bot.mp hmem)
  have hne : (⟨q₁, hq₁⟩ : affineLineBasicOpenXRat) ≠ ⟨q₂, hq₂⟩ := fun h ↦ by
    have hId : Ideal.span {Polynomial.X - (1 : ℚ[X])} = ⊥ :=
      congrArg (fun z : affineLineBasicOpenXRat ↦ z.val.asIdeal) h
    exact Polynomial.X_sub_C_ne_zero (1 : ℚ)
      (Ideal.mem_bot.mp (hId ▸ Ideal.mem_span_singleton_self _))
  refine ⟨_, _, affineLinePuncturedRatι, ⟨⟨⟨q₁, hq₁⟩, ⟨q₂, hq₂⟩, hne⟩⟩,
    ⟨⟨q₁, q₂, fun h ↦ hne (Subtype.ext h)⟩⟩, fun k hk ↦ ?_⟩
  exact not_isDesingularization_affineLinePuncturedRatι
    { toIsModification := hk.isModification, isRegular_source := isRegular_affineLineBasicOpenXRat }
end Witnesses
end AlgebraicGeometry
