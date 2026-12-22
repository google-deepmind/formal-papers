module

public import PaperLib.AlgebraicGeometry.Analytification.ProjectiveSpace
public import TauCeti.AlgebraicGeometry.LineBundle.Functoriality
public import TauCeti.AlgebraicGeometry.ProjectiveSpectrum.BaseChange
public import TauCeti.AlgebraicGeometry.ProjectiveSpectrum.ClosedImmersion
public import TauCeti.AlgebraicGeometry.ProjectiveSpectrum.Polynomial.Quotient
public import TauCeti.AlgebraicGeometry.ProjectiveSpectrum.TwistingSheaf.LocalTriviality
public import TauCeti.RingTheory.MvPolynomial.Homogenization

import Mathlib.AlgebraicGeometry.IdealSheaf.Basic
import Mathlib.RingTheory.MvPolynomial.Basic
import TauCeti.AlgebraicGeometry.ProjectiveSpectrum.TwistingSheaf.Pullback

/-!
# Projective Closed Subschemes and Base Change

This module provides the projective-scheme infrastructure needed to spread smooth projective
varieties from a characteristic-zero field to finitely generated subrings and specialize them to
finite-ring base changes:

1. **Projective closed immersions and standard charts**: `projClosedImmersion I` embeds
   `Proj I.quotientGrading` into `projectiveSpace R M`, `projectiveSpaceChartRingEquiv` identifies
   the coordinate ring of `D₊(Z_k)` with `MvPolynomial (Fin M) R`, `comap_ker_projClosedImmersion`
   computes its chart ideal as `I.toIdeal.map (TauCeti.dehomogenize k)`, and
   `closedImmersion_projectiveSpace_iso_proj` realizes every closed subscheme of `ℙ^M_R` as
   `Proj I.quotientGrading`.
2. **Base change of projective spectra and projective spaces**: `mapHomogeneousIdeal`,
   `projBaseChangeMap`, `isPullback_projBaseChangeMap`, `projectiveSpaceBaseChangeMap`,
   `isPullback_projectiveSpaceBaseChangeMap`, and
   `pullback_projectiveSpaceBaseChangeMap_twistingOne`.
-/

public section

noncomputable section

open CategoryTheory CategoryTheory.Limits Opposite TopologicalSpace HomogeneousLocalization
open TauCeti.AlgebraicGeometry
open scoped TensorProduct

attribute [local instance] MvPolynomial.gradedAlgebra

universe u

namespace AlgebraicGeometry

local notation3 "botHom" R:arg M:arg =>
  (⊥ : HomogeneousIdeal (MvPolynomial.homogeneousSubmodule (Fin (M + 1)) R))

private lemma proj_map_appLE_awayToSection_mk {A B σA σB : Type u} [CommRing A] [CommRing B]
    [SetLike σA A] [AddSubgroupClass σA A]
    [SetLike σB B] [AddSubgroupClass σB B]
    {𝒜 : ℕ → σA} [GradedRing 𝒜] {ℬ : ℕ → σB} [GradedRing ℬ]
    (φ : 𝒜 →+*ᵍ ℬ) (hφ : HomogeneousIdeal.irrelevant ℬ ≤ (HomogeneousIdeal.irrelevant 𝒜).map φ)
    {d : ℕ} {x : A} (hx : x ∈ 𝒜 d) {y : B} (hxy : φ x = y) (hy : y ∈ ℬ d)
    (he : Proj.basicOpen ℬ y ≤ Proj.map φ hφ ⁻¹ᵁ Proj.basicOpen 𝒜 x)
    {m : ℕ} {a : A} (ha : a ∈ 𝒜 (m • d)) {b : B} (hab : φ a = b) (hb : b ∈ ℬ (m • d)) :
    (Proj.map φ hφ).appLE (Proj.basicOpen 𝒜 x) (Proj.basicOpen ℬ y) he
        (Proj.awayToSection 𝒜 x (Away.mk 𝒜 hx m a ha)) =
      Proj.awayToSection ℬ y (Away.mk ℬ hy m b hb) := by
  subst hxy; subst hab
  have h := ConcreteCategory.congr_hom (Proj.awayToSection_comp_appLE φ hφ hx) (Away.mk 𝒜 hx m a ha)
  simp only [CommRingCat.hom_comp, RingHom.coe_comp, Function.comp_apply,
    CommRingCat.hom_ofHom, Away.map_mk] at h
  exact h

private lemma proj_toSpecCoeff_appLE_basicOpen {R A : Type u} [CommRing R] [CommRing A]
    [Algebra R A] (𝒜 : ℕ → Submodule R A) [GradedAlgebra 𝒜]
    {d : ℕ} (hd : 0 < d) {x : A} (hx : x ∈ 𝒜 d) :
    (Proj.toSpecCoeff 𝒜).appLE ⊤ (Proj.basicOpen 𝒜 x) le_top =
      (Scheme.ΓSpecIso (.of R)).hom ≫
        CommRingCat.ofHom (algebraMap R (Away 𝒜 x)) ≫
        Proj.awayToSection 𝒜 x := by
  rw [Proj.toSpecCoeff_def]
  refine (Scheme.Hom.appLE_comp_appLE (Proj.toSpecZero 𝒜) _ ⊤ ⊤ _ le_top le_top).symm.trans ?_
  rw [Proj.toSpecZero_appLE_basicOpen 𝒜 hx hd]
  refine Eq.trans (b := Scheme.Hom.appTop _ ≫ _) (Scheme.Hom.appLE_eq_app _ =≫ _) ?_
  rw [Scheme.ΓSpecIso_naturality_assoc, HomogeneousLocalization.algebraMap_eq_comp]
  simp only [CommRingCat.ofHom_comp, Category.assoc]

private lemma proj_baseRingToStructurePresheaf_basicOpen {R A : Type u} [CommRing R] [CommRing A]
    [Algebra R A] (𝒜 : ℕ → Submodule R A) [GradedAlgebra 𝒜]
    [(Proj 𝒜).Over (Spec (.of R))] (hover : (Proj 𝒜 ↘ Spec (.of R)) = Proj.toSpecCoeff 𝒜)
    {d : ℕ} (hd : 0 < d) {x : A} (hx : x ∈ 𝒜 d) :
    ((Proj 𝒜).baseRingToStructurePresheaf R).app (op (Proj.basicOpen 𝒜 x)) =
      CommRingCat.ofHom (algebraMap R (Away 𝒜 x)) ≫ Proj.awayToSection 𝒜 x := by
  have h1 : (Proj 𝒜 ↘ Spec (.of R)).appLE ⊤ (Proj.basicOpen 𝒜 x) le_top =
      (Proj.toSpecCoeff 𝒜).appLE ⊤ (Proj.basicOpen 𝒜 x) le_top := by
    have hEq : ∀ {f g : Proj 𝒜 ⟶ Spec (.of R)} (_ : f = g),
        f.appLE ⊤ (Proj.basicOpen 𝒜 x) le_top = g.appLE ⊤ (Proj.basicOpen 𝒜 x) le_top := by
      rintro f _ rfl; rfl
    exact hEq hover
  rw [Scheme.baseRingToStructurePresheaf_app_eq_appLE, h1,
    proj_toSpecCoeff_appLE_basicOpen 𝒜 hd hx, Iso.inv_hom_id_assoc]

private lemma map_dehomogenize {R S : Type u} [CommRing R] [CommRing S] [Algebra R S] {M : ℕ}
    (k : Fin (M + 1)) (t : MvPolynomial (Fin (M + 1)) R) :
    MvPolynomial.map (algebraMap R S) (TauCeti.dehomogenize k t) =
      TauCeti.dehomogenize k (MvPolynomial.map (algebraMap R S) t) := by
  induction t using MvPolynomial.induction_on with
  | C c =>
    rw [MvPolynomial.map_C, ← MvPolynomial.algebraMap_eq, AlgHom.commutes,
      MvPolynomial.algebraMap_eq, MvPolynomial.map_C]
    exact (AlgHom.commutes (TauCeti.dehomogenize k) (algebraMap R S c)).symm
  | add p1 p2 hp1 hp2 => rw [map_add, map_add, map_add, map_add, hp1, hp2]
  | mul_X p1 j hp1 =>
    rw [map_mul, map_mul, map_mul, map_mul, hp1, MvPolynomial.map_X, TauCeti.dehomogenize_X,
      TauCeti.dehomogenize_X]
    congr 1
    by_cases hjk : j = k
    · subst hjk
      simp [Fin.insertNth_apply_same]
    · obtain ⟨i, rfl⟩ := Fin.exists_succAbove_eq hjk
      simp [Fin.insertNth_apply_succAbove]

private lemma proj_awayToSection_overlap {A : Type u} [CommRing A]
    {σ : Type*} [SetLike σ A] [AddSubgroupClass σ A] {𝒜 : ℕ → σ} [GradedRing 𝒜]
    {xℓ xk q : A} {d : ℕ} (hxℓ : xℓ ∈ 𝒜 1) (hxk : xk ∈ 𝒜 1)
    (hxk1 : xk ∈ 𝒜 (1 • 1)) (hqd : q ∈ 𝒜 (d • 1))
    {W : (Proj 𝒜).Opens} (hWℓ : W ≤ Proj.basicOpen 𝒜 xℓ) (hWk : W ≤ Proj.basicOpen 𝒜 xk) :
    (Proj 𝒜).presheaf.map (homOfLE hWℓ).op
        (Proj.awayToSection 𝒜 xℓ (Away.mk 𝒜 hxℓ d q hqd)) =
      ((Proj 𝒜).presheaf.map (homOfLE hWℓ).op
        (Proj.awayToSection 𝒜 xℓ (Away.mk 𝒜 hxℓ 1 xk hxk1))) ^ d *
      (Proj 𝒜).presheaf.map (homOfLE hWk).op
        (Proj.awayToSection 𝒜 xk (Away.mk 𝒜 hxk d q hqd)) := by
  refine Subtype.ext (funext fun x ↦ ?_)
  apply HomogeneousLocalization.val_injective
  let xℓ' : Proj.basicOpen 𝒜 xℓ := ⟨x.val, hWℓ x.property⟩
  let xk' : Proj.basicOpen 𝒜 xk := ⟨x.val, hWk x.property⟩
  have h1 := Proj.val_awayToSection_mk_apply hxℓ d q hqd xℓ'
  have h2 := Proj.val_awayToSection_mk_apply hxℓ 1 xk hxk1 xℓ'
  have h3 := Proj.val_awayToSection_mk_apply hxk d q hqd xk'
  change ((Proj.awayToSection 𝒜 xℓ (Away.mk 𝒜 hxℓ d q hqd)).val xℓ').val =
    (((Proj.awayToSection 𝒜 xℓ (Away.mk 𝒜 hxℓ 1 xk hxk1)).val xℓ') ^ d *
      ((Proj.awayToSection 𝒜 xk (Away.mk 𝒜 hxk d q hqd)).val xk')).val
  rw [HomogeneousLocalization.val_mul, HomogeneousLocalization.val_pow, h1, h2, h3,
    Localization.mk_pow, Localization.mk_mul, Localization.mk_eq_mk_iff, Localization.r_iff_exists]
  refine ⟨1, ?_⟩
  simp only [OneMemClass.coe_one, one_mul, Submonoid.coe_mul, SubmonoidClass.coe_pow, pow_one]
  ring

/-! ### Section 1: Closed immersions into projective space and standard charts -/

section ProjClosedImmersion

variable {R : Type u} [CommRing R] {M : ℕ}

/-- The canonical surjective graded ring homomorphism from the polynomial quotient by `⊥` to the
quotient by a homogeneous ideal `I`. -/
def quotientMapBot (I : HomogeneousIdeal (MvPolynomial.homogeneousSubmodule (Fin (M + 1)) R)) :
    (botHom R M).quotientGrading →+*ᵍ I.quotientGrading where
  toRingHom := Ideal.quotientMap I.toIdeal (RingHom.id _) (by simp)
  map_mem {d x} hx := by
    obtain ⟨p, hp, rfl⟩ := (TauCeti.GradedAlgebra.mem_quotientPiece_iff _ _).mp hx
    simpa [Ideal.quotientMap_mk] using
      TauCeti.GradedAlgebra.mk_mem_quotientPiece (MvPolynomial.homogeneousSubmodule (Fin (M + 1)) R)
        I.toIdeal hp

theorem quotientMapBot_mk (I : HomogeneousIdeal (MvPolynomial.homogeneousSubmodule (Fin (M + 1)) R))
    (p : MvPolynomial (Fin (M + 1)) R) :
    quotientMapBot I (Ideal.Quotient.mk (botHom R M).toIdeal p) =
      Ideal.Quotient.mk I.toIdeal p := by
  rfl

theorem quotientMapBot_surjective
    (I : HomogeneousIdeal (MvPolynomial.homogeneousSubmodule (Fin (M + 1)) R)) :
    Function.Surjective (quotientMapBot I) := by
  intro y
  obtain ⟨p, rfl⟩ := Ideal.Quotient.mk_surjective y
  exact ⟨Ideal.Quotient.mk (botHom R M).toIdeal p, quotientMapBot_mk I p⟩

/-- The canonical closed immersion `Proj (R[X₀, …, X_M] ⧸ I) ↪ projectiveSpace R M`. -/
def projClosedImmersion
    (I : HomogeneousIdeal (MvPolynomial.homogeneousSubmodule (Fin (M + 1)) R)) :
    Proj I.quotientGrading ⟶ projectiveSpace R M :=
  Proj.map (quotientMapBot I)
    (HomogeneousIdeal.irrelevant_le_map_of_surjective _ (quotientMapBot_surjective I))

instance instIsClosedImmersionProjClosedImmersion
    (I : HomogeneousIdeal (MvPolynomial.homogeneousSubmodule (Fin (M + 1)) R)) :
    IsClosedImmersion (projClosedImmersion I) :=
  Proj.isClosedImmersion_map (quotientMapBot I)
    (HomogeneousIdeal.irrelevant_le_map_of_surjective _ (quotientMapBot_surjective I))
    (quotientMapBot_surjective I)

instance instIsOverProjClosedImmersion
    (I : HomogeneousIdeal (MvPolynomial.homogeneousSubmodule (Fin (M + 1)) R)) :
    (projClosedImmersion I).IsOver (Spec (.of R)) where
  comp_over := by
    rw [over_projectiveSpace, HomogeneousIdeal.over_proj_quotientGrading]
    refine Proj.map_toSpecCoeff _ _ _ fun r ↦ Subtype.ext ?_
    change quotientMapBot I (Ideal.Quotient.mk (botHom R M).toIdeal (MvPolynomial.C r)) =
      Ideal.Quotient.mk I.toIdeal (MvPolynomial.C r)
    exact quotientMapBot_mk I (MvPolynomial.C r)

@[simp]
theorem projClosedImmersion_preimage_basicOpen
    (I : HomogeneousIdeal (MvPolynomial.homogeneousSubmodule (Fin (M + 1)) R))
    (k : Fin (M + 1)) :
    projClosedImmersion I ⁻¹ᵁ projectiveSpaceBasicOpen R M k =
      Proj.basicOpen I.quotientGrading (Ideal.Quotient.mk I.toIdeal (MvPolynomial.X k)) := by
  change Proj.map (quotientMapBot I) _ ⁻¹ᵁ
      Proj.basicOpen (botHom R M).quotientGrading
        (Ideal.Quotient.mk (botHom R M).toIdeal (MvPolynomial.X k)) = _
  rw [Proj.map_preimage_basicOpen, quotientMapBot_mk]

end ProjClosedImmersion

/-- The dehomogenization `R`-algebra equivalence identifying the homogeneous localization of
`R[Z₀, …, Z_M] ⧸ ⊥` away from `Z_k` with `R[Y₀, …, Y_{M-1}]`. -/
def projectiveSpaceAwayEquiv (R : Type u) [CommRing R] (M : ℕ) (k : Fin (M + 1)) :
    Away (botHom R M).quotientGrading
      (Ideal.Quotient.mk (botHom R M).toIdeal (MvPolynomial.X k)) ≃ₐ[R]
      MvPolynomial (Fin M) R :=
  ((botHom R M).awayEquivDehomogenize k).trans
    ((Ideal.quotientEquivAlgOfEq R
      (show (botHom R M).toIdeal.map
          (RingHomClass.toRingHom (TauCeti.dehomogenize (R := R) k)) = ⊥ from
        Ideal.map_bot)).trans
      (AlgEquiv.quotientBot R (MvPolynomial (Fin M) R)))

theorem projectiveSpaceAwayEquiv_mk (R : Type u) [CommRing R] (M : ℕ) (k : Fin (M + 1))
    {m : ℕ} {p : MvPolynomial (Fin (M + 1)) R}
    (hp : Ideal.Quotient.mk (botHom R M).toIdeal p ∈ (botHom R M).quotientGrading (m • 1)) :
    projectiveSpaceAwayEquiv R M k
        (Away.mk _ ((botHom R M).mk_X_mem_quotientGrading k) m _ hp) =
      TauCeti.dehomogenize k p := by
  simp only [projectiveSpaceAwayEquiv, AlgEquiv.trans_apply,
    HomogeneousIdeal.awayEquivDehomogenize_mk]
  exact AlgEquiv.quotientBot_mk (TauCeti.dehomogenize k p)

/-- The ring equivalence `MvPolynomial (Fin M) R ≃+* Γ(ℙ^M_R, D₊(Z_k))` matching
`projectiveSpaceChartIsoSpec R M k`. -/
def projectiveSpaceChartRingEquiv (R : Type u) [CommRing R] (M : ℕ) (k : Fin (M + 1)) :
    MvPolynomial (Fin M) R ≃+* Γ(projectiveSpace R M, projectiveSpaceBasicOpen R M k) :=
  (projectiveSpaceAwayEquiv R M k).symm.toRingEquiv.trans
    (Proj.basicOpenIsoAway (botHom R M).quotientGrading
      (Ideal.Quotient.mk (botHom R M).toIdeal (MvPolynomial.X k))
      ((botHom R M).mk_X_mem_quotientGrading k) Nat.one_pos).commRingCatIsoToRingEquiv

@[simp]
theorem projectiveSpaceChartRingEquiv_apply (R : Type u) [CommRing R] (M : ℕ) (k : Fin (M + 1))
    (p : MvPolynomial (Fin M) R) :
    projectiveSpaceChartRingEquiv R M k p =
      Proj.awayToSection (botHom R M).quotientGrading
        (Ideal.Quotient.mk (botHom R M).toIdeal (MvPolynomial.X k))
        ((projectiveSpaceAwayEquiv R M k).symm p) := by
  rfl

theorem projectiveSpaceChartRingEquiv_dehomogenize (R : Type u) [CommRing R] (M : ℕ)
    (k : Fin (M + 1)) {m : ℕ} {p : MvPolynomial (Fin (M + 1)) R}
    (hp : Ideal.Quotient.mk (botHom R M).toIdeal p ∈ (botHom R M).quotientGrading (m • 1)) :
    projectiveSpaceChartRingEquiv R M k (TauCeti.dehomogenize k p) =
      Proj.awayToSection (botHom R M).quotientGrading
        (Ideal.Quotient.mk (botHom R M).toIdeal (MvPolynomial.X k))
        (Away.mk (botHom R M).quotientGrading
          ((botHom R M).mk_X_mem_quotientGrading k) m _ hp) := by
  rw [projectiveSpaceChartRingEquiv_apply]
  congr 1
  apply (projectiveSpaceAwayEquiv R M k).injective
  rw [AlgEquiv.apply_symm_apply, projectiveSpaceAwayEquiv_mk]

private lemma away_mk_zero_eq_algebraMap {R A : Type u} [CommRing R] [CommRing A] [Algebra R A]
    (𝒜 : ℕ → Submodule R A) [GradedAlgebra 𝒜] {d : ℕ} {x : A} (hx : x ∈ 𝒜 d) (r : R)
    (hr : algebraMap R A r ∈ 𝒜 (0 • d)) :
    Away.mk 𝒜 hx 0 (algebraMap R A r) hr = algebraMap R (Away 𝒜 x) r := by
  apply HomogeneousLocalization.val_injective
  rw [HomogeneousLocalization.Away.val_mk, HomogeneousLocalization.val_algebraMap,
    IsScalarTower.algebraMap_apply R A (Localization.Away x)]
  have h1 : (⟨x ^ 0, ⟨0, rfl⟩⟩ : Submonoid.powers x) = 1 := Subtype.ext (pow_zero x)
  rw [h1, Localization.mk_one_eq_algebraMap]

theorem projectiveSpaceChartRingEquiv_C (R : Type u) [CommRing R] (M : ℕ) (k : Fin (M + 1))
    (r : R) :
    projectiveSpaceChartRingEquiv R M k (MvPolynomial.C r) =
      ((projectiveSpace R M).baseRingToStructurePresheaf R).app
        (op (projectiveSpaceBasicOpen R M k)) r := by
  have happ := ConcreteCategory.congr_hom
    (proj_baseRingToStructurePresheaf_basicOpen (botHom R M).quotientGrading
      (over_projectiveSpace R M) one_pos ((botHom R M).mk_X_mem_quotientGrading k)) r
  simp only [CommRingCat.hom_comp, RingHom.coe_comp, Function.comp_apply,
    CommRingCat.hom_ofHom] at happ
  have hC : Ideal.Quotient.mk (botHom R M).toIdeal (MvPolynomial.C r) ∈
      (botHom R M).quotientGrading (0 • 1) := by
    rw [zero_smul]
    exact TauCeti.GradedAlgebra.mk_mem_quotientPiece _ _ (MvPolynomial.isHomogeneous_C _ r)
  have hdehom : MvPolynomial.C r = TauCeti.dehomogenize k (MvPolynomial.C r) :=
    (AlgHom.commutes (TauCeti.dehomogenize k) r).symm
  have h1 : projectiveSpaceChartRingEquiv R M k (MvPolynomial.C r) =
      Proj.awayToSection (botHom R M).quotientGrading
        (Ideal.Quotient.mk (botHom R M).toIdeal (MvPolynomial.X k))
        (Away.mk (botHom R M).quotientGrading
          ((botHom R M).mk_X_mem_quotientGrading k) 0 _ hC) :=
    (congrArg (projectiveSpaceChartRingEquiv R M k) hdehom).trans
      (projectiveSpaceChartRingEquiv_dehomogenize R M k hC)
  have h2 : Away.mk (botHom R M).quotientGrading
      ((botHom R M).mk_X_mem_quotientGrading k) 0 _ hC =
      algebraMap R (Away (botHom R M).quotientGrading
        (Ideal.Quotient.mk (botHom R M).toIdeal (MvPolynomial.X k))) r :=
    away_mk_zero_eq_algebraMap (botHom R M).quotientGrading
      ((botHom R M).mk_X_mem_quotientGrading k) r hC
  exact h1.trans ((congrArg (Proj.awayToSection (botHom R M).quotientGrading _) h2).trans happ.symm)

private lemma chartAwayEquivMvPolynomial_eq_projectiveSpaceAwayEquiv (R : Type u) [CommRing R]
    (M : ℕ) (k : Fin (M + 1)) :
    chartAwayEquivMvPolynomial R M k = projectiveSpaceAwayEquiv R M k := by
  apply AlgEquiv.ext
  intro x
  obtain ⟨m, q, hq, rfl⟩ := Away.mk_surjective (botHom R M).quotientGrading
    ((botHom R M).mk_X_mem_quotientGrading k) x
  obtain ⟨p, _, rfl⟩ := (TauCeti.GradedAlgebra.mem_quotientPiece_iff _ _).mp hq
  rw [chartAwayEquivMvPolynomial_mk, projectiveSpaceAwayEquiv_mk]

private lemma proj_basicOpenIsoSpec_comp_specMap_appTop {R A : Type u} [CommRing R] [CommRing A]
    [Algebra R A] (𝒜 : ℕ → Submodule R A) [GradedAlgebra 𝒜]
    {x : A} (hx : x ∈ 𝒜 1) {B : Type u} [CommRing B] (e : Away 𝒜 x ≃+* B) :
    ((Proj.basicOpenIsoSpec 𝒜 x hx Nat.one_pos).hom ≫
      Spec.map (CommRingCat.ofHom e.symm.toRingHom)).appTop =
      (Scheme.ΓSpecIso (.of B)).hom ≫
        CommRingCat.ofHom e.symm.toRingHom ≫
        Proj.awayToSection 𝒜 x ≫
        (Proj.basicOpen 𝒜 x).topIso.inv := by
  rw [Scheme.Hom.comp_appTop]
  have hnat := Scheme.ΓSpecIso_naturality (CommRingCat.ofHom e.symm.toRingHom)
  rw [← Iso.eq_comp_inv] at hnat
  rw [hnat, Category.assoc, Category.assoc, Proj.basicOpenIsoSpec_hom]
  dsimp only [Scheme.Hom.appTop]
  rw [Proj.basicOpenToSpec_app_top, Iso.inv_hom_id_assoc]

theorem projectiveSpaceChartIsoSpec_hom_appTop (R : Type u) [CommRing R] (M : ℕ) (k : Fin (M + 1)) :
    (projectiveSpaceChartIsoSpec R M k).hom.app ⊤ =
      (Scheme.ΓSpecIso (.of (MvPolynomial (Fin M) R))).hom ≫
        CommRingCat.ofHom (projectiveSpaceChartRingEquiv R M k).toRingHom ≫
        (projectiveSpaceBasicOpen R M k).topIso.inv := by
  have h := proj_basicOpenIsoSpec_comp_specMap_appTop (botHom R M).quotientGrading
    ((botHom R M).mk_X_mem_quotientGrading k) (chartAwayEquivMvPolynomial R M k).toRingEquiv
  refine h.trans ?_
  rw [chartAwayEquivMvPolynomial_eq_projectiveSpaceAwayEquiv]
  congr 1

section ProjClosedImmersion

variable {R : Type u} [CommRing R] {M : ℕ}

/-- Ring isomorphism identifying sections of `Proj (R[X₀, …, X_M] ⧸ I)` on the standard chart
`D₊(X_k)` with the dehomogenized quotient `R[Y₀, …, Y_{M-1}] ⧸ I|_{X_k = 1}`. -/
def projChartRingEquiv (I : HomogeneousIdeal (MvPolynomial.homogeneousSubmodule (Fin (M + 1)) R))
    (k : Fin (M + 1)) :
    (MvPolynomial (Fin M) R ⧸
        I.toIdeal.map (RingHomClass.toRingHom (TauCeti.dehomogenize (R := R) k))) ≃+*
      Γ(Proj I.quotientGrading,
        Proj.basicOpen I.quotientGrading (Ideal.Quotient.mk I.toIdeal (MvPolynomial.X k))) :=
  (I.awayEquivDehomogenize k).symm.toRingEquiv.trans
    (Proj.basicOpenIsoAway I.quotientGrading (Ideal.Quotient.mk I.toIdeal (MvPolynomial.X k))
      (I.mk_X_mem_quotientGrading k) Nat.one_pos).commRingCatIsoToRingEquiv

@[simp]
theorem projChartRingEquiv_apply
    (I : HomogeneousIdeal (MvPolynomial.homogeneousSubmodule (Fin (M + 1)) R))
    (k : Fin (M + 1))
    (q : MvPolynomial (Fin M) R ⧸
      I.toIdeal.map (RingHomClass.toRingHom (TauCeti.dehomogenize (R := R) k))) :
    projChartRingEquiv I k q =
      Proj.awayToSection I.quotientGrading (Ideal.Quotient.mk I.toIdeal (MvPolynomial.X k))
        ((I.awayEquivDehomogenize k).symm q) := by
  rfl

theorem projChartRingEquiv_dehomogenize
    (I : HomogeneousIdeal (MvPolynomial.homogeneousSubmodule (Fin (M + 1)) R))
    (k : Fin (M + 1)) {m : ℕ} {r : MvPolynomial (Fin (M + 1)) R}
    (hr : Ideal.Quotient.mk I.toIdeal r ∈ I.quotientGrading (m • 1)) :
    projChartRingEquiv I k
        (Ideal.Quotient.mk
          (I.toIdeal.map (RingHomClass.toRingHom (TauCeti.dehomogenize (R := R) k)))
          (TauCeti.dehomogenize k r)) =
      Proj.awayToSection I.quotientGrading (Ideal.Quotient.mk I.toIdeal (MvPolynomial.X k))
        (Away.mk I.quotientGrading (I.mk_X_mem_quotientGrading k) m
          (Ideal.Quotient.mk I.toIdeal r) hr) := by
  rw [projChartRingEquiv_apply]
  congr 1
  apply (I.awayEquivDehomogenize k).injective
  rw [AlgEquiv.apply_symm_apply, HomogeneousIdeal.awayEquivDehomogenize_mk]

theorem projClosedImmersion_appLE_chartRingEquiv
    (I : HomogeneousIdeal (MvPolynomial.homogeneousSubmodule (Fin (M + 1)) R))
    (k : Fin (M + 1)) (p : MvPolynomial (Fin M) R) :
    (projClosedImmersion I).appLE (projectiveSpaceBasicOpen R M k)
        (Proj.basicOpen I.quotientGrading (Ideal.Quotient.mk I.toIdeal (MvPolynomial.X k)))
        (projClosedImmersion_preimage_basicOpen I k).ge
        (projectiveSpaceChartRingEquiv R M k p) =
      projChartRingEquiv I k
        (Ideal.Quotient.mk
          (I.toIdeal.map (RingHomClass.toRingHom (TauCeti.dehomogenize (R := R) k))) p) := by
  obtain ⟨m, q, hq, hqeq⟩ := Away.mk_surjective (botHom R M).quotientGrading
    ((botHom R M).mk_X_mem_quotientGrading k) ((projectiveSpaceAwayEquiv R M k).symm p)
  obtain ⟨r, hr, rfl⟩ := (TauCeti.GradedAlgebra.mem_quotientPiece_iff _ _).mp hq
  have hp_eq : p = TauCeti.dehomogenize k r := by
    have h1 := congrArg (projectiveSpaceAwayEquiv R M k) hqeq
    rw [AlgEquiv.apply_symm_apply, projectiveSpaceAwayEquiv_mk] at h1
    exact h1.symm
  have hrI : Ideal.Quotient.mk I.toIdeal r ∈ I.quotientGrading (m • 1) :=
    TauCeti.GradedAlgebra.mk_mem_quotientPiece _ _ hr
  calc
    (projClosedImmersion I).appLE (projectiveSpaceBasicOpen R M k)
        (Proj.basicOpen I.quotientGrading (Ideal.Quotient.mk I.toIdeal (MvPolynomial.X k)))
        (projClosedImmersion_preimage_basicOpen I k).ge
        (projectiveSpaceChartRingEquiv R M k p)
      = (projClosedImmersion I).appLE (projectiveSpaceBasicOpen R M k)
          (Proj.basicOpen I.quotientGrading (Ideal.Quotient.mk I.toIdeal (MvPolynomial.X k)))
          (projClosedImmersion_preimage_basicOpen I k).ge
          (Proj.awayToSection (botHom R M).quotientGrading
            (Ideal.Quotient.mk (botHom R M).toIdeal (MvPolynomial.X k))
            (Away.mk (botHom R M).quotientGrading
              ((botHom R M).mk_X_mem_quotientGrading k) m _ hq)) := by
        rw [projectiveSpaceChartRingEquiv_apply, ← hqeq]
    _ = Proj.awayToSection I.quotientGrading (Ideal.Quotient.mk I.toIdeal (MvPolynomial.X k))
          (Away.mk I.quotientGrading (I.mk_X_mem_quotientGrading k) m
            (Ideal.Quotient.mk I.toIdeal r) hrI) :=
        proj_map_appLE_awayToSection_mk (quotientMapBot I)
          (HomogeneousIdeal.irrelevant_le_map_of_surjective _ (quotientMapBot_surjective I))
          ((botHom R M).mk_X_mem_quotientGrading k) (quotientMapBot_mk I (MvPolynomial.X k))
          (I.mk_X_mem_quotientGrading k) (projClosedImmersion_preimage_basicOpen I k).ge hq
          (quotientMapBot_mk I r) hrI
    _ = projChartRingEquiv I k
          (Ideal.Quotient.mk
            (I.toIdeal.map (RingHomClass.toRingHom (TauCeti.dehomogenize (R := R) k)))
            (TauCeti.dehomogenize k r)) :=
        (projChartRingEquiv_dehomogenize I k hrI).symm
    _ = projChartRingEquiv I k
          (Ideal.Quotient.mk
            (I.toIdeal.map (RingHomClass.toRingHom (TauCeti.dehomogenize (R := R) k))) p) := by
        rw [hp_eq]

/-- On the `k`-th standard chart `D₊(Z_k)`, the kernel ideal of `projClosedImmersion I` corresponds
under `projectiveSpaceChartRingEquiv R M k` to the dehomogenized ideal `I|_{Z_k = 1}`. -/
theorem comap_ker_projClosedImmersion
    (I : HomogeneousIdeal (MvPolynomial.homogeneousSubmodule (Fin (M + 1)) R))
    (k : Fin (M + 1)) :
    ((projClosedImmersion I).ker.ideal
        ⟨projectiveSpaceBasicOpen R M k,
          IsAffine.of_isIso (projectiveSpaceChartIsoSpec R M k).hom⟩).comap
        (projectiveSpaceChartRingEquiv R M k).toRingHom =
      I.toIdeal.map (RingHomClass.toRingHom (TauCeti.dehomogenize (R := R) k)) := by
  ext p
  rw [Ideal.mem_comap, Scheme.Hom.ker_apply, RingHom.mem_ker, RingEquiv.toRingHom_eq_coe,
    RingHom.coe_coe]
  have hpre := projClosedImmersion_preimage_basicOpen I k
  have happ : (projClosedImmersion I).app (projectiveSpaceBasicOpen R M k)
      (projectiveSpaceChartRingEquiv R M k p) = 0 ↔
      (projClosedImmersion I).appLE (projectiveSpaceBasicOpen R M k)
        (Proj.basicOpen I.quotientGrading (Ideal.Quotient.mk I.toIdeal (MvPolynomial.X k)))
        hpre.ge (projectiveSpaceChartRingEquiv R M k p) = 0 := by
    have hmap : (projClosedImmersion I).appLE (projectiveSpaceBasicOpen R M k)
        (Proj.basicOpen I.quotientGrading (Ideal.Quotient.mk I.toIdeal (MvPolynomial.X k)))
        hpre.ge =
        (projClosedImmersion I).app (projectiveSpaceBasicOpen R M k) ≫
          (Proj I.quotientGrading).presheaf.map (homOfLE hpre.ge).op := rfl
    have hiso : IsIso ((Proj I.quotientGrading).presheaf.map (homOfLE hpre.ge).op) := by
      have heq_hom : homOfLE hpre.ge = eqToHom hpre.symm := Subsingleton.elim _ _
      rw [heq_hom]
      infer_instance
    rw [hmap, CommRingCat.comp_apply]
    exact (map_eq_zero_iff _ (ConcreteCategory.bijective_of_isIso
      ((Proj I.quotientGrading).presheaf.map (homOfLE hpre.ge).op)).1).symm
  rw [happ, projClosedImmersion_appLE_chartRingEquiv,
    map_eq_zero_iff _ (projChartRingEquiv I k).injective, Ideal.Quotient.eq_zero_iff_mem]

/-- Chart-scheme isomorphism `D₊(X_k) ≅ Spec (R[Y₀, …, Y_{M-1}] ⧸ I|_{X_k = 1})` for
`Proj I.quotientGrading`. -/
def projChartIsoSpec (I : HomogeneousIdeal (MvPolynomial.homogeneousSubmodule (Fin (M + 1)) R))
    (k : Fin (M + 1)) :
    (Proj.basicOpen I.quotientGrading (Ideal.Quotient.mk I.toIdeal (MvPolynomial.X k)) :
        Scheme.{u}) ≅
      Spec (.of (MvPolynomial (Fin M) R ⧸
        I.toIdeal.map (RingHomClass.toRingHom (TauCeti.dehomogenize (R := R) k)))) :=
  Proj.basicOpenIsoSpec I.quotientGrading (Ideal.Quotient.mk I.toIdeal (MvPolynomial.X k))
    (I.mk_X_mem_quotientGrading k) Nat.one_pos ≪≫
    Scheme.Spec.mapIso (I.awayEquivDehomogenize k).symm.toRingEquiv.toCommRingCatIso.op

end ProjClosedImmersion

private lemma basicOpen_projectiveSpaceChartRingEquiv_X (R : Type u) [CommRing R] (M : ℕ)
    (k ℓ : Fin (M + 1)) :
    (projectiveSpace R M).basicOpen
        (projectiveSpaceChartRingEquiv R M ℓ (TauCeti.dehomogenize ℓ (MvPolynomial.X k))) =
      projectiveSpaceBasicOpen R M ℓ ⊓ projectiveSpaceBasicOpen R M k := by
  have hX : Ideal.Quotient.mk (botHom R M).toIdeal (MvPolynomial.X k) ∈
      (botHom R M).quotientGrading (1 • 1) := by
    simpa using (botHom R M).mk_X_mem_quotientGrading k
  have hs : projectiveSpaceChartRingEquiv R M ℓ (TauCeti.dehomogenize ℓ (MvPolynomial.X k)) =
      Proj.awayToSection (botHom R M).quotientGrading
        (Ideal.Quotient.mk (botHom R M).toIdeal (MvPolynomial.X ℓ))
        (Away.mk (botHom R M).quotientGrading
          ((botHom R M).mk_X_mem_quotientGrading ℓ) 1 _ hX) :=
    projectiveSpaceChartRingEquiv_dehomogenize R M ℓ hX
  rw [hs]
  change (Proj (botHom R M).quotientGrading).basicOpen
      (Proj.awayToSection (botHom R M).quotientGrading
        (Ideal.Quotient.mk (botHom R M).toIdeal (MvPolynomial.X ℓ))
        (Away.mk (botHom R M).quotientGrading
          ((botHom R M).mk_X_mem_quotientGrading ℓ) 1 _ hX)) =
    Proj.basicOpen (botHom R M).quotientGrading
      (Ideal.Quotient.mk (botHom R M).toIdeal (MvPolynomial.X ℓ)) ⊓
    Proj.basicOpen (botHom R M).quotientGrading
      (Ideal.Quotient.mk (botHom R M).toIdeal (MvPolynomial.X k))
  rw [Proj.basicOpen_awayToSection_mk, Proj.basicOpen_mul]

private lemma val_eq_of_chart_overlap (R : Type u) [CommRing R] (M : ℕ)
    (k ℓ : Fin (M + 1)) {d : ℕ} (q : MvPolynomial (Fin (M + 1)) R)
    (hq : q.IsHomogeneous d) :
    let U : Fin (M + 1) → (projectiveSpace R M).Opens := projectiveSpaceBasicOpen R M
    let sℓ := projectiveSpaceChartRingEquiv R M ℓ (TauCeti.dehomogenize ℓ (MvPolynomial.X k))
    let gℓ := projectiveSpaceChartRingEquiv R M ℓ (TauCeti.dehomogenize ℓ q)
    let gk := projectiveSpaceChartRingEquiv R M k (TauCeti.dehomogenize k q)
    have hbo : (projectiveSpace R M).basicOpen sℓ = U ℓ ⊓ U k :=
      basicOpen_projectiveSpaceChartRingEquiv_X R M k ℓ
    (projectiveSpace R M).presheaf.map (homOfLE (hbo.le.trans inf_le_left)).op gℓ =
      ((projectiveSpace R M).presheaf.map (homOfLE (hbo.le.trans inf_le_left)).op sℓ) ^ d *
        (projectiveSpace R M).presheaf.map (homOfLE (hbo.le.trans inf_le_right)).op gk := by
  intro U sℓ gℓ gk hbo
  have hX : Ideal.Quotient.mk (botHom R M).toIdeal (MvPolynomial.X k) ∈
      (botHom R M).quotientGrading (1 • 1) := by
    simpa using (botHom R M).mk_X_mem_quotientGrading k
  have hqd : Ideal.Quotient.mk (botHom R M).toIdeal q ∈ (botHom R M).quotientGrading (d • 1) := by
    rw [smul_eq_mul, mul_one]
    exact TauCeti.GradedAlgebra.mk_mem_quotientPiece _ _ hq
  have hsℓ : sℓ = Proj.awayToSection (botHom R M).quotientGrading
      (Ideal.Quotient.mk (botHom R M).toIdeal (MvPolynomial.X ℓ))
      (Away.mk (botHom R M).quotientGrading ((botHom R M).mk_X_mem_quotientGrading ℓ) 1 _ hX) :=
    projectiveSpaceChartRingEquiv_dehomogenize R M ℓ hX
  have hgℓ : gℓ = Proj.awayToSection (botHom R M).quotientGrading
      (Ideal.Quotient.mk (botHom R M).toIdeal (MvPolynomial.X ℓ))
      (Away.mk (botHom R M).quotientGrading ((botHom R M).mk_X_mem_quotientGrading ℓ) d _ hqd) :=
    projectiveSpaceChartRingEquiv_dehomogenize R M ℓ hqd
  have hgk : gk = Proj.awayToSection (botHom R M).quotientGrading
      (Ideal.Quotient.mk (botHom R M).toIdeal (MvPolynomial.X k))
      (Away.mk (botHom R M).quotientGrading ((botHom R M).mk_X_mem_quotientGrading k) d _ hqd) :=
    projectiveSpaceChartRingEquiv_dehomogenize R M k hqd
  have hWℓ : (projectiveSpace R M).basicOpen sℓ ≤ U ℓ := hbo.le.trans inf_le_left
  have hWk : (projectiveSpace R M).basicOpen sℓ ≤ U k := hbo.le.trans inf_le_right
  have hgen : ∀ (W : (projectiveSpace R M).Opens) (h1 : W ≤ U ℓ) (h2 : W ≤ U k),
      (projectiveSpace R M).presheaf.map (homOfLE h1).op gℓ =
        ((projectiveSpace R M).presheaf.map (homOfLE h1).op sℓ) ^ d *
          (projectiveSpace R M).presheaf.map (homOfLE h2).op gk := by
    intro W h1 h2
    rw [hgℓ, hsℓ, hgk]
    exact proj_awayToSection_overlap ((botHom R M).mk_X_mem_quotientGrading ℓ)
      ((botHom R M).mk_X_mem_quotientGrading k) hX hqd h1 h2
  exact hgen _ hWℓ hWk

section ProjClosedImmersion

variable {R : Type u} [CommRing R] {M : ℕ}

/-- **Every closed subscheme of `ℙ^M_R` is `Proj (R[X₀, …, X_M] ⧸ I)`**: for any closed immersion
`j : X ⟶ projectiveSpace R M`, there exist a homogeneous ideal `I` of `R[X₀, …, X_M]` and a scheme
isomorphism `e : X ≅ Proj I.quotientGrading` such that `e.hom ≫ projClosedImmersion I = j`. -/
theorem closedImmersion_projectiveSpace_iso_proj {X : Scheme.{u}}
    (j : X ⟶ projectiveSpace R M) [IsClosedImmersion j] :
    ∃ (I : HomogeneousIdeal (MvPolynomial.homogeneousSubmodule (Fin (M + 1)) R)),
      ∃ e : X ≅ Proj I.quotientGrading, e.hom ≫ projClosedImmersion I = j := by
  let U : Fin (M + 1) → (projectiveSpace R M).affineOpens :=
    fun k ↦ ⟨projectiveSpaceBasicOpen R M k,
      IsAffine.of_isIso (projectiveSpaceChartIsoSpec R M k).hom⟩
  let J : Fin (M + 1) → Ideal (MvPolynomial (Fin M) R) :=
    fun k ↦ (j.ker.ideal (U k)).comap (projectiveSpaceChartRingEquiv R M k).toRingHom
  let I : HomogeneousIdeal (MvPolynomial.homogeneousSubmodule (Fin (M + 1)) R) :=
    ⨅ k : Fin (M + 1), (J k).homogenization k
  have hmap : ∀ k : Fin (M + 1),
      I.toIdeal.map (RingHomClass.toRingHom (TauCeti.dehomogenize (R := R) k)) = J k := by
    intro k
    refine le_antisymm ?_ ?_
    · exact Ideal.le_homogenization_iff.mp (iInf_le (fun i ↦ (J i).homogenization i) k)
    · intro p hp
      set d := p.totalDegree
      obtain ⟨q, hq, rfl⟩ :=
        TauCeti.exists_isHomogeneous_dehomogenize_eq k (le_refl d)
      have hN : ∀ ℓ : Fin (M + 1), ∃ N : ℕ,
          (MvPolynomial.X k) ^ N * q ∈ (J ℓ).homogenization ℓ := by
        intro ℓ
        let sℓ := projectiveSpaceChartRingEquiv R M ℓ (TauCeti.dehomogenize ℓ (MvPolynomial.X k))
        let gℓ := projectiveSpaceChartRingEquiv R M ℓ (TauCeti.dehomogenize ℓ q)
        let gk := projectiveSpaceChartRingEquiv R M k (TauCeti.dehomogenize k q)
        have hbo : (projectiveSpace R M).basicOpen sℓ = (U ℓ).val ⊓ (U k).val :=
          basicOpen_projectiveSpaceChartRingEquiv_X R M k ℓ
        have hrel := val_eq_of_chart_overlap R M k ℓ q hq
        let W : (projectiveSpace R M).affineOpens :=
          ⟨(projectiveSpace R M).basicOpen sℓ, (U ℓ).property.basicOpen sℓ⟩
        have hWℓ : W ≤ U ℓ := hbo.le.trans inf_le_left
        have hWk : W ≤ U k := hbo.le.trans inf_le_right
        have hgk_mem : gk ∈ j.ker.ideal (U k) := hp
        have hgk_W : (projectiveSpace R M).presheaf.map (homOfLE hWk).op gk ∈ j.ker.ideal W :=
          j.ker.ideal_le_comap_ideal hWk hgk_mem
        have hgℓ_W : (projectiveSpace R M).presheaf.map (homOfLE hWℓ).op gℓ ∈ j.ker.ideal W := by
          have heq : (projectiveSpace R M).presheaf.map (homOfLE hWℓ).op gℓ =
              ((projectiveSpace R M).presheaf.map (homOfLE hWℓ).op sℓ) ^ d *
                (projectiveSpace R M).presheaf.map (homOfLE hWk).op gk := hrel
          rw [heq]
          exact Ideal.mul_mem_left _ _ hgk_W
        rw [← j.ker.map_ideal hWℓ] at hgℓ_W
        have _ := (U ℓ).property.isLocalization_basicOpen sℓ
        let fℓ := ((projectiveSpace R M).presheaf.map (homOfLE ((projectiveSpace R M).basicOpen_le
          sℓ)).op).hom
        have hgℓ_map : fℓ gℓ ∈ (j.ker.ideal (U ℓ)).map fℓ := hgℓ_W
        obtain ⟨⟨⟨a, ha⟩, ⟨_, N₁, rfl⟩⟩, hNg⟩ := (IsLocalization.mem_map_algebraMap_iff
          (.powers sℓ) Γ(projectiveSpace R M, (projectiveSpace R M).basicOpen sℓ)).mp hgℓ_map
        have hsub0 : algebraMap Γ(projectiveSpace R M, (U ℓ).val)
            Γ(projectiveSpace R M, (projectiveSpace R M).basicOpen sℓ) (gℓ * sℓ ^ N₁ - a) = 0 := by
          rw [map_sub, map_mul, sub_eq_zero]
          exact hNg
        obtain ⟨⟨_, N₂, rfl⟩, hzero⟩ :=
          (IsLocalization.map_eq_zero_iff (.powers sℓ) _ _).mp hsub0
        have hmem_mul : sℓ ^ (N₂ + N₁) * gℓ ∈ j.ker.ideal (U ℓ) := by
          have heq : sℓ ^ (N₂ + N₁) * gℓ = sℓ ^ N₂ * a := by
            have h1 : sℓ ^ N₂ * (gℓ * sℓ ^ N₁) - sℓ ^ N₂ * a = 0 := by
              simpa [mul_sub] using hzero
            have h2 := sub_eq_zero.mp h1
            calc
              sℓ ^ (N₂ + N₁) * gℓ = sℓ ^ N₂ * (gℓ * sℓ ^ N₁) := by rw [pow_add]; ring
              _ = sℓ ^ N₂ * a := h2
          rw [heq]
          exact Ideal.mul_mem_left _ _ ha
        refine ⟨N₂ + N₁, ?_⟩
        have hhom : ((MvPolynomial.X k) ^ (N₂ + N₁) * q).IsHomogeneous (N₂ + N₁ + d) := by
          have hXN : ((MvPolynomial.X k : MvPolynomial (Fin (M + 1)) R) ^ (N₂ + N₁)).IsHomogeneous
              (N₂ + N₁) := by
            simpa using (MvPolynomial.isHomogeneous_X R k).pow (N₂ + N₁)
          exact hXN.mul hq
        rw [Ideal.mem_homogenization_iff_of_isHomogeneous hhom]
        change projectiveSpaceChartRingEquiv R M ℓ
          (TauCeti.dehomogenize ℓ ((MvPolynomial.X k) ^ (N₂ + N₁) * q)) ∈ j.ker.ideal (U ℓ)
        rw [map_mul, map_pow, map_mul, map_pow]
        exact hmem_mul
      choose N hN using hN
      let Nmax : ℕ := Finset.univ.sup N
      have hmemI : (MvPolynomial.X k) ^ Nmax * q ∈ I.toIdeal := by
        rw [HomogeneousIdeal.toIdeal_iInf, Ideal.mem_iInf]
        intro ℓ
        have hle : N ℓ ≤ Nmax := Finset.le_sup (f := N) (Finset.mem_univ ℓ)
        have hsplit : (MvPolynomial.X k) ^ Nmax * q =
            (MvPolynomial.X k) ^ (Nmax - N ℓ) * ((MvPolynomial.X k) ^ N ℓ * q) := by
          rw [← mul_assoc, ← pow_add, Nat.sub_add_cancel hle]
        rw [hsplit]
        exact Ideal.mul_mem_left _ _ (hN ℓ)
      have hdehom : TauCeti.dehomogenize k ((MvPolynomial.X k) ^ Nmax * q) =
          TauCeti.dehomogenize k q := by
        rw [map_mul, map_pow, TauCeti.dehomogenize_X, Fin.insertNth_apply_same, one_pow, one_mul]
      rw [← hdehom]
      exact Ideal.mem_map_of_mem _ hmemI
  have hker : (projClosedImmersion I).ker = j.ker := by
    refine Scheme.IdealSheafData.ext_of_iSup_eq_top U (iSup_projectiveSpaceBasicOpen R M) fun k ↦ ?_
    have h1 : ((projClosedImmersion I).ker.ideal (U k)).comap
        (projectiveSpaceChartRingEquiv R M k).toRingHom =
        (j.ker.ideal (U k)).comap (projectiveSpaceChartRingEquiv R M k).toRingHom :=
      (comap_ker_projClosedImmersion I k).trans (hmap k)
    ext x
    obtain ⟨y, rfl⟩ := (projectiveSpaceChartRingEquiv R M k).surjective x
    exact SetLike.ext_iff.mp h1 y
  have _ : IsIso (IsClosedImmersion.lift (projClosedImmersion I) j hker.le) :=
    IsClosedImmersion.isIso_lift (projClosedImmersion I) j hker
  exact ⟨I, asIso (IsClosedImmersion.lift (projClosedImmersion I) j hker.le),
    IsClosedImmersion.lift_fac (projClosedImmersion I) j hker.le⟩

end ProjClosedImmersion

/-! ### Section 2: Base change of `Proj I.quotientGrading` and `projectiveSpace R M` -/

section ProjBaseChange

/-- Coefficient extension on multivariate polynomials as a graded ring homomorphism. -/
def mvPolyBaseChangeGradedHom (R S : Type u) [CommRing R] [CommRing S] [Algebra R S] (M : ℕ) :
    MvPolynomial.homogeneousSubmodule (Fin (M + 1)) R →+*ᵍ
      MvPolynomial.homogeneousSubmodule (Fin (M + 1)) S where
  toRingHom := MvPolynomial.map (algebraMap R S)
  map_mem {_ p} hp := (MvPolynomial.mem_homogeneousSubmodule _ p).mp hp |>.map (algebraMap R S)

section IdealBaseChange

variable {R : Type u} [CommRing R] {M : ℕ}

/-- The extension of a homogeneous ideal `I` of `R[X₀, …, X_M]` to `S[X₀, …, X_M]`. -/
def mapHomogeneousIdeal (S : Type u) [CommRing S] [Algebra R S]
    (I : HomogeneousIdeal (MvPolynomial.homogeneousSubmodule (Fin (M + 1)) R)) :
    HomogeneousIdeal (MvPolynomial.homogeneousSubmodule (Fin (M + 1)) S) :=
  I.map (mvPolyBaseChangeGradedHom R S M)

@[simp]
theorem mapHomogeneousIdeal_toIdeal {S : Type u} [CommRing S] [Algebra R S]
    (I : HomogeneousIdeal (MvPolynomial.homogeneousSubmodule (Fin (M + 1)) R)) :
    (mapHomogeneousIdeal S I).toIdeal = I.toIdeal.map (MvPolynomial.map (algebraMap R S)) := by
  rfl

/-- Graded coefficient-extension homomorphism `R[X₀, …, X_M] ⧸ I →+*ᵍ S[X₀, …, X_M] ⧸ I_S`. -/
def quotientMapBaseChange (S : Type u) [CommRing S] [Algebra R S]
    (I : HomogeneousIdeal (MvPolynomial.homogeneousSubmodule (Fin (M + 1)) R)) :
    I.quotientGrading →+*ᵍ (mapHomogeneousIdeal S I).quotientGrading where
  toRingHom := Ideal.quotientMap (mapHomogeneousIdeal S I).toIdeal
    (MvPolynomial.map (algebraMap R S))
    (by rw [mapHomogeneousIdeal_toIdeal]; exact Ideal.le_comap_map)
  map_mem {d x} hx := by
    obtain ⟨p, hp, rfl⟩ := (TauCeti.GradedAlgebra.mem_quotientPiece_iff _ _).mp hx
    change Ideal.quotientMap (mapHomogeneousIdeal S I).toIdeal (MvPolynomial.map (algebraMap R S)) _
      (Ideal.Quotient.mk I.toIdeal p) ∈ _
    rw [Ideal.quotientMap_mk]
    exact TauCeti.GradedAlgebra.mk_mem_quotientPiece _ _
      ((MvPolynomial.mem_homogeneousSubmodule d p).mp hp |>.map (algebraMap R S))

@[simp]
theorem quotientMapBaseChange_mk {S : Type u} [CommRing S] [Algebra R S]
    (I : HomogeneousIdeal (MvPolynomial.homogeneousSubmodule (Fin (M + 1)) R))
    (p : MvPolynomial (Fin (M + 1)) R) :
    quotientMapBaseChange S I (Ideal.Quotient.mk I.toIdeal p) =
      Ideal.Quotient.mk (mapHomogeneousIdeal S I).toIdeal
        (MvPolynomial.map (algebraMap R S) p) := by
  rfl

theorem quotientMapBaseChange_algebraMap {S : Type u} [CommRing S] [Algebra R S]
    (I : HomogeneousIdeal (MvPolynomial.homogeneousSubmodule (Fin (M + 1)) R)) (r : R) :
    quotientMapBaseChange S I (algebraMap R (MvPolynomial (Fin (M + 1)) R ⧸ I.toIdeal) r) =
      algebraMap R (MvPolynomial (Fin (M + 1)) S ⧸ (mapHomogeneousIdeal S I).toIdeal) r := by
  change quotientMapBaseChange S I (Ideal.Quotient.mk I.toIdeal (MvPolynomial.C r)) =
    Ideal.Quotient.mk (mapHomogeneousIdeal S I).toIdeal (MvPolynomial.C (algebraMap R S r))
  rw [quotientMapBaseChange_mk, MvPolynomial.map_C]

/-- The quotient `S[X₀, …, X_M] ⧸ I_S` is the base change of `R[X₀, …, X_M] ⧸ I` along `R → S`. -/
theorem isBaseChange_quotientMapBaseChange {S : Type u} [CommRing S] [Algebra R S]
    (I : HomogeneousIdeal (MvPolynomial.homogeneousSubmodule (Fin (M + 1)) R)) :
    IsBaseChange S
      ({ toRingHom := (quotientMapBaseChange S I).toRingHom
         commutes' := quotientMapBaseChange_algebraMap (S := S) I } :
        _ →ₐ[R] _).toLinearMap := by
  let A := MvPolynomial (Fin (M + 1)) R ⧸ I.toIdeal
  let B := MvPolynomial (Fin (M + 1)) S ⧸ (mapHomogeneousIdeal S I).toIdeal
  let fAlg : A →ₐ[R] B :=
    { toRingHom := (quotientMapBaseChange S I).toRingHom
      commutes' := quotientMapBaseChange_algebraMap (S := S) I }
  let fwd : S ⊗[R] A →ₐ[S] B :=
    Algebra.TensorProduct.lift (Algebra.ofId S B) fAlg (fun _ _ ↦ Commute.all _ _)
  let bwd0 : MvPolynomial (Fin (M + 1)) S →ₐ[S] S ⊗[R] A :=
    MvPolynomial.aeval fun i ↦ (1 : S) ⊗ₜ[R] Ideal.Quotient.mk I.toIdeal (MvPolynomial.X i)
  have hbwd0_map (p : MvPolynomial (Fin (M + 1)) R) :
      bwd0 (MvPolynomial.map (algebraMap R S) p) = (1 : S) ⊗ₜ[R] Ideal.Quotient.mk I.toIdeal p := by
    induction p using MvPolynomial.induction_on with
    | C r =>
      rw [MvPolynomial.map_C, MvPolynomial.aeval_C]
      change algebraMap S (S ⊗[R] A) (algebraMap R S r) =
        (1 : S) ⊗ₜ[R] algebraMap R A r
      rw [Algebra.TensorProduct.algebraMap_apply]
      change (algebraMap R S r) ⊗ₜ[R] (1 : A) = (1 : S) ⊗ₜ[R] algebraMap R A r
      rw [Algebra.algebraMap_eq_smul_one, TensorProduct.smul_tmul, Algebra.algebraMap_eq_smul_one]
    | add p1 p2 hp1 hp2 =>
      rw [map_add, map_add, map_add, TensorProduct.tmul_add, hp1, hp2]
    | mul_X p i hp =>
      rw [map_mul, map_mul, map_mul, MvPolynomial.map_X, hp]
      simp [bwd0, Algebra.TensorProduct.tmul_mul_tmul]
  have hbwd0_ker : ∀ x ∈ (mapHomogeneousIdeal S I).toIdeal, bwd0 x = 0 := by
    intro x hx
    change x ∈ RingHom.ker bwd0.toRingHom
    have hle : (mapHomogeneousIdeal S I).toIdeal ≤ RingHom.ker bwd0.toRingHom := by
      rw [mapHomogeneousIdeal_toIdeal, Ideal.map_le_iff_le_comap]
      intro p hp
      rw [Ideal.mem_comap, RingHom.mem_ker]
      change bwd0 (MvPolynomial.map (algebraMap R S) p) = 0
      rw [hbwd0_map, Ideal.Quotient.eq_zero_iff_mem.mpr hp, TensorProduct.tmul_zero]
    exact hle hx
  let bwd : B →ₐ[S] S ⊗[R] A := Ideal.Quotient.liftₐ _ bwd0 hbwd0_ker
  have hfb : ∀ y : B, fwd (bwd y) = y := by
    intro y
    obtain ⟨p, rfl⟩ := Ideal.Quotient.mk_surjective y
    induction p using MvPolynomial.induction_on with
    | C s =>
      change fwd (bwd (algebraMap S B s)) = algebraMap S B s
      rw [AlgHom.commutes, AlgHom.commutes]
    | add p1 p2 hp1 hp2 =>
      rw [map_add, map_add, map_add, hp1, hp2]
    | mul_X p i hp =>
      rw [map_mul, map_mul, map_mul, hp]
      congr 1
      change fwd (bwd0 (MvPolynomial.X i)) = _
      simp only [bwd0, MvPolynomial.aeval_X, fwd, Algebra.TensorProduct.lift_tmul,
        map_one, one_mul]
      change quotientMapBaseChange S I (Ideal.Quotient.mk I.toIdeal (MvPolynomial.X i)) = _
      rw [quotientMapBaseChange_mk, MvPolynomial.map_X]
  have hbf : ∀ z : S ⊗[R] A, bwd (fwd z) = z := by
    intro z
    induction z using TensorProduct.inductionOn with
    | tmul s a =>
      obtain ⟨p, rfl⟩ := Ideal.Quotient.mk_surjective a
      have h1 : fwd (s ⊗ₜ[R] Ideal.Quotient.mk I.toIdeal p) =
          s • Ideal.Quotient.mk (mapHomogeneousIdeal S I).toIdeal
            (MvPolynomial.map (algebraMap R S) p) := by
        simp only [fwd, Algebra.TensorProduct.lift_tmul, Algebra.ofId_apply,
          ← Algebra.smul_def]
        change s • quotientMapBaseChange S I (Ideal.Quotient.mk I.toIdeal p) = _
        rw [quotientMapBaseChange_mk]
      rw [h1, map_smul]
      change s • bwd0 (MvPolynomial.map (algebraMap R S) p) = _
      rw [hbwd0_map, TensorProduct.smul_tmul', smul_eq_mul, mul_one]
    | add z1 z2 hz1 hz2 =>
      rw [map_add, map_add, hz1, hz2]
  let e : S ⊗[R] A ≃ₗ[S] B :=
    (AlgEquiv.ofAlgHom fwd bwd (AlgHom.ext hfb) (AlgHom.ext hbf)).toLinearEquiv
  exact IsBaseChange.of_equiv e fun x ↦ by
    change fwd ((1 : S) ⊗ₜ[R] x) = fAlg x
    simp [fwd]

/-- The base-change projection `Proj (S[X₀, …, X_M] ⧸ I_S) ⟶ Proj (R[X₀, …, X_M] ⧸ I)`. -/
def projBaseChangeMap (S : Type u) [CommRing S] [Algebra R S]
    (I : HomogeneousIdeal (MvPolynomial.homogeneousSubmodule (Fin (M + 1)) R)) :
    Proj (mapHomogeneousIdeal S I).quotientGrading ⟶ Proj I.quotientGrading :=
  Proj.map (quotientMapBaseChange S I)
    (HomogeneousIdeal.irrelevant_le_map_of_isBaseChange I.quotientGrading
      (quotientMapBaseChange S I) (quotientMapBaseChange_algebraMap (S := S) I)
      (isBaseChange_quotientMapBaseChange (S := S) I))

/-- **`Proj` of a polynomial quotient commutes with arbitrary base change**: the square formed by
`projBaseChangeMap S I` and `Spec S ⟶ Spec R` is cartesian. -/
theorem isPullback_projBaseChangeMap {S : Type u} [CommRing S] [Algebra R S]
    (I : HomogeneousIdeal (MvPolynomial.homogeneousSubmodule (Fin (M + 1)) R)) :
    IsPullback (projBaseChangeMap S I)
      (Proj (mapHomogeneousIdeal S I).quotientGrading ↘ Spec (.of S))
      (Proj I.quotientGrading ↘ Spec (.of R))
      (Spec.map (CommRingCat.ofHom (algebraMap R S))) :=
  Proj.isPullback_map_of_isBaseChange I.quotientGrading (quotientMapBaseChange S I)
    (quotientMapBaseChange_algebraMap (S := S) I)
    (isBaseChange_quotientMapBaseChange (S := S) I)

@[simp]
theorem projBaseChangeMap_preimage_basicOpen (S : Type u) [CommRing S] [Algebra R S]
    (I : HomogeneousIdeal (MvPolynomial.homogeneousSubmodule (Fin (M + 1)) R))
    (k : Fin (M + 1)) :
    projBaseChangeMap S I ⁻¹ᵁ
        Proj.basicOpen I.quotientGrading (Ideal.Quotient.mk I.toIdeal (MvPolynomial.X k)) =
      Proj.basicOpen (mapHomogeneousIdeal S I).quotientGrading
        (Ideal.Quotient.mk (mapHomogeneousIdeal S I).toIdeal (MvPolynomial.X k)) := by
  rw [projBaseChangeMap, Proj.map_preimage_basicOpen, quotientMapBaseChange_mk, MvPolynomial.map_X]

end IdealBaseChange

private def quotientMapBaseChangeBot (R S : Type u) [CommRing R] [CommRing S] [Algebra R S]
    (M : ℕ) : (botHom R M).quotientGrading →+*ᵍ (botHom S M).quotientGrading where
  toRingHom := Ideal.quotientMap (botHom S M).toIdeal (MvPolynomial.map (algebraMap R S)) (by simp)
  map_mem {d x} hx := by
    obtain ⟨p, hp, rfl⟩ := (TauCeti.GradedAlgebra.mem_quotientPiece_iff _ _).mp hx
    change Ideal.quotientMap (botHom S M).toIdeal (MvPolynomial.map (algebraMap R S)) _
      (Ideal.Quotient.mk (botHom R M).toIdeal p) ∈ _
    rw [Ideal.quotientMap_mk]
    exact TauCeti.GradedAlgebra.mk_mem_quotientPiece _ _
      ((MvPolynomial.mem_homogeneousSubmodule d p).mp hp |>.map (algebraMap R S))

private theorem quotientMapBaseChangeBot_mk (R S : Type u) [CommRing R] [CommRing S] [Algebra R S]
    (M : ℕ) (p : MvPolynomial (Fin (M + 1)) R) :
    quotientMapBaseChangeBot R S M (Ideal.Quotient.mk (botHom R M).toIdeal p) =
      Ideal.Quotient.mk (botHom S M).toIdeal (MvPolynomial.map (algebraMap R S) p) := by
  rfl

private theorem quotientMapBaseChangeBot_algebraMap (R S : Type u) [CommRing R] [CommRing S]
    [Algebra R S] (M : ℕ) (r : R) :
    quotientMapBaseChangeBot R S M (algebraMap R _ r) = algebraMap R _ r := by
  change quotientMapBaseChangeBot R S M (Ideal.Quotient.mk (botHom R M).toIdeal
    (MvPolynomial.C r)) =
    Ideal.Quotient.mk (botHom S M).toIdeal (MvPolynomial.C (algebraMap R S r))
  rw [quotientMapBaseChangeBot_mk, MvPolynomial.map_C]

private theorem isBaseChange_quotientMapBaseChangeBot (R S : Type u) [CommRing R] [CommRing S]
    [Algebra R S] (M : ℕ) :
    IsBaseChange S
      ({ toRingHom := (quotientMapBaseChangeBot R S M).toRingHom
         commutes' := quotientMapBaseChangeBot_algebraMap R S M } :
        _ →ₐ[R] _).toLinearMap := by
  have hbot : (mapHomogeneousIdeal S (botHom R M)).toIdeal = (botHom S M).toIdeal := Ideal.map_bot
  let e : (MvPolynomial (Fin (M + 1)) S ⧸ (mapHomogeneousIdeal S (botHom R M)).toIdeal) ≃ₗ[S]
      (MvPolynomial (Fin (M + 1)) S ⧸ (botHom S M).toIdeal) :=
    (Ideal.quotientEquivAlgOfEq S hbot).toLinearEquiv
  let eBC := (isBaseChange_quotientMapBaseChange (S := S) (botHom R M)).equiv.trans e
  exact IsBaseChange.of_equiv eBC fun x ↦ by
    obtain ⟨p, rfl⟩ := Ideal.Quotient.mk_surjective x
    change e ((isBaseChange_quotientMapBaseChange (S := S) (botHom R M)).equiv
      ((1 : S) ⊗ₜ[R] Ideal.Quotient.mk (botHom R M).toIdeal p)) = _
    rw [IsBaseChange.equiv_tmul, one_smul]
    change Ideal.quotientEquivAlgOfEq S hbot (Ideal.Quotient.mk _ _) = Ideal.Quotient.mk _ _
    simp

/-- The canonical base-change projection `projectiveSpace S M ⟶ projectiveSpace R M` along
`algebraMap R S`. -/
def projectiveSpaceBaseChangeMap (R S : Type u) [CommRing R] [CommRing S] [Algebra R S] (M : ℕ) :
    projectiveSpace S M ⟶ projectiveSpace R M :=
  Proj.map (quotientMapBaseChangeBot R S M)
    (HomogeneousIdeal.irrelevant_le_map_of_isBaseChange (botHom R M).quotientGrading
      (quotientMapBaseChangeBot R S M) (quotientMapBaseChangeBot_algebraMap R S M)
      (isBaseChange_quotientMapBaseChangeBot R S M))

/-- The projective space `projectiveSpace S M` is the base change of `projectiveSpace R M` along
`Spec S ⟶ Spec R`. -/
theorem isPullback_projectiveSpaceBaseChangeMap (R S : Type u) [CommRing R] [CommRing S]
    [Algebra R S] (M : ℕ) :
    IsPullback (projectiveSpaceBaseChangeMap R S M)
      (projectiveSpace S M ↘ Spec (.of S))
      (projectiveSpace R M ↘ Spec (.of R))
      (Spec.map (CommRingCat.ofHom (algebraMap R S))) :=
  Proj.isPullback_map_of_isBaseChange (botHom R M).quotientGrading
    (quotientMapBaseChangeBot R S M) (quotientMapBaseChangeBot_algebraMap R S M)
    (isBaseChange_quotientMapBaseChangeBot R S M)

@[simp]
theorem projectiveSpaceBaseChangeMap_preimage_basicOpen (R S : Type u) [CommRing R] [CommRing S]
    [Algebra R S] (M : ℕ) (k : Fin (M + 1)) :
    projectiveSpaceBaseChangeMap R S M ⁻¹ᵁ projectiveSpaceBasicOpen R M k =
      projectiveSpaceBasicOpen S M k := by
  change Proj.map (quotientMapBaseChangeBot R S M) _ ⁻¹ᵁ
      Proj.basicOpen (botHom R M).quotientGrading
        (Ideal.Quotient.mk (botHom R M).toIdeal (MvPolynomial.X k)) =
    Proj.basicOpen (botHom S M).quotientGrading
      (Ideal.Quotient.mk (botHom S M).toIdeal (MvPolynomial.X k))
  rw [Proj.map_preimage_basicOpen, quotientMapBaseChangeBot_mk, MvPolynomial.map_X]

/-- The closed immersions `projClosedImmersion` commute with coefficient base change. -/
theorem projClosedImmersion_comp_projectiveSpaceBaseChangeMap {R S : Type u} [CommRing R]
    [CommRing S] [Algebra R S] {M : ℕ}
    (I : HomogeneousIdeal (MvPolynomial.homogeneousSubmodule (Fin (M + 1)) R)) :
    projClosedImmersion (mapHomogeneousIdeal S I) ≫ projectiveSpaceBaseChangeMap R S M =
      projBaseChangeMap S I ≫ projClosedImmersion I := by
  rw [projClosedImmersion, projectiveSpaceBaseChangeMap, projBaseChangeMap, projClosedImmersion]
  change Proj.map _ _ ≫ Proj.map _ _ = Proj.map _ _ ≫ Proj.map _ _
  rw [← Proj.map_comp, ← Proj.map_comp]
  refine Proj.map_congr (GradedRingHom.ext fun x ↦ ?_) _ _
  obtain ⟨p, rfl⟩ := Ideal.Quotient.mk_surjective x
  rw [GradedRingHom.comp_apply, GradedRingHom.comp_apply,
    quotientMapBaseChangeBot_mk, quotientMapBot_mk, quotientMapBot_mk, quotientMapBaseChange_mk]

/-- On the `k`-th standard chart `D₊(Z_k)`, `projectiveSpaceBaseChangeMap` acts as
`MvPolynomial.map (algebraMap R S)`. -/
theorem projectiveSpaceBaseChangeMap_appLE_chartRingEquiv (R S : Type u) [CommRing R] [CommRing S]
    [Algebra R S] (M : ℕ) (k : Fin (M + 1)) (p : MvPolynomial (Fin M) R) :
    (projectiveSpaceBaseChangeMap R S M).appLE (projectiveSpaceBasicOpen R M k)
        (projectiveSpaceBasicOpen S M k)
        (projectiveSpaceBaseChangeMap_preimage_basicOpen R S M k).ge
        (projectiveSpaceChartRingEquiv R M k p) =
      projectiveSpaceChartRingEquiv S M k (MvPolynomial.map (algebraMap R S) p) := by
  obtain ⟨m, q, hq, hqeq⟩ := Away.mk_surjective (botHom R M).quotientGrading
    ((botHom R M).mk_X_mem_quotientGrading k) ((projectiveSpaceAwayEquiv R M k).symm p)
  obtain ⟨r, hr, rfl⟩ := (TauCeti.GradedAlgebra.mem_quotientPiece_iff _ _).mp hq
  have hp_eq : p = TauCeti.dehomogenize k r := by
    have h1 := congrArg (projectiveSpaceAwayEquiv R M k) hqeq
    rw [AlgEquiv.apply_symm_apply, projectiveSpaceAwayEquiv_mk] at h1
    exact h1.symm
  have hrS : Ideal.Quotient.mk (botHom S M).toIdeal (MvPolynomial.map (algebraMap R S) r) ∈
      (botHom S M).quotientGrading (m • 1) := by
    rw [← quotientMapBaseChangeBot_mk R S M r]
    exact (quotientMapBaseChangeBot R S M).map_mem hq
  rw [projectiveSpaceChartRingEquiv_apply, ← hqeq, hp_eq, map_dehomogenize k r,
    projectiveSpaceChartRingEquiv_dehomogenize S M k hrS]
  have hXeq : quotientMapBaseChangeBot R S M
      (Ideal.Quotient.mk (botHom R M).toIdeal (MvPolynomial.X k)) =
      Ideal.Quotient.mk (botHom S M).toIdeal (MvPolynomial.X k) := by
    rw [quotientMapBaseChangeBot_mk, MvPolynomial.map_X]
  exact proj_map_appLE_awayToSection_mk (quotientMapBaseChangeBot R S M)
    (HomogeneousIdeal.irrelevant_le_map_of_isBaseChange (botHom R M).quotientGrading
      (quotientMapBaseChangeBot R S M) (quotientMapBaseChangeBot_algebraMap R S M)
      (isBaseChange_quotientMapBaseChangeBot R S M))
    ((botHom R M).mk_X_mem_quotientGrading k) hXeq ((botHom S M).mk_X_mem_quotientGrading k)
    (projectiveSpaceBaseChangeMap_preimage_basicOpen R S M k).ge hq
    (quotientMapBaseChangeBot_mk R S M r) hrS

private lemma map_mem_dehomogenize_mapHomogeneousIdeal {R S : Type u} [CommRing R] [CommRing S]
    [Algebra R S] {M : ℕ}
    (I : HomogeneousIdeal (MvPolynomial.homogeneousSubmodule (Fin (M + 1)) R))
    (k : Fin (M + 1)) {q : MvPolynomial (Fin M) R}
    (hq : q ∈ I.toIdeal.map (RingHomClass.toRingHom (TauCeti.dehomogenize (R := R) k))) :
    MvPolynomial.map (algebraMap R S) q ∈
      (mapHomogeneousIdeal S I).toIdeal.map
        (RingHomClass.toRingHom (TauCeti.dehomogenize (R := S) k)) := by
  have h1 : (I.toIdeal.map (RingHomClass.toRingHom (TauCeti.dehomogenize (R := R) k))).map
      (MvPolynomial.map (algebraMap R S)) =
      (I.toIdeal.map (MvPolynomial.map (algebraMap R S))).map
        (RingHomClass.toRingHom (TauCeti.dehomogenize (R := S) k)) := by
    rw [Ideal.map_map, Ideal.map_map]
    congr 1
    exact RingHom.ext fun t ↦ map_dehomogenize k t
  have hmem : MvPolynomial.map (algebraMap R S) q ∈
      (I.toIdeal.map (RingHomClass.toRingHom (TauCeti.dehomogenize (R := R) k))).map
        (MvPolynomial.map (algebraMap R S)) :=
    Ideal.mem_map_of_mem _ hq
  rw [h1] at hmem
  exact hmem

/-- On the `k`-th standard chart `D₊(X_k)`, `projBaseChangeMap S I` acts as the quotient map
induced by `MvPolynomial.map (algebraMap R S)`. -/
theorem projBaseChangeMap_appLE_chartRingEquiv {R S : Type u} [CommRing R] [CommRing S]
    [Algebra R S] {M : ℕ}
    (I : HomogeneousIdeal (MvPolynomial.homogeneousSubmodule (Fin (M + 1)) R))
    (k : Fin (M + 1)) (p : MvPolynomial (Fin M) R) :
    (projBaseChangeMap S I).appLE
        (Proj.basicOpen I.quotientGrading (Ideal.Quotient.mk I.toIdeal (MvPolynomial.X k)))
        (Proj.basicOpen (mapHomogeneousIdeal S I).quotientGrading
          (Ideal.Quotient.mk (mapHomogeneousIdeal S I).toIdeal (MvPolynomial.X k)))
        (projBaseChangeMap_preimage_basicOpen S I k).ge
        (projChartRingEquiv I k
          (Ideal.Quotient.mk
            (I.toIdeal.map (RingHomClass.toRingHom (TauCeti.dehomogenize (R := R) k))) p)) =
      projChartRingEquiv (mapHomogeneousIdeal S I) k
        (Ideal.Quotient.mk
          ((mapHomogeneousIdeal S I).toIdeal.map
            (RingHomClass.toRingHom (TauCeti.dehomogenize (R := S) k)))
          (MvPolynomial.map (algebraMap R S) p)) := by
  obtain ⟨m, q, hq, hqeq⟩ := Away.mk_surjective I.quotientGrading
    (I.mk_X_mem_quotientGrading k)
    ((I.awayEquivDehomogenize k).symm
      (Ideal.Quotient.mk
        (I.toIdeal.map (RingHomClass.toRingHom (TauCeti.dehomogenize (R := R) k))) p))
  obtain ⟨r, hr, rfl⟩ := (TauCeti.GradedAlgebra.mem_quotientPiece_iff _ _).mp hq
  have hp_eq : Ideal.Quotient.mk
        (I.toIdeal.map (RingHomClass.toRingHom (TauCeti.dehomogenize (R := R) k))) p =
      Ideal.Quotient.mk
        (I.toIdeal.map (RingHomClass.toRingHom (TauCeti.dehomogenize (R := R) k)))
        (TauCeti.dehomogenize k r) := by
    have h1 := congrArg (I.awayEquivDehomogenize k) hqeq
    rw [AlgEquiv.apply_symm_apply, HomogeneousIdeal.awayEquivDehomogenize_mk] at h1
    exact h1.symm
  have hmap_eq : Ideal.Quotient.mk
        ((mapHomogeneousIdeal S I).toIdeal.map
          (RingHomClass.toRingHom (TauCeti.dehomogenize (R := S) k)))
        (MvPolynomial.map (algebraMap R S) p) =
      Ideal.Quotient.mk
        ((mapHomogeneousIdeal S I).toIdeal.map
          (RingHomClass.toRingHom (TauCeti.dehomogenize (R := S) k)))
        (TauCeti.dehomogenize k (MvPolynomial.map (algebraMap R S) r)) := by
    rw [← map_dehomogenize k r]
    apply Ideal.Quotient.eq.mpr
    rw [← map_sub]
    exact map_mem_dehomogenize_mapHomogeneousIdeal I k (Ideal.Quotient.eq.mp hp_eq)
  have hrS : Ideal.Quotient.mk (mapHomogeneousIdeal S I).toIdeal
      (MvPolynomial.map (algebraMap R S) r) ∈
      (mapHomogeneousIdeal S I).quotientGrading (m • 1) :=
    TauCeti.GradedAlgebra.mk_mem_quotientPiece _ _
      ((MvPolynomial.mem_homogeneousSubmodule _ r).mp hr |>.map (algebraMap R S))
  have hXeq : quotientMapBaseChange S I (Ideal.Quotient.mk I.toIdeal (MvPolynomial.X k)) =
      Ideal.Quotient.mk (mapHomogeneousIdeal S I).toIdeal (MvPolynomial.X k) := by
    rw [quotientMapBaseChange_mk, MvPolynomial.map_X]
  have harg : projChartRingEquiv I k
      (Ideal.Quotient.mk
        (I.toIdeal.map (RingHomClass.toRingHom (TauCeti.dehomogenize (R := R) k))) p) =
      Proj.awayToSection I.quotientGrading (Ideal.Quotient.mk I.toIdeal (MvPolynomial.X k))
        (Away.mk I.quotientGrading (I.mk_X_mem_quotientGrading k) m _ hq) :=
    (projChartRingEquiv_apply I k _).trans
      (congrArg (Proj.awayToSection I.quotientGrading _) hqeq.symm)
  have hstep1 := congrArg
    ((projBaseChangeMap S I).appLE
      (Proj.basicOpen I.quotientGrading (Ideal.Quotient.mk I.toIdeal (MvPolynomial.X k)))
      (Proj.basicOpen (mapHomogeneousIdeal S I).quotientGrading
        (Ideal.Quotient.mk (mapHomogeneousIdeal S I).toIdeal (MvPolynomial.X k)))
      (projBaseChangeMap_preimage_basicOpen S I k).ge) harg
  have hstep2 := proj_map_appLE_awayToSection_mk (quotientMapBaseChange S I)
    (HomogeneousIdeal.irrelevant_le_map_of_isBaseChange I.quotientGrading
      (quotientMapBaseChange S I) (quotientMapBaseChange_algebraMap (S := S) I)
      (isBaseChange_quotientMapBaseChange (S := S) I))
    (I.mk_X_mem_quotientGrading k) hXeq ((mapHomogeneousIdeal S I).mk_X_mem_quotientGrading k)
    (projBaseChangeMap_preimage_basicOpen S I k).ge hq
    (quotientMapBaseChange_mk (S := S) I r) hrS
  have hstep3 := (projChartRingEquiv_dehomogenize (mapHomogeneousIdeal S I) k hrS).symm
  have hstep4 := congrArg (projChartRingEquiv (mapHomogeneousIdeal S I) k) hmap_eq.symm
  exact hstep1.trans (hstep2.trans (hstep3.trans hstep4))

/-- Pulling back `𝒪_{ℙ^M_R}(1)` along `projectiveSpaceBaseChangeMap R S M` yields
`𝒪_{ℙ^M_S}(1)`. -/
theorem pullback_projectiveSpaceBaseChangeMap_twistingOne (R S : Type u) [CommRing R] [CommRing S]
    [Algebra R S] (M : ℕ) :
    Nonempty (((InvertibleSheaf.pullback (projectiveSpaceBaseChangeMap R S M)).obj
      ((InvertibleSheaf.pullback
        (projSymmetricAlgebraIsoProjectiveSpace (Pi.basisFun R (Fin (M + 1)))).inv).obj
        ⟨Proj.twistingSheaf
          (TauCeti.SymmetricAlgebra.homogeneousSubmodule R (Fin (M + 1) → R)) 1,
          inferInstance⟩)) ≅
      (InvertibleSheaf.pullback
        (projSymmetricAlgebraIsoProjectiveSpace (Pi.basisFun S (Fin (M + 1)))).inv).obj
        ⟨Proj.twistingSheaf
          (TauCeti.SymmetricAlgebra.homogeneousSubmodule S (Fin (M + 1) → S)) 1,
          inferInstance⟩) := by
  let bR := Pi.basisFun R (Fin (M + 1))
  let bS := Pi.basisFun S (Fin (M + 1))
  let eR := projSymmetricAlgebraIsoProjectiveSpace bR
  let eS := projSymmetricAlgebraIsoProjectiveSpace bS
  let φR := quotientBotToSymmetricGradedHom bR
  let ψR := symmetricToQuotientBotGradedHom bR
  let φS := quotientBotToSymmetricGradedHom bS
  let ψS := symmetricToQuotientBotGradedHom bS
  have hψφR : Function.LeftInverse ψR φR := quotientBotGradedHom_leftInverse bR
  have hφψR : Function.RightInverse ψR φR := quotientBotGradedHom_rightInverse bR
  have hφψS : Function.RightInverse ψS φS := quotientBotGradedHom_rightInverse bS
  let qBC := quotientMapBaseChangeBot R S M
  let F := φS.comp (qBC.comp ψR)
  have hqBC := HomogeneousIdeal.irrelevant_le_map_of_isBaseChange (botHom R M).quotientGrading
    qBC (quotientMapBaseChangeBot_algebraMap R S M) (isBaseChange_quotientMapBaseChangeBot R S M)
  have hψR := HomogeneousIdeal.irrelevant_le_map_of_surjective ψR hψφR.surjective
  have hφS := HomogeneousIdeal.irrelevant_le_map_of_surjective φS hφψS.surjective
  have hF := HomogeneousIdeal.irrelevant_le_map_comp
    (HomogeneousIdeal.irrelevant_le_map_comp hψR hqBC) hφS
  have hcomp_grad : φS.comp qBC = F.comp φR := GradedRingHom.ext fun x ↦ by
    change φS (qBC x) = φS (qBC (ψR (φR x)))
    rw [hψφR x]
  have heR_hom : eR.hom = Proj.map φR
      (HomogeneousIdeal.irrelevant_le_map_of_surjective φR hφψR.surjective) :=
    Proj.mapIso_hom _ _ _ _
  have heS_hom : eS.hom = Proj.map φS hφS := Proj.mapIso_hom _ _ _ _
  have hπ_comm : eS.hom ≫ projectiveSpaceBaseChangeMap R S M = Proj.map F hF ≫ eR.hom := by
    rw [heS_hom, heR_hom, projectiveSpaceBaseChangeMap]
    change Proj.map φS hφS ≫ Proj.map qBC hqBC = Proj.map F hF ≫ Proj.map φR _
    rw [← Proj.map_comp, ← Proj.map_comp]
    exact Proj.map_congr hcomp_grad _ _
  have hπ_inv : projectiveSpaceBaseChangeMap R S M ≫ eR.inv = eS.inv ≫ Proj.map F hF := by
    rw [Iso.comp_inv_eq, Category.assoc, Iso.eq_inv_comp]
    exact hπ_comm
  have hisoF : IsIso (Proj.pullbackTwistingSheafMap F hF 1) :=
    TauCeti.SymmetricAlgebra.isIso_pullbackTwistingSheafMap F hF 1
  let symO1R : InvertibleSheaf
      (Proj (TauCeti.SymmetricAlgebra.homogeneousSubmodule R (Fin (M + 1) → R))) :=
    ⟨Proj.twistingSheaf _ 1, inferInstance⟩
  let symO1S : InvertibleSheaf
      (Proj (TauCeti.SymmetricAlgebra.homogeneousSubmodule S (Fin (M + 1) → S))) :=
    ⟨Proj.twistingSheaf _ 1, inferInstance⟩
  have htwist : LineBundleClass.pullback (Proj.map F hF) (LineBundleClass.mk symO1R) =
      LineBundleClass.mk symO1S := by
    rw [LineBundleClass.pullback_mk]
    exact LineBundleClass.mk_eq_mk_iff.mpr
      ⟨@asIso _ _ _ _ (Proj.pullbackTwistingSheafMap F hF 1) hisoF⟩
  have hclass : LineBundleClass.mk
      ((InvertibleSheaf.pullback (projectiveSpaceBaseChangeMap R S M)).obj
        ((InvertibleSheaf.pullback eR.inv).obj symO1R)) =
      LineBundleClass.mk ((InvertibleSheaf.pullback eS.inv).obj symO1S) := by
    rw [← LineBundleClass.pullback_mk, ← LineBundleClass.pullback_mk, ← LineBundleClass.pullback_mk,
      LineBundleClass.pullback_comp, hπ_inv, ← LineBundleClass.pullback_comp, htwist]
  obtain ⟨eObj⟩ := LineBundleClass.mk_eq_mk_iff.mp hclass
  exact ⟨ObjectProperty.isoMk _ eObj⟩

end ProjBaseChange

end AlgebraicGeometry

end
