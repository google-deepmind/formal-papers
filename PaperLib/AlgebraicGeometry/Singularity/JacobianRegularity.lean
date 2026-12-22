module

public import PaperLib.AlgebraicGeometry.Singularity.JacobianCotangent

import Mathlib.RingTheory.MvPolynomial.Ideal
import TauCeti.RingTheory.CohenMacaulay.Height
import TauCeti.RingTheory.Kaehler.Conormal
import TauCeti.RingTheory.KrullDimension.FiniteType
import TauCeti.RingTheory.LocalRing.Quotient
import TauCeti.RingTheory.RegularLocalRing.CohenMacaulay
import TauCeti.RingTheory.Smooth.Field

/-!
# Local Quotient Cotangent Additivity, Kunz's Jacobian Regularity Criterion, and Coordinate Primes

This module develops local-quotient cotangent dimension additivity and higher-multiplicity
irregularity obstructions, the closed-subscheme stalk equivalence
`𝒪_{Spec(R ⧸ J), p̄} ≃+* R_p ⧸ J R_p`, the localized Kähler-to-cotangent coordinate map
`MvPolynomial.localizedCotangentToCoord`, Kunz's four-way Jacobian regularity criterion (`List.TFAE`
over `[PerfectField K]`), Eisenbud's transcendence-degree identity, Jacobian row-syzygy rank bounds,
coordinate prime ideals `MvPolynomial.coordPrimeIdeal` with monomial column criteria and
active-column rank obstructions, plane-cusp vs coordinate-line witnesses, and the imperfect-field
counterexample proving the sharp converse characterization of `PerfectField`.

## Main declarations

- `IsLocalRing.idealCotangentSubmodule`, `IsLocalRing.finrank_cotangentSpace_quotient_add`,
  `IsRegularLocalRing.not_isRegularLocalRing_quotient_of_le_sq`,
  `Ideal.localizationQuotientAlgEquiv`, `AlgebraicGeometry.quotientSpecPoint`,
  `AlgebraicGeometry.quotientSpecStalkRingEquiv`,
  `AlgebraicGeometry.mem_regularLocus_quotientSpecPoint_iff`.
- `MvPolynomial.localizedKaehlerCoordEquiv`, `MvPolynomial.localizedCotangentToCoord`,
  `MvPolynomial.localizedCotangentToCoord_injective`,
  `MvPolynomial.map_localizedCotangentToCoord_eq_jacobianCotangentSubmodule`,
  `MvPolynomial.rank_jacobianMatrixOver_le_height`.
- `MvPolynomial.kunz_jacobian_regularity_tfae`,
  `MvPolynomial.isRegularLocalRing_quotient_localization_iff_rank_eq`,
  `MvPolynomial.regularLocus_affineZeroScheme_eq`, `MvPolynomial.IsLocallyGeneratedAtPrime`,
  `MvPolynomial.HasJacobianTrdegIdentity`, `MvPolynomial.trdeg_residueField_eq_sub_rank`,
  `MvPolynomial.sub_height_le_finrank_rowSyzygySubmodule`.
- `MvPolynomial.coordPrimeIdeal`, `MvPolynomial.jacobianCol_coordPrimeIdeal_ne_zero_iff`,
  `Matrix.rank_le_card_of_col_eq_zero`,
  `MvPolynomial.not_isRegularLocalRing_quotient_of_jacobianCols_subset`,
  `MvPolynomial.cuspPoly`, `MvPolynomial.origin_notMem_regularLocus_cusp`,
  `MvPolynomial.exists_regular_jacobianRank_zero_of_not_perfectField`,
  `MvPolynomial.perfectField_iff_forall_hasJacobianTrdegIdentity`.

## References

* Sabrina Alexandra Gaube, Bernd Schober, *Desingularization of generic symmetric and generic
  skew-symmetric determinantal singularities*, arXiv:2308.01460 (2023) (source licensed under CC
  BY 4.0).
-/

public section
open scoped TensorProduct nonZeroDivisors
open AlgebraicGeometry CategoryTheory IsLocalRing Matrix MvPolynomial TensorProduct

section LocalQuotientCotangentAndStalks
namespace IsLocalRing
section CotangentSubmodule
variable {A : Type*} [CommRing A] [IsLocalRing A]
/-- The ideal cotangent subspace `((I ⊓ 𝔪_A) + 𝔪_A^2) / 𝔪_A^2 ≤ CotangentSpace A` of an ideal `I`
in a local ring `A`, defined as the image of `I ⊓ 𝔪_A` under `IsLocalRing.toCotangentSpace A`. -/
@[expose] noncomputable def idealCotangentSubmodule (I : Ideal A) :
    Submodule (ResidueField A) (CotangentSpace A) :=
  (Submodule.comap (maximalIdeal A).subtype I).map (toCotangentSpace A)

/-- Definitional expansion of `IsLocalRing.idealCotangentSubmodule`. -/
theorem idealCotangentSubmodule_def (I : Ideal A) :
    idealCotangentSubmodule I =
      (Submodule.comap (maximalIdeal A).subtype I).map (toCotangentSpace A) := rfl

/-- Membership characterization for `IsLocalRing.idealCotangentSubmodule`: `v` lies in the
submodule iff it is the cotangent class of some `x ∈ maximalIdeal A` with `x.1 ∈ I`. -/
@[grind =] theorem mem_idealCotangentSubmodule_iff {I : Ideal A} {v : CotangentSpace A} :
    v ∈ idealCotangentSubmodule I ↔
      ∃ x : maximalIdeal A, x.val ∈ I ∧ (maximalIdeal A).toCotangent x = v := Iff.rfl

/-- `idealCotangentSubmodule I = ⊥` holds iff `I ⊓ maximalIdeal A ≤ maximalIdeal A ^ 2`. -/
theorem idealCotangentSubmodule_eq_bot_iff {I : Ideal A} :
    idealCotangentSubmodule I = ⊥ ↔ I ⊓ maximalIdeal A ≤ maximalIdeal A ^ 2 := by
  rw [eq_bot_iff]
  refine ⟨fun h x ⟨hxI, hxm⟩ ↦ ?_, fun h v hv ↦ ?_⟩
  · have hx0 : toCotangentSpace A ⟨x, hxm⟩ = 0 :=
      (Submodule.mem_bot (R := ResidueField A)).mp (h ⟨⟨x, hxm⟩, hxI, rfl⟩)
    rwa [toCotangentSpace_apply, Ideal.toCotangent_eq_zero] at hx0
  · obtain ⟨⟨x, hxm⟩, hxI, rfl⟩ := hv
    rw [Submodule.mem_bot, toCotangentSpace_apply, Ideal.toCotangent_eq_zero]
    exact h ⟨hxI, hxm⟩

/-- If `I ≤ maximalIdeal A`, then `A ⧸ I` is a local ring. -/
theorem isLocalRing_quotient_of_le_maximalIdeal {I : Ideal A} (hI : I ≤ maximalIdeal A) :
    IsLocalRing (A ⧸ I) :=
  TauCeti.isLocalRing_quotient (ne_top_of_le_ne_top (maximalIdeal.isMaximal A).ne_top hI)

/-- Canonical ring isomorphism `ResidueField A ≃+* ResidueField (A ⧸ I)` when `A ⧸ I` is local. -/
noncomputable def residueFieldQuotientRingEquiv (I : Ideal A) [IsLocalRing (A ⧸ I)] :
    ResidueField A ≃+* ResidueField (A ⧸ I) :=
  have : IsLocalHom (Ideal.Quotient.mk I) :=
    IsLocalHom.of_surjective (Ideal.Quotient.mk I) Ideal.Quotient.mk_surjective
  RingEquiv.ofBijective (ResidueField.map (Ideal.Quotient.mk I)) ⟨RingHom.injective _, fun y ↦ by
    obtain ⟨q, rfl⟩ := residue_surjective y
    obtain ⟨a, rfl⟩ := Ideal.Quotient.mk_surjective q
    exact ⟨residue A a, ResidueField.map_residue (Ideal.Quotient.mk I) a⟩⟩

/-- Action of `IsLocalRing.residueFieldQuotientRingEquiv I` on residue classes `residue A a`. -/
@[simp, grind =]
theorem residueFieldQuotientRingEquiv_residue (I : Ideal A) [IsLocalRing (A ⧸ I)] (a : A) :
    residueFieldQuotientRingEquiv I (residue A a) = residue (A ⧸ I) (Ideal.Quotient.mk I a) :=
  have : IsLocalHom (Ideal.Quotient.mk I) :=
    IsLocalHom.of_surjective (Ideal.Quotient.mk I) Ideal.Quotient.mk_surjective
  ResidueField.map_residue (Ideal.Quotient.mk I) a

/-- Cotangent dimension additivity for local quotients: over a Noetherian local ring `A` and ideal
`I ≤ maximalIdeal A`, `finrank κ(A ⧸ I) (CotangentSpace (A ⧸ I)) +
finrank κ(A) (idealCotangentSubmodule I) = finrank κ(A) (CotangentSpace A)`. -/
theorem finrank_cotangentSpace_quotient_add [IsNoetherianRing A] {I : Ideal A}
    (hI : I ≤ maximalIdeal A) [IsLocalRing (A ⧸ I)] :
    Module.finrank (ResidueField (A ⧸ I)) (CotangentSpace (A ⧸ I)) +
        Module.finrank (ResidueField A) (idealCotangentSubmodule I) =
      Module.finrank (ResidueField A) (CotangentSpace A) := by
  let eκ := residueFieldQuotientRingEquiv I
  have hmax : (maximalIdeal (A ⧸ I)).comap (Algebra.ofId A (A ⧸ I)) =
      RingHom.ker (algebraMap A (A ⧸ I)) ⊔ maximalIdeal A := by
    change (maximalIdeal (A ⧸ I)).comap (Ideal.Quotient.mk I) =
      RingHom.ker (Ideal.Quotient.mk I) ⊔ maximalIdeal A
    rw [← map_maximalIdeal_of_surjective (Ideal.Quotient.mk I) Ideal.Quotient.mk_surjective,
      Ideal.comap_map_of_surjective' _ Ideal.Quotient.mk_surjective, sup_comm]
  let fA : CotangentSpace A →ₗ[A] CotangentSpace (A ⧸ I) :=
    Ideal.mapCotangent (maximalIdeal A) (maximalIdeal (A ⧸ I)) (Algebra.ofId A (A ⧸ I))
      (le_of_le_of_eq le_sup_right hmax.symm)
  have hfA_surj : Function.Surjective fA :=
    Ideal.mapCotangent_surjective_of_comap_eq Ideal.Quotient.mk_surjective hmax
  have hfA_ker : LinearMap.ker fA = (idealCotangentSubmodule I).restrictScalars A := by
    rw [Ideal.mapCotangent_ker_of_surjective Ideal.Quotient.mk_surjective hmax]
    have hker : RingHom.ker (algebraMap A (A ⧸ I)) = I := by
      rw [Ideal.Quotient.algebraMap_eq, Ideal.mk_ker]
    rw [hker, inf_of_le_left hI]; rfl
  let qEquivA : (CotangentSpace A ⧸ idealCotangentSubmodule I) ≃ₗ[A] CotangentSpace (A ⧸ I) :=
    (Submodule.Quotient.restrictScalarsEquiv A (idealCotangentSubmodule I)).symm.trans
      ((Submodule.quotEquivOfEq _ _ hfA_ker.symm).trans (fA.quotKerEquivOfSurjective hfA_surj))
  have hsmul : ∀ (c : ResidueField A) (z : CotangentSpace A ⧸ idealCotangentSubmodule I),
      qEquivA (c • z) = eκ c • qEquivA z := by
    intro c z
    obtain ⟨a, rfl⟩ := residue_surjective c
    obtain ⟨m, rfl⟩ := Submodule.Quotient.mk_surjective _ z
    rw [residueFieldQuotientRingEquiv_residue, ← ResidueField.algebraMap_eq,
      ← ResidueField.algebraMap_eq, algebraMap_smul, algebraMap_smul,
      ← Ideal.Quotient.algebraMap_eq, algebraMap_smul]
    exact qEquivA.map_smul a (Submodule.Quotient.mk m)
  have hrk := lift_rank_eq_of_equiv_equiv eκ qEquivA.toAddEquiv eκ.bijective hsmul
  have hfr : Module.finrank (ResidueField A) (CotangentSpace A ⧸ idealCotangentSubmodule I) =
      Module.finrank (ResidueField (A ⧸ I)) (CotangentSpace (A ⧸ I)) := by
    rw [Module.finrank, Module.finrank, ← Cardinal.toNat_lift, hrk, Cardinal.toNat_lift]
  rw [← hfr]
  exact Submodule.finrank_quotient_add_finrank (idealCotangentSubmodule I)
end CotangentSubmodule
end IsLocalRing
/-- Higher-multiplicity irregularity obstruction: if `A` is a regular local ring and `⊥ < I`
satisfies `I ≤ maximalIdeal A ^ 2`, then `A ⧸ I` is not a regular local ring. -/
theorem IsRegularLocalRing.not_isRegularLocalRing_quotient_of_le_sq {A : Type*} [CommRing A]
    [IsRegularLocalRing A] {I : Ideal A} (hbot : ⊥ < I) (hsq : I ≤ maximalIdeal A ^ 2) :
    ¬ IsRegularLocalRing (A ⧸ I) := fun _ ↦ by
  obtain ⟨x, hxI, hxnot⟩ := Ideal.exists_mem_notMem_maximalIdeal_sq_of_quotient I hbot.ne'
  exact hxnot (hsq hxI)

section LocalizationQuotientAndStalk
namespace Ideal
variable {R : Type*} [CommRing R] (J p : Ideal R) [p.IsPrime]
/-- When `J ≤ p`, `R_p ⧸ J R_p` satisfies `IsLocalization (p.map (Quotient.mk J)).primeCompl`. -/
theorem isLocalization_quotient_map_atPrime [(p.map (Ideal.Quotient.mk J)).IsPrime] (hJp : J ≤ p) :
    IsLocalization (p.map (Ideal.Quotient.mk J)).primeCompl
      (Localization.AtPrime p ⧸ J.map (algebraMap R (Localization.AtPrime p))) := by
  have hp : (p.map (Ideal.Quotient.mk J)).comap (Ideal.Quotient.mk J) = p :=
    Ideal.comap_map_mk hJp
  have hsub : (p.map (Ideal.Quotient.mk J)).primeCompl =
      Algebra.algebraMapSubmonoid (R ⧸ J) p.primeCompl := by
    ext x
    rw [← (p.map (Ideal.Quotient.mk J)).map_primeCompl_comap_of_surjective
      (Ideal.Quotient.mk J) Ideal.Quotient.mk_surjective]
    simp [Algebra.algebraMapSubmonoid, Ideal.Quotient.algebraMap_eq, hp]
  rw [hsub]
  infer_instance

/-- Canonical `(R ⧸ J)`-algebra isomorphism
`Localization.AtPrime (p.map (Ideal.Quotient.mk J)) ≃ₐ[R ⧸ J] (R_p ⧸ J R_p)` for `J ≤ p`. -/
noncomputable def localizationQuotientAlgEquiv [(p.map (Ideal.Quotient.mk J)).IsPrime]
    (hJp : J ≤ p) :
    Localization.AtPrime (p.map (Ideal.Quotient.mk J)) ≃ₐ[R ⧸ J]
      (Localization.AtPrime p ⧸ J.map (algebraMap R (Localization.AtPrime p))) :=
  have := isLocalization_quotient_map_atPrime J p hJp
  IsLocalization.algEquiv (p.map (Ideal.Quotient.mk J)).primeCompl _ _

/-- Equivalence of `IsRegularLocalRing` between `(R ⧸ J)_{p ⧸ J}` and `R_p ⧸ J R_p` when `J ≤ p`. -/
theorem isRegularLocalRing_localization_quotient_iff [(p.map (Ideal.Quotient.mk J)).IsPrime]
    (hJp : J ≤ p) :
    IsRegularLocalRing (Localization.AtPrime (p.map (Ideal.Quotient.mk J))) ↔
      IsRegularLocalRing
        (Localization.AtPrime p ⧸ J.map (algebraMap R (Localization.AtPrime p))) :=
  let e := (localizationQuotientAlgEquiv J p hJp).toRingEquiv
  ⟨fun _ ↦ .of_ringEquiv e, fun _ ↦ .of_ringEquiv e.symm⟩
end Ideal
namespace AlgebraicGeometry
universe u
variable {R : Type u} [CommRing R] (J p : Ideal R) [p.IsPrime]
/-- The point `p̄ = ⟨p.map (Ideal.Quotient.mk J), _⟩ : Spec (.of (R ⧸ J))` associated to a prime
`p ≥ J`. -/
@[expose] def quotientSpecPoint (hJp : J ≤ p) : Spec (.of (R ⧸ J)) :=
  ⟨p.map (Ideal.Quotient.mk J), Ideal.isPrime_map_quotientMk_of_isPrime hJp⟩

/-- Definitional expansion of `AlgebraicGeometry.quotientSpecPoint`. -/
theorem quotientSpecPoint_def (hJp : J ≤ p) :
    quotientSpecPoint J p hJp =
      ⟨p.map (Ideal.Quotient.mk J), Ideal.isPrime_map_quotientMk_of_isPrime hJp⟩ := rfl

/-- The underlying prime ideal of `AlgebraicGeometry.quotientSpecPoint J p hJp` is
`p.map (Ideal.Quotient.mk J)`. -/
@[simp, grind =] theorem quotientSpecPoint_asIdeal (hJp : J ≤ p) :
    (quotientSpecPoint J p hJp).asIdeal = p.map (Ideal.Quotient.mk J) := rfl

/-- Applying the closed immersion `Spec (.of (R ⧸ J)) ⟶ Spec (.of R)` to `quotientSpecPoint J p hJp`
recovers `⟨p, ‹_›⟩`. -/
@[simp] theorem specMap_quotientMk_quotientSpecPoint (hJp : J ≤ p) :
    Spec.map (CommRingCat.ofHom (Ideal.Quotient.mk J)) (quotientSpecPoint J p hJp) =
      (⟨p, ‹_›⟩ : Spec (.of R)) := PrimeSpectrum.ext (Ideal.comap_map_mk hJp)

/-- Closed-subscheme stalk ring equivalence
`𝒪_{Spec(R ⧸ J), p̄} ≃+* Localization.AtPrime p ⧸ J.map (algebraMap R (Localization.AtPrime p))`. -/
noncomputable def quotientSpecStalkRingEquiv (hJp : J ≤ p) :
    (Spec (.of (R ⧸ J))).presheaf.stalk (quotientSpecPoint J p hJp) ≃+*
      (Localization.AtPrime p ⧸ J.map (algebraMap R (Localization.AtPrime p))) :=
  have : (p.map (Ideal.Quotient.mk J)).IsPrime := Ideal.isPrime_map_quotientMk_of_isPrime hJp
  (Spec.stalkIso (.of (R ⧸ J)) (quotientSpecPoint J p hJp)).commRingCatIsoToRingEquiv.trans
    (Ideal.localizationQuotientAlgEquiv J p hJp).toRingEquiv

/-- `quotientSpecPoint J p hJp` lies in `(Spec (.of (R ⧸ J))).regularLocus` if and only if
`Localization.AtPrime p ⧸ J.map (algebraMap R (Localization.AtPrime p))` is a regular local ring. -/
theorem mem_regularLocus_quotientSpecPoint_iff (hJp : J ≤ p) :
    quotientSpecPoint J p hJp ∈ (Spec (.of (R ⧸ J))).regularLocus ↔
      IsRegularLocalRing
        (Localization.AtPrime p ⧸ J.map (algebraMap R (Localization.AtPrime p))) := by
  rw [Scheme.mem_regularLocus]
  let e := quotientSpecStalkRingEquiv J p hJp
  exact ⟨fun _ ↦ .of_ringEquiv e, fun _ ↦ .of_ringEquiv e.symm⟩
end AlgebraicGeometry
end LocalizationQuotientAndStalk
end LocalQuotientCotangentAndStalks

section KunzJacobianRegularity
namespace MvPolynomial
section LocalizedKaehlerMap
variable {K σ ι : Type*} [CommRing K] (p : Ideal (MvPolynomial σ K)) [p.IsPrime]
private lemma ker_algebraMap_residueField_localization :
    RingHom.ker (algebraMap (Localization.AtPrime p) p.ResidueField) =
      maximalIdeal (Localization.AtPrime p) := by rw [ResidueField.algebraMap_eq, ker_residue]

private lemma algebraMap_residueField_localization_surjective :
    Function.Surjective (algebraMap (Localization.AtPrime p) p.ResidueField) := by
  rw [ResidueField.algebraMap_eq]; exact residue_surjective
variable [Fintype σ]
/-- Canonical `p.ResidueField`-linear isomorphism
`(p.ResidueField ⊗[Localization.AtPrime p] Ω[Localization.AtPrime p⁄K]) ≃ₗ[p.ResidueField]
(σ → p.ResidueField)` induced by étale localization of Kähler differentials and
`MvPolynomial.kaehlerBaseChangeEquiv`. -/
noncomputable def localizedKaehlerCoordEquiv :
    (p.ResidueField ⊗[Localization.AtPrime p] Ω[Localization.AtPrime p⁄K]) ≃ₗ[p.ResidueField]
      (σ → p.ResidueField) :=
  have : Algebra.FormallyEtale (MvPolynomial σ K) (Localization.AtPrime p) :=
    Algebra.FormallyEtale.of_isLocalization p.primeCompl
  (((KaehlerDifferential.tensorKaehlerEquivOfFormallyEtale K (MvPolynomial σ K)
      (Localization.AtPrime p)).symm.baseChange (Localization.AtPrime p) p.ResidueField _ _).trans
    (AlgebraTensorModule.cancelBaseChange (MvPolynomial σ K) (Localization.AtPrime p)
      p.ResidueField p.ResidueField Ω[MvPolynomial σ K⁄K])).trans
    (kaehlerBaseChangeEquiv p.ResidueField)

/-- Definitional expansion of `MvPolynomial.localizedKaehlerCoordEquiv`. -/
theorem localizedKaehlerCoordEquiv_def :
    localizedKaehlerCoordEquiv p =
      have : Algebra.FormallyEtale (MvPolynomial σ K) (Localization.AtPrime p) :=
        Algebra.FormallyEtale.of_isLocalization p.primeCompl
      (((KaehlerDifferential.tensorKaehlerEquivOfFormallyEtale K (MvPolynomial σ K)
          (Localization.AtPrime p)).symm.baseChange (Localization.AtPrime p)
            p.ResidueField _ _).trans
        (AlgebraTensorModule.cancelBaseChange (MvPolynomial σ K) (Localization.AtPrime p)
          p.ResidueField p.ResidueField Ω[MvPolynomial σ K⁄K])).trans
        (kaehlerBaseChangeEquiv p.ResidueField) := by
  rfl

/-- Action of `MvPolynomial.localizedKaehlerCoordEquiv p` on `1 ⊗ₜ D (algebraMap g)`: the `j`-th
coordinate is the image of `pderiv j g` in `p.ResidueField`. -/
@[simp, grind =]
theorem localizedKaehlerCoordEquiv_one_tmul_D_algebraMap (g : MvPolynomial σ K) (j : σ) :
    localizedKaehlerCoordEquiv p ((1 : p.ResidueField) ⊗ₜ[Localization.AtPrime p]
      KaehlerDifferential.D K (Localization.AtPrime p)
        (algebraMap (MvPolynomial σ K) (Localization.AtPrime p) g)) j =
      algebraMap (MvPolynomial σ K) p.ResidueField (pderiv j g) := by
  have : Algebra.FormallyEtale (MvPolynomial σ K) (Localization.AtPrime p) :=
    Algebra.FormallyEtale.of_isLocalization p.primeCompl
  rw [localizedKaehlerCoordEquiv_def, LinearEquiv.trans_apply, LinearEquiv.trans_apply,
    LinearEquiv.baseChange_tmul,
    KaehlerDifferential.tensorKaehlerEquivOfFormallyEtale_symm_D_algebraMap,
    AlgebraTensorModule.cancelBaseChange_tmul, one_smul, kaehlerBaseChangeEquiv_tmul_D, one_mul]

/-- The localized Kähler-to-cotangent coordinate map
`Θ_p : CotangentSpace (Localization.AtPrime p) →ₗ[p.ResidueField] (σ → p.ResidueField)`. -/
noncomputable def localizedCotangentToCoord :
    CotangentSpace (Localization.AtPrime p) →ₗ[p.ResidueField] (σ → p.ResidueField) :=
  (localizedKaehlerCoordEquiv p).toLinearMap ∘ₗ
    ((KaehlerDifferential.kerCotangentToTensor K (Localization.AtPrime p) p.ResidueField ∘ₗ
      (Ideal.Cotangent.equivOfEq _ _ (ker_algebraMap_residueField_localization p).symm).toLinearMap)
        |>.extendScalarsOfSurjective (algebraMap_residueField_localization_surjective p))

/-- Definitional expansion of `MvPolynomial.localizedCotangentToCoord`. -/
theorem localizedCotangentToCoord_def :
    localizedCotangentToCoord p =
      (localizedKaehlerCoordEquiv p).toLinearMap ∘ₗ
        ((KaehlerDifferential.kerCotangentToTensor K (Localization.AtPrime p) p.ResidueField ∘ₗ
          (Ideal.Cotangent.equivOfEq _ _
            (by rw [ResidueField.algebraMap_eq, ker_residue] :
              RingHom.ker (algebraMap (Localization.AtPrime p) p.ResidueField) =
                maximalIdeal (Localization.AtPrime p)).symm).toLinearMap)
            |>.extendScalarsOfSurjective
              (by rw [ResidueField.algebraMap_eq]; exact residue_surjective)) := by
  rfl

/-- Coordinate action of `MvPolynomial.localizedCotangentToCoord` on the cotangent class of
`algebraMap _ (Localization.AtPrime p) g` for `g ∈ p`. -/
@[simp, grind =]
theorem localizedCotangentToCoord_toCotangent (g : MvPolynomial σ K) (hg : g ∈ p) (j : σ) :
    localizedCotangentToCoord p ((maximalIdeal (Localization.AtPrime p)).toCotangent
      ⟨algebraMap (MvPolynomial σ K) (Localization.AtPrime p) g,
        (IsLocalization.AtPrime.to_map_mem_maximal_iff _ p g).mpr hg⟩) j =
      algebraMap (MvPolynomial σ K) p.ResidueField (pderiv j g) := by
  have hstep : localizedCotangentToCoord p ((maximalIdeal (Localization.AtPrime p)).toCotangent
      ⟨algebraMap (MvPolynomial σ K) (Localization.AtPrime p) g,
        (IsLocalization.AtPrime.to_map_mem_maximal_iff _ p g).mpr hg⟩) =
      localizedKaehlerCoordEquiv p
        (KaehlerDifferential.kerCotangentToTensor K (Localization.AtPrime p) p.ResidueField
          ((RingHom.ker (algebraMap (Localization.AtPrime p) p.ResidueField)).toCotangent
            ⟨algebraMap (MvPolynomial σ K) (Localization.AtPrime p) g, by
              rw [ker_algebraMap_residueField_localization]
              exact (IsLocalization.AtPrime.to_map_mem_maximal_iff _ p g).mpr hg⟩)) := rfl
  rw [hstep, KaehlerDifferential.kerCotangentToTensor_toCotangent]
  exact localizedKaehlerCoordEquiv_one_tmul_D_algebraMap p g j

/-- For any polynomial family `f : ι → MvPolynomial σ K` with `Ideal.span (Set.range f) ≤ p` and
ideal `J` locally generated by `f` at `p`, `localizedCotangentToCoord p` maps
`idealCotangentSubmodule (J.map algebraMap)` onto `jacobianCotangentSubmodule p.ResidueField f`. -/
theorem map_localizedCotangentToCoord_eq_jacobianCotangentSubmodule [Fintype ι]
    (f : ι → MvPolynomial σ K) {J : Ideal (MvPolynomial σ K)}
    (hfp : Ideal.span (Set.range f) ≤ p)
    (hgen : J.map (algebraMap (MvPolynomial σ K) (Localization.AtPrime p)) =
      (Ideal.span (Set.range f)).map (algebraMap (MvPolynomial σ K) (Localization.AtPrime p))) :
    (idealCotangentSubmodule
        (J.map (algebraMap (MvPolynomial σ K) (Localization.AtPrime p)))).map
      (localizedCotangentToCoord p) =
      jacobianCotangentSubmodule p.ResidueField f := by
  let A := Localization.AtPrime p
  have hspan_m : Ideal.span (algebraMap (MvPolynomial σ K) A '' Set.range f) ≤ maximalIdeal A := by
    rw [← Ideal.map_span]
    exact (Ideal.map_mono hfp).trans Localization.AtPrime.map_eq_maximalIdeal.le
  refine le_antisymm ?_ ?_
  · rintro _ ⟨_, ⟨⟨x, hxm⟩, hxJ, rfl⟩, rfl⟩
    have hx_sp : x ∈ Ideal.span (algebraMap (MvPolynomial σ K) A '' Set.range f) := by
      rwa [hgen, Ideal.map_span] at hxJ
    have hmem : ∀ y ∈ Ideal.span (algebraMap (MvPolynomial σ K) A '' Set.range f),
        ∀ hy : y ∈ maximalIdeal A,
        localizedCotangentToCoord p (toCotangentSpace A ⟨y, hy⟩) ∈
          jacobianCotangentSubmodule p.ResidueField f := by
      intro y hy
      refine Submodule.span_induction (p := fun y _ ↦ ∀ hy : y ∈ maximalIdeal A,
          localizedCotangentToCoord p (toCotangentSpace A ⟨y, hy⟩) ∈
            jacobianCotangentSubmodule p.ResidueField f)
        (fun y hy hym ↦ ?_) (fun _ ↦ ?_) (fun u v hu hv ihu ihv huv ↦ ?_)
        (fun a u hu ihu hau ↦ ?_) hy
      · rcases hy with ⟨_, ⟨i, rfl⟩, rfl⟩
        have hfi : f i ∈ p := hfp (Ideal.subset_span ⟨i, rfl⟩)
        have heq : localizedCotangentToCoord p (toCotangentSpace A ⟨_, hym⟩) =
            jacobianMatrixOver p.ResidueField f i := by
          ext j; exact localizedCotangentToCoord_toCotangent p (f i) hfi j
        rw [heq]; exact row_mem_jacobianCotangentSubmodule p.ResidueField f i
      · have h0 : (⟨0, ‹_›⟩ : maximalIdeal A) = 0 := rfl
        rw [h0, map_zero, map_zero]; exact Submodule.zero_mem _
      · have hu_m : u ∈ maximalIdeal A := hspan_m hu
        have hv_m : v ∈ maximalIdeal A := hspan_m hv
        have hadd : (⟨u + v, huv⟩ : maximalIdeal A) = ⟨u, hu_m⟩ + ⟨v, hv_m⟩ := rfl
        rw [hadd, map_add, map_add]
        exact Submodule.add_mem _ (ihu hu_m) (ihv hv_m)
      · have hu_m : u ∈ maximalIdeal A := hspan_m hu
        have hsm : (⟨a • u, hau⟩ : maximalIdeal A) = a • ⟨u, hu_m⟩ := rfl
        rw [hsm, (toCotangentSpace A).map_smulₛₗ, LinearMap.map_smul]
        exact Submodule.smul_mem _ _ (ihu hu_m)
    exact hmem x hx_sp hxm
  · rw [jacobianCotangentSubmodule_def, _root_.range_vecMulLinear, Submodule.span_le]
    rintro _ ⟨i, rfl⟩
    have hfi : f i ∈ p := hfp (Ideal.subset_span ⟨i, rfl⟩)
    have hfi_m : algebraMap (MvPolynomial σ K) A (f i) ∈ maximalIdeal A :=
      (IsLocalization.AtPrime.to_map_mem_maximal_iff A p (f i)).mpr hfi
    have hfi_J :
        algebraMap (MvPolynomial σ K) A (f i) ∈ J.map (algebraMap (MvPolynomial σ K) A) := by
      rw [hgen]; exact Ideal.mem_map_of_mem _ (Ideal.subset_span ⟨i, rfl⟩)
    refine ⟨toCotangentSpace A ⟨_, hfi_m⟩, ⟨⟨_, hfi_m⟩, hfi_J, rfl⟩, ?_⟩
    ext j; exact localizedCotangentToCoord_toCotangent p (f i) hfi j
end LocalizedKaehlerMap

section PerfectFieldKunz
private lemma height_add_ringKrullDim_quotient_of_isRegularLocalRing {A : Type*} [CommRing A]
    [IsRegularLocalRing A] {I : Ideal A} (hI : I ≠ ⊤) :
    (I.height : WithBot ℕ∞) + ringKrullDim (A ⧸ I) = ringKrullDim A := by
  refine le_antisymm (Ideal.height_add_ringKrullDim_quotient_le I) ?_
  have hcm : Module.IsCohenMacaulay A A := TauCeti.IsRegularLocalRing.isCohenMacaulay
  obtain ⟨P, hP⟩ := Ideal.nonempty_minimalPrimes hI
  have hfin : I.minimalPrimes.Finite := I.finite_minimalPrimes_of_isNoetherianRing
  obtain ⟨Q, hQ, hQmin⟩ := Set.Finite.exists_minimalFor Ideal.height I.minimalPrimes hfin ⟨P, hP⟩
  have : Q.IsPrime := hQ.1.1
  have hhtQ : I.height = Q.height := by
    rw [Ideal.height_eq_inf_minimalPrimes]
    exact le_antisymm (iInf₂_le Q hQ) (le_iInf₂ fun R hR ↦ not_lt.mp fun hlt ↦
      hlt.not_ge (hQmin hR hlt.le))
  have hdimQ : ringKrullDim (A ⧸ Q) ≤ ringKrullDim (A ⧸ I) :=
    ringKrullDim_le_of_surjective (Ideal.Quotient.factor hQ.1.2)
      (Ideal.Quotient.factor_surjective hQ.1.2)
  rw [← hcm.height_add_ringKrullDim_quotient Q, hhtQ]
  gcongr

private lemma height_map_localization_atPrime_ne_top {R : Type*} [CommRing R] [IsNoetherianRing R]
    {p J : Ideal R} [p.IsPrime] (hJp : J ≤ p) :
    (J.map (algebraMap R (Localization.AtPrime p))).height ≠ ⊤ := by
  have := IsLocalization.isNoetherianRing p.primeCompl (Localization.AtPrime p) inferInstance
  have hle : J.map (algebraMap R (Localization.AtPrime p)) ≤
      maximalIdeal (Localization.AtPrime p) :=
    (Ideal.map_mono hJp).trans Localization.AtPrime.map_eq_maximalIdeal.le
  exact (Ideal.height_lt_top (ne_top_of_le_ne_top (maximalIdeal.isMaximal _).ne_top hle)).ne
variable {K σ m : Type*} [Field K] [PerfectField K]
/-- Over a perfect field `K`, `MvPolynomial.localizedCotangentToCoord p` is injective for every
prime ideal `p` of `MvPolynomial σ K` on a finite variable set `σ`. -/
theorem localizedCotangentToCoord_injective [Fintype σ] (p : Ideal (MvPolynomial σ K))
    [p.IsPrime] : Function.Injective (localizedCotangentToCoord p) := by
  have hinj := KaehlerDifferential.kerCotangentToTensor_injective_of_formallySmooth (R := K)
    (P := Localization.AtPrime p) (S := p.ResidueField)
    (algebraMap_residueField_localization_surjective p)
  exact (localizedKaehlerCoordEquiv p).injective.comp
    (hinj.comp (Ideal.Cotangent.equivOfEq _ _ _).injective)

/-- Over a perfect field `K`, if `f : m → MvPolynomial σ K` locally generates `J` at `p`, then
`finrank p.ResidueField (idealCotangentSubmodule (J R_p))` equals
`(jacobianMatrixOver p.ResidueField f).rank`. -/
theorem finrank_idealCotangentSubmodule_eq_rank_jacobianMatrixOver [Finite σ] [Finite m]
    (p : Ideal (MvPolynomial σ K)) [p.IsPrime] (f : m → MvPolynomial σ K)
    {J : Ideal (MvPolynomial σ K)} (hfp : Ideal.span (Set.range f) ≤ p)
    (hgen : J.map (algebraMap (MvPolynomial σ K) (Localization.AtPrime p)) =
      (Ideal.span (Set.range f)).map (algebraMap (MvPolynomial σ K) (Localization.AtPrime p))) :
    Module.finrank p.ResidueField
        (idealCotangentSubmodule
          (J.map (algebraMap (MvPolynomial σ K) (Localization.AtPrime p)))) =
      (jacobianMatrixOver p.ResidueField f).rank := by
  cases nonempty_fintype σ
  cases nonempty_fintype m
  let S := idealCotangentSubmodule (J.map (algebraMap (MvPolynomial σ K) (Localization.AtPrime p)))
  let e : S ≃ₗ[p.ResidueField] S.map (localizedCotangentToCoord p) :=
    LinearEquiv.ofInjective ((localizedCotangentToCoord p).comp S.subtype)
      ((localizedCotangentToCoord_injective p).comp Subtype.val_injective) |>.trans
      (LinearEquiv.ofEq _ _ (by rw [LinearMap.range_comp, Submodule.range_subtype]))
  rw [e.finrank_eq, map_localizedCotangentToCoord_eq_jacobianCotangentSubmodule p f hfp hgen,
    jacobianCotangentSubmodule_eq_range_transpose_mulVecLin, Matrix.finrank_range_mulVecLin,
    Matrix.rank_transpose]

private lemma quotient_localization_dim_data [Finite σ] [Finite m]
    (p : Ideal (MvPolynomial σ K)) [p.IsPrime] (f : m → MvPolynomial σ K)
    {J : Ideal (MvPolynomial σ K)} (hfp : Ideal.span (Set.range f) ≤ p) (hJp : J ≤ p)
    (hgen : J.map (algebraMap (MvPolynomial σ K) (Localization.AtPrime p)) =
      (Ideal.span (Set.range f)).map (algebraMap (MvPolynomial σ K) (Localization.AtPrime p))) :
    let JA := J.map (algebraMap (MvPolynomial σ K) (Localization.AtPrime p))
    let hJA : JA ≤ maximalIdeal (Localization.AtPrime p) :=
      (Ideal.map_mono hJp).trans Localization.AtPrime.map_eq_maximalIdeal.le
    have : IsLocalRing (Localization.AtPrime p ⧸ JA) := isLocalRing_quotient_of_le_maximalIdeal hJA
    ∃ dB hJ_n : ℕ,
      ringKrullDim (Localization.AtPrime p ⧸ JA) = dB ∧
      JA.height = hJ_n ∧
      dB ≤ Module.finrank (ResidueField (Localization.AtPrime p ⧸ JA))
        (CotangentSpace (Localization.AtPrime p ⧸ JA)) ∧
      Module.finrank (ResidueField (Localization.AtPrime p ⧸ JA))
        (CotangentSpace (Localization.AtPrime p ⧸ JA)) +
        (jacobianMatrixOver p.ResidueField f).rank = hJ_n + dB := by
  let A := Localization.AtPrime p
  let JA := J.map (algebraMap (MvPolynomial σ K) A)
  have hJA_le : JA ≤ maximalIdeal A :=
    (Ideal.map_mono hJp).trans Localization.AtPrime.map_eq_maximalIdeal.le
  have : IsLocalRing (A ⧸ JA) := isLocalRing_quotient_of_le_maximalIdeal hJA_le
  have : IsNoetherianRing (A ⧸ JA) := Ideal.Quotient.isNoetherianRing JA
  have : IsRegularLocalRing A := IsRegularRing.isRegularLocalRing_localization p
  have hcot_add := finrank_cotangentSpace_quotient_add hJA_le
  rw [finrank_idealCotangentSubmodule_eq_rank_jacobianMatrixOver p f hfp hgen] at hcot_add
  have hA_reg : (Module.finrank (ResidueField A) (CotangentSpace A) : WithBot ℕ∞) =
      ringKrullDim A := (IsRegularLocalRing.iff_finrank_cotangentSpace A).mp inferInstance
  have hcat := height_add_ringKrullDim_quotient_of_isRegularLocalRing
    (ne_top_of_le_ne_top (maximalIdeal.isMaximal A).ne_top hJA_le)
  have hB_le : ringKrullDim (A ⧸ JA) ≤
      (Module.finrank (ResidueField (A ⧸ JA)) (CotangentSpace (A ⧸ JA)) : WithBot ℕ∞) := by
    rw [← spanFinrank_maximalIdeal_eq_finrank_cotangentSpace_of_fg
      (maximalIdeal (A ⧸ JA)).fg_of_isNoetherianRing]
    exact ringKrullDim_le_spanFinrank_maximalIdeal (A ⧸ JA)
  obtain ⟨dB, hdB⟩ : ∃ dB : ℕ, ringKrullDim (A ⧸ JA) = dB := by
    have hlt : ringKrullDim (A ⧸ JA) < ⊤ :=
      lt_of_le_of_lt hB_le (WithBot.coe_lt_coe.mpr (ENat.natCast_lt_top _))
    obtain ⟨d, hd⟩ := WithBot.ne_bot_iff_exists.mp
      (ne_bot_of_le_ne_bot (by simp) (ringKrullDim_nonneg_of_nontrivial (R := A ⧸ JA)))
    obtain ⟨n, rfl⟩ := ENat.ne_top_iff_exists.mp (WithBot.coe_lt_coe.mp (hd ▸ hlt)).ne
    exact ⟨n, hd.symm⟩
  obtain ⟨hp_n, hhp_n⟩ := ENat.ne_top_iff_exists.mp (Ideal.height_ne_top_of_isPrime (I := p))
  obtain ⟨hJ_n, hhJ_n⟩ := ENat.ne_top_iff_exists.mp (height_map_localization_atPrime_ne_top hJp)
  have hdimA : ringKrullDim A = (hp_n : ℕ) := by
    rw [IsLocalization.AtPrime.ringKrullDim_eq_height p A, ← hhp_n]; rfl
  rw [hdimA] at hA_reg hcat
  rw [← hhJ_n, hdB] at hcat
  rw [hdB] at hB_le
  norm_cast at hA_reg hcat hB_le
  exact ⟨dB, hJ_n, hdB, hhJ_n.symm, hB_le, by rw [hcot_add, hA_reg, ← hcat]⟩

/-- Universal Jacobian rank bound over a perfect field `K`: for any `f : m → MvPolynomial σ K`
locally generating `J ≤ p` at `p`,
`((jacobianMatrixOver p.ResidueField f).rank : ℕ∞) ≤ (J.map algebraMap).height`. -/
theorem rank_jacobianMatrixOver_le_height [Finite σ] [Finite m]
    (p : Ideal (MvPolynomial σ K)) [p.IsPrime] (f : m → MvPolynomial σ K)
    {J : Ideal (MvPolynomial σ K)} (hfp : Ideal.span (Set.range f) ≤ p) (hJp : J ≤ p)
    (hgen : J.map (algebraMap (MvPolynomial σ K) (Localization.AtPrime p)) =
      (Ideal.span (Set.range f)).map (algebraMap (MvPolynomial σ K) (Localization.AtPrime p))) :
    ((jacobianMatrixOver p.ResidueField f).rank : ℕ∞) ≤
      (J.map (algebraMap (MvPolynomial σ K) (Localization.AtPrime p))).height := by
  obtain ⟨dB, hJ_n, -, hhJ, hle, hsum⟩ := quotient_localization_dim_data p f hfp hJp hgen
  rw [hhJ]; norm_cast; omega

/-- Kunz's local Jacobian regularity equivalence over `[PerfectField K]`: `R_p ⧸ J R_p` is a
regular local ring if and only if
`((jacobianMatrixOver p.ResidueField f).rank : ℕ∞) = (J R_p).height`. -/
theorem isRegularLocalRing_quotient_localization_iff_rank_eq [Finite σ] [Finite m]
    (p : Ideal (MvPolynomial σ K)) [p.IsPrime] (f : m → MvPolynomial σ K)
    {J : Ideal (MvPolynomial σ K)} (hfp : Ideal.span (Set.range f) ≤ p) (hJp : J ≤ p)
    (hgen : J.map (algebraMap (MvPolynomial σ K) (Localization.AtPrime p)) =
      (Ideal.span (Set.range f)).map (algebraMap (MvPolynomial σ K) (Localization.AtPrime p))) :
    IsRegularLocalRing
        (Localization.AtPrime p ⧸ J.map (algebraMap (MvPolynomial σ K) (Localization.AtPrime p))) ↔
      ((jacobianMatrixOver p.ResidueField f).rank : ℕ∞) =
        (J.map (algebraMap (MvPolynomial σ K) (Localization.AtPrime p))).height := by
  let JA := J.map (algebraMap (MvPolynomial σ K) (Localization.AtPrime p))
  have hJA : JA ≤ maximalIdeal (Localization.AtPrime p) :=
    (Ideal.map_mono hJp).trans Localization.AtPrime.map_eq_maximalIdeal.le
  have : IsLocalRing (Localization.AtPrime p ⧸ JA) := isLocalRing_quotient_of_le_maximalIdeal hJA
  have : IsNoetherianRing (Localization.AtPrime p ⧸ JA) := Ideal.Quotient.isNoetherianRing JA
  obtain ⟨dB, hJ_n, hdB, hhJ, hle, hsum⟩ := quotient_localization_dim_data p f hfp hJp hgen
  rw [IsRegularLocalRing.iff_finrank_cotangentSpace, hdB, hhJ]
  norm_cast; omega

/-- **Kunz's Jacobian Regularity Criterion** (`List.TFAE`): over a perfect field `K` on a finite
variable set `σ`, for any prime `p` of `R = MvPolynomial σ K` and family `f : m → R` locally
generating `J ≤ p` at `p`, the following four conditions are equivalent:
1. `Localization.AtPrime (p.map (Ideal.Quotient.mk J))` is a regular local ring;
2. `Localization.AtPrime p ⧸ J.map (algebraMap R (Localization.AtPrime p))` is a regular local ring;
3. `quotientSpecPoint J p hJp ∈ (Spec (.of (R ⧸ J))).regularLocus`;
4. `((jacobianMatrixOver p.ResidueField f).rank : ℕ∞) = (J R_p).height`. -/
theorem kunz_jacobian_regularity_tfae [Finite σ] [Finite m]
    (p : Ideal (MvPolynomial σ K)) [p.IsPrime] {J : Ideal (MvPolynomial σ K)}
    [(p.map (Ideal.Quotient.mk J)).IsPrime] (f : m → MvPolynomial σ K)
    (hfp : Ideal.span (Set.range f) ≤ p) (hJp : J ≤ p)
    (hgen : J.map (algebraMap (MvPolynomial σ K) (Localization.AtPrime p)) =
      (Ideal.span (Set.range f)).map (algebraMap (MvPolynomial σ K) (Localization.AtPrime p))) :
    [IsRegularLocalRing (Localization.AtPrime (p.map (Ideal.Quotient.mk J))),
      IsRegularLocalRing
        (Localization.AtPrime p ⧸ J.map (algebraMap (MvPolynomial σ K) (Localization.AtPrime p))),
      quotientSpecPoint J p hJp ∈ (Spec (.of (MvPolynomial σ K ⧸ J))).regularLocus,
      ((jacobianMatrixOver p.ResidueField f).rank : ℕ∞) =
        (J.map (algebraMap (MvPolynomial σ K) (Localization.AtPrime p))).height].TFAE := by
  tfae_have 1 ↔ 2 := Ideal.isRegularLocalRing_localization_quotient_iff J p hJp
  tfae_have 3 ↔ 2 := mem_regularLocus_quotientSpecPoint_iff J p hJp
  tfae_have 2 ↔ 4 := isRegularLocalRing_quotient_localization_iff_rank_eq p f hfp hJp hgen
  tfae_finish

/-- Explicit Jacobian description of `(affineZeroScheme f).regularLocus` over `[PerfectField K]`. -/
theorem regularLocus_affineZeroScheme_eq [Finite σ] [Finite m] (f : m → MvPolynomial σ K) :
    (affineZeroScheme f).regularLocus =
      {z : affineZeroScheme f |
        let p : PrimeSpectrum (MvPolynomial σ K) := affineZeroSchemeι f z
        ((jacobianMatrixOver p.asIdeal.ResidueField f).rank : ℕ∞) =
          ((Ideal.span (Set.range f)).map
            (algebraMap (MvPolynomial σ K) (Localization.AtPrime p.asIdeal))).height} := by
  ext z
  let J := Ideal.span (Set.range f)
  let p : PrimeSpectrum (MvPolynomial σ K) := affineZeroSchemeι f z
  have hJp : J ≤ p.asIdeal := by
    intro x hx
    change Ideal.Quotient.mk J x ∈ z.asIdeal
    rw [Ideal.Quotient.eq_zero_iff_mem.mpr hx]
    exact z.asIdeal.zero_mem
  have hz_eq : (z : Spec (.of (MvPolynomial σ K ⧸ J))) = quotientSpecPoint J p.asIdeal hJp :=
    PrimeSpectrum.ext (Ideal.map_comap_of_surjective _ Ideal.Quotient.mk_surjective z.asIdeal).symm
  have h1 : (z : Spec (.of (MvPolynomial σ K ⧸ J))) ∈
      (Spec (.of (MvPolynomial σ K ⧸ J))).regularLocus ↔
      IsRegularLocalRing (Localization.AtPrime p.asIdeal ⧸
        J.map (algebraMap (MvPolynomial σ K) (Localization.AtPrime p.asIdeal))) := by
    rw [hz_eq]; exact mem_regularLocus_quotientSpecPoint_iff J p.asIdeal hJp
  exact h1.trans (isRegularLocalRing_quotient_localization_iff_rank_eq p.asIdeal f hJp hJp rfl)
end PerfectFieldKunz

section TranscendenceDegreeAndSyzygyBounds
/-- A polynomial family `f : ι → MvPolynomial σ K` *locally generates* a prime ideal `P` at `P` if
`Ideal.span (Set.range f) ≤ P` and its extension to `Localization.AtPrime P` equals
`maximalIdeal (Localization.AtPrime P)`. -/
@[expose] def IsLocallyGeneratedAtPrime {K σ ι : Type*} [CommRing K] (f : ι → MvPolynomial σ K)
    (P : Ideal (MvPolynomial σ K)) [P.IsPrime] : Prop :=
  Ideal.span (Set.range f) ≤ P ∧
    (Ideal.span (Set.range f)).map (algebraMap (MvPolynomial σ K) (Localization.AtPrime P)) =
      maximalIdeal (Localization.AtPrime P)

/-- Definitional characterization of `MvPolynomial.IsLocallyGeneratedAtPrime`. -/
@[grind =]
theorem isLocallyGeneratedAtPrime_iff {K σ ι : Type*} [CommRing K] (f : ι → MvPolynomial σ K)
    (P : Ideal (MvPolynomial σ K)) [P.IsPrime] :
    IsLocallyGeneratedAtPrime f P ↔
      Ideal.span (Set.range f) ≤ P ∧
        (Ideal.span (Set.range f)).map (algebraMap (MvPolynomial σ K) (Localization.AtPrime P)) =
          maximalIdeal (Localization.AtPrime P) := Iff.rfl

/-- The pair `(f, P)` satisfies *Eisenbud's Jacobian transcendence-degree identity* if `f` locally
generates `P` at `P` and `Algebra.trdeg K P.ResidueField = card σ - rank(J_{κ(P)}(f))`. -/
@[expose] def HasJacobianTrdegIdentity {K σ ι : Type*} [CommRing K] [Fintype σ]
    (f : ι → MvPolynomial σ K) (P : Ideal (MvPolynomial σ K)) [P.IsPrime] : Prop :=
  IsLocallyGeneratedAtPrime f P ∧
    Algebra.trdeg K P.ResidueField =
      ((Fintype.card σ - (jacobianMatrixOver P.ResidueField f).rank : ℕ) : Cardinal)

/-- Definitional characterization of `MvPolynomial.HasJacobianTrdegIdentity`. -/
@[grind =]
theorem hasJacobianTrdegIdentity_iff {K σ ι : Type*} [CommRing K] [Fintype σ]
    (f : ι → MvPolynomial σ K) (P : Ideal (MvPolynomial σ K)) [P.IsPrime] :
    HasJacobianTrdegIdentity f P ↔
      IsLocallyGeneratedAtPrime f P ∧
        Algebra.trdeg K P.ResidueField =
          ((Fintype.card σ - (jacobianMatrixOver P.ResidueField f).rank : ℕ) : Cardinal) := Iff.rfl

/-- **Eisenbud's Jacobian Transcendence-Degree Identity**: over a perfect field `K` and finite `σ`,
if `f : m → MvPolynomial σ K` locally generates `p` at `p`, then
`Algebra.trdeg K p.ResidueField = Fintype.card σ - (jacobianMatrixOver p.ResidueField f).rank`. -/
theorem trdeg_residueField_eq_sub_rank {K σ m : Type*} [Field K] [PerfectField K] [Fintype σ]
    [Finite m] {p : Ideal (MvPolynomial σ K)} [p.IsPrime] {f : m → MvPolynomial σ K}
    (hgen : IsLocallyGeneratedAtPrime f p) :
    Algebra.trdeg K p.ResidueField =
      ((Fintype.card σ - (jacobianMatrixOver p.ResidueField f).rank : ℕ) : Cardinal) := by
  have hp_max : p.map (algebraMap (MvPolynomial σ K) (Localization.AtPrime p)) =
      maximalIdeal (Localization.AtPrime p) := Localization.AtPrime.map_eq_maximalIdeal
  let : Field (Localization.AtPrime p ⧸ maximalIdeal (Localization.AtPrime p)) :=
    Ideal.Quotient.field _
  have hreg : IsRegularLocalRing
      (Localization.AtPrime p ⧸ p.map (algebraMap (MvPolynomial σ K) (Localization.AtPrime p))) :=
    .of_ringEquiv (Ideal.quotEquivOfEq hp_max.symm)
  have hrk : ((jacobianMatrixOver p.ResidueField f).rank : ℕ∞) =
      (p.map (algebraMap (MvPolynomial σ K) (Localization.AtPrime p))).height :=
    (isRegularLocalRing_quotient_localization_iff_rank_eq p f hgen.1 le_rfl
      (hp_max.trans hgen.2.symm)).mp hreg
  have hht_eq : (p.map (algebraMap (MvPolynomial σ K) (Localization.AtPrime p))).height =
      p.height := by
    rw [hp_max, ← WithBot.coe_inj, ← IsLocalization.AtPrime.ringKrullDim_eq_height p
      (Localization.AtPrime p), IsLocalRing.maximalIdeal_height_eq_ringKrullDim]
  rw [hht_eq] at hrk
  have hsum := Ideal.height_add_ringKrullDim_quotient_of_finiteType K p
  rw [Ideal.ringKrullDim_quotient_eq_toNat_trdeg_residueField K p,
    MvPolynomial.ringKrullDim_of_isNoetherianRing_of_finite, ringKrullDim_eq_zero_of_field,
    zero_add, Nat.card_eq_fintype_card, ← hrk] at hsum
  have : FaithfulSMul (MvPolynomial σ K ⧸ p) p.ResidueField :=
    (faithfulSMul_iff_algebraMap_injective _ _).mpr
      (Ideal.injective_algebraMap_quotient_residueField p)
  have := IsLocalization.isAlgebraic p.ResidueField (nonZeroDivisors (MvPolynomial σ K ⧸ p))
  have htr_eq := lift_trdeg_add_eq K (MvPolynomial σ K ⧸ p) p.ResidueField
  rw [trdeg_eq_zero (R := MvPolynomial σ K ⧸ p) (A := p.ResidueField),
    Cardinal.lift_zero, add_zero] at htr_eq
  have hfin : Algebra.trdeg K p.ResidueField < Cardinal.aleph0 :=
    Cardinal.lift_lt_aleph0.mp (htr_eq ▸ Cardinal.lift_lt_aleph0.mpr trdeg_lt_aleph0_of_finiteType)
  have hnat : (Algebra.trdeg K p.ResidueField).toNat =
      Fintype.card σ - (jacobianMatrixOver p.ResidueField f).rank := by
    norm_cast at hsum; omega
  rw [← hnat, Cardinal.cast_toNat_of_lt_aleph0 hfin]

/-- Over `[PerfectField K]`, any `f` locally generating `p` satisfies `HasJacobianTrdegIdentity`. -/
theorem HasJacobianTrdegIdentity.of_perfectField {K σ m : Type*} [Field K] [PerfectField K]
    [Fintype σ] [Finite m] {p : Ideal (MvPolynomial σ K)} [p.IsPrime] {f : m → MvPolynomial σ K}
    (hgen : IsLocallyGeneratedAtPrime f p) : HasJacobianTrdegIdentity f p :=
  ⟨hgen, trdeg_residueField_eq_sub_rank hgen⟩

/-- Jacobian row-syzygy rank lower bound over a perfect field `K`: if `f : m → MvPolynomial σ K`
locally generates `J ≤ p` at `p`, then `Fintype.card m - (J R_p).height.toNat` is at most the
`(MvPolynomial σ K ⧸ p)`-finrank of `(jacobianMatrixOver _ f).rowSyzygySubmodule`. -/
theorem sub_height_le_finrank_rowSyzygySubmodule {K σ m : Type*} [Field K] [PerfectField K]
    [Finite σ] [Fintype m] (p : Ideal (MvPolynomial σ K)) [p.IsPrime]
    (f : m → MvPolynomial σ K) {J : Ideal (MvPolynomial σ K)}
    (hfp : Ideal.span (Set.range f) ≤ p) (hJp : J ≤ p)
    (hgen : J.map (algebraMap (MvPolynomial σ K) (Localization.AtPrime p)) =
      (Ideal.span (Set.range f)).map (algebraMap (MvPolynomial σ K) (Localization.AtPrime p))) :
    Fintype.card m -
        (J.map (algebraMap (MvPolynomial σ K) (Localization.AtPrime p))).height.toNat ≤
      Module.finrank (MvPolynomial σ K ⧸ p)
        (jacobianMatrixOver (MvPolynomial σ K ⧸ p) f).rowSyzygySubmodule := by
  let D := MvPolynomial σ K ⧸ p
  have hmap : (jacobianMatrixOver D f).map (algebraMap D p.ResidueField) =
      jacobianMatrixOver p.ResidueField f := map_jacobianMatrixOver f
  have hbound := rank_jacobianMatrixOver_le_height p f hfp hJp hgen
  obtain ⟨c, hc⟩ := ENat.ne_top_iff_exists.mp (height_map_localization_atPrime_ne_top hJp)
  rw [← hc] at hbound ⊢
  rw [ENat.toNat_natCast]
  have hle : ((jacobianMatrixOver D f).map (algebraMap D p.ResidueField)).rank ≤ c :=
    hmap.symm ▸ Nat.cast_le.mp hbound
  exact (jacobianMatrixOver D f).sub_le_finrank_rowSyzygySubmodule_of_rank_le p.ResidueField hle
end TranscendenceDegreeAndSyzygyBounds
end MvPolynomial
end KunzJacobianRegularity

section CoordinatePrimesAndImperfectWitness
namespace MvPolynomial
section CoordPrimeIdeal
variable (K : Type*) [CommRing K] {σ : Type*} (S : Set σ)
/-- The *coordinate ideal* `𝔓_S = Ideal.span (X '' S)` in `MvPolynomial σ K` associated to a subset
`S : Set σ`. -/
@[expose] noncomputable def coordPrimeIdeal : Ideal (MvPolynomial σ K) := Ideal.span (X '' S)

/-- Definitional expansion of `MvPolynomial.coordPrimeIdeal`. -/
theorem coordPrimeIdeal_def : coordPrimeIdeal K S = Ideal.span (X '' S) := rfl

/-- Monomial coefficient criterion for `MvPolynomial.coordPrimeIdeal`: `F ∈ coordPrimeIdeal K S`
if and only if `F.coeff m = 0` for every multi-index `m` vanishing on `S`. -/
theorem mem_coordPrimeIdeal_iff_coeff {F : MvPolynomial σ K} :
    F ∈ coordPrimeIdeal K S ↔ ∀ m : σ →₀ ℕ, (∀ j ∈ S, m j = 0) → F.coeff m = 0 := by
  rw [coordPrimeIdeal_def, mem_ideal_span_X_image]
  refine ⟨fun h m hm ↦ ?_, fun h m hm ↦ ?_⟩
  · by_contra hc
    obtain ⟨j, hj, hmj⟩ := h m (mem_support_iff.mpr hc)
    exact hmj (hm j hj)
  · by_contra! hall
    exact mem_support_iff.mp hm (h m hall)

/-- `coordPrimeIdeal K S` equals the kernel of `killCompl` onto `{j : σ // j ∉ S}`. -/
theorem ker_killCompl_eq_coordPrimeIdeal :
    RingHom.ker (killCompl (R := K) (Subtype.val_injective (p := (· ∉ S)))).toRingHom =
      coordPrimeIdeal K S := by
  classical
  let ι : {j : σ // j ∉ S} → σ := Subtype.val
  have hι : Function.Injective ι := Subtype.val_injective
  ext F
  rw [RingHom.mem_ker, AlgHom.toRingHom_eq_coe, AlgHom.coe_toRingHom,
    mem_coordPrimeIdeal_iff_coeff]
  constructor
  · intro h0 m hm
    have hsub : ↑m.support ⊆ Set.range ι := fun j hj ↦
      ⟨⟨j, fun hjS ↦ Finsupp.mem_support_iff.mp hj (hm j hjS)⟩, rfl⟩
    let s : {j : σ // j ∉ S} →₀ ℕ := m.comapDomain ι hι.injOn
    have hms : s.mapDomain ι = m := Finsupp.mapDomain_comapDomain ι hι m hsub
    have hc := coeff_killCompl (p := F) (hf := hι) (s := s)
    simp only [h0, hms, AddMonoidAlgebra.coeff_zero, zero_apply] at hc
    exact hc.symm
  · intro hm
    ext s
    rw [coeff_killCompl, AddMonoidAlgebra.coeff_zero, zero_apply]
    exact hm _ fun j hjS ↦
      Finsupp.mapDomain_of_notMem_range s j (by rintro ⟨⟨k, hk⟩, rfl⟩; exact hk hjS)

/-- Over an integral domain `K`, `coordPrimeIdeal K S` is a prime ideal. -/
instance instIsPrimeCoordPrimeIdeal [IsDomain K] : (coordPrimeIdeal K S).IsPrime := by
  rw [← ker_killCompl_eq_coordPrimeIdeal K S]
  exact RingHom.ker_isPrime _

/-- Over a field `k` and finite variable set `σ`, `coordPrimeIdeal k S` has height
`Nat.card {j : σ // j ∈ S}`. -/
theorem height_coordPrimeIdeal {k : Type*} [Field k] [Finite σ] :
    (coordPrimeIdeal k S).height = Nat.card {j : σ // j ∈ S} := by
  classical
  cases nonempty_fintype σ
  let P := coordPrimeIdeal k S
  let ι : {j : σ // j ∉ S} → σ := Subtype.val
  let φ := killCompl (R := k) (Subtype.val_injective (p := (· ∉ S)))
  have hr : Function.RightInverse (rename ι) φ := killCompl_rename_app Subtype.val_injective
  let e : (MvPolynomial σ k ⧸ P) ≃ₐ[k] MvPolynomial {j : σ // j ∉ S} k :=
    AlgEquiv.ofAlgHom
      (Ideal.Quotient.liftₐ P φ fun p hp ↦ by
        rw [show P = coordPrimeIdeal k S from rfl, ← ker_killCompl_eq_coordPrimeIdeal k S] at hp
        exact hp)
      ((Ideal.Quotient.mkₐ k P).comp (rename ι))
      (AlgHom.ext fun q ↦ hr q)
      (Ideal.Quotient.algHom_ext _ <| AlgHom.ext fun p ↦ by
        change Ideal.Quotient.mk P (rename ι (φ p)) = Ideal.Quotient.mk P p
        refine Ideal.Quotient.eq.mpr ?_
        rw [show P = coordPrimeIdeal k S from rfl, ← ker_killCompl_eq_coordPrimeIdeal k S,
          RingHom.mem_ker, AlgHom.toRingHom_eq_coe, AlgHom.coe_toRingHom, map_sub, hr (φ p),
          sub_self])
  have hdim_quot : ringKrullDim (MvPolynomial σ k ⧸ P) = Fintype.card {j : σ // j ∉ S} := by
    rw [ringKrullDim_eq_of_ringEquiv e.toRingEquiv,
      MvPolynomial.ringKrullDim_of_isNoetherianRing_of_finite, ringKrullDim_eq_zero_of_field,
      zero_add, Nat.card_eq_fintype_card]
  have hsum := Ideal.height_add_ringKrullDim_quotient_of_finiteType k P
  rw [MvPolynomial.ringKrullDim_of_isNoetherianRing_of_finite, ringKrullDim_eq_zero_of_field,
    zero_add, Nat.card_eq_fintype_card, hdim_quot] at hsum
  obtain ⟨h, hh⟩ := ENat.ne_top_iff_exists.mp (Ideal.height_ne_top_of_isPrime (I := P))
  rw [← hh] at hsum ⊢
  rw [Nat.card_eq_fintype_card]
  have hcompl := Fintype.card_subtype_compl (fun j : σ ↦ j ∈ S)
  have hle := Fintype.card_subtype_le (fun j : σ ↦ j ∈ S)
  norm_cast at hsum ⊢
  omega
end CoordPrimeIdeal

section CoordPrimeColumns
private theorem pderiv_notMem_coordPrimeIdeal_iff_of_mem {K σ : Type*} [CommRing K] {S : Set σ}
    {ζ : σ} (hζ : ζ ∈ S) (F : MvPolynomial σ K) :
    pderiv ζ F ∉ coordPrimeIdeal K S ↔
      ∃ u : σ →₀ ℕ, (∀ j ∈ S, u j = 0) ∧ F.coeff (u + Finsupp.single ζ 1) ≠ 0 := by
  classical
  rw [mem_coordPrimeIdeal_iff_coeff]
  push Not
  refine exists_congr fun u ↦ and_congr_right fun hu ↦ ?_
  rw [coeff_pderiv, hu ζ hζ, Nat.cast_zero, zero_add, mul_one]

private theorem pderiv_mem_coordPrimeIdeal_of_notMem {K σ : Type*} [CommRing K] {S : Set σ}
    {ζ : σ} (hζ : ζ ∉ S) {F : MvPolynomial σ K} (hF : F ∈ coordPrimeIdeal K S) :
    pderiv ζ F ∈ coordPrimeIdeal K S := by
  classical
  rw [mem_coordPrimeIdeal_iff_coeff] at hF ⊢
  intro u hu
  have hu' : ∀ j ∈ S, ((u + Finsupp.single ζ 1 : σ →₀ ℕ) j) = 0 := fun j hj ↦ by
    have hne : j ≠ ζ := fun h ↦ hζ (h ▸ hj)
    simp [hu j hj, hne]
  rw [coeff_pderiv, hF _ hu', zero_mul]

/-- Nonzero Jacobian column criterion modulo `MvPolynomial.coordPrimeIdeal`: over an integral
domain `K`, if `Ideal.span (Set.range f) ≤ coordPrimeIdeal K S`, then the `ζ`-column of
`jacobianMatrixOver (coordPrimeIdeal K S).ResidueField f` is nonzero if and only if `ζ ∈ S` and
some `f i` has a nonzero monomial `X_ζ X^u` with `u` vanishing on `S`. -/
theorem jacobianCol_coordPrimeIdeal_ne_zero_iff {K σ ι : Type*} [CommRing K] [IsDomain K]
    {S : Set σ} {f : ι → MvPolynomial σ K}
    (hf : Ideal.span (Set.range f) ≤ coordPrimeIdeal K S) (ζ : σ) :
    (fun i ↦ jacobianMatrixOver (coordPrimeIdeal K S).ResidueField f i ζ) ≠ 0 ↔
      ζ ∈ S ∧ ∃ i : ι, ∃ u : σ →₀ ℕ,
        (∀ j ∈ S, u j = 0) ∧ (f i).coeff (u + Finsupp.single ζ 1) ≠ 0 := by
  let P := coordPrimeIdeal K S
  have hcol : (fun i ↦ jacobianMatrixOver P.ResidueField f i ζ) ≠ 0 ↔
      ∃ i : ι, pderiv ζ (f i) ∉ P := by
    rw [ne_eq, funext_iff, not_forall]
    exact exists_congr fun i ↦ by rw [jacobianMatrixOver_apply, Pi.zero_apply,
      Ideal.algebraMap_residueField_eq_zero]
  refine hcol.trans ?_
  by_cases hζ : ζ ∈ S
  · simp only [hζ, true_and]
    exact exists_congr fun i ↦ pderiv_notMem_coordPrimeIdeal_iff_of_mem hζ (f i)
  · simp only [hζ, false_and, iff_false, not_exists, not_not]
    exact fun i ↦ pderiv_mem_coordPrimeIdeal_of_notMem hζ (hf (Ideal.subset_span ⟨i, rfl⟩))
end CoordPrimeColumns
end MvPolynomial
/-- Active-column rank bound: over a field `L` with finite index sets `m, σ`, if all columns of
`M : Matrix m σ L` outside `T : Finset σ` vanish, then `M.rank ≤ T.card`. -/
theorem Matrix.rank_le_card_of_col_eq_zero {L m σ : Type*} [Field L] [Finite m] [Finite σ]
    (M : Matrix m σ L) (T : Finset σ) (hT : ∀ ζ ∉ T, ∀ i : m, M i ζ = 0) :
    M.rank ≤ T.card := by
  cases nonempty_fintype m
  rw [← Matrix.rank_transpose, ← Matrix.finrank_range_mulVecLin]
  let proj : (σ → L) →ₗ[L] (T → L) :=
    { toFun := fun w j ↦ w j.val, map_add' := fun _ _ ↦ rfl, map_smul' := fun _ _ ↦ rfl }
  have hinj : Function.Injective (proj.comp (LinearMap.range M.transpose.mulVecLin).subtype) := by
    rintro ⟨w, v, rfl⟩ ⟨w', v', rfl⟩ h_eq
    apply Subtype.ext; ext ζ
    by_cases hζ : ζ ∈ T
    · exact congrFun h_eq ⟨ζ, hζ⟩
    · simp [Matrix.vecMul, dotProduct, hT ζ hζ]
  simpa [Module.finrank_pi] using LinearMap.finrank_le_finrank_of_injective hinj
namespace MvPolynomial
/-- Active-column irregularity obstruction over `[PerfectField K]`: if all nonzero columns of
`jacobianMatrixOver p.ResidueField f` lie in `T : Finset σ` with `T.card < (J R_p).height`, then
`R_p ⧸ J R_p` is not a regular local ring. -/
theorem not_isRegularLocalRing_quotient_of_jacobianCols_subset {K σ m : Type*} [Field K]
    [PerfectField K] [Finite σ] [Finite m] (p : Ideal (MvPolynomial σ K)) [p.IsPrime]
    (f : m → MvPolynomial σ K) {J : Ideal (MvPolynomial σ K)}
    (hfp : Ideal.span (Set.range f) ≤ p) (hJp : J ≤ p)
    (hgen : J.map (algebraMap (MvPolynomial σ K) (Localization.AtPrime p)) =
      (Ideal.span (Set.range f)).map (algebraMap (MvPolynomial σ K) (Localization.AtPrime p)))
    (T : Finset σ)
    (hcols : ∀ ζ ∉ T, ∀ i : m, jacobianMatrixOver p.ResidueField f i ζ = 0)
    (hcard : (T.card : ℕ∞) <
      (J.map (algebraMap (MvPolynomial σ K) (Localization.AtPrime p))).height) :
    ¬ IsRegularLocalRing
        (Localization.AtPrime p ⧸
          J.map (algebraMap (MvPolynomial σ K) (Localization.AtPrime p))) := by
  have hle : ((jacobianMatrixOver p.ResidueField f).rank : ℕ∞) ≤ T.card :=
    Nat.cast_le.mpr (Matrix.rank_le_card_of_col_eq_zero _ T hcols)
  exact mt (isRegularLocalRing_quotient_localization_iff_rank_eq p f hfp hJp hgen).mp
    (lt_of_le_of_lt hle hcard).ne

section CuspAndImperfectWitnesses
universe u
/-- The plane-cusp polynomial `X 1 ^ 2 - X 0 ^ 3 : MvPolynomial (Fin 2) K`. -/
@[expose] noncomputable def cuspPoly (K : Type u) [CommRing K] : MvPolynomial (Fin 2) K :=
  X 1 ^ 2 - X 0 ^ 3

/-- Definitional expansion of `MvPolynomial.cuspPoly`. -/
theorem cuspPoly_def (K : Type u) [CommRing K] :
    cuspPoly K = (X 1 ^ 2 - X 0 ^ 3 : MvPolynomial (Fin 2) K) := rfl

/-- The ideal spanned by `cuspPoly K` is contained in `pointVanishingIdeal 0`. -/
theorem span_cuspPoly_le_origin (K : Type u) [Field K] :
    Ideal.span (Set.range fun _ : Fin 1 ↦ cuspPoly K) ≤ pointVanishingIdeal (0 : Fin 2 → K) := by
  rw [Ideal.span_le]; rintro _ ⟨_, rfl⟩; simp [cuspPoly_def]

/-- Over any field `K` (including imperfect fields), the origin of the plane cusp
`affineZeroScheme (fun _ : Fin 1 ↦ cuspPoly K)` lies outside `Scheme.regularLocus`. -/
theorem origin_notMem_regularLocus_cusp (K : Type u) [Field K] :
    quotientSpecPoint (Ideal.span (Set.range fun _ : Fin 1 ↦ cuspPoly K))
        (pointVanishingIdeal (0 : Fin 2 → K)) (span_cuspPoly_le_origin K) ∉
      (affineZeroScheme (fun _ : Fin 1 ↦ cuspPoly K)).regularLocus := by
  change quotientSpecPoint _ _ _ ∉ (Spec (.of _)).regularLocus
  rw [mem_regularLocus_quotientSpecPoint_iff]
  let m0 := pointVanishingIdeal (0 : Fin 2 → K)
  let A := Localization.AtPrime m0
  have : IsRegularLocalRing A := IsRegularRing.isRegularLocalRing_localization m0
  have hcusp_ne0 : cuspPoly K ≠ 0 := fun h0 ↦ by
    simpa [cuspPoly_def] using congrArg (eval ![0, 1]) h0
  have hgA_ne0 : algebraMap (MvPolynomial (Fin 2) K) A (cuspPoly K) ≠ 0 := fun hg0 ↦
    hcusp_ne0 (IsLocalization.injective A m0.primeCompl_le_nonZeroDivisors
      (hg0.trans (map_zero _).symm))
  have hbot : ⊥ < (Ideal.span (Set.range fun _ : Fin 1 ↦ cuspPoly K)).map
      (algebraMap (MvPolynomial (Fin 2) K) A) :=
    bot_lt_iff_ne_bot.mpr fun h0 ↦ hgA_ne0 <| Ideal.mem_bot.mp <|
      h0 ▸ Ideal.mem_map_of_mem _ (Ideal.subset_span ⟨0, rfl⟩)
  have hmem_sq : cuspPoly K ∈ m0 ^ 2 := by
    have hX0 : (X 0 : MvPolynomial (Fin 2) K) ∈ m0 := by simp [m0]
    have hX1 : (X 1 : MvPolynomial (Fin 2) K) ∈ m0 := by simp [m0]
    have h2 : (X 1 : MvPolynomial (Fin 2) K) ^ 2 = X 1 * X 1 := sq _
    have h3 : (X 0 : MvPolynomial (Fin 2) K) ^ 3 = X 0 * (X 0 * X 0) := by ring
    rw [cuspPoly_def, h2, h3, sq]
    exact sub_mem (Ideal.mul_mem_mul hX1 hX1) (Ideal.mul_mem_left _ _ (Ideal.mul_mem_mul hX0 hX0))
  have hsq : (Ideal.span (Set.range fun _ : Fin 1 ↦ cuspPoly K)).map
      (algebraMap (MvPolynomial (Fin 2) K) A) ≤ maximalIdeal A ^ 2 := by
    rw [Ideal.map_le_iff_le_comap, Ideal.span_le]
    rintro _ ⟨_, rfl⟩
    change algebraMap (MvPolynomial (Fin 2) K) A (cuspPoly K) ∈ maximalIdeal A ^ 2
    rw [← Localization.AtPrime.map_eq_maximalIdeal, ← Ideal.map_pow]
    exact Ideal.mem_map_of_mem _ hmem_sq
  exact IsRegularLocalRing.not_isRegularLocalRing_quotient_of_le_sq hbot hsq

/-- Over any field `K`, the origin of the coordinate line
`affineZeroScheme (fun _ : Fin 1 ↦ (X 0 : MvPolynomial (Fin 2) K))` belongs to
`Scheme.regularLocus`. -/
theorem origin_mem_regularLocus_coordLine (K : Type u) [Field K] :
    quotientSpecPoint (Ideal.span (Set.range fun _ : Fin 1 ↦ (X 0 : MvPolynomial (Fin 2) K)))
        (pointVanishingIdeal (0 : Fin 2 → K))
        (by rw [Ideal.span_le]; rintro _ ⟨_, rfl⟩; simp) ∈
      (affineZeroScheme (fun _ : Fin 1 ↦ (X 0 : MvPolynomial (Fin 2) K))).regularLocus := by
  rw [regularLocus_affineZeroScheme_coordHyperplane K 1]
  exact Set.mem_univ _

private theorem height_map_span_singleton_localization_eq_one {K σ : Type*} [Field K] [Finite σ]
    (p : Ideal (MvPolynomial σ K)) [p.IsPrime] (f : Fin 1 → MvPolynomial σ K)
    (hmem : f 0 ∈ p) (hne0 : f 0 ≠ 0) :
    ((Ideal.span (Set.range f)).map
      (algebraMap (MvPolynomial σ K) (Localization.AtPrime p))).height = 1 := by
  let A := Localization.AtPrime p
  let gA : A := algebraMap (MvPolynomial σ K) A (f 0)
  have hrange : Set.range f = {f 0} := by ext y; simp [eq_comm]
  have hmap : (Ideal.span (Set.range f)).map (algebraMap (MvPolynomial σ K) A) =
      Ideal.span {gA} := by
    rw [hrange, Ideal.map_span, Set.image_singleton]
  have hgA_ne0 : gA ≠ 0 := fun hg0 ↦
    hne0 (IsLocalization.injective A p.primeCompl_le_nonZeroDivisors (hg0.trans (map_zero _).symm))
  have hgA_not_unit : ¬ IsUnit gA := by
    rw [← mem_nonunits_iff, ← mem_maximalIdeal]
    exact (IsLocalization.AtPrime.to_map_mem_maximal_iff A p _).mpr hmem
  rw [hmap]
  exact Ideal.height_span_singleton_eq_one_of_mem_nonZeroDivisors
    (mem_nonZeroDivisors_of_ne_zero hgA_ne0) hgA_not_unit

/-- Imperfect-field counterexample to Kunz's converse: if `¬ PerfectField K`, there exist a prime
`q`, an element `a : K` with `∀ b, b ^ q ≠ a`, and `f = fun _ : Fin 1 ↦ X 0 ^ q - C a` in
`MvPolynomial (Fin 1) K` cutting out a maximal ideal `P = Ideal.span (Set.range f)` such that
`K[X_0]_P ⧸ P K[X_0]_P` is regular local and `affineZeroScheme f` is a regular scheme with
localized height `1`, yet `(jacobianMatrixOver P.ResidueField f).rank = 0` and
`¬ HasJacobianTrdegIdentity f P`. -/
theorem exists_regular_jacobianRank_zero_of_not_perfectField {K : Type u} [Field K]
    (himp : ¬ PerfectField K) :
    ∃ (q : ℕ) (a : K) (P : Ideal (MvPolynomial (Fin 1) K)) (_ : P.IsPrime),
      let f : Fin 1 → MvPolynomial (Fin 1) K := fun _ ↦ X 0 ^ q - C a
      q.Prime ∧ (∀ b : K, b ^ q ≠ a) ∧ P.IsMaximal ∧ P = Ideal.span (Set.range f) ∧
        IsLocallyGeneratedAtPrime f P ∧
        IsRegularLocalRing
          (Localization.AtPrime P ⧸
            P.map (algebraMap (MvPolynomial (Fin 1) K) (Localization.AtPrime P))) ∧
        TauCeti.AlgebraicGeometry.IsRegular (affineZeroScheme f) ∧
        (P.map (algebraMap (MvPolynomial (Fin 1) K) (Localization.AtPrime P))).height = 1 ∧
        (jacobianMatrixOver P.ResidueField f).rank = 0 ∧
        ¬ HasJacobianTrdegIdentity f P := by
  obtain ⟨q, hchar⟩ := ExpChar.exists K
  rcases hchar with _ | hprime
  · have : CharZero K := charZero_of_expChar_one' K
    exact (himp PerfectField.ofCharZero).elim
  · have : Fact q.Prime := ⟨hprime⟩
    have hnot_surj : ¬ Function.Surjective (frobenius K q) := fun hsurj ↦ by
      have : PerfectRing K q := PerfectRing.ofSurjective K q hsurj
      exact himp (PerfectRing.toPerfectField K q)
    obtain ⟨a, ha⟩ : ∃ a : K, ∀ b : K, b ^ q ≠ a := by
      by_contra! hall; exact hnot_surj fun y ↦ hall y
    have hirr : Irreducible (Polynomial.X ^ q - Polynomial.C a) :=
      irreducible_X_pow_sub_C_of_prime hprime ha
    let e := MvPolynomial.uniqueAlgEquiv K (Fin 1)
    let f : Fin 1 → MvPolynomial (Fin 1) K := fun _ ↦ X 0 ^ q - C a
    have hef : e (f 0) = Polynomial.X ^ q - Polynomial.C a := by simp [e, f]
    have hmax_uni :
        (Ideal.span ({Polynomial.X ^ q - Polynomial.C a} : Set (Polynomial K))).IsMaximal :=
      PrincipalIdealRing.isMaximal_of_irreducible hirr
    let P : Ideal (MvPolynomial (Fin 1) K) := Ideal.span (Set.range f)
    have hP_singleton : P = Ideal.span {f 0} := congrArg Ideal.span (Set.range_const (ι := Fin 1))
    have hP_comap : P = (Ideal.span {Polynomial.X ^ q - Polynomial.C a}).comap e.toRingHom := by
      rw [hP_singleton, ← hef]; ext x; simp [Ideal.mem_span_singleton, map_dvd_iff]
    have hP_max : P.IsMaximal := by
      rw [hP_comap]; exact Ideal.comap_isMaximal_of_surjective e.toRingHom e.surjective
    have : P.IsPrime := hP_max.isPrime
    have hmap_max : P.map (algebraMap (MvPolynomial (Fin 1) K) (Localization.AtPrime P)) =
        maximalIdeal (Localization.AtPrime P) := Localization.AtPrime.map_eq_maximalIdeal
    let : Field (Localization.AtPrime P ⧸ maximalIdeal (Localization.AtPrime P)) :=
      Ideal.Quotient.field _
    have hreg : IsRegularLocalRing
        (Localization.AtPrime P ⧸
          P.map (algebraMap (MvPolynomial (Fin 1) K) (Localization.AtPrime P))) :=
      .of_ringEquiv (Ideal.quotEquivOfEq hmap_max.symm)
    let : Field (MvPolynomial (Fin 1) K ⧸ P) := Ideal.Quotient.field P
    have hreg_sch : TauCeti.AlgebraicGeometry.IsRegular (affineZeroScheme f) := by
      change TauCeti.AlgebraicGeometry.IsRegular (Spec (.of (MvPolynomial (Fin 1) K ⧸ P)))
      infer_instance
    have hf0_ne0 : f 0 ≠ 0 := fun h0 ↦ hirr.ne_zero (by rw [← hef, h0, map_zero])
    have hht_loc :
        (P.map (algebraMap (MvPolynomial (Fin 1) K) (Localization.AtPrime P))).height = 1 :=
      height_map_span_singleton_localization_eq_one P f (Ideal.subset_span ⟨0, rfl⟩) hf0_ne0
    have hpderiv0 : pderiv 0 (f 0) = 0 := by simp [f, pderiv_X, CharP.cast_eq_zero]
    have hmat0 : jacobianMatrixOver P.ResidueField f = 0 := by
      ext i j; fin_cases i; fin_cases j
      exact (congrArg (algebraMap _ P.ResidueField) hpderiv0).trans (map_zero _)
    have hrank0 : (jacobianMatrixOver P.ResidueField f).rank = 0 := by simp [hmat0]
    have hnot_tr : ¬ HasJacobianTrdegIdentity f P := fun htr ↦ by
      have hdim0 : ringKrullDim (MvPolynomial (Fin 1) K ⧸ P) = 0 :=
        ringKrullDim_eq_zero_of_field (MvPolynomial (Fin 1) K ⧸ P)
      rw [Ideal.ringKrullDim_quotient_eq_toNat_trdeg_residueField K P, htr.2, hrank0,
        Fintype.card_fin] at hdim0
      norm_cast at hdim0
    exact ⟨q, a, P, hP_max.isPrime, hprime, ha, hP_max, rfl, ⟨le_rfl, hmap_max⟩, hreg, hreg_sch,
      hht_loc, hrank0, hnot_tr⟩

/-- Sharp converse characterization of `PerfectField`: a field `K` is perfect if and only if every
locally generated prime ideal in finitely many variables over `K` satisfies
`MvPolynomial.HasJacobianTrdegIdentity`. -/
theorem perfectField_iff_forall_hasJacobianTrdegIdentity {K : Type u} [Field K] :
    PerfectField K ↔
      ∀ {n r : ℕ} (f : Fin r → MvPolynomial (Fin n) K) (P : Ideal (MvPolynomial (Fin n) K))
        [P.IsPrime], IsLocallyGeneratedAtPrime f P → HasJacobianTrdegIdentity f P := by
  refine ⟨fun _ _ _ _ _ _ hgen ↦ HasJacobianTrdegIdentity.of_perfectField hgen, fun H ↦ ?_⟩
  by_contra himp
  obtain ⟨q, a, P, _, -, -, -, -, hgen, -, -, -, -, hnot⟩ :=
    exists_regular_jacobianRank_zero_of_not_perfectField himp
  exact hnot (H (fun _ : Fin 1 ↦ X 0 ^ q - C a) P hgen)
end CuspAndImperfectWitnesses
end MvPolynomial
end CoordinatePrimesAndImperfectWitness
