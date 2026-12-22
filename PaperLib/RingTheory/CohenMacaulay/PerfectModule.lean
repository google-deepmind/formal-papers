module

public import PaperLib.RingTheory.CohenMacaulay.Permanence.Basic
public import PaperLib.RingTheory.CohenMacaulay.Unmixed.Defs
public import Mathlib.Algebra.Category.ModuleCat.Localization
public import Mathlib.Algebra.Category.ModuleCat.ProjectiveDimension

import PaperLib.RingTheory.CohenMacaulay.Permanence.Constructions
import PaperLib.RingTheory.CohenMacaulay.Unmixed.Macaulay
import PaperLib.RingTheory.CohenMacaulay.Unmixed.Witness
import PaperLib.RingTheory.Depth.Grade
import Mathlib.RingTheory.KrullDimension.Polynomial
import TauCeti.Algebra.Homology.Ext.Equivalence
import TauCeti.RingTheory.Depth.AuslanderBuchsbaum
import TauCeti.RingTheory.KrullDimension.Module
import TauCeti.RingTheory.Localization.Annihilator
import TauCeti.RingTheory.MvPolynomial.RegularSequence
import TauCeti.RingTheory.Regular.ProjectiveDimension

/-!
# Rees–Auslander–Buchsbaum Grade Inequality and Perfect Modules

Develops Rees's grade inequality `grade_R(Ann_R M, R) ≤ pd_R M` and perfect modules/ideals
(`Module.IsPerfect`, `Ideal.IsPerfect`), local and global perfection `TFAE`s over Cohen–Macaulay
rings, perfection of regular-sequence ideals, and positive/negative witnesses.

## Main declarations
* `Ideal.depth_shrink_self`, `Module.IsPerfect`, `Module.isPerfect_iff`,
  `Module.isPerfect_iff_same_univ`, `Module.isPerfect_self_iff`, `LinearEquiv.isPerfect_iff`,
  `Ideal.IsPerfect`, `Ideal.isPerfect_iff`, `Ideal.isPerfect_bot_iff`,
  `RingEquiv.isPerfect_comap_iff`, `RingEquiv.isPerfect_map_iff`.
* `Module.annihilator_ne_top_of_nontrivial`, `Module.grade_annihilator_le_projectiveDimension`,
  `Module.grade_annihilator_self_le_projectiveDimension`,
  `Ideal.depth_self_le_projectiveDimension_quotient`.
* `Module.IsCohenMacaulay.projectiveDimension_add_depth_eq_ringKrullDim`,
  `Module.IsCohenMacaulay.grade_annihilator_add_supportDim_eq_ringKrullDim`,
  `Module.IsCohenMacaulay.height_annihilator_eq_grade`,
  `Module.IsCohenMacaulay.height_annihilator_le_projectiveDimension`,
  `Module.IsCohenMacaulay.perfect_tfae`, `Module.IsCohenMacaulay.isPerfect_iff_isCohenMacaulay`,
  `Module.IsCohenMacaulay.isPerfect_iff_height_annihilator_eq`,
  `TauCeti.Ring.IsCohenMacaulay.local_perfect_tfae`, `Ideal.local_perfect_tfae`.
* `TauCeti.Ring.IsCohenMacaulay.perfect_tfae`, `Module.IsPerfect.isGloballyCohenMacaulay`,
  `Module.IsPerfect.associatedPrimes_eq_minimalPrimes`,
  `Module.IsPerfect.height_eq_projectiveDimension_of_mem_associatedPrimes`,
  `Module.IsPerfect.isHeightUnmixed_annihilator`, `Ideal.isPerfect_tfae`,
  `Ideal.IsPerfect.isCohenMacaulay_quotient`, `Ideal.IsPerfect.isUnmixed`,
  `Ideal.hasProjectiveDimensionLE_quotient_ofList_of_isWeaklyRegular`,
  `Ideal.projectiveDimension_quotient_ofList_le_of_isWeaklyRegular`,
  `Ideal.depth_ofList_eq_length_of_isRegular`,
  `Ideal.projectiveDimension_quotient_ofList_eq_length_of_isRegular`,
  `Ideal.isPerfect_ofList_of_isRegular`.
* `Ideal.isPerfect_span_two_int`, `MvPolynomial.isPerfect_span_X_zero_X_one_rat`,
  `MvPolynomial.span_X_zero_sq_mul_not_isPerfect_rat`, `IsRegularRing.prod`,
  `Ideal.quotientProdBotSpanXEquivRat`, `Ideal.prod_bot_span_X_not_isPerfect_rat`.
-/

@[expose] public section
universe u v w
open CategoryTheory Abelian IsLocalRing RingTheory.Sequence
/-! ### 1. Perfect modules and perfect ideals -/
/-- Same-universe simplification of `Ideal.depth` on `Shrink.{u} R`. -/
@[simp] theorem Ideal.depth_shrink_self {R : Type u} [CommRing R] (I : Ideal R) :
    I.depth (ModuleCat.of R (Shrink.{u} R)) = I.depth (ModuleCat.of R R) :=
  Ideal.depth_shrink.{u, u} I
namespace Module
/-- Every nontrivial module `M` has a proper annihilator `Module.annihilator R M ≠ ⊤`. -/
theorem annihilator_ne_top_of_nontrivial {R : Type u} [CommRing R] {M : Type v} [AddCommGroup M]
    [Module R M] [Nontrivial M] : Module.annihilator R M ≠ ⊤ :=
  Module.annihilator_eq_top_iff.not.mpr (not_subsingleton M)

private theorem exists_nat_projectiveDimension_of_ne_top {R : Type u} [CommRing R] {M : Type v}
    [AddCommGroup M] [Module R M] [Nontrivial M]
    (hpd : projectiveDimension (ModuleCat.of R M) ≠ ⊤) :
    ∃ g : ℕ, projectiveDimension (ModuleCat.of R M) = g := by
  obtain ⟨d, hd⟩ := WithBot.ne_bot_iff_exists.mp <|
    (projectiveDimension_eq_bot_iff (ModuleCat.of R M)).not.mpr
      fun h ↦ not_subsingleton M (ModuleCat.subsingleton_of_isZero h)
  obtain ⟨g, rfl⟩ := ENat.ne_top_iff_exists.mp (fun h : d = ⊤ ↦ hpd (by simp [← hd, h]))
  exact ⟨g, hd.symm⟩
section Defs
variable (R : Type u) [CommRing R] [Small.{v} R] (M : Type v) [AddCommGroup M] [Module R M]
/-- An `R`-module `M` is *perfect* if `M` is finitely generated, nontrivial, of finite projective
dimension, and its annihilator grade on `R` equals `pd_R M`. -/
def IsPerfect : Prop := Module.Finite R M ∧ Nontrivial M ∧
  projectiveDimension (ModuleCat.of R M) ≠ ⊤ ∧
  ((Module.annihilator R M).depth (ModuleCat.of R (Shrink.{v} R)) : WithBot ℕ∞) =
    projectiveDimension (ModuleCat.of R M)

/-- Definitional unfolding of `Module.IsPerfect`. -/
theorem isPerfect_def : IsPerfect R M = (Module.Finite R M ∧ Nontrivial M ∧
    projectiveDimension (ModuleCat.of R M) ≠ ⊤ ∧ ((Module.annihilator R M).depth
      (ModuleCat.of R (Shrink.{v} R)) : WithBot ℕ∞) = projectiveDimension (ModuleCat.of R M)) := rfl
variable {R M}
/-- Characterization of `Module.IsPerfect` as finiteness, nontriviality, finite projective
dimension, and equality of annihilator grade with projective dimension. -/
@[grind =] theorem isPerfect_iff : IsPerfect R M ↔ Module.Finite R M ∧ Nontrivial M ∧
    projectiveDimension (ModuleCat.of R M) ≠ ⊤ ∧ ((Module.annihilator R M).depth
      (ModuleCat.of R (Shrink.{v} R)) : WithBot ℕ∞) = projectiveDimension (ModuleCat.of R M) := .rfl

/-- Every perfect `R`-module is finitely generated over `R`. -/
theorem IsPerfect.finite (h : IsPerfect R M) : Module.Finite R M := h.1

/-- Every perfect `R`-module is nontrivial. -/
theorem IsPerfect.nontrivial (h : IsPerfect R M) : Nontrivial M := h.2.1

/-- Every perfect `R`-module has finite projective dimension over `R`. -/
theorem IsPerfect.projectiveDimension_ne_top (h : IsPerfect R M) :
    projectiveDimension (ModuleCat.of R M) ≠ ⊤ := h.2.2.1

/-- For a perfect `R`-module `M`, the grade of `Ann_R M` on `R` equals `pd_R M`. -/
theorem IsPerfect.grade_eq_projectiveDimension (h : IsPerfect R M) : ((Module.annihilator R M).depth
    (ModuleCat.of R (Shrink.{v} R)) : WithBot ℕ∞) = projectiveDimension (ModuleCat.of R M) :=
  h.2.2.2

/-- Every perfect `R`-module has a proper annihilator. -/
theorem IsPerfect.annihilator_ne_top (h : IsPerfect R M) : Module.annihilator R M ≠ ⊤ :=
  have := h.nontrivial; annihilator_ne_top_of_nontrivial

/-- Every perfect `R`-module has projective dimension equal to a natural number. -/
theorem IsPerfect.exists_nat_projectiveDimension (h : IsPerfect R M) :
    ∃ g : ℕ, projectiveDimension (ModuleCat.of R M) = g :=
  have := h.nontrivial; exists_nat_projectiveDimension_of_ne_top h.projectiveDimension_ne_top

/-- Subsingleton (zero) modules are not perfect. -/
theorem not_isPerfect_of_subsingleton [Subsingleton M] : ¬ IsPerfect R M := fun h ↦
  @false_of_nontrivial_of_subsingleton M h.nontrivial ‹_›
end Defs
/-- Same-universe characterization of `Module.IsPerfect` without `Shrink`. -/
theorem isPerfect_iff_same_univ {R : Type u} [CommRing R] {M : Type u} [AddCommGroup M]
    [Module R M] : IsPerfect R M ↔ Module.Finite R M ∧ Nontrivial M ∧
      projectiveDimension (ModuleCat.of R M) ≠ ⊤ ∧ ((Module.annihilator R M).depth
        (ModuleCat.of R R) : WithBot ℕ∞) = projectiveDimension (ModuleCat.of R M) := by
  rw [isPerfect_iff, Ideal.depth_shrink_self]

/-- Over any commutative ring `R`, `R` is a perfect `R`-module if and only if `R` is nontrivial. -/
theorem isPerfect_self_iff {R : Type u} [CommRing R] : IsPerfect R R ↔ Nontrivial R := by
  rw [isPerfect_iff_same_univ]; refine ⟨fun h ↦ h.2.1, fun hnt ↦ ⟨inferInstance, hnt, ?_, ?_⟩⟩
  · rw [ModuleCat.projectiveDimension_eq_zero_of_projective (ModuleCat.of R R)]; decide
  · rw [Module.annihilator_eq_bot.mpr ((faithfulSMul_iff_algebraMap_injective R R).mpr fun _ _ h ↦
        h), Ideal.depth_bot_of_nontrivial (ModuleCat.of R R),
      ModuleCat.projectiveDimension_eq_zero_of_projective (ModuleCat.of R R), WithBot.coe_zero]
end Module
/-- Perfection of modules is invariant under `R`-linear equivalences across universes. -/
theorem LinearEquiv.isPerfect_iff {R : Type u} [CommRing R] [Small.{v} R] [Small.{w} R] {M : Type v}
    [AddCommGroup M] [Module R M] {N : Type w} [AddCommGroup N] [Module R N] (e : M ≃ₗ[R] N) :
    Module.IsPerfect R M ↔ Module.IsPerfect R N := by
  have hgrade : (Module.annihilator R M).depth (ModuleCat.of R (Shrink.{v} R)) =
      (Module.annihilator R N).depth (ModuleCat.of R (Shrink.{w} R)) := by
    rw [e.annihilator_eq, Ideal.depth_shrink.{v, u}, Ideal.depth_shrink.{w, u}]
  rw [Module.isPerfect_iff, Module.isPerfect_iff, hgrade,
    ModuleCat.projectiveDimension_eq_of_linearEquiv.{v, w}
      (M := ModuleCat.of R M) (N := ModuleCat.of R N) e]
  exact and_congr ⟨fun _ ↦ .equiv e, fun _ ↦ .equiv e.symm⟩
    (and_congr e.toEquiv.nontrivial_congr Iff.rfl)
namespace Ideal
section Defs
variable {R : Type u} [CommRing R]
/-- An ideal `I` of a commutative ring `R` is *perfect* if `R ⧸ I` is a perfect `R`-module. -/
def IsPerfect (I : Ideal R) : Prop := Module.IsPerfect R (R ⧸ I)

/-- Definitional unfolding of `Ideal.IsPerfect`. -/
theorem isPerfect_def (I : Ideal R) : I.IsPerfect = Module.IsPerfect R (R ⧸ I) := rfl

/-- An ideal `I` of `R` is perfect if and only if `R ⧸ I` is a perfect `R`-module. -/
theorem isPerfect_iff_isPerfect_quotient {I : Ideal R} :
    I.IsPerfect ↔ Module.IsPerfect R (R ⧸ I) := Iff.rfl

/-- Characterization of `Ideal.IsPerfect` as properness, finite projective dimension of `R ⧸ I`,
and equality of grade `I.depth R` with `pd_R(R ⧸ I)`. -/
@[grind =] theorem isPerfect_iff {I : Ideal R} :
    I.IsPerfect ↔ I ≠ ⊤ ∧ projectiveDimension (ModuleCat.of R (R ⧸ I)) ≠ ⊤ ∧
      (I.depth (ModuleCat.of R R) : WithBot ℕ∞) = projectiveDimension (ModuleCat.of R (R ⧸ I)) := by
  rw [isPerfect_def, Module.isPerfect_iff_same_univ, Ideal.Quotient.nontrivial_iff,
    Ideal.annihilator_quotient, and_iff_right (inferInstance : Module.Finite R (R ⧸ I))]

/-- Every perfect ideal `I` of `R` is proper (`I ≠ ⊤`). -/
theorem IsPerfect.ne_top {I : Ideal R} (h : I.IsPerfect) : I ≠ ⊤ := (isPerfect_iff.mp h).1

/-- For a perfect ideal `I` of `R`, `R ⧸ I` has finite projective dimension over `R`. -/
theorem IsPerfect.projectiveDimension_ne_top {I : Ideal R} (h : I.IsPerfect) :
    projectiveDimension (ModuleCat.of R (R ⧸ I)) ≠ ⊤ := (isPerfect_iff.mp h).2.1

/-- For a perfect ideal `I` of `R`, the grade `I.depth R` equals `pd_R(R ⧸ I)`. -/
theorem IsPerfect.grade_eq_projectiveDimension {I : Ideal R} (h : I.IsPerfect) :
    (I.depth (ModuleCat.of R R) : WithBot ℕ∞) = projectiveDimension (ModuleCat.of R (R ⧸ I)) :=
  (isPerfect_iff.mp h).2.2

/-- The unit ideal `⊤` is never perfect. -/
theorem not_isPerfect_top : ¬ (⊤ : Ideal R).IsPerfect := fun h ↦ h.ne_top rfl

/-- The zero ideal `(⊥ : Ideal R)` is perfect if and only if `R` is nontrivial. -/
theorem isPerfect_bot_iff : (⊥ : Ideal R).IsPerfect ↔ Nontrivial R := by
  rw [isPerfect_iff_isPerfect_quotient, (Submodule.quotEquivOfEqBot ⊥ rfl).isPerfect_iff,
    Module.isPerfect_self_iff]
end Defs
end Ideal
namespace RingEquiv
private noncomputable def isoRestrictScalarsOfSemiLinearEquiv {R : Type u} {S : Type v}
    [Ring R] [Ring S] (e : R ≃+* S) {M : ModuleCat.{max u v} R} {N : ModuleCat.{max u v} S}
    [RingHomInvPair (RingHomClass.toRingHom e) (RingHomClass.toRingHom e.symm)]
    [RingHomInvPair (RingHomClass.toRingHom e.symm) (RingHomClass.toRingHom e)]
    (φ : M ≃ₛₗ[RingHomClass.toRingHom e] N) :
    M ≅ (ModuleCat.restrictScalars e.toRingHom).obj N := by
  let f := ModuleCat.semilinearMapAddEquiv e.toRingHom M N φ.toLinearMap
  have : IsIso f := (ConcreteCategory.isIso_iff_bijective f).mpr φ.bijective; exact asIso f

attribute [local instance] RingHomInvPair.of_ringEquiv in
private def quotientComapSemiLinearEquiv {R : Type u} {S : Type v} [CommRing R] [CommRing S]
    (e : R ≃+* S) (J : Ideal S) :
    (R ⧸ J.comap (e : R →+* S)) ≃ₛₗ[RingHomClass.toRingHom e] (S ⧸ J) :=
  let qEquiv : (R ⧸ J.comap (e : R →+* S)) ≃+* (S ⧸ J) :=
    Ideal.quotientEquiv (J.comap (e : R →+* S)) J e
      (Ideal.map_comap_of_surjective (e : R →+* S) e.surjective J).symm
  { toFun := qEquiv, invFun := qEquiv.symm, left_inv := qEquiv.left_inv
    right_inv := qEquiv.right_inv, map_add' := qEquiv.map_add
    map_smul' := fun r x ↦ by
      obtain ⟨a, rfl⟩ := Ideal.Quotient.mk_surjective x
      change Ideal.Quotient.mk J (e (r * a)) = Ideal.Quotient.mk J (e r) * Ideal.Quotient.mk J (e a)
      rw [map_mul, map_mul] }

attribute [local instance] RingHomInvPair.of_ringEquiv RingHomInvPair.of_ringEquiv_symm in
private lemma depth_comap_self_eq {R : Type u} {S : Type v} [CommRing R] [CommRing S]
    (e : R ≃+* S) (J : Ideal S) :
    (J.comap (e : R →+* S)).depth (ModuleCat.of R R) = J.depth (ModuleCat.of S S) := by
  let E := ModuleCat.restrictScalarsEquivalenceOfRingEquiv.{u, v, max u v} e
  have h1 : (J.comap (e : R →+* S)).depth (ModuleCat.of R R) =
      (J.comap (e : R →+* S)).depth (ModuleCat.of R (ULift.{v, u} R)) :=
    (J.comap (e : R →+* S)).depth_eq_of_linearEquiv (ULift.moduleEquiv (R := R) (M := R)).symm
  have h2 : J.depth (ModuleCat.of S S) = J.depth (ModuleCat.of S (ULift.{u, v} S)) :=
    J.depth_eq_of_linearEquiv (ULift.moduleEquiv (R := S) (M := S)).symm
  let NS : ModuleCat.{max u v} S := ModuleCat.of S (Shrink.{max u v} (S ⧸ J))
  let MS : ModuleCat.{max u v} S := ModuleCat.of S (ULift.{u, v} S)
  let slLeft :
      ModuleCat.of R (Shrink.{max u v} (R ⧸ J.comap (e : R →+* S)))
        ≃ₛₗ[RingHomClass.toRingHom e] NS :=
    ((Shrink.linearEquiv R (R ⧸ J.comap (e : R →+* S))).trans
      (quotientComapSemiLinearEquiv e J)).trans
      (Shrink.linearEquiv S (S ⧸ J)).symm
  let slRight : ModuleCat.of R (ULift.{v, u} R) ≃ₛₗ[RingHomClass.toRingHom e] MS :=
    ((ULift.moduleEquiv (R := R) (M := R)).trans e.toSemilinearEquiv).trans
      (ULift.moduleEquiv (R := S) (M := S)).symm
  rw [h1, h2, Ideal.depth, Ideal.depth,
    ModuleCat.depth_eq_of_iso_left _ (isoRestrictScalarsOfSemiLinearEquiv e slLeft),
    ModuleCat.depth_eq_of_iso_right _ (isoRestrictScalarsOfSemiLinearEquiv e slRight)]
  simp only [ModuleCat.depth]; congr 1; ext n
  exact forall₂_congr fun i _ ↦ (E.extAddEquiv NS MS i).toEquiv.subsingleton_congr.symm

attribute [local instance] RingHomInvPair.of_ringEquiv in
/-- Pulling back an ideal along a ring isomorphism preserves perfection. -/
theorem isPerfect_comap_iff {R : Type u} {S : Type v} [CommRing R] [CommRing S]
    (e : R ≃+* S) (J : Ideal S) : (J.comap (e : R →+* S)).IsPerfect ↔ J.IsPerfect := by
  have htop : J.comap (e : R →+* S) = ⊤ ↔ J = ⊤ :=
    e.idealComapOrderIso.map_top ▸ e.idealComapOrderIso.injective.eq_iff
  rw [Ideal.isPerfect_iff, Ideal.isPerfect_iff, Ne, Ne, htop, depth_comap_self_eq e J,
    ModuleCat.projectiveDimension_eq_of_semiLinearEquiv.{u, v}
      (M := ModuleCat.of R (R ⧸ J.comap (e : R →+* S))) (N := ModuleCat.of S (S ⧸ J)) e
      (quotientComapSemiLinearEquiv e J)]

/-- Pushing forward an ideal along a ring isomorphism preserves perfection. -/
theorem isPerfect_map_iff {R : Type u} {S : Type v} [CommRing R] [CommRing S]
    (e : R ≃+* S) (I : Ideal R) : (I.map (e : R →+* S)).IsPerfect ↔ I.IsPerfect := by
  rw [← Ideal.comap_symm e, e.symm.isPerfect_comap_iff]
end RingEquiv
/-! ### 2. Rees–Auslander–Buchsbaum grade inequality -/
namespace Module
/-- **Rees–Auslander–Buchsbaum grade inequality.** Over a Noetherian commutative ring `R`, every
nonzero finitely generated `R`-module `M` of finite projective dimension satisfies
`((Ann_R M).depth (Shrink.{v} R) : WithBot ℕ∞) ≤ pd_R M`. -/
theorem grade_annihilator_le_projectiveDimension {R : Type u} [CommRing R] [IsNoetherianRing R]
    [Small.{v} R] {M : Type v} [AddCommGroup M] [Module R M] [Module.Finite R M] [Nontrivial M]
    (hpd : projectiveDimension (ModuleCat.of R M) ≠ ⊤) :
    ((Module.annihilator R M).depth (ModuleCat.of R (Shrink.{v} R)) : WithBot ℕ∞) ≤
      projectiveDimension (ModuleCat.of R M) := by
  obtain ⟨p, hp⟩ := Ideal.nonempty_minimalPrimes
    (annihilator_ne_top_of_nontrivial (R := R) (M := M)); have : p.IsPrime := hp.isPrime
  let Rp := Localization.AtPrime p; let Mp := LocalizedModule p.primeCompl M
  have : Small.{v} Rp := small_of_surjective Localization.mkHom_surjective; have : Small.{v} Mp :=
    small_of_surjective
      (IsLocalizedModule.mk'_surjective p.primeCompl (LocalizedModule.mkLinearMap _ M))
  have : Module.Finite Rp Mp := .of_isLocalizedModule p.primeCompl (LocalizedModule.mkLinearMap _ M)
  have hsupp : (⟨p, inferInstance⟩ : PrimeSpectrum R) ∈ Module.support R M := by
    rw [Module.support_eq_zeroLocus, PrimeSpectrum.mem_zeroLocus]; exact hp.le
  have : Nontrivial Mp := Module.mem_support_iff.mp hsupp
  have hdepth0 : IsLocalRing.depth (ModuleCat.of Rp Mp) = 0 :=
    nonpos_iff_eq_zero.mp <| by exact_mod_cast (IsLocalRing.depth_le_supportDim
      (R := Rp) (M := Mp)).trans ((Module.supportDim_localizedModule_nonpos_iff hp.le).mpr hp)
  have hpd_loc_le : projectiveDimension (ModuleCat.of Rp Mp) ≤
      projectiveDimension (ModuleCat.of R M) :=
    (ModuleCat.projectiveDimension_eq_of_linearEquiv (M := ModuleCat.of Rp Mp)
      (N := (ModuleCat.of R M).localizedModule p.primeCompl)
      (Shrink.linearEquiv Rp Mp).symm).trans_le
      (ModuleCat.projectiveDimension_le_projectiveDimension_of_isLocalizedModule p.primeCompl _)
  have hab := ModuleCat.projectiveDimension_add_depth_eq_depth (ModuleCat.of Rp Mp)
    fun htop ↦ hpd (top_le_iff.mp (htop ▸ hpd_loc_le))
  rw [hdepth0, WithBot.coe_zero, add_zero] at hab
  have hgrade_le : (Module.annihilator R M).depth (ModuleCat.of R (Shrink.{v} R)) ≤
      IsLocalRing.depth (ModuleCat.of Rp Rp) := by
    rw [← Ideal.depth_localizedModule_self p]
    have hle := ((Module.annihilator R M).le_depth_iff_forall_prime
      (ModuleCat.of R (Shrink.{v} R))).mp le_rfl p hp.le
    rwa [IsLocalRing.depth_eq_of_linearEquiv (IsLocalizedModule.mapEquiv p.primeCompl
      (LocalizedModule.mkLinearMap p.primeCompl (Shrink.{v} R))
      (LocalizedModule.mkLinearMap p.primeCompl R) Rp (Shrink.linearEquiv R R))] at hle
  exact (WithBot.coe_le_coe.mpr hgrade_le).trans (hab.symm.trans_le hpd_loc_le)

/-- Same-universe specialization of `Module.grade_annihilator_le_projectiveDimension`. -/
theorem grade_annihilator_self_le_projectiveDimension {R : Type u} [CommRing R] [IsNoetherianRing R]
    {M : Type u} [AddCommGroup M] [Module R M] [Module.Finite R M] [Nontrivial M]
    (hpd : projectiveDimension (ModuleCat.of R M) ≠ ⊤) : ((Module.annihilator R M).depth
      (ModuleCat.of R R) : WithBot ℕ∞) ≤ projectiveDimension (ModuleCat.of R M) := by
  simpa using grade_annihilator_le_projectiveDimension hpd
end Module
/-- Proper-ideal specialization of the Rees–Auslander–Buchsbaum grade inequality. -/
theorem Ideal.depth_self_le_projectiveDimension_quotient {R : Type u} [CommRing R]
    [IsNoetherianRing R] {I : Ideal R} (hI : I ≠ ⊤)
    (hpd : projectiveDimension (ModuleCat.of R (R ⧸ I)) ≠ ⊤) :
    (I.depth (ModuleCat.of R R) : WithBot ℕ∞) ≤ projectiveDimension (ModuleCat.of R (R ⧸ I)) := by
  have := Ideal.Quotient.nontrivial_iff.mpr hI
  simpa [Ideal.annihilator_quotient] using
    Module.grade_annihilator_self_le_projectiveDimension (M := R ⧸ I) hpd

/-! ### 3. Local Cohen–Macaulay perfection equivalence -/
private lemma cancel_in_withBot_enat {a b c d r : WithBot ℕ∞} (h1 : a + b = r) (h2 : c + d = r)
    (hr_bot : r ≠ ⊥) (hr_top : r ≠ ⊤) : b = d ↔ a = c := by
  cases r with | bot => exact (hr_bot rfl).elim | coe r =>
  cases r with | top => exact (hr_top rfl).elim | coe n =>
  cases a with | bot => simp at h1 | coe a => cases b with | bot => simp at h1 | coe b =>
  cases c with | bot => simp at h2 | coe c => cases d with | bot => simp at h2 | coe d =>
  rw [← WithBot.coe_add, WithBot.coe_inj] at h1 h2
  cases a with | top => simp at h1 | coe a => cases b with | top => simp at h1 | coe b =>
  cases c with | top => simp at h2 | coe c => cases d with | top => simp at h2 | coe d =>
  norm_cast at h1 h2 ⊢; omega
namespace Module.IsCohenMacaulay
section LocalPerfection
variable {R : Type u} [CommRing R] [IsLocalRing R] [IsNoetherianRing R] [Small.{v} R]
  {M : Type v} [AddCommGroup M] [Module R M] [Module.Finite R M] [Nontrivial M]
/-- Over a Cohen–Macaulay Noetherian local ring `R`, `pd_R M + depth_R M = ringKrullDim R` when
`M` is nontrivial, finite, and `pd_R M ≠ ⊤`. -/
theorem projectiveDimension_add_depth_eq_ringKrullDim (hR : Module.IsCohenMacaulay R R)
    (hpd : projectiveDimension (ModuleCat.of R M) ≠ ⊤) : projectiveDimension (ModuleCat.of R M) +
      (IsLocalRing.depth (ModuleCat.of R M) : WithBot ℕ∞) = ringKrullDim R := by
  rw [ModuleCat.projectiveDimension_add_depth_eq_depth _ hpd, hR.depth_eq,
    Module.supportDim_self_eq_ringKrullDim]

omit [Small.{v} R] in
/-- Over a Cohen–Macaulay Noetherian local ring `R`, `(Ann_R M).depth R + supportDim R M =
ringKrullDim R` for every nonzero finitely generated `R`-module `M`. -/
theorem grade_annihilator_add_supportDim_eq_ringKrullDim (hR : Module.IsCohenMacaulay R R) :
    (Ideal.depth.{u, u} (Module.annihilator R M) (ModuleCat.of R R) : WithBot ℕ∞) +
      Module.supportDim R M = ringKrullDim R := by
  rw [Module.supportDim_eq_ringKrullDim_quotient_annihilator]
  exact hR.depth_self_add_ringKrullDim_quotient_of_ne_top Module.annihilator_ne_top_of_nontrivial

omit [Small.{v} R] [Module.Finite R M] [Nontrivial M] in
/-- Over a Cohen–Macaulay Noetherian local ring `R`, the height and grade of `Ann_R M` coincide. -/
theorem height_annihilator_eq_grade (hR : Module.IsCohenMacaulay R R) :
    (Module.annihilator R M).height = Ideal.depth.{u, u} (Module.annihilator R M) (.of R R) :=
  have := TauCeti.Ring.isCohenMacaulay_iff_of_isLocalRing.mpr hR
  (TauCeti.Ring.IsCohenMacaulay.grade_eq_height _).symm

/-- Over a CM Noetherian local ring `R`, `((Ann_R M).height : WithBot ℕ∞) ≤ pd_R M` when `M` is
nontrivial, finite, and `pd_R M ≠ ⊤`. -/
theorem height_annihilator_le_projectiveDimension (hR : Module.IsCohenMacaulay R R)
    (hpd : projectiveDimension (ModuleCat.of R M) ≠ ⊤) :
    ((Module.annihilator R M).height : WithBot ℕ∞) ≤ projectiveDimension (ModuleCat.of R M) := by
  rw [hR.height_annihilator_eq_grade (M := M), ← Ideal.depth_shrink.{v, u}]
  exact Module.grade_annihilator_le_projectiveDimension hpd

/-- **Local Cohen–Macaulay perfection equivalence.** Over a Cohen–Macaulay Noetherian local ring
`R`, for nonzero finitely generated `M` with `pd_R M ≠ ⊤`, Cohen–Macaulayness of `M`, perfection
of `M`, and `((Ann_R M).height : WithBot ℕ∞) = pd_R M` are equivalent. -/
theorem perfect_tfae (hR : Module.IsCohenMacaulay R R)
    (hpd : projectiveDimension (ModuleCat.of R M) ≠ ⊤) : [Module.IsCohenMacaulay R M,
      Module.IsPerfect R M, ((Module.annihilator R M).height : WithBot ℕ∞) =
        projectiveDimension (ModuleCat.of R M)].TFAE := by
  have h1 := hR.projectiveDimension_add_depth_eq_ringKrullDim hpd
  have h2 := hR.grade_annihilator_add_supportDim_eq_ringKrullDim (M := M)
  have hgrade_ht := (hR.height_annihilator_eq_grade (M := M)).symm
  tfae_have 1 ↔ 2 := by
    rw [Module.isCohenMacaulay_iff_depth_eq, Module.isPerfect_iff, Ideal.depth_shrink.{v, u}]
    exact (cancel_in_withBot_enat h1 h2 ringKrullDim_ne_bot ringKrullDim_ne_top).trans
      ⟨fun h ↦ ⟨inferInstance, inferInstance, hpd, h.symm⟩, fun h ↦ h.2.2.2.symm⟩
  tfae_have 2 ↔ 3 := by
    rw [Module.isPerfect_iff, Ideal.depth_shrink.{v, u}, hgrade_ht]
    exact ⟨fun h ↦ h.2.2.2, fun h ↦ ⟨inferInstance, inferInstance, hpd, h⟩⟩
  tfae_finish

/-- Over a CM Noetherian local ring `R`, `M` is perfect iff CM when `M` is nontrivial, finite, and
`pd_R M ≠ ⊤`. -/
theorem isPerfect_iff_isCohenMacaulay (hR : Module.IsCohenMacaulay R R)
    (hpd : projectiveDimension (ModuleCat.of R M) ≠ ⊤) :
    Module.IsPerfect R M ↔ Module.IsCohenMacaulay R M := (hR.perfect_tfae hpd).out 2 1

/-- Over a CM Noetherian local ring `R`, `M` is perfect iff `ht(Ann M) = pd_R M` when `M` is
nontrivial, finite, and `pd_R M ≠ ⊤`. -/
theorem isPerfect_iff_height_annihilator_eq (hR : Module.IsCohenMacaulay R R)
    (hpd : projectiveDimension (ModuleCat.of R M) ≠ ⊤) : Module.IsPerfect R M ↔
      ((Module.annihilator R M).height : WithBot ℕ∞) = projectiveDimension (ModuleCat.of R M) :=
  (hR.perfect_tfae hpd).out 2 3
end LocalPerfection
end Module.IsCohenMacaulay
namespace TauCeti.Ring.IsCohenMacaulay
section LocalRingPerfection
variable {R : Type u} [CommRing R] [IsLocalRing R] [TauCeti.Ring.IsCohenMacaulay R] [Small.{v} R]
  {M : Type v} [AddCommGroup M] [Module R M] [Module.Finite R M] [Nontrivial M]
/-- Over a local CM ring `R`, `pd_R M + depth_R M = ringKrullDim R` when `M` is nontrivial,
finite, and `pd_R M ≠ ⊤`. -/
theorem projectiveDimension_add_depth_eq_ringKrullDim
    (hpd : projectiveDimension (ModuleCat.of R M) ≠ ⊤) : projectiveDimension (ModuleCat.of R M) +
      (IsLocalRing.depth (ModuleCat.of R M) : WithBot ℕ∞) = ringKrullDim R :=
  (isCohenMacaulay_iff_of_isLocalRing.mp ‹_›).projectiveDimension_add_depth_eq_ringKrullDim hpd

omit [Small.{v} R] in
/-- Over a local CM ring `R`, `(Ann_R M).depth R + supportDim R M = ringKrullDim R` for every
nontrivial finite `R`-module `M`. -/
theorem grade_annihilator_add_supportDim_eq_ringKrullDim :
    (Ideal.depth.{u, u} (Module.annihilator R M) (ModuleCat.of R R) : WithBot ℕ∞) +
      Module.supportDim R M = ringKrullDim R :=
  (isCohenMacaulay_iff_of_isLocalRing.mp ‹_›).grade_annihilator_add_supportDim_eq_ringKrullDim

/-- Over a local CM ring `R`, `((Ann_R M).height : WithBot ℕ∞) ≤ pd_R M` when `M` is nontrivial,
finite, and `pd_R M ≠ ⊤`. -/
theorem height_annihilator_le_projectiveDimension
    (hpd : projectiveDimension (ModuleCat.of R M) ≠ ⊤) :
    ((Module.annihilator R M).height : WithBot ℕ∞) ≤ projectiveDimension (ModuleCat.of R M) :=
  (isCohenMacaulay_iff_of_isLocalRing.mp ‹_›).height_annihilator_le_projectiveDimension hpd

/-- Convenience form of `Module.IsCohenMacaulay.perfect_tfae` over a local Cohen–Macaulay ring. -/
theorem local_perfect_tfae (hpd : projectiveDimension (ModuleCat.of R M) ≠ ⊤) :
    [Module.IsCohenMacaulay R M, Module.IsPerfect R M, ((Module.annihilator R M).height :
      WithBot ℕ∞) = projectiveDimension (ModuleCat.of R M)].TFAE :=
  (isCohenMacaulay_iff_of_isLocalRing.mp ‹_›).perfect_tfae hpd
end LocalRingPerfection
end TauCeti.Ring.IsCohenMacaulay
/-- Cyclic ideal specialization of the local Cohen–Macaulay perfection equivalence. -/
theorem Ideal.local_perfect_tfae {R : Type u} [CommRing R] [IsLocalRing R]
    [TauCeti.Ring.IsCohenMacaulay R] {I : Ideal R} (hI : I ≠ ⊤)
    (hpd : projectiveDimension (ModuleCat.of R (R ⧸ I)) ≠ ⊤) :
    [TauCeti.Ring.IsCohenMacaulay (R ⧸ I), I.IsPerfect,
     (I.height : WithBot ℕ∞) = projectiveDimension (ModuleCat.of R (R ⧸ I))].TFAE := by
  have : Nontrivial (R ⧸ I) := Ideal.Quotient.nontrivial_iff.mpr hI
  have : IsLocalRing (R ⧸ I) := .of_surjective' _ Ideal.Quotient.mk_surjective
  have := isNoetherianRing_of_surjective R _ _ (Ideal.Quotient.mk_surjective (I := I))
  have ht := TauCeti.Ring.IsCohenMacaulay.local_perfect_tfae (R := R) (M := R ⧸ I) hpd
  have h12 : Module.IsCohenMacaulay R (R ⧸ I) ↔ Module.IsPerfect R (R ⧸ I) := ht.out 1 2
  have h23 : Module.IsPerfect R (R ⧸ I) ↔ ((Module.annihilator R (R ⧸ I)).height : WithBot ℕ∞) =
      projectiveDimension (ModuleCat.of R (R ⧸ I)) := ht.out 2 3
  have hcm_quot : TauCeti.Ring.IsCohenMacaulay (R ⧸ I) ↔ Module.IsCohenMacaulay R (R ⧸ I) := by
    rw [TauCeti.Ring.isCohenMacaulay_iff_of_isLocalRing,
      Module.isCohenMacaulay_iff_isCohenMacaulay_of_surjective
        (R := R) (T := R ⧸ I) Ideal.Quotient.mk_surjective]
  tfae_have 1 ↔ 2 := hcm_quot.trans (h12.trans Ideal.isPerfect_iff_isPerfect_quotient.symm)
  tfae_have 2 ↔ 3 := Ideal.isPerfect_iff_isPerfect_quotient.trans
    (by simpa [Ideal.annihilator_quotient] using h23)
  tfae_finish

/-! ### 4. Global perfection equivalence and regular-sequence ideals -/
private lemma associatedPrimes_fin_pi_subset {R : Type*} [CommRing R] {M : Type*}
    [AddCommGroup M] [Module R M] : ∀ k : ℕ, associatedPrimes R (Fin k → M) ⊆ associatedPrimes R M
  | 0 => by rw [associatedPrimes.eq_empty_of_subsingleton]; exact Set.empty_subset _
  | k + 1 => by
    rw [LinearEquiv.AssociatedPrimes.eq ((Fin.consLinearEquiv R (fun _ : Fin (k + 1) ↦ M)).symm),
      associatedPrimes.prod]
    exact Set.union_subset Set.Subset.rfl (associatedPrimes_fin_pi_subset k)

private lemma associatedPrimes_quotient_annihilator_subset {R : Type u} [CommRing R]
    {M : Type v} [AddCommGroup M] [Module R M] [Module.Finite R M] :
    associatedPrimes R (R ⧸ Module.annihilator R M) ⊆ associatedPrimes R M := by
  obtain ⟨n, φ, hφ⟩ := Module.Finite.exists_fin' R M
  let f : R →ₗ[R] (Fin n → M) := LinearMap.pi fun i ↦
    LinearMap.toSpanSingleton R M (φ (Pi.single i 1))
  have hker : LinearMap.ker f = Module.annihilator R M := by
    ext r; simp only [LinearMap.mem_ker, f, LinearMap.pi_apply, LinearMap.toSpanSingleton_apply,
      funext_iff, Pi.zero_apply, Module.mem_annihilator]
    refine ⟨fun h m ↦ ?_, fun h i ↦ h _⟩; obtain ⟨x, rfl⟩ := hφ m
    have hx : x = ∑ i : Fin n, x i • Pi.single i 1 := by ext j; simp [Pi.single_apply]
    rw [hx, map_sum, Finset.smul_sum]
    exact Finset.sum_eq_zero fun i _ ↦ by rw [map_smul, smul_comm, h i, smul_zero]
  have hemb : Function.Injective ((Module.annihilator R M).liftQ f hker.ge) :=
    LinearMap.ker_eq_bot.mp (by rw [Submodule.ker_liftQ, hker, Submodule.mkQ_map_self])
  exact (associatedPrimes.subset_of_injective hemb).trans (associatedPrimes_fin_pi_subset n)

private lemma localized_prime_perfect_step {R : Type u} [CommRing R]
    [TauCeti.Ring.IsCohenMacaulay R] [Small.{v} R] {M : Type v} [AddCommGroup M] [Module R M]
    [Module.Finite R M] (hpd : projectiveDimension (ModuleCat.of R M) ≠ ⊤)
    (p : Ideal R) [p.IsPrime] (hp : (⟨p, inferInstance⟩ : PrimeSpectrum R) ∈ Module.support R M) :
    let Rp := Localization.AtPrime p; let Mp := LocalizedModule p.primeCompl M
    have : Small.{max u v} Rp := small_max _
    Module.annihilator Rp Mp = (Module.annihilator R M).map (algebraMap R Rp) ∧
    projectiveDimension (ModuleCat.of Rp Mp) =
      projectiveDimension ((ModuleCat.of R M).localizedModule p.primeCompl) ∧
    projectiveDimension (ModuleCat.of Rp Mp) ≤ projectiveDimension (ModuleCat.of R M) ∧
    ((Module.annihilator Rp Mp).height : WithBot ℕ∞) ≤ projectiveDimension (ModuleCat.of Rp Mp) ∧
    (Module.IsCohenMacaulay Rp Mp ↔ ((Module.annihilator Rp Mp).height : WithBot ℕ∞) =
      projectiveDimension (ModuleCat.of Rp Mp)) := by
  intro Rp Mp _
  have : Module.Finite Rp Mp := .of_isLocalizedModule p.primeCompl (LocalizedModule.mkLinearMap _ M)
  have : Nontrivial Mp := Module.mem_support_iff.mp hp
  have : Small.{v} Rp := small_of_surjective Localization.mkHom_surjective; have : Small.{v} Mp :=
    small_of_surjective
      (IsLocalizedModule.mk'_surjective p.primeCompl (LocalizedModule.mkLinearMap _ M))
  have hann := IsLocalizedModule.annihilator_eq_map p.primeCompl Rp
    (LocalizedModule.mkLinearMap p.primeCompl M)
  have hpd_eq := ModuleCat.projectiveDimension_eq_of_linearEquiv.{max u v, v}
    (M := ModuleCat.of Rp Mp) (N := (ModuleCat.of R M).localizedModule p.primeCompl)
    (Shrink.linearEquiv Rp Mp).symm
  have hpd_le : projectiveDimension (ModuleCat.of Rp Mp) ≤ projectiveDimension (ModuleCat.of R M) :=
    hpd_eq ▸ ModuleCat.projectiveDimension_le_projectiveDimension_of_isLocalizedModule _ _
  have hpd_ne : projectiveDimension (ModuleCat.of Rp Mp) ≠ ⊤ := fun htop ↦
    hpd (top_le_iff.mp (htop ▸ hpd_le))
  have hcmRp := TauCeti.Ring.IsCohenMacaulay.isCohenMacaulay_localization p
  exact ⟨hann, hpd_eq, hpd_le, hcmRp.height_annihilator_le_projectiveDimension.{u, max u v} hpd_ne,
    (hcmRp.perfect_tfae.{u, max u v} (M := Mp) hpd_ne).out 1 3⟩

private lemma height_map_atPrime_eq_of_const_minimalPrimes {R : Type u} [CommRing R] {I : Ideal R}
    {k : ℕ} (hk : ∀ q ∈ I.minimalPrimes, q.height = k) (p : Ideal R) [p.IsPrime] (hIp : I ≤ p) :
    (I.map (algebraMap R (Localization.AtPrime p))).height = k := by
  let Rp := Localization.AtPrime p
  obtain ⟨q, hq, hqp⟩ := Ideal.exists_minimalPrimes_le hIp; have : q.IsPrime := hq.isPrime
  have hdisj : Disjoint (p.primeCompl : Set R) q :=
    Set.disjoint_left.mpr fun _ hx hxq ↦ hx (hqp hxq)
  let Q : Ideal Rp := q.map (algebraMap R Rp)
  have : Q.IsPrime := IsLocalization.isPrime_of_isPrime_disjoint p.primeCompl Rp q ‹_› hdisj
  have hQ_under : Q.under R = q :=
    IsLocalization.under_map_of_isPrime_disjoint p.primeCompl Rp ‹_› hdisj
  have hQ_min : Q ∈ (I.map (algebraMap R Rp)).minimalPrimes := by
    rw [IsLocalization.minimalPrimes_map p.primeCompl Rp I, Set.mem_preimage, hQ_under]; exact hq
  rw [(I.map (algebraMap R Rp)).height_eq_inf_minimalPrimes]
  refine le_antisymm ((iInf₂_le Q hQ_min).trans_eq ?_) (le_iInf₂ fun P hP ↦ ?_)
  · rw [← IsLocalization.height_under p.primeCompl Q, hQ_under, hk q hq]
  · have : P.IsPrime := hP.isPrime
    rw [IsLocalization.minimalPrimes_map p.primeCompl Rp I, Set.mem_preimage] at hP
    rw [← IsLocalization.height_under p.primeCompl P, hk _ hP]

/-- **Global perfection equivalence over a Cohen–Macaulay ring.** Over a Cohen–Macaulay ring `R`,
for nonzero finitely generated `M` with `pd_R M ≠ ⊤`, perfection of `M`, global Cohen–Macaulayness
with height-unmixedness of `Ann_R M`, global Cohen–Macaulayness with constant height across
`Min_R(Ann_R M)`, and global Cohen–Macaulayness with constant local `pd` on `Supp_R M` coincide. -/
theorem TauCeti.Ring.IsCohenMacaulay.perfect_tfae {R : Type u} [CommRing R]
    [TauCeti.Ring.IsCohenMacaulay R] [Small.{v} R] {M : Type v} [AddCommGroup M] [Module R M]
    [Module.Finite R M] [Nontrivial M] (hpd : projectiveDimension (ModuleCat.of R M) ≠ ⊤) :
    [Module.IsPerfect R M,
     ∃ g : ℕ, projectiveDimension (ModuleCat.of R M) = g ∧
       Module.IsGloballyCohenMacaulay R M ∧ (Module.annihilator R M).IsHeightUnmixed g,
     Module.IsGloballyCohenMacaulay R M ∧
       ∃ k : ℕ, ∀ p ∈ (Module.annihilator R M).minimalPrimes, p.height = k,
     Module.IsGloballyCohenMacaulay R M ∧
       ∀ p : PrimeSpectrum R, p ∈ Module.support R M →
         projectiveDimension ((ModuleCat.of R M).localizedModule p.asIdeal.primeCompl) =
           projectiveDimension (ModuleCat.of R M)].TFAE := by
  let I := Module.annihilator R M; have hI : I ≠ ⊤ := Module.annihilator_ne_top_of_nontrivial
  obtain ⟨g₀, hg₀⟩ := Module.exists_nat_projectiveDimension_of_ne_top hpd
  have mem_supp : ∀ {p : Ideal R} [p.IsPrime],
      (⟨p, inferInstance⟩ : PrimeSpectrum R) ∈ Module.support R M ↔ I ≤ p := fun {_} _ ↦ by
    rw [Module.support_eq_zeroLocus, PrimeSpectrum.mem_zeroLocus, SetLike.coe_subset_coe]
  tfae_have 1 → 4 := by
    intro hperf
    have hht_I : (I.height : WithBot ℕ∞) = projectiveDimension (ModuleCat.of R M) := by
      rw [← TauCeti.Ring.IsCohenMacaulay.grade_eq_height, ← Ideal.depth_shrink.{v, u}]
      exact hperf.grade_eq_projectiveDimension
    have hstalk : ∀ (p : Ideal R) [p.IsPrime],
        (⟨p, inferInstance⟩ : PrimeSpectrum R) ∈ Module.support R M →
          Module.IsCohenMacaulay (Localization.AtPrime p) (LocalizedModule p.primeCompl M) ∧
          projectiveDimension ((ModuleCat.of R M).localizedModule p.primeCompl) =
            projectiveDimension (ModuleCat.of R M) := fun p _ hp ↦ by
      obtain ⟨hann, hpd_eq, hpd_le, hle2, hcm_iff⟩ := localized_prime_perfect_step hpd p hp
      have hle_map : I.height ≤ (I.map (algebraMap R (Localization.AtPrime p))).height := by
        rw [(I.map (algebraMap R (Localization.AtPrime p))).height_eq_inf_minimalPrimes]
        refine le_iInf₂ fun Q hQ ↦ ?_; have : Q.IsPrime := hQ.isPrime
        rw [← IsLocalization.height_under p.primeCompl Q]
        exact Ideal.height_mono (Ideal.le_comap_map.trans (Ideal.comap_mono hQ.le))
      have hle1 : (I.height : WithBot ℕ∞) ≤ ((Module.annihilator (Localization.AtPrime p)
          (LocalizedModule p.primeCompl M)).height : WithBot ℕ∞) :=
        hann ▸ WithBot.coe_le_coe.mpr hle_map
      exact ⟨hcm_iff.mpr (le_antisymm hle2 ((hpd_le.trans_eq hht_I.symm).trans hle1)),
        hpd_eq.symm.trans (le_antisymm hpd_le (hht_I.symm.trans_le (hle1.trans hle2)))⟩
    refine ⟨⟨inferInstance, inferInstance, fun p _ ↦ ?_⟩, fun p hp ↦ (hstalk p.asIdeal hp).2⟩
    by_cases hp : (⟨p, inferInstance⟩ : PrimeSpectrum R) ∈ Module.support R M
    · exact (hstalk p hp).1
    · have : Subsingleton (LocalizedModule p.primeCompl M) := Module.notMem_support_iff.mp hp
      exact Module.isCohenMacaulay_of_subsingleton
  tfae_have 4 → 2 := by
    rintro ⟨hgcm, hconst⟩
    have hunmix : I.IsUnmixed := Ideal.isUnmixed_iff_subset.mpr
      (associatedPrimes_quotient_annihilator_subset.trans_eq hgcm.associatedPrimes_eq_minimalPrimes)
    refine ⟨g₀, hg₀, hgcm, Ideal.isHeightUnmixed_iff_minimalPrimes.mpr ⟨hunmix, fun p hp ↦ ?_⟩⟩
    have : p.IsPrime := hp.isPrime; have hp_supp := mem_supp.mpr hp.le
    obtain ⟨hann, hpd_eq, _, _, hcm_iff⟩ := localized_prime_perfect_step hpd p hp_supp
    have hht_eq := hcm_iff.mp (hgcm.isCohenMacaulay_localizedModule p)
    rw [hann, hpd_eq, hconst ⟨p, inferInstance⟩ hp_supp, hg₀] at hht_eq
    have hrad := IsLocalization.AtPrime.radical_map_of_mem_minimalPrimes
      (Localization.AtPrime p) p I hp
    have hht_map : (I.map (algebraMap R (Localization.AtPrime p))).height = p.height := by
      have hrad_ht : (I.map (algebraMap R (Localization.AtPrime p))).radical.height =
          (I.map (algebraMap R (Localization.AtPrime p))).height := by
        rw [Ideal.height_eq_inf_minimalPrimes, Ideal.height_eq_inf_minimalPrimes,
          Ideal.radical_minimalPrimes]
      rw [← hrad_ht, hrad, IsLocalization.AtPrime.map_eq_maximalIdeal p (Localization.AtPrime p),
        ← WithBot.coe_inj, IsLocalRing.maximalIdeal_height_eq_ringKrullDim,
        IsLocalization.AtPrime.ringKrullDim_eq_height p (Localization.AtPrime p)]
    exact WithBot.coe_inj.mp (hht_map ▸ hht_eq)
  tfae_have 2 → 3 := fun ⟨g, _, hgcm, hunmix⟩ ↦
    ⟨hgcm, g, fun _ hp ↦ hunmix.height_eq_of_mem_minimalPrimes hp⟩
  tfae_have 3 → 1 := by
    rintro ⟨hgcm, k, hk⟩; obtain ⟨p₀, hp₀⟩ := Ideal.nonempty_minimalPrimes hI
    have hht_I : I.height = k := I.height_eq_inf_minimalPrimes ▸
      le_antisymm ((iInf₂_le p₀ hp₀).trans_eq (hk p₀ hp₀)) (le_iInf₂ fun p hp ↦ (hk p hp).ge)
    have hpd_stalk : ∀ p : PrimeSpectrum R, p ∈ Module.support R M →
        projectiveDimension ((ModuleCat.of R M).localizedModule p.asIdeal.primeCompl) = k := by
      intro p hp; have : p.asIdeal.IsPrime := p.isPrime
      obtain ⟨hann, hpd_eq, _, _, hcm_iff⟩ := localized_prime_perfect_step hpd p.asIdeal hp
      rw [← hpd_eq, ← hcm_iff.mp (hgcm.isCohenMacaulay_localizedModule p.asIdeal), hann,
        height_map_atPrime_eq_of_const_minimalPrimes hk p.asIdeal (mem_supp.mp hp)]; rfl
    have hpd_k : projectiveDimension (ModuleCat.of R M) = k := by
      rw [ModuleCat.projectiveDimension_eq_iSup_localizedModule_prime (ModuleCat.of R M)]
      refine le_antisymm (iSup_le fun p ↦ ?_)
        ((hpd_stalk ⟨p₀, hp₀.isPrime⟩ (have := hp₀.isPrime; mem_supp.mpr hp₀.le)).symm.trans_le
          (le_iSup (fun q : PrimeSpectrum R ↦
            projectiveDimension ((ModuleCat.of R M).localizedModule q.asIdeal.primeCompl))
            ⟨p₀, hp₀.isPrime⟩))
      by_cases hp : p ∈ Module.support R M
      · exact (hpd_stalk p hp).le
      · have := Module.notMem_support_iff.mp hp
        have : Subsingleton ((ModuleCat.of R M).localizedModule p.asIdeal.primeCompl) :=
          (equivShrink _).symm.subsingleton
        rw [(projectiveDimension_eq_bot_iff _).mpr (ModuleCat.isZero_of_subsingleton _)]
        exact bot_le
    refine ⟨inferInstance, inferInstance, hpd, ?_⟩
    rw [Ideal.depth_shrink, TauCeti.Ring.IsCohenMacaulay.grade_eq_height, hht_I, hpd_k]; rfl
  tfae_finish
namespace Module.IsPerfect
section GlobalConsequences
variable {R : Type u} [CommRing R] [TauCeti.Ring.IsCohenMacaulay R] [Small.{v} R]
  {M : Type v} [AddCommGroup M] [Module R M]
/-- Every perfect module over a Cohen–Macaulay ring `R` is globally Cohen–Macaulay over `R`. -/
theorem isGloballyCohenMacaulay (h : Module.IsPerfect R M) :
    Module.IsGloballyCohenMacaulay R M := by
  have := h.finite; have := h.nontrivial
  exact And.left <|
    ((TauCeti.Ring.IsCohenMacaulay.perfect_tfae h.projectiveDimension_ne_top).out 1 3).mp h

/-- Every perfect module `M` over a Cohen–Macaulay ring `R` has no embedded associated primes. -/
theorem associatedPrimes_eq_minimalPrimes (h : Module.IsPerfect R M) :
    associatedPrimes R M = (Module.annihilator R M).minimalPrimes :=
  h.isGloballyCohenMacaulay.associatedPrimes_eq_minimalPrimes

/-- For a perfect module `M` over a Cohen–Macaulay ring `R` with `pd_R M = g`, `Ann_R M` is
height-unmixed of height `g`. -/
theorem isHeightUnmixed_annihilator (h : Module.IsPerfect R M) {g : ℕ}
    (hg : projectiveDimension (ModuleCat.of R M) = g) :
    (Module.annihilator R M).IsHeightUnmixed g := by
  have := h.finite; have := h.nontrivial
  obtain ⟨g', hg', _, hunmix⟩ :=
    ((TauCeti.Ring.IsCohenMacaulay.perfect_tfae h.projectiveDimension_ne_top).out 1 2).mp h
  have hgg' : g' = g := by exact_mod_cast hg'.symm.trans hg
  exact hgg' ▸ hunmix

/-- Every associated prime `p` of a perfect module `M` over a CM ring satisfies `ht p = pd_R M`. -/
theorem height_eq_projectiveDimension_of_mem_associatedPrimes (h : Module.IsPerfect R M)
    {p : Ideal R} (hp : p ∈ associatedPrimes R M) :
    (p.height : WithBot ℕ∞) = projectiveDimension (ModuleCat.of R M) := by
  obtain ⟨g, hg⟩ := h.exists_nat_projectiveDimension
  rw [hg, (h.isHeightUnmixed_annihilator hg).height_eq_of_mem_minimalPrimes
    (h.associatedPrimes_eq_minimalPrimes ▸ hp)]; rfl
end GlobalConsequences
end Module.IsPerfect
namespace Ideal
section GlobalIdealConsequences
variable {R : Type u} [CommRing R] [TauCeti.Ring.IsCohenMacaulay R]
/-- Global perfection equivalence for proper ideals `I ≠ ⊤` of finite cyclic projective dimension
over a Cohen–Macaulay ring `R`. -/
theorem isPerfect_tfae {I : Ideal R} (hI : I ≠ ⊤)
    (hpd : projectiveDimension (ModuleCat.of R (R ⧸ I)) ≠ ⊤) :
    [I.IsPerfect,
     ∃ g : ℕ, projectiveDimension (ModuleCat.of R (R ⧸ I)) = g ∧
       TauCeti.Ring.IsCohenMacaulay (R ⧸ I) ∧ I.IsHeightUnmixed g,
     TauCeti.Ring.IsCohenMacaulay (R ⧸ I) ∧ ∃ k : ℕ, ∀ p ∈ I.minimalPrimes, p.height = k,
     TauCeti.Ring.IsCohenMacaulay (R ⧸ I) ∧
       ∀ p : PrimeSpectrum R, I ≤ p.asIdeal →
         projectiveDimension ((ModuleCat.of R (R ⧸ I)).localizedModule p.asIdeal.primeCompl) =
           projectiveDimension (ModuleCat.of R (R ⧸ I))].TFAE := by
  have : Nontrivial (R ⧸ I) := Ideal.Quotient.nontrivial_iff.mpr hI
  have ht := TauCeti.Ring.IsCohenMacaulay.perfect_tfae (R := R) (M := R ⧸ I) hpd
  have h12 : Module.IsPerfect R (R ⧸ I) ↔
      ∃ g : ℕ, projectiveDimension (ModuleCat.of R (R ⧸ I)) = g ∧
      Module.IsGloballyCohenMacaulay R (R ⧸ I) ∧
      (Module.annihilator R (R ⧸ I)).IsHeightUnmixed g := ht.out 1 2
  have h13 : Module.IsPerfect R (R ⧸ I) ↔ Module.IsGloballyCohenMacaulay R (R ⧸ I) ∧
      ∃ k : ℕ, ∀ p ∈ (Module.annihilator R (R ⧸ I)).minimalPrimes, p.height = k := ht.out 1 3
  have h14 : Module.IsPerfect R (R ⧸ I) ↔ Module.IsGloballyCohenMacaulay R (R ⧸ I) ∧
      ∀ p : PrimeSpectrum R, p ∈ Module.support R (R ⧸ I) →
        projectiveDimension ((ModuleCat.of R (R ⧸ I)).localizedModule p.asIdeal.primeCompl) =
          projectiveDimension (ModuleCat.of R (R ⧸ I)) := ht.out 1 4
  have hcm : Module.IsGloballyCohenMacaulay R (R ⧸ I) ↔ TauCeti.Ring.IsCohenMacaulay (R ⧸ I) :=
    (Module.isGloballyCohenMacaulay_restrictScalars_iff_of_surjective (R := R) (T := R ⧸ I)
      Ideal.Quotient.mk_surjective).trans Module.isGloballyCohenMacaulay_self_iff
  have hsupp : ∀ p : PrimeSpectrum R, p ∈ Module.support R (R ⧸ I) ↔ I ≤ p.asIdeal := fun p ↦ by
    rw [Module.support_eq_zeroLocus, Ideal.annihilator_quotient, PrimeSpectrum.mem_zeroLocus,
      SetLike.coe_subset_coe]
  tfae_have 1 ↔ 2 := Ideal.isPerfect_iff_isPerfect_quotient.trans <|
    h12.trans <| exists_congr fun _ ↦ and_congr_right' <| by rw [Ideal.annihilator_quotient, hcm]
  tfae_have 1 ↔ 3 := Ideal.isPerfect_iff_isPerfect_quotient.trans
    (h13.trans (by rw [Ideal.annihilator_quotient, hcm]))
  tfae_have 1 ↔ 4 := Ideal.isPerfect_iff_isPerfect_quotient.trans
    (h14.trans (and_congr hcm (forall_congr' fun p ↦ by rw [hsupp p])))
  tfae_finish

/-- For any perfect ideal `I` of a Cohen–Macaulay ring `R`, `R ⧸ I` is a Cohen–Macaulay ring. -/
theorem IsPerfect.isCohenMacaulay_quotient {I : Ideal R} (h : I.IsPerfect) :
    TauCeti.Ring.IsCohenMacaulay (R ⧸ I) := Module.isGloballyCohenMacaulay_self_iff.mp <|
  (Module.isGloballyCohenMacaulay_restrictScalars_iff_of_surjective
    (R := R) (T := R ⧸ I) Ideal.Quotient.mk_surjective).mp h.isGloballyCohenMacaulay

/-- Every perfect ideal `I` of a Cohen–Macaulay ring `R` is unmixed. -/
theorem IsPerfect.isUnmixed {I : Ideal R} (h : I.IsPerfect) : I.IsUnmixed := by
  obtain ⟨g, hg⟩ := (h : Module.IsPerfect R (R ⧸ I)).exists_nat_projectiveDimension
  have hunmix := (h : Module.IsPerfect R (R ⧸ I)).isHeightUnmixed_annihilator hg
  rw [Ideal.annihilator_quotient] at hunmix; exact hunmix.isUnmixed
end GlobalIdealConsequences
section RegularSequencePerfect
private theorem hasProjectiveDimensionLE_quotient_ofList_aux (n : ℕ) :
    ∀ {R : Type u} [CommRing R] [Small.{v} R] {rs : List R}, rs.length = n → IsWeaklyRegular R rs →
      HasProjectiveDimensionLE (ModuleCat.of R (Shrink.{v} (R ⧸ Ideal.ofList rs))) n := by
  induction n with
  | zero =>
    intro R _ _ rs hlen _; rw [List.length_eq_zero_iff.mp hlen, Ideal.ofList_nil]
    have : Module.Projective R (Shrink.{v} R) := .of_equiv (Shrink.linearEquiv R R).symm
    have : HasProjectiveDimensionLE (ModuleCat.of R (Shrink.{v} R)) 0 :=
      projective_iff_hasProjectiveDimensionLT_one.mp
        (ModuleCat.projective_of_categoryTheory_projective _)
    exact ModuleCat.hasProjectiveDimensionLE_of_linearEquiv (M := ModuleCat.of R (Shrink.{v} R))
      (N := ModuleCat.of R (Shrink.{v} (R ⧸ (⊥ : Ideal R))))
      ((Shrink.linearEquiv R R).trans ((Submodule.quotEquivOfEqBot ⊥ rfl).symm.trans
        (Shrink.linearEquiv R (R ⧸ (⊥ : Ideal R))).symm)) 0
  | succ n ih =>
    intro R _ _ rs hlen hreg; rcases rs with _ | ⟨r, rs'⟩
    · simp at hlen
    · obtain ⟨hr, hrs⟩ := (isWeaklyRegular_cons_iff' R r rs').mp hreg
      have hr_nzd : r ∈ nonZeroDivisors R := mem_nonZeroDivisors_iff_right.mpr fun a ha ↦
        hr.right_eq_zero_of_smul (by simpa [smul_eq_mul, mul_comm] using ha)
      let Rbar := R ⧸ Ideal.span {r}
      have : Small.{v} Rbar := small_of_surjective Ideal.Quotient.mk_surjective
      let eQuot : QuotSMulTop r R ≃ₗ[Rbar] Rbar :=
        { __ := Submodule.quotEquivOfEq _ _
            (by rw [← Submodule.ideal_span_singleton_smul, Ideal.smul_eq_mul, Ideal.mul_top])
          map_smul' := fun s x ↦ by
            obtain ⟨a, rfl⟩ := Ideal.Quotient.mk_surjective s
            obtain ⟨b, rfl⟩ := Submodule.Quotient.mk_surjective _ x
            exact map_mul (Ideal.Quotient.mk (Ideal.span {r})) a b }
      let Jbar : Ideal Rbar := Ideal.ofList (rs'.map (Ideal.Quotient.mk (Ideal.span {r})))
      have : HasProjectiveDimensionLE (ModuleCat.of Rbar (Shrink.{v} (Rbar ⧸ Jbar))) n :=
        ih (by simp [Nat.succ.inj hlen]) ((eQuot.isWeaklyRegular_congr _).mp hrs)
      have : IsScalarTower R Rbar (Shrink.{v} (Rbar ⧸ Jbar)) :=
        (equivShrink (Rbar ⧸ Jbar)).symm.isScalarTower R Rbar
      have : HasProjectiveDimensionLE (ModuleCat.of R (Shrink.{v} (Rbar ⧸ Jbar))) (n + 1) :=
        ModuleCat.hasProjectiveDimensionLE_of_isScalarTower_quotient hr_nzd n _
      let π : R →ₐ[R] Rbar ⧸ Jbar :=
        (Ideal.Quotient.mkₐ R Jbar).comp (Ideal.Quotient.mkₐ R (Ideal.span {r}))
      have hπ_ker : RingHom.ker (π : R →+* Rbar ⧸ Jbar) = Ideal.ofList (r :: rs') := by
        change RingHom.ker ((Ideal.Quotient.mk Jbar).comp (Ideal.Quotient.mk _)) = _
        rw [← RingHom.comap_ker, Ideal.mk_ker, show Jbar = _ from (Ideal.map_ofList _ rs').symm,
          Ideal.comap_map_of_surjective _ Ideal.Quotient.mk_surjective,
          ← RingHom.ker_eq_comap_bot, Ideal.mk_ker, Ideal.ofList_cons, sup_comm]
      have hπ_surj : Function.Surjective π :=
        Ideal.Quotient.mk_surjective.comp Ideal.Quotient.mk_surjective
      let eR : (R ⧸ Ideal.ofList (r :: rs')) ≃ₗ[R] (Rbar ⧸ Jbar) :=
        ((Ideal.quotientEquivAlgOfEq R hπ_ker.symm).trans
          (Ideal.quotientKerAlgEquivOfSurjective (f := π) hπ_surj)).toLinearEquiv
      exact ModuleCat.hasProjectiveDimensionLE_of_linearEquiv
        (M := ModuleCat.of R (Shrink.{v} (Rbar ⧸ Jbar)))
        (N := ModuleCat.of R (Shrink.{v} (R ⧸ Ideal.ofList (r :: rs'))))
        ((Shrink.linearEquiv R (Rbar ⧸ Jbar)).trans
          (eR.symm.trans (Shrink.linearEquiv R (R ⧸ Ideal.ofList (r :: rs'))).symm)) (n + 1)

/-- Over any commutative ring `R`, `Shrink.{v} (R ⧸ Ideal.ofList rs)` has `pd ≤ rs.length` when
`rs` is weakly regular. -/
theorem hasProjectiveDimensionLE_quotient_ofList_of_isWeaklyRegular {R : Type u} [CommRing R]
    [Small.{v} R] {rs : List R} (hreg : IsWeaklyRegular R rs) :
    HasProjectiveDimensionLE (ModuleCat.of R (Shrink.{v} (R ⧸ Ideal.ofList rs))) rs.length :=
  hasProjectiveDimensionLE_quotient_ofList_aux rs.length rfl hreg

/-- Over any commutative ring `R`, `pd_R(R ⧸ Ideal.ofList rs) ≤ rs.length` when `rs` is weakly
regular. -/
theorem projectiveDimension_quotient_ofList_le_of_isWeaklyRegular {R : Type u} [CommRing R]
    {rs : List R} (hreg : IsWeaklyRegular R rs) :
    projectiveDimension (ModuleCat.of R (R ⧸ Ideal.ofList rs)) ≤ rs.length := by
  have := hasProjectiveDimensionLE_quotient_ofList_of_isWeaklyRegular.{u, u} hreg
  exact (projectiveDimension_le_iff _ rs.length).mpr <|
    ModuleCat.hasProjectiveDimensionLE_of_linearEquiv
      (M := ModuleCat.of R (Shrink.{u} (R ⧸ Ideal.ofList rs)))
      (N := ModuleCat.of R (R ⧸ Ideal.ofList rs))
      (Shrink.linearEquiv R (R ⧸ Ideal.ofList rs)) rs.length

/-- Over a Noetherian ring `R`, `pd_R(R ⧸ Ideal.ofList rs) = rs.length` for `R`-regular `rs`. -/
theorem projectiveDimension_quotient_ofList_eq_length_of_isRegular {R : Type u} [CommRing R]
    [IsNoetherianRing R] {rs : List R} (hreg : IsRegular R rs) :
    projectiveDimension (ModuleCat.of R (R ⧸ Ideal.ofList rs)) = rs.length := by
  have hI : Ideal.ofList rs ≠ ⊤ := fun htop ↦
    hreg.top_ne_smul (by rw [Ideal.smul_eq_mul, Ideal.mul_top, htop])
  have hle := projectiveDimension_quotient_ofList_le_of_isWeaklyRegular hreg.toIsWeaklyRegular
  have hpd_ne := (hle.trans_lt (WithBot.coe_lt_coe.mpr (ENat.natCast_lt_top rs.length))).ne
  exact le_antisymm hle ((WithBot.coe_le_coe.mpr <|
    (Ideal.ofList rs).length_le_depth_of_isWeaklyRegular (ModuleCat.of R R) rs
      hreg.toIsWeaklyRegular fun _ hr ↦ Ideal.subset_span hr).trans
    (Ideal.depth_self_le_projectiveDimension_quotient hI hpd_ne))

/-- Over a Noetherian ring `R`, `(Ideal.ofList rs).depth R = rs.length` for `R`-regular `rs`. -/
theorem depth_ofList_eq_length_of_isRegular {R : Type u} [CommRing R] [IsNoetherianRing R]
    {rs : List R} (hreg : IsRegular R rs) :
    (Ideal.ofList rs).depth (ModuleCat.of R R) = rs.length := by
  have hI : Ideal.ofList rs ≠ ⊤ := fun htop ↦
    hreg.top_ne_smul (by rw [Ideal.smul_eq_mul, Ideal.mul_top, htop])
  have hpd_eq := projectiveDimension_quotient_ofList_eq_length_of_isRegular hreg
  exact le_antisymm (WithBot.coe_le_coe.mp <|
    (Ideal.depth_self_le_projectiveDimension_quotient hI
      (hpd_eq ▸ (WithBot.coe_lt_coe.mpr (ENat.natCast_lt_top rs.length)).ne)).trans_eq hpd_eq)
    ((Ideal.ofList rs).length_le_depth_of_isWeaklyRegular (ModuleCat.of R R) rs
      hreg.toIsWeaklyRegular fun _ hr ↦ Ideal.subset_span hr)

/-- Over a Noetherian ring `R`, `Ideal.ofList rs` is perfect for every `R`-regular sequence `rs`. -/
theorem isPerfect_ofList_of_isRegular {R : Type u} [CommRing R] [IsNoetherianRing R]
    {rs : List R} (hreg : IsRegular R rs) : (Ideal.ofList rs).IsPerfect := by
  have hI : Ideal.ofList rs ≠ ⊤ := fun htop ↦
    hreg.top_ne_smul (by rw [Ideal.smul_eq_mul, Ideal.mul_top, htop])
  have hpd := projectiveDimension_quotient_ofList_eq_length_of_isRegular hreg
  have hgrade := depth_ofList_eq_length_of_isRegular hreg
  exact Ideal.isPerfect_iff.mpr ⟨hI,
    hpd ▸ (WithBot.coe_lt_coe.mpr (ENat.natCast_lt_top rs.length)).ne, by rw [hgrade, hpd]; rfl⟩
end RegularSequencePerfect
end Ideal

/-! ### 5. Perfect vs. imperfect ideal witnesses -/
private lemma isPerfect_and_depth_and_pd_of_ofList_eq {R : Type u} [CommRing R] [IsNoetherianRing R]
    {rs : List R} (hreg : IsRegular R rs) {I : Ideal R} (hof : Ideal.ofList rs = I) :
    I ≠ ⊤ ∧ I.IsPerfect ∧ I.depth (ModuleCat.of R R) = rs.length ∧
      projectiveDimension (ModuleCat.of R (R ⧸ I)) = rs.length := by
  have hperf : I.IsPerfect := hof ▸ Ideal.isPerfect_ofList_of_isRegular hreg
  refine ⟨hperf.ne_top, hperf,
    by simpa [hof] using Ideal.depth_ofList_eq_length_of_isRegular hreg, ?_⟩
  rw [← ModuleCat.projectiveDimension_eq_of_linearEquiv (M := ModuleCat.of R (R ⧸ Ideal.ofList rs))
    (N := ModuleCat.of R (R ⧸ I)) (Submodule.quotEquivOfEq _ _ hof)]
  exact Ideal.projectiveDimension_quotient_ofList_eq_length_of_isRegular hreg

/-- Over `ℤ`, `(2) = Ideal.span {(2 : ℤ)}` is proper and perfect with grade `1` and `pd = 1`. -/
theorem Ideal.isPerfect_span_two_int :
    Ideal.span {(2 : ℤ)} ≠ ⊤ ∧ (Ideal.span {(2 : ℤ)}).IsPerfect ∧
      (Ideal.span {(2 : ℤ)}).depth (ModuleCat.of ℤ ℤ) = 1 ∧
      projectiveDimension (ModuleCat.of ℤ (ℤ ⧸ Ideal.span {(2 : ℤ)})) = 1 := by
  refine isPerfect_and_depth_and_pd_of_ofList_eq ⟨(isWeaklyRegular_singleton_iff ℤ (2 : ℤ)).mpr
    (IsSMulRegular.of_ne_zero (by decide)), fun htop ↦ ?_⟩ (Ideal.ofList_singleton 2)
  rw [Ideal.ofList_singleton, Ideal.smul_eq_mul, Ideal.mul_top] at htop
  obtain ⟨k, hk⟩ := Ideal.mem_span_singleton.mp ((Ideal.eq_top_iff_one _).mp htop.symm); omega
namespace MvPolynomial
/-- Polynomial perfect-ideal witness: over `R = ℚ[X₀, X₁]`, `Ideal.span {X 0, X 1}` is proper and
perfect with grade `2` and cyclic projective dimension `2`. -/
theorem isPerfect_span_X_zero_X_one_rat :
    let R := MvPolynomial (Fin 2) ℚ; let m₀ : Ideal R := Ideal.span {X 0, X 1}
    m₀ ≠ ⊤ ∧ m₀.IsPerfect ∧ m₀.depth (ModuleCat.of R R) = 2 ∧
      projectiveDimension (ModuleCat.of R (R ⧸ m₀)) = 2 := by
  intro R m₀
  have hreg : IsRegular R [(X (0 : Fin 2) : R), X 1] := by
    simpa using isRegular_map_X (R := ℚ) ([0, 1] : List (Fin 2)) (by decide)
  exact isPerfect_and_depth_and_pd_of_ofList_eq hreg (by
    rw [Ideal.ofList_cons, Ideal.ofList_singleton, ← Ideal.span_union, Set.singleton_union])

/-- Imperfect polynomial ideal with embedded prime: over `R = ℚ[X₀, X₁]`, the proper ideal
`J = Ideal.span {X 0 ^ 2, X 0 * X 1}` satisfies `grade_R(J, R) = ht_R(J) = 1 < 2 = pd_R(R ⧸ J)`,
so `J` is not perfect and `R ⧸ J` is not globally Cohen–Macaulay. -/
theorem span_X_zero_sq_mul_not_isPerfect_rat :
    let R := MvPolynomial (Fin 2) ℚ; let J : Ideal R := Ideal.span {X 0 ^ 2, X 0 * X 1}
    J ≠ ⊤ ∧ J.depth (ModuleCat.of R R) = 1 ∧ J.height = 1 ∧
      projectiveDimension (ModuleCat.of R (R ⧸ J)) = 2 ∧
      ¬ J.IsPerfect ∧ ¬ Module.IsGloballyCohenMacaulay R (R ⧸ J) := by
  intro R J
  obtain ⟨hJ_ne_top, hJ_ht, ⟨hm0_ass, _⟩, hJ_not_unmix⟩ :=
    span_X_zero_sq_mul_embedded_and_not_isUnmixed_rat
  have hJ_grade : J.depth (ModuleCat.of R R) = 1 :=
    (TauCeti.Ring.IsCohenMacaulay.grade_eq_height J).trans hJ_ht
  have hpd_le : projectiveDimension (ModuleCat.of R (R ⧸ J)) ≤ 2 :=
    (ModuleCat.projectiveDimension_le_ringKrullDim _).trans_eq <| by
      rw [MvPolynomial.ringKrullDim_of_isNoetherianRing_of_finite, ringKrullDim_eq_zero_of_field,
        Nat.card_fin, zero_add]; rfl
  let m₀ : Ideal R := Ideal.span {X 0, X 1}; have hm0_prime : m₀.IsPrime := hm0_ass.isPrime
  let Rm := Localization.AtPrime m₀; let Qm := LocalizedModule m₀.primeCompl (R ⧸ J)
  have hdepth0 : IsLocalRing.depth (ModuleCat.of Rm Qm) = 0 :=
    (Ideal.FG.depth_localizedModule_eq_zero_iff (IsNoetherian.noetherian m₀)).mpr hm0_ass
  have : Nontrivial Qm := not_subsingleton_iff_nontrivial.mp fun _ ↦
    ENat.zero_ne_top (hdepth0.symm.trans (IsLocalRing.depth_eq_top_of_subsingleton _))
  have : Module.Finite Rm Qm := .of_isLocalizedModule m₀.primeCompl
    (LocalizedModule.mkLinearMap _ _)
  have hpd_loc_le : projectiveDimension (ModuleCat.of Rm Qm) ≤
      projectiveDimension (ModuleCat.of R (R ⧸ J)) :=
    (ModuleCat.projectiveDimension_eq_of_linearEquiv (M := ModuleCat.of Rm Qm)
      (N := (ModuleCat.of R (R ⧸ J)).localizedModule m₀.primeCompl)
      (Shrink.linearEquiv Rm Qm).symm).trans_le
      (ModuleCat.projectiveDimension_le_projectiveDimension_of_isLocalizedModule m₀.primeCompl _)
  have hab := ModuleCat.projectiveDimension_add_depth_eq_depth (ModuleCat.of Rm Qm) (fun htop ↦
    (hpd_le.trans_lt (WithBot.coe_lt_coe.mpr (ENat.natCast_lt_top 2))).ne
      (top_le_iff.mp (htop ▸ hpd_loc_le)))
  rw [hdepth0, WithBot.coe_zero, add_zero,
    (TauCeti.Ring.IsCohenMacaulay.isCohenMacaulay_localization m₀).depth_eq,
    Module.supportDim_self_eq_ringKrullDim, IsLocalization.AtPrime.ringKrullDim_eq_height m₀ Rm,
    (isPerfect_span_X_zero_X_one_rat.2.2.1.symm.trans
      (TauCeti.Ring.IsCohenMacaulay.grade_eq_height m₀)).symm] at hab
  have hpd_eq : projectiveDimension (ModuleCat.of R (R ⧸ J)) = 2 :=
    le_antisymm hpd_le (hab.symm.trans_le hpd_loc_le)
  have hnot_gcm : ¬ Module.IsGloballyCohenMacaulay R (R ⧸ J) := fun hgcm ↦ by
    have heq := hgcm.associatedPrimes_eq_minimalPrimes
    rw [Ideal.annihilator_quotient] at heq; exact hJ_not_unmix (Ideal.isUnmixed_iff.mpr heq)
  refine ⟨hJ_ne_top, hJ_grade, hJ_ht, hpd_eq, fun hperf ↦ ?_, hnot_gcm⟩
  have heq := hperf.grade_eq_projectiveDimension; rw [hJ_grade, hpd_eq] at heq; revert heq; decide
end MvPolynomial
section ProductWitness
/-- Binary Cartesian products of regular commutative rings are regular. -/
theorem IsRegularRing.prod {R : Type u} {S : Type v} [CommRing R] [CommRing S]
    [IsRegularRing R] [IsRegularRing S] : IsRegularRing (R × S) := by
  refine isRegularRing_iff.mpr fun P hP ↦ ?_
  rcases (Ideal.ideal_prod_prime P).mp hP with ⟨p, _, rfl⟩ | ⟨q, _, rfl⟩
  · exact IsRegularLocalRing.of_ringEquiv (Ideal.prodLocalizationInlEquiv (S := S) p).symm
  · exact IsRegularLocalRing.of_ringEquiv (Ideal.prodLocalizationInrEquiv (R := R) q).symm
namespace Ideal
/-- Explicit ring isomorphism `(ℚ × Polynomial ℚ) ⧸ (⊥ × (X)) ≃+* ℚ × ℚ`. -/
noncomputable def quotientProdBotSpanXEquivRat : ((ℚ × Polynomial ℚ) ⧸
      Ideal.prod (⊥ : Ideal ℚ) (Ideal.span ({Polynomial.X} : Set (Polynomial ℚ)))) ≃+* ℚ × ℚ :=
  let I := Ideal.prod (⊥ : Ideal ℚ) (Ideal.span ({Polynomial.X} : Set (Polynomial ℚ)))
  let φ : ℚ × Polynomial ℚ →+* ℚ × ℚ := (RingHom.fst ℚ (Polynomial ℚ)).prod
    ((Polynomial.evalRingHom 0).comp (RingHom.snd ℚ (Polynomial ℚ)))
  have hle : ∀ x ∈ I, φ x = 0 := fun ⟨a, f⟩ h ↦ by
    obtain ⟨ha, hf⟩ := (Ideal.mem_prod _ _).mp h
    exact Prod.ext (Ideal.mem_bot.mp ha)
      ((Polynomial.coeff_zero_eq_eval_zero f).symm.trans
        (Polynomial.X_dvd_iff.mp (Ideal.mem_span_singleton.mp hf)))
  { toFun := Ideal.Quotient.lift I φ hle
    invFun := fun y ↦ Ideal.Quotient.mk I (y.1, Polynomial.C y.2)
    left_inv := fun z ↦ by
      obtain ⟨⟨a, f⟩, rfl⟩ := Ideal.Quotient.mk_surjective z
      change Ideal.Quotient.mk I (a, Polynomial.C (f.eval 0)) = Ideal.Quotient.mk I (a, f)
      exact Ideal.Quotient.eq.mpr ((Ideal.mem_prod _ _).mpr ⟨Ideal.mem_bot.mpr (sub_self a),
        Ideal.mem_span_singleton.mpr (Polynomial.X_dvd_iff.mpr <| by
          change (Polynomial.C (f.eval 0) - f).coeff 0 = 0
          rw [Polynomial.coeff_zero_eq_eval_zero, Polynomial.eval_sub, Polynomial.eval_C,
            sub_self])⟩)
    right_inv := fun y ↦ Prod.ext rfl Polynomial.eval_C
    map_mul' := map_mul _, map_add' := map_add _ }

/-- Forward evaluation of `Ideal.quotientProdBotSpanXEquivRat` on quotient classes. -/
@[simp, grind =] theorem quotientProdBotSpanXEquivRat_mk (x : ℚ × Polynomial ℚ) :
    quotientProdBotSpanXEquivRat (Ideal.Quotient.mk
      (Ideal.prod (⊥ : Ideal ℚ) (Ideal.span ({Polynomial.X} : Set (Polynomial ℚ)))) x) =
      (x.1, x.2.eval 0) := rfl

/-- Inverse evaluation of `Ideal.quotientProdBotSpanXEquivRat` on pairs in `ℚ × ℚ`. -/
@[simp, grind =] theorem quotientProdBotSpanXEquivRat_symm_apply (y : ℚ × ℚ) :
    quotientProdBotSpanXEquivRat.symm y = Ideal.Quotient.mk
      (Ideal.prod (⊥ : Ideal ℚ) (Ideal.span ({Polynomial.X} : Set (Polynomial ℚ))))
      (y.1, Polynomial.C y.2) := rfl

/-- **Necessity of height-unmixedness in global perfection.** Over `R = ℚ × Polynomial ℚ`,
`I = Ideal.prod ⊥ (Ideal.span {Polynomial.X})` has `R ⧸ I` globally CM over `R` with `pd = 1`,
minimal primes `⊥ × ⊤` (`ht = 0`) and `⊤ × (X)` (`ht = 1`), and `grade = ht = 0 < 1`, so `I` is
not perfect. -/
theorem prod_bot_span_X_not_isPerfect_rat :
    let R := ℚ × Polynomial ℚ; let mX : Ideal (Polynomial ℚ) := Ideal.span {Polynomial.X}
    let I : Ideal R := Ideal.prod ⊥ mX; let p₁ : Ideal R := Ideal.prod ⊥ ⊤
    let p₂ : Ideal R := Ideal.prod ⊤ mX
    IsRegularRing R ∧ TauCeti.Ring.IsCohenMacaulay R ∧ I ≠ ⊤ ∧
      Module.IsGloballyCohenMacaulay R (R ⧸ I) ∧
      I.minimalPrimes = {p₁, p₂} ∧ p₁.height = 0 ∧ p₂.height = 1 ∧
      I.depth (ModuleCat.of R R) = 0 ∧ I.height = 0 ∧
      projectiveDimension (ModuleCat.of R (R ⧸ I)) = 1 ∧ ¬ I.IsPerfect := by
  intro R mX I p₁ p₂; have hregR : IsRegularRing R := IsRegularRing.prod
  have hI_ne_top : I ≠ ⊤ := Ideal.Quotient.nontrivial_iff.mp
    quotientProdBotSpanXEquivRat.toEquiv.nontrivial
  have hgcm : Module.IsGloballyCohenMacaulay R (R ⧸ I) :=
    (Module.isGloballyCohenMacaulay_restrictScalars_iff_of_surjective (R := R) (T := R ⧸ I)
      Ideal.Quotient.mk_surjective).mpr (Module.isGloballyCohenMacaulay_self_iff.mpr
        quotientProdBotSpanXEquivRat.symm.isCohenMacaulay)
  have hmX_ker : RingHom.ker (Polynomial.evalRingHom (0 : ℚ)) = mX := by
    ext f; simp [mX, Ideal.mem_span_singleton, Polynomial.X_dvd_iff,
      Polynomial.coeff_zero_eq_eval_zero]
  have hmX_max : mX.IsMaximal := hmX_ker ▸
    RingHom.ker_isMaximal_of_surjective (Polynomial.evalRingHom (0 : ℚ))
      fun q ↦ ⟨Polynomial.C q, Polynomial.eval_C⟩
  have hmX_prime : mX.IsPrime := hmX_max.isPrime; have hp1_prime : p₁.IsPrime :=
    Ideal.isPrime_ideal_prod_top; have hp2_prime : p₂.IsPrime := Ideal.isPrime_ideal_prod_top'
  have hprime_over : ∀ {P : Ideal R}, P.IsPrime → I ≤ P → P = p₁ ∨ P = p₂ := fun {P} hP hIP ↦ by
    rcases (Ideal.ideal_prod_prime P).mp hP with ⟨p, hp, rfl⟩ | ⟨q, hq, rfl⟩
    · exact Or.inl (congrArg (Ideal.prod · ⊤) ((Ideal.eq_bot_or_top p).resolve_right hp.ne_top))
    · refine Or.inr (congrArg (Ideal.prod ⊤) (hmX_max.eq_of_le hq.ne_top fun f hf ↦ ?_).symm)
      exact ((Ideal.mem_prod _ _).mp (hIP (x := ((0 : ℚ), f))
        ((Ideal.mem_prod _ _).mpr ⟨Ideal.zero_mem _, hf⟩))).2
  have hp1_not_le_p2 : ¬ p₁ ≤ p₂ := fun hle ↦ hmX_prime.ne_top <| (Ideal.eq_top_iff_one _).mpr
    (((Ideal.mem_prod _ _).mp (hle (x := ((0 : ℚ), (1 : Polynomial ℚ)))
      ((Ideal.mem_prod _ _).mpr ⟨Ideal.zero_mem _, trivial⟩))).2)
  have hp2_not_le_p1 : ¬ p₂ ≤ p₁ := fun hle ↦ one_ne_zero <| Ideal.mem_bot.mp
    (((Ideal.mem_prod _ _).mp (hle (x := ((1 : ℚ), (0 : Polynomial ℚ)))
      ((Ideal.mem_prod _ _).mpr ⟨trivial, Ideal.zero_mem _⟩))).1)
  have hmin : I.minimalPrimes = {p₁, p₂} := by
    ext P; simp only [Set.mem_insert_iff, Set.mem_singleton_iff]
    refine ⟨fun hP ↦ hprime_over hP.isPrime hP.le, ?_⟩; rintro (rfl | rfl)
    · exact ⟨⟨hp1_prime, Ideal.prod_mono le_rfl le_top⟩, fun Q ⟨hQ, hIQ⟩ hQp1 ↦
        (hprime_over hQ hIQ).elim (· ▸ le_rfl) fun h ↦ (hp2_not_le_p1 (h ▸ hQp1)).elim⟩
    · exact ⟨⟨hp2_prime, Ideal.prod_mono bot_le le_rfl⟩, fun Q ⟨hQ, hIQ⟩ hQp2 ↦
        (hprime_over hQ hIQ).elim (fun h ↦ (hp1_not_le_p2 (h ▸ hQp2)).elim) (· ▸ le_rfl)⟩
  have hp1_ht : p₁.height = 0 := WithBot.coe_inj.mp <|
    (IsLocalization.AtPrime.ringKrullDim_eq_height p₁ (Localization.AtPrime p₁)).symm.trans <| by
      rw [ringKrullDim_eq_of_ringEquiv (Ideal.prodLocalizationInlEquiv (⊥ : Ideal ℚ)),
        IsLocalization.AtPrime.ringKrullDim_eq_height (⊥ : Ideal ℚ), Ideal.height_bot]
  have hmX_ht : mX.height = 1 := Ideal.height_span_singleton_eq_one_of_mem_nonZeroDivisors
    (mem_nonZeroDivisors_of_ne_zero Polynomial.X_ne_zero)
    fun hu ↦ hmX_prime.ne_top (Ideal.span_singleton_eq_top.mpr hu)
  have hp2_ht : p₂.height = 1 := WithBot.coe_inj.mp <|
    (IsLocalization.AtPrime.ringKrullDim_eq_height p₂ (Localization.AtPrime p₂)).symm.trans <| by
      rw [ringKrullDim_eq_of_ringEquiv (Ideal.prodLocalizationInrEquiv (R := ℚ) mX),
        IsLocalization.AtPrime.ringKrullDim_eq_height mX, hmX_ht]
  have hI_ht : I.height = 0 := nonpos_iff_eq_zero.mp
    ((Ideal.height_mono (Ideal.prod_mono le_rfl le_top)).trans_eq hp1_ht)
  have hI_grade : I.depth (ModuleCat.of R R) = 0 :=
    (TauCeti.Ring.IsCohenMacaulay.grade_eq_height I).trans hI_ht
  have hdim_poly : ringKrullDim (Polynomial ℚ) = 1 := by
    rw [Polynomial.ringKrullDim_of_isNoetherianRing, ringKrullDim_eq_zero_of_field, zero_add]
  have hpd_le : projectiveDimension (ModuleCat.of R (R ⧸ I)) ≤ 1 :=
    (projectiveDimension_le_iff _ 1).mpr <|
      (ModuleCat.hasProjectiveDimensionLE_iff_forall_primeSpectrum 1 _).mpr fun ⟨Q, hQ⟩ ↦ by
        refine TauCeti.IsRegularLocalRing.hasProjectiveDimensionLE ?_ _
        rcases (Ideal.ideal_prod_prime Q).mp hQ with ⟨p, hp, rfl⟩ | ⟨q, hq, rfl⟩
        · have : p.IsPrime := hp
          rw [ringKrullDim_eq_of_ringEquiv (Ideal.prodLocalizationInlEquiv p),
            IsLocalization.AtPrime.ringKrullDim_eq_height p]
          exact (Ideal.height_le_ringKrullDim_of_isPrime.trans_eq
            (ringKrullDim_eq_zero_of_field (F := ℚ))).trans zero_le_one
        · have : q.IsPrime := hq
          rw [ringKrullDim_eq_of_ringEquiv (Ideal.prodLocalizationInrEquiv q),
            IsLocalization.AtPrime.ringKrullDim_eq_height q]
          exact Ideal.height_le_ringKrullDim_of_isPrime.trans_eq hdim_poly
  have hnot_proj : ¬ Projective (ModuleCat.of R (R ⧸ I)) := fun _ ↦ by
    have : Module.Projective R (R ⧸ I) := (ModuleCat.of R (R ⧸ I)).projective_of_module_projective
    obtain ⟨s, hs⟩ := Module.projective_lifting_property I.mkQ .id (Submodule.mkQ_surjective I)
    let z : R := s (Ideal.Quotient.mk I 1)
    have hmem : ((0 : ℚ), (Polynomial.X : Polynomial ℚ)) ∈ I :=
      (Ideal.mem_prod _ _).mpr ⟨Ideal.zero_mem _, Ideal.mem_span_singleton_self _⟩
    have hz_kill : ((0 : ℚ), (Polynomial.X : Polynomial ℚ)) • z = 0 := by
      rw [← s.map_smul, show ((0 : ℚ), Polynomial.X) • Ideal.Quotient.mk I 1 =
          Ideal.Quotient.mk I (((0 : ℚ), Polynomial.X) * 1) from rfl,
        mul_one, Ideal.Quotient.eq_zero_iff_mem.mpr hmem, map_zero]
    have hz2 : z.2 = 0 := (mul_eq_zero.mp (congrArg Prod.snd hz_kill)).resolve_left
      Polynomial.X_ne_zero
    have hsz : Ideal.Quotient.mk I z = Ideal.Quotient.mk I 1 := LinearMap.congr_fun hs _
    have hs1 := congrArg quotientProdBotSpanXEquivRat hsz
    rw [quotientProdBotSpanXEquivRat_mk, quotientProdBotSpanXEquivRat_mk, hz2,
      Polynomial.eval_zero, Prod.snd_one, Polynomial.eval_one] at hs1
    exact zero_ne_one (congrArg Prod.snd hs1)
  have hpd_eq : projectiveDimension (ModuleCat.of R (R ⧸ I)) = 1 := le_antisymm hpd_le <|
    (projectiveDimension_ge_iff _ 1).mpr fun hlt ↦
      hnot_proj (projective_iff_hasProjectiveDimensionLT_one.mpr hlt)
  refine ⟨hregR, inferInstance, hI_ne_top, hgcm, hmin, hp1_ht, hp2_ht, hI_grade, hI_ht, hpd_eq,
    fun hperf ↦ ?_⟩
  have heq := hperf.grade_eq_projectiveDimension; rw [hI_grade, hpd_eq] at heq; revert heq; decide
end Ideal
end ProductWitness
end
