module

public import PaperLib.RingTheory.Depth.Bass
public import PaperLib.RingTheory.LocalRing.AnalyticallyReducedCanonical

import PaperLib.RingTheory.Depth.Gorenstein
import PaperLib.RingTheory.Gorenstein.IwanagaGorenstein
import Mathlib.Algebra.Module.SpanRankOperations
import Mathlib.RingTheory.KrullDimension.PID
import TauCeti.RingTheory.DiscreteValuationRing.IntegrallyClosed
import Mathlib.RingTheory.DiscreteValuationRing.TFAE

/-!
# One-Dimensional Almost Gorenstein Local Rings

This module develops Barucci–Fröberg and Goto–Matsuoka–Phuong one-dimensional almost Gorenstein
local rings (`IsLocalRing.IsAlmostGorenstein`):

1. **Definition and invariance**: a commutative local ring `(R, 𝔪)` is *almost Gorenstein* if it is
   Noetherian, Cohen–Macaulay, of Krull dimension `1`, and admits a canonical ideal `ω : Ideal R`
   with a minimal reduction `z ∈ ω` (`ω ^ (n + 1) = (z) * ω ^ n`) such that `𝔪 * ω ≤ (z)`. We prove
   definitional API, ring-isomorphism invariance (`isAlmostGorenstein_of_ringEquiv`,
   `isAlmostGorenstein_congr`), and that every 1-dimensional Noetherian Iwanaga–Gorenstein local
   ring is almost Gorenstein (`isAlmostGorenstein_of_isIwanagaGorenstein`).
2. **Canonical generator count and Cohen–Macaulay type**: for any 1-dimensional Noetherian
   Cohen–Macaulay local ring `(R, 𝔪)` and canonical ideal `ω : Ideal R`, Jäger duality identifies
   `ω.spanFinrank` with `IsLocalRing.moduleType (ModuleCat.of R R)`
   (`spanFinrank_eq_moduleType_of_isCanonical`).
3. **Analytically reduced characterizations**: over a 1-dimensional Noetherian analytically reduced
   local domain `(R, 𝔪)` with normalization `Rbar` and conductor `𝔠`, almost Gorenstein rings
   satisfy the Barucci–Fröberg type-conductor-genus identity
   `ℓ(R / 𝔠) + r(R) = ℓ(Rbar / R) + 1`, and are characterized by the existence of a normalized
   canonical fractional ideal `1 ≤ ω₀ ≤ Rbar` with `𝔪 * ω₀ ≤ 1`
   (`isAlmostGorenstein_iff_exists_normalized_canonical`).
4. **Concrete witnesses**: `PowerSeries ℚ` is almost Gorenstein, whereas `ℚ` is not.

## Main declarations

- `IsLocalRing.IsAlmostGorenstein`, `IsLocalRing.isAlmostGorenstein_def`,
  `IsLocalRing.isAlmostGorenstein_iff`, `IsLocalRing.isAlmostGorenstein_of_ringEquiv`,
  `IsLocalRing.isAlmostGorenstein_congr`, `IsLocalRing.isAlmostGorenstein_of_isIwanagaGorenstein`.
- `IsLocalRing.spanFinrank_eq_moduleType_of_isCanonical`.
- `IsLocalRing.IsAlmostGorenstein.length_conductor_add_moduleType_eq`,
  `IsLocalRing.isAlmostGorenstein_of_normalized_canonical`,
  `IsLocalRing.isAlmostGorenstein_iff_exists_normalized_canonical`.
- `IsLocalRing.isAlmostGorenstein_powerSeries_rat`,
  `IsLocalRing.not_isAlmostGorenstein_rat`: positive and negative witnesses.

## References

* Alessio Moscariello, *On the boundedness of the type of an almost Gorenstein monomial curve in
  $\mathbb{A}^5$*, arXiv:2208.14100 (2022) (source licensed under CC BY 4.0).
-/

public section

open scoped nonZeroDivisors Pointwise

namespace IsLocalRing

section DefinitionAndInvariance

/-- A commutative local ring `(R, 𝔪)` is *almost Gorenstein* (in dimension one) if `R` is
Noetherian, Cohen–Macaulay, of Krull dimension `1`, and admits a canonical ideal `ω : Ideal R` with
a reduction `z ∈ ω` (`ω ^ (n + 1) = Ideal.span {z} * ω ^ n`) such that `𝔪 * ω ≤ Ideal.span {z}`. -/
def IsAlmostGorenstein (R : Type*) [CommRing R] [IsLocalRing R] : Prop :=
  IsNoetherianRing R ∧ TauCeti.Ring.IsCohenMacaulay R ∧ ringKrullDim R = 1 ∧
    ∃ (ω : Ideal R) (z : R),
      PaperLib.FractionalIdeal.IsCanonical (ω : FractionalIdeal R⁰ (FractionRing R)) ∧
        z ∈ ω ∧ (∃ n : ℕ, ω ^ (n + 1) = Ideal.span {z} * ω ^ n) ∧
        maximalIdeal R * ω ≤ Ideal.span {z}

/-- Definitional unfolding of `IsLocalRing.IsAlmostGorenstein`. -/
theorem isAlmostGorenstein_def (R : Type*) [CommRing R] [IsLocalRing R] :
    IsAlmostGorenstein R =
      (IsNoetherianRing R ∧ TauCeti.Ring.IsCohenMacaulay R ∧ ringKrullDim R = 1 ∧
        ∃ (ω : Ideal R) (z : R),
          PaperLib.FractionalIdeal.IsCanonical (ω : FractionalIdeal R⁰ (FractionRing R)) ∧
            z ∈ ω ∧ (∃ n : ℕ, ω ^ (n + 1) = Ideal.span {z} * ω ^ n) ∧
            maximalIdeal R * ω ≤ Ideal.span {z}) := by
  rfl

/-- Logical characterization of `IsLocalRing.IsAlmostGorenstein`. -/
theorem isAlmostGorenstein_iff (R : Type*) [CommRing R] [IsLocalRing R] :
    IsAlmostGorenstein R ↔
      IsNoetherianRing R ∧ TauCeti.Ring.IsCohenMacaulay R ∧ ringKrullDim R = 1 ∧
        ∃ (ω : Ideal R) (z : R),
          PaperLib.FractionalIdeal.IsCanonical (ω : FractionalIdeal R⁰ (FractionRing R)) ∧
            z ∈ ω ∧ (∃ n : ℕ, ω ^ (n + 1) = Ideal.span {z} * ω ^ n) ∧
            maximalIdeal R * ω ≤ Ideal.span {z} :=
  Iff.rfl

private lemma ringEquiv_map_nonZeroDivisors {R S : Type*} [CommRing R] [CommRing S]
    (e : R ≃+* S) : Submonoid.map e.toMonoidHom R⁰ = S⁰ := by
  ext s
  simp only [Submonoid.mem_map]
  refine ⟨fun ⟨r, hr, hrs⟩ ↦ hrs ▸ mem_nonZeroDivisors_iff_left.mpr fun y hy ↦ ?_,
    fun hs ↦ ⟨e.symm s, mem_nonZeroDivisors_iff_left.mpr fun x hx ↦ ?_, e.apply_symm_apply s⟩⟩
  · apply e.symm.injective
    rw [map_zero]
    exact (mem_nonZeroDivisors_iff_left.mp hr) (e.symm y) <| by
      have hmul : e.symm (e.toMonoidHom r * y) = e.symm 0 := congrArg e.symm hy
      rw [map_mul, map_zero] at hmul
      rwa [show e.symm (e.toMonoidHom r) = r from e.symm_apply_apply r] at hmul
  · apply e.injective
    rw [map_zero]
    exact (mem_nonZeroDivisors_iff_left.mp hs) (e x) <| by
      have hmul : e (e.symm s * x) = e 0 := congrArg e hx
      rwa [map_mul, e.apply_symm_apply, map_zero] at hmul

private lemma fracIdeal_isCanonical_map_of_ringEquiv {R S : Type*} [CommRing R] [CommRing S]
    (e : R ≃+* S) {ω : Ideal R}
    (hω : PaperLib.FractionalIdeal.IsCanonical (ω : FractionalIdeal R⁰ (FractionRing R))) :
    PaperLib.FractionalIdeal.IsCanonical
      ((ω.map e.toRingHom : Ideal S) : FractionalIdeal S⁰ (FractionRing S)) := by
  let eQ : FractionRing R ≃+* FractionRing S :=
    IsLocalization.ringEquivOfRingEquiv (FractionRing R) (FractionRing S) e
      (ringEquiv_map_nonZeroDivisors e)
  have heQ_alg (r : R) : eQ (algebraMap R (FractionRing R) r) =
      algebraMap S (FractionRing S) (e r) :=
    IsLocalization.ringEquivOfRingEquiv_eq _ r
  let transferFrac (I : FractionalIdeal R⁰ (FractionRing R)) :
      FractionalIdeal S⁰ (FractionRing S) :=
    ⟨{ carrier := eQ '' (I : Set (FractionRing R))
       add_mem' := by
         rintro _ _ ⟨x, hx, rfl⟩ ⟨y, hy, rfl⟩
         exact ⟨x + y, (I : Submodule R (FractionRing R)).add_mem hx hy, map_add eQ x y⟩
       zero_mem' := ⟨0, (I : Submodule R (FractionRing R)).zero_mem, map_zero eQ⟩
       smul_mem' := by
         rintro s _ ⟨x, hx, rfl⟩
         refine ⟨e.symm s • x, (I : Submodule R (FractionRing R)).smul_mem (e.symm s) hx, ?_⟩
         rw [Algebra.smul_def, Algebra.smul_def, map_mul, heQ_alg, e.apply_symm_apply] },
     by
       obtain ⟨d, hd, hIfrac⟩ := I.isFractional
       refine ⟨e d, mem_nonZeroDivisors_iff_left.mpr fun s hs ↦ by
         apply e.symm.injective
         rw [map_zero]
         exact (mem_nonZeroDivisors_iff_left.mp hd) (e.symm s) <| by
           have hmul : e.symm (e d * s) = e.symm 0 := congrArg e.symm hs
           rwa [map_mul, e.symm_apply_apply, map_zero] at hmul,
         fun y hy ↦ ?_⟩
       obtain ⟨x, hx, rfl⟩ := hy
       obtain ⟨a, ha⟩ := hIfrac x hx
       refine ⟨e a, ?_⟩
       rw [← heQ_alg a, ha, Algebra.smul_def, map_mul, heQ_alg d, ← Algebra.smul_def]⟩
  have hmem_tr (I : FractionalIdeal R⁰ (FractionRing R)) (x : FractionRing R) :
      eQ x ∈ transferFrac I ↔ x ∈ I :=
    ⟨fun ⟨y, hy, hyx⟩ ↦ eQ.injective hyx ▸ hy, fun hx ↦ ⟨x, hx, rfl⟩⟩
  have hreg_tr (I : FractionalIdeal R⁰ (FractionRing R)) :
      PaperLib.FractionalIdeal.IsRegular (transferFrac I) ↔
        PaperLib.FractionalIdeal.IsRegular I := by
    simp only [PaperLib.FractionalIdeal.isRegular_def, mem_nonZeroDivisors_iff_left]
    refine ⟨fun ⟨y, hy, hy0⟩ ↦ ⟨eQ.symm y, (hmem_tr I (eQ.symm y)).mp (by simpa using hy),
      fun z hz ↦ eQ.injective (by
        rw [map_zero]
        apply hy0 (eQ z)
        have hmul := congrArg eQ hz
        rwa [map_mul, eQ.apply_symm_apply, map_zero] at hmul)⟩,
      fun ⟨x, hx, hx0⟩ ↦ ⟨eQ x, (hmem_tr I x).mpr hx, fun z hz ↦ eQ.symm.injective (by
        rw [map_zero]
        apply hx0 (eQ.symm z)
        have hmul := congrArg eQ.symm hz
        rwa [map_mul, eQ.symm_apply_apply, map_zero] at hmul)⟩⟩
  have hcol_tr (J I : FractionalIdeal R⁰ (FractionRing R))
      (hI : PaperLib.FractionalIdeal.IsRegular I) :
      transferFrac (PaperLib.FractionalIdeal.colon J I hI) =
        PaperLib.FractionalIdeal.colon (transferFrac J) (transferFrac I)
          ((hreg_tr I).mpr hI) := by
    ext y
    obtain ⟨x, rfl⟩ := eQ.surjective y
    rw [hmem_tr, PaperLib.FractionalIdeal.mem_colon_iff, PaperLib.FractionalIdeal.mem_colon_iff]
    refine ⟨fun hx z hz ↦ ?_, fun hx z hz ↦ ?_⟩
    · obtain ⟨w, hw, rfl⟩ := hz
      rw [← map_mul, hmem_tr]
      exact hx w hw
    · rw [← hmem_tr, map_mul]
      exact hx (eQ z) ((hmem_tr I z).mpr hz)
  have htr_surj : Function.Surjective transferFrac := fun K ↦ by
    let I : FractionalIdeal R⁰ (FractionRing R) :=
      ⟨{ carrier := eQ.symm '' (K : Set (FractionRing S))
         add_mem' := by
           rintro _ _ ⟨x, hx, rfl⟩ ⟨y, hy, rfl⟩
           exact ⟨x + y, (K : Submodule S (FractionRing S)).add_mem hx hy, map_add eQ.symm x y⟩
         zero_mem' := ⟨0, (K : Submodule S (FractionRing S)).zero_mem, map_zero eQ.symm⟩
         smul_mem' := by
           rintro r _ ⟨x, hx, rfl⟩
           refine ⟨e r • x, (K : Submodule S (FractionRing S)).smul_mem (e r) hx, ?_⟩
           rw [Algebra.smul_def, Algebra.smul_def, map_mul,
             show eQ.symm (algebraMap S (FractionRing S) (e r)) =
               algebraMap R (FractionRing R) r from by
                 apply eQ.injective; rw [eQ.apply_symm_apply, heQ_alg]] },
       by
         obtain ⟨d, hd, hKfrac⟩ := K.isFractional
         refine ⟨e.symm d, mem_nonZeroDivisors_iff_left.mpr fun r hr ↦ by
           apply e.injective; rw [map_zero]
           exact (mem_nonZeroDivisors_iff_left.mp hd) (e r) <| by
             have hmul : e (e.symm d * r) = e 0 := congrArg e hr
             rwa [map_mul, e.apply_symm_apply, map_zero] at hmul,
           fun y hy ↦ ?_⟩
         obtain ⟨x, hx, rfl⟩ := hy
         obtain ⟨a, ha⟩ := hKfrac x hx
         refine ⟨e.symm a, ?_⟩
         have heq : algebraMap R (FractionRing R) (e.symm a) =
             eQ.symm (algebraMap S (FractionRing S) a) := by
           apply eQ.injective; rw [eQ.apply_symm_apply, heQ_alg, e.apply_symm_apply]
         have hed : eQ.symm (algebraMap S (FractionRing S) d) =
             algebraMap R (FractionRing R) (e.symm d) := by
           apply eQ.injective; rw [eQ.apply_symm_apply, heQ_alg, e.apply_symm_apply]
         rw [heq, ha, Algebra.smul_def, map_mul, hed, ← Algebra.smul_def]⟩
    refine ⟨I, FractionalIdeal.coeToSubmodule_injective (SetLike.coe_injective ?_)⟩
    ext y
    change y ∈ eQ '' (eQ.symm '' (K : Set (FractionRing S))) ↔ y ∈ (K : Set (FractionRing S))
    simp [Set.mem_image]
  have htr_coe : transferFrac (ω : FractionalIdeal R⁰ (FractionRing R)) =
      ((ω.map e.toRingHom : Ideal S) : FractionalIdeal S⁰ (FractionRing S)) := by
    ext y
    obtain ⟨x, rfl⟩ := eQ.surjective y
    rw [hmem_tr, FractionalIdeal.mem_coeIdeal, FractionalIdeal.mem_coeIdeal]
    constructor
    · rintro ⟨r, hr, rfl⟩
      exact ⟨e r, Ideal.mem_map_of_mem _ hr, (heQ_alg r).symm⟩
    · rintro ⟨s, hs, hse⟩
      refine ⟨e.symm s, ?_, ?_⟩
      · obtain ⟨r, hr, hrs⟩ := (Ideal.mem_map_iff_of_surjective _ e.surjective).mp hs
        exact (by rw [← hrs]; exact e.symm_apply_apply r : e.symm s = r) ▸ hr
      · apply eQ.injective; rw [heQ_alg, e.apply_symm_apply, hse]
  rw [← htr_coe]
  refine ⟨(hreg_tr _).mpr hω.isRegular, fun K hK ↦ ?_⟩
  obtain ⟨I, rfl⟩ := htr_surj K
  have hI : PaperLib.FractionalIdeal.IsRegular I := (hreg_tr I).mp hK
  have h1 := hcol_tr (ω : FractionalIdeal R⁰ (FractionRing R)) I hI
  have h2 := hcol_tr (ω : FractionalIdeal R⁰ (FractionRing R))
    (PaperLib.FractionalIdeal.colon (ω : FractionalIdeal R⁰ (FractionRing R)) I hI)
    (hω.isRegular.colon hI)
  have h3 := congrArg transferFrac (hω.colon_colon hI)
  ext y
  obtain ⟨x, rfl⟩ := eQ.surjective y
  have h3_iff := congrArg (eQ x ∈ ·) (h2.symm.trans h3)
  rw [PaperLib.FractionalIdeal.mem_colon_iff, hmem_tr] at h3_iff
  simp only [h1] at h3_iff
  simpa only [PaperLib.FractionalIdeal.mem_colonSubmodule_iff, FractionalIdeal.mem_coeToSubmodule,
    ← PaperLib.FractionalIdeal.coe_colon _ _ hK, hmem_tr] using iff_of_eq h3_iff

/-- Almost Gorensteinness transfers along ring isomorphisms between local rings. -/
theorem isAlmostGorenstein_of_ringEquiv {R S : Type*} [CommRing R] [IsLocalRing R]
    [CommRing S] [IsLocalRing S] (e : R ≃+* S) (h : IsAlmostGorenstein R) :
    IsAlmostGorenstein S := by
  rcases (isAlmostGorenstein_iff R).mp h with
    ⟨hnoethR, hCMR, hdimR, ω, z, hω_can, hzω, ⟨n, hred⟩, hAG⟩
  have hnoethS : IsNoetherianRing S := isNoetherianRing_of_ringEquiv R e
  have hCMS : TauCeti.Ring.IsCohenMacaulay S := e.isCohenMacaulay
  have hdimS : ringKrullDim S = 1 := (ringKrullDim_eq_of_ringEquiv e).symm.trans hdimR
  refine ⟨hnoethS, hCMS, hdimS, ω.map e.toRingHom, e z,
    fracIdeal_isCanonical_map_of_ringEquiv e hω_can, Ideal.mem_map_of_mem _ hzω, ⟨n, ?_⟩, ?_⟩
  · have hpow := congrArg (Ideal.map e.toRingHom) hred
    simpa only [Ideal.map_pow, Ideal.map_mul, Ideal.map_span, Set.image_singleton,
      RingEquiv.toRingHom_eq_coe, RingHom.coe_coe] using hpow
  · have hmS : maximalIdeal S = (maximalIdeal R).map e.toRingHom :=
      (map_maximalIdeal_of_surjective e.toRingHom e.surjective).symm
    have hmul := Ideal.map_mono (f := e.toRingHom) hAG
    simpa only [hmS, Ideal.map_mul, Ideal.map_span, Set.image_singleton,
      RingEquiv.toRingHom_eq_coe, RingHom.coe_coe] using hmul

/-- Ring isomorphisms preserve and reflect `IsLocalRing.IsAlmostGorenstein`. -/
theorem isAlmostGorenstein_congr {R S : Type*} [CommRing R] [IsLocalRing R]
    [CommRing S] [IsLocalRing S] (e : R ≃+* S) :
    IsAlmostGorenstein R ↔ IsAlmostGorenstein S :=
  ⟨isAlmostGorenstein_of_ringEquiv e, isAlmostGorenstein_of_ringEquiv e.symm⟩

/-- Every one-dimensional Noetherian Iwanaga–Gorenstein local ring is almost Gorenstein. -/
theorem isAlmostGorenstein_of_isIwanagaGorenstein {R : Type*} [CommRing R] [IsLocalRing R]
    [TauCeti.IsIwanagaGorenstein R] (hdim : ringKrullDim R = 1) :
    IsAlmostGorenstein R := by
  have hnoeth : IsNoetherianRing R := inferInstance
  have hCM : TauCeti.Ring.IsCohenMacaulay R := TauCeti.IsIwanagaGorenstein.isCohenMacaulay
  have h1 : PaperLib.FractionalIdeal.IsCanonical (1 : FractionalIdeal R⁰ (FractionRing R)) :=
    (PaperLib.FractionalIdeal.isCanonical_one_iff_isIwanagaGorenstein hdim).mpr inferInstance
  refine ⟨hnoeth, hCM, hdim, ⊤, 1, by simpa only [FractionalIdeal.coeIdeal_top] using h1,
    Submodule.mem_top, ⟨0, by simp [Ideal.span_singleton_one]⟩, ?_⟩
  simp [Ideal.span_singleton_one]

end DefinitionAndInvariance

section CanonicalGeneratorCountAndType

private lemma module_length_socle_quot_span_singleton {R : Type*} [CommRing R] [IsLocalRing R]
    [IsNoetherianRing R] (x : R) :
    (Module.finrank (ResidueField R) (TauCeti.socle R (R ⧸ Ideal.span {x})) : ℕ∞) =
      Module.length R
        (↥((Ideal.span {x}).colon (maximalIdeal R)) ⧸
          Submodule.comap ((Ideal.span {x}).colon (maximalIdeal R)).subtype (Ideal.span {x})) := by
  let I : Ideal R := Ideal.span {x}
  let J : Ideal R := I.colon (maximalIdeal R)
  have : RingHomSurjective (residue R) := ⟨residue_surjective⟩
  let idS : TauCeti.socle R (R ⧸ I) →ₛₗ[residue R] TauCeti.socle R (R ⧸ I) :=
    { toFun := id
      map_add' := fun _ _ ↦ rfl
      map_smul' := fun _ _ ↦ rfl }
  have hfin_soc : Module.Finite (ResidueField R) (TauCeti.socle R (R ⧸ I)) := inferInstance
  have hlen1 :
      (Module.finrank (ResidueField R) (TauCeti.socle R (R ⧸ I)) : ℕ∞) =
        Module.length R (TauCeti.socle R (R ⧸ I)) := by
    rw [← Module.length_eq_finrank (ResidueField R) (TauCeti.socle R (R ⧸ I))]
    exact (LinearMap.length_eq_of_bijective idS Function.bijective_id).symm
  let f : ↥J →ₗ[R] TauCeti.socle R (R ⧸ I) :=
    { toFun := fun r ↦ ⟨Ideal.Quotient.mk I r.val, by
        rw [TauCeti.socle_eq_torsionBySet_maximalIdeal, Submodule.mem_torsionBySet_iff]
        rintro ⟨m, hm⟩
        change Ideal.Quotient.mk I (m * r.val) = 0
        rw [Ideal.Quotient.eq_zero_iff_mem]
        exact mul_comm m r.val ▸
          (by simpa only [smul_eq_mul] using (Submodule.mem_colon.mp r.property) m hm)⟩
      map_add' := fun _ _ ↦ Subtype.ext (map_add _ _ _)
      map_smul' := fun c r ↦ Subtype.ext (I.mkQ.map_smul c r.val) }
  have hf_surj : Function.Surjective f := fun ⟨q, hq⟩ ↦ by
    obtain ⟨r, rfl⟩ := Ideal.Quotient.mk_surjective q
    rw [TauCeti.socle_eq_torsionBySet_maximalIdeal, Submodule.mem_torsionBySet_iff] at hq
    refine ⟨⟨r, Submodule.mem_colon.mpr fun m hm ↦ ?_⟩, Subtype.ext rfl⟩
    have hqm := hq ⟨m, hm⟩
    change Ideal.Quotient.mk I (m • r) = 0 at hqm
    rw [smul_eq_mul, mul_comm] at hqm
    exact Ideal.Quotient.eq_zero_iff_mem.mp hqm
  have hf_ker : LinearMap.ker f = Submodule.comap J.subtype I := by
    ext r
    simp only [LinearMap.mem_ker, Subtype.ext_iff, f, LinearMap.coe_mk, AddHom.coe_mk,
      ZeroMemClass.coe_zero, Ideal.Quotient.eq_zero_iff_mem, Submodule.mem_comap,
      Submodule.coe_subtype]
  have eSoc : (↥J ⧸ Submodule.comap J.subtype I) ≃ₗ[R] TauCeti.socle R (R ⧸ I) :=
    (Submodule.quotEquivOfEq _ _ hf_ker.symm).trans (LinearMap.quotKerEquivOfSurjective f hf_surj)
  exact hlen1.trans eSoc.length_eq.symm

private lemma spanFinrank_eq_length_quot_maximalIdeal_mul {R : Type*} [CommRing R] [IsLocalRing R]
    [IsNoetherianRing R] (ω : Ideal R) :
    (ω.spanFinrank : ℕ∞) =
      Module.length R (↥ω ⧸ Submodule.comap ω.subtype (maximalIdeal R * ω)) := by
  let m := maximalIdeal R
  let _ : Field (R ⧸ m) := Ideal.Quotient.field m
  let mω : Submodule R ↥ω := Submodule.comap ω.subtype (m * ω)
  have hmω_eq : mω = m • (⊤ : Submodule R ↥ω) := by
    refine le_antisymm ?_ (Submodule.smul_le.mpr fun _ ha y _ ↦ Ideal.mul_mem_mul ha y.property)
    rintro ⟨x, hx⟩ hxm
    have hmap : (m • (⊤ : Submodule R ↥ω)).map ω.subtype = m * ω := by
      rw [Submodule.map_smul'', Submodule.map_top, Submodule.range_subtype, Ideal.smul_eq_mul]
    obtain ⟨y, hy, hyx⟩ := hmap.symm ▸ (show x ∈ m * ω from hxm)
    exact (Subtype.ext hyx : y = ⟨x, hx⟩) ▸ hy
  let V := ↥ω ⧸ m • (⊤ : Submodule R ↥ω)
  have _ : Module.Finite R ↥ω := Module.Finite.iff_fg.mpr (IsNoetherian.noetherian ω)
  have _ : Module.Finite R V := Module.Finite.of_surjective _ (Submodule.mkQ_surjective _)
  have _ : Module.Finite (R ⧸ m) V := Module.Finite.of_restrictScalars_finite R (R ⧸ m) V
  have : RingHomSurjective (Ideal.Quotient.mk m) := ⟨Ideal.Quotient.mk_surjective⟩
  let idS : V →ₛₗ[Ideal.Quotient.mk m] V :=
    { toFun := id, map_add' := fun _ _ ↦ rfl
      map_smul' := fun r x ↦ (IsScalarTower.algebraMap_smul (R ⧸ m) r x).symm }
  rw [spanFinrank_eq_finrank_quotient ω (IsNoetherian.noetherian ω),
    ← Module.length_eq_finrank (R ⧸ m) V,
    (LinearMap.length_eq_of_bijective idS Function.bijective_id).symm]
  exact (Submodule.quotEquivOfEq (m • (⊤ : Submodule R ↥ω)) mω hmω_eq.symm).length_eq

/-- For any one-dimensional Noetherian Cohen–Macaulay local ring `(R, 𝔪)` and any canonical ideal
`ω : Ideal R`, the minimal number of generators `ω.spanFinrank` equals the Cohen–Macaulay type
`IsLocalRing.moduleType (ModuleCat.of R R)`. -/
theorem spanFinrank_eq_moduleType_of_isCanonical {R : Type*} [CommRing R]
    [IsLocalRing R] [TauCeti.Ring.IsCohenMacaulay R] (hdim : ringKrullDim R = 1)
    {ω : Ideal R}
    (hω : PaperLib.FractionalIdeal.IsCanonical (ω : FractionalIdeal R⁰ (FractionRing R))) :
    ω.spanFinrank = moduleType (ModuleCat.of R R) := by
  let Q := FractionRing R
  have hCM_mod : Module.IsCohenMacaulay R R :=
    TauCeti.Ring.isCohenMacaulay_iff_of_isLocalRing.mp inferInstance
  have hdepth : depth (ModuleCat.of R R) = (1 : ℕ) :=
    WithBot.coe_eq_coe.mp ((Module.isCohenMacaulay_iff_depth_eq.mp hCM_mod).trans
      ((Module.supportDim_self_eq_ringKrullDim R).trans hdim))
  obtain ⟨x, hxm, hx0⟩ :=
    PaperLib.FractionalIdeal.exists_mem_maximalIdeal_nonZeroDivisors_of_isCohenMacaulay hdim
  have hx_reg : IsSMulRegular R x := fun a b hab ↦ sub_eq_zero.mp <|
    (mem_nonZeroDivisors_iff_left.mp hx0) (a - b) (by simpa [mul_sub] using sub_eq_zero.mpr hab)
  have hwk : RingTheory.Sequence.IsWeaklyRegular (ModuleCat.of R R) [x] :=
    (RingTheory.Sequence.isWeaklyRegular_cons_iff _ x []).mpr
      ⟨hx_reg, ⟨fun _ h ↦ absurd h (Nat.not_lt_zero _)⟩⟩
  have hmem_list : ∀ r ∈ ([x] : List R), r ∈ maximalIdeal R := fun r hr ↦
    (List.mem_singleton.mp hr).symm ▸ hxm
  have htype := moduleType_eq_finrank_socle_quot_ofList (ModuleCat.of R R) [x] hwk hmem_list
    (by simp [hdepth])
  have hsmul_eq : Ideal.ofList [x] • (⊤ : Submodule R R) = Ideal.span {x} := by
    rw [Ideal.ofList_singleton, Ideal.smul_eq_mul, Ideal.mul_top]
  have eQuot : (R ⧸ Ideal.ofList [x] • (⊤ : Submodule R R)) ≃ₗ[R] (R ⧸ Ideal.span {x}) :=
    Submodule.quotEquivOfEq _ _ hsmul_eq
  let eSoc :
      TauCeti.socle R (R ⧸ Ideal.ofList [x] • (⊤ : Submodule R R)) ≃ₗ[ResidueField R]
        TauCeti.socle R (R ⧸ Ideal.span {x}) :=
    { toFun := fun v ↦ ⟨eQuot v.val, by
        rw [TauCeti.socle_eq_torsionBySet_maximalIdeal, Submodule.mem_torsionBySet_iff]
        rintro ⟨m, hm⟩
        set q := v.val
        have hv_mem : q ∈ TauCeti.socle R (R ⧸ Ideal.ofList [x] • (⊤ : Submodule R R)) := v.property
        rw [TauCeti.socle_eq_torsionBySet_maximalIdeal, Submodule.mem_torsionBySet_iff] at hv_mem
        have hv0 := hv_mem ⟨m, hm⟩
        change (m : R) • eQuot q = 0
        rw [← eQuot.map_smul]
        exact congrArg eQuot hv0 |>.trans (map_zero eQuot)⟩
      invFun := fun w ↦ ⟨eQuot.symm w.val, by
        rw [TauCeti.socle_eq_torsionBySet_maximalIdeal, Submodule.mem_torsionBySet_iff]
        rintro ⟨m, hm⟩
        set q := w.val
        have hw_mem : q ∈ TauCeti.socle R (R ⧸ Ideal.span {x}) := w.property
        rw [TauCeti.socle_eq_torsionBySet_maximalIdeal, Submodule.mem_torsionBySet_iff] at hw_mem
        have hw0 := hw_mem ⟨m, hm⟩
        change (m : R) • eQuot.symm q = 0
        rw [← eQuot.symm.map_smul]
        exact congrArg eQuot.symm hw0 |>.trans (map_zero eQuot.symm)⟩
      left_inv := fun v ↦ Subtype.ext (eQuot.symm_apply_apply v.val)
      right_inv := fun w ↦ Subtype.ext (eQuot.apply_symm_apply w.val)
      map_add' := fun _ _ ↦ Subtype.ext (map_add _ _ _)
      map_smul' := fun c v ↦ by
        obtain ⟨r, rfl⟩ := residue_surjective c
        exact Subtype.ext (eQuot.map_smul r v.val) }
  have htype_enat : (moduleType (ModuleCat.of R R) : ℕ∞) =
      Module.length R
        (↥((Ideal.span {x}).colon (maximalIdeal R)) ⧸
          Submodule.comap ((Ideal.span {x}).colon (maximalIdeal R)).subtype (Ideal.span {x})) := by
    rw [htype, eSoc.finrank_eq, module_length_socle_quot_span_singleton x]
  have hM : PaperLib.FractionalIdeal.IsRegular (maximalIdeal R : FractionalIdeal R⁰ Q) :=
    PaperLib.FractionalIdeal.isRegular_maximalIdeal_of_isCohenMacaulay hdim
  let mF : FractionalIdeal R⁰ Q := (maximalIdeal R : FractionalIdeal R⁰ Q)
  let ux : Qˣ := (IsLocalization.map_units Q ⟨x, hx0⟩).unit
  have hux_cancel (y : Q) : (ux : Q) * y * (↑ux⁻¹ : Q) = y := by
    rw [mul_right_comm, Units.mul_inv, one_mul]
  let f : ↥((Ideal.span ({x} : Set R)).colon (maximalIdeal R)) →ₗ[R]
      ↥(PaperLib.FractionalIdeal.colon (1 : FractionalIdeal R⁰ Q) mF hM : Submodule R Q) :=
    { toFun := fun r ↦ ⟨algebraMap R Q r.val * (↑ux⁻¹ : Q), fun y hy ↦ by
        obtain ⟨m, hm, rfl⟩ := (FractionalIdeal.mem_coeIdeal R⁰).mp hy
        obtain ⟨a, ha⟩ := Ideal.mem_span_singleton.mp
          (by simpa [smul_eq_mul] using (Submodule.mem_colon.mp r.property) m hm)
        refine (FractionalIdeal.mem_one_iff R⁰).mpr ⟨a, (hux_cancel _).symm.trans ?_⟩
        change algebraMap R Q x * algebraMap R Q a * (↑ux⁻¹ : Q) = _
        rw [← map_mul, ← ha, map_mul]; ring⟩
      map_add' := fun a b ↦ Subtype.ext (by
        change algebraMap R Q (a.val + b.val) * (↑ux⁻¹ : Q) =
          algebraMap R Q a.val * (↑ux⁻¹ : Q) + algebraMap R Q b.val * (↑ux⁻¹ : Q)
        rw [map_add, add_mul])
      map_smul' := fun c r ↦ Subtype.ext (by
        simp only [SetLike.val_smul, smul_eq_mul, RingHom.id_apply, Algebra.smul_def, map_mul,
          mul_assoc]) }
  have hf_bij : Function.Bijective f := by
    refine ⟨fun r₁ r₂ h ↦ Subtype.ext (IsFractionRing.injective R Q
        (ux⁻¹.isUnit.mul_right_cancel (congrArg Subtype.val h))), fun q ↦ ?_⟩
    obtain ⟨r, hr⟩ := (FractionalIdeal.mem_one_iff R⁰).mp (q.property _
      (FractionalIdeal.mem_coeIdeal_of_mem R⁰ hxm))
    refine ⟨⟨r, Submodule.mem_colon.mpr fun m hm ↦ ?_⟩, Subtype.ext ?_⟩
    · obtain ⟨a, ha⟩ := (FractionalIdeal.mem_one_iff R⁰).mp (q.property _
        (FractionalIdeal.mem_coeIdeal_of_mem R⁰ hm))
      refine Ideal.mem_span_singleton.mpr ⟨a, IsFractionRing.injective R Q ?_⟩
      calc algebraMap R Q (r * m) = ((q : Q) * algebraMap R Q x) * algebraMap R Q m := by
            rw [map_mul, hr]
        _ = algebraMap R Q x * ((q : Q) * algebraMap R Q m) := by ring
        _ = algebraMap R Q (x * a) := by rw [← ha, map_mul]
    · change algebraMap R Q r * (↑ux⁻¹ : Q) = (q : Q)
      rw [hr]; change (q : Q) * (ux : Q) * (↑ux⁻¹ : Q) = (q : Q); simp [mul_assoc]
  have eQ := Submodule.Quotient.equiv
    (Submodule.comap ((Ideal.span ({x} : Set R)).colon (maximalIdeal R)).subtype
      (Ideal.span ({x} : Set R)))
    ((1 : FractionalIdeal R⁰ Q).coeToSubmodule.comap
      (PaperLib.FractionalIdeal.colon (1 : FractionalIdeal R⁰ Q) mF hM : Submodule R Q).subtype)
    (LinearEquiv.ofBijective f hf_bij) (by
      ext q; refine ⟨?_, fun hq ↦ ?_⟩
      · rintro ⟨r, hr, hrq⟩; obtain ⟨a, ha⟩ := Ideal.mem_span_singleton.mp hr
        rw [Submodule.coe_subtype] at ha
        rw [Submodule.mem_comap, Submodule.coe_subtype, FractionalIdeal.mem_coeToSubmodule,
          FractionalIdeal.mem_one_iff]
        refine ⟨a, ?_⟩; rw [← congrArg Subtype.val hrq]
        change algebraMap R Q a = algebraMap R Q r.val * (↑ux⁻¹ : Q)
        rw [ha, map_mul]; exact (hux_cancel _).symm
      · obtain ⟨a, ha⟩ := (FractionalIdeal.mem_one_iff R⁰).mp hq
        rw [Submodule.coe_subtype] at ha
        refine ⟨⟨x * a, Ideal.le_colon (Ideal.mem_span_singleton.mpr ⟨a, rfl⟩)⟩,
          Ideal.mem_span_singleton.mpr ⟨a, rfl⟩, Subtype.ext ?_⟩
        change algebraMap R Q (x * a) * (↑ux⁻¹ : Q) = (q : Q)
        rw [map_mul, ← ha]; exact hux_cancel _)
  let ωF : FractionalIdeal R⁰ Q := (ω : FractionalIdeal R⁰ Q)
  have hcol_mω :
      PaperLib.FractionalIdeal.colon ωF (mF * ωF) (hM.mul hω.isRegular) =
        PaperLib.FractionalIdeal.colon (1 : FractionalIdeal R⁰ Q) mF hM := by
    have hmul := PaperLib.FractionalIdeal.colon_mul ωF ωF mF hω.isRegular hM
    rw [hω.colon_self] at hmul
    ext x
    rw [← hmul, PaperLib.FractionalIdeal.mem_colon_iff,
      PaperLib.FractionalIdeal.mem_colon_iff, mul_comm mF ωF]
  have hmω_le : mF * ωF ≤ ωF := mul_le_of_le_one_left bot_le FractionalIdeal.coeIdeal_le_one
  have hduality := hω.length_colon_eq hdim (hM.mul hω.isRegular) hω.isRegular hmω_le
  have eColon := Submodule.Quotient.equiv
    ((PaperLib.FractionalIdeal.colon ωF ωF hω.isRegular : Submodule R Q).comap
      (PaperLib.FractionalIdeal.colon ωF (mF * ωF) (hM.mul hω.isRegular) : Submodule R Q).subtype)
    ((1 : FractionalIdeal R⁰ Q).coeToSubmodule.comap
      (PaperLib.FractionalIdeal.colon (1 : FractionalIdeal R⁰ Q) mF hM : Submodule R Q).subtype)
    (LinearEquiv.ofEq _ _ (congrArg FractionalIdeal.coeToSubmodule hcol_mω)) (by
      have hcol1 : PaperLib.FractionalIdeal.colon ωF ωF hω.isRegular = 1 := hω.colon_self
      ext ⟨y, hy⟩
      simp only [Submodule.mem_map, Submodule.mem_comap, Submodule.coe_subtype,
        LinearEquiv.coe_toLinearMap, FractionalIdeal.mem_coeToSubmodule]
      refine ⟨fun ⟨⟨a, ha⟩, ha1, hya⟩ ↦ ?_, fun hy1 ↦ ?_⟩
      · have hval : a = y := congrArg Subtype.val hya
        rw [← hval, ← hcol1]
        exact ha1
      · refine ⟨⟨y, hcol_mω ▸ hy⟩, ?_, Subtype.ext rfl⟩
        rw [hcol1]
        exact hy1)
  have eωQuot :
      (↥(ωF : Submodule R Q) ⧸
          ((mF : Submodule R Q) * (ωF : Submodule R Q)).comap
            (ωF : Submodule R Q).subtype) ≃ₗ[R]
        (↥ω ⧸ Submodule.comap ω.subtype (maximalIdeal R * ω)) := by
    let g : ↥ω →ₗ[R] ↥(ωF : Submodule R Q) :=
      { toFun := fun r ↦ ⟨algebraMap R Q r.val, FractionalIdeal.mem_coeIdeal_of_mem R⁰ r.property⟩
        map_add' := fun a b ↦ Subtype.ext (map_add _ _ _)
        map_smul' := fun c a ↦ Subtype.ext (by
          simp only [SetLike.val_smul, RingHom.id_apply, smul_eq_mul, Algebra.smul_def, map_mul]) }
    have hg_bij : Function.Bijective g :=
      ⟨fun a b h ↦ Subtype.ext (IsFractionRing.injective R Q (congrArg Subtype.val h)),
        fun z ↦ by
          obtain ⟨r, hr, hrz⟩ := (FractionalIdeal.mem_coeIdeal R⁰).mp z.property
          exact ⟨⟨r, hr⟩, Subtype.ext hrz⟩⟩
    let eg : ↥ω ≃ₗ[R] ↥(ωF : Submodule R Q) := LinearEquiv.ofBijective g hg_bij
    let eω : ↥(ωF : Submodule R Q) ≃ₗ[R] ↥ω := eg.symm
    refine Submodule.Quotient.equiv _ _ eω ?_
    ext ⟨y, hy⟩
    simp only [Submodule.mem_map, Submodule.mem_comap, Submodule.coe_subtype]
    constructor
    · rintro ⟨⟨z, hz⟩, hzm, hzy⟩
      rw [← FractionalIdeal.coeToSubmodule_mul, FractionalIdeal.mem_coeToSubmodule,
        ← FractionalIdeal.coeIdeal_mul]
        at hzm
      obtain ⟨a, ha, haz⟩ := (FractionalIdeal.mem_coeIdeal R⁰).mp hzm
      have heωz : algebraMap R Q (eω ⟨z, hz⟩ : R) = z :=
        congrArg Subtype.val (eg.apply_symm_apply ⟨z, hz⟩)
      have hya : algebraMap R Q y = algebraMap R Q a := by
        calc algebraMap R Q y = algebraMap R Q (eω ⟨z, hz⟩ : R) :=
              congrArg (algebraMap R Q) (congrArg Subtype.val hzy).symm
          _ = z := heωz
          _ = algebraMap R Q a := haz.symm
      exact (IsFractionRing.injective R Q hya) ▸ ha
    · intro hym
      refine ⟨⟨algebraMap R Q y,
          FractionalIdeal.mem_coeIdeal_of_mem R⁰ (Ideal.mul_le_right hym)⟩, ?_, ?_⟩
      · rw [← FractionalIdeal.coeToSubmodule_mul, FractionalIdeal.mem_coeToSubmodule,
        ← FractionalIdeal.coeIdeal_mul]
        exact FractionalIdeal.mem_coeIdeal_of_mem R⁰ hym
      · exact eg.symm_apply_apply ⟨y, hy⟩
  have hmul_sub :
      Submodule.comap (ωF : Submodule R Q).subtype
          (((maximalIdeal R : FractionalIdeal R⁰ Q) * (ω : FractionalIdeal R⁰ Q) :
            FractionalIdeal R⁰ Q) : Submodule R Q) =
        Submodule.comap (ωF : Submodule R Q).subtype
          ((mF : Submodule R Q) * (ωF : Submodule R Q)) := by
    rw [FractionalIdeal.coeToSubmodule_mul]
  apply Nat.cast_injective (R := ℕ∞)
  rw [htype_enat, eQ.length_eq, ← eColon.length_eq, hduality,
    (Submodule.quotEquivOfEq _ _ hmul_sub).length_eq,
    eωQuot.length_eq, spanFinrank_eq_length_quot_maximalIdeal_mul ω]

end CanonicalGeneratorCountAndType

section AnalyticallyReducedCharacterization

private lemma ideal_map_eq_span_of_reduction_of_isPIR {R S : Type*} [CommRing R]
    [CommRing S] [IsDomain S] [Algebra R S] [IsPrincipalIdealRing S]
    (hinj : Function.Injective (algebraMap R S))
    {ω : Ideal R} (hω_ne : ω ≠ ⊥) {z : R} (hzω : z ∈ ω) {n : ℕ}
    (hred : ω ^ (n + 1) = Ideal.span {z} * ω ^ n) :
    ω.map (algebraMap R S) = Ideal.span {algebraMap R S z} := by
  refine le_antisymm ?_ ((Ideal.span_singleton_le_iff_mem _).mpr (Ideal.mem_map_of_mem _ hzω))
  have hmap_pow : (ω.map (algebraMap R S)) ^ (n + 1) =
      Ideal.span {algebraMap R S z} * (ω.map (algebraMap R S)) ^ n := by
    rw [← Ideal.map_pow, ← Ideal.map_pow, hred, Ideal.map_mul, Ideal.map_span, Set.image_singleton]
  obtain ⟨g, hg⟩ := IsPrincipalIdealRing.principal (ω.map (algebraMap R S))
  rw [hg] at hmap_pow ⊢
  have hg_ne : g ≠ 0 := fun hg0 ↦ by
    rw [hg0, Submodule.span_zero_singleton] at hg
    obtain ⟨a, haω, ha0⟩ := Submodule.exists_mem_ne_zero_of_ne_bot hω_ne
    exact ha0 (hinj ((Ideal.mem_bot.mp (hg ▸ Ideal.mem_map_of_mem _ haω)).trans
      (map_zero _).symm))
  rw [Ideal.span_singleton_pow, Ideal.span_singleton_pow,
    Ideal.span_singleton_mul_span_singleton] at hmap_pow
  obtain ⟨t, ht⟩ := Ideal.mem_span_singleton.mp
    (hmap_pow ▸ Ideal.mem_span_singleton_self (g ^ (n + 1)))
  have hgt : g = algebraMap R S z * t := mul_right_cancel₀ (pow_ne_zero n hg_ne) <| by
    calc g * g ^ n = g ^ (n + 1) := by rw [pow_succ']
      _ = algebraMap R S z * g ^ n * t := ht
      _ = algebraMap R S z * t * g ^ n := by ring
  exact (Ideal.span_singleton_le_iff_mem _).mpr (Ideal.mem_span_singleton.mpr ⟨t, hgt⟩)

private lemma coeIdeal_span_singleton_eq_spanSingleton {R : Type*} [CommRing R] {Q : Type*}
    [CommRing Q] [Algebra R Q] [IsFractionRing R Q] (d : R) :
    ((Ideal.span {d} : Ideal R) : FractionalIdeal R⁰ Q) =
      FractionalIdeal.spanSingleton R⁰ (algebraMap R Q d) := by
  ext x
  rw [FractionalIdeal.mem_coeIdeal, FractionalIdeal.mem_spanSingleton]
  refine ⟨?_, ?_⟩
  · rintro ⟨y, hy, rfl⟩
    obtain ⟨r, rfl⟩ := Ideal.mem_span_singleton'.mp hy
    exact ⟨r, by rw [Algebra.smul_def, map_mul]⟩
  · rintro ⟨r, rfl⟩
    exact ⟨r * d, Ideal.mem_span_singleton'.mpr ⟨r, rfl⟩, by rw [Algebra.smul_def, map_mul]⟩

private lemma coeIdeal_injective_of_isDomain {R : Type*} [CommRing R] {Q : Type*}
    [CommRing Q] [Algebra R Q] [IsFractionRing R Q] {I J : Ideal R}
    (h : (I : FractionalIdeal R⁰ Q) = (J : FractionalIdeal R⁰ Q)) : I = J := by
  ext x
  have hx := congrArg (algebraMap R Q x ∈ ·) h
  exact iff_of_eq (by
    simpa only [FractionalIdeal.mem_coeIdeal, exists_eq_right,
      (IsFractionRing.injective R Q).eq_iff] using hx)

/-- **Barucci–Fröberg type-conductor-genus identity**: every one-dimensional Noetherian
analytically reduced almost Gorenstein local domain `(R, 𝔪)` with normalization `Rbar` and
conductor `𝔠` satisfies `ℓ(R / 𝔠) + r(R) = ℓ(Rbar / R) + 1`. -/
theorem IsAlmostGorenstein.length_conductor_add_moduleType_eq {R : Type*} [CommRing R] [IsDomain R]
    [IsLocalRing R] (hred : IsAnalyticallyReduced R) (hAG : IsAlmostGorenstein R) :
    Module.length R (R ⧸ TauCeti.Algebra.conductor R ↥(integralClosure R (FractionRing R))) +
        (moduleType (ModuleCat.of R R) : ℕ∞) =
      Module.length R
        (↥(integralClosure R (FractionRing R)) ⧸
          (1 : Submodule R ↥(integralClosure R (FractionRing R)))) + 1 := by
  rcases (isAlmostGorenstein_iff R).mp hAG with
    ⟨hnoeth, hCM, hdim, ω, z, hω_can, hzω, ⟨n, hred_pow⟩, hmω_le⟩
  have : IsNoetherianRing R := hnoeth
  have : TauCeti.Ring.IsCohenMacaulay R := hCM
  have : Ring.KrullDimLE 1 R := Ring.krullDimLE_iff.mpr hdim.le
  let S := integralClosure R (FractionRing R)
  have : IsDomain ↥S := Subalgebra.isDomain S
  have : IsPrincipalIdealRing ↥S := hred.isPrincipalIdealRing_integralClosure
  have hinj : Function.Injective (algebraMap R ↥S) :=
    Function.Injective.of_comp (f := Subtype.val) (IsFractionRing.injective R (FractionRing R))
  have hω_ne : ω ≠ ⊥ := fun hbot ↦ by
    have hreg := hω_can.isRegular
    rw [hbot, FractionalIdeal.coeIdeal_bot] at hreg
    exact PaperLib.FractionalIdeal.not_isRegular_zero hreg
  have hzS : ω.map (algebraMap R ↥S) = Ideal.span {algebraMap R ↥S z} :=
    ideal_map_eq_span_of_reduction_of_isPIR hinj hω_ne hzω hred_pow
  have hbf := (hred.length_conductor_add_spanFinrank_eq_iff hdim hω_can hzω hzS).mpr hmω_le
  rwa [spanFinrank_eq_moduleType_of_isCanonical hdim hω_can] at hbf

/-- **Normalized canonical criterion (sufficiency)**: over a one-dimensional Noetherian analytically
reduced local ring `(R, 𝔪)` with normalization `Rbar`, if there exists a canonical fractional
ideal `ω₀` satisfying `1 ≤ ω₀ ≤ Rbar` and `𝔪 * ω₀ ≤ 1`, then `R` is almost Gorenstein. -/
theorem isAlmostGorenstein_of_normalized_canonical {R : Type*} [CommRing R]
    [IsNoetherianRing R] [IsLocalRing R] (hred : IsAnalyticallyReduced R)
    (hdim : ringKrullDim R = 1) {ω₀ : FractionalIdeal R⁰ (FractionRing R)}
    (hω₀ : PaperLib.FractionalIdeal.IsCanonical ω₀) (h1_le : 1 ≤ ω₀)
    (hle_S : let _ : Ring.KrullDimLE 1 R := Ring.krullDimLE_iff.mpr hdim.le
      ω₀ ≤ hred.integralClosureFractionalIdeal)
    (hmω₀ : (maximalIdeal R : FractionalIdeal R⁰ (FractionRing R)) * ω₀ ≤ 1) :
    IsAlmostGorenstein R := by
  have : Ring.KrullDimLE 1 R := Ring.krullDimLE_iff.mpr hdim.le
  have : IsReduced R := hred.isReduced
  have hCM : TauCeti.Ring.IsCohenMacaulay R :=
    TauCeti.Ring.isCohenMacaulay_of_isReduced_of_ringKrullDim_eq_one hdim
  let Q := FractionRing R
  let S := integralClosure R Q
  let SF : FractionalIdeal R⁰ Q := hred.integralClosureFractionalIdeal
  have hω₀_le_S : ω₀ ≤ SF := hle_S
  obtain ⟨d, hd_reg, hd_frac⟩ := hred.isFractional_integralClosure
  let ud : Qˣ := (IsLocalization.map_units Q ⟨d, hd_reg⟩).unit
  have hud : (ud : Q) = algebraMap R Q d := IsUnit.unit_spec _
  have hle1 : FractionalIdeal.spanSingleton R⁰ (ud : Q) * ω₀ ≤ 1 := by
    intro x hx
    have hx' : x ∈ (FractionalIdeal.spanSingleton R⁰ (ud : Q) : Submodule R Q) *
        (ω₀ : Submodule R Q) := by
      rwa [← FractionalIdeal.coeToSubmodule_mul]
    rw [FractionalIdeal.coeToSubmodule_spanSingleton, Submodule.span_singleton_mul,
      Submodule.mem_smul_pointwise_iff_exists] at hx'
    obtain ⟨y, hyω₀, rfl⟩ := hx'
    obtain ⟨a, ha⟩ := hd_frac y (hω₀_le_S hyω₀)
    refine (FractionalIdeal.mem_one_iff R⁰).mpr ⟨a, ?_⟩
    rw [hud, smul_eq_mul, ← Algebra.smul_def]
    exact ha
  obtain ⟨ω, hω⟩ := FractionalIdeal.le_one_iff_exists_coeIdeal.mp hle1
  have hω_can : PaperLib.FractionalIdeal.IsCanonical (ω : FractionalIdeal R⁰ Q) :=
    hω ▸ hω₀.spanSingleton_mul ud
  have hd_mem_ω : d ∈ ω := by
    have hud_mem : algebraMap R Q d ∈ ((ω : FractionalIdeal R⁰ Q)) := by
      rw [hω, ← hud]
      simpa only [mul_one] using FractionalIdeal.mul_mem_mul
        (FractionalIdeal.mem_spanSingleton_self R⁰ (ud : Q))
        (h1_le (FractionalIdeal.one_mem_one R⁰))
    obtain ⟨a, haω, ha_eq⟩ := (FractionalIdeal.mem_coeIdeal R⁰).mp hud_mem
    exact IsFractionRing.injective R Q ha_eq ▸ haω
  have hmω_le : maximalIdeal R * ω ≤ Ideal.span {d} := by
    have hfrac_le : ((maximalIdeal R * ω : Ideal R) : FractionalIdeal R⁰ Q) ≤
        ((Ideal.span {d} : Ideal R) : FractionalIdeal R⁰ Q) := by
      rw [FractionalIdeal.coeIdeal_mul, hω, coeIdeal_span_singleton_eq_spanSingleton d,
        ← hud, mul_left_comm]
      have hmul := mul_le_mul_of_nonneg_left hmω₀
        (bot_le : 0 ≤ FractionalIdeal.spanSingleton R⁰ (ud : Q))
      simpa only [mul_one] using hmul
    intro x hx
    have hxQ : algebraMap R Q x ∈ ((Ideal.span {d} : Ideal R) : FractionalIdeal R⁰ Q) :=
      hfrac_le (FractionalIdeal.mem_coeIdeal_of_mem R⁰ hx)
    obtain ⟨a, ha, ha_eq⟩ := (FractionalIdeal.mem_coeIdeal R⁰).mp hxQ
    exact IsFractionRing.injective R Q ha_eq ▸ ha
  have hpow_le_S : ∀ n : ℕ, ω₀ ^ n ≤ SF := by
    intro n
    induction n with
    | zero => simpa only [pow_zero] using hred.one_le_integralClosureFractionalIdeal
    | succ k ih =>
      rw [pow_succ]
      intro x hx
      have hx' : x ∈ ((ω₀ ^ k : FractionalIdeal R⁰ Q) : Submodule R Q) * (ω₀ : Submodule R Q) := by
        rwa [← FractionalIdeal.coeToSubmodule_mul]
      refine Submodule.mul_induction_on (C := fun z ↦ z ∈ (SF : Submodule R Q)) hx'
        (fun a ha b hb ↦ S.mul_mem (ih ha) (hω₀_le_S hb))
        fun _ _ ha hb ↦ (SF : Submodule R Q).add_mem ha hb
  have hpow_mono : ∀ n : ℕ, ω₀ ^ n ≤ ω₀ ^ (n + 1) := fun n ↦ by
    calc ω₀ ^ n = ω₀ ^ n * 1 := (mul_one _).symm
      _ ≤ ω₀ ^ n * ω₀ := mul_le_mul_of_nonneg_left h1_le bot_le
      _ = ω₀ ^ (n + 1) := (pow_succ ω₀ n).symm
  let chain : ℕ →o Submodule R ↥S :=
    { toFun := fun n ↦ ((ω₀ ^ n : FractionalIdeal R⁰ Q) : Submodule R Q).comap S.val.toLinearMap
      monotone' := fun a b hab x hx ↦ by
        obtain ⟨k, rfl⟩ := Nat.exists_eq_add_of_le hab
        clear hab
        induction k with
        | zero => simpa using hx
        | succ m ihm =>
          rw [← add_assoc]
          exact hpow_mono (a + m) ihm }
  have : Module.Finite R ↥S := hred.finite_integralClosure
  have : IsNoetherian R ↥S := isNoetherian_of_isNoetherianRing_of_finite R ↥S
  obtain ⟨n, hn⟩ := monotone_stabilizes_iff_noetherian.mpr inferInstance chain
  have hchain_eq : chain n = chain (n + 1) := hn (n + 1) (Nat.le_succ n)
  have hω₀_pow_eq : ω₀ ^ (n + 1) = ω₀ ^ n := by
    refine le_antisymm (fun x hx ↦ ?_) (hpow_mono n)
    have hxS : x ∈ S := hpow_le_S (n + 1) hx
    have hx_chain : (⟨x, hxS⟩ : ↥S) ∈ chain (n + 1) := hx
    rw [← hchain_eq] at hx_chain
    exact hx_chain
  have hred_frac : ((ω ^ (n + 1) : Ideal R) : FractionalIdeal R⁰ Q) =
      ((Ideal.span {d} * ω ^ n : Ideal R) : FractionalIdeal R⁰ Q) := by
    rw [FractionalIdeal.coeIdeal_pow, FractionalIdeal.coeIdeal_mul,
      FractionalIdeal.coeIdeal_pow, coeIdeal_span_singleton_eq_spanSingleton d, ← hud, hω,
      mul_pow, mul_pow, hω₀_pow_eq, pow_succ', mul_assoc]
  refine ⟨inferInstance, hCM, hdim, ω, d, hω_can, hd_mem_ω, ⟨n, ?_⟩, hmω_le⟩
  exact coeIdeal_injective_of_isDomain hred_frac

/-- **Normalized canonical characterization**: a one-dimensional Noetherian analytically reduced
local domain `(R, 𝔪)` is almost Gorenstein if and only if it admits a canonical fractional ideal
`ω₀` satisfying `1 ≤ ω₀ ≤ Rbar` and `𝔪 * ω₀ ≤ 1`. -/
theorem isAlmostGorenstein_iff_exists_normalized_canonical {R : Type*} [CommRing R] [IsDomain R]
    [IsNoetherianRing R] [IsLocalRing R] (hred : IsAnalyticallyReduced R)
    (hdim : ringKrullDim R = 1) :
    let _ : Ring.KrullDimLE 1 R := Ring.krullDimLE_iff.mpr hdim.le
    IsAlmostGorenstein R ↔
      ∃ ω₀ : FractionalIdeal R⁰ (FractionRing R),
        PaperLib.FractionalIdeal.IsCanonical ω₀ ∧ 1 ≤ ω₀ ∧
          ω₀ ≤ hred.integralClosureFractionalIdeal ∧
          (maximalIdeal R : FractionalIdeal R⁰ (FractionRing R)) * ω₀ ≤ 1 := by
  have : Ring.KrullDimLE 1 R := Ring.krullDimLE_iff.mpr hdim.le
  refine ⟨fun hAG ↦ ?_, fun ⟨ω₀, hω₀, h1_le, hle_S, hmω₀⟩ ↦
    isAlmostGorenstein_of_normalized_canonical hred hdim hω₀ h1_le hle_S hmω₀⟩
  rcases (isAlmostGorenstein_iff R).mp hAG with
    ⟨_, _, _, ω, z, hω_can, hzω, ⟨n, hred_pow⟩, hmω_le⟩
  let Q := FractionRing R
  let S := integralClosure R Q
  have : IsDomain ↥S := Subalgebra.isDomain S
  have : IsPrincipalIdealRing ↥S := hred.isPrincipalIdealRing_integralClosure
  have hinj : Function.Injective (algebraMap R ↥S) :=
    Function.Injective.of_comp (f := Subtype.val) (IsFractionRing.injective R Q)
  have hω_ne : ω ≠ ⊥ := fun hbot ↦ by
    have hreg := hω_can.isRegular
    rw [hbot, FractionalIdeal.coeIdeal_bot] at hreg
    exact PaperLib.FractionalIdeal.not_isRegular_zero hreg
  have hz_ne : z ≠ 0 := fun hz0 ↦ by
    subst hz0
    rw [Ideal.span_singleton_zero, Ideal.bot_mul] at hred_pow
    obtain ⟨a, haω, ha0⟩ := Submodule.exists_mem_ne_zero_of_ne_bot hω_ne
    exact pow_ne_zero (n + 1) ha0 (Ideal.mem_bot.mp (hred_pow ▸ Ideal.pow_mem_pow haω (n + 1)))
  have hzS : ω.map (algebraMap R ↥S) = Ideal.span {algebraMap R ↥S z} :=
    ideal_map_eq_span_of_reduction_of_isPIR hinj hω_ne hzω hred_pow
  let uz : Qˣ := (IsLocalization.map_units Q ⟨z, mem_nonZeroDivisors_of_ne_zero hz_ne⟩).unit
  have huz : (uz : Q) = algebraMap R Q z := IsUnit.unit_spec _
  let ω₀ : FractionalIdeal R⁰ Q :=
    FractionalIdeal.spanSingleton R⁰ (↑uz⁻¹ : Q) * (ω : FractionalIdeal R⁰ Q)
  refine ⟨ω₀, hω_can.spanSingleton_mul uz⁻¹, ?_, ?_, ?_⟩
  · have h1_mem : (1 : Q) ∈ ω₀ := by
      have hmul_mem := FractionalIdeal.mul_mem_mul
        (FractionalIdeal.mem_spanSingleton_self R⁰ (↑uz⁻¹ : Q))
        (FractionalIdeal.mem_coeIdeal_of_mem R⁰ hzω)
      have h1_eq : (↑uz⁻¹ : Q) * algebraMap R Q z = 1 := by
        rw [← huz]
        exact Units.inv_mul uz
      rwa [h1_eq] at hmul_mem
    intro x hx
    obtain ⟨r, rfl⟩ := (FractionalIdeal.mem_one_iff R⁰).mp hx
    have hr_mem : algebraMap R Q r ∈ (ω₀ : Submodule R Q) := by
      simpa only [Algebra.smul_def, mul_one] using (ω₀ : Submodule R Q).smul_mem r h1_mem
    exact hr_mem
  · intro x hx
    have hx' : x ∈ (FractionalIdeal.spanSingleton R⁰ (↑uz⁻¹ : Q) : Submodule R Q) *
        ((ω : FractionalIdeal R⁰ Q) : Submodule R Q) := by
      rwa [← FractionalIdeal.coeToSubmodule_mul]
    rw [FractionalIdeal.coeToSubmodule_spanSingleton, Submodule.span_singleton_mul,
      Submodule.mem_smul_pointwise_iff_exists] at hx'
    obtain ⟨y, hy, rfl⟩ := hx'
    obtain ⟨w, hwω, rfl⟩ := (FractionalIdeal.mem_coeIdeal R⁰).mp hy
    obtain ⟨s, hs⟩ := Ideal.mem_span_singleton.mp (hzS ▸ Ideal.mem_map_of_mem _ hwω)
    have hxeq : (↑uz⁻¹ : Q) * algebraMap R Q w = (s : Q) := by
      have hwQ : algebraMap R Q w = (uz : Q) * (s : Q) := by
        have hs' := congrArg Subtype.val hs
        simp only [Subalgebra.coe_algebraMap, Subalgebra.coe_mul] at hs'
        rwa [← huz] at hs'
      rw [hwQ, ← mul_assoc, Units.inv_mul, one_mul]
    change (↑uz⁻¹ : Q) • algebraMap R Q w ∈ (hred.integralClosureFractionalIdeal : Submodule R Q)
    rw [smul_eq_mul, hxeq]
    exact s.property
  · have hfrac_le : (maximalIdeal R : FractionalIdeal R⁰ Q) * (ω : FractionalIdeal R⁰ Q) ≤
        FractionalIdeal.spanSingleton R⁰ (uz : Q) := by
      rw [huz, ← coeIdeal_span_singleton_eq_spanSingleton z, ← FractionalIdeal.coeIdeal_mul]
      exact (FractionalIdeal.coeIdeal_le_coeIdeal Q).mpr hmω_le
    rw [show (maximalIdeal R : FractionalIdeal R⁰ Q) * ω₀ =
        FractionalIdeal.spanSingleton R⁰ (↑uz⁻¹ : Q) *
          ((maximalIdeal R : FractionalIdeal R⁰ Q) * (ω : FractionalIdeal R⁰ Q)) from by
      dsimp only [ω₀]; ring]
    calc FractionalIdeal.spanSingleton R⁰ (↑uz⁻¹ : Q) *
          ((maximalIdeal R : FractionalIdeal R⁰ Q) * (ω : FractionalIdeal R⁰ Q))
        ≤ FractionalIdeal.spanSingleton R⁰ (↑uz⁻¹ : Q) *
            FractionalIdeal.spanSingleton R⁰ (uz : Q) :=
          mul_le_mul_of_nonneg_left hfrac_le bot_le
      _ = 1 := by
          rw [← map_mul, Units.inv_mul, map_one]

end AnalyticallyReducedCharacterization

section Witnesses

/-- Positive witness: `PowerSeries ℚ` is a nontrivial almost Gorenstein local ring. -/
theorem isAlmostGorenstein_powerSeries_rat :
    Nontrivial (PowerSeries ℚ) ∧ IsAlmostGorenstein (PowerSeries ℚ) := by
  have : TauCeti.IsIwanagaGorenstein (PowerSeries ℚ) :=
    TauCeti.IsIwanagaGorenstein.of_isPrincipalIdealRing (PowerSeries ℚ)
  exact ⟨inferInstance,
    isAlmostGorenstein_of_isIwanagaGorenstein
      (IsDiscreteValuationRing.ringKrullDim_eq_one (PowerSeries ℚ))⟩

/-- Negative witness: the field `ℚ` has Krull dimension `0 ≠ 1`, hence is not almost Gorenstein
in the one-dimensional sense. -/
theorem not_isAlmostGorenstein_rat : ¬ IsAlmostGorenstein ℚ := fun h ↦ by
  rcases (isAlmostGorenstein_iff ℚ).mp h with ⟨_, _, hdim, -⟩
  rw [ringKrullDim_eq_zero_of_field] at hdim
  exact zero_ne_one hdim

end Witnesses

end IsLocalRing
