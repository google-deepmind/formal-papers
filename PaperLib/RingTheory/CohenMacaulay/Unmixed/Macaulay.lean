module

public import PaperLib.RingTheory.CohenMacaulay.Unmixed.Defs
public import PaperLib.RingTheory.RegularLocalRing.SerreIntersection
public import TauCeti.RingTheory.CohenMacaulay.Ring

import PaperLib.RingTheory.Depth.Grade
import Mathlib.RingTheory.Ideal.Quotient.Noetherian
import TauCeti.RingTheory.CohenMacaulay.Height
import TauCeti.RingTheory.CohenMacaulay.RegularSequence
import TauCeti.RingTheory.Depth.WeaklyRegular

/-!
# Grade–Height Equality, Catenary Complementarity, and Macaulay's Unmixedness Theorem

This module proves grade–height equality `I.depth (ModuleCat.of R R) = I.height` over
Cohen–Macaulay rings, catenary dimension complementarity
`I.height + ringKrullDim (R ⧸ I) = ringKrullDim R` for arbitrary proper ideals of Cohen–Macaulay
local rings, Macaulay's unmixedness theorem and quotient permanence for height-generated and
regular-sequence ideals, and the converse four-way characterization of Cohen–Macaulay rings among
Noetherian rings (`TauCeti.Ring.isCohenMacaulay_unmixed_tfae`).

## Main declarations

- `TauCeti.Ring.IsCohenMacaulay.grade_eq_height`, `TauCeti.Ring.IsCohenMacaulay.grade_lt_top`,
  `TauCeti.Ring.IsCohenMacaulay.exists_isWeaklyRegular_iff_le_height`,
  `TauCeti.Ring.IsCohenMacaulay.exists_isRegular_iff_le_height`: grade–height equality and regular
  sequence existence over Cohen–Macaulay rings.
- `Module.IsCohenMacaulay.height_add_ringKrullDim_quotient_of_ne_top`,
  `Module.IsCohenMacaulay.isCatenaryComplementary_of_ne_top`,
  `Module.IsCohenMacaulay.depth_self_add_ringKrullDim_quotient_of_ne_top`,
  `TauCeti.Ring.IsCohenMacaulay.height_add_ringKrullDim_quotient_of_ne_top`,
  `TauCeti.Ring.IsCohenMacaulay.isCatenaryComplementary_of_ne_top`,
  `TauCeti.Ring.IsCohenMacaulay.depth_self_add_ringKrullDim_quotient_of_ne_top`: proper-ideal
  catenary complementarity in Cohen–Macaulay local rings.
- `TauCeti.Ring.IsCohenMacaulay.ofList_tfae`,
  `TauCeti.Ring.IsCohenMacaulay.quotient_ofList_of_le_height`,
  `TauCeti.Ring.IsCohenMacaulay.quotient_of_isWeaklyRegular`,
  `TauCeti.Ring.IsCohenMacaulay.quotient_of_isRegular`,
  `TauCeti.Ring.IsCohenMacaulay.isHeightUnmixed_ofList_of_le_height`,
  `TauCeti.Ring.IsCohenMacaulay.isHeightUnmixed_ofList_of_height_eq`,
  `TauCeti.Ring.IsCohenMacaulay.isUnmixed_ofList_of_le_height`,
  `TauCeti.Ring.IsCohenMacaulay.isHeightUnmixed_of_isHeightGenerated`,
  `TauCeti.Ring.IsCohenMacaulay.isHeightUnmixed_ofList_of_isWeaklyRegular`,
  `TauCeti.Ring.IsCohenMacaulay.isHeightUnmixed_ofList_of_isRegular`,
  `TauCeti.Ring.isCohenMacaulay_unmixed_tfae`: Macaulay's unmixedness theorem and converse `TFAE`.
-/
@[expose] public section

universe u

open CategoryTheory IsLocalRing RingTheory.Sequence Pointwise

/-! ### Grade–height equality and ideal catenary complementarity -/

namespace TauCeti.Ring.IsCohenMacaulay

section GradeEqHeight

variable {R : Type u} [CommRing R] [TauCeti.Ring.IsCohenMacaulay R]

/-- **Grade–height equality over a Cohen–Macaulay ring.** Every ideal `I` of a Cohen–Macaulay ring
`R` satisfies `I.depth (ModuleCat.of R R) = I.height` in `ℕ∞`. -/
theorem grade_eq_height (I : Ideal R) : I.depth (ModuleCat.of R R) = I.height := by
  rw [I.depth_eq_iInf_prime (ModuleCat.of R R)]
  have hstalk (p : PrimeSpectrum R) :
      IsLocalRing.depth (ModuleCat.of (Localization.AtPrime p.asIdeal)
        (LocalizedModule p.asIdeal.primeCompl R)) = p.asIdeal.height := by
    rw [Ideal.depth_localizedModule_self p.asIdeal]
    have hd := (TauCeti.Ring.IsCohenMacaulay.isCohenMacaulay_localization p.asIdeal).depth_eq
    rw [Module.supportDim_self_eq_ringKrullDim,
      IsLocalization.AtPrime.ringKrullDim_eq_height p.asIdeal] at hd
    exact WithBot.coe_inj.mp hd
  simp_rw [hstalk]; refine le_antisymm ?_ (le_iInf₂ fun _ hIp ↦ Ideal.height_mono hIp)
  rw [I.height_eq_inf_minimalPrimes]
  exact le_iInf₂ fun q hq ↦ iInf₂_le (⟨q, hq.isPrime⟩ : PrimeSpectrum R) hq.le

/-- Over a Cohen–Macaulay ring `R`, every proper ideal `I ≠ ⊤` has
`I.depth (ModuleCat.of R R) < ⊤`. -/
theorem grade_lt_top {I : Ideal R} (hI : I ≠ ⊤) : I.depth (ModuleCat.of R R) < ⊤ :=
  grade_eq_height I ▸ Ideal.height_lt_top hI

/-- Over a Cohen–Macaulay ring `R`, `I` contains a weakly `R`-regular sequence of length `k` iff
`(k : ℕ∞) ≤ I.height`. -/
theorem exists_isWeaklyRegular_iff_le_height (I : Ideal R) (k : ℕ) :
    (∃ rs : List R, (∀ r ∈ rs, r ∈ I) ∧ rs.length = k ∧ IsWeaklyRegular R rs) ↔
      (k : ℕ∞) ≤ I.height := by
  rw [← grade_eq_height]
  refine ⟨fun ⟨rs, hmem, hlen, hreg⟩ ↦
      hlen ▸ I.length_le_depth_of_isWeaklyRegular (ModuleCat.of R R) rs hreg hmem, fun hk ↦ ?_⟩
  obtain ⟨rs, hlen, hmem, hreg⟩ := I.exists_isWeaklyRegular_of_le_depth (ModuleCat.of R R) hk
  exact ⟨rs, hmem, hlen, hreg⟩

/-- Over a Cohen–Macaulay ring `R`, a proper ideal `I ≠ ⊤` contains an `R`-regular sequence of
length `k` iff `(k : ℕ∞) ≤ I.height`. -/
theorem exists_isRegular_iff_le_height {I : Ideal R} (hI : I ≠ ⊤) (k : ℕ) :
    (∃ rs : List R, (∀ r ∈ rs, r ∈ I) ∧ rs.length = k ∧ IsRegular R rs) ↔ (k : ℕ∞) ≤ I.height := by
  rw [← exists_isWeaklyRegular_iff_le_height]
  refine ⟨fun ⟨rs, hmem, hlen, hreg⟩ ↦ ⟨rs, hmem, hlen, hreg.toIsWeaklyRegular⟩,
    fun ⟨rs, hmem, hlen, hreg⟩ ↦ ⟨rs, hmem, hlen, ⟨hreg, fun htop ↦ hI ?_⟩⟩⟩
  rw [Ideal.smul_eq_mul, Ideal.mul_top] at htop
  exact top_le_iff.mp (htop.le.trans (Ideal.span_le.mpr hmem))

end GradeEqHeight

end TauCeti.Ring.IsCohenMacaulay

namespace Module.IsCohenMacaulay

section LocalCatenary

variable {R : Type u} [CommRing R] [IsLocalRing R] [IsNoetherianRing R]

/-- **Ideal catenary complementarity in a Cohen–Macaulay local ring.** Every proper ideal `I ≠ ⊤`
in a Cohen–Macaulay Noetherian local ring `R` satisfies
`I.height + ringKrullDim (R ⧸ I) = ringKrullDim R` in `WithBot ℕ∞`. -/
theorem height_add_ringKrullDim_quotient_of_ne_top (hR : Module.IsCohenMacaulay R R)
    {I : Ideal R} (hI : I ≠ ⊤) :
    (I.height : WithBot ℕ∞) + ringKrullDim (R ⧸ I) = ringKrullDim R := by
  refine le_antisymm I.height_add_ringKrullDim_quotient_le ?_
  obtain ⟨n, hn⟩ := ENat.ne_top_iff_exists.mp (Ideal.height_ne_top hI)
  obtain ⟨p, hp, hp_le⟩ : ∃ p ∈ I.minimalPrimes, p.height ≤ n := by
    by_contra! hlt
    have hge : (n + 1 : ℕ∞) ≤ I.height :=
      I.height_eq_inf_minimalPrimes ▸ le_iInf₂ fun p hp ↦ Order.add_one_le_of_lt (hlt p hp)
    rw [← hn] at hge; exact absurd (by exact_mod_cast hge : n + 1 ≤ n) (Nat.not_succ_le_self n)
  have : p.IsPrime := hp.isPrime
  have hp_ht : p.height = I.height := le_antisymm (hn ▸ hp_le) (Ideal.height_mono hp.le)
  calc ringKrullDim R
      = (p.height : WithBot ℕ∞) + ringKrullDim (R ⧸ p) :=
          (hR.height_add_ringKrullDim_quotient p).symm
    _ = (I.height : WithBot ℕ∞) + ringKrullDim (R ⧸ p) := by rw [hp_ht]
    _ ≤ (I.height : WithBot ℕ∞) + ringKrullDim (R ⧸ I) := by
        gcongr; exact ringKrullDim_le_of_surjective _ (Ideal.Quotient.factor_surjective hp.le)

/-- Every proper ideal `I ≠ ⊤` in a Cohen–Macaulay Noetherian local ring `R` satisfies
`Ideal.IsCatenaryComplementary`. -/
theorem isCatenaryComplementary_of_ne_top (hR : Module.IsCohenMacaulay R R)
    {I : Ideal R} (hI : I ≠ ⊤) : I.IsCatenaryComplementary :=
  (Ideal.isCatenaryComplementary_iff I).mpr (hR.height_add_ringKrullDim_quotient_of_ne_top hI)

/-- Every proper ideal `I ≠ ⊤` in a Cohen–Macaulay Noetherian local ring `R` satisfies
`I.depth (ModuleCat.of R R) + ringKrullDim (R ⧸ I) = ringKrullDim R` in `WithBot ℕ∞`. -/
theorem depth_self_add_ringKrullDim_quotient_of_ne_top (hR : Module.IsCohenMacaulay R R)
    {I : Ideal R} (hI : I ≠ ⊤) :
    (I.depth (ModuleCat.of R R) : WithBot ℕ∞) + ringKrullDim (R ⧸ I) = ringKrullDim R := by
  have : TauCeti.Ring.IsCohenMacaulay R := TauCeti.Ring.isCohenMacaulay_iff_of_isLocalRing.mpr hR
  rw [TauCeti.Ring.IsCohenMacaulay.grade_eq_height]
  exact hR.height_add_ringKrullDim_quotient_of_ne_top hI

end LocalCatenary

end Module.IsCohenMacaulay

namespace TauCeti.Ring.IsCohenMacaulay

section LocalRingComplementarity

variable {R : Type u} [CommRing R] [IsLocalRing R] [TauCeti.Ring.IsCohenMacaulay R]

/-- Over a local Cohen–Macaulay ring `R`, every proper ideal `I ≠ ⊤` satisfies
`I.height + ringKrullDim (R ⧸ I) = ringKrullDim R`. -/
theorem height_add_ringKrullDim_quotient_of_ne_top {I : Ideal R} (hI : I ≠ ⊤) :
    (I.height : WithBot ℕ∞) + ringKrullDim (R ⧸ I) = ringKrullDim R :=
  (TauCeti.Ring.isCohenMacaulay_iff_of_isLocalRing.mp ‹_›
    : Module.IsCohenMacaulay R R).height_add_ringKrullDim_quotient_of_ne_top hI

/-- Over a local Cohen–Macaulay ring `R`, every proper ideal `I ≠ ⊤` satisfies
`Ideal.IsCatenaryComplementary`. -/
theorem isCatenaryComplementary_of_ne_top {I : Ideal R} (hI : I ≠ ⊤) :
    I.IsCatenaryComplementary :=
  (TauCeti.Ring.isCohenMacaulay_iff_of_isLocalRing.mp ‹_›
    : Module.IsCohenMacaulay R R).isCatenaryComplementary_of_ne_top hI

/-- Over a local Cohen–Macaulay ring `R`, every proper ideal `I ≠ ⊤` satisfies
`I.depth (ModuleCat.of R R) + ringKrullDim (R ⧸ I) = ringKrullDim R`. -/
theorem depth_self_add_ringKrullDim_quotient_of_ne_top {I : Ideal R} (hI : I ≠ ⊤) :
    (I.depth (ModuleCat.of R R) : WithBot ℕ∞) + ringKrullDim (R ⧸ I) = ringKrullDim R :=
  (TauCeti.Ring.isCohenMacaulay_iff_of_isLocalRing.mp ‹_›
    : Module.IsCohenMacaulay R R).depth_self_add_ringKrullDim_quotient_of_ne_top hI

end LocalRingComplementarity

end TauCeti.Ring.IsCohenMacaulay

/-! ### Macaulay's unmixedness theorem and characterization of Cohen–Macaulay rings -/

private lemma height_le_height_map_localization {R : Type*} [CommRing R] (M : Submonoid R)
    (S : Type*) [CommRing S] [Algebra R S] [IsLocalization M S] (I : Ideal R) :
    I.height ≤ (I.map (algebraMap R S)).height := by
  rw [(I.map (algebraMap R S)).height_eq_inf_minimalPrimes]
  refine le_iInf₂ fun Q hQ ↦ ?_
  have : Q.IsPrime := hQ.isPrime
  rw [← IsLocalization.height_under M Q]
  exact Ideal.height_mono (Ideal.le_comap_map.trans (Ideal.comap_mono hQ.le))

private noncomputable def localizedModuleQuotientEquiv {R : Type u} [CommRing R]
    (I : Ideal R) (p : Ideal R) [p.IsPrime] :
    LocalizedModule p.primeCompl (R ⧸ I) ≃ₗ[Localization.AtPrime p]
      Localization.AtPrime p ⧸ I.map (algebraMap R (Localization.AtPrime p)) :=
  let S := Localization.AtPrime p
  ((IsLocalizedModule.iso p.primeCompl
    (I.toLocalizedQuotient' S p.primeCompl (Algebra.linearMap R S))
    ).extendScalarsOfIsLocalization p.primeCompl S).trans
    (Submodule.quotEquivOfEq _ _ (Ideal.localized'_eq_map S p.primeCompl I))

namespace TauCeti.Ring.IsCohenMacaulay

section MacaulayForward

variable {R : Type u} [CommRing R] [TauCeti.Ring.IsCohenMacaulay R]

/-- **Equivalence of height-generation, grade-generation, and stalk regularity.** Over a
Cohen–Macaulay ring `R`, for any `rs : List R` with `Ideal.ofList rs ≠ ⊤`, height-generation,
grade-generation, and prime-stalk regularity over `V(Ideal.ofList rs)` are equivalent. -/
theorem ofList_tfae {rs : List R} (hI : Ideal.ofList rs ≠ ⊤) :
    [(rs.length : ℕ∞) ≤ (Ideal.ofList rs).height,
     (Ideal.ofList rs).height = rs.length,
     (rs.length : ℕ∞) ≤ (Ideal.ofList rs).depth (ModuleCat.of R R),
     (Ideal.ofList rs).depth (ModuleCat.of R R) = rs.length,
     ∀ (p : Ideal R) [p.IsPrime], Ideal.ofList rs ≤ p →
       IsRegular (Localization.AtPrime p)
         (rs.map (algebraMap R (Localization.AtPrime p)))].TFAE := by
  tfae_have 1 ↔ 2 :=
    ⟨fun h ↦ le_antisymm (Ideal.height_ofList_le_length rs hI) h, fun h ↦ h.symm.le⟩
  tfae_have 1 ↔ 3 := by rw [grade_eq_height]
  tfae_have 2 ↔ 4 := by rw [grade_eq_height]
  tfae_have 2 → 5 := by
    intro hht p _ hIp
    let S := Localization.AtPrime p
    let rsS := rs.map (algebraMap R S)
    have hrsS_mem : ∀ x ∈ rsS, x ∈ maximalIdeal S := fun x hx ↦ by
      obtain ⟨r, hr, rfl⟩ := List.mem_map.mp hx
      exact (IsLocalization.AtPrime.to_map_mem_maximal_iff S p r).mpr (hIp (Ideal.subset_span hr))
    have hIS_ne_top : Ideal.ofList rsS ≠ ⊤ :=
      ne_top_of_le_ne_top Ideal.IsPrime.ne_top' (Ideal.span_le.mpr hrsS_mem)
    have hIS_ht : (Ideal.ofList rsS).height = rsS.length :=
      le_antisymm (Ideal.height_ofList_le_length rsS hIS_ne_top) <| by
        rw [List.length_map, ← hht, ← Ideal.map_ofList]
        exact height_le_height_map_localization p.primeCompl S (Ideal.ofList rs)
    have hcmS := TauCeti.Ring.IsCohenMacaulay.isCohenMacaulay_localization p
    refine (hcmS.isRegular_iff_supportDim_add_length_eq_supportDim rsS hrsS_mem).mpr ?_
    have hsmul : Ideal.ofList rsS • (⊤ : Submodule S S) = Ideal.ofList rsS := by
      rw [Ideal.smul_eq_mul, Ideal.mul_top]
    rw [Module.supportDim_eq_of_equiv (Submodule.quotEquivOfEq _ _ hsmul),
      Module.supportDim_quotient_eq_ringKrullDim, Module.supportDim_self_eq_ringKrullDim,
      add_comm, ← WithBot.coe_natCast, ← hIS_ht]
    exact hcmS.height_add_ringKrullDim_quotient_of_ne_top hIS_ne_top
  tfae_have 5 → 3 := by
    intro hreg; rw [Ideal.le_depth_iff_forall_prime]; intro p _ hIp
    let S := Localization.AtPrime p
    have hregS : IsRegular S (rs.map (algebraMap R S)) := hreg p hIp
    rw [Ideal.depth_localizedModule_self p, ← List.length_map (f := algebraMap R S)]
    exact (maximalIdeal S).length_le_depth_of_isWeaklyRegular (ModuleCat.of S S) _
      hregS.toIsWeaklyRegular fun _ hx ↦ hregS.mem_maximalIdeal hx
  tfae_finish

/-- Over a Cohen–Macaulay ring `R`, if `rs : List R` generates `I = Ideal.ofList rs ≠ ⊤` with
`(rs.length : ℕ∞) ≤ I.height`, then `R ⧸ I` is a Cohen–Macaulay ring. -/
theorem quotient_ofList_of_le_height {rs : List R} (hI : Ideal.ofList rs ≠ ⊤)
    (hle : (rs.length : ℕ∞) ≤ (Ideal.ofList rs).height) :
    TauCeti.Ring.IsCohenMacaulay (R ⧸ Ideal.ofList rs) := by
  have hstalk := ((ofList_tfae hI).out 1 5).mp hle
  refine TauCeti.Ring.isCohenMacaulay_iff_forall_localization.mpr fun P _ ↦ ?_
  let I := Ideal.ofList rs
  let p := P.comap (Ideal.Quotient.mk I)
  have : p.IsPrime := Ideal.comap_isPrime P (Ideal.Quotient.mk I)
  let B := Localization.AtPrime p
  let rsB := rs.map (algebraMap R B)
  have hregB : IsRegular B rsB :=
    hstalk p (I.mk_ker.symm.trans_le (Ideal.ker_le_comap (Ideal.Quotient.mk I)))
  have hquotB : Module.IsCohenMacaulay B (B ⧸ Ideal.ofList rsB • (⊤ : Submodule B B)) :=
    (Module.isCohenMacaulay_quotient_ofList_smul_iff rsB hregB).mpr
      (TauCeti.Ring.IsCohenMacaulay.isCohenMacaulay_localization p)
  have heqB : Ideal.ofList rsB • (⊤ : Submodule B B) = I.map (algebraMap R B) := by
    rw [Ideal.smul_eq_mul, Ideal.mul_top, Ideal.map_ofList]
  have : Nontrivial (B ⧸ I.map (algebraMap R B)) := heqB ▸ hregB.quot_ofList_smul_nontrivial ⊤
  have : IsLocalRing (B ⧸ I.map (algebraMap R B)) := .of_surjective' _ Ideal.Quotient.mk_surjective
  rw [(Submodule.quotEquivOfEq _ _ heqB).isCohenMacaulay_iff] at hquotB
  have hloc : IsLocalization P.primeCompl (B ⧸ I.map (algebraMap R B)) := by
    rw [← P.map_primeCompl_comap_of_surjective _ Ideal.Quotient.mk_surjective]
    exact (inferInstance : IsLocalization (Algebra.algebraMapSubmonoid (R ⧸ I) p.primeCompl)
      (B ⧸ I.map (algebraMap R B)))
  exact (IsLocalization.algEquiv P.primeCompl (B ⧸ I.map (algebraMap R B))
    (Localization.AtPrime P)).toRingEquiv.isCohenMacaulay_self_iff.mp
    ((Module.isCohenMacaulay_iff_isCohenMacaulay_of_surjective
      Ideal.Quotient.mk_surjective).mp hquotB)

/-- Over a Cohen–Macaulay ring `R`, the quotient by any weakly `R`-regular sequence `rs` with
`Ideal.ofList rs ≠ ⊤` is a Cohen–Macaulay ring. -/
theorem quotient_of_isWeaklyRegular {rs : List R} (hreg : IsWeaklyRegular R rs)
    (hI : Ideal.ofList rs ≠ ⊤) : TauCeti.Ring.IsCohenMacaulay (R ⧸ Ideal.ofList rs) :=
  quotient_ofList_of_le_height hI <| grade_eq_height (Ideal.ofList rs) ▸
    (Ideal.ofList rs).length_le_depth_of_isWeaklyRegular (ModuleCat.of R R) rs hreg
      fun _ hr ↦ Ideal.subset_span hr

/-- Over a Cohen–Macaulay ring `R`, the quotient by any `R`-regular sequence `rs` is a
Cohen–Macaulay ring. -/
theorem quotient_of_isRegular {rs : List R} (hreg : IsRegular R rs) :
    TauCeti.Ring.IsCohenMacaulay (R ⧸ Ideal.ofList rs) :=
  quotient_of_isWeaklyRegular hreg.toIsWeaklyRegular fun htop ↦
    hreg.top_ne_smul (by rw [Ideal.smul_eq_mul, Ideal.mul_top, htop])

/-- **Macaulay's unmixedness theorem.** Over a Cohen–Macaulay ring `R`, if `rs : List R` generates
`I = Ideal.ofList rs ≠ ⊤` with `(rs.length : ℕ∞) ≤ I.height`, then `I` is height-unmixed of height
`rs.length`. -/
theorem isHeightUnmixed_ofList_of_le_height {rs : List R} (hI : Ideal.ofList rs ≠ ⊤)
    (hle : (rs.length : ℕ∞) ≤ (Ideal.ofList rs).height) :
    (Ideal.ofList rs).IsHeightUnmixed rs.length := by
  have hstalk := ((ofList_tfae hI).out 1 5).mp hle
  have hht_eq : (Ideal.ofList rs).height = rs.length := ((ofList_tfae hI).out 1 2).mp hle
  let I := Ideal.ofList rs
  have hkey : ∀ p ∈ associatedPrimes R (R ⧸ I), p ∈ I.minimalPrimes ∧ p.height = rs.length := by
    intro p hp
    have : p.IsPrime := hp.isPrime
    have hIp : I ≤ p := by
      simpa [Submodule.annihilator_top, Ideal.annihilator_quotient] using hp.annihilator_le
    let B := Localization.AtPrime p
    let rsB := rs.map (algebraMap R B)
    have hregB : IsRegular B rsB := hstalk p hIp
    have hd0 : IsLocalRing.depth (ModuleCat.of B (LocalizedModule p.primeCompl (R ⧸ I))) = 0 :=
      (Ideal.FG.depth_localizedModule_eq_zero_iff (IsNoetherian.noetherian p)).mpr hp
    have heqB : I.map (algebraMap R B) = Ideal.ofList rsB • (⊤ : Submodule B B) := by
      rw [Ideal.smul_eq_mul, Ideal.mul_top, Ideal.map_ofList]
    rw [IsLocalRing.depth_eq_of_linearEquiv
      ((localizedModuleQuotientEquiv I p).trans (Submodule.quotEquivOfEq _ _ heqB))] at hd0
    have hdB : IsLocalRing.depth (ModuleCat.of B B) = rs.length := by
      have hadd := IsLocalRing.depth_add_length_eq_depth_of_isRegular rsB hregB
      rwa [hd0, zero_add, List.length_map, eq_comm] at hadd
    have hdimB := (TauCeti.Ring.IsCohenMacaulay.isCohenMacaulay_localization p).depth_eq
    rw [hdB, Module.supportDim_self_eq_ringKrullDim,
      IsLocalization.AtPrime.ringKrullDim_eq_height p B] at hdimB
    have hp_ht : p.height = rs.length := (WithBot.coe_inj.mp hdimB).symm
    exact ⟨Ideal.mem_minimalPrimes_of_height_le hIp (hp_ht.trans_le hht_eq.symm.le), hp_ht⟩
  exact ⟨Ideal.isUnmixed_iff_subset.mpr fun p hp ↦ (hkey p hp).1, fun p hp ↦ (hkey p hp).2⟩

/-- Over a Cohen–Macaulay ring `R`, if `Ideal.ofList rs ≠ ⊤` has height `rs.length`, then
`Ideal.ofList rs` is height-unmixed of height `rs.length`. -/
theorem isHeightUnmixed_ofList_of_height_eq {rs : List R} (hI : Ideal.ofList rs ≠ ⊤)
    (hht : (Ideal.ofList rs).height = rs.length) :
    (Ideal.ofList rs).IsHeightUnmixed rs.length :=
  isHeightUnmixed_ofList_of_le_height hI hht.symm.le

/-- Over a Cohen–Macaulay ring `R`, any proper ideal `Ideal.ofList rs ≠ ⊤` with
`(rs.length : ℕ∞) ≤ (Ideal.ofList rs).height` is unmixed. -/
theorem isUnmixed_ofList_of_le_height {rs : List R} (hI : Ideal.ofList rs ≠ ⊤)
    (hle : (rs.length : ℕ∞) ≤ (Ideal.ofList rs).height) : (Ideal.ofList rs).IsUnmixed :=
  (isHeightUnmixed_ofList_of_le_height hI hle).isUnmixed

/-- Over a Cohen–Macaulay ring `R`, any ideal `I` height-generated by `rs` is height-unmixed of
height `rs.length`. -/
theorem isHeightUnmixed_of_isHeightGenerated {I : Ideal R} {rs : List R}
    (h : I.IsHeightGenerated rs) : I.IsHeightUnmixed rs.length :=
  h.ofList_eq ▸ isHeightUnmixed_ofList_of_height_eq (h.ofList_eq.symm ▸ h.ne_top)
    (h.ofList_eq.symm ▸ h.height_eq)

/-- Over a Cohen–Macaulay ring `R`, any proper ideal generated by a weakly `R`-regular sequence
`rs` is height-unmixed of height `rs.length`. -/
theorem isHeightUnmixed_ofList_of_isWeaklyRegular {rs : List R} (hreg : IsWeaklyRegular R rs)
    (hI : Ideal.ofList rs ≠ ⊤) : (Ideal.ofList rs).IsHeightUnmixed rs.length :=
  isHeightUnmixed_ofList_of_le_height hI <| grade_eq_height (Ideal.ofList rs) ▸
    (Ideal.ofList rs).length_le_depth_of_isWeaklyRegular (ModuleCat.of R R) rs hreg
      fun _ hr ↦ Ideal.subset_span hr

/-- Over a Cohen–Macaulay ring `R`, the ideal generated by any `R`-regular sequence `rs` is
height-unmixed of height `rs.length`. -/
theorem isHeightUnmixed_ofList_of_isRegular {rs : List R} (hreg : IsRegular R rs) :
    (Ideal.ofList rs).IsHeightUnmixed rs.length :=
  isHeightUnmixed_ofList_of_isWeaklyRegular hreg.toIsWeaklyRegular fun htop ↦
    hreg.top_ne_smul (by rw [Ideal.smul_eq_mul, Ideal.mul_top, htop])

end MacaulayForward

end TauCeti.Ring.IsCohenMacaulay

namespace TauCeti.Ring

section MacaulayConverse

variable {R : Type u} [CommRing R] [IsNoetherianRing R]

private lemma exists_ofList_height_and_isRegular_atPrime
    (hunmix : ∀ rs : List R, Ideal.ofList rs ≠ ⊤ →
      (rs.length : ℕ∞) ≤ (Ideal.ofList rs).height → (Ideal.ofList rs).IsUnmixed)
    (p : Ideal R) [p.IsPrime] {h : ℕ} (hh : p.height = h) :
    ∀ i ≤ h, ∃ rs : List R, rs.length = i ∧ Ideal.ofList rs ≤ p ∧ (Ideal.ofList rs).height = i ∧
      IsRegular (Localization.AtPrime p) (rs.map (algebraMap R (Localization.AtPrime p))) := by
  let S := Localization.AtPrime p
  intro i; induction i with
  | zero =>
    intro _
    have : Nontrivial R := (subsingleton_or_nontrivial R).resolve_left fun _ ↦
      Ideal.IsPrime.ne_top ‹_› (Subsingleton.elim p ⊤)
    exact ⟨[], rfl, by rw [Ideal.ofList_nil]; exact bot_le,
      by rw [Ideal.ofList_nil, Ideal.height_bot, Nat.cast_zero], IsRegular.nil S S⟩
  | succ i ih =>
    intro hi
    obtain ⟨rs, hlen, hrs_le, hrs_ht, hreg⟩ := ih (Nat.le_of_succ_le hi)
    let I := Ideal.ofList rs
    have hI_ne_top : I ≠ ⊤ := ne_top_of_le_ne_top Ideal.IsPrime.ne_top' hrs_le
    have hnot_sub : ¬ (p : Set R) ⊆ ⋃ q ∈ I.minimalPrimes, (q : Set R) := fun hsub ↦ by
      obtain ⟨q, hq, hpq⟩ := (Ideal.subset_union_prime_finite
        I.finite_minimalPrimes_of_isNoetherianRing (f := id) 0 0
        fun _ hq _ _ ↦ hq.isPrime).mp hsub
      have hq_le : q.height ≤ i := hlen ▸ Ideal.height_le_length_of_mem_minimalPrimes_ofList hq
      have hp_le : (h : ℕ∞) ≤ i := hh ▸ (Ideal.height_mono hpq).trans hq_le
      exact absurd (ENat.natCast_le_natCast.mp hp_le) (not_le_of_gt (Nat.lt_of_succ_le hi))
    obtain ⟨a, hap, ha_notMem⟩ := Set.not_subset.mp hnot_sub
    have ha_min : ∀ q ∈ I.minimalPrimes, a ∉ q := fun _ hq haq ↦
      ha_notMem (Set.mem_biUnion hq haq)
    let rs' := rs ++ [a]
    have hlen' : rs'.length = i + 1 := by simp [rs', hlen]
    have hrs'_eq : Ideal.ofList rs' = I ⊔ Ideal.span {a} := by
      rw [Ideal.ofList_append, Ideal.ofList_singleton]
    have hrs'_le : Ideal.ofList rs' ≤ p :=
      hrs'_eq ▸ sup_le hrs_le ((Ideal.span_singleton_le_iff_mem p).mpr hap)
    have hI'_ne_top : Ideal.ofList rs' ≠ ⊤ := ne_top_of_le_ne_top Ideal.IsPrime.ne_top' hrs'_le
    have hrs'_ht : (Ideal.ofList rs').height = (i + 1 : ℕ) := by
      refine le_antisymm (hlen' ▸ Ideal.height_ofList_le_length rs' hI'_ne_top) ?_
      rw [(Ideal.ofList rs').height_eq_inf_minimalPrimes]; refine le_iInf₂ fun r hr ↦ ?_
      have : r.IsPrime := hr.isPrime
      obtain ⟨q, hq, hqr⟩ := Ideal.exists_minimalPrimes_le (le_sup_left.trans (hrs'_eq ▸ hr.le))
      have : q.IsPrime := hq.isPrime
      have har : a ∈ r :=
        hr.le (hrs'_eq.symm ▸ Ideal.mem_sup_right (Ideal.mem_span_singleton_self a))
      calc ((i + 1 : ℕ) : ℕ∞) = I.height + 1 := by rw [hrs_ht, Nat.cast_succ]
        _ ≤ q.height + 1 := add_le_add_left (Ideal.height_mono hq.le) 1
        _ ≤ r.height := Ideal.height_add_one_le_of_lt_of_isPrime
            (lt_of_le_of_ne hqr fun heq ↦ ha_min q hq (heq ▸ har))
    have hrs'S_mem : ∀ x ∈ rs'.map (algebraMap R S), x ∈ maximalIdeal S := fun x hx ↦ by
      obtain ⟨r, hr, rfl⟩ := List.mem_map.mp hx
      exact (IsLocalization.AtPrime.to_map_mem_maximal_iff S p r).mpr
        (hrs'_le (Ideal.subset_span hr))
    have hreg_a : IsSMulRegular (S ⧸ I.map (algebraMap R S)) (algebraMap R S a) := by
      by_contra hnot_reg
      have hmem_ass : algebraMap R S a ∈
          ⋃ P ∈ associatedPrimes S (S ⧸ I.map (algebraMap R S)), (P : Set S) := by
        rwa [biUnion_associatedPrimes_eq_compl_regular]
      obtain ⟨P, hP, haP⟩ : ∃ P ∈ associatedPrimes S (S ⧸ I.map (algebraMap R S)),
          algebraMap R S a ∈ P := by simpa using hmem_ass
      have hP' : P ∈ associatedPrimes S (LocalizedModule p.primeCompl (R ⧸ I)) :=
        ((localizedModuleQuotientEquiv I p).isAssociatedPrime_iff (I := P)).mpr hP
      have hcomap : P.comap (algebraMap R S) ∈ associatedPrimes R (R ⧸ I) := by
        open Module.associatedPrimes in
        rw [← Set.mem_preimage,
          preimage_comap_associatedPrimes_eq_associatedPrimes_of_isLocalizedModule
            p.primeCompl S (LocalizedModule.mkLinearMap p.primeCompl (R ⧸ I))]
        exact hP'
      rw [(hunmix rs hI_ne_top (hlen.symm ▸ hrs_ht.symm.le)).associatedPrimes_eq] at hcomap
      exact ha_min (P.comap (algebraMap R S)) hcomap haP
    have heqS : Ideal.ofList (rs.map (algebraMap R S)) • (⊤ : Submodule S S) =
        I.map (algebraMap R S) := by rw [Ideal.smul_eq_mul, Ideal.mul_top, Ideal.map_ofList]
    have hreg_a' : IsSMulRegular
        (S ⧸ Ideal.ofList (rs.map (algebraMap R S)) • (⊤ : Submodule S S))
        (algebraMap R S a) := fun x y hxy ↦ by
      let eS := Submodule.quotEquivOfEq _ _ heqS
      refine eS.injective (hreg_a ?_)
      change algebraMap R S a • eS x = algebraMap R S a • eS y
      rw [← eS.map_smul, ← eS.map_smul]; exact congrArg eS hxy
    have hweak' : IsWeaklyRegular S (rs'.map (algebraMap R S)) := by
      rw [show rs'.map (algebraMap R S) = rs.map (algebraMap R S) ++ [algebraMap R S a] by
        simp [rs'], isWeaklyRegular_append_iff]
      exact ⟨hreg.toIsWeaklyRegular, (isWeaklyRegular_singleton_iff _ _).mpr hreg_a'⟩
    exact ⟨rs', hlen', hrs'_le, hrs'_ht,
      (isRegular_iff_isWeaklyRegular_of_subset_maximalIdeal hrs'S_mem).mpr hweak'⟩

/-- **Characterization of Cohen–Macaulay rings via grade–height equality and Macaulay's
unmixedness.** Over an arbitrary Noetherian commutative ring `R`, `TauCeti.Ring.IsCohenMacaulay R`,
grade–height equality `I.depth (ModuleCat.of R R) = I.height` for all proper ideals `I ≠ ⊤`,
unmixedness of all proper ideals `Ideal.ofList rs ≠ ⊤` with
`(rs.length : ℕ∞) ≤ (Ideal.ofList rs).height`, and height-unmixedness of all proper ideals
`Ideal.ofList rs ≠ ⊤` of height `rs.length` are equivalent. -/
theorem isCohenMacaulay_unmixed_tfae :
    [TauCeti.Ring.IsCohenMacaulay R,
     ∀ I : Ideal R, I ≠ ⊤ → I.depth (ModuleCat.of R R) = I.height,
     ∀ rs : List R, Ideal.ofList rs ≠ ⊤ →
       (rs.length : ℕ∞) ≤ (Ideal.ofList rs).height → (Ideal.ofList rs).IsUnmixed,
     ∀ rs : List R, Ideal.ofList rs ≠ ⊤ →
       (Ideal.ofList rs).height = rs.length →
         (Ideal.ofList rs).IsHeightUnmixed rs.length].TFAE := by
  tfae_have 1 → 2 := fun h I _ ↦ h.grade_eq_height I
  tfae_have 2 → 1 := fun h2 ↦ isCohenMacaulay_iff_forall_localization.mpr fun p hp ↦ by
    rw [Module.isCohenMacaulay_iff_supportDim_le_depth, Module.supportDim_self_eq_ringKrullDim,
      IsLocalization.AtPrime.ringKrullDim_eq_height p, WithBot.coe_le_coe,
      ← Ideal.depth_localizedModule_self p, ← h2 p hp.ne_top]
    exact (p.le_depth_iff_forall_prime (ModuleCat.of R R)).mp le_rfl p le_rfl
  tfae_have 1 → 4 := fun h rs hI hht ↦
    @IsCohenMacaulay.isHeightUnmixed_ofList_of_height_eq R _ h rs hI hht
  tfae_have 4 → 3 := fun h4 rs hI hle ↦
    (h4 rs hI (le_antisymm (Ideal.height_ofList_le_length rs hI) hle)).isUnmixed
  tfae_have 3 → 1 := fun h3 ↦ isCohenMacaulay_iff_forall_localization.mpr fun p hp ↦ by
    let S := Localization.AtPrime p
    obtain ⟨h, hh⟩ := ENat.ne_top_iff_exists.mp (Ideal.height_ne_top hp.ne_top)
    obtain ⟨rs, hlen, _, _, hreg⟩ :=
      exists_ofList_height_and_isRegular_atPrime h3 p hh.symm h le_rfl
    rw [Module.isCohenMacaulay_iff_supportDim_le_depth, Module.supportDim_self_eq_ringKrullDim,
      IsLocalization.AtPrime.ringKrullDim_eq_height p S, ← hh, WithBot.coe_le_coe, ← hlen,
      ← List.length_map (f := algebraMap R S)]
    exact (maximalIdeal S).length_le_depth_of_isWeaklyRegular (ModuleCat.of S S) _
      hreg.toIsWeaklyRegular fun _ hx ↦ hreg.mem_maximalIdeal hx
  tfae_finish

end MacaulayConverse

end TauCeti.Ring

end
