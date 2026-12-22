module

public import PaperLib.GroupTheory.GroupCohomology.FiveTerm
public import PaperLib.GroupTheory.GroupHomology.FiveTerm.Transgression

import TauCeti.GroupTheory.Index.Exact
import TauCeti.RepresentationTheory.Homological.GroupHomology.FiniteCyclic
import TauCeti.RepresentationTheory.Homological.GroupHomology.LongExactSequence

/-!
# Five-Term Exact Sequence in Group Homology, Corollaries, and Sharpness Witnesses

Exactness of the five-term homology sequence
`H₂(G, A) ⟶ H₂(G ⧸ N, A_N) ⟶ H₁(N, A)_{G ⧸ N} ⟶ H₁(G, A) ⟶ H₁(G ⧸ N, A_N) ⟶ 0`
at every term, injectivity/surjectivity/isomorphism criteria for transgression and coinflation,
unconditional `Nat.card` and field `Module.finrank` identities, and concrete `C₄` and `C₃ ⋊ C₂`
sharpness witnesses.

## Main declarations

* `groupHomology.fiveTermH1ShortComplex`, `groupHomology.fiveTermH1ShortComplex_exact`,
  `groupHomology.fiveTermConjCoinvariantsShortComplex`,
  `groupHomology.fiveTermConjCoinvariantsShortComplex_exact`,
  `groupHomology.fiveTermH2QuotientShortComplex`,
  `groupHomology.fiveTermH2QuotientShortComplex_exact`.
* `groupHomology.epi_transgression_iff`, `groupHomology.epi_transgression_iff_isIso_coinf_one`,
  `groupHomology.epi_coinf_two_iff_transgression_eq_zero`,
  `groupHomology.epi_coinf_two_iff_mono_coresFromConjCoinvariants`,
  `groupHomology.mono_transgression_iff`, `groupHomology.transgressionIsoOfIsZero`,
  `groupHomology.transgressionKerLinearEquivOfIsZero`.
* `groupHomology.natCard_H2_quotient_mul_natCard_H1`,
  `groupHomology.natCard_H2_quotient_mul_natCard_H1_of_subsingleton`,
  `groupHomology.finrank_H2_quotient_add_finrank_H1`.
* `groupHomology.CyclicFour.isIso_transgression`, `groupHomology.CyclicFour.transgression_ne_zero`,
  `groupHomology.DihedralThree.not_isZero_H1_and_epi_coinf_two`,
  `groupHomology.exists_transgression_ne_zero`,
  `groupHomology.exists_epi_coinf_two_of_not_isZero_H1`.
-/

public noncomputable section
open CategoryTheory Limits Rep Representation
universe u

namespace groupHomology

section FiveTermExact
variable {k G : Type u} [CommRing k] [Group G] (A : Rep.{u} k G) (N : Subgroup G) [N.Normal]

/-- Coinvariant corestriction `H₁(N, A)_{G ⧸ N} ⟶ H₁(G, A)` followed by `coinf A N 1` is zero. -/
@[reassoc] theorem coresFromConjCoinvariants_comp_coinf_one :
    coresFromConjCoinvariants A N 1 ≫ coinf A N 1 = 0 := by
  refine (cancel_epi (conjCoinvariantsMk A N 1)).1 ?_
  rw [conjCoinvariantsMk_comp_coresFromConjCoinvariants_assoc, Limits.comp_zero, coinf_def]
  exact (H1CoresCoinf A N).zero

/-- Right short complex `H₁(N, A)_{G ⧸ N} ⟶ H₁(G, A) ⟶ H₁(G ⧸ N, A_N)` of the five-term
sequence. -/
@[expose, simps] def fiveTermH1ShortComplex : ShortComplex (ModuleCat.{u} k) :=
  ShortComplex.mk (coresFromConjCoinvariants A N 1) (coinf A N 1)
    (coresFromConjCoinvariants_comp_coinf_one A N)

/-- Exactness of the five-term sequence at `H₁(G, A)` (`range = ker`). -/
theorem range_coresFromConjCoinvariants_eq_ker_coinf_one :
    LinearMap.range (coresFromConjCoinvariants A N 1).hom = LinearMap.ker (coinf A N 1).hom := by
  have hex := (H1CoresCoinf_exact A N).moduleCat_range_eq_ker
  have hg : LinearMap.ker (coinf A N 1).hom = LinearMap.ker (H1CoresCoinf A N).g.hom := by
    rw [coinf_def]; rfl
  rw [hg, ← hex]; ext x
  change (∃ q, (coresFromConjCoinvariants A N 1).hom q = x) ↔
    ∃ z, (map N.subtype (𝟙 (Rep.res N.subtype A)) 1).hom z = x
  refine ⟨fun ⟨q, hqx⟩ ↦ ?_, fun ⟨z, hzx⟩ ↦ ⟨(conjCoinvariantsMk A N 1).hom z,
    (coresFromConjCoinvariants_mk A N 1 z).trans hzx⟩⟩
  obtain ⟨z, hzq⟩ : ∃ z, (conjCoinvariantsMk A N 1).hom z = q := by
    rw [conjCoinvariantsMk_def]; exact Coinvariants.mk_surjective (quotientHomologyRep A N 1).ρ q
  exact ⟨z, (coresFromConjCoinvariants_mk A N 1 z).symm.trans ((congrArg _ hzq).trans hqx)⟩

/-- Categorical exactness of `fiveTermH1ShortComplex` at `H₁(G, A)`. -/
theorem fiveTermH1ShortComplex_exact : (fiveTermH1ShortComplex A N).Exact :=
  (ShortComplex.moduleCat_exact_iff_range_eq_ker _).2
    (range_coresFromConjCoinvariants_eq_ker_coinf_one A N)

private theorem coinf_two_comp_transgressionUpperIso :
    coinf A N 2 ≫ (transgressionUpperIso A N).hom =
      (dimensionShiftDownIso A 0).hom ≫ coinf (Rep.dimensionShiftDown A) N 1 ≫
        map (MonoidHom.id (G ⧸ N)) (coinvariantShiftProj A N) 1 := by
  let hSG := shiftSES_shortExact A
  let mk1 : Rep.dimensionShiftDown A ⟶
      Rep.res (QuotientGroup.mk' N) ((Rep.dimensionShiftDown A).quotientToCoinvariants N) :=
    Rep.toCoinvariantsMkQ (Rep.dimensionShiftDown A) N
  let proj : (Rep.dimensionShiftDown A).quotientToCoinvariants N ⟶
      Rep.res (MonoidHom.id (G ⧸ N)) (coinvariantIndBotKer A N) := coinvariantShiftProj A N
  let Φ : shiftSES A ⟶
      (coinvariantIndBotShortComplex A N).map (Rep.resFunctor (QuotientGroup.mk' N)) :=
    ⟨mk1 ≫ (Rep.resFunctor (QuotientGroup.mk' N)).map proj,
     Rep.toCoinvariantsMkQ (Rep.indBot k G A.V) N, Rep.toCoinvariantsMkQ A N,
     Rep.hom_ext <| IntertwiningMap.ext <| LinearMap.ext fun x ↦ by
       change (coinvariantIndBotKerι A N).hom ((coinvariantShiftProj A N).hom
           (Coinvariants.mk ((Rep.dimensionShiftDown A).ρ.comp N.subtype) x)) =
         Coinvariants.mk ((Rep.indBot k G A.V).ρ.comp N.subtype) ((Rep.dimensionShiftDownι A).hom x)
       rw [coinvariantIndBotKerι_hom_apply, coe_coinvariantShiftProj_apply,
         Rep.quotientToCoinvariantsMap_mk],
     Rep.hom_ext <| IntertwiningMap.ext <| LinearMap.ext fun v ↦ by
       change (Rep.quotientToCoinvariantsMap (Rep.indBotCounit A) N).hom
           (Coinvariants.mk ((Rep.indBot k G A.V).ρ.comp N.subtype) v) =
         Coinvariants.mk (A.ρ.comp N.subtype) ((Rep.indBotCounit A).hom v)
       exact Rep.quotientToCoinvariantsMap_mk (Rep.indBotCounit A) N v⟩
  have hnat := (TauCeti.groupHomology.δ_naturality (QuotientGroup.mk' N)
    hSG (coinvariantIndBotShortComplex_shortExact A N) Φ 2 1 rfl).symm
  have hmap : map (QuotientGroup.mk' N) Φ.τ₁ 1 =
      coinf (Rep.dimensionShiftDown A) N 1 ≫
        map (MonoidHom.id (G ⧸ N)) (coinvariantShiftProj A N) 1 := by
    rw [coinf_def]
    exact (map_congr (MonoidHom.id_comp _).symm rfl 1).trans
      (map_comp (QuotientGroup.mk' N) (MonoidHom.id (G ⧸ N)) mk1 proj 1)
  rw [coinf_def, transgressionUpperIso_hom, dimensionShiftDownIso_hom]
  exact hnat.trans (congrArg (δ hSG 2 1 rfl ≫ ·) hmap)

private theorem coinvariantConnectingHom_coinvariants_comp :
    (Rep.coinvariantsFunctor k (G ⧸ N)).map (coinvariantConnectingHom A N) ≫
        ModuleCat.ofHom (Rep.quotientCoinvariantsEquiv (Rep.dimensionShiftDown A) N).toLinearMap =
      coresFromConjCoinvariants A N 1 ≫ δ (shiftSES_shortExact A) 1 0 rfl ≫
        (H0Iso (Rep.dimensionShiftDown A)).hom := by
  let hSG := shiftSES_shortExact A; let hSN := shiftSES_res_shortExact A N.subtype
  have hδ := TauCeti.groupHomology.δ_naturality N.subtype hSN hSG
    (𝟙 ((shiftSES A).map (Rep.resFunctor N.subtype))) 1 0 rfl
  refine (cancel_epi (conjCoinvariantsMk A N 1)).1 ?_
  have hH0 := map_zero_comp_H0Iso_hom N.subtype (𝟙 (Rep.res N.subtype (Rep.dimensionShiftDown A)))
    (ModuleCat.ofHom (Coinvariants.lift ((Rep.dimensionShiftDown A).ρ.comp N.subtype)
      (Coinvariants.mk (Rep.dimensionShiftDown A).ρ) fun x ↦
        LinearMap.ext (Coinvariants.mk_self_apply _ (x : G)))) fun _ ↦ rfl
  ext z
  have hLHS : ((conjCoinvariantsMk A N 1 ≫
      (Rep.coinvariantsFunctor k (G ⧸ N)).map (coinvariantConnectingHom A N) ≫
      ModuleCat.ofHom (Rep.quotientCoinvariantsEquiv (Rep.dimensionShiftDown A) N).toLinearMap).hom)
      z =
    (Coinvariants.lift ((Rep.dimensionShiftDown A).ρ.comp N.subtype)
      (Coinvariants.mk (Rep.dimensionShiftDown A).ρ) fun x ↦
        LinearMap.ext (Coinvariants.mk_self_apply _ (x : G)))
      (((H0Iso (Rep.res N.subtype (Rep.dimensionShiftDown A))).hom).hom ((δ hSN 1 0 rfl).hom z)) :=
    by
      obtain ⟨w, hw⟩ := Coinvariants.mk_surjective ((Rep.dimensionShiftDown A).ρ.comp N.subtype)
        (((H0Iso (Rep.res N.subtype (Rep.dimensionShiftDown A))).hom).hom ((δ hSN 1 0 rfl).hom z))
      have hc : (coinvariantConnectingHom A N).hom z =
          Coinvariants.mk ((Rep.dimensionShiftDown A).ρ.comp N.subtype) w :=
        (LinearMap.congr_fun (coinvariantConnectingHom_def A N) z).trans hw.symm
      rw [conjCoinvariantsMk_def]
      change Rep.quotientCoinvariantsEquiv (Rep.dimensionShiftDown A) N
        (Coinvariants.mk ((Rep.dimensionShiftDown A).quotientToCoinvariants N).ρ
          ((coinvariantConnectingHom A N).hom z)) = _
      rw [hc, ← hw, Rep.quotientCoinvariantsEquiv_mk_mk]; rfl
  have hRHS : ((conjCoinvariantsMk A N 1 ≫ coresFromConjCoinvariants A N 1 ≫
      δ hSG 1 0 rfl ≫ (H0Iso (Rep.dimensionShiftDown A)).hom).hom) z =
    ((H0Iso (Rep.dimensionShiftDown A)).hom).hom
      ((δ hSG 1 0 rfl).hom ((map N.subtype (𝟙 (Rep.res N.subtype A)) 1).hom z)) := by
    change ((H0Iso (Rep.dimensionShiftDown A)).hom).hom ((δ hSG 1 0 rfl).hom
      ((coresFromConjCoinvariants A N 1).hom ((conjCoinvariantsMk A N 1).hom z))) = _
    rw [coresFromConjCoinvariants_mk]
  exact hLHS.trans ((congr(($hH0).hom ((δ hSN 1 0 rfl).hom z))).symm.trans
    ((congrArg ((H0Iso (Rep.dimensionShiftDown A)).hom).hom (congr(($hδ).hom z))).trans hRHS.symm))

/-- Exactness of the five-term sequence at `H₂(G ⧸ N, A_N)` (`range = ker`). -/
theorem range_coinf_two_eq_ker_transgression :
    LinearMap.range (coinf A N 2).hom = LinearMap.ker (transgression A N).hom := by
  let hSh := coinvariantShiftShortComplex_shortExact A N
  have hex := (mapShortComplex₃_exact hSh (i := 1) (j := 0) rfl).moduleCat_range_eq_ker
  have hfac := coinf_two_comp_transgressionUpperIso A N
  let uIso := (transgressionUpperIso A N).toLinearEquiv
  let dIso := (dimensionShiftDownIso A 0).toLinearEquiv
  let e0 := (H0Iso (quotientHomologyRep A N 1)).toLinearEquiv
  ext x
  have hker : x ∈ LinearMap.ker (transgression A N).hom ↔
      uIso x ∈ LinearMap.ker (mapShortComplex₃ hSh (i := 1) (j := 0) rfl).g.hom := by
    rw [LinearMap.mem_ker, transgression_def, transgressionLower_def]
    change e0 ((δ hSh 1 0 rfl).hom (uIso x)) = 0 ↔ (δ hSh 1 0 rfl).hom (uIso x) = 0
    exact LinearEquiv.map_eq_zero_iff e0
  have hmem : x ∈ LinearMap.range (coinf A N 2).hom ↔
      uIso x ∈ LinearMap.range (mapShortComplex₃ hSh (i := 1) (j := 0) rfl).f.hom :=
    ⟨fun ⟨w, hw⟩ ↦ ⟨(coinf (Rep.dimensionShiftDown A) N 1).hom (dIso w),
      (congr(($hfac).hom w)).symm.trans (congrArg uIso hw)⟩, fun ⟨v, hv⟩ ↦ by
      obtain ⟨u, rfl⟩ := coinf_one_surjective (Rep.dimensionShiftDown A) N v
      refine ⟨dIso.symm u, uIso.injective ((congr(($hfac).hom (dIso.symm u))).trans ?_)⟩
      change (map (MonoidHom.id (G ⧸ N)) (coinvariantShiftProj A N) 1).hom
        ((coinf (Rep.dimensionShiftDown A) N 1).hom
          ((dimensionShiftDownIso A 0).hom (dIso.symm u))) = uIso x
      rw [show (dimensionShiftDownIso A 0).hom (dIso.symm u) = u from dIso.apply_symm_apply u]
      exact hv⟩
  exact hmem.trans ((SetLike.ext_iff.1 hex (uIso x)).trans hker.symm)

/-- Degree-`2` coinflation `coinf A N 2` followed by `transgression A N` is zero. -/
@[reassoc (attr := simp)] theorem coinf_two_comp_transgression :
    coinf A N 2 ≫ transgression A N = 0 := by
  ext w; have hw : (coinf A N 2).hom w ∈ LinearMap.range (coinf A N 2).hom := ⟨w, rfl⟩
  rwa [range_coinf_two_eq_ker_transgression] at hw

/-- Left short complex `H₂(G, A) ⟶ H₂(G ⧸ N, A_N) ⟶ H₁(N, A)_{G ⧸ N}` of the five-term
sequence. -/
@[expose, simps] def fiveTermH2QuotientShortComplex : ShortComplex (ModuleCat.{u} k) :=
  ShortComplex.mk (coinf A N 2) (transgression A N) (coinf_two_comp_transgression A N)

/-- Categorical exactness of `fiveTermH2QuotientShortComplex` at `H₂(G ⧸ N, A_N)`. -/
theorem fiveTermH2QuotientShortComplex_exact : (fiveTermH2QuotientShortComplex A N).Exact :=
  (ShortComplex.moduleCat_exact_iff_range_eq_ker _).2 (range_coinf_two_eq_ker_transgression A N)

/-- Exactness of the five-term sequence at `H₁(N, A)_{G ⧸ N}` (`range = ker`). -/
theorem range_transgression_eq_ker_coresFromConjCoinvariants :
    LinearMap.range (transgression A N).hom =
      LinearMap.ker (coresFromConjCoinvariants A N 1).hom := by
  let hSh := coinvariantShiftShortComplex_shortExact A N
  let uIso := (transgressionUpperIso A N).toLinearEquiv
  let eQ := (H0Iso (quotientHomologyRep A N 1)).toLinearEquiv
  let eS := (H0Iso ((Rep.dimensionShiftDown A).quotientToCoinvariants N)).toLinearEquiv
  have hcQ := map_id_comp_H0Iso_hom (coinvariantConnectingHom A N)
  have hcomp := coinvariantConnectingHom_coinvariants_comp A N
  let hSG := shiftSES_shortExact A
  have : Mono (δ hSG 1 0 rfl) := mono_δ_dimensionShiftDown_zero A
  have hinj : Function.Injective (δ hSG 1 0 rfl ≫ (H0Iso (Rep.dimensionShiftDown A)).hom).hom :=
    (ModuleCat.mono_iff_injective (δ hSG 1 0 rfl ≫ (H0Iso (Rep.dimensionShiftDown A)).hom)).1
      inferInstance
  refine (range_eq_ker_of_linearEquiv (f' := (transgression A N).hom)
    (g' := ((coresFromConjCoinvariants A N 1 ≫ δ hSG 1 0 rfl ≫
      (H0Iso (Rep.dimensionShiftDown A)).hom).hom))
    uIso.symm eQ (eS.trans (Rep.quotientCoinvariantsEquiv (Rep.dimensionShiftDown A) N))
    (fun v ↦ by
      rw [transgression_def, transgressionLower_def]
      exact congrArg (fun t ↦ eQ ((δ hSh 1 0 rfl).hom t)) (uIso.apply_symm_apply v))
    (fun u ↦ (congr(($hcomp).hom (eQ u))).symm.trans <|
      congrArg (Rep.quotientCoinvariantsEquiv (Rep.dimensionShiftDown A) N)
        (congr(($hcQ).hom u)).symm)
    (mapShortComplex₁_exact hSh (i := 1) (j := 0) rfl).moduleCat_range_eq_ker).trans ?_
  ext y
  change ((δ hSG 1 0 rfl ≫ (H0Iso (Rep.dimensionShiftDown A)).hom).hom)
      ((coresFromConjCoinvariants A N 1).hom y) = 0 ↔ (coresFromConjCoinvariants A N 1).hom y = 0
  exact ⟨fun hy ↦ hinj (hy.trans (map_zero _).symm), fun hy ↦ by rw [hy, map_zero]⟩

/-- `transgression A N` followed by `coresFromConjCoinvariants A N 1` is zero. -/
@[reassoc (attr := simp)] theorem transgression_comp_coresFromConjCoinvariants :
    transgression A N ≫ coresFromConjCoinvariants A N 1 = 0 := by
  ext x; have hx : (transgression A N).hom x ∈ LinearMap.range (transgression A N).hom := ⟨x, rfl⟩
  rwa [range_transgression_eq_ker_coresFromConjCoinvariants] at hx

/-- Middle short complex `H₂(G ⧸ N, A_N) ⟶ H₁(N, A)_{G ⧸ N} ⟶ H₁(G, A)` of the five-term
sequence. -/
@[expose, simps] def fiveTermConjCoinvariantsShortComplex : ShortComplex (ModuleCat.{u} k) :=
  ShortComplex.mk (transgression A N) (coresFromConjCoinvariants A N 1)
    (transgression_comp_coresFromConjCoinvariants A N)

/-- Categorical exactness of `fiveTermConjCoinvariantsShortComplex` at `H₁(N, A)_{G ⧸ N}`. -/
theorem fiveTermConjCoinvariantsShortComplex_exact :
    (fiveTermConjCoinvariantsShortComplex A N).Exact :=
  (ShortComplex.moduleCat_exact_iff_range_eq_ker _).2
    (range_transgression_eq_ker_coresFromConjCoinvariants A N)
end FiveTermExact

section Corollaries
variable {k G : Type u} [CommRing k] [Group G] (A : Rep.{u} k G) (N : Subgroup G) [N.Normal]

/-- `transgression A N` is an epimorphism iff `coresFromConjCoinvariants A N 1 = 0`. -/
theorem epi_transgression_iff : Epi (transgression A N) ↔ coresFromConjCoinvariants A N 1 = 0 := by
  rw [ModuleCat.epi_iff_surjective, ← LinearMap.range_eq_top,
    range_transgression_eq_ker_coresFromConjCoinvariants, LinearMap.ker_eq_top]
  exact ⟨fun h ↦ ModuleCat.hom_ext h, fun h ↦ congrArg ModuleCat.Hom.hom h⟩

/-- `transgression A N` is an epimorphism iff `coinf A N 1` is an isomorphism. -/
theorem epi_transgression_iff_isIso_coinf_one :
    Epi (transgression A N) ↔ IsIso (coinf A N 1) := by
  rw [epi_transgression_iff]; refine ⟨fun h0 ↦ ?_, fun _ ↦ ?_⟩
  · have hker : LinearMap.ker (coinf A N 1).hom = ⊥ := by
      rw [← range_coresFromConjCoinvariants_eq_ker_coinf_one, h0, ModuleCat.hom_zero,
        LinearMap.range_zero]
    have : Mono (coinf A N 1) := (ModuleCat.mono_iff_injective _).2 (LinearMap.ker_eq_bot.1 hker)
    exact isIso_of_mono_of_epi (coinf A N 1)
  · have hrange : LinearMap.range (coresFromConjCoinvariants A N 1).hom = ⊥ := by
      rw [range_coresFromConjCoinvariants_eq_ker_coinf_one, LinearMap.ker_eq_bot]
      exact (ModuleCat.mono_iff_injective (coinf A N 1)).1 inferInstance
    exact ModuleCat.hom_ext (LinearMap.range_eq_bot.1 hrange)

/-- Degree-`2` coinflation `coinf A N 2` is an epimorphism iff `transgression A N = 0`. -/
theorem epi_coinf_two_iff_transgression_eq_zero :
    Epi (coinf A N 2) ↔ transgression A N = 0 := by
  rw [ModuleCat.epi_iff_surjective, ← LinearMap.range_eq_top,
    range_coinf_two_eq_ker_transgression, LinearMap.ker_eq_top]
  exact ⟨fun h ↦ ModuleCat.hom_ext h, fun h ↦ congrArg ModuleCat.Hom.hom h⟩

/-- `coinf A N 2` is an epimorphism iff `coresFromConjCoinvariants A N 1` is a monomorphism. -/
theorem epi_coinf_two_iff_mono_coresFromConjCoinvariants :
    Epi (coinf A N 2) ↔ Mono (coresFromConjCoinvariants A N 1) := by
  rw [epi_coinf_two_iff_transgression_eq_zero, ModuleCat.mono_iff_injective,
    ← LinearMap.ker_eq_bot, ← range_transgression_eq_ker_coresFromConjCoinvariants,
    LinearMap.range_eq_bot]
  exact ⟨fun h ↦ congrArg ModuleCat.Hom.hom h, fun h ↦ ModuleCat.hom_ext h⟩

/-- `coinf A N 2` is an epimorphism whenever `conjCoinvariants A N 1` is a subsingleton. -/
theorem epi_coinf_two_of_subsingleton_conjCoinvariants [Subsingleton (conjCoinvariants A N 1)] :
    Epi (coinf A N 2) := by
  rw [epi_coinf_two_iff_transgression_eq_zero]; ext; exact Subsingleton.elim _ _

/-- `transgression A N` is a monomorphism iff `coinf A N 2 = 0`. -/
theorem mono_transgression_iff : Mono (transgression A N) ↔ coinf A N 2 = 0 := by
  rw [ModuleCat.mono_iff_injective, ← LinearMap.ker_eq_bot,
    ← range_coinf_two_eq_ker_transgression, LinearMap.range_eq_bot]
  exact ⟨fun h ↦ ModuleCat.hom_ext h, fun h ↦ congrArg ModuleCat.Hom.hom h⟩

/-- When `H₁(G, A) = 0` and `H₂(G, A) = 0`, `transgression A N` is an isomorphism. -/
def transgressionIsoOfIsZero
    (h1 : IsZero (groupHomology A 1)) (h2 : IsZero (groupHomology A 2)) :
    groupHomology (A.quotientToCoinvariants N) 2 ≅ ModuleCat.of k (conjCoinvariants A N 1) := by
  have : Mono (transgression A N) := (mono_transgression_iff A N).2 (h2.eq_of_src _ _)
  have : Epi (transgression A N) := (epi_transgression_iff A N).2 (h1.eq_of_tgt _ _)
  have : IsIso (transgression A N) := isIso_of_mono_of_epi (transgression A N)
  exact asIso (transgression A N)

@[simp, grind =] theorem transgressionIsoOfIsZero_hom
    (h1 : IsZero (groupHomology A 1)) (h2 : IsZero (groupHomology A 2)) :
    (transgressionIsoOfIsZero A N h1 h2).hom = transgression A N := (rfl)

/-- When `H₂(G, A) = 0`, `transgression A N` induces `H₂(G ⧸ N, A_N) ≃ₗ[k] ker (cor₁)`. -/
def transgressionKerLinearEquivOfIsZero (h2 : IsZero (groupHomology A 2)) :
    groupHomology (A.quotientToCoinvariants N) 2 ≃ₗ[k]
      LinearMap.ker (coresFromConjCoinvariants A N 1).hom :=
  LinearEquiv.ofBijective
    (LinearMap.codRestrict (LinearMap.ker (coresFromConjCoinvariants A N 1).hom)
      (transgression A N).hom fun x ↦ by
        rw [← range_transgression_eq_ker_coresFromConjCoinvariants]; exact ⟨x, rfl⟩)
    ⟨fun _ _ hxy ↦
      ((ModuleCat.mono_iff_injective (transgression A N)).1
        ((mono_transgression_iff A N).2 (h2.eq_of_src _ _))) (congrArg Subtype.val hxy),
     fun y ↦ by
      have hy : y.val ∈ LinearMap.range (transgression A N).hom := by
        rw [range_transgression_eq_ker_coresFromConjCoinvariants]; exact y.property
      rcases hy with ⟨x, hx⟩; exact ⟨x, Subtype.ext hx⟩⟩

@[simp, grind =] theorem coe_transgressionKerLinearEquivOfIsZero_apply
    (h2 : IsZero (groupHomology A 2)) (x : groupHomology (A.quotientToCoinvariants N) 2) :
    (transgressionKerLinearEquivOfIsZero A N h2 x : conjCoinvariants A N 1) =
      (transgression A N).hom x := (rfl)

/-- Unconditional multiplicative `Nat.card` identity along the five-term homology sequence. -/
theorem natCard_H2_quotient_mul_natCard_H1 :
    Nat.card (groupHomology (A.quotientToCoinvariants N) 2) * Nat.card (groupHomology A 1) =
      Nat.card (LinearMap.range (coinf A N 2).hom) * Nat.card (conjCoinvariants A N 1) *
        Nat.card (groupHomology (A.quotientToCoinvariants N) 1) := by
  have h := AddMonoidHom.card_mul_card_mul_card_of_exact
    (LinearMap.range (coinf A N 2).hom).subtype.toAddMonoidHom
    (transgression A N).hom.toAddMonoidHom (coresFromConjCoinvariants A N 1).hom.toAddMonoidHom
    (coinf A N 1).hom.toAddMonoidHom (0 : groupHomology (A.quotientToCoinvariants N) 1 →+ Unit)
    Subtype.val_injective
    (by rw [← LinearMap.range_toAddSubgroup, Submodule.range_subtype,
          ← LinearMap.ker_toAddSubgroup, range_coinf_two_eq_ker_transgression])
    (by rw [← LinearMap.range_toAddSubgroup, ← LinearMap.ker_toAddSubgroup,
          range_transgression_eq_ker_coresFromConjCoinvariants])
    (by rw [← LinearMap.range_toAddSubgroup, ← LinearMap.ker_toAddSubgroup,
          range_coresFromConjCoinvariants_eq_ker_coinf_one])
    (by rw [AddMonoidHom.range_eq_top.2 (coinf_one_surjective A N), eq_comm,
          AddMonoidHom.ker_eq_top_iff])
    (fun _ ↦ ⟨0, Subsingleton.elim _ _⟩)
  rwa [show Nat.card Unit = 1 from Nat.card_unique, mul_one, eq_comm] at h

/-- Multiplicative `Nat.card` identity when `Subsingleton (groupHomology A 2)`. -/
theorem natCard_H2_quotient_mul_natCard_H1_of_subsingleton [Subsingleton (groupHomology A 2)] :
    Nat.card (groupHomology (A.quotientToCoinvariants N) 2) * Nat.card (groupHomology A 1) =
      Nat.card (conjCoinvariants A N 1) *
        Nat.card (groupHomology (A.quotientToCoinvariants N) 1) := by
  have : Unique (LinearMap.range (coinf A N 2).hom) :=
    ⟨⟨0⟩, fun ⟨_, w, hw⟩ ↦ Subtype.ext <| hw.symm.trans <| by
      change (coinf A N 2).hom w = 0; rw [Subsingleton.elim w 0, map_zero]⟩
  rw [natCard_H2_quotient_mul_natCard_H1 A N,
    show Nat.card (LinearMap.range (coinf A N 2).hom) = 1 from Nat.card_unique, one_mul]
end Corollaries

section Finrank
variable {K G : Type u} [Field K] [Group G] (A : Rep.{u} K G) (N : Subgroup G) [N.Normal]

/-- Finite-dimensional `Module.finrank` identity along the five-term homology sequence over a
field `K` (`H₁(G ⧸ N, A_N)` is automatically finite-dimensional via surjective `coinf A N 1`). -/
theorem finrank_H2_quotient_add_finrank_H1
    [Module.Finite K (groupHomology (A.quotientToCoinvariants N) 2)]
    [Module.Finite K (conjCoinvariants A N 1)] [Module.Finite K (groupHomology A 1)] :
    Module.finrank K (groupHomology (A.quotientToCoinvariants N) 2) +
        Module.finrank K (groupHomology A 1) =
      Module.finrank K (LinearMap.range (coinf A N 2).hom) +
        Module.finrank K (conjCoinvariants A N 1) +
        Module.finrank K (groupHomology (A.quotientToCoinvariants N) 1) := by
  let φ₁ : groupHomology (A.quotientToCoinvariants N) 2 →ₗ[K] conjCoinvariants A N 1 :=
    (transgression A N).hom
  let φ₂ : conjCoinvariants A N 1 →ₗ[K] groupHomology A 1 := (coresFromConjCoinvariants A N 1).hom
  let φ₃ : groupHomology A 1 →ₗ[K] groupHomology (A.quotientToCoinvariants N) 1 := (coinf A N 1).hom
  have h1 := φ₁.finrank_range_add_finrank_ker; have h2 := φ₂.finrank_range_add_finrank_ker
  have h3 := φ₃.finrank_range_add_finrank_ker
  rw [LinearMap.range_eq_top.2 (coinf_one_surjective A N), finrank_top,
    show LinearMap.ker φ₃ = LinearMap.range φ₂ from
      (range_coresFromConjCoinvariants_eq_ker_coinf_one A N).symm] at h3
  rw [show LinearMap.ker φ₁ = LinearMap.range (coinf A N 2).hom from
      (range_coinf_two_eq_ker_transgression A N).symm] at h1
  rw [show LinearMap.ker φ₂ = LinearMap.range φ₁ from
      (range_transgression_eq_ker_coresFromConjCoinvariants A N).symm] at h2
  change Module.finrank K (groupHomology (A.quotientToCoinvariants N) 2) +
      Module.finrank K (groupHomology A 1) =
    Module.finrank K (LinearMap.range (coinf A N 2).hom) +
      Module.finrank K (conjCoinvariants A N 1) +
      Module.finrank K (groupHomology (A.quotientToCoinvariants N) 1); omega
end Finrank

section Witnesses

namespace CyclicFour

open groupCohomology.CyclicFour (modTwoHom evenSubgroup f2Rep)

/-- Group isomorphism `C₄ ⧸ C₂ ≃* C₂`. -/
def quotMulEquiv : groupCohomology.CyclicFour ⧸ evenSubgroup ≃* Multiplicative (ZMod 2) :=
  QuotientGroup.quotientKerEquivOfSurjective modTwoHom fun y ↦
    ⟨Multiplicative.ofAdd (y.toAdd.val : ZMod 4), by
      rw [groupCohomology.CyclicFour.modTwoHom_apply]; revert y; decide⟩

/-- Group isomorphism `evenSubgroup ≃* C₂`. -/
def evenMulEquiv : evenSubgroup ≃* Multiplicative (ZMod 2) where
  toFun n := Multiplicative.ofAdd (if n.val.toAdd = 0 then 0 else 1)
  invFun z := ⟨Multiplicative.ofAdd (if z.toAdd = 0 then 0 else 2), by
    rw [groupCohomology.CyclicFour.mem_evenSubgroup_iff]; revert z; decide⟩
  left_inv n := by
    rcases n with ⟨gn, hgn⟩
    have hgn' := (groupCohomology.CyclicFour.mem_evenSubgroup_iff gn).1 hgn
    apply Subtype.ext
    change Multiplicative.ofAdd (if (if gn.toAdd = 0 then (0 : ZMod 2) else 1) = 0 then 0 else 2) =
      gn
    clear hgn; revert gn hgn'; decide
  right_inv z := by revert z; decide
  map_mul' x y := by
    rcases x with ⟨gx, hgx⟩; rcases y with ⟨gy, hgy⟩
    have hgx' := (groupCohomology.CyclicFour.mem_evenSubgroup_iff gx).1 hgx
    have hgy' := (groupCohomology.CyclicFour.mem_evenSubgroup_iff gy).1 hgy
    change Multiplicative.ofAdd (if (gx * gy).toAdd = 0 then 0 else 1) =
      Multiplicative.ofAdd (if gx.toAdd = 0 then 0 else 1) *
        Multiplicative.ofAdd (if gy.toAdd = 0 then 0 else 1)
    clear hgx hgy; revert gx gy hgx' hgy'; decide

private lemma c2_gen (x : Multiplicative (ZMod 2)) :
    x ∈ Subgroup.zpowers (Multiplicative.ofAdd 1) := by
  rcases (by revert x; decide : x = 1 ∨ x = Multiplicative.ofAdd 1) with rfl | rfl
  · exact ⟨0, rfl⟩
  · exact ⟨1, zpow_one _⟩

private lemma natCard_c2 : Nat.card (Multiplicative (ZMod 2)) = 2 := by
  rw [Nat.card_eq_fintype_card]; decide

private def c2H2LinearEquiv :
    groupHomology (Rep.trivial (ZMod 2) (Multiplicative (ZMod 2)) (ZMod 2)) 2 ≃ₗ[ZMod 2] ZMod 2 :=
  (Rep.FiniteCyclicGroup.groupHomologyTrivialLinearEquivEven (ZMod 2) (ZMod 2)
    (Multiplicative.ofAdd 1) c2_gen 2 ⟨1, rfl⟩).trans <|
    LinearEquiv.ofTop _ <| eq_top_iff.2 fun x _ ↦ by
      rw [Submodule.mem_torsionBy_iff, natCard_c2]
      exact (by decide : ∀ u : ZMod 2, ((2 : ℕ) : ZMod 2) • u = 0) x

private def c2H1LinearEquiv :
    groupHomology (Rep.trivial (ZMod 2) (Multiplicative (ZMod 2)) (ZMod 2)) 1 ≃ₗ[ZMod 2] ZMod 2 :=
  (Rep.FiniteCyclicGroup.groupHomologyTrivialLinearEquivOdd (ZMod 2) (ZMod 2)
    (Multiplicative.ofAdd 1) c2_gen 1 ⟨0, rfl⟩).trans <|
    Submodule.quotEquivOfEqBot _ <| eq_bot_iff.2 fun _ ⟨x, _, hx⟩ ↦ hx ▸ by
      rw [natCard_c2]; exact (by decide : ∀ u : ZMod 2, ((2 : ℕ) : ZMod 2) • u = 0) x

/-- Explicit `𝔽₂`-linear isomorphism `H₂(C₄ ⧸ C₂, (𝔽₂)_{C₂}) ≃ₗ[𝔽₂] 𝔽₂`. -/
def h2QuotLinearEquiv :
    groupHomology (f2Rep.quotientToCoinvariants evenSubgroup) 2 ≃ₗ[ZMod 2] ZMod 2 :=
  (groupHomology.mapIso quotMulEquiv
    (Submodule.quotEquivOfEqBot _ <| Submodule.span_eq_bot.2 fun _ hx ↦ by
      rcases hx with ⟨⟨_, z⟩, rfl⟩; exact sub_self z)
    (fun q ↦ QuotientGroup.induction_on q fun _ ↦ LinearMap.ext fun v ↦ by
      obtain ⟨_, rfl⟩ := Coinvariants.mk_surjective _ v; rfl) 2).toLinearEquiv.trans c2H2LinearEquiv

/-- Explicit `𝔽₂`-linear isomorphism `H₁(C₂, 𝔽₂)_{C₄ ⧸ C₂} ≃ₗ[𝔽₂] 𝔽₂`. -/
def conjCoinvLinearEquiv : conjCoinvariants f2Rep evenSubgroup 1 ≃ₗ[ZMod 2] ZMod 2 :=
  (Submodule.quotEquivOfEqBot _ <| Submodule.span_eq_bot.2 fun _ hx ↦ by
    rcases hx with ⟨⟨q, z⟩, rfl⟩; obtain ⟨g, rfl⟩ := QuotientGroup.mk_surjective q
    have hcid : normalConjHom evenSubgroup g = MonoidHom.id evenSubgroup := by ext; simp
    have hlin : (normalConjResHom f2Rep evenSubgroup g).hom.toLinearMap =
        (Rep.Hom.hom (𝟙 (Rep.res evenSubgroup.subtype f2Rep))).toLinearMap := by
      rw [normalConjResHom_hom_toLinearMap]; exact LinearMap.ext fun _ ↦ by simp
    have hg : conjActMap f2Rep evenSubgroup g 1 = 𝟙 _ := by
      rw [conjActMap_def, ← groupHomology.map_id (G := evenSubgroup)
        (A := Rep.res evenSubgroup.subtype f2Rep) 1]
      exact groupHomology.map_congr hcid hlin 1
    dsimp only; rw [quotientHomologyRep_ρ_mk, hg, ModuleCat.hom_id, LinearMap.id_apply,
      sub_self]).trans <|
    (groupHomology.mapIso evenMulEquiv (LinearEquiv.refl (ZMod 2) (ZMod 2))
      (fun _ ↦ rfl) 1).toLinearEquiv.trans c2H1LinearEquiv

/-- `H₂(C₄ ⧸ C₂, (𝔽₂)_{C₂})` is `1`-dimensional over `𝔽₂`. -/
theorem finrank_H2_quotient :
    Module.finrank (ZMod 2) (groupHomology (f2Rep.quotientToCoinvariants evenSubgroup) 2) = 1 :=
  h2QuotLinearEquiv.finrank_eq.trans (Module.finrank_self (ZMod 2))

/-- `H₁(C₂, 𝔽₂)_{C₄ ⧸ C₂}` is `1`-dimensional over `𝔽₂`. -/
theorem finrank_conjCoinvariants :
    Module.finrank (ZMod 2) (conjCoinvariants f2Rep evenSubgroup 1) = 1 :=
  conjCoinvLinearEquiv.finrank_eq.trans (Module.finrank_self (ZMod 2))

/-- On `(C₄, C₂, 𝔽₂)`, coinvariant corestriction `H₁(C₂, 𝔽₂)_{C₄ ⧸ C₂} ⟶ H₁(C₄, 𝔽₂)` vanishes. -/
theorem coresFromConjCoinvariants_eq_zero :
    coresFromConjCoinvariants f2Rep evenSubgroup 1 = 0 := by
  refine (coresFromConjCoinvariants_unique f2Rep evenSubgroup 1 ?_).symm
  rw [Limits.comp_zero]; symm; refine ModuleCat.hom_ext <| LinearMap.ext fun z ↦ ?_
  change (map evenSubgroup.subtype (𝟙 (Rep.res evenSubgroup.subtype f2Rep)) 1).hom z = 0
  obtain ⟨t, rfl⟩ := (H1AddEquivOfIsTrivial (Rep.res evenSubgroup.subtype f2Rep)).symm.surjective z
  induction t using TensorProduct.inductionOn with
  | tmul u a =>
    obtain ⟨n, rfl⟩ : ∃ n : evenSubgroup, Additive.ofMul (Group.Abelianization.of n) = u :=
      QuotientGroup.mk'_surjective _ u.toMul
    rw [H1AddEquivOfIsTrivial_symm_tmul, ← mkH1OfIsTrivial_apply]
    change map evenSubgroup.subtype (𝟙 _) 1 (mkH1OfIsTrivial _ _ a) = 0
    rw [TauCeti.groupHomology.map_mkH1OfIsTrivial]
    obtain ⟨g, hg⟩ :
        ∃ g : groupCohomology.CyclicFour, (n : groupCohomology.CyclicFour) = g * g := by
      rcases n with ⟨gn, hgn⟩
      have hgn' := (groupCohomology.CyclicFour.mem_evenSubgroup_iff gn).1 hgn
      exact ⟨Multiplicative.ofAdd (if gn.toAdd = 0 then 0 else 1), by
        change gn = _; clear hgn; revert gn hgn'; decide⟩
    have hab : (Group.Abelianization.map evenSubgroup.subtype).toAdditive
        (Additive.ofMul (Group.Abelianization.of n)) =
        (2 : ℤ) • Additive.ofMul (Group.Abelianization.of g) := by
      change Additive.ofMul (Group.Abelianization.of (n : groupCohomology.CyclicFour)) = _
      rw [hg, map_mul, ofMul_mul, two_zsmul]
    change mkH1OfIsTrivial f2Rep ((Group.Abelianization.map evenSubgroup.subtype).toAdditive _)
      (a : ZMod 2) = 0
    rw [hab, map_zsmul, LinearMap.smul_apply, ← map_zsmul,
      (by decide : ∀ v : ZMod 2, (2 : ℤ) • v = 0) a, map_zero]
  | add x y hx hy => rw [map_add, map_add, hx, hy, add_zero]

/-- On `(C₄, C₂, 𝔽₂)`, `transgression f2Rep evenSubgroup` is an epimorphism. -/
theorem epi_transgression : Epi (transgression f2Rep evenSubgroup) :=
  (epi_transgression_iff f2Rep evenSubgroup).2 coresFromConjCoinvariants_eq_zero

/-- On `(C₄, C₂, 𝔽₂)`, `transgression f2Rep evenSubgroup` is an isomorphism of `1`-dimensional
`𝔽₂`-vector spaces. -/
theorem isIso_transgression : IsIso (transgression f2Rep evenSubgroup) := by
  have hsurj : Function.Surjective (transgression f2Rep evenSubgroup).hom :=
    (ModuleCat.epi_iff_surjective _).1 epi_transgression
  let L : ZMod 2 →ₗ[ZMod 2] ZMod 2 := conjCoinvLinearEquiv.toLinearMap ∘ₗ
    (transgression f2Rep evenSubgroup).hom ∘ₗ h2QuotLinearEquiv.symm.toLinearMap
  have hLbij : Function.Bijective L := Finite.surjective_iff_bijective.1 <|
    conjCoinvLinearEquiv.surjective.comp (hsurj.comp h2QuotLinearEquiv.symm.surjective)
  have : Mono (transgression f2Rep evenSubgroup) :=
    (ModuleCat.mono_iff_injective _).2 fun x y hxy ↦ h2QuotLinearEquiv.injective <| hLbij.1 <| by
      change conjCoinvLinearEquiv ((transgression f2Rep evenSubgroup).hom
          (h2QuotLinearEquiv.symm (h2QuotLinearEquiv x))) =
        conjCoinvLinearEquiv ((transgression f2Rep evenSubgroup).hom
          (h2QuotLinearEquiv.symm (h2QuotLinearEquiv y)))
      rw [h2QuotLinearEquiv.symm_apply_apply, h2QuotLinearEquiv.symm_apply_apply, hxy]
  have : Epi (transgression f2Rep evenSubgroup) := epi_transgression
  exact isIso_of_mono_of_epi (transgression f2Rep evenSubgroup)

/-- For `(C₄, C₂, 𝔽₂)` with trivial `𝔽₂` coefficients, `transgression f2Rep evenSubgroup ≠ 0`. -/
theorem transgression_ne_zero : transgression f2Rep evenSubgroup ≠ 0 := fun h0 ↦ by
  obtain ⟨x, hx⟩ := (ModuleCat.epi_iff_surjective _).1 epi_transgression
    (conjCoinvLinearEquiv.symm 1)
  have h0x : (transgression f2Rep evenSubgroup).hom x = 0 := by
    rw [h0, ModuleCat.hom_zero, LinearMap.zero_apply]
  have h1 := congrArg conjCoinvLinearEquiv (hx.symm.trans h0x); simp at h1
end CyclicFour

/-- On `groupCohomology.DihedralThree = C₃ ⋊ C₂` with normal subgroup `C₃` and trivial `ZMod 3`
coefficients, `H₁(C₃, ZMod 3)` is non-zero while `H₁(C₃, ZMod 3)_{C₂}` is a subsingleton, so
degree-`2` coinflation `coinf trivialRep normalSubgroup 2` is an epimorphism. -/
theorem DihedralThree.not_isZero_H1_and_epi_coinf_two :
    ¬ IsZero (groupHomology
        (Rep.res groupCohomology.DihedralThree.normalSubgroup.subtype
          groupCohomology.DihedralThree.trivialRep) 1) ∧
      Subsingleton (conjCoinvariants groupCohomology.DihedralThree.trivialRep
        groupCohomology.DihedralThree.normalSubgroup 1) ∧
      Epi (coinf groupCohomology.DihedralThree.trivialRep
        groupCohomology.DihedralThree.normalSubgroup 2) :=
  ⟨fun hiz ↦ DihedralThree.h1Gen_ne_zero
      (congr($(hiz.eq_of_src (𝟙 _) 0).hom DihedralThree.h1Gen)), inferInstance,
    epi_coinf_two_of_subsingleton_conjCoinvariants
      groupCohomology.DihedralThree.trivialRep groupCohomology.DihedralThree.normalSubgroup⟩

/-- Non-vacuity witness for homological `transgression` on `(C₄, C₂, 𝔽₂)`. -/
theorem exists_transgression_ne_zero :
    ∃ (k G : Type) (_ : CommRing k) (_ : Nontrivial k) (_ : Group G) (_ : Nontrivial G)
      (N : Subgroup G) (_ : N.Normal) (A : Rep k G), transgression A N ≠ 0 :=
  ⟨ZMod 2, groupCohomology.CyclicFour, inferInstance, inferInstance, inferInstance, inferInstance,
    groupCohomology.CyclicFour.evenSubgroup, inferInstance, groupCohomology.CyclicFour.f2Rep,
    CyclicFour.transgression_ne_zero⟩

/-- Sharpness witness: `coinf A N 2` can be epi via `H₁(N, A)_{G ⧸ N} = 0` when `H₁(N, A) ≠ 0`. -/
theorem exists_epi_coinf_two_of_not_isZero_H1 :
    ∃ (G : Type) (_ : Group G) (_ : Nontrivial G) (N : Subgroup G) (_ : N.Normal) (A : Rep ℤ G),
      ¬ IsZero (groupHomology (Rep.res N.subtype A) 1) ∧
        Subsingleton (conjCoinvariants A N 1) ∧ Epi (coinf A N 2) :=
  ⟨groupCohomology.DihedralThree, inferInstance, inferInstance,
    groupCohomology.DihedralThree.normalSubgroup, inferInstance,
    groupCohomology.DihedralThree.trivialRep, DihedralThree.not_isZero_H1_and_epi_coinf_two.1,
    inferInstance, DihedralThree.not_isZero_H1_and_epi_coinf_two.2.2⟩
end Witnesses
end groupHomology
end
