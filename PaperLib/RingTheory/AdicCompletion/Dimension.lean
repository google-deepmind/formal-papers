module

public import TauCeti.RingTheory.AdicCompletion.Noetherian
public import TauCeti.RingTheory.CohenMacaulay.Ring
public import TauCeti.RingTheory.RegularLocalRing.GRing
public import TauCeti.RingTheory.SerreCondition.Normal

import Mathlib.Algebra.Field.ZMod
import Mathlib.RingTheory.DedekindDomain.PID
import Mathlib.RingTheory.Int.Basic
import Mathlib.RingTheory.KrullDimension.PID
import TauCeti.RingTheory.AdicCompletion.Flat.Basic
import TauCeti.RingTheory.AdicCompletion.Nilpotent
import TauCeti.RingTheory.CohenMacaulay.Flat
import TauCeti.RingTheory.Depth.Flat
import TauCeti.RingTheory.Flat.Annihilator
import TauCeti.RingTheory.KrullDimension.Module
import TauCeti.RingTheory.LocalRing.ResidueField.Fiber.Basic
import TauCeti.RingTheory.LocalRing.ResidueField.Fiber.Length
import TauCeti.RingTheory.RegularLocalRing.CohenMacaulay
import TauCeti.RingTheory.RegularLocalRing.Maximal

/-!
# Krull Dimension, Depth, Cohen–Macaulayness, and Serre's Conditions under Adic Completion

Building on Mathlib's `AdicCompletion` and Layer 2 `TauCeti` local completion foundations
(`TauCeti.AdicCompletion.ringKrullDim_eq` and `TauCeti.AdicCompletion.isRegularLocalRing_iff`),
this module develops the global and local dimension-theoretic and homological invariants of
`I`-adic completions over Noetherian commutative rings:

1. **Maximal ideals, stalk unramifiedness, and global Krull dimension**: maximal ideals of
   `AdicCompletion I R` contract to maximal ideals `m ≥ I` of `R` with `M = m R̂` and unramified
   stalks `R_m → R̂_M`, giving `ht(M) = ht(M ∩ R)`, `ht(Q ∩ R) ≤ ht(Q)`, `dim(R̂) ≤ dim(R)`, and
   `dim(R̂) = dim(R)` when `I ≤ (⊥ : Ideal R).jacobson`.
2. **Annihilator, support dimension, depth, and Cohen–Macaulay modules**: over Noetherian `R`,
   completing finite modules commutes with annihilators and preserves support dimension, local
   depth, and Cohen–Macaulayness over local completions.
3. **Global Cohen–Macaulayness, Serre's conditions, regularity, and `G`-rings**: unconditional
   ascent and Jacobson equivalence for `TauCeti.Ring.IsCohenMacaulay` and `IsRegularRing`, Jacobson
   descent for `(S_n)`, `(R_n)`, `IsReduced`, and normality, and full `↔` equivalences over local
   `G`-rings (`TauCeti.Excellence.IsGRing`).
4. **Sharpness witnesses**: `[Nontrivial]` witnesses on `ℤ` at `(5)`, `ZMod 4` at `(2)`,
   `ZMod 2 × ℤ` along `((0, 1))`, and `ZMod 4 × ZMod 2` along `((1, 0))`.

## Main declarations

- `AdicCompletion.map_le_of_isMaximal_of_fg`, `AdicCompletion.map_le_of_isMaximal`,
  `AdicCompletion.le_under_of_isMaximal_of_fg`, `AdicCompletion.le_under_of_isMaximal`,
  `AdicCompletion.isMaximal_under_of_isMaximal_of_fg`, `AdicCompletion.isMaximal_under_of_isMaximal`
- `AdicCompletion.eq_map_under_of_isMaximal_of_fg`, `AdicCompletion.eq_map_under_of_isMaximal`,
  `AdicCompletion.map_maximalIdeal_localization_atMaximal_of_fg`,
  `AdicCompletion.map_maximalIdeal_localization_atMaximal`
- `AdicCompletion.height_eq_height_under_of_isMaximal`, `AdicCompletion.height_under_le`,
  `AdicCompletion.ringKrullDim_le`, `AdicCompletion.ringKrullDim_eq_of_le_jacobson`
- `AdicCompletion.annihilator_eq_map`, `AdicCompletion.subsingleton_of_le_jacobson_iff`,
  `AdicCompletion.nontrivial_of_le_jacobson_iff`, `AdicCompletion.subsingleton_maximalIdeal_iff`,
  `AdicCompletion.nontrivial_maximalIdeal_iff`, `AdicCompletion.supportDim_maximalIdeal_eq`,
  `AdicCompletion.depth_maximalIdeal_eq`, `AdicCompletion.depth_self_maximalIdeal_eq`,
  `AdicCompletion.isCohenMacaulay_maximalIdeal_iff`,
  `AdicCompletion.isCohenMacaulay_self_maximalIdeal_iff`
- `AdicCompletion.isCohenMacaulay_of_isCohenMacaulay`,
  `AdicCompletion.isCohenMacaulay_iff_of_le_jacobson`,
  `AdicCompletion.isCohenMacaulay_ring_maximalIdeal_iff`,
  `AdicCompletion.isRegularRing_of_isRegularRing`, `AdicCompletion.isRegularRing_iff_of_le_jacobson`
- `AdicCompletion.isRegularRing_maximalIdeal_iff`, `AdicCompletion.satisfiesSerreS_of_le_jacobson`,
  `AdicCompletion.satisfiesSerreR_of_le_jacobson`, `AdicCompletion.isReduced_of_le_jacobson`,
  `AdicCompletion.forall_isDomain_and_isIntegrallyClosed_of_le_jacobson`,
  `AdicCompletion.regularAlgebraMap_maximalIdeal`, `AdicCompletion.satisfiesSerreR_maximalIdeal_iff`
- `AdicCompletion.satisfiesSerreS_maximalIdeal_iff`, `AdicCompletion.isReduced_maximalIdeal_iff`,
  `AdicCompletion.forall_isDomain_and_isIntegrallyClosed_maximalIdeal_iff`
- `AdicCompletion.prodSpanZeroOneRingEquiv`, `AdicCompletion.prodSpanZeroOneRingEquiv_def`,
  `AdicCompletion.prodSpanOneZeroRingEquiv`, `AdicCompletion.prodSpanOneZeroRingEquiv_def`,
  `AdicCompletion.nontrivial_and_isRegularRing_span_five_int`,
  `AdicCompletion.nontrivial_and_isCohenMacaulay_and_not_isReduced_zmod_four`,
  `AdicCompletion.ringKrullDim_span_zero_one_zmod_two_prod_int`,
  `AdicCompletion.exists_nontrivial_ringKrullDim_lt`,
  `AdicCompletion.isRegularRing_span_one_zero_zmod_four_prod_zmod_two`,
  `AdicCompletion.exists_nontrivial_isRegularRing_and_not_isReduced`
-/

public section

universe u

open IsLocalRing TensorProduct Algebra.TensorProduct

namespace AdicCompletion

/-! ### Maximal ideals, stalk unramifiedness, and global Krull dimension -/

section MaximalIdealsFG

variable {R : Type*} [CommRing R] {I : Ideal R}

/-- For `I.FG`, every maximal ideal of `AdicCompletion I R` contains `I.map (algebraMap R _)`. -/
theorem map_le_of_isMaximal_of_fg (hI : I.FG) (M : Ideal (AdicCompletion I R)) [M.IsMaximal] :
    I.map (algebraMap R (AdicCompletion I R)) ≤ M :=
  have := isAdicComplete_self I hI
  (IsAdicComplete.le_jacobson _).trans (Ring.jacobson_le_of_isMaximal M)

/-- For `I.FG`, every maximal ideal `M` of `AdicCompletion I R` satisfies `I ≤ M.under R`. -/
theorem le_under_of_isMaximal_of_fg (hI : I.FG) (M : Ideal (AdicCompletion I R)) [M.IsMaximal] :
    I ≤ M.under R :=
  Ideal.map_le_iff_le_comap.mp (map_le_of_isMaximal_of_fg hI M)

/-- For `I.FG`, the contraction `M.under R` of any maximal ideal `M` is maximal in `R`. -/
theorem isMaximal_under_of_isMaximal_of_fg (hI : I.FG)
    (M : Ideal (AdicCompletion I R)) [M.IsMaximal] : (M.under R).IsMaximal := by
  have hle : RingHom.ker (evalOneₐ I).toRingHom ≤ M :=
    (ker_evalOneₐ_eq_map I hI).trans_le (map_le_of_isMaximal_of_fg hI M)
  have : (M.map (evalOneₐ I).toRingHom).IsMaximal :=
    Ideal.IsMaximal.map_of_surjective_of_ker_le (evalOneₐ_surjective I) hle
  have hcomap : (M.map (evalOneₐ I).toRingHom).comap (Ideal.Quotient.mk I) = M.under R := by
    rw [← evalOneₐ_comp_algebraMap_eq_mk, ← Ideal.comap_comap,
      Ideal.comap_map_of_surjective' (evalOneₐ I).toRingHom (evalOneₐ_surjective I),
      sup_eq_left.mpr hle, Ideal.under_def]
  rw [← hcomap]
  exact Ideal.comap_isMaximal_of_surjective _ Ideal.Quotient.mk_surjective

/-- For `I.FG`, every maximal ideal `M` of `AdicCompletion I R` is extended from `M.under R`. -/
theorem eq_map_under_of_isMaximal_of_fg (hI : I.FG)
    (M : Ideal (AdicCompletion I R)) [M.IsMaximal] :
    M = (M.under R).map (algebraMap R (AdicCompletion I R)) :=
  have := isMaximal_under_of_isMaximal_of_fg hI M
  ((isMaximal_map_of_le I (M.under R) (le_under_of_isMaximal_of_fg hI M) hI).eq_of_le
    (Ideal.IsPrime.ne_top' (I := M)) Ideal.map_comap_le).symm

/-- If `I : Ideal R` is finitely generated, for every maximal ideal `M` of `AdicCompletion I R`
the stalk map `Localization.AtPrime (M.under R) →+* Localization.AtPrime M` maps the maximal ideal
of `Localization.AtPrime (M.under R)` onto that of `Localization.AtPrime M`. -/
theorem map_maximalIdeal_localization_atMaximal_of_fg (hI : I.FG)
    (M : Ideal (AdicCompletion I R)) [M.IsMaximal] :
    (maximalIdeal (Localization.AtPrime (M.under R))).map
        (Localization.localRingHom (M.under R) M (algebraMap R (AdicCompletion I R)) rfl) =
      maximalIdeal (Localization.AtPrime M) := by
  let f := Localization.localRingHom (M.under R) M (algebraMap R (AdicCompletion I R)) rfl
  have hcomp : f.comp (algebraMap R (Localization.AtPrime (M.under R))) =
      (algebraMap (AdicCompletion I R) (Localization.AtPrime M)).comp
        (algebraMap R (AdicCompletion I R)) :=
    RingHom.ext (Localization.localRingHom_to_map (M.under R) M _ rfl)
  rw [← Localization.AtPrime.map_eq_maximalIdeal, Ideal.map_map, hcomp, ← Ideal.map_map,
    ← eq_map_under_of_isMaximal_of_fg hI M, Localization.AtPrime.map_eq_maximalIdeal]

end MaximalIdealsFG

section GlobalKrullDimension

variable {R : Type*} [CommRing R] [IsNoetherianRing R] {I : Ideal R}

/-- Over a Noetherian ring `R`, every maximal ideal of `AdicCompletion I R` contains `I R̂`. -/
theorem map_le_of_isMaximal (M : Ideal (AdicCompletion I R)) [M.IsMaximal] :
    I.map (algebraMap R (AdicCompletion I R)) ≤ M :=
  map_le_of_isMaximal_of_fg I.fg_of_isNoetherianRing M

/-- Over a Noetherian ring `R`, every maximal ideal `M` satisfies `I ≤ M.under R`. -/
theorem le_under_of_isMaximal (M : Ideal (AdicCompletion I R)) [M.IsMaximal] : I ≤ M.under R :=
  le_under_of_isMaximal_of_fg I.fg_of_isNoetherianRing M

/-- Over a Noetherian ring `R`, `M.under R` is maximal in `R` for every maximal ideal `M`. -/
instance isMaximal_under_of_isMaximal (M : Ideal (AdicCompletion I R)) [M.IsMaximal] :
    (M.under R).IsMaximal :=
  isMaximal_under_of_isMaximal_of_fg I.fg_of_isNoetherianRing M

/-- Over a Noetherian ring `R`, every maximal ideal `M` is extended from `M.under R`. -/
theorem eq_map_under_of_isMaximal (M : Ideal (AdicCompletion I R)) [M.IsMaximal] :
    M = (M.under R).map (algebraMap R (AdicCompletion I R)) :=
  eq_map_under_of_isMaximal_of_fg I.fg_of_isNoetherianRing M

/-- Over a Noetherian ring `R`, for every maximal ideal `M` of `AdicCompletion I R`, the maximal
ideal of `Localization.AtPrime (M.under R)` generates that of `Localization.AtPrime M`. -/
theorem map_maximalIdeal_localization_atMaximal (M : Ideal (AdicCompletion I R)) [M.IsMaximal] :
    (maximalIdeal (Localization.AtPrime (M.under R))).map
        (Localization.localRingHom (M.under R) M (algebraMap R (AdicCompletion I R)) rfl) =
      maximalIdeal (Localization.AtPrime M) :=
  map_maximalIdeal_localization_atMaximal_of_fg I.fg_of_isNoetherianRing M

/-- Over a Noetherian ring `R`, every maximal ideal `M` has the same height as `M.under R`. -/
theorem height_eq_height_under_of_isMaximal (M : Ideal (AdicCompletion I R)) [M.IsMaximal] :
    M.height = (M.under R).height := by
  let := Localization.AtPrime.algebraOfLiesOver (M.under R) M
  have hdim : ringKrullDim (Localization.AtPrime M) =
      ringKrullDim (Localization.AtPrime (M.under R)) := by
    refine TauCeti.ringKrullDim_eq_of_hasGoingDown_of_map_maximalIdeal_eq ?_
    rw [RingHom.algebraMap_toAlgebra]
    exact map_maximalIdeal_localization_atMaximal M
  rw [IsLocalization.AtPrime.ringKrullDim_eq_height M,
    IsLocalization.AtPrime.ringKrullDim_eq_height (M.under R)] at hdim
  exact WithBot.coe_inj.mp hdim

/-- Over a Noetherian ring `R`, every prime `Q` satisfies `(Q.under R).height ≤ Q.height`. -/
theorem height_under_le (Q : Ideal (AdicCompletion I R)) [Q.IsPrime] :
    (Q.under R).height ≤ Q.height := by
  rw [Ideal.height_eq_height_add_of_liesOver_of_hasGoingDown (Q.under R) Q]
  exact le_self_add

/-- Over any Noetherian ring `R`, `ringKrullDim (AdicCompletion I R) ≤ ringKrullDim R`. -/
theorem ringKrullDim_le (I : Ideal R) :
    ringKrullDim (AdicCompletion I R) ≤ ringKrullDim R := by
  refine (ringKrullDim_le_iff_isMaximal_height_le _).mpr fun M _ ↦ ?_
  rw [height_eq_height_under_of_isMaximal M]
  exact Ideal.height_le_ringKrullDim_of_isPrime

/-- Over Noetherian `R`, `I ≤ (⊥ : Ideal R).jacobson` gives `dim(AdicCompletion I R) = dim(R)`. -/
theorem ringKrullDim_eq_of_le_jacobson (hI : I ≤ (⊥ : Ideal R).jacobson) :
    ringKrullDim (AdicCompletion I R) = ringKrullDim R := by
  refine le_antisymm (ringKrullDim_le I) ((ringKrullDim_le_iff_height_le _).mpr fun p _ ↦ ?_)
  have : Module.FaithfullyFlat R (AdicCompletion I R) :=
    faithfullyFlat_of_le_jacobson (hI.trans_eq Ideal.jacobson_bot)
  obtain ⟨Q, _, hlo⟩ :=
    Ideal.exists_isPrime_liesOver_of_faithfullyFlat (B := AdicCompletion I R) p
  rw [hlo.over]
  exact (WithBot.coe_le_coe.mpr (height_under_le Q)).trans Ideal.height_le_ringKrullDim_of_isPrime

end GlobalKrullDimension

/-! ### Annihilator, support dimension, depth, and Cohen–Macaulay modules -/

section JacobsonModule

variable {R : Type u} [CommRing R] [IsNoetherianRing R] {I : Ideal R}
  (M : Type u) [AddCommGroup M] [Module R M] [Module.Finite R M]

/-- Over a Noetherian ring `R`, the `AdicCompletion I R`-annihilator of `AdicCompletion I M` for a
finitely generated `R`-module `M` equals `(Module.annihilator R M).map (algebraMap R _)`. -/
@[simp]
theorem annihilator_eq_map (I : Ideal R) :
    Module.annihilator (AdicCompletion I R) (AdicCompletion I M) =
      (Module.annihilator R M).map (algebraMap R (AdicCompletion I R)) := by
  rw [← (ofTensorProductEquivOfFiniteNoetherian I M).annihilator_eq,
    TauCeti.annihilator_flat_baseChange]

/-- Over a Noetherian ring `R`, if `I ≤ (⊥ : Ideal R).jacobson`, then `AdicCompletion I M` for a
finitely generated `R`-module `M` is a subsingleton if and only if `M` is. -/
theorem subsingleton_of_le_jacobson_iff (hI : I ≤ (⊥ : Ideal R).jacobson) :
    Subsingleton (AdicCompletion I M) ↔ Subsingleton M := by
  have : Module.FaithfullyFlat R (AdicCompletion I R) :=
    faithfullyFlat_of_le_jacobson (hI.trans_eq Ideal.jacobson_bot)
  rw [← (ofTensorProductEquivOfFiniteNoetherian I M).toEquiv.subsingleton_congr,
    Module.FaithfullyFlat.subsingleton_tensorProduct_iff_right R (AdicCompletion I R)]

/-- Over a Noetherian ring `R`, if `I ≤ (⊥ : Ideal R).jacobson`, then `AdicCompletion I M` for a
finitely generated `R`-module `M` is nontrivial if and only if `M` is. -/
theorem nontrivial_of_le_jacobson_iff (hI : I ≤ (⊥ : Ideal R).jacobson) :
    Nontrivial (AdicCompletion I M) ↔ Nontrivial M := by
  rw [← not_subsingleton_iff_nontrivial, ← not_subsingleton_iff_nontrivial,
    subsingleton_of_le_jacobson_iff M hI]

end JacobsonModule

section LocalModule

variable {R : Type u} [CommRing R] [IsLocalRing R] [IsNoetherianRing R]
  (M : Type u) [AddCommGroup M] [Module R M] [Module.Finite R M]

/-- Over Noetherian local `R`, `AdicCompletion (maximalIdeal R) M` of finite `M` is trivial iff `M`
is. -/
@[simp]
theorem subsingleton_maximalIdeal_iff :
    Subsingleton (AdicCompletion (maximalIdeal R) M) ↔ Subsingleton M :=
  subsingleton_of_le_jacobson_iff M (maximalIdeal_le_jacobson ⊥)

/-- Over Noetherian local `R`, `AdicCompletion (maximalIdeal R) M` of finite `M` is nontrivial iff
`M` is. -/
@[simp]
theorem nontrivial_maximalIdeal_iff :
    Nontrivial (AdicCompletion (maximalIdeal R) M) ↔ Nontrivial M :=
  nontrivial_of_le_jacobson_iff M (maximalIdeal_le_jacobson ⊥)

/-- Over a Noetherian local ring `R`, `(maximalIdeal R)`-adic completion preserves the support
dimension of every finitely generated `R`-module `M`. -/
@[simp]
theorem supportDim_maximalIdeal_eq :
    Module.supportDim (AdicCompletion (maximalIdeal R) R) (AdicCompletion (maximalIdeal R) M) =
      Module.supportDim R M := by
  have : Module.Finite (AdicCompletion (maximalIdeal R) R) (AdicCompletion (maximalIdeal R) M) :=
    Module.Finite.equiv (ofTensorProductEquivOfFiniteNoetherian (maximalIdeal R) M)
  rcases subsingleton_or_nontrivial M with hM | hM
  · have : Subsingleton (AdicCompletion (maximalIdeal R) M) :=
      (subsingleton_maximalIdeal_iff M).mpr hM
    rw [Module.supportDim_eq_bot_of_subsingleton, Module.supportDim_eq_bot_of_subsingleton]
  · set Rhat := AdicCompletion (maximalIdeal R) R
    set J := Module.annihilator R M
    have hJtop : J ≠ ⊤ := by
      rwa [Ne, Module.annihilator_eq_top_iff, not_subsingleton_iff_nontrivial]
    have hJRhat : J.map (algebraMap R Rhat) ≠ ⊤ := by
      have : Nontrivial (AdicCompletion (maximalIdeal R) M) :=
        (nontrivial_maximalIdeal_iff M).mpr hM
      rw [← annihilator_eq_map M (maximalIdeal R), Ne, Module.annihilator_eq_top_iff]
      exact not_subsingleton _
    have : Nontrivial (R ⧸ J) := Ideal.Quotient.nontrivial_iff.mpr hJtop
    have : Nontrivial (Rhat ⧸ J.map (algebraMap R Rhat)) :=
      Ideal.Quotient.nontrivial_iff.mpr hJRhat
    have : IsLocalRing (R ⧸ J) := .of_surjective' _ Ideal.Quotient.mk_surjective
    have : IsLocalRing (Rhat ⧸ J.map (algebraMap R Rhat)) :=
      .of_surjective' _ Ideal.Quotient.mk_surjective
    have : Module.Flat (R ⧸ J) (Rhat ⧸ J.map (algebraMap R Rhat)) :=
      Module.Flat.of_linearEquiv
        (Algebra.TensorProduct.quotIdealMapEquivQuotTensor Rhat J).toLinearEquiv
    have hcomp : (algebraMap (R ⧸ J) (Rhat ⧸ J.map (algebraMap R Rhat))).comp
        (Ideal.Quotient.mk J) = (Ideal.Quotient.mk _).comp (algebraMap R Rhat) :=
      RingHom.ext Ideal.Quotient.algebraMap_quotient_map_quotient
    have hmax : (maximalIdeal (R ⧸ J)).map
        (algebraMap (R ⧸ J) (Rhat ⧸ J.map (algebraMap R Rhat))) =
        maximalIdeal (Rhat ⧸ J.map (algebraMap R Rhat)) := by
      rw [← map_maximalIdeal_of_surjective (Ideal.Quotient.mk J) Ideal.Quotient.mk_surjective,
        Ideal.map_map, hcomp, ← Ideal.map_map, ← maximalIdeal_eq_map,
        map_maximalIdeal_of_surjective _ Ideal.Quotient.mk_surjective]
    rw [Module.supportDim_eq_ringKrullDim_quotient_annihilator,
      Module.supportDim_eq_ringKrullDim_quotient_annihilator, annihilator_eq_map]
    exact TauCeti.ringKrullDim_eq_of_hasGoingDown_of_map_maximalIdeal_eq hmax

/-- Over a Noetherian local ring `R`, `(maximalIdeal R)`-adic completion preserves the local depth
of every finitely generated `R`-module `M`. -/
@[simp]
theorem depth_maximalIdeal_eq :
    IsLocalRing.depth (ModuleCat.of (AdicCompletion (maximalIdeal R) R)
      (AdicCompletion (maximalIdeal R) M)) = IsLocalRing.depth (ModuleCat.of R M) := by
  set Rhat := AdicCompletion (maximalIdeal R) R
  rw [← IsLocalRing.depth_eq_of_linearEquiv
    (ofTensorProductEquivOfFiniteNoetherian (maximalIdeal R) M),
    IsLocalRing.depth_tensorProduct_eq_add_of_flat (R := R) (S := Rhat) (N := Rhat) (M := M)]
  let e : (Rhat ⧸ ((maximalIdeal R).map (algebraMap R Rhat) • ⊤ : Submodule Rhat Rhat)) ≃ₗ[Rhat]
      Rhat ⧸ maximalIdeal Rhat :=
    Submodule.quotEquivOfEq _ _ (by simp [Rhat, maximalIdeal_eq_map])
  have hzero : IsLocalRing.depth (ModuleCat.of Rhat
      (Rhat ⧸ ((maximalIdeal R).map (algebraMap R Rhat) • ⊤ : Submodule Rhat Rhat))) = 0 := by
    rw [IsLocalRing.depth_eq_of_linearEquiv e, IsLocalRing.depth_eq_zero_iff_nontrivial_linearMap]
    exact ⟨LinearMap.id, 0, fun h ↦ one_ne_zero (α := Rhat ⧸ maximalIdeal Rhat)
      (LinearMap.congr_fun h 1)⟩
  rw [hzero, add_zero]

/-- Over Noetherian local `R`, `AdicCompletion (maximalIdeal R) R` and `R` have equal depth. -/
@[simp]
theorem depth_self_maximalIdeal_eq :
    IsLocalRing.depth (ModuleCat.of (AdicCompletion (maximalIdeal R) R)
      (AdicCompletion (maximalIdeal R) R)) = IsLocalRing.depth (ModuleCat.of R R) :=
  depth_maximalIdeal_eq R

/-- Over a Noetherian local ring `R`, `AdicCompletion (maximalIdeal R) M` for a finitely generated
`R`-module `M` is Cohen–Macaulay over `AdicCompletion (maximalIdeal R) R` iff `M` is over `R`. -/
@[simp]
theorem isCohenMacaulay_maximalIdeal_iff :
    Module.IsCohenMacaulay (AdicCompletion (maximalIdeal R) R)
      (AdicCompletion (maximalIdeal R) M) ↔ Module.IsCohenMacaulay R M := by
  rw [Module.isCohenMacaulay_iff, Module.isCohenMacaulay_iff, subsingleton_maximalIdeal_iff,
    depth_maximalIdeal_eq, supportDim_maximalIdeal_eq]

/-- Over Noetherian local `R`, `AdicCompletion (maximalIdeal R) R` is Cohen–Macaulay iff `R` is. -/
@[simp]
theorem isCohenMacaulay_self_maximalIdeal_iff :
    Module.IsCohenMacaulay (AdicCompletion (maximalIdeal R) R)
      (AdicCompletion (maximalIdeal R) R) ↔ Module.IsCohenMacaulay R R :=
  isCohenMacaulay_maximalIdeal_iff R

end LocalModule

/-! ### Global Cohen–Macaulayness, Serre's conditions, regularity, and `G`-rings -/

section FlatAndRegularAlgebraHelpers

section FaithfullyFlatHelpers

variable {R S : Type u} [CommRing R] [CommRing S] [Algebra R S]

private theorem exists_liesOver_ringKrullDim_quotient_eq_zero [Module.FaithfullyFlat R S]
    (p : Ideal R) [p.IsPrime] :
    ∃ (q : Ideal S) (_ : q.IsPrime) (_ : q.LiesOver p),
      ringKrullDim (Localization.AtPrime q ⧸
        (maximalIdeal (Localization.AtPrime p)).map
          (Localization.localRingHom p q (algebraMap R S) Ideal.LiesOver.over)) = 0 := by
  obtain ⟨q₀, hq₀, hlo₀⟩ := Ideal.exists_isPrime_liesOver_of_faithfullyFlat (B := S) p
  let Q₀ := PrimeSpectrum.primesOverOrderIsoFiber R S p ⟨q₀, hq₀, hlo₀⟩
  obtain ⟨P, hP, _⟩ := Ideal.exists_minimalPrimes_le (bot_le : ⊥ ≤ Q₀.asIdeal)
  have hPprime : P.IsPrime := hP.isPrime
  have : Ring.KrullDimLE 0 (Localization.AtPrime P) := .of_isLocalization P hP _
  let qObj := (PrimeSpectrum.primesOverOrderIsoFiber R S p).symm ⟨P, hPprime⟩
  set q := P.comap (RingHomClass.toRingHom (includeRight : S →ₐ[R] p.Fiber S))
  have hqPrime : q.IsPrime := qObj.property.1
  have hlo : q.LiesOver p := qObj.property.2
  let := Localization.AtPrime.algebraOfLiesOver p q
  have hI : p.map (algebraMap R (Localization.AtPrime q)) =
      (maximalIdeal (Localization.AtPrime p)).map
        (Localization.localRingHom p q (algebraMap R S) Ideal.LiesOver.over) := by
    change p.map (algebraMap R (Localization.AtPrime q)) =
      (maximalIdeal (Localization.AtPrime p)).map
        (algebraMap (Localization.AtPrime p) (Localization.AtPrime q))
    rw [← Localization.AtPrime.map_eq_maximalIdeal, Ideal.map_map,
      ← IsScalarTower.algebraMap_eq]
  let e : Localization.AtPrime P ≃+* Localization.AtPrime q ⧸
      (maximalIdeal (Localization.AtPrime p)).map
        (Localization.localRingHom p q (algebraMap R S) Ideal.LiesOver.over) :=
    (Ideal.Fiber.localizationAlgEquivQuotient p P).toRingEquiv.trans (Ideal.quotEquivOfEq hI)
  exact ⟨q, hqPrime, hlo,
    (ringKrullDim_eq_of_ringEquiv e).symm.trans
      (ringKrullDimZero_iff_ringKrullDim_eq_zero.mp inferInstance)⟩

private theorem ringKrullDim_and_depth_eq_of_ringKrullDim_quotient_eq_zero {A B : Type u}
    [CommRing A] [CommRing B] [Algebra A B] [IsLocalRing A] [IsLocalRing B] [IsNoetherianRing A]
    [IsNoetherianRing B] [IsLocalHom (algebraMap A B)] [Module.Flat A B]
    (hfib0 : ringKrullDim (B ⧸ (maximalIdeal A).map (algebraMap A B)) = 0) :
    ringKrullDim B = ringKrullDim A ∧
      IsLocalRing.depth (ModuleCat.of B B) = IsLocalRing.depth (ModuleCat.of A A) := by
  set C := B ⧸ (maximalIdeal A).map (algebraMap A B)
  have : Nontrivial C := Ideal.Quotient.nontrivial_iff.mpr (map_maximalIdeal_lt_top _).ne
  have : IsLocalRing C := .of_surjective' _ Ideal.Quotient.mk_surjective
  have hdim : ringKrullDim B = ringKrullDim A := by
    rw [TauCeti.ringKrullDim_eq_ringKrullDim_add_ringKrullDim_quotient_map_maximalIdeal A,
      hfib0, add_zero]
  have hdepthC : IsLocalRing.depth (ModuleCat.of B C) = 0 := by
    rw [IsLocalRing.depth_eq_depth_of_surjective (R := B) (T := C) Ideal.Quotient.mk_surjective]
    have hle := IsLocalRing.depth_le_supportDim (R := C) (M := C)
    rw [Module.supportDim_self_eq_ringKrullDim, hfib0] at hle
    exact nonpos_iff_eq_zero.mp (by exact_mod_cast hle)
  exact ⟨hdim, (IsLocalRing.depth_eq_add_of_flat (R := A) (S := B)).trans
    (by rw [hdepthC, add_zero])⟩

private theorem satisfiesSerreS_of_faithfullyFlat [IsNoetherianRing R] [IsNoetherianRing S]
    [Module.FaithfullyFlat R S] {n : ℕ}
    (hS : Module.SatisfiesSerreS n S S) : Module.SatisfiesSerreS n R R := by
  rw [Module.satisfiesSerreS_self_iff] at hS ⊢
  intro p _
  obtain ⟨q, _, hlo, hfib0⟩ := exists_liesOver_ringKrullDim_quotient_eq_zero (S := S) p
  let := Localization.AtPrime.algebraOfLiesOver p q
  have : IsLocalHom (algebraMap (Localization.AtPrime p) (Localization.AtPrime q)) :=
    Localization.isLocalHom_localRingHom p q _ hlo.over
  obtain ⟨hdim, hdepth⟩ := ringKrullDim_and_depth_eq_of_ringKrullDim_quotient_eq_zero
    (A := Localization.AtPrime p) (B := Localization.AtPrime q)
    (by simpa only [RingHom.algebraMap_toAlgebra] using hfib0)
  have hqS := hS q
  rwa [hdim, hdepth] at hqS

private theorem satisfiesSerreR_of_faithfullyFlat [IsNoetherianRing R] [IsNoetherianRing S]
    [Module.FaithfullyFlat R S] {n : ℕ}
    (hS : Ring.SatisfiesSerreR n S) : Ring.SatisfiesSerreR n R := by
  rw [Ring.satisfiesSerreR_iff] at hS ⊢
  intro p _ hph
  obtain ⟨q, _, hlo, hfib0⟩ := exists_liesOver_ringKrullDim_quotient_eq_zero (S := S) p
  let := Localization.AtPrime.algebraOfLiesOver p q
  have : IsLocalHom (algebraMap (Localization.AtPrime p) (Localization.AtPrime q)) :=
    Localization.isLocalHom_localRingHom p q _ hlo.over
  obtain ⟨hdim, _⟩ := ringKrullDim_and_depth_eq_of_ringKrullDim_quotient_eq_zero
    (A := Localization.AtPrime p) (B := Localization.AtPrime q)
    (by simpa only [RingHom.algebraMap_toAlgebra] using hfib0)
  have hqh : q.height ≤ n := by
    have heq : (q.height : WithBot ℕ∞) = (p.height : WithBot ℕ∞) := by
      rw [← IsLocalization.AtPrime.ringKrullDim_eq_height q (Localization.AtPrime q),
        ← IsLocalization.AtPrime.ringKrullDim_eq_height p (Localization.AtPrime p), hdim]
    exact (WithBot.coe_inj.mp heq).trans_le hph
  have : IsRegularLocalRing (Localization.AtPrime q) := hS q hqh
  exact TauCeti.IsRegularLocalRing.of_flat_of_isLocalHom (S := Localization.AtPrime q)

end FaithfullyFlatHelpers

section RegularAlgebraHelpers

variable {R S : Type u} [CommRing R] [CommRing S] [Algebra R S]
  [TauCeti.Excellence.RegularAlgebraMap R S]

private theorem isRegularLocalRing_closedFibre (P : Ideal R) [P.IsPrime]
    (q : Ideal S) [q.IsPrime] [q.LiesOver P]
    [Algebra (Localization.AtPrime P) (Localization.AtPrime q)]
    [IsScalarTower R (Localization.AtPrime P) (Localization.AtPrime q)] :
    IsRegularLocalRing (Localization.AtPrime q ⧸
      (maximalIdeal (Localization.AtPrime P)).map
        (algebraMap (Localization.AtPrime P) (Localization.AtPrime q))) := by
  obtain ⟨Q, rfl⟩ : ∃ Q : PrimeSpectrum (P.Fiber S),
      Q.asIdeal.comap (RingHomClass.toRingHom (includeRight : S →ₐ[R] P.Fiber S)) = q :=
    ⟨_, congr($((PrimeSpectrum.primesOverOrderIsoFiber R S P).symm_apply_apply ⟨q, ‹_›, ‹_›⟩).val)⟩
  have := TauCeti.Excellence.GeometricallyRegular.isRegularRing P.ResidueField (B := P.Fiber S)
  let e : Localization.AtPrime Q.asIdeal ≃+*
      Localization.AtPrime (Q.asIdeal.comap (RingHomClass.toRingHom includeRight)) ⧸
        (maximalIdeal (Localization.AtPrime P)).map
          (algebraMap (Localization.AtPrime P)
            (Localization.AtPrime (Q.asIdeal.comap (RingHomClass.toRingHom includeRight)))) :=
    (Ideal.Fiber.localizationAlgEquivQuotient P Q.asIdeal).toRingEquiv.trans
      (Ideal.quotEquivOfEq (by
        rw [← IsLocalization.AtPrime.map_eq_maximalIdeal P, Ideal.map_map,
          ← IsScalarTower.algebraMap_eq]))
  exact .of_ringEquiv (R := Localization.AtPrime Q.asIdeal)
    { toEquiv := e.toEquiv, map_mul' := e.map_mul, map_add' := e.map_add }

private theorem satisfiesSerreR_of_regularAlgebraMap [IsNoetherianRing R] [IsNoetherianRing S]
    {n : ℕ} (hR : Ring.SatisfiesSerreR n R) : Ring.SatisfiesSerreR n S := by
  rw [Ring.satisfiesSerreR_iff] at hR ⊢
  intro q _ hqh
  set P := q.under R
  have hPh : P.height ≤ n := by
    rw [Ideal.height_eq_height_add_of_liesOver_of_hasGoingDown P q] at hqh
    exact le_self_add.trans hqh
  have : IsRegularLocalRing (Localization.AtPrime P) := hR P hPh
  let := Localization.AtPrime.algebraOfLiesOver P q
  have := isRegularLocalRing_closedFibre P q
  exact TauCeti.IsRegularLocalRing.of_hasGoingDown_of_quotient_map_maximalIdeal
    (R := Localization.AtPrime P)

private theorem satisfiesSerreS_of_regularAlgebraMap [IsNoetherianRing R] [IsNoetherianRing S]
    {n : ℕ} (hR : Module.SatisfiesSerreS n R R) : Module.SatisfiesSerreS n S S := by
  rw [Module.satisfiesSerreS_self_iff] at hR ⊢
  intro q _
  set P := q.under R
  let := Localization.AtPrime.algebraOfLiesOver P q
  have : IsLocalHom (algebraMap (Localization.AtPrime P) (Localization.AtPrime q)) := by
    rw [RingHom.algebraMap_toAlgebra]
    exact Localization.isLocalHom_localRingHom _ _ _ Ideal.LiesOver.over
  set C := Localization.AtPrime q ⧸
      (maximalIdeal (Localization.AtPrime P)).map
        (algebraMap (Localization.AtPrime P) (Localization.AtPrime q))
  have : IsRegularLocalRing C := isRegularLocalRing_closedFibre P q
  have hdepthC : (IsLocalRing.depth (ModuleCat.of (Localization.AtPrime q) C) : WithBot ℕ∞) =
      ringKrullDim C := by
    rw [IsLocalRing.depth_eq_depth_of_surjective (R := Localization.AtPrime q) (T := C)
      Ideal.Quotient.mk_surjective]
    exact TauCeti.IsRegularLocalRing.depth_eq_ringKrullDim
  have hdim : ringKrullDim (Localization.AtPrime q) =
      ringKrullDim (Localization.AtPrime P) + ringKrullDim C :=
    TauCeti.ringKrullDim_eq_ringKrullDim_add_ringKrullDim_quotient_map_maximalIdeal
      (Localization.AtPrime P)
  have hdepth : (IsLocalRing.depth (ModuleCat.of (Localization.AtPrime q)
      (Localization.AtPrime q)) : WithBot ℕ∞) =
      (IsLocalRing.depth (ModuleCat.of (Localization.AtPrime P)
        (Localization.AtPrime P)) : WithBot ℕ∞) + ringKrullDim C := by
    rw [IsLocalRing.depth_eq_add_of_flat (R := Localization.AtPrime P)
      (S := Localization.AtPrime q), WithBot.coe_add, hdepthC]
  have hpS := hR P
  obtain ⟨c, hc⟩ : ∃ c : ℕ, ringKrullDim C = c := by
    simpa only [Module.supportDim_self_eq_ringKrullDim] using
      Module.exists_supportDim_eq_natCast (R := C) (M := C)
  obtain ⟨a, ha⟩ : ∃ a : ℕ, ringKrullDim (Localization.AtPrime P) = a := by
    simpa only [Module.supportDim_self_eq_ringKrullDim] using
      Module.exists_supportDim_eq_natCast (R := Localization.AtPrime P)
        (M := Localization.AtPrime P)
  have hmin : min (n : WithBot ℕ∞) ((a : WithBot ℕ∞) + (c : WithBot ℕ∞)) ≤
      min (n : WithBot ℕ∞) (a : WithBot ℕ∞) + (c : WithBot ℕ∞) := by
    rcases le_total n a with hna | han
    · have hnle : (n : WithBot ℕ∞) ≤ (a : WithBot ℕ∞) + (c : WithBot ℕ∞) :=
        (Nat.cast_le.mpr hna).trans (le_add_of_nonneg_right (Nat.cast_nonneg' c))
      rw [min_eq_left hnle, min_eq_left (Nat.cast_le.mpr hna)]
      exact le_add_of_nonneg_right (Nat.cast_nonneg' c)
    · rw [min_eq_right (Nat.cast_le.mpr han)]
      exact min_le_right _ _
  rw [hdim, hdepth, ha, hc]
  rw [ha] at hpS
  exact hmin.trans (add_le_add_left hpS _)

end RegularAlgebraHelpers

end FlatAndRegularAlgebraHelpers

/-- Unconditional Cohen–Macaulay ascent: the `I`-adic completion of a Cohen–Macaulay ring along
*any* ideal `I` is a Cohen–Macaulay ring. -/
instance isCohenMacaulay_of_isCohenMacaulay {R : Type u} [CommRing R] (I : Ideal R)
    [TauCeti.Ring.IsCohenMacaulay R] : TauCeti.Ring.IsCohenMacaulay (AdicCompletion I R) := by
  refine TauCeti.Ring.isCohenMacaulay_iff_forall_isMaximal.mpr fun M _ ↦ ?_
  let := Localization.AtPrime.algebraOfLiesOver (M.under R) M
  have hmax : (maximalIdeal (Localization.AtPrime (M.under R))).map
      (algebraMap (Localization.AtPrime (M.under R)) (Localization.AtPrime M)) =
      maximalIdeal (Localization.AtPrime M) := by
    rw [RingHom.algebraMap_toAlgebra]
    exact map_maximalIdeal_localization_atMaximal M
  have : IsLocalHom (algebraMap (Localization.AtPrime (M.under R)) (Localization.AtPrime M)) :=
    ((local_hom_tfae _).out 1 3).mpr hmax.le
  refine (Module.isCohenMacaulay_self_iff_of_flat
    (R := Localization.AtPrime (M.under R))).mpr
    ⟨TauCeti.Ring.IsCohenMacaulay.isCohenMacaulay_localization (M.under R), ?_⟩
  rw [hmax]
  let Q := Localization.AtPrime M ⧸ maximalIdeal (Localization.AtPrime M)
  let _ : Field Q := Ideal.Quotient.field _
  exact (Module.isCohenMacaulay_iff_isCohenMacaulay_of_surjective (T := Q)
    Ideal.Quotient.mk_surjective).mpr Module.isCohenMacaulay_of_krullDimLE_zero

/-- Over a Noetherian ring `R`, if `I ≤ (⊥ : Ideal R).jacobson`, then `AdicCompletion I R` is a
Cohen–Macaulay ring if and only if `R` is a Cohen–Macaulay ring. -/
theorem isCohenMacaulay_iff_of_le_jacobson {R : Type u} [CommRing R] [IsNoetherianRing R]
    {I : Ideal R} (hI : I ≤ (⊥ : Ideal R).jacobson) :
    TauCeti.Ring.IsCohenMacaulay (AdicCompletion I R) ↔ TauCeti.Ring.IsCohenMacaulay R := by
  refine ⟨fun h ↦ TauCeti.Ring.isCohenMacaulay_iff_forall_satisfiesSerreS.mpr fun n ↦ ?_,
    fun _ ↦ inferInstance⟩
  have : Module.FaithfullyFlat R (AdicCompletion I R) :=
    faithfullyFlat_of_le_jacobson (hI.trans_eq Ideal.jacobson_bot)
  exact satisfiesSerreS_of_faithfullyFlat
    (TauCeti.Ring.isCohenMacaulay_iff_forall_satisfiesSerreS.mp h n)

/-- Over Noetherian local `R`, `AdicCompletion (maximalIdeal R) R` is Cohen–Macaulay iff `R` is. -/
@[simp]
theorem isCohenMacaulay_ring_maximalIdeal_iff (R : Type u) [CommRing R] [IsLocalRing R]
    [IsNoetherianRing R] :
    TauCeti.Ring.IsCohenMacaulay (AdicCompletion (maximalIdeal R) R) ↔
      TauCeti.Ring.IsCohenMacaulay R :=
  isCohenMacaulay_iff_of_le_jacobson (maximalIdeal_le_jacobson ⊥)

/-- Unconditional regularity ascent: the `I`-adic completion of a regular ring along *any* ideal
`I` is a regular ring. -/
instance isRegularRing_of_isRegularRing {R : Type u} [CommRing R] (I : Ideal R)
    [IsRegularRing R] : IsRegularRing (AdicCompletion I R) := by
  refine (TauCeti.isRegularRing_iff_localization_maximal (AdicCompletion I R)).mpr fun M _ ↦ ?_
  let := Localization.AtPrime.algebraOfLiesOver (M.under R) M
  refine TauCeti.IsRegularLocalRing.of_flat_of_map_maximalIdeal_eq
    (R := Localization.AtPrime (M.under R)) ?_
  rw [RingHom.algebraMap_toAlgebra]
  exact map_maximalIdeal_localization_atMaximal M

/-- Over a Noetherian ring `R`, if `I ≤ (⊥ : Ideal R).jacobson`, then `AdicCompletion I R` is a
regular ring if and only if `R` is a regular ring. -/
theorem isRegularRing_iff_of_le_jacobson {R : Type u} [CommRing R] [IsNoetherianRing R]
    {I : Ideal R} (hI : I ≤ (⊥ : Ideal R).jacobson) :
    IsRegularRing (AdicCompletion I R) ↔ IsRegularRing R :=
  have : Module.FaithfullyFlat R (AdicCompletion I R) :=
    faithfullyFlat_of_le_jacobson (hI.trans_eq Ideal.jacobson_bot)
  ⟨fun _ ↦ TauCeti.IsRegularRing.of_faithfullyFlat (S := AdicCompletion I R), fun _ ↦ inferInstance⟩

/-- Over Noetherian local `R`, `AdicCompletion (maximalIdeal R) R` is a regular ring iff `R` is. -/
@[simp]
theorem isRegularRing_maximalIdeal_iff (R : Type u) [CommRing R] [IsLocalRing R]
    [IsNoetherianRing R] :
    IsRegularRing (AdicCompletion (maximalIdeal R) R) ↔ IsRegularRing R :=
  isRegularRing_iff_of_le_jacobson (maximalIdeal_le_jacobson ⊥)

section JacobsonDescent

variable {R : Type u} [CommRing R] [IsNoetherianRing R] {I : Ideal R}

/-- Over a Noetherian ring `R`, if `I ≤ (⊥ : Ideal R).jacobson` and `AdicCompletion I R` satisfies
Serre's condition `(S_n)`, then `R` satisfies `(S_n)`. -/
theorem satisfiesSerreS_of_le_jacobson (hI : I ≤ (⊥ : Ideal R).jacobson) {n : ℕ}
    (h : Module.SatisfiesSerreS n (AdicCompletion I R) (AdicCompletion I R)) :
    Module.SatisfiesSerreS n R R :=
  have : Module.FaithfullyFlat R (AdicCompletion I R) :=
    faithfullyFlat_of_le_jacobson (hI.trans_eq Ideal.jacobson_bot)
  satisfiesSerreS_of_faithfullyFlat h

/-- Over a Noetherian ring `R`, if `I ≤ (⊥ : Ideal R).jacobson` and `AdicCompletion I R` satisfies
Serre's condition `(R_n)`, then `R` satisfies `(R_n)`. -/
theorem satisfiesSerreR_of_le_jacobson (hI : I ≤ (⊥ : Ideal R).jacobson) {n : ℕ}
    (h : Ring.SatisfiesSerreR n (AdicCompletion I R)) : Ring.SatisfiesSerreR n R :=
  have : Module.FaithfullyFlat R (AdicCompletion I R) :=
    faithfullyFlat_of_le_jacobson (hI.trans_eq Ideal.jacobson_bot)
  satisfiesSerreR_of_faithfullyFlat h

/-- Over a Noetherian ring `R`, if `I ≤ (⊥ : Ideal R).jacobson` and `AdicCompletion I R` is
reduced, then `R` is reduced. -/
theorem isReduced_of_le_jacobson (hI : I ≤ (⊥ : Ideal R).jacobson)
    [IsReduced (AdicCompletion I R)] : IsReduced R := by
  obtain ⟨hR0, hS1⟩ :=
    TauCeti.isReduced_iff_satisfiesSerreR_zero_and_satisfiesSerreS_one.mp
      (inferInstance : IsReduced (AdicCompletion I R))
  exact TauCeti.isReduced_iff_satisfiesSerreR_zero_and_satisfiesSerreS_one.mpr
    ⟨satisfiesSerreR_of_le_jacobson hI hR0, satisfiesSerreS_of_le_jacobson hI hS1⟩

/-- Over a Noetherian ring `R`, if `I ≤ (⊥ : Ideal R).jacobson` and `AdicCompletion I R` is normal
(every prime localization is an integrally closed domain), then `R` is normal. -/
theorem forall_isDomain_and_isIntegrallyClosed_of_le_jacobson (hI : I ≤ (⊥ : Ideal R).jacobson)
    (h : ∀ (q : Ideal (AdicCompletion I R)) [q.IsPrime],
      IsDomain (Localization.AtPrime q) ∧ IsIntegrallyClosed (Localization.AtPrime q)) :
    ∀ (p : Ideal R) [p.IsPrime],
      IsDomain (Localization.AtPrime p) ∧ IsIntegrallyClosed (Localization.AtPrime p) := by
  obtain ⟨hR1, hS2⟩ :=
    (TauCeti.forall_isDomain_and_isIntegrallyClosed_iff_satisfiesSerreR_one_and_satisfiesSerreS_two
      (R := AdicCompletion I R)).mp h
  exact
    (TauCeti.forall_isDomain_and_isIntegrallyClosed_iff_satisfiesSerreR_one_and_satisfiesSerreS_two
      (R := R)).mpr ⟨satisfiesSerreR_of_le_jacobson hI hR1, satisfiesSerreS_of_le_jacobson hI hS2⟩

end JacobsonDescent

section LocalGRing

variable {R : Type u} [CommRing R] [IsLocalRing R] [TauCeti.Excellence.IsGRing R]

/-- For a local `G`-ring `R`, the canonical completion map `R → AdicCompletion (maximalIdeal R) R`
is a regular algebra map (`TauCeti.Excellence.RegularAlgebraMap`). -/
instance regularAlgebraMap_maximalIdeal :
    TauCeti.Excellence.RegularAlgebraMap R (AdicCompletion (maximalIdeal R) R) := by
  let e : Localization.AtPrime (maximalIdeal R) ≃+* R :=
    (IsLocalization.atUnits R (maximalIdeal R).primeCompl
      fun _ hx ↦ IsLocalRing.notMem_maximalIdeal.mp hx).symm.toRingEquiv
  exact e.regularAlgebraMap_adicCompletion (IsLocalRing.map_ringEquiv_maximalIdeal e)

/-- Over a local `G`-ring `R`, `AdicCompletion (maximalIdeal R) R` satisfies Serre's condition
`(R_n)` if and only if `R` satisfies `(R_n)`. -/
@[simp]
theorem satisfiesSerreR_maximalIdeal_iff {n : ℕ} :
    Ring.SatisfiesSerreR n (AdicCompletion (maximalIdeal R) R) ↔ Ring.SatisfiesSerreR n R :=
  ⟨satisfiesSerreR_of_le_jacobson (maximalIdeal_le_jacobson ⊥),
    satisfiesSerreR_of_regularAlgebraMap⟩

/-- Over a local `G`-ring `R`, `AdicCompletion (maximalIdeal R) R` satisfies Serre's condition
`(S_n)` if and only if `R` satisfies `(S_n)`. -/
@[simp]
theorem satisfiesSerreS_maximalIdeal_iff {n : ℕ} :
    Module.SatisfiesSerreS n (AdicCompletion (maximalIdeal R) R)
      (AdicCompletion (maximalIdeal R) R) ↔ Module.SatisfiesSerreS n R R :=
  ⟨satisfiesSerreS_of_le_jacobson (maximalIdeal_le_jacobson ⊥),
    satisfiesSerreS_of_regularAlgebraMap⟩

/-- Over a local `G`-ring `R`, `AdicCompletion (maximalIdeal R) R` is reduced iff `R` is. -/
@[simp]
theorem isReduced_maximalIdeal_iff :
    IsReduced (AdicCompletion (maximalIdeal R) R) ↔ IsReduced R := by
  rw [TauCeti.isReduced_iff_satisfiesSerreR_zero_and_satisfiesSerreS_one,
    TauCeti.isReduced_iff_satisfiesSerreR_zero_and_satisfiesSerreS_one,
    satisfiesSerreR_maximalIdeal_iff, satisfiesSerreS_maximalIdeal_iff]

/-- Over a local `G`-ring `R`, `AdicCompletion (maximalIdeal R) R` is normal (every prime
localization is an integrally closed domain) if and only if `R` is normal. -/
@[simp]
theorem forall_isDomain_and_isIntegrallyClosed_maximalIdeal_iff :
    (∀ (q : Ideal (AdicCompletion (maximalIdeal R) R)) [q.IsPrime],
      IsDomain (Localization.AtPrime q) ∧ IsIntegrallyClosed (Localization.AtPrime q)) ↔
    (∀ (p : Ideal R) [p.IsPrime],
      IsDomain (Localization.AtPrime p) ∧ IsIntegrallyClosed (Localization.AtPrime p)) := by
  rw [TauCeti.forall_isDomain_and_isIntegrallyClosed_iff_satisfiesSerreR_one_and_satisfiesSerreS_two
      (R := AdicCompletion (maximalIdeal R) R),
    TauCeti.forall_isDomain_and_isIntegrallyClosed_iff_satisfiesSerreR_one_and_satisfiesSerreS_two
      (R := R),
    satisfiesSerreR_maximalIdeal_iff, satisfiesSerreS_maximalIdeal_iff]

end LocalGRing

/-! ### Non-vacuity and sharpness witnesses outside the Jacobson radical -/

section SharpnessWitnesses

private theorem ringKrullDim_zmod_two_prod_int : ringKrullDim (ZMod 2 × ℤ) = 1 := by
  refine le_antisymm (Ring.krullDimLE_iff.mp (Ring.KrullDimLE.mk₁ fun P hP ↦ ?_)) ?_
  · rcases (Ideal.ideal_prod_prime P).mp hP with ⟨p, hp, rfl⟩ | ⟨q, hq, rfl⟩
    · refine Or.inl (minimalPrimes_eq_minimals (R := ZMod 2 × ℤ) ▸ ⟨hP, fun Q hQ hQP ↦ ?_⟩)
      rcases (Ideal.ideal_prod_prime Q).mp hQ with ⟨p', _, rfl⟩ | ⟨q', _, rfl⟩
      · rw [Ideal.eq_bot_of_prime p, Ideal.eq_bot_of_prime p']
      · exact False.elim (hp.ne_top ((Ideal.eq_top_iff_one p).mpr
          (hQP (show ((1 : ZMod 2), (0 : ℤ)) ∈ _ from ⟨Submodule.mem_top, q'.zero_mem⟩)).1))
    · rcases Ring.krullDimLE_one_iff.mp (inferInstance : Ring.KrullDimLE 1 ℤ) q hq with hqm | hqM
      · rw [minimalPrimes_eq_minimals] at hqm
        refine Or.inl (minimalPrimes_eq_minimals (R := ZMod 2 × ℤ) ▸ ⟨hP, fun Q hQ hQP ↦ ?_⟩)
        rcases (Ideal.ideal_prod_prime Q).mp hQ with ⟨p', _, rfl⟩ | ⟨q', hq', rfl⟩
        · exact False.elim (hq.ne_top ((Ideal.eq_top_iff_one q).mpr
            (hQP (show ((0 : ZMod 2), (1 : ℤ)) ∈ _ from ⟨p'.zero_mem, Submodule.mem_top⟩)).2))
        · have hqq' : q' ≤ q := fun x hx ↦
            (hQP (show ((0 : ZMod 2), x) ∈ _ from ⟨Submodule.mem_top, hx⟩)).2
          rw [le_antisymm (hqm.2 hq' hqq') hqq']
      · have hcomap : (⊤ : Ideal (ZMod 2)).prod q = q.comap (RingHom.snd (ZMod 2) ℤ) :=
          Ideal.ext fun ⟨_, _⟩ ↦ ⟨fun h ↦ h.2, fun h ↦ ⟨Submodule.mem_top, h⟩⟩
        exact Or.inr (hcomap ▸ Ideal.comap_isMaximal_of_surjective _ Prod.snd_surjective)
  · rw [← IsPrincipalIdealRing.ringKrullDim_eq_one ℤ Int.not_isField]
    exact ringKrullDim_le_of_surjective (RingHom.snd (ZMod 2) ℤ) Prod.snd_surjective

private noncomputable def ofEvalOneRingEquiv {P A : Type*} [CommRing P] [CommRing A]
    (J : Ideal P) (f : P →+* A) (hJ : ∀ z ∈ J, f z = 0) (s : A → P) (hs : ∀ a, f (s a) = a)
    (hsub : ∀ (n : ℕ) (z : P), s (f z) - z ∈ J ^ (n + 1)) : AdicCompletion J P ≃+* A where
  toFun x := Ideal.Quotient.lift J f hJ (evalOneₐ J x)
  invFun a := of J P (s a)
  left_inv x := ext_evalₐ fun n ↦ by
    cases n with
    | zero =>
      have : Subsingleton (P ⧸ J ^ 0) := by rw [pow_zero, Ideal.one_eq_top]; infer_instance
      exact Subsingleton.elim _ _
    | succ n =>
      obtain ⟨z, hz⟩ := Ideal.Quotient.mk_surjective (evalₐ J (n + 1) x)
      have h1 : evalOneₐ J x = Ideal.Quotient.mk J z := by
        rw [← factorₐ_evalₐ_one, ← factor_evalₐ (Nat.succ_le_succ (Nat.zero_le n)) x, ← hz]
        rfl
      dsimp only
      rw [h1, Ideal.Quotient.lift_mk, evalₐ_of, ← hz, Ideal.Quotient.eq]
      exact hsub n z
  right_inv a := hs a
  map_mul' _ _ := by simp only [map_mul]
  map_add' _ _ := by simp only [map_add]

/-- Completing `A × B` along `Ideal.span {((0 : A), (1 : B))}` projects onto `A`. -/
noncomputable def prodSpanZeroOneRingEquiv (A B : Type*) [CommRing A] [CommRing B] :
    AdicCompletion (Ideal.span {((0 : A), (1 : B))}) (A × B) ≃+* A :=
  ofEvalOneRingEquiv _ (RingHom.fst A B)
    (fun _ hz ↦ by obtain ⟨r, rfl⟩ := Ideal.mem_span_singleton'.mp hz; simp)
    (fun a ↦ (a, 0)) (fun _ ↦ rfl) fun n z ↦ by
      have hz : ((z.1 : A), (0 : B)) - z = ((0 : A), -z.2) * ((0 : A), (1 : B)) ^ (n + 1) := by
        ext <;> simp
      exact hz ▸ Ideal.mul_mem_left _ _ (Ideal.pow_mem_pow (Ideal.mem_span_singleton_self _) _)

/-- Explicit `evalOneₐ` lift formula for `AdicCompletion.prodSpanZeroOneRingEquiv`. -/
theorem prodSpanZeroOneRingEquiv_def (A B : Type*) [CommRing A] [CommRing B]
    (x : AdicCompletion (Ideal.span {((0 : A), (1 : B))}) (A × B)) :
    prodSpanZeroOneRingEquiv A B x =
      Ideal.Quotient.lift (Ideal.span {((0 : A), (1 : B))}) (RingHom.fst A B)
        (fun _ hz ↦ by obtain ⟨r, rfl⟩ := Ideal.mem_span_singleton'.mp hz; simp)
        (evalOneₐ _ x) := by rfl

/-- `AdicCompletion.prodSpanZeroOneRingEquiv` sends `of _ (A × B) x` to its first coordinate
`x.1`. -/
@[simp, grind =]
theorem prodSpanZeroOneRingEquiv_of (A B : Type*) [CommRing A] [CommRing B] (x : A × B) :
    prodSpanZeroOneRingEquiv A B (of (Ideal.span {((0 : A), (1 : B))}) (A × B) x) = x.1 :=
  prodSpanZeroOneRingEquiv_def A B _

/-- The inverse of `AdicCompletion.prodSpanZeroOneRingEquiv` sends `a : A` to
`of _ (A × B) (a, 0)`. -/
@[simp, grind =]
theorem prodSpanZeroOneRingEquiv_symm_apply (A B : Type*) [CommRing A] [CommRing B] (a : A) :
    (prodSpanZeroOneRingEquiv A B).symm a =
      of (Ideal.span {((0 : A), (1 : B))}) (A × B) (a, 0) :=
  (prodSpanZeroOneRingEquiv A B).injective ((RingEquiv.apply_symm_apply _ a).trans rfl)

/-- Completing `A × B` along `Ideal.span {((1 : A), (0 : B))}` projects onto `B`. -/
noncomputable def prodSpanOneZeroRingEquiv (A B : Type*) [CommRing A] [CommRing B] :
    AdicCompletion (Ideal.span {((1 : A), (0 : B))}) (A × B) ≃+* B :=
  ofEvalOneRingEquiv _ (RingHom.snd A B)
    (fun _ hz ↦ by obtain ⟨r, rfl⟩ := Ideal.mem_span_singleton'.mp hz; simp)
    (fun b ↦ (0, b)) (fun _ ↦ rfl) fun n z ↦ by
      have hz : ((0 : A), (z.2 : B)) - z = (-z.1, (0 : B)) * ((1 : A), (0 : B)) ^ (n + 1) := by
        ext <;> simp
      exact hz ▸ Ideal.mul_mem_left _ _ (Ideal.pow_mem_pow (Ideal.mem_span_singleton_self _) _)

/-- Explicit `evalOneₐ` lift formula for `AdicCompletion.prodSpanOneZeroRingEquiv`. -/
theorem prodSpanOneZeroRingEquiv_def (A B : Type*) [CommRing A] [CommRing B]
    (x : AdicCompletion (Ideal.span {((1 : A), (0 : B))}) (A × B)) :
    prodSpanOneZeroRingEquiv A B x =
      Ideal.Quotient.lift (Ideal.span {((1 : A), (0 : B))}) (RingHom.snd A B)
        (fun _ hz ↦ by obtain ⟨r, rfl⟩ := Ideal.mem_span_singleton'.mp hz; simp)
        (evalOneₐ _ x) := by rfl

/-- `AdicCompletion.prodSpanOneZeroRingEquiv` sends `of _ (A × B) x` to its second coordinate
`x.2`. -/
@[simp, grind =]
theorem prodSpanOneZeroRingEquiv_of (A B : Type*) [CommRing A] [CommRing B] (x : A × B) :
    prodSpanOneZeroRingEquiv A B (of (Ideal.span {((1 : A), (0 : B))}) (A × B) x) = x.2 :=
  prodSpanOneZeroRingEquiv_def A B _

/-- The inverse of `AdicCompletion.prodSpanOneZeroRingEquiv` sends `b : B` to
`of _ (A × B) (0, b)`. -/
@[simp, grind =]
theorem prodSpanOneZeroRingEquiv_symm_apply (A B : Type*) [CommRing A] [CommRing B] (b : B) :
    (prodSpanOneZeroRingEquiv A B).symm b =
      of (Ideal.span {((1 : A), (0 : B))}) (A × B) (0, b) :=
  (prodSpanOneZeroRingEquiv A B).injective ((RingEquiv.apply_symm_apply _ b).trans rfl)

/-- Positive non-vacuity witness: completing `ℤ` at `(5)` produces a nontrivial `1`-dimensional
Cohen–Macaulay regular ring. -/
theorem nontrivial_and_isRegularRing_span_five_int :
    let p : Ideal ℤ := Ideal.span {(5 : ℤ)}
    Nontrivial (AdicCompletion p ℤ) ∧
      ringKrullDim (AdicCompletion p ℤ) = 1 ∧
      TauCeti.Ring.IsCohenMacaulay (AdicCompletion p ℤ) ∧
      IsRegularRing (AdicCompletion p ℤ) := by
  intro p
  have hmax : p.IsMaximal :=
    (Int.prime_iff_natAbs_prime.mpr (by decide) : Prime (5 : ℤ)).isMaximal_span_singleton
  have hMmax : (p.map (algebraMap ℤ (AdicCompletion p ℤ))).IsMaximal :=
    isMaximal_map_of_le p p le_rfl p.fg_of_isNoetherianRing
  have := isAdicComplete_self p p.fg_of_isNoetherianRing
  have : IsLocalRing (AdicCompletion p ℤ) :=
    isLocalRing_of_isAdicComplete_maximal (p.map (algebraMap ℤ (AdicCompletion p ℤ)))
  set M := maximalIdeal (AdicCompletion p ℤ)
  have hMmap : M = p.map (algebraMap ℤ (AdicCompletion p ℤ)) :=
    (IsLocalRing.eq_maximalIdeal hMmax).symm
  have hunder : M.under ℤ = p :=
    (hmax.eq_of_le (Ideal.IsPrime.ne_top' (I := M.under ℤ)) (hMmap ▸ Ideal.le_comap_map)).symm
  have hdim : ringKrullDim (AdicCompletion p ℤ) = 1 := by
    rw [← maximalIdeal_height_eq_ringKrullDim, height_eq_height_under_of_isMaximal M, hunder,
      IsPrincipalIdealRing.height_eq_one_of_isMaximal p Int.not_isField]
    rfl
  exact ⟨inferInstance, hdim, inferInstance, inferInstance⟩

/-- Negative non-tautology witness: completing `ZMod 4` at `(2)` produces a nontrivial
`0`-dimensional Cohen–Macaulay ring that is neither reduced nor regular. -/
theorem nontrivial_and_isCohenMacaulay_and_not_isReduced_zmod_four :
    let m : Ideal (ZMod 4) := Ideal.span {(2 : ZMod 4)}
    Nontrivial (AdicCompletion m (ZMod 4)) ∧
      ringKrullDim (AdicCompletion m (ZMod 4)) = 0 ∧
      TauCeti.Ring.IsCohenMacaulay (AdicCompletion m (ZMod 4)) ∧
      ¬ IsReduced (AdicCompletion m (ZMod 4)) ∧
      ¬ IsRegularRing (AdicCompletion m (ZMod 4)) := by
  intro m
  have : Fact (1 < 4) := ⟨by decide⟩
  have hm2 : m ^ 2 • (⊤ : Submodule (ZMod 4) (ZMod 4)) = ⊥ := by
    rw [smul_eq_mul, Ideal.mul_top, Ideal.span_singleton_pow,
      show (2 : ZMod 4) ^ 2 = 0 by decide, Ideal.span_singleton_zero]
  have : IsAdicComplete m (ZMod 4) := TauCeti.isAdicComplete_of_pow_smul_eq_bot hm2
  let e : ZMod 4 ≃+* AdicCompletion m (ZMod 4) := (ofAlgEquiv m).toRingEquiv
  have : Nontrivial (AdicCompletion m (ZMod 4)) := e.symm.toEquiv.nontrivial
  have hdim0 : ringKrullDim (AdicCompletion m (ZMod 4)) = 0 :=
    (ringKrullDim_eq_of_ringEquiv e).symm.trans
      (ringKrullDimZero_iff_ringKrullDim_eq_zero.mp inferInstance)
  have : Ring.KrullDimLE 0 (AdicCompletion m (ZMod 4)) :=
    ringKrullDimZero_iff_ringKrullDim_eq_zero.mpr hdim0
  have hnotRed : ¬ IsReduced (AdicCompletion m (ZMod 4)) := fun _ ↦ by
    have hnil : IsNilpotent (e (2 : ZMod 4)) :=
      ⟨2, by rw [← map_pow, show (2 : ZMod 4) ^ 2 = 0 by decide, _root_.map_zero]⟩
    exact absurd (e.injective (hnil.eq_zero.trans (_root_.map_zero e).symm)) (by decide)
  exact ⟨inferInstance, hdim0, TauCeti.Ring.IsCohenMacaulay.of_krullDimLE_zero,
    hnotRed, fun _ ↦ hnotRed TauCeti.IsRegularRing.isReduced⟩

/-- Strict Krull dimension drop outside the Jacobson radical: for `R = ZMod 2 × ℤ` and
`I = Ideal.span {((0 : ZMod 2), (1 : ℤ))}`, `AdicCompletion I R ≃+* ZMod 2` is nontrivial of Krull
dimension `0`, whereas `ringKrullDim (ZMod 2 × ℤ) = 1`. -/
theorem ringKrullDim_span_zero_one_zmod_two_prod_int :
    let J : Ideal (ZMod 2 × ℤ) := Ideal.span {((0 : ZMod 2), (1 : ℤ))}
    Nontrivial (AdicCompletion J (ZMod 2 × ℤ)) ∧
      ringKrullDim (AdicCompletion J (ZMod 2 × ℤ)) = 0 ∧
      ringKrullDim (ZMod 2 × ℤ) = 1 := by
  intro J
  let e := prodSpanZeroOneRingEquiv (ZMod 2) ℤ
  exact ⟨e.toEquiv.nontrivial,
    (ringKrullDim_eq_of_ringEquiv e).trans (ringKrullDim_eq_zero_of_field (ZMod 2)),
    ringKrullDim_zmod_two_prod_int⟩

/-- Existential sharpness witness for `AdicCompletion.ringKrullDim_eq_of_le_jacobson`: there exist a
Noetherian commutative ring `R` and an ideal `I : Ideal R` whose completion `AdicCompletion I R` is
nontrivial yet satisfies `ringKrullDim (AdicCompletion I R) < ringKrullDim R`. -/
theorem exists_nontrivial_ringKrullDim_lt :
    ∃ (R : Type) (_ : CommRing R) (_ : IsNoetherianRing R) (I : Ideal R),
      Nontrivial (AdicCompletion I R) ∧
        ringKrullDim (AdicCompletion I R) < ringKrullDim R := by
  obtain ⟨hnontriv, hdim0, hdim1⟩ := ringKrullDim_span_zero_one_zmod_two_prod_int
  exact ⟨ZMod 2 × ℤ, inferInstance, inferInstance, Ideal.span {((0 : ZMod 2), (1 : ℤ))}, hnontriv,
    by rw [hdim0, hdim1]; exact zero_lt_one⟩

/-- Failure of regularity and reducedness descent outside the Jacobson radical: for
`R = ZMod 4 × ZMod 2` and `I = Ideal.span {((1 : ZMod 4), (0 : ZMod 2))}`, `AdicCompletion I R` is
isomorphic to `ZMod 2`—hence nontrivial, reduced, and regular—whereas `ZMod 4 × ZMod 2` is neither
reduced nor regular. -/
theorem isRegularRing_span_one_zero_zmod_four_prod_zmod_two :
    let J : Ideal (ZMod 4 × ZMod 2) := Ideal.span {((1 : ZMod 4), (0 : ZMod 2))}
    Nontrivial (AdicCompletion J (ZMod 4 × ZMod 2)) ∧
      IsReduced (AdicCompletion J (ZMod 4 × ZMod 2)) ∧
      IsRegularRing (AdicCompletion J (ZMod 4 × ZMod 2)) ∧
      ¬ IsReduced (ZMod 4 × ZMod 2) ∧
      ¬ IsRegularRing (ZMod 4 × ZMod 2) := by
  intro J
  let e := prodSpanOneZeroRingEquiv (ZMod 4) (ZMod 2)
  have hreg : IsRegularRing (AdicCompletion J (ZMod 4 × ZMod 2)) :=
    IsRegularRing.of_ringEquiv e.symm
  have hnotRed : ¬ IsReduced (ZMod 4 × ZMod 2) := fun _ ↦ by
    have hnil : IsNilpotent ((2 : ZMod 4), (0 : ZMod 2)) := ⟨2, by decide⟩
    exact absurd (congrArg Prod.fst hnil.eq_zero) (by decide)
  exact ⟨e.toEquiv.nontrivial, TauCeti.IsRegularRing.isReduced, hreg, hnotRed,
    fun _ ↦ hnotRed TauCeti.IsRegularRing.isReduced⟩

/-- Existential sharpness witness for `AdicCompletion.isRegularRing_iff_of_le_jacobson` and
`AdicCompletion.isReduced_of_le_jacobson`: there exist a Noetherian commutative ring `R` and an
ideal `I : Ideal R` whose completion `AdicCompletion I R` is nontrivial, reduced, and regular while
`R` is neither reduced nor regular. -/
theorem exists_nontrivial_isRegularRing_and_not_isReduced :
    ∃ (R : Type) (_ : CommRing R) (_ : IsNoetherianRing R) (I : Ideal R),
      Nontrivial (AdicCompletion I R) ∧
        IsReduced (AdicCompletion I R) ∧
        IsRegularRing (AdicCompletion I R) ∧
        ¬ IsReduced R ∧
        ¬ IsRegularRing R :=
  let ⟨hn, hred, hreg, hnred, hnreg⟩ := isRegularRing_span_one_zero_zmod_four_prod_zmod_two
  ⟨ZMod 4 × ZMod 2, inferInstance, inferInstance, Ideal.span {((1 : ZMod 4), (0 : ZMod 2))},
    hn, hred, hreg, hnred, hnreg⟩

end SharpnessWitnesses

end AdicCompletion
