/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import PaperLib.NumberTheory.ClassFieldHecke.FunctionFieldIdelic
public import PaperLib.NumberTheory.FunctionField.HayesCharacter
public import TauCeti.FieldTheory.FunctionField.Place.RatFunc.Basic

import Mathlib.FieldTheory.RatFunc.Basic
import TauCeti.FieldTheory.FunctionField.Place.Completion.Basic
import TauCeti.FieldTheory.FunctionField.Place.Filtration
import TauCeti.FieldTheory.FunctionField.Place.RatFunc.Order
import TauCeti.FieldTheory.FunctionField.RiemannRoch.RatFunc
import TauCeti.RingTheory.ClassGroup.Basic

/-!
# Idelic Hecke Character Bridge for Polynomial Hayes Characters

This module constructs the canonical continuous finite-order idelic Hecke character
$\xi_\chi : \mathbb{A}_{F(X)}^\times \to^* \mathbb{T}$ associated to any complex Hayes character
$\chi \in \mathrm{HayesCharacter}(F, \mathbb{C}, \ell, M)$ ($M \neq 0$) over a finite field $F$,
formalized unconditionally under standard Lean axioms following D. R. Hayes, *Trans. Amer. Math.
Soc.* 117 (1965), 101–127, and A. Weil, *Basic Number Theory*, 3rd ed., Springer, 1974.

The construction factors $\chi$ into its short-interval component on
$(\mathcal{M}(F)/(\mathfrak{R}_\ell, 1))^\times$ and its Dirichlet component on
$(F[X]/(M))^\times$, builds a canonical principal-unit homomorphism
$U_\infty^{(1)} \to^* (\mathcal{M}(F)/(\mathfrak{R}_\ell, 1))^\times$ at the infinite place
$\infty$ of $F(X)$ vanishing on $U_\infty^{(\ell + 1)}$, and assembles the global character via
`TauCeti.FunctionField.idelicHeckeCharOfIdealData`.

## Main definitions

* `PaperLib.Polynomial.idelicHeckeCharOfHayes`: canonical idelic Hecke character on `RatFunc F`
  lifted from a complex Hayes character `χ : HayesCharacter F ℂ ℓ M` (`M ≠ 0`).

## Main results

* `PaperLib.Polynomial.isIdelicHeckeChar_idelicHeckeCharOfHayes`: continuity and triviality on
  principal ideles of `idelicHeckeCharOfHayes hM χ`.
* `PaperLib.Polynomial.finiteConductor_dvd_idelicHeckeCharOfHayes`: the finite conductor of
  `idelicHeckeCharOfHayes hM χ` divides `Ideal.span {M}`.
* `PaperLib.Polynomial.localConductorExp_infty_le_idelicHeckeCharOfHayes`: the local conductor
  exponent at `Place.infty F` is at most `ℓ + 1`.
* `PaperLib.Polynomial.heckePlaceValue_adicOfIrreducible_idelicHeckeCharOfHayes`: at every monic
  irreducible `P` not dividing `M`, the Hecke place value equals `χ.evalPoly P`.
* `PaperLib.Polynomial.not_isNormTwist_idelicHeckeCharOfHayes`: for `χ ≠ 1`, the lifted idelic
  character is not a norm twist.

## References

* D. R. Hayes, *The distribution of irreducibles in GF[q, x]*, Trans. Amer. Math. Soc. 117
  (1965), 101–127.
* A. Weil, *Basic Number Theory*, 3rd ed., Springer, 1974.
-/

open TauCeti TauCeti.FunctionField IsDedekindDomain Polynomial
open scoped BigOperators nonZeroDivisors WithZero ValuativeRel Polynomial

public section

namespace PaperLib.Polynomial

/-! ### 1. Factoring a Hayes Character into Short-Interval and Dirichlet Components -/

section HayesFactoring

private theorem isUnit_quotSpan_mk_iff {F : Type*} [Field F] {M g : F[X]} :
    IsUnit (Ideal.Quotient.mk (Ideal.span {M}) g) ↔ IsCoprime g M := by
  refine ⟨fun ⟨u, hu⟩ ↦ ?_, fun ⟨a, b, hab⟩ ↦ ?_⟩
  · obtain ⟨v, hv⟩ := Ideal.Quotient.mk_surjective (u⁻¹ : (F[X] ⧸ Ideal.span {M})ˣ).val
    have hmem : g * v - 1 ∈ Ideal.span {M} := by
      rw [← Ideal.Quotient.eq_zero_iff_mem, map_sub, map_mul, map_one, ← hu, hv, Units.mul_inv,
        sub_self]
    obtain ⟨q, hq⟩ := Ideal.mem_span_singleton.mp hmem
    exact ⟨v, -q, by
      calc v * g + -q * M = (g * v - 1) - M * q + 1 := by ring
        _ = 1 := by rw [hq]; ring⟩
  · refine isUnit_iff_exists_inv.mpr ⟨Ideal.Quotient.mk (Ideal.span {M}) a, ?_⟩
    have hz : Ideal.Quotient.mk (Ideal.span {M}) (b * M) = 0 :=
      Ideal.Quotient.eq_zero_iff_mem.mpr (Ideal.mem_span_singleton.mpr ⟨b, mul_comm _ _⟩)
    rw [← map_mul, mul_comm g a, ← add_zero (Ideal.Quotient.mk _ (a * g)), ← hz, ← map_add, hab,
      map_one]

private lemma nextToLeadingCoeff_one_of_pos {F : Type*} [Field F] {j : ℕ} (hj : 1 ≤ j) :
    nextToLeadingCoeff (1 : F[X]) j = 0 :=
  nextToLeadingCoeff_of_natDegree_lt (by rw [natDegree_one]; omega)

private lemma monicModHayesEquivProd_one {F : Type*} [Field F] (ℓ : ℕ) {M : F[X]} (hM : M ≠ 0) :
    monicModHayesEquivProd ℓ hM (1 : MonicModHayes F ℓ M) = (fun _ ↦ 0, 1) := by
  rw [← hayesQuotMk_mk_one ℓ M monic_one, monicModHayesEquivProd_apply_mk]
  exact Prod.ext (_root_.funext fun j ↦ nextToLeadingCoeff_one_of_pos (Nat.succ_pos j.val))
    (map_one (Ideal.Quotient.mk (Ideal.span {M})))

private lemma isUnit_monicModHayesEquivProd_symm_iff {F : Type*} [Field F] (ℓ : ℕ) {M : F[X]}
    (hM : M ≠ 0) (v : Fin ℓ → F) (x : F[X] ⧸ Ideal.span {M}) :
    IsUnit ((monicModHayesEquivProd ℓ hM).symm (v, x)) ↔ IsUnit x := by
  obtain ⟨f, hf⟩ := hayesQuotMk_surjective ℓ M ((monicModHayesEquivProd ℓ hM).symm (v, x))
  have hprod : monicModHayesEquivProd ℓ hM (hayesQuotMk ℓ M f) = (v, x) := by
    rw [hf, Equiv.apply_symm_apply]
  rw [monicModHayesEquivProd_apply_mk] at hprod
  rw [← hf, isUnit_hayesQuotMk_iff ℓ hM f, ← isUnit_quotSpan_mk_iff, (Prod.mk.inj hprod).2]

private lemma monicModHayesEquivProd_mul_eq {F : Type*} [Field F] (ℓ : ℕ) {M : F[X]} (hM : M ≠ 0)
    {a b : MonicModHayes F ℓ M} {p₁ p₂ : F[X]} (hp₁ : p₁.Monic) (hp₂ : p₂.Monic)
    {x₁ x₂ : F[X] ⧸ Ideal.span {M}}
    (ha : monicModHayesEquivProd ℓ hM a = (fun j : Fin ℓ ↦ nextToLeadingCoeff p₁ (j.val + 1), x₁))
    (hb : monicModHayesEquivProd ℓ hM b = (fun j : Fin ℓ ↦ nextToLeadingCoeff p₂ (j.val + 1), x₂)) :
    monicModHayesEquivProd ℓ hM (a * b) =
      (fun j : Fin ℓ ↦ nextToLeadingCoeff (p₁ * p₂) (j.val + 1), x₁ * x₂) := by
  obtain ⟨f₁, rfl⟩ := hayesQuotMk_surjective ℓ M a
  obtain ⟨f₂, rfl⟩ := hayesQuotMk_surjective ℓ M b
  rw [monicModHayesEquivProd_apply_mk] at ha hb
  have h1 : ∀ j, 1 ≤ j → j ≤ ℓ → nextToLeadingCoeff f₁.val j = nextToLeadingCoeff p₁ j :=
    fun j hj₁ hj₂ ↦ by
      simpa [Nat.sub_add_cancel hj₁] using congrFun (Prod.mk.inj ha).1 ⟨j - 1, by omega⟩
  have h2 : ∀ j, 1 ≤ j → j ≤ ℓ → nextToLeadingCoeff f₂.val j = nextToLeadingCoeff p₂ j :=
    fun j hj₁ hj₂ ↦ by
      simpa [Nat.sub_add_cancel hj₁] using congrFun (Prod.mk.inj hb).1 ⟨j - 1, by omega⟩
  rw [← map_mul, monicModHayesEquivProd_apply_mk]
  refine Prod.ext (_root_.funext fun j ↦ ?_) ?_
  · exact nextToLeadingCoeff_mul_congr f₁.property hp₁ f₂.property hp₂ h1 h2
      (Nat.succ_le_of_lt j.isLt)
  · change Ideal.Quotient.mk (Ideal.span {M}) (f₁.val * f₂.val) = x₁ * x₂
    rw [map_mul, (Prod.mk.inj ha).2, (Prod.mk.inj hb).2]

private noncomputable def hayesInfUnitHom {F : Type*} [Field F] (ℓ : ℕ) {M : F[X]} (hM : M ≠ 0) :
    (MonicModHayes F ℓ 1)ˣ →* (MonicModHayes F ℓ M)ˣ where
  toFun c₁ :=
    ((isUnit_monicModHayesEquivProd_symm_iff ℓ hM
      (monicModHayesEquivProd ℓ one_ne_zero (c₁ : MonicModHayes F ℓ 1)).1 1).mpr isUnit_one).unit
  map_one' := by
    apply Units.ext; apply (monicModHayesEquivProd ℓ hM).injective
    simp only [Units.val_one, IsUnit.unit_spec, Equiv.apply_symm_apply, monicModHayesEquivProd_one]
  map_mul' c₁ c₂ := by
    apply Units.ext; apply (monicModHayesEquivProd ℓ hM).injective
    obtain ⟨f₁, hf₁⟩ := hayesQuotMk_surjective ℓ 1 (c₁ : MonicModHayes F ℓ 1)
    obtain ⟨f₂, hf₂⟩ := hayesQuotMk_surjective ℓ 1 (c₂ : MonicModHayes F ℓ 1)
    have hprod : (c₁ * c₂ : (MonicModHayes F ℓ 1)ˣ).val = hayesQuotMk ℓ 1 (f₁ * f₂) := by
      rw [Units.val_mul, ← hf₁, ← hf₂, map_mul]
    have ha : monicModHayesEquivProd ℓ hM ((isUnit_monicModHayesEquivProd_symm_iff ℓ hM
        (monicModHayesEquivProd ℓ one_ne_zero (c₁ : MonicModHayes F ℓ 1)).1 1).mpr
        isUnit_one).unit.val = (fun j : Fin ℓ ↦ nextToLeadingCoeff f₁.val (j.val + 1), 1) := by
      rw [IsUnit.unit_spec, Equiv.apply_symm_apply, ← hf₁, monicModHayesEquivProd_apply_mk]
    have hb : monicModHayesEquivProd ℓ hM ((isUnit_monicModHayesEquivProd_symm_iff ℓ hM
        (monicModHayesEquivProd ℓ one_ne_zero (c₂ : MonicModHayes F ℓ 1)).1 1).mpr
        isUnit_one).unit.val = (fun j : Fin ℓ ↦ nextToLeadingCoeff f₂.val (j.val + 1), 1) := by
      rw [IsUnit.unit_spec, Equiv.apply_symm_apply, ← hf₂, monicModHayesEquivProd_apply_mk]
    rw [IsUnit.unit_spec, Equiv.apply_symm_apply, hprod, monicModHayesEquivProd_apply_mk,
      Units.val_mul, monicModHayesEquivProd_mul_eq ℓ hM f₁.property f₂.property ha hb, mul_one]; rfl

private noncomputable def hayesDirUnitHom {F : Type*} [Field F] (ℓ : ℕ) {M : F[X]} (hM : M ≠ 0) :
    (F[X] ⧸ Ideal.span {M})ˣ →* (MonicModHayes F ℓ M)ˣ where
  toFun u :=
    ((isUnit_monicModHayesEquivProd_symm_iff ℓ hM (fun _ ↦ 0)
      (u : F[X] ⧸ Ideal.span {M})).mpr u.isUnit).unit
  map_one' := by
    apply Units.ext; apply (monicModHayesEquivProd ℓ hM).injective
    simp only [Units.val_one, IsUnit.unit_spec, Equiv.apply_symm_apply, monicModHayesEquivProd_one]
  map_mul' u₁ u₂ := by
    apply Units.ext; apply (monicModHayesEquivProd ℓ hM).injective
    have h0 : (fun _ : Fin ℓ ↦ (0 : F)) =
        fun j : Fin ℓ ↦ nextToLeadingCoeff (1 : F[X]) (j.val + 1) :=
      _root_.funext fun j ↦ (nextToLeadingCoeff_one_of_pos (Nat.succ_pos j.val)).symm
    have ha : monicModHayesEquivProd ℓ hM ((isUnit_monicModHayesEquivProd_symm_iff ℓ hM (fun _ ↦ 0)
        (u₁ : F[X] ⧸ Ideal.span {M})).mpr u₁.isUnit).unit.val =
        (fun j : Fin ℓ ↦ nextToLeadingCoeff (1 : F[X]) (j.val +
          1), (u₁ : F[X] ⧸ Ideal.span {M})) := by
      rw [IsUnit.unit_spec, Equiv.apply_symm_apply, h0]
    have hb : monicModHayesEquivProd ℓ hM ((isUnit_monicModHayesEquivProd_symm_iff ℓ hM (fun _ ↦ 0)
        (u₂ : F[X] ⧸ Ideal.span {M})).mpr u₂.isUnit).unit.val =
        (fun j : Fin ℓ ↦ nextToLeadingCoeff (1 : F[X]) (j.val +
          1), (u₂ : F[X] ⧸ Ideal.span {M})) := by
      rw [IsUnit.unit_spec, Equiv.apply_symm_apply, h0]
    rw [IsUnit.unit_spec, Equiv.apply_symm_apply, Units.val_mul, Units.val_mul,
      monicModHayesEquivProd_mul_eq ℓ hM monic_one monic_one ha hb, mul_one, ← h0]

private lemma hayesInfUnitHom_mul_hayesDirUnitHom_of_monic {F : Type*} [Field F] (ℓ : ℕ)
    {M : F[X]} (hM : M ≠ 0) {g : F[X]} (hg : g.Monic) (hcop : IsCoprime g M) :
    hayesInfUnitHom ℓ hM (isUnit_monicModHayes_one ℓ (hayesQuotMk ℓ 1 ⟨g, hg⟩)).unit *
        hayesDirUnitHom ℓ hM (isUnit_quotSpan_mk_iff.mpr hcop).unit =
      ((isUnit_hayesQuotMk_iff ℓ hM ⟨g, hg⟩).mpr hcop).unit := by
  apply Units.ext; apply (monicModHayesEquivProd ℓ hM).injective
  have h0 : (fun _ : Fin ℓ ↦ (0 : F)) = fun j : Fin ℓ ↦ nextToLeadingCoeff (1 : F[X]) (j.val + 1) :=
    _root_.funext fun j ↦ (nextToLeadingCoeff_one_of_pos (Nat.succ_pos j.val)).symm
  have ha : monicModHayesEquivProd ℓ hM
      (hayesInfUnitHom ℓ hM (isUnit_monicModHayes_one ℓ (hayesQuotMk ℓ 1 ⟨g, hg⟩)).unit).val =
      (fun j : Fin ℓ ↦ nextToLeadingCoeff g (j.val + 1), 1) := by
    dsimp only [hayesInfUnitHom]
    rw [MonoidHom.coe_mk, OneHom.coe_mk, IsUnit.unit_spec, Equiv.apply_symm_apply,
      IsUnit.unit_spec, monicModHayesEquivProd_apply_mk]
  have hb : monicModHayesEquivProd ℓ hM
      (hayesDirUnitHom ℓ hM (isUnit_quotSpan_mk_iff.mpr hcop).unit).val =
      (fun j : Fin ℓ ↦ nextToLeadingCoeff (1 : F[X]) (j.val + 1),
        Ideal.Quotient.mk (Ideal.span {M}) g) := by
    have hbu : (hayesDirUnitHom ℓ hM (isUnit_quotSpan_mk_iff.mpr hcop).unit).val =
        (monicModHayesEquivProd ℓ hM).symm
          (fun _ ↦ 0, ((isUnit_quotSpan_mk_iff.mpr hcop).unit : F[X] ⧸ Ideal.span {M})) :=
      IsUnit.unit_spec _
    rw [hbu, Equiv.apply_symm_apply, IsUnit.unit_spec, h0]
  rw [Units.val_mul, monicModHayesEquivProd_mul_eq ℓ hM hg monic_one ha hb, mul_one, one_mul,
    IsUnit.unit_spec, monicModHayesEquivProd_apply_mk]

private noncomputable def hayesToCircleUnitHom {F : Type*} [Field F] [Finite F] {ℓ : ℕ}
    {M : F[X]} (hM : M ≠ 0) (χ : HayesCharacter F ℂ ℓ M) :
    (MonicModHayes F ℓ M)ˣ →* Circle where
  toFun u :=
    have _ : Finite (MonicModHayes F ℓ M)ˣ := finite_monicModHayes_units ℓ hM
    ⟨χ (u : MonicModHayes F ℓ M), mem_sphere_zero_iff_norm.mpr (MulChar.norm_apply_unit χ u)⟩
  map_one' := Subtype.ext (by simp)
  map_mul' u v := Subtype.ext (by
    change χ ((u : MonicModHayes F ℓ M) * (v : MonicModHayes F ℓ M)) =
      χ (u : MonicModHayes F ℓ M) * χ (v : MonicModHayes F ℓ M)
    rw [map_mul])

private noncomputable def hayesInfCircleChar {F : Type*} [Field F] [Finite F] {ℓ : ℕ}
    {M : F[X]} (hM : M ≠ 0) (χ : HayesCharacter F ℂ ℓ M) :
    (MonicModHayes F ℓ 1)ˣ →* Circle :=
  (hayesToCircleUnitHom hM χ).comp (hayesInfUnitHom ℓ hM)

private noncomputable def hayesDirCircleChar {F : Type*} [Field F] [Finite F] {ℓ : ℕ}
    {M : F[X]} (hM : M ≠ 0) (χ : HayesCharacter F ℂ ℓ M) :
    (F[X] ⧸ Ideal.span {M})ˣ →* Circle :=
  (hayesToCircleUnitHom hM χ).comp (hayesDirUnitHom ℓ hM)

private lemma coe_hayesInfCircleChar_mul_hayesDirCircleChar {F : Type*} [Field F] [Finite F]
    {ℓ : ℕ} {M : F[X]} (hM : M ≠ 0) (χ : HayesCharacter F ℂ ℓ M) {g : F[X]} (hg : g.Monic)
    (hcop : IsCoprime g M) :
    ((hayesInfCircleChar hM χ (isUnit_monicModHayes_one ℓ (hayesQuotMk ℓ 1 ⟨g, hg⟩)).unit *
        hayesDirCircleChar hM χ (isUnit_quotSpan_mk_iff.mpr hcop).unit : Circle) : ℂ) =
      χ.evalPoly g := by
  dsimp only [hayesInfCircleChar, hayesDirCircleChar]
  rw [MonoidHom.comp_apply, MonoidHom.comp_apply, ← map_mul,
    hayesInfUnitHom_mul_hayesDirUnitHom_of_monic ℓ hM hg hcop]
  change χ (((isUnit_hayesQuotMk_iff ℓ hM ⟨g, hg⟩).mpr hcop).unit : MonicModHayes F ℓ M) = _
  rw [IsUnit.unit_spec, HayesCharacter.evalPoly_of_monic χ hg]

end HayesFactoring

/-! ### 2. Principal 1-Units at Infinity to `(MonicModHayes F ℓ 1)ˣ` -/

section PrincipalUnitToHayes

private noncomputable def ϖInfty (F : Type*) [Field F] : (Place.infty F).Completionˣ :=
  Units.map (Place.infty F).completionEmbedding.toMonoidHom
    (Units.mk0 (RatFunc.X : RatFunc F) RatFunc.X_ne_zero)⁻¹

private lemma ord_ϖInfty (F : Type*) [Field F] :
    (Place.infty F).completionPlace.ord (ϖInfty F : (Place.infty F).Completion) = 1 := by
  change (Place.infty F).completionPlace.ord
    ((Place.infty F).completionEmbedding ((RatFunc.X : RatFunc F)⁻¹)) = 1
  rw [(Place.infty F).ord_completionEmbedding, Place.ord_infty, RatFunc.intDegree_inv,
    RatFunc.intDegree_X]
  omega

private lemma exists_monic_eq_deg_of_sub_one_mem_filtration_one {F : Type*} [Field F]
    {y : RatFunc F} (hy : y - 1 ∈ (Place.infty F).filtration 1) :
    ∃ p q : F[X], p.Monic ∧ q.Monic ∧ p.natDegree = q.natDegree ∧
      y = algebraMap F[X] (RatFunc F) p / algebraMap F[X] (RatFunc F) q := by
  let Pinf := Place.infty F
  let p := y.num; let q := y.denom
  have hq : q.Monic := RatFunc.monic_denom y
  have hq0 : algebraMap F[X] (RatFunc F) q ≠ 0 := RatFunc.algebraMap_ne_zero hq.ne_zero
  have hy_eq : algebraMap F[X] (RatFunc F) p / algebraMap F[X] (RatFunc F) q = y :=
    RatFunc.num_div_denom y
  have hsub : algebraMap F[X] (RatFunc F) (p - q) / algebraMap F[X] (RatFunc F) q ∈
      Pinf.filtration 1 := by
    rw [map_sub, sub_div, div_self hq0, hy_eq]; exact hy
  rcases eq_or_ne (p - q) 0 with hpq0 | hpq0
  · have hpq : p = q := sub_eq_zero.mp hpq0
    exact ⟨p, q, hpq ▸ hq, hq, by rw [hpq], hy_eq.symm⟩
  · have hord := (Pinf.mem_filtration_iff_le_ord
      (div_ne_zero (RatFunc.algebraMap_ne_zero hpq0) hq0)).mp hsub
    rw [Pinf.ord_div (RatFunc.algebraMap_ne_zero hpq0) hq0, Place.ord_infty, Place.ord_infty,
      RatFunc.intDegree_polynomial, RatFunc.intDegree_polynomial] at hord
    have hlt : (p - q).natDegree < q.natDegree := by omega
    have hdeg_lt : (p - q).degree < q.degree := by
      rw [degree_eq_natDegree hpq0, degree_eq_natDegree hq.ne_zero]; exact Nat.cast_lt.mpr hlt
    have hp_eq : p = q + (p - q) := (add_sub_cancel q p).symm
    exact ⟨p, q, hp_eq ▸ hq.add_of_left hdeg_lt, hq,
      by rw [hp_eq, natDegree_add_eq_left_of_natDegree_lt hlt], hy_eq.symm⟩

private lemma exists_monic_approx_of_mem_unitFiltration_one {F : Type*} [Field F]
    [IsNonarchimedeanLocalField (Place.infty F).Completion] (ℓ : ℕ)
    (u : unitFiltration (Place.infty F).Completion 1) :
    ∃ p q : F[X], p.Monic ∧ q.Monic ∧ p.natDegree = q.natDegree ∧
      ((u : (Place.infty F).Completionˣ) : (Place.infty F).Completion) -
        (Place.infty F).completionEmbedding
          (algebraMap F[X] (RatFunc F) p / algebraMap F[X] (RatFunc F) q) ∈
        (Place.infty F).completionPlace.filtration ((ℓ + 1 : ℕ) : ℤ) := by
  let Pinf := Place.infty F
  obtain ⟨y, hy⟩ := Pinf.exists_sub_completionEmbedding_mem_filtration
    ((u : Pinf.Completionˣ) : Pinf.Completion) ((ℓ + 1 : ℕ) : ℤ)
  have hu1 : ((u : Pinf.Completionˣ) : Pinf.Completion) - 1 ∈ Pinf.completionPlace.filtration 1 :=
    (mem_unitFiltration_completion_iff_sub_one_mem_filtration_of_ne_zero Pinf one_ne_zero).mp
        u.property
  have hy1 : ((u : Pinf.Completionˣ) : Pinf.Completion) - Pinf.completionEmbedding y ∈
      Pinf.completionPlace.filtration 1 :=
    Pinf.completionPlace.filtration_antitone (by omega : (1 : ℤ) ≤ ((ℓ + 1 : ℕ) : ℤ)) hy
  have hy_sub_one : y - 1 ∈ Pinf.filtration 1 := by
    rw [← Pinf.completionEmbedding_mem_filtration_iff, map_sub, map_one]
    set a : Pinf.Completion := ((u : Pinf.Completionˣ) : Pinf.Completion)
    set b : Pinf.Completion := Pinf.completionEmbedding y
    rw [show b - 1 = (a - 1) - (a - b) by ring]
    exact (Pinf.completionPlace.filtration 1).sub_mem hu1 hy1
  obtain ⟨p, q, hp, hq, hdeg, rfl⟩ := exists_monic_eq_deg_of_sub_one_mem_filtration_one hy_sub_one
  exact ⟨p, q, hp, hq, hdeg, hy⟩

private lemma hayes_div_eq_of_sub_mem_filtration {F : Type*} [Field F] (ℓ : ℕ)
    {p₁ q₁ p₂ q₂ : F[X]} (hp₁ : p₁.Monic) (hq₁ : q₁.Monic) (hp₂ : p₂.Monic) (hq₂ : q₂.Monic)
    (hd₁ : p₁.natDegree = q₁.natDegree) (hd₂ : p₂.natDegree = q₂.natDegree)
    (hdiff : algebraMap F[X] (RatFunc F) p₁ / algebraMap F[X] (RatFunc F) q₁ -
        algebraMap F[X] (RatFunc F) p₂ / algebraMap F[X] (RatFunc F) q₂ ∈
      (Place.infty F).filtration ((ℓ + 1 : ℕ) : ℤ)) :
    (isUnit_monicModHayes_one ℓ (hayesQuotMk ℓ 1 ⟨p₁, hp₁⟩)).unit *
        ((isUnit_monicModHayes_one ℓ (hayesQuotMk ℓ 1 ⟨q₁, hq₁⟩)).unit)⁻¹ =
      (isUnit_monicModHayes_one ℓ (hayesQuotMk ℓ 1 ⟨p₂, hp₂⟩)).unit *
        ((isUnit_monicModHayes_one ℓ (hayesQuotMk ℓ 1 ⟨q₂, hq₂⟩)).unit)⁻¹ := by
  let Pinf := Place.infty F
  have hq10 := RatFunc.algebraMap_ne_zero hq₁.ne_zero
  have hq20 := RatFunc.algebraMap_ne_zero hq₂.ne_zero
  have hq12_alg := RatFunc.algebraMap_ne_zero (hq₁.mul hq₂).ne_zero
  set f : F[X] := p₁ * q₂; set g : F[X] := p₂ * q₁
  have hf : f.Monic := hp₁.mul hq₂; have hg : g.Monic := hp₂.mul hq₁
  have hDf : f.natDegree = (q₁ * q₂).natDegree := by
    rw [natDegree_mul hp₁.ne_zero hq₂.ne_zero, natDegree_mul hq₁.ne_zero hq₂.ne_zero, hd₁]
  have hDg : g.natDegree = (q₁ * q₂).natDegree := by
    rw [natDegree_mul hp₂.ne_zero hq₁.ne_zero, natDegree_mul hq₁.ne_zero hq₂.ne_zero, hd₂,
      add_comm]
  have hfg_filt : algebraMap F[X] (RatFunc F) (f - g) / algebraMap F[X] (RatFunc F) (q₁ * q₂) ∈
      Pinf.filtration ((ℓ + 1 : ℕ) : ℤ) := by
    have hfrac : algebraMap F[X] (RatFunc F) p₁ / algebraMap F[X] (RatFunc F) q₁ -
        algebraMap F[X] (RatFunc F) p₂ / algebraMap F[X] (RatFunc F) q₂ =
        algebraMap F[X] (RatFunc F) (f - g) / algebraMap F[X] (RatFunc F) (q₁ * q₂) := by
      rw [div_sub_div _ _ hq10 hq20, mul_comm (algebraMap F[X] (RatFunc F) q₁),
        ← map_mul, ← map_mul, ← map_sub, ← map_mul]
    exact hfrac ▸ hdiff
  have hrel : hayesRel ℓ 1 ⟨f, hf⟩ ⟨g, hg⟩ := by
    rw [hayesRel_iff]
    refine ⟨one_dvd _, fun j hj₁ hj₂ ↦ ?_⟩
    change nextToLeadingCoeff f j = nextToLeadingCoeff g j
    rcases eq_or_ne (f - g) 0 with h0 | h0
    · rw [sub_eq_zero.mp h0]
    · have hord := (Pinf.mem_filtration_iff_le_ord
        (div_ne_zero (RatFunc.algebraMap_ne_zero h0) hq12_alg)).mp hfg_filt
      rw [Pinf.ord_div (RatFunc.algebraMap_ne_zero h0) hq12_alg, Place.ord_infty, Place.ord_infty,
        RatFunc.intDegree_polynomial, RatFunc.intDegree_polynomial] at hord
      have hle_deg : j ≤ (q₁ * q₂).natDegree := by omega
      rw [nextToLeadingCoeff_of_le_natDegree (hDf ▸ hle_deg),
        nextToLeadingCoeff_of_le_natDegree (hDg ▸ hle_deg), hDf, hDg]
      have hcoeff0 : (f - g).coeff ((q₁ * q₂).natDegree - j) = 0 :=
        coeff_eq_zero_of_natDegree_lt (by omega)
      exact sub_eq_zero.mp (by rwa [coeff_sub] at hcoeff0)
  have hu_eq :
      (isUnit_monicModHayes_one ℓ (hayesQuotMk ℓ 1 ⟨p₁, hp₁⟩)).unit *
        (isUnit_monicModHayes_one ℓ (hayesQuotMk ℓ 1 ⟨q₂, hq₂⟩)).unit =
      (isUnit_monicModHayes_one ℓ (hayesQuotMk ℓ 1 ⟨p₂, hp₂⟩)).unit *
        (isUnit_monicModHayes_one ℓ (hayesQuotMk ℓ 1 ⟨q₁, hq₁⟩)).unit := by
    apply Units.ext
    have h := hayesQuotMk_eq_iff.mpr hrel
    change hayesQuotMk ℓ 1 (⟨p₁, hp₁⟩ * ⟨q₂, hq₂⟩) = hayesQuotMk ℓ 1 (⟨p₂, hp₂⟩ * ⟨q₁, hq₁⟩) at h
    simpa only [Units.val_mul, IsUnit.unit_spec, map_mul] using h
  rw [mul_inv_eq_iff_eq_mul, mul_assoc, mul_comm _ ((isUnit_monicModHayes_one ℓ _).unit),
    ← mul_assoc, eq_mul_inv_iff_mul_eq]
  exact hu_eq

private noncomputable def principalUnitToHayesFun {F : Type*} [Field F]
    [IsNonarchimedeanLocalField (Place.infty F).Completion] (ℓ : ℕ)
    (u : unitFiltration (Place.infty F).Completion 1) : (MonicModHayes F ℓ 1)ˣ :=
  let h := exists_monic_approx_of_mem_unitFiltration_one ℓ u
  (isUnit_monicModHayes_one ℓ (hayesQuotMk ℓ 1 ⟨h.choose, h.choose_spec.choose_spec.1⟩)).unit *
    ((isUnit_monicModHayes_one ℓ
      (hayesQuotMk ℓ 1 ⟨h.choose_spec.choose, h.choose_spec.choose_spec.2.1⟩)).unit)⁻¹

private lemma principalUnitToHayesFun_eq_of_approx {F : Type*} [Field F]
    [IsNonarchimedeanLocalField (Place.infty F).Completion] (ℓ : ℕ)
    (u : unitFiltration (Place.infty F).Completion 1) {p q : F[X]} (hp : p.Monic) (hq : q.Monic)
    (hdeg : p.natDegree = q.natDegree)
    (happrox : ((u : (Place.infty F).Completionˣ) : (Place.infty F).Completion) -
        (Place.infty F).completionEmbedding
          (algebraMap F[X] (RatFunc F) p / algebraMap F[X] (RatFunc F) q) ∈
      (Place.infty F).completionPlace.filtration ((ℓ + 1 : ℕ) : ℤ)) :
    principalUnitToHayesFun ℓ u =
      (isUnit_monicModHayes_one ℓ (hayesQuotMk ℓ 1 ⟨p, hp⟩)).unit *
        ((isUnit_monicModHayes_one ℓ (hayesQuotMk ℓ 1 ⟨q, hq⟩)).unit)⁻¹ := by
  let Pinf := Place.infty F
  let h := exists_monic_approx_of_mem_unitFiltration_one ℓ u
  have hdiff : algebraMap F[X] (RatFunc F) h.choose /
        algebraMap F[X] (RatFunc F) h.choose_spec.choose -
      algebraMap F[X] (RatFunc F) p / algebraMap F[X] (RatFunc F) q ∈
      Pinf.filtration ((ℓ + 1 : ℕ) : ℤ) := by
    rw [← Pinf.completionEmbedding_mem_filtration_iff, map_sub]
    set x : Pinf.Completion := ((u : Pinf.Completionˣ) : Pinf.Completion)
    set y₀ : Pinf.Completion := Pinf.completionEmbedding
      (algebraMap F[X] (RatFunc F) h.choose / algebraMap F[X] (RatFunc F) h.choose_spec.choose)
    set y : Pinf.Completion := Pinf.completionEmbedding
      (algebraMap F[X] (RatFunc F) p / algebraMap F[X] (RatFunc F) q)
    rw [show y₀ - y = (x - y) - (x - y₀) by ring]
    exact (Pinf.completionPlace.filtration ((ℓ + 1 : ℕ) : ℤ)).sub_mem happrox
      h.choose_spec.choose_spec.2.2.2
  exact hayes_div_eq_of_sub_mem_filtration ℓ h.choose_spec.choose_spec.1
    h.choose_spec.choose_spec.2.1 hp hq h.choose_spec.choose_spec.2.2.1 hdeg hdiff

private noncomputable def principalUnitToHayes {F : Type*} [Field F]
    [IsNonarchimedeanLocalField (Place.infty F).Completion] (ℓ : ℕ) :
    unitFiltration (Place.infty F).Completion 1 →* (MonicModHayes F ℓ 1)ˣ where
  toFun := principalUnitToHayesFun ℓ
  map_one' := by
    have happrox : ((1 : (Place.infty F).Completionˣ) : (Place.infty F).Completion) -
        (Place.infty F).completionEmbedding
          (algebraMap F[X] (RatFunc F) 1 / algebraMap F[X] (RatFunc F) 1) ∈
        (Place.infty F).completionPlace.filtration ((ℓ + 1 : ℕ) : ℤ) := by simp
    rw [principalUnitToHayesFun_eq_of_approx ℓ 1 monic_one monic_one rfl happrox, mul_inv_cancel]
  map_mul' u₁ u₂ := by
    let Pinf := Place.infty F
    obtain ⟨p₁, q₁, hp₁, hq₁, hd₁, ha₁⟩ := exists_monic_approx_of_mem_unitFiltration_one ℓ u₁
    obtain ⟨p₂, q₂, hp₂, hq₂, hd₂, ha₂⟩ := exists_monic_approx_of_mem_unitFiltration_one ℓ u₂
    have hu1_filt0 : ((u₁ : Pinf.Completionˣ) : Pinf.Completion) ∈
        Pinf.completionPlace.filtration 0 := by
      have hord := (mem_unitFiltration_zero_completion_iff_ord_eq_zero Pinf).mp
        (unitFiltration_antitone (Nat.zero_le 1) u₁.property)
      rw [← hord]; exact Pinf.completionPlace.mem_filtration_ord _
    have hy2_filt0 : Pinf.completionEmbedding
        (algebraMap F[X] (RatFunc F) p₂ / algebraMap F[X] (RatFunc F) q₂) ∈
        Pinf.completionPlace.filtration 0 := by
      rw [Pinf.completionEmbedding_mem_filtration_iff]
      have hne := div_ne_zero (RatFunc.algebraMap_ne_zero hp₂.ne_zero)
        (RatFunc.algebraMap_ne_zero hq₂.ne_zero)
      rw [Pinf.mem_filtration_iff_le_ord hne, Pinf.ord_div (RatFunc.algebraMap_ne_zero hp₂.ne_zero)
        (RatFunc.algebraMap_ne_zero hq₂.ne_zero), Place.ord_infty, Place.ord_infty,
        RatFunc.intDegree_polynomial, RatFunc.intDegree_polynomial, hd₂]
      omega
    have ha12 : ((u₁ * u₂ : Pinf.Completionˣ) : Pinf.Completion) -
        Pinf.completionEmbedding
          (algebraMap F[X] (RatFunc F) (p₁ * p₂) / algebraMap F[X] (RatFunc F) (q₁ * q₂)) ∈
        Pinf.completionPlace.filtration ((ℓ + 1 : ℕ) : ℤ) := by
      set x₁ : Pinf.Completion := ((u₁ : Pinf.Completionˣ) : Pinf.Completion)
      set x₂ : Pinf.Completion := ((u₂ : Pinf.Completionˣ) : Pinf.Completion)
      set y₁ : Pinf.Completion := Pinf.completionEmbedding
        (algebraMap F[X] (RatFunc F) p₁ / algebraMap F[X] (RatFunc F) q₁)
      set y₂ : Pinf.Completion := Pinf.completionEmbedding
        (algebraMap F[X] (RatFunc F) p₂ / algebraMap F[X] (RatFunc F) q₂)
      have hmul_emb : Pinf.completionEmbedding
          (algebraMap F[X] (RatFunc F) (p₁ * p₂) / algebraMap F[X] (RatFunc F) (q₁ * q₂)) =
          y₁ * y₂ := by
        dsimp only [y₁, y₂]; rw [map_mul, map_mul, mul_div_mul_comm, map_mul]
      have hcoe_mul : ((u₁ * u₂ : Pinf.Completionˣ) : Pinf.Completion) = x₁ * x₂ := rfl
      rw [hcoe_mul, hmul_emb, show x₁ * x₂ - y₁ * y₂ = x₁ * (x₂ - y₂) + (x₁ - y₁) * y₂ by ring]
      have h1 := Pinf.completionPlace.mul_mem_filtration hu1_filt0 ha₂
      have h2 := Pinf.completionPlace.mul_mem_filtration ha₁ hy2_filt0
      rw [zero_add] at h1; rw [add_zero] at h2
      exact (Pinf.completionPlace.filtration ((ℓ + 1 : ℕ) : ℤ)).add_mem h1 h2
    have hd12 : (p₁ * p₂).natDegree = (q₁ * q₂).natDegree := by
      rw [natDegree_mul hp₁.ne_zero hp₂.ne_zero, natDegree_mul hq₁.ne_zero hq₂.ne_zero, hd₁, hd₂]
    rw [principalUnitToHayesFun_eq_of_approx ℓ (u₁ * u₂) (hp₁.mul hp₂) (hq₁.mul hq₂) hd12 ha12,
      principalUnitToHayesFun_eq_of_approx ℓ u₁ hp₁ hq₁ hd₁ ha₁,
      principalUnitToHayesFun_eq_of_approx ℓ u₂ hp₂ hq₂ hd₂ ha₂]
    have hmul_p : (isUnit_monicModHayes_one ℓ (hayesQuotMk ℓ 1 ⟨p₁ * p₂, hp₁.mul hp₂⟩)).unit =
        (isUnit_monicModHayes_one ℓ (hayesQuotMk ℓ 1 ⟨p₁, hp₁⟩)).unit *
          (isUnit_monicModHayes_one ℓ (hayesQuotMk ℓ 1 ⟨p₂, hp₂⟩)).unit :=
      Units.ext (by change hayesQuotMk ℓ 1 (⟨p₁, hp₁⟩ * ⟨p₂, hp₂⟩) = _; rw [map_mul]; rfl)
    have hmul_q : (isUnit_monicModHayes_one ℓ (hayesQuotMk ℓ 1 ⟨q₁ * q₂, hq₁.mul hq₂⟩)).unit =
        (isUnit_monicModHayes_one ℓ (hayesQuotMk ℓ 1 ⟨q₁, hq₁⟩)).unit *
          (isUnit_monicModHayes_one ℓ (hayesQuotMk ℓ 1 ⟨q₂, hq₂⟩)).unit :=
      Units.ext (by change hayesQuotMk ℓ 1 (⟨q₁, hq₁⟩ * ⟨q₂, hq₂⟩) = _; rw [map_mul]; rfl)
    rw [hmul_p, hmul_q, mul_inv]
    exact mul_mul_mul_comm _ _ _ _

private lemma principalUnitToHayes_eq_one_of_mem_unitFiltration {F : Type*} [Field F]
    [IsNonarchimedeanLocalField (Place.infty F).Completion] (ℓ : ℕ)
    (u : unitFiltration (Place.infty F).Completion 1)
    (hu : (u : (Place.infty F).Completionˣ) ∈ unitFiltration (Place.infty F).Completion (ℓ + 1)) :
    principalUnitToHayes ℓ u = 1 := by
  have happrox : ((u : (Place.infty F).Completionˣ) : (Place.infty F).Completion) -
      (Place.infty F).completionEmbedding
        (algebraMap F[X] (RatFunc F) 1 / algebraMap F[X] (RatFunc F) 1) ∈
      (Place.infty F).completionPlace.filtration ((ℓ + 1 : ℕ) : ℤ) := by
    rw [map_one, div_one, map_one]
    exact (mem_unitFiltration_completion_iff_sub_one_mem_filtration_of_ne_zero (Place.infty F)
      (Nat.succ_ne_zero ℓ)).mp hu
  change principalUnitToHayesFun ℓ u = 1
  rw [principalUnitToHayesFun_eq_of_approx ℓ u monic_one monic_one rfl happrox, mul_inv_cancel]

private lemma hayesQuotMk_X_pow_eq_one {F : Type*} [Field F] (ℓ d : ℕ) :
    hayesQuotMk ℓ (1 : F[X]) ⟨X ^ d, monic_X_pow d⟩ = 1 := by
  rw [← hayesQuotMk_mk_one ℓ 1 monic_one, hayesQuotMk_eq_iff, hayesRel_iff]
  refine ⟨one_dvd _, fun j hj₁ _ ↦ ?_⟩
  rw [nextToLeadingCoeff_one_of_pos hj₁, nextToLeadingCoeff_def, natDegree_X_pow]
  split_ifs with hjd
  · rw [coeff_X_pow, ite_eq_right_iff.mpr (by omega)]
  · rfl

private noncomputable def ratFuncUnitOfPoly {F : Type*} [Field F] {g : F[X]} (hg : g ≠ 0) :
    (RatFunc F)ˣ :=
  Units.mk0 (algebraMap F[X] (RatFunc F) g) (RatFunc.algebraMap_ne_zero hg)

private lemma coe_monic_mul_ϖInfty {F : Type*} [Field F] {g : F[X]} (hg : g.Monic) :
    ((Units.map (Place.infty F).completionEmbedding.toMonoidHom (ratFuncUnitOfPoly hg.ne_zero) *
      (ϖInfty F) ^ (g.natDegree : ℤ) : (Place.infty F).Completionˣ) : (Place.infty F).Completion) =
      (Place.infty F).completionEmbedding (algebraMap F[X] (RatFunc F) g /
        algebraMap F[X] (RatFunc F) (X ^ g.natDegree)) := by
  change ((Place.infty F).completionEmbedding (algebraMap F[X] (RatFunc F) g) :
      (Place.infty F).Completion) *
    (((Place.infty F).completionEmbedding (RatFunc.X : RatFunc F)⁻¹ :
      (Place.infty F).Completion) ^ g.natDegree) = _
  rw [map_div₀, map_pow, RatFunc.algebraMap_X, map_inv₀, inv_pow, ← div_eq_mul_inv]
  simp [map_pow]

private lemma monic_mul_ϖInfty_mem_unitFiltration_one {F : Type*} [Field F]
    [IsNonarchimedeanLocalField (Place.infty F).Completion] {g : F[X]} (hg : g.Monic) :
    Units.map (Place.infty F).completionEmbedding.toMonoidHom (ratFuncUnitOfPoly hg.ne_zero) *
      (ϖInfty F) ^ (g.natDegree : ℤ) ∈ unitFiltration (Place.infty F).Completion 1 := by
  let Pinf := Place.infty F
  rw [mem_unitFiltration_completion_iff_sub_one_mem_filtration_of_ne_zero Pinf one_ne_zero,
    coe_monic_mul_ϖInfty hg]
  let r : F[X] := g - X ^ g.natDegree
  have hX_ne := RatFunc.algebraMap_ne_zero (pow_ne_zero g.natDegree (X_ne_zero (R := F)))
  rw [← map_one Pinf.completionEmbedding, ← map_sub, div_sub_one hX_ne, ← map_sub,
    Pinf.completionEmbedding_mem_filtration_iff, Pinf.mem_filtration_iff]
  rcases eq_or_ne r 0 with hr0 | hr0
  · simp [r, hr0]
  · have hr_lt : r.natDegree < g.natDegree := (natDegree_lt_iff_degree_lt hr0).mpr (by
      rw [degree_lt_iff_coeff_zero]; intro m hm; simp only [r, coeff_sub, coeff_X_pow]
      split_ifs with hmg
      · rw [hmg, ← hg.coeff_natDegree]; ring
      · rw [coeff_eq_zero_of_natDegree_lt (by omega), sub_zero])
    rw [Pinf.valuation_eq_exp_neg_ord (div_ne_zero (RatFunc.algebraMap_ne_zero hr0) hX_ne),
      WithZero.exp_le_exp, Pinf.ord_div (RatFunc.algebraMap_ne_zero hr0) hX_ne, Place.ord_infty,
      Place.ord_infty, RatFunc.intDegree_polynomial, RatFunc.intDegree_polynomial,
      natDegree_X_pow]
    omega

private lemma principalUnitToHayes_apply_monic {F : Type*} [Field F]
    [IsNonarchimedeanLocalField (Place.infty F).Completion] (ℓ : ℕ) {g : F[X]} (hg : g.Monic) :
    principalUnitToHayes ℓ
      ⟨Units.map (Place.infty F).completionEmbedding.toMonoidHom (ratFuncUnitOfPoly hg.ne_zero) *
          (ϖInfty F) ^ (g.natDegree : ℤ),
        monic_mul_ϖInfty_mem_unitFiltration_one hg⟩ =
      (isUnit_monicModHayes_one ℓ (hayesQuotMk ℓ 1 ⟨g, hg⟩)).unit := by
  have happrox :
      ((Units.map (Place.infty F).completionEmbedding.toMonoidHom (ratFuncUnitOfPoly hg.ne_zero) *
          (ϖInfty F) ^ (g.natDegree : ℤ) : (Place.infty F).Completionˣ) :
        (Place.infty F).Completion) -
        (Place.infty F).completionEmbedding (algebraMap F[X] (RatFunc F) g /
          algebraMap F[X] (RatFunc F) (X ^ g.natDegree)) ∈
      (Place.infty F).completionPlace.filtration ((ℓ + 1 : ℕ) : ℤ) := by
    rw [coe_monic_mul_ϖInfty hg, sub_self]; exact zero_mem _
  change principalUnitToHayesFun ℓ _ = _
  rw [principalUnitToHayesFun_eq_of_approx ℓ _ hg (monic_X_pow (R := F) g.natDegree)
    (natDegree_X_pow g.natDegree).symm happrox]
  have huX : (isUnit_monicModHayes_one ℓ (hayesQuotMk ℓ 1 ⟨(X : F[X]) ^ g.natDegree,
      monic_X_pow g.natDegree⟩)).unit = 1 :=
    Units.ext (by rw [IsUnit.unit_spec, Units.val_one, hayesQuotMk_X_pow_eq_one])
  rw [huX, inv_one, mul_one]

end PrincipalUnitToHayes

/-! ### 3. Local Character at Infinity and Assembly of `idelicHeckeCharOfHayes` -/

section IdelicAssembly

private lemma exists_unit_of_toPrincipalIdeal_eq_one_ratFunc {O K : Type*} [CommRing O] [IsDomain O]
    [Field K] [Algebra O K] [IsFractionRing O K] {γ : Kˣ} (hγ : toPrincipalIdeal O K γ = 1) :
    ∃ u : Oˣ, Units.map (algebraMap O K).toMonoidHom u = γ := by
  have hspan : FractionalIdeal.spanSingleton O⁰ (γ : K) = FractionalIdeal.spanSingleton O⁰ 1 := by
    simpa [toPrincipalIdeal_eq_iff] using hγ
  obtain ⟨u, hu⟩ := FractionalIdeal.spanSingleton_eq_spanSingleton.mp hspan.symm
  exact ⟨u, Units.ext (by rwa [Units.smul_def, Algebra.smul_def, mul_one] at hu)⟩

private lemma infinitePlacesFinset_ratFunc_eq (F : Type*) [Field F] :
    infinitePlacesFinset F (RatFunc F) F[X] (IsFunctionField.ratFunc F) = {Place.infty F} := by
  ext P; rw [mem_infinitePlacesFinset_iff, mem_infinitePlaces_iff, Finset.mem_singleton]
  exact Place.exists_algebraMap_notMem_integers_iff_eq_infty

private lemma natCard_residueField_infty (F : Type*) [Field F] [Finite F] :
    let _ := isNonarchimedeanLocalField_completion (IsFunctionField.ratFunc F) (Place.infty F)
    Nat.card 𝓀[(Place.infty F).Completion] = Nat.card F := by
  dsimp only
  let _ := isNonarchimedeanLocalField_completion (IsFunctionField.ratFunc F) (Place.infty F)
  rw [natCard_residueField_completion (IsFunctionField.ratFunc F) (Place.infty F),
    Place.degree_infty, pow_one]

private noncomputable def equivInftyRootsOfUnity (F : Type*) [Field F] [Finite F] :
    let _ := isNonarchimedeanLocalField_completion (IsFunctionField.ratFunc F) (Place.infty F)
    Fˣ ≃* rootsOfUnity (Nat.card 𝓀[(Place.infty F).Completion] - 1)
      (Place.infty F).Completion := by
  classical
  let Pinf := Place.infty F
  let _ := isNonarchimedeanLocalField_completion (IsFunctionField.ratFunc F) Pinf
  let n : ℕ := Nat.card 𝓀[Pinf.Completion] - 1; let _ : Fintype F := Fintype.ofFinite _
  have hn_eq : n = Fintype.card Fˣ := by
    dsimp only [n]
    rw [natCard_residueField_infty F, Fintype.card_units, Nat.card_eq_fintype_card]
  have hn_pos : 0 < n := by rw [hn_eq]; exact Fintype.card_pos
  have _ : NeZero n := ⟨hn_pos.ne'⟩
  let emb : F →+* Pinf.Completion :=
    Pinf.completionEmbedding.toRingHom.comp (algebraMap F (RatFunc F))
  let f : Fˣ →* rootsOfUnity n Pinf.Completion :=
    { toFun := fun c ↦ ⟨Units.map emb.toMonoidHom c, by
        rw [mem_rootsOfUnity]; apply Units.ext; rw [Units.val_pow_eq_pow_val, Units.val_one]
        change (emb (c : F)) ^ n = 1
        have hcv : (c : F) ^ Fintype.card Fˣ = 1 := by
          rw [← Units.val_pow_eq_pow_val, pow_card_eq_one, Units.val_one]
        rw [← map_pow, hn_eq, hcv, map_one]⟩
      map_one' := Subtype.ext (Units.ext (by simp))
      map_mul' := fun _ _ ↦ Subtype.ext (Units.ext (by simp)) }
  have hinj : Function.Injective f := fun a b h ↦ Units.ext (emb.injective
    (congrArg (fun ζ : rootsOfUnity n Pinf.Completion ↦ ((ζ : Pinf.Completionˣ) :
      Pinf.Completion)) h))
  let rootSet := (X ^ n - 1 : Polynomial Pinf.Completion).roots.toFinset
  let toRoot : rootsOfUnity n Pinf.Completion → rootSet := fun ζ ↦
    ⟨((ζ : Pinf.Completionˣ) : Pinf.Completion), Multiset.mem_toFinset.mpr
      ((mem_roots (X_pow_sub_C_ne_zero hn_pos 1)).mpr (by
        rw [IsRoot.def, eval_sub, eval_pow, eval_X, ← Units.val_pow_eq_pow_val,
          (mem_rootsOfUnity _ _).mp ζ.property, Units.val_one]; simp))⟩
  have htoRoot_inj : Function.Injective toRoot :=
    fun _ _ h ↦ Subtype.ext (Units.ext (congrArg Subtype.val h))
  let _ : Fintype (rootsOfUnity n Pinf.Completion) := Fintype.ofInjective toRoot htoRoot_inj
  have hcard_le : Fintype.card (rootsOfUnity n Pinf.Completion) ≤ Fintype.card Fˣ := by
    have h1 := Fintype.card_le_of_injective toRoot htoRoot_inj
    have h2 : rootSet.card ≤ (X ^ n - 1 : Polynomial Pinf.Completion).roots.card :=
      Multiset.toFinset_card_le _
    have h3 : (X ^ n - 1 : Polynomial Pinf.Completion).roots.card ≤ n :=
      (card_roots' (X ^ n - 1 : Polynomial Pinf.Completion)).trans_eq
        (by rw [show (1 : Polynomial Pinf.Completion) = C 1 from rfl, natDegree_X_pow_sub_C])
    simp only [Fintype.card_coe] at h1; omega
  exact MulEquiv.ofBijective f ((Fintype.bijective_iff_injective_and_card f).mpr
    ⟨hinj, le_antisymm (Fintype.card_le_of_injective f hinj) hcard_le⟩)

private noncomputable def bridgePsiHayes {F : Type*} [Field F] [Finite F] {ℓ : ℕ}
    {M : F[X]} (hM : M ≠ 0) (χ : HayesCharacter F ℂ ℓ M) : Fˣ →* Circle :=
  ((hayesDirCircleChar hM χ).comp
    (Units.map ((Ideal.Quotient.mk (Ideal.span {M})).comp C).toMonoidHom))⁻¹

private noncomputable def inftyLocalCharHayes {F : Type*} [Field F] [Finite F] {ℓ : ℕ}
    {M : F[X]} (hM : M ≠ 0) (χ : HayesCharacter F ℂ ℓ M) :
    (Place.infty F).Completionˣ →* Circle :=
  let _ := isNonarchimedeanLocalField_completion (IsFunctionField.ratFunc F) (Place.infty F)
  localCharOfData (Place.infty F) (ϖInfty F) (ord_ϖInfty F)
    ((bridgePsiHayes hM χ).comp (equivInftyRootsOfUnity F).symm.toMonoidHom)
    ((hayesInfCircleChar hM χ).comp (principalUnitToHayes ℓ))
    0

private lemma continuous_inftyLocalCharHayes {F : Type*} [Field F] [Finite F] {ℓ : ℕ}
    {M : F[X]} (hM : M ≠ 0) (χ : HayesCharacter F ℂ ℓ M) :
    Continuous (inftyLocalCharHayes hM χ) := by
  let _ := isNonarchimedeanLocalField_completion (IsFunctionField.ratFunc F) (Place.infty F)
  refine continuous_localCharOfData (Place.infty F) (ϖInfty F) (ord_ϖInfty F) _ _ 0
    (Nat.succ_pos ℓ) fun u hu ↦ ?_
  rw [MonoidHom.comp_apply, principalUnitToHayes_eq_one_of_mem_unitFiltration ℓ u hu, map_one]

private lemma inftyLocalCharHayes_apply_const {F : Type*} [Field F] [Finite F] {ℓ : ℕ}
    {M : F[X]} (hM : M ≠ 0) (χ : HayesCharacter F ℂ ℓ M) (c : Fˣ) :
    inftyLocalCharHayes hM χ (Units.map (Place.infty F).completionEmbedding.toMonoidHom
      (Units.map (algebraMap F (RatFunc F)).toMonoidHom c)) = bridgePsiHayes hM χ c := by
  let Pinf := Place.infty F
  let _ := isNonarchimedeanLocalField_completion (IsFunctionField.ratFunc F) Pinf
  let ζ := equivInftyRootsOfUnity F c
  have hord0 := (mem_unitFiltration_zero_completion_iff_ord_eq_zero Pinf).mp
    (rootsOfUnity_le_unitFiltration_zero Pinf.Completion
      (by rw [natCard_residueField_infty F]; have := Finite.one_lt_card (α := F); omega) ζ.property)
  have hζ : (ζ : Pinf.Completionˣ) = Units.map Pinf.completionEmbedding.toMonoidHom
      (Units.map (algebraMap F (RatFunc F)).toMonoidHom c) := Units.ext rfl
  rw [← hζ]; dsimp only [inftyLocalCharHayes]
  rw [localCharOfData_apply, localSign_rootsOfUnity, localPrincipalUnit_rootsOfUnity, map_one,
    hord0]; simp [ζ]

private lemma inftyLocalCharHayes_apply_uniformizer {F : Type*} [Field F] [Finite F] {ℓ : ℕ}
    {M : F[X]} (hM : M ≠ 0) (χ : HayesCharacter F ℂ ℓ M) :
    inftyLocalCharHayes hM χ (ϖInfty F) = 1 := by
  let Pinf := Place.infty F
  let _ := isNonarchimedeanLocalField_completion (IsFunctionField.ratFunc F) Pinf
  dsimp only [inftyLocalCharHayes]
  rw [localCharOfData_apply, localSign_uniformizer, localPrincipalUnit_uniformizer, map_one,
    map_one, ord_ϖInfty]; simp

private lemma inftyLocalCharHayes_apply_monic {F : Type*} [Field F] [Finite F] {ℓ : ℕ}
    {M : F[X]} (hM : M ≠ 0) (χ : HayesCharacter F ℂ ℓ M) {g : F[X]} (hg : g.Monic) :
    inftyLocalCharHayes hM χ (Units.map (Place.infty F).completionEmbedding.toMonoidHom
      (ratFuncUnitOfPoly hg.ne_zero)) =
      hayesInfCircleChar hM χ (isUnit_monicModHayes_one ℓ (hayesQuotMk ℓ 1 ⟨g, hg⟩)).unit := by
  let Pinf := Place.infty F
  let _ := isNonarchimedeanLocalField_completion (IsFunctionField.ratFunc F) Pinf
  let ug := Units.map Pinf.completionEmbedding.toMonoidHom (ratFuncUnitOfPoly hg.ne_zero)
  let u1 := ug * (ϖInfty F) ^ (g.natDegree : ℤ)
  have hu1_mem : u1 ∈ unitFiltration Pinf.Completion 1 := monic_mul_ϖInfty_mem_unitFiltration_one hg
  have hu1_ord := (mem_unitFiltration_zero_completion_iff_ord_eq_zero Pinf).mp
    (unitFiltration_antitone (Nat.zero_le 1) hu1_mem)
  have hu1_val : inftyLocalCharHayes hM χ u1 =
      hayesInfCircleChar hM χ (isUnit_monicModHayes_one ℓ (hayesQuotMk ℓ 1 ⟨g, hg⟩)).unit := by
    dsimp only [inftyLocalCharHayes]
    rw [localCharOfData_apply, localSign_unitFiltration_one Pinf (ϖInfty F) (ord_ϖInfty F)
      ⟨u1, hu1_mem⟩, localPrincipalUnit_unitFiltration_one Pinf (ϖInfty F) (ord_ϖInfty F)
      ⟨u1, hu1_mem⟩, map_one, hu1_ord, MonoidHom.comp_apply, principalUnitToHayes_apply_monic ℓ hg]
    simp
  change inftyLocalCharHayes hM χ ug = _
  rw [show ug = u1 * (ϖInfty F) ^ (-(g.natDegree : ℤ)) by dsimp [u1]; group,
    map_mul, map_zpow, inftyLocalCharHayes_apply_uniformizer, one_zpow, hu1_val, mul_one]

private lemma localCharConductorExp_inftyLocalCharHayes_le {F : Type*} [Field F] [Finite F]
    {ℓ : ℕ} {M : F[X]} (hM : M ≠ 0) (χ : HayesCharacter F ℂ ℓ M) :
    localCharConductorExp (IsFunctionField.ratFunc F) (Place.infty F)
      (inftyLocalCharHayes hM χ) ≤ ℓ + 1 := by
  let hK := IsFunctionField.ratFunc F; let Pinf := Place.infty F
  let _ := isNonarchimedeanLocalField_completion hK Pinf
  rw [localCharConductorExp_le_iff hK Pinf (continuous_inftyLocalCharHayes hM χ),
    le_iff_mem_imp_mem]
  intro u hu
  have hu1 : u ∈ unitFiltration Pinf.Completion 1 := unitFiltration_antitone (Nat.succ_pos ℓ) hu
  rw [MonoidHom.mem_ker]; dsimp only [inftyLocalCharHayes]
  rw [localCharOfData_apply, localSign_unitFiltration_one Pinf (ϖInfty F) (ord_ϖInfty F)
    ⟨u, hu1⟩, localPrincipalUnit_unitFiltration_one Pinf (ϖInfty F) (ord_ϖInfty F) ⟨u, hu1⟩,
    map_one, (mem_unitFiltration_zero_completion_iff_ord_eq_zero Pinf).mp
      (unitFiltration_antitone (Nat.zero_le 1) hu1),
    MonoidHom.comp_apply, principalUnitToHayes_eq_one_of_mem_unitFiltration ℓ ⟨u, hu1⟩ hu, map_one]
  simp

private lemma isPrincipal_coprimeFracIdeal_ratFunc (F : Type*) [Field F]
    {f : Ideal F[X]} (hf : f ≠ ⊥) (I : coprimeFracIdeals F[X] (RatFunc F) f) :
    I.val ∈ principalCoprimeFracIdeals F[X] (RatFunc F) f := by
  have _ : Subsingleton (ClassGroup F[X]) :=
    (TauCeti.isPrincipalIdealRing_iff_subsingleton_classGroup (R := F[X])).mp inferInstance
  exact (QuotientGroup.eq_one_iff I).mp
    ((coprimeFracIdealsQuotEquivClassGroup F[X] (RatFunc F) (Fq := F) hf).injective
      (Subsingleton.elim _ _))

private noncomputable def bridgeChiInfHayes {F : Type*} [Field F] [Finite F] {ℓ : ℕ}
    {M : F[X]} (hM : M ≠ 0) (χ : HayesCharacter F ℂ ℓ M) :
    ∀ w ∈ infinitePlacesFinset F (RatFunc F) F[X] (IsFunctionField.ratFunc F),
      w.Completionˣ →* Circle :=
  fun _ hw ↦ (Finset.mem_singleton.mp (infinitePlacesFinset_ratFunc_eq F ▸ hw)) ▸
    inftyLocalCharHayes hM χ

private lemma continuous_bridgeChiInfHayes {F : Type*} [Field F] [Finite F] {ℓ : ℕ}
    {M : F[X]} (hM : M ≠ 0) (χ : HayesCharacter F ℂ ℓ M) (w : Place F (RatFunc F))
    (hw : w ∈ infinitePlacesFinset F (RatFunc F) F[X] (IsFunctionField.ratFunc F)) :
    Continuous (bridgeChiInfHayes hM χ w hw) := by
  have hweq : w = Place.infty F :=
    Finset.mem_singleton.mp (infinitePlacesFinset_ratFunc_eq F ▸ hw)
  subst hweq; exact continuous_inftyLocalCharHayes hM χ

private lemma prod_bridgeChiInfHayes_eq {F : Type*} [Field F] [Finite F] {ℓ : ℕ}
    {M : F[X]} (hM : M ≠ 0) (χ : HayesCharacter F ℂ ℓ M) (x : (RatFunc F)ˣ) :
    (∏ w : infinitePlacesFinset F (RatFunc F) F[X] (IsFunctionField.ratFunc F),
      bridgeChiInfHayes hM χ w.val w.property (Units.map w.val.completionEmbedding.toMonoidHom x)) =
      inftyLocalCharHayes hM χ
        (Units.map (Place.infty F).completionEmbedding.toMonoidHom x) := by
  let hK := IsFunctionField.ratFunc F; let Pinf := Place.infty F
  have hinf_mem : Pinf ∈ infinitePlacesFinset F (RatFunc F) F[X] hK :=
    infinitePlacesFinset_ratFunc_eq F ▸ Finset.mem_singleton_self Pinf
  have huniq : Finset.univ = ({⟨Pinf, hinf_mem⟩} :
      Finset (infinitePlacesFinset F (RatFunc F) F[X] hK)) := by
    ext ⟨_, hw⟩; simp only [Finset.mem_univ, Finset.mem_singleton, true_iff]
    exact Subtype.ext (Finset.mem_singleton.mp (infinitePlacesFinset_ratFunc_eq F ▸ hw))
  rw [huniq, Finset.prod_singleton]; rfl

private noncomputable def bridgePsiAllHayes {F : Type*} [Field F] [Finite F] {ℓ : ℕ}
    {M : F[X]} (hM : M ≠ 0) (χ : HayesCharacter F ℂ ℓ M) :
    coprimeUnits F[X] (RatFunc F) (Ideal.span {M}) →* Circle :=
  extendDirichletChar F[X] (RatFunc F) (Ideal.span_singleton_eq_bot.not.mpr hM)
    (hayesDirCircleChar hM χ) *
    { toFun := fun α ↦ ∏ w : infinitePlacesFinset F (RatFunc F) F[X]
        (IsFunctionField.ratFunc F),
        bridgeChiInfHayes hM χ w.val w.property
            (Units.map w.val.completionEmbedding.toMonoidHom α.val)
      map_one' := Finset.prod_eq_one fun _ _ ↦ by simp
      map_mul' := fun α β ↦ by
        rw [← Finset.prod_mul_distrib]
        exact Finset.prod_congr rfl fun _ _ ↦ by simp [map_mul] }

private lemma bridgePsiAllHayes_units {F : Type*} [Field F] [Finite F] {ℓ : ℕ}
    {M : F[X]} (hM : M ≠ 0) (χ : HayesCharacter F ℂ ℓ M) (u : F[X]ˣ) :
    bridgePsiAllHayes hM χ ⟨Units.map (algebraMap F[X] (RatFunc F)).toMonoidHom u,
      unitsMap_algebraMap_mem_coprimeUnits F[X] (RatFunc F) (Ideal.span {M}) u⟩ = 1 := by
  let f : Ideal F[X] := Ideal.span {M}
  have hf_ne : f ≠ ⊥ := Ideal.span_singleton_eq_bot.not.mpr hM
  let uK := Units.map (algebraMap F[X] (RatFunc F)).toMonoidHom u
  have hu_mem := unitsMap_algebraMap_mem_coprimeUnits F[X] (RatFunc F) f u
  obtain ⟨_, ⟨cU, rfl⟩, hc_eq⟩ := isUnit_iff.mp u.isUnit
  have hqu := (Ideal.Quotient.mk f).isUnit_map u.isUnit
  have hdir : extendDirichletChar F[X] (RatFunc F) hf_ne (hayesDirCircleChar hM χ)
      ⟨uK, hu_mem⟩ = hayesDirCircleChar hM χ
        (Units.map ((Ideal.Quotient.mk f).comp C).toMonoidHom cU) := by
    rw [extendDirichletChar_eq_of_mulCongrMod F[X] (RatFunc F) hf_ne _ ⟨uK, hu_mem⟩ hqu
      (mulCongrMod_refl F[X] (RatFunc F) f _)]
    apply congrArg (hayesDirCircleChar hM χ); apply Units.ext
    change (hqu.unit : F[X] ⧸ f) = Ideal.Quotient.mk f (C (cU : F))
    rw [hqu.unit_spec, ← hc_eq]
  have huK_eq : uK = Units.map (algebraMap F (RatFunc F)).toMonoidHom cU := Units.ext (by
    change algebraMap F[X] (RatFunc F) (u : F[X]) = algebraMap F (RatFunc F) (cU : F)
    rw [← hc_eq, IsScalarTower.algebraMap_apply F F[X] (RatFunc F)]; rfl)
  change extendDirichletChar F[X] (RatFunc F) hf_ne _ ⟨uK, hu_mem⟩ * (∏ w, _) = 1
  have hprod_eq : (∏ w : infinitePlacesFinset F (RatFunc F) F[X] (IsFunctionField.ratFunc F),
      bridgeChiInfHayes hM χ w.val w.property (Units.map w.val.completionEmbedding.toMonoidHom
        (⟨uK, hu_mem⟩ : coprimeUnits F[X] (RatFunc F) f).val)) =
      inftyLocalCharHayes hM χ
        (Units.map (Place.infty F).completionEmbedding.toMonoidHom uK) :=
    prod_bridgeChiInfHayes_eq hM χ uK
  rw [hdir, hprod_eq, huK_eq, inftyLocalCharHayes_apply_const]; exact mul_inv_cancel _

private lemma bridgePsiAllHayes_well {F : Type*} [Field F] [Finite F] {ℓ : ℕ}
    {M : F[X]} (hM : M ≠ 0) (χ : HayesCharacter F ℂ ℓ M)
    {α β : coprimeUnits F[X] (RatFunc F) (Ideal.span {M})}
    (heq : toPrincipalIdeal F[X] (RatFunc F) α.val =
      toPrincipalIdeal F[X] (RatFunc F) β.val) :
    bridgePsiAllHayes hM χ α = bridgePsiAllHayes hM χ β := by
  obtain ⟨u, hu⟩ := exists_unit_of_toPrincipalIdeal_eq_one_ratFunc
    (show toPrincipalIdeal F[X] (RatFunc F) (α.val * β.val⁻¹) = 1 by
      rw [map_mul, map_inv, heq, mul_inv_cancel])
  have hmap := congrArg (bridgePsiAllHayes hM χ) (show α * β⁻¹ =
    ⟨Units.map (algebraMap F[X] (RatFunc F)).toMonoidHom u,
      unitsMap_algebraMap_mem_coprimeUnits F[X] (RatFunc F) (Ideal.span {M}) u⟩ from
    Subtype.ext hu.symm)
  rw [map_mul, map_inv, bridgePsiAllHayes_units hM χ u] at hmap
  exact mul_inv_eq_one.mp hmap

private noncomputable def bridgeUnitOfIdealHayes {F : Type*} [Field F]
    {M : F[X]} (hM : M ≠ 0) (I : coprimeFracIdeals F[X] (RatFunc F) (Ideal.span {M})) :
    { α : coprimeUnits F[X] (RatFunc F) (Ideal.span {M}) //
      toPrincipalIdeal F[X] (RatFunc F) α.val = I.val } :=
  let h := isPrincipal_coprimeFracIdeal_ratFunc F (Ideal.span_singleton_eq_bot.not.mpr hM) I
  have hex : ∃ α : coprimeUnits F[X] (RatFunc F) (Ideal.span {M}),
      toPrincipalIdeal F[X] (RatFunc F) α.val = I.val :=
    let ⟨α, hα_mem, hα_eq⟩ := (mem_principalCoprimeFracIdeals_iff F[X] (RatFunc F)).mp h
    ⟨⟨α, hα_mem⟩, hα_eq⟩
  ⟨hex.choose, hex.choose_spec⟩

private noncomputable def bridgeChiIHayes {F : Type*} [Field F] [Finite F] {ℓ : ℕ}
    {M : F[X]} (hM : M ≠ 0) (χ : HayesCharacter F ℂ ℓ M) :
    coprimeFracIdeals F[X] (RatFunc F) (Ideal.span {M}) →* Circle where
  toFun I := bridgePsiAllHayes hM χ (bridgeUnitOfIdealHayes hM I).val
  map_one' := by
    rw [bridgePsiAllHayes_well hM χ (β := 1) ((bridgeUnitOfIdealHayes hM 1).property.trans
      (map_one (toPrincipalIdeal F[X] (RatFunc F))).symm), map_one]
  map_mul' I J := by
    rw [bridgePsiAllHayes_well hM χ
      (β := (bridgeUnitOfIdealHayes hM I).val * (bridgeUnitOfIdealHayes hM J).val)
      (by
        rw [(bridgeUnitOfIdealHayes hM
            (I * J)).property, Subgroup.coe_mul, Subgroup.coe_mul, map_mul,
          (bridgeUnitOfIdealHayes hM I).property, (bridgeUnitOfIdealHayes hM J).property]),
      map_mul]

private lemma bridgeCompatHayes {F : Type*} [Field F] [Finite F] {ℓ : ℕ}
    {M : F[X]} (hM : M ≠ 0) (χ : HayesCharacter F ℂ ℓ M)
    (α : coprimeUnits F[X] (RatFunc F) (Ideal.span {M})) :
    bridgeChiIHayes hM χ ⟨toPrincipalIdeal F[X] (RatFunc F) α.val,
        (toPrincipalIdeal_mem_coprimeFracIdeals_iff F[X] (RatFunc F)).mpr α.property⟩ =
      extendDirichletChar F[X] (RatFunc F) (Ideal.span_singleton_eq_bot.not.mpr hM)
          (hayesDirCircleChar hM χ) α *
        ∏ w : infinitePlacesFinset F (RatFunc F) F[X] (IsFunctionField.ratFunc F),
          bridgeChiInfHayes hM χ w.val w.property
              (Units.map w.val.completionEmbedding.toMonoidHom α.val) :=
  bridgePsiAllHayes_well hM χ (bridgeUnitOfIdealHayes hM _).property

private lemma ratFuncUnitOfPoly_mem_coprimeUnits {F : Type*} [Field F]
    {f : Ideal F[X]} {M g : F[X]} (hf : f = Ideal.span {M}) (hg0 : g ≠ 0)
    (hcop : IsCoprime g M) :
    ratFuncUnitOfPoly hg0 ∈ coprimeUnits F[X] (RatFunc F) f := fun q hq ↦ by
  change (q.valuation (RatFunc F)) (algebraMap F[X] (RatFunc F) g) = 1
  rw [HeightOneSpectrum.valuation_of_algebraMap]
  refine le_antisymm (q.intValuation_le_one g) (not_lt.mp fun hlt ↦ ?_)
  rw [HeightOneSpectrum.intValuation_lt_one_iff_dvd] at hlt
  obtain ⟨a, b, hab⟩ := hcop
  exact q.isMaximal.ne_top ((Ideal.eq_top_iff_one _).mpr (hab ▸ q.asIdeal.add_mem
    (q.asIdeal.mul_mem_left a ((Ideal.span_singleton_le_iff_mem _).mp (Ideal.dvd_iff_le.mp hlt)))
    (q.asIdeal.mul_mem_left b (hq (hf ▸ Ideal.subset_span rfl)))))

private lemma bridgeChiIHayes_monic {F : Type*} [Field F] [Finite F] {ℓ : ℕ}
    {M : F[X]} (hM : M ≠ 0) (χ : HayesCharacter F ℂ ℓ M) {g : F[X]} (hgm : g.Monic)
    (hcop : IsCoprime g M) :
    (bridgeChiIHayes hM χ ⟨toPrincipalIdeal F[X] (RatFunc F) (ratFuncUnitOfPoly hgm.ne_zero),
      (toPrincipalIdeal_mem_coprimeFracIdeals_iff F[X] (RatFunc F)).mpr
        (ratFuncUnitOfPoly_mem_coprimeUnits rfl hgm.ne_zero hcop)⟩ : ℂ) =
      χ.evalPoly g := by
  let f : Ideal F[X] := Ideal.span {M}
  have hf_ne : f ≠ ⊥ := Ideal.span_singleton_eq_bot.not.mpr hM
  let ug := ratFuncUnitOfPoly hgm.ne_zero
  let hug := ratFuncUnitOfPoly_mem_coprimeUnits rfl hgm.ne_zero hcop
  have hqu := isUnit_quotSpan_mk_iff.mpr hcop
  rw [bridgeCompatHayes hM χ ⟨ug, hug⟩, prod_bridgeChiInfHayes_eq,
    inftyLocalCharHayes_apply_monic hM χ hgm,
    extendDirichletChar_eq_of_mulCongrMod F[X] (RatFunc F) hf_ne _ ⟨ug, hug⟩ hqu
      (mulCongrMod_refl F[X] (RatFunc F) f _),
    mul_comm]
  exact coe_hayesInfCircleChar_mul_hayesDirCircleChar hM χ hgm hcop

/-- The canonical continuous finite-order idelic Hecke character
$\xi_\chi : \mathbb{A}_{F(X)}^\times \to^* \mathbb{T}$ associated to a complex Hayes character
`χ : HayesCharacter F ℂ ℓ M` (`M ≠ 0`) over a finite field `F`. -/
noncomputable def idelicHeckeCharOfHayes {F : Type*} [Field F] [Finite F] {ℓ : ℕ}
    {M : F[X]} (hM : M ≠ 0) (χ : HayesCharacter F ℂ ℓ M) :
    FunctionFieldIdeleGroup F (RatFunc F) →* Circle :=
  idelicHeckeCharOfIdealData (IsFunctionField.ratFunc F) F[X]
    (Ideal.span_singleton_eq_bot.not.mpr hM) (bridgeChiIHayes hM χ)
    (hayesDirCircleChar hM χ) (bridgeChiInfHayes hM χ) (bridgeCompatHayes hM χ)

/-- `idelicHeckeCharOfHayes hM χ` is an idelic Hecke character on `RatFunc F` (continuous and
trivial on principal ideles). -/
theorem isIdelicHeckeChar_idelicHeckeCharOfHayes {F : Type*} [Field F] [Finite F] {ℓ : ℕ}
    {M : F[X]} (hM : M ≠ 0) (χ : HayesCharacter F ℂ ℓ M) :
    IsIdelicHeckeChar (IsFunctionField.ratFunc F) (idelicHeckeCharOfHayes hM χ) :=
  isIdelicHeckeChar_idelicHeckeCharOfIdealData (IsFunctionField.ratFunc F) F[X]
    (Ideal.span_singleton_eq_bot.not.mpr hM) (bridgeChiIHayes hM χ) (hayesDirCircleChar hM χ)
    (bridgeChiInfHayes hM χ) (continuous_bridgeChiInfHayes hM χ) (bridgeCompatHayes hM χ)

/-- The finite conductor of `idelicHeckeCharOfHayes hM χ` divides the modulus ideal
`Ideal.span {M}`. -/
theorem finiteConductor_dvd_idelicHeckeCharOfHayes {F : Type*} [Field F] [Finite F] {ℓ : ℕ}
    {M : F[X]} (hM : M ≠ 0) (χ : HayesCharacter F ℂ ℓ M) :
    finiteConductor (IsFunctionField.ratFunc F) F[X] (idelicHeckeCharOfHayes hM χ) ∣
      Ideal.span {M} :=
  finiteConductor_dvd_idelicHeckeCharOfIdealData (IsFunctionField.ratFunc F) F[X]
    (Ideal.span_singleton_eq_bot.not.mpr hM) (bridgeChiIHayes hM χ) (hayesDirCircleChar hM χ)
    (bridgeChiInfHayes hM χ) (continuous_bridgeChiInfHayes hM χ) (bridgeCompatHayes hM χ)

/-- The local conductor exponent of `idelicHeckeCharOfHayes hM χ` at `Place.infty F` is at most
`ℓ + 1`. -/
theorem localConductorExp_infty_le_idelicHeckeCharOfHayes {F : Type*} [Field F] [Finite F]
    {ℓ : ℕ} {M : F[X]} (hM : M ≠ 0) (χ : HayesCharacter F ℂ ℓ M) :
    localConductorExp (IsFunctionField.ratFunc F) (idelicHeckeCharOfHayes hM χ)
      (Place.infty F) ≤ ℓ + 1 := by
  let hK := IsFunctionField.ratFunc F; let Pinf := Place.infty F
  have hinf_mem : Pinf ∈ infinitePlacesFinset F (RatFunc F) F[X] hK :=
    infinitePlacesFinset_ratFunc_eq F ▸ Finset.mem_singleton_self Pinf
  rw [idelicHeckeCharOfHayes, localConductorExp_infinite_idelicHeckeCharOfIdealData hK F[X]
    (Ideal.span_singleton_eq_bot.not.mpr hM) _ _ _ (bridgeCompatHayes hM χ) hinf_mem]
  exact localCharConductorExp_inftyLocalCharHayes_le hM χ

/-- At every monic irreducible polynomial `P` not dividing `M`, the Hecke place value of
`idelicHeckeCharOfHayes hM χ` at `Place.adicOfIrreducible hPi` equals `χ.evalPoly P`. -/
theorem heckePlaceValue_adicOfIrreducible_idelicHeckeCharOfHayes {F : Type*} [Field F] [Finite F]
    {ℓ : ℕ} {M : F[X]} (hM : M ≠ 0) (χ : HayesCharacter F ℂ ℓ M) {P : F[X]} (hPm : P.Monic)
    (hPi : Irreducible P) (hndvd : ¬ P ∣ M) :
    heckePlaceValue (IsFunctionField.ratFunc F) (idelicHeckeCharOfHayes hM χ)
        (Place.adicOfIrreducible hPi) = χ.evalPoly P := by
  let hK := IsFunctionField.ratFunc F; let f : Ideal F[X] := Ideal.span {M}
  have hf_ne : f ≠ ⊥ := Ideal.span_singleton_eq_bot.not.mpr hM
  let p := HeightOneSpectrum.ofIrreducible hPi
  have hfp : ¬ f ≤ p.asIdeal := by
    rw [HeightOneSpectrum.ofIrreducible_asIdeal]
    exact fun hle ↦ hndvd (Ideal.span_singleton_le_span_singleton.mp hle)
  have hξ := isIdelicHeckeChar_idelicHeckeCharOfHayes hM χ
  have hdvd := finiteConductor_dvd_idelicHeckeCharOfHayes hM χ
  have hcond_ndvd : ¬ finiteConductor hK F[X] (idelicHeckeCharOfHayes hM χ) ≤ p.asIdeal :=
    fun hle ↦ hfp ((Ideal.dvd_iff_le.mp hdvd).trans hle)
  rw [Place.adicOfIrreducible_def,
    heckePlaceValue_ofPrime_eq_heckeIdealCharOfIdelic hK F[X] hξ.continuous p hcond_ndvd]
  have hcop : IsCoprime P M := hPi.coprime_iff_not_dvd.mpr hndvd
  let ip : coprimeFracIdeals F[X] (RatFunc F) f :=
    ⟨toPrincipalIdeal F[X] (RatFunc F) (ratFuncUnitOfPoly hPm.ne_zero),
      (toPrincipalIdeal_mem_coprimeFracIdeals_iff F[X] (RatFunc F)).mpr
        (ratFuncUnitOfPoly_mem_coprimeUnits rfl hPm.ne_zero hcop)⟩
  have hprinc : Units.mk0 (p.asIdeal : FractionalIdeal F[X]⁰ (RatFunc F))
      (by simp [p, hPi.ne_zero]) = ip.val :=
    Units.ext (by
      dsimp only [ip, ratFuncUnitOfPoly]
      rw [coe_toPrincipalIdeal, Units.val_mk0, Units.val_mk0,
        HeightOneSpectrum.ofIrreducible_asIdeal, FractionalIdeal.coeIdeal_span_singleton])
  have hI_eq := heckeIdealCharOfIdelic_idelicHeckeCharOfIdealData hK F[X] hf_ne
    (bridgeChiIHayes hM χ) (hayesDirCircleChar hM χ) (bridgeChiInfHayes hM χ)
    (continuous_bridgeChiInfHayes hM χ) (bridgeCompatHayes hM χ) ip
  have hI_val : (heckeIdealCharOfIdelic hK F[X] (idelicHeckeCharOfHayes hM χ)
      ⟨Units.mk0 (p.asIdeal : FractionalIdeal F[X]⁰ (RatFunc F)) (by simp [p, hPi.ne_zero]),
        fun q hq ↦ (hprinc ▸ ip.property) q ((Ideal.dvd_iff_le.mp hdvd).trans hq)⟩ : ℂ) =
      (bridgeChiIHayes hM χ ip : ℂ) := by
    have hsub : (⟨Units.mk0 (p.asIdeal : FractionalIdeal F[X]⁰ (RatFunc F))
        (by simp [p, hPi.ne_zero]),
        fun q hq ↦ (hprinc ▸ ip.property) q ((Ideal.dvd_iff_le.mp hdvd).trans hq)⟩ :
        coprimeFracIdeals F[X] (RatFunc F) (finiteConductor hK F[X]
          (idelicHeckeCharOfHayes hM χ))) =
        ⟨ip.val, fun q hq ↦ ip.property q ((Ideal.dvd_iff_le.mp hdvd).trans hq)⟩ :=
      Subtype.ext hprinc
    rw [hsub]
    exact congrArg (fun z : Circle ↦ (z : ℂ)) hI_eq
  rw [hI_val]
  exact bridgeChiIHayes_monic hM χ hPm hcop

/-- Whenever `χ ≠ 1`, the lifted idelic Hecke character `idelicHeckeCharOfHayes hM χ` is not a
norm twist on `RatFunc F`. -/
theorem not_isNormTwist_idelicHeckeCharOfHayes {F : Type*} [Field F] [Finite F] {ℓ : ℕ}
    {M : F[X]} (hM : M ≠ 0) {χ : HayesCharacter F ℂ ℓ M} (hχ : χ ≠ 1) :
    ¬ IsNormTwist F (RatFunc F) (idelicHeckeCharOfHayes hM χ) := by
  rintro ⟨t, hξt⟩
  let hK := IsFunctionField.ratFunc F; let Pinf := Place.infty F; let f := Ideal.span {M}
  have hf_ne : f ≠ ⊥ := Ideal.span_singleton_eq_bot.not.mpr hM
  have hinf_mem : Pinf ∈ infinitePlacesFinset F (RatFunc F) F[X] hK :=
    infinitePlacesFinset_ratFunc_eq F ▸ Finset.mem_singleton_self Pinf
  have hloc_inf := DFunLike.congr_fun (localComponent_infinite_idelicHeckeCharOfIdealData hK F[X]
    hf_ne (bridgeChiIHayes hM χ) (hayesDirCircleChar hM χ) (bridgeChiInfHayes hM χ)
    (bridgeCompatHayes hM χ) hinf_mem) (ϖInfty F)
  rw [show idelicHeckeCharOfIdealData hK F[X] hf_ne (bridgeChiIHayes hM χ)
      (hayesDirCircleChar hM χ) (bridgeChiInfHayes hM χ) (bridgeCompatHayes hM χ) =
      idelicHeckeCharOfHayes hM χ from rfl,
    show bridgeChiInfHayes hM χ Pinf hinf_mem = inftyLocalCharHayes hM χ from rfl] at hloc_inf
  have hdeg_inf : (((Pinf.degree : ℤ) * 1 : ℤ) : ℝ) = 1 := by simp [Pinf, Place.degree_infty]
  rw [MonoidHom.inv_apply, inftyLocalCharHayes_apply_uniformizer, inv_one, hξt,
    localComponent_apply, normTwistChar_apply, ideleDegree_ofPlaceCompletionUnits, ord_ϖInfty,
    hdeg_inf, mul_one] at hloc_inf
  have hI_triv : ∀ I : coprimeFracIdeals F[X] (RatFunc F) f, bridgeChiIHayes hM χ I = 1 :=
    fun I ↦ by
      have hI_eq := heckeIdealCharOfIdelic_idelicHeckeCharOfIdealData hK F[X] hf_ne
        (bridgeChiIHayes hM χ) (hayesDirCircleChar hM χ) (bridgeChiInfHayes hM χ)
        (continuous_bridgeChiInfHayes hM χ) (bridgeCompatHayes hM χ) I
      change _ = 1; rw [← hI_eq, heckeIdealCharOfIdelic_apply]
      refine finprod_eq_one_of_forall_eq_one fun p ↦ ?_
      let p' := Place.ofPrime F (RatFunc F) p
      let _ := isNonarchimedeanLocalField_completion hK p'
      let hϖ := exists_isUniformizer p'.Completion
      have hϖ_ord : p'.completionPlace.ord (hϖ.choose : p'.Completion) = 1 := by
        have hu := (isUniformizer_def hϖ.choose).mp hϖ.choose_spec
        rw [← toAdd_normalizedValuation_completion, hu, toAdd_ofAdd]
      change (localComponent (idelicHeckeCharOfHayes hM χ) _ _) ^ _ = 1
      have hdeg_p : (((p'.degree : ℤ) * 1 : ℤ) : ℝ) = p'.degree := by simp
      rw [hξt, localComponent_apply, normTwistChar_apply, ideleDegree_ofPlaceCompletionUnits,
        hϖ_ord, hdeg_p, show -(t * Real.log (Nat.card F) * (p'.degree : ℝ)) =
          (p'.degree : ℝ) * (-(t * Real.log (Nat.card F))) by ring,
        Circle.exp_natCast_mul, hloc_inf, one_pow, one_zpow]
  apply hχ; ext u
  obtain ⟨g, hg⟩ := hayesQuotMk_surjective ℓ M (u : MonicModHayes F ℓ M)
  have hcop : IsCoprime g.val M := (isUnit_hayesQuotMk_iff ℓ hM g).mp (hg ▸ u.isUnit)
  have hval := bridgeChiIHayes_monic hM χ g.property hcop
  rw [hI_triv _, Circle.coe_one] at hval
  rw [MulChar.one_apply_coe, ← hg, ← HayesCharacter.evalPoly_of_monic χ g.property, ← hval]

end IdelicAssembly

end PaperLib.Polynomial
