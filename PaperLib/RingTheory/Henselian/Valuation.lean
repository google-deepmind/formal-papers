module

public import Mathlib.NumberTheory.Padics.PadicNumbers
public import Mathlib.RingTheory.Henselian
public import Mathlib.RingTheory.LaurentSeries
public import Mathlib.RingTheory.Norm.Basic
public import TauCeti.RingTheory.Valuation.ValuationSubring

import PaperLib.RingTheory.Henselian.LocalAlgebra.Characterization
import Mathlib.RingTheory.Norm.Transitivity
import Mathlib.RingTheory.Valuation.LocalSubring
import TauCeti.RingTheory.AdjoinRoot.Basic
import TauCeti.RingTheory.Henselian.Integral
import TauCeti.RingTheory.Henselian.Quotient
import TauCeti.RingTheory.Huber.LaurentSeries
import TauCeti.RingTheory.Ideal.GoingUp
import TauCeti.RingTheory.PowerSeries.Hensel
import TauCeti.RingTheory.Valuation.AlgebraicExtension

/-!
# Henselian Valuation Subrings, Unique Valuation Extensions, and the Hensel–Rychlík Lemma

This module develops Henselian valuation subrings, unique valuation extensions along algebraic field
extensions, the norm criterion for integrality, and rank-free Hensel–Rychlík root lifting:

1. **Unique valuation extensions (`ValuationSubring`)**: every `O : ValuationSubring K` extends to
   any field extension `L / K` (`ValuationSubring.exists_comap_eq` from `TauCeti`). When
   `[HenselianLocalRing O]` and `[Algebra.IsAlgebraic K L]`, the unique extension
   `O.algebraicExtension L` equals `integralClosure O L` as a subring and is Henselian; conversely,
   uniqueness over finite extensions in the same universe characterizes `HenselianLocalRing O`
   (`henselianLocalRing_tfae`).
2. **Norm criterion**: for finite `L / K` over Henselian `O`, `x ∈ O.algebraicExtension L ↔
   Algebra.norm K x ∈ O`, with matching `nonunits`, `maximalIdeal`, `IsUnit`, and `valuation` laws.
3. **Hensel–Rychlík root lifting (`Valuation`, `ValuationSubring`)**: for `v : Valuation K Γ₀` with
   `[HenselianLocalRing v.valuationSubring]` and `v (f(a₀)) < v (f'(a₀)) ^ 2`, `f'(a₀) ≠ 0` and
   there is a unique root `a` with `v (a - a₀) < v (f'(a₀))` (in `v.valuationSubring` and in `K`),
   satisfying `v (a - a₀) = v (f(a₀)) / v (f'(a₀))` and `v (f'(a)) = v (f'(a₀))`.
4. **Concrete witnesses (`ℚ⸨X⸩` and `ℚ`)**: `(Valued.v (R := F⸨X⸩)).valuationSubring` is Henselian
   with a non-unit-derivative Hensel–Rychlík lift over `ℚ⸨X⸩`, while `ratFiveValuationSubring` on
   `ℚ` is non-Henselian and splits in `AdjoinRoot (X ^ 2 - C 6 : ℚ[X])`.

## Main declarations

* **Unique algebraic extension (`ValuationSubring`)**: `eq_of_comap_eq`,
  `existsUnique_comap_eq`, `algebraicExtension`, `algebraicExtension_def`,
  `comap_algebraicExtension`, `eq_algebraicExtension_iff`, `toSubring_algebraicExtension`,
  `mem_algebraicExtension_iff`, `henselianLocalRing_algebraicExtension`,
  `toSubring_eq_integralClosure_of_comap_eq`, `henselianLocalRing_of_comap_eq`,
  `henselianLocalRing_of_forall_finite_comap_eq`, `henselianLocalRing_tfae`,
  `henselianLocalRing_iff_forall_algebraic_comap_eq`,
  `henselianLocalRing_iff_forall_finite_comap_eq`.
* **Norm integrality (`ValuationSubring`)**: `mem_of_comap_eq_iff_norm_mem`,
  `mem_algebraicExtension_iff_norm_mem`, `mem_nonunits_of_comap_eq_iff_norm_mem_nonunits`,
  `mem_nonunits_algebraicExtension_iff_norm_mem_nonunits`,
  `mem_maximalIdeal_algebraicExtension_iff_norm_mem_maximalIdeal`,
  `isUnit_algebraicExtension_iff_isUnit_norm`, `valuation_algebraicExtension_lt_one_iff_norm`,
  `valuation_algebraicExtension_eq_one_iff_norm`.
* **Hensel–Rychlík lifting (`Valuation`, `ValuationSubring`)**:
  `Valuation.coe_eval_derivative_ne_zero_of_lt_sq`, `Valuation.eval_derivative_ne_zero_of_lt_sq`,
  `Valuation.existsUnique_isRoot_valuation_sub_lt`, `Valuation.valuation_sub_eq_div_of_isRoot`,
  `Valuation.valuation_derivative_eval_eq_of_isRoot`,
  `Valuation.existsUnique_isRoot_map_valuation_sub_lt`,
  `Valuation.existsUnique_isRoot_valuation_sub_lt_of_map`, and `ValuationSubring` counterparts.
* **Concrete witnesses (`LaurentSeries`, `ValuationSubring`)**:
  `LaurentSeries.henselianLocalRing_valuationSubring`,
  `LaurentSeries.existsUnique_isRoot_nonunit_derivative_rat`, `ratFiveValuationSubring`,
  `ratFiveValuationSubring_def`, `mem_ratFiveValuationSubring_iff`,
  `maximalIdeal_ratFiveValuationSubring`, `irreducible_X_sq_sub_six_rat`,
  `exists_ne_comap_eq_ratFiveValuationSubring`, `not_henselianLocalRing_ratFiveValuationSubring`.
-/

@[expose] public section

universe u v

open Polynomial IsLocalRing WithZero
open scoped IntermediateField LaurentSeries PowerSeries

/-! ### 1. Unique Valuation Extensions and Characterization of Henselian Valuation Subrings -/

namespace ValuationSubring

section GeneralExtension

variable {K : Type u} {L : Type v} [Field K] [Field L] [Algebra K L]

private theorem integralClosure_le_of_comap_eq {O : ValuationSubring K} {W : ValuationSubring L}
    (hW : W.comap (algebraMap K L) = O) :
    (integralClosure O L).toSubring ≤ W.toSubring := by
  intro x hx
  rw [Subalgebra.mem_toSubring, mem_integralClosure_iff] at hx
  have hcl : IsIntegrallyClosedIn W.toSubring L := inferInstanceAs (IsIntegrallyClosedIn W L)
  obtain ⟨p, hp_mon, hp_eval⟩ := hx
  refine Subring.isIntegrallyClosedIn_iff.mp hcl
    ⟨p.map ((algebraMap K L).comp O.subtype |>.codRestrict W.toSubring
      fun y ↦ mem_comap.mp (hW ▸ y.property)), hp_mon.map _, ?_⟩
  rw [eval₂_map]
  exact hp_eval

end GeneralExtension

section AlgebraicExtension

variable {K : Type u} [Field K] (O : ValuationSubring K) [HenselianLocalRing O]
  {L : Type v} [Field L] [Algebra K L] [Algebra.IsAlgebraic K L]

/-- Over a Henselian valuation subring `O` of `K`, at most one valuation subring of an algebraic
field extension `L / K` contracts to `O`. -/
theorem eq_of_comap_eq {O₁ O₂ : ValuationSubring L}
    (h₁ : O₁.comap (algebraMap K L) = O) (h₂ : O₂.comap (algebraMap K L) = O) :
    O₁ = O₂ := by
  by_contra hne
  let A : Subalgebra O L := integralClosure O L
  have hA_loc : IsLocalRing A := TauCeti.IsIntegralClosure.isLocalRing O L A
  obtain ⟨u, hu₁, hu₂, huW⟩ := exists_mem_nonunits_valuation_eq_one hne (h₁.trans h₂.symm)
  have : IsIntegrallyClosedIn A.toSubring L := inferInstanceAs (IsIntegrallyClosedIn A L)
  have huA : u ∈ A := by
    change u ∈ A.toSubring
    rw [Subring.eq_iInf_of_isIntegrallyClosedIn (R := A.toSubring), Subring.mem_iInf]
    exact fun ⟨W, hAW⟩ ↦ huW W (h₁.trans_le fun x hx ↦ hAW (A.algebraMap_mem ⟨x, hx⟩))
  have hmax : ∀ {W : ValuationSubring L} (hW : W.comap (algebraMap K L) = O),
      (maximalIdeal W).comap (Subring.inclusion (integralClosure_le_of_comap_eq hW)) =
        maximalIdeal A := by
    intro W hW
    let ιAW : A →+* W := Subring.inclusion (integralClosure_le_of_comap_eq hW)
    let P : Ideal A := (maximalIdeal W).comap ιAW
    have hP_prime : P.IsPrime := (maximalIdeal.isMaximal W).isPrime.comap ιAW
    have hP_comap : P.comap (algebraMap O A) = maximalIdeal O := by
      ext x
      simp only [P, Ideal.mem_comap, ← coe_mem_nonunits_iff]
      change algebraMap K L x ∈ W.nonunits ↔ (x : K) ∈ O.nonunits
      rw [← mem_nonunits_comap, hW]
    have hP_max : P.IsMaximal :=
      Ideal.isMaximal_of_isIntegral_of_isMaximal_under (R := O) P
        (by change (P.comap (algebraMap O A)).IsMaximal; exact hP_comap ▸ maximalIdeal.isMaximal O)
    exact IsLocalRing.eq_maximalIdeal hP_max
  have huA_max : (⟨u, huA⟩ : A) ∈ maximalIdeal A :=
    hmax h₁ ▸ Ideal.mem_comap.mpr (coe_mem_nonunits_iff.mp hu₁)
  have hu₂_max : (⟨u, integralClosure_le_of_comap_eq h₂ huA⟩ : O₂) ∈ maximalIdeal O₂ :=
    Ideal.mem_comap.mp (hmax h₂ ▸ huA_max)
  exact ((O₂.valuation_lt_one_iff ⟨u, integralClosure_le_of_comap_eq h₂ huA⟩).mp hu₂_max).ne hu₂

/-- Every Henselian valuation subring `O` of `K` admits a unique valuation subring of any algebraic
field extension `L / K` contracting to `O`. -/
theorem existsUnique_comap_eq :
    ∃! OL : ValuationSubring L, OL.comap (algebraMap K L) = O := by
  obtain ⟨OL, hOL⟩ := O.exists_comap_eq (algebraMap K L)
  exact ⟨OL, hOL, fun W hW ↦ eq_of_comap_eq O hW hOL⟩

variable (L) in
/-- The unique valuation subring of an algebraic field extension `L / K` lying over a Henselian
valuation subring `O` of `K`. -/
noncomputable def algebraicExtension : ValuationSubring L :=
  (existsUnique_comap_eq (L := L) O).choose

/-- Defining characterization of `ValuationSubring.algebraicExtension`. -/
theorem algebraicExtension_def :
    O.algebraicExtension L = (existsUnique_comap_eq (L := L) O).choose := rfl

/-- The unique valuation extension `O.algebraicExtension L` contracts along `algebraMap K L` to
`O`. -/
@[simp, grind =]
theorem comap_algebraicExtension : (O.algebraicExtension L).comap (algebraMap K L) = O :=
  (existsUnique_comap_eq (L := L) O).choose_spec.1

/-- A valuation subring `OL` of `L` equals `O.algebraicExtension L` if and only if it contracts to
`O` along `algebraMap K L`. -/
theorem eq_algebraicExtension_iff {OL : ValuationSubring L} :
    OL = O.algebraicExtension L ↔ OL.comap (algebraMap K L) = O :=
  ⟨fun h ↦ h ▸ comap_algebraicExtension O,
   fun h ↦ (existsUnique_comap_eq (L := L) O).choose_spec.2 OL h⟩

/-- The underlying subring of `O.algebraicExtension L` is the integral closure of `O` in `L`. -/
theorem toSubring_algebraicExtension :
    (O.algebraicExtension L).toSubring = (integralClosure O L).toSubring := by
  let A : Subalgebra O L := integralClosure O L
  have hA_loc : IsLocalRing A := TauCeti.IsIntegralClosure.isLocalRing O L A
  let AL : LocalSubring L := { toSubring := A.toSubring, isLocalRing := hA_loc }
  have : IsIntegrallyClosedIn AL.toSubring L := inferInstanceAs (IsIntegrallyClosedIn A L)
  apply le_antisymm _ (integralClosure_le_of_comap_eq (comap_algebraicExtension O))
  change (O.algebraicExtension L).toSubring ≤ AL.toSubring
  rw [LocalSubring.eq_iInf_of_isIntegrallyClosedIn (R := AL)]
  refine le_iInf fun ⟨W, hW⟩ ↦ ?_
  have hWO : W.comap (algebraMap K L) = O := by
    let ιOA : O →+* A := algebraMap O A
    have hmap_OA : (maximalIdeal O).map ιOA ≤ maximalIdeal A := by
      rw [Ideal.map_le_iff_le_comap]
      exact (Ideal.comap_eq_maximalIdeal_of_isIntegral (maximalIdeal A)).ge
    have hloc_AW : IsLocalHom (Subring.inclusion hW.1) := hW.2
    refine comap_eq_of_map_maximalIdeal_le ((Subring.inclusion hW.1).comp ιOA) W.subtype
      ?_ (fun s ↦ s.property) (fun s hs ↦ coe_mem_nonunits_iff.mpr hs) (algebraMap K L) fun _ ↦ rfl
    rw [← Ideal.map_map]
    exact (Ideal.map_mono hmap_OA).trans
      (((local_hom_tfae (Subring.inclusion hW.1)).out 1 3).mp hloc_AW)
  exact ((eq_algebraicExtension_iff O).mpr hWO).ge

/-- An element `x : L` belongs to `O.algebraicExtension L` if and only if `x` is integral over
`O`. -/
@[simp, grind =]
theorem mem_algebraicExtension_iff {x : L} : x ∈ O.algebraicExtension L ↔ IsIntegral O x := by
  rw [← mem_toSubring, toSubring_algebraicExtension, Subalgebra.mem_toSubring,
    mem_integralClosure_iff]

/-- The unique valuation extension `O.algebraicExtension L` of a Henselian valuation subring `O` to
any algebraic field extension `L / K` is itself a Henselian local ring. -/
instance henselianLocalRing_algebraicExtension : HenselianLocalRing (O.algebraicExtension L) := by
  let e : integralClosure O L ≃+* O.algebraicExtension L :=
    RingEquiv.subringCongr (toSubring_algebraicExtension O).symm
  have : HenselianLocalRing (integralClosure O L) :=
    TauCeti.integralClosure.henselianLocalRing O L
  exact e.toRingHom.henselianLocalRing_of_surjective e.surjective

/-- Any valuation subring `OL` of `L` contracting to `O` has underlying subring equal to the
integral closure of `O` in `L`. -/
theorem toSubring_eq_integralClosure_of_comap_eq {OL : ValuationSubring L}
    (hOL : OL.comap (algebraMap K L) = O) : OL.toSubring = (integralClosure O L).toSubring :=
  ((eq_algebraicExtension_iff O).mpr hOL) ▸ toSubring_algebraicExtension O

/-- Any valuation subring `OL` of `L` contracting to `O` is a Henselian local ring. -/
theorem henselianLocalRing_of_comap_eq {OL : ValuationSubring L}
    (hOL : OL.comap (algebraMap K L) = O) : HenselianLocalRing OL :=
  ((eq_algebraicExtension_iff O).mpr hOL) ▸ inferInstance

end AlgebraicExtension

section TFAE

variable {K : Type u} [Field K]

private theorem adjoinRoot_map_subtype_injective {O : ValuationSubring K} {f : O[X]}
    (hf_mon : f.Monic) {fK : K[X]} (hfK : f.map O.subtype = fK) :
    Function.Injective (AdjoinRoot.map O.subtype f fK (hfK ▸ dvd_rfl)) := by
  intro x y hxy
  obtain ⟨p, hp_deg, rfl⟩ := AdjoinRoot.exists_degree_lt_mk_eq hf_mon x
  obtain ⟨q, hq_deg, rfl⟩ := AdjoinRoot.exists_degree_lt_mk_eq hf_mon y
  rw [AdjoinRoot.map_mk, AdjoinRoot.map_mk] at hxy
  have hpK : (p.map O.subtype).degree < fK.degree :=
    degree_map_le.trans_lt (by rw [← hfK, hf_mon.degree_map O.subtype]; exact hp_deg)
  have hqK : (q.map O.subtype).degree < fK.degree :=
    degree_map_le.trans_lt (by rw [← hfK, hf_mon.degree_map O.subtype]; exact hq_deg)
  have hfK_mon : fK.Monic := hfK ▸ hf_mon.map O.subtype
  have hpqK : p.map O.subtype = q.map O.subtype :=
    (AdjoinRoot.mk_eq_mk_iff_of_degree_lt hfK_mon hpK hqK).mp hxy
  rw [Polynomial.map_injective O.subtype O.subtype_injective hpqK]

/-- If `O : ValuationSubring K` has at most one valuation extension in every finite field extension
`L / K` in the same universe as `K`, then `O` is a Henselian local ring. -/
theorem henselianLocalRing_of_forall_finite_comap_eq (O : ValuationSubring K)
    (hd : ∀ (L : Type u) [Field L] [Algebra K L] [FiniteDimensional K L]
      (O₁ O₂ : ValuationSubring L),
      O₁.comap (algebraMap K L) = O → O₂.comap (algebraMap K L) = O → O₁ = O₂) :
    HenselianLocalRing O := by
  refine TauCeti.HenselianLocalRing.henselianLocalRing_of_forall_isLocalRing_adjoinRoot_irreducible
    fun f hf_mon hf_irr ↦ ?_
  set fK : K[X] := f.map O.subtype
  have hfK_irr : Irreducible fK :=
    (hf_mon.irreducible_iff_irreducible_map_fraction_map (K := K)).mp hf_irr
  have : Fact (Irreducible fK) := ⟨hfK_irr⟩
  let L : Type u := AdjoinRoot fK
  have : FiniteDimensional K L := (AdjoinRoot.powerBasis hfK_irr.ne_zero).finite
  have : Module.Finite O (AdjoinRoot f) := hf_mon.finite_adjoinRoot
  have : Algebra.IsIntegral O (AdjoinRoot f) := Algebra.IsIntegral.of_finite O (AdjoinRoot f)
  let φ : AdjoinRoot f →+* L := AdjoinRoot.map O.subtype f fK dvd_rfl
  have hφ_inj : Function.Injective φ := adjoinRoot_map_subtype_injective hf_mon rfl
  have : Nontrivial (AdjoinRoot f) := φ.domain_nontrivial
  have hker_le : ∀ Q : Ideal (AdjoinRoot f), RingHom.ker φ ≤ Q := fun Q x hx ↦
    hφ_inj (hx.trans φ.map_zero.symm) ▸ Q.zero_mem
  obtain ⟨m₁, hm₁⟩ := Ideal.exists_maximal (AdjoinRoot f)
  have hex_W : ∀ m : Ideal (AdjoinRoot f), m.IsMaximal →
      ∃ W : ValuationSubring L, W.comap (algebraMap K L) = O ∧
        (∀ x, φ x ∈ W) ∧ (∀ x ∈ m, φ x ∈ W.nonunits) := by
    intro m hm
    obtain ⟨W, hW_mem, hW_non⟩ :=
      φ.exists_valuationSubring_mem_and_image_subset_nonunits hm.ne_top (hker_le m)
    have hm_comap : m.comap (algebraMap O (AdjoinRoot f)) = maximalIdeal O :=
      Ideal.comap_eq_maximalIdeal_of_isIntegral m
    have hWO : W.comap (algebraMap K L) = O :=
      comap_eq_of_map_maximalIdeal_le (algebraMap O (AdjoinRoot f)) φ
        (Ideal.map_le_iff_le_comap.mpr hm_comap.ge) hW_mem hW_non (algebraMap K L)
        fun v ↦ by
          change algebraMap K L (v : K) = AdjoinRoot.map O.subtype f fK dvd_rfl (AdjoinRoot.of f v)
          rw [AdjoinRoot.map_of]; rfl
    exact ⟨W, hWO, hW_mem, hW_non⟩
  obtain ⟨W₁, hW₁O, hW₁_mem, hW₁m⟩ := hex_W m₁ hm₁
  let Q₁ : Ideal (AdjoinRoot f) := (maximalIdeal W₁).comap (φ.codRestrict W₁ hW₁_mem)
  have hQ₁_ne_top : Q₁ ≠ ⊤ := ((maximalIdeal.isMaximal W₁).isPrime.comap _).ne_top
  have hall_max : ∀ m : Ideal (AdjoinRoot f), m.IsMaximal → m = m₁ := fun m₂ hm₂ ↦ by
    obtain ⟨W₂, hW₂O, -, hW₂m⟩ := hex_W m₂ hm₂
    rw [hd L W₂ W₁ hW₂O hW₁O] at hW₂m
    exact (hm₂.eq_of_le hQ₁_ne_top fun x hx ↦ Ideal.mem_comap.mpr
      (coe_mem_nonunits_iff.mp (hW₂m x hx))).trans
      (hm₁.eq_of_le hQ₁_ne_top fun x hx ↦ Ideal.mem_comap.mpr
        (coe_mem_nonunits_iff.mp (hW₁m x hx))).symm
  have hm₁_jac : m₁ ≤ Ring.jacobson (AdjoinRoot f) := by
    rw [← Ideal.jacobson_bot]
    exact le_sInf fun M ⟨_, hM⟩ ↦ (hall_max M hM).ge
  let _ := Ideal.Quotient.field m₁
  have := isLocalHom_of_le_jacobson hm₁_jac
  exact RingHom.domain_isLocalRing (Ideal.Quotient.mk m₁)

/-- **Four-way characterization of Henselian valuation subrings by unique extension.** For a
valuation subring `O` of a field `K : Type u`, the following are equivalent:
1. `O` is a Henselian local ring;
2. for every algebraic field extension `L / K` in universe `u`, there exists a unique valuation
   subring `OL` of `L` contracting to `O`, and every such `OL` equals the integral closure of `O`
   in `L` and is a Henselian local ring;
3. for every algebraic field extension `L / K` in universe `u`, at most one valuation subring of `L`
   contracts to `O`;
4. for every finite field extension `L / K` in universe `u`, at most one valuation subring of `L`
   contracts to `O`. -/
theorem henselianLocalRing_tfae (O : ValuationSubring K) :
    List.TFAE
      [HenselianLocalRing O,
       ∀ (L : Type u) [Field L] [Algebra K L] [Algebra.IsAlgebraic K L],
         (∃! OL : ValuationSubring L, OL.comap (algebraMap K L) = O) ∧
           ∀ OL : ValuationSubring L, OL.comap (algebraMap K L) = O →
             OL.toSubring = (integralClosure O L).toSubring ∧ HenselianLocalRing OL,
       ∀ (L : Type u) [Field L] [Algebra K L] [Algebra.IsAlgebraic K L]
         (O₁ O₂ : ValuationSubring L),
         O₁.comap (algebraMap K L) = O → O₂.comap (algebraMap K L) = O → O₁ = O₂,
       ∀ (L : Type u) [Field L] [Algebra K L] [FiniteDimensional K L]
         (O₁ O₂ : ValuationSubring L),
         O₁.comap (algebraMap K L) = O → O₂.comap (algebraMap K L) = O → O₁ = O₂] := by
  tfae_have 1 → 2 := fun hO L _ _ _ ↦ by
    let _ := hO; exact ⟨existsUnique_comap_eq O, fun OL hOL ↦
      ⟨toSubring_eq_integralClosure_of_comap_eq O hOL, henselianLocalRing_of_comap_eq O hOL⟩⟩
  tfae_have 2 → 3 := fun h2 L _ _ _ O₁ O₂ hO₁ hO₂ ↦
    ((h2 L).1.unique hO₁ hO₂)
  tfae_have 3 → 4 := fun h3 L _ _ _ O₁ O₂ hO₁ hO₂ ↦ h3 L O₁ O₂ hO₁ hO₂
  tfae_have 4 → 1 := henselianLocalRing_of_forall_finite_comap_eq O
  tfae_finish

/-- A valuation subring `O` of `K : Type u` is Henselian if and only if at most one valuation
subring of any algebraic extension `L : Type u` of `K` contracts to `O`. -/
theorem henselianLocalRing_iff_forall_algebraic_comap_eq (O : ValuationSubring K) :
    HenselianLocalRing O ↔
      ∀ (L : Type u) [Field L] [Algebra K L] [Algebra.IsAlgebraic K L]
        (O₁ O₂ : ValuationSubring L),
        O₁.comap (algebraMap K L) = O → O₂.comap (algebraMap K L) = O → O₁ = O₂ :=
  (O.henselianLocalRing_tfae).out 1 3 (by simp) (by simp)

/-- A valuation subring `O` of `K : Type u` is Henselian if and only if at most one valuation
subring of any finite extension `L : Type u` of `K` contracts to `O`. -/
theorem henselianLocalRing_iff_forall_finite_comap_eq (O : ValuationSubring K) :
    HenselianLocalRing O ↔
      ∀ (L : Type u) [Field L] [Algebra K L] [FiniteDimensional K L]
        (O₁ O₂ : ValuationSubring L),
        O₁.comap (algebraMap K L) = O → O₂.comap (algebraMap K L) = O → O₁ = O₂ :=
  (O.henselianLocalRing_tfae).out 1 4 (by simp) (by simp)

end TFAE

/-! ### 2. Norm Criterion for Integrality over a Henselian Valuation Subring -/

section NormIntegrality

variable {K : Type u} [Field K] (O : ValuationSubring K) [HenselianLocalRing O]
  {L : Type v} [Field L] [Algebra K L] [FiniteDimensional K L]

/-- **Norm criterion for integrality over a Henselian valuation subring.** For a finite field
extension `L / K` and the unique valuation subring `OL` of `L` contracting to `O`, an element
`x : L` belongs to `OL` if and only if `Algebra.norm K x ∈ O`. -/
theorem mem_of_comap_eq_iff_norm_mem {OL : ValuationSubring L}
    (hOL : OL.comap (algebraMap K L) = O) {x : L} :
    x ∈ OL ↔ Algebra.norm K x ∈ O := by
  have hsub : OL.toSubring = (integralClosure O L).toSubring :=
    toSubring_eq_integralClosure_of_comap_eq O hOL
  have hmem_int : ∀ y : L, y ∈ OL ↔ IsIntegral O y := fun y ↦ by
    rw [← mem_toSubring, hsub, Subalgebra.mem_toSubring, mem_integralClosure_iff]
  refine ⟨fun hx ↦ ?_, fun hnorm ↦ ?_⟩
  · have hcl : IsIntegrallyClosedIn O.toSubring K := inferInstanceAs (IsIntegrallyClosedIn O K)
    exact Subring.isIntegrallyClosedIn_iff.mp hcl (Algebra.isIntegral_norm K ((hmem_int x).mp hx))
  · by_contra hx
    have hx0 : x ≠ 0 := by rintro rfl; exact hx OL.zero_mem
    have hxinv_non : x⁻¹ ∈ OL.nonunits := OL.inv_mem_nonunits_iff.mpr (.inr hx)
    have hxinv_mem : x⁻¹ ∈ OL := OL.nonunits_subset hxinv_non
    have hxinv_int : IsIntegral O x⁻¹ := (hmem_int x⁻¹).mp hxinv_mem
    have hmin_eq : minpoly K x⁻¹ = (minpoly O x⁻¹).map (algebraMap O K) :=
      minpoly.isIntegrallyClosed_eq_field_fractions' K hxinv_int
    set P : O[X] := minpoly O x⁻¹
    have haev : aeval x⁻¹ P = 0 := minpoly.aeval O x⁻¹
    obtain ⟨Q, hQ⟩ : X ∣ P - C (P.coeff 0) := X_dvd_iff.mpr (by simp)
    have hc0_eq : algebraMap K L (P.coeff 0 : K) = -(x⁻¹ * aeval x⁻¹ Q) := by
      change algebraMap O L (P.coeff 0) = -(x⁻¹ * aeval x⁻¹ Q)
      have h := congrArg (aeval x⁻¹) hQ
      simp only [map_sub, map_mul, aeval_X, aeval_C, haev, zero_sub] at h
      linear_combination -h
    have hQ_mem : aeval x⁻¹ Q ∈ OL := by
      rw [aeval_eq_sum_range]
      refine OL.sum_mem fun i _ ↦ ?_
      rw [Algebra.smul_def]
      exact OL.mul_mem _ _ (mem_comap.mp (hOL.symm ▸ (Q.coeff i).property)) (OL.pow_mem hxinv_mem i)
    have hc0_non_L : algebraMap K L (P.coeff 0 : K) ∈ OL.nonunits := by
      rw [hc0_eq]
      refine OL.nonunits.neg_mem ?_
      rw [mem_nonunits_iff, map_mul]
      exact mul_lt_one_of_lt_of_le (OL.mem_nonunits_iff.mp hxinv_non)
        ((OL.valuation_le_one_iff _).mpr hQ_mem)
    have hc0_non : (P.coeff 0 : K) ∈ O.nonunits :=
      congrArg ValuationSubring.nonunits hOL ▸ mem_nonunits_comap.mpr hc0_non_L
    have hxinv_int_K : IsIntegral K x⁻¹ := Algebra.IsIntegral.isIntegral x⁻¹
    let pb := IntermediateField.adjoin.powerBasis hxinv_int_K
    have hmin_gen : minpoly K (IntermediateField.AdjoinSimple.gen K x⁻¹) = minpoly K x⁻¹ := by
      rw [← minpoly.algebraMap_eq (algebraMap ↥K⟮x⁻¹⟯ L).injective,
        IntermediateField.AdjoinSimple.algebraMap_gen]
    have hgen_norm : Algebra.norm K (IntermediateField.AdjoinSimple.gen K x⁻¹) =
        (-1) ^ pb.dim * (minpoly K x⁻¹).coeff 0 := by
      have hpb := Algebra.PowerBasis.norm_gen_eq_coeff_zero_minpoly pb
      rwa [IntermediateField.adjoin.powerBasis_gen hxinv_int_K, hmin_gen] at hpb
    have hfin_pos : 0 < Module.finrank K⟮x⁻¹⟯ L := Module.finrank_pos
    have hnorm_inv : Algebra.norm K x⁻¹ =
        ((-1) ^ pb.dim * (P.coeff 0 : K)) ^ Module.finrank K⟮x⁻¹⟯ L := by
      rw [Algebra.norm_eq_norm_adjoin K x⁻¹, hgen_norm, hmin_eq, coeff_map, algebraMap_apply]
    have hnorm_inv_non : Algebra.norm K x⁻¹ ∈ O.nonunits := by
      rw [mem_nonunits_iff, hnorm_inv, map_pow, map_mul, map_pow, Valuation.map_neg, map_one,
        one_pow, one_mul]
      exact pow_lt_one₀ zero_le (O.mem_nonunits_iff.mp hc0_non) hfin_pos.ne'
    have hmul_one : O.valuation (Algebra.norm K x * Algebra.norm K x⁻¹) = 1 := by
      rw [← map_mul, mul_inv_cancel₀ hx0, map_one, map_one]
    refine (mul_lt_one_of_lt_of_le (O.mem_nonunits_iff.mp hnorm_inv_non)
      ((O.valuation_le_one_iff _).mpr hnorm)).ne ?_
    rwa [← map_mul, mul_comm]

/-- For finite `L / K` over Henselian `O`, `x ∈ O.algebraicExtension L ↔ Algebra.norm K x ∈ O`. -/
theorem mem_algebraicExtension_iff_norm_mem {x : L} :
    x ∈ O.algebraicExtension L ↔ Algebra.norm K x ∈ O :=
  mem_of_comap_eq_iff_norm_mem O (comap_algebraicExtension O)

/-- Nonunit norm criterion for any `OL : ValuationSubring L` contracting to Henselian `O`. -/
theorem mem_nonunits_of_comap_eq_iff_norm_mem_nonunits {OL : ValuationSubring L}
    (hOL : OL.comap (algebraMap K L) = O) {x : L} :
    x ∈ OL.nonunits ↔ Algebra.norm K x ∈ O.nonunits := by
  rw [mem_nonunits_iff_or, mem_nonunits_iff_or, Algebra.norm_eq_zero_iff, ← Algebra.norm_inv,
    not_congr (mem_of_comap_eq_iff_norm_mem O hOL)]

/-- For finite `L / K` over Henselian `O`, `x ∈ (O.algebraicExtension L).nonunits` iff
`Algebra.norm K x ∈ O.nonunits`. -/
@[simp, grind =]
theorem mem_nonunits_algebraicExtension_iff_norm_mem_nonunits {x : L} :
    x ∈ (O.algebraicExtension L).nonunits ↔ Algebra.norm K x ∈ O.nonunits :=
  mem_nonunits_of_comap_eq_iff_norm_mem_nonunits O (comap_algebraicExtension O)

/-- Maximal-ideal formulation of the norm criterion for `x : O.algebraicExtension L`. -/
theorem mem_maximalIdeal_algebraicExtension_iff_norm_mem_maximalIdeal
    (x : O.algebraicExtension L) :
    x ∈ maximalIdeal (O.algebraicExtension L) ↔
      (⟨Algebra.norm K (x : L), (mem_algebraicExtension_iff_norm_mem O).mp x.property⟩ : O) ∈
        maximalIdeal O := by
  rw [← coe_mem_nonunits_iff, ← coe_mem_nonunits_iff,
    mem_nonunits_algebraicExtension_iff_norm_mem_nonunits]

/-- Unit characterization of the norm criterion for `x : O.algebraicExtension L`. -/
theorem isUnit_algebraicExtension_iff_isUnit_norm (x : O.algebraicExtension L) :
    IsUnit x ↔
      IsUnit (⟨Algebra.norm K (x : L),
          (mem_algebraicExtension_iff_norm_mem O).mp x.property⟩ : O) := by
  rw [← notMem_maximalIdeal, ← notMem_maximalIdeal,
    mem_maximalIdeal_algebraicExtension_iff_norm_mem_maximalIdeal]

/-- For finite `L / K` over Henselian `O`, `(O.algebraicExtension L).valuation x < 1` iff
`O.valuation (Algebra.norm K x) < 1`. -/
@[simp, grind =]
theorem valuation_algebraicExtension_lt_one_iff_norm {x : L} :
    (O.algebraicExtension L).valuation x < 1 ↔ O.valuation (Algebra.norm K x) < 1 :=
  mem_nonunits_algebraicExtension_iff_norm_mem_nonunits O

/-- For finite `L / K` over Henselian `O`, `(O.algebraicExtension L).valuation x = 1` iff
`O.valuation (Algebra.norm K x) = 1`. -/
@[simp, grind =]
theorem valuation_algebraicExtension_eq_one_iff_norm {x : L} :
    (O.algebraicExtension L).valuation x = 1 ↔ O.valuation (Algebra.norm K x) = 1 := by
  rw [le_antisymm_iff, le_antisymm_iff, (O.algebraicExtension L).valuation_le_one_iff,
    O.valuation_le_one_iff, ← not_lt, ← not_lt, valuation_algebraicExtension_lt_one_iff_norm O,
    mem_algebraicExtension_iff_norm_mem O]

end NormIntegrality

end ValuationSubring

/-! ### 3. Hensel–Rychlík Quantitative Root Lifting for Arbitrary-Rank Henselian Valuations -/

namespace Valuation

section DerivativeNonzero

variable {K : Type u} [Field K] {Γ₀ : Type v} [LinearOrderedCommGroupWithZero Γ₀]
  (v : Valuation K Γ₀)

/-- If `v (f(a₀)) < v (f'(a₀)) ^ 2`, then `f'(a₀) ≠ 0` in `K`. -/
theorem coe_eval_derivative_ne_zero_of_lt_sq {f : v.valuationSubring[X]} {a₀ : v.valuationSubring}
    (hlt : v (f.eval a₀ : v.valuationSubring) < v (f.derivative.eval a₀ : v.valuationSubring) ^ 2) :
    ((f.derivative.eval a₀ : v.valuationSubring) : K) ≠ 0 := by
  intro hd0
  rw [hd0, map_zero, sq, mul_zero] at hlt
  exact not_lt_of_ge zero_le hlt

/-- If `v (f(a₀)) < v (f'(a₀)) ^ 2`, then `f'(a₀) ≠ 0` in `v.valuationSubring`. -/
theorem eval_derivative_ne_zero_of_lt_sq {f : v.valuationSubring[X]} {a₀ : v.valuationSubring}
    (hlt : v (f.eval a₀ : v.valuationSubring) < v (f.derivative.eval a₀ : v.valuationSubring) ^ 2) :
    f.derivative.eval a₀ ≠ 0 :=
  fun h0 ↦ v.coe_eval_derivative_ne_zero_of_lt_sq hlt (by simp [h0])

private theorem isRoot_map_subtype {f : v.valuationSubring[X]} {a : v.valuationSubring}
    (ha : f.IsRoot a) : (f.map v.valuationSubring.subtype).IsRoot (a : K) := by
  rw [IsRoot.def, ← v.valuationSubring.subtype_apply a, eval_map_apply, ha.eq_zero, map_zero]

end DerivativeNonzero

section HenselRychlik

variable {K : Type u} [Field K] {Γ₀ : Type v} [LinearOrderedCommGroupWithZero Γ₀]
  (v : Valuation K Γ₀) [HenselianLocalRing v.valuationSubring]

private theorem hensel_rychlik_core (f : v.valuationSubring[X]) (a₀ : v.valuationSubring)
    (hlt : v (f.eval a₀ : v.valuationSubring) < v (f.derivative.eval a₀ : v.valuationSubring) ^ 2) :
    ∃ a : v.valuationSubring, f.IsRoot a ∧
      v ((a : K) - (a₀ : K)) < v (f.derivative.eval a₀ : v.valuationSubring) ∧
      v ((a : K) - (a₀ : K)) =
        v (f.eval a₀ : v.valuationSubring) / v (f.derivative.eval a₀ : v.valuationSubring) ∧
      v (f.derivative.eval a : v.valuationSubring) = v (f.derivative.eval a₀ : v.valuationSubring) ∧
      ∀ b : K, (f.map v.valuationSubring.subtype).IsRoot b →
        v (b - (a₀ : K)) < v (f.derivative.eval a₀ : v.valuationSubring) → b = (a : K) := by
  let O := v.valuationSubring
  have hvO : v.Integers O := Valuation.valuationSubring.integers v
  set d : O := f.derivative.eval a₀
  have hdK : (d : K) ≠ 0 := v.coe_eval_derivative_ne_zero_of_lt_sq hlt
  have hd : d ≠ 0 := v.eval_derivative_ne_zero_of_lt_sq hlt
  have hv_pos : 0 < v (d : K) := pos_iff_ne_zero.mpr (v.ne_zero_iff.mpr hdK)
  have hdvd : C (d * d) ∣ (taylor a₀ f).comp (C d * X) := by
    refine (C_dvd_iff_dvd_coeff _ _).mpr fun k ↦ ?_
    rw [comp_C_mul_X_coeff]
    rcases k with _ | _ | k
    · rw [taylor_coeff_zero, pow_zero, mul_one, hvO.dvd_iff_le]
      change v ((f.eval a₀ : O) : K) ≤ v (((d * d : O) : K))
      rw [MulMemClass.coe_mul, map_mul, ← sq]
      exact hlt.le
    · rw [taylor_coeff_one, pow_one]
    · exact (Dvd.intro (d ^ k) (by ring)).mul_left _
  obtain ⟨g, hg⟩ := hdvd
  have hgeval : ∀ t : O, d * d * g.eval t = f.eval (d * t + a₀) := fun t ↦ by
    rw [← eval_C (a := d * d) (x := t), ← eval_mul, ← hg, eval_comp, taylor_eval]
    simp
  have hg0_eq : d * d * g.eval 0 = f.eval a₀ := by simpa using hgeval 0
  have hg'0 : g.derivative.eval 0 = 1 := by
    have h := congrArg (fun p : O[X] ↦ p.derivative.coeff 0) hg
    simp only [coeff_derivative, comp_C_mul_X_coeff, derivative_C_mul, coeff_C_mul] at h
    rw [← coeff_zero_eq_eval_zero, coeff_derivative]
    refine (mul_left_cancel₀ (mul_ne_zero hd hd) ?_).symm
    simpa using h
  have hv_g0 : v (f.eval a₀ : O) = v (d : K) ^ 2 * v (g.eval 0 : O) := by
    have hK := congrArg (fun x : O ↦ (x : K)) hg0_eq
    simp only [MulMemClass.coe_mul] at hK
    rw [← hK, map_mul, map_mul, sq]
  have hv_g0_lt : v (g.eval 0 : O) < 1 := by
    by_contra! hge
    exact hlt.not_ge (hv_g0 ▸ le_mul_of_one_le_right' hge)
  have hg0_max : g.eval 0 ∈ maximalIdeal O := v.mem_maximalIdeal_iff.mpr hv_g0_lt
  obtain ⟨t, ⟨ht_root, ht_mem⟩, ht_uniq⟩ := g.existsUnique_isRoot_sub_mem hg0_max (by simp [hg'0])
  rw [sub_zero] at ht_mem
  have hv_t_lt : v (t : K) < 1 := v.mem_maximalIdeal_iff.mp ht_mem
  let a : O := d * t + a₀
  have ha_sub : (a : K) - (a₀ : K) = (d : K) * (t : K) := by simp [a]
  have ha_root : f.IsRoot a := by rw [IsRoot.def, ← hgeval t, ht_root.eq_zero, mul_zero]
  have ha_lt : v ((a : K) - (a₀ : K)) < v (d : K) := by
    rw [ha_sub, map_mul]; exact mul_lt_of_lt_one_right hv_pos hv_t_lt
  have hv_t_eq : v (t : K) = v (g.eval 0 : O) := by
    obtain ⟨k, hk⟩ := g.exists_mul_sq_add_linear_part_eq_eval_add 0 t
    rw [zero_add, ht_root.eq_zero, hg'0, one_mul] at hk
    have hgt : g.eval 0 = -(t * (1 + k * t)) := by linear_combination hk
    have hK : ((g.eval 0 : O) : K) = -((t : K) * (1 + (k : K) * (t : K))) := by
      simpa using congrArg (fun x : O ↦ (x : K)) hgt
    have hv1 : v (1 + (k : K) * (t : K)) = 1 := by
      refine (v.map_add_eq_of_lt_left ?_).trans (map_one v)
      rw [map_one, map_mul, mul_comm]
      exact mul_lt_one_of_lt_of_le hv_t_lt k.property
    rw [hK, Valuation.map_neg, map_mul, hv1, mul_one]
  have ha_val_eq : v ((a : K) - (a₀ : K)) = v (f.eval a₀ : O) / v (d : K) := by
    rw [ha_sub, map_mul, hv_t_eq, hv_g0, sq, mul_assoc, mul_div_cancel_left₀ _ hv_pos.ne']
  have ha_der_eq : v (f.derivative.eval a : O) = v (d : K) := by
    have hdvd_der : a - a₀ ∣ f.derivative.eval a - f.derivative.eval a₀ :=
      sub_dvd_eval_sub a a₀ f.derivative
    have hle_der : v ((f.derivative.eval a : O) - (d : K)) ≤ v ((a : K) - (a₀ : K)) := by
      simpa using hvO.le_of_dvd hdvd_der
    have hlt_der : v ((f.derivative.eval a : O) - (d : K)) < v (d : K) := hle_der.trans_lt ha_lt
    have hsum : ((f.derivative.eval a : O) : K) =
        (d : K) + ((f.derivative.eval a : O) - (d : K)) := by ring
    rw [hsum]
    exact v.map_add_eq_of_lt_left hlt_der
  refine ⟨a, ha_root, ha_lt, ha_val_eq, ha_der_eq, fun b hb hb_lt ↦ ?_⟩
  set t'K : K := (b - (a₀ : K)) / (d : K)
  have hvt' : v t'K < 1 := by rw [map_div₀]; exact (div_lt_one₀ hv_pos).mpr hb_lt
  let t' : O := ⟨t'K, hvt'.le⟩
  have hdt' : ((d * t' + a₀ : O) : K) = b := by
    change (d : K) * t'K + (a₀ : K) = b; rw [mul_div_cancel₀ _ hdK, sub_add_cancel]
  have hg_t' : g.IsRoot t' := by
    have hf_dt' : f.eval (d * t' + a₀) = 0 := by
      apply O.subtype_injective
      rw [map_zero, ← eval_map_apply O.subtype, O.subtype_apply, hdt']
      exact hb
    exact (mul_eq_zero.mp ((hgeval t').trans hf_dt')).resolve_left (mul_ne_zero hd hd)
  rw [← hdt', ht_uniq t' ⟨hg_t', by simpa using v.mem_maximalIdeal_iff.mpr hvt'⟩]

/-- **Hensel–Rychlík lemma (unique root lifting in `v.valuationSubring`).** Over a Henselian
valuation subring `v.valuationSubring` of any rank, if `v (f(a₀)) < v (f'(a₀)) ^ 2`, then `f` has a
unique root `a : v.valuationSubring` in the open ball `v (a - a₀) < v (f'(a₀))`. -/
theorem existsUnique_isRoot_valuation_sub_lt (f : v.valuationSubring[X]) (a₀ : v.valuationSubring)
    (hlt : v (f.eval a₀ : v.valuationSubring) < v (f.derivative.eval a₀ : v.valuationSubring) ^ 2) :
    ∃! a : v.valuationSubring,
      f.IsRoot a ∧ v ((a : K) - (a₀ : K)) < v (f.derivative.eval a₀ : v.valuationSubring) := by
  obtain ⟨a, ha_root, ha_lt, -, -, huniq⟩ := v.hensel_rychlik_core f a₀ hlt
  exact ⟨a, ⟨ha_root, ha_lt⟩, fun b ⟨hb_root, hb_lt⟩ ↦
    v.valuationSubring.subtype_injective (huniq (b : K) (v.isRoot_map_subtype hb_root) hb_lt)⟩

/-- **Hensel–Rychlík distance formula.** Any root `a : v.valuationSubring` of `f` inside the
Hensel–Rychlík ball `v (a - a₀) < v (f'(a₀))` satisfies `v (a - a₀) = v (f(a₀)) / v (f'(a₀))`. -/
theorem valuation_sub_eq_div_of_isRoot {f : v.valuationSubring[X]} {a₀ a : v.valuationSubring}
    (hlt : v (f.eval a₀ : v.valuationSubring) < v (f.derivative.eval a₀ : v.valuationSubring) ^ 2)
    (ha : f.IsRoot a)
    (hball : v ((a : K) - (a₀ : K)) < v (f.derivative.eval a₀ : v.valuationSubring)) :
    v ((a : K) - (a₀ : K)) =
      v (f.eval a₀ : v.valuationSubring) / v (f.derivative.eval a₀ : v.valuationSubring) := by
  obtain ⟨a', -, -, hval, -, huniq⟩ := v.hensel_rychlik_core f a₀ hlt
  exact v.valuationSubring.subtype_injective (huniq (a : K) (v.isRoot_map_subtype ha) hball) ▸ hval

/-- **Hensel–Rychlík derivative stability.** Any root `a : v.valuationSubring` of `f` inside the
Hensel–Rychlík ball `v (a - a₀) < v (f'(a₀))` satisfies `v (f'(a)) = v (f'(a₀))`. -/
theorem valuation_derivative_eval_eq_of_isRoot {f : v.valuationSubring[X]}
    {a₀ a : v.valuationSubring}
    (hlt : v (f.eval a₀ : v.valuationSubring) < v (f.derivative.eval a₀ : v.valuationSubring) ^ 2)
    (ha : f.IsRoot a)
    (hball : v ((a : K) - (a₀ : K)) < v (f.derivative.eval a₀ : v.valuationSubring)) :
    v (f.derivative.eval a : v.valuationSubring) =
      v (f.derivative.eval a₀ : v.valuationSubring) := by
  obtain ⟨a', -, -, -, hder, huniq⟩ := v.hensel_rychlik_core f a₀ hlt
  exact v.valuationSubring.subtype_injective (huniq (a : K) (v.isRoot_map_subtype ha) hball) ▸ hder

/-- **Hensel–Rychlík uniqueness in the ambient field `K`.** Under `v (f(a₀)) < v (f'(a₀)) ^ 2`,
`f.map v.valuationSubring.subtype` has a unique root `a : K` in the open ball
`v (a - a₀) < v (f'(a₀))`. -/
theorem existsUnique_isRoot_map_valuation_sub_lt (f : v.valuationSubring[X])
    (a₀ : v.valuationSubring)
    (hlt : v (f.eval a₀ : v.valuationSubring) < v (f.derivative.eval a₀ : v.valuationSubring) ^ 2) :
    ∃! a : K,
      (f.map v.valuationSubring.subtype).IsRoot a ∧
        v (a - (a₀ : K)) < v (f.derivative.eval a₀ : v.valuationSubring) := by
  obtain ⟨a, ha_root, ha_lt, -, -, huniq⟩ := v.hensel_rychlik_core f a₀ hlt
  exact ⟨(a : K), ⟨v.isRoot_map_subtype ha_root, ha_lt⟩, fun b ⟨hb_root, hb_lt⟩ ↦
    huniq b hb_root hb_lt⟩

/-- Bridge form of `existsUnique_isRoot_valuation_sub_lt` phrased directly with mapped polynomial
evaluations in `K[X]`. -/
theorem existsUnique_isRoot_valuation_sub_lt_of_map (f : v.valuationSubring[X])
    (a₀ : v.valuationSubring)
    (hlt : v ((f.map v.valuationSubring.subtype).eval (a₀ : K)) <
      v ((f.derivative.map v.valuationSubring.subtype).eval (a₀ : K)) ^ 2) :
    ∃! a : v.valuationSubring, f.IsRoot a ∧
      v ((a : K) - (a₀ : K)) < v ((f.derivative.map v.valuationSubring.subtype).eval (a₀ : K)) := by
  have h1 : (f.map v.valuationSubring.subtype).eval (a₀ : K) = (f.eval a₀ : v.valuationSubring) :=
    eval_map_apply v.valuationSubring.subtype a₀
  have h2 : (f.derivative.map v.valuationSubring.subtype).eval (a₀ : K) =
      (f.derivative.eval a₀ : v.valuationSubring) := eval_map_apply v.valuationSubring.subtype a₀
  rw [h1, h2] at hlt
  simpa only [h2] using v.existsUnique_isRoot_valuation_sub_lt f a₀ hlt

end HenselRychlik

end Valuation

namespace ValuationSubring

section HenselRychlikHelpers

variable {K : Type u} [Field K] (O : ValuationSubring K)

private noncomputable def equivValuationSubring : O ≃+* O.valuation.valuationSubring :=
  RingEquiv.subringCongr (congrArg ValuationSubring.toSubring O.valuationSubring_valuation.symm)

private theorem coe_equivValuationSubring (x : O) :
    ((equivValuationSubring O x : O.valuation.valuationSubring) : K) = (x : K) := rfl

private theorem coe_eval_map_equivValuationSubring (f : O[X]) (x : O) :
    (((f.map (equivValuationSubring O).toRingHom).eval (equivValuationSubring O x) :
      O.valuation.valuationSubring) : K) = ((f.eval x : O) : K) := by
  change (((f.map (equivValuationSubring O).toRingHom).eval
    ((equivValuationSubring O).toRingHom x) : O.valuation.valuationSubring) : K) = _
  rw [eval_map_apply]; rfl

private theorem coe_eval_derivative_map_equivValuationSubring (f : O[X]) (x : O) :
    (((f.map (equivValuationSubring O).toRingHom).derivative.eval (equivValuationSubring O x) :
      O.valuation.valuationSubring) : K) = ((f.derivative.eval x : O) : K) := by
  rw [derivative_map, coe_eval_map_equivValuationSubring]

private theorem isRoot_map_equivValuationSubring {f : O[X]} {x : O} (hx : f.IsRoot x) :
    (f.map (equivValuationSubring O).toRingHom).IsRoot (equivValuationSubring O x) := by
  change (f.map (equivValuationSubring O).toRingHom).eval
    ((equivValuationSubring O).toRingHom x) = 0
  rw [eval_map_apply, hx.eq_zero, map_zero]

private theorem map_lt_sq {f : O[X]} {a₀ : O}
    (hlt : O.valuation (f.eval a₀ : O) < O.valuation (f.derivative.eval a₀ : O) ^ 2) :
    O.valuation ((f.map (equivValuationSubring O).toRingHom).eval
      (equivValuationSubring O a₀) : O.valuation.valuationSubring) <
      O.valuation ((f.map (equivValuationSubring O).toRingHom).derivative.eval
        (equivValuationSubring O a₀) : O.valuation.valuationSubring) ^ 2 := by
  rwa [coe_eval_map_equivValuationSubring, coe_eval_derivative_map_equivValuationSubring]

private theorem map_ball_lt {f : O[X]} {a₀ a : O}
    (hball : O.valuation ((a : K) - (a₀ : K)) < O.valuation (f.derivative.eval a₀ : O)) :
    O.valuation ((equivValuationSubring O a : K) - (equivValuationSubring O a₀ : K)) <
      O.valuation ((f.map (equivValuationSubring O).toRingHom).derivative.eval
        (equivValuationSubring O a₀) : O.valuation.valuationSubring) := by
  rwa [coe_equivValuationSubring, coe_equivValuationSubring,
    coe_eval_derivative_map_equivValuationSubring]

end HenselRychlikHelpers

section HenselRychlik

variable {K : Type u} [Field K] (O : ValuationSubring K) [HenselianLocalRing O]

private instance instHenselianValuationSubringValuation :
    HenselianLocalRing O.valuation.valuationSubring := O.valuationSubring_valuation.symm ▸ ‹_›

/-- Specialization of the Hensel–Rychlík root-lifting theorem to `O.valuation` for any Henselian
valuation subring `O : ValuationSubring K`. -/
theorem existsUnique_isRoot_valuation_sub_lt (f : O[X]) (a₀ : O)
    (hlt : O.valuation (f.eval a₀ : O) < O.valuation (f.derivative.eval a₀ : O) ^ 2) :
    ∃! a : O, f.IsRoot a ∧ O.valuation ((a : K) - (a₀ : K)) <
      O.valuation (f.derivative.eval a₀ : O) := by
  obtain ⟨a', ⟨ha'_root, ha'_lt⟩, huniq⟩ := O.valuation.existsUnique_isRoot_valuation_sub_lt
    (f.map (equivValuationSubring O).toRingHom) (equivValuationSubring O a₀) (map_lt_sq O hlt)
  rw [coe_equivValuationSubring, coe_eval_derivative_map_equivValuationSubring] at ha'_lt
  refine ⟨(equivValuationSubring O).symm a', ⟨?_, ha'_lt⟩, fun b ⟨hb_root, hb_lt⟩ ↦ ?_⟩
  · apply (equivValuationSubring O).injective
    rw [map_zero]
    change (equivValuationSubring O).toRingHom (f.eval ((equivValuationSubring O).symm a')) = 0
    rw [← eval_map_apply (equivValuationSubring O).toRingHom,
      show (equivValuationSubring O).toRingHom ((equivValuationSubring O).symm a') = a' from
        (equivValuationSubring O).apply_symm_apply a']
    exact ha'_root
  · apply (equivValuationSubring O).injective
    rw [RingEquiv.apply_symm_apply]
    exact huniq (equivValuationSubring O b)
      ⟨isRoot_map_equivValuationSubring O hb_root, map_ball_lt O hb_lt⟩

/-- Exact distance formula for the Hensel–Rychlík root over a Henselian `O : ValuationSubring K`. -/
theorem valuation_sub_eq_div_of_isRoot {f : O[X]} {a₀ a : O}
    (hlt : O.valuation (f.eval a₀ : O) < O.valuation (f.derivative.eval a₀ : O) ^ 2)
    (ha : f.IsRoot a)
    (hball : O.valuation ((a : K) - (a₀ : K)) < O.valuation (f.derivative.eval a₀ : O)) :
    O.valuation ((a : K) - (a₀ : K)) =
      O.valuation (f.eval a₀ : O) / O.valuation (f.derivative.eval a₀ : O) := by
  have h := O.valuation.valuation_sub_eq_div_of_isRoot (map_lt_sq O hlt)
    (isRoot_map_equivValuationSubring O ha) (map_ball_lt O hball)
  rwa [coe_equivValuationSubring, coe_equivValuationSubring, coe_eval_map_equivValuationSubring,
    coe_eval_derivative_map_equivValuationSubring] at h

/-- Stability of `O.valuation (f'(a))` for the Hensel–Rychlík root over `O : ValuationSubring K`. -/
theorem valuation_derivative_eval_eq_of_isRoot {f : O[X]} {a₀ a : O}
    (hlt : O.valuation (f.eval a₀ : O) < O.valuation (f.derivative.eval a₀ : O) ^ 2)
    (ha : f.IsRoot a)
    (hball : O.valuation ((a : K) - (a₀ : K)) < O.valuation (f.derivative.eval a₀ : O)) :
    O.valuation (f.derivative.eval a : O) = O.valuation (f.derivative.eval a₀ : O) := by
  have h := O.valuation.valuation_derivative_eval_eq_of_isRoot (map_lt_sq O hlt)
    (isRoot_map_equivValuationSubring O ha) (map_ball_lt O hball)
  rwa [coe_eval_derivative_map_equivValuationSubring,
    coe_eval_derivative_map_equivValuationSubring] at h

/-- Ambient-field uniqueness of the Hensel–Rychlík root over `O : ValuationSubring K`. -/
theorem existsUnique_isRoot_map_valuation_sub_lt (f : O[X]) (a₀ : O)
    (hlt : O.valuation (f.eval a₀ : O) < O.valuation (f.derivative.eval a₀ : O) ^ 2) :
    ∃! a : K, (f.map O.subtype).IsRoot a ∧
      O.valuation (a - (a₀ : K)) < O.valuation (f.derivative.eval a₀ : O) := by
  have hf'_map : (f.map (equivValuationSubring O).toRingHom).map
      O.valuation.valuationSubring.subtype = f.map O.subtype := by
    rw [Polynomial.map_map]; rfl
  have h := O.valuation.existsUnique_isRoot_map_valuation_sub_lt
    (f.map (equivValuationSubring O).toRingHom) (equivValuationSubring O a₀) (map_lt_sq O hlt)
  rwa [hf'_map, coe_equivValuationSubring, coe_eval_derivative_map_equivValuationSubring] at h

end HenselRychlik

end ValuationSubring

/-! ### 4. Concrete Valuation Witnesses on `ℚ⸨X⸩` and `ℚ` -/

namespace LaurentSeries

/-- For any field `F`, the `X`-adic valuation subring `(Valued.v (R := F⸨X⸩)).valuationSubring`
(isomorphic to `F⟦X⟧`) is a Henselian local ring. -/
instance henselianLocalRing_valuationSubring (F : Type*) [Field F] :
    HenselianLocalRing (Valued.v (R := F⸨X⸩)).valuationSubring := by
  have hsub : (LaurentSeries.powerSeries_as_subring F : Subring F⸨X⸩) =
      (Valued.v (R := F⸨X⸩)).valuationSubring.toSubring :=
    TauCeti.Huber.LaurentSeries.powerSeries_as_subring_eq_integer F
  let e : F⟦X⟧ ≃+* (Valued.v (R := F⸨X⸩)).valuationSubring :=
    (LaurentSeries.powerSeriesEquivSubring F).trans (RingEquiv.subringCongr hsub)
  exact e.toRingHom.henselianLocalRing_of_surjective e.surjective

/-- Concrete non-unit-derivative Hensel–Rychlík witness over `ℚ⸨X⸩`: for
`f(Y) = Y^2 - 2 T Y - T^3` at `a₀ = 0`, `f'(0) = -2 T` is not a unit in `ℚ⟦T⟧`, yet
`v(f(0)) < v(f'(0)) ^ 2`, producing a unique nonzero root in the open ball `v(a) < v(f'(0))`. -/
theorem existsUnique_isRoot_nonunit_derivative_rat :
    let v : Valuation ℚ⸨X⸩ ℤᵐ⁰ := Valued.v
    let O := v.valuationSubring
    let T : O := ⟨((PowerSeries.X : ℚ⟦X⟧) : ℚ⸨X⸩), by
      rw [Valuation.mem_valuationSubring_iff, LaurentSeries.val_le_one_iff_eq_coe]
      exact ⟨PowerSeries.X, rfl⟩⟩
    let f : O[X] := X ^ 2 - C (2 * T) * X - C (T ^ 3)
    ¬ IsUnit (f.derivative.eval 0) ∧
      v (f.eval 0 : O) < v (f.derivative.eval 0 : O) ^ 2 ∧
      (∃! a : O, f.IsRoot a ∧ v (a : ℚ⸨X⸩) < v (f.derivative.eval 0 : O)) ∧
      ∃ a : O, f.IsRoot a ∧ a ≠ 0 ∧ v (a : ℚ⸨X⸩) = exp (-2 : ℤ) := by
  intro v O T f
  have hvT : v (T : ℚ⸨X⸩) = exp (-1 : ℤ) := by
    simpa [v, T] using LaurentSeries.valuation_X_pow (K := ℚ) 1
  have hvT3 : v ((T ^ 3 : O) : ℚ⸨X⸩) = exp (-3 : ℤ) := by
    simpa [v, T] using LaurentSeries.valuation_X_pow (K := ℚ) 3
  have hv_triv : v.IsTrivialOn ℚ := .of_le_one v fun q ↦
    (LaurentSeries.val_le_one_iff_eq_coe ℚ _).mpr ⟨algebraMap ℚ ℚ⟦X⟧ q, rfl⟩
  have hv2 : v (2 : ℚ⸨X⸩) = 1 := by
    rw [show (2 : ℚ⸨X⸩) = algebraMap ℚ ℚ⸨X⸩ 2 from (map_ofNat (algebraMap ℚ ℚ⸨X⸩) 2).symm]
    exact Valuation.IsTrivialOn.eq_one (2 : ℚ) (by decide : (2 : ℚ) ≠ 0)
  have hv_df0 : v (f.derivative.eval 0 : O) = exp (-1 : ℤ) := by
    rw [show f.derivative.eval 0 = -(2 * T) by simp [f, derivative_pow], NegMemClass.coe_neg,
      MulMemClass.coe_mul, Valuation.map_neg, map_mul]
    change v (2 : ℚ⸨X⸩) * v (T : ℚ⸨X⸩) = exp (-1 : ℤ)
    rw [hv2, hvT, one_mul]
  have hv_f0 : v (f.eval 0 : O) = exp (-3 : ℤ) := by
    rw [show f.eval 0 = -(T ^ 3) by simp [f], NegMemClass.coe_neg, Valuation.map_neg, hvT3]
  have hnot_unit : ¬ IsUnit (f.derivative.eval 0) := by
    rw [← mem_nonunits_iff, ← IsLocalRing.mem_maximalIdeal, v.mem_maximalIdeal_iff, hv_df0]; decide
  have hlt : v (f.eval 0 : O) < v (f.derivative.eval 0 : O) ^ 2 := by
    rw [hv_f0, hv_df0, sq, ← exp_add]; decide
  obtain ⟨a, ⟨ha_root, ha_ball⟩, huniq⟩ := v.existsUnique_isRoot_valuation_sub_lt f 0 hlt
  have hva : v (a : ℚ⸨X⸩) = exp (-2 : ℤ) := by
    simpa [hv_f0, hv_df0, ← exp_sub] using v.valuation_sub_eq_div_of_isRoot hlt ha_root ha_ball
  have ha_ne : a ≠ 0 := fun h0 ↦ WithZero.coe_ne_zero
    (hva.symm.trans (by rw [h0, ZeroMemClass.coe_zero, map_zero]))
  refine ⟨hnot_unit, hlt, ⟨a, ⟨ha_root, by simpa using ha_ball⟩, fun b ⟨hb, hbb⟩ ↦
    huniq b ⟨hb, by simpa using hbb⟩⟩, a, ha_root, ha_ne, hva⟩

end LaurentSeries

namespace ValuationSubring

section RatFiveWitness

private instance instFactPrimeFive : Fact (Nat.Prime 5) := ⟨by decide⟩

/-- The `5`-adic valuation subring `ℤ_{(5)}` of `ℚ`. -/
noncomputable def ratFiveValuationSubring : ValuationSubring ℚ :=
  let _ : Fact (Nat.Prime 5) := ⟨by decide⟩
  (Rat.padicValuation 5).valuationSubring

/-- Defining identity for `ValuationSubring.ratFiveValuationSubring`. -/
theorem ratFiveValuationSubring_def :
    let _ : Fact (Nat.Prime 5) := ⟨by decide⟩
    ratFiveValuationSubring = (Rat.padicValuation 5).valuationSubring := rfl

/-- A rational number `q : ℚ` lies in `ratFiveValuationSubring` iff `5` does not divide `q.den`. -/
@[simp, grind =]
theorem mem_ratFiveValuationSubring_iff {q : ℚ} : q ∈ ratFiveValuationSubring ↔ ¬ 5 ∣ q.den :=
  Rat.padicValuation_le_one_iff

/-- The maximal ideal of `ratFiveValuationSubring` is generated by `5`. -/
theorem maximalIdeal_ratFiveValuationSubring :
    maximalIdeal ratFiveValuationSubring = Ideal.span {(5 : ratFiveValuationSubring)} := by
  have hvO : (Rat.padicValuation 5).Integers ratFiveValuationSubring :=
    Valuation.valuationSubring.integers (Rat.padicValuation 5)
  ext x
  rw [Ideal.mem_span_singleton, hvO.dvd_iff_le]
  have hmax : x ∈ maximalIdeal ratFiveValuationSubring ↔ Rat.padicValuation 5 (x : ℚ) < 1 :=
    (Rat.padicValuation 5).mem_maximalIdeal_iff
  rw [hmax]
  have h5_coe : (algebraMap ratFiveValuationSubring ℚ) 5 = ((5 : ℕ) : ℚ) := map_ofNat _ 5
  have hx_coe : (algebraMap ratFiveValuationSubring ℚ) x = (x : ℚ) := rfl
  rw [hx_coe, h5_coe, Rat.padicValuation_self 5]
  induction Rat.padicValuation 5 (x : ℚ) using WithZero.recZeroCoe with
  | zero => exact ⟨fun _ ↦ zero_le, fun _ ↦ zero_lt_one⟩
  | coe a =>
    change exp (Multiplicative.toAdd a) < exp 0 ↔ exp (Multiplicative.toAdd a) ≤ exp (-1 : ℤ)
    rw [exp_lt_exp, exp_le_exp]; omega

/-- The quadratic polynomial `X ^ 2 - C 6 : ℚ[X]` is irreducible over `ℚ`. -/
theorem irreducible_X_sq_sub_six_rat : Irreducible (X ^ 2 - C 6 : ℚ[X]) := by
  have hmon : (X ^ 2 - C 6 : ℚ[X]).Monic := monic_X_pow_sub_C 6 (by decide)
  have hdeg : (X ^ 2 - C 6 : ℚ[X]).natDegree = 2 := natDegree_X_pow_sub_C (n := 2) (a := (6 : ℚ))
  rw [Monic.irreducible_iff_natDegree' hmon]
  refine ⟨fun h1 ↦ by
      have := congrArg Polynomial.natDegree h1; rw [hdeg, natDegree_one] at this; omega,
    fun p q _ hq hpq hmem ↦ ?_⟩
  rw [hdeg, Finset.mem_Ioc] at hmem
  have hq1 : q.natDegree = 1 := by omega
  have hq_eq : q = X + C (q.coeff 0) := by
    have h1 := eq_X_add_C_of_natDegree_le_one hq1.le
    rwa [← hq1, hq.coeff_natDegree, C_1, one_mul] at h1
  have hroot : (q.coeff 0) ^ 2 = 6 := by
    simpa [eval_sub, eval_pow, sub_eq_zero] using
      (show (X ^ 2 - C 6 : ℚ[X]).eval (-q.coeff 0) = 0 by rw [← hpq, hq_eq]; simp)
  set r : ℚ := q.coeff 0
  have hnum : r.num ^ 2 = 6 * (r.den : ℤ) ^ 2 := by
    apply Int.cast_injective (α := ℚ)
    push_cast
    calc (r.num : ℚ) ^ 2 = (r * r.den) ^ 2 := by rw [Rat.mul_den_eq_num]
      _ = r ^ 2 * r.den ^ 2 := by ring
      _ = 6 * r.den ^ 2 := by rw [hroot]
  have h2_dvd_sq : (2 : ℤ) ∣ r.num ^ 2 := ⟨3 * (r.den : ℤ) ^ 2, by linear_combination hnum⟩
  have h2_prime : Prime (2 : ℤ) := Nat.prime_iff_prime_int.mp Nat.prime_two
  obtain ⟨k, hk⟩ := h2_prime.dvd_of_dvd_pow h2_dvd_sq
  have hden_eq : 3 * (r.den : ℤ) ^ 2 = 2 * k ^ 2 := by
    have : (2 * k) ^ 2 = 6 * (r.den : ℤ) ^ 2 := hk ▸ hnum; linarith
  have h2_dvd_den : (2 : ℤ) ∣ (r.den : ℤ) := h2_prime.dvd_of_dvd_pow
    ((h2_prime.dvd_or_dvd ⟨k ^ 2, hden_eq⟩).resolve_left (by decide : ¬ ((2 : ℤ) ∣ 3)))
  exact Nat.not_coprime_of_dvd_of_dvd (by decide : 1 < 2)
    (Int.natCast_dvd.mp ⟨k, hk⟩) (Int.natCast_dvd_natCast.mp h2_dvd_den) r.reduced

private instance instFactIrreducibleXSqSubSixRat : Fact (Irreducible (X ^ 2 - C 6 : ℚ[X])) :=
  ⟨irreducible_X_sq_sub_six_rat⟩

/-- In the quadratic field extension `AdjoinRoot (X ^ 2 - C 6 : ℚ[X])` (`ℚ(√6)`), the prime `5`
splits (`6 ≡ 1^2 (mod 5)`), producing two distinct valuation subrings `W₁ ≠ W₂` both contracting to
`ratFiveValuationSubring`. -/
theorem exists_ne_comap_eq_ratFiveValuationSubring :
    let _ : Fact (Irreducible (X ^ 2 - C 6 : ℚ[X])) := ⟨irreducible_X_sq_sub_six_rat⟩
    ∃ W₁ W₂ : ValuationSubring (AdjoinRoot (X ^ 2 - C 6 : ℚ[X])), W₁ ≠ W₂ ∧
      W₁.comap (algebraMap ℚ (AdjoinRoot (X ^ 2 - C 6 : ℚ[X]))) = ratFiveValuationSubring ∧
      W₂.comap (algebraMap ℚ (AdjoinRoot (X ^ 2 - C 6 : ℚ[X]))) = ratFiveValuationSubring := by
  intro _
  set L := AdjoinRoot (X ^ 2 - C 6 : ℚ[X])
  set O := ratFiveValuationSubring
  let g : O[X] := X ^ 2 - C 6
  have hg_mon : g.Monic := monic_X_pow_sub_C 6 (by decide)
  have hg_map : g.map O.subtype = (X ^ 2 - C 6 : ℚ[X]) := by simp [g, map_ofNat]
  let φ : AdjoinRoot g →+* L := AdjoinRoot.map O.subtype g (X ^ 2 - C 6 : ℚ[X]) (hg_map ▸ dvd_rfl)
  have hφ_inj : Function.Injective φ := adjoinRoot_map_subtype_injective hg_mon hg_map
  have hker_le : ∀ Q : Ideal (AdjoinRoot g), RingHom.ker φ ≤ Q := fun Q x hx ↦
    hφ_inj (hx.trans φ.map_zero.symm) ▸ Q.zero_mem
  have hres5_zero : residue O (5 : O) = 0 :=
    (residue_eq_zero_iff _).mpr (maximalIdeal_ratFiveValuationSubring ▸ Ideal.subset_span rfl)
  have heval_pm : ∀ c : ResidueField O, c ^ 2 = 1 → eval₂ (residue O) c g = 0 := fun c hc ↦ by
    have h6 : (6 : O) = 1 + 5 := by norm_num
    rw [eval₂_sub, eval₂_pow, eval₂_X, eval₂_C, h6, map_add, map_one, hres5_zero, add_zero, hc,
      sub_self]
  let ψ₁ : AdjoinRoot g →+* ResidueField O := AdjoinRoot.lift (residue O) 1 (heval_pm 1 (one_pow 2))
  let ψ₂ : AdjoinRoot g →+* ResidueField O :=
    AdjoinRoot.lift (residue O) (-1) (heval_pm (-1) (by simp))
  obtain ⟨W₁, hW₁_mem, hW₁_non⟩ := φ.exists_valuationSubring_mem_and_image_subset_nonunits
    (RingHom.ker_isPrime ψ₁).ne_top (hker_le _)
  obtain ⟨W₂, hW₂_mem, hW₂_non⟩ := φ.exists_valuationSubring_mem_and_image_subset_nonunits
    (RingHom.ker_isPrime ψ₂).ne_top (hker_le _)
  have hcomap_W : ∀ (W : ValuationSubring L) (ψ : AdjoinRoot g →+* ResidueField O),
      ψ (AdjoinRoot.of g 5) = 0 → (∀ x, φ x ∈ W) →
        (∀ x ∈ RingHom.ker ψ, φ x ∈ W.nonunits) → W.comap (algebraMap ℚ L) = O := by
    intro W ψ hψ5 hmem hnon
    refine comap_eq_of_map_maximalIdeal_le (algebraMap O (AdjoinRoot g)) φ
      ?_ hmem hnon (algebraMap ℚ L) fun v ↦ by
        change algebraMap ℚ L (v : ℚ) =
          AdjoinRoot.map O.subtype g (X ^ 2 - C 6 : ℚ[X]) (hg_map ▸ dvd_rfl) (AdjoinRoot.of g v)
        rw [AdjoinRoot.map_of]; rfl
    rwa [maximalIdeal_ratFiveValuationSubring, Ideal.map_span, Set.image_singleton,
      Ideal.span_singleton_le_iff_mem, RingHom.mem_ker, AdjoinRoot.algebraMap_eq]
  have hW₁_comap : W₁.comap (algebraMap ℚ L) = O :=
    hcomap_W W₁ ψ₁ ((AdjoinRoot.lift_of _).trans hres5_zero) hW₁_mem hW₁_non
  have hW₂_comap : W₂.comap (algebraMap ℚ L) = O :=
    hcomap_W W₂ ψ₂ ((AdjoinRoot.lift_of _).trans hres5_zero) hW₂_mem hW₂_non
  have hne : W₁ ≠ W₂ := by
    intro hEq
    have h1_non : φ (AdjoinRoot.root g - 1) ∈ W₂.nonunits := hEq ▸ hW₁_non _ (by
      rw [RingHom.mem_ker, map_sub, map_one]
      exact (sub_eq_zero.mpr (AdjoinRoot.lift_root (heval_pm 1 (one_pow 2)))))
    have h2_non : φ (AdjoinRoot.root g + 1) ∈ W₂.nonunits := hW₂_non _ (by
      rw [RingHom.mem_ker, map_add, map_one]
      change AdjoinRoot.lift (residue O) (-1) _ (AdjoinRoot.root g) + 1 = 0
      rw [AdjoinRoot.lift_root, neg_add_cancel])
    have hdiff : φ (AdjoinRoot.root g + 1) - φ (AdjoinRoot.root g - 1) = algebraMap ℚ L 2 := by
      rw [← map_sub, show (AdjoinRoot.root g + 1) - (AdjoinRoot.root g - 1) = 2 by ring, map_ofNat]
      exact (map_ofNat (algebraMap ℚ L) 2).symm
    have htwo_Q : (2 : ℚ) ∈ O.nonunits := by
      rw [← hW₂_comap, mem_nonunits_comap, ← hdiff]
      exact W₂.nonunits.sub_mem h2_non h1_non
    exact (O.mem_nonunits_iff_or.mp htwo_Q).elim (by norm_num) fun hnot ↦
      hnot (mem_ratFiveValuationSubring_iff.mpr (by norm_num))
  exact ⟨W₁, W₂, hne, hW₁_comap, hW₂_comap⟩

/-- The `5`-adic valuation subring `ℤ_{(5)}` of `ℚ` is not a Henselian local ring. -/
theorem not_henselianLocalRing_ratFiveValuationSubring :
    ¬ HenselianLocalRing ratFiveValuationSubring := by
  intro hO
  let L := AdjoinRoot (X ^ 2 - C 6 : ℚ[X])
  have := (AdjoinRoot.powerBasis irreducible_X_sq_sub_six_rat.ne_zero).finite
  obtain ⟨W₁, W₂, hne, hW₁, hW₂⟩ := exists_ne_comap_eq_ratFiveValuationSubring
  exact hne (eq_of_comap_eq ratFiveValuationSubring hW₁ hW₂)

end RatFiveWitness

end ValuationSubring
