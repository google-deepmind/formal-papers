module

public import PaperLib.RingTheory.HahnSeries.ValuationSubring
public import PaperLib.RingTheory.Henselian.Valuation
public import PaperLib.RingTheory.Valuation.FundamentalInequality
public import PaperLib.RingTheory.Valuation.Ramification.Ostrowski
public import Mathlib.FieldTheory.IsAlgClosed.Basic
public import Mathlib.RingTheory.Valuation.RankOne

import PaperLib.RingTheory.Valuation.Ramification.Basic

/-!
# Defectless, Divisible, Rank-One, and Non-Discrete Valuation Subrings

This module develops the foundational structural predicates on valuation subrings of arbitrary
fields: defectlessness (equality in the fundamental inequality over all finite extensions),
divisibility and $p$-divisibility of the value group, rank-one (multiplicatively Archimedean)
valuations, and non-discrete value groups together with density in $(0, \infty)$ under the
canonical rank-one homomorphism, proved under standard Lean axioms. Declarations extend Mathlib's
`ValuationSubring` and `HahnSeries` namespaces to support dot notation.

## Main declarations

- **Defectlessness**: `ValuationSubring.instHasExtensionAlgebraicExtension`,
  `ValuationSubring.IsDefectless`, `ValuationSubring.isDefectless_def`,
  `ValuationSubring.isDefectless_iff`,
  `ValuationSubring.isDefectless_iff_ramificationIndex_mul_residueDegree_eq`,
  `ValuationSubring.isDefectless_iff_henselianDefect_eq_one`,
  `ValuationSubring.isDefectless_algebraicExtension`,
  `ValuationSubring.isDefectless_of_isAlgClosed`, `ValuationSubring.isDefectless_top`,
  `ValuationSubring.isDefectless_iff_of_ringEquiv`, `ValuationSubring.isDefectless_top_rat`.
- **Value-group divisibility**: `ValuationSubring.IsDivisibleValueGroup`,
  `ValuationSubring.isDivisibleValueGroup_def`, `ValuationSubring.isDivisibleValueGroup_iff`,
  `ValuationSubring.IsPDivisibleValueGroup`, `ValuationSubring.isPDivisibleValueGroup_def`,
  `ValuationSubring.isPDivisibleValueGroup_iff`,
  `ValuationSubring.IsDivisibleValueGroup.isPDivisibleValueGroup`,
  `ValuationSubring.isPDivisibleValueGroup_iff_of_ringEquiv`,
  `ValuationSubring.isDivisibleValueGroup_iff_of_ringEquiv`.
- **Rank-one and non-discrete valuations**: `ValuationSubring.HasRankOne`,
  `ValuationSubring.hasRankOne_def`, `ValuationSubring.hasRankOne_iff`,
  `ValuationSubring.hasRankOne_iff_ne_top_and_mulArchimedean`,
  `ValuationSubring.eq_of_le_of_ne_top_of_hasRankOne`,
  `ValuationSubring.hasRankOne_of_comap_eq`, `ValuationSubring.hasRankOne_algebraicExtension`,
  `ValuationSubring.IsNonDiscrete`, `ValuationSubring.isNonDiscrete_def`,
  `ValuationSubring.isNonDiscrete_iff`, `ValuationSubring.IsNonDiscrete.exists_between`,
  `ValuationSubring.IsNonDiscrete.exists_rankOne_hom_between`,
  `HahnSeries.hasRankOne_valuationSubring_rat_rat`,
  `HahnSeries.isNonDiscrete_valuationSubring_rat_rat`.

## References

* Gessica Alecci, Ihsane Hadeg, Franziska Jahnke, Margarete Ketelsen, Isabella Negrini,
  *Definability via the tilting correspondence*, arXiv:2605.23466 (2026) (source licensed under
  CC BY 4.0).
-/

public section

open Polynomial IsLocalRing
open scoped NNReal

universe u

namespace ValuationSubring

/-! ### 0. Shared Extension and Value-Group Helpers -/

section SharedHelpers

/-- Any valuation subring `B` of `L` with `B.comap (algebraMap K L) = A` extends `A.valuation`. -/
theorem hasExtension_of_comap_eq {K L : Type*} [Field K] [Field L] [Algebra K L]
    {A : ValuationSubring K} {B : ValuationSubring L} (hAB : B.comap (algebraMap K L) = A) :
    A.valuation.HasExtension B.valuation :=
  (A.hasExtension_valuation_iff B).mpr ((A.mem_extensions_iff).mpr hAB)

/-- Every algebraic extension of an algebraically closed field has surjective `algebraMap`. -/
theorem algebraMap_surjective_of_isAlgClosed {K L : Type*} [Field K] [Field L]
    [Algebra K L] [IsAlgClosed K] [Algebra.IsAlgebraic K L] :
    Function.Surjective (algebraMap K L) := fun x ↦ by
  have hint : IsIntegral K x := Algebra.IsIntegral.isIntegral x
  have hirr : Irreducible (minpoly K x) := minpoly.irreducible hint
  have hdeg : (minpoly K x).degree = 1 := IsAlgClosed.degree_eq_one_of_irreducible K hirr
  obtain ⟨a, ha⟩ := Polynomial.exists_root_of_degree_eq_one hdeg
  obtain ⟨q, hq⟩ := Polynomial.dvd_iff_isRoot.mpr ha
  have hq0 : q ≠ 0 := fun h0 ↦ hirr.ne_zero (by simp [hq, h0])
  have hndeg : (minpoly K x).natDegree = 1 :=
    (Polynomial.degree_eq_iff_natDegree_eq hirr.ne_zero).mp hdeg
  have hqdeg : q.natDegree = 0 := by
    have h1 := congrArg Polynomial.natDegree hq
    rw [hndeg, Polynomial.natDegree_mul (Polynomial.X_sub_C_ne_zero a) hq0,
      Polynomial.natDegree_X_sub_C] at h1
    omega
  have hq_eq : q = 1 := by
    have hlc := congrArg Polynomial.leadingCoeff hq
    rw [(minpoly.monic hint).leadingCoeff, Polynomial.leadingCoeff_mul,
      Polynomial.leadingCoeff_X_sub_C, one_mul, Polynomial.leadingCoeff, hqdeg] at hlc
    rw [Polynomial.eq_C_of_natDegree_eq_zero hqdeg, ← hlc, map_one]
  refine ⟨a, ?_⟩
  have h0 := minpoly.aeval K x
  rw [hq, hq_eq, mul_one, map_sub, aeval_X, aeval_C, sub_eq_zero] at h0
  exact h0.symm

/-- Along an algebraic field extension `L / K`, any valuation subring `B` extending `⊤` is `⊤`. -/
theorem eq_top_of_comap_eq_top {K L : Type*} [Field K] [Field L] [Algebra K L]
    [Algebra.IsAlgebraic K L] {B : ValuationSubring L} (hB : B.comap (algebraMap K L) = ⊤) :
    B = ⊤ := by
  ext x
  simp only [mem_top, iff_true]
  by_contra hx
  have hx0 : x ≠ 0 := fun h0 ↦ hx (h0 ▸ B.zero_mem)
  have hxi : x⁻¹ ∈ B := (B.mem_or_inv_mem x).resolve_left hx
  obtain ⟨p, hpm, hpe⟩ := Algebra.IsIntegral.isIntegral (R := K) x
  let d := p.natDegree
  have hsum : x ^ d + ∑ i ∈ Finset.range d, algebraMap K L (p.coeff i) * x ^ i = 0 := by
    have haev := Polynomial.aeval_eq_sum_range (p := p) x
    have hpe' : (Polynomial.aeval x) p = 0 := hpe
    rw [hpe', Finset.sum_range_succ, show p.coeff d = 1 from hpm.coeff_natDegree, one_smul,
      add_comm] at haev
    simpa [Algebra.smul_def] using haev.symm
  have hd0 : d ≠ 0 := by
    rintro hd
    rw [hd, Finset.range_zero, Finset.sum_empty, add_zero, pow_zero] at hsum
    exact one_ne_zero hsum
  have h1 : (1 : L) = (-∑ i ∈ Finset.range d,
      algebraMap K L (p.coeff i) * (x⁻¹) ^ (d - 1 - i)) * x⁻¹ := by
    have hmul := congrArg (fun z ↦ z * (x⁻¹) ^ d) hsum
    simp only [zero_mul, add_mul, Finset.sum_mul] at hmul
    have hxd : x ^ d * (x⁻¹) ^ d = 1 := by rw [← mul_pow, mul_inv_cancel₀ hx0, one_pow]
    have hterm : ∀ i ∈ Finset.range d,
        algebraMap K L (p.coeff i) * x ^ i * (x⁻¹) ^ d =
          algebraMap K L (p.coeff i) * (x⁻¹) ^ (d - 1 - i) * x⁻¹ := fun i hi ↦ by
      have hid : i + (d - 1 - i) + 1 = d := by have := Finset.mem_range.mp hi; omega
      conv_lhs => rw [← hid, pow_succ, pow_add]
      have hxi_pow : x ^ i * (x⁻¹) ^ i = 1 := by rw [← mul_pow, mul_inv_cancel₀ hx0, one_pow]
      calc
        algebraMap K L (p.coeff i) * x ^ i * ((x⁻¹) ^ i * (x⁻¹) ^ (d - 1 - i) * x⁻¹)
            = algebraMap K L (p.coeff i) * (x ^ i * (x⁻¹) ^ i) * (x⁻¹) ^ (d - 1 - i) * x⁻¹ := by
              ring
        _ = algebraMap K L (p.coeff i) * (x⁻¹) ^ (d - 1 - i) * x⁻¹ := by rw [hxi_pow, mul_one]
    rw [hxd, Finset.sum_congr rfl hterm, ← Finset.sum_mul] at hmul
    exact (eq_neg_of_add_eq_zero_left hmul).trans (neg_mul _ _).symm
  have hq_mem : (-∑ i ∈ Finset.range d, algebraMap K L (p.coeff i) * (x⁻¹) ^ (d - 1 - i)) ∈ B :=
    B.toSubring.neg_mem (B.toSubring.sum_mem fun i _ ↦ B.toSubring.mul_mem
      (mem_comap.mp (hB.symm ▸ mem_top (p.coeff i))) (B.toSubring.pow_mem hxi _))
  have hx_mem : x = -∑ i ∈ Finset.range d, algebraMap K L (p.coeff i) * (x⁻¹) ^ (d - 1 - i) := by
    have hmul := congrArg (· * x) h1
    simpa [mul_assoc, inv_mul_cancel₀ hx0] using hmul
  exact hx (hx_mem ▸ hq_mem)

/-- Order-reflection of positive powers in a linearly ordered commutative group. -/
theorem pow_le_pow_iff_le_of_pos {G : Type*} [CommGroup G] [LinearOrder G]
    [IsOrderedMonoid G] {n : ℕ} (hn : 0 < n) {x y : G} : x ^ n ≤ y ^ n ↔ x ≤ y := by
  refine ⟨fun h ↦ ?_, fun h ↦ pow_le_pow_left h n⟩
  by_contra hlt
  push Not at hlt
  have hpow : ∀ m : ℕ, y ^ (m + 1) < x ^ (m + 1) := fun m ↦ by
    induction m with
    | zero => simpa using hlt
    | succ k ih =>
      rw [pow_succ y (k + 1), pow_succ x (k + 1)]
      exact mul_lt_mul_of_lt_of_lt ih hlt
  obtain ⟨m, rfl⟩ := Nat.exists_eq_succ_of_ne_zero hn.ne'
  exact not_lt_of_ge h (hpow m)

/-- Every `e`-th power in `B.ValueGroupˣ` lies in the image of `ValueGroup.unitMap A B`, where
`e = (B.valueGroupSubgroup K).index`. -/
theorem pow_index_mem_range_unitMap {K L : Type*} [Field K] [Field L] [Algebra K L]
    [FiniteDimensional K L] {A : ValuationSubring K} {B : ValuationSubring L}
    [A.valuation.HasExtension B.valuation] (g : B.ValueGroupˣ) :
    g ^ (B.valueGroupSubgroup K).index ∈
      (ValueGroup.unitMap A B : A.ValueGroupˣ →* B.ValueGroupˣ).range := by
  rw [ValueGroup.range_unitMap_eq_valueGroupSubgroup]
  have _ : (B.valueGroupSubgroup K).FiniteIndex := B.finiteIndex_valueGroupSubgroup
  have _ : Finite (B.ValueGroupˣ ⧸ B.valueGroupSubgroup K) :=
    Subgroup.finite_quotient_of_finiteIndex
  cases nonempty_fintype (B.ValueGroupˣ ⧸ B.valueGroupSubgroup K)
  have hcard : (B.valueGroupSubgroup K).index =
      Fintype.card (B.ValueGroupˣ ⧸ B.valueGroupSubgroup K) := by
    rw [Subgroup.index_eq_card, Nat.card_eq_fintype_card]
  have h1 : (QuotientGroup.mk g : B.ValueGroupˣ ⧸ B.valueGroupSubgroup K) ^
      (B.valueGroupSubgroup K).index = 1 := by
    rw [hcard]; exact pow_card_eq_one
  rw [← QuotientGroup.mk_pow] at h1
  exact (QuotientGroup.eq_one_iff _).mp h1

/-- Ring isomorphism `A ≃+* B` induced by a field isomorphism `e : K ≃+* L` with
`B.comap e.toRingHom = A`. -/
@[expose]
noncomputable def ringEquivOfComap {K L : Type*} [Field K] [Field L] (e : K ≃+* L)
    {A : ValuationSubring K} {B : ValuationSubring L} (he : B.comap e.toRingHom = A) :
    A ≃+* B where
  toFun a := ⟨e a.val, he ▸ a.property⟩
  invFun b := ⟨e.symm b.val, by rw [← he, mem_comap]; simp⟩
  left_inv a := Subtype.ext (e.symm_apply_apply a.val)
  right_inv b := Subtype.ext (e.apply_symm_apply b.val)
  map_mul' x y := Subtype.ext (map_mul e x.val y.val)
  map_add' x y := Subtype.ext (map_add e x.val y.val)

theorem ringEquivOfComap_def {K L : Type*} [Field K] [Field L] (e : K ≃+* L)
    {A : ValuationSubring K} {B : ValuationSubring L} (he : B.comap e.toRingHom = A) (a : A) :
    (ringEquivOfComap e he a : L) = e a.val := by rfl

/-- Multiplicative isomorphism `A.ValueGroupˣ ≃* B.ValueGroupˣ` induced by `e : K ≃+* L` with
`B.comap e.toRingHom = A`. -/
@[expose]
noncomputable def valueGroupUnitsEquivOfRingEquiv {K L : Type*} [Field K] [Field L]
    (e : K ≃+* L) {A : ValuationSubring K} {B : ValuationSubring L}
    (he : B.comap e.toRingHom = A) : A.ValueGroupˣ ≃* B.ValueGroupˣ := by
  let _ : Algebra K L := RingHom.toAlgebra e.toRingHom
  have _ : A.valuation.HasExtension B.valuation := hasExtension_of_comap_eq he
  refine MulEquiv.ofBijective (ValueGroup.unitMap A B : A.ValueGroupˣ →* B.ValueGroupˣ) ⟨?_, ?_⟩
  · intro u₁ u₂ h
    have hv := congrArg Units.val h
    simp only [MonoidHom.coe_ofClass, ValueGroup.coe_unitMap] at hv
    exact Units.ext ((ValueGroup.map_strictMono A B).injective hv)
  · intro v
    obtain ⟨y, hy⟩ := B.valuation_surjective (v : B.ValueGroup)
    have hy0 : y ≠ 0 := by rintro rfl; exact v.ne_zero (by simpa using hy.symm)
    refine ⟨Units.mk0 (A.valuation (e.symm y))
      (A.valuation.ne_zero_iff.mpr (by simpa using hy0)), Units.ext ?_⟩
    rw [MonoidHom.coe_ofClass, ValueGroup.coe_unitMap, Units.val_mk0, ValueGroup.map_valuation]
    change B.valuation (e (e.symm y)) = (v : B.ValueGroup)
    rw [e.apply_symm_apply, hy]

theorem valueGroupUnitsEquivOfRingEquiv_def {K L : Type*} [Field K] [Field L]
    (e : K ≃+* L) {A : ValuationSubring K} {B : ValuationSubring L}
    (he : B.comap e.toRingHom = A) :
    (valueGroupUnitsEquivOfRingEquiv e he).toFun =
      let _ : Algebra K L := RingHom.toAlgebra e.toRingHom
      have _ : A.valuation.HasExtension B.valuation := hasExtension_of_comap_eq he
      (ValueGroup.unitMap A B : A.ValueGroupˣ →* B.ValueGroupˣ) := by rfl

private theorem henselianDefect_congr_right {K L : Type*} [Field K] [Field L] [Algebra K L]
    {A : ValuationSubring K} {B₁ B₂ : ValuationSubring L} (h₁ : B₁.comap (algebraMap K L) = A)
    (h₂ : B₂.comap (algebraMap K L) = A) (hB : B₁ = B₂) :
    henselianDefect h₁ = henselianDefect h₂ := by
  subst hB; rfl

private theorem ramificationIndexOver_and_residueDegreeOver_of_ringEquiv_base
    {K L M : Type*} [Field K] [Field L] [Field M] [Algebra L M] (e : K ≃+* L)
    (C : ValuationSubring M) :
    let _ : Algebra K M := RingHom.toAlgebra ((algebraMap L M).comp e.toRingHom)
    C.ramificationIndexOver K = C.ramificationIndexOver L ∧
      C.residueDegreeOver K = C.residueDegreeOver L := by
  let _ : Algebra K M := RingHom.toAlgebra ((algebraMap L M).comp e.toRingHom)
  constructor
  · rw [ramificationIndexOver_def, ramificationIndexOver_def]
    congr 1; ext g
    rw [mem_valueGroupSubgroup_iff, mem_valueGroupSubgroup_iff]
    refine ⟨fun ⟨k, hk, hgk⟩ ↦ ⟨e k, by simpa using hk, hgk⟩,
      fun ⟨l, hl, hgl⟩ ↦ ⟨e.symm l, by simpa using hl, by
        change C.valuation (algebraMap L M (e (e.symm l))) = (g : C.ValueGroup)
        rw [e.apply_symm_apply, hgl]⟩⟩
  · rw [residueDegreeOver_def, residueDegreeOver_def]
    have hsub : (C.comap (algebraMap L M)).comap e.toRingHom = C.comap (algebraMap K M) := by
      ext k; rfl
    let eRes : ResidueField (C.comap (algebraMap K M)) ≃+*
        ResidueField (C.comap (algebraMap L M)) :=
      ResidueField.mapEquiv (ringEquivOfComap e hsub)
    have hcomm : (algebraMap (ResidueField (C.comap (algebraMap L M))) (ResidueField C)).comp
        eRes.toRingHom =
        (RingEquiv.refl (ResidueField C)).toRingHom.comp
          (algebraMap (ResidueField (C.comap (algebraMap K M))) (ResidueField C)) :=
      RingHom.ext fun r ↦ by
        obtain ⟨a, rfl⟩ := residue_surjective r
        change algebraMap _ _ (eRes (residue _ a)) = algebraMap _ _ (residue _ a)
        rw [ResidueField.mapEquiv_apply, ResidueField.map_residue,
          ResidueField.algebraMap_residue, ResidueField.algebraMap_residue]
        rfl
    exact Algebra.finrank_eq_of_equiv_equiv eRes (RingEquiv.refl (ResidueField C)) hcomm

private theorem finiteDimensional_of_ringEquiv_base {K L M : Type*} [Field K] [Field L] [Field M]
    [Algebra L M] [FiniteDimensional L M] (e : K ≃+* L) :
    let _ : Algebra K M := RingHom.toAlgebra ((algebraMap L M).comp e.toRingHom)
    FiniteDimensional K M := by
  let _ : Algebra K M := RingHom.toAlgebra ((algebraMap L M).comp e.toRingHom)
  let _ : Algebra K L := RingHom.toAlgebra e.toRingHom
  have _ : IsScalarTower K L M := IsScalarTower.of_algebraMap_eq' rfl
  let leq : K ≃ₗ[K] L :=
    { toFun := e, invFun := e.symm, left_inv := e.symm_apply_apply,
      right_inv := e.apply_symm_apply, map_add' := map_add e,
      map_smul' := fun k x ↦ by change e (k * x) = e k * e x; rw [map_mul] }
  have _ : FiniteDimensional K L := Module.Finite.equiv leq
  exact FiniteDimensional.trans K L M

end SharedHelpers

/-! ### 1. Defectlessness -/

section Defectless

/-- Over a Henselian valuation subring `A`, the unique extension `A.algebraicExtension L`
satisfies `A.valuation.HasExtension (A.algebraicExtension L).valuation`. -/
instance instHasExtensionAlgebraicExtension {K L : Type*} [Field K] [Field L] [Algebra K L]
    [Algebra.IsAlgebraic K L] (A : ValuationSubring K) [HenselianLocalRing A] :
    A.valuation.HasExtension (A.algebraicExtension L).valuation :=
  hasExtension_of_comap_eq (A.comap_algebraicExtension (L := L))

/-- A valuation subring `A ⊆ K` is *defectless* (also called *stable*) if for every finite field
extension `L / K` the fundamental inequality is an equality:
`∑ B ∈ A.extensions L, e(B / A) * f(B / A) = [L : K]`. -/
@[expose]
def IsDefectless {K : Type u} [Field K] (A : ValuationSubring K) : Prop :=
  ∀ (L : Type u) [Field L] [Algebra K L] [FiniteDimensional K L],
    ∑ B ∈ (A.finite_extensions (L := L)).toFinset,
      B.ramificationIndexOver K * B.residueDegreeOver K = Module.finrank K L

/-- Definitional unfolding of `ValuationSubring.IsDefectless`. -/
theorem isDefectless_def {K : Type u} [Field K] (A : ValuationSubring K) :
    A.IsDefectless =
      ∀ (L : Type u) [Field L] [Algebra K L] [FiniteDimensional K L],
        ∑ B ∈ (A.finite_extensions (L := L)).toFinset,
          B.ramificationIndexOver K * B.residueDegreeOver K = Module.finrank K L := by rfl

/-- Characterization of `ValuationSubring.IsDefectless`. -/
theorem isDefectless_iff {K : Type u} [Field K] {A : ValuationSubring K} :
    A.IsDefectless ↔
      ∀ (L : Type u) [Field L] [Algebra K L] [FiniteDimensional K L],
        ∑ B ∈ (A.finite_extensions (L := L)).toFinset,
          B.ramificationIndexOver K * B.residueDegreeOver K = Module.finrank K L := by
  exact Iff.rfl

private theorem toFinset_extensions_eq_singleton {K L : Type*} [Field K] [Field L] [Algebra K L]
    [FiniteDimensional K L] (A : ValuationSubring K) [HenselianLocalRing A] :
    (A.finite_extensions (L := L)).toFinset = {A.algebraicExtension L} := by
  ext B
  simp only [Set.Finite.mem_toFinset, mem_extensions_iff, Finset.mem_singleton,
    A.eq_algebraicExtension_iff]

/-- A Henselian valuation subring `A` is defectless if and only if every finite extension `L / K`
satisfies `e(O_L / A) * f(O_L / A) = [L : K]` for the unique extension `O_L`. -/
theorem isDefectless_iff_ramificationIndex_mul_residueDegree_eq {K : Type u} [Field K]
    (A : ValuationSubring K) [HenselianLocalRing A] :
    A.IsDefectless ↔
      ∀ (L : Type u) [Field L] [Algebra K L] [FiniteDimensional K L],
        A.ramificationIndex (A.algebraicExtension L) * A.residueDegree (A.algebraicExtension L) =
          Module.finrank K L := by
  rw [isDefectless_iff]
  refine forall_congr' fun L ↦ forall_congr' fun _ ↦ forall_congr' fun _ ↦ forall_congr' fun _ ↦ ?_
  rw [toFinset_extensions_eq_singleton, Finset.sum_singleton,
    A.ramificationIndex_eq_ramificationIndexOver, A.residueDegree_eq_residueDegreeOver]

/-- A Henselian valuation subring `A` is defectless if and only if the Henselian defect of every
finite extension `L / K` equals `1`. -/
theorem isDefectless_iff_henselianDefect_eq_one {K : Type u} [Field K] (A : ValuationSubring K)
    [HenselianLocalRing A] :
    A.IsDefectless ↔
      ∀ (L : Type u) [Field L] [Algebra K L] [FiniteDimensional K L],
        ValuationSubring.henselianDefect (A.comap_algebraicExtension (L := L)) = 1 := by
  rw [isDefectless_iff_ramificationIndex_mul_residueDegree_eq]
  refine forall_congr' fun L ↦ forall_congr' fun _ ↦ forall_congr' fun _ ↦ forall_congr' fun _ ↦ ?_
  have host := finrank_eq_henselianDefect_mul (A.comap_algebraicExtension (L := L))
  rw [extRamificationIndex_eq_ramificationIndex, inertiaDegree_eq_residueDegree, mul_assoc] at host
  have hpos : 0 < A.ramificationIndex (A.algebraicExtension L) *
      A.residueDegree (A.algebraicExtension L) :=
    Nat.mul_pos (A.ramificationIndex_pos _) (A.residueDegree_pos _)
  constructor
  · intro heq
    exact Nat.eq_of_mul_eq_mul_right hpos (by rw [one_mul, ← host, heq])
  · intro hd
    rw [host, hd, one_mul]

/-- If `A` is Henselian and defectless, then its unique extension to any finite extension `L / K`
is again defectless. -/
theorem isDefectless_algebraicExtension {K L : Type u} [Field K] [Field L] [Algebra K L]
    [FiniteDimensional K L] {A : ValuationSubring K} [HenselianLocalRing A]
    (hA : A.IsDefectless) : (A.algebraicExtension L).IsDefectless := by
  rw [isDefectless_iff_henselianDefect_eq_one] at hA ⊢
  intro M _ _ _
  let _ : Algebra K M := Algebra.compHom M (algebraMap K L)
  have _ : IsScalarTower K L M := IsScalarTower.of_algebraMap_eq' rfl
  have _ : FiniteDimensional K M := FiniteDimensional.trans K L M
  have hAC : ((A.algebraicExtension L).algebraicExtension M).comap (algebraMap K M) = A := by
    rw [IsScalarTower.algebraMap_eq K L M, ← ValuationSubring.comap_comap,
      (A.algebraicExtension L).comap_algebraicExtension, A.comap_algebraicExtension]
  have hEq : (A.algebraicExtension L).algebraicExtension M = A.algebraicExtension M :=
    (A.eq_algebraicExtension_iff).mpr hAC
  have htower := henselianDefect_tower (A.comap_algebraicExtension (L := L))
    ((A.algebraicExtension L).comap_algebraicExtension (L := M)) hAC
  have hdKM : henselianDefect hAC = 1 :=
    (henselianDefect_congr_right hAC (A.comap_algebraicExtension (L := M)) hEq).trans (hA M)
  rw [hdKM, hA L, one_mul] at htower
  exact htower.symm

/-- Every valuation subring of an algebraically closed field is defectless. -/
theorem isDefectless_of_isAlgClosed {K : Type u} [Field K] [IsAlgClosed K]
    (A : ValuationSubring K) : A.IsDefectless := by
  rw [isDefectless_iff]
  intro L _ _ _
  let e : K ≃ₗ[K] L := LinearEquiv.ofBijective (Algebra.linearMap K L)
    ⟨(algebraMap K L).injective, algebraMap_surjective_of_isAlgClosed⟩
  have hfin : Module.finrank K L = 1 := by rw [← e.finrank_eq, Module.finrank_self]
  refine le_antisymm (A.toFinset_sum_ramificationIndex_mul_residueDegree_le_finrank) ?_
  rw [hfin]
  obtain ⟨B, hB⟩ := A.extensions_nonempty (L := L)
  have hBmem : B ∈ (A.finite_extensions (L := L)).toFinset :=
    (A.finite_extensions (L := L)).mem_toFinset.mpr hB
  have hterm : 1 ≤ B.ramificationIndexOver K * B.residueDegreeOver K := by
    have _ : A.valuation.HasExtension B.valuation := (A.hasExtension_valuation_iff B).mpr hB
    rw [← A.ramificationIndex_eq_ramificationIndexOver B,
      ← A.residueDegree_eq_residueDegreeOver B]
    exact Nat.mul_pos (A.ramificationIndex_pos B) (A.residueDegree_pos B)
  exact hterm.trans (Finset.single_le_sum (f := fun C : ValuationSubring L ↦
    C.ramificationIndexOver K * C.residueDegreeOver K) (fun _ _ ↦ Nat.zero_le _) hBmem)

/-- The trivial valuation subring `⊤` on any field `K` is defectless. -/
theorem isDefectless_top {K : Type u} [Field K] : (⊤ : ValuationSubring K).IsDefectless := by
  rw [isDefectless_iff]
  intro L _ _ _
  have hset : ((⊤ : ValuationSubring K).finite_extensions (L := L)).toFinset = {⊤} := by
    ext B
    simp only [Set.Finite.mem_toFinset, mem_extensions_iff, Finset.mem_singleton]
    exact ⟨eq_top_of_comap_eq_top, fun h ↦ by subst h; ext x; simp⟩
  rw [hset, Finset.sum_singleton]
  have htop_e : (⊤ : ValuationSubring L).ramificationIndexOver K = 1 := by
    rw [ramificationIndexOver_def, Subgroup.index_eq_one]
    have _ : Subsingleton (⊤ : ValuationSubring L).ValueGroupˣ :=
      (ValuationSubring.eq_top_iff_subsingleton_units (A := (⊤ : ValuationSubring L))).mp rfl
    ext g; simp [Subsingleton.elim g 1]
  have htop_f : (⊤ : ValuationSubring L).residueDegreeOver K = Module.finrank K L := by
    rw [residueDegreeOver_def]
    let topEquiv (F : Type u) [Field F] (S : ValuationSubring F) (hS : S = ⊤) : S ≃+* F :=
      { toFun := Subtype.val, invFun := fun x ↦ ⟨x, hS ▸ mem_top x⟩,
        left_inv := fun _ ↦ rfl, right_inv := fun _ ↦ rfl,
        map_mul' := fun _ _ ↦ rfl, map_add' := fun _ _ ↦ rfl }
    let fieldResEquiv (F : Type u) [Field F] : F ≃+* ResidueField F :=
      RingEquiv.ofBijective (IsLocalRing.residue F)
        ⟨(IsLocalRing.residue F).injective, IsLocalRing.residue_surjective⟩
    have hcom : (⊤ : ValuationSubring L).comap (algebraMap K L) = ⊤ := by ext x; simp
    let eK : ResidueField ((⊤ : ValuationSubring L).comap (algebraMap K L)) ≃+* K :=
      (ResidueField.mapEquiv (topEquiv K _ hcom)).trans (fieldResEquiv K).symm
    let eL : ResidueField (⊤ : ValuationSubring L) ≃+* L :=
      (ResidueField.mapEquiv (topEquiv L ⊤ rfl)).trans (fieldResEquiv L).symm
    have hcomm : (algebraMap K L).comp eK.toRingHom =
        eL.toRingHom.comp (algebraMap
          (ResidueField ((⊤ : ValuationSubring L).comap (algebraMap K L)))
          (ResidueField (⊤ : ValuationSubring L))) := RingHom.ext fun r ↦ by
      obtain ⟨a, rfl⟩ := residue_surjective r
      have h1 : eK (residue _ a) = (a : K) := by
        apply (fieldResEquiv K).injective
        change fieldResEquiv K ((fieldResEquiv K).symm
          (ResidueField.mapEquiv (topEquiv K _ hcom) (residue _ a))) = residue K (a : K)
        rw [RingEquiv.apply_symm_apply, ResidueField.mapEquiv_apply, ResidueField.map_residue]
        rfl
      have h2 : eL (residue _ (algebraMap _ _ a)) = algebraMap K L (a : K) := by
        apply (fieldResEquiv L).injective
        change fieldResEquiv L ((fieldResEquiv L).symm
          (ResidueField.mapEquiv (topEquiv L ⊤ rfl) (residue _ (algebraMap _ _ a)))) =
          residue L (algebraMap K L (a : K))
        rw [RingEquiv.apply_symm_apply, ResidueField.mapEquiv_apply, ResidueField.map_residue]
        rfl
      change algebraMap K L (eK (residue _ a)) = eL (algebraMap _ _ (residue _ a))
      rw [h1, ResidueField.algebraMap_residue, h2]
    exact Algebra.finrank_eq_of_equiv_equiv eK eL hcomm
  rw [htop_e, one_mul, htop_f]

private theorem isDefectless_of_ringEquiv {K L : Type u} [Field K] [Field L] (e : K ≃+* L)
    {A : ValuationSubring K} {B : ValuationSubring L} (he : B.comap e.toRingHom = A)
    (hA : A.IsDefectless) : B.IsDefectless := by
  rw [isDefectless_iff] at hA ⊢
  intro M _ _ _
  let _ : Algebra K M := RingHom.toAlgebra ((algebraMap L M).comp e.toRingHom)
  have _ : FiniteDimensional K M := finiteDimensional_of_ringEquiv_base e
  have hfinrank : Module.finrank K M = Module.finrank L M :=
    Algebra.finrank_eq_of_equiv_equiv e (RingEquiv.refl M) rfl
  have hext : A.extensions M = B.extensions M := by
    ext C
    simp only [mem_extensions_iff]
    constructor
    · intro hC; ext l
      rw [mem_comap, ← e.apply_symm_apply l]
      have h1 : e.symm l ∈ A ↔ e (e.symm l) ∈ B := by rw [← he, mem_comap]; rfl
      rw [← h1, ← hC, mem_comap]; rfl
    · intro hC; ext k
      rw [mem_comap, ← he, mem_comap, ← hC, mem_comap]; rfl
  have hfinset : (A.finite_extensions (L := M)).toFinset =
      (B.finite_extensions (L := M)).toFinset := by
    ext C; simp only [Set.Finite.mem_toFinset, hext]
  rw [← hfinrank, ← hA M, hfinset]
  exact Finset.sum_congr rfl fun C _ ↦ by
    obtain ⟨h1, h2⟩ := ramificationIndexOver_and_residueDegreeOver_of_ringEquiv_base e C
    rw [h1, h2]

/-- Defectlessness is invariant under field isomorphisms preserving the valuation subring. -/
theorem isDefectless_iff_of_ringEquiv {K L : Type u} [Field K] [Field L] (e : K ≃+* L)
    {A : ValuationSubring K} {B : ValuationSubring L} (he : B.comap e.toRingHom = A) :
    A.IsDefectless ↔ B.IsDefectless := by
  refine ⟨isDefectless_of_ringEquiv e he, isDefectless_of_ringEquiv e.symm ?_⟩
  ext l; rw [mem_comap, ← he, mem_comap]; simp

/-- The trivial valuation subring `⊤` on `ℚ` is defectless (a specialization of
`isDefectless_top`). -/
theorem isDefectless_top_rat : (⊤ : ValuationSubring ℚ).IsDefectless :=
  isDefectless_top

end Defectless

/-! ### 2. Value Group Divisibility, Rank One, and Non-Discreteness -/

section DivisibilityRankOneNonDiscrete

variable {K : Type*} [Field K]

/-- A valuation subring `A ⊆ K` has a *divisible value group* if every unit `g : A.ValueGroupˣ`
admits an `n`-th root for every nonzero `n : ℕ`. -/
@[expose]
def IsDivisibleValueGroup (A : ValuationSubring K) : Prop :=
  ∀ (n : ℕ), n ≠ 0 → ∀ g : A.ValueGroupˣ, ∃ h : A.ValueGroupˣ, h ^ n = g

/-- Definitional unfolding of `ValuationSubring.IsDivisibleValueGroup`. -/
theorem isDivisibleValueGroup_def (A : ValuationSubring K) :
    A.IsDivisibleValueGroup =
      ∀ (n : ℕ), n ≠ 0 → ∀ g : A.ValueGroupˣ, ∃ h : A.ValueGroupˣ, h ^ n = g := by rfl

/-- Characterization of `ValuationSubring.IsDivisibleValueGroup`. -/
theorem isDivisibleValueGroup_iff {A : ValuationSubring K} :
    A.IsDivisibleValueGroup ↔
      ∀ (n : ℕ), n ≠ 0 → ∀ g : A.ValueGroupˣ, ∃ h : A.ValueGroupˣ, h ^ n = g := by
  exact Iff.rfl

/-- A valuation subring `A ⊆ K` has a *`p`-divisible value group* if every unit `g : A.ValueGroupˣ`
admits a `p`-th root (for `p = 0`, this holds iff the value group is trivial). -/
@[expose]
def IsPDivisibleValueGroup (A : ValuationSubring K) (p : ℕ) : Prop :=
  ∀ g : A.ValueGroupˣ, ∃ h : A.ValueGroupˣ, h ^ p = g

/-- Definitional unfolding of `ValuationSubring.IsPDivisibleValueGroup`. -/
theorem isPDivisibleValueGroup_def (A : ValuationSubring K) (p : ℕ) :
    A.IsPDivisibleValueGroup p = ∀ g : A.ValueGroupˣ, ∃ h : A.ValueGroupˣ, h ^ p = g := by rfl

/-- Characterization of `ValuationSubring.IsPDivisibleValueGroup`. -/
theorem isPDivisibleValueGroup_iff {A : ValuationSubring K} {p : ℕ} :
    A.IsPDivisibleValueGroup p ↔ ∀ g : A.ValueGroupˣ, ∃ h : A.ValueGroupˣ, h ^ p = g := by
  exact Iff.rfl

/-- A divisible value group is `p`-divisible for every nonzero `p : ℕ`. -/
theorem IsDivisibleValueGroup.isPDivisibleValueGroup {A : ValuationSubring K}
    (hdiv : A.IsDivisibleValueGroup) {p : ℕ} (hp : p ≠ 0) : A.IsPDivisibleValueGroup p :=
  hdiv p hp

/-- `p`-divisibility of the value group is invariant under field isomorphisms preserving the
valuation subring. -/
theorem isPDivisibleValueGroup_iff_of_ringEquiv {L : Type*} [Field L] (e : K ≃+* L)
    {A : ValuationSubring K} {B : ValuationSubring L} (he : B.comap e.toRingHom = A) (p : ℕ) :
    A.IsPDivisibleValueGroup p ↔ B.IsPDivisibleValueGroup p := by
  let eVG := valueGroupUnitsEquivOfRingEquiv e he
  refine ⟨fun hA g ↦ ?_, fun hB g ↦ ?_⟩
  · obtain ⟨h, hh⟩ := hA (eVG.symm g)
    exact ⟨eVG h, by rw [← map_pow, hh, eVG.apply_symm_apply]⟩
  · obtain ⟨h, hh⟩ := hB (eVG g)
    exact ⟨eVG.symm h, by rw [← map_pow, hh, eVG.symm_apply_apply]⟩

/-- Divisibility of the value group is invariant under field isomorphisms preserving the valuation
subring. -/
theorem isDivisibleValueGroup_iff_of_ringEquiv {L : Type*} [Field L] (e : K ≃+* L)
    {A : ValuationSubring K} {B : ValuationSubring L} (he : B.comap e.toRingHom = A) :
    A.IsDivisibleValueGroup ↔ B.IsDivisibleValueGroup :=
  forall_congr' fun n ↦ imp_congr_right fun _ ↦ isPDivisibleValueGroup_iff_of_ringEquiv e he n

/-- A valuation subring `A ⊆ K` has *rank one* if its canonical valuation admits a
`Valuation.RankOne` structure (i.e. it is nontrivial and its value group embeds order-preservingly
into `ℝ≥0`). -/
@[expose]
def HasRankOne (A : ValuationSubring K) : Prop :=
  Nonempty (Valuation.RankOne A.valuation)

/-- Definitional unfolding of `ValuationSubring.HasRankOne`. -/
theorem hasRankOne_def (A : ValuationSubring K) :
    A.HasRankOne = Nonempty (Valuation.RankOne A.valuation) := by rfl

/-- Characterization of `ValuationSubring.HasRankOne`. -/
@[simp]
theorem hasRankOne_iff {A : ValuationSubring K} :
    A.HasRankOne ↔ Nonempty (Valuation.RankOne A.valuation) := by exact Iff.rfl

private theorem isNontrivial_valuation_iff_ne_top (A : ValuationSubring K) :
    A.valuation.IsNontrivial ↔ A ≠ ⊤ := by
  constructor
  · intro hnt htop
    obtain ⟨x, hx0, hx1⟩ := hnt.exists_val_nontrivial
    have _ : Subsingleton A.ValueGroupˣ := A.eq_top_iff_subsingleton_units.mp htop
    exact hx1 (congrArg Units.val (Subsingleton.elim (Units.mk0 (A.valuation x) hx0) 1))
  · intro hne
    have _ : Nontrivial A.ValueGroupˣ :=
      not_subsingleton_iff_nontrivial.mp (mt A.eq_top_iff_subsingleton_units.mpr hne)
    obtain ⟨u, hu⟩ := exists_ne (1 : A.ValueGroupˣ)
    obtain ⟨x, hx⟩ := A.valuation_surjective (u : A.ValueGroup)
    exact ⟨⟨x, hx.symm ▸ u.ne_zero, fun h ↦ hu (Units.ext (hx.symm.trans h))⟩⟩

private theorem mulArchimedean_valueGroup₀_iff_units (A : ValuationSubring K) :
    MulArchimedean A.valuation.ValueGroup₀ ↔ MulArchimedean A.ValueGroupˣ := by
  let emb := MonoidWithZeroHom.ValueGroup₀.embedding (f := (A.valuation : K →*₀ A.ValueGroup))
  have hstrict : StrictMono emb := MonoidWithZeroHom.ValueGroup₀.embedding_strictMono
  constructor
  · intro h
    refine ⟨fun x y hy ↦ ?_⟩
    obtain ⟨ax, hax⟩ := A.valuation_surjective (x : A.ValueGroup)
    obtain ⟨ay, hay⟩ := A.valuation_surjective (y : A.ValueGroup)
    have hy' : (1 : A.valuation.ValueGroup₀) < A.valuation.restrict ay := by
      rw [← hstrict.lt_iff_lt, map_one, Valuation.embedding_restrict, hay]; exact hy
    obtain ⟨n, hn⟩ := h.arch (A.valuation.restrict ax) hy'
    refine ⟨n, ?_⟩
    change (x : A.ValueGroup) ≤ (y : A.ValueGroup) ^ n
    have hle := hstrict.monotone hn
    rw [Valuation.embedding_restrict, map_pow, Valuation.embedding_restrict, hax, hay] at hle
    exact hle
  · intro h
    refine ⟨fun x y hy ↦ ?_⟩
    by_cases hx : x = 0
    · exact ⟨0, by simp [hx]⟩
    · have hy0 : y ≠ 0 := by rintro rfl; exact (not_lt_of_ge zero_le) hy
      have hex : emb x ≠ 0 := fun h0 ↦ hx (hstrict.injective (h0.trans (map_zero emb).symm))
      have hey : emb y ≠ 0 := fun h0 ↦ hy0 (hstrict.injective (h0.trans (map_zero emb).symm))
      have hey1 : (1 : A.ValueGroupˣ) < Units.mk0 (emb y) hey := by
        change (1 : A.ValueGroup) < emb y
        rw [← map_one emb]; exact hstrict hy
      obtain ⟨n, hn⟩ := h.arch (Units.mk0 (emb x) hex) hey1
      refine ⟨n, hstrict.le_iff_le.mp ?_⟩
      rw [map_pow]
      exact hn

/-- A valuation subring `A ⊆ K` has rank one if and only if `A ≠ ⊤` and `A.ValueGroupˣ` is
multiplicatively Archimedean. -/
theorem hasRankOne_iff_ne_top_and_mulArchimedean (A : ValuationSubring K) :
    A.HasRankOne ↔ A ≠ ⊤ ∧ MulArchimedean A.ValueGroupˣ := by
  rw [hasRankOne_iff]
  constructor
  · rintro ⟨hR⟩
    have _ : A.valuation.IsNontrivial := hR.toIsNontrivial
    exact ⟨(isNontrivial_valuation_iff_ne_top A).mp inferInstance,
      (mulArchimedean_valueGroup₀_iff_units A).mp
        (Valuation.nonempty_rankOne_iff_mulArchimedean.mp ⟨hR⟩)⟩
  · rintro ⟨hne, harch⟩
    have _ : A.valuation.IsNontrivial := (isNontrivial_valuation_iff_ne_top A).mpr hne
    exact Valuation.nonempty_rankOne_iff_mulArchimedean.mpr
      ((mulArchimedean_valueGroup₀_iff_units A).mpr harch)

/-- A rank-one valuation subring admits no proper nontrivial coarsenings: if `A.HasRankOne`,
`A ≤ W`, and `W ≠ ⊤`, then `W = A`. -/
theorem eq_of_le_of_ne_top_of_hasRankOne {A W : ValuationSubring K} (hA : A.HasRankOne)
    (hAW : A ≤ W) (hW : W ≠ ⊤) : W = A := by
  have harch : MulArchimedean A.ValueGroupˣ :=
    ((hasRankOne_iff_ne_top_and_mulArchimedean A).mp hA).2
  have _ : Ring.KrullDimLE 1 A := A.krullDimLE_one_iff_mulArchimedean_units.mpr harch
  exact ((A.eq_self_or_eq_top_of_le hAW).resolve_right hW).symm

end DivisibilityRankOneNonDiscrete

/-- Any extension of a rank-one valuation subring to a finite field extension has rank one. -/
theorem hasRankOne_of_comap_eq {K L : Type*} [Field K] [Field L] [Algebra K L]
    [FiniteDimensional K L] {A : ValuationSubring K} {B : ValuationSubring L}
    (hA : A.HasRankOne) (hAB : B.comap (algebraMap K L) = A) : B.HasRankOne := by
  have _ : A.valuation.HasExtension B.valuation := hasExtension_of_comap_eq hAB
  obtain ⟨hneA, harchA⟩ := (hasRankOne_iff_ne_top_and_mulArchimedean A).mp hA
  rw [hasRankOne_iff_ne_top_and_mulArchimedean]
  refine ⟨fun hBtop ↦ hneA ?_, ⟨fun x y hy ↦ ?_⟩⟩
  · rw [← hAB, hBtop]; ext k; simp
  · have _ : (B.valueGroupSubgroup K).FiniteIndex := B.finiteIndex_valueGroupSubgroup
    let e : ℕ := (B.valueGroupSubgroup K).index
    have hepos : 0 < e := Subgroup.index_pos
    obtain ⟨a, ha⟩ := pow_index_mem_range_unitMap (A := A) (B := B) x
    obtain ⟨b, hb⟩ := pow_index_mem_range_unitMap (A := A) (B := B) y
    have hstrict : StrictMono (ValueGroup.unitMap A B) := fun u v huv ↦ by
      change ((ValueGroup.unitMap A B u : B.ValueGroupˣ) : B.ValueGroup) <
        ((ValueGroup.unitMap A B v : B.ValueGroupˣ) : B.ValueGroup)
      rw [ValueGroup.coe_unitMap, ValueGroup.coe_unitMap]
      exact ValueGroup.map_strictMono A B huv
    have hb1 : 1 < b := by
      have hy_pow : (1 : B.ValueGroupˣ) < y ^ e := by
        rw [← one_pow e]
        exact lt_of_le_of_ne (pow_le_pow_left hy.le e) fun heq ↦
          hy.ne (le_antisymm hy.le ((pow_le_pow_iff_le_of_pos hepos).mp heq.ge))
      exact hstrict.lt_iff_lt.mp (by rw [map_one]; exact hb.symm ▸ hy_pow)
    obtain ⟨n, hn⟩ := harchA.arch a hb1
    refine ⟨n, ?_⟩
    rw [← pow_le_pow_iff_le_of_pos hepos]
    have hmono := OrderHomClass.mono (ValueGroup.unitMap A B) hn
    change (ValueGroup.unitMap A B : A.ValueGroupˣ →* B.ValueGroupˣ) a ≤
      (ValueGroup.unitMap A B : A.ValueGroupˣ →* B.ValueGroupˣ) (b ^ n) at hmono
    rw [map_pow, ha, hb, ← pow_mul, mul_comm, pow_mul] at hmono
    exact hmono

/-- Over a Henselian rank-one valuation subring `A`, the unique extension `A.algebraicExtension L`
to any finite extension `L / K` has rank one. -/
theorem hasRankOne_algebraicExtension {K L : Type*} [Field K] [Field L] [Algebra K L]
    [FiniteDimensional K L] (A : ValuationSubring K) [HenselianLocalRing A] (hA : A.HasRankOne) :
    (A.algebraicExtension L).HasRankOne :=
  hasRankOne_of_comap_eq hA (A.comap_algebraicExtension (L := L))

section DivisibilityRankOneNonDiscrete

variable {K : Type*} [Field K]

/-- A valuation subring `A ⊆ K` is *non-discrete* if `A ≠ ⊤` and its value group has no minimal
element strictly greater than `1`. -/
@[expose]
def IsNonDiscrete (A : ValuationSubring K) : Prop :=
  A ≠ ⊤ ∧ ∀ g : A.ValueGroupˣ, 1 < g → ∃ h : A.ValueGroupˣ, 1 < h ∧ h < g

/-- Definitional unfolding of `ValuationSubring.IsNonDiscrete`. -/
theorem isNonDiscrete_def (A : ValuationSubring K) :
    A.IsNonDiscrete =
      (A ≠ ⊤ ∧ ∀ g : A.ValueGroupˣ, 1 < g → ∃ h : A.ValueGroupˣ, 1 < h ∧ h < g) := by rfl

/-- Characterization of `ValuationSubring.IsNonDiscrete`. -/
theorem isNonDiscrete_iff {A : ValuationSubring K} :
    A.IsNonDiscrete ↔
      A ≠ ⊤ ∧ ∀ g : A.ValueGroupˣ, 1 < g → ∃ h : A.ValueGroupˣ, 1 < h ∧ h < g := by
  exact Iff.rfl

/-- In a non-discrete valuation subring `A`, the value group `A.ValueGroupˣ` is densely ordered:
between any `g₁ < g₂` there lies some `h : A.ValueGroupˣ`. -/
theorem IsNonDiscrete.exists_between {A : ValuationSubring K} (hnd : A.IsNonDiscrete)
    {g₁ g₂ : A.ValueGroupˣ} (h : g₁ < g₂) : ∃ u : A.ValueGroupˣ, g₁ < u ∧ u < g₂ := by
  have h1 : 1 < g₁⁻¹ * g₂ := by
    simpa [inv_mul_cancel] using mul_lt_mul_left h g₁⁻¹
  obtain ⟨v, hv1, hv2⟩ := hnd.2 (g₁⁻¹ * g₂) h1
  refine ⟨g₁ * v, ?_, ?_⟩
  · simpa using mul_lt_mul_left hv1 g₁
  · rw [mul_comm g₁ v]
    exact (mul_lt_mul_left hv2 g₁).trans_eq (by rw [mul_comm, ← mul_assoc, mul_inv_cancel, one_mul])

/-- Density in `ℝ_{>0}`: for a non-discrete rank-one valuation subring `A`, the values of nonzero
elements of `K` under `Valuation.RankOne.hom A.valuation` are dense in `(0, ∞)`. -/
theorem IsNonDiscrete.exists_rankOne_hom_between {A : ValuationSubring K}
    [hR : Valuation.RankOne A.valuation] (hnd : A.IsNonDiscrete) {a b : ℝ≥0} (ha : 0 < a)
    (hab : a < b) :
    ∃ x : K, x ≠ 0 ∧
      a < Valuation.RankOne.hom A.valuation (A.valuation.restrict x) ∧
      Valuation.RankOne.hom A.valuation (A.valuation.restrict x) < b := by
  let f : K → ℝ≥0 := fun x ↦ Valuation.RankOne.hom A.valuation (A.valuation.restrict x)
  have hf_mul : ∀ x y : K, f (x * y) = f x * f y := fun x y ↦ by
    dsimp [f]; rw [map_mul, map_mul]
  have hf_zpow : ∀ (x : K) (k : ℤ), f (x ^ k) = f x ^ k := fun x k ↦ by
    dsimp [f]; rw [map_zpow₀, map_zpow₀]
  have hf_lt_iff : ∀ x y : K, f x < f y ↔ A.valuation x < A.valuation y := fun x y ↦ by
    dsimp [f]
    rw [(Valuation.RankOne.strictMono A.valuation).lt_iff_lt,
      ← (MonoidWithZeroHom.ValueGroup₀.embedding_strictMono
        (f := (A.valuation : K →*₀ A.ValueGroup))).lt_iff_lt,
      Valuation.embedding_restrict, Valuation.embedding_restrict]
  have hf_one : f 1 = 1 := by dsimp [f]; simp
  have h1_lt_ba : (1 : ℝ≥0) < b / a := (one_lt_div ha).mpr hab
  have hex_small : ∃ u : K, u ≠ 0 ∧ 1 < f u ∧ f u < b / a := by
    let S : Set ℝ≥0 := {r | ∃ x : K, 1 < f x ∧ f x = r}
    have hS_ne : S.Nonempty := by
      obtain ⟨x, hx0, hx1⟩ := hR.exists_val_nontrivial
      rcases lt_or_gt_of_ne hx1 with hlt | hgt
      · refine ⟨f x⁻¹, x⁻¹, ?_, rfl⟩
        rw [← hf_one, hf_lt_iff, map_one, map_inv₀]
        exact (one_lt_inv₀ (pos_iff_ne_zero.mpr hx0)).mpr hlt
      · exact ⟨f x, x, by rw [← hf_one, hf_lt_iff, map_one]; exact hgt, rfl⟩
    have hS_lb : ∀ r ∈ S, (1 : ℝ≥0) ≤ r := fun _ ⟨_, hx, hr⟩ ↦ hr ▸ hx.le
    have hS_bdd : BddBelow S := ⟨0, fun _ _ ↦ zero_le⟩
    let c : ℝ≥0 := sInf S
    have hc_ge : 1 ≤ c := le_csInf hS_ne hS_lb
    have hc_eq : c = 1 := by
      by_contra hne
      have hc_gt : 1 < c := lt_of_le_of_ne hc_ge (Ne.symm hne)
      have hc_lt_sq : c < c * c := by
        simpa using mul_lt_mul_of_pos_left hc_gt (zero_lt_one.trans hc_gt)
      obtain ⟨r, ⟨x, hx1, rfl⟩, hfx_lt⟩ := (csInf_lt_iff hS_bdd hS_ne).mp hc_lt_sq
      have hvx1 : 1 < A.valuation x := by
        rw [← map_one A.valuation, ← hf_lt_iff, hf_one]; exact hx1
      have hx0 : x ≠ 0 := by rintro rfl; simp at hvx1
      let gx : A.ValueGroupˣ := Units.mk0 (A.valuation x) (A.valuation.ne_zero_iff.mpr hx0)
      obtain ⟨gh, hgh1, hghx⟩ := hnd.2 gx hvx1
      obtain ⟨y, hy⟩ := A.valuation_surjective (gh : A.ValueGroup)
      have hvy1 : 1 < A.valuation y := hy.symm ▸ hgh1
      have hvyx : A.valuation y < A.valuation x := hy.symm ▸ hghx
      have hy0 : y ≠ 0 := by rintro rfl; simp at hvy1
      have hfy1 : 1 < f y := by rw [← hf_one, hf_lt_iff, map_one]; exact hvy1
      have hfy_ge : c ≤ f y := csInf_le hS_bdd ⟨y, hfy1, rfl⟩
      have hxy1 : 1 < f (x * y⁻¹) := by
        rw [← hf_one, hf_lt_iff, map_one, map_mul, map_inv₀]
        have hvy_pos : 0 < A.valuation y := pos_iff_ne_zero.mpr (A.valuation.ne_zero_iff.mpr hy0)
        rw [← mul_inv_cancel₀ hvy_pos.ne']
        exact mul_lt_mul_of_pos_right hvyx (inv_pos.mpr hvy_pos)
      have hfxy_ge : c ≤ f (x * y⁻¹) := csInf_le hS_bdd ⟨x * y⁻¹, hxy1, rfl⟩
      have hprod : c * c ≤ f x := by
        calc c * c ≤ f y * f (x * y⁻¹) := mul_le_mul' hfy_ge hfxy_ge
          _ = f (y * (x * y⁻¹)) := (hf_mul _ _).symm
          _ = f x := by rw [mul_comm y, mul_assoc, inv_mul_cancel₀ hy0, mul_one]
      exact not_lt_of_ge hprod hfx_lt
    obtain ⟨r, ⟨x, hx1, rfl⟩, hrx⟩ := (csInf_lt_iff hS_bdd hS_ne).mp (hc_eq ▸ h1_lt_ba)
    have hx0 : x ≠ 0 := by
      rintro rfl
      have : f 0 = 0 := by dsimp [f]; simp
      rw [this] at hx1
      exact not_lt_of_ge zero_le_one hx1
    exact ⟨x, hx0, hx1, hrx⟩
  obtain ⟨u, hu0, hu1, huba⟩ := hex_small
  obtain ⟨m, hm⟩ := MulArchimedean.arch (a⁻¹ : ℝ≥0) hu1
  have hm_le : f (u ^ (-(m : ℤ))) ≤ a := by
    rw [hf_zpow, zpow_neg, zpow_natCast]
    exact inv_le_of_inv_le₀ ha hm
  have hex_n : ∃ n : ℕ, a < f (u ^ ((n : ℤ) - (m : ℤ))) := by
    obtain ⟨k, hk⟩ := MulArchimedean.arch (a * f u ^ m) hu1
    refine ⟨k + 1, ?_⟩
    have h1 : a * f u ^ m < f u ^ (k + 1) := by
      rw [pow_succ]
      exact lt_of_le_of_lt hk (lt_mul_of_one_lt_right (by positivity) hu1)
    have h2 : f (u ^ (((k + 1 : ℕ) : ℤ) - (m : ℤ))) = f u ^ (k + 1) / f u ^ m := by
      rw [hf_zpow, zpow_sub₀ (ne_of_gt (zero_lt_one.trans hu1)), zpow_natCast, zpow_natCast]
    rw [h2, lt_div_iff₀ (by positivity)]
    exact h1
  classical
  let n := Nat.find hex_n
  have hn_gt : a < f (u ^ ((n : ℤ) - (m : ℤ))) := Nat.find_spec hex_n
  have hn_pos : 0 < n := by
    by_contra h0
    have hn0 : n = 0 := Nat.eq_zero_of_not_pos h0
    rw [hn0] at hn_gt
    simp only [Nat.cast_zero, zero_sub] at hn_gt
    exact not_lt_of_ge hm_le hn_gt
  have hprev : f (u ^ (((n - 1 : ℕ) : ℤ) - (m : ℤ))) ≤ a :=
    not_lt.mp (Nat.find_min hex_n (Nat.sub_lt hn_pos Nat.zero_lt_one))
  refine ⟨u ^ ((n : ℤ) - (m : ℤ)), zpow_ne_zero _ hu0, hn_gt, ?_⟩
  change f (u ^ ((n : ℤ) - (m : ℤ))) < b
  have hexp : ((n - 1 : ℕ) : ℤ) - (m : ℤ) + 1 = (n : ℤ) - (m : ℤ) := by
    have : ((n - 1 : ℕ) : ℤ) + 1 = (n : ℤ) := by exact_mod_cast Nat.sub_add_cancel hn_pos
    linarith
  have hstep : f (u ^ ((n : ℤ) - (m : ℤ))) = f (u ^ (((n - 1 : ℕ) : ℤ) - (m : ℤ))) * f u := by
    rw [← hf_mul, ← zpow_add_one₀ hu0, hexp]
  rw [hstep]
  calc f (u ^ (((n - 1 : ℕ) : ℤ) - (m : ℤ))) * f u
      ≤ a * f u := mul_le_mul_of_nonneg_right hprev zero_le
    _ < a * (b / a) := mul_lt_mul_of_pos_left huba ha
    _ = b := mul_div_cancel₀ b ha.ne'

end DivisibilityRankOneNonDiscrete

end ValuationSubring

namespace HahnSeries

section RatRankOneExamples

private theorem rat_hahn_val_le_iff {z w : ℚ⟦ℚ⟧} (hz : z ≠ 0) (hw : w ≠ 0) :
    (HahnSeries.valuation ℚ ℚ).valuationSubring.valuation z ≤
      (HahnSeries.valuation ℚ ℚ).valuationSubring.valuation w ↔ w.order ≤ z.order := by
  let A := (HahnSeries.valuation ℚ ℚ).valuationSubring
  rw [← div_le_one₀ (pos_iff_ne_zero.mpr (A.valuation.ne_zero_iff.mpr hw)), ← map_div₀,
    A.valuation_le_one_iff, mem_valuation_valuationSubring_iff,
    ← order_eq_orderTop_of_ne_zero (div_ne_zero hz hw), ← WithTop.coe_zero, WithTop.coe_le_coe]
  have hord : (z / w).order + w.order = z.order := by
    rw [← order_mul (div_ne_zero hz hw) hw, div_mul_cancel₀ _ hw]
  exact ⟨fun h ↦ hord ▸ le_add_of_nonneg_left h, fun h ↦ by linarith⟩

/-- The canonical valuation subring of the Hahn series field `ℚ⟦ℚ⟧` has rank one. -/
theorem hasRankOne_valuationSubring_rat_rat :
    (HahnSeries.valuation ℚ ℚ).valuationSubring.HasRankOne := by
  let A := (HahnSeries.valuation ℚ ℚ).valuationSubring
  rw [ValuationSubring.hasRankOne_iff_ne_top_and_mulArchimedean]
  refine ⟨fun htop ↦ ?_, ⟨fun x y hy ↦ ?_⟩⟩
  · have hmem : single (-1 : ℚ) (1 : ℚ) ∈ (HahnSeries.valuation ℚ ℚ).valuationSubring :=
      htop ▸ ValuationSubring.mem_top _
    have h0 : (0 : WithTop ℚ) ≤ (single (-1 : ℚ) (1 : ℚ)).orderTop :=
      (mem_valuation_valuationSubring_iff _).mp hmem
    rw [orderTop_single one_ne_zero] at h0
    have hle : (0 : ℚ) ≤ -1 := WithTop.coe_le_coe.mp h0
    norm_num at hle
  · obtain ⟨ax, hax⟩ := A.valuation_surjective (x : A.ValueGroup)
    obtain ⟨ay, hay⟩ := A.valuation_surjective (y : A.ValueGroup)
    have hax0 : ax ≠ 0 := by rintro rfl; exact x.ne_zero (by simpa using hax.symm)
    have hay0 : ay ≠ 0 := by rintro rfl; exact y.ne_zero (by simpa using hay.symm)
    have hay_neg : ay.order < 0 := by
      have h1 : A.valuation (1 : ℚ⟦ℚ⟧) < A.valuation ay := by rw [map_one, hay]; exact hy
      have hlt : ¬ (A.valuation ay ≤ A.valuation (1 : ℚ⟦ℚ⟧)) := not_le_of_gt h1
      rw [rat_hahn_val_le_iff hay0 one_ne_zero, order_one] at hlt
      exact lt_of_not_ge hlt
    obtain ⟨n, hn⟩ := exists_nat_gt (ax.order / ay.order)
    refine ⟨n, ?_⟩
    have hpow0 : ay ^ n ≠ 0 := pow_ne_zero n hay0
    change (x : A.ValueGroup) ≤ (y : A.ValueGroup) ^ n
    rw [← hax, ← hay, ← map_pow, rat_hahn_val_le_iff hax0 hpow0, order_pow]
    have hmul : (n : ℚ) * ay.order < ax.order := by rwa [div_lt_iff_of_neg hay_neg] at hn
    simpa [nsmul_eq_mul] using hmul.le

/-- The canonical valuation subring of the Hahn series field `ℚ⟦ℚ⟧` is non-discrete. -/
theorem isNonDiscrete_valuationSubring_rat_rat :
    (HahnSeries.valuation ℚ ℚ).valuationSubring.IsNonDiscrete := by
  let A := (HahnSeries.valuation ℚ ℚ).valuationSubring
  refine ⟨((ValuationSubring.hasRankOne_iff_ne_top_and_mulArchimedean A).mp
    hasRankOne_valuationSubring_rat_rat).1, fun g hg ↦ ?_⟩
  obtain ⟨x, hx⟩ := A.valuation_surjective (g : A.ValueGroup)
  have hx0 : x ≠ 0 := by rintro rfl; exact g.ne_zero (by simpa using hx.symm)
  have hval_lt : ∀ {z w : ℚ⟦ℚ⟧}, z ≠ 0 → w ≠ 0 →
      (A.valuation z < A.valuation w ↔ w.order < z.order) := fun {z w} hz hw ↦ by
    rw [lt_iff_not_ge, lt_iff_not_ge, rat_hahn_val_le_iff hw hz]
  have hx_neg : x.order < 0 := by
    have h1 : A.valuation (1 : ℚ⟦ℚ⟧) < A.valuation x := by rw [map_one, hx]; exact hg
    rw [hval_lt one_ne_zero hx0, order_one] at h1
    exact h1
  let y : ℚ⟦ℚ⟧ := single (x.order / 2) 1
  have hy0 : y ≠ 0 := single_ne_zero one_ne_zero
  refine ⟨Units.mk0 (A.valuation y) (A.valuation.ne_zero_iff.mpr hy0), ?_, ?_⟩
  · change A.valuation (1 : ℚ⟦ℚ⟧) < A.valuation y
    rw [hval_lt one_ne_zero hy0, order_one, order_single one_ne_zero]
    linarith
  · change A.valuation y < (g : A.ValueGroup)
    rw [← hx, hval_lt hy0 hx0, order_single one_ne_zero]
    linarith

end RatRankOneExamples

end HahnSeries
