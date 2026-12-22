module

public import Mathlib.NumberTheory.FundamentalDiscriminant
public import TauCeti.NumberTheory.NumberField.Global.Orders.AwayConductor.Basic
public import TauCeti.NumberTheory.NumberField.Global.Orders.Maximal

import Mathlib.LinearAlgebra.FreeModule.IdealQuotient
import Mathlib.NumberTheory.NumberField.QuadraticField.Basic
import TauCeti.NumberTheory.NumberField.Discriminant.Stickelberger

/-!
# Conductor Contractions, Regular/Singular Prime Dichotomy, and Dedekind Orders

Conductor contractions `𝔣(O) ∩ O`, the mutually exclusive regular-versus-singular dichotomy for
nonzero prime ideals of orders in number fields, Krull dimension `≤ 1` and Noetherianity of orders,
and the four-way and five-way characterizations of Dedekind and integrally closed orders.

## Main declarations

- **Conductor contraction & dichotomy**: `NumberFieldOrder.conductorContraction`,
  `NumberFieldOrder.conductorContraction_def`, `NumberFieldOrder.mem_conductorContraction_iff`,
  `NumberFieldOrder.comap_toRingOfIntegersEquiv_conductorContraction`,
  `NumberFieldOrder.natCast_index_mem_conductorContraction`,
  `NumberFieldOrder.conductorContraction_ne_bot`,
  `NumberFieldOrder.conductorContraction_eq_top_iff`,
  `NumberFieldOrder.mem_integralIdealsAwayConductor_comap_iff`,
  `NumberFieldOrder.isUnit_coeIdeal_of_sup_conductorContraction_eq_top`,
  `NumberFieldOrder.IsRegularPrime`, `NumberFieldOrder.IsSingularPrime`,
  `NumberFieldOrder.instIsNoetherianRing`, `NumberFieldOrder.instDimensionLEOne`,
  `NumberFieldOrder.isMaximal_of_isPrime_ne_bot`, `NumberFieldOrder.finite_quotient_of_ne_bot`,
  `NumberFieldOrder.existsUnique_prime_int_mem`,
  `NumberFieldOrder.isRegularPrime_or_isSingularPrime`,
  `NumberFieldOrder.not_isRegularPrime_and_isSingularPrime`.
- **Dedekind & integral closure**: `NumberFieldOrder.isIntegrallyClosed_toSubalgebra_iff`,
  `NumberFieldOrder.isDedekindDomain_toSubalgebra_iff`,
  `NumberFieldOrder.tfae_isDedekindDomain_toSubalgebra`,
  `NumberFieldOrder.isFundamentalDiscr_discr_iff_of_finrank_eq_two`,
  `NumberFieldOrder.isDedekindDomain_iff_isFundamentalDiscr`,
  `NumberFieldOrder.isIntegrallyClosed_iff_isFundamentalDiscr`,
  `NumberFieldOrder.tfae_isDedekindDomain_of_finrank_eq_two`.
-/

public section
noncomputable section

open NumberField
open scoped nonZeroDivisors

namespace TauCeti.GlobalNumberFields

namespace NumberFieldOrder

section GeneralOrders

variable {K : Type*} [Field K] [NumberField K] (O : NumberFieldOrder K)

/-- The contraction `𝔣(O) ∩ O` of `O.conductor` to `O.toSubalgebra`. -/
def conductorContraction : Ideal O.toSubalgebra :=
  (O.conductor.comap (O.toRingOfIntegers.val : O.toRingOfIntegers →+* 𝓞 K)).map
    O.toRingOfIntegersEquiv

/-- Definitional unfolding of `conductorContraction`. -/
theorem conductorContraction_def :
    O.conductorContraction =
      (O.conductor.comap (O.toRingOfIntegers.val : O.toRingOfIntegers →+* 𝓞 K)).map
        O.toRingOfIntegersEquiv := by rfl

/-- Membership criterion for `O.conductorContraction`: an element `x ∈ O` lies in `𝔣(O) ∩ O` if
and only if `x * y ∈ O` for every algebraic integer `y ∈ 𝓞 K`. -/
@[simp, grind =]
theorem mem_conductorContraction_iff {x : O.toSubalgebra} :
    x ∈ O.conductorContraction ↔ ∀ y : 𝓞 K, (x : K) * (y : K) ∈ O.toSubalgebra := by
  rw [conductorContraction, Ideal.mem_map_iff_of_surjective _ O.toRingOfIntegersEquiv.surjective]
  refine ⟨fun ⟨z, hz, hzx⟩ ↦ hzx ▸ by simpa [Ideal.mem_comap] using hz, fun hx ↦
    ⟨O.toRingOfIntegersEquiv.symm x, ?_, O.toRingOfIntegersEquiv.apply_symm_apply x⟩⟩
  rw [Ideal.mem_comap, O.mem_conductor_iff]
  simpa [Subalgebra.coe_val] using hx

/-- Pulling back `O.conductorContraction` along `O.toRingOfIntegersEquiv` recovers the contraction
of `O.conductor` to `O.toRingOfIntegers`. -/
@[simp]
theorem comap_toRingOfIntegersEquiv_conductorContraction :
    O.conductorContraction.comap
        (O.toRingOfIntegersEquiv : O.toRingOfIntegers →+* O.toSubalgebra) =
      O.conductor.comap (O.toRingOfIntegers.val : O.toRingOfIntegers →+* 𝓞 K) :=
  Ideal.comap_map_of_bijective _ O.toRingOfIntegersEquiv.bijective

/-- The index `[𝓞 K : O]` belongs to `O.conductorContraction`. -/
theorem natCast_index_mem_conductorContraction :
    (O.index : O.toSubalgebra) ∈ O.conductorContraction := by
  rw [mem_conductorContraction_iff]
  simpa using (O.mem_conductor_iff (O.index : 𝓞 K)).mp O.natCast_index_mem_conductor

/-- The conductor contraction `𝔣(O) ∩ O` of any number-field order is nonzero. -/
theorem conductorContraction_ne_bot : O.conductorContraction ≠ ⊥ := fun h ↦ by
  have hmem := O.natCast_index_mem_conductorContraction
  rw [h, Ideal.mem_bot] at hmem
  exact O.index_ne_zero (Nat.cast_eq_zero.mp (by exact_mod_cast congrArg Subtype.val hmem))

/-- The conductor contraction `O.conductorContraction` is the unit ideal if and only if `O` is the
maximal order `maximalNumberFieldOrder K`. -/
@[simp]
theorem conductorContraction_eq_top_iff :
    O.conductorContraction = ⊤ ↔ O = maximalNumberFieldOrder K := by
  rw [← O.conductor_eq_top_iff, Ideal.eq_top_iff_one, Ideal.eq_top_iff_one,
    mem_conductorContraction_iff, O.mem_conductor_iff]
  simp

/-- Compatibility of `O.conductorContraction` with `O.integralIdealsAwayConductor`. -/
theorem mem_integralIdealsAwayConductor_comap_iff {I : Ideal O.toSubalgebra} :
    I.comap (O.toRingOfIntegersEquiv : O.toRingOfIntegers →+* O.toSubalgebra) ∈
        O.integralIdealsAwayConductor ↔
      I ≠ ⊥ ∧ I ⊔ O.conductorContraction = ⊤ := by
  set e := O.toRingOfIntegersEquiv
  rw [O.mem_integralIdealsAwayConductor_iff]
  have he : (I.comap (e : O.toRingOfIntegers →+* O.toSubalgebra)).map e = I :=
    Ideal.map_comap_of_surjective _ e.surjective I
  refine ⟨fun ⟨hne, hsup⟩ ↦ ⟨fun hI ↦ hne (hI ▸ Ideal.comap_bot_of_injective _ e.injective), ?_⟩,
    fun ⟨hne, hsup⟩ ↦ ⟨fun h0 ↦ hne (by rw [← he, h0, Ideal.map_bot]), ?_⟩⟩
  · have h := congrArg (Ideal.map (e : O.toRingOfIntegers →+* O.toSubalgebra)) hsup
    rwa [Ideal.map_sup, he, Ideal.map_top, ← conductorContraction_def] at h
  · have h := congrArg (Ideal.map (e.symm : O.toSubalgebra →+* O.toRingOfIntegers)) hsup
    rw [Ideal.map_sup, Ideal.map_top, Ideal.map_symm, Ideal.map_symm] at h
    exact O.comap_toRingOfIntegersEquiv_conductorContraction ▸ h

/-- Every nonzero ideal of `O.toSubalgebra` coprime to `O.conductorContraction` is invertible. -/
theorem isUnit_coeIdeal_of_sup_conductorContraction_eq_top {I : Ideal O.toSubalgebra}
    (hI0 : I ≠ ⊥) (hI : I ⊔ O.conductorContraction = ⊤) :
    IsUnit (I : FractionalIdeal O.toSubalgebra⁰ K) := by
  have hu := isUnit_coeIdeal_of_mem_integralIdealsAwayConductor
    ((O.mem_integralIdealsAwayConductor_comap_iff (I := I)).mpr ⟨hI0, hI⟩)
  have he : (I.comap (O.toRingOfIntegersEquiv : O.toRingOfIntegers →+* O.toSubalgebra)).map
      O.toRingOfIntegersEquiv = I :=
    Ideal.map_comap_of_surjective _ O.toRingOfIntegersEquiv.surjective I
  rwa [he] at hu

/-- A nonzero prime ideal `P` of `O.toSubalgebra` is *regular* when coprime to
`O.conductorContraction`. -/
def IsRegularPrime (P : Ideal O.toSubalgebra) : Prop :=
  P ≠ ⊥ ∧ P.IsPrime ∧ P ⊔ O.conductorContraction = ⊤

/-- Definitional unfolding of `O.IsRegularPrime`. -/
@[simp, grind =]
theorem isRegularPrime_iff {P : Ideal O.toSubalgebra} :
    O.IsRegularPrime P ↔ P ≠ ⊥ ∧ P.IsPrime ∧ P ⊔ O.conductorContraction = ⊤ := by rfl

/-- A nonzero prime ideal `P` of `O.toSubalgebra` is *singular* if `O.conductorContraction ≤ P`. -/
def IsSingularPrime (P : Ideal O.toSubalgebra) : Prop :=
  P ≠ ⊥ ∧ P.IsPrime ∧ O.conductorContraction ≤ P

/-- Definitional unfolding of `O.IsSingularPrime`. -/
@[simp, grind =]
theorem isSingularPrime_iff {P : Ideal O.toSubalgebra} :
    O.IsSingularPrime P ↔ P ≠ ⊥ ∧ P.IsPrime ∧ O.conductorContraction ≤ P := by rfl

/-- Every order in a number field is a Noetherian ring. -/
instance instIsNoetherianRing : IsNoetherianRing O.toSubalgebra :=
  isNoetherianRing_iff.mpr (isNoetherian_of_tower ℤ inferInstance)

/-- Every nonzero prime ideal of an order `O` in a number field is maximal. -/
theorem isMaximal_of_isPrime_ne_bot {P : Ideal O.toSubalgebra} (hP0 : P ≠ ⊥) [P.IsPrime] :
    P.IsMaximal :=
  Ideal.isMaximal_of_isIntegral_of_isMaximal_comap (algebraMap ℤ O.toSubalgebra)
    (Algebra.IsIntegral.isIntegral (R := ℤ) (A := O.toSubalgebra)) P
    ((Ideal.comap_isPrime P (algebraMap ℤ O.toSubalgebra)).isMaximal
      (mt Ideal.eq_bot_of_under_eq_bot hP0))

/-- Every order in a number field has Krull dimension at most one. -/
instance instDimensionLEOne : Ring.DimensionLEOne O.toSubalgebra where
  maximalOfPrime hP0 _ := O.isMaximal_of_isPrime_ne_bot hP0

/-- The quotient of an order `O` in a number field by any nonzero ideal is finite. -/
theorem finite_quotient_of_ne_bot {I : Ideal O.toSubalgebra} (hI0 : I ≠ ⊥) :
    Finite (O.toSubalgebra ⧸ I) :=
  Ideal.finiteQuotientOfFreeOfNeBot I hI0

/-- Every nonzero prime ideal `P` of an order `O` contracts to `p ℤ` for a unique rational prime. -/
theorem existsUnique_prime_int_mem {P : Ideal O.toSubalgebra} (hP0 : P ≠ ⊥) [P.IsPrime] :
    ∃! p : ℕ, p.Prime ∧ P.comap (algebraMap ℤ O.toSubalgebra) = Ideal.span {(p : ℤ)} := by
  set J : Ideal ℤ := P.comap (algebraMap ℤ O.toSubalgebra)
  have hJ0 : J ≠ ⊥ := mt Ideal.eq_bot_of_under_eq_bot hP0
  have hJp : J.IsPrime := Ideal.comap_isPrime P (algebraMap ℤ O.toSubalgebra)
  have hspan : J = Ideal.span {(J.absNorm : ℤ)} := (Int.ideal_span_absNorm_eq_self J).symm
  have hp0 : (J.absNorm : ℤ) ≠ 0 := fun h0 ↦ hJ0 (by rw [hspan, h0, Ideal.span_singleton_eq_bot])
  have hp : J.absNorm.Prime :=
    Nat.prime_iff_prime_int.mpr ((Ideal.span_singleton_prime hp0).mp (hspan ▸ hJp))
  refine ⟨J.absNorm, ⟨hp, hspan⟩, fun q ⟨_, hqspan⟩ ↦ ?_⟩
  have hasso := Ideal.span_singleton_eq_span_singleton.mp (hqspan.symm.trans hspan)
  exact Nat.dvd_antisymm (Int.natCast_dvd_natCast.mp hasso.dvd)
    (Int.natCast_dvd_natCast.mp hasso.symm.dvd)

/-- Every nonzero prime ideal of an order `O` in a number field is either regular or singular. -/
theorem isRegularPrime_or_isSingularPrime {P : Ideal O.toSubalgebra} (hP0 : P ≠ ⊥) [P.IsPrime] :
    O.IsRegularPrime P ∨ O.IsSingularPrime P := by
  have hmax : P.IsMaximal := O.isMaximal_of_isPrime_ne_bot hP0
  by_cases hle : O.conductorContraction ≤ P
  · exact Or.inr ⟨hP0, inferInstance, hle⟩
  · refine Or.inl ⟨hP0, inferInstance, ?_⟩
    by_contra hne_top
    exact hle (le_sup_right.trans (hmax.eq_of_le hne_top le_sup_left).symm.le)

/-- No ideal of an order `O` can be simultaneously a regular prime and a singular prime. -/
theorem not_isRegularPrime_and_isSingularPrime (P : Ideal O.toSubalgebra) :
    ¬ (O.IsRegularPrime P ∧ O.IsSingularPrime P) := fun ⟨⟨_, hPp, hsup⟩, ⟨_, _, hle⟩⟩ ↦
  hPp.ne_top (sup_eq_left.mpr hle ▸ hsup)

/-- An order `O` in a number field `K` is integrally closed if and only if `O` is maximal. -/
theorem isIntegrallyClosed_toSubalgebra_iff :
    IsIntegrallyClosed O.toSubalgebra ↔ O = maximalNumberFieldOrder K := by
  refine ⟨fun _ ↦ NumberFieldOrder.ext ?_, ?_⟩
  · rw [maximalNumberFieldOrder_toSubalgebra]
    refine le_antisymm O.le_ringOfIntegers fun x hx ↦ ?_
    rw [mem_integralClosure_iff] at hx
    obtain ⟨y, rfl⟩ := (IsIntegrallyClosed.isIntegral_iff (R := O.toSubalgebra) (K := K)).mp
      (IsIntegral.tower_top hx)
    exact y.property
  · rintro rfl
    rw [maximalNumberFieldOrder_toSubalgebra]
    exact integralClosure.isIntegrallyClosedOfFiniteExtension ℚ

/-- An order `O` in a number field `K` is a Dedekind domain if and only if `O` is maximal. -/
theorem isDedekindDomain_toSubalgebra_iff :
    IsDedekindDomain O.toSubalgebra ↔ O = maximalNumberFieldOrder K := by
  refine ⟨fun _ ↦ O.isIntegrallyClosed_toSubalgebra_iff.mp inferInstance, ?_⟩
  rintro rfl
  have _ : IsIntegrallyClosed (maximalNumberFieldOrder K).toSubalgebra :=
    (maximalNumberFieldOrder K).isIntegrallyClosed_toSubalgebra_iff.mpr rfl
  have _ : IsDedekindRing (maximalNumberFieldOrder K).toSubalgebra :=
    { toIsNoetherian := inferInstance, toDimensionLEOne := inferInstance,
      toIsIntegralClosure :=
        IsIntegrallyClosed.instIsIntegralClosure (R := (maximalNumberFieldOrder K).toSubalgebra) }
  exact {}

/-- Four-way equivalence for any order `O` in a number field `K`. -/
theorem tfae_isDedekindDomain_toSubalgebra :
    [IsDedekindDomain O.toSubalgebra, IsIntegrallyClosed O.toSubalgebra,
     O = maximalNumberFieldOrder K, O.index = 1].TFAE := by
  tfae_have 1 ↔ 3 := O.isDedekindDomain_toSubalgebra_iff
  tfae_have 2 ↔ 3 := O.isIntegrallyClosed_toSubalgebra_iff
  tfae_have 4 ↔ 3 := O.index_eq_one_iff
  tfae_finish

/-- In a quadratic number field `K`, `O.discr` is fundamental if and only if `O` is maximal. -/
theorem isFundamentalDiscr_discr_iff_of_finrank_eq_two (hK : Module.finrank ℚ K = 2) :
    Int.IsFundamentalDiscr O.discr ↔ O = maximalNumberFieldOrder K := by
  rw [← O.index_eq_one_iff]
  refine ⟨fun hfund ↦ ?_, fun h1 ↦ ?_⟩
  · by_contra hidx
    obtain ⟨p, hp, n, hn⟩ := Nat.ne_one_iff_exists_prime_dvd.mp hidx
    have hdisc := O.discr_eq_index_sq_mul
    rw [hn, Nat.cast_mul, mul_pow, mul_assoc] at hdisc
    apply (Int.isFundamentalDiscr_iff_forall_prime.mp hfund).2 p hp
    refine ⟨(n : ℤ) ^ 2 * NumberField.discr K, hdisc, ?_⟩
    rw [Int.mul_emod, Int.sq_emod_four]
    rcases TauCeti.NumberField.discr_emod_four_eq_zero_or_one K with hd | hd
    · simp [hd]
    · simp only [hd, mul_one]; omega
  · rw [O.discr_eq_index_sq_mul, h1]
    have : Algebra.IsQuadraticExtension ℚ K := ⟨hK⟩
    simpa using NumberField.QuadraticField.isFundamentalDiscr_discr K

/-- In a quadratic number field `K`, `O` is Dedekind iff `O.discr` is fundamental. -/
theorem isDedekindDomain_iff_isFundamentalDiscr (hK : Module.finrank ℚ K = 2) :
    IsDedekindDomain O.toSubalgebra ↔ Int.IsFundamentalDiscr O.discr :=
  O.isDedekindDomain_toSubalgebra_iff.trans
    (O.isFundamentalDiscr_discr_iff_of_finrank_eq_two hK).symm

/-- In a quadratic number field `K`, `O` is integrally closed iff `O.discr` is fundamental. -/
theorem isIntegrallyClosed_iff_isFundamentalDiscr (hK : Module.finrank ℚ K = 2) :
    IsIntegrallyClosed O.toSubalgebra ↔ Int.IsFundamentalDiscr O.discr :=
  O.isIntegrallyClosed_toSubalgebra_iff.trans
    (O.isFundamentalDiscr_discr_iff_of_finrank_eq_two hK).symm

/-- Five-way equivalence for an order `O` in a quadratic number field `K`. -/
theorem tfae_isDedekindDomain_of_finrank_eq_two (hK : Module.finrank ℚ K = 2) :
    [IsDedekindDomain O.toSubalgebra, IsIntegrallyClosed O.toSubalgebra,
     O = maximalNumberFieldOrder K, O.index = 1, Int.IsFundamentalDiscr O.discr].TFAE := by
  tfae_have 1 ↔ 3 := O.isDedekindDomain_toSubalgebra_iff
  tfae_have 2 ↔ 3 := O.isIntegrallyClosed_toSubalgebra_iff
  tfae_have 4 ↔ 3 := O.index_eq_one_iff
  tfae_have 5 ↔ 3 := O.isFundamentalDiscr_discr_iff_of_finrank_eq_two hK
  tfae_finish

end GeneralOrders

end NumberFieldOrder

end TauCeti.GlobalNumberFields
