module

public import PaperLib.FieldTheory.Finite.IrreducibleCount
public import PaperLib.FieldTheory.Finite.FrobeniusOrder.Structure

import Mathlib.Data.Nat.Totient
import Mathlib.GroupTheory.SpecificGroups.Cyclic
import TauCeti.Data.ZMod.Count
import TauCeti.FieldTheory.Finite.EulerCriterion

/-!
# Partition and Enumeration Theory for Frobenius Orders and Structural Elements

This module develops the cardinality, partition, and polynomial-counting theory built on
`PaperLib.FieldTheory.Finite.FrobeniusOrder.{Totient,Basic,Structure}`:

1. **Order and Frobenius-Order Fiber Counts**: `PaperLib.FiniteField.natCard_setOf_fqOrder_eq`,
   `PaperLib.FiniteField.natCard_setOf_orderOf_eq`, `PaperLib.FiniteField.natCard_isRPrimitive`.
2. **Multiplicative Power Partitions and $m$-Free Enumeration**:
   `PaperLib.FiniteField.setOf_rPow_units_eq_biUnion_isRPrimitive`,
   `PaperLib.FiniteField.pairwiseDisjoint_setOf_isRPrimitive`,
   `PaperLib.FiniteField.natCard_setOf_rPow_units`, `PaperLib.FiniteField.natCard_isMFree`.
3. **Frobenius Operator Ranges, $g$-Free Enumeration, and Coprime Trace-Zero Divisor Sums**:
   `PaperLib.FiniteField.range_frobeniusLinearMap_eq_setOf_fqOrder_dvd`,
   `PaperLib.FiniteField.setOf_fqOrder_dvd_divByMonic_eq_biUnion`,
   `PaperLib.FiniteField.pairwiseDisjoint_setOf_fqOrder_eq_divByMonic`,
   `PaperLib.FiniteField.natCard_range_frobeniusLinearMap`, `PaperLib.FiniteField.natCard_isGFree`,
   `PaperLib.FiniteField.sum_monicDivisors_not_X_sub_one_dvd_eulerTotient`.
4. **Irreducible and $k$-Normal Polynomial Counting**:
   `PaperLib.Polynomial.polyOrder_eq_dvd_eulerTotient`,
   `PaperLib.Polynomial.natCard_monicIrreducibles_fqOrder_eq`,
   `PaperLib.Polynomial.natCard_isKNormal_of_natDegree_eq`, plus concrete counting witnesses.

## Main declarations

* `PaperLib.FiniteField.natCard_setOf_fqOrder_eq`,
  `PaperLib.FiniteField.natCard_setOf_orderOf_eq`, `PaperLib.FiniteField.natCard_isRPrimitive`,
  `PaperLib.FiniteField.setOf_rPow_units_eq_biUnion_isRPrimitive`,
  `PaperLib.FiniteField.pairwiseDisjoint_setOf_isRPrimitive`,
  `PaperLib.FiniteField.natCard_setOf_rPow_units`, `PaperLib.FiniteField.natCard_isMFree`.
* `PaperLib.FiniteField.range_frobeniusLinearMap_eq_setOf_fqOrder_dvd`,
  `PaperLib.FiniteField.setOf_fqOrder_dvd_divByMonic_eq_biUnion`,
  `PaperLib.FiniteField.pairwiseDisjoint_setOf_fqOrder_eq_divByMonic`,
  `PaperLib.FiniteField.natCard_range_frobeniusLinearMap`, `PaperLib.FiniteField.natCard_isGFree`,
  `PaperLib.FiniteField.sum_monicDivisors_not_X_sub_one_dvd_eulerTotient`.
* `PaperLib.Polynomial.polyOrder_eq_dvd_eulerTotient`,
  `PaperLib.Polynomial.natCard_monicIrreducibles_fqOrder_eq`,
  `PaperLib.Polynomial.natCard_isKNormal_of_natDegree_eq`.
* `PaperLib.FiniteField.natCard_isMFree_three_galoisField_two_two`,
  `PaperLib.FiniteField.natCard_isGFree_X_sq_sub_one_galoisField_two_two`,
  `PaperLib.Polynomial.natCard_isNormalPoly_deg_two_zmod_two`,
  `PaperLib.Polynomial.natCard_isKNormal_one_deg_two_zmod_two`.

## References

* Maithri K., Vadiraja Bhatta G. R., Indira K. P., Prasanna Poojary, *On \(\mathbb{F}_q\)-Order
  of Polynomials and Properties of \(r\)-Primitive and \(k\)-Normal Elements over Finite
  Fields*, arXiv:2601.09201 (2026) (source licensed under CC BY 4.0).
-/

public section

open _root_.Polynomial

namespace PaperLib.FiniteField

open _root_.FiniteField
open PaperLib.Polynomial (eulerTotient eulerTotient_of_ne_zero natCard_quotient_span
  mem_monicDivisors sum_monicDivisors_eulerTotient)
/-! ### 1. Cyclic Presentation of `E` as `F[X] / (X ^ [E : F] - 1)` -/
section CyclicPresentation
private noncomputable def frobeniusQuotNormalVec (F E : Type*) [Field F] [Fintype F] [Field E]
    [Finite E] [Algebra F E] : E :=
  (exists_isNormalElement F E).choose

private lemma frobeniusQuotNormalVec_spec (F E : Type*) [Field F] [Fintype F] [Field E]
    [Finite E] [Algebra F E] :
    (frobeniusLinearMap F E).IsCyclicVector (frobeniusQuotNormalVec F E) :=
  (isNormalElement_iff_isCyclicVector F).mp (exists_isNormalElement F E).choose_spec

private noncomputable def frobeniusQuotEquiv (F E : Type*) [Field F] [Fintype F] [Field E]
    [Finite E] [Algebra F E] :
    (F[X] ⧸ Ideal.span {(X ^ Module.finrank F E - 1 : F[X])}) ≃ₗ[F] E :=
  let hv := frobeniusQuotNormalVec_spec F E
  ((Submodule.quotEquivOfEq (Ideal.span {(X ^ Module.finrank F E - 1 : F[X])})
    (Ideal.span {minpoly F (frobeniusLinearMap F E)})
    (by rw [minpoly_frobeniusLinearMap])).restrictScalars F).trans
      ((hv.aevalQuotientEquiv.restrictScalars F).trans
        (Module.AEval'.of (frobeniusLinearMap F E)).symm)

private lemma frobeniusQuotEquiv_mk (F E : Type*) [Field F] [Fintype F] [Field E] [Finite E]
    [Algebra F E] (p : F[X]) :
    frobeniusQuotEquiv F E (Ideal.Quotient.mk (Ideal.span {(X ^ Module.finrank F E - 1 : F[X])})
      p) = Polynomial.aeval (frobeniusLinearMap F E) p (frobeniusQuotNormalVec F E) := by
  let hv := frobeniusQuotNormalVec_spec F E
  change (Module.AEval'.of (frobeniusLinearMap F E)).symm
    (hv.aevalQuotientEquiv (Ideal.Quotient.mk (Ideal.span {minpoly F (frobeniusLinearMap F E)}) p))
    = Polynomial.aeval (frobeniusLinearMap F E) p (frobeniusQuotNormalVec F E)
  rw [hv.aevalQuotientEquiv_mk, LinearEquiv.symm_apply_apply]

private lemma aeval_frobeniusLinearMap_normalVec_eq_zero_iff (F E : Type*) [Field F] [Fintype F]
    [Field E] [Finite E] [Algebra F E] (p : F[X]) :
    Polynomial.aeval (frobeniusLinearMap F E) p (frobeniusQuotNormalVec F E) = 0 ↔
      (X ^ Module.finrank F E - 1 : F[X]) ∣ p := by
  rw [← frobeniusQuotEquiv_mk, LinearEquiv.map_eq_zero_iff]
  exact Ideal.Quotient.eq_zero_iff_mem.trans Ideal.mem_span_singleton

private lemma aeval_frobeniusLinearMap_mul (F E : Type*) [Field F] [Fintype F] [Field E]
    [Algebra F E] (p q : F[X]) (a : E) :
    Polynomial.aeval (frobeniusLinearMap F E) (p * q) a =
      Polynomial.aeval (frobeniusLinearMap F E) p
        (Polynomial.aeval (frobeniusLinearMap F E) q a) := by
  rw [map_mul, mul_apply_eq_comp]

private lemma mul_divByMonic_eq_of_dvd {F : Type*} [Field F] {P g : F[X]} (hg_mon : g.Monic)
    (hg_dvd : g ∣ P) : g * (P /ₘ g) = P := by
  have h := modByMonic_add_div P g
  rwa [(modByMonic_eq_zero_iff_dvd hg_mon).mpr hg_dvd, zero_add] at h
end CyclicPresentation
/-! ### 2. Frobenius-Order and Multiplicative-Order Fiber Counts -/
section FiberCounts

private lemma isCoprime_of_dvd_mul_iff {F : Type*} [Field F] {q f : F[X]} (hf : f ≠ 0) :
    IsCoprime q f ↔ ∀ h : F[X], f ∣ h * q → f ∣ h := by
  refine ⟨fun hcop h hdvd ↦ hcop.symm.dvd_of_dvd_mul_right hdvd, fun hforall ↦ ?_⟩
  classical
  set d := EuclideanDomain.gcd q f
  obtain ⟨f₁, hf₁⟩ := EuclideanDomain.gcd_dvd_right q f
  obtain ⟨q₁, hq₁⟩ := EuclideanDomain.gcd_dvd_left q f
  have hf_dvd : f ∣ f₁ * q := ⟨q₁, by rw [hq₁, ← mul_assoc, mul_comm f₁ d, ← hf₁]⟩
  obtain ⟨k, hk⟩ := hforall f₁ hf_dvd
  have hdk : d * k = 1 := mul_left_cancel₀ hf <| by
    calc f * (d * k) = d * (f * k) := by ring
      _ = d * f₁ := by rw [← hk]
      _ = f := hf₁.symm
      _ = f * 1 := (mul_one f).symm
  refine ⟨EuclideanDomain.gcdA q f * k, EuclideanDomain.gcdB q f * k, ?_⟩
  have hbez := (EuclideanDomain.gcd_eq_gcd_ab q f).symm
  calc EuclideanDomain.gcdA q f * k * q + EuclideanDomain.gcdB q f * k * f
      = (q * EuclideanDomain.gcdA q f + f * EuclideanDomain.gcdB q f) * k := by ring
    _ = d * k := by rw [hbez]
    _ = 1 := hdk

private lemma isUnit_mk_iff_isCoprime {F : Type*} [Field F] {f q : F[X]} :
    IsUnit (Ideal.Quotient.mk (Ideal.span {f}) q) ↔ IsCoprime q f := by
  constructor
  · rintro ⟨u, hu⟩
    obtain ⟨r, hr⟩ := Ideal.Quotient.mk_surjective ((u⁻¹ : (F[X] ⧸ Ideal.span {f})ˣ) :
      F[X] ⧸ Ideal.span {f})
    have hqr : Ideal.Quotient.mk (Ideal.span {f}) (q * r) = 1 := by
      rw [map_mul, ← hu, hr, Units.mul_inv]
    obtain ⟨s, hs⟩ := Ideal.mem_span_singleton.mp (Ideal.Quotient.eq.mp hqr)
    exact ⟨r, -s, by linear_combination hs⟩
  · rintro ⟨a, b, hab⟩
    refine IsUnit.of_mul_eq_one (Ideal.Quotient.mk (Ideal.span {f}) a) ?_
    rw [← map_mul, ← map_one (Ideal.Quotient.mk (Ideal.span {f})), Ideal.Quotient.eq,
      Ideal.mem_span_singleton]
    exact ⟨-b, by linear_combination hab⟩

private noncomputable def mulQuotLift {F E : Type*} [Field F] [Fintype F] [Field E] [Finite E]
    [Algebra F E] (a b : F[X]) (hab : a * b = X ^ Module.finrank F E - 1) :
    (F[X] ⧸ Ideal.span {b}) →+ E :=
  QuotientAddGroup.lift (Ideal.span {b}).toAddSubgroup
    { toFun := fun q ↦
        Polynomial.aeval (frobeniusLinearMap F E) (a * q) (frobeniusQuotNormalVec F E)
      map_zero' := by simp
      map_add' := fun q₁ q₂ ↦ by rw [mul_add, map_add, LinearMap.add_apply] }
    (fun q hq ↦ by
      obtain ⟨r, rfl⟩ := Ideal.mem_span_singleton.mp hq
      change Polynomial.aeval (frobeniusLinearMap F E) (a * (b * r))
        (frobeniusQuotNormalVec F E) = 0
      rw [aeval_frobeniusLinearMap_normalVec_eq_zero_iff]
      exact ⟨r, by rw [← hab]; ring⟩)

private lemma mulQuotLift_mk {F E : Type*} [Field F] [Fintype F] [Field E] [Finite E]
    [Algebra F E] (a b : F[X]) (hab : a * b = X ^ Module.finrank F E - 1) (q : F[X]) :
    mulQuotLift a b hab (Ideal.Quotient.mk (Ideal.span {b}) q) =
      Polynomial.aeval (frobeniusLinearMap F E) (a * q) (frobeniusQuotNormalVec F E) := rfl

private lemma mulQuotLift_injective {F E : Type*} [Field F] [Fintype F] [Field E] [Finite E]
    [Algebra F E] {a b : F[X]} (hab : a * b = X ^ Module.finrank F E - 1) (ha0 : a ≠ 0) :
    Function.Injective (mulQuotLift a b hab) := by
  intro x y hxy
  obtain ⟨q₁, rfl⟩ := Ideal.Quotient.mk_surjective x
  obtain ⟨q₂, rfl⟩ := Ideal.Quotient.mk_surjective y
  have hsub : mulQuotLift a b hab (Ideal.Quotient.mk (Ideal.span {b}) (q₁ - q₂)) = 0 := by
    change mulQuotLift a b hab ((Ideal.Quotient.mk (Ideal.span {b})) q₁ -
      (Ideal.Quotient.mk (Ideal.span {b})) q₂) = 0
    rw [map_sub, hxy, sub_self]
  rw [mulQuotLift_mk, aeval_frobeniusLinearMap_normalVec_eq_zero_iff, ← hab] at hsub
  exact Ideal.Quotient.eq.mpr (Ideal.mem_span_singleton.mpr ((mul_dvd_mul_iff_left ha0).mp hsub))

/-- **Frobenius-Order Fiber Count**: for every finite extension `E / F` of finite fields and every
monic divisor `f ∣ X ^ Module.finrank F E - 1`, the number of elements `α : E` with
`fqOrder F α = f` equals `eulerTotient f`. -/
theorem natCard_setOf_fqOrder_eq {F E : Type*} [Field F] [Finite F] [Field E] [Finite E]
    [Algebra F E] {f : F[X]} (hf_mon : f.Monic) (hf_dvd : f ∣ X ^ Module.finrank F E - 1) :
    Nat.card {α : E // fqOrder F α = f} = eulerTotient f := by
  let _ := Fintype.ofFinite F
  have : FiniteDimensional F E := Module.Finite.of_finite
  set P : F[X] := X ^ Module.finrank F E - 1
  have hf0 : f ≠ 0 := hf_mon.ne_zero
  have hP0 : (X ^ Module.finrank F E - 1 : F[X]) ≠ 0 :=
    X_pow_sub_C_ne_zero Module.finrank_pos 1
  set g : F[X] := P /ₘ f
  have hPg : g * f = X ^ Module.finrank F E - 1 := by
    rw [mul_comm]; exact mul_divByMonic_eq_of_dvd hf_mon hf_dvd
  have hg0 : g ≠ 0 := left_ne_zero_of_mul (hPg.symm ▸ hP0)
  let liftG := mulQuotLift g f hPg
  have hfq_iff : ∀ q : F[X],
      fqOrder F (liftG (Ideal.Quotient.mk (Ideal.span {f}) q)) = f ↔ IsCoprime q f := by
    intro q; rw [mulQuotLift_mk]
    have hdvd_f : fqOrder F (Polynomial.aeval (frobeniusLinearMap F E) (g * q)
        (frobeniusQuotNormalVec F E)) ∣ f := by
      rw [fqOrder_dvd_iff, ← aeval_frobeniusLinearMap_mul,
        aeval_frobeniusLinearMap_normalVec_eq_zero_iff, ← hPg]
      exact ⟨q, by ring⟩
    have hdvd_iff : ∀ h : F[X],
        fqOrder F (Polynomial.aeval (frobeniusLinearMap F E) (g * q)
          (frobeniusQuotNormalVec F E)) ∣ h ↔ f ∣ h * q := by
      intro h
      rw [fqOrder_dvd_iff, ← aeval_frobeniusLinearMap_mul,
        aeval_frobeniusLinearMap_normalVec_eq_zero_iff, ← hPg,
        show h * (g * q) = g * (h * q) by ring, mul_dvd_mul_iff_left hg0]
    refine ⟨fun heq ↦ (isCoprime_of_dvd_mul_iff hf0).mpr fun h hfq ↦ ?_, fun hcop ↦ ?_⟩
    · have hd := (hdvd_iff h).mpr hfq; rwa [heq] at hd
    · have hf_dvd_ord := hcop.symm.dvd_of_dvd_mul_right ((hdvd_iff _).mp dvd_rfl)
      exact eq_of_monic_of_associated (fqOrder_monic _) hf_mon
        (associated_of_dvd_dvd hdvd_f hf_dvd_ord)
  let Φ : (F[X] ⧸ Ideal.span {f})ˣ → {α : E // fqOrder F α = f} :=
    fun u ↦ ⟨liftG u.val, by
      obtain ⟨q, hq⟩ := Ideal.Quotient.mk_surjective (u : F[X] ⧸ Ideal.span {f})
      rw [← hq]; exact (hfq_iff q).mpr (isUnit_mk_iff_isCoprime.mp (hq ▸ u.isUnit))⟩
  have hΦ_bij : Function.Bijective Φ := by
    refine ⟨fun u₁ u₂ hu ↦ Units.ext (mulQuotLift_injective hPg hg0 (congrArg Subtype.val hu)), ?_⟩
    rintro ⟨α, hα⟩
    have hP_alpha : Polynomial.aeval (frobeniusLinearMap F E) f α = 0 :=
      fqOrder_dvd_iff.mp (hα ▸ dvd_rfl)
    obtain ⟨p, hp⟩ := (frobeniusQuotEquiv F E).surjective α
    obtain ⟨p, rfl⟩ := Ideal.Quotient.mk_surjective p
    rw [frobeniusQuotEquiv_mk] at hp
    have hf_p : P ∣ f * p := by
      rw [← aeval_frobeniusLinearMap_normalVec_eq_zero_iff, aeval_frobeniusLinearMap_mul, hp]
      exact hP_alpha
    have hg_dvd_p : g ∣ p := (mul_dvd_mul_iff_left hf0).mp (by rwa [mul_comm f g, hPg])
    obtain ⟨q, rfl⟩ := hg_dvd_p
    have hq_alpha : liftG (Ideal.Quotient.mk (Ideal.span {f}) q) = α := by rw [mulQuotLift_mk, hp]
    exact ⟨(isUnit_mk_iff_isCoprime.mpr ((hfq_iff q).mp (hq_alpha.symm ▸ hα))).unit,
      Subtype.ext hq_alpha⟩
  rw [eulerTotient_of_ne_zero hf0]
  exact (Nat.card_congr (Equiv.ofBijective Φ hΦ_bij)).symm

/-- **Exact Multiplicative-Order Fiber Count**: for any divisor `t ∣ Nat.card E - 1`, the number
of nonzero elements `α : E` with `orderOf α = (Nat.card E - 1) / t` equals
`((Nat.card E - 1) / t).totient`. -/
theorem natCard_setOf_orderOf_eq {E : Type*} [Field E] [Finite E] {t : ℕ}
    (ht : t ∣ Nat.card E - 1) :
    Nat.card {α : E // α ≠ 0 ∧ orderOf α = (Nat.card E - 1) / t} =
      ((Nat.card E - 1) / t).totient := by
  classical
  let _ := Fintype.ofFinite E
  let _ : Fintype Eˣ := Fintype.ofFinite Eˣ
  set d := (Nat.card E - 1) / t
  have hd_dvd : d ∣ Fintype.card Eˣ := by
    rw [← Nat.card_eq_fintype_card, Nat.card_units]
    exact Nat.div_dvd_of_dvd ht
  have heq : {α : E // α ≠ 0 ∧ orderOf α = d} ≃ {u : Eˣ // orderOf u = d} :=
    { toFun := fun ⟨α, hα0, hord⟩ ↦ ⟨Units.mk0 α hα0, by rwa [← orderOf_units, Units.val_mk0]⟩
      invFun := fun ⟨u, hord⟩ ↦ ⟨u.val, u.ne_zero, by rwa [orderOf_units]⟩
      left_inv := fun ⟨_, _, _⟩ ↦ rfl
      right_inv := fun ⟨_, _⟩ ↦ Subtype.ext (Units.ext rfl) }
  rw [Nat.card_congr heq, Nat.card_eq_fintype_card, Fintype.card_subtype]
  exact IsCyclic.card_orderOf_eq_totient hd_dvd

/-- **Count of $t$-Primitive Elements**: for any `t ∣ Nat.card E - 1`, the number of `t`-primitive
elements in `E` equals `((Nat.card E - 1) / t).totient`. -/
theorem natCard_isRPrimitive {E : Type*} [Field E] [Finite E] {t : ℕ} (ht : t ∣ Nat.card E - 1) :
    Nat.card {α : E // IsRPrimitive t α} = ((Nat.card E - 1) / t).totient := by
  have heq : {α : E // IsRPrimitive t α} ≃ {α : E // α ≠ 0 ∧ orderOf α = (Nat.card E - 1) / t} :=
    Equiv.subtypeEquivRight fun α ↦ by simp [isRPrimitive_iff, ht]
  rw [Nat.card_congr heq, natCard_setOf_orderOf_eq ht]

end FiberCounts

/-! ### 3. $r$-th Power Partition and Multiplicatively $m$-Free Elements -/

section RPowAndMFree

variable {E : Type*} [Field E]

/-- Pairwise disjointness of the `IsRPrimitive t` strata over `t ∈ (Nat.card E - 1).divisors`. -/
theorem pairwiseDisjoint_setOf_isRPrimitive :
    (((Nat.card E - 1).divisors : Finset ℕ) : Set ℕ).PairwiseDisjoint
      fun t ↦ {α : E | IsRPrimitive t α} := by
  intro t₁ ht₁ t₂ ht₂ hne
  rw [Finset.mem_coe, Nat.mem_divisors] at ht₁ ht₂
  refine Set.disjoint_left.mpr fun α h₁ h₂ ↦ hne ?_
  rw [Set.mem_ofPred_eq, isRPrimitive_iff] at h₁ h₂
  have hdiv : (Nat.card E - 1) / t₁ = (Nat.card E - 1) / t₂ := h₁.2.2.symm.trans h₂.2.2
  have hN_pos : 0 < Nat.card E - 1 := by omega
  have hmul : t₁ * ((Nat.card E - 1) / t₁) = t₂ * ((Nat.card E - 1) / t₂) := by
    rw [Nat.mul_div_cancel' ht₁.1, Nat.mul_div_cancel' ht₂.1]
  rw [hdiv] at hmul
  exact mul_right_cancel₀ (Nat.div_pos (Nat.le_of_dvd hN_pos ht₂.1)
    (Nat.pos_of_dvd_of_pos ht₂.1 hN_pos)).ne' hmul
variable [Finite E]
/-- **$r$-th Power Partition by $t$-Primitive Elements**: for `r ∣ Nat.card E - 1`, the set of
nonzero $r$-th powers in `E` equals the disjoint union of `{α : E | IsRPrimitive t α}` over
`t ∈ (Nat.card E - 1).divisors.filter (r ∣ ·)`. -/
theorem setOf_rPow_units_eq_biUnion_isRPrimitive {r : ℕ} (hr : r ∣ Nat.card E - 1) :
    {x : E | x ≠ 0 ∧ ∃ β : E, β ≠ 0 ∧ β ^ r = x} =
      ⋃ t ∈ (Nat.card E - 1).divisors.filter (r ∣ ·), {α : E | IsRPrimitive t α} := by
  set N := Nat.card E - 1
  have hN_pos : 0 < N := by change 0 < Nat.card E - 1; rw [← Nat.card_units]; exact Nat.card_pos
  have hr_pos : 0 < r := Nat.pos_of_dvd_of_pos hr hN_pos
  ext x
  simp only [Set.mem_ofPred_eq, Set.mem_iUnion, Finset.mem_filter,
    Nat.mem_divisors, exists_prop, isRPrimitive_iff]
  constructor
  · rintro ⟨hx0, β, _, hβr⟩
    have hord_dvd_Nr : orderOf x ∣ N / r := orderOf_dvd_of_pow_eq_one <|
      (TauCeti.FiniteField.exists_pow_eq_iff_pow_card_sub_one_div_eq_one hr hx0).mp ⟨β, hβr⟩
    let u : Eˣ := Units.mk0 x hx0
    have hord_dvd_N : orderOf x ∣ N := by
      have hu := orderOf_dvd_natCard u; rwa [Nat.card_units, ← orderOf_units] at hu
    set t := N / orderOf x
    have ht_dvd : t ∣ N := Nat.div_dvd_of_dvd hord_dvd_N
    have ht_eq : N / t = orderOf x := Nat.div_div_self hord_dvd_N hN_pos.ne'
    have hrt : r ∣ t := by
      rw [← ht_eq] at hord_dvd_Nr; exact (Nat.div_dvd_div_iff_left hN_pos ht_dvd hr).mp hord_dvd_Nr
    exact ⟨t, ⟨⟨ht_dvd, hN_pos.ne'⟩, hrt⟩, hx0, ht_dvd, ht_eq.symm⟩
  · rintro ⟨t, ⟨⟨ht_dvd, _⟩, hrt⟩, hx0, _, hord_eq⟩
    refine ⟨hx0, ?_⟩
    have hord_dvd_Nr : orderOf x ∣ N / r := by
      rw [hord_eq]; exact (Nat.div_dvd_div_iff_left hN_pos ht_dvd hr).mpr hrt
    obtain ⟨β, hβ⟩ := (TauCeti.FiniteField.exists_pow_eq_iff_pow_card_sub_one_div_eq_one hr hx0).mpr
      (orderOf_dvd_iff_pow_eq_one.mp hord_dvd_Nr)
    exact ⟨β, fun h0 ↦ hx0 (by rw [← hβ, h0, zero_pow hr_pos.ne']), hβ⟩

/-- Cardinality of the nonzero $r$-th powers in `E` for `r ∣ Nat.card E - 1`. -/
theorem natCard_setOf_rPow_units {r : ℕ} (hr : r ∣ Nat.card E - 1) :
    Nat.card {x : E // x ≠ 0 ∧ ∃ β : E, β ≠ 0 ∧ β ^ r = x} = (Nat.card E - 1) / r := by
  have heq : {x : E // x ≠ 0 ∧ ∃ β : E, β ≠ 0 ∧ β ^ r = x} ≃
      (powMonoidHom r : Eˣ →* Eˣ).range :=
    { toFun := fun p ↦ ⟨Units.mk0 p.val p.property.1, ⟨Units.mk0 p.property.2.choose
        p.property.2.choose_spec.1,
        Units.ext (by simp [p.property.2.choose_spec.2])⟩⟩
      invFun := fun u ↦ ⟨u.val.val, u.val.ne_zero, u.property.choose.val,
          u.property.choose.ne_zero, by
        simpa using congrArg Units.val u.property.choose_spec⟩
      left_inv := fun ⟨_, _, _⟩ ↦ rfl
      right_inv := fun ⟨_, _⟩ ↦ Subtype.ext (Units.ext rfl) }
  rw [Nat.card_congr heq, IsCyclic.card_powMonoidHom_range (G := Eˣ) r, Nat.card_units,
    Nat.gcd_eq_right hr]

/-- **Enumeration of Multiplicatively $m$-Free Elements**: for `m ∣ Nat.card E - 1`, the number of
$m$-free elements in `E` equals `m.totient * (Nat.card E - 1) / m`. -/
theorem natCard_isMFree {m : ℕ} (hm : m ∣ Nat.card E - 1) :
    Nat.card {α : E // IsMFree m α} = m.totient * (Nat.card E - 1) / m := by
  classical
  let _ := Fintype.ofFinite E
  let _ : Fintype Eˣ := Fintype.ofFinite Eˣ
  set N := Nat.card E - 1
  have hN_pos : 0 < N := by change 0 < Nat.card E - 1; rw [← Nat.card_units]; exact Nat.card_pos
  have hm_pos : 0 < m := Nat.pos_of_dvd_of_pos hm hN_pos
  have _ : NeZero m := ⟨hm_pos.ne'⟩
  have _ : NeZero N := ⟨hN_pos.ne'⟩
  obtain ⟨g, hg⟩ := IsCyclic.exists_generator (α := Eˣ)
  have hord_g : orderOf g = N := by
    rw [orderOf_eq_card_of_forall_mem_zpowers hg, Nat.card_units]
  have hfree_iff : ∀ k : ℕ, IsMFree m ((g ^ k : Eˣ) : E) ↔ Nat.Coprime m k := by
    intro k
    rw [isMFree_iff]
    have hpow_ne0 : ((g ^ k : Eˣ) : E) ≠ 0 := (g ^ k).ne_zero
    have hord_gk : orderOf ((g ^ k : Eˣ) : E) = N / N.gcd k := by
      rw [orderOf_units, orderOf_pow, hord_g]
    constructor
    · rintro ⟨_, _, hdiv⟩
      rw [Nat.coprime_iff_gcd_eq_one]
      have hd_dvd_m : Nat.gcd m k ∣ m := Nat.gcd_dvd_left m k
      have hd_dvd_N : Nat.gcd m k ∣ N := hd_dvd_m.trans hm
      have hpow_eq : ∃ β : E, β ^ Nat.gcd m k = ((g ^ k : Eˣ) : E) := by
        rw [TauCeti.FiniteField.exists_pow_eq_iff_pow_card_sub_one_div_eq_one hd_dvd_N hpow_ne0]
        change ((g ^ k : Eˣ) : E) ^ (N / Nat.gcd m k) = 1
        rw [← Units.val_pow_eq_pow_val, Units.val_eq_one, ← orderOf_dvd_iff_pow_eq_one,
          orderOf_pow, hord_g]
        exact (Nat.div_dvd_div_iff_left hN_pos (Nat.gcd_dvd_left N k) hd_dvd_N).mpr
          (Nat.dvd_gcd ((Nat.gcd_dvd_left m k).trans hm) (Nat.gcd_dvd_right m k))
      obtain ⟨β, hβ⟩ := hpow_eq; exact hdiv (Nat.gcd m k) hd_dvd_m β hβ
    · intro hcop; refine ⟨hpow_ne0, hm, fun d hd β hβ ↦ ?_⟩
      have hd_dvd_N : d ∣ N := hd.trans hm
      have hord_dvd : orderOf ((g ^ k : Eˣ) : E) ∣ N / d := orderOf_dvd_of_pow_eq_one <|
        (TauCeti.FiniteField.exists_pow_eq_iff_pow_card_sub_one_div_eq_one hd_dvd_N hpow_ne0).mp
          ⟨β, hβ⟩
      rw [hord_gk] at hord_dvd
      have hd_dvd_gcd : d ∣ N.gcd k :=
        (Nat.div_dvd_div_iff_left hN_pos (Nat.gcd_dvd_left N k) hd_dvd_N).mp hord_dvd
      exact Nat.eq_one_of_dvd_coprimes hcop hd (hd_dvd_gcd.trans (Nat.gcd_dvd_right N k))
  let powEquiv : ZMod N ≃ Eˣ := Equiv.ofBijective (fun x : ZMod N ↦ g ^ x.val) ⟨by
    intro x y hxy
    have hlt : ∀ z : ZMod N, z.val ∈ Set.Iio (orderOf g) := fun z ↦ by rw [hord_g]; exact z.val_lt
    have hval : x.val = y.val := pow_injOn_Iio_orderOf (hlt x) (hlt y) hxy
    rw [← ZMod.natCast_zmod_val x, ← ZMod.natCast_zmod_val y, hval], fun u ↦ by
    obtain ⟨k, hk⟩ := (Submonoid.mem_powers_iff u g).mp
      ((isOfFinOrder_of_finite g).mem_powers_iff_mem_zpowers.mpr (hg u))
    refine ⟨(k : ZMod N), ?_⟩; dsimp only; rw [ZMod.val_natCast, ← hord_g, pow_mod_orderOf, hk]⟩
  have hpow_symm : ∀ u : Eˣ, g ^ (powEquiv.symm u).val = u := fun u ↦ powEquiv.apply_symm_apply u
  let Φ : {x : ZMod N // IsUnit (x.val : ZMod m)} ≃ {α : E // IsMFree m α} :=
    { toFun := fun ⟨x, hx⟩ ↦ ⟨((g ^ x.val : Eˣ) : E), by
        rw [hfree_iff, Nat.coprime_comm]; rwa [ZMod.isUnit_iff_coprime] at hx⟩
      invFun := fun ⟨α, hα⟩ ↦
        ⟨powEquiv.symm (Units.mk0 α ((isMFree_iff).mp hα).1), by
          have hα0 : α ≠ 0 := ((isMFree_iff).mp hα).1
          rw [ZMod.isUnit_iff_coprime, Nat.coprime_comm]
          exact (hfree_iff _).mp (by simpa [hpow_symm (Units.mk0 α hα0)] using hα)⟩
      left_inv := fun ⟨x, _⟩ ↦ Subtype.ext <| by
        have hmk : Units.mk0 ((g ^ x.val : Eˣ) : E) (g ^ x.val).ne_zero = g ^ x.val := Units.ext rfl
        change powEquiv.symm (Units.mk0 ((g ^ x.val : Eˣ) : E) _) = x
        rw [hmk, show g ^ x.val = powEquiv x from rfl, powEquiv.symm_apply_apply]
      right_inv := fun ⟨α, hα⟩ ↦ Subtype.ext <|
        congrArg Units.val (hpow_symm (Units.mk0 α ((isMFree_iff).mp hα).1)) }
  have hcount := ZMod.mul_card_filter_natCast_val (m := m) (n := N) hm
    (Q := fun y : ZMod m ↦ IsUnit y)
  have hy_card : Finset.card (Finset.filter (fun y : ZMod m ↦ IsUnit y) Finset.univ) =
      m.totient := by
    rw [← ZMod.card_units_eq_totient m, ← Fintype.card_subtype]
    exact Fintype.card_congr
      (Submonoid.unitsTypeEquivIsUnitSubmonoid (M := ZMod m)).toEquiv.symm
  have hcard_x : Nat.card {α : E // IsMFree m α} =
      Finset.card (Finset.filter (fun x : ZMod N ↦ IsUnit (x.val : ZMod m)) Finset.univ) := by
    rw [← Nat.card_congr Φ, Nat.card_eq_fintype_card, Fintype.card_subtype]
  rw [hy_card, ← hcard_x] at hcount
  exact Nat.eq_div_of_mul_eq_right hm_pos.ne' (hcount.trans (mul_comm N m.totient))

end RPowAndMFree

/-! ### 4. Frobenius Operator Ranges, $g$-Free Elements, and Trace-Zero Divisor Sums -/

section RangeAndGFree

/-- **Frobenius Operator Range Characterization**: for `f ∣ X ^ Module.finrank F E - 1`, the
image of `Polynomial.aeval (frobeniusLinearMap F E) f` equals the set of elements whose
Frobenius order divides `(X ^ Module.finrank F E - 1) /ₘ normalize f`. -/
theorem range_frobeniusLinearMap_eq_setOf_fqOrder_dvd {F E : Type*} [Field F] [Fintype F]
    [DecidableEq F] [Field E] [Finite E] [Algebra F E] {f : F[X]}
    (hf : f ∣ X ^ Module.finrank F E - 1) :
    {a : E | ∃ b : E, Polynomial.aeval (frobeniusLinearMap F E) f b = a} =
      {a : E | fqOrder F a ∣ (X ^ Module.finrank F E - 1) /ₘ normalize f} := by
  have : FiniteDimensional F E := Module.Finite.of_finite
  set P : F[X] := X ^ Module.finrank F E - 1
  have hP0 : P ≠ 0 := X_pow_sub_C_ne_zero Module.finrank_pos 1
  have hf0 : f ≠ 0 := fun h0 ↦ hP0 (zero_dvd_iff.mp (h0 ▸ hf))
  have hfm_mon : (normalize f).Monic := monic_normalize hf0
  set qf := P /ₘ normalize f
  have hP_eq : normalize f * qf = P :=
    mul_divByMonic_eq_of_dvd hfm_mon ((normalize_associated f).dvd.trans hf)
  have hqf0 : qf ≠ 0 := right_ne_zero_of_mul (hP_eq ▸ hP0)
  ext a
  simp only [Set.mem_ofPred_eq, fqOrder_dvd_iff]
  constructor
  · rintro ⟨b, rfl⟩
    rw [← aeval_frobeniusLinearMap_mul]
    have hP_dvd : P ∣ qf * f := by
      rw [← hP_eq, mul_comm (normalize f) qf]
      exact mul_dvd_mul_left qf (normalize_associated f).dvd
    obtain ⟨r, hr⟩ := hP_dvd
    rw [hr, show P = X ^ Module.finrank F E - 1 from rfl, map_mul,
      ← minpoly_frobeniusLinearMap F E, minpoly.aeval, zero_mul, LinearMap.zero_apply]
  · intro ha
    obtain ⟨p, hp⟩ := (frobeniusQuotEquiv F E).surjective a
    obtain ⟨p, rfl⟩ := Ideal.Quotient.mk_surjective p
    rw [frobeniusQuotEquiv_mk] at hp
    have hP_dvd : P ∣ qf * p := by
      rw [← aeval_frobeniusLinearMap_normalVec_eq_zero_iff, aeval_frobeniusLinearMap_mul, hp]
      exact ha
    have hfm_dvd_p : normalize f ∣ p :=
      (mul_dvd_mul_iff_left hqf0).mp (by rwa [mul_comm qf (normalize f), hP_eq])
    obtain ⟨r, hr⟩ := (normalize_associated f).dvd_iff_dvd_left.mp hfm_dvd_p
    refine ⟨Polynomial.aeval (frobeniusLinearMap F E) r (frobeniusQuotNormalVec F E), ?_⟩
    rw [← aeval_frobeniusLinearMap_mul, ← hr, hp]

/-- Pairwise disjointness of `{α : E | fqOrder F α = (X ^ Module.finrank F E - 1) /ₘ g}` as `g`
ranges over `(X ^ Module.finrank F E - 1 : F[X]).monicDivisors`. -/
theorem pairwiseDisjoint_setOf_fqOrder_eq_divByMonic {F E : Type*} [Field F] [Finite F] [Field E]
    [Finite E] [Algebra F E] :
    (((X ^ Module.finrank F E - 1 : F[X]).monicDivisors : Finset F[X]) : Set F[X]).PairwiseDisjoint
      fun g ↦ {α : E | fqOrder F α = (X ^ Module.finrank F E - 1) /ₘ g} := by
  have : FiniteDimensional F E := Module.Finite.of_finite
  set P : F[X] := X ^ Module.finrank F E - 1
  have hP0 : P ≠ 0 := X_pow_sub_C_ne_zero Module.finrank_pos 1
  intro g₁ hg₁ g₂ hg₂ hne
  rw [Finset.mem_coe, mem_monicDivisors hP0] at hg₁ hg₂
  refine Set.disjoint_left.mpr fun α h₁ h₂ ↦ hne ?_
  rw [Set.mem_ofPred_eq] at h₁ h₂
  have hdiv : P /ₘ g₁ = P /ₘ g₂ := h₁.symm.trans h₂
  have hPg₁ : g₁ * (P /ₘ g₁) = P := mul_divByMonic_eq_of_dvd hg₁.1 hg₁.2
  have hPg₂ : g₂ * (P /ₘ g₂) = P := mul_divByMonic_eq_of_dvd hg₂.1 hg₂.2
  apply mul_right_cancel₀ (right_ne_zero_of_mul (hPg₁ ▸ hP0))
  rw [hPg₁, hdiv, hPg₂]

/-- **Disjoint Union Decomposition of Frobenius Range Fibers**: for `f ∣ X ^ [E : F] - 1`,
`{a : E | fqOrder F a ∣ (X ^ [E : F] - 1) /ₘ normalize f}` equals the union of
`{α : E | fqOrder F α = (X ^ [E : F] - 1) /ₘ g}` over all monic divisors `g` of
`X ^ [E : F] - 1` divisible by `f`. -/
theorem setOf_fqOrder_dvd_divByMonic_eq_biUnion {F E : Type*} [Field F] [Finite F] [DecidableEq F]
    [Field E] [Finite E] [Algebra F E] {f : F[X]} (hf : f ∣ X ^ Module.finrank F E - 1) :
    {a : E | fqOrder F a ∣ (X ^ Module.finrank F E - 1) /ₘ normalize f} =
      ⋃ g ∈ {g : F[X] | g ∈ (X ^ Module.finrank F E - 1 : F[X]).monicDivisors ∧ f ∣ g},
        {α : E | fqOrder F α = (X ^ Module.finrank F E - 1) /ₘ g} := by
  have : FiniteDimensional F E := Module.Finite.of_finite
  set P : F[X] := X ^ Module.finrank F E - 1
  have hP0 : P ≠ 0 := X_pow_sub_C_ne_zero Module.finrank_pos 1
  have hf0 : f ≠ 0 := fun h0 ↦ hP0 (zero_dvd_iff.mp (h0 ▸ hf))
  have hfm_mon : (normalize f).Monic := monic_normalize hf0
  have hP_fm : normalize f * (P /ₘ normalize f) = P :=
    mul_divByMonic_eq_of_dvd hfm_mon ((normalize_associated f).dvd.trans hf)
  ext a
  simp only [Set.mem_ofPred_eq, Set.mem_iUnion, exists_prop, mem_monicDivisors hP0]
  constructor
  · intro ha
    have hord_mon : (fqOrder F a).Monic := fqOrder_monic a
    have hord_dvd : fqOrder F a ∣ P := fqOrder_dvd_X_pow_finrank_sub_one a
    set g := P /ₘ fqOrder F a
    have hP_ord : fqOrder F a * g = P := mul_divByMonic_eq_of_dvd hord_mon hord_dvd
    have hg_mon : g.Monic := hord_mon.of_mul_monic_left (hP_ord.symm ▸
      monic_X_pow_sub_one Module.finrank_pos.ne')
    have hg_dvd : g ∣ P := ⟨fqOrder F a, by rw [← hP_ord, mul_comm]⟩
    have hfm_dvd_g : normalize f ∣ g := by
      obtain ⟨k, hk⟩ := ha
      have hmul : fqOrder F a * g = fqOrder F a * (normalize f * k) := by
        calc fqOrder F a * g = P := hP_ord
          _ = normalize f * (P /ₘ normalize f) := hP_fm.symm
          _ = normalize f * (fqOrder F a * k) := by rw [hk]
          _ = fqOrder F a * (normalize f * k) := by ring
      exact ⟨k, mul_left_cancel₀ hord_mon.ne_zero hmul⟩
    refine ⟨g, ⟨⟨hg_mon, hg_dvd⟩, (normalize_associated f).dvd_iff_dvd_left.mp hfm_dvd_g⟩, ?_⟩
    apply mul_left_cancel₀ hg_mon.ne_zero
    rw [mul_comm g (fqOrder F a), hP_ord, mul_divByMonic_eq_of_dvd hg_mon hg_dvd]
  · rintro ⟨g, ⟨⟨hg_mon, hg_dvd⟩, hfg⟩, hord⟩
    rw [hord]
    have hP_g : g * (P /ₘ g) = P := mul_divByMonic_eq_of_dvd hg_mon hg_dvd
    obtain ⟨k, hk⟩ := (normalize_associated f).dvd_iff_dvd_left.mpr hfg
    refine ⟨k, (mul_left_cancel₀ hfm_mon.ne_zero ?_).symm⟩
    calc normalize f * (P /ₘ g * k) = (normalize f * k) * (P /ₘ g) := by ring
      _ = g * (P /ₘ g) := by rw [← hk]
      _ = P := hP_g
      _ = normalize f * (P /ₘ normalize f) := hP_fm.symm

/-- **Cardinality of Frobenius Operator Range**: for `f ∣ X ^ Module.finrank F E - 1`, the range
of `Polynomial.aeval (frobeniusLinearMap F E) f` has cardinality
`Nat.card F ^ (Module.finrank F E - f.natDegree)`. -/
theorem natCard_range_frobeniusLinearMap {F E : Type*} [Field F] [Fintype F] [Field E] [Finite E]
    [Algebra F E] {f : F[X]} (hf : f ∣ X ^ Module.finrank F E - 1) :
    Nat.card {a : E // ∃ b : E, Polynomial.aeval (frobeniusLinearMap F E) f b = a} =
      Nat.card F ^ (Module.finrank F E - f.natDegree) := by
  classical
  have : FiniteDimensional F E := Module.Finite.of_finite
  set P : F[X] := X ^ Module.finrank F E - 1
  have hP0 : (X ^ Module.finrank F E - 1 : F[X]) ≠ 0 :=
    X_pow_sub_C_ne_zero Module.finrank_pos 1
  have hf0 : f ≠ 0 := fun h0 ↦ hP0 (zero_dvd_iff.mp (h0 ▸ hf))
  have hfm_mon : (normalize f).Monic := monic_normalize hf0
  set qf := P /ₘ normalize f
  have hP_fm : normalize f * qf = X ^ Module.finrank F E - 1 :=
    mul_divByMonic_eq_of_dvd hfm_mon ((normalize_associated f).dvd.trans hf)
  have hqf0 : qf ≠ 0 := right_ne_zero_of_mul (hP_fm.symm ▸ hP0)
  have hdeg_qf : qf.natDegree = Module.finrank F E - f.natDegree := by
    rw [show qf = P /ₘ normalize f from rfl, natDegree_divByMonic P hfm_mon, natDegree_normalize,
      show P.natDegree = Module.finrank F E by
        simpa using natDegree_X_pow_sub_C (n := Module.finrank F E) (1 : F)]
  let Φ : (F[X] ⧸ Ideal.span {qf}) → {a : E // fqOrder F a ∣ qf} :=
    fun x ↦ ⟨mulQuotLift (normalize f) qf hP_fm x, by
      obtain ⟨r, rfl⟩ := Ideal.Quotient.mk_surjective x
      rw [mulQuotLift_mk, fqOrder_dvd_iff, ← aeval_frobeniusLinearMap_mul,
        aeval_frobeniusLinearMap_normalVec_eq_zero_iff, ← hP_fm]
      exact ⟨r, by ring⟩⟩
  have hΦ_bij : Function.Bijective Φ := by
    refine ⟨fun x y hxy ↦
      mulQuotLift_injective hP_fm hfm_mon.ne_zero (congrArg Subtype.val hxy), ?_⟩
    rintro ⟨a, ha⟩
    rw [fqOrder_dvd_iff] at ha
    obtain ⟨p, hp⟩ := (frobeniusQuotEquiv F E).surjective a
    obtain ⟨p, rfl⟩ := Ideal.Quotient.mk_surjective p
    rw [frobeniusQuotEquiv_mk] at hp
    have hP_dvd : P ∣ qf * p := by
      rw [← aeval_frobeniusLinearMap_normalVec_eq_zero_iff, aeval_frobeniusLinearMap_mul, hp]
      exact ha
    have hfm_dvd_p : normalize f ∣ p :=
      (mul_dvd_mul_iff_left hqf0).mp (by rwa [mul_comm qf (normalize f), hP_fm])
    obtain ⟨r, rfl⟩ := hfm_dvd_p
    exact ⟨Ideal.Quotient.mk (Ideal.span {qf}) r, Subtype.ext (by
      change mulQuotLift (normalize f) qf hP_fm (Ideal.Quotient.mk (Ideal.span {qf}) r) = a
      rw [mulQuotLift_mk, hp])⟩
  have heq : {a : E // ∃ b : E, Polynomial.aeval (frobeniusLinearMap F E) f b = a} ≃
      {a : E // fqOrder F a ∣ qf} :=
    Equiv.subtypeEquivRight fun a ↦ by
      simpa using congrArg (a ∈ ·) (range_frobeniusLinearMap_eq_setOf_fqOrder_dvd hf)
  rw [Nat.card_congr heq, ← Nat.card_congr (Equiv.ofBijective Φ hΦ_bij),
    natCard_quotient_span hqf0, hdeg_qf]

/-- **Enumeration of Additively $M$-Free ($g$-Free) Elements**: for `M ∣ X ^ [E : F] - 1`,
`Nat.card {α : E // IsGFree F M α} = eulerTotient M * Nat.card E / Nat.card F ^ M.natDegree`. -/
theorem natCard_isGFree {F E : Type*} [Field F] [Finite F] [Field E] [Finite E] [Algebra F E]
    {M : F[X]} (hM : M ∣ X ^ Module.finrank F E - 1) :
    Nat.card {α : E // IsGFree F M α} =
      eulerTotient M * Nat.card E / Nat.card F ^ M.natDegree := by
  classical
  let _ := Fintype.ofFinite F
  have : FiniteDimensional F E := Module.Finite.of_finite
  set P : F[X] := X ^ Module.finrank F E - 1
  have hP0 : P ≠ 0 := X_pow_sub_C_ne_zero Module.finrank_pos 1
  have hM0 : M ≠ 0 := fun h0 ↦ hP0 (zero_dvd_iff.mp (h0 ▸ hM))
  have hquot_eq : ∀ p : F[X],
      IsGFree F M (frobeniusQuotEquiv F E (Ideal.Quotient.mk (Ideal.span {P}) p)) ↔
        IsUnit (Ideal.Quotient.mk (Ideal.span {M}) p) := by
    intro p
    rw [isGFree_iff, frobeniusQuotEquiv_mk, isUnit_mk_iff_isCoprime]
    constructor
    · rintro ⟨_, hgfree⟩
      set d := EuclideanDomain.gcd p M
      set h := normalize d
      have hd0 : d ≠ 0 := fun h0 ↦ hM0 (zero_dvd_iff.mp (h0 ▸ EuclideanDomain.gcd_dvd_right p M))
      have hh_mon : h.Monic := monic_normalize hd0
      have hh_dvd_M : h ∣ M :=
        (normalize_associated d).dvd.trans (EuclideanDomain.gcd_dvd_right p M)
      have hh_dvd_p : h ∣ p :=
        (normalize_associated d).dvd.trans (EuclideanDomain.gcd_dvd_left p M)
      obtain ⟨b, hb⟩ := hh_dvd_p
      have hh1 : h = 1 := hgfree h hh_mon hh_dvd_M
        (Polynomial.aeval (frobeniusLinearMap F E) b (frobeniusQuotNormalVec F E)) (by
          change Polynomial.aeval (frobeniusLinearMap F E) h _ = _
          rw [← aeval_frobeniusLinearMap_mul, ← hb])
      have hd_unit : IsUnit d :=
        (normalize_associated d).isUnit_iff.mp (by change IsUnit h; rw [hh1]; exact isUnit_one)
      exact EuclideanDomain.gcd_isUnit_iff.mp hd_unit
    · intro hcop
      refine ⟨hM, fun h hh_mon hh_dvd β hβ ↦ ?_⟩
      obtain ⟨b, hb⟩ := (frobeniusQuotEquiv F E).surjective β
      obtain ⟨b, rfl⟩ := Ideal.Quotient.mk_surjective b
      rw [frobeniusQuotEquiv_mk] at hb
      have hβ_eq : Polynomial.aeval (frobeniusLinearMap F E) h β =
          Polynomial.aeval (frobeniusLinearMap F E) p (frobeniusQuotNormalVec F E) := hβ
      have hP_dvd : P ∣ h * b - p := by
        rw [← aeval_frobeniusLinearMap_normalVec_eq_zero_iff, map_sub, LinearMap.sub_apply,
          aeval_frobeniusLinearMap_mul, hb, hβ_eq, sub_self]
      have hh_dvd_p : h ∣ p :=
        (dvd_sub_right (dvd_mul_right h b)).mp (hh_dvd.trans (hM.trans hP_dvd))
      exact hh_mon.eq_one_of_isUnit (hcop.isUnit_of_dvd' hh_dvd_p hh_dvd)
  let π : (F[X] ⧸ Ideal.span {P}) →+* (F[X] ⧸ Ideal.span {M}) :=
    Ideal.Quotient.factor (Ideal.span_singleton_le_span_singleton.mpr hM)
  have hπ_surj : Function.Surjective π :=
    Ideal.Quotient.factor_surjective (Ideal.span_singleton_le_span_singleton.mpr hM)
  have heq_gfree : {α : E // IsGFree F M α} ≃ {x : F[X] ⧸ Ideal.span {P} // IsUnit (π x)} :=
    { toFun := fun ⟨α, hα⟩ ↦ ⟨(frobeniusQuotEquiv F E).symm α, by
        obtain ⟨x, rfl⟩ := (frobeniusQuotEquiv F E).surjective α
        obtain ⟨p, rfl⟩ := Ideal.Quotient.mk_surjective x
        rw [LinearEquiv.symm_apply_apply]
        exact (hquot_eq p).mp hα⟩
      invFun := fun ⟨x, hx⟩ ↦ ⟨frobeniusQuotEquiv F E x, by
        obtain ⟨p, rfl⟩ := Ideal.Quotient.mk_surjective x
        exact (hquot_eq p).mpr hx⟩
      left_inv := fun ⟨α, _⟩ ↦ Subtype.ext ((frobeniusQuotEquiv F E).apply_symm_apply α)
      right_inv := fun ⟨x, _⟩ ↦ Subtype.ext ((frobeniusQuotEquiv F E).symm_apply_apply x) }
  have _ : Finite (F[X] ⧸ Ideal.span {P}) :=
    Finite.of_equiv E (frobeniusQuotEquiv F E).toEquiv.symm
  have _ : Finite (F[X] ⧸ Ideal.span {M}) := Finite.of_surjective π hπ_surj
  let _ : Fintype (F[X] ⧸ Ideal.span {P}) := Fintype.ofFinite _
  let _ : Fintype (F[X] ⧸ Ideal.span {M}) := Fintype.ofFinite _
  have hfib_card : ∀ y : F[X] ⧸ Ideal.span {M},
      Finset.card (Finset.univ.filter fun x : F[X] ⧸ Ideal.span {P} ↦ π x = y) =
        Nat.card π.toAddMonoidHom.ker := by
    intro y; obtain ⟨x₀, rfl⟩ := hπ_surj y
    have hfib_eq : {x : F[X] ⧸ Ideal.span {P} // π x = π x₀} ≃ π.toAddMonoidHom.ker :=
      { toFun := fun ⟨x, hx⟩ ↦ ⟨x - x₀, by
          rw [AddMonoidHom.mem_ker, RingHom.toAddMonoidHom_eq_coe, AddMonoidHom.coe_ofClass,
            map_sub, hx, sub_self]⟩
        invFun := fun ⟨z, hz⟩ ↦ ⟨z + x₀, by
          rw [AddMonoidHom.mem_ker, RingHom.toAddMonoidHom_eq_coe, AddMonoidHom.coe_ofClass] at hz
          rw [map_add, hz, zero_add]⟩
        left_inv := fun ⟨x, _⟩ ↦ Subtype.ext (sub_add_cancel x x₀)
        right_inv := fun ⟨z, _⟩ ↦ Subtype.ext (add_sub_cancel_right z x₀) }
    rw [← Fintype.card_subtype, ← Nat.card_eq_fintype_card, Nat.card_congr hfib_eq]
  have hsum := Finset.card_eq_sum_card_fiberwise (f := fun x ↦ π x)
    (s := Finset.univ.filter fun x : F[X] ⧸ Ideal.span {P} ↦ IsUnit (π x))
    (t := Finset.univ.filter fun y : F[X] ⧸ Ideal.span {M} ↦ IsUnit y)
    (fun x hx ↦ Finset.mem_filter.mpr ⟨Finset.mem_univ _, (Finset.mem_filter.mp hx).2⟩)
  have hsum_congr : ∀ y ∈ Finset.univ.filter (fun y : F[X] ⧸ Ideal.span {M} ↦ IsUnit y),
      Finset.card ((Finset.univ.filter fun x ↦ IsUnit (π x)).filter (fun x ↦ π x = y)) =
        Nat.card π.toAddMonoidHom.ker := fun y hy ↦ by
    rw [← hfib_card y]
    refine congrArg Finset.card (Finset.ext fun x ↦ ?_)
    simp only [Finset.mem_filter, Finset.mem_univ, true_and]
    exact ⟨fun h ↦ h.2, fun h ↦ ⟨h ▸ (Finset.mem_filter.mp hy).2, h⟩⟩
  rw [Finset.sum_congr rfl hsum_congr, Finset.sum_const, smul_eq_mul] at hsum
  have hcard_u : Finset.card (Finset.univ.filter fun y : F[X] ⧸ Ideal.span {M} ↦ IsUnit y) =
      eulerTotient M := by
    rw [eulerTotient_of_ne_zero hM0, ← Fintype.card_subtype, ← Nat.card_eq_fintype_card]
    exact Nat.card_congr (Submonoid.unitsTypeEquivIsUnitSubmonoid
      (M := F[X] ⧸ Ideal.span {M})).toEquiv.symm
  have hker_mul := AddSubgroup.card_ker_mul_card_of_surjective (f := π.toAddMonoidHom) hπ_surj
  rw [natCard_quotient_span hM0, Nat.card_congr (frobeniusQuotEquiv F E).toEquiv] at hker_mul
  have hcard_gfree : Nat.card {α : E // IsGFree F M α} =
      eulerTotient M * Nat.card π.toAddMonoidHom.ker := by
    rw [Nat.card_congr heq_gfree, Nat.card_eq_fintype_card, Fintype.card_subtype, hsum, hcard_u]
  exact Nat.eq_div_of_mul_eq_left (pow_pos Nat.card_pos _).ne' <| by
    calc Nat.card {α : E // IsGFree F M α} * Nat.card F ^ M.natDegree
        = eulerTotient M * (Nat.card π.toAddMonoidHom.ker * Nat.card F ^ M.natDegree) := by
            rw [hcard_gfree]; ring
      _ = eulerTotient M * Nat.card E := by rw [hker_mul]

/-- **Sum of Totients over Trace-Zero Monic Divisors**: for `1 ≤ n` and
`Nat.Coprime n (ringChar F)`, summing `eulerTotient f` over monic divisors of `X ^ n - 1` not
divisible by `X - 1` equals `Nat.card F ^ (n - 1)`. -/
theorem sum_monicDivisors_not_X_sub_one_dvd_eulerTotient {F : Type*} [Field F] [Finite F]
    {n : ℕ} (hn : 1 ≤ n) (hcop : Nat.Coprime n (ringChar F))
    [DecidablePred (fun f : F[X] ↦ X - 1 ∣ f)] :
    ∑ f ∈ (X ^ n - 1 : F[X]).monicDivisors with ¬ (X - 1 ∣ f), eulerTotient f =
      Nat.card F ^ (n - 1) := by
  have hXn0 : (X ^ n - 1 : F[X]) ≠ 0 := X_pow_sub_C_ne_zero hn 1
  have htr0 : _root_.Polynomial.tracePoly F n ≠ 0 := _root_.Polynomial.tracePoly_ne_zero F hn
  have hn_cast : (n : F) ≠ 0 := by
    intro h0
    have hdvd : ringChar F ∣ n := (ringChar.spec F n).mp h0
    have hp : (ringChar F).Prime := CharP.char_is_prime F (ringChar F)
    have h1 : ringChar F ∣ 1 := Nat.dvd_gcd hdvd dvd_rfl |>.trans (by rw [hcop.gcd_eq_one])
    exact hp.ne_one (Nat.dvd_one.mp h1)
  have hnot_dvd : ¬ (X - 1 ∣ _root_.Polynomial.tracePoly F n) := by
    intro hdvd
    have hroot : (_root_.Polynomial.tracePoly F n).eval 1 = 0 := by
      simpa using dvd_iff_isRoot.mp
        (by simpa using hdvd : X - C (1 : F) ∣ _root_.Polynomial.tracePoly F n)
    have heval1 : (_root_.Polynomial.tracePoly F n).eval 1 = (n : F) := by
      rw [_root_.Polynomial.tracePoly_def, eval_finsetSum]; simp
    exact hn_cast (heval1 ▸ hroot)
  have hirr : Irreducible (X - 1 : F[X]) := by simpa using irreducible_X_sub_C (1 : F)
  have hfilt : ((X ^ n - 1 : F[X]).monicDivisors.filter fun f ↦ ¬ (X - 1 ∣ f)) =
      (_root_.Polynomial.tracePoly F n).monicDivisors := by
    ext f; rw [Finset.mem_filter, mem_monicDivisors hXn0, mem_monicDivisors htr0]
    constructor
    · rintro ⟨⟨hf_mon, hfdvd⟩, hf_ndvd⟩
      have hcop_f : IsCoprime (X - 1 : F[X]) f := (hirr.isCoprime_or_dvd f).resolve_right hf_ndvd
      rw [← _root_.Polynomial.X_sub_one_mul_tracePoly] at hfdvd
      exact ⟨hf_mon, hcop_f.symm.dvd_of_dvd_mul_left hfdvd⟩
    · rintro ⟨hf_mon, hfdvd⟩
      exact ⟨⟨hf_mon, hfdvd.trans (_root_.Polynomial.tracePoly_dvd_X_pow_sub_one F n)⟩,
        fun hX1 ↦ hnot_dvd (hX1.trans hfdvd)⟩
  rw [hfilt, sum_monicDivisors_eulerTotient htr0, _root_.Polynomial.natDegree_tracePoly]
end RangeAndGFree
end PaperLib.FiniteField

/-! ### 5. Irreducible and $k$-Normal Polynomial Counting -/

namespace PaperLib.Polynomial

section PolynomialCounting

/-- If `f : F[X]` is monic with `polyOrder f = n` and `1 ≤ n`, then `n ∣ eulerTotient f`. -/
theorem polyOrder_eq_dvd_eulerTotient {F : Type*} [Field F] {f : F[X]} {n : ℕ}
    (hf : f.Monic) (hord : polyOrder f = n) (hn : 1 ≤ n) : n ∣ eulerTotient f := by
  have hf_const : f.coeff 0 ≠ 0 := fun hc0 ↦ by have := polyOrder_of_coeff_zero_eq_zero hc0; omega
  rw [← hord]; exact polyOrder_dvd_eulerTotient hf.ne_zero hf_const

private lemma monicIrreducible_eq_minpoly_of_isRoot {F E : Type*} [Field F] [Finite F]
    [Field E] [Finite E] [Algebra F E] {n : ℕ} (hn : 1 ≤ n)
    (hfin : Module.finrank F E = n) {g : F[X]} (hg : g ∈ monicIrreduciblesFinset F n) :
    (g.rootSet E).toFinset.card = n ∧
      ∀ α : E, minpoly F α = g ↔ α ∈ (g.rootSet E).toFinset := by
  classical
  obtain ⟨hg_mon, hg_irr, hg_deg⟩ := mem_monicIrreduciblesFinset.mp hg
  have hdvd : g ∣ X ^ Nat.card F ^ n - X :=
    hg_irr.natDegree_dvd_iff_dvd_X_pow_card_pow_sub_X.mp (hg_deg ▸ dvd_rfl)
  have hsplits_big : ((X ^ Nat.card F ^ n - X : F[X]).map (algebraMap F E)).Splits := by
    let _ := Fintype.ofFinite E
    rw [← show Nat.card E = Nat.card F ^ n from by
      rw [Module.natCard_eq_pow_finrank (K := F) (V := E), hfin], Nat.card_eq_fintype_card]
    exact (_root_.FiniteField.isSplittingField_sub E F).splits
  have hne_big : ((X ^ Nat.card F ^ n - X : F[X]).map (algebraMap F E)) ≠ 0 :=
    _root_.Polynomial.map_ne_zero
      (X_pow_sub_X_ne_zero (Nat.one_lt_pow (by omega) Finite.one_lt_card))
  refine ⟨?_, fun α ↦ ?_⟩
  · rw [Set.toFinset_card,
      card_rootSet_eq_natDegree ((separable_X_pow_natCard_pow_sub_X F hn).of_dvd hdvd)
        (hsplits_big.of_dvd hne_big (_root_.Polynomial.map_dvd _ hdvd)), hg_deg]
  · rw [Set.mem_toFinset, mem_rootSet_of_ne hg_irr.ne_zero]
    exact ⟨fun hmin ↦ by rw [← hmin, minpoly.aeval],
      fun haeval ↦ (minpoly.eq_of_irreducible_of_monic hg_irr haeval hg_mon).symm⟩

/-- **Exact Count of Degree-`n` Monic Irreducibles with Prescribed Frobenius Order**: for `1 ≤ n`
and `f : F[X]`, `Nat.card {g : F[X] // g ∈ monicIrreduciblesFinset F n ∧ fqOrder F g = f}` equals
`eulerTotient f / n` when `f.Monic ∧ polyOrder f = n`, and `0` otherwise. -/
theorem natCard_monicIrreducibles_fqOrder_eq (F : Type*) [Field F] [Finite F] {n : ℕ}
    (hn : 1 ≤ n) (f : F[X]) [Decidable (f.Monic ∧ polyOrder f = n)] :
    Nat.card {g : F[X] // g ∈ monicIrreduciblesFinset F n ∧ fqOrder F g = f} =
      if f.Monic ∧ polyOrder f = n then eulerTotient f / n else 0 := by
  classical
  obtain ⟨E, _, _, _, hfin⟩ := _root_.FiniteField.exists_finiteField_extension F hn
  have _ : Finite E := Fintype.finite inferInstance
  split_ifs with hf
  · rcases hf with ⟨hf_mon, hf_ord⟩
    have hf_dvd : f ∣ X ^ Module.finrank F E - 1 := by
      rw [hfin, ← hf_ord]; exact dvd_X_pow_polyOrder_sub_one f
    have hcard_E := FiniteField.natCard_setOf_fqOrder_eq (E := E) hf_mon hf_dvd
    let _ := Fintype.ofFinite E
    let S : Finset E := Finset.univ.filter fun α : E ↦ FiniteField.fqOrder F α = f
    let T : Finset F[X] := (monicIrreduciblesFinset F n).filter fun g ↦ fqOrder F g = f
    have hScard : S.card = eulerTotient f := by
      rw [← hcard_E, Nat.card_eq_fintype_card, Fintype.card_subtype]
    have hTcard : Nat.card {g : F[X] // g ∈ monicIrreduciblesFinset F n ∧ fqOrder F g = f} =
        T.card := by
      have heq : {g : F[X] // g ∈ monicIrreduciblesFinset F n ∧ fqOrder F g = f} ≃
          {g : F[X] // g ∈ T} := Equiv.subtypeEquivRight fun g ↦ by simp [T]
      rw [Nat.card_congr heq, Nat.card_eq_fintype_card, Fintype.card_coe]
    have hmaps : ∀ α ∈ S, minpoly F α ∈ T := fun α hα ↦ by
      have hfq : FiniteField.fqOrder F α = f := (Finset.mem_filter.mp hα).2
      have hα_int : IsIntegral F α := Algebra.IsIntegral.isIntegral α
      have hmin_irr := minpoly.irreducible hα_int
      exact Finset.mem_filter.mpr ⟨mem_monicIrreduciblesFinset.mpr ⟨minpoly.monic hα_int, hmin_irr,
        by rw [FiniteField.natDegree_minpoly_eq_polyOrder_fqOrder F α, hfq, hf_ord]⟩,
        by rw [fqOrder_irreducible_eq hmin_irr (minpoly.aeval F α), hfq]⟩
    have hfib : ∀ g ∈ T, (S.filter fun α ↦ minpoly F α = g).card = n := fun g hg ↦ by
      have hg_irr_mem := (Finset.mem_filter.mp hg).1
      have hg_irr := (mem_monicIrreduciblesFinset.mp hg_irr_mem).2.1
      obtain ⟨hroot_card, hroot_iff⟩ := monicIrreducible_eq_minpoly_of_isRoot hn hfin hg_irr_mem
      have hfib_eq : S.filter (fun α ↦ minpoly F α = g) = (g.rootSet E).toFinset := by
        ext α; simp only [S, Finset.mem_filter, Finset.mem_univ, true_and]
        refine ⟨fun h ↦ (hroot_iff α).mp h.2, fun hmem ↦ ?_⟩
        have haeval : aeval α g = 0 :=
          (mem_rootSet_of_ne hg_irr.ne_zero).mp ((Set.mem_toFinset).mp hmem)
        exact ⟨by rw [← fqOrder_irreducible_eq hg_irr haeval, (Finset.mem_filter.mp hg).2],
          (hroot_iff α).mpr hmem⟩
      rw [hfib_eq, hroot_card]
    have hfiber_sum := Finset.card_eq_sum_card_fiberwise hmaps
    rw [Finset.sum_congr rfl hfib, Finset.sum_const, smul_eq_mul, hScard] at hfiber_sum
    rw [hTcard]; exact Nat.eq_div_of_mul_eq_left (by omega : n ≠ 0) hfiber_sum.symm
  · rw [Nat.card_eq_zero]
    refine Or.inl ⟨fun ⟨g, hg_mem, hg_ord⟩ ↦ hf ?_⟩
    obtain ⟨_, hg_irr, hg_deg⟩ := mem_monicIrreduciblesFinset.mp hg_mem
    obtain ⟨hroot_card, hroot_iff⟩ := monicIrreducible_eq_minpoly_of_isRoot hn hfin hg_mem
    obtain ⟨α, hα⟩ := Finset.card_pos.mp (hroot_card ▸ hn)
    have haeval : aeval α g = 0 := (mem_rootSet_of_ne hg_irr.ne_zero).mp ((Set.mem_toFinset).mp hα)
    exact ⟨hg_ord ▸ fqOrder_monic hg_irr.ne_zero, by
      rw [← hg_ord, fqOrder_irreducible_eq hg_irr haeval,
        ← FiniteField.natDegree_minpoly_eq_polyOrder_fqOrder F α, (hroot_iff α).mpr hα, hg_deg]⟩

/-- **Enumeration of Degree-`n` $k$-Normal Polynomials**: for `1 ≤ n` and `k ≤ n`, the number of
$k$-normal polynomials of degree `n` over `F` equals
`∑ h ∈ (X ^ n - 1 : F[X]).monicDivisors with h.natDegree = n - k ∧ polyOrder h = n, ...`. -/
theorem natCard_isKNormal_of_natDegree_eq (F : Type*) [Field F] [Finite F] {n k : ℕ}
    (hn : 1 ≤ n) (hk : k ≤ n) :
    Nat.card {g : F[X] // IsKNormal F k g ∧ g.natDegree = n} =
      ∑ h ∈ (X ^ n - 1 : F[X]).monicDivisors with h.natDegree = n - k ∧ polyOrder h = n,
        eulerTotient h / n := by
  classical
  have hXn0 : (X ^ n - 1 : F[X]) ≠ 0 := X_pow_sub_C_ne_zero hn 1
  set S : Finset F[X] := (monicIrreduciblesFinset F n).filter fun g ↦ IsKNormal F k g
  set T : Finset F[X] :=
    (X ^ n - 1 : F[X]).monicDivisors.filter fun h ↦ h.natDegree = n - k ∧ polyOrder h = n
  have hScard : Nat.card {g : F[X] // IsKNormal F k g ∧ g.natDegree = n} = S.card := by
    have heq : {g : F[X] // IsKNormal F k g ∧ g.natDegree = n} ≃ {g : F[X] // g ∈ S} :=
      Equiv.subtypeEquivRight fun g ↦ by
        simp only [S, Finset.mem_filter, mem_monicIrreduciblesFinset, isKNormal_iff]
        exact ⟨fun ⟨⟨hm, hi, hk', hd⟩, hdeg⟩ ↦ ⟨⟨hm, hi, hdeg⟩, hm, hi, hk', hd⟩,
          fun ⟨⟨_, _, hdeg⟩, hkn⟩ ↦ ⟨hkn, hdeg⟩⟩
    rw [Nat.card_congr heq, Nat.card_eq_fintype_card, Fintype.card_coe]
  have hmaps : ∀ g ∈ S, fqOrder F g ∈ T := fun g hg ↦ by
    obtain ⟨hg_irr_mem, hg_kn⟩ := Finset.mem_filter.mp hg
    obtain ⟨_, hg_irr, hg_deg⟩ := mem_monicIrreduciblesFinset.mp hg_irr_mem
    have hdeg_ord : (fqOrder F g).natDegree = n - k := by
      have h := (isKNormal_iff F).mp hg_kn; rw [← hg_deg, h.2.2.2]
    have hord_dvd : fqOrder F g ∣ X ^ n - 1 := by
      rw [← hg_deg]; exact fqOrder_dvd_X_pow_natDegree_sub_one_of_irreducible hg_irr
    obtain ⟨E, _, _, _, hfin⟩ := _root_.FiniteField.exists_finiteField_extension F hn
    have _ : Finite E := Fintype.finite inferInstance
    obtain ⟨hroot_card, hroot_iff⟩ := monicIrreducible_eq_minpoly_of_isRoot hn hfin hg_irr_mem
    obtain ⟨α, hα⟩ := Finset.card_pos.mp (hroot_card ▸ hn)
    have haeval : aeval α g = 0 := (mem_rootSet_of_ne hg_irr.ne_zero).mp ((Set.mem_toFinset).mp hα)
    have hpoly : polyOrder (fqOrder F g) = n := by
      rw [fqOrder_irreducible_eq hg_irr haeval,
        ← FiniteField.natDegree_minpoly_eq_polyOrder_fqOrder F α, (hroot_iff α).mpr hα, hg_deg]
    exact Finset.mem_filter.mpr
      ⟨(mem_monicDivisors hXn0).mpr ⟨fqOrder_monic hg_irr.ne_zero, hord_dvd⟩, hdeg_ord, hpoly⟩
  have hfib : ∀ h ∈ T, (S.filter fun g ↦ fqOrder F g = h).card = eulerTotient h / n :=
    fun h hh ↦ by
    obtain ⟨hh_mem, hh_deg, hh_poly⟩ := Finset.mem_filter.mp hh
    obtain ⟨hh_mon, _⟩ := (mem_monicDivisors hXn0).mp hh_mem
    have hfib_eq : (S.filter fun g ↦ fqOrder F g = h) =
        (monicIrreduciblesFinset F n).filter fun g ↦ fqOrder F g = h := by
      ext g; simp only [S, Finset.mem_filter, mem_monicIrreduciblesFinset, isKNormal_iff]
      refine ⟨fun ⟨⟨h1, _⟩, h2⟩ ↦ ⟨h1, h2⟩, fun ⟨⟨hm, hi, hdeg⟩, hfq⟩ ↦
        ⟨⟨⟨hm, hi, hdeg⟩, hm, hi, hdeg.symm ▸ hk, ?_⟩, hfq⟩⟩
      rw [hfq, hh_deg, hdeg]
    have hnat := natCard_monicIrreducibles_fqOrder_eq F hn h
    have hEqSub : {g : F[X] // g ∈ monicIrreduciblesFinset F n ∧ fqOrder F g = h} ≃
        {g : F[X] // g ∈ (monicIrreduciblesFinset F n).filter fun g ↦ fqOrder F g = h} :=
      Equiv.subtypeEquivRight fun g ↦ by simp
    rw [ite_eq_left ⟨hh_mon, hh_poly⟩, Nat.card_congr hEqSub, Nat.card_eq_fintype_card,
      Fintype.card_coe] at hnat
    rw [hfib_eq, hnat]
  rw [hScard, Finset.card_eq_sum_card_fiberwise hmaps]
  exact Finset.sum_congr rfl hfib

end PolynomialCounting

end PaperLib.Polynomial

/-! ### 6. Concrete Counting Witnesses -/

namespace PaperLib.FiniteField

open _root_.FiniteField
open PaperLib.Polynomial (eulerTotient eulerTotient_irreducible_pow)

section Witnesses

/-- Concrete counting witness: `GaloisField 2 2` has `2` multiplicatively `3`-free elements
(`3.totient * (4 - 1) / 3 = 2`). -/
theorem natCard_isMFree_three_galoisField_two_two :
    Nat.card {α : GaloisField 2 2 // IsMFree 3 α} = 2 := by
  have hdvd : 3 ∣ Nat.card (GaloisField 2 2) - 1 := by
    rw [GaloisField.card 2 2 two_ne_zero]; decide
  rw [natCard_isMFree hdvd, GaloisField.card 2 2 two_ne_zero]; decide

/-- Concrete counting witness: `GaloisField 2 2` has `2` additively `(X ^ 2 - 1)`-free elements
over `ZMod 2`. -/
theorem natCard_isGFree_X_sq_sub_one_galoisField_two_two :
    Nat.card {α : GaloisField 2 2 // IsGFree (ZMod 2) (X ^ 2 - 1) α} = 2 := by
  have hdvd : (X ^ 2 - 1 : (ZMod 2)[X]) ∣
      X ^ Module.finrank (ZMod 2) (GaloisField 2 2) - 1 := by
    rw [GaloisField.finrank 2 two_ne_zero]
  rw [natCard_isGFree hdvd, GaloisField.card 2 2 two_ne_zero, Nat.card_zmod]
  have hdeg : (X ^ 2 - 1 : (ZMod 2)[X]).natDegree = 2 := by
    simpa using _root_.Polynomial.natDegree_X_pow_sub_C (n := 2) (1 : ZMod 2)
  have heul : eulerTotient (X ^ 2 - 1 : (ZMod 2)[X]) = 2 := by
    have hsq : (X ^ 2 - 1 : (ZMod 2)[X]) = (X + 1) ^ 2 := by
      have h20 : (2 : ZMod 2) = 0 := by decide
      have h2 : (2 : (ZMod 2)[X]) * X * 1 = 0 := by
        rw [← map_ofNat C 2, h20, map_zero, zero_mul, zero_mul]
      have hneg1 : (-1 : ZMod 2) = 1 := by decide
      rw [add_sq, one_pow, h2, add_zero, sub_eq_add_neg, ← C_1, ← C_neg, hneg1]
    have hirr : Irreducible (X + 1 : (ZMod 2)[X]) :=
      irreducible_of_degree_eq_one (by simpa using degree_X_add_C (1 : ZMod 2))
    rw [hsq, eulerTotient_irreducible_pow hirr (by decide), Nat.card_zmod]
    have h1 : (X + 1 : (ZMod 2)[X]).natDegree = 1 := by simp
    rw [h1]; decide
  rw [hdeg, heul]; decide

end Witnesses

end PaperLib.FiniteField

namespace PaperLib.Polynomial

section Witnesses

private lemma eq_X_sq_add_X_add_one_of_monic_irreducible_zmod_two {g : (ZMod 2)[X]}
    (hg_mon : g.Monic) (hg_irr : Irreducible g) (hdeg : g.natDegree = 2) :
    g = X ^ 2 + X + 1 := by
  have hnot_root : ∀ x : ZMod 2, g.eval x ≠ 0 := fun x hx ↦ by
    rcases hg_irr.dvd_iff.mp (dvd_iff_isRoot.mpr hx) with hu | hassoc
    · exact not_isUnit_X_sub_C x hu
    · obtain ⟨u, hu⟩ := hassoc
      have hdeg_u := natDegree_eq_zero_of_isUnit u.isUnit
      have hnat := congrArg _root_.Polynomial.natDegree hu
      rw [natDegree_mul hg_irr.ne_zero u.ne_zero, hdeg_u, add_zero, hdeg, natDegree_X_sub_C]
        at hnat
      omega
  have h0 : g.coeff 0 = 1 := by
    by_contra hc
    have hc0 : g.coeff 0 = 0 := by
      generalize hx : g.coeff 0 = y at hc; fin_cases y <;> [rfl; exact absurd rfl hc]
    exact hnot_root 0 (by rwa [← coeff_zero_eq_eval_zero])
  have h1 : g.coeff 1 = 1 := by
    by_contra hc
    have hc1 : g.coeff 1 = 0 := by
      generalize hx : g.coeff 1 = y at hc; fin_cases y <;> [rfl; exact absurd rfl hc]
    have hev1 : g.eval 1 = 0 := by
      rw [eval_eq_sum_range, hdeg, Finset.sum_range_succ, Finset.sum_range_succ,
        Finset.sum_range_one]
      have hlc : g.coeff 2 = 1 := by simpa [hdeg] using hg_mon.coeff_natDegree
      simp only [pow_zero, mul_one, one_pow]; rw [h0, hc1, hlc]; decide
    exact hnot_root 1 hev1
  ext i
  rcases Nat.lt_trichotomy i 2 with hi | rfl | hi
  · interval_cases i
    · simp [h0]
    · rw [h1, coeff_add, coeff_add, coeff_X_pow, coeff_X, coeff_one]; decide
  · have hlc : g.coeff 2 = 1 := by simpa [hdeg] using hg_mon.coeff_natDegree
    rw [hlc, coeff_add, coeff_add, coeff_X_pow, coeff_X, coeff_one]; decide
  · have hp_deg : (X ^ 2 + X + 1 : (ZMod 2)[X]).natDegree = 2 := by
      rw [show (X ^ 2 + X + 1 : (ZMod 2)[X]) = X ^ 2 + (X + 1) by ring]; compute_degree!
    have hlt1 : g.natDegree < i := by rw [hdeg]; exact hi
    have hlt2 : (X ^ 2 + X + 1 : (ZMod 2)[X]).natDegree < i := by rw [hp_deg]; exact hi
    rw [coeff_eq_zero_of_natDegree_lt hlt1, coeff_eq_zero_of_natDegree_lt hlt2]

/-- Concrete counting witness: over `ZMod 2`, there is exactly `1` normal polynomial of degree `2`
(namely `X ^ 2 + X + 1`). -/
theorem natCard_isNormalPoly_deg_two_zmod_two :
    Nat.card {g : (ZMod 2)[X] // IsNormalPoly (ZMod 2) g ∧ g.natDegree = 2} = 1 := by
  have heq : {g : (ZMod 2)[X] // IsNormalPoly (ZMod 2) g ∧ g.natDegree = 2} ≃
      {g : (ZMod 2)[X] // g = X ^ 2 + X + 1} :=
    { toFun := fun ⟨g, hg, hdeg⟩ ↦ ⟨g, by
        rcases (isNormalPoly_iff (ZMod 2)).mp hg with ⟨hg_mon, hg_irr, _⟩
        exact eq_X_sq_add_X_add_one_of_monic_irreducible_zmod_two hg_mon hg_irr hdeg⟩
      invFun := fun ⟨g, hg⟩ ↦ ⟨g, hg ▸ isNormalPoly_X_sq_add_X_add_one_zmod_two, by
        rw [hg, show (X ^ 2 + X + 1 : (ZMod 2)[X]) = X ^ 2 + (X + 1) by ring]; compute_degree!⟩
      left_inv := fun ⟨_, _, _⟩ ↦ rfl
      right_inv := fun ⟨_, _⟩ ↦ rfl }
  rw [Nat.card_congr heq]; exact Nat.card_unique

/-- Concrete counting witness: over `ZMod 2`, there are `0` `1`-normal polynomials of degree `2`.
-/
theorem natCard_isKNormal_one_deg_two_zmod_two :
    Nat.card {g : (ZMod 2)[X] // IsKNormal (ZMod 2) 1 g ∧ g.natDegree = 2} = 0 := by
  rw [Nat.card_eq_zero]; refine Or.inl ⟨fun ⟨g, hg, hdeg⟩ ↦ ?_⟩
  rcases (isKNormal_iff (ZMod 2)).mp hg with ⟨hg_mon, hg_irr, _, hord_deg⟩
  have hg_eq := eq_X_sq_add_X_add_one_of_monic_irreducible_zmod_two hg_mon hg_irr hdeg
  have hnorm := (isNormalPoly_iff (ZMod 2)).mp (hg_eq ▸ isNormalPoly_X_sq_add_X_add_one_zmod_two)
  rw [hdeg, hnorm.2.2] at hord_deg; omega

end Witnesses

end PaperLib.Polynomial
