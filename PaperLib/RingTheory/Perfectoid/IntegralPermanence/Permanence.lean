module

public import Mathlib.NumberTheory.Padics.PadicIntegers
public import TauCeti.RingTheory.Perfectoid.Integral.AbsolutelyIntegrallyClosed
public import TauCeti.RingTheory.Perfectoid.Integral.Approximation
public import TauCeti.RingTheory.Perfectoid.Integral.Basic
public import TauCeti.RingTheory.Perfectoid.Integral.Completion
public import TauCeti.RingTheory.Perfectoid.Integral.FullyFaithful
public import TauCeti.RingTheory.Perfectoid.Integral.GenericFibre
public import TauCeti.RingTheory.Perfectoid.Integral.Glueing
public import TauCeti.RingTheory.Perfectoid.Integral.IteratedFrobenius
public import TauCeti.RingTheory.Perfectoid.Integral.Localization
public import TauCeti.RingTheory.Perfectoid.Integral.Map
public import TauCeti.RingTheory.Perfectoid.Integral.Pi
public import TauCeti.RingTheory.Perfectoid.Integral.PowerTorsion
public import TauCeti.RingTheory.Perfectoid.Integral.Pullback
public import TauCeti.RingTheory.Perfectoid.Integral.RadicalQuotient
public import TauCeti.RingTheory.Perfectoid.Integral.Reduced
public import TauCeti.RingTheory.Perfectoid.Integral.TensorProduct
public import TauCeti.RingTheory.Perfectoid.Integral.Tilt
public import TauCeti.RingTheory.Perfectoid.Integral.Torsion
public import TauCeti.RingTheory.Perfectoid.Integral.Untilt
public import TauCeti.RingTheory.Perfectoid.Integral.ValuationRing
public import TauCeti.RingTheory.Perfectoid.Padic
public import TauCeti.RingTheory.Perfectoid.Pair
public import TauCeti.RingTheory.Perfectoid.Plus
public import TauCeti.RingTheory.WittVector.Primitive.Basic

/-!
# Integral Perfectoid Kernel Uniqueness, Product Equivalence, and Witnesses

Fix a prime `p`. Building on `TauCeti.RingTheory.Perfectoid.Integral.*` (which already supplies
`IsIntegralPerfectoid.isDistinguished_of_ker_fontaineTheta_eq_span`,
`IsIntegralPerfectoid.mem_nonZeroDivisors_of_ker_fontaineTheta_eq_span`,
`IsIntegralPerfectoid.of_ringEquiv`, `IsIntegralPerfectoid.prod`, and
`isIntegralPerfectoid_powerBoundedSubring`), this module establishes the remaining
characterization, uniqueness, binary-product equivalence, and concrete witness results:

1. **Unfolding characterization & unit-uniqueness of generators of `ker θ_A`**:
   `isIntegralPerfectoid_iff` and `ker_fontaineTheta_eq_span_iff_existsUnique_unit_mul`.
2. **Isomorphism equivalence & binary product extraction**:
   `isIntegralPerfectoid_congr`, `of_prod_left`, `of_prod_right`, and
   `isIntegralPerfectoid_prod_iff`.
3. **Nontrivial witnesses**:
   `TauCeti.Perfectoid.exists_nontrivial_isIntegralPerfectoid_and_not` exhibits nontrivial positive
   and negative witnesses (`𝒪_{ℂ_p} × 𝔽_p`, `ℤ_p`, and `𝔽_p[X]`).

## Main declarations

* `TauCeti.Perfectoid.isIntegralPerfectoid_iff`,
  `TauCeti.Perfectoid.IsIntegralPerfectoid.ker_fontaineTheta_eq_span_iff_existsUnique_unit_mul`,
  `TauCeti.Perfectoid.IsIntegralPerfectoid.isIntegralPerfectoid_congr`,
  `TauCeti.Perfectoid.IsIntegralPerfectoid.of_prod_left`,
  `TauCeti.Perfectoid.IsIntegralPerfectoid.of_prod_right`,
  `TauCeti.Perfectoid.IsIntegralPerfectoid.isIntegralPerfectoid_prod_iff`
* `TauCeti.Perfectoid.exists_nontrivial_isIntegralPerfectoid_and_not`
-/

public section

open Ideal
open scoped nonZeroDivisors

namespace TauCeti.Perfectoid

/-- Unfolding characterization of `IsIntegralPerfectoid p A`. -/
@[grind =]
theorem isIntegralPerfectoid_iff (p : ℕ) [Fact p.Prime] (A : Type*) [CommRing A] :
    IsIntegralPerfectoid p A ↔
      (∃ π : A, π ^ p ∣ (p : A) ∧ IsAdicComplete (span {π}) A) ∧
      Function.Surjective (fun x : ModP A p ↦ x ^ p) ∧
      ∀ (hp : ¬IsUnit (p : A)) (hc : IsAdicComplete (span {(p : A)}) A),
        let : Fact (¬IsUnit (p : A)) := ⟨hp⟩
        let := hc
        (RingHom.ker (WittVector.fontaineTheta A p)).IsPrincipal :=
  ⟨fun h ↦ ⟨h.exists_adic_element, h.frobenius_surjective, h.theta_kernel_principal⟩,
    fun ⟨h₁, h₂, h₃⟩ ↦ ⟨h₁, h₂, h₃⟩⟩

namespace IsIntegralPerfectoid

section Kernel

variable {p : ℕ} [Fact p.Prime] {A : Type*} [CommRing A] [IsIntegralPerfectoid p A]
  [Fact ¬IsUnit (p : A)]

/-- Given a principal generator `ξ` of `RingHom.ker (WittVector.fontaineTheta A p)` in an integral
perfectoid ring `A` with `¬IsUnit (p : A)`, another element `ξ'` generates `ker θ_A` iff there
exists a unique unit `u` of `WittVector p (PreTilt A p)` such that `ξ' = u * ξ`. -/
theorem ker_fontaineTheta_eq_span_iff_existsUnique_unit_mul {ξ ξ' : WittVector p (PreTilt A p)}
    (hξ : RingHom.ker (WittVector.fontaineTheta A p) = span {ξ}) :
    RingHom.ker (WittVector.fontaineTheta A p) = span {ξ'} ↔
      ∃! u : (WittVector p (PreTilt A p))ˣ, ξ' = (u : WittVector p (PreTilt A p)) * ξ := by
  have hreg := mem_nonZeroDivisors_of_ker_fontaineTheta_eq_span hξ
  rw [hξ]
  refine ⟨fun hspan ↦ ?_, fun ⟨u, hmul, _⟩ ↦ hmul ▸
    (Ideal.span_singleton_mul_left_unit u.isUnit ξ).symm⟩
  obtain ⟨u, hu⟩ := mem_span_singleton.mp (hspan ▸ mem_span_singleton_self ξ')
  obtain ⟨v, hv⟩ := mem_span_singleton.mp (hspan.symm ▸ mem_span_singleton_self ξ)
  have huv : ξ * (u * v - 1) = 0 := by linear_combination -v * hu - hv
  have huv1 : u * v = 1 := sub_eq_zero.mp (mem_nonZeroDivisors_iff_left.mp hreg _ huv)
  let uUnit : (WittVector p (PreTilt A p))ˣ := ⟨u, v, huv1, mul_comm v u ▸ huv1⟩
  refine ⟨uUnit, ?_, fun w hw ↦ Units.ext ?_⟩
  · change ξ' = u * ξ; rw [mul_comm]; exact hu
  · exact sub_eq_zero.mp (mem_nonZeroDivisors_iff_left.mp hreg _ (by linear_combination -hw + hu))

end Kernel

section Permanence

universe u v

variable {p : ℕ} [Fact p.Prime] {A : Type u} {B : Type v} [CommRing A] [CommRing B]

/-- Two isomorphic commutative rings are simultaneously integral perfectoid at `p`. -/
theorem isIntegralPerfectoid_congr (e : A ≃+* B) :
    IsIntegralPerfectoid p A ↔ IsIntegralPerfectoid p B :=
  ⟨fun _ ↦ of_ringEquiv e, fun _ ↦ of_ringEquiv e.symm⟩

/-- A binary product `A × B` is integral perfectoid at `p` iff both `A` and `B` are. -/
@[grind =]
theorem isIntegralPerfectoid_prod_iff :
    IsIntegralPerfectoid p (A × B) ↔ IsIntegralPerfectoid p A ∧ IsIntegralPerfectoid p B := by
  let _ : ∀ i, CommRing (![ULift.{v} A, ULift.{u} B] i) :=
    Fin.cases (inferInstanceAs (CommRing (ULift A)))
      (Fin.cases (inferInstanceAs (CommRing (ULift B))) finZeroElim)
  let e : (∀ i, ![ULift.{v} A, ULift.{u} B] i) ≃+* A × B :=
    (RingEquiv.piFinTwo _).trans (ULift.ringEquiv.prodCongr ULift.ringEquiv)
  refine ⟨fun _ ↦ ?_, fun ⟨_, _⟩ ↦ inferInstance⟩
  have hpi : ∀ i, IsIntegralPerfectoid p (![ULift.{v} A, ULift.{u} B] i) :=
    (isIntegralPerfectoid_pi_iff (p := p)).mp (of_ringEquiv e.symm)
  exact ⟨@of_ringEquiv p _ _ _ _ _ (hpi 0) ULift.ringEquiv,
    @of_ringEquiv p _ _ _ _ _ (hpi 1) ULift.ringEquiv⟩

/-- If `A × B` is integral perfectoid at `p`, then its left factor `A` is integral perfectoid at
`p`. -/
theorem of_prod_left [IsIntegralPerfectoid p (A × B)] : IsIntegralPerfectoid p A :=
  (isIntegralPerfectoid_prod_iff.mp ‹_›).1

/-- If `A × B` is integral perfectoid at `p`, then its right factor `B` is integral perfectoid at
`p`. -/
theorem of_prod_right [IsIntegralPerfectoid p (A × B)] : IsIntegralPerfectoid p B :=
  (isIntegralPerfectoid_prod_iff.mp ‹_›).2

end Permanence

end IsIntegralPerfectoid

end TauCeti.Perfectoid

namespace TauCeti.Perfectoid

open TauCeti.Huber

/-- Nontrivial positive and negative witnesses for `IsIntegralPerfectoid p`:
1. `powerBoundedSubring ℂ_[p] × ZMod p` is nontrivial, neither a domain nor of characteristic `p`,
   and is integral perfectoid at `p`;
2. `ℤ_[p]` is nontrivial, `(p)`-adically complete with surjective Frobenius modulo `p`, yet is not
   integral perfectoid at `p`;
3. `Polynomial (ZMod p)` is nontrivial of characteristic `p` (`0 ^ p ∣ p` and `(0)`-adically
   complete), yet is not integral perfectoid at `p`. -/
theorem exists_nontrivial_isIntegralPerfectoid_and_not (p : ℕ) [Fact p.Prime] :
    (Nontrivial (powerBoundedSubring ℂ_[p] × ZMod p) ∧
      ¬IsDomain (powerBoundedSubring ℂ_[p] × ZMod p) ∧
      (p : powerBoundedSubring ℂ_[p] × ZMod p) ≠ 0 ∧
      IsIntegralPerfectoid p (powerBoundedSubring ℂ_[p] × ZMod p)) ∧
    (Nontrivial ℤ_[p] ∧
      IsAdicComplete (span {(p : ℤ_[p])}) ℤ_[p] ∧
      Function.Surjective (fun x : ModP ℤ_[p] p ↦ x ^ p) ∧
      ¬IsIntegralPerfectoid p ℤ_[p]) ∧
    (Nontrivial (Polynomial (ZMod p)) ∧
      (0 : Polynomial (ZMod p)) ^ p ∣ (p : Polynomial (ZMod p)) ∧
      IsAdicComplete (span {(0 : Polynomial (ZMod p))}) (Polynomial (ZMod p)) ∧
      ¬IsIntegralPerfectoid p (Polynomial (ZMod p))) := by
  have hp : p.Prime := Fact.out
  refine ⟨⟨inferInstance, ?_, ?_, inferInstance⟩, ⟨inferInstance, ?_, ?_, ?_⟩,
    ⟨inferInstance, ?_, inferInstance, ?_⟩⟩
  · intro hdom
    have hmul : ((1, 0) : powerBoundedSubring ℂ_[p] × ZMod p) * (0, 1) = 0 := by ext <;> simp
    exact (mul_eq_zero.mp hmul).elim (fun h1 ↦ one_ne_zero (congrArg Prod.fst h1))
      (fun h2 ↦ one_ne_zero (congrArg Prod.snd h2))
  · exact fun hp0 ↦ (Nat.cast_ne_zero.mpr hp.ne_zero)
      (congrArg Subtype.val (congrArg Prod.fst hp0) : (p : ℂ_[p]) = 0)
  · rw [← _root_.PadicInt.maximalIdeal_eq_span_p]; infer_instance
  · refine (TauCeti.surjective_pow_modP_iff (p := p) ℤ_[p]).mpr fun x ↦ ?_
    let r : ZMod p := _root_.PadicInt.toZMod x
    have hk : (p : ℤ_[p]) ∣ x - r.val := by
      rw [← mem_span_singleton, ← _root_.PadicInt.maximalIdeal_eq_span_p,
        ← _root_.PadicInt.ker_toZMod, RingHom.mem_ker, map_sub, map_natCast,
        ZMod.natCast_zmod_val, sub_self]
    have hfermat : (p : ℤ_[p]) ∣ (r.val : ℤ_[p]) - (r.val : ℤ_[p]) ^ p := by
      rw [← mem_span_singleton, ← _root_.PadicInt.maximalIdeal_eq_span_p,
        ← _root_.PadicInt.ker_toZMod, RingHom.mem_ker, map_sub, map_pow, map_natCast,
        ZMod.pow_card, sub_self]
    exact ⟨r.val, by convert dvd_add hk hfermat using 1; ring⟩
  · intro hperf
    obtain ⟨π, ⟨b, hb⟩, hπc⟩ := hperf.exists_adic_element
    have hnu : ¬IsUnit π :=
      IsAdicComplete.not_isUnit_of_mem (I := span {π}) (mem_span_singleton_self π)
    have hmem : π ∈ IsLocalRing.maximalIdeal ℤ_[p] :=
      (IsLocalRing.mem_maximalIdeal π).mpr (mem_nonunits_iff.mpr hnu)
    rw [_root_.PadicInt.maximalIdeal_eq_span_p, mem_span_singleton] at hmem
    obtain ⟨a, rfl⟩ := hmem
    have h1 : (p : ℤ_[p]) * 1 = (p : ℤ_[p]) * ((p : ℤ_[p]) ^ (p - 1) * a ^ p * b) := by
      calc
        (p : ℤ_[p]) * 1 = (p * a) ^ p * b := (mul_one _).trans hb
        _ = p * (p ^ (p - 1) * a ^ p * b) := by
          rw [mul_pow, ← mul_assoc, ← mul_assoc, ← pow_succ', Nat.sub_add_cancel hp.one_le]
    have h2 : (p : ℤ_[p]) ^ (p - 1) * (a ^ p * b) = 1 := by
      have hcancel := mul_left_cancel₀ (Nat.cast_ne_zero.mpr hp.ne_zero) h1
      linear_combination -hcancel
    have hp_u : IsUnit (p : ℤ_[p]) :=
      (isUnit_pow_iff (Nat.sub_pos_of_lt hp.one_lt).ne').mp (isUnit_iff_exists_inv.mpr ⟨_, h2⟩)
    exact mem_nonunits_iff.mp (_root_.PadicInt.p_nonunit (p := p)) hp_u
  · rw [CharP.cast_eq_zero (Polynomial (ZMod p)) p]; exact dvd_zero _
  · intro hperf
    obtain ⟨q, hq⟩ := (TauCeti.surjective_pow_modP_iff (p := p) (Polynomial (ZMod p))).mp
      hperf.frobenius_surjective (Polynomial.X : Polynomial (ZMod p))
    rw [CharP.cast_eq_zero (Polynomial (ZMod p)) p, zero_dvd_iff, sub_eq_zero] at hq
    have hd := congrArg Polynomial.derivative hq
    rw [Polynomial.derivative_X, Polynomial.derivative_pow,
      CharP.cast_eq_zero (ZMod p) p, map_zero, zero_mul, zero_mul] at hd
    exact one_ne_zero hd

end TauCeti.Perfectoid
