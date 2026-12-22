module

public import Mathlib.RingTheory.Henselian
public import Mathlib.RingTheory.IntegralClosure.IntegrallyClosed
public import Mathlib.RingTheory.Spectrum.Prime.Topology
public import TauCeti.RingTheory.Henselian.Basic
public import TauCeti.RingTheory.Henselian.Integral

import TauCeti.RingTheory.Henselian.Ideal
import TauCeti.RingTheory.Idempotents.Connected.Spectrum

/-!
# Non-Monic Hensel Lifting and Integral Local Permanence over Henselian Local Rings

This module develops univariate non-monic Hensel root lifting with subideal congruence
sharpening, idempotent locality characterizations for integral algebras, and integral closure
permanence over Henselian local rings, building on `TauCeti.RingTheory.Henselian.Basic` and
`TauCeti.RingTheory.Henselian.Integral`.

## Main declarations

* `Polynomial.isUnit_eval_derivative_of_isUnit_quotientMk`,
  `Polynomial.isUnit_quotientMk_eval_derivative`, `Polynomial.eq_of_isRoot_of_sub_mem`,
  `Polynomial.sub_mem_of_isRoot_of_sub_mem`, `Polynomial.existsUnique_isRoot_sub_mem_of_le`,
  `TauCeti.HenselianLocalRing.existsUnique_isRoot_residue_eq`.
* `TauCeti.HenselianLocalRing.isLocalRing_tfae_of_isIntegral`,
  `TauCeti.HenselianLocalRing.isLocalRing_iff_connectedSpace_of_isIntegral`,
  `TauCeti.HenselianLocalRing.isLocalRing_iff_forall_isIdempotentElem_of_isIntegral`,
  `TauCeti.HenselianLocalRing.isLocalRing_iff_forall_quotient_isIdempotentElem_of_isIntegral`,
  `TauCeti.HenselianLocalRing.isFractionRing_integralClosure_of_isAlgebraic`,
  `TauCeti.HenselianLocalRing.henselianLocalRing_integralClosure_of_isAlgebraic`.
-/

public section

open Polynomial IsLocalRing

/-! ### Unique Non-Monic Hensel Lifting and Subideal Congruence Sharpening -/

namespace Polynomial

section NonMonicHensel

variable {R : Type*} [CommRing R] {I J : Ideal R} [HenselianRing R I]

/-- Over a Henselian pair `(R, I)`, a unit derivative coset in `R ⧸ I` lifts to a unit in `R`. -/
theorem isUnit_eval_derivative_of_isUnit_quotientMk (f : R[X]) {a₀ : R}
    (hu : IsUnit (Ideal.Quotient.mk I (f.derivative.eval a₀))) :
    IsUnit (f.derivative.eval a₀) := by
  have := isLocalHom_of_le_jacobson (HenselianRing.jac (R := R) (I := I))
  exact isUnit_of_map_unit (Ideal.Quotient.mk I) _ hu

/-- Over a Henselian pair `(R, I)`, a unit derivative coset in `R ⧸ I` maps to a unit in `R ⧸ J` for
any ideal `J` of `R` (in particular for `J ≤ I`). -/
theorem isUnit_quotientMk_eval_derivative (J : Ideal R) (f : R[X]) {a₀ : R}
    (hu : IsUnit (Ideal.Quotient.mk I (f.derivative.eval a₀))) :
    IsUnit (Ideal.Quotient.mk J (f.derivative.eval a₀)) :=
  (f.isUnit_eval_derivative_of_isUnit_quotientMk hu).map (Ideal.Quotient.mk J)

/-- Uniqueness of simple roots in Hensel's lemma without monicity over a Henselian pair `(R, I)`. -/
theorem eq_of_isRoot_of_sub_mem {f : R[X]} {a₀ a b : R}
    (hu : IsUnit (Ideal.Quotient.mk I (f.derivative.eval a₀)))
    (ha : f.IsRoot a) (hb : f.IsRoot b) (ha₀ : a - a₀ ∈ I) (hb₀ : b - a₀ ∈ I) : a = b := by
  obtain ⟨c, hc⟩ := f.exists_mul_sq_add_linear_part_eq_eval_add a (b - a)
  rw [show a + (b - a) = b by ring, hb.eq_zero, ha.eq_zero, add_zero] at hc
  have hfac : (c * (b - a) + f.derivative.eval a) * (b - a) = 0 := by linear_combination hc
  have hunit : IsUnit (c * (b - a) + f.derivative.eval a) := by
    have := isLocalHom_of_le_jacobson (HenselianRing.jac (R := R) (I := I))
    apply isUnit_of_map_unit (Ideal.Quotient.mk I)
    have hdiff : b - a ∈ I := by
      simpa [sub_sub_sub_cancel_right] using I.sub_mem hb₀ ha₀
    rw [map_add, map_mul, Ideal.Quotient.eq_zero_iff_mem.mpr hdiff, mul_zero, zero_add,
      ← eval_map_apply, Ideal.Quotient.eq.mpr ha₀, eval_map_apply]
    exact hu
  exact (sub_eq_zero.mp (hunit.mul_right_eq_zero.mp hfac)).symm

/-- Subideal congruence sharpening for non-monic Hensel roots: if `f(a₀) ∈ J` and `f'(a₀)` is a unit
modulo `I`, then any root `a` of `f` congruent to `a₀` modulo `I` satisfies `a - a₀ ∈ J`. -/
theorem sub_mem_of_isRoot_of_sub_mem {f : R[X]} {a₀ a : R} (hfJ : f.eval a₀ ∈ J)
    (hu : IsUnit (Ideal.Quotient.mk I (f.derivative.eval a₀)))
    (ha : f.IsRoot a) (haI : a - a₀ ∈ I) : a - a₀ ∈ J := by
  obtain ⟨c, hc⟩ := f.exists_mul_sq_add_linear_part_eq_eval_add a₀ (a - a₀)
  rw [show a₀ + (a - a₀) = a by ring, ha.eq_zero] at hc
  have heq : (c * (a - a₀) + f.derivative.eval a₀) * (a - a₀) = -f.eval a₀ := by
    linear_combination hc
  have hunit : IsUnit (c * (a - a₀) + f.derivative.eval a₀) := by
    have := isLocalHom_of_le_jacobson (HenselianRing.jac (R := R) (I := I))
    apply isUnit_of_map_unit (Ideal.Quotient.mk I)
    simpa [Ideal.Quotient.eq_zero_iff_mem.mpr haI] using hu
  exact (J.unit_mul_mem_iff_mem hunit).mp (heq ▸ J.neg_mem hfJ)

/-- **Unique non-monic Hensel lifting with subideal congruence.** If `J ≤ I`, `f(a₀) ∈ J`, and
`f'(a₀)` is a unit in `R ⧸ I`, then `f` has a unique root congruent to `a₀` modulo `J`. -/
theorem existsUnique_isRoot_sub_mem_of_le (hJI : J ≤ I) (f : R[X]) {a₀ : R}
    (hfJ : f.eval a₀ ∈ J) (hu : IsUnit (Ideal.Quotient.mk I (f.derivative.eval a₀))) :
    ∃! a : R, f.IsRoot a ∧ a - a₀ ∈ J := by
  let _ : HenselianRing R J := Ideal.henselianRing_of_le hJI
  exact f.existsUnique_isRoot_sub_mem hfJ (f.isUnit_quotientMk_eval_derivative J hu)

end NonMonicHensel

end Polynomial

namespace TauCeti.HenselianLocalRing

/-- Over a Henselian local ring `R`, any polynomial `f : R[X]` with `f(a₀) ∈ maximalIdeal R` and
`IsUnit (f'(a₀))` admits a unique root `a : R` having the same residue as `a₀`. -/
theorem existsUnique_isRoot_residue_eq {R : Type*} [CommRing R] [HenselianLocalRing R]
    (f : R[X]) {a₀ : R} (hf : f.eval a₀ ∈ maximalIdeal R) (hu : IsUnit (f.derivative.eval a₀)) :
    ∃! a : R, f.IsRoot a ∧ residue R a = residue R a₀ := by
  obtain ⟨a, ⟨ha, ha_mem⟩, huniq⟩ := f.existsUnique_isRoot_sub_mem hf
    (hu.map (Ideal.Quotient.mk (maximalIdeal R)))
  exact ⟨a, ⟨ha, Ideal.Quotient.eq.mpr ha_mem⟩, fun b ⟨hb, hbres⟩ ↦
    huniq b ⟨hb, Ideal.Quotient.eq.mp hbres⟩⟩

/-! ### Idempotent Locality Characterizations over Henselian Local Rings -/

section IntegralLocality

/-- **Four-way locality characterization for nontrivial integral algebras over Henselian local
rings.** Over a Henselian local ring `R`, for any nontrivial integral commutative `R`-algebra `S`,
locality of `S`, connectedness of `PrimeSpectrum S`, triviality of idempotents in `S`, and
triviality of idempotents in `S ⧸ 𝔪_R S` are equivalent. -/
theorem isLocalRing_tfae_of_isIntegral (R S : Type*) [CommRing R] [HenselianLocalRing R]
    [CommRing S] [Nontrivial S] [Algebra R S] [Algebra.IsIntegral R S] :
    List.TFAE
      [IsLocalRing S,
       ConnectedSpace (PrimeSpectrum S),
       ∀ e : S, IsIdempotentElem e → e = 0 ∨ e = 1,
       ∀ e : S ⧸ (maximalIdeal R).map (algebraMap R S),
         IsIdempotentElem e → e = 0 ∨ e = 1] := by
  have hbij := TauCeti.HenselianRing.bijOn_quotient_mk_isIdempotentElem
    ((maximalIdeal R).map (algebraMap R S))
  tfae_have 1 → 2 := fun h ↦ by
    let _ := h; exact TauCeti.connectedSpace_primeSpectrum_of_isLocalRing
  tfae_have 2 ↔ 3 := TauCeti.connectedSpace_primeSpectrum_iff_idempotent_eq_zero_or_one
  tfae_have 3 → 4 := fun h ebar hebar ↦ by
    obtain ⟨e, he, rfl⟩ := hbij.surjOn hebar
    rcases h e he with rfl | rfl
    · exact .inl (map_zero _)
    · exact .inr (map_one _)
  tfae_have 4 → 3 := fun h e he ↦ by
    rcases h _ (he.map (Ideal.Quotient.mk _)) with h0 | h1
    · exact .inl (hbij.injOn he .zero (h0.trans (map_zero _).symm))
    · exact .inr (hbij.injOn he .one (h1.trans (map_one _).symm))
  tfae_have 3 → 1 := TauCeti.isLocalRing_of_isIntegral_of_forall_isIdempotentElem R S
  tfae_finish

/-- Over a Henselian local ring `R`, a nontrivial integral commutative `R`-algebra `S` is local iff
`PrimeSpectrum S` is connected. -/
theorem isLocalRing_iff_connectedSpace_of_isIntegral (R S : Type*) [CommRing R]
    [HenselianLocalRing R] [CommRing S] [Nontrivial S] [Algebra R S] [Algebra.IsIntegral R S] :
    IsLocalRing S ↔ ConnectedSpace (PrimeSpectrum S) :=
  (isLocalRing_tfae_of_isIntegral R S).out 1 2 (by simp) (by simp)

/-- Over a Henselian local ring `R`, a nontrivial integral commutative `R`-algebra `S` is local iff
`0` and `1` are its only idempotents. -/
theorem isLocalRing_iff_forall_isIdempotentElem_of_isIntegral (R S : Type*) [CommRing R]
    [HenselianLocalRing R] [CommRing S] [Nontrivial S] [Algebra R S] [Algebra.IsIntegral R S] :
    IsLocalRing S ↔ ∀ e : S, IsIdempotentElem e → e = 0 ∨ e = 1 :=
  (isLocalRing_tfae_of_isIntegral R S).out 1 3 (by simp) (by simp)

/-- Over a Henselian local ring `R`, a nontrivial integral commutative `R`-algebra `S` is local iff
`0` and `1` are the only idempotents of `S ⧸ 𝔪_R S`. -/
theorem isLocalRing_iff_forall_quotient_isIdempotentElem_of_isIntegral (R S : Type*) [CommRing R]
    [HenselianLocalRing R] [CommRing S] [Nontrivial S] [Algebra R S] [Algebra.IsIntegral R S] :
    IsLocalRing S ↔ ∀ e : S ⧸ (maximalIdeal R).map (algebraMap R S),
      IsIdempotentElem e → e = 0 ∨ e = 1 :=
  (isLocalRing_tfae_of_isIntegral R S).out 1 4 (by simp) (by simp)

end IntegralLocality

section IntegralClosure

private theorem faithfulSMul_of_isFractionRing (R K L : Type*) [CommRing R] [Field K] [Algebra R K]
    [IsFractionRing R K] [Field L] [Algebra K L] [Algebra R L] [IsScalarTower R K L] :
    FaithfulSMul R L :=
  (faithfulSMul_iff_algebraMap_injective R L).mpr <| by
    rw [IsScalarTower.algebraMap_eq R K L]
    exact (algebraMap K L).injective.comp (IsFractionRing.injective R K)

/-- If `R` is an integral domain with fraction field `K` and `L / K` is algebraic, then `L` is a
fraction field of `integralClosure R L` (`IsFractionRing R K` with `Field K` implies
`IsDomain R`). -/
theorem isFractionRing_integralClosure_of_isAlgebraic (R K L : Type*) [CommRing R]
    [Field K] [Algebra R K] [IsFractionRing R K] [Field L] [Algebra K L]
    [Algebra R L] [IsScalarTower R K L] [Algebra.IsAlgebraic K L] :
    IsFractionRing (integralClosure R L) L := by
  have := faithfulSMul_of_isFractionRing R K L
  have : IsDomain R := (IsFractionRing.injective R K).isDomain
  have : Algebra.IsAlgebraic R L :=
    ⟨fun x ↦ (IsFractionRing.isAlgebraic_iff R K L).mpr (Algebra.IsAlgebraic.isAlgebraic x)⟩
  exact integralClosure.isFractionRing_of_algebraic fun x hx ↦
    FaithfulSMul.algebraMap_injective R L (hx.trans (map_zero _).symm)

/-- If `R` is a Henselian local domain with fraction field `K` and `L / K` is algebraic, then
`integralClosure R L` is a Henselian local integrally closed domain with fraction field `L`. -/
theorem henselianLocalRing_integralClosure_of_isAlgebraic (R K L : Type*) [CommRing R]
    [HenselianLocalRing R] [Field K] [Algebra R K] [IsFractionRing R K] [Field L] [Algebra K L]
    [Algebra R L] [IsScalarTower R K L] [Algebra.IsAlgebraic K L] :
    HenselianLocalRing (integralClosure R L) ∧
      IsDomain (integralClosure R L) ∧
      IsFractionRing (integralClosure R L) L ∧
      IsIntegrallyClosed (integralClosure R L) := by
  have := faithfulSMul_of_isFractionRing R K L
  exact ⟨TauCeti.integralClosure.henselianLocalRing R L,
    (integralClosure R L).toSubring.instIsDomainSubtypeMem,
    isFractionRing_integralClosure_of_isAlgebraic R K L,
    IsIntegrallyClosed.of_isIntegrallyClosedIn (integralClosure R L) L⟩

end IntegralClosure

end TauCeti.HenselianLocalRing
