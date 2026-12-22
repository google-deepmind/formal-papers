module

public import Mathlib.NumberTheory.Padics.PadicIntegers
public import Mathlib.RingTheory.PowerSeries.Basic
public import TauCeti.RingTheory.WittVector.AdicLift
public import TauCeti.RingTheory.WittVector.Teichmuller.Coeff

import Mathlib.Data.ZMod.QuotientRing
import Mathlib.RingTheory.AdicCompletion.Topology
import Mathlib.RingTheory.WittVector.Compare
import TauCeti.RingTheory.AdicCompletion.Nilpotent
import TauCeti.RingTheory.AdicCompletion.Perfection
import TauCeti.RingTheory.AdicCompletion.Pi
import TauCeti.RingTheory.AdicCompletion.Principal
import TauCeti.RingTheory.Perfect.Basic
import TauCeti.RingTheory.PowerSeries.Adic.Complete

/-!
# Teichmüller Coordinate Bijection and Structure of Strict `p`-Rings

Over a perfect commutative ring `R` of prime characteristic `p`, every `p`-typical Witt vector
`x : WittVector p R` is uniquely determined by its Teichmüller coordinate sequence
`x.teichmullerCoeff : ℕ → R` (`TauCeti.RingTheory.WittVector.Teichmuller.Coeff`). This module
constructs the inverse assembly `WittVector.ofTeichmullerCoeff` and bijection
`WittVector.teichmullerCoeffEquiv`, records nilpotent adic completeness and Frobenius/Teichmüller
corollaries of `TauCeti.WittVector.adicLift` (`TauCeti.RingTheory.WittVector.AdicLift`), defines
`IsStrictPRing p A`, and establishes Serre's structure isomorphism `IsStrictPRing.wittRingEquiv`,
morphism bijection `IsStrictPRing.homEquiv`, unique Frobenius automorphism
`IsStrictPRing.frobeniusLiftEquiv`, and independence of the three axioms over nontrivial
commutative rings.

## Main declarations

* `WittVector.ofTeichmullerCoeff`, `WittVector.teichmullerCoeffEquiv`: inverse Teichmüller
  coordinate assembly and bijection `WittVector p R ≃ (ℕ → R)`.
* `IsAdicComplete.span_singleton_of_isNilpotent`, `WittVector.adicLift_comp_frobenius`,
  `WittVector.eq_adicLift_teichmuller`: nilpotent adic completeness and Frobenius equivariance /
  multiplicative Teichmüller uniqueness for `TauCeti.WittVector.adicLift`.
* `IsStrictPRing`, `WittVector.ringEquivOfStrictQuotient`, `IsStrictPRing.wittRingEquiv`,
  `IsStrictPRing.homEquiv`, `IsStrictPRing.frobeniusLift`, `IsStrictPRing.frobeniusLiftEquiv`,
  `IsStrictPRing.not_isStrictPRing_int`, `IsStrictPRing.not_isStrictPRing_zmod`,
  `IsStrictPRing.not_isStrictPRing_powerSeries_padicInt`: strict `p`-rings, Serre's structure
  theorem, morphism bijection, unique Frobenius automorphism, and axiom-separation witnesses.
-/

public section

namespace WittVector

/-! ### 1. Teichmüller Coordinate Bijection over Perfect Rings -/

section TeichmullerBijection

section Def
variable {p : ℕ} [Fact p.Prime] {R : Type*} [CommRing R]

/-- Assembles a `p`-typical Witt vector from `c : ℕ → R` with `n`-th Witt coordinate `c n ^ p ^ n`.
Over a perfect ring of characteristic `p`, this is inverse to `WittVector.teichmullerCoeff`. -/
@[expose] def ofTeichmullerCoeff (c : ℕ → R) : WittVector p R :=
  mk p fun n ↦ c n ^ p ^ n

/-- Definitional unfolding of `WittVector.ofTeichmullerCoeff`. -/
theorem ofTeichmullerCoeff_def (c : ℕ → R) :
    ofTeichmullerCoeff (p := p) c = mk p fun n ↦ c n ^ p ^ n := rfl

/-- The `n`-th Witt coordinate of `WittVector.ofTeichmullerCoeff c` is `c n ^ p ^ n`. -/
@[simp, grind =] theorem coeff_ofTeichmullerCoeff (c : ℕ → R) (n : ℕ) :
    (ofTeichmullerCoeff (p := p) c).coeff n = c n ^ p ^ n := by
  rw [ofTeichmullerCoeff_def, coeff_mk]

end Def

section Perfect
variable {p : ℕ} [Fact p.Prime] {R : Type*} [CommRing R] [CharP R p] [PerfectRing R p]

local notation "𝕎" => WittVector p

/-- Extracting the `n`-th Teichmüller coordinate of `WittVector.ofTeichmullerCoeff c` recovers
`c n`. -/
@[simp, grind =] theorem teichmullerCoeff_ofTeichmullerCoeff (c : ℕ → R) (n : ℕ) :
    (ofTeichmullerCoeff (p := p) c).teichmullerCoeff n = c n := by
  rw [teichmullerCoeff_eq_iff, coeff_ofTeichmullerCoeff]

/-- Reassembling a Witt vector `x` from its Teichmüller coordinate sequence recovers `x`. -/
@[simp, grind =] theorem ofTeichmullerCoeff_teichmullerCoeff (x : 𝕎 R) :
    ofTeichmullerCoeff x.teichmullerCoeff = x := by
  ext n; rw [coeff_ofTeichmullerCoeff, teichmullerCoeff_pow]

/-- Canonical Teichmüller coordinate bijection `WittVector p R ≃ (ℕ → R)` over a perfect
commutative ring `R` of prime characteristic `p`. -/
@[expose] noncomputable def teichmullerCoeffEquiv : 𝕎 R ≃ (ℕ → R) where
  toFun := teichmullerCoeff
  invFun := ofTeichmullerCoeff
  left_inv := ofTeichmullerCoeff_teichmullerCoeff
  right_inv c := funext (teichmullerCoeff_ofTeichmullerCoeff c)

/-- Definitional unfolding of `WittVector.teichmullerCoeffEquiv`. -/
theorem teichmullerCoeffEquiv_def :
    teichmullerCoeffEquiv (p := p) (R := R) =
      ⟨teichmullerCoeff, ofTeichmullerCoeff, ofTeichmullerCoeff_teichmullerCoeff,
        fun c ↦ funext (teichmullerCoeff_ofTeichmullerCoeff c)⟩ := rfl

/-- Applying `WittVector.teichmullerCoeffEquiv` returns `WittVector.teichmullerCoeff`. -/
@[simp, grind =] theorem teichmullerCoeffEquiv_apply (x : 𝕎 R) :
    teichmullerCoeffEquiv x = x.teichmullerCoeff := rfl

/-- Applying `(WittVector.teichmullerCoeffEquiv).symm` returns `WittVector.ofTeichmullerCoeff`. -/
@[simp, grind =] theorem teichmullerCoeffEquiv_symm_apply (c : ℕ → R) :
    teichmullerCoeffEquiv.symm c = ofTeichmullerCoeff (p := p) c := rfl

/-- Over a perfect commutative ring `R` of characteristic `p`, the `n`-th Teichmüller coordinate of
`frobenius x` equals `(x.teichmullerCoeff n) ^ p`. -/
@[simp, grind =] theorem teichmullerCoeff_frobenius (x : 𝕎 R) (n : ℕ) :
    (frobenius x).teichmullerCoeff n = x.teichmullerCoeff n ^ p := by
  rw [teichmullerCoeff_eq_iff, coeff_frobenius_charP, ← pow_mul, mul_comm, pow_mul,
    teichmullerCoeff_pow]

/-- Over a perfect commutative ring `R` of characteristic `p`, the `0`-th Teichmüller coordinate of
`verschiebung x` vanishes. -/
@[grind =] theorem teichmullerCoeff_verschiebung_zero (x : 𝕎 R) :
    (verschiebung x).teichmullerCoeff 0 = 0 := by
  rw [teichmullerCoeff_zero, verschiebung_coeff_zero]

/-- Over a perfect commutative ring `R` of characteristic `p`, the `(n + 1)`-st Teichmüller
coordinate of `verschiebung x` is `(_root_.frobeniusEquiv R p).symm (x.teichmullerCoeff n)`. -/
@[simp, grind =] theorem teichmullerCoeff_verschiebung_succ (x : 𝕎 R) (n : ℕ) :
    (verschiebung x).teichmullerCoeff (n + 1) =
      (_root_.frobeniusEquiv R p).symm (x.teichmullerCoeff n) := by
  rw [teichmullerCoeff_eq_iff, verschiebung_coeff_succ, pow_succ', pow_mul,
    frobeniusEquiv_symm_pow_p, teichmullerCoeff_pow]

end Perfect

end TeichmullerBijection

end WittVector

/-! ### 2. Adic Completeness for Nilpotents and Corollaries of `TauCeti.WittVector.adicLift` -/

/-- Every commutative ring `A` in which `a : A` is nilpotent is adically complete with respect to
the principal ideal `Ideal.span {a}`. -/
theorem IsAdicComplete.span_singleton_of_isNilpotent {A : Type*} [CommRing A] {a : A}
    (ha : IsNilpotent a) : IsAdicComplete (Ideal.span {a}) A := by
  obtain ⟨k, hk⟩ := ha
  exact TauCeti.isAdicComplete_of_pow_smul_eq_bot (k := k) (by simp [Ideal.span_singleton_pow, hk])

namespace WittVector

/-- Frobenius equivariance of `TauCeti.WittVector.adicLift`: precomposing with
`WittVector.frobenius` equals lifting `f.comp (_root_.frobenius R p)`. -/
theorem adicLift_comp_frobenius {p : ℕ} [Fact p.Prime] {A : Type*} [CommRing A] (I : Ideal A)
    {R : Type*} [CommRing R] [CharP R p] [PerfectRing R p] [IsAdicComplete I A]
    (f : R →+* A ⧸ I) :
    (TauCeti.WittVector.adicLift I f).comp frobenius =
      TauCeti.WittVector.adicLift I (f.comp (_root_.frobenius R p)) := by
  rw [frobenius_eq_map_frobenius, TauCeti.WittVector.adicLift_comp_map]

/-- Uniqueness of the multiplicative Teichmüller section: any monoid homomorphism `τ : R →* A`
from a perfect commutative ring `R` of characteristic `p` into an `I`-adically complete ring `A`
lifting `f : R →+* A ⧸ I` modulo `I` coincides with `(adicLift I f) ∘ teichmuller p`. -/
theorem eq_adicLift_teichmuller {p : ℕ} [Fact p.Prime] {A : Type*} [CommRing A] (I : Ideal A)
    {R : Type*} [CommRing R] [CharP R p] [PerfectRing R p] [IsAdicComplete I A]
    {f : R →+* A ⧸ I} (τ : R →* A) (hτ : ∀ r : R, Ideal.Quotient.mk I (τ r) = f r) :
    τ = (TauCeti.WittVector.adicLift I f).toMonoidHom.comp (teichmuller p) := by
  have hpI : (p : A) ∈ I := by
    rw [← Ideal.Quotient.eq_zero_iff_mem, map_natCast, ← map_natCast f, CharP.cast_eq_zero,
      map_zero]
  refine (IsAdicComplete.bijective_mk_comp_monoidHom (I := I) (J := I) hpI le_rfl
    (fun _ hx ↦ Ideal.pow_mem_of_mem _ hx _ (Fact.out : p.Prime).pos)).1 ?_
  ext r
  simpa [TauCeti.WittVector.mk_adicLift, teichmuller_coeff_zero] using hτ r

/-! ### 3. Serre's Structure Theorem for Strict Quotients -/

/-- Serre's structure theorem for a `p`-adically complete, `p`-torsion-free commutative ring `A`
equipped with a surjective ring homomorphism `q : A →+* R` onto a perfect commutative ring `R` of
characteristic `p` with `RingHom.ker q = Ideal.span {(p : A)}`: the universal Witt lift gives a
canonical ring isomorphism `WittVector p R ≃+* A` lifting `q`. -/
noncomputable def ringEquivOfStrictQuotient {p : ℕ} [hp : Fact p.Prime] {A R : Type*}
    [CommRing A] [CommRing R] [IsAdicComplete (Ideal.span {(p : A)}) A]
    (hreg : IsSMulRegular A (p : A)) [CharP R p] [PerfectRing R p]
    (q : A →+* R) (hq_surj : Function.Surjective q)
    (hq_ker : RingHom.ker q = Ideal.span {(p : A)}) : WittVector p R ≃+* A := by
  let qEquiv : A ⧸ Ideal.span {(p : A)} ≃+* R :=
    (Ideal.quotEquivOfEq hq_ker.symm).trans (RingHom.quotientKerEquivOfSurjective hq_surj)
  let Φ : WittVector p R →+* A :=
    TauCeti.WittVector.adicLift (Ideal.span {(p : A)}) qEquiv.symm.toRingHom
  have hΦ : ∀ x : WittVector p R, q (Φ x) = x.coeff 0 := fun x ↦ by
    change qEquiv (Ideal.Quotient.mk (Ideal.span {(p : A)}) (Φ x)) = x.coeff 0
    rw [TauCeti.WittVector.mk_adicLift, RingEquiv.toRingHom_eq_coe, RingHom.coe_coe,
      qEquiv.apply_symm_apply]
  refine RingEquiv.ofBijective Φ ⟨?_, ?_⟩
  · rw [injective_iff_map_eq_zero]
    intro x hx0
    by_contra hx
    have hex : ∃ n, x.coeff n ≠ 0 := by
      by_contra! hall; exact hx (ext fun n ↦ by rw [hall n, zero_coeff])
    classical
    let m := Nat.find hex
    have hm_ne : x.coeff m ≠ 0 := Nat.find_spec hex
    have hmem : x ∈ Ideal.span {((p : WittVector p R) ^ m)} :=
      (mem_span_p_pow_iff_le_coeff_eq_zero x m).mpr fun i hi ↦ not_not.mp (Nat.find_min hex hi)
    obtain ⟨y, hy⟩ := Ideal.mem_span_singleton.mp hmem
    have hy0 : y.coeff 0 ^ p ^ m = x.coeff m := by
      have hc : x.coeff m = (y * (p : WittVector p R) ^ m).coeff (0 + m) := by
        rw [zero_add, mul_comm, ← hy]
      rwa [mul_pow_charP_coeff_succ, eq_comm] at hc
    have hΦy : Φ y = 0 := (hreg.pow m) <| by
      change (p : A) ^ m * Φ y = (p : A) ^ m * 0
      rw [mul_zero, ← map_natCast Φ, ← map_pow, ← map_mul, ← hy, hx0]
    rw [← hΦ y, hΦy, map_zero, zero_pow (pow_ne_zero m hp.out.ne_zero)] at hy0
    exact hm_ne hy0.symm
  · intro a
    have hstep : ∀ b : A, ∃ b' : A, b - Φ (teichmuller p (q b)) = (p : A) * b' := fun b ↦ by
      have hker : b - Φ (teichmuller p (q b)) ∈ RingHom.ker q := by
        rw [RingHom.mem_ker, map_sub, hΦ, teichmuller_coeff_zero, sub_self]
      rwa [hq_ker, Ideal.mem_span_singleton] at hker
    choose next hnext using hstep
    let seq : ℕ → A := fun n ↦ next^[n] a
    let c : ℕ → R := fun n ↦ q (seq n)
    have hsum : ∀ m : ℕ, a - ∑ i ∈ Finset.range m, Φ (teichmuller p (c i)) * (p : A) ^ i =
        (p : A) ^ m * seq m := fun m ↦ by
      induction m with
      | zero => simp [seq]
      | succ m ih =>
        have hsn : seq (m + 1) = next (seq m) := Function.iterate_succ_apply' next m a
        rw [Finset.sum_range_succ, ← sub_sub, ih, hsn]
        linear_combination (p : A) ^ m * hnext (seq m)
    let x : WittVector p R := ofTeichmullerCoeff c
    refine ⟨x, sub_eq_zero.mp <| IsHausdorff.eq_zero_of_forall_pow_dvd (p : A) fun m ↦ ?_⟩
    obtain ⟨w, hw⟩ := pow_dvd_sub_sum_teichmullerCoeff x m
    have hΦw : (p : A) ^ (m + 1) ∣
        Φ x - ∑ i ∈ Finset.range (m + 1), Φ (teichmuller p (c i)) * (p : A) ^ i := by
      refine ⟨Φ w, ?_⟩
      have hmap := congrArg Φ hw
      rw [map_sub, map_sum, map_mul, map_pow, map_natCast] at hmap
      rw [Nat.range_succ_eq_Iic]
      simpa only [map_mul, map_pow, map_natCast, teichmullerCoeff_ofTeichmullerCoeff, x] using hmap
    exact (pow_dvd_pow (p : A) m.le_succ).trans <| by
      simpa only [sub_sub_sub_cancel_right] using dvd_sub hΦw ⟨seq (m + 1), hsum (m + 1)⟩

/-- Evaluating `q` on `WittVector.ringEquivOfStrictQuotient` recovers the zeroth Witt coordinate. -/
@[simp, grind =] theorem q_ringEquivOfStrictQuotient {p : ℕ} [Fact p.Prime] {A R : Type*}
    [CommRing A] [CommRing R] [IsAdicComplete (Ideal.span {(p : A)}) A]
    (hreg : IsSMulRegular A (p : A)) [CharP R p] [PerfectRing R p]
    (q : A →+* R) (hq_surj : Function.Surjective q)
    (hq_ker : RingHom.ker q = Ideal.span {(p : A)}) (x : WittVector p R) :
    q (ringEquivOfStrictQuotient hreg q hq_surj hq_ker x) = x.coeff 0 := by
  let qEquiv : A ⧸ Ideal.span {(p : A)} ≃+* R :=
    (Ideal.quotEquivOfEq hq_ker.symm).trans (RingHom.quotientKerEquivOfSurjective hq_surj)
  change qEquiv (Ideal.Quotient.mk (Ideal.span {(p : A)})
    (TauCeti.WittVector.adicLift (Ideal.span {(p : A)}) qEquiv.symm.toRingHom x)) = x.coeff 0
  rw [TauCeti.WittVector.mk_adicLift, RingEquiv.toRingHom_eq_coe, RingHom.coe_coe,
    qEquiv.apply_symm_apply]

end WittVector

/-! ### 4. Strict `p`-Rings, Morphism Equivalence, and Unique Frobenius Automorphism -/

/-- A commutative ring `A` is a *strict `p`-ring* at a prime `p` (Serre, *Local Fields*, II.§5) if
`A` is `p`-adically complete (`IsAdicComplete (Ideal.span {(p : A)}) A`), multiplication by `p` is
injective on `A` (`IsSMulRegular A (p : A)`), and the residue quotient `A ⧸ Ideal.span {(p : A)}`
has bijective `p`-th power map (`PerfectRing (A ⧸ Ideal.span {(p : A)}) p`). -/
class IsStrictPRing (p : ℕ) [Fact p.Prime] (A : Type*) [CommRing A] : Prop where
  /-- `A` is Hausdorff and precomplete for the principal ideal generated by `p`. -/
  isAdicComplete : IsAdicComplete (Ideal.span {(p : A)}) A
  /-- Multiplication by `p` is injective on `A`. -/
  isSMulRegular_p : IsSMulRegular A (p : A)
  /-- The `p`-th power map on `A ⧸ Ideal.span {(p : A)}` is bijective. -/
  perfectRing_quotient : PerfectRing (A ⧸ Ideal.span {(p : A)}) p

attribute [instance] IsStrictPRing.isAdicComplete IsStrictPRing.perfectRing_quotient

/-- Unfolded characterization of `IsStrictPRing p A`. -/
theorem isStrictPRing_def (p : ℕ) [Fact p.Prime] (A : Type*) [CommRing A] :
    IsStrictPRing p A ↔ IsAdicComplete (Ideal.span {(p : A)}) A ∧ IsSMulRegular A (p : A) ∧
      PerfectRing (A ⧸ Ideal.span {(p : A)}) p :=
  ⟨fun h ↦ ⟨h.isAdicComplete, h.isSMulRegular_p, h.perfectRing_quotient⟩, fun ⟨h₁, h₂, h₃⟩ ↦ ⟨h₁,
      h₂, h₃⟩⟩

/-- Characterization of `IsStrictPRing p A` by `p`-adic completeness, `p`-regularity, and
perfection of the mod-`p` quotient. -/
@[simp, grind =] theorem isStrictPRing_iff {p : ℕ} [Fact p.Prime] {A : Type*} [CommRing A] :
    IsStrictPRing p A ↔ IsAdicComplete (Ideal.span {(p : A)}) A ∧ IsSMulRegular A (p : A) ∧
      PerfectRing (A ⧸ Ideal.span {(p : A)}) p :=
  isStrictPRing_def p A

private lemma isStrictPRing_of_ringEquiv {p : ℕ} [Fact p.Prime] {A B : Type*}
    [CommRing A] [CommRing B] (e : A ≃+* B) (hA : IsStrictPRing p A) : IsStrictPRing p B := by
  have hmap : Ideal.map (e : A →+* B) (Ideal.span {(p : A)}) = Ideal.span {(p : B)} := by
    rw [Ideal.map_span, Set.image_singleton, map_natCast]
  have hcomp : IsAdicComplete (Ideal.span {(p : B)}) B := by
    rw [← hmap]
    exact (IsAdicComplete.congr_ringEquiv (I := Ideal.span {(p : A)}) (e := e)).mpr
      hA.isAdicComplete
  have hreg : IsSMulRegular B (p : B) := fun x y hxy ↦ e.symm.injective <| hA.isSMulRegular_p <| by
    have hxy' : (p : B) * x = (p : B) * y := hxy
    simpa only [smul_eq_mul, map_mul, map_natCast] using congrArg e.symm hxy'
  have := hA.perfectRing_quotient
  exact ⟨hcomp, hreg,
    MulEquiv.perfectRing
      (Ideal.quotientEquiv (Ideal.span {(p : A)}) (Ideal.span {(p : B)}) e hmap.symm).toMulEquiv p⟩

/-- Ring isomorphisms preserve and reflect `IsStrictPRing`. -/
theorem RingEquiv.isStrictPRing_iff {p : ℕ} [Fact p.Prime] {A B : Type*}
    [CommRing A] [CommRing B] (e : A ≃+* B) : IsStrictPRing p A ↔ IsStrictPRing p B :=
  ⟨isStrictPRing_of_ringEquiv e, isStrictPRing_of_ringEquiv e.symm⟩

/-- For every perfect commutative ring `R` of prime characteristic `p`, `WittVector p R` is a
strict `p`-ring. -/
instance WittVector.instIsStrictPRing {p : ℕ} [Fact p.Prime] (R : Type*) [CommRing R]
    [CharP R p] [PerfectRing R p] : IsStrictPRing p (WittVector p R) where
  isAdicComplete := inferInstance
  isSMulRegular_p x y hxy := by
    refine sub_eq_zero.mp (WittVector.eq_zero_of_p_mul_eq_zero (x - y) ?_)
    have h : (p : WittVector p R) * x = (p : WittVector p R) * y := hxy
    linear_combination h
  perfectRing_quotient :=
    MulEquiv.perfectRing (WittVector.quotientPEquiv (p := p) (k := R)).symm.toMulEquiv p

/-- The ring of `p`-adic integers `ℤ_[p]` is a strict `p`-ring. -/
instance PadicInt.instIsStrictPRing (p : ℕ) [Fact p.Prime] : IsStrictPRing p ℤ_[p] :=
  (RingEquiv.isStrictPRing_iff (WittVector.equiv p)).mp inferInstance

namespace IsStrictPRing

/-- Every subsingleton commutative ring is vacuously a strict `p`-ring. -/
instance (priority := low) instOfSubsingleton (p : ℕ) [Fact p.Prime] (A : Type*) [CommRing A]
    [Subsingleton A] : IsStrictPRing p A where
  isAdicComplete := inferInstance
  isSMulRegular_p _ _ _ := Subsingleton.elim _ _
  perfectRing_quotient := ⟨fun _ _ _ ↦ Subsingleton.elim _ _, fun _ ↦ ⟨0, Subsingleton.elim _ _⟩⟩

private lemma nontrivial_quotient_of_isAdicComplete (p : ℕ) {B : Type*} [CommRing B]
    [Nontrivial B] [IsAdicComplete (Ideal.span {(p : B)}) B] :
    Nontrivial (B ⧸ Ideal.span {(p : B)}) :=
  Ideal.Quotient.nontrivial_iff.mpr fun htop ↦
    IsAdicComplete.not_isUnit_of_mem (Ideal.mem_span_singleton_self (p : B))
      (Ideal.span_singleton_eq_top.mp htop)

/-- For any nontrivial strict `p`-ring `A`, the residue quotient `A ⧸ Ideal.span {(p : A)}` is
nontrivial. -/
instance instNontrivialQuotient {p : ℕ} [Fact p.Prime] {A : Type*} [CommRing A] [Nontrivial A]
    [IsStrictPRing p A] : Nontrivial (A ⧸ Ideal.span {(p : A)}) :=
  nontrivial_quotient_of_isAdicComplete p

/-- For any nontrivial strict `p`-ring `A`, the residue quotient `A ⧸ Ideal.span {(p : A)}`
automatically has prime characteristic `p`. -/
instance instCharPQuotient {p : ℕ} [Fact p.Prime] {A : Type*} [CommRing A] [Nontrivial A]
    [IsStrictPRing p A] : CharP (A ⧸ Ideal.span {(p : A)}) p :=
  CharP.quotient A p (IsAdicComplete.not_isUnit_of_mem (Ideal.mem_span_singleton_self (p : A)))

/-- Serre's canonical structure isomorphism `WittVector p (A ⧸ Ideal.span {(p : A)}) ≃+* A` for any
strict `p`-ring `A` (valid unconditionally whether `A` is nontrivial or the zero ring). -/
noncomputable def wittRingEquiv (p : ℕ) [Fact p.Prime] (A : Type*) [CommRing A]
    [IsStrictPRing p A] : WittVector p (A ⧸ Ideal.span {(p : A)}) ≃+* A := by
  classical
  exact if hA : Subsingleton A then
    have hW : Subsingleton (WittVector p (A ⧸ Ideal.span {(p : A)})) :=
      ⟨fun x y ↦ WittVector.ext fun n ↦ Subsingleton.elim _ _⟩
    { toFun := fun _ ↦ 0, invFun := fun _ ↦ 0, left_inv := fun _ ↦ hW.elim _ _,
      right_inv := fun _ ↦ hA.elim _ _, map_mul' := fun _ _ ↦ hA.elim _ _,
      map_add' := fun _ _ ↦ hA.elim _ _ }
  else
    let _ : Nontrivial A := not_subsingleton_iff_nontrivial.mp hA
    WittVector.ringEquivOfStrictQuotient (IsStrictPRing.isSMulRegular_p (p := p) (A := A))
      (Ideal.Quotient.mk (Ideal.span {(p : A)})) Ideal.Quotient.mk_surjective
      (Ideal.mk_ker (I := Ideal.span {(p : A)}))

/-- Reducing `IsStrictPRing.wittRingEquiv p A x` modulo `p` recovers `x.coeff 0`. -/
@[simp, grind =] theorem mk_wittRingEquiv (p : ℕ) [Fact p.Prime] (A : Type*) [CommRing A]
    [IsStrictPRing p A] (x : WittVector p (A ⧸ Ideal.span {(p : A)})) :
    Ideal.Quotient.mk (Ideal.span {(p : A)}) (wittRingEquiv p A x) = x.coeff 0 := by
  classical
  unfold wittRingEquiv
  split_ifs with hA
  · exact Subsingleton.elim _ _
  · have : Nontrivial A := not_subsingleton_iff_nontrivial.mp hA
    exact WittVector.q_ringEquivOfStrictQuotient _ _ _ _ x

/-- The zeroth Witt coordinate of `(IsStrictPRing.wittRingEquiv p A).symm a` is the mod-`p`
residue of `a`. -/
@[simp, grind =] theorem coeff_zero_wittRingEquiv_symm (p : ℕ) [Fact p.Prime] (A : Type*)
    [CommRing A] [IsStrictPRing p A] (a : A) :
    ((wittRingEquiv p A).symm a).coeff 0 = Ideal.Quotient.mk (Ideal.span {(p : A)}) a := by
  rw [← mk_wittRingEquiv, RingEquiv.apply_symm_apply]

private def quotMap (p : ℕ) {A B : Type*} [CommRing A] [CommRing B] (g : A →+* B) :
    A ⧸ Ideal.span {(p : A)} →+* B ⧸ Ideal.span {(p : B)} :=
  Ideal.quotientMap (I := Ideal.span {(p : A)}) (Ideal.span {(p : B)}) g <| by
    rw [Ideal.span_singleton_le_iff_mem, Ideal.mem_comap, map_natCast]
    exact Ideal.mem_span_singleton_self _

/-- Canonical bijection `(A →+* B) ≃ (A ⧸ Ideal.span {(p : A)} →+* B ⧸ Ideal.span {(p : B)})`
induced by reduction modulo `p`, for any strict `p`-ring `A` and any `p`-adically complete
commutative ring `B`. -/
noncomputable def homEquiv (p : ℕ) [Fact p.Prime] (A B : Type*) [CommRing A] [CommRing B]
    [IsStrictPRing p A] [IsAdicComplete (Ideal.span {(p : B)}) B] :
    (A →+* B) ≃ (A ⧸ Ideal.span {(p : A)} →+* B ⧸ Ideal.span {(p : B)}) := by
  classical
  exact if hA : Subsingleton A then
    if hB : Subsingleton B then
      ⟨quotMap p, fun _ ↦
        { toFun := fun _ ↦ 0
          map_zero' := rfl
          map_one' := hB.elim _ _
          map_add' := fun _ _ ↦ hB.elim _ _
          map_mul' := fun _ _ ↦ hB.elim _ _ },
        fun _ ↦ RingHom.ext fun _ ↦ hB.elim _ _, fun _ ↦ RingHom.ext fun _ ↦ Subsingleton.elim _ _⟩
    else
      let _ : Nontrivial B := not_subsingleton_iff_nontrivial.mp hB
      let _ : Nontrivial (B ⧸ Ideal.span {(p : B)}) := nontrivial_quotient_of_isAdicComplete p
      have hno (fbar : A ⧸ Ideal.span {(p : A)} →+* B ⧸ Ideal.span {(p : B)}) : False :=
        zero_ne_one (α := B ⧸ Ideal.span {(p : B)}) <| by
          rw [← map_zero fbar, ← map_one fbar, Subsingleton.elim (0 : A ⧸ Ideal.span {(p : A)}) 1]
      ⟨quotMap p, fun fbar ↦ (hno fbar).elim,
        fun g ↦ (zero_ne_one (α := B) (by rw [← map_zero g, ← map_one g, hA.elim 0 1])).elim,
        fun fbar ↦ (hno fbar).elim⟩
  else
    let _ : Nontrivial A := not_subsingleton_iff_nontrivial.mp hA
    { toFun := quotMap p
      invFun := fun fbar ↦
        (TauCeti.WittVector.adicLift (Ideal.span {(p : B)}) fbar).comp
          (wittRingEquiv p A).symm.toRingHom
      left_inv := fun g ↦ by
        have hg_comp :
            g.comp (wittRingEquiv p A).toRingHom =
              TauCeti.WittVector.adicLift (Ideal.span {(p : B)}) (quotMap p g) :=
          TauCeti.WittVector.eq_adicLift _ (by
            ext x
            change quotMap p g (Ideal.Quotient.mk _ (wittRingEquiv p A x)) = quotMap p g (x.coeff 0)
            rw [mk_wittRingEquiv])
        ext a
        have ha := RingHom.congr_fun hg_comp ((wittRingEquiv p A).symm a)
        simpa only [RingHom.comp_apply, RingEquiv.toRingHom_eq_coe, RingHom.coe_coe,
          RingEquiv.apply_symm_apply] using ha.symm
      right_inv := fun fbar ↦ Ideal.Quotient.ringHom_ext <| RingHom.ext fun a ↦ by
        change Ideal.Quotient.mk _
          (TauCeti.WittVector.adicLift (Ideal.span {(p : B)}) fbar ((wittRingEquiv p A).symm a)) =
          fbar (Ideal.Quotient.mk _ a)
        rw [TauCeti.WittVector.mk_adicLift, coeff_zero_wittRingEquiv_symm] }

/-- Evaluating `IsStrictPRing.homEquiv p A B g` on a mod-`p` residue class returns the mod-`p`
residue of `g a`. -/
@[simp, grind =] theorem homEquiv_apply_mk (p : ℕ) [Fact p.Prime] {A B : Type*}
    [CommRing A] [CommRing B] [IsStrictPRing p A] [IsAdicComplete (Ideal.span {(p : B)}) B]
    (g : A →+* B) (a : A) :
    homEquiv p A B g (Ideal.Quotient.mk (Ideal.span {(p : A)}) a) =
      Ideal.Quotient.mk (Ideal.span {(p : B)}) (g a) := by
  classical
  unfold homEquiv
  split_ifs <;> rfl

/-- Reducing `(IsStrictPRing.homEquiv p A B).symm f a` modulo `p` recovers `f` applied to the
mod-`p` residue of `a`. -/
@[simp, grind =] theorem mk_homEquiv_symm_apply (p : ℕ) [Fact p.Prime] {A B : Type*}
    [CommRing A] [CommRing B] [IsStrictPRing p A] [IsAdicComplete (Ideal.span {(p : B)}) B]
    (f : A ⧸ Ideal.span {(p : A)} →+* B ⧸ Ideal.span {(p : B)}) (a : A) :
    Ideal.Quotient.mk (Ideal.span {(p : B)}) ((homEquiv p A B).symm f a) =
      f (Ideal.Quotient.mk (Ideal.span {(p : A)}) a) := by
  rw [← homEquiv_apply_mk p ((homEquiv p A B).symm f) a, Equiv.apply_symm_apply]

private noncomputable def quotFrobeniusEquiv (p : ℕ) [Fact p.Prime] (A : Type*) [CommRing A]
    [IsStrictPRing p A] : (A ⧸ Ideal.span {(p : A)}) ≃+* (A ⧸ Ideal.span {(p : A)}) :=
  RingEquiv.ofBijective
    ({ toFun := fun y ↦ y ^ p
       map_one' := one_pow p
       map_mul' := fun x y ↦ mul_pow x y p
       map_zero' := zero_pow (Fact.out : p.Prime).ne_zero
       map_add' := fun x y ↦ by
         rcases subsingleton_or_nontrivial A with _ | _
         · exact Subsingleton.elim _ _
         · exact map_add (_root_.frobenius (A ⧸ Ideal.span {(p : A)}) p) x y } :
      (A ⧸ Ideal.span {(p : A)}) →+* (A ⧸ Ideal.span {(p : A)}))
    PerfectRing.bijective_frobenius

private lemma quotFrobeniusEquiv_apply (p : ℕ) [Fact p.Prime] (A : Type*) [CommRing A]
    [IsStrictPRing p A] (y : A ⧸ Ideal.span {(p : A)}) : quotFrobeniusEquiv p A y = y ^ p := rfl

/-- The unique ring endomorphism of a strict `p`-ring `A` lifting the `p`-th power map modulo
`p A`. -/
noncomputable def frobeniusLift (p : ℕ) [Fact p.Prime] (A : Type*) [CommRing A]
    [IsStrictPRing p A] : A →+* A :=
  (homEquiv p A A).symm (quotFrobeniusEquiv p A).toRingHom

/-- `IsStrictPRing.frobeniusLift p A` is the lift via `IsStrictPRing.homEquiv` of the `p`-th power
endomorphism on `A ⧸ Ideal.span {(p : A)}`. -/
theorem frobeniusLift_def (p : ℕ) [Fact p.Prime] (A : Type*) [CommRing A] [IsStrictPRing p A] :
    ∃ e : (A ⧸ Ideal.span {(p : A)}) →+* (A ⧸ Ideal.span {(p : A)}),
      (∀ y, e y = y ^ p) ∧ frobeniusLift p A = (homEquiv p A A).symm e :=
  ⟨(quotFrobeniusEquiv p A).toRingHom, fun _ ↦ rfl, rfl⟩

/-- The unique Frobenius lift `IsStrictPRing.frobeniusLift p A` satisfies
`(p : A) ∣ frobeniusLift p A a - a ^ p` for every `a : A`. -/
theorem dvd_frobeniusLift_sub_pow (p : ℕ) [Fact p.Prime] (A : Type*) [CommRing A]
    [IsStrictPRing p A] (a : A) : (p : A) ∣ frobeniusLift p A a - a ^ p := by
  rw [← Ideal.mem_span_singleton, ← Ideal.Quotient.eq_zero_iff_mem, map_sub, map_pow,
    frobeniusLift, mk_homEquiv_symm_apply, RingEquiv.toRingHom_eq_coe, RingHom.coe_coe,
    quotFrobeniusEquiv_apply, sub_self]

/-- Uniqueness of the Frobenius lift on a strict `p`-ring `A`: any ring endomorphism `σ : A →+* A`
satisfying `(p : A) ∣ σ a - a ^ p` for all `a : A` equals `IsStrictPRing.frobeniusLift p A`. -/
theorem eq_frobeniusLift_of_dvd_sub_pow {p : ℕ} [Fact p.Prime] {A : Type*} [CommRing A]
    [IsStrictPRing p A] (σ : A →+* A) (hσ : ∀ a : A, (p : A) ∣ σ a - a ^ p) :
    σ = frobeniusLift p A := by
  apply (homEquiv p A A).injective
  rw [frobeniusLift, Equiv.apply_symm_apply]
  refine Ideal.Quotient.ringHom_ext <| RingHom.ext fun a ↦ ?_
  rw [RingHom.comp_apply, RingHom.comp_apply, homEquiv_apply_mk, RingEquiv.toRingHom_eq_coe,
    RingHom.coe_coe, quotFrobeniusEquiv_apply, ← map_pow, ← sub_eq_zero, ← map_sub,
    Ideal.Quotient.eq_zero_iff_mem, Ideal.mem_span_singleton]
  exact hσ a

private lemma homEquiv_comp (p : ℕ) [Fact p.Prime] (A : Type*) [CommRing A] [IsStrictPRing p A]
    (f g : A →+* A) : homEquiv p A A (f.comp g) = (homEquiv p A A f).comp (homEquiv p A A g) :=
  Ideal.Quotient.ringHom_ext <| RingHom.ext fun a ↦ by simp

private lemma homEquiv_id (p : ℕ) [Fact p.Prime] (A : Type*) [CommRing A] [IsStrictPRing p A] :
    homEquiv p A A (RingHom.id A) = RingHom.id _ :=
  Ideal.Quotient.ringHom_ext <| RingHom.ext fun a ↦ by simp

/-- The unique Frobenius lift `IsStrictPRing.frobeniusLift p A` on a strict `p`-ring `A` upgraded
to a ring automorphism `A ≃+* A` by lifting the inverse of Frobenius on
`A ⧸ Ideal.span {(p : A)}`. -/
noncomputable def frobeniusLiftEquiv (p : ℕ) [Fact p.Prime] (A : Type*) [CommRing A]
    [IsStrictPRing p A] : A ≃+* A :=
  RingEquiv.ofRingHom (frobeniusLift p A)
    ((homEquiv p A A).symm (quotFrobeniusEquiv p A).symm.toRingHom)
    ((homEquiv p A A).injective <| by
      rw [homEquiv_comp, homEquiv_id, frobeniusLift, Equiv.apply_symm_apply, Equiv.apply_symm_apply,
        RingEquiv.toRingHom_comp_symm_toRingHom])
    ((homEquiv p A A).injective <| by
      rw [homEquiv_comp, homEquiv_id, frobeniusLift, Equiv.apply_symm_apply, Equiv.apply_symm_apply,
        RingEquiv.symm_toRingHom_comp_toRingHom])

/-- Applying `IsStrictPRing.frobeniusLiftEquiv p A` coincides with
`IsStrictPRing.frobeniusLift p A`. -/
@[simp, grind =] theorem frobeniusLiftEquiv_apply (p : ℕ) [Fact p.Prime] (A : Type*) [CommRing A]
    [IsStrictPRing p A] (a : A) : frobeniusLiftEquiv p A a = frobeniusLift p A a := by
  rfl

/-- The underlying function of `IsStrictPRing.frobeniusLiftEquiv p A` equals
`IsStrictPRing.frobeniusLift p A`. -/
@[grind =] theorem coe_frobeniusLiftEquiv (p : ℕ) [Fact p.Prime] (A : Type*) [CommRing A]
    [IsStrictPRing p A] : (frobeniusLiftEquiv p A : A → A) = frobeniusLift p A := by
  ext a; rfl

/-- Raising the mod-`p` residue of `(IsStrictPRing.frobeniusLiftEquiv p A).symm a` to the `p`-th
power recovers the mod-`p` residue of `a`. -/
@[simp, grind =] theorem mk_frobeniusLiftEquiv_symm_pow (p : ℕ) [Fact p.Prime] (A : Type*)
    [CommRing A] [IsStrictPRing p A] (a : A) :
    (Ideal.Quotient.mk (Ideal.span {(p : A)}) ((frobeniusLiftEquiv p A).symm a)) ^ p =
      Ideal.Quotient.mk (Ideal.span {(p : A)}) a := by
  have h : (p : A) ∣ frobeniusLift p A ((frobeniusLiftEquiv p A).symm a) -
      ((frobeniusLiftEquiv p A).symm a) ^ p :=
    dvd_frobeniusLift_sub_pow p A ((frobeniusLiftEquiv p A).symm a)
  rw [← frobeniusLiftEquiv_apply, RingEquiv.apply_symm_apply, ← Ideal.mem_span_singleton,
    ← Ideal.Quotient.eq_zero_iff_mem, map_sub, map_pow, sub_eq_zero] at h
  exact h.symm

/-! ### 5. Independence of the Three Strict `p`-Ring Axioms on Nontrivial Rings -/

/-- Axiom-separation witness 1 (`ℤ`): `ℤ` is `p`-torsion-free and has perfect mod-`p` quotient
`ℤ ⧸ Ideal.span {(p : ℤ)} ≃+* ZMod p`, but is not `p`-adically complete and hence is not a strict
`p`-ring. -/
theorem not_isStrictPRing_int (p : ℕ) [hp : Fact p.Prime] :
    IsSMulRegular ℤ (p : ℤ) ∧ PerfectRing (ℤ ⧸ Ideal.span {(p : ℤ)}) p ∧
      ¬ IsAdicComplete (Ideal.span {(p : ℤ)}) ℤ ∧ ¬ IsStrictPRing p ℤ := by
  have hreg : IsSMulRegular ℤ (p : ℤ) :=
    fun a b hab ↦ mul_left_cancel₀ (Nat.cast_ne_zero.mpr hp.out.ne_zero) hab
  have hperf : PerfectRing (ℤ ⧸ Ideal.span {(p : ℤ)}) p :=
    MulEquiv.perfectRing (Int.quotientSpanNatEquivZMod p).symm.toMulEquiv p
  have hncomp : ¬ IsAdicComplete (Ideal.span {(p : ℤ)}) ℤ := fun hcomp ↦ by
    let _ := hcomp
    have hjac := IsAdicComplete.le_jacobson (Ideal.span {(p : ℤ)})
      (Ideal.mem_span_singleton_self (p : ℤ))
    rw [Ring.mem_jacobson_iff] at hjac
    have hu : IsUnit ((1 : ℤ) + p) := by convert hjac 1 using 1; ring
    rcases Int.isUnit_iff.mp hu with h1 | h1 <;> have := hp.out.two_le <;> omega
  exact ⟨hreg, hperf, hncomp, fun hs ↦ hncomp hs.isAdicComplete⟩

/-- Axiom-separation witness 2 (`ZMod p`): `ZMod p` is `p`-adically complete (as `(p : ZMod p) = 0`)
and has perfect mod-`p` quotient, but multiplication by `p` is not injective on `ZMod p`, so
`ZMod p` is not a strict `p`-ring. -/
theorem not_isStrictPRing_zmod (p : ℕ) [Fact p.Prime] :
    IsAdicComplete (Ideal.span {(p : ZMod p)}) (ZMod p) ∧
      PerfectRing (ZMod p ⧸ Ideal.span {(p : ZMod p)}) p ∧
      ¬ IsSMulRegular (ZMod p) (p : ZMod p) ∧ ¬ IsStrictPRing p (ZMod p) := by
  have hp0 : (p : ZMod p) = 0 := CharP.cast_eq_zero (ZMod p) p
  have hcomp : IsAdicComplete (Ideal.span {(p : ZMod p)}) (ZMod p) := by
    rw [hp0]; exact IsAdicComplete.span_singleton_zero
  have hperf : PerfectRing (ZMod p ⧸ Ideal.span {(p : ZMod p)}) p :=
    MulEquiv.perfectRing
      (((Ideal.quotEquivOfEq (by rw [hp0, Ideal.span_singleton_zero])).trans
        (RingEquiv.quotientBot (ZMod p))).symm.toMulEquiv) p
  have hnreg : ¬ IsSMulRegular (ZMod p) (p : ZMod p) := fun hreg ↦
    one_ne_zero (α := ZMod p) (hreg (by simp [smul_eq_mul]))
  exact ⟨hcomp, hperf, hnreg, fun hs ↦ hnreg hs.isSMulRegular_p⟩

/-- Axiom-separation witness 3 (`PowerSeries ℤ_[p]`): the formal power series ring `ℤ_[p]⟦X⟧` is
`p`-adically complete and `p`-torsion-free, but its mod-`p` quotient is not perfect (the image of
`X` is not a `p`-th power), so `PowerSeries ℤ_[p]` is not a strict `p`-ring. -/
theorem not_isStrictPRing_powerSeries_padicInt (p : ℕ) [hp : Fact p.Prime] :
    IsAdicComplete (Ideal.span {(p : PowerSeries ℤ_[p])}) (PowerSeries ℤ_[p]) ∧
      IsSMulRegular (PowerSeries ℤ_[p]) (p : PowerSeries ℤ_[p]) ∧
      ¬ PerfectRing (PowerSeries ℤ_[p] ⧸ Ideal.span {(p : PowerSeries ℤ_[p])}) p ∧
      ¬ IsStrictPRing p (PowerSeries ℤ_[p]) := by
  have hcomp : IsAdicComplete (Ideal.span {(p : PowerSeries ℤ_[p])}) (PowerSeries ℤ_[p]) := by
    refine IsAdicComplete.span_singleton_of_mem
      (I := IsLocalRing.maximalIdeal (PowerSeries ℤ_[p])) ?_
    rw [IsLocalRing.mem_maximalIdeal, mem_nonunits_iff]
    intro hu
    have hc : IsUnit ((p : PowerSeries ℤ_[p]).constantCoeff) := hu.map PowerSeries.constantCoeff
    rw [map_natCast] at hc
    have hmem : (p : ℤ_[p]) ∈ IsLocalRing.maximalIdeal ℤ_[p] := by
      rw [PadicInt.maximalIdeal_eq_span_p]; exact Ideal.mem_span_singleton_self _
    exact (IsLocalRing.mem_maximalIdeal _).mp hmem hc
  have hreg : IsSMulRegular (PowerSeries ℤ_[p]) (p : PowerSeries ℤ_[p]) := fun f g hfg ↦
    PowerSeries.ext fun n ↦ by
      have hfg' : (p : PowerSeries ℤ_[p]) * f = (p : PowerSeries ℤ_[p]) * g := hfg
      have h1 := congrArg (PowerSeries.coeff n) hfg'
      rw [← map_natCast PowerSeries.C, PowerSeries.coeff_C_mul, PowerSeries.coeff_C_mul] at h1
      exact mul_left_cancel₀ (Nat.cast_ne_zero.mpr hp.out.ne_zero) h1
  have hnperf : ¬ PerfectRing (PowerSeries ℤ_[p] ⧸ Ideal.span {(p : PowerSeries ℤ_[p])}) p := by
    intro hperf
    let I : Ideal (PowerSeries ℤ_[p]) := Ideal.span {(p : PowerSeries ℤ_[p])}
    obtain ⟨y, hy⟩ := hperf.bijective_frobenius.2 (Ideal.Quotient.mk I PowerSeries.X)
    obtain ⟨f, rfl⟩ := Ideal.Quotient.mk_surjective y
    have hmem : f ^ p - PowerSeries.X ∈ I := by
      rwa [← Ideal.Quotient.eq_zero_iff_mem, map_sub, map_pow, sub_eq_zero]
    obtain ⟨g, hg⟩ := Ideal.mem_span_singleton.mp hmem
    have hc1 : PowerSeries.coeff 1 (f ^ p - PowerSeries.X) =
        (p : ℤ_[p]) * PowerSeries.coeff 1 g := by
      rw [hg, ← map_natCast PowerSeries.C, PowerSeries.coeff_C_mul]
    rw [map_sub, PowerSeries.coeff_one_pow, PowerSeries.coeff_one_X] at hc1
    have hzmod := congrArg PadicInt.toZMod hc1
    simp only [map_sub, map_mul, map_natCast, map_one, CharP.cast_eq_zero, zero_mul,
      zero_sub, neg_eq_zero] at hzmod
    exact one_ne_zero hzmod
  exact ⟨hcomp, hreg, hnperf, fun hs ↦ hnperf hs.perfectRing_quotient⟩

end IsStrictPRing

end
