module

public import Mathlib.RingTheory.Perfection
public import TauCeti.RingTheory.Perfectoid.PreTilt.Map
public import TauCeti.RingTheory.Perfection.MapEquiv
public import TauCeti.RingTheory.WittVector.Primitive.Basic

import TauCeti.RingTheory.AdicCompletion.Perfection
import TauCeti.RingTheory.AdicCompletion.Principal
import TauCeti.RingTheory.Perfect.Basic

/-!
# Pretilt Completeness and Distinguished Regularity

Fix a prime `p`. This module develops companion lemmas for mod-`p` and perfection maps, together
with completeness and distinguished Witt regularity foundations for integral perfectoid rings:

1. **Mod-`p` and perfection map companions**: unfolding characterization `ModP.map_def` for
   upstream `ModP.map` and companion lemmas `Perfection.mapEquiv_toRingHom`,
   `Perfection.coeff_mapEquiv_symm` for upstream `Perfection.mapEquiv`.
2. **Unit detection, Jacobson membership, and automatic completeness on pretilts**:
   for any commutative ring `O` with `¬IsUnit (p : O)`,
   units of `PreTilt O p` are detected on the zeroth coordinate (`PreTilt.isUnit_iff_coeff_zero`),
   lifts of Jacobson-radical elements lie in `Ideal.jacobson ⊥`
   (`PreTilt.mem_jacobson_of_coeff_zero_mem`, `PreTilt.mem_jacobson_of_coeff_zero_eq_zero`), and
   `PreTilt O p` is `(w)`-adically complete whenever `(PreTilt.coeff 0 w) ^ m = 0` for `m ≠ 0`
   (`PreTilt.isAdicComplete_of_coeff_zero_eq_zero`,
   `PreTilt.isAdicComplete_of_coeff_zero_pow_eq_zero`), with no completeness hypothesis on `O`.
3. **Unconditional nonzerodivisor regularity of distinguished Witt vectors**:
   over any perfect `𝔽_p`-algebra `S` (with no
   topological, domain, or adic Hausdorffness assumptions on `S`), every distinguished Witt vector
   `ξ ∈ WittVector p S` belongs to `(WittVector p S)⁰`
   (`WittVector.IsDistinguished.mem_nonZeroDivisors_of_perfectRing`).

## Main declarations

* `ModP.map_def`
* `Perfection.mapEquiv_toRingHom`, `Perfection.coeff_mapEquiv_symm`
* `PreTilt.isUnit_iff_coeff_zero`, `PreTilt.mem_jacobson_of_coeff_zero_mem`,
  `PreTilt.mem_jacobson_of_coeff_zero_eq_zero`, `PreTilt.coeff_zero_surjective`,
  `PreTilt.isAdicComplete_of_coeff_zero_eq_zero`,
  `PreTilt.isAdicComplete_of_coeff_zero_pow_eq_zero`
* `WittVector.IsDistinguished.mem_nonZeroDivisors_of_perfectRing`
-/

public section

open Finset Ideal
open scoped nonZeroDivisors

namespace ModP

/-- Unfolding characterization of `ModP.map` via `Ideal.quotientMap`. -/
theorem map_def (p : ℕ) {A B : Type*} [CommRing A] [CommRing B] (f : A →+* B) :
    ∃ h : span {(p : A)} ≤ (span {(p : B)}).comap f,
      map p f = Ideal.quotientMap (span {(p : B)}) f h := by
  refine ⟨?_, Ideal.Quotient.ringHom_ext <| RingHom.ext fun a ↦ by simp⟩
  rw [span_singleton_le_iff_mem, Ideal.mem_comap, map_natCast]
  exact mem_span_singleton_self (p : B)

end ModP

namespace Perfection

section MapEquiv

variable (p : ℕ) [Fact p.Prime] {R S : Type*} [CommSemiring R] [CommSemiring S]
  [CharP R p] [CharP S p]

/-- The underlying ring homomorphism of `Perfection.mapEquiv p e` is
`Perfection.map p (e : R →+* S)`. -/
@[simp, grind =]
theorem mapEquiv_toRingHom (e : R ≃+* S) :
    (mapEquiv p e : Perfection R p →+* Perfection S p) = map p (e : R →+* S) :=
  RingHom.ext (mapEquiv_apply e)

variable {p}

/-- The `n`-th coordinate of `(Perfection.mapEquiv p e).symm y` is `e.symm` applied to the `n`-th
coordinate of `y`. -/
@[grind =]
theorem coeff_mapEquiv_symm (e : R ≃+* S) (y : Perfection S p) (n : ℕ) :
    coeff R p n ((mapEquiv p e).symm y) = e.symm (coeff S p n y) := by
  rw [mapEquiv_symm, coeff_mapEquiv]

end MapEquiv

end Perfection

namespace PreTilt

variable {O : Type*} [CommRing O] {p : ℕ} [Fact p.Prime] [Fact ¬IsUnit (p : O)]

/-- An element of `PreTilt O p` is a unit iff its zeroth coordinate in `ModP O p` is a unit. -/
@[grind =]
theorem isUnit_iff_coeff_zero {x : PreTilt O p} : IsUnit x ↔ IsUnit (PreTilt.coeff 0 x) :=
  ⟨fun hx ↦ hx.map (PreTilt.coeff 0), isUnit_of_map_unit (PreTilt.coeff 0) x⟩

/-- Any `w ∈ PreTilt O p` whose zeroth coordinate reduces `π ∈ Ideal.jacobson ⊥` lies in
`Ideal.jacobson ⊥`. -/
theorem mem_jacobson_of_coeff_zero_mem {π : O} (hπ : π ∈ Ideal.jacobson ⊥) {w : PreTilt O p}
    (hw : PreTilt.coeff 0 w = Ideal.Quotient.mk _ π) : w ∈ Ideal.jacobson ⊥ := by
  have hπ' : ∀ a : O, IsUnit (π * a + 1) :=
    Ring.mem_jacobson_iff.mp (by simpa only [Ideal.jacobson_bot] using hπ)
  suffices hw' : w ∈ Ring.jacobson (PreTilt O p) by simpa only [Ideal.jacobson_bot] using hw'
  refine Ring.mem_jacobson_iff.mpr fun z ↦ ?_
  obtain ⟨a, ha⟩ := Ideal.Quotient.mk_surjective (PreTilt.coeff 0 z)
  have hmap : PreTilt.coeff 0 (w * z + 1) = Ideal.Quotient.mk _ (π * a + 1) := by
    rw [map_add, map_mul, map_one, hw, ← ha, map_add, map_mul, map_one]
  rw [isUnit_iff_coeff_zero, hmap]
  exact (hπ' a).map _

/-- Every `t ∈ PreTilt O p` with `PreTilt.coeff 0 t = 0` lies in `Ideal.jacobson ⊥`. -/
theorem mem_jacobson_of_coeff_zero_eq_zero {t : PreTilt O p} (ht : PreTilt.coeff 0 t = 0) :
    t ∈ Ideal.jacobson ⊥ :=
  mem_jacobson_of_coeff_zero_mem (zero_mem _) (by rw [ht, map_zero])

/-- If `x ↦ x ^ p` is surjective on `ModP O p`, then `PreTilt.coeff 0` is surjective. -/
theorem coeff_zero_surjective (hF : Function.Surjective (fun x : ModP O p ↦ x ^ p)) :
    Function.Surjective (PreTilt.coeff (O := O) (p := p) 0) :=
  Perfection.coeffMonoidHom_surjective hF 0

/-- For every `t ∈ PreTilt O p` with `PreTilt.coeff 0 t = 0`, `PreTilt O p` is `(t)`-adically
complete and separated, with no completeness assumption on `O`. -/
theorem isAdicComplete_of_coeff_zero_eq_zero {t : PreTilt O p} (ht : PreTilt.coeff 0 t = 0) :
    IsAdicComplete (Ideal.span {t}) (PreTilt O p) :=
  Perfection.isAdicComplete_span_singleton_of_coeff_zero_eq_zero (R := ModP O p) ht

/-- For every `w ∈ PreTilt O p` with `(PreTilt.coeff 0 w) ^ m = 0` (`m ≠ 0`), `PreTilt O p` is
`(w)`-adically complete and separated. -/
theorem isAdicComplete_of_coeff_zero_pow_eq_zero {w : PreTilt O p} {m : ℕ} (hm : m ≠ 0)
    (hw : PreTilt.coeff 0 w ^ m = 0) : IsAdicComplete (Ideal.span {w}) (PreTilt O p) := by
  have : IsAdicComplete (Ideal.span {w ^ m}) (PreTilt O p) :=
    isAdicComplete_of_coeff_zero_eq_zero (by rw [map_pow, hw])
  rw [← Ideal.span_singleton_pow] at this
  exact IsAdicComplete.of_pow_le_of_pow_le (I := Ideal.span {w} ^ m) (k := m) (l := 1) le_rfl
    (by rw [pow_one]; exact Ideal.pow_le_self hm)

end PreTilt

namespace WittVector

/-- Over any perfect `𝔽_p`-algebra `S` (with no topological, domain, or adic separatedness
hypotheses on `S`), every distinguished Witt vector `ξ ∈ WittVector p S` belongs to
`(WittVector p S)⁰`. -/
theorem IsDistinguished.mem_nonZeroDivisors_of_perfectRing {p : ℕ} [Fact p.Prime] {S : Type*}
    [CommRing S] [CharP S p] [PerfectRing S p] {ξ : WittVector p S} (hξ : ξ.IsDistinguished) :
    ξ ∈ (WittVector p S)⁰ := by
  have : IsReduced S := TauCeti.isReduced_of_perfectRing S p
  obtain ⟨u, hu⟩ := isDistinguished_iff_exists_unit.mp hξ
  set a := ξ.coeff 0
  have hstep {x : WittVector p S} (hx : ξ * x = 0) :
      ∃ x' : WittVector p S, x = p * x' ∧ ξ * x' = 0 := by
    obtain ⟨x', hx'⟩ : ∃ x' : WittVector p S, x = teichmuller p (x.coeff 0) + p * x' := by
      simpa only [range_one, sum_singleton, pow_zero, pow_one, mul_one,
        teichmullerCoeff_zero] using exists_eq_sum_teichmullerCoeff_add_pow_mul x 1
    have hax₀ : a * x.coeff 0 = 0 := by
      simpa only [mul_coeff_zero, zero_coeff] using congrArg (coeff · 0) hx
    have hteich : teichmuller p a * teichmuller p (x.coeff 0) = 0 := by
      rw [← map_mul, hax₀, teichmuller_zero]
    have hp_prod : (u * teichmuller p (x.coeff 0) + teichmuller p a * x' + p * u * x') *
        (p : WittVector p S) = 0 := by
      have hexp : (teichmuller p a + p * u) * (teichmuller p (x.coeff 0) + p * x') =
          teichmuller p a * teichmuller p (x.coeff 0) +
            (u * teichmuller p (x.coeff 0) + teichmuller p a * x' + p * u * x') * p := by ring
      rw [← hu, ← hx', hx, hteich, zero_add] at hexp
      exact hexp.symm
    have hc0 : (u : WittVector p S).coeff 0 * x.coeff 0 + a * x'.coeff 0 = 0 := by
      simpa only [add_coeff_zero, mul_coeff_zero, teichmuller_coeff_zero, coeff_p_zero, zero_mul,
        add_zero, zero_coeff] using congrArg (coeff · 0) (eq_zero_of_p_mul_eq_zero _ hp_prod)
    have hsq : (u : WittVector p S).coeff 0 * x.coeff 0 ^ 2 = 0 := by
      calc
        (u : WittVector p S).coeff 0 * x.coeff 0 ^ 2 =
            x.coeff 0 * ((u : WittVector p S).coeff 0 * x.coeff 0 + a * x'.coeff 0) -
              (a * x.coeff 0) * x'.coeff 0 := by ring
        _ = 0 := by rw [hc0, hax₀, mul_zero, zero_mul, sub_zero]
    have hu0 : IsUnit ((u : WittVector p S).coeff 0) := isUnit_iff_isUnit_coeff_zero.mp u.isUnit
    have hx0 : x.coeff 0 = 0 :=
      IsNilpotent.eq_zero ⟨2, hu0.mul_right_inj.mp (hsq.trans (mul_zero _).symm)⟩
    have hx_eq : x = p * x' := by rw [hx', hx0, teichmuller_zero, zero_add]
    exact ⟨x', hx_eq, eq_zero_of_p_mul_eq_zero _ (by linear_combination hx - ξ * hx_eq)⟩
  have hpow (n : ℕ) :
      ∀ {x : WittVector p S}, ξ * x = 0 → (p : WittVector p S) ^ n ∣ x := by
    induction n with
    | zero => intro x _; simp
    | succ n ih =>
      intro x hx
      obtain ⟨x', rfl, hx'⟩ := hstep hx
      exact pow_succ' (p : WittVector p S) n ▸ mul_dvd_mul_left _ (ih hx')
  refine mem_nonZeroDivisors_iff_left.mpr fun x hx ↦
    IsHausdorff.haus (isAdicCompleteIdealSpanP (p := p) (k := S)).toIsHausdorff x fun n ↦ ?_
  rw [smul_eq_mul, Ideal.mul_top, SModEq.zero, Ideal.span_singleton_pow, Ideal.mem_span_singleton]
  exact hpow n hx

end WittVector
