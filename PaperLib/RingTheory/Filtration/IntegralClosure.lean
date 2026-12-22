/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The PaperLib contributors
-/
module

public import PaperLib.RingTheory.Filtration.Basic
public import Mathlib.RingTheory.IntegralClosure.IntegrallyClosed

import Mathlib.Data.Nat.Prime.Int
import Mathlib.RingTheory.Polynomial.RationalRoot

/-!
# Integral Closure of Ideals, Power Containment, and Asymptotically Normal Ideals

For an ideal `I` of a commutative ring `R`, the integral closure of the Rees algebra `reesAlgebra I`
inside `R[X]` cuts out in degree `1` the integral closure `I.integralClosureIdeal` of `I` in `R`.
This module establishes the closure-operator laws and nilradical/isomorphism properties of
`Ideal.integralClosureIdeal`, bridges the filtered Rees subalgebra `Ideal.reesSubalgebraOver` over
`reesAlgebra I` to `TauCeti.coeffSubalgebra` and `Ideal.IsMulFiltration.toFiltration`, proves
universal power containment `F n ≤ (I ^ n).integralClosureIdeal` for degreewise finitely generated
`I`-stable multiplicative filtrations, and develops normal ideals, asymptotically normal ideals,
principal ideals over integrally closed domains, and Veronese permanence for asymptotic integral
closure filtrations, together with separation witnesses over `ℤ` and `ZMod 4`.

## Main declarations

* `Ideal.integralClosureIdeal`, `Ideal.integralClosureOperator`, `Ideal.IsIntegrallyClosedIdeal`,
  `Ideal.le_integralClosureIdeal`, `Ideal.integralClosureIdeal_mono`,
  `Ideal.integralClosureIdeal_idem`, `Ideal.integralClosureIdeal_le_iff`,
  `Ideal.integralClosureIdeal_bot`, `Ideal.integralClosureIdeal_map`,
  `Ideal.isIntegrallyClosedIdeal_map_iff`: integral closure of ideals via `reesAlgebra I`, closure
  operator packaging, lattice/nilradical laws, and ring-isomorphism invariance.
* `Ideal.reesSubalgebraOver`, `Ideal.reesSubalgebraOver_restrictScalars`,
  `Ideal.IsStableMulFiltration.fg_reesSubalgebraOver`,
  `Ideal.IsStableMulFiltration.reesSubalgebraOver_le_integralClosure`,
  `Ideal.IsStableMulFiltration.one_le_integralClosureIdeal_of_fg`,
  `Ideal.IsStableMulFiltration.le_integralClosureIdeal_pow_of_fg`,
  `Ideal.IsStableMulFiltration.le_integralClosureIdeal_pow`: Rees subalgebra over `reesAlgebra I`,
  module finiteness from `I`-stability, and universal power containment.
* `Ideal.IsNormalIdeal`, `Ideal.IsAsymptoticallyNormal`,
  `Ideal.isIntegrallyClosedIdeal_span_singleton`, `Ideal.isNormalIdeal_span_singleton`,
  `Ideal.IsAsymptoticIntegralClosure`, `Ideal.isAsymptoticIntegralClosure_pow_iff`,
  `Ideal.IsAsymptoticIntegralClosure.veronese`,
  `Ideal.IsAsymptoticIntegralClosure.isAsymptoticallyNormal_of_isVeroneseAdic`: normal and
  asymptotically normal ideals, principal ideals over integrally closed domains, and Veronese
  asymptotic normality.
* `Ideal.span_two_int_ne_bot`, `Ideal.span_two_int_ne_top`,
  `Ideal.isIntegrallyClosedIdeal_span_two_int`, `Ideal.isNormalIdeal_span_two_int`,
  `Ideal.isAsymptoticallyNormal_span_two_int`,
  `Ideal.isAsymptoticIntegralClosure_pow_span_two_int`,
  `Ideal.two_mem_integralClosureIdeal_bot_zmod_four`,
  `Ideal.not_isIntegrallyClosedIdeal_bot_zmod_four`, `Ideal.not_isNormalIdeal_bot_zmod_four`,
  `Ideal.not_isAsymptoticallyNormal_bot_zmod_four`,
  `Ideal.not_isAsymptoticIntegralClosure_pow_bot_zmod_four`: positive witnesses over `ℤ` and
  negative nilpotent witnesses over `ZMod 4`.

## References

* Shiya Duan, Guangjun Zhu, Yijun Cui, Jiaxin Li, *Integral closure and normality of edge ideals
  of some edge-weighted graphs*, arXiv:2308.06016 (2023) (source licensed under CC BY 4.0).
-/

public section

open Polynomial

namespace Ideal

/-! ### Integral closure of ideals and closure operator laws -/

section IntegralClosureOfIdeals

variable {R : Type*} [CommRing R]

/-- The integral closure of an ideal `I : Ideal R` inside `R`, defined as the preimage under
`Polynomial.monomial 1` of the integral closure of `reesAlgebra I` in `R[X]`. -/
noncomputable def integralClosureIdeal (I : Ideal R) : Ideal R :=
  ((integralClosure (reesAlgebra I) R[X]).toSubmodule.restrictScalars R).comap
    (Polynomial.monomial 1)

/-- Definitional unfolding of `Ideal.integralClosureIdeal`. -/
lemma integralClosureIdeal_def (I : Ideal R) :
    I.integralClosureIdeal =
      ((integralClosure (reesAlgebra I) R[X]).toSubmodule.restrictScalars R).comap
        (Polynomial.monomial 1) := (rfl)

/-- Membership characterization of `Ideal.integralClosureIdeal`. -/
@[simp, grind =]
lemma mem_integralClosureIdeal_iff (I : Ideal R) (x : R) :
    x ∈ I.integralClosureIdeal ↔ IsIntegral (reesAlgebra I) (Polynomial.monomial 1 x) := Iff.rfl

private lemma reesAlgebra_mono {I J : Ideal R} (hIJ : I ≤ J) : reesAlgebra I ≤ reesAlgebra J :=
  fun _ hf n ↦ Ideal.pow_right_mono hIJ n (hf n)

private lemma eval₂_reesAlgebra_monomial_one_coeff_natDegree (I : Ideal R) {x : R}
    {P : (reesAlgebra I)[X]} (hPmonic : P.Monic)
    (hPeval : P.eval₂ (algebraMap (reesAlgebra I) R[X]) (Polynomial.monomial 1 x) = 0) :
    (∑ i ∈ Finset.range P.natDegree,
      ((P.coeff i : R[X]).coeff (P.natDegree - i)) * x ^ i) + x ^ P.natDegree = 0 := by
  have h0 := congr_arg (fun f : R[X] ↦ f.coeff P.natDegree) hPeval
  rw [Polynomial.coeff_zero, Polynomial.eval₂_eq_sum_range, Polynomial.finsetSum_coeff,
    Finset.sum_range_succ] at h0
  convert h0 using 1
  congr 1
  · refine Finset.sum_congr rfl fun i hi ↦ ?_
    conv_rhs => rw [← Nat.sub_add_cancel (Finset.mem_range.mp hi).le]
    rw [Subalgebra.algebraMap_apply, Polynomial.monomial_pow, one_mul,
      ← Polynomial.C_mul_X_pow_eq_monomial, ← mul_assoc, Polynomial.coeff_mul_X_pow,
      Polynomial.coeff_mul_C]
  · rw [Subalgebra.algebraMap_apply, hPmonic.coeff_natDegree, OneMemClass.coe_one, one_mul,
      Polynomial.monomial_pow, one_mul, Polynomial.coeff_monomial_same]

/-- If `0 < n` and `x ^ n ∈ I ^ n`, then `x ∈ I.integralClosureIdeal`. -/
theorem pow_mem_pow_imp_mem_integralClosureIdeal {I : Ideal R} {x : R} {n : ℕ} (hn : 0 < n)
    (hx : x ^ n ∈ I ^ n) : x ∈ I.integralClosureIdeal := by
  rw [mem_integralClosureIdeal_iff]
  refine IsIntegral.of_pow hn ?_
  rw [Polynomial.monomial_pow, one_mul]
  exact isIntegral_algebraMap
    (x := (⟨Polynomial.monomial n (x ^ n), reesAlgebra.monomial_mem.mpr hx⟩ : reesAlgebra I))

/-- Every ideal `I : Ideal R` is contained in its integral closure `I.integralClosureIdeal`. -/
theorem le_integralClosureIdeal (I : Ideal R) : I ≤ I.integralClosureIdeal := fun _ hx ↦
  pow_mem_pow_imp_mem_integralClosureIdeal Nat.one_pos (by rwa [pow_one, pow_one])

/-- Ideal integral closure is monotone with respect to ideal inclusion. -/
theorem integralClosureIdeal_mono {I J : Ideal R} (hIJ : I ≤ J) :
    I.integralClosureIdeal ≤ J.integralClosureIdeal := fun x hx ↦ by
  rw [mem_integralClosureIdeal_iff] at hx ⊢
  let _ : Algebra (reesAlgebra I) (reesAlgebra J) :=
    (Subalgebra.inclusion (reesAlgebra_mono hIJ)).toAlgebra
  have : IsScalarTower (reesAlgebra I) (reesAlgebra J) R[X] :=
    IsScalarTower.of_algebraMap_eq fun _ ↦ rfl
  exact IsIntegral.tower_top (R := reesAlgebra I) hx

/-- Ideal integral closure is idempotent: `I.integralClosureIdeal.integralClosureIdeal` equals
`I.integralClosureIdeal`. -/
@[simp]
theorem integralClosureIdeal_idem (I : Ideal R) :
    I.integralClosureIdeal.integralClosureIdeal = I.integralClosureIdeal := by
  refine le_antisymm (fun x hx ↦ ?_) (le_integralClosureIdeal _)
  rw [mem_integralClosureIdeal_iff] at hx ⊢
  have hle : reesAlgebra I.integralClosureIdeal ≤
      (integralClosure (reesAlgebra I) R[X]).restrictScalars R := by
    rw [← adjoin_monomial_eq_reesAlgebra, Algebra.adjoin_le_iff]
    rintro _ ⟨y, hy, rfl⟩
    exact hy
  let _ : Algebra (reesAlgebra I) (reesAlgebra I.integralClosureIdeal) :=
    (Subalgebra.inclusion (reesAlgebra_mono (le_integralClosureIdeal I))).toAlgebra
  have : IsScalarTower (reesAlgebra I) (reesAlgebra I.integralClosureIdeal) R[X] :=
    IsScalarTower.of_algebraMap_eq fun _ ↦ rfl
  have : Algebra.IsIntegral (reesAlgebra I) (reesAlgebra I.integralClosureIdeal) :=
    ⟨fun z ↦ IsIntegral.tower_bot (B := R[X]) Subtype.val_injective (hle z.property)⟩
  exact isIntegral_trans (A := reesAlgebra I.integralClosureIdeal) (Polynomial.monomial 1 x) hx

variable (R) in
/-- `Ideal.integralClosureIdeal` packaged as a `ClosureOperator` on `Ideal R`. -/
noncomputable def integralClosureOperator : ClosureOperator (Ideal R) :=
  ClosureOperator.mk' integralClosureIdeal
    (fun _ _ h ↦ integralClosureIdeal_mono h) le_integralClosureIdeal
    (fun I ↦ (integralClosureIdeal_idem I).le)

variable (R) in
/-- Definitional unfolding of `Ideal.integralClosureOperator`. -/
lemma integralClosureOperator_def :
    integralClosureOperator R =
      ClosureOperator.mk' integralClosureIdeal
        (fun _ _ h ↦ integralClosureIdeal_mono h) le_integralClosureIdeal
        (fun I ↦ (integralClosureIdeal_idem I).le) := (rfl)

/-- Evaluation of `Ideal.integralClosureOperator R` on an ideal `I`. -/
@[simp, grind =]
lemma integralClosureOperator_apply (I : Ideal R) :
    integralClosureOperator R I = I.integralClosureIdeal := (rfl)

/-- Predicate that an ideal `I : Ideal R` equals its integral closure `I.integralClosureIdeal`. -/
class IsIntegrallyClosedIdeal (I : Ideal R) : Prop where
  /-- Equality of `I.integralClosureIdeal` with `I`. -/
  integralClosureIdeal_eq : I.integralClosureIdeal = I

/-- Unfolding characterization of `Ideal.IsIntegrallyClosedIdeal`. -/
@[simp, grind =]
lemma isIntegrallyClosedIdeal_iff (I : Ideal R) :
    I.IsIntegrallyClosedIdeal ↔ I.integralClosureIdeal = I :=
  ⟨fun h ↦ h.integralClosureIdeal_eq, fun h ↦ ⟨h⟩⟩

/-- An ideal `I : Ideal R` is integrally closed if and only if `I.integralClosureIdeal ≤ I`. -/
theorem isIntegrallyClosedIdeal_iff_le (I : Ideal R) :
    I.IsIntegrallyClosedIdeal ↔ I.integralClosureIdeal ≤ I := by
  rw [isIntegrallyClosedIdeal_iff]
  exact ⟨le_of_eq, fun h ↦ le_antisymm h (le_integralClosureIdeal I)⟩

/-- Closed elements of `Ideal.integralClosureOperator R` are precisely integrally closed ideals. -/
theorem isClosed_integralClosureOperator_iff (I : Ideal R) :
    (integralClosureOperator R).IsClosed I ↔ I.IsIntegrallyClosedIdeal := by
  change I.integralClosureIdeal = I ↔ I.IsIntegrallyClosedIdeal
  exact (isIntegrallyClosedIdeal_iff I).symm

/-- When `J` is integrally closed, `I.integralClosureIdeal ≤ J` holds if and only if `I ≤ J`. -/
theorem integralClosureIdeal_le_iff {I J : Ideal R} [hJ : J.IsIntegrallyClosedIdeal] :
    I.integralClosureIdeal ≤ J ↔ I ≤ J :=
  ⟨(le_integralClosureIdeal I).trans,
    fun h ↦ (integralClosureIdeal_mono h).trans_eq hJ.integralClosureIdeal_eq⟩

/-- For every ideal `I : Ideal R`, its integral closure `I.integralClosureIdeal` is integrally
closed. -/
theorem isIntegrallyClosedIdeal_integralClosureIdeal (I : Ideal R) :
    I.integralClosureIdeal.IsIntegrallyClosedIdeal :=
  ⟨integralClosureIdeal_idem I⟩

/-- The unit ideal `⊤ : Ideal R` equals its own integral closure. -/
@[simp]
theorem integralClosureIdeal_top : (⊤ : Ideal R).integralClosureIdeal = ⊤ :=
  top_unique (le_integralClosureIdeal ⊤)

/-- The unit ideal `⊤ : Ideal R` is integrally closed. -/
instance instIsIntegrallyClosedIdealTop : (⊤ : Ideal R).IsIntegrallyClosedIdeal :=
  ⟨integralClosureIdeal_top⟩

/-- Subdistributivity of `Ideal.integralClosureIdeal` over binary ideal intersection. -/
theorem integralClosureIdeal_inf_le (I J : Ideal R) :
    (I ⊓ J).integralClosureIdeal ≤ I.integralClosureIdeal ⊓ J.integralClosureIdeal :=
  le_inf (integralClosureIdeal_mono inf_le_left) (integralClosureIdeal_mono inf_le_right)

/-- The intersection of two integrally closed ideals is integrally closed. -/
theorem IsIntegrallyClosedIdeal.inf {I J : Ideal R} [hI : I.IsIntegrallyClosedIdeal]
    [hJ : J.IsIntegrallyClosedIdeal] : (I ⊓ J).IsIntegrallyClosedIdeal := by
  rw [isIntegrallyClosedIdeal_iff_le]
  exact (integralClosureIdeal_inf_le I J).trans
    (inf_le_inf hI.integralClosureIdeal_eq.le hJ.integralClosureIdeal_eq.le)

/-- An arbitrary infimum of integrally closed ideals is integrally closed. -/
theorem IsIntegrallyClosedIdeal.iInf {ι : Sort*} {I : ι → Ideal R}
    [hI : ∀ i, (I i).IsIntegrallyClosedIdeal] : (⨅ i, I i).IsIntegrallyClosedIdeal := by
  rw [isIntegrallyClosedIdeal_iff_le, le_iInf_iff]
  exact fun i ↦ (integralClosureIdeal_mono (iInf_le I i)).trans_eq (hI i).integralClosureIdeal_eq

/-- The integral closure of the zero ideal `⊥ : Ideal R` equals `nilradical R`. -/
@[simp]
theorem integralClosureIdeal_bot : (⊥ : Ideal R).integralClosureIdeal = nilradical R := by
  ext x
  rw [mem_integralClosureIdeal_iff, mem_nilradical]
  refine ⟨fun ⟨P, hPmonic, hPeval⟩ ↦ ?_, fun ⟨n, hn⟩ ↦ ?_⟩
  · let m := P.natDegree
    have hsum := eval₂_reesAlgebra_monomial_one_coeff_natDegree ⊥ hPmonic hPeval
    have hzero : ∑ i ∈ Finset.range m, ((P.coeff i : R[X]).coeff (m - i)) * x ^ i = 0 := by
      refine Finset.sum_eq_zero fun i hi ↦ ?_
      have hmem : (P.coeff i : R[X]).coeff (m - i) ∈ (⊥ : Ideal R) ^ (m - i) :=
        (P.coeff i).property (m - i)
      have hpos : m - i ≠ 0 := by have := Finset.mem_range.mp hi; omega
      rw [Ideal.bot_pow hpos, Ideal.mem_bot] at hmem
      rw [hmem, zero_mul]
    rw [hzero, zero_add] at hsum
    exact ⟨m, hsum⟩
  · have hx : x ^ (n + 1) ∈ (⊥ : Ideal R) ^ (n + 1) := by
      rw [pow_succ x n, hn, zero_mul]
      exact zero_mem _
    exact (mem_integralClosureIdeal_iff ⊥ x).mp
      (pow_mem_pow_imp_mem_integralClosureIdeal (Nat.succ_pos n) hx)

/-- The zero ideal `⊥ : Ideal R` is integrally closed if and only if `R` is reduced. -/
theorem isIntegrallyClosedIdeal_bot_iff :
    (⊥ : Ideal R).IsIntegrallyClosedIdeal ↔ IsReduced R := by
  rw [isIntegrallyClosedIdeal_iff, integralClosureIdeal_bot, eq_bot_iff, isReduced_iff]
  exact ⟨fun h x hx ↦ Ideal.mem_bot.mp (h (mem_nilradical.mpr hx)),
    fun h x hx ↦ Ideal.mem_bot.mpr (h x (mem_nilradical.mp hx))⟩

end IntegralClosureOfIdeals

section RingEquivTransport

variable {R S : Type*} [CommRing R] [CommRing S]

private lemma map_symm_map_ideal (e : R ≃+* S) (I : Ideal R) :
    (I.map (e : R →+* S)).map (e.symm : S →+* R) = I := by
  refine le_antisymm ?_ (fun x hx ↦ ?_)
  · rw [Ideal.map_le_iff_le_comap, Ideal.map_le_iff_le_comap]
    intro x hx
    rw [Ideal.mem_comap, Ideal.mem_comap]
    change e.symm (e x) ∈ I
    rwa [RingEquiv.symm_apply_apply]
  · have h : e.symm (e x) ∈ (I.map (e : R →+* S)).map (e.symm : S →+* R) :=
      Ideal.mem_map_of_mem (e.symm : S →+* R) (Ideal.mem_map_of_mem (e : R →+* S) hx)
    rwa [RingEquiv.symm_apply_apply] at h

private lemma map_integralClosureIdeal_le (e : R ≃+* S) (I : Ideal R) :
    I.integralClosureIdeal.map (e : R →+* S) ≤ (I.map (e : R →+* S)).integralClosureIdeal := by
  rw [Ideal.map_le_iff_le_comap]
  intro x hx
  rw [Ideal.mem_comap, mem_integralClosureIdeal_iff]
  rw [mem_integralClosureIdeal_iff] at hx
  obtain ⟨P, hPmonic, hPeval⟩ := hx
  let pe : R[X] ≃+* S[X] := Polynomial.mapEquiv e
  have hpe_mem : ∀ f : reesAlgebra I, pe f.val ∈ reesAlgebra (I.map (e : R →+* S)) := fun f n ↦ by
    change (Polynomial.map e.toRingHom f.val).coeff n ∈ (I.map (e : R →+* S)) ^ n
    rw [Polynomial.coeff_map, ← Ideal.map_pow]
    exact Ideal.mem_map_of_mem (e : R →+* S) (f.property n)
  let ψ : reesAlgebra I →+* reesAlgebra (I.map (e : R →+* S)) :=
    { toFun := fun f ↦ ⟨pe f.val, hpe_mem f⟩
      map_one' := Subtype.ext pe.map_one
      map_mul' := fun f g ↦ Subtype.ext (pe.map_mul f.val g.val)
      map_zero' := Subtype.ext pe.map_zero
      map_add' := fun f g ↦ Subtype.ext (pe.map_add f.val g.val) }
  refine ⟨P.map ψ, hPmonic.map ψ, ?_⟩
  have hcomm : (algebraMap (reesAlgebra (I.map (e : R →+* S))) S[X]).comp ψ =
      pe.toRingHom.comp (algebraMap (reesAlgebra I) R[X]) := by ext; rfl
  have hmon : Polynomial.monomial 1 ((e : R →+* S) x) = pe.toRingHom (Polynomial.monomial 1 x) := by
    change Polynomial.monomial 1 (e x) = Polynomial.map e.toRingHom (Polynomial.monomial 1 x)
    rw [Polynomial.map_monomial]; rfl
  rw [Polynomial.eval₂_map, hcomm, hmon, ← Polynomial.hom_eval₂, hPeval, map_zero]

/-- Ring equivalences commute with `Ideal.integralClosureIdeal`. -/
theorem integralClosureIdeal_map (e : R ≃+* S) (I : Ideal R) :
    (I.map (e : R →+* S)).integralClosureIdeal = I.integralClosureIdeal.map (e : R →+* S) := by
  refine le_antisymm ?_ (map_integralClosureIdeal_le e I)
  have h := map_integralClosureIdeal_le e.symm (I.map (e : R →+* S))
  rw [map_symm_map_ideal e I] at h
  calc
    (I.map (e : R →+* S)).integralClosureIdeal =
        ((I.map (e : R →+* S)).integralClosureIdeal.map (e.symm : S →+* R)).map
          (e : R →+* S) :=
      (map_symm_map_ideal e.symm (I.map (e : R →+* S)).integralClosureIdeal).symm
    _ ≤ I.integralClosureIdeal.map (e : R →+* S) := Ideal.map_mono h

/-- Transport of `Ideal.IsIntegrallyClosedIdeal` across a ring equivalence `e : R ≃+* S`. -/
theorem isIntegrallyClosedIdeal_map_iff (e : R ≃+* S) (I : Ideal R) :
    (I.map (e : R →+* S)).IsIntegrallyClosedIdeal ↔ I.IsIntegrallyClosedIdeal := by
  rw [isIntegrallyClosedIdeal_iff, isIntegrallyClosedIdeal_iff, integralClosureIdeal_map]
  refine ⟨fun h ↦ ?_, fun h ↦ congr_arg (Ideal.map (e : R →+* S)) h⟩
  calc
    I.integralClosureIdeal = (I.integralClosureIdeal.map (e : R →+* S)).map (e.symm : S →+* R) :=
      (map_symm_map_ideal e I.integralClosureIdeal).symm
    _ = (I.map (e : R →+* S)).map (e.symm : S →+* R) :=
      congr_arg (Ideal.map (e.symm : S →+* R)) h
    _ = I := map_symm_map_ideal e I

end RingEquivTransport

/-! ### Rees subalgebra over `reesAlgebra I` and universal power containment -/

section ReesSubalgebraAndPowerContainment

variable {R : Type*} [CommRing R]

/-- The filtered Rees subalgebra `{f : R[X] | ∀ i, f.coeff i ∈ F i}` of a multiplicative ideal
filtration `F : ℕ → Ideal R` with `I ≤ F 1`, viewed as a `Subalgebra (reesAlgebra I) R[X]`. -/
noncomputable def reesSubalgebraOver (F : ℕ → Ideal R) [IsMulFiltration F] {I : Ideal R}
    (hI : I ≤ F 1) : Subalgebra (reesAlgebra I) R[X] where
  carrier := {f : R[X] | ∀ i : ℕ, f.coeff i ∈ F i}
  mul_mem' {f g} hf hg :=
    TauCeti.mem_coeffSubalgebra_iff.mp
      ((TauCeti.coeffSubalgebra F).mul_mem
        (TauCeti.mem_coeffSubalgebra_iff.mpr hf)
        (TauCeti.mem_coeffSubalgebra_iff.mpr hg))
  add_mem' {f g} hf hg i := by
    rw [Polynomial.coeff_add]
    exact (F i).add_mem (hf i) (hg i)
  algebraMap_mem' r i := IsMulFiltration.pow_le hI i (r.property i)

/-- Definitional unfolding of `Ideal.reesSubalgebraOver`. -/
lemma reesSubalgebraOver_def (F : ℕ → Ideal R) [IsMulFiltration F] {I : Ideal R} (hI : I ≤ F 1) :
    reesSubalgebraOver F hI =
      { carrier := {f : R[X] | ∀ i : ℕ, f.coeff i ∈ F i}
        mul_mem' := fun {f g} hf hg ↦
          TauCeti.mem_coeffSubalgebra_iff.mp
            ((TauCeti.coeffSubalgebra F).mul_mem
              (TauCeti.mem_coeffSubalgebra_iff.mpr hf)
              (TauCeti.mem_coeffSubalgebra_iff.mpr hg))
        add_mem' := fun {f g} hf hg i ↦ by
          rw [Polynomial.coeff_add]
          exact (F i).add_mem (hf i) (hg i)
        algebraMap_mem' := fun r i ↦ IsMulFiltration.pow_le hI i (r.property i) } := (rfl)

/-- Membership characterization of `Ideal.reesSubalgebraOver`. -/
@[grind =]
lemma mem_reesSubalgebraOver_iff (F : ℕ → Ideal R) [IsMulFiltration F] {I : Ideal R}
    (hI : I ≤ F 1) (f : R[X]) :
    f ∈ reesSubalgebraOver F hI ↔ ∀ i : ℕ, f.coeff i ∈ F i := Iff.rfl

/-- Restricting scalars of `Ideal.reesSubalgebraOver F hI` to `R` recovers
`TauCeti.coeffSubalgebra F`. -/
theorem reesSubalgebraOver_restrictScalars (F : ℕ → Ideal R) [IsMulFiltration F] {I : Ideal R}
    (hI : I ≤ F 1) :
    (reesSubalgebraOver F hI).restrictScalars R = TauCeti.coeffSubalgebra F := by
  ext f
  rw [Subalgebra.mem_restrictScalars, mem_reesSubalgebraOver_iff, TauCeti.mem_coeffSubalgebra_iff]

/-- A monomial `Polynomial.monomial n r` belongs to `Ideal.reesSubalgebraOver F hI` if and only if
`r ∈ F n`. -/
theorem monomial_mem_reesSubalgebraOver_iff (F : ℕ → Ideal R) [IsMulFiltration F] {I : Ideal R}
    (hI : I ≤ F 1) (n : ℕ) (r : R) :
    Polynomial.monomial n r ∈ reesSubalgebraOver F hI ↔ r ∈ F n := by
  rw [← Subalgebra.mem_restrictScalars R, reesSubalgebraOver_restrictScalars,
    TauCeti.monomial_mem_coeffSubalgebra_iff]

private lemma coeff_equivPolynomialSelf_symm (f : R[X]) (i : ℕ) :
    (PolynomialModule.equivPolynomialSelf.symm f).coeff i = f.coeff i := by
  simp [PolynomialModule.equivPolynomialSelf]

private lemma toSubmodule_reesSubalgebraOver_eq (F : ℕ → Ideal R) [IsMulFiltration F] {I : Ideal R}
    (hI : I ≤ F 1) :
    (reesSubalgebraOver F hI).toSubmodule =
      (IsMulFiltration.toFiltration F hI).submodule.map
        (PolynomialModule.equivPolynomialSelf.restrictScalars (reesAlgebra I)).toLinearMap := by
  ext f
  rw [Subalgebra.mem_toSubmodule, mem_reesSubalgebraOver_iff, Submodule.mem_map]
  refine ⟨fun hf ↦ ⟨PolynomialModule.equivPolynomialSelf.symm f, fun i ↦ ?_, by simp⟩, ?_⟩
  · rw [toFiltration_N, coeff_equivPolynomialSelf_symm]
    exact hf i
  · rintro ⟨g, hg, rfl⟩ i
    have hgi := hg i
    rw [toFiltration_N] at hgi
    rwa [LinearEquiv.coe_toLinearMap, LinearEquiv.restrictScalars_apply,
      ← coeff_equivPolynomialSelf_symm (PolynomialModule.equivPolynomialSelf g) i,
      LinearEquiv.symm_apply_apply]

/-- For an `I`-stable multiplicative filtration `F` whose levels `F i` are finitely generated over
`R`, `Ideal.reesSubalgebraOver F` is finitely generated as a module over `reesAlgebra I`. -/
theorem IsStableMulFiltration.fg_reesSubalgebraOver {I : Ideal R} {F : ℕ → Ideal R}
    [hF : IsStableMulFiltration I F] (hFG : ∀ i : ℕ, (F i).FG) :
    (reesSubalgebraOver F hF.le_one).toSubmodule.FG := by
  rw [toSubmodule_reesSubalgebraOver_eq F hF.le_one]
  have hFG' : ∀ i : ℕ, ((IsMulFiltration.toFiltration F hF.le_one).N i).FG := fun i ↦ by
    rw [toFiltration_N]
    exact hFG i
  exact (((IsMulFiltration.toFiltration F hF.le_one).isGood_iff_isExhaustive_and_submodule_fg
    hFG').mp hF.isGood_toFiltration).2.map _

/-- For an `I`-stable multiplicative filtration `F` with finitely generated levels `F i`, every
element of `Ideal.reesSubalgebraOver F` is integral over `reesAlgebra I`. -/
theorem IsStableMulFiltration.reesSubalgebraOver_le_integralClosure {I : Ideal R}
    {F : ℕ → Ideal R} [hF : IsStableMulFiltration I F] (hFG : ∀ i : ℕ, (F i).FG) :
    reesSubalgebraOver F hF.le_one ≤ integralClosure (reesAlgebra I) R[X] :=
  fun f hf ↦
    IsIntegral.of_mem_of_fg (reesSubalgebraOver F hF.le_one) (hF.fg_reesSubalgebraOver hFG) f hf

/-- For an `I`-stable multiplicative filtration `F` with finitely generated levels `F i`, one has
`F 1 ≤ I.integralClosureIdeal`. -/
theorem IsStableMulFiltration.one_le_integralClosureIdeal_of_fg {I : Ideal R} {F : ℕ → Ideal R}
    [hF : IsStableMulFiltration I F] (hFG : ∀ i : ℕ, (F i).FG) :
    F 1 ≤ I.integralClosureIdeal := fun x hx ↦
  hF.reesSubalgebraOver_le_integralClosure hFG
    ((monomial_mem_reesSubalgebraOver_iff F hF.le_one 1 x).mpr hx)

/-- Universal power containment: for an `I`-stable multiplicative filtration `F` with finitely
generated levels `F i`, `F n ≤ (I ^ n).integralClosureIdeal` holds for all `n : ℕ`. -/
theorem IsStableMulFiltration.le_integralClosureIdeal_pow_of_fg {I : Ideal R} {F : ℕ → Ideal R}
    [hF : IsStableMulFiltration I F] (hFG : ∀ i : ℕ, (F i).FG) (n : ℕ) :
    F n ≤ (I ^ n).integralClosureIdeal := by
  rcases Nat.eq_zero_or_pos n with rfl | hn
  · rw [IsMulFiltration.zero_eq_top (F := F), pow_zero, Ideal.one_eq_top, integralClosureIdeal_top]
  · have hV : IsStableMulFiltration (I ^ n) (veroneseFiltration F n) := hF.veronese hn
    have hFGV : ∀ i : ℕ, (veroneseFiltration F n i).FG := fun i ↦ by
      rw [veroneseFiltration_apply]
      exact hFG (i * n)
    have h1 := IsStableMulFiltration.one_le_integralClosureIdeal_of_fg
      (I := I ^ n) (F := veroneseFiltration F n) hFGV
    rwa [veroneseFiltration_apply, one_mul] at h1

/-- Over a Noetherian ring `R`, every `I`-stable multiplicative filtration `F` satisfies
`F n ≤ (I ^ n).integralClosureIdeal` for all `n : ℕ`. -/
theorem IsStableMulFiltration.le_integralClosureIdeal_pow [IsNoetherianRing R] {I : Ideal R}
    {F : ℕ → Ideal R} [IsStableMulFiltration I F] (n : ℕ) :
    F n ≤ (I ^ n).integralClosureIdeal :=
  IsStableMulFiltration.le_integralClosureIdeal_pow_of_fg
    (fun i ↦ IsNoetherian.noetherian (F i)) n

end ReesSubalgebraAndPowerContainment

/-! ### Normal ideals, asymptotically normal ideals, and asymptotic integral closure -/

section NormalAndAsymptoticallyNormalIdeals

variable {R : Type*} [CommRing R]

/-- Predicate that every positive power `I ^ n` (`n ≥ 1`) of `I : Ideal R` is integrally closed. -/
class IsNormalIdeal (I : Ideal R) : Prop where
  /-- Every positive power `I ^ n` (`n ≥ 1`) is integrally closed. -/
  pow_isIntegrallyClosedIdeal : ∀ n ≥ 1, (I ^ n).IsIntegrallyClosedIdeal

/-- Unfolding characterization of `Ideal.IsNormalIdeal`. -/
@[grind =]
lemma isNormalIdeal_iff (I : Ideal R) :
    I.IsNormalIdeal ↔ ∀ n ≥ 1, (I ^ n).IsIntegrallyClosedIdeal :=
  ⟨fun h ↦ h.pow_isIntegrallyClosedIdeal, fun h ↦ ⟨h⟩⟩

/-- Every normal ideal is integrally closed. -/
theorem IsNormalIdeal.isIntegrallyClosedIdeal {I : Ideal R} [hI : I.IsNormalIdeal] :
    I.IsIntegrallyClosedIdeal := by
  simpa only [pow_one] using hI.pow_isIntegrallyClosedIdeal 1 le_rfl

/-- The unit ideal `⊤ : Ideal R` is a normal ideal. -/
instance instIsNormalIdealTop : (⊤ : Ideal R).IsNormalIdeal where
  pow_isIntegrallyClosedIdeal n _ := by
    rw [← Ideal.one_eq_top, one_pow, Ideal.one_eq_top]
    exact inferInstance

/-- Every power `I ^ c` (`c : ℕ`) of a normal ideal `I : Ideal R` is a normal ideal. -/
theorem IsNormalIdeal.pow {I : Ideal R} [hI : I.IsNormalIdeal] (c : ℕ) :
    (I ^ c).IsNormalIdeal where
  pow_isIntegrallyClosedIdeal n hn := by
    rcases Nat.eq_zero_or_pos c with rfl | hc
    · rw [pow_zero, one_pow, Ideal.one_eq_top]
      exact inferInstance
    · rw [← pow_mul]
      exact hI.pow_isIntegrallyClosedIdeal (c * n) (Nat.mul_pos hc hn)

/-- Predicate that `I ^ n` is integrally closed for all sufficiently large `n : ℕ`. -/
class IsAsymptoticallyNormal (I : Ideal R) : Prop where
  /-- Eventual integral closedness of powers `I ^ n` for `n ≥ n₀`. -/
  exists_pow_isIntegrallyClosedIdeal : ∃ n₀ : ℕ, ∀ n ≥ n₀, (I ^ n).IsIntegrallyClosedIdeal

/-- Unfolding characterization of `Ideal.IsAsymptoticallyNormal`. -/
@[grind =]
lemma isAsymptoticallyNormal_iff (I : Ideal R) :
    I.IsAsymptoticallyNormal ↔ ∃ n₀ : ℕ, ∀ n ≥ n₀, (I ^ n).IsIntegrallyClosedIdeal :=
  ⟨fun h ↦ h.exists_pow_isIntegrallyClosedIdeal, fun h ↦ ⟨h⟩⟩

/-- Every normal ideal is asymptotically normal (with threshold `n₀ = 1`). -/
theorem IsNormalIdeal.isAsymptoticallyNormal {I : Ideal R} [hI : I.IsNormalIdeal] :
    I.IsAsymptoticallyNormal :=
  ⟨⟨1, hI.pow_isIntegrallyClosedIdeal⟩⟩

/-- The unit ideal `⊤ : Ideal R` is asymptotically normal. -/
instance instIsAsymptoticallyNormalTop : (⊤ : Ideal R).IsAsymptoticallyNormal :=
  IsNormalIdeal.isAsymptoticallyNormal

/-- Every positive power `I ^ c` (`0 < c`) of an asymptotically normal ideal `I` is asymptotically
normal. -/
theorem IsAsymptoticallyNormal.pow {I : Ideal R} [hI : I.IsAsymptoticallyNormal] {c : ℕ}
    (hc : 0 < c) : (I ^ c).IsAsymptoticallyNormal := by
  obtain ⟨n₀, hn₀⟩ := hI.exists_pow_isIntegrallyClosedIdeal
  refine ⟨⟨n₀, fun n hn ↦ ?_⟩⟩
  rw [← pow_mul]
  exact hn₀ (c * n) (le_trans hn (Nat.le_mul_of_pos_left n hc))

/-- Over an integrally closed integral domain `R`, every principal ideal `Ideal.span {a}` is
integrally closed. -/
theorem isIntegrallyClosedIdeal_span_singleton [IsDomain R] [IsIntegrallyClosed R] (a : R) :
    (Ideal.span {a}).IsIntegrallyClosedIdeal := by
  rcases eq_or_ne a 0 with rfl | ha
  · rw [Ideal.span_singleton_zero]
    exact isIntegrallyClosedIdeal_bot_iff.mpr inferInstance
  · rw [isIntegrallyClosedIdeal_iff_le]
    intro x hx
    obtain ⟨P, hPmonic, hPeval⟩ := (mem_integralClosureIdeal_iff (Ideal.span {a}) x).mp hx
    let m := P.natDegree
    have hsum := eval₂_reesAlgebra_monomial_one_coeff_natDegree (Ideal.span {a}) hPmonic hPeval
    choose r hr using fun i : ℕ ↦ Ideal.mem_span_singleton.mp
      (Ideal.span_singleton_pow a (m - i) ▸ (P.coeff i).property (m - i))
    let K := FractionRing R
    have haK : algebraMap R K a ≠ 0 :=
      (map_ne_zero_iff (algebraMap R K) (IsFractionRing.injective R K)).mpr ha
    have hint : IsIntegral R (algebraMap R K x / algebraMap R K a) := by
      refine ⟨X ^ m + ∑ i : Fin m, C (r i) * X ^ (i : ℕ),
        Polynomial.monic_X_pow_add (Polynomial.degree_sum_fin_lt _), ?_⟩
      have hfinsum := Fin.sum_univ_eq_sum_range
        (fun k ↦ Polynomial.eval₂ (algebraMap R K) (algebraMap R K x / algebraMap R K a)
          (C (r k) * X ^ k)) m
      rw [Polynomial.eval₂_add, Polynomial.eval₂_X_pow, Polynomial.eval₂_finsetSum, hfinsum]
      have hmap := congr_arg (algebraMap R K) hsum
      rw [map_zero, map_add, map_pow, map_sum] at hmap
      have hdiv : ((algebraMap R K x / algebraMap R K a) ^ m +
          ∑ i ∈ Finset.range m, Polynomial.eval₂ (algebraMap R K)
            (algebraMap R K x / algebraMap R K a) (C (r i) * X ^ i)) * (algebraMap R K a) ^ m =
          0 := by
        rw [add_mul, div_pow, div_mul_cancel₀ _ (pow_ne_zero m haK), Finset.sum_mul, add_comm,
          ← hmap]
        congr 1
        refine Finset.sum_congr rfl fun i hi ↦ ?_
        have hapow : (algebraMap R K a) ^ m =
            (algebraMap R K a) ^ (m - i) * (algebraMap R K a) ^ i := by
          rw [← pow_add, Nat.sub_add_cancel (Finset.mem_range.mp hi).le]
        calc
          Polynomial.eval₂ (algebraMap R K) (algebraMap R K x / algebraMap R K a)
              (C (r i) * X ^ i) * (algebraMap R K a) ^ m =
              algebraMap R K (r i) *
                ((algebraMap R K x) ^ i / (algebraMap R K a) ^ i * (algebraMap R K a) ^ i) *
                (algebraMap R K a) ^ (m - i) := by
            rw [Polynomial.eval₂_mul, Polynomial.eval₂_C, Polynomial.eval₂_X_pow, div_pow, hapow]
            ring
          _ = algebraMap R K (((P.coeff i : R[X]).coeff (m - i)) * x ^ i) := by
            rw [div_mul_cancel₀ _ (pow_ne_zero i haK), hr i, map_mul, map_mul, map_pow, map_pow]
            ring
      exact (mul_eq_zero.mp hdiv).resolve_right (pow_ne_zero m haK)
    obtain ⟨y, hy⟩ := IsIntegrallyClosed.isIntegral_iff.mp hint
    rw [eq_div_iff haK, ← map_mul] at hy
    exact Ideal.mem_span_singleton.mpr ⟨y, by rw [mul_comm, IsFractionRing.injective R K hy.symm]⟩

/-- Over an integrally closed integral domain `R`, every principal ideal `Ideal.span {a}` is a
normal ideal. -/
theorem isNormalIdeal_span_singleton [IsDomain R] [IsIntegrallyClosed R] (a : R) :
    (Ideal.span {a}).IsNormalIdeal where
  pow_isIntegrallyClosedIdeal n _ := by
    rw [Ideal.span_singleton_pow]
    exact isIntegrallyClosedIdeal_span_singleton (a ^ n)

/-- Over an integrally closed integral domain `R`, every principal ideal `Ideal.span {a}` is
asymptotically normal. -/
theorem isAsymptoticallyNormal_span_singleton [IsDomain R] [IsIntegrallyClosed R] (a : R) :
    (Ideal.span {a}).IsAsymptoticallyNormal :=
  have := isNormalIdeal_span_singleton a
  IsNormalIdeal.isAsymptoticallyNormal

/-- Predicate that `F : ℕ → Ideal R` is an `I`-stable multiplicative filtration satisfying
`F n = (I ^ n).integralClosureIdeal` for all sufficiently large `n`. -/
class IsAsymptoticIntegralClosure (I : Ideal R) (F : ℕ → Ideal R) : Prop
    extends IsStableMulFiltration I F where
  /-- Eventual equality `F n = (I ^ n).integralClosureIdeal` for all `n ≥ n₀`. -/
  exists_eq_integralClosureIdeal_pow :
    ∃ n₀ : ℕ, ∀ n ≥ n₀, F n = (I ^ n).integralClosureIdeal

/-- Unfolding characterization of `Ideal.IsAsymptoticIntegralClosure`. -/
@[grind =]
lemma isAsymptoticIntegralClosure_iff (I : Ideal R) (F : ℕ → Ideal R) :
    IsAsymptoticIntegralClosure I F ↔
      IsStableMulFiltration I F ∧
        ∃ n₀ : ℕ, ∀ n ≥ n₀, F n = (I ^ n).integralClosureIdeal :=
  ⟨fun h ↦ ⟨h.toIsStableMulFiltration, h.exists_eq_integralClosureIdeal_pow⟩,
    fun ⟨hF, hex⟩ ↦
      { toIsStableMulFiltration := hF, exists_eq_integralClosureIdeal_pow := hex }⟩

/-- The `I`-adic filtration `fun n ↦ I ^ n` is an asymptotic integral closure filtration for `I` if
and only if `I` is asymptotically normal. -/
theorem isAsymptoticIntegralClosure_pow_iff (I : Ideal R) :
    IsAsymptoticIntegralClosure I (fun n ↦ I ^ n) ↔ I.IsAsymptoticallyNormal := by
  rw [isAsymptoticIntegralClosure_iff, isAsymptoticallyNormal_iff]
  refine ⟨fun ⟨_, n₀, hn₀⟩ ↦ ⟨n₀, fun n hn ↦ ⟨(hn₀ n hn).symm⟩⟩,
    fun ⟨n₀, hn₀⟩ ↦ ⟨inferInstance, n₀, fun n hn ↦ (hn₀ n hn).integralClosureIdeal_eq.symm⟩⟩

/-- For `[IsAsymptoticIntegralClosure I F]` and `0 < c`, the Veronese subfiltration
`veroneseFiltration F c` is an asymptotic integral closure filtration for `I ^ c`. -/
theorem IsAsymptoticIntegralClosure.veronese {I : Ideal R} {F : ℕ → Ideal R}
    [hF : IsAsymptoticIntegralClosure I F] {c : ℕ} (hc : 0 < c) :
    IsAsymptoticIntegralClosure (I ^ c) (veroneseFiltration F c) := by
  obtain ⟨n₀, hn₀⟩ := hF.exists_eq_integralClosureIdeal_pow
  refine { toIsStableMulFiltration := hF.toIsStableMulFiltration.veronese hc
           exists_eq_integralClosureIdeal_pow := ⟨n₀, fun n hn ↦ ?_⟩ }
  rw [veroneseFiltration_apply, hn₀ (n * c) (le_trans hn (Nat.le_mul_of_pos_right n hc)),
    mul_comm, pow_mul]

/-- If `F` is an asymptotic integral closure filtration for `I` and Veronese-adic at `c > 0`, then
`F c` is asymptotically normal. -/
theorem IsAsymptoticIntegralClosure.isAsymptoticallyNormal_of_isVeroneseAdic {I : Ideal R}
    {F : ℕ → Ideal R} [hF : IsAsymptoticIntegralClosure I F] {c : ℕ} (hc : 0 < c)
    (hadic : IsVeroneseAdic F c) :
    (F c).IsAsymptoticallyNormal := by
  obtain ⟨n₀, hn₀⟩ := hF.exists_eq_integralClosureIdeal_pow
  refine ⟨⟨n₀, fun n hn ↦ ?_⟩⟩
  have hnc : n₀ ≤ n * c := le_trans hn (Nat.le_mul_of_pos_right n hc)
  rw [← (isVeroneseAdic_iff F c).mp hadic n, hn₀ (n * c) hnc]
  exact isIntegrallyClosedIdeal_integralClosureIdeal (I ^ (n * c))

end NormalAndAsymptoticallyNormalIdeals

section NormalRingEquivTransport

variable {R S : Type*} [CommRing R] [CommRing S]

/-- Transport of `Ideal.IsNormalIdeal` across a ring equivalence `e : R ≃+* S`. -/
theorem isNormalIdeal_map_iff (e : R ≃+* S) (I : Ideal R) :
    (I.map (e : R →+* S)).IsNormalIdeal ↔ I.IsNormalIdeal := by
  rw [isNormalIdeal_iff, isNormalIdeal_iff]
  refine forall₂_congr fun n _ ↦ ?_
  rw [← Ideal.map_pow, isIntegrallyClosedIdeal_map_iff]

/-- Transport of `Ideal.IsAsymptoticallyNormal` across a ring equivalence `e : R ≃+* S`. -/
theorem isAsymptoticallyNormal_map_iff (e : R ≃+* S) (I : Ideal R) :
    (I.map (e : R →+* S)).IsAsymptoticallyNormal ↔ I.IsAsymptoticallyNormal := by
  rw [isAsymptoticallyNormal_iff, isAsymptoticallyNormal_iff]
  refine exists_congr fun n₀ ↦ forall₂_congr fun n _ ↦ ?_
  rw [← Ideal.map_pow, isIntegrallyClosedIdeal_map_iff]

end NormalRingEquivTransport

/-! ### Separation witnesses over `ℤ` and `ZMod 4` -/

section SeparationWitnesses

/-- Over `ℤ`, the principal ideal `(2) = Ideal.span {(2 : ℤ)}` is nonzero. -/
theorem span_two_int_ne_bot : Ideal.span {(2 : ℤ)} ≠ ⊥ := by
  rw [ne_eq, Ideal.span_singleton_eq_bot]
  omega

/-- Over `ℤ`, the principal ideal `(2) = Ideal.span {(2 : ℤ)}` is a proper ideal. -/
theorem span_two_int_ne_top : Ideal.span {(2 : ℤ)} ≠ ⊤ :=
  (Ideal.isPrime_span_singleton_of_prime Int.prime_two).ne_top

/-- Over `ℤ`, the nonzero proper ideal `(2)` is integrally closed. -/
theorem isIntegrallyClosedIdeal_span_two_int :
    (Ideal.span {(2 : ℤ)}).IsIntegrallyClosedIdeal :=
  isIntegrallyClosedIdeal_span_singleton (2 : ℤ)

/-- Over `ℤ`, the nonzero proper ideal `(2)` is a normal ideal. -/
theorem isNormalIdeal_span_two_int : (Ideal.span {(2 : ℤ)}).IsNormalIdeal :=
  isNormalIdeal_span_singleton (2 : ℤ)

/-- Over `ℤ`, the nonzero proper ideal `(2)` is asymptotically normal. -/
theorem isAsymptoticallyNormal_span_two_int :
    (Ideal.span {(2 : ℤ)}).IsAsymptoticallyNormal :=
  isAsymptoticallyNormal_span_singleton (2 : ℤ)

/-- Over `ℤ`, the `(2)`-adic filtration `fun n ↦ (2) ^ n` is an asymptotic integral closure
filtration for `(2)`. -/
theorem isAsymptoticIntegralClosure_pow_span_two_int :
    IsAsymptoticIntegralClosure (Ideal.span {(2 : ℤ)})
      (fun n : ℕ ↦ (Ideal.span {(2 : ℤ)}) ^ n) :=
  (isAsymptoticIntegralClosure_pow_iff (Ideal.span {(2 : ℤ)})).mpr
    isAsymptoticallyNormal_span_two_int

/-- In `ZMod 4`, the nonzero nilpotent element `2` lies in
`(⊥ : Ideal (ZMod 4)).integralClosureIdeal`. -/
theorem two_mem_integralClosureIdeal_bot_zmod_four :
    (2 : ZMod 4) ∈ (⊥ : Ideal (ZMod 4)).integralClosureIdeal := by
  rw [integralClosureIdeal_bot, mem_nilradical]
  exact ⟨2, by decide⟩

/-- In `ZMod 4`, the zero ideal `⊥` is not integrally closed. -/
theorem not_isIntegrallyClosedIdeal_bot_zmod_four :
    ¬ (⊥ : Ideal (ZMod 4)).IsIntegrallyClosedIdeal := fun h ↦ by
  have hmem : (2 : ZMod 4) ∈ (⊥ : Ideal (ZMod 4)) :=
    h.integralClosureIdeal_eq ▸ two_mem_integralClosureIdeal_bot_zmod_four
  rw [Ideal.mem_bot] at hmem
  exact absurd hmem (by decide)

/-- In `ZMod 4`, the zero ideal `⊥` is not a normal ideal. -/
theorem not_isNormalIdeal_bot_zmod_four :
    ¬ (⊥ : Ideal (ZMod 4)).IsNormalIdeal := fun h ↦ by
  have h1 := h.pow_isIntegrallyClosedIdeal 1 le_rfl
  rw [pow_one] at h1
  exact not_isIntegrallyClosedIdeal_bot_zmod_four h1

/-- In `ZMod 4`, the zero ideal `⊥` is not asymptotically normal. -/
theorem not_isAsymptoticallyNormal_bot_zmod_four :
    ¬ (⊥ : Ideal (ZMod 4)).IsAsymptoticallyNormal := fun ⟨n₀, hn₀⟩ ↦ by
  have h := hn₀ (max n₀ 1) (le_max_left n₀ 1)
  rw [Ideal.bot_pow (by omega : max n₀ 1 ≠ 0)] at h
  exact not_isIntegrallyClosedIdeal_bot_zmod_four h

/-- In `ZMod 4`, the `⊥`-adic filtration `fun n ↦ ⊥ ^ n` is not an asymptotic integral closure
filtration for `⊥`. -/
theorem not_isAsymptoticIntegralClosure_pow_bot_zmod_four :
    ¬ IsAsymptoticIntegralClosure (⊥ : Ideal (ZMod 4))
      (fun n : ℕ ↦ (⊥ : Ideal (ZMod 4)) ^ n) :=
  mt (isAsymptoticIntegralClosure_pow_iff (⊥ : Ideal (ZMod 4))).mp
    not_isAsymptoticallyNormal_bot_zmod_four

end SeparationWitnesses

end Ideal
