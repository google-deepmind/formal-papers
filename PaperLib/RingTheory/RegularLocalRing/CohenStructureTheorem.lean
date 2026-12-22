/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The PaperLib contributors
-/
module

public import PaperLib.RingTheory.WittVector.CohenRing
public import Mathlib.Algebra.Module.SpanRank
public import Mathlib.Data.ZMod.Defs
public import Mathlib.RingTheory.Artinian.Ring
public import Mathlib.RingTheory.Localization.AtPrime.Basic
public import Mathlib.RingTheory.RegularLocalRing.Defs
public import Mathlib.RingTheory.ZMod.LocalRing

import PaperLib.Algebra.CharP.LocalRing
import PaperLib.RingTheory.RegularLocalRing.MinimalPresentation
import PaperLib.RingTheory.RegularLocalRing.PowerSeries
import Mathlib.RingTheory.AdicCompletion.RingHom
import Mathlib.RingTheory.HopkinsLevitzki
import TauCeti.Algebra.Module.SpanRank
import TauCeti.RingTheory.AdicCompletion.Nilpotent
import TauCeti.RingTheory.LocalRing.CoefficientField
import TauCeti.RingTheory.MvPowerSeries.Evaluation.Basic
import TauCeti.RingTheory.MvPowerSeries.Evaluation.IdealBounds
import TauCeti.RingTheory.RegularLocalRing.Basic

/-!
# Cohen's Structure Theorem for Complete and Artinian Local Rings

This module proves **Cohen's Structure Theorem** under standard Lean axioms across all
characteristics (equal
characteristic `0`, equal characteristic `p > 0`, and mixed characteristic `(0, p)`):

1. **Square-zero lifting from a Cohen ring**:
   `WittVector.exists_ringHom_cohenSubring_of_isAdicComplete`. Using a `p`-basis `B` of the residue
   field `k = ResidueField R` (`Field.exists_isPBasis`), the Witt Cohen subring
   `C = WittVector.cohenSubring p B` (`CharZero C`, `IsDiscreteValuationRing C`, `C ⧸ (p) ≃+* k`)
   lifts along every square-zero extension `π : A' →+* A` annihilated by `p`, via constructing a
   `k^p`-linear section of `qbar : (C ×_A A') ⧸ (p) →+* k` on the `p`-basis `B`. Passing to the
   inverse limit along `R ⧸ 𝔪^(n+1)` yields a lifted coefficient homomorphism `σ : C →+* R`
   modulo `maximalIdeal R`.
2. **Cohen's Structure Theorem**:
   `IsLocalRing.exists_surjective_isRegularLocalRing_of_isAdicComplete` and
   `IsLocalRing.exists_isRegularLocalRing_ringEquiv_of_isAdicComplete`.
   Every commutative local ring `(R : Type u, 𝔪)` that is `𝔪`-adically complete with finitely
   generated maximal ideal admits a regular local ring `T : Type u` and a surjective local ring
   homomorphism `π : T →+* R` (equivalently `R ≃+* T ⧸ b`) satisfying `ker π ≤ maximalIdeal T ^ 2`
   and `(maximalIdeal T).spanFinrank = (maximalIdeal R).spanFinrank`. In residue characteristic `0`
   this applies `TauCeti.exists_residueFieldSection` over `ℚ` and `MvPowerSeries`; in prime
   residue characteristic `p > 0` it applies
   `WittVector.exists_ringHom_cohenSubring_of_isAdicComplete` over
   `C = WittVector.cohenSubring p B`, `MvPowerSeries.isRegularLocalRing_of_finite`, and
   `IsRegularLocalRing.exists_minimalPresentation_of_surjective`.
3. **Artinian specialization and domain-authentic sharpness witnesses**:
   - `IsLocalRing.exists_surjective_isRegularLocalRing_of_isArtinianRing` and
     `IsLocalRing.exists_isRegularLocalRing_ringEquiv_of_isArtinianRing`: unconditional
     regular-local-ring presentations for every commutative Artinian local ring.
   - `IsLocalRing.cohenStructure_zmod_nine_witness`: positive mixed-characteristic witness on
     `ZMod (3 ^ 2)` (`Nontrivial`, admitting no field-algebra structure `[Field k] [Algebra k _]`,
     yet unconditionally presented by a regular local ring `T` with `ker π ≤ 𝔪_T ^ 2`).
   - `IsLocalRing.not_exists_ringHom_cohenSubring_localization_int_three` and
     `IsLocalRing.not_exists_surjective_isLocalRing_prod_rat`: sharpness witnesses showing that
     completeness cannot be dropped for Cohen-ring lifting (`ℤ_{(3)}` is countable while the Cohen
     ring has cardinality `3 ^ ℵ₀`), and locality cannot be dropped for Cohen presentations
     (`ℚ × ℚ` is Artinian but admits no surjection from any local ring).

## Main declarations

- `WittVector.cohenSubring_lift_sqZero`
- `WittVector.cohenSubring_lift_of_ker_sq_eq_bot`
- `WittVector.exists_ringHom_cohenSubring_of_isAdicComplete`
- `IsLocalRing.exists_surjective_isRegularLocalRing_of_isAdicComplete`
- `IsLocalRing.exists_isRegularLocalRing_ringEquiv_of_isAdicComplete`
- `IsLocalRing.exists_surjective_isRegularLocalRing_of_isArtinianRing`
- `IsLocalRing.exists_isRegularLocalRing_ringEquiv_of_isArtinianRing`
- `IsLocalRing.cohenStructure_zmod_nine_witness`
- `IsLocalRing.not_exists_ringHom_cohenSubring_localization_int_three`
- `IsLocalRing.not_exists_surjective_isLocalRing_prod_rat`
-/

@[expose] public section

open Ideal IsLocalRing

namespace WittVector

section CohenLifting

universe u

/-- Construct a section `s : k →+* E` of a surjective homomorphism `qbar : E →+* k` onto a field
`k` of prime characteristic `p` whose kernel has `x ^ 2 = 0` for all `x ∈ ker qbar` and where `E`
has characteristic `p`. -/
private theorem exists_section_of_sqZero_charP {p : ℕ} [hp : Fact p.Prime] {k : Type u} [Field k]
    [CharP k p] {B : Set k} (hB : PaperLib.Field.IsPBasis k p B)
    {E : Type*} [CommRing E] [CharP E p]
    (qbar : E →+* k) (hqbar_surj : Function.Surjective qbar)
    (hker_sq : ∀ e ∈ RingHom.ker qbar, e ^ 2 = 0) :
    ∃ s : k →+* E, qbar.comp s = RingHom.id k := by
  classical
  have : ExpChar k p := ExpChar.prime hp.out
  have hker_pow : ∀ e ∈ RingHom.ker qbar, e ^ p = 0 := fun e he ↦ by
    obtain ⟨m, hm⟩ := Nat.exists_eq_add_of_le hp.out.two_le
    rw [hm, pow_add, hker_sq e he, zero_mul]
  have hpow_eq : ∀ {e₁ e₂ : E}, qbar e₁ = qbar e₂ → e₁ ^ p = e₂ ^ p := by
    intro e₁ e₂ hqeq
    have hdiff : (e₁ - e₂) ^ p = 0 :=
      hker_pow (e₁ - e₂) (by rw [RingHom.mem_ker, map_sub, hqeq, sub_self])
    simpa only [sub_add_cancel, hdiff, zero_add] using add_pow_char (e₁ - e₂) e₂ p
  let gFun : k → E := fun a ↦ (hqbar_surj a).choose ^ p
  have hg_qbar : ∀ e : E, gFun (qbar e) = e ^ p := fun e ↦
    hpow_eq (hqbar_surj (qbar e)).choose_spec
  let g : k →+* E :=
    { toFun := gFun
      map_one' := by simpa only [map_one, one_pow] using hg_qbar 1
      map_mul' := fun a b ↦ by
        obtain ⟨e₁, rfl⟩ := hqbar_surj a
        obtain ⟨e₂, rfl⟩ := hqbar_surj b
        rw [← map_mul, hg_qbar, hg_qbar, hg_qbar, mul_pow]
      map_zero' := by simpa only [map_zero, zero_pow hp.out.ne_zero] using hg_qbar 0
      map_add' := fun a b ↦ by
        obtain ⟨e₁, rfl⟩ := hqbar_surj a
        obtain ⟨e₂, rfl⟩ := hqbar_surj b
        rw [← map_add, hg_qbar, hg_qbar, hg_qbar, add_pow_char] }
  have hqbar_g : ∀ a : k, qbar (g a) = a ^ p := fun a ↦ by
    change qbar ((hqbar_surj a).choose ^ p) = a ^ p
    rw [map_pow, (hqbar_surj a).choose_spec]
  let K₁ := Field.powSubfield k p 1
  let gPow : K₁ →+* E := g.comp (Field.powSubfieldEquiv k p 1).symm.toRingHom
  let _ : Algebra K₁ E := gPow.toAlgebra
  have halg_pow : ∀ (a : k) (ha : a ^ p ∈ K₁),
      algebraMap K₁ E ⟨a ^ p, ha⟩ = g a := fun a ha ↦ by
    have heq : (⟨a ^ p, ha⟩ : K₁) = Field.powSubfieldEquiv k p 1 a :=
      Subtype.ext (by simp [pow_one])
    change g ((Field.powSubfieldEquiv k p 1).symm ⟨a ^ p, ha⟩) = g a
    rw [heq, RingEquiv.symm_apply_apply]
  choose bLift hbLift using fun b : B ↦ hqbar_surj (b : k)
  let I₁ := {e : B →₀ ℕ // ∀ b, e b < p ^ 1}
  let bas : Module.Basis I₁ K₁ k := Field.IsPBasis.powBasis hB 1
  let mLift : I₁ → E := fun e ↦ e.val.prod fun b n ↦ bLift b ^ n
  let sLin : k →ₗ[K₁] E := bas.constr ℕ mLift
  have hsLin_basis : ∀ e : I₁, sLin (bas e) = mLift e := bas.constr_basis ℕ mLift
  have hmLift_mul : ∀ e₁ e₂ : I₁, sLin (bas e₁ * bas e₂) = mLift e₁ * mLift e₂ := by
    intro e₁ e₂
    let q : B →₀ ℕ := (e₁.val + e₂.val).mapRange (· / p) (Nat.zero_div p)
    let rem : B →₀ ℕ := (e₁.val + e₂.val).mapRange (· % p) (Nat.zero_mod p)
    let rem' : I₁ := ⟨rem, fun b ↦ by
      simpa only [rem, Finsupp.mapRange_apply, pow_one] using
        Nat.mod_lt ((e₁.val + e₂.val) b) hp.out.pos⟩
    let qk : k := q.prod fun b n ↦ (b : k) ^ n
    have hqk_pow : qk ^ p ∈ K₁ := by
      rw [Field.mem_powSubfield_iff, pow_one]
      exact ⟨qk, rfl⟩
    have hbas_mul : bas e₁ * bas e₂ = (⟨qk ^ p, hqk_pow⟩ : K₁) • bas rem' := by
      rw [Field.IsPBasis.powBasis_apply, Field.IsPBasis.powBasis_apply,
        Field.IsPBasis.powBasis_apply]
      rw [← Finsupp.prod_add_index' (fun _ ↦ pow_zero _) (fun _ _ _ ↦ pow_add _ _ _)]
      exact Field.finsuppProd_divMod_eq Subtype.val (e₁.val + e₂.val) p
    rw [hbas_mul, LinearMap.map_smul, hsLin_basis rem', Algebra.smul_def, halg_pow qk hqk_pow]
    have hg_qbar' : ∀ e : E, g (qbar e) = e ^ p := fun e ↦ hg_qbar e
    have hg_qk : g qk = (q.prod fun b n ↦ bLift b ^ n) ^ p := by
      dsimp only [qk, Finsupp.prod]
      rw [map_prod, ← Finset.prod_pow]
      refine Finset.prod_congr rfl fun b _ ↦ ?_
      rw [map_pow, ← hbLift b, hg_qbar' (bLift b), ← pow_mul, ← pow_mul, mul_comm p]
    rw [hg_qk]
    change (q.prod fun b n ↦ bLift b ^ n) ^ p * (rem.prod fun b n ↦ bLift b ^ n) =
      (e₁.val.prod fun b n ↦ bLift b ^ n) * (e₂.val.prod fun b n ↦ bLift b ^ n)
    rw [← Field.finsuppProd_divMod_eq bLift (e₁.val + e₂.val) p,
      Finsupp.prod_add_index' (fun _ ↦ pow_zero _) (fun _ _ _ ↦ pow_add _ _ _)]
  let mulLeftLin (z : k) : k →ₗ[K₁] k :=
    { toFun := fun y ↦ z * y
      map_add' := mul_add z
      map_smul' := fun c y ↦ by simp only [RingHom.id_apply, Algebra.smul_def, mul_left_comm] }
  let mulLeftLinE (w : E) : E →ₗ[K₁] E :=
    { toFun := fun y ↦ w * y
      map_add' := mul_add w
      map_smul' := fun c y ↦ by simp only [RingHom.id_apply, Algebra.smul_def, mul_left_comm] }
  have hsLin_basis_mul : ∀ (e₁ : I₁) (y : k), sLin (bas e₁ * y) = mLift e₁ * sLin y := fun e₁ ↦ by
    have hcomp : sLin.comp (mulLeftLin (bas e₁)) = (mulLeftLinE (mLift e₁)).comp sLin := by
      refine bas.ext fun e₂ ↦ ?_
      simp only [LinearMap.comp_apply, mulLeftLin, mulLeftLinE, LinearMap.coe_mk, AddHom.coe_mk,
        hsLin_basis e₂]
      exact hmLift_mul e₁ e₂
    exact fun y ↦ congrArg (fun f : k →ₗ[K₁] E ↦ f y) hcomp
  let mulRightLin (y : k) : k →ₗ[K₁] k :=
    { toFun := fun x ↦ x * y
      map_add' := fun x₁ x₂ ↦ add_mul x₁ x₂ y
      map_smul' := fun c x ↦ by simp only [RingHom.id_apply, Algebra.smul_def, mul_assoc] }
  let mulRightLinE (w : E) : E →ₗ[K₁] E :=
    { toFun := fun x ↦ x * w
      map_add' := fun x₁ x₂ ↦ add_mul x₁ x₂ w
      map_smul' := fun c x ↦ by simp only [RingHom.id_apply, Algebra.smul_def, mul_assoc] }
  have hsLin_mul : ∀ x y : k, sLin (x * y) = sLin x * sLin y := fun x y ↦ by
    have hcomp : sLin.comp (mulRightLin y) = (mulRightLinE (sLin y)).comp sLin := by
      refine bas.ext fun e₁ ↦ ?_
      simp only [LinearMap.comp_apply, mulRightLin, mulRightLinE, LinearMap.coe_mk, AddHom.coe_mk,
        hsLin_basis e₁]
      exact hsLin_basis_mul e₁ y
    exact congrArg (fun f : k →ₗ[K₁] E ↦ f x) hcomp
  let e₀ : I₁ := ⟨0, fun _ ↦ pow_pos hp.out.pos 1⟩
  have hsLin_one : sLin 1 = 1 := by
    have hbas0 : bas e₀ = 1 := by simp [bas, e₀, I₁, K₁]
    have hm0 : mLift e₀ = 1 := by simp [mLift, e₀]
    rw [← hbas0, hsLin_basis e₀, hm0]
  let s : k →+* E :=
    { toFun := sLin
      map_one' := hsLin_one
      map_mul' := hsLin_mul
      map_zero' := sLin.map_zero
      map_add' := sLin.map_add }
  let qbarLin : E →ₗ[K₁] k :=
    { toFun := qbar
      map_add' := map_add qbar
      map_smul' := fun c e ↦ by
        rw [RingHom.id_apply, Algebra.smul_def, Algebra.smul_def, map_mul]
        congr 1
        have hgp : algebraMap K₁ E c = g ((Field.powSubfieldEquiv k p 1).symm c) := rfl
        rw [hgp, hqbar_g]
        change ((Field.powSubfieldEquiv k p 1).symm c) ^ p = (c : k)
        simpa only [pow_one] using Field.powSubfieldEquiv_symm_pow 1 c }
  have hcomp_id : qbarLin.comp sLin = LinearMap.id := by
    refine bas.ext fun e ↦ ?_
    simp only [LinearMap.comp_apply, LinearMap.id_apply, qbarLin, LinearMap.coe_mk, AddHom.coe_mk,
      hsLin_basis e, mLift]
    rw [Field.IsPBasis.powBasis_apply]
    dsimp only [Finsupp.prod]
    rw [map_prod]
    exact Finset.prod_congr rfl fun b _ ↦ by rw [map_pow, hbLift b]
  refine ⟨s, RingHom.ext fun a ↦ congrArg (fun f : k →ₗ[K₁] k ↦ f a) hcomp_id⟩

/-- Square-zero lifting step along a surjective homomorphism `π : A' →+* A` whose kernel is
square-zero and annihilated by `p`: any homomorphism `f : cohenSubring p B →+* A` lifts to
`f' : cohenSubring p B →+* A'` satisfying `π.comp f' = f`. -/
theorem cohenSubring_lift_sqZero {p : ℕ} [hp : Fact p.Prime] {k : Type u} [Field k]
    [CharP k p] {B : Set k} (hB : PaperLib.Field.IsPBasis k p B)
    {A' A : Type*} [CommRing A'] [CommRing A]
    (π : A' →+* A) (hπ : Function.Surjective π)
    (hsq : ∀ x ∈ RingHom.ker π, ∀ y ∈ RingHom.ker π, x * y = 0)
    (hp_ker : ∀ x ∈ RingHom.ker π, (p : A') * x = 0)
    (f : cohenSubring p B →+* A) :
    ∃ f' : cohenSubring p B →+* A', π.comp f' = f := by
  classical
  have : ExpChar k p := ExpChar.prime hp.out
  let C := cohenSubring p B
  let _ : IsDiscreteValuationRing C := WittVector.isDiscreteValuationRing_cohenSubring hB
  let c_res : C →+* k := (WittVector.constantCoeff : WittVector p k →+* k).comp C.subtype
  have hc_res_surj : Function.Surjective c_res :=
    WittVector.constantCoeff_cohenSubring_surjective hB
  have hc_res_ker : ∀ c : C, c_res c = 0 ↔ (p : C) ∣ c := fun c ↦ by
    simpa only [c_res, RingHom.comp_apply, Subring.coe_subtype, constantCoeff_apply] using
      coeff_zero_eq_zero_iff_p_dvd_cohenSubring hB c
  let A'' : Subring (C × A') :=
    { carrier := {z : C × A' | f z.1 = π z.2}
      zero_mem' := by simp
      one_mem' := by simp
      add_mem' := fun hx hy ↦ by
        simp only [Set.mem_ofPred_eq, Prod.fst_add, Prod.snd_add, map_add]; rw [hx, hy]
      neg_mem' := fun hx ↦ by
        simp only [Set.mem_ofPred_eq, Prod.fst_neg, Prod.snd_neg, map_neg]; rw [hx]
      mul_mem' := fun hx hy ↦ by
        simp only [Set.mem_ofPred_eq, Prod.fst_mul, Prod.snd_mul, map_mul]; rw [hx, hy] }
  let q : A'' →+* C := (RingHom.fst C A').comp A''.subtype
  let snd' : A'' →+* A' := (RingHom.snd C A').comp A''.subtype
  have hq_surj : Function.Surjective q := fun c ↦ by
    obtain ⟨a', ha'⟩ := hπ (f c)
    exact ⟨⟨(c, a'), ha'.symm⟩, rfl⟩
  have hq_mem_ker : ∀ z : A'', z ∈ RingHom.ker q → snd' z ∈ RingHom.ker π := by
    intro z hz
    rw [RingHom.mem_ker] at hz ⊢
    change π z.val.2 = 0
    rw [← z.property]
    change f (q z) = 0
    rw [hz, map_zero]
  have hker_sq : ∀ x ∈ RingHom.ker q, ∀ y ∈ RingHom.ker q, x * y = 0 := fun x hx y hy ↦
    Subtype.ext <| Prod.ext
      (by change q x * q y = 0; rw [RingHom.mem_ker.mp hx, zero_mul])
      (hsq _ (hq_mem_ker x hx) _ (hq_mem_ker y hy))
  have hker_p : ∀ x ∈ RingHom.ker q, (p : A'') * x = 0 := fun x hx ↦
    Subtype.ext <| Prod.ext
      (by change (p : C) * q x = 0; rw [RingHom.mem_ker.mp hx, mul_zero])
      (hp_ker _ (hq_mem_ker x hx))
  have hker_inf : ∀ w : A'', w ∈ RingHom.ker q → w ∈ Ideal.span {(p : A'')} → w = 0 := by
    intro w hwk hwp
    obtain ⟨y, rfl⟩ := Ideal.mem_span_singleton.mp hwp
    have hqy : (p : C) * q y = 0 := by
      simpa only [RingHom.mem_ker, map_mul, map_natCast] using hwk
    have hpC : (p : C) ≠ 0 := Nat.cast_ne_zero.mpr hp.out.ne_zero
    have hy_ker : y ∈ RingHom.ker q := by
      rw [RingHom.mem_ker]
      exact mul_left_cancel₀ hpC (by rw [hqy, mul_zero])
    rw [hker_p y hy_ker]
  let pIdeal : Ideal A'' := Ideal.span {(p : A'')}
  let E := A'' ⧸ pIdeal
  let r : A'' →+* E := Ideal.Quotient.mk pIdeal
  have hpIdeal_le : pIdeal ≤ RingHom.ker (c_res.comp q) := by
    rw [Ideal.span_singleton_le_iff_mem, RingHom.mem_ker, RingHom.comp_apply, map_natCast]
    exact (hc_res_ker (p : C)).mpr dvd_rfl
  let qbar : E →+* k := Ideal.Quotient.lift pIdeal (c_res.comp q) hpIdeal_le
  have hqbar_mk : ∀ u : A'', qbar (r u) = c_res (q u) := fun _ ↦ rfl
  have hqbar_surj : Function.Surjective qbar := by
    intro a
    obtain ⟨c, rfl⟩ := hc_res_surj a
    obtain ⟨u, rfl⟩ := hq_surj c
    exact ⟨r u, rfl⟩
  have : CharP E p := ⟨fun n ↦ by
    constructor
    · intro hn
      have hnk : (n : k) = 0 := by simpa only [map_natCast, map_zero] using congrArg qbar hn
      exact (CharP.cast_eq_zero_iff k p n).mp hnk
    · rintro ⟨m, rfl⟩
      rw [Nat.cast_mul]
      have hp0 : (p : E) = 0 := by
        rw [← map_natCast r p, Ideal.Quotient.eq_zero_iff_mem]
        exact Ideal.mem_span_singleton_self (p : A'')
      rw [hp0, zero_mul]⟩
  have hker_lift : ∀ e ∈ RingHom.ker qbar, ∃ δ ∈ RingHom.ker q, r δ = e := by
    intro e he
    obtain ⟨u, rfl⟩ := Ideal.Quotient.mk_surjective e
    have hqu : c_res (q u) = 0 := by
      rw [← hqbar_mk u]
      exact RingHom.mem_ker.mp he
    obtain ⟨v, hv⟩ := (hc_res_ker (q u)).mp hqu
    obtain ⟨w, hw⟩ := hq_surj v
    refine ⟨u - (p : A'') * w, ?_, ?_⟩
    · rw [RingHom.mem_ker, map_sub, map_mul, map_natCast, hw, hv, sub_self]
    · rw [map_sub, map_mul, map_natCast]
      have hp0 : r (p : A'') = 0 :=
        Ideal.Quotient.eq_zero_iff_mem.mpr (Ideal.mem_span_singleton_self _)
      change r u - r (p : A'') * r w = r u
      rw [hp0, zero_mul, sub_zero]
  have hker_sq_E : ∀ e ∈ RingHom.ker qbar, e ^ 2 = 0 := by
    intro e he
    obtain ⟨δ, hδ, rfl⟩ := hker_lift e he
    rw [sq, ← map_mul, hker_sq δ hδ δ hδ, map_zero]
  obtain ⟨s, hs⟩ := exists_section_of_sqZero_charP hB qbar hqbar_surj hker_sq_E
  have hqbar_s : ∀ a : k, qbar (s a) = a := fun a ↦ congrArg (fun f : k →+* k ↦ f a) hs
  have hex : ∀ c : C, ∃! u : A'', q u = c ∧ r u = s (c_res c) := by
    intro c
    obtain ⟨u₀, hu₀⟩ := hq_surj c
    obtain ⟨u₁, hu₁⟩ := Ideal.Quotient.mk_surjective (s (c_res c))
    have hmem_qbar : r (u₁ - u₀) ∈ RingHom.ker qbar := by
      rw [RingHom.mem_ker, RingHom.map_sub r, RingHom.map_sub qbar]
      dsimp only [r]
      rw [hu₁, hqbar_s]
      change c_res c - qbar (r u₀) = 0
      rw [hqbar_mk u₀, hu₀, sub_self]
    obtain ⟨δ, hδ_ker, hδ_r⟩ := hker_lift _ hmem_qbar
    refine ⟨u₀ + δ, ⟨?_, ?_⟩, ?_⟩
    · rw [map_add, hu₀, RingHom.mem_ker.mp hδ_ker, add_zero]
    · rw [map_add, hδ_r, map_sub, add_sub_cancel, hu₁]
    · intro u' ⟨hu'q, hu'r⟩
      rw [← sub_eq_zero]
      refine hker_inf (u' - (u₀ + δ)) ?_ ?_
      · rw [RingHom.mem_ker, map_sub, map_add, hu'q, hu₀, RingHom.mem_ker.mp hδ_ker, add_zero,
          sub_self]
      · rw [← Ideal.Quotient.eq_zero_iff_mem]
        change r (u' - (u₀ + δ)) = 0
        rw [map_sub, hu'r, map_add, hδ_r, map_sub, add_sub_cancel, hu₁, sub_self]
  let uFun : C → A'' := fun c ↦ (hex c).exists.choose
  have hu_spec : ∀ c : C, q (uFun c) = c ∧ r (uFun c) = s (c_res c) :=
    fun c ↦ (hex c).exists.choose_spec
  have hu_eq : ∀ {c : C} {u : A''}, q u = c → r u = s (c_res c) → uFun c = u :=
    fun hq hr ↦ (hex _).unique (hu_spec _) ⟨hq, hr⟩
  let lift : C →+* A'' :=
    { toFun := uFun
      map_one' := hu_eq (map_one q) (by rw [map_one r, map_one c_res, map_one s])
      map_mul' := fun c₁ c₂ ↦ hu_eq
        (by rw [map_mul, (hu_spec c₁).1, (hu_spec c₂).1])
        (by rw [RingHom.map_mul r, (hu_spec c₁).2, (hu_spec c₂).2,
          RingHom.map_mul c_res, RingHom.map_mul s])
      map_zero' := hu_eq (map_zero q) (by rw [map_zero r, map_zero c_res, map_zero s])
      map_add' := fun c₁ c₂ ↦ hu_eq
        (by rw [map_add, (hu_spec c₁).1, (hu_spec c₂).1])
        (by rw [RingHom.map_add r, (hu_spec c₁).2, (hu_spec c₂).2,
          RingHom.map_add c_res, RingHom.map_add s]) }
  refine ⟨snd'.comp lift, RingHom.ext fun c ↦ ?_⟩
  change π ((lift c).val.2) = f c
  rw [← (lift c).property]
  exact congrArg f (hu_spec c).1

/-- Ideal-power formulation of square-zero lifting from a Witt Cohen subring: along any surjective
ring homomorphism `π : A' →+* A` with `RingHom.ker π ^ 2 = ⊥` and `p`-torsion kernel, every ring
homomorphism `f : cohenSubring p B →+* A` lifts to `f' : cohenSubring p B →+* A'` satisfying
`π.comp f' = f`. -/
theorem cohenSubring_lift_of_ker_sq_eq_bot {p : ℕ} [hp : Fact p.Prime] {k : Type u} [Field k]
    [CharP k p] {B : Set k} (hB : PaperLib.Field.IsPBasis k p B)
    {A' A : Type*} [CommRing A'] [CommRing A]
    (π : A' →+* A) (hπ : Function.Surjective π)
    (hsq : RingHom.ker π ^ 2 = ⊥)
    (hp_ker : ∀ x ∈ RingHom.ker π, (p : A') * x = 0)
    (f : cohenSubring p B →+* A) :
    ∃ f' : cohenSubring p B →+* A', π.comp f' = f := by
  refine cohenSubring_lift_sqZero hB π hπ (fun x hx y hy ↦ ?_) hp_ker f
  have hmem : x * y ∈ (⊥ : Ideal A') := hsq ▸ sq (RingHom.ker π) ▸ Ideal.mul_mem_mul hx hy
  exact Ideal.mem_bot.mp hmem

/-- **Cohen lifting theorem for Witt Cohen rings**: let `(R, 𝔪)` be a commutative local ring whose
residue field `k = IsLocalRing.ResidueField R` has prime characteristic `p > 0`, let `B : Set k` be
a `p`-basis of `k`, and assume `R` is `𝔪`-adically complete (`IsAdicComplete (maximalIdeal R) R`).
Then there exists a ring homomorphism `σ : cohenSubring p B →+* R` lifting the canonical residue
map `c ↦ c.1.coeff 0 : cohenSubring p B →+* k` along `IsLocalRing.residue R`. -/
theorem exists_ringHom_cohenSubring_of_isAdicComplete
    {p : ℕ} [hp : Fact p.Prime] {R : Type u} [CommRing R] [IsLocalRing R]
    [IsAdicComplete (maximalIdeal R) R] [CharP (ResidueField R) p]
    {B : Set (ResidueField R)} (hB : PaperLib.Field.IsPBasis (ResidueField R) p B) :
    ∃ σ : cohenSubring p B →+* R,
      (IsLocalRing.residue R).comp σ =
        (constantCoeff : WittVector p (ResidueField R) →+* ResidueField R).comp
          (cohenSubring p B).subtype ∧
      Function.Surjective ((IsLocalRing.residue R).comp σ) := by
  classical
  have : ExpChar (ResidueField R) p := ExpChar.prime hp.out
  let C := cohenSubring p B
  let c_res : C →+* ResidueField R :=
    (constantCoeff : WittVector p (ResidueField R) →+* ResidueField R).comp C.subtype
  let q1 : (R ⧸ maximalIdeal R ^ 1) ≃+* ResidueField R :=
    Ideal.quotEquivOfEq (pow_one (maximalIdeal R))
  let f0 : C →+* (R ⧸ maximalIdeal R ^ 1) := q1.symm.toRingHom.comp c_res
  have hp_mem : (p : R) ∈ maximalIdeal R := by
    rw [← IsLocalRing.ker_residue, RingHom.mem_ker, map_natCast, CharP.cast_eq_zero]
  have hstep : ∀ (n : ℕ) (fn : C →+* (R ⧸ maximalIdeal R ^ (n + 1))),
      ∃ fn1 : C →+* (R ⧸ maximalIdeal R ^ (n + 2)),
        (Ideal.Quotient.factorPow (maximalIdeal R) (Nat.le_succ (n + 1))).comp fn1 = fn := by
    intro n fn
    let π := Ideal.Quotient.factorPow (maximalIdeal R) (Nat.le_succ (n + 1))
    have hker : RingHom.ker π =
        (maximalIdeal R ^ (n + 1)).map (Ideal.Quotient.mk (maximalIdeal R ^ (n + 2))) :=
      Ideal.Quotient.factor_ker (Ideal.pow_le_pow_right (Nat.le_succ (n + 1)))
    have hsq : ∀ x ∈ RingHom.ker π, ∀ y ∈ RingHom.ker π, x * y = 0 := by
      intro x hx y hy
      rw [hker] at hx hy
      obtain ⟨ax, hax, rfl⟩ := Ideal.mem_image_of_mem_map_of_surjective _
        Ideal.Quotient.mk_surjective hx
      obtain ⟨ay, hay, rfl⟩ := Ideal.mem_image_of_mem_map_of_surjective _
        Ideal.Quotient.mk_surjective hy
      rw [← map_mul, Ideal.Quotient.eq_zero_iff_mem]
      have hpow_le : maximalIdeal R ^ (n + 1) * maximalIdeal R ^ (n + 1) ≤
          maximalIdeal R ^ (n + 2) := by
        rw [← pow_add]
        exact Ideal.pow_le_pow_right (by omega)
      exact hpow_le (Ideal.mul_mem_mul hax hay)
    have hp_ker : ∀ x ∈ RingHom.ker π, ((p : ℕ) : R ⧸ maximalIdeal R ^ (n + 2)) * x = 0 := by
      intro x hx
      rw [hker] at hx
      obtain ⟨ax, hax, rfl⟩ := Ideal.mem_image_of_mem_map_of_surjective _
        Ideal.Quotient.mk_surjective hx
      rw [← map_natCast (Ideal.Quotient.mk (maximalIdeal R ^ (n + 2))), ← map_mul,
        Ideal.Quotient.eq_zero_iff_mem, pow_succ']
      exact Ideal.mul_mem_mul hp_mem hax
    exact cohenSubring_lift_sqZero hB π (Ideal.Quotient.factor_surjective _) hsq hp_ker fn
  let seq : ∀ n : ℕ, Σ _fn : C →+* (R ⧸ maximalIdeal R ^ (n + 1)), Unit :=
    Nat.rec ⟨f0, ()⟩ fun n prev ↦ ⟨(hstep n prev.1).choose, ()⟩
  let f : ∀ n : ℕ, C →+* (R ⧸ maximalIdeal R ^ (n + 1)) := fun n ↦ (seq n).1
  have hf_compat : ∀ {m},
      (Ideal.Quotient.factorPow (maximalIdeal R)
          (strictMono_id.add_const 1 |>.monotone m.le_succ)).comp
        (f (m + 1)) = f m := fun {m} ↦
    (hstep m (seq m).1).choose_spec
  let σ : C →+* R :=
    IsAdicComplete.StrictMono.liftRingHom (maximalIdeal R)
      (strictMono_id.add_const 1) f hf_compat
  have hσ_0 : (Ideal.Quotient.mk (maximalIdeal R ^ 1)).comp σ = f0 :=
    IsAdicComplete.StrictMono.mk_comp_liftRingHom (maximalIdeal R)
      (strictMono_id.add_const 1) f hf_compat (n := 0)
  have hσ_res : (IsLocalRing.residue R).comp σ = c_res := by
    have hcomp_mk : IsLocalRing.residue R =
        q1.toRingHom.comp (Ideal.Quotient.mk (maximalIdeal R ^ 1)) := RingHom.ext fun _ ↦ rfl
    rw [hcomp_mk, RingHom.comp_assoc, hσ_0]
    ext c
    simp [f0]
  refine ⟨σ, hσ_res, ?_⟩
  rw [hσ_res]
  exact constantCoeff_cohenSubring_surjective hB

end CohenLifting

end WittVector

namespace IsLocalRing

section CohenStructure

universe u

/-- Build a minimal regular-local-ring presentation `T →+* R` (`ker π ≤ 𝔪_T ^ 2` and equal
cotangent dimension) once a local coefficient ring `(C : Type u)` (`IsRegularLocalRing C`) maps into
`R` surjectively modulo `maximalIdeal R`. -/
private theorem exists_minimalPresentation_from_coeffRing
    {C R : Type u} [CommRing C] [IsRegularLocalRing C]
    [CommRing R] [IsLocalRing R] [IsAdicComplete (maximalIdeal R) R]
    (hfg : (maximalIdeal R).FG) (σ : C →+* R)
    (hσ : Function.Surjective ((Ideal.Quotient.mk (maximalIdeal R)).comp σ)) :
    ∃ (T : Type u) (_ : CommRing T) (_ : IsRegularLocalRing T) (π : T →+* R),
      Function.Surjective π ∧ IsLocalHom π ∧ RingHom.ker π ≤ maximalIdeal T ^ 2 ∧
        (maximalIdeal T).spanFinrank = (maximalIdeal R).spanFinrank := by
  obtain ⟨x, hx⟩ :=
    (Submodule.FG.spanFinrank_le_iff_exists_fin_generating_family hfg _).mp le_rfl
  obtain ⟨φ, hφ, _, _⟩ := MvPowerSeries.exists_surjective_ringHom_of_isAdicComplete σ hσ x hx
  let T₀ := MvPowerSeries (Fin (maximalIdeal R).spanFinrank) C
  have _ : IsRegularLocalRing T₀ :=
    MvPowerSeries.isRegularLocalRing_of_finite C (Fin (maximalIdeal R).spanFinrank)
  obtain ⟨I, _, hregT, π', _, hloc, hsurj, hker⟩ :=
    IsRegularLocalRing.exists_minimalPresentation_of_surjective φ hφ
  have hspan := IsLocalRing.spanFinrank_maximalIdeal_eq_of_surjective_ker_le_sq
    (maximalIdeal (T₀ ⧸ I)).fg_of_isNoetherianRing hsurj hker
  exact ⟨T₀ ⧸ I, inferInstance, hregT, π', hsurj, hloc, hker, hspan.symm⟩

/-- **Cohen's Structure Theorem for complete local rings**: every commutative local ring
`R : Type u` that is `maximalIdeal R`-adically complete with finitely generated maximal ideal
admits a regular local ring `T : Type u` and a surjective local ring homomorphism `π : T →+* R` with
`RingHom.ker π ≤ maximalIdeal T ^ 2` and
`(maximalIdeal T).spanFinrank = (maximalIdeal R).spanFinrank`. -/
theorem exists_surjective_isRegularLocalRing_of_isAdicComplete
    (R : Type u) [CommRing R] [IsLocalRing R]
    [IsAdicComplete (maximalIdeal R) R] (hfg : (maximalIdeal R).FG) :
    ∃ (T : Type u) (_ : CommRing T) (_ : IsRegularLocalRing T) (π : T →+* R),
      Function.Surjective π ∧ IsLocalHom π ∧ RingHom.ker π ≤ maximalIdeal T ^ 2 ∧
        (maximalIdeal T).spanFinrank = (maximalIdeal R).spanFinrank := by
  rcases IsLocalRing.ringChar_residueField_zero_or_prime (R := R) with h0 | hp_prime
  · obtain ⟨halg⟩ :=
      (IsLocalRing.ringChar_residueField_eq_zero_iff_nonempty_algebra_rat (R := R)).mp h0
    let _ : Algebra ℚ R := halg
    obtain ⟨s, hs⟩ := TauCeti.exists_residueFieldSection ℚ R
    exact exists_minimalPresentation_from_coeffRing hfg s (fun a ↦ ⟨a, hs a⟩)
  · let p := ringChar (ResidueField R)
    have : Fact p.Prime := ⟨hp_prime⟩
    have : CharP (ResidueField R) p := ringChar.charP _
    have : ExpChar (ResidueField R) p := ExpChar.prime hp_prime
    obtain ⟨B, hB⟩ := Field.exists_isPBasis (ResidueField R) p
    let C := WittVector.cohenSubring p B
    let _ : IsDiscreteValuationRing C := WittVector.isDiscreteValuationRing_cohenSubring hB
    have hpC_ne : (p : C) ≠ 0 := Nat.cast_ne_zero.mpr hp_prime.ne_zero
    have _ : IsRegularLocalRing C :=
      TauCeti.IsRegularLocalRing.of_maximalIdeal_eq_span_singleton
        (mem_nonZeroDivisors_of_ne_zero hpC_ne)
        (WittVector.irreducible_p_cohenSubring hB).maximalIdeal_eq
    obtain ⟨σ, _, hσ⟩ := WittVector.exists_ringHom_cohenSubring_of_isAdicComplete hB
    exact exists_minimalPresentation_from_coeffRing hfg σ hσ

/-- **Cohen's Structure Theorem (quotient equivalence form)**: every `maximalIdeal R`-adically
complete local ring `R : Type u` with `(maximalIdeal R).FG` is isomorphic to `T ⧸ b` for a regular
local ring `T : Type u` and an ideal `b ≤ maximalIdeal T ^ 2`, with
`(maximalIdeal T).spanFinrank = (maximalIdeal R).spanFinrank`. -/
theorem exists_isRegularLocalRing_ringEquiv_of_isAdicComplete
    (R : Type u) [CommRing R] [IsLocalRing R]
    [IsAdicComplete (maximalIdeal R) R] (hfg : (maximalIdeal R).FG) :
    ∃ (T : Type u) (_ : CommRing T) (_ : IsRegularLocalRing T) (b : Ideal T),
      b ≤ maximalIdeal T ^ 2 ∧
      (maximalIdeal T).spanFinrank = (maximalIdeal R).spanFinrank ∧
      Nonempty (R ≃+* (T ⧸ b)) := by
  obtain ⟨T, _, hregT, π, hπ, _, hker, hspan⟩ :=
    exists_surjective_isRegularLocalRing_of_isAdicComplete R hfg
  exact ⟨T, inferInstance, hregT, RingHom.ker π, hker, hspan,
    ⟨(RingHom.quotientKerEquivOfSurjective hπ).symm⟩⟩

/-- **Cohen's Structure Theorem for Artinian local rings (surjection form)**: every commutative
Artinian local ring `R : Type u` admits a regular local ring `T : Type u` and a surjective local
ring homomorphism `π : T →+* R` with `RingHom.ker π ≤ maximalIdeal T ^ 2` and
`(maximalIdeal T).spanFinrank = (maximalIdeal R).spanFinrank`. -/
theorem exists_surjective_isRegularLocalRing_of_isArtinianRing
    (R : Type u) [CommRing R] [IsLocalRing R] [IsArtinianRing R] :
    ∃ (T : Type u) (_ : CommRing T) (_ : IsRegularLocalRing T) (π : T →+* R),
      Function.Surjective π ∧ IsLocalHom π ∧ RingHom.ker π ≤ maximalIdeal T ^ 2 ∧
        (maximalIdeal T).spanFinrank = (maximalIdeal R).spanFinrank := by
  obtain ⟨n, hn⟩ := (isArtinianRing_iff_isNilpotent_maximalIdeal R).mp ‹_›
  have hsmul : maximalIdeal R ^ n • (⊤ : Submodule R R) = ⊥ := by
    rw [smul_eq_mul, Ideal.mul_top, ← Ideal.zero_eq_bot, hn]
  have _ : IsAdicComplete (maximalIdeal R) R := TauCeti.isAdicComplete_of_pow_smul_eq_bot hsmul
  exact exists_surjective_isRegularLocalRing_of_isAdicComplete R
    (maximalIdeal R).fg_of_isNoetherianRing

/-- **Cohen's Structure Theorem for Artinian local rings (quotient equivalence form)**: every
commutative Artinian local ring `R : Type u` is isomorphic to `T ⧸ b` for a regular local ring
`T : Type u` and an ideal `b ≤ maximalIdeal T ^ 2`, with
`(maximalIdeal T).spanFinrank = (maximalIdeal R).spanFinrank`. -/
theorem exists_isRegularLocalRing_ringEquiv_of_isArtinianRing
    (R : Type u) [CommRing R] [IsLocalRing R] [IsArtinianRing R] :
    ∃ (T : Type u) (_ : CommRing T) (_ : IsRegularLocalRing T) (b : Ideal T),
      b ≤ maximalIdeal T ^ 2 ∧
      (maximalIdeal T).spanFinrank = (maximalIdeal R).spanFinrank ∧
      Nonempty (R ≃+* (T ⧸ b)) := by
  obtain ⟨T, _, hregT, π, hπ, _, hker, hspan⟩ :=
    exists_surjective_isRegularLocalRing_of_isArtinianRing R
  exact ⟨T, inferInstance, hregT, RingHom.ker π, hker, hspan,
    ⟨(RingHom.quotientKerEquivOfSurjective hπ).symm⟩⟩

end CohenStructure

section Witnesses

/-- Concrete mixed-characteristic positive and sharpness witness: `ZMod (3 ^ 2)` is a nontrivial
Artinian local ring admitting no `Field k`-algebra structure in any universe (so
equal-characteristic Cohen presentations do not apply), yet by
`exists_isRegularLocalRing_ringEquiv_of_isArtinianRing` and
`exists_surjective_isRegularLocalRing_of_isArtinianRing` it admits a minimal regular-local-ring
presentation `T →+* ZMod (3 ^ 2)` and quotient isomorphism `ZMod (3 ^ 2) ≃+* T ⧸ b`. -/
theorem cohenStructure_zmod_nine_witness :
    let _ : Fact (Nat.Prime 3) := ⟨Nat.prime_three⟩
    Nontrivial (ZMod (3 ^ 2)) ∧
    (¬ ∃ (k : Type*) (_ : Field k), Nonempty (Algebra k (ZMod (3 ^ 2)))) ∧
    (∃ (T : Type) (_ : CommRing T) (_ : IsRegularLocalRing T) (π : T →+* ZMod (3 ^ 2)),
      Function.Surjective π ∧ IsLocalHom π ∧ RingHom.ker π ≤ maximalIdeal T ^ 2 ∧
        (maximalIdeal T).spanFinrank = (maximalIdeal (ZMod (3 ^ 2))).spanFinrank) ∧
    (∃ (T : Type) (_ : CommRing T) (_ : IsRegularLocalRing T) (b : Ideal T),
      b ≤ maximalIdeal T ^ 2 ∧
      (maximalIdeal T).spanFinrank = (maximalIdeal (ZMod (3 ^ 2))).spanFinrank ∧
      Nonempty (ZMod (3 ^ 2) ≃+* (T ⧸ b))) := by
  intro _
  refine ⟨inferInstance, ?_,
    exists_surjective_isRegularLocalRing_of_isArtinianRing (ZMod (3 ^ 2)),
    exists_isRegularLocalRing_ringEquiv_of_isArtinianRing (ZMod (3 ^ 2))⟩
  rintro ⟨k, _, ⟨halg⟩⟩
  have halg3 : algebraMap k (ZMod (3 ^ 2)) (3 : k) = (3 : ZMod (3 ^ 2)) := map_ofNat _ 3
  by_cases h3 : (3 : k) = 0
  · have h3_eq : (3 : ZMod (3 ^ 2)) = 0 := by rw [← halg3, h3, map_zero]
    exact absurd h3_eq (by decide)
  · have hu : IsUnit (3 : ZMod (3 ^ 2)) := by
      rw [← halg3]
      exact (Ne.isUnit h3).map _
    exact absurd hu (by decide)

/-- Sharpness witness for completeness in
`WittVector.exists_ringHom_cohenSubring_of_isAdicComplete`: the non-complete discrete valuation
ring `ℤ_{(3)}` (`Localization.AtPrime (Ideal.span {(3 : ℤ)})`) is countable, whereas for any
`3`-basis `B` of `ZMod 3` the Cohen ring `WittVector.cohenSubring 3 B` has cardinality
`(ZMod 3) ^ ℵ₀ > ℵ₀`; since every ring homomorphism `WittVector.cohenSubring 3 B →+* ℤ_{(3)}`
would be injective, no such homomorphism exists. -/
theorem not_exists_ringHom_cohenSubring_localization_int_three :
    let _ : Fact (Nat.Prime 3) := ⟨Nat.prime_three⟩
    let _ : (Ideal.span {(3 : ℤ)}).IsPrime :=
      (Ideal.span_singleton_prime (by norm_num : (3 : ℤ) ≠ 0)).mpr
        (Nat.prime_iff_prime_int.mp Nat.prime_three)
    ∀ (B : Set (ZMod 3)), PaperLib.Field.IsPBasis (ZMod 3) 3 B →
      ¬ Nonempty (WittVector.cohenSubring 3 B →+* Localization.AtPrime (Ideal.span {(3 : ℤ)})) := by
  intro _ _ B hB ⟨σ⟩
  let I : Ideal ℤ := Ideal.span {(3 : ℤ)}
  let S := Localization.AtPrime I
  have hinj_Z : Function.Injective (algebraMap ℤ S) :=
    IsLocalization.injective S I.primeCompl_le_nonZeroDivisors
  have : CharZero S :=
    ⟨fun a b hab ↦ Nat.cast_injective (hinj_Z (by simpa only [map_natCast] using hab))⟩
  let C := WittVector.cohenSubring 3 B
  let _ : IsDiscreteValuationRing C := WittVector.isDiscreteValuationRing_cohenSubring hB
  have hσ_inj : Function.Injective σ := by
    rw [injective_iff_map_eq_zero]
    intro x hx
    by_contra hx0
    obtain ⟨m, u, rfl⟩ := IsDiscreteValuationRing.eq_unit_mul_pow_irreducible
      hx0 (WittVector.irreducible_p_cohenSubring hB)
    have hmul : σ (u : C) * (((3 : ℕ) : S) ^ m) = 0 := by
      simpa only [map_mul, map_pow, map_natCast] using hx
    have h3m_ne : (((3 : ℕ) : S) ^ m) ≠ 0 := pow_ne_zero m (by exact_mod_cast (by norm_num : 3 ≠ 0))
    have hu0 : σ (u : C) = 0 := (mul_eq_zero.mp hmul).resolve_right h3m_ne
    have hunit0 : IsUnit (0 : S) := hu0 ▸ u.isUnit.map σ
    exact not_isUnit_zero hunit0
  have hle_card : Cardinal.mk C ≤ Cardinal.mk S := Cardinal.mk_le_of_injective hσ_inj
  have hS_cnt : Countable S :=
    Function.Surjective.countable (α := ℤ × I.primeCompl)
      (f := fun p ↦ IsLocalization.mk' S p.1 p.2)
      (IsLocalization.mk'_surjective I.primeCompl)
  have hS_le : Cardinal.mk S ≤ Cardinal.aleph0 := Cardinal.mk_le_aleph0
  have hC_card : Cardinal.mk C = (3 : Cardinal) ^ Cardinal.aleph0 := by
    have _ : IsAdicComplete (maximalIdeal C) C := WittVector.isAdicComplete_cohenSubring hB
    rw [IsDiscreteValuationRing.card_eq_card_residueField_pow_aleph0 C]
    have heq := Cardinal.mk_congr (WittVector.cohenResidueEquiv hB).toEquiv
    rw [heq, Cardinal.mk_fintype, ZMod.card 3]
    norm_cast
  have hgt : Cardinal.aleph0 < (3 : Cardinal) ^ Cardinal.aleph0 :=
    Cardinal.cantor' Cardinal.aleph0 (by norm_num)
  exact not_lt_of_ge (hle_card.trans hS_le) (hC_card ▸ hgt)

/-- Sharpness witness for locality in
`IsLocalRing.exists_surjective_isRegularLocalRing_of_isAdicComplete`: the Artinian ring `ℚ × ℚ`
is finite-dimensional over `ℚ` yet admits no surjective ring homomorphism from any commutative
local ring `T`. -/
theorem not_exists_surjective_isLocalRing_prod_rat :
    ¬ ∃ (T : Type) (_ : CommRing T) (_ : IsLocalRing T) (π : T →+* ℚ × ℚ),
      Function.Surjective π := by
  rintro ⟨T, _, _, π, hπ⟩
  let _ : IsLocalRing (ℚ × ℚ) := IsLocalRing.of_surjective' π hπ
  have hsum : ((1, 0) : ℚ × ℚ) + (0, 1) = 1 := by ext <;> norm_num
  rcases IsLocalRing.isUnit_or_isUnit_of_add_one hsum with h1 | h2
  · obtain ⟨u, hu⟩ := h1
    have h0 : (0 : ℚ) = 1 := by
      simpa [hu] using congrArg Prod.snd u.mul_inv
    norm_num at h0
  · obtain ⟨u, hu⟩ := h2
    have h0 : (0 : ℚ) = 1 := by
      simpa [hu] using congrArg Prod.fst u.mul_inv
    norm_num at h0

end Witnesses

end IsLocalRing
