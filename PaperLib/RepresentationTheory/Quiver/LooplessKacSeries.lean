/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The PaperLib contributors
-/
module

public import PaperLib.RepresentationTheory.Quiver.StackVolume

import Mathlib.RingTheory.PowerSeries.Exp
import Mathlib.RingTheory.PowerSeries.Substitution
import Mathlib.Tactic.Ring
import PaperLib.RepresentationTheory.Quiver.EulerDurfeeSeries
import PaperLib.RepresentationTheory.Quiver.LooplessStackVolume
import TauCeti.RingTheory.PowerSeries.Log.Basic
import TauCeti.RingTheory.PowerSeries.Log.Eval
import TauCeti.RingTheory.PowerSeries.Log.PiTopology

/-!
# Nilpotent Kac Laurent Series for One-Vertex Loopless Quivers

This module computes the exact nilpotent Kac Laurent series and its constant term at $q = 0$
for any one-vertex loopless quiver `Q` (`[Unique Q]`, `[∀ a b : Q, IsEmpty (a ⟶ b)]`):
`Quiver.nilpotentKacLaurent Q d = if d default = 1 then 1 else 0` and
`Quiver.nilpotentKacZeroVal Q d = if d default = 1 then 1 else 0`.
All results are proved unconditionally under standard Lean axioms.

## Main results

* `Quiver.nilpotentKacLaurent_of_unique_isEmpty`
* `Quiver.nilpotentKacZeroVal_of_unique_isEmpty`

## References

* V. G. Kac, *Root systems, representations of quivers and invariant theory*, Invariant Theory
  (Montecatini, 1982), Lecture Notes in Math. **996**, Springer (1983), 74--108,
  `doi:10.1007/bfb0063236`.
* T. Bozec, O. Schiffmann, and E. Vasserot, *On the number of points of nilpotent quiver
  varieties over finite fields*, Ann. Sci. Éc. Norm. Supér. **53** (2020), no. 6, 1501--1544,
  `doi:10.24033/asens.2452`.
* L. Gösmann and M. Reineke, *Motives of nullcones of quiver representations*, SIGMA **22**
  (2026), 020.
* Lydia Gösmann, *A nilpotent version of the first Kac conjecture*, arXiv:2610.37207 (2026)
  (source licensed under CC BY 4.0).
-/

public section

open scoped BigOperators

namespace Quiver

open HahnSeries

/-! ### Nilpotent Kac Laurent Series and Constant Term at $q = 0$ -/

section NilpotentKacUniqueIsEmpty

private lemma qVal_sub_one_ne_zero : qVal - 1 ≠ 0 := by
  intro h0
  have hc := congrArg (fun f : LaurentSeries ℚ ↦ f.coeff 0) h0
  rw [HahnSeries.coeff_sub, qVal_def, HahnSeries.coeff_single_of_ne (by omega),
    HahnSeries.coeff_one, ite_eq_left rfl, HahnSeries.coeff_zero] at hc
  norm_num at hc

private lemma one_sub_pVal_pow_ne_zero' {k : ℕ} (hk : 1 ≤ k) : 1 - pVal ^ k ≠ 0 := by
  intro h0
  have hc := congrArg (fun f : LaurentSeries ℚ ↦ f.coeff 0) h0
  rw [pVal_pow, HahnSeries.coeff_sub, HahnSeries.coeff_one, ite_eq_left rfl,
    HahnSeries.coeff_single_of_ne (by omega), sub_zero, HahnSeries.coeff_zero] at hc
  exact one_ne_zero hc

private lemma invQPochhammer_mul_qPochhammer' (m : ℕ) :
    invQPochhammer m * TauCeti.qPochhammer qVal qVal m = 1 := by
  induction m with
  | zero => simp [TauCeti.qPochhammer_zero]
  | succ m ih =>
    have hpow : qVal * qVal ^ m = HahnSeries.single ((m : ℤ) + 1) (1 : ℚ) := by
      rw [← pow_succ', qVal_pow]; push_cast; rfl
    calc
      invQPochhammer (m + 1) * TauCeti.qPochhammer qVal qVal (m + 1)
          = (invQPochhammer (m + 1) * (1 - HahnSeries.single ((m : ℤ) + 1) 1)) *
              TauCeti.qPochhammer qVal qVal m := by
            rw [TauCeti.qPochhammer_succ, hpow]; ring
      _ = invQPochhammer m * TauCeti.qPochhammer qVal qVal m := by
            rw [invQPochhammer_mul_one_sub]
      _ = 1 := ih

private lemma qPochhammer_ne_zero'' (m : ℕ) : TauCeti.qPochhammer qVal qVal m ≠ 0 := by
  intro h0
  have h1 := congrArg (invQPochhammer m * ·) h0
  rw [invQPochhammer_mul_qPochhammer', mul_zero] at h1
  exact one_ne_zero h1

private lemma invQPochhammer_eq_inv' (m : ℕ) :
    invQPochhammer m = (TauCeti.qPochhammer qVal qVal m)⁻¹ := by
  apply mul_right_cancel₀ (qPochhammer_ne_zero'' m)
  rw [invQPochhammer_mul_qPochhammer', inv_mul_cancel₀ (qPochhammer_ne_zero'' m)]

private lemma qPochhammer_eq_pPoch' (m : ℕ) :
    TauCeti.qPochhammer qVal qVal m =
      (-1 : LaurentSeries ℚ) ^ m * HahnSeries.single ((m.choose 2 + m : ℕ) : ℤ) 1 * pPoch m := by
  induction m with
  | zero => simp [TauCeti.qPochhammer_zero]
  | succ m ih =>
    have hq_succ :
        TauCeti.qPochhammer qVal qVal (m + 1) =
          TauCeti.qPochhammer qVal qVal m * (1 - qVal ^ (m + 1)) := by
      rw [TauCeti.qPochhammer_succ, ← pow_succ']
    have hfac : (1 - qVal ^ (m + 1)) =
        (-1 : LaurentSeries ℚ) * qVal ^ (m + 1) * (1 - pVal ^ (m + 1)) := by
      have hpq : qVal ^ (m + 1) * pVal ^ (m + 1) = 1 := by
        rw [← mul_pow, mul_comm qVal pVal, pVal_mul_qVal, one_pow]
      calc
        1 - qVal ^ (m + 1) = qVal ^ (m + 1) * pVal ^ (m + 1) - qVal ^ (m + 1) := by rw [hpq]
        _ = (-1 : LaurentSeries ℚ) * qVal ^ (m + 1) * (1 - pVal ^ (m + 1)) := by ring
    have hchoose : (m + 1).choose 2 + (m + 1) = m.choose 2 + m + (m + 1) := by
      rw [Nat.choose_succ_succ, Nat.choose_one_right]; ring
    rw [hq_succ, ih, hfac, pPoch_succ, pow_succ (-1 : LaurentSeries ℚ) m, qVal_pow, hchoose]
    have hsing :
        HahnSeries.single ((m.choose 2 + m : ℕ) : ℤ) (1 : ℚ) *
            HahnSeries.single ((m + 1 : ℕ) : ℤ) 1 =
          HahnSeries.single (((m.choose 2 + m + (m + 1) : ℕ) : ℤ)) 1 := by
      rw [HahnSeries.single_mul_single, one_mul]; push_cast; rfl
    calc
      ((-1 : LaurentSeries ℚ) ^ m * HahnSeries.single ((m.choose 2 + m : ℕ) : ℤ) 1 * pPoch m) *
          ((-1 : LaurentSeries ℚ) * HahnSeries.single ((m + 1 : ℕ) : ℤ) 1 *
            (1 - pVal ^ (m + 1)))
          = ((-1 : LaurentSeries ℚ) ^ m * (-1)) *
              (HahnSeries.single ((m.choose 2 + m : ℕ) : ℤ) 1 *
                HahnSeries.single ((m + 1 : ℕ) : ℤ) 1) *
              (pPoch m * (1 - pVal ^ (m + 1))) := by ring
      _ = (-1 : LaurentSeries ℚ) ^ m * (-1) *
            HahnSeries.single ((m.choose 2 + m + (m + 1) : ℕ) : ℤ) 1 *
            (pPoch m * (1 - pVal ^ (m + 1))) := by rw [hsing]

private lemma moduliVol_target_eq_pVal' (m : ℕ) :
    (-1 : LaurentSeries ℚ) ^ m * HahnSeries.single (m.choose 2 : ℤ) 1 * invQPochhammer m =
      pVal ^ m / pPoch m := by
  let D : LaurentSeries ℚ :=
    (-1 : LaurentSeries ℚ) ^ m * HahnSeries.single ((m.choose 2 + m : ℕ) : ℤ) 1 * pPoch m
  have hD : D ≠ 0 := mul_ne_zero
    (mul_ne_zero (pow_ne_zero _ (neg_ne_zero.mpr one_ne_zero))
      (HahnSeries.single_ne_zero one_ne_zero)) (pPoch_ne_zero m)
  rw [invQPochhammer_eq_inv', qPochhammer_eq_pPoch', pVal_pow]
  change (-1 : LaurentSeries ℚ) ^ m * HahnSeries.single (m.choose 2 : ℤ) 1 * D⁻¹ = _
  rw [← div_eq_mul_inv, div_eq_div_iff hD (pPoch_ne_zero m)]
  have hexp :
      HahnSeries.single (m.choose 2 : ℤ) (1 : ℚ) =
        HahnSeries.single (-(m : ℤ)) 1 * HahnSeries.single ((m.choose 2 + m : ℕ) : ℤ) 1 := by
    rw [HahnSeries.single_mul_single, one_mul,
      show -(m : ℤ) + ((m.choose 2 + m : ℕ) : ℤ) = (m.choose 2 : ℤ) by push_cast; ring]
  rw [hexp]
  dsimp only [D]
  ring

private noncomputable def hPS' : PowerSeries (LaurentSeries ℚ) :=
  PowerSeries.mk fun n ↦ pVal ^ n / pPoch n

private lemma qVal_sub_one_eq : qVal - 1 = qVal * (1 - pVal) := by
  calc
    qVal - 1 = qVal - qVal * pVal := by rw [mul_comm, pVal_mul_qVal]
    _ = qVal * (1 - pVal) := by ring

private lemma inv_qVal_sub_one_eq : (qVal - 1)⁻¹ = pVal / (1 - pVal) := by
  have h1 := one_sub_pVal_pow_ne_zero' (k := 1) (by omega)
  rw [pow_one] at h1
  rw [div_eq_mul_inv, inv_eq_of_mul_eq_one_left]
  calc
    (pVal * (1 - pVal)⁻¹) * (qVal - 1)
        = (pVal * (1 - pVal)⁻¹) * (qVal * (1 - pVal)) := by rw [qVal_sub_one_eq]
    _ = (pVal * qVal) * ((1 - pVal)⁻¹ * (1 - pVal)) := by ring
    _ = 1 := by rw [pVal_mul_qVal, inv_mul_cancel₀ h1, mul_one]

private lemma laurentAdamsOp_pVal (r : ℕ) (hr : r ≠ 0) :
    LaurentSeries.laurentAdamsOp r pVal = pVal ^ r := by
  rw [pVal_pow, pVal_def, LaurentSeries.laurentAdamsOp_single_of_ne_zero hr]
  congr 1; ring

private lemma laurentAdamsOp_inv_qVal_sub_one (r : ℕ) (hr : r ≠ 0) :
    LaurentSeries.laurentAdamsOp r ((qVal - 1)⁻¹) = pVal ^ r / (1 - pVal ^ r) := by
  rw [inv_qVal_sub_one_eq, map_div₀, laurentAdamsOp_pVal r hr, map_sub, map_one,
    laurentAdamsOp_pVal r hr]

private lemma rescale_subst_eq {A : Type*} [CommRing A] (c : A) (f g : PowerSeries A)
    (hg : PowerSeries.constantCoeff g = 0) :
    PowerSeries.rescale c (f.subst g) = f.subst (PowerSeries.rescale c g) := by
  rw [PowerSeries.rescale_eq_subst, PowerSeries.rescale_eq_subst]
  exact PowerSeries.subst_comp_subst_apply
    (PowerSeries.HasSubst.of_constantCoeff_zero' hg)
    (PowerSeries.HasSubst.of_constantCoeff_zero' (by simp)) f

private lemma subst_X_subst_eq {A Q : Type*} [CommRing A] (i : Q) (f g : PowerSeries A)
    (hg : PowerSeries.constantCoeff g = 0) :
    f.subst (PowerSeries.subst (MvPowerSeries.X (R := A) i) g) =
      PowerSeries.subst (MvPowerSeries.X (R := A) i) (f.subst g) :=
  (PowerSeries.subst_comp_subst_apply
    (PowerSeries.HasSubst.of_constantCoeff_zero' hg)
    (PowerSeries.HasSubst.X i) f).symm

private noncomputable def L0PS : PowerSeries (LaurentSeries ℚ) :=
  PowerSeries.mk fun r ↦
    if r = 0 then 0
    else algebraMap ℚ (LaurentSeries ℚ) (1 / (r : ℚ)) * (pVal ^ r / (1 - pVal ^ r))

private lemma L0PS_constantCoeff : PowerSeries.constantCoeff L0PS = 0 := by
  simp [L0PS]

private lemma logOf_one_sub_pVal_add_L0PS :
    PowerSeries.logOf (1 - PowerSeries.C pVal * PowerSeries.X) + L0PS =
      PowerSeries.rescale pVal L0PS := by
  rw [PowerSeries.logOf_one_sub_C_mul_X]
  ext1 r
  rw [map_add, PowerSeries.coeff_mk, PowerSeries.coeff_rescale, L0PS, PowerSeries.coeff_mk]
  cases r with
  | zero => simp [Algebra.smul_def]
  | succ m =>
    rw [ite_eq_right (Nat.succ_ne_zero m), Algebra.smul_def]
    have h1 : 1 - pVal ^ (m + 1) ≠ 0 := one_sub_pVal_pow_ne_zero' (by omega)
    have hrat : (algebraMap ℚ (LaurentSeries ℚ)) ((m + 1 : ℕ) : ℚ)⁻¹ =
        (algebraMap ℚ (LaurentSeries ℚ)) (1 / ((m + 1 : ℕ) : ℚ)) := by
      simp [one_div]
    rw [hrat]
    apply mul_right_cancel₀ h1
    rw [add_mul, mul_assoc _ (pVal ^ (m + 1) / _), div_mul_cancel₀ _ h1,
      mul_assoc (pVal ^ (m + 1)), mul_assoc _ (pVal ^ (m + 1) / _), div_mul_cancel₀ _ h1]
    ring

private lemma exp_subst_L0PS_eq_hPS' :
    (PowerSeries.exp (LaurentSeries ℚ)).subst L0PS = hPS' := by
  set S : PowerSeries (LaurentSeries ℚ) := (PowerSeries.exp (LaurentSeries ℚ)).subst L0PS
  have hS0 : PowerSeries.constantCoeff S = 1 :=
    PowerSeries.constantCoeff_subst_exp L0PS_constantCoeff
  have hconst_res : ∀ f : PowerSeries (LaurentSeries ℚ),
      PowerSeries.constantCoeff (PowerSeries.rescale pVal f) = PowerSeries.constantCoeff f :=
    fun f ↦ by
      rw [← PowerSeries.coeff_zero_eq_constantCoeff_apply, PowerSeries.coeff_rescale, pow_zero,
        one_mul, PowerSeries.coeff_zero_eq_constantCoeff_apply]
  -- Step 1: Establish the functional equation `(1 - p X) * S(X) = S(p X)` via `logOf`.
  have hS_func : (1 - PowerSeries.C pVal * PowerSeries.X) * S = PowerSeries.rescale pVal S := by
    have hlog_lhs :
        PowerSeries.logOf ((1 - PowerSeries.C pVal * PowerSeries.X) * S) =
          PowerSeries.logOf (1 - PowerSeries.C pVal * PowerSeries.X) + L0PS := by
      rw [PowerSeries.logOf_mul (by simp) hS0, PowerSeries.logOf_subst_exp L0PS_constantCoeff]
    have hlog_rhs :
        PowerSeries.logOf (PowerSeries.rescale pVal S) = PowerSeries.rescale pVal L0PS := by
      rw [rescale_subst_eq pVal _ L0PS L0PS_constantCoeff]
      exact PowerSeries.logOf_subst_exp (by rw [hconst_res, L0PS_constantCoeff])
    have hS_res0 : PowerSeries.constantCoeff (PowerSeries.rescale pVal S) = 1 := by
      rw [hconst_res, hS0]
    exact (PowerSeries.logOf_inj (by simp [hS0]) hS_res0).mp
      (hlog_lhs.trans (logOf_one_sub_pVal_add_L0PS.trans hlog_rhs.symm))
  -- Step 2: Match coefficients of `S` and `hPS'` by induction using the shared recurrence.
  suffices h : ∀ n : ℕ, S.coeff n = hPS'.coeff n from PowerSeries.ext h
  intro n
  induction n with
  | zero => simpa [PowerSeries.coeff_zero_eq_constantCoeff_apply, hPS'] using hS0
  | succ m ih =>
    have hc := congrArg (PowerSeries.coeff (m + 1)) hS_func
    rw [sub_mul, one_mul, map_sub, mul_assoc, PowerSeries.coeff_C_mul,
      PowerSeries.coeff_succ_X_mul, PowerSeries.coeff_rescale] at hc
    have h1 : 1 - pVal ^ (m + 1) ≠ 0 := one_sub_pVal_pow_ne_zero' (by omega)
    have hS_rec : (1 - pVal ^ (m + 1)) * S.coeff (m + 1) = pVal * S.coeff m := by
      linear_combination hc
    have hH_rec : (1 - pVal ^ (m + 1)) * hPS'.coeff (m + 1) = pVal * hPS'.coeff m := by
      rw [hPS', PowerSeries.coeff_mk, PowerSeries.coeff_mk, pPoch_succ m]
      have hm := pPoch_ne_zero m
      apply mul_right_cancel₀ (mul_ne_zero hm h1)
      rw [mul_assoc, div_mul_cancel₀ _ (mul_ne_zero hm h1), mul_assoc pVal,
        ← mul_assoc (pVal ^ m / pPoch m), div_mul_cancel₀ _ hm]
      ring
    rw [ih] at hS_rec
    exact mul_left_cancel₀ h1 (hS_rec.trans hH_rec.symm)

private noncomputable def singleF0 (Q : Type*) [Unique Q] :
    MvPowerSeries Q (LaurentSeries ℚ) :=
  fun n ↦ by classical exact if n = Finsupp.single default 1 then (qVal - 1)⁻¹ else 0

private lemma mvPlethysticDivisorTransform_single_eq (Q : Type*) [Unique Q] :
    MvPowerSeries.mvPlethysticDivisorTransform LaurentSeries.laurentAdamsOp (singleF0 Q) =
      PowerSeries.subst (MvPowerSeries.X (R := LaurentSeries ℚ) default) L0PS := by
  classical
  let e1 : Q →₀ ℕ := Finsupp.single default 1
  ext1 n
  rcases eq_or_ne n 0 with rfl | hn0
  · have h0 : (0 : Q →₀ ℕ) = Finsupp.single default ((0 : Q →₀ ℕ) default) := by simp
    rw [PowerSeries.coeff_subst_single, ite_eq_left h0, MvPowerSeries.coeff_zero_eq_constantCoeff,
      MvPowerSeries.constantCoeff_mvPlethysticDivisorTransform]
    simpa [PowerSeries.coeff_zero_eq_constantCoeff_apply] using L0PS_constantCoeff.symm
  · have hne_eq : n = Finsupp.single default (n default) :=
      Finsupp.ext fun i ↦ by rw [Unique.eq_default i]; simp
    have hn_pos : 0 < n default := by
      by_contra h0
      apply hn0
      exact Finsupp.ext fun i ↦ by rw [Unique.eq_default i]; simp; omega
    have hgcd : n.support.gcd n = n default := by
      have hsupp : n.support = {default} := by
        ext i
        rw [Finsupp.mem_support_iff, Finset.mem_singleton, Unique.eq_default i]
        exact ⟨fun _ ↦ rfl, fun _ ↦ hn_pos.ne'⟩
      simp [hsupp]
    rw [MvPowerSeries.coeff_mvPlethysticDivisorTransform_of_ne_zero _ _ hn0, hgcd,
      PowerSeries.coeff_subst_single, ite_eq_left hne_eq, L0PS, PowerSeries.coeff_mk,
      ite_eq_right hn_pos.ne']
    have hterm : ∀ j ∈ (n default).divisors,
        algebraMap ℚ (LaurentSeries ℚ) (1 / (j : ℚ)) *
            LaurentSeries.laurentAdamsOp j ((singleF0 Q).coeff (MvPowerSeries.divNat n j)) =
          if j = n default then
            algebraMap ℚ (LaurentSeries ℚ) (1 / (n default : ℚ)) *
              (pVal ^ (n default) / (1 - pVal ^ (n default)))
          else 0 := by
      intro j hj
      have hjdvd : j ∣ n default := Nat.dvd_of_mem_divisors hj
      have hdiv_eq : MvPowerSeries.divNat n j = e1 ↔ j = n default := by
        refine ⟨fun h ↦ ?_, fun h ↦ ?_⟩
        · have h1 := congrArg (fun f : Q →₀ ℕ ↦ f default) h
          simp only [MvPowerSeries.divNat_apply, e1, Finsupp.single_eq_same] at h1
          have hmul : j * 1 = j * (n default / j) := by rw [h1]
          rw [mul_one, Nat.mul_div_cancel' hjdvd] at hmul
          exact hmul
        · subst h
          exact Finsupp.ext fun i ↦ by
            rw [Unique.eq_default i, MvPowerSeries.divNat_apply, Nat.div_self hn_pos]
            simp [e1]
      have hcoeff_single :
          (singleF0 Q).coeff (MvPowerSeries.divNat n j) =
            if MvPowerSeries.divNat n j = e1 then (qVal - 1)⁻¹ else 0 := rfl
      rw [hcoeff_single]
      simp only [hdiv_eq]
      split_ifs with hjn
      · subst hjn
        rw [laurentAdamsOp_inv_qVal_sub_one (n default) hn_pos.ne']
      · simp
    rw [Finset.sum_congr rfl hterm, Finset.sum_ite_eq']
    simp [hn_pos.ne']

/-- **Nilpotent Kac Laurent series of a one-vertex loopless quiver**: for any `[Unique Q]` quiver
with no arrows, $A_d^{\mathrm{nil}}(q) = 1$ if $d(\ast) = 1$ and $0$ otherwise. -/
theorem nilpotentKacLaurent_of_unique_isEmpty (Q : Type*) [Quiver Q] [Unique Q]
    [∀ a b : Q, Fintype (a ⟶ b)] [∀ a b : Q, IsEmpty (a ⟶ b)] (d : Q → ℕ) :
    nilpotentKacLaurent Q d = if d default = 1 then 1 else 0 := by
  classical
  let e1 : Q →₀ ℕ := Finsupp.single default 1
  have hF₀0 : MvPowerSeries.constantCoeff (singleF0 Q) = 0 := by
    have h0 : (0 : Q →₀ ℕ) ≠ e1 := fun h ↦ by
      have := congrArg (fun f : Q →₀ ℕ ↦ f default) h
      simp [e1] at this
    change (if (0 : Q →₀ ℕ) = e1 then (qVal - 1)⁻¹ else 0) = 0
    rw [ite_eq_right h0]
  -- Step 1: Identify `mvPlethysticExpWith laurentAdamsOp (singleF0 Q)` with the moduli stack
  -- volume generating series via `exp_subst_L0PS_eq_hPS'` and
  -- `nilpotentModuliStackVol_of_unique_isEmpty`.
  have hExp_eq :
      MvPowerSeries.mvPlethysticExpWith LaurentSeries.laurentAdamsOp (singleF0 Q) =
        (fun n : Q →₀ ℕ ↦
          if n = 0 then (1 : LaurentSeries ℚ) else nilpotentModuliStackVol Q n) := by
    rw [MvPowerSeries.mvPlethysticExpWith_def, mvPlethysticDivisorTransform_single_eq Q,
      subst_X_subst_eq default _ L0PS L0PS_constantCoeff, exp_subst_L0PS_eq_hPS']
    ext1 n
    have hne_eq : n = Finsupp.single default (n default) :=
      Finsupp.ext fun i ↦ by rw [Unique.eq_default i]; simp
    rw [PowerSeries.coeff_subst_single, ite_eq_left hne_eq]
    change hPS'.coeff (n default) = if n = 0 then 1 else nilpotentModuliStackVol Q n
    rcases eq_or_ne n 0 with rfl | hn0
    · simp [hPS']
    · rw [ite_eq_right hn0, nilpotentModuliStackVol_of_unique_isEmpty, moduliVol_target_eq_pVal',
        hPS', PowerSeries.coeff_mk]
  -- Step 2: Apply `mvPlethysticLogWith` and multiply by `q - 1` to extract `A_d^{nil}(q)`.
  have hlog_eq := congrArg (MvPowerSeries.mvPlethysticLogWith LaurentSeries.laurentAdamsOp) hExp_eq
  rw [MvPowerSeries.mvPlethysticLogWith_mvPlethysticExpWith LaurentSeries.laurentAdamsOp
    LaurentSeries.laurentAdamsOp_one (fun hj hk ↦ LaurentSeries.laurentAdamsOp_comp
      (Nat.pos_iff_ne_zero.mp hj) (Nat.pos_iff_ne_zero.mp hk)) hF₀0] at hlog_eq
  rw [nilpotentKacLaurent_eq, ← hlog_eq]
  have hcoeff : (singleF0 Q).coeff (Finsupp.equivFunOnFinite.symm d) =
      if d default = 1 then (qVal - 1)⁻¹ else 0 := by
    have heq : Finsupp.equivFunOnFinite.symm d = e1 ↔ d default = 1 := by
      refine ⟨fun h ↦ ?_, fun h ↦ ?_⟩
      · have hd := congrArg (fun f : Q →₀ ℕ ↦ f default) h
        simpa [e1] using hd
      · exact Finsupp.ext fun i ↦ by rw [Unique.eq_default i]; simpa [e1] using h
    change (if Finsupp.equivFunOnFinite.symm d = e1 then (qVal - 1)⁻¹ else 0) = _
    simp only [heq]
  rw [hcoeff]
  have hq1 : qVal - 1 = HahnSeries.single (1 : ℤ) (1 : ℚ) - 1 := by rw [qVal_def]
  rw [← hq1]
  split_ifs with hd1
  · exact mul_inv_cancel₀ qVal_sub_one_ne_zero
  · exact mul_zero _

/-- **Nilpotent Kac constant term of a one-vertex loopless quiver**: for any `[Unique Q]` quiver
with no arrows, $A_d^{\mathrm{nil}}(0) = 1$ if $d(\ast) = 1$ and $0$ otherwise. -/
theorem nilpotentKacZeroVal_of_unique_isEmpty (Q : Type*) [Quiver Q] [Unique Q]
    [∀ a b : Q, Fintype (a ⟶ b)] [∀ a b : Q, IsEmpty (a ⟶ b)] (d : Q → ℕ) :
    nilpotentKacZeroVal Q d = if d default = 1 then 1 else 0 := by
  rw [nilpotentKacZeroVal_def, nilpotentKacLaurent_of_unique_isEmpty]
  split_ifs <;> simp

end NilpotentKacUniqueIsEmpty

end Quiver
