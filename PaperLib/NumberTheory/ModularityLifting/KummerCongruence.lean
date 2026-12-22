module

public import PaperLib.NumberTheory.ModularityLifting.KummerUnit
import PaperLib.NumberTheory.ModularityLifting.TruncatedExponential

import Mathlib.Data.Nat.Choose.Dvd
public import Mathlib.NumberTheory.Bernoulli
import Mathlib.NumberTheory.NumberField.Cyclotomic.Ideal

/-!
# Kummer's Congruence for Cyclotomic Units

This module proves `Iwasawa.kummerUnit_sub_one_mem_prime_pow`: for a prime `p ≥ 5` and an integer
`2 ≤ k ≤ p - 3` such that `(p : ℤ) ∣ (bernoulli k).num`, the Kummer unit `η_k = kummerUnit p hp3 k`
satisfies `η_k ≡ 1 (mod (ζ_p - 1)^p)` in `𝓞 (CyclotomicField p ℚ)`.
-/

open scoped NumberField Polynomial
open NumberField IsCyclotomicExtension.Rat

@[expose] public section

namespace Iwasawa

/-! ### 1. Kummer Congruence `p ∣ B_k.num → η_k ≡ 1 (mod (ζ_p - 1)^p)` -/

private lemma sum_zmod_units_pow_eq_zero {p : ℕ} [Fact p.Prime] {d : ℤ}
    (hd_ne : ¬ ((p - 1 : ℕ) : ℤ) ∣ d) :
    ∑ b : (ZMod p)ˣ, ((b : (ZMod p)ˣ) ^ d : (ZMod p)ˣ).val = 0 := by
  let g := kummerPrimitiveRoot p
  have hgd_ne : g ^ d ≠ 1 := by
    intro h
    have hdvd : (orderOf g : ℤ) ∣ d := orderOf_dvd_iff_zpow_eq_one.mpr h
    rw [orderOf_kummerPrimitiveRoot p] at hdvd
    exact hd_ne hdvd
  have hmul :
      ((g ^ d : (ZMod p)ˣ) : ZMod p) *
          (∑ b : (ZMod p)ˣ, ((b ^ d : (ZMod p)ˣ) : ZMod p)) =
        ∑ b : (ZMod p)ˣ, ((b ^ d : (ZMod p)ˣ) : ZMod p) := by
    rw [Finset.mul_sum]
    refine Fintype.sum_equiv (Equiv.mulLeft g) _ _ fun b ↦ ?_
    simp [mul_zpow]
  have hsub : (((g ^ d : (ZMod p)ˣ) : ZMod p) - 1) *
      (∑ b : (ZMod p)ˣ, ((b ^ d : (ZMod p)ˣ) : ZMod p)) = 0 := by
    linear_combination hmul
  exact (mul_eq_zero.mp hsub).resolve_left
    (sub_ne_zero.mpr fun h ↦ hgd_ne (Units.ext h))

private lemma pow_prime_sub_one_mem_prime_pow {p : ℕ} [hp : Fact p.Prime]
    [IsCyclotomicExtension {p} ℚ (CyclotomicField p ℚ)] (hp3 : 3 ≤ p)
    {w : 𝓞 (CyclotomicField p ℚ)}
    (hw : w ^ p - 1 ∈
      Ideal.span {(IsCyclotomicExtension.zeta_spec p ℚ (CyclotomicField p ℚ)).toInteger - 1}) :
    w ^ p - 1 ∈
      Ideal.span {((IsCyclotomicExtension.zeta_spec p ℚ (CyclotomicField p ℚ)).toInteger -
        1) ^ p} := by
  let K := CyclotomicField p ℚ
  let hζ := IsCyclotomicExtension.zeta_spec p ℚ K
  let π : 𝓞 K := hζ.toInteger - 1
  have hp_mem : (p : 𝓞 K) ∈ Ideal.span {π ^ (p - 1)} := by
    rw [Ideal.mem_span_singleton]
    exact (IsCyclotomicExtension.Rat.associated_zeta_sub_one_pow_prime p hζ).dvd
  have hπ_dvd_p : π ∣ (p : 𝓞 K) := by
    rw [Ideal.mem_span_singleton] at hp_mem
    exact dvd_trans (dvd_pow_self π (by omega)) hp_mem
  -- First show `π ∣ w - 1` because `(w - 1)^p ≡ w^p - 1 ≡ 0 (mod π)` and `π` is prime.
  have hπ_dvd_wsub : π ∣ w - 1 := by
    have hpow : π ∣ (w - 1) ^ p := by
      have hexp : (w - 1) ^ p - (w ^ p - 1) =
          ∑ j ∈ Finset.Ico 1 p,
            (-1 : 𝓞 K) ^ (p - j) * ((p.choose j : ℕ) : 𝓞 K) * w ^ j := by
        have hneg1 : (-1 : 𝓞 K) ^ p = -1 := (hp.out.odd_of_ne_two (by omega)).neg_one_pow
        have hsub_eq : (w - 1) ^ p = (w + (-1 : 𝓞 K)) ^ p := by ring
        rw [hsub_eq]
        have hbin2 := add_pow w (-1 : 𝓞 K) p
        rw [Finset.sum_range_succ] at hbin2
        have h0mem : (0 : ℕ) ∈ Finset.range p := Finset.mem_range.mpr hp.out.pos
        rw [← Finset.add_sum_erase _ _ h0mem] at hbin2
        have herase : (Finset.range p).erase 0 = Finset.Ico 1 p := by
          ext j; simp only [Finset.mem_erase, Finset.mem_range, Finset.mem_Ico]; omega
        rw [herase] at hbin2
        simp only [Nat.choose_self, Nat.cast_one, pow_zero, mul_one, tsub_self,
          Nat.choose_zero_right, one_mul, tsub_zero, hneg1] at hbin2
        have hterm : ∑ j ∈ Finset.Ico 1 p,
            w ^ j * (-1 : 𝓞 K) ^ (p - j) * (p.choose j : 𝓞 K) =
            ∑ j ∈ Finset.Ico 1 p,
              (-1 : 𝓞 K) ^ (p - j) * (p.choose j : 𝓞 K) * w ^ j :=
          Finset.sum_congr rfl fun j _ ↦ by ring
        rw [hterm] at hbin2
        linear_combination hbin2
      have hdvd_sum : π ∣ (w - 1) ^ p - (w ^ p - 1) := by
        rw [hexp]
        refine Finset.dvd_sum fun j hj ↦ ?_
        have hj1 : 1 ≤ j := (Finset.mem_Ico.mp hj).1
        have hjp : j < p := (Finset.mem_Ico.mp hj).2
        have hp_cho : (p : 𝓞 K) ∣ (p.choose j : 𝓞 K) :=
          Nat.cast_dvd_cast (hp.out.dvd_choose_self (by omega) hjp)
        exact dvd_mul_of_dvd_left (dvd_mul_of_dvd_right (dvd_trans hπ_dvd_p hp_cho) _) _
      have hw_dvd : π ∣ w ^ p - 1 := Ideal.mem_span_singleton.mp hw
      have hsum := dvd_add hdvd_sum hw_dvd
      simpa using hsum
    exact hζ.zeta_sub_one_prime'.dvd_of_dvd_pow hpow
  -- Write `w = 1 + π * z` and expand `(1 + π * z)^p - 1`.
  obtain ⟨z, hz⟩ := hπ_dvd_wsub
  have hw_eq : w = π * z + 1 := by linear_combination hz
  rw [Ideal.mem_span_singleton, hw_eq, add_pow, Finset.sum_range_succ']
  simp only [Nat.choose_zero_right, Nat.cast_one, pow_zero, one_pow, mul_one, tsub_zero]
  rw [add_sub_cancel_right]
  refine Finset.dvd_sum fun j hj ↦ ?_
  have hj_lt : j < p := Finset.mem_range.mp hj
  rcases eq_or_ne (j + 1) p with hjp | hjp
  · rw [hjp, mul_pow, Nat.choose_self, Nat.cast_one, mul_one]
    exact dvd_mul_right _ _
  · have hp_cho : (p : 𝓞 K) ∣ (p.choose (j + 1) : 𝓞 K) :=
      Nat.cast_dvd_cast (hp.out.dvd_choose_self (Nat.succ_ne_zero j) (by omega))
    have hπ_cho : π ^ (p - 1) ∣ (p.choose (j + 1) : 𝓞 K) :=
      dvd_trans (Ideal.mem_span_singleton.mp hp_mem) hp_cho
    have hπ_pow : π ∣ (π * z) ^ (j + 1) := by
      rw [pow_succ', mul_assoc]; exact dvd_mul_right _ _
    have hmul : π ^ p ∣ (π * z) ^ (j + 1) * (p.choose (j + 1) : 𝓞 K) := by
      rw [show π ^ p = π * π ^ (p - 1) by rw [← pow_succ', Nat.sub_add_cancel hp.out.one_lt.le]]
      exact mul_dvd_mul hπ_pow hπ_cho
    simpa [one_pow, mul_one] using hmul

private lemma realRingOfIntegersMap_unit_smul {p : ℕ} [Fact p.Prime]
    (σ : @AlgEquiv ℚ (CyclotomicField p ℚ) (CyclotomicField p ℚ)
      _ _ _ _ Algebra.toSMul Algebra.toSMul)
    (u : (𝓞 (realCyclotomicField p))ˣ) :
    realRingOfIntegersMap p
      ((Units.map (MulSemiringAction.toRingEquiv Gal(realCyclotomicField p/ℚ)
        (𝓞 (realCyclotomicField p))
        (AlgEquiv.restrictNormalHom (realCyclotomicField p) σ)).toRingHom u :
          (𝓞 (realCyclotomicField p))ˣ) : 𝓞 (realCyclotomicField p)) =
      σ • realRingOfIntegersMap p (u : 𝓞 (realCyclotomicField p)) := by
  let K := CyclotomicField p ℚ
  let Kp := realCyclotomicField p
  apply NumberField.RingOfIntegers.coe_injective
  change (realRingOfIntegersMap p _ : K) = ((σ • realRingOfIntegersMap p (u : 𝓞 Kp) : 𝓞 K) : K)
  rw [realRingOfIntegersMap_coe]
  have h1 := congrArg (realCyclotomicField p).val
    (integralClosure.coe_smul (AlgEquiv.restrictNormalHom Kp σ) (u : 𝓞 Kp))
  have h2 := AlgEquiv.restrictNormalHom_apply Kp σ ((u : 𝓞 Kp) : Kp)
  have h3 := integralClosure.coe_smul σ (realRingOfIntegersMap p (u : 𝓞 Kp))
  change ((σ • realRingOfIntegersMap p (u : 𝓞 Kp) : 𝓞 K) : K) =
    σ (realRingOfIntegersMap p (u : 𝓞 Kp) : K) at h3
  rw [realRingOfIntegersMap_coe] at h3
  exact h1.trans (h2.trans h3.symm)

/-- **Kummer's Congruence**: if `(p : ℤ) ∣ (bernoulli k).num`, then `η_k ≡ 1 (mod (ζ_p - 1)^p)`
in `𝓞 (CyclotomicField p ℚ)`. -/
theorem kummerUnit_sub_one_mem_prime_pow {p : ℕ} [hp : Fact p.Prime]
    [IsCyclotomicExtension {p} ℚ (CyclotomicField p ℚ)]
    (hp3 : 3 ≤ p) (hp5 : 5 ≤ p) {k : ℕ} (hk_ge : 2 ≤ k) (hk_le : k ≤ p - 3)
    (hB : (p : ℤ) ∣ (bernoulli k).num) :
    realRingOfIntegersMap p (kummerUnit p hp3 k : 𝓞 (realCyclotomicField p)) - 1 ∈
      Ideal.span {((IsCyclotomicExtension.zeta_spec p ℚ (CyclotomicField p ℚ)).toInteger -
        1) ^ p} := by
  let K := CyclotomicField p ℚ
  let Kp := realCyclotomicField p
  have : IsAbelianGalois ℚ K := IsCyclotomicExtension.isAbelianGalois {p} ℚ K
  let hζ := IsCyclotomicExtension.zeta_spec p ℚ K
  let π : 𝓞 K := hζ.toInteger - 1
  let ψ : 𝓞 K →+* TruncPoly p (p - 1) := truncExpHom p hp3
  let n0 := p - 3
  let q0 : TruncPoly p (p - 1) →+* TruncPoly p (n0 + 1) :=
    truncCast p (n0 + 1) (p - 1) (by omega)
  let g := kummerPrimitiveRoot p
  -- Step 1: Compute `q0 (ψ (ξ_g))` inside `TruncPoly p (n0 + 1)`.
  let ξgK : (𝓞 K)ˣ := Units.map (realRingOfIntegersMap p).toMonoidHom (cyclotomicUnit p hp3 g)
  have hξg_eq :
      (ξgK : 𝓞 K) * (1 - hζ.toInteger) =
        hζ.toInteger ^ cyclotomicUnitExp p g * (1 - hζ.toInteger ^ (g : ZMod p).val) := by
    apply NumberField.RingOfIntegers.coe_injective
    push_cast
    change (realRingOfIntegersMap p (cyclotomicUnit p hp3 g : 𝓞 Kp) : K) *
        (1 - (hζ.toInteger : K)) =
      (hζ.toInteger : K) ^ cyclotomicUnitExp p g * (1 - (hζ.toInteger : K) ^ (g : ZMod p).val)
    rw [realRingOfIntegersMap_coe]
    exact cyclotomicUnit_coe_mul_one_sub_zeta hp3 g
  have hψ_ξg_mul :
      ψ (ξgK : 𝓞 K) * (-(truncMk p (p - 1) Polynomial.X * truncMk p (p - 1) (expDivXPoly p))) =
        truncSubst p (p - 1) (cyclotomicUnitExp p g : ZMod p) (truncMk p (p - 1) (expPoly p)) *
          (-(truncMk p (p - 1) (Polynomial.C (g : ZMod p) * Polynomial.X) *
            truncSubst p (p - 1) (g : ZMod p) (truncMk p (p - 1) (expDivXPoly p)))) := by
    have h1 := congrArg ψ hξg_eq
    dsimp only [ψ, hζ, K] at h1
    simp only [map_mul, map_sub, map_one, map_pow, truncExpHom_zeta hp3, truncExp_pow] at h1
    rw [ZMod.natCast_zmod_val] at h1
    have hsub1 : 1 - truncMk p (p - 1) (expPoly p) =
        -(truncMk p (p - 1) Polynomial.X * truncMk p (p - 1) (expDivXPoly p)) := by
      have h2 := congrArg (truncMk p (p - 1)) (expPoly_sub_one_eq_X_mul p hp3)
      simp only [map_sub, map_one, map_mul] at h2
      linear_combination -h2
    have hsubg :
        1 - truncSubst p (p - 1) (g : ZMod p) (truncMk p (p - 1) (expPoly p)) =
          -(truncMk p (p - 1) (Polynomial.C (g : ZMod p) * Polynomial.X) *
            truncSubst p (p - 1) (g : ZMod p) (truncMk p (p - 1) (expDivXPoly p))) := by
      have h2 := congrArg (truncSubst p (p - 1) (g : ZMod p)) hsub1
      simp only [map_sub, map_one, map_neg, map_mul] at h2
      rw [h2, truncSubst_mk, Polynomial.X_comp]
    rw [← hsub1, ← hsubg]
    exact h1
  have hq0_ξg_mul :
      q0 (ψ (ξgK : 𝓞 K)) * truncMk p (n0 + 1) (expDivXPoly p) =
        truncMk p (n0 + 1) (Polynomial.C (g : ZMod p)) *
          truncSubst p (n0 + 1) (cyclotomicUnitExp p g : ZMod p) (truncMk p (n0 + 1) (expPoly p)) *
          truncSubst p (n0 + 1) (g : ZMod p) (truncMk p (n0 + 1) (expDivXPoly p)) := by
    have hneg :
        truncMk p (p - 1) Polynomial.X *
            (ψ (ξgK : 𝓞 K) * truncMk p (p - 1) (expDivXPoly p)) =
          truncMk p (p - 1) Polynomial.X *
            (truncMk p (p - 1) (Polynomial.C (g : ZMod p)) *
              truncSubst p (p - 1) (cyclotomicUnitExp p g : ZMod p)
                (truncMk p (p - 1) (expPoly p)) *
              truncSubst p (p - 1) (g : ZMod p) (truncMk p (p - 1) (expDivXPoly p))) := by
      have hC : truncMk p (p - 1) (Polynomial.C (g : ZMod p) * Polynomial.X) =
          truncMk p (p - 1) (Polynomial.C (g : ZMod p)) * truncMk p (p - 1) Polynomial.X :=
        map_mul _ _ _
      rw [hC] at hψ_ξg_mul
      linear_combination -hψ_ξg_mul
    obtain ⟨Pξ, hPξ⟩ := truncMk_surjective p (p - 1) (ψ (ξgK : 𝓞 K))
    rw [← hPξ] at hneg
    have hneg' := congrArg (truncCast p (n0 + 1 + 1) (p - 1) (by omega)) hneg
    simp only [map_mul, truncCast_mk, truncCast_subst] at hneg'
    have hcancel := truncCancelX p (n0 + 1) hneg'
    simp only [map_mul, truncCast_mk, truncCast_subst] at hcancel
    rw [← hPξ, show q0 (truncMk p (p - 1) Pξ) = truncMk p (n0 + 1) Pξ from
      truncCast_mk p (n0 + 1) (p - 1) (by omega) Pξ]
    exact hcancel
  -- Step 2: Compute `truncLogDeriv` of `q0 (ψ (ξ_g))` in `TruncPoly p (p - 3)`.
  have hF_inv : truncMk p (n0 + 1) (expDivXPoly p) * truncMk p (n0 + 1) (bernoulliPoly p) = 1 := by
    have h := congrArg (truncCast p (n0 + 1) (p - 2) (by omega)) (expDivXPoly_mul_bernoulliPoly hp3)
    simpa only [map_mul, map_one, truncCast_mk] using h
  let uF : (TruncPoly p (n0 + 1))ˣ :=
    ⟨truncMk p (n0 + 1) (expDivXPoly p), truncMk p (n0 + 1) (bernoulliPoly p),
      hF_inv, by rw [mul_comm]; exact hF_inv⟩
  let uE : (TruncPoly p (n0 + 1))ˣ :=
    ⟨truncMk p (n0 + 1) (expPoly p),
      truncSubst p (n0 + 1) (-1) (truncMk p (n0 + 1) (expPoly p)),
      by
        have h := congrArg (truncCast p (n0 + 1) (p - 1) (by omega))
          (truncSubst_expPoly_mul (p := p) 1 (-1))
        simp only [map_mul, truncCast_subst, truncCast_mk, add_neg_cancel] at h
        have h1 : truncSubst p (n0 + 1) 1 (truncMk p (n0 + 1) (expPoly p)) =
            truncMk p (n0 + 1) (expPoly p) := by
          rw [truncSubst_mk, truncMk_eq_iff]; intro m _
          rw [Polynomial.comp_C_mul_X_coeff, one_pow, mul_one]
        have h0 : truncSubst p (n0 + 1) 0 (truncMk p (n0 + 1) (expPoly p)) = 1 := by
          rw [truncSubst_mk, ← map_one (truncMk p (n0 + 1)), truncMk_eq_iff]
          intro m hm
          rw [Polynomial.comp_C_mul_X_coeff, coeff_expPoly,
            ite_eq_left_iff.mpr (fun h ↦ absurd (by omega) h)]
          rcases m with _ | m <;> simp [Polynomial.coeff_one, zero_pow (Nat.succ_ne_zero _)]
        rwa [h1, h0] at h,
      by
        have h := congrArg (truncCast p (n0 + 1) (p - 1) (by omega))
          (truncSubst_expPoly_mul (p := p) (-1) 1)
        simp only [map_mul, truncCast_subst, truncCast_mk, neg_add_cancel] at h
        have h1 : truncSubst p (n0 + 1) 1 (truncMk p (n0 + 1) (expPoly p)) =
            truncMk p (n0 + 1) (expPoly p) := by
          rw [truncSubst_mk, truncMk_eq_iff]; intro m _
          rw [Polynomial.comp_C_mul_X_coeff, one_pow, mul_one]
        have h0 : truncSubst p (n0 + 1) 0 (truncMk p (n0 + 1) (expPoly p)) = 1 := by
          rw [truncSubst_mk, ← map_one (truncMk p (n0 + 1)), truncMk_eq_iff]
          intro m hm
          rw [Polynomial.comp_C_mul_X_coeff, coeff_expPoly,
            ite_eq_left_iff.mpr (fun h ↦ absurd (by omega) h)]
          rcases m with _ | m <;> simp [Polynomial.coeff_one, zero_pow (Nat.succ_ne_zero _)]
        rwa [h1, h0] at h⟩
  let uCg : (TruncPoly p (n0 + 1))ˣ :=
    Units.map ((truncMk p (n0 + 1)).comp Polynomial.C).toMonoidHom g
  let uξg : (TruncPoly p (n0 + 1))ˣ := Units.map (q0.comp ψ).toMonoidHom ξgK
  have huξg_eq :
      uξg * uF =
        uCg * Units.map (truncSubst p (n0 + 1) (cyclotomicUnitExp p g : ZMod p)).toMonoidHom uE *
          Units.map (truncSubst p (n0 + 1) (g : ZMod p)).toMonoidHom uF := by
    apply Units.ext
    exact hq0_ξg_mul
  have hlog_Cg : truncLogDeriv p n0 uCg = 0 := by
    rw [truncLogDeriv_def]
    change _ * truncDeriv p n0 (truncMk p (n0 + 1) (Polynomial.C (g : ZMod p))) = 0
    rw [truncDeriv_mk, Polynomial.derivative_C, map_zero, mul_zero]
  have hlog_uE : truncLogDeriv p n0 uE = 1 := by
    rw [truncLogDeriv_def]
    change truncCast p n0 (n0 + 1) (Nat.le_succ n0)
        (truncSubst p (n0 + 1) (-1) (truncMk p (n0 + 1) (expPoly p))) *
      truncDeriv p n0 (truncMk p (n0 + 1) (expPoly p)) = 1
    rw [truncDeriv_mk]
    have hderiv : truncMk p n0 (expPoly p).derivative = truncMk p n0 (expPoly p) := by
      rw [truncMk_eq_iff]
      intro m hm
      rw [Polynomial.coeff_derivative, coeff_expPoly, coeff_expPoly,
        ite_eq_left_iff.mpr (fun h ↦ absurd (by omega : m + 1 < p - 1) h),
        ite_eq_left_iff.mpr (fun h ↦ absurd (by omega : m < p - 1) h),
        Nat.factorial_succ, Nat.cast_mul, mul_inv]
      have hm1_ne : ((m + 1 : ℕ) : ZMod p) ≠ 0 := by
        intro h0
        have := Nat.le_of_dvd (Nat.succ_pos m) ((ZMod.natCast_eq_zero_iff _ _).mp h0); omega
      calc ((m + 1 : ℕ) : ZMod p)⁻¹ * (m.factorial : ZMod p)⁻¹ * ((m : ZMod p) + 1)
          = (((m + 1 : ℕ) : ZMod p) * ((m + 1 : ℕ) : ZMod p)⁻¹) * (m.factorial : ZMod p)⁻¹ := by
            push_cast; ring
        _ = _ := by rw [mul_inv_cancel₀ hm1_ne, one_mul]
    rw [hderiv, truncCast_subst, truncCast_mk]
    have hmul := congrArg (truncCast p n0 (n0 + 1) (Nat.le_succ n0)) uE.inv_mul
    simpa [uE, truncCast_subst, truncCast_mk] using hmul
  have hlog_uF : truncLogDeriv p n0 uF =
      truncMk p n0
        (Polynomial.C (2 : ZMod p)⁻¹ +
          ∑ n ∈ Finset.Ico 2 (p - 2),
            Polynomial.monomial (n - 1) (bernoulliModP p n * (n.factorial : ZMod p)⁻¹)) :=
    truncLogDeriv_expDivX hp5 uF rfl
  have hlog_ξg : truncLogDeriv p n0 uξg =
      truncMk p n0
        (∑ n ∈ Finset.Ico 2 (p - 2),
          Polynomial.monomial (n - 1)
            (bernoulliModP p n * (n.factorial : ZMod p)⁻¹ * ((g : ZMod p) ^ n - 1))) := by
    have h1 := congrArg (truncLogDeriv p n0) huξg_eq
    rw [truncLogDeriv_mul, truncLogDeriv_mul, truncLogDeriv_mul, hlog_Cg, zero_add,
      truncLogDeriv_subst, hlog_uE, map_one, mul_one, truncLogDeriv_subst, hlog_uF] at h1
    have h2 : truncLogDeriv p n0 uξg =
        truncMk p n0 (Polynomial.C (cyclotomicUnitExp p g : ZMod p)) +
          truncMk p n0 (Polynomial.C (g : ZMod p)) *
            truncSubst p n0 (g : ZMod p) (truncMk p n0
              (Polynomial.C (2 : ZMod p)⁻¹ +
                ∑ n ∈ Finset.Ico 2 (p - 2),
                  Polynomial.monomial (n - 1) (bernoulliModP p n * (n.factorial : ZMod p)⁻¹))) -
          truncMk p n0
            (Polynomial.C (2 : ZMod p)⁻¹ +
              ∑ n ∈ Finset.Ico 2 (p - 2),
                Polynomial.monomial (n - 1) (bernoulliModP p n * (n.factorial : ZMod p)⁻¹)) := by
      linear_combination h1
    rw [h2, truncSubst_mk, ← map_mul, ← map_add, ← map_sub, truncMk_eq_iff]
    intro m hm
    simp only [Polynomial.coeff_sub, Polynomial.coeff_add, Polynomial.coeff_C_mul,
      Polynomial.comp_C_mul_X_coeff]
    rcases m with _ | m
    · simp only [pow_zero, mul_one, Polynomial.coeff_C_zero, Polynomial.finsetSum_coeff,
        Polynomial.coeff_monomial_apply]
      have hz : ∀ (f : ℕ → ZMod p),
          (∑ n ∈ Finset.Ico 2 (p - 2), if 0 = n - 1 then f n else 0) = 0 := fun f ↦
        Finset.sum_eq_zero fun n hn ↦
          ite_eq_right_iff.mpr (fun h ↦ by have := (Finset.mem_Ico.mp hn).1; omega)
      rw [hz, hz, add_zero]
      have h2_ne : (2 : ZMod p) ≠ 0 := by
        intro h0
        have := Nat.le_of_dvd (by decide) ((ZMod.natCast_eq_zero_iff 2 p).mp (by simpa using h0))
        omega
      have he_eq : 2 * (cyclotomicUnitExp p g : ZMod p) = 1 - (g : ZMod p) := by
        simpa [Nat.cast_mul, Nat.cast_ofNat] using two_mul_cyclotomicUnitExp_cast hp3 g
      apply mul_left_cancel₀ h2_ne
      rw [mul_zero, mul_sub, mul_add, he_eq]
      calc 1 - (g : ZMod p) + 2 * ((g : ZMod p) * (2 : ZMod p)⁻¹) - 2 * (2 : ZMod p)⁻¹
          = 1 - (g : ZMod p) + (g : ZMod p) * (2 * (2 : ZMod p)⁻¹) - (2 * (2 : ZMod p)⁻¹) := by
            ring
        _ = 0 := by rw [mul_inv_cancel₀ h2_ne]; ring
    · simp only [Polynomial.coeff_C, ite_eq_right_iff.mpr (fun h ↦ absurd h (Nat.succ_ne_zero m)),
        zero_add, Polynomial.finsetSum_coeff, Polynomial.coeff_monomial_apply]
      rw [Finset.sum_mul, Finset.mul_sum, ← Finset.sum_sub_distrib]
      refine Finset.sum_congr rfl fun n hn ↦ ?_
      split_ifs with heq
      · have hn_eq : n = m + 2 := by have := (Finset.mem_Ico.mp hn).1; omega
        rw [hn_eq, pow_succ', pow_succ']; ring
      · ring
  -- Step 3: Compute `truncLogDeriv` of `q0 (ψ (η_k))` and deduce it is `0` when `p ∣ B_k.num`.
  let ηK : (𝓞 K)ˣ := Units.map (realRingOfIntegersMap p).toMonoidHom (kummerUnit p hp3 k)
  let uη : (TruncPoly p (n0 + 1))ˣ := Units.map (q0.comp ψ).toMonoidHom ηK
  have hlog_η_zero : truncLogDeriv p n0 uη = 0 := by
    have hη_expand :
        uη = (∏ b : (ZMod p)ˣ,
          (Units.map (truncSubst p (n0 + 1) (b : ZMod p)).toMonoidHom uξg) ^
            (((b : ZMod p) ^ (p - 1 - k)).val)) ^ (p - 1) := by
      dsimp only [uη, ηK]
      rw [kummerUnit_eq_pow, kummerRawUnit_def]
      simp only [map_pow, map_prod]
      congr 1
      refine Finset.prod_congr rfl fun b _ ↦ ?_
      congr 1
      apply Units.ext
      change q0 (ψ (realRingOfIntegersMap p
        ((Units.map (MulSemiringAction.toRingEquiv Gal(Kp/ℚ) (𝓞 Kp)
          (AlgEquiv.restrictNormalHom Kp ((galEquivZMod p K).symm b))).toRingHom
          (cyclotomicUnit p hp3 g) : (𝓞 Kp)ˣ) : 𝓞 Kp))) =
        truncSubst p (n0 + 1) (b : ZMod p) (q0 (ψ (ξgK : 𝓞 K)))
      rw [realRingOfIntegersMap_unit_smul]
      change q0 (truncExpHom p hp3 (((galEquivZMod p K).symm b) • (ξgK : 𝓞 K))) = _
      rw [truncExpHom_gal hp3, MulEquiv.apply_symm_apply]
      exact truncCast_subst p (n0 + 1) (p - 1) (by omega) (b : ZMod p) (ψ (ξgK : 𝓞 K))
    rw [hη_expand, truncLogDeriv_pow, truncLogDeriv_prod]
    simp_rw [truncLogDeriv_pow, truncLogDeriv_subst, hlog_ξg, truncSubst_mk]
    -- Show each coefficient `m < n0` of the sum is `0`.
    have hsum_poly :
        (∑ b : (ZMod p)ˣ,
          ((((b : ZMod p) ^ (p - 1 - k)).val : TruncPoly p n0) *
            (truncMk p n0 (Polynomial.C (b : ZMod p)) *
              truncMk p n0 ((∑ n ∈ Finset.Ico 2 (p - 2),
                Polynomial.monomial (n - 1)
                  (bernoulliModP p n * (n.factorial : ZMod p)⁻¹ * ((g : ZMod p) ^ n - 1))).comp
                (Polynomial.C (b : ZMod p) * Polynomial.X))))) = 0 := by
      have hcast : ∀ b : (ZMod p)ˣ,
          ((((b : ZMod p) ^ (p - 1 - k)).val : TruncPoly p n0)) =
            truncMk p n0 (Polynomial.C ((b : ZMod p) ^ (p - 1 - k))) := by
        intro b
        rw [← map_natCast (truncMk p n0), ← map_natCast Polynomial.C, ZMod.natCast_zmod_val]
      simp_rw [hcast, ← map_mul, ← map_sum]
      rw [← map_zero (truncMk p n0), truncMk_eq_iff]
      intro m hm
      rw [Polynomial.coeff_zero, Polynomial.finsetSum_coeff]
      simp only [Polynomial.coeff_C_mul, Polynomial.comp_C_mul_X_coeff, Polynomial.finsetSum_coeff,
        Polynomial.coeff_monomial_apply]
      -- Collapse the inner `n`-sum to the unique term `n = m + 1` (if `m ≥ 1`).
      rcases m with _ | m
      · refine Finset.sum_eq_zero fun b _ ↦ ?_
        have h0 : (∑ n ∈ Finset.Ico 2 (p - 2),
            if 0 = n - 1 then bernoulliModP p n * (n.factorial : ZMod p)⁻¹ *
              ((g : ZMod p) ^ n - 1) else 0) = 0 :=
          Finset.sum_eq_zero fun n hn ↦
            ite_eq_right_iff.mpr (fun h ↦ by have := (Finset.mem_Ico.mp hn).1; omega)
        simp [h0]
      · have hinner :
            (∑ n ∈ Finset.Ico 2 (p - 2),
              if m + 1 = n - 1 then bernoulliModP p n * (n.factorial : ZMod p)⁻¹ *
                ((g : ZMod p) ^ n - 1) else 0) =
            bernoulliModP p (m + 2) * ((m + 2).factorial : ZMod p)⁻¹ *
              ((g : ZMod p) ^ (m + 2) - 1) := by
          rw [Finset.sum_eq_single (m + 2)]
          · simp
          · intro n hn hne
            have hn2 : 2 ≤ n := (Finset.mem_Ico.mp hn).1
            exact ite_eq_right_iff.mpr (fun h ↦ by omega)
          · intro hmem
            exact absurd (Finset.mem_Ico.mpr ⟨by omega, by omega⟩) hmem
        simp_rw [hinner]
        have hpull :
            ∑ b : (ZMod p)ˣ,
              (b : ZMod p) ^ (p - 1 - k) * ((b : ZMod p) *
                (bernoulliModP p (m + 2) * ((m + 2).factorial : ZMod p)⁻¹ *
                  ((g : ZMod p) ^ (m + 2) - 1) * (b : ZMod p) ^ (m + 1))) =
            (∑ b : (ZMod p)ˣ, ((b ^ ((m + 2 : ℤ) - (k : ℤ)) : (ZMod p)ˣ) : ZMod p)) *
              (bernoulliModP p (m + 2) * ((m + 2).factorial : ZMod p)⁻¹ *
                ((g : ZMod p) ^ (m + 2) - 1)) := by
          rw [Finset.sum_mul]
          refine Finset.sum_congr rfl fun b _ ↦ ?_
          have hb_pow :
              (b : ZMod p) ^ (p - 1 - k) * (b : ZMod p) * (b : ZMod p) ^ (m + 1) =
                ((b ^ ((m + 2 : ℤ) - (k : ℤ)) : (ZMod p)ˣ) : ZMod p) := by
            have h1 : (b : ZMod p) ^ (p - 1 - k) * (b : ZMod p) * (b : ZMod p) ^ (m + 1) =
                ((b ^ ((p - 1 - k) + 1 + (m + 1)) : (ZMod p)ˣ) : ZMod p) := by
              simp only [Units.val_pow_eq_pow_val]; ring
            rw [h1]
            congr 1
            rw [← zpow_natCast]
            have hdiff : (((p - 1 - k) + 1 + (m + 1) : ℕ) : ℤ) =
                ((m + 2 : ℤ) - (k : ℤ)) + ((p - 1 : ℕ) : ℤ) := by omega
            rw [hdiff, zpow_add, zpow_natCast]
            have hcard : b ^ (p - 1) = 1 :=
              Units.ext (by simpa using ZMod.pow_card_sub_one_eq_one b.ne_zero)
            rw [hcard, mul_one]
          rw [← hb_pow]; ring
        rw [hpull]
        by_cases hmk : m + 2 = k
        · rw [hmk]
          have hBk : bernoulliModP p k = 0 := bernoulliModP_eq_zero_of_dvd_num hB
          simp [hBk]
        · have hndvd : ¬ ((p - 1 : ℕ) : ℤ) ∣ ((m + 2 : ℤ) - (k : ℤ)) := by
            intro hdvd
            have habs : Int.natAbs ((m + 2 : ℤ) - (k : ℤ)) < p - 1 := by omega
            have hne0 : ((m + 2 : ℤ) - (k : ℤ)) ≠ 0 := by omega
            have hpos : 0 < Int.natAbs ((m + 2 : ℤ) - (k : ℤ)) := Int.natAbs_pos.mpr hne0
            have hdvd_nat : p - 1 ∣ Int.natAbs ((m + 2 : ℤ) - (k : ℤ)) :=
              Int.ofNat_dvd_left.mp hdvd
            exact Nat.not_lt.mpr (Nat.le_of_dvd hpos hdvd_nat) habs
          rw [sum_zmod_units_pow_eq_zero hndvd, zero_mul]
    rw [hsum_poly, mul_zero]
  -- Step 4: `truncLogDeriv = 0` plus constant term `1` implies `q0 (ψ (η_k)) = 1`.
  obtain ⟨Pη, hPη⟩ := truncMk_surjective p (p - 1) (ψ (ηK : 𝓞 K))
  have hPη_const : Pη.coeff 0 = 1 := by
    let vK : (𝓞 K)ˣ := Units.map (realRingOfIntegersMap p).toMonoidHom (kummerRawUnit p hp3 k)
    obtain ⟨Pv, hPv⟩ := truncMk_surjective p (p - 1) (ψ (vK : 𝓞 K))
    have hpow_eq : truncMk p (p - 1) Pη = truncMk p (p - 1) (Pv ^ (p - 1)) := by
      rw [hPη, map_pow, hPv]
      have hηv : (ηK : 𝓞 K) = (vK : 𝓞 K) ^ (p - 1) := by
        simp [ηK, vK, kummerUnit_eq_pow]
      rw [hηv, map_pow]
    rw [truncMk_eq_iff] at hpow_eq
    have h0 := hpow_eq 0 (by omega)
    rw [Polynomial.coeff_zero_eq_eval_zero, Polynomial.coeff_zero_eq_eval_zero,
      Polynomial.eval_pow] at h0
    have hv_ne : Pv.eval 0 ≠ 0 := by
      -- `ψ (vK)` is a unit in `TruncPoly p (p - 1)`, so its constant term is nonzero.
      obtain ⟨Pv', hPv'⟩ := truncMk_surjective p (p - 1) (ψ ((vK⁻¹ : (𝓞 K)ˣ) : 𝓞 K))
      have h1 : truncMk p (p - 1) (Pv * Pv') = truncMk p (p - 1) 1 := by
        rw [map_mul, hPv, hPv', ← map_mul, ← Units.val_mul, mul_inv_cancel, Units.val_one,
          map_one, map_one]
      rw [truncMk_eq_iff] at h1
      have h10 := h1 0 (by omega)
      rw [Polynomial.coeff_zero_eq_eval_zero, Polynomial.eval_mul,
        Polynomial.coeff_zero_eq_eval_zero, Polynomial.eval_one] at h10
      intro hzero; rw [hzero, zero_mul] at h10; exact zero_ne_one h10
    rw [Polynomial.coeff_zero_eq_eval_zero, h0]
    exact ZMod.pow_card_sub_one_eq_one hv_ne
  have hPη_coeffs : ∀ m, 1 ≤ m → m < p - 2 → Pη.coeff m = 0 := by
    intro m hm1 hm2
    have hderiv0 : truncDeriv p n0 (uη : TruncPoly p (n0 + 1)) = 0 := by
      have h := congrArg (truncCast p n0 (n0 + 1) (Nat.le_succ n0) (uη : TruncPoly p (n0 + 1)) * ·)
        hlog_η_zero
      rw [truncLogDeriv_def] at h
      rw [← mul_assoc, ← map_mul, ← Units.val_mul, mul_inv_cancel, Units.val_one, map_one,
        one_mul, mul_zero] at h
      exact h
    have huη_val : (uη : TruncPoly p (n0 + 1)) = truncMk p (n0 + 1) Pη := by
      change q0 (ψ (ηK : 𝓞 K)) = _
      rw [← hPη, truncCast_mk]
    rw [huη_val, truncDeriv_mk, ← map_zero (truncMk p n0), truncMk_eq_iff] at hderiv0
    have hdm := hderiv0 (m - 1) (by omega)
    rw [Polynomial.coeff_derivative, Polynomial.coeff_zero, show m - 1 + 1 = m by omega] at hdm
    have hm_ne : (m : ZMod p) ≠ 0 := by
      intro h0
      have := Nat.le_of_dvd (by omega) ((ZMod.natCast_eq_zero_iff m p).mp h0); omega
    have hmul : Pη.coeff m * (m : ZMod p) = 0 := by
      simpa [show ((m - 1 : ℕ) : ZMod p) + 1 = (m : ZMod p) by
        rw [← Nat.cast_add_one, Nat.sub_add_cancel hm1]] using hdm
    exact (mul_eq_zero.mp hmul).resolve_right hm_ne
  -- Shared Galois eigenspace relation for `σ_g` on `ηK`.
  let σg := (galEquivZMod p K).symm g
  have hσg_eq : galEquivZMod p K σg = g := MulEquiv.apply_symm_apply _ g
  obtain ⟨c, _, hgal_c⟩ := kummerUnit_gal_eigenspace hp3 (by omega : k ≤ p - 1) σg
  have hgal_K :
      σg • (ηK : 𝓞 K) =
        (ηK : 𝓞 K) ^ (((g : ZMod p) ^ k).val) *
          (realRingOfIntegersMap p (c : 𝓞 Kp)) ^ p := by
    have h1 := congrArg (fun u : (𝓞 Kp)ˣ ↦ realRingOfIntegersMap p (u : 𝓞 Kp)) hgal_c
    simp only [Units.val_mul, Units.val_pow_eq_pow_val, map_mul, map_pow] at h1
    rw [realRingOfIntegersMap_unit_smul, hσg_eq] at h1
    exact h1
  -- Step 5: Kill the `(p - 2)`-th coefficient using `σ_g` (since `g^{p-2} ≠ g^k`).
  have hPη_pm2 : Pη.coeff (p - 2) = 0 := by
    have hψ_gal := congrArg ψ hgal_K
    change truncExpHom p hp3 (σg • (ηK : 𝓞 K)) = _ at hψ_gal
    rw [truncExpHom_gal hp3, hσg_eq, map_mul, map_pow, map_pow] at hψ_gal
    obtain ⟨Pc, hPc⟩ := truncMk_surjective p (p - 1) (ψ (realRingOfIntegersMap p (c : 𝓞 Kp)))
    have hPc_pow : truncMk p (p - 1) (Pc ^ p) = truncMk p (p - 1) (Polynomial.C (Pc.coeff 0)) := by
      have hdecomp : Pc = Polynomial.C (Pc.coeff 0) + Polynomial.X * Pc.divX := by
        rw [add_comm]; exact (Polynomial.X_mul_divX_add Pc).symm
      conv_lhs => rw [hdecomp]
      rw [add_pow_char, mul_pow, map_add, map_mul]
      have hXp : truncMk p (p - 1) ((Polynomial.X : (ZMod p)[X]) ^ p) = 0 :=
        truncMk_X_pow_eq_zero_of_le p (p - 1) p (by omega)
      rw [hXp, zero_mul, add_zero, ← Polynomial.C_pow, ZMod.pow_card]
    change truncSubst p (p - 1) (g : ZMod p) (ψ (ηK : 𝓞 K)) =
      ψ (ηK : 𝓞 K) ^ (((g : ZMod p) ^ k).val) *
        ψ (realRingOfIntegersMap p (c : 𝓞 Kp)) ^ p at hψ_gal
    rw [← hPη, ← hPc, ← map_pow, ← map_pow, hPc_pow, truncSubst_mk, ← map_mul,
      truncMk_eq_iff] at hψ_gal
    have hc0 : Pc.coeff 0 = 1 := by
      have h0 := hψ_gal 0 (by omega)
      rw [Polynomial.comp_C_mul_X_coeff, pow_zero, mul_one, hPη_const,
        Polynomial.coeff_zero_eq_eval_zero, Polynomial.eval_mul, Polynomial.eval_pow,
        Polynomial.eval_C, ← Polynomial.coeff_zero_eq_eval_zero, hPη_const, one_pow,
        one_mul] at h0
      exact h0.symm
    have hpm2 := hψ_gal (p - 2) (by omega)
    rw [Polynomial.comp_C_mul_X_coeff, hc0, Polynomial.C_1, mul_one] at hpm2
    -- Compute `(Pη ^ e).coeff (p - 2) = e * Pη.coeff (p - 2)` since all `1 ≤ m < p - 2` vanish.
    have hPη_trunc : truncMk p (p - 1) Pη =
        truncMk p (p - 1) (1 + Polynomial.monomial (p - 2) (Pη.coeff (p - 2))) := by
      rw [truncMk_eq_iff]
      intro m hm
      rw [Polynomial.coeff_add, Polynomial.coeff_one, Polynomial.coeff_monomial_apply]
      rcases eq_or_ne m 0 with rfl | hm0
      · simp [hPη_const, show 0 ≠ p - 2 by omega]
      · rcases eq_or_ne m (p - 2) with rfl | hmp
        · simp [hm0]
        · rw [ite_eq_right_iff.mpr (fun h ↦ absurd h hm0),
            ite_eq_right_iff.mpr (fun h ↦ absurd h hmp), zero_add]
          exact hPη_coeffs m (by omega) (by omega)
    have hpow_trunc : ∀ r : ℕ,
        truncMk p (p - 1) (Pη ^ r) =
          truncMk p (p - 1)
            (1 + Polynomial.monomial (p - 2) ((r : ZMod p) * Pη.coeff (p - 2))) := by
      intro r
      induction r with
      | zero => simp
      | succ r ih =>
        rw [pow_succ, map_mul, ih, hPη_trunc, ← map_mul, truncMk_eq_iff]
        intro m hm
        simp only [add_mul, mul_add, one_mul, mul_one, Polynomial.monomial_mul_monomial,
          Polynomial.coeff_add, Polynomial.coeff_one, Polynomial.coeff_monomial_apply]
        have h2pm : m ≠ p - 2 + (p - 2) := by omega
        rw [ite_eq_right_iff.mpr (fun h ↦ absurd h h2pm), add_zero]
        split_ifs <;> push_cast <;> ring
    have hpow_coeff := (truncMk_eq_iff p (p - 1) _ _).mp
      (hpow_trunc (((g : ZMod p) ^ k).val)) (p - 2) (by omega)
    rw [Polynomial.coeff_add, Polynomial.coeff_one, ite_eq_right_iff.mpr (fun h ↦ by omega),
      zero_add, Polynomial.coeff_monomial_apply, ite_eq_left_iff.mpr (fun h ↦ absurd rfl h),
      ZMod.natCast_zmod_val] at hpow_coeff
    rw [hpow_coeff] at hpm2
    have hsub : ((g : ZMod p) ^ (p - 2) - (g : ZMod p) ^ k) * Pη.coeff (p - 2) = 0 := by
      linear_combination hpm2
    have hg_diff : (g : ZMod p) ^ (p - 2) - (g : ZMod p) ^ k ≠ 0 := by
      intro h0
      have heq : (g : ZMod p) ^ (p - 2) = (g : ZMod p) ^ k := sub_eq_zero.mp h0
      have hpow1 : (g : ZMod p) ^ (p - 2 - k) = 1 := by
        apply mul_left_cancel₀ (pow_ne_zero k g.ne_zero)
        rw [← pow_add, Nat.add_sub_cancel' (by omega), heq, mul_one]
      exact kummerPrimitiveRoot_pow_ne_one (p := p) (k := p - 2 - k) (by omega) (by omega)
        (Units.ext (by simpa using hpow1))
    exact (mul_eq_zero.mp hsub).resolve_left hg_diff
  -- Step 6: Deduce `ηK - 1 ∈ Ideal.span {π^(p - 1)}`.
  have hψ_η1 : ψ ((ηK : 𝓞 K) - 1) = 0 := by
    rw [map_sub, map_one, ← hPη, ← map_one (truncMk p (p - 1)), sub_eq_zero, truncMk_eq_iff]
    intro m hm
    rw [Polynomial.coeff_one]
    rcases eq_or_ne m 0 with rfl | hm0
    · simpa using hPη_const
    · rw [ite_eq_right_iff.mpr (fun h ↦ absurd h hm0)]
      rcases eq_or_ne m (p - 2) with rfl | hmp
      · exact hPη_pm2
      · exact hPη_coeffs m (by omega) (by omega)
  have hη_pm1 : (ηK : 𝓞 K) - 1 ∈ Ideal.span {π ^ (p - 1)} :=
    truncExpHom_ker_pow hp3 (p - 1) le_rfl ((ηK : 𝓞 K) - 1) (by rw [hψ_η1]; exact dvd_zero _)
  -- Step 7: Lift from `π^(p - 1)` to `π^p` using `σ_g` (since `g^0 ≠ g^k`).
  rw [Ideal.mem_span_singleton] at hη_pm1 ⊢
  obtain ⟨y, hy⟩ := hη_pm1
  have hη_eq : (ηK : 𝓞 K) = 1 + π ^ (p - 1) * y := by linear_combination hy
  let cK : 𝓞 K := realRingOfIntegersMap p (c : 𝓞 Kp)
  have hπ_dvd_η1 : π ∣ (ηK : 𝓞 K) - 1 := by
    rw [hy]; exact dvd_mul_of_dvd_left (dvd_pow_self π (by omega)) _
  have hσζ : σg • hζ.toInteger = hζ.toInteger ^ (g : ZMod p).val := by
    apply NumberField.RingOfIntegers.coe_injective
    push_cast
    change σg (IsCyclotomicExtension.zeta p ℚ K) =
      (IsCyclotomicExtension.zeta p ℚ K) ^ (g : ZMod p).val
    rw [galEquivZMod_apply_of_pow_eq p K σg hζ.pow_eq_one, hσg_eq]
  have hπ_dvd_σπ : π ∣ σg • π := by
    have h1 : σg • π = hζ.toInteger ^ (g : ZMod p).val - 1 := by
      dsimp only [π]; rw [smul_sub, smul_one, hσζ]
    rw [h1]
    exact sub_one_dvd_pow_sub_one hζ.toInteger (g : ZMod p).val
  have hcp_mod_π : cK ^ p - 1 ∈ Ideal.span {π} := by
    rw [Ideal.mem_span_singleton]
    have h1 : π ∣ σg • (ηK : 𝓞 K) - 1 := by
      have h := congrArg (σg • ·) hy
      rw [smul_sub, smul_one, smul_mul', smul_pow'] at h
      rw [h]
      exact dvd_mul_of_dvd_left (dvd_trans hπ_dvd_σπ (dvd_pow_self _ (by omega))) _
    have h2 : π ∣ (ηK : 𝓞 K) ^ (((g : ZMod p) ^ k).val) - 1 :=
      dvd_trans hπ_dvd_η1 (sub_one_dvd_pow_sub_one _ _)
    have h3 : π ∣ (ηK : 𝓞 K) ^ (((g : ZMod p) ^ k).val) * (cK ^ p - 1) := by
      have heq : (ηK : 𝓞 K) ^ (((g : ZMod p) ^ k).val) * (cK ^ p - 1) =
          (σg • (ηK : 𝓞 K) - 1) - ((ηK : 𝓞 K) ^ (((g : ZMod p) ^ k).val) - 1) := by
        rw [hgal_K]; ring
      rw [heq]; exact dvd_sub h1 h2
    rcases hζ.zeta_sub_one_prime'.dvd_or_dvd h3 with hbad | hgood
    · exfalso
      have hπ1 : π ∣ (1 : 𝓞 K) := by
        have := dvd_sub hbad h2; simpa using this
      exact hζ.zeta_sub_one_prime'.not_isUnit (isUnit_of_dvd_one hπ1)
    · exact hgood
  have hcp_mod_πp : π ^ p ∣ cK ^ p - 1 :=
    Ideal.mem_span_singleton.mp (pow_prime_sub_one_mem_prime_pow hp3 hcp_mod_π)
  -- Show `σg • (π^(p-1) * y) ≡ π^(p-1) * y (mod π^p)`.
  have hσ_y_mod : π ∣ σg • y - y := by
    let pb1 := hζ.subOneIntegralPowerBasis
    have hy_adjoin : y ∈ Algebra.adjoin ℤ ({π} : Set (𝓞 K)) := by
      have htop := pb1.adjoin_gen_eq_top
      have hgen : pb1.gen = π := by
        apply Subtype.ext
        exact congrArg Subtype.val hζ.subOneIntegralPowerBasis_gen
      rw [hgen] at htop; rw [htop]; trivial
    obtain ⟨f, hf⟩ := Algebra.adjoin_singleton_eq_range_aeval ℤ π ▸ hy_adjoin
    have h1 := congrArg (Polynomial.aeval π) (Polynomial.X_mul_divX_add f).symm
    rw [map_add, map_mul, Polynomial.aeval_X, Polynomial.aeval_C, eq_intCast] at h1
    have hy_split : y = (f.coeff 0 : 𝓞 K) + π * Polynomial.aeval π f.divX := by
      change Polynomial.aeval π f = y at hf
      rw [← hf, h1, add_comm]
    have hsmul_int : σg • (f.coeff 0 : 𝓞 K) = (f.coeff 0 : 𝓞 K) :=
      map_intCast (MulSemiringAction.toRingEquiv _ (𝓞 K) σg) (f.coeff 0)
    rw [hy_split, smul_add, hsmul_int, smul_mul']
    have heq : ((f.coeff 0 : 𝓞 K) + (σg • π) * (σg • Polynomial.aeval π f.divX)) -
        ((f.coeff 0 : 𝓞 K) + π * Polynomial.aeval π f.divX) =
        (σg • π) * (σg • Polynomial.aeval π f.divX) - π * Polynomial.aeval π f.divX := by ring
    rw [heq]
    exact dvd_sub (dvd_mul_of_dvd_left hπ_dvd_σπ _) (dvd_mul_right π _)
  have hσ_πpm1 : π ^ p ∣ (σg • π) ^ (p - 1) - π ^ (p - 1) := by
    have hσπ_eq : σg • π = π * ∑ j ∈ Finset.range (g : ZMod p).val, hζ.toInteger ^ j := by
      dsimp only [π]; rw [smul_sub, smul_one, hσζ, mul_comm, geom_sum_mul]
    let S : 𝓞 K := ∑ j ∈ Finset.range (g : ZMod p).val, hζ.toInteger ^ j
    have hS_mod : π ∣ S - ((g : ZMod p).val : 𝓞 K) := by
      have heq : S - ((g : ZMod p).val : 𝓞 K) =
          ∑ j ∈ Finset.range (g : ZMod p).val, (hζ.toInteger ^ j - 1) := by
        simp [S, Finset.sum_sub_distrib]
      rw [heq]
      exact Finset.dvd_sum fun j _ ↦ sub_one_dvd_pow_sub_one hζ.toInteger j
    have hS_pow : π ∣ S ^ (p - 1) - 1 := by
      have h1 : π ∣ S ^ (p - 1) - ((g : ZMod p).val : 𝓞 K) ^ (p - 1) :=
        dvd_trans hS_mod (sub_dvd_pow_sub_pow S _ (p - 1))
      have h2 : π ∣ ((g : ZMod p).val : 𝓞 K) ^ (p - 1) - 1 := by
        have hmod : (((g : ZMod p).val : ℤ) ^ (p - 1) - 1 : ℤ) % p = 0 := by
          rw [← Int.dvd_iff_emod_eq_zero, ← ZMod.intCast_zmod_eq_zero_iff_dvd]
          push_cast; rw [ZMod.natCast_zmod_val, ZMod.pow_card_sub_one_eq_one g.ne_zero, sub_self]
        obtain ⟨t, ht⟩ := Int.dvd_of_emod_eq_zero hmod
        have hcast : ((g : ZMod p).val : 𝓞 K) ^ (p - 1) - 1 = (p : 𝓞 K) * (t : 𝓞 K) := by
          exact_mod_cast ht
        rw [hcast]
        have hp_dvd_π : π ∣ (p : 𝓞 K) :=
          dvd_trans (dvd_pow_self π (by omega))
            (IsCyclotomicExtension.Rat.associated_zeta_sub_one_pow_prime p hζ).dvd
        exact dvd_mul_of_dvd_left hp_dvd_π _
      simpa using dvd_add h1 h2
    rw [hσπ_eq, mul_pow, show π ^ (p - 1) * S ^ (p - 1) - π ^ (p - 1) =
        π ^ (p - 1) * (S ^ (p - 1) - 1) by ring,
      show π ^ p = π ^ (p - 1) * π by rw [← pow_succ, Nat.sub_add_cancel hp.out.one_lt.le]]
    exact mul_dvd_mul_left _ hS_pow
  have hσ_η_mod : π ^ p ∣ σg • (ηK : 𝓞 K) - (ηK : 𝓞 K) := by
    rw [hη_eq, smul_add, smul_one, smul_mul', smul_pow']
    have heq : (1 + (σg • π) ^ (p - 1) * (σg • y)) - (1 + π ^ (p - 1) * y) =
        ((σg • π) ^ (p - 1) - π ^ (p - 1)) * (σg • y) + π ^ (p - 1) * (σg • y - y) := by ring
    rw [heq]
    refine dvd_add (dvd_mul_of_dvd_left hσ_πpm1 _) ?_
    rw [show π ^ p = π ^ (p - 1) * π by rw [← pow_succ, Nat.sub_add_cancel hp.out.one_lt.le]]
    exact mul_dvd_mul_left _ hσ_y_mod
  -- Show `(ηK)^e ≡ 1 + e * π^(p-1) * y (mod π^p)`.
  let e := ((g : ZMod p) ^ k).val
  have hη_pow_mod : π ^ p ∣ (ηK : 𝓞 K) ^ e - (1 + (e : 𝓞 K) * (π ^ (p - 1) * y)) := by
    rw [hη_eq]
    induction e with
    | zero => simp
    | succ r ih =>
      rw [pow_succ, Nat.cast_succ]
      have hsq : π ^ p ∣ (π ^ (p - 1) * y) * (π ^ (p - 1) * y) := by
        rw [show (π ^ (p - 1) * y) * (π ^ (p - 1) * y) = π ^ (p - 1 + (p - 1)) * (y * y) by
          rw [pow_add]; ring]
        exact dvd_mul_of_dvd_left (pow_dvd_pow π (by omega)) _
      have heq : (1 + π ^ (p - 1) * y) ^ r * (1 + π ^ (p - 1) * y) -
            (1 + ((r : 𝓞 K) + 1) * (π ^ (p - 1) * y)) =
          ((1 + π ^ (p - 1) * y) ^ r - (1 + (r : 𝓞 K) * (π ^ (p - 1) * y))) *
            (1 + π ^ (p - 1) * y) +
          (r : 𝓞 K) * ((π ^ (p - 1) * y) * (π ^ (p - 1) * y)) := by ring
      rw [heq]
      exact dvd_add (dvd_mul_of_dvd_left ih _) (dvd_mul_of_dvd_right hsq _)
  -- Combine to get `π^p ∣ (e - 1) * π^(p-1) * y`.
  have hcomb : π ^ p ∣ ((e : 𝓞 K) - 1) * (π ^ (p - 1) * y) := by
    have heq : ((e : 𝓞 K) - 1) * (π ^ (p - 1) * y) =
        (σg • (ηK : 𝓞 K) - (ηK : 𝓞 K)) -
          ((ηK : 𝓞 K) ^ e * (cK ^ p - 1)) -
          ((ηK : 𝓞 K) ^ e - (1 + (e : 𝓞 K) * (π ^ (p - 1) * y))) := by
      rw [hgal_K, hη_eq]; ring
    rw [heq]
    exact dvd_sub (dvd_sub hσ_η_mod (dvd_mul_of_dvd_right hcp_mod_πp _)) hη_pow_mod
  have hπ_dvd_ey : π ∣ ((e : 𝓞 K) - 1) * y := by
    rw [show π ^ p = π ^ (p - 1) * π by rw [← pow_succ, Nat.sub_add_cancel hp.out.one_lt.le],
      show ((e : 𝓞 K) - 1) * (π ^ (p - 1) * y) = π ^ (p - 1) * (((e : 𝓞 K) - 1) * y) by ring]
      at hcomb
    exact (mul_dvd_mul_iff_left (pow_ne_zero (p - 1) hζ.zeta_sub_one_prime'.ne_zero)).mp hcomb
  have hπ_ndvd_e1 : ¬ π ∣ ((e : 𝓞 K) - 1) := by
    intro hdvd
    have hcast : (((e : ℤ) - 1 : ℤ) : 𝓞 K) = (e : 𝓞 K) - 1 := by simp
    rw [← hcast] at hdvd
    have hp_dvd : (p : ℤ) ∣ (e : ℤ) - 1 :=
      (IsCyclotomicExtension.Rat.zeta_sub_one_dvd_intCast_iff' p hζ).mp hdvd
    have hgk1 : (g : ZMod p) ^ k = 1 := by
      have h0 := (ZMod.intCast_zmod_eq_zero_iff_dvd _ p).mpr hp_dvd
      push_cast at h0
      rw [show (e : ZMod p) = (g : ZMod p) ^ k from ZMod.natCast_zmod_val _] at h0
      exact sub_eq_zero.mp h0
    exact kummerPrimitiveRoot_pow_ne_one (p := p) (k := k) (by omega) (by omega)
      (Units.ext (by simpa using hgk1))
  have hπ_dvd_y : π ∣ y := (hζ.zeta_sub_one_prime'.dvd_or_dvd hπ_dvd_ey).resolve_left hπ_ndvd_e1
  obtain ⟨z, rfl⟩ := hπ_dvd_y
  refine ⟨z, ?_⟩
  change (ηK : 𝓞 K) - 1 = π ^ p * z
  rw [hy, show π ^ p * z = π ^ (p - 1) * (π * z) by
    rw [← mul_assoc, ← pow_succ, Nat.sub_add_cancel hp.out.one_lt.le]]

end Iwasawa
