/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import PaperLib.Analysis.Fourier.BesselHankel.Eigenfunctions

import Mathlib.Analysis.InnerProductSpace.l2Space
import Mathlib.MeasureTheory.Integral.Bochner.Set
import Mathlib.MeasureTheory.Integral.MeanInequalities
import Mathlib.MeasureTheory.Integral.Pi
import Mathlib.MeasureTheory.Integral.Prod
import TauCeti.Probability.Distributions.Gamma.Basic

/-!
# `L²` Uniqueness Bridge for Laguerre–Bessel Functions

Establishes the unified `L²(gammaMeasure ((α + 1)/2) (1/2))` completeness bridge
(`eq_ae_of_integral_laguerreBesselFun_eq`) showing that any `AEStronglyMeasurable` function
`g : PosHalfLine → ℂ` of at most exponential growth `‖g ξ‖ ≤ M * exp (A * ξ.val)` a.e. whose
`besselMeasure1DSub α`-integrals against every `laguerreBesselFun α n` agree with those of
`f : Lp ℂ 2 (besselMeasure1DSub α)` satisfies `g =ᵐ[besselMeasure1DSub α] f`, together with its
`N`-dimensional inductive extension `eq_ae_of_integral_laguerreBesselFunPi_eq`.

Also provides the exponential-weight integrability lemma
`integrable_abs_laguerreBesselFun_mul_exp` and the unitary diagonal sign involution
`signDiagEquiv` on `ℓ²(ι, ℂ)`.

## Main declarations

* `MeasureTheory.signDiagEquiv`, `MeasureTheory.signDiagEquiv_apply`,
  `MeasureTheory.signDiagEquiv_symm`, `MeasureTheory.signDiagEquiv_involutive`,
  `MeasureTheory.signDiagEquiv_single`.
* `MeasureTheory.integrable_abs_laguerreBesselFun_mul_exp`.
* `MeasureTheory.eq_ae_of_integral_laguerreBesselFun_eq`.
* `MeasureTheory.eq_ae_of_integral_laguerreBesselFunPi_eq`.
-/

@[expose] public section

noncomputable section

open Filter MeasureTheory ProbabilityTheory Set Topology
open scoped ENNReal NNReal Nat Real ComplexInnerProductSpace

namespace MeasureTheory

/-! ### 1. Diagonal Sign Involution on `ℓ²(ι, ℂ)` -/

/-- Unitary diagonal sign involution on `lp (fun _ : ι ↦ ℂ) 2` multiplying coordinate `i` by
`(-1 : ℂ) ^ (p i)`. -/
def signDiagEquiv {ι : Type*} (p : ι → ℕ) :
    lp (fun _ : ι ↦ ℂ) 2 ≃ₗᵢ[ℂ] lp (fun _ : ι ↦ ℂ) 2 :=
  let hmem (x : lp (fun _ : ι ↦ ℂ) 2) : Memℓp (fun i : ι ↦ (-1 : ℂ) ^ (p i) * x i) 2 := by
    have hx := lp.memℓp x
    rw [memℓp_gen_iff (by norm_num : (0 : ℝ) < (2 : ℝ≥0∞).toReal)] at hx ⊢
    refine hx.congr fun i ↦ ?_
    rw [norm_mul, norm_pow, norm_neg, norm_one, one_pow, one_mul]
  { toFun := fun x ↦ ⟨fun i ↦ (-1 : ℂ) ^ (p i) * x i, hmem x⟩
    invFun := fun x ↦ ⟨fun i ↦ (-1 : ℂ) ^ (p i) * x i, hmem x⟩
    map_add' := fun x y ↦ by
      ext i
      change (-1 : ℂ) ^ (p i) * (x i + y i) = (-1 : ℂ) ^ (p i) * x i + (-1 : ℂ) ^ (p i) * y i
      ring
    map_smul' := fun c x ↦ by
      ext i
      change (-1 : ℂ) ^ (p i) * (c * x i) = c * ((-1 : ℂ) ^ (p i) * x i)
      ring
    left_inv := fun x ↦ by
      ext i
      change (-1 : ℂ) ^ (p i) * ((-1 : ℂ) ^ (p i) * x i) = x i
      rw [← mul_assoc, ← mul_pow]; norm_num
    right_inv := fun x ↦ by
      ext i
      change (-1 : ℂ) ^ (p i) * ((-1 : ℂ) ^ (p i) * x i) = x i
      rw [← mul_assoc, ← mul_pow]; norm_num
    norm_map' := fun x ↦ by
      change ‖(⟨fun i ↦ (-1 : ℂ) ^ (p i) * x i, hmem x⟩ :
        lp (fun _ : ι ↦ ℂ) 2)‖ = ‖x‖
      rw [lp.norm_eq_tsum_rpow (by norm_num : (0 : ℝ) < (2 : ℝ≥0∞).toReal),
        lp.norm_eq_tsum_rpow (by norm_num : (0 : ℝ) < (2 : ℝ≥0∞).toReal)]
      congr 1
      refine tsum_congr fun i ↦ ?_
      change ‖(-1 : ℂ) ^ (p i) * x i‖ ^ (2 : ℝ≥0∞).toReal = ‖x i‖ ^ (2 : ℝ≥0∞).toReal
      rw [norm_mul, norm_pow, norm_neg, norm_one, one_pow, one_mul] }

/-- Coordinate formula for `signDiagEquiv`. -/
@[simp] theorem signDiagEquiv_apply {ι : Type*} (p : ι → ℕ) (x : lp (fun _ : ι ↦ ℂ) 2) (i : ι) :
    signDiagEquiv p x i = (-1 : ℂ) ^ (p i) * x i := rfl

/-- `signDiagEquiv p` is self-inverse. -/
theorem signDiagEquiv_involutive {ι : Type*} (p : ι → ℕ) (x : lp (fun _ : ι ↦ ℂ) 2) :
    signDiagEquiv p (signDiagEquiv p x) = x := by
  ext i
  rw [signDiagEquiv_apply, signDiagEquiv_apply, ← mul_assoc, ← mul_pow]
  norm_num

/-- `(signDiagEquiv p).symm = signDiagEquiv p`. -/
@[simp] theorem signDiagEquiv_symm {ι : Type*} (p : ι → ℕ) :
    (signDiagEquiv p).symm = signDiagEquiv p := by
  ext x i; rfl

/-- Action of `signDiagEquiv p` on a standard basis vector `lp.single 2 i c`. -/
theorem signDiagEquiv_single {ι : Type*} [DecidableEq ι] (p : ι → ℕ) (i : ι) (c : ℂ) :
    signDiagEquiv p (lp.single 2 i c) = ((-1 : ℂ) ^ (p i)) • lp.single 2 i c := by
  ext j
  rw [signDiagEquiv_apply, FunLike.coe_smul, Pi.smul_apply, smul_eq_mul]
  by_cases hji : j = i
  · subst hji; simp
  · simp [lp.single_apply, hji]

/-! ### 2. Polynomial Change-of-Basis and `gammaMeasure r (1/2)` Helpers -/

private def posHalfLineOfReal (x : ℝ) : PosHalfLine :=
  ⟨if 0 < x then x else 1, Set.mem_Ioi.mpr (by split_ifs with hx <;> [exact hx; exact zero_lt_one])⟩

private def sqrtPosHalfLine (u : ℝ) : PosHalfLine :=
  ⟨if 0 < u then Real.sqrt u else 1,
    Set.mem_Ioi.mpr (by split_ifs with hu <;> [exact Real.sqrt_pos.mpr hu; exact zero_lt_one])⟩

private lemma measurable_posHalfLineOfReal : Measurable posHalfLineOfReal :=
  (Measurable.ite measurableSet_Ioi measurable_id measurable_const).subtype_mk

private lemma measurable_sqrtPosHalfLine : Measurable sqrtPosHalfLine :=
  (Measurable.ite measurableSet_Ioi Real.continuous_sqrt.measurable measurable_const).subtype_mk

private lemma polynomial_eq_sum_basis {Q : ℕ → Polynomial ℝ}
    (hdeg : ∀ k, (Q k).natDegree = k) (hle : ∀ k, (Q k).leadingCoeff ≠ 0) :
    ∀ (d : ℕ) (p : Polynomial ℝ), p.natDegree ≤ d →
      ∃ c : ℕ → ℝ, p = ∑ k ∈ Finset.range (d + 1), Polynomial.C (c k) * Q k := by
  intro d
  induction d with
  | zero =>
    intro p hp
    have h0 : (Q 0).natDegree = 0 := hdeg 0
    have hQ0 : Q 0 = Polynomial.C (Q 0).leadingCoeff := by
      rw [Polynomial.leadingCoeff, h0]
      exact Polynomial.eq_C_of_natDegree_eq_zero h0
    have hp0 : p = Polynomial.C (p.coeff 0) :=
      Polynomial.eq_C_of_natDegree_eq_zero (Nat.eq_zero_of_le_zero hp)
    refine ⟨fun _ ↦ p.coeff 0 / (Q 0).leadingCoeff, ?_⟩
    rw [Finset.sum_range_one]
    dsimp only
    nth_rw 2 [hQ0]
    rw [← map_mul, div_mul_cancel₀ _ (hle 0), ← hp0]
  | succ d ih =>
    intro p hp
    set a : ℝ := p.coeff (d + 1) / (Q (d + 1)).leadingCoeff
    set q : Polynomial ℝ := p - Polynomial.C a * Q (d + 1)
    have hq_deg : q.natDegree ≤ d := by
      refine Polynomial.natDegree_le_iff_coeff_eq_zero.mpr fun m hm ↦ ?_
      rcases eq_or_lt_of_le (Nat.succ_le_of_lt hm) with rfl | hgt
      · simp only [q, Polynomial.coeff_sub, Polynomial.coeff_C_mul]
        have hlc : (Q (d + 1)).coeff (d + 1) = (Q (d + 1)).leadingCoeff := by
          rw [Polynomial.leadingCoeff, hdeg (d + 1)]
        rw [hlc]; dsimp [a]; rw [div_mul_cancel₀ _ (hle (d + 1)), sub_self]
      · simp only [q, Polynomial.coeff_sub, Polynomial.coeff_C_mul]
        have hp0 : p.coeff m = 0 := Polynomial.coeff_eq_zero_of_natDegree_lt (lt_of_le_of_lt hp hgt)
        have hQ0 : (Q (d + 1)).coeff m = 0 :=
          Polynomial.coeff_eq_zero_of_natDegree_lt (by rw [hdeg (d + 1)]; exact hgt)
        rw [hp0, hQ0, mul_zero, sub_zero]
    obtain ⟨c, hc⟩ := ih q hq_deg
    refine ⟨fun k ↦ if k = d + 1 then a else c k, ?_⟩
    rw [Finset.sum_range_succ]
    dsimp only
    rw [ite_eq_left rfl]
    have hsum : ∑ k ∈ Finset.range (d + 1),
        Polynomial.C (if k = d + 1 then a else c k) * Q k = q := by
      rw [hc]
      refine Finset.sum_congr rfl fun k hk ↦ ?_
      have hne : k ≠ d + 1 := (Finset.mem_range.mp hk).ne
      rw [ite_eq_right hne]
    rw [hsum]; dsimp [q]; ring

private theorem memLp_gammaHalf_of_orthonormalLaguerrePoly {r : ℝ} (hr : 0 < r) (k : ℕ) :
    MemLp (fun u : ℝ ↦ (((Polynomial.orthonormalLaguerrePoly r 1 k).eval u : ℝ) : ℂ))
      2 (gammaMeasure r (1 / 2)) := by
  have hrate : (0 : ℝ) < 1 / 2 := by norm_num
  have hQdeg (j : ℕ) : (Polynomial.orthonormalLaguerrePoly r (1 / 2) j).natDegree = j :=
    Polynomial.natDegree_orthonormalLaguerrePoly hr hrate j
  have hQlc (j : ℕ) : (Polynomial.orthonormalLaguerrePoly r (1 / 2) j).leadingCoeff ≠ 0 := by
    refine Polynomial.leadingCoeff_ne_zero.mpr fun h0 ↦ ?_
    have hd := Polynomial.degree_orthonormalLaguerrePoly hr hrate j
    rw [h0, Polynomial.degree_zero] at hd
    exact absurd hd (by simp)
  obtain ⟨c, hc⟩ := polynomial_eq_sum_basis hQdeg hQlc
    (Polynomial.orthonormalLaguerrePoly r 1 k).natDegree
    (Polynomial.orthonormalLaguerrePoly r 1 k) le_rfl
  have heq : (fun u : ℝ ↦ (((Polynomial.orthonormalLaguerrePoly r 1 k).eval u : ℝ) : ℂ)) =
      fun u : ℝ ↦ ∑ j ∈ Finset.range ((Polynomial.orthonormalLaguerrePoly r 1 k).natDegree + 1),
        (c j : ℂ) * (((Polynomial.orthonormalLaguerrePoly r (1 / 2) j).eval u : ℝ) : ℂ) := by
    ext u
    conv_lhs => rw [hc]
    rw [Polynomial.eval_finsetSum, Complex.ofReal_sum]
    refine Finset.sum_congr rfl fun j _ ↦ ?_
    simp [Polynomial.eval_mul, Polynomial.eval_C, Complex.ofReal_mul]
  rw [heq]
  have hterm (j : ℕ) : MemLp (fun u : ℝ ↦ (c j : ℂ) *
      (((Polynomial.orthonormalLaguerrePoly r (1 / 2) j).eval u : ℝ) : ℂ))
      2 (gammaMeasure r (1 / 2)) := by
    have hb : MemLp (fun u : ℝ ↦
        (((Polynomial.orthonormalLaguerrePoly r (1 / 2) j).eval u : ℝ) : ℂ))
        2 (gammaMeasure r (1 / 2)) := by
      have hcoe := Polynomial.coeFn_laguerreHilbertBasis ℂ hr hrate j
      exact (Lp.memLp (Polynomial.laguerreHilbertBasis ℂ hr hrate j)).ae_eq (by
        filter_upwards [hcoe] with u hu; simpa [Complex.coe_algebraMap] using hu)
    exact hb.const_mul (c j : ℂ)
  exact memLp_finsetSum _ fun j _ ↦ hterm j

private lemma gamma_bessel_const_mul {α : ℝ} (hα : -1 < α) :
    ((2 : ℝ) ^ ((α - 1) / 2) * Real.sqrt (2 * Real.Gamma ((α + 1) / 2))) *
      (2 * ((1 / 2 : ℝ) ^ ((α + 1) / 2) / Real.Gamma ((α + 1) / 2))) =
    Real.sqrt (2 / Real.Gamma ((α + 1) / 2)) := by
  set r : ℝ := (α + 1) / 2
  have hr : 0 < r := by dsimp [r]; linarith
  have hΓpos : 0 < Real.Gamma r := Real.Gamma_pos_of_pos hr
  have h2inv : (1 / 2 : ℝ) ^ r = (2 : ℝ) ^ (-r) := by
    rw [one_div, Real.inv_rpow two_pos.le, ← Real.rpow_neg two_pos.le]
  have h2pow : (2 : ℝ) ^ ((α - 1) / 2) * 2 * (2 : ℝ) ^ (-r) = 1 := by
    calc (2 : ℝ) ^ ((α - 1) / 2) * 2 * (2 : ℝ) ^ (-r)
        = (2 : ℝ) ^ (((α - 1) / 2) + 1 + (-r)) := by
          rw [Real.rpow_add two_pos, Real.rpow_add two_pos, Real.rpow_one]
      _ = 1 := by rw [show (α - 1) / 2 + 1 + -r = 0 by dsimp [r]; ring, Real.rpow_zero]
  have hrt : Real.sqrt (2 * Real.Gamma r) / Real.Gamma r = Real.sqrt (2 / Real.Gamma r) := by
    rw [Real.sqrt_mul two_pos.le, Real.sqrt_div two_pos.le, mul_div_assoc]
    congr 1
    have hne : Real.sqrt (Real.Gamma r) ≠ 0 := (Real.sqrt_pos.mpr hΓpos).ne'
    field_simp [hne, hΓpos.ne']
    exact Real.sq_sqrt hΓpos.le
  calc (2 : ℝ) ^ ((α - 1) / 2) * Real.sqrt (2 * Real.Gamma r) *
        (2 * ((1 / 2 : ℝ) ^ r / Real.Gamma r))
      = ((2 : ℝ) ^ ((α - 1) / 2) * 2 * (2 : ℝ) ^ (-r)) *
          (Real.sqrt (2 * Real.Gamma r) / Real.Gamma r) := by rw [h2inv]; ring
    _ = Real.sqrt (2 / Real.Gamma r) := by rw [h2pow, one_mul, hrt]

private lemma integrable_laguerreBesselFun_mul_of_memLp_gammaHalf {α : ℝ} (hα : -1 < α) (n : ℕ)
    {g : PosHalfLine → ℂ} (hg_meas : AEStronglyMeasurable g (besselMeasure1DSub α))
    (hG_mem : MemLp (fun u : ℝ ↦
      if hu : 0 < u then g ⟨Real.sqrt u, Real.sqrt_pos.mpr hu⟩ else 0)
      2 (gammaMeasure ((α + 1) / 2) (1 / 2))) :
    Integrable (fun ξ : PosHalfLine ↦ (laguerreBesselFun α n ξ.val : ℂ) * g ξ)
      (besselMeasure1DSub α) := by
  set r : ℝ := (α + 1) / 2
  have hr : 0 < r := by dsimp [r]; linarith
  have hrate : (0 : ℝ) < 1 / 2 := by norm_num
  have hαr : 2 * r - 1 = α := by dsimp [r]; ring
  set μ : Measure ℝ := gammaMeasure r (1 / 2)
  let G : ℝ → ℂ := fun u ↦ if hu : 0 < u then g ⟨Real.sqrt u, Real.sqrt_pos.mpr hu⟩ else 0
  have hG_prod : Integrable
      (fun u : ℝ ↦ (((Polynomial.orthonormalLaguerrePoly r 1 n).eval u : ℝ) : ℂ) * G u) μ :=
    (memLp_gammaHalf_of_orthonormalLaguerrePoly hr n).integrable_mul hG_mem
  have hmeas_g : AEStronglyMeasurable
      (fun ξ : PosHalfLine ↦ (laguerreBesselFun α n ξ.val : ℂ) * g ξ)
      (besselMeasure1DSub α) :=
    ((Complex.continuous_ofReal.comp ((continuous_laguerreBesselFun α n).comp
      continuous_subtypeVal)).aestronglyMeasurable).mul hg_meas
  refine ⟨hmeas_g, ?_⟩
  set C0 : ℝ := (2 : ℝ) ^ ((α - 1) / 2) * Real.sqrt (2 * Real.Gamma r)
  set C1 : ℝ := 2 * ((1 / 2 : ℝ) ^ r / Real.Gamma r)
  have hΓpos : 0 < Real.Gamma r := Real.Gamma_pos_of_pos hr
  have hC0pos : 0 < C0 := by positivity
  have hc01 : C0 * C1 = Real.sqrt (2 / Real.Gamma r) := gamma_bessel_const_mul hα
  let g' := hg_meas.mk g
  have hg' : g =ᵐ[besselMeasure1DSub α] g' := hg_meas.ae_eq_mk
  have hg'_sm : StronglyMeasurable g' := hg_meas.stronglyMeasurable_mk
  let G' : ℝ → ℂ := fun u ↦ if hu : 0 < u then g' ⟨Real.sqrt u, Real.sqrt_pos.mpr hu⟩ else 0
  have hGG' : G =ᵐ[μ] G' := by
    filter_upwards [ae_sqrt_gammaMeasure_of_besselMeasure1DSub hα hrate hg'] with u hu
    by_cases hu0 : 0 < u
    · simp only [G, G', dite_eq_left hu0, hu hu0]
    · simp only [G, G', dite_eq_right hu0]
  let hex' : ℝ → ℂ := fun x ↦ if hx : 0 < x then g' ⟨x, hx⟩ else 0
  have hhex' : Measurable hex' := by
    have heq : hex' = fun x : ℝ ↦ if 0 < x then g' (posHalfLineOfReal x) else 0 := by
      ext x; by_cases hx : 0 < x <;> simp [hex', posHalfLineOfReal, hx]
    rw [heq]
    exact Measurable.ite measurableSet_Ioi
      (hg'_sm.measurable.comp measurable_posHalfLineOfReal) measurable_const
  have hae_norm : (fun ξ : PosHalfLine ↦
      ‖(laguerreBesselFun α n ξ.val : ℂ) * g ξ‖ₑ) =ᵐ[besselMeasure1DSub α]
      fun ξ : PosHalfLine ↦ ‖(laguerreBesselFun α n ξ.val : ℂ) * hex' ξ.val‖ₑ := by
    filter_upwards [hg'] with ξ hξ
    simp only [hex', dite_eq_left (Set.mem_Ioi.mp ξ.prop), hξ]
  rw [HasFiniteIntegral, lintegral_congr_ae hae_norm,
    lintegral_besselMeasure1DSub_eq_setLIntegral α
      (f := fun x ↦ ‖(laguerreBesselFun α n x : ℂ) * hex' x‖ₑ)
      (((Complex.continuous_ofReal.measurable.comp
        (measurable_laguerreBesselFun α n)).mul hhex').eNorm)]
  have hident : ∫⁻ x in Set.Ioi (0 : ℝ),
      ENNReal.ofReal (x ^ α) * ‖(laguerreBesselFun α n x : ℂ) * hex' x‖ₑ =
      ENNReal.ofReal C0 *
        ∫⁻ u, ‖(((Polynomial.orthonormalLaguerrePoly r 1 n).eval u : ℝ) : ℂ) * G' u‖ₑ ∂μ := by
    rw [lintegral_gammaMeasure_sq_subst hr hrate, ← lintegral_const_mul' _ _ ENNReal.ofReal_ne_top]
    refine setLIntegral_congr_fun measurableSet_Ioi fun x hx ↦ ?_
    have hx0 : 0 < x := Set.mem_Ioi.mp hx
    have hx2 : 0 < x ^ 2 := pow_pos hx0 2
    have hsub : (⟨Real.sqrt (x ^ 2), Real.sqrt_pos.mpr hx2⟩ : PosHalfLine) = ⟨x, hx0⟩ :=
      Subtype.ext (Real.sqrt_sq hx0.le)
    have hG'eq : G' (x ^ 2) = hex' x := by
      simp only [G', hex', dite_eq_left hx2, dite_eq_left hx0, hsub]
    rw [hG'eq, hαr, ← mul_assoc, ← ENNReal.ofReal_mul hC0pos.le]
    have hconst_mul : C0 * (C1 * x ^ α * Real.exp (-(1 / 2 * x ^ 2))) =
        x ^ α * (Real.sqrt (2 / Real.Gamma r) * Real.exp (-x ^ 2 / 2)) := by
      calc C0 * (C1 * x ^ α * Real.exp (-(1 / 2 * x ^ 2)))
          = (C0 * C1) * x ^ α * Real.exp (-x ^ 2 / 2) := by
            rw [show -(1 / 2 * x ^ 2) = -x ^ 2 / 2 by ring]; ring
        _ = x ^ α * (Real.sqrt (2 / Real.Gamma r) * Real.exp (-x ^ 2 / 2)) := by
            rw [hc01]; ring
    rw [show 2 * ((1 / 2 : ℝ) ^ r / Real.Gamma r) = C1 from rfl, hconst_mul,
      ENNReal.ofReal_mul (Real.rpow_nonneg hx0.le _), mul_assoc]
    congr 1
    rw [laguerreBesselFun_def, Complex.ofReal_mul, Complex.ofReal_mul, mul_assoc, mul_assoc,
      eNorm_mul, eNorm_mul, eNorm_mul, eNorm_mul]
    have hnn1 : 0 ≤ Real.sqrt (2 / Real.Gamma r) := Real.sqrt_nonneg _
    have hnn2 : 0 ≤ Real.exp (-x ^ 2 / 2) := (Real.exp_pos _).le
    rw [show ‖(Real.sqrt (2 / Real.Gamma r) : ℂ)‖ₑ = ENNReal.ofReal (Real.sqrt (2 / Real.Gamma r))
      by rw [← ofReal_norm, Complex.norm_real, Real.norm_of_nonneg hnn1]]
    rw [show ‖(Real.exp (-x ^ 2 / 2) : ℂ)‖ₑ = ENNReal.ofReal (Real.exp (-x ^ 2 / 2))
      by rw [← ofReal_norm, Complex.norm_real, Real.norm_of_nonneg hnn2]]
    rw [ENNReal.ofReal_mul hnn1]
    ring
  rw [hident]
  have hG_int : ∫⁻ u, ‖(((Polynomial.orthonormalLaguerrePoly r 1 n).eval u : ℝ) : ℂ) * G' u‖ₑ ∂μ <
      ∞ := by
    have hcongr : ∫⁻ u, ‖(((Polynomial.orthonormalLaguerrePoly r 1 n).eval u : ℝ) : ℂ) * G' u‖ₑ ∂μ =
        ∫⁻ u, ‖(((Polynomial.orthonormalLaguerrePoly r 1 n).eval u : ℝ) : ℂ) * G u‖ₑ ∂μ :=
      lintegral_congr_ae (hGG'.symm.mono fun u hu ↦ by dsimp only; rw [hu])
    rw [hcongr]
    exact hG_prod.2
  exact ENNReal.mul_lt_top ENNReal.ofReal_lt_top hG_int

/-- For every `-1 < α`, `n : ℕ`, and real growth rate `A`, `ξ ↦ |laguerreBesselFun α n ξ.val| *
exp (A * ξ.val)` is integrable against `besselMeasure1DSub α`. -/
theorem integrable_abs_laguerreBesselFun_mul_exp {α : ℝ} (hα : -1 < α) (n : ℕ) (A : ℝ) :
    Integrable (fun ξ : PosHalfLine ↦ |laguerreBesselFun α n ξ.val| * Real.exp (A * ξ.val))
      (besselMeasure1DSub α) := by
  set r : ℝ := (α + 1) / 2
  have hr : 0 < r := by dsimp [r]; linarith
  have hrate : (0 : ℝ) < 1 / 2 := by norm_num
  set μ : Measure ℝ := gammaMeasure r (1 / 2)
  let g : PosHalfLine → ℂ := fun ξ ↦ (Real.exp (A * ξ.val) : ℂ)
  have hg_meas : AEStronglyMeasurable g (besselMeasure1DSub α) :=
    (Complex.continuous_ofReal.comp (Real.continuous_exp.comp
      (continuous_const.mul continuous_subtypeVal))).aestronglyMeasurable
  let G : ℝ → ℂ := fun u ↦ if hu : 0 < u then g ⟨Real.sqrt u, Real.sqrt_pos.mpr hu⟩ else 0
  have hG_meas : AEStronglyMeasurable G μ := by
    have hsm : StronglyMeasurable ((Set.Ioi (0 : ℝ)).indicator
        (fun u : ℝ ↦ (Real.exp (A * Real.sqrt u) : ℂ))) :=
      (Complex.continuous_ofReal.comp (Real.continuous_exp.comp
        (continuous_const.mul Real.continuous_sqrt))).stronglyMeasurable.indicator measurableSet_Ioi
    refine hsm.aestronglyMeasurable.congr (ae_of_all _ fun u ↦ ?_)
    by_cases hu : 0 < u
    · simp only [G, g, Set.indicator_of_mem (Set.mem_Ioi.mpr hu), dite_eq_left hu]
    · simp only [G, Set.indicator_of_notMem (show u ∉ Set.Ioi (0 : ℝ) from hu), dite_eq_right hu]
  have hG_mem : MemLp G 2 μ := by
    rw [memLp_two_iff_integrable_sq_norm hG_meas]
    have hexp_int : Integrable (fun u : ℝ ↦ Real.exp ((1 / 4 : ℝ) * u)) μ :=
      TauCeti.Probability.integrable_exp_mul_id_gammaMeasure hr hrate (by norm_num)
    refine (hexp_int.const_mul (Real.exp (4 * A ^ 2))).mono' (hG_meas.norm.pow 2) ?_
    filter_upwards [TauCeti.Probability.ae_pos_gammaMeasure r (1 / 2)] with u hu0
    have hnorm : ‖G u‖ = Real.exp (A * Real.sqrt u) := by
      simp only [G, g, dite_eq_left hu0, Complex.norm_real, Real.norm_of_nonneg (Real.exp_pos _).le]
    rw [Real.norm_of_nonneg (sq_nonneg _), hnorm, ← Real.exp_natCast_mul, ← Real.exp_add]
    refine Real.exp_le_exp.mpr ?_
    have : (Real.sqrt u) ^ 2 = u := Real.sq_sqrt hu0.le
    nlinarith [sq_nonneg (Real.sqrt u / 2 - 2 * A)]
  have hint := integrable_laguerreBesselFun_mul_of_memLp_gammaHalf hα n hg_meas hG_mem
  refine hint.norm.congr (ae_of_all _ fun ξ ↦ ?_)
  simp only [g, norm_mul, Complex.norm_real, Real.norm_eq_abs,
    abs_of_nonneg (Real.exp_pos _).le]

private theorem integral_laguerreBesselFun_eq_const_mul_gammaHalf {α : ℝ} (hα : -1 < α) (n : ℕ)
    (h : PosHalfLine → ℂ) :
    ∫ ξ : PosHalfLine, (laguerreBesselFun α n ξ.val : ℂ) * h ξ ∂(besselMeasure1DSub α) =
      (((2 : ℝ) ^ ((α - 1) / 2) * Real.sqrt (2 * Real.Gamma ((α + 1) / 2)) : ℝ) : ℂ) *
        ∫ u : ℝ, (((Polynomial.orthonormalLaguerrePoly ((α + 1) / 2) 1 n).eval u : ℝ) : ℂ) *
          (if hu : 0 < u then h ⟨Real.sqrt u, Real.sqrt_pos.mpr hu⟩ else 0)
        ∂(gammaMeasure ((α + 1) / 2) (1 / 2)) := by
  set r : ℝ := (α + 1) / 2
  have hr : 0 < r := by dsimp [r]; linarith
  have hrate : (0 : ℝ) < 1 / 2 := by norm_num
  let H : ℝ → ℂ := fun u ↦ if hu : 0 < u then h ⟨Real.sqrt u, Real.sqrt_pos.mpr hu⟩ else 0
  let hex : ℝ → ℂ := fun x ↦ if hx : 0 < x then h ⟨x, hx⟩ else 0
  have hlhs : ∫ ξ : PosHalfLine, (laguerreBesselFun α n ξ.val : ℂ) * h ξ ∂(besselMeasure1DSub α) =
      ∫ x in Set.Ioi (0 : ℝ), (x ^ α) • ((laguerreBesselFun α n x : ℂ) * hex x) := by
    have heq : (fun ξ : PosHalfLine ↦ (laguerreBesselFun α n ξ.val : ℂ) * h ξ) =
        fun ξ : PosHalfLine ↦ (laguerreBesselFun α n ξ.val : ℂ) * hex ξ.val := by
      ext ξ
      simp only [hex, dite_eq_left (Set.mem_Ioi.mp ξ.prop)]
    rw [heq, integral_besselMeasure1DSub_eq_setIntegral α
      (fun x ↦ (laguerreBesselFun α n x : ℂ) * hex x)]
  rw [hlhs, TauCeti.Probability.integral_gammaMeasure_eq_integral_Ioi hr hrate]
  have hsubst := integral_comp_rpow_Ioi_of_pos
    (g := fun u : ℝ ↦ ((1 / 2 : ℝ) ^ r / Real.Gamma r * u ^ (r - 1) * Real.exp (-(1 / 2 * u))) •
      ((((Polynomial.orthonormalLaguerrePoly r 1 n).eval u : ℝ) : ℂ) * H u)) zero_lt_two
  rw [← hsubst, ← integral_const_mul]
  refine setIntegral_congr_fun measurableSet_Ioi fun x hx ↦ ?_
  have hx0 : 0 < x := Set.mem_Ioi.mp hx
  have hx2 : 0 < x ^ 2 := pow_pos hx0 2
  have hsub : (⟨Real.sqrt (x ^ 2), Real.sqrt_pos.mpr hx2⟩ : PosHalfLine) = ⟨x, hx0⟩ :=
    Subtype.ext (Real.sqrt_sq hx0.le)
  have hH : H (x ^ (2 : ℝ)) = hex x := by
    rw [Real.rpow_two]; simp only [H, hex, dite_eq_left hx2, dite_eq_left hx0, hsub]
  rw [hH, Real.rpow_two, show (2 : ℝ) - 1 = 1 by norm_num, Real.rpow_one]
  simp only [Complex.real_smul, laguerreBesselFun_def, Complex.ofReal_mul]
  have hpow : x * (x ^ 2) ^ (r - 1) = x ^ α := by
    rw [show (x ^ 2 : ℝ) = x ^ (2 : ℝ) by rw [Real.rpow_two], ← Real.rpow_mul hx0.le]
    nth_rw 1 [← Real.rpow_one x]
    rw [← Real.rpow_add hx0]; congr 1; dsimp [r]; ring
  have hconst := gamma_bessel_const_mul hα
  have hexp : -(1 / 2 * x ^ 2) = -x ^ 2 / 2 := by ring
  rw [hexp]
  have hreal_eq :
      x ^ α * (Real.sqrt (2 / Real.Gamma r) *
        (Polynomial.orthonormalLaguerrePoly r 1 n).eval (x ^ 2) * Real.exp (-x ^ 2 / 2)) =
      ((2 : ℝ) ^ ((α - 1) / 2) * Real.sqrt (2 * Real.Gamma r)) *
        ((2 * x) * (((1 / 2 : ℝ) ^ r / Real.Gamma r) * (x ^ 2) ^ (r - 1) * Real.exp (-x ^ 2 / 2)) *
          (Polynomial.orthonormalLaguerrePoly r 1 n).eval (x ^ 2)) := by
    calc x ^ α * (Real.sqrt (2 / Real.Gamma r) *
            (Polynomial.orthonormalLaguerrePoly r 1 n).eval (x ^ 2) * Real.exp (-x ^ 2 / 2))
        = (Real.sqrt (2 / Real.Gamma r)) * x ^ α *
            (Polynomial.orthonormalLaguerrePoly r 1 n).eval (x ^ 2) * Real.exp (-x ^ 2 / 2) := by
          ring
      _ = (((2 : ℝ) ^ ((α - 1) / 2) * Real.sqrt (2 * Real.Gamma r)) *
            (2 * ((1 / 2 : ℝ) ^ r / Real.Gamma r))) * (x * (x ^ 2) ^ (r - 1)) *
            (Polynomial.orthonormalLaguerrePoly r 1 n).eval (x ^ 2) * Real.exp (-x ^ 2 / 2) := by
          rw [hconst, hpow]
      _ = _ := by ring
  have hcast := congrArg Complex.ofReal hreal_eq
  simp only [Complex.ofReal_mul] at hcast
  linear_combination hex x * hcast

/-! ### 3. Unified `L²(gammaMeasure ((α + 1)/2) (1/2))` Completeness Bridge -/

private lemma aeStronglyMeasurable_sqrt_gammaHalf {α : ℝ} (hα : -1 < α)
    {ψ : PosHalfLine → ℂ} (hψ : AEStronglyMeasurable ψ (besselMeasure1DSub α)) :
    AEStronglyMeasurable
      (fun u : ℝ ↦ if hu : 0 < u then ψ ⟨Real.sqrt u, Real.sqrt_pos.mpr hu⟩ else 0)
      (gammaMeasure ((α + 1) / 2) (1 / 2)) := by
  have hrate : (0 : ℝ) < 1 / 2 := by norm_num
  let ψ' := hψ.mk ψ
  have hsm : StronglyMeasurable ((Set.Ioi (0 : ℝ)).indicator (fun u ↦ ψ' (sqrtPosHalfLine u))) :=
    (hψ.stronglyMeasurable_mk.comp_measurable measurable_sqrtPosHalfLine).indicator
      measurableSet_Ioi
  refine hsm.aestronglyMeasurable.congr ?_
  filter_upwards [ae_sqrt_gammaMeasure_of_besselMeasure1DSub hα hrate hψ.ae_eq_mk] with u hu
  by_cases hu0 : 0 < u
  · have hsub : sqrtPosHalfLine u = ⟨Real.sqrt u, Real.sqrt_pos.mpr hu0⟩ :=
      Subtype.ext (by simp [sqrtPosHalfLine, hu0])
    simp only [Set.indicator_of_mem (Set.mem_Ioi.mpr hu0), hsub, dite_eq_left hu0, hu hu0, ψ']
  · simp only [Set.indicator_of_notMem (show u ∉ Set.Ioi (0 : ℝ) from hu0), dite_eq_right hu0]

/-- **Unified `L²(gammaMeasure ((α + 1)/2) (1/2))` completeness bridge**: if `g : PosHalfLine → ℂ`
is `AEStronglyMeasurable` with exponential growth `‖g ξ‖ ≤ M * exp (A * ξ.val)` a.e.,
`f : Lp ℂ 2 (besselMeasure1DSub α)`, and `g` has the same `besselMeasure1DSub α`-inner products
with every Laguerre–Bessel function `laguerreBesselFun α n` as `f`, then `g =ᵐ f`. -/
theorem eq_ae_of_integral_laguerreBesselFun_eq {α : ℝ} (hα : -1 < α)
    {g : PosHalfLine → ℂ} (hg_meas : AEStronglyMeasurable g (besselMeasure1DSub α))
    {M A : ℝ}
    (hg_bound : ∀ᵐ ξ : PosHalfLine ∂(besselMeasure1DSub α), ‖g ξ‖ ≤ M * Real.exp (A * ξ.val))
    (f : Lp ℂ 2 (besselMeasure1DSub α))
    (heq : ∀ n : ℕ,
      ∫ ξ : PosHalfLine, (laguerreBesselFun α n ξ.val : ℂ) * g ξ ∂(besselMeasure1DSub α) =
        ∫ ξ : PosHalfLine, (laguerreBesselFun α n ξ.val : ℂ) * f ξ ∂(besselMeasure1DSub α)) :
    g =ᵐ[besselMeasure1DSub α] f := by
  set r : ℝ := (α + 1) / 2
  have hr : 0 < r := by dsimp [r]; linarith
  have hrate : (0 : ℝ) < 1 / 2 := by norm_num
  have hαr : 2 * r - 1 = α := by dsimp [r]; ring
  set μ : Measure ℝ := gammaMeasure r (1 / 2)
  let G : ℝ → ℂ := fun u ↦ if hu : 0 < u then g ⟨Real.sqrt u, Real.sqrt_pos.mpr hu⟩ else 0
  let F : ℝ → ℂ := fun u ↦ if hu : 0 < u then f ⟨Real.sqrt u, Real.sqrt_pos.mpr hu⟩ else 0
  have hG_meas : AEStronglyMeasurable G μ := aeStronglyMeasurable_sqrt_gammaHalf hα hg_meas
  have hF_meas : AEStronglyMeasurable F μ :=
    aeStronglyMeasurable_sqrt_gammaHalf hα (Lp.aestronglyMeasurable f)
  have hG_mem : MemLp G 2 μ := by
    rw [memLp_two_iff_integrable_sq_norm hG_meas]
    have hexp_int : Integrable (fun u : ℝ ↦ Real.exp ((1 / 4 : ℝ) * u)) μ :=
      TauCeti.Probability.integrable_exp_mul_id_gammaMeasure hr hrate (by norm_num)
    refine (hexp_int.const_mul (M ^ 2 * Real.exp (4 * A ^ 2))).mono' (hG_meas.norm.pow 2) ?_
    filter_upwards [ae_sqrt_gammaMeasure_of_besselMeasure1DSub hα hrate hg_bound,
      TauCeti.Probability.ae_pos_gammaMeasure r (1 / 2)] with u hu hu0
    have hgu : ‖G u‖ ≤ M * Real.exp (A * Real.sqrt u) := by
      dsimp [G]; rw [dite_eq_left hu0]; exact hu hu0
    rw [Real.norm_of_nonneg (sq_nonneg _)]
    have hsq1 : ‖G u‖ ^ 2 ≤ (M * Real.exp (A * Real.sqrt u)) ^ 2 :=
      pow_le_pow_left₀ (norm_nonneg _) hgu 2
    have hsq2 : 2 * A * Real.sqrt u ≤ 4 * A ^ 2 + (1 / 4 : ℝ) * u := by
      have : (Real.sqrt u) ^ 2 = u := Real.sq_sqrt hu0.le
      nlinarith [sq_nonneg (Real.sqrt u / 2 - 2 * A)]
    calc ‖G u‖ ^ 2 ≤ (M * Real.exp (A * Real.sqrt u)) ^ 2 := hsq1
      _ = M ^ 2 * Real.exp (2 * A * Real.sqrt u) := by
          rw [mul_pow, ← Real.exp_natCast_mul]; congr 1; congr 1; ring
      _ ≤ M ^ 2 * Real.exp (4 * A ^ 2 + (1 / 4 : ℝ) * u) :=
          mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr hsq2) (sq_nonneg M)
      _ = M ^ 2 * Real.exp (4 * A ^ 2) * Real.exp ((1 / 4 : ℝ) * u) := by
          rw [Real.exp_add]; ring
  have hF_mem : MemLp F 2 μ := by
    rw [memLp_iff_eLpNorm_of_ne_zero (by norm_num),
      eLpNorm_eq_lintegral_rpow_eNorm_toReal (by norm_num) ENNReal.ofNat_ne_top hF_meas]
    have h2 : (2 : ℝ≥0∞).toReal = 2 := by norm_num
    simp only [h2, one_div]
    refine ENNReal.rpow_lt_top_of_nonneg (by positivity) ?_
    let f' := (Lp.aestronglyMeasurable f).mk f
    have hf'_sm : StronglyMeasurable f' := (Lp.aestronglyMeasurable f).stronglyMeasurable_mk
    have hff' : (f : PosHalfLine → ℂ) =ᵐ[besselMeasure1DSub α] f' :=
      (Lp.aestronglyMeasurable f).ae_eq_mk
    let F' : ℝ → ℂ := fun u ↦ if hu : 0 < u then f' ⟨Real.sqrt u, Real.sqrt_pos.mpr hu⟩ else 0
    have hFF' : F =ᵐ[μ] F' := by
      filter_upwards [ae_sqrt_gammaMeasure_of_besselMeasure1DSub hα hrate hff'] with u hu
      by_cases hu0 : 0 < u
      · simp only [F, F', dite_eq_left hu0, hu hu0]
      · simp only [F, F', dite_eq_right hu0]
    have hl1 : ∫⁻ u, ‖F u‖ₑ ^ (2 : ℝ) ∂μ = ∫⁻ u, ‖F' u‖ₑ ^ (2 : ℝ) ∂μ :=
      lintegral_congr_ae (hFF'.mono fun u hu ↦ by dsimp only; rw [hu])
    rw [hl1, lintegral_gammaMeasure_sq_subst hr hrate]
    set C : ℝ := 2 * ((1 / 2 : ℝ) ^ r / Real.Gamma r)
    have hCpos : 0 < C := by
      have hΓ := Real.Gamma_pos_of_pos hr
      dsimp [C]; positivity
    have hle : ∫⁻ x in Set.Ioi (0 : ℝ),
        ENNReal.ofReal (C * x ^ (2 * r - 1) * Real.exp (-(1 / 2 * x ^ 2))) *
          ‖F' (x ^ 2)‖ₑ ^ (2 : ℝ) ≤
        ENNReal.ofReal C * ∫⁻ x in Set.Ioi (0 : ℝ),
          ENNReal.ofReal (x ^ α) * ‖f' (posHalfLineOfReal x)‖ₑ ^ (2 : ℝ) := by
      rw [← lintegral_const_mul' _ _ ENNReal.ofReal_ne_top]
      refine setLIntegral_mono_ae' measurableSet_Ioi (Filter.Eventually.of_forall fun x hx ↦ ?_)
      have hx0 : 0 < x := Set.mem_Ioi.mp hx
      have hx2 : 0 < x ^ 2 := pow_pos hx0 2
      have hsub : (⟨Real.sqrt (x ^ 2), Real.sqrt_pos.mpr hx2⟩ : PosHalfLine) =
          posHalfLineOfReal x := Subtype.ext (by simp [posHalfLineOfReal, hx0, Real.sqrt_sq hx0.le])
      have hF'eq : F' (x ^ 2) = f' (posHalfLineOfReal x) := by
        simp only [F', dite_eq_left hx2, hsub]
      rw [hF'eq, ← mul_assoc, ← ENNReal.ofReal_mul hCpos.le, hαr]
      refine mul_le_mul_left (ENNReal.ofReal_le_ofReal ?_) _
      have hexp1 : Real.exp (-(1 / 2 * x ^ 2)) ≤ 1 := Real.exp_le_one_iff.mpr (by nlinarith)
      have h1 : C * x ^ α * Real.exp (-(1 / 2 * x ^ 2)) ≤ C * x ^ α * 1 :=
        mul_le_mul_of_nonneg_left hexp1 (mul_nonneg hCpos.le (Real.rpow_nonneg hx0.le α))
      simpa using h1
    refine ne_of_lt (lt_of_le_of_lt hle ?_)
    have hm_f' : Measurable (fun x : ℝ ↦ ‖f' (posHalfLineOfReal x)‖ₑ ^ (2 : ℝ)) :=
      (hf'_sm.measurable.comp measurable_posHalfLineOfReal).eNorm.pow_const (2 : ℝ)
    rw [← lintegral_besselMeasure1DSub_eq_setLIntegral α hm_f']
    have hcongr : ∫⁻ x : PosHalfLine,
        ‖f' (posHalfLineOfReal x.val)‖ₑ ^ (2 : ℝ) ∂(besselMeasure1DSub α) =
        ∫⁻ x : PosHalfLine, ‖f' x‖ₑ ^ (2 : ℝ) ∂(besselMeasure1DSub α) :=
      lintegral_congr fun x ↦ by
        have hx : posHalfLineOfReal x.val = x :=
          Subtype.ext (by simp [posHalfLineOfReal, Set.mem_Ioi.mp x.prop])
        rw [hx]
    rw [hcongr]
    have hf'_lt : ∫⁻ x : PosHalfLine, ‖f' x‖ₑ ^ (2 : ℝ) ∂(besselMeasure1DSub α) < ∞ := by
      have hlt := ((Lp.memLp f).ae_eq hff').eLpNorm_lt_top
      rw [eLpNorm_eq_lintegral_rpow_eNorm_toReal (by norm_num) ENNReal.ofNat_ne_top
        hf'_sm.aestronglyMeasurable] at hlt
      simp only [h2, one_div] at hlt
      exact (ENNReal.rpow_lt_top_iff_of_pos (by norm_num : (0 : ℝ) < (2 : ℝ)⁻¹)).mp hlt
    exact ENNReal.mul_lt_top ENNReal.ofReal_lt_top hf'_lt
  have hD_mem : MemLp (fun u ↦ G u - F u) 2 μ := hG_mem.sub hF_mem
  have hQ1_orth (n : ℕ) :
      ∫ u : ℝ, (((Polynomial.orthonormalLaguerrePoly r 1 n).eval u : ℝ) : ℂ) * (G u - F u) ∂μ =
        0 := by
    have hdiff_sub (u : ℝ) : (if hu : 0 < u then (g ⟨Real.sqrt u, Real.sqrt_pos.mpr hu⟩ -
        f ⟨Real.sqrt u, Real.sqrt_pos.mpr hu⟩) else 0) = G u - F u := by
      by_cases hu : 0 < u <;> simp [G, F, hu]
    have hsub := integral_laguerreBesselFun_eq_const_mul_gammaHalf hα n (fun ξ ↦ g ξ - f ξ)
    simp_rw [hdiff_sub] at hsub
    have hg_int : Integrable
        (fun ξ : PosHalfLine ↦ (laguerreBesselFun α n ξ.val : ℂ) * g ξ)
        (besselMeasure1DSub α) :=
      integrable_laguerreBesselFun_mul_of_memLp_gammaHalf hα n hg_meas hG_mem
    have hf_int : Integrable
        (fun ξ : PosHalfLine ↦ (laguerreBesselFun α n ξ.val : ℂ) * f ξ)
        (besselMeasure1DSub α) :=
      (memLp_laguerreBesselFun hα n).integrable_mul (Lp.memLp f)
    have hzero : ∫ ξ : PosHalfLine, (laguerreBesselFun α n ξ.val : ℂ) * (g ξ - f ξ)
        ∂(besselMeasure1DSub α) = 0 := by
      have heq_sub : (fun ξ : PosHalfLine ↦ (laguerreBesselFun α n ξ.val : ℂ) * (g ξ - f ξ)) =
          fun ξ : PosHalfLine ↦ (laguerreBesselFun α n ξ.val : ℂ) * g ξ -
            (laguerreBesselFun α n ξ.val : ℂ) * f ξ := by
        ext ξ; ring
      rw [heq_sub, integral_sub hg_int hf_int, heq n, sub_self]
    rw [hzero] at hsub
    have hconst_ne : (((2 : ℝ) ^ ((α - 1) / 2) *
        Real.sqrt (2 * Real.Gamma ((α + 1) / 2)) : ℝ) : ℂ) ≠ 0 := by
      rw [Complex.ofReal_ne_zero]
      have hΓpos : 0 < Real.Gamma ((α + 1) / 2) := Real.Gamma_pos_of_pos hr
      positivity
    exact (mul_eq_zero.mp hsub.symm).resolve_left hconst_ne
  have hQhalf_orth (m : ℕ) :
      ⟪Polynomial.laguerreHilbertBasis ℂ hr hrate m, hD_mem.toLp (fun u ↦ G u - F u)⟫ = 0 := by
    have hQdeg (k : ℕ) : (Polynomial.orthonormalLaguerrePoly r 1 k).natDegree = k :=
      Polynomial.natDegree_orthonormalLaguerrePoly hr one_pos k
    have hQlc (k : ℕ) : (Polynomial.orthonormalLaguerrePoly r 1 k).leadingCoeff ≠ 0 := by
      refine Polynomial.leadingCoeff_ne_zero.mpr fun h0 ↦ ?_
      have hd := Polynomial.degree_orthonormalLaguerrePoly hr one_pos k
      rw [h0, Polynomial.degree_zero] at hd
      exact absurd hd (by simp)
    obtain ⟨c, hc⟩ := polynomial_eq_sum_basis hQdeg hQlc
      (Polynomial.orthonormalLaguerrePoly r (1 / 2) m).natDegree
      (Polynomial.orthonormalLaguerrePoly r (1 / 2) m) le_rfl
    rw [L2.inner_def]
    have hae : (fun u : ℝ ↦
        ⟪(Polynomial.laguerreHilbertBasis ℂ hr hrate m) u,
          (hD_mem.toLp (fun u ↦ G u - F u)) u⟫) =ᵐ[μ]
        fun u : ℝ ↦ ∑ k ∈ Finset.range
          ((Polynomial.orthonormalLaguerrePoly r (1 / 2) m).natDegree + 1),
          (c k : ℂ) * ((((Polynomial.orthonormalLaguerrePoly r 1 k).eval u : ℝ) : ℂ) *
            (G u - F u)) := by
      filter_upwards [Polynomial.coeFn_laguerreHilbertBasis ℂ hr hrate m,
        hD_mem.coeFn_toLp] with u hu1 hu2
      rw [hu1, hu2, RCLike.inner_apply, Complex.coe_algebraMap, starRingEnd_apply,
        Complex.star_def, Complex.conj_ofReal]
      conv_lhs => rw [hc]
      rw [Polynomial.eval_finsetSum, Complex.ofReal_sum, Finset.mul_sum]
      refine Finset.sum_congr rfl fun k _ ↦ ?_
      simp only [Polynomial.eval_mul, Polynomial.eval_C, Complex.ofReal_mul]
      ring
    rw [integral_congr_ae hae]
    have hint_k (k : ℕ) : Integrable (fun u : ℝ ↦
        (c k : ℂ) * ((((Polynomial.orthonormalLaguerrePoly r 1 k).eval u : ℝ) : ℂ) *
          (G u - F u))) μ :=
      ((memLp_gammaHalf_of_orthonormalLaguerrePoly hr k).integrable_mul hD_mem).const_mul (c k : ℂ)
    rw [integral_finsetSum _ fun k _ ↦ hint_k k]
    refine Finset.sum_eq_zero fun k _ ↦ ?_
    rw [integral_const_mul, hQ1_orth k, mul_zero]
  have hD_zero : hD_mem.toLp (fun u ↦ G u - F u) = 0 := by
    let b := Polynomial.laguerreHilbertBasis ℂ hr hrate
    apply b.repr.injective
    ext m
    rw [map_zero, FunLike.coe_zero, Pi.zero_apply, HilbertBasis.repr_apply_apply]
    exact hQhalf_orth m
  have hGF_ae : (fun u ↦ G u - F u) =ᵐ[μ] 0 := by
    have h1 := hD_mem.coeFn_toLp
    rw [hD_zero] at h1
    exact h1.symm.trans (Lp.coeFn_zero ℂ 2 μ)
  filter_upwards [ae_sq_besselMeasure1DSub_of_gammaMeasure hα hrate hGF_ae] with ξ hξ
  have hpos2 : 0 < ξ.val ^ 2 := pow_pos (Set.mem_Ioi.mp ξ.prop) 2
  have hsub : (⟨Real.sqrt (ξ.val ^ 2), Real.sqrt_pos.mpr hpos2⟩ : PosHalfLine) = ξ :=
    Subtype.ext (Real.sqrt_sq (Set.mem_Ioi.mp ξ.prop).le)
  have h0 : G (ξ.val ^ 2) - F (ξ.val ^ 2) = 0 := hξ
  simp only [G, F, dite_eq_left hpos2, hsub] at h0
  exact sub_eq_zero.mp h0

/-! ### 4. Multidimensional Exponential Integrability and `L²` Uniqueness Bridge -/

/-- Product exponential-weight integrability on `PosOrthant N` against `besselMeasure α`:
`ξ ↦ |laguerreBesselFunPi α n ξ| * ∏ j, exp (A j * ξ.val j)` is integrable for all `∀ j, -1 < α j`.
-/
theorem integrable_abs_laguerreBesselFunPi_mul_exp {N : ℕ} {α : Fin N → ℝ} (hα : ∀ j, -1 < α j)
    (n : Fin N → ℕ) (A : Fin N → ℝ) :
    Integrable (fun ξ : PosOrthant N ↦
      |laguerreBesselFunPi α n ξ| * ∏ j : Fin N, Real.exp (A j * ξ.val j)) (besselMeasure α) := by
  have hsf : ∀ j, SigmaFinite (besselMeasure1DSub (α j)) := fun j ↦
    sigmaFinite_besselMeasure1DSub (hα j)
  let e := posOrthantMeasurableEquiv N
  have hmp : MeasurePreserving e (Measure.pi fun j : Fin N ↦ besselMeasure1DSub (α j))
      (besselMeasure α) := ⟨e.measurable, by rw [besselMeasure_def]⟩
  rw [← hmp.integrable_comp_emb e.measurableEmbedding]
  have heq : (fun y : Fin N → PosHalfLine ↦
      |laguerreBesselFunPi α n (e y)| * ∏ j : Fin N, Real.exp (A j * (e y).val j)) =
      fun y : Fin N → PosHalfLine ↦
        ∏ j : Fin N, |laguerreBesselFun (α j) (n j) (y j).val| * Real.exp (A j * (y j).val) := by
    ext y
    rw [laguerreBesselFunPi_def, Finset.abs_prod, ← Finset.prod_mul_distrib]
    refine Finset.prod_congr rfl fun j _ ↦ ?_
    simp only [e, posOrthantMeasurableEquiv_apply_val]
  change Integrable (fun y : Fin N → PosHalfLine ↦
      |laguerreBesselFunPi α n (e y)| * ∏ j : Fin N, Real.exp (A j * (e y).val j)) _
  rw [heq]
  exact Integrable.fin_nat_prod (E := fun _ : Fin N ↦ PosHalfLine)
    (μ := fun j : Fin N ↦ besselMeasure1DSub (α j))
    (fun j ↦ integrable_abs_laguerreBesselFun_mul_exp (hα j) (n j) (A j))

private lemma memLp_prod_laguerreBessel' {N : ℕ} {α : Fin N → ℝ} (hα : ∀ j, -1 < α j)
    (n : Fin N → ℕ) :
    MemLp (fun x : Fin N → PosHalfLine ↦
      ∏ j : Fin N, (laguerreBesselFun (α j) (n j) (x j).val : ℂ))
      2 (Measure.pi fun j : Fin N ↦ besselMeasure1DSub (α j)) := by
  have hsf : ∀ j, SigmaFinite (besselMeasure1DSub (α j)) := fun j ↦
    sigmaFinite_besselMeasure1DSub (hα j)
  have hsm : StronglyMeasurable fun x : Fin N → PosHalfLine ↦
      ∏ j : Fin N, (laguerreBesselFun (α j) (n j) (x j).val : ℂ) := by
    refine (Finset.measurable_prod Finset.univ fun j _ ↦ ?_).stronglyMeasurable
    exact (Complex.continuous_ofReal.measurable.comp
      ((measurable_laguerreBesselFun (α j) (n j)).comp continuous_subtypeVal.measurable)).comp
      (measurable_pi_apply j)
  rw [memLp_two_iff_integrable_sq_norm hsm.aestronglyMeasurable]
  have hprod : (fun x : Fin N → PosHalfLine ↦
      ‖∏ j : Fin N, (laguerreBesselFun (α j) (n j) (x j).val : ℂ)‖ ^ 2) =
      fun x : Fin N → PosHalfLine ↦
        ∏ j : Fin N, ‖(laguerreBesselFun (α j) (n j) (x j).val : ℂ)‖ ^ 2 := by
    ext x; rw [norm_prod, Finset.prod_pow]
  rw [hprod]
  exact Integrable.fin_nat_prod (E := fun _ : Fin N ↦ PosHalfLine)
    (μ := fun j : Fin N ↦ besselMeasure1DSub (α j))
    (f := fun j x ↦ ‖(laguerreBesselFun (α j) (n j) x.val : ℂ)‖ ^ 2) fun j ↦ by
      have hj := memLp_laguerreBesselFun (hα j) (n j)
      exact (memLp_two_iff_integrable_sq_norm hj.aestronglyMeasurable).mp hj

private theorem eq_ae_of_integral_laguerreBesselFun_pi_eq :
    ∀ {N : ℕ} {α : Fin N → ℝ}, (∀ j, -1 < α j) →
      ∀ {g f : (Fin N → PosHalfLine) → ℂ},
      AEStronglyMeasurable g (Measure.pi fun j : Fin N ↦ besselMeasure1DSub (α j)) →
      MemLp f 2 (Measure.pi fun j : Fin N ↦ besselMeasure1DSub (α j)) →
      ∀ {M : ℝ} {A : Fin N → ℝ},
      (∀ᵐ x ∂(Measure.pi fun j : Fin N ↦ besselMeasure1DSub (α j)),
        ‖g x‖ ≤ M * ∏ j : Fin N, Real.exp (A j * (x j).val)) →
      (∀ n : Fin N → ℕ,
        ∫ x, (∏ j : Fin N, (laguerreBesselFun (α j) (n j) (x j).val : ℂ)) * g x
          ∂(Measure.pi fun j : Fin N ↦ besselMeasure1DSub (α j)) =
        ∫ x, (∏ j : Fin N, (laguerreBesselFun (α j) (n j) (x j).val : ℂ)) * f x
          ∂(Measure.pi fun j : Fin N ↦ besselMeasure1DSub (α j))) →
      g =ᵐ[Measure.pi fun j : Fin N ↦ besselMeasure1DSub (α j)] f := by
  intro N
  induction N with
  | zero =>
    intro α _ g f _ _ _ _ _ heq
    have h0 := heq Fin.elim0
    simp only [Finset.univ_eq_empty, Finset.prod_empty, one_mul] at h0
    have hg_const : g = fun _ ↦ g Fin.elim0 := funext fun x ↦ by
      congr 1; exact Subsingleton.elim x Fin.elim0
    have hf_const : f = fun _ ↦ f Fin.elim0 := funext fun x ↦ by
      congr 1; exact Subsingleton.elim x Fin.elim0
    rw [hg_const, hf_const, integral_const, integral_const, measureReal_def,
      Measure.pi_empty_univ] at h0
    simp only [ENNReal.toReal_one, one_smul] at h0
    exact Filter.Eventually.of_forall fun x ↦ by rw [hg_const, hf_const, h0]
  | succ N ih =>
    intro α hα g f hg_meas hf_mem M A hg_bound heq
    have hsf : ∀ j, SigmaFinite (besselMeasure1DSub (α j)) := fun j ↦
      sigmaFinite_besselMeasure1DSub (hα j)
    set μ₀ : Measure PosHalfLine := besselMeasure1DSub (α 0)
    set μ' : Measure (Fin N → PosHalfLine) :=
      Measure.pi fun j : Fin N ↦ besselMeasure1DSub (α j.succ)
    set μAll : Measure (Fin (N + 1) → PosHalfLine) :=
      Measure.pi fun j : Fin (N + 1) ↦ besselMeasure1DSub (α j)
    let e := MeasurableEquiv.piFinSuccAbove (fun _ : Fin (N + 1) ↦ PosHalfLine) 0
    have he : MeasurePreserving e μAll (μ₀.prod μ') :=
      measurePreserving_piFinSuccAbove (fun j : Fin (N + 1) ↦ besselMeasure1DSub (α j)) 0
    have hes : MeasurePreserving e.symm (μ₀.prod μ') μAll := he.symm e
    let g₁ : PosHalfLine × (Fin N → PosHalfLine) → ℂ := g ∘ e.symm
    let f₁ : PosHalfLine × (Fin N → PosHalfLine) → ℂ := f ∘ e.symm
    have hg₁_meas : AEStronglyMeasurable g₁ (μ₀.prod μ') :=
      hg_meas.comp_quasiMeasurePreserving hes.quasiMeasurePreserving
    have hf₁_mem : MemLp f₁ 2 (μ₀.prod μ') := hf_mem.comp_measurePreserving hes
    let g' := hg₁_meas.mk g₁
    let f' := hf₁_mem.aestronglyMeasurable.mk f₁
    have hg'_sm : StronglyMeasurable g' := hg₁_meas.stronglyMeasurable_mk
    have hf'_sm : StronglyMeasurable f' := hf₁_mem.aestronglyMeasurable.stronglyMeasurable_mk
    have hg₁g' : g₁ =ᵐ[μ₀.prod μ'] g' := hg₁_meas.ae_eq_mk
    have hf₁f' : f₁ =ᵐ[μ₀.prod μ'] f' := hf₁_mem.aestronglyMeasurable.ae_eq_mk
    have hf'_mem : MemLp f' 2 (μ₀.prod μ') := hf₁_mem.ae_eq hf₁f'
    have hg'_bound : ∀ᵐ p : PosHalfLine × (Fin N → PosHalfLine) ∂(μ₀.prod μ'),
        ‖g' p‖ ≤ (M * Real.exp (A 0 * p.1.val)) *
          ∏ j : Fin N, Real.exp (A j.succ * (p.2 j).val) := by
      filter_upwards [hes.quasiMeasurePreserving.ae hg_bound, hg₁g'] with p hp hgp
      rw [← hgp]
      simpa [g₁, e, MeasurableEquiv.piFinSuccAbove_symm_apply, Fin.insertNthEquiv,
        Fin.prod_univ_succ, mul_assoc] using hp
    have hg'_slice_bound : ∀ᵐ x₀ ∂μ₀, ∀ᵐ y ∂μ',
        ‖g' (x₀, y)‖ ≤ (M * Real.exp (A 0 * x₀.val)) *
          ∏ j : Fin N, Real.exp (A j.succ * (y j).val) :=
      Measure.ae_ae_of_ae_prod hg'_bound
    have hf'_lint : ∫⁻ x₀, (∫⁻ y, ‖f' (x₀, y)‖ₑ ^ (2 : ℝ) ∂μ') ∂μ₀ < ∞ := by
      have hm : Measurable fun p : PosHalfLine × (Fin N → PosHalfLine) ↦ ‖f' p‖ₑ ^ (2 : ℝ) :=
        hf'_sm.measurable.eNorm.pow_const (2 : ℝ)
      rw [← lintegral_prod _ hm.aemeasurable]
      have hlt := hf'_mem.eLpNorm_lt_top
      rw [eLpNorm_eq_lintegral_rpow_eNorm_toReal (by norm_num) ENNReal.ofNat_ne_top
        hf'_sm.aestronglyMeasurable] at hlt
      have h2 : (2 : ℝ≥0∞).toReal = 2 := by norm_num
      simp only [h2, one_div] at hlt
      exact (ENNReal.rpow_lt_top_iff_of_pos (by norm_num : (0 : ℝ) < (2 : ℝ)⁻¹)).mp hlt
    have hae_slice_lt : ∀ᵐ x₀ ∂μ₀, ∫⁻ y, ‖f' (x₀, y)‖ₑ ^ (2 : ℝ) ∂μ' < ∞ :=
      ae_lt_top (hf'_sm.measurable.eNorm.pow_const (2 : ℝ)).lintegral_prod_right' hf'_lint.ne
    have hslice_eq (n' : Fin N → ℕ) :
        ∀ᵐ x₀ ∂μ₀,
          ∫ y, (∏ j : Fin N, (laguerreBesselFun (α j.succ) (n' j) (y j).val : ℂ)) *
            g' (x₀, y) ∂μ' =
          ∫ y, (∏ j : Fin N, (laguerreBesselFun (α j.succ) (n' j) (y j).val : ℂ)) *
            f' (x₀, y) ∂μ' := by
      let ψ : (Fin N → PosHalfLine) → ℂ := fun y ↦
        ∏ j : Fin N, (laguerreBesselFun (α j.succ) (n' j) (y j).val : ℂ)
      have hψ_mem : MemLp ψ 2 μ' := memLp_prod_laguerreBessel' (fun j ↦ hα j.succ) n'
      have hψ_meas : Measurable ψ := Finset.measurable_prod Finset.univ fun j _ ↦
        (Complex.continuous_ofReal.measurable.comp
          ((measurable_laguerreBesselFun (α j.succ) (n' j)).comp
            continuous_subtypeVal.measurable)).comp (measurable_pi_apply j)
      have hψ_lint_lt : ∫⁻ y, ‖ψ y‖ₑ ^ (2 : ℝ) ∂μ' < ∞ := by
        have hlt := hψ_mem.eLpNorm_lt_top
        rw [eLpNorm_eq_lintegral_rpow_eNorm_toReal (by norm_num) ENNReal.ofNat_ne_top
          hψ_meas.aestronglyMeasurable] at hlt
        have h2 : (2 : ℝ≥0∞).toReal = 2 := by norm_num
        simp only [h2, one_div] at hlt
        exact (ENNReal.rpow_lt_top_iff_of_pos (by norm_num : (0 : ℝ) < (2 : ℝ)⁻¹)).mp hlt
      let H : PosHalfLine → ℂ := fun x₀ ↦ ∫ y, ψ y * g' (x₀, y) ∂μ'
      let K : PosHalfLine → ℂ := fun x₀ ↦ ∫ y, ψ y * f' (x₀, y) ∂μ'
      have hH_sm : StronglyMeasurable H :=
        ((hψ_meas.comp measurable_snd).stronglyMeasurable.mul hg'_sm).integral_prod_right'
      have hK_sm : StronglyMeasurable K :=
        ((hψ_meas.comp measurable_snd).stronglyMeasurable.mul hf'_sm).integral_prod_right'
      have hK_mem : MemLp K 2 μ₀ := by
        rw [memLp_iff_eLpNorm_of_ne_zero (by norm_num),
          eLpNorm_eq_lintegral_rpow_eNorm_toReal (by norm_num) ENNReal.ofNat_ne_top
            hK_sm.aestronglyMeasurable]
        have h2 : (2 : ℝ≥0∞).toReal = 2 := by norm_num
        simp only [h2, one_div]
        refine ENNReal.rpow_lt_top_of_nonneg (by positivity) ?_
        have hle (x₀ : PosHalfLine) : ‖K x₀‖ₑ ^ (2 : ℝ) ≤
            (∫⁻ y, ‖ψ y‖ₑ ^ (2 : ℝ) ∂μ') * (∫⁻ y, ‖f' (x₀, y)‖ₑ ^ (2 : ℝ) ∂μ') := by
          have h1 : ‖K x₀‖ₑ ≤ ∫⁻ y, ‖ψ y‖ₑ * ‖f' (x₀, y)‖ₑ ∂μ' :=
            (eNorm_integral_le_lintegral_eNorm _).trans_eq
              (lintegral_congr fun y ↦ eNorm_mul (ψ y) (f' (x₀, y)))
          have hf'_sl : AEMeasurable (fun y : Fin N → PosHalfLine ↦ ‖f' (x₀, y)‖ₑ) μ' :=
            (hf'_sm.measurable.comp (measurable_prodMk_left (x := x₀))).eNorm.aemeasurable
          have h2h := ENNReal.lintegral_mul_le_Lp_mul_Lq μ' Real.HolderConjugate.two_two
            hψ_meas.eNorm.aemeasurable hf'_sl
          calc ‖K x₀‖ₑ ^ (2 : ℝ)
              ≤ ((∫⁻ y, ‖ψ y‖ₑ ^ (2 : ℝ) ∂μ') ^ (1 / 2 : ℝ) *
                  (∫⁻ y, ‖f' (x₀, y)‖ₑ ^ (2 : ℝ) ∂μ') ^ (1 / 2 : ℝ)) ^ (2 : ℝ) :=
                ENNReal.rpow_le_rpow (h1.trans h2h) (by positivity)
            _ = (∫⁻ y, ‖ψ y‖ₑ ^ (2 : ℝ) ∂μ') * (∫⁻ y, ‖f' (x₀, y)‖ₑ ^ (2 : ℝ) ∂μ') := by
                rw [ENNReal.mul_rpow_of_nonneg _ _ (by positivity), ← ENNReal.rpow_mul,
                  ← ENNReal.rpow_mul]
                norm_num
        refine ne_of_lt (lt_of_le_of_lt (lintegral_mono hle) ?_)
        rw [lintegral_const_mul' _ _ hψ_lint_lt.ne]
        exact ENNReal.mul_lt_top hψ_lint_lt hf'_lint
      have hdom_y : Integrable (fun y : Fin N → PosHalfLine ↦
          ∏ j : Fin N, |laguerreBesselFun (α j.succ) (n' j) (y j).val| *
            Real.exp (A j.succ * (y j).val)) μ' :=
        Integrable.fin_nat_prod (E := fun _ : Fin N ↦ PosHalfLine)
          (μ := fun j : Fin N ↦ besselMeasure1DSub (α j.succ))
          (fun j ↦ integrable_abs_laguerreBesselFun_mul_exp (hα j.succ) (n' j) (A j.succ))
      set I' : ℝ := ∫ y, (∏ j : Fin N, |laguerreBesselFun (α j.succ) (n' j) (y j).val| *
          Real.exp (A j.succ * (y j).val)) ∂μ'
      have hH_bound : ∀ᵐ x₀ ∂μ₀, ‖H x₀‖ ≤ (M * I') * Real.exp (A 0 * x₀.val) := by
        filter_upwards [hg'_slice_bound] with x₀ hx₀
        have hint_sl : Integrable (fun y ↦ ‖ψ y * g' (x₀, y)‖) μ' := by
          refine (hdom_y.const_mul (M * Real.exp (A 0 * x₀.val))).mono'
            ((hψ_meas.stronglyMeasurable.mul (hg'_sm.comp_measurable
              (measurable_prodMk_left (x := x₀)))).norm.aestronglyMeasurable) ?_
          filter_upwards [hx₀] with y hy
          rw [Real.norm_of_nonneg (norm_nonneg _), norm_mul,
            show ‖ψ y‖ = ∏ j : Fin N, |laguerreBesselFun (α j.succ) (n' j) (y j).val| by
              dsimp [ψ]; rw [norm_prod]
              exact Finset.prod_congr rfl fun j _ ↦ by rw [Complex.norm_real, Real.norm_eq_abs]]
          have hnn : 0 ≤ ∏ j : Fin N, |laguerreBesselFun (α j.succ) (n' j) (y j).val| :=
            Finset.prod_nonneg fun _ _ ↦ abs_nonneg _
          calc (∏ j : Fin N, |laguerreBesselFun (α j.succ) (n' j) (y j).val|) * ‖g' (x₀, y)‖
              ≤ (∏ j : Fin N, |laguerreBesselFun (α j.succ) (n' j) (y j).val|) *
                  ((M * Real.exp (A 0 * x₀.val)) *
                    ∏ j : Fin N, Real.exp (A j.succ * (y j).val)) :=
                mul_le_mul_of_nonneg_left hy hnn
            _ = M * Real.exp (A 0 * x₀.val) *
                  ∏ j : Fin N, |laguerreBesselFun (α j.succ) (n' j) (y j).val| *
                    Real.exp (A j.succ * (y j).val) := by
                rw [Finset.prod_mul_distrib]; ring
        calc ‖H x₀‖ ≤ ∫ y, ‖ψ y * g' (x₀, y)‖ ∂μ' := norm_integral_le_integral_norm _
          _ ≤ ∫ y, (M * Real.exp (A 0 * x₀.val)) *
                (∏ j : Fin N, |laguerreBesselFun (α j.succ) (n' j) (y j).val| *
                  Real.exp (A j.succ * (y j).val)) ∂μ' := by
              refine integral_mono_ae hint_sl (hdom_y.const_mul _) ?_
              filter_upwards [hx₀] with y hy
              rw [norm_mul, show ‖ψ y‖ =
                  ∏ j : Fin N, |laguerreBesselFun (α j.succ) (n' j) (y j).val| by
                dsimp [ψ]; rw [norm_prod]
                exact Finset.prod_congr rfl fun j _ ↦ by rw [Complex.norm_real, Real.norm_eq_abs]]
              have hnn : 0 ≤ ∏ j : Fin N, |laguerreBesselFun (α j.succ) (n' j) (y j).val| :=
                Finset.prod_nonneg fun _ _ ↦ abs_nonneg _
              calc (∏ j : Fin N, |laguerreBesselFun (α j.succ) (n' j) (y j).val|) * ‖g' (x₀, y)‖
                  ≤ (∏ j : Fin N, |laguerreBesselFun (α j.succ) (n' j) (y j).val|) *
                      ((M * Real.exp (A 0 * x₀.val)) *
                        ∏ j : Fin N, Real.exp (A j.succ * (y j).val)) :=
                    mul_le_mul_of_nonneg_left hy hnn
                _ = M * Real.exp (A 0 * x₀.val) *
                      ∏ j : Fin N, |laguerreBesselFun (α j.succ) (n' j) (y j).val| *
                        Real.exp (A j.succ * (y j).val) := by
                    rw [Finset.prod_mul_distrib]; ring
          _ = (M * I') * Real.exp (A 0 * x₀.val) := by rw [integral_const_mul]; ring
      have h1d_eq (n₀ : ℕ) :
          ∫ x₀, (laguerreBesselFun (α 0) n₀ x₀.val : ℂ) * H x₀ ∂μ₀ =
          ∫ x₀, (laguerreBesselFun (α 0) n₀ x₀.val : ℂ) * (hK_mem.toLp K) x₀ ∂μ₀ := by
        let Φ : PosHalfLine × (Fin N → PosHalfLine) → ℂ := fun p ↦
          (laguerreBesselFun (α 0) n₀ p.1.val : ℂ) * ψ p.2
        let m : Fin (N + 1) → ℕ := Fin.cons n₀ n'
        have hΦ_mem : MemLp Φ 2 (μ₀.prod μ') := by
          have h2 := (memLp_prod_laguerreBessel' hα m).comp_measurePreserving hes
          refine h2.ae_eq (Filter.Eventually.of_forall fun p ↦ ?_)
          simp [Φ, ψ, m, e, MeasurableEquiv.piFinSuccAbove_symm_apply, Fin.insertNthEquiv,
            Fin.prod_univ_succ]
        have hint_g : Integrable (fun p : PosHalfLine × (Fin N → PosHalfLine) ↦ Φ p * g' p)
            (μ₀.prod μ') := by
          have hdom_p : Integrable (fun p : PosHalfLine × (Fin N → PosHalfLine) ↦
              M * ((|laguerreBesselFun (α 0) n₀ p.1.val| * Real.exp (A 0 * p.1.val)) *
                (∏ j : Fin N, |laguerreBesselFun (α j.succ) (n' j) (p.2 j).val| *
                  Real.exp (A j.succ * (p.2 j).val)))) (μ₀.prod μ') :=
            ((integrable_abs_laguerreBesselFun_mul_exp (hα 0) n₀ (A 0)).mul_prod hdom_y).const_mul M
          refine hdom_p.mono' (hΦ_mem.aestronglyMeasurable.mul hg'_sm.aestronglyMeasurable) ?_
          filter_upwards [hg'_bound] with p hp
          have hΦn : ‖Φ p‖ = |laguerreBesselFun (α 0) n₀ p.1.val| *
              ∏ j : Fin N, |laguerreBesselFun (α j.succ) (n' j) (p.2 j).val| := by
            dsimp [Φ, ψ]; rw [norm_mul, Complex.norm_real, Real.norm_eq_abs, norm_prod]
            congr 1; exact Finset.prod_congr rfl fun j _ ↦ by
              rw [Complex.norm_real, Real.norm_eq_abs]
          have hnn : 0 ≤ ‖Φ p‖ := norm_nonneg _
          rw [norm_mul]
          calc ‖Φ p‖ * ‖g' p‖
              ≤ ‖Φ p‖ * ((M * Real.exp (A 0 * p.1.val)) *
                  ∏ j : Fin N, Real.exp (A j.succ * (p.2 j).val)) :=
                mul_le_mul_of_nonneg_left hp hnn
            _ = M * ((|laguerreBesselFun (α 0) n₀ p.1.val| * Real.exp (A 0 * p.1.val)) *
                  (∏ j : Fin N, |laguerreBesselFun (α j.succ) (n' j) (p.2 j).val| *
                    Real.exp (A j.succ * (p.2 j).val))) := by
                rw [hΦn, Finset.prod_mul_distrib]; ring
        have hint_f : Integrable (fun p : PosHalfLine × (Fin N → PosHalfLine) ↦ Φ p * f' p)
            (μ₀.prod μ') := hΦ_mem.integrable_mul hf'_mem
        have hlhs : ∫ x₀, (laguerreBesselFun (α 0) n₀ x₀.val : ℂ) * H x₀ ∂μ₀ =
            ∫ p, Φ p * g' p ∂(μ₀.prod μ') := by
          rw [integral_prod _ hint_g]
          refine integral_congr_ae (Filter.Eventually.of_forall fun x₀ ↦ ?_)
          dsimp [H, Φ]; rw [← integral_const_mul]; congr 1; ext y; ring
        have hrhs : ∫ x₀, (laguerreBesselFun (α 0) n₀ x₀.val : ℂ) * (hK_mem.toLp K) x₀ ∂μ₀ =
            ∫ p, Φ p * f' p ∂(μ₀.prod μ') := by
          have hcongr : ∫ x₀, (laguerreBesselFun (α 0) n₀ x₀.val : ℂ) * (hK_mem.toLp K) x₀ ∂μ₀ =
              ∫ x₀, (laguerreBesselFun (α 0) n₀ x₀.val : ℂ) * K x₀ ∂μ₀ :=
            integral_congr_ae (hK_mem.coeFn_toLp.mono fun x₀ hx ↦ by dsimp only; rw [hx])
          rw [hcongr, integral_prod _ hint_f]
          refine integral_congr_ae (Filter.Eventually.of_forall fun x₀ ↦ ?_)
          dsimp [K, Φ]; rw [← integral_const_mul]; congr 1; ext y; ring
        have hcg : ∫ p, Φ p * g' p ∂(μ₀.prod μ') = ∫ p, Φ p * g₁ p ∂(μ₀.prod μ') :=
          integral_congr_ae (hg₁g'.symm.mono fun p hp ↦ by dsimp only; rw [hp])
        have hcf : ∫ p, Φ p * f' p ∂(μ₀.prod μ') = ∫ p, Φ p * f₁ p ∂(μ₀.prod μ') :=
          integral_congr_ae (hf₁f'.symm.mono fun p hp ↦ by dsimp only; rw [hp])
        rw [hlhs, hrhs, hcg, hcf]
        have hback_g := hes.integral_comp' (g := fun x : Fin (N + 1) → PosHalfLine ↦
          (∏ j : Fin (N + 1), (laguerreBesselFun (α j) (m j) (x j).val : ℂ)) * g x)
        have hback_f := hes.integral_comp' (g := fun x : Fin (N + 1) → PosHalfLine ↦
          (∏ j : Fin (N + 1), (laguerreBesselFun (α j) (m j) (x j).val : ℂ)) * f x)
        have hpt_g : (fun p : PosHalfLine × (Fin N → PosHalfLine) ↦ Φ p * g₁ p) =
            fun p ↦ (∏ j : Fin (N + 1),
              (laguerreBesselFun (α j) (m j) ((e.symm p) j).val : ℂ)) * g (e.symm p) := by
          ext p; simp [Φ, ψ, m, g₁, e, MeasurableEquiv.piFinSuccAbove_symm_apply,
            Fin.insertNthEquiv, Fin.prod_univ_succ]
        have hpt_f : (fun p : PosHalfLine × (Fin N → PosHalfLine) ↦ Φ p * f₁ p) =
            fun p ↦ (∏ j : Fin (N + 1),
              (laguerreBesselFun (α j) (m j) ((e.symm p) j).val : ℂ)) * f (e.symm p) := by
          ext p; simp [Φ, ψ, m, f₁, e, MeasurableEquiv.piFinSuccAbove_symm_apply,
            Fin.insertNthEquiv, Fin.prod_univ_succ]
        rw [hpt_g, hpt_f, hback_g, hback_f, heq m]
      have hHK := eq_ae_of_integral_laguerreBesselFun_eq (hα 0) hH_sm.aestronglyMeasurable
        hH_bound (hK_mem.toLp K) h1d_eq
      filter_upwards [hHK, hK_mem.coeFn_toLp] with x₀ h1 h2
      exact h1.trans h2
    have hae_all : ∀ᵐ x₀ ∂μ₀, ∀ n' : Fin N → ℕ,
        ∫ y, (∏ j : Fin N, (laguerreBesselFun (α j.succ) (n' j) (y j).val : ℂ)) * g' (x₀, y) ∂μ' =
        ∫ y, (∏ j : Fin N, (laguerreBesselFun (α j.succ) (n' j) (y j).val : ℂ)) * f' (x₀, y) ∂μ' :=
      ae_all_iff.mpr hslice_eq
    have hae_slice_ae : ∀ᵐ x₀ ∂μ₀, (fun y ↦ g' (x₀, y)) =ᵐ[μ'] (fun y ↦ f' (x₀, y)) := by
      filter_upwards [hae_slice_lt, hg'_slice_bound, hae_all] with x₀ hlt hbd hall
      have hsm_sl : AEStronglyMeasurable (fun y ↦ f' (x₀, y)) μ' :=
        (hf'_sm.comp_measurable (measurable_prodMk_left (x := x₀))).aestronglyMeasurable
      have hgf_mem : MemLp (fun y ↦ f' (x₀, y)) 2 μ' := by
        rw [memLp_iff_eLpNorm_of_ne_zero (by norm_num),
          eLpNorm_eq_lintegral_rpow_eNorm_toReal (by norm_num) ENNReal.ofNat_ne_top hsm_sl]
        have h2 : (2 : ℝ≥0∞).toReal = 2 := by norm_num
        simp only [h2, one_div]
        exact ENNReal.rpow_lt_top_of_nonneg (by positivity) hlt.ne
      exact ih (fun j ↦ hα j.succ)
        (hg'_sm.comp_measurable (measurable_prodMk_left (x := x₀))).aestronglyMeasurable
        hgf_mem hbd hall
    have hprod_zero : ∫⁻ p, ‖g' p - f' p‖ₑ ∂(μ₀.prod μ') = 0 := by
      have hm : Measurable (fun p : PosHalfLine × (Fin N → PosHalfLine) ↦ ‖g' p - f' p‖ₑ) :=
        (hg'_sm.sub hf'_sm).measurable.eNorm
      rw [lintegral_prod _ hm.aemeasurable]
      have hz : ∀ᵐ x₀ ∂μ₀, ∫⁻ y, ‖g' (x₀, y) - f' (x₀, y)‖ₑ ∂μ' = 0 := by
        filter_upwards [hae_slice_ae] with x₀ hx₀
        have heq0 : (fun y ↦ ‖g' (x₀, y) - f' (x₀, y)‖ₑ) =ᵐ[μ'] fun _ ↦ (0 : ℝ≥0∞) :=
          hx₀.mono fun y hy ↦ by simp only [hy, sub_self, eNorm_zero]
        rw [lintegral_congr_ae heq0, lintegral_zero]
      rw [lintegral_congr_ae hz, lintegral_zero]
    have hgf'_ae : g' =ᵐ[μ₀.prod μ'] f' := by
      filter_upwards [(lintegral_eq_zero_iff (hg'_sm.sub hf'_sm).measurable.eNorm).mp hprod_zero]
        with p hp
      exact sub_eq_zero.mp (eNorm_eq_zero.mp hp)
    have hgf₁ : g₁ =ᵐ[μ₀.prod μ'] f₁ := (hg₁g'.trans hgf'_ae).trans hf₁f'.symm
    filter_upwards [he.quasiMeasurePreserving.ae hgf₁] with x hx
    simpa [g₁, f₁, Function.comp_def, e.symm_apply_apply] using hx

/-- **`N`-dimensional `L²` uniqueness bridge** for product Laguerre–Bessel functions: if
`g : PosOrthant N → ℂ` is `AEStronglyMeasurable` with coordinatewise exponential growth
`‖g ξ‖ ≤ M * ∏ j, exp (A j * ξ.val j)` a.e., `f : Lp ℂ 2 (besselMeasure α)`, and `g` has the same
`besselMeasure α`-integrals against every `laguerreBesselFunPi α n` as `f`, then
`g =ᵐ[besselMeasure α] f`. -/
theorem eq_ae_of_integral_laguerreBesselFunPi_eq {N : ℕ} {α : Fin N → ℝ} (hα : ∀ j, -1 < α j)
    {g : PosOrthant N → ℂ} (hg_meas : AEStronglyMeasurable g (besselMeasure α))
    {M : ℝ} {A : Fin N → ℝ}
    (hg_bound : ∀ᵐ ξ : PosOrthant N ∂(besselMeasure α),
      ‖g ξ‖ ≤ M * ∏ j : Fin N, Real.exp (A j * ξ.val j))
    (f : Lp ℂ 2 (besselMeasure α))
    (heq : ∀ n : Fin N → ℕ,
      ∫ ξ : PosOrthant N, (laguerreBesselFunPi α n ξ : ℂ) * g ξ ∂(besselMeasure α) =
        ∫ ξ : PosOrthant N, (laguerreBesselFunPi α n ξ : ℂ) * f ξ ∂(besselMeasure α)) :
    g =ᵐ[besselMeasure α] f := by
  have hsf : ∀ j, SigmaFinite (besselMeasure1DSub (α j)) := fun j ↦
    sigmaFinite_besselMeasure1DSub (hα j)
  let e := posOrthantMeasurableEquiv N
  have hmp : MeasurePreserving e (Measure.pi fun j : Fin N ↦ besselMeasure1DSub (α j))
      (besselMeasure α) := ⟨e.measurable, by rw [besselMeasure_def]⟩
  have hmps : MeasurePreserving e.symm (besselMeasure α)
      (Measure.pi fun j : Fin N ↦ besselMeasure1DSub (α j)) := hmp.symm e
  have hpi := eq_ae_of_integral_laguerreBesselFun_pi_eq hα
    (hg_meas.comp_quasiMeasurePreserving hmp.quasiMeasurePreserving)
    ((Lp.memLp f).comp_measurePreserving hmp)
    (by
      filter_upwards [hmp.quasiMeasurePreserving.ae hg_bound] with y hy
      simpa [e, posOrthantMeasurableEquiv_apply_val] using hy)
    (fun n ↦ by
      have h1 := hmp.integral_comp' (g := fun ξ : PosOrthant N ↦
        (laguerreBesselFunPi α n ξ : ℂ) * g ξ)
      have h2 := hmp.integral_comp' (g := fun ξ : PosOrthant N ↦
        (laguerreBesselFunPi α n ξ : ℂ) * f ξ)
      have hp (y : Fin N → PosHalfLine) :
          (∏ j : Fin N, (laguerreBesselFun (α j) (n j) (y j).val : ℂ)) =
          (laguerreBesselFunPi α n (e y) : ℂ) := by
        rw [laguerreBesselFunPi_def, Complex.ofReal_prod]
        refine Finset.prod_congr rfl fun j _ ↦ ?_
        simp only [e, posOrthantMeasurableEquiv_apply_val]
      simp only [Function.comp_apply]
      simp_rw [hp]
      rw [h1, h2, heq n])
  filter_upwards [hmps.quasiMeasurePreserving.ae hpi] with ξ hξ
  simpa [Function.comp_def, e.apply_symm_apply] using hξ

end MeasureTheory
