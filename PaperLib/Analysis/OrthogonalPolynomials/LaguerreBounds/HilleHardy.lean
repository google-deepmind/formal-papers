/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import PaperLib.Analysis.OrthogonalPolynomials.LaguerreBounds.Defs
public import PaperLib.Analysis.RadonTransform.BesselZero
public import TauCeti.Analysis.SpecialFunctions.Bessel.I

import PaperLib.Analysis.Fourier.BesselHankel.Kernel
import PaperLib.Analysis.SpecialFunctions.ModifiedBessel.Asymptotics
import Mathlib.Analysis.SpecialFunctions.Gamma.Basic
import Mathlib.MeasureTheory.Integral.DominatedConvergence
import TauCeti.MeasureTheory.Integral.RpowLaplace

/-!
# Sonine Representation, Hille–Hardy Bilinear Formula, and Large-Argument Laguerre Bounds

Establishes the analytic Bessel-integral bridge for the generalized Laguerre polynomials and
orthonormal Laguerre functions (`-1 < β`):

* `Real.integrableOn_sonineLaguerreKernel` and
  `Real.rpow_mul_exp_neg_mul_eval_genLaguerre_eq_integral`: Sonine's Bessel integral
  `t ^ (β / 2) * exp (-t) * L_m^{(β)}(t) = (m!)⁻¹ ∫₀^∞ u ^ (m + β / 2) e^{-u} J_β(2√(tu)) du`.
* `Real.hasSum_eval_genLaguerre_mul_div_Gamma`: Laguerre–Bessel generating series
  `∑' m, L_m^{(β)}(y) * w ^ m / Γ(m + β + 1) = exp w * (y * w) ^ (-β / 2) * J_β(2√(y w))`.
* `Real.hasSum_laguerreFun_mul_pow`: the full **Hille–Hardy bilinear generating formula**
  `∑' m, φ_m^{(β)}(t) * φ_m^{(β)}(y) * z ^ m =
  z ^ (-β / 2) / (1 - z) * exp (-(t + y) / 2 * ((1 + z) / (1 - z))) * I_β(2√(tyz) / (1 - z))`
  for `-1 < β`, `0 < t`, `0 < y`, and `0 < z < 1`, proved via Sonine's integral and Weber's
  second exponential integral (`MeasureTheory.integral_exp_neg_mul_sq_mul_hankelKernel1D_mul`).
* `Real.exists_abs_laguerreFun_le_of_large`: uniform diagonal large-argument bound
  `|φ_m^{(β)}(t)| ≤ C(β)` for `0 ≤ β`, `1 ≤ m`, and `t ≥ 2 * m + β + 1`.

## Main declarations

* `Real.integrableOn_sonineLaguerreKernel`,
  `Real.rpow_mul_exp_neg_mul_eval_genLaguerre_eq_integral`.
* `Real.hasSum_eval_genLaguerre_mul_div_Gamma`, `Real.hasSum_laguerreFun_mul_pow`.
* `Real.exists_abs_laguerreFun_le_of_large`.

## References

* S. G. Solodky, Y. A. Volynets, *Numerical differentiation of functions on the half-line in a
  weighted uniform metric*, arXiv:2609.23833 (2026) (source licensed under CC0 1.0).
-/

public section

noncomputable section

open Finset Filter MeasureTheory Set
open scoped Nat Real

namespace Real

/-! ### 1. Auxiliary Measurability, Antidiagonal Sums, and Modified Bessel Bounds -/

private lemma measurable_besselJ (ν : ℝ) : Measurable (besselJ ν) := by
  have heq : besselJ ν = fun x ↦ (x / 2) ^ ν *
      (Complex.regularizedHGFun 0 {((ν + 1 : ℝ) : ℂ)} (-((x / 2) ^ 2) : ℝ)).re :=
    funext (besselJ_eq_rpow_mul ν)
  rw [heq]
  exact ((measurable_id.div_const 2).pow_const ν).mul
    ((Complex.continuous_regularizedHGFun_zero_singleton_ofReal_re.comp
      (continuous_const.prodMk ((continuous_id.div_const 2).pow 2).neg)).measurable)

private def antidiagSigmaEquiv : (Σ m : ℕ, Fin (m + 1)) ≃ ℕ × ℕ where
  toFun s := (s.2.val, s.1 - s.2.val)
  invFun p := ⟨p.1 + p.2, ⟨p.1, Nat.lt_succ_of_le (Nat.le_add_right _ _)⟩⟩
  left_inv := fun ⟨m, ⟨j, hj⟩⟩ ↦ by
    refine Sigma.ext (by dsimp; omega) ?_
    exact (Fin.heq_ext_iff (by dsimp; omega)).mpr rfl
  right_inv := fun ⟨j, k⟩ ↦ Prod.ext rfl (by dsimp; omega)

private lemma hasSum_mul_of_norm {ι κ : Type*} {f : ι → ℝ} {g : κ → ℝ} {A B : ℝ}
    (hf : HasSum f A) (hg : HasSum g B)
    (hfa : Summable fun i ↦ ‖f i‖) (hga : Summable fun j ↦ ‖g j‖) :
    HasSum (fun p : ι × κ ↦ f p.1 * g p.2) (A * B) :=
  hf.mul hg (Summable.of_norm (by
    simp_rw [norm_mul]
    exact hfa.mul_of_nonneg hga (fun _ ↦ norm_nonneg _) (fun _ ↦ norm_nonneg _)))

private lemma hasSum_sum_range_mul_of_norm {f g : ℕ → ℝ} {A B : ℝ}
    (hf : HasSum f A) (hg : HasSum g B)
    (hfa : Summable fun i ↦ ‖f i‖) (hga : Summable fun j ↦ ‖g j‖) :
    HasSum (fun m : ℕ ↦ ∑ j ∈ range (m + 1), f j * g (m - j)) (A * B) := by
  have hprod := antidiagSigmaEquiv.hasSum_iff.mpr (hasSum_mul_of_norm hf hg hfa hga)
  have hsig := hprod.sigma fun _ ↦ hasSum_fintype _
  refine hsig.congr_fun fun m ↦ ?_
  rw [Finset.sum_range]
  simp [antidiagSigmaEquiv]

private lemma besselI_le_mul_rpow_exp {β : ℝ} (hβ : -1 < β) :
    ∃ C > 0, ∀ {w : ℝ}, 0 < w → besselI β w ≤ C * w ^ β * exp (2 * w) := by
  obtain ⟨_, c₂, _, hc₂, hbd⟩ := exists_besselI_bounds hβ
  refine ⟨c₂, hc₂, fun {w} hw ↦ ?_⟩
  have h1w : (1 : ℝ) ≤ 1 + w := by linarith
  have hexp : 1 + w ≤ exp w := by linarith [add_one_le_exp w]
  have hpow : (1 + w) ^ (-β - 1 / 2) ≤ exp w := by
    by_cases hneg : -β - 1 / 2 ≤ 0
    · exact (rpow_le_one_of_one_le_of_nonpos h1w hneg).trans (one_le_exp hw.le)
    · push Not at hneg
      have hle1 : -β - 1 / 2 ≤ (1 : ℝ) := by linarith
      calc (1 + w) ^ (-β - 1 / 2)
          ≤ (1 + w) ^ (1 : ℝ) := rpow_le_rpow_of_exponent_le h1w hle1
        _ = 1 + w := rpow_one _
        _ ≤ exp w := hexp
  calc besselI β w
      ≤ c₂ * w ^ β * (1 + w) ^ (-β - 1 / 2) * exp w := (hbd w hw).2
    _ ≤ c₂ * w ^ β * exp w * exp w := by
        have h1 : 0 ≤ c₂ * w ^ β := by positivity
        have h2 : 0 ≤ exp w := (exp_pos w).le
        exact mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hpow h1) h2
    _ = c₂ * w ^ β * exp (2 * w) := by rw [mul_assoc _ (exp w) (exp w), ← exp_add]; ring_nf

private lemma exp_linear_sqrt_sub_le {A a u : ℝ} (ha : 0 < a) (hu : 0 ≤ u) :
    exp (A * sqrt u - 2 * a * u) ≤ exp (A ^ 2 / (4 * a)) * exp (-a * u) := by
  rw [← exp_add]
  refine exp_le_exp.mpr ?_
  have hsq : 0 ≤ (2 * a * sqrt u - A) ^ 2 := sq_nonneg _
  have hsu : sqrt u ^ 2 = u := sq_sqrt hu
  have hdiv : 0 ≤ ((2 * a * sqrt u - A) ^ 2) / (4 * a) := div_nonneg hsq (by positivity)
  have hlin : (2 * a * sqrt u - A) ^ 2 / (4 * a) = a * u - A * sqrt u + A ^ 2 / (4 * a) := by
    calc (2 * a * sqrt u - A) ^ 2 / (4 * a)
        = (4 * a ^ 2 * sqrt u ^ 2 - 4 * a * A * sqrt u + A ^ 2) / (4 * a) := by ring
      _ = (4 * a ^ 2 * u - 4 * a * A * sqrt u + A ^ 2) / (4 * a) := by rw [hsu]
      _ = a * u - A * sqrt u + A ^ 2 / (4 * a) := by field_simp [ha.ne']
  linarith

private lemma choose_mul_pow_div_factorial_hasSum (k : ℕ) (x : ℝ) :
    HasSum (fun j : ℕ ↦ (j.choose k : ℝ) * (x ^ j / (j ! : ℝ)))
      (x ^ k / (k ! : ℝ) * exp x) := by
  have hexp : HasSum (fun s : ℕ ↦ (x ^ k / (k ! : ℝ)) * (x ^ s / (s ! : ℝ)))
      (x ^ k / (k ! : ℝ) * exp x) := by
    rw [exp_eq_exp_ℝ]
    exact (NormedSpace.expSeries_div_hasSum_exp x).mul_left _
  rw [← hasSum_nat_add_iff' k]
  have hpref : ∑ i ∈ range k, (i.choose k : ℝ) * (x ^ i / (i ! : ℝ)) = 0 := by
    refine Finset.sum_eq_zero fun i hi ↦ ?_
    rw [Nat.choose_eq_zero_of_lt (mem_range.mp hi), Nat.cast_zero, zero_mul]
  rw [hpref, sub_zero]
  refine hexp.congr_fun fun s ↦ ?_
  have hsk : k ≤ s + k := Nat.le_add_left k s
  have hnat : (s + k).choose k * (k ! * s !) = (s + k)! := by
    have h := Nat.choose_mul_factorial_mul_factorial hsk
    rwa [Nat.add_sub_cancel, mul_assoc] at h
  have hcast : ((s + k).choose k : ℝ) * ((k ! : ℝ) * (s ! : ℝ)) = ((s + k)! : ℝ) := by
    exact_mod_cast hnat
  have hk0 : (k ! : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr k.factorial_ne_zero
  have hs0 : (s ! : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr s.factorial_ne_zero
  have hsk0 : ((s + k)! : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (s + k).factorial_ne_zero
  rw [pow_add]
  field_simp [hk0, hs0, hsk0]
  linear_combination x ^ k * x ^ s * hcast

/-! ### 2. Sonine–Hankel Integral Representation -/

private lemma integrableOn_sonine_bound {β : ℝ} (hβ : -1 < β) (m : ℕ) {t : ℝ} (ht : 0 < t) :
    IntegrableOn
      (fun u : ℝ ↦ u ^ ((m : ℝ) + β / 2) * exp (-u) * besselI β (2 * sqrt (t * u)))
      (Ioi 0) := by
  obtain ⟨C, _, hbd⟩ := besselI_le_mul_rpow_exp hβ
  let A : ℝ := 4 * sqrt t
  have hint : IntegrableOn
      (fun u : ℝ ↦ (C * (2 * sqrt t) ^ β * exp (A ^ 2 / 2)) *
        (u ^ ((m : ℝ) + β) * exp (-(1 / 2 : ℝ) * u)))
      (Ioi 0) := by
    have h := TauCeti.integrableOn_rpow_mul_exp_neg_mul_Ioi
      (a := (m : ℝ) + β + 1) (r := 1 / 2) (by linarith [Nat.cast_nonneg (α := ℝ) m]) (by norm_num)
    refine IntegrableOn.congr_fun
      (h.const_mul (C * (2 * sqrt t) ^ β * exp (A ^ 2 / 2)))
      (fun u _ ↦ ?_) measurableSet_Ioi
    simp only [add_sub_cancel_right, neg_mul]
  have hmeas : AEStronglyMeasurable
      (fun u : ℝ ↦ u ^ ((m : ℝ) + β / 2) * exp (-u) * besselI β (2 * sqrt (t * u)))
      (volume.restrict (Ioi 0)) :=
    (((measurable_id'.pow_const _).mul (continuous_exp.comp continuous_neg).measurable).mul
      (measurable_besselI.comp (measurable_const.prodMk (measurable_const.mul
        ((measurable_const.mul measurable_id').sqrt))))).aestronglyMeasurable
  refine hint.mono' hmeas ?_
  filter_upwards [ae_restrict_mem measurableSet_Ioi] with u hu
  have hu0 : 0 < u := mem_Ioi.mp hu
  have hwu : 0 < 2 * sqrt (t * u) := by positivity
  have hnn : 0 ≤ besselI β (2 * sqrt (t * u)) := (besselI_pos hβ hwu).le
  have hI : besselI β (2 * sqrt (t * u)) ≤ C * (2 * sqrt (t * u)) ^ β * exp (4 * sqrt (t * u)) := by
    simpa [show 2 * (2 * sqrt (t * u)) = 4 * sqrt (t * u) by ring] using hbd hwu
  have hpow1 : (2 * sqrt (t * u)) ^ β = (2 * sqrt t) ^ β * u ^ (β / 2) := by
    rw [sqrt_mul ht.le, ← mul_assoc, mul_rpow (by positivity) (sqrt_nonneg u), sqrt_eq_rpow u,
      ← rpow_mul hu0.le]
    ring_nf
  have hpow2 : u ^ ((m : ℝ) + β / 2) * u ^ (β / 2) = u ^ ((m : ℝ) + β) := by
    rw [← rpow_add hu0]
    congr 1
    ring
  have hexp_sq := exp_linear_sqrt_sub_le (A := A) (a := (1 / 2 : ℝ)) (u := u) (by norm_num) hu0.le
  rw [norm_eq_abs, abs_of_nonneg (mul_nonneg (mul_nonneg (rpow_nonneg hu0.le _) (exp_pos _).le)
    hnn)]
  calc u ^ ((m : ℝ) + β / 2) * exp (-u) * besselI β (2 * sqrt (t * u))
      ≤ u ^ ((m : ℝ) + β / 2) * exp (-u) *
          (C * (2 * sqrt (t * u)) ^ β * exp (4 * sqrt (t * u))) := by gcongr
    _ = C * (2 * sqrt t) ^ β * (u ^ ((m : ℝ) + β / 2) * u ^ (β / 2)) *
          (exp (-u) * exp (4 * sqrt t * sqrt u)) := by
        rw [hpow1, sqrt_mul ht.le, mul_assoc 4 (sqrt t) (sqrt u)]
        ring
    _ = C * (2 * sqrt t) ^ β * u ^ ((m : ℝ) + β) * exp (A * sqrt u - 2 * (1 / 2 : ℝ) * u) := by
        rw [hpow2, ← exp_add]
        congr 2
        dsimp [A]
        ring
    _ ≤ C * (2 * sqrt t) ^ β * u ^ ((m : ℝ) + β) *
          (exp (A ^ 2 / (4 * (1 / 2 : ℝ))) * exp (-(1 / 2 : ℝ) * u)) := by
        gcongr
    _ = C * (2 * sqrt t) ^ β * exp (A ^ 2 / 2) * (u ^ ((m : ℝ) + β) * exp (-(1 / 2 : ℝ) * u)) := by
        norm_num [show A ^ 2 / (4 * (1 / 2 : ℝ)) = A ^ 2 / 2 by ring]
        ring

/-- Integrability of Sonine's Laguerre–Bessel kernel on `(0, ∞)` for `-1 < β`, `m : ℕ`,
and `0 < t`. -/
theorem integrableOn_sonineLaguerreKernel {β : ℝ} (hβ : -1 < β) (m : ℕ) {t : ℝ} (ht : 0 < t) :
    IntegrableOn
      (fun u : ℝ ↦ u ^ ((m : ℝ) + β / 2) * exp (-u) * besselJ β (2 * sqrt (t * u)))
      (Ioi 0) := by
  have hbd := integrableOn_sonine_bound hβ m ht
  have hmeas : AEStronglyMeasurable
      (fun u : ℝ ↦ u ^ ((m : ℝ) + β / 2) * exp (-u) * besselJ β (2 * sqrt (t * u)))
      (volume.restrict (Ioi 0)) :=
    (((measurable_id'.pow_const _).mul (continuous_exp.comp continuous_neg).measurable).mul
      ((measurable_besselJ β).comp (measurable_const.mul
        ((measurable_const.mul measurable_id').sqrt)))).aestronglyMeasurable
  refine hbd.mono' hmeas ?_
  filter_upwards [ae_restrict_mem measurableSet_Ioi] with u hu
  have hu0 : 0 < u := mem_Ioi.mp hu
  let g : ℕ → ℝ := fun j ↦
    (-1 : ℝ) ^ j * (sqrt (t * u)) ^ (2 * j + β) / (j ! * Gamma (j + β + 1))
  let gb : ℕ → ℝ := fun j ↦
    (sqrt (t * u)) ^ (2 * j + β) / (j ! * Gamma (j + β + 1))
  have hsJ : HasSum g (besselJ β (2 * sqrt (t * u))) := by
    simpa [g] using hasSum_besselJ β (2 * sqrt (t * u))
  have hsI : HasSum gb (besselI β (2 * sqrt (t * u))) := by
    simpa [gb] using hasSum_besselI β (2 * sqrt (t * u))
  have hJ_le_I : |besselJ β (2 * sqrt (t * u))| ≤ besselI β (2 * sqrt (t * u)) := by
    rw [← hsJ.tsum_eq, ← hsI.tsum_eq, ← Real.norm_eq_abs]
    have hnorm : ∀ j, ‖g j‖ ≤ gb j := fun j ↦ by
      have hΓ : 0 < Gamma ((j : ℝ) + β + 1) :=
        Gamma_pos_of_pos (by linarith [Nat.cast_nonneg (α := ℝ) j])
      dsimp [g, gb]
      rw [abs_div, abs_mul, abs_pow, abs_neg, abs_one, one_pow, one_mul,
        abs_of_nonneg (by positivity), abs_of_pos (mul_pos (by positivity) hΓ)]
    have hsum_norm : Summable fun j ↦ ‖g j‖ :=
      hsI.summable.of_nonneg_of_le (fun _ ↦ norm_nonneg _) hnorm
    exact (norm_tsum_le_tsum_norm hsum_norm).trans (hsum_norm.tsum_le_tsum hnorm hsI.summable)
  rw [norm_eq_abs, abs_mul, abs_of_nonneg (mul_nonneg (rpow_nonneg hu0.le _) (exp_pos _).le)]
  exact mul_le_mul_of_nonneg_left hJ_le_I (mul_nonneg (rpow_nonneg hu0.le _) (exp_pos _).le)

/-- **Sonine–Hankel integral representation** of the generalized Laguerre polynomials for
`-1 < β`, `m : ℕ`, and `0 < t`:
`t ^ (β / 2) * exp (-t) * L_m^{(β)}(t) = (m!)⁻¹ ∫₀^∞ u ^ (m + β / 2) * exp (-u) * J_β(2√(tu)) du`.
-/
theorem rpow_mul_exp_neg_mul_eval_genLaguerre_eq_integral {β : ℝ} (hβ : -1 < β) (m : ℕ)
    {t : ℝ} (ht : 0 < t) :
    t ^ (β / 2) * exp (-t) * (Polynomial.genLaguerre ℝ β m).eval t =
      (m ! : ℝ)⁻¹ *
        ∫ u in Ioi (0 : ℝ),
          u ^ ((m : ℝ) + β / 2) * exp (-u) * besselJ β (2 * sqrt (t * u)) := by
  let F : ℕ → ℝ → ℝ := fun j u ↦
    (-1 : ℝ) ^ j * t ^ (β / 2) * t ^ j / ((j ! : ℝ) * Gamma ((j : ℝ) + β + 1)) *
      (u ^ ((m : ℝ) + j + β) * exp (-u))
  let bound : ℕ → ℝ → ℝ := fun j u ↦
    t ^ (β / 2) * t ^ j / ((j ! : ℝ) * Gamma ((j : ℝ) + β + 1)) *
      (u ^ ((m : ℝ) + j + β) * exp (-u))
  have hF_meas (j : ℕ) : AEStronglyMeasurable (F j) (volume.restrict (Ioi 0)) :=
    (by dsimp [F]; fun_prop : Measurable (F j)).aestronglyMeasurable
  have hF_le (j : ℕ) : ∀ᵐ u ∂volume.restrict (Ioi 0), ‖F j u‖ ≤ bound j u := by
    filter_upwards [ae_restrict_mem measurableSet_Ioi] with u hu
    have hu0 : 0 < u := mem_Ioi.mp hu
    have hΓ : 0 < Gamma ((j : ℝ) + β + 1) :=
      Gamma_pos_of_pos (by linarith [Nat.cast_nonneg (α := ℝ) j])
    dsimp [F, bound]
    rw [abs_mul, abs_div, abs_mul, abs_mul, abs_pow, abs_neg, abs_one, one_pow,
      one_mul, abs_of_nonneg (rpow_nonneg ht.le _), abs_of_nonneg (pow_nonneg ht.le _),
      abs_of_pos (mul_pos (by positivity) hΓ), abs_of_nonneg (mul_nonneg (rpow_nonneg hu0.le _)
        (exp_pos _).le)]
  have hterm_eq : ∀ (j : ℕ) {u : ℝ} (hu : 0 < u),
      u ^ ((m : ℝ) + β / 2) * exp (-u) *
        ((2 * sqrt (t * u) / 2) ^ (2 * (j : ℝ) + β) / (j ! * Gamma (j + β + 1))) =
      bound j u := by
    intro j u hu
    have htu : 0 < t * u := mul_pos ht hu
    have hpow : (2 * sqrt (t * u) / 2) ^ (2 * (j : ℝ) + β) =
        t ^ (β / 2) * t ^ j * u ^ ((j : ℝ) + β / 2) := by
      rw [mul_div_cancel_left₀ _ two_ne_zero, sqrt_eq_rpow, ← rpow_mul htu.le,
        show (1 / 2 : ℝ) * (2 * (j : ℝ) + β) = (j : ℝ) + β / 2 by ring,
        mul_rpow ht.le hu.le, rpow_add ht, rpow_add hu, rpow_natCast]
      ring
    have hup : u ^ ((m : ℝ) + β / 2) * u ^ ((j : ℝ) + β / 2) = u ^ ((m : ℝ) + j + β) := by
      rw [← rpow_add hu]
      congr 1
      ring
    dsimp [bound]
    rw [hpow]
    linear_combination (t ^ (β / 2) * t ^ j * exp (-u) / ((j ! : ℝ) * Gamma ((j : ℝ) + β + 1))) *
      hup
  have hbound_sum_eq : ∀ {u : ℝ}, 0 < u →
      HasSum (fun j ↦ bound j u)
        (u ^ ((m : ℝ) + β / 2) * exp (-u) * besselI β (2 * sqrt (t * u))) := by
    intro u hu
    have hs := (hasSum_besselI β (2 * sqrt (t * u))).mul_left (u ^ ((m : ℝ) + β / 2) * exp (-u))
    exact hs.congr_fun fun j ↦ (hterm_eq j hu).symm
  have hbound_summable : ∀ᵐ u ∂volume.restrict (Ioi 0), Summable fun j ↦ bound j u := by
    filter_upwards [ae_restrict_mem measurableSet_Ioi] with u hu
    exact (hbound_sum_eq (mem_Ioi.mp hu)).summable
  have hbound_int : Integrable (fun u ↦ ∑' j, bound j u) (volume.restrict (Ioi 0)) := by
    refine (integrableOn_sonine_bound hβ m ht).congr_fun (fun u hu ↦ ?_) measurableSet_Ioi
    exact (hbound_sum_eq hu).tsum_eq.symm
  have hlim : ∀ᵐ u ∂volume.restrict (Ioi 0),
      HasSum (fun j ↦ F j u) (u ^ ((m : ℝ) + β / 2) * exp (-u) * besselJ β (2 * sqrt (t * u))) := by
    filter_upwards [ae_restrict_mem measurableSet_Ioi] with u hu
    have hu0 : 0 < u := mem_Ioi.mp hu
    have hs := (hasSum_besselJ β (2 * sqrt (t * u))).mul_left (u ^ ((m : ℝ) + β / 2) * exp (-u))
    refine hs.congr_fun fun j ↦ ?_
    dsimp [F]
    have hte := hterm_eq j hu0
    dsimp [bound] at hte
    calc (-1 : ℝ) ^ j * t ^ (β / 2) * t ^ j / ((j ! : ℝ) * Gamma ((j : ℝ) + β + 1)) *
          (u ^ ((m : ℝ) + j + β) * exp (-u))
        = (-1 : ℝ) ^ j * (t ^ (β / 2) * t ^ j / ((j ! : ℝ) * Gamma ((j : ℝ) + β + 1)) *
            (u ^ ((m : ℝ) + j + β) * exp (-u))) := by ring
      _ = (-1 : ℝ) ^ j * (u ^ ((m : ℝ) + β / 2) * exp (-u) *
            ((2 * sqrt (t * u) / 2) ^ (2 * (j : ℝ) + β) / (j ! * Gamma (j + β + 1)))) := by
          rw [← hte]
      _ = _ := by ring
  have hdom := hasSum_integral_of_dominated_convergence bound hF_meas hF_le hbound_summable
    hbound_int hlim
  have hint_F : ∀ j : ℕ, ∫ u in Ioi (0 : ℝ), F j u =
      t ^ (β / 2) * (m ! : ℝ) *
        ∑ k ∈ range (m + 1), Ring.choose ((m : ℝ) + β) (m - k) *
          ((j.choose k : ℝ) * ((-t) ^ j / (j ! : ℝ))) := by
    intro j
    have ha : 0 < (m : ℝ) + j + β + 1 := by
      linarith [Nat.cast_nonneg (α := ℝ) m, Nat.cast_nonneg (α := ℝ) j]
    have hG := integral_rpow_mul_exp_neg_mul_Ioi ha one_pos
    simp only [one_div, inv_one, one_rpow, one_mul, add_sub_cancel_right] at hG
    dsimp [F]
    rw [integral_const_mul, hG]
    have hΓj : Gamma ((j : ℝ) + β + 1) ≠ 0 :=
      (Gamma_pos_of_pos (by linarith [Nat.cast_nonneg (α := ℝ) j])).ne'
    have hnorm := Polynomial.Gamma_add_nat_add_one_div_factorial
      (α := β + j) (by linarith [Nat.cast_nonneg (α := ℝ) j]) m
    have harg1 : β + (j : ℝ) + (m : ℝ) + 1 = (m : ℝ) + j + β + 1 := by ring
    have harg2 : β + (j : ℝ) + 1 = (j : ℝ) + β + 1 := by ring
    have harg3 : β + (j : ℝ) + (m : ℝ) = ((m : ℝ) + β) + (j : ℝ) := by ring
    rw [harg1, harg2, harg3] at hnorm
    have hcv : Ring.choose (((m : ℝ) + β) + (j : ℝ)) m =
        ∑ k ∈ range (m + 1), Ring.choose ((m : ℝ) + β) (m - k) * (j.choose k : ℝ) := by
      rw [Ring.add_choose_eq _ (Commute.all _ _), Nat.sum_antidiagonal_eq_sum_range_succ
        (fun a b ↦ Ring.choose ((m : ℝ) + β) a * Ring.choose (j : ℝ) b), ← sum_range_reflect]
      refine Finset.sum_congr rfl fun k hk ↦ ?_
      have hkm : k ≤ m := Nat.lt_succ_iff.mp (mem_range.mp hk)
      rw [show m + 1 - 1 - k = m - k by omega, show m - (m - k) = k by omega,
        Ring.choose_natCast]
    have hratio : Gamma ((m : ℝ) + j + β + 1) / Gamma ((j : ℝ) + β + 1) =
        (m ! : ℝ) * ∑ k ∈ range (m + 1), Ring.choose ((m : ℝ) + β) (m - k) * (j.choose k : ℝ) := by
      have hm0 : (m ! : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr m.factorial_ne_zero
      rw [← hcv, div_eq_iff hΓj]
      have h1 : Gamma ((m : ℝ) + j + β + 1) =
          Gamma ((j : ℝ) + β + 1) * Ring.choose ((m : ℝ) + β + (j : ℝ)) m * (m ! : ℝ) :=
        (div_eq_iff hm0).mp hnorm
      linarith [h1]
    have hj0 : (j ! : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr j.factorial_ne_zero
    calc (-1 : ℝ) ^ j * t ^ (β / 2) * t ^ j / ((j ! : ℝ) * Gamma ((j : ℝ) + β + 1)) *
          Gamma ((m : ℝ) + j + β + 1)
        = t ^ (β / 2) * ((-t) ^ j / (j ! : ℝ)) *
            (Gamma ((m : ℝ) + j + β + 1) / Gamma ((j : ℝ) + β + 1)) := by
          rw [neg_pow t j]
          field_simp [hj0, hΓj]
      _ = t ^ (β / 2) * (m ! : ℝ) *
            ∑ k ∈ range (m + 1), Ring.choose ((m : ℝ) + β) (m - k) *
              ((j.choose k : ℝ) * ((-t) ^ j / (j ! : ℝ))) := by
          rw [hratio]
          simp_rw [Finset.mul_sum]
          refine Finset.sum_congr rfl fun k _ ↦ by ring
  have hsum_eval : HasSum (fun j ↦ ∫ u in Ioi (0 : ℝ), F j u)
      (t ^ (β / 2) * (m ! : ℝ) * exp (-t) * (Polynomial.genLaguerre ℝ β m).eval t) := by
    have hfin : HasSum (fun j : ℕ ↦ ∑ k ∈ range (m + 1),
        Ring.choose ((m : ℝ) + β) (m - k) * ((j.choose k : ℝ) * ((-t) ^ j / (j ! : ℝ))))
        (∑ k ∈ range (m + 1),
          Ring.choose ((m : ℝ) + β) (m - k) * ((-t) ^ k / (k ! : ℝ) * exp (-t))) := by
      refine hasSum_sum fun k _ ↦ ?_
      exact (choose_mul_pow_div_factorial_hasSum k (-t)).mul_left _
    have hfin2 := hfin.mul_left (t ^ (β / 2) * (m ! : ℝ))
    have heval : t ^ (β / 2) * (m ! : ℝ) *
        ∑ k ∈ range (m + 1),
          Ring.choose ((m : ℝ) + β) (m - k) * ((-t) ^ k / (k ! : ℝ) * exp (-t)) =
        t ^ (β / 2) * (m ! : ℝ) * exp (-t) * (Polynomial.genLaguerre ℝ β m).eval t := by
      rw [Polynomial.genLaguerre_def, Polynomial.eval_finsetSum, Finset.mul_sum, Finset.mul_sum]
      refine Finset.sum_congr rfl fun k _ ↦ ?_
      simp only [Polynomial.eval_mul, Polynomial.eval_C, Polynomial.eval_pow, Polynomial.eval_X,
        neg_pow t k, add_comm β m]
      ring
    rw [heval] at hfin2
    exact hfin2.congr_fun fun j ↦ hint_F j
  have huniq := hdom.unique hsum_eval
  have hm0 : (m ! : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr m.factorial_ne_zero
  rw [huniq]
  field_simp [hm0]

/-! ### 3. Laguerre–Bessel Generating Function and Hille–Hardy Formula -/

private lemma hasSum_genLaguerre_and_abs_majorant {β y w : ℝ} (hβ : -1 < β)
    (hy : 0 < y) (hw : 0 < w) :
    HasSum (fun m : ℕ ↦ (Polynomial.genLaguerre ℝ β m).eval y * w ^ m / Gamma (m + β + 1))
      (exp w * (y * w) ^ (-β / 2) * besselJ β (2 * sqrt (y * w))) ∧
    HasSum (fun m : ℕ ↦ ∑ j ∈ range (m + 1),
        ((y * w) ^ j / ((j ! : ℝ) * Gamma ((j : ℝ) + β + 1))) *
          (w ^ (m - j) / ((m - j)! : ℝ)))
      (exp w * (y * w) ^ (-β / 2) * besselI β (2 * sqrt (y * w))) := by
  have hyw : 0 < y * w := mul_pos hy hw
  let a : ℕ → ℝ := fun j ↦ (-1 : ℝ) ^ j * (y * w) ^ j / ((j ! : ℝ) * Gamma ((j : ℝ) + β + 1))
  let aa : ℕ → ℝ := fun j ↦ (y * w) ^ j / ((j ! : ℝ) * Gamma ((j : ℝ) + β + 1))
  let b : ℕ → ℝ := fun k ↦ w ^ k / (k ! : ℝ)
  have hterm_J (j : ℕ) : (y * w) ^ (-β / 2) *
      ((-1 : ℝ) ^ j * (2 * sqrt (y * w) / 2) ^ (2 * (j : ℝ) + β) / (j ! * Gamma (j + β + 1))) =
      a j := by
    have hpow : (2 * sqrt (y * w) / 2) ^ (2 * (j : ℝ) + β) =
        (y * w) ^ (β / 2) * (y * w) ^ j := by
      rw [mul_div_cancel_left₀ _ two_ne_zero, sqrt_eq_rpow, ← rpow_mul hyw.le,
        show (1 / 2 : ℝ) * (2 * (j : ℝ) + β) = β / 2 + j by ring,
        rpow_add hyw, rpow_natCast]
    have hcan : (y * w) ^ (-β / 2) * (y * w) ^ (β / 2) = 1 := by
      rw [← rpow_add hyw, show -β / 2 + β / 2 = 0 by ring, rpow_zero]
    dsimp [a]
    rw [hpow]
    linear_combination (-1 : ℝ) ^ j * (y * w) ^ j / ((j ! : ℝ) * Gamma ((j : ℝ) + β + 1)) * hcan
  have hterm_I (j : ℕ) : (y * w) ^ (-β / 2) *
      ((2 * sqrt (y * w) / 2) ^ (2 * (j : ℝ) + β) / (j ! * Gamma (j + β + 1))) = aa j := by
    have hpow : (2 * sqrt (y * w) / 2) ^ (2 * (j : ℝ) + β) =
        (y * w) ^ (β / 2) * (y * w) ^ j := by
      rw [mul_div_cancel_left₀ _ two_ne_zero, sqrt_eq_rpow, ← rpow_mul hyw.le,
        show (1 / 2 : ℝ) * (2 * (j : ℝ) + β) = β / 2 + j by ring,
        rpow_add hyw, rpow_natCast]
    have hcan : (y * w) ^ (-β / 2) * (y * w) ^ (β / 2) = 1 := by
      rw [← rpow_add hyw, show -β / 2 + β / 2 = 0 by ring, rpow_zero]
    dsimp [aa]
    rw [hpow]
    linear_combination (y * w) ^ j / ((j ! : ℝ) * Gamma ((j : ℝ) + β + 1)) * hcan
  have ha : HasSum a ((y * w) ^ (-β / 2) * besselJ β (2 * sqrt (y * w))) :=
    ((hasSum_besselJ β (2 * sqrt (y * w))).mul_left _).congr_fun fun j ↦ (hterm_J j).symm
  have haa : HasSum aa ((y * w) ^ (-β / 2) * besselI β (2 * sqrt (y * w))) :=
    ((hasSum_besselI β (2 * sqrt (y * w))).mul_left _).congr_fun fun j ↦ (hterm_I j).symm
  have hb : HasSum b (exp w) := by
    rw [exp_eq_exp_ℝ]
    exact NormedSpace.expSeries_div_hasSum_exp w
  have ha_norm : Summable fun j ↦ ‖a j‖ := by
    refine haa.summable.congr fun j ↦ ?_
    have hΓ : 0 < Gamma ((j : ℝ) + β + 1) :=
      Gamma_pos_of_pos (by linarith [Nat.cast_nonneg (α := ℝ) j])
    dsimp [a, aa]
    rw [abs_div, abs_mul, abs_pow, abs_neg, abs_one, one_pow, one_mul,
      abs_of_nonneg (by positivity), abs_of_pos (mul_pos (by positivity) hΓ)]
  have haa_norm : Summable fun j ↦ ‖aa j‖ := by
    refine haa.summable.congr fun j ↦ ?_
    have hΓ : 0 < Gamma ((j : ℝ) + β + 1) :=
      Gamma_pos_of_pos (by linarith [Nat.cast_nonneg (α := ℝ) j])
    dsimp [aa]
    exact (abs_of_pos (by positivity)).symm
  have hb_norm : Summable fun k ↦ ‖b k‖ :=
    hb.summable.congr fun k ↦ (norm_of_nonneg (by dsimp [b]; positivity)).symm
  have h1 := hasSum_sum_range_mul_of_norm ha hb ha_norm hb_norm
  have h2 := hasSum_sum_range_mul_of_norm haa hb haa_norm hb_norm
  rw [mul_comm _ (exp w), ← mul_assoc] at h1 h2
  refine ⟨h1.congr_fun fun m ↦ ?_, h2⟩
  rw [Polynomial.genLaguerre_eval_eq_sum_gamma hβ m y, Finset.sum_mul, Finset.sum_div]
  refine Finset.sum_congr rfl fun j hm ↦ ?_
  have hjm : j ≤ m := Nat.lt_succ_iff.mp (mem_range.mp hm)
  have hΓm : Gamma ((m : ℝ) + β + 1) ≠ 0 :=
    (Gamma_pos_of_pos (by linarith [Nat.cast_nonneg (α := ℝ) m])).ne'
  have hΓj : Gamma ((j : ℝ) + β + 1) ≠ 0 :=
    (Gamma_pos_of_pos (by linarith [Nat.cast_nonneg (α := ℝ) j])).ne'
  have hj0 : (j ! : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr j.factorial_ne_zero
  have hmj0 : ((m - j)! : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (m - j).factorial_ne_zero
  have hwm : w ^ m = w ^ j * w ^ (m - j) := by rw [← pow_add, Nat.add_sub_of_le hjm]
  dsimp [a, b]
  rw [hwm, neg_pow y j, mul_pow]
  field_simp [hΓm, hΓj, hj0, hmj0]

/-- **Laguerre–Bessel generating series** (`-1 < β`, `0 < y`, `0 < w`):
`∑' m, L_m^{(β)}(y) * w ^ m / Γ(m + β + 1) = exp w * (y * w) ^ (-β / 2) * J_β(2√(y w))`. -/
theorem hasSum_eval_genLaguerre_mul_div_Gamma {β y w : ℝ} (hβ : -1 < β)
    (hy : 0 < y) (hw : 0 < w) :
    HasSum (fun m : ℕ ↦ (Polynomial.genLaguerre ℝ β m).eval y * w ^ m / Gamma (m + β + 1))
      (exp w * (y * w) ^ (-β / 2) * besselJ β (2 * sqrt (y * w))) :=
  (hasSum_genLaguerre_and_abs_majorant hβ hy hw).1

private lemma hilleHardy_integral_eq {β t y z : ℝ} (hβ : -1 < β) (ht : 0 < t)
    (hy : 0 < y) (hz0 : 0 < z) (hz1 : z < 1) :
    ∫ u in Ioi (0 : ℝ),
      u ^ (β / 2) * exp (-u) * besselJ β (2 * sqrt (t * u)) *
        (exp (u * z) * (y * (u * z)) ^ (-β / 2) * besselJ β (2 * sqrt (y * (u * z)))) =
      (y * z) ^ (-β / 2) * (1 - z)⁻¹ * exp (-(t + y * z) / (1 - z)) *
        besselI β (2 * sqrt (t * y * z) / (1 - z)) := by
  let xK : ℝ := 2 * sqrt t
  let yK : ℝ := 2 * sqrt (y * z)
  let aK : ℝ := 1 - z
  let αK : ℝ := 2 * β + 1
  have hxK : 0 < xK := by positivity
  have hyK : 0 < yK := by positivity
  have haK : 0 < aK := sub_pos.mpr hz1
  have hαK : -1 < αK := by dsimp [αK]; linarith
  have hweber := MeasureTheory.integral_exp_neg_mul_sq_mul_hankelKernel1D_mul hαK haK hxK hyK
  have hsubst := integral_comp_rpow_Ioi_of_pos
    (g := fun u : ℝ ↦
      exp (-aK * u) * besselJ β (2 * sqrt (t * u)) * besselJ β (2 * sqrt (y * z * u)))
    zero_lt_two
  have hlhs :
      ∫ u in Ioi (0 : ℝ),
        u ^ (β / 2) * exp (-u) * besselJ β (2 * sqrt (t * u)) *
          (exp (u * z) * (y * (u * z)) ^ (-β / 2) * besselJ β (2 * sqrt (y * (u * z)))) =
      (y * z) ^ (-β / 2) *
        ∫ u in Ioi (0 : ℝ),
          exp (-aK * u) * besselJ β (2 * sqrt (t * u)) * besselJ β (2 * sqrt (y * z * u)) := by
    rw [← integral_const_mul]
    refine setIntegral_congr_fun measurableSet_Ioi fun u hu ↦ ?_
    have hu0 : 0 < u := mem_Ioi.mp hu
    have hyz : 0 < y * z := mul_pos hy hz0
    have hyzu : (y * (u * z)) ^ (-β / 2) = (y * z) ^ (-β / 2) * u ^ (-β / 2) := by
      rw [show y * (u * z) = (y * z) * u by ring, mul_rpow hyz.le hu0.le]
    have hucan : u ^ (β / 2) * u ^ (-β / 2) = 1 := by
      rw [← rpow_add hu0, show β / 2 + -β / 2 = 0 by ring, rpow_zero]
    have hexp : exp (-u) * exp (u * z) = exp (-aK * u) := by
      rw [← exp_add]
      congr 1
      dsimp [aK]
      ring
    rw [hyzu, show y * (u * z) = y * z * u by ring]
    calc u ^ (β / 2) * exp (-u) * besselJ β (2 * sqrt (t * u)) *
          (exp (u * z) * ((y * z) ^ (-β / 2) * u ^ (-β / 2)) * besselJ β (2 * sqrt (y * z * u)))
        = (y * z) ^ (-β / 2) * (u ^ (β / 2) * u ^ (-β / 2)) * (exp (-u) * exp (u * z)) *
            besselJ β (2 * sqrt (t * u)) * besselJ β (2 * sqrt (y * z * u)) := by ring
      _ = (y * z) ^ (-β / 2) * (exp (-aK * u) * besselJ β (2 * sqrt (t * u)) *
            besselJ β (2 * sqrt (y * z * u))) := by rw [hucan, hexp]; ring
  have hcomp_eq :
      ∫ ξ in Ioi (0 : ℝ),
        ((2 : ℝ) * ξ ^ ((2 : ℝ) - 1)) •
          (exp (-aK * ξ ^ (2 : ℝ)) * besselJ β (2 * sqrt (t * ξ ^ (2 : ℝ))) *
            besselJ β (2 * sqrt (y * z * ξ ^ (2 : ℝ)))) =
      (2 * (xK * yK) ^ β) *
        ∫ ξ in Ioi (0 : ℝ),
          exp (-aK * ξ ^ 2) * MeasureTheory.hankelKernel1D αK (xK * ξ) *
            MeasureTheory.hankelKernel1D αK (yK * ξ) * ξ ^ αK := by
    rw [← integral_const_mul]
    refine setIntegral_congr_fun measurableSet_Ioi fun ξ hξ ↦ ?_
    have hξ0 : 0 < ξ := mem_Ioi.mp hξ
    have hxξ : xK * ξ ≠ 0 := (mul_pos hxK hξ0).ne'
    have hyξ : yK * ξ ≠ 0 := (mul_pos hyK hξ0).ne'
    have hJ1 : besselJ β (2 * sqrt (t * ξ ^ (2 : ℝ))) =
        (xK * ξ) ^ β * MeasureTheory.hankelKernel1D αK (xK * ξ) := by
      have harg : 2 * sqrt (t * ξ ^ (2 : ℝ)) = xK * ξ := by
        rw [rpow_two, sqrt_mul ht.le, sqrt_sq hξ0.le]
        dsimp [xK]
        ring
      rw [harg, MeasureTheory.hankelKernel1D_of_ne_zero αK hxξ,
        show (αK - 1) / 2 = β by dsimp [αK]; ring,
        show -(αK - 1) / 2 = -β by dsimp [αK]; ring,
        ← mul_assoc, ← rpow_add (mul_pos hxK hξ0), show β + -β = 0 by ring, rpow_zero, one_mul]
    have hJ2 : besselJ β (2 * sqrt (y * z * ξ ^ (2 : ℝ))) =
        (yK * ξ) ^ β * MeasureTheory.hankelKernel1D αK (yK * ξ) := by
      have harg : 2 * sqrt (y * z * ξ ^ (2 : ℝ)) = yK * ξ := by
        rw [rpow_two, sqrt_mul (mul_pos hy hz0).le, sqrt_sq hξ0.le]
        dsimp [yK]
        ring
      rw [harg, MeasureTheory.hankelKernel1D_of_ne_zero αK hyξ,
        show (αK - 1) / 2 = β by dsimp [αK]; ring,
        show -(αK - 1) / 2 = -β by dsimp [αK]; ring,
        ← mul_assoc, ← rpow_add (mul_pos hyK hξ0), show β + -β = 0 by ring, rpow_zero, one_mul]
    have hpow_x : (xK * ξ) ^ β = xK ^ β * ξ ^ β := mul_rpow hxK.le hξ0.le
    have hpow_y : (yK * ξ) ^ β = yK ^ β * ξ ^ β := mul_rpow hyK.le hξ0.le
    have hpow_xy : (xK * yK) ^ β = xK ^ β * yK ^ β := mul_rpow hxK.le hyK.le
    have hξα : ξ * ξ ^ β * ξ ^ β = ξ ^ αK := by
      nth_rw 1 [← rpow_one ξ]
      rw [← rpow_add hξ0, ← rpow_add hξ0]
      congr 1
      dsimp [αK]
      ring
    rw [hJ1, hJ2, hpow_x, hpow_y, hpow_xy]
    simp only [smul_eq_mul, show (2 : ℝ) - 1 = 1 by norm_num, rpow_one, rpow_two]
    calc 2 * ξ * (exp (-aK * ξ ^ 2) * (xK ^ β * ξ ^ β * MeasureTheory.hankelKernel1D αK (xK * ξ)) *
          (yK ^ β * ξ ^ β * MeasureTheory.hankelKernel1D αK (yK * ξ)))
        = 2 * (xK ^ β * yK ^ β) * (exp (-aK * ξ ^ 2) *
            MeasureTheory.hankelKernel1D αK (xK * ξ) *
            MeasureTheory.hankelKernel1D αK (yK * ξ) * (ξ * ξ ^ β * ξ ^ β)) := by ring
      _ = _ := by rw [hξα]
  rw [hlhs, ← hsubst, hcomp_eq, hweber, MeasureTheory.besselHeatKernel1D_def]
  have hcan : (xK * yK) ^ β * (xK * yK) ^ (-(αK - 1) / 2) = 1 := by
    rw [show -(αK - 1) / 2 = -β by dsimp [αK]; ring, ← rpow_add (mul_pos hxK hyK),
      show β + -β = 0 by ring, rpow_zero]
  have harg_b : xK * yK / (2 * aK) = 2 * sqrt (t * y * z) / (1 - z) := by
    dsimp [xK, yK, aK]
    rw [show t * y * z = t * (y * z) by ring, sqrt_mul ht.le]
    field_simp [(sub_pos.mpr hz1).ne']
  have hexp_b : -(xK ^ 2 + yK ^ 2) / (4 * aK) = -(t + y * z) / (1 - z) := by
    dsimp [xK, yK, aK]
    rw [mul_pow, mul_pow, sq_sqrt ht.le, sq_sqrt (mul_pos hy hz0).le]
    field_simp [(sub_pos.mpr hz1).ne']
    ring
  rw [show (αK - 1) / 2 = β by dsimp [αK]; ring, harg_b, hexp_b]
  calc (y * z) ^ (-β / 2) * (2 * (xK * yK) ^ β *
        ((2 * aK)⁻¹ * (xK * yK) ^ (-(αK - 1) / 2) * besselI β (2 * sqrt (t * y * z) / (1 - z)) *
          exp (-(t + y * z) / (1 - z))))
      = (y * z) ^ (-β / 2) * (2 * (2 * aK)⁻¹) * ((xK * yK) ^ β * (xK * yK) ^ (-(αK - 1) / 2)) *
          exp (-(t + y * z) / (1 - z)) * besselI β (2 * sqrt (t * y * z) / (1 - z)) := by ring
    _ = _ := by rw [hcan, mul_one, mul_inv, mul_inv_cancel_left₀ two_ne_zero]

private lemma hilleHardy_bound_sum {β t y z u : ℝ} (hβ : -1 < β) (hy : 0 < y) (hz0 : 0 < z)
    (hu : 0 < u) :
    HasSum (fun m : ℕ ↦
        u ^ (β / 2) * exp (-u) * |besselJ β (2 * sqrt (t * u))| *
          ∑ j ∈ range (m + 1),
            ((y * (u * z)) ^ j / ((j ! : ℝ) * Gamma ((j : ℝ) + β + 1))) *
              ((u * z) ^ (m - j) / ((m - j)! : ℝ)))
      ((y * z) ^ (-β / 2) * exp (-(1 - z) * u) *
        |besselJ β (2 * sqrt (t * u))| * besselI β (2 * sqrt (y * (u * z)))) := by
  have hmaj := (hasSum_genLaguerre_and_abs_majorant hβ hy (mul_pos hu hz0)).2
  have hmul := hmaj.mul_left (u ^ (β / 2) * exp (-u) * |besselJ β (2 * sqrt (t * u))|)
  have hyz : 0 < y * z := mul_pos hy hz0
  have hyuz : (y * (u * z)) ^ (-β / 2) = (y * z) ^ (-β / 2) * u ^ (-β / 2) := by
    rw [show y * (u * z) = (y * z) * u by ring, mul_rpow hyz.le hu.le]
  have hucan : u ^ (β / 2) * u ^ (-β / 2) = 1 := by
    rw [← rpow_add hu, show β / 2 + -β / 2 = 0 by ring, rpow_zero]
  have hexp : exp (-u) * exp (u * z) = exp (-(1 - z) * u) := by
    rw [← exp_add]
    congr 1
    ring
  have hrhs :
      u ^ (β / 2) * exp (-u) * |besselJ β (2 * sqrt (t * u))| *
          (exp (u * z) * (y * (u * z)) ^ (-β / 2) * besselI β (2 * sqrt (y * (u * z)))) =
        (y * z) ^ (-β / 2) * exp (-(1 - z) * u) *
          |besselJ β (2 * sqrt (t * u))| * besselI β (2 * sqrt (y * (u * z))) := by
    rw [hyuz]
    calc u ^ (β / 2) * exp (-u) * |besselJ β (2 * sqrt (t * u))| *
          (exp (u * z) * ((y * z) ^ (-β / 2) * u ^ (-β / 2)) * besselI β (2 * sqrt (y * (u * z))))
        = (y * z) ^ (-β / 2) * (u ^ (β / 2) * u ^ (-β / 2)) * (exp (-u) * exp (u * z)) *
            |besselJ β (2 * sqrt (t * u))| * besselI β (2 * sqrt (y * (u * z))) := by ring
      _ = _ := by rw [hucan, hexp]; ring
  rwa [hrhs] at hmul

private lemma hilleHardy_bound_integrable {β t y z : ℝ} (hβ : -1 < β) (ht : 0 < t)
    (hy : 0 < y) (hz0 : 0 < z) (hz1 : z < 1) :
    Integrable
      (fun u : ℝ ↦ ∑' m : ℕ,
        u ^ (β / 2) * exp (-u) * |besselJ β (2 * sqrt (t * u))| *
          ∑ j ∈ range (m + 1),
            ((y * (u * z)) ^ j / ((j ! : ℝ) * Gamma ((j : ℝ) + β + 1))) *
              ((u * z) ^ (m - j) / ((m - j)! : ℝ)))
      (volume.restrict (Ioi 0)) := by
  obtain ⟨C_I, _, hbd_I⟩ := besselI_le_mul_rpow_exp hβ
  let αK : ℝ := 2 * β + 1
  have hαK : -1 < αK := by dsimp [αK]; linarith
  let δ : ℝ := min ((αK + 1) / 2) 1
  let C_J : ℝ := (2 : ℝ) ^ (-((αK - 1) / 2)) / Gamma ((αK + 1) / 2)
  let K_J : ℝ := 2 * sqrt t / sqrt δ
  let K_I : ℝ := 4 * sqrt (y * z)
  let A : ℝ := K_J + K_I
  let a : ℝ := (1 - z) / 2
  have ha : 0 < a := half_pos (sub_pos.mpr hz1)
  have hδ : 0 < δ := lt_min (by dsimp [αK]; linarith) one_pos
  have hC_J : 0 ≤ C_J := by
    have := Gamma_pos_of_pos (by dsimp [αK]; linarith : 0 < (αK + 1) / 2)
    dsimp [C_J]
    positivity
  have hdom_int : IntegrableOn
      (fun u : ℝ ↦ ((y * z) ^ (-β / 2) * (C_J * (2 * sqrt t) ^ β) *
          (C_I * (2 * sqrt (y * z)) ^ β) * exp (A ^ 2 / (4 * a))) *
        (u ^ β * exp (-a * u)))
      (Ioi 0) := by
    have h := TauCeti.integrableOn_rpow_mul_exp_neg_mul_Ioi
      (a := β + 1) (r := a) (by linarith) ha
    refine IntegrableOn.congr_fun
      (h.const_mul ((y * z) ^ (-β / 2) * (C_J * (2 * sqrt t) ^ β) *
        (C_I * (2 * sqrt (y * z)) ^ β) * exp (A ^ 2 / (4 * a))))
      (fun u _ ↦ ?_) measurableSet_Ioi
    simp only [add_sub_cancel_right, neg_mul]
  have hmeas_sum : AEStronglyMeasurable
      (fun u : ℝ ↦ ∑' m : ℕ,
        u ^ (β / 2) * exp (-u) * |besselJ β (2 * sqrt (t * u))| *
          ∑ j ∈ range (m + 1),
            ((y * (u * z)) ^ j / ((j ! : ℝ) * Gamma ((j : ℝ) + β + 1))) *
              ((u * z) ^ (m - j) / ((m - j)! : ℝ)))
      (volume.restrict (Ioi 0)) := by
    refine Measurable.aestronglyMeasurable (Measurable.tsum fun m ↦ ?_)
    have hmeas_b : Measurable fun u : ℝ ↦ |besselJ β (2 * sqrt (t * u))| :=
      continuous_abs.measurable.comp ((measurable_besselJ β).comp
        (measurable_const.mul (measurable_const.mul measurable_id').sqrt))
    exact (((measurable_id'.pow_const _).mul (continuous_exp.comp continuous_neg).measurable).mul
      hmeas_b).mul (Finset.measurable_sum _ fun j _ ↦
        ((measurable_const.mul (measurable_id'.mul measurable_const)).pow_const j).div_const _
          |>.mul (((measurable_id'.mul measurable_const).pow_const (m - j)).div_const _))
  refine hdom_int.mono' hmeas_sum ?_
  filter_upwards [ae_restrict_mem measurableSet_Ioi] with u hu
  have hu0 : 0 < u := mem_Ioi.mp hu
  rw [(hilleHardy_bound_sum hβ hy hz0 hu0).tsum_eq]
  have h2tu : 0 < 2 * sqrt (t * u) := by positivity
  have hJ_hk : |besselJ β (2 * sqrt (t * u))| =
      (2 * sqrt (t * u)) ^ β * |MeasureTheory.hankelKernel1D αK (2 * sqrt (t * u))| := by
    rw [MeasureTheory.hankelKernel1D_of_ne_zero αK h2tu.ne', abs_mul,
      abs_of_nonneg (rpow_nonneg h2tu.le _), show (αK - 1) / 2 = β by dsimp [αK]; ring,
      ← mul_assoc, ← rpow_add h2tu, show β + -(αK - 1) / 2 = 0 by dsimp [αK]; ring,
      rpow_zero, one_mul]
  have hhk := MeasureTheory.abs_hankelKernel1D_le_exp hαK h2tu.le
  have hJ_bd : |besselJ β (2 * sqrt (t * u))| ≤
      C_J * (2 * sqrt t) ^ β * u ^ (β / 2) * exp (K_J * sqrt u) := by
    rw [hJ_hk]
    have hpow1 : (2 * sqrt (t * u)) ^ β = (2 * sqrt t) ^ β * u ^ (β / 2) := by
      rw [sqrt_mul ht.le, ← mul_assoc, mul_rpow (by positivity) (sqrt_nonneg u), sqrt_eq_rpow u,
        ← rpow_mul hu0.le]
      ring_nf
    have harg_hk : 2 * sqrt (t * u) / sqrt δ = K_J * sqrt u := by
      rw [sqrt_mul ht.le]
      dsimp [K_J]
      ring
    calc (2 * sqrt (t * u)) ^ β * |MeasureTheory.hankelKernel1D αK (2 * sqrt (t * u))|
        ≤ (2 * sqrt (t * u)) ^ β * (C_J * exp (2 * sqrt (t * u) / sqrt δ)) :=
          mul_le_mul_of_nonneg_left hhk (rpow_nonneg h2tu.le _)
      _ = C_J * (2 * sqrt t) ^ β * u ^ (β / 2) * exp (K_J * sqrt u) := by
          rw [hpow1, harg_hk]
          ring
  have hI_bd : besselI β (2 * sqrt (y * (u * z))) ≤
      C_I * (2 * sqrt (y * z)) ^ β * u ^ (β / 2) * exp (K_I * sqrt u) := by
    have harg_pos : 0 < 2 * sqrt (y * (u * z)) := by positivity
    have h1 := hbd_I harg_pos
    have hpow2 : (2 * sqrt (y * (u * z))) ^ β = (2 * sqrt (y * z)) ^ β * u ^ (β / 2) := by
      rw [show y * (u * z) = (y * z) * u by ring, sqrt_mul (mul_pos hy hz0).le, ← mul_assoc,
        mul_rpow (by positivity) (sqrt_nonneg u), sqrt_eq_rpow u, ← rpow_mul hu0.le]
      ring_nf
    have harg_exp : 2 * (2 * sqrt (y * (u * z))) = K_I * sqrt u := by
      rw [show y * (u * z) = (y * z) * u by ring, sqrt_mul (mul_pos hy hz0).le]
      dsimp [K_I]
      ring
    rw [hpow2, harg_exp] at h1
    linarith [show C_I * ((2 * sqrt (y * z)) ^ β * u ^ (β / 2)) * exp (K_I * sqrt u) =
      C_I * (2 * sqrt (y * z)) ^ β * u ^ (β / 2) * exp (K_I * sqrt u) by ring]
  have hnn_sum : 0 ≤ (y * z) ^ (-β / 2) * exp (-(1 - z) * u) *
      |besselJ β (2 * sqrt (t * u))| * besselI β (2 * sqrt (y * (u * z))) := by
    have := (besselI_pos hβ (by positivity : 0 < 2 * sqrt (y * (u * z)))).le
    positivity
  rw [norm_eq_abs, abs_of_nonneg hnn_sum]
  have hexp_sq := exp_linear_sqrt_sub_le (A := A) (a := a) (u := u) ha hu0.le
  have hup : u ^ (β / 2) * u ^ (β / 2) = u ^ β := by
    rw [← rpow_add hu0]
    congr 1
    ring
  have hI_pos : 0 ≤ besselI β (2 * sqrt (y * (u * z))) :=
    (besselI_pos hβ (by positivity : 0 < 2 * sqrt (y * (u * z)))).le
  calc (y * z) ^ (-β / 2) * exp (-(1 - z) * u) * |besselJ β (2 * sqrt (t * u))| *
        besselI β (2 * sqrt (y * (u * z)))
      ≤ (y * z) ^ (-β / 2) * exp (-(1 - z) * u) *
          (C_J * (2 * sqrt t) ^ β * u ^ (β / 2) * exp (K_J * sqrt u)) *
          (C_I * (2 * sqrt (y * z)) ^ β * u ^ (β / 2) * exp (K_I * sqrt u)) := by
        gcongr
    _ = (y * z) ^ (-β / 2) * (C_J * (2 * sqrt t) ^ β) * (C_I * (2 * sqrt (y * z)) ^ β) *
          (u ^ (β / 2) * u ^ (β / 2)) *
          (exp (K_J * sqrt u) * exp (K_I * sqrt u) * exp (-(1 - z) * u)) := by ring
    _ = (y * z) ^ (-β / 2) * (C_J * (2 * sqrt t) ^ β) * (C_I * (2 * sqrt (y * z)) ^ β) *
          u ^ β * exp (A * sqrt u - 2 * a * u) := by
        rw [hup, ← exp_add, ← exp_add]
        congr 2
        dsimp [A, a]
        ring
    _ ≤ (y * z) ^ (-β / 2) * (C_J * (2 * sqrt t) ^ β) * (C_I * (2 * sqrt (y * z)) ^ β) *
          u ^ β * (exp (A ^ 2 / (4 * a)) * exp (-a * u)) := by gcongr
    _ = (y * z) ^ (-β / 2) * (C_J * (2 * sqrt t) ^ β) * (C_I * (2 * sqrt (y * z)) ^ β) *
          exp (A ^ 2 / (4 * a)) * (u ^ β * exp (-a * u)) := by ring

private lemma hilleHardy_term_le_bound {β t y z : ℝ} (hβ : -1 < β) (hy : 0 < y)
    (hz0 : 0 < z) (m : ℕ) :
    ∀ᵐ u ∂volume.restrict (Ioi 0),
      ‖u ^ (β / 2) * exp (-u) * besselJ β (2 * sqrt (t * u)) *
          ((Polynomial.genLaguerre ℝ β m).eval y * (u * z) ^ m / Gamma (m + β + 1))‖ ≤
        u ^ (β / 2) * exp (-u) * |besselJ β (2 * sqrt (t * u))| *
          ∑ j ∈ range (m + 1),
            ((y * (u * z)) ^ j / ((j ! : ℝ) * Gamma ((j : ℝ) + β + 1))) *
              ((u * z) ^ (m - j) / ((m - j)! : ℝ)) := by
  filter_upwards [ae_restrict_mem measurableSet_Ioi] with u hu
  have hu0 : 0 < u := mem_Ioi.mp hu
  have hΓm : 0 < Gamma ((m : ℝ) + β + 1) :=
    Gamma_pos_of_pos (by linarith [Nat.cast_nonneg (α := ℝ) m])
  have htri : |(Polynomial.genLaguerre ℝ β m).eval y * (u * z) ^ m / Gamma (m + β + 1)| ≤
      ∑ j ∈ range (m + 1),
        ((y * (u * z)) ^ j / ((j ! : ℝ) * Gamma ((j : ℝ) + β + 1))) *
          ((u * z) ^ (m - j) / ((m - j)! : ℝ)) := by
    rw [Polynomial.genLaguerre_eval_eq_sum_gamma hβ m y, Finset.sum_mul, Finset.sum_div]
    refine (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum fun j hj ↦ ?_)
    have hjm : j ≤ m := Nat.lt_succ_iff.mp (mem_range.mp hj)
    have hΓj : 0 < Gamma ((j : ℝ) + β + 1) :=
      Gamma_pos_of_pos (by linarith [Nat.cast_nonneg (α := ℝ) j])
    have hj0 : (j ! : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr j.factorial_ne_zero
    have hmj0 : ((m - j)! : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (m - j).factorial_ne_zero
    have hpow : (u * z) ^ m = (u * z) ^ j * (u * z) ^ (m - j) := by
      rw [← pow_add, Nat.add_sub_of_le hjm]
    have hfac_eq :
        (Gamma ((m : ℝ) + β + 1) / (Gamma ((j : ℝ) + β + 1) * ((m - j)! : ℝ)) *
            ((-y) ^ j / (j ! : ℝ)) * (u * z) ^ m) / Gamma ((m : ℝ) + β + 1) =
          (-1 : ℝ) ^ j * (((y * (u * z)) ^ j / ((j ! : ℝ) * Gamma ((j : ℝ) + β + 1))) *
            ((u * z) ^ (m - j) / ((m - j)! : ℝ))) := by
      rw [neg_pow y j, hpow]
      simp only [mul_pow]
      field_simp [hΓm.ne', hΓj.ne', hj0, hmj0]
    have hnn_term : 0 ≤ ((y * (u * z)) ^ j / ((j ! : ℝ) * Gamma ((j : ℝ) + β + 1))) *
        ((u * z) ^ (m - j) / ((m - j)! : ℝ)) := by
      positivity
    rw [hfac_eq, abs_mul, abs_pow, abs_neg, abs_one, one_pow, one_mul, abs_of_nonneg hnn_term]
  rw [norm_eq_abs, abs_mul, abs_mul, abs_mul,
    abs_of_nonneg (rpow_nonneg hu0.le _), abs_of_nonneg (exp_pos _).le]
  exact mul_le_mul_of_nonneg_left htri
    (mul_nonneg (mul_nonneg (rpow_nonneg hu0.le _) (exp_pos _).le) (abs_nonneg _))

/-- **Hille–Hardy bilinear generating formula** (`-1 < β`, `0 < t`, `0 < y`, `0 < z < 1`):
`∑' m, φ_m^{(β)}(t) * φ_m^{(β)}(y) * z ^ m =
z ^ (-β / 2) / (1 - z) * exp (-(t + y) / 2 * ((1 + z) / (1 - z))) * I_β(2√(t y z) / (1 - z))`. -/
theorem hasSum_laguerreFun_mul_pow {β t y z : ℝ} (hβ : -1 < β) (ht : 0 < t)
    (hy : 0 < y) (hz0 : 0 < z) (hz1 : z < 1) :
    HasSum (fun m : ℕ ↦ laguerreFun β m t * laguerreFun β m y * z ^ m)
      (z ^ (-β / 2) / (1 - z) * exp (-(t + y) / 2 * ((1 + z) / (1 - z))) *
        besselI β (2 * sqrt (t * y * z) / (1 - z))) := by
  let F : ℕ → ℝ → ℝ := fun m u ↦
    u ^ (β / 2) * exp (-u) * besselJ β (2 * sqrt (t * u)) *
      ((Polynomial.genLaguerre ℝ β m).eval y * (u * z) ^ m / Gamma (m + β + 1))
  let bound : ℕ → ℝ → ℝ := fun m u ↦
    u ^ (β / 2) * exp (-u) * |besselJ β (2 * sqrt (t * u))| *
      ∑ j ∈ range (m + 1),
        ((y * (u * z)) ^ j / ((j ! : ℝ) * Gamma ((j : ℝ) + β + 1))) *
          ((u * z) ^ (m - j) / ((m - j)! : ℝ))
  have hF_meas (m : ℕ) : AEStronglyMeasurable (F m) (volume.restrict (Ioi 0)) := by
    dsimp [F]
    have hmeas_b : Measurable fun u : ℝ ↦ besselJ β (2 * sqrt (t * u)) :=
      (measurable_besselJ β).comp (measurable_const.mul (measurable_const.mul measurable_id').sqrt)
    exact ((((measurable_id'.pow_const _).mul (continuous_exp.comp continuous_neg).measurable).mul
      hmeas_b).mul ((measurable_const.mul
        ((measurable_id'.mul measurable_const).pow_const m)).div_const _)).aestronglyMeasurable
  have hF_le (m : ℕ) : ∀ᵐ u ∂volume.restrict (Ioi 0), ‖F m u‖ ≤ bound m u :=
    hilleHardy_term_le_bound hβ hy hz0 m
  have hbound_summable : ∀ᵐ u ∂volume.restrict (Ioi 0), Summable fun m ↦ bound m u := by
    filter_upwards [ae_restrict_mem measurableSet_Ioi] with u hu
    exact (hilleHardy_bound_sum hβ hy hz0 (mem_Ioi.mp hu)).summable
  have hbound_int : Integrable (fun u ↦ ∑' m, bound m u) (volume.restrict (Ioi 0)) :=
    hilleHardy_bound_integrable hβ ht hy hz0 hz1
  have hlim : ∀ᵐ u ∂volume.restrict (Ioi 0),
      HasSum (fun m ↦ F m u)
        (u ^ (β / 2) * exp (-u) * besselJ β (2 * sqrt (t * u)) *
          (exp (u * z) * (y * (u * z)) ^ (-β / 2) * besselJ β (2 * sqrt (y * (u * z))))) := by
    filter_upwards [ae_restrict_mem measurableSet_Ioi] with u hu
    exact (hasSum_genLaguerre_and_abs_majorant hβ hy (mul_pos (mem_Ioi.mp hu) hz0)).1.mul_left _
  have hdom := (hasSum_integral_of_dominated_convergence bound hF_meas hF_le hbound_summable
    hbound_int hlim).mul_left (exp ((t - y) / 2) * y ^ (β / 2))
  rw [hilleHardy_integral_eq hβ ht hy hz0 hz1] at hdom
  have hpref_eq : exp ((t - y) / 2) * y ^ (β / 2) *
      ((y * z) ^ (-β / 2) * (1 - z)⁻¹ * exp (-(t + y * z) / (1 - z)) *
        besselI β (2 * sqrt (t * y * z) / (1 - z))) =
      z ^ (-β / 2) / (1 - z) * exp (-(t + y) / 2 * ((1 + z) / (1 - z))) *
        besselI β (2 * sqrt (t * y * z) / (1 - z)) := by
    have hyz : y ^ (β / 2) * (y * z) ^ (-β / 2) = z ^ (-β / 2) := by
      rw [mul_rpow hy.le hz0.le, ← mul_assoc, ← rpow_add hy,
        show β / 2 + -β / 2 = 0 by ring, rpow_zero, one_mul]
    have hexp : exp ((t - y) / 2) * exp (-(t + y * z) / (1 - z)) =
        exp (-(t + y) / 2 * ((1 + z) / (1 - z))) := by
      rw [← exp_add]
      congr 1
      have h1z : 1 - z ≠ 0 := (sub_pos.mpr hz1).ne'
      field_simp [h1z]
      ring
    calc exp ((t - y) / 2) * y ^ (β / 2) *
          ((y * z) ^ (-β / 2) * (1 - z)⁻¹ * exp (-(t + y * z) / (1 - z)) *
            besselI β (2 * sqrt (t * y * z) / (1 - z)))
        = (y ^ (β / 2) * (y * z) ^ (-β / 2)) / (1 - z) *
            (exp ((t - y) / 2) * exp (-(t + y * z) / (1 - z))) *
            besselI β (2 * sqrt (t * y * z) / (1 - z)) := by ring
      _ = _ := by rw [hyz, hexp]
  rw [hpref_eq] at hdom
  refine hdom.congr_fun fun m ↦ ?_
  have hson := rpow_mul_exp_neg_mul_eval_genLaguerre_eq_integral hβ m ht
  have hm0 : (m ! : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr m.factorial_ne_zero
  have hΓm : 0 < Gamma ((m : ℝ) + β + 1) :=
    Gamma_pos_of_pos (by linarith [Nat.cast_nonneg (α := ℝ) m])
  have hint_m : ∫ u in Ioi (0 : ℝ), F m u =
      ((Polynomial.genLaguerre ℝ β m).eval y * z ^ m / Gamma (m + β + 1)) *
        ∫ u in Ioi (0 : ℝ), u ^ ((m : ℝ) + β / 2) * exp (-u) * besselJ β (2 * sqrt (t * u)) := by
    rw [← integral_const_mul]
    refine setIntegral_congr_fun measurableSet_Ioi fun u hu ↦ ?_
    have hu0 : 0 < u := mem_Ioi.mp hu
    dsimp [F]
    rw [mul_pow, show (m : ℝ) + β / 2 = β / 2 + (m : ℝ) by ring, rpow_add hu0, rpow_natCast]
    ring
  rw [hint_m]
  have hson_int :
      ∫ u in Ioi (0 : ℝ), u ^ ((m : ℝ) + β / 2) * exp (-u) * besselJ β (2 * sqrt (t * u)) =
        (m ! : ℝ) * t ^ (β / 2) * exp (-t) * (Polynomial.genLaguerre ℝ β m).eval t := by
    rw [← mul_inv_cancel_left₀ hm0 (∫ u in Ioi (0 : ℝ),
      u ^ ((m : ℝ) + β / 2) * exp (-u) * besselJ β (2 * sqrt (t * u))), ← hson]
    ring
  rw [hson_int, laguerreFun_def, laguerreFun_def, Polynomial.unitLaguerrePoly_def,
    Polynomial.eval_mul, Polynomial.eval_C, Polynomial.eval_mul, Polynomial.eval_C]
  have hrt_sq :
      sqrt ((m ! : ℝ) / Gamma ((m : ℝ) + β + 1)) * sqrt ((m ! : ℝ) / Gamma ((m : ℝ) + β + 1)) =
        (m ! : ℝ) / Gamma ((m : ℝ) + β + 1) :=
    mul_self_sqrt (div_nonneg (Nat.cast_nonneg _) hΓm.le)
  have hexp_t : exp ((t - y) / 2) * exp (-t) = exp (-t / 2) * exp (-y / 2) := by
    rw [← exp_add, ← exp_add]
    congr 1
    ring
  calc sqrt ((m ! : ℝ) / Gamma ((m : ℝ) + β + 1)) * (Polynomial.genLaguerre ℝ β m).eval t *
          t ^ (β / 2) * exp (-t / 2) *
        (sqrt ((m ! : ℝ) / Gamma ((m : ℝ) + β + 1)) * (Polynomial.genLaguerre ℝ β m).eval y *
          y ^ (β / 2) * exp (-y / 2)) * z ^ m
      = (sqrt ((m ! : ℝ) / Gamma ((m : ℝ) + β + 1)) *
          sqrt ((m ! : ℝ) / Gamma ((m : ℝ) + β + 1))) *
          (Polynomial.genLaguerre ℝ β m).eval t * (Polynomial.genLaguerre ℝ β m).eval y *
          t ^ (β / 2) * y ^ (β / 2) * (exp (-t / 2) * exp (-y / 2)) * z ^ m := by ring
    _ = ((m ! : ℝ) / Gamma ((m : ℝ) + β + 1)) *
          (Polynomial.genLaguerre ℝ β m).eval t * (Polynomial.genLaguerre ℝ β m).eval y *
          t ^ (β / 2) * y ^ (β / 2) * (exp ((t - y) / 2) * exp (-t)) * z ^ m := by
        rw [hrt_sq, ← hexp_t]
    _ = _ := by ring

/-! ### 4. Diagonal Large-Argument Bound (`t ≥ 2m + β + 1`) -/

/-- **Diagonal large-argument bound** for Laguerre functions (`0 ≤ β`): there exists `C > 0`
depending only on `β` such that `|φ_m^{(β)}(t)| ≤ C` for all `m ≥ 1` and all
`t ≥ 2 * m + β + 1`. -/
theorem exists_abs_laguerreFun_le_of_large {β : ℝ} (hβ : 0 ≤ β) :
    ∃ C > 0, ∀ {m : ℕ} {t : ℝ}, 1 ≤ m → 2 * (m : ℝ) + β + 1 ≤ t →
      |laguerreFun β m t| ≤ C := by
  obtain ⟨_, c₂, _, hc₂, hbd⟩ := exists_besselI_bounds (by linarith : -1 < β)
  refine ⟨sqrt (exp 1 * c₂ * (2 : ℝ) ^ (β / 2)), by positivity, fun {m} {t} hm ht ↦ ?_⟩
  have hm0 : (0 : ℝ) < m := by exact_mod_cast hm
  have hm1 : (1 : ℝ) ≤ m := by exact_mod_cast hm
  have ht0 : 0 < t := by linarith
  have htm : (m : ℝ) + 1 ≤ t := by linarith
  let z : ℝ := (m : ℝ) / ((m : ℝ) + 1)
  have hz0 : 0 < z := by positivity
  have hz1 : z < 1 := by
    dsimp [z]
    rw [div_lt_one (by positivity)]
    linarith
  have hzm : 1 / 2 ≤ z := by
    dsimp [z]
    rw [div_le_div_iff₀ (by norm_num) (by positivity)]
    linarith
  have h1mz : 1 - z = ((m : ℝ) + 1)⁻¹ := by
    dsimp [z]
    field_simp [(by positivity : (m : ℝ) + 1 ≠ 0)]
    ring
  have hhh := hasSum_laguerreFun_mul_pow (by linarith : -1 < β) ht0 ht0 hz0 hz1
  let w : ℝ := 2 * sqrt (t * t * z) / (1 - z)
  have hm_le : (laguerreFun β m t) ^ 2 * z ^ m ≤
      z ^ (-β / 2) / (1 - z) * exp (-(t * ((1 + z) / (1 - z)))) * besselI β w := by
    have hle := hhh.summable.le_tsum m fun k _ ↦
      mul_nonneg (mul_self_nonneg _) (pow_nonneg hz0.le k)
    rw [hhh.tsum_eq] at hle
    simpa [sq, show -(t + t) / 2 = -t by ring] using hle
  have hw_eq : w = 2 * t * sqrt z / (1 - z) := by
    dsimp [w]
    rw [show t * t * z = t ^ 2 * z by ring, sqrt_mul (sq_nonneg t), sqrt_sq ht0.le]
    ring
  have hw0 : 0 < w := by positivity
  have hI_bd : besselI β w ≤ c₂ * w ^ (-(1 / 2 : ℝ)) * exp w := by
    have h1 := (hbd w hw0).2
    have hfrac : w ^ β * (1 + w) ^ (-β - 1 / 2) ≤ w ^ (-(1 / 2 : ℝ)) := by
      have h1w : (0 : ℝ) < 1 + w := by linarith
      have hratio : w ^ β * (1 + w) ^ (-β - 1 / 2) =
          (w / (1 + w)) ^ β * (1 + w) ^ (-(1 / 2 : ℝ)) := by
        rw [div_rpow hw0.le h1w.le, show -β - 1 / 2 = -β + (-(1 / 2 : ℝ)) by ring,
          rpow_add h1w, rpow_neg h1w.le]
        ring
      have hle1 : (w / (1 + w)) ^ β ≤ 1 :=
        rpow_le_one (by positivity) ((div_le_one h1w).mpr (by linarith)) hβ
      have hle2 : (1 + w) ^ (-(1 / 2 : ℝ)) ≤ w ^ (-(1 / 2 : ℝ)) := by
        rw [rpow_neg h1w.le, rpow_neg hw0.le]
        exact inv_anti₀ (rpow_pos_of_pos hw0 _) (rpow_le_rpow hw0.le (by linarith) (by norm_num))
      rw [hratio]
      exact (mul_le_mul hle1 hle2 (by positivity) (by positivity)).trans_eq (one_mul _)
    calc besselI β w
        ≤ c₂ * (w ^ β * (1 + w) ^ (-β - 1 / 2)) * exp w := by linarith [h1]
      _ ≤ c₂ * w ^ (-(1 / 2 : ℝ)) * exp w := by gcongr
  have hexp_le : exp (-(t * ((1 + z) / (1 - z)))) * exp w ≤ 1 := by
    rw [← exp_add, Real.exp_le_one_iff, hw_eq]
    have h1z : 0 < 1 - z := sub_pos.mpr hz1
    have hsq_z : 0 ≤ (1 - sqrt z) ^ 2 := sq_nonneg _
    have hrew : -(t * ((1 + z) / (1 - z))) + 2 * t * sqrt z / (1 - z) =
        -(t / (1 - z)) * (1 - sqrt z) ^ 2 := by
      field_simp [h1z.ne']
      rw [sub_sq, sq_sqrt hz0.le]
      ring
    rw [hrew]
    exact mul_nonpos_of_nonpos_of_nonneg (neg_nonpos.mpr (div_nonneg ht0.le h1z.le)) hsq_z
  have hsqrt_z : 1 ≤ 2 * sqrt z := by
    have h2 : (1 / 2 : ℝ) ≤ sqrt z ^ 2 := by rw [sq_sqrt hz0.le]; exact hzm
    by_contra! hlt
    nlinarith [sqrt_nonneg z]
  have hw_fac : (1 - z)⁻¹ * w ^ (-(1 / 2 : ℝ)) ≤ 1 := by
    have h1z : 0 < 1 - z := sub_pos.mpr hz1
    have hsq : ((1 - z)⁻¹ * w ^ (-(1 / 2 : ℝ))) ^ 2 ≤ 1 := by
      rw [mul_pow, ← rpow_natCast (w ^ (-(1 / 2 : ℝ))) 2, ← rpow_mul hw0.le,
        show (-(1 / 2 : ℝ)) * ((2 : ℕ) : ℝ) = -1 by norm_num, rpow_neg_one, inv_pow,
        hw_eq, h1mz]
      have hsimp : ((((m : ℝ) + 1)⁻¹) ^ 2)⁻¹ * (2 * t * sqrt z / ((m : ℝ) + 1)⁻¹)⁻¹ =
          ((m : ℝ) + 1) / (2 * t * sqrt z) := by
        field_simp [ht0.ne', (sqrt_pos.mpr hz0).ne', (by positivity : (m : ℝ) + 1 ≠ 0)]
      rw [hsimp, div_le_one (by positivity)]
      calc (m : ℝ) + 1 ≤ t * 1 := by linarith
        _ ≤ t * (2 * sqrt z) := mul_le_mul_of_nonneg_left hsqrt_z ht0.le
        _ = 2 * t * sqrt z := by ring
    nlinarith [sq_nonneg ((1 - z)⁻¹ * w ^ (-(1 / 2 : ℝ)) - 1)]
  have hz_pow : z ^ (-β / 2) ≤ (2 : ℝ) ^ (β / 2) := by
    have hpow : (2 : ℝ) ^ (β / 2) = (1 / 2 : ℝ) ^ (-(β / 2)) := by
      rw [one_div, inv_rpow two_pos.le, rpow_neg two_pos.le, inv_inv]
    rw [hpow, show -β / 2 = -(β / 2) by ring, rpow_neg hz0.le, rpow_neg (by norm_num)]
    exact inv_anti₀ (by positivity) (rpow_le_rpow (by norm_num) hzm (by positivity))
  have hzm_inv : (z ^ m)⁻¹ ≤ exp 1 := by
    rw [← inv_pow]
    have hbase : z⁻¹ = 1 + 1 / (m : ℝ) := by
      dsimp [z]
      field_simp [hm0.ne']
    have h1m : 1 + 1 / (m : ℝ) ≤ exp (1 / (m : ℝ)) := by
      linarith [add_one_le_exp (1 / (m : ℝ))]
    calc (z⁻¹) ^ m = (1 + 1 / (m : ℝ)) ^ m := by rw [hbase]
      _ ≤ (exp (1 / (m : ℝ))) ^ m := pow_le_pow_left₀ (by positivity) h1m m
      _ = exp ((m : ℝ) * (1 / (m : ℝ))) := by rw [← exp_natCast_mul]
      _ = exp 1 := by rw [mul_one_div_cancel hm0.ne']
  have hS_le : z ^ (-β / 2) / (1 - z) * exp (-(t * ((1 + z) / (1 - z)))) * besselI β w ≤
      c₂ * (2 : ℝ) ^ (β / 2) := by
    have h1z : 0 < 1 - z := sub_pos.mpr hz1
    calc z ^ (-β / 2) / (1 - z) * exp (-(t * ((1 + z) / (1 - z)))) * besselI β w
        ≤ z ^ (-β / 2) / (1 - z) * exp (-(t * ((1 + z) / (1 - z)))) *
            (c₂ * w ^ (-(1 / 2 : ℝ)) * exp w) := by gcongr
      _ = c₂ * z ^ (-β / 2) * ((1 - z)⁻¹ * w ^ (-(1 / 2 : ℝ))) *
            (exp (-(t * ((1 + z) / (1 - z)))) * exp w) := by ring
      _ ≤ c₂ * (2 : ℝ) ^ (β / 2) * 1 * 1 := by gcongr
      _ = c₂ * (2 : ℝ) ^ (β / 2) := by ring
  have hsq_le : (laguerreFun β m t) ^ 2 ≤ exp 1 * c₂ * (2 : ℝ) ^ (β / 2) := by
    calc (laguerreFun β m t) ^ 2
        = ((laguerreFun β m t) ^ 2 * z ^ m) * (z ^ m)⁻¹ := by
          field_simp [(pow_pos hz0 m).ne']
      _ ≤ (c₂ * (2 : ℝ) ^ (β / 2)) * exp 1 :=
          mul_le_mul (hm_le.trans hS_le) hzm_inv (inv_nonneg.mpr (pow_nonneg hz0.le m))
            (by positivity)
      _ = exp 1 * c₂ * (2 : ℝ) ^ (β / 2) := by ring
  rw [← sqrt_sq_eq_abs]
  exact sqrt_le_sqrt hsq_le

end Real

