module

public import PaperLib.NumberTheory.LSeries.ShintaniCone.Basic
public import PaperLib.NumberTheory.LSeries.ShintaniCone.Mellin

import PaperLib.NumberTheory.BernoulliPolynomial.EulerPolynomial
import Mathlib.Analysis.Analytic.IsolatedZeros
import Mathlib.Analysis.Complex.Basic
import Mathlib.Analysis.Complex.HalfPlane
import Mathlib.Analysis.Convolution
import Mathlib.Analysis.SpecialFunctions.Gamma.Beta
import Mathlib.Analysis.SpecialFunctions.Integrals.Basic
import Mathlib.MeasureTheory.Integral.Prod

/-!
# Mellin Continuation Identities for Shintani Ray and Cone Zeta Functions

This module proves that the split Mellin continuations `Shintani.rayMellin` and
`Shintani.coneMellin` agree with the Dirichlet series `Shintani.rayZeta` and `Shintani.coneZeta`
on their respective half-planes of absolute convergence:

1. **1D ray Mellin identity**: `Shintani.rayZeta_eq_rayMellin` on `Re(s) > 1/2` via monotone
   Lebesgue convergence on `(1/2, ∞)` and the Identity Theorem on `{Re(s) > 1/2}`.
2. **2D Shintani cone Mellin identity**: `Shintani.coneZeta_eq_coneMellin` on `Re(s) > 1` via
   forward convolution (`MeasureTheory.integral_posConvolution`), Tonelli summation over `ℕ × ℕ`,
   splitting at `δ = ε⁻¹`, and the Identity Theorem on `{Re(s) > 1}`.

## Main declarations

- `Shintani.rayZeta_eq_rayMellin`
- `Shintani.coneZeta_eq_coneMellin`

## References

* Elizabeth Athaide, Emma Cardwell, Christina Thompson, *Class Number Formulas for Certain
  Biquadratic Fields*, arXiv:2309.04066 (2023) (source licensed under CC BY 4.0).
-/

public section

namespace Shintani

open Complex MeasureTheory Topology Filter

/-! ### 1. Power Integrals, Real Gamma Mellin Identity, and 1D Continuation -/

section RayContinuation

private lemma setIntegral_Ioc_cpow {r : ℝ} (hr : 0 < r) {w : ℂ} (hw : -1 < w.re) :
    ∫ u in Set.Ioc (0 : ℝ) r, (u : ℂ) ^ w = (r : ℂ) ^ (w + 1) / (w + 1) := by
  have hw0 : w + 1 ≠ 0 := fun h ↦ by
    have := congrArg Complex.re h; simp at this; linarith
  rw [← intervalIntegral.integral_of_le hr.le, integral_cpow (Or.inl hw),
    Complex.ofReal_zero, Complex.zero_cpow hw0, sub_zero]

private lemma integral_rpow_mul_exp_neg_mul {a r : ℝ} (ha : 0 < a) (hr : 0 < r) :
    ∫ u in Set.Ioi (0 : ℝ), u ^ (a - 1) * Real.exp (-(r * u)) = r ^ (-a) * Real.Gamma a := by
  have hC := Complex.integral_cpow_mul_exp_neg_mul_Ioi (a := (a : ℂ)) (r := r)
    (by simpa using ha) hr
  have h1 : (∫ u in Set.Ioi (0 : ℝ), ((u ^ (a - 1) * Real.exp (-(r * u)) : ℝ) : ℂ)) =
      ∫ u in Set.Ioi (0 : ℝ), (u : ℂ) ^ ((a : ℂ) - 1) * Complex.exp (-((r : ℂ) * u)) := by
    refine setIntegral_congr_fun measurableSet_Ioi fun u hu ↦ ?_
    rw [Complex.ofReal_mul, Complex.ofReal_cpow (Set.mem_Ioi.mp hu).le, Complex.ofReal_sub,
      Complex.ofReal_one, Complex.ofReal_exp, Complex.ofReal_neg, Complex.ofReal_mul]
  change ∫ u in Set.Ioi (0 : ℝ), (u : ℂ) ^ ((a : ℂ) - 1) * Complex.exp (-((r : ℂ) * u)) = _ at hC
  rw [← h1, integral_complex_ofReal, Complex.Gamma_ofReal, ← Complex.ofReal_one,
    ← Complex.ofReal_div, ← Complex.ofReal_cpow (one_div_nonneg.mpr hr.le),
    ← Complex.ofReal_mul] at hC
  have hre := Complex.ofReal_injective hC
  rwa [one_div, Real.inv_rpow hr.le, ← Real.rpow_neg hr.le] at hre

private lemma rayZeta_eq_rayMellin_ofReal {r s : ℝ} (hr : r ∈ Set.Ioc (0 : ℝ) 1)
    (hs : 1 / 2 < s) : rayZeta r (s : ℂ) = rayMellin r (s : ℂ) := by
  have hr0 : 0 < r := hr.1
  have h2s : 0 < 2 * s := by linarith
  have hsum_r : Summable (fun n : ℕ ↦ ((n : ℝ) + r) ^ (-2 * s)) := summable_rayZeta_real hr0 hs
  have hterm : ∀ n : ℕ, ENNReal.ofReal (Real.Gamma (2 * s) * ((n : ℝ) + r) ^ (-2 * s)) =
      ∫⁻ u in Set.Ioi (0 : ℝ),
        ENNReal.ofReal (u ^ (2 * s - 1) * Real.exp (-(((n : ℝ) + r) * u))) := fun n ↦ by
    have hA : 0 < (n : ℝ) + r := by positivity
    have hint_int : IntegrableOn (fun u : ℝ ↦ u ^ (2 * s - 1) * Real.exp (-(((n : ℝ) + r) * u)))
        (Set.Ioi 0) :=
      (integrableOn_Ioi_rpow_exp hA (by linarith : 0 ≤ 2 * s - 1)).congr
        ((ae_restrict_mem measurableSet_Ioi).mono fun _ _ ↦ by dsimp only; rw [neg_mul])
    have hint_eq := integral_rpow_mul_exp_neg_mul h2s hA
    rw [show -(2 * s) = -2 * s by ring] at hint_eq
    rw [mul_comm (Real.Gamma (2 * s)), ← hint_eq,
      ofReal_integral_eq_lintegral_ofReal hint_int
        ((ae_restrict_mem measurableSet_Ioi).mono fun u hu ↦
          mul_nonneg (Real.rpow_nonneg hu.le _) (Real.exp_pos _).le)]
  have hlhs : ENNReal.ofReal (Real.Gamma (2 * s) * ∑' n : ℕ, ((n : ℝ) + r) ^ (-2 * s)) =
      ∫⁻ u in Set.Ioi (0 : ℝ), ENNReal.ofReal (u ^ (2 * s - 2) *
        (u * Real.exp (-r * u) / (1 - Real.exp (-u)))) := by
    rw [← tsum_mul_left, ENNReal.ofReal_tsum_of_nonneg
      (fun _ ↦ mul_nonneg (Real.Gamma_pos_of_pos h2s).le (Real.rpow_nonneg (by positivity) _))
      (hsum_r.mul_left _)]
    simp_rw [hterm]
    have hmeas_n : ∀ n : ℕ, AEMeasurable
        (fun u : ℝ ↦ ENNReal.ofReal (u ^ (2 * s - 1) * Real.exp (-(((n : ℝ) + r) * u))))
        (volume.restrict (Set.Ioi (0 : ℝ))) := fun n ↦ by
      have hc : ContinuousOn
          (fun u : ℝ ↦ u ^ (2 * s - 1) * Real.exp (-(((n : ℝ) + r) * u))) (Set.Ioi 0) :=
        (ContinuousOn.rpow_const continuousOn_id fun (_ : ℝ) h ↦ Or.inl (Set.mem_Ioi.mp h).ne').mul
          ((continuous_const.mul continuous_id).neg.rexp.continuousOn)
      exact (hc.aestronglyMeasurable measurableSet_Ioi).aemeasurable.ennreal_ofReal
    rw [← lintegral_tsum hmeas_n]
    refine lintegral_congr_ae ((ae_restrict_mem measurableSet_Ioi).mono fun u hu ↦ ?_)
    dsimp only
    have h_eq : (fun n : ℕ ↦ u ^ (2 * s - 1) * Real.exp (-(((n : ℝ) + r) * u))) =
        fun n : ℕ ↦ (u ^ (2 * s - 1) * Real.exp (-r * u)) * (Real.exp (-u)) ^ n := by
      ext n
      rw [← Real.exp_natCast_mul, mul_assoc, ← Real.exp_add]
      congr 2; ring
    have hgeom : Summable (fun n : ℕ ↦ u ^ (2 * s - 1) * Real.exp (-(((n : ℝ) + r) * u))) := by
      rw [h_eq]; exact (summable_geometric_of_lt_one (Real.exp_pos _).le
        (Real.exp_lt_one_iff.mpr (neg_lt_zero.mpr hu))).mul_left _
    have htsum_eq : ∑' n : ℕ, u ^ (2 * s - 1) * Real.exp (-(((n : ℝ) + r) * u)) =
        u ^ (2 * s - 2) * (u * Real.exp (-r * u) / (1 - Real.exp (-u))) := by
      rw [h_eq, tsum_mul_left, tsum_geometric_of_lt_one (Real.exp_pos _).le
        (Real.exp_lt_one_iff.mpr (neg_lt_zero.mpr hu))]
      have hpow : u ^ (2 * s - 1) = u ^ (2 * s - 2) * u := by
        have hp1 : u ^ (2 * s - 2) * u ^ (1 : ℝ) = u ^ (2 * s - 1) := by
          rw [← Real.rpow_add hu]; congr 1; ring
        rw [Real.rpow_one] at hp1; exact hp1.symm
      rw [hpow]; ring
    rw [← ENNReal.ofReal_tsum_of_nonneg (fun _ ↦ mul_nonneg (Real.rpow_nonneg hu.le _)
      (Real.exp_pos _).le) hgeom, htsum_eq]
  have hreal_cont : ContinuousOn
      (fun u : ℝ ↦ u ^ (2 * s - 2) * (u * Real.exp (-r * u) / (1 - Real.exp (-u)))) (Set.Ioi 0) :=
    (ContinuousOn.rpow_const continuousOn_id fun (_ : ℝ) h ↦ Or.inl (Set.mem_Ioi.mp h).ne').mul
      ((continuousOn_id.mul (continuous_const.mul continuous_id).rexp.continuousOn).div
        (continuousOn_const.sub continuous_id.neg.rexp.continuousOn) fun _ hu ↦
          (sub_pos.mpr (Real.exp_lt_one_iff.mpr (neg_lt_zero.mpr hu))).ne')
  have hnn : 0 ≤ᵐ[volume.restrict (Set.Ioi (0 : ℝ))]
      fun u ↦ u ^ (2 * s - 2) * (u * Real.exp (-r * u) / (1 - Real.exp (-u))) :=
    (ae_restrict_mem measurableSet_Ioi).mono fun u hu ↦
      mul_nonneg (Real.rpow_nonneg hu.le _)
        (div_nonneg (mul_nonneg hu.le (Real.exp_pos _).le)
          (sub_pos.mpr (Real.exp_lt_one_iff.mpr (neg_lt_zero.mpr hu))).le)
  have hint_full : IntegrableOn (fun u : ℝ ↦ u ^ (2 * s - 2) *
      (u * Real.exp (-r * u) / (1 - Real.exp (-u)))) (Set.Ioi 0) := by
    refine ⟨hreal_cont.aestronglyMeasurable measurableSet_Ioi, ?_⟩
    rw [hasFiniteIntegral_iff_eNorm]
    have hen : ∀ᵐ u ∂volume.restrict (Set.Ioi (0 : ℝ)),
        ‖u ^ (2 * s - 2) * (u * Real.exp (-r * u) / (1 - Real.exp (-u)))‖ₑ =
          ENNReal.ofReal (u ^ (2 * s - 2) * (u * Real.exp (-r * u) / (1 - Real.exp (-u)))) :=
      hnn.mono fun u hu ↦ by rw [Real.eNorm_eq_ofReal_abs, abs_of_nonneg hu]
    rw [lintegral_congr_ae hen, ← hlhs]; exact ENNReal.ofReal_lt_top
  have hreal_int : Real.Gamma (2 * s) * ∑' n : ℕ, ((n : ℝ) + r) ^ (-2 * s) =
      ∫ u in Set.Ioi (0 : ℝ), u ^ (2 * s - 2) * (u * Real.exp (-r * u) / (1 - Real.exp (-u))) :=
    (ENNReal.ofReal_eq_ofReal_iff (mul_nonneg (Real.Gamma_pos_of_pos h2s).le
      (tsum_nonneg fun _ ↦ Real.rpow_nonneg (by positivity) _))
      (integral_nonneg_of_ae hnn)).mp
      (hlhs.trans (ofReal_integral_eq_lintegral_ofReal hint_full hnn).symm)
  have hker_ofReal : ∀ u ∈ Set.Ioi (0 : ℝ),
      ((u ^ (2 * s - 2) * (u * Real.exp (-r * u) / (1 - Real.exp (-u))) : ℝ) : ℂ) =
        (u : ℂ) ^ (2 * (s : ℂ) - 2) * rayKernel r u := fun u hu ↦ by
    rw [rayKernel_eq_of_pos r hu, Complex.ofReal_mul, Complex.ofReal_cpow hu.le]
    push_cast; ring_nf
  have hC_full : Complex.Gamma (2 * (s : ℂ)) * rayZeta r (s : ℂ) =
      ∫ u in Set.Ioi (0 : ℝ), (u : ℂ) ^ (2 * (s : ℂ) - 2) * rayKernel r u := by
    have h1 := congrArg Complex.ofReal hreal_int
    rw [Complex.ofReal_mul, ← Complex.Gamma_ofReal,
      show ((2 * s : ℝ) : ℂ) = 2 * (s : ℂ) by push_cast; rfl, Complex.ofReal_tsum,
      ← integral_complex_ofReal] at h1
    have hz : (∑' n : ℕ, ((((n : ℝ) + r) ^ (-2 * s) : ℝ) : ℂ)) = rayZeta r (s : ℂ) := by
      rw [rayZeta_def]
      refine tsum_congr fun n ↦ ?_
      rw [Complex.ofReal_cpow (by positivity)]; push_cast; rfl
    rw [hz] at h1
    exact h1.trans (setIntegral_congr_fun measurableSet_Ioi hker_ofReal)
  have hC_int : IntegrableOn (fun u : ℝ ↦ (u : ℂ) ^ (2 * (s : ℂ) - 2) * rayKernel r u)
      (Set.Ioi 0) :=
    hint_full.ofReal.congr ((ae_restrict_mem measurableSet_Ioi).mono hker_ofReal)
  have hsplit_ioi : ∫ u in Set.Ioi (0 : ℝ), (u : ℂ) ^ (2 * (s : ℂ) - 2) * rayKernel r u =
      (∫ u in Set.Ioc (0 : ℝ) 1, (u : ℂ) ^ (2 * (s : ℂ) - 2) * rayKernel r u) +
        (∫ u in Set.Ioi (1 : ℝ), (u : ℂ) ^ (2 * (s : ℂ) - 2) * rayKernel r u) := by
    rw [← setIntegral_union (Set.Ioc_disjoint_Ioi le_rfl) measurableSet_Ioi
      (hC_int.mono_set Set.Ioc_subset_Ioi_self)
      (hC_int.mono_set (Set.Ioi_subset_Ioi zero_le_one)),
      Set.Ioc_union_Ioi_eq_Ioi zero_le_one]
  have hi_p0 : IntegrableOn (fun u : ℝ ↦ (u : ℂ) ^ (2 * (s : ℂ) - 2)) (Set.Ioc 0 1) := by
    rw [← intervalIntegrable_iff_integrableOn_Ioc_of_le zero_le_one]
    exact intervalIntegral.intervalIntegrable_cpow' (by simp; linarith)
  have hi_p1 : IntegrableOn
      (fun u : ℝ ↦ (bernoulliFun 1 r : ℂ) * (u : ℂ) ^ (2 * (s : ℂ) - 1)) (Set.Ioc 0 1) := by
    have hi : IntegrableOn (fun u : ℝ ↦ (u : ℂ) ^ (2 * (s : ℂ) - 1)) (Set.Ioc 0 1) := by
      rw [← intervalIntegrable_iff_integrableOn_Ioc_of_le zero_le_one]
      exact intervalIntegral.intervalIntegrable_cpow' (by simp; linarith)
    exact hi.const_mul _
  have hi_lin : IntegrableOn
      (fun u : ℝ ↦ (u : ℂ) ^ (2 * (s : ℂ) - 2) * (1 - (bernoulliFun 1 r : ℂ) * u))
      (Set.Ioc 0 1) := by
    refine (hi_p0.sub hi_p1).congr ((ae_restrict_mem measurableSet_Ioc).mono fun u hu ↦ ?_)
    dsimp only [Pi.sub_apply]
    have hp : (u : ℂ) ^ (2 * (s : ℂ) - 2) * u = (u : ℂ) ^ (2 * (s : ℂ) - 1) := by
      have hp1 : (u : ℂ) ^ (2 * (s : ℂ) - 2) * (u : ℂ) ^ (1 : ℂ) =
          (u : ℂ) ^ (2 * (s : ℂ) - 1) := by
        rw [← cpow_add _ _ (Complex.ofReal_ne_zero.mpr hu.1.ne')]; congr 1; ring
      simpa using hp1
    linear_combination (bernoulliFun 1 r : ℂ) * hp
  have hi_ioc_ker : IntegrableOn (fun u : ℝ ↦ (u : ℂ) ^ (2 * (s : ℂ) - 2) * rayKernel r u)
      (Set.Ioc 0 1) := hC_int.mono_set Set.Ioc_subset_Ioi_self
  have hi_rem : IntegrableOn (fun u : ℝ ↦ (u : ℂ) ^ (2 * (s : ℂ) - 2) * rayRem r u)
      (Set.Ioc 0 1) := by
    refine (hi_ioc_ker.sub hi_lin).congr ((ae_restrict_mem measurableSet_Ioc).mono fun u _ ↦ ?_)
    dsimp only [Pi.sub_apply]; rw [rayRem_def]; ring
  have hioc_eq : ∫ u in Set.Ioc (0 : ℝ) 1, (u : ℂ) ^ (2 * (s : ℂ) - 2) * rayKernel r u =
      1 / (2 * (s : ℂ) - 1) - (bernoulliFun 1 r : ℂ) / (2 * (s : ℂ)) +
        ∫ u in Set.Ioc (0 : ℝ) 1, (u : ℂ) ^ (2 * (s : ℂ) - 2) * rayRem r u := by
    have hcongr : ∫ u in Set.Ioc (0 : ℝ) 1, (u : ℂ) ^ (2 * (s : ℂ) - 2) * rayKernel r u =
        ∫ u in Set.Ioc (0 : ℝ) 1,
          ((u : ℂ) ^ (2 * (s : ℂ) - 2) * (1 - (bernoulliFun 1 r : ℂ) * u) +
            (u : ℂ) ^ (2 * (s : ℂ) - 2) * rayRem r u) :=
      setIntegral_congr_fun measurableSet_Ioc fun u _ ↦ by rw [rayRem_def]; ring
    rw [hcongr, integral_add hi_lin hi_rem]
    congr 1
    have hlin_eq : ∫ u in Set.Ioc (0 : ℝ) 1,
          (u : ℂ) ^ (2 * (s : ℂ) - 2) * (1 - (bernoulliFun 1 r : ℂ) * u) =
        (∫ u in Set.Ioc (0 : ℝ) 1, (u : ℂ) ^ (2 * (s : ℂ) - 2)) -
          (bernoulliFun 1 r : ℂ) * ∫ u in Set.Ioc (0 : ℝ) 1, (u : ℂ) ^ (2 * (s : ℂ) - 1) := by
      rw [← integral_const_mul, ← integral_sub hi_p0 hi_p1]
      refine setIntegral_congr_fun measurableSet_Ioc fun u hu ↦ ?_
      have hp : (u : ℂ) ^ (2 * (s : ℂ) - 2) * u = (u : ℂ) ^ (2 * (s : ℂ) - 1) := by
        have hp1 : (u : ℂ) ^ (2 * (s : ℂ) - 2) * (u : ℂ) ^ (1 : ℂ) =
            (u : ℂ) ^ (2 * (s : ℂ) - 1) := by
          rw [← cpow_add _ _ (Complex.ofReal_ne_zero.mpr hu.1.ne')]; congr 1; ring
        simpa using hp1
      linear_combination -(bernoulliFun 1 r : ℂ) * hp
    rw [hlin_eq, setIntegral_Ioc_cpow zero_lt_one (by simp; linarith),
      setIntegral_Ioc_cpow zero_lt_one (by simp; linarith)]
    simp only [Complex.ofReal_one, one_cpow]
    ring
  rw [hsplit_ioi, hioc_eq] at hC_full
  have hgam_ne : Complex.Gamma (2 * (s : ℂ)) ≠ 0 :=
    Complex.Gamma_ne_zero_of_re_pos (by simp; linarith)
  rw [rayMellin_def, ← hC_full, inv_mul_cancel_left₀ hgam_ne]

/-- Agreement of `Shintani.rayZeta r s` and `Shintani.rayMellin r s` on `{s : ℂ | 1 / 2 < s.re}`
for `r ∈ Set.Ioc 0 1`. -/
theorem rayZeta_eq_rayMellin {r : ℝ} (hr : r ∈ Set.Ioc (0 : ℝ) 1) {s : ℂ} (hs : 1 / 2 < s.re) :
    rayZeta r s = rayMellin r s := by
  let U : Set ℂ := {z : ℂ | 1 / 2 < z.re}
  have hU_open : IsOpen U := Complex.isOpen_re_gt (1 / 2)
  have hU_conn : IsPreconnected U := (convex_halfSpace_re_gt (1 / 2)).isPreconnected
  have hf : AnalyticOnNhd ℂ (rayZeta r) U :=
    (differentiableOn_rayZeta hr.1).analyticOnNhd hU_open
  have hg : AnalyticOnNhd ℂ (rayMellin r) U :=
    ((differentiableOn_rayMellin_compl_half hr).mono fun z hz ↦ by
      have hz' : 1 / 2 < z.re := hz
      exact ⟨by change 0 < z.re; linarith,
        fun h ↦ by rw [Set.mem_singleton_iff.mp h] at hz'; norm_num at hz'⟩).analyticOnNhd hU_open
  have h2_mem : (2 : ℂ) ∈ U := by change (1 / 2 : ℝ) < (2 : ℂ).re; norm_num
  have hcl : (2 : ℂ) ∈ closure ({z : ℂ | rayZeta r z = rayMellin r z} \ {(2 : ℂ)}) := by
    rw [mem_closure_iff_seq_limit]
    refine ⟨fun n : ℕ ↦ ((2 + 1 / ((n : ℝ) + 1) : ℝ) : ℂ), fun n ↦ ⟨?_, ?_⟩, ?_⟩
    · have hgt : (1 / 2 : ℝ) < 2 + 1 / ((n : ℝ) + 1) := by
        have : (0 : ℝ) < 1 / ((n : ℝ) + 1) := by positivity
        linarith
      exact rayZeta_eq_rayMellin_ofReal hr hgt
    · simp only [Set.mem_singleton_iff]
      intro h
      have hre := congrArg Complex.re h
      simp only [Complex.ofReal_re, Complex.re_ofNat] at hre
      have : (0 : ℝ) < 1 / ((n : ℝ) + 1) := by positivity
      linarith
    · have ht : Tendsto (fun n : ℕ ↦ (2 : ℝ) + 1 / ((n : ℝ) + 1)) atTop (𝓝 (2 + 0)) :=
        tendsto_const_nhds.add tendsto_one_div_add_atTop_nhds_zero_nat
      rw [add_zero] at ht
      exact ((Complex.continuous_ofReal.tendsto 2).comp ht).congr fun _ ↦ rfl
  exact hf.eqOn_of_preconnected_of_mem_closure hg hU_conn h2_mem hcl hs

end RayContinuation

/-! ### 2. 2D Shintani Cone Mellin Identity and Continuation -/

section ConeContinuation

private lemma cone_factor_integral_identity {a A B : ℝ} (ha : 1 < a) (hA : 0 < A) (hB : 0 < B) :
    Real.Gamma a ^ 2 * (A * B) ^ (-a) =
      ∫ u in Set.Ioi (0 : ℝ), u ^ (2 * a - 1) *
        ∫ v in Set.Ioo (0 : ℝ) 1,
          v ^ (a - 1) * (1 - v) ^ (a - 1) *
            Real.exp (-(A * (1 - v) + B * v) * u) := by
  let f : ℝ → ℝ := fun x ↦ x ^ (a - 1) * Real.exp (-(B * x))
  let g : ℝ → ℝ := fun y ↦ y ^ (a - 1) * Real.exp (-(A * y))
  have ha0 : 0 < a := zero_lt_one.trans ha
  have hf_int : IntegrableOn f (Set.Ioi 0) :=
    (integrableOn_Ioi_rpow_exp hB (by linarith : 0 ≤ a - 1)).congr
      ((ae_restrict_mem measurableSet_Ioi).mono fun _ _ ↦ by dsimp only; rw [neg_mul])
  have hg_int : IntegrableOn g (Set.Ioi 0) :=
    (integrableOn_Ioi_rpow_exp hA (by linarith : 0 ≤ a - 1)).congr
      ((ae_restrict_mem measurableSet_Ioi).mono fun _ _ ↦ by dsimp only; rw [neg_mul])
  have hconv := integral_posConvolution hf_int hg_int (ContinuousLinearMap.mul ℝ ℝ)
  simp only [ContinuousLinearMap.mul_apply'] at hconv
  have hf_val : ∫ x in Set.Ioi (0 : ℝ), f x = B ^ (-a) * Real.Gamma a :=
    integral_rpow_mul_exp_neg_mul ha0 hB
  have hg_val : ∫ y in Set.Ioi (0 : ℝ), g y = A ^ (-a) * Real.Gamma a :=
    integral_rpow_mul_exp_neg_mul ha0 hA
  have hprod : (∫ x in Set.Ioi (0 : ℝ), f x) * (∫ y in Set.Ioi (0 : ℝ), g y) =
      Real.Gamma a ^ 2 * (A * B) ^ (-a) := by
    rw [hf_val, hg_val, Real.mul_rpow hA.le hB.le]; ring
  rw [← hprod, ← hconv]
  refine setIntegral_congr_fun measurableSet_Ioi fun u hu ↦ ?_
  have hu0 : 0 < u := hu
  have hchg : ∫ t in (0 : ℝ)..u, f t * g (u - t) =
      u • ∫ v in (0 : ℝ)..1, f (v * u) * g (u - v * u) := by
    have := (intervalIntegral.smul_integral_comp_mul_right u
      (f := fun t : ℝ ↦ f t * g (u - t)) (a := (0 : ℝ)) (b := (1 : ℝ))).symm
    rwa [zero_mul, one_mul] at this
  rw [hchg, smul_eq_mul, intervalIntegral.integral_of_le (zero_le_one' ℝ),
    integral_Ioc_eq_integral_Ioo, ← integral_const_mul]
  rw [← integral_const_mul (u ^ (2 * a - 1))]
  refine setIntegral_congr_fun measurableSet_Ioo fun v hv ↦ ?_
  dsimp only [f, g]
  have hsub : u - v * u = (1 - v) * u := by ring
  have h1v0 : 0 < 1 - v := sub_pos.mpr hv.2
  rw [hsub, Real.mul_rpow hv.1.le hu0.le, Real.mul_rpow h1v0.le hu0.le]
  have hpow : u * (u ^ (a - 1) * u ^ (a - 1)) = u ^ (2 * a - 1) := by
    rw [← Real.rpow_add hu0]
    have hp1 : u ^ (1 : ℝ) * u ^ (a - 1 + (a - 1)) = u ^ (2 * a - 1) := by
      rw [← Real.rpow_add hu0]; congr 1; ring
    rwa [Real.rpow_one] at hp1
  have hexp : Real.exp (-(B * (v * u))) * Real.exp (-(A * ((1 - v) * u))) =
      Real.exp (-(A * (1 - v) + B * v) * u) := by
    rw [← Real.exp_add]; congr 1; ring
  calc u * (v ^ (a - 1) * u ^ (a - 1) * Real.exp (-(B * (v * u))) *
        ((1 - v) ^ (a - 1) * u ^ (a - 1) * Real.exp (-(A * ((1 - v) * u)))))
    _ = (u * (u ^ (a - 1) * u ^ (a - 1))) * (v ^ (a - 1) * (1 - v) ^ (a - 1)) *
          (Real.exp (-(B * (v * u))) * Real.exp (-(A * ((1 - v) * u)))) := by ring
    _ = u ^ (2 * a - 1) * (v ^ (a - 1) * (1 - v) ^ (a - 1) *
          Real.exp (-(A * (1 - v) + B * v) * u)) := by rw [hpow, hexp]; ring

private lemma coneZeta_eq_integral_coneKernel {r₁ r₂ ε s : ℝ} (hr₁ : r₁ ∈ Set.Ioc (0 : ℝ) 1)
    (hr₂ : r₂ ∈ Set.Ioc (0 : ℝ) 1) (hε : 1 < ε) (hs : 1 < s) :
    Complex.Gamma (s : ℂ) ^ 2 * coneZeta r₁ r₂ ε (s : ℂ) =
      (∫ p in Set.Ioo (0 : ℝ) 1 ×ˢ Set.Ioi (0 : ℝ),
        (p.1 : ℂ) ^ ((s : ℂ) - 1) * (1 - (p.1 : ℂ)) ^ ((s : ℂ) - 1) *
          (p.2 : ℂ) ^ (2 * (s : ℂ) - 3) * coneKernel r₁ r₂ ε p.1 p.2) ∧
      IntegrableOn (fun p : ℝ × ℝ ↦
        (p.1 : ℂ) ^ ((s : ℂ) - 1) * (1 - (p.1 : ℂ)) ^ ((s : ℂ) - 1) *
          (p.2 : ℂ) ^ (2 * (s : ℂ) - 3) * coneKernel r₁ r₂ ε p.1 p.2)
        (Set.Ioo (0 : ℝ) 1 ×ˢ Set.Ioi (0 : ℝ)) := by
  have hε0 : 0 < ε := zero_lt_one.trans hε
  have hδ0 : 0 < ε⁻¹ := inv_pos.mpr hε0
  have hs0 : 0 < s := zero_lt_one.trans hs
  have hsum_r := summable_coneZeta_real hr₁.1 hr₂.1 hε hs
  let A_fn : ℕ × ℕ → ℝ := fun q ↦ (q.1 : ℝ) + r₁ + ε * ((q.2 : ℝ) + r₂)
  let B_fn : ℕ × ℕ → ℝ := fun q ↦ (q.1 : ℝ) + r₁ + ε⁻¹ * ((q.2 : ℝ) + r₂)
  let G_q : ℕ × ℕ → ℝ × ℝ → ℝ := fun q p ↦
    p.1 ^ (s - 1) * (1 - p.1) ^ (s - 1) * p.2 ^ (2 * s - 1) *
      Real.exp (-(B_fn q * (1 - p.1) + A_fn q * p.1) * p.2)
  let S_full : Set (ℝ × ℝ) := Set.Ioo (0 : ℝ) 1 ×ˢ Set.Ioi (0 : ℝ)
  have hS_meas : MeasurableSet S_full := measurableSet_Ioo.prod measurableSet_Ioi
  have hGq_cont : ∀ q : ℕ × ℕ, ContinuousOn (G_q q) S_full := fun q ↦ by
    refine (((ContinuousOn.rpow_const continuousOn_fst
      fun (_ : ℝ × ℝ) h ↦ Or.inl (Set.mem_Ioo.mp (Set.mem_prod.mp h).1).1.ne').mul
      (ContinuousOn.rpow_const (continuousOn_const.sub continuousOn_fst)
        fun (_ : ℝ × ℝ) h ↦ Or.inl (sub_pos.mpr (Set.mem_Ioo.mp (Set.mem_prod.mp h).1).2).ne')).mul
      (ContinuousOn.rpow_const continuousOn_snd
        fun (_ : ℝ × ℝ) h ↦ Or.inl (Set.mem_Ioi.mp (Set.mem_prod.mp h).2).ne')).mul ?_
    exact ((((continuous_const.mul (continuous_const.sub continuous_fst)).add
      (continuous_const.mul continuous_fst)).neg).mul continuous_snd).rexp.continuousOn
  have hAB_pos : ∀ q : ℕ × ℕ, 0 < A_fn q ∧ 0 < B_fn q := fun q ↦
    ⟨add_pos (add_pos_of_nonneg_of_pos (Nat.cast_nonneg _) hr₁.1)
      (mul_pos hε0 (add_pos_of_nonneg_of_pos (Nat.cast_nonneg _) hr₂.1)),
     add_pos (add_pos_of_nonneg_of_pos (Nat.cast_nonneg _) hr₁.1)
      (mul_pos hδ0 (add_pos_of_nonneg_of_pos (Nat.cast_nonneg _) hr₂.1))⟩
  have hterm : ∀ q : ℕ × ℕ,
      ENNReal.ofReal (Real.Gamma s ^ 2 * (A_fn q * B_fn q) ^ (-s)) =
        ∫⁻ p in S_full, ENNReal.ofReal (G_q q p) := fun q ↦ by
    have hAq : 0 < A_fn q := (hAB_pos q).1
    have hBq : 0 < B_fn q := (hAB_pos q).2
    have hfac := cone_factor_integral_identity hs hBq hAq
    rw [mul_comm (B_fn q) (A_fn q)] at hfac
    let m_q : ℝ := min (B_fn q) (A_fn q)
    have hm_q : 0 < m_q := lt_min hBq hAq
    have hGq_int : IntegrableOn (G_q q) S_full := by
      have hmaj : Integrable (fun p : ℝ × ℝ ↦
          (p.1 ^ (s - 1) * (1 - p.1) ^ (s - 1)) * (p.2 ^ (2 * s - 1) * Real.exp (-m_q * p.2)))
          (volume.restrict S_full) := by
        rw [Measure.volume_eq_prod, ← Measure.prod_restrict]
        exact (integrableOn_Ioo_beta hs0).mul_prod
          (integrableOn_Ioi_rpow_exp hm_q (by linarith : 0 ≤ 2 * s - 1))
      refine hmaj.mono' ((hGq_cont q).aestronglyMeasurable hS_meas)
        ((ae_restrict_mem hS_meas).mono fun p hp ↦ ?_)
      have h1p : 0 < 1 - p.1 := sub_pos.mpr hp.1.2
      have hp2_pos : 0 < p.2 := hp.2
      have hnn : 0 ≤ G_q q p := by
        dsimp [G_q]; exact mul_nonneg (mul_nonneg (mul_nonneg (Real.rpow_nonneg hp.1.1.le _)
          (Real.rpow_nonneg h1p.le _)) (Real.rpow_nonneg hp2_pos.le _)) (Real.exp_pos _).le
      rw [Real.norm_of_nonneg hnn]
      have hconv_ge : m_q ≤ B_fn q * (1 - p.1) + A_fn q * p.1 := by
        have h1 : m_q * (1 - p.1) ≤ B_fn q * (1 - p.1) :=
          mul_le_mul_of_nonneg_right (min_le_left _ _) h1p.le
        have h2 : m_q * p.1 ≤ A_fn q * p.1 :=
          mul_le_mul_of_nonneg_right (min_le_right _ _) hp.1.1.le
        linarith
      have hexp : Real.exp (-(B_fn q * (1 - p.1) + A_fn q * p.1) * p.2) ≤
          Real.exp (-m_q * p.2) :=
        Real.exp_le_exp.mpr (by nlinarith [hp2_pos])
      dsimp [G_q]
      calc p.1 ^ (s - 1) * (1 - p.1) ^ (s - 1) * p.2 ^ (2 * s - 1) *
            Real.exp (-(B_fn q * (1 - p.1) + A_fn q * p.1) * p.2)
        _ = (p.1 ^ (s - 1) * (1 - p.1) ^ (s - 1)) *
              (p.2 ^ (2 * s - 1) * Real.exp (-(B_fn q * (1 - p.1) + A_fn q * p.1) * p.2)) := by
            ring
        _ ≤ (p.1 ^ (s - 1) * (1 - p.1) ^ (s - 1)) *
              (p.2 ^ (2 * s - 1) * Real.exp (-m_q * p.2)) :=
            mul_le_mul_of_nonneg_left
              (mul_le_mul_of_nonneg_left hexp (Real.rpow_nonneg hp2_pos.le _))
              (mul_nonneg (Real.rpow_nonneg hp.1.1.le _) (Real.rpow_nonneg h1p.le _))
    have hprod_eq : ∫ p in S_full, G_q q p =
        ∫ u in Set.Ioi (0 : ℝ), u ^ (2 * s - 1) *
          ∫ v in Set.Ioo (0 : ℝ) 1,
            v ^ (s - 1) * (1 - v) ^ (s - 1) *
              Real.exp (-(B_fn q * (1 - v) + A_fn q * v) * u) := by
      have hGq_int' : Integrable (G_q q)
          ((volume.restrict (Set.Ioo (0 : ℝ) 1)).prod (volume.restrict (Set.Ioi (0 : ℝ)))) := by
        change Integrable (G_q q) (volume.restrict S_full) at hGq_int
        rwa [Measure.volume_eq_prod, ← Measure.prod_restrict] at hGq_int
      change ∫ p, G_q q p ∂volume.restrict S_full = _
      rw [Measure.volume_eq_prod, ← Measure.prod_restrict, integral_prod_symm _ hGq_int']
      refine setIntegral_congr_fun measurableSet_Ioi fun u _ ↦ ?_
      rw [← integral_const_mul]
      refine setIntegral_congr_fun measurableSet_Ioo fun v _ ↦ ?_
      dsimp [G_q]; ring
    rw [hfac, ← hprod_eq, ofReal_integral_eq_lintegral_ofReal hGq_int
      ((ae_restrict_mem hS_meas).mono fun p hp ↦
        mul_nonneg (mul_nonneg (mul_nonneg (Real.rpow_nonneg hp.1.1.le _)
          (Real.rpow_nonneg (sub_pos.mpr hp.1.2).le _)) (Real.rpow_nonneg hp.2.le _))
          (Real.exp_pos _).le)]
  let K_real : ℝ × ℝ → ℝ := fun p ↦
    p.1 ^ (s - 1) * (1 - p.1) ^ (s - 1) * p.2 ^ (2 * s - 3) *
      (p.2 ^ 2 * Real.exp (-r₁ * p.2) / (1 - Real.exp (-p.2)) *
        (Real.exp (-r₂ * (coneWeight ε p.1 * p.2)) /
          (1 - Real.exp (-(coneWeight ε p.1 * p.2)))))
  have hlhs : ENNReal.ofReal (Real.Gamma s ^ 2 * ∑' q : ℕ × ℕ, (A_fn q * B_fn q) ^ (-s)) =
      ∫⁻ p in S_full, ENNReal.ofReal (K_real p) := by
    rw [← tsum_mul_left, ENNReal.ofReal_tsum_of_nonneg
      (fun q ↦ mul_nonneg (sq_nonneg _)
        (Real.rpow_nonneg (mul_pos (hAB_pos q).1 (hAB_pos q).2).le _))
      (hsum_r.mul_left _)]
    simp_rw [hterm]
    rw [← lintegral_tsum fun q ↦
      ((hGq_cont q).aestronglyMeasurable hS_meas).aemeasurable.ennreal_ofReal]
    refine lintegral_congr_ae ((ae_restrict_mem hS_meas).mono fun p hp ↦ ?_)
    dsimp only
    have hv0 : 0 < p.1 := hp.1.1
    have h1v0 : 0 < 1 - p.1 := sub_pos.mpr hp.1.2
    have hu0 : 0 < p.2 := hp.2
    have ha_pos : 0 < coneWeight ε p.1 :=
      hδ0.trans_le (coneWeight_mem_Icc hε (Set.Ioo_subset_Icc_self hp.1)).1
    have hau0 : 0 < coneWeight ε p.1 * p.2 := mul_pos ha_pos hu0
    have hexp_eq : ∀ q : ℕ × ℕ, -(B_fn q * (1 - p.1) + A_fn q * p.1) * p.2 =
        (-r₁ * p.2 + -(q.1 : ℝ) * p.2) +
          (-r₂ * (coneWeight ε p.1 * p.2) + -(q.2 : ℝ) * (coneWeight ε p.1 * p.2)) := fun q ↦ by
      dsimp [A_fn, B_fn]; rw [coneWeight_def]; ring
    let r_a : ℝ := Real.exp (-p.2)
    let r_b : ℝ := Real.exp (-(coneWeight ε p.1 * p.2))
    have hra0 : 0 ≤ r_a := (Real.exp_pos _).le
    have hrb0 : 0 ≤ r_b := (Real.exp_pos _).le
    have hra1 : r_a < 1 := Real.exp_lt_one_iff.mpr (neg_lt_zero.mpr hu0)
    have hrb1 : r_b < 1 := Real.exp_lt_one_iff.mpr (neg_lt_zero.mpr hau0)
    have hg1 : Summable (fun n₁ : ℕ ↦ r_a ^ n₁) := summable_geometric_of_lt_one hra0 hra1
    have hg2 : Summable (fun n₂ : ℕ ↦ r_b ^ n₂) := summable_geometric_of_lt_one hrb0 hrb1
    let C_p : ℝ := p.1 ^ (s - 1) * (1 - p.1) ^ (s - 1) * p.2 ^ (2 * s - 1) *
      Real.exp (-r₁ * p.2) * Real.exp (-r₂ * (coneWeight ε p.1 * p.2))
    have hCp_nn : 0 ≤ C_p :=
      mul_nonneg (mul_nonneg (mul_nonneg (mul_nonneg (Real.rpow_nonneg hv0.le _)
        (Real.rpow_nonneg h1v0.le _)) (Real.rpow_nonneg hu0.le _)) (Real.exp_pos _).le)
        (Real.exp_pos _).le
    have hfactor : ∀ q : ℕ × ℕ, G_q q p = C_p * (r_a ^ q.1 * r_b ^ q.2) := fun q ↦ by
      dsimp [G_q, C_p, r_a, r_b]
      rw [hexp_eq q, Real.exp_add, Real.exp_add, Real.exp_add,
        show -(q.1 : ℝ) * p.2 = (q.1 : ℝ) * (-p.2) by ring, Real.exp_natCast_mul,
        show -(q.2 : ℝ) * (coneWeight ε p.1 * p.2) = (q.2 : ℝ) * (-(coneWeight ε p.1 * p.2)) by
          ring, Real.exp_natCast_mul]
      ring
    have hg_prod : Summable (fun q : ℕ × ℕ ↦ r_a ^ q.1 * r_b ^ q.2) :=
      hg1.mul_of_nonneg hg2 (fun _ ↦ pow_nonneg hra0 _) (fun _ ↦ pow_nonneg hrb0 _)
    have hG_sum : Summable (fun q : ℕ × ℕ ↦ G_q q p) :=
      (hg_prod.mul_left C_p).congr fun q ↦ (hfactor q).symm
    have hprod_val : ∑' q : ℕ × ℕ, r_a ^ q.1 * r_b ^ q.2 = (1 - r_a)⁻¹ * (1 - r_b)⁻¹ := by
      have hrow : ∀ n₁ : ℕ, Summable (fun n₂ : ℕ ↦ r_a ^ n₁ * r_b ^ n₂) :=
        fun n₁ ↦ hg2.mul_left (r_a ^ n₁)
      rw [hg_prod.tsum_prod' hrow]
      have h1 : (fun n₁ : ℕ ↦ ∑' n₂ : ℕ, r_a ^ n₁ * r_b ^ n₂) =
          fun n₁ : ℕ ↦ r_a ^ n₁ * (1 - r_b)⁻¹ := by
        ext n₁; rw [tsum_mul_left, tsum_geometric_of_lt_one hrb0 hrb1]
      rw [h1, tsum_mul_right, tsum_geometric_of_lt_one hra0 hra1]
    have hG_tsum : ∑' q : ℕ × ℕ, G_q q p = K_real p := by
      rw [tsum_congr hfactor, tsum_mul_left, hprod_val]
      have hpow : p.2 ^ (2 * s - 1) = p.2 ^ (2 * s - 3) * p.2 ^ 2 := by
        rw [← Real.rpow_natCast p.2 2, ← Real.rpow_add hu0]; congr 1; push_cast; ring
      dsimp [C_p, K_real, r_a, r_b]; rw [hpow]; ring
    have hG_nn : ∀ q : ℕ × ℕ, 0 ≤ G_q q p := fun q ↦ by
      rw [hfactor q]
      exact mul_nonneg hCp_nn (mul_nonneg (pow_nonneg hra0 _) (pow_nonneg hrb0 _))
    rw [← ENNReal.ofReal_tsum_of_nonneg hG_nn hG_sum, hG_tsum]
  have hK_cont : ContinuousOn K_real S_full := by
    have hd1 : ∀ p ∈ S_full, 1 - Real.exp (-p.2) ≠ 0 := fun p hp ↦
      (sub_pos.mpr (Real.exp_lt_one_iff.mpr (neg_lt_zero.mpr hp.2))).ne'
    have hd2 : ∀ p ∈ S_full, 1 - Real.exp (-(coneWeight ε p.1 * p.2)) ≠ 0 := fun p hp ↦ by
      have ha0 := hδ0.trans_le (coneWeight_mem_Icc hε (Set.Ioo_subset_Icc_self hp.1)).1
      exact (sub_pos.mpr (Real.exp_lt_one_iff.mpr (neg_lt_zero.mpr (mul_pos ha0 hp.2)))).ne'
    have hcw : Continuous (fun p : ℝ × ℝ ↦ coneWeight ε p.1 * p.2) := by
      have : (fun p : ℝ × ℝ ↦ coneWeight ε p.1 * p.2) =
          fun p ↦ (ε * p.1 + ε⁻¹ * (1 - p.1)) * p.2 := by ext p; rw [coneWeight_def]
      rw [this]; fun_prop
    refine (((ContinuousOn.rpow_const continuousOn_fst
      fun (_ : ℝ × ℝ) h ↦ Or.inl (Set.mem_Ioo.mp (Set.mem_prod.mp h).1).1.ne').mul
      (ContinuousOn.rpow_const (continuousOn_const.sub continuousOn_fst)
        fun (_ : ℝ × ℝ) h ↦ Or.inl (sub_pos.mpr (Set.mem_Ioo.mp (Set.mem_prod.mp h).1).2).ne')).mul
      (ContinuousOn.rpow_const continuousOn_snd
        fun (_ : ℝ × ℝ) h ↦ Or.inl (Set.mem_Ioi.mp (Set.mem_prod.mp h).2).ne')).mul ?_
    exact (((continuous_snd.pow 2).continuousOn.mul
      (continuous_const.mul continuous_snd).rexp.continuousOn).div
      (continuousOn_const.sub continuous_snd.neg.rexp.continuousOn) hd1).mul
      (((continuous_const.mul hcw).rexp.continuousOn).div
        (continuousOn_const.sub hcw.neg.rexp.continuousOn) hd2)
  have hK_nn : 0 ≤ᵐ[volume.restrict S_full] K_real :=
    (ae_restrict_mem hS_meas).mono fun p hp ↦ by
      have ha0 := hδ0.trans_le (coneWeight_mem_Icc hε (Set.Ioo_subset_Icc_self hp.1)).1
      have hd1 : 0 < 1 - Real.exp (-p.2) :=
        sub_pos.mpr (Real.exp_lt_one_iff.mpr (neg_lt_zero.mpr hp.2))
      have hd2 : 0 < 1 - Real.exp (-(coneWeight ε p.1 * p.2)) :=
        sub_pos.mpr (Real.exp_lt_one_iff.mpr (neg_lt_zero.mpr (mul_pos ha0 hp.2)))
      have h1p : 0 < 1 - p.1 := sub_pos.mpr hp.1.2
      have hp10 : 0 < p.1 := hp.1.1
      have hp20 : 0 < p.2 := hp.2
      dsimp [K_real]
      exact mul_nonneg (mul_nonneg (mul_nonneg (Real.rpow_nonneg hp10.le _)
        (Real.rpow_nonneg h1p.le _)) (Real.rpow_nonneg hp20.le _))
        (mul_nonneg (div_nonneg (mul_nonneg (sq_nonneg _) (Real.exp_pos _).le) hd1.le)
          (div_nonneg (Real.exp_pos _).le hd2.le))
  have hK_int : IntegrableOn K_real S_full := by
    refine ⟨hK_cont.aestronglyMeasurable hS_meas, ?_⟩
    rw [hasFiniteIntegral_iff_eNorm]
    have hen : ∀ᵐ p ∂volume.restrict S_full, ‖K_real p‖ₑ = ENNReal.ofReal (K_real p) :=
      hK_nn.mono fun p hp ↦ by rw [Real.eNorm_eq_ofReal_abs, abs_of_nonneg hp]
    rw [lintegral_congr_ae hen, ← hlhs]; exact ENNReal.ofReal_lt_top
  have hreal_int : Real.Gamma s ^ 2 * ∑' q : ℕ × ℕ, (A_fn q * B_fn q) ^ (-s) =
      ∫ p in S_full, K_real p :=
    (ENNReal.ofReal_eq_ofReal_iff (mul_nonneg (sq_nonneg _)
      (tsum_nonneg fun q ↦ Real.rpow_nonneg (mul_pos (hAB_pos q).1 (hAB_pos q).2).le _))
      (integral_nonneg_of_ae hK_nn)).mp
      (hlhs.trans (ofReal_integral_eq_lintegral_ofReal hK_int hK_nn).symm)
  let KC : ℝ × ℝ → ℂ := fun p ↦
    (p.1 : ℂ) ^ ((s : ℂ) - 1) * (1 - (p.1 : ℂ)) ^ ((s : ℂ) - 1) *
      (p.2 : ℂ) ^ (2 * (s : ℂ) - 3) * coneKernel r₁ r₂ ε p.1 p.2
  have hKC_eq : ∀ p ∈ S_full, ((K_real p : ℝ) : ℂ) = KC p := fun p hp ↦ by
    dsimp [K_real, KC]
    rw [coneKernel_eq_of_pos hε r₁ r₂ (Set.Ioo_subset_Icc_self hp.1) hp.2,
      Complex.ofReal_mul, Complex.ofReal_mul, Complex.ofReal_mul,
      Complex.ofReal_cpow hp.1.1.le, Complex.ofReal_cpow (sub_pos.mpr hp.1.2).le,
      Complex.ofReal_cpow hp.2.le]
    push_cast; ring_nf
  have hKC_int : IntegrableOn KC S_full :=
    hK_int.ofReal.congr ((ae_restrict_mem hS_meas).mono hKC_eq)
  refine ⟨?_, hKC_int⟩
  have h1 := congrArg Complex.ofReal hreal_int
  rw [Complex.ofReal_mul, Complex.ofReal_pow, ← Complex.Gamma_ofReal, Complex.ofReal_tsum] at h1
  have hint_c : (((∫ p in S_full, K_real p : ℝ) : ℂ)) = ∫ p in S_full, ((K_real p : ℝ) : ℂ) :=
    integral_complex_ofReal.symm
  rw [hint_c] at h1
  have hz : (∑' q : ℕ × ℕ, (((A_fn q * B_fn q) ^ (-s) : ℝ) : ℂ)) =
      coneZeta r₁ r₂ ε (s : ℂ) := by
    rw [coneZeta_def]
    refine tsum_congr fun q ↦ ?_
    have hAq : 0 < A_fn q := (hAB_pos q).1
    have hBq : 0 < B_fn q := (hAB_pos q).2
    rw [Real.mul_rpow hAq.le hBq.le, Complex.ofReal_mul, Complex.ofReal_cpow hAq.le,
      Complex.ofReal_cpow hBq.le]
    dsimp [A_fn, B_fn]; push_cast; rfl
  rw [hz] at h1
  exact h1.trans (setIntegral_congr_fun hS_meas hKC_eq)

private lemma coneZeta_eq_coneMellin_ofReal {r₁ r₂ ε s : ℝ} (hr₁ : r₁ ∈ Set.Ioc (0 : ℝ) 1)
    (hr₂ : r₂ ∈ Set.Ioc (0 : ℝ) 1) (hε : 1 < ε) (hs : 1 < s) :
    coneZeta r₁ r₂ ε (s : ℂ) = coneMellin r₁ r₂ ε (s : ℂ) := by
  have hε0 : 0 < ε := zero_lt_one.trans hε
  have hδ0 : 0 < ε⁻¹ := inv_pos.mpr hε0
  have hs0 : 0 < s := zero_lt_one.trans hs
  let S_full : Set (ℝ × ℝ) := Set.Ioo (0 : ℝ) 1 ×ˢ Set.Ioi (0 : ℝ)
  let KC : ℝ × ℝ → ℂ := fun p ↦
    (p.1 : ℂ) ^ ((s : ℂ) - 1) * (1 - (p.1 : ℂ)) ^ ((s : ℂ) - 1) *
      (p.2 : ℂ) ^ (2 * (s : ℂ) - 3) * coneKernel r₁ r₂ ε p.1 p.2
  obtain ⟨hC_full, hKC_int⟩ := coneZeta_eq_integral_coneKernel hr₁ hr₂ hε hs
  let S_ioc : Set (ℝ × ℝ) := Set.Ioo (0 : ℝ) 1 ×ˢ Set.Ioc (0 : ℝ) ε⁻¹
  let S_ioi : Set (ℝ × ℝ) := Set.Ioo (0 : ℝ) 1 ×ˢ Set.Ioi ε⁻¹
  have hS_union : S_ioc ∪ S_ioi = S_full := by
    dsimp [S_ioc, S_ioi, S_full]
    rw [← Set.prod_union, Set.Ioc_union_Ioi_eq_Ioi hδ0.le]
  have hS_disj : Disjoint S_ioc S_ioi :=
    Set.disjoint_prod.mpr (Or.inr (Set.Ioc_disjoint_Ioi le_rfl))
  have hS_ioc_sub : S_ioc ⊆ S_full :=
    Set.prod_mono Set.Subset.rfl Set.Ioc_subset_Ioi_self
  have hS_ioi_sub : S_ioi ⊆ S_full :=
    Set.prod_mono Set.Subset.rfl (Set.Ioi_subset_Ioi hδ0.le)
  have hsplit_S : ∫ p in S_full, KC p = (∫ p in S_ioc, KC p) + (∫ p in S_ioi, KC p) := by
    rw [← hS_union, setIntegral_union hS_disj (measurableSet_Ioo.prod measurableSet_Ioi)
      (hKC_int.mono_set hS_ioc_sub) (hKC_int.mono_set hS_ioi_sub)]
  have hcw_cont : ContinuousOn (fun v : ℝ ↦ (coneWeight ε v : ℂ)) (Set.Icc 0 1) := by
    have : (fun v : ℝ ↦ (coneWeight ε v : ℂ)) = fun v : ℝ ↦ ((ε * v + ε⁻¹ * (1 - v) : ℝ) : ℂ) := by
      ext v; rw [coneWeight_def]
    rw [this]; fun_prop
  have hcw_ne : ∀ v ∈ Set.Icc (0 : ℝ) 1, (coneWeight ε v : ℂ) ≠ 0 := fun v hv ↦
    Complex.ofReal_ne_zero.mpr (hδ0.trans_le (coneWeight_mem_Icc hε hv).1).ne'
  have hP_int : ∀ {P : ℝ → ℂ}, ContinuousOn P (Set.Icc 0 1) →
      IntegrableOn (fun v : ℝ ↦ (v : ℂ) ^ ((s : ℂ) - 1) * (1 - (v : ℂ)) ^ ((s : ℂ) - 1) * P v)
        (Set.Ioo 0 1) := fun {P} hP ↦ by
    obtain ⟨M, hM⟩ := isCompact_Icc.exists_bound_of_continuousOn hP
    let M₀ : ℝ := max M 0
    have hmaj : IntegrableOn (fun v : ℝ ↦ M₀ * (v ^ (s - 1) * (1 - v) ^ (s - 1))) (Set.Ioo 0 1) :=
      (integrableOn_Ioo_beta hs0).const_mul M₀
    have hcont : ContinuousOn
        (fun v : ℝ ↦ (v : ℂ) ^ ((s : ℂ) - 1) * (1 - (v : ℂ)) ^ ((s : ℂ) - 1) * P v)
        (Set.Ioo 0 1) :=
      ((continuous_ofReal.continuousOn.cpow continuousOn_const fun _ hv ↦
        Complex.ofReal_mem_slitPlane.2 (Set.mem_Ioo.mp hv).1).mul
        ((continuousOn_const.sub continuous_ofReal.continuousOn).cpow continuousOn_const
          fun v hv ↦ by
            change (1 : ℂ) - (v : ℂ) ∈ slitPlane
            rw [show (1 : ℂ) - (v : ℂ) = ((1 - v : ℝ) : ℂ) by push_cast; rfl]
            exact Complex.ofReal_mem_slitPlane.2 (sub_pos.mpr (Set.mem_Ioo.mp hv).2))).mul
        (hP.mono Set.Ioo_subset_Icc_self)
    refine hmaj.mono' (hcont.aestronglyMeasurable measurableSet_Ioo)
      ((ae_restrict_mem measurableSet_Ioo).mono fun v hv ↦ ?_)
    have h1v0 : 0 < 1 - v := sub_pos.mpr hv.2
    rw [norm_mul, norm_mul, Complex.norm_cpow_eq_rpow_re_of_pos hv.1,
      show (1 : ℂ) - (v : ℂ) = ((1 - v : ℝ) : ℂ) by push_cast; rfl,
      Complex.norm_cpow_eq_rpow_re_of_pos h1v0]
    simp only [Complex.sub_re, Complex.ofReal_re, Complex.one_re]
    have hPv : ‖P v‖ ≤ M₀ := (hM v (Set.Ioo_subset_Icc_self hv)).trans (le_max_left M 0)
    have hvn : 0 ≤ v ^ (s - 1) * (1 - v) ^ (s - 1) :=
      mul_nonneg (Real.rpow_nonneg hv.1.le _) (Real.rpow_nonneg h1v0.le _)
    calc v ^ (s - 1) * (1 - v) ^ (s - 1) * ‖P v‖
      _ ≤ v ^ (s - 1) * (1 - v) ^ (s - 1) * M₀ := mul_le_mul_of_nonneg_left hPv hvn
      _ = M₀ * (v ^ (s - 1) * (1 - v) ^ (s - 1)) := by ring
  have hP0_cont : ContinuousOn (conePoly0 ε) (Set.Icc 0 1) := fun v hv ↦ by
    have : conePoly0 ε = fun w ↦ ((coneWeight ε w : ℂ))⁻¹ := funext (conePoly0_def ε)
    rw [this]; exact (hcw_cont v hv).inv₀ (hcw_ne v hv)
  have hP1_cont : ContinuousOn (conePoly1 r₁ r₂ ε) (Set.Icc 0 1) := by
    have : conePoly1 r₁ r₂ ε = fun w ↦
        -((bernoulliFun 1 r₁ : ℂ) / (coneWeight ε w : ℂ)) - (bernoulliFun 1 r₂ : ℂ) :=
      funext (conePoly1_def r₁ r₂ ε)
    rw [this]; exact ((continuousOn_const.div hcw_cont hcw_ne).neg).sub continuousOn_const
  have hP2_cont : ContinuousOn (conePoly2 r₁ r₂ ε) (Set.Icc 0 1) := by
    have : conePoly2 r₁ r₂ ε = fun w ↦
        (bernoulliFun 2 r₁ : ℂ) / (2 * (coneWeight ε w : ℂ)) +
          (bernoulliFun 1 r₁ : ℂ) * (bernoulliFun 1 r₂ : ℂ) +
          (bernoulliFun 2 r₂ : ℂ) / 2 * (coneWeight ε w : ℂ) :=
      funext (conePoly2_def r₁ r₂ ε)
    rw [this]
    exact ((continuousOn_const.div (continuousOn_const.mul hcw_cont) fun v hv ↦
      mul_ne_zero two_ne_zero (hcw_ne v hv)).add continuousOn_const).add
      (continuousOn_const.mul hcw_cont)
  have hu_int : ∀ (w : ℂ), -1 < w.re →
      IntegrableOn (fun u : ℝ ↦ (u : ℂ) ^ w) (Set.Ioc 0 ε⁻¹) := fun w hw ↦ by
    rw [← intervalIntegrable_iff_integrableOn_Ioc_of_le hδ0.le]
    exact intervalIntegral.intervalIntegrable_cpow' hw
  let fP0 : ℝ → ℂ :=
    fun v ↦ (v : ℂ) ^ ((s : ℂ) - 1) * (1 - (v : ℂ)) ^ ((s : ℂ) - 1) * conePoly0 ε v
  let fP1 : ℝ → ℂ :=
    fun v ↦ (v : ℂ) ^ ((s : ℂ) - 1) * (1 - (v : ℂ)) ^ ((s : ℂ) - 1) * conePoly1 r₁ r₂ ε v
  let fP2 : ℝ → ℂ :=
    fun v ↦ (v : ℂ) ^ ((s : ℂ) - 1) * (1 - (v : ℂ)) ^ ((s : ℂ) - 1) * conePoly2 r₁ r₂ ε v
  let T0 : ℝ × ℝ → ℂ := fun p ↦ fP0 p.1 * (p.2 : ℂ) ^ (2 * (s : ℂ) - 3)
  let T1 : ℝ × ℝ → ℂ := fun p ↦ fP1 p.1 * (p.2 : ℂ) ^ (2 * (s : ℂ) - 2)
  let T2 : ℝ × ℝ → ℂ := fun p ↦ fP2 p.1 * (p.2 : ℂ) ^ (2 * (s : ℂ) - 1)
  have hT0_int : IntegrableOn T0 S_ioc := by
    change Integrable T0 (volume.restrict S_ioc)
    rw [Measure.volume_eq_prod, ← Measure.prod_restrict]
    exact (hP_int hP0_cont).mul_prod (hu_int _ (by simp; linarith))
  have hT1_int : IntegrableOn T1 S_ioc := by
    change Integrable T1 (volume.restrict S_ioc)
    rw [Measure.volume_eq_prod, ← Measure.prod_restrict]
    exact (hP_int hP1_cont).mul_prod (hu_int _ (by simp; linarith))
  have hT2_int : IntegrableOn T2 S_ioc := by
    change Integrable T2 (volume.restrict S_ioc)
    rw [Measure.volume_eq_prod, ← Measure.prod_restrict]
    exact (hP_int hP2_cont).mul_prod (hu_int _ (by simp; linarith))
  let TR : ℝ × ℝ → ℂ := fun p ↦
    (p.1 : ℂ) ^ ((s : ℂ) - 1) * (1 - (p.1 : ℂ)) ^ ((s : ℂ) - 1) *
      (p.2 : ℂ) ^ (2 * (s : ℂ) - 3) * coneRem r₁ r₂ ε p.1 p.2
  have hKC_decomp : ∀ p ∈ S_ioc, KC p = ((T0 p + T1 p) + T2 p) + TR p := fun p hp ↦ by
    have hp2_ne : (p.2 : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hp.2.1.ne'
    have hpow1 : (p.2 : ℂ) ^ (2 * (s : ℂ) - 3) * p.2 = (p.2 : ℂ) ^ (2 * (s : ℂ) - 2) := by
      have hp1 : (p.2 : ℂ) ^ (2 * (s : ℂ) - 3) * (p.2 : ℂ) ^ (1 : ℂ) =
          (p.2 : ℂ) ^ (2 * (s : ℂ) - 2) := by
        rw [← cpow_add _ _ hp2_ne]; congr 1; ring
      simpa using hp1
    have hpow2 : (p.2 : ℂ) ^ (2 * (s : ℂ) - 3) * (p.2 : ℂ) ^ 2 =
        (p.2 : ℂ) ^ (2 * (s : ℂ) - 1) := by
      rw [← cpow_natCast (p.2 : ℂ) 2, ← cpow_add _ _ hp2_ne]; congr 1; push_cast; ring
    dsimp [KC, T0, T1, T2, TR, fP0, fP1, fP2]
    rw [coneRem_def]
    linear_combination
      (p.1 : ℂ) ^ ((s : ℂ) - 1) * (1 - (p.1 : ℂ)) ^ ((s : ℂ) - 1) *
        (conePoly1 r₁ r₂ ε p.1 * hpow1 + conePoly2 r₁ r₂ ε p.1 * hpow2)
  have hKC_ioc_int : IntegrableOn KC S_ioc := hKC_int.mono_set hS_ioc_sub
  have hTR_int : IntegrableOn TR S_ioc := by
    refine (hKC_ioc_int.sub ((hT0_int.add hT1_int).add hT2_int)).congr
      ((ae_restrict_mem (measurableSet_Ioo.prod measurableSet_Ioc)).mono fun p hp ↦ ?_)
    dsimp only [Pi.sub_apply, Pi.add_apply]; rw [hKC_decomp p hp]; ring
  have hSioc_eq : ∫ p in S_ioc, KC p =
      (∫ p in S_ioc, T0 p) + (∫ p in S_ioc, T1 p) + (∫ p in S_ioc, T2 p) +
        ∫ p in S_ioc, TR p := by
    have h12 : IntegrableOn (fun p ↦ T0 p + T1 p) S_ioc := hT0_int.add hT1_int
    have h123 : IntegrableOn (fun p ↦ (T0 p + T1 p) + T2 p) S_ioc := h12.add hT2_int
    rw [setIntegral_congr_fun (measurableSet_Ioo.prod measurableSet_Ioc) hKC_decomp,
      integral_add h123 hTR_int, integral_add h12 hT2_int, integral_add hT0_int hT1_int]
  have hprod_mul : ∀ (f : ℝ → ℂ) (w : ℂ), -1 < w.re →
      ∫ p in S_ioc, f p.1 * (p.2 : ℂ) ^ w =
        (((ε⁻¹ : ℝ) : ℂ) ^ (w + 1) / (w + 1)) * ∫ v in Set.Ioo (0 : ℝ) 1, f v := fun f w hw ↦ by
    change ∫ p, f p.1 * ((fun u : ℝ ↦ (u : ℂ) ^ w) p.2) ∂volume.restrict S_ioc = _
    rw [Measure.volume_eq_prod, ← Measure.prod_restrict,
      integral_prod_mul f (fun u : ℝ ↦ (u : ℂ) ^ w),
      setIntegral_Ioc_cpow hδ0 hw, mul_comm]
  have hT0_val : ∫ p in S_ioc, T0 p =
      (((ε⁻¹ : ℝ) : ℂ) ^ (2 * (s : ℂ) - 2) / (2 * (s : ℂ) - 2)) *
        ∫ v in Set.Ioo (0 : ℝ) 1, fP0 v := by
    simpa [T0, show 2 * (s : ℂ) - 3 + 1 = 2 * (s : ℂ) - 2 by ring] using
      hprod_mul fP0 (2 * (s : ℂ) - 3) (by simp; linarith)
  have hT1_val : ∫ p in S_ioc, T1 p =
      (((ε⁻¹ : ℝ) : ℂ) ^ (2 * (s : ℂ) - 1) / (2 * (s : ℂ) - 1)) *
        ∫ v in Set.Ioo (0 : ℝ) 1, fP1 v := by
    simpa [T1, show 2 * (s : ℂ) - 2 + 1 = 2 * (s : ℂ) - 1 by ring] using
      hprod_mul fP1 (2 * (s : ℂ) - 2) (by simp; linarith)
  have hT2_val : ∫ p in S_ioc, T2 p =
      (((ε⁻¹ : ℝ) : ℂ) ^ (2 * (s : ℂ)) / (2 * (s : ℂ))) *
        ∫ v in Set.Ioo (0 : ℝ) 1, fP2 v := by
    simpa [T2, show 2 * (s : ℂ) - 1 + 1 = 2 * (s : ℂ) by ring] using
      hprod_mul fP2 (2 * (s : ℂ) - 1) (by simp; linarith)
  rw [hsplit_S, hSioc_eq, hT0_val, hT1_val, hT2_val] at hC_full
  have hgam_ne : Complex.Gamma (s : ℂ) ^ 2 ≠ 0 :=
    pow_ne_zero 2 (Complex.Gamma_ne_zero_of_re_pos (by simp; linarith))
  rw [coneMellin_def, ← hC_full, inv_mul_cancel_left₀ hgam_ne]

/-- Agreement of `Shintani.coneZeta r₁ r₂ ε s` and `Shintani.coneMellin r₁ r₂ ε s` on
`{s : ℂ | 1 < s.re}` for `r₁, r₂ ∈ Set.Ioc 0 1` and `1 < ε`. -/
theorem coneZeta_eq_coneMellin {r₁ r₂ ε : ℝ} (hr₁ : r₁ ∈ Set.Ioc (0 : ℝ) 1)
    (hr₂ : r₂ ∈ Set.Ioc (0 : ℝ) 1) (hε : 1 < ε) {s : ℂ} (hs : 1 < s.re) :
    coneZeta r₁ r₂ ε s = coneMellin r₁ r₂ ε s := by
  let U : Set ℂ := {z : ℂ | 1 < z.re}
  have hU_open : IsOpen U := Complex.isOpen_re_gt 1
  have hU_conn : IsPreconnected U := (convex_halfSpace_re_gt 1).isPreconnected
  have hf : AnalyticOnNhd ℂ (coneZeta r₁ r₂ ε) U :=
    (differentiableOn_coneZeta hr₁.1 hr₂.1 hε).analyticOnNhd hU_open
  have hg : AnalyticOnNhd ℂ (coneMellin r₁ r₂ ε) U :=
    ((differentiableOn_coneMellin hr₁ hr₂ hε).mono fun z hz ↦ by
      have hz' : 1 < z.re := hz
      exact ⟨by change 0 < z.re; linarith,
        fun h ↦ by rcases h with rfl | rfl <;> norm_num at hz'⟩).analyticOnNhd hU_open
  have h2_mem : (2 : ℂ) ∈ U := by change (1 : ℝ) < (2 : ℂ).re; norm_num
  have hcl : (2 : ℂ) ∈
      closure ({z : ℂ | coneZeta r₁ r₂ ε z = coneMellin r₁ r₂ ε z} \ {(2 : ℂ)}) := by
    rw [mem_closure_iff_seq_limit]
    refine ⟨fun n : ℕ ↦ ((2 + 1 / ((n : ℝ) + 1) : ℝ) : ℂ), fun n ↦ ⟨?_, ?_⟩, ?_⟩
    · have hgt : (1 : ℝ) < 2 + 1 / ((n : ℝ) + 1) := by
        have : (0 : ℝ) < 1 / ((n : ℝ) + 1) := by positivity
        linarith
      exact coneZeta_eq_coneMellin_ofReal hr₁ hr₂ hε hgt
    · simp only [Set.mem_singleton_iff]
      intro h
      have hre := congrArg Complex.re h
      simp only [Complex.ofReal_re, Complex.re_ofNat] at hre
      have : (0 : ℝ) < 1 / ((n : ℝ) + 1) := by positivity
      linarith
    · have ht : Tendsto (fun n : ℕ ↦ (2 : ℝ) + 1 / ((n : ℝ) + 1)) atTop (𝓝 (2 + 0)) :=
        tendsto_const_nhds.add tendsto_one_div_add_atTop_nhds_zero_nat
      rw [add_zero] at ht
      exact ((Complex.continuous_ofReal.tendsto 2).comp ht).congr fun _ ↦ rfl
  exact hf.eqOn_of_preconnected_of_mem_closure hg hU_conn h2_mem hcl hs

end ConeContinuation

end Shintani
