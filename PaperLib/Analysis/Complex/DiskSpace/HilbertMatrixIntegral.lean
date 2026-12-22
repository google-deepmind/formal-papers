/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The PaperLib contributors
-/
module

public import PaperLib.Analysis.Complex.DiskSpace.HilbertComposition
public import PaperLib.Analysis.Complex.DiskSpace.HilbertMatrix

import PaperLib.Analysis.Complex.AnalyticBesov.Duality
import PaperLib.Analysis.Complex.DiskSpace.BergmanDensity
import PaperLib.Analysis.Complex.DiskSpace.WeightedBergmanDensity
import PaperLib.Analysis.SpecialFunctions.GaussHypergeomSum
import Mathlib.Analysis.Complex.CauchyIntegral
import Mathlib.Analysis.SpecialFunctions.Gamma.Beta
import Mathlib.Analysis.SpecialFunctions.Integrals.Basic
import Mathlib.MeasureTheory.Integral.DominatedConvergence
import TauCeti.Analysis.SpecialFunctions.Beta.Basic
import TauCeti.MeasureTheory.Integral.MinkowskiIntegral

/-!
# Conditional Taylor Series and Integral Representation of the Hilbert Matrix Operator

Establishes two deeper structural properties of the Hilbert matrix operator
`Complex.DiskWeightedBergmanSpace.hilbertMatrixCLM` on `Complex.DiskWeightedBergmanSpace p α`
($1 < \alpha + 2 < p$, $\alpha > -1$):
1. Conditional ordered partial-sum convergence of its Taylor coefficients,
   $$
     \lim_{N \to \infty} \sum_{k=0}^{N-1} \frac{\hat{f}(k)}{n + k + 1}
     = \widehat{\mathcal{H}f}(n)
     \qquad (n \in \mathbb{N}),
   $$
   proved via Cauchy-integral Taylor remainder bounds and Forelli--Rudin estimates (essential since
   absolute summability fails in general for $\alpha > 0$);
2. For $\alpha \ge 0$, the integral decomposition by the weighted composition operators $T_t$
   (`Complex.DiskWeightedBergmanSpace.hilbertWeightedCompCLM`),
   $$
     (\mathcal{H} f)(z) = \int_0^1 (T_t f)(z)\,\mathrm{d}t \qquad (z \in \mathbb{D}),
   $$
   proved by negative-binomial expansion on monomials and $A_\alpha^p(\mathbb{D})$ density,
   together with $L^1((0, 1))$ norm integrability of $t \mapsto \|T_t f\|_{A_\alpha^p}$ and the
   continuous Minkowski upper bound
   $\|\mathcal{H} f\|_{A_\alpha^p} \le \int_0^1 \|T_t f\|_{A_\alpha^p}\,\mathrm{d}t$.

## Main declarations

* `Complex.DiskWeightedBergmanSpace.tendsto_sum_taylorCoeffCLM_div`:
  conditional ordered partial-sum convergence of Taylor coefficients of $\mathcal{H} f$.
* `Complex.DiskWeightedBergmanSpace.hilbertMatrixCLM_apply_eq_integral_hilbertWeightedCompCLM`:
  pointwise integral decomposition $(\mathcal{H} f)(z) = \int_0^1 (T_t f)(z)\,\mathrm{d}t$ on
  $\mathbb{D}$ for $1 < \alpha + 2 < p$.
* `Complex.DiskWeightedBergmanSpace.integrableOn_norm_hilbertWeightedCompCLM`:
  integrability of $t \mapsto \|T_t f\|_{A_\alpha^p}$ on $(0, 1)$ for $\alpha \ge 0$ and
  $\alpha + 2 < p$.
* `Complex.DiskWeightedBergmanSpace.norm_hilbertMatrixCLM_apply_le_integral`:
  Minkowski norm upper bound
  $\|\mathcal{H} f\|_{A_\alpha^p} \le \int_0^1 \|T_t f\|_{A_\alpha^p}\,\mathrm{d}t$ for
  $\alpha \ge 0$ and $1 < \alpha + 2 < p$.

## References

* Guanlong Bao, Liu Tian, Hasi Wulan, *The norm of the Hilbert matrix operator on Bergman
  spaces*, arXiv:2601.13672 (2026) (source licensed under CC BY 4.0).
-/

public section

noncomputable section

open Complex Filter MeasureTheory Metric Set Topology
open scoped ENNReal Real

namespace Complex

namespace DiskWeightedBergmanSpace

private lemma ofReal_mem_ball_of_mem_Ioo {t : ℝ} (ht : t ∈ Ioo (0 : ℝ) 1) :
    (t : ℂ) ∈ ball (0 : ℂ) 1 := by
  rw [mem_ball_zero_iff, Complex.norm_of_nonneg ht.1.le]; exact ht.2

private lemma measurable_coe {p α : ℝ} (f : DiskWeightedBergmanSpace p α) :
    Measurable (f : ℂ → ℂ) := by
  classical
  have hpw : (ball (0 : ℂ) 1).piecewise (f : ℂ → ℂ) 0 = (f : ℂ → ℂ) := funext fun z ↦ by
    by_cases hz : z ∈ ball (0 : ℂ) 1
    · rw [Set.piecewise_eq_of_mem _ _ _ hz]
    · rw [Set.piecewise_eq_of_notMem _ _ _ hz, f.eq_zero_of_notMem hz]; rfl
  rw [← hpw]
  exact f.continuousOn.measurable_piecewise continuous_zero.continuousOn isOpen_ball.measurableSet

private lemma integrableOn_Ioo_one_sub_rpow {c : ℝ} (hc : -1 < c) :
    IntegrableOn (fun t : ℝ ↦ (1 - t) ^ c) (Ioo (0 : ℝ) 1) volume :=
  ((TauCeti.integrableOn_rpow_mul_one_sub_rpow_iff (a := 1) (b := c + 1)).mpr
    ⟨zero_lt_one, by linarith⟩).congr_fun (fun _ _ ↦ by simp) measurableSet_Ioo

private lemma integrableOn_Ioo_rpow {c : ℝ} (hc : -1 < c) :
    IntegrableOn (fun t : ℝ ↦ t ^ c) (Ioo (0 : ℝ) 1) volume :=
  ((TauCeti.integrableOn_rpow_mul_one_sub_rpow_iff (a := c + 1) (b := 1)).mpr
    ⟨by linarith, zero_lt_one⟩).congr_fun (fun _ _ ↦ by simp) measurableSet_Ioo

private lemma norm_one_sub_ofReal_mul_ge {t : ℝ} (ht0 : 0 ≤ t) (z : ℂ) :
    1 - t * ‖z‖ ≤ ‖1 - (t : ℂ) * z‖ := by
  have h := norm_sub_norm_le (1 : ℂ) ((t : ℂ) * z)
  rwa [norm_one, norm_mul, Complex.norm_of_nonneg ht0] at h

private lemma integral_Ioo_ofReal_pow (m : ℕ) :
    ∫ t in Ioo (0 : ℝ) 1, ((t ^ m : ℝ) : ℂ) = 1 / (m + 1 : ℂ) := by
  rw [← MeasureTheory.integral_Ioc_eq_integral_Ioo,
    ← intervalIntegral.integral_of_le zero_le_one, intervalIntegral.integral_ofReal,
    integral_pow, zero_pow (Nat.succ_ne_zero m), one_pow, sub_zero, Complex.ofReal_div]
  push_cast; ring_nf

/-! ### 1. Conditional Ordered Partial-Sum Convergence -/

section ConditionalSeries

private lemma circleAverage_norm_rpow_le {p α : ℝ} [Fact (1 ≤ p)] [Fact (-1 < α)]
    (f : DiskWeightedBergmanSpace p α) {r : ℝ} (hr0 : 0 < r) (hr1 : r < 1) :
    Real.circleAverage (fun z ↦ ‖f z‖ ^ p) 0 r ≤ (α + 1) * (1 - r) ^ (-(α + 1)) * ‖f‖ ^ p := by
  have hα1 : 0 < α + 1 := by linarith [(Fact.out : -1 < α)]
  have h1r : 0 < 1 - r := sub_pos.mpr hr1
  have hint1 : Integrable (fun _ : ℂ ↦ (1 : ℝ)) (weightedDiskAreaMeasure α) := integrable_const 1
  have hwt_int : IntegrableOn (fun ρ : ℝ ↦ 2 * ρ * (1 - ρ ^ 2) ^ α) (Ioo (0 : ℝ) 1) volume :=
    (integrableOn_radial_circleAverage_weighted hint1).congr_fun
      (fun _ _ ↦ by simp only [Real.circleAverage_const, mul_one]) measurableSet_Ioo
  have hsub : ∫ ρ in Ioo r 1, 2 * ρ * (1 - ρ ^ 2) ^ α = (1 - r ^ 2) ^ (α + 1) / (α + 1) := by
    have hIoc : IntegrableOn (fun ρ : ℝ ↦ 2 * ρ * (1 - ρ ^ 2) ^ α) (Ioc (0 : ℝ) 1) volume := by
      rwa [integrableOn_Ioc_iff_integrableOn_Ioo]
    have htot := integral_weightedDiskAreaMeasure_eq_integral_circleAverage_real hint1
    simp only [integral_const, weightedDiskAreaMeasure_real_univ, smul_eq_mul, mul_one, one_div,
      Real.circleAverage_const] at htot
    rw [← MeasureTheory.integral_Ioc_eq_integral_Ioo, ← Ioc_union_Ioc_eq_Ioc hr0.le hr1.le,
      setIntegral_union (Ioc_disjoint_Ioc_of_le le_rfl) measurableSet_Ioc
        (hIoc.mono_set (Ioc_subset_Ioc_right hr1.le)) (hIoc.mono_set (Ioc_subset_Ioc_left hr0.le)),
      MeasureTheory.integral_Ioc_eq_integral_Ioo, MeasureTheory.integral_Ioc_eq_integral_Ioo,
      setIntegral_Ioo_two_mul_r_mul_one_sub_sq_rpow Fact.out hr0 hr1] at htot
    have : (α + 1)⁻¹ - (1 - (1 - r ^ 2) ^ (α + 1)) / (α + 1) =
        (1 - r ^ 2) ^ (α + 1) / (α + 1) := by field_simp [hα1.ne']; ring
    linarith
  have hrad := integrableOn_radial_circleAverage_weighted f.integrable_norm_rpow
  have havg_nn : ∀ r' : ℝ, 0 ≤ Real.circleAverage (fun z ↦ ‖f z‖ ^ p) 0 r' := fun _ ↦ mul_nonneg
    (inv_nonneg.mpr Real.two_pi_pos.le) (intervalIntegral.integral_nonneg Real.two_pi_pos.le
      fun _ _ ↦ Real.rpow_nonneg (norm_nonneg _) _)
  have hmono : Real.circleAverage (fun z ↦ ‖f z‖ ^ p) 0 r * ((1 - r ^ 2) ^ (α + 1) / (α + 1)) ≤
      ‖f‖ ^ p := by
    rw [← hsub, ← integral_const_mul, norm_rpow_eq_integral,
      integral_weightedDiskAreaMeasure_eq_integral_circleAverage_real f.integrable_norm_rpow]
    refine (setIntegral_mono_on ((hwt_int.mono_set (Ioo_subset_Ioo_left hr0.le)).const_mul _)
      (hrad.mono_set (Ioo_subset_Ioo_left hr0.le)) measurableSet_Ioo fun ρ hρ ↦ by
        rw [mul_comm (Real.circleAverage _ 0 r)]
        exact mul_le_mul_of_nonneg_left (DiskBergmanSpace.circleAverage_norm_rpow_mono (p := p)
          f.differentiableOn hr0.le hρ.1.le hρ.2) (mul_nonneg (by linarith [hρ.1])
            (Real.rpow_nonneg (by nlinarith [hρ.1, hρ.2]) _))).trans
      (setIntegral_mono_set hrad ((ae_restrict_mem measurableSet_Ioo).mono fun ρ hρ ↦ mul_nonneg
        (mul_nonneg (by linarith [hρ.1]) (Real.rpow_nonneg (by nlinarith [hρ.1, hρ.2]) _))
        (havg_nn ρ)) (Eventually.of_forall (Ioo_subset_Ioo_left hr0.le)))
  refine (le_of_eq (by
    rw [Real.rpow_neg h1r.le]
    field_simp [hα1.ne', (Real.rpow_pos_of_pos h1r (α + 1)).ne'])).trans
    (((mul_le_mul_of_nonneg_right ((mul_le_mul_of_nonneg_left (div_le_div_of_nonneg_right
      (Real.rpow_le_rpow h1r.le (by nlinarith) hα1.le) hα1.le) (havg_nn r)).trans hmono)
      (by positivity : 0 ≤ (α + 1) * (1 - r) ^ (-(α + 1))))).trans_eq (by ring))

private lemma hilbert_taylor_tail_le {p α : ℝ} [Fact (1 ≤ p)] [Fact (-1 < α)] (hpα : α + 2 < p) :
    ∃ C > 0, ∀ (f : DiskWeightedBergmanSpace p α) (N : ℕ) {t : ℝ}, t ∈ Ioo (0 : ℝ) 1 →
      ‖f (t : ℂ) - ∑ k ∈ Finset.range N, taylorCoeffCLM p α k f * (t : ℂ) ^ k‖ ≤
        C * ‖f‖ * (1 - t) ^ (-((α + 2) / p)) := by
  have hα1 : 0 < α + 1 := by linarith [(Fact.out : -1 < α)]
  have hp : 1 < p := by linarith
  have hp0 : 0 < p := zero_lt_one.trans hp
  let p' : ℝ := p / (p - 1); have hp_conj : p.HolderConjugate p' := .conjExponent hp
  have hp'0 : 0 < p' := zero_lt_one.trans hp_conj.symm.lt
  obtain ⟨C_FR, hC_FR, hFR⟩ := forelliRudin_circle_integral_le hp_conj.symm.lt
  let C : ℝ := (2 * Real.pi) ^ (-(1 / p')) * C_FR ^ (1 / p') * (2 : ℝ) ^ ((α + 2) / p) *
    (α + 1) ^ (1 / p)
  refine ⟨C, by positivity, fun f N t ht ↦ ?_⟩
  have h1t : 0 < 1 - t := sub_pos.mpr ht.2; let r : ℝ := (1 + t) / 2
  have htr : t < r := by dsimp [r]; linarith [ht.2]
  have hr_pos : 0 < r := ht.1.trans htr; have hr1 : r < 1 := by dsimp [r]; linarith [ht.2]
  have hf_cb : DifferentiableOn ℂ (f : ℂ → ℂ) (closedBall (0 : ℂ) r) :=
    f.differentiableOn.mono (closedBall_subset_ball hr1)
  have hf_cont : ContinuousOn (f : ℂ → ℂ) (sphere (0 : ℂ) |r|) := by
    rw [abs_of_pos hr_pos]; exact hf_cb.continuousOn.mono sphere_subset_closedBall
  have hne_sp : ∀ z ∈ sphere (0 : ℂ) |r|, z ≠ 0 ∧ z - (t : ℂ) ≠ 0 := fun z hz ↦ by
    rw [mem_sphere_zero_iff_norm, abs_of_pos hr_pos] at hz
    refine ⟨norm_pos_iff.mp (hz.symm ▸ hr_pos), fun h0 ↦ ?_⟩
    have := congrArg norm (sub_eq_zero.mp h0)
    rw [hz, Complex.norm_of_nonneg ht.1.le] at this; linarith
  let Kn : ℕ → ℂ → ℂ := fun k z ↦ ((t : ℂ) ^ k * (1 / (z - 0) ^ (k + 1))) • f z
  have hci : ∀ k : ℕ, CircleIntegrable (Kn k) 0 r := fun k ↦ ContinuousOn.circleIntegrable' <|
    (continuousOn_const.mul (continuousOn_const.div ((continuousOn_id.sub continuousOn_const).pow
      (k + 1)) fun z hz ↦ pow_ne_zero _ (by dsimp; rw [sub_zero]; exact (hne_sp z hz).1))).smul
      hf_cont
  have hpi : (2 * Real.pi * Complex.I : ℂ) ≠ 0 := mul_ne_zero
    (mul_ne_zero two_ne_zero (Complex.ofReal_ne_zero.mpr Real.pi_ne_zero)) Complex.I_ne_zero
  have hrem : f (t : ℂ) - ∑ k ∈ Finset.range N, taylorCoeffCLM p α k f * (t : ℂ) ^ k =
      (2 * Real.pi * Complex.I : ℂ)⁻¹ • ∮ z in C(0, r),
        (((t : ℂ) / z) ^ N * (z - (t : ℂ))⁻¹) • f z := by
    have hc_cauchy := hf_cb.circleIntegral_sub_inv_smul
      (by rw [mem_ball_zero_iff, Complex.norm_of_nonneg ht.1.le]; exact htr)
    rw [← inv_smul_eq_iff₀ hpi] at hc_cauchy
    have hterm : ∀ k : ℕ, taylorCoeffCLM p α k f * (t : ℂ) ^ k =
        (2 * Real.pi * Complex.I : ℂ)⁻¹ • ∮ z in C(0, r), Kn k z := fun k ↦ by
      rw [show ∮ z in C(0, r), Kn k z =
            (t : ℂ) ^ k • ∮ z in C(0, r), (1 / (z - 0) ^ (k + 1)) • f z from
          (circleIntegral.integral_congr hr_pos.le fun _ _ ↦ by
            dsimp [Kn]; simp only [mul_assoc]).trans (circleIntegral.integral_smul _ _ _ _),
        hf_cb.circleIntegral_one_div_sub_center_pow_smul hr_pos k, taylorCoeffCLM_apply]
      simp only [smul_eq_mul]; field_simp [hpi]
    have hci_m : CircleIntegrable (fun z : ℂ ↦ (z - (t : ℂ))⁻¹ • f z) 0 r :=
      ContinuousOn.circleIntegrable' (((continuousOn_id.sub continuousOn_const).inv₀
        fun z hz ↦ (hne_sp z hz).2).smul hf_cont)
    simp_rw [hterm, ← Finset.smul_sum, ← circleIntegral.integral_fun_sum fun k _ ↦ hci k]
    rw [show (fun z ↦ ∑ k ∈ Finset.range N, Kn k z) = ∑ k ∈ Finset.range N, Kn k by ext z; simp,
      ← hc_cauchy, ← smul_sub, ← circleIntegral.integral_sub hci_m
        (CircleIntegrable.sum _ fun k _ ↦ hci k)]
    refine congrArg ((2 * Real.pi * Complex.I : ℂ)⁻¹ • ·) (circleIntegral.integral_congr hr_pos.le
      fun z hz ↦ ?_)
    have ⟨hz_ne, hzt_ne⟩ := hne_sp z (by rwa [abs_of_pos hr_pos])
    rw [Finset.sum_apply]; simp only [Kn, ← Finset.sum_smul, ← sub_smul]; congr 1
    have hgeom : (∑ k ∈ Finset.range N, (t : ℂ) ^ k * (1 / (z - 0) ^ (k + 1))) * (z - (t : ℂ)) =
        1 - ((t : ℂ) / z) ^ N := by
      calc (∑ k ∈ Finset.range N, (t : ℂ) ^ k * (1 / (z - 0) ^ (k + 1))) * (z - (t : ℂ))
          = (∑ k ∈ Finset.range N, ((t : ℂ) / z) ^ k) * (1 - (t : ℂ) / z) := by
            rw [Finset.sum_mul, Finset.sum_mul]; refine Finset.sum_congr rfl fun k _ ↦ ?_
            rw [sub_zero, one_div, div_pow]; field_simp [hz_ne]; ring
        _ = 1 - ((t : ℂ) / z) ^ N := geom_sum_mul_neg ((t : ℂ) / z) N
    exact mul_right_cancel₀ hzt_ne (by
      rw [sub_mul, inv_mul_cancel₀ hzt_ne, mul_assoc, inv_mul_cancel₀ hzt_ne, mul_one, hgeom]
      ring)
  let q : ℝ := t / r; have hq0 : 0 < q := div_pos ht.1 hr_pos
  have hq1 : q < 1 := (div_lt_one hr_pos).mpr htr
  let gθ : ℝ → ℝ := fun θ ↦ ‖1 - (q : ℂ) * Complex.exp (Complex.I * (θ : ℂ))‖⁻¹
  have hg_pos : ∀ θ : ℝ, 0 < ‖1 - (q : ℂ) * Complex.exp (Complex.I * (θ : ℂ))‖ := fun θ ↦ by
    have h := norm_one_sub_ofReal_mul_ge hq0.le (Complex.exp ((θ : ℂ) * Complex.I))
    rw [Complex.norm_exp_ofReal_mul_I, mul_one, mul_comm (θ : ℂ)] at h; linarith
  have hg_cont : Continuous gθ := ((continuous_const.sub (continuous_const.mul
    (Complex.continuous_exp.comp (continuous_const.mul Complex.continuous_ofReal)))).norm).inv₀
    fun θ ↦ (hg_pos θ).ne'
  have hf_circ : Continuous (fun θ : ℝ ↦ f (circleMap 0 r θ)) :=
    hf_cont.comp_continuous (continuous_circleMap 0 r) (circleMap_mem_sphere' 0 r)
  have hnorm_rem : ‖f (t : ℂ) - ∑ k ∈ Finset.range N, taylorCoeffCLM p α k f * (t : ℂ) ^ k‖ ≤
      (2 * Real.pi)⁻¹ * ∫ θ in Ioc (0 : ℝ) (2 * Real.pi), gθ θ * ‖f (circleMap 0 r θ)‖ := by
    have hθ_pt : ∀ θ : ℝ, ‖deriv (circleMap 0 r) θ •
        ((((t : ℂ) / circleMap 0 r θ) ^ N * (circleMap 0 r θ - (t : ℂ))⁻¹) •
          f (circleMap 0 r θ))‖ ≤ gθ θ * ‖f (circleMap 0 r θ)‖ := fun θ ↦ by
      have hnc : ‖circleMap 0 r θ‖ = r := by rw [norm_circleMap_zero, abs_of_pos hr_pos]
      have hq_pow : ‖((t : ℂ) / circleMap 0 r θ) ^ N‖ ≤ 1 := by
        rw [norm_pow, norm_div, Complex.norm_of_nonneg ht.1.le, hnc]
        exact pow_le_one₀ hq0.le hq1.le
      have hden_eq : ‖circleMap 0 r θ - (t : ℂ)‖ =
          r * ‖1 - (q : ℂ) * Complex.exp (Complex.I * (θ : ℂ))‖ := by
        rw [show circleMap 0 r θ - (t : ℂ) = circleMap 0 r θ * (1 - (t : ℂ) / circleMap 0 r θ) by
            rw [mul_sub, mul_one, mul_div_cancel₀ _ (norm_pos_iff.mp (hnc.symm ▸ hr_pos))],
          norm_mul, hnc]; congr 1; rw [← Complex.norm_conj]; congr 1
        rw [map_sub, map_one, map_div₀, Complex.conj_ofReal, circleMap_zero, map_mul,
          Complex.conj_ofReal, ← Complex.exp_conj, map_mul, Complex.conj_ofReal, Complex.conj_I,
          mul_neg, Complex.exp_neg, div_eq_mul_inv, mul_inv_rev, inv_inv]
        dsimp [q, r]; push_cast; field_simp
      rw [smul_eq_mul, smul_eq_mul, norm_mul, norm_mul, norm_mul, norm_inv, deriv_circleMap,
        norm_mul, Complex.norm_I, mul_one, hnc, hden_eq, mul_inv, mul_comm r⁻¹]
      exact (mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right
        hq_pow (by positivity)) (norm_nonneg _)) hr_pos.le).trans_eq
        (by dsimp [gθ]; field_simp [hr_pos.ne'])
    have hcont_l : Continuous (fun θ : ℝ ↦ ‖deriv (circleMap 0 r) θ • ((((t : ℂ) /
        circleMap 0 r θ) ^ N * (circleMap 0 r θ - (t : ℂ))⁻¹) • f (circleMap 0 r θ))‖) := by
      simp_rw [deriv_circleMap, smul_eq_mul]
      exact (((continuous_circleMap 0 r).mul continuous_const).mul ((((((continuousOn_const.div
        continuousOn_id fun z hz ↦ (hne_sp z hz).1).pow N).mul ((continuousOn_id.sub
        continuousOn_const).inv₀ fun z hz ↦ (hne_sp z hz).2)).comp_continuous
        (continuous_circleMap 0 r) (circleMap_mem_sphere' 0 r)).mul hf_circ))).norm
    rw [hrem, norm_smul, norm_inv, norm_mul, norm_mul, show ‖(2 : ℂ)‖ = 2 by norm_num,
      Complex.norm_of_nonneg Real.pi_pos.le, Complex.norm_I, mul_one, circleIntegral_def_Icc,
      integral_Icc_eq_integral_Ioc]
    exact mul_le_mul_of_nonneg_left ((norm_integral_le_integral_norm _).trans (setIntegral_mono_on
      ((hcont_l.continuousOn.integrableOn_compact isCompact_Icc).mono_set Ioc_subset_Icc_self)
      ((hg_cont.mul hf_circ.norm).continuousOn.integrableOn_compact isCompact_Icc |>.mono_set
        Ioc_subset_Icc_self) measurableSet_Ioc fun θ _ ↦ hθ_pt θ)) (by positivity)
  let ν : Measure ℝ := volume.restrict (Ioc (0 : ℝ) (2 * Real.pi))
  have _ : IsFiniteMeasure ν :=
    ⟨by rw [Measure.restrict_apply_univ, Real.volume_Ioc]; exact ENNReal.ofReal_lt_top⟩
  obtain ⟨Mg, hMg⟩ := (isCompact_Icc (a := 0) (b := 2 * Real.pi)).exists_bound_of_continuousOn
    hg_cont.continuousOn
  obtain ⟨Mf, hMf⟩ := (isCompact_Icc (a := 0) (b := 2 * Real.pi)).exists_bound_of_continuousOn
    hf_circ.norm.continuousOn
  have hhold := MeasureTheory.integral_mul_le_Lp_mul_Lq_of_nonneg (μ := ν) hp_conj.symm
    (Eventually.of_forall fun θ ↦ inv_nonneg.mpr (hg_pos θ).le) (Eventually.of_forall fun _ ↦
      norm_nonneg _)
    (MemLp.of_bound (hg_cont.continuousOn.aestronglyMeasurable measurableSet_Ioc) Mg
      ((ae_restrict_mem measurableSet_Ioc).mono fun θ hθ ↦ hMg θ (Ioc_subset_Icc_self hθ)))
    (MemLp.of_bound (hf_circ.norm.continuousOn.aestronglyMeasurable measurableSet_Ioc) Mf
      ((ae_restrict_mem measurableSet_Ioc).mono fun θ hθ ↦ hMf θ (Ioc_subset_Icc_self hθ)))
  have hFR_rpow : (∫ θ in Ioc (0 : ℝ) (2 * Real.pi), gθ θ ^ p') ^ (1 / p') ≤
      C_FR ^ (1 / p') * ((1 - t) / 2) ^ (-(1 / p)) := by
    have h1q : (1 - t) / 2 ≤ 1 - q := by
      rw [show 1 - q = (1 - t) / (1 + t) by
        dsimp [q, r]; field_simp [(by linarith [ht.1] : 1 + t ≠ 0)]; ring]
      exact div_le_div_of_nonneg_left h1t.le (by linarith [ht.1]) (by linarith [ht.2])
    have hcongr : ∫ θ in Ioc (0 : ℝ) (2 * Real.pi), gθ θ ^ p' = ∫ θ in (0 : ℝ)..(2 * Real.pi),
        ‖1 - (q : ℂ) * Complex.exp (Complex.I * (θ : ℂ))‖ ^ (-p') := by
      rw [intervalIntegral.integral_of_le Real.two_pi_pos.le]
      exact setIntegral_congr_fun measurableSet_Ioc fun θ _ ↦ by
        dsimp [gθ]; rw [← Real.rpow_neg_one, ← Real.rpow_mul (hg_pos θ).le, neg_one_mul]
    have h1 := hcongr ▸ (hFR q ⟨hq0.le, hq1⟩).trans (mul_le_mul_of_nonneg_left
      (Real.rpow_le_rpow_of_nonpos (by positivity) h1q (by linarith [hp_conj.symm.lt])) hC_FR.le)
    have hexp : (1 - p') * (1 / p') = -(1 / p) := by
      have := hp_conj.inv_add_inv_eq_one; field_simp [hp0.ne', hp'0.ne'] at this ⊢; linarith
    refine (Real.rpow_le_rpow (setIntegral_nonneg measurableSet_Ioc fun θ _ ↦
      Real.rpow_nonneg (inv_nonneg.mpr (hg_pos θ).le) _) h1 (by positivity)).trans_eq ?_
    rw [Real.mul_rpow hC_FR.le (Real.rpow_nonneg (by positivity) _),
      ← Real.rpow_mul (by positivity), hexp]
  have hf_rpow : (∫ θ in Ioc (0 : ℝ) (2 * Real.pi), ‖f (circleMap 0 r θ)‖ ^ p) ^ (1 / p) ≤
      (2 * Real.pi * (α + 1)) ^ (1 / p) * ((1 - t) / 2) ^ (-((α + 1) / p)) * ‖f‖ := by
    have hca : ∫ θ in Ioc (0 : ℝ) (2 * Real.pi), ‖f (circleMap 0 r θ)‖ ^ p ≤
        (2 * Real.pi * (α + 1)) * ((1 - t) / 2) ^ (-(α + 1)) * ‖f‖ ^ p := by
      rw [← intervalIntegral.integral_of_le Real.two_pi_pos.le,
        show ∫ θ in (0 : ℝ)..(2 * Real.pi), ‖f (circleMap 0 r θ)‖ ^ p =
          2 * Real.pi * Real.circleAverage (fun z ↦ ‖f z‖ ^ p) 0 r by
          rw [Real.circleAverage_def, smul_eq_mul, mul_inv_cancel_left₀ Real.two_pi_pos.ne']]
      exact (mul_le_mul_of_nonneg_left (circleAverage_norm_rpow_le f hr_pos hr1)
        Real.two_pi_pos.le).trans_eq (by rw [show 1 - r = (1 - t) / 2 by dsimp [r]; ring]; ring)
    refine (Real.rpow_le_rpow (setIntegral_nonneg measurableSet_Ioc fun _ _ ↦
      Real.rpow_nonneg (norm_nonneg _) _) hca (by positivity)).trans_eq ?_
    rw [Real.mul_rpow (by positivity) (Real.rpow_nonneg (norm_nonneg _) _),
      Real.mul_rpow (by positivity) (Real.rpow_nonneg (by positivity) _),
      ← Real.rpow_mul (by positivity), ← Real.rpow_mul (norm_nonneg _),
      mul_one_div_cancel hp0.ne', Real.rpow_one]; ring_nf
  have hprod_eq : (2 * Real.pi)⁻¹ * (C_FR ^ (1 / p') * ((1 - t) / 2) ^ (-(1 / p)) *
      ((2 * Real.pi * (α + 1)) ^ (1 / p) * ((1 - t) / 2) ^ (-((α + 1) / p)) * ‖f‖)) =
      C * ‖f‖ * (1 - t) ^ (-((α + 2) / p)) := by
    have h2pi : (2 * Real.pi)⁻¹ * (2 * Real.pi) ^ (1 / p) = (2 * Real.pi) ^ (-(1 / p')) := by
      rw [← Real.rpow_neg_one, ← Real.rpow_add Real.two_pi_pos]
      have := hp_conj.inv_add_inv_eq_one; congr 1; rw [one_div, one_div]; linarith
    calc (2 * Real.pi)⁻¹ * (C_FR ^ (1 / p') * ((1 - t) / 2) ^ (-(1 / p)) *
          ((2 * Real.pi * (α + 1)) ^ (1 / p) * ((1 - t) / 2) ^ (-((α + 1) / p)) * ‖f‖))
        = ((2 * Real.pi)⁻¹ * (2 * Real.pi) ^ (1 / p)) * C_FR ^ (1 / p') * (α + 1) ^ (1 / p) *
            (((1 - t) / 2) ^ (-(1 / p)) * ((1 - t) / 2) ^ (-((α + 1) / p))) * ‖f‖ := by
          rw [Real.mul_rpow Real.two_pi_pos.le hα1.le]; ring
      _ = C * ‖f‖ * (1 - t) ^ (-((α + 2) / p)) := by
          rw [h2pi, ← Real.rpow_add (by positivity),
            show -(1 / p) + -((α + 1) / p) = -((α + 2) / p) by ring,
            Real.div_rpow h1t.le zero_le_two, Real.rpow_neg zero_le_two, div_inv_eq_mul]
          dsimp [C]; ring
  exact hnorm_rem.trans ((mul_le_mul_of_nonneg_left hhold
    (inv_nonneg.mpr Real.two_pi_pos.le)).trans ((mul_le_mul_of_nonneg_left (mul_le_mul hFR_rpow
      hf_rpow (Real.rpow_nonneg (setIntegral_nonneg measurableSet_Ioc fun _ _ ↦
        Real.rpow_nonneg (norm_nonneg _) _) _) (by positivity))
      (inv_nonneg.mpr Real.two_pi_pos.le)).trans_eq hprod_eq))

/-- Conditional ordered partial-sum convergence for the Hilbert matrix on `A_α^p(𝔻)` when
`1 < α + 2 < p`:
`∑_{k=0}^{N-1} taylorCoeffCLM p α k f / (n + k + 1) → hilbertMatrixCoeff f n` as `N → ∞`.
Absolute summability fails in general for `α > 0`, so ordered partial sums are essential. -/
theorem tendsto_sum_taylorCoeffCLM_div {p α : ℝ} [Fact (1 ≤ p)] [Fact (-1 < α)]
    (hpα : α + 2 < p) (f : DiskWeightedBergmanSpace p α) (n : ℕ) :
    Tendsto (fun N : ℕ ↦ ∑ k ∈ Finset.range N, taylorCoeffCLM p α k f / (n + k + 1 : ℂ))
      atTop (𝓝 (hilbertMatrixCoeff f n)) := by
  have hp0 : 0 < p := lt_of_lt_of_le zero_lt_one (Fact.out : 1 ≤ p)
  let S : ℕ → ℝ → ℂ := fun N t ↦ ∑ k ∈ Finset.range N, taylorCoeffCLM p α k f * (t : ℂ) ^ k
  have hsum_int : ∀ N : ℕ, ∑ k ∈ Finset.range N, taylorCoeffCLM p α k f / (n + k + 1 : ℂ) =
      ∫ t in Ioo (0 : ℝ) 1, (t : ℂ) ^ n * S N t := fun N ↦ by
    rw [show (fun t : ℝ ↦ (t : ℂ) ^ n * S N t) = fun t : ℝ ↦
        ∑ k ∈ Finset.range N, (t : ℂ) ^ n * (taylorCoeffCLM p α k f * (t : ℂ) ^ k) from
      funext fun _ ↦ Finset.mul_sum _ _ _]
    rw [integral_finsetSum (Finset.range N) (f := fun k (t : ℝ) ↦
        (t : ℂ) ^ n * (taylorCoeffCLM p α k f * (t : ℂ) ^ k)) fun k _ ↦
      (((Complex.continuous_ofReal.continuousOn.pow n).mul (continuousOn_const.mul
        (Complex.continuous_ofReal.continuousOn.pow k))).integrableOn_compact
        isCompact_Icc).mono_set Ioo_subset_Icc_self]
    refine Finset.sum_congr rfl fun k _ ↦ ?_
    rw [show ∫ t in Ioo (0 : ℝ) 1, (t : ℂ) ^ n * (taylorCoeffCLM p α k f * (t : ℂ) ^ k) =
          taylorCoeffCLM p α k f * ∫ t in Ioo (0 : ℝ) 1, ((t ^ (n + k) : ℝ) : ℂ) by
        rw [← integral_const_mul]; exact setIntegral_congr_fun measurableSet_Ioo fun t _ ↦ by
          rw [Complex.ofReal_pow, pow_add]; ring, integral_Ioo_ofReal_pow (n + k)]
    push_cast; rw [div_eq_mul_inv]; ring_nf
  obtain ⟨C, _, htail⟩ := hilbert_taylor_tail_le (p := p) (α := α) hpα
  simp_rw [hsum_int]; rw [hilbertMatrixCoeff_apply]
  refine tendsto_integral_of_dominated_convergence (fun t ↦ ‖f (t : ℂ)‖ + C * ‖f‖ *
      (1 - t) ^ (-((α + 2) / p)))
    (fun N ↦ ((Complex.continuous_ofReal.pow n).mul (continuous_finsetSum _ fun k _ ↦
      continuous_const.mul (Complex.continuous_ofReal.pow k))).continuousOn.aestronglyMeasurable
      measurableSet_Ioo)
    ((integrableOn_Ioo_of_add_two_lt hpα f).norm.add ((integrableOn_Ioo_one_sub_rpow
      (by linarith [(div_lt_one hp0).mpr hpα] : -1 < -((α + 2) / p))).const_mul (C * ‖f‖)))
    (fun N ↦ (ae_restrict_mem measurableSet_Ioo).mono fun t ht ↦ ?_)
    ((ae_restrict_mem measurableSet_Ioo).mono fun t ht ↦ tendsto_const_nhds.mul
      (f.hasSum_taylorCoeffCLM_mul_pow (ofReal_mem_ball_of_mem_Ioo ht)).tendsto_sum_nat)
  have htn : ‖(t : ℂ) ^ n‖ ≤ 1 := by
    rw [norm_pow, Complex.norm_of_nonneg ht.1.le]; exact pow_le_one₀ ht.1.le ht.2.le
  rw [norm_mul]; exact (mul_le_mul htn (((norm_sub_le _ _).trans' (by rw [sub_sub_cancel])).trans
    (add_le_add_right (htail f N ht) _)) (norm_nonneg _) zero_le_one).trans_eq (one_mul _)

end ConditionalSeries

/-! ### 2. Integral Representation by $T_t$ and Minkowski Norm Bound -/

section IntegralRepresentation

private lemma hilbertWeightedCompFun_norm_le {p α : ℝ} [Fact (1 ≤ p)] [Fact (-1 < α)]
    (f : DiskWeightedBergmanSpace p α) {z : ℂ} (hz : z ∈ ball (0 : ℂ) 1)
    {t : ℝ} (ht0 : 0 < t) (ht1 : t < 1) :
    ‖hilbertWeightedCompFun t f z‖ ≤
      ((α + 1) ^ (1 / p) * (1 - ‖z‖)⁻¹ * ((1 - ‖z‖) ^ 2 / 4) ^ (-((α + 2) / p))) * ‖f‖ *
        (1 - t) ^ (-((α + 2) / p)) := by
  have hα : -1 < α := Fact.out; have hp0 : 0 < p := lt_of_lt_of_le zero_lt_one Fact.out
  have h1z : 0 < 1 - ‖z‖ := sub_pos.mpr (mem_ball_zero_iff.mp hz)
  have h1t : 0 < 1 - t := sub_pos.mpr ht1; let d : ℝ := ‖1 - ((1 - t : ℝ) : ℂ) * z‖
  have hd_lb : 1 - (1 - t) * ‖z‖ ≤ d := by
    have h := norm_sub_norm_le (1 : ℂ) (((1 - t : ℝ) : ℂ) * z)
    rwa [norm_one, norm_mul, Complex.norm_of_nonneg h1t.le] at h
  have h1z_d : 1 - ‖z‖ ≤ d := by nlinarith [norm_nonneg z]
  have hd_pos : 0 < d := h1z.trans_le h1z_d
  have hdt : t < d := by nlinarith [hd_lb, norm_nonneg z, mem_ball_zero_iff.mp hz, ht1]
  have hd_ub : d ≤ 2 := (norm_sub_le _ _).trans (by
    rw [norm_one, norm_mul, Complex.norm_of_nonneg h1t.le]
    nlinarith [norm_nonneg z, mem_ball_zero_iff.mp hz])
  have h1φ_lb : (1 - ‖z‖) ^ 2 / 4 * (1 - t) ≤ 1 - ‖hilbertSymbol t z‖ ^ 2 := by
    rw [hilbertSymbol_apply, norm_div, Complex.norm_of_nonneg ht0.le, div_pow,
      one_sub_div (sq_pos_of_pos hd_pos).ne']
    have hnum := mul_le_mul (by nlinarith [hd_lb] : (1 - t) * (1 - ‖z‖) ≤ d - t)
      (by linarith : 1 - ‖z‖ ≤ d + t) h1z.le (by nlinarith [hd_lb, ht0])
    exact (by nlinarith [hnum] : (1 - ‖z‖) ^ 2 / 4 * (1 - t) ≤ (d ^ 2 - t ^ 2) / 4).trans
      (div_le_div_of_nonneg_left (by nlinarith [hdt]) (sq_pos_of_pos hd_pos) (by nlinarith))
  have hexp_np : -((α + 2) / p) ≤ 0 := neg_nonpos.mpr (div_nonneg (by linarith) hp0.le)
  have hrpow := (Real.rpow_le_rpow_of_nonpos (by positivity) h1φ_lb hexp_np).trans_eq
    (Real.mul_rpow (by positivity) h1t.le)
  have hw_le : ‖hilbertWeight t z‖ ≤ (1 - ‖z‖)⁻¹ := by
    rw [hilbertWeight_apply, norm_inv]; exact inv_anti₀ h1z h1z_d
  rw [hilbertWeightedCompFun_apply, norm_mul]
  exact (mul_le_mul hw_le (f.norm_eval_le (mapsTo_ball_hilbertSymbol ht0 ht1 hz))
    (norm_nonneg _) (inv_nonneg.mpr h1z.le)).trans ((mul_le_mul_of_nonneg_left
      (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hrpow (Real.rpow_nonneg
        (by linarith) _)) (norm_nonneg _)) (inv_nonneg.mpr h1z.le)).trans_eq (by ring))

private lemma integrableOn_hilbertWeightedCompFun {p α : ℝ} [Fact (1 ≤ p)] [Fact (-1 < α)]
    (hpα : α + 2 < p) (f : DiskWeightedBergmanSpace p α) {z : ℂ} (hz : z ∈ ball (0 : ℂ) 1) :
    IntegrableOn (fun t : ℝ ↦ hilbertWeightedCompFun t f z) (Ioo (0 : ℝ) 1) volume := by
  have hp0 : 0 < p := lt_of_lt_of_le zero_lt_one Fact.out
  have hden : Continuous (fun t : ℝ ↦ 1 - ((1 - t : ℝ) : ℂ) * z) := continuous_const.sub
    ((Complex.continuous_ofReal.comp (continuous_const.sub continuous_id)).mul continuous_const)
  have hcont : ContinuousOn (fun t : ℝ ↦ hilbertWeightedCompFun t f z) (Ioo (0 : ℝ) 1) := by
    simp only [hilbertWeightedCompFun_apply, hilbertWeight_apply, hilbertSymbol_apply]
    exact (hden.continuousOn.inv₀ fun t (ht : t ∈ Ioo 0 1) ↦
        one_sub_mul_hilbertSymbol_ne_zero ht.1 ht.2 hz).mul (f.continuousOn.comp
      (Complex.continuous_ofReal.continuousOn.div hden.continuousOn fun t (ht : t ∈ Ioo 0 1) ↦
        one_sub_mul_hilbertSymbol_ne_zero ht.1 ht.2 hz) fun t (ht : t ∈ Ioo 0 1) ↦ by
        rw [← hilbertSymbol_apply]; exact mapsTo_ball_hilbertSymbol ht.1 ht.2 hz)
  refine ((integrableOn_Ioo_one_sub_rpow (by linarith [(div_lt_one hp0).mpr hpα] :
    -1 < -((α + 2) / p))).const_mul _).mono' (hcont.aestronglyMeasurable measurableSet_Ioo)
    ((ae_restrict_mem measurableSet_Ioo).mono fun t ht ↦
      hilbertWeightedCompFun_norm_le f hz ht.1 ht.2)

private lemma hilbertMatrixFun_monomial_eq_integral {p α : ℝ} [Fact (1 ≤ p)] [Fact (-1 < α)]
    (hpα : α + 2 < p) (m : ℕ) {z : ℂ} (hz : z ∈ ball (0 : ℂ) 1) :
    hilbertMatrixFun (monomial p α m) z =
      ∫ t in Ioo (0 : ℝ) 1, hilbertWeightedCompFun t (monomial p α m) z := by
  have hz_lt : ‖z‖ < 1 := mem_ball_zero_iff.mp hz
  let a : ℝ := ((m + 1 : ℕ) : ℝ); have ha : 0 < a := by positivity
  let c : ℕ → ℝ := fun n ↦ Real.Gamma (a + n) / (Real.Gamma a * (Nat.factorial n : ℝ))
  let G : ℕ → ℝ → ℂ := fun n t ↦ ((t ^ m * (1 - t) ^ n * c n : ℝ) : ℂ) * z ^ n
  have hG_int : ∀ n : ℕ, Integrable (G n) (volume.restrict (Ioo (0 : ℝ) 1)) := fun n ↦
    (((Complex.continuous_ofReal.comp (((continuous_id.pow m).mul ((continuous_const.sub
      continuous_id).pow n)).mul continuous_const)).mul continuous_const
      ).continuousOn.integrableOn_compact isCompact_Icc).mono_set Ioo_subset_Icc_self
  have hc_pos : ∀ n : ℕ, 0 ≤ c n := fun n ↦ div_nonneg (Real.Gamma_pos_of_pos
    (add_pos_of_pos_of_nonneg ha (Nat.cast_nonneg n))).le (by positivity)
  have hc_eval : ∀ n : ℕ, c n * ∫ t in Ioo (0 : ℝ) 1, t ^ m * (1 - t) ^ n = (m + n + 1 : ℝ)⁻¹ :=
    fun n ↦ by
      have hint : ∫ t in Ioo (0 : ℝ) 1, t ^ m * (1 - t) ^ n =
          Real.Gamma a * Real.Gamma ((n + 1 : ℕ) : ℝ) / Real.Gamma (a + ((n + 1 : ℕ) : ℝ)) :=
        (setIntegral_congr_fun measurableSet_Ioo fun _ _ ↦ by
          rw [show a - 1 = (m : ℝ) by dsimp [a]; push_cast; ring,
            show ((n + 1 : ℕ) : ℝ) - 1 = (n : ℝ) by push_cast; ring,
            Real.rpow_natCast, Real.rpow_natCast]).trans
          (Real.betaIntegral_eq_gamma_div ha (by positivity : 0 < ((n + 1 : ℕ) : ℝ)))
      rw [hint]; dsimp [c]
      rw [show a + ((n + 1 : ℕ) : ℝ) = ((m + n + 1 : ℕ) : ℝ) + 1 by dsimp [a]; push_cast; ring,
        show a + (n : ℝ) = ((m + n : ℕ) : ℝ) + 1 by dsimp [a]; push_cast; ring,
        show a = (m : ℝ) + 1 by dsimp [a]; push_cast; ring,
        show ((n + 1 : ℕ) : ℝ) = (n : ℝ) + 1 by push_cast; ring,
        Real.Gamma_nat_eq_factorial, Real.Gamma_nat_eq_factorial, Real.Gamma_nat_eq_factorial,
        Real.Gamma_nat_eq_factorial, Nat.factorial_succ (m + n)]
      push_cast; field_simp [Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero m),
        Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero n),
        Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero (m + n)),
        (by positivity : (m : ℝ) + n + 1 ≠ 0)]
  have hG_int_eq : ∀ n : ℕ,
      ∫ t in Ioo (0 : ℝ) 1, G n t = hilbertMatrixCoeff (monomial p α m) n * z ^ n := fun n ↦ by
    rw [show (fun t : ℝ ↦ G n t) = fun t ↦ (c n * (t ^ m * (1 - t) ^ n)) • z ^ n from
        funext fun t ↦ by dsimp [G]; congr 2; ring, integral_smul_const, integral_const_mul,
      Complex.real_smul, hc_eval n, hilbertMatrixCoeff_monomial]; push_cast; rw [one_div]; ring
  have hG_norm_sum : Summable (fun n : ℕ ↦ ∫ t in Ioo (0 : ℝ) 1, ‖G n t‖) := by
    refine Summable.of_nonneg_of_le (fun _ ↦ integral_nonneg fun _ ↦ norm_nonneg _) (fun n ↦ ?_)
      (summable_geometric_of_lt_one (norm_nonneg z) hz_lt)
    rw [show ∫ t in Ioo (0 : ℝ) 1, ‖G n t‖ =
        (c n * ∫ t in Ioo (0 : ℝ) 1, t ^ m * (1 - t) ^ n) * ‖z‖ ^ n by
      rw [← integral_const_mul, ← integral_mul_const]
      refine setIntegral_congr_fun measurableSet_Ioo fun t ht ↦ ?_
      dsimp [G]; rw [norm_mul, norm_pow, Complex.norm_of_nonneg (mul_nonneg (mul_nonneg
        (pow_nonneg ht.1.le m) (pow_nonneg (sub_pos.mpr ht.2).le n)) (hc_pos n))]; ring, hc_eval n]
    exact mul_le_of_le_one_left (pow_nonneg (norm_nonneg z) n)
      (inv_le_one_of_one_le₀ (by linarith : (1 : ℝ) ≤ m + n + 1))
  have hswap := MeasureTheory.hasSum_integral_of_summable_integral_norm hG_int hG_norm_sum
  have hpt : ∀ t ∈ Ioo (0 : ℝ) 1, (∑' n : ℕ, G n t) =
      hilbertWeightedCompFun t (monomial p α m) z := fun t ht ↦ by
    have hw_lt : ‖((1 - t : ℝ) : ℂ) * z‖ < 1 := by
      rw [norm_mul, Complex.norm_of_nonneg (sub_pos.mpr ht.2).le]
      nlinarith [ht.1, ht.2, norm_nonneg z]
    have hrhs : (t : ℂ) ^ m * (1 - ((1 - t : ℝ) : ℂ) * z) ^ (-(a : ℂ)) =
        hilbertWeightedCompFun t (monomial p α m) z := by
      rw [show (-(a : ℂ)) = -(((m + 1 : ℕ) : ℂ)) from congrArg Neg.neg (Complex.ofReal_natCast _),
        Complex.cpow_neg, Complex.cpow_natCast, hilbertWeightedCompFun_apply,
        monomial_apply_of_mem p α m (mapsTo_ball_hilbertSymbol ht.1 ht.2 hz),
        hilbertWeight_apply, hilbertSymbol_apply, div_pow, pow_succ, mul_inv]
      field_simp [one_sub_mul_hilbertSymbol_ne_zero ht.1 ht.2 hz]
    exact (hrhs ▸ ((Complex.hasSum_negBinom ha hw_lt).mul_left ((t : ℂ) ^ m)).congr_fun
      fun n ↦ by dsimp [G, c]; push_cast; rw [mul_pow]; ring).tsum_eq
  rw [show (fun n ↦ ∫ t in Ioo (0 : ℝ) 1, G n t) =
      fun n ↦ hilbertMatrixCoeff (monomial p α m) n * z ^ n from funext hG_int_eq,
    setIntegral_congr_fun measurableSet_Ioo hpt] at hswap
  exact (hasSum_hilbertMatrixCoeff_mul_pow hpα (monomial p α m) hz).unique hswap

/-- Integral representation of the Hilbert matrix operator by the weighted composition family `T_t`
for `1 < α + 2 < p` and `z ∈ ball (0 : ℂ) 1`. -/
theorem hilbertMatrixCLM_apply_eq_integral_hilbertWeightedCompCLM {p α : ℝ} [Fact (1 ≤ p)]
    [Fact (-1 < α)] (hα2 : 1 < α + 2) (hpα : α + 2 < p) (f : DiskWeightedBergmanSpace p α)
    {z : ℂ} (hz : z ∈ ball (0 : ℂ) 1) :
    hilbertMatrixCLM p α hα2 hpα f z = ∫ t in Ioo (0 : ℝ) 1, hilbertWeightedCompFun t f z := by
  have hp0 : 0 < p := lt_of_lt_of_le zero_lt_one Fact.out
  let K : ℝ := (α + 1) ^ (1 / p) * (1 - ‖z‖)⁻¹ * ((1 - ‖z‖) ^ 2 / 4) ^ (-((α + 2) / p))
  have hint_w : IntegrableOn (fun t : ℝ ↦ (1 - t) ^ (-((α + 2) / p))) (Ioo (0 : ℝ) 1) volume :=
    integrableOn_Ioo_one_sub_rpow (by linarith [(div_lt_one hp0).mpr hpα])
  let L₁ := (evalCLM p α z hz).comp (hilbertMatrixCLM p α hα2 hpα)
  let L₂ : DiskWeightedBergmanSpace p α →L[ℂ] ℂ := LinearMap.mkContinuous
    { toFun := fun g ↦ ∫ t in Ioo (0 : ℝ) 1, hilbertWeightedCompFun t g z
      map_add' := fun g₁ g₂ ↦ by
        rw [← integral_add (integrableOn_hilbertWeightedCompFun hpα g₁ hz)
          (integrableOn_hilbertWeightedCompFun hpα g₂ hz)]
        exact setIntegral_congr_fun measurableSet_Ioo fun _ _ ↦ by
          simp [hilbertWeightedCompFun_apply, mul_add]
      map_smul' := fun c g ↦ by
        simp only [RingHom.id_apply, smul_eq_mul]; rw [← integral_const_mul]
        exact setIntegral_congr_fun measurableSet_Ioo fun _ _ ↦ by
          rw [hilbertWeightedCompFun_apply, smul_apply, hilbertWeightedCompFun_apply]; ring }
    (K * ∫ t in Ioo (0 : ℝ) 1, (1 - t) ^ (-((α + 2) / p))) fun g ↦ by
      dsimp only [LinearMap.coe_mk, AddHom.coe_mk]
      exact (norm_integral_le_integral_norm _).trans ((setIntegral_mono_on
        (integrableOn_hilbertWeightedCompFun hpα g hz).norm (hint_w.const_mul (K * ‖g‖))
        measurableSet_Ioo fun t ht ↦ hilbertWeightedCompFun_norm_le g hz ht.1 ht.2).trans_eq
        (by rw [integral_const_mul]; ring))
  have h_eqOn : Set.EqOn L₁ L₂ (Submodule.span ℂ (Set.range (monomial p α))) := fun g hg ↦ by
    induction hg using Submodule.span_induction with
    | mem _ hm =>
      obtain ⟨m, rfl⟩ := hm; dsimp [L₁, L₂, evalCLM_apply]
      rw [hilbertMatrixCLM_apply_of_mem hα2 hpα _ hz]
      exact hilbertMatrixFun_monomial_eq_integral hpα m hz
    | zero => simp
    | add _ _ _ _ h1 h2 => simp [h1, h2]
    | smul _ _ _ h1 => simp [h1]
  exact closure_minimal h_eqOn (isClosed_eq L₁.continuous L₂.continuous)
    ((dense_span_monomial (p := p) (α := α)).closure_eq.symm ▸ mem_univ f)

private lemma measurable_hilbertWeightedCompFun_enorm {p α : ℝ} (f : DiskWeightedBergmanSpace p α) :
    Measurable (fun q : ℝ × ℂ ↦ ‖hilbertWeightedCompFun q.1 f q.2‖ₑ) := by
  have hden : Measurable (fun q : ℝ × ℂ ↦ 1 - ((1 - q.1 : ℝ) : ℂ) * q.2) :=
    (continuous_const.sub ((Complex.continuous_ofReal.comp
      (continuous_const.sub continuous_fst)).mul continuous_snd)).measurable
  simp only [hilbertWeightedCompFun_apply, hilbertWeight_apply, hilbertSymbol_apply]
  exact continuous_eNorm.measurable.comp (hden.inv.mul ((measurable_coe f).comp
    ((Complex.continuous_ofReal.comp continuous_fst).measurable.div hden)))

private lemma enorm_hilbertWeightedCompCLM_eq {p α : ℝ} [Fact (1 ≤ p)] [Fact (-1 < α)]
    {t : ℝ} (ht0 : 0 < t) (ht1 : t < 1) (f : DiskWeightedBergmanSpace p α) :
    ENNReal.ofReal ‖hilbertWeightedCompCLM p α ht0 ht1 f‖ =
      (∫⁻ z : ℂ, ‖hilbertWeightedCompFun t f z‖ₑ ^ p ∂weightedDiskAreaMeasure α) ^ (1 / p) := by
  have hp0 : 0 < p := lt_of_lt_of_le zero_lt_one Fact.out
  have h_ae : (hilbertWeightedCompCLM p α ht0 ht1 f : ℂ → ℂ) =ᵐ[weightedDiskAreaMeasure α]
      fun z ↦ hilbertWeightedCompFun t f z := (ae_mem_ball_weightedDiskAreaMeasure α).mono
    fun z hz ↦ (hilbertWeightedCompCLM_apply_of_mem p α ht0 ht1 f hz).trans
      (hilbertWeightedCompFun_apply t f z).symm
  rw [norm_eq_eLpNorm,
    ENNReal.ofReal_toReal (hilbertWeightedCompCLM p α ht0 ht1 f).memLp.eLpNorm_ne_top,
    eLpNorm_congr_ae h_ae, eLpNorm_eq_lintegral_rpow_eNorm_toReal
      (ENNReal.ofReal_pos.mpr hp0).ne' ENNReal.ofReal_ne_top
      (aestronglyMeasurable_weightedDiskAreaMeasure_of_continuousOn
        (differentiableOn_hilbertWeightedCompFun ht0 ht1 f.differentiableOn).continuousOn),
    ENNReal.toReal_ofReal hp0.le]

private lemma integrableOn_annulus_norm_rpow {q a b : ℝ} (ha : 0 < a) :
    IntegrableOn (fun w : ℂ ↦ ‖w‖ ^ q) {w : ℂ | a < ‖w‖ ∧ ‖w‖ < b} diskAreaMeasure := by
  refine (integrableOn_const (C := max (a ^ q) (b ^ q))).mono'
    (continuous_norm.measurable.pow_const q).aestronglyMeasurable.restrict
    ((ae_restrict_mem ((measurableSet_lt measurable_const continuous_norm.measurable).inter
      (measurableSet_lt continuous_norm.measurable measurable_const))).mono fun w hw ↦ ?_)
  rw [Real.norm_eq_abs, abs_of_nonneg (Real.rpow_nonneg (norm_nonneg w) _)]
  exact (le_or_gt 0 q).elim
    (fun hq ↦ (Real.rpow_le_rpow (norm_nonneg w) hw.2.le hq).trans (le_max_right _ _))
    (fun hq ↦ (Real.rpow_le_rpow_of_nonpos ha hw.1.le hq.le).trans (le_max_left _ _))

private lemma radial_annulus_rpow_integral {q a b : ℝ} (ha : 0 < a) (hb : b ≤ 1) :
    ∫ w in {w : ℂ | a < ‖w‖ ∧ ‖w‖ < b}, ‖w‖ ^ q ∂diskAreaMeasure =
      2 * ∫ r in Ioo a b, r ^ (q + 1) := by
  let S : Set ℂ := {w : ℂ | a < ‖w‖ ∧ ‖w‖ < b}
  have hS_m : MeasurableSet S :=
    (measurableSet_lt measurable_const continuous_norm.measurable).inter
      (measurableSet_lt continuous_norm.measurable measurable_const)
  have hca : ∀ r ∈ Ioo (0 : ℝ) 1, 2 * r * Real.circleAverage (S.indicator (fun w ↦ ‖w‖ ^ q)) 0 r =
      (Ioo a b).indicator (fun r ↦ 2 * r ^ (q + 1)) r := fun r hr ↦ by
    have hconst : ∀ {c : ℝ}, (∀ θ : ℝ, S.indicator (fun w ↦ ‖w‖ ^ q) (circleMap 0 r θ) = c) →
        Real.circleAverage (S.indicator (fun w ↦ ‖w‖ ^ q)) 0 r = c := fun hc ↦ by
      rw [Real.circleAverage_def]; simp_rw [hc, intervalIntegral.integral_const, sub_zero,
        smul_eq_mul, inv_mul_cancel_left₀ Real.two_pi_pos.ne']
    by_cases hri : r ∈ Ioo a b
    · rw [indicator_of_mem hri, hconst fun θ ↦ by
          have hn : ‖circleMap 0 r θ‖ = r := by rw [norm_circleMap_zero, abs_of_pos hr.1]
          rw [indicator_of_mem (show circleMap 0 r θ ∈ S by dsimp [S]; rw [hn]; exact hri), hn],
        mul_assoc, Real.rpow_add hr.1, Real.rpow_one, mul_comm (r ^ q) r]
    · rw [indicator_of_notMem hri, hconst fun θ ↦ by
          have hn : ‖circleMap 0 r θ‖ = r := by rw [norm_circleMap_zero, abs_of_pos hr.1]
          rw [indicator_of_notMem (show circleMap 0 r θ ∉ S by dsimp [S]; rw [hn]; exact hri)],
        mul_zero]
  rw [← integral_indicator hS_m, integral_diskAreaMeasure_eq_integral_circleAverage_real
      ((integrable_indicator_iff hS_m).mpr (integrableOn_annulus_norm_rpow ha)),
    setIntegral_congr_fun measurableSet_Ioo hca, setIntegral_indicator measurableSet_Ioo,
    inter_eq_right.mpr (Ioo_subset_Ioo ha.le hb), ← integral_const_mul]

private lemma exists_integral_Ioo_rpow_sub_one_le (α p : ℝ) (hα : -1 < α) (hpα : α + 2 < p) :
    ∃ K ≥ 0, ∃ δ : ℝ, -1 < δ / p ∧ ∀ {t : ℝ}, t ∈ Ioo (0 : ℝ) (1 / 2) →
      t ^ (α + 2 - p) * ∫ r in Ioo (t / 2) (1 / 2), r ^ (p - 3 - 2 * α) ≤ K * t ^ δ := by
  have hp0 : 0 < p := by linarith
  let e : ℝ := p - 2 - 2 * α; simp_rw [show p - 3 - 2 * α = e - 1 by dsimp [e]; ring]
  have heval_ne : ∀ t ∈ Ioo (0 : ℝ) (1 / 2), e ≠ 0 →
      ∫ r in Ioo (t / 2) (1 / 2), r ^ (e - 1) =
        ((1 / 2 : ℝ) ^ e - (t / 2) ^ e) / e := fun t ht he ↦ by
    have hnot0 : (0 : ℝ) ∉ Set.uIcc (t / 2) (1 / 2) := by
      rw [Set.uIcc_of_le (by linarith [ht.2] : t / 2 ≤ 1 / 2)]; intro h0; linarith [h0.1, ht.1]
    rw [← MeasureTheory.integral_Ioc_eq_integral_Ioo,
      ← intervalIntegral.integral_of_le (by linarith [ht.2] : t / 2 ≤ 1 / 2),
      integral_rpow (Or.inr ⟨fun h ↦ he (by linarith), hnot0⟩), show e - 1 + 1 = e by ring]
  rcases lt_trichotomy e 0 with he_neg | he_zero | he_pos
  · refine ⟨(2 : ℝ) ^ (-e) / (-e), div_nonneg (Real.rpow_nonneg zero_le_two _) (by linarith),
        -α, by rw [neg_div, neg_lt_neg_iff]; exact (div_lt_one hp0).mpr (by linarith),
        fun {t} ht ↦ ?_⟩
    have heval : ∫ r in Ioo (t / 2) (1 / 2), r ^ (e - 1) ≤ ((2 : ℝ) ^ (-e) / (-e)) * t ^ e := by
      rw [heval_ne t ht he_neg.ne, show ((1 / 2 : ℝ) ^ e - (t / 2) ^ e) / e =
        ((t / 2) ^ e - (1 / 2 : ℝ) ^ e) / (-e) by field_simp [he_neg.ne]; ring]
      exact (div_le_div_of_nonneg_right (sub_le_self _ (by positivity)) (by linarith)).trans_eq
        (by rw [Real.div_rpow ht.1.le zero_le_two, Real.rpow_neg zero_le_two]; ring)
    exact (mul_le_mul_of_nonneg_left heval (Real.rpow_nonneg ht.1.le _)).trans_eq
      (by rw [mul_left_comm, ← Real.rpow_add ht.1, show α + 2 - p + e = -α by dsimp [e]; ring])
  · refine ⟨2, zero_le_two, α + 2 - p - 1 / 2, by rw [lt_div_iff₀ hp0]; linarith, fun {t} ht ↦ ?_⟩
    have heval : ∫ r in Ioo (t / 2) (1 / 2), r ^ (e - 1) ≤ 2 * t ^ (-1 / 2 : ℝ) := by
      rw [he_zero, zero_sub, ← MeasureTheory.integral_Ioc_eq_integral_Ioo,
        ← intervalIntegral.integral_of_le (by linarith [ht.2] : t / 2 ≤ 1 / 2),
        intervalIntegral.integral_congr (fun r _ ↦ Real.rpow_neg_one r :
          EqOn (fun r : ℝ ↦ r ^ (-1 : ℝ)) Inv.inv _),
        integral_inv_of_pos (by linarith [ht.1]) (by norm_num),
        show (1 / 2 : ℝ) / (t / 2) = t⁻¹ by field_simp [ht.1.ne'],
        show Real.log t⁻¹ = 2 * Real.log (t ^ (-1 / 2 : ℝ)) by
          rw [← Real.log_rpow (Real.rpow_pos_of_pos ht.1 _) 2, ← Real.rpow_mul ht.1.le,
            show (-1 / 2 : ℝ) * 2 = -1 by norm_num, Real.rpow_neg_one]]
      exact mul_le_mul_of_nonneg_left
        ((Real.log_le_sub_one_of_pos (Real.rpow_pos_of_pos ht.1 _)).trans (by linarith)) zero_le_two
    exact (mul_le_mul_of_nonneg_left heval (Real.rpow_nonneg ht.1.le _)).trans_eq
      (by rw [mul_left_comm, ← Real.rpow_add ht.1]; congr 2; ring)
  · refine ⟨(1 / 2 : ℝ) ^ e / e, div_nonneg (Real.rpow_nonneg (by norm_num) _) he_pos.le,
        α + 2 - p, by rw [lt_div_iff₀ hp0]; linarith, fun {t} ht ↦ ?_⟩
    have heval : ∫ r in Ioo (t / 2) (1 / 2), r ^ (e - 1) ≤ (1 / 2 : ℝ) ^ e / e :=
      (heval_ne t ht he_pos.ne').trans_le (div_le_div_of_nonneg_right
        (sub_le_self _ (Real.rpow_nonneg (by linarith [ht.1]) _)) he_pos.le)
    exact (mul_le_mul_of_nonneg_left heval (Real.rpow_nonneg ht.1.le _)).trans_eq (mul_comm _ _)

private lemma norm_hilbertWeightedCompCLM_small_t_le {p α : ℝ} [Fact (1 ≤ p)] [Fact (-1 < α)]
    (hα0 : 0 ≤ α) (hpα : α + 2 < p) (f : DiskWeightedBergmanSpace p α) :
    ∃ C₁ ≥ 0, ∃ C₂ ≥ 0, ∃ γ : ℝ, -1 < γ ∧ ∀ {t : ℝ} (ht : t ∈ Ioo (0 : ℝ) (1 / 2)),
      ‖hilbertWeightedCompCLM p α ht.1 (ht.2.trans (by norm_num)) f‖ ≤
        C₁ * t ^ ((α + 2) / p - 1) + C₂ * t ^ γ := by
  have hp : 1 ≤ p := Fact.out; have hp0 : 0 < p := zero_lt_one.trans_le hp
  obtain ⟨Mf, hMf_nn, hMf⟩ := exists_norm_eval_le_on_compact (p := p) (α := α)
    (isCompact_closedBall (0 : ℂ) (1 / 2)) (closedBall_subset_ball (by norm_num))
  let M₁ : ℝ := max 1 ((1 / 2 : ℝ) ^ (p - 4 - 2 * α))
  let P₁ : ℝ := (2 : ℝ) ^ (α + 2) * M₁ * ‖f‖ ^ p
  have hP₁ : 0 ≤ P₁ := mul_nonneg (mul_nonneg (by positivity)
    (le_trans zero_le_one (le_max_left _ _))) (Real.rpow_nonneg (norm_nonneg f) p)
  obtain ⟨K, _, δ, hγ_gt, hK⟩ := exists_integral_Ioo_rpow_sub_one_le α p Fact.out hpα
  let P₂ : ℝ := (2 : ℝ) ^ (α + 2) * (Mf * ‖f‖) ^ p * 2 * K; have hP₂ : 0 ≤ P₂ := by positivity
  refine ⟨(2 : ℝ) ^ (1 / p) * P₁ ^ (1 / p), by positivity, (2 : ℝ) ^ (1 / p) * P₂ ^ (1 / p),
      by positivity, δ / p, hγ_gt, fun {t} ht ↦ ?_⟩
  have ht0 : 0 < t := ht.1; have ht1 : t < 1 := ht.2.trans (by norm_num)
  let A : Set ℂ := {w ∈ ball (0 : ℂ) 1 | t / (2 - t) < ‖w‖}
  let S₁ : Set ℂ := {w ∈ ball (0 : ℂ) 1 | 1 / 2 ≤ ‖w‖}
  let S₂ : Set ℂ := {w ∈ ball (0 : ℂ) 1 | t / (2 - t) < ‖w‖ ∧ ‖w‖ < 1 / 2}
  let G : ℂ → ℝ := fun w ↦
    (1 - ‖w‖ ^ 2 - (1 - ‖w‖) ^ 2 / (1 - t)) ^ α * ‖f w‖ ^ p * ‖w‖ ^ (p - 4 - 2 * α)
  have hG_int : IntegrableOn G A diskAreaMeasure :=
    integrableOn_hilbertAnnulus_norm_rpow hα0 ht0 ht1 f
  have hS1_sub : S₁ ⊆ A := fun w hw ↦ ⟨hw.1, ((div_lt_iff₀ (by linarith [ht.2])).mpr
    (by linarith [ht.2] : t < 1 / 2 * (2 - t))).trans_le hw.2⟩
  have hS2_sub : S₂ ⊆ A := fun w hw ↦ ⟨hw.1, hw.2.1⟩
  have hS2_m : MeasurableSet S₂ := isOpen_ball.measurableSet.inter
    ((measurableSet_lt measurable_const continuous_norm.measurable).inter
      (measurableSet_lt continuous_norm.measurable measurable_const))
  have hS1_m : MeasurableSet S₁ :=
    isOpen_ball.measurableSet.inter (measurableSet_le measurable_const continuous_norm.measurable)
  have hsplit_int : ∫ w in A, G w ∂diskAreaMeasure =
      (∫ w in S₁, G w ∂diskAreaMeasure) + ∫ w in S₂, G w ∂diskAreaMeasure := by
    rw [show A = S₁ ∪ S₂ from Set.ext fun w ↦ ⟨fun ⟨h1, h2⟩ ↦ (le_or_gt (1 / 2) ‖w‖).elim
      (fun h ↦ Or.inl ⟨h1, h⟩) (fun h ↦ Or.inr ⟨h1, h2, h⟩),
      fun h ↦ h.elim (fun hw ↦ hS1_sub hw) (fun hw ↦ hS2_sub hw)⟩]
    exact setIntegral_union (Set.disjoint_left.mpr fun _ h1 h2 ↦ not_le_of_gt h2.2.2 h1.2)
      hS2_m (hG_int.mono_set hS1_sub) (hG_int.mono_set hS2_sub)
  have hS1_le : ∫ w in S₁, G w ∂diskAreaMeasure ≤ M₁ * ‖f‖ ^ p := by
    have hf_d : Integrable (fun w ↦ ‖f w‖ ^ p * (1 - ‖w‖ ^ 2) ^ α) diskAreaMeasure :=
      (integrable_weightedDiskAreaMeasure_iff.mp f.integrable_norm_rpow).congr
        (ae_mem_ball_diskAreaMeasure.mono fun w _ ↦ by simp [smul_eq_mul, mul_comm])
    refine ((setIntegral_mono_on (hG_int.mono_set hS1_sub) (hf_d.const_mul M₁).integrableOn hS1_m
      fun w hw ↦ ?_).trans_eq (integral_const_mul _ _)).trans ((mul_le_mul_of_nonneg_left
      (setIntegral_le_integral hf_d (ae_mem_ball_diskAreaMeasure.mono fun w hw ↦ mul_nonneg
        (by positivity) (Real.rpow_nonneg
          (by nlinarith [norm_nonneg w, mem_ball_zero_iff.mp hw]) _)))
      (le_trans zero_le_one (le_max_left _ _))).trans_eq
      (by rw [← f.norm_rpow_eq_integral_diskAreaMeasure]))
    have h1w2 : 0 ≤ 1 - ‖w‖ ^ 2 := by nlinarith [norm_nonneg w, mem_ball_zero_iff.mp hw.1]
    have hrad := Real.rpow_le_rpow (radial_hilbertMajorant_pos ht1 (hS1_sub hw).2
      (mem_ball_zero_iff.mp hw.1)).le
      (sub_le_self _ (div_nonneg (sq_nonneg _) (sub_pos.mpr ht1).le)) hα0
    have hw_le : ‖w‖ ^ (p - 4 - 2 * α) ≤ M₁ := (le_or_gt (p - 4 - 2 * α) 0).elim
      (fun h ↦ (Real.rpow_le_rpow_of_nonpos (by norm_num) hw.2 h).trans (le_max_right _ _))
      (fun h ↦ (Real.rpow_le_one (norm_nonneg w) (mem_ball_zero_iff.mp hw.1).le h.le).trans
        (le_max_left _ _))
    dsimp [G]; exact (mul_le_mul (mul_le_mul_of_nonneg_right hrad (by positivity)) hw_le
      (by positivity) (mul_nonneg (Real.rpow_nonneg h1w2 _) (by positivity))).trans_eq (by ring)
  let S₂' : Set ℂ := {w : ℂ | t / 2 < ‖w‖ ∧ ‖w‖ < 1 / 2}
  have hS2_le : ∫ w in S₂, G w ∂diskAreaMeasure ≤
      (Mf * ‖f‖) ^ p * (2 * ∫ r in Ioo (t / 2) (1 / 2), r ^ (p - 3 - 2 * α)) := by
    have hsub' : S₂ ⊆ S₂' := fun w hw ↦
      ⟨(div_lt_div_of_pos_left ht0 (by linarith [ht.2]) (by linarith [ht.2])).trans hw.2.1, hw.2.2⟩
    have hrad_int : IntegrableOn (fun w : ℂ ↦ ‖w‖ ^ (p - 4 - 2 * α)) S₂' diskAreaMeasure :=
      integrableOn_annulus_norm_rpow (by positivity)
    refine (((setIntegral_mono_on (hG_int.mono_set hS2_sub) ((hrad_int.mono_set hsub').const_mul _)
      hS2_m fun w hw ↦ by
        have hrad1 : (1 - ‖w‖ ^ 2 - (1 - ‖w‖) ^ 2 / (1 - t)) ^ α ≤ 1 := Real.rpow_le_one
          (radial_hilbertMajorant_pos ht1 hw.2.1 (mem_ball_zero_iff.mp hw.1)).le
          ((sub_le_self _ (div_nonneg (sq_nonneg _) (sub_pos.mpr ht1).le)).trans
            (sub_le_self _ (sq_nonneg _))) hα0
        have hfw : ‖f w‖ ^ p ≤ (Mf * ‖f‖) ^ p := Real.rpow_le_rpow (norm_nonneg _)
          (hMf f w (mem_closedBall_zero_iff.mpr hw.2.2.le)) hp0.le
        dsimp [G]; exact (mul_le_mul_of_nonneg_right (mul_le_mul hrad1 hfw (by positivity)
          zero_le_one) (Real.rpow_nonneg (norm_nonneg w) _)).trans_eq (by rw [one_mul])).trans_eq
      (integral_const_mul _ _)).trans (mul_le_mul_of_nonneg_left (setIntegral_mono_set hrad_int
        (ae_of_all _ fun w ↦ Real.rpow_nonneg (norm_nonneg w) _) (Eventually.of_forall hsub'))
        (Real.rpow_nonneg (mul_nonneg hMf_nn (norm_nonneg _)) _))).trans_eq (by
      rw [radial_annulus_rpow_integral (by positivity) (by norm_num),
        show (p - 4 - 2 * α) + 1 = p - 3 - 2 * α by ring])
  have hpref : t ^ (α + 2 - p) / (1 - t) ^ (α + 2) ≤ (2 : ℝ) ^ (α + 2) * t ^ (α + 2 - p) := by
    rw [div_eq_mul_inv, mul_comm, show (2 : ℝ) ^ (α + 2) = ((1 / 2 : ℝ) ^ (α + 2))⁻¹ by
      rw [one_div, Real.inv_rpow zero_le_two, inv_inv]]
    exact mul_le_mul_of_nonneg_right (inv_anti₀ (by positivity) (Real.rpow_le_rpow (by norm_num)
      (by linarith [ht.2]) (by linarith [(Fact.out : -1 < α)]))) (by positivity)
  have hpow_p :
      ‖hilbertWeightedCompCLM p α ht0 ht1 f‖ ^ p ≤ P₁ * t ^ ((α + 2) - p) + P₂ * t ^ δ :=
    ((norm_rpow_hilbertWeightedCompCLM_le_of_nonneg hα0 ht0 ht1 f).trans (mul_le_mul hpref
      (hsplit_int ▸ add_le_add hS1_le hS2_le) (setIntegral_nonneg (isOpen_ball.inter (isOpen_lt
        continuous_const continuous_norm)).measurableSet fun w hw ↦ mul_nonneg (mul_nonneg
          (Real.rpow_nonneg (radial_hilbertMajorant_pos ht1 hw.2
            (mem_ball_zero_iff.mp hw.1)).le _) (by positivity)) (by positivity))
      (by positivity))).trans ((le_of_eq (by dsimp [P₁]; ring)).trans (add_le_add le_rfl
      ((mul_le_mul_of_nonneg_left (hK ht) (by positivity :
        0 ≤ (2 : ℝ) ^ (α + 2) * (Mf * ‖f‖) ^ p * 2)).trans_eq (by dsimp [P₂]; ring))))
  let u : ℝ := P₁ * t ^ ((α + 2) - p); let v : ℝ := P₂ * t ^ δ
  have hu : 0 ≤ u := mul_nonneg hP₁ (Real.rpow_nonneg ht0.le _)
  have hv : 0 ≤ v := mul_nonneg hP₂ (Real.rpow_nonneg ht0.le _)
  have huv_max : (u + v) ^ (1 / p) ≤ (2 : ℝ) ^ (1 / p) * (u ^ (1 / p) + v ^ (1 / p)) :=
    ((Real.rpow_le_rpow (add_nonneg hu hv) (by linarith [le_max_left u v, le_max_right u v] :
      u + v ≤ 2 * max u v) (by positivity)).trans_eq (Real.mul_rpow zero_le_two
        (le_max_of_le_left hu))).trans (mul_le_mul_of_nonneg_left ((le_total u v).elim
      (fun h ↦ by rw [max_eq_right h]; exact le_add_of_nonneg_left (Real.rpow_nonneg hu _))
      (fun h ↦ by rw [max_eq_left h]; exact le_add_of_nonneg_right (Real.rpow_nonneg hv _)))
      (by positivity))
  refine (show ‖hilbertWeightedCompCLM p α ht0 ht1 f‖ =
      (‖hilbertWeightedCompCLM p α ht0 ht1 f‖ ^ p) ^ (1 / p) by
    rw [← Real.rpow_mul (norm_nonneg _), mul_one_div_cancel hp0.ne', Real.rpow_one]).trans_le
    ((Real.rpow_le_rpow (by positivity) hpow_p (by positivity)).trans (huv_max.trans_eq ?_))
  dsimp [u, v]; rw [Real.mul_rpow hP₁ (Real.rpow_nonneg ht0.le _),
    Real.mul_rpow hP₂ (Real.rpow_nonneg ht0.le _), ← Real.rpow_mul ht0.le, ← Real.rpow_mul ht0.le,
    show ((α + 2) - p) * (1 / p) = (α + 2) / p - 1 by field_simp [hp0.ne'], mul_one_div]; ring

/-- Integrability of `t ↦ ‖hilbertWeightedCompCLM p α ht.1 ht.2 f‖` on `Ioo 0 1` when
`0 ≤ α` and `α + 2 < p`. -/
theorem integrableOn_norm_hilbertWeightedCompCLM {p α : ℝ} [Fact (1 ≤ p)] [Fact (-1 < α)]
    (hα0 : 0 ≤ α) (hpα : α + 2 < p) (f : DiskWeightedBergmanSpace p α) :
    IntegrableOn
      (fun t : ℝ ↦ if ht : 0 < t ∧ t < 1 then ‖hilbertWeightedCompCLM p α ht.1 ht.2 f‖ else 0)
      (Ioo (0 : ℝ) 1) volume := by
  have hα : -1 < α := Fact.out; have hp0 : 0 < p := lt_of_lt_of_le zero_lt_one Fact.out
  let φ : ℝ → ℝ := fun t ↦
    if ht : 0 < t ∧ t < 1 then ‖hilbertWeightedCompCLM p α ht.1 ht.2 f‖ else 0
  have hφ_ite : ∀ {t : ℝ} (ht0 : 0 < t) (ht1 : t < 1),
      φ t = ‖hilbertWeightedCompCLM p α ht0 ht1 f‖ := fun ht0 ht1 ↦ by
    dsimp [φ]; split_ifs with h <;> [rfl; exact absurd ⟨ht0, ht1⟩ h]
  have hφ_meas : AEStronglyMeasurable φ (volume.restrict (Ioo 0 1)) := by
    refine (((Measurable.lintegral_prod_right' (ν := weightedDiskAreaMeasure α)
      ((measurable_hilbertWeightedCompFun_enorm f).pow_const p)).pow_const (1 / p)).ennreal_toReal
      |>.aestronglyMeasurable).congr ((ae_restrict_mem measurableSet_Ioo).mono fun t ht ↦ ?_)
    dsimp only; rw [hφ_ite ht.1 ht.2, ← enorm_hilbertWeightedCompCLM_eq ht.1 ht.2 f,
      ENNReal.toReal_ofReal (norm_nonneg _)]
  have hint_hi : IntegrableOn φ (Ioo (1 / 2) 1) volume := by
    refine (((integrableOn_Ioo_one_sub_rpow (c := -((α + 2) / p))
        (by linarith [(div_lt_one hp0).mpr hpα])).mono_set
        (Ioo_subset_Ioo_left (by norm_num))).const_mul (2 * (2 : ℝ) ^ ((α + 2) / p) * ‖f‖)).mono'
      (hφ_meas.mono_measure (Measure.restrict_mono (Ioo_subset_Ioo_left (by norm_num)) le_rfl))
      ((ae_restrict_mem measurableSet_Ioo).mono fun t ht ↦ ?_)
    have ht0 : 0 < t := lt_trans (by norm_num) ht.1; have h1t : 0 < 1 - t := sub_pos.mpr ht.2
    rw [hφ_ite ht0 ht.2, Real.norm_eq_abs, abs_of_nonneg (norm_nonneg _)]
    have h1 : t⁻¹ ≤ 2 := by rw [inv_le_comm₀ ht0 (by norm_num)]; linarith [ht.1]
    have hα2_nn : 0 ≤ (α + 2) / p := div_nonneg (by linarith) hp0.le
    have h2 : ((1 + t) / (1 - t)) ^ ((α + 2) / p) ≤
        (2 : ℝ) ^ ((α + 2) / p) * (1 - t) ^ (-((α + 2) / p)) := by
      have hdiv : (1 + t) / (1 - t) ≤ 2 * (1 - t)⁻¹ := by
        rw [div_eq_mul_inv]; exact mul_le_mul_of_nonneg_right (by linarith) (inv_nonneg.mpr h1t.le)
      have hr := Real.rpow_le_rpow (div_nonneg (by linarith) h1t.le) hdiv hα2_nn
      rwa [Real.mul_rpow zero_le_two (inv_nonneg.mpr h1t.le), ← Real.rpow_neg_one,
        ← Real.rpow_mul h1t.le, neg_one_mul] at hr
    exact ((hilbertWeightedCompCLM p α ht0 ht.2).le_opNorm f).trans
      ((mul_le_mul_of_nonneg_right (norm_hilbertWeightedCompCLM_le p α ht0 ht.2)
        (norm_nonneg _)).trans ((mul_le_mul_of_nonneg_right (mul_le_mul h1 h2 (by positivity)
          zero_le_two) (norm_nonneg _)).trans_eq (by ring)))
  have hint_lo : IntegrableOn φ (Ioo (0 : ℝ) (1 / 2)) volume := by
    obtain ⟨C₁, _, C₂, _, γ, hγ, hsm⟩ := norm_hilbertWeightedCompCLM_small_t_le hα0 hpα f
    have hγ₀ : -1 < (α + 2) / p - 1 := by linarith [div_pos (by linarith : 0 < α + 2) hp0]
    refine ((((integrableOn_Ioo_rpow hγ₀).mono_set (Ioo_subset_Ioo_right
        (by norm_num))).const_mul C₁).add (((integrableOn_Ioo_rpow hγ).mono_set
        (Ioo_subset_Ioo_right (by norm_num))).const_mul C₂)).mono'
      (hφ_meas.mono_measure (Measure.restrict_mono (Ioo_subset_Ioo_right (by norm_num)) le_rfl))
      ((ae_restrict_mem measurableSet_Ioo).mono fun t ht ↦ ?_)
    rw [hφ_ite ht.1 (ht.2.trans (by norm_num)), Real.norm_eq_abs, abs_of_nonneg (norm_nonneg _)]
    exact hsm ht
  rw [← integrableOn_Ioc_iff_integrableOn_Ioo,
    ← Ioc_union_Ioc_eq_Ioc (by norm_num : (0 : ℝ) ≤ 1 / 2) (by norm_num : (1 / 2 : ℝ) ≤ 1)]
  exact ((integrableOn_Ioc_iff_integrableOn_Ioo).mpr hint_lo).union
    ((integrableOn_Ioc_iff_integrableOn_Ioo).mpr hint_hi)

/-- Minkowski integral norm upper bound for `hilbertMatrixCLM` when `0 ≤ α` and `1 < α + 2 < p`. -/
theorem norm_hilbertMatrixCLM_apply_le_integral {p α : ℝ} [Fact (1 ≤ p)] [Fact (-1 < α)]
    (hα0 : 0 ≤ α) (hα2 : 1 < α + 2) (hpα : α + 2 < p) (f : DiskWeightedBergmanSpace p α) :
    ‖hilbertMatrixCLM p α hα2 hpα f‖ ≤
      ∫ t in Ioo (0 : ℝ) 1,
        if ht : 0 < t ∧ t < 1 then ‖hilbertWeightedCompCLM p α ht.1 ht.2 f‖ else 0 := by
  have hp : 1 ≤ p := Fact.out; have hp0 : 0 < p := zero_lt_one.trans_le hp
  let μ : Measure ℂ := weightedDiskAreaMeasure α
  let ν : Measure ℝ := volume.restrict (Ioo 0 1)
  have _ : IsFiniteMeasure ν :=
    ⟨by rw [Measure.restrict_apply_univ, Real.volume_Ioo]; exact ENNReal.ofReal_lt_top⟩
  let F : ℂ → ℝ → ℝ≥0∞ := fun z t ↦ ‖hilbertWeightedCompFun t f z‖ₑ
  have hF_meas : AEMeasurable (Function.uncurry F) (μ.prod ν) :=
    ((measurable_hilbertWeightedCompFun_enorm f).comp measurable_swap).aemeasurable
  have hLHS : ENNReal.ofReal ‖hilbertMatrixCLM p α hα2 hpα f‖ ≤
      (∫⁻ z : ℂ, (∫⁻ t : ℝ, F z t ∂ν) ^ p ∂μ) ^ (1 / p) := by
    have h_ae : (hilbertMatrixCLM p α hα2 hpα f : ℂ → ℂ) =ᵐ[μ] hilbertMatrixFun f :=
      (ae_mem_ball_weightedDiskAreaMeasure α).mono fun z hz ↦
        hilbertMatrixCLM_apply_of_mem hα2 hpα f hz
    rw [norm_eq_eLpNorm,
      ENNReal.ofReal_toReal (hilbertMatrixCLM p α hα2 hpα f).memLp.eLpNorm_ne_top,
      eLpNorm_congr_ae h_ae, eLpNorm_eq_lintegral_rpow_eNorm_toReal
        (ENNReal.ofReal_pos.mpr hp0).ne' ENNReal.ofReal_ne_top
        (aestronglyMeasurable_weightedDiskAreaMeasure_of_continuousOn
          (differentiableOn_hilbertMatrixFun hpα f).continuousOn), ENNReal.toReal_ofReal hp0.le]
    refine ENNReal.rpow_le_rpow (lintegral_mono_ae ((ae_mem_ball_weightedDiskAreaMeasure α).mono
      fun z hz ↦ ENNReal.rpow_le_rpow ?_ hp0.le)) (by positivity)
    rw [← hilbertMatrixCLM_apply_of_mem hα2 hpα f hz,
      hilbertMatrixCLM_apply_eq_integral_hilbertWeightedCompCLM hα2 hpα f hz]
    exact eNorm_integral_le_lintegral_eNorm _
  have hRHS : ∫⁻ t : ℝ, (∫⁻ z : ℂ, F z t ^ p ∂μ) ^ (1 / p) ∂ν =
      ENNReal.ofReal (∫ t in Ioo (0 : ℝ) 1,
        if ht : 0 < t ∧ t < 1 then ‖hilbertWeightedCompCLM p α ht.1 ht.2 f‖ else 0) := by
    rw [ofReal_integral_eq_lintegral_ofReal (integrableOn_norm_hilbertWeightedCompCLM hα0 hpα f)
      ((ae_restrict_mem measurableSet_Ioo).mono fun t _ ↦ by
        dsimp only; split_ifs <;> first | exact norm_nonneg _ | exact le_rfl)]
    refine setLIntegral_congr_fun measurableSet_Ioo fun t ht ↦ ?_
    rw [show (if ht' : 0 < t ∧ t < 1 then ‖hilbertWeightedCompCLM p α ht'.1 ht'.2 f‖ else 0) =
        ‖hilbertWeightedCompCLM p α ht.1 ht.2 f‖ by
      split_ifs with h <;> [rfl; exact absurd ⟨ht.1, ht.2⟩ h],
      ← enorm_hilbertWeightedCompCLM_eq ht.1 ht.2 f]
  exact (ENNReal.ofReal_le_ofReal_iff (setIntegral_nonneg measurableSet_Ioo fun t _ ↦ by
    split_ifs <;> first | exact norm_nonneg _ | exact le_rfl)).mp
    (hLHS.trans ((TauCeti.lintegral_Lp_lintegral_le (μ := μ) (ν := ν) hF_meas hp).trans_eq hRHS))

end IntegralRepresentation

end DiskWeightedBergmanSpace

end Complex
