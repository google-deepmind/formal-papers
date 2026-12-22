module

public import PaperLib.Analysis.Sobolev.PeriodicEuclideanBox
public import PaperLib.Analysis.Sobolev.PeriodicIteratedDerivative
public import Mathlib.Analysis.Calculus.ContDiff.Defs
public import Mathlib.Analysis.InnerProductSpace.PiL2

import PaperLib.Analysis.Sobolev.CubeMorrey
import PaperLib.Analysis.Sobolev.PeriodicLadyzhenskaya
import PaperLib.Analysis.Sobolev.PeriodicLogConvexity
import Mathlib.Analysis.Calculus.ContDiff.Basic
import Mathlib.Analysis.Calculus.ContDiff.Operations
import Mathlib.Analysis.Calculus.FDeriv.Add
import Mathlib.Analysis.Calculus.FDeriv.Comp
import Mathlib.Analysis.SpecialFunctions.Pow.Real
import Mathlib.MeasureTheory.Constructions.Pi
import Mathlib.MeasureTheory.Integral.Bochner.Basic
import Mathlib.MeasureTheory.Integral.Bochner.Set
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
import Mathlib.MeasureTheory.Integral.Prod

/-!
# Planar Periodic Agmon, Supercritical `H²`–`L⁴`, and Higher-Order `L^{2m}` Interpolation

This module establishes planar periodic Agmon `L^∞`–`L²`–`H²` inequalities
(`exists_unitSupNorm_le_h2_l2`, `exists_unitSupNorm_le_h2_l2_of_zeroMean`), supercritical
`L^∞`–`L⁴`–`H²` and `m`-uniform `L^{2m}`–`L⁴`–`H²` interpolation inequalities
(`exists_unitSupNorm_le_h2_l4`, `exists_unitSupNorm_le_h2_l4_of_zeroMean`,
`exists_unitLpNorm_two_mul_le_h2_l4_of_zeroMean`, `exists_unitLpNorm_two_mul_le_h2_l4`), and
subcritical higher-order `L^{2m}` Sobolev derivative interpolation
(`exists_unitLpNorm_iteratedGradHSNorm_le_of_zeroMean`) on `unitPeriodicBox 2`.

## Main declarations

* `PeriodicBox.exists_unitSupNorm_le_h2_l2`, `PeriodicBox.exists_unitSupNorm_le_h2_l2_of_zeroMean`.
* `PeriodicBox.exists_unitSupNorm_le_h2_l4`, `PeriodicBox.exists_unitSupNorm_le_h2_l4_of_zeroMean`,
  `PeriodicBox.exists_unitLpNorm_two_mul_le_h2_l4_of_zeroMean`,
  `PeriodicBox.exists_unitLpNorm_two_mul_le_h2_l4`.
* `PeriodicBox.exists_unitLpNorm_iteratedGradHSNorm_le_of_zeroMean`.

## References

* John D. Gibbon, Kolluru Venkata Kiran, Nadia Bihari Padhan, Rahul Pandit, *An analytical and
  computational study of the incompressible Toner-Tu Equations*, arXiv:2206.00414 (2022) (source
  licensed under CC BY 4.0).
-/

public section

noncomputable section

namespace PeriodicBox

open Filter InnerProductSpace MeasureTheory Set Topology
open scoped ContDiff ENNReal InnerProductSpace Real

section PlanarAgmonAndSupercritical

private lemma integrableOn_box {d : ℕ} {E : Type*} [NormedAddCommGroup E]
    {f : EuclideanSpace ℝ (Fin d) → E} (hf : Continuous f) :
    IntegrableOn f (unitPeriodicBox d) volume :=
  hf.continuousOn.integrableOn_compact (isCompact_unitPeriodicBox d)

private lemma unitSobolevEnergy_eq_sum_zero {d : ℕ} {E : Type*} [NormedAddCommGroup E]
    [NormedSpace ℝ E] (n : ℕ) {u : EuclideanSpace ℝ (Fin d) → E} (hu : ContDiff ℝ n u) :
    unitSobolevEnergy n u = ∑ α : Fin n → Fin d, unitSobolevEnergy 0 (multiPartialDeriv α u) := by
  simp_rw [unitSobolevEnergy_zero, unitSobolevEnergy_def, periodicSobolevEnergy_def,
    periodicBox_one, iteratedGradHSNormSq_def]
  refine integral_finsetSum Finset.univ fun α _ ↦ ?_
  have h' : ContDiff ℝ ((0 : WithTop ℕ∞) + n) u := by simpa using hu
  exact ((h'.boxMultiPartialDeriv α).continuous.norm.pow 2).continuousOn.integrableOn_compact
    (isCompact_unitPeriodicBox d)

private lemma unitSobolevEnergy_succ_eq_sum_one {d : ℕ} {E : Type*} [NormedAddCommGroup E]
    [NormedSpace ℝ E] (n : ℕ) {u : EuclideanSpace ℝ (Fin d) → E} (hu : ContDiff ℝ (n + 1 : ℕ) u) :
    unitSobolevEnergy (n + 1) u =
      ∑ α : Fin n → Fin d, unitSobolevEnergy 1 (multiPartialDeriv α u) := by
  simp_rw [unitSobolevEnergy_def, periodicSobolevEnergy_def]
  conv_lhs => enter [2, x]; rw [iteratedGradHSNormSq_succ_left]
  refine integral_finsetSum Finset.univ fun α _ ↦ ?_
  have hcast : ((n + 1 : ℕ) : WithTop ℕ∞) = (1 : WithTop ℕ∞) + n := by norm_cast; omega
  exact ((hcast ▸ hu).boxMultiPartialDeriv α).continuous_iteratedGradHSNormSq.continuousOn
    |>.integrableOn_compact (isCompact_periodicBox d 1)

private lemma sq_setIntegral_mul_le_of_isCompact {E : Type*} [NormedAddCommGroup E]
    [MeasureSpace E] [OpensMeasurableSpace E] [IsFiniteMeasureOnCompacts (volume : Measure E)]
    {K : Set E} (hK : IsCompact K) {f g : E → ℝ} (hf : Continuous f) (hg : Continuous g) :
    (∫ x in K, f x * g x) ^ 2 ≤ (∫ x in K, f x ^ 2) * (∫ x in K, g x ^ 2) := by
  have hf2 : IntegrableOn (fun x ↦ f x ^ 2) K volume :=
    (hf.pow 2).continuousOn.integrableOn_compact hK
  have hg2 : IntegrableOn (fun x ↦ g x ^ 2) K volume :=
    (hg.pow 2).continuousOn.integrableOn_compact hK
  have hfg : IntegrableOn (fun x ↦ f x * g x) K volume :=
    (hf.mul hg).continuousOn.integrableOn_compact hK
  set A := ∫ x in K, f x ^ 2; set B := ∫ x in K, f x * g x; set C := ∫ x in K, g x ^ 2
  have hA_nn : 0 ≤ A := integral_nonneg fun _ ↦ sq_nonneg _
  have hquad : ∀ t : ℝ, 0 ≤ t ^ 2 * A + 2 * t * B + C := fun t ↦ by
    have h1 : 0 ≤ ∫ x in K, ((t ^ 2 * f x ^ 2 + 2 * t * (f x * g x)) + g x ^ 2) :=
      integral_nonneg fun x ↦ by
        rw [show (t ^ 2 * f x ^ 2 + 2 * t * (f x * g x)) + g x ^ 2 = (t * f x + g x) ^ 2 by ring]
        exact sq_nonneg _
    have h12 : IntegrableOn (fun x ↦ t ^ 2 * f x ^ 2 + 2 * t * (f x * g x)) K volume :=
      (hf2.const_mul _).add (hfg.const_mul _)
    rw [integral_add h12 hg2, integral_add (hf2.const_mul _) (hfg.const_mul _),
      integral_const_mul, integral_const_mul] at h1
    exact h1
  by_cases hA0 : A = 0
  · have hB0 : B = 0 := by
      by_contra hB; have h := hquad (-(C + 1) / (2 * B))
      rw [hA0, mul_zero, zero_add, show 2 * (-(C + 1) / (2 * B)) * B + C = -1 by field_simp; ring]
        at h; linarith
    simp [hA0, hB0]
  · have hA_pos : 0 < A := lt_of_le_of_ne hA_nn (Ne.symm hA0)
    have h := hquad (-B / A)
    rw [show (-B / A) ^ 2 * A + 2 * (-B / A) * B + C = (A * C - B ^ 2) / A by field_simp; ring,
      le_div_iff₀ hA_pos] at h; linarith

private lemma rpow_add_subadditive {a b θ : ℝ} (ha : 0 ≤ a) (hb : 0 ≤ b) (hθ0 : 0 ≤ θ)
    (hθ1 : θ ≤ 1) : (a + b) ^ θ ≤ a ^ θ + b ^ θ := by
  rcases eq_or_lt_of_le hθ0 with rfl | hθ_pos
  · simp
  · by_cases hab : a + b = 0
    · simp [show a = 0 by linarith, show b = 0 by linarith, Real.zero_rpow hθ_pos.ne']
    · have hpos : 0 < a + b := lt_of_le_of_ne (add_nonneg ha hb) (Ne.symm hab)
      have hdiv : ∀ c : ℝ, 0 ≤ c → c ≤ a + b → c / (a + b) ≤ (c / (a + b)) ^ θ := fun c hc hle ↦ by
        rcases eq_or_lt_of_le hc with rfl | hc_pos
        · simp [Real.zero_rpow hθ_pos.ne']
        · simpa only [Real.rpow_one] using Real.rpow_le_rpow_of_exponent_ge (div_pos hc_pos hpos)
            (div_le_one_of_le₀ hle hpos.le) hθ1
      have h1 : (1 : ℝ) ≤ (a / (a + b)) ^ θ + (b / (a + b)) ^ θ := by
        calc (1 : ℝ) = a / (a + b) + b / (a + b) := by field_simp
          _ ≤ _ := add_le_add (hdiv a ha (by linarith)) (hdiv b hb (by linarith))
      have hmul := mul_le_mul_of_nonneg_right h1 (Real.rpow_nonneg hpos.le θ)
      rwa [one_mul, add_mul, ← Real.mul_rpow (div_nonneg ha hpos.le) hpos.le,
        ← Real.mul_rpow (div_nonneg hb hpos.le) hpos.le,
        div_mul_cancel₀ _ hpos.ne', div_mul_cancel₀ _ hpos.ne'] at hmul

private lemma eq_zero_of_setIntegral_rpow_eq_zero {k : ℕ}
    {u : EuclideanSpace ℝ (Fin 2) → EuclideanSpace ℝ (Fin k)}
    (hu_per : IsSpatiallyPeriodic 1 u) (hc : Continuous u) {p : ℝ} (hp : 0 < p)
    (h0 : ∫ x in unitPeriodicBox 2, ‖u x‖ ^ p = 0) (x₀ : EuclideanSpace ℝ (Fin 2)) :
    u x₀ = 0 := by
  let g : EuclideanSpace ℝ (Fin 2) → ℝ := fun y ↦ ‖u (x₀ + y)‖ ^ p; have hg_cont : Continuous g :=
    (hc.comp (continuous_const.add continuous_id)).norm.rpow_const fun _ ↦ Or.inr hp.le
  have hg_int : ∫ y in unitPeriodicBox 2, g y = 0 := by
    have htr := (hu_per.norm.comp (fun t ↦ t ^ p)).setIntegral_periodicBox_add_right zero_lt_one x₀
    simpa only [g, Function.comp_def, add_comm x₀, periodicBox_one] using htr.trans h0
  have hae := (integral_eq_zero_iff_of_nonneg_ae
    (Eventually.of_forall fun _ ↦ Real.rpow_nonneg (norm_nonneg _) p)
    (integrableOn_box hg_cont)).mp hg_int
  by_contra hux; obtain ⟨r, hr_pos, hr_sub⟩ := Metric.isOpen_iff.mp
    (isOpen_lt (continuous_const (y := (0 : ℝ))) hg_cont) 0
    (show 0 < g 0 by simp only [g, add_zero]; exact Real.rpow_pos_of_pos (norm_pos_iff.mpr hux) p)
  let δ : ℝ := min (r / 3) 1; have hδ : 0 < δ := by positivity
  have hsub_pos : ∀ y ∈ periodicBox 2 δ, g y ≠ 0 := fun y hy ↦ (hr_sub (Metric.mem_ball.mpr (by
    rw [dist_zero_right]; have hsq : ‖y‖ ^ 2 ≤ 2 * δ ^ 2 := by
      rw [EuclideanSpace.norm_sq_eq, Fin.sum_univ_two]
      have h0' := hy 0; have h1' := hy 1
      simp only [Set.mem_Icc, Real.norm_eq_abs] at h0' h1' ⊢
      nlinarith [abs_of_nonneg h0'.1, abs_of_nonneg h1'.1]
    nlinarith [norm_nonneg y, min_le_left (r / 3) 1]))).ne'
  have hnull : volume (periodicBox 2 δ) = 0 := by
    have hz : (volume.restrict (unitPeriodicBox 2)) {y | g y ≠ 0} = 0 := ae_iff.mp hae
    rw [Measure.restrict_apply' (measurableSet_unitPeriodicBox 2)] at hz
    exact measure_mono_null (fun y hy ↦ Set.mem_inter (hsub_pos y hy)
      (fun j ↦ ⟨(hy j).1, (hy j).2.trans (min_le_right _ _)⟩)) hz
  have hvol := volume_periodicBox 2 hδ.le
  rw [Measure.real, hnull, ENNReal.toReal_zero] at hvol; linarith [sq_pos_of_pos hδ]

private lemma oneDim_deriv_sq_le_of_contDiff {g : ℝ → ℝ} (hg : ContDiff ℝ 2 g) :
    ∫ t in Set.Icc (0 : ℝ) 1, deriv g t ^ 2 ≤ 32 * (∫ t in Set.Icc (0 : ℝ) 1, g t ^ 2) +
        2 * (∫ t in Set.Icc (0 : ℝ) 1, deriv (deriv g) t ^ 2) := by
  have hg1 : ContDiff ℝ 1 g := hg.of_le one_le_two
  have hd1 : ContDiff ℝ 1 (deriv g) := (contDiff_succ_iff_deriv.mp hg).2.2
  have hd2_cont : Continuous (deriv (deriv g)) := hd1.continuous_deriv le_rfl
  set I0 : ℝ := ∫ t in Set.Icc (0 : ℝ) 1, |g t|
  set I2 : ℝ := ∫ t in Set.Icc (0 : ℝ) 1, |deriv (deriv g) t|
  have hI0_int : I0 = ∫ t in (0 : ℝ)..1, |g t| := by
    rw [intervalIntegral.integral_of_le zero_le_one, setIntegral_congr_set Ioc_ae_eq_Icc]
  have hI2_int : I2 = ∫ t in (0 : ℝ)..1, |deriv (deriv g) t| := by
    rw [intervalIntegral.integral_of_le zero_le_one, setIntegral_congr_set Ioc_ae_eq_Icc]
  have hdiff_le : ∀ {s t : ℝ}, s ∈ Set.Icc (0 : ℝ) 1 → t ∈ Set.Icc (0 : ℝ) 1 →
      |deriv g t - deriv g s| ≤ I2 := by
    intro s t hs ht
    have hftc : ∀ a b : ℝ, deriv g b - deriv g a = ∫ r in a..b, deriv (deriv g) r := fun a b ↦
      (intervalIntegral.integral_eq_sub_of_hasDerivAt
        (fun r _ ↦ (hd1.differentiable one_ne_zero r).hasDerivAt)
        (hd2_cont.intervalIntegrable a b)).symm
    have hmono : ∀ a b : ℝ, 0 ≤ a → a ≤ b → b ≤ 1 →
        |deriv g b - deriv g a| ≤ I2 := fun a b ha hab hb ↦ by
      rw [hftc a b, hI2_int]
      exact (intervalIntegral.abs_integral_le_integral_abs hab).trans
        (intervalIntegral.integral_mono_interval ha hab hb
          (Eventually.of_forall fun _ ↦ abs_nonneg _)
          (hd2_cont.abs.intervalIntegrable 0 1))
    rcases le_total s t with hst | hts
    · exact hmono s t hs.1 hst ht.2
    · rw [abs_sub_comm]; exact hmono t s ht.1 hts hs.2
  have hpt_le : ∀ t ∈ Set.Icc (0 : ℝ) 1, |deriv g t| ≤ 4 * I0 + I2 := by
    intro t ht
    have hstep : ∀ z ∈ Set.Icc (0 : ℝ) (1 / 2),
        (1 / 2 : ℝ) * |deriv g t| ≤ |g (z + 1 / 2)| + |g z| + (1 / 2 : ℝ) * I2 := by
      intro z hz
      have hhz : z ≤ z + 1 / 2 := by linarith
      have hftc_g : g (z + 1 / 2) - g z = ∫ s in z..(z + 1 / 2), deriv g s :=
        (intervalIntegral.integral_eq_sub_of_hasDerivAt
          (fun s _ ↦ (hg1.differentiable one_ne_zero s).hasDerivAt)
          (hd1.continuous.intervalIntegrable z (z + 1 / 2))).symm
      have hid : (1 / 2 : ℝ) * deriv g t = (g (z + 1 / 2) - g z) +
          ∫ s in z..(z + 1 / 2), (deriv g t - deriv g s) := by
        rw [hftc_g, intervalIntegral.integral_sub intervalIntegrable_const
          (hd1.continuous.intervalIntegrable z (z + 1 / 2)), intervalIntegral.integral_const,
          show z + 1 / 2 - z = (1 / 2 : ℝ) by ring, smul_eq_mul]
        ring
      have hint_err : |∫ s in z..(z + 1 / 2), (deriv g t - deriv g s)| ≤ (1 / 2 : ℝ) * I2 := by
        calc |∫ s in z..(z + 1 / 2), (deriv g t - deriv g s)|
            ≤ ∫ s in z..(z + 1 / 2), |deriv g t - deriv g s| :=
              intervalIntegral.abs_integral_le_integral_abs hhz
          _ ≤ ∫ _s in z..(z + 1 / 2), I2 := intervalIntegral.integral_mono_on hhz
                ((continuous_const.sub hd1.continuous).abs.intervalIntegrable z (z + 1 / 2))
                intervalIntegrable_const fun s hs ↦
                  hdiff_le ⟨by linarith [hz.1, hs.1], by linarith [hz.2, hs.2]⟩ ht
          _ = (1 / 2 : ℝ) * I2 := by
              rw [intervalIntegral.integral_const, show z + 1 / 2 - z = (1 / 2 : ℝ) by ring,
                smul_eq_mul]
      have h1 : (1 / 2 : ℝ) * |deriv g t| = |(1 / 2 : ℝ) * deriv g t| := by
        rw [abs_mul, abs_of_pos (by norm_num : (0 : ℝ) < 1 / 2)]
      rw [h1, hid]
      exact (abs_add_le _ _).trans (add_le_add (abs_sub _ _) hint_err)
    have hint_g1 : IntervalIntegrable (fun z : ℝ ↦ |g (z + 1 / 2)|) volume 0 (1 / 2) :=
      (hg.continuous.comp (continuous_id.add continuous_const)).abs.intervalIntegrable 0 (1 / 2)
    have hint_g0 : IntervalIntegrable (fun z : ℝ ↦ |g z|) volume 0 (1 / 2) :=
      hg.continuous.abs.intervalIntegrable 0 (1 / 2)
    have hint_z := intervalIntegral.integral_mono_on (μ := volume) (by norm_num : (0 : ℝ) ≤ 1 / 2)
      intervalIntegrable_const ((hint_g1.add hint_g0).add intervalIntegrable_const) hstep
    rw [intervalIntegral.integral_const, sub_zero, smul_eq_mul,
      intervalIntegral.integral_add (hint_g1.add hint_g0) intervalIntegrable_const,
      intervalIntegral.integral_add hint_g1 hint_g0,
      intervalIntegral.integral_const, sub_zero, smul_eq_mul,
      intervalIntegral.integral_comp_add_right (f := fun s ↦ |g s|) (1 / 2),
      zero_add, show (1 / 2 : ℝ) + 1 / 2 = 1 by norm_num] at hint_z
    have hsum_I0 : (∫ s in (0 : ℝ)..(1 / 2), |g s|) + (∫ s in (1 / 2 : ℝ)..1, |g s|) = I0 := by
      rw [intervalIntegral.integral_add_adjacent_intervals
        (hg.continuous.abs.intervalIntegrable 0 (1 / 2))
        (hg.continuous.abs.intervalIntegrable (1 / 2) 1), hI0_int]
    linarith
  have hI0_sq : I0 ^ 2 ≤ ∫ t in Set.Icc (0 : ℝ) 1, g t ^ 2 := by
    have hcs := sq_setIntegral_mul_le_of_isCompact (K := Set.Icc (0 : ℝ) 1) isCompact_Icc
      (f := fun _ ↦ (1 : ℝ)) (g := fun t ↦ |g t|) continuous_const hg.continuous.abs
    simp only [one_mul, one_pow, sq_abs, setIntegral_const, Measure.real, Real.volume_Icc,
      sub_zero, ENNReal.ofReal_one, ENNReal.toReal_one, one_smul] at hcs
    exact hcs
  have hI2_sq : I2 ^ 2 ≤ ∫ t in Set.Icc (0 : ℝ) 1, deriv (deriv g) t ^ 2 := by
    have hcs := sq_setIntegral_mul_le_of_isCompact (K := Set.Icc (0 : ℝ) 1) isCompact_Icc
      (f := fun _ ↦ (1 : ℝ)) (g := fun t ↦ |deriv (deriv g) t|) continuous_const hd2_cont.abs
    simp only [one_mul, one_pow, sq_abs, setIntegral_const, Measure.real, Real.volume_Icc,
      sub_zero, ENNReal.ofReal_one, ENNReal.toReal_one, one_smul] at hcs
    exact hcs
  have hsq_pt : ∀ t ∈ Set.Icc (0 : ℝ) 1, deriv g t ^ 2 ≤ 32 * (∫ s in Set.Icc (0 : ℝ) 1, g s ^ 2) +
        2 * (∫ s in Set.Icc (0 : ℝ) 1, deriv (deriv g) s ^ 2) := fun t ht ↦ by
    have h1 := pow_le_pow_left₀ (abs_nonneg (deriv g t)) (hpt_le t ht) 2
    rw [sq_abs] at h1
    nlinarith [sq_nonneg (4 * I0 - I2)]
  calc ∫ t in Set.Icc (0 : ℝ) 1, deriv g t ^ 2
      ≤ ∫ _t in Set.Icc (0 : ℝ) 1, (32 * (∫ s in Set.Icc (0 : ℝ) 1, g s ^ 2) +
            2 * (∫ s in Set.Icc (0 : ℝ) 1, deriv (deriv g) s ^ 2)) :=
        setIntegral_mono_on ((hd1.continuous.pow 2).continuousOn.integrableOn_compact isCompact_Icc)
          (integrableOn_const (by simp)) measurableSet_Icc hsq_pt
    _ = _ := by
        rw [setIntegral_const, Measure.real, Real.volume_Icc, sub_zero, ENNReal.ofReal_one,
          ENNReal.toReal_one, one_smul]

private lemma setIntegral_coordPartial_sq_le_two {f : EuclideanSpace ℝ (Fin 2) → ℝ}
    (hf : ContDiff ℝ 2 f) (j : Fin 2) :
    ∫ x in unitPeriodicBox 2, coordPartial j f x ^ 2 ≤ 32 * (∫ x in unitPeriodicBox 2, f x ^ 2) +
        2 * (∫ x in unitPeriodicBox 2, coordPartial j (coordPartial j f) x ^ 2) := by
  let e : EuclideanSpace ℝ (Fin 2) ≃ᵐ ℝ × (Fin 1 → ℝ) :=
    (MeasurableEquiv.toLp 2 (Fin 2 → ℝ)).symm.trans
      (MeasurableEquiv.piFinSuccAbove (fun _ : Fin 2 ↦ ℝ) j)
  have hmp : MeasurePreserving e volume volume :=
    (volume_preserving_piFinSuccAbove (fun _ : Fin 2 ↦ ℝ) j).comp
      (EuclideanSpace.volume_preserving_symm_measurableEquiv_toLp (Fin 2))
  let Q1 : Set (Fin 1 → ℝ) := Set.univ.pi fun _ : Fin 1 ↦ Set.Icc (0 : ℝ) 1
  have hpre : e ⁻¹' (Set.Icc (0 : ℝ) 1 ×ˢ Q1) = unitPeriodicBox 2 := by
    ext x
    simp only [Set.mem_preimage, Set.mem_prod, Set.mem_univ_pi, mem_unitPeriodicBox_iff, Q1, e,
      MeasurableEquiv.trans_apply, MeasurableEquiv.piFinSuccAbove_apply]
    refine ⟨fun ⟨hj, hrest⟩ i ↦ ?_, fun hx ↦ ⟨hx j, fun l ↦ hx (j.succAbove l)⟩⟩
    rcases eq_or_ne i j with rfl | hij
    · exact hj
    · obtain ⟨l, rfl⟩ := Fin.exists_succAbove_eq hij; exact hrest l
  have hsymm_cont : Continuous (e.symm : ℝ × (Fin 1 → ℝ) → EuclideanSpace ℝ (Fin 2)) := by
    have h1 : Continuous (fun p : ℝ × (Fin 1 → ℝ) ↦ j.insertNth (α := fun _ ↦ ℝ) p.1 p.2) :=
      continuous_pi fun i ↦ by
        rcases eq_or_ne i j with rfl | hij
        · simpa using continuous_fst
        · obtain ⟨l, rfl⟩ := Fin.exists_succAbove_eq hij
          simp only [Fin.insertNth_apply_succAbove]
          exact (continuous_apply l).comp continuous_snd
    exact (EuclideanSpace.equiv (Fin 2) ℝ).symm.continuous.comp h1
  have hcomp_int : ∀ {h : EuclideanSpace ℝ (Fin 2) → ℝ}, Continuous h →
      ∫ x in unitPeriodicBox 2, h x =
        ∫ y in Q1, ∫ t in Set.Icc (0 : ℝ) 1, h (e.symm (t, y)) := by
    intro h hh
    have h1 : ∫ x in unitPeriodicBox 2, h x = ∫ p in Set.Icc (0 : ℝ) 1 ×ˢ Q1, h (e.symm p) := by
      simpa only [hpre, Function.comp_apply, MeasurableEquiv.symm_apply_apply] using
        hmp.setIntegral_preimage_emb e.measurableEmbedding (h ∘ e.symm) (Set.Icc (0 : ℝ) 1 ×ˢ Q1)
    have hint : IntegrableOn (fun p ↦ h (e.symm p)) (Set.Icc (0 : ℝ) 1 ×ˢ Q1) volume :=
      (hh.comp hsymm_cont).continuousOn.integrableOn_compact
        (isCompact_Icc.prod (isCompact_univ_pi fun _ ↦ isCompact_Icc))
    rw [h1, Measure.volume_eq_prod, ← Measure.prod_restrict]
    rw [Measure.volume_eq_prod, IntegrableOn, ← Measure.prod_restrict] at hint
    exact integral_prod_symm _ hint
  have hfj_cd : ContDiff ℝ 1 (coordPartial j f) := hf.coordPartial (by norm_num) j
  have hfjj_cd : ContDiff ℝ 0 (coordPartial j (coordPartial j f)) := hfj_cd.coordPartial le_rfl j
  have hc0 : Continuous fun x ↦ f x ^ 2 := hf.continuous.pow 2
  have hc1 : Continuous fun x ↦ coordPartial j f x ^ 2 := hfj_cd.continuous.pow 2
  have hc2 : Continuous fun x ↦ coordPartial j (coordPartial j f) x ^ 2 := hfjj_cd.continuous.pow 2
  rw [hcomp_int hc1, hcomp_int hc0, hcomp_int hc2]
  have hslice_int : ∀ {h : EuclideanSpace ℝ (Fin 2) → ℝ}, Continuous h →
      IntegrableOn (fun y : Fin 1 → ℝ ↦ ∫ t in Set.Icc (0 : ℝ) 1, h (e.symm (t, y))) Q1 volume := by
    intro h hh
    have hint : IntegrableOn (fun p ↦ h (e.symm p)) (Set.Icc (0 : ℝ) 1 ×ˢ Q1) volume :=
      (hh.comp hsymm_cont).continuousOn.integrableOn_compact
        (isCompact_Icc.prod (isCompact_univ_pi fun _ ↦ isCompact_Icc))
    rw [Measure.volume_eq_prod, IntegrableOn, ← Measure.prod_restrict] at hint
    exact hint.integral_prod_right
  have hRHS_eq : 32 * (∫ y in Q1, ∫ t in Set.Icc (0 : ℝ) 1, f (e.symm (t, y)) ^ 2) +
      2 * (∫ y in Q1, ∫ t in Set.Icc (0 : ℝ) 1, coordPartial j (coordPartial j f)
        (e.symm (t, y)) ^ 2) = ∫ y in Q1, (32 * (∫ t in Set.Icc (0 : ℝ) 1, f (e.symm (t, y)) ^ 2) +
        2 * (∫ t in Set.Icc (0 : ℝ) 1, coordPartial j (coordPartial j f)
          (e.symm (t, y)) ^ 2)) := by
    rw [← integral_const_mul, ← integral_const_mul,
      ← integral_add ((hslice_int hc0).const_mul 32) ((hslice_int hc2).const_mul 2)]
  rw [hRHS_eq]
  refine setIntegral_mono_on (hslice_int hc1)
    (((hslice_int hc0).const_mul 32).add ((hslice_int hc2).const_mul 2))
    (MeasurableSet.univ_pi fun _ ↦ measurableSet_Icc) fun y _ ↦ ?_
  let γ : ℝ → EuclideanSpace ℝ (Fin 2) := fun t ↦ e.symm (t, y)
  have hγ_eq : ∀ t : ℝ, γ t = γ 0 + t • EuclideanSpace.single j 1 := fun t ↦ by
    ext i
    change j.insertNth (α := fun _ ↦ ℝ) t y i =
      j.insertNth (α := fun _ ↦ ℝ) 0 y i + t * (EuclideanSpace.single j 1) i
    rcases eq_or_ne i j with rfl | hij
    · simp [EuclideanSpace.single]
    · obtain ⟨l, rfl⟩ := Fin.exists_succAbove_eq hij
      simp [EuclideanSpace.single, Fin.succAbove_ne j l]
  have hγ_cd : ContDiff ℝ 2 γ := by
    rw [show γ = fun t ↦ γ 0 + t • EuclideanSpace.single j 1 from funext hγ_eq]
    exact contDiff_const.add (contDiff_id.smul contDiff_const)
  have hγ_deriv : ∀ t : ℝ, HasDerivAt γ (EuclideanSpace.single j 1) t := fun t ↦ by
    rw [show γ = fun s ↦ γ 0 + s • EuclideanSpace.single j 1 from funext hγ_eq]
    simpa only [one_smul] using
      ((hasDerivAt_id' t).smul_const (EuclideanSpace.single j 1)).const_add (γ 0)
  have hd1_eq : deriv (fun t ↦ f (γ t)) = fun t ↦ coordPartial j f (γ t) := funext fun t ↦
    ((hf.differentiable (by norm_num) (γ t)).hasFDerivAt.comp_hasDerivAt t (hγ_deriv t)).deriv
  have hd2_eq : deriv (deriv (fun t ↦ f (γ t))) =
      fun t ↦ coordPartial j (coordPartial j f) (γ t) :=
    funext fun t ↦ by
      rw [hd1_eq]
      exact ((hfj_cd.differentiable one_ne_zero (γ t)).hasFDerivAt.comp_hasDerivAt t
        (hγ_deriv t)).deriv
  have h1d := oneDim_deriv_sq_le_of_contDiff (g := fun t ↦ f (γ t)) (hf.comp hγ_cd)
  rw [hd2_eq, hd1_eq] at h1d
  exact h1d

private lemma unitSobolevEnergy_one_le_zero_add_two {k : ℕ}
    {w : EuclideanSpace ℝ (Fin 2) → EuclideanSpace ℝ (Fin k)} (hw : ContDiff ℝ 2 w) :
    unitSobolevEnergy 1 w ≤ 64 * unitSobolevEnergy 0 w + 2 * unitSobolevEnergy 2 w := by
  have hcomp_cd : ∀ i : Fin k, ContDiff ℝ 2 (fun x ↦ w x i) := fun i ↦
    (EuclideanSpace.proj (𝕜 := ℝ) i).contDiff.comp hw
  have hH0 : unitSobolevEnergy 0 w = ∑ i : Fin k, ∫ x in unitPeriodicBox 2, (w x i) ^ 2 := by
    rw [unitSobolevEnergy_zero]
    have hpt : ∀ x, ‖w x‖ ^ 2 = ∑ i : Fin k, (w x i) ^ 2 := fun x ↦ by
      rw [EuclideanSpace.norm_sq_eq]; simp_rw [Real.norm_eq_abs, sq_abs]
    simp_rw [hpt]
    exact integral_finsetSum Finset.univ fun i _ ↦
      (integrableOn_box ((hcomp_cd i).continuous.pow 2) :
        IntegrableOn (fun x ↦ (w x i) ^ 2) (unitPeriodicBox 2) volume)
  have hH1 : unitSobolevEnergy 1 w =
      ∑ i : Fin k, ∑ j : Fin 2, ∫ x in unitPeriodicBox 2, coordPartial j (fun y ↦ w y i) x ^ 2 := by
    rw [unitSobolevEnergy_def, periodicSobolevEnergy_def, periodicBox_one]
    have hpt : ∀ x, iteratedGradHSNormSq 1 w x =
        ∑ i : Fin k, ∑ j : Fin 2, coordPartial j (fun y ↦ w y i) x ^ 2 := fun x ↦ by
      rw [iteratedGradHSNormSq_one, Finset.sum_comm]
      refine Finset.sum_congr rfl fun j _ ↦ ?_
      rw [EuclideanSpace.norm_sq_eq]
      exact Finset.sum_congr rfl fun i _ ↦ by
        rw [Real.norm_eq_abs, sq_abs,
          coordPartial_euclidean_apply (hw.differentiable (by norm_num) x) j i]
    have hi_ij : ∀ (i : Fin k) (j : Fin 2),
        IntegrableOn (fun x ↦ coordPartial j (fun y ↦ w y i) x ^ 2) (unitPeriodicBox 2) volume :=
      fun i j ↦ integrableOn_box
        (((hcomp_cd i).coordPartial (m := 1) (by norm_num) j).continuous.pow 2)
    simp_rw [hpt]
    rw [integral_finsetSum Finset.univ fun i _ ↦ integrable_finsetSum Finset.univ fun j _ ↦
      hi_ij i j]
    exact Finset.sum_congr rfl fun i _ ↦ integral_finsetSum Finset.univ fun j _ ↦ hi_ij i j
  have hH2_ge : ∑ i : Fin k, ∑ j : Fin 2, ∫ x in unitPeriodicBox 2,
          coordPartial j (coordPartial j (fun y ↦ w y i)) x ^ 2 ≤ unitSobolevEnergy 2 w := by
    rw [unitSobolevEnergy_def, periodicSobolevEnergy_def, periodicBox_one]
    have hi_cd : ∀ (i : Fin k) (j : Fin 2),
        IntegrableOn (fun x ↦ coordPartial j (coordPartial j (fun y ↦ w y i)) x ^ 2)
          (unitPeriodicBox 2) volume := fun i j ↦ integrableOn_box
        ((((hcomp_cd i).coordPartial (m := 1) (by norm_num) j).coordPartial (m := 0) le_rfl
          j).continuous.pow 2)
    have hj_int : ∀ j : Fin 2, IntegrableOn (fun x ↦ ‖coordPartial j (coordPartial j w) x‖ ^ 2)
          (unitPeriodicBox 2) volume := fun j ↦ integrableOn_box
        ((((hw.coordPartial (m := 1) (by norm_num) j).coordPartial (m := 0) le_rfl
          j).continuous.norm).pow 2)
    have hsum_eq : ∑ i : Fin k, ∑ j : Fin 2,
          ∫ x in unitPeriodicBox 2, coordPartial j (coordPartial j (fun y ↦ w y i)) x ^ 2 =
        ∫ x in unitPeriodicBox 2, ∑ j : Fin 2, ‖coordPartial j (coordPartial j w) x‖ ^ 2 := by
      rw [Finset.sum_comm]
      have h1 : ∀ j : Fin 2, ∑ i : Fin k, ∫ x in unitPeriodicBox 2,
            coordPartial j (coordPartial j (fun y ↦ w y i)) x ^ 2 =
          ∫ x in unitPeriodicBox 2, ‖coordPartial j (coordPartial j w) x‖ ^ 2 := fun j ↦ by
        rw [← integral_finsetSum Finset.univ fun i _ ↦ hi_cd i j]
        refine setIntegral_congr_fun (measurableSet_unitPeriodicBox 2) fun x _ ↦ ?_
        rw [EuclideanSpace.norm_sq_eq]
        refine Finset.sum_congr rfl fun i _ ↦ ?_
        rw [Real.norm_eq_abs, sq_abs,
          coordPartial_euclidean_apply ((hw.coordPartial (m := 1) (by norm_num) j).differentiable
            one_ne_zero x) j i]
        congr 2; ext y
        exact (coordPartial_euclidean_apply (hw.differentiable (by norm_num) y) j i).symm
      simp_rw [h1]
      exact (integral_finsetSum Finset.univ fun j _ ↦ hj_int j).symm
    rw [hsum_eq]
    refine integral_mono (integrable_finsetSum Finset.univ fun j _ ↦ hj_int j)
      (integrableOn_box hw.continuous_iteratedGradHSNormSq) fun x ↦ ?_
    rw [iteratedGradHSNormSq_def]
    have hdiag : ∀ j : Fin 2, ‖coordPartial j (coordPartial j w) x‖ ^ 2 =
        ‖multiPartialDeriv (fun _ : Fin 2 ↦ j) w x‖ ^ 2 := fun j ↦ by
      rw [multiPartialDeriv_succ,
        show multiPartialDeriv (Fin.tail fun _ : Fin 2 ↦ j) w = coordPartial j w from
          funext fun y ↦ multiPartialDeriv_one _ w y]
    simp_rw [hdiag]
    let S : Finset (Fin 2 → Fin 2) := Finset.univ.image fun j : Fin 2 ↦ fun _ : Fin 2 ↦ j
    have him : ∑ j : Fin 2, ‖multiPartialDeriv (fun _ : Fin 2 ↦ j) w x‖ ^ 2 =
        ∑ α ∈ S, ‖multiPartialDeriv α w x‖ ^ 2 :=
      (Finset.sum_image (f := fun α ↦ ‖multiPartialDeriv α w x‖ ^ 2)
        (g := fun j : Fin 2 ↦ fun _ : Fin 2 ↦ j) fun _ _ _ _ h ↦ congrFun h 0).symm
    rw [him]
    exact Finset.sum_le_univ_sum_of_nonneg fun _ ↦ sq_nonneg _
  have hsum_le : unitSobolevEnergy 1 w ≤
      ∑ i : Fin k, ∑ j : Fin 2, (32 * (∫ x in unitPeriodicBox 2, (w x i) ^ 2) +
        2 * (∫ x in unitPeriodicBox 2, coordPartial j (coordPartial j (fun y ↦ w y i)) x ^ 2)) := by
    rw [hH1]
    exact Finset.sum_le_sum fun i _ ↦ Finset.sum_le_sum fun j _ ↦
      setIntegral_coordPartial_sq_le_two (hcomp_cd i) j
  have hexp : ∑ i : Fin k, ∑ j : Fin 2, (32 * (∫ x in unitPeriodicBox 2, (w x i) ^ 2) +
        2 * (∫ x in unitPeriodicBox 2, coordPartial j (coordPartial j (fun y ↦ w y i)) x ^ 2)) =
      64 * unitSobolevEnergy 0 w + 2 * ∑ i : Fin k, ∑ j : Fin 2,
        ∫ x in unitPeriodicBox 2, coordPartial j (coordPartial j (fun y ↦ w y i)) x ^ 2 := by
    simp only [Finset.sum_add_distrib, ← Finset.mul_sum, Finset.sum_const, Finset.card_univ,
      Fintype.card_fin, nsmul_eq_mul, Nat.cast_ofNat, hH0]
    ring
  linarith

private lemma exists_norm_sq_le_rescaled_unitPeriodicBox_two {k : ℕ} :
    ∃ C > 0, ∀ (u : EuclideanSpace ℝ (Fin 2) → EuclideanSpace ℝ (Fin k)),
      IsSpatiallyPeriodic 1 u → ContDiff ℝ 2 u →
        ∀ (x₀ : EuclideanSpace ℝ (Fin 2)) {R : ℝ}, 0 < R → R ≤ 1 →
          ‖u x₀‖ ^ 2 ≤ C * (R⁻¹ ^ 2 * (∫ y in periodicBox 2 R, ‖u (x₀ + y)‖ ^ 2) +
              R ^ 2 * unitSobolevEnergy 2 u) := by
  have hint_ne : (interior (unitPeriodicBox 2)).Nonempty := by
    refine ⟨WithLp.toLp 2 (fun _ : Fin 2 ↦ (1 / 2 : ℝ)), mem_interior.mpr ⟨Metric.ball
      (WithLp.toLp 2 fun _ : Fin 2 ↦ (1 / 2 : ℝ)) (1 / 4), fun y hy j ↦ ?_, Metric.isOpen_ball,
      Metric.mem_ball_self (by norm_num)⟩⟩
    have hlt : |y j - 1 / 2| < 1 / 4 := by
      have h1 : |y j - 1 / 2| ≤ ‖y - WithLp.toLp 2 (fun _ : Fin 2 ↦ (1 / 2 : ℝ))‖ := by
        simpa [PiLp.sub_apply, Real.norm_eq_abs] using
          PiLp.norm_apply_le (y - WithLp.toLp 2 (fun _ : Fin 2 ↦ (1 / 2 : ℝ))) j
      exact h1.trans_lt (Metric.mem_ball.mp hy)
    exact ⟨by linarith [(abs_lt.mp hlt).1], by linarith [(abs_lt.mp hlt).2]⟩
  obtain ⟨C₀, hC₀_pos, hC₀⟩ :=
    TauCeti.exists_norm_rpow_le_sum_setIntegral_iteratedFDeriv_of_isCompact_convex
      (E := EuclideanSpace ℝ (Fin 2)) (F := EuclideanSpace ℝ (Fin k)) (μ := volume)
      (isCompact_unitPeriodicBox 2) (convex_unitPeriodicBox 2) hint_ne (l := 2) (p := 2)
      one_le_two (by rw [finrank_euclideanSpace_fin]; norm_num)
  refine ⟨65 * C₀, by positivity, fun u hu_per hu_cd x₀ R hR hR1 ↦ ?_⟩
  let w : EuclideanSpace ℝ (Fin 2) → EuclideanSpace ℝ (Fin k) := fun z ↦ u (x₀ + R • z)
  have hw_cd : ContDiff ℝ 2 w := hu_cd.comp (contDiff_const.add (contDiff_id.const_smul R))
  have hm := hC₀ w hw_cd.contDiffOn 0 (zero_mem_unitPeriodicBox 2)
  have hw0 : w 0 = u x₀ := by simp [w]
  rw [hw0, Real.rpow_two, Finset.sum_range_succ, Finset.sum_range_succ, Finset.sum_range_one] at hm
  have hterm : ∀ n ≤ 2, ∫ z in unitPeriodicBox 2, ‖iteratedFDeriv ℝ n w z‖ ^ (2 : ℝ) ≤
      unitSobolevEnergy n w := fun n hn ↦ by
    rw [unitSobolevEnergy_def, periodicSobolevEnergy_def, periodicBox_one]
    have hwn : ContDiff ℝ n w := hw_cd.of_le (by exact_mod_cast hn)
    refine integral_mono
      (integrableOn_box ((hwn.continuous_iteratedFDeriv le_rfl).norm.rpow_const fun _ ↦
        Or.inr zero_le_two))
      (integrableOn_box hwn.continuous_iteratedGradHSNormSq) fun z ↦ ?_
    rw [Real.rpow_two, ← sq_iteratedGradHSNorm n w z]
    exact pow_le_pow_left₀ (norm_nonneg _) (norm_iteratedFDeriv_le_iteratedGradHSNorm hwn z) 2
  have hw_bound : ‖u x₀‖ ^ 2 ≤
      65 * C₀ * (unitSobolevEnergy 0 w + unitSobolevEnergy 2 w) := by
    have h1 := unitSobolevEnergy_one_le_zero_add_two hw_cd
    have hsum : (∫ z in unitPeriodicBox 2, ‖iteratedFDeriv ℝ 0 w z‖ ^ (2 : ℝ)) +
        (∫ z in unitPeriodicBox 2, ‖iteratedFDeriv ℝ 1 w z‖ ^ (2 : ℝ)) +
        (∫ z in unitPeriodicBox 2, ‖iteratedFDeriv ℝ 2 w z‖ ^ (2 : ℝ)) ≤
        65 * (unitSobolevEnergy 0 w + unitSobolevEnergy 2 w) := by
      have := unitSobolevEnergy_nonneg 0 w; have := unitSobolevEnergy_nonneg 2 w
      linarith [hterm 0 (by omega), hterm 1 (by omega), hterm 2 le_rfl]
    calc ‖u x₀‖ ^ 2 ≤ C₀ * _ := hm
      _ ≤ C₀ * (65 * (unitSobolevEnergy 0 w + unitSobolevEnergy 2 w)) :=
          mul_le_mul_of_nonneg_left hsum hC₀_pos.le
      _ = _ := by ring
  have hH0_w : unitSobolevEnergy 0 w = R⁻¹ ^ 2 * ∫ y in periodicBox 2 R, ‖u (x₀ + y)‖ ^ 2 := by
    have hsc := setIntegral_periodicBox_eq_smul_unitPeriodicBox (d := 2) hR
      (fun y ↦ ‖u (x₀ + y)‖ ^ 2)
    rw [smul_eq_mul, ← unitSobolevEnergy_zero (u := w)] at hsc
    field_simp [hR.ne'] at hsc ⊢
    linarith
  have hH2_w : unitSobolevEnergy 2 w ≤ R ^ 2 * unitSobolevEnergy 2 u := by
    have haffine_cp : ∀ {f : EuclideanSpace ℝ (Fin 2) → EuclideanSpace ℝ (Fin k)},
        Differentiable ℝ f → ∀ (j : Fin 2) (y : EuclideanSpace ℝ (Fin 2)),
          coordPartial j (fun z ↦ f (x₀ + R • z)) y = R • coordPartial j f (x₀ + R • y) := by
      intro f hf j y
      rw [coordPartial_apply, coordPartial_apply]
      have hfd : HasFDerivAt (fun z ↦ f (x₀ + R • z))
          ((fderiv ℝ f (x₀ + R • y)).comp (R • ContinuousLinearMap.id ℝ _)) y :=
        (hf (x₀ + R • y)).hasFDerivAt.comp y (((hasFDerivAt_id y).const_smul R).const_add x₀)
      rw [hfd.fderiv, ContinuousLinearMap.comp_apply, smul_apply,
        ContinuousLinearMap.id_apply, map_smul]
    have hpt2 : ∀ z, iteratedGradHSNormSq 2 w z =
        R ^ 4 * iteratedGradHSNormSq 2 u (x₀ + R • z) := fun z ↦ by
      rw [iteratedGradHSNormSq_def, iteratedGradHSNormSq_def, Finset.mul_sum]
      refine Finset.sum_congr rfl fun α _ ↦ ?_
      have hα : multiPartialDeriv α w z = (R ^ 2) • multiPartialDeriv α u (x₀ + R • z) := by
        rw [multiPartialDeriv_succ, multiPartialDeriv_succ,
          show Fin.tail α = fun _ : Fin 1 ↦ α 1 from funext fun i ↦ by fin_cases i; rfl,
          show multiPartialDeriv (fun _ : Fin 1 ↦ α 1) w = coordPartial (α 1) w from
            funext fun y ↦ multiPartialDeriv_one (α 1) w y,
          show multiPartialDeriv (fun _ : Fin 1 ↦ α 1) u = coordPartial (α 1) u from
            funext fun y ↦ multiPartialDeriv_one (α 1) u y]
        have h1 : coordPartial (α 1) w = fun y ↦ R • coordPartial (α 1) u (x₀ + R • y) :=
          funext fun y ↦ haffine_cp (hu_cd.differentiable (by norm_num)) (α 1) y
        rw [h1, coordPartial_const_smul,
          haffine_cp ((hu_cd.coordPartial (by norm_num) (α 1)).differentiable one_ne_zero),
          smul_smul, sq]
      rw [hα, norm_smul, Real.norm_eq_abs, abs_of_nonneg (sq_nonneg R), mul_pow, ← pow_mul]
    rw [unitSobolevEnergy_def, periodicSobolevEnergy_def, periodicBox_one]
    simp_rw [hpt2]
    rw [integral_const_mul]
    have hsc := setIntegral_periodicBox_eq_smul_unitPeriodicBox (d := 2) hR
      (fun y ↦ iteratedGradHSNormSq 2 u (x₀ + y))
    rw [smul_eq_mul] at hsc
    have hsub : periodicBox 2 R ⊆ unitPeriodicBox 2 := fun y hy j ↦ ⟨(hy j).1, (hy j).2.trans hR1⟩
    have hle_box : ∫ y in periodicBox 2 R, iteratedGradHSNormSq 2 u (x₀ + y) ≤
        unitSobolevEnergy 2 u := by
      have h1 : ∫ y in periodicBox 2 R, iteratedGradHSNormSq 2 u (x₀ + y) ≤
          ∫ y in unitPeriodicBox 2, iteratedGradHSNormSq 2 u (x₀ + y) := setIntegral_mono_set
          (integrableOn_box (hu_cd.continuous_iteratedGradHSNormSq.comp
            (continuous_const.add continuous_id)))
          (Eventually.of_forall fun _ ↦ iteratedGradHSNormSq_nonneg 2 u _)
          (Eventually.of_forall fun _ hy ↦ hsub hy)
      have h2 : ∫ y in unitPeriodicBox 2, iteratedGradHSNormSq 2 u (x₀ + y) =
          unitSobolevEnergy 2 u := by
        rw [unitSobolevEnergy_def, periodicSobolevEnergy_def, periodicBox_one]
        simpa only [add_comm x₀, periodicBox_one] using
          (hu_per.iteratedGradHSNormSq 2).setIntegral_periodicBox_add_right zero_lt_one x₀
      exact h1.trans_eq h2
    have hR2_eq : R ^ 4 * (∫ z in unitPeriodicBox 2, iteratedGradHSNormSq 2 u (x₀ + R • z)) =
        R ^ 2 * ∫ y in periodicBox 2 R, iteratedGradHSNormSq 2 u (x₀ + y) := by
      have h4 : R ^ 4 = R ^ 2 * R ^ 2 := by ring
      rw [h4, mul_assoc, ← hsc]
    rw [hR2_eq]
    exact mul_le_mul_of_nonneg_left hle_box (sq_nonneg R)
  exact hw_bound.trans (mul_le_mul_of_nonneg_left (by linarith) (by positivity))

/-- Arbitrary-mean planar periodic Agmon inequality on `unitPeriodicBox 2`:
`‖u‖_{L^∞} ≤ C * (‖D² u‖_{L²}^{1/2} * ‖u‖_{L²}^{1/2} + ‖u‖_{L²})`,
expressed via `unitSupNorm`, `unitSobolevEnergy`, and `unitLpNorm`. -/
theorem exists_unitSupNorm_le_h2_l2 {k : ℕ} :
    ∃ C > 0, ∀ (u : EuclideanSpace ℝ (Fin 2) → EuclideanSpace ℝ (Fin k)),
      IsSpatiallyPeriodic 1 u → ContDiff ℝ 2 u → unitSupNorm u ≤
          C * (unitSobolevEnergy 2 u ^ (1 / 4 : ℝ) * unitSobolevEnergy 0 u ^ (1 / 4 : ℝ) +
            unitLpNorm 2 u) := by
  obtain ⟨C₀, hC₀_pos, hC₀⟩ := exists_norm_sq_le_rescaled_unitPeriodicBox_two (k := k)
  refine ⟨Real.sqrt (2 * C₀), Real.sqrt_pos.mpr (by positivity), fun u hu_per hu_cd ↦ ?_⟩
  refine unitSupNorm_le fun x₀ _ ↦ ?_
  set H0 := unitSobolevEnergy 0 u; set H2 := unitSobolevEnergy 2 u
  have hH0_nn : 0 ≤ H0 := unitSobolevEnergy_nonneg 0 u
  have hH2_nn : 0 ≤ H2 := unitSobolevEnergy_nonneg 2 u
  have hH0_eq_int : H0 = ∫ x in unitPeriodicBox 2, ‖u x‖ ^ 2 := unitSobolevEnergy_zero u
  have hl2_sq : unitLpNorm 2 u ^ 2 = H0 := by
    rw [← Real.rpow_two, unitLpNorm_rpow zero_lt_two, hH0_eq_int]
    exact setIntegral_congr_fun (measurableSet_unitPeriodicBox 2) fun _ _ ↦ Real.rpow_two _
  have hloc_le : ∀ {R : ℝ}, 0 < R → R ≤ 1 →
      ‖u x₀‖ ^ 2 ≤ C₀ * (R⁻¹ ^ 2 * H0 + R ^ 2 * H2) := fun {R} hR hR1 ↦ by
    have hsub : periodicBox 2 R ⊆ unitPeriodicBox 2 := fun y hy j ↦ ⟨(hy j).1, (hy j).2.trans hR1⟩
    have hle : ∫ y in periodicBox 2 R, ‖u (x₀ + y)‖ ^ 2 ≤ H0 := by
      have h1 : ∫ y in periodicBox 2 R, ‖u (x₀ + y)‖ ^ 2 ≤
          ∫ y in unitPeriodicBox 2, ‖u (x₀ + y)‖ ^ 2 := setIntegral_mono_set
          (integrableOn_box
            ((hu_cd.continuous.comp (continuous_const.add continuous_id)).norm.pow 2))
          (Eventually.of_forall fun _ ↦ sq_nonneg _) (Eventually.of_forall fun _ hy ↦ hsub hy)
      have h2 : ∫ y in unitPeriodicBox 2, ‖u (x₀ + y)‖ ^ 2 = H0 := by
        rw [hH0_eq_int]
        simpa only [Function.comp_def, add_comm x₀, periodicBox_one] using
          (hu_per.norm.comp (fun t ↦ t ^ 2)).setIntegral_periodicBox_add_right zero_lt_one x₀
      exact h1.trans_eq h2
    exact (hC₀ u hu_per hu_cd x₀ hR hR1).trans
      (mul_le_mul_of_nonneg_left (add_le_add_left (mul_le_mul_of_nonneg_left hle (by positivity)) _)
        hC₀_pos.le)
  have hsq_le : ‖u x₀‖ ^ 2 ≤ 2 * C₀ * (H2 ^ (1 / 2 : ℝ) * H0 ^ (1 / 2 : ℝ) + H0) := by
    by_cases hH20 : H2 ≤ H0
    · have h1 := hloc_le zero_lt_one le_rfl
      rw [inv_one, one_pow, one_mul, one_mul] at h1
      have hprod_nn : 0 ≤ H2 ^ (1 / 2 : ℝ) * H0 ^ (1 / 2 : ℝ) :=
        mul_nonneg (Real.rpow_nonneg hH2_nn _) (Real.rpow_nonneg hH0_nn _)
      nlinarith
    · push Not at hH20
      rcases eq_or_lt_of_le hH0_nn with hH0_eq | hH0_pos
      · have hu0 := eq_zero_of_setIntegral_rpow_eq_zero hu_per hu_cd.continuous zero_lt_two
          (by simpa only [Real.rpow_two, ← hH0_eq_int] using hH0_eq.symm) x₀
        rw [hu0, norm_zero, zero_pow two_ne_zero]
        exact mul_nonneg (by positivity) (add_nonneg
          (mul_nonneg (Real.rpow_nonneg hH2_nn _) (Real.rpow_nonneg hH0_nn _)) hH0_nn)
      · set R : ℝ := (H0 / H2) ^ (1 / 4 : ℝ)
        have hH2_pos : 0 < H2 := hH0_pos.trans hH20
        have hR_pos : 0 < R := Real.rpow_pos_of_pos (div_pos hH0_pos hH2_pos) _
        have hR_le : R ≤ 1 := Real.rpow_le_one (div_nonneg hH0_nn hH2_nn)
          ((div_le_one hH2_pos).mpr hH20.le) (by positivity)
        have hR_sq : R ^ 2 = H0 ^ (1 / 2 : ℝ) / H2 ^ (1 / 2 : ℝ) := by
          rw [← Real.rpow_natCast R 2, ← Real.rpow_mul (div_nonneg hH0_nn hH2_nn),
            show (1 / 4 : ℝ) * ((2 : ℕ) : ℝ) = 1 / 2 by norm_num, Real.div_rpow hH0_nn hH2_nn]
        have h1 := hloc_le hR_pos hR_le
        have hH0_ne : H0 ^ (1 / 2 : ℝ) ≠ 0 := (Real.rpow_pos_of_pos hH0_pos _).ne'
        have hH2_ne : H2 ^ (1 / 2 : ℝ) ≠ 0 := (Real.rpow_pos_of_pos hH2_pos _).ne'
        have hH0_split : H0 = H0 ^ (1 / 2 : ℝ) * H0 ^ (1 / 2 : ℝ) := by
          rw [← Real.sqrt_eq_rpow, Real.mul_self_sqrt hH0_nn]
        have hH2_split : H2 = H2 ^ (1 / 2 : ℝ) * H2 ^ (1 / 2 : ℝ) := by
          rw [← Real.sqrt_eq_rpow, Real.mul_self_sqrt hH2_nn]
        have hterm1 : R⁻¹ ^ 2 * H0 = H2 ^ (1 / 2 : ℝ) * H0 ^ (1 / 2 : ℝ) := by
          calc R⁻¹ ^ 2 * H0
              = (H2 ^ (1 / 2 : ℝ) / H0 ^ (1 / 2 : ℝ)) * (H0 ^ (1 / 2 : ℝ) * H0 ^ (1 / 2 : ℝ)) := by
                rw [inv_pow, hR_sq, inv_div, ← hH0_split]
            _ = H2 ^ (1 / 2 : ℝ) * H0 ^ (1 / 2 : ℝ) := by field_simp [hH0_ne]
        have hterm2 : R ^ 2 * H2 = H2 ^ (1 / 2 : ℝ) * H0 ^ (1 / 2 : ℝ) := by
          calc R ^ 2 * H2
              = (H0 ^ (1 / 2 : ℝ) / H2 ^ (1 / 2 : ℝ)) * (H2 ^ (1 / 2 : ℝ) * H2 ^ (1 / 2 : ℝ)) := by
                rw [hR_sq, ← hH2_split]
            _ = H2 ^ (1 / 2 : ℝ) * H0 ^ (1 / 2 : ℝ) := by field_simp [hH2_ne]
        rw [hterm1, hterm2] at h1
        nlinarith
  have hsqrt := Real.sqrt_le_sqrt hsq_le
  rw [Real.sqrt_sq (norm_nonneg _), Real.sqrt_mul (by positivity)] at hsqrt
  refine hsqrt.trans (mul_le_mul_of_nonneg_left ?_ (Real.sqrt_nonneg _))
  rw [Real.sqrt_eq_rpow]
  refine (rpow_add_subadditive
    (mul_nonneg (Real.rpow_nonneg hH2_nn _) (Real.rpow_nonneg hH0_nn _)) hH0_nn
    (by positivity) (by norm_num)).trans (le_of_eq ?_)
  rw [Real.mul_rpow (Real.rpow_nonneg hH2_nn _) (Real.rpow_nonneg hH0_nn _),
    ← Real.rpow_mul hH2_nn, ← Real.rpow_mul hH0_nn, ← Real.sqrt_eq_rpow, ← hl2_sq,
    Real.sqrt_sq (unitLpNorm_nonneg 2 u)]
  norm_num

/-- Zero-mean planar periodic Agmon inequality on `unitPeriodicBox 2`:
`‖u‖_{L^∞} ≤ C * ‖D² u‖_{L²}^{1/2} * ‖u‖_{L²}^{1/2}`,
expressed via `unitSupNorm` and `unitSobolevEnergy`. -/
theorem exists_unitSupNorm_le_h2_l2_of_zeroMean {k : ℕ} :
    ∃ C > 0, ∀ (u : EuclideanSpace ℝ (Fin 2) → EuclideanSpace ℝ (Fin k)),
      IsPeriodicZeroMean 1 u → ContDiff ℝ 2 u → unitSupNorm u ≤
          C * unitSobolevEnergy 2 u ^ (1 / 4 : ℝ) * unitSobolevEnergy 0 u ^ (1 / 4 : ℝ) := by
  obtain ⟨C₀, hC₀_pos, hC₀⟩ := exists_unitSupNorm_le_h2_l2 (k := k)
  refine ⟨C₀ * (1 + 1 / (2 * Real.pi)), by positivity, fun u hu_zm hu_cd ↦ ?_⟩
  have hpw := unitSobolevEnergy_le_of_zeroMean (r := 0) (K := 2) zero_le_two hu_zm hu_cd
  have hH0_nn := unitSobolevEnergy_nonneg 0 u; have hH2_nn := unitSobolevEnergy_nonneg 2 u
  have hl2_le : unitLpNorm 2 u ≤ (1 / (2 * Real.pi)) * (unitSobolevEnergy 2 u ^ (1 / 4 : ℝ) *
        unitSobolevEnergy 0 u ^ (1 / 4 : ℝ)) := by
    have hl2_eq : unitLpNorm 2 u = unitSobolevEnergy 0 u ^ (1 / 2 : ℝ) := by
      have hsq : unitLpNorm 2 u ^ 2 = unitSobolevEnergy 0 u := by
        rw [← Real.rpow_two, unitLpNorm_rpow zero_lt_two, unitSobolevEnergy_zero]
        exact setIntegral_congr_fun (measurableSet_unitPeriodicBox 2) fun _ _ ↦ Real.rpow_two _
      rw [← Real.sqrt_eq_rpow, ← hsq, Real.sqrt_sq (unitLpNorm_nonneg 2 u)]
    have h4 : unitSobolevEnergy 0 u ^ (1 / 4 : ℝ) ≤
        (1 / (2 * Real.pi)) * unitSobolevEnergy 2 u ^ (1 / 4 : ℝ) := by
      have h := Real.rpow_le_rpow hH0_nn hpw (by positivity : 0 ≤ (1 / 4 : ℝ))
      rw [Nat.sub_zero, Real.mul_rpow (by positivity) hH2_nn,
        show ((1 / (2 * Real.pi) ^ 2) ^ 2) ^ (1 / 4 : ℝ) = 1 / (2 * Real.pi) by
          rw [show (1 / (2 * Real.pi) ^ 2) ^ 2 = (1 / (2 * Real.pi)) ^ (4 : ℕ) by ring,
            ← Real.rpow_natCast _ 4, ← Real.rpow_mul (by positivity)]
          norm_num] at h
      exact h
    rw [hl2_eq, show unitSobolevEnergy 0 u ^ (1 / 2 : ℝ) =
        unitSobolevEnergy 0 u ^ (1 / 4 : ℝ) * unitSobolevEnergy 0 u ^ (1 / 4 : ℝ) by
      rcases eq_or_lt_of_le hH0_nn with h0 | hpos
      · rw [← h0]; norm_num
      · rw [← Real.rpow_add hpos]; norm_num]
    calc unitSobolevEnergy 0 u ^ (1 / 4 : ℝ) * unitSobolevEnergy 0 u ^ (1 / 4 : ℝ)
        ≤ ((1 / (2 * Real.pi)) * unitSobolevEnergy 2 u ^ (1 / 4 : ℝ)) *
            unitSobolevEnergy 0 u ^ (1 / 4 : ℝ) :=
          mul_le_mul_of_nonneg_right h4 (Real.rpow_nonneg hH0_nn _)
      _ = _ := by ring
  calc unitSupNorm u
      ≤ C₀ * (unitSobolevEnergy 2 u ^ (1 / 4 : ℝ) * unitSobolevEnergy 0 u ^ (1 / 4 : ℝ) +
          unitLpNorm 2 u) := hC₀ u hu_zm.1 hu_cd
    _ ≤ C₀ * (unitSobolevEnergy 2 u ^ (1 / 4 : ℝ) * unitSobolevEnergy 0 u ^ (1 / 4 : ℝ) +
          (1 / (2 * Real.pi)) * (unitSobolevEnergy 2 u ^ (1 / 4 : ℝ) *
            unitSobolevEnergy 0 u ^ (1 / 4 : ℝ))) :=
        mul_le_mul_of_nonneg_left (add_le_add le_rfl hl2_le) hC₀_pos.le
    _ = _ := by ring

/-- Arbitrary-mean planar supercritical `L^∞`–`L⁴`–`H²` inequality on `unitPeriodicBox 2`:
`‖u‖_{L^∞} ≤ C * (‖D² u‖_{L²}^{1/3} * ‖u‖_{L⁴}^{2/3} + ‖u‖_{L⁴})`,
expressed via `unitSupNorm`, `unitSobolevEnergy`, and `unitLpNorm`. -/
theorem exists_unitSupNorm_le_h2_l4 {k : ℕ} :
    ∃ C > 0, ∀ (u : EuclideanSpace ℝ (Fin 2) → EuclideanSpace ℝ (Fin k)),
      IsSpatiallyPeriodic 1 u → ContDiff ℝ 2 u →
        unitSupNorm u ≤ C * (unitSobolevEnergy 2 u ^ (1 / 6 : ℝ) * unitLpNorm 4 u ^ (2 / 3 : ℝ) +
            unitLpNorm 4 u) := by
  obtain ⟨C₀, hC₀_pos, hC₀⟩ := exists_norm_sq_le_rescaled_unitPeriodicBox_two (k := k)
  refine ⟨Real.sqrt (2 * C₀), Real.sqrt_pos.mpr (by positivity), fun u hu_per hu_cd ↦ ?_⟩
  refine unitSupNorm_le fun x₀ _ ↦ ?_
  set L4 := unitLpNorm 4 u; set H2 := unitSobolevEnergy 2 u
  have hL4_nn : 0 ≤ L4 := unitLpNorm_nonneg 4 u
  have hH2_nn : 0 ≤ H2 := unitSobolevEnergy_nonneg 2 u
  have hL4_pow4 : ∫ x in unitPeriodicBox 2, ‖u x‖ ^ 4 = L4 ^ 4 := by
    rw [← Real.rpow_natCast L4 4, show ((4 : ℕ) : ℝ) = (4 : ℝ) by norm_num,
      unitLpNorm_rpow (by positivity)]
    exact setIntegral_congr_fun (measurableSet_unitPeriodicBox 2) fun _ _ ↦ by
      rw [show (4 : ℝ) = ((4 : ℕ) : ℝ) by norm_num, Real.rpow_natCast]
  have hloc_le : ∀ {R : ℝ}, 0 < R → R ≤ 1 →
      ‖u x₀‖ ^ 2 ≤ C₀ * (R⁻¹ * L4 ^ 2 + R ^ 2 * H2) := fun {R} hR hR1 ↦ by
    have hcs := sq_setIntegral_mul_le_of_isCompact (isCompact_periodicBox 2 R)
      (f := fun _ ↦ (1 : ℝ)) (g := fun y ↦ ‖u (x₀ + y)‖ ^ 2) continuous_const
      ((hu_cd.continuous.comp (continuous_const.add continuous_id)).norm.pow 2)
    simp only [one_mul, one_pow, setIntegral_const, volume_periodicBox 2 hR.le, smul_eq_mul,
      mul_one, ← pow_mul] at hcs
    have hsub : periodicBox 2 R ⊆ unitPeriodicBox 2 := fun y hy j ↦ ⟨(hy j).1, (hy j).2.trans hR1⟩
    have hu4_le : ∫ y in periodicBox 2 R, ‖u (x₀ + y)‖ ^ (2 * 2) ≤ L4 ^ 4 := by
      rw [show (2 * 2 : ℕ) = 4 by norm_num]
      have h1 : ∫ y in periodicBox 2 R, ‖u (x₀ + y)‖ ^ 4 ≤
          ∫ y in unitPeriodicBox 2, ‖u (x₀ + y)‖ ^ 4 := setIntegral_mono_set
          (integrableOn_box
            ((hu_cd.continuous.comp (continuous_const.add continuous_id)).norm.pow 4))
          (Eventually.of_forall fun _ ↦ by positivity) (Eventually.of_forall fun _ hy ↦ hsub hy)
      have h2 : ∫ y in unitPeriodicBox 2, ‖u (x₀ + y)‖ ^ 4 = L4 ^ 4 := by
        rw [← hL4_pow4]
        simpa only [Function.comp_def, add_comm x₀, periodicBox_one] using
          (hu_per.norm.comp (fun t ↦ t ^ 4)).setIntegral_periodicBox_add_right zero_lt_one x₀
      exact h1.trans_eq h2
    have hl2_box : ∫ y in periodicBox 2 R, ‖u (x₀ + y)‖ ^ 2 ≤ R * L4 ^ 2 := by
      refine le_of_sq_le_sq ?_ (by positivity)
      calc (∫ y in periodicBox 2 R, ‖u (x₀ + y)‖ ^ 2) ^ 2
          ≤ R ^ 2 * L4 ^ 4 := hcs.trans (mul_le_mul_of_nonneg_left hu4_le (sq_nonneg R))
        _ = (R * L4 ^ 2) ^ 2 := by ring
    have hstep := hC₀ u hu_per hu_cd x₀ hR hR1
    have hmul : R⁻¹ ^ 2 * ∫ y in periodicBox 2 R, ‖u (x₀ + y)‖ ^ 2 ≤ R⁻¹ * L4 ^ 2 := by
      calc R⁻¹ ^ 2 * ∫ y in periodicBox 2 R, ‖u (x₀ + y)‖ ^ 2
          ≤ R⁻¹ ^ 2 * (R * L4 ^ 2) := mul_le_mul_of_nonneg_left hl2_box (by positivity)
        _ = R⁻¹ * L4 ^ 2 := by field_simp [hR.ne']
    exact hstep.trans (mul_le_mul_of_nonneg_left (add_le_add_left hmul _) hC₀_pos.le)
  have hsq_le : ‖u x₀‖ ^ 2 ≤ 2 * C₀ * (H2 ^ (1 / 3 : ℝ) * L4 ^ (4 / 3 : ℝ) + L4 ^ 2) := by
    by_cases hH2L : H2 ≤ L4 ^ 2
    · have h1 := hloc_le zero_lt_one le_rfl
      rw [inv_one, one_pow, one_mul, one_mul] at h1
      have hnn : 0 ≤ H2 ^ (1 / 3 : ℝ) * L4 ^ (4 / 3 : ℝ) :=
        mul_nonneg (Real.rpow_nonneg hH2_nn _) (Real.rpow_nonneg hL4_nn _)
      nlinarith
    · push Not at hH2L
      rcases eq_or_lt_of_le hL4_nn with hL4_eq | hL4_pos
      · have h0 : ∫ x in unitPeriodicBox 2, ‖u x‖ ^ (4 : ℝ) = 0 := by
          rw [← unitLpNorm_rpow (by positivity), show unitLpNorm 4 u = 0 from hL4_eq.symm]
          norm_num
        have hu0 := eq_zero_of_setIntegral_rpow_eq_zero hu_per hu_cd.continuous
          (by norm_num : (0 : ℝ) < 4) h0 x₀
        rw [hu0, norm_zero, zero_pow two_ne_zero]
        exact mul_nonneg (by positivity) (add_nonneg
          (mul_nonneg (Real.rpow_nonneg hH2_nn _) (Real.rpow_nonneg hL4_nn _)) (sq_nonneg L4))
      · set R : ℝ := (L4 ^ 2 / H2) ^ (1 / 3 : ℝ)
        have hL4_sq_pos : 0 < L4 ^ 2 := sq_pos_of_pos hL4_pos
        have hH2_pos : 0 < H2 := hL4_sq_pos.trans hH2L
        have hR_pos : 0 < R := Real.rpow_pos_of_pos (div_pos hL4_sq_pos hH2_pos) _
        have hR_le : R ≤ 1 := Real.rpow_le_one (div_nonneg (sq_nonneg L4) hH2_nn)
          ((div_le_one hH2_pos).mpr hH2L.le) (by positivity)
        have hR_eq : R = L4 ^ (2 / 3 : ℝ) / H2 ^ (1 / 3 : ℝ) := by
          simp only [R]
          rw [Real.div_rpow (sq_nonneg L4) hH2_nn, ← Real.rpow_natCast L4 2, ← Real.rpow_mul hL4_nn]
          norm_num
        have h1 := hloc_le hR_pos hR_le
        have hL4_ne : L4 ^ (2 / 3 : ℝ) ≠ 0 := (Real.rpow_pos_of_pos hL4_pos _).ne'
        have hH23_ne : H2 ^ (2 / 3 : ℝ) ≠ 0 := (Real.rpow_pos_of_pos hH2_pos _).ne'
        have hterm1 : R⁻¹ * L4 ^ 2 = H2 ^ (1 / 3 : ℝ) * L4 ^ (4 / 3 : ℝ) := by
          rw [hR_eq, inv_div, div_mul_eq_mul_div,
            show L4 ^ 2 = L4 ^ (2 / 3 : ℝ) * L4 ^ (4 / 3 : ℝ) by
              rw [← Real.rpow_add hL4_pos, show (2 / 3 : ℝ) + 4 / 3 = (2 : ℕ) by norm_num,
                Real.rpow_natCast]]
          field_simp [hL4_ne]
        have hterm2 : R ^ 2 * H2 = H2 ^ (1 / 3 : ℝ) * L4 ^ (4 / 3 : ℝ) := by
          have hL4_sq : (L4 ^ (2 / 3 : ℝ)) ^ 2 = L4 ^ (4 / 3 : ℝ) := by
            rw [← Real.rpow_natCast _ 2, ← Real.rpow_mul hL4_nn]; norm_num
          have hH2_sq : (H2 ^ (1 / 3 : ℝ)) ^ 2 = H2 ^ (2 / 3 : ℝ) := by
            rw [← Real.rpow_natCast _ 2, ← Real.rpow_mul hH2_nn]; norm_num
          have hH2_split : H2 = H2 ^ (2 / 3 : ℝ) * H2 ^ (1 / 3 : ℝ) := by
            rw [← Real.rpow_add hH2_pos, show (2 / 3 : ℝ) + 1 / 3 = 1 by norm_num, Real.rpow_one]
          calc R ^ 2 * H2
              = (L4 ^ (4 / 3 : ℝ) / H2 ^ (2 / 3 : ℝ)) * (H2 ^ (2 / 3 : ℝ) * H2 ^ (1 / 3 : ℝ)) := by
                rw [hR_eq, div_pow, hL4_sq, hH2_sq, ← hH2_split]
            _ = H2 ^ (1 / 3 : ℝ) * L4 ^ (4 / 3 : ℝ) := by field_simp [hH23_ne]
        rw [hterm1, hterm2] at h1
        nlinarith
  have hsqrt := Real.sqrt_le_sqrt hsq_le
  rw [Real.sqrt_sq (norm_nonneg _), Real.sqrt_mul (by positivity)] at hsqrt
  refine hsqrt.trans (mul_le_mul_of_nonneg_left ?_ (Real.sqrt_nonneg _))
  rw [Real.sqrt_eq_rpow]
  refine (rpow_add_subadditive
    (mul_nonneg (Real.rpow_nonneg hH2_nn _) (Real.rpow_nonneg hL4_nn _)) (sq_nonneg L4)
    (by positivity) (by norm_num)).trans (le_of_eq ?_)
  rw [Real.mul_rpow (Real.rpow_nonneg hH2_nn _) (Real.rpow_nonneg hL4_nn _),
    ← Real.rpow_mul hH2_nn, ← Real.rpow_mul hL4_nn, ← Real.sqrt_eq_rpow, Real.sqrt_sq hL4_nn]
  norm_num

/-- Zero-mean planar supercritical `L^∞`–`L⁴`–`H²` inequality on `unitPeriodicBox 2`:
`‖u‖_{L^∞} ≤ C * ‖D² u‖_{L²}^{1/3} * ‖u‖_{L⁴}^{2/3}`,
expressed via `unitSupNorm`, `unitSobolevEnergy`, and `unitLpNorm`. -/
theorem exists_unitSupNorm_le_h2_l4_of_zeroMean {k : ℕ} :
    ∃ C > 0, ∀ (u : EuclideanSpace ℝ (Fin 2) → EuclideanSpace ℝ (Fin k)),
      IsPeriodicZeroMean 1 u → ContDiff ℝ 2 u → unitSupNorm u ≤
          C * unitSobolevEnergy 2 u ^ (1 / 6 : ℝ) * unitLpNorm 4 u ^ (2 / 3 : ℝ) := by
  obtain ⟨C₁, hC₁_pos, hC₁⟩ := exists_unitSupNorm_le_h2_l4 (k := k)
  obtain ⟨C₂, hC₂_pos, hC₂⟩ := exists_unitLpNorm_two_mul_le_of_zeroMean (k := k) (m := 2)
    (by norm_num)
  let K : ℝ := C₂ * (1 / (2 * Real.pi)) ^ (3 / 2 : ℝ)
  have hK_pos : 0 < K := by positivity
  refine ⟨C₁ * (1 + K ^ (1 / 3 : ℝ)), by positivity, fun u hu_zm hu_cd ↦ ?_⟩
  have hH0_nn := unitSobolevEnergy_nonneg 0 u; have hH1_nn := unitSobolevEnergy_nonneg 1 u
  have hH2_nn := unitSobolevEnergy_nonneg 2 u; have hL4_nn := unitLpNorm_nonneg 4 u
  have hL4_le : unitLpNorm 4 u ≤ K * unitSobolevEnergy 2 u ^ (1 / 2 : ℝ) := by
    have h2 := hC₂ u hu_zm (hu_cd.of_le one_le_two)
    simp only [Nat.cast_ofNat] at h2
    rw [show (2 * (2 : ℝ)) = 4 by norm_num, show ((2 : ℝ) - 1) / 4 = 1 / 4 by norm_num] at h2
    have hpw1 := unitSobolevEnergy_le_of_zeroMean (r := 1) (K := 2) one_le_two hu_zm hu_cd
    have hpw0 := unitSobolevEnergy_le_of_zeroMean (r := 0) (K := 2) zero_le_two hu_zm hu_cd
    have h14 : unitSobolevEnergy 1 u ^ (1 / 4 : ℝ) ≤
        (1 / (2 * Real.pi)) ^ (1 / 2 : ℝ) * unitSobolevEnergy 2 u ^ (1 / 4 : ℝ) := by
      have h := Real.rpow_le_rpow hH1_nn hpw1 (by positivity : 0 ≤ (1 / 4 : ℝ))
      rw [show 2 - 1 = 1 by rfl, pow_one, Real.mul_rpow (by positivity) hH2_nn,
        show (1 / (2 * Real.pi) ^ 2) ^ (1 / 4 : ℝ) = (1 / (2 * Real.pi)) ^ (1 / 2 : ℝ) by
          rw [show 1 / (2 * Real.pi) ^ 2 = (1 / (2 * Real.pi)) ^ (2 : ℕ) by ring,
            ← Real.rpow_natCast _ 2, ← Real.rpow_mul (by positivity)]; norm_num] at h
      exact h
    have h04 : unitSobolevEnergy 0 u ^ (1 / 4 : ℝ) ≤
        (1 / (2 * Real.pi)) * unitSobolevEnergy 2 u ^ (1 / 4 : ℝ) := by
      have h := Real.rpow_le_rpow hH0_nn hpw0 (by positivity : 0 ≤ (1 / 4 : ℝ))
      rw [Nat.sub_zero, Real.mul_rpow (by positivity) hH2_nn,
        show ((1 / (2 * Real.pi) ^ 2) ^ 2) ^ (1 / 4 : ℝ) = 1 / (2 * Real.pi) by
          rw [show (1 / (2 * Real.pi) ^ 2) ^ 2 = (1 / (2 * Real.pi)) ^ (4 : ℕ) by ring,
            ← Real.rpow_natCast _ 4, ← Real.rpow_mul (by positivity)]; norm_num] at h
      exact h
    calc unitLpNorm 4 u
        ≤ C₂ * ((1 / (2 * Real.pi)) ^ (1 / 2 : ℝ) * unitSobolevEnergy 2 u ^ (1 / 4 : ℝ)) *
            ((1 / (2 * Real.pi)) * unitSobolevEnergy 2 u ^ (1 / 4 : ℝ)) :=
          h2.trans (mul_le_mul (mul_le_mul_of_nonneg_left h14 hC₂_pos.le) h04
            (Real.rpow_nonneg hH0_nn _) (by positivity))
      _ = C₂ * ((1 / (2 * Real.pi)) ^ (1 / 2 : ℝ) * (1 / (2 * Real.pi))) *
            (unitSobolevEnergy 2 u ^ (1 / 4 : ℝ) * unitSobolevEnergy 2 u ^ (1 / 4 : ℝ)) := by ring
      _ = K * unitSobolevEnergy 2 u ^ (1 / 2 : ℝ) := by
          have hpi : (1 / (2 * Real.pi)) ^ (1 / 2 : ℝ) * (1 / (2 * Real.pi)) =
              (1 / (2 * Real.pi)) ^ (3 / 2 : ℝ) := by
            rw [show (3 / 2 : ℝ) = (1 / 2 : ℝ) + 1 by norm_num,
              Real.rpow_add (by positivity : 0 < 1 / (2 * Real.pi)), Real.rpow_one]
          have hh : unitSobolevEnergy 2 u ^ (1 / 4 : ℝ) * unitSobolevEnergy 2 u ^ (1 / 4 : ℝ) =
              unitSobolevEnergy 2 u ^ (1 / 2 : ℝ) := by
            rcases eq_or_lt_of_le hH2_nn with h0 | hpos
            · rw [← h0]; norm_num
            · rw [← Real.rpow_add hpos]; norm_num
          rw [hpi, hh]
  have hL4_abs : unitLpNorm 4 u ≤
      K ^ (1 / 3 : ℝ) * unitSobolevEnergy 2 u ^ (1 / 6 : ℝ) * unitLpNorm 4 u ^ (2 / 3 : ℝ) := by
    rcases eq_or_lt_of_le hL4_nn with h0 | hpos
    · rw [← h0]; positivity
    · have h13 := Real.rpow_le_rpow hL4_nn hL4_le (by positivity : 0 ≤ (1 / 3 : ℝ))
      rw [Real.mul_rpow hK_pos.le (Real.rpow_nonneg hH2_nn _), ← Real.rpow_mul hH2_nn,
        show (1 / 2 : ℝ) * (1 / 3 : ℝ) = 1 / 6 by norm_num] at h13
      calc unitLpNorm 4 u
          = unitLpNorm 4 u ^ (1 / 3 : ℝ) * unitLpNorm 4 u ^ (2 / 3 : ℝ) := by
            rw [← Real.rpow_add hpos, show (1 / 3 : ℝ) + 2 / 3 = 1 by norm_num, Real.rpow_one]
        _ ≤ _ := mul_le_mul_of_nonneg_right h13 (Real.rpow_nonneg hL4_nn _)
  calc unitSupNorm u ≤ C₁ * (unitSobolevEnergy 2 u ^ (1 / 6 : ℝ) * unitLpNorm 4 u ^ (2 / 3 : ℝ) +
          unitLpNorm 4 u) := hC₁ u hu_zm.1 hu_cd
    _ ≤ C₁ * (unitSobolevEnergy 2 u ^ (1 / 6 : ℝ) * unitLpNorm 4 u ^ (2 / 3 : ℝ) +
          K ^ (1 / 3 : ℝ) * unitSobolevEnergy 2 u ^ (1 / 6 : ℝ) * unitLpNorm 4 u ^ (2 / 3 : ℝ)) :=
        mul_le_mul_of_nonneg_left (add_le_add le_rfl hL4_abs) hC₁_pos.le
    _ = _ := by ring

private lemma unitLpNorm_two_mul_le_sup_mul_l4 {k : ℕ} {m : ℝ} (hm : 2 < m)
    {u : EuclideanSpace ℝ (Fin 2) → EuclideanSpace ℝ (Fin k)} (hu_cd : ContDiff ℝ 2 u) :
    unitLpNorm (2 * m) u ≤
      unitSupNorm u ^ ((m - 2) / m) * unitLpNorm 4 u ^ (2 / m) := by
  have hm_pos : 0 < m := by linarith
  have h2m_pos : 0 < 2 * m := by positivity
  have hsup_nn := unitSupNorm_nonneg u; have hL4_nn := unitLpNorm_nonneg 4 u
  have hdom : ∫ x in unitPeriodicBox 2, ‖u x‖ ^ (2 * m) ≤
      unitSupNorm u ^ (2 * m - 4) * ∫ x in unitPeriodicBox 2, ‖u x‖ ^ (4 : ℝ) := by
    rw [← integral_const_mul]
    refine setIntegral_mono_on
      (integrableOn_box (hu_cd.continuous.norm.rpow_const fun _ ↦ Or.inr h2m_pos.le))
      ((integrableOn_box (hu_cd.continuous.norm.rpow_const fun _ ↦ Or.inr (by norm_num))).const_mul
        _)
      (measurableSet_unitPeriodicBox 2) fun x hx ↦ ?_
    rcases eq_or_lt_of_le (norm_nonneg (u x)) with h0 | hpos
    · rw [← h0, Real.zero_rpow h2m_pos.ne', Real.zero_rpow (by norm_num : (4 : ℝ) ≠ 0), mul_zero]
    · have hexp_nn : (0 : ℝ) ≤ 2 * m - 4 := by linarith
      have hsup_le : ‖u x‖ ≤ unitSupNorm u := norm_le_periodicSupNorm_of_mem hu_cd.continuous hx
      have hsplit : ‖u x‖ ^ (2 * m) = ‖u x‖ ^ (2 * m - 4) * ‖u x‖ ^ (4 : ℝ) := by
        rw [← Real.rpow_add hpos]; congr 1; ring
      rw [hsplit]
      exact mul_le_mul_of_nonneg_right (Real.rpow_le_rpow (norm_nonneg _) hsup_le hexp_nn)
        (Real.rpow_nonneg (norm_nonneg _) 4)
  rw [← unitLpNorm_rpow (by norm_num : (0 : ℝ) < 4)] at hdom
  rw [unitLpNorm_def, periodicLpNorm_def, periodicBox_one]
  refine (Real.rpow_le_rpow (integral_nonneg fun x ↦ Real.rpow_nonneg (norm_nonneg _) _) hdom
    (by positivity : 0 ≤ 1 / (2 * m))).trans (le_of_eq ?_)
  rw [Real.mul_rpow (Real.rpow_nonneg hsup_nn _) (Real.rpow_nonneg hL4_nn _),
    ← Real.rpow_mul hsup_nn, ← Real.rpow_mul hL4_nn]
  congr 2 <;> field_simp [hm_pos.ne'] <;> ring

/-- Zero-mean `m`-uniform planar `L^{2m}`–`L⁴`–`H²` interpolation (`m > 2`, `a = (m - 2) / (3m)`):
`‖u‖_{L^{2m}(V_2)} ≤ C^{3a} * (H_2(u)^{1/2})^a * ‖u‖_{L⁴(V_2)}^{1 - a}`. -/
theorem exists_unitLpNorm_two_mul_le_h2_l4_of_zeroMean {k : ℕ} : ∃ C > 0, ∀ {m : ℝ}, 2 < m →
      ∀ (u : EuclideanSpace ℝ (Fin 2) → EuclideanSpace ℝ (Fin k)),
        IsPeriodicZeroMean 1 u → ContDiff ℝ 2 u →
          let a : ℝ := (m - 2) / (3 * m)
          unitLpNorm (2 * m) u ≤ C ^ (3 * a) * (unitSobolevEnergy 2 u ^ (1 / 2 : ℝ)) ^ a *
              unitLpNorm 4 u ^ (1 - a) := by
  obtain ⟨C, hC_pos, hC⟩ := exists_unitSupNorm_le_h2_l4_of_zeroMean (k := k)
  refine ⟨C, hC_pos, fun {m} hm u hu_zm hu_cd ↦ ?_⟩
  intro a
  have hm_pos : 0 < m := by linarith
  have h3a : 3 * a = (m - 2) / m := by simp only [a]; field_simp [hm_pos.ne']
  have h3a_pos : 0 < 3 * a := by rw [h3a]; exact div_pos (by linarith) hm_pos
  have hH2_nn := unitSobolevEnergy_nonneg 2 u; have hL4_nn := unitLpNorm_nonneg 4 u
  have hsup := Real.rpow_le_rpow (unitSupNorm_nonneg u) (hC u hu_zm hu_cd) h3a_pos.le
  rw [Real.mul_rpow (mul_nonneg hC_pos.le (Real.rpow_nonneg hH2_nn _))
      (Real.rpow_nonneg hL4_nn _), Real.mul_rpow hC_pos.le (Real.rpow_nonneg hH2_nn _),
    ← Real.rpow_mul hH2_nn, ← Real.rpow_mul hL4_nn] at hsup
  calc unitLpNorm (2 * m) u
      ≤ unitSupNorm u ^ (3 * a) * unitLpNorm 4 u ^ (2 / m) := by
        rw [h3a]; exact unitLpNorm_two_mul_le_sup_mul_l4 hm hu_cd
    _ ≤ (C ^ (3 * a) * unitSobolevEnergy 2 u ^ ((1 / 6 : ℝ) * (3 * a)) *
          unitLpNorm 4 u ^ ((2 / 3 : ℝ) * (3 * a))) * unitLpNorm 4 u ^ (2 / m) :=
        mul_le_mul_of_nonneg_right hsup (Real.rpow_nonneg hL4_nn _)
    _ = C ^ (3 * a) * (unitSobolevEnergy 2 u ^ (1 / 2 : ℝ)) ^ a * unitLpNorm 4 u ^ (1 - a) := by
        rw [← Real.rpow_mul hH2_nn, show (1 / 6 : ℝ) * (3 * a) = (1 / 2 : ℝ) * a by ring,
          mul_assoc (C ^ (3 * a) * _)]
        congr 1
        rcases eq_or_lt_of_le hL4_nn with h0 | hpos
        · have h2m_ne : (2 / m : ℝ) ≠ 0 := (div_pos zero_lt_two hm_pos).ne'
          have h1a_ne : (1 - a : ℝ) ≠ 0 := by
            have : a < 1 := by simp only [a]; rw [div_lt_one (by positivity)]; linarith
            linarith
          rw [← h0, Real.zero_rpow h2m_ne, mul_zero, Real.zero_rpow h1a_ne]
        · rw [← Real.rpow_add hpos]; congr 1; simp only [a]; field_simp [hm_pos.ne']; ring

/-- Arbitrary-mean `m`-uniform planar `L^{2m}`–`L⁴`–`H²` interpolation (`m > 2`,
`a = (m - 2) / (3m)`):
`‖u‖_{L^{2m}(V_2)} ≤ C^{3a} * ((H_2(u)^{1/2})^a * ‖u‖_{L⁴(V_2)}^{1 - a} + ‖u‖_{L⁴(V_2)})`. -/
theorem exists_unitLpNorm_two_mul_le_h2_l4 {k : ℕ} : ∃ C > 0, ∀ {m : ℝ}, 2 < m →
      ∀ (u : EuclideanSpace ℝ (Fin 2) → EuclideanSpace ℝ (Fin k)),
        IsSpatiallyPeriodic 1 u → ContDiff ℝ 2 u →
          let a : ℝ := (m - 2) / (3 * m)
          unitLpNorm (2 * m) u ≤ C ^ (3 * a) * ((unitSobolevEnergy 2 u ^ (1 / 2 : ℝ)) ^ a *
              unitLpNorm 4 u ^ (1 - a) + unitLpNorm 4 u) := by
  obtain ⟨C, hC_pos, hC⟩ := exists_unitSupNorm_le_h2_l4 (k := k)
  refine ⟨C, hC_pos, fun {m} hm u hu_per hu_cd ↦ ?_⟩
  intro a
  have hm_pos : 0 < m := by linarith
  have h3a : 3 * a = (m - 2) / m := by simp only [a]; field_simp [hm_pos.ne']
  have h3a_pos : 0 < 3 * a := by rw [h3a]; exact div_pos (by linarith) hm_pos
  have h3a_le : 3 * a ≤ 1 := by rw [h3a]; rw [div_le_one hm_pos]; linarith
  have hH2_nn := unitSobolevEnergy_nonneg 2 u; have hL4_nn := unitLpNorm_nonneg 4 u
  have hX_nn : 0 ≤ unitSobolevEnergy 2 u ^ (1 / 6 : ℝ) * unitLpNorm 4 u ^ (2 / 3 : ℝ) :=
    mul_nonneg (Real.rpow_nonneg hH2_nn _) (Real.rpow_nonneg hL4_nn _)
  have hsup : unitSupNorm u ^ (3 * a) ≤
      C ^ (3 * a) * (unitSobolevEnergy 2 u ^ ((1 / 6 : ℝ) * (3 * a)) *
        unitLpNorm 4 u ^ ((2 / 3 : ℝ) * (3 * a)) + unitLpNorm 4 u ^ (3 * a)) := by
    have h1 := Real.rpow_le_rpow (unitSupNorm_nonneg u) (hC u hu_per hu_cd) h3a_pos.le
    rw [Real.mul_rpow hC_pos.le (add_nonneg hX_nn hL4_nn)] at h1
    have h2 := rpow_add_subadditive hX_nn hL4_nn h3a_pos.le h3a_le
    rw [Real.mul_rpow (Real.rpow_nonneg hH2_nn _) (Real.rpow_nonneg hL4_nn _),
      ← Real.rpow_mul hH2_nn, ← Real.rpow_mul hL4_nn] at h2
    exact h1.trans (mul_le_mul_of_nonneg_left h2 (Real.rpow_nonneg hC_pos.le _))
  calc unitLpNorm (2 * m) u
      ≤ unitSupNorm u ^ (3 * a) * unitLpNorm 4 u ^ (2 / m) := by
        rw [h3a]; exact unitLpNorm_two_mul_le_sup_mul_l4 hm hu_cd
    _ ≤ (C ^ (3 * a) * (unitSobolevEnergy 2 u ^ ((1 / 6 : ℝ) * (3 * a)) *
          unitLpNorm 4 u ^ ((2 / 3 : ℝ) * (3 * a)) + unitLpNorm 4 u ^ (3 * a))) *
            unitLpNorm 4 u ^ (2 / m) := mul_le_mul_of_nonneg_right hsup (Real.rpow_nonneg hL4_nn _)
    _ = C ^ (3 * a) * ((unitSobolevEnergy 2 u ^ (1 / 2 : ℝ)) ^ a *
          unitLpNorm 4 u ^ (1 - a) + unitLpNorm 4 u) := by
        rw [mul_assoc, add_mul, mul_assoc (unitSobolevEnergy 2 u ^ _), ← Real.rpow_mul hH2_nn,
          show (1 / 6 : ℝ) * (3 * a) = (1 / 2 : ℝ) * a by ring]
        congr 1; congr 1
        · congr 1
          rcases eq_or_lt_of_le hL4_nn with h0 | hpos
          · have h2m_ne : (2 / m : ℝ) ≠ 0 := (div_pos zero_lt_two hm_pos).ne'
            have h1a_ne : (1 - a : ℝ) ≠ 0 := by
              have : a < 1 := by simp only [a]; rw [div_lt_one (by positivity)]; linarith
              linarith
            rw [← h0, Real.zero_rpow h2m_ne, mul_zero, Real.zero_rpow h1a_ne]
          · rw [← Real.rpow_add hpos]; congr 1; simp only [a]; field_simp [hm_pos.ne']; ring
        · rcases eq_or_lt_of_le hL4_nn with h0 | hpos
          · rw [← h0, Real.zero_rpow (div_pos zero_lt_two hm_pos).ne', mul_zero]
          · rw [← Real.rpow_add hpos,
              show 3 * a + 2 / m = 1 by rw [h3a]; field_simp [hm_pos.ne']; ring, Real.rpow_one]

/-- Subcritical higher-order 2D periodic `L^{2m}` Sobolev interpolation on `unitPeriodicBox 2`:
for `m ≥ 1`, `l < K`, and `a = (m * l + m - 1) / (m * K)`, every zero-mean `C^K` field `B`
satisfies
`‖|∇^l B|_{HS}‖_{L^{2m}(V_2)} ≤ C * (H_K(B)^{1/2})^a * (H_0(B)^{1/2})^{1 - a}`. -/
theorem exists_unitLpNorm_iteratedGradHSNorm_le_of_zeroMean {k m l K : ℕ}
    (hm : 1 ≤ m) (hlK : l < K) :
    ∃ C > 0, ∀ (B : EuclideanSpace ℝ (Fin 2) → EuclideanSpace ℝ (Fin k)),
      IsPeriodicZeroMean 1 B → ContDiff ℝ K B →
        let a : ℝ := ((m : ℝ) * l + m - 1) / (m * K)
        unitLpNorm (2 * (m : ℝ)) (iteratedGradHSNorm l B) ≤
          C * (unitSobolevEnergy K B ^ (1 / 2 : ℝ)) ^ a *
            (unitSobolevEnergy 0 B ^ (1 / 2 : ℝ)) ^ (1 - a) := by
  obtain ⟨C₁, hC₁_pos, hC₁⟩ := exists_unitLpNorm_two_mul_le_of_zeroMean (k := k) hm
  refine ⟨((2 : ℝ) ^ l) ^ (1 / 2 : ℝ) * C₁, by positivity, fun B hB_zm hB_cd ↦ ?_⟩
  intro a
  have hm_pos : (0 : ℝ) < m := Nat.cast_pos.mpr (by omega)
  have hK_pos_nat : 1 ≤ K := by omega
  have hK_pos : (0 : ℝ) < K := Nat.cast_pos.mpr (by omega)
  have h2m_pos : 0 < 2 * (m : ℝ) := by positivity
  have hB_l : ContDiff ℝ l B := hB_cd.of_le (Nat.cast_le.mpr hlK.le)
  have hB_l1 : ContDiff ℝ (l + 1 : ℕ) B := hB_cd.of_le (Nat.cast_le.mpr hlK)
  have hpt : ∀ x, ‖iteratedGradHSNorm l B x‖ ^ (2 * m) ≤
      ((2 : ℝ) ^ l) ^ m * ∑ α : Fin l → Fin 2, ‖multiPartialDeriv α B x‖ ^ (2 * m) := fun x ↦ by
    rw [Real.norm_eq_abs, abs_of_nonneg (iteratedGradHSNorm_nonneg l B x), pow_mul,
      sq_iteratedGradHSNorm, iteratedGradHSNormSq_def]
    obtain ⟨α₀, _, hα₀⟩ := Finset.exists_max_image (Finset.univ : Finset (Fin l → Fin 2))
      (fun α ↦ ‖multiPartialDeriv α B x‖ ^ 2) Finset.univ_nonempty
    have hsum_le : ∑ α : Fin l → Fin 2, ‖multiPartialDeriv α B x‖ ^ 2 ≤
        (2 : ℝ) ^ l * ‖multiPartialDeriv α₀ B x‖ ^ 2 := by
      calc ∑ α : Fin l → Fin 2, ‖multiPartialDeriv α B x‖ ^ 2
          ≤ ∑ _α : Fin l → Fin 2, ‖multiPartialDeriv α₀ B x‖ ^ 2 :=
            Finset.sum_le_sum fun α _ ↦ hα₀ α (Finset.mem_univ α)
        _ = (2 : ℝ) ^ l * ‖multiPartialDeriv α₀ B x‖ ^ 2 := by
            simp [Finset.sum_const, Fintype.card_fin]
    calc (∑ α : Fin l → Fin 2, ‖multiPartialDeriv α B x‖ ^ 2) ^ m
        ≤ ((2 : ℝ) ^ l * ‖multiPartialDeriv α₀ B x‖ ^ 2) ^ m :=
          pow_le_pow_left₀ (Finset.sum_nonneg fun _ _ ↦ sq_nonneg _) hsum_le m
      _ = ((2 : ℝ) ^ l) ^ m * ‖multiPartialDeriv α₀ B x‖ ^ (2 * m) := by rw [mul_pow, pow_mul]
      _ ≤ ((2 : ℝ) ^ l) ^ m * ∑ α : Fin l → Fin 2, ‖multiPartialDeriv α B x‖ ^ (2 * m) :=
          mul_le_mul_of_nonneg_left
            (Finset.single_le_sum (f := fun α ↦ ‖multiPartialDeriv α B x‖ ^ (2 * m))
              (fun _ _ ↦ by positivity) (Finset.mem_univ α₀)) (by positivity)
  have hα_cd : ∀ α : Fin l → Fin 2, ContDiff ℝ 1 (multiPartialDeriv α B) := fun α ↦ by
    have hcast : ((l + 1 : ℕ) : WithTop ℕ∞) = (1 : WithTop ℕ∞) + l := by norm_cast; omega
    exact (hcast ▸ hB_l1).boxMultiPartialDeriv α
  have hα_int : ∀ α : Fin l → Fin 2, ∫ x in unitPeriodicBox 2, ‖multiPartialDeriv α B x‖ ^ (2 * m) ≤
        C₁ ^ (2 * m) * unitSobolevEnergy (l + 1) B ^ (m - 1) *
          unitSobolevEnergy 0 (multiPartialDeriv α B) := fun α ↦ by
    have hα_zm : IsPeriodicZeroMean 1 (multiPartialDeriv α B) := by
      rcases Nat.eq_zero_or_pos l with rfl | hl_pos
      · simpa using hB_zm
      · exact isPeriodicZeroMean_multiPartialDeriv zero_lt_one hl_pos α hB_zm.1 hB_l
    have h1 := Real.rpow_le_rpow (unitLpNorm_nonneg (2 * (m : ℝ)) _)
      (hC₁ (multiPartialDeriv α B) hα_zm (hα_cd α)) h2m_pos.le
    rw [unitLpNorm_rpow h2m_pos,
      setIntegral_congr_fun (measurableSet_unitPeriodicBox 2) fun x _ ↦ by
        rw [show (2 * (m : ℝ)) = ((2 * m : ℕ) : ℝ) by push_cast; ring, Real.rpow_natCast]] at h1
    have hH1_α := unitSobolevEnergy_nonneg 1 (multiPartialDeriv α B)
    have hH0_α := unitSobolevEnergy_nonneg 0 (multiPartialDeriv α B)
    rw [Real.mul_rpow (mul_nonneg hC₁_pos.le (Real.rpow_nonneg hH1_α _))
        (Real.rpow_nonneg hH0_α _), Real.mul_rpow hC₁_pos.le (Real.rpow_nonneg hH1_α _),
      ← Real.rpow_mul hH1_α, ← Real.rpow_mul hH0_α,
      show (((m : ℝ) - 1) / (2 * (m : ℝ))) * (2 * (m : ℝ)) = ((m - 1 : ℕ) : ℝ) by
        rw [div_mul_cancel₀ _ h2m_pos.ne', Nat.cast_sub hm, Nat.cast_one],
      show (1 / (2 * (m : ℝ))) * (2 * (m : ℝ)) = 1 by field_simp [h2m_pos.ne'],
      show (2 * (m : ℝ)) = ((2 * m : ℕ) : ℝ) by push_cast; ring,
      Real.rpow_natCast, Real.rpow_natCast, Real.rpow_one] at h1
    have hle_H1 : unitSobolevEnergy 1 (multiPartialDeriv α B) ≤ unitSobolevEnergy (l + 1) B := by
      rw [unitSobolevEnergy_succ_eq_sum_one l hB_l1]
      exact Finset.single_le_sum (f := fun β ↦ unitSobolevEnergy 1 (multiPartialDeriv β B))
        (fun _ _ ↦ unitSobolevEnergy_nonneg 1 _) (Finset.mem_univ α)
    exact h1.trans (mul_le_mul_of_nonneg_right
      (mul_le_mul_of_nonneg_left (pow_le_pow_left₀ hH1_α hle_H1 (m - 1)) (by positivity)) hH0_α)
  have hint_2m : ∫ x in unitPeriodicBox 2, ‖iteratedGradHSNorm l B x‖ ^ (2 * m) ≤
      ((2 : ℝ) ^ l) ^ m * C₁ ^ (2 * m) *
        (unitSobolevEnergy (l + 1) B ^ (m - 1) * unitSobolevEnergy l B) := by
    have hi_α : ∀ α : Fin l → Fin 2,
        IntegrableOn (fun x ↦ ‖multiPartialDeriv α B x‖ ^ (2 * m)) (unitPeriodicBox 2) volume :=
      fun α ↦ integrableOn_box ((hα_cd α).continuous.norm.pow (2 * m))
    calc ∫ x in unitPeriodicBox 2, ‖iteratedGradHSNorm l B x‖ ^ (2 * m) ≤ ∫ x in unitPeriodicBox 2,
            ((2 : ℝ) ^ l) ^ m * ∑ α : Fin l → Fin 2, ‖multiPartialDeriv α B x‖ ^ (2 * m) :=
          integral_mono (integrableOn_box (hB_l.continuous_iteratedGradHSNorm.norm.pow (2 * m)))
            ((integrable_finsetSum Finset.univ fun α _ ↦ hi_α α).const_mul _) hpt
      _ = ((2 : ℝ) ^ l) ^ m * ∑ α : Fin l → Fin 2,
            ∫ x in unitPeriodicBox 2, ‖multiPartialDeriv α B x‖ ^ (2 * m) := by
          rw [integral_const_mul, integral_finsetSum Finset.univ fun α _ ↦ hi_α α]
      _ ≤ ((2 : ℝ) ^ l) ^ m * ∑ α : Fin l → Fin 2,
            (C₁ ^ (2 * m) * unitSobolevEnergy (l + 1) B ^ (m - 1) *
              unitSobolevEnergy 0 (multiPartialDeriv α B)) :=
          mul_le_mul_of_nonneg_left (Finset.sum_le_sum fun α _ ↦ hα_int α) (by positivity)
      _ = _ := by
          rw [← Finset.mul_sum, ← unitSobolevEnergy_eq_sum_zero l hB_l]; ring
  set pK : ℕ := m * l + m - 1; set p0 : ℕ := m * K - pK
  have hp_le : pK ≤ m * K := by
    have h1 : l + 1 ≤ K := hlK; have h2 : m * (l + 1) ≤ m * K := Nat.mul_le_mul_left m h1
    have h3 : m * l + m = m * (l + 1) := by ring
    omega
  have hlog : (unitSobolevEnergy (l + 1) B ^ (m - 1) * unitSobolevEnergy l B) ^ K ≤
      unitSobolevEnergy K B ^ pK * unitSobolevEnergy 0 B ^ p0 := by
    have hlc1 := periodicSobolevEnergy_pow_le zero_lt_one (r := l + 1) (K := K) hlK hK_pos_nat
      hB_zm.1 hB_cd
    have hlc0 := periodicSobolevEnergy_pow_le zero_lt_one (r := l) (K := K) hlK.le hK_pos_nat
      hB_zm.1 hB_cd
    simp only [periodicSobolevEnergy_one] at hlc1 hlc0
    have hexpK : (l + 1) * (m - 1) + l = pK := by
      have : (l + 1) * (m - 1) + l + 1 = m * l + m := by zify [hm]; ring
      omega
    have hexp0 : (K - (l + 1)) * (m - 1) + (K - l) = p0 := by
      have h1 : 1 ≤ m * l + m := by nlinarith
      have h2 : (((K - (l + 1)) * (m - 1) + (K - l) + pK : ℕ) : ℤ) = ((m * K : ℕ) : ℤ) := by
        simp only [pK]
        push_cast [Nat.cast_sub hm, Nat.cast_sub hlK.le, Nat.cast_sub hlK, Nat.cast_sub h1]
        ring
      have h3 : (K - (l + 1)) * (m - 1) + (K - l) + pK = m * K := Int.ofNat.inj h2
      omega
    calc (unitSobolevEnergy (l + 1) B ^ (m - 1) * unitSobolevEnergy l B) ^ K
        = (unitSobolevEnergy (l + 1) B ^ K) ^ (m - 1) * unitSobolevEnergy l B ^ K := by
          rw [mul_pow, ← pow_mul, ← pow_mul, mul_comm (m - 1) K]
      _ ≤ (unitSobolevEnergy K B ^ (l + 1) * unitSobolevEnergy 0 B ^ (K - (l + 1))) ^ (m - 1) *
            (unitSobolevEnergy K B ^ l * unitSobolevEnergy 0 B ^ (K - l)) :=
          mul_le_mul (pow_le_pow_left₀ (pow_nonneg (unitSobolevEnergy_nonneg _ B) _) hlc1 _)
            hlc0 (pow_nonneg (unitSobolevEnergy_nonneg _ B) _) (by
              exact pow_nonneg (mul_nonneg (pow_nonneg (unitSobolevEnergy_nonneg _ B) _)
                (pow_nonneg (unitSobolevEnergy_nonneg _ B) _)) _)
      _ = unitSobolevEnergy K B ^ ((l + 1) * (m - 1) + l) *
            unitSobolevEnergy 0 B ^ ((K - (l + 1)) * (m - 1) + (K - l)) := by
          rw [mul_pow, ← pow_mul, ← pow_mul]; ring
      _ = _ := by rw [hexpK, hexp0]
  have hHK_nn := unitSobolevEnergy_nonneg K B; have hH0_nn := unitSobolevEnergy_nonneg 0 B
  have hprod_le : unitSobolevEnergy (l + 1) B ^ (m - 1) * unitSobolevEnergy l B ≤
      unitSobolevEnergy K B ^ ((pK : ℝ) / K) * unitSobolevEnergy 0 B ^ ((p0 : ℝ) / K) := by
    have hnn_lhs : 0 ≤ unitSobolevEnergy (l + 1) B ^ (m - 1) * unitSobolevEnergy l B :=
      mul_nonneg (pow_nonneg (unitSobolevEnergy_nonneg _ B) _) (unitSobolevEnergy_nonneg _ B)
    have hr := Real.rpow_le_rpow (pow_nonneg hnn_lhs K) hlog (by positivity : 0 ≤ 1 / (K : ℝ))
    rw [← Real.rpow_natCast _ K, ← Real.rpow_mul hnn_lhs, mul_one_div_cancel hK_pos.ne',
      Real.rpow_one, Real.mul_rpow (pow_nonneg hHK_nn _) (pow_nonneg hH0_nn _),
      ← Real.rpow_natCast _ pK, ← Real.rpow_natCast _ p0,
      ← Real.rpow_mul hHK_nn, ← Real.rpow_mul hH0_nn, mul_one_div, mul_one_div] at hr
    exact hr
  have hfinal := hint_2m.trans (mul_le_mul_of_nonneg_left hprod_le (by positivity))
  have hpow_eq : ∫ x in unitPeriodicBox 2, ‖iteratedGradHSNorm l B x‖ ^ (2 * (m : ℝ)) =
      ∫ x in unitPeriodicBox 2, ‖iteratedGradHSNorm l B x‖ ^ (2 * m) :=
    setIntegral_congr_fun (measurableSet_unitPeriodicBox 2) fun x _ ↦ by
      rw [show (2 * (m : ℝ)) = ((2 * m : ℕ) : ℝ) by push_cast; ring, Real.rpow_natCast]
  rw [unitLpNorm_def, periodicLpNorm_def, periodicBox_one, hpow_eq]
  refine (Real.rpow_le_rpow (integral_nonneg fun _ ↦ by positivity) hfinal
    (by positivity : 0 ≤ 1 / (2 * (m : ℝ)))).trans (le_of_eq ?_)
  rw [Real.mul_rpow (by positivity)
      (mul_nonneg (Real.rpow_nonneg hHK_nn _) (Real.rpow_nonneg hH0_nn _)),
    Real.mul_rpow (by positivity) (by positivity),
    Real.mul_rpow (Real.rpow_nonneg hHK_nn _) (Real.rpow_nonneg hH0_nn _),
    ← Real.rpow_natCast ((2 : ℝ) ^ l) m, ← Real.rpow_mul (by positivity),
    ← Real.rpow_natCast C₁ (2 * m), ← Real.rpow_mul hC₁_pos.le,
    ← Real.rpow_mul hHK_nn, ← Real.rpow_mul hH0_nn, ← Real.rpow_mul hHK_nn, ← Real.rpow_mul hH0_nn,
    show (m : ℝ) * (1 / (2 * (m : ℝ))) = 1 / 2 by field_simp [hm_pos.ne'],
    show ((2 * m : ℕ) : ℝ) * (1 / (2 * (m : ℝ))) = 1 by push_cast; field_simp [hm_pos.ne'],
    Real.rpow_one, ← mul_assoc]
  have hpK_cast : (pK : ℝ) = (m : ℝ) * l + m - 1 := by
    have : 1 ≤ m * l + m := by nlinarith
    simp only [pK]; rw [Nat.cast_sub this]; push_cast; ring
  have hp0_cast : (p0 : ℝ) = (m : ℝ) * K - ((m : ℝ) * l + m - 1) := by
    simp only [p0]; rw [Nat.cast_sub hp_le, hpK_cast]; push_cast; ring
  congr 1
  · congr 1; congr 1
    rw [hpK_cast]; simp only [a]; field_simp [hm_pos.ne', hK_pos.ne']
  · congr 1
    rw [hp0_cast]; simp only [a]; field_simp [hm_pos.ne', hK_pos.ne']

end PlanarAgmonAndSupercritical

end PeriodicBox
