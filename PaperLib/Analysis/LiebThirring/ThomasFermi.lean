module

public import Mathlib.MeasureTheory.Measure.Lebesgue.VolumeOfBalls

import Mathlib.Analysis.MeanInequalities
import Mathlib.MeasureTheory.Constructions.HaarToSphere

/-!
# Semiclassical Thomas--Fermi Constant and Phase-Space Ball Integrals

This module develops the semiclassical Thomas--Fermi constant $C_d^{\mathrm{TF}}$, computes the
phase-space ball kinetic integral $(2\pi)^{-d} \int_{\|p\| \le 1} (1 - \|p\|^2)\,dp$ and its
rescaled negative-part counterpart, proves the exact scaling optimization giving
$C_d^{\mathrm{TF}} / M^{2/d}$, and proves the elementary Young-type weighted-sum infimum
identity $a b^x = \frac{x^x}{(1+x)^{1+x}} \inf_{\lambda > 0} \lambda^{-x}(a + \lambda b)^{1+x}$.

## Main declarations

* `LiebThirring.thomasFermiConst`, `LiebThirring.thomasFermiConst_pos`,
  `LiebThirring.thomasFermiConst_one`, `LiebThirring.thomasFermiConst_two`: the semiclassical
  Thomas--Fermi constant $C_d^{\mathrm{TF}}$, positivity for $d \ge 1$, and exact evaluations in
  dimensions $1$ and $2$.
* `LiebThirring.ballKineticIntegral`, `LiebThirring.ballKineticIntegral_eq`,
  `LiebThirring.ballKineticIntegral_pos`: the normalized unit-ball kinetic integral
  $(2\pi)^{-d} \int_{\|p\| \le 1} (1 - \|p\|^2)\,dp$ and its Gamma-function evaluation.
* `LiebThirring.integrable_min_zero_norm_sq_sub`, `LiebThirring.integral_min_zero_norm_sq_sub`:
  integrability and exact rescaled evaluation of $(2\pi)^{-d} \int_{\mathbb{R}^d}
  \min(0, \|p\|^2 - t^2)\,dp$.
* `LiebThirring.thomasFermi_opt_identity`, `LiebThirring.thomasFermi_le_of_forall_scaling`:
  exact scaling optimization yielding $C_d^{\mathrm{TF}} / M^{2/d}$.
* `LiebThirring.rpow_mul_le_weighted_sum`, `LiebThirring.rpow_mul_eq_weighted_sum_opt`,
  `LiebThirring.rpow_mul_eq_sInf_weighted_sum`: elementary Young/power infimum identity.

## References

* Robert Seiringer, Jan Philip Solovej, *A simple approach to Lieb--Thirring type inequalities*,
  arXiv:2303.04504 (2023) (source licensed under CC BY 4.0).
-/

@[expose] public section

noncomputable section

open MeasureTheory Metric Set
open scoped Real

namespace LiebThirring

/-! ### Thomas--Fermi Constant -/

section ThomasFermiConst

/-- The semiclassical Thomas--Fermi constant in dimension `d`:
$$C_d^{\mathrm{TF}} = 4\pi \frac{d}{d + 2} \Gamma\Bigl(1 + \frac{d}{2}\Bigr)^{2/d}.$$ -/
def thomasFermiConst (d : ℕ) : ℝ :=
  4 * Real.pi * ((d : ℝ) / ((d : ℝ) + 2)) * Real.Gamma (1 + (d : ℝ) / 2) ^ (2 / (d : ℝ))

/-- Definitional unfolding of `LiebThirring.thomasFermiConst`. -/
theorem thomasFermiConst_def (d : ℕ) :
    thomasFermiConst d =
      4 * Real.pi * ((d : ℝ) / ((d : ℝ) + 2)) * Real.Gamma (1 + (d : ℝ) / 2) ^ (2 / (d : ℝ)) :=
  rfl

/-- Positivity of `LiebThirring.thomasFermiConst` in dimension `d ≥ 1`. -/
theorem thomasFermiConst_pos {d : ℕ} (hd : 1 ≤ d) : 0 < thomasFermiConst d := by
  have hd_pos : (0 : ℝ) < d := Nat.cast_pos.mpr hd
  have hGamma : 0 < Real.Gamma (1 + (d : ℝ) / 2) := Real.Gamma_pos_of_pos (by positivity)
  rw [thomasFermiConst_def]
  positivity

/-- Exact one-dimensional evaluation: $C_1^{\mathrm{TF}} = \pi^2 / 3$. -/
theorem thomasFermiConst_one : thomasFermiConst 1 = Real.pi ^ 2 / 3 := by
  rw [thomasFermiConst_def]
  have hG : Real.Gamma (1 + (1 : ℝ) / 2) = (1 / 2 : ℝ) * Real.sqrt Real.pi := by
    rw [add_comm, Real.Gamma_add_one (by norm_num), Real.Gamma_one_half_eq]
  rw [Nat.cast_one, hG]
  norm_num [Real.rpow_two]
  ring_nf
  rw [Real.sq_sqrt Real.pi_pos.le]
  ring

/-- Exact two-dimensional evaluation: $C_2^{\mathrm{TF}} = 2\pi$. -/
theorem thomasFermiConst_two : thomasFermiConst 2 = 2 * Real.pi := by
  rw [thomasFermiConst_def]
  have hG : Real.Gamma (1 + ((2 : ℕ) : ℝ) / 2) = 1 := by
    rw [show (1 : ℝ) + ((2 : ℕ) : ℝ) / 2 = ((1 : ℕ) : ℝ) + 1 by norm_num,
      Real.Gamma_nat_eq_factorial]
    norm_num
  rw [hG]
  norm_num
  ring

end ThomasFermiConst

/-! ### Phase-Space Ball Kinetic Integral -/

section BallKineticIntegral

/-- The normalized phase-space unit-ball kinetic integral in dimension `d`:
$$(2\pi)^{-d} \int_{\|p\| \le 1} (1 - \|p\|^2)\,dp.$$ -/
def ballKineticIntegral (d : ℕ) : ℝ :=
  (2 * Real.pi) ^ (-(d : ℝ)) *
    ∫ p in Metric.closedBall (0 : EuclideanSpace ℝ (Fin d)) 1, (1 - ‖p‖ ^ 2)

/-- Definitional unfolding of `LiebThirring.ballKineticIntegral`. -/
theorem ballKineticIntegral_def (d : ℕ) :
    ballKineticIntegral d =
      (2 * Real.pi) ^ (-(d : ℝ)) *
        ∫ p in Metric.closedBall (0 : EuclideanSpace ℝ (Fin d)) 1, (1 - ‖p‖ ^ 2) :=
  rfl

private lemma volumeReal_unitBall_euclideanSpace {d : ℕ} (hd : 1 ≤ d) :
    (volume : Measure (EuclideanSpace ℝ (Fin d))).real (Metric.ball 0 1) =
      Real.sqrt Real.pi ^ d / Real.Gamma ((d : ℝ) / 2 + 1) := by
  have : Nonempty (Fin d) := ⟨⟨0, hd⟩⟩
  rw [Measure.real, EuclideanSpace.volume_ball, Fintype.card_fin]
  simp only [ENNReal.ofReal_one, one_pow, one_mul]
  have hGamma : 0 < Real.Gamma ((d : ℝ) / 2 + 1) := Real.Gamma_pos_of_pos (by positivity)
  exact ENNReal.toReal_ofReal (div_nonneg (pow_nonneg (Real.sqrt_nonneg _) _) hGamma.le)

private lemma integral_Ioc_sub_rpow_ball {d : ℕ} (hd : 1 ≤ d) {t : ℝ} (ht : 0 ≤ t) :
    ∫ y in Ioc (0 : ℝ) t, y ^ (d - 1) * (t ^ 2 - y ^ 2) =
      2 * t ^ (d + 2) / ((d : ℝ) * ((d : ℝ) + 2)) := by
  have hd_pos : (0 : ℝ) < d := Nat.cast_pos.mpr hd
  have hpow : ∀ y : ℝ, y ^ (d - 1) * (t ^ 2 - y ^ 2) = t ^ 2 * y ^ (d - 1) - y ^ (d + 1) := by
    intro y
    have h1 : y ^ (d - 1) * y ^ 2 = y ^ (d + 1) := by
      rw [← pow_add]
      congr 1
      omega
    linarith [show y ^ (d - 1) * (t ^ 2 - y ^ 2) = t ^ 2 * y ^ (d - 1) - y ^ (d - 1) * y ^ 2 by
      ring]
  simp_rw [hpow]
  rw [← intervalIntegral.integral_of_le ht,
    intervalIntegral.integral_sub
      ((Continuous.intervalIntegrable (by fun_prop) 0 t).const_mul _)
      (Continuous.intervalIntegrable (by fun_prop) 0 t),
    intervalIntegral.integral_const_mul, integral_pow, integral_pow]
  have h0_1 : (0 : ℝ) ^ (d - 1 + 1) = 0 := zero_pow (by omega)
  have h0_2 : (0 : ℝ) ^ (d + 1 + 1) = 0 := zero_pow (by omega)
  have hd1 : (d - 1 + 1 : ℕ) = d := by omega
  have hd2 : (d + 1 + 1 : ℕ) = d + 2 := by omega
  have hcast1 : ((d - 1 : ℕ) : ℝ) + 1 = (d : ℝ) := by exact_mod_cast Nat.sub_add_cancel hd
  have hcast2 : ((d + 1 : ℕ) : ℝ) + 1 = (d : ℝ) + 2 := by push_cast; ring
  rw [h0_1, h0_2, hd1, hd2, hcast1, hcast2]
  simp only [sub_zero]
  have hmul : t ^ 2 * t ^ d = t ^ (d + 2) := by rw [← pow_add, add_comm 2 d]
  calc
    t ^ 2 * (t ^ d / (d : ℝ)) - t ^ (d + 2) / ((d : ℝ) + 2)
      = t ^ (d + 2) / (d : ℝ) - t ^ (d + 2) / ((d : ℝ) + 2) := by rw [← mul_div_assoc, hmul]
    _ = 2 * t ^ (d + 2) / ((d : ℝ) * ((d : ℝ) + 2)) := by field_simp; ring

private lemma two_pi_neg_pow_mul_ball_prefactor {d : ℕ} (hd : 1 ≤ d) (s : ℝ) :
    (2 * Real.pi) ^ (-(d : ℝ)) *
        ((d : ℝ) * (Real.sqrt Real.pi ^ d / Real.Gamma ((d : ℝ) / 2 + 1) *
          (2 * s / ((d : ℝ) * ((d : ℝ) + 2))))) =
      2 / (((d : ℝ) + 2) * (4 * Real.pi) ^ ((d : ℝ) / 2) * Real.Gamma (1 + (d : ℝ) / 2)) * s := by
  have hd_pos : (0 : ℝ) < d := Nat.cast_pos.mpr hd
  have hGamma : 0 < Real.Gamma (1 + (d : ℝ) / 2) := Real.Gamma_pos_of_pos (by positivity)
  have hsqrt : Real.sqrt Real.pi ^ d = Real.pi ^ ((d : ℝ) / 2) := by
    rw [Real.sqrt_eq_rpow, ← Real.rpow_natCast, ← Real.rpow_mul Real.pi_pos.le]
    ring_nf
  have hpow4 : (4 * Real.pi) ^ ((d : ℝ) / 2) = (2 : ℝ) ^ (d : ℝ) * Real.pi ^ ((d : ℝ) / 2) := by
    rw [Real.mul_rpow (by norm_num) Real.pi_pos.le,
      show (4 : ℝ) = (2 : ℝ) ^ (2 : ℝ) by norm_num, ← Real.rpow_mul (by norm_num)]
    ring_nf
  have hpi_inv :
      (Real.pi ^ (d : ℝ))⁻¹ * Real.pi ^ ((d : ℝ) / 2) = (Real.pi ^ ((d : ℝ) / 2))⁻¹ := by
    rw [← Real.rpow_neg Real.pi_pos.le, ← Real.rpow_add Real.pi_pos,
      ← Real.rpow_neg Real.pi_pos.le]
    ring_nf
  rw [hsqrt, add_comm ((d : ℝ) / 2) 1, Real.mul_rpow (by norm_num) Real.pi_pos.le,
    Real.rpow_neg (by norm_num), Real.rpow_neg Real.pi_pos.le, hpow4]
  calc
    ((2 : ℝ) ^ (d : ℝ))⁻¹ * (Real.pi ^ (d : ℝ))⁻¹ *
        ((d : ℝ) * (Real.pi ^ ((d : ℝ) / 2) / Real.Gamma (1 + (d : ℝ) / 2) *
          (2 * s / ((d : ℝ) * ((d : ℝ) + 2)))))
      = 2 * s * ((2 : ℝ) ^ (d : ℝ))⁻¹ *
          ((Real.pi ^ (d : ℝ))⁻¹ * Real.pi ^ ((d : ℝ) / 2)) /
            (((d : ℝ) + 2) * Real.Gamma (1 + (d : ℝ) / 2)) := by
        field_simp
    _ = 2 / (((d : ℝ) + 2) * ((2 : ℝ) ^ (d : ℝ) * Real.pi ^ ((d : ℝ) / 2)) *
          Real.Gamma (1 + (d : ℝ) / 2)) * s := by
        rw [hpi_inv]
        field_simp

/-- Exact evaluation of `LiebThirring.ballKineticIntegral` in dimension `d ≥ 1` in terms of
$\Gamma(1 + d/2)$. -/
theorem ballKineticIntegral_eq {d : ℕ} (hd : 1 ≤ d) :
    ballKineticIntegral d =
      2 / (((d : ℝ) + 2) * (4 * Real.pi) ^ ((d : ℝ) / 2) * Real.Gamma (1 + (d : ℝ) / 2)) := by
  have : Nonempty (Fin d) := ⟨⟨0, hd⟩⟩
  rw [ballKineticIntegral_def]
  let f : ℝ → ℝ := (Iic (1 : ℝ)).indicator (fun r ↦ 1 - r ^ 2)
  have h_ind : ∫ p in Metric.closedBall (0 : EuclideanSpace ℝ (Fin d)) 1, (1 - ‖p‖ ^ 2) =
      ∫ p : EuclideanSpace ℝ (Fin d), f ‖p‖ := by
    rw [← integral_indicator measurableSet_closedBall]
    congr 1
    ext p
    simp [f, Metric.mem_closedBall, dist_zero_right, indicator]
  rw [h_ind,
    MeasureTheory.integral_fun_norm_addHaar (volume : Measure (EuclideanSpace ℝ (Fin d))) f]
  have hfin : Module.finrank ℝ (EuclideanSpace ℝ (Fin d)) = d := finrank_euclideanSpace_fin
  have hrad : ∫ y in Ioi (0 : ℝ), y ^ (d - 1) • f y = 2 / ((d : ℝ) * ((d : ℝ) + 2)) := by
    have hcongr : ∫ y in Ioi (0 : ℝ), y ^ (d - 1) • f y =
        ∫ y in Ioi (0 : ℝ),
          (Ioc (0 : ℝ) 1).indicator (fun y ↦ y ^ (d - 1) * (1 ^ 2 - y ^ 2)) y := by
      refine setIntegral_congr_fun measurableSet_Ioi fun y hy ↦ ?_
      by_cases hy1 : y ≤ 1
      · simp [f, smul_eq_mul, mem_Ioi.mp hy, hy1]
      · simp [f, smul_eq_mul, hy1]
    rw [hcongr, setIntegral_indicator measurableSet_Ioc,
      inter_eq_self_of_subset_right Ioc_subset_Ioi_self,
      integral_Ioc_sub_rpow_ball hd zero_le_one]
    simp
  rw [hfin, volumeReal_unitBall_euclideanSpace hd, nsmul_eq_mul, smul_eq_mul, hrad]
  simpa using two_pi_neg_pow_mul_ball_prefactor hd 1

/-- Positivity of `LiebThirring.ballKineticIntegral` in dimension `d ≥ 1`. -/
theorem ballKineticIntegral_pos {d : ℕ} (hd : 1 ≤ d) : 0 < ballKineticIntegral d := by
  have hGamma : 0 < Real.Gamma (1 + (d : ℝ) / 2) := Real.Gamma_pos_of_pos (by positivity)
  rw [ballKineticIntegral_eq hd]
  positivity

/-- Integrability of `p ↦ min 0 (‖p‖^2 - t^2)` on `EuclideanSpace ℝ (Fin d)` for `d ≥ 1`. -/
theorem integrable_min_zero_norm_sq_sub {d : ℕ} (hd : 1 ≤ d) (t : ℝ) :
    Integrable (fun p : EuclideanSpace ℝ (Fin d) ↦ min (0 : ℝ) (‖p‖ ^ 2 - t ^ 2)) := by
  have : Nonempty (Fin d) := ⟨⟨0, hd⟩⟩
  rw [MeasureTheory.integrable_fun_norm_addHaar (volume : Measure (EuclideanSpace ℝ (Fin d)))
      (f := fun r : ℝ ↦ min (0 : ℝ) (r ^ 2 - t ^ 2)), finrank_euclideanSpace_fin]
  have hIcc : IntegrableOn (fun y : ℝ ↦ y ^ (d - 1) • min (0 : ℝ) (y ^ 2 - t ^ 2)) (Icc 0 |t|) := by
    refine Continuous.continuousOn ?_ |>.integrableOn_Icc
    fun_prop
  have hIoi : IntegrableOn (fun y : ℝ ↦ y ^ (d - 1) • min (0 : ℝ) (y ^ 2 - t ^ 2)) (Ioi |t|) := by
    refine (integrableOn_zero (μ := volume) (s := Ioi |t|)).congr_fun (fun y hy ↦ ?_)
      measurableSet_Ioi
    have hlt : t ^ 2 ≤ y ^ 2 := by
      have : |t| ≤ y := (mem_Ioi.mp hy).le
      simpa only [sq_abs] using sq_le_sq' (by linarith [abs_nonneg t]) this
    simp [smul_eq_mul, min_eq_left (sub_nonneg.mpr hlt)]
  exact (hIcc.union hIoi).mono_set fun y hy ↦ by
    rcases le_or_gt y |t| with h | h
    · exact Or.inl ⟨(mem_Ioi.mp hy).le, h⟩
    · exact Or.inr h

/-- Exact rescaled evaluation of the negative-part kinetic integral: for `d ≥ 1` and `t ≥ 0`,
$$(2\pi)^{-d} \int_{\mathbb{R}^d} \min(0, \|p\|^2 - t^2)\,dp = - C^{\mathrm{ball}}_d t^{d+2}.$$ -/
theorem integral_min_zero_norm_sq_sub {d : ℕ} (hd : 1 ≤ d) {t : ℝ} (ht : 0 ≤ t) :
    (2 * Real.pi) ^ (-(d : ℝ)) *
        ∫ p : EuclideanSpace ℝ (Fin d), min (0 : ℝ) (‖p‖ ^ 2 - t ^ 2) =
      -(ballKineticIntegral d * t ^ (d + 2)) := by
  have : Nonempty (Fin d) := ⟨⟨0, hd⟩⟩
  rw [MeasureTheory.integral_fun_norm_addHaar (volume : Measure (EuclideanSpace ℝ (Fin d)))
      (f := fun r : ℝ ↦ min (0 : ℝ) (r ^ 2 - t ^ 2)), finrank_euclideanSpace_fin]
  have hrad : ∫ y in Ioi (0 : ℝ), y ^ (d - 1) • min (0 : ℝ) (y ^ 2 - t ^ 2) =
      -(2 * t ^ (d + 2) / ((d : ℝ) * ((d : ℝ) + 2))) := by
    have hcongr : ∫ y in Ioi (0 : ℝ), y ^ (d - 1) • min (0 : ℝ) (y ^ 2 - t ^ 2) =
        ∫ y in Ioi (0 : ℝ), (Ioc (0 : ℝ) t).indicator
          (fun y ↦ -(y ^ (d - 1) * (t ^ 2 - y ^ 2))) y := by
      refine setIntegral_congr_fun measurableSet_Ioi fun y hy ↦ ?_
      by_cases hyt : y ≤ t
      · have hy2 : y ^ 2 - t ^ 2 ≤ 0 := by nlinarith [mem_Ioi.mp hy, ht]
        simp [smul_eq_mul, mem_Ioi.mp hy, hyt, min_eq_right hy2]
        ring
      · have hy2 : 0 ≤ y ^ 2 - t ^ 2 := by nlinarith [mem_Ioi.mp hy, ht, lt_of_not_ge hyt]
        simp [smul_eq_mul, hyt, min_eq_left hy2]
    rw [hcongr, setIntegral_indicator measurableSet_Ioc,
      inter_eq_self_of_subset_right Ioc_subset_Ioi_self, integral_neg,
      integral_Ioc_sub_rpow_ball hd ht]
  rw [nsmul_eq_mul, smul_eq_mul, hrad, volumeReal_unitBall_euclideanSpace hd,
    ballKineticIntegral_eq hd]
  simpa only [mul_neg, neg_mul] using
    congrArg Neg.neg (two_pi_neg_pow_mul_ball_prefactor hd (t ^ (d + 2)))

end BallKineticIntegral

/-! ### Thomas--Fermi Scaling Optimization -/

section ScalingOptimization

/-- Exact Thomas--Fermi scaling optimization identity: for `d ≥ 1` and `M > 0`, choosing
$c = \bigl(2 / ((d + 2) C^{\mathrm{ball}}_d M)\bigr)^{1/d}$ gives
$c^2 - C^{\mathrm{ball}}_d M c^{d+2} = C_d^{\mathrm{TF}} / M^{2/d}$. -/
theorem thomasFermi_opt_identity {d : ℕ} (hd : 1 ≤ d) {M : ℝ} (hM : 0 < M) :
    let c : ℝ := (2 / (((d : ℝ) + 2) * ballKineticIntegral d * M)) ^ (1 / (d : ℝ))
    0 < c ∧ c ^ 2 - ballKineticIntegral d * M * c ^ (d + 2) =
      thomasFermiConst d / M ^ (2 / (d : ℝ)) := by
  intro c
  have hd_pos : (0 : ℝ) < d := Nat.cast_pos.mpr hd
  have hK_pos : 0 < ballKineticIntegral d := ballKineticIntegral_pos hd
  have hbase_pos : 0 < 2 / (((d : ℝ) + 2) * ballKineticIntegral d * M) := by positivity
  have hc_pos : 0 < c := Real.rpow_pos_of_pos hbase_pos _
  refine ⟨hc_pos, ?_⟩
  have hcd : c ^ d = 2 / (((d : ℝ) + 2) * ballKineticIntegral d * M) := by
    rw [← Real.rpow_natCast c d, show c = (2 / (((d : ℝ) + 2) * ballKineticIntegral d * M)) ^
      (1 / (d : ℝ)) from rfl, ← Real.rpow_mul hbase_pos.le, one_div_mul_cancel hd_pos.ne',
      Real.rpow_one]
  have hK_eq : 2 / (((d : ℝ) + 2) * ballKineticIntegral d * M) =
      (4 * Real.pi) ^ ((d : ℝ) / 2) * Real.Gamma (1 + (d : ℝ) / 2) / M := by
    rw [ballKineticIntegral_eq hd]
    have hGamma : 0 < Real.Gamma (1 + (d : ℝ) / 2) := Real.Gamma_pos_of_pos (by positivity)
    field_simp
  have hc2 : c ^ 2 = 4 * Real.pi * Real.Gamma (1 + (d : ℝ) / 2) ^ (2 / (d : ℝ)) /
      M ^ (2 / (d : ℝ)) := by
    have hGamma : 0 < Real.Gamma (1 + (d : ℝ) / 2) := Real.Gamma_pos_of_pos (by positivity)
    rw [← Real.rpow_natCast c 2, show c = (2 / (((d : ℝ) + 2) * ballKineticIntegral d * M)) ^
      (1 / (d : ℝ)) from rfl, hK_eq, ← Real.rpow_mul (by positivity),
      show (1 / (d : ℝ)) * (2 : ℕ) = 2 / (d : ℝ) by norm_num; ring,
      Real.div_rpow (by positivity) hM.le,
      Real.mul_rpow (by positivity) hGamma.le,
      ← Real.rpow_mul (by positivity),
      show ((d : ℝ) / 2) * (2 / (d : ℝ)) = 1 by field_simp, Real.rpow_one]
  calc
    c ^ 2 - ballKineticIntegral d * M * c ^ (d + 2)
      = c ^ 2 * (1 - ballKineticIntegral d * M * c ^ d) := by rw [pow_add]; ring
    _ = c ^ 2 * (1 - 2 / ((d : ℝ) + 2)) := by rw [hcd]; field_simp
    _ = c ^ 2 * ((d : ℝ) / ((d : ℝ) + 2)) := by
        congr 1
        field_simp
        ring
    _ = thomasFermiConst d / M ^ (2 / (d : ℝ)) := by
        rw [hc2, thomasFermiConst_def]
        ring

/-- Scaling-optimization lower/upper bound bridge: if `(c^2 - C^ball_d M c^(d+2)) * B ≤ A`
for all `c > 0`, then `(C_d^TF / M^(2/d)) * B ≤ A`. -/
theorem thomasFermi_le_of_forall_scaling {d : ℕ} (hd : 1 ≤ d) {M A B : ℝ} (hM : 0 < M)
    (hB : 0 ≤ B) (h : ∀ c > 0, (c ^ 2 - ballKineticIntegral d * M * c ^ (d + 2)) * B ≤ A) :
    thomasFermiConst d / M ^ (2 / (d : ℝ)) * B ≤ A := by
  obtain ⟨hc_pos, hc_eq⟩ := thomasFermi_opt_identity hd hM
  exact (mul_le_mul_of_nonneg_right hc_eq.ge hB).trans (h _ hc_pos)

end ScalingOptimization

/-! ### Elementary Young / Power Infimum Identity -/

section WeightedSumInfimum

/-- Elementary weighted-sum upper bound: for `a, b, x, lam > 0`,
$$a b^x \le \frac{x^x}{(1+x)^{1+x}} \lambda^{-x} (a + \lambda b)^{1+x}.$$ -/
theorem rpow_mul_le_weighted_sum {a b x lam : ℝ} (ha : 0 < a) (hb : 0 < b) (hx : 0 < x)
    (hlam : 0 < lam) :
    a * b ^ x ≤ (x ^ x / (1 + x) ^ (1 + x)) * lam ^ (-x) * (a + lam * b) ^ (1 + x) := by
  have hx1 : 0 < 1 + x := by linarith
  have hw := Real.geom_mean_le_arith_mean2_weighted (w₁ := 1 / (1 + x)) (w₂ := x / (1 + x))
    (p₁ := a) (p₂ := lam * b / x) (by positivity) (by positivity) ha.le (by positivity)
    (by field_simp)
  have harith : 1 / (1 + x) * a + x / (1 + x) * (lam * b / x) = (a + lam * b) / (1 + x) := by
    field_simp
  rw [harith] at hw
  have hrpow := Real.rpow_le_rpow (by positivity) hw hx1.le
  rw [Real.mul_rpow (by positivity) (by positivity),
    ← Real.rpow_mul ha.le, ← Real.rpow_mul (by positivity),
    one_div_mul_cancel hx1.ne', Real.rpow_one, div_mul_cancel₀ _ hx1.ne',
    Real.div_rpow (by positivity) hx.le, Real.mul_rpow hlam.le hb.le,
    Real.div_rpow (by positivity) hx1.le] at hrpow
  have hmul : x ^ x * lam ^ (-x) * (a * (lam ^ x * b ^ x / x ^ x)) ≤
      x ^ x * lam ^ (-x) * ((a + lam * b) ^ (1 + x) / (1 + x) ^ (1 + x)) :=
    mul_le_mul_of_nonneg_left hrpow (by positivity)
  have hlam_cancel : lam ^ (-x) * lam ^ x = 1 := by
    rw [Real.rpow_neg hlam.le, inv_mul_cancel₀ (Real.rpow_pos_of_pos hlam x).ne']
  have hxx : x ^ x ≠ 0 := (Real.rpow_pos_of_pos hx x).ne'
  calc
    a * b ^ x = x ^ x * lam ^ (-x) * (a * (lam ^ x * b ^ x / x ^ x)) := by
      calc
        a * b ^ x = a * ((lam ^ (-x) * lam ^ x) * b ^ x) := by rw [hlam_cancel, one_mul]
        _ = x ^ x * lam ^ (-x) * (a * (lam ^ x * b ^ x / x ^ x)) := by field_simp
    _ ≤ x ^ x * lam ^ (-x) * ((a + lam * b) ^ (1 + x) / (1 + x) ^ (1 + x)) := hmul
    _ = (x ^ x / (1 + x) ^ (1 + x)) * lam ^ (-x) * (a + lam * b) ^ (1 + x) := by ring

/-- Exact attainment in `LiebThirring.rpow_mul_le_weighted_sum` at $\lambda = x a / b$. -/
theorem rpow_mul_eq_weighted_sum_opt {a b x : ℝ} (ha : 0 < a) (hb : 0 < b) (hx : 0 < x) :
    let lam := x * a / b
    0 < lam ∧ a * b ^ x = (x ^ x / (1 + x) ^ (1 + x)) * lam ^ (-x) * (a + lam * b) ^ (1 + x) := by
  intro lam
  have hlam : 0 < lam := by positivity
  refine ⟨hlam, ?_⟩
  have hsum : a + lam * b = (1 + x) * a := by
    dsimp [lam]
    field_simp
  have hlam_pow : lam ^ (-x) = x ^ (-x) * a ^ (-x) * b ^ x := by
    dsimp [lam]
    rw [Real.rpow_neg hlam.le, Real.div_rpow (by positivity) hb.le,
      Real.mul_rpow hx.le ha.le, Real.rpow_neg hx.le, Real.rpow_neg ha.le]
    field_simp
  rw [hsum, hlam_pow, Real.mul_rpow (by positivity) ha.le]
  have hx1 : (1 + x) ^ (1 + x) ≠ 0 := (Real.rpow_pos_of_pos (by linarith) _).ne'
  have hxx : x ^ x * x ^ (-x) = 1 := by
    rw [Real.rpow_neg hx.le, mul_inv_cancel₀ (Real.rpow_pos_of_pos hx x).ne']
  have ha_pow : a ^ (-x) * a ^ (1 + x) = a := by
    rw [← Real.rpow_add ha, show -x + (1 + x) = 1 by ring, Real.rpow_one]
  calc
    a * b ^ x = (x ^ x * x ^ (-x)) * (a ^ (-x) * a ^ (1 + x)) * b ^ x := by
      rw [hxx, ha_pow, one_mul]
    _ = (x ^ x / (1 + x) ^ (1 + x)) * (x ^ (-x) * a ^ (-x) * b ^ x) *
          ((1 + x) ^ (1 + x) * a ^ (1 + x)) := by
        field_simp

/-- Infimum characterization: for `a, b, x > 0`,
$$a b^x = \frac{x^x}{(1+x)^{1+x}} \inf_{\lambda > 0} \lambda^{-x} (a + \lambda b)^{1+x}.$$ -/
theorem rpow_mul_eq_sInf_weighted_sum {a b x : ℝ} (ha : 0 < a) (hb : 0 < b) (hx : 0 < x) :
    a * b ^ x =
      (x ^ x / (1 + x) ^ (1 + x)) *
        sInf (Set.range fun lam : Set.Ioi (0 : ℝ) ↦
          (lam : ℝ) ^ (-x) * (a + (lam : ℝ) * b) ^ (1 + x)) := by
  let S : Set ℝ :=
    Set.range fun lam : Set.Ioi (0 : ℝ) ↦ (lam : ℝ) ^ (-x) * (a + (lam : ℝ) * b) ^ (1 + x)
  let c : ℝ := x ^ x / (1 + x) ^ (1 + x)
  have hc_pos : 0 < c := by positivity
  obtain ⟨hlam_opt, hopt⟩ := rpow_mul_eq_weighted_sum_opt ha hb hx
  have hmem : (a * b ^ x) / c ∈ S := by
    refine ⟨⟨x * a / b, hlam_opt⟩, ?_⟩
    dsimp only
    rw [eq_div_iff hc_pos.ne', mul_comm _ c]
    simpa only [c, mul_assoc] using hopt.symm
  have hlb : ∀ y ∈ S, (a * b ^ x) / c ≤ y := by
    rintro _ ⟨⟨lam, hlam⟩, rfl⟩
    rw [div_le_iff₀ hc_pos]
    dsimp only
    rw [mul_comm _ c, ← mul_assoc]
    exact rpow_mul_le_weighted_sum ha hb hx (mem_Ioi.mp hlam)
  have hsInf : sInf S = (a * b ^ x) / c :=
    le_antisymm (csInf_le ⟨(a * b ^ x) / c, hlb⟩ hmem) (le_csInf ⟨_, hmem⟩ hlb)
  change a * b ^ x = c * sInf S
  rw [hsInf, mul_div_cancel₀ _ hc_pos.ne']

end WeightedSumInfimum

end LiebThirring
