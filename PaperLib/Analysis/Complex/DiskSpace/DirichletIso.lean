/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The PaperLib contributors
-/
module

public import PaperLib.Analysis.Complex.DiskSpace.Dirichlet

import Mathlib.Analysis.Complex.Liouville
import Mathlib.Analysis.Complex.RemovableSingularity
import Mathlib.Analysis.SpecialFunctions.Integrals.Basic

/-!
# Pointwise Regimes, Bergman Isomorphism, Backward Shift, and Power Functions in $D^p(\mathbb{D})$

Develops the deeper analytic and operator-theoretic properties of the Dirichlet spaces
`Complex.DiskDirichletSpace p` ($1 \le p < \infty$): sharp pointwise evaluation bounds in all three
regimes ($p < 2$, $p = 2$ via Parseval and Cauchy--Schwarz with exact constant $1$, and $2 < p$),
the radial boundary limit at $1$ and bounded functional `evalOneCLM` for $p > 2$, the continuous
embedding `toBergman : DiskDirichletSpace p →L[ℂ] DiskBergmanSpace p`, the bounded linear
isomorphism `bergmanIso : DiskDirichletSpace p ≃L[ℂ] DiskBergmanSpace p` given by
$(Jf)(z) = (zf(z))'$ with inverse $(J^{-1}g)(z) = \int_0^1 g(tz)\,\mathrm{d}t$, the bounded
backward shift `backwardShift` on $D^p$, and the sharp membership characterization
$s = 0 \lor \mathrm{Re}(s) < 2/p - 1$ for the power functions $z \mapsto (1 - z)^{-s}$.

## Main declarations

* `Complex.DiskDirichletSpace.norm_eval_le_of_lt_two`,
  `Complex.DiskDirichletSpace.exists_norm_eval_le_of_lt_two`,
  `Complex.DiskDirichletSpace.norm_eval_le_two`,
  `Complex.DiskDirichletSpace.norm_eval_le_of_eq_two`,
  `Complex.DiskDirichletSpace.exists_norm_eval_le_two`,
  `Complex.DiskDirichletSpace.norm_eval_le_of_two_lt`,
  `Complex.DiskDirichletSpace.exists_norm_eval_le_of_two_lt`:
  pointwise evaluation estimates in all three regimes $p < 2$, $p = 2$, and $p > 2$.
* `Complex.DiskDirichletSpace.radialLimitOne`,
  `Complex.DiskDirichletSpace.tendsto_radialLimitOne`,
  `Complex.DiskDirichletSpace.evalOneCLM`, `Complex.DiskDirichletSpace.evalOneCLM_monomial`:
  finite radial limit at $1$ and bounded evaluation functional at $1$ for $p > 2$.
* `Complex.DiskDirichletSpace.memLp`, `Complex.DiskDirichletSpace.toBergman`,
  `Complex.DiskDirichletSpace.norm_toBergman_le`, `Complex.DiskDirichletSpace.bergmanIso`,
  `Complex.DiskDirichletSpace.bergmanIso_apply_of_mem`,
  `Complex.DiskDirichletSpace.bergmanIso_apply_eq_deriv_mul`,
  `Complex.DiskDirichletSpace.bergmanIso_symm_apply_of_mem`,
  `Complex.DiskDirichletSpace.bergmanIso_monomial`:
  continuous embedding $D^p \hookrightarrow A^p$ and bounded linear isomorphism
  $J : D^p \simeq_L A^p$.
* `Complex.DiskDirichletSpace.backwardShift`,
  `Complex.DiskDirichletSpace.mul_backwardShift_add_eval_zero`,
  `Complex.DiskDirichletSpace.bergmanIso_backwardShift`:
  bounded backward shift operator on `DiskDirichletSpace p`.
* `Complex.DiskDirichletSpace.memLp_deriv_powerSubOneFun_iff`,
  `Complex.DiskDirichletSpace.not_memLp_deriv_powerSubOneFun_of_ne_zero_of_le_re`,
  `Complex.DiskDirichletSpace.powerSubOne`:
  power functions $z \mapsto (1 - z)^{-s}$ and their sharp membership threshold in $D^p$.

## References

* Christopher Felder, Trieu Le, *Analogues of Finite Blaschke Products as Inner Functions*,
  arXiv:2105.01766 (2021) (source licensed under CC BY 4.0).
-/

public section

noncomputable section

open Filter MeasureTheory Metric Set Topology
open scoped ENNReal Real ComplexConjugate

namespace Complex

namespace DiskDirichletSpace

private lemma p_pos' {p : ℝ} [Fact (1 ≤ p)] : 0 < p :=
  lt_of_lt_of_le zero_lt_one (Fact.out : 1 ≤ p)

private lemma real_mul_mem_ball' {t : ℝ} {z : ℂ} (ht : t ∈ Icc (0 : ℝ) 1)
    (hz : z ∈ ball (0 : ℂ) 1) : (t : ℂ) * z ∈ ball (0 : ℂ) 1 := by
  rw [mem_ball_zero_iff, norm_mul, Complex.norm_of_nonneg ht.1]
  have hz' : ‖z‖ < 1 := mem_ball_zero_iff.mp hz
  calc
    t * ‖z‖ ≤ 1 * ‖z‖ := mul_le_mul_of_nonneg_right ht.2 (norm_nonneg z)
    _ = ‖z‖ := one_mul _
    _ < 1 := hz'

/-! ### Three-Regime Pointwise Evaluation Bounds and Radial Limit at $1$ -/

section PointwiseRegimes

variable {p : ℝ} [Fact (1 ≤ p)]

private lemma integral_one_sub_mul_rpow {r : ℝ} (hr0 : 0 < r) (hr1 : r < 1) (hp2 : p ≠ 2) :
    r * ∫ t in (0 : ℝ)..1, (1 - t * r) ^ (-(2 / p)) =
      (1 - (1 - r) ^ (1 - 2 / p)) / (1 - 2 / p) := by
  have hp0 : 0 < p := p_pos' (p := p)
  have h12p_ne : 1 - 2 / p ≠ 0 := by
    intro h
    have : 2 / p = 1 := by linarith
    have : p = 2 := by field_simp [hp0.ne'] at this; linarith
    exact hp2 this
  let F : ℝ → ℝ := fun t ↦ -(1 - t * r) ^ (1 - 2 / p) / (r * (1 - 2 / p))
  have hderiv : ∀ t ∈ uIcc (0 : ℝ) 1, HasDerivAt F ((1 - t * r) ^ (-(2 / p))) t := by
    intro t ht
    rw [uIcc_of_le zero_le_one] at ht
    have hpos : 0 < 1 - t * r := by nlinarith [ht.1, ht.2]
    have hlin : HasDerivAt (fun s : ℝ ↦ 1 - s * r) (-r) t := by
      simpa using ((hasDerivAt_id' t).mul_const r).const_sub (1 : ℝ)
    have hpow := hlin.rpow_const (p := 1 - 2 / p) (Or.inl hpos.ne')
    have hdiv := hpow.neg.div_const (r * (1 - 2 / p))
    have hval : -(-r * (1 - 2 / p) * (1 - t * r) ^ (1 - 2 / p - 1)) / (r * (1 - 2 / p)) =
        (1 - t * r) ^ (-(2 / p)) := by
      rw [show 1 - 2 / p - 1 = -(2 / p) by ring]
      field_simp [hr0.ne', h12p_ne]
    rwa [hval] at hdiv
  have hcont : ContinuousOn (fun t : ℝ ↦ (1 - t * r) ^ (-(2 / p))) (uIcc (0 : ℝ) 1) := by
    rw [uIcc_of_le zero_le_one]
    refine ContinuousOn.rpow_const
      (continuous_const.sub (continuous_id.mul continuous_const)).continuousOn fun t ht ↦
        Or.inl (by nlinarith [ht.1, ht.2] : (0 : ℝ) < 1 - t * r).ne'
  rw [intervalIntegral.integral_eq_sub_of_hasDerivAt hderiv hcont.intervalIntegrable]
  simp only [F, one_mul, zero_mul, sub_zero, Real.one_rpow]
  field_simp [hr0.ne', h12p_ne]
  ring

private lemma norm_sub_zero_le_integral_one_sub (f : DiskDirichletSpace p) {z : ℂ}
    (hz : z ∈ ball (0 : ℂ) 1) :
    ‖f z - f 0‖ ≤ (‖z‖ * ∫ t in (0 : ℝ)..1, (1 - t * ‖z‖) ^ (-(2 / p))) * ‖f.derivBergman‖ := by
  have hz_lt : ‖z‖ < 1 := mem_ball_zero_iff.mp hz
  rw [f.sub_apply_zero_eq_integral hz]
  have hcont_g : ContinuousOn (fun t : ℝ ↦ ‖z‖ * (1 - t * ‖z‖) ^ (-(2 / p)) * ‖f.derivBergman‖)
      (uIcc (0 : ℝ) 1) := by
    rw [uIcc_of_le zero_le_one]
    refine (continuousOn_const.mul (ContinuousOn.rpow_const
      (continuous_const.sub (continuous_id.mul continuous_const)).continuousOn fun t ht ↦
        Or.inl (by nlinarith [ht.1, ht.2, norm_nonneg z] : (0 : ℝ) < 1 - t * ‖z‖).ne')).mul
      continuousOn_const
  have hpt : ∀ t : ℝ, t ∈ Ioc (0 : ℝ) 1 →
      ‖z * f.derivBergman ((t : ℂ) * z)‖ ≤ ‖z‖ * (1 - t * ‖z‖) ^ (-(2 / p)) * ‖f.derivBergman‖ := by
    intro t ht
    have ht_icc : t ∈ Icc (0 : ℝ) 1 := Ioc_subset_Icc_self ht
    have htzB : (t : ℂ) * z ∈ ball (0 : ℂ) 1 := real_mul_mem_ball' ht_icc hz
    have htz_norm : ‖(t : ℂ) * z‖ = t * ‖z‖ := by
      rw [norm_mul, Complex.norm_of_nonneg ht_icc.1]
    have h1tz_pos : 0 < 1 - t * ‖z‖ := by nlinarith [ht_icc.1, ht_icc.2, norm_nonneg z]
    have hpow : (1 - (t * ‖z‖) ^ 2) ^ (-(2 / p)) ≤ (1 - t * ‖z‖) ^ (-(2 / p)) :=
      Real.rpow_le_rpow_of_nonpos h1tz_pos (by nlinarith [mul_nonneg ht_icc.1 (norm_nonneg z)])
        (neg_nonpos.mpr (div_nonneg zero_le_two (p_pos' (p := p)).le))
    have hev := f.derivBergman.norm_eval_le htzB
    rw [htz_norm] at hev
    rw [norm_mul, mul_assoc]
    exact mul_le_mul_of_nonneg_left (hev.trans (mul_le_mul_of_nonneg_right hpow (norm_nonneg _)))
      (norm_nonneg z)
  have hle := intervalIntegral.norm_integral_le_of_norm_le zero_le_one
    (Eventually.of_forall hpt) (hcont_g.intervalIntegrable (μ := volume))
  calc
    ‖∫ t in (0 : ℝ)..1, z * f.derivBergman ((t : ℂ) * z)‖
        ≤ ∫ t in (0 : ℝ)..1, ‖z‖ * (1 - t * ‖z‖) ^ (-(2 / p)) * ‖f.derivBergman‖ := hle
    _ = (‖z‖ * ∫ t in (0 : ℝ)..1, (1 - t * ‖z‖) ^ (-(2 / p))) * ‖f.derivBergman‖ := by
          rw [intervalIntegral.integral_mul_const, intervalIntegral.integral_const_mul]

/-- Explicit interior point-evaluation estimate in `DiskDirichletSpace p` for $1 \le p < 2$:
`‖f z‖ ≤ (1 + 2 ^ (2 / p - 1) / (2 / p - 1)) * (1 - ‖z‖ ^ 2) ^ (1 - 2 / p) * ‖f‖`. -/
theorem norm_eval_le_of_lt_two (hp : p < 2) (f : DiskDirichletSpace p) {z : ℂ}
    (hz : z ∈ ball (0 : ℂ) 1) :
    ‖f z‖ ≤ (1 + 2 ^ (2 / p - 1) / (2 / p - 1)) * (1 - ‖z‖ ^ 2) ^ (1 - 2 / p) * ‖f‖ := by
  have hp0 : 0 < p := p_pos' (p := p)
  have hhz : ‖z‖ < 1 := mem_ball_zero_iff.mp hz
  have h1z2_pos : 0 < 1 - ‖z‖ ^ 2 := by nlinarith [norm_nonneg z]
  have h2p_gt : 0 < 2 / p - 1 := by have := (one_lt_div hp0).mpr hp; linarith
  have h12p_neg : 1 - 2 / p < 0 := by linarith
  have h1z2_ge_one : 1 ≤ (1 - ‖z‖ ^ 2) ^ (1 - 2 / p) := by
    simpa using Real.rpow_le_rpow_of_nonpos h1z2_pos (by nlinarith [norm_nonneg z] :
      1 - ‖z‖ ^ 2 ≤ 1) h12p_neg.le
  by_cases hz0 : z = 0
  · subst hz0
    simp only [norm_zero, ne_eq, OfNat.ofNat_ne_zero, not_false_eq_true, zero_pow, sub_zero,
      Real.one_rpow, mul_one]
    exact f.norm_apply_zero_le.trans (le_mul_of_one_le_left (norm_nonneg f) (by
      linarith [div_pos (Real.rpow_pos_of_pos zero_lt_two (2 / p - 1)) h2p_gt]))
  · have hr0 : 0 < ‖z‖ := norm_pos_iff.mpr hz0
    have hquot_le : (1 - (1 - ‖z‖) ^ (1 - 2 / p)) / (1 - 2 / p) ≤
        (1 - ‖z‖) ^ (1 - 2 / p) / (2 / p - 1) := by
      rw [show 1 - 2 / p = -(2 / p - 1) by ring, div_neg, ← neg_div, neg_sub]
      exact div_le_div_of_nonneg_right (by linarith) h2p_gt.le
    have hpow_le : (1 - ‖z‖) ^ (1 - 2 / p) ≤ 2 ^ (2 / p - 1) * (1 - ‖z‖ ^ 2) ^ (1 - 2 / p) := by
      calc
        (1 - ‖z‖) ^ (1 - 2 / p) ≤ ((1 - ‖z‖ ^ 2) / 2) ^ (1 - 2 / p) :=
          Real.rpow_le_rpow_of_nonpos (half_pos h1z2_pos) (by nlinarith [norm_nonneg z]) h12p_neg.le
        _ = (1 - ‖z‖ ^ 2) ^ (1 - 2 / p) / 2 ^ (1 - 2 / p) :=
          Real.div_rpow h1z2_pos.le zero_le_two _
        _ = 2 ^ (2 / p - 1) * (1 - ‖z‖ ^ 2) ^ (1 - 2 / p) := by
          rw [show 1 - 2 / p = -(2 / p - 1) by ring, Real.rpow_neg zero_le_two,
            div_inv_eq_mul, mul_comm]
    have hsub_le := norm_sub_zero_le_integral_one_sub f hz
    rw [integral_one_sub_mul_rpow (p := p) hr0 hhz hp.ne] at hsub_le
    have hmain : ‖f z - f 0‖ ≤
        (2 ^ (2 / p - 1) / (2 / p - 1)) * (1 - ‖z‖ ^ 2) ^ (1 - 2 / p) * ‖f‖ :=
      calc
        ‖f z - f 0‖ ≤ ((1 - ‖z‖) ^ (1 - 2 / p) / (2 / p - 1)) * ‖f.derivBergman‖ :=
          hsub_le.trans (mul_le_mul_of_nonneg_right hquot_le (norm_nonneg _))
        _ ≤ ((2 ^ (2 / p - 1) * (1 - ‖z‖ ^ 2) ^ (1 - 2 / p)) / (2 / p - 1)) * ‖f‖ :=
          mul_le_mul (div_le_div_of_nonneg_right hpow_le h2p_gt.le) f.norm_derivBergman_le
            (norm_nonneg _) (by positivity)
        _ = (2 ^ (2 / p - 1) / (2 / p - 1)) * (1 - ‖z‖ ^ 2) ^ (1 - 2 / p) * ‖f‖ := by ring
    have h0_le : ‖f 0‖ ≤ (1 - ‖z‖ ^ 2) ^ (1 - 2 / p) * ‖f‖ :=
      f.norm_apply_zero_le.trans (le_mul_of_one_le_left (norm_nonneg f) h1z2_ge_one)
    calc
      ‖f z‖ = ‖f 0 + (f z - f 0)‖ := by rw [add_sub_cancel]
      _ ≤ ‖f 0‖ + ‖f z - f 0‖ := norm_add_le _ _
      _ ≤ (1 - ‖z‖ ^ 2) ^ (1 - 2 / p) * ‖f‖ +
            (2 ^ (2 / p - 1) / (2 / p - 1)) * (1 - ‖z‖ ^ 2) ^ (1 - 2 / p) * ‖f‖ :=
          add_le_add h0_le hmain
      _ = (1 + 2 ^ (2 / p - 1) / (2 / p - 1)) * (1 - ‖z‖ ^ 2) ^ (1 - 2 / p) * ‖f‖ := by ring

/-- Pointwise evaluation bound in `DiskDirichletSpace p` for $1 \le p < 2$:
there exists `C > 0` such that `‖f z‖ ≤ C * (1 - ‖z‖ ^ 2) ^ (1 - 2 / p) * ‖f‖` for all
`f : DiskDirichletSpace p` and `z ∈ Metric.ball (0 : ℂ) 1`. -/
theorem exists_norm_eval_le_of_lt_two (hp : p < 2) :
    ∃ C > 0, ∀ f : DiskDirichletSpace p, ∀ z ∈ ball (0 : ℂ) 1,
      ‖f z‖ ≤ C * (1 - ‖z‖ ^ 2) ^ (1 - 2 / p) * ‖f‖ := by
  have h2p_gt : 0 < 2 / p - 1 := by have := (one_lt_div (p_pos' (p := p))).mpr hp; linarith
  exact ⟨1 + 2 ^ (2 / p - 1) / (2 / p - 1), by positivity,
    fun f z hz ↦ norm_eval_le_of_lt_two hp f hz⟩

/-- Explicit uniform pointwise bound in `DiskDirichletSpace p` for $p > 2$:
`‖f z‖ ≤ (1 + (1 - 2 / p)⁻¹) * ‖f‖` on `Metric.ball (0 : ℂ) 1`. -/
theorem norm_eval_le_of_two_lt (hp : 2 < p) (f : DiskDirichletSpace p) {z : ℂ}
    (hz : z ∈ ball (0 : ℂ) 1) :
    ‖f z‖ ≤ (1 + (1 - 2 / p)⁻¹) * ‖f‖ := by
  have hhz : ‖z‖ < 1 := mem_ball_zero_iff.mp hz
  have h12p_pos : 0 < 1 - 2 / p := by have := (div_lt_one (p_pos' (p := p))).mpr hp; linarith
  by_cases hz0 : z = 0
  · subst hz0
    exact f.norm_apply_zero_le.trans (le_mul_of_one_le_left (norm_nonneg f) (by
      linarith [inv_pos.mpr h12p_pos]))
  · have hquot_le : (1 - (1 - ‖z‖) ^ (1 - 2 / p)) / (1 - 2 / p) ≤ (1 - 2 / p)⁻¹ := by
      rw [← one_div]
      exact div_le_div_of_nonneg_right
        (by linarith [Real.rpow_nonneg (sub_pos.mpr hhz).le (1 - 2 / p)]) h12p_pos.le
    have hsub_le := norm_sub_zero_le_integral_one_sub f hz
    rw [integral_one_sub_mul_rpow (p := p) (norm_pos_iff.mpr hz0) hhz hp.ne'] at hsub_le
    calc
      ‖f z‖ = ‖f 0 + (f z - f 0)‖ := by rw [add_sub_cancel]
      _ ≤ ‖f 0‖ + ‖f z - f 0‖ := norm_add_le _ _
      _ ≤ ‖f‖ + (1 - 2 / p)⁻¹ * ‖f‖ :=
            add_le_add f.norm_apply_zero_le
              (hsub_le.trans (mul_le_mul hquot_le f.norm_derivBergman_le
                (norm_nonneg _) (inv_nonneg.mpr h12p_pos.le)))
      _ = (1 + (1 - 2 / p)⁻¹) * ‖f‖ := by ring

/-- Uniform pointwise bound in `DiskDirichletSpace p` for $p > 2$:
there exists `C > 0` such that `‖f z‖ ≤ C * ‖f‖` for all `f : DiskDirichletSpace p` and
`z ∈ Metric.ball (0 : ℂ) 1`. -/
theorem exists_norm_eval_le_of_two_lt (hp : 2 < p) :
    ∃ C > 0, ∀ f : DiskDirichletSpace p, ∀ z ∈ ball (0 : ℂ) 1, ‖f z‖ ≤ C * ‖f‖ := by
  have h12p_pos : 0 < 1 - 2 / p := by have := (div_lt_one (p_pos' (p := p))).mpr hp; linarith
  exact ⟨1 + (1 - 2 / p)⁻¹, by positivity, fun f z hz ↦ norm_eval_le_of_two_lt hp f hz⟩

end PointwiseRegimes

/-! ### Sharp $p = 2$ Evaluation Bound via Parseval and Cauchy--Schwarz -/

section CaseTwo

/-- Canonical witness `Fact (1 ≤ (2 : ℝ))` for the $p = 2$ Bergman and Dirichlet spaces. -/
instance instFactOneLeTwo : Fact (1 ≤ (2 : ℝ)) := ⟨by norm_num⟩

private lemma setIntegral_star_pow_mul_bergman (g : DiskBergmanSpace 2) {r : ℝ}
    (hr0 : 0 < r) (hr1 : r < 1) (m : ℕ) :
    ∫ z in ball (0 : ℂ) r, star (z ^ m) * g z ∂diskAreaMeasure =
      DiskBergmanSpace.taylorCoeffCLM 2 m g * ((r ^ (2 * m + 2) / (m + 1 : ℝ) : ℝ) : ℂ) := by
  let b : ℕ → ℂ := fun k ↦ DiskBergmanSpace.taylorCoeffCLM 2 k g
  let R : ℝ := (1 + r) / 2
  have hR_lt : R < 1 := by dsimp only [R]; linarith
  have hR_pos : 0 < R := by dsimp only [R]; linarith
  let C : ℝ := (1 - R ^ 2) ^ (-(2 / (2 : ℝ))) * ‖g‖
  have hC_nn : 0 ≤ C := mul_nonneg (Real.rpow_nonneg (by nlinarith) _) (norm_nonneg _)
  have hcoeff : ∀ k : ℕ, ‖b k‖ ≤ C / R ^ k := fun k ↦ by
    have hdiff : DiffContOnCl ℂ (g : ℂ → ℂ) (ball (0 : ℂ) R) :=
      ⟨g.differentiableOn.mono (ball_subset_ball hR_lt.le),
        g.continuousOn.mono (closure_ball_subset_closedBall.trans (closedBall_subset_ball hR_lt))⟩
    have hbound := Complex.norm_iteratedDeriv_le_of_forall_mem_sphere_norm_le k hR_pos hdiff
      (C := C) fun w hw ↦ by
        have hwn : ‖w‖ = R := by simpa [mem_sphere_zero_iff_norm, abs_of_pos hR_pos] using hw
        have hev := g.norm_eval_le (by rw [mem_ball_zero_iff, hwn]; exact hR_lt)
        rwa [hwn] at hev
    have hfac : (0 : ℝ) < k.factorial := Nat.cast_pos.mpr (Nat.factorial_pos k)
    dsimp only [b]
    rw [DiskBergmanSpace.taylorCoeffCLM_apply, norm_mul, norm_inv, Complex.norm_natCast]
    exact (mul_le_mul_of_nonneg_left hbound (inv_nonneg.mpr hfac.le)).trans_eq (by
      field_simp [hfac.ne'])
  let F : ℕ → ℂ → ℂ := fun k z ↦ b k * (star (z ^ m) * z ^ k)
  have htsum_pt : ∀ z ∈ ball (0 : ℂ) r, star (z ^ m) * g z = ∑' k : ℕ, F k z := fun z hz ↦
    (((g.hasSum_taylorCoeffCLM_mul_pow (ball_subset_ball hr1.le hz)).mul_left
      (star (z ^ m))).congr_fun fun k ↦ by dsimp only [F, b]; ring).tsum_eq.symm
  have hmeas : ∀ k : ℕ, AEStronglyMeasurable (F k) (diskAreaMeasure.restrict (ball (0 : ℂ) r)) :=
    fun k ↦ (by fun_prop : Continuous (F k)).aestronglyMeasurable
  have hgeom : Summable (fun k : ℕ ↦ C * (r / R) ^ k) :=
    (summable_geometric_of_lt_one (div_nonneg hr0.le hR_pos.le)
      ((div_lt_one hR_pos).mpr (by dsimp only [R]; linarith))).mul_left C
  have hsum_ne_top : ∑' k : ℕ, ∫⁻ z in ball (0 : ℂ) r, ‖F k z‖ₑ ∂diskAreaMeasure ≠ ∞ := by
    have hterm : ∀ k : ℕ,
        ∫⁻ z in ball (0 : ℂ) r, ‖F k z‖ₑ ∂diskAreaMeasure ≤ ENNReal.ofReal (C * (r / R) ^ k) :=
      fun k ↦
      calc
        ∫⁻ z in ball (0 : ℂ) r, ‖F k z‖ₑ ∂diskAreaMeasure
            ≤ ∫⁻ _z in ball (0 : ℂ) r, ENNReal.ofReal (C * (r / R) ^ k) ∂diskAreaMeasure := by
              refine setLIntegral_mono' isOpen_ball.measurableSet fun z hz ↦ ?_
              rw [← ofReal_norm]
              refine ENNReal.ofReal_le_ofReal ?_
              have hzr : ‖z‖ < r := mem_ball_zero_iff.mp hz
              dsimp only [F]
              rw [norm_mul, norm_mul, norm_star, norm_pow, norm_pow, div_pow]
              exact (mul_le_mul (hcoeff k)
                (mul_le_mul (pow_le_one₀ (norm_nonneg z) (hzr.le.trans hr1.le))
                  (pow_le_pow_left₀ (norm_nonneg _) hzr.le k)
                  (pow_nonneg (norm_nonneg _) _) zero_le_one)
                (by positivity) (by positivity)).trans_eq (by ring)
        _ = ENNReal.ofReal (C * (r / R) ^ k) * diskAreaMeasure (ball (0 : ℂ) r) :=
              setLIntegral_const _ _
        _ ≤ ENNReal.ofReal (C * (r / R) ^ k) * 1 := by gcongr; exact prob_le_one
        _ = ENNReal.ofReal (C * (r / R) ^ k) := mul_one _
    have hfin : ∑' k : ℕ, ENNReal.ofReal (C * (r / R) ^ k) < ∞ := by
      rw [← ENNReal.ofReal_tsum_of_nonneg (fun k ↦ mul_nonneg hC_nn (pow_nonneg (by positivity) _))
        hgeom]
      exact ENNReal.ofReal_lt_top
    exact ((tsum_le_tsum hterm).trans_lt hfin).ne
  rw [setIntegral_congr_fun isOpen_ball.measurableSet htsum_pt, integral_tsum hmeas hsum_ne_top]
  have hterm_int : ∀ k : ℕ, ∫ z in ball (0 : ℂ) r, F k z ∂diskAreaMeasure =
      if k = m then b m * ((r ^ (2 * m + 2) / (m + 1 : ℝ) : ℝ) : ℂ) else 0 := fun k ↦ by
    dsimp only [F]
    rw [integral_const_mul, Complex.setIntegral_star_pow_mul_pow_diskAreaMeasure hr0.le hr1.le m k]
    by_cases hkm : k = m
    · subst hkm; simp
    · simp [hkm, Ne.symm hkm]
  simp_rw [hterm_int]
  exact tsum_ite_eq m _

private lemma sum_norm_taylorCoeffCLM_sq_div_le (g : DiskBergmanSpace 2) (N : ℕ) :
    ∑ n ∈ Finset.range N, ‖DiskBergmanSpace.taylorCoeffCLM 2 n g‖ ^ 2 / (n + 1 : ℝ) ≤
      ‖g‖ ^ 2 := by
  let b : ℕ → ℂ := fun k ↦ DiskBergmanSpace.taylorCoeffCLM 2 k g
  have hfor_r : ∀ r ∈ Ioo (0 : ℝ) 1,
      ∑ n ∈ Finset.range N, ‖b n‖ ^ 2 * (r ^ (2 * n + 2) / (n + 1 : ℝ)) ≤ ‖g‖ ^ 2 := by
    intro r ⟨hr0, hr1⟩
    let S : ℂ → ℂ := fun z ↦ ∑ n ∈ Finset.range N, b n * z ^ n
    have hg_cont : ContinuousOn (g : ℂ → ℂ) (closedBall (0 : ℂ) r) :=
      g.continuousOn.mono (closedBall_subset_ball hr1)
    have hS_cont : Continuous S := by fun_prop
    have hint_on : ∀ h : ℂ → ℂ, ContinuousOn h (closedBall (0 : ℂ) r) →
        IntegrableOn h (ball (0 : ℂ) r) diskAreaMeasure := fun h hh ↦ by
      rw [IntegrableOn, diskAreaMeasure_def, Measure.restrict_smul,
        Measure.restrict_restrict isOpen_ball.measurableSet,
        inter_eq_left.mpr (ball_subset_ball hr1.le)]
      exact ((hh.integrableOn_compact (isCompact_closedBall 0 r)).mono_set
        ball_subset_closedBall).smul_measure ENNReal.ofReal_ne_top
    have hint_gg : IntegrableOn (fun z ↦ star (g z) * g z) (ball (0 : ℂ) r) diskAreaMeasure :=
      hint_on _ ((continuous_star.comp_continuousOn hg_cont).mul hg_cont)
    have hint_gS : IntegrableOn (fun z ↦ star (g z) * S z) (ball (0 : ℂ) r) diskAreaMeasure :=
      hint_on _ ((continuous_star.comp_continuousOn hg_cont).mul hS_cont.continuousOn)
    have hint_Sg : IntegrableOn (fun z ↦ star (S z) * g z) (ball (0 : ℂ) r) diskAreaMeasure :=
      hint_on _ ((continuous_star.comp hS_cont).continuousOn.mul hg_cont)
    have hint_SS : IntegrableOn (fun z ↦ star (S z) * S z) (ball (0 : ℂ) r) diskAreaMeasure :=
      hint_on _ ((continuous_star.comp hS_cont).continuousOn.mul hS_cont.continuousOn)
    let Sr : ℝ := ∑ n ∈ Finset.range N, ‖b n‖ ^ 2 * (r ^ (2 * n + 2) / (n + 1 : ℝ))
    have hSg : ∫ z in ball (0 : ℂ) r, star (S z) * g z ∂diskAreaMeasure = (Sr : ℂ) := by
      have hpt : ∀ z : ℂ, star (S z) * g z =
          ∑ n ∈ Finset.range N, star (b n) * (star (z ^ n) * g z) := fun z ↦ by
        simp only [S, star_sum, Finset.sum_mul]
        exact Finset.sum_congr rfl fun n _ ↦ by rw [star_mul', mul_assoc]
      simp_rw [hpt]
      have hterm_int : ∀ n ∈ Finset.range N,
          IntegrableOn (fun z ↦ star (b n) * (star (z ^ n) * g z)) (ball (0 : ℂ) r)
            diskAreaMeasure := fun n _ ↦ hint_on _ (continuousOn_const.mul
        ((continuous_star.comp (continuous_pow n)).continuousOn.mul hg_cont))
      rw [integral_finsetSum _ hterm_int]
      dsimp only [Sr]; push_cast
      refine Finset.sum_congr rfl fun n _ ↦ ?_
      rw [integral_const_mul, setIntegral_star_pow_mul_bergman g hr0 hr1 n, ← mul_assoc,
        Complex.star_def, Complex.conj_mul']
      push_cast; rfl
    have hgS : ∫ z in ball (0 : ℂ) r, star (g z) * S z ∂diskAreaMeasure = (Sr : ℂ) := by
      have hpt : (fun z ↦ star (g z) * S z) =
          fun z ↦ Complex.conjCLE.toContinuousLinearMap (star (S z) * g z) := by
        funext z; simp [mul_comm]
      rw [hpt, ContinuousLinearMap.integral_comp_comm Complex.conjCLE.toContinuousLinearMap hint_Sg,
        hSg]
      simp
    have hSS : ∫ z in ball (0 : ℂ) r, star (S z) * S z ∂diskAreaMeasure = (Sr : ℂ) := by
      have hpt : ∀ z : ℂ, star (S z) * S z = ∑ m ∈ Finset.range N, ∑ n ∈ Finset.range N,
          (star (b m) * b n) * (star (z ^ m) * z ^ n) := fun z ↦ by
        simp only [S, star_sum]
        rw [Finset.sum_mul]
        refine Finset.sum_congr rfl fun m _ ↦ ?_
        rw [Finset.mul_sum]
        exact Finset.sum_congr rfl fun n _ ↦ by rw [star_mul']; ring
      simp_rw [hpt]
      rw [integral_finsetSum _ fun m _ ↦ hint_on _ (by fun_prop : Continuous _).continuousOn]
      dsimp only [Sr]; push_cast
      refine Finset.sum_congr rfl fun m hm ↦ ?_
      rw [integral_finsetSum _ fun n _ ↦ hint_on _ (by fun_prop : Continuous _).continuousOn]
      have hinner : ∀ n ∈ Finset.range N,
          ∫ z in ball (0 : ℂ) r, (star (b m) * b n) * (star (z ^ m) * z ^ n) ∂diskAreaMeasure =
            if m = n then (star (b m) * b m) * ((r ^ (2 * m + 2) / (m + 1 : ℝ) : ℝ) : ℂ)
            else 0 := fun n _ ↦ by
        rw [integral_const_mul,
          Complex.setIntegral_star_pow_mul_pow_diskAreaMeasure hr0.le hr1.le m n]
        split_ifs with hmn
        · subst hmn; rfl
        · simp
      rw [Finset.sum_congr rfl hinner, Finset.sum_ite_eq (Finset.range N) m]
      simp only [hm, ↓reduceIte, Complex.star_def, Complex.conj_mul']
      push_cast; rfl
    have hexpand : ∫ z in ball (0 : ℂ) r, ((‖g z - S z‖ ^ 2 : ℝ) : ℂ) ∂diskAreaMeasure =
        ((∫ z in ball (0 : ℂ) r, ‖g z‖ ^ 2 ∂diskAreaMeasure : ℝ) : ℂ) - (Sr : ℂ) := by
      have hpt1 : (fun z ↦ ((‖g z - S z‖ ^ 2 : ℝ) : ℂ)) =
          fun z ↦ (star (g z) * g z - star (g z) * S z) - star (S z) * g z + star (S z) * S z := by
        funext z; push_cast; rw [← Complex.conj_mul', ← Complex.star_def, star_sub]; ring
      have hgg : ∫ z in ball (0 : ℂ) r, star (g z) * g z ∂diskAreaMeasure =
          ((∫ z in ball (0 : ℂ) r, ‖g z‖ ^ 2 ∂diskAreaMeasure : ℝ) : ℂ) := by
        rw [← integral_complex_ofReal]
        exact setIntegral_congr_fun isOpen_ball.measurableSet fun z _ ↦ by
          push_cast; rw [Complex.star_def, Complex.conj_mul']
      have hint12 : IntegrableOn (fun z ↦ star (g z) * g z - star (g z) * S z)
          (ball (0 : ℂ) r) diskAreaMeasure := hint_gg.sub hint_gS
      have hint123 : IntegrableOn (fun z ↦ (star (g z) * g z - star (g z) * S z) -
          star (S z) * g z) (ball (0 : ℂ) r) diskAreaMeasure := hint12.sub hint_Sg
      rw [hpt1, integral_add hint123 hint_SS, integral_sub hint12 hint_Sg,
        integral_sub hint_gg hint_gS, hgg, hgS, hSg, hSS]
      ring
    have hnonneg : 0 ≤ (∫ z in ball (0 : ℂ) r, ‖g z‖ ^ 2 ∂diskAreaMeasure) - Sr := by
      have hre := congrArg Complex.re hexpand
      rw [integral_complex_ofReal, Complex.ofReal_re, Complex.sub_re, Complex.ofReal_re,
        Complex.ofReal_re] at hre
      rw [← hre]
      exact setIntegral_nonneg isOpen_ball.measurableSet fun _ _ ↦ sq_nonneg _
    have hle_norm : ∫ z in ball (0 : ℂ) r, ‖g z‖ ^ 2 ∂diskAreaMeasure ≤ ‖g‖ ^ 2 := by
      have hle := setIntegral_le_integral (s := ball (0 : ℂ) r)
        (by simpa using g.integrable_norm_rpow) (Eventually.of_forall fun _ ↦ sq_nonneg _)
      rwa [← (by simpa using g.norm_rpow_eq_integral :
        ‖g‖ ^ 2 = ∫ z, ‖g z‖ ^ 2 ∂diskAreaMeasure)] at hle
    linarith
  have htend : Tendsto (fun r : ℝ ↦ ∑ n ∈ Finset.range N,
        ‖b n‖ ^ 2 * (r ^ (2 * n + 2) / (n + 1 : ℝ))) (𝓝[<] (1 : ℝ))
      (𝓝 (∑ n ∈ Finset.range N, ‖b n‖ ^ 2 / (n + 1 : ℝ))) := by
    have hcont : Continuous (fun r : ℝ ↦ ∑ n ∈ Finset.range N,
        ‖b n‖ ^ 2 * (r ^ (2 * n + 2) / (n + 1 : ℝ))) := by fun_prop
    simpa [one_pow, div_eq_mul_inv] using (hcont.tendsto (1 : ℝ)).mono_left nhdsWithin_le_nhds
  exact le_of_tendsto htend (Filter.eventually_of_mem (Ioo_mem_nhdsLT zero_lt_one) hfor_r)

/-- **Sharp $p = 2$ pointwise evaluation bound in `DiskDirichletSpace 2`** (exact constant `1`):
`‖f z‖ ≤ (1 + Real.sqrt (Real.log (1 / (1 - ‖z‖ ^ 2)))) * ‖f‖` on `Metric.ball (0 : ℂ) 1`. -/
theorem norm_eval_le_two (f : DiskDirichletSpace 2) {z : ℂ} (hz : z ∈ ball (0 : ℂ) 1) :
    ‖f z‖ ≤ (1 + Real.sqrt (Real.log (1 / (1 - ‖z‖ ^ 2)))) * ‖f‖ := by
  have hz_lt : ‖z‖ < 1 := mem_ball_zero_iff.mp hz
  have h1z_pos : 0 < 1 - ‖z‖ ^ 2 := by nlinarith [norm_nonneg z]
  have hlog_sum : HasSum (fun n : ℕ ↦ (‖z‖ ^ 2) ^ (n + 1) / (n + 1 : ℝ))
      (Real.log (1 / (1 - ‖z‖ ^ 2))) := by
    rw [one_div, Real.log_inv]
    refine Real.hasSum_pow_div_log_of_abs_lt_one ?_
    rw [abs_of_nonneg (sq_nonneg _)]; nlinarith [norm_nonneg z]
  have hsub_sum : HasSum (fun n : ℕ ↦ taylorCoeffCLM 2 (n + 1) f * z ^ (n + 1)) (f z - f 0) := by
    have hfull := (hasSum_nat_add_iff' (f := fun n ↦ taylorCoeffCLM 2 n f * z ^ n) 1).mpr
      (f.hasSum_taylorCoeffCLM_mul_pow hz)
    simpa [Finset.sum_range_one] using hfull
  have hpartial : ∀ N : ℕ,
      ‖∑ n ∈ Finset.range N, taylorCoeffCLM 2 (n + 1) f * z ^ (n + 1)‖ ≤
        ‖f.derivBergman‖ * Real.sqrt (Real.log (1 / (1 - ‖z‖ ^ 2))) := fun N ↦ by
    let u : ℕ → ℝ := fun n ↦ Real.sqrt (n + 1 : ℝ) * ‖taylorCoeffCLM 2 (n + 1) f‖
    let v : ℕ → ℝ := fun n ↦ ‖z‖ ^ (n + 1) / Real.sqrt (n + 1 : ℝ)
    have htri : ‖∑ n ∈ Finset.range N, taylorCoeffCLM 2 (n + 1) f * z ^ (n + 1)‖ ≤
        ∑ n ∈ Finset.range N, u n * v n := by
      refine (norm_sum_le _ _).trans_eq (Finset.sum_congr rfl fun n _ ↦ ?_)
      have hsq_ne : Real.sqrt (n + 1 : ℝ) ≠ 0 := (Real.sqrt_pos.mpr (by positivity)).ne'
      dsimp only [u, v]; rw [norm_mul, norm_pow]; field_simp [hsq_ne]
    have hu_sum : ∑ n ∈ Finset.range N, u n ^ 2 ≤ ‖f.derivBergman‖ ^ 2 := by
      refine (Finset.sum_congr rfl fun n _ ↦ ?_).trans_le
        (sum_norm_taylorCoeffCLM_sq_div_le f.derivBergman N)
      have hn_pos : (0 : ℝ) < (n + 1 : ℝ) := by positivity
      dsimp only [u]
      rw [mul_pow, Real.sq_sqrt hn_pos.le, f.taylorCoeffCLM_derivBergman n, norm_mul, mul_pow,
        show ‖((n + 1 : ℂ))‖ = (n + 1 : ℝ) from by
          rw [show ((n + 1 : ℂ)) = (((n + 1 : ℝ) : ℂ)) by push_cast; rfl,
            Complex.norm_of_nonneg hn_pos.le]]
      field_simp [hn_pos.ne']
    have hv_sum : ∑ n ∈ Finset.range N, v n ^ 2 ≤ Real.log (1 / (1 - ‖z‖ ^ 2)) := by
      have hterm : ∀ n : ℕ, v n ^ 2 = (‖z‖ ^ 2) ^ (n + 1) / (n + 1 : ℝ) := fun n ↦ by
        dsimp only [v]; rw [div_pow, Real.sq_sqrt (by positivity), ← pow_mul, ← pow_mul, mul_comm]
      simp_rw [hterm]; rw [← hlog_sum.tsum_eq]
      exact hlog_sum.summable.sum_le_tsum (Finset.range N) fun n _ ↦ by positivity
    have hsq_le : (∑ n ∈ Finset.range N, u n * v n) ^ 2 ≤
        (‖f.derivBergman‖ * Real.sqrt (Real.log (1 / (1 - ‖z‖ ^ 2)))) ^ 2 := by
      rw [mul_pow, Real.sq_sqrt
        (Real.log_nonneg ((one_le_div h1z_pos).mpr (by nlinarith [norm_nonneg z])))]
      exact (Finset.sum_mul_sq_le_sq_mul_sq (Finset.range N) u v).trans
        (mul_le_mul hu_sum hv_sum (Finset.sum_nonneg fun _ _ ↦ sq_nonneg _) (sq_nonneg _))
    have hsqrt := Real.le_sqrt_of_sq_le hsq_le
    rw [Real.sqrt_sq (mul_nonneg (norm_nonneg _) (Real.sqrt_nonneg _))] at hsqrt
    exact htri.trans hsqrt
  have hsub_le : ‖f z - f 0‖ ≤ ‖f.derivBergman‖ * Real.sqrt (Real.log (1 / (1 - ‖z‖ ^ 2))) :=
    le_of_tendsto (continuous_norm.continuousAt.tendsto.comp hsub_sum.tendsto_sum_nat)
      (Eventually.of_forall hpartial)
  calc
    ‖f z‖ = ‖f 0 + (f z - f 0)‖ := by rw [add_sub_cancel]
    _ ≤ ‖f 0‖ + ‖f z - f 0‖ := norm_add_le _ _
    _ ≤ ‖f‖ + ‖f‖ * Real.sqrt (Real.log (1 / (1 - ‖z‖ ^ 2))) :=
          add_le_add f.norm_apply_zero_le
            (hsub_le.trans (mul_le_mul_of_nonneg_right f.norm_derivBergman_le (Real.sqrt_nonneg _)))
    _ = (1 + Real.sqrt (Real.log (1 / (1 - ‖z‖ ^ 2)))) * ‖f‖ := by ring

/-- Pointwise evaluation bound in `DiskDirichletSpace 2`:
there exists `C > 0` such that
`‖f z‖ ≤ C * (1 + Real.sqrt (Real.log (1 / (1 - ‖z‖ ^ 2)))) * ‖f‖` for all
`f : DiskDirichletSpace 2` and `z ∈ Metric.ball (0 : ℂ) 1`. -/
theorem exists_norm_eval_le_two :
    ∃ C > 0, ∀ f : DiskDirichletSpace 2, ∀ z ∈ ball (0 : ℂ) 1,
      ‖f z‖ ≤ C * (1 + Real.sqrt (Real.log (1 / (1 - ‖z‖ ^ 2)))) * ‖f‖ :=
  ⟨1, zero_lt_one, fun f z hz ↦ by simpa using norm_eval_le_two f hz⟩

end CaseTwo

/-- Pointwise evaluation bound for `f : DiskDirichletSpace p` when `p = 2`:
`‖f z‖ ≤ (1 + Real.sqrt (Real.log (1 / (1 - ‖z‖ ^ 2)))) * ‖f‖` on `Metric.ball (0 : ℂ) 1`. -/
theorem norm_eval_le_of_eq_two {p : ℝ} [Fact (1 ≤ p)] (hp : p = 2) (f : DiskDirichletSpace p)
    {z : ℂ} (hz : z ∈ ball (0 : ℂ) 1) :
    ‖f z‖ ≤ (1 + Real.sqrt (Real.log (1 / (1 - ‖z‖ ^ 2)))) * ‖f‖ := by
  subst hp
  exact norm_eval_le_two f hz

/-! ### Radial Limit at $1$ for $p > 2$ -/

section RadialLimitOneBasic

variable {p : ℝ}

/-- Candidate radial limit of `f : DiskDirichletSpace p` at $1 \in \partial\mathbb{D}$:
`f 0 + ∫ t in (0 : ℝ)..1, f.derivBergman (t : ℂ)`. -/
@[expose] def radialLimitOne (f : DiskDirichletSpace p) : ℂ :=
  f 0 + ∫ t in (0 : ℝ)..1, f.derivBergman (t : ℂ)

/-- Definitional expansion of `DiskDirichletSpace.radialLimitOne`. -/
theorem radialLimitOne_def (f : DiskDirichletSpace p) :
    radialLimitOne f = f 0 + ∫ t in (0 : ℝ)..1, f.derivBergman (t : ℂ) :=
  rfl

end RadialLimitOneBasic

section RadialLimitOne

variable {p : ℝ} [Fact (1 ≤ p)]

/-- For `2 < p`, `t ↦ f.derivBergman (t : ℂ)` is interval-integrable on `[0, 1]`. -/
theorem intervalIntegrable_derivBergman_of_two_lt (hp : 2 < p) (f : DiskDirichletSpace p) :
    IntervalIntegrable (fun t : ℝ ↦ f.derivBergman (t : ℂ)) volume (0 : ℝ) 1 := by
  have hp0 : 0 < p := p_pos' (p := p)
  have hgt : -1 < -(2 / p) := by have := (div_lt_one hp0).mpr hp; linarith
  have hpow_int : IntegrableOn (fun t : ℝ ↦ (1 - t) ^ (-(2 / p))) (Ioo (0 : ℝ) 1) volume := by
    have hpre : (fun t : ℝ ↦ 1 - t) ⁻¹' Ioo (0 : ℝ) 1 = Ioo (0 : ℝ) 1 := by
      ext t; simp only [mem_preimage, mem_Ioo]
      exact ⟨fun ⟨h1, h2⟩ ↦ ⟨by linarith, by linarith⟩, fun ⟨h1, h2⟩ ↦ ⟨by linarith, by linarith⟩⟩
    rw [IntegrableOn, ← hpre]
    exact ((Measure.measurePreserving_sub_left volume (1 : ℝ)).integrableOn_comp_preimage
      (Homeomorph.subLeft (1 : ℝ)).measurableEmbedding).mpr
      ((intervalIntegral.integrableOn_Ioo_rpow_iff zero_lt_one).mpr hgt)
  rw [intervalIntegrable_iff_integrableOn_Ioo_of_le zero_le_one]
  refine (hpow_int.mul_const ‖f.derivBergman‖).mono'
    ((f.derivBergman.continuousOn.comp Complex.continuous_ofReal.continuousOn fun t ht ↦ by
      rw [mem_ball_zero_iff, Complex.norm_of_nonneg ht.1.le]; exact ht.2).aestronglyMeasurable
      measurableSet_Ioo) ?_
  filter_upwards [ae_restrict_mem measurableSet_Ioo] with t ⟨ht0, ht1⟩
  have hev := f.derivBergman.norm_eval_le (z := (t : ℂ)) (by
    rw [mem_ball_zero_iff, Complex.norm_of_nonneg ht0.le]; exact ht1)
  rw [Complex.norm_of_nonneg ht0.le] at hev
  exact hev.trans (mul_le_mul_of_nonneg_right
    (Real.rpow_le_rpow_of_nonpos (sub_pos.mpr ht1) (by nlinarith)
      (neg_nonpos.mpr (div_nonneg zero_le_two hp0.le))) (norm_nonneg _))

/-- For `2 < p`, every `f : DiskDirichletSpace p` has finite radial limit `radialLimitOne f`
as `r → 1⁻`. -/
theorem tendsto_radialLimitOne (hp : 2 < p) (f : DiskDirichletSpace p) :
    Tendsto (fun r : ℝ ↦ f (r : ℂ)) (𝓝[<] (1 : ℝ)) (𝓝 (radialLimitOne f)) := by
  have hint_Icc : IntegrableOn (fun t : ℝ ↦ f.derivBergman (t : ℂ)) (uIcc (0 : ℝ) 1) volume := by
    rw [uIcc_of_le zero_le_one]
    exact (intervalIntegrable_iff_integrableOn_Icc_of_le zero_le_one).mp
      (intervalIntegrable_derivBergman_of_two_lt hp f)
  have hcont : ContinuousOn (fun r : ℝ ↦ f 0 + ∫ t in (0 : ℝ)..r, f.derivBergman (t : ℂ))
      (Icc (0 : ℝ) 1) :=
    continuousOn_const.add (by
      simpa [uIcc_of_le zero_le_one] using
        intervalIntegral.continuousOn_primitive_interval hint_Icc)
  have hlim : Tendsto (fun r : ℝ ↦ f 0 + ∫ t in (0 : ℝ)..r, f.derivBergman (t : ℂ))
      (𝓝[<] (1 : ℝ)) (𝓝 (radialLimitOne f)) :=
    ((hcont 1 ⟨zero_le_one, le_rfl⟩).tendsto).mono_left (nhdsWithin_le_iff.mpr (by
      filter_upwards [Ioo_mem_nhdsLT zero_lt_one] with r ⟨hr0, hr1⟩; exact ⟨hr0.le, hr1.le⟩))
  refine hlim.congr' ?_
  filter_upwards [Ioo_mem_nhdsLT zero_lt_one] with r ⟨hr0, hr1⟩
  have hderiv : ∀ t ∈ uIcc (0 : ℝ) r,
      HasDerivAt (fun s : ℝ ↦ f (s : ℂ)) (f.derivBergman (t : ℂ)) t := fun t ht ↦ by
    rw [uIcc_of_le hr0.le] at ht
    have htB : (t : ℂ) ∈ ball (0 : ℂ) 1 := by
      rw [mem_ball_zero_iff, Complex.norm_of_nonneg ht.1]; exact ht.2.trans_lt hr1
    have hf' : HasDerivAt f (f.derivBergman (t : ℂ)) (t : ℂ) := by
      rw [← f.deriv_eq_derivBergman htB]
      exact (f.differentiableOn.differentiableAt (isOpen_ball.mem_nhds htB)).hasDerivAt
    exact hf'.comp_ofReal
  have hcont_r : ContinuousOn (fun t : ℝ ↦ f.derivBergman (t : ℂ)) (uIcc (0 : ℝ) r) := by
    rw [uIcc_of_le hr0.le]
    exact f.derivBergman.continuousOn.comp Complex.continuous_ofReal.continuousOn fun t ht ↦ by
      rw [mem_ball_zero_iff, Complex.norm_of_nonneg ht.1]; exact ht.2.trans_lt hr1
  rw [intervalIntegral.integral_eq_sub_of_hasDerivAt hderiv hcont_r.intervalIntegrable,
    Complex.ofReal_zero, add_sub_cancel]

/-- Operator-norm bound for the radial limit at `1` when `2 < p`:
`‖radialLimitOne f‖ ≤ (1 + (1 - 2 / p)⁻¹) * ‖f‖`. -/
theorem norm_radialLimitOne_le (hp : 2 < p) (f : DiskDirichletSpace p) :
    ‖radialLimitOne f‖ ≤ (1 + (1 - 2 / p)⁻¹) * ‖f‖ := by
  refine le_of_tendsto (continuous_norm.continuousAt.tendsto.comp (tendsto_radialLimitOne hp f)) ?_
  filter_upwards [Ioo_mem_nhdsLT zero_lt_one] with r ⟨hr0, hr1⟩
  exact norm_eval_le_of_two_lt hp f (by
    rw [mem_ball_zero_iff, Complex.norm_of_nonneg hr0.le]; exact hr1)

end RadialLimitOne

section EvalOneCLMDef

variable (p : ℝ) [Fact (1 ≤ p)]

/-- Bounded linear functional `f ↦ lim_{r → 1⁻} f(r)` on `DiskDirichletSpace p` for `2 < p`. -/
@[expose] def evalOneCLM (hp : 2 < p) : DiskDirichletSpace p →L[ℂ] ℂ :=
  LinearMap.mkContinuous
    { toFun := radialLimitOne
      map_add' := fun f g ↦ by
        rw [radialLimitOne_def, radialLimitOne_def, radialLimitOne_def, add_apply,
          derivBergman_add]
        have hadd := intervalIntegral.integral_add
          (intervalIntegrable_derivBergman_of_two_lt hp f)
          (intervalIntegrable_derivBergman_of_two_lt hp g)
        change f 0 + g 0 + ∫ t in (0 : ℝ)..1, (f.derivBergman (t : ℂ) + g.derivBergman (t : ℂ)) = _
        rw [hadd]; ring
      map_smul' := fun c f ↦ by
        rw [radialLimitOne_def, radialLimitOne_def, smul_apply, derivBergman_smul,
          RingHom.id_apply, smul_eq_mul]
        change c * f 0 + ∫ t in (0 : ℝ)..1, c * f.derivBergman (t : ℂ) = _
        rw [intervalIntegral.integral_const_mul, mul_add] }
    (1 + (1 - 2 / p)⁻¹) (fun f ↦ norm_radialLimitOne_le hp f)

end EvalOneCLMDef

section EvalOneCLMLemmas

variable {p : ℝ} [Fact (1 ≤ p)]

@[simp, grind =]
theorem evalOneCLM_apply (hp : 2 < p) (f : DiskDirichletSpace p) :
    evalOneCLM p hp f = radialLimitOne f :=
  rfl

/-- Every monomial evaluates to `1` under `evalOneCLM p hp`. -/
@[grind =]
theorem evalOneCLM_monomial (hp : 2 < p) (n : ℕ) :
    evalOneCLM p hp (monomial p n) = 1 := by
  have hlim := tendsto_radialLimitOne hp (monomial p n)
  have hval : Tendsto (fun r : ℝ ↦ (monomial p n) (r : ℂ)) (𝓝[<] (1 : ℝ)) (𝓝 (1 : ℂ)) := by
    have hc : Tendsto (fun r : ℝ ↦ (r : ℂ) ^ n) (𝓝[<] (1 : ℝ)) (𝓝 (1 : ℂ)) := by
      simpa using ((Complex.continuous_ofReal.tendsto (1 : ℝ)).pow n).mono_left nhdsWithin_le_nhds
    refine hc.congr' ?_
    filter_upwards [Ioo_mem_nhdsLT zero_lt_one] with r ⟨hr0, hr1⟩
    rw [monomial_apply_of_mem p n (by
      rw [mem_ball_zero_iff, Complex.norm_of_nonneg hr0.le]; exact hr1)]
  exact tendsto_nhds_unique hlim hval

end EvalOneCLMLemmas

/-! ### Continuous Embedding $D^p \hookrightarrow A^p$ and Bergman Isomorphism -/

section BergmanEmbeddingAndIso

variable {p : ℝ} [Fact (1 ≤ p)]

omit [Fact (1 ≤ p)] in
private lemma measurable_bergman (g : DiskBergmanSpace p) : Measurable (g : ℂ → ℂ) := by
  classical
  refine measurable_of_isOpen fun U hU ↦ ?_
  have hsplit : (g : ℂ → ℂ) ⁻¹' U = (ball (0 : ℂ) 1 ∩ (g : ℂ → ℂ) ⁻¹' U) ∪
      (if (0 : ℂ) ∈ U then (ball (0 : ℂ) 1)ᶜ else ∅) := by
    ext z; by_cases hz : z ∈ ball (0 : ℂ) 1
    · simp [hz]
    · by_cases h0 : (0 : ℂ) ∈ U <;> simp [hz, h0, g.apply_of_notMem hz]
  rw [hsplit]
  refine (g.continuousOn.isOpen_inter_preimage isOpen_ball hU).measurableSet.union ?_
  split_ifs
  · exact isOpen_ball.measurableSet.compl
  · exact MeasurableSet.empty

omit [Fact (1 ≤ p)] in
private lemma radialAverage_eq_dslope (g : DiskBergmanSpace p) {z : ℂ}
    (hz : z ∈ ball (0 : ℂ) 1) :
    ∫ t in (0 : ℝ)..1, g ((t : ℂ) * z) = dslope (ofZeroDeriv 0 g : ℂ → ℂ) 0 z := by
  by_cases hz0 : z = 0
  · subst hz0
    rw [dslope_same, (ofZeroDeriv 0 g).deriv_eq_derivBergman (mem_ball_self zero_lt_one),
      derivBergman_ofZeroDeriv]
    simp
  · rw [dslope_of_ne _ hz0, slope_def_field, sub_zero, ofZeroDeriv_apply_of_mem 0 g hz,
      ofZeroDeriv_apply_zero, zero_add, sub_zero, intervalIntegral.integral_const_mul,
      mul_div_cancel_left₀ _ hz0]

omit [Fact (1 ≤ p)] in
private lemma differentiableOn_radialAverage (g : DiskBergmanSpace p) :
    DifferentiableOn ℂ (fun z : ℂ ↦ ∫ t in (0 : ℝ)..1, g ((t : ℂ) * z)) (ball (0 : ℂ) 1) :=
  ((differentiableOn_dslope (isOpen_ball.mem_nhds (mem_ball_self zero_lt_one))).mpr
    (ofZeroDeriv 0 g).differentiableOn).congr fun _ hz ↦ radialAverage_eq_dslope g hz

private lemma memLp_and_norm_radialAverage (g : DiskBergmanSpace p) :
    ∃ hmem : MemLp (fun z : ℂ ↦ ∫ t in (0 : ℝ)..1, g ((t : ℂ) * z))
        (ENNReal.ofReal p) diskAreaMeasure,
      ‖DiskBergmanSpace.mkOfDifferentiableOn p (fun z : ℂ ↦ ∫ t in (0 : ℝ)..1, g ((t : ℂ) * z))
        (differentiableOn_radialAverage g) hmem‖ ≤ ‖g‖ := by
  have hp0 : 0 < p := p_pos' (p := p)
  have hp_ne : ENNReal.ofReal p ≠ 0 := (ENNReal.ofReal_pos.mpr hp0).ne'
  let H : ℂ → ℂ := fun z ↦ ∫ t in (0 : ℝ)..1, g ((t : ℂ) * z)
  have hH_sm : AEStronglyMeasurable H diskAreaMeasure :=
    aestronglyMeasurable_diskAreaMeasure_of_continuousOn
      (differentiableOn_radialAverage g).continuousOn
  let μI : Measure ℝ := volume.restrict (Ioc (0 : ℝ) 1)
  have hμI_prob : IsProbabilityMeasure μI := ⟨by
    change volume.restrict (Ioc (0 : ℝ) 1) univ = 1
    rw [Measure.restrict_apply_univ, Real.volume_Ioc]; simp⟩
  have hpt : ∀ z ∈ ball (0 : ℂ) 1,
      ENNReal.ofReal (‖H z‖ ^ p) ≤
        ∫⁻ t, ENNReal.ofReal (‖g ((t : ℂ) * z)‖ ^ p) ∂μI := fun z hz ↦ by
    have hcont : ContinuousOn (fun t : ℝ ↦ g ((t : ℂ) * z)) (Icc (0 : ℝ) 1) :=
      g.continuousOn.comp (Complex.continuous_ofReal.mul continuous_const).continuousOn
        fun t ht ↦ real_mul_mem_ball' ht hz
    have h1_int : Integrable (fun t : ℝ ↦ ‖g ((t : ℂ) * z)‖) μI :=
      (hcont.norm.integrableOn_compact isCompact_Icc).mono_set Ioc_subset_Icc_self
    have hp_int : Integrable (fun t : ℝ ↦ ‖g ((t : ℂ) * z)‖ ^ p) μI :=
      ((hcont.norm.rpow_const fun _ _ ↦ Or.inr hp0.le).integrableOn_compact
        isCompact_Icc).mono_set Ioc_subset_Icc_self
    have hnorm : ‖H z‖ ≤ ∫ t, ‖g ((t : ℂ) * z)‖ ∂μI := by
      dsimp only [H]; rw [intervalIntegral.integral_of_le zero_le_one]
      exact norm_integral_le_integral_norm _
    have hjensen := (Real.rpow_le_rpow (norm_nonneg _) hnorm hp0.le).trans
      (DiskBergmanSpace.rpow_integral_norm_le_integral_norm_rpow (p := p) h1_int hp_int)
    rw [← ofReal_integral_eq_lintegral_ofReal hp_int
      (Eventually.of_forall fun _ ↦ Real.rpow_nonneg (norm_nonneg _) _)]
    exact ENNReal.ofReal_le_ofReal hjensen
  have hmeas_prod : Measurable (fun q : ℂ × ℝ ↦ ENNReal.ofReal (‖g ((q.2 : ℂ) * q.1)‖ ^ p)) := by
    have hmul : Measurable (fun q : ℂ × ℝ ↦ (q.2 : ℂ) * q.1) :=
      (Complex.continuous_ofReal.measurable.comp measurable_snd).mul measurable_fst
    exact ENNReal.measurable_ofReal.comp (((measurable_bergman g).comp hmul).norm.pow_const p)
  have hlint_le : ∫⁻ z, ‖H z‖ₑ ^ p ∂diskAreaMeasure ≤ ENNReal.ofReal (‖g‖ ^ p) := by
    have h1 : ∫⁻ z, ‖H z‖ₑ ^ p ∂diskAreaMeasure =
        ∫⁻ z, ENNReal.ofReal (‖H z‖ ^ p) ∂diskAreaMeasure :=
      lintegral_congr fun z ↦ by
        rw [← ofReal_norm, ENNReal.ofReal_rpow_of_nonneg (norm_nonneg _) hp0.le]
    rw [h1]
    calc
      ∫⁻ z, ENNReal.ofReal (‖H z‖ ^ p) ∂diskAreaMeasure
          ≤ ∫⁻ z, (∫⁻ t, ENNReal.ofReal (‖g ((t : ℂ) * z)‖ ^ p) ∂μI) ∂diskAreaMeasure :=
            lintegral_mono_ae (ae_mem_ball_diskAreaMeasure.mono hpt)
      _ = ∫⁻ t, (∫⁻ z, ENNReal.ofReal (‖g ((t : ℂ) * z)‖ ^ p) ∂diskAreaMeasure) ∂μI :=
            lintegral_lintegral_swap hmeas_prod.aemeasurable
      _ ≤ ∫⁻ _t, ENNReal.ofReal (‖g‖ ^ p) ∂μI := by
            refine lintegral_mono_ae
              (ae_restrict_of_forall_mem measurableSet_Ioc fun t ht ↦ ?_)
            have ht0 : 0 ≤ t := ht.1.le
            have ht1 : t ≤ 1 := ht.2
            have heq_rad : ∫⁻ z, ENNReal.ofReal (‖g ((t : ℂ) * z)‖ ^ p) ∂diskAreaMeasure =
                ENNReal.ofReal (‖DiskBergmanSpace.radDil p t ht0 ht1 g‖ ^ p) := by
              rw [DiskBergmanSpace.norm_rpow_eq_integral,
                ofReal_integral_eq_lintegral_ofReal
                  (DiskBergmanSpace.radDil p t ht0 ht1 g).integrable_norm_rpow
                  (Eventually.of_forall fun _ ↦ Real.rpow_nonneg (norm_nonneg _) _)]
              exact lintegral_congr_ae (ae_mem_ball_diskAreaMeasure.mono fun z hz ↦ by
                dsimp only; rw [DiskBergmanSpace.radDil_apply_of_mem _ _ _ _ hz])
            rw [heq_rad]
            exact ENNReal.ofReal_le_ofReal (Real.rpow_le_rpow (norm_nonneg _)
              (DiskBergmanSpace.norm_radDil_le t ht0 ht1 g) hp0.le)
      _ = ENNReal.ofReal (‖g‖ ^ p) := by simp
  have hmem : MemLp H (ENNReal.ofReal p) diskAreaMeasure := by
    rw [memLp_iff_lintegral_rpow_eNorm_lt_top hp_ne ENNReal.ofReal_ne_top hH_sm,
      ENNReal.toReal_ofReal hp0.le]
    exact hlint_le.trans_lt ENNReal.ofReal_lt_top
  refine ⟨hmem, ?_⟩
  let HA := DiskBergmanSpace.mkOfDifferentiableOn p H (differentiableOn_radialAverage g) hmem
  have hpow : ‖HA‖ ^ p ≤ ‖g‖ ^ p := by
    have hHA_lint : ENNReal.ofReal (‖HA‖ ^ p) ≤ ENNReal.ofReal (‖g‖ ^ p) := by
      rw [DiskBergmanSpace.norm_rpow_eq_integral,
        ofReal_integral_eq_lintegral_ofReal HA.integrable_norm_rpow
          (Eventually.of_forall fun _ ↦ Real.rpow_nonneg (norm_nonneg _) _)]
      have hcongr : ∫⁻ z, ENNReal.ofReal (‖HA z‖ ^ p) ∂diskAreaMeasure =
          ∫⁻ z, ‖H z‖ₑ ^ p ∂diskAreaMeasure :=
        lintegral_congr_ae (ae_mem_ball_diskAreaMeasure.mono fun z hz ↦ by
          dsimp only
          rw [DiskBergmanSpace.mkOfDifferentiableOn_apply_of_mem _ _ _ _ hz,
            ← ofReal_norm, ENNReal.ofReal_rpow_of_nonneg (norm_nonneg _) hp0.le])
      rw [hcongr]
      exact hlint_le
    exact (ENNReal.ofReal_le_ofReal_iff (Real.rpow_nonneg (norm_nonneg _) _)).mp hHA_lint
  exact (Real.rpow_le_rpow_iff (norm_nonneg HA) (norm_nonneg g) hp0).mp hpow

/-- Every element of `DiskDirichletSpace p` belongs to
`MemLp _ (ENNReal.ofReal p) diskAreaMeasure`. -/
theorem memLp (f : DiskDirichletSpace p) :
    MemLp (f : ℂ → ℂ) (ENNReal.ofReal p) diskAreaMeasure := by
  obtain ⟨hH_mem, _⟩ := memLp_and_norm_radialAverage f.derivBergman
  refine ((memLp_const ‖f 0‖).add hH_mem.norm).mono'
    (aestronglyMeasurable_diskAreaMeasure_of_continuousOn f.continuousOn)
    (ae_mem_ball_diskAreaMeasure.mono fun z hz ↦ ?_)
  have hftc : f z = f 0 + z * ∫ t in (0 : ℝ)..1, f.derivBergman ((t : ℂ) * z) := by
    have h := f.sub_apply_zero_eq_integral hz
    rw [intervalIntegral.integral_const_mul] at h
    exact eq_add_of_sub_eq' h
  rw [hftc]
  calc
    ‖f 0 + z * ∫ t in (0 : ℝ)..1, f.derivBergman ((t : ℂ) * z)‖
        ≤ ‖f 0‖ + ‖z‖ * ‖∫ t in (0 : ℝ)..1, f.derivBergman ((t : ℂ) * z)‖ := by
          rw [← norm_mul]; exact norm_add_le _ _
    _ ≤ ‖f 0‖ + 1 * ‖∫ t in (0 : ℝ)..1, f.derivBergman ((t : ℂ) * z)‖ := by
          gcongr; exact (mem_ball_zero_iff.mp hz).le
    _ = ‖f 0‖ + ‖∫ t in (0 : ℝ)..1, f.derivBergman ((t : ℂ) * z)‖ := by rw [one_mul]

private lemma norm_toBergman_aux (f : DiskDirichletSpace p) :
    ‖DiskBergmanSpace.mkOfDifferentiableOn p f f.differentiableOn f.memLp‖ ≤ 2 * ‖f‖ := by
  obtain ⟨hH_mem, hH_norm⟩ := memLp_and_norm_radialAverage f.derivBergman
  let F : DiskBergmanSpace p :=
    DiskBergmanSpace.mkOfDifferentiableOn p f f.differentiableOn f.memLp
  let c0 : DiskBergmanSpace p := (f 0) • DiskBergmanSpace.monomial p 0
  let HA : DiskBergmanSpace p := DiskBergmanSpace.mkOfDifferentiableOn p
    (fun z ↦ ∫ t in (0 : ℝ)..1, f.derivBergman ((t : ℂ) * z))
    (differentiableOn_radialAverage f.derivBergman) hH_mem
  have hp0 : 0 < p := p_pos' (p := p)
  have hsub_le : ‖F - c0‖ ≤ ‖HA‖ := by
    have hpow : ‖F - c0‖ ^ p ≤ ‖HA‖ ^ p := by
      rw [DiskBergmanSpace.norm_rpow_eq_integral, DiskBergmanSpace.norm_rpow_eq_integral]
      refine integral_mono_ae (F - c0).integrable_norm_rpow HA.integrable_norm_rpow ?_
      filter_upwards [ae_mem_ball_diskAreaMeasure] with z hz
      have hdiff : (F - c0) z = z * HA z := by
        rw [DiskBergmanSpace.sub_apply,
          DiskBergmanSpace.mkOfDifferentiableOn_apply_of_mem _ _ _ _ hz,
          DiskBergmanSpace.smul_apply, DiskBergmanSpace.monomial_apply_of_mem _ _ hz, pow_zero,
          mul_one, DiskBergmanSpace.mkOfDifferentiableOn_apply_of_mem _ _ _ _ hz,
          f.sub_apply_zero_eq_integral hz, intervalIntegral.integral_const_mul]
      rw [hdiff, norm_mul]
      refine Real.rpow_le_rpow (by positivity) ?_ hp0.le
      exact (mul_le_mul_of_nonneg_right (mem_ball_zero_iff.mp hz).le (norm_nonneg _)).trans_eq
        (one_mul _)
    exact (Real.rpow_le_rpow_iff (norm_nonneg _) (norm_nonneg _) hp0).mp hpow
  have hc0_norm : ‖c0‖ = ‖f 0‖ := by
    have h1 : ‖DiskBergmanSpace.monomial p 0‖ = 1 := by
      have hm := DiskBergmanSpace.norm_monomial_rpow (p := p) 0
      simp only [Nat.cast_zero, zero_mul, zero_add] at hm
      rw [div_self (by norm_num : (2 : ℝ) ≠ 0)] at hm
      exact Real.rpow_left_injOn hp0.ne' (norm_nonneg _) zero_le_one (by simpa using hm)
    dsimp only [c0]; rw [norm_smul, h1, mul_one]
  calc
    ‖F‖ = ‖c0 + (F - c0)‖ := by rw [add_sub_cancel]
    _ ≤ ‖c0‖ + ‖F - c0‖ := norm_add_le _ _
    _ ≤ ‖f 0‖ + ‖f.derivBergman‖ := by
          rw [hc0_norm]; exact add_le_add le_rfl (hsub_le.trans hH_norm)
    _ ≤ ‖f‖ + ‖f‖ := add_le_add f.norm_apply_zero_le f.norm_derivBergman_le
    _ = 2 * ‖f‖ := by ring

end BergmanEmbeddingAndIso

section ToBergmanDef

variable (p : ℝ) [Fact (1 ≤ p)]

/-- The canonical continuous inclusion `DiskDirichletSpace p →L[ℂ] DiskBergmanSpace p`
with operator norm at most `2`. -/
def toBergman : DiskDirichletSpace p →L[ℂ] DiskBergmanSpace p :=
  LinearMap.mkContinuous
    { toFun := fun f ↦ DiskBergmanSpace.mkOfDifferentiableOn p f f.differentiableOn f.memLp
      map_add' := fun f g ↦ by ext z hz; simp [hz]
      map_smul' := fun c f ↦ by ext z hz; simp [hz] }
    2 (fun f ↦ norm_toBergman_aux f)

end ToBergmanDef

section ToBergmanLemmas

variable {p : ℝ} [Fact (1 ≤ p)]

/-- Definitional expansion of `DiskDirichletSpace.toBergman`. -/
theorem toBergman_def (f : DiskDirichletSpace p) (z : ℂ) :
    toBergman p f z = (ball (0 : ℂ) 1).indicator f z := by
  exact DiskBergmanSpace.mkOfDifferentiableOn_def p f f.differentiableOn f.memLp z

@[simp, grind =]
theorem toBergman_apply_of_mem (f : DiskDirichletSpace p) {z : ℂ} (hz : z ∈ ball (0 : ℂ) 1) :
    toBergman p f z = f z := by
  rw [toBergman_def, indicator_of_mem hz]

/-- Outside `ball 0 1`, `toBergman p f` vanishes. -/
@[grind =]
theorem toBergman_apply_of_notMem (f : DiskDirichletSpace p) {z : ℂ} (hz : z ∉ ball (0 : ℂ) 1) :
    toBergman p f z = 0 := by
  rw [toBergman_def, indicator_of_notMem hz]

/-- Continuous embedding bound `‖toBergman p f‖ ≤ 2 * ‖f‖`. -/
theorem norm_toBergman_le (f : DiskDirichletSpace p) : ‖toBergman p f‖ ≤ 2 * ‖f‖ :=
  norm_toBergman_aux f

@[simp, grind =]
theorem toBergman_monomial (n : ℕ) :
    toBergman p (monomial p n) = DiskBergmanSpace.monomial p n := by
  ext z hz
  simp [hz]

end ToBergmanLemmas

section BergmanIsoConstruction

variable {p : ℝ} [Fact (1 ≤ p)]

omit [Fact (1 ≤ p)] in
private lemma memLp_id_mul_bergman (g : DiskBergmanSpace p) :
    MemLp (fun z : ℂ ↦ z * g z) (ENNReal.ofReal p) diskAreaMeasure := by
  refine g.memLp.norm.mono'
    (aestronglyMeasurable_diskAreaMeasure_of_continuousOn (continuousOn_id.mul g.continuousOn))
    (ae_mem_ball_diskAreaMeasure.mono fun z hz ↦ ?_)
  rw [norm_mul]
  exact (mul_le_mul_of_nonneg_right (mem_ball_zero_iff.mp hz).le (norm_nonneg _)).trans_eq
    (one_mul _)

private def mulIdBergman (g : DiskBergmanSpace p) : DiskBergmanSpace p :=
  DiskBergmanSpace.mkOfDifferentiableOn p (fun z : ℂ ↦ z * g z)
    (differentiableOn_id.mul g.differentiableOn) (memLp_id_mul_bergman g)

omit [Fact (1 ≤ p)] in
private lemma mulIdBergman_apply_of_mem (g : DiskBergmanSpace p) {z : ℂ}
    (hz : z ∈ ball (0 : ℂ) 1) : mulIdBergman g z = z * g z :=
  DiskBergmanSpace.mkOfDifferentiableOn_apply_of_mem _ _ _ _ hz

private lemma norm_mulIdBergman_le (g : DiskBergmanSpace p) :
    ‖mulIdBergman g‖ ≤ ‖g‖ := by
  have hp0 : 0 < p := p_pos' (p := p)
  have hpow : ‖mulIdBergman g‖ ^ p ≤ ‖g‖ ^ p := by
    rw [DiskBergmanSpace.norm_rpow_eq_integral, DiskBergmanSpace.norm_rpow_eq_integral]
    refine integral_mono_ae (mulIdBergman g).integrable_norm_rpow g.integrable_norm_rpow ?_
    filter_upwards [ae_mem_ball_diskAreaMeasure] with z hz
    rw [mulIdBergman_apply_of_mem g hz, norm_mul]
    refine Real.rpow_le_rpow (by positivity) ?_ hp0.le
    exact (mul_le_mul_of_nonneg_right (mem_ball_zero_iff.mp hz).le (norm_nonneg _)).trans_eq
      (one_mul _)
  exact (Real.rpow_le_rpow_iff (norm_nonneg _) (norm_nonneg g) hp0).mp hpow

private def bergmanIsoFwd : DiskDirichletSpace p →L[ℂ] DiskBergmanSpace p :=
  LinearMap.mkContinuous
    { toFun := fun f ↦ toBergman p f + mulIdBergman f.derivBergman
      map_add' := fun f g ↦ by ext z hz; simp [mulIdBergman, hz]; ring
      map_smul' := fun c f ↦ by ext z hz; simp [mulIdBergman, hz]; ring }
    3 (fun f ↦ by
      dsimp only [LinearMap.coe_mk, AddHom.coe_mk]
      calc
        ‖toBergman p f + mulIdBergman f.derivBergman‖
            ≤ ‖toBergman p f‖ + ‖mulIdBergman f.derivBergman‖ := norm_add_le _ _
        _ ≤ 2 * ‖f‖ + ‖f.derivBergman‖ :=
              add_le_add (norm_toBergman_le f) (norm_mulIdBergman_le f.derivBergman)
        _ ≤ 2 * ‖f‖ + ‖f‖ := add_le_add le_rfl f.norm_derivBergman_le
        _ = 3 * ‖f‖ := by ring)

private lemma bergmanIsoFwd_apply_of_mem (f : DiskDirichletSpace p) {z : ℂ}
    (hz : z ∈ ball (0 : ℂ) 1) :
    bergmanIsoFwd f z = f z + z * f.derivBergman z := by
  change (toBergman p f + mulIdBergman f.derivBergman) z = _
  rw [DiskBergmanSpace.add_apply, toBergman_apply_of_mem f hz,
    mulIdBergman_apply_of_mem f.derivBergman hz]

private def radialAverageBergman (g : DiskBergmanSpace p) : DiskBergmanSpace p :=
  DiskBergmanSpace.mkOfDifferentiableOn p (fun z : ℂ ↦ ∫ t in (0 : ℝ)..1, g ((t : ℂ) * z))
    (differentiableOn_radialAverage g) (memLp_and_norm_radialAverage g).1

private lemma radialAverageBergman_apply_of_mem (g : DiskBergmanSpace p) {z : ℂ}
    (hz : z ∈ ball (0 : ℂ) 1) :
    radialAverageBergman g z = ∫ t in (0 : ℝ)..1, g ((t : ℂ) * z) :=
  DiskBergmanSpace.mkOfDifferentiableOn_apply_of_mem _ _ _ _ hz

private lemma norm_radialAverageBergman_le (g : DiskBergmanSpace p) :
    ‖radialAverageBergman g‖ ≤ ‖g‖ :=
  (memLp_and_norm_radialAverage g).2

private lemma deriv_radialAverage_eq_backwardShift (g : DiskBergmanSpace p) {z : ℂ}
    (hz : z ∈ ball (0 : ℂ) 1) :
    deriv ((ball (0 : ℂ) 1).indicator (fun w : ℂ ↦ ∫ t in (0 : ℝ)..1, g ((t : ℂ) * w))) z =
      DiskBergmanSpace.backwardShift p (g - radialAverageBergman g) z := by
  let H : ℂ → ℂ := fun w ↦ ∫ t in (0 : ℝ)..1, g ((t : ℂ) * w)
  have hH_diff : DifferentiableOn ℂ H (ball (0 : ℂ) 1) := differentiableOn_radialAverage g
  have hderiv_ind : deriv ((ball (0 : ℂ) 1).indicator H) z = deriv H z :=
    Filter.EventuallyEq.deriv_eq (by
      filter_upwards [isOpen_ball.mem_nhds hz] with u hu; exact indicator_of_mem hu H)
  have hprod_eq : ∀ w ∈ ball (0 : ℂ) 1, H w + w * deriv H w = g w := fun w hw ↦ by
    have hEq : (fun u : ℂ ↦ u * H u) =ᶠ[𝓝 w] (ofZeroDeriv 0 g : ℂ → ℂ) := by
      filter_upwards [isOpen_ball.mem_nhds hw] with u hu
      rw [ofZeroDeriv_apply_of_mem 0 g hu, zero_add, intervalIntegral.integral_const_mul]
    have hH_at := (hH_diff.differentiableAt (isOpen_ball.mem_nhds hw)).hasDerivAt
    have hP_at : HasDerivAt (ofZeroDeriv 0 g : ℂ → ℂ) (g w) w := by
      have hd := ((ofZeroDeriv 0 g).differentiableOn.differentiableAt
        (isOpen_ball.mem_nhds hw)).hasDerivAt
      rwa [(ofZeroDeriv 0 g).deriv_eq_derivBergman hw, derivBergman_ofZeroDeriv] at hd
    have huniq := (((hasDerivAt_id' w).mul hH_at).congr_of_eventuallyEq hEq.symm).unique hP_at
    simpa only [one_mul] using huniq
  have hne : ∀ w ∈ ball (0 : ℂ) 1, w ≠ 0 →
      deriv H w = DiskBergmanSpace.backwardShift p (g - radialAverageBergman g) w := by
    intro w hw hw0
    have h0 : (g - radialAverageBergman g) 0 = 0 := by
      rw [DiskBergmanSpace.sub_apply,
        radialAverageBergman_apply_of_mem g (mem_ball_self zero_lt_one)]
      simp
    rw [DiskBergmanSpace.backwardShift_apply_of_mem_of_ne_zero _ hw hw0, h0, sub_zero,
      DiskBergmanSpace.sub_apply, radialAverageBergman_apply_of_mem g hw]
    exact (eq_div_iff hw0).mpr (by rw [mul_comm]; exact eq_sub_of_add_eq' (hprod_eq w hw))
  rw [hderiv_ind]
  by_cases hz0 : z = 0
  · subst hz0
    have h1 : ContinuousAt (deriv H) 0 :=
      (DifferentiableOn.deriv hH_diff isOpen_ball).continuousOn.continuousAt
        (isOpen_ball.mem_nhds (mem_ball_self zero_lt_one))
    have h2 : ContinuousAt (DiskBergmanSpace.backwardShift p (g - radialAverageBergman g) : ℂ → ℂ)
        0 :=
      (DiskBergmanSpace.backwardShift p (g - radialAverageBergman g)).continuousOn.continuousAt
        (isOpen_ball.mem_nhds (mem_ball_self zero_lt_one))
    have hev : deriv H =ᶠ[𝓝[≠] (0 : ℂ)]
        (DiskBergmanSpace.backwardShift p (g - radialAverageBergman g) : ℂ → ℂ) := by
      filter_upwards [nhdsWithin_le_nhds (isOpen_ball.mem_nhds (mem_ball_self zero_lt_one)),
        self_mem_nhdsWithin] with w hw hw0
      exact hne w hw (mem_compl_singleton_iff.mp hw0)
    exact tendsto_nhds_unique ((h1.tendsto.mono_left nhdsWithin_le_nhds).congr' hev)
      (h2.tendsto.mono_left nhdsWithin_le_nhds)
  · exact hne z hz hz0

private def bergmanIsoInvFun (g : DiskBergmanSpace p) : DiskDirichletSpace p where
  toFun := (ball (0 : ℂ) 1).indicator (fun z : ℂ ↦ ∫ t in (0 : ℝ)..1, g ((t : ℂ) * z))
  differentiableOn' :=
    (differentiableOn_radialAverage g).congr fun _ hz ↦ indicator_of_mem hz _
  derivBergman := DiskBergmanSpace.backwardShift p (g - radialAverageBergman g)
  deriv_eq' := fun _ hz ↦ deriv_radialAverage_eq_backwardShift g hz
  eq_zero_of_notMem' := fun _ hz ↦ indicator_of_notMem hz _

private def bergmanIsoInv : DiskBergmanSpace p →L[ℂ] DiskDirichletSpace p :=
  LinearMap.mkContinuous
    { toFun := bergmanIsoInvFun
      map_add' := fun g₁ g₂ ↦ by
        ext z hz
        simp only [bergmanIsoInvFun, coe_mk, add_apply, indicator_of_mem hz]
        have hc : ∀ g : DiskBergmanSpace p,
            IntervalIntegrable (fun t : ℝ ↦ g ((t : ℂ) * z)) volume (0 : ℝ) 1 := fun g ↦
          ContinuousOn.intervalIntegrable (by
            rw [uIcc_of_le zero_le_one]
            exact g.continuousOn.comp (Complex.continuous_ofReal.mul continuous_const).continuousOn
              fun t ht ↦ real_mul_mem_ball' ht hz)
        exact intervalIntegral.integral_add (hc g₁) (hc g₂)
      map_smul' := fun c g ↦ by
        ext z hz
        simp only [bergmanIsoInvFun, coe_mk, smul_apply, indicator_of_mem hz, RingHom.id_apply]
        exact intervalIntegral.integral_const_mul c _ }
    (1 + 2 * ‖DiskBergmanSpace.backwardShift p‖)
    (fun g ↦ by
      dsimp only [LinearMap.coe_mk, AddHom.coe_mk]
      have h0 : bergmanIsoInvFun g 0 = g 0 := by
        simp [bergmanIsoInvFun, mem_ball_self zero_lt_one]
      have hd : ‖(bergmanIsoInvFun g).derivBergman‖ ≤
          2 * ‖DiskBergmanSpace.backwardShift p‖ * ‖g‖ := by
        have hsub : ‖g - radialAverageBergman g‖ ≤ 2 * ‖g‖ := by
          linarith [norm_sub_le g (radialAverageBergman g), norm_radialAverageBergman_le g]
        calc
          ‖DiskBergmanSpace.backwardShift p (g - radialAverageBergman g)‖
              ≤ ‖DiskBergmanSpace.backwardShift p‖ * ‖g - radialAverageBergman g‖ :=
                (DiskBergmanSpace.backwardShift p).le_opNorm _
          _ ≤ ‖DiskBergmanSpace.backwardShift p‖ * (2 * ‖g‖) :=
                mul_le_mul_of_nonneg_left hsub (norm_nonneg _)
          _ = 2 * ‖DiskBergmanSpace.backwardShift p‖ * ‖g‖ := by ring
      have hsum := (bergmanIsoInvFun g).norm_le_add
      rw [h0] at hsum
      linarith [g.norm_apply_zero_le])

private lemma bergmanIsoInv_apply_of_mem (g : DiskBergmanSpace p) {z : ℂ}
    (hz : z ∈ ball (0 : ℂ) 1) :
    bergmanIsoInv g z = ∫ t in (0 : ℝ)..1, g ((t : ℂ) * z) := by
  change (ball (0 : ℂ) 1).indicator (fun w : ℂ ↦ ∫ t in (0 : ℝ)..1, g ((t : ℂ) * w)) z = _
  rw [indicator_of_mem hz]

private lemma bergmanIsoFwd_inv (g : DiskBergmanSpace p) :
    bergmanIsoFwd (bergmanIsoInv g) = g := by
  ext z hz
  rw [bergmanIsoFwd_apply_of_mem _ hz, bergmanIsoInv_apply_of_mem g hz,
    ← radialAverageBergman_apply_of_mem g hz]
  have hshift := DiskBergmanSpace.mul_backwardShift_add_eval_zero (g - radialAverageBergman g) hz
  have h0 : (g - radialAverageBergman g) 0 = 0 := by
    rw [DiskBergmanSpace.sub_apply,
      radialAverageBergman_apply_of_mem g (mem_ball_self zero_lt_one)]; simp
  rw [h0, add_zero, DiskBergmanSpace.sub_apply] at hshift
  change radialAverageBergman g z +
    z * DiskBergmanSpace.backwardShift p (g - radialAverageBergman g) z = g z
  rw [hshift, add_sub_cancel]

private lemma bergmanIsoInv_fwd (f : DiskDirichletSpace p) :
    bergmanIsoInv (bergmanIsoFwd f) = f := by
  ext z hz
  rw [bergmanIsoInv_apply_of_mem _ hz]
  have hintegrand : ∀ t ∈ uIcc (0 : ℝ) 1,
      (bergmanIsoFwd f) ((t : ℂ) * z) =
        f ((t : ℂ) * z) + (t : ℂ) * z * f.derivBergman ((t : ℂ) * z) := fun t ht ↦ by
    rw [uIcc_of_le zero_le_one] at ht
    exact bergmanIsoFwd_apply_of_mem f (real_mul_mem_ball' ht hz)
  rw [intervalIntegral.integral_congr hintegrand]
  have hderiv : ∀ t ∈ uIcc (0 : ℝ) 1,
      HasDerivAt (fun s : ℝ ↦ (s : ℂ) * f ((s : ℂ) * z))
        (f ((t : ℂ) * z) + (t : ℂ) * z * f.derivBergman ((t : ℂ) * z)) t := fun t ht ↦ by
    rw [uIcc_of_le zero_le_one] at ht
    have htz : (t : ℂ) * z ∈ ball (0 : ℂ) 1 := real_mul_mem_ball' ht hz
    have hf' : HasDerivAt f (f.derivBergman ((t : ℂ) * z)) ((t : ℂ) * z) := by
      rw [← f.deriv_eq_derivBergman htz]
      exact (f.differentiableOn.differentiableAt (isOpen_ball.mem_nhds htz)).hasDerivAt
    have hlin : HasDerivAt (fun s : ℝ ↦ (s : ℂ) * z) z t := by
      simpa using (Complex.ofRealCLM.hasDerivAt (x := t)).mul_const z
    have hcomp : HasDerivAt (fun s : ℝ ↦ f ((s : ℂ) * z))
        (z * f.derivBergman ((t : ℂ) * z)) t := by
      have hc := ((hf'.hasFDerivAt.restrictScalars ℝ).comp t hlin.hasFDerivAt).hasDerivAt
      exact hc.congr_deriv (by simp)
    have hofReal : HasDerivAt (fun s : ℝ ↦ (s : ℂ)) 1 t := Complex.ofRealCLM.hasDerivAt (x := t)
    have hmul := hofReal.mul hcomp
    rwa [one_mul, ← mul_assoc] at hmul
  have hcont : ContinuousOn (fun t : ℝ ↦
      f ((t : ℂ) * z) + (t : ℂ) * z * f.derivBergman ((t : ℂ) * z)) (uIcc (0 : ℝ) 1) := by
    rw [uIcc_of_le zero_le_one]
    have hmap : MapsTo (fun t : ℝ ↦ (t : ℂ) * z) (Icc (0 : ℝ) 1) (ball (0 : ℂ) 1) :=
      fun t ht ↦ real_mul_mem_ball' ht hz
    exact (f.continuousOn.comp (Complex.continuous_ofReal.mul continuous_const).continuousOn
      hmap).add (((Complex.continuous_ofReal.mul continuous_const).continuousOn).mul
      (f.derivBergman.continuousOn.comp
        (Complex.continuous_ofReal.mul continuous_const).continuousOn hmap))
  simpa using intervalIntegral.integral_eq_sub_of_hasDerivAt hderiv hcont.intervalIntegrable

end BergmanIsoConstruction

section BergmanIsoDef

variable (p : ℝ) [Fact (1 ≤ p)]

/-- **Canonical bounded linear isomorphism $J : D^p(\mathbb{D}) \simeq_L A^p(\mathbb{D})$**:
`(bergmanIso p f) z = (z * f z)' = f z + z * deriv f z` with inverse
`((bergmanIso p).symm g) z = ∫ t in (0 : ℝ)..1, g (t * z)`. -/
def bergmanIso : DiskDirichletSpace p ≃L[ℂ] DiskBergmanSpace p :=
  ContinuousLinearEquiv.ofContinuousLinearMap (bergmanIsoFwd (p := p)) (bergmanIsoInv (p := p))
    (ContinuousLinearMap.ext fun g ↦ bergmanIsoFwd_inv g)
    (ContinuousLinearMap.ext fun f ↦ bergmanIsoInv_fwd f)

end BergmanIsoDef

section BergmanIsoLemmas

variable {p : ℝ} [Fact (1 ≤ p)]

@[simp, grind =]
theorem bergmanIso_apply_of_mem (f : DiskDirichletSpace p) {z : ℂ} (hz : z ∈ ball (0 : ℂ) 1) :
    bergmanIso p f z = f z + z * f.derivBergman z :=
  bergmanIsoFwd_apply_of_mem f hz

/-- On `Metric.ball (0 : ℂ) 1`, `(bergmanIso p f) z = deriv (fun w ↦ w * f w) z`. -/
theorem bergmanIso_apply_eq_deriv_mul (f : DiskDirichletSpace p) {z : ℂ}
    (hz : z ∈ ball (0 : ℂ) 1) :
    bergmanIso p f z = deriv (fun w : ℂ ↦ w * f w) z := by
  have hf' : HasDerivAt f (f.derivBergman z) z := by
    rw [← f.deriv_eq_derivBergman hz]
    exact (f.differentiableOn.differentiableAt (isOpen_ball.mem_nhds hz)).hasDerivAt
  have hmul : HasDerivAt (fun w : ℂ ↦ w * f w) (1 * f z + z * f.derivBergman z) z :=
    (hasDerivAt_id' z).mul hf'
  rw [bergmanIso_apply_of_mem f hz, hmul.deriv, one_mul]

@[simp, grind =]
theorem bergmanIso_symm_apply_of_mem (g : DiskBergmanSpace p) {z : ℂ} (hz : z ∈ ball (0 : ℂ) 1) :
    (bergmanIso p).symm g z = ∫ t in (0 : ℝ)..1, g ((t : ℂ) * z) :=
  bergmanIsoInv_apply_of_mem g hz

/-- Action of `bergmanIso p` on monomials: `J (z ^ n) = (n + 1) • z ^ n`. -/
@[simp, grind =]
theorem bergmanIso_monomial (n : ℕ) :
    bergmanIso p (monomial p n) = ((n + 1 : ℂ)) • DiskBergmanSpace.monomial p n := by
  ext z hz
  rw [bergmanIso_apply_of_mem _ hz, DiskBergmanSpace.smul_apply,
    DiskBergmanSpace.monomial_apply_of_mem _ _ hz, monomial_apply_of_mem _ _ hz]
  cases n with
  | zero => simp
  | succ k =>
    rw [derivBergman_monomial_succ, DiskBergmanSpace.smul_apply,
      DiskBergmanSpace.monomial_apply_of_mem _ _ hz]
    push_cast; ring

end BergmanIsoLemmas

/-! ### Bounded Backward Shift on `DiskDirichletSpace p` -/

section BackwardShiftDef

variable (p : ℝ) [Fact (1 ≤ p)]

/-- The bounded backward shift operator
`backwardShift p : DiskDirichletSpace p →L[ℂ] DiskDirichletSpace p`, defined via
`(bergmanIso p).symm ∘ derivOp p` and satisfying `(backwardShift p f) z = (f z - f 0) / z`
on `Metric.ball (0 : ℂ) 1 \ {0}` with value `deriv f 0` at `0`. -/
@[expose] def backwardShift : DiskDirichletSpace p →L[ℂ] DiskDirichletSpace p :=
  (bergmanIso p).symm.toContinuousLinearMap.comp (derivOp p)

end BackwardShiftDef

section BackwardShiftLemmas

variable {p : ℝ} [Fact (1 ≤ p)]

/-- Definitional expansion of `DiskDirichletSpace.backwardShift`. -/
theorem backwardShift_def (f : DiskDirichletSpace p) :
    backwardShift p f = (bergmanIso p).symm (derivOp p f) :=
  rfl

/-- Applying `bergmanIso p` to `backwardShift p f` recovers `derivOp p f`. -/
@[simp, grind =]
theorem bergmanIso_backwardShift (f : DiskDirichletSpace p) :
    bergmanIso p (backwardShift p f) = derivOp p f :=
  (bergmanIso p).apply_symm_apply (derivOp p f)

@[simp, grind =]
theorem backwardShift_apply_zero (f : DiskDirichletSpace p) :
    backwardShift p f 0 = deriv f 0 := by
  rw [backwardShift_def, bergmanIso_symm_apply_of_mem _ (mem_ball_self zero_lt_one),
    derivOp_apply, f.deriv_eq_derivBergman (mem_ball_self zero_lt_one)]
  simp

@[simp, grind =]
theorem backwardShift_apply_of_mem_of_ne_zero (f : DiskDirichletSpace p) {z : ℂ}
    (hz : z ∈ ball (0 : ℂ) 1) (hz0 : z ≠ 0) :
    backwardShift p f z = (f z - f 0) / z := by
  rw [backwardShift_def, bergmanIso_symm_apply_of_mem _ hz, derivOp_apply]
  have hftc := f.sub_apply_zero_eq_integral hz
  rw [intervalIntegral.integral_const_mul] at hftc
  exact (eq_div_iff hz0).mpr (by rw [mul_comm]; exact hftc.symm)

/-- Outside `ball 0 1`, `backwardShift p f` vanishes. -/
@[grind =]
theorem backwardShift_apply_of_notMem (f : DiskDirichletSpace p) {z : ℂ}
    (hz : z ∉ ball (0 : ℂ) 1) :
    backwardShift p f z = 0 :=
  (backwardShift p f).apply_of_notMem hz

/-- Fundamental shift identity on `Metric.ball (0 : ℂ) 1`:
`z * backwardShift p f z + f 0 = f z`. -/
theorem mul_backwardShift_add_eval_zero (f : DiskDirichletSpace p) {z : ℂ}
    (hz : z ∈ ball (0 : ℂ) 1) :
    z * backwardShift p f z + f 0 = f z := by
  by_cases hz0 : z = 0
  · subst hz0; simp
  · rw [backwardShift_apply_of_mem_of_ne_zero f hz hz0, mul_div_cancel₀ _ hz0, sub_add_cancel]

end BackwardShiftLemmas

/-! ### Power Functions $(1 - z)^{-s}$ and Sharp Membership Threshold -/

section PowerFunctions

variable {p : ℝ} [Fact (1 ≤ p)]

private lemma one_sub_mem_slitPlane' {z : ℂ} (hz : z ∈ ball (0 : ℂ) 1) :
    1 - z ∈ slitPlane := by
  refine Or.inl ?_
  have := Complex.re_le_norm z
  have := mem_ball_zero_iff.mp hz
  simp only [sub_re, one_re]; linarith

omit [Fact (1 ≤ p)] in
/-- Derivative of `DiskBergmanSpace.powerSubOneFun s` on `Metric.ball (0 : ℂ) 1`:
`HasDerivAt (powerSubOneFun s) (s * powerSubOneFun (s + 1) z) z`. -/
theorem hasDerivAt_powerSubOneFun (s : ℂ) {z : ℂ} (hz : z ∈ ball (0 : ℂ) 1) :
    HasDerivAt (DiskBergmanSpace.powerSubOneFun s)
      (s * DiskBergmanSpace.powerSubOneFun (s + 1) z) z := by
  have hlin : HasDerivAt (fun w : ℂ ↦ 1 - w) (-1) z := by
    simpa using (hasDerivAt_id' z).const_sub (1 : ℂ)
  have hcpow := hlin.cpow_const (c := -s) (one_sub_mem_slitPlane' hz)
  have hval : (-s) * (1 - z) ^ (-s - 1) * (-1) =
      s * DiskBergmanSpace.powerSubOneFun (s + 1) z := by
    rw [DiskBergmanSpace.powerSubOneFun_def, show -(s + 1) = -s - 1 by ring]; ring
  rwa [hval] at hcpow

/-- **Sharp membership criterion for power functions $z \mapsto (1 - z)^{-s}$ in
$D^p(\mathbb{D})$**: `deriv (powerSubOneFun s)` belongs to `L^p(diskAreaMeasure)` if and only if
`s = 0 ∨ s.re < 2 / p - 1`. -/
theorem memLp_deriv_powerSubOneFun_iff (s : ℂ) :
    MemLp (deriv (DiskBergmanSpace.powerSubOneFun s)) (ENNReal.ofReal p) diskAreaMeasure ↔
      s = 0 ∨ s.re < 2 / p - 1 := by
  have hae : deriv (DiskBergmanSpace.powerSubOneFun s) =ᵐ[diskAreaMeasure]
      fun z ↦ s * DiskBergmanSpace.powerSubOneFun (s + 1) z :=
    ae_mem_ball_diskAreaMeasure.mono fun z hz ↦ (hasDerivAt_powerSubOneFun s hz).deriv
  rw [memLp_congr_ae hae]
  by_cases hs0 : s = 0
  · subst hs0; simp
  · have hiff : MemLp (fun z ↦ s * DiskBergmanSpace.powerSubOneFun (s + 1) z)
        (ENNReal.ofReal p) diskAreaMeasure ↔
        MemLp (DiskBergmanSpace.powerSubOneFun (s + 1)) (ENNReal.ofReal p) diskAreaMeasure :=
      ⟨fun h ↦ by simpa [hs0] using h.const_mul s⁻¹, fun h ↦ h.const_mul s⟩
    rw [hiff, DiskBergmanSpace.memLp_powerSubOneFun_iff (p := p) (s + 1), add_re, one_re]
    exact ⟨fun h ↦ Or.inr (by linarith),
      fun h ↦ h.elim (fun h0 ↦ absurd h0 hs0) (fun h ↦ by linarith)⟩

/-- **Sharpness non-membership of power functions in $D^p(\mathbb{D})$**:
for `s ≠ 0` and `2 / p - 1 ≤ s.re`, `deriv (powerSubOneFun s)` does not belong to
`L^p(diskAreaMeasure)`. -/
theorem not_memLp_deriv_powerSubOneFun_of_ne_zero_of_le_re {s : ℂ} (hs0 : s ≠ 0)
    (hs : 2 / p - 1 ≤ s.re) :
    ¬ MemLp (deriv (DiskBergmanSpace.powerSubOneFun s)) (ENNReal.ofReal p) diskAreaMeasure := by
  rw [memLp_deriv_powerSubOneFun_iff]
  rintro (rfl | hlt)
  · exact hs0 rfl
  · linarith

end PowerFunctions

section PowerSubOneDef

variable (p : ℝ) [Fact (1 ≤ p)]

/-- The Dirichlet-space power function `z ↦ (1 - z) ^ (-s)` for `s = 0 ∨ s.re < 2 / p - 1`. -/
@[expose] def powerSubOne (s : ℂ) (hs : s = 0 ∨ s.re < 2 / p - 1) : DiskDirichletSpace p :=
  mkOfDifferentiableOn p (DiskBergmanSpace.powerSubOneFun s)
    (DiskBergmanSpace.differentiableOn_powerSubOneFun s)
    ((memLp_deriv_powerSubOneFun_iff s).mpr hs)

end PowerSubOneDef

section PowerSubOneLemmas

variable {p : ℝ} [Fact (1 ≤ p)]

/-- Definitional expansion of `DiskDirichletSpace.powerSubOne`. -/
theorem powerSubOne_def (s : ℂ) (hs : s = 0 ∨ s.re < 2 / p - 1) (z : ℂ) :
    powerSubOne p s hs z = (ball (0 : ℂ) 1).indicator (DiskBergmanSpace.powerSubOneFun s) z :=
  mkOfDifferentiableOn_def p _ _ _ z

@[simp, grind =]
theorem powerSubOne_apply_of_mem (s : ℂ) (hs : s = 0 ∨ s.re < 2 / p - 1) {z : ℂ}
    (hz : z ∈ ball (0 : ℂ) 1) :
    powerSubOne p s hs z = (1 - z) ^ (-s) := by
  rw [powerSubOne_def, indicator_of_mem hz, DiskBergmanSpace.powerSubOneFun_def]

/-- Outside `ball 0 1`, `powerSubOne p s hs` vanishes. -/
@[grind =]
theorem powerSubOne_apply_of_notMem (s : ℂ) (hs : s = 0 ∨ s.re < 2 / p - 1) {z : ℂ}
    (hz : z ∉ ball (0 : ℂ) 1) :
    powerSubOne p s hs z = 0 := by
  rw [powerSubOne_def, indicator_of_notMem hz]

/-- Derivative of `powerSubOne p s hs` on `Metric.ball (0 : ℂ) 1`:
`(powerSubOne p s hs).derivBergman z = s * (1 - z) ^ (-(s + 1))`. -/
@[simp, grind =]
theorem derivBergman_powerSubOne_apply_of_mem (s : ℂ) (hs : s = 0 ∨ s.re < 2 / p - 1) {z : ℂ}
    (hz : z ∈ ball (0 : ℂ) 1) :
    (powerSubOne p s hs).derivBergman z = s * (1 - z) ^ (-(s + 1)) := by
  rw [powerSubOne, derivBergman_mkOfDifferentiableOn,
    DiskBergmanSpace.mkOfDifferentiableOn_apply_of_mem _ _ _ _ hz,
    (hasDerivAt_powerSubOneFun s hz).deriv, DiskBergmanSpace.powerSubOneFun_def]

end PowerSubOneLemmas

end DiskDirichletSpace

end Complex
