/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The PaperLib contributors
-/
module

public import PaperLib.Analysis.Complex.DiskSpace.Basic
public import PaperLib.Analysis.Complex.DiskSpace.Bergman

import Mathlib.Analysis.Complex.Liouville
import Mathlib.Analysis.SpecialFunctions.Integrals.Basic
import Mathlib.Analysis.SpecialFunctions.PolarCoord

/-!
# Quasi-Normed Disc Bergman Spaces $A^p(\mathbb{D})$ ($0 < p < \infty$)

Extends the API of `Complex.DiskBergmanSpace p` from the Banach regime $1 \le p < \infty$ to the
full quasi-normed range $0 < p < \infty$, establishes Parseval's Taylor-coefficient formula on
$A^2(\mathbb{D})$, proves rotation invariance and the squaring area change-of-variables identity,
and proves the sharp membership criterion $\mathrm{Re}(s) < 2/p$ for
$(1 - z)^{-s} \in A^p(\mathbb{D})$ for every $0 < p < \infty$.

## Main declarations

* `Complex.DiskBergmanSpace.quasiNorm`, `Complex.DiskBergmanSpace.quasiNorm_def`,
  `Complex.DiskBergmanSpace.quasiNorm_nonneg`, `Complex.DiskBergmanSpace.quasiNorm_eq_norm`,
  `Complex.DiskBergmanSpace.integrable_norm_rpow_pos`,
  `Complex.DiskBergmanSpace.quasiNorm_rpow_eq_integral`,
  `Complex.DiskBergmanSpace.quasiNorm_eq_zero`, `Complex.DiskBergmanSpace.quasiNorm_neg`,
  `Complex.DiskBergmanSpace.quasiNorm_smul`, `Complex.DiskBergmanSpace.quasiNorm_real_smul`,
  `Complex.DiskBergmanSpace.quasiNorm_add_rpow_le`, `Complex.DiskBergmanSpace.quasiNorm_add_le`,
  `Complex.DiskBergmanSpace.quasiNorm_le_of_forall_mem_ball_norm_le`,
  `Complex.DiskBergmanSpace.quasiNorm_rpow_eq_integral_radialMean`:
  quasi-norm API on `DiskBergmanSpace p` for $0 < p < \infty$, $p$-subadditivity and
  quasi-triangle inequality for $0 < p \le 1$, and radial-mean integral formula.
* `Complex.DiskBergmanSpace.hasSum_taylorCoeff_norm_sq_div`,
  `Complex.DiskBergmanSpace.norm_sq_eq_tsum_taylorCoeff_div`,
  `Complex.DiskBergmanSpace.norm_sum_smul_monomial_sq`:
  $A^2(\mathbb{D})$ Taylor-coefficient Parseval identity and finite-polynomial norm formula.
* `Complex.measurePreserving_mul_diskAreaMeasure`,
  `Complex.integral_mul_diskAreaMeasure`,
  `Complex.DiskBergmanSpace.compUnitCircle`,
  `Complex.DiskBergmanSpace.compUnitCircle_apply_of_mem`,
  `Complex.DiskBergmanSpace.quasiNorm_compUnitCircle`,
  `Complex.DiskBergmanSpace.quasiNorm_comp_neg`:
  rotation invariance of `diskAreaMeasure` and `DiskBergmanSpace p` ($0 < p < \infty$).
* `Complex.lintegral_diskAreaMeasure_eq_two_mul_lintegral_sq`,
  `Complex.DiskBergmanSpace.integrable_comp_sq_mul_norm_sq`,
  `Complex.DiskBergmanSpace.integral_rpow_eq_two_mul_integral_comp_sq`,
  `Complex.DiskBergmanSpace.quasiNorm_rpow_eq_two_mul_integral_comp_sq`:
  squaring area change-of-variables $\int_{\mathbb{D}} |h(z)|^p\,\mathrm{d}A(z) =
  2 \int_{\mathbb{D}} |h(z^2)|^p |z|^2\,\mathrm{d}A(z)$.
* `Complex.DiskBergmanSpace.memLp_one_sub_cpow_iff`,
  `Complex.DiskBergmanSpace.powerSubOneOfPos`,
  `Complex.DiskBergmanSpace.powerSubOneOfPos_apply_of_mem`,
  `Complex.DiskBergmanSpace.powerSubOneOfPos_apply_of_notMem`:
  sharp power-function membership $(1 - z)^{-s} \in A^p(\mathbb{D}) \iff p\,\mathrm{Re}(s) < 2$
  for all $0 < p < \infty$.

## References

* Iván Jiménez, Dragan Vukotić, *Non-normable spaces of analytic functions*, arXiv:2407.21212
  (2024) (source licensed under CC BY 4.0).
-/

@[expose] public section

noncomputable section

open Filter MeasureTheory Metric Set Topology
open scoped ENNReal NNReal Real ComplexConjugate

namespace Complex

/-! ### Quasi-Norm API for `DiskBergmanSpace p` ($0 < p < \infty$) -/

namespace DiskBergmanSpace

section QuasiNorm

variable {p : ℝ}

private lemma toLpLinearMap_eq (f : DiskBergmanSpace p) :
    toLpLinearMap p f = f.memLp.toLp f :=
  rfl

/-- The canonical $L^p(\mathbb{D}, \mathrm{d}A)$ quasi-norm on `DiskBergmanSpace p`
for $0 < p < \infty$, agreeing with the Banach norm when $1 \le p$. -/
def quasiNorm (f : DiskBergmanSpace p) : ℝ :=
  ‖toLpLinearMap p f‖

/-- Definitional expansion of `DiskBergmanSpace.quasiNorm`. -/
theorem quasiNorm_def (f : DiskBergmanSpace p) :
    f.quasiNorm = ‖toLpLinearMap p f‖ :=
  rfl

/-- Express `f.quasiNorm` as `(eLpNorm (f : ℂ → ℂ) (ENNReal.ofReal p) diskAreaMeasure).toReal`. -/
theorem quasiNorm_eq_eLpNorm (f : DiskBergmanSpace p) :
    f.quasiNorm = (eLpNorm (f : ℂ → ℂ) (ENNReal.ofReal p) diskAreaMeasure).toReal := by
  rw [quasiNorm_def, toLpLinearMap_eq, Lp.norm_toLp f f.memLp]

/-- Nonnegativity of `DiskBergmanSpace.quasiNorm`. -/
theorem quasiNorm_nonneg (f : DiskBergmanSpace p) : 0 ≤ f.quasiNorm := by
  rw [quasiNorm_eq_eLpNorm]; exact ENNReal.toReal_nonneg

/-- For `1 ≤ p`, `DiskBergmanSpace.quasiNorm` coincides with the Banach norm `‖f‖`. -/
@[simp]
theorem quasiNorm_eq_norm [Fact (1 ≤ p)] (f : DiskBergmanSpace p) :
    f.quasiNorm = ‖f‖ := by
  rw [quasiNorm_eq_eLpNorm, ← norm_eq_eLpNorm]

/-- For every `0 < p` and `f : DiskBergmanSpace p`, `z ↦ ‖f z‖ ^ p` is integrable against
`Complex.diskAreaMeasure`. -/
theorem integrable_norm_rpow_pos (hp : 0 < p) (f : DiskBergmanSpace p) :
    Integrable (fun z ↦ ‖f z‖ ^ p) diskAreaMeasure := by
  have hp_ne : ENNReal.ofReal p ≠ 0 := (ENNReal.ofReal_pos.mpr hp).ne'
  simpa [ENNReal.toReal_ofReal hp.le] using
    f.memLp.integrable_norm_rpow hp_ne ENNReal.ofReal_ne_top

/-- For every `0 < p` and `f : DiskBergmanSpace p`,
`f.quasiNorm ^ p = ∫ z, ‖f z‖ ^ p ∂diskAreaMeasure`. -/
theorem quasiNorm_rpow_eq_integral (hp : 0 < p) (f : DiskBergmanSpace p) :
    f.quasiNorm ^ p = ∫ z, ‖f z‖ ^ p ∂diskAreaMeasure := by
  have hp_ne : ENNReal.ofReal p ≠ 0 := (ENNReal.ofReal_pos.mpr hp).ne'
  rw [quasiNorm_eq_eLpNorm,
    eLpNorm_eq_lintegral_rpow_eNorm_toReal hp_ne ENNReal.ofReal_ne_top
      f.memLp.aestronglyMeasurable,
    ENNReal.toReal_ofReal hp.le, ← ENNReal.toReal_rpow,
    ← Real.rpow_mul ENNReal.toReal_nonneg, one_div_mul_cancel hp.ne', Real.rpow_one,
    integral_eq_lintegral_of_nonneg_ae (Eventually.of_forall fun _ ↦
      Real.rpow_nonneg (norm_nonneg _) _) (integrable_norm_rpow_pos hp f).aestronglyMeasurable]
  congr 1
  refine lintegral_congr fun z ↦ ?_
  rw [← ofReal_norm, ENNReal.ofReal_rpow_of_nonneg (norm_nonneg _) hp.le]

/-- The quasi-norm of `0` is `0`. -/
@[simp]
theorem quasiNorm_zero : (0 : DiskBergmanSpace p).quasiNorm = 0 := by
  rw [quasiNorm_def, map_zero, Lp.norm_zero]

/-- Definiteness of `DiskBergmanSpace.quasiNorm` for `0 < p`. -/
theorem quasiNorm_eq_zero (hp : 0 < p) (f : DiskBergmanSpace p) :
    f.quasiNorm = 0 ↔ f = 0 := by
  rw [quasiNorm_def, Lp.norm_eq_zero_iff (ENNReal.ofReal_pos.mpr hp)]
  exact ⟨fun h ↦ toLpLinearMap_injective p (by simpa using h), fun h ↦ by simp [h]⟩

/-- Negation invariance of `DiskBergmanSpace.quasiNorm`. -/
@[simp]
theorem quasiNorm_neg (f : DiskBergmanSpace p) : (-f).quasiNorm = f.quasiNorm := by
  rw [quasiNorm_def, map_neg, Lp.norm_neg, ← quasiNorm_def]

/-- Positive homogeneity of `DiskBergmanSpace.quasiNorm` under complex scalar multiplication. -/
@[simp]
theorem quasiNorm_smul (c : ℂ) (f : DiskBergmanSpace p) :
    (c • f).quasiNorm = ‖c‖ * f.quasiNorm := by
  have hfun : ((c • f : DiskBergmanSpace p) : ℂ → ℂ) = c • (f : ℂ → ℂ) := by
    funext z; rw [smul_apply, Pi.smul_apply, smul_eq_mul]
  rw [quasiNorm_eq_eLpNorm, quasiNorm_eq_eLpNorm, hfun,
    eLpNorm_const_smul c (f : ℂ → ℂ) (ENNReal.ofReal p) diskAreaMeasure, ENNReal.toReal_mul,
    toReal_eNorm]

/-- Positive homogeneity of `DiskBergmanSpace.quasiNorm` under real scalar multiplication. -/
@[simp]
theorem quasiNorm_real_smul (c : ℝ) (f : DiskBergmanSpace p) :
    (c • f).quasiNorm = |c| * f.quasiNorm := by
  have heq : c • f = (c : ℂ) • f := by ext z _; simp
  rw [heq, quasiNorm_smul, Complex.norm_real, Real.norm_eq_abs]

/-- $p$-subadditivity of the Bergman quasi-norm for $0 < p \le 1$:
`(f + g).quasiNorm ^ p ≤ f.quasiNorm ^ p + g.quasiNorm ^ p`. -/
theorem quasiNorm_add_rpow_le (hp0 : 0 < p) (hp1 : p ≤ 1) (f g : DiskBergmanSpace p) :
    (f + g).quasiNorm ^ p ≤ f.quasiNorm ^ p + g.quasiNorm ^ p := by
  rw [quasiNorm_rpow_eq_integral hp0, quasiNorm_rpow_eq_integral hp0,
    quasiNorm_rpow_eq_integral hp0,
    ← integral_add (integrable_norm_rpow_pos hp0 f) (integrable_norm_rpow_pos hp0 g)]
  refine integral_mono (integrable_norm_rpow_pos hp0 (f + g))
    ((integrable_norm_rpow_pos hp0 f).add (integrable_norm_rpow_pos hp0 g)) fun z ↦ ?_
  calc
    ‖(f + g) z‖ ^ p ≤ (‖f z‖ + ‖g z‖) ^ p :=
      Real.rpow_le_rpow (norm_nonneg _) (by simpa [add_apply] using norm_add_le (f z) (g z)) hp0.le
    _ ≤ ‖f z‖ ^ p + ‖g z‖ ^ p :=
      Real.rpow_add_le_add_rpow (norm_nonneg _) (norm_nonneg _) hp0.le hp1

/-- Quasi-triangle inequality for `DiskBergmanSpace p` when $0 < p \le 1$:
`(f + g).quasiNorm ≤ 2 ^ (1 / p - 1) * (f.quasiNorm + g.quasiNorm)`. -/
theorem quasiNorm_add_le (hp0 : 0 < p) (hp1 : p ≤ 1) (f g : DiskBergmanSpace p) :
    (f + g).quasiNorm ≤ 2 ^ (1 / p - 1) * (f.quasiNorm + g.quasiNorm) := by
  have h1p : 1 ≤ 1 / p := (one_le_div hp0).mpr hp1
  let a : ℝ≥0 := ⟨f.quasiNorm, f.quasiNorm_nonneg⟩
  let b : ℝ≥0 := ⟨g.quasiNorm, g.quasiNorm_nonneg⟩
  have hpow := Real.rpow_le_rpow (Real.rpow_nonneg (quasiNorm_nonneg _) _)
    (quasiNorm_add_rpow_le hp0 hp1 f g) (by positivity : 0 ≤ 1 / p)
  rw [← Real.rpow_mul (quasiNorm_nonneg _), mul_one_div_cancel hp0.ne', Real.rpow_one] at hpow
  have hnn : (a ^ p + b ^ p) ^ (1 / p) ≤
      (2 : ℝ≥0) ^ (1 / p - 1) * ((a ^ p) ^ (1 / p) + (b ^ p) ^ (1 / p)) :=
    NNReal.rpow_add_le_mul_rpow_add_rpow (a ^ p) (b ^ p) h1p
  rw [← NNReal.rpow_mul, ← NNReal.rpow_mul, mul_one_div_cancel hp0.ne', NNReal.rpow_one,
    NNReal.rpow_one] at hnn
  have hreal : (f.quasiNorm ^ p + g.quasiNorm ^ p) ^ (1 / p) ≤
      2 ^ (1 / p - 1) * (f.quasiNorm + g.quasiNorm) := by
    exact_mod_cast hnn
  exact hpow.trans hreal

/-- If `‖f z‖ ≤ C` on `Metric.ball (0 : ℂ) 1` (`0 ≤ C`), then `f.quasiNorm ≤ C`. -/
theorem quasiNorm_le_of_forall_mem_ball_norm_le (hp : 0 < p) {f : DiskBergmanSpace p} {C : ℝ}
    (hC : 0 ≤ C) (h : ∀ z ∈ ball (0 : ℂ) 1, ‖f z‖ ≤ C) : f.quasiNorm ≤ C := by
  have hpow : f.quasiNorm ^ p ≤ C ^ p := by
    rw [quasiNorm_rpow_eq_integral hp]
    calc
      ∫ z, ‖f z‖ ^ p ∂diskAreaMeasure ≤ ∫ _z, C ^ p ∂diskAreaMeasure := by
        refine integral_mono_ae (integrable_norm_rpow_pos hp f) (integrable_const _) ?_
        filter_upwards [ae_mem_ball_diskAreaMeasure] with z hz
        exact Real.rpow_le_rpow (norm_nonneg _) (h z hz) hp.le
      _ = C ^ p := by simp
  exact (Real.rpow_le_rpow_iff (quasiNorm_nonneg _) hC hp).mp hpow

private lemma radialMean_eq_circleAverage (q : ℝ) (g : ℂ → ℂ) (r : ℝ) :
    DiskHardySpace.radialMean q g r = Real.circleAverage (fun z ↦ ‖g z‖ ^ q) 0 r := by
  rw [DiskHardySpace.radialMean_eq_intervalIntegral, Real.circleAverage_def, smul_eq_mul]
  congr 1
  refine intervalIntegral.integral_congr fun θ _ ↦ ?_
  simp only [circleMap, zero_add, mul_comm (θ : ℂ) Complex.I]

/-- Polar-radial formula for `DiskBergmanSpace.quasiNorm` ($0 < p < \infty$):
`f.quasiNorm ^ p = ∫ r in Ioo (0 : ℝ) 1, 2 * r * DiskHardySpace.radialMean p f r`. -/
theorem quasiNorm_rpow_eq_integral_radialMean (hp : 0 < p) (f : DiskBergmanSpace p) :
    f.quasiNorm ^ p = ∫ r in Ioo (0 : ℝ) 1, 2 * r * DiskHardySpace.radialMean p f r := by
  rw [quasiNorm_rpow_eq_integral hp,
    integral_diskAreaMeasure_eq_integral_circleAverage_real (integrable_norm_rpow_pos hp f)]
  refine setIntegral_congr_fun measurableSet_Ioo fun r _ ↦ ?_
  rw [radialMean_eq_circleAverage]

end QuasiNorm

/-! ### Taylor-Coefficient Parseval Identity on $A^2(\mathbb{D})$ -/

section ParsevalTwo

private lemma integrableOn_ball_diskAreaMeasure_of_continuousOn {E : Type*} [NormedAddCommGroup E]
    {r : ℝ} (hr1 : r ≤ 1) {g : ℂ → E} (hg : ContinuousOn g (closedBall (0 : ℂ) r)) :
    IntegrableOn g (ball (0 : ℂ) r) diskAreaMeasure := by
  rw [IntegrableOn, diskAreaMeasure_def, Measure.restrict_smul,
    Measure.restrict_restrict isOpen_ball.measurableSet, inter_eq_left.mpr (ball_subset_ball hr1)]
  exact ((hg.integrableOn_compact (isCompact_closedBall 0 r)).mono_set
    ball_subset_closedBall).smul_measure ENNReal.ofReal_ne_top

private lemma setIntegral_ball_norm_sum_sq (s : Finset ℕ) (a : ℕ → ℂ) {r : ℝ}
    (hr0 : 0 ≤ r) (hr1 : r ≤ 1) :
    ∫ z in ball (0 : ℂ) r, ‖∑ n ∈ s, a n * z ^ n‖ ^ 2 ∂diskAreaMeasure =
      ∑ n ∈ s, ‖a n‖ ^ 2 * (r ^ (2 * n + 2) / ((n : ℝ) + 1)) := by
  classical
  let P : ℂ → ℂ := fun z ↦ ∑ n ∈ s, a n * z ^ n
  have hint_on : ∀ m n : ℕ,
      IntegrableOn (fun z : ℂ ↦ (star (a m) * a n) * (star (z ^ m) * z ^ n))
        (ball (0 : ℂ) r) diskAreaMeasure := fun m n ↦
    integrableOn_ball_diskAreaMeasure_of_continuousOn hr1 (by fun_prop : Continuous _).continuousOn
  have hpt : ∀ z : ℂ, ((‖P z‖ ^ 2 : ℝ) : ℂ) =
      ∑ m ∈ s, ∑ n ∈ s, (star (a m) * a n) * (star (z ^ m) * z ^ n) := fun z ↦ by
    push_cast
    rw [← Complex.conj_mul', ← Complex.star_def]
    simp only [P, star_sum, Finset.sum_mul]
    refine Finset.sum_congr rfl fun m _ ↦ ?_
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun n _ ↦ ?_
    rw [star_mul']
    ring
  have hexp : ∫ z in ball (0 : ℂ) r, ((‖P z‖ ^ 2 : ℝ) : ℂ) ∂diskAreaMeasure =
      ∑ m ∈ s, ((‖a m‖ ^ 2 * (r ^ (2 * m + 2) / ((m : ℝ) + 1)) : ℝ) : ℂ) := by
    have hint_outer : ∀ k : ℕ, IntegrableOn (fun z : ℂ ↦ ∑ n ∈ s, (star (a k) * a n) *
        (star (z ^ k) * z ^ n)) (ball (0 : ℂ) r) diskAreaMeasure := fun k ↦
      integrableOn_ball_diskAreaMeasure_of_continuousOn hr1
        (by fun_prop : Continuous fun z : ℂ ↦
          ∑ n ∈ s, (star (a k) * a n) * (star (z ^ k) * z ^ n)).continuousOn
    simp_rw [hpt]
    rw [integral_finsetSum _ fun k _ ↦ hint_outer k]
    · refine Finset.sum_congr rfl fun k hk ↦ ?_
      rw [integral_finsetSum _ fun n _ ↦ hint_on k n]
      have hinner : ∀ n ∈ s,
          ∫ z in ball (0 : ℂ) r, (star (a k) * a n) * (star (z ^ k) * z ^ n) ∂diskAreaMeasure =
            if k = n then (star (a k) * a k) * ((r ^ (2 * k + 2) / (k + 1 : ℝ) : ℝ) : ℂ)
            else 0 := fun n _ ↦ by
        rw [integral_const_mul, setIntegral_star_pow_mul_pow_diskAreaMeasure hr0 hr1 k n]
        split_ifs with hkn
        · subst hkn; rfl
        · simp
      rw [Finset.sum_congr rfl hinner, Finset.sum_ite_eq s k]
      simp only [hk, ↓reduceIte, Complex.star_def, Complex.conj_mul']
      push_cast; rfl
  rw [integral_complex_ofReal] at hexp
  have hre := congrArg Complex.re hexp
  simpa only [Complex.ofReal_re, Complex.re_sum] using hre

private lemma taylorCoeff_norm_le_div_pow (f : DiskBergmanSpace 2) {R : ℝ} (hR0 : 0 < R)
    (hR1 : R < 1) (k : ℕ) :
    ‖taylorCoeffCLM 2 k f‖ ≤ ((1 - R ^ 2)⁻¹ * ‖f‖) / R ^ k := by
  let C : ℝ := (1 - R ^ 2)⁻¹ * ‖f‖
  have hdiff : DiffContOnCl ℂ (f : ℂ → ℂ) (ball (0 : ℂ) R) :=
    ⟨f.differentiableOn.mono (ball_subset_ball hR1.le),
      f.continuousOn.mono (closure_ball_subset_closedBall.trans (closedBall_subset_ball hR1))⟩
  have hbound := Complex.norm_iteratedDeriv_le_of_forall_mem_sphere_norm_le k hR0 hdiff
    (C := C) fun w hw ↦ by
      have hwn : ‖w‖ = R := by simpa [mem_sphere_zero_iff_norm, abs_of_pos hR0] using hw
      have hev := f.norm_eval_le (by rw [mem_ball_zero_iff, hwn]; exact hR1)
      rwa [hwn, show (-(2 / (2 : ℝ)) : ℝ) = -1 by norm_num, Real.rpow_neg_one] at hev
  have hfac : (0 : ℝ) < k.factorial := Nat.cast_pos.mpr (Nat.factorial_pos k)
  rw [taylorCoeffCLM_apply, norm_mul, norm_inv, Complex.norm_natCast]
  refine (mul_le_mul_of_nonneg_left hbound (inv_nonneg.mpr hfac.le)).trans_eq ?_
  dsimp only [C]; field_simp [hfac.ne']

private lemma hasSum_ball_taylorCoeff_norm_sq_div (f : DiskBergmanSpace 2) {r : ℝ}
    (hr0 : 0 < r) (hr1 : r < 1) :
    HasSum (fun n : ℕ ↦ ‖taylorCoeffCLM 2 n f‖ ^ 2 * (r ^ (2 * n + 2) / ((n : ℝ) + 1)))
      (∫ z in ball (0 : ℂ) r, ‖f z‖ ^ 2 ∂diskAreaMeasure) := by
  let b : ℕ → ℂ := fun n ↦ taylorCoeffCLM 2 n f
  let R : ℝ := (1 + r) / 2
  have hR0 : 0 < R := by dsimp [R]; linarith
  have hR1 : R < 1 := by dsimp [R]; linarith
  have hrR : r / R < 1 := (div_lt_one hR0).mpr (by dsimp [R]; linarith)
  let C : ℝ := (1 - R ^ 2)⁻¹ * ‖f‖
  have hC_nn : 0 ≤ C := mul_nonneg (inv_nonneg.mpr (by nlinarith)) (norm_nonneg _)
  have hgeom : Summable (fun k : ℕ ↦ C * (r / R) ^ k) :=
    (summable_geometric_of_lt_one (div_nonneg hr0.le hR0.le) hrR).mul_left C
  let M : ℝ := ∑' k : ℕ, C * (r / R) ^ k
  let S : ℕ → ℂ → ℂ := fun N z ↦ ∑ n ∈ Finset.range N, b n * z ^ n
  have hbound : ∀ N : ℕ, ∀ᵐ z ∂(diskAreaMeasure.restrict (ball (0 : ℂ) r)),
      ‖‖S N z‖ ^ 2‖ ≤ M ^ 2 := fun N ↦ by
    filter_upwards [ae_restrict_mem isOpen_ball.measurableSet] with z hz
    have hzr : ‖z‖ < r := mem_ball_zero_iff.mp hz
    have hSN_le : ‖S N z‖ ≤ M := by
      calc
        ‖S N z‖ ≤ ∑ k ∈ Finset.range N, ‖b k * z ^ k‖ := norm_sum_le _ _
        _ ≤ ∑ k ∈ Finset.range N, C * (r / R) ^ k := by
          refine Finset.sum_le_sum fun k _ ↦ ?_
          rw [norm_mul, norm_pow, div_pow]
          exact (mul_le_mul (taylorCoeff_norm_le_div_pow f hR0 hR1 k)
            (pow_le_pow_left₀ (norm_nonneg _) hzr.le k) (pow_nonneg (norm_nonneg _) _)
            (div_nonneg hC_nn (pow_nonneg hR0.le _))).trans_eq (by ring)
        _ ≤ M := hgeom.sum_le_tsum (Finset.range N) fun k _ ↦
          mul_nonneg hC_nn (pow_nonneg (div_nonneg hr0.le hR0.le) _)
    rw [Real.norm_of_nonneg (sq_nonneg _)]
    exact pow_le_pow_left₀ (norm_nonneg _) hSN_le 2
  have hlim : ∀ᵐ z ∂(diskAreaMeasure.restrict (ball (0 : ℂ) r)),
      Tendsto (fun N ↦ ‖S N z‖ ^ 2) atTop (𝓝 (‖f z‖ ^ 2)) := by
    filter_upwards [ae_restrict_mem isOpen_ball.measurableSet] with z hz
    have hz1 : z ∈ ball (0 : ℂ) 1 := ball_subset_ball hr1.le hz
    have ht := (f.hasSum_taylorCoeffCLM_mul_pow hz1).tendsto_sum_nat
    exact (ht.norm.pow 2)
  have hmeas : ∀ N : ℕ,
      AEStronglyMeasurable (fun z ↦ ‖S N z‖ ^ 2) (diskAreaMeasure.restrict (ball (0 : ℂ) r)) :=
    fun N ↦ (by fun_prop : Continuous fun z ↦ ‖S N z‖ ^ 2).aestronglyMeasurable
  have htend := tendsto_integral_of_dominated_convergence (fun _ ↦ M ^ 2) hmeas
    (integrable_const _) hbound hlim
  have hcongr : (fun N ↦ ∫ z in ball (0 : ℂ) r, ‖S N z‖ ^ 2 ∂diskAreaMeasure) =
      fun N ↦ ∑ n ∈ Finset.range N, ‖b n‖ ^ 2 * (r ^ (2 * n + 2) / ((n : ℝ) + 1)) := by
    funext N
    exact setIntegral_ball_norm_sum_sq (Finset.range N) b hr0.le hr1.le
  rw [hcongr] at htend
  exact (hasSum_iff_tendsto_nat_of_nonneg (fun n ↦ by positivity) _).mpr htend

/-- **Parseval's identity in $A^2(\mathbb{D})$ (`HasSum` form)**:
the weighted squared Taylor coefficients `‖taylorCoeffCLM 2 n f‖ ^ 2 / (n + 1)`
sum to `‖f‖ ^ 2`. -/
theorem hasSum_taylorCoeff_norm_sq_div (f : DiskBergmanSpace 2) :
    HasSum (fun n : ℕ ↦ ‖taylorCoeffCLM 2 n f‖ ^ 2 / ((n : ℝ) + 1)) (‖f‖ ^ 2) := by
  let b : ℕ → ℂ := fun n ↦ taylorCoeffCLM 2 n f
  have hf_int : Integrable (fun z ↦ ‖f z‖ ^ 2) diskAreaMeasure := by
    simpa only [Real.rpow_two] using f.integrable_norm_rpow
  have hf_norm_sq : ‖f‖ ^ 2 = ∫ z, ‖f z‖ ^ 2 ∂diskAreaMeasure := by
    simpa only [Real.rpow_two] using f.norm_rpow_eq_integral
  have hpart_le : ∀ N : ℕ,
      ∑ n ∈ Finset.range N, ‖b n‖ ^ 2 / ((n : ℝ) + 1) ≤ ‖f‖ ^ 2 := fun N ↦ by
    refine le_of_tendsto (x := 𝓝[<] (1 : ℝ)) (by
      simpa [one_div, div_eq_mul_inv] using
        ((by fun_prop : Continuous fun r : ℝ ↦
          ∑ n ∈ Finset.range N, ‖b n‖ ^ 2 * (r ^ (2 * n + 2) / ((n : ℝ) + 1))).tendsto 1).mono_left
            nhdsWithin_le_nhds) ?_
    filter_upwards [Ioo_mem_nhdsLT zero_lt_one] with r ⟨hr0, hr1⟩
    have hsum_r := hasSum_ball_taylorCoeff_norm_sq_div f hr0 hr1
    have hle_int : ∫ z in ball (0 : ℂ) r, ‖f z‖ ^ 2 ∂diskAreaMeasure ≤
        ∫ z, ‖f z‖ ^ 2 ∂diskAreaMeasure :=
      setIntegral_le_integral hf_int (Eventually.of_forall fun _ ↦ sq_nonneg _)
    calc
      ∑ n ∈ Finset.range N, ‖b n‖ ^ 2 * (r ^ (2 * n + 2) / ((n : ℝ) + 1))
          ≤ ∫ z in ball (0 : ℂ) r, ‖f z‖ ^ 2 ∂diskAreaMeasure :=
            hsum_r.summable.sum_le_tsum (Finset.range N) (fun _ _ ↦ by positivity) |>.trans_eq
              hsum_r.tsum_eq
      _ ≤ ‖f‖ ^ 2 := hf_norm_sq ▸ hle_int
  have hsumm : Summable (fun n : ℕ ↦ ‖b n‖ ^ 2 / ((n : ℝ) + 1)) :=
    summable_of_sum_range_le (fun _ ↦ by positivity) hpart_le
  have htsum_le : ∑' n : ℕ, ‖b n‖ ^ 2 / ((n : ℝ) + 1) ≤ ‖f‖ ^ 2 :=
    hsumm.tsum_le_of_sum_range_le hpart_le
  have hball_tend : Tendsto (fun r : ℝ ↦ ∫ z in ball (0 : ℂ) r, ‖f z‖ ^ 2 ∂diskAreaMeasure)
      (𝓝[<] (1 : ℝ)) (𝓝 (∫ z, ‖f z‖ ^ 2 ∂diskAreaMeasure)) := by
    have heq : (fun r : ℝ ↦ ∫ z in ball (0 : ℂ) r, ‖f z‖ ^ 2 ∂diskAreaMeasure) =
        fun r : ℝ ↦ ∫ z, (ball (0 : ℂ) r).indicator (fun w ↦ ‖f w‖ ^ 2) z ∂diskAreaMeasure := by
      funext r
      rw [integral_indicator isOpen_ball.measurableSet]
    rw [heq]
    refine tendsto_integral_filter_of_dominated_convergence (fun z ↦ ‖f z‖ ^ 2)
      (Eventually.of_forall fun _ ↦ hf_int.aestronglyMeasurable.indicator isOpen_ball.measurableSet)
      (Eventually.of_forall fun _ ↦ Eventually.of_forall fun z ↦
        (norm_indicator_le_norm_self _ z).trans_eq (Real.norm_of_nonneg (sq_nonneg _)))
      hf_int ?_
    filter_upwards [ae_norm_lt_one_diskAreaMeasure] with z hz
    refine tendsto_const_nhds.congr' ?_
    filter_upwards [Ioo_mem_nhdsLT hz] with r ⟨hr_gt, _⟩
    have hz_ball : z ∈ ball (0 : ℂ) r := mem_ball_zero_iff.mpr hr_gt
    exact (indicator_of_mem hz_ball fun w ↦ ‖f w‖ ^ 2).symm
  have hle_tsum : ‖f‖ ^ 2 ≤ ∑' n : ℕ, ‖b n‖ ^ 2 / ((n : ℝ) + 1) := by
    rw [hf_norm_sq]
    refine le_of_tendsto hball_tend ?_
    filter_upwards [Ioo_mem_nhdsLT zero_lt_one] with r ⟨hr0, hr1⟩
    have hsum_r := hasSum_ball_taylorCoeff_norm_sq_div f hr0 hr1
    rw [← hsum_r.tsum_eq]
    refine hsum_r.summable.tsum_le_tsum (fun n ↦ ?_) hsumm
    have hrpow : r ^ (2 * n + 2) ≤ 1 := pow_le_one₀ hr0.le hr1.le
    calc
      ‖b n‖ ^ 2 * (r ^ (2 * n + 2) / ((n : ℝ) + 1))
          ≤ ‖b n‖ ^ 2 * (1 / ((n : ℝ) + 1)) := by gcongr
      _ = ‖b n‖ ^ 2 / ((n : ℝ) + 1) := by ring
  have heq_tsum : ∑' n : ℕ, ‖b n‖ ^ 2 / ((n : ℝ) + 1) = ‖f‖ ^ 2 :=
    le_antisymm htsum_le hle_tsum
  exact heq_tsum ▸ hsumm.hasSum

/-- **Parseval's identity in $A^2(\mathbb{D})$**: for every `f : DiskBergmanSpace 2`,
`‖f‖ ^ 2 = ∑' n : ℕ, ‖taylorCoeffCLM 2 n f‖ ^ 2 / ((n : ℝ) + 1)`. -/
theorem norm_sq_eq_tsum_taylorCoeff_div (f : DiskBergmanSpace 2) :
    ‖f‖ ^ 2 = ∑' n : ℕ, ‖taylorCoeffCLM 2 n f‖ ^ 2 / ((n : ℝ) + 1) :=
  (hasSum_taylorCoeff_norm_sq_div f).tsum_eq.symm

/-- Explicit $A^2(\mathbb{D})$ squared norm of any finite linear combination of monomials:
`‖∑ n ∈ s, a n • monomial 2 n‖ ^ 2 = ∑ n ∈ s, ‖a n‖ ^ 2 / ((n : ℝ) + 1)`. -/
theorem norm_sum_smul_monomial_sq (s : Finset ℕ) (a : ℕ → ℂ) :
    ‖∑ n ∈ s, a n • monomial 2 n‖ ^ 2 = ∑ n ∈ s, ‖a n‖ ^ 2 / ((n : ℝ) + 1) := by
  let f : DiskBergmanSpace 2 := ∑ n ∈ s, a n • monomial 2 n
  have hf_val : ∀ z ∈ ball (0 : ℂ) 1, f z = ∑ n ∈ s, a n * z ^ n := fun z hz ↦ by
    classical
    dsimp only [f]
    induction s using Finset.induction with
    | empty => simp
    | insert k u hku ih =>
      rw [Finset.sum_insert hku, Finset.sum_insert hku, add_apply, smul_apply,
        monomial_apply_of_mem 2 k hz, ih]
  have hf_sq : ‖f‖ ^ 2 = ∫ z in ball (0 : ℂ) 1, ‖∑ n ∈ s, a n * z ^ n‖ ^ 2 ∂diskAreaMeasure := by
    calc
      ‖f‖ ^ 2 = ∫ z, ‖f z‖ ^ 2 ∂diskAreaMeasure := by
        simpa only [Real.rpow_two] using f.norm_rpow_eq_integral
      _ = ∫ z in ball (0 : ℂ) 1, ‖f z‖ ^ 2 ∂diskAreaMeasure := by
        rw [← integral_indicator isOpen_ball.measurableSet]
        refine integral_congr_ae (ae_mem_ball_diskAreaMeasure.mono fun z hz ↦ ?_)
        exact (indicator_of_mem hz fun w ↦ ‖f w‖ ^ 2).symm
      _ = ∫ z in ball (0 : ℂ) 1, ‖∑ n ∈ s, a n * z ^ n‖ ^ 2 ∂diskAreaMeasure :=
        setIntegral_congr_fun isOpen_ball.measurableSet fun z hz ↦ by rw [hf_val z hz]
  rw [hf_sq, setIntegral_ball_norm_sum_sq s a zero_le_one le_rfl]
  refine Finset.sum_congr rfl fun n _ ↦ ?_
  simp only [one_pow, one_mul, div_eq_mul_inv]

end ParsevalTwo

/-! ### Rotation Invariance of `diskAreaMeasure` and `DiskBergmanSpace p` -/

section RotationInvariance

private def unitCircleLIE (u : ℂ) (hu : ‖u‖ = 1) : ℂ ≃ₗᵢ[ℝ] ℂ where
  toFun z := u * z
  invFun z := u⁻¹ * z
  left_inv z := by
    have hu0 : u ≠ 0 := norm_ne_zero_iff.mp (by rw [hu]; norm_num)
    simp [hu0]
  right_inv z := by
    have hu0 : u ≠ 0 := norm_ne_zero_iff.mp (by rw [hu]; norm_num)
    simp [hu0]
  map_add' := mul_add u
  map_smul' r z := by simp only [RingHom.id_apply, Complex.real_smul]; ring
  norm_map' z := by change ‖u * z‖ = ‖z‖; rw [norm_mul, hu, one_mul]

end RotationInvariance

end DiskBergmanSpace

section RotationMeasure

/-- Multiplication by any unit-circle complex number `u` (`‖u‖ = 1`) preserves
`Complex.diskAreaMeasure`. -/
theorem measurePreserving_mul_diskAreaMeasure {u : ℂ} (hu : ‖u‖ = 1) :
    MeasurePreserving (fun z : ℂ ↦ u * z) diskAreaMeasure diskAreaMeasure := by
  have hvol : MeasurePreserving (fun z : ℂ ↦ u * z) volume volume :=
    (DiskBergmanSpace.unitCircleLIE u hu).measurePreserving
  have hcont : Continuous (fun z : ℂ ↦ u * z) := continuous_const.mul continuous_id
  have hpre : (fun z : ℂ ↦ u * z) ⁻¹' ball (0 : ℂ) 1 = ball (0 : ℂ) 1 := by
    ext z; simp [hu]
  have hres : MeasurePreserving (fun z : ℂ ↦ u * z)
      (volume.restrict (ball (0 : ℂ) 1)) (volume.restrict (ball (0 : ℂ) 1)) := by
    refine ⟨hcont.measurable, ?_⟩
    ext s hs
    rw [Measure.map_apply hcont.measurable hs, Measure.restrict_apply (hcont.measurable hs),
      Measure.restrict_apply hs, ← hpre, ← preimage_inter]
    have hmp := hvol.measure_preimage
      (hs.inter (isOpen_ball (x := (0 : ℂ)) (ε := 1)).measurableSet).nullMeasurableSet
    simpa only [preimage_inter, hpre] using hmp
  rw [diskAreaMeasure_def]
  exact hres.smul_measure _

/-- Rotation invariance of Bochner integrals against `Complex.diskAreaMeasure`. -/
theorem integral_mul_diskAreaMeasure {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {u : ℂ} (hu : ‖u‖ = 1) (g : ℂ → E) :
    ∫ z, g (u * z) ∂diskAreaMeasure = ∫ z, g z ∂diskAreaMeasure :=
  (measurePreserving_mul_diskAreaMeasure hu).integral_comp
    (DiskBergmanSpace.unitCircleLIE u hu).toHomeomorph.measurableEmbedding g

end RotationMeasure

namespace DiskBergmanSpace

section CompUnitCircle

/-- Multiplication by a unit-circle scalar `u` preserves holomorphicity on `ball 0 1`. -/
theorem differentiableOn_mul_unitCircle {p : ℝ} {u : ℂ} (hu : ‖u‖ = 1)
    (f : DiskBergmanSpace p) :
    DifferentiableOn ℂ (fun z ↦ f (u * z)) (ball (0 : ℂ) 1) :=
  f.differentiableOn.comp ((differentiableOn_const u).mul differentiableOn_id) fun z hz ↦ by
    simpa [mem_ball_zero_iff, norm_mul, hu] using hz

/-- Multiplication by a unit-circle scalar `u` preserves `L^p(diskAreaMeasure)` membership. -/
theorem memLp_mul_unitCircle {p : ℝ} {u : ℂ} (hu : ‖u‖ = 1) (f : DiskBergmanSpace p) :
    MemLp (fun z ↦ f (u * z)) (ENNReal.ofReal p) diskAreaMeasure :=
  f.memLp.comp_measurePreserving (measurePreserving_mul_diskAreaMeasure hu)

/-- Rotation operator `f ↦ (z ↦ f (u * z))` on `DiskBergmanSpace p` for `‖u‖ = 1`
and arbitrary `p : ℝ`. -/
def compUnitCircle (p : ℝ) (u : ℂ) (hu : ‖u‖ = 1) :
    DiskBergmanSpace p →ₗ[ℂ] DiskBergmanSpace p where
  toFun f := mkOfDifferentiableOn p (fun z ↦ f (u * z))
    (differentiableOn_mul_unitCircle hu f) (memLp_mul_unitCircle hu f)
  map_add' f g := by ext z hz; simp [mkOfDifferentiableOn_apply_of_mem, hz]
  map_smul' c f := by ext z hz; simp [mkOfDifferentiableOn_apply_of_mem, hz]

/-- Definitional expansion of `DiskBergmanSpace.compUnitCircle`. -/
theorem compUnitCircle_def (p : ℝ) (u : ℂ) (hu : ‖u‖ = 1) (f : DiskBergmanSpace p)
    (z : ℂ) :
    compUnitCircle p u hu f z = (ball (0 : ℂ) 1).indicator (fun w ↦ f (u * w)) z :=
  rfl

/-- On `ball 0 1`, `compUnitCircle p u hu f` evaluates to `z ↦ f (u * z)`. -/
@[simp, grind =]
theorem compUnitCircle_apply_of_mem (p : ℝ) (u : ℂ) (hu : ‖u‖ = 1) (f : DiskBergmanSpace p)
    {z : ℂ} (hz : z ∈ ball (0 : ℂ) 1) :
    compUnitCircle p u hu f z = f (u * z) := by
  rw [compUnitCircle_def, indicator_of_mem hz]

/-- Outside `ball 0 1`, `compUnitCircle p u hu f` vanishes. -/
@[grind =]
theorem compUnitCircle_apply_of_notMem (p : ℝ) (u : ℂ) (hu : ‖u‖ = 1)
    (f : DiskBergmanSpace p) {z : ℂ} (hz : z ∉ ball (0 : ℂ) 1) :
    compUnitCircle p u hu f z = 0 := by
  rw [compUnitCircle_def, indicator_of_notMem hz]

/-- Global evaluation identity `compUnitCircle p u hu f z = f (u * z)` on all of `ℂ`. -/
theorem compUnitCircle_apply (p : ℝ) (u : ℂ) (hu : ‖u‖ = 1) (f : DiskBergmanSpace p)
    (z : ℂ) :
    compUnitCircle p u hu f z = f (u * z) := by
  by_cases hz : z ∈ ball (0 : ℂ) 1
  · exact compUnitCircle_apply_of_mem p u hu f hz
  · have huz : u * z ∉ ball (0 : ℂ) 1 := by simpa [mem_ball_zero_iff, norm_mul, hu] using hz
    rw [compUnitCircle_apply_of_notMem p u hu f hz, f.apply_of_notMem huz]

/-- Rotation invariance of `DiskBergmanSpace.quasiNorm` for any `u : ℂ` with `‖u‖ = 1`. -/
@[simp]
theorem quasiNorm_compUnitCircle {p : ℝ} (u : ℂ) (hu : ‖u‖ = 1) (f : DiskBergmanSpace p) :
    (compUnitCircle p u hu f).quasiNorm = f.quasiNorm := by
  have hfun : (compUnitCircle p u hu f : ℂ → ℂ) = (f : ℂ → ℂ) ∘ fun z : ℂ ↦ u * z := by
    funext z; exact compUnitCircle_apply p u hu f z
  rw [quasiNorm_eq_eLpNorm, quasiNorm_eq_eLpNorm, hfun,
    eLpNorm_comp_measurePreserving (f.memLp.aestronglyMeasurable)
      (measurePreserving_mul_diskAreaMeasure hu)]

/-- Reflection invariance (`u = -1`) of `DiskBergmanSpace.quasiNorm`:
`(compUnitCircle p (-1) hu f).quasiNorm = f.quasiNorm`. -/
theorem quasiNorm_comp_neg {p : ℝ} {hu : ‖(-1 : ℂ)‖ = 1} (f : DiskBergmanSpace p) :
    (compUnitCircle p (-1) hu f).quasiNorm = f.quasiNorm :=
  quasiNorm_compUnitCircle (-1) hu f

end CompUnitCircle

end DiskBergmanSpace

/-! ### Squaring Area Change-of-Variables Formula -/

section SquaringChangeOfVariables

private lemma lintegral_Ioo_neg_pi_pi_comp_two_mul {h : ℝ → ℝ≥0∞}
    (hper : Function.Periodic h (2 * Real.pi)) :
    ∫⁻ θ in Ioo (-Real.pi) Real.pi, h (2 * θ) =
      ∫⁻ θ in Ioo (-Real.pi) Real.pi, h θ := by
  have hpi : 0 < Real.pi := Real.pi_pos
  have hmul_deriv : ∀ a b : ℝ, a < b →
      ∫⁻ t in Ioo (2 * a) (2 * b), h t = ∫⁻ θ in Ioo a b, 2 * h (2 * θ) := fun a b hab ↦ by
    have himg : (fun θ : ℝ ↦ 2 * θ) '' Ioo a b = Ioo (2 * a) (2 * b) := by
      ext t; constructor
      · rintro ⟨θ, hθ, rfl⟩; exact ⟨by linarith [hθ.1], by linarith [hθ.2]⟩
      · intro ht; exact ⟨t / 2, ⟨by linarith [ht.1], by linarith [ht.2]⟩, by ring⟩
    rw [← himg]
    refine (lintegral_image_eq_lintegral_abs_deriv_mul measurableSet_Ioo
      (fun θ _ ↦ ((hasDerivAt_id θ).const_mul 2).hasDerivWithinAt)
      (fun θ₁ _ θ₂ _ heq ↦ mul_left_cancel₀ two_ne_zero heq) h).trans ?_
    refine setLIntegral_congr_fun measurableSet_Ioo fun θ _ ↦ ?_
    simp only [id_eq, mul_one]; norm_num
  have hadd_shift : ∀ a b c : ℝ,
      ∫⁻ t in Ioo (a + c) (b + c), h t = ∫⁻ t in Ioo a b, h (t + c) := fun a b c ↦ by
    have himg : (fun t : ℝ ↦ t + c) '' Ioo a b = Ioo (a + c) (b + c) := by
      ext t; constructor
      · rintro ⟨x, hx, rfl⟩; exact ⟨by linarith [hx.1], by linarith [hx.2]⟩
      · intro ht; exact ⟨t - c, ⟨by linarith [ht.1], by linarith [ht.2]⟩, by ring⟩
    rw [← himg]
    refine (lintegral_image_eq_lintegral_abs_deriv_mul measurableSet_Ioo
      (fun t _ ↦ ((hasDerivAt_id t).add_const c).hasDerivWithinAt)
      (fun t₁ _ t₂ _ heq ↦ add_right_cancel heq) h).trans ?_
    refine setLIntegral_congr_fun measurableSet_Ioo fun t _ ↦ ?_
    simp only [id_eq, abs_one, ENNReal.ofReal_one, one_mul]
  have hsplit_Ioo : ∀ a m b : ℝ, a < m → m < b → ∀ g : ℝ → ℝ≥0∞,
      ∫⁻ x in Ioo a b, g x = (∫⁻ x in Ioo a m, g x) + ∫⁻ x in Ioo m b, g x := by
    intro a m b ham hmb g
    have hunion : Ioo a b =ᵐ[volume] Ioo a m ∪ Ioo m b := by
      have hdiff : (Ioo a b \ (Ioo a m ∪ Ioo m b)) ⊆ {m} := fun x hx ↦ by
        simp only [Set.mem_sdiff, mem_Ioo, mem_union, not_or, not_and_or, not_lt] at hx
        exact mem_singleton_iff.mpr (le_antisymm
          (hx.2.2.resolve_right (not_le.mpr hx.1.2))
          (hx.2.1.resolve_left (not_le.mpr hx.1.1)))
      have hsub : Ioo a m ∪ Ioo m b ⊆ Ioo a b :=
        union_subset (Ioo_subset_Ioo_right hmb.le) (Ioo_subset_Ioo_left ham.le)
      have hdiff_empty : (Ioo a m ∪ Ioo m b) \ Ioo a b = ∅ :=
        Set.eq_empty_iff_forall_notMem.mpr fun _ hx ↦ hx.2 (hsub hx.1)
      exact ae_eq_set.mpr ⟨measure_mono_null hdiff (measure_singleton m),
        by rw [hdiff_empty, measure_empty]⟩
    have hdisj : Disjoint (Ioo a m) (Ioo m b) :=
      Set.disjoint_left.mpr fun _ h1 h2 ↦ not_lt.mpr h1.2.le h2.1
    rw [Measure.restrict_congr_set hunion, Measure.restrict_union hdisj measurableSet_Ioo,
      lintegral_add_measure]
  have hneg : ∫⁻ θ in Ioo (-Real.pi) 0, 2 * h (2 * θ) = ∫⁻ t in Ioo 0 (2 * Real.pi), h t := by
    rw [← hmul_deriv (-Real.pi) 0 (by linarith),
      show 2 * (-Real.pi) = -2 * Real.pi by ring, mul_zero]
    have hs := hadd_shift (-2 * Real.pi) 0 (2 * Real.pi)
    rw [show -2 * Real.pi + 2 * Real.pi = 0 by ring, zero_add] at hs
    rw [hs]
    exact setLIntegral_congr_fun measurableSet_Ioo fun t _ ↦ (hper t).symm
  have hpos : ∫⁻ θ in Ioo 0 Real.pi, 2 * h (2 * θ) = ∫⁻ t in Ioo 0 (2 * Real.pi), h t := by
    rw [← hmul_deriv 0 Real.pi hpi, mul_zero]
  have h0_2pi : ∫⁻ t in Ioo 0 (2 * Real.pi), h t = ∫⁻ t in Ioo (-Real.pi) Real.pi, h t := by
    rw [hsplit_Ioo 0 Real.pi (2 * Real.pi) hpi (by linarith) h,
      hsplit_Ioo (-Real.pi) 0 Real.pi (by linarith) hpi h, add_comm]
    congr 1
    have hs := hadd_shift (-Real.pi) 0 (2 * Real.pi)
    rw [show -Real.pi + 2 * Real.pi = Real.pi by ring, zero_add] at hs
    rw [hs]
    exact setLIntegral_congr_fun measurableSet_Ioo fun t _ ↦ hper t
  have htot : 2 * ∫⁻ θ in Ioo (-Real.pi) Real.pi, h (2 * θ) =
      2 * ∫⁻ t in Ioo (-Real.pi) Real.pi, h t := by
    calc
      2 * ∫⁻ θ in Ioo (-Real.pi) Real.pi, h (2 * θ)
          = ∫⁻ θ in Ioo (-Real.pi) Real.pi, 2 * h (2 * θ) :=
            (lintegral_const_mul' 2 _ (by simp)).symm
      _ = (∫⁻ θ in Ioo (-Real.pi) 0, 2 * h (2 * θ)) +
            ∫⁻ θ in Ioo 0 Real.pi, 2 * h (2 * θ) :=
          hsplit_Ioo (-Real.pi) 0 Real.pi (by linarith) hpi _
      _ = (∫⁻ t in Ioo 0 (2 * Real.pi), h t) + ∫⁻ t in Ioo 0 (2 * Real.pi), h t := by
          rw [hneg, hpos]
      _ = 2 * ∫⁻ t in Ioo 0 (2 * Real.pi), h t := (two_mul _).symm
      _ = 2 * ∫⁻ t in Ioo (-Real.pi) Real.pi, h t := by rw [h0_2pi]
  exact (ENNReal.mul_right_inj (by norm_num) (by norm_num)).mp htot

/-- **Squaring area change-of-variables formula (Lebesgue integral form)**:
for every measurable `g : ℂ → ℝ≥0∞`,
`∫⁻ z, g z ∂diskAreaMeasure = 2 * ∫⁻ z, g (z ^ 2) * ‖z‖ₑ ^ 2 ∂diskAreaMeasure`. -/
theorem lintegral_diskAreaMeasure_eq_two_mul_lintegral_sq {g : ℂ → ℝ≥0∞} (hg : Measurable g) :
    ∫⁻ z, g z ∂diskAreaMeasure = 2 * ∫⁻ z, g (z ^ 2) * ‖z‖ₑ ^ 2 ∂diskAreaMeasure := by
  have hg2 : Measurable (fun z : ℂ ↦ g (z ^ 2) * ‖z‖ₑ ^ 2) :=
    (hg.comp (continuous_pow 2).measurable).mul (measurable_eNorm.pow_const 2)
  rw [lintegral_diskAreaMeasure_eq_polar g hg,
    lintegral_diskAreaMeasure_eq_polar (fun z ↦ g (z ^ 2) * ‖z‖ₑ ^ 2) hg2]
  have himg : (fun r : ℝ ↦ r ^ 2) '' Ioo (0 : ℝ) 1 = Ioo (0 : ℝ) 1 := by
    ext ρ; constructor
    · rintro ⟨r, hr, rfl⟩
      exact ⟨sq_pos_of_pos hr.1, by nlinarith [hr.1, hr.2]⟩
    · intro hρ
      refine ⟨Real.sqrt ρ, ⟨Real.sqrt_pos.mpr hρ.1, ?_⟩, Real.sq_sqrt hρ.1.le⟩
      rw [← Real.sqrt_one]
      exact Real.sqrt_lt_sqrt hρ.1.le hρ.2
  have hsub : ∫⁻ ρ in Ioo (0 : ℝ) 1,
        ENNReal.ofReal ρ * ∫⁻ θ in Ioo (-Real.pi) Real.pi, g (circleMap 0 ρ θ) =
      2 * ∫⁻ r in Ioo (0 : ℝ) 1,
        ENNReal.ofReal r *
          ∫⁻ θ in Ioo (-Real.pi) Real.pi, g (circleMap 0 r θ ^ 2) * ‖circleMap 0 r θ‖ₑ ^ 2 := by
    conv_lhs => rw [← himg]
    rw [lintegral_image_eq_lintegral_abs_deriv_mul measurableSet_Ioo
      (fun r _ ↦ (hasDerivAt_pow 2 r).hasDerivWithinAt)
      (fun r₁ hr₁ r₂ hr₂ heq ↦ by
        have h1 : r₁ ^ 2 = r₂ ^ 2 := heq
        nlinarith [hr₁.1, hr₂.1])]
    rw [← lintegral_const_mul' 2 _ (by simp)]
    refine setLIntegral_congr_fun measurableSet_Ioo fun r hr ↦ ?_
    have hr0 : 0 < r := hr.1
    rw [Nat.cast_ofNat, pow_one, abs_of_pos (by linarith), ENNReal.ofReal_mul (by norm_num),
      ENNReal.ofReal_ofNat, ENNReal.ofReal_pow hr0.le]
    have hθ_eq :
        ∫⁻ θ in Ioo (-Real.pi) Real.pi, g (circleMap 0 r θ ^ 2) * ‖circleMap 0 r θ‖ₑ ^ 2 =
        (ENNReal.ofReal r) ^ 2 *
          ∫⁻ θ in Ioo (-Real.pi) Real.pi, g (circleMap 0 (r ^ 2) θ) := by
      have hpt : ∀ θ : ℝ,
          g (circleMap 0 r θ ^ 2) * ‖circleMap 0 r θ‖ₑ ^ 2 =
            (ENNReal.ofReal r) ^ 2 * g (circleMap 0 (r ^ 2) (2 * θ)) := fun θ ↦ by
        have hnorm : ‖circleMap 0 r θ‖ₑ = ENNReal.ofReal r := by
          rw [← ofReal_norm, norm_circleMap_zero, abs_of_pos hr0]
        have hsq : circleMap 0 r θ ^ 2 = circleMap 0 (r ^ 2) (2 * θ) := by
          simp only [circleMap, zero_add, mul_pow, ← exp_natCast_mul]
          push_cast; ring_nf
        rw [hnorm, hsq, mul_comm]
      simp_rw [hpt]
      rw [lintegral_const_mul' ((ENNReal.ofReal r) ^ 2) _ (by finiteness)]
      congr 1
      have hper_g : Function.Periodic (fun θ ↦ g (circleMap 0 (r ^ 2) θ)) (2 * Real.pi) :=
        fun θ ↦ congrArg g (periodic_circleMap 0 (r ^ 2) θ)
      exact lintegral_Ioo_neg_pi_pi_comp_two_mul hper_g
    rw [hθ_eq]
    ring
  rw [hsub]
  ring

end SquaringChangeOfVariables

namespace DiskBergmanSpace

section SquaringBergman

private lemma measurable_coeFun {p : ℝ} (h : DiskBergmanSpace p) :
    Measurable (h : ℂ → ℂ) := by
  classical
  have heq : (h : ℂ → ℂ) = Set.piecewise (ball (0 : ℂ) 1) h 0 := by
    funext z
    by_cases hz : z ∈ ball (0 : ℂ) 1
    · simp [Set.piecewise, hz]
    · simp [Set.piecewise, hz, h.apply_of_notMem hz]
  rw [heq]
  exact h.continuousOn.measurable_piecewise continuous_zero.continuousOn isOpen_ball.measurableSet

/-- For every `0 < p` and `h : DiskBergmanSpace p`, `z ↦ ‖h (z ^ 2)‖ ^ p * ‖z‖ ^ 2` is
integrable against `Complex.diskAreaMeasure`. -/
theorem integrable_comp_sq_mul_norm_sq {p : ℝ} (hp : 0 < p) (h : DiskBergmanSpace p) :
    Integrable (fun z ↦ ‖h (z ^ 2)‖ ^ p * ‖z‖ ^ 2) diskAreaMeasure := by
  have hcont : ContinuousOn (fun z : ℂ ↦ ‖h (z ^ 2)‖ ^ p * ‖z‖ ^ 2) (ball (0 : ℂ) 1) := by
    have hmaps : MapsTo (fun z : ℂ ↦ z ^ 2) (ball (0 : ℂ) 1) (ball (0 : ℂ) 1) := fun z hz ↦ by
      rw [mem_ball_zero_iff, norm_pow]
      nlinarith [norm_nonneg z, mem_ball_zero_iff.mp hz]
    exact ((h.continuousOn.comp (continuous_pow 2).continuousOn hmaps).norm.rpow_const
      fun _ _ ↦ Or.inr hp.le).mul (continuous_norm.pow 2).continuousOn
  have haesm : AEStronglyMeasurable (fun z : ℂ ↦ ‖h (z ^ 2)‖ ^ p * ‖z‖ ^ 2) diskAreaMeasure :=
    aestronglyMeasurable_diskAreaMeasure_of_continuousOn hcont
  refine ⟨haesm, ?_⟩
  have hmeas : Measurable (fun z : ℂ ↦ ‖h z‖ₑ ^ p) :=
    (measurable_coeFun h).eNorm.pow_const p
  have hlin := lintegral_diskAreaMeasure_eq_two_mul_lintegral_sq hmeas
  have hfin_lhs : ∫⁻ z, ‖h z‖ₑ ^ p ∂diskAreaMeasure < ⊤ := by
    have hint := (integrable_norm_rpow_pos hp h).hasFiniteIntegral
    rw [hasFiniteIntegral_def] at hint
    refine (lintegral_congr fun z ↦ ?_).trans_lt hint
    simp only [← ofReal_norm, Real.norm_of_nonneg (Real.rpow_nonneg (norm_nonneg _) _),
      ENNReal.ofReal_rpow_of_nonneg (norm_nonneg _) hp.le]
  rw [hlin] at hfin_lhs
  have hfin_rhs : ∫⁻ z, ‖h (z ^ 2)‖ₑ ^ p * ‖z‖ₑ ^ 2 ∂diskAreaMeasure < ⊤ := by
    by_contra htop
    rw [not_lt, top_le_iff] at htop
    rw [htop, ENNReal.mul_top (by norm_num)] at hfin_lhs
    exact lt_irrefl ⊤ hfin_lhs
  rw [hasFiniteIntegral_def]
  refine (lintegral_congr fun z ↦ ?_).trans_lt hfin_rhs
  simp only [← ofReal_norm, Real.norm_of_nonneg (mul_nonneg (Real.rpow_nonneg (norm_nonneg _) _)
    (sq_nonneg _)), ENNReal.ofReal_mul (Real.rpow_nonneg (norm_nonneg _) _),
    ENNReal.ofReal_rpow_of_nonneg (norm_nonneg _) hp.le,
    ENNReal.ofReal_pow (norm_nonneg _)]

/-- **Squaring area change-of-variables formula (Bochner integral form)**:
for every `0 < p` and `h : DiskBergmanSpace p`,
`∫ z, ‖h z‖ ^ p ∂diskAreaMeasure = 2 * ∫ z, ‖h (z ^ 2)‖ ^ p * ‖z‖ ^ 2 ∂diskAreaMeasure`. -/
theorem integral_rpow_eq_two_mul_integral_comp_sq {p : ℝ} (hp : 0 < p)
    (h : DiskBergmanSpace p) :
    ∫ z, ‖h z‖ ^ p ∂diskAreaMeasure =
      2 * ∫ z, ‖h (z ^ 2)‖ ^ p * ‖z‖ ^ 2 ∂diskAreaMeasure := by
  have hmeas : Measurable (fun z : ℂ ↦ ‖h z‖ₑ ^ p) :=
    (measurable_coeFun h).eNorm.pow_const p
  have hlin := lintegral_diskAreaMeasure_eq_two_mul_lintegral_sq hmeas
  rw [integral_eq_lintegral_of_nonneg_ae
      (Eventually.of_forall fun _ ↦ Real.rpow_nonneg (norm_nonneg _) _)
      (integrable_norm_rpow_pos hp h).aestronglyMeasurable,
    integral_eq_lintegral_of_nonneg_ae
      (Eventually.of_forall fun _ ↦ mul_nonneg (Real.rpow_nonneg (norm_nonneg _) _) (sq_nonneg _))
      (integrable_comp_sq_mul_norm_sq hp h).aestronglyMeasurable]
  have hL : ∫⁻ z, ENNReal.ofReal (‖h z‖ ^ p) ∂diskAreaMeasure =
      ∫⁻ z, ‖h z‖ₑ ^ p ∂diskAreaMeasure := lintegral_congr fun z ↦ by
    simp only [← ofReal_norm, ENNReal.ofReal_rpow_of_nonneg (norm_nonneg _) hp.le]
  have hR : ∫⁻ z, ENNReal.ofReal (‖h (z ^ 2)‖ ^ p * ‖z‖ ^ 2) ∂diskAreaMeasure =
      ∫⁻ z, ‖h (z ^ 2)‖ₑ ^ p * ‖z‖ₑ ^ 2 ∂diskAreaMeasure := lintegral_congr fun z ↦ by
    simp only [← ofReal_norm, ENNReal.ofReal_mul (Real.rpow_nonneg (norm_nonneg _) _),
      ENNReal.ofReal_rpow_of_nonneg (norm_nonneg _) hp.le,
      ENNReal.ofReal_pow (norm_nonneg _)]
  rw [hL, hR, hlin, ENNReal.toReal_mul, ENNReal.toReal_ofNat]

/-- Quasi-norm squaring area change-of-variables identity for `0 < p`:
`h.quasiNorm ^ p = 2 * ∫ z, ‖h (z ^ 2)‖ ^ p * ‖z‖ ^ 2 ∂diskAreaMeasure`. -/
theorem quasiNorm_rpow_eq_two_mul_integral_comp_sq {p : ℝ} (hp : 0 < p)
    (h : DiskBergmanSpace p) :
    h.quasiNorm ^ p = 2 * ∫ z, ‖h (z ^ 2)‖ ^ p * ‖z‖ ^ 2 ∂diskAreaMeasure := by
  rw [quasiNorm_rpow_eq_integral hp, integral_rpow_eq_two_mul_integral_comp_sq hp h]

end SquaringBergman

/-! ### Sharp Power-Function Membership in $A^p(\mathbb{D})$ ($0 < p < \infty$) -/

section PowerFunctionsPos

private lemma one_sub_mem_slitPlane_pos {z : ℂ} (hz : z ∈ ball (0 : ℂ) 1) :
    1 - z ∈ slitPlane := by
  refine Or.inl ?_
  have := Complex.re_le_norm z
  have := mem_ball_zero_iff.mp hz
  simp only [sub_re, one_re]; linarith

/-- For every `s : ℂ`, `z ↦ (1 - z) ^ (-s)` is holomorphic on `Metric.ball (0 : ℂ) 1`. -/
theorem differentiableOn_one_sub_cpow_neg (s : ℂ) :
    DifferentiableOn ℂ (fun z : ℂ ↦ (1 - z) ^ (-s)) (ball (0 : ℂ) 1) := fun _ hz ↦
  (((differentiableAt_const (1 : ℂ)).sub differentiableAt_id).cpow_const
    (one_sub_mem_slitPlane_pos hz)).differentiableWithinAt

private lemma norm_one_sub_cpow_neg_bounds (s : ℂ) {z : ℂ} (hz : z ∈ ball (0 : ℂ) 1) :
    Real.exp (-|s.im| * (Real.pi / 2)) * ‖1 - z‖ ^ (-s.re) ≤ ‖(1 - z) ^ (-s)‖ ∧
      ‖(1 - z) ^ (-s)‖ ≤ Real.exp (|s.im| * (Real.pi / 2)) * ‖1 - z‖ ^ (-s.re) := by
  have hslit := one_sub_mem_slitPlane_pos hz
  have hne : 1 - z ≠ 0 := slitPlane_ne_zero hslit
  have hre_pos : 0 < (1 - z).re := by
    have := Complex.re_le_norm z; have := mem_ball_zero_iff.mp hz
    simp only [sub_re, one_re]; linarith
  have harg : |Complex.arg (1 - z)| < Real.pi / 2 :=
    Complex.abs_arg_lt_pi_div_two_iff.mpr (Or.inl hre_pos)
  have hnorm :
      ‖(1 - z) ^ (-s)‖ = ‖1 - z‖ ^ (-s.re) * Real.exp (s.im * Complex.arg (1 - z)) := by
    rw [Complex.norm_cpow_of_ne_zero hne]
    simp only [neg_re, neg_im, div_eq_mul_inv, ← Real.exp_neg]
    congr 2; ring
  have habs_le : |s.im * Complex.arg (1 - z)| ≤ |s.im| * (Real.pi / 2) := by
    rw [abs_mul]; exact mul_le_mul_of_nonneg_left harg.le (abs_nonneg _)
  rw [hnorm, mul_comm (‖1 - z‖ ^ (-s.re))]
  refine ⟨mul_le_mul_of_nonneg_right (Real.exp_le_exp.mpr (by linarith [(abs_le.mp habs_le).1]))
      (Real.rpow_nonneg (norm_nonneg _) _),
    mul_le_mul_of_nonneg_right (Real.exp_le_exp.mpr (by linarith [(abs_le.mp habs_le).2]))
      (Real.rpow_nonneg (norm_nonneg _) _)⟩

private lemma polarCoord_mem_ball_iff_pos {R : ℝ} {q : ℝ × ℝ} (hq : q ∈ polarCoord.target) :
    Complex.polarCoord.symm q ∈ ball (0 : ℂ) R ↔ q ∈ Ioo (0 : ℝ) R ×ˢ Ioo (-Real.pi) Real.pi := by
  simp only [polarCoord_target, mem_prod, mem_Ioi, mem_Ioo] at hq
  rw [mem_ball_zero_iff, Complex.norm_polarCoord_symm, abs_of_pos hq.1]
  exact ⟨fun h ↦ ⟨⟨hq.1, h⟩, hq.2⟩, fun h ↦ h.1.2⟩

private lemma integrableOn_norm_rpow_ball_one_of_lt {α : ℝ} (hα : α < 2) :
    IntegrableOn (fun w : ℂ ↦ ‖w‖ ^ (-α)) (ball (1 : ℂ) 1) volume := by
  have hsub : ball (1 : ℂ) 1 ⊆ ball (0 : ℂ) 2 := fun w hw ↦ by
    rw [mem_ball_zero_iff]; rw [mem_ball, dist_eq_norm] at hw
    calc ‖w‖ = ‖(w - 1) + 1‖ := by ring_nf
      _ ≤ ‖w - 1‖ + ‖(1 : ℂ)‖ := norm_add_le _ _
      _ < 1 + 1 := by simpa using hw
      _ = 2 := by norm_num
  refine IntegrableOn.mono_set ?_ hsub
  have hlt_exp : -1 < -α + 1 := by linarith
  have hrad : IntegrableOn (fun r : ℝ ↦ r ^ (-α + 1)) (Ioo (0 : ℝ) 2) volume :=
    (intervalIntegral.integrableOn_Ioo_rpow_iff zero_lt_two).mpr hlt_exp
  have hmeas : AEStronglyMeasurable (fun w : ℂ ↦ ‖w‖ ^ (-α)) (volume.restrict (ball (0 : ℂ) 2)) :=
    (continuous_norm.measurable.pow_const _).aestronglyMeasurable
  refine ⟨hmeas, ?_⟩
  rw [hasFiniteIntegral_def]
  have hle : ∫⁻ w in ball (0 : ℂ) 2, ‖‖w‖ ^ (-α)‖ₑ =
      ∫⁻ w, (ball (0 : ℂ) 2).indicator (fun u : ℂ ↦ ENNReal.ofReal (‖u‖ ^ (-α))) w := by
    rw [lintegral_indicator isOpen_ball.measurableSet]
    refine setLIntegral_congr_fun isOpen_ball.measurableSet fun w _ ↦ ?_
    rw [← ofReal_norm, Real.norm_of_nonneg (Real.rpow_nonneg (norm_nonneg _) _)]
  rw [hle, ← Complex.lintegral_comp_polarCoord_symm]
  have hset : ∀ q ∈ polarCoord.target,
      ENNReal.ofReal q.1 • (ball (0 : ℂ) 2).indicator
          (fun u : ℂ ↦ ENNReal.ofReal (‖u‖ ^ (-α))) (Complex.polarCoord.symm q) =
        (Ioo (0 : ℝ) 2 ×ˢ Ioo (-Real.pi) Real.pi).indicator
          (fun q : ℝ × ℝ ↦ ENNReal.ofReal (q.1 ^ (-α + 1))) q := fun q hq ↦ by
    by_cases hmem : Complex.polarCoord.symm q ∈ ball (0 : ℂ) 2
    · have hq' := (polarCoord_mem_ball_iff_pos hq).mp hmem
      rw [indicator_of_mem hmem, indicator_of_mem hq', smul_eq_mul, Complex.norm_polarCoord_symm,
        abs_of_pos hq'.1.1, ← ENNReal.ofReal_mul hq'.1.1.le,
        show q.1 * q.1 ^ (-α) = q.1 ^ (-α + 1) by
          rw [Real.rpow_add hq'.1.1, Real.rpow_one, mul_comm]]
    · rw [indicator_of_notMem hmem,
        indicator_of_notMem (mt (polarCoord_mem_ball_iff_pos hq).mpr hmem), smul_eq_mul, mul_zero]
  have hsub2 : Ioo (0 : ℝ) 2 ×ˢ Ioo (-Real.pi) Real.pi ⊆ polarCoord.target :=
    Set.prod_mono Ioo_subset_Ioi_self Subset.rfl
  rw [setLIntegral_congr_fun polarCoord.open_target.measurableSet hset,
    setLIntegral_indicator (measurableSet_Ioo.prod measurableSet_Ioo),
    inter_eq_left.mpr hsub2, Measure.volume_eq_prod, ← Measure.prod_restrict]
  have hm : Measurable (fun q : ℝ × ℝ ↦ ENNReal.ofReal (q.1 ^ (-α + 1))) :=
    ENNReal.measurable_ofReal.comp (measurable_fst.pow_const _)
  rw [lintegral_prod _ hm.aemeasurable]
  simp_rw [lintegral_const, Measure.restrict_apply_univ, Real.volume_Ioo, sub_neg_eq_add,
    ← two_mul]
  have hmul_const : ∫⁻ r in Ioo (0 : ℝ) 2,
      ENNReal.ofReal (r ^ (-α + 1)) * ENNReal.ofReal (2 * Real.pi) =
      (∫⁻ r in Ioo (0 : ℝ) 2, ENNReal.ofReal (r ^ (-α + 1))) *
        ENNReal.ofReal (2 * Real.pi) :=
    lintegral_mul_const _ (ENNReal.measurable_ofReal.comp (measurable_id.pow_const _))
  rw [hmul_const]
  refine ENNReal.mul_lt_top ?_ ENNReal.ofReal_lt_top
  rw [← ofReal_integral_eq_lintegral_ofReal hrad
    (ae_restrict_of_forall_mem measurableSet_Ioo fun r hr ↦ Real.rpow_nonneg hr.1.le _)]
  exact ENNReal.ofReal_lt_top

private lemma not_integrableOn_norm_rpow_ball_one_of_le {α : ℝ} (hα : 2 ≤ α) :
    ¬ IntegrableOn (fun w : ℂ ↦ ‖w‖ ^ (-α)) (ball (1 : ℂ) 1) volume := by
  intro hball1
  let S : Set (ℝ × ℝ) := Ioo (0 : ℝ) 1 ×ˢ Ioo (-(Real.pi / 3)) (Real.pi / 3)
  have hS_sub : S ⊆ polarCoord.target :=
    Set.prod_mono Ioo_subset_Ioi_self
      (Ioo_subset_Ioo (by linarith [Real.pi_pos]) (by linarith [Real.pi_pos]))
  have hS_maps : ∀ q ∈ S, Complex.polarCoord.symm q ∈ ball (1 : ℂ) 1 := fun q ⟨⟨hr0, hr1⟩, hθ⟩ ↦ by
    rw [mem_ball, dist_eq_norm, ← sq_lt_sq₀ (norm_nonneg _) zero_le_one, one_pow,
      ← Complex.normSq_eq_norm_sq, Complex.polarCoord_symm_apply]
    have hcos : 1 / 2 < Real.cos q.2 := by
      have habs : |q.2| < Real.pi / 3 := abs_lt.mpr hθ
      rw [← Real.cos_abs, ← Real.cos_pi_div_three]
      exact Real.strictAntiOn_cos ⟨abs_nonneg _, (habs.trans (by linarith [Real.pi_pos])).le⟩
        ⟨by linarith [Real.pi_pos], by linarith [Real.pi_pos]⟩ habs
    have hnormSq : Complex.normSq
        ((q.1 : ℂ) * ((Real.cos q.2 : ℂ) + (Real.sin q.2 : ℂ) * Complex.I) - 1) =
        q.1 ^ 2 - 2 * q.1 * Real.cos q.2 + 1 := by
      rw [Complex.normSq_apply]
      have hre : ((q.1 : ℂ) * ((Real.cos q.2 : ℂ) + (Real.sin q.2 : ℂ) * Complex.I) - 1).re =
          q.1 * Real.cos q.2 - 1 := by
        simp only [sub_re, mul_re, ofReal_re, ofReal_im, add_re, I_re, I_im, one_re, mul_im,
          add_im]
        ring
      have him : ((q.1 : ℂ) * ((Real.cos q.2 : ℂ) + (Real.sin q.2 : ℂ) * Complex.I) - 1).im =
          q.1 * Real.sin q.2 := by
        simp only [sub_im, mul_im, ofReal_re, ofReal_im, add_im, I_re, I_im, one_im, mul_re,
          add_re]
        ring
      rw [hre, him]
      nlinarith [Real.sin_sq_add_cos_sq q.2]
    rw [hnormSq]
    nlinarith [mul_pos hr0 (sub_pos.mpr hr1)]
  have hfin : ∫⁻ w in ball (1 : ℂ) 1, ENNReal.ofReal (‖w‖ ^ (-α)) < ∞ := by
    have hhf := hball1.hasFiniteIntegral
    rw [hasFiniteIntegral_def] at hhf
    refine (setLIntegral_congr_fun isOpen_ball.measurableSet fun w _ ↦ ?_).trans_lt hhf
    rw [← ofReal_norm, Real.norm_of_nonneg (Real.rpow_nonneg (norm_nonneg _) _)]
  have hlow_lt : ∫⁻ q in S, ENNReal.ofReal (q.1 ^ (-α + 1)) < ∞ := by
    have hle : ∫⁻ q in S, ENNReal.ofReal (q.1 ^ (-α + 1)) ≤
        ∫⁻ w in ball (1 : ℂ) 1, ENNReal.ofReal (‖w‖ ^ (-α)) := by
      calc
        ∫⁻ q in S, ENNReal.ofReal (q.1 ^ (-α + 1))
            = ∫⁻ q in polarCoord.target,
                S.indicator (fun q : ℝ × ℝ ↦ ENNReal.ofReal (q.1 ^ (-α + 1))) q := by
              rw [setLIntegral_indicator (measurableSet_Ioo.prod measurableSet_Ioo),
                inter_eq_left.mpr hS_sub]
        _ ≤ ∫⁻ q in polarCoord.target,
              ENNReal.ofReal q.1 •
                (ball (1 : ℂ) 1).indicator (fun w : ℂ ↦ ENNReal.ofReal (‖w‖ ^ (-α)))
                  (Complex.polarCoord.symm q) := by
              refine setLIntegral_mono' polarCoord.open_target.measurableSet fun q _ ↦ ?_
              by_cases hqS : q ∈ S
              · rw [indicator_of_mem hqS, indicator_of_mem (hS_maps q hqS), smul_eq_mul,
                  Complex.norm_polarCoord_symm, abs_of_pos hqS.1.1,
                  ← ENNReal.ofReal_mul hqS.1.1.le,
                  show q.1 * q.1 ^ (-α) = q.1 ^ (-α + 1) by
                    rw [Real.rpow_add hqS.1.1, Real.rpow_one, mul_comm]]
              · rw [indicator_of_notMem hqS]; exact bot_le
        _ = ∫⁻ w in ball (1 : ℂ) 1, ENNReal.ofReal (‖w‖ ^ (-α)) := by
              rw [Complex.lintegral_comp_polarCoord_symm,
                lintegral_indicator isOpen_ball.measurableSet]
    exact hle.trans_lt hfin
  rw [Measure.volume_eq_prod, ← Measure.prod_restrict] at hlow_lt
  have hm : Measurable (fun q : ℝ × ℝ ↦ ENNReal.ofReal (q.1 ^ (-α + 1))) :=
    ENNReal.measurable_ofReal.comp (measurable_fst.pow_const _)
  rw [lintegral_prod _ hm.aemeasurable] at hlow_lt
  simp_rw [lintegral_const, Measure.restrict_apply_univ, Real.volume_Ioo, sub_neg_eq_add] at hlow_lt
  have hmul_const : ∫⁻ r in Ioo (0 : ℝ) 1,
      ENNReal.ofReal (r ^ (-α + 1)) * ENNReal.ofReal (Real.pi / 3 + Real.pi / 3) =
      (∫⁻ r in Ioo (0 : ℝ) 1, ENNReal.ofReal (r ^ (-α + 1))) *
        ENNReal.ofReal (Real.pi / 3 + Real.pi / 3) :=
    lintegral_mul_const _ (ENNReal.measurable_ofReal.comp (measurable_id.pow_const _))
  rw [hmul_const] at hlow_lt
  have hpi3 : ENNReal.ofReal (Real.pi / 3 + Real.pi / 3) ≠ 0 :=
    (ENNReal.ofReal_pos.mpr (by linarith [Real.pi_pos])).ne'
  have hrad_lt : ∫⁻ r in Ioo (0 : ℝ) 1, ENNReal.ofReal (r ^ (-α + 1)) < ∞ := by
    by_contra htop
    rw [not_lt, top_le_iff] at htop
    rw [htop, ENNReal.top_mul hpi3] at hlow_lt
    exact lt_irrefl ⊤ hlow_lt
  have hrad_int : IntegrableOn (fun r : ℝ ↦ r ^ (-α + 1)) (Ioo (0 : ℝ) 1) volume := by
    refine ⟨(measurable_id.pow_const _).aestronglyMeasurable, ?_⟩
    rw [hasFiniteIntegral_def]
    refine (setLIntegral_congr_fun measurableSet_Ioo fun r hr ↦ ?_).trans_lt hrad_lt
    rw [← ofReal_norm, Real.norm_of_nonneg (Real.rpow_nonneg hr.1.le _)]
  have hlt := (intervalIntegral.integrableOn_Ioo_rpow_iff zero_lt_one).mp hrad_int
  linarith

/-- **Sharp membership threshold for power functions in $A^p(\mathbb{D})$ ($0 < p < \infty$)**:
`MemLp (fun z ↦ (1 - z) ^ (-s)) (ENNReal.ofReal p) diskAreaMeasure ↔ p * s.re < 2`. -/
theorem memLp_one_sub_cpow_iff {p : ℝ} (hp : 0 < p) (s : ℂ) :
    MemLp (fun z : ℂ ↦ (1 - z) ^ (-s)) (ENNReal.ofReal p) diskAreaMeasure ↔ p * s.re < 2 := by
  have hp_ne : ENNReal.ofReal p ≠ 0 := (ENNReal.ofReal_pos.mpr hp).ne'
  have hsm : AEStronglyMeasurable (fun z : ℂ ↦ (1 - z) ^ (-s)) diskAreaMeasure :=
    aestronglyMeasurable_diskAreaMeasure_of_continuousOn
      (differentiableOn_one_sub_cpow_neg s).continuousOn
  have hsub_iff :
      IntegrableOn (fun w : ℂ ↦ ‖w‖ ^ (-(p * s.re))) (ball (1 : ℂ) 1) volume ↔
        IntegrableOn (fun z : ℂ ↦ ‖1 - z‖ ^ (-(p * s.re))) (ball (0 : ℂ) 1) volume := by
    have hmp : MeasurePreserving (fun z : ℂ ↦ 1 - z) volume volume := by
      have hneg := (unitCircleLIE (-1) (by simp)).measurePreserving
      have hadd := MeasureTheory.measurePreserving_add_left (volume : Measure ℂ) (1 : ℂ)
      convert hadd.comp hneg using 1
      ext z; simp [unitCircleLIE, sub_eq_add_neg]
    have hemb : MeasurableEmbedding (fun z : ℂ ↦ 1 - z) :=
      (Homeomorph.subLeft (1 : ℂ)).measurableEmbedding
    have hpre : (fun z : ℂ ↦ 1 - z) ⁻¹' ball (1 : ℂ) 1 = ball (0 : ℂ) 1 := by
      ext z; simp [mem_ball, dist_eq_norm]
    rw [IntegrableOn, ← hpre]
    exact (hmp.integrableOn_comp_preimage hemb).symm
  constructor
  · intro hmem
    have hint := hmem.integrable_norm_rpow hp_ne ENNReal.ofReal_ne_top
    rw [ENNReal.toReal_ofReal hp.le, integrable_diskAreaMeasure_iff] at hint
    set c : ℝ := Real.exp (-|s.im| * (Real.pi / 2)) ^ p
    have hc_pos : 0 < c := Real.rpow_pos_of_pos (Real.exp_pos _) p
    have hlow_int : IntegrableOn (fun z : ℂ ↦ ‖1 - z‖ ^ (-(p * s.re))) (ball (0 : ℂ) 1) volume := by
      refine (hint.const_mul c⁻¹).mono'
        (((continuous_const.sub continuous_id).norm.measurable.pow_const _).aestronglyMeasurable)
        ?_
      filter_upwards [ae_restrict_mem isOpen_ball.measurableSet] with z hz
      have hbd := (norm_one_sub_cpow_neg_bounds s hz).1
      have h1z_pos : 0 < ‖1 - z‖ :=
        norm_pos_iff.mpr (slitPlane_ne_zero (one_sub_mem_slitPlane_pos hz))
      rw [Real.norm_of_nonneg (Real.rpow_nonneg h1z_pos.le _)]
      have hpow : c * ‖1 - z‖ ^ (-(p * s.re)) ≤ ‖(1 - z) ^ (-s)‖ ^ p := by
        calc
          c * ‖1 - z‖ ^ (-(p * s.re))
              = (Real.exp (-|s.im| * (Real.pi / 2)) * ‖1 - z‖ ^ (-s.re)) ^ p := by
                rw [Real.mul_rpow (Real.exp_pos _).le (Real.rpow_nonneg h1z_pos.le _),
                  ← Real.rpow_mul h1z_pos.le, mul_comm (-s.re) p, mul_neg]
          _ ≤ ‖(1 - z) ^ (-s)‖ ^ p :=
                Real.rpow_le_rpow (mul_nonneg (Real.exp_pos _).le (Real.rpow_nonneg h1z_pos.le _))
                  hbd hp.le
      calc
        ‖1 - z‖ ^ (-(p * s.re)) = c⁻¹ * (c * ‖1 - z‖ ^ (-(p * s.re))) := by
          rw [inv_mul_cancel_left₀ hc_pos.ne']
        _ ≤ c⁻¹ * ‖(1 - z) ^ (-s)‖ ^ p :=
          mul_le_mul_of_nonneg_left hpow (inv_nonneg.mpr hc_pos.le)
    by_contra hge
    push Not at hge
    exact not_integrableOn_norm_rpow_ball_one_of_le hge (hsub_iff.mpr hlow_int)
  · intro hs
    rw [← integrable_norm_rpow_iff hsm hp_ne ENNReal.ofReal_ne_top, ENNReal.toReal_ofReal hp.le,
      integrable_diskAreaMeasure_iff]
    set C : ℝ := Real.exp (|s.im| * (Real.pi / 2)) ^ p
    have hbase : IntegrableOn (fun z : ℂ ↦ ‖1 - z‖ ^ (-(p * s.re))) (ball (0 : ℂ) 1) volume :=
      hsub_iff.mp (integrableOn_norm_rpow_ball_one_of_lt hs)
    refine (hbase.const_mul C).mono'
      (((differentiableOn_one_sub_cpow_neg s).continuousOn.norm.rpow_const
        fun _ _ ↦ Or.inr hp.le).aestronglyMeasurable isOpen_ball.measurableSet) ?_
    filter_upwards [ae_restrict_mem isOpen_ball.measurableSet] with z hz
    have hbd := (norm_one_sub_cpow_neg_bounds s hz).2
    have h1z_pos : 0 < ‖1 - z‖ :=
      norm_pos_iff.mpr (slitPlane_ne_zero (one_sub_mem_slitPlane_pos hz))
    rw [Real.norm_of_nonneg (Real.rpow_nonneg (norm_nonneg _) _)]
    calc
      ‖(1 - z) ^ (-s)‖ ^ p
          ≤ (Real.exp (|s.im| * (Real.pi / 2)) * ‖1 - z‖ ^ (-s.re)) ^ p :=
            Real.rpow_le_rpow (norm_nonneg _) hbd hp.le
      _ = C * ‖1 - z‖ ^ (-(p * s.re)) := by
            rw [Real.mul_rpow (Real.exp_pos _).le (Real.rpow_nonneg h1z_pos.le _),
              ← Real.rpow_mul h1z_pos.le, mul_comm (-s.re) p, mul_neg]

/-- The Bergman-space element `z ↦ (1 - z) ^ (-s)` in `DiskBergmanSpace p` for any
`0 < p < ∞` and `s : ℂ` with `p * s.re < 2`. -/
def powerSubOneOfPos (p : ℝ) (hp : 0 < p) (s : ℂ) (hs : p * s.re < 2) :
    DiskBergmanSpace p :=
  mkOfDifferentiableOn p (fun z : ℂ ↦ (1 - z) ^ (-s))
    (differentiableOn_one_sub_cpow_neg s) ((memLp_one_sub_cpow_iff hp s).mpr hs)

/-- Definitional expansion of `DiskBergmanSpace.powerSubOneOfPos`. -/
theorem powerSubOneOfPos_def (p : ℝ) (hp : 0 < p) (s : ℂ) (hs : p * s.re < 2) (z : ℂ) :
    powerSubOneOfPos p hp s hs z = (ball (0 : ℂ) 1).indicator (fun w : ℂ ↦ (1 - w) ^ (-s)) z :=
  rfl

/-- On `ball 0 1`, `powerSubOneOfPos p hp s hs` evaluates to `(1 - z) ^ (-s)`. -/
@[simp, grind =]
theorem powerSubOneOfPos_apply_of_mem (p : ℝ) (hp : 0 < p) (s : ℂ) (hs : p * s.re < 2)
    {z : ℂ} (hz : z ∈ ball (0 : ℂ) 1) :
    powerSubOneOfPos p hp s hs z = (1 - z) ^ (-s) := by
  rw [powerSubOneOfPos_def, indicator_of_mem hz]

/-- Outside `ball 0 1`, `powerSubOneOfPos p hp s hs` vanishes. -/
@[grind =]
theorem powerSubOneOfPos_apply_of_notMem (p : ℝ) (hp : 0 < p) (s : ℂ) (hs : p * s.re < 2)
    {z : ℂ} (hz : z ∉ ball (0 : ℂ) 1) :
    powerSubOneOfPos p hp s hs z = 0 := by
  rw [powerSubOneOfPos_def, indicator_of_notMem hz]

end PowerFunctionsPos

end DiskBergmanSpace

end Complex
