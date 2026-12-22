module

public import PaperLib.NumberTheory.Equidistribution.TorusOrbit
public import Mathlib.Analysis.Polynomial.MahlerMeasure

import PaperLib.Analysis.Fourier.LogPotentialEnergy
import PaperLib.NumberTheory.Equidistribution.AlgebraicRootEnergy
import TauCeti.Analysis.Fourier.FourierCoeffOn
import TauCeti.NumberTheory.Height.Absolute

/-!
# Quantitative One-Dimensional Equidistribution and Shifted Circle Logarithms

This module develops quantitative Galois-orbit equidistribution on $\mathbb{C}^\times$ (following
C. D'Andrea, M. Narváez-Clauss, and M. Sombra, *Algebra & Number Theory* **11** (2017), no. 7,
1627–1654) together with the harmonic-analytic regularity and Jensen integral identities of the
ray-invariant shifted circle logarithm kernel, unconditional special cases, and a large-height
sharpness counterexample, all proved under standard Lean axioms:

- **Ray-invariant shifted circle logarithm kernel (`shiftedCircleLog`)**:
  for $c \in \mathbb{C}$ with $1 < \|c\|$, we establish logarithmic-polar Lipschitz regularity
  with constant $2\pi / (\|c\| - 1)$, $C^2$ smoothness of
  `circleAngularProfile (shiftedCircleLog c)`, Jensen's circle-integral evaluation
  $\int_{\mathbb{R}/\mathbb{Z}} \log \|c + e^{2\pi i \theta}\| \, d\theta = \log \|c\|$, the exact
  angular-derivative Fourier $\ell^1$ evaluation
  `angularDerivFourierL1 (shiftedCircleLog c) = 2 * π / (|c| - 1)` for real shifts $|c| > 1$, and
  the annular radial perturbation bound `abs_log_norm_add_sub_shiftedCircleLog_le` for $|c| \ge 2$
  and $2/3 < \|z\| < 3/2$.
- **Unconditional base cases and sharpness witness**:
  exact evaluations `circleAngularProfile_log_norm` and `angularDerivFourierL1_log_norm` for the
  radial observable $z \mapsto \log \|z\|$, unconditional verification of the quantitative bound
  on nonzero rationals of height at most $1$ (`quantitative_bound_rat_log_norm`, instantiated at
  $2$ in `quantitative_bound_two_log_norm`), together with
  `exists_large_height_violating_quantitative_bound` showing that dropping `absLogHeight₁ ξ ≤ 1`
  invalidates the bound at $\xi = 2^{100}$.
- **Quantitative equidistribution theorem and corollaries**:
  unconditional proof of `dandrea_narvaez_sombra_one_dim`, its integer-polynomial Mahler-measure
  formulation `dandrea_narvaez_sombra_int_poly`, and its explicit specializations
  `dandrea_narvaez_sombra_shiftedCircleLog_one_dim` and
  `dandrea_narvaez_sombra_shiftedCircleLog_int_poly` with prefactor $36\pi / (|c| - 1)$.

## Main declarations

- `TorusEquidistribution.shiftedCircleLog`,
  `TorusEquidistribution.isLogPolarLipschitzWith_shiftedCircleLog`,
  `TorusEquidistribution.contDiff_circleAngularProfile_shiftedCircleLog`,
  `TorusEquidistribution.integral_shiftedCircleLog_eq_log_norm`,
  `TorusEquidistribution.angularDerivFourierL1_shiftedCircleLog_ofReal`,
  `TorusEquidistribution.abs_log_norm_add_sub_shiftedCircleLog_le`: regularity, Jensen average,
  exact Fourier $\ell^1$ norm, and radial perturbation estimate for `shiftedCircleLog`.
- `TorusEquidistribution.quantitative_bound_rat_log_norm`,
  `TorusEquidistribution.quantitative_bound_two_log_norm`,
  `TorusEquidistribution.exists_large_height_violating_quantitative_bound`: unconditional base
  cases and sharpness counterexample under standard Lean axioms.
- `TorusEquidistribution.dandrea_narvaez_sombra_one_dim`: quantitative 1D Galois-orbit
  equidistribution theorem.
- `TorusEquidistribution.dandrea_narvaez_sombra_int_poly`,
  `TorusEquidistribution.dandrea_narvaez_sombra_shiftedCircleLog_one_dim`,
  `TorusEquidistribution.dandrea_narvaez_sombra_shiftedCircleLog_int_poly`: Mahler-measure and
  shifted-circle-logarithm corollaries.

## Source correspondence

- `sec:torus-quant`: module overview of quantitative one-dimensional equidistribution and shifted
  circle logarithms.
- `def:torus-quant-shifted-log`: `TorusEquidistribution.shiftedCircleLog`,
  `TorusEquidistribution.shiftedCircleLog_def`, `TorusEquidistribution.shiftedCircleLog_apply`,
  `TorusEquidistribution.shiftedCircleLog_of_norm_eq_one`,
  `TorusEquidistribution.shiftedCircleLog_mul_ofReal_pos`.
- `thm:torus-quant-shifted-log-regularity`:
  `TorusEquidistribution.isLogPolarLipschitzWith_shiftedCircleLog`,
  `TorusEquidistribution.contDiff_circleAngularProfile_shiftedCircleLog`,
  `TorusEquidistribution.integral_shiftedCircleLog_eq_log_norm`,
  `TorusEquidistribution.angularDerivFourierL1_shiftedCircleLog_ofReal`,
  `TorusEquidistribution.abs_log_norm_add_sub_shiftedCircleLog_le`.
- `prop:torus-quant-base-and-sharpness`:
  `TorusEquidistribution.circleAngularProfile_log_norm_apply`,
  `TorusEquidistribution.circleAngularProfile_log_norm`,
  `TorusEquidistribution.angularDerivFourierL1_log_norm`,
  `TorusEquidistribution.quantitative_bound_rat_log_norm`,
  `TorusEquidistribution.quantitative_bound_two_log_norm`,
  `TorusEquidistribution.exists_large_height_violating_quantitative_bound`.
- `thm:torus-quant-dns`: `TorusEquidistribution.dandrea_narvaez_sombra_one_dim`.
- `cor:torus-quant-dns-corollaries`: `TorusEquidistribution.dandrea_narvaez_sombra_int_poly`,
  `TorusEquidistribution.dandrea_narvaez_sombra_shiftedCircleLog_one_dim`,
  `TorusEquidistribution.dandrea_narvaez_sombra_shiftedCircleLog_int_poly`.

## References

- C. D'Andrea, M. Narváez-Clauss, and M. Sombra, *Quantitative equidistribution of Galois orbits of
  small points in the $N$-dimensional torus*, Algebra & Number Theory **11** (2017), no. 7,
  1627–1654.
- C. Favre and J. Rivera-Letelier, *Équidistribution quantitative des points de petite hauteur sur
  la droite projective*, Math. Ann. **335** (2006), 311–361.
* Piyush Kumar Jha, R. Thangadurai, *On Lehmer's Problem*, arXiv:2610.33631 (2026) (source
  licensed under CC BY 4.0).
-/

public section

open MeasureTheory Polynomial

namespace TorusEquidistribution

/-! ### Ray-invariant shifted circle logarithm kernel and Fourier regularity -/

section ShiftedCircleLog

/-- Ray-invariant shifted circle logarithm
$\mathrm{shiftedCircleLog}(c, z) = \log \|c + z / \|z\|\|$ for $c, z \in \mathbb{C}$. -/
noncomputable def shiftedCircleLog (c : ℂ) (z : ℂ) : ℝ :=
  Real.log ‖c + z / ‖z‖‖

/-- Definitional formula for `TorusEquidistribution.shiftedCircleLog`. -/
theorem shiftedCircleLog_def (c : ℂ) :
    shiftedCircleLog c = fun z : ℂ ↦ Real.log ‖c + z / ‖z‖‖ :=
  (rfl)

@[simp, grind =]
theorem shiftedCircleLog_apply (c z : ℂ) :
    shiftedCircleLog c z = Real.log ‖c + z / ‖z‖‖ :=
  (rfl)

/-- On the unit circle $\|z\| = 1$, `shiftedCircleLog c z` equals $\log \|c + z\|$. -/
theorem shiftedCircleLog_of_norm_eq_one {c z : ℂ} (hz : ‖z‖ = 1) :
    shiftedCircleLog c z = Real.log ‖c + z‖ := by
  rw [shiftedCircleLog_apply, hz, Complex.ofReal_one, div_one]

/-- Positive radial scaling leaves `shiftedCircleLog c` invariant. -/
theorem shiftedCircleLog_mul_ofReal_pos (c : ℂ) {r : ℝ} (hr : 0 < r) (z : ℂ) :
    shiftedCircleLog c ((r : ℂ) * z) = shiftedCircleLog c z := by
  rcases eq_or_ne z 0 with rfl | _hz
  · simp [shiftedCircleLog_apply]
  · have hr_ne : (r : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hr.ne'
    have hnorm : ‖(r : ℂ) * z‖ = r * ‖z‖ := by
      rw [norm_mul, Complex.norm_of_nonneg hr.le]
    rw [shiftedCircleLog_apply, shiftedCircleLog_apply, hnorm, Complex.ofReal_mul,
      mul_div_mul_left _ _ hr_ne]

private lemma abs_log_sub_log_le_div {m a b : ℝ} (hm : 0 < m) (ha : m ≤ a) (hb : m ≤ b) :
    |Real.log a - Real.log b| ≤ |a - b| / m := by
  have aux : ∀ {x y : ℝ}, m ≤ x → x ≤ y → |Real.log y - Real.log x| ≤ |y - x| / m := by
    intro x y hx hxy
    have hx_pos : 0 < x := hm.trans_le hx
    have hy_pos : 0 < y := hx_pos.trans_le hxy
    have hlog_nonneg : 0 ≤ Real.log y - Real.log x :=
      sub_nonneg.mpr (Real.log_le_log hx_pos hxy)
    rw [abs_of_nonneg hlog_nonneg, abs_of_nonneg (sub_nonneg.mpr hxy),
      ← Real.log_div hy_pos.ne' hx_pos.ne']
    have h1 : Real.log (y / x) ≤ y / x - 1 :=
      Real.log_le_sub_one_of_pos (div_pos hy_pos hx_pos)
    have h2 : y / x - 1 = (y - x) / x := by field_simp [hx_pos.ne']
    exact (h1.trans_eq h2).trans (div_le_div_of_nonneg_left (sub_nonneg.mpr hxy) hm hx)
  rcases le_total a b with hab | hba
  · rw [abs_sub_comm (Real.log a), abs_sub_comm a]
    exact aux ha hab
  · exact aux hb hba

/-- **Logarithmic-polar Lipschitz bound for `shiftedCircleLog`.** When $1 < \|c\|$,
`shiftedCircleLog c` is $(2\pi / (\|c\| - 1))$-Lipschitz with respect to `logPolarDist` on
$\mathbb{C}^\times$. -/
theorem isLogPolarLipschitzWith_shiftedCircleLog {c : ℂ} (hc : 1 < ‖c‖) :
    IsLogPolarLipschitzWith (2 * Real.pi / (‖c‖ - 1)) (shiftedCircleLog c) := by
  have hcm1 : 0 < ‖c‖ - 1 := sub_pos.mpr hc
  rw [isLogPolarLipschitzWith_iff]
  refine ⟨by positivity, fun z w hz hw ↦ ?_⟩
  set u : ℂ := z / ‖z‖
  set v : ℂ := w / ‖w‖
  have hu_norm : ‖u‖ = 1 := by
    simp [u, norm_ne_zero_iff.mpr hz]
  have hv_norm : ‖v‖ = 1 := by
    simp [v, norm_ne_zero_iff.mpr hw]
  have hcu : ‖c‖ - 1 ≤ ‖c + u‖ := by
    have h := norm_sub_norm_le c (-u)
    simpa [sub_neg_eq_add, hu_norm] using h
  have hcv : ‖c‖ - 1 ≤ ‖c + v‖ := by
    have h := norm_sub_norm_le c (-v)
    simpa [sub_neg_eq_add, hv_norm] using h
  calc |shiftedCircleLog c z - shiftedCircleLog c w|
      = |Real.log ‖c + u‖ - Real.log ‖c + v‖| := rfl
    _ ≤ |‖c + u‖ - ‖c + v‖| / (‖c‖ - 1) := abs_log_sub_log_le_div hcm1 hcu hcv
    _ ≤ ‖(c + u) - (c + v)‖ / (‖c‖ - 1) :=
        div_le_div_of_nonneg_right (abs_norm_sub_norm_le _ _) hcm1.le
    _ = ‖u - v‖ / (‖c‖ - 1) := by rw [add_sub_add_left_eq_sub]
    _ ≤ (2 * Real.pi * logPolarDist z w) / (‖c‖ - 1) :=
        div_le_div_of_nonneg_right (norm_div_norm_sub_le_two_pi_mul_logPolarDist hz hw) hcm1.le
    _ = (2 * Real.pi / (‖c‖ - 1)) * logPolarDist z w := by ring

private lemma norm_exp_two_pi_I_mul (t : ℝ) :
    ‖Complex.exp (2 * Real.pi * Complex.I * t)‖ = 1 := by
  rw [show (2 * (Real.pi : ℂ) * Complex.I * t) = ((2 * Real.pi * t : ℝ) : ℂ) * Complex.I by
    push_cast; ring]
  exact Complex.norm_exp_ofReal_mul_I _

/-- **$C^2$ smoothness of the angular profile of `shiftedCircleLog`.** For $1 < \|c\|$,
`circleAngularProfile (shiftedCircleLog c)` is $C^2$ on $\mathbb{R}$. -/
theorem contDiff_circleAngularProfile_shiftedCircleLog {c : ℂ} (hc : 1 < ‖c‖) :
    ContDiff ℝ 2 (circleAngularProfile (shiftedCircleLog c)) := by
  let w : ℝ → ℂ := fun t ↦ c + Complex.exp (2 * Real.pi * Complex.I * t)
  have hw_contDiff : ContDiff ℝ 2 w := contDiff_const.add
    (Complex.contDiff_exp.comp (contDiff_const.mul Complex.ofRealCLM.contDiff))
  let q : ℝ → ℝ := fun t ↦ (w t).re ^ 2 + (w t).im ^ 2
  have hq_contDiff : ContDiff ℝ 2 q :=
    ((Complex.reCLM.contDiff.comp hw_contDiff).pow 2).add
      ((Complex.imCLM.contDiff.comp hw_contDiff).pow 2)
  have hq_eq : ∀ t : ℝ, q t = ‖w t‖ ^ 2 := fun t ↦ by
    dsimp only [q]; rw [Complex.sq_norm, Complex.normSq_apply]; ring
  have hq_pos : ∀ t : ℝ, 0 < q t := fun t ↦ by
    have hwnorm : 0 < ‖w t‖ := by
      have h := norm_sub_norm_le c (-Complex.exp (2 * Real.pi * Complex.I * t))
      rw [sub_neg_eq_add, norm_neg, norm_exp_two_pi_I_mul] at h; linarith
    rw [hq_eq t]; positivity
  have hprofile_eq : circleAngularProfile (shiftedCircleLog c) =
      fun t : ℝ ↦ (1 / 2 : ℝ) * Real.log (q t) := by
    ext t
    rw [circleAngularProfile_apply, shiftedCircleLog_of_norm_eq_one (norm_exp_two_pi_I_mul t)]
    have hnorm_eq : ‖w t‖ = Real.sqrt (q t) := by rw [hq_eq t, Real.sqrt_sq (norm_nonneg _)]
    change Real.log ‖w t‖ = (1 / 2 : ℝ) * Real.log (q t)
    rw [hnorm_eq, Real.log_sqrt (hq_pos t).le, div_eq_inv_mul, one_div]
  rw [hprofile_eq]
  refine contDiff_const.mul (contDiff_iff_contDiffAt.mpr fun t ↦ ?_)
  exact (Real.contDiffAt_log.mpr (hq_pos t).ne').comp t hq_contDiff.contDiffAt

/-- **Jensen circle average for `shiftedCircleLog`.** When $1 < \|c\|$, integrating
`shiftedCircleLog c (fourier 1 θ)` over `UnitAddCircle` gives $\log \|c\|$. -/
theorem integral_shiftedCircleLog_eq_log_norm {c : ℂ} (hc : 1 < ‖c‖) :
    ∫ θ : UnitAddCircle, shiftedCircleLog c (AddCircle.fourier 1 θ) = Real.log ‖c‖ := by
  have hpre := AddCircle.intervalIntegral_preimage (T := (1 : ℝ)) 0
    (fun θ : UnitAddCircle ↦ shiftedCircleLog c (AddCircle.fourier 1 θ))
  rw [zero_add] at hpre
  rw [← hpre]
  have hint_eq : (∫ t in (0 : ℝ)..1, shiftedCircleLog c (AddCircle.fourier 1 (t : UnitAddCircle))) =
      ∫ t in (0 : ℝ)..1, Real.log ‖Polynomial.eval (circleMap 0 1 (2 * Real.pi * t))
        (X + C c : ℂ[X])‖ := by
    refine intervalIntegral.integral_congr fun t _ ↦ ?_
    have hnorm : ‖(AddCircle.fourier 1 (t : UnitAddCircle) : ℂ)‖ = 1 := by
      rw [AddCircle.fourier_apply]; exact Circle.norm_coe _
    rw [shiftedCircleLog_of_norm_eq_one hnorm]
    congr 2
    simp only [AddCircle.fourier_coe_apply, Complex.ofReal_one, div_one, circleMap, zero_add,
        one_mul,
      Polynomial.eval_add, Polynomial.eval_X, Polynomial.eval_C, add_comm c]
    congr 2; push_cast; ring
  rw [hint_eq]
  have hcomp := intervalIntegral.integral_comp_mul_left
    (fun θ : ℝ ↦ Real.log ‖Polynomial.eval (circleMap 0 1 θ) (X + C c : ℂ[X])‖)
    (a := (0 : ℝ)) (b := 1) (mul_ne_zero two_ne_zero Real.pi_ne_zero)
  simp only [mul_zero, mul_one] at hcomp
  rw [hcomp]
  have hmah := Polynomial.logMahlerMeasure_X_add_C c
  have hpos_log : Real.posLog ‖c‖ = Real.log ‖c‖ :=
    Real.posLog_eq_log (by rw [abs_of_pos (zero_lt_one.trans hc)]; exact hc.le)
  rwa [Polynomial.logMahlerMeasure_def, Real.circleAverage_def, hpos_log] at hmah

private lemma deriv_circleAngularProfile_shiftedCircleLog_ofReal {c : ℝ} (hc : 1 < |c|) (t : ℝ) :
    deriv (circleAngularProfile (shiftedCircleLog (c : ℂ))) t =
      -2 * Real.pi * c * Real.sin (2 * Real.pi * t) /
        (c ^ 2 + 2 * c * Real.cos (2 * Real.pi * t) + 1) := by
  let q : ℝ → ℝ := fun s ↦ c ^ 2 + 2 * c * Real.cos (2 * Real.pi * s) + 1
  have hq_pos : ∀ s : ℝ, 0 < q s := fun s ↦ by
    have hcos : -|c| ≤ c * Real.cos (2 * Real.pi * s) := neg_le_of_abs_le (by
      rw [abs_mul]; exact mul_le_of_le_one_right (abs_nonneg c) (Real.abs_cos_le_one _))
    have hsq : (|c| - 1) ^ 2 ≤ q s := by
      dsimp only [q]; have hc2 : |c| ^ 2 = c ^ 2 := sq_abs c; linarith
    exact lt_of_lt_of_le (pow_pos (sub_pos.mpr hc) 2) hsq
  have hprofile_eq : circleAngularProfile (shiftedCircleLog (c : ℂ)) =
      fun s : ℝ ↦ (1 / 2 : ℝ) * Real.log (q s) := by
    ext s
    rw [circleAngularProfile_apply, shiftedCircleLog_of_norm_eq_one (norm_exp_two_pi_I_mul s)]
    have hexp_eq : Complex.exp (2 * Real.pi * Complex.I * s) =
        (Real.cos (2 * Real.pi * s) : ℂ) + (Real.sin (2 * Real.pi * s) : ℂ) * Complex.I := by
      rw [show (2 * (Real.pi : ℂ) * Complex.I * s) = ((2 * Real.pi * s : ℝ) : ℂ) * Complex.I by
        push_cast; ring, Complex.exp_mul_I, Complex.ofReal_cos, Complex.ofReal_sin]
    have hadd : (c : ℂ) + ((Real.cos (2 * Real.pi * s) : ℂ) +
        (Real.sin (2 * Real.pi * s) : ℂ) * Complex.I) =
        ((c + Real.cos (2 * Real.pi * s) : ℝ) : ℂ) +
          (Real.sin (2 * Real.pi * s) : ℂ) * Complex.I := by push_cast; ring
    have hnorm_sq : ‖((c + Real.cos (2 * Real.pi * s) : ℝ) : ℂ) +
        (Real.sin (2 * Real.pi * s) : ℂ) * Complex.I‖ ^ 2 = q s := by
      rw [← Complex.normSq_eq_norm_sq, Complex.normSq_add_mul_I]
      dsimp only [q]; linear_combination Real.cos_sq_add_sin_sq (2 * Real.pi * s)
    rw [hexp_eq, hadd, ← Real.sqrt_sq (norm_nonneg _), hnorm_sq,
      Real.log_sqrt (hq_pos s).le, one_div, div_eq_inv_mul]
  rw [hprofile_eq]
  have hd_inner : HasDerivAt (fun s : ℝ ↦ 2 * Real.pi * s) (2 * Real.pi) t := by
    simpa using (hasDerivAt_id t).const_mul (2 * Real.pi)
  have hd_cos : HasDerivAt (fun s : ℝ ↦ Real.cos (2 * Real.pi * s))
      (-Real.sin (2 * Real.pi * t) * (2 * Real.pi)) t :=
    (Real.hasDerivAt_cos (2 * Real.pi * t)).comp t hd_inner
  have hd_q : HasDerivAt q (-4 * Real.pi * c * Real.sin (2 * Real.pi * t)) t := by
    have h1 := ((hasDerivAt_const t (c ^ 2)).add (hd_cos.const_mul (2 * c))).add
      (hasDerivAt_const t 1)
    convert h1 using 1; ring
  have hd_log : HasDerivAt (fun s : ℝ ↦ (1 / 2 : ℝ) * Real.log (q s))
      ((1 / 2 : ℝ) * ((-4 * Real.pi * c * Real.sin (2 * Real.pi * t)) / q t)) t :=
    (hd_q.log (hq_pos t).ne').const_mul (1 / 2)
  rw [hd_log.deriv]; ring

private noncomputable def shiftedCircleFourierCoeff (c : ℝ) : ℤ → ℂ
  | Int.ofNat 0 => 0
  | Int.ofNat (k + 1) => (Real.pi * Complex.I) * (-1 : ℂ) ^ k * ((c : ℂ)⁻¹) ^ (k + 1)
  | Int.negSucc k => -(Real.pi * Complex.I) * (-1 : ℂ) ^ k * ((c : ℂ)⁻¹) ^ (k + 1)

private lemma shiftedCircleFourierCoeff_zero (c : ℝ) :
    shiftedCircleFourierCoeff c 0 = 0 :=
  rfl

private lemma shiftedCircleFourierCoeff_pos (c : ℝ) (k : ℕ) :
    shiftedCircleFourierCoeff c ((k : ℤ) + 1) =
      (Real.pi * Complex.I) * (-1 : ℂ) ^ k * ((c : ℂ)⁻¹) ^ (k + 1) := by
  change shiftedCircleFourierCoeff c ((k + 1 : ℕ) : ℤ) = _; rfl

private lemma shiftedCircleFourierCoeff_neg (c : ℝ) (k : ℕ) :
    shiftedCircleFourierCoeff c (-((k : ℤ) + 1)) =
      -(Real.pi * Complex.I) * (-1 : ℂ) ^ k * ((c : ℂ)⁻¹) ^ (k + 1) := by
  rw [← Int.negSucc_eq]; rfl

private lemma hasSum_shiftedCircleFourierCoeff {c : ℝ} (hc : 1 < |c|) (x : UnitAddCircle) :
    HasSum (fun n : ℤ ↦ AddCircle.fourier n x • shiftedCircleFourierCoeff c n)
      (angularDerivOnCircle (shiftedCircleLog (c : ℂ)) x) := by
  have hc_pos : 0 < |c| := zero_lt_one.trans hc
  have hc_cne : (c : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr (abs_pos.mp hc_pos)
  have hinv_lt : |c|⁻¹ < 1 := inv_lt_one_of_one_lt₀ hc
  obtain ⟨t, rfl⟩ := QuotientAddGroup.mk'_surjective (AddSubgroup.zmultiples (1 : ℝ)) x
  change HasSum (fun n : ℤ ↦ AddCircle.fourier n
      (t : UnitAddCircle) • shiftedCircleFourierCoeff c n)
    (angularDerivOnCircle (shiftedCircleLog (c : ℂ)) (t : UnitAddCircle))
  let u : ℂ := AddCircle.fourier 1 (t : UnitAddCircle)
  let v : ℂ := AddCircle.fourier (-1) (t : UnitAddCircle)
  have hu_norm : ‖u‖ = 1 := by simp [u, AddCircle.fourier_apply, Circle.norm_coe]
  have hv_norm : ‖v‖ = 1 := by simp [v, AddCircle.fourier_apply, Circle.norm_coe]
  have hw_cne : ∀ w : ℂ, ‖w‖ = 1 → (c : ℂ) + w ≠ 0 := fun w hw h0 ↦ by
    have h1 := congrArg norm (eq_neg_of_add_eq_zero_left h0)
    rw [Complex.norm_real, Real.norm_eq_abs, norm_neg, hw] at h1; linarith
  have hwr : ∀ w : ℂ, ‖w‖ = 1 → ‖-(w * (c : ℂ)⁻¹)‖ < 1 := fun w hw ↦ by
    rw [norm_neg, norm_mul, hw, one_mul, norm_inv, Complex.norm_real, Real.norm_eq_abs]
    exact hinv_lt
  have hcu_ne := hw_cne u hu_norm
  have hcv_ne := hw_cne v hv_norm
  have huv : u * v = 1 := by
    simp [u, v, AddCircle.fourier_apply, ← Circle.coe_mul, ← AddCircle.toCircle_add]
  have hgeom_eq : ∀ w : ℂ, (c : ℂ) + w ≠ 0 →
      (w * (c : ℂ)⁻¹) * (1 - -(w * (c : ℂ)⁻¹))⁻¹ = w / ((c : ℂ) + w) := fun w hw ↦ by
    have h1 : 1 - -(w * (c : ℂ)⁻¹) = ((c : ℂ) + w) / (c : ℂ) := by field_simp [hc_cne]; ring
    rw [h1, inv_div]; field_simp [hc_cne, hw]
  have hsum_pos : HasSum (fun k : ℕ ↦ AddCircle.fourier ((k : ℤ) + 1) (t : UnitAddCircle) •
        shiftedCircleFourierCoeff c ((k : ℤ) + 1))
      ((Real.pi * Complex.I) * (u / ((c : ℂ) + u))) := by
    have hgeom := (hasSum_geometric_of_norm_lt_one (hwr u hu_norm)).mul_left
      ((Real.pi * Complex.I) * (u * (c : ℂ)⁻¹))
    have hterm : (fun k : ℕ ↦ AddCircle.fourier ((k : ℤ) + 1) (t : UnitAddCircle) •
          shiftedCircleFourierCoeff c ((k : ℤ) + 1)) =
        fun k : ℕ ↦ ((Real.pi * Complex.I) * (u * (c : ℂ)⁻¹)) * (-(u * (c : ℂ)⁻¹)) ^ k := by
      ext k; rw [shiftedCircleFourierCoeff_pos c k, smul_eq_mul]
      have hf : (AddCircle.fourier ((k : ℤ) + 1) (t : UnitAddCircle) : ℂ) = u ^ (k + 1) := by
        rw [← Nat.cast_succ]
        have h := torusEmbed_apply_zpow (fun _ : Fin 1 ↦ (t : UnitAddCircle)) 0
          ((k + 1 : ℕ) : ℤ)
        rw [torusEmbed_apply, zpow_natCast] at h; exact h.symm
      rw [hf, pow_succ, pow_succ]; ring
    rw [← hterm, mul_assoc, hgeom_eq u hcu_ne] at hgeom; exact hgeom
  have hsum_neg : HasSum (fun k : ℕ ↦ AddCircle.fourier (-((k : ℤ) + 1)) (t : UnitAddCircle) •
        shiftedCircleFourierCoeff c (-((k : ℤ) + 1)))
      (-(Real.pi * Complex.I) * (v / ((c : ℂ) + v))) := by
    have hgeom := (hasSum_geometric_of_norm_lt_one (hwr v hv_norm)).mul_left
      (-(Real.pi * Complex.I) * (v * (c : ℂ)⁻¹))
    have hterm : (fun k : ℕ ↦ AddCircle.fourier (-((k : ℤ) + 1)) (t : UnitAddCircle) •
          shiftedCircleFourierCoeff c (-((k : ℤ) + 1))) =
        fun k : ℕ ↦ (-(Real.pi * Complex.I) * (v * (c : ℂ)⁻¹)) * (-(v * (c : ℂ)⁻¹)) ^ k := by
      ext k; rw [shiftedCircleFourierCoeff_neg c k, smul_eq_mul]
      have hf : (AddCircle.fourier (-((k : ℤ) + 1)) (t : UnitAddCircle) : ℂ) = v ^ (k + 1) := by
        have h1 := torusEmbed_apply_zpow (fun _ : Fin 1 ↦ (t : UnitAddCircle)) 0 (-1)
        have h2 := torusEmbed_apply_zpow (fun _ : Fin 1 ↦ (t : UnitAddCircle)) 0
          (-((k : ℤ) + 1))
        simp only [torusEmbed_apply] at h1 h2
        have hv_eq : v = (AddCircle.fourier 1 (t : UnitAddCircle) : ℂ) ^ (-1 : ℤ) := h1.symm
        rw [hv_eq, ← zpow_natCast, ← zpow_mul, ← h2]; congr 1; omega
      rw [hf, pow_succ, pow_succ]; ring
    rw [← hterm, mul_assoc, hgeom_eq v hcv_ne] at hgeom; exact hgeom
  have htot := HasSum.of_add_one_of_neg_add_one
    (f := fun n : ℤ ↦ AddCircle.fourier n (t : UnitAddCircle) • shiftedCircleFourierCoeff c n)
    hsum_pos hsum_neg
  rw [shiftedCircleFourierCoeff_zero c, smul_zero, add_zero] at htot
  let cos_t : ℝ := Real.cos (2 * Real.pi * t)
  let sin_t : ℝ := Real.sin (2 * Real.pi * t)
  have hu_trig : u = (cos_t : ℂ) + (sin_t : ℂ) * Complex.I := by
    simp only [u, AddCircle.fourier_coe_apply, Complex.ofReal_one, div_one]
    rw [show 2 * (Real.pi : ℂ) * Complex.I * (1 : ℤ) * t =
      ((2 * Real.pi * t : ℝ) : ℂ) * Complex.I by push_cast; ring,
      Complex.exp_mul_I, Complex.ofReal_cos, Complex.ofReal_sin]
  have hv_trig : v = (cos_t : ℂ) - (sin_t : ℂ) * Complex.I := by
    apply mul_left_cancel₀ (norm_ne_zero_iff.mp (by rw [hu_norm]; exact one_ne_zero))
    rw [huv, hu_trig]
    have hcs : cos_t ^ 2 + sin_t ^ 2 = 1 := Real.cos_sq_add_sin_sq (2 * Real.pi * t)
    symm
    calc ((cos_t : ℂ) + (sin_t : ℂ) * Complex.I) * ((cos_t : ℂ) - (sin_t : ℂ) * Complex.I)
        = ((cos_t ^ 2 + sin_t ^ 2 : ℝ) : ℂ) := by
          rw [show ((cos_t : ℂ) + (sin_t : ℂ) * Complex.I) *
            ((cos_t : ℂ) - (sin_t : ℂ) * Complex.I) =
            (cos_t : ℂ) ^ 2 - (sin_t : ℂ) ^ 2 * Complex.I ^ 2 by ring, Complex.I_sq]
          push_cast; ring
      _ = 1 := by rw [hcs, Complex.ofReal_one]
  have hprod : ((c : ℂ) + u) * ((c : ℂ) + v) = ((c ^ 2 + 2 * c * cos_t + 1 : ℝ) : ℂ) := by
    have huv_sum : u + v = 2 * (cos_t : ℂ) := by rw [hu_trig, hv_trig]; ring
    calc ((c : ℂ) + u) * ((c : ℂ) + v) = (c : ℂ) ^ 2 + (c : ℂ) * (u + v) + u * v := by ring
      _ = ((c ^ 2 + 2 * c * cos_t + 1 : ℝ) : ℂ) := by rw [huv_sum, huv]; push_cast; ring
  have halg_sum : (Real.pi * Complex.I) * (u / ((c : ℂ) + u)) +
      (-(Real.pi * Complex.I) * (v / ((c : ℂ) + v))) =
      angularDerivOnCircle (shiftedCircleLog (c : ℂ)) (t : UnitAddCircle) := by
    rw [angularDerivOnCircle_coe, deriv_circleAngularProfile_shiftedCircleLog_ofReal hc t]
    change _ = ((-2 * Real.pi * c * sin_t / (c ^ 2 + 2 * c * cos_t + 1) : ℝ) : ℂ)
    rw [Complex.ofReal_div, ← hprod]
    field_simp [hcu_ne, hcv_ne]; rw [hu_trig, hv_trig]; push_cast
    linear_combination 2 * (Real.pi : ℂ) * (c : ℂ) * (sin_t : ℂ) * Complex.I_sq
  rwa [halg_sum] at htot

/-- **Exact angular-derivative Fourier $\ell^1$ norm for real shifts.** For $c \in \mathbb{R}$
with $1 < |c|$, `angularDerivFourierL1 (shiftedCircleLog (c : ℂ)) = 2 * Real.pi / (|c| - 1)`. -/
theorem angularDerivFourierL1_shiftedCircleLog_ofReal {c : ℝ} (hc : 1 < |c|) :
    angularDerivFourierL1 (shiftedCircleLog (c : ℂ)) = 2 * Real.pi / (|c| - 1) := by
  have hc_pos : 0 < |c| := zero_lt_one.trans hc
  have hinv_lt : |c|⁻¹ < 1 := inv_lt_one_of_one_lt₀ hc
  have hfc : AddCircle.fourierCoeff (angularDerivOnCircle (shiftedCircleLog (c : ℂ))) =
      shiftedCircleFourierCoeff c :=
    AddCircle.fourierCoeff_eq_of_hasSum (hasSum_shiftedCircleFourierCoeff hc)
  rw [angularDerivFourierL1_def, hfc]
  have hnorm_pos : ∀ k : ℕ,
      ‖shiftedCircleFourierCoeff c ((k : ℤ) + 1)‖ = Real.pi * |c|⁻¹ * (|c|⁻¹) ^ k := fun k ↦ by
    rw [shiftedCircleFourierCoeff_pos c k, norm_mul, norm_mul, norm_mul,
      Complex.norm_of_nonneg Real.pi_pos.le, Complex.norm_I, mul_one, norm_pow, norm_neg,
      norm_one, one_pow, mul_one, norm_pow, norm_inv, Complex.norm_real, Real.norm_eq_abs,
      pow_succ']; ring
  have hnorm_neg : ∀ k : ℕ,
      ‖shiftedCircleFourierCoeff c (-((k : ℤ) + 1))‖ = Real.pi * |c|⁻¹ * (|c|⁻¹) ^ k := fun k ↦ by
    rw [shiftedCircleFourierCoeff_neg c k, norm_mul, norm_mul, norm_neg, norm_mul,
      Complex.norm_of_nonneg Real.pi_pos.le, Complex.norm_I, mul_one, norm_pow, norm_neg,
      norm_one, one_pow, mul_one, norm_pow, norm_inv, Complex.norm_real, Real.norm_eq_abs,
      pow_succ']; ring
  have hsum1 : Summable (fun k : ℕ ↦ ‖shiftedCircleFourierCoeff c ((k : ℤ) + 1)‖) := by
    simp_rw [hnorm_pos]
    exact (summable_geometric_of_lt_one (inv_nonneg.mpr hc_pos.le) hinv_lt).mul_left _
  have hsum2 : Summable (fun k : ℕ ↦ ‖shiftedCircleFourierCoeff c (-((k : ℤ) + 1))‖) := by
    simp_rw [hnorm_neg]
    exact (summable_geometric_of_lt_one (inv_nonneg.mpr hc_pos.le) hinv_lt).mul_left _
  rw [tsum_of_add_one_of_neg_add_one
    (f := fun n : ℤ ↦ ‖shiftedCircleFourierCoeff c n‖) hsum1 hsum2,
    shiftedCircleFourierCoeff_zero c, norm_zero, add_zero]
  simp_rw [hnorm_pos, hnorm_neg, tsum_mul_left,
    tsum_geometric_of_lt_one (inv_nonneg.mpr hc_pos.le) hinv_lt]
  field_simp [hc_pos.ne', (sub_pos.mpr hc).ne']; ring

/-- **Annular radial perturbation bound.** For $c \in \mathbb{R}$ with $2 \le |c|$ and
$z \in \mathbb{C}$ with $2/3 < \|z\| < 3/2$, replacing $\log \|z + c\|$ by its unit-circle
radial projection `shiftedCircleLog (c : ℂ) z` incurs an error bounded by
$(3 / (2|c| - 3)) \, |\log \|z\||$. -/
theorem abs_log_norm_add_sub_shiftedCircleLog_le {c : ℝ} (hc : 2 ≤ |c|) {z : ℂ}
    (hz1 : 2 / 3 < ‖z‖) (hz2 : ‖z‖ < 3 / 2) :
    |Real.log ‖z + (c : ℂ)‖ - shiftedCircleLog (c : ℂ) z| ≤
      (3 / (2 * |c| - 3)) * |Real.log ‖z‖| := by
  have hz_pos : 0 < ‖z‖ := (by norm_num : (0 : ℝ) < 2 / 3).trans hz1
  have hz_ne : z ≠ 0 := norm_pos_iff.mp hz_pos
  set r : ℝ := ‖z‖; set u : ℂ := z / ‖z‖; set m : ℝ := (2 * |c| - 3) / 2
  have hu_norm : ‖u‖ = 1 := by simp [u, hz_ne]
  have hru : (r : ℂ) * u = z := mul_div_cancel₀ z (Complex.ofReal_ne_zero.mpr hz_pos.ne')
  have hm_pos : 0 < m := by dsimp only [m]; linarith
  have hm_z : m ≤ ‖z + (c : ℂ)‖ := by
    have h := norm_sub_norm_le (c : ℂ) (-z)
    rw [sub_neg_eq_add, add_comm (c : ℂ) z, Complex.norm_real, Real.norm_eq_abs, norm_neg] at h
    dsimp only [m]; linarith
  have hm_u : m ≤ ‖(c : ℂ) + u‖ := by
    have h := norm_sub_norm_le (c : ℂ) (-u)
    rw [sub_neg_eq_add, Complex.norm_real, Real.norm_eq_abs, norm_neg, hu_norm] at h
    dsimp only [m]; linarith
  have hr_sub_le : |r - 1| ≤ (3 / 2 : ℝ) * |Real.log r| := by
    rcases le_total 1 r with h1r | hr1
    · have hlog_nonneg : 0 ≤ Real.log r := Real.log_nonneg h1r
      rw [abs_of_nonneg (sub_nonneg.mpr h1r), abs_of_nonneg hlog_nonneg]
      have hinv := Real.log_le_sub_one_of_pos (inv_pos.mpr hz_pos)
      rw [Real.log_inv, show r⁻¹ - 1 = (1 - r) / r by field_simp [hz_pos.ne']] at hinv
      have hmul : r * ((1 - r) / r) = 1 - r := mul_div_cancel₀ _ hz_pos.ne'
      have hle1 : r - 1 ≤ r * Real.log r := by
        have := mul_le_mul_of_nonneg_left hinv hz_pos.le; linarith
      exact hle1.trans (mul_le_mul_of_nonneg_right hz2.le hlog_nonneg)
    · rw [abs_of_nonpos (sub_nonpos.mpr hr1), abs_of_nonpos (Real.log_nonpos hz_pos.le hr1)]
      linarith [Real.log_le_sub_one_of_pos hz_pos]
  have hdiff_norm : ‖(z + (c : ℂ)) - ((c : ℂ) + u)‖ = |r - 1| := by
    have hsub : (z + (c : ℂ)) - ((c : ℂ) + u) = ((r - 1 : ℝ) : ℂ) * u := by
      rw [← hru]; push_cast; ring
    rw [hsub, norm_mul, Complex.norm_real, Real.norm_eq_abs, hu_norm, mul_one]
  calc |Real.log ‖z + (c : ℂ)‖ - shiftedCircleLog (c : ℂ) z|
      = |Real.log ‖z + (c : ℂ)‖ - Real.log ‖(c : ℂ) + u‖| := rfl
    _ ≤ |‖z + (c : ℂ)‖ - ‖(c : ℂ) + u‖| / m := abs_log_sub_log_le_div hm_pos hm_z hm_u
    _ ≤ ‖(z + (c : ℂ)) - ((c : ℂ) + u)‖ / m :=
        div_le_div_of_nonneg_right (abs_norm_sub_norm_le _ _) hm_pos.le
    _ = |r - 1| / m := by rw [hdiff_norm]
    _ ≤ ((3 / 2 : ℝ) * |Real.log r|) / m := div_le_div_of_nonneg_right hr_sub_le hm_pos.le
    _ = (3 / (2 * |c| - 3)) * |Real.log ‖z‖| := by
        dsimp only [m, r]
        field_simp [(sub_pos.mpr (by linarith : (3 : ℝ) < 2 * |c|)).ne']

end ShiftedCircleLog

/-! ### Unconditional radial base cases and large-height sharpness witness -/

section BaseAndSharpness

/-- Pointwise evaluation of `circleAngularProfile` on $z \mapsto \log \|z\|$. -/
theorem circleAngularProfile_log_norm_apply (t : ℝ) :
    circleAngularProfile (fun z : ℂ ↦ Real.log ‖z‖) t = 0 := by
  rw [circleAngularProfile_apply, norm_exp_two_pi_I_mul, Real.log_one]

/-- The circle angular profile of $z \mapsto \log \|z\|$ vanishes identically on $\mathbb{R}$. -/
theorem circleAngularProfile_log_norm :
    circleAngularProfile (fun z : ℂ ↦ Real.log ‖z‖) = fun _ ↦ 0 := by
  ext t; exact circleAngularProfile_log_norm_apply t

/-- The angular-derivative Fourier $\ell^1$ seminorm of $z \mapsto \log \|z\|$ is $0$. -/
@[simp]
theorem angularDerivFourierL1_log_norm :
    angularDerivFourierL1 (fun z : ℂ ↦ Real.log ‖z‖) = 0 := by
  have hderiv : angularDerivOnCircle (fun z : ℂ ↦ Real.log ‖z‖) = fun _ ↦ 0 := by
    ext x
    obtain ⟨t, rfl⟩ := QuotientAddGroup.mk'_surjective (AddSubgroup.zmultiples (1 : ℝ)) x
    change angularDerivOnCircle (fun z : ℂ ↦ Real.log ‖z‖) (t : UnitAddCircle) = 0
    rw [angularDerivOnCircle_coe, circleAngularProfile_log_norm, deriv_const]; simp
  rw [angularDerivFourierL1_def, hderiv]
  simp [AddCircle.fourierCoeff_const]

private lemma half_lt_log_two : (1 / 2 : ℝ) < Real.log 2 := by
  have h := Real.add_one_lt_exp (by norm_num : (-1 / 2 : ℝ) ≠ 0)
  have hlog := Real.log_lt_log (by norm_num) h
  rw [Real.log_exp, show (-1 / 2 : ℝ) + 1 = (2 : ℝ)⁻¹ by norm_num, Real.log_inv] at hlog
  linarith

private lemma log_two_lt_one : Real.log 2 < 1 := by
  have hlog := Real.log_lt_log (by norm_num) (Real.add_one_lt_exp (one_ne_zero : (1 : ℝ) ≠ 0))
  rw [Real.log_exp, show (1 : ℝ) + 1 = 2 by norm_num] at hlog; exact hlog

private lemma absLogHeight₁_ratCast_eq_log_max (q : ℚ) :
    NumberField.absLogHeight₁ (q : ℂ) = Real.log (max (q.num.natAbs : ℝ) q.den) := by
  have hmah := TauCeti.log_mahlerMeasure_eq_mul_absLogHeight₁ (q : ℂ)
  have hmin : minpoly ℚ (q : ℂ) = X - C q := minpoly.eq_X_sub_C ℂ q
  rw [hmin, Polynomial.natDegree_X_sub_C, Nat.cast_one, one_mul, TauCeti.mahlerMeasure_ratCast]
    at hmah
  exact hmah.symm

/-- **Unconditional Base Case (radial logarithm on nonzero rationals of height $\le 1$).**
For any nonzero $q \in \mathbb{Q}$ satisfying $h(q) \le 1$, the quantitative equidistribution
inequality holds strictly for $F(z) = \log \|z\|$ ($L = 1$). -/
theorem quantitative_bound_rat_log_norm {q : ℚ} (hq0 : q ≠ 0)
    (hh : NumberField.absLogHeight₁ (q : ℂ) ≤ 1) :
    |(((minpoly ℚ (q : ℂ)).natDegree : ℝ)⁻¹ *
        ∑ β ∈ ((minpoly ℚ (q : ℂ)).aroots ℂ).toFinset, Real.log ‖β‖) -
      ∫ θ : UnitAddCircle, Real.log ‖(AddCircle.fourier 1 θ : ℂ)‖| <
      (2 * 1 + 16 * angularDerivFourierL1 (fun z : ℂ ↦ Real.log ‖z‖)) *
        Real.sqrt (4 * NumberField.absLogHeight₁ (q : ℂ) +
          64 * Real.log (((minpoly ℚ (q : ℂ)).natDegree : ℝ) + 1) /
            ((minpoly ℚ (q : ℂ)).natDegree : ℝ)) := by
  have hmin : minpoly ℚ (q : ℂ) = X - C q := minpoly.eq_X_sub_C ℂ q
  have haroots : ((minpoly ℚ (q : ℂ)).aroots ℂ).toFinset = {(q : ℂ)} := by
    rw [hmin, Polynomial.aroots_X_sub_C]; rfl
  have hint0 : (∫ θ : UnitAddCircle, Real.log ‖(AddCircle.fourier 1 θ : ℂ)‖) = 0 := by simp
  rw [haroots, hmin, Polynomial.natDegree_X_sub_C, Finset.sum_singleton, Nat.cast_one, inv_one,
    one_mul, hint0, sub_zero, angularDerivFourierL1_log_norm, mul_zero, add_zero, mul_one,
    div_one, show (1 : ℝ) + 1 = 2 by norm_num]
  have hnum_pos : 0 < (q.num.natAbs : ℝ) :=
    Nat.cast_pos.mpr (Int.natAbs_pos.mpr (Rat.num_ne_zero.mpr hq0))
  have hden_pos : 0 < (q.den : ℝ) := Nat.cast_pos.mpr q.den_pos
  have hq_norm : ‖(q : ℂ)‖ = (q.num.natAbs : ℝ) / q.den := by
    rw [Complex.norm_ratCast, Rat.cast_def, abs_div, abs_of_pos hden_pos, ← Int.cast_abs,
      Int.abs_eq_natAbs, Int.cast_natCast]
  have hlhs_le : |Real.log ‖(q : ℂ)‖| ≤ NumberField.absLogHeight₁ (q : ℂ) := by
    rw [hq_norm, Real.log_div hnum_pos.ne' hden_pos.ne', absLogHeight₁_ratCast_eq_log_max]
    have hl1 : 0 ≤ Real.log (q.num.natAbs : ℝ) :=
      Real.log_nonneg (Nat.one_le_cast.mpr (Int.natAbs_pos.mpr (Rat.num_ne_zero.mpr hq0)))
    have hl2 : 0 ≤ Real.log (q.den : ℝ) := Real.log_nonneg (Nat.one_le_cast.mpr q.den_pos)
    have hm1 := Real.log_le_log hnum_pos (le_max_left (q.num.natAbs : ℝ) q.den)
    have hm2 := Real.log_le_log hden_pos (le_max_right (q.num.natAbs : ℝ) q.den)
    exact abs_le.mpr ⟨by linarith, by linarith⟩
  have hh_nonneg : 0 ≤ NumberField.absLogHeight₁ (q : ℂ) := by
    rw [absLogHeight₁_ratCast_eq_log_max]
    exact Real.log_nonneg ((Nat.one_le_cast.mpr q.den_pos).trans (le_max_right _ _))
  have hlog2_pos : 0 < Real.log 2 := lt_trans (by norm_num) half_lt_log_two
  have hrad_gt : NumberField.absLogHeight₁ (q : ℂ) ^ 2 <
      4 * NumberField.absLogHeight₁ (q : ℂ) + 64 * Real.log 2 := by
    have hsq_le : NumberField.absLogHeight₁ (q : ℂ) ^ 2 ≤ NumberField.absLogHeight₁ (q : ℂ) := by
      nlinarith
    linarith
  have hlt_sqrt : NumberField.absLogHeight₁ (q : ℂ) <
      Real.sqrt (4 * NumberField.absLogHeight₁ (q : ℂ) + 64 * Real.log 2) := by
    calc NumberField.absLogHeight₁ (q : ℂ)
        = Real.sqrt (NumberField.absLogHeight₁ (q : ℂ) ^ 2) := (Real.sqrt_sq hh_nonneg).symm
      _ < Real.sqrt (4 * NumberField.absLogHeight₁ (q : ℂ) + 64 * Real.log 2) :=
          Real.sqrt_lt_sqrt (sq_nonneg _) hrad_gt
  linarith

/-- Unconditional specialization of `quantitative_bound_rat_log_norm` at $\xi = 2$
(where $h(2) = \log 2 < 1$). -/
theorem quantitative_bound_two_log_norm :
    NumberField.absLogHeight₁ (2 : ℂ) ≤ 1 ∧
      |(((minpoly ℚ (2 : ℂ)).natDegree : ℝ)⁻¹ *
          ∑ β ∈ ((minpoly ℚ (2 : ℂ)).aroots ℂ).toFinset, Real.log ‖β‖) -
        ∫ θ : UnitAddCircle, Real.log ‖(AddCircle.fourier 1 θ : ℂ)‖| <
        (2 * 1 + 16 * angularDerivFourierL1 (fun z : ℂ ↦ Real.log ‖z‖)) *
          Real.sqrt (4 * NumberField.absLogHeight₁ (2 : ℂ) +
            64 * Real.log (((minpoly ℚ (2 : ℂ)).natDegree : ℝ) + 1) /
              ((minpoly ℚ (2 : ℂ)).natDegree : ℝ)) := by
  have hh2 : NumberField.absLogHeight₁ (2 : ℂ) = Real.log 2 := by simp
  have hle : NumberField.absLogHeight₁ (2 : ℂ) ≤ 1 := by rw [hh2]; exact log_two_lt_one.le
  exact ⟨hle, by simpa using quantitative_bound_rat_log_norm (q := 2) (by norm_num) hle⟩

/-- **Sharpness of the bounded-height hypothesis `absLogHeight₁ ξ ≤ 1`.** At $\xi = 2^{100}$ and
$F(z) = \log \|z\|$ ($L = 1$), the Galois-orbit error $100 \log 2$ strictly exceeds the
small-height quantitative right-hand side $2 \sqrt{464 \log 2}$. -/
theorem exists_large_height_violating_quantitative_bound :
    ∃ (ξ : ℂ) (F : ℂ → ℝ),
      IsAlgebraic ℚ ξ ∧ ξ ≠ 0 ∧ IsLogPolarLipschitzWith 1 F ∧
        ContDiff ℝ 2 (circleAngularProfile F) ∧
        (2 * 1 + 16 * angularDerivFourierL1 F) *
            Real.sqrt (4 * NumberField.absLogHeight₁ ξ +
              64 * Real.log (((minpoly ℚ ξ).natDegree : ℝ) + 1) /
                ((minpoly ℚ ξ).natDegree : ℝ)) <
          |(((minpoly ℚ ξ).natDegree : ℝ)⁻¹ *
              ∑ β ∈ ((minpoly ℚ ξ).aroots ℂ).toFinset, F β) -
            ∫ θ : UnitAddCircle, F (AddCircle.fourier 1 θ)| := by
  let q : ℚ := (2 : ℚ) ^ 100; let ξ : ℂ := (q : ℂ); let F : ℂ → ℝ := fun z ↦ Real.log ‖z‖
  have hmin : minpoly ℚ ξ = X - C q := minpoly.eq_X_sub_C ℂ q
  have haroots : ((minpoly ℚ ξ).aroots ℂ).toFinset = {ξ} := by
    rw [hmin, Polynomial.aroots_X_sub_C]; rfl
  have hC2 : ContDiff ℝ 2 (circleAngularProfile F) := by
    rw [show circleAngularProfile F = fun _ ↦ (0 : ℝ) from circleAngularProfile_log_norm]
    exact contDiff_const
  refine ⟨ξ, F, isAlgebraic_algebraMap q, by dsimp only [ξ, q]; positivity,
    isLogPolarLipschitzWith_log_norm, hC2, ?_⟩
  have hq_mah : TauCeti.mahlerMeasure ξ = (2 : ℝ) ^ 100 := by
    rw [show ξ = (((2 ^ 100 : ℕ) : ℚ) : ℂ) by norm_num [ξ, q], TauCeti.mahlerMeasure_ratCast]
    norm_num
  have hh : NumberField.absLogHeight₁ ξ = 100 * Real.log 2 := by
    have h := TauCeti.log_mahlerMeasure_eq_mul_absLogHeight₁ ξ
    rw [hmin, Polynomial.natDegree_X_sub_C, Nat.cast_one, one_mul, hq_mah, Real.log_pow] at h
    exact h.symm
  have hint0 : (∫ θ : UnitAddCircle, F (AddCircle.fourier 1 θ)) = 0 := by simp [F]
  have hFξ : F ξ = 100 * Real.log 2 := by
    dsimp only [F, ξ, q]; push_cast; rw [norm_pow, Complex.norm_ofNat, Real.log_pow]; norm_num
  rw [haroots, hmin, Polynomial.natDegree_X_sub_C, Finset.sum_singleton, Nat.cast_one, inv_one,
    one_mul, hint0, sub_zero, hFξ, hh,
    show angularDerivFourierL1 F = 0 from angularDerivFourierL1_log_norm, mul_zero, add_zero,
    mul_one, div_one, show (1 : ℝ) + 1 = 2 by norm_num]
  have hlog2 : (1 / 2 : ℝ) < Real.log 2 := half_lt_log_two
  rw [abs_of_pos (by linarith)]
  have hsq_lt : (2 * Real.sqrt (4 * (100 * Real.log 2) + 64 * Real.log 2)) ^ 2 <
      (100 * Real.log 2) ^ 2 := by
    rw [mul_pow, Real.sq_sqrt (by linarith)]; nlinarith
  nlinarith [sq_nonneg (100 * Real.log 2 -
    2 * Real.sqrt (4 * (100 * Real.log 2) + 64 * Real.log 2))]

end BaseAndSharpness

/-! ### Algebraic-root and circle-Fourier helpers -/

section EquidistributionHelpers

private lemma nodup_aroots_minpoly {ξ : ℂ} (hξ : IsAlgebraic ℚ ξ) :
    ((minpoly ℚ ξ).aroots ℂ).Nodup :=
  Polynomial.nodup_roots ((minpoly.irreducible hξ.isIntegral).separable.map)

private lemma card_aroots_minpoly_eq {ξ : ℂ} (hξ : IsAlgebraic ℚ ξ) :
    ((minpoly ℚ ξ).aroots ℂ).toFinset.card = (minpoly ℚ ξ).natDegree := by
  rw [Multiset.toFinset_card_of_nodup (nodup_aroots_minpoly hξ), Polynomial.aroots_def,
    ← (IsAlgClosed.splits _).natDegree_eq_card_roots, Polynomial.natDegree_map]

private lemma aroots_minpoly_ne_zero {ξ : ℂ} (hξ : IsAlgebraic ℚ ξ) (hne : ξ ≠ 0) :
    ∀ β ∈ ((minpoly ℚ ξ).aroots ℂ).toFinset, β ≠ 0 := by
  intro β hβ h0
  subst h0
  rw [Multiset.mem_toFinset, Polynomial.mem_aroots] at hβ
  have hc0 : (minpoly ℚ ξ).coeff 0 = 0 := by
    simpa [Polynomial.aeval_def, Polynomial.eval₂_at_zero] using hβ.2
  have hassoc : Associated X (minpoly ℚ ξ) :=
    Polynomial.irreducible_X.associated_of_dvd (minpoly.irreducible hξ.isIntegral)
      (Polynomial.X_dvd_iff.mpr hc0)
  have hmin_eq : minpoly ℚ ξ = X :=
    Polynomial.eq_of_monic_of_associated (minpoly.monic hξ.isIntegral)
      Polynomial.monic_X hassoc.symm
  have hroot := minpoly.aeval ℚ ξ
  rw [hmin_eq, Polynomial.aeval_X] at hroot
  exact hne hroot

private lemma fourierCoeff_circleAngularProfile_eq {F : ℂ → ℝ}
    (hC1 : ContDiff ℝ 1 (circleAngularProfile F)) {n : ℤ} (hn : n ≠ 0) :
    AddCircle.fourierCoeff (fun θ : UnitAddCircle ↦ ((F (AddCircle.fourier 1 θ) : ℝ) : ℂ)) n =
      AddCircle.fourierCoeff (angularDerivOnCircle F) n / (2 * Real.pi * Complex.I * (n : ℂ)) := by
  let g : ℝ → ℂ := fun t ↦ (circleAngularProfile F t : ℂ)
  have hg : ContDiff ℝ 1 g := Complex.ofRealCLM.contDiff.comp hC1
  have hg_per : Function.Periodic g 1 :=
    (periodic_circleAngularProfile F).comp (fun x : ℝ ↦ (x : ℂ))
  have hg_eq : ∀ t : ℝ, g t = ((F (AddCircle.fourier 1 (t : UnitAddCircle)) : ℝ) : ℂ) := fun t ↦ by
    dsimp only [g]; congr 2; rw [circleAngularProfile_apply, AddCircle.fourier_coe_apply]
    congr 1; push_cast; ring
  have hd : ∀ t : ℝ, iteratedDeriv 1 g t = angularDerivOnCircle F (t : UnitAddCircle) := fun t ↦ by
    rw [iteratedDeriv_one, angularDerivOnCircle_coe]
    exact ((hC1.differentiable one_ne_zero).differentiableAt.hasDerivAt.ofReal_comp).deriv
  have hderiv := TauCeti.fourierCoeffOn_iteratedDeriv hg hg_per 0 n (j := 1) le_rfl
  rw [TauCeti.fourierCoeff_eq_fourierCoeffOn 0
    (fun θ : UnitAddCircle ↦ ((F (AddCircle.fourier 1 θ) : ℝ) : ℂ)) n, ← funext hg_eq]
  have hcoeff1 : AddCircle.fourierCoeff (angularDerivOnCircle F) n =
      AddCircle.fourierCoeffOn (by norm_num : (0 : ℝ) < 0 + 1) (iteratedDeriv 1 g) n := by
    rw [TauCeti.fourierCoeff_eq_fourierCoeffOn 0 (angularDerivOnCircle F) n, funext hd]
  rw [hcoeff1, hderiv]
  simp only [Complex.ofReal_one, div_one, pow_one]
  have hfac_ne : (2 * (Real.pi : ℂ) * Complex.I * (n : ℂ)) ≠ 0 := by
    simp [Real.pi_ne_zero, Complex.I_ne_zero, Int.cast_ne_zero.mpr hn]
  field_simp [hfac_ne]

private lemma hasSum_fourier_circleAngularProfile_sub {F : ℂ → ℝ}
    (hC2 : ContDiff ℝ 2 (circleAngularProfile F)) (t : ℝ) :
    HasSum
      (fun n : ℤ ↦
        (if n = 0 then (0 : ℂ) else
          AddCircle.fourierCoeff (angularDerivOnCircle F) n / (2 * Real.pi * Complex.I * (n : ℂ))) *
          AddCircle.fourier n (t : UnitAddCircle))
      (((circleAngularProfile F t - ∫ θ : UnitAddCircle, F (AddCircle.fourier 1 θ) : ℝ) : ℂ)) := by
  have hcomp_eq : (fun s : ℝ ↦ ((F (AddCircle.fourier 1 (s : UnitAddCircle)) : ℝ) : ℂ)) =
      fun s ↦ ((circleAngularProfile F s : ℝ) : ℂ) := by
    ext s; rw [circleAngularProfile_apply, AddCircle.fourier_coe_apply]; congr 3; push_cast; ring
  have hf₁_cont : Continuous (fun θ : UnitAddCircle ↦ ((F (AddCircle.fourier 1 θ) : ℝ) : ℂ)) := by
    rw [(QuotientAddGroup.isQuotientMap_mk (AddSubgroup.zmultiples (1 : ℝ))).continuous_iff]
    change Continuous (fun s : ℝ ↦ ((F (AddCircle.fourier 1 (s : UnitAddCircle)) : ℝ) : ℂ))
    rw [hcomp_eq]; exact Complex.continuous_ofReal.comp hC2.continuous
  let c : ℂ := ((∫ η : UnitAddCircle, F (AddCircle.fourier 1 η) : ℝ) : ℂ)
  let φ : C(UnitAddCircle, ℂ) :=
    ⟨fun θ ↦ ((F (AddCircle.fourier 1 θ) : ℝ) : ℂ) - c, hf₁_cont.sub continuous_const⟩
  have hfc_sub : ∀ n : ℤ, AddCircle.fourierCoeff (φ : UnitAddCircle → ℂ) n =
      AddCircle.fourierCoeff (fun θ : UnitAddCircle ↦ ((F (AddCircle.fourier 1 θ) : ℝ) : ℂ)) n -
        AddCircle.fourierCoeff (fun _ : UnitAddCircle ↦ c) n := fun n ↦ by
    simp only [AddCircle.fourierCoeff_eq_intervalIntegral _ n 0, one_div, inv_one, one_smul]
    have hcont1 : Continuous (fun x : ℝ ↦ (AddCircle.fourier (-n) (x : UnitAddCircle) : ℂ) *
        ((F (AddCircle.fourier 1 (x : UnitAddCircle)) : ℝ) : ℂ)) :=
      ((AddCircle.fourier (-n)).continuous.comp (AddCircle.continuous_mk' 1)).mul
        (hf₁_cont.comp (AddCircle.continuous_mk' 1))
    have hcont2 : Continuous (fun x : ℝ ↦ (AddCircle.fourier (-n) (x : UnitAddCircle) : ℂ) * c) :=
      ((AddCircle.fourier (-n)).continuous.comp (AddCircle.continuous_mk' 1)).mul continuous_const
    rw [show (fun x : ℝ ↦ (AddCircle.fourier (-n) (x : UnitAddCircle) : ℂ) • φ x) = fun x : ℝ ↦
      (AddCircle.fourier (-n) (x : UnitAddCircle) : ℂ) * ((F (AddCircle.fourier 1
          (x : UnitAddCircle)) : ℝ) : ℂ) -
        (AddCircle.fourier (-n) (x : UnitAddCircle) : ℂ) * c from funext fun x ↦ by
      simp [φ, smul_eq_mul, mul_sub]]
    exact intervalIntegral.integral_sub (hcont1.intervalIntegrable _ _)
      (hcont2.intervalIntegrable _ _)
  have hfc0 : AddCircle.fourierCoeff (φ : UnitAddCircle → ℂ) 0 = 0 := by
    rw [hfc_sub 0, AddCircle.fourierCoeff_eq_intervalIntegral _ 0 0, one_div, inv_one, one_smul,
        zero_add]
    have hf_int : Integrable (fun θ : UnitAddCircle ↦ F (AddCircle.fourier 1 θ)) :=
      (Complex.continuous_re.comp hf₁_cont).integrable_of_hasCompactSupport
        (HasCompactSupport.of_compactSpace _)
    have hcoe_int : (∫ x in (0 : ℝ)..1, (AddCircle.fourier (-0) (x : UnitAddCircle) : ℂ) •
        ((F (AddCircle.fourier 1 (x : UnitAddCircle)) : ℝ) : ℂ)) = c := by
      rw [show (fun x : ℝ ↦ (AddCircle.fourier (-0) (x : UnitAddCircle) : ℂ) •
          ((F (AddCircle.fourier 1 (x : UnitAddCircle)) : ℝ) : ℂ)) =
          fun x : ℝ ↦ ((F (AddCircle.fourier 1
              (x : UnitAddCircle)) : ℝ) : ℂ) from funext fun _ ↦ by simp]
      have hpre := AddCircle.intervalIntegral_preimage (T := (1 : ℝ)) 0
        (fun θ : UnitAddCircle ↦ ((F (AddCircle.fourier 1 θ) : ℝ) : ℂ))
      rw [zero_add] at hpre; rw [hpre]; exact Complex.ofRealCLM.integral_comp_comm hf_int
    rw [hcoe_int, AddCircle.fourierCoeff_const, Pi.single_eq_same, sub_self]
  have hfc_eq : ∀ n : ℤ, AddCircle.fourierCoeff (φ : UnitAddCircle → ℂ) n =
      if n = 0 then 0 else
        AddCircle.fourierCoeff (angularDerivOnCircle F) n / (2 * Real.pi * Complex.I *
            (n : ℂ)) := fun n ↦ by
    rcases eq_or_ne n 0 with rfl | hn
    · simpa using hfc0
    · rw [ite_eq_right hn, hfc_sub n, AddCircle.fourierCoeff_const, Pi.single_eq_of_ne hn, sub_zero]
      exact fourierCoeff_circleAngularProfile_eq (hC2.of_le (by norm_num)) hn
  have hsum_norm : Summable (fun n : ℤ ↦ ‖AddCircle.fourierCoeff (φ : UnitAddCircle → ℂ) n‖) := by
    refine Summable.of_nonneg_of_le (fun _ ↦ norm_nonneg _) (fun n ↦ ?_)
      (summable_norm_fourierCoeff_angularDerivOnCircle hC2)
    rw [hfc_eq n]; rcases eq_or_ne n 0 with rfl | hn
    · simp
    · rw [ite_eq_right hn, norm_div, norm_mul, norm_mul, norm_mul, Complex.norm_ofNat,
        Complex.norm_of_nonneg Real.pi_pos.le, Complex.norm_I, mul_one, Complex.norm_intCast]
      have h1_le_n : (1 : ℝ) ≤ |(n : ℝ)| := by exact_mod_cast Int.one_le_abs hn
      exact div_le_self (norm_nonneg _) (by nlinarith [Real.two_le_pi])
  have heval := (ContinuousMap.evalCLM ℂ (t : UnitAddCircle)).hasSum
    (AddCircle.hasSum_fourier_series_of_summable hsum_norm.of_norm)
  have hterm : (fun n : ℤ ↦ (ContinuousMap.evalCLM ℂ (t : UnitAddCircle))
      (AddCircle.fourierCoeff (φ : UnitAddCircle → ℂ) n • AddCircle.fourier n)) =
      fun n : ℤ ↦ (if n = 0 then (0 : ℂ) else
        AddCircle.fourierCoeff (angularDerivOnCircle F) n / (2 * Real.pi * Complex.I * (n : ℂ))) *
        AddCircle.fourier n (t : UnitAddCircle) := by
    ext n; change AddCircle.fourierCoeff (φ : UnitAddCircle →
        ℂ) n * (AddCircle.fourier n (t : UnitAddCircle) : ℂ) = _
    rw [hfc_eq n]
  have hval : (ContinuousMap.evalCLM ℂ (t : UnitAddCircle)) φ =
      ((circleAngularProfile F t - ∫ θ : UnitAddCircle, F (AddCircle.fourier 1 θ) : ℝ) : ℂ) := by
    change ((F (AddCircle.fourier 1 (t : UnitAddCircle)) : ℝ) : ℂ) - c = _
    dsimp only [c]; rw [Complex.ofReal_sub, circleAngularProfile_apply, AddCircle.fourier_coe_apply]
    congr 3; push_cast; ring
  rwa [hterm, hval] at heval

private lemma circleAngularProfile_eq_integral_of_angularDerivFourierL1_eq_zero {F : ℂ → ℝ}
    (hC2 : ContDiff ℝ 2 (circleAngularProfile F)) (hz : angularDerivFourierL1 F = 0)
    (t : ℝ) : circleAngularProfile F t = ∫ θ : UnitAddCircle, F (AddCircle.fourier 1 θ) := by
  have hfc0 : ∀ n : ℤ, AddCircle.fourierCoeff (angularDerivOnCircle F) n = 0 := by
    have hsum := summable_norm_fourierCoeff_angularDerivOnCircle hC2
    rw [angularDerivFourierL1_def] at hz
    intro n
    have hle : ‖AddCircle.fourierCoeff (angularDerivOnCircle F) n‖ ≤ 0 :=
      (hsum.le_tsum n fun _ _ ↦ norm_nonneg _).trans_eq hz
    exact norm_eq_zero.mp (le_antisymm hle (norm_nonneg _))
  have hsum := hasSum_fourier_circleAngularProfile_sub hC2 t
  simp_rw [hfc0, zero_div, ite_self, zero_mul] at hsum
  have h0 : ((circleAngularProfile F t -
      ∫ θ : UnitAddCircle, F (AddCircle.fourier 1 θ) : ℝ) : ℂ) = 0 :=
    hsum.unique hasSum_zero
  exact sub_eq_zero.mp (Complex.ofReal_injective h0)

private lemma logPolarDist_self_div_norm {z : ℂ} (hz : z ≠ 0) :
    logPolarDist z (z / (‖z‖ : ℂ)) = |Real.log ‖z‖| := by
  have hnorm_pos : 0 < ‖z‖ := norm_pos_iff.mpr hz
  have hnorm_div : ‖z / (‖z‖ : ℂ)‖ = 1 := by
    rw [norm_div, Complex.norm_real, norm_norm, div_self hnorm_pos.ne']
  have hdiv : z / (z / (‖z‖ : ℂ)) = (‖z‖ : ℂ) := by
    rw [div_div_eq_mul_div, mul_div_cancel_left₀ _ hz]
  have harg : Complex.arg (z / (z / (‖z‖ : ℂ))) = 0 := by
    rw [hdiv]; exact Complex.arg_ofReal_of_nonneg hnorm_pos.le
  rw [logPolarDist_def, hnorm_div, Real.log_one, sub_zero, harg, zero_div, Real.distInt_zero]
  simp [Real.sqrt_sq_eq_abs]

private lemma exists_unitAddCircle_fourier_eq_div_norm {z : ℂ} (hz : z ≠ 0) :
    ∃ t : ℝ, (AddCircle.fourier 1 (t : UnitAddCircle) : ℂ) = z / (‖z‖ : ℂ) := by
  refine ⟨Complex.arg (z / (‖z‖ : ℂ)) / (2 * Real.pi), ?_⟩
  set u : ℂ := z / (‖z‖ : ℂ)
  have hu_norm : ‖u‖ = 1 := by
    rw [norm_div, Complex.norm_real, norm_norm, div_self (norm_ne_zero_iff.mpr hz)]
  have harg_eq : 2 * (Real.pi : ℂ) * Complex.I * (1 : ℤ) *
      ((Complex.arg u / (2 * Real.pi) : ℝ) : ℂ) = (Complex.arg u : ℂ) * Complex.I := by
    push_cast; field_simp [Real.pi_ne_zero]
  rw [AddCircle.fourier_coe_apply, Complex.ofReal_one, div_one, harg_eq]
  simpa [hu_norm] using Complex.norm_mul_exp_arg_mul_I u

section TopologyScope
open scoped Topology

private lemma tendsto_Icc_erase_zero_trigPolyEval {F : ℂ → ℝ}
    (hC2 : ContDiff ℝ 2 (circleAngularProfile F)) {z : ℂ} (hz : z ≠ 0) :
    Filter.Tendsto
      (fun N : ℕ ↦ PaperLib.Fourier.trigPolyEval
        (fun n ↦ AddCircle.fourierCoeff (angularDerivOnCircle F) n / (2 * Real.pi * Complex.I *
            (n : ℂ)))
        ((Finset.Icc (-(N : ℤ)) (N : ℤ)).erase 0) (z / (‖z‖ : ℂ)))
      Filter.atTop (𝓝 (F (z / (‖z‖ : ℂ)) - ∫ θ : UnitAddCircle, F (AddCircle.fourier 1 θ))) := by
  obtain ⟨t, ht⟩ := exists_unitAddCircle_fourier_eq_div_norm hz
  have hhas := hasSum_fourier_circleAngularProfile_sub hC2 t
  have hS_tend : Filter.Tendsto (fun N : ℕ ↦ Finset.Icc (-(N : ℤ)) (N : ℤ))
      Filter.atTop Filter.atTop := Filter.tendsto_atTop_atTop.mpr fun s ↦
    ⟨s.sup Int.natAbs, fun N hN n hn ↦ by
      have hle : n.natAbs ≤ N := (Finset.le_sup (f := Int.natAbs) hn).trans hN
      exact Finset.mem_Icc.mpr ⟨by omega, by omega⟩⟩
  have hlim_c := Complex.reCLM.continuous.continuousAt.tendsto.comp (hhas.comp hS_tend)
  have hprof : circleAngularProfile F t = F (z / (‖z‖ : ℂ)) := by
    rw [← ht, circleAngularProfile_apply, AddCircle.fourier_coe_apply, Complex.ofReal_one, div_one]
    congr 2; push_cast; ring
  have hfn_eq : (Complex.reCLM ∘ (fun s : Finset ℤ ↦ ∑ n ∈ s,
      (if n = 0 then (0 : ℂ) else
        AddCircle.fourierCoeff (angularDerivOnCircle F) n / (2 * Real.pi * Complex.I * (n : ℂ))) *
        AddCircle.fourier n (t : UnitAddCircle)) ∘ fun N : ℕ ↦ Finset.Icc (-(N : ℤ)) (N : ℤ)) =
      fun N : ℕ ↦ PaperLib.Fourier.trigPolyEval
        (fun n ↦ AddCircle.fourierCoeff (angularDerivOnCircle F) n / (2 * Real.pi * Complex.I *
            (n : ℂ)))
        ((Finset.Icc (-(N : ℤ)) (N : ℤ)).erase 0) (z / (‖z‖ : ℂ)) := by
    ext N
    have h0_mem : (0 : ℤ) ∈ Finset.Icc (-(N : ℤ)) (N : ℤ) :=
      Finset.mem_Icc.mpr ⟨by omega, by omega⟩
    have hsum_erase : ∑ n ∈ Finset.Icc (-(N : ℤ)) (N : ℤ), (if n = 0 then (0 : ℂ) else
          AddCircle.fourierCoeff (angularDerivOnCircle F) n / (2 * Real.pi * Complex.I * (n : ℂ))) *
          AddCircle.fourier n (t : UnitAddCircle) =
        ∑ n ∈ (Finset.Icc (-(N : ℤ)) (N : ℤ)).erase 0, (AddCircle.fourierCoeff
            (angularDerivOnCircle F) n /
          (2 * Real.pi * Complex.I * (n : ℂ))) * AddCircle.fourier n (t : UnitAddCircle) := by
      rw [← Finset.add_sum_erase _ _ h0_mem]; simp only [ite_true, zero_mul, zero_add]
      exact Finset.sum_congr rfl fun n hn ↦ by
        rw [ite_eq_right_iff.mpr fun h ↦ (Finset.ne_of_mem_erase hn h).elim]
    simp only [Function.comp_apply, Complex.reCLM_apply]
    rw [hsum_erase, ← ht,
      PaperLib.Fourier.trigPolyEval_fourier_eq _ ((Finset.Icc (-(N : ℤ)) (N : ℤ)).erase 0)
        (t : UnitAddCircle)]
  rw [hfn_eq, hprof] at hlim_c; simpa using hlim_c

end TopologyScope

end EquidistributionHelpers

/-! ### Quantitative one-dimensional equidistribution theorem and corollaries -/

section QuantitativeEquidistribution

open scoped Topology

/-- **D'Andrea–Narváez-Clauss–Sombra Quantitative Equidistribution in Dimension One**
(C. D'Andrea, M. Narváez-Clauss, and M. Sombra, *Quantitative equidistribution of Galois orbits of
small points in the $N$-dimensional torus*, Algebra & Number Theory **11** (2017), no. 7,
1627–1654): for any nonzero algebraic number $\xi \in \mathbb{C}^\times$ with $h(\xi) \le 1$ and
any observable $F : \mathbb{C} \to \mathbb{R}$ that is $L$-Lipschitz with respect to
`logPolarDist` on $\mathbb{C}^\times$ and has a $C^2$ angular profile on the unit circle, the
discrepancy between the conjugate average of $F$ and its Haar unit-circle integral is bounded by
$(2L + 16 \|g_F\|_{\widehat{\ell}^1}) \sqrt{4 h(\xi) + 64 \log(d + 1) / d}$, where
$d = \deg_{\mathbb{Q}}(\xi)$. -/
theorem dandrea_narvaez_sombra_one_dim {ξ : ℂ} (hξ : IsAlgebraic ℚ ξ) (hne : ξ ≠ 0)
    (hh : NumberField.absLogHeight₁ ξ ≤ 1) {F : ℂ → ℝ} {L : ℝ}
    (hLip : IsLogPolarLipschitzWith L F)
    (hC2 : ContDiff ℝ 2 (circleAngularProfile F)) :
    |(((minpoly ℚ ξ).natDegree : ℝ)⁻¹ *
        ∑ β ∈ ((minpoly ℚ ξ).aroots ℂ).toFinset, F β) -
      ∫ θ : UnitAddCircle, F (AddCircle.fourier 1 θ)| ≤
      (2 * L + 16 * angularDerivFourierL1 F) *
        Real.sqrt (4 * NumberField.absLogHeight₁ ξ +
          64 * Real.log (((minpoly ℚ ξ).natDegree : ℝ) + 1) /
            ((minpoly ℚ ξ).natDegree : ℝ)) := by
  let R : Finset ℂ := ((minpoly ℚ ξ).aroots ℂ).toFinset
  let d : ℝ := ((minpoly ℚ ξ).natDegree : ℝ)
  let I : ℝ := ∫ θ : UnitAddCircle, F (AddCircle.fourier 1 θ)
  let Q : ℝ := 4 * NumberField.absLogHeight₁ ξ + 64 * Real.log (d + 1) / d
  have hd_eq : R.card = (minpoly ℚ ξ).natDegree := card_aroots_minpoly_eq hξ
  have hd_pos : 0 < d := Nat.cast_pos.mpr (minpoly.natDegree_pos hξ.isIntegral)
  have hh_nn : 0 ≤ NumberField.absLogHeight₁ ξ := by
    rw [← torusLogHeight_fin_one ξ]; exact torusLogHeight_nonneg _
  have hsqrtQ_nn : 0 ≤ Real.sqrt Q := Real.sqrt_nonneg Q
  obtain ⟨hL_nn, hLip_ineq⟩ := (isLogPolarLipschitzWith_iff L F).mp hLip
  have hF_nn : 0 ≤ angularDerivFourierL1 F := angularDerivFourierL1_nonneg F
  have hradial : |d⁻¹ * ∑ β ∈ R, F β - d⁻¹ * ∑ β ∈ R, F (β / (‖β‖ : ℂ))| ≤
      2 * L * Real.sqrt Q := by
    have hpt : ∀ β ∈ R, |F β - F (β / (‖β‖ : ℂ))| ≤ L * |Real.log ‖β‖| := fun β hβ ↦ by
      have hβ0 : β ≠ 0 := aroots_minpoly_ne_zero hξ hne β hβ
      have hdiv0 : β / (‖β‖ : ℂ) ≠ 0 :=
        div_ne_zero hβ0 (Complex.ofReal_ne_zero.mpr (norm_ne_zero_iff.mpr hβ0))
      simpa only [logPolarDist_self_div_norm hβ0] using hLip_ineq hβ0 hdiv0
    have hsum_abs : d⁻¹ * ∑ β ∈ R, |Real.log ‖β‖| ≤ 2 * NumberField.absLogHeight₁ ξ := by
      have hmah := PaperLib.TorusEquidistribution.sum_abs_log_norm_aroots_le hξ hne
      change ∑ β ∈ R, |Real.log ‖β‖| ≤ 2 * (R.card : ℝ) * NumberField.absLogHeight₁ ξ at hmah
      rw [hd_eq] at hmah
      calc d⁻¹ * ∑ β ∈ R, |Real.log ‖β‖| ≤ d⁻¹ * (2 * d * NumberField.absLogHeight₁ ξ) :=
            mul_le_mul_of_nonneg_left hmah (by positivity)
        _ = 2 * NumberField.absLogHeight₁ ξ := by field_simp [hd_pos.ne']
    have h2h_le : 2 * NumberField.absLogHeight₁ ξ ≤ Real.sqrt Q := by
      have hlogd_nn : 0 ≤ Real.log (d + 1) := Real.log_nonneg (by linarith)
      have hsq : (2 * NumberField.absLogHeight₁ ξ) ^ 2 ≤ Q := by
        have h1 : NumberField.absLogHeight₁ ξ ^ 2 ≤ NumberField.absLogHeight₁ ξ := by nlinarith
        have h2 : 4 * NumberField.absLogHeight₁ ξ ≤ Q := le_add_of_nonneg_right (by positivity)
        linarith
      calc 2 * NumberField.absLogHeight₁ ξ
          = Real.sqrt ((2 * NumberField.absLogHeight₁ ξ) ^ 2) :=
            (Real.sqrt_sq (mul_nonneg zero_le_two hh_nn)).symm
        _ ≤ Real.sqrt Q := Real.sqrt_le_sqrt hsq
    have hdiff_le : |d⁻¹ * ∑ β ∈ R, F β - d⁻¹ * ∑ β ∈ R, F (β / (‖β‖ : ℂ))| ≤
        L * (2 * NumberField.absLogHeight₁ ξ) := by
      rw [← mul_sub, ← Finset.sum_sub_distrib, abs_mul, abs_of_pos (inv_pos.mpr hd_pos)]
      calc d⁻¹ * |∑ β ∈ R, (F β - F (β / (‖β‖ : ℂ)))|
          ≤ d⁻¹ * ∑ β ∈ R, |F β - F (β / (‖β‖ : ℂ))| :=
            mul_le_mul_of_nonneg_left (Finset.abs_sum_le_sum_abs _ _) (by positivity)
        _ ≤ d⁻¹ * ∑ β ∈ R, L * |Real.log ‖β‖| :=
            mul_le_mul_of_nonneg_left (Finset.sum_le_sum hpt) (by positivity)
        _ = L * (d⁻¹ * ∑ β ∈ R, |Real.log ‖β‖|) := by rw [← Finset.mul_sum]; ring
        _ ≤ L * (2 * NumberField.absLogHeight₁ ξ) := mul_le_mul_of_nonneg_left hsum_abs hL_nn
    have hL_sq : L * (2 * NumberField.absLogHeight₁ ξ) ≤ L * Real.sqrt Q :=
      mul_le_mul_of_nonneg_left h2h_le hL_nn
    linarith [hdiff_le, hL_sq, mul_nonneg hL_nn hsqrtQ_nn]
  have hang : |d⁻¹ * ∑ β ∈ R, F (β / (‖β‖ : ℂ)) - I| ≤
      16 * angularDerivFourierL1 F * Real.sqrt Q := by
    let c : ℤ → ℂ := fun n ↦ AddCircle.fourierCoeff (angularDerivOnCircle F) n
    let b : ℤ → ℂ := fun n ↦ c n / (2 * Real.pi * Complex.I * (n : ℂ))
    let S : ℕ → Finset ℤ := fun N ↦ (Finset.Icc (-(N : ℤ)) (N : ℤ)).erase 0
    have hsum_raw : ∀ s : Finset ℂ, (∀ β ∈ s, β ≠ 0) → Filter.Tendsto
        (fun N : ℕ ↦ ∑ β ∈ s, PaperLib.Fourier.trigPolyEval b (S N) (β / (‖β‖ : ℂ)))
        Filter.atTop (𝓝 (∑ β ∈ s, (F (β / (‖β‖ : ℂ)) - I))) := by
      intro s hs; classical
      induction s using Finset.induction_on with
      | empty => simp
      | @insert β t hβ ih =>
        simp_rw [Finset.sum_insert hβ]
        exact (tendsto_Icc_erase_zero_trigPolyEval hC2 (hs β (Finset.mem_insert_self β t))).add
          (ih fun γ hγ ↦ hs γ (Finset.mem_insert_of_mem hγ))
    have hlim_sum : Filter.Tendsto
        (fun N : ℕ ↦ |d⁻¹ * ∑ β ∈ R, PaperLib.Fourier.trigPolyEval b (S N) (β / (‖β‖ : ℂ))|)
        Filter.atTop (𝓝 |d⁻¹ * ∑ β ∈ R, F (β / (‖β‖ : ℂ)) - I|) := by
      have hsum_t := (hsum_raw R (aroots_minpoly_ne_zero hξ hne)).const_mul d⁻¹
      have hlim_eq : d⁻¹ * ∑ β ∈ R, (F (β / (‖β‖ : ℂ)) - I) =
          d⁻¹ * ∑ β ∈ R, F (β / (‖β‖ : ℂ)) - I := by
        rw [Finset.sum_sub_distrib, Finset.sum_const, nsmul_eq_mul, hd_eq, mul_sub]
        exact congrArg (d⁻¹ * ∑ β ∈ R, F (β / (‖β‖ : ℂ)) - ·)
          (by change d⁻¹ * (d * I) = I; field_simp [hd_pos.ne'])
      rw [hlim_eq] at hsum_t; exact continuous_abs.continuousAt.tendsto.comp hsum_t
    have hbound_N : ∀ N : ℕ,
        |d⁻¹ * ∑ β ∈ R, PaperLib.Fourier.trigPolyEval b (S N) (β / (‖β‖ : ℂ))| ≤
          4 * angularDerivFourierL1 F * Real.sqrt Q := fun N ↦ by
      have htri := PaperLib.TorusEquidistribution.abs_aroots_avg_trigPolyEval_sub_le hξ hne hh c
        (Finset.notMem_erase 0 (Finset.Icc (-(N : ℤ)) (N : ℤ)))
      have hsum_le : ∑ n ∈ S N, ‖c n‖ ≤ angularDerivFourierL1 F := by
        rw [angularDerivFourierL1_def]
        exact (summable_norm_fourierCoeff_angularDerivOnCircle hC2).sum_le_tsum (S N)
          fun _ _ ↦ norm_nonneg _
      exact htri.trans (mul_le_mul_of_nonneg_right
        (mul_le_mul_of_nonneg_left hsum_le (by norm_num)) hsqrtQ_nn)
    have h4_bd := le_of_tendsto hlim_sum (Filter.Eventually.of_forall hbound_N)
    linarith [mul_nonneg hF_nn hsqrtQ_nn]
  have htri := abs_add_le (d⁻¹ * ∑ β ∈ R, F β - d⁻¹ * ∑ β ∈ R, F (β / (‖β‖ : ℂ)))
    (d⁻¹ * ∑ β ∈ R, F (β / (‖β‖ : ℂ)) - I)
  rw [sub_add_sub_cancel] at htri
  change |d⁻¹ * ∑ β ∈ R, F β - I| ≤ (2 * L + 16 * angularDerivFourierL1 F) * Real.sqrt Q
  linarith

/-- **Quantitative equidistribution for roots of monic irreducible integer polynomials.**
For a monic irreducible polynomial $P \in \mathbb{Z}[X]$ of degree $d \ge 1$ with $P(0) \neq 0$
and $\log M(P) \le d$, the average of $F$ over the complex roots of $P$ differs from its unit
circle integral by at most $(2L + 16 \|g_F\|_{\widehat{\ell}^1}) \sqrt{(4 \log M(P) +
64 \log(d + 1)) / d}$. -/
theorem dandrea_narvaez_sombra_int_poly {P : ℤ[X]} (hmon : P.Monic) (hirr : Irreducible P)
    (hdeg : 1 ≤ P.natDegree) (hc0 : P.coeff 0 ≠ 0)
    (hM : Real.log ((P.map (Int.castRingHom ℂ)).mahlerMeasure) ≤ P.natDegree)
    {F : ℂ → ℝ} {L : ℝ} (hLip : IsLogPolarLipschitzWith L F)
    (hC2 : ContDiff ℝ 2 (circleAngularProfile F)) :
    |((P.natDegree : ℝ)⁻¹ * ∑ β ∈ (P.aroots ℂ).toFinset, F β) -
        ∫ θ : UnitAddCircle, F (AddCircle.fourier 1 θ)| ≤
      (2 * L + 16 * angularDerivFourierL1 F) *
        Real.sqrt ((4 * Real.log ((P.map (Int.castRingHom ℂ)).mahlerMeasure) +
          64 * Real.log ((P.natDegree : ℝ) + 1)) / (P.natDegree : ℝ)) := by
  have hdeg_ne : P.degree ≠ 0 := by
    rw [Polynomial.degree_eq_natDegree hmon.ne_zero]
    exact_mod_cast (zero_lt_one.trans_le hdeg).ne'
  obtain ⟨ξ, hξ_root⟩ := IsAlgClosed.exists_aeval_eq_zero ℂ P hdeg_ne
  have hne : ξ ≠ 0 := by
    rintro rfl
    rw [Polynomial.aeval_def, Polynomial.eval₂_at_zero,
      map_eq_zero_iff _ (RingHom.injective_int _)] at hξ_root
    exact hc0 hξ_root
  have hξ_alg : IsAlgebraic ℚ ξ :=
    ⟨P.map (algebraMap ℤ ℚ),
      (Polynomial.map_ne_zero_iff (RingHom.injective_int _)).mpr hmon.ne_zero,
      by rwa [Polynomial.aeval_map_algebraMap]⟩
  have hprim : TauCeti.primitiveMinpoly ξ = P :=
    TauCeti.primitiveMinpoly_eq_of_irreducible hirr (by rw [hmon.leadingCoeff]; exact one_pos)
      hξ_root
  have hdeg_eq : (minpoly ℚ ξ).natDegree = P.natDegree := by
    rw [← TauCeti.natDegree_primitiveMinpoly ξ, hprim]
  have haroots_eq : ((minpoly ℚ ξ).aroots ℂ).toFinset = (P.aroots ℂ).toFinset := by
    apply Finset.coe_inj.mp
    rw [← Polynomial.rootSet_def, ← Polynomial.rootSet_def, ← hprim,
      TauCeti.rootSet_primitiveMinpoly ξ ℂ]
  have hmah_eq : Real.log ((P.map (Int.castRingHom ℂ)).mahlerMeasure) =
      (P.natDegree : ℝ) * NumberField.absLogHeight₁ ξ := by
    conv_lhs => rw [← hprim, ← TauCeti.mahlerMeasure_def]
    rw [TauCeti.log_mahlerMeasure_eq_mul_absLogHeight₁ ξ, hdeg_eq]
  have hd_pos : (0 : ℝ) < P.natDegree := Nat.cast_pos.mpr (zero_lt_one.trans_le hdeg)
  have hh_eq : NumberField.absLogHeight₁ ξ =
      Real.log ((P.map (Int.castRingHom ℂ)).mahlerMeasure) / (P.natDegree : ℝ) := by
    rw [eq_div_iff hd_pos.ne']; linarith [hmah_eq]
  have hdns := dandrea_narvaez_sombra_one_dim hξ_alg hne
    (by rw [hh_eq]; exact (div_le_one hd_pos).mpr hM) hLip hC2
  rw [hdeg_eq, haroots_eq, hh_eq] at hdns
  rwa [show 4 * (Real.log ((P.map (Int.castRingHom ℂ)).mahlerMeasure) / (P.natDegree : ℝ)) +
      64 * Real.log ((P.natDegree : ℝ) + 1) / (P.natDegree : ℝ) =
      (4 * Real.log ((P.map (Int.castRingHom ℂ)).mahlerMeasure) +
        64 * Real.log ((P.natDegree : ℝ) + 1)) / (P.natDegree : ℝ) by ring] at hdns

/-- **Quantitative equidistribution of `shiftedCircleLog` for algebraic numbers.**
Specializing `dandrea_narvaez_sombra_one_dim` to `shiftedCircleLog (c : ℂ)` ($c \in \mathbb{R}$,
$1 < |c|$) yields the explicit prefactor $36\pi / (|c| - 1)$ around the Jensen mean $\log |c|$. -/
theorem dandrea_narvaez_sombra_shiftedCircleLog_one_dim {ξ : ℂ} (hξ : IsAlgebraic ℚ ξ)
    (hne : ξ ≠ 0) (hh : NumberField.absLogHeight₁ ξ ≤ 1) {c : ℝ} (hc : 1 < |c|) :
    |(((minpoly ℚ ξ).natDegree : ℝ)⁻¹ *
        ∑ β ∈ ((minpoly ℚ ξ).aroots ℂ).toFinset, shiftedCircleLog (c : ℂ) β) -
      (Real.log |c|)| ≤
      (36 * Real.pi / (|c| - 1)) *
        Real.sqrt (4 * NumberField.absLogHeight₁ ξ +
          64 * Real.log (((minpoly ℚ ξ).natDegree : ℝ) + 1) /
            ((minpoly ℚ ξ).natDegree : ℝ)) := by
  have hc' : 1 < ‖(c : ℂ)‖ := by simpa [Complex.norm_real] using hc
  have hdns := dandrea_narvaez_sombra_one_dim hξ hne hh
    (isLogPolarLipschitzWith_shiftedCircleLog hc')
      (contDiff_circleAngularProfile_shiftedCircleLog hc')
  rw [integral_shiftedCircleLog_eq_log_norm hc', Complex.norm_real, Real.norm_eq_abs,
    angularDerivFourierL1_shiftedCircleLog_ofReal hc] at hdns
  rwa [show 2 * (2 * Real.pi / (|c| - 1)) + 16 * (2 * Real.pi / (|c| - 1)) =
    36 * Real.pi / (|c| - 1) by ring] at hdns

/-- **Quantitative equidistribution of `shiftedCircleLog` for monic irreducible integer
polynomials.** For monic irreducible $P \in \mathbb{Z}[X]$ of degree $d \ge 1$ with $P(0) \neq 0$,
$\log M(P) \le d$, and $c \in \mathbb{R}$ with $1 < |c|$, the root average of
`shiftedCircleLog (c : ℂ)` approximates $\log |c|$ within
$(36\pi / (|c| - 1)) \sqrt{(4 \log M(P) + 64 \log(d + 1)) / d}$. -/
theorem dandrea_narvaez_sombra_shiftedCircleLog_int_poly {P : ℤ[X]} (hmon : P.Monic)
    (hirr : Irreducible P) (hdeg : 1 ≤ P.natDegree) (hc0 : P.coeff 0 ≠ 0)
    (hM : Real.log ((P.map (Int.castRingHom ℂ)).mahlerMeasure) ≤ P.natDegree)
    {c : ℝ} (hc : 1 < |c|) :
    |((P.natDegree : ℝ)⁻¹ *
        ∑ β ∈ (P.aroots ℂ).toFinset, shiftedCircleLog (c : ℂ) β) -
        (Real.log |c|)| ≤
      (36 * Real.pi / (|c| - 1)) *
        Real.sqrt ((4 * Real.log ((P.map (Int.castRingHom ℂ)).mahlerMeasure) +
          64 * Real.log ((P.natDegree : ℝ) + 1)) / (P.natDegree : ℝ)) := by
  have hc' : 1 < ‖(c : ℂ)‖ := by simpa [Complex.norm_real] using hc
  have hdns := dandrea_narvaez_sombra_int_poly hmon hirr hdeg hc0 hM
    (isLogPolarLipschitzWith_shiftedCircleLog hc')
      (contDiff_circleAngularProfile_shiftedCircleLog hc')
  rw [integral_shiftedCircleLog_eq_log_norm hc', Complex.norm_real, Real.norm_eq_abs,
    angularDerivFourierL1_shiftedCircleLog_ofReal hc] at hdns
  rwa [show 2 * (2 * Real.pi / (|c| - 1)) + 16 * (2 * Real.pi / (|c| - 1)) =
    36 * Real.pi / (|c| - 1) by ring] at hdns

end QuantitativeEquidistribution

end TorusEquidistribution
