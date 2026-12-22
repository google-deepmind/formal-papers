module

public import PaperLib.NumberTheory.LFunctions.RiemannSiegel
public import Mathlib.NumberTheory.LSeries.HardyZ

import Mathlib.Analysis.Calculus.Deriv.Star
import TauCeti.Analysis.SpecialFunctions.Gamma.SectorialDigamma
import TauCeti.Analysis.SpecialFunctions.Gamma.Stirling.Basic
import TauCeti.Analysis.SpecialFunctions.Gamma.Stirling.Sector

/-!
# Smoothness and Derivatives of $\vartheta(t)$, Hardy's $Z$-Function, and $\chi(s)$

This module extends the canonical Riemann–Siegel phase function `RiemannSiegel.theta`
(which stays in namespace `RiemannSiegel` in `PaperLib.NumberTheory.LFunctions.RiemannSiegel`)
with higher-order regularity, derivative asymptotics, $C^\infty$ smoothness of Hardy's
$Z$-function, and the symmetric functional-equation multiplier $\chi(s)$ satisfying
$\zeta(s) = \chi(s)\,\zeta(1 - s)$. All 13 declarations defined in this module live in
`PaperLib.RiemannSiegel.*`:

1. **Smoothness and derivative of `RiemannSiegel.theta`**
   (`PaperLib.RiemannSiegel.contDiff_theta`, `PaperLib.RiemannSiegel.hasDerivAt_theta`,
   `PaperLib.RiemannSiegel.deriv_theta_eq`,
   `PaperLib.RiemannSiegel.exists_abs_deriv_theta_sub_le`):
   proves $C^\infty$ smoothness of $\vartheta(t)$, the exact digamma formula
   $\vartheta'(t) = -\frac{1}{2}\log\pi + \frac{1}{2}\mathrm{Re}\,\psi(\frac{1}{4} + \frac{it}{2})$,
   and the uniform $O(t^{-2})$ derivative approximation
   $\vartheta'(t) = \frac{1}{2}\log\frac{t}{2\pi} + O(t^{-2})$ for $t \ge 1$.
2. **Smoothness of Hardy's $Z$-function** (`PaperLib.RiemannSiegel.contDiff_hardyZ`,
   `PaperLib.RiemannSiegel.differentiable_hardyZ`):
   proves $C^\infty$ smoothness and real differentiability of `hardyZ` on $\mathbb{R}$.
3. **Functional-equation multiplier $\chi(s)$** (`PaperLib.RiemannSiegel.zetaChi`):
   defines $\chi(s) = 2^s \pi^{s - 1} \sin(\frac{\pi s}{2}) \Gamma(1 - s)$, proving holomorphy
   and the functional equation $\zeta(s) = \chi(s)\,\zeta(1 - s)$ on the critical strip
   $0 < \mathrm{Re}(s) < 1$, critical-line unit phase $\chi(\frac{1}{2} + it) = e^{-2i\vartheta(t)}$
   and derivative $\chi'(\frac{1}{2} + it) = -2\vartheta'(t)\chi(\frac{1}{2} + it)$, and the
   uniform Stirling strip bound $\|\chi(s)\| \le C\,(\mathrm{Im}\,s)^{1/2 - \mathrm{Re}(s)}$ on
   $\frac{1}{4} \le \mathrm{Re}(s) \le \frac{3}{4}$, $\mathrm{Im}(s) \ge 4$.

## Main definitions

- `PaperLib.RiemannSiegel.zetaChi`: asymmetric functional-equation multiplier $\chi(s)$.

## Main results

- `PaperLib.RiemannSiegel.contDiff_theta`, `PaperLib.RiemannSiegel.hasDerivAt_theta`,
  `PaperLib.RiemannSiegel.deriv_theta_eq`, `PaperLib.RiemannSiegel.exists_abs_deriv_theta_sub_le`
- `PaperLib.RiemannSiegel.contDiff_hardyZ`, `PaperLib.RiemannSiegel.differentiable_hardyZ`
- `PaperLib.RiemannSiegel.zetaChi_def`, `PaperLib.RiemannSiegel.differentiableAt_zetaChi`,
  `PaperLib.RiemannSiegel.riemannZeta_eq_zetaChi_mul`,
  `PaperLib.RiemannSiegel.zetaChi_half_add_mul_I`,
  `PaperLib.RiemannSiegel.deriv_zetaChi_half_add_mul_I`,
  `PaperLib.RiemannSiegel.exists_norm_zetaChi_le_on_strip`

## References

- S. J. Patterson, *An Introduction to the Theory of the Riemann Zeta-Function*,
  Cambridge University Press, 1988, ISBN 9780521499057, DOI `10.1017/cbo9780511623707`.
- G. H. Hardy and J. E. Littlewood, *The Approximate Functional Equation in the Theory of the
  Zeta-Function, with Applications to the Divisor-Problems of Dirichlet and Piltz*,
  *Proc. London Math. Soc.* s2-21 (1923), 39–74, DOI `10.1112/plms/s2-21.1.39`.
- E. C. Titchmarsh, *The Theory of the Riemann Zeta-Function*, Oxford University Press, 1987.
- Harold M. Edwards, *Riemann's Zeta Function*, Academic Press, 1974.
* Jan Moser, *On statistical arc length of the Riemann $Z(t)$-curve*, arXiv:1506.02395 (2015)
  (source licensed under CC BY 3.0).
-/

public section

open Complex Real Filter Topology Set
open scoped ComplexConjugate

open RiemannSiegel

namespace PaperLib.RiemannSiegel

/-! ### 1. Smoothness and derivative of `RiemannSiegel.theta` -/

private lemma quarter_add_half_mul_I_mem_slitPlane (t : ℝ) :
    (1 / 4 : ℂ) + (t / 2 : ℝ) * Complex.I ∈ slitPlane :=
  Complex.mem_slitPlane_iff.mpr (Or.inl (by simp))

private lemma theta_eq_neg_add_im_logGamma (t : ℝ) :
    theta t =
      -(t / 2) * Real.log Real.pi +
        (TauCeti.logGamma ((1 / 4 : ℂ) + (t / 2 : ℝ) * Complex.I)).im := by
  rw [theta_def]
  have harg : (1 / 4 : ℂ) + ((t : ℂ) / 2) * Complex.I =
      (1 / 4 : ℂ) + ((t / 2 : ℝ) : ℂ) * Complex.I := by
    push_cast; rfl
  rw [harg]
  ring

private lemma contDiff_quarter_add_half_mul_I :
    ContDiff ℝ ⊤ (fun t : ℝ ↦ (1 / 4 : ℂ) + (t / 2 : ℝ) * Complex.I) := by
  have heq : (fun t : ℝ ↦ (1 / 4 : ℂ) + (t / 2 : ℝ) * Complex.I) =
      fun t : ℝ ↦ (1 / 4 : ℂ) + (Complex.ofRealCLM (t / 2)) * Complex.I := by
    ext t
    rfl
  rw [heq]
  exact contDiff_const.add
    ((Complex.ofRealCLM.contDiff.comp (contDiff_id.div_const 2)).mul contDiff_const)

/-- `RiemannSiegel.theta` is smooth (`C^∞`) on `ℝ`. -/
theorem contDiff_theta : ContDiff ℝ ⊤ theta := by
  have hlog : ContDiffOn ℂ ⊤ TauCeti.logGamma slitPlane :=
    TauCeti.differentiableOn_logGamma.contDiffOn isOpen_slitPlane
  have him : ContDiff ℝ ⊤
      (fun t : ℝ ↦ (TauCeti.logGamma ((1 / 4 : ℂ) + (t / 2 : ℝ) * Complex.I)).im) := by
    rw [contDiff_iff_contDiffAt]
    intro t
    have hlogAt : ContDiffAt ℝ ⊤ TauCeti.logGamma ((1 / 4 : ℂ) + (t / 2 : ℝ) * Complex.I) :=
      (hlog.contDiffAt (isOpen_slitPlane.mem_nhds
        (quarter_add_half_mul_I_mem_slitPlane t))).restrict_scalars ℝ
    exact Complex.imCLM.contDiff.contDiffAt.comp t
      (hlogAt.comp t contDiff_quarter_add_half_mul_I.contDiffAt)
  have hlin : ContDiff ℝ ⊤ (fun t : ℝ ↦ -(t / 2) * Real.log Real.pi) :=
    ((contDiff_id.div_const 2).neg).mul contDiff_const
  have heq : theta = fun t : ℝ ↦
      -(t / 2) * Real.log Real.pi +
        (TauCeti.logGamma ((1 / 4 : ℂ) + (t / 2 : ℝ) * Complex.I)).im :=
    funext theta_eq_neg_add_im_logGamma
  rw [heq]
  exact hlin.add him

/-- Real derivative of `RiemannSiegel.theta` at `t : ℝ`. -/
theorem hasDerivAt_theta (t : ℝ) :
    HasDerivAt theta
      (-(1 / 2) * Real.log Real.pi +
        (1 / 2) * (Complex.digamma ((1 / 4 : ℂ) + (t / 2 : ℝ) * Complex.I)).re) t := by
  let z : ℂ := (1 / 4 : ℂ) + (t / 2 : ℝ) * Complex.I
  have hz_slit : z ∈ slitPlane := quarter_add_half_mul_I_mem_slitPlane t
  have hlog_deriv : HasDerivAt TauCeti.logGamma (Complex.digamma z) z := by
    rw [← TauCeti.deriv_logGamma hz_slit]
    exact (TauCeti.differentiableOn_logGamma.differentiableAt
      (isOpen_slitPlane.mem_nhds hz_slit)).hasDerivAt
  have hγ : HasDerivAt (fun u : ℝ ↦ (1 / 4 : ℂ) + (u / 2 : ℝ) * Complex.I)
      (((1 / 2 : ℝ) : ℂ) * Complex.I) t := by
    have h1 : HasDerivAt (fun u : ℝ ↦ ((u / 2 : ℝ) : ℂ)) ((1 / 2 : ℝ) : ℂ) t := by
      simpa using ((hasDerivAt_id t).div_const 2).ofReal_comp
    simpa using (h1.mul_const Complex.I).const_add (1 / 4 : ℂ)
  have hcomp : HasDerivAt (fun u : ℝ ↦ TauCeti.logGamma ((1 / 4 : ℂ) + (u / 2 : ℝ) * Complex.I))
      ((((1 / 2 : ℝ) : ℂ) * Complex.I) * Complex.digamma z) t := by
    simpa [Function.comp_def, smul_eq_mul] using hlog_deriv.scomp t hγ
  have him : HasDerivAt
      (fun u : ℝ ↦ (TauCeti.logGamma ((1 / 4 : ℂ) + (u / 2 : ℝ) * Complex.I)).im)
      ((1 / 2) * (Complex.digamma z).re) t := by
    have h2 := Complex.imCLM.hasFDerivAt.comp_hasDerivAt t hcomp
    refine h2.congr_deriv ?_
    simp [Complex.imCLM_apply]
  have hlin : HasDerivAt (fun u : ℝ ↦ -(u / 2) * Real.log Real.pi)
      (-(1 / 2) * Real.log Real.pi) t := by
    simpa using ((hasDerivAt_id t).div_const 2).neg.mul_const (Real.log Real.pi)
  have heq : theta = fun u : ℝ ↦
      -(u / 2) * Real.log Real.pi +
        (TauCeti.logGamma ((1 / 4 : ℂ) + (u / 2 : ℝ) * Complex.I)).im :=
    funext theta_eq_neg_add_im_logGamma
  rw [heq]
  exact hlin.add him

/-- Formula for `deriv RiemannSiegel.theta t` in terms of `Complex.digamma`. -/
theorem deriv_theta_eq (t : ℝ) :
    deriv theta t =
      -(1 / 2) * Real.log Real.pi +
        (1 / 2) * (Complex.digamma ((1 / 4 : ℂ) + (t / 2 : ℝ) * Complex.I)).re :=
  (hasDerivAt_theta t).deriv

/-- Uniform `O(t⁻²)` asymptotic error bound for `deriv RiemannSiegel.theta t` on `1 ≤ t`. -/
theorem exists_abs_deriv_theta_sub_le :
    ∃ C > 0, ∀ t : ℝ, 1 ≤ t →
      |deriv theta t - (1 / 2) * Real.log (t / (2 * Real.pi))| ≤ C / t ^ 2 := by
  refine ⟨5, by norm_num, fun t ht ↦ ?_⟩
  let z : ℂ := (1 / 4 : ℂ) + (t / 2 : ℝ) * Complex.I
  have ht_pos : 0 < t := by linarith
  have hz_re : z.re = 1 / 4 := by simp [z]
  have hz_im : z.im = t / 2 := by simp [z]
  have hdig := Complex.abs_re_digamma_sub_le_of_re_nonneg (z := z) (by linarith)
  have hnorm_sq : ‖z‖ ^ 2 = t ^ 2 / 4 + 1 / 16 := by
    rw [Complex.sq_norm, Complex.normSq_apply, hz_re, hz_im]
    ring
  have hnorm_sq_ge : t ^ 2 / 4 ≤ ‖z‖ ^ 2 := by linarith
  have hnorm_ge : t / 2 ≤ ‖z‖ := by nlinarith [norm_nonneg z]
  have hdig_re : |(Complex.digamma z - Complex.log z + (2 * z)⁻¹).re| ≤ 8 / t ^ 2 := by
    have hre_eq : (Complex.digamma z - Complex.log z + (2 * z)⁻¹).re =
        (Complex.digamma z).re - (Real.log ‖z‖ - ((2 * z)⁻¹).re) := by
      simp only [add_re, sub_re, Complex.log_re]
      ring
    rw [hre_eq]
    have hsqrt : (1 : ℝ) ≤ Real.sqrt 2 := by
      rw [Real.le_sqrt (by norm_num) (by norm_num)]
      norm_num
    refine hdig.trans ?_
    calc
      1 / (2 * Real.sqrt 2 * ‖z‖ ^ 2) ≤ 1 / (2 * 1 * (t ^ 2 / 4)) := by gcongr
      _ = 2 / t ^ 2 := by ring
      _ ≤ 8 / t ^ 2 := by gcongr; norm_num
  have hlog_diff : |Real.log ‖z‖ - Real.log (t / 2)| ≤ 1 / (8 * t ^ 2) := by
    have hnn : 0 ≤ Real.log ‖z‖ - Real.log (t / 2) :=
      sub_nonneg.mpr (Real.log_le_log (by positivity) hnorm_ge)
    have hsq_ratio : ‖z‖ ^ 2 / (t / 2) ^ 2 = 1 + 1 / (4 * t ^ 2) := by
      rw [hnorm_sq]
      field_simp [ht_pos.ne']
      ring
    have hlog_eq : Real.log ‖z‖ - Real.log (t / 2) =
        (1 / 2) * Real.log (1 + 1 / (4 * t ^ 2)) := by
      have h2 : Real.log (‖z‖ ^ 2 / (t / 2) ^ 2) = 2 * (Real.log ‖z‖ - Real.log (t / 2)) := by
        have hnorm_pos : 0 < ‖z‖ := by linarith
        rw [Real.log_div (pow_ne_zero 2 hnorm_pos.ne') (by positivity),
          Real.log_pow, Real.log_pow]
        push_cast
        ring
      rw [hsq_ratio] at h2
      linarith
    rw [abs_of_nonneg hnn, hlog_eq]
    have hup : Real.log (1 + 1 / (4 * t ^ 2)) ≤ 1 / (4 * t ^ 2) := by
      linarith [Real.log_le_sub_one_of_pos (by positivity : 0 < 1 + 1 / (4 * t ^ 2))]
    calc
      (1 / 2 : ℝ) * Real.log (1 + 1 / (4 * t ^ 2))
          ≤ (1 / 2) * (1 / (4 * t ^ 2)) := by gcongr
      _ = 1 / (8 * t ^ 2) := by ring
  have hinv_re : |((2 * z)⁻¹).re| ≤ 1 / (2 * t ^ 2) := by
    have h2z_re : (2 * z).re = 1 / 2 := by simp [z]; norm_num
    have h2z_sq : ‖2 * z‖ ^ 2 = 1 / 4 + t ^ 2 := by
      rw [norm_mul, Complex.norm_two, mul_pow, hnorm_sq]
      ring
    have heq : ((2 * z)⁻¹).re = (1 / 2) / (1 / 4 + t ^ 2) := by
      rw [Complex.inv_re, Complex.normSq_eq_norm_sq, h2z_re, h2z_sq]
    rw [heq, abs_of_nonneg (by positivity)]
    calc
      (1 / 2 : ℝ) / (1 / 4 + t ^ 2) ≤ (1 / 2) / t ^ 2 :=
        div_le_div_of_nonneg_left (by norm_num) (by positivity) (by linarith)
      _ = 1 / (2 * t ^ 2) := by ring
  have hlog_pi : Real.log (t / (2 * Real.pi)) = Real.log (t / 2) - Real.log Real.pi := by
    rw [show t / (2 * Real.pi) = (t / 2) / Real.pi by ring,
      Real.log_div (by positivity) Real.pi_pos.ne']
  have hsplit : deriv theta t - (1 / 2) * Real.log (t / (2 * Real.pi)) =
      (1 / 2) * ((Complex.digamma z - Complex.log z + (2 * z)⁻¹).re +
        (Real.log ‖z‖ - Real.log (t / 2)) - ((2 * z)⁻¹).re) := by
    rw [deriv_theta_eq, hlog_pi]
    have h1 : (Complex.digamma z - Complex.log z + (2 * z)⁻¹).re =
        (Complex.digamma z).re - Real.log ‖z‖ + ((2 * z)⁻¹).re := by
      simp [Complex.log_re]
    rw [h1]
    dsimp [z]
    ring
  rw [hsplit, abs_mul, abs_of_pos (by norm_num : (0 : ℝ) < 1 / 2)]
  have htri : |(Complex.digamma z - Complex.log z + (2 * z)⁻¹).re +
      (Real.log ‖z‖ - Real.log (t / 2)) - ((2 * z)⁻¹).re| ≤
      8 / t ^ 2 + 1 / (8 * t ^ 2) + 1 / (2 * t ^ 2) := by
    calc
      |(Complex.digamma z - Complex.log z + (2 * z)⁻¹).re +
          (Real.log ‖z‖ - Real.log (t / 2)) - ((2 * z)⁻¹).re|
          ≤ |(Complex.digamma z - Complex.log z + (2 * z)⁻¹).re +
              (Real.log ‖z‖ - Real.log (t / 2))| + |((2 * z)⁻¹).re| := abs_sub _ _
      _ ≤ (|(Complex.digamma z - Complex.log z + (2 * z)⁻¹).re| +
              |Real.log ‖z‖ - Real.log (t / 2)|) + |((2 * z)⁻¹).re| :=
            add_le_add (abs_add_le _ _) le_rfl
      _ ≤ 8 / t ^ 2 + 1 / (8 * t ^ 2) + 1 / (2 * t ^ 2) := by gcongr
  calc
    (1 / 2 : ℝ) * |(Complex.digamma z - Complex.log z + (2 * z)⁻¹).re +
        (Real.log ‖z‖ - Real.log (t / 2)) - ((2 * z)⁻¹).re|
        ≤ (1 / 2 : ℝ) * (8 / t ^ 2 + 1 / (8 * t ^ 2) + 1 / (2 * t ^ 2)) := by gcongr
    _ = (69 / 16 : ℝ) / t ^ 2 := by ring
    _ ≤ 5 / t ^ 2 := by gcongr; norm_num

/-! ### 2. Smoothness of Hardy's `Z`-function -/

private lemma exp_I_mul_theta_eq (t : ℝ) :
    Complex.exp (Complex.I * (theta t : ℂ)) =
      Complex.Gammaℝ (1 / 2 + (t : ℂ) * Complex.I) /
        (‖Complex.Gammaℝ (1 / 2 + (t : ℂ) * Complex.I)‖ : ℝ) := by
  let z : ℂ := (1 / 4 : ℂ) + (t / 2 : ℝ) * Complex.I
  have hz_slit : z ∈ slitPlane := quarter_add_half_mul_I_mem_slitPlane t
  have hz_eq : ((1 : ℂ) / 2 + (t : ℂ) * Complex.I) / 2 = z := by
    simp [z]
    ring
  let w : ℂ := -z * (Real.log Real.pi : ℂ) + TauCeti.logGamma z
  have hGR : Complex.Gammaℝ (1 / 2 + (t : ℂ) * Complex.I) = Complex.exp w := by
    rw [Complex.Gammaℝ_def, neg_div, hz_eq, ← TauCeti.exp_logGamma hz_slit,
      Complex.cpow_def_of_ne_zero (Complex.ofReal_ne_zero.mpr Real.pi_pos.ne'),
      ← Complex.ofReal_log Real.pi_pos.le, ← Complex.exp_add]
    congr 1
    dsimp [w]
    ring
  have hnorm : (‖Complex.Gammaℝ (1 / 2 + (t : ℂ) * Complex.I)‖ : ℂ) = Complex.exp (w.re : ℂ) := by
    rw [hGR, Complex.norm_exp, Complex.ofReal_exp]
  rw [hnorm, hGR, ← Complex.exp_sub]
  congr 1
  have hw_im : w.im = theta t := by
    simp [w, z, theta_eq_neg_add_im_logGamma]
  apply Complex.ext
  · simp
  · simpa using hw_im.symm

/-- Hardy's `Z`-function is smooth (`C^∞`) on `ℝ`. -/
theorem contDiff_hardyZ : ContDiff ℝ ⊤ hardyZ := by
  have hphase : ContDiff ℝ ⊤ (fun t : ℝ ↦ Complex.exp (Complex.I * (theta t : ℂ))) :=
    ((Complex.contDiff_exp (𝕜 := ℂ)).restrict_scalars ℝ).comp
      (contDiff_const.mul (Complex.ofRealCLM.contDiff.comp contDiff_theta))
  have hzeta_on : ContDiffOn ℂ ⊤ riemannZeta {(1 : ℂ)}ᶜ :=
    differentiableOn_riemannZeta.contDiffOn isOpen_compl_singleton
  have hline : ContDiff ℝ ⊤ (fun t : ℝ ↦ (1 / 2 : ℂ) + (t : ℂ) * Complex.I) := by
    have heq : (fun t : ℝ ↦ (1 / 2 : ℂ) + (t : ℂ) * Complex.I) =
        fun t : ℝ ↦ (1 / 2 : ℂ) + (Complex.ofRealCLM t) * Complex.I := by
      ext t
      rfl
    rw [heq]
    exact contDiff_const.add (Complex.ofRealCLM.contDiff.mul contDiff_const)
  have hzeta : ContDiff ℝ ⊤ (fun t : ℝ ↦ riemannZeta (1 / 2 + (t : ℂ) * Complex.I)) := by
    rw [contDiff_iff_contDiffAt]
    intro t
    have hne1 : (1 / 2 : ℂ) + (t : ℂ) * Complex.I ∈ ({(1 : ℂ)}ᶜ : Set ℂ) := by
      intro h
      have hre := congrArg Complex.re h
      simp at hre
    have hAt : ContDiffAt ℝ ⊤ riemannZeta (1 / 2 + (t : ℂ) * Complex.I) :=
      (hzeta_on.contDiffAt (isOpen_compl_singleton.mem_nhds hne1)).restrict_scalars ℝ
    exact hAt.comp t hline.contDiffAt
  have heq : hardyZ = fun t : ℝ ↦
      (Complex.exp (Complex.I * (theta t : ℂ)) *
        riemannZeta (1 / 2 + (t : ℂ) * Complex.I)).re := by
    ext t
    rw [exp_I_theta_mul_riemannZeta, Complex.ofReal_re]
  rw [heq]
  exact Complex.reCLM.contDiff.comp (hphase.mul hzeta)

/-- Hardy's `Z`-function is everywhere real-differentiable. -/
theorem differentiable_hardyZ : Differentiable ℝ hardyZ :=
  contDiff_hardyZ.differentiable (by simp)

/-! ### 3. The functional-equation multiplier `zetaChi` -/

/-- The symmetric functional-equation multiplier
$\chi(s) = 2^s \pi^{s - 1} \sin(\frac{\pi s}{2}) \Gamma(1 - s)$ satisfying
$\zeta(s) = \chi(s)\,\zeta(1 - s)$. -/
noncomputable def zetaChi (s : ℂ) : ℂ :=
  (2 : ℂ) ^ s * (Real.pi : ℂ) ^ (s - 1) * Complex.sin (Real.pi * s / 2) * Complex.Gamma (1 - s)

/-- Definitional expansion of `zetaChi`. -/
theorem zetaChi_def (s : ℂ) :
    zetaChi s =
      (2 : ℂ) ^ s * (Real.pi : ℂ) ^ (s - 1) * Complex.sin (Real.pi * s / 2) *
        Complex.Gamma (1 - s) := by
  rfl

private lemma zetaChi_eq_Gammaℝ_div {s : ℂ} (hs1 : s.re < 1) :
    zetaChi s = Complex.Gammaℝ (1 - s) / Complex.Gammaℝ s := by
  have hnonpole : ∀ n : ℕ, 1 - s ≠ -(2 * (n : ℂ) + 1) := by
    intro n hn
    have hre := congrArg Complex.re hn
    simp only [sub_re, one_re, neg_re, add_re, mul_re, re_ofNat, im_ofNat, zero_mul, sub_zero,
      natCast_re] at hre
    linarith [Nat.cast_nonneg (α := ℝ) n]
  have hrefl := Complex.Gammaℝ_div_Gammaℝ_one_sub hnonpole
  rw [sub_sub_cancel] at hrefl
  rw [hrefl, Complex.Gammaℂ_def, zetaChi_def]
  have hpow : (2 : ℂ) * ((2 : ℂ) * Real.pi) ^ (-(1 - s)) =
      (2 : ℂ) ^ s * (Real.pi : ℂ) ^ (s - 1) := by
    rw [show -(1 - s) = s - 1 by ring,
      show (2 : ℂ) * (Real.pi : ℂ) = ((2 : ℝ) : ℂ) * Real.pi by push_cast; ring,
      Complex.ofReal_mul_cpow (by positivity),
      show ((2 : ℝ) : ℂ) = (2 : ℂ) by norm_num, ← mul_assoc]
    rw [show (2 : ℂ) * (2 : ℂ) ^ (s - 1) = (2 : ℂ) ^ (1 : ℂ) * (2 : ℂ) ^ (s - 1) by simp,
      ← Complex.cpow_add _ _ two_ne_zero]
    congr 2
    ring
  have hcos : Complex.cos (Real.pi * (1 - s) / 2) = Complex.sin (Real.pi * s / 2) := by
    rw [show (Real.pi : ℂ) * (1 - s) / 2 = Real.pi / 2 - Real.pi * s / 2 by ring,
      Complex.cos_pi_div_two_sub]
  rw [← hpow, ← hcos]
  ring

private lemma differentiableAt_Gammaℝ_of_re_pos {s : ℂ} (hs : 0 < s.re) :
    DifferentiableAt ℂ Complex.Gammaℝ s := by
  have hfun : Complex.Gammaℝ = fun w : ℂ ↦ (Real.pi : ℂ) ^ (-w / 2) * Complex.Gamma (w / 2) :=
    funext Complex.Gammaℝ_def
  rw [hfun]
  have hpow : DifferentiableAt ℂ (fun w : ℂ ↦ (Real.pi : ℂ) ^ (-w / 2)) s :=
    (differentiableAt_id.neg.div_const 2).const_cpow
      (Or.inl (Complex.ofReal_ne_zero.mpr Real.pi_pos.ne'))
  have hnonpole : ∀ n : ℕ, s / 2 ≠ -(n : ℂ) := by
    intro n hn
    have hre := congrArg Complex.re hn
    simp only [div_ofNat_re, neg_re, natCast_re] at hre
    linarith [Nat.cast_nonneg (α := ℝ) n]
  have hgam : DifferentiableAt ℂ (fun w : ℂ ↦ Complex.Gamma (w / 2)) s :=
    (Complex.differentiableAt_Gamma _ hnonpole).comp s (differentiableAt_id.div_const 2)
  exact hpow.mul hgam

/-- `zetaChi` is complex-differentiable on the open critical strip `0 < s.re < 1`. -/
theorem differentiableAt_zetaChi {s : ℂ} (hs0 : 0 < s.re) (hs1 : s.re < 1) :
    DifferentiableAt ℂ zetaChi s := by
  have hopen : IsOpen {w : ℂ | 0 < w.re ∧ w.re < 1} :=
    (isOpen_lt continuous_const Complex.continuous_re).inter
      (isOpen_lt Complex.continuous_re continuous_const)
  have hev : zetaChi =ᶠ[𝓝 s] fun w : ℂ ↦ Complex.Gammaℝ (1 - w) / Complex.Gammaℝ w :=
    Filter.eventuallyEq_of_mem (hopen.mem_nhds ⟨hs0, hs1⟩) fun _ hw ↦ zetaChi_eq_Gammaℝ_div hw.2
  have hnum : DifferentiableAt ℂ (fun w : ℂ ↦ Complex.Gammaℝ (1 - w)) s :=
    (differentiableAt_Gammaℝ_of_re_pos (by simpa using sub_pos.mpr hs1)).comp s
      (differentiableAt_const (1 : ℂ) |>.sub differentiableAt_id)
  have hden : DifferentiableAt ℂ Complex.Gammaℝ s := differentiableAt_Gammaℝ_of_re_pos hs0
  have hne : Complex.Gammaℝ s ≠ 0 := Complex.Gammaℝ_ne_zero_of_re_pos hs0
  exact (hnum.fun_div hden hne).congr_of_eventuallyEq hev

/-- Asymmetric functional equation on the critical strip: `ζ(s) = χ(s) ζ(1 - s)`. -/
theorem riemannZeta_eq_zetaChi_mul {s : ℂ} (hs0 : 0 < s.re) (hs1 : s.re < 1) :
    riemannZeta s = zetaChi s * riemannZeta (1 - s) := by
  have hs_ne : s ≠ 0 := Complex.ne_zero_of_re_pos hs0
  have h1s_re : 0 < (1 - s).re := by simpa using sub_pos.mpr hs1
  have h1s_ne : 1 - s ≠ 0 := Complex.ne_zero_of_re_pos h1s_re
  have hGR1 : Complex.Gammaℝ (1 - s) ≠ 0 := Complex.Gammaℝ_ne_zero_of_re_pos h1s_re
  rw [riemannZeta_def_of_ne_zero hs_ne, riemannZeta_def_of_ne_zero h1s_ne,
    ← completedRiemannZeta_one_sub s, zetaChi_eq_Gammaℝ_div hs1,
    mul_comm (Complex.Gammaℝ (1 - s) / Complex.Gammaℝ s), div_mul_div_cancel₀ hGR1]

/-- On the critical line, `zetaChi (1 / 2 + t * I) = exp (-2 * I * theta t)`. -/
theorem zetaChi_half_add_mul_I (t : ℝ) :
    zetaChi (1 / 2 + (t : ℂ) * Complex.I) =
      Complex.exp (-2 * Complex.I * (theta t : ℂ)) := by
  let s : ℂ := 1 / 2 + (t : ℂ) * Complex.I
  have hs1 : s.re < 1 := by simp [s]; norm_num
  have h1s : 1 - s = conj s := by
    apply Complex.ext <;> simp [s]
    norm_num
  have hGR0 : Complex.Gammaℝ s ≠ 0 := Complex.Gammaℝ_ne_zero_of_re_pos (by simp [s])
  have hnorm_ne : (‖Complex.Gammaℝ s‖ : ℂ) ≠ 0 :=
    Complex.ofReal_ne_zero.mpr (norm_ne_zero_iff.mpr hGR0)
  have hpos : Complex.Gammaℝ s / (‖Complex.Gammaℝ s‖ : ℝ) =
      Complex.exp (Complex.I * (theta t : ℂ)) :=
    (exp_I_mul_theta_eq t).symm
  have hconj : conj (Complex.Gammaℝ s) / (‖Complex.Gammaℝ s‖ : ℝ) =
      Complex.exp (-Complex.I * (theta t : ℂ)) := by
    have hc := congrArg conj hpos
    rw [map_div₀, Complex.conj_ofReal, ← Complex.exp_conj] at hc
    simpa using hc
  rw [zetaChi_eq_Gammaℝ_div hs1, h1s, Complex.Gammaℝ_conj]
  calc
    conj (Complex.Gammaℝ s) / Complex.Gammaℝ s
        = (conj (Complex.Gammaℝ s) / (‖Complex.Gammaℝ s‖ : ℝ)) /
            (Complex.Gammaℝ s / (‖Complex.Gammaℝ s‖ : ℝ)) := by
          field_simp
    _ = Complex.exp (-Complex.I * (theta t : ℂ)) /
          Complex.exp (Complex.I * (theta t : ℂ)) := by
          rw [hconj, hpos]
    _ = Complex.exp (-2 * Complex.I * (theta t : ℂ)) := by
          rw [← Complex.exp_sub]
          congr 1
          ring

/-- Critical-line derivative of `zetaChi`:
`deriv zetaChi (1 / 2 + t * I) = -2 * deriv theta t * zetaChi (1 / 2 + t * I)`. -/
theorem deriv_zetaChi_half_add_mul_I (t : ℝ) :
    deriv zetaChi (1 / 2 + (t : ℂ) * Complex.I) =
      -2 * ((deriv theta t : ℝ) : ℂ) * zetaChi (1 / 2 + (t : ℂ) * Complex.I) := by
  let s : ℂ := 1 / 2 + (t : ℂ) * Complex.I
  have hdiff : HasDerivAt zetaChi (deriv zetaChi s) s :=
    (differentiableAt_zetaChi (by simp [s]) (by simp [s]; norm_num)).hasDerivAt
  have hγ : HasDerivAt (fun u : ℝ ↦ (1 / 2 : ℂ) + (u : ℂ) * Complex.I) Complex.I t := by
    simpa using (Complex.ofRealCLM.hasDerivAt.mul_const Complex.I).const_add (1 / 2 : ℂ)
  have hL : HasDerivAt (fun u : ℝ ↦ zetaChi (1 / 2 + (u : ℂ) * Complex.I))
      (Complex.I * deriv zetaChi s) t := by
    simpa [Function.comp_def, smul_eq_mul] using hdiff.scomp t hγ
  have hθ : HasDerivAt (fun u : ℝ ↦ -2 * Complex.I * (theta u : ℂ))
      (-2 * Complex.I * ((deriv theta t : ℝ) : ℂ)) t := by
    have hθr : HasDerivAt (fun u : ℝ ↦ (theta u : ℂ))
        ((deriv theta t : ℝ) : ℂ) t := by
      have h := Complex.ofRealCLM.hasFDerivAt.comp_hasDerivAt t (hasDerivAt_theta t)
      rw [← deriv_theta_eq t] at h
      exact h
    simpa using hθr.const_mul (-2 * Complex.I)
  have hR : HasDerivAt (fun u : ℝ ↦ Complex.exp (-2 * Complex.I * (theta u : ℂ)))
      ((-2 * Complex.I * ((deriv theta t : ℝ) : ℂ)) *
        Complex.exp (-2 * Complex.I * (theta t : ℂ))) t := by
    simpa [Function.comp_def, smul_eq_mul] using (Complex.hasDerivAt_exp _).scomp t hθ
  have hfun : (fun u : ℝ ↦ zetaChi (1 / 2 + (u : ℂ) * Complex.I)) =
      fun u : ℝ ↦ Complex.exp (-2 * Complex.I * (theta u : ℂ)) :=
    funext zetaChi_half_add_mul_I
  rw [hfun] at hL
  have heq := hL.unique hR
  rw [← zetaChi_half_add_mul_I t] at heq
  apply mul_left_cancel₀ Complex.I_ne_zero
  calc
    Complex.I * deriv zetaChi s =
        (-2 * Complex.I * ((deriv theta t : ℝ) : ℂ)) * zetaChi s := heq
    _ = Complex.I * (-2 * ((deriv theta t : ℝ) : ℂ) * zetaChi s) := by ring

/-- Uniform Stirling bound for `‖zetaChi s‖` on the strip `1 / 4 ≤ s.re ≤ 3 / 4`, `4 ≤ s.im`:
`‖zetaChi s‖ ≤ C * s.im ^ (1 / 2 - s.re)`. -/
theorem exists_norm_zetaChi_le_on_strip :
    ∃ C > 0, ∀ s : ℂ, 1 / 4 ≤ s.re → s.re ≤ 3 / 4 → 4 ≤ s.im →
      ‖zetaChi s‖ ≤ C * s.im ^ (1 / 2 - s.re) := by
  let K : ℝ := (1 / 4 : ℝ) * Real.log 2 + 3 * Real.pi / 8 +
    Real.log (2 * Real.pi) / 2 + 1 / 4
  refine ⟨2 * Real.exp K, by positivity, fun s hs_lo hs_hi him ↦ ?_⟩
  have him_pos : 0 < s.im := by linarith
  have h2_norm : ‖(2 : ℂ) ^ s‖ ≤ 2 := by
    rw [show (2 : ℂ) = ((2 : ℝ) : ℂ) by norm_num, Complex.norm_cpow_eq_rpow_re_of_pos zero_lt_two]
    calc
      (2 : ℝ) ^ s.re ≤ (2 : ℝ) ^ (1 : ℝ) :=
        Real.rpow_le_rpow_of_exponent_le one_le_two (by linarith)
      _ = 2 := Real.rpow_one 2
  have hpi_norm : ‖(Real.pi : ℂ) ^ (s - 1)‖ ≤ 1 := by
    rw [Complex.norm_cpow_eq_rpow_re_of_pos Real.pi_pos, sub_re, one_re]
    calc
      Real.pi ^ (s.re - 1) ≤ Real.pi ^ (0 : ℝ) :=
        Real.rpow_le_rpow_of_exponent_le (by linarith [Real.two_le_pi]) (by linarith)
      _ = 1 := Real.rpow_zero Real.pi
  have hsin_norm : ‖Complex.sin (Real.pi * s / 2)‖ ≤ Real.exp ((Real.pi / 2) * s.im) := by
    let z : ℂ := (Real.pi : ℂ) * s / 2
    have hz_im : z.im = (Real.pi / 2) * s.im := by
      simp only [z, div_ofNat_im, mul_im, ofReal_re, ofReal_im, zero_mul, add_zero]
      ring
    have hz_nn : 0 ≤ z.im := by rw [hz_im]; positivity
    have h_exp1 : ‖Complex.exp (-z * Complex.I)‖ = Real.exp z.im := by
      rw [Complex.norm_exp]
      simp [Complex.mul_re]
    have h_exp2 : ‖Complex.exp (z * Complex.I)‖ = Real.exp (-z.im) := by
      rw [Complex.norm_exp]
      simp [Complex.mul_re]
    have hsin_eq : Complex.sin z = (Complex.exp (-z * Complex.I) - Complex.exp (z * Complex.I)) *
        Complex.I / 2 := rfl
    rw [show Complex.sin (Real.pi * s / 2) = Complex.sin z from rfl, hsin_eq, norm_div, norm_mul,
      Complex.norm_I, mul_one, Complex.norm_two, ← hz_im]
    calc
      ‖Complex.exp (-z * Complex.I) - Complex.exp (z * Complex.I)‖ / 2
          ≤ (‖Complex.exp (-z * Complex.I)‖ + ‖Complex.exp (z * Complex.I)‖) / 2 := by
            gcongr
            exact norm_sub_le _ _
      _ = (Real.exp z.im + Real.exp (-z.im)) / 2 := by rw [h_exp1, h_exp2]
      _ ≤ (Real.exp z.im + Real.exp z.im) / 2 := by
            gcongr
            linarith
      _ = Real.exp z.im := by ring
  let w : ℂ := 1 - s
  have hw_re : w.re = 1 - s.re := by simp [w]
  have hw_im : w.im = -s.im := by simp [w]
  have hw_re_lo : 1 / 4 ≤ w.re := by linarith
  have hw_re_hi : w.re ≤ 3 / 4 := by linarith
  have hw_re_pos : 0 < w.re := by linarith
  have hw_im_neg : w.im < 0 := by linarith
  have hw_norm_ge : s.im ≤ ‖w‖ := by
    have h := Complex.abs_im_le_norm w
    rw [hw_im, abs_neg, abs_of_pos him_pos] at h
    exact h
  have hw_norm_ge4 : 4 ≤ ‖w‖ := by linarith
  have hw_norm_pos : 0 < ‖w‖ := by linarith
  have hw0 : w ≠ 0 := norm_pos_iff.mp hw_norm_pos
  have hw_norm_le : ‖w‖ ≤ 2 * s.im := by
    have hsq : ‖w‖ ^ 2 ≤ (2 * s.im) ^ 2 := by
      rw [Complex.sq_norm, Complex.normSq_apply, hw_re, hw_im]
      nlinarith
    nlinarith [norm_nonneg w]
  have harg_lt : |w.arg| < Real.pi / 2 :=
    Complex.abs_arg_lt_pi_div_two_iff.mpr (Or.inl hw_re_pos)
  have harg_neg : w.arg < 0 := Complex.arg_neg_iff.mpr hw_im_neg
  have harg_gt : -(Real.pi / 2) < w.arg := (abs_lt.mp harg_lt).1
  let α : ℝ := Real.pi / 2 + w.arg
  have hα_nn : 0 ≤ α := by dsimp [α]; linarith
  have hα_le : α ≤ Real.pi / 2 := by dsimp [α]; linarith
  have hα_bd : α * s.im ≤ 3 * Real.pi / 8 := by
    have hmul := Real.mul_le_sin hα_nn hα_le
    have hsinα : Real.sin α = w.re / ‖w‖ := by
      dsimp [α]
      rw [add_comm, Real.sin_add_pi_div_two, Complex.cos_arg hw0]
    rw [hsinα] at hmul
    have hα_le_mul : α ≤ (Real.pi / 2) * (w.re / ‖w‖) := by
      calc
        α = (Real.pi / 2) * ((2 / Real.pi) * α) := by field_simp
        _ ≤ (Real.pi / 2) * (w.re / ‖w‖) := by gcongr
    calc
      α * s.im ≤ ((Real.pi / 2) * (w.re / ‖w‖)) * s.im := by gcongr
      _ = (Real.pi / 2) * w.re * (s.im / ‖w‖) := by ring
      _ ≤ (Real.pi / 2) * (3 / 4) * 1 := by
        gcongr
        exact (div_le_one hw_norm_pos).mpr hw_norm_ge
      _ = 3 * Real.pi / 8 := by ring
  have hlog_w_diff : |Real.log ‖w‖ - Real.log s.im| ≤ Real.log 2 := by
    have hnn : 0 ≤ Real.log ‖w‖ - Real.log s.im :=
      sub_nonneg.mpr (Real.log_le_log him_pos hw_norm_ge)
    rw [abs_of_nonneg hnn, ← Real.log_div hw_norm_pos.ne' him_pos.ne']
    exact Real.log_le_log (div_pos hw_norm_pos him_pos)
      ((div_le_iff₀ him_pos).mpr (by linarith))
  have hlog_term : (1 / 2 - s.re) * Real.log ‖w‖ - (1 / 2 - s.re) * Real.log s.im ≤
      (1 / 4 : ℝ) * Real.log 2 := by
    have h1 : |1 / 2 - s.re| ≤ 1 / 4 := abs_le.mpr ⟨by linarith, by linarith⟩
    calc
      (1 / 2 - s.re) * Real.log ‖w‖ - (1 / 2 - s.re) * Real.log s.im
          = (1 / 2 - s.re) * (Real.log ‖w‖ - Real.log s.im) := by ring
      _ ≤ |(1 / 2 - s.re) * (Real.log ‖w‖ - Real.log s.im)| := le_abs_self _
      _ = |1 / 2 - s.re| * |Real.log ‖w‖ - Real.log s.im| := abs_mul _ _
      _ ≤ (1 / 4 : ℝ) * Real.log 2 := mul_le_mul h1 hlog_w_diff (abs_nonneg _) (by positivity)
  have hstir_up : Real.log ‖Complex.Gamma w‖ ≤
      (w.re - 1 / 2) * Real.log ‖w‖ - w.im * w.arg - w.re + Real.log (2 * Real.pi) / 2 +
        1 / (6 * ‖w‖) := by
    have hw_slit : w ∈ slitPlane := Complex.mem_slitPlane_iff.mpr (Or.inl hw_re_pos)
    have hstir := (Complex.re_le_norm (TauCeti.stirlingRemainder w)).trans
      (TauCeti.norm_stirlingRemainder_lt_of_re_nonneg hw_re_pos.le hw0).le
    rw [TauCeti.stirlingRemainder_re hw_slit] at hstir
    linarith
  have h_div_w : 1 / (6 * ‖w‖) ≤ 1 / 2 := by
    calc
      1 / (6 * ‖w‖) ≤ 1 / (6 * 4) := by gcongr
      _ ≤ 1 / 2 := by norm_num
  have hlog_gam_exp : Real.log ‖Complex.Gamma w‖ + (Real.pi / 2) * s.im ≤
      (1 / 2 - s.re) * Real.log s.im + K := by
    have hre_sub : w.re - 1 / 2 = 1 / 2 - s.re := by linarith
    have him_arg_eq : (Real.pi / 2) * s.im - w.im * w.arg = α * s.im := by
      dsimp [α]
      rw [hw_im]
      ring
    rw [hre_sub] at hstir_up
    dsimp [K]
    linarith [hstir_up, hlog_term, him_arg_eq, hα_bd, hw_re_lo, h_div_w]
  have hgam_ne : Complex.Gamma w ≠ 0 := Complex.Gamma_ne_zero_of_re_pos hw_re_pos
  have hgam_bd : ‖Complex.Gamma (1 - s)‖ * Real.exp ((Real.pi / 2) * s.im) ≤
      Real.exp K * s.im ^ (1 / 2 - s.re) := by
    have hexp := Real.exp_le_exp.mpr hlog_gam_exp
    rw [Real.exp_add, Real.exp_add, Real.exp_log (norm_pos_iff.mpr hgam_ne),
      mul_comm (1 / 2 - s.re), ← Real.rpow_def_of_pos him_pos,
      mul_comm (s.im ^ (1 / 2 - s.re)) (Real.exp K)] at hexp
    simpa [w] using hexp
  calc
    ‖zetaChi s‖ = ‖(2 : ℂ) ^ s‖ * ‖(Real.pi : ℂ) ^ (s - 1)‖ *
        ‖Complex.sin (Real.pi * s / 2)‖ * ‖Complex.Gamma (1 - s)‖ := by
      simp only [zetaChi_def, norm_mul]
    _ ≤ 2 * 1 * Real.exp ((Real.pi / 2) * s.im) * ‖Complex.Gamma (1 - s)‖ := by
      gcongr
    _ = 2 * (‖Complex.Gamma (1 - s)‖ * Real.exp ((Real.pi / 2) * s.im)) := by ring
    _ ≤ 2 * (Real.exp K * s.im ^ (1 / 2 - s.re)) := by gcongr
    _ = (2 * Real.exp K) * s.im ^ (1 / 2 - s.re) := by ring

end PaperLib.RiemannSiegel
