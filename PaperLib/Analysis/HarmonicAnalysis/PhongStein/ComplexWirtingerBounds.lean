/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The PaperLib contributors
-/
module

public import PaperLib.Analysis.HarmonicAnalysis.PhongStein.ComplexCutoff
public import Mathlib.Algebra.Polynomial.Derivative
public import Mathlib.Analysis.Calculus.ContDiff.Defs
public import Mathlib.Analysis.Calculus.FDeriv.Basic
public import Mathlib.Analysis.SpecialFunctions.Pow.Real
public import Mathlib.MeasureTheory.Integral.Bochner.Basic
public import TauCeti.RingTheory.Polynomial.RootEnumeration

import Mathlib.Analysis.Calculus.ContDiff.Bounds
import Mathlib.Analysis.Calculus.ContDiff.Operations
import Mathlib.Analysis.Calculus.Deriv.Inv
import Mathlib.Analysis.Calculus.Deriv.Polynomial
import Mathlib.Analysis.Calculus.FDeriv.Add
import Mathlib.Analysis.Calculus.FDeriv.Comp
import Mathlib.Analysis.Calculus.FDeriv.Mul
import Mathlib.Analysis.Complex.ExponentialBounds
import Mathlib.Analysis.Complex.Norm
import Mathlib.Analysis.Complex.RealDeriv
import Mathlib.Analysis.SpecialFunctions.Integrals.Basic
import Mathlib.MeasureTheory.Integral.Lebesgue.Add
import Mathlib.MeasureTheory.Measure.Lebesgue.VolumeOfBalls
import Mathlib.Topology.Algebra.Polynomial
import Mathlib.Topology.Order.Compact
import Mathlib.Topology.Order.Lattice
import TauCeti.Analysis.Calculus.LineDeriv.IntegrationByParts
import TauCeti.Analysis.Complex.Wirtinger.Basic
import TauCeti.MeasureTheory.Integral.PolarCoord

/-!
# Wirtinger Integration by Parts and Pointwise Complex Polynomial Cluster Bounds

Develops the Wirtinger derivative integration-by-parts identity, planar covering and polar tail
estimates, and pointwise double integration-by-parts bounds used to prove two-dimensional complex
polynomial cluster oscillatory integral inequalities.

Specifically, for the holomorphic Wirtinger derivative
$\partial_z f(w) = \frac{1}{2}(\partial_x f(w) - i \partial_y f(w))$ (`MeasureTheory.wirtingerDz`)
and a complex polynomial $\Phi \in \mathbb{C}[X]$, we establish:

* Integration by parts (`MeasureTheory.integral_exp_I_re_mul_eq_wirtinger`) for
  $\int_{\mathbb{C}} e^{i\,\mathrm{Re}\,\Phi(w)} g(w)\,\mathrm{d}w$ when $g \in C_c^1(\mathbb{C})$
  vanishes on an open neighborhood of the roots of $\Phi'$.
* Planar closed-ball union measure bounds (`MeasureTheory.volume_real_iUnion_complexClosedBall_le`),
  Cauchy--Schwarz for square-integrable real functions
  (`MeasureTheory.integral_mul_le_sqrt_mul_sqrt_of_integrable`), indicator norm bounds
  (`MeasureTheory.integral_indicator_const_mul_norm_le`), and polar tail bounds for
  $(\min_l |w - z_l|)^{-p}$ (`MeasureTheory.integral_rmin_indicator_rpow_neg_le`).
* The pointwise double-IBP cluster bound (`MeasureTheory.complexCluster_outer_integrand_le`)
  combining logarithmic derivative estimates for $\Phi'$ with the cluster radius lower bound
  $|\Phi'(w)| \ge r / (2^k M^2)$ outside the $M$-balls around the critical points.

All results are proved under standard Lean axioms.

## References

* Reuben Wheeler, *Root structures of polynomials with sparse exponents*, arXiv:2204.05046
  (2022) (source licensed under CC BY 4.0).
-/

public section

noncomputable section

open Complex MeasureTheory Polynomial Set Filter
open scoped ContDiff Real Topology

namespace MeasureTheory

/-! ### Wirtinger integration by parts on `ℂ` -/

section WirtingerIBP

/-- The holomorphic Wirtinger derivative
$\partial_z f(w) = \frac{1}{2}(\partial_x f(w) - i \partial_y f(w))$
of a function $f : \mathbb{C} \to \mathbb{C}$ evaluated at $w \in \mathbb{C}$. -/
def wirtingerDz (f : ℂ → ℂ) (w : ℂ) : ℂ :=
  TauCeti.wirtingerDeriv f w 1

/-- Unapplied formula for `wirtingerDz` in terms of the real Fréchet derivative. -/
theorem wirtingerDz_def (f : ℂ → ℂ) :
    wirtingerDz f =
      fun w ↦ (2 : ℂ)⁻¹ * (fderiv ℝ f w 1 - Complex.I * fderiv ℝ f w Complex.I) := by
  ext w
  simp [wirtingerDz, TauCeti.wirtingerDeriv_apply]

/-- Evaluation of `wirtingerDz f w` in terms of the real Fréchet derivative of $f$ at $w$. -/
@[simp]
theorem wirtingerDz_apply (f : ℂ → ℂ) (w : ℂ) :
    wirtingerDz f w = (2 : ℂ)⁻¹ * (fderiv ℝ f w 1 - Complex.I * fderiv ℝ f w Complex.I) := by
  simp [wirtingerDz, TauCeti.wirtingerDeriv_apply]

private lemma integral_wirtingerDz_eq_zero {H : ℂ → ℂ} (hH : ContDiff ℝ 1 H)
    (hsupp : HasCompactSupport H) : ∫ w : ℂ, wirtingerDz H w = 0 := by
  simp only [wirtingerDz_apply]
  rw [integral_const_mul,
    integral_sub (TauCeti.integrable_fderiv_apply_of_hasCompactSupport hH hsupp 1)
      ((TauCeti.integrable_fderiv_apply_of_hasCompactSupport hH hsupp Complex.I).const_mul _),
    integral_const_mul,
    TauCeti.integral_fderiv_apply_eq_zero_of_hasCompactSupport hH hsupp 1,
    TauCeti.integral_fderiv_apply_eq_zero_of_hasCompactSupport hH hsupp Complex.I]
  simp

private lemma wirtingerDz_holomorphic {h : ℂ → ℂ} {w : ℂ} (hh : DifferentiableAt ℂ h w) :
    wirtingerDz h w = deriv h w := by
  rw [wirtingerDz, hh.wirtingerDeriv_eq_fderiv, fderiv_eq_smul_deriv]
  simp

private lemma wirtingerDz_mul {f g : ℂ → ℂ} {w : ℂ} (hf : DifferentiableAt ℝ f w)
    (hg : DifferentiableAt ℝ g w) :
    wirtingerDz (fun u ↦ f u * g u) w = f w * wirtingerDz g w + wirtingerDz f w * g w := by
  simpa only [wirtingerDz, smul_eq_mul] using TauCeti.wirtingerDeriv_smul_apply hf hg 1

/-- Linearity of `wirtingerDz` under left multiplication by a complex constant. -/
theorem wirtingerDz_const_mul {c : ℂ} {f : ℂ → ℂ} {w : ℂ}
    (hf : DifferentiableAt ℝ f w) :
    wirtingerDz (fun u ↦ c * f u) w = c * wirtingerDz f w := by
  rw [wirtingerDz_mul (differentiableAt_const c) hf]
  simp [wirtingerDz_apply]

private lemma contDiff_poly_eval (P : ℂ[X]) (n : ℕ∞) :
    ContDiff ℝ n (fun u : ℂ ↦ P.eval u) := by
  have heq : (fun u : ℂ ↦ P.eval u) = fun u : ℂ ↦ ∑ i ∈ P.support, P.coeff i * u ^ i := by
    ext u
    exact P.eval_eq_sum
  rw [heq]
  exact ContDiff.sum fun i _ ↦ contDiff_const.mul (contDiff_id.pow i)

private lemma wirtingerDz_re_poly (F : ℂ[X]) (w : ℂ) :
    wirtingerDz (fun u ↦ ((F.eval u).re : ℂ)) w = (2 : ℂ)⁻¹ * F.derivative.eval w := by
  have hF : DifferentiableAt ℂ (fun u ↦ F.eval u) w := F.differentiableAt
  have hre : HasFDerivAt (fun u ↦ ((F.eval u).re : ℂ))
      (Complex.ofRealCLM.comp
        (Complex.reCLM.comp ((fderiv ℂ (fun u ↦ F.eval u) w).restrictScalars ℝ))) w :=
    Complex.ofRealCLM.hasFDerivAt.comp w
      (Complex.reCLM.hasFDerivAt.comp w (hF.hasFDerivAt.restrictScalars ℝ))
  rw [wirtingerDz_apply, hre.fderiv]
  simp only [ContinuousLinearMap.comp_apply, ContinuousLinearMap.coe_restrictScalars',
    Complex.reCLM_apply, Complex.ofRealCLM_apply]
  have hd : fderiv ℂ (fun u ↦ F.eval u) w 1 = F.derivative.eval w := by
    rw [fderiv_eq_smul_deriv, F.deriv]
    simp
  have hdI : fderiv ℂ (fun u ↦ F.eval u) w Complex.I = F.derivative.eval w * Complex.I := by
    have := (fderiv ℂ (fun u ↦ F.eval u) w).map_smul Complex.I 1
    rw [smul_eq_mul, mul_one, hd, smul_eq_mul, mul_comm] at this
    exact this
  rw [hd, hdI]
  apply Complex.ext <;> simp

private lemma wirtingerDz_exp_re_poly (F : ℂ[X]) (w : ℂ) :
    wirtingerDz (fun u ↦ Complex.exp (Complex.I * ((F.eval u).re : ℂ))) w =
      (Complex.I / 2) * F.derivative.eval w *
        Complex.exp (Complex.I * ((F.eval w).re : ℂ)) := by
  have hF : DifferentiableAt ℂ (fun u ↦ F.eval u) w := F.differentiableAt
  have hre : DifferentiableAt ℝ (fun u ↦ ((F.eval u).re : ℂ)) w :=
    Complex.ofRealCLM.differentiableAt.comp w
      (Complex.reCLM.differentiableAt.comp w (hF.restrictScalars ℝ))
  have hre_I : HasFDerivAt (fun u ↦ Complex.I * ((F.eval u).re : ℂ))
      (Complex.I • fderiv ℝ (fun u ↦ ((F.eval u).re : ℂ)) w) w :=
    hre.hasFDerivAt.const_smul Complex.I
  have hexp : HasDerivAt Complex.exp (Complex.exp (Complex.I * ((F.eval w).re : ℂ)))
      (Complex.I * ((F.eval w).re : ℂ)) :=
    Complex.hasDerivAt_exp _
  have hcomp_has := (hexp.hasFDerivAt.restrictScalars ℝ).comp w hre_I
  change HasFDerivAt (fun u ↦ Complex.exp (Complex.I * ((F.eval u).re : ℂ))) _ w at hcomp_has
  rw [wirtingerDz_apply, hcomp_has.fderiv]
  simp only [ContinuousLinearMap.comp_apply, ContinuousLinearMap.coe_restrictScalars',
    smul_apply, ContinuousLinearMap.toSpanSingleton_apply, smul_eq_mul]
  have hdz := wirtingerDz_re_poly F w
  rw [wirtingerDz_apply] at hdz
  calc (2 : ℂ)⁻¹ *
      ((Complex.I * fderiv ℝ (fun u ↦ ↑(F.eval u).re) w 1) *
          Complex.exp (Complex.I * ↑(F.eval w).re) -
        Complex.I * ((Complex.I * fderiv ℝ (fun u ↦ ↑(F.eval u).re) w Complex.I) *
          Complex.exp (Complex.I * ↑(F.eval w).re)))
      = Complex.I * Complex.exp (Complex.I * ↑(F.eval w).re) *
          ((2 : ℂ)⁻¹ * (fderiv ℝ (fun u ↦ ↑(F.eval u).re) w 1 -
            Complex.I * fderiv ℝ (fun u ↦ ↑(F.eval u).re) w Complex.I)) := by ring
    _ = Complex.I * Complex.exp (Complex.I * ↑(F.eval w).re) *
          ((2 : ℂ)⁻¹ * F.derivative.eval w) := by rw [hdz]
    _ = (Complex.I / 2) * F.derivative.eval w * Complex.exp (Complex.I * ↑(F.eval w).re) := by
        ring

/-- Dividing a $C^n$ function $g : \mathbb{C} \to \mathbb{C}$ by a polynomial $P \in \mathbb{C}[X]$
preserves $C^n$ regularity when $g$ vanishes on an open neighborhood $U$ containing all roots of
$P$. -/
theorem contDiff_div_poly_of_vanish_on_open {g : ℂ → ℂ} {P : ℂ[X]} {U : Set ℂ}
    {n : ℕ∞} (hU : IsOpen U) (hg : ContDiff ℝ n g) (hU_zero : ∀ w ∈ U, g w = 0)
    (hroots : ∀ w : ℂ, P.eval w = 0 → w ∈ U) :
    ContDiff ℝ n (fun w ↦ g w / P.eval w) := by
  rw [contDiff_iff_contDiffAt]
  intro w
  by_cases hPw : P.eval w = 0
  · have hev : (fun u ↦ g u / P.eval u) =ᶠ[𝓝 w] 0 := by
      filter_upwards [hU.mem_nhds (hroots w hPw)] with u hu
      simp [hU_zero u hu]
    exact (contDiffAt_const (c := (0 : ℂ))).congr_of_eventuallyEq hev
  · have hg_at : ContDiffAt ℝ (n : ℕ∞ω) g w := hg.contDiffAt
    have hP_at : ContDiffAt ℝ (n : ℕ∞ω) (fun u : ℂ ↦ P.eval u) w :=
      (contDiff_poly_eval P n).contDiffAt
    have hdiv : (fun u ↦ g u / P.eval u) = fun u ↦ g u * (P.eval u)⁻¹ := by
      ext u; exact div_eq_mul_inv _ _
    rw [hdiv]
    exact hg_at.mul (hP_at.inv hPw)

/-- Dividing a compactly supported function $g : \mathbb{C} \to \mathbb{C}$ by a polynomial
preserves compact support. -/
theorem hasCompactSupport_div_poly {g : ℂ → ℂ} (hsupp : HasCompactSupport g) (P : ℂ[X]) :
    HasCompactSupport (fun w ↦ g w / P.eval w) := by
  refine hsupp.mono fun w hw ↦ ?_
  by_contra hg0
  simp [Function.notMem_support.mp hg0] at hw

/-- Continuity of `wirtingerDz H` for $H \in C^1(\mathbb{C}; \mathbb{C})$. -/
theorem continuous_wirtingerDz {H : ℂ → ℂ} (hH : ContDiff ℝ 1 H) :
    Continuous (wirtingerDz H) := by
  rw [wirtingerDz_def]
  have hfd := hH.continuous_fderiv one_ne_zero
  exact continuous_const.mul ((hfd.clm_apply continuous_const).sub
    (continuous_const.mul (hfd.clm_apply continuous_const)))

/-- $C^1$-regularity of `wirtingerDz H` for $H \in C^2(\mathbb{C}; \mathbb{C})$. -/
theorem contDiff_wirtingerDz {H : ℂ → ℂ} (hH : ContDiff ℝ 2 H) :
    ContDiff ℝ 1 (wirtingerDz H) := by
  rw [wirtingerDz_def]
  have hfd : ContDiff ℝ 1 (fderiv ℝ H) := hH.fderiv_right (m := 1) (by norm_num)
  exact contDiff_const.mul ((hfd.clm_apply contDiff_const).sub
    (contDiff_const.mul (hfd.clm_apply contDiff_const)))

/-- Compact support of `wirtingerDz H` for compactly supported $H : \mathbb{C} \to \mathbb{C}$. -/
theorem hasCompactSupport_wirtingerDz {H : ℂ → ℂ} (hsupp : HasCompactSupport H) :
    HasCompactSupport (wirtingerDz H) := by
  refine HasCompactSupport.of_support_subset_isCompact hsupp.isCompact fun w hw ↦ ?_
  by_contra hnot
  have hzero : H =ᶠ[𝓝 w] 0 := by
    filter_upwards [(isClosed_tsupport H).isOpen_compl.mem_nhds hnot] with u hu
    exact Function.notMem_support.mp fun hm ↦ hu (subset_tsupport H hm)
  exact hw (by simp [wirtingerDz_apply, hzero.fderiv_eq])

/-- **Wirtinger integration by parts for polynomial real-part phases**: if $F \in \mathbb{C}[X]$
and $g \in C_c^1(\mathbb{C}; \mathbb{C})$ vanishes on an open set $U$ containing all roots of $F'$,
then
\[
  \int_{\mathbb{C}} e^{i\,\mathrm{Re}\,F(w)} g(w)\,\mathrm{d}w
  = \int_{\mathbb{C}} e^{i\,\mathrm{Re}\,F(w)} \cdot 2 i \,
    \partial_z\!\left(\frac{g}{F'}\right)(w)\,\mathrm{d}w.
\] -/
theorem integral_exp_I_re_mul_eq_wirtinger {F : ℂ[X]} {g : ℂ → ℂ} {U : Set ℂ}
    (hU : IsOpen U) (hg : ContDiff ℝ 1 g) (hsupp : HasCompactSupport g)
    (hU_zero : ∀ w ∈ U, g w = 0) (hroots : ∀ w : ℂ, F.derivative.eval w = 0 → w ∈ U) :
    ∫ w : ℂ, Complex.exp (Complex.I * ((F.eval w).re : ℂ)) * g w =
      ∫ w : ℂ, Complex.exp (Complex.I * ((F.eval w).re : ℂ)) *
        (2 * Complex.I * wirtingerDz (fun u ↦ g u / F.derivative.eval u) w) := by
  let H : ℂ → ℂ := fun u ↦ g u / F.derivative.eval u
  have hH_cd : ContDiff ℝ 1 H := contDiff_div_poly_of_vanish_on_open hU hg hU_zero hroots
  have hH_supp : HasCompactSupport H := hasCompactSupport_div_poly hsupp F.derivative
  let E : ℂ → ℂ := fun w ↦ Complex.exp (Complex.I * ((F.eval w).re : ℂ))
  have hE_cd : ContDiff ℝ 1 E := by
    have hre : ContDiff ℝ 1 (fun w : ℂ ↦ ((F.eval w).re : ℂ)) :=
      Complex.ofRealCLM.contDiff.comp (Complex.reCLM.contDiff.comp (contDiff_poly_eval F 1))
    exact Complex.contDiff_exp.comp (contDiff_const.mul hre)
  have hEH_cd : ContDiff ℝ 1 (fun w ↦ E w * H w) := hE_cd.mul hH_cd
  have hEH_supp : HasCompactSupport (fun w ↦ E w * H w) := hH_supp.mul_left
  have hprod_eq : ∀ w : ℂ, wirtingerDz (fun u ↦ E u * H u) w =
      (Complex.I / 2) * (E w * g w) + E w * wirtingerDz H w := fun w ↦ by
    rw [wirtingerDz_mul (hE_cd.differentiable one_ne_zero w) (hH_cd.differentiable one_ne_zero w),
      wirtingerDz_exp_re_poly]
    by_cases hPw : F.derivative.eval w = 0
    · have hg0 : g w = 0 := hU_zero w (hroots w hPw)
      have hH0 : H w = 0 := by simp [H, hg0]
      rw [hH0, hg0]; ring
    · dsimp only [H]; field_simp [hPw]; ring
  have hint1 : Integrable (fun w ↦ E w * g w) volume :=
    (hE_cd.continuous.mul hg.continuous).integrable_of_hasCompactSupport hsupp.mul_left
  have hint2 : Integrable (fun w ↦ E w * wirtingerDz H w) volume :=
    (hE_cd.continuous.mul (continuous_wirtingerDz hH_cd)).integrable_of_hasCompactSupport
      (hasCompactSupport_wirtingerDz hH_supp).mul_left
  have hzero : ∫ w : ℂ, ((Complex.I / 2) * (E w * g w) + E w * wirtingerDz H w) = 0 := by
    simp_rw [← hprod_eq]
    exact integral_wirtingerDz_eq_zero hEH_cd hEH_supp
  rw [integral_add (hint1.const_mul _) hint2, integral_const_mul] at hzero
  have hmain : ∫ w : ℂ, E w * g w = -(2 / Complex.I) * ∫ w : ℂ, E w * wirtingerDz H w := by
    have hI2 : (Complex.I / 2 : ℂ) ≠ 0 := by simp
    have hdiv : ∫ w : ℂ, E w * g w = (-(∫ w : ℂ, E w * wirtingerDz H w)) / (Complex.I / 2) :=
      eq_div_of_mul_eq hI2 (by linear_combination hzero)
    rw [hdiv]; field_simp
  rw [hmain, ← integral_const_mul]
  refine integral_congr_ae (.of_forall fun w ↦ ?_)
  have h2I : -(2 / Complex.I) = 2 * Complex.I := by
    field_simp
    simp [Complex.I_sq]
  calc -(2 / Complex.I) * (E w * wirtingerDz H w)
      = (2 * Complex.I) * (E w * wirtingerDz H w) := by rw [h2I]
    _ = E w * (2 * Complex.I * wirtingerDz H w) := by ring

end WirtingerIBP

/-! ### Ball volume bounds, planar polar tail estimates, and Cauchy--Schwarz -/

section ClusterPrelims

private lemma volume_real_closedBall_le (c : ℂ) {r : ℝ} (hr : 0 ≤ r) :
    volume.real (Metric.closedBall c r) ≤ 4 * r ^ 2 := by
  rw [MeasureTheory.measureReal_def, Complex.volume_closedBall,
    ENNReal.toReal_mul, ENNReal.toReal_pow, ENNReal.toReal_ofReal hr, ENNReal.coe_toReal]
  have hpi : (NNReal.pi : ℝ) ≤ 4 := Real.pi_le_four
  nlinarith [sq_nonneg r]

/-- Measure bound for a finite union of $k$ closed disks of radius $r \ge 0$ in $\mathbb{C}$:
$\mathrm{vol}\!\left(\bigcup_{l=1}^k \overline{B}(z_l, r)\right) \le 4 k r^2$. -/
theorem volume_real_iUnion_complexClosedBall_le {k : ℕ} (z : Fin k → ℂ) {r : ℝ} (hr : 0 ≤ r) :
    volume.real (⋃ l : Fin k, Metric.closedBall (z l) r) ≤ (k : ℝ) * (4 * r ^ 2) := by
  have hfin : ∀ l : Fin k, volume (Metric.closedBall (z l) r) ≠ ⊤ := fun l ↦ by
    rw [Complex.volume_closedBall]
    exact ENNReal.mul_ne_top (ENNReal.pow_ne_top ENNReal.ofReal_ne_top) ENNReal.coe_ne_top
  have hle : volume.real (⋃ l : Fin k, Metric.closedBall (z l) r) ≤
      ∑ l : Fin k, volume.real (Metric.closedBall (z l) r) := by
    simp_rw [MeasureTheory.measureReal_def]
    rw [← ENNReal.toReal_sum (fun l _ ↦ hfin l)]
    refine ENNReal.toReal_mono (ENNReal.sum_ne_top.mpr fun l _ ↦ hfin l) ?_
    calc volume (⋃ l : Fin k, Metric.closedBall (z l) r)
        ≤ ∑' l : Fin k, volume (Metric.closedBall (z l) r) := measure_iUnion_le _
      _ = ∑ l : Fin k, volume (Metric.closedBall (z l) r) := tsum_fintype _
  refine hle.trans ?_
  calc ∑ l : Fin k, volume.real (Metric.closedBall (z l) r)
      ≤ ∑ _l : Fin k, 4 * r ^ 2 := Finset.sum_le_sum fun l _ ↦ volume_real_closedBall_le (z l) hr
    _ = (k : ℝ) * (4 * r ^ 2) := by simp [nsmul_eq_mul]

private lemma integral_annulus_rpow_neg_le (c : ℂ) {M R p : ℝ} (hM : 0 < M) (hMR : M ≤ R)
    (hp : 2 < p) :
    ∫ w in {w : ℂ | M ≤ ‖w - c‖ ∧ ‖w - c‖ ≤ R}, ‖w - c‖ ^ (-p) ≤
      (2 * Real.pi / (p - 2)) * M ^ (2 - p) := by
  let S : Set ℂ := {w : ℂ | M ≤ ‖w - c‖ ∧ ‖w - c‖ ≤ R}
  have hcont : ContinuousOn (fun w : ℂ ↦ ‖w - c‖ ^ (-p)) S :=
    ContinuousOn.rpow_const
      ((continuous_norm.comp (continuous_id.sub continuous_const)).continuousOn)
      fun w hw ↦ Or.inl (ne_of_gt (hM.trans_le hw.1))
  have hS_comp : IsCompact S := by
    refine (isCompact_closedBall c R).of_isClosed_subset ?_ fun w hw ↦ by
      simpa [Metric.mem_closedBall, dist_eq_norm] using hw.2
    exact (isClosed_le continuous_const
        (continuous_norm.comp (continuous_id.sub continuous_const))).inter
      (isClosed_le (continuous_norm.comp (continuous_id.sub continuous_const)) continuous_const)
  rw [TauCeti.integral_annulus_eq_integral_circleMap hM.le hMR
    (hcont.integrableOn_compact hS_comp)]
  have hpt : ∀ r ∈ Set.uIcc M R,
      r • (∫ θ in -Real.pi..Real.pi, ‖circleMap c r θ - c‖ ^ (-p)) =
        (2 * Real.pi) * r ^ (1 - p) := fun r hr ↦ by
    have hr_pos : 0 < r := hM.trans_le ((Set.uIcc_of_le hMR ▸ hr).1)
    have hθ : ∀ θ : ℝ, ‖circleMap c r θ - c‖ ^ (-p) = r ^ (-p) := fun θ ↦ by
      rw [circleMap_sub_center, norm_circleMap_zero, abs_of_pos hr_pos]
    simp_rw [hθ, intervalIntegral.integral_const, smul_eq_mul]
    have h1 : r = r ^ (1 : ℝ) := (Real.rpow_one r).symm
    calc r * ((Real.pi - -Real.pi) * r ^ (-p))
        = (2 * Real.pi) * (r ^ (1 : ℝ) * r ^ (-p)) := by rw [← h1]; ring
      _ = (2 * Real.pi) * r ^ (1 - p) := by
          rw [← Real.rpow_add hr_pos, sub_eq_add_neg]
  rw [intervalIntegral.integral_congr hpt, intervalIntegral.integral_const_mul]
  have hnot0 : (0 : ℝ) ∉ Set.uIcc M R := by
    rw [Set.uIcc_of_le hMR]
    exact fun h ↦ absurd (hM.trans_le h.1) (lt_irrefl 0)
  rw [integral_rpow (Or.inr ⟨by linarith, hnot0⟩), show (1 - p + 1 : ℝ) = 2 - p by ring]
  have hR_nonneg : 0 ≤ R ^ (2 - p) := (Real.rpow_pos_of_pos (hM.trans_le hMR) _).le
  have hfrac : (2 * Real.pi) * ((R ^ (2 - p) - M ^ (2 - p)) / (2 - p)) =
      (2 * Real.pi / (p - 2)) * (M ^ (2 - p) - R ^ (2 - p)) := by
    field_simp [show (2 - p : ℝ) ≠ 0 by linarith, show p - 2 ≠ 0 by linarith]
    ring
  rw [hfrac]
  exact mul_le_mul_of_nonneg_left (sub_le_self _ hR_nonneg)
    (div_nonneg (by positivity) (by linarith))

/-- Cauchy--Schwarz inequality for real-valued functions $u, v$ on a measure space whose product
and squares are integrable:
$\int u v\,\mathrm{d}\mu \le (\int u^2\,\mathrm{d}\mu)^{1/2} (\int v^2\,\mathrm{d}\mu)^{1/2}$. -/
theorem integral_mul_le_sqrt_mul_sqrt_of_integrable {α : Type*} [MeasurableSpace α]
    {μ : Measure α} {u v : α → ℝ}
    (huv : Integrable (fun w ↦ u w * v w) μ)
    (hu2 : Integrable (fun w ↦ u w ^ 2) μ)
    (hv2 : Integrable (fun w ↦ v w ^ 2) μ) :
    ∫ w, u w * v w ∂μ ≤ Real.sqrt (∫ w, u w ^ 2 ∂μ) * Real.sqrt (∫ w, v w ^ 2 ∂μ) := by
  set A : ℝ := ∫ w, u w ^ 2 ∂μ
  set B : ℝ := ∫ w, v w ^ 2 ∂μ
  have hA : 0 ≤ A := integral_nonneg fun w ↦ sq_nonneg _
  have hB : 0 ≤ B := integral_nonneg fun w ↦ sq_nonneg _
  rcases hA.eq_or_lt with hA0 | hA_pos
  · have hae : ∀ᵐ w ∂μ, u w ^ 2 = 0 :=
      (integral_eq_zero_iff_of_nonneg (fun w ↦ sq_nonneg _) hu2).mp hA0.symm
    have huv0 : (fun w ↦ u w * v w) =ᵐ[μ] fun _ ↦ (0 : ℝ) := by
      filter_upwards [hae] with w hw
      simp [sq_eq_zero_iff.mp hw]
    rw [integral_congr_ae huv0, integral_zero]
    positivity
  · rcases hB.eq_or_lt with hB0 | hB_pos
    · have hae : ∀ᵐ w ∂μ, v w ^ 2 = 0 :=
        (integral_eq_zero_iff_of_nonneg (fun w ↦ sq_nonneg _) hv2).mp hB0.symm
      have huv0 : (fun w ↦ u w * v w) =ᵐ[μ] fun _ ↦ (0 : ℝ) := by
        filter_upwards [hae] with w hw
        simp [sq_eq_zero_iff.mp hw]
      rw [integral_congr_ae huv0, integral_zero]
      positivity
    · set t : ℝ := Real.sqrt B / Real.sqrt A
      have ht : 0 < t := div_pos (Real.sqrt_pos.mpr hB_pos) (Real.sqrt_pos.mpr hA_pos)
      have hpt : ∀ w, 2 * (u w * v w) ≤ t * u w ^ 2 + t⁻¹ * v w ^ 2 := fun w ↦ by
        have hst_ne : Real.sqrt t ≠ 0 := (Real.sqrt_pos.mpr ht).ne'
        have h1 : (Real.sqrt t * u w - (Real.sqrt t)⁻¹ * v w) ^ 2 =
            t * u w ^ 2 - 2 * (u w * v w) + t⁻¹ * v w ^ 2 := by
          have hcan : Real.sqrt t * (Real.sqrt t)⁻¹ = 1 := mul_inv_cancel₀ hst_ne
          calc (Real.sqrt t * u w - (Real.sqrt t)⁻¹ * v w) ^ 2
              = (Real.sqrt t) ^ 2 * u w ^ 2 -
                  2 * (Real.sqrt t * (Real.sqrt t)⁻¹) * (u w * v w) +
                  ((Real.sqrt t)⁻¹) ^ 2 * v w ^ 2 := by ring
            _ = t * u w ^ 2 - 2 * 1 * (u w * v w) + t⁻¹ * v w ^ 2 := by
                rw [Real.sq_sqrt ht.le, inv_pow, Real.sq_sqrt ht.le, hcan]
            _ = t * u w ^ 2 - 2 * (u w * v w) + t⁻¹ * v w ^ 2 := by ring
        linarith [sq_nonneg (Real.sqrt t * u w - (Real.sqrt t)⁻¹ * v w)]
      have hint := integral_mono (huv.const_mul 2)
        ((hu2.const_mul t).add (hv2.const_mul t⁻¹)) hpt
      change ∫ w, 2 * (u w * v w) ∂μ ≤
          ∫ w, (t * u w ^ 2 + t⁻¹ * v w ^ 2) ∂μ at hint
      rw [integral_const_mul, integral_add (hu2.const_mul t) (hv2.const_mul t⁻¹),
        integral_const_mul, integral_const_mul] at hint
      have hrhs : t * A + t⁻¹ * B = 2 * (Real.sqrt A * Real.sqrt B) := by
        have hneA : Real.sqrt A ≠ 0 := (Real.sqrt_pos.mpr hA_pos).ne'
        have hneB : Real.sqrt B ≠ 0 := (Real.sqrt_pos.mpr hB_pos).ne'
        calc t * A + t⁻¹ * B
            = (Real.sqrt B / Real.sqrt A) * Real.sqrt A ^ 2 +
                (Real.sqrt B / Real.sqrt A)⁻¹ * Real.sqrt B ^ 2 := by
              rw [Real.sq_sqrt hA, Real.sq_sqrt hB]
          _ = 2 * (Real.sqrt A * Real.sqrt B) := by field_simp [hneA, hneB]; ring
      linarith

private lemma norm_iteratedFDeriv_two_mul_le {f g : ℂ → ℂ} (hf : ContDiff ℝ 2 f)
    (hg : ContDiff ℝ 2 g) (w : ℂ) :
    ‖iteratedFDeriv ℝ 2 (fun u ↦ f u * g u) w‖ ≤
      ‖f w‖ * ‖iteratedFDeriv ℝ 2 g w‖ + 2 * ‖fderiv ℝ f w‖ * ‖fderiv ℝ g w‖ +
        ‖iteratedFDeriv ℝ 2 f w‖ * ‖g w‖ := by
  have h := norm_iteratedFDeriv_mul_le (N := (2 : ℕ∞ω)) hf hg w le_rfl
  simp only [Finset.sum_range_succ, Finset.range_zero, Finset.sum_empty, zero_add,
    Nat.choose_zero_right, Nat.cast_one, one_mul, Nat.sub_zero, norm_iteratedFDeriv_zero,
    Nat.choose_one_right, Nat.cast_ofNat, Nat.reduceSub, norm_iteratedFDeriv_one,
    Nat.choose_self] at h
  linarith

private lemma fderiv_mul_complex {f g : ℂ → ℂ} {w : ℂ} (hf : DifferentiableAt ℝ f w)
    (hg : DifferentiableAt ℝ g w) :
    fderiv ℝ (fun u ↦ f u * g u) w = f w • fderiv ℝ g w + g w • fderiv ℝ f w :=
  (hf.hasFDerivAt.mul hg.hasFDerivAt).fderiv

/-- Integrability and upper bound for $c \mathbf{1}_K(w) \|f(w)\|$ on a compact set
$K \subseteq \mathbb{C}$ when $f$ is continuous and uniformly bounded by $A$. -/
theorem integral_indicator_const_mul_norm_le {E : Type*} [NormedAddCommGroup E]
    {K : Set ℂ} (hK_comp : IsCompact K) {f : ℂ → E} (hf : Continuous f)
    {c A : ℝ} (hc : 0 ≤ c) (hfA : ∀ w : ℂ, ‖f w‖ ≤ A) :
    Integrable (fun w ↦ K.indicator (fun _ ↦ c) w * ‖f w‖) volume ∧
    ∫ w : ℂ, K.indicator (fun _ ↦ c) w * ‖f w‖ ≤ volume.real K * (c * A) := by
  have hK_meas : MeasurableSet K := hK_comp.isClosed.measurableSet
  have hK_ne_top : volume K ≠ ⊤ := hK_comp.measure_lt_top.ne
  have hdom_int : Integrable (K.indicator fun _ ↦ c * A) volume :=
    (integrableOn_const hK_ne_top).integrable_indicator hK_meas
  have hint : Integrable (fun w ↦ K.indicator (fun _ ↦ c) w * ‖f w‖) volume := by
    refine hdom_int.mono' ((aestronglyMeasurable_const.indicator hK_meas).mul
      hf.norm.aestronglyMeasurable) (.of_forall fun w ↦ ?_)
    rw [Real.norm_of_nonneg (mul_nonneg (Set.indicator_nonneg (fun _ _ ↦ hc) w)
      (norm_nonneg _))]
    by_cases hw : w ∈ K
    · simp only [Set.indicator_of_mem hw]
      exact mul_le_mul_of_nonneg_left (hfA w) hc
    · simp only [Set.indicator_of_notMem hw, zero_mul, le_refl]
  refine ⟨hint, ?_⟩
  calc ∫ w : ℂ, K.indicator (fun _ ↦ c) w * ‖f w‖
      ≤ ∫ w : ℂ, K.indicator (fun _ ↦ c * A) w := integral_mono hint hdom_int fun w ↦ by
        by_cases hw : w ∈ K
        · simp only [Set.indicator_of_mem hw]
          exact mul_le_mul_of_nonneg_left (hfA w) hc
        · simp only [Set.indicator_of_notMem hw, zero_mul, le_refl]
    _ = volume.real K * (c * A) := by
        rw [integral_indicator hK_meas]
        simp [smul_eq_mul]

end ClusterPrelims

/-! ### Pointwise Wirtinger expansion and complex polynomial cluster helpers -/

section ComplexClusterHelpers

private lemma norm_wirtingerDz_le (f : ℂ → ℂ) (w : ℂ) :
    ‖wirtingerDz f w‖ ≤ ‖fderiv ℝ f w‖ := by
  simpa [wirtingerDz] using TauCeti.norm_wirtingerDeriv_apply_le f w 1

private lemma norm_wirtingerDz_wirtingerDz_le {g : ℂ → ℂ} (hg : ContDiff ℝ 2 g) (w : ℂ) :
    ‖wirtingerDz (wirtingerDz g) w‖ ≤ ‖iteratedFDeriv ℝ 2 g w‖ := by
  have hg' : DifferentiableAt ℝ (fderiv ℝ g) w :=
    (hg.contDiffAt.fderiv_right (m := 1) le_rfl).differentiableAt one_ne_zero
  have hclm : ∀ v : ℂ, DifferentiableAt ℝ (fun u ↦ fderiv ℝ g u v) w := fun v ↦
    hg'.clm_apply (differentiableAt_const v)
  have hfderiv_v : ∀ a v : ℂ,
      fderiv ℝ (fun u ↦ fderiv ℝ g u v) w a = iteratedFDeriv ℝ 2 g w ![a, v] := fun a v ↦ by
    rw [fderiv_clm_apply hg' (differentiableAt_const v)]
    simp [iteratedFDeriv_two_apply]
  have hfd_dz : ∀ a : ℂ, fderiv ℝ (wirtingerDz g) w a =
      (2 : ℂ)⁻¹ * (iteratedFDeriv ℝ 2 g w ![a, 1] -
        Complex.I * iteratedFDeriv ℝ 2 g w ![a, Complex.I]) := fun a ↦ by
    have heq : wirtingerDz g = fun u ↦
        (2 : ℂ)⁻¹ * (fderiv ℝ g u 1 - Complex.I * fderiv ℝ g u Complex.I) := wirtingerDz_def g
    have hdiff_sub : DifferentiableAt ℝ
        (fun u ↦ fderiv ℝ g u 1 - Complex.I * fderiv ℝ g u Complex.I) w :=
      (hclm 1).sub ((differentiableAt_const Complex.I).mul (hclm Complex.I))
    have hfd_sub : fderiv ℝ (fun u ↦ fderiv ℝ g u 1 - Complex.I * fderiv ℝ g u Complex.I) w =
        fderiv ℝ (fun u ↦ fderiv ℝ g u 1) w -
          Complex.I • fderiv ℝ (fun u ↦ fderiv ℝ g u Complex.I) w :=
      ((hclm 1).hasFDerivAt.sub ((hclm Complex.I).hasFDerivAt.const_smul Complex.I)).fderiv
    have hfd_mul : fderiv ℝ (wirtingerDz g) w =
        (2 : ℂ)⁻¹ • fderiv ℝ (fun u ↦ fderiv ℝ g u 1 - Complex.I * fderiv ℝ g u Complex.I) w := by
      rw [heq]
      exact (hdiff_sub.hasFDerivAt.const_smul (2 : ℂ)⁻¹).fderiv
    rw [hfd_mul, smul_apply, hfd_sub, sub_apply, smul_apply,
      hfderiv_v a 1, hfderiv_v a Complex.I, smul_eq_mul, smul_eq_mul]
  have hdz2 : wirtingerDz (wirtingerDz g) w =
      (4 : ℂ)⁻¹ * (iteratedFDeriv ℝ 2 g w ![1, 1] -
        Complex.I * iteratedFDeriv ℝ 2 g w ![1, Complex.I] -
        Complex.I * iteratedFDeriv ℝ 2 g w ![Complex.I, 1] +
        Complex.I ^ 2 * iteratedFDeriv ℝ 2 g w ![Complex.I, Complex.I]) := by
    rw [wirtingerDz_apply, hfd_dz 1, hfd_dz Complex.I]
    ring
  have hunit : ∀ a b : ℂ, ‖a‖ = 1 → ‖b‖ = 1 →
      ‖iteratedFDeriv ℝ 2 g w ![a, b]‖ ≤ ‖iteratedFDeriv ℝ 2 g w‖ := fun a b ha hb ↦ by
    simpa [Fin.prod_univ_two, ha, hb] using
      ContinuousMultilinearMap.le_opNorm (iteratedFDeriv ℝ 2 g w) ![a, b]
  have h11 := hunit 1 1 norm_one norm_one
  have h1I : ‖Complex.I * iteratedFDeriv ℝ 2 g w ![1, Complex.I]‖ ≤ ‖iteratedFDeriv ℝ 2 g w‖ := by
    rw [norm_mul, Complex.norm_I, one_mul]
    exact hunit 1 Complex.I norm_one Complex.norm_I
  have hI1 : ‖Complex.I * iteratedFDeriv ℝ 2 g w ![Complex.I, 1]‖ ≤ ‖iteratedFDeriv ℝ 2 g w‖ := by
    rw [norm_mul, Complex.norm_I, one_mul]
    exact hunit Complex.I 1 Complex.norm_I norm_one
  have hII :
      ‖Complex.I ^ 2 * iteratedFDeriv ℝ 2 g w ![Complex.I, Complex.I]‖ ≤
        ‖iteratedFDeriv ℝ 2 g w‖ := by
    rw [norm_mul, norm_pow, Complex.norm_I, one_pow, one_mul]
    exact hunit Complex.I Complex.I Complex.norm_I Complex.norm_I
  have htri : ‖iteratedFDeriv ℝ 2 g w ![1, 1] -
        Complex.I * iteratedFDeriv ℝ 2 g w ![1, Complex.I] -
        Complex.I * iteratedFDeriv ℝ 2 g w ![Complex.I, 1] +
        Complex.I ^ 2 * iteratedFDeriv ℝ 2 g w ![Complex.I, Complex.I]‖ ≤
      4 * ‖iteratedFDeriv ℝ 2 g w‖ := by
    calc ‖iteratedFDeriv ℝ 2 g w ![1, 1] -
          Complex.I * iteratedFDeriv ℝ 2 g w ![1, Complex.I] -
          Complex.I * iteratedFDeriv ℝ 2 g w ![Complex.I, 1] +
          Complex.I ^ 2 * iteratedFDeriv ℝ 2 g w ![Complex.I, Complex.I]‖
        ≤ ‖iteratedFDeriv ℝ 2 g w ![1, 1] -
            Complex.I * iteratedFDeriv ℝ 2 g w ![1, Complex.I] -
            Complex.I * iteratedFDeriv ℝ 2 g w ![Complex.I, 1]‖ +
          ‖Complex.I ^ 2 * iteratedFDeriv ℝ 2 g w ![Complex.I, Complex.I]‖ := norm_add_le _ _
      _ ≤ (‖iteratedFDeriv ℝ 2 g w ![1, 1] -
              Complex.I * iteratedFDeriv ℝ 2 g w ![1, Complex.I]‖ +
            ‖Complex.I * iteratedFDeriv ℝ 2 g w ![Complex.I, 1]‖) +
          ‖Complex.I ^ 2 * iteratedFDeriv ℝ 2 g w ![Complex.I, Complex.I]‖ := by
          gcongr; exact norm_sub_le _ _
      _ ≤ ((‖iteratedFDeriv ℝ 2 g w ![1, 1]‖ +
              ‖Complex.I * iteratedFDeriv ℝ 2 g w ![1, Complex.I]‖) +
            ‖Complex.I * iteratedFDeriv ℝ 2 g w ![Complex.I, 1]‖) +
          ‖Complex.I ^ 2 * iteratedFDeriv ℝ 2 g w ![Complex.I, Complex.I]‖ := by
          gcongr; exact norm_sub_le _ _
      _ ≤ 4 * ‖iteratedFDeriv ℝ 2 g w‖ := by linarith
  rw [hdz2, norm_mul, norm_inv, show (4 : ℂ) = ((4 : ℝ) : ℂ) by norm_num, Complex.norm_real,
    Real.norm_of_nonneg (by norm_num)]
  calc (4 : ℝ)⁻¹ * ‖iteratedFDeriv ℝ 2 g w ![1, 1] -
        Complex.I * iteratedFDeriv ℝ 2 g w ![1, Complex.I] -
        Complex.I * iteratedFDeriv ℝ 2 g w ![Complex.I, 1] +
        Complex.I ^ 2 * iteratedFDeriv ℝ 2 g w ![Complex.I, Complex.I]‖
      ≤ (4 : ℝ)⁻¹ * (4 * ‖iteratedFDeriv ℝ 2 g w‖) := by gcongr
    _ = ‖iteratedFDeriv ℝ 2 g w‖ := by ring

private lemma wirtingerDz_double_div_poly {g : ℂ → ℂ} {P : ℂ[X]} (hg : ContDiff ℝ 2 g)
    {w : ℂ} (hPw : P.eval w ≠ 0) :
    wirtingerDz (fun u ↦ wirtingerDz (fun v ↦ g v / P.eval v) u / P.eval u) w =
      wirtingerDz (wirtingerDz g) w / P.eval w ^ 2 -
        3 * wirtingerDz g w * (P.derivative.eval w / P.eval w) / P.eval w ^ 2 +
        g w * (3 * (P.derivative.eval w / P.eval w) ^ 2 -
          P.derivative.derivative.eval w / P.eval w) / P.eval w ^ 2 := by
  have hinv_has : ∀ u, P.eval u ≠ 0 →
      HasDerivAt (fun v ↦ (P.eval v)⁻¹) (-P.derivative.eval u / (P.eval u) ^ 2) u := fun u hu ↦
    (P.hasDerivAt u).inv hu
  have hfirst : ∀ u, P.eval u ≠ 0 →
      wirtingerDz (fun v ↦ g v / P.eval v) u =
        wirtingerDz g u * (P.eval u)⁻¹ - g u * P.derivative.eval u * (P.eval u ^ 2)⁻¹ :=
    fun u hu ↦ by
      have hg_diff : DifferentiableAt ℝ g u := hg.differentiable two_ne_zero u
      have hinv_c : DifferentiableAt ℂ (fun v ↦ (P.eval v)⁻¹) u := (hinv_has u hu).differentiableAt
      have hdiv_eq : (fun v ↦ g v / P.eval v) = fun v ↦ g v * (P.eval v)⁻¹ := by
        ext v; rw [div_eq_mul_inv]
      rw [hdiv_eq, wirtingerDz_mul hg_diff (hinv_c.restrictScalars ℝ),
        wirtingerDz_holomorphic hinv_c, (hinv_has u hu).deriv]
      ring
  have hopen : IsOpen {u : ℂ | P.eval u ≠ 0} := P.continuous.isOpen_preimage _ isOpen_ne
  let f₁ : ℂ → ℂ := fun u ↦ wirtingerDz g u * (P.eval u ^ 2)⁻¹
  let f₂ : ℂ → ℂ := fun u ↦ g u * (P.derivative.eval u * (P.eval u ^ 3)⁻¹)
  have hev : (fun u ↦ wirtingerDz (fun v ↦ g v / P.eval v) u / P.eval u) =ᶠ[𝓝 w]
      (f₁ - f₂) := by
    filter_upwards [hopen.mem_nhds hPw] with u hu
    change wirtingerDz (fun v ↦ g v / P.eval v) u / P.eval u = f₁ u - f₂ u
    dsimp only [f₁, f₂]
    rw [hfirst u hu]
    field_simp [hu]
  have hdz_eq : wirtingerDz (fun u ↦ wirtingerDz (fun v ↦ g v / P.eval v) u / P.eval u) w =
      wirtingerDz (f₁ - f₂) w := by
    simpa only [wirtingerDz] using congrArg (fun L : ℂ →L[ℂ] ℂ ↦ L 1) hev.wirtingerDeriv_eq
  rw [hdz_eq]
  have hinv2_has : HasDerivAt (fun u ↦ (P.eval u ^ 2)⁻¹)
      (-(2 * P.eval w * P.derivative.eval w) / (P.eval w ^ 2) ^ 2) w := by
    have hp2 : HasDerivAt (fun u ↦ P.eval u ^ 2) (2 * P.eval w * P.derivative.eval w) w := by
      convert (P.hasDerivAt w).fun_pow 2 using 1
      ring
    exact hp2.inv (pow_ne_zero 2 hPw)
  have hinv3_has : HasDerivAt (fun u ↦ P.derivative.eval u * (P.eval u ^ 3)⁻¹)
      (P.derivative.derivative.eval w * (P.eval w ^ 3)⁻¹ +
        P.derivative.eval w * (-(3 * P.eval w ^ 2 * P.derivative.eval w) / (P.eval w ^ 3) ^ 2))
      w := by
    have hp3 : HasDerivAt (fun u ↦ P.eval u ^ 3) (3 * P.eval w ^ 2 * P.derivative.eval w) w := by
      simpa [mul_comm, mul_assoc] using (P.hasDerivAt w).fun_pow 3
    exact (P.derivative.hasDerivAt w).mul (hp3.inv (pow_ne_zero 3 hPw))
  have hd_dzg : DifferentiableAt ℝ (wirtingerDz g) w :=
    (contDiff_wirtingerDz hg).differentiable one_ne_zero w
  have hd_g : DifferentiableAt ℝ g w := hg.differentiable two_ne_zero w
  have hd_t1 : DifferentiableAt ℝ f₁ w :=
    hd_dzg.mul (hinv2_has.differentiableAt.restrictScalars ℝ)
  have hd_t2 : DifferentiableAt ℝ f₂ w :=
    hd_g.mul (hinv3_has.differentiableAt.restrictScalars ℝ)
  have hsub : wirtingerDz (f₁ - f₂) w = wirtingerDz f₁ w - wirtingerDz f₂ w := by
    simpa only [wirtingerDz, sub_apply] using congrArg (fun L : ℂ →L[ℂ] ℂ ↦ L 1)
      (TauCeti.wirtingerDeriv_sub hd_t1 hd_t2)
  rw [hsub, wirtingerDz_mul hd_dzg (hinv2_has.differentiableAt.restrictScalars ℝ),
    wirtingerDz_mul hd_g (hinv3_has.differentiableAt.restrictScalars ℝ),
    wirtingerDz_holomorphic hinv2_has.differentiableAt,
    wirtingerDz_holomorphic hinv3_has.differentiableAt, hinv2_has.deriv, hinv3_has.deriv]
  field_simp [hPw]
  ring

private lemma prod_X_sub_C_log_deriv {ι : Type*} (s : Finset ι)
    (z : ι → ℂ) {w : ℂ} (hw : ∀ l ∈ s, w - z l ≠ 0) :
    (∏ l ∈ s, (X - C (z l))).eval w ≠ 0 ∧
    (derivative (∏ l ∈ s, (X - C (z l)))).eval w / (∏ l ∈ s, (X - C (z l))).eval w =
      ∑ l ∈ s, (w - z l)⁻¹ ∧
    ((derivative (∏ l ∈ s, (X - C (z l)))).eval w / (∏ l ∈ s, (X - C (z l))).eval w) ^ 2 -
      (derivative (derivative (∏ l ∈ s, (X - C (z l))))).eval w /
        (∏ l ∈ s, (X - C (z l))).eval w =
      ∑ l ∈ s, (w - z l)⁻¹ ^ 2 := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | insert a s ha ih =>
    have hwa : w - z a ≠ 0 := hw a (Finset.mem_insert_self a s)
    obtain ⟨hQ0, hQ1, hQ2⟩ := ih fun l hl ↦ hw l (Finset.mem_insert_of_mem hl)
    let Q : ℂ[X] := ∏ l ∈ s, (X - C (z l))
    have hQ0' : Q.eval w ≠ 0 := hQ0
    have hprod_eq : ∏ l ∈ insert a s, (X - C (z l)) = (X - C (z a)) * Q :=
      Finset.prod_insert ha
    have hd1 : derivative ((X - C (z a)) * Q) = Q + (X - C (z a)) * derivative Q := by
      simp [derivative_mul]
    have hd2 : derivative (derivative ((X - C (z a)) * Q)) =
        2 * derivative Q + (X - C (z a)) * derivative (derivative Q) := by
      rw [hd1, derivative_add, derivative_mul]
      simp
      ring
    have hev0 : ((X - C (z a)) * Q).eval w ≠ 0 := by
      rw [eval_mul, eval_sub, eval_X, eval_C]
      exact mul_ne_zero hwa hQ0'
    have hev1 : (derivative ((X - C (z a)) * Q)).eval w / ((X - C (z a)) * Q).eval w =
        (w - z a)⁻¹ + (derivative Q).eval w / Q.eval w := by
      rw [hd1]
      simp only [eval_add, eval_mul, eval_sub, eval_X, eval_C]
      field_simp [hwa, hQ0']
    have hev2 : (derivative (derivative ((X - C (z a)) * Q))).eval w /
        ((X - C (z a)) * Q).eval w =
        2 * (w - z a)⁻¹ * ((derivative Q).eval w / Q.eval w) +
          (derivative (derivative Q)).eval w / Q.eval w := by
      rw [hd2]
      simp only [eval_add, eval_mul, eval_ofNat, eval_sub, eval_X, eval_C]
      field_simp [hwa, hQ0']
    rw [hprod_eq]
    refine ⟨hev0, ?_, ?_⟩
    · rw [hev1, hQ1, Finset.sum_insert ha]
    · rw [hev1, hev2, Finset.sum_insert ha]
      linear_combination hQ2

private lemma poly_eq_C_mul_prod_X_sub_C {P : ℂ[X]} {k : ℕ} (hdeg : P.natDegree = k)
    {z : Fin k → ℂ} (hz : Polynomial.IsRootEnumeration P z) :
    P = C P.leadingCoeff * ∏ l : Fin k, (X - C (z l)) := by
  have h := hz.eq_C_mul_prod_X_sub_C (by
    change (P.map (RingHom.id ℂ)).natDegree ≤ Fintype.card (Fin k)
    rw [Polynomial.map_id, hdeg, Fintype.card_fin])
  change P.map (RingHom.id ℂ) =
    C (P.map (RingHom.id ℂ)).leadingCoeff * ∏ l : Fin k, (X - C (z l)) at h
  rwa [Polynomial.map_id] at h

private lemma poly_cluster_pointwise_bounds {P : ℂ[X]} {k : ℕ} (hk : 1 ≤ k)
    (hdeg : P.natDegree = k) {z : Fin k → ℂ} (hz : Polynomial.IsRootEnumeration P z)
    {M : ℝ} (hM : 0 < M)
    (hclust : ∀ j : Fin k, ∃ C : Finset (Fin k), j ∈ C ∧
      1 ≤ M ^ (C.card + 1) *
        (‖P.leadingCoeff‖ * ∏ l ∈ Finset.univ \ C, ‖z j - z l‖))
    {w : ℂ} (hw_out : ∀ l : Fin k, M ≤ ‖w - z l‖) :
    P.eval w ≠ 0 ∧
    (∃ j : Fin k, (∀ l : Fin k, ‖w - z j‖ ≤ ‖w - z l‖) ∧ M ≤ ‖w - z j‖ ∧
      ‖P.derivative.eval w / P.eval w‖ ≤ (k : ℝ) / ‖w - z j‖ ∧
      ‖3 * (P.derivative.eval w / P.eval w) ^ 2 - P.derivative.derivative.eval w / P.eval w‖ ≤
        3 * (k : ℝ) ^ 2 / ‖w - z j‖ ^ 2 ∧
      ‖P.eval w‖⁻¹ ≤ (2 : ℝ) ^ k * M ^ 2 / ‖w - z j‖) := by
  have hPne : P ≠ 0 := fun h0 ↦ by rw [h0, natDegree_zero] at hdeg; omega
  have hlc : P.leadingCoeff ≠ 0 := leadingCoeff_ne_zero.mpr hPne
  have hfac := poly_eq_C_mul_prod_X_sub_C hdeg hz
  have hwz : ∀ l : Fin k, w - z l ≠ 0 := fun l hl ↦ by
    have := hw_out l; rw [hl, norm_zero] at this; linarith
  obtain ⟨hQ0, hQ1, hQ2⟩ := prod_X_sub_C_log_deriv Finset.univ z fun l _ ↦ hwz l
  have hQ_eval : P.eval w = P.leadingCoeff * (∏ l : Fin k, (X - C (z l))).eval w := by
    conv_lhs => rw [hfac]
    simp
  have hPw : P.eval w ≠ 0 := by rw [hQ_eval]; exact mul_ne_zero hlc hQ0
  have hP1 : P.derivative.eval w / P.eval w = ∑ l : Fin k, (w - z l)⁻¹ := by
    have hd : P.derivative = C P.leadingCoeff * derivative (∏ l : Fin k, (X - C (z l))) := by
      conv_lhs => rw [hfac]; simp [derivative_mul]
    rw [hd, eval_mul, eval_C, hQ_eval, mul_div_mul_left _ _ hlc]
    exact hQ1
  have hP2 : (P.derivative.eval w / P.eval w) ^ 2 - P.derivative.derivative.eval w / P.eval w =
      ∑ l : Fin k, (w - z l)⁻¹ ^ 2 := by
    have hd2 : P.derivative.derivative =
        C P.leadingCoeff * derivative (derivative (∏ l : Fin k, (X - C (z l)))) := by
      conv_lhs => rw [hfac]; simp [derivative_mul]
    rw [hP1, ← hQ1, hd2, eval_mul, eval_C, hQ_eval, mul_div_mul_left _ _ hlc]
    exact hQ2
  obtain ⟨j, _, hj_min⟩ := Finset.exists_min_image Finset.univ (fun l : Fin k ↦ ‖w - z l‖)
    ⟨⟨0, hk⟩, Finset.mem_univ _⟩
  set r := ‖w - z j‖
  have hrM : M ≤ r := hw_out j
  have hr_pos : 0 < r := hM.trans_le hrM
  have hb1 : ‖P.derivative.eval w / P.eval w‖ ≤ (k : ℝ) / r := by
    rw [hP1]
    calc ‖∑ l : Fin k, (w - z l)⁻¹‖
        ≤ ∑ l : Fin k, ‖(w - z l)⁻¹‖ := norm_sum_le _ _
      _ = ∑ l : Fin k, ‖w - z l‖⁻¹ := by simp_rw [norm_inv]
      _ ≤ ∑ _l : Fin k, r⁻¹ := Finset.sum_le_sum fun l _ ↦
          inv_anti₀ hr_pos (hj_min l (Finset.mem_univ l))
      _ = (k : ℝ) / r := by simp [div_eq_mul_inv]
  have hb2 : ‖3 * (P.derivative.eval w / P.eval w) ^ 2 -
      P.derivative.derivative.eval w / P.eval w‖ ≤ 3 * (k : ℝ) ^ 2 / r ^ 2 := by
    have hid : 3 * (P.derivative.eval w / P.eval w) ^ 2 -
        P.derivative.derivative.eval w / P.eval w =
        2 * (P.derivative.eval w / P.eval w) ^ 2 +
          ((P.derivative.eval w / P.eval w) ^ 2 - P.derivative.derivative.eval w / P.eval w) := by
      ring
    rw [hid, hP2]
    have hs2 : ‖∑ l : Fin k, (w - z l)⁻¹ ^ 2‖ ≤ (k : ℝ) / r ^ 2 :=
      (norm_sum_le _ _).trans (by
        calc ∑ l : Fin k, ‖(w - z l)⁻¹ ^ 2‖
            = ∑ l : Fin k, (‖w - z l‖ ^ 2)⁻¹ := by simp [norm_pow, norm_inv, inv_pow]
          _ ≤ ∑ _l : Fin k, (r ^ 2)⁻¹ := Finset.sum_le_sum fun l _ ↦
              inv_anti₀ (sq_pos_of_pos hr_pos)
                (pow_le_pow_left₀ hr_pos.le (hj_min l (Finset.mem_univ l)) 2)
          _ = (k : ℝ) / r ^ 2 := by simp [div_eq_mul_inv])
    have hsq1 : 2 * ‖(P.derivative.eval w / P.eval w) ^ 2‖ ≤ 2 * (k : ℝ) ^ 2 / r ^ 2 := by
      rw [norm_pow]
      calc 2 * ‖P.derivative.eval w / P.eval w‖ ^ 2
          ≤ 2 * ((k : ℝ) / r) ^ 2 := by gcongr
        _ = 2 * (k : ℝ) ^ 2 / r ^ 2 := by ring
    have hk_le : (k : ℝ) ≤ (k : ℝ) ^ 2 := by
      have hk1 : (1 : ℝ) ≤ k := Nat.one_le_cast.mpr hk
      nlinarith
    calc ‖2 * (P.derivative.eval w / P.eval w) ^ 2 + ∑ l : Fin k, (w - z l)⁻¹ ^ 2‖
        ≤ ‖2 * (P.derivative.eval w / P.eval w) ^ 2‖ + ‖∑ l : Fin k, (w - z l)⁻¹ ^ 2‖ :=
          norm_add_le _ _
      _ ≤ 2 * (k : ℝ) ^ 2 / r ^ 2 + (k : ℝ) / r ^ 2 := by
          gcongr; simpa [norm_mul, norm_pow] using hsq1
      _ ≤ 2 * (k : ℝ) ^ 2 / r ^ 2 + (k : ℝ) ^ 2 / r ^ 2 := by gcongr
      _ = 3 * (k : ℝ) ^ 2 / r ^ 2 := by ring
  obtain ⟨C, hjC, hC⟩ := hclust j
  have hc_pos : 1 ≤ C.card := Finset.one_le_card.mpr ⟨j, hjC⟩
  have hPnorm_eq : ‖P.eval w‖ =
      ‖P.leadingCoeff‖ * (∏ l ∈ C, ‖w - z l‖) * (∏ l ∈ Finset.univ \ C, ‖w - z l‖) := by
    conv_lhs => rw [hfac]
    simp only [eval_mul, eval_C, eval_prod, eval_sub, eval_X, norm_mul, norm_prod]
    rw [← Finset.prod_sdiff (Finset.subset_univ C), mul_comm (∏ l ∈ Finset.univ \ C, _), mul_assoc]
  have hprodC : r ^ C.card ≤ ∏ l ∈ C, ‖w - z l‖ :=
    (Finset.prod_const r).symm.le.trans
      (Finset.prod_le_prod₀ (fun _ _ ↦ hr_pos.le) fun l _ ↦ hj_min l (Finset.mem_univ l))
  have hprodCc : ((2 : ℝ) ^ k)⁻¹ * ∏ l ∈ Finset.univ \ C, ‖z j - z l‖ ≤
      ∏ l ∈ Finset.univ \ C, ‖w - z l‖ := by
    have hpow : ((2 : ℝ) ^ k)⁻¹ ≤ (2⁻¹ : ℝ) ^ (Finset.univ \ C).card := by
      rw [inv_pow]
      exact inv_anti₀ (by positivity)
        (pow_le_pow_right₀ one_le_two (by simpa using Finset.card_le_univ (Finset.univ \ C)))
    calc ((2 : ℝ) ^ k)⁻¹ * ∏ l ∈ Finset.univ \ C, ‖z j - z l‖
        ≤ (2⁻¹ : ℝ) ^ (Finset.univ \ C).card * ∏ l ∈ Finset.univ \ C, ‖z j - z l‖ := by gcongr
      _ = ∏ l ∈ Finset.univ \ C, (2⁻¹ * ‖z j - z l‖) := by
          rw [← Finset.prod_const, ← Finset.prod_mul_distrib]
      _ ≤ ∏ l ∈ Finset.univ \ C, ‖w - z l‖ :=
          Finset.prod_le_prod₀ (fun _ _ ↦ by positivity) fun l _ ↦ by
            have htri := norm_sub_le (w - z l) (w - z j)
            rw [sub_sub_sub_cancel_left] at htri
            linarith [hj_min l (Finset.mem_univ l)]
  have hratio : r / M ^ 2 ≤ r ^ C.card / M ^ (C.card + 1) := by
    have h1 : (1 : ℝ) ≤ (r / M) ^ (C.card - 1) := one_le_pow₀ ((one_le_div hM).mpr hrM)
    have heq : C.card = (C.card - 1) + 1 := (Nat.sub_add_cancel hc_pos).symm
    calc r / M ^ 2 = 1 * (r / M ^ 2) := (one_mul _).symm
      _ ≤ (r / M) ^ (C.card - 1) * (r / M ^ 2) := by gcongr
      _ = r ^ ((C.card - 1) + 1) / M ^ ((C.card - 1) + 1 + 1) := by
          rw [div_pow, pow_succ r, pow_add M (C.card - 1) 2]; ring
      _ = r ^ C.card / M ^ (C.card + 1) := by rw [← heq]
  have hP_lb : ((2 : ℝ) ^ k)⁻¹ * (r / M ^ 2) ≤ ‖P.eval w‖ := by
    have hM_inv : (M ^ (C.card + 1))⁻¹ ≤
        ‖P.leadingCoeff‖ * ∏ l ∈ Finset.univ \ C, ‖z j - z l‖ :=
      (inv_le_iff_one_le_mul₀' (by positivity)).mpr hC
    calc ((2 : ℝ) ^ k)⁻¹ * (r / M ^ 2)
        ≤ ((2 : ℝ) ^ k)⁻¹ * (r ^ C.card / M ^ (C.card + 1)) := by gcongr
      _ = ((2 : ℝ) ^ k)⁻¹ * r ^ C.card * (M ^ (C.card + 1))⁻¹ := by ring
      _ ≤ ((2 : ℝ) ^ k)⁻¹ * r ^ C.card *
            (‖P.leadingCoeff‖ * ∏ l ∈ Finset.univ \ C, ‖z j - z l‖) := by gcongr
      _ = ‖P.leadingCoeff‖ * r ^ C.card *
            (((2 : ℝ) ^ k)⁻¹ * ∏ l ∈ Finset.univ \ C, ‖z j - z l‖) := by ring
      _ ≤ ‖P.leadingCoeff‖ * (∏ l ∈ C, ‖w - z l‖) *
            (∏ l ∈ Finset.univ \ C, ‖w - z l‖) := by gcongr
      _ = ‖P.eval w‖ := hPnorm_eq.symm
  have hP_inv : ‖P.eval w‖⁻¹ ≤ (2 : ℝ) ^ k * M ^ 2 / r := by
    calc ‖P.eval w‖⁻¹ ≤ (((2 : ℝ) ^ k)⁻¹ * (r / M ^ 2))⁻¹ := inv_anti₀ (by positivity) hP_lb
      _ = (2 : ℝ) ^ k * M ^ 2 / r := by field_simp
  exact ⟨hPw, j, fun l ↦ hj_min l (Finset.mem_univ l), hrM, hb1, hb2, hP_inv⟩

/-- Planar polar tail bound for the inverse $p$-th power ($p > 2$) of the distance
$r_{\min}(w) = \min_l \|w - z_l\|$ on a compact outer region $S_{\mathrm{out}}$ satisfying
$M \le r_{\min}(w)$ and $\|w - z_l\| \le R$. -/
theorem integral_rmin_indicator_rpow_neg_le {k : ℕ} (hk : 1 ≤ k) (z : Fin k → ℂ)
    {S_out : Set ℂ} (hS_comp : IsCompact S_out) {M R p : ℝ} (hM : 0 < M) (hMR : M ≤ R)
    (hp : 2 < p)
    (hS_rmin_ge : ∀ w ∈ S_out,
      M ≤ Finset.univ.inf' ⟨⟨0, hk⟩, Finset.mem_univ _⟩ fun l : Fin k ↦ ‖w - z l‖)
    (hS_R_bound : ∀ w ∈ S_out, ∀ l : Fin k, ‖w - z l‖ ≤ R) :
    let rmin : ℂ → ℝ := fun w ↦
      Finset.univ.inf' ⟨⟨0, hk⟩, Finset.mem_univ _⟩ fun l : Fin k ↦ ‖w - z l‖
    Integrable (S_out.indicator fun u ↦ rmin u ^ (-p)) volume ∧
    ∫ w : ℂ, S_out.indicator (fun u ↦ rmin u ^ (-p)) w ≤
      (k : ℝ) * ((2 * Real.pi / (p - 2)) * M ^ (2 - p)) := by
  intro rmin
  have hS_meas : MeasurableSet S_out := hS_comp.isClosed.measurableSet
  have hrmin_cont : Continuous rmin :=
    Continuous.finset_inf'_apply ⟨⟨0, hk⟩, Finset.mem_univ _⟩ fun l _ ↦
      continuous_norm.comp (continuous_id.sub continuous_const)
  have hS_int : Integrable (S_out.indicator fun u ↦ rmin u ^ (-p)) volume := by
    have hcont : ContinuousOn (fun u ↦ rmin u ^ (-p)) S_out :=
      hrmin_cont.continuousOn.rpow_const fun u hu ↦ Or.inl (hM.trans_le (hS_rmin_ge u hu)).ne'
    exact (hcont.integrableOn_compact hS_comp).integrable_indicator hS_meas
  let A : Fin k → Set ℂ := fun l ↦ {u : ℂ | M ≤ ‖u - z l‖ ∧ ‖u - z l‖ ≤ R}
  have hA_closed : ∀ l : Fin k, IsClosed (A l) := fun l ↦ by
    have hn : Continuous (fun u : ℂ ↦ ‖u - z l‖) :=
      continuous_norm.comp (continuous_id.sub continuous_const)
    exact (isClosed_le continuous_const hn).inter (isClosed_le hn continuous_const)
  have hA_int : ∀ l : Fin k, Integrable ((A l).indicator fun u ↦ ‖u - z l‖ ^ (-p)) volume :=
    fun l ↦ by
      have hn : Continuous (fun u : ℂ ↦ ‖u - z l‖) :=
        continuous_norm.comp (continuous_id.sub continuous_const)
      have hA_comp : IsCompact (A l) :=
        (isCompact_closedBall (z l) R).of_isClosed_subset (hA_closed l) fun u hu ↦
          Metric.mem_closedBall.mpr (by simpa [dist_eq_norm] using hu.2)
      have hcont : ContinuousOn (fun u ↦ ‖u - z l‖ ^ (-p)) (A l) :=
        hn.continuousOn.rpow_const fun u hu ↦ Or.inl (hM.trans_le hu.1).ne'
      exact (hcont.integrableOn_compact hA_comp).integrable_indicator (hA_closed l).measurableSet
  have hdom : ∀ w : ℂ, S_out.indicator (fun u ↦ rmin u ^ (-p)) w ≤
      ∑ l : Fin k, (A l).indicator (fun u ↦ ‖u - z l‖ ^ (-p)) w := fun w ↦ by
    by_cases hwS : w ∈ S_out
    · obtain ⟨l₀, _, hl₀⟩ := Finset.exists_min_image Finset.univ
        (fun l : Fin k ↦ ‖w - z l‖) ⟨⟨0, hk⟩, Finset.mem_univ _⟩
      have hrmin_l₀ : rmin w = ‖w - z l₀‖ := le_antisymm
        (Finset.inf'_le (fun l : Fin k ↦ ‖w - z l‖) (Finset.mem_univ l₀))
        (Finset.le_inf' _ _ fun l _ ↦ hl₀ l (Finset.mem_univ l))
      have hw_Al₀ : w ∈ A l₀ := ⟨hrmin_l₀ ▸ hS_rmin_ge w hwS, hS_R_bound w hwS l₀⟩
      calc S_out.indicator (fun u ↦ rmin u ^ (-p)) w
          = ‖w - z l₀‖ ^ (-p) := by rw [Set.indicator_of_mem hwS, hrmin_l₀]
        _ = (A l₀).indicator (fun u ↦ ‖u - z l₀‖ ^ (-p)) w := by
            rw [Set.indicator_of_mem hw_Al₀]
        _ ≤ ∑ l : Fin k, (A l).indicator (fun u ↦ ‖u - z l‖ ^ (-p)) w :=
            Finset.single_le_sum
              (f := fun l : Fin k ↦ (A l).indicator (fun u ↦ ‖u - z l‖ ^ (-p)) w)
              (fun l _ ↦ Set.indicator_nonneg (fun _ _ ↦ Real.rpow_nonneg (norm_nonneg _) _) w)
              (Finset.mem_univ l₀)
    · rw [Set.indicator_of_notMem hwS]
      exact Finset.sum_nonneg fun l _ ↦
        Set.indicator_nonneg (fun _ _ ↦ Real.rpow_nonneg (norm_nonneg _) _) w
  refine ⟨hS_int, ?_⟩
  have hmono := integral_mono hS_int (integrable_finsetSum Finset.univ fun l _ ↦ hA_int l) hdom
  rw [integral_finsetSum Finset.univ fun l _ ↦ hA_int l] at hmono
  refine hmono.trans ?_
  calc ∑ l : Fin k, ∫ w : ℂ, (A l).indicator (fun u ↦ ‖u - z l‖ ^ (-p)) w
      = ∑ l : Fin k, ∫ w in A l, ‖w - z l‖ ^ (-p) := by
        refine Finset.sum_congr rfl fun l _ ↦ integral_indicator (hA_closed l).measurableSet
    _ ≤ ∑ _l : Fin k, (2 * Real.pi / (p - 2)) * M ^ (2 - p) :=
        Finset.sum_le_sum fun l _ ↦ integral_annulus_rpow_neg_le (z l) hM hMR hp
    _ = (k : ℝ) * ((2 * Real.pi / (p - 2)) * M ^ (2 - p)) := by simp [nsmul_eq_mul]

/-- Pointwise bound on the outer integrand $4 \|\partial_z H_2(w)\|$ arising from two Wirtinger
integrations by parts against the cluster cutoff $\chi_{z, M}$, decomposed into compact-collar
terms on $K = \bigcup_l \overline{B}(z_l, 2M)$ and polar tail terms in $r_{\min}(w)^{-3}$ and
$r_{\min}(w)^{-4}$. -/
theorem complexCluster_outer_integrand_le
    {Φ : ℂ[X]} {k : ℕ} (hk : 1 ≤ k) (hdeg : Φ.derivative.natDegree = k)
    {z : Fin k → ℂ} (hz : Polynomial.IsRootEnumeration Φ.derivative z)
    {M : ℝ} (hM : 0 < M)
    (hclust : ∀ j : Fin k, ∃ C : Finset (Fin k), j ∈ C ∧
      1 ≤ M ^ (C.card + 1) *
        (‖Φ.derivative.leadingCoeff‖ * ∏ l ∈ Finset.univ \ C, ‖z j - z l‖))
    {φ : ℂ → ℂ} (hφ : ContDiff ℝ 2 φ)
    {w : ℂ} (hw_out : ∀ l : Fin k, M ≤ ‖w - z l‖) :
    let χ : ℂ → ℂ := complexClusterCutoff z M
    let g : ℂ → ℂ := fun u ↦ χ u * φ u
    let H₁ : ℂ → ℂ := fun u ↦ g u / Φ.derivative.eval u
    let H₂ : ℂ → ℂ := fun u ↦ wirtingerDz H₁ u / Φ.derivative.eval u
    let K : Set ℂ := ⋃ l : Fin k, Metric.closedBall (z l) (2 * M)
    let rmin : ℂ → ℝ := fun u ↦
      Finset.univ.inf' ⟨⟨0, hk⟩, Finset.mem_univ _⟩ fun l : Fin k ↦ ‖u - z l‖
    let c₁₂ : ℝ := 4 * (3 * (k : ℝ) ^ 2 * 432 +
      ((k : ℝ) * 228312 + (k : ℝ) ^ 2 * 432 ^ 2)) * (2 : ℝ) ^ (2 * k)
    let c₃ : ℝ := 8 * (k : ℝ) * 432 * (2 : ℝ) ^ (2 * k) * M
    let c₄ : ℝ := 4 * (2 : ℝ) ^ (2 * k) * M ^ 2
    let c₅ : ℝ := 12 * (k : ℝ) * (2 : ℝ) ^ (2 * k) * M ^ 4
    let c₆ : ℝ := 12 * (k : ℝ) ^ 2 * (2 : ℝ) ^ (2 * k) * M ^ 4
    4 * ‖wirtingerDz H₂ w‖ ≤
      K.indicator (fun _ ↦ c₁₂) w * ‖φ w‖ +
        c₃ * (K.indicator (fun _ ↦ (1 : ℝ)) w * ‖fderiv ℝ φ w‖) +
        c₄ * ‖iteratedFDeriv ℝ 2 φ w‖ +
        c₅ * (‖fderiv ℝ φ w‖ * rmin w ^ (-3 : ℝ)) +
        c₆ * (‖φ w‖ * rmin w ^ (-4 : ℝ)) := by
  intro χ g H₁ H₂ K rmin c₁₂ c₃ c₄ c₅ c₆
  let P : ℂ[X] := Φ.derivative
  have hχ_cd : ContDiff ℝ 2 χ := (complexClusterCutoff_contDiff z M).of_le (by simp)
  have hg_cd : ContDiff ℝ 2 g := hχ_cd.mul hφ
  obtain ⟨hPw, j, hj_min, hrM, hbP1, hbP2, hP_inv⟩ :=
    poly_cluster_pointwise_bounds hk hdeg hz hM hclust hw_out
  have hrmin_eq : rmin w = ‖w - z j‖ := le_antisymm
    (Finset.inf'_le (fun l : Fin k ↦ ‖w - z l‖) (Finset.mem_univ j))
    (Finset.le_inf' _ _ fun l _ ↦ hj_min l)
  set r := ‖w - z j‖
  have hr_pos : 0 < r := hM.trans_le hrM
  have hP_inv_sq : (‖P.eval w‖ ^ 2)⁻¹ ≤ (2 : ℝ) ^ (2 * k) * M ^ 4 / r ^ 2 := by
    rw [← inv_pow]
    calc (‖P.eval w‖⁻¹) ^ 2
        ≤ ((2 : ℝ) ^ k * M ^ 2 / r) ^ 2 :=
          pow_le_pow_left₀ (inv_nonneg.mpr (norm_nonneg _)) hP_inv 2
      _ = (2 : ℝ) ^ (2 * k) * M ^ 4 / r ^ 2 := by
          rw [div_pow, mul_pow, ← pow_mul, mul_comm k 2, ← pow_mul]
  have hP_inv_sq_M : (‖P.eval w‖ ^ 2)⁻¹ ≤ (2 : ℝ) ^ (2 * k) * M ^ 2 := by
    have hdiv : M ^ 4 / r ^ 2 ≤ M ^ 2 := by
      rw [div_le_iff₀ (sq_pos_of_pos hr_pos)]
      calc M ^ 4 = M ^ 2 * M ^ 2 := by ring
        _ ≤ M ^ 2 * r ^ 2 := by gcongr
    calc (‖P.eval w‖ ^ 2)⁻¹ ≤ (2 : ℝ) ^ (2 * k) * (M ^ 4 / r ^ 2) := by
          simpa [mul_div_assoc] using hP_inv_sq
      _ ≤ (2 : ℝ) ^ (2 * k) * M ^ 2 := by gcongr
  have hP_inv_cu : (‖P.eval w‖ ^ 2)⁻¹ * ((k : ℝ) / r) ≤
      (2 : ℝ) ^ (2 * k) * M ^ 4 * (k : ℝ) * r ^ (-3 : ℝ) := by
    calc (‖P.eval w‖ ^ 2)⁻¹ * ((k : ℝ) / r)
        ≤ ((2 : ℝ) ^ (2 * k) * M ^ 4 / r ^ 2) * ((k : ℝ) / r) := by gcongr
      _ = (2 : ℝ) ^ (2 * k) * M ^ 4 * (k : ℝ) * (r ^ 3)⁻¹ := by ring
      _ = (2 : ℝ) ^ (2 * k) * M ^ 4 * (k : ℝ) * r ^ (-3 : ℝ) := by
          rw [show (-3 : ℝ) = -((3 : ℕ) : ℝ) by norm_num, Real.rpow_neg hr_pos.le,
            Real.rpow_natCast]
  have hW := wirtingerDz_double_div_poly hg_cd hPw
  change wirtingerDz H₂ w = _ at hW
  have hD2g : ‖iteratedFDeriv ℝ 2 g w‖ ≤
      ‖iteratedFDeriv ℝ 2 φ w‖ + 2 * ‖fderiv ℝ χ w‖ * ‖fderiv ℝ φ w‖ +
        ‖iteratedFDeriv ℝ 2 χ w‖ * ‖φ w‖ := by
    have h := norm_iteratedFDeriv_two_mul_le hχ_cd hφ w
    have hχ1 : ‖χ w‖ ≤ 1 := norm_complexClusterCutoff_le_one z M w
    calc ‖iteratedFDeriv ℝ 2 g w‖
        ≤ ‖χ w‖ * ‖iteratedFDeriv ℝ 2 φ w‖ + 2 * ‖fderiv ℝ χ w‖ * ‖fderiv ℝ φ w‖ +
            ‖iteratedFDeriv ℝ 2 χ w‖ * ‖φ w‖ := h
      _ ≤ 1 * ‖iteratedFDeriv ℝ 2 φ w‖ + 2 * ‖fderiv ℝ χ w‖ * ‖fderiv ℝ φ w‖ +
            ‖iteratedFDeriv ℝ 2 χ w‖ * ‖φ w‖ := by gcongr
      _ = _ := by ring
  have hDg : ‖fderiv ℝ g w‖ ≤ ‖fderiv ℝ φ w‖ + ‖fderiv ℝ χ w‖ * ‖φ w‖ := by
    have hfd := fderiv_mul_complex (hχ_cd.differentiable two_ne_zero w)
      (hφ.differentiable two_ne_zero w)
    change fderiv ℝ g w = _ at hfd
    have hχ1 : ‖χ w‖ ≤ 1 := norm_complexClusterCutoff_le_one z M w
    calc ‖fderiv ℝ g w‖
        ≤ ‖χ w • fderiv ℝ φ w‖ + ‖φ w • fderiv ℝ χ w‖ := by rw [hfd]; exact norm_add_le _ _
      _ = ‖χ w‖ * ‖fderiv ℝ φ w‖ + ‖φ w‖ * ‖fderiv ℝ χ w‖ := by rw [norm_smul, norm_smul]
      _ ≤ 1 * ‖fderiv ℝ φ w‖ + ‖φ w‖ * ‖fderiv ℝ χ w‖ := by gcongr
      _ = ‖fderiv ℝ φ w‖ + ‖fderiv ℝ χ w‖ * ‖φ w‖ := by ring
  have hK_not : w ∉ K → ∀ l : Fin k, 2 * M < ‖w - z l‖ := fun hwK l ↦ by
    by_contra hle; push Not at hle
    exact hwK (Set.mem_iUnion.mpr ⟨l,
      Metric.mem_closedBall.mpr (by simpa [dist_eq_norm] using hle)⟩)
  have hχ_phi_bound :
      4 * ‖iteratedFDeriv ℝ 2 χ w‖ * ‖φ w‖ * (‖P.eval w‖ ^ 2)⁻¹ +
        12 * (‖fderiv ℝ χ w‖ * ‖φ w‖) * ‖P.derivative.eval w / P.eval w‖ *
          (‖P.eval w‖ ^ 2)⁻¹ ≤ K.indicator (fun _ ↦ c₁₂) w * ‖φ w‖ := by
    by_cases hwK : w ∈ K
    · rw [Set.indicator_of_mem hwK]
      have hle2 := norm_iteratedFDeriv_two_complexClusterCutoff_le z hM w
      have hle1 := norm_fderiv_complexClusterCutoff_le z hM w
      have hbP1_M : ‖P.derivative.eval w / P.eval w‖ ≤ (k : ℝ) / M :=
        hbP1.trans (div_le_div_of_nonneg_left (by positivity) hM hrM)
      have t1 : 4 * ‖iteratedFDeriv ℝ 2 χ w‖ * ‖φ w‖ * (‖P.eval w‖ ^ 2)⁻¹ ≤
          4 * ((k : ℝ) * 228312 + (k : ℝ) ^ 2 * 432 ^ 2) * (2 : ℝ) ^ (2 * k) * ‖φ w‖ := by
        calc 4 * ‖iteratedFDeriv ℝ 2 χ w‖ * ‖φ w‖ * (‖P.eval w‖ ^ 2)⁻¹
            ≤ 4 * (((k : ℝ) * 228312 + (k : ℝ) ^ 2 * 432 ^ 2) / M ^ 2) * ‖φ w‖ *
                ((2 : ℝ) ^ (2 * k) * M ^ 2) := by gcongr
          _ = 4 * ((k : ℝ) * 228312 + (k : ℝ) ^ 2 * 432 ^ 2) * (2 : ℝ) ^ (2 * k) * ‖φ w‖ := by
              field_simp [hM.ne']
      have t2 : 12 * (‖fderiv ℝ χ w‖ * ‖φ w‖) * ‖P.derivative.eval w / P.eval w‖ *
            (‖P.eval w‖ ^ 2)⁻¹ ≤
          12 * (k : ℝ) ^ 2 * 432 * (2 : ℝ) ^ (2 * k) * ‖φ w‖ := by
        calc 12 * (‖fderiv ℝ χ w‖ * ‖φ w‖) * ‖P.derivative.eval w / P.eval w‖ *
              (‖P.eval w‖ ^ 2)⁻¹
            ≤ 12 * (((k : ℝ) * 432 / M) * ‖φ w‖) * ((k : ℝ) / M) *
                ((2 : ℝ) ^ (2 * k) * M ^ 2) := by gcongr
          _ = 12 * (k : ℝ) ^ 2 * 432 * (2 : ℝ) ^ (2 * k) * ‖φ w‖ := by field_simp [hM.ne']
      calc _ ≤ 4 * ((k : ℝ) * 228312 + (k : ℝ) ^ 2 * 432 ^ 2) * (2 : ℝ) ^ (2 * k) * ‖φ w‖ +
              12 * (k : ℝ) ^ 2 * 432 * (2 : ℝ) ^ (2 * k) * ‖φ w‖ := add_le_add t1 t2
        _ = c₁₂ * ‖φ w‖ := by dsimp only [c₁₂]; ring
    · obtain ⟨h01, h02⟩ := complexClusterCutoff_derivs_zero_of_not_mem z hM (hK_not hwK)
      change fderiv ℝ χ w = 0 at h01
      change iteratedFDeriv ℝ 2 χ w = 0 at h02
      simp [h01, h02, hwK]
  have hDχ_Dφ_bound :
      4 * (2 * ‖fderiv ℝ χ w‖ * ‖fderiv ℝ φ w‖) * (‖P.eval w‖ ^ 2)⁻¹ ≤
        c₃ * (K.indicator (fun _ ↦ (1 : ℝ)) w * ‖fderiv ℝ φ w‖) := by
    by_cases hwK : w ∈ K
    · rw [Set.indicator_of_mem hwK, one_mul]
      have hle := norm_fderiv_complexClusterCutoff_le z hM w
      calc 4 * (2 * ‖fderiv ℝ χ w‖ * ‖fderiv ℝ φ w‖) * (‖P.eval w‖ ^ 2)⁻¹
          ≤ 4 * (2 * ((k : ℝ) * 432 / M) * ‖fderiv ℝ φ w‖) *
              ((2 : ℝ) ^ (2 * k) * M ^ 2) := by gcongr
        _ = c₃ * ‖fderiv ℝ φ w‖ := by dsimp only [c₃]; field_simp [hM.ne']; ring
    · have h0 := (complexClusterCutoff_derivs_zero_of_not_mem z hM (hK_not hwK)).1
      change fderiv ℝ χ w = 0 at h0
      simp [h0, hwK]
  have hD2φ_bound : 4 * ‖iteratedFDeriv ℝ 2 φ w‖ * (‖P.eval w‖ ^ 2)⁻¹ ≤
      c₄ * ‖iteratedFDeriv ℝ 2 φ w‖ := by
    calc 4 * ‖iteratedFDeriv ℝ 2 φ w‖ * (‖P.eval w‖ ^ 2)⁻¹
        ≤ 4 * ‖iteratedFDeriv ℝ 2 φ w‖ * ((2 : ℝ) ^ (2 * k) * M ^ 2) := by gcongr
      _ = c₄ * ‖iteratedFDeriv ℝ 2 φ w‖ := by dsimp only [c₄]; ring
  have hDφ_tail_bound :
      12 * ‖fderiv ℝ φ w‖ * ‖P.derivative.eval w / P.eval w‖ * (‖P.eval w‖ ^ 2)⁻¹ ≤
        c₅ * (‖fderiv ℝ φ w‖ * rmin w ^ (-3 : ℝ)) := by
    calc 12 * ‖fderiv ℝ φ w‖ * ‖P.derivative.eval w / P.eval w‖ * (‖P.eval w‖ ^ 2)⁻¹
        = 12 * ‖fderiv ℝ φ w‖ * ((‖P.eval w‖ ^ 2)⁻¹ * ‖P.derivative.eval w / P.eval w‖) := by
          ring
      _ ≤ 12 * ‖fderiv ℝ φ w‖ * ((‖P.eval w‖ ^ 2)⁻¹ * ((k : ℝ) / r)) := by gcongr
      _ ≤ 12 * ‖fderiv ℝ φ w‖ * ((2 : ℝ) ^ (2 * k) * M ^ 4 * (k : ℝ) * r ^ (-3 : ℝ)) := by
          gcongr
      _ = c₅ * (‖fderiv ℝ φ w‖ * rmin w ^ (-3 : ℝ)) := by
          rw [hrmin_eq]; dsimp only [c₅]; ring
  have hφ_tail_bound :
      4 * ‖g w‖ * ‖3 * (P.derivative.eval w / P.eval w) ^ 2 -
          P.derivative.derivative.eval w / P.eval w‖ * (‖P.eval w‖ ^ 2)⁻¹ ≤
        c₆ * (‖φ w‖ * rmin w ^ (-4 : ℝ)) := by
    have hg_le : ‖g w‖ ≤ ‖φ w‖ := by
      dsimp only [g]; rw [norm_mul]
      exact (mul_le_mul_of_nonneg_right (norm_complexClusterCutoff_le_one z M w)
        (norm_nonneg _)).trans_eq (one_mul _)
    calc 4 * ‖g w‖ * ‖3 * (P.derivative.eval w / P.eval w) ^ 2 -
          P.derivative.derivative.eval w / P.eval w‖ * (‖P.eval w‖ ^ 2)⁻¹
        ≤ 4 * ‖φ w‖ * (3 * (k : ℝ) ^ 2 / r ^ 2) *
            ((2 : ℝ) ^ (2 * k) * M ^ 4 / r ^ 2) := by gcongr
      _ = 12 * (k : ℝ) ^ 2 * (2 : ℝ) ^ (2 * k) * M ^ 4 * (‖φ w‖ * (r ^ 4)⁻¹) := by ring
      _ = c₆ * (‖φ w‖ * rmin w ^ (-4 : ℝ)) := by
          rw [hrmin_eq, show (-4 : ℝ) = -((4 : ℕ) : ℝ) by norm_num, Real.rpow_neg hr_pos.le,
            Real.rpow_natCast]
  have hW_norm : ‖wirtingerDz H₂ w‖ ≤
      (‖wirtingerDz (wirtingerDz g) w‖ +
        3 * ‖wirtingerDz g w‖ * ‖P.derivative.eval w / P.eval w‖ +
        ‖g w‖ * ‖3 * (P.derivative.eval w / P.eval w) ^ 2 -
          P.derivative.derivative.eval w / P.eval w‖) * (‖P.eval w‖ ^ 2)⁻¹ := by
    rw [hW]
    have h1 := norm_add_le
      (wirtingerDz (wirtingerDz g) w / P.eval w ^ 2 -
        3 * wirtingerDz g w * (P.derivative.eval w / P.eval w) / P.eval w ^ 2)
      (g w * (3 * (P.derivative.eval w / P.eval w) ^ 2 -
        P.derivative.derivative.eval w / P.eval w) / P.eval w ^ 2)
    have h2 := norm_sub_le (wirtingerDz (wirtingerDz g) w / P.eval w ^ 2)
      (3 * wirtingerDz g w * (P.derivative.eval w / P.eval w) / P.eval w ^ 2)
    have ha : ‖wirtingerDz (wirtingerDz g) w / P.eval w ^ 2‖ =
        ‖wirtingerDz (wirtingerDz g) w‖ / ‖P.eval w‖ ^ 2 := by rw [norm_div, norm_pow]
    have hb : ‖3 * wirtingerDz g w * (P.derivative.eval w / P.eval w) / P.eval w ^ 2‖ =
        3 * ‖wirtingerDz g w‖ * ‖P.derivative.eval w / P.eval w‖ / ‖P.eval w‖ ^ 2 := by
      rw [norm_div, norm_mul, norm_mul, norm_pow, show ‖(3 : ℂ)‖ = 3 by norm_num]
    have hc : ‖g w * (3 * (P.derivative.eval w / P.eval w) ^ 2 -
          P.derivative.derivative.eval w / P.eval w) / P.eval w ^ 2‖ =
        ‖g w‖ * ‖3 * (P.derivative.eval w / P.eval w) ^ 2 -
          P.derivative.derivative.eval w / P.eval w‖ / ‖P.eval w‖ ^ 2 := by
      rw [norm_div, norm_mul, norm_pow]
    rw [ha, hb] at h2
    rw [hc] at h1
    calc ‖wirtingerDz (wirtingerDz g) w / P.eval w ^ 2 -
          3 * wirtingerDz g w * (P.derivative.eval w / P.eval w) / P.eval w ^ 2 +
          g w * (3 * (P.derivative.eval w / P.eval w) ^ 2 -
            P.derivative.derivative.eval w / P.eval w) / P.eval w ^ 2‖
        ≤ (‖wirtingerDz (wirtingerDz g) w‖ / ‖P.eval w‖ ^ 2 +
            3 * ‖wirtingerDz g w‖ * ‖P.derivative.eval w / P.eval w‖ / ‖P.eval w‖ ^ 2) +
            ‖g w‖ * ‖3 * (P.derivative.eval w / P.eval w) ^ 2 -
              P.derivative.derivative.eval w / P.eval w‖ / ‖P.eval w‖ ^ 2 :=
          h1.trans (add_le_add h2 le_rfl)
      _ = _ := by rw [div_eq_mul_inv]; ring
  have hsplit_norm : 4 * ‖wirtingerDz H₂ w‖ ≤
      (4 * ‖iteratedFDeriv ℝ 2 χ w‖ * ‖φ w‖ * (‖P.eval w‖ ^ 2)⁻¹ +
        12 * (‖fderiv ℝ χ w‖ * ‖φ w‖) * ‖P.derivative.eval w / P.eval w‖ * (‖P.eval w‖ ^ 2)⁻¹) +
      4 * (2 * ‖fderiv ℝ χ w‖ * ‖fderiv ℝ φ w‖) * (‖P.eval w‖ ^ 2)⁻¹ +
      4 * ‖iteratedFDeriv ℝ 2 φ w‖ * (‖P.eval w‖ ^ 2)⁻¹ +
      12 * ‖fderiv ℝ φ w‖ * ‖P.derivative.eval w / P.eval w‖ * (‖P.eval w‖ ^ 2)⁻¹ +
      4 * ‖g w‖ * ‖3 * (P.derivative.eval w / P.eval w) ^ 2 -
        P.derivative.derivative.eval w / P.eval w‖ * (‖P.eval w‖ ^ 2)⁻¹ := by
    have hdz2_g : ‖wirtingerDz (wirtingerDz g) w‖ ≤ ‖iteratedFDeriv ℝ 2 g w‖ :=
      norm_wirtingerDz_wirtingerDz_le hg_cd w
    have hdz1_g : ‖wirtingerDz g w‖ ≤ ‖fderiv ℝ g w‖ := norm_wirtingerDz_le g w
    calc 4 * ‖wirtingerDz H₂ w‖
        ≤ 4 * ((‖wirtingerDz (wirtingerDz g) w‖ +
            3 * ‖wirtingerDz g w‖ * ‖P.derivative.eval w / P.eval w‖ +
            ‖g w‖ * ‖3 * (P.derivative.eval w / P.eval w) ^ 2 -
              P.derivative.derivative.eval w / P.eval w‖) * (‖P.eval w‖ ^ 2)⁻¹) := by gcongr
      _ ≤ 4 * (((‖iteratedFDeriv ℝ 2 φ w‖ + 2 * ‖fderiv ℝ χ w‖ * ‖fderiv ℝ φ w‖ +
            ‖iteratedFDeriv ℝ 2 χ w‖ * ‖φ w‖) +
            3 * (‖fderiv ℝ φ w‖ + ‖fderiv ℝ χ w‖ * ‖φ w‖) *
              ‖P.derivative.eval w / P.eval w‖ +
            ‖g w‖ * ‖3 * (P.derivative.eval w / P.eval w) ^ 2 -
              P.derivative.derivative.eval w / P.eval w‖) * (‖P.eval w‖ ^ 2)⁻¹) := by
          gcongr
          · exact hdz2_g.trans hD2g
          · exact hdz1_g.trans hDg
      _ = _ := by ring
  linarith only [hsplit_norm, hχ_phi_bound, hDχ_Dφ_bound, hD2φ_bound, hDφ_tail_bound, hφ_tail_bound]

end ComplexClusterHelpers

end MeasureTheory
