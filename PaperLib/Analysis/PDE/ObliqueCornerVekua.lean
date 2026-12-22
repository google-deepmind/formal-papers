/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The PaperLib contributors
-/
module

public import Mathlib.Analysis.Calculus.ContDiff.Defs
public import Mathlib.Analysis.Calculus.Deriv.Basic
public import Mathlib.Analysis.SpecialFunctions.Pow.Real
public import Mathlib.Analysis.SpecialFunctions.Trigonometric.Arctan
public import Mathlib.MeasureTheory.Integral.IntegrableOn
public import Mathlib.MeasureTheory.Measure.Lebesgue.Basic
public import Mathlib.Topology.UniformSpace.UniformConvergence

import Mathlib.Analysis.Calculus.ContDiff.Basic
import Mathlib.Analysis.Calculus.ContDiff.Operations
import Mathlib.Analysis.Calculus.Deriv.Prod
import Mathlib.Analysis.Calculus.DSlope
import Mathlib.Analysis.Calculus.FDeriv.Comp
import Mathlib.Analysis.Calculus.FDeriv.Mul
import Mathlib.Analysis.Calculus.FDeriv.Symmetric
import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.Analysis.Complex.RealDeriv
import Mathlib.Analysis.Complex.RemovableSingularity
import Mathlib.Analysis.SpecialFunctions.Integrals.Basic
import Mathlib.Analysis.SpecialFunctions.Pow.Deriv
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
import PaperLib.Analysis.PDE.BersVekuaSimilarity
import PaperLib.Analysis.PDE.ObliquePuncturedGradient

/-!
# Bers--Vekua Factorization and Corner Asymptotics for Pure Oblique Boundary Problems

This module establishes the principal corner asymptotic expansion for nonnegative locally
integrable $C^2$ solutions of the planar constant-drift elliptic equation
$\frac{1}{2} \Delta v - \mu_1 \partial_x v + \mu_2 \partial_y v = 0$ on a punctured half-plane
neighborhood with pure two-sided homogeneous oblique boundary conditions
$\partial_y^+ v(x, 0) - r_\pm \partial_x v(x, 0) = 0$ ($r_+ < r_-$).

Unwinding the corner angle by a slit-plane complex power reduces the complex gradient to a
real-symmetric generalized analytic function. Combining the Bers--Vekua similarity principle from
`PaperLib.Analysis.PDE.BersVekuaSimilarity` with the punctured $O(r^{-3})$ gradient bound from
`PaperLib.Analysis.PDE.ObliquePuncturedGradient` yields a meromorphic factorization whose
higher-order poles are ruled out by nonnegativity and boundary integrability, leaving the exact
leading polar profile.

## Main results

* `PaperLib.PDE.obliqueCorner_pureOblique_expansion`: existence of $C_0 \ge 0$ such that
  $r^\alpha v(r \cos \theta, r \sin \theta) \to C_0 \sin(\delta_+ - \alpha \theta)$ uniformly for
  $\theta \in [0, \pi]$ as $r \to 0^+$, where $\alpha = (\arctan r_- - \arctan r_+) / \pi$ and
  $\delta_+ = \pi / 2 - \arctan r_+$.

## References

* I. N. Vekua, *Generalized Analytic Functions*, Pergamon Press / Addison--Wesley, 1962,
  Chapter III, § 4.
* S. R. S. Varadhan and R. J. Williams, "Brownian motion in a wedge with oblique reflection",
  *Communications on Pure and Applied Mathematics* 38 (1985), 405--443.
* Jules Flin, *Stationary Distribution of Brownian Motion in the Half-Plane with Two-sided
  Reflections*, arXiv:2604.27951 (2026) (source licensed under CC BY 4.0).
-/

open scoped Topology
open MeasureTheory Metric Filter Set

namespace PaperLib.PDE

public section

/-! ### Step 1 helpers: geometry and slit-plane complex powers -/

private lemma complex_norm_eq_sqrt (z : ℂ) : ‖z‖ = Real.sqrt (z.re ^ 2 + z.im ^ 2) := by
  rw [Complex.norm_def, Complex.normSq_apply]; ring_nf

private lemma prod_norm_le_complex_norm (z : ℂ) : ‖(z.re, z.im)‖ ≤ ‖z‖ := by
  rw [Prod.norm_def]; exact max_le (Complex.abs_re_le_norm z) (Complex.abs_im_le_norm z)

private lemma uniqueDiffOn_puncturedHalfBox {R : ℝ} :
    UniqueDiffOn ℝ ({q : ℝ × ℝ | 0 ≤ q.2 ∧ ‖q‖ < R} \ {(0, 0)}) := by
  have hconv : Convex ℝ {q : ℝ × ℝ | 0 ≤ q.2} := fun x hx y hy a b ha hb _ ↦ by
    change 0 ≤ (a • x + b • y).2; simp only [Prod.snd_add, Prod.smul_snd, smul_eq_mul]
    nlinarith [show (0 : ℝ) ≤ x.2 from hx, show (0 : ℝ) ≤ y.2 from hy]
  have hint : (interior {q : ℝ × ℝ | 0 ≤ q.2}).Nonempty :=
    ⟨(0, 1), interior_maximal (fun p hp ↦ show (0 : ℝ) ≤ p.2 from le_of_lt hp)
      (isOpen_lt continuous_const continuous_snd) (by norm_num)⟩
  have heq : {q : ℝ × ℝ | 0 ≤ q.2 ∧ ‖q‖ < R} \ {(0, 0)} =
      {q : ℝ × ℝ | 0 ≤ q.2} ∩ (ball (0 : ℝ × ℝ) R \ {(0, 0)}) := by
    ext q; simp [mem_ball, dist_zero_right, and_assoc]
  rw [heq]
  exact (uniqueDiffOn_convex hconv hint).inter (isOpen_ball.sdiff isClosed_singleton)

private def slitDomainC : Set ℂ := {z : ℂ | 0 < z.im ∨ z.re ≠ 0}

private lemma isOpen_slitDomainC : IsOpen slitDomainC :=
  (isOpen_lt continuous_const Complex.continuous_im).union
    (isOpen_ne.preimage Complex.continuous_re)

private lemma neg_I_mul_mem_slitPlane {z : ℂ} (hz : z ∈ slitDomainC) :
    -Complex.I * z ∈ Complex.slitPlane := by
  rw [Complex.mem_slitPlane_iff]
  rcases hz with him | hre
  · exact Or.inl (by simpa using him)
  · exact Or.inr (by simpa using hre)

private noncomputable def zPow (a : ℝ) (z : ℂ) : ℂ :=
  Complex.exp (((a * Real.pi / 2 : ℝ) : ℂ) * Complex.I) * (-Complex.I * z) ^ (a : ℂ)

private lemma norm_zPow (a : ℝ) {z : ℂ} (hz : z ≠ 0) : ‖zPow a z‖ = ‖z‖ ^ a := by
  have hw : -Complex.I * z ≠ 0 := mul_ne_zero (neg_ne_zero.mpr Complex.I_ne_zero) hz
  dsimp [zPow]
  rw [norm_mul, Complex.norm_exp_ofReal_mul_I, one_mul, Complex.cpow_def_of_ne_zero hw,
    Complex.norm_exp, show (Complex.log (-Complex.I * z) * (a : ℂ)).re = Real.log ‖z‖ * a by
      simp [Complex.log_re], ← Real.rpow_def_of_pos (norm_pos_iff.mpr hz)]

private lemma zPow_ne_zero (a : ℝ) {z : ℂ} (hz : z ≠ 0) : zPow a z ≠ 0 := by
  rw [← norm_pos_iff, norm_zPow a hz]; exact Real.rpow_pos_of_pos (norm_pos_iff.mpr hz) a

private lemma zPow_add (a b : ℝ) {z : ℂ} (hz : z ≠ 0) : zPow (a + b) z = zPow a z * zPow b z := by
  have hw : -Complex.I * z ≠ 0 := mul_ne_zero (neg_ne_zero.mpr Complex.I_ne_zero) hz
  dsimp [zPow]
  rw [Complex.ofReal_add, Complex.cpow_add _ _ hw,
    show (((a + b) * Real.pi / 2 : ℝ) : ℂ) * Complex.I =
      (((a * Real.pi / 2 : ℝ) : ℂ) * Complex.I) + (((b * Real.pi / 2 : ℝ) : ℂ) * Complex.I) by
      push_cast; ring, Complex.exp_add]; ring

private lemma zPow_zero {z : ℂ} : zPow 0 z = 1 := by simp [zPow]

private lemma zPow_one (z : ℂ) : zPow 1 z = z := by
  dsimp [zPow]
  rw [one_mul, Complex.ofReal_div, Complex.ofReal_ofNat, Complex.exp_pi_div_two_mul_I,
    Complex.cpow_one]; ring_nf; simp

private lemma zPow_mul_neg (a : ℝ) {z : ℂ} (hz : z ≠ 0) : zPow a z * zPow (-a) z = 1 := by
  rw [← zPow_add a (-a) hz, add_neg_cancel, zPow_zero]

private lemma zPow_sub_one (a : ℝ) {z : ℂ} (hz : z ≠ 0) : zPow (a - 1) z = zPow a z / z := by
  rw [eq_div_iff hz]
  calc zPow (a - 1) z * z = zPow (a - 1) z * zPow 1 z := by rw [zPow_one]
    _ = zPow (a - 1 + 1) z := (zPow_add (a - 1) 1 hz).symm
    _ = zPow a z := by ring_nf

private lemma hasDerivAt_zPow (a : ℝ) {z : ℂ} (hz : z ∈ slitDomainC) :
    HasDerivAt (zPow a) ((a : ℂ) * zPow (a - 1) z) z := by
  have hlin : HasDerivAt (fun w : ℂ ↦ -Complex.I * w) (-Complex.I) z := by
    simpa using (hasDerivAt_id z).const_mul (-Complex.I)
  refine ((hlin.cpow_const (c := (a : ℂ)) (neg_I_mul_mem_slitPlane hz)).const_mul
    (Complex.exp (((a * Real.pi / 2 : ℝ) : ℂ) * Complex.I))).congr_deriv ?_
  have hnegI : -Complex.I = Complex.exp ((-(Real.pi / 2) : ℝ) * Complex.I) := by
    rw [Complex.ofReal_neg, neg_mul, Complex.exp_neg, Complex.ofReal_div, Complex.ofReal_ofNat,
      Complex.exp_pi_div_two_mul_I, Complex.inv_I]
  dsimp [zPow]
  rw [show ((a - 1 : ℝ) : ℂ) = (a : ℂ) - 1 by push_cast; ring,
    show (((a - 1) * Real.pi / 2 : ℝ) : ℂ) * Complex.I =
      (((a * Real.pi / 2 : ℝ) : ℂ) * Complex.I) + ((-(Real.pi / 2) : ℝ) * Complex.I) by
      push_cast; ring, Complex.exp_add, ← hnegI]; ring

private lemma contDiffOn_zPow (a : ℝ) : ContDiffOn ℝ 1 (zPow a) slitDomainC :=
  ((show DifferentiableOn ℂ (zPow a) slitDomainC from
    fun _ hz ↦ (hasDerivAt_zPow a hz).differentiableAt.differentiableWithinAt).contDiffOn
    (n := 1) isOpen_slitDomainC).restrict_scalars ℝ

private lemma zPow_polar (a : ℝ) {r θ : ℝ} (hr : 0 < r) (hθ : θ ∈ Icc (0 : ℝ) Real.pi) :
    zPow a (((r * Real.cos θ : ℝ) : ℂ) + ((r * Real.sin θ : ℝ) : ℂ) * Complex.I) =
      ((r ^ a : ℝ) : ℂ) * Complex.exp (((a * θ : ℝ) : ℂ) * Complex.I) := by
  have hcos : Real.cos (θ - Real.pi / 2) = Real.sin θ := by
    rw [Real.cos_sub, Real.cos_pi_div_two, Real.sin_pi_div_two]; ring
  have hsin : Real.sin (θ - Real.pi / 2) = -Real.cos θ := by
    rw [Real.sin_sub, Real.cos_pi_div_two, Real.sin_pi_div_two]; ring
  set zθ : ℂ := ((θ - Real.pi / 2 : ℝ) : ℂ) * Complex.I
  have hw_eq : -Complex.I * (((r * Real.cos θ : ℝ) : ℂ) +
      ((r * Real.sin θ : ℝ) : ℂ) * Complex.I) = (r : ℂ) * Complex.exp zθ := by
    dsimp [zθ]; rw [Complex.exp_mul_I, ← Complex.ofReal_cos, ← Complex.ofReal_sin, hcos, hsin]
    push_cast; ring_nf; simp [Complex.I_sq]
  have hlog_exp : Complex.log (Complex.exp zθ) = zθ :=
    Complex.log_exp (by simp [zθ]; linarith [hθ.1, Real.pi_pos])
      (by simp [zθ]; linarith [hθ.2, Real.pi_pos])
  have harg_r : ((r : ℂ)).arg = 0 := Complex.arg_ofReal_of_nonneg hr.le
  have harg_u : (Complex.exp zθ).arg = θ - Real.pi / 2 := by
    rw [← Complex.log_im, hlog_exp]; simp [zθ]
  have hr_ne : (r : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hr.ne'
  have hlog_prod : Complex.log ((r : ℂ) * Complex.exp zθ) = ((Real.log r : ℝ) : ℂ) + zθ := by
    rw [Complex.log_mul hr_ne (Complex.exp_ne_zero _)
      ⟨by rw [harg_r, harg_u]; linarith [hθ.1, Real.pi_pos],
       by rw [harg_r, harg_u]; linarith [hθ.2, Real.pi_pos]⟩,
      Complex.ofReal_log hr.le, hlog_exp]
  dsimp [zPow]
  rw [hw_eq, Complex.cpow_def_of_ne_zero (mul_ne_zero hr_ne (Complex.exp_ne_zero _)), hlog_prod,
    ← Complex.exp_add, show (((a * Real.pi / 2 : ℝ) : ℂ) * Complex.I) +
      (((Real.log r : ℝ) : ℂ) + zθ) * (a : ℂ) =
      ((Real.log r * a : ℝ) : ℂ) + (((a * θ : ℝ) : ℂ) * Complex.I) by dsimp [zθ]; push_cast; ring,
    Complex.exp_add, ← Complex.ofReal_exp, ← Real.rpow_def_of_pos hr]

private lemma zPow_ofReal_pos (a : ℝ) {x : ℝ} (hx : 0 < x) : zPow a (x : ℂ) =
    ((x ^ a : ℝ) : ℂ) := by
  simpa using zPow_polar a hx (θ := 0) ⟨le_rfl, Real.pi_pos.le⟩

private lemma zPow_ofReal_neg (a : ℝ) {x : ℝ} (hx : x < 0) :
    zPow a (x : ℂ) = (((-x) ^ a : ℝ) : ℂ) * Complex.exp (((a * Real.pi : ℝ) : ℂ) * Complex.I) := by
  simpa using zPow_polar a (r := -x) (by linarith) (θ := Real.pi) ⟨Real.pi_pos.le, le_rfl⟩

/-! ### Step 2 helpers: Wirtinger PDE and Bers--Vekua coefficient -/

private lemma complex_grad_wirtinger_of_pde {U : Set (ℝ × ℝ)} (hU : IsOpen U)
    {v : ℝ × ℝ → ℝ} (hv : ContDiffOn ℝ 2 v U) {mu1 mu2 : ℝ} {u : ℂ} (hu : ‖u‖ = 1)
    {x y : ℝ} (hxy : (x, y) ∈ U)
    (hpde : (1 / 2 : ℝ) * (deriv (fun s : ℝ ↦ deriv (fun r : ℝ ↦ v (r, y)) s) x +
        deriv (fun s : ℝ ↦ deriv (fun r : ℝ ↦ v (x, r)) s) y) -
      mu1 * deriv (fun r : ℝ ↦ v (r, y)) x + mu2 * deriv (fun r : ℝ ↦ v (x, r)) y = 0) :
    let g : ℂ → ℂ := fun z ↦ ((fderiv ℝ v (z.re, z.im) (1, 0) : ℝ) : ℂ) -
      ((fderiv ℝ v (z.re, z.im) (0, 1) : ℝ) : ℂ) * Complex.I
    let lam : ℂ := (mu1 : ℂ) - (mu2 : ℂ) * Complex.I
    DifferentiableAt ℝ (fun z : ℂ ↦ u * g z) ((x : ℂ) + (y : ℂ) * Complex.I) ∧
      fderiv ℝ (fun z : ℂ ↦ u * g z) ((x : ℂ) + (y : ℂ) * Complex.I) 1 +
        Complex.I * fderiv ℝ (fun z : ℂ ↦ u * g z) ((x : ℂ) + (y : ℂ) * Complex.I) Complex.I =
        lam * (u * g ((x : ℂ) + (y : ℂ) * Complex.I)) +
          (starRingEnd ℂ lam * u ^ 2) * starRingEnd ℂ (u * g ((x : ℂ) + (y : ℂ) * Complex.I)) := by
  intro g lam; set p : ℝ × ℝ := (x, y); set z₀ : ℂ := (x : ℂ) + (y : ℂ) * Complex.I
  have hv_at : ContDiffAt ℝ 2 v p := hv.contDiffAt (hU.mem_nhds hxy)
  have hfv_diff : DifferentiableAt ℝ (fderiv ℝ v) p :=
    (hv_at.fderiv_right (by norm_num : (1 : WithTop ℕ∞) + 1 ≤ 2)).differentiableAt one_ne_zero
  have hmixed : fderiv ℝ (fderiv ℝ v) p (0, 1) (1, 0) = fderiv ℝ (fderiv ℝ v) p (1, 0) (0, 1) :=
    (hv_at.isSymmSndFDerivAt (by simp : minSmoothness ℝ 2 ≤ 2)).eq (0, 1) (1, 0)
  have hdx_eq : ∀ q ∈ U, deriv (fun r ↦ v (r, q.2)) q.1 = fderiv ℝ v q (1, 0) := fun q hq ↦
    (((hv.contDiffAt (hU.mem_nhds hq)).differentiableAt (by norm_num)).hasFDerivAt.comp_hasDerivAt
      q.1 ((hasDerivAt_id q.1).prodMk (hasDerivAt_const q.1 q.2))).deriv
  have hdy_eq : ∀ q ∈ U, deriv (fun r ↦ v (q.1, r)) q.2 = fderiv ℝ v q (0, 1) := fun q hq ↦
    (((hv.contDiffAt (hU.mem_nhds hq)).differentiableAt (by norm_num)).hasFDerivAt.comp_hasDerivAt
      q.2 ((hasDerivAt_const q.2 q.1).prodMk (hasDerivAt_id q.2))).deriv
  have hev_fd : ∀ w : ℝ × ℝ, HasFDerivAt (fun q : ℝ × ℝ ↦ fderiv ℝ v q w)
      ((fderiv ℝ (fderiv ℝ v) p).flip w) p := fun w ↦ by
    simpa using hfv_diff.hasFDerivAt.clm_apply (hasFDerivAt_const w p)
  have hdxx : deriv (fun s ↦ deriv (fun r ↦ v (r, y)) s) x =
      fderiv ℝ (fderiv ℝ v) p (1, 0) (1, 0) := by
    have hloc : (fun s : ℝ ↦ deriv (fun r ↦ v (r, y)) s) =ᶠ[𝓝 x] fun s ↦ fderiv ℝ v (s, y) (1, 0) :=
      Filter.mem_of_superset ((hU.preimage (continuous_id.prodMk continuous_const)).mem_nhds hxy)
        fun s hs ↦ hdx_eq (s, y) hs
    rw [hloc.deriv_eq]
    simpa [Function.comp_def] using
      (((hev_fd (1, 0)).comp_hasDerivAt x ((hasDerivAt_id x).prodMk (hasDerivAt_const x y))).deriv)
  have hdyy : deriv (fun s ↦ deriv (fun r ↦ v (x, r)) s) y =
      fderiv ℝ (fderiv ℝ v) p (0, 1) (0, 1) := by
    have hloc : (fun s : ℝ ↦ deriv (fun r ↦ v (x, r)) s) =ᶠ[𝓝 y] fun s ↦ fderiv ℝ v (x, s) (0, 1) :=
      Filter.mem_of_superset ((hU.preimage (continuous_const.prodMk continuous_id)).mem_nhds hxy)
        fun s hs ↦ hdy_eq (x, s) hs
    rw [hloc.deriv_eq]
    simpa [Function.comp_def] using
      (((hev_fd (0, 1)).comp_hasDerivAt y ((hasDerivAt_const y x).prodMk (hasDerivAt_id y))).deriv)
  have hz₀p : Complex.equivRealProdCLM z₀ = p := by simp [z₀, p, Complex.equivRealProdCLM_apply]
  have hcomp_fd : ∀ w : ℝ × ℝ, HasFDerivAt (fun z : ℂ ↦ (fderiv ℝ v (z.re, z.im) w : ℂ))
      (Complex.ofRealCLM.comp (((fderiv ℝ (fderiv ℝ v) p).flip w).comp
        Complex.equivRealProdCLM.toContinuousLinearMap)) z₀ := fun w ↦ by
    have hev' : HasFDerivAt (fun q : ℝ × ℝ ↦ fderiv ℝ v q w)
        ((fderiv ℝ (fderiv ℝ v) p).flip w) (Complex.equivRealProdCLM z₀) := hz₀p.symm ▸ hev_fd w
    simpa [Function.comp_def, Complex.equivRealProdCLM_apply] using
      Complex.ofRealCLM.hasFDerivAt.comp z₀ (hev'.comp z₀ Complex.equivRealProdCLM.hasFDerivAt)
  have hu_fd : HasFDerivAt (fun z : ℂ ↦ u * g z) _ z₀ :=
    ((hcomp_fd (1, 0)).sub ((hcomp_fd (0, 1)).mul_const Complex.I)).const_mul u
  refine ⟨hu_fd.differentiableAt, ?_⟩
  have h1 : fderiv ℝ (fun z : ℂ ↦ u * g z) z₀ 1 =
      u * ((fderiv ℝ (fderiv ℝ v) p (1, 0) (1, 0) : ℂ) -
        (fderiv ℝ (fderiv ℝ v) p (1, 0) (0, 1) : ℂ) * Complex.I) := by
    rw [hu_fd.fderiv]; simp [Complex.equivRealProdCLM_apply, Complex.ofRealCLM_apply, mul_comm]
  have hI : fderiv ℝ (fun z : ℂ ↦ u * g z) z₀ Complex.I =
      u * ((fderiv ℝ (fderiv ℝ v) p (0, 1) (1, 0) : ℂ) -
        (fderiv ℝ (fderiv ℝ v) p (0, 1) (0, 1) : ℂ) * Complex.I) := by
    rw [hu_fd.fderiv]; simp [Complex.equivRealProdCLM_apply, Complex.ofRealCLM_apply, mul_comm]
  rw [hdx_eq p hxy, hdy_eq p hxy, hdxx, hdyy] at hpde
  have hpdeC : ((fderiv ℝ (fderiv ℝ v) p (1, 0) (1, 0) : ℂ) +
      (fderiv ℝ (fderiv ℝ v) p (0, 1) (0, 1) : ℂ)) =
      2 * ((mu1 : ℂ) * (fderiv ℝ v p (1, 0) : ℂ) - (mu2 : ℂ) * (fderiv ℝ v p (0, 1) : ℂ)) := by
    exact_mod_cast (by linarith : fderiv ℝ (fderiv ℝ v) p (1, 0) (1, 0) +
      fderiv ℝ (fderiv ℝ v) p (0, 1) (0, 1) =
      2 * (mu1 * fderiv ℝ v p (1, 0) - mu2 * fderiv ℝ v p (0, 1)))
  have huc : u ^ 2 * starRingEnd ℂ u = u := by
    have h1 : u * starRingEnd ℂ u = 1 := by rw [Complex.mul_conj, ← Complex.sq_norm, hu]; norm_num
    calc u ^ 2 * starRingEnd ℂ u = u * (u * starRingEnd ℂ u) := by ring
      _ = u := by rw [h1, mul_one]
  have hgz₀ : g z₀ = (fderiv ℝ v p (1, 0) : ℂ) - (fderiv ℝ v p (0, 1) : ℂ) * Complex.I := by
    simp [g, z₀, p]
  have hlhs : fderiv ℝ (fun z : ℂ ↦ u * g z) z₀ 1 +
      Complex.I * fderiv ℝ (fun z : ℂ ↦ u * g z) z₀ Complex.I =
      u * ((fderiv ℝ (fderiv ℝ v) p (1, 0) (1, 0) : ℂ) +
        (fderiv ℝ (fderiv ℝ v) p (0, 1) (0, 1) : ℂ)) := by
    rw [h1, hI, hmixed]
    linear_combination -u * (fderiv ℝ (fderiv ℝ v) p (0, 1) (0, 1) : ℂ) * Complex.I_sq
  rw [hlhs, hpdeC, map_mul, show starRingEnd ℂ lam = (mu1 : ℂ) + (mu2 : ℂ) * Complex.I by
    simp [lam, sub_eq_add_neg], show starRingEnd ℂ (g z₀) =
    (fderiv ℝ v p (1, 0) : ℂ) + (fderiv ℝ v p (0, 1) : ℂ) * Complex.I by
    rw [hgz₀]; simp [sub_eq_add_neg], hgz₀]
  simp only [lam]
  linear_combination -2 * u * (mu2 : ℂ) * (fderiv ℝ v p (0, 1) : ℂ) * Complex.I_sq -
    (((mu1 : ℂ) + (mu2 : ℂ) * Complex.I) *
      ((fderiv ℝ v p (1, 0) : ℂ) + (fderiv ℝ v p (0, 1) : ℂ) * Complex.I)) * huc

private lemma wirtinger_mul_holomorphic {p f : ℂ → ℂ} {p' z : ℂ}
    (hp : HasDerivAt p p' z) (hf : DifferentiableAt ℝ f z) :
    fderiv ℝ (fun w ↦ p w * f w) z 1 + Complex.I * fderiv ℝ (fun w ↦ p w * f w) z Complex.I =
      p z * (fderiv ℝ f z 1 + Complex.I * fderiv ℝ f z Complex.I) := by
  have hpR : HasFDerivAt p
      ((ContinuousLinearMap.smulRight (1 : ℂ →L[ℂ] ℂ) p').restrictScalars ℝ) z :=
    hp.hasFDerivAt.restrictScalars ℝ
  have hmul : HasFDerivAt (fun w ↦ p w * f w)
      (p z • fderiv ℝ f z + f z •
        (ContinuousLinearMap.smulRight (1 : ℂ →L[ℂ] ℂ) p').restrictScalars ℝ) z :=
    hpR.mul hf.hasFDerivAt
  rw [hmul.fderiv]
  simp only [ContinuousLinearMap.coe_restrictScalars', add_apply, smul_apply, smul_eq_mul,
    ContinuousLinearMap.smulRight_apply, one_apply_eq_self]
  linear_combination (p' * f z) * Complex.I_sq

private lemma measurable_indicator_of_continuousOn_open {Ω : Set ℂ} (hΩ : IsOpen Ω)
    {f : ℂ → ℂ} (hf : ContinuousOn f Ω) : Measurable (Ω.indicator f) := by
  refine measurable_of_isOpen fun U hU ↦ ?_
  have hpre : Ω.indicator f ⁻¹' U = (Ω ∩ f ⁻¹' U) ∪ (Ωᶜ ∩ (fun _ : ℂ ↦ (0 : ℂ)) ⁻¹' U) := by
    ext z; by_cases hz : z ∈ Ω <;> simp [hz]
  rw [hpre]
  exact ((hf.isOpen_inter_preimage hΩ hU).measurableSet).union
    (hΩ.measurableSet.compl.inter (measurable_const hU.measurableSet))

private lemma exp_arctan_mul_oblique_grad (r₀ a : ℝ) :
    Complex.exp ((Real.arctan r₀ : ℂ) * Complex.I) * ((a : ℂ) - ((r₀ * a : ℝ) : ℂ) * Complex.I) =
      ((Real.sqrt (1 + r₀ ^ 2) * a : ℝ) : ℂ) := by
  have hpos : 0 < Real.sqrt (1 + r₀ ^ 2) := Real.sqrt_pos.mpr (by positivity)
  have hsqC : (Real.sqrt (1 + r₀ ^ 2) : ℂ) ^ 2 = 1 + (r₀ : ℂ) ^ 2 := by
    exact_mod_cast Real.sq_sqrt (by positivity : (0 : ℝ) ≤ 1 + r₀ ^ 2)
  rw [Complex.exp_mul_I, ← Complex.ofReal_cos, ← Complex.ofReal_sin,
    Real.cos_arctan, Real.sin_arctan]
  push_cast; field_simp [hpos.ne']
  linear_combination -(a : ℂ) * hsqC - (r₀ : ℂ) ^ 2 * (a : ℂ) * Complex.I_sq

/-! ### Step 3 helpers: removable singularity and 3-step `dslope` Laurent expansion -/

private lemma im_zero_at_zero_and_dslope {R₁ : ℝ} (hR₁ : 0 < R₁) {g : ℂ → ℂ}
    (hg : DifferentiableOn ℂ g (ball (0 : ℂ) R₁))
    (hreal : ∀ x ∈ Ioo (0 : ℝ) R₁, (g (x : ℂ)).im = 0) :
    (g 0).im = 0 ∧ DifferentiableOn ℂ (dslope g 0) (ball (0 : ℂ) R₁) ∧
      ∀ x ∈ Ioo (0 : ℝ) R₁, (dslope g 0 (x : ℂ)).im = 0 := by
  have hmem : ball (0 : ℂ) R₁ ∈ 𝓝 (0 : ℂ) := ball_mem_nhds 0 hR₁
  have hg_cont : ContinuousAt (fun x : ℝ ↦ (g (x : ℂ)).im) 0 := by
    have hg0 : ContinuousAt g (Complex.ofReal (0 : ℝ)) := by
      simpa using (hg.differentiableAt hmem).continuousAt
    exact Complex.continuous_im.continuousAt.comp
      (hg0.comp (Complex.continuous_ofReal.continuousAt (x := (0 : ℝ))))
  have hlim : Tendsto (fun x : ℝ ↦ (g (x : ℂ)).im) (𝓝[>] (0 : ℝ)) (𝓝 (g 0).im) := by
    simpa using hg_cont.tendsto.mono_left nhdsWithin_le_nhds
  have hlim0 : Tendsto (fun x : ℝ ↦ (g (x : ℂ)).im) (𝓝[>] (0 : ℝ)) (𝓝 0) :=
    tendsto_const_nhds.congr' (Filter.mem_of_superset (Ioo_mem_nhdsGT hR₁) fun x hx ↦
      (hreal x hx).symm)
  have hg0_im : (g 0).im = 0 := tendsto_nhds_unique hlim hlim0
  refine ⟨hg0_im, (Complex.differentiableOn_dslope hmem).mpr hg, fun x hx ↦ ?_⟩
  rw [dslope_of_ne g (Complex.ofReal_ne_zero.mpr hx.1.ne'), slope_def_field, sub_zero]
  have hg_eq : g (x : ℂ) = ((g (x : ℂ)).re : ℂ) := by apply Complex.ext <;> simp [hreal x hx]
  have hg0_eq : g 0 = ((g 0).re : ℂ) := by apply Complex.ext <;> simp [hg0_im]
  rw [hg_eq, hg0_eq, ← Complex.ofReal_sub, ← Complex.ofReal_div, Complex.ofReal_im]

private lemma laurent_three_of_bdd {R₁ M : ℝ} (hR₁ : 0 < R₁) (hM : 0 ≤ M) {F : ℂ → ℂ}
    (hF_holo : DifferentiableOn ℂ F (ball (0 : ℂ) R₁ \ {0}))
    (hF_real : ∀ x ∈ Ioo (0 : ℝ) R₁, (F (x : ℂ)).im = 0)
    (hF_bdd : ∀ z ∈ ball (0 : ℂ) R₁ \ {0}, ‖z ^ 3 * F z‖ ≤ M) :
    ∃ c₀ c₁ c₂ M₀ : ℝ, ∃ F₀ : ℂ → ℂ, 0 ≤ M₀ ∧
      (∀ z ∈ ball (0 : ℂ) R₁ \ {0},
        F z = (c₀ : ℂ) / z ^ 3 + (c₁ : ℂ) / z ^ 2 + (c₂ : ℂ) / z + F₀ z) ∧
      (∀ z ∈ closedBall (0 : ℂ) (R₁ / 2), ‖F₀ z‖ ≤ M₀) := by
  let G : ℂ → ℂ := fun z ↦ z ^ 3 * F z
  have hG_diff : DifferentiableOn ℂ G (ball (0 : ℂ) R₁ \ {0}) :=
    (differentiableOn_id.pow 3).mul hF_holo
  have hG_o : (fun z : ℂ ↦ G z - G 0) =o[𝓝[≠] (0 : ℂ)] fun z : ℂ ↦ (z - 0)⁻¹ := by
    rw [Asymptotics.isLittleO_iff]
    intro c hc
    have hδ : 0 < min R₁ (c / (M + 1)) := lt_min hR₁ (by positivity)
    filter_upwards [inter_mem_nhdsWithin ({0}ᶜ) (ball_mem_nhds (0 : ℂ) hδ)] with z ⟨hz0, hzb⟩
    rw [mem_ball, dist_zero_right] at hzb
    have hzR : z ∈ ball (0 : ℂ) R₁ \ {0} :=
      ⟨by rw [mem_ball, dist_zero_right]; exact hzb.trans_le (min_le_left _ _), hz0⟩
    have hzpos : 0 < ‖z‖ := norm_pos_iff.mpr hz0
    rw [show G 0 = 0 by simp [G], sub_zero, sub_zero, norm_inv]
    calc ‖G z‖ ≤ M := hF_bdd z hzR
      _ ≤ (M + 1) * 1 := by linarith
      _ ≤ (M + 1) * (c / (M + 1) * ‖z‖⁻¹) := by
          gcongr; rw [← div_eq_mul_inv, one_le_div hzpos]; exact hzb.le.trans (min_le_right _ _)
      _ = c * ‖z‖⁻¹ := by field_simp [(by linarith : (0 : ℝ) < M + 1).ne']
  let Gt : ℂ → ℂ := Function.update G 0 (limUnder (𝓝[≠] (0 : ℂ)) G)
  have hGt_diff : DifferentiableOn ℂ Gt (ball (0 : ℂ) R₁) :=
    Complex.differentiableOn_update_limUnder_of_isLittleO (ball_mem_nhds 0 hR₁) hG_diff hG_o
  have hGt_eq : ∀ z : ℂ, z ≠ 0 → Gt z = z ^ 3 * F z :=
    fun z hz ↦ Function.update_of_ne hz _ G
  have hGt_real : ∀ x ∈ Ioo (0 : ℝ) R₁, (Gt (x : ℂ)).im = 0 := fun x hx ↦ by
    rw [hGt_eq (x : ℂ) (Complex.ofReal_ne_zero.mpr hx.1.ne')]
    have hFx : F (x : ℂ) = ((F (x : ℂ)).re : ℂ) := by apply Complex.ext <;> simp [hF_real x hx]
    rw [hFx, ← Complex.ofReal_pow, ← Complex.ofReal_mul, Complex.ofReal_im]
  let G1 : ℂ → ℂ := dslope Gt 0
  let G2 : ℂ → ℂ := dslope G1 0
  let F₀ : ℂ → ℂ := dslope G2 0
  obtain ⟨hc0_im, hG1_diff, hG1_real⟩ := im_zero_at_zero_and_dslope hR₁ hGt_diff hGt_real
  obtain ⟨hc1_im, hG2_diff, hG2_real⟩ := im_zero_at_zero_and_dslope hR₁ hG1_diff hG1_real
  obtain ⟨hc2_im, hF0_diff, _⟩ := im_zero_at_zero_and_dslope hR₁ hG2_diff hG2_real
  obtain ⟨M₀, hM₀⟩ := (isCompact_closedBall (0 : ℂ) (R₁ / 2)).exists_bound_of_continuousOn
    (hF0_diff.continuousOn.mono (closedBall_subset_ball (by linarith)))
  refine ⟨(Gt 0).re, (G1 0).re, (G2 0).re, max M₀ 0, F₀, le_max_right _ _, fun z hz ↦ ?_,
    fun z hz ↦ (hM₀ z hz).trans (le_max_left _ _)⟩
  have hz0 : z ≠ 0 := hz.2
  have hs1 : z * G1 z = Gt z - Gt 0 := by simpa [G1] using sub_smul_dslope Gt 0 z
  have hs2 : z * G2 z = G1 z - G1 0 := by simpa [G2] using sub_smul_dslope G1 0 z
  have hs3 : z * F₀ z = G2 z - G2 0 := by simpa [F₀] using sub_smul_dslope G2 0 z
  have hGt0 : ((Gt 0).re : ℂ) = Gt 0 := by apply Complex.ext <;> [rfl; exact hc0_im.symm]
  have hG10 : ((G1 0).re : ℂ) = G1 0 := by apply Complex.ext <;> [rfl; exact hc1_im.symm]
  have hG20 : ((G2 0).re : ℂ) = G2 0 := by apply Complex.ext <;> [rfl; exact hc2_im.symm]
  have hexp : z ^ 3 * F z = Gt 0 + z * G1 0 + z ^ 2 * G2 0 + z ^ 3 * F₀ z := by
    rw [← hGt_eq z hz0]; linear_combination -hs1 - z * hs2 - z ^ 2 * hs3
  rw [hGt0, hG10, hG20]; field_simp [hz0]; linear_combination hexp

/-! ### Step 4 helpers: elimination of poles of order `p ≥ 2` -/

private lemma rpow_neg_antideriv {β a b : ℝ} (hβ : 0 < β) (ha : 0 < a) (hab : a ≤ b) :
    ∫ t in a..b, t ^ (-β - 1) = (a ^ (-β) - b ^ (-β)) / β := by
  have h0 : (0 : ℝ) ∉ uIcc a b := by
    rw [uIcc_of_le hab]; exact fun h ↦ not_le_of_gt ha h.1
  rw [integral_rpow (Or.inr ⟨by linarith, h0⟩), show -β - 1 + 1 = -β by ring]
  field_simp [hβ.ne']; ring

private lemma rpow_neg_ge_of_le_inv {A β x : ℝ} (hA : 0 < A) (hβ : 0 < β) (hx : 0 < x)
    (hle : x ≤ A ^ (-β⁻¹)) : A ≤ x ^ (-β) := by
  have h1 : (A ^ (-β⁻¹)) ^ (-β) ≤ x ^ (-β) :=
    Real.rpow_le_rpow_of_nonpos hx hle (by linarith)
  rw [← Real.rpow_mul hA.le, show -β⁻¹ * -β = 1 by field_simp [hβ.ne'], Real.rpow_one] at h1
  exact h1

private lemma ftc_rpow_le {R β c x r₂ : ℝ} (hβ : 0 < β) (hx : 0 < x) (hxr : x < r₂)
    (hrR : r₂ < R) {f : ℝ → ℝ}
    (hf_diff : ∀ t ∈ Ioo (0 : ℝ) R, DifferentiableAt ℝ f t)
    (hf_dcont : ContinuousOn (deriv f) (Ioo (0 : ℝ) R))
    (hlb : ∀ t ∈ Ioc (0 : ℝ) r₂, c * t ^ (-β - 1) ≤ deriv f t) :
    c * ((x ^ (-β) - r₂ ^ (-β)) / β) ≤ f r₂ - f x := by
  have hsub : Icc x r₂ ⊆ Ioo (0 : ℝ) R := fun t ht ↦
    ⟨lt_of_lt_of_le hx ht.1, lt_of_le_of_lt ht.2 hrR⟩
  have hftc : ∫ t in x..r₂, deriv f t = f r₂ - f x :=
    intervalIntegral.integral_eq_sub_of_hasDerivAt
      (fun t ht ↦ (hf_diff t (hsub (by rwa [uIcc_of_le hxr.le] at ht))).hasDerivAt)
      ((hf_dcont.mono hsub).intervalIntegrable_of_Icc hxr.le)
  have hpow_ii : IntervalIntegrable (fun t : ℝ ↦ c * t ^ (-β - 1)) volume x r₂ :=
    (continuousOn_const.mul (ContinuousOn.rpow_const continuousOn_id fun t (ht : t ∈ Icc x r₂) ↦
      Or.inl (lt_of_lt_of_le hx ht.1).ne')).intervalIntegrable_of_Icc hxr.le
  have hmono := intervalIntegral.integral_mono_on hxr.le hpow_ii
    ((hf_dcont.mono hsub).intervalIntegrable_of_Icc hxr.le) fun t ht ↦
      hlb t ⟨lt_of_lt_of_le hx ht.1, ht.2⟩
  rwa [hftc, intervalIntegral.integral_const_mul, rpow_neg_antideriv hβ hx hxr.le] at hmono

private lemma eliminate_pole_pos {R α κ r₂ : ℝ} {p : ℕ} (hp : 2 ≤ p) (hα : 0 < α)
    (hκ : 0 < κ) (hr₂ : 0 < r₂) (hr₂R : r₂ < R) {f : ℝ → ℝ}
    (hf_nonneg : ∀ t ∈ Ioo (0 : ℝ) R, 0 ≤ f t)
    (hf_diff : ∀ t ∈ Ioo (0 : ℝ) R, DifferentiableAt ℝ f t)
    (hf_dcont : ContinuousOn (deriv f) (Ioo (0 : ℝ) R))
    (hderiv_lb : ∀ t ∈ Ioc (0 : ℝ) r₂, κ * t ^ (-(p : ℝ) - α) ≤ deriv f t) : False := by
  set β : ℝ := (p : ℝ) - 1 + α
  have hβ : 0 < β := by have : (2 : ℝ) ≤ (p : ℝ) := by exact_mod_cast hp
                        linarith
  set A : ℝ := β * (|f r₂| + 1) / κ + r₂ ^ (-β) + 1
  have hA : 0 < A := by positivity
  set x : ℝ := min (r₂ / 2) (A ^ (-β⁻¹))
  have hx_pos : 0 < x := lt_min (by positivity) (Real.rpow_pos_of_pos hA _)
  have hx_lt : x < r₂ := (min_le_left _ _).trans_lt (by linarith)
  have hmono := ftc_rpow_le hβ hx_pos hx_lt hr₂R hf_diff hf_dcont fun t ht ↦ by
    rw [show -β - 1 = -(p : ℝ) - α by dsimp [β]; ring]; exact hderiv_lb t ht
  have hx_rpow : A ≤ x ^ (-β) := rpow_neg_ge_of_le_inv hA hβ hx_pos (min_le_right _ _)
  have hfx_nonneg : 0 ≤ f x := hf_nonneg x ⟨hx_pos, hx_lt.trans hr₂R⟩
  have hstep : |f r₂| + 1 ≤ κ * ((x ^ (-β) - r₂ ^ (-β)) / β) := by
    have h1 : β * (|f r₂| + 1) / κ ≤ x ^ (-β) - r₂ ^ (-β) := by dsimp [A] at hx_rpow; linarith
    have h2 : κ * (β * (|f r₂| + 1) / κ / β) ≤ κ * ((x ^ (-β) - r₂ ^ (-β)) / β) := by gcongr
    have h3 : κ * (β * (|f r₂| + 1) / κ / β) = |f r₂| + 1 := by field_simp [hκ.ne', hβ.ne']
    linarith
  linarith [le_abs_self (f r₂)]

private lemma eliminate_pole_neg {R α κ r₂ : ℝ} {p : ℕ} (hp : 2 ≤ p) (hα : 0 < α)
    (hκ : 0 < κ) (hr₂ : 0 < r₂) (hr₂R : r₂ < R) {f : ℝ → ℝ}
    (hf_nonneg : ∀ t ∈ Ioo (0 : ℝ) R, 0 ≤ f t) (hf_int : IntegrableOn f (Ioo (0 : ℝ) R))
    (hf_diff : ∀ t ∈ Ioo (0 : ℝ) R, DifferentiableAt ℝ f t)
    (hf_dcont : ContinuousOn (deriv f) (Ioo (0 : ℝ) R))
    (hderiv_ub : ∀ t ∈ Ioc (0 : ℝ) r₂, deriv f t ≤ -κ * t ^ (-(p : ℝ) - α)) : False := by
  set β : ℝ := (p : ℝ) - 1 + α
  have hβ_gt : 1 < β := by have : (2 : ℝ) ≤ (p : ℝ) := by exact_mod_cast hp
                           linarith
  have hβ : 0 < β := by linarith
  have hγ : 0 < β - 1 := by linarith
  have hfx_lb : ∀ x ∈ Ioo (0 : ℝ) r₂,
      f r₂ + (κ / β) * (x ^ (-β) - r₂ ^ (-β)) ≤ f x := fun x ⟨hx_pos, hx_lt⟩ ↦ by
    have hmono := ftc_rpow_le (c := κ) hβ hx_pos hx_lt hr₂R (f := -f)
      (fun t ht ↦ (hf_diff t ht).neg) (hf_dcont.neg.congr fun _ _ ↦ deriv.neg) fun t ht ↦ by
        rw [deriv.neg, show -β - 1 = -(p : ℝ) - α by dsimp [β]; ring]; linarith [hderiv_ub t ht]
    simp only [Pi.neg_apply] at hmono
    have : κ * ((x ^ (-β) - r₂ ^ (-β)) / β) = (κ / β) * (x ^ (-β) - r₂ ^ (-β)) := by ring
    linarith
  set B : ℝ := 2 * β * (|f r₂| + (κ / β) * r₂ ^ (-β)) / κ + 1
  have hB : 0 < B := by positivity
  set r₃ : ℝ := min (r₂ / 2) (B ^ (-β⁻¹))
  have hr₃_pos : 0 < r₃ := lt_min (by positivity) (Real.rpow_pos_of_pos hB _)
  have hr₃_lt : r₃ < r₂ := (min_le_left _ _).trans_lt (by linarith)
  have hfx_dom : ∀ x ∈ Ioc (0 : ℝ) r₃, (κ / (2 * β)) * x ^ (-β) ≤ f x := fun x ⟨hx_pos, hx_le⟩ ↦ by
    have hx_rpow : B ≤ x ^ (-β) :=
      rpow_neg_ge_of_le_inv hB hβ hx_pos (hx_le.trans (min_le_right _ _))
    have hstep : |f r₂| + (κ / β) * r₂ ^ (-β) ≤ (κ / (2 * β)) * x ^ (-β) := by
      have h1 : 2 * β * (|f r₂| + (κ / β) * r₂ ^ (-β)) / κ ≤ x ^ (-β) := by
        dsimp [B] at hx_rpow; linarith
      have h2 := mul_le_mul_of_nonneg_left h1 (by positivity : (0 : ℝ) ≤ κ / (2 * β))
      have h3 : κ / (2 * β) * (2 * β * (|f r₂| + (κ / β) * r₂ ^ (-β)) / κ) =
          |f r₂| + (κ / β) * r₂ ^ (-β) := by field_simp [hκ.ne', hβ.ne']
      linarith
    have hlb := hfx_lb x ⟨hx_pos, hx_le.trans_lt hr₃_lt⟩
    have : (κ / β) * (x ^ (-β) - r₂ ^ (-β)) =
        2 * ((κ / (2 * β)) * x ^ (-β)) - (κ / β) * r₂ ^ (-β) := by ring_nf
    linarith [neg_abs_le (f r₂)]
  set I0 : ℝ := ∫ t in Ioo (0 : ℝ) R, f t
  set D : ℝ := (2 * β * (β - 1) / κ) * (|I0| + 1) + r₃ ^ (-(β - 1)) + 1
  have hD : 0 < D := by positivity
  set a : ℝ := min (r₃ / 2) (D ^ (-(β - 1)⁻¹))
  have ha_pos : 0 < a := lt_min (by positivity) (Real.rpow_pos_of_pos hD _)
  have ha_lt : a < r₃ := (min_le_left _ _).trans_lt (by linarith)
  have hle1 : ∫ t in a..r₃, (κ / (2 * β)) * t ^ (-β) ≤ ∫ t in a..r₃, f t :=
    intervalIntegral.integral_mono_on ha_lt.le
      ((continuousOn_const.mul (ContinuousOn.rpow_const continuousOn_id fun t (ht : t ∈ Icc a r₃) ↦
        Or.inl (lt_of_lt_of_le ha_pos ht.1).ne')).intervalIntegrable_of_Icc ha_lt.le)
      ((intervalIntegrable_iff_integrableOn_Icc_of_le ha_lt.le).mpr (hf_int.mono_set fun t ht ↦
        ⟨lt_of_lt_of_le ha_pos ht.1, lt_of_le_of_lt ht.2 (hr₃_lt.trans hr₂R)⟩))
      fun t ht ↦ hfx_dom t ⟨lt_of_lt_of_le ha_pos ht.1, ht.2⟩
  have hle2 : ∫ t in a..r₃, f t ≤ I0 := by
    rw [intervalIntegral.integral_of_le ha_lt.le]
    exact setIntegral_mono_set hf_int
      (by filter_upwards [ae_restrict_mem measurableSet_Ioo] with t ht; exact hf_nonneg t ht)
      (Filter.Eventually.of_forall fun t ht ↦
        ⟨lt_of_lt_of_le ha_pos ht.1.le, lt_of_le_of_lt ht.2 (hr₃_lt.trans hr₂R)⟩)
  have hval : ∫ t in a..r₃, (κ / (2 * β)) * t ^ (-β) =
      (κ / (2 * β)) * ((a ^ (-(β - 1)) - r₃ ^ (-(β - 1))) / (β - 1)) := by
    rw [intervalIntegral.integral_const_mul,
      show (fun t : ℝ ↦ t ^ (-β)) = fun t : ℝ ↦ t ^ (-(β - 1) - 1) by ext t; ring_nf,
      rpow_neg_antideriv hγ ha_pos ha_lt.le]
  have ha_rpow : D ≤ a ^ (-(β - 1)) := rpow_neg_ge_of_le_inv hD hγ ha_pos (min_le_right _ _)
  have hbig : |I0| + 1 ≤ (κ / (2 * β)) * ((a ^ (-(β - 1)) - r₃ ^ (-(β - 1))) / (β - 1)) := by
    have h1 : (2 * β * (β - 1) / κ) * (|I0| + 1) ≤ a ^ (-(β - 1)) - r₃ ^ (-(β - 1)) := by
      dsimp [D] at ha_rpow; linarith
    have h2 := mul_le_mul_of_nonneg_left h1 (by positivity : (0 : ℝ) ≤ κ / (2 * β * (β - 1)))
    have h3 : κ / (2 * β * (β - 1)) * ((2 * β * (β - 1) / κ) * (|I0| + 1)) = |I0| + 1 := by
      field_simp [hκ.ne', hβ.ne', hγ.ne']
    have h4 : κ / (2 * β * (β - 1)) * (a ^ (-(β - 1)) - r₃ ^ (-(β - 1))) =
        (κ / (2 * β)) * ((a ^ (-(β - 1)) - r₃ ^ (-(β - 1))) / (β - 1)) := by
      field_simp [hβ.ne', hγ.ne']
    linarith
  linarith [le_abs_self I0]

private lemma eliminate_pole_coeff {R R₁ α a₀ M c : ℝ} {p : ℕ} (hp : 2 ≤ p)
    (hα : 0 < α) (hR₁ : 0 < R₁) (hR₁R : R₁ < R) (ha₀ : 0 < a₀) (hM : 0 ≤ M)
    {f A g : ℝ → ℝ} (hf_nonneg : ∀ t ∈ Ioo (0 : ℝ) R, 0 ≤ f t)
    (hf_int : IntegrableOn f (Ioo (0 : ℝ) R))
    (hf_diff : ∀ t ∈ Ioo (0 : ℝ) R, DifferentiableAt ℝ f t)
    (hf_dcont : ContinuousOn (deriv f) (Ioo (0 : ℝ) R))
    (hrep : ∀ t ∈ Ioo (0 : ℝ) (min (R₁ / 2) 1),
      deriv f t = A t * t ^ (-α) * (c / t ^ p + g t) ∧ a₀ ≤ A t ∧ |g t| * t ^ p ≤ M * t) :
    c = 0 := by
  by_contra hc_ne
  set r₂ : ℝ := min (min (R₁ / 4) (1 / 2)) (|c| / (2 * (M + 1)))
  have hr₂_pos : 0 < r₂ := lt_min (lt_min (by positivity) (by positivity)) (by positivity)
  have hr₂_lt : r₂ < min (R₁ / 2) 1 := lt_min
    ((min_le_left _ _).trans_lt ((min_le_left _ _).trans_lt (by linarith)))
    ((min_le_left _ _).trans_lt ((min_le_right _ _).trans_lt (by norm_num)))
  have hr₂_ltR : r₂ < R := (min_le_left _ _).trans_lt ((min_le_left _ _).trans_lt (by linarith))
  have hrem_bd : ∀ t ∈ Ioc (0 : ℝ) r₂, |g t| ≤ (|c| / 2) / t ^ p := fun t ⟨ht0, ht2⟩ ↦ by
    rw [le_div_iff₀ (pow_pos ht0 p)]
    calc |g t| * t ^ p ≤ M * t := (hrep t ⟨ht0, ht2.trans_lt hr₂_lt⟩).2.2
      _ ≤ (M + 1) * t := by nlinarith
      _ ≤ (M + 1) * (|c| / (2 * (M + 1))) := by gcongr; exact ht2.trans (min_le_right _ _)
      _ = |c| / 2 := by field_simp [(by linarith : (0 : ℝ) < M + 1).ne']
  have hpow : ∀ t : ℝ, 0 < t → t ^ (-α) * (t ^ p)⁻¹ = t ^ (-(p : ℝ) - α) := fun t ht ↦ by
    rw [← Real.rpow_natCast t p, ← Real.rpow_neg ht.le, ← Real.rpow_add ht]; congr 1; ring
  rcases lt_or_gt_of_ne hc_ne with hc_neg | hc_pos
  · refine eliminate_pole_neg hp hα (by positivity : 0 < a₀ * (|c| / 2)) hr₂_pos hr₂_ltR
      hf_nonneg hf_int hf_diff hf_dcont fun t ⟨ht0, ht2⟩ ↦ ?_
    obtain ⟨hfeq, hAlb, _⟩ := hrep t ⟨ht0, ht2.trans_lt hr₂_lt⟩
    have hrb := hrem_bd t ⟨ht0, ht2⟩
    have hsum_le : c / t ^ p + g t ≤ -(|c| / 2) / t ^ p := by
      rw [abs_of_neg hc_neg] at hrb ⊢
      have : c / t ^ p + (-c / 2) / t ^ p = -(-c / 2) / t ^ p := by ring
      linarith [(abs_le.mp hrb).2]
    rw [hfeq, ← hpow t ht0]
    have h1 : A t * t ^ (-α) * (c / t ^ p + g t) ≤ A t * t ^ (-α) * (-(|c| / 2) / t ^ p) :=
      mul_le_mul_of_nonneg_left hsum_le (mul_nonneg (ha₀.le.trans hAlb) (Real.rpow_nonneg ht0.le _))
    have hneg : t ^ (-α) * (-(|c| / 2) / t ^ p) ≤ 0 :=
      mul_nonpos_of_nonneg_of_nonpos (Real.rpow_nonneg ht0.le _)
        (div_nonpos_of_nonpos_of_nonneg (by linarith [abs_pos.mpr hc_ne]) (pow_nonneg ht0.le p))
    have h2 : A t * t ^ (-α) * (-(|c| / 2) / t ^ p) ≤ a₀ * t ^ (-α) * (-(|c| / 2) / t ^ p) := by
      nlinarith
    exact (h1.trans h2).trans_eq (by ring)
  · refine eliminate_pole_pos hp hα (by positivity : 0 < a₀ * (c / 2)) hr₂_pos hr₂_ltR
      hf_nonneg hf_diff hf_dcont fun t ⟨ht0, ht2⟩ ↦ ?_
    obtain ⟨hfeq, hAlb, _⟩ := hrep t ⟨ht0, ht2.trans_lt hr₂_lt⟩
    have hrb := hrem_bd t ⟨ht0, ht2⟩
    have hsum_ge : (c / 2) / t ^ p ≤ c / t ^ p + g t := by
      rw [abs_of_pos hc_pos] at hrb
      have : c / t ^ p - (c / 2) / t ^ p = (c / 2) / t ^ p := by ring
      linarith [(abs_le.mp hrb).1]
    rw [hfeq, ← hpow t ht0]
    calc a₀ * (c / 2) * (t ^ (-α) * (t ^ p)⁻¹) = a₀ * t ^ (-α) * ((c / 2) / t ^ p) := by ring
      _ ≤ A t * t ^ (-α) * (c / t ^ p + g t) :=
          mul_le_mul (mul_le_mul_of_nonneg_right hAlb (Real.rpow_nonneg ht0.le (-α)))
            hsum_ge (by positivity) (mul_nonneg (ha₀.le.trans hAlb) (Real.rpow_nonneg ht0.le _))

private lemma norm_exp_sub_exp_le {M : ℝ} {a b : ℂ} (ha : ‖a‖ ≤ M) (hb : ‖b‖ ≤ M) :
    ‖Complex.exp a - Complex.exp b‖ ≤ Real.exp M * ‖a - b‖ := by
  have hbd : ∀ z ∈ closedBall (0 : ℂ) M, ‖deriv Complex.exp z‖ ≤ Real.exp M := fun z hz ↦ by
    rw [Complex.deriv_exp, Complex.norm_exp]
    exact Real.exp_le_exp.mpr ((Complex.re_le_norm z).trans (by simpa [mem_closedBall] using hz))
  exact Convex.norm_image_sub_le_of_norm_deriv_le (fun z _ ↦ Complex.differentiable_exp z) hbd
    (convex_closedBall (0 : ℂ) M) (by simpa [mem_closedBall] using hb)
    (by simpa [mem_closedBall] using ha)

private lemma polar_complex_re (t θ : ℝ) :
    (((t * Real.cos θ : ℝ) : ℂ) + ((t * Real.sin θ : ℝ) : ℂ) * Complex.I).re = t * Real.cos θ := by
  simp only [Complex.add_re, Complex.mul_re, Complex.ofReal_re, Complex.ofReal_im, Complex.I_re,
    Complex.I_im, mul_zero, zero_mul, sub_zero, add_zero]

private lemma polar_complex_im (t θ : ℝ) :
    (((t * Real.cos θ : ℝ) : ℂ) + ((t * Real.sin θ : ℝ) : ℂ) * Complex.I).im = t * Real.sin θ := by
  simp only [Complex.add_im, Complex.mul_im, Complex.ofReal_re, Complex.ofReal_im, Complex.I_re,
    Complex.I_im, mul_zero, mul_one, add_zero, zero_add]

private lemma norm_polar_complex {t : ℝ} (ht : 0 ≤ t) (θ : ℝ) :
    ‖((t * Real.cos θ : ℝ) : ℂ) + ((t * Real.sin θ : ℝ) : ℂ) * Complex.I‖ = t := by
  rw [complex_norm_eq_sqrt, polar_complex_re, polar_complex_im,
    show (t * Real.cos θ) ^ 2 + (t * Real.sin θ) ^ 2 =
      t ^ 2 by nlinarith [Real.cos_sq_add_sin_sq θ],
    Real.sqrt_sq ht]

private lemma mapsTo_upperHalf_puncturedBox {R₁ R : ℝ} (hR₁R : R₁ < R) :
    MapsTo (fun z : ℂ ↦ (z.re, z.im)) ((ball (0 : ℂ) R₁ \ {0}) ∩ {z : ℂ | 0 ≤ z.im})
      ({q : ℝ × ℝ | 0 ≤ q.2 ∧ ‖q‖ < R} \ {(0, 0)}) := fun z ⟨⟨hzb, hz0⟩, hzi⟩ ↦ by
  rw [mem_ball, dist_zero_right] at hzb
  refine ⟨⟨hzi, (prod_norm_le_complex_norm z).trans_lt (hzb.trans hR₁R)⟩, fun h0 ↦ hz0 ?_⟩
  exact Complex.ext (congrArg Prod.fst h0) (congrArg Prod.snd h0)

private lemma upperHalf_subset_slitDomainC {R₁ : ℝ} :
    (ball (0 : ℂ) R₁ \ {0}) ∩ {z : ℂ | 0 ≤ z.im} ⊆ slitDomainC := fun z ⟨⟨_, hz0⟩, hzi⟩ ↦ by
  by_cases him : 0 < z.im
  · exact Or.inl him
  · exact Or.inr fun hre ↦ hz0 (Complex.ext (by simpa using hre) (le_antisymm (not_lt.mp him) hzi))

/-! ### Modular proof stages: Bers--Vekua factorization, pole elimination, radial integration -/

private lemma step2_3_laurent_factorization
    {rPos rNeg mu1 mu2 R : ℝ} {v : ℝ × ℝ → ℝ}
    (hlt : rPos < rNeg) (hR : 0 < R)
    (hv_smooth : ContDiffOn ℝ 2 v ({q : ℝ × ℝ | 0 ≤ q.2 ∧ ‖q‖ < R} \ {(0, 0)}))
    (hv_int : IntegrableOn v {q : ℝ × ℝ | 0 < q.2 ∧ ‖q‖ < R})
    (hv_int_pos : IntegrableOn (fun x : ℝ ↦ v (x, 0)) (Set.Ioo 0 R))
    (hv_int_neg : IntegrableOn (fun x : ℝ ↦ v (x, 0)) (Set.Ioo (-R) 0))
    (hv_pde : ∀ x y : ℝ, 0 < y → ‖(x, y)‖ < R →
      (1 / 2 : ℝ) * (deriv (fun s : ℝ ↦ deriv (fun r : ℝ ↦ v (r, y)) s) x +
        deriv (fun s : ℝ ↦ deriv (fun r : ℝ ↦ v (x, r)) s) y) -
      mu1 * deriv (fun r : ℝ ↦ v (r, y)) x + mu2 * deriv (fun r : ℝ ↦ v (x, r)) y = 0)
    (hv_bc_pos : ∀ x ∈ Set.Ioo (0 : ℝ) R,
      derivWithin (fun r : ℝ ↦ v (x, r)) (Set.Ici 0) 0 -
        rPos * deriv (fun r : ℝ ↦ v (r, 0)) x = 0)
    (hv_bc_neg : ∀ x ∈ Set.Ioo (-R) (0 : ℝ),
      derivWithin (fun r : ℝ ↦ v (x, r)) (Set.Ici 0) 0 -
        rNeg * deriv (fun r : ℝ ↦ v (r, 0)) x = 0) :
    let α : ℝ := (Real.arctan rNeg - Real.arctan rPos) / Real.pi
    let Q : Set (ℝ × ℝ) := {q : ℝ × ℝ | 0 ≤ q.2 ∧ ‖q‖ < R} \ {(0, 0)}
    ∃ R₁ Ms Cs c₀ c₁ c₂ M₀ : ℝ, ∃ s F₀ : ℂ → ℂ,
      0 < R₁ ∧ R₁ < R ∧ 0 ≤ Ms ∧ 0 ≤ Cs ∧ 0 ≤ M₀ ∧
      (∀ z : ℂ, ‖s z‖ ≤ Ms) ∧
      (∀ z : ℂ, ‖z‖ ≤ R₁ → ‖s z - s 0‖ ≤ Cs * ‖z‖ ^ ((1 : ℝ) / 2)) ∧
      (∀ x : ℝ, (s (x : ℂ)).im = 0) ∧
      (∀ z ∈ closedBall (0 : ℂ) (R₁ / 2), ‖F₀ z‖ ≤ M₀) ∧
      (∀ z ∈ ball (0 : ℂ) R₁ \ {0}, 0 ≤ z.im →
        Complex.exp ((Real.arctan rPos : ℂ) * Complex.I) * zPow α z *
          (((fderivWithin ℝ v Q (z.re, z.im) (1, 0) : ℝ) : ℂ) -
            ((fderivWithin ℝ v Q (z.re, z.im) (0, 1) : ℝ) : ℂ) * Complex.I) =
          Complex.exp (s z) * ((c₀ : ℂ) / z ^ 3 + (c₁ : ℂ) / z ^ 2 + (c₂ : ℂ) / z + F₀ z)) ∧
      (∀ x ∈ Ioo (0 : ℝ) R, deriv (fun r ↦ v (r, 0)) x = fderivWithin ℝ v Q (x, 0) (1, 0)) ∧
      (∀ x ∈ Ioo (0 : ℝ) R₁,
        ((x ^ α * Real.sqrt (1 + rPos ^ 2) * deriv (fun r ↦ v (r, 0)) x : ℝ) : ℂ) =
          Complex.exp (s (x : ℂ)) *
            ((c₀ : ℂ) / (x : ℂ) ^ 3 + (c₁ : ℂ) / (x : ℂ) ^ 2 + (c₂ : ℂ) / (x : ℂ) +
              F₀ (x : ℂ))) := by
  classical
  intro α Q
  have hα_pos : 0 < α := div_pos (sub_pos.mpr (Real.arctan_strictMono hlt)) Real.pi_pos
  obtain ⟨R₁, hR₁_pos, hR₁_le, Cg, hCg_pos, hgrad_bd⟩ :=
    puncturedHalfDisk_oblique_gradient_bound hR hv_smooth hv_int hv_int_pos hv_int_neg
      hv_pde hv_bc_pos hv_bc_neg
  have hR₁_ltR : R₁ < R := by linarith
  let Qpos : Set (ℝ × ℝ) := {q : ℝ × ℝ | 0 < q.2 ∧ ‖q‖ < R}
  have hQpos_open : IsOpen Qpos := by
    simpa [Qpos, Set.inter_def] using
      (isOpen_lt continuous_const continuous_snd).inter (isOpen_lt continuous_norm continuous_const)
  have hQpos_sub : Qpos ⊆ Q := fun q hq ↦
    ⟨⟨hq.1.le, hq.2⟩, fun h0 ↦ by rw [h0] at hq; exact lt_irrefl 0 hq.1⟩
  let Ω : TopologicalSpace.Opens ℂ := ⟨ball (0 : ℂ) R₁ \ {0}, isOpen_ball.sdiff isClosed_singleton⟩
  have hΩ_conj : ∀ z : ℂ, z ∈ (Ω : Set ℂ) ↔ starRingEnd ℂ z ∈ (Ω : Set ℂ) := fun z ↦ by
    simp [Ω, mem_ball, dist_zero_right]
  have hmaps_pos : MapsTo (fun z : ℂ ↦ (z.re, z.im)) ((Ω : Set ℂ) ∩ {z : ℂ | 0 ≤ z.im}) Q :=
    mapsTo_upperHalf_puncturedBox hR₁_ltR
  have hsub_slit : (Ω : Set ℂ) ∩ {z : ℂ | 0 ≤ z.im} ⊆ slitDomainC := upperHalf_subset_slitDomainC
  let u : ℂ := Complex.exp ((Real.arctan rPos : ℂ) * Complex.I)
  have hu_norm : ‖u‖ = 1 := Complex.norm_exp_ofReal_mul_I (Real.arctan rPos)
  let gpos : ℂ → ℂ := fun z ↦
    ((fderivWithin ℝ v Q (z.re, z.im) (1, 0) : ℝ) : ℂ) -
      ((fderivWithin ℝ v Q (z.re, z.im) (0, 1) : ℝ) : ℂ) * Complex.I
  let H : ℂ → ℂ := fun z ↦
    if 0 ≤ z.im then u * zPow α z * gpos z
    else starRingEnd ℂ (u * zPow α (starRingEnd ℂ z) * gpos (starRingEnd ℂ z))
  have hfv_c1 : ContDiffOn ℝ 1 (fderivWithin ℝ v Q) Q :=
    hv_smooth.fderivWithin uniqueDiffOn_puncturedHalfBox (by norm_num)
  have hgpos_c1 : ContDiffOn ℝ 1 gpos ((Ω : Set ℂ) ∩ {z : ℂ | 0 ≤ z.im}) := by
    have hcomp := hfv_c1.comp Complex.equivRealProdCLM.contDiff.contDiffOn hmaps_pos
    exact (Complex.ofRealCLM.contDiff.comp_contDiffOn
        (hcomp.clm_apply (contDiffOn_const (c := ((1 : ℝ), (0 : ℝ)))))).sub
      ((Complex.ofRealCLM.contDiff.comp_contDiffOn
        (hcomp.clm_apply (contDiffOn_const (c := ((0 : ℝ), (1 : ℝ)))))).mul
        contDiffOn_const)
  have hH_c1_pos : ContDiffOn ℝ 1 H ((Ω : Set ℂ) ∩ {z : ℂ | 0 ≤ z.im}) :=
    (((contDiffOn_const (c := u)).mul ((contDiffOn_zPow α).mono hsub_slit)).mul hgpos_c1).congr
      fun z hz ↦ by simp only [H, show (0 : ℝ) ≤ z.im from hz.2, ↓reduceIte]
  have hdx_bdry : ∀ x : ℝ, x ≠ 0 → |x| < R →
      deriv (fun r ↦ v (r, 0)) x = fderivWithin ℝ v Q (x, 0) (1, 0) := fun x hx0 hxR ↦ by
    have hmem : (x, (0 : ℝ)) ∈ Q :=
      ⟨⟨le_rfl, by simpa [Prod.norm_def] using hxR⟩, fun h ↦ hx0 (congrArg Prod.fst h)⟩
    have hv_fd := (hv_smooth.differentiableOn (by norm_num) (x, 0) hmem).hasFDerivWithinAt
    set U : Set ℝ := if 0 < x then Ioo 0 R else Ioo (-R) 0
    have hU_open : IsOpen U := by dsimp only [U]; split_ifs <;> exact isOpen_Ioo
    have hxU : x ∈ U := by
      rcases lt_or_gt_of_ne hx0 with hxn | hxp
      · simp only [U, not_lt.mpr hxn.le, ↓reduceIte]; exact ⟨by linarith [neg_abs_le x], hxn⟩
      · simp only [U, hxp, ↓reduceIte]; exact ⟨hxp, by linarith [le_abs_self x]⟩
    have hmapsU : MapsTo (fun r : ℝ ↦ (r, (0 : ℝ))) U Q := fun r hr ↦ by
      dsimp only [U] at hr; split_ifs at hr with hxp
      · exact ⟨⟨le_rfl, by simpa [Prod.norm_def, abs_of_pos hr.1] using ⟨hr.2, hR⟩⟩,
          fun h ↦ hr.1.ne' (congrArg Prod.fst h)⟩
      · exact ⟨⟨le_rfl, by simpa [Prod.norm_def, abs_of_neg hr.2] using ⟨neg_lt.mp hr.1, hR⟩⟩,
          fun h ↦ hr.2.ne (congrArg Prod.fst h)⟩
    exact ((hv_fd.comp_hasDerivWithinAt x (((hasDerivAt_id x).prodMk
      (hasDerivAt_const x (0 : ℝ))).hasDerivWithinAt) hmapsU).hasDerivAt
      (hU_open.mem_nhds hxU)).deriv
  have hdy_bdry : ∀ x : ℝ, x ≠ 0 → |x| < R →
      derivWithin (fun r ↦ v (x, r)) (Ici 0) 0 = fderivWithin ℝ v Q (x, 0) (0, 1) :=
    fun x hx0 hxR ↦ by
      have hmem : (x, (0 : ℝ)) ∈ Q :=
        ⟨⟨le_rfl, by simpa [Prod.norm_def] using hxR⟩, fun h ↦ hx0 (congrArg Prod.fst h)⟩
      have hv_fd := (hv_smooth.differentiableOn (by norm_num) (x, 0) hmem).hasFDerivWithinAt
      have hd1 := hv_fd.comp_hasDerivWithinAt 0
        (((hasDerivAt_const (0 : ℝ) x).prodMk (hasDerivAt_id (0 : ℝ))).hasDerivWithinAt)
        (fun r (hr : r ∈ Ico 0 R) ↦ ⟨⟨hr.1, by
            rw [Prod.norm_def]
            exact max_lt hxR (by simpa [Real.norm_eq_abs, abs_of_nonneg hr.1] using hr.2)⟩,
          fun h ↦ hx0 (congrArg Prod.fst h)⟩)
      exact (hd1.mono_of_mem_nhdsWithin (mem_nhdsWithin.mpr ⟨Iio R, isOpen_Iio, hR,
        fun r hr ↦ ⟨hr.2, hr.1⟩⟩)).derivWithin (uniqueDiffOn_Ici 0 0 Set.self_mem_Ici)
  have hH_pos_ray : ∀ x ∈ Ioo (0 : ℝ) R₁,
      H (x : ℂ) = ((x ^ α * Real.sqrt (1 + rPos ^ 2) *
        deriv (fun r ↦ v (r, 0)) x : ℝ) : ℂ) := fun x ⟨hx0, hx1⟩ ↦ by
    have hxR : |x| < R := by rw [abs_of_pos hx0]; linarith
    have hdx := hdx_bdry x hx0.ne' hxR; have hdy := hdy_bdry x hx0.ne' hxR
    have hbc : fderivWithin ℝ v Q (x, 0) (0, 1) = rPos * fderivWithin ℝ v Q (x, 0) (1, 0) := by
      have h0 := hv_bc_pos x ⟨hx0, hx1.trans hR₁_ltR⟩; rw [hdx, hdy] at h0; linarith
    have hgp : u * gpos (x : ℂ) =
        ((Real.sqrt (1 + rPos ^ 2) * deriv (fun r ↦ v (r, 0)) x : ℝ) : ℂ) := by
      simpa [gpos, u, hbc, hdx] using exp_arctan_mul_oblique_grad rPos (deriv (fun r ↦ v (r, 0)) x)
    simp only [H, Complex.ofReal_im, le_refl, ↓reduceIte, zPow_ofReal_pos α hx0]
    calc u * ((x ^ α : ℝ) : ℂ) * gpos (x : ℂ) = ((x ^ α : ℝ) : ℂ) * (u * gpos (x : ℂ)) := by ring
      _ = ((x ^ α * Real.sqrt (1 + rPos ^ 2) * deriv (fun r ↦ v (r, 0)) x : ℝ) : ℂ) := by
          rw [hgp]; push_cast; ring
  have hH_neg_ray : ∀ x ∈ Ioo (-R₁) (0 : ℝ),
      H (x : ℂ) = (((-x) ^ α * Real.sqrt (1 + rNeg ^ 2) *
        deriv (fun r ↦ v (r, 0)) x : ℝ) : ℂ) := fun x ⟨hx1, hx0⟩ ↦ by
    have hxR : |x| < R := by rw [abs_of_neg hx0]; linarith
    have hdx := hdx_bdry x hx0.ne hxR; have hdy := hdy_bdry x hx0.ne hxR
    have hbc : fderivWithin ℝ v Q (x, 0) (0, 1) = rNeg * fderivWithin ℝ v Q (x, 0) (1, 0) := by
      have h0 := hv_bc_neg x ⟨by linarith, hx0⟩; rw [hdx, hdy] at h0; linarith
    have hu_rot : u * Complex.exp (((α * Real.pi : ℝ) : ℂ) * Complex.I) =
        Complex.exp ((Real.arctan rNeg : ℂ) * Complex.I) := by
      dsimp [u]; rw [← Complex.exp_add]; congr 1
      have : α * Real.pi = Real.arctan rNeg - Real.arctan rPos := by
        dsimp [α]; field_simp [Real.pi_pos.ne']
      rw [this]; push_cast; ring
    have hgp : Complex.exp ((Real.arctan rNeg : ℂ) * Complex.I) * gpos (x : ℂ) =
        ((Real.sqrt (1 + rNeg ^ 2) * deriv (fun r ↦ v (r, 0)) x : ℝ) : ℂ) := by
      simpa [gpos, hbc, hdx] using exp_arctan_mul_oblique_grad rNeg (deriv (fun r ↦ v (r, 0)) x)
    simp only [H, Complex.ofReal_im, le_refl, ↓reduceIte, zPow_ofReal_neg α hx0]
    calc u * ((((-x) ^ α : ℝ) : ℂ) * Complex.exp (((α * Real.pi : ℝ) : ℂ) * Complex.I)) *
          gpos (x : ℂ) = (((-x) ^ α : ℝ) : ℂ) *
          ((u * Complex.exp (((α * Real.pi : ℝ) : ℂ) * Complex.I)) * gpos (x : ℂ)) := by ring
      _ = (((-x) ^ α * Real.sqrt (1 + rNeg ^ 2) * deriv (fun r ↦ v (r, 0)) x : ℝ) : ℂ) := by
          rw [hu_rot, hgp]; push_cast; ring
  have hH_conj : ∀ z ∈ (Ω : Set ℂ), H (starRingEnd ℂ z) = starRingEnd ℂ (H z) := fun z hz ↦ by
    rcases lt_trichotomy z.im 0 with hlt_im | heq_im | hgt_im
    · simp only [H, not_le.mpr hlt_im, show 0 ≤ (starRingEnd ℂ z).im by simp [hlt_im.le],
        ↓reduceIte, starRingEnd_self_apply]
    · have hz_r : z = (z.re : ℂ) := by apply Complex.ext <;> simp [heq_im]
      have hre_ne : z.re ≠ 0 := fun h0 ↦ hz.2 (by rw [hz_r, h0]; simp)
      have hre_lt : |z.re| < R₁ := (Complex.abs_re_le_norm z).trans_lt
        (by simpa [Ω, mem_ball, dist_zero_right] using hz.1)
      rw [Complex.conj_eq_iff_im.mpr heq_im, hz_r]
      rcases lt_or_gt_of_ne hre_ne with hxn | hxp
      · rw [hH_neg_ray z.re ⟨by linarith [neg_abs_le z.re], hxn⟩, Complex.conj_ofReal]
      · rw [hH_pos_ray z.re ⟨hxp, by linarith [le_abs_self z.re]⟩, Complex.conj_ofReal]
    · simp only [H, hgt_im.le, show ¬ (0 ≤ (starRingEnd ℂ z).im) by simp [hgt_im],
        ↓reduceIte, starRingEnd_self_apply]
  have hH_cont : ContinuousOn H (Ω : Set ℂ) := by
    have hneg_cont : ContinuousOn H ((Ω : Set ℂ) ∩ {z : ℂ | z.im ≤ 0}) :=
      (Complex.conjCLE.continuous.comp_continuousOn
        (hH_c1_pos.continuousOn.comp Complex.conjCLE.continuous.continuousOn
          fun z (hz : z ∈ (Ω : Set ℂ) ∩ {w : ℂ | w.im ≤ 0}) ↦
            ⟨(hΩ_conj z).mp hz.1, by simpa using hz.2⟩)).congr fun z hz ↦ by
              simp only [Function.comp_def, Complex.conjCLE_apply]
              rw [hH_conj z hz.1, starRingEnd_self_apply]
    intro z hz
    rcases lt_trichotomy z.im 0 with hlt_im | h0 | hgt_im
    · exact ((hneg_cont z ⟨hz, hlt_im.le⟩).continuousAt (Filter.mem_of_superset
        ((Ω.isOpen.inter (isOpen_lt Complex.continuous_im continuous_const)).mem_nhds ⟨hz, hlt_im⟩)
        fun _ hw ↦ ⟨hw.1, hw.2.le⟩)).continuousWithinAt
    · have h1 := (hH_c1_pos.continuousOn z ⟨hz, h0.ge⟩).mono_of_mem_nhdsWithin (by
        simpa [inter_comm] using inter_mem_nhdsWithin {w : ℂ | 0 ≤ w.im} (Ω.isOpen.mem_nhds hz))
      have h2 := (hneg_cont z ⟨hz, h0.le⟩).mono_of_mem_nhdsWithin (by
        simpa [inter_comm] using inter_mem_nhdsWithin {w : ℂ | w.im ≤ 0} (Ω.isOpen.mem_nhds hz))
      have hloc := h1.union h2
      rw [show ({w : ℂ | 0 ≤ w.im} ∪ {w : ℂ | w.im ≤ 0}) = univ by ext w; simp [le_total],
        continuousWithinAt_univ] at hloc
      exact hloc.continuousWithinAt
    · exact ((hH_c1_pos.continuousOn z ⟨hz, hgt_im.le⟩).continuousAt (Filter.mem_of_superset
        ((Ω.isOpen.inter (isOpen_lt continuous_const Complex.continuous_im)).mem_nhds ⟨hz, hgt_im⟩)
        fun _ hw ↦ ⟨hw.1, hw.2.le⟩)).continuousWithinAt
  let lam : ℂ := (mu1 : ℂ) - (mu2 : ℂ) * Complex.I
  let HInd : ℂ → ℂ := (Ω : Set ℂ).indicator H
  let ωInd : ℂ → ℂ := ((Ω : Set ℂ) ∩ {z : ℂ | 0 < z.im}).indicator
    (fun z : ℂ ↦ u ^ 2 * (zPow α z / starRingEnd ℂ (zPow α z)))
  let qpos : ℂ → ℂ := fun z ↦
    if HInd z = 0 then (1 / 2 : ℂ) * lam
    else (1 / 2 : ℂ) * lam + (1 / 2 : ℂ) * (starRingEnd ℂ lam * ωInd z) *
      (starRingEnd ℂ (HInd z) / HInd z)
  let q : ℂ → ℂ := fun z ↦
    if z ∈ (Ω : Set ℂ) then
      if 0 < z.im then qpos z else if z.im < 0 then starRingEnd ℂ (qpos (starRingEnd ℂ z)) else 0
    else 0
  have hΩpos_open : IsOpen ((Ω : Set ℂ) ∩ {z : ℂ | 0 < z.im}) :=
    Ω.isOpen.inter (isOpen_lt continuous_const Complex.continuous_im)
  have hHInd_meas : Measurable HInd := measurable_indicator_of_continuousOn_open Ω.isOpen hH_cont
  have hωInd_meas : Measurable ωInd := by
    have hzpow_c : ContinuousOn (zPow α) ((Ω : Set ℂ) ∩ {z : ℂ | 0 < z.im}) :=
      (contDiffOn_zPow α).continuousOn.mono fun _ hz ↦ Or.inl hz.2
    exact measurable_indicator_of_continuousOn_open hΩpos_open
      (continuousOn_const.mul (hzpow_c.div (Complex.conjCLE.continuous.comp_continuousOn hzpow_c)
        fun _ hz ↦ by simp [zPow_ne_zero α hz.1.2]))
  have hqpos_meas : Measurable qpos :=
    Measurable.ite (measurableSet_eq_fun hHInd_meas measurable_const) measurable_const
      (measurable_const.add ((measurable_const.mul (measurable_const.mul hωInd_meas)).mul
        ((Complex.conjCLE.continuous.measurable.comp hHInd_meas).div hHInd_meas)))
  have hq_meas : Measurable q :=
    Measurable.ite Ω.isOpen.measurableSet
      (Measurable.ite (isOpen_lt continuous_const Complex.continuous_im).measurableSet hqpos_meas
        (Measurable.ite (isOpen_lt Complex.continuous_im continuous_const).measurableSet
          (Complex.conjCLE.continuous.measurable.comp
            (hqpos_meas.comp Complex.conjCLE.continuous.measurable)) measurable_const))
      measurable_const
  have hq_supp : Function.support q ⊆ closedBall (0 : ℂ) R₁ := fun z hz ↦
    ball_subset_closedBall (by by_contra h; exact hz (by simp only [q, h,
      ↓reduceIte]) : z ∈ (Ω : Set ℂ)).1
  have hqpos_bd : ∀ z ∈ (Ω : Set ℂ), 0 < z.im → ‖qpos z‖ ≤ ‖lam‖ := fun z hz hzim ↦ by
    have hω_norm : ‖ωInd z‖ = 1 := by
      simp only [ωInd, Set.indicator_of_mem (show z ∈ (Ω : Set ℂ) ∩ {w : ℂ | 0 < w.im}
        from ⟨hz, hzim⟩), norm_mul, norm_pow, hu_norm, one_pow, one_mul, norm_div,
        Complex.norm_conj, div_self (norm_ne_zero_iff.mpr (zPow_ne_zero α hz.2))]
    dsimp only [qpos]; by_cases h0 : HInd z = 0
    · simp only [h0, ↓reduceIte, norm_mul, Complex.norm_div, norm_one, Complex.norm_ofNat]
      linarith [norm_nonneg lam]
    · simp only [h0, ↓reduceIte]
      have h1 : ‖(1 / 2 : ℂ) * lam‖ = (1 / 2 : ℝ) * ‖lam‖ := by
        rw [norm_mul, Complex.norm_div, norm_one, Complex.norm_ofNat]
      have h2 : ‖(1 / 2 : ℂ) * (starRingEnd ℂ lam * ωInd z) *
          (starRingEnd ℂ (HInd z) / HInd z)‖ = (1 / 2 : ℝ) * ‖lam‖ := by
        simp only [norm_mul, norm_div, Complex.norm_conj, hω_norm, mul_one, norm_one,
          Complex.norm_ofNat, div_self (norm_ne_zero_iff.mpr h0)]
      exact (norm_add_le _ _).trans (by rw [h1, h2]; linarith)
  have hq_bd : ∀ z : ℂ, ‖q z‖ ≤ ‖lam‖ := fun z ↦ by
    by_cases hz : z ∈ (Ω : Set ℂ)
    · by_cases hp : 0 < z.im
      · simp only [q, hz, hp, ↓reduceIte]; exact hqpos_bd z hz hp
      · by_cases hn : z.im < 0
        · simp only [q, hz, hp, hn, ↓reduceIte, Complex.norm_conj]
          exact hqpos_bd (starRingEnd ℂ z) ((hΩ_conj z).mp hz) (by simpa using hn)
        · simp only [q, hz, hp, hn, ↓reduceIte, norm_zero]; exact norm_nonneg lam
    · simp only [q, hz, ↓reduceIte, norm_zero]; exact norm_nonneg lam
  have hq_conj : ∀ z : ℂ, q (starRingEnd ℂ z) = starRingEnd ℂ (q z) := fun z ↦ by
    by_cases hz : z ∈ (Ω : Set ℂ)
    · have hcz : starRingEnd ℂ z ∈ (Ω : Set ℂ) := (hΩ_conj z).mp hz
      rcases lt_trichotomy z.im 0 with hlt_im | heq_im | hgt_im
      · simp only [q, hz, hcz, hlt_im, not_lt.mpr hlt_im.le,
          show 0 < (starRingEnd ℂ z).im by simp [hlt_im], ↓reduceIte, starRingEnd_self_apply]
      · simp only [q, hz, hcz, heq_im, lt_irrefl, Complex.conj_im, neg_zero, ↓reduceIte, map_zero]
      · simp only [q, hz, hcz, hgt_im, show ¬ (0 < (starRingEnd ℂ z).im) by simp [hgt_im.le],
          show (starRingEnd ℂ z).im < 0 by simp [hgt_im], ↓reduceIte, starRingEnd_self_apply]
    · have hcz : starRingEnd ℂ z ∉ (Ω : Set ℂ) := fun h ↦ hz ((hΩ_conj z).mpr h)
      simp only [q, hz, hcz, ↓reduceIte, map_zero]
  have hPDE_pos : ∀ z ∈ (Ω : Set ℂ), 0 < z.im →
      fderiv ℝ H z 1 + Complex.I * fderiv ℝ H z Complex.I = 2 * q z * H z := fun z hz hzim ↦ by
    have hz_norm : ‖z‖ < R₁ := by simpa [Ω, mem_ball, dist_zero_right] using hz.1
    have hz_qp : (z.re, z.im) ∈ Qpos :=
      ⟨hzim, (prod_norm_le_complex_norm z).trans_lt (hz_norm.trans hR₁_ltR)⟩
    let gopen : ℂ → ℂ := fun w ↦ ((fderiv ℝ v (w.re, w.im) (1, 0) : ℝ) : ℂ) -
      ((fderiv ℝ v (w.re, w.im) (0, 1) : ℝ) : ℂ) * Complex.I
    have hloc : H =ᶠ[𝓝 z] fun w : ℂ ↦ zPow α w * (u * gopen w) := by
      filter_upwards [hΩpos_open.mem_nhds ⟨hz, hzim⟩] with w ⟨hwb, hwi⟩
      have hw_norm : ‖w‖ < R₁ := by simpa [Ω, mem_ball, dist_zero_right] using hwb.1
      have hw_qp : (w.re, w.im) ∈ Qpos :=
        ⟨hwi, (prod_norm_le_complex_norm w).trans_lt (hw_norm.trans hR₁_ltR)⟩
      have hfd_eq : fderivWithin ℝ v Q (w.re, w.im) = fderiv ℝ v (w.re, w.im) :=
        fderivWithin_of_mem_nhds (Filter.mem_of_superset (hQpos_open.mem_nhds hw_qp) hQpos_sub)
      simp only [H, gpos, gopen, show (0 : ℝ) ≤ w.im from le_of_lt hwi, ↓reduceIte, hfd_eq]; ring
    obtain ⟨hf_diff, hwirt⟩ := complex_grad_wirtinger_of_pde hQpos_open (hv_smooth.mono hQpos_sub)
      hu_norm hz_qp (hv_pde z.re z.im hz_qp.1 hz_qp.2)
    rw [Complex.re_add_im] at hf_diff hwirt
    rw [hloc.fderiv_eq, wirtinger_mul_holomorphic (hasDerivAt_zPow α (Or.inl hzim)) hf_diff, hwirt]
    have hzp_conj_ne : starRingEnd ℂ (zPow α z) ≠ 0 := by simp [zPow_ne_zero α hz.2]
    have htwo : 2 * q z * H z =
        lam * H z + (starRingEnd ℂ lam * ωInd z) * starRingEnd ℂ (H z) := by
      simp only [q, hz, hzim, ↓reduceIte, qpos, HInd, Set.indicator_of_mem hz]
      by_cases h0 : H z = 0
      · simp [h0]
      · simp only [h0, ↓reduceIte]; field_simp [h0]
    have hω_eq : ωInd z = u ^ 2 * (zPow α z / starRingEnd ℂ (zPow α z)) :=
      Set.indicator_of_mem (show z ∈ (Ω : Set ℂ) ∩ {w : ℂ | 0 < w.im} from ⟨hz, hzim⟩) _
    rw [htwo, hω_eq, hloc.eq_of_nhds]; dsimp only [lam, gopen]; simp only [map_mul]
    field_simp [hzp_conj_ne]
  have hweak := weakVekua_of_conjSymmetric_contDiffOn_halfPlane Ω hΩ_conj
    hH_cont hH_conj hH_c1_pos (fun z _ ↦ hq_conj z) hPDE_pos
  let s : ℂ → ℂ := TauCeti.cauchyTransform q
  let F : ℂ → ℂ := fun z ↦ Complex.exp (-s z) * H z
  have hF_holo : DifferentiableOn ℂ F (ball (0 : ℂ) R₁ \ {0}) :=
    bersVekua_holomorphic_of_weakConjWirtingerDeriv Ω hR₁_pos (norm_nonneg lam)
      hq_meas hq_supp hq_bd hH_cont hweak
  set Ms : ℝ := 3 * R₁ * ‖lam‖; set Cs : ℝ := 18 * ‖lam‖ * Real.sqrt R₁
  have hs_bd : ∀ z : ℂ, ‖s z‖ ≤ Ms := fun z ↦
    (cauchyTransform_norm_le_of_bounded hR₁_pos (norm_nonneg lam) hq_meas hq_supp hq_bd z).2
  have hs_holder : ∀ z : ℂ, ‖z‖ ≤ R₁ → ‖s z - s 0‖ ≤ Cs * ‖z‖ ^ ((1 : ℝ) / 2) := fun z hz ↦ by
    simpa [s, Cs] using cauchyTransform_holder_half_of_bounded hR₁_pos (norm_nonneg lam)
      hq_meas hq_supp hq_bd (w₁ := z) (w₂ := 0) (by simpa using hz)
  have hs_real : ∀ x : ℝ, (s (x : ℂ)).im = 0 := fun x ↦ by
    have hc := cauchyTransform_conj hq_conj (x : ℂ); rw [Complex.conj_ofReal] at hc
    exact Complex.conj_eq_iff_im.mp hc.symm
  have hF_real : ∀ x ∈ Ioo (0 : ℝ) R₁, (F (x : ℂ)).im = 0 := fun x hx ↦ by
    have hsx : s (x : ℂ) = ((s (x : ℂ)).re : ℂ) := by apply Complex.ext <;> simp [hs_real x]
    dsimp only [F]; rw [hH_pos_ray x hx, hsx, ← Complex.ofReal_neg, ← Complex.ofReal_exp,
      ← Complex.ofReal_mul, Complex.ofReal_im]
  have hF_bdd : ∀ z ∈ ball (0 : ℂ) R₁ \ {0},
      ‖z ^ 3 * F z‖ ≤ Real.exp Ms * Cg * R₁ ^ α := fun z ⟨hzb, hz0⟩ ↦ by
    rw [mem_ball, dist_zero_right] at hzb
    have hznorm_pos : 0 < ‖z‖ := norm_pos_iff.mpr hz0
    have hH_norm : ‖H z‖ ≤ Cg * ‖z‖ ^ (α - 3) := by
      have hpos_bd : ∀ w : ℂ, w ≠ 0 → ‖w‖ < R₁ → 0 ≤ w.im →
          ‖u * zPow α w * gpos w‖ ≤ Cg * ‖w‖ ^ (α - 3) := fun w hw0 hwb hwi ↦ by
        have hw_pos : 0 < ‖w‖ := norm_pos_iff.mpr hw0
        have hsqrt : Real.sqrt (w.re ^ 2 + w.im ^ 2) = ‖w‖ := (complex_norm_eq_sqrt w).symm
        have hgb := hgrad_bd (w.re, w.im) hwi (by simpa [hsqrt] using hw_pos)
          (by simpa [hsqrt] using hwb)
        rw [hsqrt] at hgb; rw [norm_mul, norm_mul, hu_norm, one_mul, norm_zPow α hw0]
        calc ‖w‖ ^ α * ‖gpos w‖ ≤ ‖w‖ ^ α * (Cg * ‖w‖ ^ (-3 : ℝ)) := by gcongr
          _ = Cg * (‖w‖ ^ α * ‖w‖ ^ (-3 : ℝ)) := by ring
          _ = Cg * ‖w‖ ^ (α - 3) := by rw [← Real.rpow_add hw_pos, sub_eq_add_neg]
      by_cases him : 0 ≤ z.im
      · simp only [H, him, ↓reduceIte]; exact hpos_bd z hz0 hzb him
      · simp only [H, him, ↓reduceIte, Complex.norm_conj]
        simpa using hpos_bd (starRingEnd ℂ z) (by simpa using hz0) (by simpa using hzb)
          (by simp [(not_le.mp him).le])
    have hexp_bd : ‖Complex.exp (-s z)‖ ≤ Real.exp Ms := by
      rw [Complex.norm_exp, Complex.neg_re]
      exact Real.exp_le_exp.mpr ((neg_le_abs _).trans
        ((Complex.abs_re_le_norm (s z)).trans (hs_bd z)))
    have hpow_eq : ‖z‖ ^ (3 : ℕ) * ‖z‖ ^ (α - 3) = ‖z‖ ^ α := by
      rw [← Real.rpow_natCast ‖z‖ 3, ← Real.rpow_add hznorm_pos]; congr 1; ring
    have hzα_le : ‖z‖ ^ α ≤ R₁ ^ α := Real.rpow_le_rpow hznorm_pos.le hzb.le hα_pos.le
    calc ‖z ^ 3 * F z‖ = ‖z‖ ^ 3 * (‖Complex.exp (-s z)‖ * ‖H z‖) := by
          simp only [F, norm_mul, norm_pow]
      _ ≤ ‖z‖ ^ 3 * (Real.exp Ms * (Cg * ‖z‖ ^ (α - 3))) := by gcongr
      _ = Real.exp Ms * Cg * (‖z‖ ^ 3 * ‖z‖ ^ (α - 3)) := by ring
      _ = Real.exp Ms * Cg * ‖z‖ ^ α := by rw [hpow_eq]
      _ ≤ Real.exp Ms * Cg * R₁ ^ α := by gcongr
  obtain ⟨c₀, c₁, c₂, M₀, F₀, hM₀_nn, hLaurent, hF₀_bd⟩ :=
    laurent_three_of_bdd hR₁_pos (by positivity) hF_holo hF_real hF_bdd
  have hH_eq_exp : ∀ z ∈ ball (0 : ℂ) R₁ \ {0},
      H z = Complex.exp (s z) * ((c₀ : ℂ) / z ^ 3 + (c₁ : ℂ) / z ^ 2 + (c₂ : ℂ) / z + F₀ z) :=
    fun z hz ↦ by
      rw [← hLaurent z hz]; dsimp only [F]
      rw [← mul_assoc, ← Complex.exp_add, add_neg_cancel, Complex.exp_zero, one_mul]
  refine ⟨R₁, Ms, Cs, c₀, c₁, c₂, M₀, s, F₀, hR₁_pos, hR₁_ltR, by positivity, by positivity,
    hM₀_nn, hs_bd, hs_holder, hs_real, hF₀_bd,
    fun z hz hzi ↦ by simpa only [H, hzi, ↓reduceIte] using hH_eq_exp z hz,
    fun x hx ↦ hdx_bdry x hx.1.ne' (by rw [abs_of_pos hx.1]; exact hx.2), fun x hx ↦ ?_⟩
  rw [← hH_pos_ray x hx, hH_eq_exp (x : ℂ) ⟨by simpa [mem_ball, dist_zero_right, abs_of_pos hx.1]
    using hx.2, Complex.ofReal_ne_zero.mpr hx.1.ne'⟩]

private lemma step4_eliminate_poles
    {rPos rNeg R R₁ Ms c₀ c₁ c₂ M₀ : ℝ} {v : ℝ × ℝ → ℝ} {s F₀ : ℂ → ℂ}
    (hlt : rPos < rNeg) (hR : 0 < R) (hR₁_pos : 0 < R₁) (hR₁_ltR : R₁ < R) (hM₀_nn : 0 ≤ M₀)
    (hv_nonneg : ∀ q : ℝ × ℝ, 0 ≤ q.2 → ‖q‖ < R → 0 ≤ v q)
    (hv_smooth : ContDiffOn ℝ 2 v ({q : ℝ × ℝ | 0 ≤ q.2 ∧ ‖q‖ < R} \ {(0, 0)}))
    (hv_int_pos : IntegrableOn (fun x : ℝ ↦ v (x, 0)) (Set.Ioo 0 R))
    (hs_bd : ∀ z : ℂ, ‖s z‖ ≤ Ms) (hs_real : ∀ x : ℝ, (s (x : ℂ)).im = 0)
    (hF₀_bd : ∀ z ∈ closedBall (0 : ℂ) (R₁ / 2), ‖F₀ z‖ ≤ M₀)
    (hdx_pos : ∀ x ∈ Ioo (0 : ℝ) R,
      deriv (fun r ↦ v (r, 0)) x =
        fderivWithin ℝ v ({q : ℝ × ℝ | 0 ≤ q.2 ∧ ‖q‖ < R} \ {(0, 0)}) (x, 0) (1, 0))
    (hray_eq : ∀ x ∈ Ioo (0 : ℝ) R₁,
      ((x ^ ((Real.arctan rNeg - Real.arctan rPos) / Real.pi) * Real.sqrt (1 + rPos ^ 2) *
          deriv (fun r ↦ v (r, 0)) x : ℝ) : ℂ) =
        Complex.exp (s (x : ℂ)) *
          ((c₀ : ℂ) / (x : ℂ) ^ 3 + (c₁ : ℂ) / (x : ℂ) ^ 2 + (c₂ : ℂ) / (x : ℂ) + F₀ (x : ℂ))) :
    c₀ = 0 ∧ c₁ = 0 := by
  set α : ℝ := (Real.arctan rNeg - Real.arctan rPos) / Real.pi
  have hα_pos : 0 < α := div_pos (sub_pos.mpr (Real.arctan_strictMono hlt)) Real.pi_pos
  let Q : Set (ℝ × ℝ) := {q : ℝ × ℝ | 0 ≤ q.2 ∧ ‖q‖ < R} \ {(0, 0)}
  let f : ℝ → ℝ := fun x ↦ v (x, 0)
  have hmaps_pos : MapsTo (fun t : ℝ ↦ (t, (0 : ℝ))) (Ioo (0 : ℝ) R) Q := fun t ht ↦
    ⟨⟨le_rfl, by simpa [Prod.norm_def, abs_of_pos ht.1] using ⟨ht.2, hR⟩⟩,
      fun h ↦ ht.1.ne' (congrArg Prod.fst h)⟩
  have hf_diff : ∀ t ∈ Ioo (0 : ℝ) R, DifferentiableAt ℝ f t := fun t ht ↦ by
    have hv_fd := (hv_smooth.differentiableOn (by norm_num) (t, 0) (hmaps_pos ht)).hasFDerivWithinAt
    exact ((hv_fd.comp_hasDerivWithinAt t (((hasDerivAt_id t).prodMk
      (hasDerivAt_const t (0 : ℝ))).hasDerivWithinAt) hmaps_pos).hasDerivAt
      (isOpen_Ioo.mem_nhds ht)).differentiableAt
  have hf_dcont : ContinuousOn (deriv f) (Ioo (0 : ℝ) R) :=
    (((hv_smooth.fderivWithin (m := 1) uniqueDiffOn_puncturedHalfBox
      (by norm_num)).continuousOn.comp (continuous_id.prodMk continuous_const).continuousOn
      hmaps_pos).clm_apply (continuousOn_const (c := ((1 : ℝ), (0 : ℝ))))).congr
      fun t ht ↦ hdx_pos t ht
  have hf_nonneg : ∀ t ∈ Ioo (0 : ℝ) R, 0 ≤ f t := fun t ht ↦
    hv_nonneg (t, 0) le_rfl (by simpa [Prod.norm_def, abs_of_pos ht.1] using ⟨ht.2, hR⟩)
  have hsqrt_pos : 0 < Real.sqrt (1 + rPos ^ 2) := Real.sqrt_pos.mpr (by positivity)
  set a₀ : ℝ := Real.exp (-Ms) / Real.sqrt (1 + rPos ^ 2)
  have ha₀_pos : 0 < a₀ := by positivity
  have hderiv_f_eq : ∀ t ∈ Ioo (0 : ℝ) (R₁ / 2),
      deriv f t = (Real.exp (s (t : ℂ)).re / Real.sqrt (1 + rPos ^ 2)) * t ^ (-α) *
        (c₀ / t ^ 3 + c₁ / t ^ 2 + c₂ / t + (F₀ (t : ℂ)).re) ∧
      a₀ ≤ Real.exp (s (t : ℂ)).re / Real.sqrt (1 + rPos ^ 2) ∧
      |(F₀ (t : ℂ)).re| ≤ M₀ := fun t ⟨ht0, ht1⟩ ↦ by
    have hst : s (t : ℂ) = ((s (t : ℂ)).re : ℂ) := by apply Complex.ext <;> simp [hs_real t]
    have hH_re := congrArg Complex.re (hray_eq t ⟨ht0, by linarith⟩)
    rw [Complex.ofReal_re, hst, ← Complex.ofReal_exp, Complex.re_ofReal_mul] at hH_re
    have hF_re : ((c₀ : ℂ) / (t : ℂ) ^ 3 + (c₁ : ℂ) / (t : ℂ) ^ 2 + (c₂ : ℂ) / (t : ℂ) +
        F₀ (t : ℂ)).re = c₀ / t ^ 3 + c₁ / t ^ 2 + c₂ / t + (F₀ (t : ℂ)).re := by
      simp only [Complex.add_re,
        show (c₀ : ℂ) / (t : ℂ) ^ 3 = ((c₀ / t ^ 3 : ℝ) : ℂ) by push_cast; rfl,
        show (c₁ : ℂ) / (t : ℂ) ^ 2 = ((c₁ / t ^ 2 : ℝ) : ℂ) by push_cast; rfl,
        show (c₂ : ℂ) / (t : ℂ) = ((c₂ / t : ℝ) : ℂ) by push_cast; rfl, Complex.ofReal_re]
    rw [hF_re] at hH_re
    refine ⟨?_, ?_, (Complex.abs_re_le_norm _).trans (hF₀_bd (t : ℂ) (by
        simpa [mem_closedBall, dist_zero_right, abs_of_pos ht0] using ht1.le))⟩
    · have htα_pos : 0 < t ^ α := Real.rpow_pos_of_pos ht0 α
      rw [Real.rpow_neg ht0.le α]
      have hd : deriv f t = (Real.exp (s (t : ℂ)).re *
          (c₀ / t ^ 3 + c₁ / t ^ 2 + c₂ / t + (F₀ (t : ℂ)).re)) /
          (t ^ α * Real.sqrt (1 + rPos ^ 2)) := by
        rw [eq_div_iff (mul_ne_zero htα_pos.ne' hsqrt_pos.ne')]; linarith
      rw [hd]; field_simp [htα_pos.ne', hsqrt_pos.ne']
    · exact div_le_div_of_nonneg_right (Real.exp_le_exp.mpr
        (neg_le.mp ((neg_le_abs _).trans ((Complex.abs_re_le_norm (s (t : ℂ))).trans (hs_bd _)))))
        hsqrt_pos.le
  have hc₀ : c₀ = 0 :=
    eliminate_pole_coeff (p := 3) (by norm_num) hα_pos hR₁_pos hR₁_ltR ha₀_pos
      (by positivity : 0 ≤ |c₁| + |c₂| + M₀) hf_nonneg hv_int_pos hf_diff hf_dcont
      (A := fun t ↦ Real.exp (s (t : ℂ)).re / Real.sqrt (1 + rPos ^ 2))
      (g := fun t ↦ c₁ / t ^ 2 + c₂ / t + (F₀ (t : ℂ)).re) fun t ⟨ht0, ht_lt⟩ ↦ by
        obtain ⟨hfeq, hAlb, hF0t⟩ := hderiv_f_eq t ⟨ht0, ht_lt.trans_le (min_le_left _ _)⟩
        have ht1 : t ≤ 1 := (ht_lt.trans_le (min_le_right _ _)).le
        refine ⟨by rw [hfeq]; ring, hAlb, ?_⟩
        rw [← abs_of_pos (pow_pos ht0 3), ← abs_mul,
          show (c₁ / t ^ 2 + c₂ / t + (F₀ (t : ℂ)).re) * t ^ 3 =
            c₁ * t + c₂ * t ^ 2 + (F₀ (t : ℂ)).re * t ^ 3 by field_simp [ht0.ne']]
        have ht2_le : t ^ 2 ≤ t := by nlinarith
        have ht3_le : t ^ 3 ≤ t := by nlinarith
        have hF0_mul : |(F₀ (t : ℂ)).re| * t ^ 3 ≤ M₀ * t :=
          (mul_le_mul_of_nonneg_right hF0t (pow_nonneg ht0.le 3)).trans
            (mul_le_mul_of_nonneg_left ht3_le hM₀_nn)
        calc |c₁ * t + c₂ * t ^ 2 + (F₀ (t : ℂ)).re * t ^ 3|
          ≤ |c₁ * t| + |c₂ * t ^ 2| + |(F₀ (t : ℂ)).re * t ^ 3| :=
              (abs_add_le _ _).trans (add_le_add (abs_add_le _ _) le_rfl)
          _ = |c₁| * t + |c₂| * t ^ 2 + |(F₀ (t : ℂ)).re| * t ^ 3 := by
              simp [abs_mul, abs_of_pos ht0, abs_of_pos (pow_pos ht0 2),
                abs_of_pos (pow_pos ht0 3)]
          _ ≤ (|c₁| + |c₂| + M₀) * t := by nlinarith [abs_nonneg c₁, abs_nonneg c₂]
  have hc₁ : c₁ = 0 :=
    eliminate_pole_coeff (p := 2) (by norm_num) hα_pos hR₁_pos hR₁_ltR ha₀_pos
      (by positivity : 0 ≤ |c₂| + M₀) hf_nonneg hv_int_pos hf_diff hf_dcont
      (A := fun t ↦ Real.exp (s (t : ℂ)).re / Real.sqrt (1 + rPos ^ 2))
      (g := fun t ↦ c₂ / t + (F₀ (t : ℂ)).re) fun t ⟨ht0, ht_lt⟩ ↦ by
        obtain ⟨hfeq, hAlb, hF0t⟩ := hderiv_f_eq t ⟨ht0, ht_lt.trans_le (min_le_left _ _)⟩
        rw [hc₀, zero_div, zero_add] at hfeq
        have ht1 : t ≤ 1 := (ht_lt.trans_le (min_le_right _ _)).le
        refine ⟨by rw [hfeq]; ring, hAlb, ?_⟩
        rw [← abs_of_pos (pow_pos ht0 2), ← abs_mul,
          show (c₂ / t + (F₀ (t : ℂ)).re) * t ^ 2 = c₂ * t + (F₀ (t : ℂ)).re * t ^ 2 by
            field_simp [ht0.ne']]
        have ht2_le : t ^ 2 ≤ t := by nlinarith
        have hF0_mul : |(F₀ (t : ℂ)).re| * t ^ 2 ≤ M₀ * t :=
          (mul_le_mul_of_nonneg_right hF0t (pow_nonneg ht0.le 2)).trans
            (mul_le_mul_of_nonneg_left ht2_le hM₀_nn)
        calc |c₂ * t + (F₀ (t : ℂ)).re * t ^ 2|
          ≤ |c₂ * t| + |(F₀ (t : ℂ)).re * t ^ 2| := abs_add_le _ _
          _ = |c₂| * t + |(F₀ (t : ℂ)).re| * t ^ 2 := by
              simp [abs_mul, abs_of_pos ht0, abs_of_pos (pow_pos ht0 2)]
          _ ≤ (|c₂| + M₀) * t := by nlinarith [abs_nonneg c₂]
  exact ⟨hc₀, hc₁⟩

private lemma step5_radial_expansion
    {rPos rNeg R R₁ Ms Cs c₂ M₀ : ℝ} {v : ℝ × ℝ → ℝ} {s F₀ : ℂ → ℂ}
    (hlt : rPos < rNeg) (hR : 0 < R) (hR₁_pos : 0 < R₁) (hR₁_ltR : R₁ < R)
    (hCs_nn : 0 ≤ Cs) (hM₀_nn : 0 ≤ M₀)
    (hv_nonneg : ∀ q : ℝ × ℝ, 0 ≤ q.2 → ‖q‖ < R → 0 ≤ v q)
    (hv_smooth : ContDiffOn ℝ 2 v ({q : ℝ × ℝ | 0 ≤ q.2 ∧ ‖q‖ < R} \ {(0, 0)}))
    (hs_bd : ∀ z : ℂ, ‖s z‖ ≤ Ms)
    (hs_holder : ∀ z : ℂ, ‖z‖ ≤ R₁ → ‖s z - s 0‖ ≤ Cs * ‖z‖ ^ ((1 : ℝ) / 2))
    (hs_real : ∀ x : ℝ, (s (x : ℂ)).im = 0)
    (hF₀_bd : ∀ z ∈ closedBall (0 : ℂ) (R₁ / 2), ‖F₀ z‖ ≤ M₀)
    (hupper_eq : ∀ z ∈ ball (0 : ℂ) R₁ \ {0}, 0 ≤ z.im →
      Complex.exp ((Real.arctan rPos : ℂ) * Complex.I) *
        zPow ((Real.arctan rNeg - Real.arctan rPos) / Real.pi) z *
        (((fderivWithin ℝ v ({q : ℝ × ℝ | 0 ≤ q.2 ∧ ‖q‖ < R} \ {(0, 0)})
            (z.re, z.im) (1, 0) : ℝ) : ℂ) -
          ((fderivWithin ℝ v ({q : ℝ × ℝ | 0 ≤ q.2 ∧ ‖q‖ < R} \ {(0, 0)})
            (z.re, z.im) (0, 1) : ℝ) : ℂ) * Complex.I) =
        Complex.exp (s z) * ((c₂ : ℂ) / z + F₀ z)) :
    ∃ C₀ : ℝ, 0 ≤ C₀ ∧
      TendstoUniformlyOn
        (fun r θ ↦ r ^ ((Real.arctan rNeg - Real.arctan rPos) / Real.pi) *
          v (r * Real.cos θ, r * Real.sin θ))
        (fun θ ↦ C₀ * Real.sin ((Real.pi / 2 - Real.arctan rPos) -
          ((Real.arctan rNeg - Real.arctan rPos) / Real.pi) * θ))
        (𝓝[>] 0) (Set.Icc 0 Real.pi) := by
  set α : ℝ := (Real.arctan rNeg - Real.arctan rPos) / Real.pi
  set δPos : ℝ := Real.pi / 2 - Real.arctan rPos
  have hα_pos : 0 < α := div_pos (sub_pos.mpr (Real.arctan_strictMono hlt)) Real.pi_pos
  have hα_lt1 : α < 1 := by
    rw [div_lt_one Real.pi_pos]
    linarith [Real.arctan_lt_pi_div_two rNeg, Real.neg_pi_div_two_lt_arctan rPos]
  have hδ_pos : 0 < δPos := by dsimp [δPos]; linarith [Real.arctan_lt_pi_div_two rPos]
  have hδ_lt : δPos < Real.pi := by dsimp [δPos]; linarith [Real.neg_pi_div_two_lt_arctan rPos]
  let Q : Set (ℝ × ℝ) := {q : ℝ × ℝ | 0 ≤ q.2 ∧ ‖q‖ < R} \ {(0, 0)}
  let gpos : ℂ → ℂ := fun z ↦ ((fderivWithin ℝ v Q (z.re, z.im) (1, 0) : ℝ) : ℂ) -
    ((fderivWithin ℝ v Q (z.re, z.im) (0, 1) : ℝ) : ℂ) * Complex.I
  let u : ℂ := Complex.exp ((Real.arctan rPos : ℂ) * Complex.I)
  have hmaps_pos : MapsTo (fun z : ℂ ↦ (z.re, z.im))
      ((ball (0 : ℂ) R₁ \ {0}) ∩ {z : ℂ | 0 ≤ z.im}) Q := mapsTo_upperHalf_puncturedBox hR₁_ltR
  have hsub_slit : (ball (0 : ℂ) R₁ \ {0}) ∩ {z : ℂ | 0 ≤ z.im} ⊆ slitDomainC :=
    upperHalf_subset_slitDomainC
  have hgpos_cont : ContinuousOn gpos ((ball (0 : ℂ) R₁ \ {0}) ∩ {z : ℂ | 0 ≤ z.im}) := by
    have hcomp := (hv_smooth.fderivWithin (m := 1) uniqueDiffOn_puncturedHalfBox
      (by norm_num)).continuousOn.comp Complex.equivRealProdCLM.continuous.continuousOn hmaps_pos
    exact (Complex.ofRealCLM.continuous.comp_continuousOn
        (hcomp.clm_apply (continuousOn_const (c := ((1 : ℝ), (0 : ℝ)))))).sub
      ((Complex.ofRealCLM.continuous.comp_continuousOn
        (hcomp.clm_apply (continuousOn_const (c := ((0 : ℝ), (1 : ℝ)))))).mul continuousOn_const)
  set C₀ : ℝ := -c₂ * Real.exp (s 0).re / α
  let gΦ : ℂ → ℂ := fun z ↦ Complex.exp (-(Real.arctan rPos : ℂ) * Complex.I) * zPow (-α) z
  let Φ : ℝ × ℝ → ℝ := fun q ↦ (gΦ ((q.1 : ℂ) + (q.2 : ℂ) * Complex.I)).re
  let w : ℝ × ℝ → ℝ := fun q ↦ v q - C₀ * Φ q
  have hs0_eq : Complex.exp (s 0) = ((Real.exp (s 0).re : ℝ) : ℂ) := by
    have h0 : s 0 = ((s 0).re : ℂ) := by
      apply Complex.ext
      · rfl
      · simpa using hs_real 0
    conv_lhs => rw [h0]
    rw [Complex.ofReal_exp]
  have hΦ_polar : ∀ {r θ : ℝ}, 0 < r → θ ∈ Icc (0 : ℝ) Real.pi →
      Φ (r * Real.cos θ, r * Real.sin θ) = r ^ (-α) * Real.sin (δPos - α * θ) := by
    intro r θ hr hθ; dsimp only [Φ, gΦ]
    rw [zPow_polar (-α) hr hθ,
      show Complex.exp (-(Real.arctan rPos : ℂ) * Complex.I) *
        (((r ^ (-α) : ℝ) : ℂ) * Complex.exp (((-α * θ : ℝ) : ℂ) * Complex.I)) =
        ((r ^ (-α) : ℝ) : ℂ) * Complex.exp (((-(Real.arctan rPos + α * θ) : ℝ) : ℂ) * Complex.I) by
        rw [show (((-(Real.arctan rPos + α * θ) : ℝ) : ℂ) * Complex.I) =
          (-(Real.arctan rPos : ℂ) * Complex.I) + (((-α * θ : ℝ) : ℂ) * Complex.I) by
          push_cast; ring, Complex.exp_add]; ring,
      Complex.re_ofReal_mul, Complex.exp_mul_I, ← Complex.ofReal_cos, ← Complex.ofReal_sin,
      Complex.add_re, Complex.ofReal_re, Complex.mul_re, Complex.ofReal_re, Complex.I_re,
      Complex.ofReal_im, Complex.I_im, mul_zero, zero_mul, sub_zero, add_zero, Real.cos_neg,
      show δPos - α * θ = Real.pi / 2 - (Real.arctan rPos + α * θ) by dsimp [δPos]; ring,
      Real.sin_pi_div_two_sub]
  set r₃ : ℝ := R₁ / 4
  have hr₃_pos : 0 < r₃ := by positivity
  have hr₃_lt : r₃ < R₁ := by dsimp [r₃]; linarith
  have hr₃_le2 : r₃ ≤ R₁ / 2 := by dsimp [r₃]; linarith
  set C₃ : ℝ := |c₂| * Real.exp Ms * Cs * r₃ ^ ((1 - α) / 2) +
    Real.exp Ms * M₀ * r₃ ^ (1 - α / 2)
  have _hC₃_nn : 0 ≤ C₃ := by positivity
  have hray_mem : ∀ {θ : ℝ}, θ ∈ Icc (0 : ℝ) Real.pi → ∀ {t : ℝ}, t ∈ Ioo (0 : ℝ) R₁ →
      (t * Real.cos θ, t * Real.sin θ) ∈ Q ∧
      (((t * Real.cos θ : ℝ) : ℂ) + ((t * Real.sin θ : ℝ) : ℂ) * Complex.I) ∈
        ball (0 : ℂ) R₁ \ {0} ∧
      (((t * Real.cos θ : ℝ) : ℂ) + ((t * Real.sin θ : ℝ) : ℂ) * Complex.I) ∈ slitDomainC := by
    intro θ hθ t ⟨ht0, ht1⟩
    set z : ℂ := ((t * Real.cos θ : ℝ) : ℂ) + ((t * Real.sin θ : ℝ) : ℂ) * Complex.I
    have hznorm : ‖z‖ = t := norm_polar_complex ht0.le θ
    have hz0 : z ≠ 0 := by rw [← norm_pos_iff, hznorm]; exact ht0
    have hz_ball : z ∈ ball (0 : ℂ) R₁ \ {0} :=
      ⟨by rw [mem_ball, dist_zero_right, hznorm]; exact ht1, hz0⟩
    have hz_im : 0 ≤ z.im := by
      rw [polar_complex_im]; exact mul_nonneg ht0.le (Real.sin_nonneg_of_mem_Icc hθ)
    have hz_re_im : (z.re, z.im) = (t * Real.cos θ, t * Real.sin θ) :=
      Prod.ext (polar_complex_re t θ) (polar_complex_im t θ)
    exact ⟨hz_re_im ▸ hmaps_pos ⟨hz_ball, hz_im⟩, hz_ball, hsub_slit ⟨hz_ball, hz_im⟩⟩
  have hrad_deriv : ∀ {θ : ℝ}, θ ∈ Icc (0 : ℝ) Real.pi → ∀ {t : ℝ}, t ∈ Ioo (0 : ℝ) R₁ →
      let z : ℂ := ((t * Real.cos θ : ℝ) : ℂ) + ((t * Real.sin θ : ℝ) : ℂ) * Complex.I
      let dw : ℂ := gpos z -
        (C₀ : ℂ) * (-(α : ℂ) * Complex.exp (-(Real.arctan rPos : ℂ) * Complex.I) *
          zPow (-α) z / z)
      HasDerivAt (fun s : ℝ ↦ w (s * Real.cos θ, s * Real.sin θ))
        ((dw * Complex.exp ((θ : ℂ) * Complex.I)).re) t := by
    intro θ hθ t ht z dw
    obtain ⟨hmemQ, hz_ball, hz_slit⟩ := hray_mem hθ ht
    have hγ_d : HasDerivAt (fun s : ℝ ↦ (s * Real.cos θ, s * Real.sin θ))
        (Real.cos θ, Real.sin θ) t := by
      simpa using ((hasDerivAt_id t).mul_const (Real.cos θ)).prodMk
        ((hasDerivAt_id t).mul_const (Real.sin θ))
    have hv_ray : HasDerivAt (fun s : ℝ ↦ v (s * Real.cos θ, s * Real.sin θ))
        (fderivWithin ℝ v Q (t * Real.cos θ, t * Real.sin θ) (Real.cos θ, Real.sin θ)) t :=
      (((hv_smooth.differentiableOn (by norm_num) _ hmemQ).hasFDerivWithinAt).comp_hasDerivWithinAt
        t hγ_d.hasDerivWithinAt (fun s hs ↦ (hray_mem hθ hs).1)).hasDerivAt (isOpen_Ioo.mem_nhds ht)
    have hγC_d : HasDerivAt
        (fun s : ℝ ↦ ((s * Real.cos θ : ℝ) : ℂ) + ((s * Real.sin θ : ℝ) : ℂ) * Complex.I)
        (Complex.exp ((θ : ℂ) * Complex.I)) t := by
      have h1 : HasDerivAt (fun s : ℝ ↦ ((s * Real.cos θ : ℝ) : ℂ)) ((Real.cos θ : ℝ) : ℂ) t := by
        simpa using ((hasDerivAt_id t).mul_const (Real.cos θ)).ofReal_comp
      have h2 : HasDerivAt (fun s : ℝ ↦ ((s * Real.sin θ : ℝ) : ℂ) * Complex.I)
          (((Real.sin θ : ℝ) : ℂ) * Complex.I) t := by
        simpa using (((hasDerivAt_id t).mul_const (Real.sin θ)).ofReal_comp).mul_const Complex.I
      refine (h1.add h2).congr_deriv ?_
      rw [Complex.exp_mul_I, ← Complex.ofReal_cos, ← Complex.ofReal_sin]
    have hgΦ_d : HasDerivAt gΦ
        (-(α : ℂ) * Complex.exp (-(Real.arctan rPos : ℂ) * Complex.I) * zPow (-α) z / z) z := by
      refine ((hasDerivAt_zPow (-α) hz_slit).const_mul _).congr_deriv ?_
      rw [zPow_sub_one (-α) hz_ball.2, Complex.ofReal_neg]; ring
    have hΦ_ray : HasDerivAt (fun s : ℝ ↦ Φ (s * Real.cos θ, s * Real.sin θ))
        (((-(α : ℂ) * Complex.exp (-(Real.arctan rPos : ℂ) * Complex.I) * zPow (-α) z / z) *
          Complex.exp ((θ : ℂ) * Complex.I)).re) t := by
      simpa [Function.comp_def, Φ] using
        (Complex.reCLM.hasFDerivAt.comp t (hgΦ_d.comp t hγC_d).hasFDerivAt).hasDerivAt
    have hv_re : fderivWithin ℝ v Q (t * Real.cos θ, t * Real.sin θ) (Real.cos θ, Real.sin θ) =
        (gpos z * Complex.exp ((θ : ℂ) * Complex.I)).re := by
      rw [show (Real.cos θ, Real.sin θ) =
          Real.cos θ • ((1 : ℝ), (0 : ℝ)) + Real.sin θ • ((0 : ℝ), (1 : ℝ)) by ext <;> simp,
        map_add, map_smul, map_smul, smul_eq_mul, smul_eq_mul, Complex.exp_mul_I,
        ← Complex.ofReal_cos, ← Complex.ofReal_sin]
      simp only [gpos, z, Complex.add_re, Complex.add_im,
        Complex.sub_re, Complex.sub_im, Complex.mul_re, Complex.mul_im, Complex.ofReal_re,
        Complex.ofReal_im, Complex.I_re, Complex.I_im, mul_zero, mul_one, sub_zero, add_zero,
        zero_add]
      ring
    refine (hv_ray.sub (hΦ_ray.const_mul C₀)).congr_deriv ?_
    rw [hv_re]; dsimp only [dw]; simp [sub_mul]; ring
  have hrad_bd : ∀ {θ : ℝ}, θ ∈ Icc (0 : ℝ) Real.pi → ∀ {t : ℝ}, t ∈ Ioc (0 : ℝ) r₃ →
      let z : ℂ := ((t * Real.cos θ : ℝ) : ℂ) + ((t * Real.sin θ : ℝ) : ℂ) * Complex.I
      ‖gpos z - (C₀ : ℂ) * (-(α : ℂ) * Complex.exp (-(Real.arctan rPos : ℂ) * Complex.I) *
        zPow (-α) z / z)‖ ≤ C₃ * t ^ (-1 - α / 2) := by
    intro θ hθ t ⟨ht0, ht3⟩ z
    have ht1 : t < R₁ := ht3.trans_lt hr₃_lt
    obtain ⟨_, hz_ball, _⟩ := hray_mem hθ ⟨ht0, ht1⟩
    have hznorm : ‖z‖ = t := norm_polar_complex ht0.le θ
    have hz_im : 0 ≤ z.im := by
      rw [polar_complex_im]; exact mul_nonneg ht0.le (Real.sin_nonneg_of_mem_Icc hθ)
    have hgpos_eq : gpos z = Complex.exp (-(Real.arctan rPos : ℂ) * Complex.I) * zPow (-α) z *
        (Complex.exp (s z) * ((c₂ : ℂ) / z + F₀ z)) := by
      have hu_inv : Complex.exp (-(Real.arctan rPos : ℂ) * Complex.I) * u = 1 := by
        dsimp only [u]; rw [← Complex.exp_add]; simp
      have hzp_inv : zPow (-α) z * zPow α z = 1 := by rw [mul_comm]; exact zPow_mul_neg α hz_ball.2
      calc gpos z = (Complex.exp (-(Real.arctan rPos : ℂ) * Complex.I) * u) *
            (zPow (-α) z * zPow α z) * gpos z := by rw [hu_inv, hzp_inv, one_mul, one_mul]
        _ = Complex.exp (-(Real.arctan rPos : ℂ) * Complex.I) * zPow (-α) z *
            (u * zPow α z * gpos z) := by ring
        _ = Complex.exp (-(Real.arctan rPos : ℂ) * Complex.I) * zPow (-α) z *
            (Complex.exp (s z) * ((c₂ : ℂ) / z + F₀ z)) := by rw [hupper_eq z hz_ball hz_im]
    have hC₀_term : (C₀ : ℂ) * (-(α : ℂ) * Complex.exp (-(Real.arctan rPos : ℂ) * Complex.I) *
        zPow (-α) z / z) = Complex.exp (-(Real.arctan rPos : ℂ) * Complex.I) * zPow (-α) z *
        (Complex.exp (s 0) * ((c₂ : ℂ) / z)) := by
      rw [show (C₀ : ℂ) = -(c₂ : ℂ) * Complex.exp (s 0) / (α : ℂ) by
        dsimp only [C₀]; rw [hs0_eq]; push_cast; ring]
      field_simp [Complex.ofReal_ne_zero.mpr hα_pos.ne', hz_ball.2]
    rw [show gpos z - (C₀ : ℂ) * (-(α : ℂ) * Complex.exp (-(Real.arctan rPos : ℂ) * Complex.I) *
        zPow (-α) z / z) = Complex.exp (-(Real.arctan rPos : ℂ) * Complex.I) * zPow (-α) z *
          ((c₂ : ℂ) * ((Complex.exp (s z) - Complex.exp (s 0)) / z) +
            Complex.exp (s z) * F₀ z) by rw [hgpos_eq, hC₀_term]; ring,
      norm_mul, norm_mul, show ‖Complex.exp (-(Real.arctan rPos : ℂ) * Complex.I)‖ = 1 by
        simpa [Complex.ofReal_neg] using Complex.norm_exp_ofReal_mul_I (-Real.arctan rPos),
      one_mul, norm_zPow (-α) hz_ball.2, hznorm]
    have hexp_diff : ‖Complex.exp (s z) - Complex.exp (s 0)‖ ≤
        Real.exp Ms * (Cs * t ^ ((1 : ℝ) / 2)) :=
      (norm_exp_sub_exp_le (hs_bd z) (hs_bd 0)).trans (mul_le_mul_of_nonneg_left
        (by simpa [hznorm] using hs_holder z (by rw [hznorm]; exact ht1.le)) (Real.exp_pos Ms).le)
    have hexp_sz : ‖Complex.exp (s z)‖ ≤ Real.exp Ms :=
      (Complex.norm_exp _).trans_le
        (Real.exp_le_exp.mpr ((Complex.re_le_norm (s z)).trans (hs_bd z)))
    have hF0_z : ‖F₀ z‖ ≤ M₀ :=
      hF₀_bd z (by rw [mem_closedBall, dist_zero_right, hznorm]; exact ht3.trans hr₃_le2)
    have hterm1 : t ^ (-α) * ‖(c₂ : ℂ) * ((Complex.exp (s z) - Complex.exp (s 0)) / z)‖ ≤
        |c₂| * Real.exp Ms * Cs * r₃ ^ ((1 - α) / 2) * t ^ (-1 - α / 2) := by
      rw [norm_mul, Complex.norm_real, Real.norm_eq_abs, norm_div, hznorm]
      have h1 : t ^ (-α) * (|c₂| * (‖Complex.exp (s z) - Complex.exp (s 0)‖ / t)) ≤
          t ^ (-α) * (|c₂| * (Real.exp Ms * (Cs * t ^ ((1 : ℝ) / 2)) / t)) := by gcongr
      have hpow1 : t ^ (-α) * (t ^ ((1 : ℝ) / 2) / t) = t ^ ((1 - α) / 2) * t ^ (-1 - α / 2) := by
        rw [div_eq_mul_inv, ← Real.rpow_neg_one t, ← Real.rpow_add ht0, ← Real.rpow_add ht0,
          ← Real.rpow_add ht0]; congr 1; ring
      have htr : t ^ ((1 - α) / 2) ≤ r₃ ^ ((1 - α) / 2) :=
        Real.rpow_le_rpow ht0.le ht3 (by linarith)
      calc t ^ (-α) * (|c₂| * (‖Complex.exp (s z) - Complex.exp (s 0)‖ / t))
        ≤ |c₂| * Real.exp Ms * Cs * (t ^ ((1 - α) / 2) * t ^ (-1 - α / 2)) :=
            h1.trans_eq (by rw [← hpow1]; ring)
        _ ≤ |c₂| * Real.exp Ms * Cs * (r₃ ^ ((1 - α) / 2) * t ^ (-1 - α / 2)) := by gcongr
        _ = |c₂| * Real.exp Ms * Cs * r₃ ^ ((1 - α) / 2) * t ^ (-1 - α / 2) := by ring
    have hterm2 : t ^ (-α) * ‖Complex.exp (s z) * F₀ z‖ ≤
        Real.exp Ms * M₀ * r₃ ^ (1 - α / 2) * t ^ (-1 - α / 2) := by
      rw [norm_mul]
      have hpow2 : t ^ (-α) = t ^ (1 - α / 2) * t ^ (-1 - α / 2) := by
        rw [← Real.rpow_add ht0]; congr 1; ring
      have htr : t ^ (1 - α / 2) ≤ r₃ ^ (1 - α / 2) := Real.rpow_le_rpow ht0.le ht3 (by linarith)
      calc t ^ (-α) * (‖Complex.exp (s z)‖ * ‖F₀ z‖) ≤ t ^ (-α) * (Real.exp Ms * M₀) := by gcongr
        _ = Real.exp Ms * M₀ * (t ^ (1 - α / 2) * t ^ (-1 - α / 2)) := by rw [← hpow2]; ring
        _ ≤ Real.exp Ms * M₀ * (r₃ ^ (1 - α / 2) * t ^ (-1 - α / 2)) := by gcongr
        _ = Real.exp Ms * M₀ * r₃ ^ (1 - α / 2) * t ^ (-1 - α / 2) := by ring
    calc t ^ (-α) * ‖(c₂ : ℂ) * ((Complex.exp (s z) - Complex.exp (s 0)) / z) +
          Complex.exp (s z) * F₀ z‖
      ≤ t ^ (-α) * (‖(c₂ : ℂ) * ((Complex.exp (s z) - Complex.exp (s 0)) / z)‖ +
          ‖Complex.exp (s z) * F₀ z‖) := by gcongr; exact norm_add_le _ _
      _ ≤ C₃ * t ^ (-1 - α / 2) := by dsimp [C₃]; linarith [hterm1, hterm2]
  have hw_arc_cont : ContinuousOn (fun θ : ℝ ↦ w (r₃ * Real.cos θ, r₃ * Real.sin θ))
      (Icc 0 Real.pi) :=
    (hv_smooth.continuousOn.comp ((continuous_const.mul Real.continuous_cos).prodMk
      (continuous_const.mul Real.continuous_sin)).continuousOn
      fun θ hθ ↦ (hray_mem hθ ⟨hr₃_pos, hr₃_lt⟩).1).sub (continuousOn_const.mul
      ((continuousOn_const.mul (Real.continuous_sin.comp
        (continuous_const.sub (continuous_const.mul continuous_id))).continuousOn).congr
        fun θ hθ ↦ hΦ_polar hr₃_pos hθ))
  obtain ⟨M₃', hM₃'⟩ := isCompact_Icc.exists_bound_of_continuousOn hw_arc_cont
  set M₃ : ℝ := max M₃' 0
  have hM₃_bd : ∀ θ ∈ Icc (0 : ℝ) Real.pi, |w (r₃ * Real.cos θ, r₃ * Real.sin θ)| ≤ M₃ :=
    fun θ hθ ↦ (show |w (r₃ * Real.cos θ, r₃ * Real.sin θ)| ≤ M₃' by
      simpa [Real.norm_eq_abs] using hM₃' θ hθ).trans (le_max_left _ _)
  have hw_unif_bd : ∀ {r θ : ℝ}, r ∈ Ioc (0 : ℝ) r₃ → θ ∈ Icc (0 : ℝ) Real.pi →
      |r ^ α * v (r * Real.cos θ, r * Real.sin θ) - C₀ * Real.sin (δPos - α * θ)| ≤
        M₃ * r ^ α + (2 * C₃ / α) * r ^ (α / 2) := by
    intro r θ ⟨hr0, hr3⟩ hθ
    let γ : ℝ → ℂ := fun t ↦ ((t * Real.cos θ : ℝ) : ℂ) + ((t * Real.sin θ : ℝ) : ℂ) * Complex.I
    let dw : ℝ → ℂ := fun t ↦ gpos (γ t) - (C₀ : ℂ) * (-(α : ℂ) *
      Complex.exp (-(Real.arctan rPos : ℂ) * Complex.I) * zPow (-α) (γ t) / γ t)
    let dr : ℝ → ℝ := fun t ↦ (dw t * Complex.exp ((θ : ℂ) * Complex.I)).re
    have hγ_cont : Continuous γ :=
      (Complex.continuous_ofReal.comp (continuous_id.mul continuous_const)).add
        ((Complex.continuous_ofReal.comp (continuous_id.mul continuous_const)).mul continuous_const)
    have hdr_cont : ContinuousOn dr (Icc r r₃) := by
      have hmaps_pos' : MapsTo γ (Icc r r₃) ((ball (0 : ℂ) R₁ \ {0}) ∩ {z : ℂ | 0 ≤ z.im}) :=
        fun t ht ↦ by
          have htIoo : t ∈ Ioo (0 : ℝ) R₁ := ⟨lt_of_lt_of_le hr0 ht.1, ht.2.trans_lt hr₃_lt⟩
          refine ⟨(hray_mem hθ htIoo).2.1, ?_⟩
          change 0 ≤ (γ t).im; rw [polar_complex_im]
          exact mul_nonneg htIoo.1.le (Real.sin_nonneg_of_mem_Icc hθ)
      have hmaps_slit' : MapsTo γ (Icc r r₃) slitDomainC := fun t ht ↦
        (hray_mem hθ ⟨lt_of_lt_of_le hr0 ht.1, ht.2.trans_lt hr₃_lt⟩).2.2
      exact Complex.continuous_re.comp_continuousOn
        (((hgpos_cont.comp hγ_cont.continuousOn hmaps_pos').sub
          (continuousOn_const.mul ((continuousOn_const.mul
            ((contDiffOn_zPow (-α)).continuousOn.comp hγ_cont.continuousOn hmaps_slit')).div
            hγ_cont.continuousOn fun t ht ↦ (hmaps_pos' ht).1.2))).mul continuousOn_const)
    have hftc : ∫ t in r..r₃, dr t =
        w (r₃ * Real.cos θ, r₃ * Real.sin θ) - w (r * Real.cos θ, r * Real.sin θ) :=
      intervalIntegral.integral_eq_sub_of_hasDerivAt (fun t ht ↦ by
        rw [uIcc_of_le hr3] at ht
        exact hrad_deriv hθ ⟨lt_of_lt_of_le hr0 ht.1, ht.2.trans_lt hr₃_lt⟩)
        (hdr_cont.intervalIntegrable_of_Icc hr3)
    have hint_le : |∫ t in r..r₃, dr t| ≤ (2 * C₃ / α) * r ^ (-(α / 2)) := by
      have hnorm_dr : ∀ t ∈ Icc r r₃, |dr t| ≤ C₃ * t ^ (-1 - α / 2) := fun t ht ↦ by
        have h1 : |dr t| ≤ ‖dw t * Complex.exp ((θ : ℂ) * Complex.I)‖ := Complex.abs_re_le_norm _
        rw [norm_mul, Complex.norm_exp_ofReal_mul_I, mul_one] at h1
        exact h1.trans (hrad_bd hθ ⟨lt_of_lt_of_le hr0 ht.1, ht.2⟩)
      calc |∫ t in r..r₃, dr t|
        ≤ ∫ t in r..r₃, |dr t| := by
            simpa [Real.norm_eq_abs] using
              intervalIntegral.norm_integral_le_integral_norm (f := dr) hr3
        _ ≤ ∫ t in r..r₃, C₃ * t ^ (-1 - α / 2) :=
            intervalIntegral.integral_mono_on hr3 (hdr_cont.abs.intervalIntegrable_of_Icc hr3)
              ((continuousOn_const.mul (ContinuousOn.rpow_const continuousOn_id
                fun t (ht : t ∈ Icc r r₃) ↦
                  Or.inl (lt_of_lt_of_le hr0 ht.1).ne')).intervalIntegrable_of_Icc hr3) hnorm_dr
        _ = C₃ * ((r ^ (-(α / 2)) - r₃ ^ (-(α / 2))) / (α / 2)) := by
            rw [intervalIntegral.integral_const_mul,
              show (fun t : ℝ ↦ t ^ (-1 - α / 2)) = fun t : ℝ ↦ t ^ (-(α / 2) - 1) by
                ext t; ring_nf, rpow_neg_antideriv (by linarith : 0 < α / 2) hr0 hr3]
        _ ≤ C₃ * (r ^ (-(α / 2)) / (α / 2)) := by
            gcongr; linarith [Real.rpow_pos_of_pos hr₃_pos (-(α / 2))]
        _ = (2 * C₃ / α) * r ^ (-(α / 2)) := by field_simp [hα_pos.ne']
    have hw_bd : |w (r * Real.cos θ, r * Real.sin θ)| ≤ M₃ + (2 * C₃ / α) * r ^ (-(α / 2)) := by
      have h2 := abs_sub_abs_le_abs_sub (w (r * Real.cos θ, r * Real.sin θ))
        (w (r₃ * Real.cos θ, r₃ * Real.sin θ))
      rw [abs_sub_comm (w (r * Real.cos θ, r * Real.sin θ)), ← hftc] at h2
      linarith [hM₃_bd θ hθ, hint_le]
    have hmul_eq : r ^ α * v (r * Real.cos θ, r * Real.sin θ) - C₀ * Real.sin (δPos - α * θ) =
        r ^ α * w (r * Real.cos θ, r * Real.sin θ) := by
      dsimp only [w]; rw [hΦ_polar hr0 hθ, mul_sub]; congr 1
      calc C₀ * Real.sin (δPos - α * θ) = (r ^ α * r ^ (-α)) * (C₀ * Real.sin (δPos - α * θ)) := by
            rw [← Real.rpow_add hr0, add_neg_cancel, Real.rpow_zero, one_mul]
        _ = r ^ α * (C₀ * (r ^ (-α) * Real.sin (δPos - α * θ))) := by ring
    rw [hmul_eq, abs_mul, abs_of_pos (Real.rpow_pos_of_pos hr0 α)]
    have hpow_half : r ^ α * r ^ (-(α / 2)) = r ^ (α / 2) := by
      rw [← Real.rpow_add hr0]; congr 1; ring
    calc r ^ α * |w (r * Real.cos θ, r * Real.sin θ)|
      ≤ r ^ α * (M₃ + (2 * C₃ / α) * r ^ (-(α / 2))) := by gcongr
      _ = M₃ * r ^ α + (2 * C₃ / α) * r ^ (α / 2) := by rw [← hpow_half]; ring
  have htendsto_unif : TendstoUniformlyOn
      (fun r θ ↦ r ^ α * v (r * Real.cos θ, r * Real.sin θ))
      (fun θ ↦ C₀ * Real.sin (δPos - α * θ)) (𝓝[>] 0) (Icc 0 Real.pi) := by
    rw [Metric.tendstoUniformlyOn_iff]
    intro ε hε
    have hlim_rhs : Tendsto (fun r : ℝ ↦ M₃ * r ^ α + (2 * C₃ / α) * r ^ (α / 2))
        (𝓝[>] (0 : ℝ)) (𝓝 0) := by
      have h1 : Tendsto (fun r : ℝ ↦ r ^ α) (𝓝[>] (0 : ℝ)) (𝓝 0) := by
        simpa [Real.zero_rpow hα_pos.ne'] using
          ((Real.continuous_rpow_const hα_pos.le).continuousAt (x := (0 : ℝ))).tendsto.mono_left
            nhdsWithin_le_nhds
      have h2 : Tendsto (fun r : ℝ ↦ r ^ (α / 2)) (𝓝[>] (0 : ℝ)) (𝓝 0) := by
        simpa [Real.zero_rpow (by linarith : α / 2 ≠ 0)] using
          ((Real.continuous_rpow_const (by linarith : 0 ≤ α / 2)).continuousAt
            (x := (0 : ℝ))).tendsto.mono_left nhdsWithin_le_nhds
      simpa using (h1.const_mul M₃).add (h2.const_mul (2 * C₃ / α))
    filter_upwards [Ioc_mem_nhdsGT hr₃_pos, hlim_rhs.eventually (gt_mem_nhds hε)] with r hr hlt_ε
    intro θ hθ
    rw [Real.dist_eq, abs_sub_comm]
    exact (hw_unif_bd hr hθ).trans_lt hlt_ε
  have hC₀_nn : 0 ≤ C₀ := by
    have hlim0 : Tendsto (fun r : ℝ ↦ r ^ α * v (r, 0)) (𝓝[>] (0 : ℝ))
        (𝓝 (C₀ * Real.sin δPos)) := by
      simpa using htendsto_unif.tendsto_at
        (show (0 : ℝ) ∈ Icc 0 Real.pi from ⟨le_rfl, Real.pi_pos.le⟩)
    have hev_nn : ∀ᶠ r : ℝ in 𝓝[>] (0 : ℝ), 0 ≤ r ^ α * v (r, 0) :=
      Filter.mem_of_superset (Ioo_mem_nhdsGT hR) fun r hr ↦
        mul_nonneg (Real.rpow_nonneg hr.1.le α)
          (hv_nonneg (r, 0) le_rfl (by simpa [Prod.norm_def, abs_of_pos hr.1] using ⟨hr.2, hR⟩))
    exact nonneg_of_mul_nonneg_left (ge_of_tendsto hlim0 hev_nn)
      (Real.sin_pos_of_pos_of_lt_pi hδ_pos hδ_lt)
  exact ⟨C₀, hC₀_nn, htendsto_unif⟩

/-! ### Main theorem -/

/-- Principal corner expansion under pure two-sided oblique boundary conditions: if `v` is a
nonnegative `C²` solution of `(1/2) Δv - μ₁ ∂_x v + μ₂ ∂_y v = 0` on a punctured half-plane
neighborhood `Q_R \ {(0, 0)}` with `L¹` interior and boundary traces and homogeneous oblique
boundary conditions `∂_y^+ v(x, 0) - r₊ ∂_x v(x, 0) = 0` (`x > 0`) and
`∂_y^+ v(x, 0) - r₋ ∂_x v(x, 0) = 0` (`x < 0`) for `r₊ < r₋`, then there exists `C₀ ≥ 0` such that
`r^α v(r cos θ, r sin θ) → C₀ sin(δ₊ - α θ)` uniformly on `[0, π]` as `r → 0⁺`, where
`α = (arctan r₋ - arctan r₊) / π` and `δ₊ = π / 2 - arctan r₊`. -/
theorem obliqueCorner_pureOblique_expansion
    {rPos rNeg mu1 mu2 R : ℝ} {v : ℝ × ℝ → ℝ}
    (hlt : rPos < rNeg) (hR : 0 < R)
    (hv_nonneg : ∀ q : ℝ × ℝ, 0 ≤ q.2 → ‖q‖ < R → 0 ≤ v q)
    (hv_smooth : ContDiffOn ℝ 2 v ({q : ℝ × ℝ | 0 ≤ q.2 ∧ ‖q‖ < R} \ {(0, 0)}))
    (hv_int : IntegrableOn v {q : ℝ × ℝ | 0 < q.2 ∧ ‖q‖ < R})
    (hv_int_pos : IntegrableOn (fun x : ℝ ↦ v (x, 0)) (Set.Ioo 0 R))
    (hv_int_neg : IntegrableOn (fun x : ℝ ↦ v (x, 0)) (Set.Ioo (-R) 0))
    (hv_pde : ∀ x y : ℝ, 0 < y → ‖(x, y)‖ < R →
      (1 / 2 : ℝ) * (deriv (fun s : ℝ ↦ deriv (fun r : ℝ ↦ v (r, y)) s) x +
        deriv (fun s : ℝ ↦ deriv (fun r : ℝ ↦ v (x, r)) s) y) -
      mu1 * deriv (fun r : ℝ ↦ v (r, y)) x + mu2 * deriv (fun r : ℝ ↦ v (x, r)) y = 0)
    (hv_bc_pos : ∀ x ∈ Set.Ioo (0 : ℝ) R,
      derivWithin (fun r : ℝ ↦ v (x, r)) (Set.Ici 0) 0 -
        rPos * deriv (fun r : ℝ ↦ v (r, 0)) x = 0)
    (hv_bc_neg : ∀ x ∈ Set.Ioo (-R) (0 : ℝ),
      derivWithin (fun r : ℝ ↦ v (x, r)) (Set.Ici 0) 0 -
        rNeg * deriv (fun r : ℝ ↦ v (r, 0)) x = 0) :
    ∃ C₀ : ℝ, 0 ≤ C₀ ∧
      TendstoUniformlyOn
        (fun r θ ↦ r ^ ((Real.arctan rNeg - Real.arctan rPos) / Real.pi) *
          v (r * Real.cos θ, r * Real.sin θ))
        (fun θ ↦ C₀ * Real.sin ((Real.pi / 2 - Real.arctan rPos) -
          ((Real.arctan rNeg - Real.arctan rPos) / Real.pi) * θ))
        (𝓝[>] 0) (Set.Icc 0 Real.pi) := by
  obtain ⟨R₁, Ms, Cs, c₀, c₁, c₂, M₀, s, F₀, hR₁_pos, hR₁_ltR, _, hCs_nn, hM₀_nn,
    hs_bd, hs_holder, hs_real, hF₀_bd, hupper_eq, hdx_pos, hray_eq⟩ :=
    step2_3_laurent_factorization hlt hR hv_smooth hv_int hv_int_pos hv_int_neg
      hv_pde hv_bc_pos hv_bc_neg
  obtain ⟨hc₀, hc₁⟩ :=
    step4_eliminate_poles hlt hR hR₁_pos hR₁_ltR hM₀_nn hv_nonneg hv_smooth hv_int_pos
      hs_bd hs_real hF₀_bd hdx_pos hray_eq
  refine step5_radial_expansion (c₂ := c₂) hlt hR hR₁_pos hR₁_ltR hCs_nn hM₀_nn hv_nonneg hv_smooth
    hs_bd hs_holder hs_real hF₀_bd fun z hz hzi ↦ ?_
  have h := hupper_eq z hz hzi
  rw [hc₀, hc₁] at h
  simpa only [Complex.ofReal_zero, zero_div, zero_add] using h

end

end PaperLib.PDE
