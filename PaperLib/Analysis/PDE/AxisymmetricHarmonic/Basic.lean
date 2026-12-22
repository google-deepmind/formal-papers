/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The PaperLib contributors
-/
module

public import PaperLib.Analysis.PDE.AxisymmetricEuler
public import Mathlib.Analysis.InnerProductSpace.Harmonic.Basic

import Mathlib.Analysis.Calculus.FDeriv.Symmetric
import Mathlib.Analysis.SpecialFunctions.Log.Deriv
import TauCeti.Analysis.Calculus.DerivativeTest
import TauCeti.Analysis.InnerProductSpace.Harmonic.Decay
import TauCeti.Analysis.InnerProductSpace.Harmonic.Deriv

/-!
# Axisymmetric Harmonic Functions, Conjugates, Fundamental Potentials, and Liouville Rigidity

Theory of axisymmetric harmonic functions on the meridional half-plane $\{\rho > 0\}$: the
axisymmetric Laplacian $\Delta_{\mathrm{ax}} U = U_{\rho\rho} + \rho^{-1} U_\rho + U_{zz}$,
exact bridge to 3D Euclidean harmonicity on `Vec3`, axisymmetric harmonic conjugates (Stokes
stream functions), the fundamental potentials $\log(\rho^2)$ and
$U_0(\rho, z) = 2 R - 2 z \log((R + z)/\rho)$ with $\rho \to 0^+$ limits, half-plane maximum
principles for $w$, $U_\rho$, and $U_{zz}$, global axisymmetric subquadratic Liouville rigidity,
and nontrivial positive/negative witnesses.

## Main declarations

* `TauCeti.PDE.meridionalHalfPlane`, `TauCeti.PDE.meridionalRadius`,
  `TauCeti.PDE.axisymmetricLaplacian`, `TauCeti.PDE.IsAxisymmetricHarmonicOn`.
* `TauCeti.PDE.laplacian_axisymmetricScalarField`,
  `TauCeti.PDE.harmonicAt_axisymmetricScalarField_iff`,
  `TauCeti.PDE.harmonicOnNhd_axisymmetricScalarField_iff`.
* `TauCeti.PDE.IsAxisymmetricConjugateOn`,
  `TauCeti.PDE.isAxisymmetricHarmonicOn_of_isAxisymmetricConjugateOn`,
  `TauCeti.PDE.eqOn_add_const_of_isAxisymmetricConjugateOn`.
* `TauCeti.PDE.axisymmetricLogPot`, `TauCeti.PDE.axisymmetricLogConj`,
  `TauCeti.PDE.axisymmetricAsympPot`, `TauCeti.PDE.axisymmetricAsympConj`, with derivatives and
  `tendsto_axisymmetricAsympPot_div_log_sq`, `tendsto_axisymmetricAsympConj`.
* `TauCeti.PDE.axisymmetricHarmonic_neg_of_boundary`,
  `TauCeti.PDE.axisymmetricRadialOp_pos_of_boundary`,
  `TauCeti.PDE.partialRho_pos_of_boundary`, `TauCeti.PDE.partialZ_partialZ_neg_of_boundary`.
* `TauCeti.PDE.exists_affine_z_of_axisymmetric_harmonic_subquadratic`,
  `TauCeti.PDE.exists_affine_z_of_axisymmetric_harmonic_mul_log`.
* `TauCeti.PDE.axisymmetricLaplacian_fst_sq`, `TauCeti.PDE.not_isAxisymmetricHarmonicOn_fst_sq`,
  `TauCeti.PDE.axisymmetricLaplacian_snd_sq`, `TauCeti.PDE.not_isAxisymmetricHarmonicOn_snd_sq`.

## References

* Marcus Khuri, Gilbert Weinstein, Sumio Yamada, *Balancing Static Vacuum Black Holes with
  Signed Masses in 4 and 5 Dimensions*, arXiv:2105.13260 (2021) (source licensed under CC BY
  4.0).
-/

@[expose] public section

noncomputable section

namespace TauCeti.PDE

open EuclideanSpace Filter IncompressibleNavierStokes InnerProductSpace Metric Set Topology
open scoped ContDiff Laplacian RealInnerProductSpace

/-! ### 1. Meridional half-plane, axisymmetric Laplacian, and 3D harmonicity bridge -/

/-- The open meridional half-plane $\{(\rho, z) \in \mathbb{R}^2 : \rho > 0\}$. -/
def meridionalHalfPlane : Set (ℝ × ℝ) := {p | 0 < p.1}

theorem meridionalHalfPlane_def : meridionalHalfPlane = {p : ℝ × ℝ | 0 < p.1} := rfl

@[simp, grind =]
theorem mem_meridionalHalfPlane_iff (p : ℝ × ℝ) : p ∈ meridionalHalfPlane ↔ 0 < p.1 := Iff.rfl

theorem isOpen_meridionalHalfPlane : IsOpen meridionalHalfPlane :=
  isOpen_lt continuous_const continuous_fst

theorem convex_meridionalHalfPlane : Convex ℝ meridionalHalfPlane := by
  intro x hx y hy a b ha hb hab
  rw [mem_meridionalHalfPlane_iff] at hx hy ⊢
  simp only [Prod.smul_fst, Prod.fst_add, smul_eq_mul]
  rcases ha.eq_or_lt with rfl | ha'
  · rw [zero_add] at hab; rw [hab, zero_mul, zero_add, one_mul]; exact hy
  · nlinarith

theorem isConnected_meridionalHalfPlane : IsConnected meridionalHalfPlane :=
  ⟨⟨(1, 0), by simp⟩, convex_meridionalHalfPlane.isPreconnected⟩

/-- Meridional radius $R(\rho, z) = \sqrt{\rho^2 + z^2}$ on $\mathbb{R}^2$. -/
def meridionalRadius (p : ℝ × ℝ) : ℝ := Real.sqrt (p.1 ^ 2 + p.2 ^ 2)

theorem meridionalRadius_def (p : ℝ × ℝ) :
    meridionalRadius p = Real.sqrt (p.1 ^ 2 + p.2 ^ 2) := rfl

theorem meridionalRadius_nonneg (p : ℝ × ℝ) : 0 ≤ meridionalRadius p := Real.sqrt_nonneg _

theorem meridionalRadius_sq (p : ℝ × ℝ) : meridionalRadius p ^ 2 = p.1 ^ 2 + p.2 ^ 2 :=
  Real.sq_sqrt (by positivity)

theorem meridionalRadius_pos {p : ℝ × ℝ} (hp : p ∈ meridionalHalfPlane) :
    0 < meridionalRadius p := by
  have hp1 : 0 < p.1 := (mem_meridionalHalfPlane_iff p).mp hp
  rw [meridionalRadius_def, Real.sqrt_pos]; positivity

theorem abs_snd_lt_meridionalRadius {p : ℝ × ℝ} (hp : p ∈ meridionalHalfPlane) :
    |p.2| < meridionalRadius p := by
  have hp1 : 0 < p.1 := (mem_meridionalHalfPlane_iff p).mp hp
  have hsq : |p.2| ^ 2 < meridionalRadius p ^ 2 := by
    rw [sq_abs, meridionalRadius_sq]; linarith [sq_pos_of_pos hp1]
  nlinarith [abs_nonneg p.2, meridionalRadius_nonneg p]

theorem meridionalRadius_add_snd_pos {p : ℝ × ℝ} (hp : p ∈ meridionalHalfPlane) :
    0 < meridionalRadius p + p.2 := by linarith [(abs_lt.mp (abs_snd_lt_meridionalRadius hp)).1]

theorem meridionalRadius_sub_snd_pos {p : ℝ × ℝ} (hp : p ∈ meridionalHalfPlane) :
    0 < meridionalRadius p - p.2 := by linarith [(abs_lt.mp (abs_snd_lt_meridionalRadius hp)).2]

@[grind =]
theorem meridionalRadius_cylCoords (x : Vec3) : meridionalRadius (cylCoords x) = ‖x‖ := by
  rw [meridionalRadius_def, cylCoords_apply, cylRadius_sq, EuclideanSpace.norm_eq,
    Fin.sum_univ_three]
  simp only [Real.norm_eq_abs, sq_abs, add_assoc]

@[simp]
theorem meridionalRadius_cylRadius_snd (x : Vec3) :
    meridionalRadius (cylRadius x, x.ofLp 2) = ‖x‖ :=
  meridionalRadius_cylCoords x

theorem continuous_meridionalRadius : Continuous meridionalRadius := by
  unfold meridionalRadius; fun_prop

theorem contDiffAt_meridionalRadius {n : ℕ∞ω} {p : ℝ × ℝ} (hp : p ∈ meridionalHalfPlane) :
    ContDiffAt ℝ n meridionalRadius p := by
  have hp1 : 0 < p.1 := (mem_meridionalHalfPlane_iff p).mp hp
  exact (Real.contDiffAt_sqrt (by positivity)).comp p
    ((contDiff_fst.pow 2).add (contDiff_snd.pow 2)).contDiffAt

theorem partialRho_of_hasFDerivAt {f : ℝ × ℝ → ℝ} {L : ℝ × ℝ →L[ℝ] ℝ} {p : ℝ × ℝ}
    (hf : HasFDerivAt f L p) : partialRho f p = L (1, 0) := by
  rw [partialRho_def]; simpa [Function.comp_def] using
    (hf.comp p.1 (hasFDerivAt_prodMk_left (𝕜 := ℝ) p.1 p.2)).hasDerivAt.deriv

theorem partialZ_of_hasFDerivAt {f : ℝ × ℝ → ℝ} {L : ℝ × ℝ →L[ℝ] ℝ} {p : ℝ × ℝ}
    (hf : HasFDerivAt f L p) : partialZ f p = L (0, 1) := by
  rw [partialZ_def]; simpa [Function.comp_def] using
    (hf.comp p.2 (hasFDerivAt_prodMk_right (𝕜 := ℝ) p.1 p.2)).hasDerivAt.deriv

theorem partialRho_eq_fderiv {f : ℝ × ℝ → ℝ} {p : ℝ × ℝ} (hf : DifferentiableAt ℝ f p) :
    partialRho f p = fderiv ℝ f p (1, 0) := partialRho_of_hasFDerivAt hf.hasFDerivAt

theorem partialZ_eq_fderiv {f : ℝ × ℝ → ℝ} {p : ℝ × ℝ} (hf : DifferentiableAt ℝ f p) :
    partialZ f p = fderiv ℝ f p (0, 1) := partialZ_of_hasFDerivAt hf.hasFDerivAt

theorem hasDerivAt_partialRho_slice {f : ℝ × ℝ → ℝ} {p : ℝ × ℝ}
    (hf : DifferentiableAt ℝ f p) : HasDerivAt (fun r ↦ f (r, p.2)) (partialRho f p) p.1 := by
  rw [partialRho_eq_fderiv hf]; simpa [Function.comp_def] using
    (hf.hasFDerivAt.comp p.1 (hasFDerivAt_prodMk_left (𝕜 := ℝ) p.1 p.2)).hasDerivAt

theorem hasDerivAt_partialZ_slice {f : ℝ × ℝ → ℝ} {p : ℝ × ℝ}
    (hf : DifferentiableAt ℝ f p) : HasDerivAt (fun z ↦ f (p.1, z)) (partialZ f p) p.2 := by
  rw [partialZ_eq_fderiv hf]; simpa [Function.comp_def] using
    (hf.hasFDerivAt.comp p.2 (hasFDerivAt_prodMk_right (𝕜 := ℝ) p.1 p.2)).hasDerivAt

theorem contDiffAt_partialRho {m n : ℕ∞ω} {f : ℝ × ℝ → ℝ} {p : ℝ × ℝ}
    (hf : ContDiffAt ℝ n f p) (hmn : m + 1 ≤ n) : ContDiffAt ℝ m (partialRho f) p := by
  refine (((ContinuousLinearMap.apply ℝ ℝ ((1 : ℝ), (0 : ℝ))).contDiff.contDiffAt).comp p
    (hf.fderiv_right hmn)).congr_of_eventuallyEq ?_
  filter_upwards [(hf.of_le ((le_add_self : (1 : ℕ∞ω) ≤ m + 1).trans hmn)).eventually
    (by simp : (1 : ℕ∞ω) ≠ ∞)] with q hq
  exact partialRho_eq_fderiv (hq.differentiableAt one_ne_zero)

theorem contDiffAt_partialZ {m n : ℕ∞ω} {f : ℝ × ℝ → ℝ} {p : ℝ × ℝ}
    (hf : ContDiffAt ℝ n f p) (hmn : m + 1 ≤ n) : ContDiffAt ℝ m (partialZ f) p := by
  refine (((ContinuousLinearMap.apply ℝ ℝ ((0 : ℝ), (1 : ℝ))).contDiff.contDiffAt).comp p
    (hf.fderiv_right hmn)).congr_of_eventuallyEq ?_
  filter_upwards [(hf.of_le ((le_add_self : (1 : ℕ∞ω) ≤ m + 1).trans hmn)).eventually
    (by simp : (1 : ℕ∞ω) ≠ ∞)] with q hq
  exact partialZ_eq_fderiv (hq.differentiableAt one_ne_zero)

theorem partialRho_add {f g : ℝ × ℝ → ℝ} {p : ℝ × ℝ}
    (hf : DifferentiableAt ℝ f p) (hg : DifferentiableAt ℝ g p) :
    partialRho (f + g) p = partialRho f p + partialRho g p := by
  rw [partialRho_def]
  exact ((hasDerivAt_partialRho_slice hf).fun_add (hasDerivAt_partialRho_slice hg)).deriv

theorem partialZ_add {f g : ℝ × ℝ → ℝ} {p : ℝ × ℝ}
    (hf : DifferentiableAt ℝ f p) (hg : DifferentiableAt ℝ g p) :
    partialZ (f + g) p = partialZ f p + partialZ g p := by
  rw [partialZ_def]
  exact ((hasDerivAt_partialZ_slice hf).fun_add (hasDerivAt_partialZ_slice hg)).deriv

theorem partialRho_partialZ_comm {f : ℝ × ℝ → ℝ} {p : ℝ × ℝ} (hf : ContDiffAt ℝ 2 f p) :
    partialRho (partialZ f) p = partialZ (partialRho f) p := by
  have hfd := (hf.fderiv_right (m := 1) (by norm_num)).differentiableAt one_ne_zero
  have hev_z : (fun q ↦ fderiv ℝ f q (0, 1)) =ᶠ[𝓝 p] partialZ f :=
    (hf.eventually (by simp : (2 : ℕ∞ω) ≠ ∞)).mono fun _ hq ↦
      (partialZ_eq_fderiv (hq.differentiableAt (by norm_num))).symm
  have hev_r : (fun q ↦ fderiv ℝ f q (1, 0)) =ᶠ[𝓝 p] partialRho f :=
    (hf.eventually (by simp : (2 : ℕ∞ω) ≠ ∞)).mono fun _ hq ↦
      (partialRho_eq_fderiv (hq.differentiableAt (by norm_num))).symm
  have hdz := (((ContinuousLinearMap.apply ℝ ℝ ((0 : ℝ), (1 : ℝ))).hasFDerivAt.comp p
    hfd.hasFDerivAt).congr_of_eventuallyEq hev_z.symm).fderiv
  have hdr := (((ContinuousLinearMap.apply ℝ ℝ ((1 : ℝ), (0 : ℝ))).hasFDerivAt.comp p
    hfd.hasFDerivAt).congr_of_eventuallyEq hev_r.symm).fderiv
  rw [partialRho_eq_fderiv ((contDiffAt_partialZ hf (by norm_num)).differentiableAt one_ne_zero),
    partialZ_eq_fderiv ((contDiffAt_partialRho hf (by norm_num)).differentiableAt one_ne_zero),
    hdz, hdr]
  simpa using hf.isSymmSndFDerivAt (by norm_num) (1, 0) (0, 1)

theorem partialRho_congr_open {f g : ℝ × ℝ → ℝ} {Ω : Set (ℝ × ℝ)}
    (hΩ : IsOpen Ω) (heq : EqOn f g Ω) {p : ℝ × ℝ} (hp : p ∈ Ω) :
    partialRho f p = partialRho g p := by
  have hev : (fun r ↦ f (r, p.2)) =ᶠ[𝓝 p.1] fun r ↦ g (r, p.2) :=
    ((continuousAt_id.prodMk continuousAt_const).tendsto.eventually (hΩ.mem_nhds hp)).mono
      fun _ hr ↦ heq hr
  rw [partialRho_def, hev.deriv_eq, partialRho_def]

theorem partialZ_congr_open {f g : ℝ × ℝ → ℝ} {Ω : Set (ℝ × ℝ)}
    (hΩ : IsOpen Ω) (heq : EqOn f g Ω) {p : ℝ × ℝ} (hp : p ∈ Ω) :
    partialZ f p = partialZ g p := by
  have hev : (fun z ↦ f (p.1, z)) =ᶠ[𝓝 p.2] fun z ↦ g (p.1, z) :=
    ((continuousAt_const.prodMk continuousAt_id).tendsto.eventually (hΩ.mem_nhds hp)).mono
      fun _ hz ↦ heq hz
  rw [partialZ_def, hev.deriv_eq, partialZ_def]

theorem hasFDerivAt_meridionalRadius {p : ℝ × ℝ} (hp : p ∈ meridionalHalfPlane) :
    HasFDerivAt meridionalRadius
      ((p.1 / meridionalRadius p) • ContinuousLinearMap.fst ℝ ℝ ℝ +
        (p.2 / meridionalRadius p) • ContinuousLinearMap.snd ℝ ℝ ℝ) p := by
  have hp1 : 0 < p.1 := (mem_meridionalHalfPlane_iff p).mp hp
  have hR : 0 < meridionalRadius p := meridionalRadius_pos hp
  have h1 : HasFDerivAt (fun q : ℝ × ℝ ↦ q.1 ^ 2 + q.2 ^ 2)
      ((2 * p.1) • ContinuousLinearMap.fst ℝ ℝ ℝ +
        (2 * p.2) • ContinuousLinearMap.snd ℝ ℝ ℝ) p := by
    simpa [pow_one] using ((hasFDerivAt_fst (𝕜 := ℝ) (p := p)).pow 2).fun_add
      ((hasFDerivAt_snd (𝕜 := ℝ) (p := p)).pow 2)
  refine ((Real.hasDerivAt_sqrt (by positivity : p.1 ^ 2 + p.2 ^ 2 ≠ 0)).comp_hasFDerivAt p
    h1).congr_fderiv ?_
  apply ContinuousLinearMap.ext; rintro ⟨a, b⟩
  have hfst : ContinuousLinearMap.fst ℝ ℝ ℝ (a, b) = a := rfl
  have hsnd : ContinuousLinearMap.snd ℝ ℝ ℝ (a, b) = b := rfl
  simp only [add_apply, smul_apply, hfst, hsnd, smul_eq_mul, meridionalRadius_def]
  field_simp [show Real.sqrt (p.1 ^ 2 + p.2 ^ 2) ≠ 0 from hR.ne']

theorem partialRho_meridionalRadius {p : ℝ × ℝ} (hp : p ∈ meridionalHalfPlane) :
    partialRho meridionalRadius p = p.1 / meridionalRadius p := by
  simpa using partialRho_of_hasFDerivAt (hasFDerivAt_meridionalRadius hp)

theorem partialZ_meridionalRadius {p : ℝ × ℝ} (hp : p ∈ meridionalHalfPlane) :
    partialZ meridionalRadius p = p.2 / meridionalRadius p := by
  simpa using partialZ_of_hasFDerivAt (hasFDerivAt_meridionalRadius hp)

/-- Axisymmetric Laplacian
$\Delta_{\mathrm{ax}} U(\rho, z) = \partial_{\rho\rho} U + \rho^{-1} \partial_\rho U +
\partial_{zz} U$. -/
def axisymmetricLaplacian (U : ℝ × ℝ → ℝ) (p : ℝ × ℝ) : ℝ :=
  partialRho (partialRho U) p + partialRho U p / p.1 + partialZ (partialZ U) p

theorem axisymmetricLaplacian_def (U : ℝ × ℝ → ℝ) (p : ℝ × ℝ) :
    axisymmetricLaplacian U p =
      partialRho (partialRho U) p + partialRho U p / p.1 + partialZ (partialZ U) p := rfl

theorem axisymmetricLaplacian_const (c : ℝ) (p : ℝ × ℝ) :
    axisymmetricLaplacian (fun _ ↦ c) p = 0 := by
  simp [axisymmetricLaplacian_def, partialRho_def, partialZ_def]

theorem axisymmetricLaplacian_neg (U : ℝ × ℝ → ℝ) (p : ℝ × ℝ) :
    axisymmetricLaplacian (-U) p = -axisymmetricLaplacian U p := by
  have hr : partialRho (-U) = -partialRho U := funext fun _ ↦ deriv.neg
  have hz : partialZ (-U) = -partialZ U := funext fun _ ↦ deriv.neg
  rw [axisymmetricLaplacian_def, hr, hz,
    show partialRho (-partialRho U) p = -partialRho (partialRho U) p from deriv.neg,
    show partialZ (-partialZ U) p = -partialZ (partialZ U) p from deriv.neg,
    Pi.neg_apply, axisymmetricLaplacian_def]; ring

theorem axisymmetricLaplacian_smul (c : ℝ) (U : ℝ × ℝ → ℝ) (p : ℝ × ℝ) :
    axisymmetricLaplacian (c • U) p = c * axisymmetricLaplacian U p := by
  have hr : partialRho (c • U) = c • partialRho U := funext fun _ ↦ deriv_const_mul_field c
  have hz : partialZ (c • U) = c • partialZ U := funext fun _ ↦ deriv_const_mul_field c
  rw [axisymmetricLaplacian_def, hr, hz,
    show partialRho (c • partialRho U) p = c * partialRho (partialRho U) p from
      deriv_const_mul_field c,
    show partialZ (c • partialZ U) p = c * partialZ (partialZ U) p from deriv_const_mul_field c,
    Pi.smul_apply, smul_eq_mul, axisymmetricLaplacian_def]; ring

theorem axisymmetricLaplacian_add {U V : ℝ × ℝ → ℝ} {p : ℝ × ℝ}
    (hU : ContDiffAt ℝ 2 U p) (hV : ContDiffAt ℝ 2 V p) :
    axisymmetricLaplacian (U + V) p = axisymmetricLaplacian U p + axisymmetricLaplacian V p := by
  have h1 : partialRho (U + V) =ᶠ[𝓝 p] partialRho U + partialRho V := by
    filter_upwards [hU.eventually (by simp : (2 : ℕ∞ω) ≠ ∞),
      hV.eventually (by simp : (2 : ℕ∞ω) ≠ ∞)] with q hUq hVq
    exact partialRho_add (hUq.differentiableAt (by norm_num)) (hVq.differentiableAt (by norm_num))
  have h2 : partialZ (U + V) =ᶠ[𝓝 p] partialZ U + partialZ V := by
    filter_upwards [hU.eventually (by simp : (2 : ℕ∞ω) ≠ ∞),
      hV.eventually (by simp : (2 : ℕ∞ω) ≠ ∞)] with q hUq hVq
    exact partialZ_add (hUq.differentiableAt (by norm_num)) (hVq.differentiableAt (by norm_num))
  have hrr : partialRho (partialRho (U + V)) p =
      partialRho (partialRho U) p + partialRho (partialRho V) p := by
    have hev : (fun r ↦ partialRho (U + V) (r, p.2)) =ᶠ[𝓝 p.1]
        fun r ↦ partialRho U (r, p.2) + partialRho V (r, p.2) :=
      h1.comp_tendsto (continuousAt_id.prodMk continuousAt_const).tendsto
    rw [partialRho_def, hev.deriv_eq]
    exact ((hasDerivAt_partialRho_slice ((contDiffAt_partialRho hU
      (by norm_num)).differentiableAt one_ne_zero)).fun_add (hasDerivAt_partialRho_slice
      ((contDiffAt_partialRho hV (by norm_num)).differentiableAt one_ne_zero))).deriv
  have hzz : partialZ (partialZ (U + V)) p =
      partialZ (partialZ U) p + partialZ (partialZ V) p := by
    have hev : (fun z ↦ partialZ (U + V) (p.1, z)) =ᶠ[𝓝 p.2]
        fun z ↦ partialZ U (p.1, z) + partialZ V (p.1, z) :=
      h2.comp_tendsto (continuousAt_const.prodMk continuousAt_id).tendsto
    rw [partialZ_def, hev.deriv_eq]
    exact ((hasDerivAt_partialZ_slice ((contDiffAt_partialZ hU
      (by norm_num)).differentiableAt one_ne_zero)).fun_add (hasDerivAt_partialZ_slice
      ((contDiffAt_partialZ hV (by norm_num)).differentiableAt one_ne_zero))).deriv
  rw [axisymmetricLaplacian_def, h1.eq_of_nhds, hrr, hzz, axisymmetricLaplacian_def,
    axisymmetricLaplacian_def]; simp only [Pi.add_apply]; ring

theorem axisymmetricLaplacian_sub {U V : ℝ × ℝ → ℝ} {p : ℝ × ℝ}
    (hU : ContDiffAt ℝ 2 U p) (hV : ContDiffAt ℝ 2 V p) :
    axisymmetricLaplacian (U - V) p = axisymmetricLaplacian U p - axisymmetricLaplacian V p := by
  have hVn : ContDiffAt ℝ 2 (-V) p := hV.neg
  rw [sub_eq_add_neg, axisymmetricLaplacian_add hU hVn, axisymmetricLaplacian_neg, sub_eq_add_neg]

theorem axisymmetricLaplacian_translateZ (U : ℝ × ℝ → ℝ) (z₀ : ℝ) (p : ℝ × ℝ) :
    axisymmetricLaplacian (fun q ↦ U (q.1, q.2 - z₀)) p =
      axisymmetricLaplacian U (p.1, p.2 - z₀) := by
  have hz : partialZ (fun q ↦ U (q.1, q.2 - z₀)) = fun q ↦ partialZ U (q.1, q.2 - z₀) :=
    funext fun q ↦ deriv_comp_sub_const (fun z ↦ U (q.1, z)) z₀ q.2
  have hzz : partialZ (fun q ↦ partialZ U (q.1, q.2 - z₀)) p =
      partialZ (partialZ U) (p.1, p.2 - z₀) :=
    deriv_comp_sub_const (fun z ↦ partialZ U (p.1, z)) z₀ p.2
  rw [axisymmetricLaplacian_def, hz, hzz]; rfl

theorem axisymmetricLaplacian_rescale (U : ℝ × ℝ → ℝ) {a : ℝ} (ha : a ≠ 0) (p : ℝ × ℝ) :
    axisymmetricLaplacian (fun q ↦ U (a * q.1, a * q.2)) p =
      a ^ 2 * axisymmetricLaplacian U (a * p.1, a * p.2) := by
  have hr : partialRho (fun q ↦ U (a * q.1, a * q.2)) =
      fun q ↦ a * partialRho U (a * q.1, a * q.2) :=
    funext fun q ↦ deriv_comp_mul_left a (fun r ↦ U (r, a * q.2)) q.1
  have hz : partialZ (fun q ↦ U (a * q.1, a * q.2)) =
      fun q ↦ a * partialZ U (a * q.1, a * q.2) :=
    funext fun q ↦ deriv_comp_mul_left a (fun z ↦ U (a * q.1, z)) q.2
  have hrr : partialRho (fun q ↦ a * partialRho U (a * q.1, a * q.2)) p =
      a ^ 2 * partialRho (partialRho U) (a * p.1, a * p.2) := by
    rw [partialRho_def, deriv_const_mul_field,
      deriv_comp_mul_left a (fun r ↦ partialRho U (r, a * p.2)) p.1, partialRho_def]; ring
  have hzz : partialZ (fun q ↦ a * partialZ U (a * q.1, a * q.2)) p =
      a ^ 2 * partialZ (partialZ U) (a * p.1, a * p.2) := by
    rw [partialZ_def, deriv_const_mul_field,
      deriv_comp_mul_left a (fun z ↦ partialZ U (a * p.1, z)) p.2, partialZ_def]; ring
  rw [axisymmetricLaplacian_def, hr, hz, hrr, hzz, axisymmetricLaplacian_def]; field_simp [ha]

/-- Predicate asserting that $U : \mathbb{R}^2 \to \mathbb{R}$ is axisymmetric harmonic on $\Omega$,
i.e., $\Delta_{\mathrm{ax}} U(\rho, z) = 0$ for all $(\rho, z) \in \Omega$. -/
def IsAxisymmetricHarmonicOn (U : ℝ × ℝ → ℝ) (Ω : Set (ℝ × ℝ)) : Prop :=
  ∀ p ∈ Ω, axisymmetricLaplacian U p = 0

theorem isAxisymmetricHarmonicOn_def (U : ℝ × ℝ → ℝ) (Ω : Set (ℝ × ℝ)) :
    IsAxisymmetricHarmonicOn U Ω ↔ ∀ p ∈ Ω, axisymmetricLaplacian U p = 0 := Iff.rfl

@[simp, grind =]
theorem isAxisymmetricHarmonicOn_iff (U : ℝ × ℝ → ℝ) (Ω : Set (ℝ × ℝ)) :
    IsAxisymmetricHarmonicOn U Ω ↔ ∀ p ∈ Ω, axisymmetricLaplacian U p = 0 := Iff.rfl

namespace IsAxisymmetricHarmonicOn

theorem mono {U : ℝ × ℝ → ℝ} {Ω₁ Ω₂ : Set (ℝ × ℝ)}
    (h : IsAxisymmetricHarmonicOn U Ω₂) (hsub : Ω₁ ⊆ Ω₂) : IsAxisymmetricHarmonicOn U Ω₁ :=
  fun p hp ↦ h p (hsub hp)

theorem const (c : ℝ) (Ω : Set (ℝ × ℝ)) : IsAxisymmetricHarmonicOn (fun _ ↦ c) Ω :=
  fun p _ ↦ axisymmetricLaplacian_const c p

theorem neg {U : ℝ × ℝ → ℝ} {Ω : Set (ℝ × ℝ)} (hU : IsAxisymmetricHarmonicOn U Ω) :
    IsAxisymmetricHarmonicOn (-U) Ω := fun p hp ↦ by
  rw [axisymmetricLaplacian_neg, hU p hp, neg_zero]

theorem smul {U : ℝ × ℝ → ℝ} {Ω : Set (ℝ × ℝ)} (c : ℝ) (hU : IsAxisymmetricHarmonicOn U Ω) :
    IsAxisymmetricHarmonicOn (c • U) Ω := fun p hp ↦ by
  rw [axisymmetricLaplacian_smul, hU p hp, mul_zero]

theorem add {U V : ℝ × ℝ → ℝ} {Ω : Set (ℝ × ℝ)}
    (hU_cd : ∀ p ∈ Ω, ContDiffAt ℝ 2 U p) (hV_cd : ∀ p ∈ Ω, ContDiffAt ℝ 2 V p)
    (hU : IsAxisymmetricHarmonicOn U Ω) (hV : IsAxisymmetricHarmonicOn V Ω) :
    IsAxisymmetricHarmonicOn (U + V) Ω := fun p hp ↦ by
  rw [axisymmetricLaplacian_add (hU_cd p hp) (hV_cd p hp), hU p hp, hV p hp, add_zero]

theorem sub {U V : ℝ × ℝ → ℝ} {Ω : Set (ℝ × ℝ)}
    (hU_cd : ∀ p ∈ Ω, ContDiffAt ℝ 2 U p) (hV_cd : ∀ p ∈ Ω, ContDiffAt ℝ 2 V p)
    (hU : IsAxisymmetricHarmonicOn U Ω) (hV : IsAxisymmetricHarmonicOn V Ω) :
    IsAxisymmetricHarmonicOn (U - V) Ω := fun p hp ↦ by
  rw [axisymmetricLaplacian_sub (hU_cd p hp) (hV_cd p hp), hU p hp, hV p hp, sub_zero]

theorem sum {ι : Type*} {s : Finset ι} {f : ι → ℝ × ℝ → ℝ} {Ω : Set (ℝ × ℝ)}
    (hcd : ∀ i ∈ s, ∀ p ∈ Ω, ContDiffAt ℝ 2 (f i) p)
    (hf : ∀ i ∈ s, IsAxisymmetricHarmonicOn (f i) Ω) :
    IsAxisymmetricHarmonicOn (fun p ↦ ∑ i ∈ s, f i p) Ω := by
  classical
  induction s using Finset.induction_on with
  | empty => simpa using IsAxisymmetricHarmonicOn.const 0 Ω
  | @insert i s hi ih =>
    have hadd := IsAxisymmetricHarmonicOn.add (hcd i (Finset.mem_insert_self i s))
      (fun p hp ↦ ContDiffAt.sum fun j hj ↦ hcd j (Finset.mem_insert_of_mem hj) p hp)
      (hf i (Finset.mem_insert_self i s))
      (ih (fun j hj ↦ hcd j (Finset.mem_insert_of_mem hj))
        (fun j hj ↦ hf j (Finset.mem_insert_of_mem hj)))
    intro p hp
    rw [show (fun q ↦ ∑ j ∈ insert i s, f j q) = f i + fun q ↦ ∑ j ∈ s, f j q from
      funext fun _ ↦ Finset.sum_insert hi]
    exact hadd p hp

theorem translateZ {U : ℝ × ℝ → ℝ} {Ω : Set (ℝ × ℝ)} (z₀ : ℝ)
    (hU : IsAxisymmetricHarmonicOn U Ω) :
    IsAxisymmetricHarmonicOn (fun q ↦ U (q.1, q.2 - z₀)) {p | (p.1, p.2 - z₀) ∈ Ω} :=
  fun p hp ↦ by rw [axisymmetricLaplacian_translateZ]; exact hU _ hp

theorem rescale {U : ℝ × ℝ → ℝ} {Ω : Set (ℝ × ℝ)} {a : ℝ} (ha : a ≠ 0)
    (hU : IsAxisymmetricHarmonicOn U Ω) :
    IsAxisymmetricHarmonicOn (fun q ↦ U (a * q.1, a * q.2)) {p | (a * p.1, a * p.2) ∈ Ω} :=
  fun p hp ↦ by rw [axisymmetricLaplacian_rescale U ha, hU _ hp, mul_zero]

end IsAxisymmetricHarmonicOn

private def vec3CoordProj (i : Fin 3) : Vec3 →L[ℝ] ℝ :=
  (ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin 3 ↦ ℝ) i).comp
    (WithLp.linearEquiv 2 ℝ (Fin 3 → ℝ)).toContinuousLinearEquiv.toContinuousLinearMap

private lemma vec3CoordProj_apply (i : Fin 3) (x : Vec3) : vec3CoordProj i x = x i := rfl

/-- **3D Laplacian bridge**: off the symmetry axis (`cylRadius x ≠ 0`), if $U$ is $C^2$ at
`cylCoords x`, then the 3D Euclidean Laplacian of $x \mapsto U(\rho(x), z(x))$ equals
`axisymmetricLaplacian U (cylCoords x)`. -/
theorem laplacian_axisymmetricScalarField {U : ℝ × ℝ → ℝ} {x : Vec3}
    (hρ : cylRadius x ≠ 0) (hU : ContDiffAt ℝ 2 U (cylCoords x)) :
    Δ (axisymmetricScalarField U) x = axisymmetricLaplacian U (cylCoords x) := by
  have hf_fd : DifferentiableAt ℝ (fderiv ℝ (axisymmetricScalarField U)) x :=
    ((hU.comp x ((contDiffAt_cylCoords hρ).of_le (by simp))).fderiv_right
      (m := 1) (by norm_num)).differentiableAt one_ne_zero
  let b := EuclideanSpace.basisFun (Fin 3) ℝ
  rw [TauCeti.laplacian_eq_sum_fderiv_fderiv_apply b hf_fd]
  have hUr_diff := (contDiffAt_partialRho hU (by norm_num)).differentiableAt one_ne_zero
  have hUz_diff := (contDiffAt_partialZ hU (by norm_num)).differentiableAt one_ne_zero
  have hcyl_fd : HasFDerivAt cylCoords ((innerSL ℝ (cylBasisRho x)).prod (vec3CoordProj 2)) x :=
    (hasFDerivAt_cylRadius hρ).prodMk (vec3CoordProj 2).hasFDerivAt
  have hcyl_nhds : ∀ᶠ y in 𝓝 x, cylRadius y ≠ 0 ∧ ContDiffAt ℝ 2 U (cylCoords y) :=
    ((contDiffAt_cylRadius hρ).continuousAt.eventually_ne hρ).and
      ((contDiffAt_cylCoords hρ).continuousAt.eventually
        (hU.eventually (by simp : (2 : ℕ∞ω) ≠ ∞)))
  have hcomp_deriv (v : Vec3) :
      fderiv ℝ (fun y ↦ fderiv ℝ (axisymmetricScalarField U) y v) x v =
        (fderiv ℝ (partialRho U) (cylCoords x) (⟪cylBasisRho x, v⟫, v 2)) * ⟪cylBasisRho x, v⟫ +
        partialRho U (cylCoords x) * ((cylRadius x)⁻¹ * ⟪cylBasisPhi x, v⟫ ^ 2) +
        (fderiv ℝ (partialZ U) (cylCoords x) (⟪cylBasisRho x, v⟫, v 2)) * v 2 := by
    let G : Vec3 → ℝ := fun y ↦
      partialRho U (cylCoords y) * ⟪cylBasisRho y, v⟫ + partialZ U (cylCoords y) * v 2
    have hev : (fun y ↦ fderiv ℝ (axisymmetricScalarField U) y v) =ᶠ[𝓝 x] G := by
      refine hcyl_nhds.mono fun y ⟨hyρ, hyU⟩ ↦ ?_; dsimp only
      rw [(hasFDerivAt_axisymmetricScalarField hyρ (hyU.differentiableAt (by norm_num))).fderiv]
      have hz : ⟪cylBasisZ, v⟫ = v 2 := by rw [PiLp.inner_apply, Fin.sum_univ_three]; simp
      simp only [G, innerSL_apply_apply, inner_add_left, inner_smul_left, RCLike.conj_to_real, hz]
    have hGφ : HasFDerivAt (fun y ↦ ⟪cylBasisRho y, v⟫) ((innerSL ℝ v).comp
        ((cylRadius x)⁻¹ • (innerSL ℝ (cylBasisPhi x)).smulRight (cylBasisPhi x))) x := by
      convert (innerSL ℝ v).hasFDerivAt.comp x (hasFDerivAt_cylBasisRho hρ) using 1
      ext y; simp [real_inner_comm]
    have hG := ((hUr_diff.hasFDerivAt.comp x hcyl_fd).fun_mul hGφ).fun_add
      ((hUz_diff.hasFDerivAt.comp x hcyl_fd).fun_mul (hasFDerivAt_const (v 2) x))
    rw [(hG.congr_of_eventuallyEq hev).fderiv]
    simp only [add_apply, smul_apply, ContinuousLinearMap.comp_apply,
      ContinuousLinearMap.prod_apply, innerSL_apply_apply, ContinuousLinearMap.smulRight_apply,
      zero_apply, vec3CoordProj_apply, Function.comp_apply, inner_smul_right, smul_eq_mul, mul_zero]
    rw [real_inner_comm v (cylBasisPhi x), real_inner_comm v (cylBasisRho x)]; ring
  have hf_r (f : ℝ × ℝ → ℝ) (hf : DifferentiableAt ℝ f (cylCoords x)) (u w : ℝ) :
      fderiv ℝ f (cylCoords x) (u, w) =
        u * partialRho f (cylCoords x) + w * partialZ f (cylCoords x) := by
    rw [show (u, w) = u • ((1 : ℝ), (0 : ℝ)) + w • ((0 : ℝ), (1 : ℝ)) by ext <;> simp,
      map_add, map_smul, map_smul, smul_eq_mul, smul_eq_mul,
      ← partialRho_eq_fderiv hf, ← partialZ_eq_fderiv hf]
  have hb_inner (u : Vec3) (i : Fin 3) : ⟪u, b i⟫ = u i := by
    rw [PiLp.inner_apply, Fin.sum_univ_three]
    fin_cases i <;> simp [b, EuclideanSpace.basisFun_apply]
  have hb2 (i : Fin 3) : b i 2 = if i = 2 then 1 else 0 := by
    fin_cases i <;> simp [b, EuclideanSpace.basisFun_apply]
  rw [Fin.sum_univ_three, hcomp_deriv, hcomp_deriv, hcomp_deriv]
  simp only [hb_inner, hb2, Fin.isValue, Fin.reduceEq, ↓reduceIte, cylBasisRho_zero,
    cylBasisRho_one, cylBasisRho_two, cylBasisPhi_zero, cylBasisPhi_one, cylBasisPhi_two,
    hf_r _ hUr_diff, hf_r _ hUz_diff]
  rw [axisymmetricLaplacian_def, cylCoords_apply]; field_simp [hρ]
  linear_combination (partialRho (partialRho U) (cylRadius x, x 2) * cylRadius x +
    partialRho U (cylRadius x, x 2)) * (-cylRadius_sq x)

theorem laplacian_axisymmetricScalarField_on {U : ℝ × ℝ → ℝ} {Ω : Set (ℝ × ℝ)}
    (hΩ : IsOpen Ω) (hΩsub : Ω ⊆ meridionalHalfPlane) (hU : ContDiffOn ℝ 2 U Ω)
    {x : Vec3} (hx : cylCoords x ∈ Ω) :
    Δ (axisymmetricScalarField U) x = axisymmetricLaplacian U (cylCoords x) :=
  laplacian_axisymmetricScalarField ((mem_meridionalHalfPlane_iff _).mp (hΩsub hx)).ne'
    (hU.contDiffAt (hΩ.mem_nhds hx))

theorem axisymmetricLaplacian_eq_zero_of_harmonicAt {U : ℝ × ℝ → ℝ} {Ω : Set (ℝ × ℝ)}
    (hΩ : IsOpen Ω) (hΩsub : Ω ⊆ meridionalHalfPlane) (hU : ContDiffOn ℝ 2 U Ω)
    {x : Vec3} (hx : cylCoords x ∈ Ω) (hh : HarmonicAt (axisymmetricScalarField U) x) :
    axisymmetricLaplacian U (cylCoords x) = 0 := by
  rw [← laplacian_axisymmetricScalarField_on hΩ hΩsub hU hx]; exact hh.2.eq_of_nhds

theorem harmonicAt_axisymmetricScalarField_iff {U : ℝ × ℝ → ℝ} {Ω : Set (ℝ × ℝ)}
    (hΩ : IsOpen Ω) (hΩsub : Ω ⊆ meridionalHalfPlane) (hU : ContDiffOn ℝ 2 U Ω)
    {x : Vec3} (hx : cylCoords x ∈ Ω) :
    HarmonicAt (axisymmetricScalarField U) x ↔
      ∀ᶠ p in 𝓝 (cylCoords x), axisymmetricLaplacian U p = 0 := by
  have hρ : cylRadius x ≠ 0 := ((mem_meridionalHalfPlane_iff _).mp (hΩsub hx)).ne'
  have hcd_x : ContDiffAt ℝ 2 (axisymmetricScalarField U) x :=
    (hU.contDiffAt (hΩ.mem_nhds hx)).comp x ((contDiffAt_cylCoords hρ).of_le (by simp))
  constructor
  · intro hh
    let lift : ℝ × ℝ → Vec3 := fun p ↦
      WithLp.toLp 2 ![p.1 * (x 0 / cylRadius x), p.1 * (x 1 / cylRadius x), p.2]
    have hcont : Continuous lift := (EuclideanSpace.equiv (Fin 3) ℝ).symm.continuous.comp
      (continuous_pi fun i ↦ by fin_cases i <;> dsimp <;> fun_prop)
    have hlift_x : lift (cylCoords x) = x := by
      ext i; fin_cases i <;> simp [lift, cylCoords_apply] <;> field_simp [hρ]
    have hcyl_lift : ∀ p ∈ Ω, cylCoords (lift p) = p := fun p hp ↦ by
      have hp1 : 0 < p.1 := (mem_meridionalHalfPlane_iff p).mp (hΩsub hp)
      have hsq := cylRadius_sq x
      have hrad : (p.1 * (x 0 / cylRadius x)) ^ 2 + (p.1 * (x 1 / cylRadius x)) ^ 2 = p.1 ^ 2 := by
        calc (p.1 * (x 0 / cylRadius x)) ^ 2 + (p.1 * (x 1 / cylRadius x)) ^ 2
            = p.1 ^ 2 * ((x 0 ^ 2 + x 1 ^ 2) / cylRadius x ^ 2) := by ring
          _ = p.1 ^ 2 := by rw [← hsq, div_self (pow_ne_zero 2 hρ), mul_one]
      ext
      · change Real.sqrt ((p.1 * (x 0 / cylRadius x)) ^ 2 +
          (p.1 * (x 1 / cylRadius x)) ^ 2) = p.1
        rw [hrad, Real.sqrt_sq hp1.le]
      · simp [cylCoords_apply, lift]
    have hnhds : Tendsto lift (𝓝 (cylCoords x)) (𝓝 x) := by
      have ht := (hcont.continuousAt (x := cylCoords x)).tendsto; rwa [hlift_x] at ht
    filter_upwards [hΩ.mem_nhds hx, hnhds.eventually hh.2] with p hpΩ hpΔ
    rw [← hcyl_lift p hpΩ,
      ← laplacian_axisymmetricScalarField_on hΩ hΩsub hU (by rwa [hcyl_lift p hpΩ])]
    exact hpΔ
  · intro hax
    refine ⟨hcd_x, ?_⟩
    have hcont : ContinuousAt cylCoords x := (contDiffAt_cylCoords hρ).continuousAt
    filter_upwards [hcont.eventually (hΩ.mem_nhds hx), hcont.eventually hax] with y hyΩ hyax
    change Δ (axisymmetricScalarField U) y = 0
    rw [laplacian_axisymmetricScalarField_on hΩ hΩsub hU hyΩ, hyax]

theorem harmonicAt_axisymmetricScalarField_of_isAxisymmetricHarmonicOn
    {U : ℝ × ℝ → ℝ} {Ω : Set (ℝ × ℝ)}
    (hΩ : IsOpen Ω) (hΩsub : Ω ⊆ meridionalHalfPlane) (hU : ContDiffOn ℝ 2 U Ω)
    (hh : IsAxisymmetricHarmonicOn U Ω) {x : Vec3} (hx : cylCoords x ∈ Ω) :
    HarmonicAt (axisymmetricScalarField U) x :=
  (harmonicAt_axisymmetricScalarField_iff hΩ hΩsub hU hx).mpr
    (Filter.eventually_of_mem (hΩ.mem_nhds hx) hh)

theorem harmonicOnNhd_axisymmetricScalarField_iff {U : ℝ × ℝ → ℝ} {Ω : Set (ℝ × ℝ)}
    (hΩ : IsOpen Ω) (hΩsub : Ω ⊆ meridionalHalfPlane) (hU : ContDiffOn ℝ 2 U Ω) :
    HarmonicOnNhd (axisymmetricScalarField U) (cylCoords ⁻¹' Ω) ↔
      IsAxisymmetricHarmonicOn U Ω := by
  constructor
  · intro hh p hp
    let x : Vec3 := WithLp.toLp 2 ![p.1, 0, p.2]
    have hp1 : 0 < p.1 := (mem_meridionalHalfPlane_iff p).mp (hΩsub hp)
    have hcyl : cylCoords x = p := by
      ext
      · simp [x, cylCoords_apply, cylRadius_def, Real.sqrt_sq hp1.le]
      · simp [x, cylCoords_apply]
    rw [← hcyl]
    exact axisymmetricLaplacian_eq_zero_of_harmonicAt hΩ hΩsub hU
      (show cylCoords x ∈ Ω by rwa [hcyl]) (hh x (show cylCoords x ∈ Ω by rwa [hcyl]))
  · exact fun hh _ hx ↦ harmonicAt_axisymmetricScalarField_of_isAxisymmetricHarmonicOn
      hΩ hΩsub hU hh hx

/-! ### 2. Axisymmetric harmonic conjugate (Stokes stream function) -/

/-- Axisymmetric harmonic conjugate (Stokes stream function) relation on $\Omega$:
$\partial_\rho H = -\rho\,\partial_z U$ and $\partial_z H = \rho\,\partial_\rho U$. -/
def IsAxisymmetricConjugateOn (U H : ℝ × ℝ → ℝ) (Ω : Set (ℝ × ℝ)) : Prop :=
  ∀ p ∈ Ω, partialRho H p = -p.1 * partialZ U p ∧ partialZ H p = p.1 * partialRho U p

theorem isAxisymmetricConjugateOn_def (U H : ℝ × ℝ → ℝ) (Ω : Set (ℝ × ℝ)) :
    IsAxisymmetricConjugateOn U H Ω ↔
      ∀ p ∈ Ω, partialRho H p = -p.1 * partialZ U p ∧ partialZ H p = p.1 * partialRho U p :=
  Iff.rfl

@[simp, grind =]
theorem isAxisymmetricConjugateOn_iff (U H : ℝ × ℝ → ℝ) (Ω : Set (ℝ × ℝ)) :
    IsAxisymmetricConjugateOn U H Ω ↔
      ∀ p ∈ Ω, partialRho H p = -p.1 * partialZ U p ∧ partialZ H p = p.1 * partialRho U p :=
  Iff.rfl

namespace IsAxisymmetricConjugateOn

theorem mono {U H : ℝ × ℝ → ℝ} {Ω₁ Ω₂ : Set (ℝ × ℝ)}
    (h : IsAxisymmetricConjugateOn U H Ω₂) (hsub : Ω₁ ⊆ Ω₂) :
    IsAxisymmetricConjugateOn U H Ω₁ := fun p hp ↦ h p (hsub hp)

theorem neg {U H : ℝ × ℝ → ℝ} {Ω : Set (ℝ × ℝ)} (h : IsAxisymmetricConjugateOn U H Ω) :
    IsAxisymmetricConjugateOn (-U) (-H) Ω := fun p hp ↦ by
  obtain ⟨h1, h2⟩ := h p hp
  have hr (f : ℝ × ℝ → ℝ) : partialRho (-f) p = -partialRho f p := by
    rw [partialRho_def]; exact deriv.neg
  have hz (f : ℝ × ℝ → ℝ) : partialZ (-f) p = -partialZ f p := by
    rw [partialZ_def]; exact deriv.neg
  rw [hr H, hz H, hr U, hz U, h1, h2]; exact ⟨by ring, by ring⟩

theorem smul {U H : ℝ × ℝ → ℝ} {Ω : Set (ℝ × ℝ)} (c : ℝ)
    (h : IsAxisymmetricConjugateOn U H Ω) :
    IsAxisymmetricConjugateOn (c • U) (c • H) Ω := fun p hp ↦ by
  obtain ⟨h1, h2⟩ := h p hp
  simp only [partialRho_def, partialZ_def, Pi.smul_apply, smul_eq_mul, deriv_const_mul_field]
  exact ⟨by rw [← partialRho_def, ← partialZ_def, h1]; ring,
    by rw [← partialZ_def, ← partialRho_def, h2]; ring⟩

theorem add {U₁ U₂ H₁ H₂ : ℝ × ℝ → ℝ} {Ω : Set (ℝ × ℝ)}
    (hU₁ : ∀ p ∈ Ω, DifferentiableAt ℝ U₁ p) (hU₂ : ∀ p ∈ Ω, DifferentiableAt ℝ U₂ p)
    (hH₁ : ∀ p ∈ Ω, DifferentiableAt ℝ H₁ p) (hH₂ : ∀ p ∈ Ω, DifferentiableAt ℝ H₂ p)
    (h₁ : IsAxisymmetricConjugateOn U₁ H₁ Ω) (h₂ : IsAxisymmetricConjugateOn U₂ H₂ Ω) :
    IsAxisymmetricConjugateOn (U₁ + U₂) (H₁ + H₂) Ω := fun p hp ↦ by
  obtain ⟨a1, b1⟩ := h₁ p hp; obtain ⟨a2, b2⟩ := h₂ p hp
  rw [partialRho_add (hH₁ p hp) (hH₂ p hp), partialZ_add (hH₁ p hp) (hH₂ p hp),
    partialZ_add (hU₁ p hp) (hU₂ p hp), partialRho_add (hU₁ p hp) (hU₂ p hp), a1, b1, a2, b2]
  exact ⟨by ring, by ring⟩

theorem sub {U₁ U₂ H₁ H₂ : ℝ × ℝ → ℝ} {Ω : Set (ℝ × ℝ)}
    (hU₁ : ∀ p ∈ Ω, DifferentiableAt ℝ U₁ p) (hU₂ : ∀ p ∈ Ω, DifferentiableAt ℝ U₂ p)
    (hH₁ : ∀ p ∈ Ω, DifferentiableAt ℝ H₁ p) (hH₂ : ∀ p ∈ Ω, DifferentiableAt ℝ H₂ p)
    (h₁ : IsAxisymmetricConjugateOn U₁ H₁ Ω) (h₂ : IsAxisymmetricConjugateOn U₂ H₂ Ω) :
    IsAxisymmetricConjugateOn (U₁ - U₂) (H₁ - H₂) Ω := by
  rw [sub_eq_add_neg, sub_eq_add_neg]
  exact IsAxisymmetricConjugateOn.add hU₁ (fun p hp ↦ (hU₂ p hp).neg)
    hH₁ (fun p hp ↦ (hH₂ p hp).neg) h₁ h₂.neg

theorem sum {ι : Type*} {s : Finset ι} {u h : ι → ℝ × ℝ → ℝ} {Ω : Set (ℝ × ℝ)}
    (hu : ∀ i ∈ s, ∀ p ∈ Ω, DifferentiableAt ℝ (u i) p)
    (hh : ∀ i ∈ s, ∀ p ∈ Ω, DifferentiableAt ℝ (h i) p)
    (hconj : ∀ i ∈ s, IsAxisymmetricConjugateOn (u i) (h i) Ω) :
    IsAxisymmetricConjugateOn (fun p ↦ ∑ i ∈ s, u i p) (fun p ↦ ∑ i ∈ s, h i p) Ω := by
  classical
  induction s using Finset.induction_on with
  | empty => intro p _; simp [partialRho_def, partialZ_def]
  | @insert i s hi ih =>
    have hadd := IsAxisymmetricConjugateOn.add (hu i (Finset.mem_insert_self i s))
      (fun p hp ↦ DifferentiableAt.fun_sum fun j hj ↦ hu j (Finset.mem_insert_of_mem hj) p hp)
      (hh i (Finset.mem_insert_self i s))
      (fun p hp ↦ DifferentiableAt.fun_sum fun j hj ↦ hh j (Finset.mem_insert_of_mem hj) p hp)
      (hconj i (Finset.mem_insert_self i s))
      (ih (fun j hj ↦ hu j (Finset.mem_insert_of_mem hj))
        (fun j hj ↦ hh j (Finset.mem_insert_of_mem hj))
        (fun j hj ↦ hconj j (Finset.mem_insert_of_mem hj)))
    intro p hp
    rw [show (fun q ↦ ∑ j ∈ insert i s, u j q) = u i + fun q ↦ ∑ j ∈ s, u j q from
        funext fun _ ↦ Finset.sum_insert hi,
      show (fun q ↦ ∑ j ∈ insert i s, h j q) = h i + fun q ↦ ∑ j ∈ s, h j q from
        funext fun _ ↦ Finset.sum_insert hi]
    exact hadd p hp

theorem add_const {U H : ℝ × ℝ → ℝ} {Ω : Set (ℝ × ℝ)} (c : ℝ)
    (h : IsAxisymmetricConjugateOn U H Ω) :
    IsAxisymmetricConjugateOn U (fun p ↦ H p + c) Ω := fun p hp ↦ by
  rw [show partialRho (fun p ↦ H p + c) p = partialRho H p by
      rw [partialRho_def, deriv_add_const, partialRho_def],
    show partialZ (fun p ↦ H p + c) p = partialZ H p by
      rw [partialZ_def, deriv_add_const, partialZ_def]]
  exact h p hp

theorem translateZ {U H : ℝ × ℝ → ℝ} {Ω : Set (ℝ × ℝ)} (z₀ : ℝ)
    (h : IsAxisymmetricConjugateOn U H Ω) :
    IsAxisymmetricConjugateOn (fun q ↦ U (q.1, q.2 - z₀)) (fun q ↦ H (q.1, q.2 - z₀))
      {p | (p.1, p.2 - z₀) ∈ Ω} := fun p hp ↦ by
  rw [show partialZ (fun q ↦ H (q.1, q.2 - z₀)) p = partialZ H (p.1, p.2 - z₀) from
      deriv_comp_sub_const (fun z ↦ H (p.1, z)) z₀ p.2,
    show partialZ (fun q ↦ U (q.1, q.2 - z₀)) p = partialZ U (p.1, p.2 - z₀) from
      deriv_comp_sub_const (fun z ↦ U (p.1, z)) z₀ p.2]
  exact h _ hp

end IsAxisymmetricConjugateOn

/-- Compatibility: if $U$ and $H$ are $C^2$ on an open set $\Omega \subseteq \{\rho > 0\}$ and $H$
is an axisymmetric harmonic conjugate of $U$ on $\Omega$, then $U$ is axisymmetric harmonic on
$\Omega$. -/
theorem isAxisymmetricHarmonicOn_of_isAxisymmetricConjugateOn
    {U H : ℝ × ℝ → ℝ} {Ω : Set (ℝ × ℝ)}
    (hΩ : IsOpen Ω) (hΩsub : Ω ⊆ meridionalHalfPlane)
    (hU : ContDiffOn ℝ 2 U Ω) (hH : ContDiffOn ℝ 2 H Ω)
    (hconj : IsAxisymmetricConjugateOn U H Ω) :
    IsAxisymmetricHarmonicOn U Ω := fun p hp ↦ by
  have hp1 : 0 < p.1 := (mem_meridionalHalfPlane_iff p).mp (hΩsub hp)
  have hUp := hU.contDiffAt (hΩ.mem_nhds hp)
  have hHp := hH.contDiffAt (hΩ.mem_nhds hp)
  have hz_rH : partialZ (partialRho H) p = -p.1 * partialZ (partialZ U) p := by
    rw [partialZ_congr_open hΩ (fun q hq ↦ (hconj q hq).1) hp, partialZ_def]
    dsimp only; rw [deriv_const_mul_field]; rfl
  have hr_zH : partialRho (partialZ H) p = partialRho U p + p.1 * partialRho (partialRho U) p := by
    have hUr_diff := (contDiffAt_partialRho hUp (by norm_num)).differentiableAt one_ne_zero
    rw [partialRho_congr_open hΩ (fun q hq ↦ (hconj q hq).2) hp, partialRho_def]
    dsimp only; rw [((hasDerivAt_id' p.1).fun_mul (hasDerivAt_partialRho_slice hUr_diff)).deriv]
    ring
  have hcomm := partialRho_partialZ_comm hHp
  rw [hr_zH, hz_rH] at hcomm
  rw [axisymmetricLaplacian_def]; field_simp [hp1.ne']; linarith

/-- Uniqueness of the axisymmetric harmonic conjugate up to an additive constant on a connected
open subset of the meridional half-plane. -/
theorem eqOn_add_const_of_isAxisymmetricConjugateOn
    {U H₁ H₂ : ℝ × ℝ → ℝ} {Ω : Set (ℝ × ℝ)}
    (hΩ : IsOpen Ω) (hΩconn : IsPreconnected Ω)
    (hH₁ : DifferentiableOn ℝ H₁ Ω) (hH₂ : DifferentiableOn ℝ H₂ Ω)
    (h₁ : IsAxisymmetricConjugateOn U H₁ Ω) (h₂ : IsAxisymmetricConjugateOn U H₂ Ω) :
    ∃ c : ℝ, ∀ p ∈ Ω, H₁ p = H₂ p + c := by
  have hfderiv : ∀ p ∈ Ω, fderiv ℝ (H₁ - H₂) p = 0 := fun p hp ↦ by
    have hd1 := hH₁.differentiableAt (hΩ.mem_nhds hp)
    have hd2 := hH₂.differentiableAt (hΩ.mem_nhds hp)
    have hr : partialRho (H₁ - H₂) p = 0 := by
      have h := ((hasDerivAt_partialRho_slice hd1).fun_sub (hasDerivAt_partialRho_slice hd2)).deriv
      have heq : partialRho H₁ p = partialRho H₂ p := by rw [(h₁ p hp).1, (h₂ p hp).1]
      rw [partialRho_def]; dsimp only [Pi.sub_apply]; linarith
    have hz : partialZ (H₁ - H₂) p = 0 := by
      have h := ((hasDerivAt_partialZ_slice hd1).fun_sub (hasDerivAt_partialZ_slice hd2)).deriv
      have heq : partialZ H₁ p = partialZ H₂ p := by rw [(h₁ p hp).2, (h₂ p hp).2]
      rw [partialZ_def]; dsimp only [Pi.sub_apply]; linarith
    apply ContinuousLinearMap.ext; intro v
    have hv : v = v.1 • ((1 : ℝ), (0 : ℝ)) + v.2 • ((0 : ℝ), (1 : ℝ)) := by ext <;> simp
    rw [hv, map_add, map_smul, map_smul, smul_eq_mul, smul_eq_mul,
      ← partialRho_eq_fderiv (hd1.sub hd2), ← partialZ_eq_fderiv (hd1.sub hd2), hr, hz]; simp
  obtain ⟨c, hc⟩ := hΩ.exists_is_const_of_fderiv_eq_zero hΩconn (hH₁.sub hH₂) hfderiv
  exact ⟨c, fun p hp ↦ by have hcp := hc p hp; simp only [Pi.sub_apply] at hcp; linarith⟩

/-! ### 3. Fundamental axisymmetric harmonic potentials (`log (ρ²)` and `U₀`) -/

/-- Fundamental logarithmic axisymmetric potential $\log(\rho^2)$. -/
def axisymmetricLogPot (p : ℝ × ℝ) : ℝ := Real.log (p.1 ^ 2)

/-- Harmonic conjugate $2 z$ of $\log(\rho^2)$. -/
def axisymmetricLogConj (p : ℝ × ℝ) : ℝ := 2 * p.2

theorem axisymmetricLogPot_def (p : ℝ × ℝ) : axisymmetricLogPot p = Real.log (p.1 ^ 2) := rfl

theorem axisymmetricLogConj_def (p : ℝ × ℝ) : axisymmetricLogConj p = 2 * p.2 := rfl

theorem contDiffOn_axisymmetricLogPot (n : ℕ∞ω) :
    ContDiffOn ℝ n axisymmetricLogPot meridionalHalfPlane := fun p hp ↦
  ((Real.contDiffAt_log.mpr (sq_pos_of_pos ((mem_meridionalHalfPlane_iff p).mp hp)).ne').comp p
    (contDiff_fst.pow 2).contDiffAt).contDiffWithinAt

theorem contDiff_axisymmetricLogConj (n : ℕ∞ω) : ContDiff ℝ n axisymmetricLogConj :=
  contDiff_const.mul contDiff_snd

theorem partialRho_axisymmetricLogPot {p : ℝ × ℝ} (hp : p ∈ meridionalHalfPlane) :
    partialRho axisymmetricLogPot p = 2 / p.1 := by
  have hp1 : 0 < p.1 := (mem_meridionalHalfPlane_iff p).mp hp
  have h1 : HasDerivAt (fun r : ℝ ↦ Real.log (r ^ 2)) ((2 * p.1) / p.1 ^ 2) p.1 := by
    simpa [pow_one, mul_one] using (hasDerivAt_pow 2 p.1).log (sq_pos_of_pos hp1).ne'
  rw [partialRho_def]; dsimp only [axisymmetricLogPot]; rw [h1.deriv]; field_simp [hp1.ne']

theorem partialZ_axisymmetricLogPot (p : ℝ × ℝ) : partialZ axisymmetricLogPot p = 0 := by
  rw [partialZ_def]; exact deriv_const p.2 (Real.log (p.1 ^ 2))

theorem partialRho_partialRho_axisymmetricLogPot {p : ℝ × ℝ} (hp : p ∈ meridionalHalfPlane) :
    partialRho (partialRho axisymmetricLogPot) p = -2 / p.1 ^ 2 := by
  have hp1 : 0 < p.1 := (mem_meridionalHalfPlane_iff p).mp hp
  have hd : HasDerivAt (fun r : ℝ ↦ 2 / r) (-(2 : ℝ) / p.1 ^ 2) p.1 := by
    simpa using (hasDerivAt_const p.1 (2 : ℝ)).fun_div (hasDerivAt_id p.1) hp1.ne'
  rw [partialRho_congr_open isOpen_meridionalHalfPlane
    (fun _ hq ↦ partialRho_axisymmetricLogPot hq) hp, partialRho_def, hd.deriv]

theorem partialZ_partialZ_axisymmetricLogPot (p : ℝ × ℝ) :
    partialZ (partialZ axisymmetricLogPot) p = 0 := by
  rw [show partialZ axisymmetricLogPot = 0 from funext partialZ_axisymmetricLogPot, partialZ_def]
  simp

theorem partialRho_axisymmetricLogConj (p : ℝ × ℝ) : partialRho axisymmetricLogConj p = 0 := by
  rw [partialRho_def]; exact deriv_const p.1 (2 * p.2)

theorem partialZ_axisymmetricLogConj (p : ℝ × ℝ) : partialZ axisymmetricLogConj p = 2 := by
  rw [partialZ_def]; simp [axisymmetricLogConj]

theorem isAxisymmetricHarmonicOn_axisymmetricLogPot :
    IsAxisymmetricHarmonicOn axisymmetricLogPot meridionalHalfPlane := fun p hp ↦ by
  have hp1 : 0 < p.1 := (mem_meridionalHalfPlane_iff p).mp hp
  rw [axisymmetricLaplacian_def, partialRho_partialRho_axisymmetricLogPot hp,
    partialRho_axisymmetricLogPot hp, partialZ_partialZ_axisymmetricLogPot]
  field_simp [hp1.ne']; ring

theorem isAxisymmetricConjugateOn_axisymmetricLogPot :
    IsAxisymmetricConjugateOn axisymmetricLogPot axisymmetricLogConj meridionalHalfPlane :=
  fun p hp ↦ by
    have hp1 : 0 < p.1 := (mem_meridionalHalfPlane_iff p).mp hp
    rw [partialRho_axisymmetricLogConj, partialZ_axisymmetricLogPot,
      partialZ_axisymmetricLogConj, partialRho_axisymmetricLogPot hp]
    exact ⟨by ring, by field_simp [hp1.ne']⟩

/-- Asymptotic Taub-NUT / ALF axisymmetric harmonic potential
$U_0(\rho, z) = 2 R(\rho, z) - 2 z \log\bigl((R(\rho, z) + z)/\rho\bigr)$. -/
def axisymmetricAsympPot (p : ℝ × ℝ) : ℝ :=
  2 * meridionalRadius p - 2 * p.2 * Real.log ((meridionalRadius p + p.2) / p.1)

/-- Harmonic conjugate
$H_0(\rho, z) = z R(\rho, z) + \rho^2 \log\bigl((R(\rho, z) + z)/\rho\bigr)$ of $U_0$. -/
def axisymmetricAsympConj (p : ℝ × ℝ) : ℝ :=
  p.2 * meridionalRadius p + p.1 ^ 2 * Real.log ((meridionalRadius p + p.2) / p.1)

theorem axisymmetricAsympPot_def (p : ℝ × ℝ) :
    axisymmetricAsympPot p =
      2 * meridionalRadius p - 2 * p.2 * Real.log ((meridionalRadius p + p.2) / p.1) := rfl

theorem axisymmetricAsympConj_def (p : ℝ × ℝ) :
    axisymmetricAsympConj p =
      p.2 * meridionalRadius p + p.1 ^ 2 * Real.log ((meridionalRadius p + p.2) / p.1) := rfl

private lemma meridionalRadius_add_mul_sub (p : ℝ × ℝ) :
    (meridionalRadius p + p.2) * (meridionalRadius p - p.2) = p.1 ^ 2 := by
  nlinarith [meridionalRadius_sq p]

/-- Equivalent form
$U_0(\rho, z) = 2 R(\rho, z) + z \log\bigl((R(\rho, z) - z)/(R(\rho, z) + z)\bigr)$ on
`meridionalHalfPlane`. -/
theorem axisymmetricAsympPot_eq_log_ratio {p : ℝ × ℝ} (hp : p ∈ meridionalHalfPlane) :
    axisymmetricAsympPot p =
      2 * meridionalRadius p +
        p.2 * Real.log ((meridionalRadius p - p.2) / (meridionalRadius p + p.2)) := by
  have hp1 : 0 < p.1 := (mem_meridionalHalfPlane_iff p).mp hp
  have hadd : 0 < meridionalRadius p + p.2 := meridionalRadius_add_snd_pos hp
  have hrat : (meridionalRadius p - p.2) / (meridionalRadius p + p.2) =
      ((meridionalRadius p + p.2) / p.1)⁻¹ ^ 2 := by
    field_simp [hp1.ne', hadd.ne']; linarith [meridionalRadius_add_mul_sub p]
  rw [axisymmetricAsympPot_def, hrat, Real.log_pow, Real.log_inv]; ring

private lemma contDiffAt_log_radius_add_div {n : ℕ∞ω} {p : ℝ × ℝ} (hp : p ∈ meridionalHalfPlane) :
    ContDiffAt ℝ n (fun q : ℝ × ℝ ↦ Real.log ((meridionalRadius q + q.2) / q.1)) p := by
  have hp1 : 0 < p.1 := (mem_meridionalHalfPlane_iff p).mp hp
  exact (Real.contDiffAt_log.mpr (div_pos (meridionalRadius_add_snd_pos hp) hp1).ne').comp p
    (((contDiffAt_meridionalRadius hp).add contDiffAt_snd).div contDiffAt_fst hp1.ne')

theorem contDiffOn_axisymmetricAsympPot (n : ℕ∞ω) :
    ContDiffOn ℝ n axisymmetricAsympPot meridionalHalfPlane := fun p hp ↦
  ((contDiffAt_const.mul (contDiffAt_meridionalRadius (p := p) hp)).sub
    ((contDiffAt_const.mul contDiffAt_snd).mul (contDiffAt_log_radius_add_div hp))).contDiffWithinAt

theorem contDiffOn_axisymmetricAsympConj (n : ℕ∞ω) :
    ContDiffOn ℝ n axisymmetricAsympConj meridionalHalfPlane := fun p hp ↦
  ((contDiffAt_snd.mul (contDiffAt_meridionalRadius (p := p) hp)).add
    ((contDiffAt_fst.pow 2).mul (contDiffAt_log_radius_add_div hp))).contDiffWithinAt

private lemma hasFDerivAt_log_radius_add_div {p : ℝ × ℝ} (hp : p ∈ meridionalHalfPlane) :
    HasFDerivAt (fun q : ℝ × ℝ ↦ Real.log ((meridionalRadius q + q.2) / q.1))
      ((-p.2 / (p.1 * meridionalRadius p)) • ContinuousLinearMap.fst ℝ ℝ ℝ +
        (1 / meridionalRadius p) • ContinuousLinearMap.snd ℝ ℝ ℝ) p := by
  have hp1 : 0 < p.1 := (mem_meridionalHalfPlane_iff p).mp hp
  have hR : 0 < meridionalRadius p := meridionalRadius_pos hp
  have hadd : 0 < meridionalRadius p + p.2 := meridionalRadius_add_snd_pos hp
  have hnum : HasFDerivAt (fun q : ℝ × ℝ ↦ meridionalRadius q + q.2)
      ((p.1 / meridionalRadius p) • ContinuousLinearMap.fst ℝ ℝ ℝ +
        (p.2 / meridionalRadius p) • ContinuousLinearMap.snd ℝ ℝ ℝ +
        ContinuousLinearMap.snd ℝ ℝ ℝ) p :=
    (hasFDerivAt_meridionalRadius hp).fun_add (hasFDerivAt_snd (𝕜 := ℝ) (p := p))
  have hlog1 := (Real.hasDerivAt_log hadd.ne').comp_hasFDerivAt p hnum
  have hlog2 := (Real.hasDerivAt_log hp1.ne').comp_hasFDerivAt p (hasFDerivAt_fst (𝕜 := ℝ) (p := p))
  have hev : (fun q : ℝ × ℝ ↦ Real.log ((meridionalRadius q + q.2) / q.1)) =ᶠ[𝓝 p]
      fun q ↦ Real.log (meridionalRadius q + q.2) - Real.log q.1 :=
    Filter.eventually_of_mem (isOpen_meridionalHalfPlane.mem_nhds hp) fun q hq ↦
      Real.log_div (meridionalRadius_add_snd_pos hq).ne' ((mem_meridionalHalfPlane_iff q).mp hq).ne'
  refine ((hlog1.fun_sub hlog2).congr_of_eventuallyEq hev).congr_fderiv ?_
  apply ContinuousLinearMap.ext; rintro ⟨a, b⟩
  have hfst : ContinuousLinearMap.fst ℝ ℝ ℝ (a, b) = a := rfl
  have hsnd : ContinuousLinearMap.snd ℝ ℝ ℝ (a, b) = b := rfl
  simp only [add_apply, sub_apply, smul_apply, hfst, hsnd, smul_eq_mul]
  field_simp [hp1.ne', hR.ne', hadd.ne']; ring_nf; rw [meridionalRadius_sq p]; ring

private lemma hasFDerivAt_axisymmetricAsympPot {p : ℝ × ℝ} (hp : p ∈ meridionalHalfPlane) :
    HasFDerivAt axisymmetricAsympPot
      ((2 * meridionalRadius p / p.1) • ContinuousLinearMap.fst ℝ ℝ ℝ +
        (-2 * Real.log ((meridionalRadius p + p.2) / p.1)) • ContinuousLinearMap.snd ℝ ℝ ℝ) p := by
  have hp1 : 0 < p.1 := (mem_meridionalHalfPlane_iff p).mp hp
  have hR : 0 < meridionalRadius p := meridionalRadius_pos hp
  have hfd := ((hasFDerivAt_meridionalRadius hp).const_mul 2).fun_sub
    ((((hasFDerivAt_snd (𝕜 := ℝ) (p := p)).const_mul 2).fun_mul
      (hasFDerivAt_log_radius_add_div hp)))
  refine hfd.congr_fderiv ?_
  apply ContinuousLinearMap.ext; rintro ⟨a, b⟩
  have hfst : ContinuousLinearMap.fst ℝ ℝ ℝ (a, b) = a := rfl
  have hsnd : ContinuousLinearMap.snd ℝ ℝ ℝ (a, b) = b := rfl
  simp only [add_apply, sub_apply, smul_apply, hfst, hsnd, smul_eq_mul]
  field_simp [hp1.ne', hR.ne']; ring_nf; rw [meridionalRadius_sq p]; ring

theorem partialRho_axisymmetricAsympPot {p : ℝ × ℝ} (hp : p ∈ meridionalHalfPlane) :
    partialRho axisymmetricAsympPot p = 2 * meridionalRadius p / p.1 := by
  simpa using partialRho_of_hasFDerivAt (hasFDerivAt_axisymmetricAsympPot hp)

theorem partialZ_axisymmetricAsympPot {p : ℝ × ℝ} (hp : p ∈ meridionalHalfPlane) :
    partialZ axisymmetricAsympPot p = -2 * Real.log ((meridionalRadius p + p.2) / p.1) := by
  simpa using partialZ_of_hasFDerivAt (hasFDerivAt_axisymmetricAsympPot hp)

theorem partialZ_partialRho_axisymmetricAsympPot {p : ℝ × ℝ} (hp : p ∈ meridionalHalfPlane) :
    partialZ (partialRho axisymmetricAsympPot) p = 2 * p.2 / (p.1 * meridionalRadius p) := by
  have hp1 : 0 < p.1 := (mem_meridionalHalfPlane_iff p).mp hp
  have hR : 0 < meridionalRadius p := meridionalRadius_pos hp
  have hzR : HasDerivAt (fun z ↦ meridionalRadius (p.1, z)) (p.2 / meridionalRadius p) p.2 := by
    simpa [Function.comp_def] using ((hasFDerivAt_meridionalRadius hp).comp p.2
      (hasFDerivAt_prodMk_right (𝕜 := ℝ) p.1 p.2)).hasDerivAt
  rw [partialZ_congr_open isOpen_meridionalHalfPlane
    (fun _ hq ↦ partialRho_axisymmetricAsympPot hq) hp, partialZ_def]
  dsimp only; rw [((hzR.const_mul 2).div_const p.1).deriv]; field_simp [hp1.ne', hR.ne']

theorem partialRho_partialZ_axisymmetricAsympPot {p : ℝ × ℝ} (hp : p ∈ meridionalHalfPlane) :
    partialRho (partialZ axisymmetricAsympPot) p = 2 * p.2 / (p.1 * meridionalRadius p) := by
  have hdL : HasDerivAt (fun r ↦ Real.log ((meridionalRadius (r, p.2) + p.2) / r))
      (-p.2 / (p.1 * meridionalRadius p)) p.1 := by
    simpa [Function.comp_def] using ((hasFDerivAt_log_radius_add_div hp).comp p.1
      (hasFDerivAt_prodMk_left (𝕜 := ℝ) p.1 p.2)).hasDerivAt
  rw [partialRho_congr_open isOpen_meridionalHalfPlane
    (fun _ hq ↦ partialZ_axisymmetricAsympPot hq) hp, partialRho_def]
  dsimp only; rw [(hdL.const_mul (-2 : ℝ)).deriv]; ring

theorem partialZ_partialZ_axisymmetricAsympPot {p : ℝ × ℝ} (hp : p ∈ meridionalHalfPlane) :
    partialZ (partialZ axisymmetricAsympPot) p = -2 / meridionalRadius p := by
  have hdL : HasDerivAt (fun z ↦ Real.log ((meridionalRadius (p.1, z) + z) / p.1))
      (1 / meridionalRadius p) p.2 := by
    simpa [Function.comp_def] using ((hasFDerivAt_log_radius_add_div hp).comp p.2
      (hasFDerivAt_prodMk_right (𝕜 := ℝ) p.1 p.2)).hasDerivAt
  rw [partialZ_congr_open isOpen_meridionalHalfPlane
    (fun _ hq ↦ partialZ_axisymmetricAsympPot hq) hp, partialZ_def]
  dsimp only; rw [(hdL.const_mul (-2 : ℝ)).deriv]; ring

theorem partialRho_partialRho_axisymmetricAsympPot {p : ℝ × ℝ} (hp : p ∈ meridionalHalfPlane) :
    partialRho (partialRho axisymmetricAsympPot) p =
      -2 * p.2 ^ 2 / (p.1 ^ 2 * meridionalRadius p) := by
  have hp1 : 0 < p.1 := (mem_meridionalHalfPlane_iff p).mp hp
  have hR : 0 < meridionalRadius p := meridionalRadius_pos hp
  have hrR : HasDerivAt (fun r ↦ meridionalRadius (r, p.2)) (p.1 / meridionalRadius p) p.1 := by
    simpa [Function.comp_def] using ((hasFDerivAt_meridionalRadius hp).comp p.1
      (hasFDerivAt_prodMk_left (𝕜 := ℝ) p.1 p.2)).hasDerivAt
  rw [partialRho_congr_open isOpen_meridionalHalfPlane
    (fun _ hq ↦ partialRho_axisymmetricAsympPot hq) hp, partialRho_def]
  dsimp only; rw [((hrR.const_mul 2).fun_div (hasDerivAt_id' p.1) hp1.ne').deriv]
  field_simp [hp1.ne', hR.ne']; linarith [meridionalRadius_sq p]

theorem isAxisymmetricHarmonicOn_axisymmetricAsympPot :
    IsAxisymmetricHarmonicOn axisymmetricAsympPot meridionalHalfPlane := fun p hp ↦ by
  have hp1 : 0 < p.1 := (mem_meridionalHalfPlane_iff p).mp hp
  have hR : 0 < meridionalRadius p := meridionalRadius_pos hp
  rw [axisymmetricLaplacian_def, partialRho_partialRho_axisymmetricAsympPot hp,
    partialRho_axisymmetricAsympPot hp, partialZ_partialZ_axisymmetricAsympPot hp]
  field_simp [hp1.ne', hR.ne']; linarith [meridionalRadius_sq p]

private lemma hasFDerivAt_axisymmetricAsympConj {p : ℝ × ℝ} (hp : p ∈ meridionalHalfPlane) :
    HasFDerivAt axisymmetricAsympConj
      ((2 * p.1 * Real.log ((meridionalRadius p + p.2) / p.1)) • ContinuousLinearMap.fst ℝ ℝ ℝ +
        (2 * meridionalRadius p) • ContinuousLinearMap.snd ℝ ℝ ℝ) p := by
  have hp1 : 0 < p.1 := (mem_meridionalHalfPlane_iff p).mp hp
  have hR : 0 < meridionalRadius p := meridionalRadius_pos hp
  have hsq_fst : HasFDerivAt (fun q : ℝ × ℝ ↦ q.1 ^ 2)
      ((2 * p.1) • ContinuousLinearMap.fst ℝ ℝ ℝ) p := by
    simpa [pow_one, mul_comm] using (hasFDerivAt_fst (𝕜 := ℝ) (p := p)).pow 2
  have hfd := ((hasFDerivAt_snd (𝕜 := ℝ) (p := p)).fun_mul
    (hasFDerivAt_meridionalRadius hp)).fun_add (hsq_fst.fun_mul (hasFDerivAt_log_radius_add_div hp))
  refine hfd.congr_fderiv ?_
  apply ContinuousLinearMap.ext; rintro ⟨a, b⟩
  have hfst : ContinuousLinearMap.fst ℝ ℝ ℝ (a, b) = a := rfl
  have hsnd : ContinuousLinearMap.snd ℝ ℝ ℝ (a, b) = b := rfl
  simp only [add_apply, smul_apply, hfst, hsnd, smul_eq_mul]
  field_simp [hp1.ne', hR.ne']; ring_nf; rw [meridionalRadius_sq p]; ring

theorem partialRho_axisymmetricAsympConj {p : ℝ × ℝ} (hp : p ∈ meridionalHalfPlane) :
    partialRho axisymmetricAsympConj p = 2 * p.1 * Real.log ((meridionalRadius p + p.2) / p.1) := by
  simpa using partialRho_of_hasFDerivAt (hasFDerivAt_axisymmetricAsympConj hp)

theorem partialZ_axisymmetricAsympConj {p : ℝ × ℝ} (hp : p ∈ meridionalHalfPlane) :
    partialZ axisymmetricAsympConj p = 2 * meridionalRadius p := by
  simpa using partialZ_of_hasFDerivAt (hasFDerivAt_axisymmetricAsympConj hp)

theorem isAxisymmetricConjugateOn_axisymmetricAsympPot :
    IsAxisymmetricConjugateOn axisymmetricAsympPot axisymmetricAsympConj meridionalHalfPlane :=
  fun p hp ↦ by
    have hp1 : 0 < p.1 := (mem_meridionalHalfPlane_iff p).mp hp
    rw [partialRho_axisymmetricAsympConj hp, partialZ_axisymmetricAsympPot hp,
      partialZ_axisymmetricAsympConj hp, partialRho_axisymmetricAsympPot hp]
    exact ⟨by ring, by field_simp [hp1.ne']⟩

private lemma tendsto_meridionalRadius_nhdsGT (z : ℝ) :
    Tendsto (fun ρ ↦ meridionalRadius (ρ, z)) (𝓝[>] 0) (𝓝 |z|) := by
  have hcont : Continuous (fun ρ : ℝ ↦ meridionalRadius (ρ, z)) :=
    continuous_meridionalRadius.comp (continuous_id.prodMk continuous_const)
  simpa [meridionalRadius_def, Real.sqrt_sq_eq_abs] using
    (hcont.continuousWithinAt (x := (0 : ℝ)) (s := Ioi 0)).tendsto

private lemma tendsto_log_meridionalRadius_sub {z : ℝ} (hz : z < 0) :
    Tendsto (fun ρ ↦ Real.log (meridionalRadius (ρ, z) - z)) (𝓝[>] 0) (𝓝 (Real.log (-2 * z))) :=
  (Real.continuousAt_log (by linarith : -2 * z ≠ 0)).tendsto.comp <| by
    simpa [show |z| - z = -2 * z by rw [abs_of_neg hz]; ring] using
      (tendsto_meridionalRadius_nhdsGT z).sub (tendsto_const_nhds (x := z))

private lemma tendsto_log_meridionalRadius_add {z : ℝ} (hz : 0 < z) :
    Tendsto (fun ρ ↦ Real.log (meridionalRadius (ρ, z) + z)) (𝓝[>] 0) (𝓝 (Real.log (2 * z))) :=
  (Real.continuousAt_log (by linarith : 2 * z ≠ 0)).tendsto.comp <| by
    simpa [show |z| + z = 2 * z by rw [abs_of_pos hz]; ring] using
      (tendsto_meridionalRadius_nhdsGT z).add (tendsto_const_nhds (x := z))

/-- Exact boundary limit as $\rho \to 0^+$:
$\lim_{\rho \to 0^+} \frac{U_0(\rho, z)}{\log(\rho^2)} = |z|$ for all $z \in \mathbb{R}$. -/
theorem tendsto_axisymmetricAsympPot_div_log_sq (z : ℝ) :
    Tendsto (fun ρ ↦ axisymmetricAsympPot (ρ, z) / Real.log (ρ ^ 2)) (𝓝[>] 0) (𝓝 |z|) := by
  have hR := tendsto_meridionalRadius_nhdsGT z
  have hlog_inv : Tendsto (fun ρ : ℝ ↦ (Real.log ρ)⁻¹) (𝓝[>] 0) (𝓝 0) :=
    tendsto_inv_atBot_zero.comp Real.tendsto_log_nhdsGT_zero
  rcases lt_trichotomy z 0 with hz | rfl | hz
  · have hev : (fun ρ ↦ axisymmetricAsympPot (ρ, z) / Real.log (ρ ^ 2)) =ᶠ[𝓝[>] 0] fun ρ ↦
        (meridionalRadius (ρ, z) + z * Real.log (meridionalRadius (ρ, z) - z)) *
          (Real.log ρ)⁻¹ - z := by
      filter_upwards [Ioo_mem_nhdsGT zero_lt_one] with ρ hρ
      have hs := meridionalRadius_sub_snd_pos (p := (ρ, z)) hρ.1
      have heq : (meridionalRadius (ρ, z) + z) / ρ = ρ / (meridionalRadius (ρ, z) - z) := by
        field_simp [hρ.1.ne', hs.ne']; exact meridionalRadius_add_mul_sub (ρ, z)
      rw [axisymmetricAsympPot_def, Real.log_pow, heq, Real.log_div hρ.1.ne' hs.ne']
      field_simp [(Real.log_neg hρ.1 hρ.2).ne]; ring
    rw [tendsto_congr' hev, abs_of_neg hz]; simpa using ((hR.add (tendsto_const_nhds.mul
      (tendsto_log_meridionalRadius_sub hz))).mul hlog_inv).sub_const z
  · have hev : (fun ρ ↦ axisymmetricAsympPot (ρ, 0) / Real.log (ρ ^ 2)) =ᶠ[𝓝[>] 0]
        fun ρ ↦ ρ * (Real.log ρ)⁻¹ := by
      filter_upwards [Ioo_mem_nhdsGT zero_lt_one] with ρ hρ
      rw [axisymmetricAsympPot_def, show meridionalRadius (ρ, 0) = ρ by
          simp [meridionalRadius_def, Real.sqrt_sq hρ.1.le], Real.log_pow]
      field_simp [(Real.log_neg hρ.1 hρ.2).ne]; ring
    rw [tendsto_congr' hev, abs_zero]; simpa using continuousWithinAt_id.tendsto.mul hlog_inv
  · have hev : (fun ρ ↦ axisymmetricAsympPot (ρ, z) / Real.log (ρ ^ 2)) =ᶠ[𝓝[>] 0] fun ρ ↦
        (meridionalRadius (ρ, z) - z * Real.log (meridionalRadius (ρ, z) + z)) *
          (Real.log ρ)⁻¹ + z := by
      filter_upwards [Ioo_mem_nhdsGT zero_lt_one] with ρ hρ
      rw [axisymmetricAsympPot_def, Real.log_pow,
        Real.log_div (meridionalRadius_add_snd_pos (p := (ρ, z)) hρ.1).ne' hρ.1.ne']
      field_simp [(Real.log_neg hρ.1 hρ.2).ne]; ring
    rw [tendsto_congr' hev, abs_of_pos hz]; simpa using ((hR.sub (tendsto_const_nhds.mul
      (tendsto_log_meridionalRadius_add hz))).mul hlog_inv).add_const z

/-- Exact boundary limit as $\rho \to 0^+$:
$\lim_{\rho \to 0^+} H_0(\rho, z) = z |z|$ for all $z \in \mathbb{R}$. -/
theorem tendsto_axisymmetricAsympConj (z : ℝ) :
    Tendsto (fun ρ ↦ axisymmetricAsympConj (ρ, z)) (𝓝[>] 0) (𝓝 (z * |z|)) := by
  have hR := tendsto_meridionalRadius_nhdsGT z
  have hmul : Tendsto (fun ρ : ℝ ↦ ρ * Real.log ρ) (𝓝[>] 0) (𝓝 0) := by
    simpa [mul_comm, Real.rpow_one] using tendsto_log_mul_rpow_nhdsGT_zero zero_lt_one
  have hsq_log : Tendsto (fun ρ : ℝ ↦ ρ ^ 2 * Real.log ρ) (𝓝[>] 0) (𝓝 0) := by
    rw [show (fun ρ : ℝ ↦ ρ ^ 2 * Real.log ρ) = fun ρ ↦ ρ * (ρ * Real.log ρ) from
      funext fun _ ↦ by ring]
    simpa using continuousWithinAt_id.tendsto.mul hmul
  have hlog_term : Tendsto (fun ρ ↦ ρ ^ 2 * Real.log ((meridionalRadius (ρ, z) + z) / ρ))
      (𝓝[>] 0) (𝓝 0) := by
    rcases lt_trichotomy z 0 with hz | rfl | hz
    · have hev : (fun ρ ↦ ρ ^ 2 * Real.log ((meridionalRadius (ρ, z) + z) / ρ)) =ᶠ[𝓝[>] 0]
          fun ρ ↦ ρ ^ 2 * Real.log ρ - ρ ^ 2 * Real.log (meridionalRadius (ρ, z) - z) := by
        filter_upwards [self_mem_nhdsWithin] with ρ (hρ : 0 < ρ)
        have hs := meridionalRadius_sub_snd_pos (p := (ρ, z)) hρ
        have heq : (meridionalRadius (ρ, z) + z) / ρ = ρ / (meridionalRadius (ρ, z) - z) := by
          field_simp [hρ.ne', hs.ne']; exact meridionalRadius_add_mul_sub (ρ, z)
        rw [heq, Real.log_div hρ.ne' hs.ne']; ring
      rw [tendsto_congr' hev]; simpa using hsq_log.sub
        ((continuousWithinAt_id.pow 2).tendsto.mul (tendsto_log_meridionalRadius_sub hz))
    · have hev : (fun ρ ↦ ρ ^ 2 * Real.log ((meridionalRadius (ρ, 0) + 0) / ρ)) =ᶠ[𝓝[>] 0]
          fun _ ↦ (0 : ℝ) := by
        filter_upwards [self_mem_nhdsWithin] with ρ (hρ : 0 < ρ)
        rw [show meridionalRadius (ρ, 0) = ρ by
          simp [meridionalRadius_def, Real.sqrt_sq hρ.le], add_zero, div_self hρ.ne',
          Real.log_one, mul_zero]
      rw [tendsto_congr' hev]; exact tendsto_const_nhds
    · have hev : (fun ρ ↦ ρ ^ 2 * Real.log ((meridionalRadius (ρ, z) + z) / ρ)) =ᶠ[𝓝[>] 0]
          fun ρ ↦ ρ ^ 2 * Real.log (meridionalRadius (ρ, z) + z) - ρ ^ 2 * Real.log ρ := by
        filter_upwards [self_mem_nhdsWithin] with ρ (hρ : 0 < ρ)
        rw [Real.log_div (meridionalRadius_add_snd_pos (p := (ρ, z)) hρ).ne' hρ.ne']; ring
      rw [tendsto_congr' hev]; simpa using ((continuousWithinAt_id.pow 2).tendsto.mul
        (tendsto_log_meridionalRadius_add hz)).sub hsq_log
  simpa [axisymmetricAsympConj_def] using (tendsto_const_nhds.mul hR).add hlog_term

/-! ### 4. Half-plane maximum principles for `U`, `U_ρ`, and `U_{zz}` -/

private lemma axisymmetricElliptic_neg_of_boundary {w c : ℝ × ℝ → ℝ}
    (hw_cd : ContDiffOn ℝ 2 w meridionalHalfPlane)
    (hc_nonneg : ∀ p ∈ meridionalHalfPlane, 0 ≤ c p)
    (hc_le : ∀ p ∈ meridionalHalfPlane, c p * p.1 ^ 2 < 4)
    (hw_sub : ∀ p ∈ meridionalHalfPlane, 0 ≤ axisymmetricLaplacian w p - c p * w p)
    (hbdry : ∃ ε > 0, ∃ R > 0, ∀ p ∈ meridionalHalfPlane,
      (p.1 ≤ ε ∨ R ≤ meridionalRadius p) → w p < 0) :
    ∀ p ∈ meridionalHalfPlane, w p < 0 := by
  obtain ⟨ε, hε, R, hR, hbdry⟩ := hbdry
  intro p₀ hp₀; by_contra hnot; push Not at hnot
  have hp₀_int : ε < p₀.1 ∧ meridionalRadius p₀ < R := by
    by_contra h; rw [not_and_or, not_lt, not_lt] at h; exact (hbdry p₀ hp₀ h).not_ge hnot
  let K : Set (ℝ × ℝ) := {p | ε ≤ p.1 ∧ meridionalRadius p ≤ R}
  have hK_sub : K ⊆ meridionalHalfPlane :=
    fun p hp ↦ (mem_meridionalHalfPlane_iff p).mpr (hε.trans_le hp.1)
  have hK_box : K ⊆ Icc ε R ×ˢ Icc (-R) R := fun p hp ↦ by
    have hsq : p.1 ^ 2 + p.2 ^ 2 ≤ R ^ 2 := by
      rw [← meridionalRadius_sq p]; exact pow_le_pow_left₀ (meridionalRadius_nonneg p) hp.2 2
    have h2 : |p.2| ≤ R := by
      have : |p.2| ^ 2 ≤ R ^ 2 := by rw [sq_abs]; nlinarith [sq_nonneg p.1]
      nlinarith [abs_nonneg p.2, hR]
    exact ⟨⟨hp.1, by nlinarith [sq_nonneg p.2, hR]⟩, abs_le.mp h2⟩
  have hK_closed : IsClosed K := (isClosed_le continuous_const continuous_fst).inter
    (isClosed_le continuous_meridionalRadius continuous_const)
  have hK_compact : IsCompact K :=
    (isCompact_Icc.prod isCompact_Icc).of_isClosed_subset hK_closed hK_box
  let B : Set (ℝ × ℝ) := K ∩ ({p | p.1 = ε} ∪ {p | meridionalRadius p = R})
  have hB_closed : IsClosed B := hK_closed.inter
    ((isClosed_eq continuous_fst continuous_const).union
      (isClosed_eq continuous_meridionalRadius continuous_const))
  have hp₀_R : ε < R := by
    have : p₀.1 ^ 2 ≤ meridionalRadius p₀ ^ 2 := by
      rw [meridionalRadius_sq]; linarith [sq_nonneg p₀.2]
    have : p₀.1 ≤ meridionalRadius p₀ := by nlinarith [hp₀_int.1, meridionalRadius_nonneg p₀]
    linarith [hp₀_int.1, hp₀_int.2]
  have hB_ne : B.Nonempty := ⟨(ε, 0), ⟨le_rfl, by
    simpa [meridionalRadius_def, Real.sqrt_sq hε.le] using hp₀_R.le⟩, Or.inl rfl⟩
  have hw_contK : ContinuousOn w K := hw_cd.continuousOn.mono hK_sub
  obtain ⟨pB, hpB_mem, hpB_max⟩ :=
    (hK_compact.of_isClosed_subset hB_closed inter_subset_left).exists_isMaxOn hB_ne
      (hw_contK.mono inter_subset_left)
  have hw_pB_neg : w pB < 0 := hbdry pB (hK_sub hpB_mem.1)
    (hpB_mem.2.elim (fun h ↦ Or.inl h.le) (fun h ↦ Or.inr h.ge))
  let δ : ℝ := (-w pB) / (2 * R ^ 2 + 1)
  have hδ_pos : 0 < δ := div_pos (neg_pos.mpr hw_pB_neg) (by positivity)
  have hδR : w pB + δ * R ^ 2 < 0 := by
    have : δ * R ^ 2 < (-w pB) / 2 := by
      rw [div_mul_eq_mul_div, div_lt_div_iff₀ (by positivity) (by positivity)]
      nlinarith [neg_pos.mpr hw_pB_neg, sq_nonneg R]
    linarith
  let g : ℝ × ℝ → ℝ := fun p ↦ w p + δ * p.1 ^ 2
  have hp₀_K : p₀ ∈ K := ⟨hp₀_int.1.le, hp₀_int.2.le⟩
  obtain ⟨q, hqK, hqmax⟩ := hK_compact.exists_isMaxOn ⟨p₀, hp₀_K⟩
    (hw_contK.add (continuousOn_const.mul (continuous_fst.pow 2).continuousOn))
  have hgq : 0 < g q := by
    have : 0 < δ * p₀.1 ^ 2 := mul_pos hδ_pos
      (sq_pos_of_pos ((mem_meridionalHalfPlane_iff p₀).mp hp₀))
    exact (by dsimp only [g]; linarith : 0 < g p₀).trans_le (hqmax hp₀_K)
  have hq_not_B : q ∉ B := fun hqB ↦ by
    have hsq : q.1 ^ 2 ≤ R ^ 2 := pow_le_pow_left₀ (hε.trans_le hqK.1).le (hK_box hqK).1.2 2
    have hwq : w q ≤ w pB := hpB_max hqB
    dsimp only [g] at hgq; nlinarith [hδ_pos]
  have hq_int : ε < q.1 ∧ meridionalRadius q < R :=
    ⟨lt_of_le_of_ne hqK.1 fun h ↦ hq_not_B ⟨hqK, Or.inl h.symm⟩,
     lt_of_le_of_ne hqK.2 fun h ↦ hq_not_B ⟨hqK, Or.inr h⟩⟩
  have hq_locMax : IsLocalMax g q := Filter.eventually_of_mem
    (((isOpen_lt continuous_const continuous_fst).inter
      (isOpen_lt continuous_meridionalRadius continuous_const)).mem_nhds hq_int)
    fun p hp ↦ hqmax ⟨hp.1.le, hp.2.le⟩
  have hq_half : q ∈ meridionalHalfPlane := hK_sub hqK
  have hq1 : 0 < q.1 := (mem_meridionalHalfPlane_iff q).mp hq_half
  have hwq_cd : ContDiffAt ℝ 2 w q := hw_cd.contDiffAt (isOpen_meridionalHalfPlane.mem_nhds hq_half)
  have hbar_cd : ContDiffAt ℝ 2 (fun p : ℝ × ℝ ↦ δ * p.1 ^ 2) q :=
    (contDiff_const.mul (contDiff_fst.pow 2)).contDiffAt
  have hg_cd := hwq_cd.add hbar_cd
  have hloc_r : IsLocalMax (fun r ↦ g (r, q.2)) q.1 :=
    (continuousAt_id.prodMk continuousAt_const).tendsto.eventually hq_locMax
  have hloc_z : IsLocalMax (fun z ↦ g (q.1, z)) q.2 :=
    (continuousAt_const.prodMk continuousAt_id).tendsto.eventually hq_locMax
  have hg_r0 : partialRho g q = 0 := hloc_r.deriv_eq_zero
  have hg_rr : partialRho (partialRho g) q ≤ 0 := TauCeti.deriv_deriv_nonpos_of_isLocalMax
    (hg_cd.continuousAt.comp (f := fun r ↦ (r, q.2)) (continuousAt_id.prodMk continuousAt_const))
    hloc_r
  have hg_zz : partialZ (partialZ g) q ≤ 0 := TauCeti.deriv_deriv_nonpos_of_isLocalMax
    (hg_cd.continuousAt.comp (f := fun z ↦ (q.1, z)) (continuousAt_const.prodMk continuousAt_id))
    hloc_z
  have hLg_nonpos : axisymmetricLaplacian g q - c q * g q ≤ 0 := by
    rw [axisymmetricLaplacian_def, hg_r0, zero_div, add_zero]
    linarith [mul_nonneg (hc_nonneg q hq_half) hgq.le]
  have hbar_lap : axisymmetricLaplacian (fun p : ℝ × ℝ ↦ δ * p.1 ^ 2) q = 4 * δ := by
    have h1 : partialRho (fun p : ℝ × ℝ ↦ δ * p.1 ^ 2) = fun p ↦ 2 * δ * p.1 :=
      funext fun p ↦ by rw [partialRho_def]; simp [pow_one, mul_comm, mul_assoc]
    have hz : partialZ (fun p : ℝ × ℝ ↦ δ * p.1 ^ 2) = 0 :=
      funext fun p ↦ by rw [partialZ_def]; exact deriv_const p.2 (δ * p.1 ^ 2)
    rw [axisymmetricLaplacian_def, h1, hz, partialRho_def, partialZ_def]; simp
    field_simp [hq1.ne']; ring
  have hLg_pos : 0 < axisymmetricLaplacian g q - c q * g q := by
    rw [show g = w + fun p : ℝ × ℝ ↦ δ * p.1 ^ 2 from rfl,
      axisymmetricLaplacian_add hwq_cd hbar_cd, hbar_lap]
    have hc4 : 0 < δ * (4 - c q * q.1 ^ 2) := mul_pos hδ_pos (sub_pos.mpr (hc_le q hq_half))
    dsimp only [Pi.add_apply, g]; linarith [hw_sub q hq_half]
  linarith

/-- **Maximum principle for axisymmetric harmonic functions on `meridionalHalfPlane`**:
if $w$ is $C^2$ and axisymmetric harmonic on $\{\rho > 0\}$ and $w < 0$ near $\{\rho = 0\}$ and
for large $R = \sqrt{\rho^2 + z^2}$, then $w < 0$ everywhere on $\{\rho > 0\}$. -/
theorem axisymmetricHarmonic_neg_of_boundary {w : ℝ × ℝ → ℝ}
    (hw_cd : ContDiffOn ℝ 2 w meridionalHalfPlane)
    (hw_harm : IsAxisymmetricHarmonicOn w meridionalHalfPlane)
    (hbdry : ∃ ε > 0, ∃ R > 0, ∀ p ∈ meridionalHalfPlane,
      (p.1 ≤ ε ∨ R ≤ meridionalRadius p) → w p < 0) :
    ∀ p ∈ meridionalHalfPlane, w p < 0 :=
  axisymmetricElliptic_neg_of_boundary (c := 0) hw_cd (fun _ _ ↦ le_rfl)
    (fun _ _ ↦ by norm_num) (fun p hp ↦ by simp [hw_harm p hp]) hbdry

/-- **Maximum principle for the radial-derivative operator on `meridionalHalfPlane`**:
if $v$ is $C^2$ on $\{\rho > 0\}$, satisfies
$\partial_{\rho\rho} v + \rho^{-1} \partial_\rho v + \partial_{zz} v - \rho^{-2} v = 0$ there,
and $v > 0$ near $\{\rho = 0\}$ and for large $R = \sqrt{\rho^2 + z^2}$, then $v > 0$ everywhere
on $\{\rho > 0\}$. -/
theorem axisymmetricRadialOp_pos_of_boundary {v : ℝ × ℝ → ℝ}
    (hv_cd : ContDiffOn ℝ 2 v meridionalHalfPlane)
    (hv_pde : ∀ p ∈ meridionalHalfPlane,
      partialRho (partialRho v) p + partialRho v p / p.1 + partialZ (partialZ v) p -
        v p / p.1 ^ 2 = 0)
    (hbdry : ∃ ε > 0, ∃ R > 0, ∀ p ∈ meridionalHalfPlane,
      (p.1 ≤ ε ∨ R ≤ meridionalRadius p) → 0 < v p) :
    ∀ p ∈ meridionalHalfPlane, 0 < v p := fun p hp ↦ neg_lt_zero.mp <| by
  refine axisymmetricElliptic_neg_of_boundary (c := fun p ↦ (p.1 ^ 2)⁻¹) hv_cd.neg
    (fun _ _ ↦ by positivity) (fun q hq ↦ ?_) (fun q hq ↦ ?_) ?_ p hp
  · rw [inv_mul_cancel₀ (sq_pos_of_pos ((mem_meridionalHalfPlane_iff q).mp hq)).ne']; norm_num
  · rw [show axisymmetricLaplacian (fun x ↦ -v x) q - (q.1 ^ 2)⁻¹ * -v q =
        -(axisymmetricLaplacian v q - v q / q.1 ^ 2) by
      change axisymmetricLaplacian (-v) q - (q.1 ^ 2)⁻¹ * (-v) q = _
      rw [axisymmetricLaplacian_neg, Pi.neg_apply]; ring,
      axisymmetricLaplacian_def, hv_pde q hq, neg_zero]
  · obtain ⟨ε, hε, R, hR, hb⟩ := hbdry
    exact ⟨ε, hε, R, hR, fun q hq h ↦ neg_lt_zero.mpr (hb q hq h)⟩

/-- **Positivity of $U_\rho$ from boundary signs**: if $U$ is $C^4$ and axisymmetric harmonic on
$\{\rho > 0\}$ with $U_\rho > 0$ near $\{\rho = 0\}$ and for large $R$, then $U_\rho > 0$
everywhere on $\{\rho > 0\}$. -/
theorem partialRho_pos_of_boundary {U : ℝ × ℝ → ℝ}
    (hU_cd : ContDiffOn ℝ 4 U meridionalHalfPlane)
    (hU_harm : IsAxisymmetricHarmonicOn U meridionalHalfPlane)
    (hbdry : ∃ ε > 0, ∃ R > 0, ∀ p ∈ meridionalHalfPlane,
      (p.1 ≤ ε ∨ R ≤ meridionalRadius p) → 0 < partialRho U p) :
    ∀ p ∈ meridionalHalfPlane, 0 < partialRho U p := by
  have hUr_cd : ContDiffOn ℝ 2 (partialRho U) meridionalHalfPlane := fun p hp ↦
    (contDiffAt_partialRho (m := 2) (hU_cd.contDiffAt (isOpen_meridionalHalfPlane.mem_nhds hp))
      (by norm_num)).contDiffWithinAt
  have hUr_pde : ∀ p ∈ meridionalHalfPlane,
      partialRho (partialRho (partialRho U)) p + partialRho (partialRho U) p / p.1 +
        partialZ (partialZ (partialRho U)) p - partialRho U p / p.1 ^ 2 = 0 := fun p hp ↦ by
    have hp1 : 0 < p.1 := (mem_meridionalHalfPlane_iff p).mp hp
    have hUp3 : ContDiffAt ℝ 3 U p :=
      (hU_cd.contDiffAt (isOpen_meridionalHalfPlane.mem_nhds hp)).of_le (by norm_num)
    have hUr2 := contDiffAt_partialRho (m := 2) hUp3 (by norm_num)
    have hUz2 := contDiffAt_partialZ (m := 2) hUp3 (by norm_num)
    have h1 := hasDerivAt_partialRho_slice
      ((contDiffAt_partialRho hUr2 (by norm_num)).differentiableAt one_ne_zero)
    have h2 := (hasDerivAt_partialRho_slice (hUr2.differentiableAt (by norm_num))).fun_div
      (hasDerivAt_id p.1) hp1.ne'
    have h3 := hasDerivAt_partialRho_slice
      ((contDiffAt_partialZ hUz2 (by norm_num)).differentiableAt one_ne_zero)
    have hev_lap : (fun r ↦ axisymmetricLaplacian U (r, p.2)) =ᶠ[𝓝 p.1] fun _ ↦ 0 :=
      Filter.eventually_of_mem (Ioi_mem_nhds hp1) fun r hr ↦ hU_harm (r, p.2) hr
    have hd0 : partialRho (partialRho (partialRho U)) p +
        (partialRho (partialRho U) p * p.1 - partialRho U p * 1) / p.1 ^ 2 +
        partialRho (partialZ (partialZ U)) p = 0 := by
      have h := ((h1.fun_add h2).fun_add h3).deriv
      change deriv (fun r ↦ axisymmetricLaplacian U (r, p.2)) p.1 = _ at h
      rw [hev_lap.deriv_eq, deriv_const'] at h; exact h.symm
    have hcomm1 := partialRho_partialZ_comm hUz2
    have hcomm2 : partialZ (partialRho (partialZ U)) p = partialZ (partialZ (partialRho U)) p :=
      partialZ_congr_open isOpen_meridionalHalfPlane
        (fun q hq ↦ partialRho_partialZ_comm
          ((hU_cd.contDiffAt (isOpen_meridionalHalfPlane.mem_nhds hq)).of_le (by norm_num))) hp
    rw [hcomm1, hcomm2] at hd0; rw [← hd0]; field_simp [hp1.ne']; ring
  exact axisymmetricRadialOp_pos_of_boundary hUr_cd hUr_pde hbdry

/-- **Negativity of $U_{zz}$ from boundary signs**: if $U$ is $C^4$ and axisymmetric harmonic on
$\{\rho > 0\}$ with $U_{zz} < 0$ near $\{\rho = 0\}$ and for large $R$, then $U_{zz} < 0$
everywhere on $\{\rho > 0\}$. -/
theorem partialZ_partialZ_neg_of_boundary {U : ℝ × ℝ → ℝ}
    (hU_cd : ContDiffOn ℝ 4 U meridionalHalfPlane)
    (hU_harm : IsAxisymmetricHarmonicOn U meridionalHalfPlane)
    (hbdry : ∃ ε > 0, ∃ R > 0, ∀ p ∈ meridionalHalfPlane,
      (p.1 ≤ ε ∨ R ≤ meridionalRadius p) → partialZ (partialZ U) p < 0) :
    ∀ p ∈ meridionalHalfPlane, partialZ (partialZ U) p < 0 := by
  have hUzz_cd : ContDiffOn ℝ 2 (partialZ (partialZ U)) meridionalHalfPlane := fun p hp ↦
    (contDiffAt_partialZ (m := 2) (contDiffAt_partialZ (m := 3)
      (hU_cd.contDiffAt (isOpen_meridionalHalfPlane.mem_nhds hp)) (by norm_num))
      (by norm_num)).contDiffWithinAt
  have hdz_lap : ∀ q ∈ meridionalHalfPlane,
      partialZ (partialRho (partialRho U)) q + partialZ (partialRho U) q / q.1 +
        partialZ (partialZ (partialZ U)) q = 0 := fun q hq ↦ by
    have hq4 := hU_cd.contDiffAt (isOpen_meridionalHalfPlane.mem_nhds hq)
    have hqr := contDiffAt_partialRho (m := 3) hq4 (by norm_num)
    have hqz := contDiffAt_partialZ (m := 3) hq4 (by norm_num)
    have h1 := hasDerivAt_partialZ_slice
      ((contDiffAt_partialRho (m := 2) hqr (by norm_num)).differentiableAt (by norm_num))
    have h2 := (hasDerivAt_partialZ_slice (hqr.differentiableAt (by norm_num))).div_const q.1
    have h3 := hasDerivAt_partialZ_slice
      ((contDiffAt_partialZ (m := 2) hqz (by norm_num)).differentiableAt (by norm_num))
    have h := ((h1.fun_add h2).fun_add h3).deriv
    change deriv (fun z ↦ axisymmetricLaplacian U (q.1, z)) q.2 = _ at h
    rw [show (fun z ↦ axisymmetricLaplacian U (q.1, z)) = fun _ ↦ 0 from
      funext fun z ↦ hU_harm (q.1, z) hq, deriv_const'] at h; exact h.symm
  have hUzz_harm : IsAxisymmetricHarmonicOn (partialZ (partialZ U)) meridionalHalfPlane := by
    intro p hp
    have hp4 := hU_cd.contDiffAt (isOpen_meridionalHalfPlane.mem_nhds hp)
    have hpr3 := contDiffAt_partialRho (m := 3) hp4 (by norm_num)
    have hpz3 := contDiffAt_partialZ (m := 3) hp4 (by norm_num)
    have h1 := hasDerivAt_partialZ_slice ((contDiffAt_partialZ (m := 1)
      (contDiffAt_partialRho (m := 2) hpr3 (by norm_num)) (by norm_num)).differentiableAt
      one_ne_zero)
    have h2 := (hasDerivAt_partialZ_slice ((contDiffAt_partialZ (m := 2) hpr3
      (by norm_num)).differentiableAt (by norm_num))).div_const p.1
    have h3 := hasDerivAt_partialZ_slice ((contDiffAt_partialZ (m := 1)
      (contDiffAt_partialZ (m := 2) hpz3 (by norm_num)) (by norm_num)).differentiableAt
      one_ne_zero)
    have hzero : partialZ (partialZ (partialRho (partialRho U))) p +
        partialZ (partialZ (partialRho U)) p / p.1 +
        partialZ (partialZ (partialZ (partialZ U))) p = 0 := by
      have h := ((h1.fun_add h2).fun_add h3).deriv
      change deriv (fun z ↦ partialZ (partialRho (partialRho U)) (p.1, z) +
        partialZ (partialRho U) (p.1, z) / p.1 +
        partialZ (partialZ (partialZ U)) (p.1, z)) p.2 = _ at h
      rw [show (fun z ↦ partialZ (partialRho (partialRho U)) (p.1, z) +
          partialZ (partialRho U) (p.1, z) / p.1 +
          partialZ (partialZ (partialZ U)) (p.1, z)) = fun _ ↦ 0 from
        funext fun z ↦ hdz_lap (p.1, z) hp, deriv_const'] at h
      exact h.symm
    have hcomm_zr : EqOn (partialZ (partialRho U)) (partialRho (partialZ U)) meridionalHalfPlane :=
      fun q hq ↦ (partialRho_partialZ_comm
        ((hU_cd.contDiffAt (isOpen_meridionalHalfPlane.mem_nhds hq)).of_le (by norm_num))).symm
    have hcomm_rrz : EqOn (partialZ (partialRho (partialRho U)))
        (partialRho (partialRho (partialZ U))) meridionalHalfPlane := fun q hq ↦ by
      have hq3 : ContDiffAt ℝ 3 U q :=
        (hU_cd.contDiffAt (isOpen_meridionalHalfPlane.mem_nhds hq)).of_le (by norm_num)
      exact (partialRho_partialZ_comm (contDiffAt_partialRho (m := 2) hq3 (by norm_num))).symm.trans
        (partialRho_congr_open isOpen_meridionalHalfPlane hcomm_zr hq)
    have hzz_zr : partialZ (partialZ (partialRho U)) p = partialRho (partialZ (partialZ U)) p :=
      (partialZ_congr_open isOpen_meridionalHalfPlane hcomm_zr hp).trans
        (partialRho_partialZ_comm (hpz3.of_le (by norm_num : (2 : ℕ∞ω) ≤ 3))).symm
    have hzz_rr : partialZ (partialZ (partialRho (partialRho U))) p =
        partialRho (partialRho (partialZ (partialZ U))) p := by
      rw [partialZ_congr_open isOpen_meridionalHalfPlane hcomm_rrz hp]
      refine (partialRho_partialZ_comm
        (contDiffAt_partialRho (m := 2) hpz3 (by norm_num))).symm.trans ?_
      exact partialRho_congr_open isOpen_meridionalHalfPlane (fun q hq ↦ (partialRho_partialZ_comm
        (contDiffAt_partialZ (m := 2) ((hU_cd.contDiffAt
          (isOpen_meridionalHalfPlane.mem_nhds hq)).of_le (by norm_num : (3 : ℕ∞ω) ≤ 4))
          (by norm_num))).symm) hp
    rw [axisymmetricLaplacian_def, ← hzz_zr, ← hzz_rr]; exact hzero
  exact axisymmetricHarmonic_neg_of_boundary hUzz_cd hUzz_harm hbdry

/-! ### 5. Axisymmetric global harmonic Liouville theorem -/

/-- **Axisymmetric global harmonic Liouville theorem (subquadratic growth)**:
any global harmonic axisymmetric function $u : \mathrm{Vec3} \to \mathbb{R}$ with
$|u(x)| = o(\|x\|^2)$ as $\|x\| \to \infty$ is an affine function of $z = x_2$ alone. -/
theorem exists_affine_z_of_axisymmetric_harmonic_subquadratic {u : Vec3 → ℝ}
    (hu_harm : HarmonicOnNhd u Set.univ)
    (hu_ax : ∃ U : ℝ × ℝ → ℝ, ∀ x : Vec3, u x = U (cylCoords x))
    (hu_subquad : ∀ ε > 0, ∃ M : ℝ, ∀ x : Vec3, M ≤ ‖x‖ → |u x| ≤ ε * ‖x‖ ^ 2) :
    ∃ a b : ℝ, ∀ x : Vec3, u x = a * x 2 + b := by
  have hu_cd : ContDiff ℝ 2 u := contDiffOn_univ.mp hu_harm.contDiffOn
  have hfderiv_zero : ∀ x : Vec3, fderiv ℝ (fderiv ℝ u) x = 0 := fun x ↦ by
    apply ContinuousLinearMap.ext; intro w; apply ContinuousLinearMap.ext; intro v
    have h_le : ∀ η > 0, ‖fderiv ℝ (fun y ↦ fderiv ℝ u y v) x‖ ≤ η := fun η hη ↦ by
      set ε := η / (1 + 576 * 26 * (‖v‖ + 1)) with hε_def
      have hε : 0 < ε := by positivity
      obtain ⟨M, hM⟩ := hu_subquad ε hε
      obtain ⟨y₀, _, hy₀⟩ := (isCompact_closedBall (0 : Vec3) (max M 0)).exists_isMaxOn
        ⟨0, mem_closedBall_self (le_max_right M 0)⟩ hu_cd.continuous.abs.continuousOn
      let C₀ := |u y₀|
      have hC₀ : 0 ≤ C₀ := abs_nonneg _
      have hu_all : ∀ y : Vec3, |u y| ≤ ε * ‖y‖ ^ 2 + C₀ := fun y ↦ by
        by_cases hy : M ≤ ‖y‖
        · linarith [hM y hy]
        · have hle : |u y| ≤ C₀ := hy₀ (by
            rw [mem_closedBall, dist_zero_right]; exact (not_le.mp hy).le.trans (le_max_left M 0))
          linarith [mul_nonneg hε.le (sq_nonneg ‖y‖)]
      let ρ : ℝ := max 1 (max ‖x‖ (Real.sqrt (C₀ / ε)))
      have hρ0 : 0 < ρ := by linarith [le_max_left 1 (max ‖x‖ (Real.sqrt (C₀ / ε)))]
      have hρC : C₀ / ρ ^ 2 ≤ ε := by
        have hsq : C₀ / ε ≤ ρ ^ 2 := by
          calc C₀ / ε = (Real.sqrt (C₀ / ε)) ^ 2 := (Real.sq_sqrt (by positivity)).symm
            _ ≤ ρ ^ 2 := pow_le_pow_left₀ (Real.sqrt_nonneg _)
              ((le_max_right _ _).trans (le_max_right _ _)) 2
        rwa [div_le_iff₀ (sq_pos_of_pos hρ0), ← div_le_iff₀' hε]
      let Mρ := ε * (25 * ρ ^ 2) + C₀
      have hu_ball4 : ∀ z ∈ ball x (4 * ρ), ‖u z‖ ≤ Mρ := fun z hz ↦ by
        rw [mem_ball, dist_eq_norm] at hz
        have hρx : ‖x‖ ≤ ρ := (le_max_left _ _).trans (le_max_right _ _)
        have hz_norm : ‖z‖ ≤ 5 * ρ := by
          linarith [norm_le_norm_add_norm_sub' z x, norm_sub_rev x z]
        have hsq : ‖z‖ ^ 2 ≤ (5 * ρ) ^ 2 := pow_le_pow_left₀ (norm_nonneg z) hz_norm 2
        rw [Real.norm_eq_abs]
        calc |u z| ≤ ε * ‖z‖ ^ 2 + C₀ := hu_all z
          _ ≤ ε * (5 * ρ) ^ 2 + C₀ := by nlinarith [hε]
          _ = Mρ := by ring
      have hg_ball2 : ∀ y ∈ ball x (2 * ρ), ‖fderiv ℝ u y v‖ ≤ (24 / ρ * Mρ) * ‖v‖ := fun y hy ↦ by
        have hsub : ball y (2 * ρ) ⊆ ball x (4 * ρ) := fun z hz ↦ by
          rw [mem_ball] at hy hz ⊢; linarith [dist_triangle z y x]
        have hnorm := (hu_harm.mono (subset_univ _)).norm_fderiv_le_of_norm_le
          (fun z hz ↦ hu_ball4 z (hsub hz)) hρ0
        rw [show Module.finrank ℝ Vec3 = 3 by simp] at hnorm
        have hfd_y : ‖fderiv ℝ u y‖ ≤ 24 / ρ * Mρ := by convert hnorm using 2; norm_num
        exact ((fderiv ℝ u y).le_opNorm v).trans (by gcongr)
      have hnorm2 := ((hu_harm.fderiv_apply v).mono (subset_univ _)).norm_fderiv_le_of_norm_le
        hg_ball2 hρ0
      rw [show Module.finrank ℝ Vec3 = 3 by simp] at hnorm2
      calc ‖fderiv ℝ (fun y ↦ fderiv ℝ u y v) x‖
          ≤ 2 ^ 3 * (3 : ℝ) / ρ * ((24 / ρ * Mρ) * ‖v‖) := by simpa using hnorm2
        _ = 576 * ‖v‖ * (25 * ε + C₀ / ρ ^ 2) := by field_simp [hρ0.ne']; ring
        _ ≤ 576 * ‖v‖ * (25 * ε + ε) := by gcongr
        _ = 576 * 26 * ‖v‖ * ε := by ring
        _ ≤ η := by
          rw [hε_def, mul_div_assoc', div_le_iff₀ (by positivity : 0 < 1 + 576 * 26 * (‖v‖ + 1))]
          nlinarith [norm_nonneg v, hη]
    have hfd_eq0 : fderiv ℝ (fun y ↦ fderiv ℝ u y v) x = 0 := norm_eq_zero.mp
      (le_antisymm (le_of_forall_pos_le_add fun η hη ↦ by simpa using h_le η hη) (norm_nonneg _))
    have hfd_u : DifferentiableAt ℝ (fderiv ℝ u) x :=
      (hu_cd.contDiffAt.fderiv_right (m := 1) (by norm_num)).differentiableAt one_ne_zero
    have hclm : fderiv ℝ (fun y ↦ fderiv ℝ u y v) x w = fderiv ℝ (fderiv ℝ u) x w v := by
      simpa [Function.comp_def] using congrArg (fun L : (Vec3 →L[ℝ] ℝ) ↦ L w)
        (((ContinuousLinearMap.apply ℝ ℝ v).hasFDerivAt.comp x hfd_u.hasFDerivAt).fderiv)
    rw [← hclm, hfd_eq0]; simp
  have hfd_const : ∀ x : Vec3, fderiv ℝ u x = fderiv ℝ u 0 := fun x ↦ is_const_of_fderiv_eq_zero
    ((hu_cd.fderiv_right (m := 1) (by norm_num)).differentiable one_ne_zero) hfderiv_zero x 0
  let L : Vec3 →L[ℝ] ℝ := fderiv ℝ u 0
  have hu_aff : ∀ x : Vec3, u x = L x + u 0 := fun x ↦ by
    have hdiff_sub : ∀ y : Vec3, fderiv ℝ (fun z ↦ u z - L z) y = 0 := fun y ↦ by
      rw [((hu_cd.differentiable (by norm_num) y).hasFDerivAt.fun_sub L.hasFDerivAt).fderiv,
        hfd_const y, sub_self]
    have hsub := is_const_of_fderiv_eq_zero
      ((hu_cd.differentiable (by norm_num)).sub L.differentiable) hdiff_sub x 0
    simp only [Pi.sub_apply, map_zero, sub_zero] at hsub; linarith
  obtain ⟨U, hU⟩ := hu_ax
  let e0 : Vec3 := WithLp.toLp 2 ![1, 0, 0]
  let e1 : Vec3 := WithLp.toLp 2 ![0, 1, 0]
  let e2 : Vec3 := WithLp.toLp 2 ![0, 0, 1]
  have he_zero (v : Vec3) (hv : v 2 = 0) : L v = 0 := by
    have hcyl : cylCoords v = cylCoords (-v) := by
      ext <;> simp [cylCoords_apply, cylRadius_def, hv]
    have heq : u v = u (-v) := by rw [hU v, hU (-v), hcyl]
    rw [hu_aff v, hu_aff (-v), map_neg] at heq; linarith
  have he0 : L e0 = 0 := he_zero e0 (by simp [e0])
  have he1 : L e1 = 0 := he_zero e1 (by simp [e1])
  refine ⟨L e2, u 0, fun x ↦ ?_⟩
  have hx : x = x 0 • e0 + x 1 • e1 + x 2 • e2 := by ext i; fin_cases i <;> simp [e0, e1, e2]
  rw [hu_aff x]; conv_lhs => rw [hx, map_add, map_add, map_smul, map_smul, map_smul, he0, he1]
  simp only [smul_eq_mul, mul_zero, zero_add]; ring

/-- Corollary for $O(R \log R)$ growth: any global harmonic axisymmetric function $u$ with
$|u(x)| \le C \|x\| \log \|x\|$ for large $\|x\|$ is an affine function of $z = x_2$. -/
theorem exists_affine_z_of_axisymmetric_harmonic_mul_log {u : Vec3 → ℝ}
    (hu_harm : HarmonicOnNhd u Set.univ)
    (hu_ax : ∃ U : ℝ × ℝ → ℝ, ∀ x : Vec3, u x = U (cylCoords x))
    (hu_log : ∃ C M : ℝ, ∀ x : Vec3, M ≤ ‖x‖ → |u x| ≤ C * ‖x‖ * Real.log ‖x‖) :
    ∃ a b : ℝ, ∀ x : Vec3, u x = a * x 2 + b := by
  refine exists_affine_z_of_axisymmetric_harmonic_subquadratic hu_harm hu_ax fun ε hε ↦ ?_
  obtain ⟨C, M, hCM⟩ := hu_log
  obtain ⟨R, hR⟩ := eventually_atTop.mp
    ((Real.isLittleO_log_id_atTop.tendsto_div_nhds_zero.eventually_le_const
      (div_pos hε (by positivity : 0 < |C| + 1))).and (eventually_ge_atTop 1))
  refine ⟨max M (max R 1), fun x hx ↦ ?_⟩
  have hxM : M ≤ ‖x‖ := (le_max_left _ _).trans hx
  have hxR : R ≤ ‖x‖ := ((le_max_left _ _).trans (le_max_right _ _)).trans hx
  have hx1 : 1 ≤ ‖x‖ := ((le_max_right _ _).trans (le_max_right _ _)).trans hx
  have hx0 : 0 < ‖x‖ := by linarith
  have hlog_nn : 0 ≤ Real.log ‖x‖ := Real.log_nonneg hx1
  have hC_le : C ≤ |C| + 1 := le_trans (le_abs_self C) (by linarith)
  have hmul := mul_le_mul_of_nonneg_left (hR ‖x‖ hxR).1 (by positivity : 0 ≤ |C| + 1)
  calc |u x| ≤ C * ‖x‖ * Real.log ‖x‖ := hCM x hxM
    _ ≤ (|C| + 1) * ‖x‖ * Real.log ‖x‖ := by gcongr
    _ = (|C| + 1) * (Real.log ‖x‖ / ‖x‖) * ‖x‖ ^ 2 := by field_simp [hx0.ne']
    _ ≤ (|C| + 1) * (ε / (|C| + 1)) * ‖x‖ ^ 2 := mul_le_mul_of_nonneg_right hmul (sq_nonneg _)
    _ = ε * ‖x‖ ^ 2 := by field_simp [(by positivity : |C| + 1 ≠ 0)]

/-! ### 6. Positive and negative `[Nontrivial]` witnesses -/

/-- Negative witness: $\Delta_{\mathrm{ax}}(\rho^2) = 4 \neq 0$ on the meridional half-plane. -/
theorem axisymmetricLaplacian_fst_sq {p : ℝ × ℝ} (hp : p ∈ meridionalHalfPlane) :
    axisymmetricLaplacian (fun q : ℝ × ℝ ↦ q.1 ^ 2) p = 4 := by
  have hp1 : 0 < p.1 := (mem_meridionalHalfPlane_iff p).mp hp
  have hr : partialRho (fun q : ℝ × ℝ ↦ q.1 ^ 2) = fun q : ℝ × ℝ ↦ 2 * q.1 :=
    funext fun q ↦ by rw [partialRho_def]; simp [pow_one]
  have hz : partialZ (fun q : ℝ × ℝ ↦ q.1 ^ 2) = 0 :=
    funext fun q ↦ by rw [partialZ_def]; exact deriv_const q.2 (q.1 ^ 2)
  rw [axisymmetricLaplacian_def, hr, hz, partialRho_def, partialZ_def]; simp
  field_simp [hp1.ne']; ring

/-- Negative witness: $(\rho, z) \mapsto \rho^2$ is not axisymmetric harmonic on
`meridionalHalfPlane`. -/
theorem not_isAxisymmetricHarmonicOn_fst_sq :
    ¬ IsAxisymmetricHarmonicOn (fun q : ℝ × ℝ ↦ q.1 ^ 2) meridionalHalfPlane := fun h ↦ by
  have hp : ((1 : ℝ), (0 : ℝ)) ∈ meridionalHalfPlane := by simp
  have h0 := h (1, 0) hp; rw [axisymmetricLaplacian_fst_sq hp] at h0; norm_num at h0

/-- Negative witness: $\Delta_{\mathrm{ax}}(z^2) = 2 \neq 0$ on $\mathbb{R}^2$. -/
theorem axisymmetricLaplacian_snd_sq (p : ℝ × ℝ) :
    axisymmetricLaplacian (fun q : ℝ × ℝ ↦ q.2 ^ 2) p = 2 := by
  have hr : partialRho (fun q : ℝ × ℝ ↦ q.2 ^ 2) = 0 :=
    funext fun q ↦ by rw [partialRho_def]; exact deriv_const q.1 (q.2 ^ 2)
  have hz : partialZ (fun q : ℝ × ℝ ↦ q.2 ^ 2) = fun q : ℝ × ℝ ↦ 2 * q.2 :=
    funext fun q ↦ by rw [partialZ_def]; simp [pow_one]
  rw [axisymmetricLaplacian_def, hr, hz, partialRho_def, partialZ_def]; simp

/-- Negative witness: $(\rho, z) \mapsto z^2$ is not axisymmetric harmonic on
`meridionalHalfPlane`. -/
theorem not_isAxisymmetricHarmonicOn_snd_sq :
    ¬ IsAxisymmetricHarmonicOn (fun q : ℝ × ℝ ↦ q.2 ^ 2) meridionalHalfPlane := fun h ↦ by
  have hp : ((1 : ℝ), (0 : ℝ)) ∈ meridionalHalfPlane := by simp
  have h0 := h (1, 0) hp; rw [axisymmetricLaplacian_snd_sq (1, 0)] at h0; norm_num at h0

end TauCeti.PDE
