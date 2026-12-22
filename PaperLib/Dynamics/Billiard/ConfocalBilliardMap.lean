/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The PaperLib contributors
-/
module

public import Mathlib.Analysis.Calculus.ContDiff.Defs
public import Mathlib.Analysis.SpecialFunctions.Trigonometric.Arctan
public import PaperLib.Dynamics.Billiard.ConfocalEllipse

import Mathlib.Analysis.SpecialFunctions.Complex.Analytic
import Mathlib.Analysis.SpecialFunctions.Complex.Arctan

/-!
# Globally Real-Analytic Ellipse Billiard Map, Symplecticity, and Axis Jacobians

This module constructs the explicit globally real-analytic planar ellipse billiard map $T_{a, b}$ on
the oriented-ray phase space `Dynamics.ellipsePhaseSpace a b`, and establishes boundary incidence,
specular reflection, Joachimsthal conservation of `Dynamics.confocalParam`, global real-analyticity
and $C^\infty$ smoothness, circular specialization, symmetry equivariances, time-reversibility and
bijectivity, area preservation ($\det DT = 1$), optical focal reflections, explicit axis orbit
values and Fréchet derivatives, and concrete billiard reflection witnesses. All results are proved
unconditionally under standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`).

## Main definitions

* `Dynamics.ellipseBilliardMap`: explicit globally real-analytic planar ellipse billiard map
  $T_{a, b}(\alpha, p) = (\alpha', p')$ on oriented rays.

## Main results

* `Dynamics.ellipseImpactPoint_on_reflected_ray`, `Dynamics.ellipseBilliardMap_specular`:
  boundary incidence on the reflected ray and the specular reflection law.
* `Dynamics.confocalParam_ellipseBilliardMap`, `Dynamics.mapsTo_ellipseBilliardMap`:
  conservation of the Joachimsthal integral `Dynamics.confocalParam` and invariance of
  `Dynamics.ellipsePhaseSpace`.
* `Dynamics.analyticAt_ellipseBilliardMap`, `Dynamics.contDiffOn_ellipseBilliardMap`:
  global real-analyticity and $C^\infty$ smoothness on `Dynamics.ellipsePhaseSpace`.
* `Dynamics.ellipseBilliardMap_circle`, `Dynamics.ellipseBilliardMap_unitCircle`:
  circular specialization $T_{a, a}(\alpha, p) = (\alpha + 2\arccos(p / a), p)$.
* `Dynamics.ellipseBilliardMap_add_pi_div_two`, `Dynamics.ellipseBilliardMap_add_pi`,
  `Dynamics.ellipseBilliardMap_add_two_pi`, `Dynamics.ellipseBilliardMap_neg_neg`,
  `Dynamics.ellipseBilliardMap_pi_sub_neg`: quarter-turn, half-turn, $2\pi$-periodicity, and
  axial-reflection equivariances.
* `Dynamics.ellipseBilliardMap_reversibility`, `Dynamics.bijOn_ellipseBilliardMap`:
  time-reversibility under $R(\alpha, p) = (\alpha + \pi, -p)$ and bijectivity on
  `Dynamics.ellipsePhaseSpace`.
* `Dynamics.det_fderiv_ellipseBilliardMap`: planar symplecticity ($\det DT_{a, b}(r) = 1$).
* `Dynamics.ellipseBilliardMap_focus_pos`, `Dynamics.ellipseBilliardMap_focus_neg`:
  exact optical focal reflections exchanging $(\pm c, 0)$ and $(\mp c, 0)$.
* `Dynamics.ellipseBilliardMap_zero`, `Dynamics.ellipseBilliardMap_pi`,
  `Dynamics.ellipseBilliardMap_pi_div_two`, `Dynamics.ellipseBilliardMap_neg_pi_div_two`,
  `Dynamics.fderiv_ellipseBilliardMap_zero`, `Dynamics.fderiv_ellipseBilliardMap_pi`,
  `Dynamics.fderiv_ellipseBilliardMap_pi_div_two`,
  `Dynamics.fderiv_ellipseBilliardMap_neg_pi_div_two`: explicit major- and minor-axis orbit
  evaluations and Fréchet derivatives.
* `Dynamics.confocal_ellipse_5_3_billiard_witness`, `Dynamics.confocal_unitCircle_billiard_witness`:
  concrete phase-space and reflection witnesses on the $(5, 3)$ ellipse and unit circle.

## References

* S. Tabachnikov, *Geometry and Billiards*, Student Mathematical Library **30**, American
  Mathematical Society, Providence, RI, 2005, doi:10.1090/stml/030.
* V. I. Arnold, *Mathematical Methods of Classical Mechanics*, 2nd ed., Graduate Texts in
  Mathematics **60**, Springer, New York, 1989, doi:10.1007/978-1-4757-2063-1.
* M. Levi and S. Tabachnikov, *The Poncelet grid and billiards in ellipses*, Amer. Math. Monthly
  **114** (2007), no. 10, 895–908, doi:10.1080/00029890.2007.11920482.
* M. Arnold and S. Tabachnikov, *Remarks on Joachimsthal integral and Poritsky property*,
  Arnold Math. J. **7** (2021), no. 3, 483–491, doi:10.1007/s40598-021-00180-0.
* Gil Bor, Mark Spivakovsky, Serge Tabachnikov, *Cusps of caustics by reflection in ellipses*,
  arXiv:2406.11074 (2024) (source licensed under CC BY 4.0).

## Tags

billiard map, confocal ellipse, Joachimsthal integral, symplectic, focal property, real-analytic
-/

public section

open Set
open scoped Topology ContDiff

namespace Dynamics

section EllipseBilliardMap

/-! ### Specular Reflection, Conservation, Analyticity, and Symmetries -/

private lemma denom_pos {a b : ℝ} (ha : 0 < a) (hb : 0 < b) (α : ℝ) :
    0 < b ^ 2 * Real.cos α ^ 2 + a ^ 2 * Real.sin α ^ 2 := by
  have hsc := Real.sin_sq_add_cos_sq α
  have hmin : 0 < min (a ^ 2) (b ^ 2) := lt_min (sq_pos_of_pos ha) (sq_pos_of_pos hb)
  nlinarith [min_le_left (a ^ 2) (b ^ 2), min_le_right (a ^ 2) (b ^ 2),
    sq_nonneg (Real.sin α), sq_nonneg (Real.cos α)]

private lemma boundary_normal_norm_sq_ne_zero {a b x y : ℝ} (ha : 0 < a) (hb : 0 < b)
    (hE : b ^ 2 * x ^ 2 + a ^ 2 * y ^ 2 = a ^ 2 * b ^ 2) :
    (b ^ 2 * x) ^ 2 + (a ^ 2 * y) ^ 2 ≠ 0 := fun h0 ↦ by
  have hx := (mul_eq_zero.mp (by nlinarith : b ^ 2 * x = 0)).resolve_left (pow_ne_zero 2 hb.ne')
  have hy := (mul_eq_zero.mp (by nlinarith : a ^ 2 * y = 0)).resolve_left (pow_ne_zero 2 ha.ne')
  rw [hx, hy] at hE
  nlinarith [mul_pos (sq_pos_of_pos ha) (sq_pos_of_pos hb)]

/-- Explicit globally real-analytic planar ellipse billiard map
$T_{a, b}(\alpha, p) = (\alpha', p')$ on oriented rays. -/
@[expose] noncomputable def ellipseBilliardMap (a b : ℝ) (r : ℝ × ℝ) : ℝ × ℝ :=
  let Q := ellipseImpactPoint a b r
  let dotVN := b ^ 2 * Q 0 * Real.cos r.1 + a ^ 2 * Q 1 * Real.sin r.1
  let detVN := Real.cos r.1 * (a ^ 2 * Q 1) - Real.sin r.1 * (b ^ 2 * Q 0)
  let α' := r.1 + Real.pi + 2 * Real.arctan (detVN / dotVN)
  (α', Q 0 * Real.sin α' - Q 1 * Real.cos α')

/-- Definitional unfolding of `Dynamics.ellipseBilliardMap`. -/
theorem ellipseBilliardMap_def (a b : ℝ) (r : ℝ × ℝ) :
    ellipseBilliardMap a b r =
      let Q := ellipseImpactPoint a b r
      let dotVN := b ^ 2 * Q 0 * Real.cos r.1 + a ^ 2 * Q 1 * Real.sin r.1
      let detVN := Real.cos r.1 * (a ^ 2 * Q 1) - Real.sin r.1 * (b ^ 2 * Q 0)
      let α' := r.1 + Real.pi + 2 * Real.arctan (detVN / dotVN)
      (α', Q 0 * Real.sin α' - Q 1 * Real.cos α') := rfl

/-- First coordinate (outgoing direction angle) of `Dynamics.ellipseBilliardMap`. -/
@[simp, grind =] theorem ellipseBilliardMap_fst (a b : ℝ) (r : ℝ × ℝ) :
    (ellipseBilliardMap a b r).1 = r.1 + Real.pi + 2 * Real.arctan
      ((Real.cos r.1 * (a ^ 2 * ellipseImpactPoint a b r 1) -
          Real.sin r.1 * (b ^ 2 * ellipseImpactPoint a b r 0)) /
        (b ^ 2 * ellipseImpactPoint a b r 0 * Real.cos r.1 +
          a ^ 2 * ellipseImpactPoint a b r 1 * Real.sin r.1)) := rfl

/-- Second coordinate (signed momentum) of `Dynamics.ellipseBilliardMap`. -/
@[simp, grind =] theorem ellipseBilliardMap_snd (a b : ℝ) (r : ℝ × ℝ) :
    (ellipseBilliardMap a b r).2 =
      ellipseImpactPoint a b r 0 * Real.sin (ellipseBilliardMap a b r).1 -
        ellipseImpactPoint a b r 1 * Real.cos (ellipseBilliardMap a b r).1 := rfl

/-- The impact point lies on the reflected ray `ellipseBilliardMap a b r`. -/
theorem ellipseImpactPoint_on_reflected_ray (a b : ℝ) (r : ℝ × ℝ) :
    ellipseImpactPoint a b r 0 * Real.sin (ellipseBilliardMap a b r).1 -
      ellipseImpactPoint a b r 1 * Real.cos (ellipseBilliardMap a b r).1 =
        (ellipseBilliardMap a b r).2 := rfl

private lemma cos_sin_two_arctan_div {u v : ℝ} (hv : v ≠ 0) :
    Real.cos (2 * Real.arctan (u / v)) = (v ^ 2 - u ^ 2) / (v ^ 2 + u ^ 2) ∧
      Real.sin (2 * Real.arctan (u / v)) = 2 * u * v / (v ^ 2 + u ^ 2) := by
  have hden : 0 < v ^ 2 + u ^ 2 := by positivity
  have h1 : 1 + (u / v) ^ 2 = (v ^ 2 + u ^ 2) / v ^ 2 := by field_simp [hv]
  have hsq : Real.sqrt (1 + (u / v) ^ 2) ^ 2 = 1 + (u / v) ^ 2 := Real.sq_sqrt (by positivity)
  refine ⟨?_, ?_⟩
  · rw [Real.cos_two_mul, Real.cos_arctan, div_pow, one_pow, hsq, h1]
    field_simp [hv, hden.ne']
    ring
  · rw [Real.sin_two_mul, Real.sin_arctan, Real.cos_arctan,
      show 2 * (u / v / Real.sqrt (1 + (u / v) ^ 2)) * (1 / Real.sqrt (1 + (u / v) ^ 2)) =
        2 * (u / v) / Real.sqrt (1 + (u / v) ^ 2) ^ 2 by ring, hsq, h1]
    field_simp [hv, hden.ne']

/-- **Specular reflection law**: for $a, b > 0$ and $r \in \mathcal{L}_{a, b}$,
$(\cos\alpha', \sin\alpha') = v - \frac{2 (v \cdot N)}{\|N\|^2} N$. -/
theorem ellipseBilliardMap_specular {a b : ℝ} (ha : 0 < a) (hb : 0 < b) {r : ℝ × ℝ}
    (hr : r ∈ ellipsePhaseSpace a b) :
    let Q := ellipseImpactPoint a b r
    let N : EuclideanSpace ℝ (Fin 2) := WithLp.toLp 2 ![b ^ 2 * Q 0, a ^ 2 * Q 1]
    let v : EuclideanSpace ℝ (Fin 2) := WithLp.toLp 2 ![Real.cos r.1, Real.sin r.1]
    let dotVN := b ^ 2 * Q 0 * Real.cos r.1 + a ^ 2 * Q 1 * Real.sin r.1
    let α' := (ellipseBilliardMap a b r).1
    (WithLp.toLp 2 ![Real.cos α', Real.sin α'] : EuclideanSpace ℝ (Fin 2)) =
      v - (2 * dotVN / ((b ^ 2 * Q 0) ^ 2 + (a ^ 2 * Q 1) ^ 2)) • N := by
  intro Q N v dotVN α'
  -- Step 1: relate `dotVN`, `detVN`, and `‖N‖²` via Lagrange's identity.
  set nx := b ^ 2 * Q 0
  set ny := a ^ 2 * Q 1
  set D := nx ^ 2 + ny ^ 2
  set detVN := Real.cos r.1 * ny - Real.sin r.1 * nx
  have hdot_pos : 0 < dotVN := ellipseImpactPoint_dot_normal_pos ha hb hr
  have hsc := Real.sin_sq_add_cos_sq r.1
  have hlag : dotVN ^ 2 + detVN ^ 2 = D := by
    dsimp [dotVN, detVN, nx, ny, D]
    linear_combination (nx ^ 2 + ny ^ 2) * hsc
  have hD : D ≠ 0 := by rw [← hlag]; positivity
  -- Step 2: expand `cos α'` and `sin α'` via the double-angle tangent identities.
  obtain ⟨hcos2, hsin2⟩ := cos_sin_two_arctan_div (u := detVN) hdot_pos.ne'
  have hα' : α' = (r.1 + 2 * Real.arctan (detVN / dotVN)) + Real.pi := by
    change (ellipseBilliardMap a b r).1 = _
    rw [ellipseBilliardMap_fst]
    ring
  ext i
  fin_cases i
  · change Real.cos α' = Real.cos r.1 - 2 * dotVN / D * nx
    rw [hα', Real.cos_add_pi, Real.cos_add, hcos2, hsin2, hlag]
    field_simp [hD]
    dsimp [dotVN, detVN, D]
    linear_combination (Real.cos r.1 * (nx ^ 2 + ny ^ 2) -
      2 * nx * (nx * Real.cos r.1 + ny * Real.sin r.1)) * hsc
  · change Real.sin α' = Real.sin r.1 - 2 * dotVN / D * ny
    rw [hα', Real.sin_add_pi, Real.sin_add, hcos2, hsin2, hlag]
    field_simp [hD]
    dsimp [dotVN, detVN, D]
    linear_combination (Real.sin r.1 * (nx ^ 2 + ny ^ 2) -
      2 * ny * (nx * Real.cos r.1 + ny * Real.sin r.1)) * hsc

private lemma ellipseBilliardMap_cos_sin_reflected {a b : ℝ} (ha : 0 < a) (hb : 0 < b)
    {r : ℝ × ℝ} (hr : r ∈ ellipsePhaseSpace a b) :
    let Q := ellipseImpactPoint a b r
    let nx := b ^ 2 * Q 0
    let ny := a ^ 2 * Q 1
    let dotVN := nx * Real.cos r.1 + ny * Real.sin r.1
    let DN := nx ^ 2 + ny ^ 2
    let α' := (ellipseBilliardMap a b r).1
    Real.cos α' = Real.cos r.1 - 2 * dotVN / DN * nx ∧
      Real.sin α' = Real.sin r.1 - 2 * dotVN / DN * ny := by
  intro Q nx ny dotVN DN α'
  have hspec := ellipseBilliardMap_specular ha hb hr
  exact ⟨by simpa [Q, nx, ny, dotVN, DN, α'] using
      congrArg (fun w : EuclideanSpace ℝ (Fin 2) ↦ w 0) hspec,
    by simpa [Q, nx, ny, dotVN, DN, α'] using
      congrArg (fun w : EuclideanSpace ℝ (Fin 2) ↦ w 1) hspec⟩

private lemma ellipseBilliardMap_dot_det_reflected {a b : ℝ} (ha : 0 < a) (hb : 0 < b) {r : ℝ × ℝ}
    (hr : r ∈ ellipsePhaseSpace a b) :
    let Q := ellipseImpactPoint a b r
    let α' := (ellipseBilliardMap a b r).1
    b ^ 2 * Q 0 * Real.cos α' + a ^ 2 * Q 1 * Real.sin α' =
      -(b ^ 2 * Q 0 * Real.cos r.1 + a ^ 2 * Q 1 * Real.sin r.1) ∧
    Real.cos α' * (a ^ 2 * Q 1) - Real.sin α' * (b ^ 2 * Q 0) =
      Real.cos r.1 * (a ^ 2 * Q 1) - Real.sin r.1 * (b ^ 2 * Q 0) := by
  intro Q α'
  set nx := b ^ 2 * Q 0
  set ny := a ^ 2 * Q 1
  set D := nx ^ 2 + ny ^ 2
  obtain ⟨hcos', hsin'⟩ := ellipseBilliardMap_cos_sin_reflected ha hb hr
  have hcos : Real.cos α' = Real.cos r.1 - 2 * (nx * Real.cos r.1 + ny * Real.sin r.1) / D * nx :=
    hcos'
  have hsin : Real.sin α' = Real.sin r.1 - 2 * (nx * Real.cos r.1 + ny * Real.sin r.1) / D * ny :=
    hsin'
  have hD : D ≠ 0 := boundary_normal_norm_sq_ne_zero ha hb (ellipseImpactPoint_eq_poly ha hb hr)
  exact ⟨by rw [hcos, hsin]; field_simp [hD]; dsimp [D]; ring,
    by rw [hcos, hsin]; field_simp [hD]; ring⟩

/-- **Joachimsthal conservation**: `ellipseBilliardMap a b` preserves `confocalParam a b` on
`ellipsePhaseSpace a b`. -/
theorem confocalParam_ellipseBilliardMap {a b : ℝ} (ha : 0 < a) (hb : 0 < b) {r : ℝ × ℝ}
    (hr : r ∈ ellipsePhaseSpace a b) :
    confocalParam a b (ellipseBilliardMap a b r) = confocalParam a b r := by
  have hE := ellipseImpactPoint_eq_poly ha hb hr
  have hJ1 := joachimsthal_boundary_identity a b (ellipseImpactPoint a b r 0)
    (ellipseImpactPoint a b r 1) r.1 hE
  rw [ellipseImpactPoint_on_ray] at hJ1
  have hJ2 := joachimsthal_boundary_identity a b (ellipseImpactPoint a b r 0)
    (ellipseImpactPoint a b r 1) (ellipseBilliardMap a b r).1 hE
  apply mul_left_cancel₀ (mul_ne_zero (pow_ne_zero 2 ha.ne') (pow_ne_zero 2 hb.ne'))
  rw [show ellipseBilliardMap a b r = ((ellipseBilliardMap a b r).1,
      ellipseImpactPoint a b r 0 * Real.sin (ellipseBilliardMap a b r).1 -
        ellipseImpactPoint a b r 1 * Real.cos (ellipseBilliardMap a b r).1) from
    Prod.ext rfl rfl, hJ2, (ellipseBilliardMap_dot_det_reflected ha hb hr).1, neg_sq, ← hJ1]

/-- The ellipse billiard map sends `ellipsePhaseSpace a b` into itself. -/
theorem mapsTo_ellipseBilliardMap {a b : ℝ} (ha : 0 < a) (hb : 0 < b) :
    Set.MapsTo (ellipseBilliardMap a b) (ellipsePhaseSpace a b) (ellipsePhaseSpace a b) :=
  fun _ hr ↦ by rw [mem_ellipsePhaseSpace_iff, confocalParam_ellipseBilliardMap ha hb hr]; exact hr

private lemma analyticAt_real_sqrt_of_pos {g : ℝ × ℝ → ℝ} {x : ℝ × ℝ} (hg : AnalyticAt ℝ g x)
    (hpos : 0 < g x) : AnalyticAt ℝ (fun t ↦ Real.sqrt (g t)) x := by
  have hev : (fun t ↦ Real.exp (1 / 2 * Real.log (g t))) =ᶠ[𝓝 x] fun t ↦ Real.sqrt (g t) :=
    (hg.continuousAt.eventually (lt_mem_nhds hpos)).mono fun t ht ↦ by
      dsimp only
      rw [Real.sqrt_eq_rpow, Real.rpow_def_of_pos ht, mul_comm]
  exact ((analyticAt_const (v := (1 / 2 : ℝ))).mul ((analyticAt_log hpos).comp hg)).rexp'.congr hev

private lemma analyticAt_real_arctan (x : ℝ) : AnalyticAt ℝ Real.arctan x := by
  have heq : Real.arctan = fun t : ℝ ↦ (Complex.arctan t).re := by
    ext t
    exact_mod_cast (Complex.ofReal_arctan t).symm
  rw [heq]
  refine AnalyticAt.re_ofReal ?_
  change AnalyticAt ℂ (fun z : ℂ ↦ -Complex.I / 2 *
    Complex.log ((1 + z * Complex.I) / (1 - z * Complex.I))) x
  have hden : (1 : ℂ) - (x : ℂ) * Complex.I ≠ 0 := fun h ↦ by
    have hre := congrArg Complex.re h
    simp at hre
  have hq : AnalyticAt ℂ (fun z : ℂ ↦ (1 + z * Complex.I) / (1 - z * Complex.I)) x :=
    (analyticAt_const.add (analyticAt_id.mul analyticAt_const)).div
      (analyticAt_const.sub (analyticAt_id.mul analyticAt_const)) hden
  have hslit : ((1 : ℂ) + (x : ℂ) * Complex.I) / (1 - (x : ℂ) * Complex.I) ∈ Complex.slitPlane := by
    rw [Complex.mem_slitPlane_iff]
    by_cases hx : x = 0
    · left
      simp [hx]
    · right
      rw [show (((1 : ℂ) + (x : ℂ) * Complex.I) / (1 - (x : ℂ) * Complex.I)).im =
          2 * x / (1 + x ^ 2) by rw [Complex.div_im]; simp [Complex.normSq_apply]; ring]
      exact div_ne_zero (mul_ne_zero two_ne_zero hx) (by positivity)
  exact analyticAt_const.mul (hq.clog hslit)

/-- **Global real-analyticity**: for $a, b > 0$, `ellipseBilliardMap a b` is real-analytic at every
point of `ellipsePhaseSpace a b`. -/
theorem analyticAt_ellipseBilliardMap {a b : ℝ} (ha : 0 < a) (hb : 0 < b) {r : ℝ × ℝ}
    (hr : r ∈ ellipsePhaseSpace a b) : AnalyticAt ℝ (ellipseBilliardMap a b) r := by
  -- Step 1: establish analyticity of the coordinates, `confocalParam`, and `ellipseImpactTime`.
  have hfst : AnalyticAt ℝ (fun u : ℝ × ℝ ↦ u.1) r := (ContinuousLinearMap.fst ℝ ℝ ℝ).analyticAt r
  have hsnd : AnalyticAt ℝ (fun u : ℝ × ℝ ↦ u.2) r := (ContinuousLinearMap.snd ℝ ℝ ℝ).analyticAt r
  have hsin := Real.analyticAt_sin.comp hfst
  have hcos := Real.analyticAt_cos.comp hfst
  have hlam : AnalyticAt ℝ (confocalParam a b) r := by
    have heq : confocalParam a b = fun u : ℝ × ℝ ↦
        a ^ 2 * Real.sin u.1 ^ 2 + b ^ 2 * Real.cos u.1 ^ 2 - u.2 ^ 2 :=
      funext (confocalParam_def a b)
    rw [heq]
    exact ((analyticAt_const.mul (hsin.pow 2)).add (analyticAt_const.mul (hcos.pow 2))).sub
      (hsnd.pow 2)
  have ht : AnalyticAt ℝ (ellipseImpactTime a b) r := by
    have heq : ellipseImpactTime a b = fun u : ℝ × ℝ ↦
        (-u.2 * (b ^ 2 - a ^ 2) * Real.sin u.1 * Real.cos u.1 +
          a * b * Real.sqrt (confocalParam a b u)) /
        (b ^ 2 * Real.cos u.1 ^ 2 + a ^ 2 * Real.sin u.1 ^ 2) := funext (ellipseImpactTime_def a b)
    rw [heq]
    exact ((((hsnd.neg.mul analyticAt_const).mul hsin).mul hcos).add
        (analyticAt_const.mul (analyticAt_real_sqrt_of_pos hlam hr))).div
      ((analyticAt_const.mul (hcos.pow 2)).add (analyticAt_const.mul (hsin.pow 2)))
      (denom_pos ha hb r.1).ne'
  -- Step 2: deduce analyticity of the impact point coordinates and reflected angle/momentum.
  have hQ0 : AnalyticAt ℝ (fun u : ℝ × ℝ ↦ ellipseImpactPoint a b u 0) r := by
    have heq : (fun u : ℝ × ℝ ↦ ellipseImpactPoint a b u 0) =
        fun u ↦ u.2 * Real.sin u.1 + ellipseImpactTime a b u * Real.cos u.1 :=
      funext (ellipseImpactPoint_zero a b)
    rw [heq]
    exact (hsnd.mul hsin).add (ht.mul hcos)
  have hQ1 : AnalyticAt ℝ (fun u : ℝ × ℝ ↦ ellipseImpactPoint a b u 1) r := by
    have heq : (fun u : ℝ × ℝ ↦ ellipseImpactPoint a b u 1) =
        fun u ↦ -u.2 * Real.cos u.1 + ellipseImpactTime a b u * Real.sin u.1 :=
      funext (ellipseImpactPoint_one a b)
    rw [heq]
    exact (hsnd.neg.mul hcos).add (ht.mul hsin)
  have hdot := ((analyticAt_const (v := b ^ 2).mul hQ0).mul hcos).add
    ((analyticAt_const (v := a ^ 2).mul hQ1).mul hsin)
  have hdet := (hcos.mul (analyticAt_const (v := a ^ 2).mul hQ1)).sub
    (hsin.mul (analyticAt_const (v := b ^ 2).mul hQ0))
  have hα' : AnalyticAt ℝ (fun u : ℝ × ℝ ↦ (ellipseBilliardMap a b u).1) r :=
    (hfst.add analyticAt_const).add (analyticAt_const.mul ((analyticAt_real_arctan _).comp
      (hdet.div hdot (ellipseImpactPoint_dot_normal_pos ha hb hr).ne')))
  exact hα'.prod ((hQ0.mul (Real.analyticAt_sin.comp hα')).sub
    (hQ1.mul (Real.analyticAt_cos.comp hα')))

/-- **Global smoothness**: `ellipseBilliardMap a b` is $C^\infty$ on `ellipsePhaseSpace a b`. -/
theorem contDiffOn_ellipseBilliardMap {a b : ℝ} (ha : 0 < a) (hb : 0 < b) :
    ContDiffOn ℝ ∞ (ellipseBilliardMap a b) (ellipsePhaseSpace a b) :=
  fun _ hr ↦ (analyticAt_ellipseBilliardMap ha hb hr).contDiffAt.contDiffWithinAt

/-- **Circle specialization**: for $a > 0$ and $|p| < a$,
`ellipseBilliardMap a a (α, p) = (α + 2 * Real.arccos (p / a), p)`. -/
theorem ellipseBilliardMap_circle {a α p : ℝ} (ha : 0 < a) (hp : |p| < a) :
    ellipseBilliardMap a a (α, p) = (α + 2 * Real.arccos (p / a), p) := by
  have hrad : 0 < a ^ 2 - p ^ 2 :=
    sub_pos.mpr (by rw [← sq_abs p]; exact (sq_lt_sq₀ (abs_nonneg p) ha.le).mpr hp)
  have hlam : confocalParam a a (α, p) = a ^ 2 - p ^ 2 := confocalParam_circle a (α, p)
  set t := Real.sqrt (a ^ 2 - p ^ 2)
  have ht_pos : 0 < t := Real.sqrt_pos.mpr hrad
  have ht_sq : t ^ 2 = a ^ 2 - p ^ 2 := Real.sq_sqrt hrad.le
  have hsc := Real.sin_sq_add_cos_sq α
  have himp : ellipseImpactTime a a (α, p) = t := by
    rw [ellipseImpactTime_apply, hlam, show a ^ 2 * Real.cos α ^ 2 + a ^ 2 * Real.sin α ^ 2 = a ^ 2
      by linear_combination a ^ 2 * hsc]
    simp [← sq a, mul_div_cancel_left₀ _ (pow_ne_zero 2 ha.ne')]
    rfl
  have hdot : a ^ 2 * ellipseImpactPoint a a (α, p) 0 * Real.cos α +
      a ^ 2 * ellipseImpactPoint a a (α, p) 1 * Real.sin α = a ^ 2 * t := by
    rw [ellipseImpactPoint_dot_normal ha ha (α, p), hlam]
    ring
  have hdet : Real.cos α * (a ^ 2 * ellipseImpactPoint a a (α, p) 1) -
      Real.sin α * (a ^ 2 * ellipseImpactPoint a a (α, p) 0) = -(a ^ 2 * p) := by
    rw [ellipseImpactPoint_zero, ellipseImpactPoint_one, himp]
    linear_combination -(a ^ 2 * p) * hsc
  have hu_mem : p / a ∈ Set.Ioo (-1 : ℝ) 1 := by
    rw [Set.mem_Ioo, ← abs_lt, abs_div, abs_of_pos ha, div_lt_one ha]
    exact hp
  have hsq_div : Real.sqrt (1 - (p / a) ^ 2) = t / a := by
    rw [show 1 - (p / a) ^ 2 = (a ^ 2 - p ^ 2) / a ^ 2 by field_simp [ha.ne'],
      Real.sqrt_div hrad.le, Real.sqrt_sq ha.le]
  have hα' : (ellipseBilliardMap a a (α, p)).1 = α + 2 * Real.arccos (p / a) := by
    rw [ellipseBilliardMap_fst, hdot, hdet,
      show -(a ^ 2 * p) / (a ^ 2 * t) = -((p / a) / Real.sqrt (1 - (p / a) ^ 2)) by
        rw [hsq_div]; field_simp [ha.ne', ht_pos.ne'],
      Real.arctan_neg, ← Real.arcsin_eq_arctan hu_mem, Real.arccos_eq_pi_div_two_sub_arcsin]
    ring
  refine Prod.ext hα' ?_
  rw [ellipseBilliardMap_snd, hα', ellipseImpactPoint_zero, ellipseImpactPoint_one, himp,
    Real.sin_add, Real.cos_add, Real.sin_two_mul, Real.cos_two_mul,
    Real.cos_arccos hu_mem.1.le hu_mem.2.le, Real.sin_arccos, hsq_div]
  have htrig : (p * Real.sin α + t * Real.cos α) *
        (Real.sin α * (2 * (p / a) ^ 2 - 1) + Real.cos α * (2 * (t / a) * (p / a))) -
      (-p * Real.cos α + t * Real.sin α) *
        (Real.cos α * (2 * (p / a) ^ 2 - 1) - Real.sin α * (2 * (t / a) * (p / a))) =
      p * (Real.sin α ^ 2 + Real.cos α ^ 2) * (2 * (p ^ 2 + t ^ 2) / a ^ 2 - 1) := by
    field_simp [ha.ne']
    ring
  rw [htrig, hsc, mul_one, show p ^ 2 + t ^ 2 = a ^ 2 by linarith]
  field_simp [ha.ne']
  ring

/-- Unit-circle specialization: `ellipseBilliardMap 1 1 (α, p) = (α + 2 * Real.arccos p, p)`. -/
theorem ellipseBilliardMap_unitCircle {α p : ℝ} (hp : |p| < 1) :
    ellipseBilliardMap 1 1 (α, p) = (α + 2 * Real.arccos p, p) := by
  simpa using ellipseBilliardMap_circle zero_lt_one hp

/-- Quarter-turn symmetry swapping the semi-axes $a$ and $b$. -/
theorem ellipseBilliardMap_add_pi_div_two (a b α p : ℝ) :
    ellipseBilliardMap a b (α + Real.pi / 2, p) =
      ((ellipseBilliardMap b a (α, p)).1 + Real.pi / 2, (ellipseBilliardMap b a (α, p)).2) := by
  have hlam : confocalParam a b (α + Real.pi / 2, p) = confocalParam b a (α, p) := by
    simp only [confocalParam_apply, Real.sin_add_pi_div_two, Real.cos_add_pi_div_two]
    ring
  have ht : ellipseImpactTime a b (α + Real.pi / 2, p) = ellipseImpactTime b a (α, p) := by
    simp only [ellipseImpactTime_apply, hlam, Real.sin_add_pi_div_two, Real.cos_add_pi_div_two]
    congr 1 <;> ring
  have hQ0 : ellipseImpactPoint a b (α + Real.pi / 2, p) 0 = -ellipseImpactPoint b a (α, p) 1 := by
    simp only [ellipseImpactPoint_zero, ellipseImpactPoint_one, ht, Real.sin_add_pi_div_two,
      Real.cos_add_pi_div_two]
    ring
  have hQ1 : ellipseImpactPoint a b (α + Real.pi / 2, p) 1 = ellipseImpactPoint b a (α, p) 0 := by
    simp only [ellipseImpactPoint_zero, ellipseImpactPoint_one, ht, Real.sin_add_pi_div_two,
      Real.cos_add_pi_div_two]
    ring
  have hα' : (ellipseBilliardMap a b (α + Real.pi / 2, p)).1 =
      (ellipseBilliardMap b a (α, p)).1 + Real.pi / 2 := by
    simp only [ellipseBilliardMap_fst, hQ0, hQ1, Real.sin_add_pi_div_two, Real.cos_add_pi_div_two]
    rw [show -Real.sin α * (a ^ 2 * ellipseImpactPoint b a (α, p) 0) -
          Real.cos α * (b ^ 2 * -ellipseImpactPoint b a (α, p) 1) =
        Real.cos α * (b ^ 2 * ellipseImpactPoint b a (α, p) 1) -
          Real.sin α * (a ^ 2 * ellipseImpactPoint b a (α, p) 0) by ring,
      show b ^ 2 * -ellipseImpactPoint b a (α, p) 1 * -Real.sin α +
          a ^ 2 * ellipseImpactPoint b a (α, p) 0 * Real.cos α =
        a ^ 2 * ellipseImpactPoint b a (α, p) 0 * Real.cos α +
          b ^ 2 * ellipseImpactPoint b a (α, p) 1 * Real.sin α by ring]
    ring
  exact Prod.ext hα' (by
    rw [ellipseBilliardMap_snd, hα', hQ0, hQ1, Real.sin_add_pi_div_two,
      Real.cos_add_pi_div_two, ellipseBilliardMap_snd]
    ring)

/-- Half-turn equivariance from central symmetry of the ellipse. -/
theorem ellipseBilliardMap_add_pi (a b α p : ℝ) :
    ellipseBilliardMap a b (α + Real.pi, p) =
      ((ellipseBilliardMap a b (α, p)).1 + Real.pi, (ellipseBilliardMap a b (α, p)).2) := by
  rw [show α + Real.pi = (α + Real.pi / 2) + Real.pi / 2 by ring,
    ellipseBilliardMap_add_pi_div_two, ellipseBilliardMap_add_pi_div_two]
  exact Prod.ext (by ring) rfl

/-- $2\pi$-equivariance of `ellipseBilliardMap` in the direction angle. -/
theorem ellipseBilliardMap_add_two_pi (a b α p : ℝ) :
    ellipseBilliardMap a b (α + 2 * Real.pi, p) =
      ((ellipseBilliardMap a b (α, p)).1 + 2 * Real.pi, (ellipseBilliardMap a b (α, p)).2) := by
  rw [show α + 2 * Real.pi = (α + Real.pi) + Real.pi by ring,
    ellipseBilliardMap_add_pi, ellipseBilliardMap_add_pi]
  exact Prod.ext (by ring) rfl

/-- Horizontal-axis reflection equivariance. -/
theorem ellipseBilliardMap_neg_neg (a b α p : ℝ) :
    ellipseBilliardMap a b (-α, -p) =
      (-(ellipseBilliardMap a b (α, p)).1 + 2 * Real.pi, -(ellipseBilliardMap a b (α, p)).2) := by
  have hlam : confocalParam a b (-α, -p) = confocalParam a b (α, p) := by
    simp [confocalParam_def]
  have ht : ellipseImpactTime a b (-α, -p) = ellipseImpactTime a b (α, p) := by
    simp only [ellipseImpactTime_apply, hlam, Real.sin_neg, Real.cos_neg]
    congr 1 <;> ring
  have hQ0 : ellipseImpactPoint a b (-α, -p) 0 = ellipseImpactPoint a b (α, p) 0 := by
    simp only [ellipseImpactPoint_zero, ht, Real.sin_neg, Real.cos_neg]
    ring
  have hQ1 : ellipseImpactPoint a b (-α, -p) 1 = -ellipseImpactPoint a b (α, p) 1 := by
    simp only [ellipseImpactPoint_one, ht, Real.sin_neg, Real.cos_neg]
    ring
  have hα' : (ellipseBilliardMap a b (-α, -p)).1 =
      -(ellipseBilliardMap a b (α, p)).1 + 2 * Real.pi := by
    simp only [ellipseBilliardMap_fst, hQ0, hQ1, Real.sin_neg, Real.cos_neg]
    rw [show Real.cos α * (a ^ 2 * -ellipseImpactPoint a b (α, p) 1) -
          -Real.sin α * (b ^ 2 * ellipseImpactPoint a b (α, p) 0) =
        -(Real.cos α * (a ^ 2 * ellipseImpactPoint a b (α, p) 1) -
          Real.sin α * (b ^ 2 * ellipseImpactPoint a b (α, p) 0)) by ring,
      show b ^ 2 * ellipseImpactPoint a b (α, p) 0 * Real.cos α +
          a ^ 2 * -ellipseImpactPoint a b (α, p) 1 * -Real.sin α =
        b ^ 2 * ellipseImpactPoint a b (α, p) 0 * Real.cos α +
          a ^ 2 * ellipseImpactPoint a b (α, p) 1 * Real.sin α by ring,
      neg_div, Real.arctan_neg]
    ring
  exact Prod.ext hα' (by
    rw [ellipseBilliardMap_snd, hα', hQ0, hQ1, Real.sin_add_two_pi,
      Real.cos_add_two_pi, Real.sin_neg, Real.cos_neg, ellipseBilliardMap_snd]
    ring)

/-- Vertical-axis reflection equivariance. -/
theorem ellipseBilliardMap_pi_sub_neg (a b α p : ℝ) :
    ellipseBilliardMap a b (Real.pi - α, -p) =
      (3 * Real.pi - (ellipseBilliardMap a b (α, p)).1, -(ellipseBilliardMap a b (α, p)).2) := by
  rw [show Real.pi - α = -α + Real.pi by ring, ellipseBilliardMap_add_pi,
    ellipseBilliardMap_neg_neg]
  exact Prod.ext (by ring) rfl

/-- **Time-reversibility**: with $R(\alpha, p) = (\alpha + \pi, -p)$,
$R(T_{a, b}(R(T_{a, b}(r)))) = (r_1 + 4\pi, r_2)$. -/
theorem ellipseBilliardMap_reversibility {a b : ℝ} (ha : 0 < a) (hb : 0 < b) {r : ℝ × ℝ}
    (hr : r ∈ ellipsePhaseSpace a b) :
    let R : ℝ × ℝ → ℝ × ℝ := fun u ↦ (u.1 + Real.pi, -u.2)
    R (ellipseBilliardMap a b (R (ellipseBilliardMap a b r))) = (r.1 + 4 * Real.pi, r.2) := by
  intro R
  -- Step 1: compute normal inner product and determinant for the reversed reflected ray `r₂`.
  set Q := ellipseImpactPoint a b r
  set r₂ : ℝ × ℝ := ((ellipseBilliardMap a b r).1 + Real.pi, -(ellipseBilliardMap a b r).2)
  have hdd := ellipseBilliardMap_dot_det_reflected ha hb hr
  have h1 : r₂.1 = (ellipseBilliardMap a b r).1 + Real.pi := rfl
  have hdot₂ : b ^ 2 * Q 0 * Real.cos r₂.1 + a ^ 2 * Q 1 * Real.sin r₂.1 =
      b ^ 2 * Q 0 * Real.cos r.1 + a ^ 2 * Q 1 * Real.sin r.1 := by
    rw [h1, Real.cos_add_pi, Real.sin_add_pi]
    linarith [hdd.1]
  have hdet₂ : Real.cos r₂.1 * (a ^ 2 * Q 1) - Real.sin r₂.1 * (b ^ 2 * Q 0) =
      -(Real.cos r.1 * (a ^ 2 * Q 1) - Real.sin r.1 * (b ^ 2 * Q 0)) := by
    rw [h1, Real.cos_add_pi, Real.sin_add_pi]
    linarith [hdd.2]
  -- Step 2: identify `Q` as the impact point of `r₂` and evaluate `T_{a, b}(r₂)`.
  have hQ_eq : ellipseImpactPoint a b r₂ = Q := by
    have hray : Q 0 * Real.sin r₂.1 - Q 1 * Real.cos r₂.1 = r₂.2 := by
      change Q 0 * Real.sin ((ellipseBilliardMap a b r).1 + Real.pi) -
          Q 1 * Real.cos ((ellipseBilliardMap a b r).1 + Real.pi) = -(ellipseBilliardMap a b r).2
      rw [Real.sin_add_pi, Real.cos_add_pi, ellipseBilliardMap_snd]
      ring
    exact (ellipseImpactPoint_eq_of_boundary ha hb (ellipseImpactPoint_eq_poly ha hb hr) hray
      (hdot₂ ▸ ellipseImpactPoint_dot_normal_pos ha hb hr)).trans (by ext i; fin_cases i <;> rfl)
  have hα₂ : (ellipseBilliardMap a b r₂).1 = r.1 + 3 * Real.pi := by
    rw [ellipseBilliardMap_fst, hQ_eq, hdot₂, hdet₂, neg_div, Real.arctan_neg, h1,
      ellipseBilliardMap_fst]
    ring
  have hp₂ : (ellipseBilliardMap a b r₂).2 = -r.2 := by
    rw [ellipseBilliardMap_snd, hQ_eq, hα₂,
      show r.1 + 3 * Real.pi = (r.1 + Real.pi) + 2 * Real.pi by ring,
      Real.sin_add_two_pi, Real.cos_add_two_pi, Real.sin_add_pi, Real.cos_add_pi]
    linarith [ellipseImpactPoint_on_ray a b r]
  change ((ellipseBilliardMap a b r₂).1 + Real.pi, -(ellipseBilliardMap a b r₂).2) = _
  rw [hα₂, hp₂]
  exact Prod.ext (by ring) (neg_neg r.2)

/-- **Bijectivity**: `ellipseBilliardMap a b` maps `ellipsePhaseSpace a b` bijectively onto itself.
-/
theorem bijOn_ellipseBilliardMap {a b : ℝ} (ha : 0 < a) (hb : 0 < b) :
    Set.BijOn (ellipseBilliardMap a b) (ellipsePhaseSpace a b) (ellipsePhaseSpace a b) := by
  let invR : ℝ × ℝ → ℝ × ℝ := fun u ↦ (u.1 - Real.pi, -u.2)
  let invT : ℝ × ℝ → ℝ × ℝ := fun u ↦ invR (ellipseBilliardMap a b (invR u))
  have hinvR_mem : ∀ {u : ℝ × ℝ}, u ∈ ellipsePhaseSpace a b → invR u ∈ ellipsePhaseSpace a b :=
    fun hu ↦ (add_two_pi_mem_ellipsePhaseSpace_iff a b _).mp (by
      rw [show _ - Real.pi + 2 * Real.pi = _ + Real.pi by ring]
      exact (add_pi_neg_mem_ellipsePhaseSpace_iff a b _).mpr hu)
  have hT_sub_pi : ∀ u : ℝ × ℝ, ellipseBilliardMap a b (u.1 - Real.pi, u.2) =
      ((ellipseBilliardMap a b (u.1 + Real.pi, u.2)).1 - 2 * Real.pi,
        (ellipseBilliardMap a b (u.1 + Real.pi, u.2)).2) := fun u ↦ by
    have h := ellipseBilliardMap_add_two_pi a b (u.1 - Real.pi) u.2
    rw [show u.1 - Real.pi + 2 * Real.pi = u.1 + Real.pi by ring] at h
    exact Prod.ext (by linarith [congrArg Prod.fst h]) (congrArg Prod.snd h).symm
  -- Step 1: verify two-sided inversion on `ellipsePhaseSpace a b` using time-reversibility.
  have hleft : ∀ r ∈ ellipsePhaseSpace a b, invT (ellipseBilliardMap a b r) = r := fun r hr ↦ by
    have hrev := ellipseBilliardMap_reversibility ha hb hr
    set s := ellipseBilliardMap a b r
    change ((ellipseBilliardMap a b (s.1 - Real.pi, -s.2)).1 - Real.pi,
      -(ellipseBilliardMap a b (s.1 - Real.pi, -s.2)).2) = r
    rw [hT_sub_pi (s.1, -s.2)]
    exact Prod.ext (by linarith [congrArg Prod.fst hrev]) (by linarith [congrArg Prod.snd hrev])
  have hright : ∀ r ∈ ellipsePhaseSpace a b, ellipseBilliardMap a b (invT r) = r := fun r hr ↦ by
    have hrev := ellipseBilliardMap_reversibility ha hb (hinvR_mem hr)
    set s := ellipseBilliardMap a b (r.1 - Real.pi, -r.2)
    change ellipseBilliardMap a b (s.1 - Real.pi, -s.2) = r
    rw [hT_sub_pi (s.1, -s.2)]
    exact Prod.ext (by linarith [congrArg Prod.fst hrev]) (by linarith [congrArg Prod.snd hrev])
  -- Step 2: deduce injectivity and surjectivity onto `ellipsePhaseSpace a b`.
  exact ⟨mapsTo_ellipseBilliardMap ha hb,
    fun r₁ hr₁ r₂ hr₂ heq ↦ by rw [← hleft r₁ hr₁, ← hleft r₂ hr₂, heq],
    fun r hr ↦ ⟨invT r, hinvR_mem (mapsTo_ellipseBilliardMap ha hb (hinvR_mem hr)), hright r hr⟩⟩

/-! ### Area Preservation (Symplecticity) and Optical Focal Property -/

private noncomputable def boundaryRayMap (a b : ℝ) (z : ℝ × ℝ) : ℝ × ℝ :=
  (z.2, a * Real.cos z.1 * Real.sin z.2 - b * Real.sin z.1 * Real.cos z.2)

private noncomputable def boundaryReflectAngle (a b : ℝ) (z : ℝ × ℝ) : ℝ :=
  z.2 + Real.pi + 2 * Real.arctan
    ((a * Real.sin z.1 * Real.cos z.2 - b * Real.cos z.1 * Real.sin z.2) /
      (b * Real.cos z.1 * Real.cos z.2 + a * Real.sin z.1 * Real.sin z.2))

private noncomputable def boundaryReflectMap (a b : ℝ) (z : ℝ × ℝ) : ℝ × ℝ :=
  (z.1, boundaryReflectAngle a b z)

private def det2 (L : ℝ × ℝ →L[ℝ] ℝ × ℝ) : ℝ :=
  (L (1, 0)).1 * (L (0, 1)).2 - (L (1, 0)).2 * (L (0, 1)).1

private lemma det2_comp (A B : ℝ × ℝ →L[ℝ] ℝ × ℝ) : det2 (A.comp B) = det2 A * det2 B := by
  have hd : ∀ v : ℝ × ℝ, A v = v.1 • A (1, 0) + v.2 • A (0, 1) := fun v ↦ by
    conv_lhs => rw [show v = v.1 • (1, 0) + v.2 • (0, 1) by ext <;> simp]
    rw [map_add, map_smul, map_smul]
  dsimp [det2]
  rw [hd (B (1, 0)), hd (B (0, 1))]
  simp only [Prod.fst_add, Prod.snd_add, Prod.smul_fst, Prod.smul_snd, smul_eq_mul]
  ring

private lemma boundaryRayMap_comp_eventuallyEq {a b θ₀ α₀ : ℝ} (ha : 0 < a) (hb : 0 < b)
    (hg : 0 < b * Real.cos θ₀ * Real.cos α₀ + a * Real.sin θ₀ * Real.sin α₀) :
    (ellipseBilliardMap a b ∘ boundaryRayMap a b) =ᶠ[𝓝 (θ₀, α₀)]
      (boundaryRayMap a b ∘ boundaryReflectMap a b) := by
  have hcont : Continuous (fun z : ℝ × ℝ ↦
      b * Real.cos z.1 * Real.cos z.2 + a * Real.sin z.1 * Real.sin z.2) := by fun_prop
  filter_upwards [(isOpen_lt continuous_const hcont).mem_nhds hg] with z hz
  have hE : b ^ 2 * (a * Real.cos z.1) ^ 2 + a ^ 2 * (b * Real.sin z.1) ^ 2 = a ^ 2 * b ^ 2 := by
    linear_combination a ^ 2 * b ^ 2 * Real.sin_sq_add_cos_sq z.1
  have hpos : 0 < b ^ 2 * (a * Real.cos z.1) * Real.cos z.2 +
      a ^ 2 * (b * Real.sin z.1) * Real.sin z.2 := by
    rw [show b ^ 2 * (a * Real.cos z.1) * Real.cos z.2 +
        a ^ 2 * (b * Real.sin z.1) * Real.sin z.2 =
        a * b * (b * Real.cos z.1 * Real.cos z.2 + a * Real.sin z.1 * Real.sin z.2) by ring]
    exact mul_pos (mul_pos ha hb) hz
  have hQ := ellipseImpactPoint_eq_of_boundary ha hb hE (r := boundaryRayMap a b z) rfl hpos
  have hQ0 : ellipseImpactPoint a b (boundaryRayMap a b z) 0 = a * Real.cos z.1 := by rw [hQ]; rfl
  have hQ1 : ellipseImpactPoint a b (boundaryRayMap a b z) 1 = b * Real.sin z.1 := by rw [hQ]; rfl
  have hα' : (ellipseBilliardMap a b (boundaryRayMap a b z)).1 = boundaryReflectAngle a b z := by
    rw [ellipseBilliardMap_fst, hQ0, hQ1]
    dsimp [boundaryRayMap, boundaryReflectAngle]
    rw [show (Real.cos z.2 * (a ^ 2 * (b * Real.sin z.1)) -
          Real.sin z.2 * (b ^ 2 * (a * Real.cos z.1))) /
        (b ^ 2 * (a * Real.cos z.1) * Real.cos z.2 +
          a ^ 2 * (b * Real.sin z.1) * Real.sin z.2) =
        (a * Real.sin z.1 * Real.cos z.2 - b * Real.cos z.1 * Real.sin z.2) /
          (b * Real.cos z.1 * Real.cos z.2 + a * Real.sin z.1 * Real.sin z.2) by
      field_simp [(mul_pos ha hb).ne', hz.ne']]
  dsimp only [Function.comp_apply]
  exact Prod.ext hα' (by rw [ellipseBilliardMap_snd, hQ0, hQ1, hα']; rfl)

private lemma hasFDerivAt_boundaryRayMap (a b θ α : ℝ) :
    HasFDerivAt (boundaryRayMap a b) ((ContinuousLinearMap.snd ℝ ℝ ℝ).prod
      ((-(a * Real.sin θ * Real.sin α + b * Real.cos θ * Real.cos α)) •
          ContinuousLinearMap.fst ℝ ℝ ℝ +
        (a * Real.cos θ * Real.cos α + b * Real.sin θ * Real.sin α) •
          ContinuousLinearMap.snd ℝ ℝ ℝ)) (θ, α) := by
  have h1 : HasFDerivAt (fun z : ℝ × ℝ ↦ z.1) (ContinuousLinearMap.fst ℝ ℝ ℝ) (θ, α) :=
    hasFDerivAt_fst
  have h2 : HasFDerivAt (fun z : ℝ × ℝ ↦ z.2) (ContinuousLinearMap.snd ℝ ℝ ℝ) (θ, α) :=
    hasFDerivAt_snd
  have hcos1 := (Real.hasDerivAt_cos θ).comp_hasFDerivAt (θ, α) h1
  have hsin1 := (Real.hasDerivAt_sin θ).comp_hasFDerivAt (θ, α) h1
  have hsin2 := (Real.hasDerivAt_sin α).comp_hasFDerivAt (θ, α) h2
  have hcos2 := (Real.hasDerivAt_cos α).comp_hasFDerivAt (θ, α) h2
  refine h2.prodMk ((((hcos1.const_mul a).mul hsin2).sub
    ((hsin1.const_mul b).mul hcos2)).congr_fderiv ?_)
  refine ContinuousLinearMap.ext fun ⟨u, v⟩ ↦ ?_
  simp
  ring

private lemma differentiableAt_boundaryReflectMap (a b θ α : ℝ)
    (hg : b * Real.cos θ * Real.cos α + a * Real.sin θ * Real.sin α ≠ 0) :
    DifferentiableAt ℝ (boundaryReflectMap a b) (θ, α) := by
  have h1 : AnalyticAt ℝ (fun z : ℝ × ℝ ↦ z.1) (θ, α) :=
    (ContinuousLinearMap.fst ℝ ℝ ℝ).analyticAt _
  have h2 : AnalyticAt ℝ (fun z : ℝ × ℝ ↦ z.2) (θ, α) :=
    (ContinuousLinearMap.snd ℝ ℝ ℝ).analyticAt _
  have hnum := ((analyticAt_const (v := a).mul (Real.analyticAt_sin.comp h1)).mul
    (Real.analyticAt_cos.comp h2)).sub
    ((analyticAt_const (v := b).mul (Real.analyticAt_cos.comp h1)).mul
      (Real.analyticAt_sin.comp h2))
  have hden := ((analyticAt_const (v := b).mul (Real.analyticAt_cos.comp h1)).mul
    (Real.analyticAt_cos.comp h2)).add
    ((analyticAt_const (v := a).mul (Real.analyticAt_sin.comp h1)).mul
      (Real.analyticAt_sin.comp h2))
  have hα' : AnalyticAt ℝ (boundaryReflectAngle a b) (θ, α) :=
    (h2.add analyticAt_const).add
      (analyticAt_const.mul ((analyticAt_real_arctan _).comp (hnum.div hden hg)))
  exact (h1.prod hα').differentiableAt

private lemma hasDerivAt_boundaryReflectAngle_snd (a b θ α : ℝ)
    (hg : b * Real.cos θ * Real.cos α + a * Real.sin θ * Real.sin α ≠ 0) :
    HasDerivAt (fun t : ℝ ↦ boundaryReflectAngle a b (θ, t)) (-1) α := by
  set N := a * Real.sin θ * Real.cos α - b * Real.cos θ * Real.sin α
  set D := b * Real.cos θ * Real.cos α + a * Real.sin θ * Real.sin α
  have hN : HasDerivAt (fun t : ℝ ↦ a * Real.sin θ * Real.cos t - b * Real.cos θ * Real.sin t)
      (-D) α := (((Real.hasDerivAt_cos α).const_mul (a * Real.sin θ)).fun_sub
    ((Real.hasDerivAt_sin α).const_mul (b * Real.cos θ))).congr_deriv (by dsimp [D]; ring)
  have hD : HasDerivAt (fun t : ℝ ↦ b * Real.cos θ * Real.cos t + a * Real.sin θ * Real.sin t)
      N α := (((Real.hasDerivAt_cos α).const_mul (b * Real.cos θ)).fun_add
    ((Real.hasDerivAt_sin α).const_mul (a * Real.sin θ))).congr_deriv (by dsimp [N]; ring)
  have hq : HasDerivAt (fun t : ℝ ↦ (a * Real.sin θ * Real.cos t - b * Real.cos θ * Real.sin t) /
      (b * Real.cos θ * Real.cos t + a * Real.sin θ * Real.sin t))
      ((-D * D - N * N) / D ^ 2) α := hN.fun_div hD hg
  refine (((hasDerivAt_id α).add_const Real.pi).add (hq.arctan.const_mul 2)).congr_deriv ?_
  have hpos : D ^ 2 + N ^ 2 ≠ 0 := by positivity
  change 1 + 2 * (1 / (1 + (N / D) ^ 2) * ((-D * D - N * N) / D ^ 2)) = -1
  rw [show 1 + (N / D) ^ 2 = (D ^ 2 + N ^ 2) / D ^ 2 by field_simp [hg]]
  field_simp [hg, hpos]
  ring

private lemma fderiv_comp_boundaryRayMap {a b θ₀ α₀ : ℝ} (ha : 0 < a) (hb : 0 < b)
    (hg : 0 < b * Real.cos θ₀ * Real.cos α₀ + a * Real.sin θ₀ * Real.sin α₀)
    (hr : boundaryRayMap a b (θ₀, α₀) ∈ ellipsePhaseSpace a b) :
    (fderiv ℝ (ellipseBilliardMap a b) (boundaryRayMap a b (θ₀, α₀))).comp
        (fderiv ℝ (boundaryRayMap a b) (θ₀, α₀)) =
      (fderiv ℝ (boundaryRayMap a b) (boundaryReflectMap a b (θ₀, α₀))).comp
        (fderiv ℝ (boundaryReflectMap a b) (θ₀, α₀)) ∧
      (fderiv ℝ (boundaryReflectMap a b) (θ₀, α₀) (1, 0)).1 = 1 ∧
      (fderiv ℝ (boundaryReflectMap a b) (θ₀, α₀) (0, 1)).1 = 0 ∧
      (fderiv ℝ (boundaryReflectMap a b) (θ₀, α₀) (0, 1)).2 = -1 := by
  have hev := boundaryRayMap_comp_eventuallyEq ha hb hg
  have hT_diff := (analyticAt_ellipseBilliardMap ha hb hr).differentiableAt
  have hΨ0 := hasFDerivAt_boundaryRayMap a b θ₀ α₀
  have hΨ1 := hasFDerivAt_boundaryRayMap a b θ₀ (boundaryReflectAngle a b (θ₀, α₀))
  have hS_diff := differentiableAt_boundaryReflectMap a b θ₀ α₀ hg.ne'
  have hcomp := ((hT_diff.hasFDerivAt.comp (θ₀, α₀) hΨ0.differentiableAt.hasFDerivAt
    |>.congr_of_eventuallyEq hev.symm)).unique
    (hΨ1.differentiableAt.hasFDerivAt.comp (θ₀, α₀) hS_diff.hasFDerivAt)
  have hS_fst : (ContinuousLinearMap.fst ℝ ℝ ℝ).comp
      (fderiv ℝ (boundaryReflectMap a b) (θ₀, α₀)) = ContinuousLinearMap.fst ℝ ℝ ℝ :=
    ((hasFDerivAt_fst (𝕜 := ℝ) (E := ℝ) (F := ℝ)).comp (θ₀, α₀) hS_diff.hasFDerivAt).unique
      hasFDerivAt_fst
  have hS01_2 : (fderiv ℝ (boundaryReflectMap a b) (θ₀, α₀) (0, 1)).2 = -1 := by
    have hslice : HasDerivAt (fun t : ℝ ↦ (θ₀, t)) (0, 1) α₀ :=
      (hasDerivAt_const α₀ θ₀).prodMk (hasDerivAt_id α₀)
    exact (((hasFDerivAt_snd (𝕜 := ℝ) (E := ℝ) (F := ℝ)).comp (θ₀, α₀)
      hS_diff.hasFDerivAt).comp_hasDerivAt α₀ hslice).unique
      (hasDerivAt_boundaryReflectAngle_snd a b θ₀ α₀ hg.ne')
  exact ⟨hcomp, by simpa using congrArg (fun L : ℝ × ℝ →L[ℝ] ℝ ↦ L (1, 0)) hS_fst,
    by simpa using congrArg (fun L : ℝ × ℝ →L[ℝ] ℝ ↦ L (0, 1)) hS_fst, hS01_2⟩

private lemma exists_angle_unit {x y : ℝ} (h : x ^ 2 + y ^ 2 = 1) :
    ∃ θ : ℝ, Real.cos θ = x ∧ Real.sin θ = y := by
  have hx1 : -1 ≤ x := by nlinarith [sq_nonneg y]
  have hx2 : x ≤ 1 := by nlinarith [sq_nonneg y]
  have hsq : Real.sqrt (1 - x ^ 2) = |y| := by
    rw [show 1 - x ^ 2 = y ^ 2 by linarith, Real.sqrt_sq_eq_abs]
  by_cases hy : 0 ≤ y
  · exact ⟨Real.arccos x, Real.cos_arccos hx1 hx2, by rw [Real.sin_arccos, hsq, abs_of_nonneg hy]⟩
  · exact ⟨-Real.arccos x, by rw [Real.cos_neg, Real.cos_arccos hx1 hx2],
      by rw [Real.sin_neg, Real.sin_arccos, hsq, abs_of_neg (lt_of_not_ge hy), neg_neg]⟩

/-- **Area preservation (symplecticity)**: for $a, b > 0$ and every $r \in \mathcal{L}_{a, b}$,
the Fréchet derivative of `ellipseBilliardMap a b` at $r$ has determinant $1$. -/
theorem det_fderiv_ellipseBilliardMap {a b : ℝ} (ha : 0 < a) (hb : 0 < b) {r : ℝ × ℝ}
    (hr : r ∈ ellipsePhaseSpace a b) :
    (fderiv ℝ (ellipseBilliardMap a b) r (1, 0)).1 *
        (fderiv ℝ (ellipseBilliardMap a b) r (0, 1)).2 -
      (fderiv ℝ (ellipseBilliardMap a b) r (1, 0)).2 *
        (fderiv ℝ (ellipseBilliardMap a b) r (0, 1)).1 = 1 := by
  -- Step 1: lift `Q` to boundary parameter `θ₀` so `boundaryRayMap a b (θ₀, r.1) = r`.
  set Q := ellipseImpactPoint a b r
  have hE := ellipseImpactPoint_mem_axisEllipseBoundary ha hb hr
  rw [EuclideanGeometry.mem_axisEllipseBoundary_iff] at hE
  simp only [PiLp.zero_apply, sub_zero] at hE
  obtain ⟨θ₀, hcosθ, hsinθ⟩ := exists_angle_unit (x := Q 0 / a) (y := Q 1 / b)
    (by rw [div_pow, div_pow]; exact hE)
  have hQx : a * Real.cos θ₀ = Q 0 := by rw [hcosθ]; exact mul_div_cancel₀ _ ha.ne'
  have hQy : b * Real.sin θ₀ = Q 1 := by rw [hsinθ]; exact mul_div_cancel₀ _ hb.ne'
  have hΨ0 : boundaryRayMap a b (θ₀, r.1) = r :=
    Prod.ext rfl (by dsimp [boundaryRayMap]; rw [hQx, hQy]; exact ellipseImpactPoint_on_ray a b r)
  set g₀ := b * Real.cos θ₀ * Real.cos r.1 + a * Real.sin θ₀ * Real.sin r.1
  have hab_g0 : a * b * g₀ = b ^ 2 * Q 0 * Real.cos r.1 + a ^ 2 * Q 1 * Real.sin r.1 := by
    rw [← hQx, ← hQy]
    dsimp [g₀]
    ring
  have hg₀ : 0 < g₀ :=
    pos_of_mul_pos_right (hab_g0 ▸ ellipseImpactPoint_dot_normal_pos ha hb hr) (mul_pos ha hb).le
  -- Step 2: differentiate the local conjugacy `T ∘ Ψ = Ψ ∘ S` and take `det2`.
  obtain ⟨hcomp, hS10, hS01, hS02⟩ := fderiv_comp_boundaryRayMap ha hb hg₀ (hΨ0.symm ▸ hr)
  rw [hΨ0] at hcomp
  have hα₁ : boundaryReflectAngle a b (θ₀, r.1) = (ellipseBilliardMap a b r).1 := by
    have hpt := (boundaryRayMap_comp_eventuallyEq ha hb hg₀).self_of_nhds
    change ellipseBilliardMap a b (boundaryRayMap a b (θ₀, r.1)) = _ at hpt
    rw [hΨ0] at hpt
    exact (congrArg Prod.fst hpt).symm
  have hdet_eq := congrArg det2 hcomp
  rw [det2_comp, det2_comp] at hdet_eq
  have hdetΨ0 : det2 (fderiv ℝ (boundaryRayMap a b) (θ₀, r.1)) = g₀ := by
    rw [det2, (hasFDerivAt_boundaryRayMap a b θ₀ r.1).fderiv]
    simp [g₀]
    ring
  have hg₁ : b * Real.cos θ₀ * Real.cos (boundaryReflectAngle a b (θ₀, r.1)) +
      a * Real.sin θ₀ * Real.sin (boundaryReflectAngle a b (θ₀, r.1)) = -g₀ := by
    rw [hα₁]
    apply mul_left_cancel₀ (mul_pos ha hb).ne'
    have hlhs : a * b * (b * Real.cos θ₀ * Real.cos (ellipseBilliardMap a b r).1 +
        a * Real.sin θ₀ * Real.sin (ellipseBilliardMap a b r).1) =
        b ^ 2 * Q 0 * Real.cos (ellipseBilliardMap a b r).1 +
        a ^ 2 * Q 1 * Real.sin (ellipseBilliardMap a b r).1 := by rw [← hQx, ← hQy]; ring
    rw [hlhs, (ellipseBilliardMap_dot_det_reflected ha hb hr).1, ← hab_g0]
    ring
  have hdetΨ1 : det2 (fderiv ℝ (boundaryRayMap a b) (boundaryReflectMap a b (θ₀, r.1))) = -g₀ := by
    dsimp [det2, boundaryReflectMap]
    rw [(hasFDerivAt_boundaryRayMap a b θ₀ (boundaryReflectAngle a b (θ₀, r.1))).fderiv]
    simp
    linarith
  have hdetS : det2 (fderiv ℝ (boundaryReflectMap a b) (θ₀, r.1)) = -1 := by
    dsimp [det2]
    rw [hS10, hS01, hS02]
    ring
  rw [hdetΨ0, hdetΨ1, hdetS] at hdet_eq
  change det2 (fderiv ℝ (ellipseBilliardMap a b) r) = 1
  nlinarith

private lemma ellipseBilliardMap_focus_aux {a b c α : ℝ} (ha : 0 < a) (hb : 0 < b)
    (hc : c ^ 2 = a ^ 2 - b ^ 2) :
    (ellipseBilliardMap a b (α, c * Real.sin α)).2 =
      -c * Real.sin (ellipseBilliardMap a b (α, c * Real.sin α)).1 := by
  have hr : (α, c * Real.sin α) ∈ ellipsePhaseSpace a b := by
    rw [mem_ellipsePhaseSpace_iff, confocalParam_apply,
      show a ^ 2 * Real.sin α ^ 2 + b ^ 2 * Real.cos α ^ 2 - (c * Real.sin α) ^ 2 = b ^ 2 by
        linear_combination -Real.sin α ^ 2 * hc + b ^ 2 * Real.sin_sq_add_cos_sq α]
    exact sq_pos_of_pos hb
  set Q := ellipseImpactPoint a b (α, c * Real.sin α)
  set x := Q 0
  set y := Q 1
  set α' := (ellipseBilliardMap a b (α, c * Real.sin α)).1
  set dotVN := b ^ 2 * x * Real.cos α + a ^ 2 * y * Real.sin α
  set DN := (b ^ 2 * x) ^ 2 + (a ^ 2 * y) ^ 2
  have hE := ellipseImpactPoint_eq_poly ha hb hr
  have hray := ellipseImpactPoint_on_ray a b (α, c * Real.sin α)
  obtain ⟨hcos', hsin'⟩ := ellipseBilliardMap_cos_sin_reflected ha hb hr
  have hcos : Real.cos α' = Real.cos α - 2 * dotVN / DN * (b ^ 2 * x) := hcos'
  have hsin : Real.sin α' = Real.sin α - 2 * dotVN / DN * (a ^ 2 * y) := hsin'
  have hDN_ne : DN ≠ 0 := boundary_normal_norm_sq_ne_zero ha hb hE
  -- Factor `‖N‖²` and `y * dotVN` using `c² = a² - b²` and ellipse membership.
  have hDN_fac : DN = b ^ 2 * (a ^ 2 - c * x) * (a ^ 2 + c * x) := by
    dsimp [DN]
    linear_combination a ^ 2 * hE + b ^ 2 * x ^ 2 * hc
  have hydot : y * dotVN = b ^ 2 * (a ^ 2 - c * x) * Real.sin α := by
    dsimp [dotVN]
    linear_combination Real.sin α * hE - b ^ 2 * x * hray
  have hmul : DN * ((x + c) * Real.sin α' - y * Real.cos α') = 0 := by
    rw [hcos, hsin,
      show DN * ((x + c) * (Real.sin α - 2 * dotVN / DN * (a ^ 2 * y)) -
          y * (Real.cos α - 2 * dotVN / DN * (b ^ 2 * x))) =
          DN * ((x + c) * Real.sin α - y * Real.cos α) -
            2 * ((a ^ 2 - b ^ 2) * x + a ^ 2 * c) * (y * dotVN) by field_simp [hDN_ne]; ring,
      hDN_fac, hydot]
    linear_combination b ^ 2 * (a ^ 2 - c * x) * (a ^ 2 + c * x) * hray +
      2 * x * b ^ 2 * (a ^ 2 - c * x) * Real.sin α * hc
  have hzero := (mul_eq_zero.mp hmul).resolve_left hDN_ne
  rw [ellipseBilliardMap_snd]
  change x * Real.sin α' - y * Real.cos α' = -c * Real.sin α'
  linarith

/-- **Optical focal property (positive focus)**: for $0 < b \le a$ and $c = \sqrt{a^2 - b^2}$,
every ray through $(c, 0)$ reflects to a ray through $(-c, 0)$. -/
theorem ellipseBilliardMap_focus_pos {a b : ℝ} (hb : 0 < b) (hba : b ≤ a) (α : ℝ) :
    let c := Real.sqrt (a ^ 2 - b ^ 2)
    (ellipseBilliardMap a b (α, c * Real.sin α)).2 =
      -c * Real.sin (ellipseBilliardMap a b (α, c * Real.sin α)).1 :=
  ellipseBilliardMap_focus_aux (lt_of_lt_of_le hb hba) hb (Real.sq_sqrt (by nlinarith))

/-- **Optical focal property (negative focus)**: for $0 < b \le a$ and $c = \sqrt{a^2 - b^2}$,
every ray through $(-c, 0)$ reflects to a ray through $(c, 0)$. -/
theorem ellipseBilliardMap_focus_neg {a b : ℝ} (hb : 0 < b) (hba : b ≤ a) (α : ℝ) :
    let c := Real.sqrt (a ^ 2 - b ^ 2)
    (ellipseBilliardMap a b (α, -c * Real.sin α)).2 =
      c * Real.sin (ellipseBilliardMap a b (α, -c * Real.sin α)).1 := by
  have h := ellipseBilliardMap_focus_aux (c := -Real.sqrt (a ^ 2 - b ^ 2)) (α := α)
    (lt_of_lt_of_le hb hba) hb (by rw [neg_sq]; exact Real.sq_sqrt (by nlinarith))
  simpa [neg_neg] using h

/-! ### Explicit Axis Orbit Values and Fréchet Derivatives -/

/-- Major-axis evaluation: `ellipseBilliardMap a b (0, 0) = (π, 0)`. -/
theorem ellipseBilliardMap_zero {a b : ℝ} (ha : 0 < a) (hb : 0 < b) :
    ellipseBilliardMap a b (0, 0) = (Real.pi, 0) := by
  have ht : ellipseImpactTime a b (0, 0) = a := by
    rw [ellipseImpactTime_apply, confocalParam_apply]
    simp only [Real.sin_zero, Real.cos_zero, mul_zero, zero_add, one_pow, mul_one,
      zero_pow (by norm_num : 2 ≠ 0), add_zero, sub_zero, Real.sqrt_sq hb.le]
    field_simp [hb.ne']
  have hQ0 : ellipseImpactPoint a b (0, 0) 0 = a := by simp [ellipseImpactPoint_zero, ht]
  have hQ1 : ellipseImpactPoint a b (0, 0) 1 = 0 := by simp [ellipseImpactPoint_one]
  exact Prod.ext (by simp [ellipseBilliardMap_fst, hQ0, hQ1])
    (by simp [ellipseBilliardMap_snd, ellipseBilliardMap_fst, hQ0, hQ1])

/-- Major-axis evaluation at $(\pi, 0)$: `ellipseBilliardMap a b (π, 0) = (2 * π, 0)`. -/
theorem ellipseBilliardMap_pi {a b : ℝ} (ha : 0 < a) (hb : 0 < b) :
    ellipseBilliardMap a b (Real.pi, 0) = (2 * Real.pi, 0) := by
  have h := ellipseBilliardMap_add_pi a b 0 0
  rw [zero_add, ellipseBilliardMap_zero ha hb] at h
  exact h.trans (Prod.ext (by ring) rfl)

/-- Minor-axis evaluation at $(\pi / 2, 0)$: `ellipseBilliardMap a b (π / 2, 0) = (3 * π / 2, 0)`.
-/
theorem ellipseBilliardMap_pi_div_two {a b : ℝ} (ha : 0 < a) (hb : 0 < b) :
    ellipseBilliardMap a b (Real.pi / 2, 0) = (3 * Real.pi / 2, 0) := by
  have h := ellipseBilliardMap_add_pi_div_two a b 0 0
  rw [zero_add, ellipseBilliardMap_zero hb ha] at h
  exact h.trans (Prod.ext (by ring) rfl)

/-- Minor-axis evaluation at $(-\pi / 2, 0)$: `ellipseBilliardMap a b (-π / 2, 0) = (π / 2, 0)`. -/
theorem ellipseBilliardMap_neg_pi_div_two {a b : ℝ} (ha : 0 < a) (hb : 0 < b) :
    ellipseBilliardMap a b (-(Real.pi / 2), 0) = (Real.pi / 2, 0) := by
  have h := ellipseBilliardMap_add_pi a b (-(Real.pi / 2)) 0
  rw [show -(Real.pi / 2) + Real.pi = Real.pi / 2 by ring,
    ellipseBilliardMap_pi_div_two ha hb] at h
  exact Prod.ext (by linarith [congrArg Prod.fst h]) (congrArg Prod.snd h).symm

/-- Explicit Fréchet derivative of `ellipseBilliardMap a b` at $(0, 0)$. -/
theorem fderiv_ellipseBilliardMap_zero {a b : ℝ} (ha : 0 < a) (hb : 0 < b) (u v : ℝ) :
    fderiv ℝ (ellipseBilliardMap a b) (0, 0) (u, v) =
      ((2 * a ^ 2 / b ^ 2 - 1) * u - (2 * a / b ^ 2) * v,
        (2 * a - 2 * a ^ 3 / b ^ 2) * u + (2 * a ^ 2 / b ^ 2 - 1) * v) := by
  -- Step 1: specialize `T ∘ Ψ = Ψ ∘ S` to `(θ₀, α₀) = (0, 0)`.
  have hΨ0 : boundaryRayMap a b (0, 0) = (0, 0) := by simp [boundaryRayMap]
  have hS0 : boundaryReflectMap a b (0, 0) = (0, Real.pi) := by
    simp [boundaryReflectMap, boundaryReflectAngle]
  have hr : boundaryRayMap a b (0, 0) ∈ ellipsePhaseSpace a b := by
    rw [hΨ0, mem_ellipsePhaseSpace_iff, confocalParam_apply]
    simp [sq_pos_of_pos hb]
  have hg0 : 0 < b * Real.cos 0 * Real.cos 0 + a * Real.sin 0 * Real.sin 0 := by simpa
  obtain ⟨hcomp, hS10_1, hS01_1, hS01_2⟩ := fderiv_comp_boundaryRayMap ha hb hg0 hr
  rw [hΨ0, hS0] at hcomp
  -- Step 2: compute the missing partial derivative `∂_θ (boundaryReflectAngle a b) (0, 0)`.
  have hS10_2 : (fderiv ℝ (boundaryReflectMap a b) (0, 0) (1, 0)).2 = 2 * a / b := by
    have hS_diff := differentiableAt_boundaryReflectMap a b 0 0 hg0.ne'
    have hslice : HasDerivAt (fun t : ℝ ↦ (t, (0 : ℝ))) (1, 0) (0 : ℝ) :=
      (hasDerivAt_id (0 : ℝ)).prodMk (hasDerivAt_const (0 : ℝ) (0 : ℝ))
    have hnum : HasDerivAt (fun t : ℝ ↦ a * Real.sin t * Real.cos 0 -
        b * Real.cos t * Real.sin 0) a (0 : ℝ) := by
      simpa using (((Real.hasDerivAt_sin 0).const_mul a).mul_const (Real.cos 0)).fun_sub
        (((Real.hasDerivAt_cos 0).const_mul b).mul_const (Real.sin 0))
    have hden : HasDerivAt (fun t : ℝ ↦ b * Real.cos t * Real.cos 0 +
        a * Real.sin t * Real.sin 0) 0 (0 : ℝ) := by
      simpa using (((Real.hasDerivAt_cos 0).const_mul b).mul_const (Real.cos 0)).fun_add
        (((Real.hasDerivAt_sin 0).const_mul a).mul_const (Real.sin 0))
    have hq : HasDerivAt (fun t : ℝ ↦ (a * Real.sin t * Real.cos 0 -
        b * Real.cos t * Real.sin 0) /
        (b * Real.cos t * Real.cos 0 + a * Real.sin t * Real.sin 0)) (a / b) (0 : ℝ) :=
      (hnum.fun_div hden (by simpa using hb.ne')).congr_deriv (by
        simp only [Real.sin_zero, Real.cos_zero]
        field_simp [hb.ne']
        ring)
    have hθ : HasDerivAt (fun t : ℝ ↦ boundaryReflectAngle a b (t, 0)) (2 * a / b) (0 : ℝ) :=
      ((hasDerivAt_const (0 : ℝ) (0 + Real.pi)).add (hq.arctan.const_mul 2)).congr_deriv
        (by simp; ring)
    have hS2 : HasFDerivAt (fun z : ℝ × ℝ ↦ boundaryReflectAngle a b z)
        ((ContinuousLinearMap.snd ℝ ℝ ℝ).comp (fderiv ℝ (boundaryReflectMap a b) (0, 0))) (0, 0) :=
      (hasFDerivAt_snd (𝕜 := ℝ) (E := ℝ) (F := ℝ)).comp (0, 0) hS_diff.hasFDerivAt
    exact (HasFDerivAt.comp_hasDerivAt (f := fun t : ℝ ↦ (t, (0 : ℝ))) (0 : ℝ) hS2 hslice).unique
      hθ
  -- Step 3: pull `(u, v)` back through `DΨ(0, 0)` and push forward through `DΨ(0, π) ∘ DS(0, 0)`.
  set dθ := (a * u - v) / b
  have hpre : fderiv ℝ (boundaryRayMap a b) (0, 0) (dθ, u) = (u, v) := by
    rw [(hasFDerivAt_boundaryRayMap a b 0 0).fderiv]
    ext
    · simp
    · simp [dθ]; field_simp [hb.ne']; ring
  have happ := congrArg (fun L : ℝ × ℝ →L[ℝ] ℝ × ℝ ↦ L (dθ, u)) hcomp
  simp only [ContinuousLinearMap.comp_apply, hpre] at happ
  rw [happ, (hasFDerivAt_boundaryRayMap a b 0 Real.pi).fderiv]
  have hS_app : fderiv ℝ (boundaryReflectMap a b) (0, 0) (dθ, u) = (dθ, 2 * a / b * dθ - u) := by
    rw [show (dθ, u) = dθ • (1, 0) + u • (0, 1) by ext <;> simp, map_add, map_smul, map_smul]
    ext
    · simp [hS10_1, hS01_1]
    · simp [hS10_2, hS01_2]; ring
  rw [hS_app]
  ext <;> (simp [dθ]; field_simp [hb.ne']; ring)

private lemma fderiv_ellipseBilliardMap_shift (a b a' b' c : ℝ) (r : ℝ × ℝ)
    (hshift : ∀ α p : ℝ, ellipseBilliardMap a b (α + c, p) =
      ((ellipseBilliardMap a' b' (α, p)).1 + c, (ellipseBilliardMap a' b' (α, p)).2)) :
    fderiv ℝ (ellipseBilliardMap a b) (r.1 + c, r.2) = fderiv ℝ (ellipseBilliardMap a' b') r := by
  have hfun : (fun z : ℝ × ℝ ↦ ellipseBilliardMap a b (z + (c, 0))) =
      (fun z ↦ ellipseBilliardMap a' b' z + (c, 0)) := by
    funext z
    rw [show z + (c, 0) = (z.1 + c, z.2) from Prod.ext rfl (add_zero z.2), hshift]
    exact Prod.ext rfl (add_zero _).symm
  have h1 : fderiv ℝ (fun z ↦ ellipseBilliardMap a b (z + (c, 0))) r =
      fderiv ℝ (ellipseBilliardMap a b) (r + (c, 0)) := fderiv_comp_add_right (c, 0)
  have h2 : fderiv ℝ (fun z ↦ ellipseBilliardMap a' b' z + (c, 0)) r =
      fderiv ℝ (ellipseBilliardMap a' b') r := fderiv_add_const (c, 0)
  rw [← show r + (c, 0) = (r.1 + c, r.2) from Prod.ext rfl (add_zero r.2), ← h1, hfun, h2]

/-- Explicit Fréchet derivative of `ellipseBilliardMap a b` at $(\pi, 0)$. -/
theorem fderiv_ellipseBilliardMap_pi {a b : ℝ} (ha : 0 < a) (hb : 0 < b) (u v : ℝ) :
    fderiv ℝ (ellipseBilliardMap a b) (Real.pi, 0) (u, v) =
      ((2 * a ^ 2 / b ^ 2 - 1) * u - (2 * a / b ^ 2) * v,
        (2 * a - 2 * a ^ 3 / b ^ 2) * u + (2 * a ^ 2 / b ^ 2 - 1) * v) := by
  have h := fderiv_ellipseBilliardMap_shift a b a b Real.pi (0, 0) (ellipseBilliardMap_add_pi a b)
  rw [zero_add] at h
  rw [h, fderiv_ellipseBilliardMap_zero ha hb]

/-- Explicit Fréchet derivative of `ellipseBilliardMap a b` at $(\pi / 2, 0)$ ($a, b$ swapped). -/
theorem fderiv_ellipseBilliardMap_pi_div_two {a b : ℝ} (ha : 0 < a) (hb : 0 < b) (u v : ℝ) :
    fderiv ℝ (ellipseBilliardMap a b) (Real.pi / 2, 0) (u, v) =
      ((2 * b ^ 2 / a ^ 2 - 1) * u - (2 * b / a ^ 2) * v,
        (2 * b - 2 * b ^ 3 / a ^ 2) * u + (2 * b ^ 2 / a ^ 2 - 1) * v) := by
  have h := fderiv_ellipseBilliardMap_shift a b b a (Real.pi / 2) (0, 0)
    (ellipseBilliardMap_add_pi_div_two a b)
  rw [zero_add] at h
  rw [h, fderiv_ellipseBilliardMap_zero hb ha]

/-- Explicit Fréchet derivative of `ellipseBilliardMap a b` at $(-\pi / 2, 0)$. -/
theorem fderiv_ellipseBilliardMap_neg_pi_div_two {a b : ℝ} (ha : 0 < a) (hb : 0 < b) (u v : ℝ) :
    fderiv ℝ (ellipseBilliardMap a b) (-(Real.pi / 2), 0) (u, v) =
      ((2 * b ^ 2 / a ^ 2 - 1) * u - (2 * b / a ^ 2) * v,
        (2 * b - 2 * b ^ 3 / a ^ 2) * u + (2 * b ^ 2 / a ^ 2 - 1) * v) := by
  have h := fderiv_ellipseBilliardMap_shift a b a b Real.pi (-(Real.pi / 2), 0)
    (ellipseBilliardMap_add_pi a b)
  rw [show -(Real.pi / 2) + Real.pi = Real.pi / 2 by ring] at h
  rw [← h, fderiv_ellipseBilliardMap_pi_div_two ha hb]

end EllipseBilliardMap

/-! ### Concrete Billiard Reflection Witnesses -/

section Witnesses

/-- Concrete phase-space and billiard reflection witnesses on $(a, b) = (5, 3)$. -/
theorem confocal_ellipse_5_3_billiard_witness :
    (0, 0) ∈ ellipsePhaseSpace 5 3 ∧ (0, 4) ∉ ellipsePhaseSpace 5 3 ∧
      ellipseImpactPoint 5 3 (0, 0) = WithLp.toLp 2 ![5, 0] ∧
      ellipseBilliardMap 5 3 (0, 0) = (Real.pi, 0) ∧
      ellipseImpactPoint 5 3 (Real.pi / 2, 4) = WithLp.toLp 2 ![4, 9 / 5] ∧
      (ellipseBilliardMap 5 3 (Real.pi / 2, 4)).2 =
        -4 * Real.sin (ellipseBilliardMap 5 3 (Real.pi / 2, 4)).1 := by
  have h5 : (0 : ℝ) < 5 := by norm_num
  have h3 : (0 : ℝ) < 3 := by norm_num
  have h9 : Real.sqrt 9 = 3 := by rw [show (9 : ℝ) = 3 ^ 2 by norm_num, Real.sqrt_sq (by norm_num)]
  have ht0 : ellipseImpactTime 5 3 (0, 0) = 5 := by
    rw [ellipseImpactTime_apply, confocalParam_apply]
    simp only [Real.sin_zero, Real.cos_zero]
    rw [show (5 : ℝ) ^ 2 * 0 ^ 2 + 3 ^ 2 * 1 ^ 2 - 0 ^ 2 = 9 by norm_num, h9]
    norm_num
  have ht_foc : ellipseImpactTime 5 3 (Real.pi / 2, 4) = 9 / 5 := by
    rw [ellipseImpactTime_apply, confocalParam_apply]
    simp only [Real.sin_pi_div_two, Real.cos_pi_div_two]
    rw [show (5 : ℝ) ^ 2 * 1 ^ 2 + 3 ^ 2 * 0 ^ 2 - 4 ^ 2 = 9 by norm_num, h9]
    norm_num
  refine ⟨by rw [mem_ellipsePhaseSpace_iff, confocalParam_apply]; norm_num,
    by rw [mem_ellipsePhaseSpace_iff, confocalParam_apply]; norm_num,
    by ext i; fin_cases i <;> simp [ellipseImpactPoint_zero, ellipseImpactPoint_one, ht0],
    ellipseBilliardMap_zero h5 h3,
    by ext i; fin_cases i <;> simp [ellipseImpactPoint_zero, ellipseImpactPoint_one, ht_foc], ?_⟩
  have h := ellipseBilliardMap_focus_pos h3 (by norm_num : (3 : ℝ) ≤ 5) (Real.pi / 2)
  have h16 : Real.sqrt ((5 : ℝ) ^ 2 - 3 ^ 2) = 4 := by
    rw [show (5 : ℝ) ^ 2 - 3 ^ 2 = 4 ^ 2 by norm_num, Real.sqrt_sq (by norm_num)]
  simpa [h16] using h

/-- Concrete positive and negative phase-space and reflection witnesses on the unit circle. -/
theorem confocal_unitCircle_billiard_witness :
    (0, 1 / 2) ∈ ellipsePhaseSpace 1 1 ∧ (0, 2) ∉ ellipsePhaseSpace 1 1 ∧
      ellipseImpactPoint 1 1 (0, 1 / 2) = WithLp.toLp 2 ![Real.sqrt 3 / 2, -1 / 2] ∧
      ellipseBilliardMap 1 1 (0, 1 / 2) = (2 * Real.pi / 3, 1 / 2) := by
  have ht : ellipseImpactTime 1 1 (0, 1 / 2) = Real.sqrt 3 / 2 := by
    rw [ellipseImpactTime_apply, confocalParam_apply]
    simp only [Real.sin_zero, Real.cos_zero]
    rw [show (1 : ℝ) ^ 2 * 0 ^ 2 + 1 ^ 2 * 1 ^ 2 - (1 / 2) ^ 2 = 3 / 4 by norm_num,
      Real.sqrt_div (by norm_num),
      show Real.sqrt 4 = 2 by rw [show (4 : ℝ) = 2 ^ 2 by norm_num, Real.sqrt_sq (by norm_num)]]
    norm_num
  have harccos : Real.arccos (1 / 2 : ℝ) = Real.pi / 3 := by
    rw [← Real.cos_pi_div_three, Real.arccos_cos (by positivity) (by linarith [Real.pi_pos])]
  refine ⟨by rw [mem_ellipsePhaseSpace_one_iff]; norm_num,
    by rw [mem_ellipsePhaseSpace_one_iff]; norm_num, ?_, ?_⟩
  · ext i
    fin_cases i
    · change (1 / 2 : ℝ) * Real.sin 0 + ellipseImpactTime 1 1 (0, 1 / 2) * Real.cos 0 =
        Real.sqrt 3 / 2
      rw [ht]
      simp
    · change -(1 / 2 : ℝ) * Real.cos 0 + ellipseImpactTime 1 1 (0, 1 / 2) * Real.sin 0 = -1 / 2
      simp
      ring
  · rw [ellipseBilliardMap_unitCircle (by norm_num), harccos]
    exact Prod.ext (by ring) rfl

end Witnesses

end Dynamics
