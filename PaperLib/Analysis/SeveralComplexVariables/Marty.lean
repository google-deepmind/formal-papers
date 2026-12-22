/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Mathlib.Analysis.Complex.Basic
public import Mathlib.Analysis.InnerProductSpace.PiL2
public import Mathlib.Topology.UniformSpace.LocallyUniformConvergence
public import PaperLib.Analysis.SeveralComplexVariables.SphericalDerivative

import Mathlib.Analysis.Calculus.Deriv.Inv
import Mathlib.Analysis.Calculus.FDeriv.Comp
import Mathlib.Analysis.Calculus.FDeriv.Linear
import Mathlib.Analysis.Calculus.FDeriv.Mul
import Mathlib.Analysis.Calculus.MeanValue
import PaperLib.Analysis.SeveralComplexVariables.HurwitzZeroFree
import TauCeti.Analysis.Complex.UniformLimit
import TauCeti.Topology.ContinuousMap.Ascoli

/-!
# Riemann Sphere Embedding and Multivariate Marty Normal-Families Criterion

This module embeds `ℂ` into the unit sphere `S² ⊂ ℝ³` via stereographic projection
`Complex.riemannSphereMap`, proves the exact chordal distance and derivative identities relating the
sphere metric to `Complex.sphericalDeriv`, and establishes Marty's normal-families criterion in
several complex variables together with a Cantor-diagonal entire-rescaling exhaustion variant.

## Main declarations

* `Complex.riemannSphereMap`, `Complex.norm_riemannSphereMap`,
  `Complex.riemannSphereMap_mem_sphere`,
  `Complex.norm_riemannSphereMap_sub_riemannSphereMap`,
  `Complex.norm_riemannSphereMap_sub_northPole`,
  `Complex.norm_fderiv_riemannSphereMap_apply`,
  `Complex.norm_fderiv_riemannSphereMap_comp_le`: stereographic embedding `ℂ ↪ S² ⊂ ℝ³`, chordal
  distance formula, and bound `‖D(Π ∘ f)(z)‖ ≤ 2 f^♯(z)`.
* `Complex.tendstoLocallyUniformlyOn_differentiableOn`,
  `Complex.eqOn_const_of_sphericalDeriv_eq_zero`: locally uniform limits of holomorphic maps on a
  locally compact complex normed space are holomorphic, and holomorphic functions with vanishing
  spherical derivative on a connected open set are constant.
* `Complex.exists_subseq_marty_of_bounded_sphericalDeriv`: Marty's normal-families criterion on any
  open preconnected subset `U ⊆ E` with `[ProperSpace E]`.
* `Complex.exists_subseq_marty_entire_of_eventually`: Cantor-diagonal entire exhaustion version of
  Marty's criterion for sequences of holomorphic maps eventually defined on every ball.
* `Complex.not_marty_unbounded_sphericalDeriv_counterexample`: sharpness counterexample showing
  that Marty's criterion fails when spherical derivatives are unbounded on compacts.

## References

* P. V. Dovbush, *Generalization of Lohwater-Pommerenke's Theorem*, arXiv:2303.10246 (2023)
  (source licensed under CC BY 4.0).
-/

@[expose] public section

open Filter Metric Set
open scoped Topology

namespace Complex

section RiemannSphere

/-- Stereographic projection embedding `ℂ ↪ S² ⊂ ℝ³ = EuclideanSpace ℝ (Fin 3)`, sending
`∞` to `!₂[1, 0, 0]` and `0` to `!₂[-1, 0, 0]`. -/
noncomputable def riemannSphereMap (w : ℂ) : EuclideanSpace ℝ (Fin 3) :=
  !₂[(‖w‖ ^ 2 - 1) / (‖w‖ ^ 2 + 1), (2 * w.re) / (‖w‖ ^ 2 + 1), (2 * w.im) / (‖w‖ ^ 2 + 1)]

theorem riemannSphereMap_apply_zero (w : ℂ) :
    riemannSphereMap w 0 = (‖w‖ ^ 2 - 1) / (‖w‖ ^ 2 + 1) :=
  rfl

theorem riemannSphereMap_apply_one (w : ℂ) :
    riemannSphereMap w 1 = (2 * w.re) / (‖w‖ ^ 2 + 1) :=
  rfl

theorem riemannSphereMap_apply_two (w : ℂ) :
    riemannSphereMap w 2 = (2 * w.im) / (‖w‖ ^ 2 + 1) :=
  rfl

private lemma euclidean3_norm_sq (x : EuclideanSpace ℝ (Fin 3)) :
    ‖x‖ ^ 2 = x 0 ^ 2 + x 1 ^ 2 + x 2 ^ 2 := by
  simp only [EuclideanSpace.norm_sq_eq, Real.norm_eq_abs, sq_abs, Fin.sum_univ_three]

private lemma euclidean3_dist_sq (x y : EuclideanSpace ℝ (Fin 3)) :
    ‖x - y‖ ^ 2 = (x 0 - y 0) ^ 2 + (x 1 - y 1) ^ 2 + (x 2 - y 2) ^ 2 := by
  simpa using euclidean3_norm_sq (x - y)

private lemma complex_norm_sq_re_im (w : ℂ) : ‖w‖ ^ 2 = w.re ^ 2 + w.im ^ 2 := by
  rw [← Complex.normSq_eq_norm_sq, Complex.normSq_apply]
  ring

/-- `Complex.riemannSphereMap` takes values in the unit sphere of `EuclideanSpace ℝ (Fin 3)`. -/
@[simp]
theorem norm_riemannSphereMap (w : ℂ) : ‖riemannSphereMap w‖ = 1 := by
  have hden : ‖w‖ ^ 2 + 1 ≠ 0 := by positivity
  have hsq : ‖riemannSphereMap w‖ ^ 2 = 1 := by
    rw [euclidean3_norm_sq]
    simp only [riemannSphereMap_apply_zero, riemannSphereMap_apply_one, riemannSphereMap_apply_two]
    have hw := complex_norm_sq_re_im w
    field_simp [hden]
    rw [hw]
    ring
  nlinarith [norm_nonneg (riemannSphereMap w)]

/-- `Complex.riemannSphereMap w` lies in the unit sphere of `EuclideanSpace ℝ (Fin 3)`. -/
theorem riemannSphereMap_mem_sphere (w : ℂ) :
    riemannSphereMap w ∈ Metric.sphere (0 : EuclideanSpace ℝ (Fin 3)) 1 := by
  simp

/-- **Exact chordal distance on the Riemann sphere**:
`‖Π(z) - Π(w)‖ = 2 * ‖z - w‖ / √((1 + ‖z‖ ^ 2) * (1 + ‖w‖ ^ 2))`. -/
theorem norm_riemannSphereMap_sub_riemannSphereMap (z w : ℂ) :
    ‖riemannSphereMap z - riemannSphereMap w‖ =
      2 * ‖z - w‖ / Real.sqrt ((1 + ‖z‖ ^ 2) * (1 + ‖w‖ ^ 2)) := by
  have hz : ‖z‖ ^ 2 + 1 ≠ 0 := by positivity
  have hw : ‖w‖ ^ 2 + 1 ≠ 0 := by positivity
  have hsq : ‖riemannSphereMap z - riemannSphereMap w‖ ^ 2 =
      (2 * ‖z - w‖ / Real.sqrt ((1 + ‖z‖ ^ 2) * (1 + ‖w‖ ^ 2))) ^ 2 := by
    rw [euclidean3_dist_sq]
    simp only [riemannSphereMap_apply_zero, riemannSphereMap_apply_one, riemannSphereMap_apply_two]
    rw [div_pow, mul_pow, Real.sq_sqrt (by positivity), complex_norm_sq_re_im (z - w),
      Complex.sub_re, Complex.sub_im]
    have hzr := complex_norm_sq_re_im z
    have hwr := complex_norm_sq_re_im w
    field_simp [hz, hw]
    rw [hzr, hwr]
    ring
  have hpos1 : 0 ≤ ‖riemannSphereMap z - riemannSphereMap w‖ := norm_nonneg _
  have hpos2 : 0 ≤ 2 * ‖z - w‖ / Real.sqrt ((1 + ‖z‖ ^ 2) * (1 + ‖w‖ ^ 2)) := by positivity
  nlinarith

/-- **Chordal distance to the north pole `!₂[1, 0, 0]`**:
`‖Π(w) - !₂[1, 0, 0]‖ = 2 / √(1 + ‖w‖ ^ 2)`. -/
theorem norm_riemannSphereMap_sub_northPole (w : ℂ) :
    ‖riemannSphereMap w - !₂[1, 0, 0]‖ = 2 / Real.sqrt (1 + ‖w‖ ^ 2) := by
  have hw : ‖w‖ ^ 2 + 1 ≠ 0 := by positivity
  have hsq : ‖riemannSphereMap w - !₂[1, 0, 0]‖ ^ 2 = (2 / Real.sqrt (1 + ‖w‖ ^ 2)) ^ 2 := by
    rw [euclidean3_dist_sq]
    simp only [riemannSphereMap_apply_zero, riemannSphereMap_apply_one, riemannSphereMap_apply_two,
      Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val]
    rw [div_pow, Real.sq_sqrt (by positivity)]
    have hwr := complex_norm_sq_re_im w
    field_simp [hw]
    nlinarith [hwr]
  have hpos1 : 0 ≤ ‖riemannSphereMap w - !₂[1, 0, 0]‖ := norm_nonneg _
  have hpos2 : 0 ≤ 2 / Real.sqrt (1 + ‖w‖ ^ 2) := by positivity
  nlinarith

/-- The zeroth coordinate of `Complex.riemannSphereMap w` is bounded below by `-1`. -/
theorem riemannSphereMap_apply_zero_ge_neg_one (w : ℂ) :
    -1 ≤ riemannSphereMap w 0 := by
  rw [riemannSphereMap_apply_zero, le_div_iff₀ (by positivity)]
  nlinarith [sq_nonneg ‖w‖]

/-- The zeroth coordinate of `Complex.riemannSphereMap w` is strictly less than `1`. -/
theorem riemannSphereMap_apply_zero_lt_one (w : ℂ) :
    riemannSphereMap w 0 < 1 := by
  rw [riemannSphereMap_apply_zero, div_lt_one (by positivity)]
  linarith

/-- `Complex.riemannSphereMap w` equals the south pole `!₂[-1, 0, 0]` if and only if `w = 0`. -/
theorem riemannSphereMap_eq_southPole_iff (w : ℂ) :
    riemannSphereMap w = !₂[-1, 0, 0] ↔ w = 0 := by
  constructor
  · intro h
    have h1 := congrFun (congrArg (fun x : EuclideanSpace ℝ (Fin 3) ↦ (x : Fin 3 → ℝ)) h) 1
    have h2 := congrFun (congrArg (fun x : EuclideanSpace ℝ (Fin 3) ↦ (x : Fin 3 → ℝ)) h) 2
    simp only [riemannSphereMap_apply_one, riemannSphereMap_apply_two, Matrix.cons_val_one,
      Matrix.cons_val] at h1 h2
    have hden : ‖w‖ ^ 2 + 1 ≠ 0 := by positivity
    rw [div_eq_zero_iff, or_iff_left hden] at h1 h2
    exact Complex.ext (by simp; linarith) (by simp; linarith)
  · rintro rfl
    ext i
    fin_cases i <;> simp [riemannSphereMap]

private noncomputable def riemannSphereInvNorth (x : EuclideanSpace ℝ (Fin 3)) : ℂ :=
  ((x 1 / (1 - x 0) : ℝ) : ℂ) + ((x 2 / (1 - x 0) : ℝ) : ℂ) * Complex.I

private noncomputable def riemannSphereInvSouth (x : EuclideanSpace ℝ (Fin 3)) : ℂ :=
  ((x 1 / (1 + x 0) : ℝ) : ℂ) + ((-x 2 / (1 + x 0) : ℝ) : ℂ) * Complex.I

private lemma riemannSphereInvNorth_riemannSphereMap (w : ℂ) :
    riemannSphereInvNorth (riemannSphereMap w) = w := by
  have hden : ‖w‖ ^ 2 + 1 ≠ 0 := by positivity
  have hsub : 1 - riemannSphereMap w 0 = 2 / (‖w‖ ^ 2 + 1) := by
    rw [riemannSphereMap_apply_zero]
    field_simp [hden]
    ring
  apply Complex.ext <;>
    simp only [riemannSphereInvNorth, riemannSphereMap_apply_one, riemannSphereMap_apply_two,
      hsub, Complex.add_re, Complex.ofReal_re, Complex.mul_re, Complex.I_re, Complex.ofReal_im,
      Complex.I_im, mul_zero, sub_zero, add_zero, Complex.add_im, Complex.mul_im, mul_one,
      zero_add] <;>
    field_simp [hden]

private lemma riemannSphereInvSouth_riemannSphereMap {w : ℂ} (hw : w ≠ 0) :
    riemannSphereInvSouth (riemannSphereMap w) = w⁻¹ := by
  have hw2 : ‖w‖ ^ 2 ≠ 0 := pow_ne_zero 2 (norm_ne_zero_iff.mpr hw)
  have hden : ‖w‖ ^ 2 + 1 ≠ 0 := by positivity
  have hadd : 1 + riemannSphereMap w 0 = 2 * ‖w‖ ^ 2 / (‖w‖ ^ 2 + 1) := by
    rw [riemannSphereMap_apply_zero]
    field_simp [hden]
    ring
  apply Complex.ext <;>
    simp only [riemannSphereInvSouth, riemannSphereMap_apply_one, riemannSphereMap_apply_two,
      hadd, Complex.add_re, Complex.ofReal_re, Complex.mul_re, Complex.I_re, Complex.ofReal_im,
      Complex.I_im, mul_zero, sub_zero, add_zero, Complex.add_im, Complex.mul_im, mul_one,
      zero_add, Complex.inv_re, Complex.inv_im, Complex.normSq_eq_norm_sq] <;>
    field_simp [hw2, hden]

private lemma continuousOn_riemannSphereInvNorth :
    ContinuousOn riemannSphereInvNorth {x : EuclideanSpace ℝ (Fin 3) | x 0 < 1} := by
  have hcoord (i : Fin 3) : Continuous (fun x : EuclideanSpace ℝ (Fin 3) ↦ x i) :=
    PiLp.continuous_apply 2 (fun _ : Fin 3 ↦ ℝ) i
  have hu : ContinuousOn (fun x : EuclideanSpace ℝ (Fin 3) ↦ x 1 / (1 - x 0))
      {x : EuclideanSpace ℝ (Fin 3) | x 0 < 1} :=
    ContinuousOn.div (hcoord 1).continuousOn (continuous_const.sub (hcoord 0)).continuousOn
      fun x hx ↦ sub_ne_zero.mpr (ne_of_gt hx)
  have hv : ContinuousOn (fun x : EuclideanSpace ℝ (Fin 3) ↦ x 2 / (1 - x 0))
      {x : EuclideanSpace ℝ (Fin 3) | x 0 < 1} :=
    ContinuousOn.div (hcoord 2).continuousOn (continuous_const.sub (hcoord 0)).continuousOn
      fun x hx ↦ sub_ne_zero.mpr (ne_of_gt hx)
  exact (Complex.continuous_ofReal.comp_continuousOn hu).add
    ((Complex.continuous_ofReal.comp_continuousOn hv).mul continuousOn_const)

private lemma hasFDerivAt_riemannSphereMap (w : ℂ) :
    ∃ L : ℂ →L[ℝ] EuclideanSpace ℝ (Fin 3),
      HasFDerivAt riemannSphereMap L w ∧
        ∀ u : ℂ, ‖L u‖ = 2 * ‖u‖ / (1 + ‖w‖ ^ 2) := by
  let denom : ℂ → ℝ := fun z ↦ ‖z‖ ^ 2 + 1
  have hdenom_pos : ∀ z : ℂ, 0 < denom z := fun z ↦ by positivity
  have hre : HasFDerivAt (fun z : ℂ ↦ z.re) Complex.reCLM w := Complex.reCLM.hasFDerivAt
  have him : HasFDerivAt (fun z : ℂ ↦ z.im) Complex.imCLM w := Complex.imCLM.hasFDerivAt
  have hnormsq_eq : (fun z : ℂ ↦ ‖z‖ ^ 2) = fun z : ℂ ↦ z.re * z.re + z.im * z.im := by
    ext z; rw [complex_norm_sq_re_im]; ring
  let dnormSq : ℂ →L[ℝ] ℝ := (2 * w.re) • Complex.reCLM + (2 * w.im) • Complex.imCLM
  have hnormsq_der : HasFDerivAt (fun z : ℂ ↦ ‖z‖ ^ 2) dnormSq w := by
    rw [hnormsq_eq]
    refine ((hre.mul hre).add (him.mul him)).congr_fderiv ?_
    ext z
    simp [dnormSq]
    ring
  have hden_der : HasFDerivAt denom dnormSq w := hnormsq_der.add_const (1 : ℝ)
  let dinv : ℂ →L[ℝ] ℝ :=
    (ContinuousLinearMap.toSpanSingleton ℝ (-(denom w ^ 2)⁻¹)).comp dnormSq
  have hden_inv : HasFDerivAt (fun z ↦ (denom z)⁻¹) dinv w :=
    (hasFDerivAt_inv (hdenom_pos w).ne').comp w hden_der
  have hnum0 : HasFDerivAt (fun z : ℂ ↦ ‖z‖ ^ 2 - 1) dnormSq w := hnormsq_der.sub_const (1 : ℝ)
  have hnum1 : HasFDerivAt (fun z : ℂ ↦ 2 * z.re) ((2 : ℝ) • Complex.reCLM) w := by
    simpa using hre.const_mul (2 : ℝ)
  have hnum2 : HasFDerivAt (fun z : ℂ ↦ 2 * z.im) ((2 : ℝ) • Complex.imCLM) w := by
    simpa using him.const_mul (2 : ℝ)
  let L₀ : ℂ →L[ℝ] ℝ := (‖w‖ ^ 2 - 1) • dinv + (denom w)⁻¹ • dnormSq
  let L₁ : ℂ →L[ℝ] ℝ := (2 * w.re) • dinv + (denom w)⁻¹ • ((2 : ℝ) • Complex.reCLM)
  let L₂ : ℂ →L[ℝ] ℝ := (2 * w.im) • dinv + (denom w)⁻¹ • ((2 : ℝ) • Complex.imCLM)
  let q0 := fun z : ℂ ↦ (‖z‖ ^ 2 - 1) * (denom z)⁻¹
  let q1 := fun z : ℂ ↦ (2 * z.re) * (denom z)⁻¹
  let q2 := fun z : ℂ ↦ (2 * z.im) * (denom z)⁻¹
  have hq0 : HasFDerivAt q0 L₀ w := hnum0.mul hden_inv
  have hq1 : HasFDerivAt q1 L₁ w := hnum1.mul hden_inv
  have hq2 : HasFDerivAt q2 L₂ w := hnum2.mul hden_inv
  let Lpi : ℂ →L[ℝ] Fin 3 → ℝ := ContinuousLinearMap.pi ![L₀, L₁, L₂]
  have hpi : HasFDerivAt (fun z : ℂ ↦ ![q0 z, q1 z, q2 z]) Lpi w := by
    rw [hasFDerivAt_pi]
    intro i
    fin_cases i
    · simpa [Lpi] using hq0
    · simpa [Lpi] using hq1
    · simpa [Lpi] using hq2
  let e := (EuclideanSpace.equiv (Fin 3) ℝ).symm.toContinuousLinearMap
  refine ⟨e.comp Lpi, ?_, fun u ↦ ?_⟩
  · have hfun : riemannSphereMap = fun z ↦ e ![q0 z, q1 z, q2 z] := by
      ext z i
      fin_cases i <;> rfl
    rw [hfun]
    exact e.hasFDerivAt.comp w hpi
  · have hden_sq : 0 < 1 + ‖w‖ ^ 2 := by positivity
    have hsq : ‖(e.comp Lpi) u‖ ^ 2 = (2 * ‖u‖ / (1 + ‖w‖ ^ 2)) ^ 2 := by
      rw [ContinuousLinearMap.comp_apply]
      have h0 : e (Lpi u) 0 = L₀ u := rfl
      have h1 : e (Lpi u) 1 = L₁ u := rfl
      have h2 : e (Lpi u) 2 = L₂ u := rfl
      rw [euclidean3_norm_sq, h0, h1, h2, div_pow, mul_pow, complex_norm_sq_re_im u]
      have hwr := complex_norm_sq_re_im w
      have hwden : denom w = 1 + ‖w‖ ^ 2 := by dsimp [denom]; ring
      simp only [L₀, L₁, L₂, dinv, dnormSq, add_apply,
        smul_apply, ContinuousLinearMap.comp_apply,
        ContinuousLinearMap.toSpanSingleton_apply, Complex.reCLM_apply, Complex.imCLM_apply,
        smul_eq_mul, hwden]
      field_simp [hden_sq.ne']
      rw [hwr]
      ring
    have hnn1 : 0 ≤ ‖(e.comp Lpi) u‖ := norm_nonneg _
    have hnn2 : 0 ≤ 2 * ‖u‖ / (1 + ‖w‖ ^ 2) := by positivity
    nlinarith

/-- Differentiability and exact tangent-norm formula for `Complex.riemannSphereMap`. -/
theorem norm_fderiv_riemannSphereMap_apply (w u : ℂ) :
    DifferentiableAt ℝ riemannSphereMap w ∧
      ‖fderiv ℝ riemannSphereMap w u‖ = 2 * ‖u‖ / (1 + ‖w‖ ^ 2) := by
  obtain ⟨L, hL, hnorm⟩ := hasFDerivAt_riemannSphereMap w
  exact ⟨hL.differentiableAt, by rw [hL.fderiv]; exact hnorm u⟩

/-- **Chordal derivative bound**: for any complex normed space `E` and `f : E → ℂ` complex
differentiable at `z`, `‖fderiv ℝ (riemannSphereMap ∘ f) z‖ ≤ 2 * sphericalDeriv f z`. -/
theorem norm_fderiv_riemannSphereMap_comp_le {E : Type*} [NormedAddCommGroup E] [NormedSpace ℂ E]
    {f : E → ℂ} {z : E} (hf : DifferentiableAt ℂ f z) :
    ‖fderiv ℝ (riemannSphereMap ∘ f) z‖ ≤ 2 * sphericalDeriv f z := by
  obtain ⟨L, hL, hnorm⟩ := hasFDerivAt_riemannSphereMap (f z)
  have hfR : HasFDerivAt f ((fderiv ℂ f z).restrictScalars ℝ) z :=
    (hf.hasFDerivAt).restrictScalars ℝ
  have hcomp : HasFDerivAt (riemannSphereMap ∘ f)
      (L.comp ((fderiv ℂ f z).restrictScalars ℝ)) z := hL.comp z hfR
  rw [hcomp.fderiv, sphericalDeriv_def]
  refine ContinuousLinearMap.opNorm_le_bound _ (by positivity) fun v ↦ ?_
  simp only [ContinuousLinearMap.comp_apply, ContinuousLinearMap.coe_restrictScalars']
  rw [hnorm (fderiv ℂ f z v)]
  have hle := (fderiv ℂ f z).le_opNorm v
  have hden : 0 < 1 + ‖f z‖ ^ 2 := by positivity
  calc
    2 * ‖(fderiv ℂ f z) v‖ / (1 + ‖f z‖ ^ 2)
      ≤ 2 * (‖fderiv ℂ f z‖ * ‖v‖) / (1 + ‖f z‖ ^ 2) :=
        div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_left hle (by positivity)) hden.le
    _ = 2 * (‖fderiv ℂ f z‖ / (1 + ‖f z‖ ^ 2)) * ‖v‖ := by ring

end RiemannSphere

section HolomorphicLimits

variable {E F κ : Type*} [NormedAddCommGroup E] [NormedSpace ℂ E]
  [NormedAddCommGroup F] [NormedSpace ℂ F]

/-- **Locally uniform limits of multivariate holomorphic maps are holomorphic** on any locally
compact complex normed space `E`. -/
theorem tendstoLocallyUniformlyOn_differentiableOn [LocallyCompactSpace E] [CompleteSpace F]
    {l : Filter κ} [l.NeBot] {F_seq : κ → E → F} {g : E → F} {U : Set E}
    (hconv : TendstoLocallyUniformlyOn F_seq g l U)
    (hF : ∀ᶠ i in l, DifferentiableOn ℂ (F_seq i) U) (hU : IsOpen U) :
    DifferentiableOn ℂ g U := by
  intro x hx
  obtain ⟨K, hKc, hxK, hKU⟩ := exists_compact_subset hU hx
  have hK_unif : TendstoUniformlyOn F_seq g l K :=
    (tendstoLocallyUniformlyOn_iff_forall_isCompact hU).mp hconv K hKU hKc
  obtain ⟨r, hr, hball⟩ := Metric.mem_nhds_iff.mp (isOpen_interior.mem_nhds hxK)
  have hsub : ball x r ⊆ K := hball.trans interior_subset
  have hdiff_ball : DifferentiableOn ℂ g (ball x r) :=
    (hK_unif.mono hsub).differentiableOn
      (hF.mono fun i hi ↦ hi.mono (hsub.trans hKU)) isOpen_ball
  exact (hdiff_ball.differentiableAt
    (isOpen_ball.mem_nhds (mem_ball_self hr))).differentiableWithinAt

/-- If `g : E → ℂ` is holomorphic on an open preconnected set `U` and its spherical derivative
vanishes everywhere on `U`, then `g` is constant on `U`. -/
theorem eqOn_const_of_sphericalDeriv_eq_zero {U : Set E} (hU : IsOpen U)
    (hconn : IsPreconnected U) {g : E → ℂ} (hg : DifferentiableOn ℂ g U)
    (hzero : ∀ z ∈ U, sphericalDeriv g z = 0) :
    ∃ c : ℂ, ∀ z ∈ U, g z = c :=
  hU.exists_is_const_of_fderiv_eq_zero hconn hg fun {z} hz ↦
    (sphericalDeriv_eq_zero_iff g z).mp (hzero z hz)

end HolomorphicLimits

section MartyCriterion

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℂ E]

private lemma equicontinuousOn_riemannSphereMap_comp [ProperSpace E] {U : Set E} (hU : IsOpen U)
    {f : ℕ → E → ℂ} (hf : ∀ n, DifferentiableOn ℂ (f n) U)
    (hbd : ∀ K ⊆ U, IsCompact K → ∃ M : ℝ, ∀ n, ∀ z ∈ K, sphericalDeriv (f n) z ≤ M) :
    EquicontinuousOn (fun n ↦ riemannSphereMap ∘ f n) U := by
  intro z₀ hz₀
  refine EquicontinuousAt.equicontinuousWithinAt ?_ U
  obtain ⟨r, hr, hball⟩ := Metric.isOpen_iff.mp hU z₀ hz₀
  obtain ⟨M, hM⟩ := hbd (closedBall z₀ (r / 2))
    (closedBall_subset_ball (by linarith) |>.trans hball) (isCompact_closedBall z₀ (r / 2))
  have hM0 : 0 ≤ M :=
    le_trans (sphericalDeriv_nonneg _ _) (hM 0 z₀ (mem_closedBall_self (by positivity)))
  refine Metric.equicontinuousAt_of_continuity_modulus (fun z ↦ 2 * M * dist z₀ z) ?_
    (fun n ↦ riemannSphereMap ∘ f n) ?_
  · have hcont : Continuous fun z : E ↦ 2 * M * dist z₀ z :=
      continuous_const.mul (continuous_const.dist continuous_id)
    simpa using hcont.tendsto z₀
  · filter_upwards [ball_mem_nhds z₀ (half_pos hr)] with z hz n
    have hsub : ball z₀ (r / 2) ⊆ U :=
      (ball_subset_closedBall.trans (closedBall_subset_ball (by linarith))).trans hball
    have hdiff : ∀ x ∈ ball z₀ (r / 2), DifferentiableAt ℝ (riemannSphereMap ∘ f n) x := by
      intro x hx
      have hfx := (hf n x (hsub hx)).differentiableAt (hU.mem_nhds (hsub hx))
      exact (norm_fderiv_riemannSphereMap_apply (f n x) 0).1.comp x (hfx.restrictScalars ℝ)
    have hnorm_le : ∀ x ∈ ball z₀ (r / 2), ‖fderiv ℝ (riemannSphereMap ∘ f n) x‖ ≤ 2 * M := by
      intro x hx
      have hfx := (hf n x (hsub hx)).differentiableAt (hU.mem_nhds (hsub hx))
      exact (norm_fderiv_riemannSphereMap_comp_le hfx).trans
        (mul_le_mul_of_nonneg_left (hM n x (ball_subset_closedBall hx)) (by positivity))
    have hmv := (convex_ball z₀ (r / 2)).norm_image_sub_le_of_norm_fderiv_le hdiff hnorm_le
      hz (mem_ball_self (half_pos hr))
    simpa [dist_eq_norm] using hmv

private lemma exists_subseq_sphere_limit [ProperSpace E] {U : Set E} (hU : IsOpen U)
    {f : ℕ → E → ℂ} (hf : ∀ n, DifferentiableOn ℂ (f n) U)
    (hbd : ∀ K ⊆ U, IsCompact K → ∃ M : ℝ, ∀ n, ∀ z ∈ K, sphericalDeriv (f n) z ≤ M) :
    ∃ φ : ℕ → ℕ, ∃ H : E → EuclideanSpace ℝ (Fin 3),
      StrictMono φ ∧ ContinuousOn H U ∧ (∀ z ∈ U, H z ∈ Metric.sphere 0 1) ∧
        TendstoLocallyUniformlyOn (fun k ↦ riemannSphereMap ∘ f (φ k)) H atTop U := by
  classical
  have : LocallyCompactSpace U := hU.locallyCompactSpace
  let Fsph : ℕ → C(U, EuclideanSpace ℝ (Fin 3)) := fun n ↦
    ⟨U.domRestrict (riemannSphereMap ∘ f n),
      ((equicontinuousOn_riemannSphereMap_comp hU hf hbd).continuousOn n).domRestrict⟩
  have heq : Equicontinuous fun n ↦ ⇑(Fsph n) :=
    (equicontinuous_restrict_iff (fun n ↦ riemannSphereMap ∘ f n)).mpr
      (equicontinuousOn_riemannSphereMap_comp hU hf hbd)
  have hcpt : IsCompact (closure (range Fsph)) :=
    ArzelaAscoli.isCompact_closure_range_of_equicontinuous heq fun x ↦
      ⟨Metric.sphere 0 1, isCompact_sphere 0 1, fun n ↦ riemannSphereMap_mem_sphere (f n x)⟩
  obtain ⟨H0, -, φ, hφ, hlim⟩ := hcpt.tendsto_subseq (x := Fsph) fun n ↦ subset_closure ⟨n, rfl⟩
  let H : E → EuclideanSpace ℝ (Fin 3) := fun z ↦ if hz : z ∈ U then H0 ⟨z, hz⟩ else 0
  have hH_res : (H ∘ (Subtype.val : U → E)) = fun x : U ↦ H0 x := by
    funext x
    simp [H, x.property]
  have hconv : TendstoLocallyUniformlyOn (fun k ↦ riemannSphereMap ∘ f (φ k)) H atTop U := by
    rw [tendstoLocallyUniformlyOn_iff_tendstoLocallyUniformly_comp_coe, hH_res]
    exact ContinuousMap.tendsto_iff_tendstoLocallyUniformly.mp hlim
  have hcont : ContinuousOn H U := hconv.continuousOn <|
    Frequently.of_forall fun k ↦
      (equicontinuousOn_riemannSphereMap_comp hU hf hbd).continuousOn (φ k)
  have hsphere : ∀ z ∈ U, H z ∈ Metric.sphere (0 : EuclideanSpace ℝ (Fin 3)) 1 := fun z hz ↦
    isClosed_sphere.mem_of_tendsto (hconv.tendsto_at hz)
      (Eventually.of_forall fun k ↦ riemannSphereMap_mem_sphere (f (φ k) z))
  exact ⟨φ, H, hφ, hcont, hsphere, hconv⟩

private lemma hurwitz_sphere_limit_dichotomy [ProperSpace E] {U : Set E} (hU : IsOpen U)
    (hconn : IsPreconnected U) {F_sub : ℕ → E → ℂ} {H : E → EuclideanSpace ℝ (Fin 3)}
    (hF : ∀ z ∈ U, ∃ r > 0, ball z r ⊆ U ∧ ∀ᶠ k in atTop, DifferentiableOn ℂ (F_sub k) (ball z r))
    (hH_cont : ContinuousOn H U)
    (hH_sph : ∀ z ∈ U, H z ∈ Metric.sphere (0 : EuclideanSpace ℝ (Fin 3)) 1)
    (hconv : TendstoLocallyUniformlyOn (fun k ↦ riemannSphereMap ∘ F_sub k) H atTop U) :
    (∃ g : E → ℂ, DifferentiableOn ℂ g U ∧ TendstoLocallyUniformlyOn F_sub g atTop U) ∨
      (∀ M : ℝ, ∀ K ⊆ U, IsCompact K → ∀ᶠ k in atTop, ∀ z ∈ K, M ≤ ‖F_sub k z‖) := by
  have hcoord : ∀ i : Fin 3, Continuous (fun x : EuclideanSpace ℝ (Fin 3) ↦ x i) :=
    fun i ↦ PiLp.continuous_apply 2 (fun _ : Fin 3 ↦ ℝ) i
  let A : Set E := {z ∈ U | H z = !₂[1, 0, 0]}
  let B : Set E := {z ∈ U | H z ≠ !₂[1, 0, 0]}
  have hA_open : IsOpen A := by
    rw [Metric.isOpen_iff]
    intro z₀ ⟨hz₀, hHz₀⟩
    obtain ⟨r₀, hr₀, hball₀, hF₀⟩ := hF z₀ hz₀
    have hH0 : (H z₀ 0 : ℝ) = 1 := by simp [hHz₀]
    have hcont0 : ContinuousWithinAt (fun z ↦ (H z 0 : ℝ)) U z₀ :=
      ((hcoord 0).continuousAt).comp_continuousWithinAt (hH_cont z₀ hz₀)
    obtain ⟨r₁, hr₁, hr₁U⟩ := Metric.mem_nhdsWithin_iff.mp
      (hcont0.eventually (lt_mem_nhds (by linarith [hH0] : (1 / 2 : ℝ) < H z₀ 0)))
    let r : ℝ := min r₀ r₁
    have hr : 0 < r := lt_min hr₀ hr₁
    have hKsub : closedBall z₀ (r / 2) ⊆ U :=
      (closedBall_subset_ball (by linarith [min_le_left r₀ r₁])).trans hball₀
    have hK_H : ∀ z ∈ closedBall z₀ (r / 2), (1 / 2 : ℝ) < H z 0 := fun z hz ↦
      hr₁U ⟨closedBall_subset_ball (by linarith [min_le_right r₀ r₁]) hz, hKsub hz⟩
    have hunif : TendstoUniformlyOn (fun k ↦ riemannSphereMap ∘ F_sub k) H atTop
        (closedBall z₀ (r / 2)) :=
      (tendstoLocallyUniformlyOn_iff_forall_isCompact hU).mp hconv _ hKsub
        (isCompact_closedBall z₀ (r / 2))
    have hev_pos : ∀ᶠ k in atTop, ∀ z ∈ ball z₀ (r / 2),
        (1 / 4 : ℝ) < riemannSphereMap (F_sub k z) 0 := by
      filter_upwards [Metric.tendstoUniformlyOn_iff.mp hunif (1 / 4) (by norm_num)] with k hk z hz
      have hd := hk z (ball_subset_closedBall hz)
      have hc0 : |(H z 0 : ℝ) - riemannSphereMap (F_sub k z) 0| < 1 / 4 := by
        calc
          |(H z 0 : ℝ) - riemannSphereMap (F_sub k z) 0|
            = ‖(H z - riemannSphereMap (F_sub k z)) 0‖ := rfl
          _ ≤ ‖H z - riemannSphereMap (F_sub k z)‖ := PiLp.norm_apply_le _ 0
          _ < 1 / 4 := hd
      linarith [(abs_lt.mp hc0).2, hK_H z (ball_subset_closedBall hz)]
    have hev_nz : ∀ᶠ k in atTop, ∀ z ∈ ball z₀ (r / 2), F_sub k z ≠ 0 := by
      filter_upwards [hev_pos] with k hk z hz hzero
      have h0 := hk z hz
      rw [hzero, riemannSphereMap_apply_zero, norm_zero] at h0
      norm_num at h0
    have hev_diff : ∀ᶠ k in atTop,
        DifferentiableOn ℂ (fun z ↦ (F_sub k z)⁻¹) (ball z₀ (r / 2)) := by
      filter_upwards [hF₀, hev_nz] with k hFk hnz z hz
      exact (hFk.mono (ball_subset_ball (by linarith [min_le_left r₀ r₁])) z hz).inv (hnz z hz)
    let C : Set (EuclideanSpace ℝ (Fin 3)) :=
      {x : EuclideanSpace ℝ (Fin 3) | ‖x‖ ≤ 1 ∧ (1 / 4 : ℝ) ≤ x 0}
    have hC_cpt : IsCompact C := by
      refine (isCompact_closedBall (0 : EuclideanSpace ℝ (Fin 3)) 1).of_isClosed_subset ?_
        (fun x hx ↦ mem_closedBall_zero_iff.mpr hx.1)
      exact isClosed_le continuous_norm continuous_const |>.inter
        (isClosed_le continuous_const (hcoord 0))
    have hS_cont : ContinuousOn riemannSphereInvSouth C := by
      have hu : ContinuousOn (fun x : EuclideanSpace ℝ (Fin 3) ↦ x 1 / (1 + x 0)) C :=
        ContinuousOn.div (hcoord 1).continuousOn (continuous_const.add (hcoord 0)).continuousOn
          fun x hx ↦ by linarith [(hx.2 : (1 / 4 : ℝ) ≤ x 0)]
      have hv : ContinuousOn (fun x : EuclideanSpace ℝ (Fin 3) ↦ -x 2 / (1 + x 0)) C :=
        ContinuousOn.div (hcoord 2).neg.continuousOn (continuous_const.add (hcoord 0)).continuousOn
          fun x hx ↦ by linarith [(hx.2 : (1 / 4 : ℝ) ≤ x 0)]
      exact (Complex.continuous_ofReal.comp_continuousOn hu).add
        ((Complex.continuous_ofReal.comp_continuousOn hv).mul continuousOn_const)
    have hS_unif : UniformContinuousOn riemannSphereInvSouth C :=
      hC_cpt.uniformContinuousOn_of_continuous hS_cont
    have hunif_inv : TendstoUniformlyOn (fun k z ↦ (F_sub k z)⁻¹)
        (riemannSphereInvSouth ∘ H) atTop (ball z₀ (r / 2)) := by
      have hmaps_lim : MapsTo H (ball z₀ (r / 2)) C := fun z hz ↦
        ⟨(mem_sphere_zero_iff_norm.mp (hH_sph z (hKsub (ball_subset_closedBall hz)))).le,
          (hK_H z (ball_subset_closedBall hz)).le.trans' (by norm_num)⟩
      have hev_maps : ∀ᶠ k in atTop, MapsTo (riemannSphereMap ∘ F_sub k) (ball z₀ (r / 2)) C := by
        filter_upwards [hev_pos] with k hk z hz
        exact ⟨(norm_riemannSphereMap _).le, (hk z hz).le⟩
      have hunif_sph := hunif.mono ball_subset_closedBall
      have hlim_c : TendstoUniformlyOn (fun k ↦ riemannSphereInvSouth ∘ riemannSphereMap ∘ F_sub k)
          (riemannSphereInvSouth ∘ H) atTop (ball z₀ (r / 2)) := by
        rw [Metric.tendstoUniformlyOn_iff] at hunif_sph ⊢
        intro ε hε
        obtain ⟨δ, hδ, hδ_uc⟩ := Metric.uniformContinuousOn_iff.mp hS_unif ε hε
        filter_upwards [hunif_sph δ hδ, hev_maps] with k hk hmk z hz
        exact hδ_uc (H z) (hmaps_lim hz) _ (hmk hz) (hk z hz)
      refine hlim_c.congr ?_
      filter_upwards [hev_nz] with k hnz z hz
      exact riemannSphereInvSouth_riemannSphereMap (hnz z hz)
    have hconst_zero : ∀ z ∈ ball z₀ (r / 2), (riemannSphereInvSouth ∘ H) z = 0 := by
      rcases hurwitz_forall_ne_or_forall_eq_zero isOpen_ball (convex_ball z₀ (r / 2)).isPreconnected
        hev_diff hunif_inv.tendstoLocallyUniformlyOn
        (hev_nz.frequently.mono fun k hk z hz ↦ inv_ne_zero (hk z hz)) with havoid | hzero
      · exact (havoid z₀ (mem_ball_self (half_pos hr))
          (by simp [riemannSphereInvSouth, hHz₀])).elim
      · exact hzero
    refine ⟨r / 2, half_pos hr, fun z hz ↦ ⟨hKsub (ball_subset_closedBall hz), ?_⟩⟩
    have hz_inv : riemannSphereInvSouth (H z) = 0 := hconst_zero z hz
    have h1 : (H z 1 : ℝ) / (1 + H z 0) = 0 := by
      have hre := congrArg Complex.re hz_inv
      simp only [riemannSphereInvSouth, Complex.add_re, Complex.ofReal_re, Complex.mul_re,
        Complex.I_re, Complex.ofReal_im, Complex.I_im, Complex.zero_re] at hre
      linarith
    have h2 : -(H z 2 : ℝ) / (1 + H z 0) = 0 := by
      have him := congrArg Complex.im hz_inv
      simp only [riemannSphereInvSouth, Complex.add_im, Complex.ofReal_im, Complex.mul_im,
        Complex.I_re, Complex.ofReal_re, Complex.I_im, Complex.zero_im] at him
      linarith
    have hden_z : (1 + H z 0 : ℝ) ≠ 0 := by linarith [hK_H z (ball_subset_closedBall hz)]
    have hx1 : (H z 1 : ℝ) = 0 := (div_eq_zero_iff.mp h1).resolve_right hden_z
    have hx2 : (H z 2 : ℝ) = 0 := neg_eq_zero.mp ((div_eq_zero_iff.mp h2).resolve_right hden_z)
    have hnorm1 : ‖H z‖ ^ 2 = 1 := by
      rw [mem_sphere_zero_iff_norm.mp (hH_sph z (hKsub (ball_subset_closedBall hz))), one_pow]
    rw [euclidean3_norm_sq, hx1, hx2] at hnorm1
    have hx0 : (H z 0 : ℝ) = 1 := by nlinarith [hK_H z (ball_subset_closedBall hz)]
    ext i
    fin_cases i
    · exact hx0
    · exact hx1
    · exact hx2
  have hB_open : IsOpen B := by
    have hEq : B = U ∩ H ⁻¹' {!₂[1, 0, 0]}ᶜ := by ext z; simp [B]
    rw [hEq]
    exact hH_cont.isOpen_inter_preimage hU isClosed_singleton.isOpen_compl
  have hsub : U ⊆ A ∪ B := fun z hz ↦
    if h : H z = !₂[1, 0, 0] then Or.inl ⟨hz, h⟩ else Or.inr ⟨hz, h⟩
  by_cases hA_ne : (U ∩ A).Nonempty
  · have hB_empty : ¬ (U ∩ B).Nonempty := fun hB_ne ↦ by
      obtain ⟨_, _, hzA, hzB⟩ := hconn A B hA_open hB_open hsub hA_ne hB_ne
      exact hzB.2 hzA.2
    have hAll : ∀ z ∈ U, H z = !₂[1, 0, 0] := fun z hz ↦
      by_contra fun hne ↦ hB_empty ⟨z, hz, hz, hne⟩
    right
    intro M K hKU hK
    have hM : 0 < Real.sqrt (1 + (max M 1) ^ 2) := by positivity
    let ε : ℝ := 2 / Real.sqrt (1 + (max M 1) ^ 2)
    have hε : 0 < ε := div_pos (by positivity) hM
    have hunif := (tendstoLocallyUniformlyOn_iff_forall_isCompact hU).mp hconv K hKU hK
    filter_upwards [Metric.tendstoUniformlyOn_iff.mp hunif ε hε] with k hk z hz
    have hdist : ‖riemannSphereMap (F_sub k z) - !₂[1, 0, 0]‖ < ε := by
      simpa [dist_eq_norm, norm_sub_rev, hAll z (hKU hz)] using hk z hz
    rw [norm_riemannSphereMap_sub_northPole] at hdist
    have hsq1 : Real.sqrt (1 + (max M 1) ^ 2) < Real.sqrt (1 + ‖F_sub k z‖ ^ 2) :=
      (div_lt_div_iff_of_pos_left (by norm_num : (0 : ℝ) < 2) (by positivity) hM).mp hdist
    have hsq2 : 1 + (max M 1) ^ 2 < 1 + ‖F_sub k z‖ ^ 2 := by
      nlinarith [Real.sq_sqrt (by positivity : 0 ≤ 1 + (max M 1) ^ 2),
        Real.sq_sqrt (by positivity : 0 ≤ 1 + ‖F_sub k z‖ ^ 2),
        Real.sqrt_nonneg (1 + ‖F_sub k z‖ ^ 2)]
    have hnorm_max : max M 1 ≤ ‖F_sub k z‖ := by
      nlinarith [norm_nonneg (F_sub k z), le_max_right M 1]
    exact (le_max_left M 1).trans hnorm_max
  · have hAll : ∀ z ∈ U, H z ≠ !₂[1, 0, 0] := fun z hz hEq ↦ hA_ne ⟨z, hz, hz, hEq⟩
    have hlt1 : ∀ z ∈ U, (H z 0 : ℝ) < 1 := fun z hz ↦ by
      have hnorm1 : ‖H z‖ ^ 2 = 1 := by
        rw [mem_sphere_zero_iff_norm.mp (hH_sph z hz), one_pow]
      rw [euclidean3_norm_sq] at hnorm1
      by_contra hge
      push Not at hge
      have hx0 : (H z 0 : ℝ) = 1 := by nlinarith [sq_nonneg (H z 1), sq_nonneg (H z 2)]
      rw [hx0] at hnorm1
      have hx1 : (H z 1 : ℝ) = 0 := by nlinarith [sq_nonneg (H z 1), sq_nonneg (H z 2)]
      have hx2 : (H z 2 : ℝ) = 0 := by nlinarith [sq_nonneg (H z 1), sq_nonneg (H z 2)]
      refine hAll z hz ?_
      ext i
      fin_cases i
      · exact hx0
      · exact hx1
      · exact hx2
    left
    let g : E → ℂ := riemannSphereInvNorth ∘ H
    have hconv_g : TendstoLocallyUniformlyOn F_sub g atTop U := by
      rw [tendstoLocallyUniformlyOn_iff_forall_isCompact hU]
      intro K hKU hK
      rcases K.eq_empty_or_nonempty with rfl | hKne
      · simp [TendstoUniformlyOn]
      have hcont0 : ContinuousOn (fun z ↦ (H z 0 : ℝ)) K :=
        (hcoord 0).comp_continuousOn (hH_cont.mono hKU)
      obtain ⟨z_max, hz_max_K, hmax⟩ := hK.exists_isMaxOn hKne hcont0
      have hzmax_lt : (H z_max 0 : ℝ) < 1 := hlt1 z_max (hKU hz_max_K)
      let c : ℝ := ((H z_max 0 : ℝ) + 1) / 2
      have hclt : c < 1 := by dsimp only [c]; linarith [hzmax_lt]
      have hcmax : ∀ z ∈ K, (H z 0 : ℝ) ≤ c := fun z hz ↦ by
        have hhz : (H z 0 : ℝ) ≤ H z_max 0 := hmax hz
        dsimp only [c]
        linarith [hhz, hzmax_lt]
      let C : Set (EuclideanSpace ℝ (Fin 3)) :=
        {x : EuclideanSpace ℝ (Fin 3) | ‖x‖ ≤ 1 ∧ x 0 ≤ c}
      have hC_cpt : IsCompact C := by
        refine (isCompact_closedBall (0 : EuclideanSpace ℝ (Fin 3)) 1).of_isClosed_subset ?_
          (fun x hx ↦ mem_closedBall_zero_iff.mpr hx.1)
        exact isClosed_le continuous_norm continuous_const |>.inter
          (isClosed_le (hcoord 0) continuous_const)
      have hN_unif : UniformContinuousOn riemannSphereInvNorth C :=
        hC_cpt.uniformContinuousOn_of_continuous
          (continuousOn_riemannSphereInvNorth.mono fun x hx ↦ hx.2.trans_lt hclt)
      have hunif_sph := (tendstoLocallyUniformlyOn_iff_forall_isCompact hU).mp hconv K hKU hK
      have hev_C : ∀ᶠ k in atTop, MapsTo (riemannSphereMap ∘ F_sub k) K C := by
        let δ : ℝ := (1 - (H z_max 0 : ℝ)) / 2
        have hδ : 0 < δ := by dsimp only [δ]; linarith [hzmax_lt]
        filter_upwards [Metric.tendstoUniformlyOn_iff.mp hunif_sph δ hδ] with k hk z hz
        refine ⟨(norm_riemannSphereMap _).le, ?_⟩
        have h0 : |(H z 0 : ℝ) - riemannSphereMap (F_sub k z) 0| < δ := by
          calc
            |(H z 0 : ℝ) - riemannSphereMap (F_sub k z) 0|
              = ‖(H z - riemannSphereMap (F_sub k z)) 0‖ := rfl
            _ ≤ ‖H z - riemannSphereMap (F_sub k z)‖ := PiLp.norm_apply_le _ 0
            _ < δ := hk z hz
        have h0_lt := (abs_lt.mp h0).1
        have hHz : (H z 0 : ℝ) ≤ H z_max 0 := hmax hz
        dsimp only [c, δ, Function.comp] at h0_lt ⊢
        linarith [h0_lt, hHz]
      have hmaps_H : MapsTo H K C := fun z hz ↦
        ⟨(mem_sphere_zero_iff_norm.mp (hH_sph z (hKU hz))).le, hcmax z hz⟩
      have hlim_g : TendstoUniformlyOn (fun k ↦ riemannSphereInvNorth ∘ riemannSphereMap ∘ F_sub k)
          g atTop K := by
        rw [Metric.tendstoUniformlyOn_iff] at hunif_sph ⊢
        intro ε hε
        obtain ⟨δ, hδ, hδ_uc⟩ := Metric.uniformContinuousOn_iff.mp hN_unif ε hε
        filter_upwards [hunif_sph δ hδ, hev_C] with k hk hmk z hz
        exact hδ_uc (H z) (hmaps_H hz) _ (hmk hz) (hk z hz)
      exact hlim_g.congr (Eventually.of_forall fun k z _ ↦
        riemannSphereInvNorth_riemannSphereMap (F_sub k z))
    have hg_diff : DifferentiableOn ℂ g U := by
      intro x hx
      obtain ⟨r, hr, hball, hFx⟩ := hF x hx
      have hdx : DifferentiableOn ℂ g (ball x r) :=
        tendstoLocallyUniformlyOn_differentiableOn (hconv_g.mono hball) hFx isOpen_ball
      exact (hdx.differentiableAt (isOpen_ball.mem_nhds (mem_ball_self hr))).differentiableWithinAt
    exact ⟨g, hg_diff, hconv_g⟩

/-- **Marty's Normal-Families Criterion in several complex variables**: on any open
preconnected subset `U` of a proper complex normed space `E`, if a sequence of holomorphic functions
`f n : E → ℂ` has uniformly bounded spherical derivatives on every compact subset `K ⊆ U`, then
there exists a strictly monotone subsequence `φ` such that either `f (φ k)` converges locally
uniformly on `U` to a holomorphic function `g`, or `f (φ k)` diverges locally uniformly on `U` to
`∞`. -/
theorem exists_subseq_marty_of_bounded_sphericalDeriv [ProperSpace E] {U : Set E}
    (hU : IsOpen U) (hconn : IsPreconnected U) {f : ℕ → E → ℂ}
    (hf : ∀ n, DifferentiableOn ℂ (f n) U)
    (hbd : ∀ K ⊆ U, IsCompact K → ∃ M : ℝ, ∀ n, ∀ z ∈ K, sphericalDeriv (f n) z ≤ M) :
    ∃ φ : ℕ → ℕ, StrictMono φ ∧
      ((∃ g : E → ℂ, DifferentiableOn ℂ g U ∧
          TendstoLocallyUniformlyOn (fun k ↦ f (φ k)) g atTop U) ∨
        (∀ M : ℝ, ∀ K ⊆ U, IsCompact K → ∀ᶠ k in atTop, ∀ z ∈ K, M ≤ ‖f (φ k) z‖)) := by
  obtain ⟨φ, H, hφ, hH_cont, hH_sph, hconv⟩ := exists_subseq_sphere_limit hU hf hbd
  refine ⟨φ, hφ, hurwitz_sphere_limit_dichotomy hU hconn ?_ hH_cont hH_sph hconv⟩
  intro z hz
  obtain ⟨r, hr, hball⟩ := Metric.isOpen_iff.mp hU z hz
  exact ⟨r, hr, hball, Eventually.of_forall fun k ↦ (hf (φ k)).mono hball⟩

/-- **Cantor-diagonal entire Marty exhaustion**: if `f n : E → ℂ` is eventually holomorphic and
eventually spherical-derivative bounded on every ball `ball (0 : E) R` in a proper complex normed
space `E`, then a subsequence either converges locally uniformly on all of `E` to an entire
function `g` or diverges locally uniformly on `E` to `∞`. -/
theorem exists_subseq_marty_entire_of_eventually [ProperSpace E] {f : ℕ → E → ℂ}
    (hf_ball : ∀ R > 0, ∃ M : ℝ, ∀ᶠ n in atTop,
      DifferentiableOn ℂ (f n) (ball (0 : E) R) ∧
        ∀ z ∈ ball (0 : E) R, sphericalDeriv (f n) z ≤ M) :
    ∃ φ : ℕ → ℕ, StrictMono φ ∧
      ((∃ g : E → ℂ, Differentiable ℂ g ∧
          TendstoLocallyUniformlyOn (fun k ↦ f (φ k)) g atTop Set.univ) ∨
        (∀ M : ℝ, ∀ K : Set E, IsCompact K → ∀ᶠ k in atTop, ∀ z ∈ K, M ≤ ‖f (φ k) z‖)) := by
  let P (m : ℕ) (s : ℕ → ℕ) (H : E → EuclideanSpace ℝ (Fin 3)) : Prop :=
    (∀ k, DifferentiableOn ℂ (f (s k)) (ball (0 : E) (m + 2))) ∧
    ContinuousOn H (ball (0 : E) (m + 2)) ∧
    (∀ z ∈ ball (0 : E) (m + 2), H z ∈ Metric.sphere 0 1) ∧
    TendstoLocallyUniformlyOn (fun k ↦ riemannSphereMap ∘ f (s k)) H atTop (ball (0 : E) (m + 2))
  have hstep : ∀ m : ℕ, ∀ σ : ℕ → ℕ, StrictMono σ →
      ∃ τ : ℕ → ℕ, StrictMono τ ∧
        ∃ H : E → EuclideanSpace ℝ (Fin 3), P m (σ ∘ τ) H := by
    intro m σ hσ
    obtain ⟨M, hev⟩ := hf_ball (m + 2) (by positivity)
    obtain ⟨N, hN⟩ := eventually_atTop.mp (hσ.tendsto_atTop.eventually hev)
    let f_shift : ℕ → E → ℂ := fun k ↦ f (σ (k + N))
    have hf_shift : ∀ k, DifferentiableOn ℂ (f_shift k) (ball (0 : E) (m + 2)) :=
      fun k ↦ (hN (k + N) (Nat.le_add_left N k)).1
    have hbd_shift : ∀ K ⊆ ball (0 : E) (m + 2), IsCompact K →
        ∃ M' : ℝ, ∀ k, ∀ z ∈ K, sphericalDeriv (f_shift k) z ≤ M' := fun K hK _ ↦
      ⟨M, fun k z hz ↦ (hN (k + N) (Nat.le_add_left N k)).2 z (hK hz)⟩
    obtain ⟨η, H, hη, hH_cont, hH_sph, hconv⟩ :=
      exists_subseq_sphere_limit isOpen_ball hf_shift hbd_shift
    exact ⟨fun k ↦ η k + N, fun a b hab ↦ Nat.add_lt_add_right (hη hab) N, H,
      fun k ↦ hf_shift (η k), hH_cont, hH_sph, hconv⟩
  let stepTau (m : ℕ) (σ : ℕ → ℕ) (hσ : StrictMono σ) : ℕ → ℕ := (hstep m σ hσ).choose
  let stepTau_mono (m : ℕ) (σ : ℕ → ℕ) (hσ : StrictMono σ) :
      StrictMono (stepTau m σ hσ) := (hstep m σ hσ).choose_spec.1
  let stepLim (m : ℕ) (σ : ℕ → ℕ) (hσ : StrictMono σ) :
      E → EuclideanSpace ℝ (Fin 3) := (hstep m σ hσ).choose_spec.2.choose
  let stepSpec (m : ℕ) (σ : ℕ → ℕ) (hσ : StrictMono σ) :
      P m (σ ∘ stepTau m σ hσ) (stepLim m σ hσ) :=
    (hstep m σ hσ).choose_spec.2.choose_spec
  let S : ℕ → {s : ℕ → ℕ // StrictMono s} :=
    Nat.rec ⟨id, strictMono_id⟩ fun m cur ↦
      ⟨cur.val ∘ stepTau m cur.val cur.property, cur.property.comp
          (stepTau_mono m cur.val cur.property)⟩
  let H_fn : (m : ℕ) → E → EuclideanSpace ℝ (Fin 3) := fun m ↦ stepLim m (S m).val (S m).property
  have hS_sub : ∀ d m : ℕ, ∃ ψ : ℕ →
      ℕ, StrictMono ψ ∧ (S (m + 1 + d)).val = (S (m + 1)).val ∘ ψ := by
    intro d m
    induction d with
    | zero => exact ⟨id, strictMono_id, rfl⟩
    | succ d ih =>
      obtain ⟨ψ, hψ, heq⟩ := ih
      exact ⟨ψ ∘ stepTau (m + 1 + d) (S (m + 1 + d)).val (S (m + 1 + d)).property,
        hψ.comp (stepTau_mono (m + 1 + d) (S (m + 1 + d)).val (S (m + 1 + d)).property),
        congrArg (· ∘ stepTau (m + 1 + d) (S (m + 1 + d)).val (S (m + 1 + d)).property) heq⟩
  let φ : ℕ → ℕ := fun k ↦ (S (k + 1)).val k
  have hφ : StrictMono φ := by
    refine strictMono_nat_of_lt_succ fun k ↦ ?_
    let τ := stepTau (k + 1) (S (k + 1)).val (S (k + 1)).property
    have hle : k + 1 ≤ τ (k + 1) :=
        (stepTau_mono (k + 1) (S (k + 1)).val (S (k + 1)).property).id_le (k + 1)
    change (S (k + 1)).val k < (S (k + 1)).val (τ (k + 1))
    exact (S (k + 1)).property (Nat.lt_of_lt_of_le (Nat.lt_succ_self k) hle)
  have hdiag_mem : ∀ m k : ℕ, m ≤ k →
      ∃ p : ℕ, k ≤ p ∧ φ k = (S (m + 1)).val p := by
    intro m k hmk
    obtain ⟨d, rfl⟩ := Nat.exists_eq_add_of_le hmk
    obtain ⟨ψ, hψ, heq⟩ := hS_sub d m
    have heq' : (S (m + d + 1)).val = (S (m + 1)).val ∘ ψ := by
      simpa [Nat.add_assoc, Nat.add_comm 1 d] using heq
    exact ⟨ψ (m + d), hψ.id_le _, congrFun heq' (m + d)⟩
  have hdiag_diff : ∀ m : ℕ, ∀ᶠ k in atTop,
      DifferentiableOn ℂ (f (φ k)) (ball (0 : E) (m + 2)) := fun m ↦ by
    refine eventually_atTop.mpr ⟨m, fun k hk ↦ ?_⟩
    obtain ⟨p, -, hp⟩ := hdiag_mem m k hk
    rw [hp]
    exact (stepSpec m (S m).val (S m).property).1 p
  have hdiag_unif_m : ∀ m : ℕ,
      TendstoUniformlyOn (fun k ↦ riemannSphereMap ∘ f (φ k)) (H_fn m) atTop
        (closedBall (0 : E) (m + 1)) := by
    intro m
    have hcpt_sub : closedBall (0 : E) (m + 1) ⊆ ball (0 : E) (m + 2) :=
      closedBall_subset_ball (by linarith)
    have hunif_m : TendstoUniformlyOn (fun p ↦ riemannSphereMap ∘ f ((S (m + 1)).val p))
        (H_fn m) atTop (closedBall (0 : E) (m + 1)) :=
      (tendstoLocallyUniformlyOn_iff_forall_isCompact isOpen_ball).mp
        (stepSpec m (S m).val (S m).property).2.2.2 _ hcpt_sub (isCompact_closedBall 0 (m + 1))
    rw [Metric.tendstoUniformlyOn_iff] at hunif_m ⊢
    intro ε hε
    obtain ⟨N, hN⟩ := eventually_atTop.mp (hunif_m ε hε)
    refine eventually_atTop.mpr ⟨max m N, fun k hk z hz ↦ ?_⟩
    obtain ⟨p, hpk, hp⟩ := hdiag_mem m k (le_trans (le_max_left m N) hk)
    rw [hp]
    exact hN p (le_trans (le_trans (le_max_right m N) hk) hpk) z hz
  let H : E → EuclideanSpace ℝ (Fin 3) := fun z ↦ H_fn (Nat.ceil ‖z‖) z
  have hH_agree : ∀ m : ℕ, ∀ z ∈ closedBall (0 : E) (m + 1), H z = H_fn m z := by
    intro m z hz
    let q : ℕ := Nat.ceil ‖z‖
    have hzq : z ∈ closedBall (0 : E) (q + 1) := by
      rw [mem_closedBall_zero_iff]
      exact (Nat.le_ceil ‖z‖).trans (by linarith)
    exact tendsto_nhds_unique ((hdiag_unif_m q).tendsto_at hzq) ((hdiag_unif_m m).tendsto_at hz)
  have hH_cont : ContinuousOn H Set.univ := by
    rw [continuousOn_univ, continuous_iff_continuousAt]
    intro z
    let m : ℕ := Nat.ceil ‖z‖
    have hmem : z ∈ ball (0 : E) (m + 1) := by
      rw [mem_ball_zero_iff]
      exact lt_of_le_of_lt (Nat.le_ceil ‖z‖) (by linarith)
    have hcont_m : ContinuousAt (H_fn m) z :=
      (stepSpec m (S m).val (S m).property).2.1.continuousAt
        (isOpen_ball.mem_nhds (ball_subset_ball (by linarith) hmem))
    refine hcont_m.congr ?_
    filter_upwards [isOpen_ball.mem_nhds hmem] with y hy
    exact (hH_agree m y (ball_subset_closedBall hy)).symm
  have hH_sph : ∀ z ∈ (Set.univ : Set E), H z ∈ Metric.sphere (0 : EuclideanSpace ℝ (Fin 3)) 1 := by
    intro z _
    let m : ℕ := Nat.ceil ‖z‖
    have hz : z ∈ closedBall (0 : E) (m + 1) := by
      rw [mem_closedBall_zero_iff]
      exact (Nat.le_ceil ‖z‖).trans (by linarith)
    rw [hH_agree m z hz]
    exact (stepSpec m (S m).val (S m).property).2.2.1 z (closedBall_subset_ball (by linarith) hz)
  have hconv_sph : TendstoLocallyUniformlyOn (fun k ↦ riemannSphereMap ∘ f (φ k)) H atTop
      (Set.univ : Set E) := by
    rw [tendstoLocallyUniformlyOn_iff_forall_isCompact isOpen_univ]
    intro K _ hK
    rcases K.eq_empty_or_nonempty with rfl | hKne
    · simp [TendstoUniformlyOn]
    obtain ⟨R, hR⟩ := hK.isBounded.subset_closedBall 0
    let m : ℕ := Nat.ceil (max R 0)
    have hK_sub : K ⊆ closedBall (0 : E) (m + 1) := hR.trans <|
      closedBall_subset_closedBall ((le_max_left R 0).trans ((Nat.le_ceil _).trans (by linarith)))
    exact ((hdiag_unif_m m).mono hK_sub).congr_right fun z hz ↦ (hH_agree m z (hK_sub hz)).symm
  have hF_loc : ∀ z ∈ (Set.univ : Set E), ∃ r > 0, ball z r ⊆ Set.univ ∧
      ∀ᶠ k in atTop, DifferentiableOn ℂ (f (φ k)) (ball z r) := by
    intro z _
    let m : ℕ := Nat.ceil ‖z‖
    refine ⟨1, one_pos, subset_univ _, ?_⟩
    filter_upwards [hdiag_diff m] with k hk
    refine hk.mono fun w hw ↦ ?_
    rw [mem_ball_zero_iff]
    rw [mem_ball, dist_eq_norm] at hw
    calc
      ‖w‖ = ‖(w - z) + z‖ := by congr 1; abel
      _ ≤ ‖w - z‖ + ‖z‖ := norm_add_le _ _
      _ < 1 + (m : ℝ) := add_lt_add_of_lt_of_le hw (Nat.le_ceil ‖z‖)
      _ < m + 2 := by linarith
  rcases hurwitz_sphere_limit_dichotomy isOpen_univ convex_univ.isPreconnected
      hF_loc hH_cont hH_sph hconv_sph with ⟨g, hg_diff, hconv⟩ | hdiv
  · exact ⟨φ, hφ, Or.inl ⟨g, differentiableOn_univ.mp hg_diff, hconv⟩⟩
  · exact ⟨φ, hφ, Or.inr fun M K hK ↦ hdiv M K (subset_univ K) hK⟩

end MartyCriterion

section Witness

/-- **Sharpness witness for Marty's criterion**: the sequence `f n z = n * z` on the unit disc
`ball (0 : ℂ) 1` has unbounded spherical derivatives at `0` (`sphericalDeriv (f n) 0 = n`), and
indeed neither possesses a locally uniformly convergent subsequence on `ball 0 1` nor diverges
locally uniformly to `∞` on `ball 0 1`. -/
theorem not_marty_unbounded_sphericalDeriv_counterexample :
    let f : ℕ → ℂ → ℂ := fun n z ↦ (n : ℂ) * z
    (∀ n, DifferentiableOn ℂ (f n) (ball (0 : ℂ) 1)) ∧
      (∀ n, sphericalDeriv (f n) 0 = n) ∧
      (∀ φ : ℕ → ℕ, StrictMono φ →
        ¬ ((∃ g : ℂ → ℂ, TendstoLocallyUniformlyOn (fun k ↦ f (φ k)) g atTop (ball (0 : ℂ) 1)) ∨
          (∀ M : ℝ, ∀ K ⊆ ball (0 : ℂ) 1, IsCompact K →
            ∀ᶠ k in atTop, ∀ z ∈ K, M ≤ ‖f (φ k) z‖))) := by
  let f : ℕ → ℂ → ℂ := fun n z ↦ (n : ℂ) * z
  refine ⟨fun n ↦ (differentiable_id.const_mul (n : ℂ)).differentiableOn, fun n ↦ ?_,
      fun φ hφ hopt ↦ ?_⟩
  · have hder : deriv (f n) 0 = n := by
      have h : HasDerivAt (f n) n 0 := by simpa [f] using (hasDerivAt_id (0 : ℂ)).const_mul (n : ℂ)
      exact h.deriv
    rw [sphericalDeriv_complex_eq, hder]
    simp only [norm_natCast, mul_zero, norm_zero, ne_eq, OfNat.ofNat_ne_zero, not_false_eq_true,
      zero_pow, add_zero, div_one]
  · rcases hopt with ⟨g, hconv⟩ | hdiv
    · have hhalf : (1 / 2 : ℂ) ∈ ball (0 : ℂ) 1 := by norm_num
      have ht := hconv.tendsto_at hhalf
      have hnorm : Tendsto (fun k ↦ ‖f (φ k) (1 / 2)‖) atTop (𝓝 ‖g (1 / 2)‖) := ht.norm
      have hunb : Tendsto (fun k ↦ ‖f (φ k) (1 / 2)‖) atTop atTop := by
        have heq : (fun k ↦ ‖f (φ k) (1 / 2)‖) = fun k ↦ ((φ k : ℝ) / 2) := by
          ext k
          simp [f, div_eq_mul_inv]
        rw [heq]
        exact (tendsto_natCast_atTop_atTop.comp hφ.tendsto_atTop).atTop_div_const (by norm_num)
      exact not_tendsto_nhds_of_tendsto_atTop hunb ‖g (1 / 2)‖ hnorm
    · obtain ⟨k, hk⟩ := eventually_atTop.mp <|
        hdiv 1 {(0 : ℂ)} (singleton_subset_iff.mpr (mem_ball_self zero_lt_one)) isCompact_singleton
      have h0 := hk k le_rfl 0 (mem_singleton 0)
      dsimp only [f] at h0
      norm_num at h0

end Witness

end Complex
