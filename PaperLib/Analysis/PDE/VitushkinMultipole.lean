/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The PaperLib contributors
-/
module

public import PaperLib.Analysis.PDE.NewtonianDerivatives
public import PaperLib.Analysis.PDE.VitushkinLocalization

import Mathlib.Analysis.Calculus.LineDeriv.IntegrationByParts
import Mathlib.Analysis.SpecificLimits.Normed
import TauCeti.Analysis.PDE.FundamentalSolution.Euclidean.Distribution
import TauCeti.Analysis.PDE.FundamentalSolution.Euclidean.DistributionalLaplacian
import TauCeti.Analysis.PDE.FundamentalSolution.Euclidean.Potential

/-!
# Multipole Coefficients and Far-Field Taylor Expansions for Vitushkin Localizations

This module defines the multipole moments `PotentialTheory.vitushkinCoeff` of the Vitushkin
localization `PotentialTheory.vitushkinLocalization d ψ f` around an anchor $c \in \mathbb{R}^d$,
proves the unconditionally convergent far-field multipole Taylor expansion
`PotentialTheory.hasSum_vitushkinLocalization_taylor`, establishes the Laplacian
integration-by-parts representation `PotentialTheory.vitushkinCoeff_eq_integral_laplacian_mul`, and
derives the factorial-scale coefficient decay bound
`PotentialTheory.exists_norm_vitushkinCoeff_dyadicBump_le` for dyadic cube bumps
`PotentialTheory.dyadicBump j a`.

## Main declarations

* `PotentialTheory.vitushkinCoeff`, `PotentialTheory.vitushkinCoeff_def`,
  `PotentialTheory.vitushkinCoeff_apply`: `α`-th multipole coefficient of `V_ψ f` centered at `c`.
* `PotentialTheory.hasSum_vitushkinLocalization_taylor`: unconditional convergence of the
  multipole Taylor expansion of `vitushkinLocalization d ψ f t` for `2 * d * R < ‖t - c‖`.
* `PotentialTheory.vitushkinCoeff_eq_integral_laplacian_mul`: integration-by-parts formula
  transferring `Δ` onto `y ↦ ψ y * (y - c)^α` against `y ↦ f y - f c`.
* `PotentialTheory.exists_norm_vitushkinCoeff_dyadicBump_le`: factorial-scale decay estimate
  `‖vitushkinCoeff d (dyadicBump j a) f c α‖ ≤ (C_d / α!) * modulusLipSeminorm ω f * ω (2⁻¹ ^ j) *`
  `(2 * Real.sqrt d * 2⁻¹ ^ j) ^ (|α| + d - 2)`.

## References

* Nikolai A. Shirokov, Andrei V. Vasin, *On harmonic approximation of Lipschitz functions on
  compacts in $\mathbb{R}^d$*, arXiv:2508.02798 (2025) (source licensed under CC BY 4.0).
-/

public section

noncomputable section

namespace PotentialTheory

open Filter Finset Function InnerProductSpace MeasureTheory Metric Set Topology
open scoped Convolution Laplacian NNReal

section MultipoleExpansion

private lemma contDiff_laplacian_of_contDiff_add_two {d : ℕ} {n : ℕ∞}
    {f : EuclideanSpace ℝ (Fin d) → ℝ} (hf : ContDiff ℝ (n + 2) f) :
    ContDiff ℝ n (Δ f) := by
  let b := EuclideanSpace.basisFun (Fin d) ℝ
  rw [laplacian_eq_iteratedFDeriv_orthonormalBasis f b]
  refine ContDiff.sum fun i _ ↦ ?_
  let ev : ((EuclideanSpace ℝ (Fin d)) [×2]→L[ℝ] ℝ) →L[ℝ] ℝ :=
    ContinuousMultilinearMap.apply ℝ (fun _ : Fin 2 ↦ EuclideanSpace ℝ (Fin d)) ℝ ![b i, b i]
  exact ev.contDiff.comp (hf.iteratedFDeriv_right (by exact_mod_cast le_rfl))

private lemma continuous_laplacian_of_contDiff_two {d : ℕ}
    {f : EuclideanSpace ℝ (Fin d) → ℝ} (hf : ContDiff ℝ 2 f) :
    Continuous (Δ f) :=
  (contDiff_laplacian_of_contDiff_add_two (n := 0) (by simpa using hf)).continuous

private lemma tsupport_laplacian_subset {d : ℕ} (f : EuclideanSpace ℝ (Fin d) → ℝ) :
    tsupport (Δ f) ⊆ tsupport f := by
  refine closure_minimal (fun x hx ↦ ?_) (isClosed_tsupport f)
  by_contra hnot
  have hzero : f =ᶠ[𝓝 x] 0 := by
    filter_upwards [(isClosed_tsupport f).isOpen_compl.mem_nhds hnot] with y hy
    exact image_eq_zero_of_notMem_tsupport hy
  have hlap : Δ f =ᶠ[𝓝 x] Δ (0 : EuclideanSpace ℝ (Fin d) → ℝ) := by
    let b := EuclideanSpace.basisFun (Fin d) ℝ
    filter_upwards [(hzero.iteratedFDeriv ℝ 2)] with y hy
    simp [laplacian_eq_iteratedFDeriv_orthonormalBasis _ b, hy]
  have hval : Δ f x = 0 := by
    rw [hlap.eq_of_nhds, laplacian_eq_iteratedFDeriv_orthonormalBasis _
      (EuclideanSpace.basisFun (Fin d) ℝ)]
    simp
  exact hx hval

private lemma fderiv_mul_apply {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {u w : E → ℝ} {x : E} (hu : DifferentiableAt ℝ u x) (hw : DifferentiableAt ℝ w x) (v : E) :
    fderiv ℝ (fun y ↦ u y * w y) x v = u x * fderiv ℝ w x v + fderiv ℝ u x v * w x := by
  have hfd : fderiv ℝ (fun y ↦ u y * w y) x = u x • fderiv ℝ w x + w x • fderiv ℝ u x :=
    (hu.hasFDerivAt.mul hw.hasFDerivAt).fderiv
  rw [hfd, add_apply, smul_apply, smul_apply, smul_eq_mul, smul_eq_mul, mul_comm (w x)]

private lemma fderiv_clm_apply_diag {d : ℕ}
    {F : EuclideanSpace ℝ (Fin d) → (EuclideanSpace ℝ (Fin d) →L[ℝ] ℝ)}
    (hF : Differentiable ℝ F) (z v : EuclideanSpace ℝ (Fin d)) :
    (fderiv ℝ F z v) v = fderiv ℝ (fun y ↦ F y v) z v := by
  have h1 := ((ContinuousLinearMap.apply ℝ ℝ v).hasFDerivAt.comp z (hF z).hasFDerivAt).fderiv
  change (ContinuousLinearMap.apply ℝ ℝ v) (fderiv ℝ F z v) =
    fderiv ℝ ((ContinuousLinearMap.apply ℝ ℝ v) ∘ F) z v
  rw [h1, ContinuousLinearMap.comp_apply]

private lemma laplacian_mul_apply {d : ℕ} {u w : EuclideanSpace ℝ (Fin d) → ℝ}
    (hu : ContDiff ℝ 2 u) (hw : ContDiff ℝ 2 w) (x : EuclideanSpace ℝ (Fin d)) :
    Δ (fun y ↦ u y * w y) x =
      Δ u x * w x + 2 * ∑ i : Fin d,
        fderiv ℝ u x (EuclideanSpace.basisFun (Fin d) ℝ i) *
          fderiv ℝ w x (EuclideanSpace.basisFun (Fin d) ℝ i) +
      u x * Δ w x := by
  let b := EuclideanSpace.basisFun (Fin d) ℝ
  have hu1 : ContDiff ℝ 1 u := hu.of_le one_le_two
  have hw1 : ContDiff ℝ 1 w := hw.of_le one_le_two
  have hdu : ContDiff ℝ 1 (fderiv ℝ u) := hu.fderiv_right (m := 1) (by norm_num)
  have hdw : ContDiff ℝ 1 (fderiv ℝ w) := hw.fderiv_right (m := 1) (by norm_num)
  have hduw : ContDiff ℝ 1 (fderiv ℝ fun y ↦ u y * w y) :=
    (hu.mul hw).fderiv_right (m := 1) (by norm_num)
  have hterm (i : Fin d) :
      iteratedFDeriv ℝ 2 (fun y ↦ u y * w y) x ![b i, b i] =
        iteratedFDeriv ℝ 2 u x ![b i, b i] * w x +
          2 * (fderiv ℝ u x (b i) * fderiv ℝ w x (b i)) +
          u x * iteratedFDeriv ℝ 2 w x ![b i, b i] := by
    rw [iteratedFDeriv_two_apply, iteratedFDeriv_two_apply, iteratedFDeriv_two_apply]
    simp only [Matrix.cons_val_zero, Matrix.cons_val_one,
      fderiv_clm_apply_diag (hduw.differentiable one_ne_zero),
      fderiv_clm_apply_diag (hdu.differentiable one_ne_zero),
      fderiv_clm_apply_diag (hdw.differentiable one_ne_zero)]
    have h1 : (fun y ↦ fderiv ℝ (fun z ↦ u z * w z) y (b i)) =
        fun y ↦ u y * fderiv ℝ w y (b i) + fderiv ℝ u y (b i) * w y :=
      funext fun y ↦ fderiv_mul_apply ((hu1.differentiable one_ne_zero) y)
        ((hw1.differentiable one_ne_zero) y) (b i)
    rw [h1]
    have hdu_i : DifferentiableAt ℝ (fun y ↦ fderiv ℝ u y (b i)) x :=
      ((hdu.differentiable one_ne_zero x).clm_apply (differentiableAt_const (b i)))
    have hdw_i : DifferentiableAt ℝ (fun y ↦ fderiv ℝ w y (b i)) x :=
      ((hdw.differentiable one_ne_zero x).clm_apply (differentiableAt_const (b i)))
    have hadd : fderiv ℝ (fun y ↦ u y * fderiv ℝ w y (b i) + fderiv ℝ u y (b i) * w y) x (b i) =
        fderiv ℝ (fun y ↦ u y * fderiv ℝ w y (b i)) x (b i) +
          fderiv ℝ (fun y ↦ fderiv ℝ u y (b i) * w y) x (b i) := by
      have hd1 := ((hu1.differentiable one_ne_zero x).mul hdw_i).hasFDerivAt
      have hd2 := (hdu_i.mul (hw1.differentiable one_ne_zero x)).hasFDerivAt
      change fderiv ℝ ((u * fun y ↦ fderiv ℝ w y (b i)) +
        ((fun y ↦ fderiv ℝ u y (b i)) * w)) x (b i) = _
      rw [(hd1.add hd2).fderiv, add_apply]
      rfl
    rw [hadd, fderiv_mul_apply (hu1.differentiable one_ne_zero x) hdw_i (b i),
      fderiv_mul_apply hdu_i (hw1.differentiable one_ne_zero x) (b i)]
    ring
  simp_rw [laplacian_eq_iteratedFDeriv_orthonormalBasis _ b, hterm, Finset.sum_add_distrib,
    ← Finset.sum_mul, ← Finset.mul_sum]
  ring

/-- The `α`-th multipole coefficient of `vitushkinLocalization d ψ f` centered at `c`. -/
@[expose] def vitushkinCoeff (d : ℕ) (ψ f : EuclideanSpace ℝ (Fin d) → ℝ)
    (c : EuclideanSpace ℝ (Fin d)) (α : MultiIndex d) : ℝ :=
  -(((-1 : ℝ) ^ α.degree / (α.factorial : ℝ)) *
    ∫ y, ψ y * MultiIndex.monomial (WithLp.ofLp (y - c)) α * Δ f y)

/-- Definitional unfolding of `PotentialTheory.vitushkinCoeff`. -/
theorem vitushkinCoeff_def (d : ℕ) (ψ f : EuclideanSpace ℝ (Fin d) → ℝ)
    (c : EuclideanSpace ℝ (Fin d)) (α : MultiIndex d) :
    vitushkinCoeff d ψ f c α =
      -(((-1 : ℝ) ^ α.degree / (α.factorial : ℝ)) *
        ∫ y, ψ y * MultiIndex.monomial (WithLp.ofLp (y - c)) α * Δ f y) :=
  rfl

/-- Pointwise evaluation formula for `PotentialTheory.vitushkinCoeff`. -/
@[simp, grind =]
theorem vitushkinCoeff_apply (d : ℕ) (ψ f : EuclideanSpace ℝ (Fin d) → ℝ)
    (c : EuclideanSpace ℝ (Fin d)) (α : MultiIndex d) :
    vitushkinCoeff d ψ f c α =
      -(((-1 : ℝ) ^ α.degree / (α.factorial : ℝ)) *
        ∫ y, ψ y * MultiIndex.monomial (WithLp.ofLp (y - c)) α * Δ f y) :=
  rfl

/-- **Far-field multipole Taylor expansion** of `vitushkinLocalization d ψ f t`: for `d ≥ 3`,
`tsupport ψ ⊆ Metric.closedBall c R`, and `2 * d * R < ‖t - c‖`, the multipole series converges
unconditionally to `vitushkinLocalization d ψ f t`. -/
theorem hasSum_vitushkinLocalization_taylor {d : ℕ} (hd : 3 ≤ d)
    {ψ f : EuclideanSpace ℝ (Fin d) → ℝ}
    (hψ : Continuous ψ) (hcψ : HasCompactSupport ψ)
    (hf : ContDiff ℝ 2 f)
    {c t : EuclideanSpace ℝ (Fin d)} {R : ℝ} (hR : 0 ≤ R)
    (hsupp : tsupport ψ ⊆ Metric.closedBall c R)
    (ht : 2 * (d : ℝ) * R < ‖t - c‖) :
    HasSum
      (fun α : MultiIndex d ↦
        vitushkinCoeff d ψ f c α *
          PotentialTheory.euclideanPartialDeriv α (TauCeti.newtonianKernel d) (t - c))
      (vitushkinLocalization d ψ f t) := by
  have hd2 : 2 ≤ d := by omega
  have htc_pos : 0 < ‖t - c‖ := lt_of_le_of_lt (by positivity) ht
  have htc : t ≠ c := sub_ne_zero.mp (norm_ne_zero_iff.mp htc_pos.ne')
  have htc_ne : t - c ≠ 0 := sub_ne_zero.mpr htc
  let g : EuclideanSpace ℝ (Fin d) → ℝ := fun y ↦ ψ y * Δ f y
  have hg_cont : Continuous g := hψ.mul (continuous_laplacian_of_contDiff_two hf)
  have hg_cpt : HasCompactSupport g := hcψ.mul_right
  let cG : ℝ := ((d : ℝ) * ((d : ℝ) - 2) *
    volume.real (Metric.ball (0 : EuclideanSpace ℝ (Fin d)) 1))⁻¹
  have hd3 : (3 : ℝ) ≤ d := by exact_mod_cast hd
  have hcG_nn : 0 ≤ cG := by
    have hvol := (TauCeti.volume_real_unitBall_pos d).le
    have : 0 ≤ (d : ℝ) - 2 := by linarith
    positivity
  let q : ℝ := 2 * (d : ℝ) * R / ‖t - c‖
  have hq0 : 0 ≤ q := by positivity
  have hq1 : q < 1 := (div_lt_one htc_pos).mpr ht
  let M : ℝ := cG * (2 : ℝ) ^ (d - 2) * (2 * (d : ℝ) / ‖t - c‖) ^ (d - 2)
  have hM_nn : 0 ≤ M := by positivity
  let term : MultiIndex d → EuclideanSpace ℝ (Fin d) → ℝ := fun α y ↦
    g y * ((((-1 : ℝ) ^ α.degree / (α.factorial : ℝ)) *
        MultiIndex.monomial (WithLp.ofLp (y - c)) α) *
      PotentialTheory.euclideanPartialDeriv α (TauCeti.newtonianKernel d) (t - c))
  have hdom_summable : ∀ y, Summable fun α : MultiIndex d ↦ ‖g y‖ * M * q ^ α.degree := fun y ↦
    (PotentialTheory.summable_multiIndex_geom_degree hq0 hq1).mul_left (‖g y‖ * M)
  have hdom_int : Integrable fun y ↦ ∑' α : MultiIndex d, ‖g y‖ * M * q ^ α.degree := by
    have heq : (fun y ↦ ∑' α : MultiIndex d, ‖g y‖ * M * q ^ α.degree) =
        fun y ↦ ‖g y‖ * (M * (1 - q)⁻¹ ^ d) := by
      ext y
      rw [tsum_mul_left,
        (PotentialTheory.hasSum_multiIndex_geom_degree (d := d) hq0 hq1).tsum_eq, mul_assoc]
    rw [heq]
    exact (hg_cont.norm.integrable_of_hasCompactSupport hg_cpt.norm).mul_const _
  have hdom : HasSum (fun α : MultiIndex d ↦ ∫ y, term α y)
      (∫ y, g y * TauCeti.newtonianKernel d (t - y)) := by
    refine MeasureTheory.hasSum_integral_of_dominated_convergence
      (bound := fun α y ↦ ‖g y‖ * M * q ^ α.degree)
      (fun α ↦ ?_) (fun α ↦ ?_) (Eventually.of_forall hdom_summable) hdom_int ?_
    · have hmon_cont : Continuous (fun y : EuclideanSpace ℝ (Fin d) ↦
          MultiIndex.monomial (WithLp.ofLp (y - c)) α) := by
        simp_rw [MultiIndex.monomial_def]
        suffices ∀ s : Finset (Fin d), Continuous (fun y : EuclideanSpace ℝ (Fin d) ↦
            ∏ i ∈ s, (y - c) i ^ α i) from this Finset.univ
        intro s
        induction s using Finset.induction_on with
        | empty => simpa using continuous_const
        | @insert i s hi ih =>
          simp_rw [Finset.prod_insert hi]
          exact (((EuclideanSpace.proj i).continuous.comp
            (continuous_id.sub continuous_const)).pow (α i)).mul ih
      exact (hg_cont.mul ((hmon_cont.const_mul _).mul_const _)).aestronglyMeasurable
    · filter_upwards with y
      by_cases hy : y ∈ tsupport ψ
      · have hyc : ‖y - c‖ ≤ R := mem_closedBall_iff_norm.mp (hsupp hy)
        have hbase := PotentialTheory.norm_rpow_two_sub_taylor_term_le hd htc α (y := y)
        dsimp [term]
        rw [PotentialTheory.euclideanPartialDeriv_newtonianKernel_eq htc_ne α]
        have hpos_const :
            0 ≤ ((d : ℝ) * ((d : ℝ) - 2) *
              volume.real (Metric.ball (0 : EuclideanSpace ℝ (Fin d)) 1))⁻¹ := hcG_nn
        rw [abs_mul, abs_mul, abs_mul, abs_mul, abs_mul, abs_of_nonneg hpos_const]
        have hpow : (2 * (d : ℝ) * ‖y - c‖ / ‖t - c‖) ^ α.degree ≤ q ^ α.degree :=
          pow_le_pow_left₀ (by positivity)
            (div_le_div_of_nonneg_right
              (mul_le_mul_of_nonneg_left hyc (by positivity)) htc_pos.le) _
        calc
          |ψ y| * |Δ f y| *
              (|(-1 : ℝ) ^ α.degree / (α.factorial : ℝ)| *
                |MultiIndex.monomial (WithLp.ofLp (y - c)) α| *
                (((d : ℝ) * ((d : ℝ) - 2) *
                  volume.real (Metric.ball (0 : EuclideanSpace ℝ (Fin d)) 1))⁻¹ *
                  |PotentialTheory.euclideanPartialDeriv α
                    (fun x : EuclideanSpace ℝ (Fin d) ↦ ‖x‖ ^ (2 - (d : ℝ))) (t - c)|))
              = ‖g y‖ * cG *
                  ‖(((-1 : ℝ) ^ α.degree / (α.factorial : ℝ)) *
                      MultiIndex.monomial (WithLp.ofLp (y - c)) α) *
                    PotentialTheory.euclideanPartialDeriv α
                      (fun x : EuclideanSpace ℝ (Fin d) ↦ ‖x‖ ^ (2 - (d : ℝ))) (t - c)‖ := by
                rw [Real.norm_eq_abs, Real.norm_eq_abs, abs_mul, abs_mul, abs_mul]
                dsimp [g, cG]
                ring
          _ ≤ ‖g y‖ * cG * ((2 : ℝ) ^ (d - 2) * (2 * (d : ℝ) / ‖t - c‖) ^ (d - 2) *
                  (2 * (d : ℝ) * ‖y - c‖ / ‖t - c‖) ^ α.degree) := by
                gcongr
          _ ≤ ‖g y‖ * M * q ^ α.degree := by
                dsimp [M]
                calc
                  ‖g y‖ * cG * ((2 : ℝ) ^ (d - 2) * (2 * (d : ℝ) / ‖t - c‖) ^ (d - 2) *
                      (2 * (d : ℝ) * ‖y - c‖ / ‖t - c‖) ^ α.degree)
                      = ‖g y‖ * (cG * (2 : ℝ) ^ (d - 2) * (2 * (d : ℝ) / ‖t - c‖) ^ (d - 2)) *
                          (2 * (d : ℝ) * ‖y - c‖ / ‖t - c‖) ^ α.degree := by ring
                  _ ≤ ‖g y‖ * (cG * (2 : ℝ) ^ (d - 2) * (2 * (d : ℝ) / ‖t - c‖) ^ (d - 2)) *
                        q ^ α.degree := by gcongr
          _ ≤ |ψ y| * |Δ f y| * M * q ^ α.degree :=
                le_of_eq (by dsimp [g]; rw [abs_mul])
      · have hgy : g y = 0 := by simp [g, image_eq_zero_of_notMem_tsupport hy]
        simp [term, hgy]
    · filter_upwards with y
      by_cases hy : y ∈ tsupport ψ
      · have hyc : 2 * (d : ℝ) * ‖y - c‖ < ‖t - c‖ :=
          (mul_le_mul_of_nonneg_left
            (mem_closedBall_iff_norm.mp (hsupp hy)) (by positivity)).trans_lt ht
        exact (PotentialTheory.hasSum_newtonianKernel_sub_taylor hd hyc).mul_left (g y)
      · have hgy : g y = 0 := by simp [g, image_eq_zero_of_notMem_tsupport hy]
        simp [term, hgy, hasSum_zero]
  have hneg := hdom.neg
  have hlim_eq : -(∫ y, g y * TauCeti.newtonianKernel d (t - y)) =
      vitushkinLocalization d ψ f t := by
    simp only [vitushkinLocalization_apply, convolution_def, ContinuousLinearMap.lsmul_apply,
      smul_eq_mul]
    congr 1
    have hpt : ∀ y : EuclideanSpace ℝ (Fin d),
        g y * TauCeti.newtonianKernel d (t - y) =
          TauCeti.newtonianKernel d (t - y) * (ψ (t - (t - y)) * Δ f (t - (t - y))) := fun y ↦ by
      simp only [sub_sub_cancel, g]
      ring
    simp_rw [hpt]
    exact integral_sub_left_eq_self
      (fun z ↦ TauCeti.newtonianKernel d z * (ψ (t - z) * Δ f (t - z))) volume t
  rw [hlim_eq] at hneg
  refine hneg.congr_fun fun α ↦ ?_
  rw [vitushkinCoeff_apply]
  have hint_pull : ∫ y, term α y =
      (((-1 : ℝ) ^ α.degree / (α.factorial : ℝ)) *
        ∫ y, ψ y * MultiIndex.monomial (WithLp.ofLp (y - c)) α * Δ f y) *
      PotentialTheory.euclideanPartialDeriv α (TauCeti.newtonianKernel d) (t - c) := by
    have hpt : ∀ y, term α y =
        (((-1 : ℝ) ^ α.degree / (α.factorial : ℝ)) *
          PotentialTheory.euclideanPartialDeriv α (TauCeti.newtonianKernel d) (t - c)) *
        (ψ y * MultiIndex.monomial (WithLp.ofLp (y - c)) α * Δ f y) := fun y ↦ by
      dsimp [term, g]
      ring
    simp_rw [hpt, integral_const_mul]
    ring
  rw [hint_pull]
  ring

private lemma integral_mul_fderiv_eq_neg_fderiv_mul_of_hasCompactSupport {d : ℕ}
    {u w : EuclideanSpace ℝ (Fin d) → ℝ}
    (hu : ContDiff ℝ 1 u) (hcu : HasCompactSupport u)
    (hw : ContDiff ℝ 1 w) (v : EuclideanSpace ℝ (Fin d)) :
    ∫ y, u y * fderiv ℝ w y v = -∫ y, fderiv ℝ u y v * w y := by
  have hibp := integral_bilinear_hasLineDerivAt_right_eq_neg_left_of_integrable
    (B := ContinuousLinearMap.mul ℝ ℝ) (f := u) (f' := fun y ↦ fderiv ℝ u y v)
    (g := w) (g' := fun y ↦ fderiv ℝ w y v)
    ((((hu.continuous_fderiv one_ne_zero).clm_apply continuous_const).mul
      hw.continuous).integrable_of_hasCompactSupport
      ((hcu.fderiv ℝ).comp_left
        (g := fun L : EuclideanSpace ℝ (Fin d) →L[ℝ] ℝ ↦ L v) rfl).mul_right)
    ((hu.continuous.mul ((hw.continuous_fderiv one_ne_zero).clm_apply
      continuous_const)).integrable_of_hasCompactSupport hcu.mul_right)
    ((hu.continuous.mul hw.continuous).integrable_of_hasCompactSupport (μ := volume) hcu.mul_right)
    (fun x _ ↦ ((hu.differentiable one_ne_zero x).hasFDerivAt.hasLineDerivAt v))
    (fun x _ ↦ ((hw.differentiable one_ne_zero x).hasFDerivAt.hasLineDerivAt v))
  simpa using hibp

private lemma integral_mul_laplacian_eq_integral_laplacian_mul {d : ℕ}
    {u w : EuclideanSpace ℝ (Fin d) → ℝ}
    (hu : ContDiff ℝ 2 u) (hcu : HasCompactSupport u) (hw : ContDiff ℝ 2 w) :
    ∫ y, u y * Δ w y = ∫ y, Δ u y * w y := by
  let b := EuclideanSpace.basisFun (Fin d) ℝ
  have hdu (i : Fin d) : ContDiff ℝ 1 (fun y ↦ fderiv ℝ u y (b i)) :=
    (hu.fderiv_right (m := 1) (by norm_num)).clm_apply contDiff_const
  have hcdu (i : Fin d) : HasCompactSupport (fun y ↦ fderiv ℝ u y (b i)) :=
    (hcu.fderiv ℝ).comp_left (g := fun L : EuclideanSpace ℝ (Fin d) →L[ℝ] ℝ ↦ L (b i)) rfl
  have hdw (i : Fin d) : ContDiff ℝ 1 (fun y ↦ fderiv ℝ w y (b i)) :=
    (hw.fderiv_right (m := 1) (by norm_num)).clm_apply contDiff_const
  have hint_left (i : Fin d) :
      Integrable (fun y ↦ u y * fderiv ℝ (fun z ↦ fderiv ℝ w z (b i)) y (b i)) :=
    (hu.continuous.mul
      (((hdw i).continuous_fderiv one_ne_zero).clm_apply
        continuous_const)).integrable_of_hasCompactSupport hcu.mul_right
  have hint_right (i : Fin d) :
      Integrable (fun y ↦ fderiv ℝ (fun z ↦ fderiv ℝ u z (b i)) y (b i) * w y) :=
    ((((hdu i).continuous_fderiv one_ne_zero).clm_apply continuous_const).mul
      hw.continuous).integrable_of_hasCompactSupport
      (((hcdu i).fderiv ℝ).comp_left
        (g := fun L : EuclideanSpace ℝ (Fin d) →L[ℝ] ℝ ↦ L (b i)) rfl).mul_right
  have hint_sum_left : ∀ s : Finset (Fin d),
      Integrable (fun y ↦ ∑ i ∈ s, u y * iteratedFDeriv ℝ 2 w y ![b i, b i]) ∧
      (∫ y, ∑ i ∈ s, u y * iteratedFDeriv ℝ 2 w y ![b i, b i]) =
        ∑ i ∈ s, ∫ y, u y * iteratedFDeriv ℝ 2 w y ![b i, b i] := by
    intro s
    induction s using Finset.induction_on with
    | empty => simp
    | @insert i s hi ih =>
      simp only [Finset.sum_insert hi]
      have hi_int : Integrable (fun y ↦ u y * iteratedFDeriv ℝ 2 w y ![b i, b i]) := by
        have hdw_diff : Differentiable ℝ (fderiv ℝ w) :=
          (hw.fderiv_right (m := 1) (by norm_num)).differentiable one_ne_zero
        simpa [iteratedFDeriv_two_apply, fderiv_clm_apply_diag hdw_diff] using hint_left i
      exact ⟨hi_int.add ih.1, by rw [integral_add hi_int ih.1, ih.2]⟩
  have hint_sum_right : ∀ s : Finset (Fin d),
      Integrable (fun y ↦ ∑ i ∈ s, iteratedFDeriv ℝ 2 u y ![b i, b i] * w y) ∧
      (∫ y, ∑ i ∈ s, iteratedFDeriv ℝ 2 u y ![b i, b i] * w y) =
        ∑ i ∈ s, ∫ y, iteratedFDeriv ℝ 2 u y ![b i, b i] * w y := by
    intro s
    induction s using Finset.induction_on with
    | empty => simp
    | @insert i s hi ih =>
      simp only [Finset.sum_insert hi]
      have hi_int : Integrable (fun y ↦ iteratedFDeriv ℝ 2 u y ![b i, b i] * w y) := by
        have hdu_diff : Differentiable ℝ (fderiv ℝ u) :=
          (hu.fderiv_right (m := 1) (by norm_num)).differentiable one_ne_zero
        simpa [iteratedFDeriv_two_apply, fderiv_clm_apply_diag hdu_diff] using hint_right i
      exact ⟨hi_int.add ih.1, by rw [integral_add hi_int ih.1, ih.2]⟩
  simp_rw [laplacian_eq_iteratedFDeriv_orthonormalBasis _ b, Finset.mul_sum, Finset.sum_mul]
  rw [(hint_sum_left Finset.univ).2, (hint_sum_right Finset.univ).2]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  have h1 := integral_mul_fderiv_eq_neg_fderiv_mul_of_hasCompactSupport
    (hu.of_le one_le_two) hcu (hdw i) (b i)
  have h2 := integral_mul_fderiv_eq_neg_fderiv_mul_of_hasCompactSupport
    (hdu i) (hcdu i) (hw.of_le one_le_two) (b i)
  simp only [iteratedFDeriv_two_apply, Matrix.cons_val_zero, Matrix.cons_val_one,
    fderiv_clm_apply_diag ((hw.fderiv_right (m := 1) (by norm_num)).differentiable one_ne_zero),
    fderiv_clm_apply_diag ((hu.fderiv_right (m := 1) (by norm_num)).differentiable one_ne_zero)]
  linarith

private lemma contDiff_monomial_sub_const {d : ℕ} (c : EuclideanSpace ℝ (Fin d))
    (α : MultiIndex d) :
    ContDiff ℝ (⊤ : ℕ∞) (fun y : EuclideanSpace ℝ (Fin d) ↦
      MultiIndex.monomial (WithLp.ofLp (y - c)) α) := by
  simp_rw [MultiIndex.monomial_def]
  suffices ∀ s : Finset (Fin d), ContDiff ℝ (⊤ : ℕ∞)
      (fun y : EuclideanSpace ℝ (Fin d) ↦ ∏ i ∈ s, (y - c) i ^ α i) from this Finset.univ
  intro s
  induction s using Finset.induction_on with
  | empty => simpa using contDiff_const
  | @insert i s hi ih =>
    simp_rw [Finset.prod_insert hi]
    have hcoord : ContDiff ℝ (⊤ : ℕ∞) (fun y : EuclideanSpace ℝ (Fin d) ↦ (y - c) i) :=
      ((EuclideanSpace.proj i : EuclideanSpace ℝ (Fin d) →L[ℝ] ℝ).contDiff).comp
        ((contDiff_id (E := EuclideanSpace ℝ (Fin d))).sub contDiff_const)
    exact (hcoord.pow (α i)).mul ih

/-- Integration-by-parts formula for `PotentialTheory.vitushkinCoeff`, transferring `Δ` onto
`y ↦ ψ y * MultiIndex.monomial (WithLp.ofLp (y - c)) α` against `y ↦ f y - f c`. -/
theorem vitushkinCoeff_eq_integral_laplacian_mul {d : ℕ}
    {ψ f : EuclideanSpace ℝ (Fin d) → ℝ}
    (hψ : ContDiff ℝ 2 ψ) (hcψ : HasCompactSupport ψ)
    (hf : ContDiff ℝ 2 f)
    (c : EuclideanSpace ℝ (Fin d)) (α : MultiIndex d) :
    vitushkinCoeff d ψ f c α =
      -(((-1 : ℝ) ^ α.degree / (α.factorial : ℝ)) *
        ∫ y, Δ (fun z ↦ ψ z * MultiIndex.monomial (WithLp.ofLp (z - c)) α) y * (f y - f c)) := by
  let P : EuclideanSpace ℝ (Fin d) → ℝ := fun z ↦
    ψ z * MultiIndex.monomial (WithLp.ofLp (z - c)) α
  let w : EuclideanSpace ℝ (Fin d) → ℝ := fun z ↦ f z - f c
  have hP_cd : ContDiff ℝ 2 P :=
    hψ.mul ((contDiff_monomial_sub_const c α).of_le (by norm_num))
  have hP_cpt : HasCompactSupport P := hcψ.mul_right
  have hw_cd : ContDiff ℝ 2 w := hf.sub contDiff_const
  have hΔw : Δ w = Δ f := by
    have hdw1 : ContDiff ℝ 1 (fderiv ℝ w) := hw_cd.fderiv_right (m := 1) (by norm_num)
    have hdf1 : ContDiff ℝ 1 (fderiv ℝ f) := hf.fderiv_right (m := 1) (by norm_num)
    ext y
    rw [laplacian_eq_iteratedFDeriv_orthonormalBasis w (EuclideanSpace.basisFun (Fin d) ℝ),
      laplacian_eq_iteratedFDeriv_orthonormalBasis f (EuclideanSpace.basisFun (Fin d) ℝ)]
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    rw [iteratedFDeriv_two_apply, iteratedFDeriv_two_apply]
    simp only [Matrix.cons_val_zero, Matrix.cons_val_one,
      fderiv_clm_apply_diag (hdw1.differentiable one_ne_zero),
      fderiv_clm_apply_diag (hdf1.differentiable one_ne_zero)]
    have hfun : (fun z ↦ fderiv ℝ w z (EuclideanSpace.basisFun (Fin d) ℝ i)) =
        fun z ↦ fderiv ℝ f z (EuclideanSpace.basisFun (Fin d) ℝ i) := by
      ext z
      have h1 := (((hf.of_le one_le_two).differentiable one_ne_zero z).hasFDerivAt.sub_const
        (f c)).fderiv
      change fderiv ℝ (fun u ↦ f u - f c) z _ = _
      rw [h1]
    rw [hfun]
  rw [vitushkinCoeff_apply]
  congr 2
  have heq : ∫ y, ψ y * MultiIndex.monomial (WithLp.ofLp (y - c)) α * Δ f y =
      ∫ y, P y * Δ w y := by
    rw [hΔw]
  rw [heq, integral_mul_laplacian_eq_integral_laplacian_mul hP_cd hP_cpt hw_cd]

private lemma norm_monomial_sub_le {d : ℕ} (y c : EuclideanSpace ℝ (Fin d)) (α : MultiIndex d) :
    ‖MultiIndex.monomial (WithLp.ofLp (y - c)) α‖ ≤ ‖y - c‖ ^ α.degree := by
  rw [MultiIndex.monomial_def, Real.norm_eq_abs, Finset.abs_prod]
  calc
    ∏ i : Fin d, |(y - c) i ^ α i| = ∏ i : Fin d, |(y - c) i| ^ α i :=
          Finset.prod_congr rfl fun i _ ↦ abs_pow _ _
    _ ≤ ∏ i : Fin d, ‖y - c‖ ^ α i :=
          Finset.prod_le_prod₀ (fun _ _ ↦ by positivity) fun i _ ↦
            pow_le_pow_left₀ (abs_nonneg _)
              (by simpa only [Real.norm_eq_abs] using PiLp.norm_apply_le (y - c) i) _
    _ = ‖y - c‖ ^ α.degree := by rw [MultiIndex.degree_def, Finset.prod_pow_eq_pow_sum]

private lemma fderiv_monomial_sub_basis_eq {d : ℕ} (c y : EuclideanSpace ℝ (Fin d))
    (α : MultiIndex d) (i : Fin d) :
    fderiv ℝ (fun z : EuclideanSpace ℝ (Fin d) ↦ MultiIndex.monomial (WithLp.ofLp (z - c)) α) y
        (EuclideanSpace.basisFun (Fin d) ℝ i) =
      if α i = 0 then 0
      else (α i : ℝ) * ((y - c) i) ^ (α i - 1) *
        ∏ k ∈ Finset.univ.erase i, ((y - c) k) ^ (α k) := by
  let b := EuclideanSpace.basisFun (Fin d) ℝ
  let term : Fin d → EuclideanSpace ℝ (Fin d) → ℝ := fun k z ↦ ((z - c) k) ^ (α k)
  have hcoord_fd (k : Fin d) :
      HasFDerivAt (fun z : EuclideanSpace ℝ (Fin d) ↦ (z - c) k)
        (EuclideanSpace.proj k : EuclideanSpace ℝ (Fin d) →L[ℝ] ℝ) y :=
    (EuclideanSpace.proj k : EuclideanSpace ℝ (Fin d) →L[ℝ] ℝ).hasFDerivAt.comp y
      ((hasFDerivAt_id y).sub_const c)
  have hterm_hfd (k : Fin d) :
      HasFDerivAt (term k)
        (((α k : ℝ) * ((y - c) k) ^ (α k - 1)) •
          (EuclideanSpace.proj k : EuclideanSpace ℝ (Fin d) →L[ℝ] ℝ)) y :=
    (hasDerivAt_pow (α k) ((y - c) k)).comp_hasFDerivAt y (hcoord_fd k)
  have hprod : (fun z : EuclideanSpace ℝ (Fin d) ↦ MultiIndex.monomial (WithLp.ofLp (z - c)) α) =
      fun z ↦ ∏ k ∈ Finset.univ, term k z := by
    ext z; exact MultiIndex.monomial_def _ α
  rw [hprod, (HasFDerivAt.finsetProd (u := Finset.univ) fun k _ ↦ hterm_hfd k).fderiv,
    sum_apply]
  have hterm_fd (k : Fin d) :
      ((∏ j ∈ Finset.univ.erase k, term j y) •
        (((α k : ℝ) * ((y - c) k) ^ (α k - 1)) •
          (EuclideanSpace.proj k : EuclideanSpace ℝ (Fin d) →L[ℝ] ℝ))) (b i) =
        if k = i then
          if α i = 0 then 0
          else (α i : ℝ) * ((y - c) i) ^ (α i - 1) *
            ∏ j ∈ Finset.univ.erase i, ((y - c) j) ^ (α j)
        else 0 := by
    rw [smul_apply, smul_apply, smul_eq_mul, smul_eq_mul]
    by_cases hki : k = i
    · subst hki
      have h1 : (EuclideanSpace.proj k : EuclideanSpace ℝ (Fin d) →L[ℝ] ℝ) (b k) = 1 := by
        dsimp [b]
        rw [EuclideanSpace.basisFun_apply]
        change (Pi.single (M := fun _ : Fin d ↦ ℝ) k (1 : ℝ)) k = 1
        exact Pi.single_eq_same (M := fun _ : Fin d ↦ ℝ) k (1 : ℝ)
      rw [h1, mul_one]
      simp only [↓reduceIte]
      split_ifs with hαi
      · simp [hαi]
      · simp only [term]; ring
    · have h0 : (EuclideanSpace.proj k : EuclideanSpace ℝ (Fin d) →L[ℝ] ℝ) (b i) = 0 := by
        dsimp [b]
        rw [EuclideanSpace.basisFun_apply]
        change (Pi.single (M := fun _ : Fin d ↦ ℝ) i (1 : ℝ)) k = 0
        exact Pi.single_eq_of_ne (M := fun _ : Fin d ↦ ℝ) hki (1 : ℝ)
      rw [h0, mul_zero, mul_zero]
      simp only [hki, ↓reduceIte]
  rw [Finset.sum_eq_single i]
  · exact (hterm_fd i).trans (by simp)
  · intro k _ hki
    exact (hterm_fd k).trans (by simp [hki])
  · intro hnot; exact False.elim (hnot (Finset.mem_univ i))

private lemma norm_fderiv_monomial_sub_basis_le {d : ℕ} (c y : EuclideanSpace ℝ (Fin d))
    (α : MultiIndex d) (i : Fin d) :
    |fderiv ℝ (fun z : EuclideanSpace ℝ (Fin d) ↦ MultiIndex.monomial (WithLp.ofLp (z - c)) α) y
        (EuclideanSpace.basisFun (Fin d) ℝ i)| ≤
      (α.degree : ℝ) * ‖y - c‖ ^ (α.degree - 1) := by
  rw [fderiv_monomial_sub_basis_eq]
  split_ifs with hαi
  · rw [abs_zero]
    positivity
  · have hαi_pos : 1 ≤ α i := Nat.one_le_iff_ne_zero.mpr hαi
    have hdeg_eq : (α i - 1) + ∑ k ∈ Finset.univ.erase i, α k = α.degree - 1 := by
      have hsum : α i + ∑ k ∈ Finset.univ.erase i, α k = α.degree :=
        Finset.add_sum_erase Finset.univ α (Finset.mem_univ i)
      omega
    have hle_deg : (α i : ℝ) ≤ (α.degree : ℝ) := by
      exact_mod_cast MultiIndex.apply_le_degree α i
    rw [abs_mul, abs_mul, Nat.abs_cast, abs_pow, Finset.abs_prod]
    calc
      (α i : ℝ) * |(y - c) i| ^ (α i - 1) *
          ∏ k ∈ Finset.univ.erase i, |((y - c) k) ^ (α k)|
          ≤ (α.degree : ℝ) * ‖y - c‖ ^ (α i - 1) *
              ∏ k ∈ Finset.univ.erase i, ‖y - c‖ ^ (α k) := by
            gcongr with k _
            · exact (by simpa only [Real.norm_eq_abs] using PiLp.norm_apply_le (y - c) i)
            · rw [abs_pow]
              exact pow_le_pow_left₀ (abs_nonneg _)
                (by simpa only [Real.norm_eq_abs] using PiLp.norm_apply_le (y - c) k) _
      _ = (α.degree : ℝ) * (‖y - c‖ ^ (α i - 1) * ‖y - c‖ ^ ∑ k ∈ Finset.univ.erase i, α k) := by
            rw [Finset.prod_pow_eq_pow_sum, mul_assoc]
      _ = (α.degree : ℝ) * ‖y - c‖ ^ (α.degree - 1) := by
            rw [← pow_add, hdeg_eq]

private lemma norm_laplacian_monomial_sub_le {d : ℕ} (c y : EuclideanSpace ℝ (Fin d))
    (α : MultiIndex d) :
    |Δ (fun z : EuclideanSpace ℝ (Fin d) ↦ MultiIndex.monomial (WithLp.ofLp (z - c)) α) y| ≤
      (α.degree : ℝ) ^ 2 * ‖y - c‖ ^ (α.degree - 2) := by
  let b := EuclideanSpace.basisFun (Fin d) ℝ
  rw [laplacian_eq_iteratedFDeriv_orthonormalBasis _ b, ← Real.norm_eq_abs]
  have hterm (i : Fin d) :
      ‖iteratedFDeriv ℝ 2
          (fun z : EuclideanSpace ℝ (Fin d) ↦ MultiIndex.monomial (WithLp.ofLp (z - c)) α)
          y ![b i, b i]‖ ≤
        (α i : ℝ) * (α.degree : ℝ) * ‖y - c‖ ^ (α.degree - 2) := by
    rw [iteratedFDeriv_two_apply]
    simp only [Matrix.cons_val_zero, Matrix.cons_val_one]
    have hM1 : DifferentiableAt ℝ
        (fderiv ℝ fun z : EuclideanSpace ℝ (Fin d) ↦
          MultiIndex.monomial (WithLp.ofLp (z - c)) α) y :=
      (((contDiff_monomial_sub_const c α).fderiv_right (m := 1) (by norm_num)).differentiable
        one_ne_zero) y
    have hfd_eval :
        fderiv ℝ (fun z : EuclideanSpace ℝ (Fin d) ↦
          fderiv ℝ (fun w ↦ MultiIndex.monomial (WithLp.ofLp (w - c)) α) z (b i)) y =
          (ContinuousLinearMap.apply ℝ ℝ (b i)).comp
            (fderiv ℝ (fderiv ℝ fun z ↦ MultiIndex.monomial (WithLp.ofLp (z - c)) α) y) :=
      ((ContinuousLinearMap.apply ℝ ℝ (b i)).hasFDerivAt.comp y hM1.hasFDerivAt).fderiv
    have hrew_eval :
        ((fderiv ℝ (fderiv ℝ fun z ↦ MultiIndex.monomial (WithLp.ofLp (z - c)) α) y) (b i))
          (b i) =
          fderiv ℝ (fun z : EuclideanSpace ℝ (Fin d) ↦
            fderiv ℝ (fun w ↦ MultiIndex.monomial (WithLp.ofLp (w - c)) α) z (b i)) y (b i) := by
      rw [hfd_eval, ContinuousLinearMap.comp_apply, ContinuousLinearMap.apply_apply]
    rw [hrew_eval]
    have hfun : (fun z : EuclideanSpace ℝ (Fin d) ↦
        fderiv ℝ (fun w ↦ MultiIndex.monomial (WithLp.ofLp (w - c)) α) z (b i)) =
        fun z ↦ if α i = 0 then 0
          else (α i : ℝ) * (((z - c) i) ^ (α i - 1) *
            ∏ k ∈ Finset.univ.erase i, ((z - c) k) ^ (α k)) := by
      ext z
      rw [fderiv_monomial_sub_basis_eq]
      split_ifs <;> ring
    rw [hfun]
    split_ifs with hαi
    · simp only [fderiv_fun_const, zero_apply, norm_zero, ge_iff_le]; positivity
    · have hαi_pos : 1 ≤ α i := Nat.one_le_iff_ne_zero.mpr hαi
      let β : MultiIndex d := Function.update α i (α i - 1)
      have hβ_mon : ∀ z : EuclideanSpace ℝ (Fin d),
          ((z - c) i) ^ (α i - 1) * ∏ k ∈ Finset.univ.erase i, ((z - c) k) ^ (α k) =
            MultiIndex.monomial (WithLp.ofLp (z - c)) β := fun z ↦ by
        rw [MultiIndex.monomial_def, ← Finset.mul_prod_erase Finset.univ _ (Finset.mem_univ i)]
        simp only [β, Function.update_self]
        congr 1
        refine Finset.prod_congr rfl fun k hk ↦ ?_
        have hki : k ≠ i := (Finset.mem_erase.mp hk).1
        simp [hki]
      have hβ_deg : β.degree = α.degree - 1 := by
        rw [MultiIndex.degree_def, ← Finset.add_sum_erase Finset.univ _ (Finset.mem_univ i),
          MultiIndex.degree_def, ← Finset.add_sum_erase Finset.univ _ (Finset.mem_univ i)]
        have hsum_eq : ∑ k ∈ Finset.univ.erase i, β k = ∑ k ∈ Finset.univ.erase i, α k := by
          refine Finset.sum_congr rfl fun k hk ↦ ?_
          have hki : k ≠ i := (Finset.mem_erase.mp hk).1
          simp [β, hki]
        simp only [β, Function.update_self, hsum_eq]
        omega
      simp_rw [hβ_mon]
      have hfd_smul : fderiv ℝ (fun z : EuclideanSpace ℝ (Fin d) ↦
          (α i : ℝ) * MultiIndex.monomial (WithLp.ofLp (z - c)) β) y (b i) =
          (α i : ℝ) * fderiv ℝ (fun z ↦ MultiIndex.monomial (WithLp.ofLp (z - c)) β) y (b i) := by
        have hcd := ((contDiff_monomial_sub_const c β).differentiable (by simp) y).hasFDerivAt
        change fderiv ℝ ((α i : ℝ) •
          fun z ↦ MultiIndex.monomial (WithLp.ofLp (z - c)) β) y (b i) = _
        rw [(hcd.const_smul (α i : ℝ)).fderiv, smul_apply, smul_eq_mul]
      rw [hfd_smul, norm_mul, Real.norm_eq_abs, Real.norm_eq_abs, Nat.abs_cast]
      calc
        (α i : ℝ) * |fderiv ℝ (fun z ↦ MultiIndex.monomial (WithLp.ofLp (z - c)) β) y (b i)|
            ≤ (α i : ℝ) * ((β.degree : ℝ) * ‖y - c‖ ^ (β.degree - 1)) :=
              mul_le_mul_of_nonneg_left
                (norm_fderiv_monomial_sub_basis_le c y β i) (Nat.cast_nonneg _)
        _ ≤ (α i : ℝ) * ((α.degree : ℝ) * ‖y - c‖ ^ (α.degree - 2)) := by
              rw [hβ_deg]
              have hdeg_le : ((α.degree - 1 : ℕ) : ℝ) ≤ (α.degree : ℝ) := by
                exact_mod_cast Nat.sub_le _ _
              have hsub2 : α.degree - 1 - 1 = α.degree - 2 := by omega
              rw [hsub2]
              gcongr
        _ = (α i : ℝ) * (α.degree : ℝ) * ‖y - c‖ ^ (α.degree - 2) := by ring
  calc
    ‖∑ i : Fin d, iteratedFDeriv ℝ 2
        (fun z : EuclideanSpace ℝ (Fin d) ↦ MultiIndex.monomial (WithLp.ofLp (z - c)) α)
        y ![b i, b i]‖
        ≤ ∑ i : Fin d, ‖iteratedFDeriv ℝ 2
            (fun z : EuclideanSpace ℝ (Fin d) ↦ MultiIndex.monomial (WithLp.ofLp (z - c)) α)
            y ![b i, b i]‖ := norm_sum_le _ _
    _ ≤ ∑ i : Fin d, (α i : ℝ) * (α.degree : ℝ) * ‖y - c‖ ^ (α.degree - 2) :=
          Finset.sum_le_sum fun i _ ↦ hterm i
    _ = (∑ i : Fin d, (α i : ℝ)) * (α.degree : ℝ) * ‖y - c‖ ^ (α.degree - 2) := by
          rw [← Finset.sum_mul, ← Finset.sum_mul]
    _ = (α.degree : ℝ) ^ 2 * ‖y - c‖ ^ (α.degree - 2) := by
          rw [← Nat.cast_sum, ← MultiIndex.degree_def]
          ring

private lemma exists_geom_poly_bounds :
    ∃ K₁ K₂ : ℝ, 0 ≤ K₁ ∧ 0 ≤ K₂ ∧
      ∀ n : ℕ,
        (n : ℝ) * (3 / 4 : ℝ) ^ (n - 1) ≤ K₁ ∧
          (n : ℝ) ^ 2 * (3 / 4 : ℝ) ^ (n - 2) ≤ K₂ := by
  have ht1 : Tendsto (fun n : ℕ ↦ (n : ℝ) * (3 / 4 : ℝ) ^ n) atTop (𝓝 0) :=
    tendsto_self_mul_const_pow_of_lt_one (by norm_num) (by norm_num)
  have ht2 : Tendsto (fun n : ℕ ↦ (n : ℝ) ^ 2 * (3 / 4 : ℝ) ^ n) atTop (𝓝 0) :=
    tendsto_pow_const_mul_const_pow_of_lt_one 2 (by norm_num) (by norm_num)
  obtain ⟨B₁, hB₁⟩ := ht1.bddAbove_range
  obtain ⟨B₂, hB₂⟩ := ht2.bddAbove_range
  refine ⟨max 0 ((4 / 3 : ℝ) * B₁), max 0 ((16 / 9 : ℝ) * B₂), le_max_left _ _, le_max_left _ _,
    fun n ↦ ?_⟩
  have hb1 : (n : ℝ) * (3 / 4 : ℝ) ^ n ≤ B₁ := hB₁ (mem_range_self n)
  have hb2 : (n : ℝ) ^ 2 * (3 / 4 : ℝ) ^ n ≤ B₂ := hB₂ (mem_range_self n)
  constructor
  · cases n with
    | zero => simp
    | succ m =>
      have hpow : (3 / 4 : ℝ) ^ m = (4 / 3 : ℝ) * (3 / 4 : ℝ) ^ (m + 1) := by
        rw [pow_succ]; ring
      calc
        ((m + 1 : ℕ) : ℝ) * (3 / 4 : ℝ) ^ m
            = (4 / 3 : ℝ) * (((m + 1 : ℕ) : ℝ) * (3 / 4 : ℝ) ^ (m + 1)) := by rw [hpow]; ring
        _ ≤ (4 / 3 : ℝ) * B₁ := mul_le_mul_of_nonneg_left hb1 (by norm_num)
        _ ≤ max 0 ((4 / 3 : ℝ) * B₁) := le_max_right _ _
  · rcases lt_or_ge n 2 with hn | hn
    · interval_cases n
      · simp
      · simp only [Nat.cast_one, one_pow, one_mul, Nat.reduceSub, pow_zero] at hb2 ⊢
        exact (by linarith : (1 : ℝ) ≤ (16 / 9 : ℝ) * B₂).trans (le_max_right _ _)
    · have hpow : (3 / 4 : ℝ) ^ (n - 2) = (16 / 9 : ℝ) * (3 / 4 : ℝ) ^ n := by
        have h1 : (3 / 4 : ℝ) ^ n = (3 / 4 : ℝ) ^ 2 * (3 / 4 : ℝ) ^ (n - 2) := by
          rw [← pow_add, Nat.add_sub_of_le hn]
        linarith
      calc
        (n : ℝ) ^ 2 * (3 / 4 : ℝ) ^ (n - 2)
            = (16 / 9 : ℝ) * ((n : ℝ) ^ 2 * (3 / 4 : ℝ) ^ n) := by rw [hpow]; ring
        _ ≤ (16 / 9 : ℝ) * B₂ := mul_le_mul_of_nonneg_left hb2 (by norm_num)
        _ ≤ max 0 ((16 / 9 : ℝ) * B₂) := le_max_right _ _

/-- **Factorial-scale multipole coefficient decay**: for `d ≥ 3`, there exists a dimensional
constant `C_d > 0` such that for every modulus `ω`, every `ω`-Lipschitz `f ∈ C^4_c(ℝ^d)`, every
dyadic cube `Metric.gridCube j a`, every anchor `c ∈ Metric.gridCube j a`, and every multi-index
`α : MultiIndex d`,
`‖vitushkinCoeff d (dyadicBump j a) f c α‖ ≤ (C_d / α!) * modulusLipSeminorm ω f * ω (2⁻¹ ^ j) *`
`(2 * Real.sqrt d * 2⁻¹ ^ j) ^ (|α| + d - 2)`. -/
theorem exists_norm_vitushkinCoeff_dyadicBump_le (d : ℕ) (hd : 3 ≤ d) :
    ∃ C_d : ℝ, 0 < C_d ∧
      ∀ (ω : ℝ → ℝ), Real.IsContinuityModulus ω →
      ∀ (f : EuclideanSpace ℝ (Fin d) → ℝ), ContDiff ℝ 4 f → HasCompactSupport f →
        Metric.IsModulusLipschitz ω f →
      ∀ (j : ℕ) (a : Fin d → ℤ) (c : EuclideanSpace ℝ (Fin d)),
        c ∈ Metric.gridCube j a →
      ∀ (α : MultiIndex d),
        ‖vitushkinCoeff d (dyadicBump j a) f c α‖ ≤
          (C_d / (α.factorial : ℝ)) * Metric.modulusLipSeminorm ω f * ω (2⁻¹ ^ j) *
            (2 * Real.sqrt d * 2⁻¹ ^ j) ^ (α.degree + d - 2) := by
  obtain ⟨C₁, hC₁, hbound₁⟩ := norm_iteratedFDeriv_dyadicBump_le d 1
  obtain ⟨C₂, hC₂, hbound₂⟩ := norm_iteratedFDeriv_dyadicBump_le d 2
  obtain ⟨K₁, K₂, hK₁, hK₂, hgp⟩ := exists_geom_poly_bounds
  have hd3 : (3 : ℝ) ≤ d := by exact_mod_cast hd
  have hd2 : 2 ≤ d := by omega
  have hfin : Module.finrank ℝ (EuclideanSpace ℝ (Fin d)) = d := finrank_euclideanSpace_fin
  let ω_d : ℝ := volume.real (Metric.ball (0 : EuclideanSpace ℝ (Fin d)) 1)
  have hω_d : 0 < ω_d := TauCeti.volume_real_unitBall_pos d
  let M_ω : ℝ := max 1 (2 * Real.sqrt d)
  let C_d : ℝ :=
    M_ω * ω_d * ((d : ℝ) * C₂ * (2 * Real.sqrt d) ^ 2 +
      2 * (d : ℝ) * C₁ * K₁ * (2 * Real.sqrt d) + K₂) + 1
  have hC_d : 0 < C_d := by positivity
  refine ⟨C_d, hC_d, fun ω hω f hf _ hf_lip j a c hc α ↦ ?_⟩
  let ψ : EuclideanSpace ℝ (Fin d) → ℝ := dyadicBump j a
  let R : ℝ := 2 * Real.sqrt d * 2⁻¹ ^ j
  have hR : 0 < R := by
    have : 0 < Real.sqrt d := Real.sqrt_pos.mpr (by linarith)
    positivity
  have hsupp_R : tsupport ψ ⊆ Metric.closedBall c R := by
    intro y hy
    rw [mem_closedBall]
    exact Metric.dist_le_two_mul_sqrt_mul_of_mem_dilatedGridCube
      (subset_closure (interior_subset
        (tsupport_dyadicBump_subset_interior_dilatedGridCube j a hy)))
      (subset_closure hc)
  have hnorm_three_quarters : ∀ y ∈ tsupport ψ, ‖y - c‖ ≤ (3 / 4 : ℝ) * R := by
    intro y hy
    have hy_cl := subset_closure
      (interior_subset (tsupport_dyadicBump_subset_interior_dilatedGridCube j a hy))
    rw [Metric.dilatedGridCube_def, Metric.dilatedAxisCube_def,
      Metric.closure_axisCube _ (by positivity)] at hy_cl
    have hc_m := Metric.mem_gridCube.mp hc
    have hcoord : ∀ i : Fin d, |y i - c i| ≤ (3 / 2 : ℝ) * 2⁻¹ ^ j := fun i ↦ by
      obtain ⟨hy1, hy2⟩ := hy_cl i
      obtain ⟨hc1, hc2⟩ := hc_m i
      change (a i : ℝ) * 2⁻¹ ^ j - 2⁻¹ ^ j / 2 ≤ y i at hy1
      change y i ≤ (a i : ℝ) * 2⁻¹ ^ j - 2⁻¹ ^ j / 2 + 2 * 2⁻¹ ^ j at hy2
      rw [abs_le]
      constructor <;> linarith
    have hdist : dist y c ≤ Real.sqrt d * ((3 / 2 : ℝ) * 2⁻¹ ^ j) := by
      rw [EuclideanSpace.dist_eq]
      have hsum : ∑ i : Fin d, dist (y i) (c i) ^ 2 ≤
          (d : ℝ) * ((3 / 2 : ℝ) * 2⁻¹ ^ j) ^ 2 := by
        calc
          ∑ i : Fin d, dist (y i) (c i) ^ 2
              ≤ ∑ _i : Fin d, ((3 / 2 : ℝ) * 2⁻¹ ^ j) ^ 2 :=
                Finset.sum_le_sum fun i _ ↦ by
                  rw [Real.dist_eq, sq_abs]
                  exact sq_le_sq' (by linarith [abs_le.mp (hcoord i)]) (abs_le.mp (hcoord i)).2
          _ = (d : ℝ) * ((3 / 2 : ℝ) * 2⁻¹ ^ j) ^ 2 := by simp
      calc
        Real.sqrt (∑ i : Fin d, dist (y i) (c i) ^ 2)
            ≤ Real.sqrt ((d : ℝ) * ((3 / 2 : ℝ) * 2⁻¹ ^ j) ^ 2) := Real.sqrt_le_sqrt hsum
        _ = Real.sqrt d * ((3 / 2 : ℝ) * 2⁻¹ ^ j) := by
              rw [Real.sqrt_mul (Nat.cast_nonneg d), Real.sqrt_sq (by positivity)]
    rw [← dist_eq_norm]
    calc
      dist y c ≤ Real.sqrt d * ((3 / 2 : ℝ) * 2⁻¹ ^ j) := hdist
      _ = (3 / 4 : ℝ) * R := by dsimp [R]; ring
  have hf_diff : ∀ y ∈ tsupport ψ,
      |f y - f c| ≤ Metric.modulusLipSeminorm ω f * M_ω * ω (2⁻¹ ^ j) := by
    intro y hy
    have hdist : dist y c ≤ (2 * Real.sqrt d) * 2⁻¹ ^ j := by
      have hpow : (0 : ℝ) < 2⁻¹ ^ j := by positivity
      have hsq : 0 ≤ Real.sqrt d := Real.sqrt_nonneg d
      rw [dist_eq_norm]
      have h34 := hnorm_three_quarters y hy
      dsimp [R] at h34
      nlinarith
    have hω1 : ω (dist y c) ≤ ω ((2 * Real.sqrt d) * 2⁻¹ ^ j) :=
      hω.monotoneOn dist_nonneg (Set.mem_Ici.mpr (by positivity)) hdist
    have hω2 : ω ((2 * Real.sqrt d) * 2⁻¹ ^ j) ≤ M_ω * ω (2⁻¹ ^ j) :=
      hω.le_max_one_mul (by positivity) (by positivity)
    calc
      |f y - f c| = dist (f y) (f c) := (Real.dist_eq _ _).symm
      _ ≤ Metric.modulusLipSeminorm ω f * ω (dist y c) :=
            Metric.dist_le_modulusLipSeminorm_mul hf_lip y c
      _ ≤ Metric.modulusLipSeminorm ω f * (M_ω * ω (2⁻¹ ^ j)) :=
            mul_le_mul_of_nonneg_left (hω1.trans hω2) (Metric.modulusLipSeminorm_nonneg ω f)
      _ = Metric.modulusLipSeminorm ω f * M_ω * ω (2⁻¹ ^ j) := by ring
  let b := EuclideanSpace.basisFun (Fin d) ℝ
  let M_α : EuclideanSpace ℝ (Fin d) → ℝ := fun z ↦
    MultiIndex.monomial (WithLp.ofLp (z - c)) α
  have hM_cd : ContDiff ℝ 2 M_α :=
    (contDiff_monomial_sub_const c α).of_le (by norm_num)
  have hψ_cd : ContDiff ℝ 2 ψ := contDiff_dyadicBump j a
  have hψ_cpt : HasCompactSupport ψ := hasCompactSupport_dyadicBump j a
  have hscale : (2 : ℝ) ^ j * R = 2 * Real.sqrt d := by
    dsimp [R]
    rw [mul_comm (2 * Real.sqrt d), ← mul_assoc, ← mul_pow, mul_inv_cancel₀ two_ne_zero,
      one_pow, one_mul]
  have htsupp_prod : tsupport (Δ (fun z ↦ ψ z * M_α z)) ⊆ tsupport ψ :=
    (tsupport_laplacian_subset _).trans (tsupport_mul_subset_left (f := ψ) (g := M_α))
  have hint_eq :
      ∫ y, Δ (fun z ↦ ψ z * M_α z) y * (f y - f c) =
        ∫ y in Metric.closedBall c R, Δ (fun z ↦ ψ z * M_α z) y * (f y - f c) := by
    rw [← integral_indicator measurableSet_closedBall]
    refine integral_congr_ae (Eventually.of_forall fun y ↦ ?_)
    by_cases hy : y ∈ Metric.closedBall c R
    · simp [hy]
    · have hy_not : y ∉ tsupport (Δ (fun z ↦ ψ z * M_α z)) :=
        fun hmem ↦ hy (hsupp_R (htsupp_prod hmem))
      simp [hy, image_eq_zero_of_notMem_tsupport hy_not]
  have hΔψ_bound : ∀ y : EuclideanSpace ℝ (Fin d),
      |Δ ψ y| ≤ (d : ℝ) * C₂ * ((2 : ℝ) ^ j) ^ 2 := by
    intro y
    rw [laplacian_eq_iteratedFDeriv_orthonormalBasis ψ b, ← Real.norm_eq_abs]
    calc
      ‖∑ i : Fin d, iteratedFDeriv ℝ 2 ψ y ![b i, b i]‖
          ≤ ∑ i : Fin d, ‖iteratedFDeriv ℝ 2 ψ y ![b i, b i]‖ := norm_sum_le _ _
      _ ≤ ∑ _i : Fin d, C₂ * ((2 : ℝ) ^ j) ^ 2 := by
            refine Finset.sum_le_sum fun i _ ↦ ?_
            calc
              ‖iteratedFDeriv ℝ 2 ψ y ![b i, b i]‖
                  ≤ ‖iteratedFDeriv ℝ 2 ψ y‖ *
                      ∏ k : Fin 2, ‖(![b i, b i] : Fin 2 → _) k‖ :=
                    ContinuousMultilinearMap.le_opNorm _ _
              _ = ‖iteratedFDeriv ℝ 2 ψ y‖ := by simp [Fin.prod_univ_two, b]
              _ ≤ C₂ * ((2 : ℝ) ^ j) ^ 2 := hbound₂ j a y
      _ = (d : ℝ) * C₂ * ((2 : ℝ) ^ j) ^ 2 := by simp [mul_assoc]
  have hψ1_bound : ∀ (i : Fin d) (y : EuclideanSpace ℝ (Fin d)),
      |fderiv ℝ ψ y (b i)| ≤ C₁ * (2 : ℝ) ^ j := by
    intro i y
    rw [← Real.norm_eq_abs, ← iteratedFDeriv_one_apply (m := fun _ ↦ b i)]
    calc
      ‖iteratedFDeriv ℝ 1 ψ y (fun _ ↦ b i)‖
          ≤ ‖iteratedFDeriv ℝ 1 ψ y‖ * ∏ _ : Fin 1, ‖b i‖ :=
            ContinuousMultilinearMap.le_opNorm _ _
      _ = ‖iteratedFDeriv ℝ 1 ψ y‖ := by simp [b]
      _ ≤ C₁ * ((2 : ℝ) ^ j) ^ 1 := hbound₁ j a y
      _ = C₁ * (2 : ℝ) ^ j := by ring
  let B₁ : ℝ := (d : ℝ) * C₂ * ((2 : ℝ) ^ j) ^ 2 * R ^ α.degree
  let B₂ : ℝ :=
    if α.degree = 0 then 0 else 2 * (d : ℝ) * C₁ * K₁ * (2 : ℝ) ^ j * R ^ (α.degree - 1)
  let B₃ : ℝ := if α.degree ≤ 1 then 0 else K₂ * R ^ (α.degree - 2)
  have hB₁_nn : 0 ≤ B₁ := by positivity
  have hB₂_nn : 0 ≤ B₂ := by dsimp [B₂]; split_ifs <;> positivity
  have hB₃_nn : 0 ≤ B₃ := by dsimp [B₃]; split_ifs <;> positivity
  have hterm_m2 : ∀ y ∈ tsupport ψ, |Δ ψ y * M_α y| ≤ B₁ := by
    intro y hy
    rw [abs_mul]
    have hM_le : |M_α y| ≤ R ^ α.degree := by
      rw [← Real.norm_eq_abs]
      calc
        ‖M_α y‖ ≤ ‖y - c‖ ^ α.degree := norm_monomial_sub_le y c α
        _ ≤ R ^ α.degree :=
              pow_le_pow_left₀ (norm_nonneg _)
                ((hnorm_three_quarters y hy).trans (by nlinarith)) _
    exact mul_le_mul (hΔψ_bound y) hM_le (abs_nonneg _) (by positivity)
  have hterm_m1 : ∀ y ∈ tsupport ψ,
      |2 * ∑ i : Fin d, fderiv ℝ ψ y (b i) * fderiv ℝ M_α y (b i)| ≤ B₂ := by
    intro y hy
    dsimp [B₂]
    split_ifs with hdeg0
    · have hzero : ∀ i : Fin d, fderiv ℝ M_α y (b i) = 0 := fun i ↦ by
        have hle := norm_fderiv_monomial_sub_basis_le c y α i
        rw [hdeg0, Nat.cast_zero, zero_mul] at hle
        exact abs_nonpos_iff.mp hle
      simp [hzero]
    · have hM1_le : ∀ i : Fin d, |fderiv ℝ M_α y (b i)| ≤ K₁ * R ^ (α.degree - 1) := fun i ↦ by
        calc
          |fderiv ℝ M_α y (b i)|
              ≤ (α.degree : ℝ) * ‖y - c‖ ^ (α.degree - 1) :=
                norm_fderiv_monomial_sub_basis_le c y α i
          _ ≤ (α.degree : ℝ) * ((3 / 4 : ℝ) * R) ^ (α.degree - 1) :=
                mul_le_mul_of_nonneg_left
                  (pow_le_pow_left₀ (norm_nonneg _) (hnorm_three_quarters y hy) _)
                  (Nat.cast_nonneg _)
          _ = ((α.degree : ℝ) * (3 / 4 : ℝ) ^ (α.degree - 1)) * R ^ (α.degree - 1) := by
                rw [mul_pow]; ring
          _ ≤ K₁ * R ^ (α.degree - 1) :=
                mul_le_mul_of_nonneg_right (hgp α.degree).1 (pow_nonneg hR.le _)
      rw [abs_mul, abs_of_pos (by norm_num : (0 : ℝ) < 2)]
      calc
        2 * |∑ i : Fin d, fderiv ℝ ψ y (b i) * fderiv ℝ M_α y (b i)|
            ≤ 2 * ∑ i : Fin d, |fderiv ℝ ψ y (b i) * fderiv ℝ M_α y (b i)| :=
              mul_le_mul_of_nonneg_left (Finset.abs_sum_le_sum_abs _ _) (by norm_num)
        _ ≤ 2 * ∑ _i : Fin d, (C₁ * (2 : ℝ) ^ j) * (K₁ * R ^ (α.degree - 1)) := by
              refine mul_le_mul_of_nonneg_left (Finset.sum_le_sum fun i _ ↦ ?_) (by norm_num)
              rw [abs_mul]
              exact mul_le_mul (hψ1_bound i y) (hM1_le i) (abs_nonneg _) (by positivity)
        _ = 2 * (d : ℝ) * C₁ * K₁ * (2 : ℝ) ^ j * R ^ (α.degree - 1) := by
              simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
              ring
  have hterm_m0 : ∀ y ∈ tsupport ψ, |ψ y * Δ M_α y| ≤ B₃ := by
    intro y hy
    dsimp [B₃]
    split_ifs with hdeg1
    · have hlap0 : Δ M_α y = 0 := by
        rcases Nat.le_one_iff_eq_zero_or_eq_one.mp hdeg1 with h0 | h1
        · have hle := norm_laplacian_monomial_sub_le c y α
          rw [h0] at hle
          simp only [Nat.cast_zero, ne_eq, OfNat.ofNat_ne_zero, not_false_eq_true, zero_pow,
            zero_mul, abs_nonpos_iff] at hle
          exact hle
        · rw [laplacian_eq_iteratedFDeriv_orthonormalBasis M_α b]
          refine Finset.sum_eq_zero fun i _ ↦ ?_
          rw [iteratedFDeriv_two_apply]
          simp only [Matrix.cons_val_zero, Matrix.cons_val_one]
          have hfun : (fun z : EuclideanSpace ℝ (Fin d) ↦ fderiv ℝ M_α z (b i)) =
              fun _ ↦ if α i = 0 then 0 else (α i : ℝ) := by
            ext z
            change fderiv ℝ (fun w ↦ MultiIndex.monomial (WithLp.ofLp (w - c)) α) z (b i) = _
            rw [fderiv_monomial_sub_basis_eq]
            split_ifs with hαi
            · rfl
            · have hαi_le : α i ≤ 1 := h1 ▸ MultiIndex.apply_le_degree α i
              have hαi_eq : α i = 1 := by omega
              have hrest : ∀ k ∈ Finset.univ.erase i, α k = 0 := fun k hk ↦ by
                have hsum := Finset.add_sum_erase Finset.univ α (Finset.mem_univ i)
                rw [← MultiIndex.degree_def, h1] at hsum
                have hle_sum : α k ≤ ∑ m ∈ Finset.univ.erase i, α m :=
                  Finset.single_le_sum (fun _ _ ↦ Nat.zero_le _) hk
                omega
              have hprod1 : ∏ k ∈ Finset.univ.erase i, ((z - c) k) ^ (α k) = 1 :=
                Finset.prod_eq_one fun k hk ↦ by simp [hrest k hk]
              simp only [PiLp.sub_apply] at hprod1
              simp [hαi_eq, hprod1]
          have hM1 : DifferentiableAt ℝ (fderiv ℝ M_α) y :=
            ((hM_cd.fderiv_right (m := 1) (by norm_num)).differentiable one_ne_zero) y
          have hfd_eval : fderiv ℝ (fun z ↦ fderiv ℝ M_α z (b i)) y =
              (ContinuousLinearMap.apply ℝ ℝ (b i)).comp (fderiv ℝ (fderiv ℝ M_α) y) :=
            ((ContinuousLinearMap.apply ℝ ℝ (b i)).hasFDerivAt.comp y hM1.hasFDerivAt).fderiv
          have hzero_val : fderiv ℝ (fun z ↦ fderiv ℝ M_α z (b i)) y (b i) = 0 := by
            rw [hfun]
            simp
          rw [hfd_eval, ContinuousLinearMap.comp_apply,
            ContinuousLinearMap.apply_apply] at hzero_val
          exact hzero_val
      simp [hlap0]
    · have hψ_le : |ψ y| ≤ 1 := by
        rw [abs_of_nonneg (dyadicBump_nonneg j a y)]
        exact dyadicBump_le_one j a y
      have hΔM_le : |Δ M_α y| ≤ K₂ * R ^ (α.degree - 2) := by
        calc
          |Δ M_α y| ≤ (α.degree : ℝ) ^ 2 * ‖y - c‖ ^ (α.degree - 2) :=
            norm_laplacian_monomial_sub_le c y α
          _ ≤ (α.degree : ℝ) ^ 2 * ((3 / 4 : ℝ) * R) ^ (α.degree - 2) :=
                mul_le_mul_of_nonneg_left
                  (pow_le_pow_left₀ (norm_nonneg _) (hnorm_three_quarters y hy) _)
                  (sq_nonneg _)
          _ = ((α.degree : ℝ) ^ 2 * (3 / 4 : ℝ) ^ (α.degree - 2)) * R ^ (α.degree - 2) := by
                rw [mul_pow]; ring
          _ ≤ K₂ * R ^ (α.degree - 2) :=
                mul_le_mul_of_nonneg_right (hgp α.degree).2 (pow_nonneg hR.le _)
      rw [abs_mul]
      simpa using mul_le_mul hψ_le hΔM_le (abs_nonneg _) zero_le_one
  let L_val : ℝ := Metric.modulusLipSeminorm ω f
  have hL_nn : 0 ≤ L_val := Metric.modulusLipSeminorm_nonneg ω f
  have hω_nn : 0 ≤ ω (2⁻¹ ^ j) := hω.nonneg (by positivity)
  let K_int : ℝ := (B₁ + B₂ + B₃) * (L_val * M_ω * ω (2⁻¹ ^ j))
  have hK_int : 0 ≤ K_int := by positivity
  have hpt_bound : ∀ y ∈ Metric.closedBall c R,
      ‖Δ (fun z ↦ ψ z * M_α z) y * (f y - f c)‖ ≤ K_int := by
    intro y _
    by_cases hy : y ∈ tsupport ψ
    · rw [norm_mul, Real.norm_eq_abs, Real.norm_eq_abs]
      have hΔ_le : |Δ (fun z ↦ ψ z * M_α z) y| ≤ B₁ + B₂ + B₃ := by
        rw [laplacian_mul_apply hψ_cd hM_cd y]
        calc
          |Δ ψ y * M_α y +
              2 * ∑ i : Fin d, fderiv ℝ ψ y (b i) * fderiv ℝ M_α y (b i) +
              ψ y * Δ M_α y|
              ≤ |Δ ψ y * M_α y +
                  2 * ∑ i : Fin d, fderiv ℝ ψ y (b i) * fderiv ℝ M_α y (b i)| +
                |ψ y * Δ M_α y| := abs_add_le _ _
          _ ≤ |Δ ψ y * M_α y| +
                |2 * ∑ i : Fin d, fderiv ℝ ψ y (b i) * fderiv ℝ M_α y (b i)| +
                |ψ y * Δ M_α y| := by gcongr; exact abs_add_le _ _
          _ ≤ B₁ + B₂ + B₃ := add_le_add (add_le_add (hterm_m2 y hy) (hterm_m1 y hy))
                (hterm_m0 y hy)
      exact mul_le_mul hΔ_le (hf_diff y hy) (abs_nonneg _) (by positivity)
    · have hy_not : y ∉ tsupport (Δ (fun z ↦ ψ z * M_α z)) :=
        fun hmem ↦ hy (htsupp_prod hmem)
      simp [image_eq_zero_of_notMem_tsupport hy_not, hK_int]
  have hvol_ball : volume.real (Metric.closedBall c R) = ω_d * R ^ d := by
    simp only [Measure.real, Measure.addHaar_closedBall volume c hR.le, hfin,
      ENNReal.toReal_mul, ENNReal.toReal_ofReal (pow_nonneg hR.le d), ω_d]
    ring
  have hR_m2 : ((2 : ℝ) ^ j) ^ 2 * R ^ α.degree * R ^ d =
      (2 * Real.sqrt d) ^ 2 * R ^ (α.degree + d - 2) := by
    have hexp : α.degree + d = (α.degree + d - 2) + 2 := by omega
    have hpowR : R ^ (α.degree + d) = R ^ 2 * R ^ (α.degree + d - 2) := by
      rw [congrArg (fun k : ℕ ↦ R ^ k) hexp, add_comm (α.degree + d - 2) 2, pow_add]
    calc
      ((2 : ℝ) ^ j) ^ 2 * R ^ α.degree * R ^ d
          = ((2 : ℝ) ^ j) ^ 2 * R ^ (α.degree + d) := by rw [pow_add, mul_assoc]
      _ = ((2 : ℝ) ^ j) ^ 2 * (R ^ 2 * R ^ (α.degree + d - 2)) := by rw [hpowR]
      _ = ((2 : ℝ) ^ j * R) ^ 2 * R ^ (α.degree + d - 2) := by rw [mul_pow]; ring
      _ = (2 * Real.sqrt d) ^ 2 * R ^ (α.degree + d - 2) := by rw [hscale]
  have hR_m1 : B₂ * R ^ d ≤
      2 * (d : ℝ) * C₁ * K₁ * (2 * Real.sqrt d) * R ^ (α.degree + d - 2) := by
    dsimp [B₂]
    split_ifs with hdeg0
    · simp only [zero_mul]; positivity
    · have hexp : α.degree - 1 + d = (α.degree + d - 2) + 1 := by omega
      refine le_of_eq ?_
      calc
        2 * (d : ℝ) * C₁ * K₁ * (2 : ℝ) ^ j * R ^ (α.degree - 1) * R ^ d
            = 2 * (d : ℝ) * C₁ * K₁ * (2 : ℝ) ^ j * R ^ (α.degree - 1 + d) := by
              rw [pow_add]; ring
        _ = 2 * (d : ℝ) * C₁ * K₁ * (2 : ℝ) ^ j * R ^ ((α.degree + d - 2) + 1) := by
              rw [hexp]
        _ = 2 * (d : ℝ) * C₁ * K₁ * ((2 : ℝ) ^ j * R) * R ^ (α.degree + d - 2) := by
              rw [pow_add, pow_one]; ring
        _ = 2 * (d : ℝ) * C₁ * K₁ * (2 * Real.sqrt d) * R ^ (α.degree + d - 2) := by
              rw [hscale]
  have hR_m0 : B₃ * R ^ d ≤ K₂ * R ^ (α.degree + d - 2) := by
    dsimp [B₃]
    split_ifs with hdeg1
    · simp only [zero_mul]; positivity
    · have hexp : α.degree - 2 + d = α.degree + d - 2 := by omega
      refine le_of_eq ?_
      calc
        K₂ * R ^ (α.degree - 2) * R ^ d = K₂ * R ^ (α.degree - 2 + d) := by
          rw [pow_add]; ring
        _ = K₂ * R ^ (α.degree + d - 2) := by rw [hexp]
  have hint_bound :
      ‖∫ y, Δ (fun z ↦ ψ z * M_α z) y * (f y - f c)‖ ≤
        C_d * L_val * ω (2⁻¹ ^ j) * R ^ (α.degree + d - 2) := by
    rw [hint_eq]
    calc
      ‖∫ y in Metric.closedBall c R, Δ (fun z ↦ ψ z * M_α z) y * (f y - f c)‖
          ≤ ∫ _y in Metric.closedBall c R, K_int :=
            norm_integral_le_of_norm_le (integrableOn_const (hs := measure_closedBall_lt_top.ne))
              (ae_restrict_of_forall_mem measurableSet_closedBall hpt_bound)
      _ = volume.real (Metric.closedBall c R) * K_int := by
            rw [setIntegral_const, smul_eq_mul]
      _ = (ω_d * ((B₁ + B₂ + B₃) * R ^ d)) * (L_val * M_ω * ω (2⁻¹ ^ j)) := by
            rw [hvol_ball]
            dsimp [K_int]
            ring
      _ ≤ (ω_d * ((d : ℝ) * C₂ * (2 * Real.sqrt d) ^ 2 * R ^ (α.degree + d - 2) +
              2 * (d : ℝ) * C₁ * K₁ * (2 * Real.sqrt d) * R ^ (α.degree + d - 2) +
              K₂ * R ^ (α.degree + d - 2))) * (L_val * M_ω * ω (2⁻¹ ^ j)) := by
            have hsum_R : (B₁ + B₂ + B₃) * R ^ d ≤
                (d : ℝ) * C₂ * (2 * Real.sqrt d) ^ 2 * R ^ (α.degree + d - 2) +
                  2 * (d : ℝ) * C₁ * K₁ * (2 * Real.sqrt d) * R ^ (α.degree + d - 2) +
                  K₂ * R ^ (α.degree + d - 2) := by
              have hB1R : B₁ * R ^ d =
                  (d : ℝ) * C₂ * (2 * Real.sqrt d) ^ 2 * R ^ (α.degree + d - 2) := by
                dsimp [B₁]
                calc
                  (d : ℝ) * C₂ * ((2 : ℝ) ^ j) ^ 2 * R ^ α.degree * R ^ d
                      = (d : ℝ) * C₂ * (((2 : ℝ) ^ j) ^ 2 * R ^ α.degree * R ^ d) := by ring
                  _ = (d : ℝ) * C₂ * ((2 * Real.sqrt d) ^ 2 * R ^ (α.degree + d - 2)) := by
                        rw [hR_m2]
                  _ = (d : ℝ) * C₂ * (2 * Real.sqrt d) ^ 2 * R ^ (α.degree + d - 2) := by ring
              calc
                (B₁ + B₂ + B₃) * R ^ d = B₁ * R ^ d + B₂ * R ^ d + B₃ * R ^ d := by ring
                _ ≤ (d : ℝ) * C₂ * (2 * Real.sqrt d) ^ 2 * R ^ (α.degree + d - 2) +
                      2 * (d : ℝ) * C₁ * K₁ * (2 * Real.sqrt d) * R ^ (α.degree + d - 2) +
                      K₂ * R ^ (α.degree + d - 2) :=
                      add_le_add (add_le_add hB1R.le hR_m1) hR_m0
            gcongr
      _ ≤ C_d * L_val * ω (2⁻¹ ^ j) * R ^ (α.degree + d - 2) := by
            have hcoeff : M_ω * ω_d * ((d : ℝ) * C₂ * (2 * Real.sqrt d) ^ 2 +
                2 * (d : ℝ) * C₁ * K₁ * (2 * Real.sqrt d) + K₂) ≤ C_d := by
              dsimp [C_d]; linarith
            calc
              (ω_d * ((d : ℝ) * C₂ * (2 * Real.sqrt d) ^ 2 * R ^ (α.degree + d - 2) +
                  2 * (d : ℝ) * C₁ * K₁ * (2 * Real.sqrt d) * R ^ (α.degree + d - 2) +
                  K₂ * R ^ (α.degree + d - 2))) * (L_val * M_ω * ω (2⁻¹ ^ j))
                  = (M_ω * ω_d * ((d : ℝ) * C₂ * (2 * Real.sqrt d) ^ 2 +
                      2 * (d : ℝ) * C₁ * K₁ * (2 * Real.sqrt d) + K₂)) *
                      L_val * ω (2⁻¹ ^ j) * R ^ (α.degree + d - 2) := by ring
              _ ≤ C_d * L_val * ω (2⁻¹ ^ j) * R ^ (α.degree + d - 2) := by gcongr
  rw [vitushkinCoeff_eq_integral_laplacian_mul (contDiff_dyadicBump j a)
    (hasCompactSupport_dyadicBump j a) (hf.of_le (by norm_num)) c α,
    norm_neg, norm_mul, norm_div, norm_pow, norm_neg, norm_one, one_pow,
    Real.norm_of_nonneg (Nat.cast_nonneg _)]
  calc
    1 / (α.factorial : ℝ) *
        ‖∫ y, Δ (fun z ↦ ψ z * M_α z) y * (f y - f c)‖
        ≤ 1 / (α.factorial : ℝ) *
            (C_d * L_val * ω (2⁻¹ ^ j) * R ^ (α.degree + d - 2)) :=
          mul_le_mul_of_nonneg_left hint_bound (by positivity)
    _ = (C_d / (α.factorial : ℝ)) * Metric.modulusLipSeminorm ω f * ω (2⁻¹ ^ j) *
          (2 * Real.sqrt d * 2⁻¹ ^ j) ^ (α.degree + d - 2) := by
        dsimp [L_val, R]
        ring

end MultipoleExpansion

end PotentialTheory

end
