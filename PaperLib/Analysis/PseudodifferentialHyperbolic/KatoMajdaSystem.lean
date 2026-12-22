/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The PaperLib contributors
-/
module

public import PaperLib.Analysis.PseudodifferentialHyperbolic.KatoMajdaCommutator
public import PaperLib.Analysis.PseudodifferentialHyperbolic.KatoMajdaMoser
public import Mathlib.LinearAlgebra.Matrix.Hermitian
import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.Analysis.Distribution.SchwartzSpace.Deriv
import Mathlib.LinearAlgebra.Matrix.NonsingularInverse
import Mathlib.LinearAlgebra.Matrix.ToLinearEquiv
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
import TauCeti.Analysis.Calculus.BumpFunction.Cutoff
import TauCeti.MeasureTheory.Function.Lp.Norm

/-!
# `C¹` Sobolev Regularity, Global Convex-Cutoff Localization, and Hermitian IBP

This module provides the structural building blocks for quasilinear symmetric hyperbolic systems:

* `TauCeti.besselFDerivCand`, `TauCeti.hasFDerivAt_toZeroAtInftyCLM`,
  `TauCeti.contDiff_one_toZeroAtInftyCLM`, `TauCeti.fderiv_toZeroAtInftyCLM_apply`,
  `TauCeti.exists_kmGradBound_besselCompS_le`: `C¹` Fréchet differentiability of `H^s`
  representatives (`dim E < 2 (s - 1)`) and gradient-controlled `kmGradBound` of compositions.
* `TauCeti.IsSmoothQuasilinearSymmetricHyperbolic`, `TauCeti.KmGlobalCoeff`,
  `TauCeti.exists_kmGlobalCoeff`, `TauCeti.KmGlobalCoeff.timeReverse`: uniform coercivity on
  compact `K ⊆ 𝒪`, smooth matrix inversion, and global convex-cutoff localization preserving
  Hermiticity and coercivity everywhere on `ℂ^M`.
* `TauCeti.kmMatMulLp`, `TauCeti.kmWeightedEnergy`, `TauCeti.kmMollLiftToH1`,
  `TauCeti.km_hermitian_ibp`: weighted `L²` matrix energies, coercivity, symmetry, `H¹` lift of
  mollified Bessel potentials, and variable-coefficient Hermitian integration by parts.
-/

public section

noncomputable section

open MeasureTheory FourierTransform Metric Filter Topology BesselPotentialSpace
open scoped ENNReal SchwartzMap BesselPotentialSpace ContDiff LineDeriv InnerProductSpace
  ZeroAtInfty

namespace TauCeti

section C1Sobolev

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
  [MeasurableSpace E] [BorelSpace E]

/-- Directional-derivative linear map candidate for `toZeroAtInftyCLM hs u` when
`dim E < 2 (s - 1)`. -/
def besselFDerivCand {s : ℝ} (hs1 : Module.finrank ℝ E < 2 * (s - 1))
    (u : H^{s}(E, ℂ)) (x : E) : E →L[ℝ] ℂ :=
  ∑ i : Fin (Module.finrank ℝ E),
    (innerSL ℝ (stdOrthonormalBasis ℝ E i)).smulRight
      (toZeroAtInftyCLM hs1 (besselLineDerivCLM s (stdOrthonormalBasis ℝ E i) u) x)

/-- Evaluation formula for `besselFDerivCand`. -/
@[simp]
theorem besselFDerivCand_apply {s : ℝ} (hs1 : Module.finrank ℝ E < 2 * (s - 1))
    (u : H^{s}(E, ℂ)) (x v : E) :
    besselFDerivCand hs1 u x v =
      ∑ i : Fin (Module.finrank ℝ E),
        ⟪stdOrthonormalBasis ℝ E i, v⟫_ℝ •
          toZeroAtInftyCLM hs1 (besselLineDerivCLM s (stdOrthonormalBasis ℝ E i) u) x := by
  simp [besselFDerivCand]

/-- Continuity of `x ↦ besselFDerivCand hs1 u x`. -/
theorem continuous_besselFDerivCand {s : ℝ} (hs1 : Module.finrank ℝ E < 2 * (s - 1))
    (u : H^{s}(E, ℂ)) : Continuous (besselFDerivCand hs1 u) := by
  unfold besselFDerivCand
  have hsum : ∀ (S : Finset (Fin (Module.finrank ℝ E))),
      Continuous (fun x : E ↦ ∑ i ∈ S,
        (innerSL ℝ (stdOrthonormalBasis ℝ E i)).smulRight
          (toZeroAtInftyCLM hs1 (besselLineDerivCLM s (stdOrthonormalBasis ℝ E i) u) x)) := by
    intro S
    induction S using Finset.induction_on with
    | empty => simpa only [Finset.sum_empty] using continuous_const
    | insert a S ha ih =>
      simp only [Finset.sum_insert ha]
      have h1 : Continuous (fun x : E ↦
          toZeroAtInftyCLM hs1 (besselLineDerivCLM s (stdOrthonormalBasis ℝ E a) u) x) :=
        (toZeroAtInftyCLM hs1 _).continuous
      exact (((ContinuousLinearMap.smulRightL ℝ ℝ ℝ E ℂ
        (innerSL ℝ (stdOrthonormalBasis ℝ E a))).continuous).comp h1).add ih
  exact hsum Finset.univ

/-- Uniform norm bound `‖besselFDerivCand hs1 u x‖ ≤ kmGradBound hs1 u`. -/
theorem norm_besselFDerivCand_le_kmGradBound {s : ℝ} (hs1 : Module.finrank ℝ E < 2 * (s - 1))
    (u : H^{s}(E, ℂ)) (x : E) :
    ‖besselFDerivCand hs1 u x‖ ≤ kmGradBound hs1 u := by
  refine ContinuousLinearMap.opNorm_le_bound _ (kmGradBound_nonneg hs1 u) fun v ↦ ?_
  rw [besselFDerivCand_apply, kmGradBound_def, Finset.sum_mul]
  refine (norm_sum_le _ _).trans (Finset.sum_le_sum fun i _ ↦ ?_)
  rw [norm_smul, Real.norm_eq_abs, mul_comm]
  have hinner : |⟪stdOrthonormalBasis ℝ E i, v⟫_ℝ| ≤ ‖v‖ := by
    calc |⟪stdOrthonormalBasis ℝ E i, v⟫_ℝ|
        ≤ ‖stdOrthonormalBasis ℝ E i‖ * ‖v‖ := abs_real_inner_le_norm _ _
      _ = ‖v‖ := by rw [(stdOrthonormalBasis ℝ E).orthonormal.1 i, one_mul]
  exact mul_le_mul (norm_zeroAtInfty_apply_le _ x) hinner (abs_nonneg _) (norm_nonneg _)

/-- On Schwartz functions `f : 𝓢(E, ℂ)`, `besselFDerivCand hs1 (toBessel f) x = fderiv ℝ f x`. -/
private lemma besselFDerivCand_toBessel {s : ℝ} (hs1 : Module.finrank ℝ E < 2 * (s - 1))
    (f : 𝓢(E, ℂ)) (x : E) :
    besselFDerivCand hs1 (SchwartzMap.toBesselPotentialSpaceCLM s 2 f) x =
      fderiv ℝ (f : E → ℂ) x := by
  set e := stdOrthonormalBasis ℝ E
  ext v
  rw [besselFDerivCand_apply]
  conv_rhs => rw [← e.sum_repr' v, map_sum]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  rw [besselLineDerivCLM_toBesselPotentialSpaceCLM,
    toZeroAtInftyCLM_toBesselPotentialSpaceCLM_apply,
    SchwartzMap.lineDerivOp_apply_eq_fderiv, map_smul]

/-- **Fréchet differentiability of `toZeroAtInftyCLM` on `H^s(E, ℂ)`** (`dim E < 2 (s - 1)`):
`toZeroAtInftyCLM hs u` has Fréchet derivative `besselFDerivCand hs1 u x` at every `x`. -/
theorem hasFDerivAt_toZeroAtInftyCLM {s : ℝ} (hs1 : Module.finrank ℝ E < 2 * (s - 1))
    (u : H^{s}(E, ℂ)) (x : E) :
    HasFDerivAt (toZeroAtInftyCLM (by linarith : Module.finrank ℝ E < 2 * s) u)
      (besselFDerivCand hs1 u x) x := by
  have hs : Module.finrank ℝ E < 2 * s := by linarith
  have hftc : ∀ v : E,
      toZeroAtInftyCLM hs u (x + v) - toZeroAtInftyCLM hs u x =
        ∫ t in (0 : ℝ)..1, besselFDerivCand hs1 u (x + t • v) v := fun v ↦ by
    have hdense := SchwartzMap.denseRange_toBesselPotentialSpaceCLM (E := E) (F := ℂ) (p := 2) s
      ENNReal.ofNat_ne_top
    obtain ⟨un, hun_mem, hun_lim⟩ :=
      mem_closure_iff_seq_limit.mp (hdense.closure_eq ▸ Set.mem_univ u)
    choose fn hfn using hun_mem
    have hfn_lim : Tendsto (fun n ↦ SchwartzMap.toBesselPotentialSpaceCLM s 2 (fn n)) atTop (𝓝 u) :=
      by simpa only [hfn] using hun_lim
    have hlhs : Tendsto (fun n ↦ fn n (x + v) - fn n x) atTop
        (𝓝 (toZeroAtInftyCLM hs u (x + v) - toZeroAtInftyCLM hs u x)) := by
      have hev (y : E) : Tendsto (fun n ↦ fn n y) atTop (𝓝 (toZeroAtInftyCLM hs u y)) := by
        have h := (((evalZeroAtInftyCLM y).comp (toZeroAtInftyCLM hs)).continuous.tendsto u).comp
          hfn_lim
        refine h.congr fun n ↦ ?_
        simp
      exact (hev (x + v)).sub (hev x)
    have hrhs : Tendsto (fun n ↦ ∫ t in (0 : ℝ)..1,
        besselFDerivCand hs1 (SchwartzMap.toBesselPotentialSpaceCLM s 2 (fn n)) (x + t • v) v)
        atTop (𝓝 (∫ t in (0 : ℝ)..1, besselFDerivCand hs1 u (x + t • v) v)) := by
      rw [Metric.tendsto_atTop]
      intro ε hε
      have hgrad_lim : Tendsto (fun n ↦
          kmGradBound hs1 (SchwartzMap.toBesselPotentialSpaceCLM s 2 (fn n) - u)) atTop (𝓝 0) := by
        have h0 : kmGradBound hs1 (0 : H^{s}(E, ℂ)) = 0 := by simp [kmGradBound_def]
        have hsub : Tendsto (fun n ↦ SchwartzMap.toBesselPotentialSpaceCLM s 2 (fn n) - u)
            atTop (𝓝 0) := by
          simpa only [sub_self] using hfn_lim.sub (tendsto_const_nhds (x := u))
        rw [← h0]
        exact ((continuous_kmGradBound hs1).tendsto 0).comp hsub
      rw [Metric.tendsto_atTop] at hgrad_lim
      obtain ⟨N, hN⟩ := hgrad_lim (ε / (‖v‖ + 1)) (div_pos hε (by positivity))
      refine ⟨N, fun n hn ↦ ?_⟩
      rw [dist_eq_norm]
      have hint_cand (w : H^{s}(E, ℂ)) :
          IntervalIntegrable (fun t : ℝ ↦ besselFDerivCand hs1 w (x + t • v) v) volume 0 1 :=
        (((ContinuousLinearMap.apply ℝ ℂ v).continuous).comp
          ((continuous_besselFDerivCand hs1 w).comp
            (continuous_const.add (continuous_id.smul continuous_const)))).intervalIntegrable 0 1
      rw [← intervalIntegral.integral_sub (hint_cand _) (hint_cand _)]
      have hsub_cand (t : ℝ) :
          besselFDerivCand hs1 (SchwartzMap.toBesselPotentialSpaceCLM s 2 (fn n)) (x + t • v) v -
            besselFDerivCand hs1 u (x + t • v) v =
          besselFDerivCand hs1 (SchwartzMap.toBesselPotentialSpaceCLM s 2 (fn n) - u)
            (x + t • v) v := by
        simp only [besselFDerivCand_apply, map_sub, FunLike.coe_sub, Pi.sub_apply, smul_sub,
          Finset.sum_sub_distrib]
      simp_rw [hsub_cand]
      have hbd : ∀ t ∈ Set.uIoc (0 : ℝ) 1,
          ‖besselFDerivCand hs1 (SchwartzMap.toBesselPotentialSpaceCLM s 2 (fn n) - u)
            (x + t • v) v‖ ≤
          kmGradBound hs1 (SchwartzMap.toBesselPotentialSpaceCLM s 2 (fn n) - u) * ‖v‖ :=
        fun t _ ↦ (ContinuousLinearMap.le_opNorm _ v).trans
          (mul_le_mul_of_nonneg_right
            (norm_besselFDerivCand_le_kmGradBound hs1 _ _) (norm_nonneg v))
      have hint_bd := intervalIntegral.norm_integral_le_of_norm_le_const hbd
      have hgn : kmGradBound hs1 (SchwartzMap.toBesselPotentialSpaceCLM s 2 (fn n) - u) <
          ε / (‖v‖ + 1) := by
        have h := hN n hn
        rwa [Real.dist_eq, sub_zero, abs_of_nonneg (kmGradBound_nonneg hs1 _)] at h
      calc ‖∫ t in (0 : ℝ)..1, besselFDerivCand hs1
              (SchwartzMap.toBesselPotentialSpaceCLM s 2 (fn n) - u) (x + t • v) v‖
          ≤ kmGradBound hs1 (SchwartzMap.toBesselPotentialSpaceCLM s 2 (fn n) - u) * ‖v‖ *
              |(1 : ℝ) - 0| := hint_bd
        _ = kmGradBound hs1 (SchwartzMap.toBesselPotentialSpaceCLM s 2 (fn n) - u) * ‖v‖ := by
            norm_num
        _ ≤ kmGradBound hs1 (SchwartzMap.toBesselPotentialSpaceCLM s 2 (fn n) - u) * (‖v‖ + 1) :=
            mul_le_mul_of_nonneg_left (by linarith) (kmGradBound_nonneg hs1 _)
        _ < (ε / (‖v‖ + 1)) * (‖v‖ + 1) := mul_lt_mul_of_pos_right hgn (by positivity)
        _ = ε := div_mul_cancel₀ ε (by positivity)
    have hftc_n (n : ℕ) : fn n (x + v) - fn n x = ∫ t in (0 : ℝ)..1,
        besselFDerivCand hs1 (SchwartzMap.toBesselPotentialSpaceCLM s 2 (fn n)) (x + t • v) v := by
      simp_rw [besselFDerivCand_toBessel]
      have hderiv : ∀ t ∈ Set.uIcc (0 : ℝ) 1,
          HasDerivAt (fun τ : ℝ ↦ fn n (x + τ • v)) (fderiv ℝ (fn n : E → ℂ) (x + t • v) v) t :=
        fun t _ ↦ by
          have h1 : HasDerivAt (fun τ : ℝ ↦ x + τ • v) v t := by
            simpa using ((hasDerivAt_id t).smul_const v).const_add x
          exact (fn n).differentiableAt.hasFDerivAt.comp_hasDerivAt t h1
      have hcont : Continuous (fun t : ℝ ↦ fderiv ℝ (fn n : E → ℂ) (x + t • v) v) :=
        ((ContinuousLinearMap.apply ℝ ℂ v).continuous).comp
          ((((fn n).smooth 1).continuous_fderiv one_ne_zero).comp
            (continuous_const.add (continuous_id.smul continuous_const)))
      simpa using (intervalIntegral.integral_eq_sub_of_hasDerivAt hderiv
        (hcont.intervalIntegrable 0 1)).symm
    exact tendsto_nhds_unique hlhs (hrhs.congr fun n ↦ (hftc_n n).symm)
  rw [hasFDerivAt_iff_isLittleO_nhds_zero, Asymptotics.isLittleO_iff]
  intro c hc
  have hcont := (continuous_besselFDerivCand hs1 u).continuousAt (x := x)
  rw [Metric.continuousAt_iff] at hcont
  obtain ⟨δ, hδ, hδ_bd⟩ := hcont c hc
  refine Metric.eventually_nhds_iff.mpr ⟨δ, hδ, fun {v} hv ↦ ?_⟩
  rw [dist_zero_right] at hv
  rw [hftc v]
  have hint : IntervalIntegrable (fun t : ℝ ↦ besselFDerivCand hs1 u (x + t • v) v) volume 0 1 :=
    (((ContinuousLinearMap.apply ℝ ℂ v).continuous).comp
      ((continuous_besselFDerivCand hs1 u).comp
        (continuous_const.add (continuous_id.smul continuous_const)))).intervalIntegrable 0 1
  have hconst : besselFDerivCand hs1 u x v = ∫ _t in (0 : ℝ)..1, besselFDerivCand hs1 u x v := by
    simp
  rw [hconst, ← intervalIntegral.integral_sub hint intervalIntegrable_const]
  have hbd : ∀ t ∈ Set.uIoc (0 : ℝ) 1,
      ‖besselFDerivCand hs1 u (x + t • v) v - besselFDerivCand hs1 u x v‖ ≤ c * ‖v‖ := by
    intro t ht
    rw [Set.uIoc_of_le zero_le_one] at ht
    have hdist : dist (x + t • v) x < δ := by
      rw [dist_eq_norm, add_sub_cancel_left, norm_smul, Real.norm_of_nonneg ht.1.le]
      calc t * ‖v‖ ≤ 1 * ‖v‖ := mul_le_mul_of_nonneg_right ht.2 (norm_nonneg v)
        _ < δ := by rwa [one_mul]
    have hlt := hδ_bd hdist
    rw [dist_eq_norm] at hlt
    calc ‖besselFDerivCand hs1 u (x + t • v) v - besselFDerivCand hs1 u x v‖
        = ‖(besselFDerivCand hs1 u (x + t • v) - besselFDerivCand hs1 u x) v‖ := rfl
      _ ≤ ‖besselFDerivCand hs1 u (x + t • v) - besselFDerivCand hs1 u x‖ * ‖v‖ :=
          ContinuousLinearMap.le_opNorm _ v
      _ ≤ c * ‖v‖ := mul_le_mul_of_nonneg_right hlt.le (norm_nonneg v)
  simpa using intervalIntegral.norm_integral_le_of_norm_le_const hbd

/-- `toZeroAtInftyCLM hs u` is `C¹` on `E` when `dim E < 2 (s - 1)`. -/
theorem contDiff_one_toZeroAtInftyCLM {s : ℝ} (hs1 : Module.finrank ℝ E < 2 * (s - 1))
    (u : H^{s}(E, ℂ)) :
    ContDiff ℝ 1 (toZeroAtInftyCLM (by linarith : Module.finrank ℝ E < 2 * s) u) := by
  rw [contDiff_one_iff_fderiv]
  refine ⟨fun x ↦ (hasFDerivAt_toZeroAtInftyCLM hs1 u x).differentiableAt, ?_⟩
  have heq : fderiv ℝ (toZeroAtInftyCLM (by linarith : Module.finrank ℝ E < 2 * s) u) =
      besselFDerivCand hs1 u := funext fun x ↦ (hasFDerivAt_toZeroAtInftyCLM hs1 u x).fderiv
  rw [heq]
  exact continuous_besselFDerivCand hs1 u

/-- Directional derivative formula:
`fderiv ℝ (toZeroAtInftyCLM hs u) x v = toZeroAtInftyCLM hs1 (besselLineDerivCLM s v u) x`. -/
theorem fderiv_toZeroAtInftyCLM_apply {s : ℝ} (hs1 : Module.finrank ℝ E < 2 * (s - 1))
    (u : H^{s}(E, ℂ)) (x v : E) :
    fderiv ℝ (toZeroAtInftyCLM (by linarith : Module.finrank ℝ E < 2 * s) u) x v =
      toZeroAtInftyCLM hs1 (besselLineDerivCLM s v u) x := by
  rw [(hasFDerivAt_toZeroAtInftyCLM hs1 u x).fderiv]
  set e := stdOrthonormalBasis ℝ E
  have hv : v = ∑ i : Fin (Module.finrank ℝ E), ⟪e i, v⟫_ℝ • e i := (e.sum_repr' v).symm
  have hlin : besselLineDerivCLM s v u =
      ∑ i : Fin (Module.finrank ℝ E), ((⟪e i, v⟫_ℝ : ℝ) : ℂ) • besselLineDerivCLM s (e i) u := by
    have hdense := SchwartzMap.denseRange_toBesselPotentialSpaceCLM (E := E) (F := ℂ) (p := 2) s
      ENNReal.ofNat_ne_top
    let L₁ : H^{s}(E, ℂ) →L[ℂ] H^{s - 1}(E, ℂ) := besselLineDerivCLM s v
    let L₂ : H^{s}(E, ℂ) →L[ℂ] H^{s - 1}(E, ℂ) :=
      ∑ i : Fin (Module.finrank ℝ E), ((⟪e i, v⟫_ℝ : ℝ) : ℂ) • besselLineDerivCLM s (e i)
    have hL_eq : L₁ = L₂ := ContinuousLinearMap.ext fun w ↦ congrFun (hdense.equalizer
      L₁.continuous L₂.continuous (funext fun φ ↦ by
        simp only [Function.comp_apply, L₁, L₂, FunLike.coe_sum, Finset.sum_apply,
          smul_apply, besselLineDerivCLM_toBesselPotentialSpaceCLM, ← map_smul, ← map_sum]
        congr 1; ext y
        rw [SchwartzMap.lineDerivOp_apply_eq_fderiv, sum_apply]
        conv_lhs => rw [hv, map_sum]
        refine Finset.sum_congr rfl fun i _ ↦ ?_
        rw [smul_apply, SchwartzMap.lineDerivOp_apply_eq_fderiv, map_smul,
          Complex.real_smul, smul_eq_mul])) w
    simpa only [L₁, L₂, FunLike.coe_sum, Finset.sum_apply, smul_apply] using
      congrArg (fun L ↦ L u) hL_eq
  let ev : H^{s - 1}(E, ℂ) →L[ℂ] ℂ := (evalZeroAtInftyCLM x).comp (toZeroAtInftyCLM hs1)
  change besselFDerivCand hs1 u x v = ev (besselLineDerivCLM s v u)
  rw [hlin, map_sum, besselFDerivCand_apply]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  rw [map_smul, Complex.real_smul, smul_eq_mul]
  rfl

/-- Pointwise gradient bound by `kmGradBound`:
`‖fderiv ℝ (toZeroAtInftyCLM hs u) x‖ ≤ kmGradBound hs1 u`. -/
theorem norm_fderiv_toZeroAtInftyCLM_le_kmGradBound {s : ℝ}
    (hs1 : Module.finrank ℝ E < 2 * (s - 1)) (u : H^{s}(E, ℂ)) (x : E) :
    ‖fderiv ℝ (toZeroAtInftyCLM (by linarith : Module.finrank ℝ E < 2 * s) u) x‖ ≤
      kmGradBound hs1 u := by
  rw [(hasFDerivAt_toZeroAtInftyCLM hs1 u x).fderiv]
  exact norm_besselFDerivCand_le_kmGradBound hs1 u x

/-- Reverse gradient bound: if `‖fderiv ℝ (toZeroAtInftyCLM hs u) x‖ ≤ M` for all `x`, then
`kmGradBound hs1 u ≤ (Module.finrank ℝ E : ℝ) * M`. -/
theorem kmGradBound_le_of_norm_fderiv_le {s : ℝ} (hs1 : Module.finrank ℝ E < 2 * (s - 1))
    (u : H^{s}(E, ℂ)) {M : ℝ} (hM : 0 ≤ M)
    (hgrad : ∀ x : E,
      ‖fderiv ℝ (toZeroAtInftyCLM (by linarith : Module.finrank ℝ E < 2 * s) u) x‖ ≤ M) :
    kmGradBound hs1 u ≤ (Module.finrank ℝ E : ℝ) * M := by
  rw [kmGradBound_def]
  calc ∑ i : Fin (Module.finrank ℝ E),
          ‖toZeroAtInftyCLM hs1 (besselLineDerivCLM s (stdOrthonormalBasis ℝ E i) u)‖
      ≤ ∑ _i : Fin (Module.finrank ℝ E), M := by
        refine Finset.sum_le_sum fun i _ ↦ norm_zeroAtInfty_le hM fun x ↦ ?_
        rw [← fderiv_toZeroAtInftyCLM_apply hs1 u x (stdOrthonormalBasis ℝ E i)]
        calc ‖fderiv ℝ (toZeroAtInftyCLM (by linarith) u) x (stdOrthonormalBasis ℝ E i)‖
            ≤ ‖fderiv ℝ (toZeroAtInftyCLM (by linarith) u) x‖ * ‖stdOrthonormalBasis ℝ E i‖ :=
              ContinuousLinearMap.le_opNorm _ _
          _ = ‖fderiv ℝ (toZeroAtInftyCLM (by linarith) u) x‖ := by
              rw [(stdOrthonormalBasis ℝ E).orthonormal.1 i, mul_one]
          _ ≤ M := hgrad x
    _ = (Module.finrank ℝ E : ℝ) * M := by simp

/-- **Gradient-controlled `kmGradBound` of a nonlinear composition `besselCompS hs G U`**:
`kmGradBound hs1 (besselCompS hs G U)` is bounded linearly by the uniform spatial gradient bound
of `U`, with a constant depending only on `G` and `E` (independent of `‖U‖_{H^s}`). -/
theorem exists_kmGradBound_besselCompS_le {M : ℕ} {s : ℝ}
    (hs1 : Module.finrank ℝ E < 2 * (s - 1)) {G : 𝓢(kmStateSpace M, ℂ)} (hG0 : G 0 = 0) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ (U : Fin M → H^{s}(E, ℂ)) {Mg : ℝ}, 0 ≤ Mg →
      (∀ x : E, ‖fderiv ℝ (fun y α ↦
        toZeroAtInftyCLM (by linarith : Module.finrank ℝ E < 2 * s) (U α) y) x‖ ≤ Mg) →
        kmGradBound hs1 (besselCompS (by linarith : Module.finrank ℝ E < 2 * s) G U) ≤ C * Mg := by
  have hs : Module.finrank ℝ E < 2 * s := by linarith
  set L_G : ℝ := SchwartzMap.seminorm ℝ 0 1 G
  set C_eq : ℝ := ‖(kmStateEquiv M : (Fin M → ℂ) →L[ℝ] kmStateSpace M)‖
  refine ⟨(Module.finrank ℝ E : ℝ) * (L_G * C_eq), by positivity, fun U {Mg} hMg hgrad ↦ ?_⟩
  have h1 := kmGradBound_le_of_norm_fderiv_le hs1 (besselCompS hs G U)
    (by positivity : 0 ≤ L_G * C_eq * Mg) fun x ↦ ?_
  · exact h1.trans_eq (by ring)
  · have hcomp : (toZeroAtInftyCLM hs (besselCompS hs G U) : E → ℂ) =
        fun y ↦ G (kmStateEquiv M fun α ↦ toZeroAtInftyCLM hs (U α) y) :=
      funext (toZeroAtInftyCLM_besselCompS_apply hs hG0 U)
    rw [hcomp]
    have hdiff_U : DifferentiableAt ℝ (fun y α ↦ toZeroAtInftyCLM hs (U α) y) x :=
      differentiableAt_pi.mpr fun α ↦ (hasFDerivAt_toZeroAtInftyCLM hs1 (U α) x).differentiableAt
    have hdiff_eq : DifferentiableAt ℝ
        (fun y ↦ kmStateEquiv M fun α ↦ toZeroAtInftyCLM hs (U α) y) x :=
      (kmStateEquiv M).toContinuousLinearMap.differentiableAt.comp x hdiff_U
    have hchain1 : fderiv ℝ (fun y ↦ G (kmStateEquiv M fun α ↦ toZeroAtInftyCLM hs (U α) y)) x =
        (fderiv ℝ (G : kmStateSpace M → ℂ)
            (kmStateEquiv M fun α ↦ toZeroAtInftyCLM hs (U α) x)).comp
          (fderiv ℝ (fun y ↦ kmStateEquiv M fun α ↦ toZeroAtInftyCLM hs (U α) y) x) :=
      fderiv_comp x G.differentiableAt hdiff_eq
    have hchain2 : fderiv ℝ (fun y ↦ kmStateEquiv M fun α ↦ toZeroAtInftyCLM hs (U α) y) x =
        (kmStateEquiv M : (Fin M → ℂ) →L[ℝ] kmStateSpace M).comp
          (fderiv ℝ (fun y α ↦ toZeroAtInftyCLM hs (U α) y) x) := by
      have hfd := ((kmStateEquiv M : (Fin M → ℂ) →L[ℝ] kmStateSpace M).hasFDerivAt).comp x
        hdiff_U.hasFDerivAt
      exact hfd.fderiv
    rw [hchain1, hchain2]
    have hG_bd : ‖fderiv ℝ (G : kmStateSpace M → ℂ)
        (kmStateEquiv M fun α ↦ toZeroAtInftyCLM hs (U α) x)‖ ≤ L_G := by
      simpa [norm_iteratedFDeriv_one, L_G] using SchwartzMap.le_seminorm ℝ 0 1 G _
    calc ‖(fderiv ℝ (G : kmStateSpace M → ℂ) _).comp
            ((kmStateEquiv M : (Fin M → ℂ) →L[ℝ] kmStateSpace M).comp
              (fderiv ℝ (fun y α ↦ toZeroAtInftyCLM hs (U α) y) x))‖
        ≤ ‖fderiv ℝ (G : kmStateSpace M → ℂ) _‖ *
            ‖(kmStateEquiv M : (Fin M → ℂ) →L[ℝ] kmStateSpace M).comp
              (fderiv ℝ (fun y α ↦ toZeroAtInftyCLM hs (U α) y) x)‖ :=
          ContinuousLinearMap.opNorm_comp_le _ _
      _ ≤ L_G * (C_eq * ‖fderiv ℝ (fun y α ↦ toZeroAtInftyCLM hs (U α) y) x‖) :=
          mul_le_mul hG_bd (ContinuousLinearMap.opNorm_comp_le _ _) (norm_nonneg _) (by positivity)
      _ ≤ L_G * (C_eq * Mg) :=
          mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left (hgrad x) (norm_nonneg _))
            (by positivity)
      _ = L_G * C_eq * Mg := by ring

end C1Sobolev

section QuasilinearGlobalLoc

/-- Smooth quasilinear Friedrichs symmetric hyperbolic system `(𝒜₀, 𝒜, ℱ)` on an open state
domain `𝒪 ⊆ ℂ^M` containing `0` with `ℱ 0 = 0`, Hermitian `𝒜₀, 𝒜 j`, and positive definite
`𝒜₀`. -/
@[expose] def IsSmoothQuasilinearSymmetricHyperbolic {d M : ℕ} (𝒪 : Set (Fin M → ℂ))
    (𝒜₀ : (Fin M → ℂ) → Matrix (Fin M) (Fin M) ℂ)
    (𝒜 : Fin d → (Fin M → ℂ) → Matrix (Fin M) (Fin M) ℂ)
    (ℱ : (Fin M → ℂ) → (Fin M → ℂ)) : Prop :=
  IsOpen 𝒪 ∧ (0 : Fin M → ℂ) ∈ 𝒪 ∧ (∀ α β, ContDiffOn ℝ ∞ (fun w ↦ 𝒜₀ w α β) 𝒪) ∧
  (∀ j α β, ContDiffOn ℝ ∞ (fun w ↦ 𝒜 j w α β) 𝒪) ∧ ContDiffOn ℝ ∞ ℱ 𝒪 ∧ ℱ 0 = 0 ∧
  ∀ w ∈ 𝒪, (𝒜₀ w).IsHermitian ∧ (∀ j, (𝒜 j w).IsHermitian) ∧
    ∀ v : Fin M → ℂ, v ≠ 0 → 0 < (dotProduct (star v) ((𝒜₀ w).mulVec v)).re

/-- Uniform coercivity and upper bound of a positive-definite smooth matrix `𝒜₀` on a compact
subset `K ⊆ 𝒪`. -/
theorem exists_coercivity_on_compact {M : ℕ} {𝒪 : Set (Fin M → ℂ)}
    {𝒜₀ : (Fin M → ℂ) → Matrix (Fin M) (Fin M) ℂ}
    (hA₀_smooth : ∀ α β, ContDiffOn ℝ ∞ (fun w ↦ 𝒜₀ w α β) 𝒪)
    (hA₀_pos : ∀ w ∈ 𝒪, ∀ v : Fin M → ℂ, v ≠ 0 →
      0 < (dotProduct (star v) ((𝒜₀ w).mulVec v)).re)
    {K : Set (Fin M → ℂ)} (hK : IsCompact K) (hK_sub : K ⊆ 𝒪) :
    ∃ c₀ C₀ : ℝ, 0 < c₀ ∧ c₀ ≤ C₀ ∧ ∀ w ∈ K, ∀ v : Fin M → ℂ,
      c₀ * (∑ α, ‖v α‖ ^ 2) ≤ (dotProduct (star v) ((𝒜₀ w).mulVec v)).re ∧
      (dotProduct (star v) ((𝒜₀ w).mulVec v)).re ≤ C₀ * (∑ α, ‖v α‖ ^ 2) := by
  by_cases hM : M = 0
  · subst hM
    refine ⟨1, 1, one_pos, le_rfl, fun _ _ v ↦ ?_⟩
    simp [dotProduct]
  by_cases hKe : K = ∅
  · subst hKe
    exact ⟨1, 1, one_pos, le_rfl, fun _ hw ↦ False.elim hw⟩
  have hM_pos : 0 < M := Nat.pos_of_ne_zero hM
  have hK_ne : K.Nonempty := Set.ne_empty_iff_nonempty.mp hKe
  let S : Set (Fin M → ℂ) := {v | ∑ α : Fin M, ‖v α‖ ^ 2 = 1}
  have hS_cont : Continuous (fun v : Fin M → ℂ ↦ ∑ α : Fin M, ‖v α‖ ^ 2) := by
    have hsum : ∀ (T : Finset (Fin M)), Continuous (fun v : Fin M → ℂ ↦ ∑ α ∈ T, ‖v α‖ ^ 2) := by
      intro T
      induction T using Finset.induction_on with
      | empty => simpa only [Finset.sum_empty] using continuous_const
      | insert a T ha ih =>
        simp only [Finset.sum_insert ha]
        exact (((continuous_apply a).norm).pow 2).add ih
    exact hsum Finset.univ
  have hS_closed : IsClosed S := isClosed_singleton.preimage hS_cont
  have hS_sub : S ⊆ Metric.closedBall (0 : Fin M → ℂ) 1 := by
    intro v hv
    rw [Metric.mem_closedBall, dist_zero_right, pi_norm_le_iff_of_nonneg zero_le_one]
    intro α
    have hsq : ‖v α‖ ^ 2 ≤ 1 := by
      have hle : ‖v α‖ ^ 2 ≤ ∑ β : Fin M, ‖v β‖ ^ 2 :=
        Finset.single_le_sum (fun β _ ↦ sq_nonneg ‖v β‖) (Finset.mem_univ α)
      linarith [show ∑ β : Fin M, ‖v β‖ ^ 2 = 1 from hv]
    nlinarith [norm_nonneg (v α)]
  have hS_cpt : IsCompact S := (isCompact_closedBall (0 : Fin M → ℂ) 1).of_isClosed_subset
    hS_closed hS_sub
  have hS_ne : S.Nonempty := by
    refine ⟨Pi.single ⟨0, hM_pos⟩ (1 : ℂ), ?_⟩
    simp only [S, Set.mem_ofPred_eq]
    rw [Finset.sum_eq_single ⟨0, hM_pos⟩]
    · simp
    · intro b _ hb; simp [Pi.single_eq_of_ne hb]
    · intro h; exact absurd (Finset.mem_univ _) h
  let q : (Fin M → ℂ) × (Fin M → ℂ) → ℝ :=
    fun p ↦ (dotProduct (star p.2) ((𝒜₀ p.1).mulVec p.2)).re
  have hq_cont : ContinuousOn q (K ×ˢ S) := by
    have hq_eq : q = fun p ↦ ∑ α : Fin M, ∑ β : Fin M,
        (star (p.2 α) * 𝒜₀ p.1 α β * p.2 β).re := by
      ext p; simp only [q, dotProduct, Matrix.mulVec, Finset.mul_sum, Pi.star_apply,
        Complex.re_sum, mul_assoc]
    rw [hq_eq]
    have hsum_cont {f : Fin M → (Fin M → ℂ) × (Fin M → ℂ) → ℝ}
        (hf : ∀ i, ContinuousOn (f i) (K ×ˢ S)) :
        ContinuousOn (fun p ↦ ∑ i : Fin M, f i p) (K ×ˢ S) := by
      have heq : (fun p ↦ ∑ i : Fin M, f i p) = ∑ i : Fin M, f i := by ext p; simp
      rw [heq]
      exact Finset.sum_induction f (fun g ↦ ContinuousOn g (K ×ˢ S))
        (fun _ _ ha hb ↦ ha.add hb) continuousOn_const (fun i _ ↦ hf i)
    refine hsum_cont fun α ↦ hsum_cont fun β ↦ ?_
    have h1 : ContinuousOn (fun p : (Fin M → ℂ) × (Fin M → ℂ) ↦ star (p.2 α)) (K ×ˢ S) :=
      (continuous_star.comp ((continuous_apply α).comp continuous_snd)).continuousOn
    have h2 : ContinuousOn (fun p : (Fin M → ℂ) × (Fin M → ℂ) ↦ 𝒜₀ p.1 α β) (K ×ˢ S) :=
      ((hA₀_smooth α β).continuousOn.mono hK_sub).comp continuous_fst.continuousOn (fun _ hp ↦ hp.1)
    have h3 : ContinuousOn (fun p : (Fin M → ℂ) × (Fin M → ℂ) ↦ p.2 β) (K ×ˢ S) :=
      ((continuous_apply β).comp continuous_snd).continuousOn
    exact Complex.continuous_re.comp_continuousOn ((h1.mul h2).mul h3)
  have hKS_cpt : IsCompact (K ×ˢ S) := hK.prod hS_cpt
  have hKS_ne : (K ×ˢ S).Nonempty := hK_ne.prod hS_ne
  obtain ⟨p₁, hp₁, hmin⟩ := hKS_cpt.exists_isMinOn hKS_ne hq_cont
  obtain ⟨p₂, hp₂, hmax⟩ := hKS_cpt.exists_isMaxOn hKS_ne hq_cont
  have hp₁_ne : p₁.2 ≠ 0 := by
    intro h0
    have h1 : ∑ α : Fin M, ‖p₁.2 α‖ ^ 2 = 1 := hp₁.2
    simp [h0] at h1
  have hc₀_pos : 0 < q p₁ := hA₀_pos p₁.1 (hK_sub hp₁.1) p₁.2 hp₁_ne
  have hcC : q p₁ ≤ q p₂ := hmin hp₂
  refine ⟨q p₁, q p₂, hc₀_pos, hcC, fun w hw v ↦ ?_⟩
  by_cases hv : v = 0
  · subst hv; simp [dotProduct]
  · have hss_pos : 0 < ∑ α : Fin M, ‖v α‖ ^ 2 := by
      obtain ⟨α₀, hα₀⟩ : ∃ α₀, v α₀ ≠ 0 := Function.ne_iff.mp hv
      exact lt_of_lt_of_le (sq_pos_of_pos (norm_pos_iff.mpr hα₀))
        (Finset.single_le_sum (fun α _ ↦ sq_nonneg ‖v α‖) (Finset.mem_univ α₀))
    set r : ℝ := Real.sqrt (∑ α : Fin M, ‖v α‖ ^ 2)
    have hr_pos : 0 < r := Real.sqrt_pos.mpr hss_pos
    have hr_sq : r ^ 2 = ∑ α : Fin M, ‖v α‖ ^ 2 := Real.sq_sqrt hss_pos.le
    let u : Fin M → ℂ := (r⁻¹ : ℂ) • v
    have hu_mem : u ∈ S := by
      simp only [S, Set.mem_ofPred_eq, u, Pi.smul_apply, smul_eq_mul, norm_mul, norm_inv,
        Complex.norm_real, Real.norm_of_nonneg hr_pos.le, mul_pow, ← Finset.mul_sum, ← hr_sq]
      field_simp [hr_pos.ne']
    have hscale : (dotProduct (star v) ((𝒜₀ w).mulVec v)).re = r ^ 2 * q (w, u) := by
      have hv_eq : v = (r : ℂ) • u := by
        ext α
        simp only [u, Pi.smul_apply, smul_eq_mul, ← mul_assoc]
        rw [mul_inv_cancel₀ (Complex.ofReal_ne_zero.mpr hr_pos.ne'), one_mul]
      conv_lhs => rw [hv_eq]
      have hstar : star ((r : ℂ) • u) = (r : ℂ) • star u := by ext α; simp
      rw [hstar, Matrix.mulVec_smul, dotProduct_smul, smul_dotProduct, smul_smul, smul_eq_mul,
        ← Complex.ofReal_mul, ← sq, Complex.re_ofReal_mul]
    rw [hscale, hr_sq]
    have hp_mem : (w, u) ∈ K ×ˢ S := ⟨hw, hu_mem⟩
    have hlo : q p₁ ≤ q (w, u) := hmin hp_mem
    have hhi : q (w, u) ≤ q p₂ := hmax hp_mem
    exact ⟨by nlinarith, by nlinarith⟩

/-- Positive-definite Hermitian matrices have nonzero determinant. -/
theorem det_ne_zero_of_posDef {M : ℕ} {A : Matrix (Fin M) (Fin M) ℂ}
    (hpos : ∀ v : Fin M → ℂ, v ≠ 0 → 0 < (dotProduct (star v) (A.mulVec v)).re) :
    A.det ≠ 0 := by
  intro hdet
  obtain ⟨v, hv, hAv⟩ := Matrix.exists_mulVec_eq_zero_iff.mpr hdet
  have h := hpos v hv
  rw [hAv, dotProduct_zero, Complex.zero_re] at h
  exact lt_irrefl 0 h

/-- Smoothness of the determinant of a globally smooth matrix-valued map. -/
private lemma contDiff_matrix_det {V : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V] {M : ℕ}
    {A : V → Matrix (Fin M) (Fin M) ℂ} (hA : ∀ α β, ContDiff ℝ ∞ (fun x ↦ A x α β)) :
    ContDiff ℝ ∞ (fun x ↦ (A x).det) := by
  have heq : (fun x ↦ (A x).det) =
      fun x ↦ ∑ σ : Equiv.Perm (Fin M),
        ((Equiv.Perm.sign σ : ℤ) : ℂ) * ∏ k : Fin M, A x (σ k) k := by
    ext x; rw [Matrix.det_apply]; refine Finset.sum_congr rfl fun σ _ ↦ ?_
    simp [Units.smul_def, zsmul_eq_mul]
  rw [heq]
  refine ContDiff.sum fun σ _ ↦ contDiff_const.mul ?_
  have hprod : (fun x ↦ ∏ k : Fin M, A x (σ k) k) = ∏ k : Fin M, fun x ↦ A x (σ k) k := by
    ext x; simp
  rw [hprod]
  exact Finset.prod_induction (fun k : Fin M ↦ fun x : V ↦ A x (σ k) k)
    (fun f ↦ ContDiff ℝ ∞ f) (fun _ _ hf hg ↦ hf.mul hg) contDiff_const
    (fun k _ ↦ hA (σ k) k)

/-- Smoothness of the entries of the matrix inverse for a globally smooth invertible family. -/
private lemma contDiff_matrix_inv_entry {V : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V]
    {M : ℕ} {A : V → Matrix (Fin M) (Fin M) ℂ}
    (hA : ∀ α β, ContDiff ℝ ∞ (fun x ↦ A x α β)) (hdet : ∀ x, (A x).det ≠ 0) (α β : Fin M) :
    ContDiff ℝ ∞ (fun x ↦ (A x)⁻¹ α β) := by
  have heq : (fun x ↦ (A x)⁻¹ α β) =
      fun x ↦ ((A x).det)⁻¹ * (A x).adjugate α β := by
    ext x; rw [Matrix.inv_def]; simp [Ring.inverse_eq_inv']
  rw [heq]
  refine ((contDiff_matrix_det hA).inv hdet).mul ?_
  have hadj : (fun x ↦ (A x).adjugate α β) =
      fun x ↦ ((A x).updateRow β (Pi.single α (1 : ℂ))).det := by
    ext x; exact Matrix.adjugate_apply (A x) α β
  rw [hadj]
  refine contDiff_matrix_det fun p q ↦ ?_
  by_cases hp : p = β
  · subst hp
    have : (fun x ↦ (A x).updateRow p (Pi.single α (1 : ℂ)) p q) =
        fun _ : V ↦ (Pi.single α (1 : ℂ) : Fin M → ℂ) q := by ext x; simp
    rw [this]; exact contDiff_const
  · have : (fun x ↦ (A x).updateRow β (Pi.single α (1 : ℂ)) p q) = fun x ↦ A x p q := by
      ext x; simp [Matrix.updateRow_ne hp]
    rw [this]; exact hA p q

/-- Globally localized symmetric hyperbolic system on `ℝ^d` with `M` components:
each coefficient splits as `const + Schwartz(kmStateSpace M, ℂ)` vanishing at `0`, while
preserving Hermiticity, uniform positive-definiteness, and exact matrix inversion globally
on all of `Fin M → ℂ`. -/
structure KmGlobalCoeff (d M : ℕ) where
  /-- Constant baseline temporal matrix `𝒜₀(0)`. -/
  a0Const : Matrix (Fin M) (Fin M) ℂ
  /-- Constant baseline spatial flux matrices `𝒜_j(0)`. -/
  aConst : Fin d → Matrix (Fin M) (Fin M) ℂ
  /-- Constant baseline inverse matrix `𝒜₀(0)⁻¹`. -/
  a0InvConst : Matrix (Fin M) (Fin M) ℂ
  /-- Schwartz perturbations `G₀ α β` with `G₀ α β 0 = 0`. -/
  G₀ : Fin M → Fin M → 𝓢(kmStateSpace M, ℂ)
  /-- Schwartz perturbations `G j α β` with `G j α β 0 = 0`. -/
  G : Fin d → Fin M → Fin M → 𝓢(kmStateSpace M, ℂ)
  /-- Schwartz perturbations `gInv α β` for `A₀_loc(w)⁻¹ - a0Const⁻¹`. -/
  gInv : Fin M → Fin M → 𝓢(kmStateSpace M, ℂ)
  /-- Schwartz forcing `gF α` with `gF α 0 = 0`. -/
  gF : Fin M → 𝓢(kmStateSpace M, ℂ)
  /-- Zero normalization for `G₀`. -/
  hG₀0 : ∀ α β, G₀ α β 0 = 0
  /-- Zero normalization for `G`. -/
  hG0 : ∀ j α β, G j α β 0 = 0
  /-- Zero normalization for `gInv`. -/
  hG_inv0 : ∀ α β, gInv α β 0 = 0
  /-- Zero normalization for `gF`. -/
  hG_F0 : ∀ α, gF α 0 = 0
  /-- Global lower coercivity constant `c₀ > 0`. -/
  c₀ : ℝ
  /-- Global upper coercivity constant `C₀ ≥ c₀`. -/
  C₀ : ℝ
  /-- Positivity of `c₀`. -/
  hc₀ : 0 < c₀
  /-- Ordering `c₀ ≤ C₀`. -/
  hcC : c₀ ≤ C₀
  /-- Global Hermiticity of `mat₀ w`. -/
  hHerm₀ : ∀ w : Fin M → ℂ,
    (Matrix.of fun α β ↦ a0Const α β + G₀ α β (kmStateEquiv M w)).IsHermitian
  /-- Global Hermiticity of `mat j w`. -/
  hHerm : ∀ j (w : Fin M → ℂ),
    (Matrix.of fun α β ↦ aConst j α β + G j α β (kmStateEquiv M w)).IsHermitian
  /-- Global coercivity and upper bound for `mat₀ w`. -/
  hCoerc : ∀ (w v : Fin M → ℂ),
    c₀ * (∑ α, ‖v α‖ ^ 2) ≤
      (dotProduct (star v)
        ((Matrix.of fun α β ↦ a0Const α β + G₀ α β (kmStateEquiv M w)).mulVec v)).re ∧
    (dotProduct (star v)
      ((Matrix.of fun α β ↦ a0Const α β + G₀ α β (kmStateEquiv M w)).mulVec v)).re ≤
      C₀ * (∑ α, ‖v α‖ ^ 2)
  /-- Global left inverse identity `matInv w * mat₀ w = 1`. -/
  hInv_mul : ∀ w : Fin M → ℂ,
    (Matrix.of fun α β ↦ a0InvConst α β + gInv α β (kmStateEquiv M w)) *
      (Matrix.of fun α β ↦ a0Const α β + G₀ α β (kmStateEquiv M w)) = 1
  /-- Global right inverse identity `mat₀ w * matInv w = 1`. -/
  hMul_inv : ∀ w : Fin M → ℂ,
    (Matrix.of fun α β ↦ a0Const α β + G₀ α β (kmStateEquiv M w)) *
      (Matrix.of fun α β ↦ a0InvConst α β + gInv α β (kmStateEquiv M w)) = 1

/-- Evaluated localized temporal matrix `A₀_loc(w)`. -/
@[expose] def KmGlobalCoeff.mat₀ {d M : ℕ} (S : KmGlobalCoeff d M) (w : Fin M → ℂ) :
    Matrix (Fin M) (Fin M) ℂ :=
  Matrix.of fun α β ↦ S.a0Const α β + S.G₀ α β (kmStateEquiv M w)

/-- Evaluated localized spatial matrix `A_loc j (w)`. -/
@[expose] def KmGlobalCoeff.mat {d M : ℕ} (S : KmGlobalCoeff d M) (j : Fin d) (w : Fin M → ℂ) :
    Matrix (Fin M) (Fin M) ℂ :=
  Matrix.of fun α β ↦ S.aConst j α β + S.G j α β (kmStateEquiv M w)

/-- Evaluated localized inverse matrix `A₀_loc(w)⁻¹`. -/
@[expose] def KmGlobalCoeff.matInv {d M : ℕ} (S : KmGlobalCoeff d M) (w : Fin M → ℂ) :
    Matrix (Fin M) (Fin M) ℂ :=
  Matrix.of fun α β ↦ S.a0InvConst α β + S.gInv α β (kmStateEquiv M w)

/-- Evaluated localized forcing vector `F_loc(w)`. -/
@[expose] def KmGlobalCoeff.vecF {d M : ℕ} (S : KmGlobalCoeff d M) (w : Fin M → ℂ) :
    Fin M → ℂ :=
  fun α ↦ S.gF α (kmStateEquiv M w)

/-- Entry formula for `KmGlobalCoeff.mat₀`. -/
@[simp]
theorem KmGlobalCoeff.mat₀_apply {d M : ℕ} (S : KmGlobalCoeff d M) (w : Fin M → ℂ) (α β : Fin M) :
    S.mat₀ w α β = S.a0Const α β + S.G₀ α β (kmStateEquiv M w) := rfl

/-- Entry formula for `KmGlobalCoeff.mat`. -/
@[simp]
theorem KmGlobalCoeff.mat_apply {d M : ℕ} (S : KmGlobalCoeff d M) (j : Fin d) (w : Fin M → ℂ)
    (α β : Fin M) : S.mat j w α β = S.aConst j α β + S.G j α β (kmStateEquiv M w) := rfl

/-- Entry formula for `KmGlobalCoeff.matInv`. -/
@[simp]
theorem KmGlobalCoeff.matInv_apply {d M : ℕ} (S : KmGlobalCoeff d M) (w : Fin M → ℂ)
    (α β : Fin M) : S.matInv w α β = S.a0InvConst α β + S.gInv α β (kmStateEquiv M w) := rfl

/-- Component formula for `KmGlobalCoeff.vecF`. -/
@[simp]
theorem KmGlobalCoeff.vecF_apply {d M : ℕ} (S : KmGlobalCoeff d M) (w : Fin M → ℂ) (α : Fin M) :
    S.vecF w α = S.gF α (kmStateEquiv M w) := rfl

/-- Baseline matrix `S.a0Const` is Hermitian. -/
theorem KmGlobalCoeff.isHermitian_a0Const {d M : ℕ} (S : KmGlobalCoeff d M) :
    S.a0Const.IsHermitian := by
  have h := S.hHerm₀ 0
  have heq : (Matrix.of fun α β ↦ S.a0Const α β + S.G₀ α β (kmStateEquiv M 0)) = S.a0Const := by
    ext α β; simp [S.hG₀0]
  rwa [heq] at h

/-- Baseline spatial matrix `S.aConst j` is Hermitian. -/
theorem KmGlobalCoeff.isHermitian_aConst {d M : ℕ} (S : KmGlobalCoeff d M) (j : Fin d) :
    (S.aConst j).IsHermitian := by
  have h := S.hHerm j 0
  have heq : (Matrix.of fun α β ↦ S.aConst j α β + S.G j α β (kmStateEquiv M 0)) = S.aConst j := by
    ext α β; simp [S.hG0]
  rwa [heq] at h

/-- Perturbation matrix `G j · · (kmStateEquiv M w)` is Hermitian for every `w`. -/
theorem KmGlobalCoeff.isHermitian_G {d M : ℕ} (S : KmGlobalCoeff d M) (j : Fin d)
    (w : Fin M → ℂ) :
    (Matrix.of fun α β ↦ S.G j α β (kmStateEquiv M w)).IsHermitian := by
  have heq : (Matrix.of fun α β ↦ S.G j α β (kmStateEquiv M w)) =
      (Matrix.of fun α β ↦ S.aConst j α β + S.G j α β (kmStateEquiv M w)) - S.aConst j := by
    ext α β; simp
  rw [heq]
  exact (S.hHerm j w).sub (S.isHermitian_aConst j)

/-- Time-reversed global coefficients `(A₀, -A, -F)` for strong left-continuity via backward
uniqueness. -/
@[expose] def KmGlobalCoeff.timeReverse {d M : ℕ} (S : KmGlobalCoeff d M) : KmGlobalCoeff d M where
  a0Const := S.a0Const
  aConst := fun j ↦ -S.aConst j
  a0InvConst := S.a0InvConst
  G₀ := S.G₀
  G := fun j α β ↦ -S.G j α β
  gInv := S.gInv
  gF := fun α ↦ -S.gF α
  hG₀0 := S.hG₀0
  hG0 := fun j α β ↦ by simp [S.hG0]
  hG_inv0 := S.hG_inv0
  hG_F0 := fun α ↦ by simp [S.hG_F0]
  c₀ := S.c₀
  C₀ := S.C₀
  hc₀ := S.hc₀
  hcC := S.hcC
  hHerm₀ := S.hHerm₀
  hHerm := fun j w ↦ by
    have heq : (Matrix.of fun α β ↦ (-S.aConst j) α β + (-S.G j α β) (kmStateEquiv M w)) =
        -(Matrix.of fun α β ↦ S.aConst j α β + S.G j α β (kmStateEquiv M w)) := by
      ext α β; simp; ring
    rw [heq]
    exact (S.hHerm j w).neg
  hCoerc := S.hCoerc
  hInv_mul := S.hInv_mul
  hMul_inv := S.hMul_inv

/-- `a0Const` of `timeReverse`. -/
@[simp] theorem KmGlobalCoeff.timeReverse_a0Const {d M : ℕ} (S : KmGlobalCoeff d M) :
    S.timeReverse.a0Const = S.a0Const := rfl
/-- `aConst` of `timeReverse`. -/
@[simp] theorem KmGlobalCoeff.timeReverse_aConst {d M : ℕ} (S : KmGlobalCoeff d M) (j) :
    S.timeReverse.aConst j = -S.aConst j := rfl
/-- `a0InvConst` of `timeReverse`. -/
@[simp] theorem KmGlobalCoeff.timeReverse_a0InvConst {d M : ℕ} (S : KmGlobalCoeff d M) :
    S.timeReverse.a0InvConst = S.a0InvConst := rfl
/-- `G₀` of `timeReverse`. -/
@[simp] theorem KmGlobalCoeff.timeReverse_G₀ {d M : ℕ} (S : KmGlobalCoeff d M) :
    S.timeReverse.G₀ = S.G₀ := rfl
/-- `G` of `timeReverse`. -/
@[simp] theorem KmGlobalCoeff.timeReverse_G {d M : ℕ} (S : KmGlobalCoeff d M) (j α β) :
    S.timeReverse.G j α β = -S.G j α β := rfl
/-- `gInv` of `timeReverse`. -/
@[simp] theorem KmGlobalCoeff.timeReverse_gInv {d M : ℕ} (S : KmGlobalCoeff d M) :
    S.timeReverse.gInv = S.gInv := rfl
/-- `gF` of `timeReverse`. -/
@[simp] theorem KmGlobalCoeff.timeReverse_gF {d M : ℕ} (S : KmGlobalCoeff d M) (α) :
    S.timeReverse.gF α = -S.gF α := rfl

/-- **Convex-cutoff global localization** of a smooth quasilinear symmetric hyperbolic system on a
compact subset `K ⊆ 𝒪`: constructs `S : KmGlobalCoeff d M` agreeing with `(𝒜₀, 𝒜, ℱ)` on `K`. -/
theorem exists_kmGlobalCoeff {d M : ℕ} {𝒪 : Set (Fin M → ℂ)}
    {𝒜₀ : (Fin M → ℂ) → Matrix (Fin M) (Fin M) ℂ}
    {𝒜 : Fin d → (Fin M → ℂ) → Matrix (Fin M) (Fin M) ℂ} {ℱ : (Fin M → ℂ) → (Fin M → ℂ)}
    (hSys : IsSmoothQuasilinearSymmetricHyperbolic 𝒪 𝒜₀ 𝒜 ℱ) {K : Set (Fin M → ℂ)}
    (hK : IsCompact K) (hK_sub : K ⊆ 𝒪) :
    ∃ S : KmGlobalCoeff d M, ∀ w ∈ K,
      S.mat₀ w = 𝒜₀ w ∧ (∀ j, S.mat j w = 𝒜 j w) ∧ S.vecF w = ℱ w := by
  obtain ⟨h𝒪, h0, hA₀_sm, hA_sm, hF_sm, hF0, hPoint⟩ := hSys
  let K' : Set (kmStateSpace M) := kmStateEquiv M '' (K ∪ {0})
  let 𝒪' : Set (kmStateSpace M) := (kmStateEquiv M).symm ⁻¹' 𝒪
  have hK' : IsCompact K' := (hK.union isCompact_singleton).image (kmStateEquiv M).continuous
  have h𝒪' : IsOpen 𝒪' := h𝒪.preimage (kmStateEquiv M).symm.continuous
  have hK'_sub : K' ⊆ 𝒪' := by
    rintro v ⟨w, hw, rfl⟩
    simp only [𝒪', Set.mem_preimage, ContinuousLinearEquiv.symm_apply_apply]
    rcases hw with hwK | rfl
    · exact hK_sub hwK
    · exact h0
  obtain ⟨ψ, hψ_sm, hψ_range, hψ_one, hψ_cpt, hψ_tsupp⟩ := hK'.exists_contDiff_cutoff h𝒪' hK'_sub
  have hψ_mem (v : kmStateSpace M) : 0 ≤ ψ v ∧ ψ v ≤ 1 := hψ_range (Set.mem_range_self v)
  let K_big : Set (Fin M → ℂ) := ((kmStateEquiv M).symm '' tsupport ψ) ∪ {0}
  have hK_big : IsCompact K_big :=
    (hψ_cpt.image (kmStateEquiv M).symm.continuous).union isCompact_singleton
  have hK_big_sub : K_big ⊆ 𝒪 := by
    rintro w (⟨v, hv, rfl⟩ | rfl)
    · exact hψ_tsupp hv
    · exact h0
  obtain ⟨c₀, C₀, hc₀, hcC, hcoerc_big⟩ :=
    exists_coercivity_on_compact hA₀_sm (fun w hw ↦ (hPoint w hw).2.2) hK_big hK_big_sub
  let mkG : ∀ (F : (Fin M → ℂ) → ℂ), ContDiffOn ℝ ∞ F 𝒪 → 𝓢(kmStateSpace M, ℂ) := fun F hF ↦ by
    have hF' : ContDiffOn ℝ ∞ (fun v : kmStateSpace M ↦ F ((kmStateEquiv M).symm v)) 𝒪' :=
      hF.comp (kmStateEquiv M).symm.contDiff.contDiffOn (fun _ hv ↦ hv)
    have hsm : ContDiff ℝ ∞ (fun v : kmStateSpace M ↦ ψ v • F ((kmStateEquiv M).symm v)) :=
      hF'.contDiff_smul_of_tsupport_subset h𝒪' hψ_sm.contDiffOn hψ_tsupp
    have hcpt : HasCompactSupport (fun v : kmStateSpace M ↦ ψ v • F ((kmStateEquiv M).symm v)) :=
      HasCompactSupport.of_support_subset_isCompact hψ_cpt fun v hv ↦
        subset_tsupport ψ fun h0' ↦ hv (by simp [h0'])
    exact hcpt.toSchwartzMap hsm
  let G₀ : Fin M → Fin M → 𝓢(kmStateSpace M, ℂ) := fun α β ↦
    mkG (fun w ↦ 𝒜₀ w α β - 𝒜₀ 0 α β) ((hA₀_sm α β).sub contDiffOn_const)
  let G : Fin d → Fin M → Fin M → 𝓢(kmStateSpace M, ℂ) := fun j α β ↦
    mkG (fun w ↦ 𝒜 j w α β - 𝒜 j 0 α β) ((hA_sm j α β).sub contDiffOn_const)
  let G_F : Fin M → 𝓢(kmStateSpace M, ℂ) := fun α ↦
    mkG (fun w ↦ ℱ w α) ((contDiff_apply ℝ (fun _ : Fin M ↦ ℂ) α).comp_contDiffOn hF_sm)
  let A₀_loc : (Fin M → ℂ) → Matrix (Fin M) (Fin M) ℂ := fun w ↦
    Matrix.of fun α β ↦ 𝒜₀ 0 α β + G₀ α β (kmStateEquiv M w)
  have hA₀_loc_eq (w : Fin M → ℂ) :
      A₀_loc w = ((1 - ψ (kmStateEquiv M w) : ℝ) : ℂ) • 𝒜₀ 0 +
        ((ψ (kmStateEquiv M w) : ℝ) : ℂ) • 𝒜₀ w := by
    ext α β
    simp only [A₀_loc, G₀, mkG, Matrix.of_apply, Matrix.add_apply, Matrix.smul_apply,
      smul_eq_mul, HasCompactSupport.toSchwartzMap_toFun, ContinuousLinearEquiv.symm_apply_apply,
      Complex.real_smul]
    push_cast; ring
  have hHerm_convex (B : (Fin M → ℂ) → Matrix (Fin M) (Fin M) ℂ)
      (hBh : ∀ w ∈ 𝒪, (B w).IsHermitian) (w : Fin M → ℂ) :
      (((1 - ψ (kmStateEquiv M w) : ℝ) : ℂ) • B 0 +
        ((ψ (kmStateEquiv M w) : ℝ) : ℂ) • B w).IsHermitian := by
    by_cases hv : kmStateEquiv M w ∈ tsupport ψ
    · have hw_mem : w ∈ 𝒪 := by simpa [𝒪'] using hψ_tsupp hv
      have h1 : (((1 - ψ (kmStateEquiv M w) : ℝ) : ℂ) • B 0).IsHermitian := by
        simpa [Matrix.IsHermitian, Matrix.conjTranspose_smul, Complex.star_def] using
          congrArg (fun m ↦ ((1 - ψ (kmStateEquiv M w) : ℝ) : ℂ) • m) (hBh 0 h0)
      have h2 : (((ψ (kmStateEquiv M w) : ℝ) : ℂ) • B w).IsHermitian := by
        simpa [Matrix.IsHermitian, Matrix.conjTranspose_smul, Complex.star_def] using
          congrArg (fun m ↦ ((ψ (kmStateEquiv M w) : ℝ) : ℂ) • m) (hBh w hw_mem)
      exact h1.add h2
    · have hψ0 : ψ (kmStateEquiv M w) = 0 := image_eq_zero_of_notMem_tsupport hv
      rw [hψ0]; simp [hBh 0 h0]
  have hHerm₀ (w : Fin M → ℂ) : (A₀_loc w).IsHermitian := by
    rw [hA₀_loc_eq w]; exact hHerm_convex 𝒜₀ (fun u hu ↦ (hPoint u hu).1) w
  have hHerm (j : Fin d) (w : Fin M → ℂ) :
      (Matrix.of fun α β ↦ 𝒜 j 0 α β + G j α β (kmStateEquiv M w)).IsHermitian := by
    have hA_eq : (Matrix.of fun α β ↦ 𝒜 j 0 α β + G j α β (kmStateEquiv M w)) =
        ((1 - ψ (kmStateEquiv M w) : ℝ) : ℂ) • 𝒜 j 0 +
          ((ψ (kmStateEquiv M w) : ℝ) : ℂ) • 𝒜 j w := by
      ext α β
      simp only [G, mkG, Matrix.of_apply, Matrix.add_apply, Matrix.smul_apply, smul_eq_mul,
        HasCompactSupport.toSchwartzMap_toFun, ContinuousLinearEquiv.symm_apply_apply,
        Complex.real_smul]
      push_cast; ring
    rw [hA_eq]; exact hHerm_convex (𝒜 j) (fun u hu ↦ (hPoint u hu).2.1 j) w
  have hCoerc (w v : Fin M → ℂ) :
      c₀ * (∑ α, ‖v α‖ ^ 2) ≤ (dotProduct (star v) ((A₀_loc w).mulVec v)).re ∧
      (dotProduct (star v) ((A₀_loc w).mulVec v)).re ≤ C₀ * (∑ α, ‖v α‖ ^ 2) := by
    have h0_c := hcoerc_big 0 (Or.inr rfl) v
    by_cases hv : kmStateEquiv M w ∈ tsupport ψ
    · have hw_big : w ∈ K_big := Or.inl ⟨kmStateEquiv M w, hv, by simp⟩
      have hw_c := hcoerc_big w hw_big v
      have hψ := hψ_mem (kmStateEquiv M w)
      have hlin : (dotProduct (star v) ((A₀_loc w).mulVec v)).re =
          (1 - ψ (kmStateEquiv M w)) * (dotProduct (star v) ((𝒜₀ 0).mulVec v)).re +
            ψ (kmStateEquiv M w) * (dotProduct (star v) ((𝒜₀ w).mulVec v)).re := by
        rw [hA₀_loc_eq w, Matrix.add_mulVec, Matrix.smul_mulVec, Matrix.smul_mulVec,
          dotProduct_add, dotProduct_smul, dotProduct_smul, Complex.add_re, smul_eq_mul,
          smul_eq_mul, Complex.re_ofReal_mul, Complex.re_ofReal_mul]
      rw [hlin]
      constructor <;> nlinarith [hψ.1, hψ.2, h0_c.1, h0_c.2, hw_c.1, hw_c.2]
    · have hψ0 : ψ (kmStateEquiv M w) = 0 := image_eq_zero_of_notMem_tsupport hv
      rw [hA₀_loc_eq w, hψ0]
      simpa using h0_c
  have hA₀_det (v : kmStateSpace M) : (A₀_loc ((kmStateEquiv M).symm v)).det ≠ 0 := by
    refine det_ne_zero_of_posDef fun u hu ↦ ?_
    have hss : 0 < ∑ α : Fin M, ‖u α‖ ^ 2 := by
      obtain ⟨α₀, hα₀⟩ := Function.ne_iff.mp hu
      exact lt_of_lt_of_le (sq_pos_of_pos (norm_pos_iff.mpr hα₀))
        (Finset.single_le_sum (fun α _ ↦ sq_nonneg ‖u α‖) (Finset.mem_univ α₀))
    exact lt_of_lt_of_le (mul_pos hc₀ hss) (hCoerc _ u).1
  have hA₀_loc_sm (α β : Fin M) :
      ContDiff ℝ ∞ (fun v : kmStateSpace M ↦ A₀_loc ((kmStateEquiv M).symm v) α β) := by
    have heq : (fun v : kmStateSpace M ↦ A₀_loc ((kmStateEquiv M).symm v) α β) =
        fun v ↦ 𝒜₀ 0 α β + G₀ α β v := by
      ext v; simp [A₀_loc]
    rw [heq]
    exact contDiff_const.add (G₀ α β).smooth'
  let G_inv : Fin M → Fin M → 𝓢(kmStateSpace M, ℂ) := fun α β ↦ by
    have hsm : ContDiff ℝ ∞ (fun v : kmStateSpace M ↦
        (A₀_loc ((kmStateEquiv M).symm v))⁻¹ α β - (𝒜₀ 0)⁻¹ α β) :=
      (contDiff_matrix_inv_entry hA₀_loc_sm hA₀_det α β).sub contDiff_const
    have hcpt : HasCompactSupport (fun v : kmStateSpace M ↦
        (A₀_loc ((kmStateEquiv M).symm v))⁻¹ α β - (𝒜₀ 0)⁻¹ α β) :=
      HasCompactSupport.of_support_subset_isCompact hψ_cpt fun v hv ↦ by
        by_contra hnot
        have hψ0 : ψ v = 0 := image_eq_zero_of_notMem_tsupport hnot
        have hloc : A₀_loc ((kmStateEquiv M).symm v) = 𝒜₀ 0 := by
          rw [hA₀_loc_eq]; simp [hψ0]
        exact hv (by simp [hloc])
    exact hcpt.toSchwartzMap hsm
  have hA₀_loc_0 : A₀_loc 0 = 𝒜₀ 0 := by
    rw [hA₀_loc_eq]; ext α β; simp [sub_eq_add_neg]; ring
  have hmatInv_eq (w : Fin M → ℂ) :
      (Matrix.of fun α β ↦ (𝒜₀ 0)⁻¹ α β + G_inv α β (kmStateEquiv M w)) = (A₀_loc w)⁻¹ := by
    ext α β
    change (𝒜₀ 0)⁻¹ α β + ((A₀_loc ((kmStateEquiv M).symm (kmStateEquiv M w)))⁻¹ α β -
      (𝒜₀ 0)⁻¹ α β) = (A₀_loc w)⁻¹ α β
    simp
  have hdetw_unit (w : Fin M → ℂ) : IsUnit (A₀_loc w).det := by
    have h := hA₀_det (kmStateEquiv M w)
    rw [ContinuousLinearEquiv.symm_apply_apply] at h
    exact isUnit_iff_ne_zero.mpr h
  let S : KmGlobalCoeff d M :=
    { a0Const := 𝒜₀ 0
      aConst := fun j ↦ 𝒜 j 0
      a0InvConst := (𝒜₀ 0)⁻¹
      G₀ := G₀
      G := G
      gInv := G_inv
      gF := G_F
      hG₀0 := fun α β ↦ by
        change ψ 0 • (𝒜₀ ((kmStateEquiv M).symm 0) α β - 𝒜₀ 0 α β) = 0; simp
      hG0 := fun j α β ↦ by
        change ψ 0 • (𝒜 j ((kmStateEquiv M).symm 0) α β - 𝒜 j 0 α β) = 0; simp
      hG_inv0 := fun α β ↦ by
        change (A₀_loc ((kmStateEquiv M).symm 0))⁻¹ α β - (𝒜₀ 0)⁻¹ α β = 0; simp [hA₀_loc_0]
      hG_F0 := fun α ↦ by
        change ψ 0 • ℱ ((kmStateEquiv M).symm 0) α = 0; simp [hF0]
      c₀ := c₀
      C₀ := C₀
      hc₀ := hc₀
      hcC := hcC
      hHerm₀ := hHerm₀
      hHerm := hHerm
      hCoerc := hCoerc
      hInv_mul := fun w ↦ by
        rw [hmatInv_eq w]; exact Matrix.nonsing_inv_mul (A₀_loc w) (hdetw_unit w)
      hMul_inv := fun w ↦ by
        rw [hmatInv_eq w]; exact Matrix.mul_nonsing_inv (A₀_loc w) (hdetw_unit w) }
  refine ⟨S, fun w hw ↦ ?_⟩
  have hψ1 : ψ (kmStateEquiv M w) = 1 := interior_subset (hψ_one ⟨w, Or.inl hw, rfl⟩)
  refine ⟨?_, fun j ↦ ?_, ?_⟩
  · ext α β
    change 𝒜₀ 0 α β + ψ (kmStateEquiv M w) •
      (𝒜₀ ((kmStateEquiv M).symm (kmStateEquiv M w)) α β - 𝒜₀ 0 α β) = 𝒜₀ w α β
    simp [hψ1]
  · ext α β
    change 𝒜 j 0 α β + ψ (kmStateEquiv M w) •
      (𝒜 j ((kmStateEquiv M).symm (kmStateEquiv M w)) α β - 𝒜 j 0 α β) = 𝒜 j w α β
    simp [hψ1]
  · ext α
    change ψ (kmStateEquiv M w) • ℱ ((kmStateEquiv M).symm (kmStateEquiv M w)) α = ℱ w α
    simp [hψ1]

end QuasilinearGlobalLoc

section WeightedL2AndIBP

variable {d M : ℕ}

/-- Matrix-vector multiplication in `L²(ℝ^d, ℂ)^M` by `x ↦ A_c + B(x)` with `B α β ∈ C₀(ℝ^d, ℂ)`. -/
@[expose] def kmMatMulLp (A_c : Matrix (Fin M) (Fin M) ℂ)
    (B : Fin M → Fin M → C₀(CoordinateSpace d, ℂ))
    (u : Fin M → Lp ℂ 2 (volume : Measure (CoordinateSpace d))) :
    Fin M → Lp ℂ 2 (volume : Measure (CoordinateSpace d)) :=
  fun α ↦ ∑ β : Fin M, (A_c α β • u β + c0MulLp (B α β) (u β))

/-- Component evaluation of `kmMatMulLp`. -/
@[simp]
theorem kmMatMulLp_apply (A_c : Matrix (Fin M) (Fin M) ℂ)
    (B : Fin M → Fin M → C₀(CoordinateSpace d, ℂ))
    (u : Fin M → Lp ℂ 2 (volume : Measure (CoordinateSpace d))) (α : Fin M) :
    kmMatMulLp A_c B u α = ∑ β : Fin M, (A_c α β • u β + c0MulLp (B α β) (u β)) := rfl

/-- Almost-everywhere formula for `kmMatMulLp`. -/
theorem coeFn_kmMatMulLp (A_c : Matrix (Fin M) (Fin M) ℂ)
    (B : Fin M → Fin M → C₀(CoordinateSpace d, ℂ))
    (u : Fin M → Lp ℂ 2 (volume : Measure (CoordinateSpace d))) (α : Fin M) :
    (kmMatMulLp A_c B u α : CoordinateSpace d → ℂ) =ᵐ[volume]
      fun x ↦ ∑ β : Fin M, (A_c α β + B α β x) * (u β : CoordinateSpace d → ℂ) x := by
  have hsum : ∀ (T : Finset (Fin M)),
      ((∑ β ∈ T, (A_c α β • u β + c0MulLp (B α β) (u β)) :
        Lp ℂ 2 (volume : Measure (CoordinateSpace d))) : CoordinateSpace d → ℂ) =ᵐ[volume]
        fun x ↦ ∑ β ∈ T, (A_c α β + B α β x) * (u β : CoordinateSpace d → ℂ) x := by
    intro T
    induction T using Finset.induction_on with
    | empty => simp only [Finset.sum_empty]; exact Lp.coeFn_zero ℂ 2 volume
    | insert a T ha ih =>
      rw [Finset.sum_insert ha]
      filter_upwards [Lp.coeFn_add (A_c α a • u a + c0MulLp (B α a) (u a))
          (∑ β ∈ T, (A_c α β • u β + c0MulLp (B α β) (u β))),
        Lp.coeFn_add (A_c α a • u a) (c0MulLp (B α a) (u a)),
        Lp.coeFn_smul (A_c α a) (u a), coeFn_c0MulLp (B α a) (u a), ih]
        with x h1 h2 h3 h4 h5
      rw [h1, Pi.add_apply, h2, Pi.add_apply, h3, Pi.smul_apply, smul_eq_mul, h4, h5,
        Finset.sum_insert ha]
      ring
  exact hsum Finset.univ

/-- Weighted `L²(ℝ^d, ℂ)^M` energy `∑_α Re ⟪u α, (A_c + B) u α⟫_{L²}`. -/
@[expose] def kmWeightedEnergy (A_c : Matrix (Fin M) (Fin M) ℂ)
    (B : Fin M → Fin M → C₀(CoordinateSpace d, ℂ))
    (u : Fin M → Lp ℂ 2 (volume : Measure (CoordinateSpace d))) : ℝ :=
  ∑ α : Fin M, (⟪u α, kmMatMulLp A_c B u α⟫_ℂ).re

/-- Unfolding of `kmWeightedEnergy`. -/
@[simp]
theorem kmWeightedEnergy_apply (A_c : Matrix (Fin M) (Fin M) ℂ)
    (B : Fin M → Fin M → C₀(CoordinateSpace d, ℂ))
    (u : Fin M → Lp ℂ 2 (volume : Measure (CoordinateSpace d))) :
    kmWeightedEnergy A_c B u = ∑ α : Fin M, (⟪u α, kmMatMulLp A_c B u α⟫_ℂ).re := rfl

/-- Pointwise integral formula for the weighted `L²` inner product. -/
theorem kmWeightedInner_eq_integral (A_c : Matrix (Fin M) (Fin M) ℂ)
    (B : Fin M → Fin M → C₀(CoordinateSpace d, ℂ))
    (u v : Fin M → Lp ℂ 2 (volume : Measure (CoordinateSpace d))) :
    (∑ α : Fin M, (⟪u α, kmMatMulLp A_c B v α⟫_ℂ).re) =
      ∫ x : CoordinateSpace d,
        (dotProduct (star fun α ↦ (u α : CoordinateSpace d → ℂ) x)
          ((Matrix.of fun α β ↦ A_c α β + B α β x).mulVec
            fun β ↦ (v β : CoordinateSpace d → ℂ) x)).re := by
  have hint (α : Fin M) : Integrable
      (fun x : CoordinateSpace d ↦
        (⟪(u α : CoordinateSpace d → ℂ) x, (kmMatMulLp A_c B v α : CoordinateSpace d → ℂ) x⟫_ℂ).re)
      volume :=
    Complex.reCLM.integrable_comp (L2.integrable_inner (u α) (kmMatMulLp A_c B v α))
  have h1 : (∑ α : Fin M, (⟪u α, kmMatMulLp A_c B v α⟫_ℂ).re) =
      ∫ x : CoordinateSpace d, ∑ α : Fin M,
        (⟪(u α : CoordinateSpace d → ℂ) x, (kmMatMulLp A_c B v α : CoordinateSpace d → ℂ) x⟫_ℂ).re
      := by
    rw [integral_finsetSum _ fun α _ ↦ hint α]
    refine Finset.sum_congr rfl fun α _ ↦ ?_
    rw [L2.inner_def, ← Complex.reCLM_apply,
      ← Complex.reCLM.integral_comp_comm (L2.integrable_inner (u α) (kmMatMulLp A_c B v α))]
    rfl
  rw [h1]
  refine integral_congr_ae ?_
  filter_upwards [eventually_all.mpr fun α ↦ coeFn_kmMatMulLp A_c B v α] with x hx
  simp only [dotProduct, Matrix.mulVec, Matrix.of_apply, Pi.star_apply, Complex.re_sum]
  refine Finset.sum_congr rfl fun α _ ↦ ?_
  rw [hx α]
  congr 1
  change (∑ β : Fin M, (A_c α β + B α β x) * (v β : CoordinateSpace d → ℂ) x) *
      (starRingEnd ℂ) ((u α : CoordinateSpace d → ℂ) x) = _
  rw [← Complex.star_def, Finset.sum_mul, Finset.mul_sum]
  refine Finset.sum_congr rfl fun β _ ↦ by ring

/-- Symmetry of the weighted `L²` bilinear form when `A_c + B(x)` is pointwise Hermitian. -/
theorem kmWeightedInner_symm (A_c : Matrix (Fin M) (Fin M) ℂ)
    (B : Fin M → Fin M → C₀(CoordinateSpace d, ℂ))
    (hHerm : ∀ x : CoordinateSpace d, (Matrix.of fun α β ↦ A_c α β + B α β x).IsHermitian)
    (u v : Fin M → Lp ℂ 2 (volume : Measure (CoordinateSpace d))) :
    (∑ α : Fin M, (⟪u α, kmMatMulLp A_c B v α⟫_ℂ).re) =
      ∑ α : Fin M, (⟪v α, kmMatMulLp A_c B u α⟫_ℂ).re := by
  rw [kmWeightedInner_eq_integral, kmWeightedInner_eq_integral]
  refine integral_congr_ae (.of_forall fun x ↦ ?_)
  dsimp only
  set M_x : Matrix (Fin M) (Fin M) ℂ := Matrix.of fun α β ↦ A_c α β + B α β x
  have hMx : M_x.IsHermitian := hHerm x
  have hconj : star (dotProduct (star fun α ↦ (u α : CoordinateSpace d → ℂ) x)
      (M_x.mulVec fun β ↦ (v β : CoordinateSpace d → ℂ) x)) =
      dotProduct (star fun α ↦ (v α : CoordinateSpace d → ℂ) x)
        (M_x.mulVec fun β ↦ (u β : CoordinateSpace d → ℂ) x) := by
    simp only [dotProduct, Matrix.mulVec, Finset.mul_sum, star_sum, Pi.star_apply]
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun α _ ↦ Finset.sum_congr rfl fun β _ ↦ ?_
    have hentry : star (M_x β α) = M_x α β := by
      simpa [Matrix.conjTranspose_apply] using congrArg (fun m ↦ m α β) hMx
    simp only [star_mul', star_star, hentry]
    ring
  rw [← Complex.conj_re, ← Complex.star_def, hconj]

/-- Lower coercivity bound for `kmWeightedEnergy`. -/
theorem le_kmWeightedEnergy {c₀ : ℝ} (A_c : Matrix (Fin M) (Fin M) ℂ)
    (B : Fin M → Fin M → C₀(CoordinateSpace d, ℂ))
    (hLower : ∀ (x : CoordinateSpace d) (v : Fin M → ℂ),
      c₀ * (∑ α, ‖v α‖ ^ 2) ≤
        (dotProduct (star v) ((Matrix.of fun α β ↦ A_c α β + B α β x).mulVec v)).re)
    (u : Fin M → Lp ℂ 2 (volume : Measure (CoordinateSpace d))) :
    c₀ * (∑ α : Fin M, ‖u α‖ ^ 2) ≤ kmWeightedEnergy A_c B u := by
  rw [kmWeightedEnergy_apply, kmWeightedInner_eq_integral]
  have hsum : (∑ α : Fin M, ‖u α‖ ^ 2) =
      ∫ x : CoordinateSpace d, ∑ α : Fin M, ‖(u α : CoordinateSpace d → ℂ) x‖ ^ 2 := by
    rw [integral_finsetSum _ fun α _ ↦ (Lp.memLp (u α)).norm.integrable_sq]
    exact Finset.sum_congr rfl fun α _ ↦ (Lp.integral_norm_sq_eq_norm_sq (u α)).symm
  rw [hsum, ← integral_const_mul]
  have hint_lhs : Integrable (fun x : CoordinateSpace d ↦
      c₀ * ∑ α : Fin M, ‖(u α : CoordinateSpace d → ℂ) x‖ ^ 2) volume :=
    (integrable_finsetSum _ fun α _ ↦ (Lp.memLp (u α)).norm.integrable_sq).const_mul c₀
  have hint_rhs : Integrable (fun x : CoordinateSpace d ↦
      (dotProduct (star fun α ↦ (u α : CoordinateSpace d → ℂ) x)
        ((Matrix.of fun α β ↦ A_c α β + B α β x).mulVec
          fun β ↦ (u β : CoordinateSpace d → ℂ) x)).re) volume := by
    have h1 : Integrable (fun x : CoordinateSpace d ↦ ∑ α : Fin M,
        (⟪(u α : CoordinateSpace d → ℂ) x, (kmMatMulLp A_c B u α : CoordinateSpace d → ℂ) x⟫_ℂ).re)
        volume :=
      integrable_finsetSum _ fun α _ ↦
        Complex.reCLM.integrable_comp (L2.integrable_inner (u α) (kmMatMulLp A_c B u α))
    refine h1.congr ?_
    filter_upwards [eventually_all.mpr fun α ↦ coeFn_kmMatMulLp A_c B u α] with x hx
    simp only [dotProduct, Matrix.mulVec, Matrix.of_apply, Pi.star_apply, Complex.re_sum]
    refine Finset.sum_congr rfl fun α _ ↦ ?_
    rw [hx α]
    congr 1
    change (∑ β : Fin M, (A_c α β + B α β x) * (u β : CoordinateSpace d → ℂ) x) *
        (starRingEnd ℂ) ((u α : CoordinateSpace d → ℂ) x) = _
    rw [← Complex.star_def, Finset.sum_mul, Finset.mul_sum]
    refine Finset.sum_congr rfl fun β _ ↦ by ring
  exact integral_mono_ae hint_lhs hint_rhs
    (.of_forall fun x ↦ hLower x fun α ↦ (u α : CoordinateSpace d → ℂ) x)

/-- Upper coercivity bound for `kmWeightedEnergy`. -/
theorem kmWeightedEnergy_le {C₀ : ℝ} (A_c : Matrix (Fin M) (Fin M) ℂ)
    (B : Fin M → Fin M → C₀(CoordinateSpace d, ℂ))
    (hUpper : ∀ (x : CoordinateSpace d) (v : Fin M → ℂ),
      (dotProduct (star v) ((Matrix.of fun α β ↦ A_c α β + B α β x).mulVec v)).re ≤
        C₀ * (∑ α, ‖v α‖ ^ 2))
    (u : Fin M → Lp ℂ 2 (volume : Measure (CoordinateSpace d))) :
    kmWeightedEnergy A_c B u ≤ C₀ * (∑ α : Fin M, ‖u α‖ ^ 2) := by
  have hneg : kmWeightedEnergy (-A_c) (fun α β ↦ -B α β) u = -kmWeightedEnergy A_c B u := by
    simp only [kmWeightedEnergy_apply, kmMatMulLp_apply, Matrix.neg_apply, neg_smul, map_neg,
      neg_apply, ← neg_add, Finset.sum_neg_distrib, inner_neg_right, Complex.neg_re]
  have hlo := le_kmWeightedEnergy (c₀ := -C₀) (-A_c) (fun α β ↦ -B α β) (fun x v ↦ by
    have hM : (Matrix.of fun α β ↦ (-A_c) α β + (-B α β) x) =
        -(Matrix.of fun α β ↦ A_c α β + B α β x) := by
      ext α β; simp; ring
    rw [hM, Matrix.neg_mulVec, dotProduct_neg, Complex.neg_re]
    linarith [hUpper x v]) u
  linarith

/-- Auxiliary weighted-Fourier `L²` membership for `kmMollLiftToH1`. -/
private lemma kmMollLiftToH1_memLp {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E]
    (s ε : ℝ) (hε : 0 < ε) (u : H^{s}(E, ℂ)) :
    MemLp (fun ξ : E ↦ (((1 + ‖ξ‖ ^ 2) ^ ((1 : ℝ) / 2) : ℝ) : ℂ) *
      ((𝓕 (kmMollCLM s ε u).toLp : Lp ℂ 2 (volume : Measure E)) : E → ℂ) ξ) 2 volume := by
  set R : ℝ := Real.sqrt (1 + (2 / ε) ^ 2)
  have hbd : ∀ᵐ ξ : E ∂volume,
      ‖(((1 + ‖ξ‖ ^ 2) ^ ((1 : ℝ) / 2) : ℝ) : ℂ) *
        ((𝓕 (kmMollCLM s ε u).toLp : Lp ℂ 2 (volume : Measure E)) : E → ℂ) ξ‖ ≤
        R * ‖((𝓕 (kmMollCLM s ε u).toLp : Lp ℂ 2 (volume : Measure E)) : E → ℂ) ξ‖ := by
    filter_upwards [fourier_toLp_kmMollCLM_ae_eq s ε u] with ξ hξ
    rw [norm_mul, Complex.norm_real, Real.norm_of_nonneg (by positivity)]
    by_cases hξ_le : ‖ξ‖ ≤ 2 / ε
    · refine mul_le_mul_of_nonneg_right ?_ (norm_nonneg _)
      rw [← Real.sqrt_eq_rpow]
      exact Real.sqrt_le_sqrt (by nlinarith [norm_nonneg ξ])
    · push Not at hξ_le
      have hzero : kmMollSymbol ε ξ = 0 := by
        rw [kmMollSymbol_apply]
        have hdist : (kmBump E).rOut ≤ ‖ε • ξ‖ := by
          rw [kmBump_rOut, norm_smul, Real.norm_of_nonneg hε.le]
          exact ((div_lt_iff₀' hε).mp hξ_le).le
        have h0 : kmBump E (ε • ξ) = 0 :=
          (kmBump E).zero_of_le_dist (by simpa [dist_zero_right] using hdist)
        simp [h0]
      rw [hξ, hzero, zero_mul, norm_zero, mul_zero, mul_zero]
  have hmeas : AEStronglyMeasurable (fun ξ : E ↦
      (((1 + ‖ξ‖ ^ 2) ^ ((1 : ℝ) / 2) : ℝ) : ℂ) *
        ((𝓕 (kmMollCLM s ε u).toLp : Lp ℂ 2 (volume : Measure E)) : E → ℂ) ξ) volume :=
    (Complex.continuous_ofReal.comp
      ((continuous_const.add (continuous_norm.pow 2)).rpow_const
        (fun ξ ↦ Or.inl (by positivity : (0 : ℝ) < 1 + ‖ξ‖ ^ 2).ne'))).aestronglyMeasurable.mul
      (Lp.aestronglyMeasurable _)
  exact ((Lp.memLp (𝓕 (kmMollCLM s ε u).toLp : Lp ℂ 2 volume)).norm.const_mul R).mono' hmeas hbd

/-- **`H¹` lift of a mollified Bessel potential `kmMollCLM s ε u`** (`ε > 0`): produces the unique
`v ∈ H^1(E, ℂ)` whose `L²` representative is `(kmMollCLM s ε u).toLp`, so its directional
derivatives in `L²` equal `(kmMollLiftCLM s ε hε (besselLineDerivCLM s w u)).toLp`. -/
def kmMollLiftToH1 {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E]
    (s ε : ℝ) (hε : 0 < ε) (u : H^{s}(E, ℂ)) : H^{1}(E, ℂ) :=
  (exists_bessel_of_memLp_weight_fourier (r := 1) zero_le_one (kmMollCLM s ε u).toLp
    (kmMollLiftToH1_memLp s ε hε u)).choose

/-- `L²` identification of `kmMollLiftToH1`:
`(inclusion zero_le_one (kmMollLiftToH1 s ε hε u)).toLp = (kmMollCLM s ε u).toLp`. -/
theorem inclusion_kmMollLiftToH1_toLp {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E]
    (s ε : ℝ) (hε : 0 < ε) (u : H^{s}(E, ℂ)) :
    (inclusion zero_le_one (kmMollLiftToH1 s ε hε u)).toLp = (kmMollCLM s ε u).toLp :=
  (exists_bessel_of_memLp_weight_fourier (r := 1) zero_le_one (kmMollCLM s ε u).toLp
    (kmMollLiftToH1_memLp s ε hε u)).choose_spec.1

/-- Directional derivative identification of `kmMollLiftToH1`:
`∂_w (kmMollLiftToH1 s ε hε u) = kmMollLiftCLM s ε hε (∂_w u)` in `L²`. -/
theorem lineDeriv_kmMollLiftToH1_toLp {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E]
    (s ε : ℝ) (hε : 0 < ε) (w : E) (u : H^{s}(E, ℂ)) :
    (inclusion (sub_nonneg.mpr le_rfl)
        (besselLineDerivCLM 1 w (kmMollLiftToH1 s ε hε u))).toLp =
      (kmMollLiftCLM s ε hε (besselLineDerivCLM s w u)).toLp := by
  let g : E → ℂ := fun ξ ↦ (2 * Real.pi * Complex.I * (⟪ξ, w⟫_ℝ : ℂ)) * kmMollSymbol ε ξ
  have hg_tg : g.HasTemperateGrowth := by
    have h1 : (fun ξ : E ↦ (⟪ξ, w⟫_ℝ : ℂ)).HasTemperateGrowth := by fun_prop
    exact ((Function.HasTemperateGrowth.const (2 * Real.pi * Complex.I)).mul h1).mul
      (hasTemperateGrowth_kmMollSymbol ε)
  have hC_nn : 0 ≤ 2 * Real.pi * ‖w‖ * (2 / ε) := by positivity
  have hg_bd : ∀ ξ : E, ‖g ξ‖ * (1 + ‖ξ‖ ^ 2) ^ ((s - s) / 2) ≤ 2 * Real.pi * ‖w‖ * (2 / ε) := by
    intro ξ
    simp only [sub_self, zero_div, Real.rpow_zero, mul_one, g]
    rw [norm_mul]
    by_cases hξ : ‖ξ‖ ≤ 2 / ε
    · have hnorm : ‖2 * (Real.pi : ℂ) * Complex.I * (⟪ξ, w⟫_ℝ : ℂ)‖ ≤
          2 * Real.pi * (2 / ε * ‖w‖) := by
        rw [norm_mul, norm_mul, norm_mul, Complex.norm_ofNat, Complex.norm_real,
          Real.norm_of_nonneg Real.pi_pos.le, Complex.norm_I, mul_one, Complex.norm_real,
          Real.norm_eq_abs]
        exact mul_le_mul_of_nonneg_left
          ((abs_real_inner_le_norm ξ w).trans (mul_le_mul_of_nonneg_right hξ (norm_nonneg w)))
          (by positivity)
      calc ‖2 * (Real.pi : ℂ) * Complex.I * (⟪ξ, w⟫_ℝ : ℂ)‖ * ‖kmMollSymbol ε ξ‖
          ≤ (2 * Real.pi * (2 / ε * ‖w‖)) * 1 :=
            mul_le_mul hnorm (norm_kmMollSymbol_le_one ε ξ) (norm_nonneg _) (by positivity)
        _ = 2 * Real.pi * ‖w‖ * (2 / ε) := by ring
    · push Not at hξ
      have h0 : kmBump E (ε • ξ) = 0 := (kmBump E).zero_of_le_dist <| by
        rw [dist_zero_right, norm_smul, Real.norm_of_nonneg hε.le, kmBump_rOut]
        exact ((div_lt_iff₀' hε).mp hξ).le
      simp [kmMollSymbol_apply, h0, hC_nn]
  let Tw : H^{s}(E, ℂ) →L[ℂ] H^{s}(E, ℂ) := fourierMultBesselCLM s s g hg_tg hC_nn hg_bd
  have hclm : kmMollLiftCLM (E := E) s ε hε ∘L besselLineDerivCLM s w = Tw := by
    refine BesselPotentialSpace.continuousLinearMap_ext (E := E) (F := ℂ)
      ENNReal.ofNat_ne_top fun φ ↦ ?_
    simp only [ContinuousLinearMap.comp_apply, besselLineDerivCLM_toBesselPotentialSpaceCLM,
      kmMollLiftCLM_toBesselPotentialSpaceCLM, Tw, fourierMultBesselCLM_toBesselPotentialSpaceCLM]
    congr 1
    rw [SchwartzMap.fourierMultiplierCLM_apply, SchwartzMap.fourierMultiplierCLM_apply]
    congr 1
    ext ξ
    have hv : (fun x : E ↦ inner ℝ x w).HasTemperateGrowth := by fun_prop
    rw [SchwartzMap.smulLeftCLM_apply_apply (hasTemperateGrowth_kmMollSymbol ε),
      SchwartzMap.smulLeftCLM_apply_apply hg_tg, SchwartzMap.fourier_lineDerivOp_eq]
    simp [SchwartzMap.smulLeftCLM_apply_apply hv, smul_eq_mul, g]
    ring
  have hrhs_eq : kmMollLiftCLM s ε hε (besselLineDerivCLM s w u) = Tw u :=
    DFunLike.congr_fun hclm u
  apply (Lp.fourierTransformₗᵢ E ℂ).injective
  change (𝓕 (inclusion (sub_nonneg.mpr le_rfl)
      (besselLineDerivCLM 1 w (kmMollLiftToH1 s ε hε u))).toLp : Lp ℂ 2 volume) =
    (𝓕 (kmMollLiftCLM s ε hε (besselLineDerivCLM s w u)).toLp : Lp ℂ 2 volume)
  rw [hrhs_eq]
  apply Lp.ext
  have h1 := BesselPotentialSpace.fourier_inclusion_besselLineDerivCLM_ae_eq (s := 1) le_rfl w
    (kmMollLiftToH1 s ε hε u)
  rw [inclusion_kmMollLiftToH1_toLp] at h1
  have h2 := fourier_toLp_kmMollCLM_ae_eq s ε u
  have h3 := fourier_toLp_fourierMultBesselCLM_ae_eq s s g hg_tg hC_nn hg_bd u
  filter_upwards [h1, h2, h3] with ξ hξ1 hξ2 hξ3
  rw [hξ1, hξ2, hξ3]
  simp only [sub_self, zero_div, Real.rpow_zero, Complex.ofReal_one, mul_one, smul_eq_mul, g]
  ring

/-- Constant-coefficient Hermitian flux skew-adjointness on `H¹(ℝ^d, ℂ)^M`. -/
theorem km_constCoeff_ibp {A_c : Matrix (Fin M) (Fin M) ℂ} (hHerm : A_c.IsHermitian)
    (j : Fin d) (u : Fin M → H^{1}(CoordinateSpace d, ℂ)) :
    (∑ α : Fin M, ∑ β : Fin M,
      (⟪(inclusion zero_le_one (u α)).toLp,
        A_c α β • (inclusion (sub_nonneg.mpr le_rfl)
          (besselLineDerivCLM 1 (EuclideanSpace.single j (1 : ℝ)) (u β))).toLp⟫_ℂ).re) = 0 := by
  let fu (α : Fin M) : Lp ℂ 2 (volume : Measure (CoordinateSpace d)) :=
    𝓕 (inclusion zero_le_one (u α)).toLp
  let fdu (β : Fin M) : Lp ℂ 2 (volume : Measure (CoordinateSpace d)) :=
    𝓕 (inclusion (sub_nonneg.mpr le_rfl)
      (besselLineDerivCLM 1 (EuclideanSpace.single j (1 : ℝ)) (u β))).toLp
  have hint (α β : Fin M) : Integrable
      (fun ξ ↦ (A_c α β * ⟪(fu α : CoordinateSpace d → ℂ) ξ,
        (fdu β : CoordinateSpace d → ℂ) ξ⟫_ℂ).re) volume :=
    Complex.reCLM.integrable_comp ((L2.integrable_inner (fu α) (fdu β)).const_mul (A_c α β))
  have hterm (α β : Fin M) :
      (⟪(inclusion zero_le_one (u α)).toLp,
        A_c α β • (inclusion (sub_nonneg.mpr le_rfl)
          (besselLineDerivCLM 1 (EuclideanSpace.single j (1 : ℝ)) (u β))).toLp⟫_ℂ).re =
      ∫ ξ, (A_c α β * ⟪(fu α : CoordinateSpace d → ℂ) ξ,
        (fdu β : CoordinateSpace d → ℂ) ξ⟫_ℂ).re := by
    rw [inner_smul_right, ← Lp.inner_fourier_eq, L2.inner_def]
    change (A_c α β * ∫ ξ, ⟪(fu α : _ → ℂ) ξ, (fdu β : _ → ℂ) ξ⟫_ℂ).re = _
    rw [← integral_const_mul, ← Complex.reCLM_apply,
      (Complex.reCLM.integral_comp_comm ((L2.integrable_inner (fu α) (fdu β)).const_mul _)).symm]
    rfl
  simp_rw [hterm]
  rw [← Finset.sum_congr rfl fun α _ ↦ (integral_finsetSum _ fun β _ ↦ hint α β),
    ← integral_finsetSum _ fun α _ ↦ integrable_finsetSum _ fun β _ ↦ hint α β]
  refine (integral_congr_ae (g := fun _ ↦ (0 : ℝ)) ?_).trans (integral_zero _ _)
  filter_upwards [eventually_all.mpr fun β ↦
      BesselPotentialSpace.fourier_inclusion_besselLineDerivCLM_ae_eq (s := 1) le_rfl
        (EuclideanSpace.single j (1 : ℝ)) (u β)] with ξ hξ
  let S : ℂ := ∑ α, ∑ β, star ((fu α : _ → ℂ) ξ) *
    (A_c α β * (((2 * Real.pi * ⟪ξ, EuclideanSpace.single j (1 : ℝ)⟫_ℝ : ℝ) : ℂ) *
      Complex.I * (fu β : _ → ℂ) ξ))
  have hS_eq : (∑ α, ∑ β, (A_c α β * ⟪(fu α : _ → ℂ) ξ, (fdu β : _ → ℂ) ξ⟫_ℂ).re) = S.re := by
    dsimp only [S]; simp only [Complex.re_sum]
    refine Finset.sum_congr rfl fun α _ ↦ Finset.sum_congr rfl fun β _ ↦ ?_
    congr 1
    have hξ' : (fdu β : _ → ℂ) ξ =
        2 * Real.pi * Complex.I * (⟪ξ, EuclideanSpace.single j (1 : ℝ)⟫_ℝ : ℂ) *
          (fu β : _ → ℂ) ξ := by
      simpa only [fdu, fu, smul_eq_mul] using hξ β
    rw [hξ']
    change A_c α β * ((2 * Real.pi * Complex.I * (⟪ξ, EuclideanSpace.single j (1 : ℝ)⟫_ℝ : ℂ) *
      (fu β : _ → ℂ) ξ) * (starRingEnd ℂ) ((fu α : _ → ℂ) ξ)) = _
    rw [← Complex.star_def]; push_cast; ring
  have hconj : star S = -S := by
    dsimp only [S]; simp only [star_sum, ← Finset.sum_neg_distrib]; rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun α _ ↦ Finset.sum_congr rfl fun β _ ↦ ?_
    have hA : star (A_c β α) = A_c α β := by
      simpa [Matrix.conjTranspose_apply] using congrArg (fun m ↦ m α β) hHerm
    simp only [star_mul', hA, Complex.star_def, starRingEnd_self_apply, Complex.conj_ofReal,
      Complex.conj_I]; ring
  have hre : (star S).re = S.re := Complex.conj_re S
  have hneg : (star S).re = -S.re := by rw [hconj, Complex.neg_re]
  linarith

/-- Scalar variable-coefficient integration by parts on `H^1 × H^s × H^1` (`dim E < 2 (s - 1)`):
`⟪u, b · ∂_w v⟫_{L²} + ⟪∂_w u, b · v⟫_{L²} = - ⟪u, (∂_w b) · v⟫_{L²}`. -/
theorem km_scalar_ibp {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E]
    {s : ℝ} (hs1 : Module.finrank ℝ E < 2 * (s - 1)) (w : E) (b : H^{s}(E, ℂ))
    (u v : H^{1}(E, ℂ)) :
    ⟪(inclusion zero_le_one u).toLp,
        c0MulLp (toZeroAtInftyCLM (by linarith : Module.finrank ℝ E < 2 * s) b)
          (inclusion (sub_nonneg.mpr le_rfl) (besselLineDerivCLM 1 w v)).toLp⟫_ℂ +
      ⟪(inclusion (sub_nonneg.mpr le_rfl) (besselLineDerivCLM 1 w u)).toLp,
        c0MulLp (toZeroAtInftyCLM (by linarith : Module.finrank ℝ E < 2 * s) b)
          (inclusion zero_le_one v).toLp⟫_ℂ =
    -⟪(inclusion zero_le_one u).toLp,
        c0MulLp (toZeroAtInftyCLM hs1 (besselLineDerivCLM s w b))
          (inclusion zero_le_one v).toLp⟫_ℂ := by
  have hs : Module.finrank ℝ E < 2 * s := by linarith
  have hschwartz : ∀ (φ ψ χ : 𝓢(E, ℂ)),
      ⟪(inclusion zero_le_one (SchwartzMap.toBesselPotentialSpaceCLM 1 2 φ)).toLp,
          c0MulLp (toZeroAtInftyCLM hs (SchwartzMap.toBesselPotentialSpaceCLM s 2 χ))
            (inclusion (sub_nonneg.mpr le_rfl)
              (besselLineDerivCLM 1 w (SchwartzMap.toBesselPotentialSpaceCLM 1 2 ψ))).toLp⟫_ℂ +
        ⟪(inclusion (sub_nonneg.mpr le_rfl)
              (besselLineDerivCLM 1 w (SchwartzMap.toBesselPotentialSpaceCLM 1 2 φ))).toLp,
          c0MulLp (toZeroAtInftyCLM hs (SchwartzMap.toBesselPotentialSpaceCLM s 2 χ))
            (inclusion zero_le_one (SchwartzMap.toBesselPotentialSpaceCLM 1 2 ψ)).toLp⟫_ℂ =
      -⟪(inclusion zero_le_one (SchwartzMap.toBesselPotentialSpaceCLM 1 2 φ)).toLp,
          c0MulLp (toZeroAtInftyCLM hs1
              (besselLineDerivCLM s w (SchwartzMap.toBesselPotentialSpaceCLM s 2 χ)))
            (inclusion zero_le_one (SchwartzMap.toBesselPotentialSpaceCLM 1 2 ψ)).toLp⟫_ℂ := by
    intro φ ψ χ
    let L : ℂ →L[ℝ] ℂ →L[ℝ] ℂ :=
      LinearMap.mkContinuous₂
        { toFun := fun z ↦
            { toFun := fun y ↦ star z * y
              map_add' := fun y₁ y₂ ↦ mul_add _ _ _
              map_smul' := fun r y ↦ by simp [Complex.real_smul]; ring }
          map_add' := fun z₁ z₂ ↦ by ext y; simp [add_mul]
          map_smul' := fun r z ↦ by ext y; simp [Complex.real_smul]; ring }
        1 (fun z y ↦ by simp)
    have hL (z y : ℂ) : L z y = star z * y := rfl
    let mulχψ : 𝓢(E, ℂ) := SchwartzMap.pairing (ContinuousLinearMap.mul ℂ ℂ) χ ψ
    have hmul_apply (f g : 𝓢(E, ℂ)) (x : E) :
        SchwartzMap.pairing (ContinuousLinearMap.mul ℂ ℂ) f g x = f x * g x := by
      rw [SchwartzMap.pairing_apply_apply, ContinuousLinearMap.mul_apply']
    have hibp := SchwartzMap.integral_bilinear_lineDerivOp_right_eq_neg_left
      (μ := (volume : Measure E)) φ mulχψ L w
    simp_rw [hL] at hibp
    have hleib (x : E) : (∂_{w} mulχψ : 𝓢(E, ℂ)) x =
        (∂_{w} χ : 𝓢(E, ℂ)) x * ψ x + χ x * (∂_{w} ψ : 𝓢(E, ℂ)) x := by
      rw [SchwartzMap.lineDerivOp_apply_eq_fderiv, SchwartzMap.lineDerivOp_apply_eq_fderiv,
        SchwartzMap.lineDerivOp_apply_eq_fderiv]
      have h1 := (χ.differentiableAt (x := x)).hasFDerivAt.mul
        (ψ.differentiableAt (x := x)).hasFDerivAt
      have hfun : (mulχψ : E → ℂ) = ⇑χ * ⇑ψ := funext (hmul_apply χ ψ)
      rw [hfun, h1.fderiv]
      simp [smul_eq_mul]; ring
    have hpair (r : ℝ) (hr : Module.finrank ℝ E < 2 * r) (a c d : 𝓢(E, ℂ)) :
        ⟪(a.toLp 2 (volume : Measure E)),
          c0MulLp (toZeroAtInftyCLM hr (SchwartzMap.toBesselPotentialSpaceCLM r 2 c))
            (d.toLp 2 (volume : Measure E))⟫_ℂ =
        ∫ x : E, star (a x) * (c x * d x) := by
      rw [L2.inner_def]
      refine integral_congr_ae ?_
      filter_upwards [a.coeFn_toLp (p := 2) (by simp) volume, coeFn_c0MulLp
          (toZeroAtInftyCLM hr (SchwartzMap.toBesselPotentialSpaceCLM r 2 c))
          (d.toLp 2 volume), d.coeFn_toLp (p := 2) (by simp) volume] with x ha hc hd
      rw [ha, hc, hd, toZeroAtInftyCLM_toBesselPotentialSpaceCLM_apply]
      change (c x * d x) * (starRingEnd ℂ) (a x) = _
      rw [← Complex.star_def]; ring
    have htoLp (r : ℝ) (hr : 0 ≤ r) (f : 𝓢(E, ℂ)) :
        (inclusion hr (SchwartzMap.toBesselPotentialSpaceCLM r 2 f)).toLp =
          f.toLp 2 (volume : Measure E) := by
      rw [inclusion_toBesselPotentialSpaceCLM, SchwartzMap.toLp_toBesselPotentialSpaceCLM_zero]
    rw [besselLineDerivCLM_toBesselPotentialSpaceCLM, besselLineDerivCLM_toBesselPotentialSpaceCLM,
      besselLineDerivCLM_toBesselPotentialSpaceCLM, htoLp, htoLp, htoLp, htoLp,
      hpair s hs, hpair s hs, hpair (s - 1) hs1]
    have hint_mul (f g : 𝓢(E, ℂ)) : Integrable (fun x : E ↦ star (φ x) * (f x * g x)) volume := by
      refine ((SchwartzMap.pairing (ContinuousLinearMap.mul ℂ ℂ) f g).integrable.norm.const_mul
        (SchwartzMap.seminorm ℝ 0 0 φ)).mono' (by fun_prop) (.of_forall fun x ↦ ?_)
      rw [norm_mul, norm_star, ← hmul_apply f g x]
      exact mul_le_mul_of_nonneg_right (by simpa using SchwartzMap.le_seminorm ℝ 0 0 φ x)
        (norm_nonneg _)
    have hlhs : ∫ x : E, star (φ x) * (∂_{w} mulχψ : 𝓢(E, ℂ)) x =
        (∫ x : E, star (φ x) * ((∂_{w} χ : 𝓢(E, ℂ)) x * ψ x)) +
          ∫ x : E, star (φ x) * (χ x * (∂_{w} ψ : 𝓢(E, ℂ)) x) := by
      rw [← integral_add (hint_mul (∂_{w} χ) ψ) (hint_mul χ (∂_{w} ψ))]
      refine integral_congr_ae (.of_forall fun x ↦ ?_)
      dsimp only; rw [hleib x, mul_add]
    have hrhs : (∫ x : E, star ((∂_{w} φ : 𝓢(E, ℂ)) x) * mulχψ x) =
        ∫ x : E, star ((∂_{w} φ : 𝓢(E, ℂ)) x) * (χ x * ψ x) :=
      integral_congr_ae (.of_forall fun x ↦ by dsimp only; rw [hmul_apply χ ψ x])
    rw [hlhs, hrhs] at hibp
    exact eq_neg_of_add_eq_zero_left (by
      have h := eq_neg_iff_add_eq_zero.mp hibp
      linear_combination h)
  have hdense1 := SchwartzMap.denseRange_toBesselPotentialSpaceCLM (E := E) (F := ℂ) (p := 2) 1
    ENNReal.ofNat_ne_top
  have hdenses := SchwartzMap.denseRange_toBesselPotentialSpaceCLM (E := E) (F := ℂ) (p := 2) s
    ENNReal.ofNat_ne_top
  obtain ⟨un, hun_mem, hun_lim⟩ :=
    mem_closure_iff_seq_limit.mp (hdense1.closure_eq ▸ Set.mem_univ u)
  obtain ⟨vn, hvn_mem, hvn_lim⟩ :=
    mem_closure_iff_seq_limit.mp (hdense1.closure_eq ▸ Set.mem_univ v)
  obtain ⟨bn, hbn_mem, hbn_lim⟩ :=
    mem_closure_iff_seq_limit.mp (hdenses.closure_eq ▸ Set.mem_univ b)
  choose φn hφn using hun_mem
  choose ψn hψn using hvn_mem
  choose χn hχn using hbn_mem
  have hφ_lim : Tendsto (fun n ↦ SchwartzMap.toBesselPotentialSpaceCLM 1 2 (φn n)) atTop (𝓝 u) :=
    by simpa only [hφn] using hun_lim
  have hψ_lim : Tendsto (fun n ↦ SchwartzMap.toBesselPotentialSpaceCLM 1 2 (ψn n)) atTop (𝓝 v) :=
    by simpa only [hψn] using hvn_lim
  have hχ_lim : Tendsto (fun n ↦ SchwartzMap.toBesselPotentialSpaceCLM s 2 (χn n)) atTop (𝓝 b) :=
    by simpa only [hχn] using hbn_lim
  have htoLp_cont : Continuous (fun z : H^{0}(E, ℂ) ↦ z.toLp) := by
    have heq : (fun z : H^{0}(E, ℂ) ↦ z.toLp) = ⇑(toLpₗᵢ E ℂ 0 2) :=
      funext fun z ↦ (BesselPotentialSpace.toLpₗᵢ_apply z).symm
    rw [heq]
    exact (toLpₗᵢ E ℂ 0 2).continuous
  have hu0_lim : Tendsto (fun n ↦
      (inclusion zero_le_one (SchwartzMap.toBesselPotentialSpaceCLM 1 2 (φn n))).toLp) atTop
      (𝓝 (inclusion zero_le_one u).toLp) :=
    ((htoLp_cont.comp (inclusion zero_le_one).continuous).tendsto u).comp hφ_lim
  have hv0_lim : Tendsto (fun n ↦
      (inclusion zero_le_one (SchwartzMap.toBesselPotentialSpaceCLM 1 2 (ψn n))).toLp) atTop
      (𝓝 (inclusion zero_le_one v).toLp) :=
    ((htoLp_cont.comp (inclusion zero_le_one).continuous).tendsto v).comp hψ_lim
  have hdu_lim : Tendsto (fun n ↦ (inclusion (sub_nonneg.mpr le_rfl)
      (besselLineDerivCLM 1 w (SchwartzMap.toBesselPotentialSpaceCLM 1 2 (φn n)))).toLp) atTop
      (𝓝 (inclusion (sub_nonneg.mpr le_rfl) (besselLineDerivCLM 1 w u)).toLp) :=
    ((htoLp_cont.comp
      ((inclusion (sub_nonneg.mpr le_rfl)).continuous.comp
        (besselLineDerivCLM 1 w).continuous)).tendsto u).comp hφ_lim
  have hdv_lim : Tendsto (fun n ↦ (inclusion (sub_nonneg.mpr le_rfl)
      (besselLineDerivCLM 1 w (SchwartzMap.toBesselPotentialSpaceCLM 1 2 (ψn n)))).toLp) atTop
      (𝓝 (inclusion (sub_nonneg.mpr le_rfl) (besselLineDerivCLM 1 w v)).toLp) :=
    ((htoLp_cont.comp
      ((inclusion (sub_nonneg.mpr le_rfl)).continuous.comp
        (besselLineDerivCLM 1 w).continuous)).tendsto v).comp hψ_lim
  have hb0_lim : Tendsto (fun n ↦
      toZeroAtInftyCLM hs (SchwartzMap.toBesselPotentialSpaceCLM s 2 (χn n))) atTop
      (𝓝 (toZeroAtInftyCLM hs b)) :=
    ((toZeroAtInftyCLM hs).continuous.tendsto b).comp hχ_lim
  have hdb_lim : Tendsto (fun n ↦ toZeroAtInftyCLM hs1
      (besselLineDerivCLM s w (SchwartzMap.toBesselPotentialSpaceCLM s 2 (χn n))))
      atTop (𝓝 (toZeroAtInftyCLM hs1 (besselLineDerivCLM s w b))) :=
    (((toZeroAtInftyCLM hs1).continuous.comp
      (besselLineDerivCLM s w).continuous).tendsto b).comp hχ_lim
  have hL1 := Filter.Tendsto.inner (𝕜 := ℂ) hu0_lim
    ((c0MulLp.continuous₂.tendsto _).comp (hb0_lim.prodMk_nhds hdv_lim))
  have hL2 := Filter.Tendsto.inner (𝕜 := ℂ) hdu_lim
    ((c0MulLp.continuous₂.tendsto _).comp (hb0_lim.prodMk_nhds hv0_lim))
  have hR := (Filter.Tendsto.inner (𝕜 := ℂ) hu0_lim
    ((c0MulLp.continuous₂.tendsto _).comp (hdb_lim.prodMk_nhds hv0_lim))).neg
  exact tendsto_nhds_unique (hL1.add hL2) (hR.congr fun n ↦ (hschwartz (φn n) (ψn n) (χn n)).symm)

/-- **Variable-coefficient Hermitian integration by parts** on `H¹(ℝ^d, ℂ)^M`:
for Hermitian `A_c` and `B α β ∈ H^s(ℝ^d, ℂ)` (`d / 2 + 1 < s`) with pointwise Hermitian `B(x)`,
`2 * Re ⟨u, (A_c + B) ∂_j u⟩_{L²} = - Re ⟨u, (∂_j B) u⟩_{L²}`. -/
theorem km_hermitian_ibp {s : ℝ} (hs1 : (d : ℝ) < 2 * (s - 1))
    {A_c : Matrix (Fin M) (Fin M) ℂ} (hHerm_c : A_c.IsHermitian)
    {B : Fin M → Fin M → H^{s}(CoordinateSpace d, ℂ)}
    (hHerm_B : ∀ x : CoordinateSpace d,
      (Matrix.of fun α β ↦
        toZeroAtInftyCLM (by rw [finrank_euclideanSpace_fin]; linarith) (B α β) x).IsHermitian)
    (j : Fin d) (u : Fin M → H^{1}(CoordinateSpace d, ℂ)) :
    2 * (∑ α : Fin M, (⟪(inclusion zero_le_one (u α)).toLp,
        kmMatMulLp A_c (fun α β ↦
            toZeroAtInftyCLM (by rw [finrank_euclideanSpace_fin]; linarith) (B α β))
          (fun β ↦ (inclusion (sub_nonneg.mpr le_rfl)
            (besselLineDerivCLM 1 (EuclideanSpace.single j (1 : ℝ)) (u β))).toLp) α⟫_ℂ).re) =
      -∑ α : Fin M, ∑ β : Fin M, (⟪(inclusion zero_le_one (u α)).toLp,
        c0MulLp (toZeroAtInftyCLM (by rw [finrank_euclideanSpace_fin]; exact hs1)
            (besselLineDerivCLM s (EuclideanSpace.single j (1 : ℝ)) (B α β)))
          ((inclusion zero_le_one (u β)).toLp)⟫_ℂ).re := by
  have hs1' : Module.finrank ℝ (CoordinateSpace d) < 2 * (s - 1) := by
    rw [finrank_euclideanSpace_fin]; exact hs1
  have hs' : Module.finrank ℝ (CoordinateSpace d) < 2 * s := by linarith
  let B₀ : Fin M → Fin M → C₀(CoordinateSpace d, ℂ) := fun α β ↦ toZeroAtInftyCLM hs' (B α β)
  let u0 : Fin M → Lp ℂ 2 (volume : Measure (CoordinateSpace d)) :=
    fun α ↦ (inclusion zero_le_one (u α)).toLp
  let du : Fin M → Lp ℂ 2 (volume : Measure (CoordinateSpace d)) :=
    fun β ↦ (inclusion (sub_nonneg.mpr le_rfl)
      (besselLineDerivCLM 1 (EuclideanSpace.single j (1 : ℝ)) (u β))).toLp
  have hsplit : (∑ α : Fin M, (⟪u0 α, kmMatMulLp A_c B₀ du α⟫_ℂ).re) =
      (∑ α : Fin M, ∑ β : Fin M, (⟪u0 α, A_c α β • du β⟫_ℂ).re) +
        ∑ α : Fin M, ∑ β : Fin M, (⟪u0 α, c0MulLp (B₀ α β) (du β)⟫_ℂ).re := by
    rw [← Finset.sum_add_distrib]; refine Finset.sum_congr rfl fun α _ ↦ ?_
    rw [kmMatMulLp_apply, inner_sum, Complex.re_sum, ← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun β _ ↦ by rw [inner_add_right, Complex.add_re]
  have hconst := km_constCoeff_ibp hHerm_c j u
  have hsymm : (∑ α : Fin M, ∑ β : Fin M, (⟪du α, c0MulLp (B₀ α β) (u0 β)⟫_ℂ).re) =
      ∑ α : Fin M, ∑ β : Fin M, (⟪u0 α, c0MulLp (B₀ α β) (du β)⟫_ℂ).re := by
    have h0 := kmWeightedInner_symm (0 : Matrix (Fin M) (Fin M) ℂ) B₀ (fun x ↦ by
      simpa [B₀] using hHerm_B x) du u0
    have hsimp (f g : Fin M → Lp ℂ 2 (volume : Measure (CoordinateSpace d))) :
        (∑ α : Fin M, (⟪f α, kmMatMulLp (0 : Matrix (Fin M) (Fin M) ℂ) B₀ g α⟫_ℂ).re) =
          ∑ α : Fin M, ∑ β : Fin M, (⟪f α, c0MulLp (B₀ α β) (g β)⟫_ℂ).re :=
      Finset.sum_congr rfl fun α _ ↦ by
        simp only [kmMatMulLp_apply, Matrix.zero_apply, zero_smul, zero_add, inner_sum,
          Complex.re_sum]
    rwa [hsimp, hsimp] at h0
  have hscalar : (∑ α : Fin M, ∑ β : Fin M, (⟪u0 α, c0MulLp (B₀ α β) (du β)⟫_ℂ).re) +
      (∑ α : Fin M, ∑ β : Fin M, (⟪du α, c0MulLp (B₀ α β) (u0 β)⟫_ℂ).re) =
      -∑ α : Fin M, ∑ β : Fin M, (⟪u0 α,
        c0MulLp (toZeroAtInftyCLM hs1'
          (besselLineDerivCLM s (EuclideanSpace.single j (1 : ℝ)) (B α β))) (u0 β)⟫_ℂ).re := by
    rw [← Finset.sum_add_distrib, ← Finset.sum_neg_distrib]
    refine Finset.sum_congr rfl fun α _ ↦ ?_
    rw [← Finset.sum_add_distrib, ← Finset.sum_neg_distrib]
    refine Finset.sum_congr rfl fun β _ ↦ ?_
    simpa only [Complex.add_re, Complex.neg_re] using congrArg Complex.re
      (km_scalar_ibp hs1' (EuclideanSpace.single j (1 : ℝ)) (B α β) (u α) (u β))
  change 2 * (∑ α : Fin M, (⟪u0 α, kmMatMulLp A_c B₀ du α⟫_ℂ).re) = _; linarith

end WeightedL2AndIBP

end TauCeti
