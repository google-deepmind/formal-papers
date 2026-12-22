/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The PaperLib contributors
-/
module

public import PaperLib.Analysis.Approximation.KolmogorovWidth
public import PaperLib.Analysis.Approximation.SamplingWidths
public import PaperLib.Analysis.OperatorIdeal.GelfandBernstein.Basic
public import Mathlib.Analysis.InnerProductSpace.Reproducing
public import Mathlib.Analysis.Normed.Lp.lpSpace
public import Mathlib.MeasureTheory.Measure.Count

import TauCeti.Analysis.OperatorIdeal.ApproximationNumber.MinMax

/-!
# Sampling Widths, Gelfand Widths, Approximation Numbers, and Bounded Scalar RKHS Embeddings

This module develops linear sampling widths `PaperLib.Metric.linearSamplingWidth`
($g_m^{\mathrm{lin}}$) for continuous linear maps `ι : F →L[𝕜] lp (fun _ : D ↦ 𝕜) ∞` (factored
onto `PaperLib.Approximation.eLpLinearSamplingNumber` at $p = \infty$ under counting measure),
Gelfand widths `PaperLib.Metric.gelfandWidth` ($c_n$, factored onto
`PaperLib.Approximation.eOperatorGelfandWidth`) and bridges for TauCeti's approximation numbers
`ContinuousLinearMap.singularValue` ($a_n$) for general continuous linear maps `ι : F →L[𝕜] E`
between normed spaces over `ℝ` or `ℂ`, proves the Hilbert-domain equivalence $c_n = a_n$
(`PaperLib.Metric.gelfandWidth_eq_singularValue`), connects these operator widths with
`Metric.linearWidth` and `Metric.setGelfandWidth`, and develops the bounded scalar reproducing
kernel Hilbert space (`RKHS`) embedding `PaperLib.RKHS.toLpInftyCLM`, kernel translate dictionary
`PaperLib.RKHS.kernelTranslateSet`, nodal span `PaperLib.RKHS.nodalSpan`, power function
`PaperLib.RKHS.powerFun`, and RKHS width transference identities under standard Lean axioms
(`propext`, `Classical.choice`, `Quot.sound`).

## Main definitions

* `PaperLib.Metric.linearSamplingWidth`: linear sampling $m$-width $g_m^{\mathrm{lin}}$ in
  $\ell_\infty(D, \mathbb{K})$, factored onto `PaperLib.Approximation.eLpLinearSamplingNumber`.
* `PaperLib.Metric.gelfandWidth`: Gelfand $n$-width $c_n$ for `ι : F →L[𝕜] E`, factored onto
  `PaperLib.Approximation.eOperatorGelfandWidth`.
* `PaperLib.RKHS.IsBoundedKernel`, `PaperLib.RKHS.toLpInftyCLM`: bounded scalar kernel predicate
  and continuous linear $\ell_\infty$ evaluation embedding.
* `PaperLib.RKHS.kernelTranslateSet`, `PaperLib.RKHS.nodalSpan`, `PaperLib.RKHS.powerFun`: kernel
  translate dictionary, finite-node span, and kernel interpolation power function.

## Main results

* `PaperLib.Metric.linearSamplingWidth_eq_toReal_eLpLinearSamplingNumber`,
  `PaperLib.Metric.linearSamplingWidth_complex_eq_normedLinearSamplingNumber`,
  `PaperLib.Metric.linearSamplingWidth_def`, `PaperLib.Metric.bddAbove_linearSamplingError`,
  `PaperLib.Metric.linearSamplingWidth_nonneg`, `PaperLib.Metric.linearSamplingWidth_le`,
  `PaperLib.Metric.linearSamplingWidth_le_of_forall_le`,
  `PaperLib.Metric.le_linearSamplingWidth_iff`,
  `PaperLib.Metric.linearSamplingWidth_eq_zero_of_isEmpty`,
  `PaperLib.Metric.linearSamplingWidth_antitone`, `PaperLib.Metric.linearSamplingWidth_le_norm`,
  `PaperLib.Metric.linearSamplingWidth_zero`: linear sampling $m$-width calculus and bridges.
* `PaperLib.Metric.gelfandWidth_eq_toReal_eOperatorGelfandWidth`,
  `PaperLib.Metric.gelfandWidth_def`, `PaperLib.Metric.gelfandWidth_nonneg`,
  `PaperLib.Metric.gelfandWidth_le`, `PaperLib.Metric.gelfandWidth_le_of_forall_le`,
  `PaperLib.Metric.le_gelfandWidth_iff`, `PaperLib.Metric.gelfandWidth_antitone`,
  `PaperLib.Metric.gelfandWidth_le_norm`, `PaperLib.Metric.gelfandWidth_zero`,
  `PaperLib.Metric.gelfandWidth_le_linearSamplingWidth`,
  `PaperLib.Metric.setGelfandWidth_image_closedBall_le_gelfandWidth_of_denseRange`: Gelfand
  $n$-width calculus and bridges.
* `PaperLib.Metric.coe_singularValue_eq_sInf`,
  `PaperLib.Metric.singularValue_le_linearWidth_image_closedBall`: unit-ball `sInf` formula and
  bridge to `Metric.linearWidth` for `ContinuousLinearMap.singularValue`.
* `PaperLib.Metric.gelfandNumber_le_gelfandWidth`, `PaperLib.Metric.gelfandWidth_le_singularValue`,
  `PaperLib.Metric.gelfandWidth_eq_singularValue`: Hilbert-domain equivalence $c_n = a_n$.
* `PaperLib.RKHS.norm_kerFun_one_sq`, `PaperLib.RKHS.norm_kerFun_one_eq_sqrt_re`,
  `PaperLib.RKHS.norm_apply_le_norm_kerFun_one`, `PaperLib.RKHS.isBoundedKernel_def`,
  `PaperLib.RKHS.isBoundedKernel_iff_exists_norm_le`,
  `PaperLib.RKHS.isBoundedKernel_iff_bddAbove_sqrt_re`: bounded scalar kernel characterization.
* `PaperLib.RKHS.toLpInftyCLM_apply`, `PaperLib.RKHS.injective_toLpInftyCLM`,
  `PaperLib.RKHS.norm_toLpInftyCLM_le`, `PaperLib.RKHS.norm_toLpInftyCLM_eq`: properties of the
  $\ell_\infty$ evaluation embedding.
* `PaperLib.RKHS.kernelTranslateSet_def`, `PaperLib.RKHS.mem_kernelTranslateSet_iff`,
  `PaperLib.RKHS.nonempty_kernelTranslateSet`, `PaperLib.RKHS.isBounded_kernelTranslateSet`,
  `PaperLib.RKHS.nodalSpan_def`, `PaperLib.RKHS.kerFun_mem_nodalSpan`,
  `PaperLib.RKHS.finiteDimensional_nodalSpan`, `PaperLib.RKHS.rank_nodalSpan_le`,
  `PaperLib.RKHS.powerFun_def`, `PaperLib.RKHS.powerFun_nonneg`,
  `PaperLib.RKHS.powerFun_apply_mem`, `PaperLib.RKHS.powerFun_eq_norm_orthogonal_starProjection`,
  `PaperLib.RKHS.powerFun_le_norm`, `PaperLib.RKHS.bddAbove_range_powerFun`,
  `PaperLib.RKHS.sSup_range_powerFun_eq_worstApproxError`: kernel translate dictionary, nodal span,
  and power function API.
* `PaperLib.RKHS.norm_toLpInftyCLM_comp_orthogonal_subtypeL`,
  `PaperLib.RKHS.singularValue_toLpInftyCLM_eq_kolmogorovWidth`,
  `PaperLib.RKHS.gelfandWidth_toLpInftyCLM_eq_kolmogorovWidth`,
  `PaperLib.RKHS.linearSamplingWidth_toLpInftyCLM_le_sSup_powerFun`,
  `PaperLib.RKHS.linearSamplingWidth_toLpInftyCLM_eq_sInf_powerFun`: RKHS transference identities.

## References

* A. Pinkus, *$n$-Widths in Approximation Theory*, Ergebnisse der Mathematik und ihrer Grenzgebiete
  (3), Vol. 7, Springer-Verlag, Berlin, 1985, `doi:10.1007/978-3-642-69894-1`.
* V. Temlyakov, *Greedy Approximation*, Cambridge Monographs on Applied and Computational
  Mathematics, Vol. 20, Cambridge University Press, 2008, `doi:10.1017/cbo9780511762291`.
* A. Pietsch, *$s$-Numbers of operators in Banach spaces*, Studia Mathematica **51** (1974),
  201–223, `doi:10.4064/sm-51-3-201-223`.
* D. Krieg and M. Ullrich, *Function values are enough for $L_2$-approximation*, Foundations of
  Computational Mathematics **21** (2021), 1141–1151, `doi:10.1007/s10208-020-09481-w`.
* D. Krieg and M. Ullrich, *Function values are enough for $L_2$-approximation: Part II*, Journal
  of Complexity **66** (2021), 101569, `doi:10.1016/j.jco.2021.101569`.
* Sebastian Neumayer, Tino Ullrich, *A sharp bound for sampling widths in the uniform norm:
  kernel $D$-optimal designs and oversampling*, arXiv:2609.15556 (2026) (source licensed under
  CC BY 4.0).
-/

public section

open scoped ComplexOrder ENNReal InnerProductSpace NNReal

namespace PaperLib

namespace Metric

/-! ### 1. Linear Sampling Widths, Gelfand Widths, and Approximation Widths -/

section Widths

variable {𝕜 : Type*} [RCLike 𝕜]

private noncomputable def sampleEvalCLM {D F : Type*} [NormedAddCommGroup F] [NormedSpace 𝕜 F]
    (ι : F →L[𝕜] lp (fun _ : D ↦ 𝕜) ∞) {m : ℕ} (x : Fin m → D) : F →L[𝕜] (Fin m → 𝕜) :=
  LinearMap.mkContinuous
    { toFun := fun f i ↦ ι f (x i)
      map_add' := fun f g ↦ by ext i; simp
      map_smul' := fun c f ↦ by ext i; simp }
    ‖ι‖
    fun f ↦ (pi_norm_le_iff_of_nonneg (mul_nonneg (norm_nonneg ι) (norm_nonneg f))).mpr fun i ↦
      (lp.norm_apply_le_norm ENNReal.top_ne_zero (ι f) (x i)).trans (ι.le_opNorm f)

private lemma bddAbove_clm_closedBall {E F : Type*} [SeminormedAddCommGroup E] [NormedSpace 𝕜 E]
    [NormedAddCommGroup F] [NormedSpace 𝕜 F] (T : F →L[𝕜] E) :
    BddAbove ((fun f : F ↦ ‖T f‖) '' _root_.Metric.closedBall 0 1) := by
  refine ⟨‖T‖, ?_⟩
  rintro _ ⟨f, hf, rfl⟩
  have hf1 : ‖f‖ ≤ 1 := by simpa [_root_.Metric.mem_closedBall, dist_zero_right] using hf
  exact (T.le_opNorm f).trans (mul_le_of_le_one_right (norm_nonneg T) hf1)

private lemma biSup_eNorm_closedBall_eq_ofReal_sSup {F E : Type*} [NormedAddCommGroup F]
    [SeminormedAddCommGroup E] (g : F → E)
    (hbdd : BddAbove ((fun f : F ↦ ‖g f‖) '' _root_.Metric.closedBall 0 1)) :
    (⨆ f ∈ _root_.Metric.closedBall (0 : F) 1, ‖g f‖ₑ) =
      ENNReal.ofReal (sSup ((fun f : F ↦ ‖g f‖) '' _root_.Metric.closedBall 0 1)) := by
  have hle : (⨆ f ∈ _root_.Metric.closedBall (0 : F) 1, ‖g f‖ₑ) ≤
      ENNReal.ofReal (sSup ((fun f : F ↦ ‖g f‖) '' _root_.Metric.closedBall 0 1)) :=
    iSup₂_le fun f hf ↦ by
      rw [← ofReal_norm]; exact ENNReal.ofReal_le_ofReal (le_csSup hbdd ⟨f, hf, rfl⟩)
  refine le_antisymm hle ?_
  have hne : (⨆ f ∈ _root_.Metric.closedBall (0 : F) 1, ‖g f‖ₑ) ≠ ⊤ :=
    ne_top_of_le_ne_top ENNReal.ofReal_ne_top hle
  rw [← ENNReal.ofReal_toReal hne]
  refine ENNReal.ofReal_le_ofReal (Real.sSup_le ?_ ENNReal.toReal_nonneg)
  rintro _ ⟨f, hf, rfl⟩
  rw [← ENNReal.ofReal_le_iff_le_toReal hne, ofReal_norm]
  exact le_biSup (fun x ↦ ‖g x‖ₑ) hf

private lemma norm_le_of_symmetric_fooling {E : Type*} [SeminormedAddCommGroup E]
    [NormedSpace 𝕜 E] (u c : E) {r : ℝ} (hp : ‖u - c‖ ≤ r) (hm : ‖-u - c‖ ≤ r) : ‖u‖ ≤ r := by
  have heq : ((2 : ℝ) : 𝕜) • u = (u - c) - (-u - c) := by
    rw [RCLike.ofReal_ofNat, two_smul]; abel
  have h2u : 2 * ‖u‖ ≤ 2 * r := calc
    2 * ‖u‖ = ‖((2 : ℝ) : 𝕜) • u‖ := by
      rw [norm_smul, RCLike.norm_ofReal]; norm_num
    _ = ‖(u - c) - (-u - c)‖ := by rw [heq]
    _ ≤ ‖u - c‖ + ‖-u - c‖ := norm_sub_le _ _
    _ ≤ r + r := add_le_add hp hm
    _ = 2 * r := by ring
  linarith

section LinearSampling

variable {D F : Type*} [NormedAddCommGroup F] [NormedSpace 𝕜 F]

private lemma eLpNorm_count_top (g : D → 𝕜) :
    let _ : MeasurableSpace D := ⊤
    MeasureTheory.eLpNorm g ⊤ (MeasureTheory.Measure.count : MeasureTheory.Measure D) =
      ⨆ x : D, ‖g x‖ₑ := by
  dsimp only
  let _ : MeasurableSpace D := ⊤
  have hmeas : Measurable g := fun _ _ ↦ trivial
  rw [MeasureTheory.eLpNorm_exponent_top hmeas.stronglyMeasurable.aestronglyMeasurable,
    MeasureTheory.eLpNormEssSup]
  refine le_antisymm ?_ ?_
  · exact essSup_le_of_ae_le _ (Filter.Eventually.of_forall fun x ↦ le_iSup (fun y ↦ ‖g y‖ₑ) x)
  · exact iSup_le fun x ↦
      MeasureTheory.Measure.ae_count_iff.mp (ENNReal.ae_le_essSup fun y ↦ ‖g y‖ₑ) x

private lemma lp_infty_eNorm_eq_iSup (u : lp (fun _ : D ↦ 𝕜) ∞) :
    ‖u‖ₑ = ⨆ x : D, ‖u x‖ₑ := by
  have hle : (⨆ x : D, ‖u x‖ₑ) ≤ ‖u‖ₑ := iSup_le fun x ↦ by
    rw [← ofReal_norm, ← ofReal_norm]
    exact ENNReal.ofReal_le_ofReal (lp.norm_apply_le_norm ENNReal.top_ne_zero u x)
  refine le_antisymm ?_ hle
  have hne : (⨆ x : D, ‖u x‖ₑ) ≠ ⊤ := ne_top_of_le_ne_top eNorm_ne_top hle
  rw [← ENNReal.ofReal_toReal hne, ← ofReal_norm]
  exact ENNReal.ofReal_le_ofReal <| lp.norm_le_of_forall_le ENNReal.toReal_nonneg fun x ↦ by
    rw [← ENNReal.ofReal_le_iff_le_toReal hne, ofReal_norm]
    exact le_iSup (fun y : D ↦ ‖u y‖ₑ) x

private lemma memLp_count_top_of_lp (u : lp (fun _ : D ↦ 𝕜) ∞) :
    let _ : MeasurableSpace D := ⊤
    MeasureTheory.MemLp (u : D → 𝕜) ⊤ (MeasureTheory.Measure.count : MeasureTheory.Measure D) := by
  dsimp only
  let _ : MeasurableSpace D := ⊤
  rw [MeasureTheory.memLp_iff_eLpNorm_of_ne_zero ENNReal.top_ne_zero, eLpNorm_count_top,
    ← lp_infty_eNorm_eq_iSup]
  exact eNorm_lt_top

private noncomputable def lpInftyToLpCount (u : lp (fun _ : D ↦ 𝕜) ∞) :
    letI : MeasurableSpace D := ⊤
    MeasureTheory.Lp 𝕜 ⊤ (MeasureTheory.Measure.count : MeasureTheory.Measure D) :=
  letI : MeasurableSpace D := ⊤
  (memLp_count_top_of_lp u).toLp (u : D → 𝕜)

private lemma coeFn_lpInftyToLpCount (u : lp (fun _ : D ↦ 𝕜) ∞) (t : D) :
    (let _ : MeasurableSpace D := ⊤; (lpInftyToLpCount u : D → 𝕜) t) = u t := by
  dsimp only
  let _ : MeasurableSpace D := ⊤
  exact MeasureTheory.Measure.ae_count_iff.mp (memLp_count_top_of_lp u).coeFn_toLp t

private noncomputable def lpCountToLpInfty
    (ψ : letI : MeasurableSpace D := ⊤;
      MeasureTheory.Lp 𝕜 ⊤ (MeasureTheory.Measure.count : MeasureTheory.Measure D)) :
    lp (fun _ : D ↦ 𝕜) ∞ :=
  letI : MeasurableSpace D := ⊤
  have hne : (⨆ x : D, ‖(ψ : D → 𝕜) x‖ₑ) ≠ ⊤ := by
    rw [← eLpNorm_count_top]; exact (MeasureTheory.Lp.memLp ψ).eLpNorm_ne_top
  ⟨(ψ : D → 𝕜), memℓp_infty ⟨(⨆ x : D, ‖(ψ : D → 𝕜) x‖ₑ).toReal, by
    rintro _ ⟨x, rfl⟩
    rw [← ENNReal.ofReal_le_iff_le_toReal hne, ofReal_norm]
    exact le_iSup (fun y : D ↦ ‖(ψ : D → 𝕜) y‖ₑ) x⟩⟩

private lemma lpSamplingError_count_top_of_linearMap (ι : F →L[𝕜] lp (fun _ : D ↦ 𝕜) ∞) {m : ℕ}
    (x : Fin m → D) (φ : (Fin m → 𝕜) →ₗ[𝕜] lp (fun _ : D ↦ 𝕜) ∞) :
    let _ : MeasurableSpace D := ⊤
    PaperLib.Approximation.lpSamplingError
      ((fun f : F ↦ (ι f : D → 𝕜)) '' _root_.Metric.closedBall 0 1) ⊤
      (MeasureTheory.Measure.count : MeasureTheory.Measure D) x
      (fun i ↦ lpInftyToLpCount (φ (Pi.single i 1))) =
      ⨆ f ∈ _root_.Metric.closedBall (0 : F) 1, ‖ι f - φ (fun i ↦ ι f (x i))‖ₑ := by
  dsimp only
  let _ : MeasurableSpace D := ⊤
  classical
  rw [PaperLib.Approximation.lpSamplingError, iSup_image]
  refine iSup_congr fun f ↦ iSup_congr fun _ ↦ ?_
  rw [eLpNorm_count_top, lp_infty_eNorm_eq_iSup]
  refine iSup_congr fun t ↦ ?_
  have hvec : (fun i : Fin m ↦ ι f (x i)) = ∑ i : Fin m, ι f (x i) • Pi.single i (1 : 𝕜) := by
    ext j; simp [Finset.sum_apply, Pi.single_apply]
  have hφ : φ (fun i : Fin m ↦ ι f (x i)) =
      ∑ i : Fin m, ι f (x i) • φ (Pi.single i (1 : 𝕜)) := by
    conv_lhs => rw [hvec]
    simp [map_sum, map_smul]
  have hval : (φ (fun i ↦ ι f (x i))) t =
      ∑ i : Fin m, ι f (x i) * (lpInftyToLpCount (φ (Pi.single i 1)) : D → 𝕜) t := by
    rw [hφ, FunLike.coe_sum, Finset.sum_apply]
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    rw [FunLike.coe_smul, Pi.smul_apply, smul_eq_mul, coeFn_lpInftyToLpCount]
  rw [FunLike.coe_sub, Pi.sub_apply, hval]

private lemma lpSamplingError_count_top_eq_linearMap (ι : F →L[𝕜] lp (fun _ : D ↦ 𝕜) ∞) {m : ℕ}
    (x : Fin m → D)
    (ψ : Fin m → (letI : MeasurableSpace D := ⊤;
      MeasureTheory.Lp 𝕜 ⊤ (MeasureTheory.Measure.count : MeasureTheory.Measure D))) :
    let _ : MeasurableSpace D := ⊤
    let φ : (Fin m → 𝕜) →ₗ[𝕜] lp (fun _ : D ↦ 𝕜) ∞ :=
      { toFun := fun y ↦ ∑ i : Fin m, y i • lpCountToLpInfty (ψ i)
        map_add' := fun y z ↦ by simp [add_smul, Finset.sum_add_distrib]
        map_smul' := fun c y ↦ by simp [Finset.smul_sum, smul_smul] }
    PaperLib.Approximation.lpSamplingError
      ((fun f : F ↦ (ι f : D → 𝕜)) '' _root_.Metric.closedBall 0 1) ⊤
      (MeasureTheory.Measure.count : MeasureTheory.Measure D) x ψ =
      ⨆ f ∈ _root_.Metric.closedBall (0 : F) 1, ‖ι f - φ (fun i ↦ ι f (x i))‖ₑ := by
  dsimp only
  let _ : MeasurableSpace D := ⊤
  rw [PaperLib.Approximation.lpSamplingError, iSup_image]
  refine iSup_congr fun f ↦ iSup_congr fun _ ↦ ?_
  rw [eLpNorm_count_top, lp_infty_eNorm_eq_iSup]
  refine iSup_congr fun t ↦ ?_
  have hval : (∑ i : Fin m, ι f (x i) • lpCountToLpInfty (ψ i)) t =
      ∑ i : Fin m, ι f (x i) * (ψ i : D → 𝕜) t := by
    rw [FunLike.coe_sum, Finset.sum_apply]
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    rw [FunLike.coe_smul, Pi.smul_apply, smul_eq_mul]; rfl
  rw [FunLike.coe_sub, Pi.sub_apply]
  change ‖ι f t - ∑ i, ι f (x i) * (ψ i : D → 𝕜) t‖ₑ =
    ‖ι f t - (∑ i, ι f (x i) • lpCountToLpInfty (ψ i)) t‖ₑ
  rw [hval]

/-- The linear sampling $m$-width $g_m^{\mathrm{lin}}$ of a bounded linear embedding
`ι : F →L[𝕜] lp (fun _ : D ↦ 𝕜) ∞`: factored onto the canonical $L_\infty(\mu_{\mathrm{count}})$
extended linear sampling number `PaperLib.Approximation.eLpLinearSamplingNumber` over the closed
unit ball `Metric.closedBall (0 : F) 1`. -/
@[expose] noncomputable def linearSamplingWidth (ι : F →L[𝕜] lp (fun _ : D ↦ 𝕜) ∞) (m : ℕ) : ℝ :=
  letI : MeasurableSpace D := ⊤
  (PaperLib.Approximation.eLpLinearSamplingNumber m
    ((fun f : F ↦ (ι f : D → 𝕜)) '' _root_.Metric.closedBall 0 1) ⊤
    (MeasureTheory.Measure.count : MeasureTheory.Measure D)).toReal

/-- Canonical carrier bridge: `PaperLib.Metric.linearSamplingWidth ι m` is the real projection of
`PaperLib.Approximation.eLpLinearSamplingNumber` at $p = \infty$ under counting measure. -/
theorem linearSamplingWidth_eq_toReal_eLpLinearSamplingNumber
    (ι : F →L[𝕜] lp (fun _ : D ↦ 𝕜) ∞) (m : ℕ) :
    linearSamplingWidth ι m =
      (letI : MeasurableSpace D := ⊤;
        PaperLib.Approximation.eLpLinearSamplingNumber m
          ((fun f : F ↦ (ι f : D → 𝕜)) '' _root_.Metric.closedBall 0 1) ⊤
          (MeasureTheory.Measure.count : MeasureTheory.Measure D)).toReal :=
  rfl

/-- Over `ℂ`, `PaperLib.Metric.linearSamplingWidth ι m` coincides definitionally with
`PaperLib.Approximation.normedLinearSamplingNumber` at $p = \infty$ under counting measure. -/
theorem linearSamplingWidth_complex_eq_normedLinearSamplingNumber
    {F : Type*} [NormedAddCommGroup F] [NormedSpace ℂ F]
    (ι : F →L[ℂ] lp (fun _ : D ↦ ℂ) ∞) (m : ℕ) :
    linearSamplingWidth ι m =
      (letI : MeasurableSpace D := ⊤;
        PaperLib.Approximation.normedLinearSamplingNumber m
          (fun f : F ↦ (ι f : D → ℂ)) ⊤
          (MeasureTheory.Measure.count : MeasureTheory.Measure D)) :=
  rfl

/-- For every choice of sample nodes `x : Fin m → D` and linear reconstruction map
`φ : (Fin m → 𝕜) →ₗ[𝕜] lp (fun _ : D ↦ 𝕜) ∞`, the linear sampling error is bounded above on the
closed unit ball of `F`. -/
theorem bddAbove_linearSamplingError (ι : F →L[𝕜] lp (fun _ : D ↦ 𝕜) ∞) {m : ℕ}
    (x : Fin m → D) (φ : (Fin m → 𝕜) →ₗ[𝕜] lp (fun _ : D ↦ 𝕜) ∞) :
    BddAbove ((fun f : F ↦ ‖ι f - φ (fun i ↦ ι f (x i))‖) '' _root_.Metric.closedBall 0 1) := by
  let φc : (Fin m → 𝕜) →L[𝕜] lp (fun _ : D ↦ 𝕜) ∞ :=
    { toLinearMap := φ, cont := LinearMap.continuous_of_finiteDimensional φ }
  exact bddAbove_clm_closedBall (ι - φc ∘L sampleEvalCLM ι x)

private lemma bddBelow_linearSamplingWidthSet (ι : F →L[𝕜] lp (fun _ : D ↦ 𝕜) ∞) (m : ℕ) :
    BddBelow { r : ℝ | ∃ (x : Fin m → D) (φ : (Fin m → 𝕜) →ₗ[𝕜] lp (fun _ : D ↦ 𝕜) ∞),
      BddAbove ((fun f : F ↦ ‖ι f - φ (fun i ↦ ι f (x i))‖) '' _root_.Metric.closedBall 0 1) ∧
      sSup ((fun f : F ↦ ‖ι f - φ (fun i ↦ ι f (x i))‖) '' _root_.Metric.closedBall 0 1) = r } :=
  ⟨0, by
    rintro _ ⟨_, _, -, rfl⟩
    exact Real.sSup_nonneg <| by rintro _ ⟨_, -, rfl⟩; exact norm_nonneg _⟩

/-- The linear sampling $m$-width is always nonnegative. -/
theorem linearSamplingWidth_nonneg (ι : F →L[𝕜] lp (fun _ : D ↦ 𝕜) ∞) (m : ℕ) :
    0 ≤ linearSamplingWidth ι m :=
  ENNReal.toReal_nonneg

/-- Every admissible sampling scheme `(x, φ)` bounds `PaperLib.Metric.linearSamplingWidth ι m` from
above. -/
theorem linearSamplingWidth_le (ι : F →L[𝕜] lp (fun _ : D ↦ 𝕜) ∞) {m : ℕ} (x : Fin m → D)
    (φ : (Fin m → 𝕜) →ₗ[𝕜] lp (fun _ : D ↦ 𝕜) ∞) :
    linearSamplingWidth ι m ≤
      sSup ((fun f : F ↦ ‖ι f - φ (fun i ↦ ι f (x i))‖) '' _root_.Metric.closedBall 0 1) := by
  let _ : MeasurableSpace D := ⊤
  have hle : PaperLib.Approximation.eLpLinearSamplingNumber m
      ((fun f : F ↦ (ι f : D → 𝕜)) '' _root_.Metric.closedBall 0 1) ⊤
      (MeasureTheory.Measure.count : MeasureTheory.Measure D) ≤
      ENNReal.ofReal
        (sSup ((fun f : F ↦ ‖ι f - φ (fun i ↦ ι f (x i))‖) '' _root_.Metric.closedBall 0 1)) := by
    refine (PaperLib.Approximation.eLpLinearSamplingNumber_le_lpSamplingError x
      (fun i ↦ lpInftyToLpCount (φ (Pi.single i 1)))).trans_eq ?_
    rw [lpSamplingError_count_top_of_linearMap ι x φ,
      biSup_eNorm_closedBall_eq_ofReal_sSup _ (bddAbove_linearSamplingError ι x φ)]
  exact ENNReal.toReal_le_of_le_ofReal
    (Real.sSup_nonneg <| by rintro _ ⟨_, -, rfl⟩; exact norm_nonneg _) hle

/-- If a linear sampling scheme `(x, φ)` achieves error at most `r` on the unit ball, then
`PaperLib.Metric.linearSamplingWidth ι m ≤ r`. -/
theorem linearSamplingWidth_le_of_forall_le (ι : F →L[𝕜] lp (fun _ : D ↦ 𝕜) ∞) {m : ℕ}
    (x : Fin m → D) (φ : (Fin m → 𝕜) →ₗ[𝕜] lp (fun _ : D ↦ 𝕜) ∞) {r : ℝ}
    (h : ∀ f ∈ _root_.Metric.closedBall (0 : F) 1, ‖ι f - φ (fun i ↦ ι f (x i))‖ ≤ r) :
    linearSamplingWidth ι m ≤ r := by
  have hr : 0 ≤ r := (norm_nonneg _).trans (h 0 (_root_.Metric.mem_closedBall_self zero_le_one))
  refine (linearSamplingWidth_le ι x φ).trans (Real.sSup_le ?_ hr)
  rintro _ ⟨f, hf, rfl⟩; exact h f hf

/-- When the domain `D` is empty, `lp (fun _ : D ↦ 𝕜) ∞` is trivial and
`PaperLib.Metric.linearSamplingWidth ι m = 0`. -/
@[simp, grind =]
theorem linearSamplingWidth_eq_zero_of_isEmpty [IsEmpty D]
    (ι : F →L[𝕜] lp (fun _ : D ↦ 𝕜) ∞) (m : ℕ) : linearSamplingWidth ι m = 0 := by
  cases m with
  | zero =>
    refine le_antisymm ?_ (linearSamplingWidth_nonneg ι 0)
    exact linearSamplingWidth_le_of_forall_le ι Fin.elim0 0 fun f _ ↦ by
      simp [Subsingleton.elim (ι f) 0]
  | succ m =>
    let _ : MeasurableSpace D := ⊤
    have hempty : IsEmpty (Fin (m + 1) → D) := ⟨fun x ↦ isEmptyElim (x 0)⟩
    change (PaperLib.Approximation.eLpLinearSamplingNumber (m + 1)
      ((fun f : F ↦ (ι f : D → 𝕜)) '' _root_.Metric.closedBall 0 1) ⊤
      (MeasureTheory.Measure.count : MeasureTheory.Measure D)).toReal = 0
    rw [PaperLib.Approximation.eLpLinearSamplingNumber, iInf_of_empty]
    simp

/-- Definitional formula for `PaperLib.Metric.linearSamplingWidth`. -/
theorem linearSamplingWidth_def (ι : F →L[𝕜] lp (fun _ : D ↦ 𝕜) ∞) (m : ℕ) :
    linearSamplingWidth ι m =
      sInf { r : ℝ | ∃ (x : Fin m → D) (φ : (Fin m → 𝕜) →ₗ[𝕜] lp (fun _ : D ↦ 𝕜) ∞),
        BddAbove
          ((fun f : F ↦ ‖ι f - φ (fun i ↦ ι f (x i))‖) '' _root_.Metric.closedBall 0 1) ∧
        sSup ((fun f : F ↦ ‖ι f - φ (fun i ↦ ι f (x i))‖) '' _root_.Metric.closedBall 0 1) =
          r } := by
  rcases isEmpty_or_nonempty D with hD | hD
  · rw [linearSamplingWidth_eq_zero_of_isEmpty]
    cases m with
    | zero =>
      have h0 : (0 : ℝ) ∈ { r : ℝ | ∃ (x : Fin 0 → D)
          (φ : (Fin 0 → 𝕜) →ₗ[𝕜] lp (fun _ : D ↦ 𝕜) ∞),
          BddAbove ((fun f : F ↦ ‖ι f - φ (fun i ↦ ι f (x i))‖) '' _root_.Metric.closedBall 0 1) ∧
          sSup ((fun f : F ↦ ‖ι f - φ (fun i ↦ ι f (x i))‖) '' _root_.Metric.closedBall 0 1) =
            r } :=
        ⟨Fin.elim0, 0, bddAbove_linearSamplingError ι Fin.elim0 0, by
          refine le_antisymm (Real.sSup_le ?_ le_rfl)
            (Real.sSup_nonneg <| by rintro _ ⟨_, -, rfl⟩; exact norm_nonneg _)
          rintro _ ⟨f, -, rfl⟩; simp [Subsingleton.elim (ι f) 0]⟩
      refine (le_antisymm (csInf_le (bddBelow_linearSamplingWidthSet ι 0) h0)
        (Real.sInf_nonneg <| by
          rintro _ ⟨_, _, -, rfl⟩
          exact Real.sSup_nonneg <| by rintro _ ⟨_, -, rfl⟩; exact norm_nonneg _)).symm
    | succ m =>
      have hempty : { r : ℝ | ∃ (x : Fin (m + 1) → D)
          (φ : (Fin (m + 1) → 𝕜) →ₗ[𝕜] lp (fun _ : D ↦ 𝕜) ∞),
          BddAbove ((fun f : F ↦ ‖ι f - φ (fun i ↦ ι f (x i))‖) '' _root_.Metric.closedBall 0 1) ∧
          sSup ((fun f : F ↦ ‖ι f - φ (fun i ↦ ι f (x i))‖) '' _root_.Metric.closedBall 0 1) =
            r } = ∅ := by
        ext r
        simp only [Set.mem_ofPred_eq, Set.mem_empty_iff_false, iff_false, not_exists]
        exact fun x ↦ isEmptyElim (x 0)
      rw [hempty, Real.sInf_empty]
  · let _ : MeasurableSpace D := ⊤
    let S := { r : ℝ | ∃ (x : Fin m → D) (φ : (Fin m → 𝕜) →ₗ[𝕜] lp (fun _ : D ↦ 𝕜) ∞),
      BddAbove ((fun f : F ↦ ‖ι f - φ (fun i ↦ ι f (x i))‖) '' _root_.Metric.closedBall 0 1) ∧
      sSup ((fun f : F ↦ ‖ι f - φ (fun i ↦ ι f (x i))‖) '' _root_.Metric.closedBall 0 1) = r }
    have hne : S.Nonempty :=
      let x : Fin m → D := fun _ ↦ Classical.arbitrary D
      ⟨_, x, 0, bddAbove_linearSamplingError ι x 0, rfl⟩
    refine le_antisymm ?_ ?_
    · rw [le_csInf_iff (bddBelow_linearSamplingWidthSet ι m) hne]
      rintro _ ⟨x, φ, -, rfl⟩
      exact linearSamplingWidth_le ι x φ
    · have hne_top : PaperLib.Approximation.eLpLinearSamplingNumber m
          ((fun f : F ↦ (ι f : D → 𝕜)) '' _root_.Metric.closedBall 0 1) ⊤
          (MeasureTheory.Measure.count : MeasureTheory.Measure D) ≠ ⊤ := by
        let x : Fin m → D := fun _ ↦ Classical.arbitrary D
        have hle := PaperLib.Approximation.eLpLinearSamplingNumber_le_lpSamplingError
          (F := ((fun f : F ↦ (ι f : D → 𝕜)) '' _root_.Metric.closedBall 0 1)) (p := ⊤)
          (μ := (MeasureTheory.Measure.count : MeasureTheory.Measure D)) x
          (fun _ ↦ lpInftyToLpCount (0 : lp (fun _ : D ↦ 𝕜) ∞))
        have heq := lpSamplingError_count_top_of_linearMap ι x 0
        rw [biSup_eNorm_closedBall_eq_ofReal_sSup _ (bddAbove_linearSamplingError ι x 0)] at heq
        exact ne_top_of_le_ne_top ENNReal.ofReal_ne_top (hle.trans_eq (by simpa using heq))
      rw [linearSamplingWidth, ← ENNReal.ofReal_le_iff_le_toReal hne_top]
      refine (PaperLib.Approximation.le_eLpLinearSamplingNumber_iff m _ ⊤ _).mpr fun x ψ ↦ ?_
      let φ : (Fin m → 𝕜) →ₗ[𝕜] lp (fun _ : D ↦ 𝕜) ∞ :=
        { toFun := fun y ↦ ∑ i : Fin m, y i • lpCountToLpInfty (ψ i)
          map_add' := fun y z ↦ by simp [add_smul, Finset.sum_add_distrib]
          map_smul' := fun c y ↦ by simp [Finset.smul_sum, smul_smul] }
      have heq := lpSamplingError_count_top_eq_linearMap ι x ψ
      change PaperLib.Approximation.lpSamplingError _ ⊤
        (MeasureTheory.Measure.count : MeasureTheory.Measure D) x ψ =
        ⨆ f ∈ _root_.Metric.closedBall (0 : F) 1, ‖ι f - φ (fun i ↦ ι f (x i))‖ₑ at heq
      rw [heq, biSup_eNorm_closedBall_eq_ofReal_sSup _ (bddAbove_linearSamplingError ι x φ)]
      exact ENNReal.ofReal_le_ofReal
        (csInf_le (bddBelow_linearSamplingWidthSet ι m)
          ⟨x, φ, bddAbove_linearSamplingError ι x φ, rfl⟩)

/-- Lower-bound characterization of `PaperLib.Metric.linearSamplingWidth ι m` when `D` is
nonempty. -/
theorem le_linearSamplingWidth_iff [Nonempty D] (ι : F →L[𝕜] lp (fun _ : D ↦ 𝕜) ∞) (m : ℕ)
    {r : ℝ} :
    r ≤ linearSamplingWidth ι m ↔
      ∀ (x : Fin m → D) (φ : (Fin m → 𝕜) →ₗ[𝕜] lp (fun _ : D ↦ 𝕜) ∞),
        r ≤ sSup ((fun f : F ↦ ‖ι f - φ (fun i ↦ ι f (x i))‖) '' _root_.Metric.closedBall 0 1) := by
  have hne : { r : ℝ | ∃ (x : Fin m → D) (φ : (Fin m → 𝕜) →ₗ[𝕜] lp (fun _ : D ↦ 𝕜) ∞),
      BddAbove ((fun f : F ↦ ‖ι f - φ (fun i ↦ ι f (x i))‖) '' _root_.Metric.closedBall 0 1) ∧
      sSup ((fun f : F ↦ ‖ι f - φ (fun i ↦ ι f (x i))‖) '' _root_.Metric.closedBall 0 1) =
        r }.Nonempty :=
    let x : Fin m → D := fun _ ↦ Classical.arbitrary D
    ⟨_, x, 0, bddAbove_linearSamplingError ι x 0, rfl⟩
  rw [linearSamplingWidth_def, le_csInf_iff (bddBelow_linearSamplingWidthSet ι m) hne]
  exact ⟨fun h x φ ↦ h _ ⟨x, φ, bddAbove_linearSamplingError ι x φ, rfl⟩,
    by rintro h _ ⟨x, φ, -, rfl⟩; exact h x φ⟩

/-- Linear sampling width is antitone (nonincreasing) in the number of samples `m`. -/
theorem linearSamplingWidth_antitone (ι : F →L[𝕜] lp (fun _ : D ↦ 𝕜) ∞) :
    Antitone (linearSamplingWidth ι) := by
  intro m n hmn
  rcases isEmpty_or_nonempty D with hD | hD
  · simp
  let _ : MeasurableSpace D := ⊤
  have hne : PaperLib.Approximation.eLpLinearSamplingNumber m
      ((fun f : F ↦ (ι f : D → 𝕜)) '' _root_.Metric.closedBall 0 1) ⊤
      (MeasureTheory.Measure.count : MeasureTheory.Measure D) ≠ ⊤ := by
    let x : Fin m → D := fun _ ↦ Classical.arbitrary D
    have hle := PaperLib.Approximation.eLpLinearSamplingNumber_le_lpSamplingError
      (F := ((fun f : F ↦ (ι f : D → 𝕜)) '' _root_.Metric.closedBall 0 1)) (p := ⊤)
      (μ := (MeasureTheory.Measure.count : MeasureTheory.Measure D)) x
      (fun _ ↦ lpInftyToLpCount (0 : lp (fun _ : D ↦ 𝕜) ∞))
    have heq := lpSamplingError_count_top_of_linearMap ι x 0
    rw [biSup_eNorm_closedBall_eq_ofReal_sSup _ (bddAbove_linearSamplingError ι x 0)] at heq
    exact ne_top_of_le_ne_top ENNReal.ofReal_ne_top (hle.trans_eq (by simpa using heq))
  exact ENNReal.toReal_mono hne (PaperLib.Approximation.eLpLinearSamplingNumber_anti hmn _ ⊤ _)

/-- Linear sampling width is bounded above by the operator norm `‖ι‖`. -/
theorem linearSamplingWidth_le_norm (ι : F →L[𝕜] lp (fun _ : D ↦ 𝕜) ∞) (m : ℕ) :
    linearSamplingWidth ι m ≤ ‖ι‖ := by
  rcases isEmpty_or_nonempty D with hD | hD
  · simp [norm_nonneg]
  refine (linearSamplingWidth_le ι (fun _ ↦ Classical.arbitrary D) 0).trans_eq ?_
  simpa using ι.sSup_unitClosedBall_eq_norm

/-- The $0$-sample linear sampling width equals the operator norm `‖ι‖`. -/
@[simp, grind =]
theorem linearSamplingWidth_zero (ι : F →L[𝕜] lp (fun _ : D ↦ 𝕜) ∞) :
    linearSamplingWidth ι 0 = ‖ι‖ := by
  let _ : MeasurableSpace D := ⊤
  rw [linearSamplingWidth, PaperLib.Approximation.eLpLinearSamplingNumber_zero, iSup_image]
  have heq : (⨆ f ∈ _root_.Metric.closedBall (0 : F) 1,
      MeasureTheory.eLpNorm (ι f : D → 𝕜) ⊤
        (MeasureTheory.Measure.count : MeasureTheory.Measure D)) =
      ENNReal.ofReal ‖ι‖ := by
    simp_rw [eLpNorm_count_top, ← lp_infty_eNorm_eq_iSup]
    rw [biSup_eNorm_closedBall_eq_ofReal_sSup (fun f ↦ ι f) (bddAbove_clm_closedBall ι),
      ι.sSup_unitClosedBall_eq_norm]
  rw [heq, ENNReal.toReal_ofReal (norm_nonneg _)]

end LinearSampling

section GeneralOperators

variable {E F : Type*} [NormedAddCommGroup E] [NormedSpace 𝕜 E]
  [NormedAddCommGroup F] [NormedSpace 𝕜 F]

/-- The $n$-th Gelfand width $c_n$ of a bounded linear map `ι : F →L[𝕜] E`: factored onto the
canonical extended operator Gelfand width `PaperLib.Approximation.eOperatorGelfandWidth`. -/
@[expose] noncomputable def gelfandWidth (ι : F →L[𝕜] E) (n : ℕ) : ℝ :=
  (PaperLib.Approximation.eOperatorGelfandWidth ι n).toReal

/-- Canonical carrier bridge: `PaperLib.Metric.gelfandWidth ι n` is the real projection of
`PaperLib.Approximation.eOperatorGelfandWidth ι n`. -/
theorem gelfandWidth_eq_toReal_eOperatorGelfandWidth (ι : F →L[𝕜] E) (n : ℕ) :
    gelfandWidth ι n = (PaperLib.Approximation.eOperatorGelfandWidth ι n).toReal :=
  rfl

/-- Definitional formula for `PaperLib.Metric.gelfandWidth`. -/
theorem gelfandWidth_def (ι : F →L[𝕜] E) (n : ℕ) :
    gelfandWidth ι n =
      sInf { r : ℝ | ∃ (N : F →L[𝕜] (Fin n → 𝕜)) (φ : (Fin n → 𝕜) → E),
        BddAbove ((fun f : F ↦ ‖ι f - φ (N f)‖) '' _root_.Metric.closedBall 0 1) ∧
        sSup ((fun f : F ↦ ‖ι f - φ (N f)‖) '' _root_.Metric.closedBall 0 1) = r } :=
  PaperLib.Approximation.eOperatorGelfandWidth_toReal_eq_sInf ι n

/-- The Gelfand $n$-width is always nonnegative. -/
theorem gelfandWidth_nonneg (ι : F →L[𝕜] E) (n : ℕ) : 0 ≤ gelfandWidth ι n :=
  ENNReal.toReal_nonneg

/-- Any bounded-error information-recovery pair `(N, φ)` bounds `PaperLib.Metric.gelfandWidth ι n`
from above. -/
theorem gelfandWidth_le (ι : F →L[𝕜] E) {n : ℕ}
    (N : F →L[𝕜] (Fin n → 𝕜)) (φ : (Fin n → 𝕜) → E)
    (hbdd : BddAbove ((fun f : F ↦ ‖ι f - φ (N f)‖) '' _root_.Metric.closedBall 0 1)) :
    gelfandWidth ι n ≤ sSup ((fun f : F ↦ ‖ι f - φ (N f)‖) '' _root_.Metric.closedBall 0 1) := by
  refine ENNReal.toReal_le_of_le_ofReal
    (Real.sSup_nonneg <| by rintro _ ⟨_, -, rfl⟩; exact norm_nonneg _) ?_
  rw [← biSup_eNorm_closedBall_eq_ofReal_sSup (fun f ↦ ι f - φ (N f)) hbdd]
  exact PaperLib.Approximation.eOperatorGelfandWidth_le ι N φ

/-- If `(N, φ)` achieves error at most `r` on the closed unit ball of `F`, then
`PaperLib.Metric.gelfandWidth ι n ≤ r`. -/
theorem gelfandWidth_le_of_forall_le (ι : F →L[𝕜] E) {n : ℕ}
    (N : F →L[𝕜] (Fin n → 𝕜)) (φ : (Fin n → 𝕜) → E) {r : ℝ}
    (h : ∀ f ∈ _root_.Metric.closedBall (0 : F) 1, ‖ι f - φ (N f)‖ ≤ r) :
    gelfandWidth ι n ≤ r := by
  have hr : 0 ≤ r := (norm_nonneg _).trans (h 0 (_root_.Metric.mem_closedBall_self zero_le_one))
  exact (gelfandWidth_le ι N φ ⟨r, by rintro _ ⟨f, hf, rfl⟩; exact h f hf⟩).trans
    (Real.sSup_le (by rintro _ ⟨f, hf, rfl⟩; exact h f hf) hr)

/-- Lower-bound characterization of `PaperLib.Metric.gelfandWidth ι n`. -/
theorem le_gelfandWidth_iff (ι : F →L[𝕜] E) (n : ℕ) {r : ℝ} :
    r ≤ gelfandWidth ι n ↔
      ∀ (N : F →L[𝕜] (Fin n → 𝕜)) (φ : (Fin n → 𝕜) → E),
        BddAbove ((fun f : F ↦ ‖ι f - φ (N f)‖) '' _root_.Metric.closedBall 0 1) →
          r ≤ sSup ((fun f : F ↦ ‖ι f - φ (N f)‖) '' _root_.Metric.closedBall 0 1) := by
  have hbddB : BddBelow { r : ℝ | ∃ (N : F →L[𝕜] (Fin n → 𝕜)) (φ : (Fin n → 𝕜) → E),
      BddAbove ((fun f : F ↦ ‖ι f - φ (N f)‖) '' _root_.Metric.closedBall 0 1) ∧
      sSup ((fun f : F ↦ ‖ι f - φ (N f)‖) '' _root_.Metric.closedBall 0 1) = r } :=
    ⟨0, by rintro _ ⟨_, _, -, rfl⟩
           exact Real.sSup_nonneg <| by rintro _ ⟨_, -, rfl⟩; exact norm_nonneg _⟩
  have hne : { r : ℝ | ∃ (N : F →L[𝕜] (Fin n → 𝕜)) (φ : (Fin n → 𝕜) → E),
      BddAbove ((fun f : F ↦ ‖ι f - φ (N f)‖) '' _root_.Metric.closedBall 0 1) ∧
      sSup ((fun f : F ↦ ‖ι f - φ (N f)‖) '' _root_.Metric.closedBall 0 1) = r }.Nonempty :=
    ⟨‖ι‖, 0, 0, by simpa using bddAbove_clm_closedBall ι, by
      simpa using ι.sSup_unitClosedBall_eq_norm⟩
  rw [gelfandWidth_def, le_csInf_iff hbddB hne]
  exact ⟨fun h N φ hbdd ↦ h _ ⟨N, φ, hbdd, rfl⟩, by rintro h _ ⟨N, φ, hbdd, rfl⟩; exact h N φ hbdd⟩

/-- Gelfand width is antitone (nonincreasing) in `n`. -/
theorem gelfandWidth_antitone (ι : F →L[𝕜] E) : Antitone (gelfandWidth ι) := fun _ _ hmn ↦
  ENNReal.toReal_mono (PaperLib.Approximation.eOperatorGelfandWidth_ne_top ι _)
    (PaperLib.Approximation.eOperatorGelfandWidth_antitone ι hmn)

/-- Gelfand width is bounded above by the operator norm `‖ι‖`. -/
theorem gelfandWidth_le_norm (ι : F →L[𝕜] E) (n : ℕ) :
    gelfandWidth ι n ≤ ‖ι‖ :=
  (ENNReal.toReal_mono eNorm_ne_top
    (PaperLib.Approximation.eOperatorGelfandWidth_le_eNorm ι n)).trans_eq (by simp)

/-- Gelfand $m$-width never exceeds linear sampling $m$-width. -/
theorem gelfandWidth_le_linearSamplingWidth {D : Type*}
    (ι : F →L[𝕜] lp (fun _ : D ↦ 𝕜) ∞) (m : ℕ) :
    gelfandWidth ι m ≤ linearSamplingWidth ι m := by
  rcases isEmpty_or_nonempty D with hD | hD
  · have hι : ι = 0 := ContinuousLinearMap.ext fun f ↦ Subsingleton.elim _ _
    have h0 : gelfandWidth ι m ≤ 0 := by simpa [hι] using gelfandWidth_le_norm ι m
    rwa [linearSamplingWidth_eq_zero_of_isEmpty]
  exact (le_linearSamplingWidth_iff ι m).mpr fun x φ ↦
    gelfandWidth_le ι (sampleEvalCLM ι x) φ (bddAbove_linearSamplingError ι x φ)

/-- Real `sInf`-of-unit-ball-`sSup` formula for the $n$-th approximation number
`(ι.singularValue n : ℝ)`. -/
theorem coe_singularValue_eq_sInf (ι : F →L[𝕜] E) (n : ℕ) :
    (ι.singularValue n : ℝ) =
      sInf { r : ℝ | ∃ T : F →L[𝕜] E, T.rank ≤ n ∧
        BddAbove ((fun f : F ↦ ‖ι f - T f‖) '' _root_.Metric.closedBall 0 1) ∧
        sSup ((fun f : F ↦ ‖ι f - T f‖) '' _root_.Metric.closedBall 0 1) = r } := by
  have hbddB : BddBelow { r : ℝ | ∃ T : F →L[𝕜] E, T.rank ≤ n ∧
      BddAbove ((fun f : F ↦ ‖ι f - T f‖) '' _root_.Metric.closedBall 0 1) ∧
      sSup ((fun f : F ↦ ‖ι f - T f‖) '' _root_.Metric.closedBall 0 1) = r } :=
    ⟨0, by rintro _ ⟨_, -, -, rfl⟩
           exact Real.sSup_nonneg <| by rintro _ ⟨_, -, rfl⟩; exact norm_nonneg _⟩
  have hne : { r : ℝ | ∃ T : F →L[𝕜] E, T.rank ≤ n ∧
      BddAbove ((fun f : F ↦ ‖ι f - T f‖) '' _root_.Metric.closedBall 0 1) ∧
      sSup ((fun f : F ↦ ‖ι f - T f‖) '' _root_.Metric.closedBall 0 1) = r }.Nonempty :=
    ⟨‖ι‖, 0, by simp, by simpa using bddAbove_clm_closedBall ι, by
      simpa using ι.sSup_unitClosedBall_eq_norm⟩
  refine le_antisymm ?_ ?_
  · rw [le_csInf_iff hbddB hne]
    rintro _ ⟨T, hT, -, rfl⟩
    have heq : (fun f : F ↦ ‖ι f - T f‖) = fun f : F ↦ ‖(ι - T) f‖ := rfl
    rw [heq, (ι - T).sSup_unitClosedBall_eq_norm]
    exact_mod_cast ι.singularValue_le_nnnorm_sub hT
  · set s : ℝ := sInf { r : ℝ | ∃ T : F →L[𝕜] E, T.rank ≤ n ∧
      BddAbove ((fun f : F ↦ ‖ι f - T f‖) '' _root_.Metric.closedBall 0 1) ∧
      sSup ((fun f : F ↦ ‖ι f - T f‖) '' _root_.Metric.closedBall 0 1) = r }
    have hs : 0 ≤ s := Real.sInf_nonneg <| by
      rintro _ ⟨_, -, -, rfl⟩
      exact Real.sSup_nonneg <| by rintro _ ⟨_, -, rfl⟩; exact norm_nonneg _
    let c : ℝ≥0 := ⟨s, hs⟩
    change (c : ℝ) ≤ (ι.singularValue n : ℝ)
    rw [NNReal.coe_le_coe, ContinuousLinearMap.le_singularValue_iff]
    intro T hT
    have heq : (fun f : F ↦ ‖ι f - T f‖) = fun f : F ↦ ‖(ι - T) f‖ := rfl
    have hbdd : BddAbove ((fun f : F ↦ ‖ι f - T f‖) '' _root_.Metric.closedBall 0 1) := by
      rw [heq]; exact bddAbove_clm_closedBall (ι - T)
    exact_mod_cast (csInf_le hbddB ⟨T, hT, hbdd, rfl⟩).trans_eq
      (by rw [heq]; exact (ι - T).sSup_unitClosedBall_eq_norm)

/-- Bridge to set linear $n$-width (`Metric.linearWidth`): the $n$-th approximation number of
`ι : F →L[𝕜] E` never exceeds the linear $n$-width of `ι '' closedBall 0 1`. -/
theorem singularValue_le_linearWidth_image_closedBall (ι : F →L[𝕜] E) (n : ℕ) :
    (ι.singularValue n : ℝ) ≤
      _root_.Metric.linearWidth 𝕜 (ι '' _root_.Metric.closedBall 0 1) n := by
  have hB : Bornology.IsBounded (ι '' _root_.Metric.closedBall (0 : F) 1) :=
    ι.lipschitzWith.isBounded_image _root_.Metric.isBounded_closedBall
  refine (_root_.Metric.le_linearWidth_iff hB).mpr fun P hP ↦ ?_
  have hrank : (P ∘L ι).rank ≤ n := (LinearMap.rank_comp_le_left _ _).trans hP
  have hle : (ι.singularValue n : ℝ) ≤ ‖ι - P ∘L ι‖ := by
    exact_mod_cast ι.singularValue_le_nnnorm_sub hrank
  refine hle.trans_eq ?_
  rw [← (ι - P ∘L ι).sSup_unitClosedBall_eq_norm, _root_.Metric.linearOperatorError_def]
  congr 1; ext r
  simp only [Set.mem_image]
  exact ⟨by rintro ⟨f, hf, rfl⟩; exact ⟨ι f, ⟨f, hf, rfl⟩, rfl⟩,
    by rintro ⟨_, ⟨f, hf, rfl⟩, rfl⟩; exact ⟨f, hf, rfl⟩⟩

/-! ### 2. Gelfand Numbers, Gelfand Widths, and Hilbert-Domain Equivalence -/

/-- **General Gelfand fooling lower bound**: for any continuous linear operator `ι : F →L[𝕜] E`,
its operator Gelfand number `(ι.gelfandNumber n : ℝ)` is bounded above by
`PaperLib.Metric.gelfandWidth ι n`. -/
theorem gelfandNumber_le_gelfandWidth (ι : F →L[𝕜] E) (n : ℕ) :
    (ι.gelfandNumber n : ℝ) ≤ gelfandWidth ι n := by
  simpa [gelfandWidth] using
    ENNReal.toReal_mono (PaperLib.Approximation.eOperatorGelfandWidth_ne_top ι n)
      (PaperLib.Approximation.gelfandNumber_le_eOperatorGelfandWidth ι n)

/-- Bridge to set Gelfand $n$-width (`Metric.setGelfandWidth`): whenever `precomp 𝕜 ι` has dense
range, `_root_.Metric.setGelfandWidth 𝕜 (ι '' closedBall 0 1) n ≤ gelfandWidth ι n`. -/
theorem setGelfandWidth_image_closedBall_le_gelfandWidth_of_denseRange {ι : F →L[𝕜] E}
    (hι : DenseRange (ContinuousLinearMap.precomp 𝕜 ι : StrongDual 𝕜 E →L[𝕜] StrongDual 𝕜 F))
    (n : ℕ) :
    _root_.Metric.setGelfandWidth 𝕜 (ι '' _root_.Metric.closedBall 0 1) n ≤ gelfandWidth ι n := by
  rw [_root_.Metric.setGelfandWidth_image_closedBall_eq_gelfandNumber hι n]
  exact gelfandNumber_le_gelfandWidth ι n

/-- The $0$-th Gelfand width equals `‖ι‖`. -/
@[simp, grind =]
theorem gelfandWidth_zero (ι : F →L[𝕜] E) : gelfandWidth ι 0 = ‖ι‖ := by
  simp [gelfandWidth, PaperLib.Approximation.eOperatorGelfandWidth_zero]

/-- Gelfand $n$-width never exceeds the $n$-th approximation number `(ι.singularValue n : ℝ)`. -/
theorem gelfandWidth_le_singularValue (ι : F →L[𝕜] E) (n : ℕ) :
    gelfandWidth ι n ≤ (ι.singularValue n : ℝ) := by
  simpa [gelfandWidth] using
    ENNReal.toReal_mono ENNReal.coe_ne_top
      (PaperLib.Approximation.eOperatorGelfandWidth_le_singularValue ι n)

end GeneralOperators

end Widths

section HilbertWidths

variable {𝕜 E F : Type*} [RCLike 𝕜] [NormedAddCommGroup E] [NormedSpace 𝕜 E]
  [NormedAddCommGroup F] [InnerProductSpace 𝕜 F] [CompleteSpace F]

/-- **Hilbert-domain Gelfand and approximation number equivalence**: when `F` is a complete inner
product space over `ℝ` or `ℂ`, `PaperLib.Metric.gelfandWidth ι n = (ι.singularValue n : ℝ)`. -/
theorem gelfandWidth_eq_singularValue (ι : F →L[𝕜] E) (n : ℕ) :
    gelfandWidth ι n = (ι.singularValue n : ℝ) := by
  simp [gelfandWidth, PaperLib.Approximation.eOperatorGelfandWidth_eq_singularValue]

end HilbertWidths

end Metric

/-! ### 3. Bounded Scalar RKHS Embedding, Kernel Translates, and Width Transference -/

namespace RKHS

section BoundedScalarRKHS

variable {𝕜 H : Type*} [RCLike 𝕜] [NormedAddCommGroup H] [InnerProductSpace 𝕜 H]
  [CompleteSpace H] {D : Type*} [_root_.RKHS 𝕜 H D 𝕜]

/-- The squared norm of the reproducing kernel section `RKHS.kerFun H x 1` equals the real part
of the diagonal kernel value `RKHS.kernel H x x 1`. -/
theorem norm_kerFun_one_sq (x : D) :
    ‖_root_.RKHS.kerFun H x 1‖ ^ 2 = RCLike.re (_root_.RKHS.kernel H x x 1) := by
  have h1 : ‖_root_.RKHS.kerFun H x 1‖ ^ 2 =
      RCLike.re ⟪_root_.RKHS.kerFun H x 1, _root_.RKHS.kerFun H x 1⟫_𝕜 := by
    rw [inner_self_eq_norm_sq]
  rw [h1, ← _root_.RKHS.kernel_inner H x x 1 1]
  simp [RCLike.inner_apply]

/-- The norm of `RKHS.kerFun H x 1` equals `√(RCLike.re (RKHS.kernel H x x 1))`. -/
theorem norm_kerFun_one_eq_sqrt_re (x : D) :
    ‖_root_.RKHS.kerFun H x 1‖ = √(RCLike.re (_root_.RKHS.kernel H x x 1)) := by
  rw [← norm_kerFun_one_sq, Real.sqrt_sq (norm_nonneg _)]

/-- Pointwise reproducing evaluation bound `‖f x‖ ≤ ‖RKHS.kerFun H x 1‖ * ‖f‖`. -/
theorem norm_apply_le_norm_kerFun_one (f : H) (x : D) :
    ‖f x‖ ≤ ‖_root_.RKHS.kerFun H x 1‖ * ‖f‖ := by
  have hfx : f x = ⟪_root_.RKHS.kerFun H x 1, f⟫_𝕜 := by
    rw [_root_.RKHS.kerFun_inner]; simp [RCLike.inner_apply]
  rw [hfx]; exact norm_inner_le_norm _ _

omit [CompleteSpace H] [_root_.RKHS 𝕜 H D 𝕜] in
private lemma unit_rescaled_norm_eval (w : H) (hw : w ≠ 0) :
    ‖((‖w‖⁻¹ : ℝ) : 𝕜) • w‖ = 1 ∧ ⟪w, ((‖w‖⁻¹ : ℝ) : 𝕜) • w⟫_𝕜 = ((‖w‖ : ℝ) : 𝕜) := by
  have hwpos : 0 < ‖w‖ := norm_pos_iff.mpr hw
  refine ⟨?_, ?_⟩
  · rw [norm_smul, RCLike.norm_ofReal, abs_of_nonneg (inv_nonneg.mpr hwpos.le),
      inv_mul_cancel₀ hwpos.ne']
  · rw [inner_smul_right, inner_self_eq_norm_sq_to_K, sq, ← mul_assoc, ← RCLike.ofReal_mul,
      inv_mul_cancel₀ hwpos.ne', RCLike.ofReal_one, one_mul]

private lemma orthogonal_projection_unit_witness (V : Submodule 𝕜 H) [V.HasOrthogonalProjection]
    (z : D) (hw : Vᗮ.starProjection (_root_.RKHS.kerFun H z 1) ≠ 0) :
    let w : H := Vᗮ.starProjection (_root_.RKHS.kerFun H z 1)
    let f : H := ((‖w‖⁻¹ : ℝ) : 𝕜) • w
    f ∈ Vᗮ ∧ ‖f‖ = 1 ∧ ‖f z‖ = ‖w‖ := by
  set w : H := Vᗮ.starProjection (_root_.RKHS.kerFun H z 1)
  let f : H := ((‖w‖⁻¹ : ℝ) : 𝕜) • w
  have hfV : f ∈ Vᗮ := Vᗮ.smul_mem _ (Submodule.starProjection_apply_mem Vᗮ _)
  obtain ⟨hf_norm, hwf⟩ := unit_rescaled_norm_eval (𝕜 := 𝕜) w hw
  have hfz : ‖f z‖ = ‖w‖ := by
    have h1 : f z = ⟪_root_.RKHS.kerFun H z 1, f⟫_𝕜 := by
      rw [_root_.RKHS.kerFun_inner]; simp [RCLike.inner_apply]
    have h2 : ⟪_root_.RKHS.kerFun H z 1, f⟫_𝕜 = ⟪w, f⟫_𝕜 := by
      dsimp [w]
      conv_lhs =>
        rw [← Vᗮ.starProjection_eq_self_iff.mpr hfV,
          (Submodule.inner_starProjection_left_eq_right Vᗮ _ f).symm]
    rw [h1, h2, hwf, RCLike.norm_ofReal, abs_of_nonneg (norm_nonneg w)]
  exact ⟨hfV, hf_norm, hfz⟩

variable (𝕜 H) in
/-- A scalar reproducing kernel Hilbert space `H` over `D` has a *bounded kernel* if the norms
`‖RKHS.kerFun H x 1‖` of its reproducing kernel sections are uniformly bounded above on `D`. -/
@[expose] def IsBoundedKernel : Prop :=
  BddAbove (Set.range fun x : D ↦ ‖_root_.RKHS.kerFun H x 1‖)

/-- Definitional characterization of `PaperLib.RKHS.IsBoundedKernel`. -/
theorem isBoundedKernel_def :
    IsBoundedKernel 𝕜 H ↔ BddAbove (Set.range fun x : D ↦ ‖_root_.RKHS.kerFun H x 1‖) :=
  Iff.rfl

/-- A scalar RKHS has a bounded kernel if and only if there exists a uniform real bound
`C : ℝ` on `‖RKHS.kerFun H x 1‖`. -/
theorem isBoundedKernel_iff_exists_norm_le :
    IsBoundedKernel 𝕜 H ↔ ∃ C : ℝ, ∀ x : D, ‖_root_.RKHS.kerFun H x 1‖ ≤ C :=
  ⟨fun ⟨C, hC⟩ ↦ ⟨C, fun x ↦ hC ⟨x, rfl⟩⟩,
    fun ⟨C, hC⟩ ↦ ⟨C, by rintro _ ⟨x, rfl⟩; exact hC x⟩⟩

/-- A scalar RKHS has a bounded kernel if and only if `√(RCLike.re (RKHS.kernel H x x 1))` is
bounded above on `D`. -/
theorem isBoundedKernel_iff_bddAbove_sqrt_re :
    IsBoundedKernel 𝕜 H ↔
      BddAbove (Set.range fun x : D ↦ √(RCLike.re (_root_.RKHS.kernel H x x 1))) := by
  simp_rw [isBoundedKernel_def, norm_kerFun_one_eq_sqrt_re]

variable (𝕜 H) in
/-- The canonical continuous linear evaluation embedding `H →L[𝕜] lp (fun _ : D ↦ 𝕜) ∞` of a
bounded scalar RKHS `H`. -/
@[expose] noncomputable def toLpInftyCLM (hK : IsBoundedKernel 𝕜 H) :
    H →L[𝕜] lp (fun _ : D ↦ 𝕜) ∞ :=
  let R : ℝ := max 0 (sSup (Set.range fun x : D ↦ ‖_root_.RKHS.kerFun H x 1‖))
  have hR0 : 0 ≤ R := le_max_left _ _
  have hker : ∀ x : D, ‖_root_.RKHS.kerFun H x 1‖ ≤ R := fun x ↦
    (le_csSup hK ⟨x, rfl⟩).trans (le_max_right _ _)
  LinearMap.mkContinuous
    { toFun := fun f ↦ ⟨fun x ↦ f x, memℓp_infty ⟨R * ‖f‖, by
        rintro _ ⟨x, rfl⟩
        exact (norm_apply_le_norm_kerFun_one f x).trans
          (mul_le_mul_of_nonneg_right (hker x) (norm_nonneg f))⟩⟩
      map_add' := fun f g ↦ lp.ext (funext fun x ↦ by
        change (f + g) x = f x + g x
        simp)
      map_smul' := fun c f ↦ lp.ext (funext fun x ↦ by
        change (c • f) x = c * f x
        simp) }
    R fun f ↦ lp.norm_le_of_forall_le (mul_nonneg hR0 (norm_nonneg f)) fun x ↦
      (norm_apply_le_norm_kerFun_one f x).trans
        (mul_le_mul_of_nonneg_right (hker x) (norm_nonneg f))

/-- Pointwise evaluation of `PaperLib.RKHS.toLpInftyCLM`. -/
@[simp, grind =]
theorem toLpInftyCLM_apply (hK : IsBoundedKernel 𝕜 H) (f : H) (x : D) :
    toLpInftyCLM 𝕜 H hK f x = f x :=
  rfl

/-- The evaluation embedding `PaperLib.RKHS.toLpInftyCLM` is injective. -/
theorem injective_toLpInftyCLM (hK : IsBoundedKernel 𝕜 H) :
    Function.Injective (toLpInftyCLM 𝕜 H hK) := by
  intro f g hfg
  refine _root_.RKHS.ext fun x ↦ ?_
  have hx := congrArg (fun u : lp (fun _ : D ↦ 𝕜) ∞ ↦ u x) hfg
  simpa only [toLpInftyCLM_apply] using hx

/-- Any nonnegative uniform bound on `‖RKHS.kerFun H x 1‖` bounds
`‖PaperLib.RKHS.toLpInftyCLM 𝕜 H hK‖`. -/
theorem norm_toLpInftyCLM_le (hK : IsBoundedKernel 𝕜 H) {C : ℝ} (hC : 0 ≤ C)
    (h : ∀ x : D, ‖_root_.RKHS.kerFun H x 1‖ ≤ C) : ‖toLpInftyCLM 𝕜 H hK‖ ≤ C := by
  refine ContinuousLinearMap.opNorm_le_bound _ hC fun f ↦
    lp.norm_le_of_forall_le (mul_nonneg hC (norm_nonneg f)) fun x ↦ ?_
  rw [toLpInftyCLM_apply]
  exact (norm_apply_le_norm_kerFun_one f x).trans (mul_le_mul_of_nonneg_right (h x) (norm_nonneg f))

/-- The operator norm `‖PaperLib.RKHS.toLpInftyCLM 𝕜 H hK‖` equals the kernel radius
`sSup (Set.range fun x : D ↦ ‖RKHS.kerFun H x 1‖)`. -/
theorem norm_toLpInftyCLM_eq (hK : IsBoundedKernel 𝕜 H) :
    ‖toLpInftyCLM 𝕜 H hK‖ = sSup (Set.range fun x : D ↦ ‖_root_.RKHS.kerFun H x 1‖) := by
  refine le_antisymm ?_ ?_
  · refine norm_toLpInftyCLM_le hK (Real.sSup_nonneg ?_) fun x ↦ le_csSup hK ⟨x, rfl⟩
    rintro _ ⟨x, rfl⟩; exact norm_nonneg _
  · refine Real.sSup_le ?_ (norm_nonneg _)
    rintro _ ⟨x, rfl⟩
    by_cases hx : _root_.RKHS.kerFun H x 1 = 0
    · simp [hx]
    let f : H := ((‖_root_.RKHS.kerFun H x 1‖⁻¹ : ℝ) : 𝕜) • _root_.RKHS.kerFun H x 1
    obtain ⟨hf_norm, hinner⟩ := unit_rescaled_norm_eval (𝕜 := 𝕜) (_root_.RKHS.kerFun H x 1) hx
    have hfx : ‖f x‖ = ‖_root_.RKHS.kerFun H x 1‖ := by
      have hval : f x = ⟪_root_.RKHS.kerFun H x 1, f⟫_𝕜 := by
        rw [_root_.RKHS.kerFun_inner]; simp [RCLike.inner_apply]
      rw [hval, hinner, RCLike.norm_ofReal, abs_of_nonneg (norm_nonneg _)]
    calc
      ‖_root_.RKHS.kerFun H x 1‖ = ‖toLpInftyCLM 𝕜 H hK f x‖ := by
        rw [toLpInftyCLM_apply, hfx]
      _ ≤ ‖toLpInftyCLM 𝕜 H hK f‖ := lp.norm_apply_le_norm ENNReal.top_ne_zero _ x
      _ ≤ ‖toLpInftyCLM 𝕜 H hK‖ * ‖f‖ := (toLpInftyCLM 𝕜 H hK).le_opNorm f
      _ = ‖toLpInftyCLM 𝕜 H hK‖ := by rw [hf_norm, mul_one]

variable (𝕜 H) in
/-- The kernel translate dictionary `{ RKHS.kerFun H x 1 | x ∈ D } ⊆ H`. -/
@[expose] noncomputable def kernelTranslateSet : Set H :=
  Set.range fun x : D ↦ _root_.RKHS.kerFun H x 1

/-- Definitional formula for `PaperLib.RKHS.kernelTranslateSet`. -/
theorem kernelTranslateSet_def :
    kernelTranslateSet 𝕜 H = Set.range fun x : D ↦ _root_.RKHS.kerFun H x 1 := rfl

/-- Membership characterization for `PaperLib.RKHS.kernelTranslateSet`. -/
theorem mem_kernelTranslateSet_iff {v : H} :
    v ∈ kernelTranslateSet 𝕜 H ↔ ∃ x : D, _root_.RKHS.kerFun H x 1 = v := Iff.rfl

/-- When `D` is nonempty, `PaperLib.RKHS.kernelTranslateSet 𝕜 H` is nonempty. -/
theorem nonempty_kernelTranslateSet [Nonempty D] : (kernelTranslateSet 𝕜 H).Nonempty :=
  Set.range_nonempty _

/-- When `H` has a bounded kernel, `PaperLib.RKHS.kernelTranslateSet 𝕜 H` is bounded in `H`. -/
theorem isBounded_kernelTranslateSet (hK : IsBoundedKernel 𝕜 H) :
    Bornology.IsBounded (kernelTranslateSet 𝕜 H) := by
  obtain ⟨C, hC⟩ := isBoundedKernel_iff_exists_norm_le.mp hK
  refine (_root_.Metric.isBounded_closedBall (x := (0 : H)) (r := C)).subset ?_
  rintro _ ⟨x, rfl⟩
  simpa [_root_.Metric.mem_closedBall, dist_zero_right] using hC x

variable (𝕜 H) in
/-- The finite-dimensional subspace spanned by the kernel translates at nodes `X : Finset D`. -/
@[expose] noncomputable def nodalSpan (X : Finset D) : Submodule 𝕜 H :=
  Submodule.span 𝕜 ((fun x ↦ _root_.RKHS.kerFun H x 1) '' (X : Set D))

/-- Definitional formula for `PaperLib.RKHS.nodalSpan`. -/
theorem nodalSpan_def (X : Finset D) :
    nodalSpan 𝕜 H X = Submodule.span 𝕜 ((fun x ↦ _root_.RKHS.kerFun H x 1) '' (X : Set D)) := rfl

/-- Every nodal kernel translate `RKHS.kerFun H x 1` (`x ∈ X`) lies in
`PaperLib.RKHS.nodalSpan 𝕜 H X`. -/
theorem kerFun_mem_nodalSpan {X : Finset D} {x : D} (hx : x ∈ X) :
    _root_.RKHS.kerFun H x 1 ∈ nodalSpan 𝕜 H X :=
  Submodule.subset_span ⟨x, hx, rfl⟩

/-- `PaperLib.RKHS.nodalSpan 𝕜 H X` is finite-dimensional for every finite node set
`X : Finset D`. -/
theorem finiteDimensional_nodalSpan (X : Finset D) : FiniteDimensional 𝕜 (nodalSpan 𝕜 H X) :=
  FiniteDimensional.span_of_finite 𝕜 (X.finite_toSet.image _)

/-- The rank of `PaperLib.RKHS.nodalSpan 𝕜 H X` is at most `X.card`. -/
theorem rank_nodalSpan_le (X : Finset D) : Module.rank 𝕜 (nodalSpan 𝕜 H X) ≤ X.card := by
  have hfin : FiniteDimensional 𝕜 (nodalSpan 𝕜 H X) := finiteDimensional_nodalSpan X
  rw [← Module.finrank_eq_rank, Nat.cast_le, nodalSpan_def]
  have hrange : (fun x ↦ _root_.RKHS.kerFun H x 1) '' (X : Set D) =
      Set.range (fun x : X ↦ _root_.RKHS.kerFun H x.val 1) := by
    ext v; simp
  rw [hrange]
  exact (finrank_range_le_card (fun x : X ↦ _root_.RKHS.kerFun H x.val 1)).trans_eq
    (Fintype.card_coe X)

variable (𝕜 H) in
/-- The kernel interpolation power function at `x : D` relative to finite node set `X : Finset D`:
`Metric.infDist (RKHS.kerFun H x 1) (nodalSpan 𝕜 H X : Set H)`. -/
@[expose] noncomputable def powerFun (X : Finset D) (x : D) : ℝ :=
  _root_.Metric.infDist (_root_.RKHS.kerFun H x 1) (nodalSpan 𝕜 H X : Set H)

/-- Definitional formula for `PaperLib.RKHS.powerFun`. -/
theorem powerFun_def (X : Finset D) (x : D) :
    powerFun 𝕜 H X x =
      _root_.Metric.infDist (_root_.RKHS.kerFun H x 1) (nodalSpan 𝕜 H X : Set H) := rfl

/-- The kernel power function is everywhere nonnegative. -/
theorem powerFun_nonneg (X : Finset D) (x : D) : 0 ≤ powerFun 𝕜 H X x :=
  _root_.Metric.infDist_nonneg

/-- The kernel power function vanishes at every interpolation node `x ∈ X`. -/
@[simp, grind =]
theorem powerFun_apply_mem {X : Finset D} {x : D} (hx : x ∈ X) : powerFun 𝕜 H X x = 0 :=
  _root_.Metric.infDist_zero_of_mem (kerFun_mem_nodalSpan hx)

/-- Orthogonal-projection norm formula for `PaperLib.RKHS.powerFun`. -/
theorem powerFun_eq_norm_orthogonal_starProjection (X : Finset D) (x : D) :
    powerFun 𝕜 H X x = ‖(nodalSpan 𝕜 H X)ᗮ.starProjection (_root_.RKHS.kerFun H x 1)‖ := by
  have : FiniteDimensional 𝕜 (nodalSpan 𝕜 H X) := finiteDimensional_nodalSpan X
  exact _root_.Metric.infDist_eq_norm_orthogonal_starProjection
    (nodalSpan 𝕜 H X) (_root_.RKHS.kerFun H x 1)

/-- `PaperLib.RKHS.powerFun 𝕜 H X x` is bounded above by `‖RKHS.kerFun H x 1‖`. -/
theorem powerFun_le_norm (X : Finset D) (x : D) :
    powerFun 𝕜 H X x ≤ ‖_root_.RKHS.kerFun H x 1‖ := by
  simpa [powerFun_def, dist_zero_right] using
    _root_.Metric.infDist_le_dist_of_mem
      ((nodalSpan 𝕜 H X).zero_mem : (0 : H) ∈ (nodalSpan 𝕜 H X : Set H))

/-- For a bounded kernel, `Set.range (powerFun 𝕜 H X)` is bounded above for every
`X : Finset D`. -/
theorem bddAbove_range_powerFun (hK : IsBoundedKernel 𝕜 H) (X : Finset D) :
    BddAbove (Set.range (powerFun 𝕜 H X)) := by
  obtain ⟨C, hC⟩ := isBoundedKernel_iff_exists_norm_le.mp hK
  exact ⟨C, by rintro _ ⟨x, rfl⟩; exact (powerFun_le_norm X x).trans (hC x)⟩

/-- The supremum of `PaperLib.RKHS.powerFun 𝕜 H X` over `D` equals `Metric.worstApproxError` of
`PaperLib.RKHS.kernelTranslateSet 𝕜 H` by `PaperLib.RKHS.nodalSpan 𝕜 H X`. -/
theorem sSup_range_powerFun_eq_worstApproxError (X : Finset D) :
    sSup (Set.range (powerFun 𝕜 H X)) =
      _root_.Metric.worstApproxError (kernelTranslateSet 𝕜 H) (nodalSpan 𝕜 H X) := by
  rw [_root_.Metric.worstApproxError_def]
  congr 1; ext r; simp [powerFun_def, kernelTranslateSet_def]

end BoundedScalarRKHS

/-! ### 4. RKHS Width Transference Identities -/

section Transference

variable {𝕜 H : Type*} [RCLike 𝕜] [NormedAddCommGroup H] [InnerProductSpace 𝕜 H]
  [CompleteSpace H] {D : Type*} [_root_.RKHS 𝕜 H D 𝕜]

/-- For any subspace `V ≤ H` admitting an orthogonal projection, the operator norm of
`PaperLib.RKHS.toLpInftyCLM 𝕜 H hK` restricted to `Vᗮ` equals `Metric.worstApproxError` of
`PaperLib.RKHS.kernelTranslateSet 𝕜 H` by `V`. -/
theorem norm_toLpInftyCLM_comp_orthogonal_subtypeL (hK : IsBoundedKernel 𝕜 H)
    (V : Submodule 𝕜 H) [V.HasOrthogonalProjection] :
    ‖(toLpInftyCLM 𝕜 H hK) ∘L Vᗮ.subtypeL‖ =
      _root_.Metric.worstApproxError (kernelTranslateSet 𝕜 H) V := by
  have hbdd :=
    _root_.Metric.bddAbove_image_infDist_of_isBounded (isBounded_kernelTranslateSet hK) V
  refine le_antisymm ?_ ?_
  · refine ContinuousLinearMap.opNorm_le_bound _ (_root_.Metric.worstApproxError_nonneg _ _)
      fun ⟨f, hfV⟩ ↦ lp.norm_le_of_forall_le
        (mul_nonneg (_root_.Metric.worstApproxError_nonneg _ _) (norm_nonneg f)) fun x ↦ ?_
    rw [ContinuousLinearMap.comp_apply, Submodule.subtypeL_apply, toLpInftyCLM_apply]
    have hfx : f x = ⟪Vᗮ.starProjection (_root_.RKHS.kerFun H x 1), f⟫_𝕜 := by
      have h1 : f x = ⟪_root_.RKHS.kerFun H x 1, f⟫_𝕜 := by
        rw [_root_.RKHS.kerFun_inner]; simp [RCLike.inner_apply]
      conv_lhs =>
        rw [h1, ← Vᗮ.starProjection_eq_self_iff.mpr hfV,
          (Submodule.inner_starProjection_left_eq_right Vᗮ _ f).symm]
    rw [hfx]
    calc
      ‖⟪Vᗮ.starProjection (_root_.RKHS.kerFun H x 1), f⟫_𝕜‖
          ≤ ‖Vᗮ.starProjection (_root_.RKHS.kerFun H x 1)‖ * ‖f‖ := norm_inner_le_norm _ _
      _ = _root_.Metric.infDist (_root_.RKHS.kerFun H x 1) (V : Set H) * ‖f‖ := by
        rw [_root_.Metric.infDist_eq_norm_orthogonal_starProjection V]
      _ ≤ _root_.Metric.worstApproxError (kernelTranslateSet 𝕜 H) V * ‖f‖ :=
        mul_le_mul_of_nonneg_right
          (_root_.Metric.infDist_le_worstApproxError hbdd ⟨x, rfl⟩) (norm_nonneg f)
  · refine _root_.Metric.worstApproxError_le (norm_nonneg _) ?_
    rintro _ ⟨x, rfl⟩
    rw [_root_.Metric.infDist_eq_norm_orthogonal_starProjection V]
    set w : H := Vᗮ.starProjection (_root_.RKHS.kerFun H x 1)
    by_cases hw : w = 0
    · simp [hw]
    obtain ⟨hfV, hf_norm, hfx⟩ := orthogonal_projection_unit_witness V x hw
    let f : H := ((‖w‖⁻¹ : ℝ) : 𝕜) • w
    calc
      ‖w‖ = ‖((toLpInftyCLM 𝕜 H hK ∘L Vᗮ.subtypeL) ⟨f, hfV⟩) x‖ := by
        rw [ContinuousLinearMap.comp_apply, Submodule.subtypeL_apply, toLpInftyCLM_apply, hfx]
      _ ≤ ‖(toLpInftyCLM 𝕜 H hK ∘L Vᗮ.subtypeL) ⟨f, hfV⟩‖ :=
        lp.norm_apply_le_norm ENNReal.top_ne_zero _ x
      _ ≤ ‖toLpInftyCLM 𝕜 H hK ∘L Vᗮ.subtypeL‖ * ‖f‖ :=
        (toLpInftyCLM 𝕜 H hK ∘L Vᗮ.subtypeL).le_opNorm ⟨f, hfV⟩
      _ = ‖toLpInftyCLM 𝕜 H hK ∘L Vᗮ.subtypeL‖ := by rw [hf_norm, mul_one]

/-- **RKHS approximation-number transference**: the $n$-th approximation number of
`PaperLib.RKHS.toLpInftyCLM 𝕜 H hK` equals the Kolmogorov $n$-width of
`PaperLib.RKHS.kernelTranslateSet 𝕜 H` in `H`. -/
theorem singularValue_toLpInftyCLM_eq_kolmogorovWidth (hK : IsBoundedKernel 𝕜 H) (n : ℕ) :
    ((toLpInftyCLM 𝕜 H hK).singularValue n : ℝ) =
      _root_.Metric.kolmogorovWidth 𝕜 (kernelTranslateSet 𝕜 H) n := by
  refine le_antisymm ?_ ?_
  · refine (_root_.Metric.le_kolmogorovWidth_iff
      (isBounded_kernelTranslateSet hK)).mpr fun V hV ↦ ?_
    have : FiniteDimensional 𝕜 V :=
      Module.rank_lt_aleph0_iff.mp (hV.trans_lt Cardinal.natCast_lt_aleph0)
    rw [← norm_toLpInftyCLM_comp_orthogonal_subtypeL hK V]
    exact_mod_cast (toLpInftyCLM 𝕜 H hK).singularValue_le_nnnorm_comp_orthogonal hV
  · rw [ContinuousLinearMap.singularValue_eq_iInf_nnnorm_comp_orthogonal]
    have : Nonempty {V : Submodule 𝕜 H // Module.rank 𝕜 V ≤ n} := ⟨⟨⊥, by simp⟩⟩
    let c : ℝ≥0 := ⟨_root_.Metric.kolmogorovWidth 𝕜 (kernelTranslateSet 𝕜 H) n,
      _root_.Metric.kolmogorovWidth_nonneg 𝕜 _ n⟩
    change (c : ℝ) ≤ ((⨅ V : {V : Submodule 𝕜 H // Module.rank 𝕜 V ≤ n},
      ‖(toLpInftyCLM 𝕜 H hK) ∘L V.valᗮ.subtypeL‖₊ : ℝ≥0) : ℝ)
    rw [NNReal.coe_le_coe]
    refine le_ciInf fun V ↦ ?_
    have : FiniteDimensional 𝕜 V.val :=
      Module.rank_lt_aleph0_iff.mp (V.property.trans_lt Cardinal.natCast_lt_aleph0)
    change _root_.Metric.kolmogorovWidth 𝕜 (kernelTranslateSet 𝕜 H) n ≤
      ‖(toLpInftyCLM 𝕜 H hK) ∘L V.valᗮ.subtypeL‖
    rw [norm_toLpInftyCLM_comp_orthogonal_subtypeL hK V.val]
    exact _root_.Metric.kolmogorovWidth_le_worstApproxError V.property
      (_root_.Metric.bddAbove_image_infDist_of_isBounded (isBounded_kernelTranslateSet hK) V.val)

/-- **RKHS Gelfand-width transference**: the Gelfand $n$-width of
`PaperLib.RKHS.toLpInftyCLM 𝕜 H hK` equals the Kolmogorov $n$-width of
`PaperLib.RKHS.kernelTranslateSet 𝕜 H` in `H`. -/
theorem gelfandWidth_toLpInftyCLM_eq_kolmogorovWidth (hK : IsBoundedKernel 𝕜 H) (n : ℕ) :
    Metric.gelfandWidth (toLpInftyCLM 𝕜 H hK) n =
      _root_.Metric.kolmogorovWidth 𝕜 (kernelTranslateSet 𝕜 H) n :=
  (Metric.gelfandWidth_eq_singularValue (toLpInftyCLM 𝕜 H hK) n).trans
    (singularValue_toLpInftyCLM_eq_kolmogorovWidth hK n)

/-- **Kernel-power upper bound on linear sampling width**: every finite node set `X : Finset D`
with `X.card ≤ m` bounds `PaperLib.Metric.linearSamplingWidth (toLpInftyCLM 𝕜 H hK) m` by
`sSup (Set.range (powerFun 𝕜 H X))`. -/
theorem linearSamplingWidth_toLpInftyCLM_le_sSup_powerFun (hK : IsBoundedKernel 𝕜 H)
    {m : ℕ} {X : Finset D} (hX : X.card ≤ m) :
    Metric.linearSamplingWidth (toLpInftyCLM 𝕜 H hK) m ≤ sSup (Set.range (powerFun 𝕜 H X)) := by
  rcases isEmpty_or_nonempty D with hD | hD
  · rw [Metric.linearSamplingWidth_eq_zero_of_isEmpty]
    exact Real.sSup_nonneg <| by rintro _ ⟨x, rfl⟩; exact powerFun_nonneg X x
  classical
  rcases X.eq_empty_or_nonempty with rfl | hXne
  · refine Metric.linearSamplingWidth_le_of_forall_le
      (toLpInftyCLM 𝕜 H hK) (fun _ ↦ Classical.arbitrary D) 0 fun f hf ↦ ?_
    have hf1 : ‖f‖ ≤ 1 := by simpa [_root_.Metric.mem_closedBall, dist_zero_right] using hf
    refine lp.norm_le_of_forall_le (Real.sSup_nonneg (by
      rintro _ ⟨z, rfl⟩; exact powerFun_nonneg ∅ z)) fun z ↦ ?_
    rw [LinearMap.zero_apply, sub_zero, toLpInftyCLM_apply]
    have hpow : ‖_root_.RKHS.kerFun H z 1‖ = powerFun 𝕜 H ∅ z := by
      simp [powerFun_def, nodalSpan_def, _root_.Metric.infDist_singleton, dist_zero_right]
    calc
      ‖f z‖ ≤ ‖_root_.RKHS.kerFun H z 1‖ * ‖f‖ := norm_apply_le_norm_kerFun_one f z
      _ ≤ ‖_root_.RKHS.kerFun H z 1‖ * 1 := mul_le_mul_of_nonneg_left hf1 (norm_nonneg _)
      _ = powerFun 𝕜 H ∅ z := by rw [mul_one, hpow]
      _ ≤ sSup (Set.range (powerFun 𝕜 H ∅)) := le_csSup (bddAbove_range_powerFun hK ∅) ⟨z, rfl⟩
  · obtain ⟨x₀, hx₀⟩ := hXne
    let e : Fin X.card ≃ X := X.equivFin.symm
    let x : Fin m → D := fun i ↦ if hi : i.val < X.card then (e ⟨i.val, hi⟩).val else x₀
    have hrange : Set.range x = (X : Set D) := by
      ext z; constructor
      · rintro ⟨i, rfl⟩; by_cases hi : i.val < X.card <;> simp [x, hi, hx₀]
      · intro hz; let j : Fin X.card := e.symm ⟨z, hz⟩
        exact ⟨⟨j.val, j.isLt.trans_le hX⟩, by simp [x, j.isLt, j]⟩
    let V : Submodule 𝕜 H := nodalSpan 𝕜 H X
    have : FiniteDimensional 𝕜 V := finiteDimensional_nodalSpan X
    let E : V →ₗ[𝕜] (Fin m → 𝕜) :=
      { toFun := fun v i ↦ v.val (x i), map_add' := fun _ _ ↦ by ext i; simp
        map_smul' := fun _ _ ↦ by ext i; simp }
    have hE_ker : LinearMap.ker E = ⊥ := by
      rw [Submodule.eq_bot_iff]
      rintro ⟨v, hv⟩ hvE
      have hv_orth : v ∈ Vᗮ := by
        rw [V.mem_orthogonal]; intro u hu
        dsimp [V] at hu
        rw [nodalSpan_def] at hu
        induction hu using Submodule.span_induction with
        | mem y hy =>
          obtain ⟨d, hd, rfl⟩ := hy
          obtain ⟨i, rfl⟩ := (hrange ▸ hd : d ∈ Set.range x)
          rw [_root_.RKHS.kerFun_inner, show v (x i) = 0 from congrFun hvE i]; simp
        | zero => simp
        | add _ _ _ _ ha hb => rw [inner_add_left, ha, hb, add_zero]
        | smul c _ _ ha => rw [inner_smul_left, ha, mul_zero]
      have hv_bot : v ∈ V ⊓ Vᗮ := ⟨hv, hv_orth⟩
      rw [Submodule.inf_orthogonal_eq_bot] at hv_bot
      exact Subtype.ext hv_bot
    obtain ⟨L, hL⟩ := E.exists_leftInverse_of_injective hE_ker
    let φ : (Fin m → 𝕜) →ₗ[𝕜] lp (fun _ : D ↦ 𝕜) ∞ :=
      (toLpInftyCLM 𝕜 H hK).toLinearMap.comp (V.subtype.comp L)
    refine Metric.linearSamplingWidth_le_of_forall_le (toLpInftyCLM 𝕜 H hK) x φ fun f hf ↦ ?_
    have hf1 : ‖f‖ ≤ 1 := by simpa [_root_.Metric.mem_closedBall, dist_zero_right] using hf
    have hproj_eq : L (fun i ↦ f (x i)) = V.orthogonalProjectionOnto f := by
      have hEv : E (V.orthogonalProjectionOnto f) = fun i ↦ f (x i) := by
        ext i
        change (V.orthogonalProjectionOnto f : H) (x i) = f (x i)
        rw [Submodule.coe_orthogonalProjectionOnto_apply]
        have hxi : _root_.RKHS.kerFun H (x i) 1 ∈ V :=
          kerFun_mem_nodalSpan (Finset.mem_coe.mp (hrange ▸ ⟨i, rfl⟩))
        have horth := (V.mem_orthogonal _).mp (V.sub_starProjection_mem_orthogonal f) _ hxi
        rw [_root_.RKHS.kerFun_inner, RCLike.inner_apply, map_one, mul_one,
          _root_.RKHS.coe_sub, Pi.sub_apply, sub_eq_zero] at horth
        exact horth.symm
      rw [← hEv]; exact LinearMap.congr_fun hL (V.orthogonalProjectionOnto f)
    have hφ_eq : φ (fun i ↦ (toLpInftyCLM 𝕜 H hK f) (x i)) =
        toLpInftyCLM 𝕜 H hK (V.starProjection f) := by
      dsimp [φ]; rw [hproj_eq]; rfl
    refine lp.norm_le_of_forall_le (Real.sSup_nonneg (by
      rintro _ ⟨z, rfl⟩; exact powerFun_nonneg X z)) fun z ↦ ?_
    rw [FunLike.coe_sub, Pi.sub_apply, hφ_eq, toLpInftyCLM_apply, toLpInftyCLM_apply]
    have hdiff : f z - (V.starProjection f) z =
        ⟪Vᗮ.starProjection (_root_.RKHS.kerFun H z 1), f - V.starProjection f⟫_𝕜 := by
      have h1 : f z - (V.starProjection f) z =
          ⟪_root_.RKHS.kerFun H z 1, f - V.starProjection f⟫_𝕜 := by
        rw [_root_.RKHS.kerFun_inner]; simp [RCLike.inner_apply]
      conv_lhs =>
        rw [h1, ← Vᗮ.starProjection_eq_self_iff.mpr (V.sub_starProjection_mem_orthogonal f),
          (Submodule.inner_starProjection_left_eq_right Vᗮ _ _).symm]
    rw [hdiff]
    have hres : ‖f - V.starProjection f‖ ≤ 1 := by
      rw [← V.starProjection_orthogonal_val f]
      exact (Vᗮ.norm_starProjection_apply_le f).trans hf1
    calc
      ‖⟪Vᗮ.starProjection (_root_.RKHS.kerFun H z 1), f - V.starProjection f⟫_𝕜‖
          ≤ ‖Vᗮ.starProjection (_root_.RKHS.kerFun H z 1)‖ * ‖f - V.starProjection f‖ :=
        norm_inner_le_norm _ _
      _ ≤ ‖Vᗮ.starProjection (_root_.RKHS.kerFun H z 1)‖ * 1 :=
        mul_le_mul_of_nonneg_left hres (norm_nonneg _)
      _ = powerFun 𝕜 H X z := by rw [mul_one, powerFun_eq_norm_orthogonal_starProjection]
      _ ≤ sSup (Set.range (powerFun 𝕜 H X)) :=
        le_csSup (bddAbove_range_powerFun hK X) ⟨z, rfl⟩

/-- **Linear sampling width power-function characterization**: for any bounded scalar RKHS `H`,
`PaperLib.Metric.linearSamplingWidth (toLpInftyCLM 𝕜 H hK) m` equals the infimum of
`‖powerFun 𝕜 H X‖_∞` over all finite node sets `X : Finset D` of cardinality at most `m`. -/
theorem linearSamplingWidth_toLpInftyCLM_eq_sInf_powerFun (hK : IsBoundedKernel 𝕜 H) (m : ℕ) :
    Metric.linearSamplingWidth (toLpInftyCLM 𝕜 H hK) m =
      sInf { r : ℝ | ∃ X : Finset D, X.card ≤ m ∧ sSup (Set.range (powerFun 𝕜 H X)) = r } := by
  classical
  have hne : { r : ℝ | ∃ X : Finset D, X.card ≤ m ∧
      sSup (Set.range (powerFun 𝕜 H X)) = r }.Nonempty := ⟨_, ∅, by simp, rfl⟩
  have hbddB : BddBelow { r : ℝ | ∃ X : Finset D, X.card ≤ m ∧
      sSup (Set.range (powerFun 𝕜 H X)) = r } := by
    refine ⟨0, ?_⟩
    rintro _ ⟨X, -, rfl⟩
    refine Real.sSup_nonneg ?_
    rintro _ ⟨z, rfl⟩; exact powerFun_nonneg X z
  refine le_antisymm ?_ ?_
  · rw [le_csInf_iff hbddB hne]
    rintro _ ⟨X, hX, rfl⟩; exact linearSamplingWidth_toLpInftyCLM_le_sSup_powerFun hK hX
  · rcases isEmpty_or_nonempty D with hD | hD
    · rw [Metric.linearSamplingWidth_eq_zero_of_isEmpty]
      refine csInf_le hbddB ⟨∅, by simp, ?_⟩
      simp [Set.range_eq_empty]
    refine (Metric.le_linearSamplingWidth_iff (toLpInftyCLM 𝕜 H hK) m).mpr fun x φ ↦ ?_
    let X : Finset D := Finset.image x Finset.univ
    have hX : X.card ≤ m := Finset.card_image_le.trans_eq (Fintype.card_fin m)
    refine (csInf_le hbddB ⟨X, hX, rfl⟩).trans ?_
    set r : ℝ := sSup ((fun f : H ↦ ‖toLpInftyCLM 𝕜 H hK f -
      φ (fun i ↦ toLpInftyCLM 𝕜 H hK f (x i))‖) '' _root_.Metric.closedBall 0 1)
    have hr_nonneg : 0 ≤ r := Real.sSup_nonneg <| by rintro _ ⟨_, -, rfl⟩; exact norm_nonneg _
    refine Real.sSup_le ?_ hr_nonneg
    rintro _ ⟨z, rfl⟩
    rw [powerFun_eq_norm_orthogonal_starProjection]
    let V : Submodule 𝕜 H := nodalSpan 𝕜 H X
    have : FiniteDimensional 𝕜 V := finiteDimensional_nodalSpan X
    set w : H := Vᗮ.starProjection (_root_.RKHS.kerFun H z 1)
    by_cases hw : w = 0
    · simp [hw, hr_nonneg]
    obtain ⟨hfV, hf_norm, hfz⟩ := orthogonal_projection_unit_witness V z hw
    let f : H := ((‖w‖⁻¹ : ℝ) : 𝕜) • w
    have hf_mem : f ∈ _root_.Metric.closedBall (0 : H) 1 := by
      rw [_root_.Metric.mem_closedBall, dist_zero_right, hf_norm]
    have hnegu_mem : -f ∈ _root_.Metric.closedBall (0 : H) 1 := by
      rw [_root_.Metric.mem_closedBall, dist_zero_right, norm_neg, hf_norm]
    have hsample_f : (fun i : Fin m ↦ f (x i)) = 0 := by
      ext i
      have hxi : _root_.RKHS.kerFun H (x i) 1 ∈ V :=
        kerFun_mem_nodalSpan (Finset.mem_image_of_mem x (Finset.mem_univ i))
      have horth := (V.mem_orthogonal _).mp hfV _ hxi
      simp only [_root_.RKHS.kerFun_inner, RCLike.inner_apply, RingHom.map_one, mul_one] at horth
      exact horth
    have hsample_negf : (fun i : Fin m ↦ -f (x i)) = 0 := by
      ext i; simp [congrFun hsample_f i]
    have hbdd_err := Metric.bddAbove_linearSamplingError (toLpInftyCLM 𝕜 H hK) x φ
    have hplus : ‖toLpInftyCLM 𝕜 H hK f - φ 0‖ ≤ r := by
      convert le_csSup hbdd_err ⟨f, hf_mem, rfl⟩ using 1
      simp only [toLpInftyCLM_apply, hsample_f]
    have hminus : ‖-(toLpInftyCLM 𝕜 H hK f) - φ 0‖ ≤ r := by
      convert le_csSup hbdd_err ⟨-f, hnegu_mem, rfl⟩ using 1
      dsimp only
      rw [map_neg]
      simp only [FunLike.coe_neg, Pi.neg_apply, toLpInftyCLM_apply]
      rw [show (fun i : Fin m ↦ -f (x i)) = 0 from hsample_negf]
    have hnorm_le : ‖toLpInftyCLM 𝕜 H hK f‖ ≤ r :=
      Metric.norm_le_of_symmetric_fooling (𝕜 := 𝕜) (toLpInftyCLM 𝕜 H hK f) (φ 0) hplus hminus
    calc
      ‖w‖ = ‖(toLpInftyCLM 𝕜 H hK f) z‖ := by rw [toLpInftyCLM_apply, hfz]
      _ ≤ ‖toLpInftyCLM 𝕜 H hK f‖ := lp.norm_apply_le_norm ENNReal.top_ne_zero _ z
      _ ≤ r := hnorm_le

end Transference

end RKHS

end PaperLib
