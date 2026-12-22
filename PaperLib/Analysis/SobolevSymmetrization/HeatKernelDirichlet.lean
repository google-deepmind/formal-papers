/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The PaperLib contributors
-/
module

public import PaperLib.Analysis.Sobolev.SharpSobolev.StereoPullback
public import TauCeti.Analysis.PDE.HeatKernel.Basic
public import TauCeti.Analysis.PDE.Yamabe.Bubble.Basic
public import TauCeti.Analysis.Sobolev.D1p0.Basic

import PaperLib.Analysis.Sobolev.Duality.Basic
import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.Analysis.Normed.Module.HahnBanach
import Mathlib.MeasureTheory.Function.LpSeminorm.CompareExp
import Mathlib.MeasureTheory.Measure.Haar.NormedSpace
import TauCeti.Analysis.Calculus.BumpFunction.Cutoff
import TauCeti.Analysis.Distribution.TestFunction.Divergence
import TauCeti.Analysis.Distribution.TestFunction.LineDeriv
import TauCeti.Analysis.Distribution.TestFunction.Lp
import TauCeti.Analysis.PDE.HeatKernel.Bounds
import TauCeti.Analysis.PDE.HeatKernel.Derivatives
import TauCeti.Analysis.PDE.HeatKernel.Semigroup
import TauCeti.Analysis.Sobolev.Dilation
import TauCeti.Analysis.Sobolev.Leibniz
import TauCeti.Analysis.Sobolev.W1p.ChainRule
import TauCeti.Analysis.Sobolev.W1p.Density
import TauCeti.Analysis.Sobolev.W1p.SobolevEmbedding
import TauCeti.Analysis.Sobolev.WeakDeriv.Local
import TauCeti.MeasureTheory.Function.Lp.DominatedConvergence
import TauCeti.MeasureTheory.Function.Lp.Norm
import TauCeti.Probability.Distributions.Gaussian.Density
import TauCeti.Probability.Distributions.Gaussian.MixedMoments
import TauCeti.Topology.Algebra.Module.WeakSpace.Basic
import TauCeti.Topology.Algebra.Module.WeakSpace.DiagonalNet
import TauCeti.Topology.Algebra.Module.WeakSpace.GammaConvergence
import TauCeti.Topology.Algebra.Module.WeakSpace.Semicontinuity

/-!
# Heat-Kernel Characterization of Dirichlet Energy and `D^{1,2}_0` Lifting

Characterizes `∫ ‖∇u‖²` on `W^{1,2}(E)` via `s⁻¹ (∫ u² - ⟨u, K_s ⋆ u⟩)` and develops weak-gradient
existence, `D^{1,2}_0(ℝᵈ)` characterization, truncation, and `L^{2^*}`-limit lifting (`d > 2`).

## Main declarations
* `TauCeti.integral_heatKernel_mul_inner_sq`, `TauCeti.integral_heatKernel_mul_inner_mul_inner`,
  `TauCeti.integral_heatKernel_mul_inner_clm`, `TauCeti.integral_sq_sub_integral_heatKernel_eq`.
* `TauCeti.heatKernel_dirichlet_le`, `TauCeti.exists_hasWeakFDerivOn_of_heatKernel_dirichlet_le`.
* `TauCeti.exists_hasWeakFDerivOn_of_heatKernel_ge`, `TauCeti.exists_d1p0_of_heatKernel_ge`.
* `TauCeti.exists_d1p0_of_memLp_hasWeakFDerivOn`, `TauCeti.memLp_two_posPart_sub_of_d1p0`,
  `TauCeti.hasWeakFDerivOn_posPart_sub_of_d1p0`, `TauCeti.tendsto_eLpNorm_posPart_sub_d1p0`.
* `TauCeti.exists_d1p0_of_tendsto_sobolevEmbeddingL`,
  `TauCeti.tendsto_norm_nhdsWithin_Ici_of_antitone`,
  `TauCeti.exists_nonzero_heatKernel_dirichlet_witness`.

## References

* Jean Dolbeault, Maria J. Esteban, Alessio Figalli, Rupert L. Frank, Michael Loss, *Sharp
  stability for Sobolev and log-Sobolev inequalities, with optimal dimensional dependence*,
  arXiv:2209.08651 (2022) (source licensed under CC BY 4.0).
-/

public section
noncomputable section

open Filter MeasureTheory Metric Module ProbabilityTheory Set TopologicalSpace Topology
open scoped ContDiff Distributions ENNReal Gradient InnerProductSpace NNReal

namespace TauCeti

private lemma memLp_univ_iff {E F : Type*} [NormedAddCommGroup F] [MeasurableSpace E]
    [TopologicalSpace E] {μ : Measure E} {f : E → F} {p : ℝ≥0∞} :
    MemLp f p (μ.restrict (⊤ : Opens E)) ↔ MemLp f p μ := by
  simp only [Opens.coe_top, Measure.restrict_univ]

private lemma ae_univ_iff {E α : Type*} [MeasurableSpace E] [TopologicalSpace E]
    {μ : Measure E} {f g : E → α} : f =ᵐ[μ.restrict (⊤ : Opens E)] g ↔ f =ᵐ[μ] g := by
  simp only [Opens.coe_top, Measure.restrict_univ]

/-! ### 1. Heat-kernel second moments and quadratic difference identity -/
section HeatKernelMoments

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
  [MeasurableSpace E] [BorelSpace E]

omit [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E] in
private lemma inner_sq_le_norm_sq (u v : E) : ⟪u, v⟫_ℝ ^ 2 ≤ ‖u‖ ^ 2 * ‖v‖ ^ 2 := by
  rw [← sq_abs ⟪u, v⟫_ℝ]
  simpa only [mul_pow] using pow_le_pow_left₀ (abs_nonneg _) (abs_real_inner_le_norm u v) 2

private lemma integral_heatKernel_half_mul {f : E → ℝ} :
    ∫ z : E, heatKernel (1 / 2 : ℝ) z * f z = ∫ z : E, f z ∂stdGaussian E := by
  have hmeas : Measurable fun x : E ↦
      ENNReal.ofReal ((2 * Real.pi) ^ (-(finrank ℝ E : ℝ) / 2) * Real.exp (-‖x‖ ^ 2 / 2)) :=
    (measurable_const.mul (Real.continuous_exp.comp
      ((continuous_norm.pow 2).neg.div_const 2)).measurable).ennreal_ofReal
  rw [Probability.stdGaussian_eq_withDensity_norm E,
    integral_withDensity_eq_integral_toReal_smul hmeas (.of_forall fun _ ↦ ENNReal.ofReal_lt_top)]
  refine integral_congr_ae (.of_forall fun z ↦ ?_); dsimp only
  rw [ENNReal.toReal_ofReal (by positivity), smul_eq_mul, ← show heatKernel (1 / 2 : ℝ) z =
      (2 * Real.pi) ^ (-(finrank ℝ E : ℝ) / 2) * Real.exp (-‖z‖ ^ 2 / 2) by
    rw [heatKernel_apply]; congr 2 <;> ring]

private lemma integral_heatKernel_mul_comp_sqrt {s : ℝ} (hs : 0 < s) (f : E → ℝ) :
    ∫ z : E, heatKernel s z * f z = ∫ y : E, heatKernel (1 / 2 : ℝ) y * f (√(2 * s) • y) := by
  have hr : 0 < √(2 * s) := Real.sqrt_pos.2 (by positivity)
  have hcomp := Measure.integral_comp_smul_of_nonneg (volume : Measure E)
    (fun z ↦ heatKernel s z * f z) √(2 * s) (hR := hr.le)
  have hscale (y : E) : heatKernel s (√(2 * s) • y) =
      (√(2 * s))⁻¹ ^ finrank ℝ E * heatKernel (1 / 2 : ℝ) y := by
    simpa only [show (2 * s) * (1 / 2 : ℝ) = s by ring, smul_smul, inv_mul_cancel₀ hr.ne',
      one_smul] using heatKernel_mul_eq_mul_heatKernel_smul (E := E) (t := 2 * s) (s := 1 / 2)
      (by positivity) (√(2 * s) • y)
  rw [smul_eq_mul] at hcomp
  conv_lhs => rw [← one_mul (∫ z : E, heatKernel s z * f z), ← mul_inv_cancel₀
    (pow_ne_zero (finrank ℝ E) hr.ne'), mul_assoc, ← hcomp, ← integral_const_mul]
  exact integral_congr_ae (.of_forall fun y ↦ by
    dsimp only; rw [hscale y, ← mul_assoc, ← mul_assoc, ← mul_pow, mul_inv_cancel₀ hr.ne',
      one_pow, one_mul])

/-- Exact directional second moment: `∫ z, heatKernel s z * ⟪v, z⟫_ℝ ^ 2 = 2 * s * ‖v‖ ^ 2`. -/
theorem integral_heatKernel_mul_inner_sq {s : ℝ} (hs : 0 < s) (v : E) :
    ∫ z : E, heatKernel s z * ⟪v, z⟫_ℝ ^ 2 = 2 * s * ‖v‖ ^ 2 := by
  rw [integral_heatKernel_mul_comp_sqrt hs]
  simp_rw [show ∀ y : E, heatKernel (1 / 2 : ℝ) y * ⟪v, √(2 * s) • y⟫_ℝ ^ 2 =
    (2 * s) * (heatKernel (1 / 2 : ℝ) y * ⟪v, y⟫_ℝ ^ 2) from fun y ↦ by
      rw [real_inner_smul_right, mul_pow, Real.sq_sqrt (by positivity)]; ring]
  rw [integral_const_mul, integral_heatKernel_half_mul, Probability.integral_sq_inner_stdGaussian v]

private lemma integrable_heatKernel_mul_inner_mul_inner {s : ℝ} (hs : 0 < s) (u v : E) :
    Integrable (fun z : E ↦ heatKernel s z * (⟪u, z⟫_ℝ * ⟪v, z⟫_ℝ)) := by
  refine ((integrable_norm_rpow_mul_heatKernel (E := E) hs
    (by norm_num : (0 : ℝ) ≤ 2)).const_mul (‖u‖ * ‖v‖)).mono' ((contDiff_heatKernel (k := ⊤)
      s).continuous.mul ((continuous_const.inner continuous_id).mul
      (continuous_const.inner continuous_id))).aestronglyMeasurable (.of_forall fun z ↦ ?_)
  rw [Real.norm_eq_abs, abs_mul, abs_mul, abs_of_nonneg (heatKernel_pos hs z).le, Real.rpow_two]
  exact (mul_le_mul_of_nonneg_left (mul_le_mul (abs_real_inner_le_norm u z)
    (abs_real_inner_le_norm v z) (abs_nonneg _) (by positivity))
    (heatKernel_pos hs z).le).trans_eq (by ring)

/-- Mixed second moment: `∫ z, heatKernel s z * (⟪u, z⟫_ℝ * ⟪w, z⟫_ℝ) = 2 * s * ⟪u, w⟫_ℝ`. -/
theorem integral_heatKernel_mul_inner_mul_inner {s : ℝ} (hs : 0 < s) (u w : E) :
    ∫ z : E, heatKernel s z * (⟪u, z⟫_ℝ * ⟪w, z⟫_ℝ) = 2 * s * ⟪u, w⟫_ℝ := by
  have hint (x : E) : Integrable (fun z : E ↦ heatKernel s z * ⟪x, z⟫_ℝ ^ 2) := by
    simpa only [sq] using integrable_heatKernel_mul_inner_mul_inner hs x x
  have hpol (z : E) : heatKernel s z * (⟪u, z⟫_ℝ * ⟪w, z⟫_ℝ) = (1 / 4 : ℝ) *
      (heatKernel s z * ⟪u + w, z⟫_ℝ ^ 2 - heatKernel s z * ⟪u - w, z⟫_ℝ ^ 2) := by
    rw [inner_add_left, inner_sub_left]; ring
  simp_rw [hpol, integral_const_mul, integral_sub (hint (u + w)) (hint (u - w)),
    integral_heatKernel_mul_inner_sq hs, norm_add_sq_real, norm_sub_sq_real]; ring

/-- Quadratic form second moment: `∫ z, heatKernel s z * ⟪A z, z⟫_ℝ = 2 * s * tr A`. -/
theorem integral_heatKernel_mul_inner_clm {s : ℝ} (hs : 0 < s) (A : E →L[ℝ] E) :
    ∫ z : E, heatKernel s z * ⟪A z, z⟫_ℝ = 2 * s * LinearMap.trace ℝ E (A : E →ₗ[ℝ] E) := by
  let b := stdOrthonormalBasis ℝ E
  have hsum (z : E) : heatKernel s z * ⟪A z, z⟫_ℝ = ∑ i, ∑ j,
      ⟪A (b i), b j⟫_ℝ * (heatKernel s z * (⟪b j, z⟫_ℝ * ⟪b i, z⟫_ℝ)) := by
    conv_lhs => rhs; rw [← b.sum_repr' z]
    simp only [map_sum, map_smul, sum_inner, inner_sum, real_inner_smul_left,
      real_inner_smul_right, Finset.mul_sum]
    rw [Finset.sum_comm]; refine Finset.sum_congr rfl fun i _ ↦ Finset.sum_congr rfl fun j _ ↦ ?_
    rw [real_inner_comm (b j) (A (b i))]; ring
  have hint (i j) :=
    (integrable_heatKernel_mul_inner_mul_inner hs (b j) (b i)).const_mul ⟪A (b i), b j⟫_ℝ
  simp_rw [hsum]; rw [integral_finsetSum _ fun i _ ↦ integrable_finsetSum _ fun j _ ↦ hint i j]
  simp_rw [integral_finsetSum _ fun j _ ↦ hint _ j, integral_const_mul,
    integral_heatKernel_mul_inner_mul_inner hs, b.inner_eq_ite]
  rw [LinearMap.trace_eq_sum_inner _ b, Finset.mul_sum]; refine Finset.sum_congr rfl fun i _ ↦ ?_
  simp [real_inner_comm (b i)]; ring

private def shearAddEquiv : E × E ≃ᵐ E × E where
  toFun p := (p.1, p.2 + p.1); invFun p := (p.1, p.2 - p.1)
  left_inv := fun ⟨_, _⟩ ↦ by simp
  right_inv := fun ⟨_, _⟩ ↦ by simp
  measurable_toFun := measurable_fst.prodMk (measurable_snd.add measurable_fst)
  measurable_invFun := measurable_fst.prodMk (measurable_snd.sub measurable_fst)

private lemma measurePreserving_shearAddEquiv :
    MeasurePreserving (shearAddEquiv (E := E)) (volume.prod volume) (volume.prod volume) := by
  classical
  refine ⟨shearAddEquiv.measurable, (Measure.prod_eq fun s t hs ht ↦ ?_).symm⟩
  rw [Measure.map_apply shearAddEquiv.measurable (hs.prod ht),
    Measure.prod_apply ((hs.prod ht).preimage shearAddEquiv.measurable)]
  have hpre (z : E) : Prod.mk z ⁻¹' ((shearAddEquiv (E := E)) ⁻¹' (s ×ˢ t)) =
      if z ∈ s then (· + z) ⁻¹' t else ∅ := by
    ext x; by_cases hzs : z ∈ s <;> simp [shearAddEquiv, hzs]
  calc ∫⁻ z, volume (Prod.mk z ⁻¹' ((shearAddEquiv (E := E)) ⁻¹' (s ×ˢ t)))
      = ∫⁻ z, s.indicator (fun _ ↦ volume t) z := lintegral_congr fun z ↦ by
          rw [hpre z]; by_cases hzs : z ∈ s
          · simp [hzs, (measurePreserving_add_right volume z).measure_preimage ht.nullMeasurableSet]
          · simp [hzs]
    _ = volume s * volume t := by rw [lintegral_indicator hs, setLIntegral_const, mul_comm]

private lemma integrable_heatKernel_mul_of_sq {s : ℝ} (hs : 0 < s) {f g : E × E → ℝ}
    (hf : AEStronglyMeasurable f (volume.prod volume))
    (hg : AEStronglyMeasurable g (volume.prod volume))
    (hf2 : Integrable (fun p : E × E ↦ heatKernel s p.1 * f p ^ 2) (volume.prod volume))
    (hg2 : Integrable (fun p : E × E ↦ heatKernel s p.1 * g p ^ 2) (volume.prod volume)) :
    Integrable (fun p : E × E ↦ heatKernel s p.1 * (f p * g p)) (volume.prod volume) := by
  have hm := ((contDiff_heatKernel (k := ⊤) s).continuous.comp
    continuous_fst).aestronglyMeasurable.mul (hf.mul hg)
  refine ((hf2.add hg2).div_const 2).mono' hm (.of_forall fun p ↦ ?_)
  rw [Real.norm_eq_abs, abs_mul, abs_mul, abs_of_nonneg (heatKernel_pos hs p.1).le, Pi.add_apply,
    ← sub_nonneg, show (heatKernel s p.1 * f p ^ 2 + heatKernel s p.1 * g p ^ 2) / 2 -
      heatKernel s p.1 * (|f p| * |g p|) = heatKernel s p.1 * ((|f p| - |g p|) ^ 2 / 2) by
    rw [← sq_abs (f p), ← sq_abs (g p)]; ring]
  exact mul_nonneg (heatKernel_pos hs p.1).le (by positivity)

private lemma integrable_heatKernel_mul_comp_add {s : ℝ} (hs : 0 < s) {u : E → ℝ}
    (hu : MemLp u 2 volume) :
    Integrable (fun p : E × E ↦ heatKernel s p.1 * u (p.2 + p.1) ^ 2) (volume.prod volume) :=
  (measurePreserving_shearAddEquiv (E := E)).integrable_comp_emb
    shearAddEquiv.measurableEmbedding |>.2 ((integrable_heatKernel hs).mul_prod hu.integrable_sq)

private lemma integrable_heatKernel_mul_mul_comp_add {s : ℝ} (hs : 0 < s) {u : E → ℝ}
    (hu : MemLp u 2 volume) :
    Integrable (fun p : E × E ↦ heatKernel s p.1 * u p.2 * u (p.2 + p.1)) (volume.prod volume) := by
  have hm1 : AEStronglyMeasurable (fun p : E × E ↦ u p.2) (volume.prod volume) :=
    hu.aestronglyMeasurable.comp_quasiMeasurePreserving Measure.quasiMeasurePreserving_snd
  have hm2 : AEStronglyMeasurable (fun p : E × E ↦ u (p.2 + p.1)) (volume.prod volume) :=
    hm1.comp_quasiMeasurePreserving measurePreserving_shearAddEquiv.quasiMeasurePreserving
  simpa only [mul_assoc] using integrable_heatKernel_mul_of_sq hs hm1 hm2
    ((integrable_heatKernel hs).mul_prod hu.integrable_sq)
    (integrable_heatKernel_mul_comp_add hs hu)

private lemma integrable_heatKernel_mul_diff_sq {s : ℝ} (hs : 0 < s) {u : E → ℝ}
    (hu : MemLp u 2 volume) :
    Integrable (fun p : E × E ↦ heatKernel s p.1 * (u (p.2 + p.1) - u p.2) ^ 2)
      (volume.prod volume) := by
  simp_rw [show ∀ p : E × E, heatKernel s p.1 * (u (p.2 + p.1) - u p.2) ^ 2 =
      heatKernel s p.1 * u (p.2 + p.1) ^ 2 - 2 * (heatKernel s p.1 * u p.2 * u (p.2 + p.1)) +
        heatKernel s p.1 * u p.2 ^ 2 from fun p ↦ by ring]
  exact ((integrable_heatKernel_mul_comp_add hs hu).sub
    ((integrable_heatKernel_mul_mul_comp_add hs hu).const_mul 2)).add
    ((integrable_heatKernel hs).mul_prod hu.integrable_sq)

/-- Exact quadratic difference identity on `L²(E)`:
`∫ u² - ∫∫ K_s(x - y) u(x) u(y) = (1 / 2) ∫ K_s(z) ∫ (u(x + z) - u(x))²` (`s > 0`). -/
theorem integral_sq_sub_integral_heatKernel_eq {s : ℝ} (hs : 0 < s) {u : E → ℝ}
    (hu : MemLp u 2 volume) :
    (∫ x : E, u x ^ 2) - (∫ x : E, ∫ y : E, heatKernel s (x - y) * u x * u y) =
      (1 / 2 : ℝ) * ∫ z : E, heatKernel s z * ∫ x : E, (u (x + z) - u x) ^ 2 := by
  have h1 := (integrable_heatKernel (E := E) hs).mul_prod hu.integrable_sq
  have h2 := integrable_heatKernel_mul_comp_add hs hu
  have h3 := integrable_heatKernel_mul_mul_comp_add hs hu
  have h23 : Integrable (fun p : E × E ↦ heatKernel s p.1 * u (p.2 + p.1) ^ 2 -
      2 * (heatKernel s p.1 * u p.2 * u (p.2 + p.1))) (volume.prod volume) :=
    h2.sub (h3.const_mul 2)
  have hI1 : ∫ p : E × E, heatKernel s p.1 * u p.2 ^ 2 ∂(volume.prod volume) = ∫ x, u x ^ 2 := by
    rw [integral_prod _ h1]
    simp_rw [integral_const_mul, integral_mul_const, integral_heatKernel hs, one_mul]
  have hI2 : ∫ p : E × E, heatKernel s p.1 * u (p.2 + p.1) ^ 2 ∂(volume.prod volume) =
      ∫ x : E, u x ^ 2 := by
    rw [integral_prod _ h2]
    simp_rw [integral_const_mul, integral_add_right_eq_self (fun x ↦ u x ^ 2), integral_mul_const,
      integral_heatKernel hs, one_mul]
  have hI3 : ∫ p : E × E, heatKernel s p.1 * u p.2 * u (p.2 + p.1) ∂(volume.prod volume) =
      ∫ x : E, ∫ y : E, heatKernel s (x - y) * u x * u y := by
    rw [integral_prod_symm _ h3]; refine integral_congr_ae (.of_forall fun x ↦ ?_); dsimp only
    rw [← integral_add_left_eq_self (μ := (volume : Measure E))
      (fun y ↦ heatKernel s (x - y) * u x * u y) x]
    exact integral_congr_ae (.of_forall fun z ↦ by
      dsimp only; rw [sub_add_cancel_left, heatKernel_neg])
  have h_eq : ∫ z : E, heatKernel s z * ∫ x : E, (u (x + z) - u x) ^ 2 =
      ((∫ p : E × E, heatKernel s p.1 * u (p.2 + p.1) ^ 2 ∂(volume.prod volume)) -
        2 * ∫ p : E × E, heatKernel s p.1 * u p.2 * u (p.2 + p.1) ∂(volume.prod volume)) +
        ∫ p : E × E, heatKernel s p.1 * u p.2 ^ 2 ∂(volume.prod volume) := by
    rw [show ∫ z : E, heatKernel s z * ∫ x : E, (u (x + z) - u x) ^ 2 =
        ∫ p : E × E, heatKernel s p.1 * (u (p.2 + p.1) - u p.2) ^ 2 ∂(volume.prod volume) by
      simp_rw [← integral_const_mul]
      exact (integral_prod _ (integrable_heatKernel_mul_diff_sq hs hu)).symm]
    rw [← integral_const_mul, ← integral_sub h2 (h3.const_mul 2), ← integral_add h23 h1]
    exact integral_congr_ae (.of_forall fun p ↦ by dsimp only; ring)
  rw [h_eq, hI1, hI2, hI3]; ring

end HeatKernelMoments

/-! ### 2. Heat-kernel Dirichlet energy upper bound on `W^{1,2}` -/

section DirichletUpperBound

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
  [MeasurableSpace E] [BorelSpace E]

private lemma sq_intervalIntegral_le_integral_sq {f : ℝ → ℝ} (hf : Continuous f) :
    (∫ t in (0 : ℝ)..1, f t) ^ 2 ≤ ∫ t in (0 : ℝ)..1, f t ^ 2 := by
  have hmem : MemLp (fun t ↦ |f t|) (ENNReal.ofReal 2) (volume.restrict (Ioc (0 : ℝ) 1)) := by
    rw [show ENNReal.ofReal 2 = 2 by norm_num,
      memLp_two_iff_integrable_sq hf.abs.aestronglyMeasurable]
    exact (hf.abs.pow 2).integrableOn_Icc.mono_set Ioc_subset_Icc_self
  have hc := integral_mul_le_Lp_mul_Lq_of_nonneg (μ := volume.restrict (Ioc (0 : ℝ) 1))
    Real.HolderConjugate.two_two (Eventually.of_forall fun t ↦ abs_nonneg (f t))
    (Eventually.of_forall fun _ ↦ zero_le_one) hmem (memLp_const 1)
  simp_rw [mul_one, show ∫ _ : ℝ in Ioc (0 : ℝ) 1, (1 : ℝ) ^ (2 : ℝ) = 1 by simp, Real.one_rpow,
    mul_one, Real.rpow_two, sq_abs, ← Real.sqrt_eq_rpow] at hc
  rw [intervalIntegral.integral_of_le zero_le_one, intervalIntegral.integral_of_le zero_le_one]
  have hnorm_le : |∫ x in Ioc (0 : ℝ) 1, f x| ≤ ∫ x in Ioc (0 : ℝ) 1, |f x| := by
    simpa [Real.norm_eq_abs] using norm_integral_le_integral_norm f
  exact ((pow_le_pow_left₀ (abs_nonneg _) hnorm_le 2).trans' (by rw [sq_abs])).trans
    ((pow_le_pow_left₀ (setIntegral_nonneg measurableSet_Ioc fun _ _ ↦ abs_nonneg _)
      hc 2).trans_eq (Real.sq_sqrt (setIntegral_nonneg measurableSet_Ioc fun _ _ ↦ sq_nonneg _)))

omit [MeasurableSpace E] [BorelSpace E] in
private lemma fderiv_eq_innerSL_gradient {f : E → ℝ} {x : E} :
    fderiv ℝ f x = innerSL ℝ (∇ f x) := by ext w; simp [inner_gradient_left]

private lemma heatKernel_dirichlet_le_testFunction {s : ℝ} (hs : 0 < s) (φ : 𝓓((⊤ : Opens E), ℝ)) :
    (1 / s) * ((∫ x : E, φ x ^ 2) - ∫ x : E, ∫ y : E, heatKernel s (x - y) * φ x * φ y) ≤
      ∫ x : E, ‖∇ (φ : E → ℝ) x‖ ^ 2 := by
  have hmem : MemLp (φ : E → ℝ) 2 volume :=
    memLp_univ_iff.1 (memLp_testFunction (mu := (volume : Measure E)) (Omega := ⊤) 2 φ)
  rw [integral_sq_sub_integral_heatKernel_eq hs hmem]
  have hpt (x z : E) :
      (φ (x + z) - φ x) ^ 2 ≤ ∫ t in (0 : ℝ)..1, ⟪∇ (φ : E → ℝ) (x + t • z), z⟫_ℝ ^ 2 := by
    have hderiv (t : ℝ) (_ : t ∈ uIcc (0 : ℝ) 1) :
        HasDerivAt (fun τ : ℝ ↦ φ (x + τ • z)) ⟪∇ (φ : E → ℝ) (x + t • z), z⟫_ℝ t := by
      have hcomp := ((φ.contDiff.differentiable (by simp) (x + t • z)).hasFDerivAt).comp_hasDerivAt
        t (by simpa using ((hasDerivAt_id t).smul_const z).const_add x :
          HasDerivAt (fun τ : ℝ ↦ x + τ • z) z t)
      simpa only [Function.comp_def, fderiv_eq_innerSL_gradient, innerSL_apply_apply] using hcomp
    have hcont : Continuous fun t : ℝ ↦ ⟪∇ (φ : E → ℝ) (x + t • z), z⟫_ℝ :=
      ((continuous_gradient_testFunction φ).comp
        (continuous_const.add (continuous_id.smul continuous_const))).inner continuous_const
    have hftc :=
      intervalIntegral.integral_eq_sub_of_hasDerivAt hderiv (hcont.intervalIntegrable 0 1)
    simp only [one_smul, zero_smul, add_zero] at hftc
    rw [← hftc]; exact sq_intervalIntegral_le_integral_sq hcont
  obtain ⟨R, hR⟩ := φ.hasCompactSupport.isBounded.subset_closedBall 0
  obtain ⟨Mg, hMg⟩ := (continuous_gradient_testFunction φ).norm.bddAbove_range_of_hasCompactSupport
    ((φ.hasCompactSupport.fderiv ℝ).comp_left (by simp)).norm
  have hgrad0 (y : E) (hy : y ∉ closedBall (0 : E) R) : ∇ (φ : E → ℝ) y = 0 := by
    by_contra hg; exact hy (hR (tsupport_fderiv_subset ℝ
      (subset_tsupport _ fun h0 ↦ hg (by simp [gradient, h0]))))
  have hint_prod (z : E) : Integrable (fun p : ℝ × E ↦ ⟪∇ (φ : E → ℝ) (p.2 + p.1 • z), z⟫_ℝ ^ 2)
      ((volume.restrict (Ioc (0 : ℝ) 1)).prod (volume : Measure E)) := by
    have : IsFiniteMeasure ((volume : Measure ℝ).restrict (Ioc (0 : ℝ) 1)) := ⟨by simp⟩
    refine ((integrable_const (1 : ℝ)).mul_prod ((continuousOn_const.integrableOn_compact
      (isCompact_closedBall (0 : E) (R + ‖z‖))).integrable_indicator
      measurableSet_closedBall : Integrable ((closedBall (0 : E) (R + ‖z‖)).indicator
        fun _ ↦ (Mg * ‖z‖) ^ 2) volume)).mono'
      ((((continuous_gradient_testFunction φ).comp (continuous_snd.add
        (continuous_fst.smul continuous_const))).inner continuous_const).pow
        2).aestronglyMeasurable ?_
    filter_upwards [(Measure.quasiMeasurePreserving_fst (μ := volume.restrict (Ioc (0 : ℝ) 1))
      (ν := (volume : Measure E))).ae (ae_restrict_mem measurableSet_Ioc)] with ⟨t, x⟩ ht
    rw [Real.norm_of_nonneg (sq_nonneg _), one_mul]
    by_cases hx : x ∈ closedBall (0 : E) (R + ‖z‖)
    · rw [indicator_of_mem hx, ← sq_abs]
      exact pow_le_pow_left₀ (abs_nonneg _) ((abs_real_inner_le_norm _ _).trans
        (mul_le_mul_of_nonneg_right (hMg (mem_range_self _)) (norm_nonneg _))) 2
    · have hx' : R + ‖z‖ < ‖x‖ := by simpa only [mem_closedBall_zero_iff, not_le] using hx
      have htz : ‖t • z‖ ≤ ‖z‖ := by
        rw [norm_smul, Real.norm_of_nonneg ht.1.le]
        exact mul_le_of_le_one_left (norm_nonneg _) ht.2
      have htri : ‖x‖ ≤ ‖x + t • z‖ + ‖t • z‖ := by
        simpa [add_neg_cancel_right] using norm_add_le (x + t • z) (-(t • z))
      rw [indicator_of_notMem hx, hgrad0 _ (by
        simpa [mem_closedBall_zero_iff, not_le] using show R < ‖x + t • z‖ by linarith),
        inner_zero_left, sq, mul_zero]
  have hint_x (z : E) : Integrable (fun x : E ↦ (φ (x + z) - φ x) ^ 2) :=
    (((φ.continuous.comp (continuous_id.add continuous_const)).sub φ.continuous).pow
      2).integrable_of_hasCompactSupport (((φ.hasCompactSupport.comp_homeomorph
        (Homeomorph.addRight z)).sub φ.hasCompactSupport).comp_left (sq_eq_zero_iff.2 rfl))
  have hstep1 (z : E) : ∫ x : E, (φ (x + z) - φ x) ^ 2 ≤ ∫ x : E, ⟪∇ (φ : E → ℝ) x, z⟫_ℝ ^ 2 := by
    calc ∫ x : E, (φ (x + z) - φ x) ^ 2
        ≤ ∫ x : E, ∫ t in (0 : ℝ)..1, ⟪∇ (φ : E → ℝ) (x + t • z), z⟫_ℝ ^ 2 :=
          integral_mono (hint_x z) (by simp_rw [intervalIntegral.integral_of_le zero_le_one]; exact
            (hint_prod z).integral_prod_right) fun x ↦ hpt x z
      _ = ∫ t in Ioc (0 : ℝ) 1, ∫ x : E, ⟪∇ (φ : E → ℝ) (x + t • z), z⟫_ℝ ^ 2 := by
          simp_rw [intervalIntegral.integral_of_le zero_le_one]
          exact (integral_prod_symm _ (hint_prod z)).symm.trans (integral_prod _ (hint_prod z))
      _ = ∫ x : E, ⟪∇ (φ : E → ℝ) x, z⟫_ℝ ^ 2 := by
          rw [setIntegral_congr_fun measurableSet_Ioc fun t _ ↦
            integral_add_right_eq_self (fun x ↦ ⟪∇ (φ : E → ℝ) x, z⟫_ℝ ^ 2) (t • z)]; simp
  have hint_zx : Integrable (fun p : E × E ↦ heatKernel s p.1 * ⟪∇ (φ : E → ℝ) p.2, p.1⟫_ℝ ^ 2)
      (volume.prod volume) := by
    have hz2 : Integrable (fun z : E ↦ ‖z‖ ^ 2 * heatKernel s z) := by
      simpa only [Real.rpow_two] using
        integrable_norm_rpow_mul_heatKernel (E := E) hs (by norm_num : (0 : ℝ) ≤ 2)
    refine (hz2.mul_prod (((continuous_gradient_testFunction φ).norm.pow
        2).integrable_of_hasCompactSupport
      (HasCompactSupport.of_support_subset_isCompact (isCompact_closedBall (0 : E) R)
        fun x hx ↦ by by_contra hxR; exact hx (by simp [hgrad0 x hxR])))).mono'
      (((contDiff_heatKernel (k := ⊤) s).continuous.comp continuous_fst).mul
        ((((continuous_gradient_testFunction φ).comp continuous_snd).inner
          continuous_fst).pow 2)).aestronglyMeasurable (.of_forall fun p ↦ ?_)
    rw [Real.norm_of_nonneg (mul_nonneg (heatKernel_pos hs p.1).le (sq_nonneg _))]
    dsimp only [Pi.pow_apply]
    nlinarith [heatKernel_pos hs p.1, inner_sq_le_norm_sq (∇ (φ : E → ℝ) p.2) p.1]
  have hstep23 : ∫ z : E, heatKernel s z * ∫ x : E, (φ (x + z) - φ x) ^ 2 ≤
      (2 * s) * ∫ x : E, ‖∇ (φ : E → ℝ) x‖ ^ 2 := by
    refine (integral_mono (by simpa only [integral_const_mul] using
      (integrable_heatKernel_mul_diff_sq hs hmem).integral_prod_left)
      (by simpa only [integral_const_mul] using hint_zx.integral_prod_left)
      fun z ↦ mul_le_mul_of_nonneg_left (hstep1 z) (heatKernel_pos hs z).le).trans_eq ?_
    rw [show (∫ z : E, heatKernel s z * ∫ x : E, ⟪∇ (φ : E → ℝ) x, z⟫_ℝ ^ 2) =
        ∫ x : E, ∫ z : E, heatKernel s z * ⟪∇ (φ : E → ℝ) x, z⟫_ℝ ^ 2 by
      simp_rw [← integral_const_mul]; exact integral_integral_swap hint_zx]
    simp_rw [integral_heatKernel_mul_inner_sq hs, integral_const_mul]
  calc (1 / s) * ((1 / 2 : ℝ) * ∫ z : E, heatKernel s z * ∫ x : E, (φ (x + z) - φ x) ^ 2)
      ≤ (1 / s) * ((1 / 2 : ℝ) * ((2 * s) * ∫ x : E, ‖∇ (φ : E → ℝ) x‖ ^ 2)) := by gcongr
    _ = ∫ x : E, ‖∇ (φ : E → ℝ) x‖ ^ 2 := by field_simp [hs.ne']

private lemma heatSemigroup_inner_eq {s : ℝ} (hs : 0 < s) {u : E → ℝ} (hu : MemLp u 2 volume) :
    ⟪hu.toLp u, heatSemigroup (by simp) ⟨s, hs.le⟩ (hu.toLp u)⟫_ℝ =
      ∫ x : E, ∫ y : E, heatKernel s (x - y) * u x * u y := by
  have ht : (⟨s, hs.le⟩ : ℝ≥0) ≠ 0 := fun h ↦ hs.ne' (congrArg NNReal.toReal h)
  rw [L2.inner_def]; refine integral_congr_ae ?_
  filter_upwards [hu.coeFn_toLp, heatSemigroup_ae_eq_convolution
    (E := E) (F := ℝ) (p := 2) (by simp) ht hu] with x hx1 hx2
  rw [hx1, hx2]; simp only [convolution_lsmul, smul_eq_mul, RCLike.inner_apply, conj_trivial]
  change (∫ t : E, heatKernel s t * u (x - t)) * u x = ∫ y : E, heatKernel s (x - y) * u x * u y
  rw [← integral_mul_const, ← integral_sub_left_eq_self (μ := (volume : Measure E))
    (fun y ↦ (heatKernel s y * u (x - y)) * u x) x]
  exact integral_congr_ae (.of_forall fun y ↦ by dsimp only; rw [sub_sub_cancel]; ring)

private def w1pValueToL2 (V : W1p (volume : Measure E) ⊤ 2) : Lp ℝ 2 (volume : Measure E) :=
  (memLp_univ_iff.1 (Lp.memLp (W1p.value V))).toLp (W1p.value V)

private lemma continuous_w1pValueToL2 : Continuous (w1pValueToL2 (E := E)) := by
  refine continuous_iff_continuousAt.2 fun U ↦ ?_
  rw [ContinuousAt, Lp.tendsto_Lp_iff_tendsto_eLpNorm']
  refine ((Lp.tendsto_Lp_iff_tendsto_eLpNorm' _ _).1
    (W1p.value.continuous.continuousAt (x := U))).congr fun V ↦ ?_
  rw [← eLpNorm_congr_ae (p := (2 : ℝ≥0∞)) (Lp.coeFn_sub (W1p.value V) (W1p.value U))]
  simp only [Opens.coe_top, Measure.restrict_univ]; refine eLpNorm_congr_ae ?_
  filter_upwards [ae_univ_iff.1 (Lp.coeFn_sub (W1p.value V) (W1p.value U)),
    (memLp_univ_iff.1 (Lp.memLp (W1p.value V))).coeFn_toLp,
    (memLp_univ_iff.1 (Lp.memLp (W1p.value U))).coeFn_toLp] with x hx1 hxV hxU
  simpa only [w1pValueToL2, Pi.sub_apply, hxV, hxU] using hx1

/-- **Heat-kernel Dirichlet energy upper bound on `W^{1,2}(E)`**: for `u ∈ L²(E)` with weak
derivative `D ∈ L²(E)` on `⊤` and `s > 0`, `(1 / s) * (∫ u² - ⟨u, K_s ⋆ u⟩) ≤ ∫ ‖D‖²`. -/
theorem heatKernel_dirichlet_le {s : ℝ} (hs : 0 < s) {u : E → ℝ} {D : E → E →L[ℝ] ℝ}
    (hu : MemLp u 2 volume) (hw : HasWeakFDerivOn volume ⊤ u D) (hD : MemLp D 2 volume) :
    (1 / s) * ((∫ x : E, u x ^ 2) - ∫ x : E, ∫ y : E, heatKernel s (x - y) * u x * u y) ≤
      ∫ x : E, ‖D x‖ ^ 2 := by
  obtain ⟨U, hUval, hUgrad⟩ := W1p.exists_value_gradient_ae_eq_of_hasWeakFDerivOn
    (memLp_univ_iff.2 hu) (memLp_univ_iff.2 hD) hw
  let lhs (V : W1p (volume : Measure E) ⊤ 2) : ℝ := (1 / s) * (‖w1pValueToL2 V‖ ^ 2 -
    ⟪w1pValueToL2 V, heatSemigroup (by simp) ⟨s, hs.le⟩ (w1pValueToL2 V)⟫_ℝ)
  have hlhs_eq (V) {w : E → ℝ} (hwm : MemLp w 2 volume)
      (hweq : (W1p.value V : E → ℝ) =ᵐ[volume] w) : lhs V = (1 / s) * ((∫ x : E, w x ^ 2) -
        ∫ x : E, ∫ y : E, heatKernel s (x - y) * w x * w y) := by
    have hv_eq : w1pValueToL2 V = hwm.toLp w := Lp.ext <| by
      filter_upwards [(memLp_univ_iff.1 (Lp.memLp (W1p.value V))).coeFn_toLp, hweq,
        hwm.coeFn_toLp] with x h1 h2 h3; simp [w1pValueToL2, h1, h2, h3]
    simp only [lhs, hv_eq, heatSemigroup_inner_eq hs hwm, ← Lp.integral_norm_sq_eq_norm_sq]
    congr 2; refine integral_congr_ae ?_
    filter_upwards [hwm.coeFn_toLp] with x hx; rw [hx, Real.norm_eq_abs, sq_abs]
  have hlhs_cont : Continuous lhs := continuous_const.mul ((continuous_norm.comp
    continuous_w1pValueToL2 |>.pow 2).sub (continuous_w1pValueToL2.inner ((heatSemigroup (E := E)
    (F := ℝ) (p := 2) (by simp) ⟨s, hs.le⟩).continuous.comp continuous_w1pValueToL2)))
  have hle_U : lhs U ≤ ‖W1p.gradient U‖ ^ 2 := by
    refine (W1p.denseRange_ofTestFunctionₗ_top (mu := (volume : Measure E)) (p := 2)
      (by simp)).induction_on U
      (isClosed_le hlhs_cont ((continuous_norm.comp W1p.gradient.continuous).pow 2)) fun φ ↦ ?_
    have hmemφ : MemLp (φ : E → ℝ) 2 volume :=
      memLp_univ_iff.1 (memLp_testFunction (mu := (volume : Measure E)) (Omega := ⊤) 2 φ)
    rw [hlhs_eq _ hmemφ (W1p.value_ofTestFunctionₗ_top_ae φ),
      W1p.norm_gradient_ofTestFunctionₗ_top_sq]
    simp_rw [fderiv_eq_innerSL_gradient, innerSL_apply_norm]
    exact heatKernel_dirichlet_le_testFunction hs φ
  rw [hlhs_eq U hu (ae_univ_iff.1 hUval),
    ← Lp.integral_norm_sq_eq_norm_sq] at hle_U
  refine hle_U.trans_eq ?_
  simp only [Opens.coe_top, Measure.restrict_univ]; refine integral_congr_ae ?_
  filter_upwards [ae_univ_iff.1 hUgrad] with x hx; rw [hx, LinearIsometryEquiv.norm_map]

end DirichletUpperBound

/-! ### 3. Weak-gradient existence from small-time heat-kernel bounds -/

section DirichletLowerBound

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
  [MeasurableSpace E] [BorelSpace E]

omit [MeasurableSpace E] [BorelSpace E] [FiniteDimensional ℝ E] in
private lemma norm_taylor_remainder_testFunction (Φ : 𝓓((⊤ : Opens E), E)) :
    ∃ L : ℝ, 0 ≤ L ∧ ∀ x z : E, ‖Φ (x - z) - Φ x + fderiv ℝ (Φ : E → E) x z‖ ≤ L * ‖z‖ ^ 2 := by
  have hdiffΦ : Differentiable ℝ (Φ : E → E) := Φ.contDiff.differentiable (by simp)
  have hcd2 : ContDiff ℝ 1 (fderiv ℝ (Φ : E → E)) := Φ.contDiff.fderiv_right (m := 1) (by simp)
  obtain ⟨L, hL⟩ := (hcd2.continuous_fderiv one_ne_zero).norm.bddAbove_range_of_hasCompactSupport
    ((Φ.hasCompactSupport.fderiv ℝ).fderiv ℝ).norm
  have hL0 : 0 ≤ L := (norm_nonneg _).trans (hL (mem_range_self 0))
  refine ⟨L, hL0, fun x z ↦ ?_⟩
  let A : E →L[ℝ] E := fderiv ℝ (Φ : E → E) x
  have hderiv : ∀ y ∈ closedBall x ‖z‖, ‖fderiv ℝ ((Φ : E → E) - (A : E → E)) y‖ ≤ L * ‖z‖ :=
    fun y hy ↦ by
      rw [((hdiffΦ y).hasFDerivAt.sub A.hasFDerivAt).fderiv]
      exact (convex_univ.norm_image_sub_le_of_norm_fderiv_le
        (fun w _ ↦ hcd2.differentiable one_ne_zero w) (fun w _ ↦ hL (mem_range_self w))
        (mem_univ x) (mem_univ y)).trans (mul_le_mul_of_nonneg_left
          (mem_closedBall_iff_norm.1 hy) hL0)
  have hmv := (convex_closedBall x ‖z‖).norm_image_sub_le_of_norm_fderiv_le
    (fun y _ ↦ (hdiffΦ y).sub A.differentiableAt) hderiv (mem_closedBall_self (norm_nonneg z))
    (by rw [mem_closedBall, dist_eq_norm, sub_sub_cancel_left, norm_neg])
  rw [show ((Φ : E → E) - (A : E → E)) (x - z) - ((Φ : E → E) - (A : E → E)) x =
      Φ (x - z) - Φ x + A z by simp; abel, sub_sub_cancel_left, norm_neg] at hmv
  exact hmv.trans_eq (by ring)

private lemma integrable_heatKernel_mul_inner_testFunction_sq {s : ℝ} (hs : 0 < s)
    (Φ : 𝓓((⊤ : Opens E), E)) :
    Integrable (fun p : E × E ↦ heatKernel s p.1 * ⟪Φ p.2, p.1⟫_ℝ ^ 2) (volume.prod volume) := by
  have hm : AEStronglyMeasurable (fun p : E × E ↦ heatKernel s p.1 * ⟪Φ p.2, p.1⟫_ℝ ^ 2)
      (volume.prod volume) := (((contDiff_heatKernel (k := ⊤) s).continuous.comp
        continuous_fst).mul (((Φ.continuous.comp continuous_snd).inner continuous_fst).pow
        2)).aestronglyMeasurable
  have h1 : Integrable (fun z : E ↦ ‖z‖ ^ 2 * heatKernel s z) := by
    simpa only [Real.rpow_two] using
      integrable_norm_rpow_mul_heatKernel (E := E) hs (by norm_num : (0 : ℝ) ≤ 2)
  have h2 : Integrable (fun x : E ↦ ‖Φ x‖ ^ 2) := (Φ.continuous.norm.pow
    2).integrable_of_hasCompactSupport (Φ.hasCompactSupport.norm.comp_left (sq_eq_zero_iff.2 rfl))
  refine (h1.mul_prod h2).mono' hm (.of_forall fun p ↦ ?_)
  rw [Real.norm_of_nonneg (mul_nonneg (heatKernel_pos hs p.1).le (sq_nonneg _))]
  nlinarith [heatKernel_pos hs p.1, inner_sq_le_norm_sq (Φ p.2) p.1]

private lemma integrable_heatKernel_mul_v_inner {s : ℝ} (hs : 0 < s) {v : E → ℝ}
    (hv : MemLp v 2 volume) (Φ : 𝓓((⊤ : Opens E), E)) :
    Integrable (fun p : E × E ↦ heatKernel s p.1 * (v p.2 * ⟪Φ p.2, p.1⟫_ℝ))
      (volume.prod volume) :=
  integrable_heatKernel_mul_of_sq hs
    (hv.aestronglyMeasurable.comp_quasiMeasurePreserving Measure.quasiMeasurePreserving_snd)
    ((Φ.continuous.comp continuous_snd).inner continuous_fst).aestronglyMeasurable
    ((integrable_heatKernel hs).mul_prod hv.integrable_sq)
    (integrable_heatKernel_mul_inner_testFunction_sq hs Φ)

private lemma integrable_heatKernel_mul_v_add_inner {s : ℝ} (hs : 0 < s) {v : E → ℝ}
    (hv : MemLp v 2 volume) (Φ : 𝓓((⊤ : Opens E), E)) :
    Integrable (fun p : E × E ↦ heatKernel s p.1 * (v (p.2 + p.1) * ⟪Φ p.2, p.1⟫_ℝ))
      (volume.prod volume) :=
  integrable_heatKernel_mul_of_sq hs ((hv.aestronglyMeasurable.comp_quasiMeasurePreserving
    Measure.quasiMeasurePreserving_snd).comp_quasiMeasurePreserving
      (measurePreserving_shearAddEquiv (E := E)).quasiMeasurePreserving)
    ((Φ.continuous.comp continuous_snd).inner continuous_fst).aestronglyMeasurable
    (integrable_heatKernel_mul_comp_add hs hv)
    (integrable_heatKernel_mul_inner_testFunction_sq hs Φ)

private def dirichletPairing (s : ℝ) (v : E → ℝ) (Φ : 𝓓((⊤ : Opens E), E)) : ℝ :=
  (1 / (2 * s)) * ∫ z : E, heatKernel s z * ∫ x : E, (v (x + z) - v x) * ⟪Φ x, z⟫_ℝ

private lemma abs_dirichletPairing_le {s : ℝ} (hs : 0 < s) {v : E → ℝ} (hv : MemLp v 2 volume)
    {C : ℝ} (hb : (1 / s) * ((∫ x : E, v x ^ 2) -
      ∫ x : E, ∫ y : E, heatKernel s (x - y) * v x * v y) ≤ C) (Φ : 𝓓((⊤ : Opens E), E)) :
    |dirichletPairing s v Φ| ≤ √C * √(∫ x : E, ‖Φ x‖ ^ 2) := by
  have hv_int := integrable_heatKernel_mul_diff_sq hs hv
  have hΦ_int := integrable_heatKernel_mul_inner_testFunction_sq hs Φ
  have hprod_int : Integrable (fun p : E × E ↦
      heatKernel s p.1 * ((v (p.2 + p.1) - v p.2) * ⟪Φ p.2, p.1⟫_ℝ)) (volume.prod volume) :=
    ((integrable_heatKernel_mul_v_add_inner hs hv Φ).sub
      (integrable_heatKernel_mul_v_inner hs hv Φ)).congr (.of_forall fun p ↦ by simp; ring)
  let f : E × E → ℝ := fun p ↦ √(heatKernel s p.1) * |v (p.2 + p.1) - v p.2|
  let g : E × E → ℝ := fun p ↦ √(heatKernel s p.1) * |⟪Φ p.2, p.1⟫_ℝ|
  have hf2 (p : E × E) : f p ^ 2 = heatKernel s p.1 * (v (p.2 + p.1) - v p.2) ^ 2 := by
    simp only [f, mul_pow, Real.sq_sqrt (heatKernel_pos hs p.1).le, sq_abs]
  have hg2 (p : E × E) : g p ^ 2 = heatKernel s p.1 * ⟪Φ p.2, p.1⟫_ℝ ^ 2 := by
    simp only [g, mul_pow, Real.sq_sqrt (heatKernel_pos hs p.1).le, sq_abs]
  have hf_mem : MemLp f (ENNReal.ofReal 2) (volume.prod volume) := by
    rw [show ENNReal.ofReal 2 = 2 by norm_num, memLp_two_iff_integrable_sq]
    · simpa only [hf2] using hv_int
    · exact ((contDiff_heatKernel (k := ⊤) s).continuous.comp
        continuous_fst).sqrt.aestronglyMeasurable.mul (continuous_abs.comp_aestronglyMeasurable
        (((hv.aestronglyMeasurable.comp_quasiMeasurePreserving
          Measure.quasiMeasurePreserving_snd).comp_quasiMeasurePreserving
          (measurePreserving_shearAddEquiv (E := E)).quasiMeasurePreserving).sub
          (hv.aestronglyMeasurable.comp_quasiMeasurePreserving Measure.quasiMeasurePreserving_snd)))
  have hg_mem : MemLp g (ENNReal.ofReal 2) (volume.prod volume) := by
    rw [show ENNReal.ofReal 2 = 2 by norm_num, memLp_two_iff_integrable_sq]
    · simpa only [hg2] using hΦ_int
    · exact (((contDiff_heatKernel (k := ⊤) s).continuous.comp continuous_fst).sqrt.mul
        ((Φ.continuous.comp continuous_snd).inner continuous_fst).abs).aestronglyMeasurable
  have hcs := integral_mul_le_Lp_mul_Lq_of_nonneg (μ := volume.prod volume)
    Real.HolderConjugate.two_two (Eventually.of_forall fun _ ↦ mul_nonneg (Real.sqrt_nonneg _)
      (abs_nonneg _)) (Eventually.of_forall fun _ ↦ mul_nonneg (Real.sqrt_nonneg _) (abs_nonneg _))
    hf_mem hg_mem
  have hI_le : |dirichletPairing s v Φ| ≤ (1 / (2 * s)) * ∫ p, f p * g p ∂(volume.prod volume) := by
    rw [dirichletPairing, abs_mul, abs_of_nonneg (by positivity)]
    refine mul_le_mul_of_nonneg_left ?_ (by positivity)
    rw [show ∫ z : E, heatKernel s z * ∫ x : E, (v (x + z) - v x) * ⟪Φ x, z⟫_ℝ =
        ∫ p : E × E, heatKernel s p.1 * ((v (p.2 + p.1) - v p.2) * ⟪Φ p.2, p.1⟫_ℝ)
          ∂(volume.prod volume) by
      simp_rw [← integral_const_mul]; exact (integral_prod _ hprod_int).symm]
    refine (Real.norm_eq_abs _ ▸ norm_integral_le_integral_norm _).trans_eq
      (integral_congr_ae (.of_forall fun p ↦ ?_))
    dsimp only [f, g]
    rw [Real.norm_eq_abs, abs_mul, abs_mul, abs_of_nonneg (heatKernel_pos hs p.1).le]
    nth_rw 1 [← Real.mul_self_sqrt (heatKernel_pos hs p.1).le]; ring
  have hf_int_eq : (∫ p, f p ^ (2 : ℝ) ∂(volume.prod volume)) ^ (1 / (2 : ℝ)) ≤ √(2 * s * C) := by
    have heq : ∫ p, f p ^ (2 : ℝ) ∂(volume.prod volume) = 2 * s * ((1 / s) *
        ((∫ x : E, v x ^ 2) - ∫ x : E, ∫ y : E, heatKernel s (x - y) * v x * v y)) := by
      simp_rw [Real.rpow_two, hf2, integral_prod _ hv_int, integral_const_mul]
      rw [← (integral_sq_sub_integral_heatKernel_eq hs hv).symm]; field_simp [hs.ne']
    rw [heq, ← Real.sqrt_eq_rpow]
    exact Real.sqrt_le_sqrt (mul_le_mul_of_nonneg_left hb (by positivity))
  have hg_int_eq : (∫ p, g p ^ (2 : ℝ) ∂(volume.prod volume)) ^ (1 / (2 : ℝ)) =
      √(2 * s * ∫ x : E, ‖Φ x‖ ^ 2) := by
    rw [show ∫ p, g p ^ (2 : ℝ) ∂(volume.prod volume) = 2 * s * ∫ x : E, ‖Φ x‖ ^ 2 by
      simp_rw [Real.rpow_two, hg2]; rw [integral_prod_symm _ hΦ_int]
      simp_rw [integral_heatKernel_mul_inner_sq hs (Φ _), integral_const_mul], ← Real.sqrt_eq_rpow]
  refine (hI_le.trans (mul_le_mul_of_nonneg_left hcs (by positivity))).trans
    ((mul_le_mul_of_nonneg_left (mul_le_mul hf_int_eq hg_int_eq.le (by positivity)
      (by positivity)) (by positivity)).trans_eq ?_)
  rw [Real.sqrt_mul (by positivity) C, Real.sqrt_mul (by positivity) (∫ x : E, ‖Φ x‖ ^ 2),
    show (1 / (2 * s)) * (√(2 * s) * √C * (√(2 * s) * √(∫ x : E, ‖Φ x‖ ^ 2))) =
      (1 / (2 * s)) * ((√(2 * s) * √(2 * s)) * (√C * √(∫ x : E, ‖Φ x‖ ^ 2))) by ring,
    Real.mul_self_sqrt (by positivity)]
  field_simp [hs.ne']

private lemma dirichletPairing_eq_integral_v_mul {s : ℝ} (hs : 0 < s) {v : E → ℝ}
    (hv : MemLp v 2 volume) (Φ : 𝓓((⊤ : Opens E), E)) : dirichletPairing s v Φ =
      ∫ x : E, v x * ((1 / (2 * s)) * ∫ z : E, heatKernel s z * ⟪Φ (x - z) - Φ x, z⟫_ℝ) := by
  have h1 := integrable_heatKernel_mul_v_add_inner hs hv Φ
  have h2 := integrable_heatKernel_mul_v_inner hs hv Φ
  have h1' : Integrable (fun p : E × E ↦ heatKernel s p.1 * (v p.2 * ⟪Φ (p.2 - p.1), p.1⟫_ℝ))
      (volume.prod volume) :=
    ((measurePreserving_shearAddEquiv (E := E)).integrable_comp_emb
      shearAddEquiv.measurableEmbedding).1 (by
      simpa only [Function.comp_def, shearAddEquiv, MeasurableEquiv.coe_mk, Equiv.coe_fn_mk,
        add_sub_cancel_right] using h1)
  have hsub : Integrable (fun p : E × E ↦
      heatKernel s p.1 * (v p.2 * ⟪Φ (p.2 - p.1) - Φ p.2, p.1⟫_ℝ)) (volume.prod volume) :=
    (h1'.sub h2).congr (.of_forall fun p ↦ by dsimp only [Pi.sub_apply]; rw [inner_sub_left]; ring)
  have hI1 : ∫ p : E × E, heatKernel s p.1 * (v (p.2 + p.1) * ⟪Φ p.2, p.1⟫_ℝ)
      ∂(volume.prod volume) = ∫ p : E × E, heatKernel s p.1 *
      (v p.2 * ⟪Φ (p.2 - p.1), p.1⟫_ℝ) ∂(volume.prod volume) :=
    (integral_congr_ae (.of_forall fun p ↦ by
      dsimp only [shearAddEquiv, MeasurableEquiv.coe_mk, Equiv.coe_fn_mk]
      rw [add_sub_cancel_right])).trans ((measurePreserving_shearAddEquiv (E := E)).integral_comp'
        (fun q : E × E ↦ heatKernel s q.1 * (v q.2 * ⟪Φ (q.2 - q.1), q.1⟫_ℝ)))
  have hprod_diff : Integrable (fun p : E × E ↦
      heatKernel s p.1 * ((v (p.2 + p.1) - v p.2) * ⟪Φ p.2, p.1⟫_ℝ)) (volume.prod volume) :=
    (h1.sub h2).congr (.of_forall fun p ↦ by dsimp only [Pi.sub_apply]; ring)
  rw [dirichletPairing]
  have hswap : ∫ z : E, heatKernel s z * ∫ x : E, (v (x + z) - v x) * ⟪Φ x, z⟫_ℝ =
      ∫ p : E × E, heatKernel s p.1 * (v p.2 * ⟪Φ (p.2 - p.1) - Φ p.2, p.1⟫_ℝ)
        ∂(volume.prod volume) := by
    simp_rw [← integral_const_mul]; rw [← integral_prod _ hprod_diff]
    rw [show (fun p : E × E ↦ heatKernel s p.1 * ((v (p.2 + p.1) - v p.2) * ⟪Φ p.2, p.1⟫_ℝ)) =
        fun p ↦ heatKernel s p.1 * (v (p.2 + p.1) * ⟪Φ p.2, p.1⟫_ℝ) -
        heatKernel s p.1 * (v p.2 * ⟪Φ p.2, p.1⟫_ℝ) from funext fun p ↦ by ring,
      integral_sub h1 h2, hI1, ← integral_sub h1' h2]
    exact integral_congr_ae (.of_forall fun p ↦ by dsimp only; simp only [inner_sub_left]; ring)
  rw [hswap, integral_prod_symm _ hsub, ← integral_const_mul]
  refine integral_congr_ae (.of_forall fun x ↦ ?_)
  simp_rw [show ∀ z : E, heatKernel s z * (v x * ⟪Φ (x - z) - Φ x, z⟫_ℝ) =
    v x * (heatKernel s z * ⟪Φ (x - z) - Φ x, z⟫_ℝ) from fun z ↦ by ring, integral_const_mul]; ring

private lemma integrable_heatKernel_mul_norm_sub_sq {t : ℝ} (ht : 0 < t)
    (Φ : 𝓓((⊤ : Opens E), E)) :
    Integrable (fun p : E × E ↦ heatKernel t p.1 * ‖Φ (p.2 - p.1)‖ ^ 2) (volume.prod volume) :=
  ((measurePreserving_shearAddEquiv (E := E)).symm.integrable_comp_emb
    shearAddEquiv.symm.measurableEmbedding).2 ((integrable_heatKernel ht).mul_prod
      ((Φ.continuous.norm.pow 2).integrable_of_hasCompactSupport
        (Φ.hasCompactSupport.norm.comp_left (sq_eq_zero_iff.2 rfl))))

private lemma integral_heatKernel_mul_norm_sq_le {t : ℝ} (ht : 0 < t)
    (Φ : 𝓓((⊤ : Opens E), E)) (x : E) :
    (∫ z : E, heatKernel t z * ‖Φ (x - z)‖) ^ 2 ≤ ∫ z : E, heatKernel t z * ‖Φ (x - z)‖ ^ 2 := by
  have h2 : (ENNReal.ofReal 2 : ℝ≥0∞) = 2 := by norm_num
  have hf_m : MemLp (fun z : E ↦ √(heatKernel t z)) (ENNReal.ofReal 2) volume := by
    rw [h2, memLp_two_iff_integrable_sq
      ((contDiff_heatKernel (k := ⊤) t).continuous.sqrt).aestronglyMeasurable]
    simpa only [Real.sq_sqrt (heatKernel_pos ht _).le] using integrable_heatKernel (E := E) ht
  have hgm_sm : AEStronglyMeasurable (fun z : E ↦ √(heatKernel t z) * ‖Φ (x - z)‖) volume :=
    ((contDiff_heatKernel (k := ⊤) t).continuous.sqrt.mul
      (Φ.continuous.comp (continuous_const.sub continuous_id)).norm).aestronglyMeasurable
  have hg_m : MemLp (fun z : E ↦ √(heatKernel t z) * ‖Φ (x - z)‖) (ENNReal.ofReal 2) volume := by
    rw [h2, memLp_two_iff_integrable_sq hgm_sm]
    simp_rw [mul_pow, Real.sq_sqrt (heatKernel_pos ht _).le]
    exact ((contDiff_heatKernel (k := ⊤) t).continuous.mul ((Φ.continuous.comp
      (continuous_const.sub continuous_id)).norm.pow 2)).integrable_of_hasCompactSupport
      ((Φ.hasCompactSupport.comp_homeomorph (Homeomorph.subLeft x)).norm.comp_left
        (sq_eq_zero_iff.2 rfl)).mul_left
  have hc := integral_mul_le_Lp_mul_Lq_of_nonneg (μ := volume) Real.HolderConjugate.two_two
    (Eventually.of_forall fun _ ↦ Real.sqrt_nonneg _)
    (Eventually.of_forall fun _ ↦ mul_nonneg (Real.sqrt_nonneg _) (norm_nonneg _)) hf_m hg_m
  simp_rw [Real.rpow_two, Real.sq_sqrt (heatKernel_pos ht _).le, integral_heatKernel ht,
    Real.one_rpow, one_mul, ← mul_assoc, Real.mul_self_sqrt (heatKernel_pos ht _).le,
    ← Real.sqrt_eq_rpow] at hc
  refine (pow_le_pow_left₀ (integral_nonneg fun z ↦
    mul_nonneg (heatKernel_pos ht z).le (norm_nonneg _)) hc 2).trans_eq ?_
  rw [Real.sq_sqrt (integral_nonneg fun _ ↦ sq_nonneg _)]
  exact integral_congr_ae (.of_forall fun z ↦ by
    dsimp only; rw [mul_pow, Real.sq_sqrt (heatKernel_pos ht z).le])

private lemma tendsto_dirichletPairing {v : E → ℝ} (hv : MemLp v 2 volume)
    (Φ : 𝓓((⊤ : Opens E), E)) : Tendsto (fun s ↦ dirichletPairing s v Φ) (𝓝[>] 0)
      (𝓝 (- ∫ x : E, v x * TestFunction.divergenceCLM Φ x)) := by
  let g (s : ℝ) (x : E) : ℝ := (1 / (2 * s)) * ∫ z : E, heatKernel s z * ⟪Φ (x - z) - Φ x, z⟫_ℝ
  let g₀ (x : E) : ℝ := - TestFunction.divergenceCLM Φ x
  obtain ⟨L, hL0, hL⟩ := norm_taylor_remainder_testFunction Φ
  obtain ⟨R, hR⟩ := Φ.hasCompactSupport.isBounded.subset_closedBall 0
  obtain ⟨M, hM⟩ := Φ.continuous.norm.bddAbove_range_of_hasCompactSupport Φ.hasCompactSupport.norm
  obtain ⟨C₃, _, hC₃⟩ := exists_norm_rpow_mul_heatKernel_le (E := E) (by norm_num : (0 : ℝ) ≤ 3)
  obtain ⟨C₄, _, hC₄⟩ := exists_norm_rpow_mul_heatKernel_le (E := E) (by norm_num : (0 : ℝ) ≤ 4)
  have hint1 (s : ℝ) (hs : 0 < s) (x : E) :
      Integrable (fun z : E ↦ heatKernel s z * ⟪Φ (x - z) - Φ x, z⟫_ℝ) := by
    refine ((integrable_norm_rpow_mul_heatKernel (E := E) hs (by norm_num : (0 : ℝ) ≤ 1)).const_mul
      (2 * M)).mono' (((contDiff_heatKernel (k := ⊤) s).continuous.mul (((Φ.continuous.comp
      (continuous_const.sub continuous_id)).sub continuous_const).inner
      continuous_id)).aestronglyMeasurable) (.of_forall fun z ↦ ?_)
    have h2M : ‖Φ (x - z)‖ + ‖Φ x‖ ≤ 2 * M := by
      linarith [hM (mem_range_self (x - z)), hM (mem_range_self x)]
    rw [Real.norm_eq_abs, abs_mul, abs_of_nonneg (heatKernel_pos hs z).le, Real.rpow_one]
    exact (mul_le_mul_of_nonneg_left ((abs_real_inner_le_norm _ _).trans (mul_le_mul_of_nonneg_right
      ((norm_sub_le _ _).trans h2M) (norm_nonneg z))) (heatKernel_pos hs z).le).trans_eq (by ring)
  have hball_bd (s : ℝ) (hs : 0 < s) (x : E) : |g s x - g₀ x| ≤ (L * C₃ / 2) * √s := by
    have hdiv : g₀ x =
        -((1 / (2 * s)) * ∫ z : E, heatKernel s z * ⟪fderiv ℝ (Φ : E → E) x z, z⟫_ℝ) := by
      dsimp only [g₀]; rw [TestFunction.divergenceCLM_apply, integral_heatKernel_mul_inner_clm hs]
      field_simp [hs.ne']
    have hint2 : Integrable (fun z : E ↦ heatKernel s z * ⟪fderiv ℝ (Φ : E → E) x z, z⟫_ℝ) := by
      refine ((integrable_norm_rpow_mul_heatKernel (E := E) hs
          (by norm_num : (0 : ℝ) ≤ 2)).const_mul ‖fderiv ℝ (Φ : E → E) x‖).mono'
        (((contDiff_heatKernel (k := ⊤) s).continuous.mul
        ((fderiv ℝ (Φ : E → E) x).continuous.inner continuous_id)).aestronglyMeasurable)
        (.of_forall fun z ↦ ?_)
      rw [Real.norm_eq_abs, abs_mul, abs_of_nonneg (heatKernel_pos hs z).le, Real.rpow_two]
      nlinarith [mul_le_mul_of_nonneg_left ((abs_real_inner_le_norm _ _).trans
        (mul_le_mul_of_nonneg_right (ContinuousLinearMap.le_opNorm (fderiv ℝ (Φ : E → E) x) z)
          (norm_nonneg z))) (heatKernel_pos hs z).le]
    rw [show g s x - g₀ x = (1 / (2 * s)) *
        ∫ z : E, heatKernel s z * ⟪Φ (x - z) - Φ x + fderiv ℝ (Φ : E → E) x z, z⟫_ℝ by
      dsimp only [g]; rw [hdiv, sub_neg_eq_add, ← mul_add, ← integral_add (hint1 s hs x) hint2]
      congr 2; ext z; rw [inner_add_left]; ring, abs_mul, abs_of_nonneg (by positivity)]
    have hnorm_le : |∫ z : E, heatKernel s z * ⟪Φ (x - z) - Φ x + fderiv ℝ (Φ : E → E) x z, z⟫_ℝ| ≤
        ∫ z : E, (L * C₃ * s ^ ((3 : ℝ) / 2)) * heatKernel (2 * s) z := by
      refine (Real.norm_eq_abs _ ▸ norm_integral_le_integral_norm _).trans (integral_mono
        (((hint1 s hs x).add hint2).congr (.of_forall fun z ↦ by
          simp [inner_add_left]; ring) |>.norm)
        ((integrable_heatKernel (by positivity)).const_mul _) fun z ↦ ?_)
      rw [Real.norm_eq_abs, abs_mul, abs_of_nonneg (heatKernel_pos hs z).le]
      have h3 : ‖z‖ ^ 2 * ‖z‖ = ‖z‖ ^ (3 : ℝ) := by
        rw [show (3 : ℝ) = (3 : ℕ) by norm_num, Real.rpow_natCast]; ring
      have hbd : heatKernel s z * |⟪Φ (x - z) - Φ x + fderiv ℝ (Φ : E → E) x z, z⟫_ℝ| ≤
          L * (‖z‖ ^ (3 : ℝ) * heatKernel s z) := by
        rw [← h3]; linarith [mul_le_mul_of_nonneg_left ((abs_real_inner_le_norm _ _).trans
          (mul_le_mul_of_nonneg_right (hL x z) (norm_nonneg z))) (heatKernel_pos hs z).le]
      exact hbd.trans ((mul_le_mul_of_nonneg_left (hC₃ s hs z) hL0).trans_eq (by ring))
    refine (mul_le_mul_of_nonneg_left hnorm_le (by positivity)).trans_eq ?_
    rw [integral_const_mul, integral_heatKernel (mul_pos two_pos hs), mul_one,
      show (3 : ℝ) / 2 = 1 + 1 / 2 by norm_num, Real.rpow_add hs, Real.rpow_one,
      ← Real.sqrt_eq_rpow]; field_simp [hs.ne']
  have hout_bd (s : ℝ) (hs : 0 < s) (x : E) (hx : x ∉ closedBall (0 : E) (R + 1)) :
      |g s x - g₀ x| ≤ (C₄ / 2) * s * ∫ z : E, heatKernel (2 * s) z * ‖Φ (x - z)‖ := by
    have hx_gt : R + 1 < ‖x‖ := by simpa only [mem_closedBall_zero_iff, not_le] using hx
    have hΦx : Φ x = 0 := image_eq_zero_of_notMem_tsupport fun h ↦
      hx_gt.not_ge (by linarith [mem_closedBall_zero_iff.1 (hR h)])
    have hfΦx : fderiv ℝ (Φ : E → E) x = 0 := by
      by_contra hne
      linarith [mem_closedBall_zero_iff.1 (hR (tsupport_fderiv_subset ℝ (subset_tsupport _ hne)))]
    dsimp only [g, g₀]; rw [TestFunction.divergenceCLM_apply, hfΦx,
      ContinuousLinearMap.toLinearMap_zero, map_zero, neg_zero, sub_zero, abs_mul,
      abs_of_nonneg (by positivity)]
    have hint_rhs : Integrable (fun z : E ↦ C₄ * s ^ 2 * heatKernel (2 * s) z * ‖Φ (x - z)‖) :=
      ((continuous_const.mul (contDiff_heatKernel (k := ⊤) (2 * s)).continuous).mul
        (Φ.continuous.comp (continuous_const.sub
          continuous_id)).norm).integrable_of_hasCompactSupport
        (Φ.hasCompactSupport.comp_homeomorph (Homeomorph.subLeft x)).norm.mul_left
    have hnorm_le : |∫ z : E, heatKernel s z * ⟪Φ (x - z) - Φ x, z⟫_ℝ| ≤
        ∫ z : E, C₄ * s ^ 2 * heatKernel (2 * s) z * ‖Φ (x - z)‖ := by
      refine (Real.norm_eq_abs _ ▸ norm_integral_le_integral_norm _).trans
        (integral_mono (hint1 s hs x).norm hint_rhs fun z ↦ ?_)
      rw [hΦx, sub_zero, Real.norm_eq_abs, abs_mul, abs_of_nonneg (heatKernel_pos hs z).le]
      by_cases hxz : Φ (x - z) = 0
      · simp only [hxz, inner_zero_left, abs_zero, mul_zero, norm_zero]; positivity
      · have hnorm_xz : ‖x - z‖ ≤ R := mem_closedBall_zero_iff.1 (hR (subset_tsupport _ hxz))
        have htri : ‖x‖ ≤ ‖x - z‖ + ‖z‖ := by simpa [sub_add_cancel] using norm_add_le (x - z) z
        have h4 : ‖z‖ ≤ ‖z‖ ^ (4 : ℝ) := by
          rw [show (4 : ℝ) = (4 : ℕ) by norm_num, Real.rpow_natCast]
          simpa using pow_le_pow_right₀ (show (1 : ℝ) ≤ ‖z‖ by linarith) (by norm_num : 1 ≤ 4)
        have h_est : heatKernel s z * |⟪Φ (x - z), z⟫_ℝ| ≤
            (‖z‖ ^ (4 : ℝ) * heatKernel s z) * ‖Φ (x - z)‖ := by
          refine (mul_le_mul_of_nonneg_left (abs_real_inner_le_norm _ _)
            (heatKernel_pos hs z).le).trans ?_
          rw [mul_comm ‖Φ (x - z)‖ ‖z‖, ← mul_assoc, mul_comm (heatKernel s z) ‖z‖]
          gcongr; exact (heatKernel_pos hs z).le
        exact h_est.trans ((mul_le_mul_of_nonneg_right (hC₄ s hs z) (norm_nonneg _)).trans_eq
          (by rw [show (4 : ℝ) / 2 = (2 : ℕ) by norm_num, Real.rpow_natCast]))
    refine (mul_le_mul_of_nonneg_left hnorm_le (by positivity)).trans_eq ?_
    simp_rw [mul_assoc (C₄ * s ^ 2), integral_const_mul]; field_simp [hs.ne']
  have hdiv_mem : MemLp g₀ 2 volume :=
    (TestFunction.divergenceCLM Φ).continuous.memLp_of_hasCompactSupport
      (TestFunction.divergenceCLM Φ).hasCompactSupport |>.neg
  have hg_memLp (s : ℝ) (hs : 0 < s) : MemLp (fun x : E ↦ g s x - g₀ x) 2 volume := by
    have hm_c : AEStronglyMeasurable (fun x ↦ ∫ z : E, heatKernel (2 * s) z * ‖Φ (x - z)‖) volume :=
      (((contDiff_heatKernel (k := ⊤) (2 * s)).continuous.comp continuous_snd).mul
        (Φ.continuous.comp (continuous_fst.sub continuous_snd)).norm).aestronglyMeasurable
        |>.integral_prod_right'
    have hconv_mem : MemLp (fun x : E ↦ ∫ z : E, heatKernel (2 * s) z * ‖Φ (x - z)‖) 2 volume :=
      (memLp_two_iff_integrable_sq hm_c).2 (((integrable_heatKernel_mul_norm_sub_sq
        (mul_pos two_pos hs) Φ).integral_prod_right).mono' (hm_c.pow 2) (.of_forall fun x ↦ by
          rw [Real.norm_of_nonneg (sq_nonneg _)]
          exact integral_heatKernel_mul_norm_sq_le (mul_pos two_pos hs) Φ x))
    have hm_g : AEStronglyMeasurable (fun x : E ↦ g s x - g₀ x) volume :=
      ((((contDiff_heatKernel (k := ⊤) s).continuous.comp continuous_snd).mul (((Φ.continuous.comp
        (continuous_fst.sub continuous_snd)).sub (Φ.continuous.comp continuous_fst)).inner
        continuous_snd)).aestronglyMeasurable.integral_prod_right'.const_mul (1 / (2 * s))).sub
        hdiv_mem.aestronglyMeasurable
    refine ((memLp_indicator_const 2 measurableSet_closedBall.nullMeasurableSet
      ((L * C₃ / 2) * √s) (Or.inr (isCompact_closedBall (0 : E) (R + 1)).measure_ne_top)).add
      (hconv_mem.const_mul ((C₄ / 2) * s))).mono' hm_g (.of_forall fun x ↦ ?_)
    rw [Real.norm_eq_abs, Pi.add_apply]; by_cases hx : x ∈ closedBall (0 : E) (R + 1)
    · rw [indicator_of_mem hx]; exact (hball_bd s hs x).trans (le_add_of_nonneg_right
        (mul_nonneg (by positivity) (integral_nonneg fun z ↦ mul_nonneg
          (heatKernel_pos (by positivity) z).le (norm_nonneg _))))
    · rw [indicator_of_notMem hx, zero_add]; exact hout_bd s hs x hx
  have hl2_tendsto : Tendsto (fun s ↦ ∫ x : E, (g s x - g₀ x) ^ 2) (𝓝[>] 0) (𝓝 0) := by
    let φb : ℝ → ℝ := fun s ↦ volume.real (closedBall (0 : E) (R + 1)) * ((L * C₃ / 2) ^ 2 * s) +
      ((C₄ / 2) ^ 2 * ∫ x : E, ‖Φ x‖ ^ 2) * s ^ 2
    have hlim : Tendsto φb (𝓝[>] 0) (𝓝 0) := by
      simpa [φb] using ((by fun_prop : Continuous φb).continuousWithinAt (x := 0)).tendsto
    refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds hlim
      (eventually_nhdsWithin_of_forall fun _ _ ↦ integral_nonneg fun _ ↦ sq_nonneg _)
      (eventually_nhdsWithin_of_forall fun s hs ↦ ?_)
    have hint := (hg_memLp s hs).integrable_sq
    rw [← integral_add_compl (measurableSet_closedBall :
      MeasurableSet (closedBall (0 : E) (R + 1))) hint]
    refine add_le_add ((setIntegral_mono_on hint.integrableOn
      (continuousOn_const.integrableOn_compact (isCompact_closedBall _ _))
      measurableSet_closedBall fun x _ ↦ ?_).trans_eq (by rw [setIntegral_const, smul_eq_mul])) ?_
    · rw [← sq_abs]; exact (pow_le_pow_left₀ (abs_nonneg _) (hball_bd s hs x) 2).trans_eq
        (by rw [mul_pow, Real.sq_sqrt hs.le])
    · have hprod := integrable_heatKernel_mul_norm_sub_sq (mul_pos two_pos hs) Φ
      have hprod_swap : Integrable (Function.uncurry fun x z : E ↦
          heatKernel (2 * s) z * ‖Φ (x - z)‖ ^ 2) (volume.prod volume) :=
        (Measure.measurePreserving_swap (μ := (volume : Measure E))
          (ν := (volume : Measure E))).integrable_comp_emb
          MeasurableEquiv.prodComm.measurableEmbedding |>.2 hprod
      have hint_out := hprod.integral_prod_right.const_mul (((C₄ / 2) * s) ^ 2)
      refine ((setIntegral_mono_on hint.integrableOn hint_out.integrableOn
        measurableSet_closedBall.compl fun x hx ↦ ?_).trans (setIntegral_le_integral hint_out
        (Eventually.of_forall fun _ ↦ mul_nonneg (sq_nonneg _) (integral_nonneg fun z ↦ mul_nonneg
          (heatKernel_pos (mul_pos two_pos hs) z).le (sq_nonneg _))))).trans_eq ?_
      · rw [← sq_abs]; refine (pow_le_pow_left₀ (abs_nonneg _) (hout_bd s hs x hx) 2).trans ?_
        rw [mul_pow]; exact mul_le_mul_of_nonneg_left
          (integral_heatKernel_mul_norm_sq_le (mul_pos two_pos hs) Φ x) (sq_nonneg _)
      · rw [integral_const_mul, integral_integral_swap hprod_swap]
        simp_rw [show ∀ z : E, ∫ x : E, heatKernel (2 * s) z * ‖Φ (x - z)‖ ^ 2 =
          heatKernel (2 * s) z * ∫ x : E, ‖Φ x‖ ^ 2 from fun z ↦ by
            rw [integral_const_mul, integral_sub_right_eq_self (fun x ↦ ‖Φ x‖ ^ 2) z],
          integral_mul_const, integral_heatKernel (mul_pos two_pos hs), one_mul]; ring
  have hbound0 : Tendsto (fun s : ℝ ↦
      √(∫ x : E, v x ^ 2) * √(∫ x : E, (g s x - g₀ x) ^ 2)) (𝓝[>] 0) (𝓝 0) := by
    simpa using tendsto_const_nhds.mul (Real.continuous_sqrt.continuousAt.tendsto.comp hl2_tendsto)
  rw [tendsto_iff_norm_sub_tendsto_zero]
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds hbound0
    (eventually_nhdsWithin_of_forall fun _ _ ↦ norm_nonneg _)
    (eventually_nhdsWithin_of_forall fun s hs ↦ ?_)
  rw [Real.norm_eq_abs, dirichletPairing_eq_integral_v_mul hs hv Φ,
    show - ∫ x : E, v x * TestFunction.divergenceCLM Φ x = ∫ x : E, v x * g₀ x by
      simp_rw [g₀, mul_neg, integral_neg]]
  have hgs_mem : MemLp (fun x : E ↦ g s x) 2 volume := by
    rw [show (fun x : E ↦ g s x) = (fun x ↦ g s x - g₀ x) + g₀ from
      funext fun x ↦ (sub_add_cancel (g s x) (g₀ x)).symm]
    exact (hg_memLp s hs).add hdiv_mem
  change |(∫ x : E, (v * fun x ↦ g s x) x) - ∫ x : E, (v * g₀) x| ≤ _
  rw [← integral_sub (hv.integrable_mul hgs_mem) (hv.integrable_mul hdiv_mem),
    show (fun x : E ↦ (v * fun x ↦ g s x) x - (v * g₀) x) = fun x ↦ v x * (g s x - g₀ x) from
      funext fun x ↦ by dsimp only [Pi.mul_apply]; ring]
  have h2 : ENNReal.ofReal 2 = 2 := by norm_num
  have hc := integral_mul_le_Lp_mul_Lq_of_nonneg (μ := volume) Real.HolderConjugate.two_two
    (Eventually.of_forall fun x ↦ abs_nonneg (v x))
    (Eventually.of_forall fun x ↦ abs_nonneg (g s x - g₀ x))
    (h2 ▸ hv.abs : MemLp (fun x : E ↦ |v x|) (ENNReal.ofReal 2) volume)
    (h2 ▸ (hg_memLp s hs).abs : MemLp (fun x : E ↦ |g s x - g₀ x|) (ENNReal.ofReal 2) volume)
  simp_rw [Real.rpow_two, sq_abs, ← Real.sqrt_eq_rpow] at hc; refine (le_trans ?_ hc)
  simpa only [Real.norm_eq_abs, abs_mul] using
    norm_integral_le_integral_norm (fun x : E ↦ v x * (g s x - g₀ x))

/-- **Weak-gradient existence from small-time heat-kernel bounds**: if `v ∈ L²(E)` satisfies
`(1 / s) * (∫ v² - ⟨v, K_s ⋆ v⟩) ≤ C` for `s ∈ (0, s₀)`, then `v` has weak gradient `g ∈ L²`
on `⊤` with `∫ ‖g‖² ≤ C`. -/
theorem exists_hasWeakFDerivOn_of_heatKernel_dirichlet_le {v : E → ℝ} (hv : MemLp v 2 volume)
    {C s₀ : ℝ} (hC : 0 ≤ C) (hs₀ : 0 < s₀) (hbound : ∀ s ∈ Ioo 0 s₀, (1 / s) *
      ((∫ x : E, v x ^ 2) - ∫ x : E, ∫ y : E, heatKernel s (x - y) * v x * v y) ≤ C) :
    ∃ g : E → E, MemLp g 2 volume ∧ HasWeakFDerivOn volume ⊤ v (fun x ↦ innerSL ℝ (g x)) ∧
      ∫ x : E, ‖g x‖ ^ 2 ≤ C := by
  have hdiv_bound (Φ : 𝓓((⊤ : Opens E), E)) : |∫ x : E, v x * TestFunction.divergenceCLM Φ x| ≤
      √C * ‖TestFunction.ambientToLp ℝ 2 volume Φ‖ := by
    rw [← show √(∫ x : E, ‖Φ x‖ ^ 2) =
        ‖TestFunction.ambientToLp (E := E) (F := E) (n := ⊤) ℝ 2 volume Φ‖ by
      rw [← TestFunction.norm_ambientToLp_sq (𝕜 := ℝ), Real.sqrt_sq (norm_nonneg _)]]
    simpa only [Function.comp_def, abs_neg] using le_of_tendsto
      ((continuous_abs.tendsto (- ∫ x : E, v x * TestFunction.divergenceCLM Φ x)).comp
        (tendsto_dirichletPairing hv Φ)) (Eventually.mono (Ioo_mem_nhdsGT hs₀) fun s hs ↦
          abs_dirichletPairing_le hs.1 hv (hbound s hs) Φ)
  let emb : 𝓓((⊤ : Opens E), E) →ₗ[ℝ] Lp E 2 volume :=
    (TestFunction.ambientToLp (E := E) (F := E) (n := ⊤) ℝ 2 volume).toLinearMap
  let S : Submodule ℝ (Lp E 2 volume) := LinearMap.range emb
  let T : 𝓓((⊤ : Opens E), E) → ℝ := fun Φ ↦ - ∫ x : E, v x * TestFunction.divergenceCLM Φ x
  have hT_add (Φ Ψ) : T (Φ + Ψ) = T Φ + T Ψ := by
    have hint (X : 𝓓((⊤ : Opens E), E)) :
        Integrable (fun x : E ↦ v x * TestFunction.divergenceCLM X x) :=
      hv.integrable_mul ((TestFunction.divergenceCLM X).continuous.memLp_of_hasCompactSupport
        (p := 2) (TestFunction.divergenceCLM X).hasCompactSupport)
    simp only [T, map_add, FunLike.coe_add, Pi.add_apply, mul_add]
    rw [integral_add (hint Φ) (hint Ψ)]; ring
  have hT_smul (c : ℝ) (Φ) : T (c • Φ) = c * T Φ := by
    simp only [T, map_smul, FunLike.coe_smul, Pi.smul_apply, smul_eq_mul]
    simp_rw [show ∀ x : E, v x * (c * TestFunction.divergenceCLM Φ x) =
      c * (v x * TestFunction.divergenceCLM Φ x) from fun x ↦ by ring, integral_const_mul]; ring
  have hT_well (Φ Ψ) (h : emb Φ = emb Ψ) : T Φ = T Ψ := by
    have hle : |T (Φ - Ψ)| ≤ √C * ‖emb (Φ - Ψ)‖ := by
      simpa only [T, emb, ContinuousLinearMap.coe_coe, abs_neg] using hdiv_bound (Φ - Ψ)
    rw [map_sub, h, sub_self, norm_zero, mul_zero, abs_nonpos_iff] at hle
    have hsub : T (Φ - Ψ) = T Φ - T Ψ := by
      rw [sub_eq_add_neg, hT_add, show -Ψ = (-1 : ℝ) • Ψ by simp, hT_smul]; ring
    linarith
  let L₀_lin : S →ₗ[ℝ] ℝ :=
    { toFun := fun y ↦ T y.property.choose
      map_add' := fun y₁ y₂ ↦ by
        rw [← hT_well (y₁.property.choose + y₂.property.choose) (y₁ + y₂).property.choose (by
          rw [map_add, y₁.property.choose_spec, y₂.property.choose_spec,
            (y₁ + y₂).property.choose_spec]; rfl), hT_add]
      map_smul' := fun c y ↦ by
        rw [← hT_well (c • y.property.choose) (c • y).property.choose
          (by rw [map_smul, y.property.choose_spec, (c • y).property.choose_spec]; rfl),
          hT_smul, RingHom.id_apply, smul_eq_mul] }
  let L₀ : StrongDual ℝ S := L₀_lin.mkContinuous √C fun y ↦ by
    rw [Real.norm_eq_abs, ← Submodule.norm_coe y, show (y : Lp E 2 volume) =
      TestFunction.ambientToLp ℝ 2 volume y.property.choose from y.property.choose_spec.symm]
    simpa only [L₀_lin, LinearMap.coe_mk, AddHom.coe_mk, T, abs_neg] using
      hdiv_bound y.property.choose
  obtain ⟨Λ, hΛ_ext, hΛ_norm⟩ := exists_extension_norm_eq S L₀
  let G : Lp E 2 volume := (InnerProductSpace.toDual ℝ (Lp E 2 volume)).symm Λ
  refine ⟨G, Lp.memLp G, ?_, ?_⟩
  · rw [hasWeakFDerivOn_iff]; intro w; rw [hasWeakLineDerivOn_iff_testFunction]
    have hGw : MemLp (fun x : E ↦ innerSL ℝ (G x) w) 2 volume :=
      (Lp.memLp G).continuousLinearMap_comp ((ContinuousLinearMap.apply ℝ ℝ w).comp (innerSL ℝ))
    refine ⟨inferInstance, (hv.locallyIntegrable (by norm_num)).locallyIntegrableOn _,
      (hGw.locallyIntegrable (by norm_num)).locallyIntegrableOn _, fun φ ↦ ?_⟩
    let Φ := TestFunction.postcompCLM (ContinuousLinearMap.toSpanSingleton ℝ w) φ
    have hinner : ⟪G, TestFunction.ambientToLp (E := E) (F := E) (n := ⊤) ℝ 2 volume Φ⟫_ℝ =
        T Φ := by
      calc ⟪G, TestFunction.ambientToLp (E := E) (F := E) (n := ⊤) ℝ 2 volume Φ⟫_ℝ = Λ (emb Φ) := by
            rw [← (InnerProductSpace.toDual ℝ (Lp E 2 volume)).apply_symm_apply Λ]; rfl
        _ = L₀ ⟨emb Φ, ⟨Φ, rfl⟩⟩ := hΛ_ext ⟨emb Φ, ⟨Φ, rfl⟩⟩
        _ = T Φ := hT_well _ _ (⟨emb Φ, ⟨Φ, rfl⟩⟩ : S).property.choose_spec
    rw [TestFunction.inner_ambientToLp] at hinner
    have hL : ∫ x : E, ⟪G x, Φ x⟫_ℝ = ∫ x : E, (φ : E → ℝ) x • innerSL ℝ (G x) w :=
      integral_congr_ae (.of_forall fun x ↦ by
        simp [Φ, real_inner_smul_right, innerSL_apply_apply, smul_eq_mul])
    have hR : T Φ = - ∫ x : E, lineDeriv ℝ (φ : E → ℝ) x w • v x := by
      dsimp only [T, Φ]; rw [TestFunction.divergenceCLM_postcompCLM_toSpanSingleton]
      congr 1; exact integral_congr_ae (.of_forall fun x ↦ by
        dsimp only; rw [TestFunction.lineDerivOp_apply, mul_comm, smul_eq_mul])
    linarith [hL, hR, hinner]
  · calc ∫ x : E, ‖G x‖ ^ 2 = ‖G‖ ^ 2 := Lp.integral_norm_sq_eq_norm_sq G
      _ = ‖Λ‖ ^ 2 := by rw [(InnerProductSpace.toDual ℝ (Lp E 2 volume)).symm.norm_map Λ]
      _ ≤ (√C) ^ 2 := pow_le_pow_left₀ (norm_nonneg Λ)
        (hΛ_norm.le.trans (L₀_lin.mkContinuous_norm_le (Real.sqrt_nonneg C) _)) 2
      _ = C := Real.sq_sqrt hC

end DirichletLowerBound

/-! ### 4. Heat-kernel monotonicity, `D^{1,2}_0` characterization, truncation, and lifting -/

section D1p0Lifting

/-- **Dirichlet-energy monotonicity for heat-kernel-increasing `L²`-isometries**: if
`u ∈ W^{1,2}(E)` has weak derivative `D ∈ L²`, `∫ v² = ∫ u²`, and `⟨u, K_s ⋆ u⟩ ≤ ⟨v, K_s ⋆ v⟩`
(`s > 0`), then `v` has weak gradient `g ∈ L²(E; E)` on `⊤` with `∫ ‖g‖² ≤ ∫ ‖D‖²`. -/
theorem exists_hasWeakFDerivOn_of_heatKernel_ge
    {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
    [MeasurableSpace E] [BorelSpace E] {u v : E → ℝ} {D : E → E →L[ℝ] ℝ}
    (hu : MemLp u 2 volume) (hwu : HasWeakFDerivOn volume ⊤ u D) (hDu : MemLp D 2 volume)
    (hv : MemLp v 2 volume) (hnorm : ∫ x : E, v x ^ 2 = ∫ x : E, u x ^ 2)
    (hk : ∀ s > 0, ∫ x : E, ∫ y : E, heatKernel s (x - y) * u x * u y ≤
      ∫ x : E, ∫ y : E, heatKernel s (x - y) * v x * v y) :
    ∃ g : E → E, MemLp g 2 volume ∧ HasWeakFDerivOn volume ⊤ v (fun x ↦ innerSL ℝ (g x)) ∧
      ∫ x : E, ‖g x‖ ^ 2 ≤ ∫ x : E, ‖D x‖ ^ 2 :=
  exists_hasWeakFDerivOn_of_heatKernel_dirichlet_le hv (integral_nonneg fun _ ↦ sq_nonneg _)
    one_pos fun s hs ↦ (mul_le_mul_of_nonneg_left (sub_le_sub hnorm.le (hk s hs.1))
      (div_pos one_pos hs.1).le).trans (heatKernel_dirichlet_le hs.1 hu hwu hDu)

private abbrev Euc (d : ℕ) := EuclideanSpace ℝ (Fin d)

private lemma memLp_two_smulRight_fderiv {d : ℕ} (hd : 2 < d) {ψ : Euc d → ℝ}
    (hψ : ContDiff ℝ ∞ ψ) (hψ_cpt : HasCompactSupport ψ) {v : Euc d → ℝ}
    (hv : MemLp v (ENNReal.ofReal (Yamabe.criticalExponent d)) volume) :
    MemLp (fun x ↦ (fderiv ℝ ψ x).smulRight (v x)) 2 volume := by
  have h := Yamabe.inv_ofReal_criticalExponent_add_inv_finrank_eq hd
  rw [finrank_euclideanSpace_fin, add_comm] at h
  have : ENNReal.HolderTriple (d : ℝ≥0∞) _ 2 := ⟨h⟩
  refine MemLp.of_bilin (fun (L : Euc d →L[ℝ] ℝ) (a : ℝ) ↦ L.smulRight a) 1
    (((hψ.continuous_fderiv (by simp)).memLp_of_hasCompactSupport (hψ_cpt.fderiv ℝ)) :
      MemLp _ (d : ℝ≥0∞) volume) hv (StrongDual.smulRightL ℝ (Euc d) ℝ).continuous₂
    (.of_forall fun _ ↦ by rw [one_mul, ← NNReal.coe_le_coe]; simp)

private lemma memLp_two_cutoff_mul {d : ℕ} (hd : 2 < d) {ψ : Euc d → ℝ} (hψ : ContDiff ℝ ∞ ψ)
    (hψ_rng : range ψ ⊆ Icc 0 1) (hψ_cpt : HasCompactSupport ψ) {v : Euc d → ℝ}
    (hv : MemLp v (ENNReal.ofReal (Yamabe.criticalExponent d)) volume) :
    MemLp (fun x ↦ ψ x • v x) 2 volume := by
  have hp2 : (2 : ℝ≥0∞) ≤ ENNReal.ofReal (Yamabe.criticalExponent d) :=
    ENNReal.ofReal_ofNat 2 ▸ ENNReal.ofReal_le_ofReal (Yamabe.two_lt_criticalExponent hd).le
  have hmem_p : MemLp (fun x ↦ ψ x • v x) (ENNReal.ofReal (Yamabe.criticalExponent d)) volume :=
    hv.mono (hψ.continuous.aestronglyMeasurable.smul hv.aestronglyMeasurable) (.of_forall fun x ↦ by
      have h := hψ_rng (mem_range_self x)
      rw [norm_smul, Real.norm_of_nonneg h.1]; exact mul_le_of_le_one_left (norm_nonneg _) h.2)
  obtain ⟨R, hR⟩ := hψ_cpt.isBounded.subset_closedBall 0
  exact hmem_p.mono_exponent_of_measure_support_ne_top
    (fun x hx ↦ by simp [image_eq_zero_of_notMem_tsupport fun hm ↦ hx (hR hm)])
    (isCompact_closedBall (0 : Euc d) R).measure_ne_top hp2

/-- **`D^{1,2}_0(ℝᵈ)` characterization (`d > 2`)**: if `v ∈ L^{2^*}(ℝᵈ)` admits an `L²` weak
derivative `D` on `⊤`, then `v` has a unique lift `V ∈ D^{1,2}_0(ℝᵈ)` with `‖V‖² = ∫ ‖D‖²`. -/
theorem exists_d1p0_of_memLp_hasWeakFDerivOn {d : ℕ} (hd : 2 < d) {v : EuclideanSpace ℝ (Fin d) → ℝ}
    {D : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d) →L[ℝ] ℝ}
    (hv : MemLp v (ENNReal.ofReal (Yamabe.criticalExponent d)) volume)
    (hw : HasWeakFDerivOn volume ⊤ v D) (hD : MemLp D 2 volume) :
    ∃! V : D1p0 (volume : Measure (EuclideanSpace ℝ (Fin d))) ⊤ 2,
      (D1p0.sobolevEmbeddingL (Yamabe.inv_ofReal_criticalExponent_add_inv_finrank_eq hd) V :
        EuclideanSpace ℝ (Fin d) → ℝ) =ᵐ[volume] v ∧
      ‖V‖ ^ 2 = ∫ x : EuclideanSpace ℝ (Fin d), ‖D x‖ ^ 2 := by
  let pstar : ℝ≥0∞ := ENNReal.ofReal (Yamabe.criticalExponent d)
  let _ := Fact.mk (Yamabe.one_le_ofReal_criticalExponent hd)
  let hexp := Yamabe.inv_ofReal_criticalExponent_add_inv_finrank_eq hd
  have : ENNReal.HolderTriple (d : ℝ≥0∞) pstar 2 := by
    have h := hexp; rw [finrank_euclideanSpace_fin, add_comm] at h; exact ⟨h⟩
  obtain ⟨χ, _, hχ_cd, hχ_rng, hχ_one, hχ_cpt, hχ_ts, _, _, _⟩ :=
    (isCompact_closedBall (0 : Euc d) 1).exists_contDiff_cutoff_with_bounds
      (isOpen_ball (x := (0 : Euc d)) (ε := 2)) (closedBall_subset_ball (by norm_num))
  let r : ℕ → ℝ := fun n ↦ (n : ℝ) + 1
  let χn : ℕ → Euc d → ℝ := fun n x ↦ χ ((r n)⁻¹ • x)
  have hχn_cd (n : ℕ) : ContDiff ℝ ∞ (χn n) := hχ_cd.comp (contDiff_id.const_smul (r n)⁻¹)
  have hχn_rng (n : ℕ) (x : Euc d) : χn n x ∈ Icc 0 1 := hχ_rng (mem_range_self _)
  have hχn_cpt (n : ℕ) : HasCompactSupport (χn n) := HasCompactSupport.of_support_subset_isCompact
    (isCompact_closedBall (0 : Euc d) (2 * r n)) fun x hx ↦ by_contra fun hnx ↦ hx (by
      refine image_eq_zero_of_notMem_tsupport (f := χ) (x := (r n)⁻¹ • x) fun hm ↦
        hnx (mem_closedBall_zero_iff.2 ?_)
      have hlt := mem_ball_zero_iff.1 (hχ_ts hm); have hr0 : 0 < r n := by positivity
      rw [norm_smul, Real.norm_of_nonneg (inv_nonneg.2 hr0.le), inv_mul_lt_iff₀ hr0,
        mul_comm] at hlt
      exact hlt.le)
  have hχn_fderiv0 (n : ℕ) (x : Euc d) (hx : x ∈ ball (0 : Euc d) (r n)) :
      fderiv ℝ (χn n) x = 0 := by
    have hr0 : 0 < r n := by positivity
    have hx1 : (r n)⁻¹ • x ∈ closedBall (0 : Euc d) 1 := by
      rw [mem_closedBall_zero_iff, norm_smul, Real.norm_of_nonneg (inv_nonneg.2 hr0.le),
        inv_mul_le_iff₀ hr0, mul_one]; exact (mem_ball_zero_iff.1 hx).le
    exact ((hasFDerivAt_const (1 : ℝ) x).congr_of_eventuallyEq (Eventually.mono
      ((continuous_const_smul _).continuousAt.preimage_mem_nhds
        (isOpen_interior.mem_nhds (hχ_one hx1))) fun _ hy ↦ interior_subset hy)).fderiv
  have hχn_ev (x : Euc d) : ∀ᶠ n in atTop, χn n x = 1 := by
    obtain ⟨N, hN⟩ := exists_nat_gt ‖x‖
    refine eventually_atTop.2 ⟨N, fun n hn ↦ interior_subset (hχ_one ?_)⟩
    have hr0 : 0 < r n := by positivity
    have hn' : (N : ℝ) ≤ n := by exact_mod_cast hn
    rw [mem_closedBall_zero_iff, norm_smul, Real.norm_of_nonneg (inv_nonneg.2 hr0.le),
      inv_mul_le_iff₀ hr0, mul_one]; dsimp only [r]; linarith
  let vn : ℕ → Euc d → ℝ := fun n x ↦ χn n x • v x
  let Dn : ℕ → Euc d → Euc d →L[ℝ] ℝ := fun n x ↦ χn n x • D x + (fderiv ℝ (χn n) x).smulRight (v x)
  have hvn_mem_p (n : ℕ) : MemLp (vn n) pstar volume := hv.mono
    ((hχn_cd n).continuous.aestronglyMeasurable.smul hv.aestronglyMeasurable) (.of_forall fun x ↦ by
      rw [norm_smul, Real.norm_of_nonneg (hχn_rng n x).1]
      exact mul_le_of_le_one_left (norm_nonneg (v x)) (hχn_rng n x).2)
  have hDn_mem (n : ℕ) : MemLp (Dn n) 2 volume := (hD.mono
    ((hχn_cd n).continuous.aestronglyMeasurable.smul hD.aestronglyMeasurable) (.of_forall fun x ↦ by
      change ‖χn n x • D x‖ ≤ ‖D x‖; rw [norm_smul, Real.norm_of_nonneg (hχn_rng n x).1]
      exact mul_le_of_le_one_left (norm_nonneg _) (hχn_rng n x).2)).add
    (memLp_two_smulRight_fderiv hd (hχn_cd n) (hχn_cpt n) hv)
  choose U hUval hUgrad using fun n ↦ W1p.exists_value_gradient_ae_eq_of_hasWeakFDerivOn
    (memLp_univ_iff.2 (memLp_two_cutoff_mul hd (hχn_cd n) (fun _ ⟨x, hx⟩ ↦ hx ▸ hχn_rng n x)
      (hχn_cpt n) hv)) (memLp_univ_iff.2 (hDn_mem n)) (hw.contDiff_smul (hχn_cd n))
  let toW1p := W1p.ofTestFunctionₗ (volume : Measure (Euc d)) ⊤ 2
  choose φ hφ using fun n ↦ (W1p.denseRange_ofTestFunctionₗ_top (mu := (volume : Measure (Euc d)))
    (p := 2) (by simp)).exists_dist_lt (U n) (by positivity : (0 : ℝ) < 1 / ((n : ℝ) + 1))
  have htail_tendsto :
      Tendsto (fun n ↦ eLpNorm ((ball (0 : Euc d) (r n))ᶜ.indicator v) pstar volume) atTop (𝓝 0) :=
    (tendsto_eLpNorm_sub_of_ae_tendsto (g := (0 : Euc d → ℝ)) ENNReal.ofReal_ne_top
      (.of_forall fun n ↦ hv.aestronglyMeasurable.indicator measurableSet_ball.compl) hv (C := 1)
      (.of_forall fun n ↦ .of_forall fun x ↦ by
        simp only [ENNReal.coe_one, one_mul, Pi.zero_apply, sub_zero]
        by_cases hx : x ∈ (ball (0 : Euc d) (r n))ᶜ
        · rw [indicator_of_mem hx]
        · rw [indicator_of_notMem hx, eNorm_zero]; exact zero_le)
      (.of_forall fun x ↦ by
        obtain ⟨N, hN⟩ := exists_nat_gt ‖x‖
        refine tendsto_const_nhds.congr' ((eventually_atTop.2 ⟨N, fun n hn ↦ ?_⟩).mono
          fun n hn ↦ (indicator_of_notMem hn v).symm)
        have hn' : (N : ℝ) ≤ n := by exact_mod_cast hn
        rw [mem_compl_iff, not_not, mem_ball_zero_iff]; dsimp only [r]; linarith)).congr
      fun n ↦ by simp [pstar]
  have hvn_tendsto : Tendsto (fun n ↦ eLpNorm (vn n - v) pstar volume) atTop (𝓝 0) :=
    tendsto_eLpNorm_sub_of_ae_tendsto (g := v) ENNReal.ofReal_ne_top
      (.of_forall fun n ↦ (hvn_mem_p n).aestronglyMeasurable) hv (C := 1)
      (.of_forall fun n ↦ .of_forall fun x ↦ by
        simp only [vn, smul_eq_mul, ENNReal.coe_one, one_mul, Real.eNorm_eq_ofReal_abs]
        rw [show χn n x * v x - v x = (χn n x - 1) * v x by ring, abs_mul]
        exact ENNReal.ofReal_le_ofReal (mul_le_of_le_one_left (abs_nonneg _)
          (abs_le.2 ⟨by linarith [(hχn_rng n x).1], by linarith [(hχn_rng n x).2]⟩)))
      (.of_forall fun x ↦ tendsto_const_nhds.congr' ((hχn_ev x).mono fun n hn ↦ by simp [vn, hn]))
  have hsmul_tendsto : Tendsto (fun n ↦
      eLpNorm (fun x ↦ (fderiv ℝ (χn n) x).smulRight (v x)) 2 volume) atTop (𝓝 0) := by
    have hfd_norm (n : ℕ) : eLpNorm (fderiv ℝ (χn n)) (d : ℝ≥0∞) volume =
        eLpNorm (fderiv ℝ χ) (d : ℝ≥0∞) volume := by
      have hscale := Measure.eLpNorm_fderiv_comp_inv_smul (volume : Measure _) χ
        (by positivity : r n ≠ 0) (d : ℝ≥0∞)
      rwa [show (finrank ℝ (Euc d) : ℝ) / ((d : ℝ≥0∞).toReal) - 1 = 0 by
        rw [finrank_euclideanSpace_fin, ENNReal.toReal_natCast, div_self (by positivity), sub_self],
        Real.rpow_zero, ENNReal.ofReal_one, one_mul] at hscale
    have hfd_lt : eLpNorm (fderiv ℝ χ) (d : ℝ≥0∞) volume ≠ (⊤ : ℝ≥0∞) :=
      ((hχ_cd.continuous_fderiv (by simp)).memLp_of_hasCompactSupport
        (hχ_cpt.fderiv ℝ)).eLpNorm_ne_top
    refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds
      (by simpa only [mul_zero] using ENNReal.Tendsto.const_mul htail_tendsto (Or.inr hfd_lt))
      (eventually_atTop.2 ⟨0, fun _ _ ↦ zero_le⟩) (eventually_atTop.2 ⟨0, fun n _ ↦ ?_⟩)
    rw [show (fun x ↦ (fderiv ℝ (χn n) x).smulRight (v x)) = fun x ↦
      (fderiv ℝ (χn n) x).smulRight ((ball (0 : Euc d) (r n))ᶜ.indicator v x) from funext fun x ↦ by
        by_cases hx : x ∈ ball (0 : Euc d) (r n) <;> simp [hx, hχn_fderiv0 n x], ← hfd_norm n]
    simpa only [NNReal.coe_one, ENNReal.coe_one, one_mul] using
      eLpNorm_le_eLpNorm_mul_eLpNorm_of_norm_of_pos (μ := (volume : Measure _))
        (fun (L : Euc d →L[ℝ] ℝ) (a : ℝ) ↦ L.smulRight a) (1 : ℝ≥0)
        (StrongDual.smulRightL ℝ (Euc d) ℝ).continuous₂ (.of_forall fun _ ↦ by simp)
        (by norm_num : (0 : ℝ≥0∞) < 2)
  have hchiD_tendsto :
      Tendsto (fun n ↦ eLpNorm (fun x ↦ χn n x • D x - D x) 2 volume) atTop (𝓝 0) :=
    tendsto_eLpNorm_sub_of_ae_tendsto (g := D) (by norm_num)
      (.of_forall fun n ↦ (hχn_cd n).continuous.aestronglyMeasurable.smul hD.aestronglyMeasurable)
      hD (C := 1) (.of_forall fun n ↦ .of_forall fun x ↦ by
        simp only [ENNReal.coe_one, one_mul]
        rw [show χn n x • D x - D x = (χn n x - 1) • D x by rw [sub_smul, one_smul], eNorm_smul,
          Real.eNorm_eq_ofReal_abs]
        exact mul_le_of_le_one_left zero_le (ENNReal.ofReal_le_one.2
          (abs_le.2 ⟨by linarith [(hχn_rng n x).1], by linarith [(hχn_rng n x).2]⟩)))
      (.of_forall fun x ↦ tendsto_const_nhds.congr' ((hχn_ev x).mono fun n hn ↦ by simp [hn]))
  have hDn_tendsto : Tendsto (fun n ↦ eLpNorm (Dn n - D) 2 volume) atTop (𝓝 0) :=
    tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds
      (by simpa using hchiD_tendsto.add hsmul_tendsto) (eventually_atTop.2 ⟨0, fun _ _ ↦ zero_le⟩)
      (eventually_atTop.2 ⟨0, fun n _ ↦ by
        rw [show Dn n - D = (fun x ↦ χn n x • D x - D x) + fun x ↦
          (fderiv ℝ (χn n) x).smulRight (v x) from funext fun x ↦ by ext w; simp [Dn]; ring]
        exact eLpNorm_add_le (by norm_num)⟩)
  have hinv_tendsto : Tendsto (fun n : ℕ ↦ (1 : ℝ) / ((n : ℝ) + 1)) atTop (𝓝 0) :=
    tendsto_one_div_add_atTop_nhds_zero_nat
  have hfun_tendsto : Tendsto (fun n ↦ eLpNorm ((φ n : Euc d → ℝ) - v) pstar
      (volume.restrict (⊤ : Opens (Euc d)))) atTop (𝓝 0) := by
    simp only [Opens.coe_top, Measure.restrict_univ]
    have hlim1 : Tendsto (fun n : ℕ ↦ ENNReal.ofReal (SNormLESNormFDerivOfEqConst ℝ
        (volume : Measure (Euc d)) (2 : ℝ≥0∞).toReal * (1 / ((n : ℝ) + 1)))) atTop (𝓝 0) := by
      simpa only [mul_zero, ENNReal.ofReal_zero] using
        ENNReal.tendsto_ofReal (tendsto_const_nhds.mul hinv_tendsto)
    refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds
      (by simpa only [add_zero] using hlim1.add hvn_tendsto)
      (eventually_atTop.2 ⟨0, fun _ _ ↦ zero_le⟩) (eventually_atTop.2 ⟨0, fun n _ ↦ ?_⟩)
    have htri := eLpNorm_add_le (f := (φ n : Euc d → ℝ) - vn n) (g := vn n - v)
      (μ := (volume : Measure (Euc d))) (Fact.out : 1 ≤ pstar)
    rw [show ((φ n : Euc d → ℝ) - vn n) + (vn n - v) = (φ n : Euc d → ℝ) - v by ext x; simp] at htri
    refine htri.trans (add_le_add ?_ le_rfl)
    have hsob : eLpNorm ((φ n : Euc d → ℝ) - vn n) pstar volume =
        ‖W1p.sobolevEmbeddingTopL ENNReal.ofReal_ne_top hexp (toW1p (φ n) - U n)‖ₑ := by
      rw [Lp.eNorm_def]; simp only [Opens.coe_top, Measure.restrict_univ]
      refine eLpNorm_congr_ae ?_
      filter_upwards [ae_univ_iff.1 (W1p.coeFn_sobolevEmbeddingTopL ENNReal.ofReal_ne_top hexp
        (toW1p (φ n))), ae_univ_iff.1 (W1p.coeFn_sobolevEmbeddingTopL ENNReal.ofReal_ne_top hexp
        (U n)), ae_univ_iff.1 (Lp.coeFn_sub (W1p.sobolevEmbeddingTopL ENNReal.ofReal_ne_top hexp
        (toW1p (φ n))) (W1p.sobolevEmbeddingTopL ENNReal.ofReal_ne_top hexp (U n))),
        ae_univ_iff.1 (hUval n), W1p.value_ofTestFunctionₗ_top_ae
        (mu := (volume : Measure (Euc d))) (p := 2) (φ n)] with x hx2 hx3 hx4 hxU hxφ
      rw [map_sub, hx4]; dsimp only [Pi.sub_apply]; rw [hx2, hx3, hxU, hxφ]
    rw [hsob, ← ofReal_norm]
    exact ENNReal.ofReal_le_ofReal ((W1p.norm_sobolevEmbeddingTopL_le ENNReal.ofReal_ne_top hexp
      _).trans (mul_le_mul_of_nonneg_left ((W1p.norm_gradient_le _).trans
        (by rw [← dist_eq_norm, dist_comm]; exact (hφ n).le))
        (SNormLESNormFDerivOfEqConst ℝ (volume : Measure (Euc d)) (2 : ℝ≥0∞).toReal).coe_nonneg))
  let dualCLM := (InnerProductSpace.toDual ℝ (Euc d)).symm.toContinuousLinearMap
  let dual : (Euc d →L[ℝ] ℝ) → Euc d := fun L ↦ (InnerProductSpace.toDual ℝ (Euc d)).symm L
  have hD_dual_aux : MemLp (fun x ↦ dual (D x)) 2 volume := hD.continuousLinearMap_comp dualCLM
  have hgrad_tendsto : Tendsto (fun n ↦ eLpNorm (∇ (φ n : Euc d → ℝ) - fun x ↦ dual (D x)) 2
      (volume.restrict (⊤ : Opens (Euc d)))) atTop (𝓝 0) := by
    simp only [Opens.coe_top, Measure.restrict_univ]
    refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds
      (by simpa only [ENNReal.ofReal_zero, add_zero] using
        (ENNReal.tendsto_ofReal hinv_tendsto).add hDn_tendsto)
      (eventually_atTop.2 ⟨0, fun _ _ ↦ zero_le⟩) (eventually_atTop.2 ⟨0, fun n _ ↦ ?_⟩)
    have htri := eLpNorm_add_le (f := ∇ (φ n : Euc d → ℝ) - fun x ↦ dual (Dn n x))
      (g := (fun x ↦ dual (Dn n x)) - fun x ↦ dual (D x)) (μ := (volume : Measure (Euc d)))
      (by norm_num : (1 : ℝ≥0∞) ≤ 2)
    rw [show (∇ (φ n : Euc d → ℝ) - fun x ↦ dual (Dn n x)) +
      ((fun x ↦ dual (Dn n x)) - fun x ↦ dual (D x)) = ∇ (φ n : Euc d → ℝ) - fun x ↦ dual (D x) by
        ext x; simp] at htri
    refine htri.trans (add_le_add ?_ (eLpNorm_mono
      (((hDn_mem n).continuousLinearMap_comp dualCLM).aestronglyMeasurable.sub
        hD_dual_aux.aestronglyMeasurable) fun x ↦ by
      change ‖dual (Dn n x) - dual (D x)‖ ≤ ‖(Dn n - D) x‖
      rw [← map_sub]; exact (LinearIsometryEquiv.norm_map _ _).le))
    have hgr : eLpNorm (∇ (φ n : Euc d → ℝ) - fun x ↦ dual (Dn n x)) 2 volume =
        ‖W1p.gradient (toW1p (φ n) - U n)‖ₑ := by
      rw [Lp.eNorm_def, map_sub]; simp only [Opens.coe_top, Measure.restrict_univ]
      refine eLpNorm_congr_ae ?_
      filter_upwards [W1p.gradient_ofTestFunctionₗ_top_ae (mu := (volume : Measure (Euc d)))
        (p := 2) (φ n), ae_univ_iff.1 (Lp.coeFn_sub (W1p.gradient (toW1p (φ n)))
        (W1p.gradient (U n))), ae_univ_iff.1 (hUgrad n)] with x hx1 hx2 hxU
      rw [hx2]; dsimp only [Pi.sub_apply]; rw [hx1, hxU]
    rw [hgr, ← ofReal_norm]; exact ENNReal.ofReal_le_ofReal ((W1p.norm_gradient_le _).trans
      (by rw [← dist_eq_norm, dist_comm]; exact (hφ n).le))
  obtain ⟨V, hVval, hVgrad⟩ := D1p0.exists_sobolevEmbeddingL_ae_eq_of_tendsto ENNReal.ofReal_ne_top
    hexp (memLp_univ_iff.2 hv) (memLp_univ_iff.2 hD_dual_aux) φ hfun_tendsto hgrad_tendsto
  have hVval' : (D1p0.sobolevEmbeddingL hexp V : Euc d → ℝ) =ᵐ[volume] v := ae_univ_iff.1 hVval
  refine ⟨V, ⟨hVval', ?_⟩, fun V' hV' ↦ D1p0.sobolevEmbeddingL_injective ENNReal.ofReal_ne_top hexp
    (Lp.ext (ae_univ_iff.2 (hV'.1.trans hVval'.symm)))⟩
  rw [← real_inner_self_eq_norm_sq V, D1p0.inner_def]
  simp only [Opens.coe_top, Measure.restrict_univ]; refine integral_congr_ae ?_
  filter_upwards [ae_univ_iff.1 hVgrad] with x hx
  rw [hx, real_inner_self_eq_norm_sq, show ‖dual (D x)‖ = ‖D x‖ from
    (InnerProductSpace.toDual ℝ (Euc d)).symm.norm_map (D x)]

/-- **Heat-kernel Dirichlet monotonicity in `D^{1,2}_0(ℝᵈ)` (`d > 2`)**: if `u ∈ W^{1,2}(ℝᵈ)`
with weak derivative `D ∈ L²`, `v ∈ L² ∩ L^{2^*}`, `∫ v² = ∫ u²`, and `⟨u, K_s ⋆ u⟩ ≤ ⟨v, K_s ⋆ v⟩`
(`s > 0`), then `v` has a unique lift `V ∈ D^{1,2}_0(ℝᵈ)` with `‖V‖² ≤ ∫ ‖D‖²`. -/
theorem exists_d1p0_of_heatKernel_ge {d : ℕ} (hd : 2 < d) {u v : EuclideanSpace ℝ (Fin d) → ℝ}
    {D : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d) →L[ℝ] ℝ}
    (hu : MemLp u 2 volume) (hwu : HasWeakFDerivOn volume ⊤ u D) (hDu : MemLp D 2 volume)
    (hv2 : MemLp v 2 volume) (hvp : MemLp v (ENNReal.ofReal (Yamabe.criticalExponent d)) volume)
    (hnorm : ∫ x : EuclideanSpace ℝ (Fin d), v x ^ 2 = ∫ x : EuclideanSpace ℝ (Fin d), u x ^ 2)
    (hk : ∀ s > 0, ∫ x : EuclideanSpace ℝ (Fin d), ∫ y : EuclideanSpace ℝ (Fin d),
        heatKernel s (x - y) * u x * u y ≤
      ∫ x : EuclideanSpace ℝ (Fin d), ∫ y : EuclideanSpace ℝ (Fin d),
        heatKernel s (x - y) * v x * v y) :
    ∃! V : D1p0 (volume : Measure (EuclideanSpace ℝ (Fin d))) ⊤ 2,
      (D1p0.sobolevEmbeddingL (Yamabe.inv_ofReal_criticalExponent_add_inv_finrank_eq hd) V :
        EuclideanSpace ℝ (Fin d) → ℝ) =ᵐ[volume] v ∧
      ‖V‖ ^ 2 ≤ ∫ x : EuclideanSpace ℝ (Fin d), ‖D x‖ ^ 2 := by
  obtain ⟨g, hg_mem, hwg, hg_le⟩ := exists_hasWeakFDerivOn_of_heatKernel_ge hu hwu hDu hv2 hnorm hk
  obtain ⟨V, ⟨hV_ae, hV_norm⟩, _⟩ := exists_d1p0_of_memLp_hasWeakFDerivOn hd hvp hwg
    (hg_mem.continuousLinearMap_comp (innerSL ℝ))
  refine ⟨V, ⟨hV_ae, ?_⟩, fun V' hV' ↦ D1p0.sobolevEmbeddingL_injective ENNReal.ofReal_ne_top
    (Yamabe.inv_ofReal_criticalExponent_add_inv_finrank_eq hd)
    (Lp.ext (ae_univ_iff.2 (hV'.1.trans hV_ae.symm)))⟩
  calc ‖V‖ ^ 2 = ∫ x : Euc d, ‖innerSL ℝ (g x)‖ ^ 2 := hV_norm
    _ = ∫ x : Euc d, ‖g x‖ ^ 2 := by simp_rw [innerSL_apply_norm]
    _ ≤ ∫ x : Euc d, ‖D x‖ ^ 2 := hg_le

/-- **Square-integrability of truncations `(f - ε)_+`**: for `d > 2`, `f ∈ D^{1,2}_0(ℝᵈ)`, and
`ε > 0`, `max (f - ε) 0 ∈ L²(ℝᵈ)`. -/
theorem memLp_two_posPart_sub_of_d1p0 {d : ℕ} (hd : 2 < d)
    (f : D1p0 (volume : Measure (EuclideanSpace ℝ (Fin d))) ⊤ 2) {ε : ℝ} (hε : 0 < ε) :
    MemLp (fun x ↦ max (D1p0.sobolevEmbeddingL
      (Yamabe.inv_ofReal_criticalExponent_add_inv_finrank_eq hd) f x - ε) 0) 2 volume := by
  let p : ℝ := Yamabe.criticalExponent d
  have hp_gt2 : 2 < p := Yamabe.two_lt_criticalExponent hd
  let u : Euc d → ℝ :=
    D1p0.sobolevEmbeddingL (Yamabe.inv_ofReal_criticalExponent_add_inv_finrank_eq hd) f
  have hu_mem : MemLp u (ENNReal.ofReal p) volume := memLp_univ_iff.1 (Lp.memLp _)
  have hint_p : Integrable (fun x : Euc d ↦ ‖u x‖ ^ p) :=
    (hu_mem.integrable_norm_rpow (ENNReal.ofReal_pos.2 (by linarith)).ne' ENNReal.ofReal_ne_top
      |>.congr (.of_forall fun _ ↦ by simp [ENNReal.toReal_ofReal (by linarith : 0 ≤ p)]))
  have hmeas : AEStronglyMeasurable (fun x : Euc d ↦ max (u x - ε) 0) volume :=
    ((continuous_id.sub continuous_const).max continuous_const).comp_aestronglyMeasurable
      hu_mem.aestronglyMeasurable
  refine (memLp_two_iff_integrable_sq hmeas).2 ((hint_p.const_mul (ε ^ (2 - p))).mono'
    (hmeas.pow 2) (.of_forall fun x ↦ ?_))
  rw [Real.norm_of_nonneg (sq_nonneg _)]; rcases le_or_gt (u x) ε with hle | hlt
  · rw [max_eq_right (sub_nonpos.2 hle), zero_pow two_ne_zero]; positivity
  · rw [max_eq_left (sub_nonneg.2 hlt.le), Real.norm_eq_abs]
    have h2 : u x ^ 2 = u x ^ (2 - p) * |u x| ^ p := by
      rw [abs_of_pos (hε.trans hlt), ← Real.rpow_add (hε.trans hlt), sub_add_cancel, Real.rpow_two]
    exact (show (u x - ε) ^ 2 ≤ u x ^ 2 by nlinarith).trans (h2.symm ▸ mul_le_mul_of_nonneg_right
      (Real.rpow_le_rpow_of_nonpos hε hlt.le (by linarith)) (by positivity))

/-- **Weak gradient of truncations `(f - ε)_+`**: for `d > 2`, `f ∈ D^{1,2}_0(ℝᵈ)`, and `ε : ℝ`,
`max (f - ε) 0` has an `L²` weak gradient `g` on `⊤` with `∫ ‖g‖² ≤ ‖f‖²`. -/
theorem hasWeakFDerivOn_posPart_sub_of_d1p0 {d : ℕ} (hd : 2 < d)
    (f : D1p0 (volume : Measure (EuclideanSpace ℝ (Fin d))) ⊤ 2) (ε : ℝ) :
    ∃ g : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d), MemLp g 2 volume ∧
      HasWeakFDerivOn volume ⊤ (fun x ↦ max (D1p0.sobolevEmbeddingL
        (Yamabe.inv_ofReal_criticalExponent_add_inv_finrank_eq hd) f x - ε) 0)
        (fun x ↦ innerSL ℝ (g x)) ∧
      ∫ x : EuclideanSpace ℝ (Fin d), ‖g x‖ ^ 2 ≤ ‖f‖ ^ 2 := by
  let hexp := Yamabe.inv_ofReal_criticalExponent_add_inv_finrank_eq hd
  let u : Euc d → ℝ := D1p0.sobolevEmbeddingL hexp f; let G := f.val
  have hu_mem : MemLp u (ENNReal.ofReal (Yamabe.criticalExponent d)) volume :=
    memLp_univ_iff.1 (Lp.memLp (D1p0.sobolevEmbeddingL hexp f))
  have hG_mem : MemLp (G : Euc d → Euc d) 2 volume := memLp_univ_iff.1 (Lp.memLp G)
  obtain ⟨u', hu'_sm, hu'_ae⟩ := hu_mem.aestronglyMeasurable
  let g : Euc d → Euc d := {x : Euc d | ε < u x}.indicator (G : _ → _)
  have hg_mem : MemLp g 2 volume := hG_mem.mono ((hG_mem.aestronglyMeasurable.indicator
    (measurableSet_lt (measurable_const (a := ε)) hu'_sm.measurable)).congr
    (hu'_ae.mono fun x (hx : u x = u' x) ↦ by simp only [g, indicator_apply, mem_ofPred_eq, hx]))
    (.of_forall fun x ↦ by dsimp only [g]; by_cases hx : ε < u x <;> simp [hx, norm_nonneg])
  refine ⟨g, hg_mem, ?_, ?_⟩
  · rw [hasWeakFDerivOn_iff_forall_isCompact_closure]; intro V hVc _
    obtain ⟨ψ, _, hψ_cd, hψ_rng, hψ_one, hψ_cpt, _, _, _, _⟩ :=
      hVc.exists_contDiff_cutoff_with_bounds isOpen_univ (subset_univ _)
    have hD_ψu : MemLp (fun x ↦ ψ x • innerSL ℝ (G x) + (fderiv ℝ ψ x).smulRight (u x)) 2
        volume := ((hG_mem.continuousLinearMap_comp (innerSL ℝ)).mono
      (hψ_cd.continuous.aestronglyMeasurable.smul
        (hG_mem.continuousLinearMap_comp (innerSL ℝ)).aestronglyMeasurable) (.of_forall fun x ↦ by
        have hm := hψ_rng (mem_range_self x); change ‖ψ x • innerSL ℝ (G x)‖ ≤ ‖innerSL ℝ (G x)‖
        rw [norm_smul, Real.norm_of_nonneg hm.1]
        exact mul_le_of_le_one_left (norm_nonneg _) hm.2)).add
      (memLp_two_smulRight_fderiv hd hψ_cd hψ_cpt hu_mem)
    obtain ⟨U, hUval, hUgrad⟩ := W1p.exists_value_gradient_ae_eq_of_hasWeakFDerivOn
      (memLp_univ_iff.2 (memLp_two_cutoff_mul hd hψ_cd hψ_rng hψ_cpt hu_mem)) (memLp_univ_iff.2
        hD_ψu) ((D1p0.hasWeakFDerivOn_sobolevEmbeddingL ENNReal.ofReal_ne_top hexp f).contDiff_smul
          hψ_cd)
    have hψ_V (x : Euc d) (hx : x ∈ (V : Set (Euc d))) : ψ x = 1 ∧ fderiv ℝ ψ x = 0 :=
      ⟨interior_subset (hψ_one (subset_closure hx)),
        ((hasFDerivAt_const (1 : ℝ) x).congr_of_eventuallyEq (Eventually.mono
          (isOpen_interior.mem_nhds (hψ_one (subset_closure hx))) fun _ hy ↦
            interior_subset hy)).fderiv⟩
    have hae1 := ae_mono (Measure.restrict_mono (subset_univ (V : Set (Euc d))) le_rfl) hUval
    have hae2 := ae_mono (Measure.restrict_mono (subset_univ (V : Set (Euc d))) le_rfl) hUgrad
    refine (((W1p.hasWeakFDerivOn_posPartAbove (by simp) ε U).mono (le_top : V ≤ ⊤)).congr_ae
      (by filter_upwards [ae_restrict_mem V.isOpen.measurableSet, hae1] with x hx hUx
          rw [hUx, (hψ_V x hx).1, one_smul])).congr_ae_deriv ?_
    filter_upwards [ae_restrict_mem V.isOpen.measurableSet, hae1, hae2] with x hx hUx hGx
    have hUx' : W1p.value U x = u x := by rw [hUx, (hψ_V x hx).1, one_smul]
    have hGx' : W1p.gradient U x = G x := by
      rw [hGx, (hψ_V x hx).1, (hψ_V x hx).2, one_smul, ContinuousLinearMap.zero_smulRight, add_zero]
      exact (InnerProductSpace.toDual ℝ (Euc d)).injective
        (by rw [LinearIsometryEquiv.apply_symm_apply]; ext w; simp)
    dsimp only [g]; by_cases hlt : ε < u x
    · rw [indicator_of_mem (hUx'.symm ▸ hlt : ε < W1p.value U x), indicator_of_mem hlt, hGx']
    · rw [indicator_of_notMem (fun hc ↦ hlt (hUx' ▸ hc) : ¬ ε < W1p.value U x),
        indicator_of_notMem hlt]
  · rw [show ‖f‖ ^ 2 = ∫ x : Euc d, ‖G x‖ ^ 2 by
      rw [← real_inner_self_eq_norm_sq f, D1p0.inner_def]
      simp only [Opens.coe_top, Measure.restrict_univ]; exact integral_congr_ae (.of_forall fun _ ↦
        by simp [G])]
    refine integral_mono hg_mem.norm.integrable_sq hG_mem.norm.integrable_sq fun x ↦ ?_
    dsimp only [g]; by_cases hx : ε < u x <;> simp [hx]

/-- **`L^{2^*}` convergence of truncations `(f - ε)_+ → f`**: for `d > 2` and a.e. nonnegative
`f ∈ D^{1,2}_0(ℝᵈ)`, `‖(f - ε)_+ - f‖_{L^{2^*}} → 0` as `ε → 0⁺`. -/
theorem tendsto_eLpNorm_posPart_sub_d1p0 {d : ℕ} (hd : 2 < d)
    (f : D1p0 (volume : Measure (EuclideanSpace ℝ (Fin d))) ⊤ 2)
    (hf0 : (0 : EuclideanSpace ℝ (Fin d) → ℝ) ≤ᵐ[volume]
      D1p0.sobolevEmbeddingL (Yamabe.inv_ofReal_criticalExponent_add_inv_finrank_eq hd) f) :
    Tendsto (fun ε : ℝ ↦ eLpNorm (fun x ↦ max (D1p0.sobolevEmbeddingL
      (Yamabe.inv_ofReal_criticalExponent_add_inv_finrank_eq hd) f x - ε) 0 -
      D1p0.sobolevEmbeddingL (Yamabe.inv_ofReal_criticalExponent_add_inv_finrank_eq hd) f x)
      (ENNReal.ofReal (Yamabe.criticalExponent d)) volume) (𝓝[>] 0) (𝓝 0) := by
  let u := (D1p0.sobolevEmbeddingL (Yamabe.inv_ofReal_criticalExponent_add_inv_finrank_eq hd) f :
    Euc d → ℝ)
  have hu_mem : MemLp u (ENNReal.ofReal (Yamabe.criticalExponent d)) volume :=
    memLp_univ_iff.1 (Lp.memLp _)
  refine tendsto_eLpNorm_sub_of_ae_tendsto ENNReal.ofReal_ne_top
    (eventually_nhdsWithin_of_forall fun ε _ ↦ ((continuous_id.sub continuous_const).max
      continuous_const).comp_aestronglyMeasurable hu_mem.aestronglyMeasurable) hu_mem (C := 1) ?_ ?_
  · refine eventually_nhdsWithin_of_forall fun ε hε ↦ ?_
    filter_upwards [hf0] with x hx0; rw [Pi.zero_apply] at hx0; change 0 ≤ u x at hx0
    simp only [ENNReal.coe_one, one_mul, Real.eNorm_eq_ofReal_abs]
    refine ENNReal.ofReal_le_ofReal ?_; change |max (u x - ε) 0 - u x| ≤ |u x|
    rw [abs_of_nonpos (sub_nonpos.2 (max_le (by linarith [mem_Ioi.1 hε]) hx0)),
      neg_sub, abs_of_nonneg hx0, sub_le_self_iff]; exact le_max_right _ _
  · filter_upwards [hf0] with x hx0; rw [Pi.zero_apply] at hx0; change 0 ≤ u x at hx0
    have hlim : Tendsto (fun ε : ℝ ↦ max (u x - ε) 0) (𝓝[>] 0) (𝓝 (max (u x - 0) 0)) :=
      ((continuous_const.sub continuous_id).max continuous_const).continuousWithinAt.tendsto
    rwa [sub_zero, max_eq_left hx0] at hlim

/-- **Weak `D^{1,2}_0` lifting of `L^{2^*}`-convergent bounded sequences**: if `‖V_n‖ ≤ M` and
`V_n → v` in `L^{2^*}`, then `v` has a unique lift `V₀ ∈ D^{1,2}_0` with `‖V₀‖ ≤ liminf ‖V_n‖`. -/
theorem exists_d1p0_of_tendsto_sobolevEmbeddingL {d : ℕ} (hd : 2 < d)
    (V : ℕ → D1p0 (volume : Measure (EuclideanSpace ℝ (Fin d))) ⊤ 2)
    {M : ℝ} (hV : ∀ n, ‖V n‖ ≤ M) {v : EuclideanSpace ℝ (Fin d) → ℝ}
    (hv : MemLp v (ENNReal.ofReal (Yamabe.criticalExponent d)) volume)
    (htend : Tendsto (fun n ↦ eLpNorm (fun x ↦
      (D1p0.sobolevEmbeddingL (Yamabe.inv_ofReal_criticalExponent_add_inv_finrank_eq hd) (V n) :
        EuclideanSpace ℝ (Fin d) → ℝ) x - v x)
      (ENNReal.ofReal (Yamabe.criticalExponent d)) volume) atTop (𝓝 0)) :
    ∃! V₀ : D1p0 (volume : Measure (EuclideanSpace ℝ (Fin d))) ⊤ 2,
      (D1p0.sobolevEmbeddingL (Yamabe.inv_ofReal_criticalExponent_add_inv_finrank_eq hd) V₀ :
        EuclideanSpace ℝ (Fin d) → ℝ) =ᵐ[volume] v ∧ ‖V₀‖ ≤ atTop.liminf (fun n ↦ ‖V n‖) := by
  let hexp := Yamabe.inv_ofReal_criticalExponent_add_inv_finrank_eq hd
  let _ := Fact.mk (Yamabe.one_le_ofReal_criticalExponent hd)
  have hv' : MemLp v (ENNReal.ofReal (Yamabe.criticalExponent d))
      (volume.restrict (⊤ : Opens (Euc d))) := memLp_univ_iff.2 hv
  have hLp_tend : Tendsto (fun n ↦ D1p0.sobolevEmbeddingL hexp (V n)) atTop (𝓝 (hv'.toLp v)) := by
    rw [Lp.tendsto_Lp_iff_tendsto_eLpNorm']; refine htend.congr fun n ↦ ?_
    simp only [Opens.coe_top, Measure.restrict_univ]; refine eLpNorm_congr_ae ?_
    filter_upwards [ae_univ_iff.1 hv'.coeFn_toLp] with x hx; dsimp only [Pi.sub_apply]; rw [hx]
  have hweak_id : ∀ (W : ℕ → D1p0 (volume : Measure (Euc d)) ⊤ 2)
      (W₀ : D1p0 (volume : Measure (Euc d)) ⊤ 2),
      Tendsto (fun n ↦ toWeakSpace ℝ _ (W n)) atTop (𝓝 (toWeakSpace ℝ _ W₀)) →
      Tendsto (fun n ↦ D1p0.sobolevEmbeddingL hexp (W n)) atTop (𝓝 (hv'.toLp v)) →
      D1p0.sobolevEmbeddingL hexp W₀ = hv'.toLp v := fun W W₀ hW_weak hW_lp ↦ by
    by_contra hne
    obtain ⟨ℓ, _, hℓ⟩ := exists_dual_vector'' ℝ (D1p0.sobolevEmbeddingL hexp W₀ - hv'.toLp v)
    have heq : ℓ (D1p0.sobolevEmbeddingL hexp W₀) = ℓ (hv'.toLp v) := tendsto_nhds_unique
      (TauCeti.tendsto_toWeakSpace_iff_forall_eval_tendsto.1 hW_weak
        (ℓ.comp (D1p0.sobolevEmbeddingL hexp))) ((ℓ.continuous.tendsto _).comp hW_lp)
    rw [map_sub, heq, sub_self] at hℓ
    exact hne (sub_eq_zero.1 (norm_eq_zero.1 (by simpa using hℓ.symm)))
  obtain ⟨V₀, φ, hφ, hweak₀⟩ := D1p0.exists_subseq_tendsto_toWeakSpace
    (ν := (volume : Measure (Euc d))) (Omega := (⊤ : Opens (Euc d))) (p := 2) (by norm_num)
    (by norm_num) (isBounded_iff_forall_norm_le.2 ⟨M, forall_mem_range.2 hV⟩)
  have hV₀_eq : D1p0.sobolevEmbeddingL hexp V₀ = hv'.toLp v :=
    hweak_id (fun n ↦ V (φ n)) V₀ hweak₀ (hLp_tend.comp hφ.tendsto_atTop)
  have hV₀_ae : (D1p0.sobolevEmbeddingL hexp V₀ : Euc d → ℝ) =ᵐ[volume] v :=
    hV₀_eq ▸ ae_univ_iff.1 hv'.coeFn_toLp
  have hliminf : ‖V₀‖ ≤ atTop.liminf (fun n ↦ ‖V n‖) := by
    by_contra! hlt; let r : ℝ := (atTop.liminf (fun n ↦ ‖V n‖) + ‖V₀‖) / 2
    have hlt_r : atTop.liminf (fun n ↦ ‖V n‖) < r := by dsimp only [r]; linarith
    have hub : atTop.IsBoundedUnder (· ≤ ·) (fun n ↦ ‖V n‖) :=
      ⟨M, eventually_atTop.2 ⟨0, fun n _ ↦ hV n⟩⟩
    obtain ⟨ψ, hψ_mono, hψ_lt⟩ :=
      extraction_of_frequently_atTop (frequently_lt_of_liminf_lt hub.isCoboundedUnder_ge hlt_r)
    obtain ⟨V₁, σ, hσ_mono, hweak₁⟩ := D1p0.exists_subseq_tendsto_toWeakSpace
      (ν := (volume : Measure (Euc d))) (Omega := (⊤ : Opens (Euc d))) (p := 2) (by norm_num)
      (by norm_num) (isBounded_iff_forall_norm_le.2 ⟨r, forall_mem_range.2 fun n ↦ (hψ_lt n).le⟩)
    rw [D1p0.sobolevEmbeddingL_injective ENNReal.ofReal_ne_top hexp
      ((hweak_id (fun n ↦ V (ψ (σ n))) V₁ hweak₁
        (hLp_tend.comp (hψ_mono.comp hσ_mono).tendsto_atTop)).trans hV₀_eq.symm)] at hweak₁
    have hinner_tend : Tendsto (fun n ↦ ⟪V₀, V (ψ (σ n))⟫_ℝ) atTop (𝓝 (‖V₀‖ ^ 2)) := by
      let ℓ₀ : StrongDual ℝ (D1p0 (volume : Measure (Euc d)) ⊤ 2) := innerSL ℝ V₀
      simpa only [ℓ₀, real_inner_self_eq_norm_sq, innerSL_apply_apply] using
        TauCeti.tendsto_toWeakSpace_iff_forall_eval_tendsto.1 hweak₁ ℓ₀
    have hsq_le : ‖V₀‖ ^ 2 ≤ ‖V₀‖ * r := le_of_tendsto hinner_tend (.of_forall fun n ↦
      (real_inner_le_norm _ _).trans (mul_le_mul_of_nonneg_left (hψ_lt (σ n)).le (norm_nonneg _)))
    have h0 : 0 ≤ atTop.liminf (fun n ↦ ‖V n‖) := le_liminf_of_le hub.isCoboundedUnder_ge
      (eventually_atTop.2 ⟨0, fun _ _ ↦ norm_nonneg _⟩)
    have hle0 : ‖V₀‖ ≤ r := le_of_mul_le_mul_left ((sq ‖V₀‖).symm ▸ hsq_le) (by linarith)
    dsimp only [r] at hle0; linarith
  exact ⟨V₀, ⟨hV₀_ae, hliminf⟩, fun V' hV' ↦ D1p0.sobolevEmbeddingL_injective ENNReal.ofReal_ne_top
    hexp (Lp.ext (ae_univ_iff.2 (hV'.1.trans hV₀_ae.symm)))⟩

/-- **Right-continuity of Dirichlet norm for `L^{2^*}`-continuous, norm-antitone families**:
if `τ ↦ ‖F τ‖` is antitone on `[0, ∞)` and `sobolevEmbeddingL ∘ F` is right-continuous at
`τ₀ < ∞`, then `τ ↦ ‖F τ‖` is right-continuous at `τ₀`. -/
theorem tendsto_norm_nhdsWithin_Ici_of_antitone {d : ℕ} (hd : 2 < d)
    (F : ℝ≥0∞ → D1p0 (volume : Measure (EuclideanSpace ℝ (Fin d))) ⊤ 2)
    {τ₀ : ℝ≥0∞} (hτ₀ : τ₀ < ⊤) (hant : AntitoneOn (fun τ ↦ ‖F τ‖) (Iio ⊤))
    (hcont : let _ := Fact.mk (Yamabe.one_le_ofReal_criticalExponent hd)
      ContinuousWithinAt (fun τ ↦ D1p0.sobolevEmbeddingL
        (Yamabe.inv_ofReal_criticalExponent_add_inv_finrank_eq hd) (F τ)) (Ici τ₀) τ₀) :
    Tendsto (fun τ ↦ ‖F τ‖) (𝓝[≥] τ₀) (𝓝 ‖F τ₀‖) := by
  let hexp := Yamabe.inv_ofReal_criticalExponent_add_inv_finrank_eq hd
  let _ := Fact.mk (Yamabe.one_le_ofReal_criticalExponent hd)
  rw [tendsto_iff_seq_tendsto]; intro τ hτ_tend
  obtain ⟨hτ_lim, hτ_ev⟩ := tendsto_nhdsWithin_iff.1 hτ_tend
  let τ' : ℕ → ℝ≥0∞ := fun n ↦ if τ₀ ≤ τ n ∧ τ n < ⊤ then τ n else τ₀
  have hτ'_norm (n : ℕ) : ‖F (τ' n)‖ ≤ ‖F τ₀‖ := by
    apply hant hτ₀ <;> dsimp only [τ'] <;> split_ifs with h <;>
      [exact h.2; exact hτ₀; exact h.1; exact le_rfl]
  have hev : ∀ᶠ n in atTop, τ' n = τ n := by
    filter_upwards [hτ_ev, hτ_lim (isOpen_Iio.mem_nhds hτ₀)] with n h1 h2
    dsimp only [τ']; rw [ite_eq_left_iff]; exact fun hnot ↦ absurd ⟨h1, h2⟩ hnot
  have htend_eLp : Tendsto (fun n ↦ eLpNorm (fun x ↦
      (D1p0.sobolevEmbeddingL hexp (F (τ' n)) : Euc d → ℝ) x -
      (D1p0.sobolevEmbeddingL hexp (F τ₀) : Euc d → ℝ) x)
      (ENNReal.ofReal (Yamabe.criticalExponent d)) volume) atTop (𝓝 0) := by
    have hcont_seq : Tendsto (fun n ↦ D1p0.sobolevEmbeddingL hexp (F (τ' n))) atTop
        (𝓝 (D1p0.sobolevEmbeddingL hexp (F τ₀))) :=
      (hcont.tendsto.comp hτ_tend).congr' (hev.mono fun n hn ↦ by simp [hn])
    rw [Lp.tendsto_Lp_iff_tendsto_eLpNorm'] at hcont_seq
    exact hcont_seq.congr fun _ ↦ by
      simp only [Opens.coe_top, Measure.restrict_univ]
      exact eLpNorm_congr_ae (.of_forall fun _ ↦ rfl)
  obtain ⟨V₀, ⟨hV₀_ae, hV₀_lim⟩, _⟩ := exists_d1p0_of_tendsto_sobolevEmbeddingL hd
    (fun n ↦ F (τ' n)) hτ'_norm (memLp_univ_iff.1 (Lp.memLp _)) htend_eLp
  rw [D1p0.sobolevEmbeddingL_injective ENNReal.ofReal_ne_top hexp
    (Lp.ext (ae_univ_iff.2 hV₀_ae))] at hV₀_lim
  have hb : atTop.IsBoundedUnder (· ≥ ·) (fun n ↦ ‖F (τ' n)‖) :=
    ⟨0, eventually_atTop.2 ⟨0, fun _ _ ↦ norm_nonneg _⟩⟩
  exact (tendsto_of_le_liminf_of_limsup_le hV₀_lim (limsup_le_of_le hb.isCoboundedUnder_le
    (eventually_atTop.2 ⟨0, fun n _ ↦ hτ'_norm n⟩)) ⟨‖F τ₀‖, eventually_atTop.2 ⟨0, fun n _ ↦
      hτ'_norm n⟩⟩ hb).congr' (hev.mono fun n hn ↦ by simp [hn])

/-- **Non-vacuity witness on `ℝ³`**: the Aubin–Talenti bubble `U_{1,0} ∈ D^{1,2}_0(ℝ³)` has
positive Dirichlet energy, is a.e. nonnegative, and every truncation `(U_{1,0} - ε)_+` satisfies
`heatKernel_dirichlet_le` with energy at most `‖U_{1,0}‖²`. -/
theorem exists_nonzero_heatKernel_dirichlet_witness :
    ∃ f : D1p0 (volume : Measure (EuclideanSpace ℝ (Fin 3))) ⊤ 2, 0 < ‖f‖ ^ 2 ∧
      (0 : EuclideanSpace ℝ (Fin 3) → ℝ) ≤ᵐ[volume] D1p0.sobolevEmbeddingL
        (Yamabe.inv_ofReal_criticalExponent_add_inv_finrank_eq (by decide)) f ∧
      ∀ {s ε : ℝ}, 0 < s → 0 < ε →
        ∃ g : EuclideanSpace ℝ (Fin 3) → EuclideanSpace ℝ (Fin 3), MemLp g 2 volume ∧
          HasWeakFDerivOn volume ⊤ (fun x ↦ max (D1p0.sobolevEmbeddingL
            (Yamabe.inv_ofReal_criticalExponent_add_inv_finrank_eq (by decide)) f x - ε) 0)
            (fun x ↦ innerSL ℝ (g x)) ∧
          (1 / s) * ((∫ x, max (D1p0.sobolevEmbeddingL
              (Yamabe.inv_ofReal_criticalExponent_add_inv_finrank_eq (by decide)) f x - ε) 0 ^ 2) -
            ∫ x, ∫ y, heatKernel s (x - y) * max (D1p0.sobolevEmbeddingL
                (Yamabe.inv_ofReal_criticalExponent_add_inv_finrank_eq (by decide)) f x - ε) 0 *
              max (D1p0.sobolevEmbeddingL
                (Yamabe.inv_ofReal_criticalExponent_add_inv_finrank_eq (by decide)) f y - ε) 0) ≤
            ∫ x, ‖g x‖ ^ 2 ∧ ∫ x, ‖g x‖ ^ 2 ≤ ‖f‖ ^ 2 := by
  let f := Yamabe.bubbleD1p0 3 (by decide) 1 one_pos 0
  refine ⟨f, ?_, ?_, fun {s ε} hs hε ↦ ?_⟩
  · rw [Yamabe.norm_bubbleD1p0_sq (by decide) one_pos 0]
    have hvol := roundSphereVolume_pos 3; norm_num; positivity
  · filter_upwards [Yamabe.sobolevEmbeddingL_bubbleD1p0_ae (by decide) one_pos 0] with x hx
    rw [hx]; exact (Yamabe.bubble_pos one_pos 0 x).le
  · obtain ⟨g, hg_mem, hwg, hg_le⟩ := hasWeakFDerivOn_posPart_sub_of_d1p0 (by decide) f ε
    exact ⟨g, hg_mem, hwg, (heatKernel_dirichlet_le hs (memLp_two_posPart_sub_of_d1p0
      (by decide) f hε) hwg (hg_mem.continuousLinearMap_comp (innerSL ℝ))).trans_eq
      (by simp_rw [innerSL_apply_norm]), hg_le⟩

end D1p0Lifting
end TauCeti
