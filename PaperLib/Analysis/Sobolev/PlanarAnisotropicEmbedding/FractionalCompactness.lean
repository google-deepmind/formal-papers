module

public import PaperLib.Analysis.Sobolev.CompactBesselPotential.CompactEmbedding
public import PaperLib.Analysis.Sobolev.PlanarAnisotropicSpace
public import Mathlib.Analysis.LocallyConvex.WeakSpace

import Mathlib.Analysis.Fourier.LpSpace
import Mathlib.Analysis.InnerProductSpace.Convex
import TauCeti.Analysis.Convex.Uniform.Basic
import TauCeti.Analysis.Convolution.Young
import TauCeti.Analysis.Distribution.SchwartzSpace.Basic
import TauCeti.Analysis.Distribution.SchwartzSpace.Deriv
import TauCeti.Analysis.Distribution.SchwartzSpace.Fourier
import TauCeti.Analysis.Distribution.TemperedDistribution.Lp
import TauCeti.Analysis.Normed.Module.DoubleDual
import TauCeti.Analysis.Normed.Module.WeakSpace.SeqCompact
import TauCeti.Analysis.Sobolev.BesselPotential.Schwartz
import TauCeti.MeasureTheory.Function.Lp.Convolution.Basic
import TauCeti.MeasureTheory.Function.Lp.Convolution.Complexification
import TauCeti.MeasureTheory.Function.Lp.Convolution.Decay
import TauCeti.MeasureTheory.Function.Lp.Convolution.DilationAverage
import TauCeti.MeasureTheory.Function.Lp.Convolution.SelfAdjoint
import TauCeti.MeasureTheory.Function.Lp.IntermediateExponent
import TauCeti.MeasureTheory.Function.Lp.Norm

/-!
# Fractional Sobolev Embedding and Local Compactness for `PlanarKPEnergy`

Under standard Lean axioms, fractional Sobolev embedding `PlanarKPEnergy ↪ H^{1/2}(ℝ²)`, local
Rellich--Kondrachov compactness on bounded measurable sets `Ω ⊆ ℝ²` (`1 ≤ r < 4`), and the
Hölder interpolation upgrade from `L²(Ω)` convergence + `L⁶(Ω)` boundedness to `L^r(Ω)`
(`1 ≤ r < 6`), together with global a.e. diagonal selection.

## Main declarations

* `TauCeti.PlanarKPEnergy.memSobolev_half_val`,
  `TauCeti.PlanarKPEnergy.besselPotentialNorm_half_val_le`: continuous embedding
  `PlanarKPEnergy ↪ H^{1/2}(ℝ²)` with explicit constant `√2`.
* `TauCeti.PlanarKPEnergy.memLp_val_of_two_le_lt_four`,
  `TauCeti.PlanarKPEnergy.memLp_val_restrict_of_lt_four`: `L^r` regularity for `2 ≤ r < 4`
  globally and `r < 4` on bounded sets.
* `TauCeti.PlanarKPEnergy.exists_subseq_tendsto_weak_of_bounded`,
  `TauCeti.PlanarKPEnergy.exists_subseq_tendsto_lp_restrict_of_lt_four`,
  `TauCeti.exists_subseq_tendsto_lp_restrict_of_lt_six_of_bounded_six`,
  `TauCeti.PlanarKPEnergy.exists_subseq_tendsto_lp_restrict_of_mem_bounded`: weak compactness,
  local `L^r(Ω)` compactness (`1 ≤ r < 4` and `L⁶`-upgraded `1 ≤ r < 6`), and global a.e.
  diagonal selection.

## References

* Claudianor O. Alves, Rui Ding, Chao Ji, *Existence and multiplicity of normalized solutions
  for the generalized Kadomtsev-Petviashvili equation in $\mathbb{R}^2$*, arXiv:2506.04967
  (2025) (source licensed under CC BY 4.0).
-/

public section

noncomputable section

namespace TauCeti

open Filter FourierTransform MeasureTheory Metric Set Topology
open scoped BesselPotentialSpace Convolution ENNReal InnerProductSpace LineDeriv NNReal Real
  SchwartzMap

local notation "E₂" => EuclideanSpace ℝ (Fin 2)
local notation "e₀" => EuclideanSpace.single (0 : Fin 2) (1 : ℝ)
local notation "e₁" => EuclideanSpace.single (1 : Fin 2) (1 : ℝ)

/-! ### 1. Embedding `PlanarKPEnergy ↪ H^{1/2}(ℝ²)` -/

namespace PlanarKPEnergy

private lemma toLp_postcomp_ofReal (f : 𝓢(E₂, ℝ)) :
    (f.postcompCLM Complex.ofRealCLM).toLp 2 (volume : Measure E₂) =
      Complex.ofRealCLM.compLp (f.toLp 2 (volume : Measure E₂)) := by
  refine Lp.ext ?_
  filter_upwards [(f.postcompCLM Complex.ofRealCLM).coeFn_toLp two_ne_zero volume,
    Complex.ofRealCLM.coeFn_compLp (f.toLp 2 volume),
    f.coeFn_toLp two_ne_zero volume] with z h1 h2 h3
  rw [h1, h2, SchwartzMap.postcompCLM_apply, Complex.ofRealCLM_apply, h3]; rfl

private lemma norm_toLp_postcomp_ofReal (f : 𝓢(E₂, ℝ)) :
    ‖(f.postcompCLM Complex.ofRealCLM).toLp 2 (volume : Measure E₂)‖ =
      ‖f.toLp 2 (volume : Measure E₂)‖ := by
  rw [Lp.norm_def, Lp.norm_def]; congr 1
  refine eLpNorm_congr_norm_ae (Lp.aestronglyMeasurable _) (Lp.aestronglyMeasurable _) ?_
  filter_upwards [(f.postcompCLM Complex.ofRealCLM).coeFn_toLp two_ne_zero volume,
    f.coeFn_toLp two_ne_zero volume] with z h1 h2
  rw [h1, h2, SchwartzMap.postcompCLM_apply, Complex.ofRealCLM_apply, Complex.norm_real]

private lemma inner_e₀_eq (ξ : E₂) : ⟪ξ, e₀⟫_ℝ = ξ 0 := by
  rw [PiLp.inner_apply, Fin.sum_univ_two]; simp

private lemma inner_e₁_eq (ξ : E₂) : ⟪ξ, e₁⟫_ℝ = ξ 1 := by
  rw [PiLp.inner_apply, Fin.sum_univ_two]; simp

private lemma norm_fourier_schwartz_sq (f : 𝓢(E₂, ℂ)) :
    ‖f.toLp 2 (volume : Measure E₂)‖ ^ 2 = ∫ ξ : E₂, ‖𝓕 f ξ‖ ^ 2 := by
  rw [← Lp.norm_fourier_eq (f.toLp 2 volume), SchwartzMap.toLp_fourier_eq,
    SchwartzMap.toLp_of_ne_zero (𝓕 f) two_ne_zero]
  exact ((𝓕 f).memLp 2 two_ne_zero volume).norm_toLp_sq

private lemma pointwise_bessel_half_kp_le (gC : 𝓢(E₂, ℂ)) (ξ : E₂) :
    ‖(((1 + ‖ξ‖ ^ 2) ^ ((1 / 2 : ℝ) / 2) : ℝ) : ℂ) •
        𝓕 (∂_{e₀} gC) ξ‖ ^ 2 ≤
      2 * (‖𝓕 (∂_{e₀} gC) ξ‖ ^ 2 + ‖𝓕 (∂_{e₀} (∂_{e₀} gC)) ξ‖ ^ 2 +
        ‖𝓕 (∂_{e₁} gC) ξ‖ ^ 2) := by
  have hpos : (0 : ℝ) < 1 + ‖ξ‖ ^ 2 := by positivity
  have hweight_sq :
      ‖(((1 + ‖ξ‖ ^ 2) ^ ((1 / 2 : ℝ) / 2) : ℝ) : ℂ) •
          𝓕 (∂_{e₀} gC) ξ‖ ^ 2 =
        Real.sqrt (1 + ‖ξ‖ ^ 2) * ‖𝓕 (∂_{e₀} gC) ξ‖ ^ 2 := by
    rw [norm_smul, Complex.norm_real, Real.norm_of_nonneg (by positivity), mul_pow,
      ← Real.rpow_natCast _ 2, ← Real.rpow_mul hpos.le, Real.sqrt_eq_rpow]
    norm_num
  rw [hweight_sq]
  have hf_deriv (v : E₂) (h : 𝓢(E₂, ℂ)) :
      ‖𝓕 (∂_{v} h) ξ‖ = 2 * π * |⟪ξ, v⟫_ℝ| * ‖𝓕 h ξ‖ := by
    rw [SchwartzMap.fourier_lineDerivOp_apply, norm_smul, Complex.norm_mul, Complex.norm_mul,
      Complex.norm_mul, Complex.norm_ofNat, Complex.norm_real, Complex.norm_I, mul_one,
      Complex.norm_real, Real.norm_eq_abs, Real.norm_eq_abs, abs_of_pos Real.pi_pos]
  have hf0 : ‖𝓕 (∂_{e₀} gC) ξ‖ = |2 * π * ξ 0| * ‖𝓕 gC ξ‖ := by
    rw [hf_deriv, inner_e₀_eq, abs_mul, abs_of_pos (by positivity : 0 < 2 * π)]
  have hf1 :
      ‖𝓕 (∂_{e₀} (∂_{e₀} gC)) ξ‖ = (2 * π * ξ 0) ^ 2 * ‖𝓕 gC ξ‖ := by
    rw [hf_deriv, inner_e₀_eq, hf0, abs_mul, abs_of_pos (by positivity : 0 < 2 * π)]
    rw [show 2 * π * |ξ 0| * (2 * π * |ξ 0| * ‖𝓕 gC ξ‖) =
        (2 * π * |ξ 0|) ^ 2 * ‖𝓕 gC ξ‖ by ring, mul_pow, sq_abs, ← mul_pow]
  have hf2 : ‖𝓕 (∂_{e₁} gC) ξ‖ = |2 * π * ξ 1| * ‖𝓕 gC ξ‖ := by
    rw [hf_deriv, inner_e₁_eq, abs_mul, abs_of_pos (by positivity : 0 < 2 * π)]
  by_cases h0 : ξ 0 = 0
  · simp only [hf0, h0, mul_zero, abs_zero, zero_mul, ne_eq, OfNat.ofNat_ne_zero,
      not_false_eq_true, zero_pow]
    positivity
  have hnorm_sq : ‖ξ‖ ^ 2 = ξ 0 ^ 2 + ξ 1 ^ 2 := by
    rw [EuclideanSpace.norm_sq_eq, Fin.sum_univ_two]; simp [Real.norm_eq_abs, sq_abs]
  have hsqrt : Real.sqrt (1 + ‖ξ‖ ^ 2) ≤ 1 + |ξ 0| + |ξ 1| := by
    refine Real.sqrt_le_iff.mpr ⟨by positivity, ?_⟩
    rw [hnorm_sq, ← sq_abs (ξ 0), ← sq_abs (ξ 1)]
    nlinarith [abs_nonneg (ξ 0), abs_nonneg (ξ 1)]
  have ham0 : |ξ 0| ≤ (1 + ξ 0 ^ 2) / 2 := by nlinarith [sq_nonneg (1 - |ξ 0|), sq_abs (ξ 0)]
  have ham1 : |ξ 1| ≤ (ξ 0 ^ 2 + (ξ 1 / ξ 0) ^ 2) / 2 := by
    have hsq : 0 ≤ (|ξ 0| - |ξ 1| / |ξ 0|) ^ 2 := sq_nonneg _
    have hmul : |ξ 0| * (|ξ 1| / |ξ 0|) = |ξ 1| := mul_div_cancel₀ _ (abs_ne_zero.mpr h0)
    have hdiv : (|ξ 1| / |ξ 0|) ^ 2 = (ξ 1 / ξ 0) ^ 2 := by rw [← abs_div, sq_abs]
    nlinarith [sq_abs (ξ 0)]
  have hpi : (1 : ℝ) ≤ 2 * (2 * π) ^ 2 := by nlinarith [Real.two_le_pi]
  have h1 : ξ 0 ^ 2 ≤ 2 * (2 * π * ξ 0) ^ 2 := by
    calc ξ 0 ^ 2 = 1 * ξ 0 ^ 2 := (one_mul _).symm
      _ ≤ 2 * (2 * π) ^ 2 * ξ 0 ^ 2 := by gcongr
      _ = 2 * (2 * π * ξ 0) ^ 2 := by ring
  have hlin :
      Real.sqrt (1 + ‖ξ‖ ^ 2) ≤ 2 * (1 + (2 * π * ξ 0) ^ 2 + (ξ 1 / ξ 0) ^ 2) := by
    linarith [hsqrt, ham0, ham1, h1, sq_nonneg (ξ 0), sq_nonneg (ξ 1 / ξ 0)]
  have hid1 : (2 * π * ξ 0) ^ 2 * ‖𝓕 (∂_{e₀} gC) ξ‖ ^ 2 =
      ‖𝓕 (∂_{e₀} (∂_{e₀} gC)) ξ‖ ^ 2 := by
    rw [hf0, hf1]; simp only [mul_pow, sq_abs]; ring
  have hid2 : (ξ 1 / ξ 0) ^ 2 * ‖𝓕 (∂_{e₀} gC) ξ‖ ^ 2 =
      ‖𝓕 (∂_{e₁} gC) ξ‖ ^ 2 := by
    rw [hf0, hf2, mul_pow, mul_pow, sq_abs, sq_abs]; field_simp [h0]
  calc Real.sqrt (1 + ‖ξ‖ ^ 2) * ‖𝓕 (∂_{e₀} gC) ξ‖ ^ 2
      ≤ 2 * (1 + (2 * π * ξ 0) ^ 2 + (ξ 1 / ξ 0) ^ 2) *
          ‖𝓕 (∂_{e₀} gC) ξ‖ ^ 2 := by gcongr
    _ = 2 * (‖𝓕 (∂_{e₀} gC) ξ‖ ^ 2 +
          (2 * π * ξ 0) ^ 2 * ‖𝓕 (∂_{e₀} gC) ξ‖ ^ 2 +
          (ξ 1 / ξ 0) ^ 2 * ‖𝓕 (∂_{e₀} gC) ξ‖ ^ 2) := by ring
    _ = 2 * (‖𝓕 (∂_{e₀} gC) ξ‖ ^ 2 + ‖𝓕 (∂_{e₀} (∂_{e₀} gC)) ξ‖ ^ 2 +
          ‖𝓕 (∂_{e₁} gC) ξ‖ ^ 2) := by rw [hid1, hid2]

private lemma norm_toBesselPotentialSpaceCLM_half_ofSchwartz (g : 𝓢(E₂, ℝ)) :
    ‖SchwartzMap.toBesselPotentialSpaceCLM (1 / 2) 2
        (∂_{e₀} (g.postcompCLM Complex.ofRealCLM))‖ ≤
      Real.sqrt 2 * ‖ofSchwartz g‖ := by
  let gC : 𝓢(E₂, ℂ) := g.postcompCLM Complex.ofRealCLM
  let f₀ : 𝓢(E₂, ℂ) := ∂_{e₀} gC
  let f₁ : 𝓢(E₂, ℂ) := ∂_{e₀} f₀
  let f₂ : 𝓢(E₂, ℂ) := ∂_{e₁} gC
  have hw :
      (fun ξ : E₂ ↦
        (((1 + ‖ξ‖ ^ 2) ^ ((1 / 2 : ℝ) / 2) : ℝ) : ℂ)).HasTemperateGrowth :=
    Complex.hasTemperateGrowth_ofReal.comp
      (Function.hasTemperateGrowth_one_add_norm_sq_rpow E₂ _)
  let W : 𝓢(E₂, ℂ) := SchwartzMap.smulLeftCLM ℂ
    (fun ξ : E₂ ↦ (((1 + ‖ξ‖ ^ 2) ^ ((1 / 2 : ℝ) / 2) : ℝ) : ℂ)) (𝓕 f₀)
  have hW_eq : ∀ ξ : E₂,
      W ξ = (((1 + ‖ξ‖ ^ 2) ^ ((1 / 2 : ℝ) / 2) : ℝ) : ℂ) • 𝓕 f₀ ξ :=
    fun ξ ↦ SchwartzMap.smulLeftCLM_apply_apply hw (𝓕 f₀) ξ
  have hnorm_lhs :
      ‖SchwartzMap.toBesselPotentialSpaceCLM (1 / 2) 2 f₀‖ ^ 2 =
        ∫ ξ : E₂, ‖W ξ‖ ^ 2 := by
    have he : ‖SchwartzMap.toBesselPotentialSpaceCLM (1 / 2) 2 f₀‖ =
        ‖W.toLp 2 (volume : Measure E₂)‖ := by
      rw [SchwartzMap.norm_toBesselPotentialSpaceCLM, Lp.norm_def]
      congr 1
      exact eLpNorm_congr_ae
        ((W.coeFn_toLp two_ne_zero volume).trans (.of_forall hW_eq)).symm
    rw [he, W.toLp_of_ne_zero two_ne_zero]
    exact (W.memLp 2 two_ne_zero volume).norm_toLp_sq
  have hint_W : Integrable (fun ξ : E₂ ↦ ‖W ξ‖ ^ 2) volume :=
    (W.memLp 2 two_ne_zero volume).norm.integrable_sq
  have hint_f (f : 𝓢(E₂, ℂ)) : Integrable (fun ξ : E₂ ↦ ‖𝓕 f ξ‖ ^ 2) volume :=
    ((𝓕 f).memLp 2 two_ne_zero volume).norm.integrable_sq
  have hint01 :
      Integrable (fun ξ : E₂ ↦ ‖𝓕 f₀ ξ‖ ^ 2 + ‖𝓕 f₁ ξ‖ ^ 2) volume :=
    (hint_f f₀).add (hint_f f₁)
  have hsq :
      ‖SchwartzMap.toBesselPotentialSpaceCLM (1 / 2) 2 f₀‖ ^ 2 ≤
        (Real.sqrt 2 * ‖ofSchwartz g‖) ^ 2 := by
    rw [hnorm_lhs]
    calc ∫ ξ : E₂, ‖W ξ‖ ^ 2
        ≤ ∫ ξ : E₂,
            2 * (‖𝓕 f₀ ξ‖ ^ 2 + ‖𝓕 f₁ ξ‖ ^ 2 + ‖𝓕 f₂ ξ‖ ^ 2) := by
          refine integral_mono hint_W ((hint01.add (hint_f f₂)).const_mul 2) fun ξ ↦ ?_
          rw [hW_eq ξ]; exact pointwise_bessel_half_kp_le gC ξ
      _ = 2 * ((∫ ξ : E₂, ‖𝓕 f₀ ξ‖ ^ 2) + (∫ ξ : E₂, ‖𝓕 f₁ ξ‖ ^ 2) +
            ∫ ξ : E₂, ‖𝓕 f₂ ξ‖ ^ 2) := by
          rw [integral_const_mul, integral_add hint01 (hint_f f₂),
            integral_add (hint_f f₀) (hint_f f₁)]
      _ = 2 * (‖f₀.toLp 2 volume‖ ^ 2 + ‖f₁.toLp 2 volume‖ ^ 2 +
            ‖f₂.toLp 2 volume‖ ^ 2) := by
          rw [norm_fourier_schwartz_sq f₀, norm_fourier_schwartz_sq f₁,
            norm_fourier_schwartz_sq f₂]
      _ = 2 * (‖(∂_{e₀} g).toLp 2 volume‖ ^ 2 +
            ‖(∂_{e₀} (∂_{e₀} g)).toLp 2 volume‖ ^ 2 +
            ‖(∂_{e₁} g).toLp 2 volume‖ ^ 2) := by
          have h0 : f₀ = (∂_{e₀} g).postcompCLM Complex.ofRealCLM :=
            SchwartzMap.lineDerivOp_postcompCLM g Complex.ofRealCLM e₀
          have h1 : f₁ = (∂_{e₀} (∂_{e₀} g)).postcompCLM Complex.ofRealCLM := by
            simp only [f₁, h0, SchwartzMap.lineDerivOp_postcompCLM]
          have h2 : f₂ = (∂_{e₁} g).postcompCLM Complex.ofRealCLM :=
            SchwartzMap.lineDerivOp_postcompCLM g Complex.ofRealCLM e₁
          rw [h0, h1, h2, norm_toLp_postcomp_ofReal, norm_toLp_postcomp_ofReal,
            norm_toLp_postcomp_ofReal]
      _ = (Real.sqrt 2 * ‖ofSchwartz g‖) ^ 2 := by
          rw [← ofSchwartz_val g, ← ofSchwartz_dx g, ← ofSchwartz_antiderivDy g,
            ← norm_sq_eq, mul_pow, Real.sq_sqrt zero_le_two]
  exact le_of_sq_le_sq hsq (by positivity)

private lemma exists_besselHalf_eq_ofReal_val (u : PlanarKPEnergy) :
    ∃ w : H^{1 / 2}(E₂),
      w.toDistr = (Complex.ofRealCLM.compLp u.val : 𝓢'(E₂, ℂ)) ∧
        ‖w‖ ≤ Real.sqrt 2 * ‖u‖ := by
  choose g hg_dist using fun n : ℕ ↦
    Metric.denseRange_iff.mp denseRange_ofSchwartz u (1 / ((n : ℝ) + 1)) (by positivity)
  have hg : Tendsto (fun n ↦ ofSchwartz (g n)) atTop (𝓝 u) := by
    rw [Metric.tendsto_atTop]
    intro ε hε
    obtain ⟨N, hN⟩ := exists_nat_one_div_lt hε
    refine ⟨N, fun n hn ↦ ?_⟩
    rw [dist_comm]
    calc dist u (ofSchwartz (g n)) < 1 / ((n : ℝ) + 1) := hg_dist n
      _ ≤ 1 / ((N : ℝ) + 1) := by gcongr
      _ < ε := hN
  let h : ℕ → H^{1 / 2}(E₂) := fun n ↦
    SchwartzMap.toBesselPotentialSpaceCLM (1 / 2) 2
      (∂_{e₀} ((g n).postcompCLM Complex.ofRealCLM))
  have hcauchy_h : CauchySeq h := by
    refine Metric.cauchySeq_iff.mpr fun ε hε ↦ ?_
    obtain ⟨N, hN⟩ :=
      Metric.cauchySeq_iff.mp hg.cauchySeq (ε / (Real.sqrt 2 + 1)) (by positivity)
    refine ⟨N, fun m hm n hn ↦ ?_⟩
    have hdiff_s : ∂_{e₀} ((g m).postcompCLM Complex.ofRealCLM) -
        ∂_{e₀} ((g n).postcompCLM Complex.ofRealCLM) =
        ∂_{e₀} ((g m - g n).postcompCLM Complex.ofRealCLM) := by
      change (SchwartzMap.evalCLM ℝ E₂ ℂ e₀ ∘L SchwartzMap.fderivCLM ℝ E₂ ℂ)
          ((g m).postcompCLM Complex.ofRealCLM) -
        (SchwartzMap.evalCLM ℝ E₂ ℂ e₀ ∘L SchwartzMap.fderivCLM ℝ E₂ ℂ)
          ((g n).postcompCLM Complex.ofRealCLM) =
        (SchwartzMap.evalCLM ℝ E₂ ℂ e₀ ∘L SchwartzMap.fderivCLM ℝ E₂ ℂ)
          ((g m - g n).postcompCLM Complex.ofRealCLM)
      rw [← map_sub, ← map_sub (SchwartzMap.postcompCLM (E := E₂) Complex.ofRealCLM)]
    have hdiff : h m - h n = SchwartzMap.toBesselPotentialSpaceCLM (1 / 2) 2
        (∂_{e₀} ((g m - g n).postcompCLM Complex.ofRealCLM)) := by
      simp only [h, ← map_sub, hdiff_s]
    rw [dist_eq_norm, hdiff]
    calc ‖SchwartzMap.toBesselPotentialSpaceCLM (1 / 2) 2
            (∂_{e₀} ((g m - g n).postcompCLM Complex.ofRealCLM))‖
        ≤ Real.sqrt 2 * ‖ofSchwartz (g m - g n)‖ :=
          norm_toBesselPotentialSpaceCLM_half_ofSchwartz (g m - g n)
      _ = Real.sqrt 2 * dist (ofSchwartz (g m)) (ofSchwartz (g n)) := by
          rw [ofSchwartz_sub, dist_eq_norm]
      _ < (Real.sqrt 2 + 1) * (ε / (Real.sqrt 2 + 1)) := by
          rcases eq_or_lt_of_le (dist_nonneg (x := ofSchwartz (g m))
              (y := ofSchwartz (g n))) with hd0 | hdpos
          · rw [← hd0, mul_zero]; positivity
          · exact mul_lt_mul' (by linarith [Real.sqrt_nonneg 2]) (hN m hm n hn)
              dist_nonneg (by positivity)
      _ = ε := mul_div_cancel₀ _ (by positivity)
  obtain ⟨w, hw⟩ := cauchySeq_tendsto_of_complete hcauchy_h
  have htoDistr_cont : Continuous (fun v : H^{1 / 2}(E₂) ↦ (v.toDistr : 𝓢'(E₂, ℂ))) := by
    have heq : (fun v : H^{1 / 2}(E₂) ↦ (v.toDistr : 𝓢'(E₂, ℂ))) =
        fun v ↦ TemperedDistribution.besselPotential E₂ ℂ (-(1 / 2))
          ((BesselPotentialSpace.toLpₗᵢ E₂ ℂ (1 / 2) 2 v : Lp ℂ 2 volume) :
            𝓢'(E₂, ℂ)) := by
      ext1 v
      rw [BesselPotentialSpace.toLpₗᵢ_apply]
      exact BesselPotentialSpace.besselPotential_neg_toLp_eq.symm
    rw [heq]
    exact (TemperedDistribution.besselPotential E₂ ℂ (-(1 / 2))).continuous.comp
      ((Lp.toTemperedDistributionCLM ℂ (volume : Measure E₂) 2).continuous.comp
        (BesselPotentialSpace.toLpₗᵢ E₂ ℂ (1 / 2) 2).continuous)
  have hval_cont : Continuous (fun v : PlanarKPEnergy ↦
      ((Complex.ofRealCLM.compLp v.val : Lp ℂ 2 (volume : Measure E₂)) :
        𝓢'(E₂, ℂ))) := by
    have heq : (fun v : PlanarKPEnergy ↦
        ((Complex.ofRealCLM.compLp v.val : Lp ℂ 2 (volume : Measure E₂)) : 𝓢'(E₂, ℂ))) =
        fun v ↦ ((Complex.ofRealCLM.compLpL 2 (volume : Measure E₂) (valCLM v) :
          Lp ℂ 2 (volume : Measure E₂)) : 𝓢'(E₂, ℂ)) :=
      funext fun v ↦ congrArg Lp.toTemperedDistribution <| Lp.ext <| by
        rw [valCLM_apply]
        exact EventuallyEq.trans (Complex.ofRealCLM.coeFn_compLp v.val)
          (Complex.ofRealCLM.coeFn_compLpL v.val).symm
    rw [heq]
    exact (Lp.toTemperedDistributionCLM ℂ (volume : Measure E₂) 2).continuous.comp
      ((Complex.ofRealCLM.compLpL 2 (volume : Measure E₂)).continuous.comp valCLM.continuous)
  have hlim2 : Tendsto (fun n ↦ (h n).toDistr) atTop
      (𝓝 ((Complex.ofRealCLM.compLp u.val : Lp ℂ 2 (volume : Measure E₂)) :
        𝓢'(E₂, ℂ))) := by
    have heq : (fun n ↦ (h n).toDistr) = fun n ↦
        ((Complex.ofRealCLM.compLp (ofSchwartz (g n)).val :
          Lp ℂ 2 (volume : Measure E₂)) : 𝓢'(E₂, ℂ)) := funext fun n ↦ by
      simp only [h, SchwartzMap.toDistr_toBesselPotentialSpaceCLM,
        SchwartzMap.lineDerivOp_postcompCLM, ofSchwartz_val, ← toLp_postcomp_ofReal,
        Lp.toTemperedDistribution_toLp_eq]
    rw [heq]; exact (hval_cont.tendsto u).comp hg
  refine ⟨w, tendsto_nhds_unique ((htoDistr_cont.tendsto w).comp hw) hlim2, ?_⟩
  exact le_of_tendsto_of_tendsto hw.norm (tendsto_const_nhds.mul hg.norm) (.of_forall fun n ↦ by
    simpa only [h, SchwartzMap.lineDerivOp_postcompCLM] using
      norm_toBesselPotentialSpaceCLM_half_ofSchwartz (g n))

/-- Every `u : PlanarKPEnergy` has complexified `val` in `H^{1/2}(ℝ²)`. -/
theorem memSobolev_half_val (u : PlanarKPEnergy) :
    TemperedDistribution.MemSobolev (1 / 2) 2
      ((Complex.ofRealCLM.compLp u.val : Lp ℂ 2 (volume : Measure E₂)) : 𝓢'(E₂, ℂ)) := by
  obtain ⟨w, hw, -⟩ := exists_besselHalf_eq_ofReal_val u
  exact hw ▸ w.memSobolev_toDistr

/-- **Fractional Sobolev embedding `PlanarKPEnergy ↪ H^{1/2}(ℝ²)`**:
`besselPotentialNorm 2 (1 / 2) (fun z ↦ (u.val z : ℂ)) ≤ √2 · ‖u‖`. -/
theorem besselPotentialNorm_half_val_le (u : PlanarKPEnergy) :
    TemperedDistribution.besselPotentialNorm 2 (1 / 2) (fun z : E₂ ↦ (u.val z : ℂ)) ≤
      ENNReal.ofReal (Real.sqrt 2 * ‖u‖) := by
  obtain ⟨w, hw_distr, hw_norm⟩ := exists_besselHalf_eq_ofReal_val u
  let U : Lp ℂ 2 (volume : Measure E₂) := Complex.ofRealCLM.compLp u.val
  have hmem : TemperedDistribution.MemSobolev (1 / 2) 2 (U : 𝓢'(E₂, ℂ)) :=
    memSobolev_half_val u
  have hae : (U : E₂ → ℂ) =ᵐ[volume] fun z : E₂ ↦ (u.val z : ℂ) :=
    (Complex.ofRealCLM.coeFn_compLp u.val).mono fun z hz ↦ by
      simp only [U, hz, Complex.ofRealCLM_apply]
  rw [← TemperedDistribution.besselPotentialNorm_congr_ae hae,
    TemperedDistribution.besselPotentialNorm_lp_eq_enorm U hmem]
  have hw_eq : hmem.toBesselPotentialSpace = w :=
    BesselPotentialSpace.ext (by
      rw [TemperedDistribution.MemSobolev.toBesselPotentialSpace_toDistr, hw_distr])
  rw [hw_eq, ← ofReal_norm]
  exact ENNReal.ofReal_le_ofReal hw_norm

end PlanarKPEnergy

/-! ### 2. Local Rellich–Kondrachov compactness (`1 ≤ r < 4` and `L⁶` upgrade) -/

private lemma ennreal_inv_eq_ofReal {p : ℝ≥0∞} (hp0 : p ≠ 0) (hp_top : p ≠ ⊤) :
    p⁻¹ = ENNReal.ofReal p.toReal⁻¹ := by
  rw [ENNReal.ofReal_inv_of_pos (ENNReal.toReal_pos hp0 hp_top), ENNReal.ofReal_toReal hp_top]

private lemma eLpNorm_interp_exp {p₀ p₁ r : ℝ≥0∞} (hp₀ : 0 < p₀)
    (hp₀_top : p₀ ≠ ⊤) (hp₁_top : p₁ ≠ ⊤) (hp₀r : p₀ < r) (hrp₁ : r < p₁) :
    let θ : ℝ := (1 / p₀.toReal - 1 / r.toReal) / (1 / p₀.toReal - 1 / p₁.toReal)
    0 < θ ∧ θ < 1 ∧
      r⁻¹ = ENNReal.ofReal (1 - θ) * p₀⁻¹ + ENNReal.ofReal θ * p₁⁻¹ := by
  have hr_top : r ≠ ⊤ := (hrp₁.trans_le le_top).ne
  have hp₀_pos : 0 < p₀.toReal := ENNReal.toReal_pos hp₀.ne' hp₀_top
  have hr_pos : 0 < r.toReal := ENNReal.toReal_pos (hp₀.trans hp₀r).ne' hr_top
  have hp₁_pos : 0 < p₁.toReal :=
    ENNReal.toReal_pos (hp₀.trans (hp₀r.trans hrp₁)).ne' hp₁_top
  have hp₀r' : p₀.toReal < r.toReal := (ENNReal.toReal_lt_toReal hp₀_top hr_top).mpr hp₀r
  have hrp₁' : r.toReal < p₁.toReal := (ENNReal.toReal_lt_toReal hr_top hp₁_top).mpr hrp₁
  have hden : 0 < 1 / p₀.toReal - 1 / p₁.toReal :=
    sub_pos.mpr (one_div_lt_one_div_of_lt hp₀_pos (hp₀r'.trans hrp₁'))
  set θ : ℝ := (1 / p₀.toReal - 1 / r.toReal) / (1 / p₀.toReal - 1 / p₁.toReal)
  have hθ0 : 0 < θ := div_pos (sub_pos.mpr (one_div_lt_one_div_of_lt hp₀_pos hp₀r')) hden
  have h1θ : 1 - θ = (1 / r.toReal - 1 / p₁.toReal) / (1 / p₀.toReal - 1 / p₁.toReal) := by
    dsimp only [θ]; rw [one_sub_div hden.ne']; congr 1; ring
  have hθ1 : 0 < 1 - θ := by
    rw [h1θ]; exact div_pos (sub_pos.mpr (one_div_lt_one_div_of_lt hr_pos hrp₁')) hden
  refine ⟨hθ0, by linarith, ?_⟩
  rw [ennreal_inv_eq_ofReal (hp₀.trans hp₀r).ne' hr_top,
    ennreal_inv_eq_ofReal hp₀.ne' hp₀_top,
    ennreal_inv_eq_ofReal (hp₀.trans (hp₀r.trans hrp₁)).ne' hp₁_top,
    ← ENNReal.ofReal_mul hθ1.le, ← ENNReal.ofReal_mul hθ0.le,
    ← ENNReal.ofReal_add (by positivity) (by positivity)]
  congr 1
  rw [h1θ]; dsimp only [θ]
  rw [div_mul_eq_mul_div, div_mul_eq_mul_div, ← add_div, eq_div_iff hden.ne']
  simp only [one_div]; ring

/-- Convergence to `0` in `L^{p₀}` together with uniform boundedness in `L^{p₁}` implies
convergence to `0` in `L^r` for every `p₀ < r < p₁`. -/
theorem tendsto_eLpNorm_interp_left {f : ℕ → E₂ → ℝ} {μ : Measure E₂}
    {p₀ p₁ r : ℝ≥0∞} (hp₀ : 0 < p₀) (hp₀_top : p₀ ≠ ⊤) (hp₁_top : p₁ ≠ ⊤)
    (hp₀r : p₀ < r) (hrp₁ : r < p₁) {M₁ : ℝ≥0∞} (hM₁ : M₁ ≠ ⊤)
    (h0 : Tendsto (fun n ↦ eLpNorm (f n) p₀ μ) atTop (𝓝 0))
    (h1 : ∀ n, eLpNorm (f n) p₁ μ ≤ M₁) :
    Tendsto (fun n ↦ eLpNorm (f n) r μ) atTop (𝓝 0) := by
  set θ : ℝ := (1 / p₀.toReal - 1 / r.toReal) / (1 / p₀.toReal - 1 / p₁.toReal)
  obtain ⟨hθ0, hθ1, hexp⟩ := eLpNorm_interp_exp hp₀ hp₀_top hp₁_top hp₀r hrp₁
  have hrpow : Tendsto (fun n ↦ eLpNorm (f n) p₀ μ ^ (1 - θ)) atTop (𝓝 0) := by
    have hc := (ENNReal.continuous_rpow_const (y := 1 - θ)).tendsto 0 |>.comp h0
    rwa [ENNReal.zero_rpow_of_pos (sub_pos.mpr hθ1)] at hc
  have hmul := ENNReal.Tendsto.mul_const hrpow
    (Or.inr (ENNReal.rpow_ne_top_of_nonneg hθ0.le hM₁))
  rw [zero_mul] at hmul
  exact tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds hmul (fun _ ↦ zero_le)
    fun n ↦ (eLpNorm_le_eLpNorm_rpow_mul_eLpNorm_rpow ⟨hθ0.le, hθ1.le⟩ hexp).trans
      (by gcongr; exact h1 n)

/-- Uniform boundedness in `L^{p₀}` together with convergence to `0` in `L^{p₁}` implies
convergence to `0` in `L^r` for every `p₀ < r < p₁`. -/
theorem tendsto_eLpNorm_interp_right {f : ℕ → E₂ → ℝ} {μ : Measure E₂}
    {p₀ p₁ r : ℝ≥0∞} (hp₀ : 0 < p₀) (hp₀_top : p₀ ≠ ⊤) (hp₁_top : p₁ ≠ ⊤)
    (hp₀r : p₀ < r) (hrp₁ : r < p₁) {M₀ : ℝ≥0∞} (hM₀ : M₀ ≠ ⊤)
    (h0 : ∀ n, eLpNorm (f n) p₀ μ ≤ M₀)
    (h1 : Tendsto (fun n ↦ eLpNorm (f n) p₁ μ) atTop (𝓝 0)) :
    Tendsto (fun n ↦ eLpNorm (f n) r μ) atTop (𝓝 0) := by
  set θ : ℝ := (1 / p₀.toReal - 1 / r.toReal) / (1 / p₀.toReal - 1 / p₁.toReal)
  obtain ⟨hθ0, hθ1, hexp⟩ := eLpNorm_interp_exp hp₀ hp₀_top hp₁_top hp₀r hrp₁
  have hrpow : Tendsto (fun n ↦ eLpNorm (f n) p₁ μ ^ θ) atTop (𝓝 0) := by
    have hc := (ENNReal.continuous_rpow_const (y := θ)).tendsto 0 |>.comp h1
    rwa [ENNReal.zero_rpow_of_pos hθ0] at hc
  have hmul := ENNReal.Tendsto.const_mul hrpow
    (Or.inr (ENNReal.rpow_ne_top_of_nonneg (sub_nonneg.mpr hθ1.le) hM₀))
  rw [mul_zero] at hmul
  exact tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds hmul (fun _ ↦ zero_le)
    fun n ↦ (eLpNorm_le_eLpNorm_rpow_mul_eLpNorm_rpow ⟨hθ0.le, hθ1.le⟩ hexp).trans
      (by gcongr; exact h0 n)

private lemma exists_young_exponent_two {r : ℝ≥0∞} (hr2 : 2 ≤ r) (hr4 : r < 4) :
    ∃ σ : ℝ≥0∞, 1 ≤ σ ∧ σ ≠ ⊤ ∧
      σ⁻¹ + (2 : ℝ≥0∞)⁻¹ = 1 + r⁻¹ ∧
      (Module.finrank ℝ E₂ : ℝ) * (1 - 1 / σ.toReal) < 1 / 2 := by
  have hr_top : r ≠ ⊤ := (hr4.trans_le le_top).ne
  have hr0 : r ≠ 0 := ((by norm_num : (0 : ℝ≥0∞) < 2).trans_le hr2).ne'
  have hr_pos : 0 < r.toReal := ENNReal.toReal_pos hr0 hr_top
  have hr_ge2 : 2 ≤ r.toReal := by exact_mod_cast ENNReal.toReal_mono hr_top hr2
  have hr_lt4 : r.toReal < 4 := by
    simpa using (ENNReal.toReal_lt_toReal hr_top (by norm_num : (4 : ℝ≥0∞) ≠ ⊤)).mpr hr4
  set invσ : ℝ := 1 + r.toReal⁻¹ - (2 : ℝ)⁻¹
  have hinvσ_pos : 0 < invσ := by
    have hr_inv : 0 < r.toReal⁻¹ := inv_pos.mpr hr_pos
    dsimp only [invσ]; norm_num; linarith
  have hinvσ_le : invσ ≤ 1 := by
    have : r.toReal⁻¹ ≤ (2 : ℝ)⁻¹ := inv_anti₀ zero_lt_two hr_ge2
    dsimp only [invσ]; linarith
  set σ : ℝ≥0∞ := ENNReal.ofReal invσ⁻¹
  have hσ1 : 1 ≤ σ := by
    rw [← ENNReal.ofReal_one]
    exact ENNReal.ofReal_le_ofReal ((one_le_inv₀ hinvσ_pos).mpr hinvσ_le)
  refine ⟨σ, hσ1, ENNReal.ofReal_ne_top, ?_, ?_⟩
  · have hσ_inv : σ⁻¹ = ENNReal.ofReal invσ := by
      rw [show σ = ENNReal.ofReal invσ⁻¹ from rfl,
        ENNReal.ofReal_inv_of_pos hinvσ_pos, inv_inv]
    rw [hσ_inv, ennreal_inv_eq_ofReal (by norm_num) (by norm_num),
      ennreal_inv_eq_ofReal hr0 hr_top, ENNReal.toReal_ofNat, ← ENNReal.ofReal_one,
      ← ENNReal.ofReal_add hinvσ_pos.le (by norm_num),
      ← ENNReal.ofReal_add zero_le_one (inv_nonneg.mpr hr_pos.le)]
    congr 1; simp only [invσ]; ring
  · rw [finrank_euclideanSpace_fin, Nat.cast_ofNat,
      ENNReal.toReal_ofReal (inv_nonneg.mpr hinvσ_pos.le), one_div, inv_inv]
    have h4 : (1 / 4 : ℝ) < r.toReal⁻¹ := by
      rw [one_div]; exact inv_strictAnti₀ hr_pos hr_lt4
    simp only [invσ]; norm_num at *; linarith

namespace PlanarKPEnergy

/-- For `2 ≤ r < 4`, every `u : PlanarKPEnergy` satisfies `u.val ∈ L^r(ℝ²)`. -/
theorem memLp_val_of_two_le_lt_four (u : PlanarKPEnergy) {r : ℝ≥0∞} (hr2 : 2 ≤ r)
    (hr4 : r < 4) : MemLp (u.val : E₂ → ℝ) r (volume : Measure E₂) := by
  have hlt : TemperedDistribution.besselPotentialNorm 2 (1 / 2)
      (fun z : E₂ ↦ (u.val z : ℂ)) < ⊤ :=
    (besselPotentialNorm_half_val_le u).trans_lt ENNReal.ofReal_lt_top
  open PaperLib.TemperedDistribution in
  obtain ⟨g, -, hu_conv⟩ :=
    exists_lp_ae_eq_convolution_besselKernel_of_besselPotentialNorm_lt_top
      ENNReal.ofNat_ne_top (by positivity) hlt
  obtain ⟨σ, hσ1, hσ_top, hsum, hdim⟩ := exists_young_exponent_two hr2 hr4
  have hK : MemLp (besselKernel (1 / 2) : E₂ → ℝ) σ volume :=
    PaperLib.Sobolev.memLp_besselKernel (by positivity) hσ1 hσ_top hdim
  have hr0 : 0 < r := (by norm_num : (0 : ℝ≥0∞) < 2).trans_le hr2
  have hconv_mem : MemLp (besselKernel (1 / 2) ⋆[ContinuousLinearMap.lsmul ℝ ℝ, volume]
      (g : E₂ → ℂ)) r volume := by
    refine (memLp_iff_eLpNorm_of_pos hr0).mpr ?_
    calc eLpNorm (besselKernel (1 / 2) ⋆[ContinuousLinearMap.lsmul ℝ ℝ, volume]
            (g : E₂ → ℂ)) r volume
        ≤ ‖ContinuousLinearMap.lsmul ℝ ℝ (E := ℂ)‖ₑ *
            eLpNorm (besselKernel (1 / 2) : E₂ → ℝ) σ volume *
            eLpNorm (g : E₂ → ℂ) 2 volume :=
          eLpNorm_convolution_le_of_inv_add_inv_eq (ContinuousLinearMap.lsmul ℝ ℝ) hσ1
            (by norm_num) hsum hK.aestronglyMeasurable (Lp.aestronglyMeasurable g)
      _ < ⊤ := ENNReal.mul_lt_top (ENNReal.mul_lt_top eNorm_lt_top hK.eLpNorm_lt_top)
          (Lp.eLpNorm_lt_top g)
  have huC_mem : MemLp (fun z : E₂ ↦ (u.val z : ℂ)) r volume := hconv_mem.ae_eq hu_conv.symm
  have heq : eLpNorm (u.val : E₂ → ℝ) r volume =
      eLpNorm (fun z : E₂ ↦ (u.val z : ℂ)) r volume :=
    eLpNorm_congr_norm_ae (Lp.aestronglyMeasurable u.val) huC_mem.aestronglyMeasurable
      (.of_forall fun z ↦ by simp)
  exact (memLp_iff_eLpNorm_of_pos hr0).mpr (by rw [heq]; exact huC_mem.eLpNorm_lt_top)

/-- For `r < 4` and any bounded `Ω ⊆ ℝ²`, every `u : PlanarKPEnergy` satisfies
`u.val ∈ L^r(Ω)`. -/
theorem memLp_val_restrict_of_lt_four (u : PlanarKPEnergy) {r : ℝ≥0∞}
    (hr4 : r < 4) {Ω : Set E₂} (hΩ : Bornology.IsBounded Ω) :
    MemLp (u.val : E₂ → ℝ) r (volume.restrict Ω) := by
  rcases le_or_gt (2 : ℝ≥0∞) r with hr2 | hr2
  · exact (u.memLp_val_of_two_le_lt_four hr2 hr4).restrict Ω
  · have : IsFiniteMeasure (volume.restrict Ω) :=
      isFiniteMeasure_restrict.mpr hΩ.measure_lt_top.ne
    exact ((Lp.memLp u.val).restrict Ω).mono_exponent hr2.le

/-- Weak sequential compactness in `PlanarKPEnergy`: every norm-bounded sequence admits a weakly
convergent subsequence. -/
theorem exists_subseq_tendsto_weak_of_bounded {u : ℕ → PlanarKPEnergy} {M : ℝ}
    (hu : ∀ n, ‖u n‖ ≤ M) :
    ∃ (u₀ : PlanarKPEnergy) (φ : ℕ → ℕ), StrictMono φ ∧
      Tendsto (fun n ↦ toWeakSpace ℝ PlanarKPEnergy (u (φ n))) atTop
        (𝓝 (toWeakSpace ℝ PlanarKPEnergy u₀)) := by
  have hbdd : Bornology.IsBounded (range u) :=
    isBounded_iff_forall_norm_le.mpr ⟨M, by rintro _ ⟨n, rfl⟩; exact hu n⟩
  have hcomp : IsCompact (closure (toWeakSpace ℝ PlanarKPEnergy '' range u)) :=
    TauCeti.isCompact_closure_toWeakSpace_of_isBounded
      (TauCeti.surjective_inclusionInDoubleDual_of_uniformConvexSpace (E := PlanarKPEnergy)) hbdd
  exact TauCeti.tendsto_subseq_toWeakSpace_of_isCompact_closure hcomp (fun n ↦ mem_range_self n)

/-- **Local Rellich--Kondrachov compactness (`1 ≤ r < 4`)**: on any bounded measurable set
`Ω ⊆ ℝ²`, every norm-bounded sequence `(u n)` in `PlanarKPEnergy` has a subsequence converging
strongly in `L^r(Ω)`. -/
theorem exists_subseq_tendsto_lp_restrict_of_lt_four {r : ℝ≥0∞} [Fact (1 ≤ r)]
    (hr_lt : r < 4) {Ω : Set E₂} (hΩm : MeasurableSet Ω) (hΩb : Bornology.IsBounded Ω)
    {M : ℝ} (u : ℕ → PlanarKPEnergy) (hu : ∀ n, ‖u n‖ ≤ M) :
    ∃ (v₀ : Lp ℝ r (volume.restrict Ω)) (φ : ℕ → ℕ), StrictMono φ ∧
      Tendsto (fun k ↦ eLpNorm ((u (φ k) : E₂ → ℝ) - (v₀ : E₂ → ℝ)) r
        (volume.restrict Ω)) atTop (𝓝 0) := by
  have hr1 : 1 ≤ r := Fact.out
  have hr_top : r ≠ ⊤ := (hr_lt.trans_le le_top).ne
  have hr_pos : 0 < r.toReal := ENNReal.toReal_pos (zero_lt_one.trans_le hr1).ne' hr_top
  have hr_lt4 : r.toReal < 4 := by
    simpa using (ENNReal.toReal_lt_toReal hr_top (by norm_num : (4 : ℝ≥0∞) ≠ ⊤)).mpr hr_lt
  have hsub :
      (Module.finrank ℝ E₂ : ℝ) * (1 / (2 : ℝ≥0∞).toReal - 1 / r.toReal) < 1 / 2 := by
    rw [finrank_euclideanSpace_fin, Nat.cast_ofNat, ENNReal.toReal_ofNat]
    have h4 : (1 / 4 : ℝ) < 1 / r.toReal := one_div_lt_one_div_of_lt hr_pos hr_lt4
    linarith
  have hmem : ∀ n, MemLp ((u n).val : E₂ → ℝ) r (volume.restrict Ω) := fun n ↦
    (u n).memLp_val_restrict_of_lt_four hr_lt hΩb
  let v : ℕ → Lp ℝ r (volume.restrict Ω) := fun n ↦ (hmem n).toLp (u n).val
  have hv_dom : ∀ n, PaperLib.TemperedDistribution.besselPotentialDomainNorm 2 (1 / 2) Ω
      (fun x : E₂ ↦ ((v n : E₂ → ℝ) x : ℂ)) ≤ ENNReal.ofReal (Real.sqrt 2 * M) :=
    fun n ↦ by
      have hae : (fun x : E₂ ↦ ((v n : E₂ → ℝ) x : ℂ)) =ᵐ[volume.restrict Ω]
          fun x : E₂ ↦ ((u n).val x : ℂ) :=
        (hmem n).coeFn_toLp.mono fun x hx ↦ by simp [v, hx]
      rw [PaperLib.TemperedDistribution.besselPotentialDomainNorm_congr_ae hae]
      calc PaperLib.TemperedDistribution.besselPotentialDomainNorm 2 (1 / 2) Ω
            (fun x : E₂ ↦ ((u n).val x : ℂ))
          ≤ TemperedDistribution.besselPotentialNorm 2 (1 / 2)
              (fun x : E₂ ↦ ((u n).val x : ℂ)) :=
            PaperLib.TemperedDistribution.besselPotentialDomainNorm_le_besselPotentialNorm
              2 (1 / 2) Ω _
        _ ≤ ENNReal.ofReal (Real.sqrt 2 * ‖u n‖) := besselPotentialNorm_half_val_le (u n)
        _ ≤ ENNReal.ofReal (Real.sqrt 2 * M) := ENNReal.ofReal_le_ofReal (by gcongr; exact hu n)
  have : Fact ((1 : ℝ≥0∞) ≤ 2) := ⟨by norm_num⟩
  obtain ⟨v₀, φ, hφ, hlim⟩ :=
    PaperLib.TemperedDistribution.exists_subseq_tendsto_lp_real_of_besselPotentialDomainNorm_le
      ENNReal.ofNat_ne_top hr_top (by positivity) hsub hΩm hΩb ENNReal.ofReal_ne_top v hv_dom
  refine ⟨v₀, φ, hφ,
    ((Lp.tendsto_Lp_iff_tendsto_eLpNorm' (fun k ↦ v (φ k)) v₀).mp hlim).congr
      fun k ↦ eLpNorm_congr_ae ?_⟩
  filter_upwards [(hmem (φ k)).coeFn_toLp] with x hx
  simp only [Pi.sub_apply, v, hx, coe_apply]

end PlanarKPEnergy

/-- **Hölder interpolation upgrade (`L²` convergence + `L⁶` boundedness `⇒ L^r`
convergence)**: on any set `Ω ⊆ ℝ²` of finite measure, if `v n → v₀` in `L²(Ω)` and
`‖v n‖_{L⁶(Ω)} ≤ M₆ < ∞`, then `v n → v₀` in `L^r(Ω)` for every `1 ≤ r < 6`. -/
theorem exists_subseq_tendsto_lp_restrict_of_lt_six_of_bounded_six
    {Ω : Set E₂} (hΩ : volume Ω < ⊤) {v : ℕ → E₂ → ℝ} {v₀ : E₂ → ℝ}
    (hv₂ : Tendsto (fun n ↦ eLpNorm (v n - v₀) 2 (volume.restrict Ω)) atTop (𝓝 0))
    {M₆ : ℝ≥0∞} (hM₆ : M₆ ≠ ⊤)
    (hv₆ : ∀ n, eLpNorm (v n) 6 (volume.restrict Ω) ≤ M₆)
    {r : ℝ≥0∞} (hr1 : 1 ≤ r) (hr6 : r < 6) :
    Tendsto (fun n ↦ eLpNorm (v n - v₀) r (volume.restrict Ω)) atTop (𝓝 0) := by
  let μ := volume.restrict Ω
  have hμ_fin : μ univ < ⊤ := by simpa [μ] using hΩ
  have hvm : ∀ n, MemLp (v n) 6 μ := fun n ↦
    (memLp_iff_eLpNorm_of_ne_zero (by norm_num)).mpr ((hv₆ n).trans_lt (lt_top_iff_ne_top.mpr hM₆))
  obtain ⟨N₀, hN₀⟩ :=
    eventually_atTop.mp (hv₂.eventually (gt_mem_nhds (by simp : (0 : ℝ≥0∞) < ⊤)))
  have hdiff0_meas : AEStronglyMeasurable (v N₀ - v₀) μ :=
    ((memLp_iff_eLpNorm_of_ne_zero two_ne_zero).mpr (hN₀ N₀ le_rfl)).aestronglyMeasurable
  have hv₀_meas : AEStronglyMeasurable v₀ μ := by
    have heq : v₀ = v N₀ - (v N₀ - v₀) := by ext x; simp
    rw [heq]; exact (hvm N₀).aestronglyMeasurable.sub hdiff0_meas
  have hdiff_meas : ∀ n, AEStronglyMeasurable (v n - v₀) μ := fun n ↦
    (hvm n).aestronglyMeasurable.sub hv₀_meas
  have hr_top : r ≠ ⊤ := (hr6.trans_le le_top).ne
  have hr0 : r ≠ 0 := (zero_lt_one.trans_le hr1).ne'
  rcases le_or_gt r 2 with hr2 | hr2
  · have hexp : 0 ≤ 1 / r.toReal - 1 / (2 : ℝ≥0∞).toReal := by
      rw [ENNReal.toReal_ofNat, sub_nonneg]
      exact one_div_le_one_div_of_le (ENNReal.toReal_pos hr0 hr_top)
        (by exact_mod_cast ENNReal.toReal_mono (by norm_num) hr2)
    have hmul := ENNReal.Tendsto.mul_const hv₂
      (Or.inr (ENNReal.rpow_ne_top_of_nonneg hexp hμ_fin.ne))
    rw [zero_mul] at hmul
    exact tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds hmul (fun _ ↦ zero_le)
      fun n ↦ eLpNorm_le_eLpNorm_mul_rpow_measure_univ hr2 (hdiff_meas n)
  · obtain ⟨φ, -, hae⟩ :=
      (tendstoInMeasure_of_tendsto_eLpNorm two_ne_zero hv₂).exists_seq_tendsto_ae
    have hv₀_6 : eLpNorm v₀ 6 μ ≤ M₆ :=
      (Lp.eLpNorm_lim_le_liminf_eLpNorm (fun k ↦ (hvm (φ k)).aestronglyMeasurable) v₀
        hv₀_meas hae).trans (liminf_le_of_frequently_le' (.of_forall fun k ↦ hv₆ (φ k)))
    have hdiff_6 : ∀ n, eLpNorm (v n - v₀) 6 μ ≤ M₆ + M₆ := fun n ↦
      (eLpNorm_sub_le (by norm_num : (1 : ℝ≥0∞) ≤ 6)).trans (add_le_add (hv₆ n) hv₀_6)
    exact tendsto_eLpNorm_interp_left (by norm_num) (by norm_num) (by norm_num) hr2 hr6
      (ENNReal.add_ne_top.mpr ⟨hM₆, hM₆⟩) hv₂ hdiff_6

namespace PlanarKPEnergy

/-- **Local `L^r(Ω)` compactness (`1 ≤ r < 6`) and global a.e. diagonal selection**:
any sequence `(u n)` bounded in `PlanarKPEnergy` and `L⁶(ℝ²)` admits a subsequence converging
weakly in `PlanarKPEnergy`, strongly in `L^r(K)` for every bounded measurable `K ⊆ ℝ²` and
every `1 ≤ r < 6`, and pointwise a.e. on `ℝ²` to `u₀ : PlanarKPEnergy` with
`‖u₀‖_{L⁶} ≤ M₆`. -/
theorem exists_subseq_tendsto_lp_restrict_of_mem_bounded {M : ℝ} {M₆ : ℝ≥0∞}
    (hM₆ : M₆ ≠ ⊤) (u : ℕ → PlanarKPEnergy) (hu : ∀ n, ‖u n‖ ≤ M)
    (hu6 : ∀ n, eLpNorm (u n : E₂ → ℝ) 6 volume ≤ M₆) :
    ∃ (u₀ : PlanarKPEnergy) (φ : ℕ → ℕ), StrictMono φ ∧
      Tendsto (fun k ↦ toWeakSpace ℝ PlanarKPEnergy (u (φ k))) atTop
        (𝓝 (toWeakSpace ℝ PlanarKPEnergy u₀)) ∧
      (∀ K : Set E₂, MeasurableSet K → Bornology.IsBounded K →
        ∀ r : ℝ≥0∞, 1 ≤ r → r < 6 →
          Tendsto (fun k ↦ eLpNorm ((u (φ k) : E₂ → ℝ) - (u₀ : E₂ → ℝ)) r
            (volume.restrict K)) atTop (𝓝 0)) ∧
      (∀ᵐ z ∂(volume : Measure E₂),
        Tendsto (fun k ↦ u (φ k) z) atTop (𝓝 (u₀ z))) ∧
      eLpNorm (u₀ : E₂ → ℝ) 6 volume ≤ M₆ := by
  obtain ⟨u₀, φ₁, hφ₁, hweak₁⟩ := exists_subseq_tendsto_weak_of_bounded hu
  let w : ℕ → PlanarKPEnergy := fun n ↦ u (φ₁ n)
  have hw_l2 : ∀ K : Set E₂, MeasurableSet K → Bornology.IsBounded K →
      Tendsto (fun n ↦ eLpNorm ((w n : E₂ → ℝ) - (u₀ : E₂ → ℝ)) 2
        (volume.restrict K)) atTop (𝓝 0) := by
    intro K hKm hKb
    refine tendsto_of_subseq_tendsto fun ψ hψ ↦ ?_
    have : Fact ((1 : ℝ≥0∞) ≤ 2) := ⟨by norm_num⟩
    obtain ⟨v₀, τ, hτ, hlim⟩ := exists_subseq_tendsto_lp_restrict_of_lt_four (r := 2)
      (by norm_num) hKm hKb (w ∘ ψ) (fun j ↦ hu (φ₁ (ψ j)))
    have hv₀_eq : (v₀ : E₂ → ℝ) =ᵐ[volume.restrict K] u₀.val := by
      have hpair : ∀ g : Lp ℝ 2 (volume.restrict K),
          ∫ x in K, g x * v₀ x = ∫ x in K, g x * u₀.val x := fun g ↦ by
        have hg_ext_mem : MemLp (K.indicator (g : E₂ → ℝ)) 2 (volume : Measure E₂) :=
          (memLp_indicator_iff_restrict hKm.nullMeasurableSet).mpr (Lp.memLp g)
        let L : PlanarKPEnergy →L[ℝ] ℝ := (innerSL ℝ (hg_ext_mem.toLp _)).comp valCLM
        have hL_eq (v : PlanarKPEnergy) : L v = ∫ x in K, g x * v.val x := by
          dsimp only [L, ContinuousLinearMap.comp_apply]
          rw [valCLM_apply, innerSL_apply_apply, L2.inner_def, ← integral_indicator hKm]
          refine integral_congr_ae (hg_ext_mem.coeFn_toLp.mono fun x hx ↦ ?_)
          simp only [RCLike.inner_apply, conj_trivial, hx]
          by_cases hxK : x ∈ K <;> simp [hxK, mul_comm]
        have hL_weak0 : Tendsto (fun j ↦ L (w (ψ (τ j)))) atTop (𝓝 (L u₀)) :=
          (LinearMap.IsWeak.continuous_eval (WeakSpace.pairing ℝ PlanarKPEnergy) L).tendsto _
            |>.comp (hweak₁.comp (hψ.comp hτ.tendsto_atTop))
        have hL_weak : Tendsto (fun j ↦ ∫ x in K, g x * (w (ψ (τ j))).val x) atTop
            (𝓝 (∫ x in K, g x * u₀.val x)) := by
          simpa only [hL_eq] using hL_weak0
        have hL_strong : Tendsto (fun j ↦ ∫ x in K, g x * (w (ψ (τ j))).val x) atTop
            (𝓝 (∫ x in K, g x * v₀ x)) := by
          rw [tendsto_iff_norm_sub_tendsto_zero]
          refine squeeze_zero (fun _ ↦ norm_nonneg _) (fun j ↦ ?_) (by
            simpa using (tendsto_const_nhds (x := ‖g‖)).mul
              ((ENNReal.tendsto_toReal ENNReal.zero_ne_top).comp hlim))
          have hi1 : IntegrableOn (fun x ↦ g x * (w (ψ (τ j))).val x) K volume :=
            (Lp.memLp g).integrable_mul ((Lp.memLp (w (ψ (τ j))).val).restrict K)
          have hi2 : IntegrableOn (fun x ↦ g x * v₀ x) K volume :=
            (Lp.memLp g).integrable_mul (Lp.memLp v₀)
          have hdiff_mem : MemLp (fun x ↦ (w (ψ (τ j))).val x - v₀ x) 2
              (volume.restrict K) :=
            ((Lp.memLp (w (ψ (τ j))).val).restrict K).sub (Lp.memLp v₀)
          let d : Lp ℝ 2 (volume.restrict K) := hdiff_mem.toLp _
          have hid : (∫ x in K, g x * (w (ψ (τ j))).val x) - (∫ x in K, g x * v₀ x) =
              ⟪g, d⟫_ℝ := by
            rw [← integral_sub hi1 hi2, L2.inner_def]
            refine integral_congr_ae (hdiff_mem.coeFn_toLp.mono fun x hx ↦ ?_)
            simp only [RCLike.inner_apply, conj_trivial, hx, d]; ring
          have hd_norm : ‖d‖ =
              (eLpNorm ((w (ψ (τ j)) : E₂ → ℝ) - (v₀ : E₂ → ℝ)) 2
                (volume.restrict K)).toReal := by
            rw [Lp.norm_def, eLpNorm_congr_ae hdiff_mem.coeFn_toLp]; rfl
          rw [hid, Real.norm_eq_abs, ← hd_norm]
          exact abs_real_inner_le_norm g d
        exact tendsto_nhds_unique hL_strong hL_weak
      let uK : Lp ℝ 2 (volume.restrict K) := ((Lp.memLp u₀.val).restrict K).toLp u₀.val
      have hinner0 : ⟪v₀ - uK, v₀ - uK⟫_ℝ = 0 := by
        have hp := hpair (v₀ - uK)
        rw [L2.inner_def]
        have hi1 : Integrable (fun x ↦ (v₀ - uK) x * v₀ x) (volume.restrict K) :=
          (Lp.memLp (v₀ - uK)).integrable_mul (Lp.memLp v₀)
        have hi2 : Integrable (fun x ↦ (v₀ - uK) x * u₀.val x) (volume.restrict K) :=
          (Lp.memLp (v₀ - uK)).integrable_mul ((Lp.memLp u₀.val).restrict K)
        have heq : (fun x ↦ ⟪(v₀ - uK) x, (v₀ - uK) x⟫_ℝ) =ᵐ[volume.restrict K]
            fun x ↦ (v₀ - uK) x * v₀ x - (v₀ - uK) x * u₀.val x := by
          filter_upwards [Lp.coeFn_sub v₀ uK, ((Lp.memLp u₀.val).restrict K).coeFn_toLp]
            with x h1 h2
          simp only [RCLike.inner_apply, conj_trivial, h1, Pi.sub_apply, uK, h2]; ring
        rw [integral_congr_ae heq, integral_sub hi1 hi2, hp, sub_self]
      rw [sub_eq_zero.mp (inner_self_eq_zero.mp hinner0)]
      exact ((Lp.memLp u₀.val).restrict K).coeFn_toLp
    exact ⟨τ, hlim.congr fun j ↦ eLpNorm_congr_ae (EventuallyEq.rfl.sub hv₀_eq)⟩
  have hstep : ∀ (k n : ℕ), ∃ m > n,
      eLpNorm ((w m : E₂ → ℝ) - (u₀ : E₂ → ℝ)) 2
          (volume.restrict (ball (0 : E₂) ((k : ℝ) + 1))) <
        ENNReal.ofReal ((2 : ℝ)⁻¹ ^ k) := fun k n ↦ by
    have hpos : (0 : ℝ≥0∞) < ENNReal.ofReal ((2 : ℝ)⁻¹ ^ k) :=
      ENNReal.ofReal_pos.mpr (by positivity)
    obtain ⟨N, hN⟩ := eventually_atTop.mp
      ((hw_l2 _ measurableSet_ball isBounded_ball).eventually (Iio_mem_nhds hpos))
    exact ⟨max (n + 1) N, by omega, hN _ (le_max_right _ _)⟩
  let φ₂ : ℕ → ℕ := Nat.rec (hstep 0 0).choose fun k prev ↦ (hstep (k + 1) prev).choose
  have hφ₂_strict : StrictMono φ₂ :=
    strictMono_nat_of_lt_succ fun k ↦ (hstep (k + 1) (φ₂ k)).choose_spec.1
  have hφ₂_bound (k : ℕ) :
      eLpNorm ((w (φ₂ k) : E₂ → ℝ) - (u₀ : E₂ → ℝ)) 2
          (volume.restrict (ball (0 : E₂) ((k : ℝ) + 1))) <
        ENNReal.ofReal ((2 : ℝ)⁻¹ ^ k) := by
    cases k with
    | zero => exact (hstep 0 0).choose_spec.2
    | succ k => exact (hstep (k + 1) (φ₂ k)).choose_spec.2
  have hae_ball (m : ℕ) : ∀ᵐ z ∂(volume.restrict (ball (0 : E₂) ((m : ℝ) + 1))),
      Tendsto (fun k ↦ (w (φ₂ k) : E₂ → ℝ) z) atTop (𝓝 (u₀ z)) := by
    let B := ball (0 : E₂) ((m : ℝ) + 1)
    let g_k : ℕ → E₂ → ℝ≥0∞ :=
      fun k z ↦ ‖(w (φ₂ (k + m)) : E₂ → ℝ) z - u₀ z‖ₑ ^ (2 : ℝ)
    have haesm_diff (k : ℕ) :
        AEStronglyMeasurable ((w (φ₂ (k + m)) : E₂ → ℝ) - (u₀ : E₂ → ℝ))
          (volume.restrict B) :=
      ((Lp.aestronglyMeasurable (w (φ₂ (k + m))).val).sub
        (Lp.aestronglyMeasurable u₀.val)).mono_measure Measure.restrict_le_self
    have hg_meas (k : ℕ) : AEMeasurable (g_k k) (volume.restrict B) :=
      (haesm_diff k).eNorm.pow_const _
    have hlint_k (k : ℕ) :
        ∫⁻ z in B, g_k k z ≤ ENNReal.ofReal ((4 : ℝ)⁻¹ ^ (k + m)) := by
      have hm_sub : B ⊆ ball (0 : E₂) (((k + m : ℕ) : ℝ) + 1) :=
        ball_subset_ball (by norm_cast; omega)
      have hle_lp :
          eLpNorm ((w (φ₂ (k + m)) : E₂ → ℝ) - (u₀ : E₂ → ℝ)) 2
              (volume.restrict B) ≤
            ENNReal.ofReal ((2 : ℝ)⁻¹ ^ (k + m)) :=
        (eLpNorm_mono_measure _ (Measure.restrict_mono hm_sub le_rfl)).trans
          (hφ₂_bound (k + m)).le
      have hsq_eq : ∫⁻ z in B, g_k k z =
          eLpNorm ((w (φ₂ (k + m)) : E₂ → ℝ) - (u₀ : E₂ → ℝ)) 2
            (volume.restrict B) ^ (2 : ℝ) := by
        rw [eLpNorm_eq_lintegral_rpow_eNorm_toReal two_ne_zero ENNReal.ofNat_ne_top
            (haesm_diff k),
          ENNReal.toReal_ofNat, ← ENNReal.rpow_mul, one_div, inv_mul_cancel₀ two_ne_zero,
          ENNReal.rpow_one]
        rfl
      rw [hsq_eq]
      calc eLpNorm ((w (φ₂ (k + m)) : E₂ → ℝ) - (u₀ : E₂ → ℝ)) 2
            (volume.restrict B) ^ (2 : ℝ)
          ≤ ENNReal.ofReal ((2 : ℝ)⁻¹ ^ (k + m)) ^ (2 : ℝ) :=
            ENNReal.rpow_le_rpow hle_lp zero_le_two
        _ = ENNReal.ofReal (((2 : ℝ)⁻¹ ^ (k + m)) ^ (2 : ℝ)) :=
            ENNReal.ofReal_rpow_of_nonneg (pow_nonneg (by positivity) _) zero_le_two
        _ = ENNReal.ofReal ((4 : ℝ)⁻¹ ^ (k + m)) := by
            congr 1; rw [Real.rpow_two, ← pow_mul, mul_comm (k + m) 2, pow_mul]; norm_num
    have hsum_lt : ∫⁻ z in B, ∑' k, g_k k z < ⊤ := by
      rw [lintegral_tsum hg_meas]
      calc ∑' k, ∫⁻ z in B, g_k k z
          ≤ ∑' k, ENNReal.ofReal ((4 : ℝ)⁻¹ ^ (k + m)) := tsum_le_tsum hlint_k
        _ ≤ ∑' k, ENNReal.ofReal ((4 : ℝ)⁻¹ ^ k) :=
            tsum_le_tsum fun k ↦ ENNReal.ofReal_le_ofReal
              (pow_le_pow_of_le_one (by positivity) (by norm_num) (by omega))
        _ < ⊤ := by
            have hs : Summable (fun k : ℕ ↦ (4 : ℝ)⁻¹ ^ k) :=
              summable_geometric_of_lt_one (by positivity) (by norm_num)
            rw [← ENNReal.ofReal_tsum_of_nonneg (fun k ↦ by positivity) hs]
            exact ENNReal.ofReal_lt_top
    filter_upwards [ae_lt_top' (AEMeasurable.tsum hg_meas) hsum_lt.ne] with z hz
    have htend := ENNReal.tendsto_atTop_zero_of_tsum_ne_top hz.ne
    have hnorm_tend : Tendsto
        (fun k ↦ ‖(w (φ₂ (k + m)) : E₂ → ℝ) z - u₀ z‖ₑ) atTop (𝓝 0) := by
      have heq : (fun k ↦ ‖(w (φ₂ (k + m)) : E₂ → ℝ) z - u₀ z‖ₑ) =
          fun k ↦ g_k k z ^ (1 / 2 : ℝ) := funext fun k ↦ by
        simp only [g_k, ← ENNReal.rpow_mul, one_div]; norm_num
      have hc := (ENNReal.continuous_rpow_const (y := 1 / 2)).tendsto 0 |>.comp htend
      rw [ENNReal.zero_rpow_of_pos (by positivity)] at hc; exact heq ▸ hc
    have hshift :
        Tendsto (fun k ↦ (w (φ₂ (k + m)) : E₂ → ℝ) z) atTop (𝓝 (u₀ z)) := by
      rw [tendsto_iff_edist_tendsto_0]; simpa only [eDist_eq_eNorm_sub] using hnorm_tend
    exact (tendsto_add_atTop_iff_nat m).mp hshift
  have hae_all : ∀ᵐ z ∂(volume : Measure E₂),
      Tendsto (fun k ↦ u (φ₁ (φ₂ k)) z) atTop (𝓝 (u₀ z)) := by
    have hunion : (⋃ m : ℕ, ball (0 : E₂) ((m : ℝ) + 1)) = univ := by
      ext z; simp only [mem_iUnion, mem_ball_zero_iff, mem_univ, iff_true]
      obtain ⟨m, hm⟩ := exists_nat_gt ‖z‖; exact ⟨m, by linarith⟩
    rw [ae_iff]
    have hnull (m : ℕ) :
        volume ({z : E₂ | ¬Tendsto (fun k ↦ u (φ₁ (φ₂ k)) z) atTop (𝓝 (u₀ z))} ∩
          ball (0 : E₂) ((m : ℝ) + 1)) = 0 := by
      have hm := hae_ball m
      rw [ae_restrict_iff' measurableSet_ball] at hm
      exact measure_mono_null (fun z ⟨h1, h2⟩ ↦ not_imp.mpr ⟨h2, fun h ↦ h1 h⟩)
        (ae_iff.mp hm)
    have hsub : {z : E₂ | ¬Tendsto (fun k ↦ u (φ₁ (φ₂ k)) z) atTop (𝓝 (u₀ z))} ⊆
        ⋃ m : ℕ,
          {z : E₂ | ¬Tendsto (fun k ↦ u (φ₁ (φ₂ k)) z) atTop (𝓝 (u₀ z))} ∩
            ball (0 : E₂) ((m : ℝ) + 1) := by
      intro z hz
      obtain ⟨m, hm⟩ :=
        mem_iUnion.mp (hunion ▸ mem_univ z : z ∈ ⋃ m : ℕ, ball (0 : E₂) ((m : ℝ) + 1))
      exact mem_iUnion.mpr ⟨m, hz, hm⟩
    exact measure_mono_null hsub (measure_iUnion_null hnull)
  have hu₀_6 : eLpNorm (u₀ : E₂ → ℝ) 6 volume ≤ M₆ :=
    (Lp.eLpNorm_lim_le_liminf_eLpNorm (fun k ↦ Lp.aestronglyMeasurable _) _
      (Lp.aestronglyMeasurable u₀.val) hae_all).trans
      (liminf_le_of_frequently_le' (.of_forall fun k ↦ hu6 (φ₁ (φ₂ k))))
  refine ⟨u₀, φ₁ ∘ φ₂, hφ₁.comp hφ₂_strict,
    hweak₁.comp hφ₂_strict.tendsto_atTop,
    fun K hKm hKb r hr1 hr6 ↦ ?_, hae_all, hu₀_6⟩
  exact exists_subseq_tendsto_lp_restrict_of_lt_six_of_bounded_six hKb.measure_lt_top
    ((hw_l2 K hKm hKb).comp hφ₂_strict.tendsto_atTop) hM₆
    (fun k ↦ (eLpNorm_mono_measure _ Measure.restrict_le_self).trans
      (hu6 (φ₁ (φ₂ k)))) hr1 hr6

end PlanarKPEnergy

end TauCeti
