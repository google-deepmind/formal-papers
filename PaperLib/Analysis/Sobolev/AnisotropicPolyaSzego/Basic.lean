/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The PaperLib contributors
-/
module

public import TauCeti.Analysis.Sobolev.W1p.Basic
public import TauCeti.MeasureTheory.Function.PreciseRepresentative

import Mathlib.Analysis.SpecialFunctions.ImproperIntegrals
import Mathlib.Analysis.SpecialFunctions.Pow.Integral
import Mathlib.MeasureTheory.Integral.IntervalIntegral.AbsolutelyContinuousFun
import TauCeti.Analysis.Sobolev.W1p.InteriorMorrey
import TauCeti.Analysis.Sobolev.W1p.PreciseRepresentative
import TauCeti.Analysis.Sobolev.WeakDeriv.Lipschitz
import TauCeti.Analysis.SpecialFunctions.Pow.NNReal
import TauCeti.MeasureTheory.Function.Lp.IntermediateExponent
import TauCeti.MeasureTheory.Function.Lp.Norm
import TauCeti.MeasureTheory.Function.Lp.TendstoExponentTop
import TauCeti.MeasureTheory.Measure.OpenPos

/-!
# Endpoint Sobolev Embeddings, Directional Line FTC, and Directional BBM Convergence

Foundational endpoint `L^1 ∩ L^∞` interpolation, canonical globally Lipschitz representatives
of `W^{1,∞}(ℝⁿ)` functions, fundamental theorem of calculus along lines with one-sided and
two-sided directional `L^p` increment bounds, and directional Bourgain–Brezis–Mironescu (BBM)
convergence (`s → 1⁻`) for fixed `1 ≤ p < ∞`.

## Main declarations

### 1. Arbitrary-measure `L¹ ∩ L^∞ → Lᵖ` and `p → ∞` convergence
* `MeasureTheory.MemLp.of_one_top`: `L¹ ∩ L^∞ ⊆ Lᵖ` for any `1 ≤ p ≤ ∞` on an arbitrary measure.
* `MeasureTheory.eLpNorm_rpow_le_top_mul_one`: interpolation bound
  `‖f‖_p^p ≤ ‖f‖_∞^(p - 1) ‖f‖_1` for `1 ≤ p < ∞`.
* `MeasureTheory.tendsto_eLpNorm_atTop_of_one_top` and
  `MeasureTheory.tendsto_toReal_eLpNorm_atTop_of_one_top`:
  convergence of `Lᵖ` seminorms to the `L^∞` seminorm as `p → ∞` for `f ∈ L¹ ∩ L^∞` on an
  arbitrary measure space.

### 2. Canonical continuous globally Lipschitz representative of `W^{1,∞}(E)`
* `AnisotropicSobolev.continuousRep`, `continuousRep_def`, `continuousRep_ae_eq`,
  `norm_continuousRep_le`, `abs_continuousRep_le`, `exists_lipschitzWith_continuousRep`,
  `continuous_continuousRep`, `memLp_continuousRep`, `memLp_one_continuousRep`,
  `memLp_continuousRep_of_one`.
* `AnisotropicSobolev.ae_differentiableAt_continuousRep` and
  `AnisotropicSobolev.fderiv_continuousRep_ae_eq`:
  Rademacher differentiability and weak-to-classical Fréchet derivative identification.
* `AnisotropicSobolev.toW1p`, `value_toW1p_ae`, `gradient_toW1p_ae`:
  interpolation embedding `W^{1,1}(E) ∩ W^{1,∞}(E) → W^{1,p}(E)` for `1 ≤ p ≤ ∞`.
* `AnisotropicSobolev.ofLipschitzMemLp`, `value_ofLipschitzMemLp_ae`,
  `continuousRep_ofLipschitzMemLp`, `gradient_ofLipschitzMemLp_ae`:
  construction of `W^{1,∞}(E)` elements from bounded globally Lipschitz functions.

### 3. FTC along lines and directional increment bounds
* `AnisotropicSobolev.continuousRep_sub_le_essSup`,
  `AnisotropicSobolev.abs_continuousRep_sub_le_essSup`:
  everywhere one-sided and two-sided Lipschitz bounds in terms of directional essential suprema.
* `AnisotropicSobolev.lintegral_posPart_sub_rpow_le`,
  `AnisotropicSobolev.lintegral_abs_sub_rpow_le`:
  extended-integral directional `L^p` increment estimates for `1 ≤ p`.
* `AnisotropicSobolev.integral_posPart_sub_rpow_le`, `integral_abs_sub_rpow_le`,
  `integral_posPart_sub_le`, `integral_abs_sub_le`:
  Bochner-integral directional `L^p` and `W^{1,1}` increment estimates.

### 4. Directional BBM convergence (`s → 1⁻`) and `W^{s,1}` finiteness
* `AnisotropicSobolev.integrableOn_Ioi_rpow_mul_integral_abs_sub_rpow`,
  `integrableOn_Ioi_rpow_mul_integral_posPart_sub_rpow`,
  `integrableOn_Ioi_rpow_mul_integral_abs_sub`,
  `lintegral_Ioi_rpow_mul_lintegral_abs_sub_ne_top`:
  integrability of fractional directional energies, including directional `W^{s,1}` finiteness.
* `AnisotropicSobolev.mul_integral_Ioi_abs_sub_rpow_le_uniform` and
  `AnisotropicSobolev.mul_integral_Ioi_posPart_sub_rpow_le_uniform`:
  uniform upper bounds for `s ∈ (1/2, 1)` and `‖ξ‖ ≤ 1`.
* `AnisotropicSobolev.tendsto_integral_Ioi_abs_sub_rpow`,
  `tendsto_integral_Ioi_posPart_sub_rpow`, `tendsto_integral_Ioi_negPart_sub_rpow`:
  symmetric and asymmetric directional BBM limits as `s → 1⁻`.

### 5. Witnesses on `EuclideanSpace ℝ (Fin 2)`
* `AnisotropicSobolev.exists_tent_w1p_top_memLp_one`: nontrivial compactly supported tent witness
  in `W^{1,1}(ℝ²) ∩ W^{1,∞}(ℝ²)`.
* `AnisotropicSobolev.const_one_memLp_top_not_memLp_one`: constant `1` belongs to `L^∞(ℝ²)`
  but not `L¹(ℝ²)`.

## References

* Trí Minh Lê, *Power-law asymptotics of fractional $L^p$ polar projection bodies*,
  arXiv:2601.05153 (2026) (source licensed under CC BY 4.0).
-/

@[expose] public section

noncomputable section

open Filter MeasureTheory Metric Set TopologicalSpace Topology
open scoped ENNReal Gradient InnerProductSpace NNReal

/-! ### 1. Arbitrary-measure `L¹ ∩ L^∞ → Lᵖ` and `p → ∞` convergence -/

namespace MeasureTheory

section Interpolation

variable {α ε : Type*} {mα : MeasurableSpace α} {μ : Measure α}
  [TopologicalSpace ε] [ContinuousENorm ε]

/-- A function in `L¹(μ) ∩ L^∞(μ)` belongs to `Lᵖ(μ)` for every `1 ≤ p ≤ ∞`, on an arbitrary
measure space. -/
theorem MemLp.of_one_top {f : α → ε} {p : ℝ≥0∞}
    (hf1 : MemLp f 1 μ) (hf_top : MemLp f ⊤ μ) (hp : 1 ≤ p) : MemLp f p μ :=
  hf1.of_le_of_le hf_top one_ne_zero hp le_top

/-- Interpolation bound `‖f‖_p^p ≤ ‖f‖_∞^(p - 1) ‖f‖_1` for `1 ≤ p < ∞` on an arbitrary measure
space. -/
theorem eLpNorm_rpow_le_top_mul_one {f : α → ε} {p : ℝ} (hp : 1 ≤ p) :
    eLpNorm f (ENNReal.ofReal p) μ ^ p ≤ eLpNorm f ⊤ μ ^ (p - 1) * eLpNorm f 1 μ := by
  have hp0 : 0 < p := zero_lt_one.trans_le hp
  have hθ : (1 / p : ℝ) ∈ Set.Icc (0 : ℝ) 1 :=
    ⟨by positivity, div_le_one_of_le₀ hp (by positivity)⟩
  have hexp : (ENNReal.ofReal p)⁻¹ =
      ENNReal.ofReal (1 - 1 / p) * (⊤ : ℝ≥0∞)⁻¹ + ENNReal.ofReal (1 / p) * (1 : ℝ≥0∞)⁻¹ := by
    simp only [ENNReal.inv_top, mul_zero, inv_one, mul_one, zero_add, one_div]
    rw [ENNReal.ofReal_inv_of_pos hp0]
  have hinterp := eLpNorm_le_eLpNorm_rpow_mul_eLpNorm_rpow (μ := μ) (f := f) hθ hexp
  calc eLpNorm f (ENNReal.ofReal p) μ ^ p
      ≤ (eLpNorm f ⊤ μ ^ (1 - 1 / p) * eLpNorm f 1 μ ^ (1 / p)) ^ p :=
        ENNReal.rpow_le_rpow hinterp hp0.le
    _ = (eLpNorm f ⊤ μ ^ (1 - 1 / p)) ^ p * (eLpNorm f 1 μ ^ (1 / p)) ^ p :=
        ENNReal.mul_rpow_of_nonneg _ _ hp0.le
    _ = eLpNorm f ⊤ μ ^ ((1 - 1 / p) * p) * eLpNorm f 1 μ ^ ((1 / p) * p) := by
        rw [← ENNReal.rpow_mul, ← ENNReal.rpow_mul]
    _ = eLpNorm f ⊤ μ ^ (p - 1) * eLpNorm f 1 μ := by
        have h1 : (1 - 1 / p) * p = p - 1 := by field_simp
        have h2 : (1 / p) * p = 1 := by field_simp
        rw [h1, h2, ENNReal.rpow_one]

end Interpolation

section TendstoTop

variable {α ε : Type*} [MeasurableSpace α] [TopologicalSpace ε] [ContinuousENorm ε]
  {μ : Measure α} {f : α → ε}

/-- **Convergence `‖f‖_p → ‖f‖_∞` on an arbitrary measure space** for `f ∈ L¹(μ) ∩ L^∞(μ)`. -/
theorem tendsto_eLpNorm_atTop_of_one_top
    (hf1 : eLpNorm f 1 μ ≠ ⊤) (hftop : eLpNorm f ⊤ μ ≠ ⊤) :
    Tendsto (fun p : ℝ≥0 ↦ eLpNorm f (p : ℝ≥0∞) μ) atTop (𝓝 (eLpNorm f ⊤ μ)) := by
  by_cases h0 : eLpNorm f ⊤ μ = 0
  · rw [h0]
    refine tendsto_const_nhds.congr' ?_
    filter_upwards [eventually_gt_atTop (1 : ℝ≥0)] with p hp
    have hp1 : (1 : ℝ) ≤ (p : ℝ) := by exact_mod_cast hp.le
    have hpow := eLpNorm_rpow_le_top_mul_one (μ := μ) (f := f) hp1
    rw [h0, ENNReal.zero_rpow_of_pos (sub_pos.2 (by exact_mod_cast hp)), zero_mul,
      nonpos_iff_eq_zero, ENNReal.rpow_eq_zero_iff] at hpow
    rcases hpow with ⟨h, -⟩ | ⟨-, hpneg⟩
    · simpa [ENNReal.ofReal_coe_nnreal] using h.symm
    · linarith
  by_cases hf10 : eLpNorm f 1 μ = 0
  · have hzero : ∀ p : ℝ≥0, 1 ≤ p → eLpNorm f (p : ℝ≥0∞) μ = 0 := fun p hp ↦ by
      have hpow := eLpNorm_rpow_le_top_mul_one (μ := μ) (f := f) (p := (p : ℝ))
        (by exact_mod_cast hp)
      rw [hf10, mul_zero, nonpos_iff_eq_zero, ENNReal.rpow_eq_zero_iff] at hpow
      rcases hpow with ⟨h, -⟩ | ⟨-, hpneg⟩
      · simpa [ENNReal.ofReal_coe_nnreal] using h
      · have : (1 : ℝ) ≤ (p : ℝ) := by exact_mod_cast hp
        linarith
    have hconst : Tendsto (fun p : ℝ≥0 ↦ eLpNorm f (p : ℝ≥0∞) μ) atTop (𝓝 0) :=
      tendsto_const_nhds.congr' (by
        filter_upwards [eventually_ge_atTop (1 : ℝ≥0)] with p hp; exact (hzero p hp).symm)
    have hle : eLpNorm f ⊤ μ ≤ 0 := hconst.liminf_eq ▸ TauCeti.eLpNorm_exponent_top_le_liminf
    exact absurd (le_antisymm hle zero_le) h0
  refine tendsto_of_le_liminf_of_limsup_le TauCeti.eLpNorm_exponent_top_le_liminf ?_
  lift eLpNorm f ⊤ μ to ℝ≥0 using hftop with c hc
  have hc0 : c ≠ 0 := by simpa [← hc] using h0
  have h1 : Tendsto (fun p : ℝ≥0 ↦ (c : ℝ≥0∞) ^ (1 - 1 / (p : ℝ))) atTop (𝓝 (c : ℝ≥0∞)) := by
    have hexp : Tendsto (fun p : ℝ≥0 ↦ 1 - 1 / (p : ℝ)) atTop (𝓝 (1 - 0)) :=
      tendsto_const_nhds.sub (tendsto_const_nhds.div_atTop (NNReal.tendsto_coe_atTop.2 tendsto_id))
    rw [sub_zero] at hexp
    have hnn := (tendsto_const_nhds (x := c)).nnrpow hexp (.inl hc0)
    rw [NNReal.rpow_one] at hnn
    refine (ENNReal.tendsto_coe.2 hnn).congr' ?_
    filter_upwards [eventually_ge_atTop (1 : ℝ≥0)] with p hp
    have hnn_exp : 0 ≤ 1 - 1 / (p : ℝ) := by
      have : 1 / (p : ℝ) ≤ 1 := div_le_one_of_le₀ (by exact_mod_cast hp) (by positivity)
      linarith
    rw [ENNReal.coe_rpow_of_nonneg c hnn_exp]
  have h2 : Tendsto (fun p : ℝ≥0 ↦ eLpNorm f 1 μ ^ (1 / (p : ℝ))) atTop (𝓝 1) :=
    (ENNReal.tendsto_rpow_one_div_atTop hf10 hf1).comp (NNReal.tendsto_coe_atTop.2 tendsto_id)
  have hprod : Tendsto (fun p : ℝ≥0 ↦
      (c : ℝ≥0∞) ^ (1 - 1 / (p : ℝ)) * eLpNorm f 1 μ ^ (1 / (p : ℝ))) atTop (𝓝 (c : ℝ≥0∞)) := by
    simpa only [mul_one] using ENNReal.Tendsto.mul h1 (Or.inr ENNReal.one_ne_top) h2 (by simp)
  refine (limsup_le_limsup ?_).trans_eq hprod.limsup_eq
  filter_upwards [eventually_ge_atTop (1 : ℝ≥0)] with p hp
  have hp1 : (1 : ℝ) ≤ (p : ℝ) := by exact_mod_cast hp
  have hp0 : (0 : ℝ) < (p : ℝ) := zero_lt_one.trans_le hp1
  have hpow := ENNReal.rpow_le_rpow (eLpNorm_rpow_le_top_mul_one (μ := μ) (f := f) hp1)
    (by positivity : (0 : ℝ) ≤ 1 / (p : ℝ))
  rw [ENNReal.mul_rpow_of_nonneg _ _ (by positivity), ← ENNReal.rpow_mul,
    ← ENNReal.rpow_mul, ENNReal.ofReal_coe_nnreal, mul_one_div_cancel hp0.ne', ENNReal.rpow_one,
    show (p - 1) * (1 / (p : ℝ)) = 1 - 1 / (p : ℝ) by field_simp, ← hc] at hpow
  exact hpow

/-- Real-exponent convergence `(eLpNorm f (ENNReal.ofReal p) μ).toReal → (eLpNorm f ⊤ μ).toReal`
as `p → ∞` on an arbitrary measure space for `f ∈ L¹(μ) ∩ L^∞(μ)`. -/
theorem tendsto_toReal_eLpNorm_atTop_of_one_top
    (hf1 : eLpNorm f 1 μ ≠ ⊤) (hftop : eLpNorm f ⊤ μ ≠ ⊤) :
    Tendsto (fun p : ℝ ↦ (eLpNorm f (ENNReal.ofReal p) μ).toReal)
      atTop (𝓝 (eLpNorm f ⊤ μ).toReal) := by
  have htoNNReal : Tendsto Real.toNNReal atTop atTop :=
    tendsto_atTop_atTop.2 fun b ↦ ⟨(b : ℝ), fun x hx ↦
      (Real.le_toNNReal_iff_coe_le ((NNReal.coe_nonneg b).trans hx)).2 hx⟩
  have hlim := ((ENNReal.tendsto_toReal hftop).comp
    (tendsto_eLpNorm_atTop_of_one_top hf1 hftop)).comp htoNNReal
  exact hlim.congr' (Eventually.of_forall fun _ ↦ rfl)

end TendstoTop

end MeasureTheory

/-! ### 2. Canonical continuous globally Lipschitz representative of `W^{1,∞}(E)` -/

namespace AnisotropicSobolev

open TauCeti
open TauCeti (W1p)

private theorem restrict_top_le {E : Type*} [MeasurableSpace E] [TopologicalSpace E]
    (mu : Measure E) : mu.restrict ((⊤ : Opens E) : Set E) ≤ mu :=
  Measure.restrict_le_self

private theorem le_restrict_top {E : Type*} [MeasurableSpace E] [TopologicalSpace E]
    (mu : Measure E) : mu ≤ mu.restrict ((⊤ : Opens E) : Set E) := by
  simp

section ContinuousRepDef

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  [MeasurableSpace E] [BorelSpace E] {mu : Measure E} [mu.IsAddHaarMeasure]

/-- Canonical continuous globally Lipschitz representative of `u : W1p mu ⊤ ∞`, given by its
precise representative `TauCeti.MeasureTheory.preciseRepresentative`. -/
def continuousRep (u : W1p mu ⊤ ∞) : E → ℝ :=
  TauCeti.MeasureTheory.preciseRepresentative mu (W1p.value u)

/-- Definitional formula for `AnisotropicSobolev.continuousRep`. -/
theorem continuousRep_def (u : W1p mu ⊤ ∞) :
    continuousRep u = TauCeti.MeasureTheory.preciseRepresentative mu (W1p.value u) :=
  rfl

end ContinuousRepDef

section ContinuousRep

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
  [MeasurableSpace E] [BorelSpace E] {mu : Measure E} [mu.IsAddHaarMeasure]

/-- `continuousRep u` agrees `mu`-almost everywhere with `W1p.value u`. -/
theorem continuousRep_ae_eq (u : W1p mu ⊤ ∞) :
    continuousRep u =ᵐ[mu] W1p.value u :=
  (W1p.ae_eq_preciseRepresentative u).symm.filter_mono (ae_mono (le_restrict_top mu))

/-- `continuousRep u` is bounded pointwise everywhere by `‖W1p.value u‖`. -/
theorem norm_continuousRep_le (u : W1p mu ⊤ ∞) (x : E) :
    ‖continuousRep u x‖ ≤ ‖W1p.value u‖ :=
  W1p.norm_preciseRepresentative_le u (by simp)

/-- `continuousRep u` is bounded in absolute value everywhere by `‖W1p.value u‖`. -/
theorem abs_continuousRep_le (u : W1p mu ⊤ ∞) (x : E) :
    |continuousRep u x| ≤ ‖W1p.value u‖ := by
  simpa only [Real.norm_eq_abs] using norm_continuousRep_le u x

/-- `continuousRep u` is globally Lipschitz on `E`. -/
theorem exists_lipschitzWith_continuousRep (u : W1p mu ⊤ ∞) :
    ∃ K : ℝ≥0, LipschitzWith K (continuousRep u) := by
  obtain ⟨C, hC, hdist⟩ := W1p.exists_dist_preciseRepresentative_le_top (E := E) (mu := mu)
  refine ⟨(C * ‖W1p.gradient u‖).toNNReal, LipschitzWith.of_dist_le_mul fun x y ↦ ?_⟩
  rw [Real.coe_toNNReal _ (mul_nonneg hC.le (norm_nonneg _))]
  exact hdist u (by simp)

/-- `continuousRep u` is continuous on `E`. -/
theorem continuous_continuousRep (u : W1p mu ⊤ ∞) : Continuous (continuousRep u) :=
  let ⟨_, hK⟩ := exists_lipschitzWith_continuousRep u
  hK.continuous

/-- `continuousRep u` belongs to `L^∞(mu)`. -/
theorem memLp_continuousRep (u : W1p mu ⊤ ∞) : MemLp (continuousRep u) ∞ mu :=
  (W1p.memLp_value u).ae_eq (continuousRep_ae_eq u).symm

/-- If `W1p.value u ∈ L¹(mu)`, then `continuousRep u ∈ L¹(mu)`. -/
theorem memLp_one_continuousRep (u : W1p mu ⊤ ∞)
    (hv1 : MemLp (W1p.value u : E → ℝ) 1 mu) : MemLp (continuousRep u) 1 mu :=
  hv1.ae_eq (continuousRep_ae_eq u).symm

/-- If `W1p.value u ∈ L¹(mu)`, then `continuousRep u ∈ Lᵖ(mu)` for all `1 ≤ p ≤ ∞`. -/
theorem memLp_continuousRep_of_one (u : W1p mu ⊤ ∞)
    (hv1 : MemLp (W1p.value u : E → ℝ) 1 mu) {p : ℝ≥0∞} (hp : 1 ≤ p) :
    MemLp (continuousRep u) p mu :=
  (memLp_one_continuousRep u hv1).of_one_top (memLp_continuousRep u) hp

@[simp]
theorem continuousRep_zero : continuousRep (0 : W1p mu ⊤ ∞) = 0 := by
  refine ((continuous_continuousRep (0 : W1p mu ⊤ ∞)).ae_eq_iff_eq mu continuous_zero).1 ?_
  refine (continuousRep_ae_eq (0 : W1p mu ⊤ ∞)).trans ?_
  have hv : W1p.value (0 : W1p mu ⊤ ∞) = 0 := map_zero _
  rw [hv]
  exact (Lp.coeFn_zero ℝ ∞ (mu.restrict ((⊤ : Opens E) : Set E))).filter_mono
    (ae_mono (le_restrict_top mu))

@[simp]
theorem continuousRep_neg (u : W1p mu ⊤ ∞) : continuousRep (-u) = -continuousRep u := by
  refine ((continuous_continuousRep (-u)).ae_eq_iff_eq mu (continuous_continuousRep u).neg).1 ?_
  refine (continuousRep_ae_eq (-u)).trans ?_
  have hneg : (W1p.value (-u) : E → ℝ) =ᵐ[mu] -⇑(W1p.value u) :=
    (W1p.value_neg_ae u).filter_mono (ae_mono (le_restrict_top mu))
  exact hneg.trans (continuousRep_ae_eq u).symm.neg

@[simp]
theorem continuousRep_add (u v : W1p mu ⊤ ∞) :
    continuousRep (u + v) = continuousRep u + continuousRep v := by
  refine ((continuous_continuousRep (u + v)).ae_eq_iff_eq mu
    ((continuous_continuousRep u).add (continuous_continuousRep v))).1 ?_
  refine (continuousRep_ae_eq (u + v)).trans ?_
  have hadd : (W1p.value (u + v) : E → ℝ) =ᵐ[mu] ⇑(W1p.value u) + ⇑(W1p.value v) :=
    (W1p.value_add_ae u v).filter_mono (ae_mono (le_restrict_top mu))
  exact hadd.trans ((continuousRep_ae_eq u).symm.add (continuousRep_ae_eq v).symm)

@[simp]
theorem continuousRep_sub (u v : W1p mu ⊤ ∞) :
    continuousRep (u - v) = continuousRep u - continuousRep v := by
  rw [sub_eq_add_neg, continuousRep_add, continuousRep_neg, sub_eq_add_neg]

@[simp]
theorem continuousRep_smul (c : ℝ) (u : W1p mu ⊤ ∞) :
    continuousRep (c • u) = c • continuousRep u := by
  refine ((continuous_continuousRep (c • u)).ae_eq_iff_eq mu
    (continuous_const.smul (continuous_continuousRep u))).1 ?_
  refine (continuousRep_ae_eq (c • u)).trans ?_
  have hsmul : (W1p.value (c • u) : E → ℝ) =ᵐ[mu] c • ⇑(W1p.value u) :=
    (W1p.value_smul_ae c u).filter_mono (ae_mono (le_restrict_top mu))
  exact hsmul.trans ((continuousRep_ae_eq u).symm.const_smul c)

/-- By Rademacher's theorem, `continuousRep u` is Fréchet differentiable `mu`-almost everywhere. -/
theorem ae_differentiableAt_continuousRep (u : W1p mu ⊤ ∞) :
    ∀ᵐ x ∂mu, DifferentiableAt ℝ (continuousRep u) x :=
  let ⟨_, hK⟩ := exists_lipschitzWith_continuousRep u
  hK.ae_differentiableAt

/-- The Fréchet derivative of `continuousRep u` agrees `mu`-almost everywhere with the functional
`innerSL ℝ (W1p.gradient u x)` induced by the weak gradient. -/
theorem fderiv_continuousRep_ae_eq (u : W1p mu ⊤ ∞) :
    ∀ᵐ x ∂mu, fderiv ℝ (continuousRep u) x = innerSL ℝ (W1p.gradient u x) := by
  obtain ⟨_, hK⟩ := exists_lipschitzWith_continuousRep u
  have hweak_f : HasWeakFDerivOn mu ⊤ (continuousRep u) (fderiv ℝ (continuousRep u)) :=
    (hK.locallyLipschitz.locallyLipschitzOn (s := ((⊤ : Opens E) : Set E))).hasWeakFDerivOn_fderiv
  have hweak_u : HasWeakFDerivOn mu ⊤ (continuousRep u) (fun x ↦ innerSL ℝ (W1p.gradient u x)) :=
    (W1p.hasWeakFDerivOn u).congr_ae
      ((continuousRep_ae_eq u).symm.filter_mono (ae_mono (restrict_top_le mu)))
  exact (hweak_f.ae_eq hweak_u).filter_mono (ae_mono (le_restrict_top mu))

/-- Embedding `W^{1,1}(E) ∩ W^{1,∞}(E) → W^{1,p}(E)` for every `1 ≤ p ≤ ∞`. -/
def toW1p (u : W1p mu ⊤ ∞) (hv1 : MemLp (W1p.value u : E → ℝ) 1 mu)
    (hg1 : MemLp (W1p.gradient u : E → E) 1 mu) (p : ℝ≥0∞) [Fact (1 ≤ p)] : W1p mu ⊤ p :=
  have hvp : MemLp (W1p.value u : E → ℝ) p (mu.restrict ((⊤ : Opens E) : Set E)) :=
    (hv1.of_one_top (W1p.memLp_value u) Fact.out).mono_measure Measure.restrict_le_self
  have hgp : MemLp (W1p.gradient u : E → E) p (mu.restrict ((⊤ : Opens E) : Set E)) :=
    have hg_top : MemLp (W1p.gradient u : E → E) ∞ mu :=
      (Lp.memLp (W1p.gradient u)).mono_measure (by simp)
    (hg1.of_one_top hg_top Fact.out).mono_measure Measure.restrict_le_self
  W1p.mk (hvp.toLp _) (hgp.toLp _) <| by
    refine ((W1p.hasWeakFDerivOn u).congr_ae hvp.coeFn_toLp.symm).congr_ae_deriv ?_
    filter_upwards [hgp.coeFn_toLp] with x hx
    rw [hx]

/-- The value component of `toW1p u hv1 hg1 p` agrees `mu`-a.e. with `W1p.value u`. -/
theorem value_toW1p_ae (u : W1p mu ⊤ ∞) (hv1 : MemLp (W1p.value u : E → ℝ) 1 mu)
    (hg1 : MemLp (W1p.gradient u : E → E) 1 mu) (p : ℝ≥0∞) [Fact (1 ≤ p)] :
    W1p.value (toW1p u hv1 hg1 p) =ᵐ[mu] W1p.value u := by
  have hvp : MemLp (W1p.value u : E → ℝ) p (mu.restrict ((⊤ : Opens E) : Set E)) :=
    (hv1.of_one_top (W1p.memLp_value u) Fact.out).mono_measure (restrict_top_le mu)
  rw [toW1p, W1p.value_mk]
  exact hvp.coeFn_toLp.filter_mono (ae_mono (le_restrict_top mu))

/-- The weak gradient of `toW1p u hv1 hg1 p` agrees `mu`-a.e. with `W1p.gradient u`. -/
theorem gradient_toW1p_ae (u : W1p mu ⊤ ∞) (hv1 : MemLp (W1p.value u : E → ℝ) 1 mu)
    (hg1 : MemLp (W1p.gradient u : E → E) 1 mu) (p : ℝ≥0∞) [Fact (1 ≤ p)] :
    W1p.gradient (toW1p u hv1 hg1 p) =ᵐ[mu] W1p.gradient u := by
  have hg_top : MemLp (W1p.gradient u : E → E) ∞ mu :=
    (Lp.memLp (W1p.gradient u)).mono_measure (le_restrict_top mu)
  have hgp : MemLp (W1p.gradient u : E → E) p (mu.restrict ((⊤ : Opens E) : Set E)) :=
    (hg1.of_one_top hg_top Fact.out).mono_measure (restrict_top_le mu)
  rw [toW1p, W1p.gradient_mk]
  exact hgp.coeFn_toLp.filter_mono (ae_mono (le_restrict_top mu))

/-- Construct an element of `W^{1,∞}(E)` from a bounded globally Lipschitz function `f : E → ℝ`. -/
def ofLipschitzMemLp (f : E → ℝ) (hlip : ∃ K : ℝ≥0, LipschitzWith K f)
    (hbdd : ∃ M : ℝ, ∀ x : E, |f x| ≤ M) : W1p mu ⊤ ∞ :=
  have hf_mem : MemLp f ∞ (mu.restrict ((⊤ : Opens E) : Set E)) := by
    obtain ⟨_, hK⟩ := hlip
    obtain ⟨M, hM⟩ := hbdd
    exact memLp_top_of_bound hK.continuous.aestronglyMeasurable M
      (.of_forall fun x ↦ by simpa only [Real.norm_eq_abs] using hM x)
  have hg_mem : MemLp (∇ f) ∞ (mu.restrict ((⊤ : Opens E) : Set E)) := by
    obtain ⟨K, hK⟩ := hlip
    exact memLp_top_of_bound (TauCeti.measurable_gradient f).aestronglyMeasurable (K : ℝ)
      (.of_forall fun x ↦ by
        rw [TauCeti.norm_gradient_eq_norm_fderiv]
        exact norm_fderiv_le_of_lipschitz ℝ hK)
  have hweak : HasWeakFDerivOn mu ⊤ f (fun x ↦ innerSL ℝ (∇ f x)) := by
    obtain ⟨_, hK⟩ := hlip
    have hweak_fderiv :=
      (hK.locallyLipschitz.locallyLipschitzOn (s := ((⊤ : Opens E) : Set E))).hasWeakFDerivOn_fderiv
        (μ := mu)
    refine hweak_fderiv.congr_ae_deriv (.of_forall fun x ↦ ?_)
    exact toDual_gradient.symm
  W1p.mk (hf_mem.toLp f) (hg_mem.toLp (∇ f)) <| by
    refine (hweak.congr_ae hf_mem.coeFn_toLp.symm).congr_ae_deriv ?_
    filter_upwards [hg_mem.coeFn_toLp] with x hx
    rw [hx]

/-- The value component of `ofLipschitzMemLp` agrees `mu`-a.e. with `f`. -/
theorem value_ofLipschitzMemLp_ae (f : E → ℝ) (hlip : ∃ K : ℝ≥0, LipschitzWith K f)
    (hbdd : ∃ M : ℝ, ∀ x : E, |f x| ≤ M) :
    W1p.value (ofLipschitzMemLp (mu := mu) f hlip hbdd) =ᵐ[mu] f := by
  have ⟨_, hK⟩ := hlip
  have ⟨M, hM⟩ := hbdd
  have hf_mem : MemLp f ∞ (mu.restrict ((⊤ : Opens E) : Set E)) :=
    memLp_top_of_bound hK.continuous.aestronglyMeasurable M
      (.of_forall fun x ↦ by simpa only [Real.norm_eq_abs] using hM x)
  rw [ofLipschitzMemLp, W1p.value_mk]
  exact hf_mem.coeFn_toLp.filter_mono (ae_mono (le_restrict_top mu))

/-- The canonical continuous representative of `ofLipschitzMemLp f` equals `f` everywhere on `E`. -/
@[simp]
theorem continuousRep_ofLipschitzMemLp (f : E → ℝ) (hlip : ∃ K : ℝ≥0, LipschitzWith K f)
    (hbdd : ∃ M : ℝ, ∀ x : E, |f x| ≤ M) :
    continuousRep (ofLipschitzMemLp (mu := mu) f hlip hbdd) = f := by
  have ⟨_, hK⟩ := hlip
  exact ((continuous_continuousRep _).ae_eq_iff_eq mu hK.continuous).1
    ((continuousRep_ae_eq _).trans (value_ofLipschitzMemLp_ae f hlip hbdd))

/-- The weak gradient of `ofLipschitzMemLp f` agrees `mu`-a.e. with `∇ f`. -/
theorem gradient_ofLipschitzMemLp_ae (f : E → ℝ) (hlip : ∃ K : ℝ≥0, LipschitzWith K f)
    (hbdd : ∃ M : ℝ, ∀ x : E, |f x| ≤ M) :
    W1p.gradient (ofLipschitzMemLp (mu := mu) f hlip hbdd) =ᵐ[mu] ∇ f := by
  have ⟨K, hK⟩ := hlip
  have hg_mem : MemLp (∇ f) ∞ (mu.restrict ((⊤ : Opens E) : Set E)) :=
    memLp_top_of_bound (TauCeti.measurable_gradient f).aestronglyMeasurable (K : ℝ)
      (.of_forall fun x ↦ by
        rw [TauCeti.norm_gradient_eq_norm_fderiv]
        exact norm_fderiv_le_of_lipschitz ℝ hK)
  rw [ofLipschitzMemLp, W1p.gradient_mk]
  exact hg_mem.coeFn_toLp.filter_mono (ae_mono (le_restrict_top mu))

end ContinuousRep

/-! ### 3. FTC along lines and directional increment bounds -/

section LineFTC

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
  [MeasurableSpace E] [BorelSpace E] {mu : Measure E} [mu.IsAddHaarMeasure]

/-- Fubini transport along segments: any `mu`-almost-everywhere property holds `volume`-a.e. along
the segment `t ↦ y + t • ξ` (`t ∈ Icc 0 t₀`) for `mu`-a.e. starting point `y`. -/
private theorem ae_ae_add_smul_of_ae (ξ : E) (t₀ : ℝ) {P : E → Prop}
    (hP : ∀ᵐ z ∂mu, P z) :
    ∀ᵐ y ∂mu, ∀ᵐ τ ∂volume.restrict (Icc (0 : ℝ) t₀), P (y + τ • ξ) := by
  set N : Set E := toMeasurable mu {z : E | ¬ P z}
  have hNm : MeasurableSet N := measurableSet_toMeasurable mu _
  have hN0 : mu N = 0 := by
    rw [measure_toMeasurable]
    exact ae_iff.1 hP
  have hsub : {z : E | ¬ P z} ⊆ N := subset_toMeasurable mu _
  have hjoint : MeasurableSet {p : E × ℝ | p.1 + p.2 • ξ ∉ N} :=
    hNm.compl.preimage (by fun_prop : Continuous fun p : E × ℝ ↦ p.1 + p.2 • ξ).measurable
  have hswap : ∀ᵐ y ∂mu, ∀ᵐ τ ∂volume.restrict (Icc (0 : ℝ) t₀), y + τ • ξ ∉ N :=
    (Measure.ae_ae_comm (μ := mu) (ν := volume.restrict (Icc (0 : ℝ) t₀)) hjoint).2 <|
      Eventually.of_forall fun τ ↦ by
        have hq := (measurePreserving_add_right mu (τ • ξ)).quasiMeasurePreserving.tendsto_ae
        exact hq.eventually (measure_eq_zero_iff_ae_notMem.1 hN0)
  filter_upwards [hswap] with y hy
  filter_upwards [hy] with τ hτ
  exact not_not.1 fun hnot ↦ hτ (hsub hnot)

/-- On almost every line segment `[y, y + t • ξ]` (`0 ≤ t`), `⟪W1p.gradient u (y + τ • ξ), ξ⟫_ℝ`
is interval-integrable on `0..t` and integrates to `u*(y + t • ξ) - u*(y)`. -/
private theorem ae_continuousRep_sub_eq_intervalIntegral (u : W1p mu ⊤ ∞) (ξ : E) {t : ℝ}
    (ht : 0 ≤ t) :
    ∀ᵐ y ∂mu, IntervalIntegrable (fun τ : ℝ ↦ ⟪W1p.gradient u (y + τ • ξ), ξ⟫_ℝ) volume 0 t ∧
      continuousRep u (y + t • ξ) - continuousRep u y =
        ∫ τ in (0 : ℝ)..t, ⟪W1p.gradient u (y + τ • ξ), ξ⟫_ℝ := by
  obtain ⟨K, hK⟩ := exists_lipschitzWith_continuousRep u
  have hP : ∀ᵐ z ∂mu, DifferentiableAt ℝ (continuousRep u) z ∧
      fderiv ℝ (continuousRep u) z = innerSL ℝ (W1p.gradient u z) :=
    (ae_differentiableAt_continuousRep u).and (fderiv_continuousRep_ae_eq u)
  filter_upwards [ae_ae_add_smul_of_ae ξ t hP] with y hy
  have hline : LipschitzWith (K * ‖ξ‖₊) (fun τ : ℝ ↦ continuousRep u (y + τ • ξ)) :=
    hK.comp (LipschitzWith.of_dist_le_mul fun a b ↦ by
      rw [dist_eq_norm, add_sub_add_left_eq_sub, ← sub_smul, norm_smul, Real.norm_eq_abs,
        ← Real.dist_eq, mul_comm, coe_nnNorm])
  have hAC : AbsolutelyContinuousOnInterval (fun τ : ℝ ↦ continuousRep u (y + τ • ξ)) 0 t :=
    hline.lipschitzOnWith.absolutelyContinuousOnInterval
  have hae_deriv : ∀ᵐ τ ∂volume.restrict (uIoc 0 t),
      deriv (fun s : ℝ ↦ continuousRep u (y + s • ξ)) τ =
        ⟪W1p.gradient u (y + τ • ξ), ξ⟫_ℝ := by
    have hyIoc : ∀ᵐ τ ∂volume.restrict (Ioc (0 : ℝ) t),
        DifferentiableAt ℝ (continuousRep u) (y + τ • ξ) ∧
        fderiv ℝ (continuousRep u) (y + τ • ξ) = innerSL ℝ (W1p.gradient u (y + τ • ξ)) := by
      simpa only [restrict_Ioc_eq_restrict_Icc] using
        ae_restrict_of_ae_restrict_of_subset Ioc_subset_Icc_self hy
    rw [uIoc_of_le ht]
    filter_upwards [hyIoc] with τ ⟨hdiff, hfd⟩
    have hd : HasDerivAt (fun s : ℝ ↦ continuousRep u (y + s • ξ))
        (fderiv ℝ (continuousRep u) (y + τ • ξ) ξ) τ := by
      have harg : HasDerivAt (fun s : ℝ ↦ y + s • ξ) ξ τ := by
        simpa only [one_smul, id_eq] using ((hasDerivAt_id τ).smul_const ξ).const_add y
      exact hdiff.hasFDerivAt.comp_hasDerivAt τ harg
    rw [hd.deriv, hfd, innerSL_apply_apply]
  have hint_deriv : IntegrableOn (deriv fun τ : ℝ ↦ continuousRep u (y + τ • ξ)) (uIoc 0 t) :=
    intervalIntegrable_iff.1 hAC.intervalIntegrable_deriv
  have hint_grad : IntervalIntegrable (fun τ : ℝ ↦ ⟪W1p.gradient u (y + τ • ξ), ξ⟫_ℝ)
      volume 0 t :=
    intervalIntegrable_iff.2 (hint_deriv.congr hae_deriv)
  refine ⟨hint_grad, ?_⟩
  have hFTC := hAC.integral_deriv_eq_sub
  simp only [zero_smul, add_zero] at hFTC
  rw [← hFTC]
  exact intervalIntegral.integral_congr_ae
    ((ae_restrict_iff' measurableSet_uIoc).1 hae_deriv)

/-- Common `∫⁻` directional `Lᵖ` increment inequality from `H (y + τ • ξ)` along `[0, t]`. -/
private theorem lintegral_rpow_le_of_ae_le_lintegral_Icc {ξ : E} {t p : ℝ} (hp : 1 ≤ p)
    (ht : 0 ≤ t) {F H : E → ℝ≥0∞} (hHm : AEMeasurable H mu)
    (hbound : ∀ᵐ y ∂mu, F y ≤ ∫⁻ τ in Icc (0 : ℝ) t, H (y + τ • ξ)) :
    ∫⁻ y : E, F y ^ p ∂mu ≤ ENNReal.ofReal (t ^ p) * ∫⁻ y : E, H y ^ p ∂mu := by
  have hp0 : 0 < p := zero_lt_one.trans_le hp
  set H₀ : E → ℝ≥0∞ := hHm.mk H
  have hH₀m : Measurable H₀ := hHm.measurable_mk
  have hH₀ae : H =ᵐ[mu] H₀ := hHm.ae_eq_mk
  have hswap : ∀ᵐ y ∂mu, ∀ᵐ τ ∂volume.restrict (Icc (0 : ℝ) t), H (y + τ • ξ) = H₀ (y + τ • ξ) :=
    ae_ae_add_smul_of_ae ξ t hH₀ae
  have hF_H₀ : ∀ᵐ y ∂mu, F y ≤ ∫⁻ τ in Icc (0 : ℝ) t, H₀ (y + τ • ξ) := by
    filter_upwards [hbound, hswap] with y hy hyH
    exact hy.trans_eq (lintegral_congr_ae hyH)
  rcases ht.eq_or_lt with rfl | ht_pos
  · have hF0 : ∀ᵐ y ∂mu, F y = 0 := by
      filter_upwards [hF_H₀] with y hy
      have hI0 : (∫⁻ τ in Icc (0 : ℝ) 0, H₀ (y + τ • ξ)) = 0 := by simp
      rw [hI0, nonpos_iff_eq_zero] at hy
      exact hy
    have hF0_pow : (fun x ↦ F x ^ p) =ᵐ[mu] fun _ ↦ (0 : ℝ≥0∞) :=
      hF0.mono fun x hx ↦ by simp [hx, hp0]
    rw [lintegral_congr_ae hF0_pow]
    simp
  have hjoint : Measurable fun z : E × ℝ ↦ H₀ (z.1 + z.2 • ξ) :=
    hH₀m.comp (by fun_prop : Continuous fun z : E × ℝ ↦ z.1 + z.2 • ξ).measurable
  have huniv : (volume.restrict (Icc (0 : ℝ) t)) Set.univ = ENNReal.ofReal t := by
    rw [Measure.restrict_apply_univ, Real.volume_Icc, sub_zero]
  have hF_pow : ∀ᵐ y ∂mu, F y ^ p ≤
      ENNReal.ofReal t ^ (p - 1) * ∫⁻ τ in Icc (0 : ℝ) t, H₀ (y + τ • ξ) ^ p := by
    filter_upwards [hF_H₀] with y hy
    calc F y ^ p
        ≤ (∫⁻ τ in Icc (0 : ℝ) t, H₀ (y + τ • ξ)) ^ p := ENNReal.rpow_le_rpow hy hp0.le
      _ ≤ (volume.restrict (Icc (0 : ℝ) t)) Set.univ ^ (p - 1) *
            ∫⁻ τ in Icc (0 : ℝ) t, H₀ (y + τ • ξ) ^ p :=
          TauCeti.rpow_lintegral_le_measure_univ_rpow_mul (μ := volume.restrict (Icc (0 : ℝ) t))
            (u := fun τ : ℝ ↦ H₀ (y + τ • ξ)) hp
      _ = ENNReal.ofReal t ^ (p - 1) * ∫⁻ τ in Icc (0 : ℝ) t, H₀ (y + τ • ξ) ^ p := by
          rw [huniv]
  have ht_pow : ENNReal.ofReal t ^ (p - 1) * ENNReal.ofReal t = ENNReal.ofReal (t ^ p) := by
    rw [ENNReal.ofReal_rpow_of_pos ht_pos, ← ENNReal.ofReal_mul (Real.rpow_nonneg ht_pos.le _),
      ← Real.rpow_add_one ht_pos.ne', sub_add_cancel]
  calc ∫⁻ y : E, F y ^ p ∂mu
      ≤ ∫⁻ y : E, ENNReal.ofReal t ^ (p - 1) *
          (∫⁻ τ in Icc (0 : ℝ) t, H₀ (y + τ • ξ) ^ p) ∂mu := lintegral_mono_ae hF_pow
    _ = ENNReal.ofReal t ^ (p - 1) *
          ∫⁻ y : E, (∫⁻ τ in Icc (0 : ℝ) t, H₀ (y + τ • ξ) ^ p) ∂mu := by
        rw [lintegral_const_mul' _ _ (ENNReal.rpow_ne_top_of_nonneg (sub_nonneg.2 hp)
          ENNReal.ofReal_ne_top)]
    _ = ENNReal.ofReal t ^ (p - 1) *
          ∫⁻ τ in Icc (0 : ℝ) t, ∫⁻ y : E, H₀ (y + τ • ξ) ^ p ∂mu := by
        congr 1
        exact lintegral_lintegral_swap (f := fun y τ ↦ H₀ (y + τ • ξ) ^ p)
          (hjoint.pow_const p).aemeasurable
    _ = ENNReal.ofReal t ^ (p - 1) *
          ∫⁻ _ in Icc (0 : ℝ) t, ∫⁻ y : E, H₀ y ^ p ∂mu := by
        congr 1
        refine setLIntegral_congr_fun measurableSet_Icc fun τ _ ↦ ?_
        exact lintegral_add_right_eq_self (fun y ↦ H₀ y ^ p) (τ • ξ)
    _ = ENNReal.ofReal t ^ (p - 1) * (ENNReal.ofReal t * ∫⁻ y : E, H₀ y ^ p ∂mu) := by
        rw [setLIntegral_const, Real.volume_Icc, sub_zero, mul_comm (∫⁻ y, H₀ y ^ p ∂mu)]
    _ = ENNReal.ofReal (t ^ p) * ∫⁻ y : E, H y ^ p ∂mu := by
        rw [← mul_assoc, ht_pow]
        congr 1
        exact lintegral_congr_ae (hH₀ae.symm.mono fun y hy ↦ congrArg (· ^ p) hy)

/-- **One-sided pointwise increment bound** everywhere on `E`: for all `x ξ : E` and `0 ≤ t`,
`continuousRep u (x + t • ξ) - continuousRep u x` is at most `t` times the essential supremum
of the positive part of `⟪W1p.gradient u ·, ξ⟫_ℝ`. -/
theorem continuousRep_sub_le_essSup (u : W1p mu ⊤ ∞) (x ξ : E) {t : ℝ} (ht : 0 ≤ t) :
    continuousRep u (x + t • ξ) - continuousRep u x ≤
      t * (eLpNorm (fun z ↦ max ⟪W1p.gradient u z, ξ⟫_ℝ 0) ⊤ mu).toReal := by
  set M : ℝ := (eLpNorm (fun z ↦ max ⟪W1p.gradient u z, ξ⟫_ℝ 0) ⊤ mu).toReal
  have hg_mem : MemLp (fun z ↦ max ⟪W1p.gradient u z, ξ⟫_ℝ 0) ∞ mu := by
    have h1 : MemLp (fun z ↦ ⟪W1p.gradient u z, ξ⟫_ℝ) ∞ mu := by
      have hg := (Lp.memLp (W1p.gradient u)).mono_measure (le_restrict_top mu)
      simpa only [real_inner_comm] using hg.const_inner ξ
    refine h1.mono ((continuous_id.max continuous_const).comp_aestronglyMeasurable
      h1.aestronglyMeasurable) (.of_forall fun z ↦ ?_)
    simp only [Real.norm_eq_abs, abs_le]
    exact ⟨by linarith [le_max_right ⟪W1p.gradient u z, ξ⟫_ℝ (0 : ℝ),
      abs_nonneg ⟪W1p.gradient u z, ξ⟫_ℝ], max_le (le_abs_self _) (abs_nonneg _)⟩
  have hM_ae : ∀ᵐ z ∂mu, max ⟪W1p.gradient u z, ξ⟫_ℝ 0 ≤ M := by
    filter_upwards [ae_le_lpNorm_exponent_top hg_mem] with z hz
    rw [Real.norm_eq_abs, ← toReal_eLpNorm] at hz
    exact (le_abs_self _).trans hz
  have h_ae : ∀ᵐ y ∂mu, continuousRep u (y + t • ξ) - continuousRep u y ≤ t * M := by
    filter_upwards [ae_continuousRep_sub_eq_intervalIntegral u ξ ht,
      ae_ae_add_smul_of_ae ξ t hM_ae] with y ⟨hint, hy⟩ hyM
    rw [hy]
    have hM_Icc : ∀ᵐ τ ∂volume.restrict (Icc (0 : ℝ) t),
        ⟪W1p.gradient u (y + τ • ξ), ξ⟫_ℝ ≤ M :=
      hyM.mono fun _ hτ ↦ (le_max_left _ 0).trans hτ
    calc ∫ τ in (0 : ℝ)..t, ⟪W1p.gradient u (y + τ • ξ), ξ⟫_ℝ
        ≤ ∫ _ in (0 : ℝ)..t, M :=
          intervalIntegral.integral_mono_ae_restrict ht hint intervalIntegrable_const hM_Icc
      _ = t * M := by simp
  exact ((Continuous.ae_le_iff_le mu
    (((continuous_continuousRep u).comp (continuous_id.add continuous_const)).sub
      (continuous_continuousRep u)) continuous_const).1 h_ae) x

/-- **Two-sided pointwise increment bound** everywhere on `E`: for all `x ξ : E` and `0 ≤ t`,
`|continuousRep u (x + t • ξ) - continuousRep u x|` is at most `t` times the essential supremum
of `⟪W1p.gradient u ·, ξ⟫_ℝ`. -/
theorem abs_continuousRep_sub_le_essSup (u : W1p mu ⊤ ∞) (x ξ : E) {t : ℝ} (ht : 0 ≤ t) :
    |continuousRep u (x + t • ξ) - continuousRep u x| ≤
      t * (eLpNorm (fun z ↦ ⟪W1p.gradient u z, ξ⟫_ℝ) ⊤ mu).toReal := by
  have h1 : MemLp (fun z ↦ ⟪W1p.gradient u z, ξ⟫_ℝ) ∞ mu := by
    have hg := (Lp.memLp (W1p.gradient u)).mono_measure (le_restrict_top mu)
    simpa only [real_inner_comm] using hg.const_inner ξ
  have hmeas_pos : AEStronglyMeasurable (fun z ↦ max ⟪W1p.gradient u z, ξ⟫_ℝ 0) mu :=
    (continuous_id.max continuous_const).comp_aestronglyMeasurable h1.aestronglyMeasurable
  have hmeas_neg : AEStronglyMeasurable (fun z ↦ max ⟪W1p.gradient u z, -ξ⟫_ℝ 0) mu := by
    simp_rw [inner_neg_right]
    exact (continuous_id.neg.max continuous_const).comp_aestronglyMeasurable
      h1.aestronglyMeasurable
  have hfin : eLpNorm (fun z ↦ ⟪W1p.gradient u z, ξ⟫_ℝ) ⊤ mu ≠ ⊤ := h1.eLpNorm_ne_top
  have hpos_le : (eLpNorm (fun z ↦ max ⟪W1p.gradient u z, ξ⟫_ℝ 0) ⊤ mu).toReal ≤
      (eLpNorm (fun z ↦ ⟪W1p.gradient u z, ξ⟫_ℝ) ⊤ mu).toReal := by
    refine ENNReal.toReal_mono hfin (eLpNorm_mono_ae hmeas_pos (.of_forall fun z ↦ ?_))
    rw [Real.norm_eq_abs, abs_of_nonneg (le_max_right _ (0 : ℝ)), Real.norm_eq_abs]
    exact max_le (le_abs_self _) (abs_nonneg _)
  have hneg_le : (eLpNorm (fun z ↦ max ⟪W1p.gradient u z, -ξ⟫_ℝ 0) ⊤ mu).toReal ≤
      (eLpNorm (fun z ↦ ⟪W1p.gradient u z, ξ⟫_ℝ) ⊤ mu).toReal := by
    refine ENNReal.toReal_mono hfin (eLpNorm_mono_ae hmeas_neg (.of_forall fun z ↦ ?_))
    rw [inner_neg_right, Real.norm_eq_abs, abs_of_nonneg (le_max_right _ (0 : ℝ)), Real.norm_eq_abs]
    exact max_le (neg_le_abs _) (abs_nonneg _)
  have hup := (continuousRep_sub_le_essSup u x ξ ht).trans (mul_le_mul_of_nonneg_left hpos_le ht)
  have hlo0 := continuousRep_sub_le_essSup u (x + t • ξ) (-ξ) ht
  have hpt : x + t • ξ + t • (-ξ) = x := by simp [smul_neg]
  rw [hpt] at hlo0
  have hlo := hlo0.trans (mul_le_mul_of_nonneg_left hneg_le ht)
  exact abs_le.2 ⟨by linarith, hup⟩

omit [FiniteDimensional ℝ E] in
private theorem aestronglyMeasurable_inner_gradient (u : W1p mu ⊤ ∞) (ξ : E) :
    AEStronglyMeasurable (fun x : E ↦ ⟪W1p.gradient u x, ξ⟫_ℝ) mu :=
  ((Lp.aestronglyMeasurable (W1p.gradient u)).mono_measure (le_restrict_top mu)).inner
    aestronglyMeasurable_const

private theorem lintegral_phi_sub_rpow_le (u : W1p mu ⊤ ∞) (ξ : E) {p t : ℝ}
    (hp : 1 ≤ p) (ht : 0 ≤ t) (Φ : ℝ → ℝ) (hΦ_cont : Continuous Φ)
    (hΦ_nn : ∀ y : ℝ, 0 ≤ Φ y)
    (hΦ_int : ∀ y : E,
      IntervalIntegrable (fun τ : ℝ ↦ ⟪W1p.gradient u (y + τ • ξ), ξ⟫_ℝ) volume 0 t →
      IntervalIntegrable (fun τ : ℝ ↦ Φ ⟪W1p.gradient u (y + τ • ξ), ξ⟫_ℝ) volume 0 t)
    (hΦ_pt : ∀ y : E,
      IntervalIntegrable (fun τ : ℝ ↦ ⟪W1p.gradient u (y + τ • ξ), ξ⟫_ℝ) volume 0 t →
      continuousRep u (y + t • ξ) - continuousRep u y =
        ∫ τ in (0 : ℝ)..t, ⟪W1p.gradient u (y + τ • ξ), ξ⟫_ℝ →
      Φ (continuousRep u (y + t • ξ) - continuousRep u y) ≤
        ∫ τ in (0 : ℝ)..t, Φ ⟪W1p.gradient u (y + τ • ξ), ξ⟫_ℝ) :
    ∫⁻ x : E, ENNReal.ofReal (Φ (continuousRep u (x + t • ξ) - continuousRep u x) ^ p) ∂mu ≤
      ENNReal.ofReal (t ^ p) * ∫⁻ x : E, ENNReal.ofReal (Φ ⟪W1p.gradient u x, ξ⟫_ℝ ^ p) ∂mu := by
  have hp0 : 0 ≤ p := zero_le_one.trans hp
  have hHm : AEMeasurable (fun x : E ↦ ENNReal.ofReal (Φ ⟪W1p.gradient u x, ξ⟫_ℝ)) mu :=
    (hΦ_cont.comp_aestronglyMeasurable
      (aestronglyMeasurable_inner_gradient u ξ)).aemeasurable.ennreal_ofReal
  have hbound : ∀ᵐ y ∂mu,
      ENNReal.ofReal (Φ (continuousRep u (y + t • ξ) - continuousRep u y)) ≤
        ∫⁻ τ in Icc (0 : ℝ) t, ENNReal.ofReal (Φ ⟪W1p.gradient u (y + τ • ξ), ξ⟫_ℝ) := by
    filter_upwards [ae_continuousRep_sub_eq_intervalIntegral u ξ ht] with y ⟨hint, hy⟩
    have hint_Φ := hΦ_int y hint
    have hint_Ioc := (intervalIntegrable_iff_integrableOn_Ioc_of_le ht).1 hint_Φ
    calc ENNReal.ofReal (Φ (continuousRep u (y + t • ξ) - continuousRep u y))
        ≤ ENNReal.ofReal (∫ τ in (0 : ℝ)..t, Φ ⟪W1p.gradient u (y + τ • ξ), ξ⟫_ℝ) :=
          ENNReal.ofReal_le_ofReal (hΦ_pt y hint hy)
      _ = ∫⁻ τ in Ioc (0 : ℝ) t, ENNReal.ofReal (Φ ⟪W1p.gradient u (y + τ • ξ), ξ⟫_ℝ) := by
          rw [intervalIntegral.integral_of_le ht,
            ofReal_integral_eq_lintegral_ofReal hint_Ioc (.of_forall fun _ ↦ hΦ_nn _)]
      _ = ∫⁻ τ in Icc (0 : ℝ) t, ENNReal.ofReal (Φ ⟪W1p.gradient u (y + τ • ξ), ξ⟫_ℝ) := by
          rw [restrict_Ioc_eq_restrict_Icc]
  have hmain := lintegral_rpow_le_of_ae_le_lintegral_Icc hp ht hHm hbound
  refine (le_trans (le_of_eq ?_) hmain).trans_eq ?_
  · congr 1; ext x; rw [ENNReal.ofReal_rpow_of_nonneg (hΦ_nn _) hp0]
  · congr 2; ext x; rw [ENNReal.ofReal_rpow_of_nonneg (hΦ_nn _) hp0]

/-- **Extended-integral one-sided directional `Lᵖ` increment bound** for `1 ≤ p`. -/
theorem lintegral_posPart_sub_rpow_le (u : W1p mu ⊤ ∞) (ξ : E) {p t : ℝ}
    (hp : 1 ≤ p) (ht : 0 ≤ t) :
    ∫⁻ x : E, ENNReal.ofReal (max (continuousRep u (x + t • ξ) - continuousRep u x) 0 ^ p) ∂mu ≤
      ENNReal.ofReal (t ^ p) *
        ∫⁻ x : E, ENNReal.ofReal (max ⟪W1p.gradient u x, ξ⟫_ℝ 0 ^ p) ∂mu :=
  lintegral_phi_sub_rpow_le u ξ hp ht (fun y : ℝ ↦ max y 0)
    (continuous_id.max continuous_const) (fun _ ↦ le_max_right _ _)
    (fun _ hint ↦ ⟨hint.1.pos_part, hint.2.pos_part⟩) fun y hint hy ↦ by
      refine max_le ?_ (intervalIntegral.integral_nonneg ht fun _ _ ↦ le_max_right _ _)
      rw [hy]
      exact intervalIntegral.integral_mono_ae_restrict ht hint ⟨hint.1.pos_part, hint.2.pos_part⟩
        (.of_forall fun τ ↦ le_max_left ⟪W1p.gradient u (y + τ • ξ), ξ⟫_ℝ 0)

/-- **Extended-integral two-sided directional `Lᵖ` increment bound** for `1 ≤ p`. -/
theorem lintegral_abs_sub_rpow_le (u : W1p mu ⊤ ∞) (ξ : E) {p t : ℝ}
    (hp : 1 ≤ p) (ht : 0 ≤ t) :
    ∫⁻ x : E, ENNReal.ofReal (|continuousRep u (x + t • ξ) - continuousRep u x| ^ p) ∂mu ≤
      ENNReal.ofReal (t ^ p) *
        ∫⁻ x : E, ENNReal.ofReal (|⟪W1p.gradient u x, ξ⟫_ℝ| ^ p) ∂mu :=
  lintegral_phi_sub_rpow_le u ξ hp ht abs continuous_abs (fun _ ↦ abs_nonneg _)
    (fun _ hint ↦ hint.abs) fun _ _ hy ↦ by
      rw [hy]
      exact intervalIntegral.abs_integral_le_integral_abs ht

omit [FiniteDimensional ℝ E] in
/-- Integrability of `|⟪W1p.gradient u x, ξ⟫_ℝ| ^ p` for `1 ≤ p` when `W1p.gradient u ∈ L¹`. -/
private theorem integrable_abs_inner_gradient_rpow (u : W1p mu ⊤ ∞)
    (hg1 : MemLp (W1p.gradient u : E → E) 1 mu) (ξ : E) {p : ℝ} (hp : 1 ≤ p) :
    Integrable (fun x : E ↦ |⟪W1p.gradient u x, ξ⟫_ℝ| ^ p) mu := by
  have hp0 : 0 < p := zero_lt_one.trans_le hp
  have hg_top : MemLp (W1p.gradient u : E → E) ∞ mu :=
    (Lp.memLp (W1p.gradient u)).mono_measure (le_restrict_top mu)
  have hg_p : MemLp (W1p.gradient u : E → E) (ENNReal.ofReal p) mu :=
    hg1.of_one_top hg_top (by simpa only [ENNReal.ofReal_one] using ENNReal.ofReal_le_ofReal hp)
  have hinner_p : MemLp (fun x : E ↦ ⟪W1p.gradient u x, ξ⟫_ℝ) (ENNReal.ofReal p) mu := by
    simpa only [real_inner_comm] using hg_p.const_inner ξ
  have hint := hinner_p.integrable_norm_rpow (by simpa using hp0) ENNReal.ofReal_ne_top
  simpa only [ENNReal.toReal_ofReal hp0.le, Real.norm_eq_abs] using hint

omit [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E] [BorelSpace E]
  [mu.IsAddHaarMeasure] in
private theorem integral_le_of_lintegral_le {F G : E → ℝ} {c : ℝ} (hc : 0 ≤ c)
    (hFm : AEStronglyMeasurable F mu) (hGint : Integrable G mu)
    (hFnn : ∀ x, 0 ≤ F x) (hGnn : ∀ x, 0 ≤ G x)
    (hlint : ∫⁻ x, ENNReal.ofReal (F x) ∂mu ≤ ENNReal.ofReal c * ∫⁻ x, ENNReal.ofReal (G x) ∂mu) :
    ∫ x, F x ∂mu ≤ c * ∫ x, G x ∂mu := by
  have hfin : ∫⁻ x, ENNReal.ofReal (F x) ∂mu < ⊤ := by
    refine hlint.trans_lt (ENNReal.mul_lt_top ENNReal.ofReal_lt_top ?_)
    rw [← ofReal_integral_eq_lintegral_ofReal hGint (.of_forall hGnn)]
    exact ENNReal.ofReal_lt_top
  have hFint : Integrable F mu := ⟨hFm, by
    simpa only [HasFiniteIntegral, Real.eNorm_of_nonneg (hFnn _)] using hfin⟩
  rw [← ofReal_integral_eq_lintegral_ofReal hFint (.of_forall hFnn),
    ← ofReal_integral_eq_lintegral_ofReal hGint (.of_forall hGnn),
    ← ENNReal.ofReal_mul hc] at hlint
  exact (ENNReal.ofReal_le_ofReal_iff (mul_nonneg hc (integral_nonneg hGnn))).1 hlint

/-- **One-sided directional `Lᵖ` increment bound** in Bochner integral form for `1 ≤ p`. -/
theorem integral_posPart_sub_rpow_le (u : W1p mu ⊤ ∞)
    (hg1 : MemLp (W1p.gradient u : E → E) 1 mu) (ξ : E) {p t : ℝ} (hp : 1 ≤ p) (ht : 0 ≤ t) :
    ∫ x : E, max (continuousRep u (x + t • ξ) - continuousRep u x) 0 ^ p ∂mu ≤
      t ^ p * ∫ x : E, max ⟪W1p.gradient u x, ξ⟫_ℝ 0 ^ p ∂mu := by
  have hp0 : 0 ≤ p := zero_le_one.trans hp
  have hint_pos : Integrable (fun x : E ↦ max ⟪W1p.gradient u x, ξ⟫_ℝ 0 ^ p) mu := by
    refine (integrable_abs_inner_gradient_rpow u hg1 ξ hp).mono
      (((continuous_id.max continuous_const).rpow_const fun _ ↦
        Or.inr hp0).comp_aestronglyMeasurable (aestronglyMeasurable_inner_gradient u ξ))
      (.of_forall fun x ↦ ?_)
    rw [Real.norm_of_nonneg (Real.rpow_nonneg (le_max_right _ _) _),
      Real.norm_of_nonneg (Real.rpow_nonneg (abs_nonneg _) _)]
    exact Real.rpow_le_rpow (le_max_right _ _) (max_le (le_abs_self _) (abs_nonneg _)) hp0
  have hcont : Continuous
      (fun x : E ↦ max (continuousRep u (x + t • ξ) - continuousRep u x) 0 ^ p) :=
    (((((continuous_continuousRep u).comp (continuous_id.add continuous_const)).sub
      (continuous_continuousRep u)).max continuous_const).rpow_const fun _ ↦ Or.inr hp0)
  exact integral_le_of_lintegral_le (Real.rpow_nonneg ht _) hcont.aestronglyMeasurable hint_pos
    (fun _ ↦ Real.rpow_nonneg (le_max_right _ _) _)
    (fun _ ↦ Real.rpow_nonneg (le_max_right _ _) _)
    (lintegral_posPart_sub_rpow_le u ξ hp ht)

/-- **Two-sided directional `Lᵖ` increment bound** in Bochner integral form for `1 ≤ p`. -/
theorem integral_abs_sub_rpow_le (u : W1p mu ⊤ ∞)
    (hg1 : MemLp (W1p.gradient u : E → E) 1 mu) (ξ : E) {p t : ℝ} (hp : 1 ≤ p) (ht : 0 ≤ t) :
    ∫ x : E, |continuousRep u (x + t • ξ) - continuousRep u x| ^ p ∂mu ≤
      t ^ p * ∫ x : E, |⟪W1p.gradient u x, ξ⟫_ℝ| ^ p ∂mu := by
  have hp0 : 0 ≤ p := zero_le_one.trans hp
  have hcont : Continuous
      (fun x : E ↦ |continuousRep u (x + t • ξ) - continuousRep u x| ^ p) :=
    (((((continuous_continuousRep u).comp (continuous_id.add continuous_const)).sub
      (continuous_continuousRep u)).abs).rpow_const fun _ ↦ Or.inr hp0)
  exact integral_le_of_lintegral_le (Real.rpow_nonneg ht _) hcont.aestronglyMeasurable
    (integrable_abs_inner_gradient_rpow u hg1 ξ hp)
    (fun _ ↦ Real.rpow_nonneg (abs_nonneg _) _) (fun _ ↦ Real.rpow_nonneg (abs_nonneg _) _)
    (lintegral_abs_sub_rpow_le u ξ hp ht)

/-- One-sided directional `W^{1,1}` (`p = 1`) increment bound in Bochner integral form. -/
theorem integral_posPart_sub_le (u : W1p mu ⊤ ∞)
    (hg1 : MemLp (W1p.gradient u : E → E) 1 mu) (ξ : E) {t : ℝ} (ht : 0 ≤ t) :
    ∫ x : E, max (continuousRep u (x + t • ξ) - continuousRep u x) 0 ∂mu ≤
      t * ∫ x : E, max ⟪W1p.gradient u x, ξ⟫_ℝ 0 ∂mu := by
  simpa only [Real.rpow_one] using integral_posPart_sub_rpow_le u hg1 ξ le_rfl ht

/-- Two-sided directional `W^{1,1}` (`p = 1`) increment bound in Bochner integral form. -/
theorem integral_abs_sub_le (u : W1p mu ⊤ ∞)
    (hg1 : MemLp (W1p.gradient u : E → E) 1 mu) (ξ : E) {t : ℝ} (ht : 0 ≤ t) :
    ∫ x : E, |continuousRep u (x + t • ξ) - continuousRep u x| ∂mu ≤
      t * ∫ x : E, |⟪W1p.gradient u x, ξ⟫_ℝ| ∂mu := by
  simpa only [Real.rpow_one] using integral_abs_sub_rpow_le u hg1 ξ le_rfl ht

end LineFTC

/-! ### 4. Directional BBM convergence (`s → 1⁻`) and `W^{s,1}` finiteness -/

section DirectionalBBM

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
  [MeasurableSpace E] [BorelSpace E] {mu : Measure E} [mu.IsAddHaarMeasure]

/-- Helper packaging the continuity, `Lᵖ` bound, integrability, uniform upper bound, and
`s → 1⁻` BBM limit for a 1-Lipschitz nonnegative homogeneous functional `Φ` on increments. -/
private theorem directional_bbm_core (u : W1p mu ⊤ ∞)
    (hv1 : MemLp (W1p.value u : E → ℝ) 1 mu) (hg1 : MemLp (W1p.gradient u : E → E) 1 mu)
    (ξ : E) {p : ℝ} (hp : 1 ≤ p) (Φ : ℝ → ℝ) (hΦ_lip : LipschitzWith 1 Φ)
    (hΦ_nonneg : ∀ y : ℝ, 0 ≤ Φ y) (hΦ_le_abs : ∀ y : ℝ, Φ y ≤ |y|)
    (hΦ_smul : ∀ {c : ℝ}, 0 ≤ c → ∀ y : ℝ, Φ (c * y) = c * Φ y)
    (h_inc : ∀ t : ℝ, 0 ≤ t →
      ∫ x : E, Φ (continuousRep u (x + t • ξ) - continuousRep u x) ^ p ∂mu ≤
        t ^ p * ∫ x : E, Φ ⟪W1p.gradient u x, ξ⟫_ℝ ^ p ∂mu) :
    (∀ s ∈ Ioo (0 : ℝ) 1, IntegrableOn (fun t : ℝ ↦ t ^ (-(p * s) - 1) *
        ∫ x : E, Φ (continuousRep u (x + t • ξ) - continuousRep u x) ^ p ∂mu) (Ioi 0)) ∧
    (∀ s ∈ Ioo (0 : ℝ) 1, p * (1 - s) * ∫ t in Ioi (0 : ℝ), t ^ (-(p * s) - 1) *
        ∫ x : E, Φ (continuousRep u (x + t • ξ) - continuousRep u x) ^ p ∂mu ≤
      ∫ x : E, Φ ⟪W1p.gradient u x, ξ⟫_ℝ ^ p ∂mu +
        (1 - s) / s * (2 ^ p * ∫ x : E, |continuousRep u x| ^ p ∂mu)) ∧
    Tendsto (fun s : ℝ ↦ p * (1 - s) * ∫ t in Ioi (0 : ℝ), t ^ (-(p * s) - 1) *
        ∫ x : E, Φ (continuousRep u (x + t • ξ) - continuousRep u x) ^ p ∂mu)
      (𝓝[<] 1) (𝓝 (∫ x : E, Φ ⟪W1p.gradient u x, ξ⟫_ℝ ^ p ∂mu)) := by
  have hp0 : 0 < p := zero_lt_one.trans_le hp
  set f : E → ℝ := continuousRep u
  set I : ℝ → ℝ := fun t ↦ ∫ x : E, Φ (f (x + t • ξ) - f x) ^ p ∂mu
  set L : ℝ := ∫ x : E, Φ ⟪W1p.gradient u x, ξ⟫_ℝ ^ p ∂mu
  set F_norm : ℝ := ∫ x : E, |f x| ^ p ∂mu
  have hI_nonneg : ∀ t : ℝ, 0 ≤ I t := fun t ↦
    integral_nonneg fun _ ↦ Real.rpow_nonneg (hΦ_nonneg _) _
  have hf_p : MemLp f (ENNReal.ofReal p) mu :=
    memLp_continuousRep_of_one u hv1
      (by simpa only [ENNReal.ofReal_one] using ENNReal.ofReal_le_ofReal hp)
  have hfact : Fact (1 ≤ ENNReal.ofReal p) :=
    ⟨by simpa only [ENNReal.ofReal_one] using ENNReal.ofReal_le_ofReal hp⟩
  set F_lp : Lp ℝ (ENNReal.ofReal p) mu := hf_p.toLp f
  have hF_lp_norm : ‖F_lp‖ ^ p = F_norm := by
    have h := Lp.integral_norm_rpow_eq_norm_rpow (by simpa using hp0) ENNReal.ofReal_ne_top F_lp
    rw [ENNReal.toReal_ofReal hp0.le] at h
    rw [← h]
    refine integral_congr_ae ?_
    filter_upwards [hf_p.coeFn_toLp] with x hx
    simp only [F_lp, hx, Real.norm_eq_abs]
  set D_lp : ℝ → Lp ℝ (ENNReal.ofReal p) mu :=
    fun t ↦ mu.translateLp (ENNReal.ofReal p) (t • ξ) F_lp - F_lp
  have hD_ae (t : ℝ) : D_lp t =ᵐ[mu] fun x ↦ f (x + t • ξ) - f x := by
    filter_upwards [Lp.coeFn_sub (mu.translateLp (ENNReal.ofReal p) (t • ξ) F_lp) F_lp,
      Measure.coeFn_translateLp (mu := mu) (p := ENNReal.ofReal p) (t • ξ) F_lp,
      (measurePreserving_add_right mu (t • ξ)).quasiMeasurePreserving.ae_eq_comp hf_p.coeFn_toLp,
      hf_p.coeFn_toLp] with x hsub htr htrf hfx
    dsimp only [Function.comp_apply] at htr htrf
    simp only [D_lp, hsub, Pi.sub_apply, htr, F_lp, htrf, hfx]
  have hD_cont : Continuous D_lp :=
    ((Measure.continuous_translateLp (mu := mu) ENNReal.ofReal_ne_top F_lp).comp
      (continuous_id.smul continuous_const)).sub continuous_const
  have hP_mem (t : ℝ) : MemLp (fun x ↦ Φ (f (x + t • ξ) - f x)) (ENNReal.ofReal p) mu := by
    have hcont_t : Continuous fun x : E ↦ Φ (f (x + t • ξ) - f x) :=
      hΦ_lip.continuous.comp (((continuous_continuousRep u).comp
        (continuous_id.add continuous_const)).sub (continuous_continuousRep u))
    refine (Lp.memLp (D_lp t)).mono hcont_t.aestronglyMeasurable ?_
    filter_upwards [hD_ae t] with x hx
    rw [hx, Real.norm_of_nonneg (hΦ_nonneg _), Real.norm_eq_abs]
    exact hΦ_le_abs _
  set P_lp : ℝ → Lp ℝ (ENNReal.ofReal p) mu := fun t ↦ (hP_mem t).toLp _
  have hP_norm_rpow (t : ℝ) : ‖P_lp t‖ ^ p = I t := by
    have h := Lp.integral_norm_rpow_eq_norm_rpow (by simpa using hp0) ENNReal.ofReal_ne_top
      (P_lp t)
    rw [ENNReal.toReal_ofReal hp0.le] at h
    rw [← h]
    refine integral_congr_ae ?_
    filter_upwards [(hP_mem t).coeFn_toLp] with x hx
    simp only [P_lp, hx, Real.norm_of_nonneg (hΦ_nonneg _)]
  have hP_cont : Continuous P_lp := by
    refine continuous_iff_continuousAt.2 fun t₀ ↦ ?_
    refine Metric.tendsto_nhds.2 fun ε hε ↦ ?_
    filter_upwards [(Metric.tendsto_nhds.1 hD_cont.continuousAt.tendsto) ε hε] with t ht
    refine lt_of_le_of_lt ?_ ht
    rw [dist_eq_norm, dist_eq_norm]
    refine Lp.norm_le_norm_of_ae_le ?_
    filter_upwards [Lp.coeFn_sub (P_lp t) (P_lp t₀), (hP_mem t).coeFn_toLp,
      (hP_mem t₀).coeFn_toLp, Lp.coeFn_sub (D_lp t) (D_lp t₀), hD_ae t, hD_ae t₀] with
      x hsubP hPt hPt₀ hsubD hDt hDt₀
    rw [hsubP, Pi.sub_apply, hPt, hPt₀, hsubD, Pi.sub_apply, hDt, hDt₀, Real.norm_eq_abs,
      Real.norm_eq_abs]
    simpa only [Real.dist_eq, NNReal.coe_one, one_mul] using
      hΦ_lip.dist_le_mul (f (x + t • ξ) - f x) (f (x + t₀ • ξ) - f x)
  have hI_cont : Continuous I :=
    (hP_cont.norm.rpow_const fun _ ↦ Or.inr hp0.le).congr hP_norm_rpow
  have hI_bdd (t : ℝ) : I t ≤ 2 ^ p * F_norm := by
    have hP_le_D : ‖P_lp t‖ ≤ ‖D_lp t‖ := by
      refine Lp.norm_le_norm_of_ae_le ?_
      filter_upwards [(hP_mem t).coeFn_toLp, hD_ae t] with x hPx hDx
      rw [hPx, hDx, Real.norm_of_nonneg (hΦ_nonneg _), Real.norm_eq_abs]
      exact hΦ_le_abs _
    have hD_le : ‖D_lp t‖ ≤ 2 * ‖F_lp‖ := by
      calc ‖D_lp t‖ ≤ ‖mu.translateLp (ENNReal.ofReal p) (t • ξ) F_lp‖ + ‖F_lp‖ :=
            norm_sub_le _ _
        _ = ‖F_lp‖ + ‖F_lp‖ := by rw [(mu.translateLp (ENNReal.ofReal p) (t • ξ)).norm_map]
        _ = 2 * ‖F_lp‖ := by ring
    calc I t = ‖P_lp t‖ ^ p := (hP_norm_rpow t).symm
      _ ≤ (2 * ‖F_lp‖) ^ p := Real.rpow_le_rpow (norm_nonneg _) (hP_le_D.trans hD_le) hp0.le
      _ = 2 ^ p * F_norm := by rw [Real.mul_rpow zero_le_two (norm_nonneg _), hF_lp_norm]
  have hint_Ioc {s : ℝ} (hs : s ∈ Ioo (0 : ℝ) 1) :
      IntegrableOn (fun t : ℝ ↦ t ^ (-(p * s) - 1) * I t) (Ioc 0 1) := by
    have hexp : -1 < p * (1 - s) - 1 := by
      have : 0 < p * (1 - s) := mul_pos hp0 (sub_pos.2 hs.2)
      linarith
    have hrpow : IntegrableOn (fun t : ℝ ↦ t ^ (p * (1 - s) - 1)) (Ioc 0 1) := by
      rw [← intervalIntegrable_iff_integrableOn_Ioc_of_le zero_le_one]
      exact intervalIntegral.intervalIntegrable_rpow' hexp
    have hmeas : AEStronglyMeasurable (fun t : ℝ ↦ t ^ (-(p * s) - 1) * I t)
        (volume.restrict (Ioc 0 1)) := by
      refine ContinuousOn.aestronglyMeasurable ?_ measurableSet_Ioc
      refine (ContinuousOn.rpow_const continuousOn_id
        (fun t (ht : t ∈ Ioc (0 : ℝ) 1) ↦ Or.inl ht.1.ne')).mul hI_cont.continuousOn
    refine (hrpow.const_mul L).mono' hmeas ?_
    filter_upwards [ae_restrict_mem measurableSet_Ioc] with t ht
    rw [Real.norm_of_nonneg (mul_nonneg (Real.rpow_nonneg ht.1.le _) (hI_nonneg t))]
    calc t ^ (-(p * s) - 1) * I t
        ≤ t ^ (-(p * s) - 1) * (t ^ p * L) :=
          mul_le_mul_of_nonneg_left (h_inc t ht.1.le) (Real.rpow_nonneg ht.1.le _)
      _ = L * (t ^ (-(p * s) - 1) * t ^ p) := by ring
      _ = L * t ^ (p * (1 - s) - 1) := by
          rw [← Real.rpow_add ht.1]
          congr 2
          ring
  have hint_Ioi1 {s : ℝ} (hs : s ∈ Ioo (0 : ℝ) 1) :
      IntegrableOn (fun t : ℝ ↦ t ^ (-(p * s) - 1) * I t) (Ioi 1) := by
    have hexp : -(p * s) - 1 < -1 := by
      have : 0 < p * s := mul_pos hp0 hs.1
      linarith
    have hrpow := integrableOn_Ioi_rpow_of_lt hexp zero_lt_one
    have hmeas : AEStronglyMeasurable (fun t : ℝ ↦ t ^ (-(p * s) - 1) * I t)
        (volume.restrict (Ioi 1)) := by
      refine ContinuousOn.aestronglyMeasurable ?_ measurableSet_Ioi
      refine (ContinuousOn.rpow_const continuousOn_id
        (fun t (ht : t ∈ Ioi (1 : ℝ)) ↦ Or.inl (zero_lt_one.trans ht).ne')).mul
        hI_cont.continuousOn
    refine (hrpow.const_mul (2 ^ p * F_norm)).mono' hmeas ?_
    filter_upwards [ae_restrict_mem measurableSet_Ioi] with t ht
    have ht0 : 0 ≤ t := (zero_lt_one.trans ht).le
    rw [Real.norm_of_nonneg (mul_nonneg (Real.rpow_nonneg ht0 _) (hI_nonneg t)),
      mul_comm (2 ^ p * F_norm)]
    exact mul_le_mul_of_nonneg_left (hI_bdd t) (Real.rpow_nonneg ht0 _)
  have hint_all : ∀ s ∈ Ioo (0 : ℝ) 1,
      IntegrableOn (fun t : ℝ ↦ t ^ (-(p * s) - 1) * I t) (Ioi 0) := fun s hs ↦ by
    rw [← Ioc_union_Ioi_eq_Ioi zero_le_one]
    exact (hint_Ioc hs).union (hint_Ioi1 hs)
  have hup_all : ∀ s ∈ Ioo (0 : ℝ) 1,
      p * (1 - s) * ∫ t in Ioi (0 : ℝ), t ^ (-(p * s) - 1) * I t ≤
        L + (1 - s) / s * (2 ^ p * F_norm) := fun s hs ↦ by
    have hps0 : 0 < p * s := mul_pos hp0 hs.1
    have hp1s : 0 < p * (1 - s) := mul_pos hp0 (sub_pos.2 hs.2)
    have hsplit : ∫ t in Ioi (0 : ℝ), t ^ (-(p * s) - 1) * I t =
        (∫ t in Ioc (0 : ℝ) 1, t ^ (-(p * s) - 1) * I t) +
          ∫ t in Ioi (1 : ℝ), t ^ (-(p * s) - 1) * I t := by
      rw [← setIntegral_union Ioc_disjoint_Ioi_same measurableSet_Ioi (hint_Ioc hs) (hint_Ioi1 hs),
        Ioc_union_Ioi_eq_Ioi zero_le_one]
    have h1 : ∫ t in Ioc (0 : ℝ) 1, t ^ (-(p * s) - 1) * I t ≤ L / (p * (1 - s)) := by
      have hexp : -1 < p * (1 - s) - 1 := by linarith
      have hrpow : IntegrableOn (fun t : ℝ ↦ t ^ (p * (1 - s) - 1)) (Ioc 0 1) := by
        rw [← intervalIntegrable_iff_integrableOn_Ioc_of_le zero_le_one]
        exact intervalIntegral.intervalIntegrable_rpow' hexp
      calc ∫ t in Ioc (0 : ℝ) 1, t ^ (-(p * s) - 1) * I t
          ≤ ∫ t in Ioc (0 : ℝ) 1, L * t ^ (p * (1 - s) - 1) := by
            refine setIntegral_mono_ae_restrict (hint_Ioc hs) (hrpow.const_mul L) ?_
            filter_upwards [ae_restrict_mem measurableSet_Ioc] with t ht
            calc t ^ (-(p * s) - 1) * I t
                ≤ t ^ (-(p * s) - 1) * (t ^ p * L) :=
                  mul_le_mul_of_nonneg_left (h_inc t ht.1.le) (Real.rpow_nonneg ht.1.le _)
              _ = L * (t ^ (-(p * s) - 1) * t ^ p) := by ring
              _ = L * t ^ (p * (1 - s) - 1) := by
                  rw [← Real.rpow_add ht.1]
                  congr 2
                  ring
        _ = L * ∫ t in (0 : ℝ)..1, t ^ (p * (1 - s) - 1) := by
            rw [integral_const_mul, intervalIntegral.integral_of_le zero_le_one]
        _ = L / (p * (1 - s)) := by
            rw [integral_rpow (Or.inl hexp), Real.zero_rpow (by linarith),
              Real.one_rpow, sub_zero, show p * (1 - s) - 1 + 1 = p * (1 - s) by ring]
            ring
    have h2 : ∫ t in Ioi (1 : ℝ), t ^ (-(p * s) - 1) * I t ≤ (2 ^ p * F_norm) / (p * s) := by
      have hexp : -(p * s) - 1 < -1 := by linarith
      have hrpow := integrableOn_Ioi_rpow_of_lt hexp zero_lt_one
      calc ∫ t in Ioi (1 : ℝ), t ^ (-(p * s) - 1) * I t
          ≤ ∫ t in Ioi (1 : ℝ), (2 ^ p * F_norm) * t ^ (-(p * s) - 1) := by
            refine setIntegral_mono_ae_restrict (hint_Ioi1 hs) (hrpow.const_mul _) ?_
            filter_upwards [ae_restrict_mem measurableSet_Ioi] with t ht
            rw [mul_comm (2 ^ p * F_norm)]
            exact mul_le_mul_of_nonneg_left (hI_bdd t)
              (Real.rpow_nonneg (zero_lt_one.trans ht).le _)
        _ = (2 ^ p * F_norm) * ∫ t in Ioi (1 : ℝ), t ^ (-(p * s) - 1) := by
            rw [integral_const_mul]
        _ = (2 ^ p * F_norm) / (p * s) := by
            rw [integral_Ioi_rpow_of_lt hexp zero_lt_one, Real.one_rpow,
              show -(p * s) - 1 + 1 = -(p * s) by ring, neg_div_neg_eq]
            ring
    rw [hsplit, mul_add]
    calc p * (1 - s) * (∫ t in Ioc (0 : ℝ) 1, t ^ (-(p * s) - 1) * I t) +
          p * (1 - s) * (∫ t in Ioi (1 : ℝ), t ^ (-(p * s) - 1) * I t)
        ≤ p * (1 - s) * (L / (p * (1 - s))) +
            p * (1 - s) * ((2 ^ p * F_norm) / (p * s)) := by gcongr
      _ = L + (1 - s) / s * (2 ^ p * F_norm) := by
          have hpne : p ≠ 0 := hp0.ne'
          have hsne : s ≠ 0 := hs.1.ne'
          have h1sne : 1 - s ≠ 0 := (sub_pos.2 hs.2).ne'
          field_simp
  refine ⟨hint_all, hup_all, ?_⟩
  refine Metric.tendsto_nhds.2 fun ε hε ↦ ?_
  have hL_low : ∃ δ ∈ Ioo (0 : ℝ) 1, ∀ t ∈ Ioo (0 : ℝ) δ, L - ε / 2 ≤ t ^ (-p) * I t := by
    by_cases hLε : L ≤ ε / 2
    · refine ⟨1 / 2, ⟨by norm_num, by norm_num⟩, fun t ht ↦ ?_⟩
      have : 0 ≤ t ^ (-p) * I t := mul_nonneg (Real.rpow_nonneg ht.1.le _) (hI_nonneg t)
      linarith
    have hLε' : ε / 2 < L := lt_of_not_ge hLε
    by_contra! hno
    have hseq : ∀ k : ℕ, ∃ t : ℝ, t ∈ Ioo (0 : ℝ) (1 / ((k : ℝ) + 2)) ∧
        t ^ (-p) * I t < L - ε / 2 := fun k ↦
      hno (1 / ((k : ℝ) + 2)) ⟨by positivity, (div_lt_one (by positivity)).2 (by linarith)⟩
    choose t ht_mem ht_lt using hseq
    have ht_lim : Tendsto t atTop (𝓝 0) := by
      refine squeeze_zero (fun k ↦ (ht_mem k).1.le) (fun k ↦ (ht_mem k).2.le) ?_
      have h_eq : (fun k : ℕ ↦ 1 / ((k : ℝ) + 2)) = fun k : ℕ ↦ 1 / (((k + 1 : ℕ) : ℝ) + 1) := by
        ext k
        push_cast
        ring
      rw [h_eq]
      exact tendsto_one_div_add_atTop_nhds_zero_nat.comp (tendsto_add_atTop_nat 1)
    have hQ_ae (k : ℕ) :
        ENNReal.ofReal (t k ^ (-p) * I (t k)) =
          ∫⁻ x : E, ENNReal.ofReal (Φ ((f (x + t k • ξ) - f x) / t k) ^ p) ∂mu := by
      have htk : 0 < t k := (ht_mem k).1
      have hint_It : Integrable (fun x : E ↦ Φ (f (x + t k • ξ) - f x) ^ p) mu := by
        have h1 := (hP_mem (t k)).integrable_norm_rpow (by simpa using hp0) ENNReal.ofReal_ne_top
        simp only [ENNReal.toReal_ofReal hp0.le] at h1
        exact h1.congr (.of_forall fun x ↦ by simp [Real.norm_of_nonneg (hΦ_nonneg _)])
      have hint_qt : Integrable (fun x : E ↦ Φ ((f (x + t k • ξ) - f x) / t k) ^ p) mu := by
        refine (hint_It.const_mul (t k ^ (-p))).congr (.of_forall fun x ↦ ?_)
        dsimp only
        rw [div_eq_inv_mul, hΦ_smul (inv_nonneg.2 htk.le),
          Real.mul_rpow (inv_nonneg.2 htk.le) (hΦ_nonneg _), Real.rpow_neg htk.le,
          ← Real.inv_rpow htk.le]
      have h_eq : t k ^ (-p) * I (t k) =
          ∫ x : E, Φ ((f (x + t k • ξ) - f x) / t k) ^ p ∂mu := by
        rw [← integral_const_mul]
        refine integral_congr_ae (.of_forall fun x ↦ ?_)
        dsimp only
        rw [div_eq_inv_mul, hΦ_smul (inv_nonneg.2 htk.le),
          Real.mul_rpow (inv_nonneg.2 htk.le) (hΦ_nonneg _), Real.rpow_neg htk.le,
          ← Real.inv_rpow htk.le]
      rw [h_eq, ofReal_integral_eq_lintegral_ofReal hint_qt
        (.of_forall fun _ ↦ Real.rpow_nonneg (hΦ_nonneg _) _)]
    have hfatou :
        ∫⁻ x : E, ENNReal.ofReal (Φ ⟪W1p.gradient u x, ξ⟫_ℝ ^ p) ∂mu ≤
          liminf (fun k : ℕ ↦ ENNReal.ofReal (t k ^ (-p) * I (t k))) atTop := by
      have hdiff_ae : ∀ᵐ x ∂mu,
          Tendsto (fun k : ℕ ↦ ENNReal.ofReal (Φ ((f (x + t k • ξ) - f x) / t k) ^ p))
            atTop (𝓝 (ENNReal.ofReal (Φ ⟪W1p.gradient u x, ξ⟫_ℝ ^ p))) := by
        filter_upwards [ae_differentiableAt_continuousRep u,
          fderiv_continuousRep_ae_eq u] with x hdiff hfd
        have hderiv : HasDerivAt (fun s : ℝ ↦ f (x + s • ξ)) ⟪W1p.gradient u x, ξ⟫_ℝ 0 := by
          have harg : HasDerivAt (fun s : ℝ ↦ x + s • ξ) ξ 0 := by
            simpa only [one_smul, id_eq] using ((hasDerivAt_id (0 : ℝ)).smul_const ξ).const_add x
          have hdiff0 : DifferentiableAt ℝ f (x + (0 : ℝ) • ξ) := by
            simpa only [zero_smul, add_zero] using hdiff
          have hfd0 : fderiv ℝ f x ξ = ⟪W1p.gradient u x, ξ⟫_ℝ := by
            rw [← innerSL_apply_apply ℝ (W1p.gradient u x) ξ, ← hfd]
          have hcomp : HasDerivAt (fun s : ℝ ↦ f (x + s • ξ))
              (fderiv ℝ f (x + (0 : ℝ) • ξ) ξ) 0 :=
            hdiff0.hasFDerivAt.comp_hasDerivAt 0 harg
          simpa only [zero_smul, add_zero, hfd0] using hcomp
        have hslope := hderiv.tendsto_slope_zero_right.comp
          (tendsto_nhdsWithin_of_tendsto_nhds_of_eventually_within _ ht_lim
            (.of_forall fun k ↦ (ht_mem k).1))
        have hslope' : Tendsto (fun k : ℕ ↦ (f (x + t k • ξ) - f x) / t k) atTop
            (𝓝 ⟪W1p.gradient u x, ξ⟫_ℝ) := by
          refine hslope.congr fun k ↦ ?_
          simp [smul_eq_mul, div_eq_inv_mul]
        have hΦ_cont : Continuous fun y : ℝ ↦ ENNReal.ofReal (Φ y ^ p) :=
          ENNReal.continuous_ofReal.comp
            (hΦ_lip.continuous.rpow_const fun _ ↦ Or.inr hp0.le)
        exact (hΦ_cont.tendsto _).comp hslope'
      have hlim_ae : (fun x : E ↦ ENNReal.ofReal (Φ ⟪W1p.gradient u x, ξ⟫_ℝ ^ p)) =ᵐ[mu]
          fun x : E ↦ liminf (fun k : ℕ ↦
            ENNReal.ofReal (Φ ((f (x + t k • ξ) - f x) / t k) ^ p)) atTop :=
        hdiff_ae.mono fun x hx ↦ hx.liminf_eq.symm
      rw [lintegral_congr_ae hlim_ae]
      have hmeas_k (k : ℕ) : AEMeasurable
          (fun x : E ↦ ENNReal.ofReal (Φ ((f (x + t k • ξ) - f x) / t k) ^ p)) mu := by
        have hc : Continuous fun x : E ↦ ENNReal.ofReal (Φ ((f (x + t k • ξ) - f x) / t k) ^ p) :=
          ENNReal.continuous_ofReal.comp
            ((hΦ_lip.continuous.comp ((((continuous_continuousRep u).comp
              (continuous_id.add continuous_const)).sub
              (continuous_continuousRep u)).div_const (t k))).rpow_const fun _ ↦ Or.inr hp0.le)
        exact hc.aemeasurable
      refine (lintegral_liminf_le' hmeas_k).trans_eq ?_
      exact liminf_congr (.of_forall fun k ↦ (hQ_ae k).symm)
    have hliminf_le :
        liminf (fun k : ℕ ↦ ENNReal.ofReal (t k ^ (-p) * I (t k))) atTop ≤
          ENNReal.ofReal (L - ε / 2) :=
      liminf_le_of_frequently_le' (.of_forall fun k ↦ ENNReal.ofReal_le_ofReal (ht_lt k).le)
    have hint_L : Integrable (fun x : E ↦ Φ ⟪W1p.gradient u x, ξ⟫_ℝ ^ p) mu := by
      refine (integrable_abs_inner_gradient_rpow u hg1 ξ hp).mono
        ((hΦ_lip.continuous.rpow_const fun _ ↦ Or.inr hp0.le).comp_aestronglyMeasurable
          (aestronglyMeasurable_inner_gradient u ξ))
        (.of_forall fun x ↦ ?_)
      rw [Real.norm_of_nonneg (Real.rpow_nonneg (hΦ_nonneg _) _),
        Real.norm_of_nonneg (Real.rpow_nonneg (abs_nonneg _) _)]
      exact Real.rpow_le_rpow (hΦ_nonneg _) (hΦ_le_abs _) hp0.le
    have hL_le : ENNReal.ofReal L ≤ ENNReal.ofReal (L - ε / 2) := by
      rw [ofReal_integral_eq_lintegral_ofReal hint_L
        (.of_forall fun _ ↦ Real.rpow_nonneg (hΦ_nonneg _) _)]
      exact hfatou.trans hliminf_le
    rw [ENNReal.ofReal_le_ofReal_iff (sub_nonneg.2 hLε'.le)] at hL_le
    linarith
  obtain ⟨δ, hδ_mem, hδ_bound⟩ := hL_low
  have hδ0 : 0 < δ := hδ_mem.1
  have hlow : ∀ s ∈ Ioo (0 : ℝ) 1,
      (L - ε / 2) * δ ^ (p * (1 - s)) ≤
        p * (1 - s) * ∫ t in Ioi (0 : ℝ), t ^ (-(p * s) - 1) * I t := fun s hs ↦ by
    have hp1s : 0 < p * (1 - s) := mul_pos hp0 (sub_pos.2 hs.2)
    have hexp : -1 < p * (1 - s) - 1 := by linarith
    have hrpow : IntegrableOn (fun t : ℝ ↦ t ^ (p * (1 - s) - 1)) (Ioo 0 δ) := by
      rw [IntegrableOn, restrict_Ioo_eq_restrict_Ioc,
        ← IntegrableOn, ← intervalIntegrable_iff_integrableOn_Ioc_of_le hδ0.le]
      exact intervalIntegral.intervalIntegrable_rpow' hexp
    have hsub : Ioo (0 : ℝ) δ ⊆ Ioi (0 : ℝ) := fun _ ht ↦ ht.1
    have hmono1 : ∫ t in Ioo (0 : ℝ) δ, t ^ (-(p * s) - 1) * I t ≤
        ∫ t in Ioi (0 : ℝ), t ^ (-(p * s) - 1) * I t :=
      setIntegral_mono_set (hint_all s hs)
        ((ae_restrict_mem measurableSet_Ioi).mono fun t ht ↦
          mul_nonneg (Real.rpow_nonneg ht.le _) (hI_nonneg t))
        hsub.eventuallySubset
    have hmono2 : ∫ t in Ioo (0 : ℝ) δ, (L - ε / 2) * t ^ (p * (1 - s) - 1) ≤
        ∫ t in Ioo (0 : ℝ) δ, t ^ (-(p * s) - 1) * I t := by
      refine setIntegral_mono_ae_restrict (hrpow.const_mul (L - ε / 2))
        ((hint_all s hs).mono_set hsub) ?_
      filter_upwards [ae_restrict_mem measurableSet_Ioo] with t ht
      have h_rew : t ^ (-(p * s) - 1) * I t = t ^ (p * (1 - s) - 1) * (t ^ (-p) * I t) := by
        rw [← mul_assoc, ← Real.rpow_add ht.1]
        congr 2
        ring
      rw [h_rew, mul_comm (L - ε / 2)]
      exact mul_le_mul_of_nonneg_left (hδ_bound t ht) (Real.rpow_nonneg ht.1.le _)
    have h_eval : ∫ t in Ioo (0 : ℝ) δ, (L - ε / 2) * t ^ (p * (1 - s) - 1) =
        (L - ε / 2) * δ ^ (p * (1 - s)) / (p * (1 - s)) := by
      rw [integral_const_mul, setIntegral_congr_set Ioo_ae_eq_Ioc,
        ← intervalIntegral.integral_of_le hδ0.le, integral_rpow (Or.inl hexp),
        Real.zero_rpow (by linarith), sub_zero, show p * (1 - s) - 1 + 1 = p * (1 - s) by ring]
      ring
    have h_comb := h_eval.symm.trans_le (hmono2.trans hmono1)
    have h_mul := mul_le_mul_of_nonneg_left h_comb hp1s.le
    rwa [mul_div_cancel₀ _ hp1s.ne'] at h_mul
  have hlim_low : Tendsto (fun s : ℝ ↦ (L - ε / 2) * δ ^ (p * (1 - s))) (𝓝[<] 1)
      (𝓝 (L - ε / 2)) := by
    have hexp : Tendsto (fun s : ℝ ↦ p * (1 - s)) (𝓝[<] 1) (𝓝 0) := by
      have : Tendsto (fun s : ℝ ↦ p * (1 - s)) (𝓝 (1 : ℝ)) (𝓝 (p * (1 - 1))) :=
        (continuous_const.mul (continuous_const.sub continuous_id)).tendsto 1
      simpa only [sub_self, mul_zero] using this.mono_left nhdsWithin_le_nhds
    have hpow : Tendsto (fun s : ℝ ↦ δ ^ (p * (1 - s))) (𝓝[<] 1) (𝓝 1) := by
      simpa only [Real.rpow_zero] using (tendsto_const_nhds (x := δ)).rpow hexp (Or.inl hδ0.ne')
    simpa only [mul_one] using tendsto_const_nhds.mul hpow
  have hlim_up : Tendsto (fun s : ℝ ↦ L + (1 - s) / s * (2 ^ p * F_norm)) (𝓝[<] 1) (𝓝 L) := by
    have hcont : ContinuousAt (fun s : ℝ ↦ L + (1 - s) / s * (2 ^ p * F_norm)) 1 := by
      fun_prop (disch := norm_num)
    simpa only [sub_self, zero_div, zero_mul, add_zero] using
      hcont.tendsto.mono_left nhdsWithin_le_nhds
  filter_upwards [Ioo_mem_nhdsLT zero_lt_one,
    hlim_low.eventually (Ioi_mem_nhds (by linarith : L - ε < L - ε / 2)),
    hlim_up.eventually (Iio_mem_nhds (by linarith : L < L + ε))] with s hs hlo hup
  rw [Real.dist_eq, abs_lt]
  refine ⟨?_, ?_⟩
  · linarith [hlow s hs]
  · linarith [hup_all s hs]

private theorem lipschitzWith_one_abs : LipschitzWith 1 (abs : ℝ → ℝ) :=
  lipschitzWith_one_norm

private theorem lipschitzWith_one_posPart : LipschitzWith 1 (fun y : ℝ ↦ max y 0) :=
  LipschitzWith.id.max_const 0

private theorem abs_mul_nonneg {c : ℝ} (hc : 0 ≤ c) (y : ℝ) : |c * y| = c * |y| := by
  rw [abs_mul, abs_of_nonneg hc]

private theorem posPart_mul_nonneg {c : ℝ} (hc : 0 ≤ c) (y : ℝ) :
    max (c * y) 0 = c * max y 0 := by
  rw [mul_max_of_nonneg _ _ hc, mul_zero]

/-- For `1 ≤ p < ∞` and `0 < s < 1`, the symmetric directional fractional energy integrand is
integrable on `(0, ∞)`. -/
theorem integrableOn_Ioi_rpow_mul_integral_abs_sub_rpow (u : W1p mu ⊤ ∞)
    (hv1 : MemLp (W1p.value u : E → ℝ) 1 mu) (hg1 : MemLp (W1p.gradient u : E → E) 1 mu)
    (ξ : E) {p s : ℝ} (hp : 1 ≤ p) (hs : s ∈ Ioo (0 : ℝ) 1) :
    IntegrableOn (fun t : ℝ ↦ t ^ (-(p * s) - 1) *
        ∫ x : E, |continuousRep u (x + t • ξ) - continuousRep u x| ^ p ∂mu) (Ioi 0) :=
  (directional_bbm_core u hv1 hg1 ξ hp abs lipschitzWith_one_abs abs_nonneg
    (fun _ ↦ le_rfl) abs_mul_nonneg (fun _ ht ↦ integral_abs_sub_rpow_le u hg1 ξ hp ht)).1 s hs

/-- For `1 ≤ p < ∞` and `0 < s < 1`, the one-sided directional fractional energy integrand is
integrable on `(0, ∞)`. -/
theorem integrableOn_Ioi_rpow_mul_integral_posPart_sub_rpow (u : W1p mu ⊤ ∞)
    (hv1 : MemLp (W1p.value u : E → ℝ) 1 mu) (hg1 : MemLp (W1p.gradient u : E → E) 1 mu)
    (ξ : E) {p s : ℝ} (hp : 1 ≤ p) (hs : s ∈ Ioo (0 : ℝ) 1) :
    IntegrableOn (fun t : ℝ ↦ t ^ (-(p * s) - 1) *
        ∫ x : E, max (continuousRep u (x + t • ξ) - continuousRep u x) 0 ^ p ∂mu) (Ioi 0) :=
  (directional_bbm_core u hv1 hg1 ξ hp (fun y : ℝ ↦ max y 0) lipschitzWith_one_posPart
    (fun y ↦ le_max_right y 0) (fun y ↦ max_le (le_abs_self y) (abs_nonneg y))
    posPart_mul_nonneg (fun _ ht ↦ integral_posPart_sub_rpow_le u hg1 ξ hp ht)).1 s hs

/-- **Directional `W^{s,1}` finiteness** for `0 < s < 1` and every direction `ξ : E`. -/
theorem integrableOn_Ioi_rpow_mul_integral_abs_sub (u : W1p mu ⊤ ∞)
    (hv1 : MemLp (W1p.value u : E → ℝ) 1 mu) (hg1 : MemLp (W1p.gradient u : E → E) 1 mu)
    (ξ : E) {s : ℝ} (hs : s ∈ Ioo (0 : ℝ) 1) :
    IntegrableOn (fun t : ℝ ↦ t ^ (-(s + 1)) *
        ∫ x : E, |continuousRep u (x + t • ξ) - continuousRep u x| ∂mu) (Ioi 0) := by
  have h := integrableOn_Ioi_rpow_mul_integral_abs_sub_rpow u hv1 hg1 ξ (p := 1) le_rfl hs
  refine h.congr_fun (fun t _ ↦ ?_) measurableSet_Ioi
  simp only [one_mul, Real.rpow_one, neg_add_rev, sub_eq_add_neg, add_comm (-1) (-s)]

/-- **Extended-integral directional `W^{s,1}` finiteness** (`lintegral ≠ ⊤`) for `0 < s < 1` and
every direction `ξ : E`. -/
theorem lintegral_Ioi_rpow_mul_lintegral_abs_sub_ne_top (u : W1p mu ⊤ ∞)
    (hv1 : MemLp (W1p.value u : E → ℝ) 1 mu) (hg1 : MemLp (W1p.gradient u : E → E) 1 mu)
    (ξ : E) {s : ℝ} (hs : s ∈ Ioo (0 : ℝ) 1) :
    ∫⁻ t in Ioi (0 : ℝ), ENNReal.ofReal (t ^ (-(s + 1))) *
        ∫⁻ x : E, ‖continuousRep u (x + t • ξ) - continuousRep u x‖ₑ ∂mu ≠ ⊤ := by
  have hint := integrableOn_Ioi_rpow_mul_integral_abs_sub u hv1 hg1 ξ hs
  have hf1 := memLp_one_continuousRep u hv1
  have hint_x (t : ℝ) :
      Integrable (fun x : E ↦ |continuousRep u (x + t • ξ) - continuousRep u x|) mu :=
    (memLp_one_iff_integrable.1
      ((hf1.comp_measurePreserving (measurePreserving_add_right mu (t • ξ))).sub hf1)).abs
  have hcongr : ∀ᵐ t ∂volume.restrict (Ioi (0 : ℝ)),
      ENNReal.ofReal (t ^ (-(s + 1))) *
          ∫⁻ x : E, ‖continuousRep u (x + t • ξ) - continuousRep u x‖ₑ ∂mu =
        ‖t ^ (-(s + 1)) * ∫ x : E, |continuousRep u (x + t • ξ) - continuousRep u x| ∂mu‖ₑ := by
    filter_upwards [ae_restrict_mem measurableSet_Ioi] with t ht
    have hnonneg : 0 ≤ t ^ (-(s + 1)) *
        ∫ x : E, |continuousRep u (x + t • ξ) - continuousRep u x| ∂mu :=
      mul_nonneg (Real.rpow_nonneg ht.le _) (integral_nonneg fun _ ↦ abs_nonneg _)
    rw [Real.eNorm_of_nonneg hnonneg, ENNReal.ofReal_mul (Real.rpow_nonneg ht.le _)]
    congr 1
    rw [ofReal_integral_eq_lintegral_ofReal (hint_x t) (.of_forall fun _ ↦ abs_nonneg _)]
    congr 1
    ext x
    rw [Real.eNorm_eq_ofReal_abs]
  rw [lintegral_congr_ae hcongr]
  exact hint.hasFiniteIntegral.ne

/-- **Uniform upper bound for symmetric directional fractional energies** over `s ∈ (1/2, 1)` and
`‖ξ‖ ≤ 1`. -/
theorem mul_integral_Ioi_abs_sub_rpow_le_uniform (u : W1p mu ⊤ ∞)
    (hv1 : MemLp (W1p.value u : E → ℝ) 1 mu) (hg1 : MemLp (W1p.gradient u : E → E) 1 mu)
    {p : ℝ} (hp : 1 ≤ p) {s : ℝ} (hs : s ∈ Ioo (1 / 2 : ℝ) 1) {ξ : E} (hξ : ‖ξ‖ ≤ 1) :
    p * (1 - s) * ∫ t in Ioi (0 : ℝ), t ^ (-(p * s) - 1) *
        ∫ x : E, |continuousRep u (x + t • ξ) - continuousRep u x| ^ p ∂mu ≤
      ∫ x : E, ‖W1p.gradient u x‖ ^ p ∂mu + 2 ^ p * ∫ x : E, |continuousRep u x| ^ p ∂mu := by
  have hp0 : 0 ≤ p := zero_le_one.trans hp
  have hs01 : s ∈ Ioo (0 : ℝ) 1 := ⟨by linarith [hs.1], hs.2⟩
  have hbound := (directional_bbm_core u hv1 hg1 ξ hp abs lipschitzWith_one_abs abs_nonneg
    (fun _ ↦ le_rfl) abs_mul_nonneg (fun _ ht ↦ integral_abs_sub_rpow_le u hg1 ξ hp ht)).2.1 s
    hs01
  have h1s : (1 - s) / s ≤ 1 := by
    rw [div_le_one (by linarith [hs.1])]
    linarith [hs.1]
  have hF_nn : 0 ≤ 2 ^ p * ∫ x : E, |continuousRep u x| ^ p ∂mu :=
    mul_nonneg (by positivity) (integral_nonneg fun _ ↦ Real.rpow_nonneg (abs_nonneg _) _)
  have hg_top : MemLp (W1p.gradient u : E → E) ∞ mu :=
    (Lp.memLp (W1p.gradient u)).mono_measure (le_restrict_top mu)
  have hg_p : MemLp (W1p.gradient u : E → E) (ENNReal.ofReal p) mu :=
    hg1.of_one_top hg_top (by simpa only [ENNReal.ofReal_one] using ENNReal.ofReal_le_ofReal hp)
  have hint_g : Integrable (fun x : E ↦ ‖W1p.gradient u x‖ ^ p) mu := by
    have h := hg_p.integrable_norm_rpow (by positivity) ENNReal.ofReal_ne_top
    simpa only [ENNReal.toReal_ofReal hp0] using h
  have hgrad_le : ∫ x : E, |⟪W1p.gradient u x, ξ⟫_ℝ| ^ p ∂mu ≤
      ∫ x : E, ‖W1p.gradient u x‖ ^ p ∂mu := by
    refine integral_mono (integrable_abs_inner_gradient_rpow u hg1 ξ hp) hint_g fun x ↦ ?_
    refine Real.rpow_le_rpow (abs_nonneg _) ?_ hp0
    exact (abs_real_inner_le_norm (W1p.gradient u x) ξ).trans
      (mul_le_of_le_one_right (norm_nonneg _) hξ)
  calc p * (1 - s) * ∫ t in Ioi (0 : ℝ), t ^ (-(p * s) - 1) *
          ∫ x : E, |continuousRep u (x + t • ξ) - continuousRep u x| ^ p ∂mu
      ≤ ∫ x : E, |⟪W1p.gradient u x, ξ⟫_ℝ| ^ p ∂mu +
          (1 - s) / s * (2 ^ p * ∫ x : E, |continuousRep u x| ^ p ∂mu) := hbound
    _ ≤ ∫ x : E, ‖W1p.gradient u x‖ ^ p ∂mu +
          1 * (2 ^ p * ∫ x : E, |continuousRep u x| ^ p ∂mu) := by gcongr
    _ = _ := by rw [one_mul]

/-- **Uniform upper bound for one-sided directional fractional energies** over `s ∈ (1/2, 1)` and
`‖ξ‖ ≤ 1`. -/
theorem mul_integral_Ioi_posPart_sub_rpow_le_uniform (u : W1p mu ⊤ ∞)
    (hv1 : MemLp (W1p.value u : E → ℝ) 1 mu) (hg1 : MemLp (W1p.gradient u : E → E) 1 mu)
    {p : ℝ} (hp : 1 ≤ p) {s : ℝ} (hs : s ∈ Ioo (1 / 2 : ℝ) 1) {ξ : E} (hξ : ‖ξ‖ ≤ 1) :
    p * (1 - s) * ∫ t in Ioi (0 : ℝ), t ^ (-(p * s) - 1) *
        ∫ x : E, max (continuousRep u (x + t • ξ) - continuousRep u x) 0 ^ p ∂mu ≤
      ∫ x : E, ‖W1p.gradient u x‖ ^ p ∂mu + 2 ^ p * ∫ x : E, |continuousRep u x| ^ p ∂mu := by
  have hp0 : 0 ≤ p := zero_le_one.trans hp
  have hle : ∫ t in Ioi (0 : ℝ), t ^ (-(p * s) - 1) *
        ∫ x : E, max (continuousRep u (x + t • ξ) - continuousRep u x) 0 ^ p ∂mu ≤
      ∫ t in Ioi (0 : ℝ), t ^ (-(p * s) - 1) *
        ∫ x : E, |continuousRep u (x + t • ξ) - continuousRep u x| ^ p ∂mu := by
    have hs01 : s ∈ Ioo (0 : ℝ) 1 := ⟨by linarith [hs.1], hs.2⟩
    refine setIntegral_mono_ae_restrict
      (integrableOn_Ioi_rpow_mul_integral_posPart_sub_rpow u hv1 hg1 ξ hp hs01)
      (integrableOn_Ioi_rpow_mul_integral_abs_sub_rpow u hv1 hg1 ξ hp hs01) ?_
    filter_upwards [ae_restrict_mem measurableSet_Ioi] with t ht
    refine mul_le_mul_of_nonneg_left ?_ (Real.rpow_nonneg ht.le _)
    have hfp : MemLp (continuousRep u) (ENNReal.ofReal p) mu :=
      memLp_continuousRep_of_one u hv1
        (by simpa only [ENNReal.ofReal_one] using ENNReal.ofReal_le_ofReal hp)
    have hdiff_p : MemLp (fun x : E ↦ continuousRep u (x + t • ξ) - continuousRep u x)
        (ENNReal.ofReal p) mu :=
      (hfp.comp_measurePreserving (measurePreserving_add_right mu (t • ξ))).sub hfp
    have hint_abs :
        Integrable (fun x : E ↦ |continuousRep u (x + t • ξ) - continuousRep u x| ^ p) mu := by
      have h := hdiff_p.integrable_norm_rpow (by positivity) ENNReal.ofReal_ne_top
      simpa only [ENNReal.toReal_ofReal hp0, Real.norm_eq_abs] using h
    have hint_pos : Integrable
        (fun x : E ↦ max (continuousRep u (x + t • ξ) - continuousRep u x) 0 ^ p) mu := by
      have h := hdiff_p.pos_part.integrable_norm_rpow (by positivity) ENNReal.ofReal_ne_top
      simpa only [ENNReal.toReal_ofReal hp0, Real.norm_of_nonneg (le_max_right _ _)] using h
    refine integral_mono hint_pos hint_abs fun x ↦ ?_
    exact Real.rpow_le_rpow (le_max_right _ _) (max_le (le_abs_self _) (abs_nonneg _)) hp0
  have h1s : 0 ≤ p * (1 - s) := mul_nonneg hp0 (sub_nonneg.2 hs.2.le)
  exact (mul_le_mul_of_nonneg_left hle h1s).trans
    (mul_integral_Ioi_abs_sub_rpow_le_uniform u hv1 hg1 hp hs hξ)

/-- **Symmetric directional BBM convergence** (`s → 1⁻`) for fixed `1 ≤ p < ∞`. -/
theorem tendsto_integral_Ioi_abs_sub_rpow (u : W1p mu ⊤ ∞)
    (hv1 : MemLp (W1p.value u : E → ℝ) 1 mu) (hg1 : MemLp (W1p.gradient u : E → E) 1 mu)
    (ξ : E) {p : ℝ} (hp : 1 ≤ p) :
    Tendsto (fun s : ℝ ↦ p * (1 - s) * ∫ t in Ioi (0 : ℝ), t ^ (-(p * s) - 1) *
        ∫ x : E, |continuousRep u (x + t • ξ) - continuousRep u x| ^ p ∂mu)
      (𝓝[<] 1) (𝓝 (∫ x : E, |⟪W1p.gradient u x, ξ⟫_ℝ| ^ p ∂mu)) :=
  (directional_bbm_core u hv1 hg1 ξ hp abs lipschitzWith_one_abs abs_nonneg
    (fun _ ↦ le_rfl) abs_mul_nonneg (fun _ ht ↦ integral_abs_sub_rpow_le u hg1 ξ hp ht)).2.2

/-- **Asymmetric `+` directional BBM convergence** (`s → 1⁻`) for fixed `1 ≤ p < ∞`. -/
theorem tendsto_integral_Ioi_posPart_sub_rpow (u : W1p mu ⊤ ∞)
    (hv1 : MemLp (W1p.value u : E → ℝ) 1 mu) (hg1 : MemLp (W1p.gradient u : E → E) 1 mu)
    (ξ : E) {p : ℝ} (hp : 1 ≤ p) :
    Tendsto (fun s : ℝ ↦ p * (1 - s) * ∫ t in Ioi (0 : ℝ), t ^ (-(p * s) - 1) *
        ∫ x : E, max (continuousRep u (x + t • ξ) - continuousRep u x) 0 ^ p ∂mu)
      (𝓝[<] 1) (𝓝 (∫ x : E, max ⟪W1p.gradient u x, ξ⟫_ℝ 0 ^ p ∂mu)) :=
  (directional_bbm_core u hv1 hg1 ξ hp (fun y : ℝ ↦ max y 0) lipschitzWith_one_posPart
    (fun y ↦ le_max_right y 0) (fun y ↦ max_le (le_abs_self y) (abs_nonneg y))
    posPart_mul_nonneg (fun _ ht ↦ integral_posPart_sub_rpow_le u hg1 ξ hp ht)).2.2

/-- **Asymmetric `-` directional BBM convergence** (`s → 1⁻`) for fixed `1 ≤ p < ∞`, obtained
from `tendsto_integral_Ioi_posPart_sub_rpow` via `-ξ` and translation invariance. -/
theorem tendsto_integral_Ioi_negPart_sub_rpow (u : W1p mu ⊤ ∞)
    (hv1 : MemLp (W1p.value u : E → ℝ) 1 mu) (hg1 : MemLp (W1p.gradient u : E → E) 1 mu)
    (ξ : E) {p : ℝ} (hp : 1 ≤ p) :
    Tendsto (fun s : ℝ ↦ p * (1 - s) * ∫ t in Ioi (0 : ℝ), t ^ (-(p * s) - 1) *
        ∫ x : E, max (-(continuousRep u (x + t • ξ) - continuousRep u x)) 0 ^ p ∂mu)
      (𝓝[<] 1) (𝓝 (∫ x : E, max (-⟪W1p.gradient u x, ξ⟫_ℝ) 0 ^ p ∂mu)) := by
  have h := tendsto_integral_Ioi_posPart_sub_rpow u hv1 hg1 (-ξ) hp
  simp_rw [inner_neg_right] at h
  refine h.congr fun s ↦ ?_
  congr 1
  refine setIntegral_congr_fun measurableSet_Ioi fun t _ ↦ ?_
  congr 1
  rw [← integral_add_right_eq_self _ (t • ξ)]
  refine integral_congr_ae (.of_forall fun x ↦ ?_)
  simp [smul_neg, neg_sub]

end DirectionalBBM

/-! ### 5. Witnesses on `EuclideanSpace ℝ (Fin 2)` -/

section Witnesses

/-- **Positive witness**: the compactly supported tent function `x ↦ max (1 - ‖x‖) 0` on
`EuclideanSpace ℝ (Fin 2)` defines an element of `W^{1,∞}(ℝ²)` whose value and weak gradient lie
in `L¹(ℝ²)` and whose canonical continuous representative recovers the tent function everywhere. -/
theorem exists_tent_w1p_top_memLp_one :
    ∃ u : W1p (volume : Measure (EuclideanSpace ℝ (Fin 2))) ⊤ ∞,
      continuousRep u = (fun x ↦ max (1 - ‖x‖) 0) ∧
      MemLp (W1p.value u : EuclideanSpace ℝ (Fin 2) → ℝ) 1 volume ∧
      MemLp (W1p.gradient u : EuclideanSpace ℝ (Fin 2) → EuclideanSpace ℝ (Fin 2)) 1 volume ∧
      continuousRep u 0 = 1 := by
  let tent : EuclideanSpace ℝ (Fin 2) → ℝ := fun x ↦ max (1 - ‖x‖) 0
  have hlip : LipschitzWith 1 tent := by
    refine LipschitzWith.of_dist_le_mul fun x y ↦ ?_
    rw [NNReal.coe_one, one_mul, Real.dist_eq, dist_eq_norm]
    have h1 := (LipschitzWith.id.max_const (0 : ℝ)).dist_le_mul (1 - ‖x‖) (1 - ‖y‖)
    rw [NNReal.coe_one, one_mul, Real.dist_eq, Real.dist_eq] at h1
    refine h1.trans ?_
    rw [show (1 - ‖x‖) - (1 - ‖y‖) = ‖y‖ - ‖x‖ by ring]
    exact (abs_norm_sub_norm_le y x).trans_eq (norm_sub_rev y x)
  have hbdd : ∀ x : EuclideanSpace ℝ (Fin 2), |tent x| ≤ 1 := fun x ↦ by
    have h0 : 0 ≤ tent x := le_max_right _ _
    have h1 : tent x ≤ 1 := max_le (by linarith [norm_nonneg x]) zero_le_one
    rwa [abs_of_nonneg h0]
  refine ⟨ofLipschitzMemLp tent ⟨1, hlip⟩ ⟨1, hbdd⟩,
    continuousRep_ofLipschitzMemLp tent ⟨1, hlip⟩ ⟨1, hbdd⟩, ?_, ?_, ?_⟩
  · have hcpt : HasCompactSupport tent := by
      refine HasCompactSupport.of_support_subset_isCompact (isCompact_closedBall 0 1) ?_
      intro x hx
      rw [Function.mem_support] at hx
      rw [mem_closedBall_zero_iff]
      by_contra! hgt
      exact hx (max_eq_right (by linarith))
    have hint : Integrable tent volume := hlip.continuous.integrable_of_hasCompactSupport hcpt
    exact (memLp_one_iff_integrable.2 hint).ae_eq
      (value_ofLipschitzMemLp_ae tent ⟨1, hlip⟩ ⟨1, hbdd⟩).symm
  · have hmeas : AEStronglyMeasurable (∇ tent) (volume : Measure (EuclideanSpace ℝ (Fin 2))) :=
      (TauCeti.measurable_gradient tent).aestronglyMeasurable
    have hbound : ∀ x : EuclideanSpace ℝ (Fin 2),
        ‖∇ tent x‖ ≤
          (closedBall (0 : EuclideanSpace ℝ (Fin 2)) 1).indicator (fun _ ↦ (1 : ℝ)) x := by
      intro x
      by_cases hx : x ∈ closedBall (0 : EuclideanSpace ℝ (Fin 2)) 1
      · rw [indicator_of_mem hx, TauCeti.norm_gradient_eq_norm_fderiv]
        exact norm_fderiv_le_of_lipschitz ℝ hlip
      · rw [indicator_of_notMem hx]
        have hev : tent =ᶠ[𝓝 x] fun _ ↦ (0 : ℝ) := by
          filter_upwards [isClosed_closedBall.isOpen_compl.mem_nhds hx] with y hy
          rw [mem_compl_iff, mem_closedBall_zero_iff, not_le] at hy
          exact max_eq_right (by linarith)
        rw [TauCeti.norm_gradient_eq_norm_fderiv, hev.fderiv_eq, fderiv_const_apply, norm_zero]
    have hint_ind : Integrable
        ((closedBall (0 : EuclideanSpace ℝ (Fin 2)) 1).indicator (fun _ ↦ (1 : ℝ))) volume :=
      (integrableOn_const (C := (1 : ℝ)) measure_closedBall_lt_top.ne).integrable_indicator
        measurableSet_closedBall
    have hint : Integrable (∇ tent) volume := hint_ind.mono' hmeas (.of_forall hbound)
    exact (memLp_one_iff_integrable.2 hint).ae_eq
      (gradient_ofLipschitzMemLp_ae tent ⟨1, hlip⟩ ⟨1, hbdd⟩).symm
  · rw [continuousRep_ofLipschitzMemLp]
    simp [tent]

/-- **Negative witness**: the constant function `1` on `EuclideanSpace ℝ (Fin 2)` belongs to
`L^∞(ℝ²)` yet fails to belong to `L¹(ℝ²)`. -/
theorem const_one_memLp_top_not_memLp_one :
    MemLp (fun _ : EuclideanSpace ℝ (Fin 2) ↦ (1 : ℝ)) ∞
      (volume : Measure (EuclideanSpace ℝ (Fin 2))) ∧
    ¬ MemLp (fun _ : EuclideanSpace ℝ (Fin 2) ↦ (1 : ℝ)) 1
      (volume : Measure (EuclideanSpace ℝ (Fin 2))) := by
  refine ⟨memLp_top_of_bound aestronglyMeasurable_const 1 (.of_forall fun _ ↦ by norm_num), ?_⟩
  intro h1
  have hint := memLp_one_iff_integrable.1 h1
  rcases integrable_const_iff.1 hint with h0 | hfin
  · norm_num at h0
  · have : Nontrivial (EuclideanSpace ℝ (Fin 2)) :=
      Module.nontrivial_of_finrank_pos (by simp : 0 < Module.finrank ℝ (EuclideanSpace ℝ (Fin 2)))
    have huniv : (volume : Measure (EuclideanSpace ℝ (Fin 2))) Set.univ = ⊤ :=
      measure_univ_of_isAddLeftInvariant (volume : Measure (EuclideanSpace ℝ (Fin 2)))
    exact measure_ne_top (volume : Measure (EuclideanSpace ℝ (Fin 2))) Set.univ huniv

end Witnesses

end AnisotropicSobolev
