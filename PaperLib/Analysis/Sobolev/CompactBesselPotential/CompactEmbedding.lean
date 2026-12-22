/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The PaperLib contributors
-/
module

public import PaperLib.Analysis.Sobolev.BesselKernel
public import PaperLib.Analysis.Sobolev.CompactBesselPotential.Norm

import TauCeti.Analysis.Convolution.Young
import TauCeti.Analysis.Distribution.TemperedDistribution.Lp
import TauCeti.MeasureTheory.Function.Lp.CastMeasure
import TauCeti.MeasureTheory.Function.Lp.ExtendByZero
import TauCeti.MeasureTheory.Function.Lp.FrechetKolmogorov
import TauCeti.MeasureTheory.Integral.MinkowskiIntegral

/-!
# Domain Bessel-Potential Norms and Triebel Compact Embeddings

Develops (under standard Lean axioms) Bessel-potential domain norms and compact embedding
infrastructure complementing
`PaperLib.Analysis.Sobolev.CompactBesselPotential.Norm` (see also
`PaperLib.Analysis.Sobolev.CompactBesselPotential.AbelSmoothing` for 1D `W^{1,p}` and Abel
fractional-integral smoothing):

1. **Quotient Bessel-potential seminorm on subsets**:
   `PaperLib.TemperedDistribution.besselPotentialDomainNorm` defined as the infimum of whole-space
   `besselPotentialNorm q β U` over all extensions `U` agreeing almost everywhere with `f` on `Ω`,
   with its algebraic, monotonicity, and non-vacuity API.
2. **`L^σ` integrability of the Bessel kernel and complex convolution inversion**:
   `PaperLib.Sobolev.eLpNorm_besselKernel_le` and `PaperLib.Sobolev.memLp_besselKernel` for
   `finrank ℝ E * (1 - 1 / σ.toReal) < s`, together with complex `Lp` inversion
   (`PaperLib.Sobolev.besselPotential_neg_toTemperedDistribution_eq_convolutionLp` and
   `exists_lp_ae_eq_convolution_besselKernel_of_besselPotentialNorm_lt_top` in
   `PaperLib.TemperedDistribution`).
3. **Triebel–Rellich compact embedding on bounded measurable domains**:
   `PaperLib.TemperedDistribution.isCompact_closure_lp_of_besselPotentialDomainNorm_le` and
   `PaperLib.TemperedDistribution.exists_subseq_tendsto_lp_of_besselPotentialDomainNorm_le`
   (complex and real-valued), proved via Young's convolution inequality and the
   Fréchet–Kolmogorov compactness criterion
   (`TauCeti.isCompact_closure_of_comp_add_sub_of_isBounded_of_ae_eq_zero_compl`).

## Main declarations

* `PaperLib.TemperedDistribution.besselPotentialDomainNorm`, `besselPotentialDomainNorm_def`,
  `besselPotentialDomainNorm_le_besselPotentialNorm`, `besselPotentialDomainNorm_le_of_ae_eq`,
  `besselPotentialDomainNorm_congr_ae`, `besselPotentialDomainNorm_fun_zero`,
  `besselPotentialDomainNorm_empty`, `besselPotentialDomainNorm_of_lt_one`,
  `besselPotentialDomainNorm_order_zero`, `besselPotentialDomainNorm_mono_subset`,
  `besselPotentialDomainNorm_univ`, `besselPotentialDomainNorm_smul`,
  `besselPotentialDomainNorm_neg`, `besselPotentialDomainNorm_add_le`,
  `besselPotentialDomainNorm_lt_iff`, `besselPotentialDomainNorm_lt_top_iff`,
  `besselPotentialDomainNorm_order_zero_const`, `besselPotentialDomainNorm_order_zero_const_pos`.
* `PaperLib.Sobolev.eLpNorm_besselKernel_le`, `PaperLib.Sobolev.memLp_besselKernel`,
  `PaperLib.Sobolev.besselPotential_neg_toTemperedDistribution_eq_convolutionLp`.
* `PaperLib.TemperedDistribution.isCompact_closure_lp_of_besselPotentialDomainNorm_le`,
  `exists_lp_ae_eq_convolution_besselKernel_of_besselPotentialNorm_lt_top`,
  `exists_subseq_tendsto_lp_of_besselPotentialDomainNorm_le`,
  `exists_subseq_tendsto_lp_real_of_besselPotentialDomainNorm_le`.

## References

* E. M. Stein, *Singular Integrals and Differentiability Properties of Functions*,
  Princeton University Press, 1971, doi:10.1515/9781400883882.
* H. Triebel, *Theory of Function Spaces*, Springer Basel, 1983,
  doi:10.1007/978-3-0346-0416-1.
* V. Maz'ya, *Sobolev Spaces*, Springer Berlin Heidelberg, 2011,
  doi:10.1007/978-3-642-15564-2.
* G. Leoni, *A First Course in Sobolev Spaces*, American Mathematical Society, 2017,
  doi:10.1090/gsm/181.
* Yannis Galanos, *Euler--Lagrange Flow Monotonicity for the Radon Transform*, arXiv:2610.39818
  (2026) (source licensed under CC BY 4.0).
-/

public section

noncomputable section

open Filter FourierTransform MeasureTheory Metric Set TemperedDistribution TopologicalSpace
open scoped BesselPotentialSpace ContDiff Convolution ENNReal LineDeriv NNReal Real SchwartzMap
  Topology

/-! ### 1. Domain-restricted quotient Bessel-potential seminorm -/

namespace PaperLib.TemperedDistribution

section BesselPotentialDomainNorm

variable {E F : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
  [MeasurableSpace E] [BorelSpace E] [NormedAddCommGroup F] [NormedSpace ℂ F] [CompleteSpace F]

/-- Quotient Bessel-potential seminorm of `f : E → F` on a subset `Ω ⊆ E` at exponent `q` and
order `β`, defined as the infimum of `besselPotentialNorm q β U` over all extensions `U : E → F`
agreeing with `f` almost everywhere on `Ω`. -/
def besselPotentialDomainNorm (q : ℝ≥0∞) (β : ℝ) (Ω : Set E) (f : E → F) : ℝ≥0∞ :=
  sInf (besselPotentialNorm q β '' {U : E → F | U =ᵐ[volume.restrict Ω] f})

/-- Definitional formula for `PaperLib.TemperedDistribution.besselPotentialDomainNorm`. -/
theorem besselPotentialDomainNorm_def (q : ℝ≥0∞) (β : ℝ) (Ω : Set E) (f : E → F) :
    besselPotentialDomainNorm q β Ω f =
      sInf (besselPotentialNorm q β '' {U : E → F | U =ᵐ[volume.restrict Ω] f}) := by rfl

/-- The domain seminorm is bounded above by the whole-space norm of any extension agreeing with `f`
almost everywhere on `Ω`. -/
theorem besselPotentialDomainNorm_le_of_ae_eq (q : ℝ≥0∞) (β : ℝ) {Ω : Set E} {U f : E → F}
    (hUf : U =ᵐ[volume.restrict Ω] f) :
    besselPotentialDomainNorm q β Ω f ≤ besselPotentialNorm q β U :=
  sInf_le ⟨U, hUf, rfl⟩

/-- The domain seminorm is at most the whole-space Bessel-potential norm. -/
theorem besselPotentialDomainNorm_le_besselPotentialNorm (q : ℝ≥0∞) (β : ℝ) (Ω : Set E)
    (f : E → F) :
    besselPotentialDomainNorm q β Ω f ≤ besselPotentialNorm q β f :=
  besselPotentialDomainNorm_le_of_ae_eq q β .rfl

/-- `besselPotentialDomainNorm` depends only on the `volume.restrict Ω`-a.e. equivalence class of
`f`. -/
theorem besselPotentialDomainNorm_congr_ae {q : ℝ≥0∞} {β : ℝ} {Ω : Set E} {f g : E → F}
    (hfg : f =ᵐ[volume.restrict Ω] g) :
    besselPotentialDomainNorm q β Ω f = besselPotentialDomainNorm q β Ω g := by
  have hset : {U : E → F | U =ᵐ[volume.restrict Ω] f} =
      {U : E → F | U =ᵐ[volume.restrict Ω] g} := by
    ext U
    exact ⟨fun h ↦ h.trans hfg, fun h ↦ h.trans hfg.symm⟩
  simp only [besselPotentialDomainNorm_def, hset]

/-- Monotonicity of `besselPotentialDomainNorm` with respect to domain inclusion. -/
theorem besselPotentialDomainNorm_mono_subset (q : ℝ≥0∞) (β : ℝ) {Ω₁ Ω₂ : Set E} (hΩ : Ω₁ ⊆ Ω₂)
    (f : E → F) :
    besselPotentialDomainNorm q β Ω₁ f ≤ besselPotentialDomainNorm q β Ω₂ f := by
  refine le_sInf ?_
  rintro _ ⟨U, hU, rfl⟩
  exact besselPotentialDomainNorm_le_of_ae_eq q β
    (hU.filter_mono (ae_mono (Measure.restrict_mono hΩ le_rfl)))

/-- On `Ω = univ`, the domain seminorm coincides with `besselPotentialNorm`. -/
@[simp]
theorem besselPotentialDomainNorm_univ (q : ℝ≥0∞) (β : ℝ) (f : E → F) :
    besselPotentialDomainNorm q β univ f = besselPotentialNorm q β f := by
  refine le_antisymm (besselPotentialDomainNorm_le_besselPotentialNorm q β univ f) (le_sInf ?_)
  rintro _ ⟨U, hU, rfl⟩
  rw [Measure.restrict_univ] at hU
  exact (besselPotentialNorm_congr_ae hU).ge

/-- For `1 ≤ q`, the domain seminorm of the zero function is `0`. -/
@[simp]
theorem besselPotentialDomainNorm_fun_zero {q : ℝ≥0∞} (hq : 1 ≤ q) (β : ℝ) (Ω : Set E) :
    besselPotentialDomainNorm q β Ω (0 : E → F) = 0 :=
  le_antisymm
    ((besselPotentialDomainNorm_le_besselPotentialNorm q β Ω 0).trans_eq
      (besselPotentialNorm_fun_zero hq β))
    zero_le

/-- On the empty set, for `1 ≤ q`, every function has domain seminorm `0`. -/
@[simp]
theorem besselPotentialDomainNorm_empty {q : ℝ≥0∞} (hq : 1 ≤ q) (β : ℝ) (f : E → F) :
    besselPotentialDomainNorm q β ∅ f = 0 := by
  have h0 : f =ᵐ[volume.restrict (∅ : Set E)] (0 : E → F) := by simp [Filter.EventuallyEq]
  rw [besselPotentialDomainNorm_congr_ae h0, besselPotentialDomainNorm_fun_zero hq]

/-- For `q < 1`, `besselPotentialDomainNorm q β Ω f = ⊤`. -/
theorem besselPotentialDomainNorm_of_lt_one {q : ℝ≥0∞} (hq : q < 1) (β : ℝ) (Ω : Set E)
    (f : E → F) : besselPotentialDomainNorm q β Ω f = ⊤ := by
  rw [eq_top_iff, besselPotentialDomainNorm_def, le_sInf_iff]
  rintro _ ⟨U, -, rfl⟩
  rw [besselPotentialNorm_of_lt_one hq]

/-- At order `β = 0` and `1 ≤ q`, `besselPotentialDomainNorm q 0 Ω f` equals `eLpNorm f q` on `Ω`
for every measurable set `Ω`. -/
theorem besselPotentialDomainNorm_order_zero {q : ℝ≥0∞} (hq : 1 ≤ q) {Ω : Set E}
    (hΩ : MeasurableSet Ω) (f : E → F) :
    besselPotentialDomainNorm q 0 Ω f = eLpNorm f q (volume.restrict Ω) := by
  refine le_antisymm ?_ (le_sInf ?_)
  · calc besselPotentialDomainNorm q 0 Ω f
        ≤ besselPotentialDomainNorm q 0 Ω (Ω.indicator f) :=
          (besselPotentialDomainNorm_congr_ae
            (indicator_ae_eq_restrict hΩ.nullMeasurableSet)).ge
      _ ≤ besselPotentialNorm q 0 (Ω.indicator f) :=
          besselPotentialDomainNorm_le_besselPotentialNorm q 0 Ω _
      _ = eLpNorm (Ω.indicator f) q volume := besselPotentialNorm_order_zero hq _
      _ = eLpNorm f q (volume.restrict Ω) :=
          eLpNorm_indicator_eq_eLpNorm_restrict hΩ.nullMeasurableSet
  · rintro _ ⟨U, hU, rfl⟩
    rw [besselPotentialNorm_order_zero hq, ← eLpNorm_congr_ae hU]
    exact eLpNorm_mono_measure U Measure.restrict_le_self

/-- Positive homogeneity of `besselPotentialDomainNorm` under complex scalar multiplication. -/
@[simp]
theorem besselPotentialDomainNorm_smul {q : ℝ≥0∞} (hq : 1 ≤ q) (β : ℝ) (Ω : Set E) (c : ℂ)
    (f : E → F) :
    besselPotentialDomainNorm q β Ω (c • f) = ‖c‖ₑ * besselPotentialDomainNorm q β Ω f := by
  by_cases hc : c = 0
  · subst hc; simp [besselPotentialDomainNorm_fun_zero hq]
  have hle : ∀ (a : ℂ) (g : E → F),
      besselPotentialDomainNorm q β Ω (a • g) ≤ ‖a‖ₑ * besselPotentialDomainNorm q β Ω g := by
    intro a g
    by_cases ha : a = 0
    · subst ha; simp [besselPotentialDomainNorm_fun_zero hq]
    have ha_ne : ‖a‖ₑ ≠ 0 := eNorm_ne_zero.mpr ha
    rw [mul_comm, ← ENNReal.div_le_iff ha_ne eNorm_ne_top]
    conv_rhs => rw [besselPotentialDomainNorm_def]
    rw [le_sInf_iff]
    rintro _ ⟨U, hU, rfl⟩
    rw [mem_ofPred_eq] at hU
    rw [ENNReal.div_le_iff ha_ne eNorm_ne_top, mul_comm, ← besselPotentialNorm_smul hq β a U]
    exact besselPotentialDomainNorm_le_of_ae_eq q β (hU.mono fun _ h ↦ by simp [h])
  refine le_antisymm (hle c f) ?_
  calc ‖c‖ₑ * besselPotentialDomainNorm q β Ω f
      = ‖c‖ₑ * besselPotentialDomainNorm q β Ω (c⁻¹ • (c • f)) := by
        congr 2; ext x; simp [inv_smul_smul₀ hc]
    _ ≤ ‖c‖ₑ * (‖c⁻¹‖ₑ * besselPotentialDomainNorm q β Ω (c • f)) := by
        gcongr; exact hle c⁻¹ (c • f)
    _ = besselPotentialDomainNorm q β Ω (c • f) := by
        rw [← mul_assoc, ← eNorm_mul, mul_inv_cancel₀ hc, eNorm_one, one_mul]

/-- Negation preserves `besselPotentialDomainNorm`. -/
@[simp]
theorem besselPotentialDomainNorm_neg (q : ℝ≥0∞) (β : ℝ) (Ω : Set E) (f : E → F) :
    besselPotentialDomainNorm q β Ω (-f) = besselPotentialDomainNorm q β Ω f := by
  rcases lt_or_ge q 1 with hq | hq
  · rw [besselPotentialDomainNorm_of_lt_one hq, besselPotentialDomainNorm_of_lt_one hq]
  · rw [show -f = (-1 : ℂ) • f by ext; simp, besselPotentialDomainNorm_smul hq, eNorm_neg,
      eNorm_one, one_mul]

/-- Triangle inequality for `besselPotentialDomainNorm` at `1 ≤ q`. -/
theorem besselPotentialDomainNorm_add_le {q : ℝ≥0∞} (hq : 1 ≤ q) (β : ℝ) (Ω : Set E)
    (f g : E → F) :
    besselPotentialDomainNorm q β Ω (f + g) ≤
      besselPotentialDomainNorm q β Ω f + besselPotentialDomainNorm q β Ω g := by
  have hstep : ∀ U : E → F, U =ᵐ[volume.restrict Ω] f →
      besselPotentialDomainNorm q β Ω (f + g) ≤
        besselPotentialNorm q β U + besselPotentialDomainNorm q β Ω g := by
    intro U hU
    by_cases hUtop : besselPotentialNorm q β U = ⊤
    · simp [hUtop]
    rw [← tsub_le_iff_left]
    conv_rhs => rw [besselPotentialDomainNorm_def]
    rw [le_sInf_iff]
    rintro _ ⟨V, hV, rfl⟩
    rw [tsub_le_iff_left]
    exact (besselPotentialDomainNorm_le_of_ae_eq q β (hU.add hV)).trans
      (besselPotentialNorm_add_le hq β U V)
  by_cases hgtop : besselPotentialDomainNorm q β Ω g = ⊤
  · simp [hgtop]
  rw [← tsub_le_iff_right]
  conv_rhs => rw [besselPotentialDomainNorm_def]
  rw [le_sInf_iff]
  rintro _ ⟨U, hU, rfl⟩
  rw [tsub_le_iff_right]
  exact hstep U hU

/-- Strict upper-bound characterization of `besselPotentialDomainNorm`: there exists an extension
whose whole-space norm is strictly below `c`. -/
theorem besselPotentialDomainNorm_lt_iff {q : ℝ≥0∞} {β : ℝ} {Ω : Set E} {f : E → F} {c : ℝ≥0∞} :
    besselPotentialDomainNorm q β Ω f < c ↔
      ∃ U : E → F, U =ᵐ[volume.restrict Ω] f ∧ besselPotentialNorm q β U < c := by
  simp only [besselPotentialDomainNorm_def, sInf_lt_iff, mem_image, mem_ofPred_eq]
  constructor
  · rintro ⟨_, ⟨U, hU, rfl⟩, hlt⟩; exact ⟨U, hU, hlt⟩
  · rintro ⟨U, hU, hlt⟩; exact ⟨besselPotentialNorm q β U, ⟨U, hU, rfl⟩, hlt⟩

/-- Finiteness characterization for `besselPotentialDomainNorm`. -/
theorem besselPotentialDomainNorm_lt_top_iff {q : ℝ≥0∞} {β : ℝ} {Ω : Set E} {f : E → F} :
    besselPotentialDomainNorm q β Ω f < ⊤ ↔
      ∃ U : E → F, U =ᵐ[volume.restrict Ω] f ∧ besselPotentialNorm q β U < ⊤ :=
  besselPotentialDomainNorm_lt_iff

/-- Explicit evaluation of the order-zero domain Bessel-potential seminorm on a constant
function over any measurable set `Ω` of positive measure. -/
theorem besselPotentialDomainNorm_order_zero_const {q : ℝ≥0∞} (hq : 1 ≤ q) {Ω : Set E}
    (hΩm : MeasurableSet Ω) (hΩ_pos : 0 < volume Ω) (c : F) :
    besselPotentialDomainNorm q 0 Ω (fun _ : E ↦ c) =
      ‖c‖ₑ * (volume Ω) ^ (1 / q.toReal) := by
  rw [besselPotentialDomainNorm_order_zero hq hΩm]
  have hq0 : q ≠ 0 := (zero_lt_one.trans_le hq).ne'
  have hne : (volume.restrict Ω : Measure E) ≠ 0 := by
    intro hzero
    have := congrArg (fun μ : Measure E ↦ μ univ) hzero
    simp only [Measure.restrict_apply_univ, FunLike.coe_zero, Pi.zero_apply] at this
    exact hΩ_pos.ne' this
  rw [eLpNorm_const c hq0 hne, Measure.restrict_apply_univ]

/-- Non-vacuity witness: on a measurable set `Ω` with `0 < volume Ω < ⊤`, any nonzero constant
function `c` has strictly positive finite `H^{0, q}(Ω)` domain norm for `1 ≤ q < ∞`. -/
theorem besselPotentialDomainNorm_order_zero_const_pos {q : ℝ≥0∞} (hq : 1 ≤ q) (hq_top : q ≠ ⊤)
    {Ω : Set E} (hΩm : MeasurableSet Ω) (hΩ_pos : 0 < volume Ω) (hΩ_fin : volume Ω < ⊤)
    {c : F} (hc : c ≠ 0) :
    0 < besselPotentialDomainNorm q 0 Ω (fun _ : E ↦ c) ∧
      besselPotentialDomainNorm q 0 Ω (fun _ : E ↦ c) < ⊤ := by
  rw [besselPotentialDomainNorm_order_zero_const hq hΩm hΩ_pos c]
  have hq0 : q ≠ 0 := (zero_lt_one.trans_le hq).ne'
  have hrpow_pos : (0 : ℝ) < 1 / q.toReal := one_div_pos.mpr (ENNReal.toReal_pos hq0 hq_top)
  have hc_pos : 0 < ‖c‖ₑ := eNorm_pos.mpr hc
  have hrpow_pos' : 0 < (volume Ω) ^ (1 / q.toReal) := ENNReal.rpow_pos hΩ_pos hΩ_fin.ne
  have hrpow_lt_top : (volume Ω) ^ (1 / q.toReal) < ⊤ :=
    ENNReal.rpow_lt_top_of_nonneg hrpow_pos.le hΩ_fin.ne
  exact ⟨ENNReal.mul_pos hc_pos.ne' hrpow_pos'.ne', ENNReal.mul_lt_top eNorm_lt_top hrpow_lt_top⟩

example :
    0 < besselPotentialDomainNorm 2 0 (ball (0 : ℝ) 1) (fun _ : ℝ ↦ (1 : ℂ)) ∧
      besselPotentialDomainNorm 2 0 (ball (0 : ℝ) 1) (fun _ : ℝ ↦ (1 : ℂ)) < ⊤ :=
  besselPotentialDomainNorm_order_zero_const_pos (by norm_num) ENNReal.ofNat_ne_top
    measurableSet_ball (by simp [Real.volume_ball]) (by simp [Real.volume_ball]) one_ne_zero

end BesselPotentialDomainNorm

end PaperLib.TemperedDistribution

/-! ### 2. `L^σ` integrability of the Bessel kernel and complex convolution inversion -/

namespace PaperLib.Sobolev

section BesselKernelLp

open TauCeti

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
  [MeasurableSpace E] [BorelSpace E]

omit [FiniteDimensional ℝ E] in
private lemma measurable_besselIntegrand_aux (s : ℝ) :
    Measurable (Function.uncurry fun (x : E) (u : ℝ) ↦
      u ^ (s / 2 - 1) * Real.exp (-u) * heatKernel (u / (2 * π) ^ 2) x) := by
  have h1 : Measurable (fun p : E × ℝ ↦ p.2 ^ (s / 2 - 1) * Real.exp (-p.2)) :=
    (measurable_snd.pow_const _).mul (Real.continuous_exp.measurable.comp measurable_snd.neg)
  have h2 : Measurable (fun p : E × ℝ ↦ heatKernel (p.2 / (2 * π) ^ 2) p.1) := by
    have heq : (fun p : E × ℝ ↦ heatKernel (p.2 / (2 * π) ^ 2) p.1) =
        fun p : E × ℝ ↦
          (4 * π * (p.2 / (2 * π) ^ 2)) ^ (-(Module.finrank ℝ E : ℝ) / 2) *
            Real.exp (-‖p.1‖ ^ 2 / (4 * (p.2 / (2 * π) ^ 2))) := by
      ext p; exact heatKernel_apply _ _
    rw [heq]
    have ht : Measurable (fun p : E × ℝ ↦ p.2 / (2 * π) ^ 2) := measurable_snd.div_const _
    exact ((measurable_const.mul ht).pow_const _).mul
      (Real.continuous_exp.measurable.comp
        (((continuous_norm.measurable.comp measurable_fst).pow_const 2).neg.div
          (measurable_const.mul ht)))
  exact h1.mul h2

/-- **Explicit `L^σ` bound for the Bessel potential kernel.** For `s > 0`, `1 ≤ σ < ∞`, and
`finrank ℝ E * (1 - 1 / σ.toReal) < s`, the Bessel kernel `besselKernel s` satisfies the explicit
Minkowski–Gamma bound
`‖G_s‖_{L^σ} ≤ π^{(d/2)(1 - 1/σ)} · Γ((s - d(1 - 1/σ)) / 2) / Γ(s / 2)`. -/
theorem eLpNorm_besselKernel_le {s : ℝ} (hs : 0 < s) {σ : ℝ≥0∞} (hσ : 1 ≤ σ) (hσ_top : σ ≠ ⊤)
    (hdim : (Module.finrank ℝ E : ℝ) * (1 - 1 / σ.toReal) < s) :
    eLpNorm (besselKernel s : E → ℝ) σ volume ≤
      ENNReal.ofReal ((Real.Gamma (s / 2))⁻¹ *
        π ^ ((Module.finrank ℝ E : ℝ) / 2 * (1 - 1 / σ.toReal)) *
        Real.Gamma ((s - (Module.finrank ℝ E : ℝ) * (1 - 1 / σ.toReal)) / 2)) := by
  set d : ℝ := (Module.finrank ℝ E : ℝ)
  set θ : ℝ := 1 - 1 / σ.toReal
  set α : ℝ := (s - d * θ) / 2
  have hσ0 : σ ≠ 0 := (zero_lt_one.trans_le hσ).ne'
  have hσr : 1 ≤ σ.toReal := by exact_mod_cast ENNReal.toReal_mono hσ_top hσ
  have hσr_pos : 0 < σ.toReal := zero_lt_one.trans_le hσr
  have hα : 0 < α := half_pos (sub_pos.mpr hdim)
  have hγ : 0 < Real.Gamma (s / 2) := Real.Gamma_pos_of_pos (half_pos hs)
  have hmeas_int := measurable_besselIntegrand_aux (E := E) s
  have hmeas_K : AEStronglyMeasurable (besselKernel s : E → ℝ) volume :=
    (integrable_besselKernel hs).aestronglyMeasurable
  -- Pointwise enorm bound via `enorm_integral_le_lintegral_enorm`.
  let F : E → ℝ → ℝ≥0∞ := fun x u ↦
    ‖u ^ (s / 2 - 1) * Real.exp (-u) * heatKernel (u / (2 * π) ^ 2) x‖ₑ
  have hF_meas : Measurable (Function.uncurry F) := hmeas_int.eNorm
  have hpt : ∀ x : E, ‖besselKernel s x‖ₑ ≤
      ENNReal.ofReal (Real.Gamma (s / 2))⁻¹ * ∫⁻ u in Ioi (0 : ℝ), F x u := fun x ↦ by
    rw [besselKernel_def, eNorm_mul, Real.eNorm_eq_ofReal (inv_nonneg.mpr hγ.le)]
    gcongr
    exact eNorm_integral_le_lintegral_eNorm _
  -- Apply Minkowski's integral inequality in `L^{σ.toReal}`.
  rw [eLpNorm_eq_lintegral_rpow_eNorm_toReal hσ0 hσ_top hmeas_K]
  have hstep1 :
      (∫⁻ x : E, ‖besselKernel s x‖ₑ ^ σ.toReal) ^ (1 / σ.toReal) ≤
        ENNReal.ofReal (Real.Gamma (s / 2))⁻¹ *
          (∫⁻ x : E, (∫⁻ u in Ioi (0 : ℝ), F x u) ^ σ.toReal) ^ (1 / σ.toReal) := by
    calc (∫⁻ x : E, ‖besselKernel s x‖ₑ ^ σ.toReal) ^ (1 / σ.toReal)
        ≤ (∫⁻ x : E, (ENNReal.ofReal (Real.Gamma (s / 2))⁻¹ *
              ∫⁻ u in Ioi (0 : ℝ), F x u) ^ σ.toReal) ^ (1 / σ.toReal) := by
          gcongr with x; exact hpt x
      _ = (ENNReal.ofReal (Real.Gamma (s / 2))⁻¹ ^ σ.toReal *
            ∫⁻ x : E, (∫⁻ u in Ioi (0 : ℝ), F x u) ^ σ.toReal) ^ (1 / σ.toReal) := by
          congr 1
          simp_rw [ENNReal.mul_rpow_of_nonneg _ _ hσr_pos.le]
          exact lintegral_const_mul _ ((hF_meas.lintegral_prod_right').pow_const _)
      _ = ENNReal.ofReal (Real.Gamma (s / 2))⁻¹ *
            (∫⁻ x : E, (∫⁻ u in Ioi (0 : ℝ), F x u) ^ σ.toReal) ^ (1 / σ.toReal) := by
          rw [ENNReal.mul_rpow_of_nonneg _ _ (by positivity), ← ENNReal.rpow_mul,
            mul_one_div_cancel hσr_pos.ne', ENNReal.rpow_one]
  have hmink :
      (∫⁻ x : E, (∫⁻ u in Ioi (0 : ℝ), F x u) ^ σ.toReal) ^ (1 / σ.toReal) ≤
        ∫⁻ u in Ioi (0 : ℝ), (∫⁻ x : E, F x u ^ σ.toReal) ^ (1 / σ.toReal) :=
    lintegral_Lp_lintegral_le hF_meas.aemeasurable hσr
  -- Bound the inner `L^σ` heat-kernel norm for each `u > 0`.
  have hinner : ∀ u ∈ Ioi (0 : ℝ),
      (∫⁻ x : E, F x u ^ σ.toReal) ^ (1 / σ.toReal) ≤
        ENNReal.ofReal (π ^ (d / 2 * θ)) * ENNReal.ofReal (u ^ (α - 1) * Real.exp (-u)) := by
    intro u hu
    have hu' : 0 < u := hu
    have ht : 0 < u / (2 * π) ^ 2 := by positivity
    have hcoeff_pos : 0 < u ^ (s / 2 - 1) * Real.exp (-u) := by positivity
    have h4πt : 4 * π * (u / (2 * π) ^ 2) = u / π := by field_simp; ring
    have hF_split : ∀ x : E, F x u =
        ENNReal.ofReal (u ^ (s / 2 - 1) * Real.exp (-u)) *
          ‖heatKernel (u / (2 * π) ^ 2) x‖ₑ := fun x ↦ by
      simp only [F, eNorm_mul, ← Real.eNorm_eq_ofReal hcoeff_pos.le]
    simp_rw [hF_split, ENNReal.mul_rpow_of_nonneg _ _ hσr_pos.le]
    rw [lintegral_const_mul' _ _ (ENNReal.rpow_ne_top_of_nonneg hσr_pos.le ENNReal.ofReal_ne_top),
      ENNReal.mul_rpow_of_nonneg _ _ (by positivity), ← ENNReal.rpow_mul,
      mul_one_div_cancel hσr_pos.ne', ENNReal.rpow_one]
    have hheat : (∫⁻ x : E, ‖heatKernel (u / (2 * π) ^ 2) x‖ₑ ^ σ.toReal) ^ (1 / σ.toReal) ≤
        ENNReal.ofReal ((u / π) ^ (-d / 2 * θ)) := by
      have hK_meas : AEStronglyMeasurable (heatKernel (u / (2 * π) ^ 2) : E → ℝ) volume :=
        (integrable_heatKernel ht).aestronglyMeasurable
      rw [← eLpNorm_eq_lintegral_rpow_eNorm_toReal hσ0 hσ_top hK_meas, ← h4πt]
      exact eLpNorm_heatKernel_le ht hσ
    calc ENNReal.ofReal (u ^ (s / 2 - 1) * Real.exp (-u)) *
            (∫⁻ x : E, ‖heatKernel (u / (2 * π) ^ 2) x‖ₑ ^ σ.toReal) ^ (1 / σ.toReal)
        ≤ ENNReal.ofReal (u ^ (s / 2 - 1) * Real.exp (-u)) *
            ENNReal.ofReal ((u / π) ^ (-d / 2 * θ)) := by gcongr
      _ = ENNReal.ofReal (u ^ (s / 2 - 1) * Real.exp (-u) * (u / π) ^ (-d / 2 * θ)) :=
          (ENNReal.ofReal_mul hcoeff_pos.le).symm
      _ = ENNReal.ofReal (π ^ (d / 2 * θ) * (u ^ (α - 1) * Real.exp (-u))) := by
          congr 1
          rw [Real.div_rpow hu'.le Real.pi_pos.le,
            show -d / 2 * θ = -(d / 2 * θ) by ring,
            Real.rpow_neg Real.pi_pos.le, div_inv_eq_mul]
          calc u ^ (s / 2 - 1) * Real.exp (-u) * (u ^ (-(d / 2 * θ)) * π ^ (d / 2 * θ))
              = π ^ (d / 2 * θ) * ((u ^ (s / 2 - 1) * u ^ (-(d / 2 * θ))) * Real.exp (-u)) := by
                ring
            _ = π ^ (d / 2 * θ) * (u ^ (α - 1) * Real.exp (-u)) := by
                rw [← Real.rpow_add hu']
                congr 2; simp only [α]; ring_nf
      _ = ENNReal.ofReal (π ^ (d / 2 * θ)) * ENNReal.ofReal (u ^ (α - 1) * Real.exp (-u)) :=
          ENNReal.ofReal_mul (by positivity)
  have hγ_int : IntegrableOn (fun u : ℝ ↦ u ^ (α - 1) * Real.exp (-u)) (Ioi 0) volume :=
    (Real.GammaIntegral_convergent hα).congr_fun (fun u _ ↦ mul_comm _ _) measurableSet_Ioi
  have hlint_γ : ∫⁻ u in Ioi (0 : ℝ), ENNReal.ofReal (u ^ (α - 1) * Real.exp (-u)) =
      ENNReal.ofReal (Real.Gamma α) := by
    rw [← ofReal_integral_eq_lintegral_ofReal hγ_int
        ((ae_restrict_mem measurableSet_Ioi).mono fun u hu ↦ by have hu' : 0 < u := hu; positivity),
      Real.Gamma_eq_integral hα]
    congr 1
    exact setIntegral_congr_fun measurableSet_Ioi fun u _ ↦ mul_comm _ _
  calc (∫⁻ x : E, ‖besselKernel s x‖ₑ ^ σ.toReal) ^ (1 / σ.toReal)
      ≤ ENNReal.ofReal (Real.Gamma (s / 2))⁻¹ *
          ∫⁻ u in Ioi (0 : ℝ), (∫⁻ x : E, F x u ^ σ.toReal) ^ (1 / σ.toReal) :=
        hstep1.trans (mul_le_mul_right hmink _)
    _ ≤ ENNReal.ofReal (Real.Gamma (s / 2))⁻¹ *
          ∫⁻ u in Ioi (0 : ℝ),
            ENNReal.ofReal (π ^ (d / 2 * θ)) * ENNReal.ofReal (u ^ (α - 1) * Real.exp (-u)) :=
        mul_le_mul_right (setLIntegral_mono_ae' measurableSet_Ioi (.of_forall hinner)) _
    _ = ENNReal.ofReal (Real.Gamma (s / 2))⁻¹ *
          (ENNReal.ofReal (π ^ (d / 2 * θ)) * ENNReal.ofReal (Real.Gamma α)) := by
        rw [lintegral_const_mul' _ _ ENNReal.ofReal_ne_top, hlint_γ]
    _ = ENNReal.ofReal ((Real.Gamma (s / 2))⁻¹ * π ^ (d / 2 * θ) * Real.Gamma α) := by
        rw [← mul_assoc, ← ENNReal.ofReal_mul (inv_nonneg.mpr hγ.le),
          ← ENNReal.ofReal_mul (by positivity)]

/-- For `s > 0`, `1 ≤ σ < ∞`, and `finrank ℝ E * (1 - 1 / σ.toReal) < s`, the Bessel potential
kernel `besselKernel s` belongs to `L^σ(E)`. -/
theorem memLp_besselKernel {s : ℝ} (hs : 0 < s) {σ : ℝ≥0∞} (hσ : 1 ≤ σ) (hσ_top : σ ≠ ⊤)
    (hdim : (Module.finrank ℝ E : ℝ) * (1 - 1 / σ.toReal) < s) :
    MemLp (besselKernel s : E → ℝ) σ volume :=
  (memLp_iff_eLpNorm_of_pos (zero_lt_one.trans_le hσ)).mpr
    ((eLpNorm_besselKernel_le hs hσ hσ_top hdim).trans_lt ENNReal.ofReal_lt_top)

private lemma ofRealCLM_compLp_convolutionLp {s : ℝ} (hs : 0 < s) {q : ℝ≥0∞} [Fact (1 ≤ q)]
    (hq : q ≠ ⊤) (g : Lp ℝ q (volume : Measure E)) :
    Complex.ofRealCLM.compLp (convolutionLp hq (besselKernel s) volume g) =
      convolutionLp hq (besselKernel s) volume (Complex.ofRealCLM.compLp g) := by
  refine Lp.ext ?_
  have h1 := convolutionLp_ae_eq_convolution hq (integrable_besselKernel hs) (Lp.memLp g)
  rw [Lp.toLp_coeFn] at h1
  have h2 := convolutionLp_ae_eq_convolution hq (integrable_besselKernel hs)
    (Lp.memLp (Complex.ofRealCLM.compLp g))
  rw [Lp.toLp_coeFn] at h2
  have h3 : (besselKernel s ⋆[ContinuousLinearMap.lsmul ℝ ℝ, volume]
      (Complex.ofRealCLM.compLp g : E → ℂ)) =ᵐ[volume]
      fun x ↦ ((besselKernel s ⋆[ContinuousLinearMap.lsmul ℝ ℝ, volume] (g : E → ℝ)) x : ℂ) := by
    have hcg := Complex.ofRealCLM.coeFn_compLp (p := q) (μ := volume) g
    refine .of_forall fun x ↦ ?_
    simp only [convolution_lsmul]
    have hae : (fun y ↦ besselKernel s y • (Complex.ofRealCLM.compLp g : E → ℂ) (x - y)) =ᵐ[volume]
        fun y ↦ ((besselKernel s y • (g : E → ℝ) (x - y) : ℝ) : ℂ) := by
      filter_upwards [((volume : Measure E).measurePreserving_sub_left x).quasiMeasurePreserving.ae
        hcg] with y hy
      rw [hy, Complex.ofRealCLM_apply, Complex.real_smul, smul_eq_mul, Complex.ofReal_mul]
    rw [integral_congr_ae hae, integral_complex_ofReal]
  filter_upwards [Complex.ofRealCLM.coeFn_compLp (p := q) (μ := volume)
      (convolutionLp hq (besselKernel s) volume g), h1, h2, h3] with x hx1 hx2 hx3 hx4
  rw [hx1, Complex.ofRealCLM_apply, hx2, hx3, hx4]

/-- **Complex Bessel potential inversion via positive kernel convolution.** For `s > 0`,
`1 ≤ q < ∞`, and any complex `g ∈ L^q(E; ℂ)`, `J^{-s} g = G_s ⋆ g` as tempered distributions. -/
theorem besselPotential_neg_toTemperedDistribution_eq_convolutionLp
    {s : ℝ} (hs : 0 < s) {q : ℝ≥0∞} [Fact (1 ≤ q)] (hq : q ≠ ⊤)
    (g : Lp ℂ q (volume : Measure E)) :
    _root_.TemperedDistribution.besselPotential E ℂ (-s) (Lp.toTemperedDistribution g) =
      Lp.toTemperedDistribution (convolutionLp hq (besselKernel s) volume g) := by
  let g₁ : Lp ℝ q (volume : Measure E) := Complex.reCLM.compLp g
  let g₂ : Lp ℝ q (volume : Measure E) := Complex.imCLM.compLp g
  have hdecomp : g = Complex.ofRealCLM.compLp g₁ + Complex.I • Complex.ofRealCLM.compLp g₂ := by
    apply Lp.ext
    filter_upwards [Lp.coeFn_add (Complex.ofRealCLM.compLp g₁)
        (Complex.I • Complex.ofRealCLM.compLp g₂),
      Lp.coeFn_smul Complex.I (Complex.ofRealCLM.compLp g₂),
      Complex.ofRealCLM.coeFn_compLp g₁, Complex.ofRealCLM.coeFn_compLp g₂,
      Complex.reCLM.coeFn_compLp g, Complex.imCLM.coeFn_compLp g] with x hadd hsmul h1 h2 hr hi
    rw [hadd, Pi.add_apply, hsmul, Pi.smul_apply, h1, h2, Complex.ofRealCLM_apply,
      Complex.ofRealCLM_apply, hr, hi, Complex.reCLM_apply, Complex.imCLM_apply, smul_eq_mul,
      mul_comm Complex.I]
    exact (Complex.re_add_im (g x)).symm
  have hconv_I :
      convolutionLp hq (besselKernel s) volume (Complex.I • Complex.ofRealCLM.compLp g₂) =
      Complex.I • convolutionLp hq (besselKernel s) volume (Complex.ofRealCLM.compLp g₂) := by
    refine Lp.ext ?_
    have hA := convolutionLp_ae_eq_convolution hq (integrable_besselKernel hs)
      (Lp.memLp (Complex.I • Complex.ofRealCLM.compLp g₂))
    rw [Lp.toLp_coeFn] at hA
    have hB := convolutionLp_ae_eq_convolution hq (integrable_besselKernel hs)
      (Lp.memLp (Complex.ofRealCLM.compLp g₂))
    rw [Lp.toLp_coeFn] at hB
    filter_upwards [hA, hB, Lp.coeFn_smul Complex.I
        (convolutionLp hq (besselKernel s) volume (Complex.ofRealCLM.compLp g₂))] with x hxA hxB hxS
    rw [hxA, hxS, Pi.smul_apply, hxB, convolution_lsmul, convolution_lsmul, ← integral_smul]
    refine integral_congr_ae ?_
    filter_upwards [((volume : Measure E).measurePreserving_sub_left x).quasiMeasurePreserving.ae
      (Lp.coeFn_smul Complex.I (Complex.ofRealCLM.compLp g₂))] with y hy
    rw [hy, Pi.smul_apply, smul_comm]
  conv_lhs => rw [hdecomp, Lp.toTemperedDistribution_add, Lp.toTemperedDistribution_smul,
    map_add, map_smul,
    besselPotential_neg_toTemperedDistribution_ofReal_eq_convolutionLp hs hq g₁,
    besselPotential_neg_toTemperedDistribution_ofReal_eq_convolutionLp hs hq g₂,
    ofRealCLM_compLp_convolutionLp hs hq g₁, ofRealCLM_compLp_convolutionLp hs hq g₂,
    ← Lp.toTemperedDistribution_smul, ← Lp.toTemperedDistribution_add, ← hconv_I, ← map_add]
  rw [← hdecomp]

end BesselKernelLp

end PaperLib.Sobolev

/-! ### 3. Triebel compact embedding on bounded measurable domains -/

namespace PaperLib.TemperedDistribution

section TriebelCompactEmbedding

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
  [MeasurableSpace E] [BorelSpace E]

/-- **Bessel kernel representation for finite `besselPotentialNorm`.** If `s > 0`, `1 ≤ q < ∞`,
and `besselPotentialNorm q s f < ⊤`, then there exists `g ∈ L^q(E; ℂ)` with
`eLpNorm g q volume = besselPotentialNorm q s f` such that `f = G_s ⋆ g` almost everywhere. -/
theorem exists_lp_ae_eq_convolution_besselKernel_of_besselPotentialNorm_lt_top
    {q : ℝ≥0∞} (hq_top : q ≠ ⊤) {s : ℝ} (hs : 0 < s) {f : E → ℂ}
    (hf : besselPotentialNorm q s f < ⊤) :
    ∃ g : Lp ℂ q (volume : Measure E),
      eLpNorm (g : E → ℂ) q volume = besselPotentialNorm q s f ∧
        f =ᵐ[volume]
          TauCeti.besselKernel s ⋆[ContinuousLinearMap.lsmul ℝ ℝ, volume] (g : E → ℂ) := by
  obtain ⟨hq, u, g, hloc, hu, hg⟩ := besselPotentialNorm_lt_top_iff.mp hf
  have hnorm : besselPotentialNorm q s f = eLpNorm (g : E → ℂ) q volume :=
    besselPotentialNorm_eq_of_besselPotential_eq (hq := hq) hloc hu hg
  have hu_eq : u = Lp.toTemperedDistribution
      (TauCeti.convolutionLp hq_top (TauCeti.besselKernel s) volume g) := by
    calc u = besselPotential E ℂ (-s) (besselPotential E ℂ s u) := by
            rw [besselPotential_besselPotential_apply, add_neg_cancel, besselPotential_zero,
              ContinuousLinearMap.id_apply]
      _ = besselPotential E ℂ (-s) (Lp.toTemperedDistribution g) := by rw [hg]
      _ = Lp.toTemperedDistribution
            (TauCeti.convolutionLp hq_top (TauCeti.besselKernel s) volume g) :=
          PaperLib.Sobolev.besselPotential_neg_toTemperedDistribution_eq_convolutionLp hs hq_top g
  have hconv_ae :
      (TauCeti.convolutionLp hq_top (TauCeti.besselKernel s) volume g : E → ℂ) =ᵐ[volume]
        TauCeti.besselKernel s ⋆[ContinuousLinearMap.lsmul ℝ ℝ, volume] (g : E → ℂ) := by
    simpa [Lp.toLp_coeFn] using
      TauCeti.convolutionLp_ae_eq_convolution hq_top (TauCeti.integrable_besselKernel hs)
        (Lp.memLp g)
  have hf_ae : (TauCeti.convolutionLp hq_top (TauCeti.besselKernel s) volume g : E → ℂ) =ᵐ[volume]
      f :=
    Lp.ae_eq_of_toTemperedDistribution_apply_eq _ hloc fun φ ↦ by rw [← hu_eq, (hu φ).2]
  exact ⟨g, hnorm.symm, hf_ae.symm.trans hconv_ae⟩

private lemma besselKernel_convolution_translate_sub {s : ℝ} (hs : 0 < s)
    {q : ℝ≥0∞} [Fact (1 ≤ q)] (hq_top : q ≠ ⊤) (g : Lp ℂ q (volume : Measure E)) (h : E) :
    (fun x : E ↦
        (TauCeti.besselKernel s ⋆[ContinuousLinearMap.lsmul ℝ ℝ, volume] (g : E → ℂ)) (x + h) -
        (TauCeti.besselKernel s ⋆[ContinuousLinearMap.lsmul ℝ ℝ, volume] (g : E → ℂ)) x) =ᵐ[volume]
      ((fun t : E ↦ TauCeti.besselKernel s (t + h) - TauCeti.besselKernel s t) ⋆[
        ContinuousLinearMap.lsmul ℝ ℝ, volume] (g : E → ℂ)) := by
  have hint_K := TauCeti.integrable_besselKernel (E := E) hs
  have hint_Kh : Integrable (fun t : E ↦ TauCeti.besselKernel s (t + h)) volume :=
    hint_K.comp_add_right h
  have hint_sub : Integrable (fun t : E ↦ TauCeti.besselKernel s (t + h) - TauCeti.besselKernel s t)
      volume := hint_Kh.sub hint_K
  have hae_K : (TauCeti.convolutionLp hq_top (TauCeti.besselKernel s) volume g : E → ℂ) =ᵐ[volume]
      TauCeti.besselKernel s ⋆[ContinuousLinearMap.lsmul ℝ ℝ, volume] (g : E → ℂ) := by
    simpa [Lp.toLp_coeFn] using
      TauCeti.convolutionLp_ae_eq_convolution hq_top hint_K (Lp.memLp g)
  have hae_sub : (TauCeti.convolutionLp hq_top
      (fun t : E ↦ TauCeti.besselKernel s (t + h) - TauCeti.besselKernel s t) volume g : E → ℂ)
      =ᵐ[volume]
      ((fun t : E ↦ TauCeti.besselKernel s (t + h) - TauCeti.besselKernel s t) ⋆[
        ContinuousLinearMap.lsmul ℝ ℝ, volume] (g : E → ℂ)) := by
    simpa [Lp.toLp_coeFn] using
      TauCeti.convolutionLp_ae_eq_convolution hq_top hint_sub (Lp.memLp g)
  -- Identify the Lp-level difference `translateLp h (G_s ⋆ g) - (G_s ⋆ g)`
  -- with `(τ_h G_s - G_s) ⋆ g`.
  have hlp_eq :
      (volume : Measure E).translateLp q h
        (TauCeti.convolutionLp hq_top (TauCeti.besselKernel s) volume g) -
        TauCeti.convolutionLp hq_top (TauCeti.besselKernel s) volume g =
      TauCeti.convolutionLp hq_top
        (fun t : E ↦ TauCeti.besselKernel s (t + h) - TauCeti.besselKernel s t) volume g := by
    rw [TauCeti.convolutionLp_apply hq_top hint_K,
      TauCeti.convolutionLp_apply hq_top hint_sub]
    have htr : (volume : Measure E).translateLp q h
        (∫ y : E, TauCeti.besselKernel s y • (volume : Measure E).translateLp q (-y) g) =
        ∫ y : E, TauCeti.besselKernel s (y + h) • (volume : Measure E).translateLp q (-y) g := by
      rw [← LinearIsometryEquiv.coe_toLinearIsometry, ← LinearIsometry.integral_comp_comm]
      have hcomm : (fun y : E ↦
          ((volume : Measure E).translateLp q h).toLinearIsometry
            (TauCeti.besselKernel s y • (volume : Measure E).translateLp q (-y) g)) =
          fun y : E ↦ TauCeti.besselKernel s y • (volume : Measure E).translateLp q (h - y) g := by
        funext y
        simp only [LinearIsometryEquiv.coe_toLinearIsometry, map_smul]
        congr 1
        refine Lp.ext ?_
        filter_upwards [Measure.coeFn_translateLp h ((volume : Measure E).translateLp q (-y) g),
          Measure.coeFn_translateLp (h - y) g,
          (measurePreserving_add_right volume h).quasiMeasurePreserving.ae
            (Measure.coeFn_translateLp (-y) g)] with z hz1 hz2 hz3
        simp only [hz1, Function.comp_apply, hz3, hz2, ← sub_eq_add_neg, add_sub_assoc]
      rw [hcomm, ← integral_add_right_eq_self _ h]
      refine integral_congr_ae (.of_forall fun y ↦ ?_)
      simp [sub_eq_add_neg, add_comm]
    rw [htr, ← integral_sub (TauCeti.integrable_smul_translateLp hq_top hint_Kh g)
        (TauCeti.integrable_smul_translateLp hq_top hint_K g)]
    refine integral_congr_ae (.of_forall fun y ↦ ?_)
    exact (sub_smul _ _ _).symm
  have htr_ae :
      (((volume : Measure E).translateLp q h
        (TauCeti.convolutionLp hq_top (TauCeti.besselKernel s) volume g) : E → ℂ)) =ᵐ[volume]
      fun x : E ↦
        (TauCeti.besselKernel s ⋆[ContinuousLinearMap.lsmul ℝ ℝ, volume] (g : E → ℂ)) (x + h) :=
    (Measure.coeFn_translateLp h _).trans
      ((measurePreserving_add_right volume h).quasiMeasurePreserving.ae_eq_comp hae_K)
  filter_upwards [Lp.coeFn_sub
      ((volume : Measure E).translateLp q h
        (TauCeti.convolutionLp hq_top (TauCeti.besselKernel s) volume g))
      (TauCeti.convolutionLp hq_top (TauCeti.besselKernel s) volume g),
    Lp.ext_iff.mp hlp_eq, htr_ae, hae_K, hae_sub] with x hsub hlp h1 h2 h3
  rw [← h3, ← hlp, hsub, Pi.sub_apply, h1, h2]

private lemma inv_eq_ofReal_inv_toReal {x : ℝ≥0∞} (hx0 : x ≠ 0) (hx_top : x ≠ ⊤) :
    x⁻¹ = ENNReal.ofReal x.toReal⁻¹ := by
  have hx_pos : 0 < x.toReal := ENNReal.toReal_pos hx0 hx_top
  rw [ENNReal.ofReal_inv_of_pos hx_pos, ENNReal.ofReal_toReal hx_top]

/-- Auxiliary exponent calculation for Young's inequality: given `1 ≤ p ≤ r < ∞` with
`d * (1 / p.toReal - 1 / r.toReal) < s`, constructs `σ ∈ [1, ∞)` satisfying
`σ⁻¹ + p⁻¹ = 1 + r⁻¹` and `d * (1 - 1 / σ.toReal) < s`. -/
private lemma exists_young_exponent {d s : ℝ} {p r : ℝ≥0∞}
    (hp : 1 ≤ p) (hp_top : p ≠ ⊤) (hpr : p ≤ r) (hr_top : r ≠ ⊤)
    (hsub : d * (1 / p.toReal - 1 / r.toReal) < s) :
    ∃ σ : ℝ≥0∞, 1 ≤ σ ∧ σ ≠ ⊤ ∧ σ⁻¹ + p⁻¹ = 1 + r⁻¹ ∧
      d * (1 - 1 / σ.toReal) < s := by
  have hp0 : p ≠ 0 := (zero_lt_one.trans_le hp).ne'
  have hr0 : r ≠ 0 := (zero_lt_one.trans_le (hp.trans hpr)).ne'
  have hpr_real : p.toReal ≤ r.toReal := ENNReal.toReal_mono hr_top hpr
  have hp_real : 1 ≤ p.toReal := by exact_mod_cast ENNReal.toReal_mono hp_top hp
  have hp_pos : 0 < p.toReal := zero_lt_one.trans_le hp_real
  have hr_pos : 0 < r.toReal := hp_pos.trans_le hpr_real
  set invσ : ℝ := 1 + r.toReal⁻¹ - p.toReal⁻¹
  have hinvσ_pos : 0 < invσ := by
    have : p.toReal⁻¹ ≤ 1 := inv_le_one_of_one_le₀ hp_real
    have : 0 < r.toReal⁻¹ := inv_pos.mpr hr_pos
    linarith
  have hinvσ_le : invσ ≤ 1 := by
    have : r.toReal⁻¹ ≤ p.toReal⁻¹ := (inv_le_inv₀ hr_pos hp_pos).mpr hpr_real
    linarith
  set σ : ℝ≥0∞ := ENNReal.ofReal invσ⁻¹
  have hσ_top : σ ≠ ⊤ := ENNReal.ofReal_ne_top
  have hσ_toReal : σ.toReal = invσ⁻¹ := ENNReal.toReal_ofReal (inv_nonneg.mpr hinvσ_pos.le)
  have hσ_ge_one : 1 ≤ σ := by
    rw [← ENNReal.ofReal_one]
    exact ENNReal.ofReal_le_ofReal ((one_le_inv₀ hinvσ_pos).mpr hinvσ_le)
  have hinv_eq : σ⁻¹ = ENNReal.ofReal invσ := by
    rw [show σ = ENNReal.ofReal invσ⁻¹ from rfl, ENNReal.ofReal_inv_of_pos hinvσ_pos, inv_inv]
  have hsum : σ⁻¹ + p⁻¹ = 1 + r⁻¹ := by
    rw [hinv_eq, inv_eq_ofReal_inv_toReal hp0 hp_top, inv_eq_ofReal_inv_toReal hr0 hr_top,
      ← ENNReal.ofReal_one,
      ← ENNReal.ofReal_add hinvσ_pos.le (inv_nonneg.mpr hp_pos.le),
      ← ENNReal.ofReal_add zero_le_one (inv_nonneg.mpr hr_pos.le)]
    congr 1; simp only [invσ]; ring
  have hdim : d * (1 - 1 / σ.toReal) < s := by
    have h1 : 1 - 1 / σ.toReal = 1 / p.toReal - 1 / r.toReal := by
      rw [hσ_toReal, one_div, inv_inv]; simp only [invσ, one_div]; ring
    rwa [h1]
  exact ⟨σ, hσ_ge_one, hσ_top, hsum, hdim⟩

/-- Core Fréchet–Kolmogorov compactness for `p ≤ r < ∞`: bounded subsets of `H^{s, p}(Ω)`
(in the quotient norm `besselPotentialDomainNorm`) are relatively compact in `L^r(Ω)` whenever
`finrank ℝ E * (1 / p.toReal - 1 / r.toReal) < s`. -/
private lemma isCompact_closure_lp_of_besselPotentialDomainNorm_le_of_le
    {p r : ℝ≥0∞} [Fact (1 ≤ p)] [Fact (1 ≤ r)] (hp_top : p ≠ ⊤) (hr_top : r ≠ ⊤) (hpr : p ≤ r)
    {s : ℝ} (hs : 0 < s)
    (hsub : (Module.finrank ℝ E : ℝ) * (1 / p.toReal - 1 / r.toReal) < s)
    {Ω : Set E} (hΩm : MeasurableSet Ω) (hΩb : Bornology.IsBounded Ω)
    {M : ℝ≥0∞} (hM : M ≠ ⊤) {S : Set (Lp ℂ r (volume.restrict Ω))}
    (hS : ∀ f ∈ S, besselPotentialDomainNorm p s Ω (f : E → ℂ) ≤ M) :
    IsCompact (closure S) := by
  have hp : 1 ≤ p := Fact.out
  have hr : 1 ≤ r := Fact.out
  have hr0 : r ≠ 0 := (zero_lt_one.trans_le hr).ne'
  have hr_pos : 0 < r.toReal := ENNReal.toReal_pos hr0 hr_top
  -- Choose `σ` for Young's inequality `L^σ ⋆ L^p → L^r`, and a strictly larger `r' > r`
  -- still in the subcritical range to control boundary-indicator translation increments.
  obtain ⟨σ, hσ1, hσ_top, hσ_sum, hσ_dim⟩ :=
    exists_young_exponent hp hp_top hpr hr_top hsub
  have hKσ : MemLp (TauCeti.besselKernel s : E → ℝ) σ volume :=
    PaperLib.Sobolev.memLp_besselKernel hs hσ1 hσ_top hσ_dim
  -- Choose `r' > r` with `d * (1 / p.toReal - 1 / r'.toReal) < s`.
  set d : ℝ := (Module.finrank ℝ E : ℝ)
  set gap : ℝ := s - d * (1 / p.toReal - 1 / r.toReal)
  have hgap : 0 < gap := sub_pos.mpr hsub
  set εr : ℝ := min (1 / (2 * r.toReal)) (gap / (2 * (d + 1)))
  have hεr_pos : 0 < εr := lt_min (by positivity) (by positivity)
  have hεr_lt : εr < 1 / r.toReal :=
    (min_le_left _ _).trans_lt (by
      have : 0 < 1 / r.toReal := by positivity
      linarith [show 1 / (2 * r.toReal) = (1 / r.toReal) / 2 by ring])
  set invr' : ℝ := 1 / r.toReal - εr
  have hinvr'_pos : 0 < invr' := sub_pos.mpr hεr_lt
  set r' : ℝ≥0∞ := ENNReal.ofReal invr'⁻¹
  have hr'_top : r' ≠ ⊤ := ENNReal.ofReal_ne_top
  have hr'_toReal : r'.toReal = invr'⁻¹ := ENNReal.toReal_ofReal (inv_nonneg.mpr hinvr'_pos.le)
  have hrr' : r < r' := by
    have hlt_real : r.toReal < r'.toReal := by
      rw [hr'_toReal, lt_inv_comm₀ hr_pos hinvr'_pos]
      simpa only [invr', one_div] using sub_lt_self r.toReal⁻¹ hεr_pos
    exact (ENNReal.toReal_lt_toReal hr_top hr'_top).mp hlt_real
  have hpr' : p ≤ r' := hpr.trans hrr'.le
  have hsub' : d * (1 / p.toReal - 1 / r'.toReal) < s := by
    have h1 : 1 / r'.toReal = 1 / r.toReal - εr := by rw [hr'_toReal, one_div, inv_inv]
    have hd_nn : 0 ≤ d := Nat.cast_nonneg _
    have hεd : d * εr ≤ gap / 2 := by
      calc d * εr ≤ (d + 1) * (gap / (2 * (d + 1))) := by
            gcongr
            · linarith
            · exact min_le_right _ _
        _ = gap / 2 := by field_simp
    have : d * (1 / p.toReal - 1 / r'.toReal) = d * (1 / p.toReal - 1 / r.toReal) + d * εr := by
      rw [h1]; ring
    linarith [show gap = s - d * (1 / p.toReal - 1 / r.toReal) from rfl]
  obtain ⟨σ', hσ'1, hσ'_top, hσ'_sum, hσ'_dim⟩ :=
    exists_young_exponent hp hp_top hpr' hr'_top hsub'
  have hKσ' : MemLp (TauCeti.besselKernel s : E → ℝ) σ' volume :=
    PaperLib.Sobolev.memLp_besselKernel hs hσ'1 hσ'_top hσ'_dim
  -- Hölder conjugate `ρ` with `1 / ρ + 1 / r' = 1 / r`, i.e. `1 / ρ = εr`.
  set ρ : ℝ≥0∞ := ENNReal.ofReal εr⁻¹
  have hρ_top : ρ ≠ ⊤ := ENNReal.ofReal_ne_top
  have hρ_holder : ENNReal.HolderTriple ρ r' r := by
    refine ⟨?_⟩
    have hρ_inv : ρ⁻¹ = ENNReal.ofReal εr := by
      rw [show ρ = ENNReal.ofReal εr⁻¹ from rfl, ENNReal.ofReal_inv_of_pos hεr_pos, inv_inv]
    have hr'_inv : r'⁻¹ = ENNReal.ofReal invr' := by
      rw [show r' = ENNReal.ofReal invr'⁻¹ from rfl, ENNReal.ofReal_inv_of_pos hinvr'_pos, inv_inv]
    have hr_inv : r⁻¹ = ENNReal.ofReal (1 / r.toReal) := by
      rw [one_div, inv_eq_ofReal_inv_toReal hr0 hr_top]
    rw [hρ_inv, hr'_inv, hr_inv, ← ENNReal.ofReal_add hεr_pos.le hinvr'_pos.le]
    congr 1; simp only [invr']; ring
  -- Embed `Lp ℂ r (volume.restrict Ω)` isometrically into `Lp ℂ r volume` by extending by zero.
  let ι : Lp ℂ r (volume.restrict Ω) →ₗᵢ[ℂ] Lp ℂ r (volume : Measure E) :=
    (TauCeti.castLpₗᵢ (𝕜 := ℂ)
      (Measure.restrict_univ (μ := (volume : Measure E)))).toLinearIsometry.comp
      (TauCeti.extendByZeroLpₗᵢ ℂ volume hΩm.nullMeasurableSet (subset_univ Ω))
  have hι_coe : ∀ f : Lp ℂ r (volume.restrict Ω),
      (ι f : E → ℂ) =ᵐ[volume] Ω.indicator (f : E → ℂ) := by
    intro f
    have h1 := (TauCeti.coeFn_extendByZeroLpₗᵢ ℂ hΩm.nullMeasurableSet (subset_univ Ω)
      f).filter_mono
      (le_of_eq (congrArg ae (Measure.restrict_univ (μ := (volume : Measure E)))).symm)
    filter_upwards [h1] with x hx
    change TauCeti.castLpₗᵢ (𝕜 := ℂ) Measure.restrict_univ
      (TauCeti.extendByZeroLpₗᵢ ℂ volume hΩm.nullMeasurableSet (subset_univ Ω) f) x = _
    rw [TauCeti.coeFn_castLpₗᵢ]
    exact hx
  -- For every `f ∈ S`, choose an extension `U = G_s ⋆ g` with `‖g‖_p ≤ M + 1`.
  set M₁ : ℝ≥0∞ := M + 1
  have hM₁ : M₁ ≠ ⊤ := ENNReal.add_ne_top.mpr ⟨hM, ENNReal.one_ne_top⟩
  have hrep : ∀ f ∈ S, ∃ g : Lp ℂ p (volume : Measure E),
      eLpNorm (g : E → ℂ) p volume ≤ M₁ ∧
      (f : E → ℂ) =ᵐ[volume.restrict Ω]
        TauCeti.besselKernel s ⋆[ContinuousLinearMap.lsmul ℝ ℝ, volume] (g : E → ℂ) := by
    intro f hf
    have hlt : besselPotentialDomainNorm p s Ω (f : E → ℂ) < M₁ :=
      (hS f hf).trans_lt (ENNReal.lt_add_right hM one_ne_zero)
    obtain ⟨U, hUf, hU_lt⟩ := besselPotentialDomainNorm_lt_iff.mp hlt
    obtain ⟨g, hg_norm, hU_conv⟩ :=
      exists_lp_ae_eq_convolution_besselKernel_of_besselPotentialNorm_lt_top hp_top hs
        (hU_lt.trans_le le_top)
    exact ⟨g, hg_norm.trans_le hU_lt.le,
      hUf.symm.trans (hU_conv.filter_mono (ae_mono Measure.restrict_le_self))⟩
  -- Check the Fréchet–Kolmogorov hypotheses for `ι '' S` inside `Lp ℂ r volume`.
  have hsupp : ∀ v ∈ ι '' S, ∀ᵐ x ∂volume, x ∉ Ω → v x = 0 := by
    rintro _ ⟨f, -, rfl⟩
    filter_upwards [hι_coe f] with x hx hnx
    rw [hx, indicator_of_notMem hnx]
  have hbdd : ∀ v ∈ ι '' S, eLpNorm (v : E → ℂ) r volume ≤
      eLpNorm (TauCeti.besselKernel s : E → ℝ) σ volume * M₁ := by
    rintro _ ⟨f, hf, rfl⟩
    obtain ⟨g, hg_norm, hfg⟩ := hrep f hf
    have hι_ae : (ι f : E → ℂ) =ᵐ[volume]
        Ω.indicator (TauCeti.besselKernel s ⋆[ContinuousLinearMap.lsmul ℝ ℝ, volume]
          (g : E → ℂ)) :=
      (hι_coe f).trans ((ae_eq_restrict_iff_indicator_ae_eq hΩm).mp hfg)
    rw [eLpNorm_congr_ae hι_ae]
    calc eLpNorm (Ω.indicator
            (TauCeti.besselKernel s ⋆[ContinuousLinearMap.lsmul ℝ ℝ, volume] (g : E → ℂ))) r volume
        ≤ eLpNorm (TauCeti.besselKernel s ⋆[ContinuousLinearMap.lsmul ℝ ℝ, volume] (g : E → ℂ))
            r volume := eLpNorm_indicator_le _ hΩm.nullMeasurableSet
      _ ≤ ‖ContinuousLinearMap.lsmul ℝ ℝ (E := ℂ)‖ₑ *
            eLpNorm (TauCeti.besselKernel s : E → ℝ) σ volume *
            eLpNorm (g : E → ℂ) p volume :=
          eLpNorm_convolution_le_of_inv_add_inv_eq (ContinuousLinearMap.lsmul ℝ ℝ) hσ1 hp hσ_sum
            hKσ.aestronglyMeasurable (Lp.aestronglyMeasurable g)
      _ ≤ 1 * eLpNorm (TauCeti.besselKernel s : E → ℝ) σ volume * M₁ := by
          gcongr
          · rw [← ofReal_norm]; exact ENNReal.ofReal_le_one.mpr ContinuousLinearMap.opNorm_lsmul_le
      _ = eLpNorm (TauCeti.besselKernel s : E → ℝ) σ volume * M₁ := by rw [one_mul]
  have hB_fin : eLpNorm (TauCeti.besselKernel s : E → ℝ) σ volume * M₁ ≠ ⊤ :=
    ENNReal.mul_ne_top hKσ.eLpNorm_ne_top hM₁
  -- Translation equicontinuity of `ι '' S` in `L^r(E)`.
  have htrans : ∀ ε : ℝ≥0∞, 0 < ε → ∃ δ > 0, ∀ v ∈ ι '' S, ∀ h : E, ‖h‖ < δ →
      eLpNorm (fun x ↦ v (x + h) - v x) r volume ≤ ε := by
    intro ε hε
    set ε₂ : ℝ≥0∞ := min (ε / 2) 1
    have hε₂_pos : 0 < ε₂ := lt_min (ENNReal.div_pos hε.ne' (by norm_num)) zero_lt_one
    have hε₂_add : ε₂ + ε₂ ≤ ε := by
      calc ε₂ + ε₂ ≤ ε / 2 + ε / 2 := add_le_add (min_le_left _ _) (min_le_left _ _)
        _ = ε := ENNReal.add_halves ε
    -- First piece: translation modulus of `G_s` in `L^σ(E)`.
    have hK_tend : Tendsto (fun h : E ↦
        eLpNorm (fun t : E ↦ TauCeti.besselKernel s (t + h) - TauCeti.besselKernel s t) σ volume)
        (𝓝 0) (𝓝 0) :=
      hKσ.tendsto_eLpNorm_comp_add_sub hσ_top
    obtain ⟨η₁, hη₁_pos, hη₁_le⟩ : ∃ η₁ : ℝ≥0∞, 0 < η₁ ∧ η₁ * M₁ ≤ ε₂ := by
      obtain ⟨c, hc, hlt⟩ := ENNReal.exists_nnreal_pos_mul_lt hM₁ hε₂_pos.ne'
      exact ⟨c, ENNReal.coe_pos.mpr hc, hlt.le⟩
    have hδ₁_ev := (ENNReal.tendsto_nhds_zero.mp hK_tend) η₁ hη₁_pos
    obtain ⟨δ₁, hδ₁_pos, hδ₁⟩ := Metric.eventually_nhds_iff.mp hδ₁_ev
    -- Second piece: translation modulus of `1_Ω : E → ℝ` in `L^ρ(E)`.
    have hind_mem : MemLp (Ω.indicator (fun _ : E ↦ (1 : ℝ))) ρ volume := by
      have hΩ_fin : IsFiniteMeasure (volume.restrict Ω) :=
        isFiniteMeasure_restrict.mpr hΩb.measure_lt_top.ne
      exact (memLp_indicator_iff_restrict hΩm.nullMeasurableSet).mpr (memLp_const (1 : ℝ))
    have hind_tend : Tendsto (fun h : E ↦
        eLpNorm (fun x : E ↦ Ω.indicator (fun _ : E ↦ (1 : ℝ)) (x + h) -
          Ω.indicator (fun _ : E ↦ (1 : ℝ)) x) ρ volume) (𝓝 0) (𝓝 0) :=
      hind_mem.tendsto_eLpNorm_comp_add_sub hρ_top
    set B' : ℝ≥0∞ := eLpNorm (TauCeti.besselKernel s : E → ℝ) σ' volume * M₁
    have hB'_fin : B' ≠ ⊤ := ENNReal.mul_ne_top hKσ'.eLpNorm_ne_top hM₁
    obtain ⟨η₂, hη₂_pos, hη₂_le⟩ : ∃ η₂ : ℝ≥0∞, 0 < η₂ ∧ η₂ * B' ≤ ε₂ := by
      obtain ⟨c, hc, hlt⟩ := ENNReal.exists_nnreal_pos_mul_lt hB'_fin hε₂_pos.ne'
      exact ⟨c, ENNReal.coe_pos.mpr hc, hlt.le⟩
    have hδ₂_ev := (ENNReal.tendsto_nhds_zero.mp hind_tend) η₂ hη₂_pos
    obtain ⟨δ₂, hδ₂_pos, hδ₂⟩ := Metric.eventually_nhds_iff.mp hδ₂_ev
    refine ⟨min δ₁ δ₂, lt_min hδ₁_pos hδ₂_pos, ?_⟩
    rintro _ ⟨f, hf, rfl⟩ h hh
    have hh₁ : dist h 0 < δ₁ := by simpa [dist_zero_right] using hh.trans_le (min_le_left _ _)
    have hh₂ : dist h 0 < δ₂ := by simpa [dist_zero_right] using hh.trans_le (min_le_right _ _)
    obtain ⟨g, hg_norm, hfg⟩ := hrep f hf
    set U : E → ℂ := TauCeti.besselKernel s ⋆[ContinuousLinearMap.lsmul ℝ ℝ, volume] (g : E → ℂ)
    have hU_meas : AEStronglyMeasurable U volume :=
      hKσ.aestronglyMeasurable.convolution (ContinuousLinearMap.lsmul ℝ ℝ)
        (Lp.aestronglyMeasurable g)
    have hι_ae : (ι f : E → ℂ) =ᵐ[volume] Ω.indicator U :=
      (hι_coe f).trans ((ae_eq_restrict_iff_indicator_ae_eq hΩm).mp hfg)
    have hdiff_ae : (fun x : E ↦ (ι f : E → ℂ) (x + h) - (ι f : E → ℂ) x) =ᵐ[volume]
        fun x : E ↦
          (Ω.indicator (fun _ : E ↦ (1 : ℝ)) x • (U (x + h) - U x)) +
          ((Ω.indicator (fun _ : E ↦ (1 : ℝ)) (x + h) -
            Ω.indicator (fun _ : E ↦ (1 : ℝ)) x) • U (x + h)) := by
      filter_upwards [(measurePreserving_add_right volume h).quasiMeasurePreserving.ae hι_ae,
        hι_ae] with x hx1 hx2
      rw [hx1, hx2]
      by_cases hxh : x + h ∈ Ω <;> by_cases hx : x ∈ Ω <;> simp [hxh, hx]; abel
    rw [eLpNorm_congr_ae hdiff_ae]
    refine (eLpNorm_add_le hr).trans ?_
    -- Bound term 1 by Young's inequality on `(τ_h G_s - G_s) ⋆ g`.
    have hterm1 : eLpNorm (fun x : E ↦ Ω.indicator (fun _ : E ↦ (1 : ℝ)) x • (U (x + h) - U x))
        r volume ≤ ε₂ := by
      have h1_le : eLpNorm (fun x : E ↦ Ω.indicator (fun _ : E ↦ (1 : ℝ)) x • (U (x + h) - U x))
          r volume ≤ eLpNorm (fun x : E ↦ U (x + h) - U x) r volume := by
        refine eLpNorm_mono_eNorm ?_ fun x ↦ ?_
        · exact hind_mem.aestronglyMeasurable.smul
            ((hU_meas.comp_measurePreserving (measurePreserving_add_right volume h)).sub hU_meas)
        · by_cases hx : x ∈ Ω <;> simp [hx]
      calc eLpNorm (fun x : E ↦ Ω.indicator (fun _ : E ↦ (1 : ℝ)) x • (U (x + h) - U x)) r volume
          ≤ eLpNorm (fun x : E ↦ U (x + h) - U x) r volume := h1_le
        _ = eLpNorm ((fun t : E ↦ TauCeti.besselKernel s (t + h) - TauCeti.besselKernel s t) ⋆[
              ContinuousLinearMap.lsmul ℝ ℝ, volume] (g : E → ℂ)) r volume :=
            eLpNorm_congr_ae (besselKernel_convolution_translate_sub hs hp_top g h)
        _ ≤ ‖ContinuousLinearMap.lsmul ℝ ℝ (E := ℂ)‖ₑ *
              eLpNorm (fun t : E ↦ TauCeti.besselKernel s (t + h) - TauCeti.besselKernel s t)
                σ volume *
              eLpNorm (g : E → ℂ) p volume :=
            eLpNorm_convolution_le_of_inv_add_inv_eq (ContinuousLinearMap.lsmul ℝ ℝ) hσ1 hp hσ_sum
              ((hKσ.comp_measurePreserving (measurePreserving_add_right volume h)).sub
                hKσ).aestronglyMeasurable
              (Lp.aestronglyMeasurable g)
        _ ≤ 1 * η₁ * M₁ := by
            gcongr
            · rw [← ofReal_norm]
              exact ENNReal.ofReal_le_one.mpr ContinuousLinearMap.opNorm_lsmul_le
            · exact hδ₁ hh₁
        _ ≤ ε₂ := by rwa [one_mul]
    -- Bound term 2 by Hölder `(ρ, r', r)` and Young `L^{σ'} ⋆ L^p → L^{r'}`.
    have hterm2 : eLpNorm (fun x : E ↦
        (Ω.indicator (fun _ : E ↦ (1 : ℝ)) (x + h) -
          Ω.indicator (fun _ : E ↦ (1 : ℝ)) x) • U (x + h)) r volume ≤ ε₂ := by
      have hU_r' : eLpNorm (fun x : E ↦ U (x + h)) r' volume ≤ B' := by
        change eLpNorm (U ∘ fun x : E ↦ x + h) r' volume ≤ B'
        rw [eLpNorm_comp_measurePreserving hU_meas (measurePreserving_add_right volume h)]
        calc eLpNorm U r' volume
            ≤ ‖ContinuousLinearMap.lsmul ℝ ℝ (E := ℂ)‖ₑ *
                eLpNorm (TauCeti.besselKernel s : E → ℝ) σ' volume *
                eLpNorm (g : E → ℂ) p volume :=
              eLpNorm_convolution_le_of_inv_add_inv_eq (ContinuousLinearMap.lsmul ℝ ℝ) hσ'1 hp
                hσ'_sum hKσ'.aestronglyMeasurable (Lp.aestronglyMeasurable g)
          _ ≤ 1 * eLpNorm (TauCeti.besselKernel s : E → ℝ) σ' volume * M₁ := by
              gcongr
              · rw [← ofReal_norm]
                exact ENNReal.ofReal_le_one.mpr ContinuousLinearMap.opNorm_lsmul_le
          _ = B' := by rw [one_mul]
      calc eLpNorm (fun x : E ↦
              (Ω.indicator (fun _ : E ↦ (1 : ℝ)) (x + h) -
                Ω.indicator (fun _ : E ↦ (1 : ℝ)) x) • U (x + h)) r volume
          ≤ eLpNorm (fun x : E ↦
              Ω.indicator (fun _ : E ↦ (1 : ℝ)) (x + h) -
                Ω.indicator (fun _ : E ↦ (1 : ℝ)) x) ρ volume *
            eLpNorm (fun x : E ↦ U (x + h)) r' volume :=
            eLpNorm_smul_le_mul_eLpNorm
              ((hind_mem.comp_measurePreserving (measurePreserving_add_right volume h)).sub
                hind_mem).aestronglyMeasurable
              (hU_meas.comp_measurePreserving (measurePreserving_add_right volume h))
        _ ≤ η₂ * B' := by gcongr; exact hδ₂ hh₂
        _ ≤ ε₂ := hη₂_le
    exact (add_le_add hterm1 hterm2).trans hε₂_add
  have hcomp_img : IsCompact (closure (ι '' S)) :=
    TauCeti.isCompact_closure_of_comp_add_sub_of_isBounded_of_ae_eq_zero_compl hr_top hΩb hsupp
      hB_fin hbdd htrans
  have htb : TotallyBounded S := by
    have htb_img : TotallyBounded (ι '' S) := hcomp_img.totallyBounded.subset subset_closure
    exact (totallyBounded_preimage ι.isometry.isUniformInducing htb_img).subset
      (subset_preimage_image ι S)
  exact htb.closure.isCompact_of_isClosed isClosed_closure

/-- **Triebel–Rellich compact embedding on bounded measurable domains (relative compactness form).**
Let `Ω ⊆ E` be a bounded measurable set, `1 ≤ p < ∞`, `1 ≤ r < ∞`, and `s > 0` satisfy the
subcritical Sobolev condition `finrank ℝ E * (1 / p.toReal - 1 / r.toReal) < s`. Then any family
`S ⊆ L^r(Ω; ℂ)` uniformly bounded in the quotient norm `besselPotentialDomainNorm p s Ω` has
compact closure in `L^r(Ω; ℂ)`. -/
theorem isCompact_closure_lp_of_besselPotentialDomainNorm_le
    {p r : ℝ≥0∞} [Fact (1 ≤ p)] [Fact (1 ≤ r)] (hp_top : p ≠ ⊤) (hr_top : r ≠ ⊤)
    {s : ℝ} (hs : 0 < s)
    (hsub : (Module.finrank ℝ E : ℝ) * (1 / p.toReal - 1 / r.toReal) < s)
    {Ω : Set E} (hΩm : MeasurableSet Ω) (hΩb : Bornology.IsBounded Ω)
    {M : ℝ≥0∞} (hM : M ≠ ⊤) {S : Set (Lp ℂ r (volume.restrict Ω))}
    (hS : ∀ f ∈ S, besselPotentialDomainNorm p s Ω (f : E → ℂ) ≤ M) :
    IsCompact (closure S) := by
  by_cases hpr : p ≤ r
  · exact isCompact_closure_lp_of_besselPotentialDomainNorm_le_of_le hp_top hr_top hpr hs hsub
      hΩm hΩb hM hS
  · -- When `r < p`, lift `S` into `Lp ℂ p (volume.restrict Ω)` and apply the `r = p` case, then
    -- project continuously back to `Lp ℂ r (volume.restrict Ω)` using `volume Ω < ⊤`.
    have hrp : r ≤ p := le_of_not_ge hpr
    have hΩ_fin : IsFiniteMeasure (volume.restrict Ω) :=
      isFiniteMeasure_restrict.mpr hΩb.measure_lt_top.ne
    have hmem_p : ∀ f ∈ S, MemLp (f : E → ℂ) p (volume.restrict Ω) := by
      intro f hf
      have hlt : besselPotentialDomainNorm p s Ω (f : E → ℂ) < ⊤ :=
        (hS f hf).trans_lt (lt_top_iff_ne_top.mpr hM)
      obtain ⟨U, hUf, hU_lt⟩ := besselPotentialDomainNorm_lt_top_iff.mp hlt
      obtain ⟨g, -, hU_conv⟩ :=
        exists_lp_ae_eq_convolution_besselKernel_of_besselPotentialNorm_lt_top hp_top hs hU_lt
      have hconv_mem : MemLp
          (TauCeti.besselKernel s ⋆[ContinuousLinearMap.lsmul ℝ ℝ, volume] (g : E → ℂ)) p volume :=
        (memLp_iff_eLpNorm_of_pos (zero_lt_one.trans_le Fact.out)).mpr <| calc
          eLpNorm (TauCeti.besselKernel s ⋆[ContinuousLinearMap.lsmul ℝ ℝ, volume]
              (g : E → ℂ)) p volume
            ≤ ‖ContinuousLinearMap.lsmul ℝ ℝ (E := ℂ)‖ₑ *
                eLpNorm (TauCeti.besselKernel s : E → ℝ) 1 volume *
                eLpNorm (g : E → ℂ) p volume :=
              eLpNorm_convolution_le (ContinuousLinearMap.lsmul ℝ ℝ)
                (TauCeti.integrable_besselKernel hs).aestronglyMeasurable
                (Lp.aestronglyMeasurable g) Fact.out
          _ < ⊤ := ENNReal.mul_lt_top (ENNReal.mul_lt_top eNorm_lt_top
              (by rw [TauCeti.eLpNorm_one_besselKernel hs]; exact ENNReal.one_lt_top))
              (Lp.eLpNorm_lt_top g)
      have hU_mem : MemLp U p volume := hconv_mem.ae_eq hU_conv.symm
      exact (hU_mem.restrict Ω).ae_eq hUf
    let incl : Lp ℂ p (volume.restrict Ω) → Lp ℂ r (volume.restrict Ω) :=
      fun u ↦ ((Lp.memLp u).mono_exponent hrp).toLp u
    have hincl_cont : Continuous incl := by
      refine continuous_iff_continuousAt.mpr fun u ↦ Metric.continuousAt_iff.mpr fun ε hε ↦ ?_
      set C : ℝ := ((volume.restrict Ω univ).toReal ^ (1 / r.toReal - 1 / p.toReal)) + 1
      have hC_pos : 0 < C := by positivity
      refine ⟨ε / C, div_pos hε hC_pos, fun v hv ↦ ?_⟩
      rw [dist_eq_norm, Lp.norm_def]
      have hdiff_ae : ((incl v - incl u : Lp ℂ r (volume.restrict Ω)) : E → ℂ) =ᵐ[volume.restrict Ω]
          ((v - u : Lp ℂ p (volume.restrict Ω)) : E → ℂ) := by
        filter_upwards [Lp.coeFn_sub (incl v) (incl u),
          ((Lp.memLp v).mono_exponent hrp).coeFn_toLp,
          ((Lp.memLp u).mono_exponent hrp).coeFn_toLp,
          Lp.coeFn_sub v u] with x h1 h2 h3 h4
        rw [h1, Pi.sub_apply, h2, h3, h4, Pi.sub_apply]
      rw [eLpNorm_congr_ae hdiff_ae]
      have hle := eLpNorm_le_eLpNorm_mul_rpow_measure_univ hrp (Lp.aestronglyMeasurable (v - u))
      have hr0 : r ≠ 0 := (zero_lt_one.trans_le Fact.out).ne'
      have hp0 : p ≠ 0 := (zero_lt_one.trans_le Fact.out).ne'
      have hexp_nn : 0 ≤ 1 / r.toReal - 1 / p.toReal := by
        have hr_pos : 0 < r.toReal := ENNReal.toReal_pos hr0 hr_top
        have hp_pos : 0 < p.toReal := ENNReal.toReal_pos hp0 hp_top
        have hle_real : r.toReal ≤ p.toReal := ENNReal.toReal_mono hp_top hrp
        exact sub_nonneg.mpr (one_div_le_one_div_of_le hr_pos hle_real)
      have hmeas_fin : (volume.restrict Ω univ) ^ (1 / r.toReal - 1 / p.toReal) ≠ ⊤ :=
        ENNReal.rpow_ne_top_of_nonneg hexp_nn (measure_ne_top _ _)
      have htoReal : (eLpNorm ((v - u : Lp ℂ p (volume.restrict Ω)) : E → ℂ)
            r (volume.restrict Ω)).toReal ≤
          ‖v - u‖ * (volume.restrict Ω univ).toReal ^ (1 / r.toReal - 1 / p.toReal) := by
        calc (eLpNorm ((v - u : Lp ℂ p (volume.restrict Ω)) : E → ℂ)
              r (volume.restrict Ω)).toReal
            ≤ (eLpNorm ((v - u : Lp ℂ p (volume.restrict Ω)) : E → ℂ) p (volume.restrict Ω) *
                (volume.restrict Ω univ) ^ (1 / r.toReal - 1 / p.toReal)).toReal :=
              ENNReal.toReal_mono (ENNReal.mul_ne_top (Lp.eLpNorm_ne_top (v - u)) hmeas_fin) hle
          _ = ‖v - u‖ * (volume.restrict Ω univ).toReal ^ (1 / r.toReal - 1 / p.toReal) := by
              rw [ENNReal.toReal_mul, ENNReal.toReal_rpow, ← Lp.norm_def]
      calc (eLpNorm ((v - u : Lp ℂ p (volume.restrict Ω)) : E → ℂ) r (volume.restrict Ω)).toReal
          ≤ ‖v - u‖ * C := by
            refine htoReal.trans (mul_le_mul_of_nonneg_left ?_ (norm_nonneg _))
            linarith
        _ < (ε / C) * C := mul_lt_mul_of_pos_right (by simpa [dist_eq_norm] using hv) hC_pos
        _ = ε := div_mul_cancel₀ ε hC_pos.ne'
    let S_p : Set (Lp ℂ p (volume.restrict Ω)) :=
      {u | ∃ f ∈ S, (u : E → ℂ) =ᵐ[volume.restrict Ω] f}
    have hSp_comp : IsCompact (closure S_p) := by
      refine isCompact_closure_lp_of_besselPotentialDomainNorm_le_of_le hp_top hp_top le_rfl hs
        (by simpa using hs) hΩm hΩb hM ?_
      rintro u ⟨f, hf, huf⟩
      rw [besselPotentialDomainNorm_congr_ae huf]
      exact hS f hf
    have hS_sub : S ⊆ incl '' S_p := by
      intro f hf
      let u : Lp ℂ p (volume.restrict Ω) := (hmem_p f hf).toLp f
      refine ⟨u, ⟨f, hf, (hmem_p f hf).coeFn_toLp⟩, ?_⟩
      exact Lp.ext ((MemLp.coeFn_toLp _).trans (hmem_p f hf).coeFn_toLp)
    have hcl_sub : closure S ⊆ incl '' closure S_p :=
      (closure_minimal (hS_sub.trans (image_mono subset_closure))
        (hSp_comp.image hincl_cont).isClosed)
    exact (hSp_comp.image hincl_cont).of_isClosed_subset isClosed_closure hcl_sub

/-- **Triebel–Rellich compact embedding (sequential complex form).** Any sequence in
`L^r(Ω; ℂ)` with uniformly bounded `besselPotentialDomainNorm p s Ω` admits a convergent
subsequence in `L^r(Ω; ℂ)` whenever `finrank ℝ E * (1 / p.toReal - 1 / r.toReal) < s`. -/
theorem exists_subseq_tendsto_lp_of_besselPotentialDomainNorm_le
    {p r : ℝ≥0∞} [Fact (1 ≤ p)] [Fact (1 ≤ r)] (hp_top : p ≠ ⊤) (hr_top : r ≠ ⊤)
    {s : ℝ} (hs : 0 < s)
    (hsub : (Module.finrank ℝ E : ℝ) * (1 / p.toReal - 1 / r.toReal) < s)
    {Ω : Set E} (hΩm : MeasurableSet Ω) (hΩb : Bornology.IsBounded Ω)
    {M : ℝ≥0∞} (hM : M ≠ ⊤) (u : ℕ → Lp ℂ r (volume.restrict Ω))
    (hu : ∀ n, besselPotentialDomainNorm p s Ω (u n : E → ℂ) ≤ M) :
    ∃ (u₀ : Lp ℂ r (volume.restrict Ω)) (φ : ℕ → ℕ),
      StrictMono φ ∧ Tendsto (u ∘ φ) atTop (𝓝 u₀) := by
  have hcomp : IsCompact (closure (range u)) :=
    isCompact_closure_lp_of_besselPotentialDomainNorm_le hp_top hr_top hs hsub hΩm hΩb hM
      (by rintro _ ⟨n, rfl⟩; exact hu n)
  obtain ⟨u₀, -, φ, hφ, hlim⟩ := hcomp.tendsto_subseq fun n ↦ subset_closure ⟨n, rfl⟩
  exact ⟨u₀, φ, hφ, hlim⟩

/-- **Triebel–Rellich compact embedding (sequential real-valued form).** Any sequence in
`L^r(Ω; ℝ)` whose complexifications have uniformly bounded `besselPotentialDomainNorm p s Ω`
admits a convergent subsequence in `L^r(Ω; ℝ)` whenever
`finrank ℝ E * (1 / p.toReal - 1 / r.toReal) < s`. -/
theorem exists_subseq_tendsto_lp_real_of_besselPotentialDomainNorm_le
    {p r : ℝ≥0∞} [Fact (1 ≤ p)] [Fact (1 ≤ r)] (hp_top : p ≠ ⊤) (hr_top : r ≠ ⊤)
    {s : ℝ} (hs : 0 < s)
    (hsub : (Module.finrank ℝ E : ℝ) * (1 / p.toReal - 1 / r.toReal) < s)
    {Ω : Set E} (hΩm : MeasurableSet Ω) (hΩb : Bornology.IsBounded Ω)
    {M : ℝ≥0∞} (hM : M ≠ ⊤) (u : ℕ → Lp ℝ r (volume.restrict Ω))
    (hu : ∀ n, besselPotentialDomainNorm p s Ω (fun x ↦ ((u n : E → ℝ) x : ℂ)) ≤ M) :
    ∃ (u₀ : Lp ℝ r (volume.restrict Ω)) (φ : ℕ → ℕ),
      StrictMono φ ∧ Tendsto (u ∘ φ) atTop (𝓝 u₀) := by
  let uc : ℕ → Lp ℂ r (volume.restrict Ω) := fun n ↦ Complex.ofRealCLM.compLp (u n)
  have huc : ∀ n, besselPotentialDomainNorm p s Ω (uc n : E → ℂ) ≤ M := fun n ↦ by
    rw [besselPotentialDomainNorm_congr_ae (Complex.ofRealCLM.coeFn_compLp (u n))]
    exact hu n
  obtain ⟨v₀, φ, hφ, hlim⟩ :=
    exists_subseq_tendsto_lp_of_besselPotentialDomainNorm_le hp_top hr_top hs hsub hΩm hΩb hM
      uc huc
  let u₀ : Lp ℝ r (volume.restrict Ω) := Complex.reCLM.compLp v₀
  refine ⟨u₀, φ, hφ, ?_⟩
  have hre_cont : Continuous (Complex.reCLM.compLpL r (volume.restrict Ω)) :=
    (Complex.reCLM.compLpL r (volume.restrict Ω)).continuous
  have hlim_re := (hre_cont.tendsto v₀).comp hlim
  refine hlim_re.congr fun n ↦ ?_
  change Complex.reCLM.compLp (Complex.ofRealCLM.compLp (u (φ n))) = u (φ n)
  refine Lp.ext ?_
  filter_upwards [Complex.reCLM.coeFn_compLp (Complex.ofRealCLM.compLp (u (φ n))),
    Complex.ofRealCLM.coeFn_compLp (u (φ n))] with x hx1 hx2
  simp [hx1, hx2]

example :
    IsCompact (closure ({0} : Set (Lp ℂ 2 (volume.restrict (ball (0 : ℝ) 1))))) := by
  have : Fact ((1 : ℝ≥0∞) ≤ 2) := ⟨by norm_num⟩
  refine isCompact_closure_lp_of_besselPotentialDomainNorm_le (p := 2) (r := 2) (s := 1)
    ENNReal.ofNat_ne_top ENNReal.ofNat_ne_top zero_lt_one (by simp) measurableSet_ball
    isBounded_ball ENNReal.zero_ne_top ?_
  rintro f rfl
  rw [besselPotentialDomainNorm_congr_ae (Lp.coeFn_zero ℂ 2 _),
    besselPotentialDomainNorm_fun_zero (by norm_num)]

end TriebelCompactEmbedding

end PaperLib.TemperedDistribution

