/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The PaperLib contributors
-/
module

public import PaperLib.Analysis.HarmonicAnalysis.ConvMaximal.Basic
public import Mathlib.Analysis.InnerProductSpace.PiL2
public import Mathlib.MeasureTheory.Measure.Haar.InnerProductSpace
public import Mathlib.Topology.EMetricSpace.BoundedVariation
public import TauCeti.Analysis.BoundedVariation.Space

import Mathlib.Analysis.InnerProductSpace.Projection.Reflection
import Mathlib.MeasureTheory.Group.Integral
import Mathlib.MeasureTheory.Group.LIntegral
import Mathlib.MeasureTheory.Integral.Bochner.Set
import Mathlib.MeasureTheory.Integral.Layercake
import Mathlib.MeasureTheory.Integral.Prod
import Mathlib.MeasureTheory.Measure.Haar.Unique
import TauCeti.MeasureTheory.Integral.LayerCake
import TauCeti.MeasureTheory.Measure.Haar.NormedSpace

/-!
# Layer-Cake Domination, Radial Monotonicity, and Variation Conjectures

This module establishes three structural pillars for convolution-type maximal operators associated
to nonnegative radially decreasing integrable kernels $\varphi$:

1. **Layer-cake domination**: for any nonnegative radially decreasing kernel $\varphi \in L^1(\mu)$
   with $\int \varphi\,\mathrm{d}\mu = 1$,
   $$M_\varphi f(x) \le M f(x) \qquad\text{and}\qquad
     M_\varphi^{\mathrm{s}} g(x) \le M^{\mathrm{s}} g(x)$$
   for every $x \in E$ (for any $f$, and for any bounded a.e. strongly measurable $g$).
2. **Preservation of radial decreasing monotonicity**: on a finite-dimensional real inner product
   space, for any $R, r \ge 0$ and $\|x\| \le \|x'\|$,
   $$\mu(B(x', R) \cap B(0, r)) \le \mu(B(x, R) \cap B(0, r)),$$
   proved by orthogonal reflection across the bisector hyperplane of $x$ and $x'$. Combining this
   with the two-function layer-cake representation
   (`TauCeti.lintegral_mul_eq_lintegral_lintegral_measure_inter`) shows that $M_\varphi$ preserves
   the class of nonnegative radially decreasing functions (and in particular
   $M \mathbf{1}_{B(0, r)}$ is radially decreasing).
3. **Canonical open variation conjectures** (defined as `Prop` predicates under standard Lean
   axioms, with zero `megatheorem` or `axiom`):
   * `PaperLib.MeasureTheory.ConvMaximalVariationConjecture1D`:
     $\mathrm{Var}(M_\varphi f) \le \mathrm{Var}(f)$ for all $f : \mathbb{R} \to \mathbb{R}$ of
     bounded variation and all normalized nonnegative radially decreasing kernels
     $\varphi \in L^1(\mathbb{R})$.
   * `PaperLib.MeasureTheory.ConvMaximalVariationConjecture d`: existence of a dimensional
     constant $C_d > 0$ such that $|D(M_\varphi f)|(\mathbb{R}^d) \le C_d |Df|(\mathbb{R}^d)$ for
     all $f \in \mathrm{BV}(\mathbb{R}^d)$ and all normalized nonnegative radially decreasing
     kernels $\varphi \in L^1(\mathbb{R}^d)$.
   Unconditional constant-function witnesses and `convMaximal_const` are included.

## Main declarations

* `PaperLib.MeasureTheory.IsRadiallyDecreasing.measurable`: Borel measurability of radially
  decreasing functions on finite-dimensional real normed spaces.
* `PaperLib.MeasureTheory.eConvMaximal_le_maximalFunction`,
  `PaperLib.MeasureTheory.convMaximal_le_maximalFunction_toReal`:
  pointwise layer-cake domination of `eConvMaximal` / `convMaximal` by `TauCeti.maximalFunction`.
* `PaperLib.MeasureTheory.eSignedConvMaximal_le_eSignedMaximal`,
  `PaperLib.MeasureTheory.signedConvMaximal_le_signedMaximal`:
  pointwise layer-cake domination of signed convolution maximal operators by `eSignedMaximal` /
  `signedMaximal`.
* `PaperLib.MeasureTheory.measure_ball_inter_ball_anti`: monotonicity of ball-intersection volume
  `μ (ball x' R ∩ ball 0 r) ≤ μ (ball x R ∩ ball 0 r)` for `‖x‖ ≤ ‖x'‖`.
* `PaperLib.MeasureTheory.isRadiallyDecreasing_eConvMaximal`,
  `PaperLib.MeasureTheory.isRadiallyDecreasing_convMaximal`,
  `PaperLib.MeasureTheory.isRadiallyDecreasing_maximalFunction_indicator_ball`:
  preservation of radial decreasing monotonicity under `eConvMaximal`, `convMaximal`, and
  `TauCeti.maximalFunction` on balls.
* `PaperLib.MeasureTheory.eConvMaximal_const`, `PaperLib.MeasureTheory.convMaximal_const`: exact
  evaluation of `eConvMaximal` and `convMaximal` on constant functions.
* `PaperLib.MeasureTheory.ConvMaximalVariationConjecture1D`,
  `PaperLib.MeasureTheory.ConvMaximalVariationConjecture`: canonical open variation conjectures,
  with `_def` lemmas and unconditional constant-function witnesses.

## References

* Emanuel Carneiro, Julian Weigt, *On the variation and asymptotics of maximal functions*,
  arXiv:2610.18544 (2026) (source licensed under CC BY 4.0).
-/

public section

open Filter MeasureTheory Metric Module Set Topology
open scoped ENNReal NNReal RealInnerProductSpace

namespace PaperLib.MeasureTheory

/-! ### Superlevel sets of radially decreasing functions -/

section RadiallyDecreasingSuperlevel

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  [MeasurableSpace E] [BorelSpace E] {μ : Measure E} [μ.IsAddHaarMeasure]

/-- Every finite-measure strict superlevel set `{z | s < ψ z}` of a radially decreasing function
`ψ` is either null or almost everywhere equal to a positive-radius centered open ball `ball 0 r`. -/
private lemma superlevel_ae_eq_empty_or_ball {ψ : E → ℝ} (hψ : IsRadiallyDecreasing ψ)
    {s : ℝ} (hfin : μ {z : E | s < ψ z} ≠ ⊤) :
    μ {z : E | s < ψ z} = 0 ∨ ∃ r > 0, {z : E | s < ψ z} =ᵐ[μ] ball (0 : E) r := by
  have hψ' : ∀ ⦃x y : E⦄, ‖x‖ ≤ ‖y‖ → ψ y ≤ ψ x := (isRadiallyDecreasing_def ψ).mp hψ
  by_cases hempty : {z : E | s < ψ z} = ∅
  · exact Or.inl (by simp [hempty])
  have hne : {z : E | s < ψ z}.Nonempty := Set.ne_empty_iff_nonempty.mp hempty
  rcases subsingleton_or_nontrivial E with _ | _
  · right
    refine ⟨1, one_pos, ?_⟩
    obtain ⟨z₀, hz₀⟩ := hne
    have hmem : s < ψ 0 := Subsingleton.elim z₀ 0 ▸ hz₀
    exact .of_forall fun z ↦ by simp [Subsingleton.elim z 0, hmem]
  · let S : Set E := {z : E | s < ψ z}
    have hbdd : BddAbove (norm '' S) := by
      by_contra hunbdd
      rw [not_bddAbove_iff] at hunbdd
      have hsub_all : ∀ R : ℝ, ball (0 : E) R ⊆ S := by
        intro R
        obtain ⟨_, ⟨z, hz, rfl⟩, hRz⟩ := hunbdd R
        intro w hw
        rw [mem_ball_zero_iff] at hw
        exact lt_of_lt_of_le (show s < ψ z from hz) (hψ' (hw.le.trans hRz.le))
      have huniv : S = univ := eq_univ_of_forall fun w ↦
        hsub_all (‖w‖ + 1) (by rw [mem_ball_zero_iff]; linarith)
      have htop : μ S = ⊤ := by
        rw [huniv]
        exact measure_univ_of_isAddLeftInvariant μ
      exact hfin htop
    set R : ℝ := sSup (norm '' S)
    have hS_ne : (norm '' S).Nonempty := hne.image norm
    have hR_nonneg : 0 ≤ R := by
      obtain ⟨z₀, hz₀⟩ := hne
      exact (norm_nonneg z₀).trans (le_csSup hbdd ⟨z₀, hz₀, rfl⟩)
    have hball_sub : ball (0 : E) R ⊆ S := by
      intro w hw
      rw [mem_ball_zero_iff] at hw
      obtain ⟨_, ⟨z, hz, rfl⟩, hwz⟩ := exists_lt_of_lt_csSup hS_ne hw
      exact lt_of_lt_of_le (show s < ψ z from hz) (hψ' hwz.le)
    have hsub_closed : S ⊆ closedBall (0 : E) R := by
      intro w hw
      rw [mem_closedBall_zero_iff]
      exact le_csSup hbdd ⟨w, hw, rfl⟩
    rcases eq_or_lt_of_le hR_nonneg with hR0 | hRpos
    · left
      refine measure_mono_null hsub_closed ?_
      rw [← hR0, closedBall_zero]
      exact measure_singleton 0
    · right
      refine ⟨R, hRpos, ?_⟩
      have hdiff_zero : μ (closedBall (0 : E) R \ ball (0 : E) R) = 0 := by
        rw [closedBall_sdiff_ball]
        exact μ.addHaar_sphere 0 R
      refine ae_eq_set.mpr ⟨?_, ?_⟩
      · refine measure_mono_null (fun z hz ↦ ?_) hdiff_zero
        exact ⟨hsub_closed hz.1, hz.2⟩
      · refine measure_mono_null (fun z hz ↦ ?_) hdiff_zero
        exact absurd (hball_sub hz.1) hz.2

omit [NormedSpace ℝ E] [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E] in
/-- Every strict superlevel set `{z | s < ψ z}` of a radially decreasing function `ψ` is either
empty, `univ`, an open centered ball `ball 0 R`, or a closed centered ball `closedBall 0 R`. -/
private lemma superlevel_eq_ball_or_closedBall_or_univ {ψ : E → ℝ} (hψ : IsRadiallyDecreasing ψ)
    (s : ℝ) :
    {z : E | s < ψ z} = ∅ ∨ {z : E | s < ψ z} = univ ∨
      ∃ R ≥ 0, {z : E | s < ψ z} = ball (0 : E) R ∨ {z : E | s < ψ z} = closedBall (0 : E) R := by
  have hψ' : ∀ ⦃x y : E⦄, ‖x‖ ≤ ‖y‖ → ψ y ≤ ψ x := (isRadiallyDecreasing_def ψ).mp hψ
  let S : Set E := {z : E | s < ψ z}
  by_cases hempty : S = ∅
  · exact Or.inl hempty
  have hne : S.Nonempty := Set.ne_empty_iff_nonempty.mp hempty
  by_cases hbdd : BddAbove (norm '' S)
  · right; right
    set R : ℝ := sSup (norm '' S)
    have hS_ne : (norm '' S).Nonempty := hne.image norm
    have hR_nonneg : 0 ≤ R := by
      obtain ⟨z₀, hz₀⟩ := hne
      exact (norm_nonneg z₀).trans (le_csSup hbdd ⟨z₀, hz₀, rfl⟩)
    have hball_sub : ball (0 : E) R ⊆ S := by
      intro w hw
      rw [mem_ball_zero_iff] at hw
      obtain ⟨_, ⟨z, hz, rfl⟩, hwz⟩ := exists_lt_of_lt_csSup hS_ne hw
      exact lt_of_lt_of_le (show s < ψ z from hz) (hψ' hwz.le)
    have hsub_closed : S ⊆ closedBall (0 : E) R := fun w hw ↦ by
      rw [mem_closedBall_zero_iff]; exact le_csSup hbdd ⟨w, hw, rfl⟩
    refine ⟨R, hR_nonneg, ?_⟩
    by_cases hsph : ∃ w ∈ sphere (0 : E) R, w ∈ S
    · right
      obtain ⟨w₀, hw₀_sph, hw₀_S⟩ := hsph
      refine Subset.antisymm hsub_closed fun w hw ↦ ?_
      rw [mem_closedBall_zero_iff] at hw
      rw [mem_sphere_zero_iff_norm] at hw₀_sph
      exact lt_of_lt_of_le (show s < ψ w₀ from hw₀_S) (hψ' (hw.trans_eq hw₀_sph.symm))
    · left
      push Not at hsph
      refine Subset.antisymm (fun w hw ↦ ?_) hball_sub
      have hle : ‖w‖ ≤ R := mem_closedBall_zero_iff.mp (hsub_closed hw)
      rw [mem_ball_zero_iff]
      exact lt_of_le_of_ne hle fun heq ↦ hsph w (mem_sphere_zero_iff_norm.mpr heq) hw
  · right; left
    rw [not_bddAbove_iff] at hbdd
    exact eq_univ_of_forall fun w ↦ by
      obtain ⟨_, ⟨z, hz, rfl⟩, hwz⟩ := hbdd ‖w‖
      exact lt_of_lt_of_le (show s < ψ z from hz) (hψ' hwz.le)

omit [NormedSpace ℝ E] [FiniteDimensional ℝ E] in
/-- Every radially decreasing function on a normed space with Borel `σ`-algebra is Borel
measurable. -/
theorem IsRadiallyDecreasing.measurable {ψ : E → ℝ} (hψ : IsRadiallyDecreasing ψ) :
    Measurable ψ := by
  refine measurable_of_Ioi fun s ↦ ?_
  change MeasurableSet {z : E | s < ψ z}
  rcases superlevel_eq_ball_or_closedBall_or_univ hψ s with h | h | ⟨R, _, h | h⟩
  · rw [h]; exact MeasurableSet.empty
  · rw [h]; exact MeasurableSet.univ
  · rw [h]; exact measurableSet_ball
  · rw [h]; exact measurableSet_closedBall

end RadiallyDecreasingSuperlevel

/-! ### Layer-cake domination by the Hardy–Littlewood maximal operator -/

section LayerCakeDomination

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  [MeasurableSpace E] [BorelSpace E] {μ : Measure E} [μ.IsAddHaarMeasure]

/-- **Layer-cake domination for unsigned convolution maximal operators.**
If `φ : E → ℝ` is nonnegative, radially decreasing, integrable, and satisfies `∫ φ ∂μ = 1`, then
`eConvMaximal μ φ f x ≤ TauCeti.maximalFunction μ f x` for every `f : E → ℝ` and `x : E`. -/
theorem eConvMaximal_le_maximalFunction {φ : E → ℝ} (hφ_nn : ∀ y, 0 ≤ φ y)
    (hφ_rd : IsRadiallyDecreasing φ) (hφ_int : Integrable φ μ) (hφ_one : ∫ y, φ y ∂μ = 1)
    (f : E → ℝ) (x : E) :
    eConvMaximal μ φ f x ≤ TauCeti.maximalFunction μ f x := by
  refine eConvMaximal_le fun t ht ↦ ?_
  set ψ : E → ℝ := convDilate φ t
  have hψ_nn : ∀ z, 0 ≤ ψ z := fun z ↦ convDilate_nonneg hφ_nn ht z
  have hψ_rd : IsRadiallyDecreasing ψ := hφ_rd.convDilate ht
  have hψ_meas : Measurable ψ := hψ_rd.measurable
  have hψ_int : Integrable ψ μ := integrable_convDilate hφ_int ht
  have hψ_one : ∫ z, ψ z ∂μ = 1 := by
    rw [integral_convDilate μ φ ht, hφ_one]
  -- Swap integrals via measurable minorants of `y ↦ ‖f y‖ₑ * ofReal (ψ (x - y))`,
  -- avoiding any measurability assumption on `f`.
  have hpoint (y : E) :
      ENNReal.ofReal (ψ (x - y)) =
        ∫⁻ s in Ioi (0 : ℝ), {z : E | s < ψ (x - z)}.indicator (1 : E → ℝ≥0∞) y := by
    have hIoo : (fun s : ℝ ↦ {z : E | s < ψ (x - z)}.indicator (1 : E → ℝ≥0∞) y) =
        (Iio (ψ (x - y))).indicator (fun _ ↦ (1 : ℝ≥0∞)) := by
      ext s
      by_cases hs : s < ψ (x - y)
      · rw [indicator_of_mem (show y ∈ {z | s < ψ (x - z)} from hs),
          indicator_of_mem (show s ∈ Iio (ψ (x - y)) from hs), Pi.one_apply]
      · rw [indicator_of_notMem (show y ∉ {z | s < ψ (x - z)} from hs),
          indicator_of_notMem (show s ∉ Iio (ψ (x - y)) from hs)]
    rw [hIoo, setLIntegral_indicator measurableSet_Iio, setLIntegral_one,
      Iio_inter_Ioi, Real.volume_Ioo, sub_zero]
  have hpair_meas : Measurable (fun p : E × ℝ ↦
      {z : E | p.2 < ψ (x - z)}.indicator (1 : E → ℝ≥0∞) p.1) := by
    have hset : MeasurableSet {p : E × ℝ | p.2 < ψ (x - p.1)} :=
      measurableSet_lt measurable_snd (hψ_meas.comp (measurable_const.sub measurable_fst))
    have hEq : (fun p : E × ℝ ↦ {z : E | p.2 < ψ (x - z)}.indicator (1 : E → ℝ≥0∞) p.1) =
        {p : E × ℝ | p.2 < ψ (x - p.1)}.indicator 1 := by
      ext ⟨y, s⟩
      by_cases h : s < ψ (x - y)
      · rw [indicator_of_mem (show y ∈ {z | s < ψ (x - z)} from h),
          indicator_of_mem (show (y, s) ∈ {p : E × ℝ | p.2 < ψ (x - p.1)} from h),
          Pi.one_apply, Pi.one_apply]
      · rw [indicator_of_notMem (show y ∉ {z | s < ψ (x - z)} from h),
          indicator_of_notMem (show (y, s) ∉ {p : E × ℝ | p.2 < ψ (x - p.1)} from h)]
    rw [hEq]
    exact measurable_const.indicator hset
  have hswap : ∫⁻ y, ‖f y‖ₑ * ENNReal.ofReal (ψ (x - y)) ∂μ ≤
      ∫⁻ s in Ioi (0 : ℝ), ∫⁻ y in {z : E | s < ψ (x - z)}, ‖f y‖ₑ ∂μ := by
    rw [← iSup_lintegral_measurable_le_eq_lintegral]
    refine iSup_le fun h ↦ iSup_le fun hh_meas ↦ iSup_le fun hh ↦ ?_
    let g : E → ℝ≥0∞ := fun y ↦
      if ENNReal.ofReal (ψ (x - y)) = 0 then 0 else h y / ENNReal.ofReal (ψ (x - y))
    have hψx_meas : Measurable (fun y : E ↦ ENNReal.ofReal (ψ (x - y))) :=
      (hψ_meas.comp (measurable_const.sub measurable_id)).ennreal_ofReal
    have hg_meas : Measurable g :=
      Measurable.ite (measurableSet_eq_fun hψx_meas measurable_const) measurable_const
        (hh_meas.div hψx_meas)
    have hg_le_f (y : E) : g y ≤ ‖f y‖ₑ := by
      dsimp only [g]
      split_ifs with h0
      · exact zero_le
      · exact ENNReal.div_le_of_le_mul (hh y)
    have hh_le_mul (y : E) : h y ≤ g y * ENNReal.ofReal (ψ (x - y)) := by
      dsimp only [g]
      split_ifs with h0
      · have hy0 : h y ≤ 0 := by simpa [h0] using hh y
        simpa [h0] using hy0
      · rw [ENNReal.div_mul_cancel h0 ENNReal.ofReal_ne_top]
    let F : E → ℝ → ℝ≥0∞ := fun y s ↦ g y * {z : E | s < ψ (x - z)}.indicator (1 : E → ℝ≥0∞) y
    have hF_meas : Measurable (Function.uncurry F) :=
      (hg_meas.comp measurable_fst).mul hpair_meas
    calc ∫⁻ y, h y ∂μ ≤ ∫⁻ y, g y * ENNReal.ofReal (ψ (x - y)) ∂μ := lintegral_mono hh_le_mul
      _ = ∫⁻ y, (∫⁻ s in Ioi (0 : ℝ), F y s) ∂μ := by
          refine lintegral_congr fun y ↦ ?_
          rw [hpoint y]
          exact (lintegral_const_mul (g y)
            (hpair_meas.comp (measurable_const.prodMk measurable_id))).symm
      _ = ∫⁻ s in Ioi (0 : ℝ), (∫⁻ y, F y s ∂μ) :=
          lintegral_lintegral_swap
            (μ := μ) (ν := volume.restrict (Ioi (0 : ℝ))) hF_meas.aemeasurable
      _ ≤ ∫⁻ s in Ioi (0 : ℝ), ∫⁻ y in {z : E | s < ψ (x - z)}, ‖f y‖ₑ ∂μ := by
          refine setLIntegral_mono' measurableSet_Ioi fun s _ ↦ ?_
          have hmeas_s : MeasurableSet {z : E | s < ψ (x - z)} :=
            measurableSet_lt measurable_const (hψ_meas.comp (measurable_const.sub measurable_id))
          rw [← lintegral_indicator hmeas_s]
          refine lintegral_mono fun y ↦ ?_
          dsimp only [F]
          by_cases hy : y ∈ {z : E | s < ψ (x - z)}
          · rw [indicator_of_mem hy, indicator_of_mem hy, Pi.one_apply, mul_one]
            exact hg_le_f y
          · rw [indicator_of_notMem hy, indicator_of_notMem hy, mul_zero]
  have hsub_mp : MeasurePreserving (fun z : E ↦ x - z) μ μ := by
    have hEq : (fun z : E ↦ x - z) = (fun z ↦ x + z) ∘ (fun z ↦ -z) := by
      ext z; simp [sub_eq_add_neg]
    rw [hEq]
    exact (measurePreserving_add_left μ x).comp (Measure.measurePreserving_neg μ)
  have hlevel (s : ℝ) (hs : 0 < s) :
      ∫⁻ y in {z : E | s < ψ (x - z)}, ‖f y‖ₑ ∂μ ≤
        μ {z : E | s < ψ z} * TauCeti.maximalFunction μ f x := by
    have hshift_set : {z : E | s < ψ (x - z)} = (fun z ↦ x - z) ⁻¹' {w : E | s < ψ w} := rfl
    have hfin_s : μ {w : E | s < ψ w} ≠ ⊤ := by
      have hle := mul_meas_ge_le_lintegral₀ (μ := μ)
        (hψ_meas.ennreal_ofReal.aemeasurable (μ := μ)) (ENNReal.ofReal s)
      have hsub : {w : E | s < ψ w} ⊆ {w : E | ENNReal.ofReal s ≤ ENNReal.ofReal (ψ w)} :=
        fun w hw ↦ ENNReal.ofReal_le_ofReal (le_of_lt hw)
      have hmul_le : ENNReal.ofReal s * μ {w : E | s < ψ w} ≤ ∫⁻ w, ENNReal.ofReal (ψ w) ∂μ :=
        (mul_le_mul_right (measure_mono hsub) _).trans hle
      have hint_ne : ∫⁻ w, ENNReal.ofReal (ψ w) ∂μ ≠ ⊤ := by
        rw [← ofReal_integral_eq_lintegral_ofReal hψ_int (.of_forall hψ_nn)]
        exact ENNReal.ofReal_ne_top
      intro htop
      rw [htop, ENNReal.mul_top (ENNReal.ofReal_pos.mpr hs).ne'] at hmul_le
      exact hint_ne (top_le_iff.mp hmul_le)
    rcases superlevel_ae_eq_empty_or_ball hψ_rd hfin_s with hzero | ⟨r, hr, hae⟩
    · have hzero' : μ {z : E | s < ψ (x - z)} = 0 := by
        rw [hshift_set, hsub_mp.measure_preimage
          (measurableSet_lt measurable_const hψ_meas).nullMeasurableSet]
        exact hzero
      rw [Measure.restrict_eq_zero.mpr hzero', lintegral_zero_measure]
      exact zero_le
    · have hae' : {z : E | s < ψ (x - z)} =ᵐ[μ] ball x r := by
        have hball_pre : ball x r = (fun z ↦ x - z) ⁻¹' ball (0 : E) r := by
          ext z
          simp [mem_ball, dist_eq_norm, norm_sub_rev]
        rw [hshift_set, hball_pre]
        exact hsub_mp.quasiMeasurePreserving.preimage_ae_eq hae
      rw [Measure.restrict_congr_set hae', measure_congr hae, ← μ.addHaar_ball_center x]
      exact TauCeti.setLIntegral_ball_le_measure_mul_maximalFunction measure_ball_lt_top.ne
  have hlayer_one : ∫⁻ s in Ioi (0 : ℝ), μ {z : E | s < ψ z} = 1 := by
    rw [← lintegral_eq_lintegral_meas_lt μ (.of_forall hψ_nn) hψ_meas.aemeasurable,
      ← ofReal_integral_eq_lintegral_ofReal hψ_int (.of_forall hψ_nn), hψ_one, ENNReal.ofReal_one]
  calc ∫⁻ y, ‖f y‖ₑ * ENNReal.ofReal (ψ (x - y)) ∂μ
      ≤ ∫⁻ s in Ioi (0 : ℝ), ∫⁻ y in {z : E | s < ψ (x - z)}, ‖f y‖ₑ ∂μ := hswap
    _ ≤ ∫⁻ s in Ioi (0 : ℝ), μ {z : E | s < ψ z} * TauCeti.maximalFunction μ f x :=
        setLIntegral_mono' measurableSet_Ioi fun s hs ↦ hlevel s hs
    _ = (∫⁻ s in Ioi (0 : ℝ), μ {z : E | s < ψ z}) * TauCeti.maximalFunction μ f x :=
        lintegral_mul_const _ (Antitone.measurable fun _ _ h ↦
          measure_mono fun _ hz ↦ h.trans_lt hz)
    _ = TauCeti.maximalFunction μ f x := by rw [hlayer_one, one_mul]

/-- Real-valued layer-cake domination: when `TauCeti.maximalFunction μ f x ≠ ⊤`,
`convMaximal μ φ f x ≤ (TauCeti.maximalFunction μ f x).toReal`. -/
theorem convMaximal_le_maximalFunction_toReal {φ : E → ℝ} (hφ_nn : ∀ y, 0 ≤ φ y)
    (hφ_rd : IsRadiallyDecreasing φ) (hφ_int : Integrable φ μ) (hφ_one : ∫ y, φ y ∂μ = 1)
    {f : E → ℝ} {x : E} (hfin : TauCeti.maximalFunction μ f x ≠ ⊤) :
    convMaximal μ φ f x ≤ (TauCeti.maximalFunction μ f x).toReal := by
  rw [convMaximal_def]
  exact ENNReal.toReal_mono hfin (eConvMaximal_le_maximalFunction hφ_nn hφ_rd hφ_int hφ_one f x)

/-- **Layer-cake domination for signed convolution maximal operators.**
If `φ : E → ℝ` is nonnegative, radially decreasing, integrable, and satisfies `∫ φ ∂μ = 1`, and
`g : E → ℝ` is bounded and a.e. strongly measurable, then
`eSignedConvMaximal μ φ g x ≤ eSignedMaximal μ g x`. -/
theorem eSignedConvMaximal_le_eSignedMaximal {φ : E → ℝ} (hφ_nn : ∀ y, 0 ≤ φ y)
    (hφ_rd : IsRadiallyDecreasing φ) (hφ_int : Integrable φ μ) (hφ_one : ∫ y, φ y ∂μ = 1)
    {g : E → ℝ} (hg_meas : AEStronglyMeasurable g μ) {C : ℝ} (hC : 0 ≤ C)
    (hg_bdd : ∀ᵐ y ∂μ, ‖g y‖ ≤ C) (x : E) :
    eSignedConvMaximal μ φ g x ≤ eSignedMaximal μ g x := by
  have hM_fin : eSignedMaximal μ g x ≠ ⊥ ∧ eSignedMaximal μ g x ≠ ⊤ := by
    refine ⟨?_, ?_⟩
    · intro hbot
      have h1 := setAverage_le_eSignedMaximal (μ := μ) (g := g) (x := x) one_pos
      rw [hbot] at h1
      exact EReal.coe_ne_bot _ (le_bot_iff.mp h1)
    · have hle : eSignedMaximal μ g x ≤ (C : EReal) := by
        refine eSignedMaximal_le fun r hr ↦ ?_
        rw [EReal.coe_le_coe_iff]
        have hint : IntegrableOn g (ball x r) μ := by
          refine (integrableOn_const (hs := measure_ball_lt_top.ne) (C := C)).mono'
            hg_meas.restrict ?_
          exact ae_restrict_of_ae hg_bdd
        have hpos : 0 < μ.real (ball x r) :=
          ENNReal.toReal_pos (measure_ball_pos μ x hr).ne' measure_ball_lt_top.ne
        rw [setAverage_eq, smul_eq_mul, inv_mul_le_iff₀ hpos]
        calc ∫ y in ball x r, g y ∂μ
            ≤ ∫ _ in ball x r, C ∂μ := by
              refine setIntegral_mono_ae_restrict hint
                (integrableOn_const (hs := measure_ball_lt_top.ne)) ?_
              filter_upwards [ae_restrict_of_ae hg_bdd] with y hy
              exact (le_abs_self _).trans hy
          _ = μ.real (ball x r) * C := by simp [smul_eq_mul]
      exact ne_top_of_le_ne_top (EReal.coe_ne_top C) hle
  set M : ℝ := (eSignedMaximal μ g x).toReal
  have hM_coe : (M : EReal) = eSignedMaximal μ g x := EReal.coe_toReal hM_fin.2 hM_fin.1
  have hM_ge (r : ℝ) (hr : 0 < r) : (⨍ y in ball x r, g y ∂μ) ≤ M := by
    rw [← EReal.coe_le_coe_iff, hM_coe]
    exact setAverage_le_eSignedMaximal hr
  have hMC : 0 ≤ M + C := by
    have h1 := hM_ge 1 one_pos
    have hge_negC : -C ≤ ⨍ y in ball x 1, g y ∂μ := by
      have hint : IntegrableOn g (ball x 1) μ := by
        refine (integrableOn_const (hs := measure_ball_lt_top.ne) (C := C)).mono'
          hg_meas.restrict ?_
        exact ae_restrict_of_ae hg_bdd
      have hpos : 0 < μ.real (ball x 1) :=
        ENNReal.toReal_pos (measure_ball_pos μ x one_pos).ne' measure_ball_lt_top.ne
      rw [setAverage_eq, smul_eq_mul, le_inv_mul_iff₀ hpos]
      calc μ.real (ball x 1) * (-C) = ∫ _ in ball x 1, (-C) ∂μ := by
            simp [smul_eq_mul]
        _ ≤ ∫ y in ball x 1, g y ∂μ := by
            refine setIntegral_mono_ae_restrict
              (integrableOn_const (hs := measure_ball_lt_top.ne)) hint ?_
            filter_upwards [ae_restrict_of_ae hg_bdd] with y hy
            linarith [neg_abs_le (g y), show |g y| ≤ C from hy]
    linarith
  rw [← hM_coe]
  refine eSignedConvMaximal_le fun t ht ↦ ?_
  rw [EReal.coe_le_coe_iff]
  set ψ : E → ℝ := convDilate φ t
  have hψ_nn : ∀ z, 0 ≤ ψ z := fun z ↦ convDilate_nonneg hφ_nn ht z
  have hψ_int : Integrable ψ μ := integrable_convDilate hφ_int ht
  have hψ_one : ∫ z, ψ z ∂μ = 1 := by rw [integral_convDilate μ φ ht, hφ_one]
  have hψ_shift_int : Integrable (fun y ↦ ψ (x - y)) μ := hψ_int.comp_sub_left x
  have hψ_shift_one : ∫ y, ψ (x - y) ∂μ = 1 := by
    rw [integral_sub_left_eq_self ψ μ x, hψ_one]
  let h : E → ℝ := fun y ↦ g y + C
  have hh_nn : ∀ᵐ y ∂μ, 0 ≤ h y := by
    filter_upwards [hg_bdd] with y hy
    dsimp only [h]
    linarith [neg_abs_le (g y), show |g y| ≤ C from hy]
  have hh_meas : AEStronglyMeasurable h μ := hg_meas.add aestronglyMeasurable_const
  have hh_bdd : ∀ᵐ y ∂μ, ‖h y‖ ≤ C + C := by
    filter_upwards [hg_bdd] with y hy
    dsimp only [h]
    exact (norm_add_le (g y) C).trans (add_le_add hy (by simp [Real.norm_of_nonneg hC]))
  have hg_int : Integrable (fun y ↦ g y * ψ (x - y)) μ := by
    refine (hψ_shift_int.const_mul C).mono' (hg_meas.mul hψ_shift_int.aestronglyMeasurable) ?_
    filter_upwards [hg_bdd] with y hy
    rw [norm_mul, Real.norm_of_nonneg (hψ_nn _)]
    exact mul_le_mul_of_nonneg_right hy (hψ_nn _)
  have hh_int : Integrable (fun y ↦ h y * ψ (x - y)) μ := by
    refine (hψ_shift_int.const_mul (C + C)).mono' (hh_meas.mul hψ_shift_int.aestronglyMeasurable) ?_
    filter_upwards [hh_bdd] with y hy
    rw [norm_mul, Real.norm_of_nonneg (hψ_nn _)]
    exact mul_le_mul_of_nonneg_right hy (hψ_nn _)
  have hM_h : TauCeti.maximalFunction μ h x ≤ ENNReal.ofReal (M + C) := by
    refine TauCeti.maximalFunction_le fun r hr ↦ ?_
    have hball_pos : 0 < μ (ball x r) := measure_ball_pos μ x hr
    have hball_fin : μ (ball x r) ≠ ⊤ := measure_ball_lt_top.ne
    have hball_real_pos : 0 < μ.real (ball x r) := ENNReal.toReal_pos hball_pos.ne' hball_fin
    have hh_int_ball : IntegrableOn h (ball x r) μ := by
      refine (integrableOn_const (hs := hball_fin) (C := C + C)).mono' hh_meas.restrict ?_
      exact ae_restrict_of_ae hh_bdd
    have hg_int_ball : IntegrableOn g (ball x r) μ := by
      refine (integrableOn_const (hs := hball_fin) (C := C)).mono' hg_meas.restrict ?_
      exact ae_restrict_of_ae hg_bdd
    have hlint_eq : ∫⁻ y in ball x r, ‖h y‖ₑ ∂μ = ENNReal.ofReal (∫ y in ball x r, h y ∂μ) := by
      rw [ofReal_integral_eq_lintegral_ofReal hh_int_ball (ae_restrict_of_ae hh_nn)]
      refine lintegral_congr_ae ?_
      filter_upwards [ae_restrict_of_ae hh_nn] with y hy
      exact Real.eNorm_eq_ofReal hy
    have havg_h : (⨍ y in ball x r, h y ∂μ) = (⨍ y in ball x r, g y ∂μ) + C := by
      simp only [setAverage_eq, smul_eq_mul, h]
      rw [integral_add hg_int_ball (integrableOn_const (hs := hball_fin)),
        setIntegral_const, smul_eq_mul, mul_add, inv_mul_cancel_left₀ hball_real_pos.ne']
    rw [setLAverage_eq, hlint_eq, ENNReal.div_le_iff_le_mul (.inl hball_pos.ne') (.inl hball_fin),
      ← ENNReal.ofReal_toReal hball_fin, ← ENNReal.ofReal_mul hMC, ← measureReal_def]
    refine ENNReal.ofReal_le_ofReal ?_
    have hle_avg : (⨍ y in ball x r, h y ∂μ) ≤ M + C := by
      rw [havg_h]; linarith [hM_ge r hr]
    rw [setAverage_eq, smul_eq_mul, inv_mul_le_iff₀ hball_real_pos] at hle_avg
    linarith
  have he_le : ∫⁻ y, ‖h y‖ₑ * ENNReal.ofReal (ψ (x - y)) ∂μ ≤ ENNReal.ofReal (M + C) :=
    (lintegral_mul_convDilate_le_eConvMaximal ht).trans
      ((eConvMaximal_le_maximalFunction hφ_nn hφ_rd hφ_int hφ_one h x).trans hM_h)
  have hofReal_h : ENNReal.ofReal (∫ y, h y * ψ (x - y) ∂μ) =
      ∫⁻ y, ‖h y‖ₑ * ENNReal.ofReal (ψ (x - y)) ∂μ := by
    rw [ofReal_integral_eq_lintegral_ofReal hh_int (hh_nn.mono fun y hy ↦ mul_nonneg hy (hψ_nn _))]
    refine lintegral_congr_ae ?_
    filter_upwards [hh_nn] with y hy
    rw [ENNReal.ofReal_mul hy, Real.eNorm_eq_ofReal hy]
  have hh_le_MC : ∫ y, h y * ψ (x - y) ∂μ ≤ M + C := by
    rw [← hofReal_h] at he_le
    exact (ENNReal.ofReal_le_ofReal_iff hMC).mp he_le
  have hsplit : ∫ y, h y * ψ (x - y) ∂μ = (∫ y, g y * ψ (x - y) ∂μ) + C := by
    simp_rw [h, add_mul]
    rw [integral_add hg_int (hψ_shift_int.const_mul C), integral_const_mul, hψ_shift_one, mul_one]
  linarith

/-- Real-valued layer-cake domination for signed maximal operators. -/
theorem signedConvMaximal_le_signedMaximal {φ : E → ℝ} (hφ_nn : ∀ y, 0 ≤ φ y)
    (hφ_rd : IsRadiallyDecreasing φ) (hφ_int : Integrable φ μ) (hφ_one : ∫ y, φ y ∂μ = 1)
    {g : E → ℝ} (hg_meas : AEStronglyMeasurable g μ) {C : ℝ} (hC : 0 ≤ C)
    (hg_bdd : ∀ᵐ y ∂μ, ‖g y‖ ≤ C) (x : E) :
    signedConvMaximal μ φ g x ≤ signedMaximal μ g x := by
  have hle := eSignedConvMaximal_le_eSignedMaximal hφ_nn hφ_rd hφ_int hφ_one hg_meas hC hg_bdd x
  have hne_bot : eSignedConvMaximal μ φ g x ≠ ⊥ := by
    intro hbot
    have h1 := integral_mul_convDilate_le_eSignedConvMaximal (μ := μ) (φ := φ) (g := g)
      (x := x) one_pos
    rw [hbot] at h1
    exact EReal.coe_ne_bot _ (le_bot_iff.mp h1)
  have hne_top : eSignedMaximal μ g x ≠ ⊤ := by
    have hbound : eSignedMaximal μ g x ≤ (C : EReal) := by
      refine eSignedMaximal_le fun r hr ↦ ?_
      rw [EReal.coe_le_coe_iff]
      have hint : IntegrableOn g (ball x r) μ := by
        refine (integrableOn_const (hs := measure_ball_lt_top.ne) (C := C)).mono'
          hg_meas.restrict ?_
        exact ae_restrict_of_ae hg_bdd
      have hpos : 0 < μ.real (ball x r) :=
        ENNReal.toReal_pos (measure_ball_pos μ x hr).ne' measure_ball_lt_top.ne
      rw [setAverage_eq, smul_eq_mul, inv_mul_le_iff₀ hpos]
      calc ∫ y in ball x r, g y ∂μ
          ≤ ∫ _ in ball x r, C ∂μ := by
            refine setIntegral_mono_ae_restrict hint
              (integrableOn_const (hs := measure_ball_lt_top.ne)) ?_
            filter_upwards [ae_restrict_of_ae hg_bdd] with y hy
            exact (le_abs_self _).trans hy
        _ = μ.real (ball x r) * C := by simp [smul_eq_mul]
    exact ne_top_of_le_ne_top (EReal.coe_ne_top C) hbound
  rw [signedConvMaximal_def, signedMaximal_def]
  exact EReal.toReal_le_toReal hle hne_bot hne_top

end LayerCakeDomination

/-! ### Preservation of radial decreasing monotonicity -/

section RadialDecreasingPreservation

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
  [MeasurableSpace E] [BorelSpace E] {μ : Measure E} [μ.IsAddHaarMeasure]

/-- Every linear isometry equivalence of a finite-dimensional real inner product space preserves
every additive Haar measure `μ`. -/
private lemma linearIsometryEquiv_measurePreserving_addHaar' (μ : Measure E) [μ.IsAddHaarMeasure]
    (U : E ≃ₗᵢ[ℝ] E) : MeasurePreserving U μ μ := by
  refine ⟨U.continuous.measurable, ?_⟩
  conv_lhs => rw [Measure.isAddLeftInvariant_eq_smul μ volume]
  rw [Measure.map_smul _ U.continuous.measurable.aemeasurable, U.measurePreserving.map_eq,
    ← Measure.isAddLeftInvariant_eq_smul μ volume]

/-- **Monotonicity of ball-intersection volume.**
In a finite-dimensional real inner product space with an additive Haar measure `μ`, if
`‖x‖ ≤ ‖x'‖`, then for every `R, r : ℝ`,
`μ (ball x' R ∩ ball 0 r) ≤ μ (ball x R ∩ ball 0 r)`.

Proved by orthogonal reflection across the bisector hyperplane of `x` and `x'`: setting
`A = ball x' R ∩ ball 0 r` and `B = ball x R ∩ ball 0 r`, the reflection maps `A \ B` into `B \ A`
measure-preservingly. -/
theorem measure_ball_inter_ball_anti (μ : Measure E) [μ.IsAddHaarMeasure]
    {x x' : E} (hxx' : ‖x‖ ≤ ‖x'‖) (R r : ℝ) :
    μ (ball x' R ∩ ball (0 : E) r) ≤ μ (ball x R ∩ ball (0 : E) r) := by
  by_cases heq : x' = x
  · rw [heq]
  set v : E := x' - x
  have hv : v ≠ 0 := sub_ne_zero.mpr heq
  set m : E := (2 : ℝ)⁻¹ • (x + x')
  let U : E ≃ₗᵢ[ℝ] E := (ℝ ∙ v)ᗮ.reflection
  let T : E → E := fun y ↦ U (y - m) + m
  have hT_mp : MeasurePreserving T μ μ :=
    (measurePreserving_add_right μ m).comp
      ((linearIsometryEquiv_measurePreserving_addHaar' μ U).comp
        (measurePreserving_sub_right μ m))
  have hT_invol (y : E) : T (T y) = y := by
    simp only [T, U, add_sub_cancel_right, Submodule.reflection_reflection, sub_add_cancel]
  have hT_x' : T x' = x := by
    have hdiff : x' - m = (2 : ℝ)⁻¹ • v := by
      simp only [m, v, smul_add, smul_sub]; module
    have hU : U (x' - m) = -((2 : ℝ)⁻¹ • v) := by
      rw [hdiff, map_smul, Submodule.reflection_orthogonalComplement_singleton_eq_neg, smul_neg]
    have hsum : -((2 : ℝ)⁻¹ • v) + m = x := by
      simp only [m, v, smul_add, smul_sub]; module
    simp only [T, hU, hsum]
  have hT_dist (y z : E) : dist (T y) (T z) = dist y z := by
    simp only [T, dist_add_right, LinearIsometryEquiv.dist_map, dist_sub_right]
  have hT_norm_sub (y : E) : ‖T y‖ ^ 2 - ‖y‖ ^ 2 =
      -2 * (⟪v, y - m⟫ / ‖v‖ ^ 2) * (‖x'‖ ^ 2 - ‖x‖ ^ 2) := by
    have hT_formula (z : E) : T z = z - (2 * (⟪v, z - m⟫ / ‖v‖ ^ 2)) • v := by
      have hU_apply : U (z - m) = (z - m) - (2 * (⟪v, z - m⟫ / ‖v‖ ^ 2)) • v := by
        have h1 := Submodule.reflection_orthogonal_apply (ℝ ∙ v) (z - m)
        have h2 := Submodule.reflection_singleton_apply (𝕜 := ℝ) v (z - m)
        rw [h2, RCLike.ofReal_real_eq_id, id_eq] at h1
        have hsmul : (2 : ℕ) • ((⟪v, z - m⟫ / ‖v‖ ^ 2) • v) =
            (2 * (⟪v, z - m⟫ / ‖v‖ ^ 2)) • v := by
          rw [two_smul, ← add_smul, ← two_mul]
        simp only [U, h1, hsmul, neg_sub]
      simp only [T, hU_apply]
      abel
    have hinner_vm : 2 * ⟪v, m⟫ = ‖x'‖ ^ 2 - ‖x‖ ^ 2 := by
      have h2m : (2 : ℝ) • m = x + x' := by
        simp only [m, smul_smul]; norm_num
      calc 2 * ⟪v, m⟫ = ⟪v, (2 : ℝ) • m⟫ := (real_inner_smul_right v m 2).symm
        _ = ⟪x' - x, x + x'⟫ := by rw [h2m]
        _ = ⟪x', x'⟫ - ⟪x, x⟫ := by
            rw [inner_sub_left, inner_add_right, inner_add_right, real_inner_comm x x']
            ring
        _ = ‖x'‖ ^ 2 - ‖x‖ ^ 2 := by rw [real_inner_self_eq_norm_sq, real_inner_self_eq_norm_sq]
    set α : ℝ := 2 * (⟪v, y - m⟫ / ‖v‖ ^ 2)
    have hv_sq : ‖v‖ ^ 2 ≠ 0 := pow_ne_zero 2 (norm_ne_zero_iff.mpr hv)
    have hTy : T y = y - α • v := hT_formula y
    rw [hTy, norm_sub_sq_real, norm_smul, Real.norm_eq_abs, mul_pow, sq_abs,
      real_inner_smul_right, real_inner_comm v y]
    have hinner_yv : ⟪v, y⟫ = ⟪v, y - m⟫ + ⟪v, m⟫ := by
      rw [inner_sub_right]; ring
    have hα_mul : α * ‖v‖ ^ 2 = 2 * ⟪v, y - m⟫ := by
      dsimp only [α]
      field_simp [hv_sq]
    have hα_neg : -2 * (⟪v, y - m⟫ / ‖v‖ ^ 2) = -α := by
      dsimp only [α]; ring
    rw [hα_neg, hinner_yv, ← hinner_vm]
    calc ‖y‖ ^ 2 - 2 * (α * (⟪v, y - m⟫ + ⟪v, m⟫)) + α ^ 2 * ‖v‖ ^ 2 - ‖y‖ ^ 2
        = α * (α * ‖v‖ ^ 2 - 2 * ⟪v, y - m⟫) - α * (2 * ⟪v, m⟫) := by ring
      _ = α * (2 * ⟪v, y - m⟫ - 2 * ⟪v, y - m⟫) - α * (2 * ⟪v, m⟫) := by rw [hα_mul]
      _ = -α * (2 * ⟪v, m⟫) := by ring
  let A : Set E := ball x' R ∩ ball (0 : E) r
  let B : Set E := ball x R ∩ ball (0 : E) r
  have hA_meas : MeasurableSet A := measurableSet_ball.inter measurableSet_ball
  have hB_meas : MeasurableSet B := measurableSet_ball.inter measurableSet_ball
  have hT_maps : MapsTo T (A \ B) (B \ A) := by
    rintro y ⟨⟨hyx', hy0⟩, hyB⟩
    have hy_not_x : y ∉ ball x R := fun h ↦ hyB ⟨h, hy0⟩
    rw [mem_ball] at hyx' hy_not_x
    push Not at hy_not_x
    have hdiff_sq : ‖y - x'‖ ^ 2 - ‖y - x‖ ^ 2 = -2 * ⟪v, y - m⟫ := by
      have h1 : y - x' = (y - m) - (2 : ℝ)⁻¹ • v := by simp only [m, v, smul_add, smul_sub]; module
      have h2 : y - x = (y - m) + (2 : ℝ)⁻¹ • v := by simp only [m, v, smul_add, smul_sub]; module
      rw [h1, h2, norm_sub_sq_real, norm_add_sq_real, real_inner_smul_right,
        real_inner_comm (y - m) v]
      ring
    have hinner_pos : 0 < ⟪v, y - m⟫ := by
      have hlt : ‖y - x'‖ < ‖y - x‖ := by
        rw [← dist_eq_norm, ← dist_eq_norm]
        exact hyx'.trans_le hy_not_x
      have hsq_lt : ‖y - x'‖ ^ 2 < ‖y - x‖ ^ 2 :=
        sq_lt_sq.mpr (by
          rw [abs_of_nonneg (norm_nonneg _), abs_of_nonneg (norm_nonneg _)]
          exact hlt)
      linarith
    have hTy_norm : ‖T y‖ ≤ ‖y‖ := by
      have hsq_le : ‖T y‖ ^ 2 ≤ ‖y‖ ^ 2 := by
        have hdiff_norm : 0 ≤ ‖x'‖ ^ 2 - ‖x‖ ^ 2 := by
          have hsq : ‖x‖ ^ 2 ≤ ‖x'‖ ^ 2 :=
            sq_le_sq.mpr (by
              rw [abs_of_nonneg (norm_nonneg x), abs_of_nonneg (norm_nonneg x')]; exact hxx')
          linarith
        have hdiv_nn : 0 ≤ ⟪v, y - m⟫ / ‖v‖ ^ 2 := div_nonneg hinner_pos.le (sq_nonneg _)
        nlinarith [hT_norm_sub y]
      nlinarith [norm_nonneg (T y), norm_nonneg y]
    have hTy_x : T y ∈ ball x R := by
      rw [mem_ball, ← hT_x', hT_dist]
      exact hyx'
    have hTy_0 : T y ∈ ball (0 : E) r := by
      rw [mem_ball_zero_iff] at hy0 ⊢
      exact hTy_norm.trans_lt hy0
    have hTy_not_x' : T y ∉ ball x' R := by
      rw [mem_ball, ← hT_invol x', hT_x', hT_dist]
      exact not_lt.mpr hy_not_x
    exact ⟨⟨hTy_x, hTy_0⟩, fun h ↦ hTy_not_x' h.1⟩
  have hdiff_le : μ (A \ B) ≤ μ (B \ A) := by
    have hpre : A \ B ⊆ T ⁻¹' (B \ A) := hT_maps
    calc μ (A \ B) ≤ μ (T ⁻¹' (B \ A)) := measure_mono hpre
      _ = μ (B \ A) := hT_mp.measure_preimage (hB_meas.diff hA_meas).nullMeasurableSet
  calc μ A = μ (A ∩ B) + μ (A \ B) := (measure_inter_add_sdiff A hB_meas).symm
    _ ≤ μ (A ∩ B) + μ (B \ A) := add_le_add_right hdiff_le _
    _ = μ (B ∩ A) + μ (B \ A) := by rw [inter_comm]
    _ = μ B := measure_inter_add_sdiff B hA_meas

/-- Monotonicity of superlevel-set intersection volume for radially decreasing functions. -/
private lemma measure_ball_or_closedBall_inter_anti (μ : Measure E) [μ.IsAddHaarMeasure]
    {x x' : E} (hxx' : ‖x‖ ≤ ‖x'‖) {S T : Set E}
    (hS : S = ∅ ∨ S = univ ∨ ∃ R ≥ 0, S = ball (0 : E) R ∨ S = closedBall (0 : E) R)
    (hT : T = ∅ ∨ T = univ ∨ ∃ r ≥ 0, T = ball (0 : E) r ∨ T = closedBall (0 : E) r) :
    μ (((fun z ↦ x' - z) ⁻¹' S) ∩ T) ≤ μ (((fun z ↦ x - z) ⁻¹' S) ∩ T) := by
  have hpre_ball (c : E) (R : ℝ) : (fun z ↦ c - z) ⁻¹' ball (0 : E) R = ball c R := by
    ext z; simp [mem_ball, dist_eq_norm, norm_sub_rev]
  have hpre_closedBall (c : E) (R : ℝ) :
      (fun z ↦ c - z) ⁻¹' closedBall (0 : E) R = closedBall c R := by
    ext z; simp [mem_closedBall, dist_eq_norm, norm_sub_rev]
  rcases hS with rfl | rfl | ⟨R, _, rfl | rfl⟩
  · simp
  · simp
  · rw [hpre_ball, hpre_ball]
    rcases hT with rfl | rfl | ⟨r, _, rfl | rfl⟩
    · simp
    · simp [μ.addHaar_ball_center x', μ.addHaar_ball_center x]
    · exact measure_ball_inter_ball_anti μ hxx' R r
    · rcases subsingleton_or_nontrivial E with _ | _
      · have heq : x' = x := Subsingleton.elim x' x
        rw [heq]
      · have hae : closedBall (0 : E) r =ᵐ[μ] ball (0 : E) r :=
          Measure.addHaar_closedBall_ae_eq_ball μ 0 r
        rw [measure_congr (EventuallyEqSet.inter (.refl _ _) hae),
          measure_congr (EventuallyEqSet.inter (.refl _ _) hae)]
        exact measure_ball_inter_ball_anti μ hxx' R r
  · rw [hpre_closedBall, hpre_closedBall]
    rcases subsingleton_or_nontrivial E with _ | _
    · have heq : x' = x := Subsingleton.elim x' x
      rw [heq]
    · have haeS' : closedBall x' R =ᵐ[μ] ball x' R := Measure.addHaar_closedBall_ae_eq_ball μ x' R
      have haeS : closedBall x R =ᵐ[μ] ball x R := Measure.addHaar_closedBall_ae_eq_ball μ x R
      rw [measure_congr (EventuallyEqSet.inter haeS' (.refl _ _)),
        measure_congr (EventuallyEqSet.inter haeS (.refl _ _))]
      rcases hT with rfl | rfl | ⟨r, _, rfl | rfl⟩
      · simp
      · simp [μ.addHaar_ball_center x', μ.addHaar_ball_center x]
      · exact measure_ball_inter_ball_anti μ hxx' R r
      · have haeT : closedBall (0 : E) r =ᵐ[μ] ball (0 : E) r :=
          Measure.addHaar_closedBall_ae_eq_ball μ 0 r
        rw [measure_congr (EventuallyEqSet.inter (.refl _ _) haeT),
          measure_congr (EventuallyEqSet.inter (.refl _ _) haeT)]
        exact measure_ball_inter_ball_anti μ hxx' R r

/-- **Preservation of radial decreasing monotonicity under `eConvMaximal`.**
If `f ≥ 0` is radially decreasing and `φ` is radially decreasing, then `eConvMaximal μ φ f`
is radially decreasing: `‖x‖ ≤ ‖x'‖ → eConvMaximal μ φ f x' ≤ eConvMaximal μ φ f x`. -/
theorem isRadiallyDecreasing_eConvMaximal (μ : Measure E) [μ.IsAddHaarMeasure]
    {φ f : E → ℝ} (hφ_rd : IsRadiallyDecreasing φ)
    (hf_nn : ∀ y, 0 ≤ f y) (hf_rd : IsRadiallyDecreasing f)
    {x x' : E} (hxx' : ‖x‖ ≤ ‖x'‖) :
    eConvMaximal μ φ f x' ≤ eConvMaximal μ φ f x := by
  refine eConvMaximal_le fun t ht ↦ ?_
  refine le_trans ?_ (lintegral_mul_convDilate_le_eConvMaximal ht)
  set ψ : E → ℝ := convDilate φ t
  have hψ_rd : IsRadiallyDecreasing ψ := hφ_rd.convDilate ht
  have hf_meas : Measurable (fun y : E ↦ ‖f y‖ₑ) := hf_rd.measurable.eNorm
  have hψ_meas (c : E) : Measurable (fun y : E ↦ ENNReal.ofReal (ψ (c - y))) :=
    (hψ_rd.measurable.comp (measurable_const.sub measurable_id)).ennreal_ofReal
  rw [TauCeti.lintegral_mul_eq_lintegral_lintegral_measure_inter μ hf_meas.aemeasurable
      (hψ_meas x').aemeasurable,
    TauCeti.lintegral_mul_eq_lintegral_lintegral_measure_inter μ hf_meas.aemeasurable
      (hψ_meas x).aemeasurable]
  refine setLIntegral_mono' measurableSet_Ioi fun s hs ↦ ?_
  refine setLIntegral_mono' measurableSet_Ioi fun u hu ↦ ?_
  have hset_f : {y : E | ENNReal.ofReal u < ‖f y‖ₑ} = {y : E | u < f y} := by
    ext y
    rw [mem_ofPred_eq, mem_ofPred_eq, Real.eNorm_eq_ofReal (hf_nn y),
      ENNReal.ofReal_lt_ofReal_iff_of_nonneg hu.le]
  have hset_ψ (c : E) : {y : E | ENNReal.ofReal s < ENNReal.ofReal (ψ (c - y))} =
      (fun z ↦ c - z) ⁻¹' {w : E | s < ψ w} := by
    ext y
    rw [mem_ofPred_eq, mem_preimage, mem_ofPred_eq, ENNReal.ofReal_lt_ofReal_iff_of_nonneg hs.le]
  rw [hset_f, hset_ψ x', hset_ψ x, inter_comm, inter_comm {y : E | u < f y}]
  exact measure_ball_or_closedBall_inter_anti μ hxx'
    (superlevel_eq_ball_or_closedBall_or_univ hψ_rd s)
    (superlevel_eq_ball_or_closedBall_or_univ hf_rd u)

/-- **Preservation of radial decreasing monotonicity under `convMaximal`.**
If `f ≥ 0` is bounded and radially decreasing and `φ ≥ 0` is integrable and radially decreasing,
then `convMaximal μ φ f` is radially decreasing. -/
theorem isRadiallyDecreasing_convMaximal (μ : Measure E) [μ.IsAddHaarMeasure]
    {φ f : E → ℝ} (hφ_nn : ∀ y, 0 ≤ φ y) (hφ_rd : IsRadiallyDecreasing φ)
    (hφ_int : Integrable φ μ) (hf_nn : ∀ y, 0 ≤ f y) (hf_rd : IsRadiallyDecreasing f)
    {C : ℝ} (hf_bdd : ∀ y, f y ≤ C) :
    IsRadiallyDecreasing (convMaximal μ φ f) := by
  rw [isRadiallyDecreasing_def]
  intro x x' hxx'
  have hfin : eConvMaximal μ φ f x ≠ ⊤ := by
    have hle : eConvMaximal μ φ f x ≤ ENNReal.ofReal (max C 0) * ENNReal.ofReal (∫ y, φ y ∂μ) := by
      refine eConvMaximal_le fun t ht ↦ ?_
      calc ∫⁻ y, ‖f y‖ₑ * ENNReal.ofReal (convDilate φ t (x - y)) ∂μ
          ≤ ∫⁻ y, ENNReal.ofReal (max C 0) * ENNReal.ofReal (convDilate φ t (x - y)) ∂μ := by
            refine lintegral_mono fun y ↦ mul_le_mul_left ?_ _
            rw [Real.eNorm_eq_ofReal (hf_nn y)]
            exact ENNReal.ofReal_le_ofReal ((hf_bdd y).trans (le_max_left C 0))
        _ = ENNReal.ofReal (max C 0) * ∫⁻ y, ENNReal.ofReal (convDilate φ t (x - y)) ∂μ :=
            lintegral_const_mul' _ _ ENNReal.ofReal_ne_top
        _ = ENNReal.ofReal (max C 0) * ENNReal.ofReal (∫ y, φ y ∂μ) := by
            rw [lintegral_sub_left_eq_self (fun z ↦ ENNReal.ofReal (convDilate φ t z)) x,
              lintegral_ofReal_convDilate μ φ ht,
              ← ofReal_integral_eq_lintegral_ofReal hφ_int (.of_forall hφ_nn)]
    exact ne_top_of_le_ne_top (ENNReal.mul_ne_top ENNReal.ofReal_ne_top ENNReal.ofReal_ne_top) hle
  rw [convMaximal_def, convMaximal_def]
  exact ENNReal.toReal_mono hfin (isRadiallyDecreasing_eConvMaximal μ hφ_rd hf_nn hf_rd hxx')

/-- Corollary: the centered Hardy–Littlewood maximal function of the indicator of a centered ball
`ball 0 r` is radially decreasing. -/
theorem isRadiallyDecreasing_maximalFunction_indicator_ball (μ : Measure E) [μ.IsAddHaarMeasure]
    (r : ℝ) :
    IsRadiallyDecreasing (fun x : E ↦
      (TauCeti.maximalFunction μ ((ball (0 : E) r).indicator (1 : E → ℝ)) x).toReal) := by
  let φ : E → ℝ := (μ.real (ball (0 : E) 1))⁻¹ • (ball (0 : E) 1).indicator 1
  have hφ_nn : ∀ y, 0 ≤ φ y := fun y ↦
    mul_nonneg (inv_nonneg.mpr measureReal_nonneg) (indicator_nonneg (fun _ _ ↦ zero_le_one) y)
  have hφ_rd : IsRadiallyDecreasing φ := by
    have hEq : φ = (ball (0 : E) 1).indicator (fun _ ↦ (μ.real (ball (0 : E) 1))⁻¹) := by
      ext y
      simp only [φ, Pi.smul_apply, smul_eq_mul]
      by_cases hy : y ∈ ball (0 : E) 1
      · rw [indicator_of_mem hy, indicator_of_mem hy, Pi.one_apply, mul_one]
      · rw [indicator_of_notMem hy, indicator_of_notMem hy, mul_zero]
    rw [hEq]
    exact IsRadiallyDecreasing.indicator_ball 1 (inv_nonneg.mpr measureReal_nonneg)
  have hφ_int : Integrable φ μ :=
    ((integrable_indicator_iff measurableSet_ball).mpr
      (integrableOn_const (hs := measure_ball_lt_top.ne))).smul _
  have hf_nn : ∀ y, 0 ≤ (ball (0 : E) r).indicator (1 : E → ℝ) y :=
    fun y ↦ indicator_nonneg (fun _ _ ↦ zero_le_one) y
  have hf_rd : IsRadiallyDecreasing ((ball (0 : E) r).indicator (1 : E → ℝ)) :=
    IsRadiallyDecreasing.indicator_ball r zero_le_one
  have hf_bdd : ∀ y, (ball (0 : E) r).indicator (1 : E → ℝ) y ≤ 1 := fun y ↦ by
    by_cases hy : y ∈ ball (0 : E) r
    · rw [indicator_of_mem hy, Pi.one_apply]
    · rw [indicator_of_notMem hy]; exact zero_le_one
  have hEq : (fun x : E ↦
      (TauCeti.maximalFunction μ ((ball (0 : E) r).indicator (1 : E → ℝ)) x).toReal) =
      convMaximal μ φ ((ball (0 : E) r).indicator (1 : E → ℝ)) := by
    ext x
    rw [convMaximal_def, eConvMaximal_indicator_ball_eq_maximalFunction]
  rw [hEq]
  exact isRadiallyDecreasing_convMaximal μ hφ_nn hφ_rd hφ_int hf_nn hf_rd hf_bdd

end RadialDecreasingPreservation

/-! ### Evaluation on constants and canonical open variation conjectures -/

section ConstantsAndConjectures

section ConstantEval

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  [MeasurableSpace E] [BorelSpace E] {μ : Measure E} [μ.IsAddHaarMeasure]

/-- On a constant function `fun _ ↦ c`, `eConvMaximal` with a nonnegative integrable kernel of
integral `1` evaluates to `‖c‖ₑ`. -/
theorem eConvMaximal_const {φ : E → ℝ} (hφ_nn : ∀ y, 0 ≤ φ y) (hφ_int : Integrable φ μ)
    (hφ_one : ∫ y, φ y ∂μ = 1) (c : ℝ) (x : E) :
    eConvMaximal μ φ (fun _ ↦ c) x = ‖c‖ₑ := by
  have hterm (t : ℝ) (ht : 0 < t) :
      ∫⁻ y, ‖c‖ₑ * ENNReal.ofReal (convDilate φ t (x - y)) ∂μ = ‖c‖ₑ := by
    rw [lintegral_const_mul' _ _ eNorm_ne_top,
      lintegral_sub_left_eq_self (fun z ↦ ENNReal.ofReal (convDilate φ t z)) x,
      lintegral_ofReal_convDilate μ φ ht,
      ← ofReal_integral_eq_lintegral_ofReal hφ_int (.of_forall hφ_nn),
      hφ_one, ENNReal.ofReal_one, mul_one]
  refine le_antisymm (eConvMaximal_le fun t ht ↦ (hterm t ht).le) ?_
  exact (hterm 1 one_pos).ge.trans (lintegral_mul_convDilate_le_eConvMaximal one_pos)

/-- On a constant function `fun _ ↦ c`, `convMaximal` with a nonnegative integrable kernel of
integral `1` evaluates to `|c|`. -/
theorem convMaximal_const {φ : E → ℝ} (hφ_nn : ∀ y, 0 ≤ φ y) (hφ_int : Integrable φ μ)
    (hφ_one : ∫ y, φ y ∂μ = 1) (c : ℝ) (x : E) :
    convMaximal μ φ (fun _ ↦ c) x = |c| := by
  rw [convMaximal_def, eConvMaximal_const hφ_nn hφ_int hφ_one, Real.eNorm_eq_ofReal_abs,
    ENNReal.toReal_ofReal (abs_nonneg c)]

end ConstantEval

/-- **One-dimensional convolution maximal variation conjecture** (Carneiro–Weigt).
Every convolution-type maximal operator `convMaximal volume φ` associated to a nonnegative,
radially decreasing, integrable kernel `φ : ℝ → ℝ` with `∫ φ = 1` is variation-diminishing on
functions of bounded variation on `ℝ`:
`eVariationOn (convMaximal volume φ f) univ ≤ eVariationOn f univ`.

Defined strictly as a `Prop` predicate under standard Lean axioms, following the `Mathlib`
`RiemannHypothesis` pattern. -/
def ConvMaximalVariationConjecture1D : Prop :=
  ∀ (φ : ℝ → ℝ), (∀ x, 0 ≤ φ x) → IsRadiallyDecreasing φ → Integrable φ volume →
    ∫ x, φ x = 1 → ∀ (f : ℝ → ℝ), BoundedVariationOn f univ →
      eVariationOn (convMaximal volume φ f) univ ≤ eVariationOn f univ

theorem convMaximalVariationConjecture1D_def :
    ConvMaximalVariationConjecture1D ↔
      ∀ (φ : ℝ → ℝ), (∀ x, 0 ≤ φ x) → IsRadiallyDecreasing φ → Integrable φ volume →
        ∫ x, φ x = 1 → ∀ (f : ℝ → ℝ), BoundedVariationOn f univ →
          eVariationOn (convMaximal volume φ f) univ ≤ eVariationOn f univ := Iff.rfl

/-- **Higher-dimensional convolution maximal variation conjecture** (Carneiro–Weigt, generalizing
Hajłasz–Onninen's question).
For dimension `d : ℕ`, there exists a constant `C > 0` depending only on `d` (and not on the
kernel `φ`) such that for every nonnegative, radially decreasing, integrable kernel
`φ : EuclideanSpace ℝ (Fin d) → ℝ` with `∫ φ = 1` and every `f ∈ BV(ℝ^d)`
(`TauCeti.MemBV volume ⊤ f`),
`TauCeti.totalVariationOn volume ⊤ (convMaximal volume φ f) ≤
  ENNReal.ofReal C * TauCeti.totalVariationOn volume ⊤ f`.

Defined strictly as a `Prop` predicate under standard Lean axioms, following the `Mathlib`
`RiemannHypothesis` pattern. -/
def ConvMaximalVariationConjecture (d : ℕ) : Prop :=
  ∃ C : ℝ, 0 < C ∧ ∀ (φ : EuclideanSpace ℝ (Fin d) → ℝ), (∀ x, 0 ≤ φ x) →
    IsRadiallyDecreasing φ → Integrable φ volume → ∫ x, φ x = 1 →
      ∀ (f : EuclideanSpace ℝ (Fin d) → ℝ), TauCeti.MemBV volume ⊤ f →
        TauCeti.totalVariationOn volume ⊤ (convMaximal volume φ f) ≤
          ENNReal.ofReal C * TauCeti.totalVariationOn volume ⊤ f

theorem convMaximalVariationConjecture_def (d : ℕ) :
    ConvMaximalVariationConjecture d ↔
      ∃ C : ℝ, 0 < C ∧ ∀ (φ : EuclideanSpace ℝ (Fin d) → ℝ), (∀ x, 0 ≤ φ x) →
        IsRadiallyDecreasing φ → Integrable φ volume → ∫ x, φ x = 1 →
          ∀ (f : EuclideanSpace ℝ (Fin d) → ℝ), TauCeti.MemBV volume ⊤ f →
            TauCeti.totalVariationOn volume ⊤ (convMaximal volume φ f) ≤
              ENNReal.ofReal C * TauCeti.totalVariationOn volume ⊤ f := Iff.rfl

/-- Unconditional constant-function witness for `ConvMaximalVariationConjecture1D`: every constant
function `f = const c` has zero variation, and `convMaximal volume φ f` is constant `|c|` with
zero variation. -/
theorem eVariationOn_convMaximal_const_le {φ : ℝ → ℝ} (hφ_nn : ∀ x, 0 ≤ φ x)
    (hφ_int : Integrable φ volume) (hφ_one : ∫ x, φ x = 1) (c : ℝ) :
    eVariationOn (convMaximal volume φ (fun _ ↦ c)) univ ≤
      eVariationOn (fun _ : ℝ ↦ c) univ := by
  have hconst : convMaximal volume φ (fun _ ↦ c) = fun _ ↦ |c| :=
    funext fun x ↦ convMaximal_const hφ_nn hφ_int hφ_one c x
  rw [hconst, eVariationOn.constant_on (by rintro _ ⟨_, _, rfl⟩ _ ⟨_, _, rfl⟩; rfl)]
  exact zero_le

/-- Unconditional constant-function witness for `ConvMaximalVariationConjecture d`: for every
dimension `d` and constant `c`, `totalVariationOn volume ⊤ (convMaximal volume φ (fun _ ↦ c))`
vanishes. -/
theorem totalVariationOn_convMaximal_const_le (d : ℕ) {φ : EuclideanSpace ℝ (Fin d) → ℝ}
    (hφ_nn : ∀ x, 0 ≤ φ x) (hφ_int : Integrable φ volume) (hφ_one : ∫ x, φ x = 1) (c : ℝ)
    (C : ℝ) :
    TauCeti.totalVariationOn volume ⊤ (convMaximal volume φ (fun _ ↦ c)) ≤
      ENNReal.ofReal C *
        TauCeti.totalVariationOn volume ⊤ (fun _ : EuclideanSpace ℝ (Fin d) ↦ c) := by
  have hconst : convMaximal volume φ (fun _ ↦ c) = fun _ ↦ |c| :=
    funext fun x ↦ convMaximal_const hφ_nn hφ_int hφ_one c x
  rw [hconst, TauCeti.totalVariationOn_const]
  exact zero_le

/-- Unconditional base case: `ConvMaximalVariationConjecture 0` holds in dimension `0` (with
constant `C = 1`), since `EuclideanSpace ℝ (Fin 0)` is a subsingleton so every function is
constant and has zero total variation. -/
theorem convMaximalVariationConjecture_zero : ConvMaximalVariationConjecture 0 := by
  refine ⟨1, zero_lt_one, fun φ hφ_nn _ hφ_int hφ_one f _ ↦ ?_⟩
  have hf_const : f = fun _ ↦ f 0 := funext fun x ↦ congrArg f (Subsingleton.elim x 0)
  rw [hf_const]
  exact totalVariationOn_convMaximal_const_le 0 hφ_nn hφ_int hφ_one (f 0) 1

end ConstantsAndConjectures

end PaperLib.MeasureTheory
