module

public import PaperLib.Analysis.Sobolev.GagliardoWsp
public import Mathlib.Analysis.Calculus.BumpFunction.Convolution

import TauCeti.Analysis.Calculus.BumpFunction.Convolution
import TauCeti.Analysis.Sobolev.LipschitzDomain.ContDiff
import TauCeti.MeasureTheory.Function.Lp.ApproximateIdentity.Basic
import TauCeti.MeasureTheory.Function.Lp.ApproximateIdentity.Bilinear
import TauCeti.MeasureTheory.Integral.NormRpow
import TauCeti.MeasureTheory.Measure.Haar.NormedSpace

/-!
# Translation Continuity, Smooth Multipliers, and Mollification in Fractional Sobolev Spaces

Whole-space fractional Sobolev calculus on finite-dimensional real inner product spaces `E`
equipped with Lebesgue measure `volume`: Minkowski's triangle inequality for `TauCeti.wspNorm`
(`1 ≤ p`), translation invariance and strong continuity of translations in `W^{s,p}(E)`, stability
under multiplication by smooth compactly supported functions (`0 < s < 1`), membership of test
functions `C_c^∞(E) ⊆ W^{s,p}(E)`, and smooth normalized bump-convolution mollification preserving
compact support inside open domains and uniform `L^∞` bounds.

## Main declarations

* `MeasureTheory.wspNorm_univ_add_le`, `MeasureTheory.wspNorm_univ_sub_le`: Minkowski's triangle
  inequality for `TauCeti.wspNorm` on `Set.univ` (`1 ≤ p`).
* `MeasureTheory.gagliardoEnergy_comp_sub_right`, `MeasureTheory.wspNorm_comp_sub_right`,
  `MeasureTheory.memWsp_comp_sub_right`, `MeasureTheory.tendsto_wspNorm_comp_sub_sub`: translation
  invariance and strong `W^{s,p}(E)` continuity of right translations `x ↦ u (x - h)`.
* `MeasureTheory.memWsp_mul_of_contDiff_hasCompactSupport`,
  `MeasureTheory.memWsp_univ_of_contDiff_hasCompactSupport`: `C_c^∞(E)` multiplier stability and
  inclusion `C_c^∞(E) ⊆ W^{s,p}(E)` for `1 ≤ p` and `0 < s < 1`.
* `MeasureTheory.memWsp_normed_convolution`,
  `MeasureTheory.tendsto_wspNorm_normed_convolution_sub`,
  `MeasureTheory.exists_shrinking_normed_convolution_tendsto_wspNorm`: normalized smooth bump
  convolution in `W^{s,p}(E)`, approximate-identity convergence as the outer radius tends to `0`,
  and shrinking mollification of compactly supported `W^{s,p}(E)` functions inside an open domain.
* `MeasureTheory.exists_ne_zero_shrinking_normed_convolution_tendsto_wspNorm`: concrete non-vacuity
  witness on the Euclidean unit ball `Metric.ball (0 : E) 1`.

## References

* Dingding Li, Chao Zhang, *On the solutions of nonlocal 1-Laplacian equation with $L^1$-data*,
  arXiv:2311.00218 (2023) (source licensed under CC BY 4.0).
-/

public section

noncomputable section

namespace MeasureTheory

open ContinuousLinearMap Filter Metric Module Set TauCeti TopologicalSpace
open scoped Convolution Distributions ENNReal NNReal Pointwise Topology

/-! ### Difference-quotient isometric embedding and Minkowski inequality -/

section WspQuotientBase

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]

private def gagliardoQuotient (p s : ℝ) (u : E → ℝ) (z : E × E) : ℝ :=
  (u z.1 - u z.2) / ‖z.1 - z.2‖ ^ (((Module.finrank ℝ E : ℝ) + p * s) / p)

private lemma enorm_gagliardoQuotient_rpow {p : ℝ} (hp : 0 < p) (s : ℝ) (u : E → ℝ) (z : E × E) :
    ‖gagliardoQuotient p s u z‖ₑ ^ p =
      ‖u z.1 - u z.2‖ₑ ^ p / ‖z.1 - z.2‖ₑ ^ ((Module.finrank ℝ E : ℝ) + p * s) := by
  rcases eq_or_ne z.1 z.2 with hxy | hxy
  · simp [gagliardoQuotient, hxy, ENNReal.zero_rpow_of_pos hp]
  · have hpos : 0 < ‖z.1 - z.2‖ := norm_pos_iff.mpr (sub_ne_zero.mpr hxy)
    set α : ℝ := (Module.finrank ℝ E : ℝ) + p * s
    have hden_pos : 0 < ‖z.1 - z.2‖ ^ (α / p) := Real.rpow_pos_of_pos hpos _
    have hden_eq : ENNReal.ofReal (‖z.1 - z.2‖ ^ (α / p)) = ‖z.1 - z.2‖ₑ ^ (α / p) := by
      rw [← ENNReal.ofReal_rpow_of_pos hpos, ofReal_norm]
    rw [gagliardoQuotient, Real.eNorm_eq_ofReal_abs, abs_div, abs_of_pos hden_pos,
      ENNReal.ofReal_div_of_pos hden_pos, ← Real.eNorm_eq_ofReal_abs, hden_eq, div_eq_mul_inv,
      ENNReal.mul_rpow_of_nonneg _ _ hp.le, ENNReal.inv_rpow, ← ENNReal.rpow_mul,
      div_mul_cancel₀ _ hp.ne', ← div_eq_mul_inv]

end WspQuotientBase

section WspCalculus

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
  [MeasurableSpace E] [BorelSpace E]

private lemma memLp_univ_of_memWsp {p s : ℝ} {u : E → ℝ} (hu : MemWsp p s Set.univ u) :
    MemLp u (ENNReal.ofReal p) (volume : Measure E) := by
  have h := hu.memLp; rwa [Measure.restrict_univ] at h

private lemma lintegral_enorm_rpow_ne_top_of_memWsp {p : ℝ} (hp : 0 < p) {s : ℝ} {u : E → ℝ}
    (hu : MemWsp p s Set.univ u) : ∫⁻ x : E, ‖u x‖ₑ ^ p ∂(volume : Measure E) ≠ ⊤ := by
  have hu_lp := memLp_univ_of_memWsp hu
  have hv : eLpNorm u (ENNReal.ofReal p) (volume : Measure E) < ⊤ := hu_lp.eLpNorm_lt_top
  rw [eLpNorm_eq_lintegral_rpow_eNorm_toReal (ENNReal.ofReal_pos.mpr hp).ne' ENNReal.ofReal_ne_top
    hu_lp.aestronglyMeasurable, ENNReal.toReal_ofReal hp.le] at hv
  intro ht; rw [ht, ENNReal.top_rpow_of_pos (one_div_pos.mpr hp)] at hv; exact lt_irrefl ⊤ hv

private lemma lintegral_and_gagliardoEnergy_le_wspNorm_rpow {p : ℝ} (hp : 0 < p) {s : ℝ}
    {u : E → ℝ} (hu : MemWsp p s Set.univ u) :
    ∫⁻ x : E, ‖u x‖ₑ ^ p ∂(volume : Measure E) ≤ ENNReal.ofReal (wspNorm p s Set.univ u ^ p) ∧
      gagliardoEnergy p s Set.univ u ≤ ENNReal.ofReal (wspNorm p s Set.univ u ^ p) := by
  have hsum : ENNReal.ofReal (wspNorm p s Set.univ u ^ p) =
      (∫⁻ x : E, ‖u x‖ₑ ^ p ∂(volume : Measure E)) + gagliardoEnergy p s Set.univ u := by
    rw [wspNorm_def, Measure.restrict_univ, ← Real.rpow_mul ENNReal.toReal_nonneg,
      one_div_mul_cancel hp.ne', Real.rpow_one, ENNReal.ofReal_toReal (ENNReal.add_ne_top.mpr
        ⟨lintegral_enorm_rpow_ne_top_of_memWsp hp hu, hu.gagliardoEnergy_ne_top⟩)]
  rw [hsum]; exact ⟨le_self_add, le_add_self⟩

private lemma tendsto_lintegral_and_gagliardoEnergy_of_tendsto_wspNorm {ι : Type*} {l : Filter ι}
    {p : ℝ} (hp : 0 < p) {s : ℝ} {f : ι → E → ℝ} (hf : ∀ i, MemWsp p s Set.univ (f i))
    (ht : Tendsto (fun i ↦ wspNorm p s Set.univ (f i)) l (𝓝 0)) :
    Tendsto (fun i ↦ ∫⁻ x : E, ‖f i x‖ₑ ^ p ∂(volume : Measure E)) l (𝓝 0) ∧
      Tendsto (fun i ↦ gagliardoEnergy p s Set.univ (f i)) l (𝓝 0) := by
  have hrpow := ((Real.continuous_rpow_const hp.le).tendsto 0).comp ht
  rw [Real.zero_rpow hp.ne'] at hrpow
  have hofReal : Tendsto (fun i ↦ ENNReal.ofReal (wspNorm p s Set.univ (f i) ^ p)) l (𝓝 0) := by
    simpa only [Function.comp_def, ENNReal.ofReal_zero] using ENNReal.tendsto_ofReal hrpow
  exact ⟨tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds hofReal (fun _ ↦ zero_le)
      fun i ↦ (lintegral_and_gagliardoEnergy_le_wspNorm_rpow hp (hf i)).1,
    tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds hofReal (fun _ ↦ zero_le)
      fun i ↦ (lintegral_and_gagliardoEnergy_le_wspNorm_rpow hp (hf i)).2⟩

private lemma aestronglyMeasurable_gagliardoQuotient {p s : ℝ} {u : E → ℝ}
    (hu : AEStronglyMeasurable u (volume : Measure E)) :
    AEStronglyMeasurable (gagliardoQuotient p s u)
      ((volume : Measure E).prod (volume : Measure E)) :=
  ((hu.comp_fst.sub hu.comp_snd).aemeasurable.div
    ((continuous_fst.sub continuous_snd).norm.measurable.pow_const _).aemeasurable
      ).aestronglyMeasurable

private lemma lintegral_enorm_gagliardoQuotient_rpow {p : ℝ} (hp : 0 < p) {s : ℝ} {u : E → ℝ}
    (hu : AEStronglyMeasurable u (volume : Measure E)) :
    ∫⁻ z : E × E, ‖gagliardoQuotient p s u z‖ₑ ^ p
        ∂((volume : Measure E).prod (volume : Measure E)) = gagliardoEnergy p s Set.univ u := by
  rw [lintegral_prod _ ((aestronglyMeasurable_gagliardoQuotient hu).eNorm.pow_const p),
    gagliardoEnergy_def, Measure.restrict_univ]
  exact lintegral_congr fun x ↦ lintegral_congr fun y ↦
    enorm_gagliardoQuotient_rpow hp s u (x, y)

private lemma memLp_gagliardoQuotient {p : ℝ} (hp : 0 < p) {s : ℝ} {u : E → ℝ}
    (hu : MemWsp p s Set.univ u) : MemLp (gagliardoQuotient p s u) (ENNReal.ofReal p)
      ((volume : Measure E).prod (volume : Measure E)) := by
  have hu_m := (memLp_univ_of_memWsp hu).aestronglyMeasurable
  have hq_m := aestronglyMeasurable_gagliardoQuotient (p := p) (s := s) hu_m
  rw [memLp_iff_eLpNorm_of_pos (ENNReal.ofReal_pos.mpr hp),
    eLpNorm_eq_lintegral_rpow_eNorm_toReal (ENNReal.ofReal_pos.mpr hp).ne'
      ENNReal.ofReal_ne_top hq_m, ENNReal.toReal_ofReal hp.le,
    lintegral_enorm_gagliardoQuotient_rpow hp hu_m]
  exact ENNReal.rpow_lt_top_of_nonneg (one_div_nonneg.mpr hp.le) hu.gagliardoEnergy_ne_top

private lemma lintegral_enorm_rpow_eq_lp_norm_rpow {α : Type*} [MeasurableSpace α] {μ : Measure α}
    {p : ℝ} (hp : 1 ≤ p) {f : α → ℝ} (hf : MemLp f (ENNReal.ofReal p) μ) :
    (∫⁻ x : α, ‖f x‖ₑ ^ p ∂μ).toReal = ‖hf.toLp f‖ ^ p := by
  have hp_pos : 0 < p := zero_lt_one.trans_le hp
  rw [Lp.norm_toLp f hf, eLpNorm_eq_lintegral_rpow_eNorm_toReal (ENNReal.ofReal_pos.mpr hp_pos).ne'
    ENNReal.ofReal_ne_top hf.aestronglyMeasurable, ENNReal.toReal_ofReal hp_pos.le,
    ← ENNReal.toReal_rpow, ← Real.rpow_mul ENNReal.toReal_nonneg, one_div_mul_cancel hp_pos.ne',
    Real.rpow_one]

private def wspEmbed {p : ℝ} (hp : 1 ≤ p) {s : ℝ} {u : E → ℝ} (hu : MemWsp p s Set.univ u) :
    WithLp (ENNReal.ofReal p) (Lp ℝ (ENNReal.ofReal p) (volume : Measure E) ×
      Lp ℝ (ENNReal.ofReal p) ((volume : Measure E).prod (volume : Measure E))) :=
  WithLp.toLp (ENNReal.ofReal p) ((memLp_univ_of_memWsp hu).toLp u,
    (memLp_gagliardoQuotient (zero_lt_one.trans_le hp) hu).toLp (gagliardoQuotient p s u))

private lemma norm_wspEmbed {p : ℝ} (hp : 1 ≤ p) {s : ℝ} {u : E → ℝ} (hu : MemWsp p s Set.univ u) :
    ‖wspEmbed hp hu‖ = wspNorm p s Set.univ u := by
  have hp_pos : 0 < p := zero_lt_one.trans_le hp
  have hto : (ENNReal.ofReal p).toReal = p := ENNReal.toReal_ofReal hp_pos.le
  have hu_lp := memLp_univ_of_memWsp hu
  rw [WithLp.prod_norm_eq_add (by rw [hto]; exact hp_pos), hto, wspEmbed, WithLp.toLp_fst,
    WithLp.toLp_snd, ← lintegral_enorm_rpow_eq_lp_norm_rpow hp hu_lp,
    ← lintegral_enorm_rpow_eq_lp_norm_rpow hp (memLp_gagliardoQuotient hp_pos hu),
    lintegral_enorm_gagliardoQuotient_rpow hp_pos hu_lp.aestronglyMeasurable, wspNorm_def,
    Measure.restrict_univ,
    ENNReal.toReal_add (lintegral_enorm_rpow_ne_top_of_memWsp hp_pos hu) hu.gagliardoEnergy_ne_top]

/-- Minkowski's triangle inequality for `TauCeti.wspNorm` on `E` when `1 ≤ p`. -/
theorem wspNorm_univ_add_le {p : ℝ} (hp : 1 ≤ p) {s : ℝ} {u v : E → ℝ}
    (hu : MemWsp p s Set.univ u) (hv : MemWsp p s Set.univ v) :
    wspNorm p s Set.univ (u + v) ≤ wspNorm p s Set.univ u + wspNorm p s Set.univ v := by
  have hfact : Fact (1 ≤ ENNReal.ofReal p) :=
    ⟨by rw [← ENNReal.ofReal_one]; exact ENNReal.ofReal_le_ofReal hp⟩
  have hp_pos : 0 < p := zero_lt_one.trans_le hp
  have hadd : wspEmbed hp (hu.add hp hv) = wspEmbed hp hu + wspEmbed hp hv :=
    WithLp.ofLp_injective _ (Prod.ext
      (MemLp.toLp_add (memLp_univ_of_memWsp hu) (memLp_univ_of_memWsp hv))
      ((MemLp.toLp_congr (memLp_gagliardoQuotient hp_pos (hu.add hp hv))
        ((memLp_gagliardoQuotient hp_pos hu).add (memLp_gagliardoQuotient hp_pos hv))
        (.of_forall fun z ↦ by simp only [gagliardoQuotient, Pi.add_apply]; ring)).trans
          (MemLp.toLp_add (memLp_gagliardoQuotient hp_pos hu)
            (memLp_gagliardoQuotient hp_pos hv))))
  rw [← norm_wspEmbed hp (hu.add hp hv), ← norm_wspEmbed hp hu, ← norm_wspEmbed hp hv, hadd]
  exact norm_add_le _ _

/-- Triangle inequality for differences in `TauCeti.wspNorm` on `E` (`1 ≤ p`). -/
theorem wspNorm_univ_sub_le {p : ℝ} (hp : 1 ≤ p) {s : ℝ} {u v w : E → ℝ}
    (hu : MemWsp p s Set.univ u) (hv : MemWsp p s Set.univ v) (hw : MemWsp p s Set.univ w) :
    wspNorm p s Set.univ (fun x ↦ u x - w x) ≤
      wspNorm p s Set.univ (fun x ↦ u x - v x) + wspNorm p s Set.univ (fun x ↦ v x - w x) := by
  have heq : (fun x ↦ u x - w x) = (u - v) + (v - w) := by
    ext x; simp [Pi.sub_apply, Pi.add_apply]
  rw [heq]; exact wspNorm_univ_add_le hp (hu.sub hp hv) (hv.sub hp hw)

/-! ### Translation invariance and translation continuity in `W^{s,p}(E)` -/

/-- Whole-space Gagliardo energy is invariant under right translations `x ↦ u (x - h)`. -/
theorem gagliardoEnergy_comp_sub_right (p s : ℝ) (u : E → ℝ) (h : E) :
    gagliardoEnergy p s Set.univ (fun x ↦ u (x - h)) = gagliardoEnergy p s Set.univ u := by
  rw [gagliardoEnergy_def, gagliardoEnergy_def, Measure.restrict_univ]
  have hinner : ∀ x : E,
      (∫⁻ y : E, ‖u (x - h) - u (y - h)‖ₑ ^ p /
        ‖x - y‖ₑ ^ ((Module.finrank ℝ E : ℝ) + p * s) ∂(volume : Measure E)) =
      ∫⁻ w : E, ‖u (x - h) - u w‖ₑ ^ p /
        ‖(x - h) - w‖ₑ ^ ((Module.finrank ℝ E : ℝ) + p * s) ∂(volume : Measure E) := fun x ↦ by
    rw [show (fun y : E ↦ ‖u (x - h) - u (y - h)‖ₑ ^ p /
        ‖x - y‖ₑ ^ ((Module.finrank ℝ E : ℝ) + p * s)) = fun y : E ↦
          ‖u (x - h) - u (y - h)‖ₑ ^ p /
            ‖(x - h) - (y - h)‖ₑ ^ ((Module.finrank ℝ E : ℝ) + p * s) from
      funext fun y ↦ by rw [sub_sub_sub_cancel_right]]
    exact lintegral_sub_right_eq_self (μ := (volume : Measure E)) (fun w : E ↦
      ‖u (x - h) - u w‖ₑ ^ p / ‖(x - h) - w‖ₑ ^ ((Module.finrank ℝ E : ℝ) + p * s)) h
  simp_rw [hinner]
  exact lintegral_sub_right_eq_self (μ := (volume : Measure E)) (fun v : E ↦
    ∫⁻ w : E, ‖u v - u w‖ₑ ^ p / ‖v - w‖ₑ ^ ((Module.finrank ℝ E : ℝ) + p * s)
      ∂(volume : Measure E)) h

/-- Whole-space `W^{s,p}(E)` norm is invariant under right translations `x ↦ u (x - h)`. -/
theorem wspNorm_comp_sub_right (p s : ℝ) (u : E → ℝ) (h : E) :
    wspNorm p s Set.univ (fun x ↦ u (x - h)) = wspNorm p s Set.univ u := by
  rw [wspNorm_def, wspNorm_def, Measure.restrict_univ, gagliardoEnergy_comp_sub_right,
    lintegral_sub_right_eq_self (μ := (volume : Measure E)) (fun x : E ↦ ‖u x‖ₑ ^ p) h]

/-- Whole-space `W^{s,p}(E)` membership is invariant under right translations `x ↦ u (x - h)`. -/
theorem memWsp_comp_sub_right {p s : ℝ} {u : E → ℝ} (hu : MemWsp p s Set.univ u) (h : E) :
    MemWsp p s Set.univ (fun x ↦ u (x - h)) := by
  refine (memWsp_iff _ _ _ _).mpr ⟨?_, ?_⟩
  · rw [Measure.restrict_univ]
    exact (memLp_univ_of_memWsp hu).comp_measurePreserving
      (measurePreserving_sub_right (volume : Measure E) h)
  · rw [gagliardoEnergy_comp_sub_right]; exact hu.gagliardoEnergy_ne_top

private lemma tendsto_wspNorm_univ_zero_of_lintegral_and_gagliardoEnergy {ι : Type*}
    {l : Filter ι} {p : ℝ} (hp : 0 < p) {s : ℝ} {f : ι → E → ℝ} :
    (Tendsto (fun i ↦ ∫⁻ x : E, ‖f i x‖ₑ ^ p ∂(volume : Measure E)) l (𝓝 0) ∧
      Tendsto (fun i ↦ gagliardoEnergy p s Set.univ (f i)) l (𝓝 0)) →
      Tendsto (fun i ↦ wspNorm p s Set.univ (f i)) l (𝓝 0) := by
  rintro ⟨hlp, hg⟩
  have htoReal : Tendsto (fun i ↦ ((∫⁻ x : E, ‖f i x‖ₑ ^ p ∂(volume : Measure E)) +
      gagliardoEnergy p s Set.univ (f i)).toReal) l (𝓝 0) := by
    simpa only [Function.comp_def, ENNReal.toReal_zero] using
      (ENNReal.tendsto_toReal ENNReal.zero_ne_top).comp (by simpa using hlp.add hg)
  have hrpow := ((Real.continuous_rpow_const (one_div_nonneg.mpr hp.le)).tendsto 0).comp htoReal
  rw [Real.zero_rpow (one_div_pos.mpr hp).ne'] at hrpow
  exact hrpow.congr fun i ↦ by rw [Function.comp_apply, wspNorm_def, Measure.restrict_univ]

/-- **Translation continuity in `W^{s,p}(E)`.** For `1 ≤ p` and `u ∈ W^{s,p}(E)`,
`wspNorm p s Set.univ (fun x ↦ u (x - h) - u x) → 0` as `h → 0` in `E`. -/
theorem tendsto_wspNorm_comp_sub_sub {p s : ℝ} (hp : 1 ≤ p) {u : E → ℝ}
    (hu : MemWsp p s Set.univ u) :
    Tendsto (fun h : E ↦ wspNorm p s Set.univ (fun x ↦ u (x - h) - u x)) (𝓝 0) (𝓝 0) := by
  have hp_pos : 0 < p := zero_lt_one.trans_le hp
  set q : ℝ≥0∞ := ENNReal.ofReal p
  have hq0 : q ≠ 0 := (ENNReal.ofReal_pos.mpr hp_pos).ne'
  have hqt : q ≠ ∞ := ENNReal.ofReal_ne_top
  have hto : q.toReal = p := ENNReal.toReal_ofReal hp_pos.le
  have hu_lp := memLp_univ_of_memWsp hu
  refine tendsto_wspNorm_univ_zero_of_lintegral_and_gagliardoEnergy hp_pos ⟨?_, ?_⟩
  · have he := (hu_lp.tendsto_eLpNorm_comp_add_sub hqt).comp
      (show Tendsto (fun h : E ↦ -h) (𝓝 0) (𝓝 0) by simpa using continuous_neg.tendsto (0 : E))
    have hpow : Tendsto (fun h : E ↦
        eLpNorm (fun x ↦ u (x + -h) - u x) q (volume : Measure E) ^ p) (𝓝 0) (𝓝 0) := by
      simpa only [Function.comp_def, ENNReal.zero_rpow_of_pos hp_pos] using
        ((ENNReal.continuous_rpow_const (y := p)).tendsto 0).comp he
    refine hpow.congr fun h ↦ ?_
    have hm : AEStronglyMeasurable (fun x : E ↦ u (x - h) - u x) (volume : Measure E) :=
      (hu_lp.aestronglyMeasurable.comp_measurePreserving
        (measurePreserving_sub_right (volume : Measure E) h)).sub hu_lp.aestronglyMeasurable
    simp only [← sub_eq_add_neg]
    rw [eLpNorm_eq_lintegral_rpow_eNorm_toReal hq0 hqt hm, hto, ← ENNReal.rpow_mul,
      one_div_mul_cancel hp_pos.ne', ENNReal.rpow_one]
  · have hdiag : Tendsto (fun h : E ↦ (-h, -h)) (𝓝 0) (𝓝 (0 : E × E)) := by
      simpa only [Prod.mk_zero_zero, neg_zero] using
        (continuous_neg.prodMk continuous_neg).tendsto (0 : E)
    have heU := ((memLp_gagliardoQuotient hp_pos hu).tendsto_eLpNorm_comp_add_sub hqt).comp
      hdiag
    have hpowU : Tendsto (fun h : E ↦
        eLpNorm (fun z : E × E ↦ gagliardoQuotient p s u (z + (-h, -h)) -
          gagliardoQuotient p s u z) q ((volume : Measure E).prod (volume : Measure E)) ^ p)
        (𝓝 0) (𝓝 0) := by
      simpa only [Function.comp_def, ENNReal.zero_rpow_of_pos hp_pos] using
        ((ENNReal.continuous_rpow_const (y := p)).tendsto 0).comp heU
    refine hpowU.congr fun h ↦ ?_
    have hq_eq : (fun z : E × E ↦ gagliardoQuotient p s u (z + (-h, -h)) -
        gagliardoQuotient p s u z) = gagliardoQuotient p s (fun x ↦ u (x - h) - u x) := by
      ext ⟨x, y⟩
      simp only [gagliardoQuotient, Prod.fst_add, Prod.snd_add, ← sub_eq_add_neg,
        sub_sub_sub_cancel_right, ← sub_div]; ring_nf
    have hm : AEStronglyMeasurable (fun x : E ↦ u (x - h) - u x) (volume : Measure E) :=
      (hu_lp.aestronglyMeasurable.comp_measurePreserving
        (measurePreserving_sub_right (volume : Measure E) h)).sub hu_lp.aestronglyMeasurable
    have hmU := aestronglyMeasurable_gagliardoQuotient (p := p) (s := s) hm
    rw [hq_eq, eLpNorm_eq_lintegral_rpow_eNorm_toReal hq0 hqt hmU, hto, ← ENNReal.rpow_mul,
      one_div_mul_cancel hp_pos.ne', ENNReal.rpow_one,
      lintegral_enorm_gagliardoQuotient_rpow hp_pos hm]

/-! ### Smooth compactly supported multipliers and test functions in `W^{s,p}(E)` -/

/-- **Smooth compactly supported multiplier stability in `W^{s,p}(E)`.** If `1 ≤ p`, `0 < s < 1`,
`u ∈ W^{s,p}(E)`, and `ψ ∈ C_c^∞(E)`, then `x ↦ ψ x * u x` belongs to `W^{s,p}(E)`. -/
theorem memWsp_mul_of_contDiff_hasCompactSupport {p s : ℝ} (hp : 1 ≤ p) (hs0 : 0 < s)
    (hs1 : s < 1) {u ψ : E → ℝ} (hu : MemWsp p s Set.univ u) (hψ : ContDiff ℝ (⊤ : ℕ∞) ψ)
    (hψc : HasCompactSupport ψ) : MemWsp p s Set.univ (fun x ↦ ψ x * u x) := by
  set μ : Measure E := volume
  have hp_pos : 0 < p := zero_lt_one.trans_le hp
  have hp0 : ENNReal.ofReal p ≠ 0 := (ENNReal.ofReal_pos.mpr hp_pos).ne'
  obtain ⟨M₀, hM₀⟩ := hψc.exists_bound_of_continuous hψ.continuous
  set M : ℝ := max M₀ 0
  have hψ_le : ∀ x, ‖ψ x‖ ≤ M := fun x ↦ (hM₀ x).trans (le_max_left _ _)
  have hu_lp := memLp_univ_of_memWsp hu
  have hlp : MemLp (fun x ↦ ψ x * u x) (ENNReal.ofReal p) (μ.restrict Set.univ) := by
    rw [Measure.restrict_univ, memLp_iff_eLpNorm_of_ne_zero hp0]
    refine (eLpNorm_le_mul_eLpNorm_of_ae_le_mul'' (ENNReal.ofReal p) (c := ENNReal.ofReal M)
      (hψ.continuous.aestronglyMeasurable.mul hu_lp.aestronglyMeasurable)
      (.of_forall fun x ↦ ?_)).trans_lt
        (ENNReal.mul_lt_top ENNReal.ofReal_lt_top hu_lp.eLpNorm_lt_top)
    simp only [Pi.mul_apply, eNorm_mul]; gcongr
    rw [← ofReal_norm]; exact ENNReal.ofReal_le_ofReal (hψ_le x)
  by_cases hE : Nontrivial E
  · obtain ⟨K, hK⟩ := hψ.lipschitzWith_of_hasCompactSupport hψc (by simp)
    refine (memWsp_iff _ _ _ _).mpr ⟨hlp, ?_⟩
    set α : ℝ := (Module.finrank ℝ E : ℝ) + p * s
    set I₁ : ℝ≥0∞ := ∫⁻ h in closedBall (0 : E) 1, ‖h‖ₑ ^ (p - α) ∂μ
    set I₂ : ℝ≥0∞ := ∫⁻ h in (closedBall (0 : E) 1)ᶜ, ‖h‖ₑ ^ (-α) ∂μ
    have hI₁_lt : I₁ < ⊤ := by
      have hexp : -(Module.finrank ℝ E : ℝ) < p - α := by simp only [α]; nlinarith
      rw [show I₁ = ∫⁻ h in closedBall (0 : E) 1, ‖(0 : E) - h‖ₑ ^ (p - α) ∂μ from
        lintegral_congr fun h ↦ by simp [zero_sub],
        setLIntegral_closedBall_enorm_sub_rpow (E := E) (mu := μ) hexp zero_le_one 0]
      exact ENNReal.ofReal_lt_top
    have hI₂_lt : I₂ < ⊤ := by
      have hint : IntegrableOn (fun h : E ↦ ‖h‖ ^ (-α)) (closedBall (0 : E) 1)ᶜ μ :=
        (integrableOn_norm_rpow_compl_closedBall_iff (E := E) (mu := μ) zero_lt_one).mpr
          (by simp only [α]; nlinarith)
      have hlt : ∫⁻ h in (closedBall (0 : E) 1)ᶜ, ENNReal.ofReal (‖h‖ ^ (-α)) ∂μ < ⊤ := by
        rw [← ofReal_integral_eq_lintegral_ofReal hint
          (ae_of_all _ fun h ↦ Real.rpow_nonneg (norm_nonneg h) _)]; exact ENNReal.ofReal_lt_top
      refine (lintegral_congr_ae ?_).trans_lt hlt
      filter_upwards [ae_restrict_mem isClosed_closedBall.measurableSet.compl] with h hh
      have hh0 : 0 < ‖h‖ := zero_lt_one.trans (by simpa [mem_closedBall_zero_iff] using hh)
      rw [← ofReal_norm, ENNReal.ofReal_rpow_of_pos hh0]
    set Cψ : ℝ≥0∞ := ENNReal.ofReal (K : ℝ) ^ p * I₁ + ENNReal.ofReal (2 * M) ^ p * I₂
    have hCψ_ne : Cψ ≠ ⊤ := ENNReal.add_ne_top.mpr
      ⟨ENNReal.mul_ne_top (ENNReal.rpow_ne_top_of_nonneg hp_pos.le ENNReal.ofReal_ne_top)
        hI₁_lt.ne,
        ENNReal.mul_ne_top
          (ENNReal.rpow_ne_top_of_nonneg hp_pos.le ENNReal.ofReal_ne_top) hI₂_lt.ne⟩
    have hslice_ψ : ∀ x : E, (∫⁻ y : E, ‖gagliardoQuotient p s ψ (x, y)‖ₑ ^ p ∂μ) ≤ Cψ :=
      fun x ↦ by
        simp_rw [enorm_gagliardoQuotient_rpow hp_pos s ψ]
        rw [← lintegral_add_left_eq_self (μ := μ) (fun y : E ↦ ‖ψ x - ψ y‖ₑ ^ p / ‖x - y‖ₑ ^ α) x,
          show (∫⁻ h : E, ‖ψ x - ψ (x + h)‖ₑ ^ p / ‖x - (x + h)‖ₑ ^ α ∂μ) =
            ∫⁻ h : E, ‖ψ x - ψ (x + h)‖ₑ ^ p / ‖h‖ₑ ^ α ∂μ from
            lintegral_congr fun h ↦ by simp only [sub_add_cancel_left, eNorm_neg],
          ← lintegral_add_compl _ (isClosed_closedBall (x := (0 : E)) (ε := 1)).measurableSet]
        refine add_le_add ?_ ?_
        · refine (lintegral_mono_ae ?_).trans_eq (lintegral_const_mul' _ _
            (ENNReal.rpow_ne_top_of_nonneg hp_pos.le ENNReal.ofReal_ne_top))
          filter_upwards [ae_restrict_of_ae (compl_mem_ae_iff.mpr
            (measure_singleton (μ := μ) (0 : E)))] with h hh0
          have hlip : ‖ψ x - ψ (x + h)‖ₑ ≤ ENNReal.ofReal (K : ℝ) * ‖h‖ₑ := by
            rw [Real.eNorm_eq_ofReal_abs, ← ofReal_norm, ← ENNReal.ofReal_mul K.coe_nonneg]
            exact ENNReal.ofReal_le_ofReal
              (by simpa [Real.dist_eq, dist_eq_norm, sub_add_cancel_left] using
                hK.dist_le_mul x (x + h))
          exact (ENNReal.div_le_div_right (ENNReal.rpow_le_rpow hlip hp_pos.le) _).trans_eq (by
            rw [ENNReal.mul_rpow_of_nonneg _ _ hp_pos.le, div_eq_mul_inv, mul_assoc,
              ← ENNReal.rpow_neg, ← ENNReal.rpow_add _ _ (by simpa using hh0) eNorm_lt_top.ne,
              sub_eq_add_neg])
        · refine (lintegral_mono fun h ↦ ?_).trans_eq (lintegral_const_mul' _ _
            (ENNReal.rpow_ne_top_of_nonneg hp_pos.le ENNReal.ofReal_ne_top))
          have hbd : ‖ψ x - ψ (x + h)‖ₑ ≤ ENNReal.ofReal (2 * M) := by
            rw [Real.eNorm_eq_ofReal_abs]; refine ENNReal.ofReal_le_ofReal ((abs_sub _ _).trans ?_)
            have h1 : |ψ x| ≤ M := by simpa [Real.norm_eq_abs] using hψ_le x
            have h2 : |ψ (x + h)| ≤ M := by simpa [Real.norm_eq_abs] using hψ_le (x + h)
            linarith
          exact (ENNReal.div_le_div_right (ENNReal.rpow_le_rpow hbd hp_pos.le) _).trans_eq
            (by rw [div_eq_mul_inv, ← ENNReal.rpow_neg])
    have hU := memLp_gagliardoQuotient hp_pos hu
    have hterm1 : MemLp (fun z : E × E ↦ ψ z.2 * gagliardoQuotient p s u z)
        (ENNReal.ofReal p) (μ.prod μ) := by
      rw [memLp_iff_eLpNorm_of_ne_zero hp0]
      have hsm :=
        (hψ.continuous.comp continuous_snd).aestronglyMeasurable.mul hU.aestronglyMeasurable
      refine (eLpNorm_le_mul_eLpNorm_of_ae_le_mul'' (ENNReal.ofReal p) (c := ENNReal.ofReal M) hsm
        (.of_forall fun z ↦ ?_)).trans_lt
          (ENNReal.mul_lt_top ENNReal.ofReal_lt_top hU.eLpNorm_lt_top)
      simp only [Pi.mul_apply, Function.comp_apply, eNorm_mul]; gcongr
      rw [← ofReal_norm]; exact ENNReal.ofReal_le_ofReal (hψ_le z.2)
    have hterm2 : MemLp (fun z : E × E ↦ u z.1 * gagliardoQuotient p s ψ z)
        (ENNReal.ofReal p) (μ.prod μ) := by
      have hsm : AEStronglyMeasurable (fun z : E × E ↦ u z.1 * gagliardoQuotient p s ψ z)
          (μ.prod μ) := hu_lp.aestronglyMeasurable.comp_fst.mul
        (aestronglyMeasurable_gagliardoQuotient (p := p) (s := s)
          hψ.continuous.aestronglyMeasurable)
      rw [memLp_iff_eLpNorm_of_ne_zero hp0,
        eLpNorm_eq_lintegral_rpow_eNorm_toReal hp0 ENNReal.ofReal_ne_top hsm,
        ENNReal.toReal_ofReal hp_pos.le]
      refine ENNReal.rpow_lt_top_of_nonneg (one_div_nonneg.mpr hp_pos.le) ?_
      rw [lintegral_prod _ (hsm.eNorm.pow_const p)]
      have hle : (∫⁻ x : E, ∫⁻ y : E, ‖u x * gagliardoQuotient p s ψ (x, y)‖ₑ ^ p ∂μ ∂μ) ≤
          (∫⁻ x : E, ‖u x‖ₑ ^ p ∂μ) * Cψ := by
        rw [← lintegral_mul_const'' _ (hu_lp.aestronglyMeasurable.eNorm.pow_const p)]
        refine lintegral_mono fun x ↦ ?_
        simp_rw [eNorm_mul, ENNReal.mul_rpow_of_nonneg _ _ hp_pos.le]
        rw [lintegral_const_mul' _ _ (ENNReal.rpow_ne_top_of_nonneg hp_pos.le eNorm_lt_top.ne)]
        exact mul_le_mul_right (hslice_ψ x) _
      exact ne_top_of_le_ne_top
        (ENNReal.mul_ne_top (lintegral_enorm_rpow_ne_top_of_memWsp hp_pos hu) hCψ_ne) hle
    have hsum_lp := hterm1.add hterm2
    have hq_eq : gagliardoQuotient p s (fun x ↦ ψ x * u x) =
        (fun z : E × E ↦ ψ z.2 * gagliardoQuotient p s u z) +
          fun z : E × E ↦ u z.1 * gagliardoQuotient p s ψ z := by
      ext ⟨x, y⟩; simp only [gagliardoQuotient, Pi.add_apply]; ring
    rw [← hq_eq] at hsum_lp
    have hv : eLpNorm (gagliardoQuotient p s (fun x ↦ ψ x * u x)) (ENNReal.ofReal p)
        (μ.prod μ) < ⊤ := hsum_lp.eLpNorm_lt_top
    have hprod_sm : AEStronglyMeasurable (fun x ↦ ψ x * u x) μ := by
      rw [← Measure.restrict_univ (μ := μ)]; exact hlp.aestronglyMeasurable
    rw [eLpNorm_eq_lintegral_rpow_eNorm_toReal hp0 ENNReal.ofReal_ne_top
      (aestronglyMeasurable_gagliardoQuotient hprod_sm), ENNReal.toReal_ofReal hp_pos.le,
      lintegral_enorm_gagliardoQuotient_rpow hp_pos hprod_sm] at hv
    intro ht; rw [ht, ENNReal.top_rpow_of_pos (one_div_pos.mpr hp_pos)] at hv; exact lt_irrefl ⊤ hv
  · have hsub : Subsingleton E := not_nontrivial_iff_subsingleton.mp hE
    refine (memWsp_iff _ _ _ _).mpr ⟨hlp, ?_⟩
    have hzero : gagliardoEnergy p s Set.univ (fun x ↦ ψ x * u x) = 0 := by
      rw [gagliardoEnergy_def]
      have hinner : ∀ x : E, ∫⁻ y : E, ‖ψ x * u x - ψ y * u y‖ₑ ^ p /
          ‖x - y‖ₑ ^ ((Module.finrank ℝ E : ℝ) + p * s) ∂(volume.restrict Set.univ) = 0 :=
        fun x ↦ by
        rw [show (fun y : E ↦ ‖ψ x * u x - ψ y * u y‖ₑ ^ p /
            ‖x - y‖ₑ ^ ((Module.finrank ℝ E : ℝ) + p * s)) = fun _ ↦ 0 from funext fun y ↦ by
          rw [hsub.elim x y, sub_self, eNorm_zero, ENNReal.zero_rpow_of_pos hp_pos,
            ENNReal.zero_div], lintegral_zero]
      simp_rw [hinner, lintegral_zero]
    rw [hzero]; exact ENNReal.zero_ne_top

/-- Every test function `φ ∈ C_c^∞(E)` belongs to `W^{s,p}(E)` (`[Nontrivial E]`, `1 ≤ p`,
`0 < s < 1`). -/
theorem memWsp_univ_of_contDiff_hasCompactSupport [Nontrivial E] {p s : ℝ} (hp : 1 ≤ p)
    (hs0 : 0 < s) (hs1 : s < 1) {φ : E → ℝ} (hφ : ContDiff ℝ (⊤ : ℕ∞) φ)
    (hφc : HasCompactSupport φ) : MemWsp p s Set.univ φ := by
  have hfact : Fact (1 ≤ ENNReal.ofReal p) :=
    ⟨by rw [← ENNReal.ofReal_one]; exact ENNReal.ofReal_le_ofReal hp⟩
  let φt : 𝓓((⊤ : Opens E), ℝ) := ⟨φ, hφ, hφc, Set.subset_univ _⟩
  have hmem := W1p.memWsp_top (E := E) (p := ENNReal.ofReal p) ENNReal.ofReal_ne_top hs0 hs1
    (W1p.ofTestFunctionₗ (volume : Measure E) ⊤ (ENNReal.ofReal p) φt)
  rw [ENNReal.toReal_ofReal (zero_le_one.trans hp)] at hmem
  exact hmem.congr_ae (W1p.value_ofTestFunctionₗ_ae (mu := (volume : Measure E))
    (Omega := (⊤ : Opens E)) (p := ENNReal.ofReal p) φt)

/-! ### Smooth normalized bump-convolution mollification in `W^{s,p}(E)` -/

private lemma convolution_normed_congr_ae (ρ : ContDiffBump (0 : E)) {u v : E → ℝ}
    (huv : u =ᵐ[(volume : Measure E)] v) :
    ρ.normed (volume : Measure E) ⋆[lsmul ℝ ℝ, (volume : Measure E)] u =
      ρ.normed (volume : Measure E) ⋆[lsmul ℝ ℝ, (volume : Measure E)] v := funext fun x ↦ by
  rw [convolution_def, convolution_def]; refine integral_congr_ae ?_
  filter_upwards [(Measure.measurePreserving_sub_left (volume : Measure E) x
    ).quasiMeasurePreserving.ae_eq_comp huv] with t ht
  simp only [Function.comp_apply] at ht; rw [ht]

private lemma lintegral_ofReal_normed (ρ : ContDiffBump (0 : E)) :
    ∫⁻ t : E, ENNReal.ofReal (ρ.normed (volume : Measure E) t) ∂(volume : Measure E) = 1 := by
  set μ : Measure E := volume
  rw [← ofReal_integral_eq_lintegral_ofReal ρ.integrable_normed (ae_of_all _ ρ.nonneg_normed),
    ρ.integral_normed, ENNReal.ofReal_one]

private lemma gagliardoEnergy_normed_convolution_sub_le {p : ℝ} (hp : 1 ≤ p) (s : ℝ)
    (ρ : ContDiffBump (0 : E)) {u : E → ℝ} (hu : MemWsp p s Set.univ u) :
    gagliardoEnergy p s Set.univ
        (fun x ↦ (ρ.normed (volume : Measure E) ⋆[lsmul ℝ ℝ, (volume : Measure E)] u) x - u x) ≤
      ∫⁻ t : E, ENNReal.ofReal (ρ.normed (volume : Measure E) t) *
        gagliardoEnergy p s Set.univ (fun x ↦ u (x - t) - u x) ∂(volume : Measure E) := by
  set μ : Measure E := volume
  have hp_pos : 0 < p := zero_lt_one.trans_le hp
  have hq1 : (1 : ℝ≥0∞) ≤ ENNReal.ofReal p := by
    rw [← ENNReal.ofReal_one]; exact ENNReal.ofReal_le_ofReal hp
  have hu_lp := memLp_univ_of_memWsp hu
  have hu_eq : u =ᵐ[μ] hu_lp.aestronglyMeasurable.aemeasurable.mk u :=
    hu_lp.aestronglyMeasurable.aemeasurable.ae_eq_mk
  set u' : E → ℝ := hu_lp.aestronglyMeasurable.aemeasurable.mk u
  have hu'_m : Measurable u' := hu_lp.aestronglyMeasurable.aemeasurable.measurable_mk
  have hu'_loc : LocallyIntegrable u' μ := (hu_lp.ae_eq hu_eq).locallyIntegrable hq1
  set k : E → ℝ := ρ.normed μ
  have hconv_eq := congrFun (convolution_normed_congr_ae ρ hu_eq)
  rw [gagliardoEnergy_congr_ae
    (show (fun x ↦ (k ⋆[lsmul ℝ ℝ, μ] u) x - u x) =ᵐ[μ.restrict Set.univ]
      fun x ↦ (k ⋆[lsmul ℝ ℝ, μ] u') x - u' x by
        rw [Measure.restrict_univ]; exact hu_eq.mono fun x hx ↦ by dsimp only; rw [hconv_eq x, hx])]
  have hrhs_eq : ∀ t : E, gagliardoEnergy p s Set.univ (fun x ↦ u (x - t) - u x) =
      gagliardoEnergy p s Set.univ (fun x ↦ u' (x - t) - u' x) := fun t ↦ by
    refine gagliardoEnergy_congr_ae ?_; rw [Measure.restrict_univ]
    filter_upwards [hu_eq, (measurePreserving_sub_right μ t).quasiMeasurePreserving.ae_eq_comp
      hu_eq] with x hx1 hx2
    dsimp only [Function.comp_apply] at hx2 ⊢; rw [hx1, hx2]
  simp_rw [hrhs_eq]
  have hk_m : Measurable (fun t ↦ ENNReal.ofReal (k t)) :=
    ρ.continuous_normed.measurable.ennreal_ofReal
  set ν : Measure E := μ.withDensity fun t ↦ ENNReal.ofReal (k t)
  have hν_univ : ν Set.univ = 1 := by
    rw [withDensity_apply _ MeasurableSet.univ, Measure.restrict_univ]
    exact lintegral_ofReal_normed ρ
  have hpt : ∀ x y : E,
      ‖((k ⋆[lsmul ℝ ℝ, μ] u') x - u' x) - ((k ⋆[lsmul ℝ ℝ, μ] u') y - u' y)‖ₑ ^ p ≤
        ∫⁻ t : E, ENNReal.ofReal (k t) * ‖(u' (x - t) - u' x) - (u' (y - t) - u' y)‖ₑ ^ p ∂μ :=
    fun x y ↦ by
      set g : E → ℝ := fun t ↦ (u' (x - t) - u' x) - (u' (y - t) - u' y)
      have hg_m : Measurable g :=
        ((hu'_m.comp (measurable_const.sub measurable_id)).sub measurable_const).sub
          ((hu'_m.comp (measurable_const.sub measurable_id)).sub measurable_const)
      have hi1 : Integrable (fun t : E ↦ k t • u' (x - t)) μ :=
        ((ρ.hasCompactSupport_normed (μ := μ)).convolutionExists_left
          (lsmul ℝ ℝ) ρ.continuous_normed hu'_loc x).integrable
      have hi2 : Integrable (fun t : E ↦ k t • u' (y - t)) μ :=
        ((ρ.hasCompactSupport_normed (μ := μ)).convolutionExists_left
          (lsmul ℝ ℝ) ρ.continuous_normed hu'_loc y).integrable
      have hi3 : Integrable (fun t : E ↦ k t • (u' x - u' y)) μ :=
        ρ.integrable_normed.smul_const (u' x - u' y)
      have hi12 : Integrable (fun t : E ↦ k t • u' (x - t) - k t • u' (y - t)) μ := hi1.sub hi2
      have hid : ((k ⋆[lsmul ℝ ℝ, μ] u') x - u' x) - ((k ⋆[lsmul ℝ ℝ, μ] u') y - u' y) =
          ∫ t : E, k t • g t ∂μ := by
        simp_rw [show ∀ t : E, k t • g t =
          (k t • u' (x - t) - k t • u' (y - t)) - k t • (u' x - u' y) from fun t ↦ by
            simp only [g, smul_eq_mul]; ring]
        rw [integral_sub hi12 hi3, integral_sub hi1 hi2, integral_smul_const, ρ.integral_normed,
          one_smul]
        simp only [convolution_def, lsmul_apply, smul_eq_mul, k]; ring
      have h1 : ‖∫ t : E, k t • g t ∂μ‖ₑ ≤ ∫⁻ t : E, ‖g t‖ₑ ∂ν := by
        refine (eNorm_integral_le_lintegral_eNorm _).trans_eq ?_
        rw [lintegral_withDensity_eq_lintegral_mul _ hk_m hg_m.eNorm]
        exact lintegral_congr fun t ↦ by
          rw [Pi.mul_apply, eNorm_smul, Real.eNorm_eq_ofReal_abs,
            abs_of_nonneg (ρ.nonneg_normed t)]
      rw [hid]
      exact (ENNReal.rpow_le_rpow h1 hp_pos.le).trans
        ((rpow_lintegral_le_measure_univ_rpow_mul hp).trans_eq (by
          rw [hν_univ, ENNReal.one_rpow, one_mul,
            lintegral_withDensity_eq_lintegral_mul _ hk_m (hg_m.eNorm.pow_const p)]; rfl))
  set α : ℝ := (Module.finrank ℝ E : ℝ) + p * s
  rw [gagliardoEnergy_def, Measure.restrict_univ]
  have hdiv : ∀ x y : E,
      ‖((k ⋆[lsmul ℝ ℝ, μ] u') x - u' x) - ((k ⋆[lsmul ℝ ℝ, μ] u') y - u' y)‖ₑ ^ p /
          ‖x - y‖ₑ ^ α ≤
        ∫⁻ t : E, ENNReal.ofReal (k t) *
          (‖(u' (x - t) - u' x) - (u' (y - t) - u' y)‖ₑ ^ p / ‖x - y‖ₑ ^ α) ∂μ := fun x y ↦ by
    refine (ENNReal.div_le_div_right (hpt x y) _).trans_eq ?_
    simp_rw [div_eq_mul_inv]
    have hm : Measurable (fun t : E ↦
        ENNReal.ofReal (k t) * ‖(u' (x - t) - u' x) - (u' (y - t) - u' y)‖ₑ ^ p) :=
      hk_m.mul (((((hu'_m.comp (measurable_const.sub measurable_id)).sub measurable_const).sub
        ((hu'_m.comp (measurable_const.sub measurable_id)).sub measurable_const)
          ).eNorm).pow_const p)
    rw [← lintegral_mul_const _ hm]; exact lintegral_congr fun t ↦ by rw [mul_assoc]
  have hjoint : Measurable (fun w : E × E × E ↦ ENNReal.ofReal (k w.2.2) *
      (‖(u' (w.1 - w.2.2) - u' w.1) - (u' (w.2.1 - w.2.2) - u' w.2.1)‖ₑ ^ p /
        ‖w.1 - w.2.1‖ₑ ^ α)) := by
    have hm1 : Measurable (fun w : E × E × E ↦ u' (w.1 - w.2.2)) :=
      hu'_m.comp (measurable_fst.sub (measurable_snd.comp measurable_snd))
    have hm3 : Measurable (fun w : E × E × E ↦ u' (w.2.1 - w.2.2)) :=
      hu'_m.comp ((measurable_fst.comp measurable_snd).sub (measurable_snd.comp measurable_snd))
    exact (hk_m.comp (measurable_snd.comp measurable_snd)).mul
      ((((((hm1.sub (hu'_m.comp measurable_fst)).sub
        (hm3.sub (hu'_m.comp (measurable_fst.comp measurable_snd)))).eNorm).pow_const p)).div
        (((measurable_fst.sub (measurable_fst.comp measurable_snd)).eNorm).pow_const α))
  calc ∫⁻ x : E, ∫⁻ y : E,
        ‖((k ⋆[lsmul ℝ ℝ, μ] u') x - u' x) - ((k ⋆[lsmul ℝ ℝ, μ] u') y - u' y)‖ₑ ^ p /
          ‖x - y‖ₑ ^ α ∂μ ∂μ
      ≤ ∫⁻ x : E, ∫⁻ y : E, ∫⁻ t : E, ENNReal.ofReal (k t) *
          (‖(u' (x - t) - u' x) - (u' (y - t) - u' y)‖ₑ ^ p / ‖x - y‖ₑ ^ α) ∂μ ∂μ ∂μ :=
        lintegral_mono fun x ↦ lintegral_mono fun y ↦ hdiv x y
    _ = ∫⁻ x : E, ∫⁻ t : E, ∫⁻ y : E, ENNReal.ofReal (k t) *
          (‖(u' (x - t) - u' x) - (u' (y - t) - u' y)‖ₑ ^ p / ‖x - y‖ₑ ^ α) ∂μ ∂μ ∂μ :=
        lintegral_congr fun x ↦ lintegral_lintegral_swap
          (hjoint.comp (measurable_const.prodMk measurable_id)).aemeasurable
    _ = ∫⁻ t : E, ∫⁻ x : E, ∫⁻ y : E, ENNReal.ofReal (k t) *
          (‖(u' (x - t) - u' x) - (u' (y - t) - u' y)‖ₑ ^ p / ‖x - y‖ₑ ^ α) ∂μ ∂μ ∂μ := by
        have hswap : Measurable (fun z : (E × E) × E ↦ (z.1.1, z.2, z.1.2)) :=
          (measurable_fst.comp measurable_fst).prodMk
            (measurable_snd.prodMk (measurable_snd.comp measurable_fst))
        exact lintegral_lintegral_swap (hjoint.comp hswap).lintegral_prod_right'.aemeasurable
    _ = ∫⁻ t : E, ENNReal.ofReal (k t) *
          gagliardoEnergy p s Set.univ (fun x ↦ u' (x - t) - u' x) ∂μ := by
        refine lintegral_congr fun t ↦ ?_
        rw [gagliardoEnergy_def, Measure.restrict_univ,
          ← lintegral_const_mul' _ _ ENNReal.ofReal_ne_top]
        exact lintegral_congr fun x ↦ by rw [← lintegral_const_mul' _ _ ENNReal.ofReal_ne_top]

/-- Convolution of `u ∈ W^{s,p}(E)` (`1 ≤ p`) with a normalized smooth bump lies in `W^{s,p}(E)`. -/
theorem memWsp_normed_convolution {p s : ℝ} (hp : 1 ≤ p) (ρ : ContDiffBump (0 : E))
    {u : E → ℝ} (hu : MemWsp p s Set.univ u) :
    MemWsp p s Set.univ (ρ.normed (volume : Measure E) ⋆[lsmul ℝ ℝ, (volume : Measure E)] u) := by
  set μ : Measure E := volume
  have hp_pos : 0 < p := zero_lt_one.trans_le hp
  set q : ℝ≥0∞ := ENNReal.ofReal p
  have hfact : Fact (1 ≤ q) := ⟨by rw [← ENNReal.ofReal_one]; exact ENNReal.ofReal_le_ofReal hp⟩
  have hu_lp := memLp_univ_of_memWsp hu
  have hconv_lp : MemLp (ρ.normed μ ⋆[lsmul ℝ ℝ, μ] u) q (μ.restrict Set.univ) := by
    rw [Measure.restrict_univ, memLp_iff_eLpNorm_of_pos (ENNReal.ofReal_pos.mpr hp_pos)]
    exact (eLpNorm_normed_convolution_le ENNReal.ofReal_ne_top ρ hu_lp).trans_lt
      hu_lp.eLpNorm_lt_top
  have hdiff_g : gagliardoEnergy p s Set.univ
      (fun x ↦ (ρ.normed μ ⋆[lsmul ℝ ℝ, μ] u) x - u x) ≠ ⊤ := by
    refine ne_top_of_le_ne_top ?_ (gagliardoEnergy_normed_convolution_sub_le hp s ρ hu)
    have hbd : ∀ t : E, gagliardoEnergy p s Set.univ (fun x ↦ u (x - t) - u x) ≤
        (2 : ℝ≥0∞) ^ p * (2 * gagliardoEnergy p s Set.univ u) := fun t ↦ by
      have ht := memWsp_comp_sub_right hu t
      have hadd := gagliardoEnergy_add_le hp s Set.univ ht.memLp.aestronglyMeasurable.aemeasurable
        (v := -u)
      rw [gagliardoEnergy_neg, gagliardoEnergy_comp_sub_right, ← two_mul] at hadd; exact hadd
    refine ne_top_of_le_ne_top ?_ (lintegral_mono fun t ↦ mul_le_mul_right (hbd t) _)
    rw [lintegral_mul_const'' _ ρ.continuous_normed.measurable.ennreal_ofReal.aemeasurable,
      lintegral_ofReal_normed ρ, one_mul]
    exact ENNReal.mul_ne_top (ENNReal.rpow_ne_top_of_nonneg hp_pos.le (by norm_num))
      (ENNReal.mul_ne_top (by norm_num) hu.gagliardoEnergy_ne_top)
  have hsum := ((memWsp_iff _ _ _ _).mpr ⟨hconv_lp.sub hu.memLp, hdiff_g⟩).add hp hu
  rwa [sub_add_cancel] at hsum

/-- **Mollification converges in `W^{s,p}(E)`.** For `1 ≤ p`, `u ∈ W^{s,p}(E)`, and bumps
`ρ i : ContDiffBump (0 : E)` with `(ρ i).rOut → 0`, `(ρ i).normed volume ⋆ u → u` in `wspNorm`. -/
theorem tendsto_wspNorm_normed_convolution_sub {ι : Type*} {l : Filter ι} {p s : ℝ} (hp : 1 ≤ p)
    {ρ : ι → ContDiffBump (0 : E)} (hρ : Tendsto (fun i ↦ (ρ i).rOut) l (𝓝 0))
    {u : E → ℝ} (hu : MemWsp p s Set.univ u) :
    Tendsto (fun i ↦ wspNorm p s Set.univ
      (fun x ↦ ((ρ i).normed (volume : Measure E) ⋆[lsmul ℝ ℝ, (volume : Measure E)] u) x - u x))
      l (𝓝 0) := by
  set μ : Measure E := volume
  have hp_pos : 0 < p := zero_lt_one.trans_le hp
  set q : ℝ≥0∞ := ENNReal.ofReal p
  have hfact : Fact (1 ≤ q) := ⟨by rw [← ENNReal.ofReal_one]; exact ENNReal.ofReal_le_ofReal hp⟩
  refine tendsto_wspNorm_univ_zero_of_lintegral_and_gagliardoEnergy hp_pos ⟨?_, ?_⟩
  · have he := tendsto_eLpNorm_normed_convolution_sub ENNReal.ofReal_ne_top hρ
      (memLp_univ_of_memWsp hu)
    have hpow : Tendsto (fun i ↦ eLpNorm ((ρ i).normed μ ⋆[lsmul ℝ ℝ, μ] u - u) q μ ^ p)
        l (𝓝 0) := by
      simpa only [Function.comp_def, ENNReal.zero_rpow_of_pos hp_pos] using
        ((ENNReal.continuous_rpow_const (y := p)).tendsto 0).comp he
    refine hpow.congr fun i ↦ ?_
    have hm := (memLp_univ_of_memWsp ((memWsp_normed_convolution hp (ρ i) hu).sub hp hu)
      ).aestronglyMeasurable
    rw [eLpNorm_eq_lintegral_rpow_eNorm_toReal (ENNReal.ofReal_pos.mpr hp_pos).ne'
      ENNReal.ofReal_ne_top hm, ENNReal.toReal_ofReal hp_pos.le, ← ENNReal.rpow_mul,
      one_div_mul_cancel hp_pos.ne', ENNReal.rpow_one]; rfl
  · refine ENNReal.tendsto_nhds_zero.mpr fun ε hε ↦ ?_
    have hg_trans := (tendsto_lintegral_and_gagliardoEnergy_of_tendsto_wspNorm hp_pos
      (fun t : E ↦ (memWsp_comp_sub_right hu t).sub hp hu) (tendsto_wspNorm_comp_sub_sub hp hu)).2
    obtain ⟨δ, hδ, hδ_le⟩ := Metric.mem_nhds_iff.mp (hg_trans.eventually (Iic_mem_nhds hε))
    filter_upwards [hρ.eventually (gt_mem_nhds hδ)] with i hi
    refine (gagliardoEnergy_normed_convolution_sub_le hp s (ρ i) hu).trans ?_
    calc ∫⁻ t : E, ENNReal.ofReal ((ρ i).normed μ t) *
          gagliardoEnergy p s Set.univ (fun x ↦ u (x - t) - u x) ∂μ
        ≤ ∫⁻ t : E, ENNReal.ofReal ((ρ i).normed μ t) * ε ∂μ := lintegral_mono fun t ↦ by
          by_cases ht : (ρ i).normed μ t = 0
          · simp [ht]
          · have hball : t ∈ Metric.ball (0 : E) (ρ i).rOut :=
              (ρ i).support_normed_eq (μ := μ) ▸ Function.mem_support.mpr ht
            exact mul_le_mul_right (hδ_le (ball_subset_ball hi.le hball)) _
      _ = ε := by
          rw [lintegral_mul_const'' _
            (ρ i).continuous_normed.measurable.ennreal_ofReal.aemeasurable,
            lintegral_ofReal_normed (ρ i), one_mul]

/-- **Smooth mollification of compactly supported `W^{s,p}(E)` functions inside an open domain.**
If `u ∈ W^{s,p}(E)` (`1 ≤ p`) vanishes a.e. off a compact set `K ⊆ Ω` (`IsOpen Ω`), shrinking
bump convolutions `φ_k := (ρ k).normed volume ⋆ u` lie in `C_c^∞(Ω)`, preserve a.e. bounds
`|u| ≤ B`, and satisfy `wspNorm p s Set.univ (φ_k - u) → 0`. -/
theorem exists_shrinking_normed_convolution_tendsto_wspNorm {Ω K : Set E} (hΩ : IsOpen Ω)
    (hK : IsCompact K) (hKΩ : K ⊆ Ω) {p s : ℝ} (hp : 1 ≤ p) {u : E → ℝ}
    (hu : MemWsp p s Set.univ u) (huK : ∀ᵐ x ∂(volume : Measure E), x ∉ K → u x = 0) :
    ∃ ρ : ℕ → ContDiffBump (0 : E),
      Tendsto (fun k ↦ (ρ k).rOut) atTop (𝓝 0) ∧
      (∀ k,
        let φk := (ρ k).normed (volume : Measure E) ⋆[lsmul ℝ ℝ, (volume : Measure E)] u
        ContDiff ℝ (⊤ : ℕ∞) φk ∧ HasCompactSupport φk ∧ tsupport φk ⊆ Ω ∧
        MemWsp p s Set.univ φk ∧
        ∀ B : ℝ, 0 ≤ B → (∀ᵐ x ∂(volume : Measure E), |u x| ≤ B) → ∀ x, |φk x| ≤ B) ∧
      Tendsto (fun k ↦ wspNorm p s Set.univ
        (fun x ↦ ((ρ k).normed (volume : Measure E) ⋆[lsmul ℝ ℝ, (volume : Measure E)] u) x - u x))
        atTop (𝓝 0) := by
  set μ : Measure E := volume
  obtain ⟨δ, hδ, hδΩ⟩ := hK.exists_cthickening_subset_open hΩ hKΩ
  let ρ : ℕ → ContDiffBump (0 : E) := ContDiffBump.shrinking hδ
  have hρ_tendsto : Tendsto (fun k ↦ (ρ k).rOut) atTop (𝓝 0) :=
    ContDiffBump.tendsto_rOut_shrinking hδ
  have hq1 : (1 : ℝ≥0∞) ≤ ENNReal.ofReal p := by
    rw [← ENNReal.ofReal_one]; exact ENNReal.ofReal_le_ofReal hp
  have hu_loc : LocallyIntegrable u μ := (memLp_univ_of_memWsp hu).locallyIntegrable hq1
  have hu_ind_ae : u =ᵐ[μ] K.indicator u := by
    filter_upwards [huK] with x hx
    by_cases hxK : x ∈ K
    · exact (Set.indicator_of_mem hxK u).symm
    · rw [Set.indicator_of_notMem hxK, hx hxK]
  refine ⟨ρ, hρ_tendsto, fun k ↦ ?_, tendsto_wspNorm_normed_convolution_sub hp hρ_tendsto hu⟩
  dsimp only
  have htsupp_sub : tsupport ((ρ k).normed μ ⋆[lsmul ℝ ℝ, μ] u) ⊆
      closedBall (0 : E) (ρ k).rOut + K := by
    rw [convolution_normed_congr_ae (ρ k) hu_ind_ae]
    exact ((ρ k).tsupport_normed_convolution_subset (μ := μ)).trans
      (Set.add_subset_add_left (closure_minimal Set.support_indicator_subset hK.isClosed))
  have hsubΩ : tsupport ((ρ k).normed μ ⋆[lsmul ℝ ℝ, μ] u) ⊆ Ω := htsupp_sub.trans fun z hz ↦ by
    rcases Set.mem_add.mp hz with ⟨w, hw, y, hy, rfl⟩
    rw [mem_closedBall_zero_iff] at hw
    have hrle : (ρ k).rOut ≤ δ := by
      simp only [ρ, ContDiffBump.rOut_shrinking]
      exact div_le_self hδ.le (by linarith [Nat.cast_nonneg (α := ℝ) k])
    exact hδΩ (mem_cthickening_of_dist_le (w + y) y δ K hy
      (by simpa [dist_eq_norm] using hw.trans hrle))
  refine ⟨(ρ k).hasCompactSupport_normed.contDiff_convolution_left (lsmul ℝ ℝ)
      (ρ k).contDiff_normed hu_loc,
    HasCompactSupport.of_support_subset_isCompact ((isCompact_closedBall _ _).add hK)
      ((subset_tsupport _).trans htsupp_sub),
    hsubΩ, memWsp_normed_convolution hp (ρ k) hu, fun B _ huB x ↦ ?_⟩
  rw [← Real.norm_eq_abs]
  exact (ρ k).norm_normed_convolution_le (μ := μ)
    (huB.mono fun y hy ↦ by rwa [Real.norm_eq_abs]) x

/-! ### Non-vacuity witness on the Euclidean unit ball -/

/-- Concrete non-vacuity witness for shrinking mollification on `Metric.ball (0 : E) 1`: for
`[Nontrivial E]`, `1 ≤ p`, and `0 < s < 1`, there exist a nonzero bounded function
`u ∈ W^{s,p}(E)` supported in `Metric.closedBall (0 : E) (1 / 2) ⊆ Metric.ball (0 : E) 1` and
shrinking bump kernels `ρ : ℕ → ContDiffBump (0 : E)` whose convolutions `φ_k` lie in
`C_c^∞(Metric.ball (0 : E) 1)`, satisfy `|φ_k x| ≤ 1`, converge to `u` in `wspNorm p s Set.univ`,
and are eventually nonzero inside `Metric.ball (0 : E) 1`. -/
theorem exists_ne_zero_shrinking_normed_convolution_tendsto_wspNorm [Nontrivial E]
    {p s : ℝ} (hp : 1 ≤ p) (hs0 : 0 < s) (hs1 : s < 1) :
    ∃ (u : E → ℝ) (ρ : ℕ → ContDiffBump (0 : E)),
      (∃ x ∈ Metric.ball (0 : E) 1, u x ≠ 0) ∧
      MemWsp p s Set.univ u ∧ (∀ x, |u x| ≤ 1) ∧
      (∀ x ∉ Metric.closedBall (0 : E) (1 / 2), u x = 0) ∧
      Tendsto (fun k ↦ (ρ k).rOut) atTop (𝓝 0) ∧
      (∀ k,
        let φk := (ρ k).normed (volume : Measure E) ⋆[lsmul ℝ ℝ, (volume : Measure E)] u
        ContDiff ℝ (⊤ : ℕ∞) φk ∧ HasCompactSupport φk ∧ tsupport φk ⊆ Metric.ball (0 : E) 1 ∧
        MemWsp p s Set.univ φk ∧ ∀ x, |φk x| ≤ 1) ∧
      Tendsto (fun k ↦ wspNorm p s Set.univ
        (fun x ↦ ((ρ k).normed (volume : Measure E) ⋆[lsmul ℝ ℝ, (volume : Measure E)] u) x - u x))
        atTop (𝓝 0) ∧
      (∀ᶠ k in atTop,
        ∃ x ∈ Metric.ball (0 : E) 1,
          ((ρ k).normed (volume : Measure E) ⋆[lsmul ℝ ℝ, (volume : Measure E)] u) x ≠ 0) := by
  have hp_pos : 0 < p := zero_lt_one.trans_le hp
  let b : ContDiffBump (0 : E) := ⟨1 / 4, 1 / 2, by norm_num, by norm_num⟩
  let u : E → ℝ := b
  have hu_wsp : MemWsp p s Set.univ u :=
    memWsp_univ_of_contDiff_hasCompactSupport hp hs0 hs1 b.contDiff b.hasCompactSupport
  have hu_bd : ∀ x, |u x| ≤ 1 := fun x ↦ by rw [abs_of_nonneg b.nonneg]; exact b.le_one
  have hb_tsupp : tsupport u = Metric.closedBall (0 : E) (1 / 2) := b.tsupport_eq
  have hu_supp : ∀ x ∉ Metric.closedBall (0 : E) (1 / 2), u x = 0 := fun x hx ↦
    image_eq_zero_of_notMem_tsupport (hb_tsupp.symm ▸ hx)
  have hKΩ : Metric.closedBall (0 : E) (1 / 2) ⊆ Metric.ball (0 : E) 1 :=
    closedBall_subset_ball (by norm_num)
  obtain ⟨ρ, hρ_tendsto, hρ_prop, htend⟩ := exists_shrinking_normed_convolution_tendsto_wspNorm
    isOpen_ball (isCompact_closedBall (0 : E) (1 / 2)) hKΩ hp hu_wsp (ae_of_all _ hu_supp)
  have hu0 : u 0 = 1 := b.one_of_mem_closedBall (mem_closedBall_self (by simp [b]))
  have hu_pos : 0 < wspNorm p s Set.univ u := by
    have hle_lp : (volume : Measure E) (Metric.ball (0 : E) (1 / 4)) ≤
        ∫⁻ x : E, ‖u x‖ₑ ^ p ∂(volume : Measure E) := by
      calc (volume : Measure E) (Metric.ball (0 : E) (1 / 4))
          = ∫⁻ _ in Metric.ball (0 : E) (1 / 4), (1 : ℝ≥0∞) ∂(volume : Measure E) := by simp
        _ ≤ ∫⁻ x in Metric.ball (0 : E) (1 / 4), ‖u x‖ₑ ^ p ∂(volume : Measure E) :=
            setLIntegral_mono' measurableSet_ball fun x hx ↦ by
              simp [show u x = 1 from b.one_of_mem_closedBall (ball_subset_closedBall hx)]
        _ ≤ ∫⁻ x : E, ‖u x‖ₑ ^ p ∂(volume : Measure E) := setLIntegral_le_lintegral _ _
    have hpos_enn : 0 < ENNReal.ofReal (wspNorm p s Set.univ u ^ p) :=
      (measure_ball_pos (volume : Measure E) 0 (by norm_num)).trans_le (hle_lp.trans
        (lintegral_and_gagliardoEnergy_le_wspNorm_rpow hp_pos hu_wsp).1)
    by_contra! hnp
    simp [le_antisymm hnp (wspNorm_nonneg _ _ _ _), Real.zero_rpow hp_pos.ne'] at hpos_enn
  refine ⟨u, ρ, ⟨0, mem_ball_self one_pos, by rw [hu0]; exact one_ne_zero⟩, hu_wsp, hu_bd, hu_supp,
    hρ_tendsto, fun k ↦ ?_, htend, ?_⟩
  · obtain ⟨hc, hcpt, hsub, hw, hb_le⟩ := hρ_prop k
    exact ⟨hc, hcpt, hsub, hw, hb_le 1 zero_le_one (ae_of_all _ hu_bd)⟩
  · filter_upwards [htend.eventually (gt_mem_nhds hu_pos)] with k hk
    by_contra! hall
    set φk := (ρ k).normed (volume : Measure E) ⋆[lsmul ℝ ℝ, (volume : Measure E)] u
    have hzero : φk = 0 := funext fun x ↦ by
      by_cases hx : x ∈ Metric.ball (0 : E) 1
      · exact hall x hx
      · exact image_eq_zero_of_notMem_tsupport fun hxt ↦ hx ((hρ_prop k).2.2.1 hxt)
    have hneg : (fun x ↦ (0 : E → ℝ) x - u x) = -u := by ext x; simp
    exact hk.ne (by rw [hzero, hneg, wspNorm_neg])

end WspCalculus

end MeasureTheory
