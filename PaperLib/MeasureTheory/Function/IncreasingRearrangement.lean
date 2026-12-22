module

public import PaperLib.MeasureTheory.Function.SymmetricRearrangement

import Mathlib.MeasureTheory.Measure.Haar.Unique
import TauCeti.Analysis.SpecialFunctions.Pow.Integral

/-!
# One-Dimensional Increasing Rearrangement and Upper-Tail Inequalities

For a measure `μ` on a measurable space `α` and a function `f : α → ℝ≥0∞`, the **increasing
rearrangement** `μ.increasingRearrangement f : ℝ → ℝ≥0∞` reverses `μ.decreasingRearrangement f`
across `(μ Set.univ).toReal`:

`μ.increasingRearrangement f s = μ.decreasingRearrangement f ((μ Set.univ).toReal - s)`.

On a finite measure space (`μ Set.univ ≠ ∞`), `μ.increasingRearrangement f` is the monotone
nondecreasing left-continuous profile on `(0, (μ Set.univ).toReal)` equimeasurable with `f`: it
vanishes on `(-∞, 0]`, equals `essSup f μ` on `[(μ Set.univ).toReal, ∞)`, satisfies
`c < f_* s ↔ μ Set.univ - ENNReal.ofReal s < μ {y | c < f y}`, and preserves `essSup`, `Lᵖ`
seminorms, `MemLp`, and arbitrary measurable compositions `∫⁻ s in Ioo 0 M, Φ (f_* s) = ∫⁻ Φ ∘ f`.

## Main declarations

* Calculus: `MeasureTheory.Measure.increasingRearrangement` (`_def`,
  `lt_increasingRearrangement_iff`, `increasingRearrangement_le_iff`,
  `increasingRearrangement_of_nonpos`, `increasingRearrangement_of_ge_measure_univ`,
  `monotone_increasingRearrangement`, `measurable_increasingRearrangement`,
  `continuousWithinAt_increasingRearrangement`, `increasingRearrangement_mono_ae`,
  `increasingRearrangement_congr_ae`, `increasingRearrangement_indicator`,
  `increasingRearrangement_const_mul`, `increasingRearrangement_zero`,
  `increasingRearrangement_const`, `increasingRearrangement_sub_const`,
  `increasingRearrangement_rpow`).
* Equimeasurability & integrals: `MeasureTheory.Measure.lintegral_increasingRearrangement_Ioo`,
  `lintegral_increasingRearrangement_Ioc`, `lintegral_increasingRearrangement_Ioo_right`,
  `volume_restrict_setOf_lt_increasingRearrangement`, `equimeasurable_increasingRearrangement`,
  `essSup_increasingRearrangement`, `lintegral_rpow_increasingRearrangement`,
  `lintegral_increasingRearrangement_eq_lintegral`, `eLpNorm_increasingRearrangement`,
  `memLp_increasingRearrangement_iff`, `lintegral_comp_increasingRearrangement`.
* Upper-tail Hardy–Littlewood, Tonelli, & symmetric bridge:
  `MeasureTheory.Measure.setLIntegral_le_lintegral_decreasingRearrangement`,
  `setLIntegral_le_lintegral_increasingRearrangement`,
  `setLIntegral_le_lintegral_increasingRearrangement_of_le_sub`,
  `lintegral_rpow_mul_increasingRearrangement_eq_lintegral_tail`,
  `lintegral_mul_setLIntegral_le_lintegral_rpow_mul_increasingRearrangement`,
  `symmIncreasingRearr_eq_increasingRearrangement`,
  `symmDecreasingRearr_eq_decreasingRearrangement`,
  `exists_increasingRearrangement_strict_and_eq_Ioo_two`,
  `increasingRearrangement_volume_const_one_zero_ne_zero`.
-/

public noncomputable section

open Filter Metric Set Topology
open scoped ENNReal

namespace MeasureTheory.Measure

/-! ### Definition, Order Properties, and Algebraic Calculus -/

section Basic

variable {α : Type*} [MeasurableSpace α] (μ : Measure α) {f g : α → ℝ≥0∞} {s : ℝ} {c : ℝ≥0∞}

/-- The **increasing rearrangement** `f_* s = f* ((μ Set.univ).toReal - s)` of `f : α → ℝ≥0∞` with
respect to `μ`. On a finite measure space (`μ Set.univ ≠ ∞`), it is monotone nondecreasing and
left-continuous on `(0, (μ Set.univ).toReal)`, vanishing on `(-∞, 0]` and equal to `essSup f μ` on
`[(μ Set.univ).toReal, ∞)`. -/
def increasingRearrangement (f : α → ℝ≥0∞) (s : ℝ) : ℝ≥0∞ :=
  μ.decreasingRearrangement f ((μ univ).toReal - s)

theorem increasingRearrangement_def (f : α → ℝ≥0∞) (s : ℝ) :
    μ.increasingRearrangement f s = μ.decreasingRearrangement f ((μ univ).toReal - s) :=
  (rfl)

/-- Generalized-inverse characterization of `increasingRearrangement` on a finite measure space:
`c < μ.increasingRearrangement f s ↔ μ Set.univ - ENNReal.ofReal s < μ {y | c < f y}`. -/
theorem lt_increasingRearrangement_iff (hμ : μ univ ≠ ∞) :
    c < μ.increasingRearrangement f s ↔ μ univ - ENNReal.ofReal s < μ {y | c < f y} := by
  rcases le_or_gt 0 s with hs | hs
  · rw [increasingRearrangement_def, lt_decreasingRearrangement_iff,
      ENNReal.ofReal_sub _ hs, ENNReal.ofReal_toReal hμ]
  · rw [increasingRearrangement_def, lt_decreasingRearrangement_iff,
      ENNReal.ofReal_of_nonpos hs.le, tsub_zero]
    have hpos : 0 < (μ univ).toReal - s := by linarith [ENNReal.toReal_nonneg (a := μ univ)]
    have hgt : μ univ < ENNReal.ofReal ((μ univ).toReal - s) := by
      conv_lhs => rw [← ENNReal.ofReal_toReal hμ]
      exact (ENNReal.ofReal_lt_ofReal_iff hpos).2 (by linarith)
    exact iff_of_false (not_lt.2 ((measure_mono (subset_univ _)).trans hgt.le))
      (not_lt.2 (measure_mono (subset_univ _)))

/-- Upper-bound characterization of `increasingRearrangement` on a finite measure space. -/
theorem increasingRearrangement_le_iff (hμ : μ univ ≠ ∞) :
    μ.increasingRearrangement f s ≤ c ↔ μ {y | c < f y} ≤ μ univ - ENNReal.ofReal s := by
  simpa only [not_lt] using (μ.lt_increasingRearrangement_iff hμ (f := f) (s := s) (c := c)).not

theorem setOf_lt_increasingRearrangement (hμ : μ univ ≠ ∞) (f : α → ℝ≥0∞) (c : ℝ≥0∞) :
    {s | c < μ.increasingRearrangement f s} =
      {s | μ univ - ENNReal.ofReal s < μ {y | c < f y}} := by
  ext s; exact μ.lt_increasingRearrangement_iff hμ

/-- On a finite measure space, the increasing rearrangement vanishes for `s ≤ 0`. -/
theorem increasingRearrangement_of_nonpos (hμ : μ univ ≠ ∞) (f : α → ℝ≥0∞) (hs : s ≤ 0) :
    μ.increasingRearrangement f s = 0 := by
  refine nonpos_iff_eq_zero.1 ((μ.increasingRearrangement_le_iff hμ).2 ?_)
  rw [ENNReal.ofReal_of_nonpos hs, tsub_zero]
  exact measure_mono (subset_univ _)

/-- For `(μ Set.univ).toReal ≤ s`, the increasing rearrangement equals `essSup f μ`. -/
theorem increasingRearrangement_of_ge_measure_univ (f : α → ℝ≥0∞) (hs : (μ univ).toReal ≤ s) :
    μ.increasingRearrangement f s = essSup f μ :=
  μ.decreasingRearrangement_of_nonpos f (sub_nonpos.2 hs)

@[simp]
theorem increasingRearrangement_measure_univ (f : α → ℝ≥0∞) :
    μ.increasingRearrangement f (μ univ).toReal = essSup f μ :=
  μ.increasingRearrangement_of_ge_measure_univ f le_rfl

/-- The increasing rearrangement `s ↦ μ.increasingRearrangement f s` is monotone on `ℝ`. -/
theorem monotone_increasingRearrangement (f : α → ℝ≥0∞) :
    Monotone (μ.increasingRearrangement f) :=
  fun _ _ hst ↦ μ.antitone_decreasingRearrangement f (sub_le_sub_left hst _)

@[fun_prop]
theorem measurable_increasingRearrangement (f : α → ℝ≥0∞) :
    Measurable (μ.increasingRearrangement f) :=
  (μ.monotone_increasingRearrangement f).measurable

/-- The increasing rearrangement is left continuous at every `s : ℝ`. -/
theorem continuousWithinAt_increasingRearrangement (f : α → ℝ≥0∞) (s : ℝ) :
    ContinuousWithinAt (μ.increasingRearrangement f) (Iic s) s := by
  have hmaps : MapsTo (fun t : ℝ ↦ (μ univ).toReal - t) (Iic s) (Ici ((μ univ).toReal - s)) :=
    fun _ ht ↦ sub_le_sub_left ht _
  exact (μ.continuousWithinAt_decreasingRearrangement f ((μ univ).toReal - s)).comp
    (continuous_const.sub continuous_id).continuousWithinAt hmaps

theorem increasingRearrangement_le_essSup (f : α → ℝ≥0∞) (s : ℝ) :
    μ.increasingRearrangement f s ≤ essSup f μ :=
  μ.decreasingRearrangement_le_essSup f _

/-- Almost-everywhere monotonicity of `increasingRearrangement`. -/
theorem increasingRearrangement_mono_ae (h : f ≤ᵐ[μ] g) :
    μ.increasingRearrangement f ≤ μ.increasingRearrangement g :=
  fun s ↦ μ.decreasingRearrangement_mono_ae h ((μ univ).toReal - s)

theorem increasingRearrangement_mono (h : f ≤ g) :
    μ.increasingRearrangement f ≤ μ.increasingRearrangement g :=
  μ.increasingRearrangement_mono_ae (ae_of_all _ h)

/-- `increasingRearrangement` depends only on the `μ`-a.e. equivalence class of `f`. -/
theorem increasingRearrangement_congr_ae (h : f =ᵐ[μ] g) :
    μ.increasingRearrangement f = μ.increasingRearrangement g :=
  (μ.increasingRearrangement_mono_ae h.le).antisymm (μ.increasingRearrangement_mono_ae h.symm.le)

/-- Explicit formula for the increasing rearrangement of `A.indicator (fun _ ↦ c)`. -/
theorem increasingRearrangement_indicator (hμ : μ univ ≠ ∞) (A : Set α) (c : ℝ≥0∞) (s : ℝ) :
    μ.increasingRearrangement (A.indicator fun _ ↦ c) s =
      if μ univ - ENNReal.ofReal s < μ A then c else 0 := by
  refine eq_of_forall_lt_iff fun b ↦ ?_
  rw [μ.lt_increasingRearrangement_iff hμ]
  by_cases hbc : b < c
  · have hset : {y | b < A.indicator (fun _ ↦ c) y} = A := by
      ext y; by_cases hy : y ∈ A <;> simp [hy, hbc]
    rw [hset]; split_ifs with hA <;> simp [hA, hbc]
  · have hset : {y | b < A.indicator (fun _ ↦ c) y} = ∅ := by
      ext y; by_cases hy : y ∈ A <;> simp [hy, hbc]
    rw [hset, measure_empty]; split_ifs <;> simp [hbc]

/-- Multiplication by a constant in `ℝ≥0∞` commutes with `increasingRearrangement`. -/
theorem increasingRearrangement_const_mul (f : α → ℝ≥0∞) (a : ℝ≥0∞) (s : ℝ) :
    μ.increasingRearrangement (fun y ↦ a * f y) s = a * μ.increasingRearrangement f s :=
  μ.decreasingRearrangement_const_mul f a _

@[simp]
theorem increasingRearrangement_zero (s : ℝ) :
    μ.increasingRearrangement (0 : α → ℝ≥0∞) s = 0 := by
  have hzero : (0 : α → ℝ≥0∞) = fun _ ↦ 0 * (0 : ℝ≥0∞) := by ext; simp
  rw [hzero, μ.increasingRearrangement_const_mul, zero_mul]

/-- On `(0, (μ Set.univ).toReal)`, the increasing rearrangement of `fun _ ↦ c` equals `c`. -/
theorem increasingRearrangement_const (c : ℝ≥0∞) (hs : s ∈ Ioo 0 (μ univ).toReal) :
    μ.increasingRearrangement (fun _ ↦ c) s = c := by
  have hpos : 0 < (μ univ).toReal := hs.1.trans hs.2
  have hμ0 : μ univ ≠ 0 := by intro h; simp [h] at hpos
  have hμ : μ univ ≠ ∞ := by intro h; simp [h] at hpos
  have hind : (fun _ : α ↦ c) = (univ : Set α).indicator (fun _ ↦ c) := by ext; simp
  rw [hind, μ.increasingRearrangement_indicator hμ]
  exact ite_eq_left_iff.2 fun hnot ↦ (hnot (ENNReal.sub_lt_self hμ hμ0
    (ENNReal.ofReal_pos.2 hs.1).ne')).elim

@[simp]
theorem increasingRearrangement_sub_const (f : α → ℝ≥0∞) (c : ℝ≥0∞) (s : ℝ) :
    μ.increasingRearrangement (fun y ↦ f y - c) s = μ.increasingRearrangement f s - c :=
  μ.decreasingRearrangement_sub_const f c _

/-- Taking a positive real power `0 < p` commutes with `increasingRearrangement`. -/
theorem increasingRearrangement_rpow (f : α → ℝ≥0∞) {p : ℝ} (hp : 0 < p) (s : ℝ) :
    μ.increasingRearrangement (fun x ↦ f x ^ p) s = (μ.increasingRearrangement f s) ^ p :=
  μ.decreasingRearrangement_rpow f hp _

end Basic

/-! ### Reflected Interval Integrals and Equimeasurability -/

section Equimeasurability

variable {α : Type*} [MeasurableSpace α] (μ : Measure α) {f : α → ℝ≥0∞}

/-- Reflected interval integral identity on `Set.Ioo a b`. -/
theorem lintegral_increasingRearrangement_Ioo (f : α → ℝ≥0∞) (a b : ℝ) :
    ∫⁻ s in Ioo a b, μ.increasingRearrangement f s =
      ∫⁻ s in Ioo ((μ univ).toReal - b) ((μ univ).toReal - a), μ.decreasingRearrangement f s := by
  set M := (μ univ).toReal
  have hmp : MeasurePreserving (fun s : ℝ ↦ M - s) volume volume :=
    measurePreserving_sub_left volume M
  have hpre : (fun s : ℝ ↦ M - s) ⁻¹' Ioo (M - b) (M - a) = Ioo a b := by
    ext s; simp only [mem_preimage, mem_Ioo]
    exact ⟨fun ⟨h1, h2⟩ ↦ ⟨by linarith, by linarith⟩, fun ⟨h1, h2⟩ ↦ ⟨by linarith, by linarith⟩⟩
  rw [← hpre]
  exact hmp.setLIntegral_comp_preimage_emb (MeasurableEquiv.subLeft M).measurableEmbedding
    (μ.decreasingRearrangement f) (Ioo (M - b) (M - a))

/-- Reflected interval integral identity on `Set.Ioc a b`. -/
theorem lintegral_increasingRearrangement_Ioc (f : α → ℝ≥0∞) (a b : ℝ) :
    ∫⁻ s in Ioc a b, μ.increasingRearrangement f s =
      ∫⁻ s in Ioc ((μ univ).toReal - b) ((μ univ).toReal - a), μ.decreasingRearrangement f s := by
  rw [← Measure.restrict_congr_set Ioo_ae_eq_Ioc, ← Measure.restrict_congr_set Ioo_ae_eq_Ioc,
    μ.lintegral_increasingRearrangement_Ioo]

/-- Upper-tail reflected integral identity on `Set.Ioo t (μ Set.univ).toReal`. -/
theorem lintegral_increasingRearrangement_Ioo_right (f : α → ℝ≥0∞) (t : ℝ) :
    ∫⁻ s in Ioo t (μ univ).toReal, μ.increasingRearrangement f s =
      ∫⁻ s in Ioo 0 ((μ univ).toReal - t), μ.decreasingRearrangement f s := by
  simpa only [sub_self] using μ.lintegral_increasingRearrangement_Ioo f t (μ univ).toReal

/-- **Equimeasurability on `(0, (μ Set.univ).toReal)`.** On a finite measure space, the strict
superlevel sets of `μ.increasingRearrangement f` inside `Set.Ioo 0 (μ Set.univ).toReal` carry
Lebesgue measure equal to `μ {y | c < f y}` for every `c : ℝ≥0∞`. No measurability hypothesis on `f`
is required. -/
theorem volume_restrict_setOf_lt_increasingRearrangement (hμ : μ univ ≠ ∞) (f : α → ℝ≥0∞)
    (c : ℝ≥0∞) :
    volume.restrict (Ioo 0 (μ univ).toReal) {s | c < μ.increasingRearrangement f s} =
      μ {y | c < f y} := by
  set M := (μ univ).toReal
  have hmp : MeasurePreserving (fun s : ℝ ↦ M - s) volume volume :=
    measurePreserving_sub_left volume M
  have hpre_Ioo : (fun s : ℝ ↦ M - s) ⁻¹' Ioo 0 M = Ioo 0 M := by
    ext s
    simp only [mem_preimage, mem_Ioo]
    exact ⟨fun ⟨h1, h2⟩ ↦ ⟨by linarith, by linarith⟩, fun ⟨h1, h2⟩ ↦ ⟨by linarith, by linarith⟩⟩
  have hmeas_dec : MeasurableSet {u | c < μ.decreasingRearrangement f u} :=
    measurableSet_lt measurable_const (μ.measurable_decreasingRearrangement f)
  have hmeas_inc : MeasurableSet {s | c < μ.increasingRearrangement f s} :=
    measurableSet_lt measurable_const (μ.measurable_increasingRearrangement f)
  have hrefl : volume ({s | c < μ.increasingRearrangement f s} ∩ Ioo 0 M) =
      volume ({u | c < μ.decreasingRearrangement f u} ∩ Ioo 0 M) := by
    have hset : {s | c < μ.increasingRearrangement f s} ∩ Ioo 0 M =
        (fun s : ℝ ↦ M - s) ⁻¹' ({u | c < μ.decreasingRearrangement f u} ∩ Ioo 0 M) := by
      rw [preimage_inter, hpre_Ioo]; rfl
    rw [hset]
    exact hmp.measure_preimage (hmeas_dec.inter measurableSet_Ioo).nullMeasurableSet
  have htrunc : {u | c < μ.decreasingRearrangement f u} ∩ Ioo 0 M =
      {u | c < μ.decreasingRearrangement f u} ∩ Ioi 0 := by
    ext u
    simp only [mem_inter_iff, mem_ofPred_eq, mem_Ioo, mem_Ioi]
    refine ⟨fun ⟨hc, h0, _⟩ ↦ ⟨hc, h0⟩, fun ⟨hc, h0⟩ ↦ ⟨hc, h0, ?_⟩⟩
    rw [lt_decreasingRearrangement_iff] at hc
    by_contra hge
    push Not at hge
    have hle : μ {y | c < f y} ≤ ENNReal.ofReal u :=
      (measure_mono (subset_univ _)).trans
        ((ENNReal.ofReal_toReal hμ).symm.trans_le (ENNReal.ofReal_le_ofReal hge))
    exact hc.not_ge hle
  rw [Measure.restrict_apply hmeas_inc, hrefl, htrunc, ← Measure.restrict_apply hmeas_dec,
    μ.volume_restrict_setOf_lt_decreasingRearrangement]

/-- On a finite measure space, `μ.increasingRearrangement f` on `Set.Ioo 0 (μ Set.univ).toReal` is
equimeasurable with `f` on `(α, μ)`. -/
theorem equimeasurable_increasingRearrangement (hμ : μ univ ≠ ∞) (f : α → ℝ≥0∞) :
    Equimeasurable (μ.increasingRearrangement f)
      (volume.restrict (Ioo 0 (μ univ).toReal)) f μ :=
  equimeasurable_iff.2 (μ.volume_restrict_setOf_lt_increasingRearrangement hμ f)

@[simp]
theorem essSup_increasingRearrangement (hμ : μ univ ≠ ∞) (f : α → ℝ≥0∞) :
    essSup (μ.increasingRearrangement f) (volume.restrict (Ioo 0 (μ univ).toReal)) =
      essSup f μ :=
  (μ.equimeasurable_increasingRearrangement hμ f).essSup_eq

/-- **Layer-cake identity for `increasingRearrangement`.** On a finite measure space, for `0 < p`
and `μ`-almost everywhere measurable `f`, `μ.increasingRearrangement f` has the same `p`-th power
lower integral on `(0, (μ Set.univ).toReal)` as `f`. -/
theorem lintegral_rpow_increasingRearrangement (hμ : μ univ ≠ ∞) (hf : AEMeasurable f μ)
    {p : ℝ} (hp : 0 < p) :
    ∫⁻ s in Ioo 0 (μ univ).toReal, μ.increasingRearrangement f s ^ p =
      ∫⁻ x, f x ^ p ∂μ :=
  (μ.equimeasurable_increasingRearrangement hμ f).lintegral_rpow_eq
    (μ.measurable_increasingRearrangement f).aemeasurable hf hp

/-- On a finite measure space, `μ.increasingRearrangement f` has the same lower integral on
`(0, (μ Set.univ).toReal)` as a `μ`-almost everywhere measurable `f`. -/
theorem lintegral_increasingRearrangement_eq_lintegral (hμ : μ univ ≠ ∞)
    (hf : AEMeasurable f μ) :
    ∫⁻ s in Ioo 0 (μ univ).toReal, μ.increasingRearrangement f s = ∫⁻ x, f x ∂μ :=
  (μ.equimeasurable_increasingRearrangement hμ f).lintegral_eq
    (μ.measurable_increasingRearrangement f).aemeasurable hf

/-- On a finite measure space, `μ.increasingRearrangement f` has the same `Lᵖ` seminorm on
`(0, (μ Set.univ).toReal)` as `f` for every exponent `p ∈ [0, ∞]`. -/
theorem eLpNorm_increasingRearrangement (hμ : μ univ ≠ ∞) (hf : AEMeasurable f μ) (p : ℝ≥0∞) :
    eLpNorm (μ.increasingRearrangement f) p (volume.restrict (Ioo 0 (μ univ).toReal)) =
      eLpNorm f p μ :=
  (μ.equimeasurable_increasingRearrangement hμ f).eLpNorm_eq
    (μ.measurable_increasingRearrangement f).aemeasurable hf p

theorem memLp_increasingRearrangement_iff (hμ : μ univ ≠ ∞) (hf : AEMeasurable f μ) {p : ℝ≥0∞} :
    MemLp (μ.increasingRearrangement f) p (volume.restrict (Ioo 0 (μ univ).toReal)) ↔
      MemLp f p μ :=
  (μ.equimeasurable_increasingRearrangement hμ f).memLp_iff
    (μ.measurable_increasingRearrangement f).aemeasurable hf

/-- **General Cavalieri invariance for `increasingRearrangement`.** On a finite measure space, for
every `μ`-almost everywhere measurable `f` and every measurable `Φ : ℝ≥0∞ → ℝ≥0∞`,
`∫⁻ s in Ioo 0 (μ Set.univ).toReal, Φ (μ.increasingRearrangement f s) = ∫⁻ x, Φ (f x) ∂μ`. -/
theorem lintegral_comp_increasingRearrangement (hμ : μ univ ≠ ∞) (hf : AEMeasurable f μ)
    {Φ : ℝ≥0∞ → ℝ≥0∞} (hΦ : Measurable Φ) :
    ∫⁻ s in Ioo 0 (μ univ).toReal, Φ (μ.increasingRearrangement f s) =
      ∫⁻ x, Φ (f x) ∂μ := by
  have huniv : (volume.restrict (Ioo 0 (μ univ).toReal)) univ = μ univ := by
    rw [Measure.restrict_apply_univ, Real.volume_Ioo, sub_zero, ENNReal.ofReal_toReal hμ]
  exact (μ.equimeasurable_increasingRearrangement hμ f).lintegral_comp_eq_of_measure_univ_eq
    huniv (huniv.trans_ne hμ) (μ.measurable_increasingRearrangement f).aemeasurable hf hΦ

end Equimeasurability

/-! ### Upper-Tail Hardy–Littlewood Inequalities and Power-Weighted Tonelli Identity -/

section UpperTail

variable {α : Type*} [MeasurableSpace α] (μ : Measure α)

/-- **Set-mass Hardy–Littlewood inequality for `decreasingRearrangement`.** For *any* function
`f : α → ℝ≥0∞` and *any* subset `B : Set α` (with *no* measurability hypothesis on `f` or `B`), if
`μ B ≤ ENNReal.ofReal r`, then
`∫⁻ x in B, f x ∂μ ≤ ∫⁻ s in Ioo 0 r, μ.decreasingRearrangement f s`. -/
theorem setLIntegral_le_lintegral_decreasingRearrangement (f : α → ℝ≥0∞) {B : Set α} {r : ℝ}
    (hB : μ B ≤ ENNReal.ofReal r) :
    ∫⁻ x in B, f x ∂μ ≤ ∫⁻ s in Ioo 0 r, μ.decreasingRearrangement f s := by
  have hmeas_case : ∀ {g : α → ℝ≥0∞}, Measurable g →
      ∫⁻ x in B, g x ∂μ ≤ ∫⁻ s in Ioo 0 r, μ.decreasingRearrangement g s := fun {g} hg ↦ by
    rw [Measure.restrict_congr_set Ioo_ae_eq_Ioc, ← μ.integratedDecreasingRearrangement_apply,
      μ.integratedDecreasingRearrangement_eq_iInf_lintegral_sub hg.aemeasurable r]
    refine le_iInf fun c ↦ ?_
    calc ∫⁻ x in B, g x ∂μ
        ≤ ∫⁻ x in B, (g x - c + c) ∂μ := lintegral_mono fun _ ↦ le_tsub_add
      _ = (∫⁻ x in B, (g x - c) ∂μ) + c * μ B := by
          rw [lintegral_add_right _ measurable_const, lintegral_const, Measure.restrict_apply_univ]
      _ ≤ (∫⁻ x, (g x - c) ∂μ) + ENNReal.ofReal r * c := by
          rw [mul_comm c]
          exact add_le_add (setLIntegral_le_lintegral B _) (mul_le_mul_left hB c)
  rw [lintegral_def]
  refine iSup₂_le fun φ hφ ↦ ?_
  rw [← SimpleFunc.lintegral_eq_lintegral]
  exact (hmeas_case φ.measurable).trans
    (lintegral_mono fun s ↦ μ.decreasingRearrangement_mono hφ s)

/-- **Upper-tail Hardy–Littlewood inequality for `increasingRearrangement`.** For *any* function
`f : α → ℝ≥0∞` and *any* subset `B : Set α` (with *no* measurability hypothesis on `f` or `B`), if
`μ B ≤ ENNReal.ofReal ((μ Set.univ).toReal - t)`, then
`∫⁻ x in B, f x ∂μ ≤ ∫⁻ s in Ioo t (μ Set.univ).toReal, μ.increasingRearrangement f s`. -/
theorem setLIntegral_le_lintegral_increasingRearrangement (f : α → ℝ≥0∞) {B : Set α} {t : ℝ}
    (hB : μ B ≤ ENNReal.ofReal ((μ univ).toReal - t)) :
    ∫⁻ x in B, f x ∂μ ≤ ∫⁻ s in Ioo t (μ univ).toReal, μ.increasingRearrangement f s := by
  rw [μ.lintegral_increasingRearrangement_Ioo_right]
  exact μ.setLIntegral_le_lintegral_decreasingRearrangement f hB

/-- Finite-measure `ENNReal`-subtraction form of `setLIntegral_le_lintegral_increasingRearrangement`
when `μ Set.univ ≠ ∞`, `0 ≤ t`, and `μ B ≤ μ Set.univ - ENNReal.ofReal t`. -/
theorem setLIntegral_le_lintegral_increasingRearrangement_of_le_sub (hμ : μ univ ≠ ∞)
    (f : α → ℝ≥0∞) {B : Set α} {t : ℝ} (ht : 0 ≤ t)
    (hB : μ B ≤ μ univ - ENNReal.ofReal t) :
    ∫⁻ x in B, f x ∂μ ≤ ∫⁻ s in Ioo t (μ univ).toReal, μ.increasingRearrangement f s := by
  refine μ.setLIntegral_le_lintegral_increasingRearrangement f ?_
  rwa [ENNReal.ofReal_sub _ ht, ENNReal.ofReal_toReal hμ]

/-- **Power-weighted Tonelli tail identity for `increasingRearrangement`.** For any `0 < p` and any
`f : α → ℝ≥0∞` (with no measurability or finiteness hypothesis required),
`∫⁻ s in Ioo 0 (μ Set.univ).toReal, ENNReal.ofReal (s ^ p) * μ.increasingRearrangement f s =
  ∫⁻ t in Ioo 0 (μ Set.univ).toReal, ENNReal.ofReal (p * t ^ (p - 1)) *
    ∫⁻ s in Ioo t (μ Set.univ).toReal, μ.increasingRearrangement f s`. -/
theorem lintegral_rpow_mul_increasingRearrangement_eq_lintegral_tail (f : α → ℝ≥0∞)
    {p : ℝ} (hp : 0 < p) :
    ∫⁻ s in Ioo 0 (μ univ).toReal, ENNReal.ofReal (s ^ p) * μ.increasingRearrangement f s =
      ∫⁻ t in Ioo 0 (μ univ).toReal,
        ENNReal.ofReal (p * t ^ (p - 1)) *
          ∫⁻ s in Ioo t (μ univ).toReal, μ.increasingRearrangement f s := by
  set M := (μ univ).toReal
  set g := μ.increasingRearrangement f
  have hg : Measurable g := μ.measurable_increasingRearrangement f
  let K : ℝ → ℝ → ℝ≥0∞ := fun t s ↦
    if t < s then ENNReal.ofReal (p * t ^ (p - 1)) * g s else 0
  have hK_meas : Measurable (Function.uncurry K) := by
    have heq : Function.uncurry K = {q : ℝ × ℝ | q.1 < q.2}.indicator
        (fun q ↦ ENNReal.ofReal (p * q.1 ^ (p - 1)) * g q.2) := by
      ext ⟨t, s⟩; simp [K, indicator_apply]
    rw [heq]
    refine Measurable.indicator ?_ (measurableSet_lt measurable_fst measurable_snd)
    exact (ENNReal.measurable_ofReal.comp
      (measurable_const.mul (measurable_fst.pow_const (p - 1)))).mul (hg.comp measurable_snd)
  have hinner_t : ∀ t ∈ Ioo (0 : ℝ) M,
      ENNReal.ofReal (p * t ^ (p - 1)) * (∫⁻ s in Ioo t M, g s) =
        ∫⁻ s in Ioo 0 M, K t s := fun t ht ↦ by
    have hinter : Ioi t ∩ Ioo 0 M = Ioo t M := by
      ext s; simp only [mem_inter_iff, mem_Ioi, mem_Ioo]
      exact ⟨fun ⟨hts, _, hsM⟩ ↦ ⟨hts, hsM⟩, fun ⟨hts, hsM⟩ ↦ ⟨hts, ht.1.trans hts, hsM⟩⟩
    have hK_ts : K t = (Ioi t).indicator (fun s' ↦ ENNReal.ofReal (p * t ^ (p - 1)) * g s') := by
      ext s; simp [K, indicator_apply]
    rw [hK_ts, lintegral_indicator measurableSet_Ioi,
      Measure.restrict_restrict measurableSet_Ioi, hinter, lintegral_const_mul _ hg]
  have hinner_s : ∀ s ∈ Ioo (0 : ℝ) M,
      (∫⁻ t in Ioo 0 M, K t s) = ENNReal.ofReal (s ^ p) * g s := fun s hs ↦ by
    have hinter : Iio s ∩ Ioo 0 M = Ioo 0 s := by
      ext t; simp only [mem_inter_iff, mem_Iio, mem_Ioo]
      exact ⟨fun ⟨hts, h0t, _⟩ ↦ ⟨h0t, hts⟩, fun ⟨h0t, hts⟩ ↦ ⟨hts, h0t, hts.trans hs.2⟩⟩
    have hK_ts : (fun t ↦ K t s) =
        (Iio s).indicator (fun t' ↦ ENNReal.ofReal (p * t' ^ (p - 1)) * g s) := by
      ext t; simp [K, indicator_apply]
    have hmul_p : ∀ t ∈ Ioo (0 : ℝ) s,
        ENNReal.ofReal (p * t ^ (p - 1)) * g s =
          ENNReal.ofReal p * g s * ENNReal.ofReal (t ^ (p - 1)) :=
      fun _ _ ↦ by rw [ENNReal.ofReal_mul hp.le, mul_right_comm]
    have hmeas_t : Measurable fun t : ℝ ↦ ENNReal.ofReal (t ^ (p - 1)) :=
      ENNReal.measurable_ofReal.comp (measurable_id.pow_const (p - 1))
    rw [hK_ts, lintegral_indicator measurableSet_Iio,
      Measure.restrict_restrict measurableSet_Iio, hinter,
      setLIntegral_congr_fun measurableSet_Ioo hmul_p, lintegral_const_mul _ hmeas_t,
      TauCeti.lintegral_ofReal_rpow_Ioo (by linarith : -1 < p - 1) hs.1.le, sub_add_cancel,
      mul_right_comm, ← ENNReal.ofReal_mul hp.le, mul_div_cancel₀ _ hp.ne']
  symm
  calc ∫⁻ t in Ioo 0 M, ENNReal.ofReal (p * t ^ (p - 1)) * ∫⁻ s in Ioo t M, g s
      = ∫⁻ t in Ioo 0 M, ∫⁻ s in Ioo 0 M, K t s := setLIntegral_congr_fun measurableSet_Ioo hinner_t
    _ = ∫⁻ s in Ioo 0 M, ∫⁻ t in Ioo 0 M, K t s := lintegral_lintegral_swap hK_meas.aemeasurable
    _ = ∫⁻ s in Ioo 0 M, ENNReal.ofReal (s ^ p) * g s :=
        setLIntegral_congr_fun measurableSet_Ioo hinner_s

/-- **Weighted moving-set upper-tail inequality.** For any `0 < p`, any `f : α → ℝ≥0∞`, and any
family of subsets `B : ℝ → Set α` satisfying `μ (B t) ≤ ENNReal.ofReal ((μ Set.univ).toReal - t)`
for every `t ∈ Set.Ioo 0 (μ Set.univ).toReal` (with *no* measurability hypothesis on `f` or `B`),
`∫⁻ t in Ioo 0 (μ Set.univ).toReal, ENNReal.ofReal (p * t ^ (p - 1)) * ∫⁻ x in B t, f x ∂μ
  ≤ ∫⁻ s in Ioo 0 (μ Set.univ).toReal, ENNReal.ofReal (s ^ p) * μ.increasingRearrangement f s`. -/
theorem lintegral_mul_setLIntegral_le_lintegral_rpow_mul_increasingRearrangement
    (f : α → ℝ≥0∞) {B : ℝ → Set α} {p : ℝ} (hp : 0 < p)
    (hB : ∀ t ∈ Ioo 0 (μ univ).toReal, μ (B t) ≤ ENNReal.ofReal ((μ univ).toReal - t)) :
    ∫⁻ t in Ioo 0 (μ univ).toReal,
        ENNReal.ofReal (p * t ^ (p - 1)) * (∫⁻ x in B t, f x ∂μ) ≤
      ∫⁻ s in Ioo 0 (μ univ).toReal, ENNReal.ofReal (s ^ p) * μ.increasingRearrangement f s := by
  rw [μ.lintegral_rpow_mul_increasingRearrangement_eq_lintegral_tail f hp]
  refine lintegral_mono_ae ?_
  filter_upwards [ae_restrict_mem measurableSet_Ioo] with t ht
  exact mul_le_mul_right (μ.setLIntegral_le_lintegral_increasingRearrangement f (hB t ht)) _

end UpperTail

/-! ### Radial-Volume Bridge to Symmetric Rearrangements -/

section SymmBridge

variable {E : Type*} [NormedAddCommGroup E] [MeasurableSpace E] (μ : Measure E)

/-- **Pointwise radial-volume bridge for `MeasureTheory.symmIncreasingRearr`.** On any normed group
`E` equipped with a measure `μ` (in particular any additive Haar measure on a finite-dimensional
real normed space), for any finite-measure domain `Ω : Set E` (`μ Ω ≠ ∞`), any `f : E → ℝ≥0∞`, and
any `x ∈ symmetrizedBall μ Ω`,
`symmIncreasingRearr μ Ω f x =
  (μ.restrict Ω).increasingRearrangement f (μ (Metric.ball 0 ‖x‖)).toReal`. -/
theorem symmIncreasingRearr_eq_increasingRearrangement {Ω : Set E} (hΩ : μ Ω ≠ ∞)
    (f : E → ℝ≥0∞) {x : E} (hx : x ∈ symmetrizedBall μ Ω) :
    symmIncreasingRearr μ Ω f x =
      (μ.restrict Ω).increasingRearrangement f (μ (ball (0 : E) ‖x‖)).toReal := by
  have hball_fin : μ (ball (0 : E) ‖x‖) ≠ ∞ :=
    ne_top_of_lt ((mem_symmetrizedBall_iff.1 hx).trans_le hΩ.lt_top.le)
  have hν_fin : (μ.restrict Ω) univ ≠ ∞ := by rwa [Measure.restrict_apply_univ]
  refine eq_of_forall_lt_iff fun c ↦ ?_
  rw [lt_symmIncreasingRearr_iff, (μ.restrict Ω).lt_increasingRearrangement_iff hν_fin,
    Measure.restrict_apply_univ, ENNReal.ofReal_toReal hball_fin]
  simp only [hx, true_and]

/-- **Pointwise radial-volume bridge for `MeasureTheory.symmDecreasingRearr`.** On any normed group
`E` equipped with a measure `μ`, for any `μ`-null-measurable domain `Ω : Set E`, any `f : E → ℝ≥0∞`,
and any `x : E` whose centered ball `Metric.ball 0 ‖x‖` has finite measure,
`symmDecreasingRearr μ Ω f x =
  (μ.restrict Ω).decreasingRearrangement f (μ (Metric.ball 0 ‖x‖)).toReal`. -/
theorem symmDecreasingRearr_eq_decreasingRearrangement {Ω : Set E} (hΩ : NullMeasurableSet Ω μ)
    (f : E → ℝ≥0∞) {x : E} (hx : μ (ball (0 : E) ‖x‖) ≠ ∞) :
    symmDecreasingRearr μ Ω f x =
      (μ.restrict Ω).decreasingRearrangement f (μ (ball (0 : E) ‖x‖)).toReal := by
  refine eq_of_forall_lt_iff fun c ↦ ?_
  rw [lt_symmDecreasingRearr_iff_restrict μ hΩ, lt_decreasingRearrangement_iff,
    ENNReal.ofReal_toReal hx]

end SymmBridge

/-! ### Non-Vacuity and Sharpness Witnesses on `Set.Ioo (0 : ℝ) 2` -/

section Witnesses

/-- **Non-vacuity and sharpness witness on `Set.Ioo (0 : ℝ) 2`.** On `μ = volume.restrict (Ioo 0 2)`
of total mass `2`, the step function `f = (Ioo 0 1).indicator 1` witnesses strict increase inside
`(0, 2)` (`f_* (1 / 2) = 0 < 1 = f_* (3 / 2)`), strictness `0 < 1` of the upper-tail inequality on
`B₁ = Ioo 1 2`, and positive equality `1 = 1` on `B₂ = Ioo 0 1`. -/
theorem exists_increasingRearrangement_strict_and_eq_Ioo_two :
    let μ : Measure ℝ := volume.restrict (Ioo (0 : ℝ) 2)
    ∃ (f : ℝ → ℝ≥0∞) (B₁ B₂ : Set ℝ),
      μ univ = 2 ∧ Measurable f ∧
      μ.increasingRearrangement f (1 / 2) = 0 ∧
      μ.increasingRearrangement f (3 / 2) = 1 ∧
      μ.increasingRearrangement f (1 / 2) < μ.increasingRearrangement f (3 / 2) ∧
      μ B₁ = ENNReal.ofReal ((μ univ).toReal - 1) ∧
      (∫⁻ x in B₁, f x ∂μ) = 0 ∧
      (∫⁻ s in Ioo 1 (μ univ).toReal, μ.increasingRearrangement f s) = 1 ∧
      (∫⁻ x in B₁, f x ∂μ) < ∫⁻ s in Ioo 1 (μ univ).toReal, μ.increasingRearrangement f s ∧
      μ B₂ = ENNReal.ofReal ((μ univ).toReal - 1) ∧
      0 < (∫⁻ x in B₂, f x ∂μ) ∧
      (∫⁻ x in B₂, f x ∂μ) = ∫⁻ s in Ioo 1 (μ univ).toReal, μ.increasingRearrangement f s := by
  intro μ
  let f : ℝ → ℝ≥0∞ := (Ioo (0 : ℝ) 1).indicator (fun _ ↦ 1)
  have hμ_univ : μ univ = 2 := by rw [Measure.restrict_apply_univ, Real.volume_Ioo]; norm_num
  have hμ_fin : μ univ ≠ ∞ := by rw [hμ_univ]; exact ENNReal.ofNat_ne_top
  have hμ_toReal : (μ univ).toReal = 2 := by rw [hμ_univ]; norm_num
  have hB₂_meas : μ (Ioo (0 : ℝ) 1) = 1 := by
    rw [Measure.restrict_apply measurableSet_Ioo,
      inter_eq_left.2 (Ioo_subset_Ioo_right (by norm_num : (1 : ℝ) ≤ 2)), Real.volume_Ioo]
    norm_num
  have hB₁_meas : μ (Ioo (1 : ℝ) 2) = 1 := by
    rw [Measure.restrict_apply measurableSet_Ioo,
      inter_eq_left.2 (Ioo_subset_Ioo_left (by norm_num : (0 : ℝ) ≤ 1)), Real.volume_Ioo]
    norm_num
  have hinc_half : μ.increasingRearrangement f (1 / 2) = 0 := by
    rw [μ.increasingRearrangement_indicator hμ_fin, hμ_univ, hB₂_meas]
    refine ite_eq_right_iff.2 fun hlt ↦ ?_
    rw [← ENNReal.ofReal_ofNat, ← ENNReal.ofReal_sub _ (by positivity),
      ← ENNReal.ofReal_one] at hlt
    linarith [(ENNReal.ofReal_lt_ofReal_iff zero_lt_one).1 hlt]
  have hinc_three_halves : μ.increasingRearrangement f (3 / 2) = 1 := by
    rw [μ.increasingRearrangement_indicator hμ_fin, hμ_univ, hB₂_meas]
    refine ite_eq_left_iff.2 fun hnot ↦ (hnot ?_).elim
    rw [← ENNReal.ofReal_ofNat, ← ENNReal.ofReal_sub _ (by positivity), ← ENNReal.ofReal_one]
    exact (ENNReal.ofReal_lt_ofReal_iff zero_lt_one).2 (by norm_num)
  have htail : (∫⁻ s in Ioo 1 (μ univ).toReal, μ.increasingRearrangement f s) = 1 := by
    rw [hμ_toReal]
    have hon : ∀ s ∈ Ioo (1 : ℝ) 2, μ.increasingRearrangement f s = 1 := fun s hs ↦ by
      rw [μ.increasingRearrangement_indicator hμ_fin, hμ_univ, hB₂_meas]
      refine ite_eq_left_iff.2 fun hnot ↦ (hnot ?_).elim
      rw [← ENNReal.ofReal_ofNat, ← ENNReal.ofReal_sub _ (zero_lt_one.trans hs.1).le,
        ← ENNReal.ofReal_one]
      exact (ENNReal.ofReal_lt_ofReal_iff zero_lt_one).2 (by linarith [hs.1])
    rw [setLIntegral_congr_fun measurableSet_Ioo hon, setLIntegral_const, Real.volume_Ioo]
    norm_num
  have hint_B₁ : (∫⁻ x in Ioo (1 : ℝ) 2, f x ∂μ) = 0 := by
    have hzero : ∀ x ∈ Ioo (1 : ℝ) 2, f x = 0 := fun x hx ↦
      indicator_of_notMem (fun (hx' : x ∈ Ioo (0 : ℝ) 1) ↦ hx.1.not_gt hx'.2) _
    rw [setLIntegral_congr_fun measurableSet_Ioo hzero, lintegral_zero]
  have hint_B₂ : (∫⁻ x in Ioo (0 : ℝ) 1, f x ∂μ) = 1 := by
    have hone : ∀ x ∈ Ioo (0 : ℝ) 1, f x = 1 := fun x hx ↦ indicator_of_mem hx _
    rw [setLIntegral_congr_fun measurableSet_Ioo hone, setLIntegral_const, hB₂_meas, one_mul]
  have hadm : ENNReal.ofReal ((μ univ).toReal - 1) = 1 := by rw [hμ_toReal]; norm_num
  refine ⟨f, Ioo 1 2, Ioo 0 1, hμ_univ, measurable_const.indicator measurableSet_Ioo,
    hinc_half, hinc_three_halves, by rw [hinc_half, hinc_three_halves]; exact zero_lt_one,
    by rw [hB₁_meas, hadm], hint_B₁, htail, by rw [hint_B₁, htail]; exact zero_lt_one,
    by rw [hB₂_meas, hadm], by rw [hint_B₂]; exact zero_lt_one, by rw [hint_B₂, htail]⟩

/-- **Sharpness of `μ Set.univ ≠ ∞` in `increasingRearrangement_of_nonpos`.** Under infinite
Lebesgue measure `volume` on `ℝ`, the increasing rearrangement of the constant `1` at `s = 0`
equals `1 ≠ 0`. -/
theorem increasingRearrangement_volume_const_one_zero_ne_zero :
    (volume : Measure ℝ).increasingRearrangement (fun _ ↦ 1) 0 ≠ 0 := by
  have hval : (volume : Measure ℝ).increasingRearrangement (fun _ ↦ 1) 0 = 1 := by
    rw [increasingRearrangement_def, Real.volume_univ, ENNReal.toReal_top, zero_sub, neg_zero,
      decreasingRearrangement_zero, essSup_const' (1 : ℝ≥0∞)]
  rw [hval]
  exact one_ne_zero

end Witnesses

end MeasureTheory.Measure
