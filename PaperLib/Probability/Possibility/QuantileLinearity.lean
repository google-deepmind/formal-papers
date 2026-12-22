module

public import PaperLib.Probability.Possibility.ParametricExpectation

import Mathlib.MeasureTheory.Measure.Lebesgue.Integral
import Mathlib.MeasureTheory.Measure.Prod

/-!
# Upper-Level Quantiles and Possibilistic Linearity of $E_\lambda$

This module develops the upper-level quantile function `upperLevelQuantile` on a complete
possibility space `(Ω, Pos)`, proves the Tonelli layer-cake representation of $E_1(\xi)$ over
$(0, 1)$, establishes quantile additivity under `IsPossibilisticIndep`, and deduces
convex-combination decomposition, two-variable additivity, constant-shift equivariance, and
finite-sum linearity of `parametricExpectation` ($E_\lambda$) across all $\lambda \in [0, 1]$.

## Main declarations

- `ProbabilityTheory.upperLevelQuantile`: upper-level quantile
  `sSup {r : ℝ | α ≤ Pos {ω | r ≤ ξ ω}}`.
- `ProbabilityTheory.parametricExpectation_one_eq_integral`: Tonelli representation
  `E_1(ξ) = ∫ α in Ioo 0 1, upperLevelQuantile Pos ξ α`.
- `ProbabilityTheory.upperLevelQuantile_add`: quantile additivity under `IsPossibilisticIndep`.
- `ProbabilityTheory.isParametricIntegrable_iff_one_zero`,
  `ProbabilityTheory.parametricExpectation_eq_convex_comb`: endpoint characterization and convex
  decomposition `E_λ(ξ) = λ E_1(ξ) + (1 - λ) E_0(ξ)`.
- `ProbabilityTheory.isParametricIntegrable_add`, `ProbabilityTheory.parametricExpectation_add`,
  `ProbabilityTheory.parametricExpectation_add_const`,
  `ProbabilityTheory.parametricExpectation_sub_const`,
  `ProbabilityTheory.parametricExpectation_sum`: additivity, shift equivariance, and finite-sum
  linearity over `IsPossibilisticIndepFamily`.

## References

* Irina Georgescu, *Inventory problems and the parametric measure $m_{\lambda}$*,
  arXiv:2408.02700 (2024) (source licensed under CC BY 4.0).
-/

@[expose] public section

open MeasureTheory Set Filter
open scoped ENNReal Topology

namespace ProbabilityTheory

section QuantilesAndLinearity

variable {Ω : Type*} (Pos : CompletePossibilityMeasure Ω)

private lemma parametricMeasure_ge_antitone' {lam : ℝ} (h0 : 0 ≤ lam) (h1 : lam ≤ 1)
    (ξ : Ω → ℝ) :
    Antitone (fun r : ℝ ↦ Pos.parametricMeasure lam {ω | r ≤ ξ ω}) := fun _ _ hr ↦
  Pos.parametricMeasure_mono_set h0 h1 fun _ hω ↦ hr.trans hω

/-- Upper-level quantile function of `ξ` wrt `Pos` at level `α`:
`upperLevelQuantile Pos ξ α = sSup {r : ℝ | α ≤ Pos {ω | r ≤ ξ ω}}`. -/
noncomputable def upperLevelQuantile (ξ : Ω → ℝ) (α : ℝ) : ℝ :=
  sSup {r : ℝ | α ≤ Pos {ω | r ≤ ξ ω}}

/-- Definitional unfolding of `upperLevelQuantile`. -/
lemma upperLevelQuantile_def (ξ : Ω → ℝ) (α : ℝ) :
    upperLevelQuantile Pos ξ α = sSup {r : ℝ | α ≤ Pos {ω | r ≤ ξ ω}} := rfl

private lemma upperLevelQuantile_bddAbove_of_integrableOn {ξ : Ω → ℝ}
    (hIci : IntegrableOn (fun r : ℝ ↦ Pos.parametricMeasure 1 {ω | r ≤ ξ ω}) (Set.Ici 0) volume)
    {α : ℝ} (hα0 : 0 < α) :
    BddAbove {r : ℝ | α ≤ Pos {ω | r ≤ ξ ω}} := by
  by_contra hnb
  rw [not_bddAbove_iff] at hnb
  have hge : ∀ r : ℝ, α ≤ Pos {ω | r ≤ ξ ω} := fun r ↦ by
    obtain ⟨s, hs, hrs⟩ := hnb r
    exact hs.trans (Pos.mono fun ω hω ↦ hrs.le.trans hω)
  have hconst_int : IntegrableOn (fun _ : ℝ ↦ α) (Set.Ici 0) volume := by
    refine Integrable.mono' hIci aestronglyMeasurable_const (Eventually.of_forall fun r ↦ ?_)
    rw [Real.norm_eq_abs, abs_of_pos hα0]
    simpa [CompletePossibilityMeasure.parametricMeasure_one] using hge r
  rw [integrableOn_const_iff] at hconst_int
  rcases hconst_int with hzero | hlt
  · exact hα0.ne' (by simpa using hzero)
  · rw [Real.volume_Ici] at hlt; exact lt_irrefl ⊤ hlt

private lemma upperLevelQuantile_nonempty_of_integrableOn {ξ : Ω → ℝ}
    (hIic : IntegrableOn (fun r : ℝ ↦ Pos.parametricMeasure 1 {ω | r ≤ ξ ω} - 1)
      (Set.Iic 0) volume)
    {α : ℝ} (hα1 : α < 1) :
    {r : ℝ | α ≤ Pos {ω | r ≤ ξ ω}}.Nonempty := by
  by_contra hemp
  rw [Set.not_nonempty_iff_eq_empty] at hemp
  have hlt : ∀ r : ℝ, Pos {ω | r ≤ ξ ω} < α := fun r ↦ by
    by_contra hge
    have hmem : r ∈ {r : ℝ | α ≤ Pos {ω | r ≤ ξ ω}} := not_lt.mp hge
    rw [hemp] at hmem; exact hmem
  have hconst_int : IntegrableOn (fun _ : ℝ ↦ 1 - α) (Set.Iic 0) volume := by
    refine Integrable.mono hIic aestronglyMeasurable_const (Eventually.of_forall fun r ↦ ?_)
    have hle1 : Pos.parametricMeasure 1 {ω | r ≤ ξ ω} ≤ 1 := by
      simp [CompletePossibilityMeasure.parametricMeasure_one, Pos.apply_le_one]
    rw [Real.norm_eq_abs, Real.norm_eq_abs, abs_of_pos (sub_pos.mpr hα1),
      abs_of_nonpos (sub_nonpos.mpr hle1)]
    simp only [CompletePossibilityMeasure.parametricMeasure_one]
    linarith [hlt r]
  rw [integrableOn_const_iff] at hconst_int
  rcases hconst_int with hzero | hlt'
  · have h1 : (1 : ℝ) - α = 0 := by simpa using hzero
    linarith
  · rw [Real.volume_Iic] at hlt'; exact lt_irrefl ⊤ hlt'

private lemma antitoneOn_upperLevelQuantile_of_bound {ξ : Ω → ℝ}
    (hbdd : ∀ α ∈ Set.Ioo (0 : ℝ) 1, BddAbove {r : ℝ | α ≤ Pos {ω | r ≤ ξ ω}})
    (hne : ∀ α ∈ Set.Ioo (0 : ℝ) 1, {r : ℝ | α ≤ Pos {ω | r ≤ ξ ω}}.Nonempty) :
    AntitoneOn (upperLevelQuantile Pos ξ) (Set.Ioo 0 1) := fun α₁ hα₁ α₂ hα₂ hle ↦
  csSup_le_csSup (hbdd α₁ hα₁) (hne α₂ hα₂) fun _ hr ↦ hle.trans hr

private lemma aestronglyMeasurable_upperLevelQuantile_of_bound {ξ : Ω → ℝ}
    (hanti : AntitoneOn (upperLevelQuantile Pos ξ) (Set.Ioo 0 1)) :
    AEStronglyMeasurable (upperLevelQuantile Pos ξ) (volume.restrict (Set.Ioo 0 1)) := by
  let g : ℝ → ℝ := fun α ↦ if α ∈ Set.Ioo (0 : ℝ) 1 then upperLevelQuantile Pos ξ α else 0
  have hg_meas : Measurable g := by
    refine measurable_of_Ici fun c ↦ ?_
    have hset : g ⁻¹' Set.Ici c =
        {α ∈ Set.Ioo (0 : ℝ) 1 | c ≤ upperLevelQuantile Pos ξ α} ∪
          {α ∈ (Set.Ioo (0 : ℝ) 1)ᶜ | c ≤ 0} := by
      ext α; simp only [Set.mem_preimage, Set.mem_Ici, g, Set.mem_union, Set.mem_ofPred_eq,
        Set.mem_compl_iff]
      by_cases hα : α ∈ Set.Ioo (0 : ℝ) 1 <;> simp [hα]
    rw [hset]
    refine MeasurableSet.union ?_ ?_
    · refine Set.OrdConnected.measurableSet ⟨?_⟩
      rintro x hx y hy z ⟨hxz, hzy⟩
      have hzIoo : z ∈ Set.Ioo (0 : ℝ) 1 := ⟨lt_of_lt_of_le hx.1.1 hxz, lt_of_le_of_lt hzy hy.1.2⟩
      exact ⟨hzIoo, hy.2.trans (hanti hzIoo hy.1 hzy)⟩
    · by_cases hc : c ≤ 0
      · have hcompl : {α ∈ (Set.Ioo (0 : ℝ) 1)ᶜ | c ≤ 0} = (Set.Ioo (0 : ℝ) 1)ᶜ := by
          ext α; simp [hc]
        rw [hcompl]
        exact measurableSet_Ioo.compl
      · have hemp : {α ∈ (Set.Ioo (0 : ℝ) 1)ᶜ | c ≤ 0} = ∅ := by ext α; simp [hc]
        rw [hemp]
        exact MeasurableSet.empty
  have hae : g =ᵐ[volume.restrict (Set.Ioo 0 1)] upperLevelQuantile Pos ξ := by
    rw [Filter.EventuallyEq, ae_restrict_iff' measurableSet_Ioo]
    exact Eventually.of_forall fun α hα ↦ by simp only [g, hα, ↓reduceIte]
  exact hg_meas.aestronglyMeasurable.congr hae

private lemma volume_Ioo_inter_Iic_eq {p : ℝ} (hp0 : 0 ≤ p) (hp1 : p ≤ 1) :
    volume (Set.Ioo (0 : ℝ) 1 ∩ Set.Iic p) = ENNReal.ofReal p := by
  rcases eq_or_lt_of_le hp1 with rfl | hlt
  · rw [Set.inter_eq_left.mpr fun _ (hx : _ ∈ Set.Ioo _ _) ↦ hx.2.le, Real.volume_Ioo]; norm_num
  · have hset : Set.Ioo (0 : ℝ) 1 ∩ Set.Iic p = Set.Ioc 0 p := by
      ext x; simp only [Set.mem_inter_iff, Set.mem_Ioo, Set.mem_Iic, Set.mem_Ioc]
      exact ⟨fun ⟨⟨hx0, _⟩, hxp⟩ ↦ ⟨hx0, hxp⟩,
        fun ⟨hx0, hxp⟩ ↦ ⟨⟨hx0, hxp.trans_lt hlt⟩, hxp⟩⟩
    rw [hset, Real.volume_Ioc, sub_zero]

private lemma volume_Ioo_inter_Ioi_eq {p : ℝ} (hp0 : 0 ≤ p) :
    volume (Set.Ioo (0 : ℝ) 1 ∩ Set.Ioi p) = ENNReal.ofReal (1 - p) := by
  have hset : Set.Ioo (0 : ℝ) 1 ∩ Set.Ioi p = Set.Ioo p 1 := by
    ext x; simp only [Set.mem_inter_iff, Set.mem_Ioo, Set.mem_Ioi]
    exact ⟨fun ⟨⟨_, hx1⟩, hpx⟩ ↦ ⟨hpx, hx1⟩, fun ⟨hpx, hx1⟩ ↦ ⟨⟨hp0.trans_lt hpx, hx1⟩, hpx⟩⟩
  rw [hset, Real.volume_Ioo]

private lemma lintegral_tail_eq_quantile_tonelli {ξ : Ω → ℝ}
    (hbdd : ∀ α ∈ Set.Ioo (0 : ℝ) 1, BddAbove {r : ℝ | α ≤ Pos {ω | r ≤ ξ ω}})
    (hne : ∀ α ∈ Set.Ioo (0 : ℝ) 1, {r : ℝ | α ≤ Pos {ω | r ≤ ξ ω}}.Nonempty) :
    (∫⁻ r in Set.Ici (0 : ℝ), ENNReal.ofReal (Pos {ω | r ≤ ξ ω})) =
        ∫⁻ α in Set.Ioo (0 : ℝ) 1, ENNReal.ofReal (max 0 (upperLevelQuantile Pos ξ α)) ∧
      (∫⁻ r in Set.Iic (0 : ℝ), ENNReal.ofReal (1 - Pos {ω | r ≤ ξ ω})) =
        ∫⁻ α in Set.Ioo (0 : ℝ) 1, ENNReal.ofReal (max 0 (-upperLevelQuantile Pos ξ α)) := by
  let F : ℝ → ℝ := fun r ↦ Pos {ω | r ≤ ξ ω}
  have hF_anti : Antitone F := fun _ _ hr ↦ Pos.mono fun _ h ↦ hr.trans h
  have hF_meas : Measurable F := hF_anti.measurable
  have hF_range : ∀ r : ℝ, 0 ≤ F r ∧ F r ≤ 1 := fun r ↦ ⟨Pos.apply_nonneg _, Pos.apply_le_one _⟩
  let u := upperLevelQuantile Pos ξ
  have hu_pos_diff : ∀ α ∈ Set.Ioo (0 : ℝ) 1,
      volume (Set.Ici (0 : ℝ) ∩ {r | α ≤ F r}) = ENNReal.ofReal (max 0 (u α)) := by
    intro α hα
    have hsub1 : Set.Ici (0 : ℝ) ∩ {r | α ≤ F r} ⊆ Set.Ico 0 (u α) ∪ {u α} := by
      rintro r ⟨hr0, hrF⟩
      rcases eq_or_lt_of_le (le_csSup (hbdd α hα) hrF) with rfl | hlt
      · exact Or.inr rfl
      · exact Or.inl ⟨hr0, hlt⟩
    have hsub2 : Set.Ico 0 (u α) ⊆ Set.Ici (0 : ℝ) ∩ {r | α ≤ F r} := by
      rintro r ⟨hr0, hru⟩
      obtain ⟨s, hs, hrs⟩ := exists_lt_of_lt_csSup (hne α hα) hru
      exact ⟨hr0, hs.trans (hF_anti hrs.le)⟩
    have hle1 : volume (Set.Ici (0 : ℝ) ∩ {r | α ≤ F r}) ≤ ENNReal.ofReal (u α) := by
      calc volume (Set.Ici (0 : ℝ) ∩ {r | α ≤ F r})
          ≤ volume (Set.Ico 0 (u α) ∪ {u α}) := measure_mono hsub1
        _ ≤ volume (Set.Ico 0 (u α)) + volume ({u α} : Set ℝ) := measure_union_le _ _
        _ = ENNReal.ofReal (u α) := by simp [Real.volume_Ico]
    have hle2 : ENNReal.ofReal (u α) ≤ volume (Set.Ici (0 : ℝ) ∩ {r | α ≤ F r}) := by
      calc ENNReal.ofReal (u α) = volume (Set.Ico 0 (u α)) := by simp [Real.volume_Ico]
        _ ≤ volume (Set.Ici (0 : ℝ) ∩ {r | α ≤ F r}) := measure_mono hsub2
    rw [le_antisymm hle1 hle2]
    rcases le_total 0 (u α) with hu0 | hu0
    · simp [max_eq_right hu0]
    · simp [max_eq_left hu0, ENNReal.ofReal_of_nonpos hu0]
  have hu_neg_diff : ∀ α ∈ Set.Ioo (0 : ℝ) 1,
      volume (Set.Iic (0 : ℝ) ∩ {r | F r < α}) = ENNReal.ofReal (max 0 (-u α)) := by
    intro α hα
    have hsub1 : Set.Iic (0 : ℝ) ∩ {r | F r < α} ⊆ Set.Ico (u α) 0 ∪ {0} := by
      rintro r ⟨hr0, hrF⟩
      have hur : u α ≤ r := by
        by_contra hlt
        obtain ⟨s, hs, hrs⟩ := exists_lt_of_lt_csSup (hne α hα) (not_le.mp hlt)
        exact hrF.not_ge (hs.trans (hF_anti hrs.le))
      rcases eq_or_lt_of_le hr0 with rfl | hr0'
      · exact Or.inr rfl
      · exact Or.inl ⟨hur, hr0'⟩
    have hsub2 : Set.Ioc (u α) 0 ⊆ Set.Iic (0 : ℝ) ∩ {r | F r < α} := by
      rintro r ⟨hur, hr0⟩
      refine ⟨hr0, ?_⟩
      change F r < α
      exact not_le.mp fun hαr ↦ hur.not_ge (le_csSup (hbdd α hα) hαr)
    have hle1 : volume (Set.Iic (0 : ℝ) ∩ {r | F r < α}) ≤ ENNReal.ofReal (-u α) := by
      calc volume (Set.Iic (0 : ℝ) ∩ {r | F r < α})
          ≤ volume (Set.Ico (u α) 0 ∪ ({0} : Set ℝ)) := measure_mono hsub1
        _ ≤ volume (Set.Ico (u α) 0) + volume ({0} : Set ℝ) := measure_union_le _ _
        _ = ENNReal.ofReal (-u α) := by simp [Real.volume_Ico]
    have hle2 : ENNReal.ofReal (-u α) ≤ volume (Set.Iic (0 : ℝ) ∩ {r | F r < α}) := by
      calc ENNReal.ofReal (-u α) = volume (Set.Ioc (u α) 0) := by simp [Real.volume_Ioc]
        _ ≤ volume (Set.Iic (0 : ℝ) ∩ {r | F r < α}) := measure_mono hsub2
    rw [le_antisymm hle1 hle2]
    rcases le_total 0 (-u α) with hu0 | hu0
    · simp [max_eq_right hu0]
    · simp [max_eq_left hu0, ENNReal.ofReal_of_nonpos hu0]
  have hSpos : MeasurableSet {p : ℝ × ℝ | p.2 ≤ F p.1} :=
    measurableSet_le measurable_snd (hF_meas.comp measurable_fst)
  let Ipos : ℝ → ℝ → ℝ≥0∞ := fun r α ↦ {p : ℝ × ℝ | p.2 ≤ F p.1}.indicator (fun _ ↦ 1) (r, α)
  have hpos_tonelli :
      (∫⁻ r in Set.Ici (0 : ℝ), ENNReal.ofReal (F r)) =
        ∫⁻ α in Set.Ioo (0 : ℝ) 1, ENNReal.ofReal (max 0 (u α)) := by
    have hL : (∫⁻ r in Set.Ici (0 : ℝ), ∫⁻ α in Set.Ioo (0 : ℝ) 1, Ipos r α) =
        ∫⁻ r in Set.Ici (0 : ℝ), ENNReal.ofReal (F r) := by
      refine lintegral_congr fun r ↦ ?_
      have hsec : (fun α ↦ Ipos r α) = (Set.Iic (F r)).indicator (fun _ ↦ (1 : ℝ≥0∞)) := by
        ext α; simp only [Ipos, Set.indicator_apply, Set.mem_ofPred_eq, Set.mem_Iic]
      rw [hsec, lintegral_indicator measurableSet_Iic, lintegral_one,
        Measure.restrict_apply_univ, Measure.restrict_apply measurableSet_Iic, Set.inter_comm]
      exact volume_Ioo_inter_Iic_eq (hF_range r).1 (hF_range r).2
    have hR : (∫⁻ α in Set.Ioo (0 : ℝ) 1, ∫⁻ r in Set.Ici (0 : ℝ), Ipos r α) =
        ∫⁻ α in Set.Ioo (0 : ℝ) 1, ENNReal.ofReal (max 0 (u α)) := by
      refine setLIntegral_congr_fun measurableSet_Ioo fun α hα ↦ ?_
      have hsec : (fun r ↦ Ipos r α) = {r : ℝ | α ≤ F r}.indicator (fun _ ↦ (1 : ℝ≥0∞)) := by
        ext r; simp only [Ipos, Set.indicator_apply, Set.mem_ofPred_eq]
      have hms : MeasurableSet {r : ℝ | α ≤ F r} := hF_meas measurableSet_Ici
      rw [hsec, lintegral_indicator hms, lintegral_one, Measure.restrict_apply_univ,
        Measure.restrict_apply hms, Set.inter_comm]
      exact hu_pos_diff α hα
    rw [← hL, ← hR]
    exact lintegral_lintegral_swap (measurable_const.indicator hSpos).aemeasurable
  have hSneg : MeasurableSet {p : ℝ × ℝ | F p.1 < p.2} :=
    measurableSet_lt (hF_meas.comp measurable_fst) measurable_snd
  let Ineg : ℝ → ℝ → ℝ≥0∞ := fun r α ↦ {p : ℝ × ℝ | F p.1 < p.2}.indicator (fun _ ↦ 1) (r, α)
  have hneg_tonelli :
      (∫⁻ r in Set.Iic (0 : ℝ), ENNReal.ofReal (1 - F r)) =
        ∫⁻ α in Set.Ioo (0 : ℝ) 1, ENNReal.ofReal (max 0 (-u α)) := by
    have hL : (∫⁻ r in Set.Iic (0 : ℝ), ∫⁻ α in Set.Ioo (0 : ℝ) 1, Ineg r α) =
        ∫⁻ r in Set.Iic (0 : ℝ), ENNReal.ofReal (1 - F r) := by
      refine lintegral_congr fun r ↦ ?_
      have hsec : (fun α ↦ Ineg r α) = (Set.Ioi (F r)).indicator (fun _ ↦ (1 : ℝ≥0∞)) := by
        ext α; simp only [Ineg, Set.indicator_apply, Set.mem_ofPred_eq, Set.mem_Ioi]
      rw [hsec, lintegral_indicator measurableSet_Ioi, lintegral_one,
        Measure.restrict_apply_univ, Measure.restrict_apply measurableSet_Ioi, Set.inter_comm]
      exact volume_Ioo_inter_Ioi_eq (hF_range r).1
    have hR : (∫⁻ α in Set.Ioo (0 : ℝ) 1, ∫⁻ r in Set.Iic (0 : ℝ), Ineg r α) =
        ∫⁻ α in Set.Ioo (0 : ℝ) 1, ENNReal.ofReal (max 0 (-u α)) := by
      refine setLIntegral_congr_fun measurableSet_Ioo fun α hα ↦ ?_
      have hsec : (fun r ↦ Ineg r α) = {r : ℝ | F r < α}.indicator (fun _ ↦ (1 : ℝ≥0∞)) := by
        ext r; simp only [Ineg, Set.indicator_apply, Set.mem_ofPred_eq]
      have hms : MeasurableSet {r : ℝ | F r < α} := hF_meas measurableSet_Iio
      rw [hsec, lintegral_indicator hms, lintegral_one, Measure.restrict_apply_univ,
        Measure.restrict_apply hms, Set.inter_comm]
      exact hu_neg_diff α hα
    rw [← hL, ← hR]
    exact lintegral_lintegral_swap (measurable_const.indicator hSneg).aemeasurable
  exact ⟨hpos_tonelli, hneg_tonelli⟩

/-- Tonelli representation of `E_1`: for any `IsParametricIntegrable Pos 1 ξ`,
`upperLevelQuantile Pos ξ` is integrable on `(0, 1)` and
`parametricExpectation Pos 1 ξ = ∫ α in Ioo 0 1, upperLevelQuantile Pos ξ α`. -/
theorem parametricExpectation_one_eq_integral {ξ : Ω → ℝ}
    (hInt : IsParametricIntegrable Pos 1 ξ) :
    IntegrableOn (upperLevelQuantile Pos ξ) (Set.Ioo 0 1) volume ∧
      parametricExpectation Pos 1 ξ = ∫ α in Set.Ioo (0 : ℝ) 1, upperLevelQuantile Pos ξ α := by
  let F : ℝ → ℝ := fun r ↦ Pos {ω | r ≤ ξ ω}
  have hF_range : ∀ r : ℝ, 0 ≤ F r ∧ F r ≤ 1 := fun r ↦ ⟨Pos.apply_nonneg _, Pos.apply_le_one _⟩
  let u := upperLevelQuantile Pos ξ
  have hbdd : ∀ α ∈ Set.Ioo (0 : ℝ) 1, BddAbove {r : ℝ | α ≤ F r} := fun α hα ↦
    upperLevelQuantile_bddAbove_of_integrableOn Pos hInt.2 hα.1
  have hne : ∀ α ∈ Set.Ioo (0 : ℝ) 1, {r : ℝ | α ≤ F r}.Nonempty := fun α hα ↦
    upperLevelQuantile_nonempty_of_integrableOn Pos hInt.1 hα.2
  have hu_meas := aestronglyMeasurable_upperLevelQuantile_of_bound Pos
    (antitoneOn_upperLevelQuantile_of_bound Pos hbdd hne)
  obtain ⟨hpos_tonelli, hneg_tonelli⟩ := lintegral_tail_eq_quantile_tonelli Pos hbdd hne
  have hF_int_Ici : IntegrableOn F (Set.Ici 0) volume := by
    simpa [F, CompletePossibilityMeasure.parametricMeasure_one] using hInt.2
  have h1F_int_Iic : IntegrableOn (fun r ↦ 1 - F r) (Set.Iic 0) volume := by
    have hneg := hInt.1.neg
    simpa [F, CompletePossibilityMeasure.parametricMeasure_one, Pi.neg_def, neg_sub] using hneg
  have hF_nn : ∀ r, 0 ≤ F r := fun r ↦ (hF_range r).1
  have h1F_nn : ∀ r, 0 ≤ 1 - F r := fun r ↦ sub_nonneg.mpr (hF_range r).2
  have hu_pos_int : IntegrableOn (fun α ↦ max 0 (u α)) (Set.Ioo 0 1) volume := by
    rw [IntegrableOn, show (fun α : ℝ ↦ max 0 (u α)) = ((fun _ ↦ (0 : ℝ)) ⊔ u) by ext; rfl,
      ← lintegral_ofReal_ne_top_iff_integrable
        (aestronglyMeasurable_const.sup hu_meas) (Eventually.of_forall fun α ↦ le_max_left 0 (u α))]
    change ∫⁻ α in Set.Ioo (0 : ℝ) 1, ENNReal.ofReal (max 0 (u α)) ≠ ∞
    rw [← hpos_tonelli, lintegral_ofReal_ne_top_iff_integrable
      hF_int_Ici.aestronglyMeasurable (Eventually.of_forall hF_nn)]
    exact hF_int_Ici
  have hu_neg_int : IntegrableOn (fun α ↦ max 0 (-u α)) (Set.Ioo 0 1) volume := by
    rw [IntegrableOn, show (fun α : ℝ ↦ max 0 (-u α)) = ((fun _ ↦ (0 : ℝ)) ⊔ -u) by ext; rfl,
      ← lintegral_ofReal_ne_top_iff_integrable
        (aestronglyMeasurable_const.sup hu_meas.neg)
        (Eventually.of_forall fun α ↦ le_max_left 0 (-u α))]
    change ∫⁻ α in Set.Ioo (0 : ℝ) 1, ENNReal.ofReal (max 0 (-u α)) ≠ ∞
    rw [← hneg_tonelli, lintegral_ofReal_ne_top_iff_integrable
      h1F_int_Iic.aestronglyMeasurable (Eventually.of_forall h1F_nn)]
    exact h1F_int_Iic
  have hu_eq_sub : u = (fun α ↦ max 0 (u α)) - fun α ↦ max 0 (-u α) := by
    ext α; simp only [Pi.sub_apply]
    rcases le_total 0 (u α) with h | h
    · rw [max_eq_right h, max_eq_left (neg_nonpos.mpr h), sub_zero]
    · rw [max_eq_left h, max_eq_right (neg_nonneg.mpr h), zero_sub, neg_neg]
  have hu_int : IntegrableOn u (Set.Ioo 0 1) volume := by
    rw [hu_eq_sub]; exact hu_pos_int.sub hu_neg_int
  refine ⟨hu_int, ?_⟩
  have hint_pos : ∫ α in Set.Ioo (0 : ℝ) 1, max 0 (u α) = ∫ r in Set.Ici (0 : ℝ), F r := by
    have hL := ofReal_integral_eq_lintegral_ofReal hu_pos_int
      (Eventually.of_forall fun _ ↦ le_max_left _ _)
    have hR := ofReal_integral_eq_lintegral_ofReal hF_int_Ici (Eventually.of_forall hF_nn)
    rw [← hpos_tonelli, ← hR] at hL
    exact (ENNReal.ofReal_eq_ofReal_iff
      (integral_nonneg fun _ ↦ le_max_left _ _) (integral_nonneg hF_nn)).mp hL
  have hint_neg : ∫ α in Set.Ioo (0 : ℝ) 1, max 0 (-u α) =
      ∫ r in Set.Iic (0 : ℝ), (1 - F r) := by
    have hL := ofReal_integral_eq_lintegral_ofReal hu_neg_int
      (Eventually.of_forall fun _ ↦ le_max_left _ _)
    have hR := ofReal_integral_eq_lintegral_ofReal h1F_int_Iic (Eventually.of_forall h1F_nn)
    rw [← hneg_tonelli, ← hR] at hL
    exact (ENNReal.ofReal_eq_ofReal_iff
      (integral_nonneg fun _ ↦ le_max_left _ _) (integral_nonneg h1F_nn)).mp hL
  rw [parametricExpectation_apply]
  have hIic_neg : ∫ r in Set.Iic (0 : ℝ), Pos.parametricMeasure 1 {ω | r ≤ ξ ω} - 1 =
      -∫ r in Set.Iic (0 : ℝ), (1 - F r) := by
    rw [← integral_neg]
    refine setIntegral_congr_fun measurableSet_Iic fun r _ ↦ ?_
    simp [F, CompletePossibilityMeasure.parametricMeasure_one]
  have hIci_pos : ∫ r in Set.Ici (0 : ℝ), Pos.parametricMeasure 1 {ω | r ≤ ξ ω} =
      ∫ r in Set.Ici (0 : ℝ), F r := by
    refine setIntegral_congr_fun measurableSet_Ici fun r _ ↦ ?_
    simp [F, CompletePossibilityMeasure.parametricMeasure_one]
  rw [hIic_neg, hIci_pos, ← hint_neg, ← hint_pos]
  calc -(∫ α in Set.Ioo (0 : ℝ) 1, max 0 (-u α)) + ∫ α in Set.Ioo (0 : ℝ) 1, max 0 (u α)
      = (∫ α in Set.Ioo (0 : ℝ) 1, max 0 (u α)) - ∫ α in Set.Ioo (0 : ℝ) 1, max 0 (-u α) := by
          ring
    _ = ∫ α in Set.Ioo (0 : ℝ) 1, (max 0 (u α) - max 0 (-u α)) :=
          (integral_sub hu_pos_int hu_neg_int).symm
    _ = ∫ α in Set.Ioo (0 : ℝ) 1, u α := by
          refine setIntegral_congr_fun measurableSet_Ioo fun α _ ↦ ?_
          exact (congrFun hu_eq_sub α).symm

private lemma upperLevelQuantile_add_bddAbove {ξ₁ ξ₂ : Ω → ℝ}
    (hInt₁ : IsParametricIntegrable Pos 1 ξ₁) (hInt₂ : IsParametricIntegrable Pos 1 ξ₂)
    {α : ℝ} (hα : α ∈ Set.Ioo 0 1) :
    BddAbove {r : ℝ | α ≤ Pos {ω | r ≤ (ξ₁ + ξ₂) ω}} := by
  have hbdd₁ := upperLevelQuantile_bddAbove_of_integrableOn Pos hInt₁.2 hα.1
  have hbdd₂ := upperLevelQuantile_bddAbove_of_integrableOn Pos hInt₂.2 hα.1
  by_contra hnb
  rw [not_bddAbove_iff] at hnb
  let a := upperLevelQuantile Pos ξ₁ α + 1
  let b := upperLevelQuantile Pos ξ₂ α + 1
  have ha_lt : Pos {ω | a ≤ ξ₁ ω} < α := by
    by_contra hge
    exact (not_le.mpr (lt_add_one _)) (le_csSup hbdd₁ (not_lt.mp hge))
  have hb_lt : Pos {ω | b ≤ ξ₂ ω} < α := by
    by_contra hge
    exact (not_le.mpr (lt_add_one _)) (le_csSup hbdd₂ (not_lt.mp hge))
  obtain ⟨r, hr, hgt⟩ := hnb (a + b)
  have hsub : {ω | r ≤ (ξ₁ + ξ₂) ω} ⊆ {ω | a ≤ ξ₁ ω} ∪ {ω | b ≤ ξ₂ ω} := by
    intro ω hω
    by_contra hnot
    simp only [Set.mem_union, Set.mem_ofPred_eq, not_or, not_le] at hnot
    exact ((add_lt_add hnot.1 hnot.2).trans hgt).not_ge hω
  have hle_max : Pos {ω | r ≤ (ξ₁ + ξ₂) ω} ≤
      max (Pos {ω | a ≤ ξ₁ ω}) (Pos {ω | b ≤ ξ₂ ω}) := by
    rw [← Pos.apply_union]; exact Pos.mono hsub
  exact (hr.trans hle_max).not_gt (max_lt ha_lt hb_lt)

private lemma upperLevelQuantile_add_nonempty {ξ₁ ξ₂ : Ω → ℝ}
    (hind : IsPossibilisticIndep Pos ξ₁ ξ₂)
    (hInt₁ : IsParametricIntegrable Pos 1 ξ₁) (hInt₂ : IsParametricIntegrable Pos 1 ξ₂)
    {α : ℝ} (hα : α ∈ Set.Ioo 0 1) :
    {r : ℝ | α ≤ Pos {ω | r ≤ (ξ₁ + ξ₂) ω}}.Nonempty := by
  obtain ⟨r₁, hr₁⟩ := upperLevelQuantile_nonempty_of_integrableOn Pos hInt₁.1 hα.2
  obtain ⟨r₂, hr₂⟩ := upperLevelQuantile_nonempty_of_integrableOn Pos hInt₂.1 hα.2
  refine ⟨r₁ + r₂, ?_⟩
  have hsub : ξ₁ ⁻¹' Set.Ici r₁ ∩ ξ₂ ⁻¹' Set.Ici r₂ ⊆ {ω | r₁ + r₂ ≤ (ξ₁ + ξ₂) ω} :=
    fun ω hω ↦ add_le_add hω.1 hω.2
  have hmin : α ≤ min (Pos (ξ₁ ⁻¹' Set.Ici r₁)) (Pos (ξ₂ ⁻¹' Set.Ici r₂)) := le_min hr₁ hr₂
  rw [← hind (Set.Ici r₁) (Set.Ici r₂)] at hmin
  exact hmin.trans (Pos.mono hsub)

/-- Additivity of upper-level quantiles under pairwise possibilistic independence:
`u_{ξ₁ + ξ₂}(α) = u_{ξ₁}(α) + u_{ξ₂}(α)` for all `α ∈ (0, 1)`. -/
theorem upperLevelQuantile_add {ξ₁ ξ₂ : Ω → ℝ}
    (hind : IsPossibilisticIndep Pos ξ₁ ξ₂)
    (hInt₁ : IsParametricIntegrable Pos 1 ξ₁) (hInt₂ : IsParametricIntegrable Pos 1 ξ₂)
    {α : ℝ} (hα : α ∈ Set.Ioo 0 1) :
    upperLevelQuantile Pos (ξ₁ + ξ₂) α =
      upperLevelQuantile Pos ξ₁ α + upperLevelQuantile Pos ξ₂ α := by
  have hbdd₁ := upperLevelQuantile_bddAbove_of_integrableOn Pos hInt₁.2 hα.1
  have hbdd₂ := upperLevelQuantile_bddAbove_of_integrableOn Pos hInt₂.2 hα.1
  have hne₁ := upperLevelQuantile_nonempty_of_integrableOn Pos hInt₁.1 hα.2
  have hne₂ := upperLevelQuantile_nonempty_of_integrableOn Pos hInt₂.1 hα.2
  have hbdd_sum := upperLevelQuantile_add_bddAbove Pos hInt₁ hInt₂ hα
  have hne_sum := upperLevelQuantile_add_nonempty Pos hind hInt₁ hInt₂ hα
  apply le_antisymm
  · refine csSup_le hne_sum fun r hr ↦ ?_
    by_contra hlt
    have hgt : upperLevelQuantile Pos ξ₁ α + upperLevelQuantile Pos ξ₂ α < r := not_le.mp hlt
    let δ := (r - (upperLevelQuantile Pos ξ₁ α + upperLevelQuantile Pos ξ₂ α)) / 2
    have hδ : 0 < δ := div_pos (sub_pos.mpr hgt) two_pos
    let a := upperLevelQuantile Pos ξ₁ α + δ
    let b := upperLevelQuantile Pos ξ₂ α + δ
    have ha_lt : Pos {ω | a ≤ ξ₁ ω} < α := by
      by_contra hge
      exact (not_le.mpr (lt_add_of_pos_right _ hδ)) (le_csSup hbdd₁ (not_lt.mp hge))
    have hb_lt : Pos {ω | b ≤ ξ₂ ω} < α := by
      by_contra hge
      exact (not_le.mpr (lt_add_of_pos_right _ hδ)) (le_csSup hbdd₂ (not_lt.mp hge))
    have hab_eq : a + b = r := by dsimp [a, b, δ]; ring
    have hsub_union : {ω | r ≤ (ξ₁ + ξ₂) ω} ⊆ {ω | a ≤ ξ₁ ω} ∪ {ω | b ≤ ξ₂ ω} := by
      intro ω hω
      by_contra hnot
      simp only [Set.mem_union, Set.mem_ofPred_eq, not_or, not_le] at hnot
      have h1 : ξ₁ ω + ξ₂ ω < a + b := add_lt_add hnot.1 hnot.2
      rw [hab_eq] at h1
      exact h1.not_ge hω
    have hle_max : Pos {ω | r ≤ (ξ₁ + ξ₂) ω} ≤
        max (Pos {ω | a ≤ ξ₁ ω}) (Pos {ω | b ≤ ξ₂ ω}) := by
      rw [← Pos.apply_union]
      exact Pos.mono hsub_union
    exact (hr.trans hle_max).not_gt (max_lt ha_lt hb_lt)
  · refine le_of_forall_pos_le_add fun ε hε ↦ ?_
    obtain ⟨r₁, hr₁, hlt₁⟩ := exists_lt_of_lt_csSup hne₁ (sub_lt_self _ (half_pos hε))
    obtain ⟨r₂, hr₂, hlt₂⟩ := exists_lt_of_lt_csSup hne₂ (sub_lt_self _ (half_pos hε))
    have hr_mem : r₁ + r₂ ∈ {r : ℝ | α ≤ Pos {ω | r ≤ (ξ₁ + ξ₂) ω}} := by
      have hsub : ξ₁ ⁻¹' Set.Ici r₁ ∩ ξ₂ ⁻¹' Set.Ici r₂ ⊆ {ω | r₁ + r₂ ≤ (ξ₁ + ξ₂) ω} :=
        fun ω hω ↦ add_le_add hω.1 hω.2
      have hmin : α ≤ min (Pos (ξ₁ ⁻¹' Set.Ici r₁)) (Pos (ξ₂ ⁻¹' Set.Ici r₂)) := le_min hr₁ hr₂
      rw [← hind (Set.Ici r₁) (Set.Ici r₂)] at hmin
      exact hmin.trans (Pos.mono hsub)
    have hle : r₁ + r₂ ≤ upperLevelQuantile Pos (ξ₁ + ξ₂) α := le_csSup hbdd_sum hr_mem
    have hle1 : upperLevelQuantile Pos ξ₁ α - ε / 2 ≤ r₁ := hlt₁.le
    have hle2 : upperLevelQuantile Pos ξ₂ α - ε / 2 ≤ r₂ := hlt₂.le
    linarith

private lemma isParametricIntegrable_one_add {ξ₁ ξ₂ : Ω → ℝ}
    (hind : IsPossibilisticIndep Pos ξ₁ ξ₂)
    (hInt₁ : IsParametricIntegrable Pos 1 ξ₁) (hInt₂ : IsParametricIntegrable Pos 1 ξ₂) :
    IsParametricIntegrable Pos 1 (ξ₁ + ξ₂) := by
  have ht₁ := (parametricExpectation_one_eq_integral Pos hInt₁).1
  have ht₂ := (parametricExpectation_one_eq_integral Pos hInt₂).1
  have hsum_int : IntegrableOn (upperLevelQuantile Pos (ξ₁ + ξ₂)) (Set.Ioo 0 1) volume := by
    refine (ht₁.add ht₂).congr_fun (fun α hα ↦ ?_) measurableSet_Ioo
    exact (upperLevelQuantile_add Pos hind hInt₁ hInt₂ hα).symm
  let u := upperLevelQuantile Pos (ξ₁ + ξ₂)
  let F : ℝ → ℝ := fun r ↦ Pos {ω | r ≤ (ξ₁ + ξ₂) ω}
  have hF_anti : Antitone F := fun (_ _ : ℝ) hr ↦ Pos.mono fun _ h ↦ hr.trans h
  have hF_meas : Measurable F := hF_anti.measurable
  have hF_range : ∀ r : ℝ, 0 ≤ F r ∧ F r ≤ 1 := fun r ↦ ⟨Pos.apply_nonneg _, Pos.apply_le_one _⟩
  obtain ⟨hpos_tonelli, hneg_tonelli⟩ := lintegral_tail_eq_quantile_tonelli Pos
    (fun _ hα ↦ upperLevelQuantile_add_bddAbove Pos hInt₁ hInt₂ hα)
    (fun _ hα ↦ upperLevelQuantile_add_nonempty Pos hind hInt₁ hInt₂ hα)
  have h1F_int : IntegrableOn (fun r ↦ 1 - F r) (Set.Iic 0) volume := by
    rw [IntegrableOn, show (fun r ↦ 1 - F r) = ((fun _ : ℝ ↦ (1 : ℝ)) - F) by ext; rfl,
      ← lintegral_ofReal_ne_top_iff_integrable
        (measurable_const.sub hF_meas).aestronglyMeasurable
        (Eventually.of_forall fun r ↦ sub_nonneg.mpr (hF_range r).2)]
    change ∫⁻ r in Set.Iic (0 : ℝ), ENNReal.ofReal (1 - F r) ≠ ∞
    rw [hneg_tonelli, show (fun α ↦ ENNReal.ofReal (max 0 (-u α))) =
        fun α ↦ ENNReal.ofReal (max (-u α) 0) by ext α; rw [max_comm],
      lintegral_ofReal_ne_top_iff_integrable hsum_int.neg_part.aestronglyMeasurable
        (Eventually.of_forall fun _ ↦ le_max_right _ _)]
    exact hsum_int.neg_part
  have hF_int : IntegrableOn F (Set.Ici 0) volume := by
    rw [IntegrableOn, ← lintegral_ofReal_ne_top_iff_integrable
      hF_meas.aestronglyMeasurable (Eventually.of_forall fun r ↦ (hF_range r).1), hpos_tonelli,
      show (fun α ↦ ENNReal.ofReal (max 0 (u α))) = fun α ↦ ENNReal.ofReal (max (u α) 0) by
        ext α; rw [max_comm],
      lintegral_ofReal_ne_top_iff_integrable hsum_int.pos_part.aestronglyMeasurable
        (Eventually.of_forall fun _ ↦ le_max_right _ _)]
    exact hsum_int.pos_part
  rw [isParametricIntegrable_iff]
  refine ⟨?_, ?_⟩
  · have hneg := h1F_int.neg
    simpa [F, CompletePossibilityMeasure.parametricMeasure_one, Pi.neg_def, neg_sub] using hneg
  · simpa [F, CompletePossibilityMeasure.parametricMeasure_one] using hF_int

private theorem parametricExpectation_add_one {ξ₁ ξ₂ : Ω → ℝ}
    (hind : IsPossibilisticIndep Pos ξ₁ ξ₂)
    (hInt₁ : IsParametricIntegrable Pos 1 ξ₁) (hInt₂ : IsParametricIntegrable Pos 1 ξ₂) :
    parametricExpectation Pos 1 (ξ₁ + ξ₂) =
      parametricExpectation Pos 1 ξ₁ + parametricExpectation Pos 1 ξ₂ := by
  have ht₁ := parametricExpectation_one_eq_integral Pos hInt₁
  have ht₂ := parametricExpectation_one_eq_integral Pos hInt₂
  have ht₁₂ := parametricExpectation_one_eq_integral Pos
    (isParametricIntegrable_one_add Pos hind hInt₁ hInt₂)
  rw [ht₁₂.2, ht₁.2, ht₂.2, ← integral_add ht₁.1 ht₂.1]
  exact setIntegral_congr_fun measurableSet_Ioo fun α hα ↦
    upperLevelQuantile_add Pos hind hInt₁ hInt₂ hα

private lemma isParametricIntegrable_eq_convex_comb {lam : ℝ}
    {ξ : Ω → ℝ} :
    (IsParametricIntegrable Pos 1 ξ ∧ IsParametricIntegrable Pos 0 ξ) →
      IsParametricIntegrable Pos lam ξ := by
  rintro ⟨hI1, hI0⟩
  rw [isParametricIntegrable_iff] at hI1 hI0 ⊢
  have hlin1 : (fun r : ℝ ↦ Pos.parametricMeasure lam {ω | r ≤ ξ ω} - 1) =
      lam • (fun r : ℝ ↦ Pos.parametricMeasure 1 {ω | r ≤ ξ ω} - 1) +
        (1 - lam) • (fun r : ℝ ↦ Pos.parametricMeasure 0 {ω | r ≤ ξ ω} - 1) := by
    ext r; simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul]
    rw [Pos.parametricMeasure_apply, Pos.parametricMeasure_one, Pos.parametricMeasure_zero]; ring
  have hlin2 : (fun r : ℝ ↦ Pos.parametricMeasure lam {ω | r ≤ ξ ω}) =
      lam • (fun r : ℝ ↦ Pos.parametricMeasure 1 {ω | r ≤ ξ ω}) +
        (1 - lam) • (fun r : ℝ ↦ Pos.parametricMeasure 0 {ω | r ≤ ξ ω}) := by
    ext r; simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul]
    rw [Pos.parametricMeasure_apply, Pos.parametricMeasure_one, Pos.parametricMeasure_zero]
  refine ⟨?_, ?_⟩
  · rw [hlin1]; exact (hI1.1.smul lam).add (hI0.1.smul (1 - lam))
  · rw [hlin2]; exact (hI1.2.smul lam).add (hI0.2.smul (1 - lam))

/-- Every `lam ∈ (0, 1)` integrability hypothesis implies both endpoint integrabilities (`lam = 1`
and `lam = 0`). -/
theorem isParametricIntegrable_iff_one_zero {lam : ℝ} (h0 : 0 < lam) (h1 : lam < 1)
    (ξ : Ω → ℝ) :
    IsParametricIntegrable Pos lam ξ ↔
      IsParametricIntegrable Pos 1 ξ ∧ IsParametricIntegrable Pos 0 ξ := by
  refine ⟨fun hI ↦ ?_, isParametricIntegrable_eq_convex_comb Pos⟩
  have hmeas1 : Measurable fun r : ℝ ↦ Pos.parametricMeasure 1 {ω | r ≤ ξ ω} :=
    (parametricMeasure_ge_antitone' Pos zero_le_one le_rfl ξ).measurable
  have hmeas0 : Measurable fun r : ℝ ↦ Pos.parametricMeasure 0 {ω | r ≤ ξ ω} :=
    (parametricMeasure_ge_antitone' Pos le_rfl zero_le_one ξ).measurable
  have hm1_le : ∀ r : ℝ, Pos.parametricMeasure 1 {ω | r ≤ ξ ω} ≤
      lam⁻¹ * Pos.parametricMeasure lam {ω | r ≤ ξ ω} := fun r ↦ by
    rw [Pos.parametricMeasure_one, Pos.parametricMeasure_apply]
    have hNn := Pos.necessity.apply_nonneg {ω | r ≤ ξ ω}
    calc Pos {ω | r ≤ ξ ω} = lam⁻¹ * (lam * Pos {ω | r ≤ ξ ω}) := by
          rw [← mul_assoc, inv_mul_cancel₀ h0.ne', one_mul]
      _ ≤ lam⁻¹ * (lam * Pos {ω | r ≤ ξ ω} + (1 - lam) * Pos.necessity {ω | r ≤ ξ ω}) :=
          mul_le_mul_of_nonneg_left (by nlinarith [sub_nonneg.mpr h1.le]) (inv_nonneg.mpr h0.le)
  have hm1_sub : ∀ r : ℝ, 1 - Pos.parametricMeasure 1 {ω | r ≤ ξ ω} ≤
      lam⁻¹ * (1 - Pos.parametricMeasure lam {ω | r ≤ ξ ω}) := fun r ↦ by
    have hPle : Pos {ω | r ≤ ξ ω} ≤ 1 := Pos.apply_le_one _
    have hNle : Pos.necessity {ω | r ≤ ξ ω} ≤ 1 := Pos.necessity.apply_le_one _
    rw [Pos.parametricMeasure_one, Pos.parametricMeasure_apply]
    calc 1 - Pos {ω | r ≤ ξ ω} = lam⁻¹ * (lam * (1 - Pos {ω | r ≤ ξ ω})) := by
          rw [← mul_assoc, inv_mul_cancel₀ h0.ne', one_mul]
      _ ≤ lam⁻¹ * (1 - (lam * Pos {ω | r ≤ ξ ω} + (1 - lam) * Pos.necessity {ω | r ≤ ξ ω})) :=
          mul_le_mul_of_nonneg_left (by nlinarith [sub_nonneg.mpr h1.le]) (inv_nonneg.mpr h0.le)
  have hm0_le : ∀ r : ℝ, Pos.parametricMeasure 0 {ω | r ≤ ξ ω} ≤
      (1 - lam)⁻¹ * Pos.parametricMeasure lam {ω | r ≤ ξ ω} := fun r ↦ by
    have hPn := Pos.apply_nonneg {ω | r ≤ ξ ω}
    rw [Pos.parametricMeasure_zero, Pos.parametricMeasure_apply]
    calc Pos.necessity {ω | r ≤ ξ ω} = (1 - lam)⁻¹ * ((1 - lam) * Pos.necessity {ω | r ≤ ξ ω}) :=
          by rw [← mul_assoc, inv_mul_cancel₀ (sub_pos.mpr h1).ne', one_mul]
      _ ≤ (1 - lam)⁻¹ * (lam * Pos {ω | r ≤ ξ ω} + (1 - lam) * Pos.necessity {ω | r ≤ ξ ω}) :=
          mul_le_mul_of_nonneg_left (by nlinarith [h0.le]) (inv_nonneg.mpr (sub_pos.mpr h1).le)
  have hm0_sub : ∀ r : ℝ, 1 - Pos.parametricMeasure 0 {ω | r ≤ ξ ω} ≤
      (1 - lam)⁻¹ * (1 - Pos.parametricMeasure lam {ω | r ≤ ξ ω}) := fun r ↦ by
    have hPle : Pos {ω | r ≤ ξ ω} ≤ 1 := Pos.apply_le_one _
    rw [Pos.parametricMeasure_zero, Pos.parametricMeasure_apply]
    calc 1 - Pos.necessity {ω | r ≤ ξ ω} =
          (1 - lam)⁻¹ * ((1 - lam) * (1 - Pos.necessity {ω | r ≤ ξ ω})) := by
          rw [← mul_assoc, inv_mul_cancel₀ (sub_pos.mpr h1).ne', one_mul]
      _ ≤ (1 - lam)⁻¹ *
            (1 - (lam * Pos {ω | r ≤ ξ ω} + (1 - lam) * Pos.necessity {ω | r ≤ ξ ω})) :=
          mul_le_mul_of_nonneg_left (by nlinarith [h0.le]) (inv_nonneg.mpr (sub_pos.mpr h1).le)
  rw [isParametricIntegrable_iff, isParametricIntegrable_iff]
  refine ⟨⟨?_, ?_⟩, ⟨?_, ?_⟩⟩
  · exact ((hI.1.neg).smul lam⁻¹).mono (hmeas1.sub measurable_const).aestronglyMeasurable
      (Eventually.of_forall fun r ↦ by
        change |Pos.parametricMeasure 1 {ω | r ≤ ξ ω} - 1| ≤
          |lam⁻¹ * -(Pos.parametricMeasure lam {ω | r ≤ ξ ω} - 1)|
        rw [abs_of_nonpos (sub_nonpos.mpr (Pos.parametricMeasure_le_one le_rfl _)),
          abs_of_nonneg (mul_nonneg (inv_nonneg.mpr h0.le) (by
            linarith [Pos.parametricMeasure_le_one h1.le {ω | r ≤ ξ ω}]))]
        simpa [neg_sub] using hm1_sub r)
  · exact (hI.2.smul lam⁻¹).mono hmeas1.aestronglyMeasurable (Eventually.of_forall fun r ↦ by
      change |Pos.parametricMeasure 1 {ω | r ≤ ξ ω}| ≤
        |lam⁻¹ * Pos.parametricMeasure lam {ω | r ≤ ξ ω}|
      rw [abs_of_nonneg (Pos.parametricMeasure_nonneg zero_le_one _),
        abs_of_nonneg (mul_nonneg (inv_nonneg.mpr h0.le)
          (Pos.parametricMeasure_nonneg h0.le {ω | r ≤ ξ ω}))]
      exact hm1_le r)
  · exact ((hI.1.neg).smul (1 - lam)⁻¹).mono (hmeas0.sub measurable_const).aestronglyMeasurable
      (Eventually.of_forall fun r ↦ by
        change |Pos.parametricMeasure 0 {ω | r ≤ ξ ω} - 1| ≤
          |(1 - lam)⁻¹ * -(Pos.parametricMeasure lam {ω | r ≤ ξ ω} - 1)|
        rw [abs_of_nonpos (sub_nonpos.mpr (Pos.parametricMeasure_le_one zero_le_one _)),
          abs_of_nonneg (mul_nonneg (inv_nonneg.mpr (sub_pos.mpr h1).le) (by
            linarith [Pos.parametricMeasure_le_one h1.le {ω | r ≤ ξ ω}]))]
        simpa [neg_sub] using hm0_sub r)
  · exact (hI.2.smul (1 - lam)⁻¹).mono hmeas0.aestronglyMeasurable (Eventually.of_forall fun r ↦ by
      change |Pos.parametricMeasure 0 {ω | r ≤ ξ ω}| ≤
        |(1 - lam)⁻¹ * Pos.parametricMeasure lam {ω | r ≤ ξ ω}|
      rw [abs_of_nonneg (Pos.parametricMeasure_nonneg le_rfl _),
        abs_of_nonneg (mul_nonneg (inv_nonneg.mpr (sub_pos.mpr h1).le)
          (Pos.parametricMeasure_nonneg h0.le {ω | r ≤ ξ ω}))]
      exact hm0_le r)

/-- Convex combination decomposition of `parametricExpectation`: whenever `ξ` is integrable at both
`1` and `0`, `E_λ(ξ) = λ E_1(ξ) + (1 - λ) E_0(ξ)`. -/
theorem parametricExpectation_eq_convex_comb (lam : ℝ) {ξ : Ω → ℝ}
    (hI1 : IsParametricIntegrable Pos 1 ξ) (hI0 : IsParametricIntegrable Pos 0 ξ) :
    parametricExpectation Pos lam ξ =
      lam * parametricExpectation Pos 1 ξ + (1 - lam) * parametricExpectation Pos 0 ξ := by
  have hg : ∫ r in Set.Iic (0 : ℝ), (Pos.parametricMeasure lam {ω | r ≤ ξ ω} - 1) =
      lam * (∫ r in Set.Iic (0 : ℝ), (Pos.parametricMeasure 1 {ω | r ≤ ξ ω} - 1)) +
        (1 - lam) * ∫ r in Set.Iic (0 : ℝ), (Pos.parametricMeasure 0 {ω | r ≤ ξ ω} - 1) := by
    have hfun : (fun r : ℝ ↦ Pos.parametricMeasure lam {ω | r ≤ ξ ω} - 1) =
        fun r ↦ lam * (Pos.parametricMeasure 1 {ω | r ≤ ξ ω} - 1) +
          (1 - lam) * (Pos.parametricMeasure 0 {ω | r ≤ ξ ω} - 1) := by
      ext r
      rw [Pos.parametricMeasure_apply, Pos.parametricMeasure_one, Pos.parametricMeasure_zero]; ring
    rw [hfun, integral_add (hI1.1.const_mul lam) (hI0.1.const_mul (1 - lam)),
      integral_const_mul, integral_const_mul]
  have hh : ∫ r in Set.Ici (0 : ℝ), Pos.parametricMeasure lam {ω | r ≤ ξ ω} =
      lam * (∫ r in Set.Ici (0 : ℝ), Pos.parametricMeasure 1 {ω | r ≤ ξ ω}) +
        (1 - lam) * ∫ r in Set.Ici (0 : ℝ), Pos.parametricMeasure 0 {ω | r ≤ ξ ω} := by
    have hfun : (fun r : ℝ ↦ Pos.parametricMeasure lam {ω | r ≤ ξ ω}) =
        fun r ↦ lam * Pos.parametricMeasure 1 {ω | r ≤ ξ ω} +
          (1 - lam) * Pos.parametricMeasure 0 {ω | r ≤ ξ ω} := by
      ext r
      rw [Pos.parametricMeasure_apply, Pos.parametricMeasure_one, Pos.parametricMeasure_zero]
    rw [hfun, integral_add (hI1.2.const_mul lam) (hI0.2.const_mul (1 - lam)),
      integral_const_mul, integral_const_mul]
  rw [parametricExpectation_apply, parametricExpectation_apply, parametricExpectation_apply, hg, hh]
  ring

/-- Independent sum preserves `IsParametricIntegrable Pos lam` for every `lam ∈ [0, 1]`. -/
theorem isParametricIntegrable_add {lam : ℝ} (h0 : 0 ≤ lam) (h1 : lam ≤ 1) {ξ₁ ξ₂ : Ω → ℝ}
    (hind : IsPossibilisticIndep Pos ξ₁ ξ₂)
    (hInt₁ : IsParametricIntegrable Pos lam ξ₁) (hInt₂ : IsParametricIntegrable Pos lam ξ₂) :
    IsParametricIntegrable Pos lam (ξ₁ + ξ₂) := by
  rcases eq_or_lt_of_le h0 with rfl | h0'
  · rw [show (0 : ℝ) = 1 - 1 by ring, ← isParametricIntegrable_neg_iff Pos zero_le_one le_rfl,
      neg_add]
    exact isParametricIntegrable_one_add Pos (isPossibilisticIndep_neg hind)
      ((isParametricIntegrable_neg_iff Pos zero_le_one le_rfl ξ₁).mpr (by simpa using hInt₁))
      ((isParametricIntegrable_neg_iff Pos zero_le_one le_rfl ξ₂).mpr (by simpa using hInt₂))
  rcases eq_or_lt_of_le h1 with rfl | h1'
  · exact isParametricIntegrable_one_add Pos hind hInt₁ hInt₂
  have ⟨h1_1, h1_0⟩ := (isParametricIntegrable_iff_one_zero Pos h0' h1' ξ₁).mp hInt₁
  have ⟨h2_1, h2_0⟩ := (isParametricIntegrable_iff_one_zero Pos h0' h1' ξ₂).mp hInt₂
  have hsum1 := isParametricIntegrable_one_add Pos hind h1_1 h2_1
  have hsum0 : IsParametricIntegrable Pos 0 (ξ₁ + ξ₂) := by
    rw [show (0 : ℝ) = 1 - 1 by ring, ← isParametricIntegrable_neg_iff Pos zero_le_one le_rfl,
      neg_add]
    exact isParametricIntegrable_one_add Pos (isPossibilisticIndep_neg hind)
      ((isParametricIntegrable_neg_iff Pos zero_le_one le_rfl ξ₁).mpr (by simpa using h1_0))
      ((isParametricIntegrable_neg_iff Pos zero_le_one le_rfl ξ₂).mpr (by simpa using h2_0))
  exact isParametricIntegrable_eq_convex_comb Pos ⟨hsum1, hsum0⟩

/-- Additivity of `parametricExpectation` for possibilistically independent fuzzy variables:
for every `lam ∈ [0, 1]`, `E_λ(ξ₁ + ξ₂) = E_λ(ξ₁) + E_λ(ξ₂)`. -/
theorem parametricExpectation_add {lam : ℝ} (h0 : 0 ≤ lam) (h1 : lam ≤ 1) {ξ₁ ξ₂ : Ω → ℝ}
    (hind : IsPossibilisticIndep Pos ξ₁ ξ₂)
    (hInt₁ : IsParametricIntegrable Pos lam ξ₁) (hInt₂ : IsParametricIntegrable Pos lam ξ₂) :
    parametricExpectation Pos lam (ξ₁ + ξ₂) =
      parametricExpectation Pos lam ξ₁ + parametricExpectation Pos lam ξ₂ := by
  rcases eq_or_lt_of_le h0 with rfl | h0'
  · have hI₁ : IsParametricIntegrable Pos 1 (-ξ₁) :=
      (isParametricIntegrable_neg_iff Pos zero_le_one le_rfl ξ₁).mpr (by simpa using hInt₁)
    have hI₂ : IsParametricIntegrable Pos 1 (-ξ₂) :=
      (isParametricIntegrable_neg_iff Pos zero_le_one le_rfl ξ₂).mpr (by simpa using hInt₂)
    have hneg := parametricExpectation_add_one Pos (isPossibilisticIndep_neg hind) hI₁ hI₂
    have hE₁ : parametricExpectation Pos 1 (-ξ₁) = -parametricExpectation Pos 0 ξ₁ := by
      simpa using parametricExpectation_neg Pos zero_le_one le_rfl ξ₁
    have hE₂ : parametricExpectation Pos 1 (-ξ₂) = -parametricExpectation Pos 0 ξ₂ := by
      simpa using parametricExpectation_neg Pos zero_le_one le_rfl ξ₂
    have hE₁₂ : parametricExpectation Pos 1 (-ξ₁ + -ξ₂) =
        -parametricExpectation Pos 0 (ξ₁ + ξ₂) := by
      simpa [neg_add, add_comm] using parametricExpectation_neg Pos zero_le_one le_rfl (ξ₁ + ξ₂)
    linarith
  rcases eq_or_lt_of_le h1 with rfl | h1'
  · exact parametricExpectation_add_one Pos hind hInt₁ hInt₂
  have ⟨h1_1, h1_0⟩ := (isParametricIntegrable_iff_one_zero Pos h0' h1' ξ₁).mp hInt₁
  have ⟨h2_1, h2_0⟩ := (isParametricIntegrable_iff_one_zero Pos h0' h1' ξ₂).mp hInt₂
  have hsum1 := parametricExpectation_add_one Pos hind h1_1 h2_1
  have hsum0 : parametricExpectation Pos 0 (ξ₁ + ξ₂) =
      parametricExpectation Pos 0 ξ₁ + parametricExpectation Pos 0 ξ₂ := by
    have hI₁ : IsParametricIntegrable Pos 1 (-ξ₁) :=
      (isParametricIntegrable_neg_iff Pos zero_le_one le_rfl ξ₁).mpr (by simpa using h1_0)
    have hI₂ : IsParametricIntegrable Pos 1 (-ξ₂) :=
      (isParametricIntegrable_neg_iff Pos zero_le_one le_rfl ξ₂).mpr (by simpa using h2_0)
    have hneg := parametricExpectation_add_one Pos (isPossibilisticIndep_neg hind) hI₁ hI₂
    have hE₁ : parametricExpectation Pos 1 (-ξ₁) = -parametricExpectation Pos 0 ξ₁ := by
      simpa using parametricExpectation_neg Pos zero_le_one le_rfl ξ₁
    have hE₂ : parametricExpectation Pos 1 (-ξ₂) = -parametricExpectation Pos 0 ξ₂ := by
      simpa using parametricExpectation_neg Pos zero_le_one le_rfl ξ₂
    have hE₁₂ : parametricExpectation Pos 1 (-ξ₁ + -ξ₂) =
        -parametricExpectation Pos 0 (ξ₁ + ξ₂) := by
      simpa [neg_add, add_comm] using parametricExpectation_neg Pos zero_le_one le_rfl (ξ₁ + ξ₂)
    linarith
  have hInt_sum1 : IsParametricIntegrable Pos 1 (ξ₁ + ξ₂) :=
    isParametricIntegrable_one_add Pos hind h1_1 h2_1
  have hInt_sum0 : IsParametricIntegrable Pos 0 (ξ₁ + ξ₂) :=
    isParametricIntegrable_add Pos le_rfl zero_le_one hind h1_0 h2_0
  rw [parametricExpectation_eq_convex_comb Pos lam hInt_sum1 hInt_sum0,
    parametricExpectation_eq_convex_comb Pos lam h1_1 h1_0,
    parametricExpectation_eq_convex_comb Pos lam h2_1 h2_0, hsum1, hsum0]
  ring

/-- Translation equivariance of `parametricExpectation`: for every `lam ∈ [0, 1]` and
`IsParametricIntegrable Pos lam ξ`, `E_λ(ξ + c) = E_λ(ξ) + c`. -/
theorem parametricExpectation_add_const {lam : ℝ} (h0 : 0 ≤ lam) (h1 : lam ≤ 1) {ξ : Ω → ℝ}
    (hInt : IsParametricIntegrable Pos lam ξ) (c : ℝ) :
    parametricExpectation Pos lam (fun ω ↦ ξ ω + c) = parametricExpectation Pos lam ξ + c := by
  have hIc : IsParametricIntegrable Pos lam (fun _ : Ω ↦ c) :=
    isParametricIntegrable_of_pos_bounded Pos h0 h1
      (a := c) (b := c) (by simp) (by simp)
  have hadd := parametricExpectation_add Pos h0 h1
    (isPossibilisticIndep_const_right Pos ξ c) hInt hIc
  have hsum : (ξ + fun _ : Ω ↦ c) = fun ω ↦ ξ ω + c := rfl
  rw [hsum, parametricExpectation_const Pos h0 h1 c] at hadd
  exact hadd

/-- Constant subtraction equivariance of `parametricExpectation`: for every `lam ∈ [0, 1]` and
`IsParametricIntegrable Pos lam ξ`, `E_λ(ξ - c) = E_λ(ξ) - c`. -/
theorem parametricExpectation_sub_const {lam : ℝ} (h0 : 0 ≤ lam) (h1 : lam ≤ 1) {ξ : Ω → ℝ}
    (hInt : IsParametricIntegrable Pos lam ξ) (c : ℝ) :
    parametricExpectation Pos lam (fun ω ↦ ξ ω - c) = parametricExpectation Pos lam ξ - c := by
  simp_rw [sub_eq_add_neg]
  exact parametricExpectation_add_const Pos h0 h1 hInt (-c)

private lemma isParametricIntegrable_finset_sum {ι : Type*} {lam : ℝ}
    (h0 : 0 ≤ lam) (h1 : lam ≤ 1) {ξ : ι → Ω → ℝ} (hind : IsPossibilisticIndepFamily Pos ξ)
    (f : ι → ℝ → ℝ) (s : Finset ι)
    (hInt : ∀ j ∈ s, IsParametricIntegrable Pos lam (fun ω ↦ f j (ξ j ω))) :
    IsParametricIntegrable Pos lam (fun ω ↦ ∑ j ∈ s, f j (ξ j ω)) := by
  classical
  induction s using Finset.induction with
  | empty =>
      simpa using isParametricIntegrable_of_pos_bounded Pos h0 h1
        (a := 0) (b := 0) (by simp) (by simp)
  | insert j t hjt iht =>
      have htInt : IsParametricIntegrable Pos lam (fun ω ↦ ∑ k ∈ t, f k (ξ k ω)) :=
        iht (fun k hk ↦ hInt k (Finset.mem_insert_of_mem hk))
      have hjInt := hInt j (Finset.mem_insert_self j t)
      have hadd := isParametricIntegrable_add Pos h0 h1 (hind.indep_sum f hjt) hjInt htInt
      have hfun : ((fun ω ↦ f j (ξ j ω)) + fun ω ↦ ∑ k ∈ t, f k (ξ k ω)) =
          fun ω ↦ ∑ k ∈ insert j t, f k (ξ k ω) := by
        ext ω; simp [Finset.sum_insert hjt]
      rwa [hfun] at hadd

/-- Finite sum linearity of `parametricExpectation` over a mutually independent family
`IsPossibilisticIndepFamily Pos ξ`: for any `s : Finset ι`, weights `f : ι → ℝ → ℝ`, and
`lam ∈ [0, 1]`, `E_λ(∑ i ∈ s, f i ∘ ξ i) = ∑ i ∈ s, E_λ(f i ∘ ξ i)`. -/
theorem parametricExpectation_sum {ι : Type*} {lam : ℝ} (h0 : 0 ≤ lam)
    (h1 : lam ≤ 1) {ξ : ι → Ω → ℝ} (hind : IsPossibilisticIndepFamily Pos ξ)
    (f : ι → ℝ → ℝ) (s : Finset ι)
    (hInt : ∀ i ∈ s, IsParametricIntegrable Pos lam (fun ω ↦ f i (ξ i ω))) :
    parametricExpectation Pos lam (fun ω ↦ ∑ i ∈ s, f i (ξ i ω)) =
      ∑ i ∈ s, parametricExpectation Pos lam (fun ω ↦ f i (ξ i ω)) := by
  classical
  induction s using Finset.induction with
  | empty => simp [parametricExpectation_const Pos h0 h1 0]
  | insert i s hi ih =>
      have hiInt : IsParametricIntegrable Pos lam (fun ω ↦ f i (ξ i ω)) :=
        hInt i (Finset.mem_insert_self i s)
      have hsInt : ∀ j ∈ s, IsParametricIntegrable Pos lam (fun ω ↦ f j (ξ j ω)) :=
        fun j hj ↦ hInt j (Finset.mem_insert_of_mem hj)
      have hsumInt := isParametricIntegrable_finset_sum Pos h0 h1 hind f s hsInt
      have hind_is := hind.indep_sum f hi
      have hadd := parametricExpectation_add Pos h0 h1 hind_is hiInt hsumInt
      have hfun : ((fun ω ↦ f i (ξ i ω)) + fun ω ↦ ∑ j ∈ s, f j (ξ j ω)) =
          fun ω ↦ ∑ j ∈ insert i s, f j (ξ j ω) := by
        ext ω; simp [Finset.sum_insert hi]
      rw [hfun] at hadd
      rw [hadd, ih hsInt, Finset.sum_insert hi]

end QuantilesAndLinearity

end ProbabilityTheory
