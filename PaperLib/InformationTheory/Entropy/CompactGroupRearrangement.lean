module

public import PaperLib.InformationTheory.Entropy.CompactGroup
public import PaperLib.MeasureTheory.Group.CompactPollard
public import Mathlib.Analysis.Normed.Group.AddCircle

import Mathlib.Analysis.Fourier.AddCircle
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
import Mathlib.MeasureTheory.Integral.Layercake
import Mathlib.MeasureTheory.Integral.Prod

/-!
# Symmetric Decreasing Rearrangement and Convolution Entropy Majorization on Compact Groups

This module develops symmetric decreasing rearrangement onto the unit circle `AddCircle (1 : ℝ)`
for nonnegative measurable functions on compact Hausdorff abelian groups, together with the
convolution majorization inequality and Kullback–Leibler / Haar differential entropy rearrangement
inequalities on compact connected abelian groups.

## Main definitions

- `PaperLib.InformationTheory.symmCircleArc`: symmetric open arcs
  `{θ : AddCircle (1 : ℝ) | 2 * ‖θ‖ < s}`.
- `PaperLib.InformationTheory.circleSymmRearr`: circle symmetric decreasing rearrangement of an
  `ℝ≥0∞`-valued function on a compact abelian group.

## Main results

- `PaperLib.InformationTheory.volume_symmCircleArc`: Haar measure of `symmCircleArc s` equals
  `ENNReal.ofReal s` for `0 ≤ s ≤ 1`.
- `PaperLib.InformationTheory.map_circleSymmRearr_eq_map`: equimeasurability of
  `circleSymmRearr f` with `f`.
- `PaperLib.InformationTheory.klDiv_withDensity_circleSymmRearr_eq`: invariance of Kullback–Leibler
  divergence under circle symmetric decreasing rearrangement.
- `PaperLib.InformationTheory.setConvMeasure_symmCircleArc_eq`: exact formula for the set
  convolution of two symmetric arcs on `AddCircle (1 : ℝ)`.
- `PaperLib.InformationTheory.setIntegral_setConvMeasure_le_symmCircleArc`: convolution majorization
  for indicator functions on compact connected abelian groups.
- `PaperLib.InformationTheory.setLIntegral_conv_le_circleSymmRearr`: layer-cake lifting of
  convolution majorization to nonnegative measurable functions.
- `PaperLib.InformationTheory.klDiv_conv_le_circleSymmRearr`: Kullback–Leibler divergence
  majorization under convolution via circle symmetric decreasing rearrangement.
- `PaperLib.InformationTheory.haarDiffEntropy_circleSymmRearr_le_conv`: Haar differential entropy
  rearrangement inequality on compact connected abelian groups.

## References

- J. H. B. Kemperman, *On products of sets in a locally compact group*, Fundamenta Mathematicae
  **56** (1964), 51–68, DOI: `10.4064/fm-56-1-51-68`.
- L. Wang and M. Madiman, *Beyond the entropy power inequality, via rearrangements*, IEEE
  Transactions on Information Theory **60** (2014), no. 9, 5116–5137,
  DOI: `10.1109/TIT.2014.2338852`.
- A. Baernstein II, *Symmetrization in Analysis*, New Mathematical Monographs **36**, Cambridge
  University Press, Cambridge, 2019, DOI: `10.1017/9781139020244`.
* Sharang M. Sriramu, Lampros Gavalakis, Ioannis Kontoyiannis, Aaron B. Wagner, *Polarization on
  Bounded Euclidean Spaces and More General Compact Groups*, arXiv:2610.32760 (2026) (source
  licensed under CC BY 4.0).
-/

public section

open Filter MeasureTheory ProbabilityTheory Set
open InformationTheory PaperLib.MeasureTheory
open scoped ENNReal NNReal Topology

namespace PaperLib.InformationTheory

/-! ### 1. Symmetric open arcs and circle symmetric decreasing rearrangement -/

section SymmCircleArc

/-- The symmetric open arc `{θ : AddCircle (1 : ℝ) | 2 * ‖θ‖ < s}` of Haar measure `s`
for `0 ≤ s ≤ 1`. -/
@[expose]
noncomputable def symmCircleArc (s : ℝ) : Set (AddCircle (1 : ℝ)) :=
  {θ | 2 * ‖θ‖ < s}

/-- Membership characterization for `symmCircleArc`. -/
@[simp]
theorem mem_symmCircleArc {s : ℝ} {θ : AddCircle (1 : ℝ)} :
    θ ∈ symmCircleArc s ↔ 2 * ‖θ‖ < s := Iff.rfl

/-- `symmCircleArc s` is open in `AddCircle (1 : ℝ)`. -/
theorem isOpen_symmCircleArc (s : ℝ) : IsOpen (symmCircleArc s) :=
  isOpen_lt (continuous_const.mul continuous_norm) continuous_const

/-- `symmCircleArc s` is Borel measurable. -/
theorem measurableSet_symmCircleArc (s : ℝ) : MeasurableSet (symmCircleArc s) :=
  (isOpen_symmCircleArc s).measurableSet

/-- `symmCircleArc` is monotone in its length parameter. -/
theorem symmCircleArc_mono : Monotone symmCircleArc := by
  intro s₁ s₂ h θ hθ
  exact lt_of_lt_of_le hθ h

/-- For `s ≤ 0`, `symmCircleArc s` is empty. -/
@[simp]
theorem symmCircleArc_of_nonpos {s : ℝ} (hs : s ≤ 0) : symmCircleArc s = ∅ := by
  ext θ
  simp only [mem_symmCircleArc, mem_empty_iff_false, iff_false, not_lt]
  linarith [norm_nonneg θ]

/-- Negation symmetry of `symmCircleArc`. -/
theorem neg_mem_symmCircleArc_iff {s : ℝ} {θ : AddCircle (1 : ℝ)} :
    -θ ∈ symmCircleArc s ↔ θ ∈ symmCircleArc s := by
  simp [symmCircleArc]

private lemma preimage_symmCircleArc_inter_Ioc {s : ℝ} (hs1 : s ≤ 1) :
    (Ioc (-1 / 2 : ℝ) (1 / 2)) ∩
      (QuotientAddGroup.mk : ℝ → AddCircle (1 : ℝ)) ⁻¹' symmCircleArc s =
      Ioo (-s / 2) (s / 2) := by
  ext x
  simp only [mem_inter_iff, mem_Ioc, mem_preimage, mem_symmCircleArc, mem_Ioo]
  constructor
  · rintro ⟨⟨hx1, hx2⟩, hnorm⟩
    have habs : |x| ≤ |(1 : ℝ)| / 2 := by
      rw [abs_one, abs_le]
      exact ⟨by linarith, hx2⟩
    have hEq : ‖(x : AddCircle (1 : ℝ))‖ = |x| :=
      (AddCircle.norm_coe_eq_abs_iff (1 : ℝ) one_ne_zero).mpr habs
    rw [hEq] at hnorm
    have hlt : |x| < s / 2 := by linarith
    exact ⟨by linarith [(abs_lt.mp hlt).1], (abs_lt.mp hlt).2⟩
  · rintro ⟨hx1, hx2⟩
    have hlt : |x| < s / 2 := abs_lt.mpr ⟨by linarith, hx2⟩
    have habs : |x| ≤ |(1 : ℝ)| / 2 := by
      rw [abs_one]
      linarith
    have hEq : ‖(x : AddCircle (1 : ℝ))‖ = |x| :=
      (AddCircle.norm_coe_eq_abs_iff (1 : ℝ) one_ne_zero).mpr habs
    refine ⟨⟨by linarith, by linarith⟩, ?_⟩
    rw [hEq]
    linarith

/-- For `s ≤ 1`, the Haar measure of `symmCircleArc s` on `AddCircle (1 : ℝ)` equals
`ENNReal.ofReal s`. -/
theorem volume_symmCircleArc {s : ℝ} (hs1 : s ≤ 1) :
    (volume : Measure (AddCircle (1 : ℝ))) (symmCircleArc s) = ENNReal.ofReal s := by
  have : Fact (0 < (1 : ℝ)) := ⟨by norm_num⟩
  have hmp := AddCircle.measurePreserving_mk (1 : ℝ) (-1 / 2)
  have hpre := hmp.measure_preimage (measurableSet_symmCircleArc s).nullMeasurableSet
  rw [Measure.restrict_apply' measurableSet_Ioc] at hpre
  rw [show (-1 / 2 : ℝ) + 1 = 1 / 2 by norm_num, Set.inter_comm] at hpre
  rw [← hpre, preimage_symmCircleArc_inter_Ioc hs1, Real.volume_Ioo]
  congr 1; ring

end SymmCircleArc

section CircleSymmRearr

variable {G : Type*} [AddCommGroup G] [TopologicalSpace G] [IsTopologicalAddGroup G]
  [CompactSpace G] [MeasurableSpace G] [BorelSpace G]

/-- The **circle symmetric decreasing rearrangement** `f^# : AddCircle (1 : ℝ) → ℝ≥0∞` of a
function `f : G → ℝ≥0∞` on a compact abelian group `G`. -/
noncomputable def circleSymmRearr (f : G → ℝ≥0∞) (θ : AddCircle (1 : ℝ)) : ℝ≥0∞ :=
  sSup {t : ℝ≥0∞ | ENNReal.ofReal (2 * ‖θ‖) < Measure.addHaarProbMeasure G {x | t < f x}}

/-- Strict superlevel characterization of `circleSymmRearr`: `t < f^#(θ)` if and only if
`2‖θ‖ < μ {x | t < f x}`. -/
theorem lt_circleSymmRearr_iff (f : G → ℝ≥0∞) (θ : AddCircle (1 : ℝ)) (t : ℝ≥0∞) :
    t < circleSymmRearr f θ ↔
      ENNReal.ofReal (2 * ‖θ‖) < Measure.addHaarProbMeasure G {x | t < f x} := by
  set μ := Measure.addHaarProbMeasure G
  constructor
  · intro ht
    rcases lt_sSup_iff.mp ht with ⟨s, hsS, hts⟩
    exact lt_of_lt_of_le hsS (measure_mono fun _ hx ↦ lt_trans hts hx)
  · intro htS
    have ht_ne_top : t ≠ ⊤ := fun htop ↦ by
      rw [htop, show {x : G | ⊤ < f x} = ∅ by ext x; simp, measure_empty] at htS
      exact not_lt_zero htS
    set E : ℕ → Set G := fun n ↦ {x : G | t + ((n : ℝ≥0∞) + 1)⁻¹ < f x}
    have hE_mono : Monotone E := fun m n hmn x (hx : t + ((m : ℝ≥0∞) + 1)⁻¹ < f x) ↦
      lt_of_le_of_lt (by
        have hle : ((n : ℝ≥0∞) + 1)⁻¹ ≤ ((m : ℝ≥0∞) + 1)⁻¹ :=
          ENNReal.inv_le_inv.mpr (by exact_mod_cast Nat.add_le_add_right hmn 1)
        gcongr) hx
    have hE_union : (⋃ n : ℕ, E n) = {x : G | t < f x} := by
      ext x
      simp only [mem_iUnion, mem_ofPred_eq, E]
      refine ⟨fun ⟨_, hn⟩ ↦ lt_of_le_of_lt le_self_add hn, fun hx ↦ ?_⟩
      by_cases hfx : f x = ⊤
      · exact ⟨0, by rw [hfx]; exact ENNReal.add_lt_top.mpr ⟨ht_ne_top.lt_top, by simp⟩⟩
      · obtain ⟨n, hn⟩ := exists_nat_one_div_lt
          (sub_pos.mpr ((ENNReal.toReal_lt_toReal ht_ne_top hfx).mpr hx))
        have hpos : ((n : ℝ≥0∞) + 1)⁻¹ ≠ ⊤ := by simp
        refine ⟨n, ?_⟩
        rw [← ENNReal.toReal_lt_toReal (ENNReal.add_ne_top.mpr ⟨ht_ne_top, hpos⟩) hfx,
          ENNReal.toReal_add ht_ne_top hpos, ENNReal.toReal_inv,
          ENNReal.toReal_add (ENNReal.natCast_ne_top n) ENNReal.one_ne_top,
          ENNReal.toReal_natCast, ENNReal.toReal_one]
        rw [one_div] at hn; linarith
    have htend : Tendsto (fun n ↦ μ (E n)) atTop (𝓝 (μ {x | t < f x})) := by
      rw [← hE_union]; exact tendsto_measure_iUnion_atTop hE_mono
    rcases (htend.eventually (Ioi_mem_nhds htS)).exists with ⟨n, hn⟩
    have hstep_pos : (0 : ℝ≥0∞) < ((n : ℝ≥0∞) + 1)⁻¹ :=
      ENNReal.inv_pos.mpr (ENNReal.add_ne_top.mpr ⟨ENNReal.natCast_ne_top n, ENNReal.one_ne_top⟩)
    exact lt_of_lt_of_le (ENNReal.lt_add_right ht_ne_top hstep_pos.ne') (le_sSup hn)

/-- `circleSymmRearr f` is radially decreasing on `AddCircle (1 : ℝ)`. -/
theorem circleSymmRearr_antitone_norm (f : G → ℝ≥0∞) {θ₁ θ₂ : AddCircle (1 : ℝ)}
    (h : ‖θ₁‖ ≤ ‖θ₂‖) : circleSymmRearr f θ₂ ≤ circleSymmRearr f θ₁ :=
  sSup_le fun _ ht ↦ le_sSup (lt_of_le_of_lt (ENNReal.ofReal_le_ofReal (by linarith)) ht)

/-- Strict superlevel sets of `circleSymmRearr f` are exact symmetric open arcs. -/
theorem setOf_lt_circleSymmRearr_eq_symmCircleArc (f : G → ℝ≥0∞) (t : ℝ≥0∞) :
    {θ : AddCircle (1 : ℝ) | t < circleSymmRearr f θ} =
      symmCircleArc (Measure.addHaarProbMeasure G {x | t < f x}).toReal := by
  set μ := Measure.addHaarProbMeasure G
  ext θ
  simp only [mem_ofPred_eq, lt_circleSymmRearr_iff, mem_symmCircleArc]
  conv_lhs => rw [← ENNReal.ofReal_toReal (measure_ne_top μ {x | t < f x})]
  by_cases hpos : 0 < (μ {x | t < f x}).toReal
  · exact ENNReal.ofReal_lt_ofReal_iff hpos
  · rw [le_antisymm (not_lt.mp hpos) ENNReal.toReal_nonneg, ENNReal.ofReal_zero]
    simp [not_lt.mpr (mul_nonneg (by norm_num : (0 : ℝ) ≤ 2) (norm_nonneg θ))]

/-- `circleSymmRearr f` is always Borel measurable on `AddCircle (1 : ℝ)`. -/
theorem measurable_circleSymmRearr (f : G → ℝ≥0∞) : Measurable (circleSymmRearr f) := by
  refine measurable_of_Ioi fun t ↦ ?_
  change MeasurableSet {θ : AddCircle (1 : ℝ) | t < circleSymmRearr f θ}
  rw [setOf_lt_circleSymmRearr_eq_symmCircleArc]
  exact measurableSet_symmCircleArc _

/-- Equimeasurability of superlevel sets under circle symmetric decreasing rearrangement. -/
theorem volume_setOf_lt_circleSymmRearr (f : G → ℝ≥0∞) (t : ℝ≥0∞) :
    (volume : Measure (AddCircle (1 : ℝ))) {θ | t < circleSymmRearr f θ} =
      Measure.addHaarProbMeasure G {x | t < f x} := by
  set μ := Measure.addHaarProbMeasure G
  rw [setOf_lt_circleSymmRearr_eq_symmCircleArc]
  have hle1 : (μ {x | t < f x}).toReal ≤ 1 := by
    simpa using ENNReal.toReal_mono ENNReal.one_ne_top
      (le_trans (measure_mono (subset_univ _)) measure_univ.le)
  rw [volume_symmCircleArc hle1, ENNReal.ofReal_toReal (measure_ne_top _ _)]

/-- For any `μ`-a.e.-measurable `f : G → ℝ≥0∞`, the pushforward distribution of
`circleSymmRearr f` under `volume` on `AddCircle (1 : ℝ)` equals the pushforward distribution of
`f` under `Measure.addHaarProbMeasure G`. -/
theorem map_circleSymmRearr_eq_map {f : G → ℝ≥0∞}
    (hf : AEMeasurable f (Measure.addHaarProbMeasure G)) :
    Measure.map (circleSymmRearr f) (volume : Measure (AddCircle (1 : ℝ))) =
      Measure.map f (Measure.addHaarProbMeasure G) := by
  set μ := Measure.addHaarProbMeasure G
  have hν_univ : (volume : Measure (AddCircle (1 : ℝ))) univ = 1 := by
    rw [← Measure.addHaarProbMeasure_addCircle_one_eq_volume]; exact measure_univ
  set C : Set (Set ℝ≥0∞) := insert univ (range Ioi)
  have hgen : (inferInstance : MeasurableSpace ℝ≥0∞) = MeasurableSpace.generateFrom C := by
    rw [BorelSpace.measurable_eq (α := ℝ≥0∞), borel_eq_generateFrom_Ioi ℝ≥0∞]
    refine le_antisymm (MeasurableSpace.generateFrom_mono (subset_insert _ _))
      (MeasurableSpace.generateFrom_le ?_)
    rintro s (rfl | ⟨t, rfl⟩)
    · exact MeasurableSet.univ
    · exact MeasurableSpace.measurableSet_generateFrom ⟨t, rfl⟩
  have hpi : IsPiSystem C := by
    rintro s₁ (rfl | ⟨t₁, rfl⟩) s₂ (rfl | ⟨t₂, rfl⟩) _
    · exact Or.inl (by simp)
    · exact Or.inr ⟨t₂, by simp⟩
    · exact Or.inr ⟨t₁, by simp⟩
    · exact Or.inr ⟨max t₁ t₂, Ioi_inter_Ioi.symm⟩
  refine Measure.ext_of_generateFrom_of_iUnion C (fun _ ↦ univ) hgen hpi (iUnion_const univ)
    (fun _ ↦ Or.inl rfl) ?_ ?_
  · intro _
    rw [Measure.map_apply (measurable_circleSymmRearr f) MeasurableSet.univ, preimage_univ, hν_univ]
    exact ENNReal.one_ne_top
  · rintro s (rfl | ⟨t, rfl⟩)
    · rw [Measure.map_apply (measurable_circleSymmRearr f) MeasurableSet.univ,
        Measure.map_apply_of_aemeasurable hf MeasurableSet.univ, preimage_univ, preimage_univ,
        hν_univ, measure_univ]
    · rw [Measure.map_apply (measurable_circleSymmRearr f) measurableSet_Ioi,
        Measure.map_apply_of_aemeasurable hf measurableSet_Ioi]
      exact volume_setOf_lt_circleSymmRearr f t

/-- If `f` is `μ`-a.e.-measurable and has finite Lebesgue integral, then `circleSymmRearr f θ` is
finite at every nonzero `θ : AddCircle (1 : ℝ)`. -/
theorem circleSymmRearr_lt_top_of_ne_zero {f : G → ℝ≥0∞}
    (hf : AEMeasurable f (Measure.addHaarProbMeasure G))
    (hfin : ∫⁻ x, f x ∂(Measure.addHaarProbMeasure G) ≠ ⊤)
    {θ : AddCircle (1 : ℝ)} (hθ : θ ≠ 0) :
    circleSymmRearr f θ ≠ ⊤ := by
  set μ := Measure.addHaarProbMeasure G
  intro htop
  have hδ : 0 < ENNReal.ofReal (2 * ‖θ‖) :=
    ENNReal.ofReal_pos.mpr (mul_pos (by norm_num) (norm_pos_iff.mpr hθ))
  have hbound : ∀ n : ℕ, (n : ℝ≥0∞) * ENNReal.ofReal (2 * ‖θ‖) ≤ ∫⁻ x, f x ∂μ := fun n ↦ by
    have hmeas_lt :=
      (lt_circleSymmRearr_iff f θ n).mp (by rw [htop]; exact ENNReal.natCast_lt_top n)
    have hsub : {x : G | (n : ℝ≥0∞) < f x} ⊆ {x : G | (n : ℝ≥0∞) ≤ f x} :=
      fun _ hx ↦ le_of_lt (show (n : ℝ≥0∞) < f _ from hx)
    calc (n : ℝ≥0∞) * ENNReal.ofReal (2 * ‖θ‖)
        ≤ (n : ℝ≥0∞) * μ {x | (n : ℝ≥0∞) < f x} := by gcongr
      _ ≤ (n : ℝ≥0∞) * μ {x | (n : ℝ≥0∞) ≤ f x} := by gcongr
      _ ≤ ∫⁻ x, f x ∂μ := mul_meas_ge_le_lintegral₀ hf n
  have htop_le : ⊤ ≤ ∫⁻ x, f x ∂μ := by
    rw [← ENNReal.top_mul hδ.ne', ← ENNReal.iSup_natCast, ENNReal.iSup_mul]
    exact iSup_le hbound
  exact hfin (top_unique htop_le)

/-- For `f` with finite Lebesgue integral, `(circleSymmRearr f ·).toReal` is radially decreasing
away from `0`. -/
theorem toReal_circleSymmRearr_antitone {f : G → ℝ≥0∞}
    (hf : AEMeasurable f (Measure.addHaarProbMeasure G))
    (hfin : ∫⁻ x, f x ∂(Measure.addHaarProbMeasure G) ≠ ⊤) :
    ∀ x y : AddCircle (1 : ℝ), x ≠ 0 → ‖x‖ ≤ ‖y‖ →
      (circleSymmRearr f y).toReal ≤ (circleSymmRearr f x).toReal := fun _ _ hx hxy ↦
  ENNReal.toReal_mono (circleSymmRearr_lt_top_of_ne_zero hf hfin hx)
    (circleSymmRearr_antitone_norm f hxy)

/-- Circle symmetric decreasing rearrangement preserves the Lebesgue integral of any
a.e.-measurable function `f : G → ℝ≥0∞`. -/
theorem lintegral_circleSymmRearr_eq {f : G → ℝ≥0∞}
    (hf : AEMeasurable f (Measure.addHaarProbMeasure G)) :
    ∫⁻ θ, circleSymmRearr f θ ∂(volume : Measure (AddCircle (1 : ℝ))) =
      ∫⁻ x, f x ∂(Measure.addHaarProbMeasure G) := by
  have h1 : ∫⁻ θ, circleSymmRearr f θ ∂(volume : Measure (AddCircle (1 : ℝ))) =
      ∫⁻ u, u ∂(Measure.map (circleSymmRearr f) (volume : Measure (AddCircle (1 : ℝ)))) :=
    (lintegral_map measurable_id (measurable_circleSymmRearr f)).symm
  have h2 : ∫⁻ x, f x ∂(Measure.addHaarProbMeasure G) =
      ∫⁻ u, u ∂(Measure.map f (Measure.addHaarProbMeasure G)) :=
    (lintegral_map' measurable_id.aemeasurable hf).symm
  rw [h1, h2, map_circleSymmRearr_eq_map hf]

/-- If `f : G → ℝ≥0∞` is a probability density against `Measure.addHaarProbMeasure G`, then
`volume.withDensity (circleSymmRearr f)` is a probability measure on `AddCircle (1 : ℝ)`. -/
theorem measure_withDensity_circleSymmRearr_isProbabilityMeasure {f : G → ℝ≥0∞}
    (hf : AEMeasurable f (Measure.addHaarProbMeasure G))
    (hprob : ∫⁻ x, f x ∂(Measure.addHaarProbMeasure G) = 1) :
    IsProbabilityMeasure
      ((volume : Measure (AddCircle (1 : ℝ))).withDensity (circleSymmRearr f)) where
  measure_univ := by
    rw [withDensity_apply _ MeasurableSet.univ, Measure.restrict_univ,
      lintegral_circleSymmRearr_eq hf, hprob]

/-- Circle symmetric decreasing rearrangement preserves Kullback–Leibler divergence against
normalized Haar measure. -/
theorem klDiv_withDensity_circleSymmRearr_eq {f : G → ℝ≥0∞}
    (hf : Measurable f)
    (hprob : ∫⁻ x, f x ∂(Measure.addHaarProbMeasure G) = 1) :
    klDiv ((volume : Measure (AddCircle (1 : ℝ))).withDensity (circleSymmRearr f))
        (Measure.addHaarProbMeasure (AddCircle (1 : ℝ))) =
      klDiv ((Measure.addHaarProbMeasure G).withDensity f) (Measure.addHaarProbMeasure G) := by
  have hν_prob : IsProbabilityMeasure (volume : Measure (AddCircle (1 : ℝ))) := by
    rw [← Measure.addHaarProbMeasure_addCircle_one_eq_volume]; infer_instance
  set μ := Measure.addHaarProbMeasure G
  set ν := (volume : Measure (AddCircle (1 : ℝ)))
  have : IsProbabilityMeasure (μ.withDensity f) :=
    ⟨by rw [withDensity_apply _ MeasurableSet.univ, Measure.restrict_univ, hprob]⟩
  have : IsProbabilityMeasure (ν.withDensity (circleSymmRearr f)) :=
    measure_withDensity_circleSymmRearr_isProbabilityMeasure hf.aemeasurable hprob
  rw [Measure.addHaarProbMeasure_addCircle_one_eq_volume,
    klDiv_eq_lintegral_klFun, klDiv_eq_lintegral_klFun]
  split_ifs with h1ac h2ac
  · rw [lintegral_congr_ae
        ((Measure.rnDeriv_withDensity ν (measurable_circleSymmRearr f)).mono fun _ hθ ↦ by rw [hθ]),
      lintegral_congr_ae ((Measure.rnDeriv_withDensity μ hf).mono fun _ hx ↦ by rw [hx])]
    have hφ : Measurable (fun u : ℝ≥0∞ ↦ ENNReal.ofReal (klFun u.toReal)) :=
      ENNReal.measurable_ofReal.comp (measurable_klFun.comp ENNReal.measurable_toReal)
    rw [← lintegral_map hφ (measurable_circleSymmRearr f), ← lintegral_map hφ hf,
      map_circleSymmRearr_eq_map hf.aemeasurable]
  · exact absurd (withDensity_absolutelyContinuous μ f) h2ac
  · exact absurd (withDensity_absolutelyContinuous ν (circleSymmRearr f)) h1ac
  · rfl

end CircleSymmRearr

/-! ### 2. Indicator convolution majorization on `AddCircle (1 : ℝ)` -/

section IndicatorConvolution

private lemma setConvMeasure_symmCircleArc_eq_volume (a b : ℝ) (θ : AddCircle (1 : ℝ)) :
    setConvMeasure (symmCircleArc a) (symmCircleArc b) θ =
      ((volume : Measure (AddCircle (1 : ℝ)))
        (symmCircleArc b ∩ (fun φ ↦ θ - φ) ⁻¹' symmCircleArc a)).toReal := by
  have h := setConvMeasure_eq_lintegral_indicator
    (G := AddCircle (1 : ℝ)) (measurableSet_symmCircleArc a) (measurableSet_symmCircleArc b) θ
  have hS : MeasurableSet (symmCircleArc b ∩ (fun φ ↦ θ - φ) ⁻¹' symmCircleArc a) :=
    (measurableSet_symmCircleArc b).inter
      ((measurableSet_symmCircleArc a).preimage (continuous_sub_left θ).measurable)
  have hind : (fun φ : AddCircle (1 : ℝ) ↦
      (symmCircleArc a).indicator (1 : AddCircle (1 : ℝ) → ℝ≥0∞) (θ - φ) *
        (symmCircleArc b).indicator (1 : AddCircle (1 : ℝ) → ℝ≥0∞) φ) =
      (symmCircleArc b ∩ (fun φ ↦ θ - φ) ⁻¹' symmCircleArc a).indicator 1 := by
    ext φ; by_cases h1 : φ ∈ symmCircleArc b <;> by_cases h2 : θ - φ ∈ symmCircleArc a <;>
      simp [h1, h2]
  rw [hind, lintegral_indicator_one hS, Measure.addHaarProbMeasure_addCircle_one_eq_volume] at h
  rw [← ENNReal.toReal_ofReal (setConvMeasure_nonneg _ _ θ), h]

private lemma setConvMeasure_symmCircleArc_neg (a b : ℝ) (θ : AddCircle (1 : ℝ)) :
    setConvMeasure (symmCircleArc a) (symmCircleArc b) (-θ) =
      setConvMeasure (symmCircleArc a) (symmCircleArc b) θ := by
  rw [setConvMeasure_symmCircleArc_eq_volume, setConvMeasure_symmCircleArc_eq_volume]
  congr 1
  rw [← Measure.addHaarProbMeasure_addCircle_one_eq_volume,
    ← Measure.measure_preimage_neg (Measure.addHaarProbMeasure (AddCircle (1 : ℝ)))]
  congr 1; ext φ
  simp only [mem_preimage, mem_inter_iff, mem_symmCircleArc, norm_neg,
    show -θ - (-φ) = -(θ - φ) by abel]

private lemma real_arc_conv_algebra {a b x : ℝ}
    (ha0 : 0 ≤ a) (ha1 : a ≤ 1) (hb0 : 0 ≤ b) (hb1 : b ≤ 1) (hx0 : 0 ≤ x) (hx1 : x ≤ 1 / 2) :
    max 0 (min (b / 2) (x + a / 2) - max (-b / 2) (x - a / 2)) +
        max 0 (x + (a + b) / 2 - 1) =
      max (max 0 (a + b - 1)) (min (min a b) ((a + b) / 2 - x)) := by
  rcases le_total (b / 2) (x + a / 2) with h1 | h1 <;>
    rcases le_total (-b / 2) (x - a / 2) with h2 | h2
  · rw [min_eq_left h1, max_eq_right h2]
    rcases le_total 0 (x + (a + b) / 2 - 1) with h3 | h3
    · rw [max_eq_right h3, max_eq_right (by linarith : (0 : ℝ) ≤ b / 2 - (x - a / 2)),
        max_eq_right (by linarith : (0 : ℝ) ≤ a + b - 1),
        min_eq_right (le_min (by linarith) (by linarith) : (a + b) / 2 - x ≤ min a b),
        max_eq_left (by linarith)]; ring
    · rw [max_eq_left h3,
        min_eq_right (le_min (by linarith) (by linarith) : (a + b) / 2 - x ≤ min a b)]
      rcases le_total 0 ((a + b) / 2 - x) with h4 | h4
      · rw [max_eq_right (by linarith : (0 : ℝ) ≤ b / 2 - (x - a / 2)),
          max_eq_right (max_le h4 (by linarith))]; ring
      · rw [max_eq_left (by linarith : b / 2 - (x - a / 2) ≤ 0),
          max_eq_left (by linarith : a + b - 1 ≤ 0), max_eq_left h4]; ring
  · rw [min_eq_left h1, max_eq_left h2, max_eq_right (by linarith : (0 : ℝ) ≤ b / 2 - -b / 2),
      max_eq_left (by linarith : x + (a + b) / 2 - 1 ≤ 0), min_eq_right (by linarith : b ≤ a),
      min_eq_left (by linarith : b ≤ (a + b) / 2 - x),
      max_eq_right (max_le hb0 (by linarith))]; ring
  · rw [min_eq_right h1, max_eq_right h2,
      max_eq_right (by linarith : (0 : ℝ) ≤ x + a / 2 - (x - a / 2)),
      max_eq_left (by linarith : x + (a + b) / 2 - 1 ≤ 0), min_eq_left (by linarith : a ≤ b),
      min_eq_left (by linarith : a ≤ (a + b) / 2 - x),
      max_eq_right (max_le ha0 (by linarith))]; ring
  · have hx_eq : x = 0 := by linarith
    have hab_eq : a = b := by linarith
    subst hx_eq hab_eq
    rw [min_eq_left (by linarith : a / 2 ≤ 0 + a / 2),
      max_eq_right (by linarith : -a / 2 ≤ 0 - a / 2),
      max_eq_right (by linarith : (0 : ℝ) ≤ a / 2 - (0 - a / 2)),
      max_eq_left (by linarith : 0 + (a + a) / 2 - 1 ≤ 0), min_self,
      min_eq_left (by linarith : a ≤ (a + a) / 2 - 0),
      max_eq_right (max_le ha0 (by linarith))]; ring

private lemma setConvMeasure_symmCircleArc_coe {a b x : ℝ}
    (ha0 : 0 ≤ a) (ha1 : a ≤ 1) (hb0 : 0 ≤ b) (hb1 : b ≤ 1) (hx0 : 0 ≤ x) (hx1 : x ≤ 1 / 2) :
    setConvMeasure (symmCircleArc a) (symmCircleArc b) (x : AddCircle (1 : ℝ)) =
      max (max 0 (a + b - 1)) (min (min a b) ((a + b) / 2 - x)) := by
  have : Fact (0 < (1 : ℝ)) := ⟨by norm_num⟩
  set q : ℝ → AddCircle (1 : ℝ) := QuotientAddGroup.mk
  have hmeas_inter : MeasurableSet
      (symmCircleArc b ∩ (fun φ ↦ q x - φ) ⁻¹' symmCircleArc a) :=
    (measurableSet_symmCircleArc b).inter
      ((measurableSet_symmCircleArc a).preimage (continuous_sub_left (q x)).measurable)
  have hpre := (AddCircle.measurePreserving_mk (1 : ℝ) (-1 / 2)).measure_preimage
    hmeas_inter.nullMeasurableSet
  rw [Measure.restrict_apply' measurableSet_Ioc, show (-1 / 2 : ℝ) + 1 = 1 / 2 by norm_num,
    Set.inter_comm] at hpre
  set I₁ : Set ℝ := Ioo (max (-b / 2) (x - a / 2)) (min (b / 2) (x + a / 2))
  set I₂ : Set ℝ := Ioo (-b / 2) (x - 1 + a / 2)
  have hnorm_eq : ∀ z : ℝ, -1 / 2 ≤ z → z ≤ 1 / 2 → ‖q z‖ = |z| := fun z hz1 hz2 ↦
    (AddCircle.norm_coe_eq_abs_iff (1 : ℝ) one_ne_zero).mpr
      (by rw [abs_one, abs_le]; exact ⟨by linarith, hz2⟩)
  have hset : Ioc (-1 / 2 : ℝ) (1 / 2) ∩
      q ⁻¹' (symmCircleArc b ∩ (fun φ ↦ q x - φ) ⁻¹' symmCircleArc a) = I₁ ∪ I₂ := by
    rw [show Ioc (-1 / 2 : ℝ) (1 / 2) ∩
        q ⁻¹' (symmCircleArc b ∩ (fun φ ↦ q x - φ) ⁻¹' symmCircleArc a) =
        (Ioc (-1 / 2 : ℝ) (1 / 2) ∩ q ⁻¹' symmCircleArc b) ∩
          q ⁻¹' ((fun φ ↦ q x - φ) ⁻¹' symmCircleArc a) by ext y; simp [and_assoc],
      preimage_symmCircleArc_inter_Ioc hb1]
    ext y
    simp only [mem_inter_iff, mem_Ioo, mem_preimage, mem_symmCircleArc, mem_union, I₁, I₂]
    have hsub_eq : q x - q y = q (x - y) := (QuotientAddGroup.mk_sub _ x y).symm
    have hsub1 : q (x - y) = q (x - y - 1) := by
      have hq1 : q 1 = 0 := AddCircle.coe_period (1 : ℝ)
      calc q (x - y) = q (x - y) - 0 := (sub_zero _).symm
        _ = q (x - y) - q 1 := by rw [hq1]
        _ = q (x - y - 1) := (QuotientAddGroup.mk_sub _ (x - y) 1).symm
    rw [hsub_eq]
    constructor
    · rintro ⟨⟨hy1, hy2⟩, hnorm⟩
      rcases le_or_gt (x - y) (1 / 2) with hle | hgt
      · rw [hnorm_eq (x - y) (by linarith) hle] at hnorm
        have hlt := abs_lt.mp (show |x - y| < a / 2 by linarith)
        exact Or.inl ⟨max_lt hy1 (by linarith), lt_min hy2 (by linarith)⟩
      · rw [hsub1, hnorm_eq (x - y - 1) (by linarith) (by linarith),
          abs_of_neg (by linarith)] at hnorm
        exact Or.inr ⟨hy1, by linarith⟩
    · rintro (⟨h1, h2⟩ | ⟨h1, h2⟩)
      · have hy1 : -b / 2 < y := lt_of_le_of_lt (le_max_left _ _) h1
        have hy2 : y < b / 2 := lt_of_lt_of_le h2 (min_le_left _ _)
        have hxa1 : x - a / 2 < y := lt_of_le_of_lt (le_max_right _ _) h1
        have hxa2 : y < x + a / 2 := lt_of_lt_of_le h2 (min_le_right _ _)
        refine ⟨⟨hy1, hy2⟩, ?_⟩
        rw [hnorm_eq (x - y) (by linarith) (by linarith)]
        linarith [abs_lt.mpr (show -(a / 2) < x - y ∧
          x - y < a / 2 from ⟨by linarith, by linarith⟩)]
      · refine ⟨⟨h1, by linarith⟩, ?_⟩
        rw [hsub1, hnorm_eq (x - y - 1) (by linarith) (by linarith), abs_of_neg (by linarith)]
        linarith
  have hdisj : Disjoint I₁ I₂ := Set.disjoint_left.mpr fun y hy1 hy2 ↦ by
    linarith [lt_of_le_of_lt (le_max_right (-b / 2) (x - a / 2)) hy1.1, hy2.2]
  have hvol : (volume : Measure (AddCircle (1 : ℝ)))
      (symmCircleArc b ∩ (fun φ ↦ q x - φ) ⁻¹' symmCircleArc a) =
      ENNReal.ofReal (min (b / 2) (x + a / 2) - max (-b / 2) (x - a / 2)) +
        ENNReal.ofReal (x + (a + b) / 2 - 1) := by
    rw [← hpre, hset, measure_union hdisj measurableSet_Ioo, Real.volume_Ioo, Real.volume_Ioo]
    congr 2; ring
  rw [setConvMeasure_symmCircleArc_eq_volume, hvol,
    ENNReal.toReal_add ENNReal.ofReal_ne_top ENNReal.ofReal_ne_top,
    ENNReal.toReal_ofReal', ENNReal.toReal_ofReal', max_comm _ 0, max_comm _ 0]
  exact real_arc_conv_algebra ha0 ha1 hb0 hb1 hx0 hx1

/-- Exact formula for the set-convolution of two symmetric open arcs on `AddCircle (1 : ℝ)`. -/
theorem setConvMeasure_symmCircleArc_eq {a b : ℝ}
    (ha0 : 0 ≤ a) (ha1 : a ≤ 1) (hb0 : 0 ≤ b) (hb1 : b ≤ 1) (θ : AddCircle (1 : ℝ)) :
    setConvMeasure (symmCircleArc a) (symmCircleArc b) θ =
      max (max 0 (a + b - 1)) (min (min a b) ((a + b) / 2 - ‖θ‖)) := by
  have : Fact (0 < (1 : ℝ)) := ⟨by norm_num⟩
  set y : ℝ := (AddCircle.equivIoc (1 : ℝ) (-1 / 2) θ).val
  have hy_mem : y ∈ Ioc (-1 / 2 : ℝ) (1 / 2) := by
    simpa [show (-1 / 2 : ℝ) + 1 =
      1 / 2 by norm_num] using (AddCircle.equivIoc (1 : ℝ) (-1 / 2) θ).property
  have hy_coe : (y : AddCircle (1 : ℝ)) = θ :=
    (AddCircle.equivIoc (1 : ℝ) (-1 / 2)).symm_apply_apply θ
  have hnorm : ‖θ‖ = |y| := by
    rw [← hy_coe]
    exact (AddCircle.norm_coe_eq_abs_iff (1 : ℝ) one_ne_zero).mpr
      (by rw [abs_one, abs_le]; exact ⟨by linarith [hy_mem.1], hy_mem.2⟩)
  rcases le_total 0 y with hy0 | hy0
  · rw [hnorm, abs_of_nonneg hy0, ← hy_coe]
    exact setConvMeasure_symmCircleArc_coe ha0 ha1 hb0 hb1 hy0 hy_mem.2
  · rw [hnorm, abs_of_nonpos hy0, ← setConvMeasure_symmCircleArc_neg, ← hy_coe,
      ← QuotientAddGroup.mk_neg]
    exact setConvMeasure_symmCircleArc_coe ha0 ha1 hb0 hb1 (by linarith) (by linarith [hy_mem.1])

/-- `setConvMeasure (symmCircleArc a) (symmCircleArc b)` is radially decreasing on
`AddCircle (1 : ℝ)`. -/
theorem setConvMeasure_symmCircleArc_antitone {a b : ℝ}
    (ha0 : 0 ≤ a) (ha1 : a ≤ 1) (hb0 : 0 ≤ b) (hb1 : b ≤ 1)
    {θ₁ θ₂ : AddCircle (1 : ℝ)} (h : ‖θ₁‖ ≤ ‖θ₂‖) :
    setConvMeasure (symmCircleArc a) (symmCircleArc b) θ₂ ≤
      setConvMeasure (symmCircleArc a) (symmCircleArc b) θ₁ := by
  rw [setConvMeasure_symmCircleArc_eq ha0 ha1 hb0 hb1 θ₁,
    setConvMeasure_symmCircleArc_eq ha0 ha1 hb0 hb1 θ₂]
  gcongr

private lemma integral_radial_addCircle_one {F : ℝ → ℝ} (hF : Continuous F) :
    ∫ θ : AddCircle (1 : ℝ), F ‖θ‖ ∂(volume : Measure (AddCircle (1 : ℝ))) =
      2 * ∫ x in (0 : ℝ)..(1 / 2), F x := by
  have : Fact (0 < (1 : ℝ)) := ⟨by norm_num⟩
  rw [← AddCircle.integral_preimage (1 : ℝ) (-1 / 2) (fun θ ↦ F ‖θ‖),
    show (-1 / 2 : ℝ) + 1 = 1 / 2 by norm_num]
  have hcongr : Set.EqOn (fun x : ℝ ↦ F ‖(x : AddCircle (1 : ℝ))‖) (fun x : ℝ ↦ F |x|)
      (Ioc (-1 / 2 : ℝ) (1 / 2)) := fun x hx ↦ by
    dsimp only
    rw [(AddCircle.norm_coe_eq_abs_iff (1 : ℝ) one_ne_zero).mpr
      (by rw [abs_one, abs_le]; exact ⟨by linarith [hx.1], hx.2⟩)]
  rw [setIntegral_congr_fun measurableSet_Ioc hcongr,
    ← intervalIntegral.integral_of_le (by norm_num : (-1 / 2 : ℝ) ≤ 1 / 2)]
  have hcont_abs : Continuous (fun x : ℝ ↦ F |x|) := hF.comp continuous_abs
  rw [← intervalIntegral.integral_add_adjacent_intervals
    (hcont_abs.intervalIntegrable (-1 / 2) 0) (hcont_abs.intervalIntegrable 0 (1 / 2))]
  have hleft : ∫ x in (-1 / 2 : ℝ)..0, F |x| = ∫ x in (0 : ℝ)..(1 / 2), F x := by
    have hneg : ∫ x in (-1 / 2 : ℝ)..0, F |x| = ∫ x in (0 : ℝ)..(1 / 2), F |-x| := by
      have h := (intervalIntegral.integral_comp_neg (f := fun x : ℝ ↦ F |x|)
        (a := (0 : ℝ)) (b := 1 / 2)).symm
      rw [neg_zero, show -(1 / 2 : ℝ) = -1 / 2 by ring] at h
      exact h
    rw [hneg]
    refine intervalIntegral.integral_congr fun x hx ↦ ?_
    rw [uIcc_of_le (by norm_num : (0 : ℝ) ≤ 1 / 2)] at hx
    rw [abs_neg, abs_of_nonneg hx.1]
  have hright : ∫ x in (0 : ℝ)..(1 / 2), F |x| = ∫ x in (0 : ℝ)..(1 / 2), F x := by
    refine intervalIntegral.integral_congr fun x hx ↦ ?_
    rw [uIcc_of_le (by norm_num : (0 : ℝ) ≤ 1 / 2)] at hx
    rw [abs_of_nonneg hx.1]
  rw [hleft, hright]; ring

/-- Exact upper-tail integral formula for the convolution of two symmetric arcs on
`AddCircle (1 : ℝ)`. -/
theorem integral_max_setConvMeasure_symmCircleArc_sub {a b r : ℝ}
    (ha0 : 0 ≤ a) (ha1 : a ≤ 1) (hb0 : 0 ≤ b) (hb1 : b ≤ 1) (hr0 : 0 ≤ r) :
    ∫ θ, max (setConvMeasure (symmCircleArc a) (symmCircleArc b) θ - r) 0
        ∂(volume : Measure (AddCircle (1 : ℝ))) =
      if r ≤ min a b then a * b - r * min 1 (a + b - r) else 0 := by
  set h₀ : AddCircle (1 : ℝ) → ℝ := setConvMeasure (symmCircleArc a) (symmCircleArc b)
  set F : ℝ → ℝ := fun x ↦ max (max 0 (a + b - 1)) (min (min a b) ((a + b) / 2 - x))
  have hh₀ : ∀ θ : AddCircle (1 : ℝ), h₀ θ = F ‖θ‖ :=
    fun θ ↦ setConvMeasure_symmCircleArc_eq ha0 ha1 hb0 hb1 θ
  split_ifs with hr
  · rcases le_or_gt r (max 0 (a + b - 1)) with hrd | hrd
    · have hpt : ∀ θ : AddCircle (1 : ℝ), max (h₀ θ - r) 0 = h₀ θ - r := fun θ ↦ by
        apply max_eq_left; rw [hh₀ θ]
        have hle : max 0 (a + b - 1) ≤ F ‖θ‖ := le_max_left _ _; linarith
      simp_rw [hpt]
      have hfin : IsFiniteMeasure (volume : Measure (AddCircle (1 : ℝ))) := by
        rw [← Measure.addHaarProbMeasure_addCircle_one_eq_volume]; infer_instance
      have hint_h₀ : Integrable h₀ (volume : Measure (AddCircle (1 : ℝ))) :=
        (continuous_setConvMeasure (measurableSet_symmCircleArc a)
          _).integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _)
      have hvol_univ : (volume : Measure (AddCircle (1 : ℝ))) univ = 1 := by
        rw [← Measure.addHaarProbMeasure_addCircle_one_eq_volume]; exact measure_univ
      rw [integral_sub hint_h₀ (integrable_const r), integral_const, smul_eq_mul, measureReal_def,
        hvol_univ, ENNReal.toReal_one, one_mul]
      have hint_eq : ∫ θ, h₀ θ ∂(volume : Measure (AddCircle (1 : ℝ))) = a * b := by
        rw [← Measure.addHaarProbMeasure_addCircle_one_eq_volume,
          integral_setConvMeasure (measurableSet_symmCircleArc a) (measurableSet_symmCircleArc b),
          Measure.addHaarProbMeasure_addCircle_one_eq_volume,
          volume_symmCircleArc ha1, volume_symmCircleArc hb1,
          ENNReal.toReal_ofReal ha0, ENNReal.toReal_ofReal hb0]
      rw [hint_eq]
      rcases le_total 0 (a + b - 1) with hab1 | hab1
      · rw [max_eq_right hab1] at hrd; rw [min_eq_left (by linarith)]; ring
      · rw [max_eq_left hab1] at hrd; rw [le_antisymm hrd hr0]; ring
    · have hab1_lt : a + b - 1 < r := lt_of_le_of_lt (le_max_right _ _) hrd
      rw [min_eq_right (by linarith : a + b - r ≤ 1)]
      have hcont : Continuous (fun x : ℝ ↦ max (F x - r) 0) :=
        (((continuous_const.max (continuous_const.min (continuous_const.sub continuous_id))).sub
          continuous_const).max continuous_const)
      rw [show (∫ θ, max (h₀ θ - r) 0 ∂(volume : Measure (AddCircle (1 : ℝ)))) =
          2 * ∫ x in (0 : ℝ)..(1 / 2), max (F x - r) 0 by
        simp_rw [hh₀]; exact integral_radial_addCircle_one hcont]
      set m : ℝ := min a b
      set M : ℝ := max a b
      set x₁ : ℝ := (M - m) / 2
      set x₂ : ℝ := (a + b) / 2 - r
      have hmM : m + M = a + b := min_add_max a b
      have hmul : m * M = a * b := min_mul_max a b
      have hx₁0 : 0 ≤ x₁ := by have : m ≤ M := min_le_max; dsimp [x₁]; linarith
      have hx₁₂ : x₁ ≤ x₂ := by dsimp [x₁, x₂, m] at *; linarith
      have hx₂_half : x₂ ≤ 1 / 2 := by dsimp [x₂]; linarith
      have hsplit : ∫ x in (0 : ℝ)..(1 / 2), max (F x - r) 0 =
          (∫ x in (0 : ℝ)..x₁, max (F x - r) 0) +
          (∫ x in x₁..x₂, max (F x - r) 0) +
          (∫ x in x₂..(1 / 2), max (F x - r) 0) := by
        rw [intervalIntegral.integral_add_adjacent_intervals
            (hcont.intervalIntegrable _ _) (hcont.intervalIntegrable _ _),
          intervalIntegral.integral_add_adjacent_intervals
            (hcont.intervalIntegrable _ _) (hcont.intervalIntegrable _ _)]
      rw [hsplit]
      have hI1 : ∫ x in (0 : ℝ)..x₁, max (F x - r) 0 = (m - r) * x₁ := by
        have hcongr : Set.EqOn (fun x : ℝ ↦ max (F x - r) 0) (fun _ ↦ m - r) (uIcc 0 x₁) := by
          intro x hx; dsimp only; rw [uIcc_of_le hx₁0] at hx
          have hge : m ≤ (a + b) / 2 - x := by dsimp [x₁] at hx; linarith [hx.2]
          have hFx : F x = m := by
            dsimp [F]; rw [min_eq_left hge, max_eq_right (le_trans (le_of_lt hrd) hr)]
          rw [hFx, max_eq_left (by linarith)]
        rw [intervalIntegral.integral_congr hcongr, intervalIntegral.integral_const, sub_zero,
          smul_eq_mul, mul_comm]
      have hI2 : ∫ x in x₁..x₂, max (F x - r) 0 = (x₂ - x₁) ^ 2 / 2 := by
        have hcongr : Set.EqOn (fun x : ℝ ↦ max (F x - r) 0) (fun x ↦ x₂ - x) (uIcc x₁ x₂) := by
          intro x hx; dsimp only; rw [uIcc_of_le hx₁₂] at hx
          have hle_m : (a + b) / 2 - x ≤ m := by dsimp [x₁] at hx; linarith [hx.1]
          have hge_r : r ≤ (a + b) / 2 - x := by dsimp [x₂] at hx; linarith [hx.2]
          have hFx : F x = (a + b) / 2 - x := by
            dsimp [F]; rw [min_eq_right hle_m, max_eq_right (le_trans (le_of_lt hrd) hge_r)]
          rw [hFx, max_eq_left (by linarith)]; dsimp [x₂]; ring
        have hid_int : IntervalIntegrable (fun x : ℝ ↦ x) volume x₁ x₂ :=
          (continuous_id : Continuous fun x : ℝ ↦ x).intervalIntegrable _ _
        have hInt_x : ∫ x in x₁..x₂, x = (x₂ ^ 2 - x₁ ^ 2) / 2 := by
          have h := intervalIntegral.integral_eq_sub_of_hasDerivAt
            (f := fun x : ℝ ↦ x ^ 2 / 2) (f' := fun x : ℝ ↦ x)
            (fun x _ ↦ by
              simpa [pow_one, mul_div_cancel_left₀ _ (two_ne_zero : (2 : ℝ) ≠ 0)] using
                (hasDerivAt_pow 2 x).div_const (2 : ℝ)) hid_int
          linarith
        rw [intervalIntegral.integral_congr hcongr,
          intervalIntegral.integral_sub intervalIntegrable_const hid_int,
          intervalIntegral.integral_const, hInt_x, smul_eq_mul]
        ring
      have hI3 : ∫ x in x₂..(1 / 2), max (F x - r) 0 = 0 := by
        have hcongr : Set.EqOn (fun x : ℝ ↦ max (F x - r) 0) (fun _ ↦ 0) (uIcc x₂ (1 / 2)) := by
          intro x hx; dsimp only; rw [uIcc_of_le hx₂_half] at hx
          have hle_r : (a + b) / 2 - x ≤ r := by dsimp [x₂] at hx; linarith [hx.1]
          have hFx : F x ≤ r := max_le (le_of_lt hrd) (le_trans (min_le_right _ _) hle_r)
          exact max_eq_right (by linarith)
        rw [intervalIntegral.integral_congr hcongr, intervalIntegral.integral_zero]
      rw [hI1, hI2, hI3, show x₂ - x₁ = m - r by dsimp [x₁, x₂]; linarith]
      calc 2 * ((m - r) * ((M - m) / 2) + (m - r) ^ 2 / 2 + 0)
          = m * M - r * (m + M - r) := by ring
        _ = a * b - r * (a + b - r) := by rw [hmul, hmM]
  · have hpt : ∀ θ : AddCircle (1 : ℝ), max (h₀ θ - r) 0 = 0 := fun θ ↦ by
      apply max_eq_right; rw [hh₀ θ]
      have h1 : max 0 (a + b - 1) ≤ min a b :=
        max_le (le_min ha0 hb0) (le_min (by linarith) (by linarith))
      linarith [max_le h1 (min_le_left (min a b) ((a + b) / 2 - ‖θ‖)), not_le.mp hr]
    simp_rw [hpt, integral_zero]

/-- **Convolution majorization for indicator functions on connected compact abelian groups**:
for measurable sets `A, B, C ⊆ G`, the integral of `setConvMeasure A B` over `C` is bounded above
by the integral of the convolution of the equimeasurable symmetric circle arcs over
`symmCircleArc (μ C).toReal`. -/
theorem setIntegral_setConvMeasure_le_symmCircleArc
    {G : Type*} [AddCommGroup G] [TopologicalSpace G] [IsTopologicalAddGroup G]
    [CompactSpace G] [MeasurableSpace G] [BorelSpace G]
    [SecondCountableTopology G] [ConnectedSpace G]
    {A B C : Set G} (hA : MeasurableSet A) (hB : MeasurableSet B) (hC : MeasurableSet C) :
    ∫ x in C, setConvMeasure A B x ∂(Measure.addHaarProbMeasure G) ≤
      ∫ θ in symmCircleArc (Measure.addHaarProbMeasure G C).toReal,
        setConvMeasure
          (symmCircleArc (Measure.addHaarProbMeasure G A).toReal)
          (symmCircleArc (Measure.addHaarProbMeasure G B).toReal) θ
        ∂(volume : Measure (AddCircle (1 : ℝ))) := by
  set μ := Measure.addHaarProbMeasure G
  set ν := (volume : Measure (AddCircle (1 : ℝ)))
  set a : ℝ := (μ A).toReal
  set b : ℝ := (μ B).toReal
  set c : ℝ := (μ C).toReal
  have hle1 : ∀ S : Set G, (μ S).toReal ≤ 1 := fun S ↦ by
    simpa using ENNReal.toReal_mono ENNReal.one_ne_top
      (le_trans (measure_mono (subset_univ S)) measure_univ.le)
  have ha0 : 0 ≤ a := ENNReal.toReal_nonneg
  have hb0 : 0 ≤ b := ENNReal.toReal_nonneg
  have hc0 : 0 ≤ c := ENNReal.toReal_nonneg
  have ha1 : a ≤ 1 := hle1 A
  have hb1 : b ≤ 1 := hle1 B
  have hc1 : c ≤ 1 := hle1 C
  set h : G → ℝ := setConvMeasure A B
  set h₀ : AddCircle (1 : ℝ) → ℝ := setConvMeasure (symmCircleArc a) (symmCircleArc b)
  set r : ℝ := max (max 0 (a + b - 1)) (min (min a b) ((a + b) / 2 - c / 2))
  have hr0 : 0 ≤ r := le_trans (le_max_left _ _) (le_max_left _ _)
  have hint_h : Integrable h μ :=
    (continuous_setConvMeasure hA B).integrable_of_hasCompactSupport
      (HasCompactSupport.of_compactSpace _)
  have hint_h_max : Integrable (fun x ↦ max (h x - r) 0) μ :=
    (hint_h.sub (integrable_const r)).sup (integrable_const 0)
  have hν_fin : IsFiniteMeasure ν := by
    change IsFiniteMeasure (volume : Measure (AddCircle (1 : ℝ)))
    rw [← Measure.addHaarProbMeasure_addCircle_one_eq_volume]; infer_instance
  have hint_h₀ : Integrable h₀ ν :=
    (continuous_setConvMeasure (measurableSet_symmCircleArc a) _).integrable_of_hasCompactSupport
      (HasCompactSupport.of_compactSpace _)
  have hstep1 : ∫ x in C, h x ∂μ ≤ r * c + ∫ x, max (h x - r) 0 ∂μ := by
    have hle_int : ∫ x in C, max (h x - r) 0 ∂μ ≤ ∫ x, max (h x - r) 0 ∂μ :=
      setIntegral_le_integral hint_h_max (Filter.Eventually.of_forall fun _ ↦ le_max_right _ _)
    calc ∫ x in C, h x ∂μ
        ≤ ∫ x in C, (r + max (h x - r) 0) ∂μ :=
          setIntegral_mono_on hint_h.integrableOn
            ((integrable_const r).integrableOn.add hint_h_max.integrableOn) hC
            fun x _ ↦ by linarith [le_max_left (h x - r) 0]
      _ = (∫ _ in C, r ∂μ) + ∫ x in C, max (h x - r) 0 ∂μ :=
          integral_add (integrable_const r).integrableOn hint_h_max.integrableOn
      _ = r * c + ∫ x in C, max (h x - r) 0 ∂μ := by
          rw [setIntegral_const, smul_eq_mul, measureReal_def, mul_comm]
      _ ≤ r * c + ∫ x, max (h x - r) 0 ∂μ := by linarith
  have hstep2 : ∫ x, max (h x - r) 0 ∂μ ≤ ∫ θ, max (h₀ θ - r) 0 ∂ν := by
    rw [integral_max_setConvMeasure_symmCircleArc_sub ha0 ha1 hb0 hb1 hr0]
    exact integral_max_setConvMeasure_sub_le hA hB hr0
  have hstep3 : ∫ θ, max (h₀ θ - r) 0 ∂ν = (∫ θ in symmCircleArc c, h₀ θ ∂ν) - r * c := by
    have hind : (fun θ : AddCircle (1 : ℝ) ↦ max (h₀ θ - r) 0) =
        (symmCircleArc c).indicator (fun θ ↦ h₀ θ - r) := by
      ext θ
      by_cases hθ : θ ∈ symmCircleArc c
      · rw [indicator_of_mem hθ]
        apply max_eq_left
        dsimp only [h₀]
        rw [setConvMeasure_symmCircleArc_eq ha0 ha1 hb0 hb1 θ]
        have hlt : ‖θ‖ < c / 2 := by rw [mem_symmCircleArc] at hθ; linarith
        have hge : r ≤ max (max 0 (a + b - 1)) (min (min a b) ((a + b) / 2 - ‖θ‖)) := by
          dsimp [r]; gcongr
        linarith
      · rw [indicator_of_notMem hθ]
        apply max_eq_right
        dsimp only [h₀]
        rw [setConvMeasure_symmCircleArc_eq ha0 ha1 hb0 hb1 θ]
        have hge : c / 2 ≤ ‖θ‖ := by rw [mem_symmCircleArc, not_lt] at hθ; linarith
        have hle : max (max 0 (a + b - 1)) (min (min a b) ((a + b) / 2 - ‖θ‖)) ≤ r := by
          dsimp [r]; gcongr
        linarith
    rw [hind, integral_indicator (measurableSet_symmCircleArc c),
      integral_sub hint_h₀.integrableOn (integrable_const r).integrableOn,
      setIntegral_const, smul_eq_mul, measureReal_def,
      volume_symmCircleArc hc1, ENNReal.toReal_ofReal hc0, mul_comm]
  linarith

end IndicatorConvolution

/-! ### 3. Layer-cake lifting and Taylor–Tonelli KL / entropy majorization -/

section LayerCakeAndKL

private lemma ennreal_eq_lintegral_Ioi (u : ℝ≥0∞) :
    u = ∫⁻ s in Ioi (0 : ℝ), if ENNReal.ofReal s < u then (1 : ℝ≥0∞) else 0 := by
  by_cases hu : u = ⊤
  · subst hu
    have h1 : ∀ s : ℝ, (if ENNReal.ofReal s < ⊤ then (1 : ℝ≥0∞) else 0) = 1 :=
      fun _ ↦ by simp [ENNReal.ofReal_lt_top]
    simp_rw [h1, lintegral_const, Measure.restrict_apply_univ, Real.volume_Ioi, one_mul]
  · have hEq : ∀ s ∈ Ioi (0 : ℝ),
        (if ENNReal.ofReal s < u then (1 : ℝ≥0∞) else 0) =
          (Iio u.toReal).indicator (1 : ℝ → ℝ≥0∞) s := by
      intro s hs
      have hs0 : 0 < s := hs
      by_cases hlt : s < u.toReal
      · have hlt' : ENNReal.ofReal s < u := by
          rw [← ENNReal.ofReal_toReal hu]
          exact (ENNReal.ofReal_lt_ofReal_iff (lt_trans hs0 hlt)).mpr hlt
        simp [hlt, hlt']
      · have hge' : ¬ ENNReal.ofReal s < u := by
          rw [← ENNReal.ofReal_toReal hu, not_lt]
          exact ENNReal.ofReal_le_ofReal (not_lt.mp hlt)
        simp [hlt, hge']
    rw [setLIntegral_congr_fun measurableSet_Ioi hEq, lintegral_indicator_one measurableSet_Iio,
      Measure.restrict_apply measurableSet_Iio, Set.inter_comm,
      show Ioi (0 : ℝ) ∩ Iio u.toReal = Ioo 0 u.toReal from rfl,
      Real.volume_Ioo, sub_zero, ENNReal.ofReal_toReal hu]

private lemma setLIntegral_conv_eq_double_lintegral
    {G : Type*} [AddCommGroup G] [TopologicalSpace G] [IsTopologicalAddGroup G]
    [CompactSpace G] [MeasurableSpace G] [BorelSpace G] [SecondCountableTopology G]
    {f g : G → ℝ≥0∞} (hf : Measurable f) (hg : Measurable g) (C : Set G) :
    ∫⁻ x in C, (∫⁻ y, f (x - y) * g y ∂(Measure.addHaarProbMeasure G))
        ∂(Measure.addHaarProbMeasure G) =
      ∫⁻ s in Ioi (0 : ℝ), ∫⁻ t in Ioi (0 : ℝ),
        ENNReal.ofReal (∫ x in C,
          setConvMeasure {z | ENNReal.ofReal s < f z} {z | ENNReal.ofReal t < g z} x
            ∂(Measure.addHaarProbMeasure G)) := by
  set μ := Measure.addHaarProbMeasure G
  set νPos : Measure ℝ := (volume : Measure ℝ).restrict (Ioi (0 : ℝ))
  set A : ℝ → Set G := fun s ↦ {z | ENNReal.ofReal s < f z}
  set B : ℝ → Set G := fun t ↦ {z | ENNReal.ofReal t < g z}
  have hAm : ∀ s, MeasurableSet (A s) := fun s ↦ measurableSet_lt measurable_const hf
  have hBm : ∀ t, MeasurableSet (B t) := fun t ↦ measurableSet_lt measurable_const hg
  set K : G → G → ℝ → ℝ → ℝ≥0∞ := fun x y s t ↦
    (if ENNReal.ofReal s < f (x - y) then (1 : ℝ≥0∞) else 0) *
      (if ENNReal.ofReal t < g y then (1 : ℝ≥0∞) else 0)
  have hK_eq : ∀ x y : G, f (x - y) * g y = ∫⁻ s, (∫⁻ t, K x y s t ∂νPos) ∂νPos := by
    intro x y
    have hms : Measurable (fun s : ℝ ↦ if ENNReal.ofReal s < f (x - y) then (1 : ℝ≥0∞) else 0) :=
      Measurable.ite (measurableSet_lt ENNReal.measurable_ofReal measurable_const)
        measurable_const measurable_const
    have hmt : Measurable (fun t : ℝ ↦ if ENNReal.ofReal t < g y then (1 : ℝ≥0∞) else 0) :=
      Measurable.ite (measurableSet_lt ENNReal.measurable_ofReal measurable_const)
        measurable_const measurable_const
    calc f (x - y) * g y
        = (∫⁻ s, (if ENNReal.ofReal s < f (x - y) then (1 : ℝ≥0∞) else 0) ∂νPos) *
          (∫⁻ t, (if ENNReal.ofReal t < g y then (1 : ℝ≥0∞) else 0) ∂νPos) := by
            rw [← ennreal_eq_lintegral_Ioi (f (x - y)), ← ennreal_eq_lintegral_Ioi (g y)]
      _ = ∫⁻ s, (if ENNReal.ofReal s < f (x - y) then (1 : ℝ≥0∞) else 0) *
            (∫⁻ t, (if ENNReal.ofReal t < g y then (1 : ℝ≥0∞) else 0) ∂νPos) ∂νPos :=
            (lintegral_mul_const _ hms).symm
      _ = ∫⁻ s, (∫⁻ t, K x y s t ∂νPos) ∂νPos :=
            lintegral_congr fun s ↦ (lintegral_const_mul _ hmt).symm
  have hK_meas : Measurable (fun p : (G × G) × (ℝ × ℝ) ↦ K p.1.1 p.1.2 p.2.1 p.2.2) := by
    have h1 : Measurable (fun p : (G × G) × (ℝ × ℝ) ↦
        if ENNReal.ofReal p.2.1 < f (p.1.1 - p.1.2) then (1 : ℝ≥0∞) else 0) :=
      Measurable.ite
        (measurableSet_lt (ENNReal.measurable_ofReal.comp (measurable_fst.comp measurable_snd))
          (hf.comp ((measurable_fst.comp measurable_fst).sub (measurable_snd.comp measurable_fst))))
        measurable_const measurable_const
    have h2 : Measurable (fun p : (G × G) × (ℝ × ℝ) ↦
        if ENNReal.ofReal p.2.2 < g p.1.2 then (1 : ℝ≥0∞) else 0) :=
      Measurable.ite
        (measurableSet_lt (ENNReal.measurable_ofReal.comp (measurable_snd.comp measurable_snd))
          (hg.comp (measurable_snd.comp measurable_fst)))
        measurable_const measurable_const
    exact h1.mul h2
  have hstep1 :
      ∫⁻ x in C, (∫⁻ y, f (x - y) * g y ∂μ) ∂μ =
        ∫⁻ p : G × G, (∫⁻ q : ℝ × ℝ, K p.1 p.2 q.1 q.2 ∂(νPos.prod νPos))
          ∂((μ.restrict C).prod μ) := by
    rw [lintegral_prod _ (hK_meas.lintegral_prod_right' (ν := νPos.prod νPos)).aemeasurable]
    refine lintegral_congr fun x ↦ lintegral_congr fun y ↦ ?_
    rw [hK_eq x y]
    have hmq : Measurable (fun q : ℝ × ℝ ↦ K x y q.1 q.2) :=
      hK_meas.comp ((measurable_const (a := (x, y))).prodMk measurable_id)
    exact (lintegral_prod (fun q : ℝ × ℝ ↦ K x y q.1 q.2) hmq.aemeasurable).symm
  have hstep2 :
      ∫⁻ p : G × G, (∫⁻ q : ℝ × ℝ, K p.1 p.2 q.1 q.2 ∂(νPos.prod νPos)) ∂((μ.restrict C).prod μ) =
        ∫⁻ q : ℝ × ℝ, (∫⁻ p : G × G, K p.1 p.2 q.1 q.2 ∂((μ.restrict C).prod μ))
          ∂(νPos.prod νPos) :=
    lintegral_lintegral_swap (f := fun (p : G × G) (q : ℝ × ℝ) ↦ K p.1 p.2 q.1 q.2)
      hK_meas.aemeasurable
  rw [hstep1, hstep2,
    lintegral_prod _ (hK_meas.lintegral_prod_left' (μ := (μ.restrict C).prod μ)).aemeasurable]
  refine lintegral_congr fun s ↦ lintegral_congr fun t ↦ ?_
  dsimp only
  have hmp : Measurable (fun p : G × G ↦ K p.1 p.2 s t) :=
    hK_meas.comp (measurable_id.prodMk (measurable_const (a := (s, t))))
  rw [lintegral_prod (fun p : G × G ↦ K p.1 p.2 s t) hmp.aemeasurable]
  have hinner : ∀ x : G, (∫⁻ y, K x y s t ∂μ) = ENNReal.ofReal (setConvMeasure (A s) (B t) x) := by
    intro x
    rw [setConvMeasure_eq_lintegral_indicator (hAm s) (hBm t) x]
    refine lintegral_congr fun y ↦ ?_
    by_cases hyA : ENNReal.ofReal s < f (x - y) <;>
      by_cases hyB : ENNReal.ofReal t < g y <;> simp [K, A, B, hyA, hyB]
  simp_rw [hinner]
  have hint : Integrable (setConvMeasure (A s) (B t)) (μ.restrict C) :=
    ((continuous_setConvMeasure (hAm s) (B t)).integrable_of_hasCompactSupport
      (HasCompactSupport.of_compactSpace _)).integrableOn
  exact (ofReal_integral_eq_lintegral_ofReal hint
    (Filter.Eventually.of_forall fun x ↦ setConvMeasure_nonneg _ _ x)).symm

/-- **Layer-cake convolution majorization**: for measurable `f, g : G → ℝ≥0∞` and a measurable set
`C ⊆ G` on a connected compact abelian group, the integral of the convolution `f * g` over `C` is
bounded above by the integral of `f^# * g^#` over `symmCircleArc (μ C).toReal`. -/
theorem setLIntegral_conv_le_circleSymmRearr
    {G : Type*} [AddCommGroup G] [TopologicalSpace G] [IsTopologicalAddGroup G]
    [CompactSpace G] [MeasurableSpace G] [BorelSpace G]
    [SecondCountableTopology G] [ConnectedSpace G]
    {f g : G → ℝ≥0∞} (hf : Measurable f) (hg : Measurable g)
    {C : Set G} (hC : MeasurableSet C) :
    ∫⁻ x in C, (∫⁻ y, f (x - y) * g y ∂(Measure.addHaarProbMeasure G))
        ∂(Measure.addHaarProbMeasure G) ≤
      ∫⁻ θ in symmCircleArc (Measure.addHaarProbMeasure G C).toReal,
        (∫⁻ φ, circleSymmRearr f (θ - φ) * circleSymmRearr g φ
          ∂(volume : Measure (AddCircle (1 : ℝ))))
        ∂(volume : Measure (AddCircle (1 : ℝ))) := by
  rw [setLIntegral_conv_eq_double_lintegral hf hg C]
  have hcircle :
      ∫⁻ θ in symmCircleArc (Measure.addHaarProbMeasure G C).toReal,
        (∫⁻ φ, circleSymmRearr f (θ - φ) * circleSymmRearr g φ
          ∂(volume : Measure (AddCircle (1 : ℝ))))
        ∂(volume : Measure (AddCircle (1 : ℝ))) =
      ∫⁻ s in Ioi (0 : ℝ), ∫⁻ t in Ioi (0 : ℝ),
        ENNReal.ofReal (∫ θ in symmCircleArc (Measure.addHaarProbMeasure G C).toReal,
          setConvMeasure
            {ζ | ENNReal.ofReal s < circleSymmRearr f ζ}
            {ζ | ENNReal.ofReal t < circleSymmRearr g ζ} θ
            ∂(volume : Measure (AddCircle (1 : ℝ)))) := by
    have h := setLIntegral_conv_eq_double_lintegral
      (G := AddCircle (1 : ℝ)) (measurable_circleSymmRearr f) (measurable_circleSymmRearr g)
      (symmCircleArc (Measure.addHaarProbMeasure G C).toReal)
    simpa [Measure.addHaarProbMeasure_addCircle_one_eq_volume] using h
  rw [hcircle]
  refine lintegral_mono fun s ↦ lintegral_mono fun t ↦ ?_
  rw [setOf_lt_circleSymmRearr_eq_symmCircleArc f (ENNReal.ofReal s),
    setOf_lt_circleSymmRearr_eq_symmCircleArc g (ENNReal.ofReal t)]
  exact ENNReal.ofReal_le_ofReal
    (setIntegral_setConvMeasure_le_symmCircleArc
      (measurableSet_lt measurable_const hf)
      (measurableSet_lt measurable_const hg) hC)

private lemma integral_inv_Icc {a b : ℝ} (ha : 0 < a) (hab : a ≤ b) :
    ∫ t in a..b, t⁻¹ = Real.log b - Real.log a :=
  intervalIntegral.integral_eq_sub_of_hasDerivAt
    (fun x hx ↦ Real.hasDerivAt_log (by rw [uIcc_of_le hab] at hx; linarith [hx.1]))
    ((continuousOn_inv₀.mono fun x hx ↦ by
      rw [uIcc_of_le hab] at hx; exact ne_of_gt (lt_of_lt_of_le ha hx.1)).intervalIntegrable)

/-- **Taylor–Tonelli integral identity for the KL integrand `u log u - u + 1`**: for all `u ≥ 0`,
`ENNReal.ofReal (u * Real.log u - u + 1)` splits into the weighted lower-tail integral over
`(0, 1)` and upper-tail integral over `(1, ∞)`. -/
theorem ofReal_klFun_eq_lintegral {u : ℝ} (hu : 0 ≤ u) :
    ENNReal.ofReal (u * Real.log u - u + 1) =
      (∫⁻ t in Ioo (0 : ℝ) 1, ENNReal.ofReal (max (t - u) 0 / t)) +
        (∫⁻ t in Ioi (1 : ℝ), ENNReal.ofReal (max (u - t) 0 / t)) := by
  rcases eq_or_lt_of_le hu with rfl | hu_pos
  · have h1 : ∀ t ∈ Ioo (0 : ℝ) 1, ENNReal.ofReal (max (t - 0) 0 / t) = 1 := fun t ht ↦ by
      rw [sub_zero, max_eq_left (le_of_lt ht.1), div_self ht.1.ne', ENNReal.ofReal_one]
    have h2 : ∀ t ∈ Ioi (1 : ℝ), ENNReal.ofReal (max (0 - t) 0 / t) = 0 := fun t ht ↦ by
      have ht1 : (1 : ℝ) < t := ht; rw [max_eq_right (by linarith), zero_div, ENNReal.ofReal_zero]
    rw [setLIntegral_congr_fun measurableSet_Ioo h1, setLIntegral_congr_fun measurableSet_Ioi h2,
      lintegral_const, lintegral_zero, Measure.restrict_apply_univ, Real.volume_Ioo]
    simp
  · rcases le_or_gt u 1 with hu1 | hu1
    · have h2 : ∀ t ∈ Ioi (1 : ℝ), ENNReal.ofReal (max (u - t) 0 / t) = 0 := fun t ht ↦ by
        have ht1 : (1 : ℝ) < t := ht; rw [max_eq_right (by linarith), zero_div, ENNReal.ofReal_zero]
      rw [setLIntegral_congr_fun measurableSet_Ioi h2, lintegral_zero, add_zero]
      have h1 : ∀ t ∈ Ioo (0 : ℝ) 1,
          ENNReal.ofReal (max (t - u) 0 / t) =
            (Ioo u 1).indicator (fun t ↦ ENNReal.ofReal (1 - u / t)) t := by
        intro t ht
        by_cases htu : u < t
        · rw [indicator_of_mem (show t ∈ Ioo u 1 from ⟨htu, ht.2⟩), max_eq_left (by linarith),
            sub_div, div_self ht.1.ne']
        · rw [indicator_of_notMem (show t ∉ Ioo u 1 from fun h ↦ htu h.1),
            max_eq_right (by linarith), zero_div, ENNReal.ofReal_zero]
      rw [setLIntegral_congr_fun measurableSet_Ioo h1,
        lintegral_indicator measurableSet_Ioo, Measure.restrict_restrict measurableSet_Ioo,
        inter_eq_self_of_subset_left (Ioo_subset_Ioo hu le_rfl),
        Measure.restrict_congr_set Ioo_ae_eq_Ioc]
      have hcont : ContinuousOn (fun t : ℝ ↦ 1 - u / t) (Icc u 1) :=
        continuousOn_const.sub (continuousOn_const.div continuousOn_id
          fun t (ht : t ∈ Icc u 1) ↦ ne_of_gt (lt_of_lt_of_le hu_pos ht.1))
      have hint : IntegrableOn (fun t : ℝ ↦ 1 - u / t) (Ioc u 1) volume :=
        hcont.integrableOn_Icc.mono_set Ioc_subset_Icc_self
      have hnn : ∀ᵐ t ∂(volume.restrict (Ioc u 1)), 0 ≤ 1 - u / t := by
        rw [ae_restrict_iff' measurableSet_Ioc]
        exact Filter.Eventually.of_forall fun t ht ↦
          sub_nonneg.mpr ((div_le_one (lt_trans hu_pos ht.1)).mpr (le_of_lt ht.1))
      rw [← ofReal_integral_eq_lintegral_ofReal hint hnn, ← intervalIntegral.integral_of_le hu1]
      congr 1
      have hinv_int : IntervalIntegrable (fun t : ℝ ↦ t⁻¹) volume u 1 :=
        (continuousOn_inv₀.mono fun t ht ↦ by
          rw [uIcc_of_le hu1] at ht; exact ne_of_gt (lt_of_lt_of_le hu_pos ht.1)).intervalIntegrable
      have hdiv_eq : (fun t : ℝ ↦ 1 - u / t) = fun t ↦ 1 - u * t⁻¹ := by
        ext t; rw [div_eq_mul_inv]
      rw [hdiv_eq, intervalIntegral.integral_sub intervalIntegrable_const (hinv_int.const_mul u),
        intervalIntegral.integral_const, intervalIntegral.integral_const_mul,
        integral_inv_Icc hu_pos hu1, Real.log_one, smul_eq_mul]
      ring
    · have h1 : ∀ t ∈ Ioo (0 : ℝ) 1, ENNReal.ofReal (max (t - u) 0 / t) = 0 := fun t ht ↦ by
        rw [max_eq_right (by linarith [ht.2]), zero_div, ENNReal.ofReal_zero]
      rw [setLIntegral_congr_fun measurableSet_Ioo h1, lintegral_zero, zero_add]
      have h2 : ∀ t ∈ Ioi (1 : ℝ),
          ENNReal.ofReal (max (u - t) 0 / t) =
            (Ioo 1 u).indicator (fun t ↦ ENNReal.ofReal (u / t - 1)) t := by
        intro t ht
        have ht1 : (1 : ℝ) < t := ht
        by_cases htu : t < u
        · rw [indicator_of_mem (show t ∈ Ioo 1 u from ⟨ht1, htu⟩), max_eq_left (by linarith),
            sub_div, div_self (by linarith)]
        · rw [indicator_of_notMem (show t ∉ Ioo 1 u from fun h ↦ htu h.2),
            max_eq_right (by linarith), zero_div, ENNReal.ofReal_zero]
      rw [setLIntegral_congr_fun measurableSet_Ioi h2,
        lintegral_indicator measurableSet_Ioo, Measure.restrict_restrict measurableSet_Ioo,
        inter_eq_self_of_subset_left Ioo_subset_Ioi_self,
        Measure.restrict_congr_set Ioo_ae_eq_Ioc]
      have hcont : ContinuousOn (fun t : ℝ ↦ u / t - 1) (Icc 1 u) :=
        (continuousOn_const.div continuousOn_id
          fun t (ht : t ∈ Icc 1 u) ↦ ne_of_gt (lt_of_lt_of_le zero_lt_one ht.1)).sub
          continuousOn_const
      have hint : IntegrableOn (fun t : ℝ ↦ u / t - 1) (Ioc 1 u) volume :=
        hcont.integrableOn_Icc.mono_set Ioc_subset_Icc_self
      have hnn : ∀ᵐ t ∂(volume.restrict (Ioc 1 u)), 0 ≤ u / t - 1 := by
        rw [ae_restrict_iff' measurableSet_Ioc]
        exact Filter.Eventually.of_forall fun t ht ↦
          sub_nonneg.mpr ((one_le_div (lt_trans zero_lt_one ht.1)).mpr ht.2)
      rw [← ofReal_integral_eq_lintegral_ofReal hint hnn,
        ← intervalIntegral.integral_of_le (le_of_lt hu1)]
      congr 1
      have hinv_int : IntervalIntegrable (fun t : ℝ ↦ t⁻¹) volume 1 u :=
        (continuousOn_inv₀.mono fun t ht ↦ by
          rw [uIcc_of_le (le_of_lt hu1)] at ht
          exact ne_of_gt (lt_of_lt_of_le zero_lt_one ht.1)).intervalIntegrable
      have hdiv_eq : (fun t : ℝ ↦ u / t - 1) = fun t ↦ u * t⁻¹ - 1 := by
        ext t; rw [div_eq_mul_inv]
      rw [hdiv_eq, intervalIntegral.integral_sub (hinv_int.const_mul u) intervalIntegrable_const,
        intervalIntegral.integral_const, intervalIntegral.integral_const_mul,
        integral_inv_Icc zero_lt_one (le_of_lt hu1), Real.log_one, smul_eq_mul]
      ring

private lemma withDensity_conv_withDensity
    {G : Type*} [AddCommGroup G] [TopologicalSpace G] [IsTopologicalAddGroup G]
    [CompactSpace G] [MeasurableSpace G] [BorelSpace G] [SecondCountableTopology G]
    {f₁ f₂ : G → ℝ≥0∞} (hf₁ : Measurable f₁) (hf₂ : Measurable f₂)
    (h1 : ∫⁻ x, f₁ x ∂(Measure.addHaarProbMeasure G) = 1)
    (h2 : ∫⁻ x, f₂ x ∂(Measure.addHaarProbMeasure G) = 1) :
    ((Measure.addHaarProbMeasure G).withDensity f₁) ∗
        ((Measure.addHaarProbMeasure G).withDensity f₂) =
      (Measure.addHaarProbMeasure G).withDensity
        (fun x ↦ ∫⁻ y, f₁ (x - y) * f₂ y ∂(Measure.addHaarProbMeasure G)) := by
  set μ := Measure.addHaarProbMeasure G
  have : IsProbabilityMeasure (μ.withDensity f₁) :=
    ⟨by rw [withDensity_apply _ MeasurableSet.univ, Measure.restrict_univ, h1]⟩
  have : IsProbabilityMeasure (μ.withDensity f₂) :=
    ⟨by rw [withDensity_apply _ MeasurableSet.univ, Measure.restrict_univ, h2]⟩
  ext S hS
  have hS1 : Measurable (S.indicator (1 : G → ℝ≥0∞)) := measurable_one.indicator hS
  rw [← lintegral_indicator_one hS, Measure.lintegral_conv hS1]
  have hmeas_ind : Measurable (fun p : G × G ↦ S.indicator (1 : G → ℝ≥0∞) (p.1 + p.2)) :=
    hS1.comp measurable_add
  have hstep1 :
      ∫⁻ x, ∫⁻ y, S.indicator 1 (x + y) ∂(μ.withDensity f₂) ∂(μ.withDensity f₁) =
        ∫⁻ x, f₁ x * (∫⁻ y, f₂ y * S.indicator 1 (x + y) ∂μ) ∂μ := by
    rw [lintegral_withDensity_eq_lintegral_mul μ hf₁ hmeas_ind.lintegral_prod_right']
    refine lintegral_congr fun x ↦ congrArg (f₁ x * ·) ?_
    exact lintegral_withDensity_eq_lintegral_mul μ hf₂
      (hS1.comp (measurable_const.add measurable_id))
  rw [hstep1]
  have hmeas_prod : Measurable (fun p : G × G ↦ f₁ p.1 * (f₂ p.2 * S.indicator 1 (p.1 + p.2))) :=
    (hf₁.comp measurable_fst).mul ((hf₂.comp measurable_snd).mul hmeas_ind)
  have hstep2 :
      ∫⁻ x, f₁ x * (∫⁻ y, f₂ y * S.indicator 1 (x + y) ∂μ) ∂μ =
        ∫⁻ y, f₂ y * (∫⁻ x, f₁ x * S.indicator 1 (x + y) ∂μ) ∂μ := by
    calc ∫⁻ x, f₁ x * (∫⁻ y, f₂ y * S.indicator 1 (x + y) ∂μ) ∂μ
        = ∫⁻ x, ∫⁻ y, f₁ x * (f₂ y * S.indicator 1 (x + y)) ∂μ ∂μ :=
            lintegral_congr fun x ↦
              (lintegral_const_mul _
                (hf₂.mul (hS1.comp (measurable_const.add measurable_id)))).symm
      _ = ∫⁻ y, ∫⁻ x, f₁ x * (f₂ y * S.indicator 1 (x + y)) ∂μ ∂μ :=
            lintegral_lintegral_swap hmeas_prod.aemeasurable
      _ = ∫⁻ y, f₂ y * (∫⁻ x, f₁ x * S.indicator 1 (x + y) ∂μ) ∂μ := by
            refine lintegral_congr fun y ↦ ?_
            rw [show (fun x ↦ f₁ x * (f₂ y * S.indicator 1 (x + y))) =
                fun x ↦ f₂ y * (f₁ x * S.indicator 1 (x + y)) by ext x; ring]
            exact lintegral_const_mul _ (hf₁.mul (hS1.comp (measurable_id.add measurable_const)))
  rw [hstep2]
  have hshift : ∀ y : G,
      ∫⁻ x, f₁ x * S.indicator 1 (x + y) ∂μ = ∫⁻ z, f₁ (z - y) * S.indicator 1 z ∂μ := fun y ↦ by
    simpa [sub_add_cancel] using
      (lintegral_sub_right_eq_self (fun x ↦ f₁ x * S.indicator 1 (x + y)) y (μ := μ)).symm
  simp_rw [hshift]
  have hmeas_prod2 : Measurable (fun p : G × G ↦ f₂ p.1 * (f₁ (p.2 - p.1) * S.indicator 1 p.2)) :=
    (hf₂.comp measurable_fst).mul
      ((hf₁.comp (measurable_snd.sub measurable_fst)).mul (hS1.comp measurable_snd))
  calc ∫⁻ y, f₂ y * (∫⁻ z, f₁ (z - y) * S.indicator 1 z ∂μ) ∂μ
      = ∫⁻ y, ∫⁻ z, f₂ y * (f₁ (z - y) * S.indicator 1 z) ∂μ ∂μ :=
          lintegral_congr fun y ↦
            (lintegral_const_mul _ ((hf₁.comp (measurable_id.sub measurable_const)).mul hS1)).symm
    _ = ∫⁻ z, ∫⁻ y, f₂ y * (f₁ (z - y) * S.indicator 1 z) ∂μ ∂μ :=
          lintegral_lintegral_swap hmeas_prod2.aemeasurable
    _ = ∫⁻ z, S.indicator 1 z * (∫⁻ y, f₁ (z - y) * f₂ y ∂μ) ∂μ := by
          refine lintegral_congr fun z ↦ ?_
          rw [show (fun y ↦ f₂ y * (f₁ (z - y) * S.indicator 1 z)) =
              fun y ↦ S.indicator 1 z * (f₁ (z - y) * f₂ y) by ext y; ring]
          exact lintegral_const_mul _ ((hf₁.comp (measurable_const.sub measurable_id)).mul hf₂)
    _ = ∫⁻ z in S, (∫⁻ y, f₁ (z - y) * f₂ y ∂μ) ∂μ := by
          rw [show (fun z ↦ S.indicator 1 z * (∫⁻ y, f₁ (z - y) * f₂ y ∂μ)) =
              S.indicator (fun z ↦ ∫⁻ y, f₁ (z - y) * f₂ y ∂μ) by
            ext z; by_cases hz : z ∈ S <;> simp [hz], lintegral_indicator hS]
    _ = (μ.withDensity (fun z ↦ ∫⁻ y, f₁ (z - y) * f₂ y ∂μ)) S := (withDensity_apply _ hS).symm

private lemma rnDeriv_prob_of_klDiv_ne_top
    {G : Type*} [AddCommGroup G] [TopologicalSpace G] [IsTopologicalAddGroup G]
    [CompactSpace G] [MeasurableSpace G] [BorelSpace G]
    (P : Measure G) [IsProbabilityMeasure P]
    (hkl : klDiv P (Measure.addHaarProbMeasure G) ≠ ⊤) :
    (Measure.addHaarProbMeasure G).withDensity (P.rnDeriv (Measure.addHaarProbMeasure G)) = P ∧
      ∫⁻ x, P.rnDeriv (Measure.addHaarProbMeasure G) x ∂(Measure.addHaarProbMeasure G) = 1 := by
  set μ := Measure.addHaarProbMeasure G
  have hac : P ≪ μ := by by_contra hnot; exact hkl (klDiv_of_not_ac hnot)
  have hwd : μ.withDensity (P.rnDeriv μ) = P := Measure.withDensity_rnDeriv_eq P μ hac
  refine ⟨hwd, ?_⟩
  rw [← setLIntegral_univ, ← withDensity_apply _ MeasurableSet.univ, hwd, measure_univ]

private lemma lintegral_klFun_le_of_setIntegral_le
    {X : Type*} [MeasurableSpace X] (μ : Measure X) [IsProbabilityMeasure μ]
    {h : X → ℝ} (hh_meas : Measurable h) (hh_nn : ∀ x, 0 ≤ h x)
    (hh_int : Integrable h μ) (hh_one : ∫ x, h x ∂μ = 1)
    {h' : AddCircle (1 : ℝ) → ℝ} (hh'_meas : Measurable h') (hh'_nn : ∀ θ, 0 ≤ h' θ)
    (hh'_int : Integrable h' (volume : Measure (AddCircle (1 : ℝ))))
    (hh'_one : ∫ θ, h' θ ∂(volume : Measure (AddCircle (1 : ℝ))) = 1)
    (hmaj : ∀ C : Set X, MeasurableSet C →
      ∫ x in C, h x ∂μ ≤
        ∫ θ in symmCircleArc (μ C).toReal, h' θ ∂(volume : Measure (AddCircle (1 : ℝ)))) :
    ∫⁻ x, ENNReal.ofReal (h x * Real.log (h x) - h x + 1) ∂μ ≤
      ∫⁻ θ, ENNReal.ofReal (h' θ * Real.log (h' θ) - h' θ + 1)
        ∂(volume : Measure (AddCircle (1 : ℝ))) := by
  set ν := (volume : Measure (AddCircle (1 : ℝ)))
  have hν_prob : IsProbabilityMeasure ν := by
    change IsProbabilityMeasure (volume : Measure (AddCircle (1 : ℝ)))
    rw [← Measure.addHaarProbMeasure_addCircle_one_eq_volume]; infer_instance
  simp_rw [fun x ↦ ofReal_klFun_eq_lintegral (hh_nn x),
    fun θ ↦ ofReal_klFun_eq_lintegral (hh'_nn θ)]
  have hmL1 : Measurable (fun p : X × ℝ ↦ ENNReal.ofReal (max (p.2 - h p.1) 0 / p.2)) :=
    ENNReal.measurable_ofReal.comp
      (((measurable_snd.sub (hh_meas.comp measurable_fst)).max measurable_const).div measurable_snd)
  have hmH1 : Measurable (fun p : X × ℝ ↦ ENNReal.ofReal (max (h p.1 - p.2) 0 / p.2)) :=
    ENNReal.measurable_ofReal.comp
      ((((hh_meas.comp measurable_fst).sub measurable_snd).max measurable_const).div measurable_snd)
  have hmL2 : Measurable
      (fun p : AddCircle (1 : ℝ) × ℝ ↦ ENNReal.ofReal (max (p.2 - h' p.1) 0 / p.2)) :=
    ENNReal.measurable_ofReal.comp
      (((measurable_snd.sub (hh'_meas.comp measurable_fst)).max measurable_const).div
        measurable_snd)
  have hmH2 : Measurable
      (fun p : AddCircle (1 : ℝ) × ℝ ↦ ENNReal.ofReal (max (h' p.1 - p.2) 0 / p.2)) :=
    ENNReal.measurable_ofReal.comp
      ((((hh'_meas.comp measurable_fst).sub measurable_snd).max measurable_const).div
        measurable_snd)
  rw [lintegral_add_left hmL1.lintegral_prod_right', lintegral_add_left hmL2.lintegral_prod_right',
    lintegral_lintegral_swap (f := fun x t ↦ ENNReal.ofReal (max (t - h x) 0 / t))
      hmL1.aemeasurable,
    lintegral_lintegral_swap (f := fun x t ↦ ENNReal.ofReal (max (h x - t) 0 / t))
      hmH1.aemeasurable,
    lintegral_lintegral_swap (f := fun θ t ↦ ENNReal.ofReal (max (t - h' θ) 0 / t))
      hmL2.aemeasurable,
    lintegral_lintegral_swap (f := fun θ t ↦ ENNReal.ofReal (max (h' θ - t) 0 / t))
      hmH2.aemeasurable]
  have hupper : ∀ t : ℝ, 0 < t → ∫ x, max (h x - t) 0 ∂μ ≤ ∫ θ, max (h' θ - t) 0 ∂ν := by
    intro t _
    set C : Set X := {x | t < h x}
    have hC : MeasurableSet C := measurableSet_lt measurable_const hh_meas
    set c : ℝ := (μ C).toReal
    have hc1 : c ≤ 1 := by
      simpa using ENNReal.toReal_mono ENNReal.one_ne_top
        (le_trans (measure_mono (subset_univ C)) measure_univ.le)
    have hmax_eq : (fun x : X ↦ max (h x - t) 0) = C.indicator (fun x ↦ h x - t) := by
      ext x; by_cases hx : x ∈ C
      · have hlt : t < h x := hx; rw [indicator_of_mem hx, max_eq_left (by linarith)]
      · have hle : h x ≤ t := not_lt.mp hx; rw [indicator_of_notMem hx, max_eq_right (by linarith)]
    have hint_max' : Integrable (fun θ ↦ max (h' θ - t) 0) ν :=
      (hh'_int.sub (integrable_const t)).sup (integrable_const 0)
    calc ∫ x, max (h x - t) 0 ∂μ
        = ∫ x in C, (h x - t) ∂μ := by rw [hmax_eq, integral_indicator hC]
      _ = (∫ x in C, h x ∂μ) - t * c := by
          rw [integral_sub hh_int.integrableOn (integrable_const t).integrableOn,
            setIntegral_const, smul_eq_mul, measureReal_def, mul_comm]
      _ ≤ (∫ θ in symmCircleArc c, h' θ ∂ν) - t * c := by linarith [hmaj C hC]
      _ = ∫ θ in symmCircleArc c, (h' θ - t) ∂ν := by
          rw [integral_sub hh'_int.integrableOn (integrable_const t).integrableOn,
            setIntegral_const, smul_eq_mul, measureReal_def,
            volume_symmCircleArc hc1, ENNReal.toReal_ofReal ENNReal.toReal_nonneg, mul_comm]
      _ ≤ ∫ θ in symmCircleArc c, max (h' θ - t) 0 ∂ν :=
          setIntegral_mono_on (hh'_int.integrableOn.sub (integrable_const t).integrableOn)
            hint_max'.integrableOn (measurableSet_symmCircleArc c) fun _ _ ↦ le_max_left _ _
      _ ≤ ∫ θ, max (h' θ - t) 0 ∂ν :=
          setIntegral_le_integral hint_max' (Filter.Eventually.of_forall fun _ ↦ le_max_right _ _)
  have hlower : ∀ t : ℝ, 0 < t → ∫ x, max (t - h x) 0 ∂μ ≤ ∫ θ, max (t - h' θ) 0 ∂ν := by
    intro t ht
    have hid : ∀ u : ℝ, max (t - u) 0 = max (u - t) 0 + (t - u) := fun u ↦ by
      rcases le_total u t with hle | hle
      · rw [max_eq_left (by linarith), max_eq_right (by linarith), zero_add]
      · rw [max_eq_right (by linarith), max_eq_left (by linarith)]; ring
    have hm1 : Integrable (fun x ↦ max (h x - t) 0) μ :=
      (hh_int.sub (integrable_const t)).sup (integrable_const 0)
    have hm2 : Integrable (fun θ ↦ max (h' θ - t) 0) ν :=
      (hh'_int.sub (integrable_const t)).sup (integrable_const 0)
    have hs1 : Integrable (fun x ↦ t - h x) μ := (integrable_const t).sub hh_int
    have hs2 : Integrable (fun θ ↦ t - h' θ) ν := (integrable_const t).sub hh'_int
    simp_rw [hid]
    rw [integral_add hm1 hs1, integral_add hm2 hs2,
      integral_sub (integrable_const t) hh_int, integral_sub (integrable_const t) hh'_int,
      integral_const, integral_const, probReal_univ, probReal_univ, hh_one, hh'_one]
    linarith [hupper t ht]
  refine add_le_add (setLIntegral_mono' measurableSet_Ioo fun t ht ↦ ?_)
    (setLIntegral_mono' measurableSet_Ioi fun t ht ↦ ?_)
  · have ht0 : 0 < t := ht.1
    have hi1 : Integrable (fun x ↦ max (t - h x) 0 / t) μ :=
      (((integrable_const t).sub hh_int).sup (integrable_const 0)).div_const t
    have hi2 : Integrable (fun θ ↦ max (t - h' θ) 0 / t) ν :=
      (((integrable_const t).sub hh'_int).sup (integrable_const 0)).div_const t
    rw [← ofReal_integral_eq_lintegral_ofReal hi1
        (Filter.Eventually.of_forall fun _ ↦ div_nonneg (le_max_right _ _) ht0.le),
      ← ofReal_integral_eq_lintegral_ofReal hi2
        (Filter.Eventually.of_forall fun _ ↦ div_nonneg (le_max_right _ _) ht0.le),
      integral_div, integral_div]
    exact ENNReal.ofReal_le_ofReal (div_le_div_of_nonneg_right (hlower t ht0) ht0.le)
  · have ht0 : 0 < t := lt_trans zero_lt_one ht
    have hi1 : Integrable (fun x ↦ max (h x - t) 0 / t) μ :=
      ((hh_int.sub (integrable_const t)).sup (integrable_const 0)).div_const t
    have hi2 : Integrable (fun θ ↦ max (h' θ - t) 0 / t) ν :=
      ((hh'_int.sub (integrable_const t)).sup (integrable_const 0)).div_const t
    rw [← ofReal_integral_eq_lintegral_ofReal hi1
        (Filter.Eventually.of_forall fun _ ↦ div_nonneg (le_max_right _ _) ht0.le),
      ← ofReal_integral_eq_lintegral_ofReal hi2
        (Filter.Eventually.of_forall fun _ ↦ div_nonneg (le_max_right _ _) ht0.le),
      integral_div, integral_div]
    exact ENNReal.ofReal_le_ofReal (div_le_div_of_nonneg_right (hupper t ht0) ht0.le)

/-- **Kullback–Leibler divergence majorization under convolution via circle symmetric decreasing
rearrangement**: on a compact connected abelian group `G`, replacing two finite-KL Borel
probability measures `P₁, P₂` by their circle symmetric decreasing rearrangements `P₁^#, P₂^#`
on `AddCircle (1 : ℝ)` does not decrease the KL divergence of their convolution against Haar
measure. -/
theorem klDiv_conv_le_circleSymmRearr
    {G : Type*} [AddCommGroup G] [TopologicalSpace G] [IsTopologicalAddGroup G]
    [CompactSpace G] [MeasurableSpace G] [BorelSpace G]
    [SecondCountableTopology G] [ConnectedSpace G]
    (P₁ P₂ : Measure G) [IsProbabilityMeasure P₁] [IsProbabilityMeasure P₂]
    (h₁ : klDiv P₁ (Measure.addHaarProbMeasure G) ≠ ⊤)
    (h₂ : klDiv P₂ (Measure.addHaarProbMeasure G) ≠ ⊤) :
    klDiv (P₁ ∗ P₂) (Measure.addHaarProbMeasure G) ≤
      klDiv
        (((volume : Measure (AddCircle (1 : ℝ))).withDensity
            (circleSymmRearr (P₁.rnDeriv (Measure.addHaarProbMeasure G)))) ∗
          ((volume : Measure (AddCircle (1 : ℝ))).withDensity
            (circleSymmRearr (P₂.rnDeriv (Measure.addHaarProbMeasure G)))))
        (Measure.addHaarProbMeasure (AddCircle (1 : ℝ))) := by
  set μ := Measure.addHaarProbMeasure G
  set ν := (volume : Measure (AddCircle (1 : ℝ)))
  have hν_prob : IsProbabilityMeasure ν := by
    change IsProbabilityMeasure (volume : Measure (AddCircle (1 : ℝ)))
    rw [← Measure.addHaarProbMeasure_addCircle_one_eq_volume]; infer_instance
  obtain ⟨hP₁_eq, hf₁_int⟩ := rnDeriv_prob_of_klDiv_ne_top P₁ h₁
  obtain ⟨hP₂_eq, hf₂_int⟩ := rnDeriv_prob_of_klDiv_ne_top P₂ h₂
  set f₁ := P₁.rnDeriv μ; set f₂ := P₂.rnDeriv μ
  have hf₁ : Measurable f₁ := Measure.measurable_rnDeriv P₁ μ
  have hf₂ : Measurable f₂ := Measure.measurable_rnDeriv P₂ μ
  set f₁' := circleSymmRearr f₁; set f₂' := circleSymmRearr f₂
  have hf₁' : Measurable f₁' := measurable_circleSymmRearr f₁
  have hf₂' : Measurable f₂' := measurable_circleSymmRearr f₂
  have hf₁'_int : ∫⁻ θ, f₁' θ ∂ν = 1 := by
    rw [lintegral_circleSymmRearr_eq hf₁.aemeasurable, hf₁_int]
  have hf₂'_int : ∫⁻ θ, f₂' θ ∂ν = 1 := by
    rw [lintegral_circleSymmRearr_eq hf₂.aemeasurable, hf₂_int]
  set h_enn : G → ℝ≥0∞ := fun x ↦ ∫⁻ y, f₁ (x - y) * f₂ y ∂μ
  set h'_enn : AddCircle (1 : ℝ) → ℝ≥0∞ := fun θ ↦ ∫⁻ φ, f₁' (θ - φ) * f₂' φ ∂ν
  have hh_meas : Measurable h_enn :=
    ((hf₁.comp (measurable_fst.sub measurable_snd)).mul
      (hf₂.comp measurable_snd)).lintegral_prod_right'
  have hh'_meas : Measurable h'_enn :=
    ((hf₁'.comp (measurable_fst.sub measurable_snd)).mul
      (hf₂'.comp measurable_snd)).lintegral_prod_right'
  have hconv : P₁ ∗ P₂ = μ.withDensity h_enn := by
    rw [← hP₁_eq, ← hP₂_eq]; exact withDensity_conv_withDensity hf₁ hf₂ hf₁_int hf₂_int
  have hconv' : (ν.withDensity f₁') ∗ (ν.withDensity f₂') = ν.withDensity h'_enn := by
    simpa [Measure.addHaarProbMeasure_addCircle_one_eq_volume] using
      withDensity_conv_withDensity (G := AddCircle (1 : ℝ)) hf₁' hf₂'
        (by simpa [Measure.addHaarProbMeasure_addCircle_one_eq_volume] using hf₁'_int)
        (by simpa [Measure.addHaarProbMeasure_addCircle_one_eq_volume] using hf₂'_int)
  have : IsProbabilityMeasure (ν.withDensity f₁') :=
    measure_withDensity_circleSymmRearr_isProbabilityMeasure hf₁.aemeasurable hf₁_int
  have : IsProbabilityMeasure (ν.withDensity f₂') :=
    measure_withDensity_circleSymmRearr_isProbabilityMeasure hf₂.aemeasurable hf₂_int
  have : IsProbabilityMeasure (μ.withDensity h_enn) := by rw [← hconv]; infer_instance
  have : IsProbabilityMeasure (ν.withDensity h'_enn) := by rw [← hconv']; infer_instance
  have hh_int : ∫⁻ x, h_enn x ∂μ = 1 := by
    rw [← setLIntegral_univ, ← withDensity_apply _ MeasurableSet.univ, ← hconv, measure_univ]
  have hh'_int : ∫⁻ θ, h'_enn θ ∂ν = 1 := by
    rw [← setLIntegral_univ, ← withDensity_apply _ MeasurableSet.univ, ← hconv', measure_univ]
  have hh_ae : ∀ᵐ x ∂μ, h_enn x < ⊤ := ae_lt_top hh_meas (by rw [hh_int]; exact ENNReal.one_ne_top)
  have hh'_ae : ∀ᵐ θ ∂ν, h'_enn θ < ⊤ :=
    ae_lt_top hh'_meas (by rw [hh'_int]; exact ENNReal.one_ne_top)
  set h : G → ℝ := fun x ↦ (h_enn x).toReal
  set h' : AddCircle (1 : ℝ) → ℝ := fun θ ↦ (h'_enn θ).toReal
  have hh_intg : Integrable h μ :=
    integrable_toReal_of_lintegral_ne_top hh_meas.aemeasurable
      (by rw [hh_int]; exact ENNReal.one_ne_top)
  have hh'_intg : Integrable h' ν :=
    integrable_toReal_of_lintegral_ne_top hh'_meas.aemeasurable
      (by rw [hh'_int]; exact ENNReal.one_ne_top)
  rw [Measure.addHaarProbMeasure_addCircle_one_eq_volume, hconv, hconv',
    klDiv_eq_lintegral_klFun, klDiv_eq_lintegral_klFun]
  split_ifs with h1ac h2ac
  · have hkl_rw : ∀ u : ℝ, klFun u = u * Real.log u - u + 1 := fun u ↦ by dsimp [klFun]; ring
    rw [lintegral_congr_ae ((Measure.rnDeriv_withDensity μ hh_meas).mono fun _ hx ↦ by rw [hx]),
      lintegral_congr_ae ((Measure.rnDeriv_withDensity ν hh'_meas).mono fun _ hθ ↦ by rw [hθ])]
    simp_rw [hkl_rw]
    refine lintegral_klFun_le_of_setIntegral_le μ hh_meas.ennreal_toReal
      (fun _ ↦ ENNReal.toReal_nonneg) hh_intg
      (by rw [integral_toReal hh_meas.aemeasurable hh_ae, hh_int, ENNReal.toReal_one])
      hh'_meas.ennreal_toReal (fun _ ↦ ENNReal.toReal_nonneg) hh'_intg
      (by rw [integral_toReal hh'_meas.aemeasurable hh'_ae, hh'_int, ENNReal.toReal_one]) ?_
    intro C hC
    have h1_eq : ENNReal.ofReal (∫ x in C, h x ∂μ) = ∫⁻ x in C, h_enn x ∂μ := by
      rw [ofReal_integral_eq_lintegral_ofReal hh_intg.integrableOn
        (Filter.Eventually.of_forall fun _ ↦ ENNReal.toReal_nonneg)]
      exact lintegral_congr_ae
        ((ae_restrict_of_ae hh_ae).mono fun _ hx ↦ ENNReal.ofReal_toReal hx.ne)
    have h2_eq : ENNReal.ofReal (∫ θ in symmCircleArc (μ C).toReal, h' θ ∂ν) =
        ∫⁻ θ in symmCircleArc (μ C).toReal, h'_enn θ ∂ν := by
      rw [ofReal_integral_eq_lintegral_ofReal hh'_intg.integrableOn
        (Filter.Eventually.of_forall fun _ ↦ ENNReal.toReal_nonneg)]
      exact lintegral_congr_ae
        ((ae_restrict_of_ae hh'_ae).mono fun _ hθ ↦ ENNReal.ofReal_toReal hθ.ne)
    have hnn2 : 0 ≤ ∫ θ in symmCircleArc (μ C).toReal, h' θ ∂ν :=
      setIntegral_nonneg (measurableSet_symmCircleArc _) fun _ _ ↦ ENNReal.toReal_nonneg
    exact (ENNReal.ofReal_le_ofReal_iff hnn2).mp
      (by rw [h1_eq, h2_eq]; exact setLIntegral_conv_le_circleSymmRearr hf₁ hf₂ hC)
  · exact absurd (withDensity_absolutelyContinuous ν h'_enn) h2ac
  · exact absurd (withDensity_absolutelyContinuous μ h_enn) h1ac
  · exact le_rfl

/-- **Haar differential entropy rearrangement inequality on compact connected abelian groups**:
`h_{\mathbb{T}}(P₁^# ∗ P₂^#) ≤ h_G(P₁ ∗ P₂)`. -/
theorem haarDiffEntropy_circleSymmRearr_le_conv
    {G : Type*} [AddCommGroup G] [TopologicalSpace G] [IsTopologicalAddGroup G]
    [CompactSpace G] [MeasurableSpace G] [BorelSpace G]
    [SecondCountableTopology G] [ConnectedSpace G]
    (P₁ P₂ : Measure G) [IsProbabilityMeasure P₁] [IsProbabilityMeasure P₂]
    (h₁ : klDiv P₁ (Measure.addHaarProbMeasure G) ≠ ⊤)
    (h₂ : klDiv P₂ (Measure.addHaarProbMeasure G) ≠ ⊤) :
    haarDiffEntropy (AddCircle (1 : ℝ))
        (((volume : Measure (AddCircle (1 : ℝ))).withDensity
            (circleSymmRearr (P₁.rnDeriv (Measure.addHaarProbMeasure G)))) ∗
          ((volume : Measure (AddCircle (1 : ℝ))).withDensity
            (circleSymmRearr (P₂.rnDeriv (Measure.addHaarProbMeasure G))))) ≤
      haarDiffEntropy G (P₁ ∗ P₂) := by
  set μ := Measure.addHaarProbMeasure G
  have : IsProbabilityMeasure ((volume : Measure (AddCircle (1 : ℝ))).withDensity
      (circleSymmRearr (P₁.rnDeriv μ))) :=
    measure_withDensity_circleSymmRearr_isProbabilityMeasure
      (Measure.measurable_rnDeriv P₁ μ).aemeasurable (rnDeriv_prob_of_klDiv_ne_top P₁ h₁).2
  have : IsProbabilityMeasure ((volume : Measure (AddCircle (1 : ℝ))).withDensity
      (circleSymmRearr (P₂.rnDeriv μ))) :=
    measure_withDensity_circleSymmRearr_isProbabilityMeasure
      (Measure.measurable_rnDeriv P₂ μ).aemeasurable (rnDeriv_prob_of_klDiv_ne_top P₂ h₂).2
  rw [haarDiffEntropy_eq_neg_klDiv, haarDiffEntropy_eq_neg_klDiv,
    EReal.neg_le_neg_iff, EReal.coe_ennreal_le_coe_ennreal_iff]
  exact klDiv_conv_le_circleSymmRearr P₁ P₂ h₁ h₂

/-- Existence of real-valued symmetric radially decreasing probability densities on
`AddCircle (1 : ℝ)` matching the KL divergences of `P₁, P₂` on a compact connected abelian group `G`
and majorizing the KL divergence of `P₁ ∗ P₂`. -/
theorem exists_circleSymmRearr_densities
    {G : Type*} [AddCommGroup G] [TopologicalSpace G] [IsTopologicalAddGroup G]
    [CompactSpace G] [MeasurableSpace G] [BorelSpace G]
    [SecondCountableTopology G] [ConnectedSpace G]
    (P₁ P₂ : Measure G) [IsProbabilityMeasure P₁] [IsProbabilityMeasure P₂]
    (h₁ : klDiv P₁ (Measure.addHaarProbMeasure G) ≠ ⊤)
    (h₂ : klDiv P₂ (Measure.addHaarProbMeasure G) ≠ ⊤) :
    ∃ f₁ f₂ : AddCircle (1 : ℝ) → ℝ,
      Measurable f₁ ∧ Measurable f₂ ∧
      (∀ θ, 0 ≤ f₁ θ) ∧ (∀ θ, 0 ≤ f₂ θ) ∧
      (∫ θ, f₁ θ ∂(volume : Measure (AddCircle (1 : ℝ))) = 1) ∧
      (∫ θ, f₂ θ ∂(volume : Measure (AddCircle (1 : ℝ))) = 1) ∧
      (∀ x y : AddCircle (1 : ℝ), x ≠ 0 → ‖x‖ ≤ ‖y‖ → f₁ y ≤ f₁ x) ∧
      (∀ x y : AddCircle (1 : ℝ), x ≠ 0 → ‖x‖ ≤ ‖y‖ → f₂ y ≤ f₂ x) ∧
      klDiv
        ((volume : Measure (AddCircle (1 : ℝ))).withDensity (fun θ ↦ ENNReal.ofReal (f₁ θ)))
        (volume : Measure (AddCircle (1 : ℝ))) =
        klDiv P₁ (Measure.addHaarProbMeasure G) ∧
      klDiv
        ((volume : Measure (AddCircle (1 : ℝ))).withDensity (fun θ ↦ ENNReal.ofReal (f₂ θ)))
        (volume : Measure (AddCircle (1 : ℝ))) =
        klDiv P₂ (Measure.addHaarProbMeasure G) ∧
      klDiv (P₁ ∗ P₂) (Measure.addHaarProbMeasure G) ≤
        klDiv
          (((volume : Measure (AddCircle (1 : ℝ))).withDensity
              (fun θ ↦ ENNReal.ofReal (f₁ θ))) ∗
            ((volume : Measure (AddCircle (1 : ℝ))).withDensity
              (fun θ ↦ ENNReal.ofReal (f₂ θ))))
          (volume : Measure (AddCircle (1 : ℝ))) := by
  set μ := Measure.addHaarProbMeasure G
  set ν := (volume : Measure (AddCircle (1 : ℝ)))
  obtain ⟨hP₁_eq, hg₁_int⟩ := rnDeriv_prob_of_klDiv_ne_top P₁ h₁
  obtain ⟨hP₂_eq, hg₂_int⟩ := rnDeriv_prob_of_klDiv_ne_top P₂ h₂
  set g₁ := P₁.rnDeriv μ; set g₂ := P₂.rnDeriv μ
  have hg₁ : Measurable g₁ := Measure.measurable_rnDeriv P₁ μ
  have hg₂ : Measurable g₂ := Measure.measurable_rnDeriv P₂ μ
  set f₁ : AddCircle (1 : ℝ) → ℝ := fun θ ↦ (circleSymmRearr g₁ θ).toReal
  set f₂ : AddCircle (1 : ℝ) → ℝ := fun θ ↦ (circleSymmRearr g₂ θ).toReal
  have hf₁_lint : ∫⁻ θ, circleSymmRearr g₁ θ ∂ν = 1 := by
    rw [lintegral_circleSymmRearr_eq hg₁.aemeasurable, hg₁_int]
  have hf₂_lint : ∫⁻ θ, circleSymmRearr g₂ θ ∂ν = 1 := by
    rw [lintegral_circleSymmRearr_eq hg₂.aemeasurable, hg₂_int]
  have hf₁_ae : ∀ᵐ θ ∂ν, circleSymmRearr g₁ θ < ⊤ :=
    ae_lt_top (measurable_circleSymmRearr g₁) (by rw [hf₁_lint]; exact ENNReal.one_ne_top)
  have hf₂_ae : ∀ᵐ θ ∂ν, circleSymmRearr g₂ θ < ⊤ :=
    ae_lt_top (measurable_circleSymmRearr g₂) (by rw [hf₂_lint]; exact ENNReal.one_ne_top)
  have hwd₁ : ν.withDensity (fun θ ↦ ENNReal.ofReal (f₁ θ)) = ν.withDensity (circleSymmRearr g₁) :=
    withDensity_congr_ae (hf₁_ae.mono fun _ hθ ↦ ENNReal.ofReal_toReal hθ.ne)
  have hwd₂ : ν.withDensity (fun θ ↦ ENNReal.ofReal (f₂ θ)) = ν.withDensity (circleSymmRearr g₂) :=
    withDensity_congr_ae (hf₂_ae.mono fun _ hθ ↦ ENNReal.ofReal_toReal hθ.ne)
  refine ⟨f₁, f₂, (measurable_circleSymmRearr g₁).ennreal_toReal,
    (measurable_circleSymmRearr g₂).ennreal_toReal, fun _ ↦ ENNReal.toReal_nonneg,
    fun _ ↦ ENNReal.toReal_nonneg,
    by rw [integral_toReal (measurable_circleSymmRearr g₁).aemeasurable hf₁_ae, hf₁_lint,
      ENNReal.toReal_one],
    by rw [integral_toReal (measurable_circleSymmRearr g₂).aemeasurable hf₂_ae, hf₂_lint,
      ENNReal.toReal_one],
    toReal_circleSymmRearr_antitone hg₁.aemeasurable (by rw [hg₁_int]; exact ENNReal.one_ne_top),
    toReal_circleSymmRearr_antitone hg₂.aemeasurable (by rw [hg₂_int]; exact ENNReal.one_ne_top),
    ?_, ?_, ?_⟩
  · rw [hwd₁]
    simpa [Measure.addHaarProbMeasure_addCircle_one_eq_volume, hP₁_eq] using
      klDiv_withDensity_circleSymmRearr_eq hg₁ hg₁_int
  · rw [hwd₂]
    simpa [Measure.addHaarProbMeasure_addCircle_one_eq_volume, hP₂_eq] using
      klDiv_withDensity_circleSymmRearr_eq hg₂ hg₂_int
  · rw [hwd₁, hwd₂]
    simpa [Measure.addHaarProbMeasure_addCircle_one_eq_volume] using
      klDiv_conv_le_circleSymmRearr P₁ P₂ h₁ h₂

/-- Non-vacuity witness: `klDiv_conv_le_circleSymmRearr` instantiates on `AddCircle (1 : ℝ)` with
normalized Haar measure. -/
private example :
    let P := Measure.addHaarProbMeasure (AddCircle (1 : ℝ))
    klDiv (P ∗ P) P ≤
      klDiv
        (((volume : Measure (AddCircle (1 : ℝ))).withDensity
            (circleSymmRearr (P.rnDeriv P))) ∗
          ((volume : Measure (AddCircle (1 : ℝ))).withDensity
            (circleSymmRearr (P.rnDeriv P))))
        P := by
  intro P
  have hkl : klDiv P P ≠ ⊤ := by simp
  exact klDiv_conv_le_circleSymmRearr P P hkl hkl

end LayerCakeAndKL

end PaperLib.InformationTheory
