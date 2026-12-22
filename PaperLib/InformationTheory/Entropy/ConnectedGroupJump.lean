/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The PaperLib contributors
-/
module

public import PaperLib.InformationTheory.Entropy.CompactGroup
public import PaperLib.InformationTheory.Entropy.CompactGroupJump

import PaperLib.InformationTheory.Entropy.CircleEntropyJump
import PaperLib.InformationTheory.Entropy.CompactGroupRearrangement
import PaperLib.InformationTheory.Entropy.SmallEntropyJump

/-!
# Unconditional Quantitative Entropy-Jump Inequality on Connected Compact Abelian Groups

This module combines the small-relative-entropy Hellinger–Young jump bound
(`PaperLib.InformationTheory.Entropy.SmallEntropyJump`), symmetric circle rearrangement
convolution majorization (`PaperLib.InformationTheory.Entropy.CompactGroupRearrangement`), and
the large-relative-entropy circle jump bound
(`PaperLib.InformationTheory.Entropy.CircleEntropyJump`) to prove unconditionally under standard
Lean axioms the quantitative convolution entropy-jump inequality on every connected, compact,
second-countable additive abelian topological group, together with its identically distributed,
Kullback–Leibler, and quintic lower-bound corollaries.

## Main results

- `PaperLib.InformationTheory.haarDiffEntropy_conv_sub_avg_ge_gavalakisJumpBound`: for any
  connected, compact, second-countable additive abelian topological group `G` and Borel
  probability measures `P₁, P₂` on `G` with finite relative entropy against normalized Haar
  measure `μ_G`,
  `max (ψ(h_G(P₁))) (ψ(h_G(P₂))) ≤ h_G(P₁ ∗ P₂) - (h_G(P₁) + h_G(P₂)) / 2`.
- `PaperLib.InformationTheory.haarDiffEntropy_conv_self_sub_ge_gavalakisJumpBound`: identically
  distributed specialization `ψ(h_G(P)) ≤ h_G(P ∗ P) - h_G(P)`.
- `PaperLib.InformationTheory.klDiv_avg_sub_conv_ge_gavalakisJumpBound`: Kullback–Leibler
  divergence form of the entropy-jump inequality.
- `PaperLib.InformationTheory.min_pow_five_div_le_haarDiffEntropy_conv_sub_avg`: explicit quintic
  lower bound `(min (-h_G(P₁)) (1 / 8)) ^ 5 / 33 ≤ h_G(P₁ ∗ P₂) - (h_G(P₁) + h_G(P₂)) / 2`.

## References

- J. H. B. Kemperman, *On products of sets in a locally compact group*, Fundamenta Mathematicae
  **56** (1964), 51–68, doi:10.4064/fm-56-1-51-68.
- L. Wang and M. Madiman, *Beyond the entropy power inequality, via rearrangements*, IEEE
  Transactions on Information Theory **60** (2014), no. 9, 5116–5137,
  doi:10.1109/TIT.2014.2338852.
- T. M. Cover and J. A. Thomas, *Elements of Information Theory*, 2nd ed., Wiley-Interscience,
  2006, doi:10.1002/047174882x.
- T. Tao, *Sumset and inverse sumset theory for Shannon entropy*, Combin. Probab. Comput. **19**
  (2010), 603–639, doi:10.1017/s0963548309990642.
* Sharang M. Sriramu, Lampros Gavalakis, Ioannis Kontoyiannis, Aaron B. Wagner, *Polarization on
  Bounded Euclidean Spaces and More General Compact Groups*, arXiv:2610.32760 (2026) (source
  licensed under CC BY 4.0).
-/

public section

open MeasureTheory ProbabilityTheory InformationTheory Set
open scoped ENNReal NNReal

namespace PaperLib.InformationTheory

section ConnectedGroupJump

private lemma gavalakisJumpBound_le_const (x : ℝ) : gavalakisJumpBound x ≤ 1 / 1048704 := by
  by_cases hx0 : 0 < x
  · rw [gavalakisJumpBound_of_pos hx0]
    norm_num
  · have hxle : x ≤ 0 := not_lt.mp hx0
    by_cases hx8 : x ≤ -1 / 8
    · rw [gavalakisJumpBound_of_le_neg_one_div_eight hx8]
    · have hgt : -1 / 8 ≤ x := (not_le.mp hx8).le
      calc gavalakisJumpBound x
          ≤ gavalakisJumpBound (-1 / 8) :=
            gavalakisJumpBound_antitoneOn (Set.mem_Iic.mpr (by norm_num))
              (Set.mem_Iic.mpr hxle) hgt
        _ = 1 / 1048704 := gavalakisJumpBound_neg_one_div_eight

variable {G : Type*} [AddCommGroup G] [TopologicalSpace G] [IsTopologicalAddGroup G]
  [CompactSpace G] [SecondCountableTopology G] [ConnectedSpace G]
  [MeasurableSpace G] [BorelSpace G]

/-- **Unconditional quantitative entropy-jump inequality on connected compact abelian groups**:
for any Borel probability measures `P₁, P₂` with finite relative entropy against normalized Haar
measure `μ_G` on a connected, compact, second-countable additive abelian topological group `G`,
`max (ψ(h_G(P₁))) (ψ(h_G(P₂))) ≤ h_G(P₁ ∗ P₂) - (h_G(P₁) + h_G(P₂)) / 2`. -/
theorem haarDiffEntropy_conv_sub_avg_ge_gavalakisJumpBound
    (P₁ P₂ : Measure G) [IsProbabilityMeasure P₁] [IsProbabilityMeasure P₂]
    (h₁ : klDiv P₁ (Measure.addHaarProbMeasure G) ≠ ⊤)
    (h₂ : klDiv P₂ (Measure.addHaarProbMeasure G) ≠ ⊤) :
    max (gavalakisJumpBound (haarDiffEntropy G P₁).toReal)
        (gavalakisJumpBound (haarDiffEntropy G P₂).toReal) ≤
      (haarDiffEntropy G (P₁ ∗ P₂)).toReal -
        ((haarDiffEntropy G P₁).toReal + (haarDiffEntropy G P₂).toReal) / 2 := by
  set μ := Measure.addHaarProbMeasure G
  set t₁ := (klDiv P₁ μ).toReal
  set t₂ := (klDiv P₂ μ).toReal
  by_cases hsmall : t₁ ≤ 3 / 10 ∧ t₂ ≤ 3 / 10
  · exact gavalakisJumpBound_le_of_small_kl P₁ P₂ h₁ h₂ hsmall.1 hsmall.2
  · have hmax_le :
        max (gavalakisJumpBound (haarDiffEntropy G P₁).toReal)
            (gavalakisJumpBound (haarDiffEntropy G P₂).toReal) ≤ 1 / 1048704 :=
      max_le (gavalakisJumpBound_le_const _) (gavalakisJumpBound_le_const _)
    refine hmax_le.trans ?_
    rw [toReal_haarDiffEntropy (P₁ ∗ P₂), toReal_haarDiffEntropy P₁, toReal_haarDiffEntropy P₂]
    change (1 / 1048704 : ℝ) ≤ -(klDiv (P₁ ∗ P₂) μ).toReal - (-t₁ + -t₂) / 2
    by_cases hgap : (2 / 1048704 : ℝ) ≤ |t₁ - t₂|
    · have hL : (klDiv (P₁ ∗ P₂) μ).toReal ≤ t₁ :=
        ENNReal.toReal_mono h₁ (klDiv_conv_le_left P₁ P₂)
      have hR : (klDiv (P₁ ∗ P₂) μ).toReal ≤ t₂ :=
        ENNReal.toReal_mono h₂ (klDiv_conv_le_right P₁ P₂)
      rcases le_or_gt t₁ t₂ with h12 | h12
      · rw [abs_of_nonpos (sub_nonpos.mpr h12)] at hgap
        linarith
      · rw [abs_of_pos (sub_pos.mpr h12)] at hgap
        linarith
    · have hgap_lt : |t₁ - t₂| < 2 / 1048704 := not_le.mp hgap
      have habs := abs_lt.mp hgap_lt
      have ht_large : (1 / 4 : ℝ) ≤ t₁ ∧ (1 / 4 : ℝ) ≤ t₂ := by
        rcases not_and_or.mp hsmall with h1gt | h2gt
        · have h1' : (3 / 10 : ℝ) < t₁ := not_le.mp h1gt
          constructor <;> linarith
        · have h2' : (3 / 10 : ℝ) < t₂ := not_le.mp h2gt
          constructor <;> linarith
      have hP₁_ac : P₁ ≪ μ := (klDiv_ne_top_iff.mp h₁).1
      have hP₂_ac : P₂ ≪ μ := (klDiv_ne_top_iff.mp h₂).1
      set g₁ := P₁.rnDeriv μ; set g₂ := P₂.rnDeriv μ
      have hg₁_m : Measurable g₁ := Measure.measurable_rnDeriv P₁ μ
      have hg₂_m : Measurable g₂ := Measure.measurable_rnDeriv P₂ μ
      have hg₁_int : ∫⁻ x, g₁ x ∂μ = 1 := (Measure.lintegral_rnDeriv hP₁_ac).trans measure_univ
      have hg₂_int : ∫⁻ x, g₂ x ∂μ = 1 := (Measure.lintegral_rnDeriv hP₂_ac).trans measure_univ
      have hP₁_wd : μ.withDensity g₁ = P₁ := Measure.withDensity_rnDeriv_eq P₁ μ hP₁_ac
      have hP₂_wd : μ.withDensity g₂ = P₂ := Measure.withDensity_rnDeriv_eq P₂ μ hP₂_ac
      set ν : Measure (AddCircle (1 : ℝ)) := volume
      have hν_eq : Measure.addHaarProbMeasure (AddCircle (1 : ℝ)) = ν :=
        Measure.addHaarProbMeasure_addCircle_one_eq_volume
      set f₁ := circleSymmRearr g₁; set f₂ := circleSymmRearr g₂
      set Q₁ : Measure (AddCircle (1 : ℝ)) := ν.withDensity f₁
      set Q₂ : Measure (AddCircle (1 : ℝ)) := ν.withDensity f₂
      have hf₁_int : ∫⁻ θ, f₁ θ ∂ν = 1 := by
        rw [lintegral_circleSymmRearr_eq hg₁_m.aemeasurable, hg₁_int]
      have hf₂_int : ∫⁻ θ, f₂ θ ∂ν = 1 := by
        rw [lintegral_circleSymmRearr_eq hg₂_m.aemeasurable, hg₂_int]
      have hkl₁_eq : klDiv Q₁ ν = klDiv P₁ μ := by
        have h := klDiv_withDensity_circleSymmRearr_eq hg₁_m hg₁_int
        rwa [hν_eq, hP₁_wd] at h
      have hkl₂_eq : klDiv Q₂ ν = klDiv P₂ μ := by
        have h := klDiv_withDensity_circleSymmRearr_eq hg₂_m hg₂_int
        rwa [hν_eq, hP₂_wd] at h
      have hkl_conv_le : klDiv (P₁ ∗ P₂) μ ≤ klDiv (Q₁ ∗ Q₂) ν := by
        simpa [Q₁, Q₂, hν_eq] using klDiv_conv_le_circleSymmRearr P₁ P₂ h₁ h₂
      have hcircle := circle_antitone_norm_kl_jump_ennreal (T := (1 : ℝ)) (c := (1 / 4 : ℝ))
        (by norm_num) (measurable_circleSymmRearr g₁) (measurable_circleSymmRearr g₂)
        (by rwa [hν_eq]) (by rwa [hν_eq])
        (fun x y hxy ↦ circleSymmRearr_antitone_norm g₁ hxy)
        (fun x y hxy ↦ circleSymmRearr_antitone_norm g₂ hxy)
        (by rw [hν_eq, hkl₁_eq]; exact h₁) (by rw [hν_eq, hkl₂_eq]; exact h₂)
        (by rw [hν_eq, hkl₁_eq]; exact ht_large.1) (by rw [hν_eq, hkl₂_eq]; exact ht_large.2)
      have : IsProbabilityMeasure Q₁ :=
        measure_withDensity_circleSymmRearr_isProbabilityMeasure hg₁_m.aemeasurable hg₁_int
      have : IsProbabilityMeasure Q₂ :=
        measure_withDensity_circleSymmRearr_isProbabilityMeasure hg₂_m.aemeasurable hg₂_int
      have hQconv_fin : klDiv (Q₁ ∗ Q₂) ν ≠ ⊤ := by
        rw [← hν_eq]
        exact ne_top_of_le_ne_top (by rw [hν_eq, hkl₁_eq]; exact h₁) (klDiv_conv_le_left Q₁ Q₂)
      have hconv_real : (klDiv (P₁ ∗ P₂) μ).toReal ≤ (klDiv (Q₁ ∗ Q₂) ν).toReal :=
        ENNReal.toReal_mono hQconv_fin hkl_conv_le
      dsimp only at hcircle
      rw [hν_eq] at hcircle
      rw [toReal_haarDiffEntropy (Q₁ ∗ Q₂), toReal_haarDiffEntropy Q₁, toReal_haarDiffEntropy Q₂,
        hν_eq, hkl₁_eq, hkl₂_eq] at hcircle
      have hmin : (1 / 1048704 : ℝ) ≤ min (3 / 4000 : ℝ) ((1 / 4 : ℝ) / 20000) := by norm_num
      linarith

/-- Identically distributed specialization of the quantitative connected-group entropy-jump
inequality: `ψ(h_G(P)) ≤ h_G(P ∗ P) - h_G(P)`. -/
theorem haarDiffEntropy_conv_self_sub_ge_gavalakisJumpBound
    (P : Measure G) [IsProbabilityMeasure P]
    (h : klDiv P (Measure.addHaarProbMeasure G) ≠ ⊤) :
    gavalakisJumpBound (haarDiffEntropy G P).toReal ≤
      (haarDiffEntropy G (P ∗ P)).toReal - (haarDiffEntropy G P).toReal := by
  have hj := haarDiffEntropy_conv_sub_avg_ge_gavalakisJumpBound P P h h
  simp only [max_self] at hj
  linarith

/-- Negentropy (Kullback–Leibler divergence) form of the quantitative connected-group entropy-jump
inequality. -/
theorem klDiv_avg_sub_conv_ge_gavalakisJumpBound
    (P₁ P₂ : Measure G) [IsProbabilityMeasure P₁] [IsProbabilityMeasure P₂]
    (h₁ : klDiv P₁ (Measure.addHaarProbMeasure G) ≠ ⊤)
    (h₂ : klDiv P₂ (Measure.addHaarProbMeasure G) ≠ ⊤) :
    max (gavalakisJumpBound (-(klDiv P₁ (Measure.addHaarProbMeasure G)).toReal))
        (gavalakisJumpBound (-(klDiv P₂ (Measure.addHaarProbMeasure G)).toReal)) ≤
      ((klDiv P₁ (Measure.addHaarProbMeasure G)).toReal +
        (klDiv P₂ (Measure.addHaarProbMeasure G)).toReal) / 2 -
        (klDiv (P₁ ∗ P₂) (Measure.addHaarProbMeasure G)).toReal := by
  have hj := haarDiffEntropy_conv_sub_avg_ge_gavalakisJumpBound P₁ P₂ h₁ h₂
  rw [toReal_haarDiffEntropy, toReal_haarDiffEntropy, toReal_haarDiffEntropy] at hj
  linarith

/-- Quintic lower bound on the one-step entropy jump `h_G(P₁ ∗ P₂) - (h_G(P₁) + h_G(P₂)) / 2` on
connected compact second-countable additive abelian topological groups. -/
theorem min_pow_five_div_le_haarDiffEntropy_conv_sub_avg
    (P₁ P₂ : Measure G) [IsProbabilityMeasure P₁] [IsProbabilityMeasure P₂]
    (h₁ : klDiv P₁ (Measure.addHaarProbMeasure G) ≠ ⊤)
    (h₂ : klDiv P₂ (Measure.addHaarProbMeasure G) ≠ ⊤) :
    (min (-(haarDiffEntropy G P₁).toReal) (1 / 8)) ^ 5 / 33 ≤
      (haarDiffEntropy G (P₁ ∗ P₂)).toReal -
        ((haarDiffEntropy G P₁).toReal + (haarDiffEntropy G P₂).toReal) / 2 := by
  have hnonpos : (haarDiffEntropy G P₁).toReal ≤ 0 := by
    rw [toReal_haarDiffEntropy]
    exact neg_nonpos.mpr ENNReal.toReal_nonneg
  calc (min (-(haarDiffEntropy G P₁).toReal) (1 / 8)) ^ 5 / 33
      ≤ gavalakisJumpBound (haarDiffEntropy G P₁).toReal :=
        min_pow_five_div_le_gavalakisJumpBound hnonpos
    _ ≤ max (gavalakisJumpBound (haarDiffEntropy G P₁).toReal)
          (gavalakisJumpBound (haarDiffEntropy G P₂).toReal) :=
        le_max_left _ _
    _ ≤ (haarDiffEntropy G (P₁ ∗ P₂)).toReal -
          ((haarDiffEntropy G P₁).toReal + (haarDiffEntropy G P₂).toReal) / 2 :=
        haarDiffEntropy_conv_sub_avg_ge_gavalakisJumpBound P₁ P₂ h₁ h₂

end ConnectedGroupJump

private example (P₁ P₂ : Measure (AddCircle (1 : ℝ))) [IsProbabilityMeasure P₁]
    [IsProbabilityMeasure P₂]
    (h₁ : klDiv P₁ (Measure.addHaarProbMeasure (AddCircle (1 : ℝ))) ≠ ⊤)
    (h₂ : klDiv P₂ (Measure.addHaarProbMeasure (AddCircle (1 : ℝ))) ≠ ⊤) :
    max (gavalakisJumpBound (haarDiffEntropy (AddCircle (1 : ℝ)) P₁).toReal)
        (gavalakisJumpBound (haarDiffEntropy (AddCircle (1 : ℝ)) P₂).toReal) ≤
      (haarDiffEntropy (AddCircle (1 : ℝ)) (P₁ ∗ P₂)).toReal -
        ((haarDiffEntropy (AddCircle (1 : ℝ)) P₁).toReal +
          (haarDiffEntropy (AddCircle (1 : ℝ)) P₂).toReal) / 2 :=
  haarDiffEntropy_conv_sub_avg_ge_gavalakisJumpBound P₁ P₂ h₁ h₂

end PaperLib.InformationTheory
