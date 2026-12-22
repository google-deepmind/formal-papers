module

public import PaperLib.InformationTheory.ChannelCapacity.Defs
public import PaperLib.InformationTheory.Entropy.Conditional
public import PaperLib.InformationTheory.Entropy.FannesAudenaert
public import PaperLib.InformationTheory.Entropy.Shannon
public import Mathlib.MeasureTheory.Measure.TotalVariation.Defs

import Mathlib.Analysis.Convex.Caratheodory
import Mathlib.LinearAlgebra.AffineSpace.FiniteDimensional
import Mathlib.LinearAlgebra.Dimension.Constructions
import Mathlib.MeasureTheory.VectorMeasure.Variation.Basic
import TauCeti.MeasureTheory.Measure.TotalVariation.Countable
import TauCeti.Probability.ProbabilityMassFunction.Finite

/-!
# Total-Variation Continuity of Entropy, Csiszár's Sum Identity, and Support Reduction

Continuity of discrete Shannon entropy and conditional Shannon entropy in normalized
total-variation distance (Csiszár–Körner coupling bounds, with conditional entropy continuity
independent of the conditioning alphabet size), Csiszár's conditional mutual-information sum
identity, and Carathéodory / Fenchel–Eggleston support reduction for discrete channels.

## Main declarations

- Normalized TV distance and binary-entropy envelope:
  `InformationTheory.pmfTVDist_eq_pmfL1Dist_div_two`,
  `InformationTheory.pmfTVDist_eq_tvDist_div_two`,
  `InformationTheory.binEntropy_le_binEntropy_min`,
  `InformationTheory.monotoneOn_mul_add_binEntropy_min`,
  `InformationTheory.concaveOn_mul_add_binEntropy_min`.
- Continuity of Shannon and conditional Shannon entropy:
  `InformationTheory.abs_pmfShannonEntropyReal_sub_le_tvDist`,
  `InformationTheory.abs_pmfEntropyBase_sub_le`,
  `InformationTheory.abs_shannonEntropyReal_sub_le_tvDist`,
  `InformationTheory.abs_condEntropyReal_pmf_sub_le`,
  `InformationTheory.abs_condEntropyReal_sub_le`,
  `InformationTheory.abs_condEntropyRVReal_sub_le_tvDist`.
- Csiszár's sum identity and support reduction: `InformationTheory.csiszar_sum_identity`,
  `InformationTheory.exists_pmf_supportReduction_comp`,
  `InformationTheory.exists_pmf_supportReduction`,
  `InformationTheory.exists_pmf_supportReduction_prod`.
- Non-vacuity witnesses: `InformationTheory.exists_pmf_bool_tvDist_entropy_continuity`,
  `InformationTheory.exists_pmf_bool_condEntropyReal_continuity`,
  `InformationTheory.exists_fin_three_csiszar_sum_identity_pos`,
  `InformationTheory.exists_fin_four_pmf_supportReduction`.

## References

* Sidong Guo, Tyler Kann, Teodora Baluta, Matthieu R. Bloch, *Covert Multi-bit LLM Watermarking:
  An Information Theory and Coding Approach*, arXiv:2605.16709 (2026) (source licensed under CC
  BY 4.0).
-/

public section

noncomputable section

open scoped BigOperators ENNReal NNReal
open MeasureTheory ProbabilityTheory Set

namespace InformationTheory

/-! ### 1. Total-variation distance on finite `PMF`s and binary-entropy envelope -/

section PMFTVDistance

variable {X : Type*} [Fintype X]

/-- Half-$\ell_1$ characterization `pmfTVDist p q = pmfL1Dist p q / 2`. -/
theorem pmfTVDist_eq_pmfL1Dist_div_two (p q : PMF X) : pmfTVDist p q = pmfL1Dist p q / 2 := by
  rw [pmfTVDist_def, pmfL1Dist_def]; ring

/-- Coupling-overlap identity: `pmfTVDist p q = 1 - ∑ x, min (p x).toReal (q x).toReal`. -/
theorem pmfTVDist_eq_one_sub_sum_min (p q : PMF X) :
    pmfTVDist p q = 1 - ∑ x : X, min (p x).toReal (q x).toReal := by
  have hpt : ∀ x : X, |(p x).toReal - (q x).toReal| =
      (p x).toReal + (q x).toReal - 2 * min (p x).toReal (q x).toReal := fun x ↦ by
    rcases le_total (p x).toReal (q x).toReal with h | h
    · rw [min_eq_left h, abs_of_nonpos (sub_nonpos.mpr h)]; ring
    · rw [min_eq_right h, abs_of_nonneg (sub_nonneg.mpr h)]; ring
  rw [pmfTVDist_eq_pmfL1Dist_div_two, pmfL1Dist_def]
  simp_rw [hpt, Finset.sum_sub_distrib, Finset.sum_add_distrib, ← Finset.mul_sum,
    p.sum_toReal_eq_one, q.sum_toReal_eq_one]; ring

/-- Positive-part formula: `pmfTVDist p q = ∑ x, max 0 ((p x).toReal - (q x).toReal)`. -/
theorem pmfTVDist_eq_sum_pos_part (p q : PMF X) :
    pmfTVDist p q = ∑ x : X, max 0 ((p x).toReal - (q x).toReal) := by
  have hpt : ∀ x : X, max 0 ((p x).toReal - (q x).toReal) =
      (p x).toReal - min (p x).toReal (q x).toReal := fun x ↦ by
    rcases le_total (p x).toReal (q x).toReal with h | h
    · rw [min_eq_left h, max_eq_left (sub_nonpos.mpr h), sub_self]
    · rw [min_eq_right h, max_eq_right (sub_nonneg.mpr h)]
  rw [pmfTVDist_eq_one_sub_sum_min]
  simp_rw [hpt, Finset.sum_sub_distrib, p.sum_toReal_eq_one]

/-- On a finite measurable singleton space, `pmfTVDist p q` equals
`tvDist p.toMeasure q.toMeasure / 2`. -/
theorem pmfTVDist_eq_tvDist_div_two [MeasurableSpace X] [MeasurableSingletonClass X]
    (p q : PMF X) : pmfTVDist p q = tvDist p.toMeasure q.toMeasure / 2 := by
  rw [pmfTVDist_eq_pmfL1Dist_div_two, pmfL1Dist_def, tvDist_eq_tsum_abs_singleton, tsum_fintype]
  congr 1; refine Finset.sum_congr rfl fun x _ ↦ ?_
  rw [Measure.real, Measure.real, p.toMeasure_apply_singleton x (measurableSet_singleton x),
    q.toMeasure_apply_singleton x (measurableSet_singleton x)]

/-- For probability measures `μ, ν` on a finite measurable singleton space,
`tvDist μ ν / 2 = pmfTVDist μ.toPMF ν.toPMF`. -/
theorem tvDist_div_two_eq_pmfTVDist [MeasurableSpace X] [MeasurableSingletonClass X]
    (μ ν : Measure X) [IsProbabilityMeasure μ] [IsProbabilityMeasure ν] :
    tvDist μ ν / 2 = pmfTVDist μ.toPMF ν.toPMF := by
  rw [pmfTVDist_eq_tvDist_div_two, μ.toPMF_toMeasure, ν.toPMF_toMeasure]

end PMFTVDistance

/-- On all of `ℝ`, `Real.binEntropy t ≤ Real.binEntropy (min t (1 / 2))`. -/
theorem binEntropy_le_binEntropy_min (t : ℝ) :
    Real.binEntropy t ≤ Real.binEntropy (min t (1 / 2)) := by
  rcases le_total t (1 / 2) with ht | ht
  · rw [min_eq_left ht]
  · rw [min_eq_right ht, one_div, Real.binEntropy_two_inv]; exact Real.binEntropy_le_log_two

/-- The truncated binary entropy `t ↦ Real.binEntropy (min t (1 / 2))` is monotone on `[0, ∞)`. -/
theorem monotoneOn_binEntropy_min :
    MonotoneOn (fun t ↦ Real.binEntropy (min t (1 / 2))) (Set.Ici 0) := by
  intro s hs t ht hst; dsimp only
  rcases le_total t (1 / 2) with ht_le | ht_ge
  · have hs_le : s ≤ 1 / 2 := hst.trans ht_le
    rw [min_eq_left hs_le, min_eq_left ht_le]
    exact Real.binEntropy_strictMonoOn.monotoneOn
      ⟨hs, hs_le.trans_eq (by norm_num)⟩ ⟨ht, ht_le.trans_eq (by norm_num)⟩ hst
  · rw [min_eq_right ht_ge, one_div, Real.binEntropy_two_inv]; exact Real.binEntropy_le_log_two

/-- The truncated binary entropy `t ↦ Real.binEntropy (min t (1 / 2))` is concave on `[0, ∞)`. -/
theorem concaveOn_binEntropy_min :
    ConcaveOn ℝ (Set.Ici 0) (fun t ↦ Real.binEntropy (min t (1 / 2))) := by
  refine ⟨convex_Ici 0, fun s hs t ht a b ha hb hab ↦ ?_⟩
  simp only [smul_eq_mul]
  rcases le_total (a * s + b * t) (1 / 2) with hmid | hmid
  · rw [min_eq_left hmid]
    have hs' : min s (1 / 2) ∈ Set.Icc (0 : ℝ) 1 :=
      ⟨le_min hs (by norm_num), (min_le_right _ _).trans (by norm_num)⟩
    have ht' : min t (1 / 2) ∈ Set.Icc (0 : ℝ) 1 :=
      ⟨le_min ht (by norm_num), (min_le_right _ _).trans (by norm_num)⟩
    have hcomb_le : a * min s (1 / 2) + b * min t (1 / 2) ≤ a * s + b * t :=
      add_le_add (mul_le_mul_of_nonneg_left (min_le_left _ _) ha)
        (mul_le_mul_of_nonneg_left (min_le_left _ _) hb)
    exact (Real.strictConcave_binEntropy.concaveOn.2 hs' ht' ha hb hab).trans
      (Real.binEntropy_strictMonoOn.monotoneOn
        ⟨add_nonneg (mul_nonneg ha hs'.1) (mul_nonneg hb ht'.1),
          (hcomb_le.trans hmid).trans_eq (by norm_num)⟩
        ⟨add_nonneg (mul_nonneg ha hs) (mul_nonneg hb ht), hmid.trans_eq (by norm_num)⟩ hcomb_le)
  · rw [min_eq_right hmid, show Real.binEntropy (1 / 2 : ℝ) = Real.log 2 by
      rw [one_div, Real.binEntropy_two_inv]]
    linarith [mul_le_mul_of_nonneg_left (Real.binEntropy_le_log_two (p := min s (1 / 2))) ha,
      mul_le_mul_of_nonneg_left (Real.binEntropy_le_log_two (p := min t (1 / 2))) hb,
      show a * Real.log 2 + b * Real.log 2 = Real.log 2 by rw [← add_mul, hab, one_mul]]

/-- For `0 ≤ c`, `t ↦ t * c + Real.binEntropy (min t (1 / 2))` is monotone on `[0, ∞)`. -/
theorem monotoneOn_mul_add_binEntropy_min {c : ℝ} (hc : 0 ≤ c) :
    MonotoneOn (fun t ↦ t * c + Real.binEntropy (min t (1 / 2))) (Set.Ici 0) :=
  fun _ hs _ ht hst ↦ add_le_add (mul_le_mul_of_nonneg_right hst hc)
    (monotoneOn_binEntropy_min hs ht hst)

/-- For any `c : ℝ`, `t ↦ t * c + Real.binEntropy (min t (1 / 2))` is concave on `[0, ∞)`. -/
theorem concaveOn_mul_add_binEntropy_min (c : ℝ) :
    ConcaveOn ℝ (Set.Ici 0) (fun t ↦ t * c + Real.binEntropy (min t (1 / 2))) :=
  ⟨convex_Ici 0, fun _ hs _ ht _ _ _ _ hab ↦ by
    have h := concaveOn_binEntropy_min.2 hs ht ‹_› ‹_› hab
    simp only [smul_eq_mul] at h ⊢; linarith⟩

/-! ### 2. TV-continuity of discrete Shannon entropy and conditional Shannon entropy -/

private lemma mix_coupling_decompositions {X : Type*} [Fintype X] {p q : PMF X}
    (hT0 : 0 < pmfTVDist p q) (hT1 : pmfTVDist p q < 1) :
    let T := pmfTVDist p q
    let a : ℝ≥0 := ⟨1 - T, sub_nonneg.mpr hT1.le⟩
    let b : ℝ≥0 := ⟨T, hT0.le⟩
    ∃ (hab : a + b = 1) (r p' q' : PMF X), p = r.mix hab p' ∧ q = r.mix hab q' := by
  intro T a b
  have hab : a + b = 1 :=
    NNReal.eq (show ((a + b : ℝ≥0) : ℝ) = 1 by change (1 - T) + T = 1; ring)
  have ha_pos : 0 < 1 - T := sub_pos.mpr hT1
  let m : X → ℝ := fun x ↦ min (p x).toReal (q x).toReal
  have hm_nn (x) : 0 ≤ m x := le_min ENNReal.toReal_nonneg ENNReal.toReal_nonneg
  have hm_sum : ∑ x : X, m x = 1 - T := by linarith [pmfTVDist_eq_one_sub_sum_min p q]
  let r : PMF X := PMF.ofFintype (fun x ↦ ENNReal.ofReal (m x / (1 - T))) (by
    rw [← ENNReal.ofReal_sum_of_nonneg (s := Finset.univ) fun x _ ↦
      div_nonneg (hm_nn x) ha_pos.le, ← Finset.sum_div, hm_sum, div_self ha_pos.ne',
      ENNReal.ofReal_one])
  have mkPart (u : PMF X) (hmu : ∀ x, m x ≤ (u x).toReal) : ∃ u' : PMF X, u = r.mix hab u' := by
    have hu_nn (x) : 0 ≤ ((u x).toReal - m x) / T := div_nonneg (sub_nonneg.mpr (hmu x)) hT0.le
    let u' : PMF X := PMF.ofFintype (fun x ↦ ENNReal.ofReal (((u x).toReal - m x) / T)) (by
      rw [← ENNReal.ofReal_sum_of_nonneg (s := Finset.univ) fun x _ ↦ hu_nn x, ← Finset.sum_div,
        Finset.sum_sub_distrib, u.sum_toReal_eq_one, hm_sum, sub_sub_cancel, div_self hT0.ne',
        ENNReal.ofReal_one])
    refine ⟨u', PMF.ext fun x ↦ (ENNReal.toReal_eq_toReal_iff' (u.apply_ne_top x)
      ((r.mix hab u').apply_ne_top x)).1 ?_⟩
    rw [PMF.mix_apply, ENNReal.toReal_add (ENNReal.mul_ne_top ENNReal.coe_ne_top
        (r.apply_ne_top x)) (ENNReal.mul_ne_top ENNReal.coe_ne_top (u'.apply_ne_top x)),
      ENNReal.toReal_mul, ENNReal.toReal_mul, ENNReal.coe_toReal, ENNReal.coe_toReal,
      show (a : ℝ) = 1 - T from rfl, show (b : ℝ) = T from rfl, PMF.ofFintype_apply,
      PMF.ofFintype_apply, ENNReal.toReal_ofReal (div_nonneg (hm_nn x) ha_pos.le),
      ENNReal.toReal_ofReal (hu_nn x), mul_div_cancel₀ _ ha_pos.ne',
      mul_div_cancel₀ _ hT0.ne']; ring
  obtain ⟨p', hp'⟩ := mkPart p fun _ ↦ min_le_left _ _
  obtain ⟨q', hq'⟩ := mkPart q fun _ ↦ min_le_right _ _
  exact ⟨hab, r, p', q', hp', hq'⟩

private lemma abs_sub_le_of_mix {α : Type*} [Fintype α] (f : PMF α → ℝ) (B : ℝ)
    (hnn : ∀ r : PMF α, 0 ≤ f r) (hle : ∀ r : PMF α, f r ≤ B)
    (hmix : ∀ {a b : ℝ≥0} (hab : a + b = 1) (r p' : PMF α),
      (a : ℝ) * f r + (b : ℝ) * f p' ≤ f (r.mix hab p') ∧
      f (r.mix hab p') ≤ (a : ℝ) * f r + (b : ℝ) * f p' + Real.binEntropy (b : ℝ))
    (p q : PMF α) :
    |f p - f q| ≤ pmfTVDist p q * B + Real.binEntropy (pmfTVDist p q) := by
  have h1 (u v : PMF α) : f u - f v ≤ pmfTVDist u v * B + Real.binEntropy (pmfTVDist u v) := by
    set T := pmfTVDist u v
    rcases eq_or_lt_of_le (pmfTVDist_nonneg u v) with hT0 | hT0_pos
    · have huv : u = v := (pmfTVDist_eq_zero_iff u v).mp hT0.symm; subst huv; simp [T]
    rcases eq_or_lt_of_le (pmfTVDist_le_one u v) with hT1 | hT1_lt
    · rw [show T = 1 from hT1]; simp only [one_mul, Real.binEntropy_one, add_zero]
      linarith [hle u, hnn v]
    obtain ⟨hab, r, u', v', hu_mix, hv_mix⟩ := mix_coupling_decompositions hT0_pos hT1_lt
    have hup := (hmix hab r u').2; have hlo := (hmix hab r v').1
    rw [← hu_mix] at hup; rw [← hv_mix] at hlo
    change f u ≤ (1 - T) * f r + T * f u' + Real.binEntropy T at hup
    change (1 - T) * f r + T * f v' ≤ f v at hlo
    nlinarith [hle u', hnn v']
  exact abs_sub_le_iff.mpr ⟨h1 p q, by rw [pmfTVDist_comm]; exact h1 q p⟩

/-- **Csiszár–Körner total-variation continuity of discrete Shannon entropy**: for probability
mass functions `p, q : PMF X` on a finite type `X`,
`|pmfShannonEntropyReal p - pmfShannonEntropyReal q| ≤
  pmfTVDist p q * Real.log (Fintype.card X) + Real.binEntropy (pmfTVDist p q)`. -/
theorem abs_pmfShannonEntropyReal_sub_le_tvDist {X : Type*} [Fintype X] (p q : PMF X) :
    |pmfShannonEntropyReal p - pmfShannonEntropyReal q| ≤
      pmfTVDist p q * Real.log (Fintype.card X) + Real.binEntropy (pmfTVDist p q) :=
  abs_sub_le_of_mix pmfShannonEntropyReal (Real.log (Fintype.card X))
    pmfShannonEntropyReal_nonneg pmfShannonEntropyReal_le_log_card
    (fun {a b} hab r p' ↦ ⟨add_mul_pmfShannonEntropyReal_le_mix hab r p', by
      have hab' : (a : ℝ) = 1 - (b : ℝ) := by
        linarith [show (a : ℝ) + (b : ℝ) = 1 from mod_cast hab]
      linarith [pmfShannonEntropyReal_mix_le_add_binEntropy hab r p',
        show Real.binEntropy (a : ℝ) = Real.binEntropy (b : ℝ) by
          rw [hab', Real.binEntropy_one_sub]]⟩) p q

/-- Monotone-concave version of `abs_pmfShannonEntropyReal_sub_le_tvDist` using
`Real.binEntropy (min (pmfTVDist p q) (1 / 2))`. -/
theorem abs_pmfShannonEntropyReal_sub_le_monotone {X : Type*} [Fintype X] (p q : PMF X) :
    |pmfShannonEntropyReal p - pmfShannonEntropyReal q| ≤
      pmfTVDist p q * Real.log (Fintype.card X) +
        Real.binEntropy (min (pmfTVDist p q) (1 / 2)) :=
  (abs_pmfShannonEntropyReal_sub_le_tvDist p q).trans
    (by gcongr; exact binEntropy_le_binEntropy_min _)

private lemma pmfEntropyBase_sub_of_shannon {X : Type*} [Fintype X] {D : ℕ} {p q : PMF X} {b : ℝ}
    (hb : |pmfShannonEntropyReal p - pmfShannonEntropyReal q| ≤
      pmfTVDist p q * Real.log (Fintype.card X) + b) :
    |pmfEntropyBase D p - pmfEntropyBase D q| ≤
      pmfTVDist p q * Real.logb D (Fintype.card X) + b / Real.log D := by
  have hlogD : 0 ≤ Real.log (D : ℝ) := Real.log_natCast_nonneg D
  rw [pmfEntropyBase_def, pmfEntropyBase_def, ← pmfShannonEntropyReal_def,
    ← pmfShannonEntropyReal_def, ← sub_div, abs_div, abs_of_nonneg hlogD, Real.logb,
    mul_div_assoc', ← add_div]
  exact div_le_div_of_nonneg_right hb hlogD

/-- Base-`D` total-variation continuity of discrete Shannon entropy for every natural base `D`. -/
theorem abs_pmfEntropyBase_sub_le {X : Type*} [Fintype X] (D : ℕ) (p q : PMF X) :
    |pmfEntropyBase D p - pmfEntropyBase D q| ≤
      pmfTVDist p q * Real.logb D (Fintype.card X) +
        Real.binEntropy (pmfTVDist p q) / Real.log D :=
  pmfEntropyBase_sub_of_shannon (abs_pmfShannonEntropyReal_sub_le_tvDist p q)

/-- Monotone-concave base-`D` total-variation continuity of discrete Shannon entropy. -/
theorem abs_pmfEntropyBase_sub_le_monotone {X : Type*} [Fintype X] (D : ℕ) (p q : PMF X) :
    |pmfEntropyBase D p - pmfEntropyBase D q| ≤
      pmfTVDist p q * Real.logb D (Fintype.card X) +
        Real.binEntropy (min (pmfTVDist p q) (1 / 2)) / Real.log D :=
  pmfEntropyBase_sub_of_shannon (abs_pmfShannonEntropyReal_sub_le_monotone p q)

/-- Total-variation continuity of real-valued Shannon entropy for probability measures on a finite
measurable singleton space. -/
theorem abs_shannonEntropyReal_sub_le_tvDist {X : Type*} [Fintype X] [MeasurableSpace X]
    [MeasurableSingletonClass X] (μ ν : Measure X) [IsProbabilityMeasure μ]
    [IsProbabilityMeasure ν] :
    |shannonEntropyReal μ - shannonEntropyReal ν| ≤
      (tvDist μ ν / 2) * Real.log (Fintype.card X) +
        Real.binEntropy (min (tvDist μ ν / 2) (1 / 2)) := by
  rw [← μ.toPMF_toMeasure, ← ν.toPMF_toMeasure, shannonEntropyReal_toMeasure,
    shannonEntropyReal_toMeasure, ← pmfTVDist_eq_tvDist_div_two]
  exact abs_pmfShannonEntropyReal_sub_le_monotone μ.toPMF ν.toPMF

/-- Conditional entropy of a probability measure on `X × Y` is bounded by
`Real.log (Fintype.card X)`. -/
theorem condEntropyReal_le_log_card {X Y : Type*} [Fintype X] [Fintype Y] [MeasurableSpace X]
    [MeasurableSingletonClass X] [MeasurableSpace Y] [MeasurableSingletonClass Y]
    (ρ : Measure (X × Y)) [IsProbabilityMeasure ρ] :
    condEntropyReal ρ ≤ Real.log (Fintype.card X) := by
  calc condEntropyReal ρ = condEntropyRVReal Prod.fst Prod.snd ρ := by
        rw [condEntropyRVReal_def, show (ρ.map fun z ↦ (z.1, z.2)) = ρ from Measure.map_id]
    _ ≤ shannonEntropyRVReal Prod.fst ρ := condEntropyRVReal_le_shannonEntropyRVReal
        measurable_fst.aemeasurable measurable_snd.aemeasurable
    _ ≤ Real.log (Fintype.card X) := by
        rw [shannonEntropyRVReal_def]; exact shannonEntropyReal_le_log_card _

/-- Conditional entropy of random variables into `X` and `Y` is bounded by
`Real.log (Fintype.card X)`. -/
theorem condEntropyRVReal_le_log_card {Ω X Y : Type*} [MeasurableSpace Ω] [Fintype X] [Fintype Y]
    [MeasurableSpace X] [MeasurableSingletonClass X] [MeasurableSpace Y]
    [MeasurableSingletonClass Y] (U : Ω → X) (V : Ω → Y) (P : Measure Ω)
    [IsProbabilityMeasure P] :
    condEntropyRVReal U V P ≤ Real.log (Fintype.card X) := by
  rw [condEntropyRVReal_def]; exact condEntropyReal_le_log_card _

private lemma sum_negMulLog_const_mul {α : Type*} [Fintype α] (c : ℝ) (p : PMF α) :
    ∑ x : α, Real.negMulLog (c * (p x).toReal) =
      c * pmfShannonEntropyReal p + Real.negMulLog c := by
  simp_rw [Real.negMulLog_mul, Finset.sum_add_distrib, ← Finset.sum_mul, p.sum_toReal_eq_one,
    one_mul, ← Finset.mul_sum, ← pmfShannonEntropyReal_def]; ring

private lemma pmfShannonEntropyReal_bool_mix {α : Type*} [Fintype α] {a b : ℝ} (ha : a = 1 - b)
    (q₀ q₁ : PMF α) (π : PMF (Bool × α))
    (ht : ∀ x, (π (true, x)).toReal = b * (q₁ x).toReal)
    (hf : ∀ x, (π (false, x)).toReal = a * (q₀ x).toReal) :
    pmfShannonEntropyReal π =
      Real.binEntropy b + a * pmfShannonEntropyReal q₀ + b * pmfShannonEntropyReal q₁ := by
  rw [pmfShannonEntropyReal_def, Fintype.sum_prod_type, Fintype.sum_bool]
  simp_rw [ht, hf, sum_negMulLog_const_mul, Real.binEntropy_eq_negMulLog_add_negMulLog_one_sub,
    ← ha]; ring

private lemma condEntropyReal_mix_bounds {X Y : Type*} [Fintype X] [Fintype Y]
    [MeasurableSpace X] [MeasurableSingletonClass X] [MeasurableSpace Y]
    [MeasurableSingletonClass Y] {a b : ℝ≥0} (hab : a + b = 1) (r p' : PMF (X × Y)) :
    (a : ℝ) * condEntropyReal r.toMeasure + (b : ℝ) * condEntropyReal p'.toMeasure ≤
        condEntropyReal (r.mix hab p').toMeasure ∧
      condEntropyReal (r.mix hab p').toMeasure ≤
        (a : ℝ) * condEntropyReal r.toMeasure + (b : ℝ) * condEntropyReal p'.toMeasure +
          Real.binEntropy (b : ℝ) := by
  classical
  have hsum_one (q : PMF (X × Y)) : ∑ z : X × Y, q z = 1 := by rw [← q.tsum_coe, tsum_fintype]
  have hab_enn : (b : ℝ≥0∞) + (a : ℝ≥0∞) = 1 := by
    rw [add_comm, ← ENNReal.coe_add, hab, ENNReal.coe_one]
  let μPMF : PMF (Bool × (X × Y)) :=
    PMF.ofFintype (fun ω ↦ if ω.1 then (b : ℝ≥0∞) * p' ω.2 else (a : ℝ≥0∞) * r ω.2) (by
      rw [Fintype.sum_prod_type, Fintype.sum_bool]
      simp only [↓reduceIte, Bool.false_eq_true, ← Finset.mul_sum]
      rw [hsum_one p', hsum_one r, mul_one, mul_one, hab_enn])
  let μ := μPMF.toMeasure
  let Θ : Bool × (X × Y) → Bool := Prod.fst
  let U : Bool × (X × Y) → X := Prod.fst ∘ Prod.snd
  let V : Bool × (X × Y) → Y := Prod.snd ∘ Prod.snd
  have hΘ : Measurable Θ := measurable_fst
  have hU : Measurable U := measurable_fst.comp measurable_snd
  have hV : Measurable V := measurable_snd.comp measurable_snd
  have hUV_map : μ.map (fun ω ↦ (U ω, V ω)) = (r.mix hab p').toMeasure := by
    rw [show (fun ω : Bool × (X × Y) ↦ (U ω, V ω)) = Prod.snd by ext ⟨_, _, _⟩ <;> rfl,
      PMF.toMeasure_map _ _ measurable_snd]
    congr 1; ext z; rw [PMF.map_snd_apply_fintype, Fintype.sum_bool]
    simp only [μPMF, PMF.ofFintype_apply, ↓reduceIte, Bool.false_eq_true, PMF.mix_apply]
    exact add_comm _ _
  have hab_r : (a : ℝ) = 1 - (b : ℝ) := by
    linarith [show (a : ℝ) + (b : ℝ) = 1 from by exact_mod_cast hab]
  have hH_Θ : shannonEntropyRVReal Θ μ = Real.binEntropy (b : ℝ) := by
    have hΘ_map : μ.map Θ = (PMF.ofFintype (fun θ : Bool ↦ if θ then (b : ℝ≥0∞) else (a : ℝ≥0∞))
        (by rw [Fintype.sum_bool]; exact hab_enn)).toMeasure := by
      rw [PMF.toMeasure_map _ _ hΘ]; congr 1; ext θ; rw [PMF.map_fst_apply_fintype]; cases θ
      · simp only [μPMF, PMF.ofFintype_apply, Bool.false_eq_true, ↓reduceIte, ← Finset.mul_sum,
          hsum_one r, mul_one]
      · simp only [μPMF, PMF.ofFintype_apply, ↓reduceIte, ← Finset.mul_sum, hsum_one p', mul_one]
    rw [shannonEntropyRVReal_def, hΘ_map, shannonEntropyReal_toMeasure, pmfShannonEntropyReal_def,
      Fintype.sum_bool, Real.binEntropy_eq_negMulLog_add_negMulLog_one_sub, ← hab_r]
    simp [add_comm]
  have hH_full : shannonEntropyRVReal (fun ω ↦ (U ω, (Θ ω, V ω))) μ =
      Real.binEntropy (b : ℝ) + (a : ℝ) * pmfShannonEntropyReal r +
        (b : ℝ) * pmfShannonEntropyReal p' := by
    let e : Bool × (X × Y) ≃ᵐ X × (Bool × Y) := ⟨⟨fun ⟨θ, x, y⟩ ↦ (x, θ, y),
      fun ⟨x, θ, y⟩ ↦ (θ, x, y), fun ⟨_, _, _⟩ ↦ rfl, fun ⟨_, _, _⟩ ↦ rfl⟩,
      measurable_of_finite _, measurable_of_finite _⟩
    rw [show (fun ω : Bool × (X × Y) ↦ (U ω, (Θ ω, V ω))) = e ∘ id by ext ⟨_, _, _⟩ <;> rfl,
      shannonEntropyRVReal_comp_equiv e measurable_id.aemeasurable, shannonEntropyRVReal_def,
      Measure.map_id, shannonEntropyReal_toMeasure]
    exact pmfShannonEntropyReal_bool_mix hab_r r p' μPMF
      (fun z ↦ by simp [μPMF]) (fun z ↦ by simp [μPMF])
  have hH_ΘV : shannonEntropyRVReal (fun ω ↦ (Θ ω, V ω)) μ =
      Real.binEntropy (b : ℝ) + (a : ℝ) * pmfShannonEntropyReal (r.map Prod.snd) +
        (b : ℝ) * pmfShannonEntropyReal (p'.map Prod.snd) := by
    let ψ : Bool × (X × Y) → Bool × Y := fun ω ↦ (ω.1, ω.2.2)
    rw [shannonEntropyRVReal_def, show (fun ω ↦ (Θ ω, V ω)) = ψ from rfl,
      PMF.toMeasure_map _ _ (show Measurable ψ from
        measurable_fst.prodMk (measurable_snd.comp measurable_snd)), shannonEntropyReal_toMeasure]
    have hval (θ : Bool) (y : Y) : μPMF.map ψ (θ, y) = ∑ x : X, μPMF (θ, (x, y)) := by
      rw [PMF.map_apply, tsum_fintype, Fintype.sum_prod_type, Fintype.sum_bool]
      cases θ <;> simp [ψ, Fintype.sum_prod_type]
    have hsnd (q : PMF (X × Y)) (y : Y) :
        (q.map Prod.snd y).toReal = ∑ x : X, (q (x, y)).toReal := by
      rw [PMF.map_snd_apply_fintype, ENNReal.toReal_sum fun _ _ ↦ q.apply_ne_top _]
    refine pmfShannonEntropyReal_bool_mix hab_r (r.map Prod.snd) (p'.map Prod.snd) (μPMF.map ψ)
      (fun y ↦ ?_) (fun y ↦ ?_)
    · rw [hval, ENNReal.toReal_sum fun _ _ ↦ μPMF.apply_ne_top _]
      simp only [μPMF, PMF.ofFintype_apply, ↓reduceIte, ENNReal.toReal_mul, ENNReal.coe_toReal,
        hsnd, Finset.mul_sum]
    · rw [hval, ENNReal.toReal_sum fun _ _ ↦ μPMF.apply_ne_top _]
      simp only [μPMF, PMF.ofFintype_apply, Bool.false_eq_true, ↓reduceIte, ENNReal.toReal_mul,
        ENNReal.coe_toReal, hsnd, Finset.mul_sum]
  have hcond_split (ρ : PMF (X × Y)) : condEntropyReal ρ.toMeasure =
      pmfShannonEntropyReal ρ - pmfShannonEntropyReal (ρ.map Prod.snd) := by
    have hcr := shannonEntropyReal_eq_snd_add_condEntropyReal ρ.toMeasure
    rw [Measure.snd, PMF.toMeasure_map _ _ measurable_snd, shannonEntropyReal_toMeasure,
      shannonEntropyReal_toMeasure] at hcr; linarith
  have hchain : condEntropyRVReal U (fun ω ↦ (Θ ω, V ω)) μ =
      (a : ℝ) * condEntropyReal r.toMeasure + (b : ℝ) * condEntropyReal p'.toMeasure := by
    have hprod := shannonEntropyRVReal_prod_eq_right hU.aemeasurable
      (hΘ.prodMk hV).aemeasurable (P := μ)
    rw [hH_full, hH_ΘV] at hprod; rw [hcond_split r, hcond_split p']; linarith
  have hgap := (condMutualInfoRVReal_eq_cond_sub hU.aemeasurable hΘ.aemeasurable
    hV.aemeasurable (P := μ)).symm
  have hgap_nn :=
    condMutualInfoRVReal_nonneg hU.aemeasurable hΘ.aemeasurable hV.aemeasurable (P := μ)
  have hgap_le : condMutualInfoRVReal U Θ V μ ≤ Real.binEntropy (b : ℝ) := by
    rw [condMutualInfoRVReal_comm hU.aemeasurable hΘ.aemeasurable hV.aemeasurable,
      condMutualInfoRVReal_eq_cond_sub hΘ.aemeasurable hU.aemeasurable hV.aemeasurable]
    linarith [hH_Θ, condEntropyRVReal_nonneg Θ (fun ω ↦ (U ω, V ω)) μ,
      condEntropyRVReal_le_shannonEntropyRVReal hΘ.aemeasurable hV.aemeasurable (P := μ)]
  rw [condEntropyRVReal_def, hUV_map, hchain] at hgap; exact ⟨by linarith, by linarith⟩

/-- **Conditional entropy continuity independent of conditioning alphabet size**: for joint
probability mass functions `p, q : PMF (X × Y)` on finite measurable singleton spaces,
`|condEntropyReal p.toMeasure - condEntropyReal q.toMeasure| ≤
  pmfTVDist p q * Real.log (Fintype.card X) + Real.binEntropy (pmfTVDist p q)`. -/
theorem abs_condEntropyReal_pmf_sub_le {X Y : Type*} [Fintype X] [Fintype Y]
    [MeasurableSpace X] [MeasurableSingletonClass X] [MeasurableSpace Y]
    [MeasurableSingletonClass Y] (p q : PMF (X × Y)) :
    |condEntropyReal p.toMeasure - condEntropyReal q.toMeasure| ≤
      pmfTVDist p q * Real.log (Fintype.card X) + Real.binEntropy (pmfTVDist p q) :=
  abs_sub_le_of_mix (fun r : PMF (X × Y) ↦ condEntropyReal r.toMeasure)
    (Real.log (Fintype.card X)) (fun r ↦ condEntropyReal_nonneg r.toMeasure)
    (fun r ↦ condEntropyReal_le_log_card r.toMeasure)
    (fun hab r p' ↦ condEntropyReal_mix_bounds hab r p') p q

/-- Monotone-concave version of `abs_condEntropyReal_pmf_sub_le` using
`Real.binEntropy (min (pmfTVDist p q) (1 / 2))`. -/
theorem abs_condEntropyReal_pmf_sub_le_monotone {X Y : Type*} [Fintype X] [Fintype Y]
    [MeasurableSpace X] [MeasurableSingletonClass X] [MeasurableSpace Y]
    [MeasurableSingletonClass Y] (p q : PMF (X × Y)) :
    |condEntropyReal p.toMeasure - condEntropyReal q.toMeasure| ≤
      pmfTVDist p q * Real.log (Fintype.card X) +
        Real.binEntropy (min (pmfTVDist p q) (1 / 2)) :=
  (abs_condEntropyReal_pmf_sub_le p q).trans (by gcongr; exact binEntropy_le_binEntropy_min _)

/-- Conditional entropy continuity for arbitrary probability measures `μ, ν` on `X × Y`,
independent of `|Y|`. -/
theorem abs_condEntropyReal_sub_le {X Y : Type*} [Fintype X] [Fintype Y]
    [MeasurableSpace X] [MeasurableSingletonClass X] [MeasurableSpace Y]
    [MeasurableSingletonClass Y] (μ ν : Measure (X × Y)) [IsProbabilityMeasure μ]
    [IsProbabilityMeasure ν] :
    |condEntropyReal μ - condEntropyReal ν| ≤
      (tvDist μ ν / 2) * Real.log (Fintype.card X) +
        Real.binEntropy (min (tvDist μ ν / 2) (1 / 2)) := by
  rw [← μ.toPMF_toMeasure, ← ν.toPMF_toMeasure, ← pmfTVDist_eq_tvDist_div_two]
  exact abs_condEntropyReal_pmf_sub_le_monotone μ.toPMF ν.toPMF

/-- Random-variable conditional entropy continuity in terms of the total-variation distance
between the induced joint distributions on `X × Y`. -/
theorem abs_condEntropyRVReal_sub_le {Ω₁ Ω₂ X Y : Type*} [MeasurableSpace Ω₁] [MeasurableSpace Ω₂]
    [Fintype X] [Fintype Y] [MeasurableSpace X] [MeasurableSingletonClass X]
    [MeasurableSpace Y] [MeasurableSingletonClass Y]
    (U₁ : Ω₁ → X) (V₁ : Ω₁ → Y) (P₁ : Measure Ω₁) [IsProbabilityMeasure P₁]
    (U₂ : Ω₂ → X) (V₂ : Ω₂ → Y) (P₂ : Measure Ω₂) [IsProbabilityMeasure P₂] :
    |condEntropyRVReal U₁ V₁ P₁ - condEntropyRVReal U₂ V₂ P₂| ≤
      (tvDist (P₁.map fun ω ↦ (U₁ ω, V₁ ω)) (P₂.map fun ω ↦ (U₂ ω, V₂ ω)) / 2) *
          Real.log (Fintype.card X) +
        Real.binEntropy
          (min (tvDist (P₁.map fun ω ↦ (U₁ ω, V₁ ω)) (P₂.map fun ω ↦ (U₂ ω, V₂ ω)) / 2)
            (1 / 2)) := by
  rw [condEntropyRVReal_def, condEntropyRVReal_def]; exact abs_condEntropyReal_sub_le _ _

private lemma tvDist_map_le {Ω Z : Type*} [MeasurableSpace Ω] [Finite Z] [MeasurableSpace Z]
    [MeasurableSingletonClass Z] (μ ν : Measure Ω) [IsFiniteMeasure μ] [IsFiniteMeasure ν]
    {f : Ω → Z} (hf : Measurable f) :
    tvDist (μ.map f) (ν.map f) ≤ tvDist μ ν := by
  classical
  let _ := Fintype.ofFinite Z
  refine ENNReal.toReal_mono (etvDist_ne_top μ ν) ?_
  rw [etvDist_eq_tsum_enorm_singleton, tsum_fintype, etvDist_eq_etvDist_toSignedMeasure,
    VectorMeasure.etvDist]
  let σ : SignedMeasure Ω := μ.toSignedMeasure - ν.toSignedMeasure
  have hdisj : (Set.univ : Set Z).PairwiseDisjoint fun z ↦ f ⁻¹' ({z} : Set Z) :=
    fun z₁ _ z₂ _ hne ↦ Set.disjoint_left.mpr fun ω h₁ h₂ ↦ hne (by
      simp only [Set.mem_preimage, Set.mem_singleton_iff] at h₁ h₂; exact h₁.symm.trans h₂)
  have hle (z : Z) : ‖(μ.map f).real {z} - (ν.map f).real {z}‖ₑ ≤ σ.variation (f ⁻¹' {z}) := by
    have hm := hf (measurableSet_singleton z)
    rw [← show σ (f ⁻¹' {z}) = (μ.map f).real {z} - (ν.map f).real {z} by
      simp only [σ, FunLike.coe_sub, Pi.sub_apply, Measure.toSignedMeasure_apply_measurable hm,
        Measure.real, Measure.map_apply hf (measurableSet_singleton z)]]
    exact VectorMeasure.eNorm_measure_le_variation σ (f ⁻¹' {z})
  calc ∑ z : Z, ‖(μ.map f).real {z} - (ν.map f).real {z}‖ₑ
      ≤ ∑ z : Z, σ.variation (f ⁻¹' {z}) := Finset.sum_le_sum fun z _ ↦ hle z
    _ = σ.variation (⋃ z ∈ (Finset.univ : Finset Z), f ⁻¹' {z}) :=
        (measure_biUnion_finset (hdisj.subset (by simp))
          (fun z _ ↦ hf (measurableSet_singleton z))).symm
    _ = σ.variation Set.univ := by congr 1; ext ω; simp

/-- Random-variable conditional entropy continuity under two probability measures `P₁, P₂` on the
same measurable space `Ω`, bounded by `tvDist P₁ P₂ / 2` and independent of `|Y|`. -/
theorem abs_condEntropyRVReal_sub_le_tvDist {Ω X Y : Type*} [MeasurableSpace Ω] [Fintype X]
    [Fintype Y] [MeasurableSpace X] [MeasurableSingletonClass X] [MeasurableSpace Y]
    [MeasurableSingletonClass Y] {U : Ω → X} {V : Ω → Y} {P₁ P₂ : Measure Ω}
    [IsProbabilityMeasure P₁] [IsProbabilityMeasure P₂]
    (hU : Measurable U) (hV : Measurable V) :
    |condEntropyRVReal U V P₁ - condEntropyRVReal U V P₂| ≤
      (tvDist P₁ P₂ / 2) * Real.log (Fintype.card X) +
        Real.binEntropy (min (tvDist P₁ P₂ / 2) (1 / 2)) := by
  have htv : tvDist (P₁.map fun ω ↦ (U ω, V ω)) (P₂.map fun ω ↦ (U ω, V ω)) / 2 ≤
      tvDist P₁ P₂ / 2 :=
    div_le_div_of_nonneg_right (tvDist_map_le P₁ P₂ (hU.prodMk hV)) (by norm_num)
  exact (abs_condEntropyRVReal_sub_le U V P₁ U V P₂).trans
    (monotoneOn_mul_add_binEntropy_min (Real.log_natCast_nonneg (Fintype.card X))
      (div_nonneg tvDist_nonneg (by norm_num)) (div_nonneg tvDist_nonneg (by norm_num)) htv)

/-! ### 3. Csiszár's sum identity -/

private def prefixSlice {Ω α : Type*} {n : ℕ} (X : Fin n → Ω → α) (k : ℕ) (hk : k ≤ n)
    (ω : Ω) (j : Fin k) : α := X ⟨j.val, j.isLt.trans_le hk⟩ ω

private def suffixSlice {Ω β : Type*} {n : ℕ} (S : Fin n → Ω → β) (k : ℕ) (hk : k ≤ n)
    (ω : Ω) (j : Fin (n - k)) : β := S ⟨k + j.val, by omega⟩ ω

private lemma shannonEntropyRVReal_of_equiv {Ω α β : Type*} [MeasurableSpace Ω] [Fintype α]
    [Fintype β] [MeasurableSpace α] [MeasurableSpace β] [MeasurableSingletonClass α]
    [MeasurableSingletonClass β] {U : Ω → α} {V : Ω → β} {P : Measure Ω}
    (hU : AEMeasurable U P) (e : α ≃ β) (hUV : ∀ ω, e (U ω) = V ω) :
    shannonEntropyRVReal U P = shannonEntropyRVReal V P := by
  let em : α ≃ᵐ β := ⟨e, measurable_of_finite e, measurable_of_finite e.symm⟩
  rw [← show em ∘ U = V from funext hUV, shannonEntropyRVReal_comp_equiv em hU]

private def preStepEquiv (α : Type*) (k : ℕ) : (α × (Fin k → α)) ≃ (Fin (k + 1) → α) where
  toFun p j := if hj : j.val < k then p.2 ⟨j.val, hj⟩ else p.1
  invFun f := (f ⟨k, Nat.lt_succ_self k⟩, fun j ↦ f ⟨j.val, Nat.lt_succ_of_lt j.isLt⟩)
  left_inv p := Prod.ext (by simp) (funext fun ⟨j, hj⟩ ↦ by simp [hj])
  right_inv f := funext fun ⟨j, hj⟩ ↦ by
    by_cases hjk : j < k <;> [simp [hjk];
      (dsimp only; rw [dite_eq_right hjk]; exact congrArg f (Fin.ext (by dsimp; omega)))]

private def sufStepEquiv (β : Type*) (n : ℕ) (i : Fin n) :
    (β × (Fin (n - 1 - i.val) → β)) ≃ (Fin (n - i.val) → β) where
  toFun p j := if hj : j.val = 0 then p.1 else p.2 ⟨j.val - 1, by omega⟩
  invFun f := (f ⟨0, by omega⟩, fun j ↦ f ⟨j.val + 1, by omega⟩)
  left_inv p := Prod.ext (by simp) (funext fun ⟨j, hj⟩ ↦ by simp)
  right_inv f := funext fun ⟨j, hj⟩ ↦ by
    by_cases h0 : j = 0 <;> [simp [h0];
      (dsimp only; rw [dite_eq_right h0]; exact congrArg f (Fin.ext (by dsimp; omega)))]

private def flipLeftEquiv (A B C : Type*) : (A × (B × C)) ≃ (B × (A × C)) :=
  ⟨fun x ↦ (x.2.1, (x.1, x.2.2)), fun y ↦ (y.2.1, (y.1, y.2.2)), fun _ ↦ rfl, fun _ ↦ rfl⟩

private def swapMidLeftEquiv (A B C D : Type*) : ((A × B) × (C × D)) ≃ (C × ((A × D) × B)) :=
  ⟨fun x ↦ (x.2.1, ((x.1.1, x.2.2), x.1.2)), fun y ↦ ((y.2.1.1, y.2.2), (y.1, y.2.1.2)),
    fun _ ↦ rfl, fun _ ↦ rfl⟩

private def swapMidRightEquiv (A B C D : Type*) : ((A × B) × (C × D)) ≃ (C × (A × (B × D))) :=
  ⟨fun x ↦ (x.2.1, (x.1.1, (x.1.2, x.2.2))), fun y ↦ ((y.2.1, y.2.2.1), (y.1, y.2.2.2)),
    fun _ ↦ rfl, fun _ ↦ rfl⟩

/-- **Csiszár's sum identity**: for any finite sequence length `n : ℕ`, finite measurable
singleton alphabets `α, β, γ`, and random variables `W : Ω → γ`, `X : Fin n → Ω → α`,
`S : Fin n → Ω → β` under a finite measure `P`,
$$\sum_{i=0}^{n-1} I_P(X_i; S_{i+1}^{n-1} \mid W, X_0^{i-1}) =
\sum_{i=0}^{n-1} I_P(X_0^{i-1}; S_i \mid W, S_{i+1}^{n-1}).$$ -/
theorem csiszar_sum_identity {Ω α β γ : Type*} [MeasurableSpace Ω] [Fintype α] [Fintype β]
    [Fintype γ] [MeasurableSpace α] [MeasurableSingletonClass α] [MeasurableSpace β]
    [MeasurableSingletonClass β] [MeasurableSpace γ] [MeasurableSingletonClass γ]
    {P : Measure Ω} [IsFiniteMeasure P] (n : ℕ) {W : Ω → γ} {X : Fin n → Ω → α}
    {S : Fin n → Ω → β} (hW : AEMeasurable W P) (hX : ∀ i, AEMeasurable (X i) P)
    (hS : ∀ i, AEMeasurable (S i) P) :
    ∑ i : Fin n, condMutualInfoRVReal (X i)
        (fun ω (j : Fin (n - 1 - i.val)) ↦ S ⟨i.val + 1 + j.val, by omega⟩ ω)
        (fun ω ↦ (W ω, fun j : Fin i.val ↦ X ⟨j.val, by omega⟩ ω)) P =
      ∑ i : Fin n, condMutualInfoRVReal
        (fun ω (j : Fin i.val) ↦ X ⟨j.val, by omega⟩ ω) (S i)
        (fun ω ↦ (W ω, fun j : Fin (n - 1 - i.val) ↦ S ⟨i.val + 1 + j.val, by omega⟩ ω)) P := by
  let F (k : ℕ) (hk : k ≤ n) : ℝ :=
    shannonEntropyRVReal (fun ω ↦ (W ω, (prefixSlice X k hk ω, suffixSlice S k hk ω))) P
  let GX (k : ℕ) (hk : k ≤ n) : ℝ := shannonEntropyRVReal (fun ω ↦ (W ω, prefixSlice X k hk ω)) P
  let GS (k : ℕ) (hk : k ≤ n) : ℝ := shannonEntropyRVReal (fun ω ↦ (W ω, suffixSlice S k hk ω)) P
  let M (i : Fin n) : ℝ := shannonEntropyRVReal
    (fun ω ↦ (W ω, (prefixSlice X i.val i.isLt.le ω, suffixSlice S (i.val + 1) (by omega) ω))) P
  let sufCast (i : Fin n) : (Fin (n - 1 - i.val) → β) ≃ (Fin (n - (i.val + 1)) → β) :=
    Equiv.arrowCongr (finCongr (by omega)) (Equiv.refl β)
  let suf (i : Fin n) (ω : Ω) (j : Fin (n - 1 - i.val)) : β := S ⟨i.val + 1 + j.val, by omega⟩ ω
  have hpre_k (k : ℕ) (hk : k ≤ n) : AEMeasurable (prefixSlice X k hk) P :=
    AEMeasurable.of_eval fun j ↦ hX ⟨j.val, j.isLt.trans_le hk⟩
  have hsuf_k (k : ℕ) (hk : k ≤ n) : AEMeasurable (suffixSlice S k hk) P :=
    AEMeasurable.of_eval fun j ↦ hS ⟨k + j.val, by omega⟩
  have hsuf_ae (i : Fin n) : AEMeasurable (suf i) P :=
    AEMeasurable.of_eval fun j ↦ hS ⟨i.val + 1 + j.val, by omega⟩
  have hpre_snoc (i : Fin n) (ω : Ω) :
      preStepEquiv α i.val (X i ω, prefixSlice X i.val i.isLt.le ω) =
        prefixSlice X (i.val + 1) (by omega) ω := funext fun ⟨j, hj⟩ ↦ by
    by_cases hjk : j < i.val
    · simp [preStepEquiv, prefixSlice, hjk]
    · dsimp only [preStepEquiv, Equiv.coe_fn_mk, prefixSlice]; rw [dite_eq_right hjk]
      exact congrArg (fun x ↦ X x ω) (Fin.ext (by dsimp; omega))
  have hsuf_cons (i : Fin n) (ω : Ω) :
      sufStepEquiv β n i (S i ω, suf i ω) = suffixSlice S i.val i.isLt.le ω :=
          funext fun ⟨j, hj⟩ ↦ by
    by_cases h0 : j = 0
    · dsimp only [sufStepEquiv, Equiv.coe_fn_mk, suffixSlice]; rw [dite_eq_left h0]
      exact congrArg (fun x ↦ S x ω) (Fin.ext (by dsimp; omega))
    · dsimp only [sufStepEquiv, Equiv.coe_fn_mk, suffixSlice]; rw [dite_eq_right h0]
      exact congrArg (fun x ↦ S x ω) (Fin.ext (by dsimp; omega))
  have hLHS (i : Fin n) : condMutualInfoRVReal (X i) (suf i)
      (fun ω ↦ (W ω, prefixSlice X i.val i.isLt.le ω)) P =
      GX (i.val + 1) (by omega) - GX i.val i.isLt.le + M i - F (i.val + 1) (by omega) := by
    have hcond := hW.prodMk (hpre_k i.val i.isLt.le)
    rw [condMutualInfoRVReal_eq_joint (hX i) (hsuf_ae i) hcond]
    have h1 : _ = GX (i.val + 1) (by omega) := shannonEntropyRVReal_of_equiv ((hX i).prodMk hcond)
      ((flipLeftEquiv _ _ _).trans ((Equiv.refl γ).prodCongr (preStepEquiv α i.val)))
      fun ω ↦ Prod.ext rfl (hpre_snoc i ω)
    have h2 : _ = M i := shannonEntropyRVReal_of_equiv ((hsuf_ae i).prodMk hcond)
      ((flipLeftEquiv _ _ _).trans ((Equiv.refl γ).prodCongr
        ((Equiv.prodComm _ _).trans ((Equiv.refl _).prodCongr (sufCast i))))) fun _ ↦ rfl
    have h3 : _ = F (i.val + 1) (by omega) := shannonEntropyRVReal_of_equiv
      (((hX i).prodMk (hsuf_ae i)).prodMk hcond) ((swapMidLeftEquiv _ _ _ _).trans
        ((Equiv.refl γ).prodCongr ((preStepEquiv α i.val).prodCongr (sufCast i))))
      fun ω ↦ Prod.ext rfl (Prod.ext (hpre_snoc i ω) rfl)
    rw [h1, h2, h3]; dsimp only [GX]; ring
  have hRHS (i : Fin n) : condMutualInfoRVReal (prefixSlice X i.val i.isLt.le) (S i)
      (fun ω ↦ (W ω, suf i ω)) P =
      GS i.val i.isLt.le - GS (i.val + 1) (by omega) + M i - F i.val i.isLt.le := by
    have hcond := hW.prodMk (hsuf_ae i)
    rw [condMutualInfoRVReal_eq_joint (hpre_k i.val i.isLt.le) (hS i) hcond]
    have h1 : _ = M i := shannonEntropyRVReal_of_equiv ((hpre_k i.val i.isLt.le).prodMk hcond)
      ((flipLeftEquiv _ _ _).trans ((Equiv.refl γ).prodCongr
        ((Equiv.refl _).prodCongr (sufCast i)))) fun _ ↦ rfl
    have h2 : _ = GS i.val i.isLt.le := shannonEntropyRVReal_of_equiv ((hS i).prodMk hcond)
      ((flipLeftEquiv _ _ _).trans ((Equiv.refl γ).prodCongr (sufStepEquiv β n i)))
      fun ω ↦ Prod.ext rfl (hsuf_cons i ω)
    have h3 : _ = F i.val i.isLt.le := shannonEntropyRVReal_of_equiv
      (((hpre_k i.val i.isLt.le).prodMk (hS i)).prodMk hcond) ((swapMidRightEquiv _ _ _ _).trans
        ((Equiv.refl γ).prodCongr ((Equiv.refl _).prodCongr (sufStepEquiv β n i))))
      fun ω ↦ Prod.ext rfl (Prod.ext rfl (hsuf_cons i ω))
    have h4 : _ = GS (i.val + 1) (by omega) := shannonEntropyRVReal_of_equiv hcond
      ((Equiv.refl γ).prodCongr (sufCast i)) fun _ ↦ rfl
    rw [h1, h2, h3, h4]; dsimp only [GS]; ring
  change ∑ i : Fin n, condMutualInfoRVReal (X i) (suf i)
      (fun ω ↦ (W ω, prefixSlice X i.val i.isLt.le ω)) P =
    ∑ i : Fin n, condMutualInfoRVReal (prefixSlice X i.val i.isLt.le) (S i) (fun ω ↦
        (W ω, suf i ω)) P
  simp_rw [hLHS, hRHS]
  have htel (f : ∀ k : ℕ, k ≤ n → ℝ) :
      (∑ i : Fin n, (f (i.val + 1) (by omega) - f i.val i.isLt.le)) =
        f n le_rfl - f 0 (Nat.zero_le n) := by
    let g (k : ℕ) : ℝ := if hk : k ≤ n then f k hk else 0
    have hc (i : Fin n) : f (i.val + 1) (by omega) - f i.val i.isLt.le =
        g (i.val + 1) - g i.val := by
      simp [g, i.isLt.le, show i.val + 1 ≤ n by omega]
    simp_rw [hc, Fin.sum_univ_eq_sum_range (fun k ↦ g (k + 1) - g k) n,
      Finset.sum_range_sub g n]; simp [g]
  have hGX_tel := htel GX; have hGS_tel := htel GS; have hF_tel := htel F
  let _ : Unique (Fin (n - n) → β) := by rw [Nat.sub_self]; infer_instance
  have hGX0 : GX 0 (Nat.zero_le n) = shannonEntropyRVReal W P := shannonEntropyRVReal_of_equiv
    (hW.prodMk (hpre_k 0 _)) (Equiv.prodUnique γ (Fin 0 → α)) fun _ ↦ rfl
  have hGSn : GS n le_rfl = shannonEntropyRVReal W P := shannonEntropyRVReal_of_equiv
    (hW.prodMk (hsuf_k n _)) (Equiv.prodUnique γ (Fin (n - n) → β)) fun _ ↦ rfl
  have hFn : F n le_rfl = GX n le_rfl := shannonEntropyRVReal_of_equiv
    (hW.prodMk ((hpre_k n _).prodMk (hsuf_k n _)))
    ((Equiv.refl γ).prodCongr (Equiv.prodUnique (Fin n → α) (Fin (n - n) → β))) fun _ ↦ rfl
  have hF0 : F 0 (Nat.zero_le n) = GS 0 (Nat.zero_le n) := shannonEntropyRVReal_of_equiv
    (hW.prodMk ((hpre_k 0 _).prodMk (hsuf_k 0 _)))
    ((Equiv.refl γ).prodCongr (Equiv.uniqueProd (Fin (n - 0) → β) (Fin 0 → α))) fun _ ↦ rfl
  simp only [Finset.sum_sub_distrib, Finset.sum_add_distrib] at hGX_tel hGS_tel hF_tel ⊢; linarith

/-! ### 4. Carathéodory / Fenchel–Eggleston support reduction -/

private lemma sum_fin_ite_lt {M : Type*} [AddCommMonoid M] {m N : ℕ} (hm : m ≤ N)
    (f : Fin m → M) :
    (∑ r : Fin N, if hr : r.val < m then f ⟨r.val, hr⟩ else 0) = ∑ i : Fin m, f i := by
  let e : Fin m ↪ Fin N := ⟨Fin.castLE hm, Fin.castLE_injective hm⟩
  rw [← Finset.sum_subset (Finset.subset_univ (Finset.univ.map e)) fun r _ hr ↦
    dite_eq_right fun hlt ↦ hr (Finset.mem_map.mpr ⟨⟨r.val, hlt⟩, Finset.mem_univ _, Fin.ext rfl⟩),
    Finset.sum_map]
  exact Finset.sum_congr rfl fun i _ ↦ by
    have hi : (e i).val < m := i.isLt; rw [dite_eq_left hi]; exact congrArg f (Fin.ext rfl)

/-- **Carathéodory / Fenchel–Eggleston support reduction (channel-composition form)**:
given finite alphabets `U, A` with `Nonempty A`, an input distribution `pU : PMF U`, a channel
`W : DiscreteChannel U A`, and `k` real functionals `F : PMF A → (Fin k → ℝ)`, there exist an
input distribution `qU` on `Fin (Fintype.card A + k)` and an index map
`g : Fin (Fintype.card A + k) → U` preserving both the output distribution `channelOutputPMF`
and the expected values of all `k` functionals. -/
theorem exists_pmf_supportReduction_comp {U A : Type*} [Fintype U] [Fintype A] [Nonempty A]
    (pU : PMF U) (W : DiscreteChannel U A) {k : ℕ} (F : PMF A → (Fin k → ℝ)) :
    ∃ (qU : PMF (Fin (Fintype.card A + k))) (g : Fin (Fintype.card A + k) → U),
      channelOutputPMF qU (W ∘ g) = channelOutputPMF pU W ∧
        ∀ j : Fin k, ∑ u, (qU u).toReal * F (W (g u)) j = ∑ u, (pU u).toReal * F (W u) j := by
  classical
  let a₀ : A := Classical.arbitrary A
  let A' := {a : A // a ≠ a₀}
  let E := A' ⊕ Fin k → ℝ
  let Φ : PMF A → E := fun q ↦ Sum.elim (fun a : A' ↦ (q a.val).toReal) (F q)
  let S : Set E := Set.range fun u : U ↦ Φ (W u)
  let z : E := ∑ u : U, (pU u).toReal • Φ (W u)
  have hz_mem : z ∈ convexHull ℝ S := by
    have hcm : (Finset.univ : Finset U).centerMass (fun u ↦ (pU u).toReal) (fun u ↦ Φ (W u)) ∈
        convexHull ℝ S := Finset.centerMass_mem_convexHull Finset.univ
      (fun _ _ ↦ ENNReal.toReal_nonneg) (by simp [pU.sum_toReal_eq_one]) fun u _ ↦ ⟨u, rfl⟩
    rwa [Finset.centerMass_eq_of_sum_1 _ _ pU.sum_toReal_eq_one] at hcm
  obtain ⟨ι, hFin, y, w, hy_sub, hy_aff, hw_pos, hw_sum, hw_eq⟩ :=
    eq_pos_convex_span_of_mem_convexHull hz_mem
  let _ : Fintype ι := hFin
  have hcard_le : Fintype.card ι ≤ Fintype.card A + k := by
    have h1 := hy_aff.card_le_finrank_succ.trans
      (Nat.succ_le_succ (Submodule.finrank_le (vectorSpan ℝ (Set.range y))))
    rw [Module.finrank_fintype_fun_eq_card, Fintype.card_sum, Fintype.card_fin] at h1
    have : Fintype.card A' = Fintype.card A - 1 := by simp [A']
    have : 0 < Fintype.card A := Fintype.card_pos; omega
  let m := Fintype.card ι
  let eι : Fin m ≃ ι := (Fintype.equivFin ι).symm
  obtain ⟨u₀, _⟩ := pU.support_nonempty
  let g : Fin (Fintype.card A + k) → U := fun r ↦
    if hr : r.val < m then (hy_sub ⟨eι ⟨r.val, hr⟩, rfl⟩).choose else u₀
  let q_fun (r : Fin (Fintype.card A + k)) : ℝ := if hr : r.val < m then w (eι ⟨r.val, hr⟩) else 0
  have hq_nn (r) : 0 ≤ q_fun r := by
    dsimp only [q_fun]; split_ifs with hr <;> [exact (hw_pos _).le; exact le_rfl]
  let qU : PMF (Fin (Fintype.card A + k)) := PMF.ofFintype (fun r ↦ ENNReal.ofReal (q_fun r)) (by
    rw [← ENNReal.ofReal_sum_of_nonneg (s := Finset.univ) fun r _ ↦ hq_nn r,
      (sum_fin_ite_lt hcard_le fun i ↦ w (eι i)).trans ((eι.sum_comp w).trans hw_sum),
      ENNReal.ofReal_one])
  have hE_eq : ∑ r : Fin (Fintype.card A + k), (qU r).toReal • Φ (W (g r)) = z := by
    have hterm (r : Fin (Fintype.card A + k)) : (qU r).toReal • Φ (W (g r)) =
        if hr : r.val < m then w (eι ⟨r.val, hr⟩) • y (eι ⟨r.val, hr⟩) else 0 := by
      rw [PMF.ofFintype_apply, ENNReal.toReal_ofReal (hq_nn r)]; dsimp only [q_fun]
      by_cases hr : r.val < m
      · rw [dite_eq_left hr, dite_eq_left hr]; congr 1
        dsimp only [g]; rw [dite_eq_left hr]; exact (hy_sub ⟨eι ⟨r.val, hr⟩, rfl⟩).choose_spec
      · rw [dite_eq_right hr, dite_eq_right hr, zero_smul]
    rw [Finset.sum_congr rfl fun r _ ↦ hterm r,
      sum_fin_ite_lt hcard_le (fun i ↦ w (eι i) • y (eι i)),
      eι.sum_comp (fun j ↦ w j • y j), hw_eq]
  refine ⟨qU, g, ?_, fun j ↦ by
    simpa [E, z, Φ, Finset.sum_apply, Pi.smul_apply, smul_eq_mul] using
      congrFun hE_eq (Sum.inr j)⟩
  have hother (a' : A) (ha' : a' ≠ a₀) :
      (channelOutputPMF qU (W ∘ g) a').toReal = (channelOutputPMF pU W a').toReal := by
    have hcoord := congrFun hE_eq (Sum.inl ⟨a', ha'⟩)
    dsimp only [E, z, Φ] at hcoord
    simp only [Finset.sum_apply, Pi.smul_apply, smul_eq_mul, Sum.elim_inl] at hcoord
    simpa [toReal_channelOutputPMF_apply] using hcoord
  refine PMF.ext fun a ↦ (ENNReal.toReal_eq_toReal_iff'
    ((channelOutputPMF qU (W ∘ g)).apply_ne_top a)
    ((channelOutputPMF pU W).apply_ne_top a)).1 ?_
  by_cases ha : a = a₀
  · subst ha
    have h1 := (channelOutputPMF qU (W ∘ g)).sum_toReal_eq_one
    have h2 := (channelOutputPMF pU W).sum_toReal_eq_one
    rw [← Finset.add_sum_erase Finset.univ _ (Finset.mem_univ a₀)] at h1 h2
    linarith [Finset.sum_congr rfl fun a' (ha' : a' ∈ Finset.univ.erase a₀) ↦
      hother a' (Finset.ne_of_mem_erase ha')]
  · exact hother a ha

/-- **Carathéodory / Fenchel–Eggleston support reduction**: given finite `U, A` with
`Nonempty A`, `pU : PMF U`, `W : DiscreteChannel U A`, and `F : PMF A → (Fin k → ℝ)`, there
exist `qU : PMF (Fin (Fintype.card A + k))` and `V : DiscreteChannel (Fin (Fintype.card A + k)) A`
preserving `channelOutputPMF` and all `k` functional expectations. -/
theorem exists_pmf_supportReduction {U A : Type*} [Fintype U] [Fintype A] [Nonempty A]
    (pU : PMF U) (W : DiscreteChannel U A) {k : ℕ} (F : PMF A → (Fin k → ℝ)) :
    ∃ (qU : PMF (Fin (Fintype.card A + k))) (V : DiscreteChannel (Fin (Fintype.card A + k)) A),
      channelOutputPMF qU V = channelOutputPMF pU W ∧
        ∀ j : Fin k, ∑ u, (qU u).toReal * F (V u) j = ∑ u, (pU u).toReal * F (W u) j :=
  let ⟨qU, g, h⟩ := exists_pmf_supportReduction_comp pU W F; ⟨qU, W ∘ g, h⟩

/-- Joint-PMF variant of Carathéodory / Fenchel–Eggleston support reduction for `p : PMF (U × A)`.
-/
theorem exists_pmf_supportReduction_prod {U A : Type*} [Fintype U] [Fintype A] [Nonempty A]
    (p : PMF (U × A)) {k : ℕ} (F : PMF A → (Fin k → ℝ)) :
    ∃ (qU : PMF (Fin (Fintype.card A + k))) (V : DiscreteChannel (Fin (Fintype.card A + k)) A),
      channelOutputPMF qU V = p.map Prod.snd ∧
        ∀ j : Fin k, ∑ u, (qU u).toReal * F (V u) j =
          ∑ u : U, if hu : p.map Prod.fst u ≠ 0 then
            (p.map Prod.fst u).toReal * F ((p.fiberCond Prod.fst u hu).map Prod.snd) j
          else 0 := by
  classical
  let pU : PMF U := p.map Prod.fst
  let W : DiscreteChannel U A := fun u ↦ if hu : pU u ≠ 0
    then (p.fiberCond Prod.fst u hu).map Prod.snd else PMF.pure (Classical.arbitrary A)
  have hout : channelOutputPMF pU W = p.map Prod.snd := by
    ext a; rw [channelOutputPMF_apply_fintype, PMF.map_snd_apply_fintype]
    refine Finset.sum_congr rfl fun u _ ↦ ?_
    dsimp only [W]; split_ifs with hu
    · have hmap : (p.fiberCond Prod.fst u hu).map Prod.snd a = p (u, a) * (pU u)⁻¹ := by
        rw [PMF.map_snd_apply_fintype, Finset.sum_eq_single u]
        · simp [PMF.fiberCond_apply, pU]
        · intro _ _ hu'; simp [PMF.fiberCond_apply, hu']
        · intro hu'; exact absurd (Finset.mem_univ u) hu'
      rw [hmap, mul_comm (p (u, a)), ← mul_assoc, ENNReal.mul_inv_cancel hu (pU.apply_ne_top u),
        one_mul]
    · have hpU0 : pU u = 0 := not_not.mp hu
      have hp0 : p (u, a) = 0 := le_antisymm ((Finset.single_le_sum (fun _ _ ↦ zero_le)
        (Finset.mem_univ a)).trans_eq ((PMF.map_fst_apply_fintype p u).symm.trans hpU0)) zero_le
      simp [hpU0, hp0]
  obtain ⟨qU, V, hV_out, hV_fun⟩ := exists_pmf_supportReduction pU W F
  refine ⟨qU, V, hV_out.trans hout, fun j ↦ (hV_fun j).trans (Finset.sum_congr rfl fun u _ ↦ ?_)⟩
  dsimp only [W]; split_ifs with hu <;> [rfl; simp [pU, not_not.mp hu]]

/-! ### 5. Non-vacuity and sharpness witnesses -/

/-- Non-vacuity witness for Shannon entropy TV-continuity on `Bool` at `d_TV = 1/4`:
both the TV distance and the entropy gap are strictly positive, and the bound holds with room
to spare. -/
theorem exists_pmf_bool_tvDist_entropy_continuity :
    ∃ p q : PMF Bool, 0 < pmfTVDist p q ∧ pmfTVDist p q < 1 / 2 ∧
      0 < |pmfShannonEntropyReal p - pmfShannonEntropyReal q| ∧
      |pmfShannonEntropyReal p - pmfShannonEntropyReal q| ≤
        pmfTVDist p q * Real.log (Fintype.card Bool) + Real.binEntropy (pmfTVDist p q) := by
  let p : PMF Bool := PMF.pure false
  let q : PMF Bool := PMF.ofFintype (fun b : Bool ↦ ENNReal.ofReal (if b then 1 / 4 else 3 / 4))
    (by rw [← ENNReal.ofReal_sum_of_nonneg (s := Finset.univ) fun b _ ↦ by
      cases b <;> norm_num, Fintype.sum_bool]; norm_num)
  have htv : pmfTVDist p q = 1 / 4 := by
    rw [pmfTVDist_eq_pmfL1Dist_div_two, pmfL1Dist_def, Fintype.sum_bool]; simp [p, q]; norm_num
  have hHq : pmfShannonEntropyReal q = Real.binEntropy (1 / 4 : ℝ) := by
    rw [pmfShannonEntropyReal_def, Fintype.sum_bool,
      Real.binEntropy_eq_negMulLog_add_negMulLog_one_sub]; simp [q]; norm_num
  exact ⟨p, q, by rw [htv]; norm_num, by rw [htv]; norm_num, by
    rw [pmfShannonEntropyReal_pure, hHq, zero_sub, abs_neg, abs_pos]
    exact (Real.binEntropy_pos (by norm_num) (by norm_num)).ne',
    abs_pmfShannonEntropyReal_sub_le_tvDist p q⟩

/-- Non-vacuity witness for conditional entropy continuity on `Bool × Bool`: two joint PMFs
with `0 < pmfTVDist p q < 1 / 2` and strictly positive conditional-entropy difference satisfy
the `|Y|`-independent continuity bound. -/
theorem exists_pmf_bool_condEntropyReal_continuity :
    ∃ p q : PMF (Bool × Bool), 0 < pmfTVDist p q ∧ pmfTVDist p q < 1 / 2 ∧
      0 < |condEntropyReal p.toMeasure - condEntropyReal q.toMeasure| ∧
      |condEntropyReal p.toMeasure - condEntropyReal q.toMeasure| ≤
        pmfTVDist p q * Real.log (Fintype.card Bool) +
          Real.binEntropy (min (pmfTVDist p q) (1 / 2)) := by
  let p : PMF (Bool × Bool) := PMF.pure (false, false)
  let q : PMF (Bool × Bool) := PMF.ofFintype (fun z : Bool × Bool ↦ ENNReal.ofReal
      (if z = (false, false) then 3 / 4 else if z = (true, false) then 1 / 4 else 0)) (by
    rw [← ENNReal.ofReal_sum_of_nonneg (s := Finset.univ) fun z _ ↦ by split_ifs <;> norm_num,
      Fintype.sum_prod_type, Fintype.sum_bool, Fintype.sum_bool]; norm_num)
  have htv : pmfTVDist p q = 1 / 4 := by
    rw [pmfTVDist_eq_pmfL1Dist_div_two, pmfL1Dist_def, Fintype.sum_prod_type, Fintype.sum_bool,
      Fintype.sum_bool]
    simp [p, q]; norm_num
  have hsnd : q.toMeasure.snd = (PMF.pure false).toMeasure := by
    rw [Measure.snd, PMF.toMeasure_map _ _ measurable_snd]; congr 1; ext y
    rw [PMF.map_snd_apply_fintype, Fintype.sum_bool]; cases y
    · simp only [PMF.ofFintype_apply, Prod.mk.injEq, Bool.true_eq_false, and_true, ↓reduceIte,
        PMF.pure_apply, q]
      rw [← ENNReal.ofReal_add (by norm_num) (by norm_num)]; norm_num
    · simp [q]
  have hCq : condEntropyReal q.toMeasure = Real.binEntropy (1 / 4 : ℝ) := by
    have hcr := shannonEntropyReal_eq_snd_add_condEntropyReal q.toMeasure
    simp only [hsnd, shannonEntropyReal_toMeasure, pmfShannonEntropyReal_pure, zero_add] at hcr
    rw [← hcr, pmfShannonEntropyReal_def, Fintype.sum_prod_type, Fintype.sum_bool,
      Fintype.sum_bool, Real.binEntropy_eq_negMulLog_add_negMulLog_one_sub]
    simp [q]; norm_num [add_comm]
  exact ⟨p, q, by rw [htv]; norm_num, by rw [htv]; norm_num, by
    rw [PMF.toMeasure_pure, condEntropyReal_dirac, hCq, zero_sub, abs_neg, abs_pos]
    exact (Real.binEntropy_pos (by norm_num) (by norm_num)).ne',
    abs_condEntropyReal_pmf_sub_le_monotone p q⟩

/-- Non-vacuity witness for Csiszár's sum identity at `n = 3` on uniform random bits `(a, b)`:
with `X = ![a, a, b]` and `S = ![b, a, a ^^ b]` and constant `W`, both sides of
`csiszar_sum_identity` equal `Real.log 2 > 0`. -/
theorem exists_fin_three_csiszar_sum_identity_pos :
    ∃ (P : Measure (Bool × Bool)) (W : Bool × Bool → Bool) (X S : Fin 3 → Bool × Bool → Bool),
      IsProbabilityMeasure P ∧ Measurable W ∧ (∀ i, Measurable (X i)) ∧
        (∀ i, Measurable (S i)) ∧
        0 < ∑ i : Fin 3, condMutualInfoRVReal (X i)
          (fun ω (j : Fin (3 - 1 - i.val)) ↦ S ⟨i.val + 1 + j.val, by omega⟩ ω)
          (fun ω ↦ (W ω, fun j : Fin i.val ↦ X ⟨j.val, by omega⟩ ω)) P ∧
        ∑ i : Fin 3, condMutualInfoRVReal (X i)
            (fun ω (j : Fin (3 - 1 - i.val)) ↦ S ⟨i.val + 1 + j.val, by omega⟩ ω)
            (fun ω ↦ (W ω, fun j : Fin i.val ↦ X ⟨j.val, by omega⟩ ω)) P =
          ∑ i : Fin 3, condMutualInfoRVReal
            (fun ω (j : Fin i.val) ↦ X ⟨j.val, by omega⟩ ω) (S i)
            (fun ω ↦ (W ω, fun j : Fin (3 - 1 - i.val) ↦ S ⟨i.val + 1 + j.val, by omega⟩ ω)) P := by
  let P := (PMF.uniformFintype Bool).toMeasure.prod (PMF.uniformFintype Bool).toMeasure
  let W : Bool × Bool → Bool := fun _ ↦ false
  let X : Fin 3 → Bool × Bool → Bool := ![Prod.fst, Prod.fst, Prod.snd]
  let S : Fin 3 → Bool × Bool → Bool := ![Prod.snd, Prod.fst, fun z ↦ xor z.1 z.2]
  have hX (i : Fin 3) : Measurable (X i) := measurable_of_finite _
  have hS (i : Fin 3) : Measurable (S i) := measurable_of_finite _
  let suf0 : Bool × Bool → (Fin (3 - 1 - 0) → Bool) := fun ω j ↦ S ⟨0 + 1 + j.val, by omega⟩ ω
  let cond0 : Bool × Bool → (Bool × (Fin 0 → Bool)) := fun ω ↦ (W ω, fun j ↦ X ⟨j.val, by omega⟩ ω)
  have hconst : condEntropyRVReal (X 0) cond0 P = shannonEntropyRVReal (X 0) P := by
    rw [show cond0 = fun _ ↦ (false, fun j ↦ Fin.elim0 j) from
      funext fun _ ↦ Prod.ext rfl (funext fun j ↦ Fin.elim0 j)]
    exact condEntropyRVReal_const_right _ (hX 0).aemeasurable
  have hdet : condEntropyRVReal (X 0) (fun ω ↦ (suf0 ω, cond0 ω)) P = 0 := by
    rw [show X 0 = (fun z : (Fin 2 → Bool) × (Bool × (Fin 0 → Bool)) ↦ z.1 0) ∘
        (fun ω ↦ (suf0 ω, cond0 ω)) from by funext ⟨_, _⟩; rfl]
    exact condEntropyRVReal_comp_self (measurable_of_finite _)
      ((measurable_of_finite suf0).prodMk (measurable_of_finite cond0)).aemeasurable
  have hHX0 : shannonEntropyRVReal (X 0) P = Real.log 2 := by
    rw [shannonEntropyRVReal_def, show P.map (X 0) = (PMF.uniformFintype Bool).toMeasure from by
        change P.map Prod.fst = _; rw [Measure.map_fst_prod, measure_univ, one_smul],
      shannonEntropyReal_toMeasure, (pmfShannonEntropyReal_eq_log_card_iff _).2 rfl,
      Fintype.card_bool, Nat.cast_ofNat]
  have hterm0 : 0 < condMutualInfoRVReal (X 0) suf0 cond0 P := by
    rw [condMutualInfoRVReal_eq_cond_sub (hX 0).aemeasurable
      (measurable_of_finite suf0).aemeasurable (measurable_of_finite cond0).aemeasurable,
      hconst, hdet, hHX0, sub_zero]
    exact Real.log_pos (by norm_num)
  have hnonneg (i : Fin 3) : 0 ≤ condMutualInfoRVReal (X i)
      (fun ω (j : Fin (3 - 1 - i.val)) ↦ S ⟨i.val + 1 + j.val, by omega⟩ ω)
      (fun ω ↦ (W ω, fun j : Fin i.val ↦ X ⟨j.val, by omega⟩ ω)) P :=
    condMutualInfoRVReal_nonneg (hX i).aemeasurable
      (measurable_of_finite _).aemeasurable (measurable_of_finite _).aemeasurable
  exact ⟨P, W, X, S, inferInstance, measurable_const, hX, hS,
    hterm0.trans_le (Finset.single_le_sum (fun i _ ↦ hnonneg i) (Finset.mem_univ (0 : Fin 3))),
    csiszar_sum_identity 3 measurable_const.aemeasurable (fun i ↦ (hX i).aemeasurable)
      (fun i ↦ (hS i).aemeasurable)⟩

/-- Non-vacuity witness for Carathéodory support reduction: a channel from `Fin 4` to `Bool`
with uniform input and 1 entropy functional reduces to `Fin 3` (`Fintype.card Bool + 1 = 3 < 4`)
while preserving the output distribution and strictly positive expected entropy. -/
theorem exists_fin_four_pmf_supportReduction :
    ∃ (pU : PMF (Fin 4)) (W : DiscreteChannel (Fin 4) Bool) (F : PMF Bool → (Fin 1 → ℝ))
      (qU : PMF (Fin (Fintype.card Bool + 1))) (V : DiscreteChannel (Fin (Fintype.card Bool + 1))
        Bool),
      channelOutputPMF qU V = channelOutputPMF pU W ∧
        0 < ∑ u, (qU u).toReal * F (V u) 0 ∧
        ∑ u, (qU u).toReal * F (V u) 0 = ∑ u, (pU u).toReal * F (W u) 0 := by
  let pU : PMF (Fin 4) := PMF.uniformFintype (Fin 4)
  let W : DiscreteChannel (Fin 4) Bool :=
    fun u ↦ if u = 0 then PMF.uniformFintype Bool else PMF.pure (decide (u.val % 2 = 0))
  let F : PMF Bool → (Fin 1 → ℝ) := fun q _ ↦ pmfShannonEntropyReal q
  obtain ⟨qU, V, h1, h2⟩ := exists_pmf_supportReduction pU W F
  have h0 : 0 < (pU 0).toReal * F (W 0) 0 := by
    simp only [Fin.isValue, PMF.uniformFintype_apply, Fintype.card_fin, Nat.cast_ofNat,
      ENNReal.toReal_inv, ENNReal.toReal_ofNat, ↓reduceIte,
      (pmfShannonEntropyReal_eq_log_card_iff (PMF.uniformFintype Bool)).2 rfl,
      Fintype.card_bool, inv_pos, Nat.ofNat_pos, mul_pos_iff_of_pos_left, pU, F, W]
    exact Real.log_pos (by norm_num)
  exact ⟨pU, W, F, qU, V, h1, by rw [h2 0]; exact h0.trans_le (Finset.single_le_sum
    (fun u _ ↦ mul_nonneg ENNReal.toReal_nonneg (pmfShannonEntropyReal_nonneg (W u)))
    (Finset.mem_univ 0)), h2 0⟩

end InformationTheory

end
