module

public import PaperLib.Probability.ExtremeValue.RecordPointProcess.PoissonRecords

import Mathlib.MeasureTheory.Function.Floor
import TauCeti.Probability.Distributions.Poisson.Basic
import TauCeti.Probability.PointProcess.Poisson.Construction
import TauCeti.Probability.PointProcess.Poisson.Finite
import TauCeti.Probability.PointProcess.Poisson.Independence
import TauCeti.Probability.PointProcess.Poisson.Laplace
import TauCeti.Probability.PointProcess.Poisson.LaplaceCharacterization
import TauCeti.Probability.PointProcess.Poisson.Sampling.Counts

/-!
# Pathwise Strip Localization and Finite-Box Record PGF

This module establishes the pathwise strip-localization identities for `recordValueMeasure` and
`firstExceedTime` together with the finite-box Poisson record-count probability generating
functions (`lintegral_finiteBox_record_pgf_zero` and `lintegral_finiteBox_record_pgf_gt`) used by
`StripTransform` in Resnick's (§4.1–4.4) canonical record-value Poisson theorem.

## Main declarations

- `ProbabilityTheory.recordValueMeasure_Ioc_eq_of_firstExceedTime`,
  `ProbabilityTheory.recordValueMeasure_restrict_Ioi_eq`,
  `ProbabilityTheory.firstExceedTime_eq_min`,
  `ProbabilityTheory.firstExceedTime_strip_gt_iff`: pathwise strip localization of
  `recordValueMeasure` and `firstExceedTime`.
- `ProbabilityTheory.prod_one_add_div_eq_multichoose`: finite product identity expressing the
  Rényi record-count PGF as `Ring.multichoose u k`.
- `ProbabilityTheory.lintegral_finiteBox_record_pgf_zero`,
  `ProbabilityTheory.lintegral_finiteBox_record_pgf_gt`: finite-box Poisson record-count PGF
  formulas with and without an initial void sub-box `(0, x) × (a, b]`.

## References

* Boyuan Zhao, *On record behaviours of returns for interval maps*, arXiv:2610.39928 (2026)
  (source licensed under CC BY 4.0).
-/

public section

noncomputable section

open Filter Function MeasureTheory ProbabilityTheory Set Topology
open TauCeti.Probability
open scoped ENNReal NNReal Nat

namespace ProbabilityTheory

/-! ### Pathwise strip localization and finite-box record PGF -/

section FiniteBoxPGF

/-- The Rényi record-count probability generating product equals `Ring.multichoose u k`. -/
lemma prod_one_add_div_eq_multichoose (u : ℝ) (k : ℕ) :
    ∏ j ∈ Finset.range k, (1 + (u - 1) / ((j : ℝ) + 1)) = Ring.multichoose u k := by
  induction k with
  | zero => simp
  | succ k ih =>
    rw [Finset.prod_range_succ, ih]
    have h1 : ((k + 1)! : ℝ) * Ring.multichoose u (k + 1) =
        ((k + 1 : ℕ) : ℝ) * ((k ! : ℝ) * Ring.multichoose u k) * (1 + (u - 1) / ((k : ℝ) + 1)) := by
      have hfac := Ring.factorial_nsmul_multichoose_eq_ascPochhammer u (k + 1)
      have hfac_k := Ring.factorial_nsmul_multichoose_eq_ascPochhammer u k
      rw [nsmul_eq_mul, Polynomial.ascPochhammer_smeval_eq_eval] at hfac hfac_k
      rw [hfac, ascPochhammer_succ_eval, hfac_k]
      have hkpos : (k : ℝ) + 1 ≠ 0 := by positivity
      push_cast
      field_simp [hkpos]
      ring
    have hfac_eq : ((k + 1)! : ℝ) = ((k + 1 : ℕ) : ℝ) * (k ! : ℝ) := by
      rw [Nat.factorial_succ]; push_cast; rfl
    rw [hfac_eq] at h1
    have hmul_ne : ((k + 1 : ℕ) : ℝ) * (k ! : ℝ) ≠ 0 := by positivity
    nlinarith [mul_left_cancel₀ hmul_ne (by linarith :
      ((k + 1 : ℕ) : ℝ) * (k ! : ℝ) * Ring.multichoose u (k + 1) =
        ((k + 1 : ℕ) : ℝ) * (k ! : ℝ) *
          (Ring.multichoose u k * (1 + (u - 1) / ((k : ℝ) + 1))))]

private lemma recordValueMeasure_finset_sum_dirac_of_injective {k : ℕ}
    {t : Fin k → Set.Ioi (0 : ℝ)} (ht : Function.Injective t) (z : Fin k → ℝ) :
    let ξ : Measure (Set.Ioi (0 : ℝ) × ℝ) := ∑ i : Fin k, Measure.dirac (t i, z i)
    recordValueMeasure ξ univ =
      ∑ j : Fin k, (recordIndicator (fun m ↦ if hm : m < k then z (Tuple.sort t ⟨m, hm⟩) else 0)
        j.val : ℝ≥0∞) := by
  classical
  intro ξ
  let σ : Equiv.Perm (Fin k) := Tuple.sort t
  have hst : StrictMono (t ∘ σ) :=
    (Tuple.monotone_sort t).strictMono_of_injective (ht.comp σ.injective)
  let Z : ℕ → ℝ := fun m ↦ if hm : m < k then z (σ ⟨m, hm⟩) else 0
  have hξ_eq : ξ = ∑ j : Fin k, Measure.dirac (t (σ j), z (σ j)) := by
    change (∑ i : Fin k, Measure.dirac (t i, z i)) = _
    exact (Equiv.sum_comp σ fun i ↦ Measure.dirac (t i, z i)).symm
  have hsum_apply (s : Set (Set.Ioi (0 : ℝ) × ℝ)) :
      (∑ j : Fin k, Measure.dirac (t (σ j), z (σ j))) s =
        ∑ j : Fin k, Measure.dirac (t (σ j), z (σ j)) s := by
    induction (Finset.univ : Finset (Fin k)) using Finset.cons_induction with
    | empty => simp
    | cons a S ha ih => simp
  have hrec_iff (j : Fin k) :
      ξ (blockingQuadrant (t (σ j), z (σ j))) = 0 ↔ IsStrictRecord Z j.val := by
    rw [hξ_eq, hsum_apply, Finset.sum_eq_zero_iff, isStrictRecord_def]
    constructor
    · intro h m hm
      have hmk : m < k := lt_trans hm j.isLt
      have h0 := h ⟨m, hmk⟩ (Finset.mem_univ _)
      rw [Measure.dirac_apply' _ (measurableSet_blockingQuadrant _)] at h0
      have hnot : (t (σ ⟨m, hmk⟩), z (σ ⟨m, hmk⟩)) ∉ blockingQuadrant (t (σ j), z (σ j)) := by
        intro hmem; simp [hmem] at h0
      simp only [Z, hmk, j.isLt, ↓reduceDIte]
      by_contra hnotlt
      exact hnot ((mem_blockingQuadrant (p := (t (σ j), z (σ j)))
        (q := (t (σ ⟨m, hmk⟩), z (σ ⟨m, hmk⟩)))).mpr
        ⟨hst (show (⟨m, hmk⟩ : Fin k) < j from hm), le_of_not_gt hnotlt⟩)
    · intro h m _
      rw [Measure.dirac_apply' _ (measurableSet_blockingQuadrant _)]
      have hnot : (t (σ m), z (σ m)) ∉ blockingQuadrant (t (σ j), z (σ j)) := by
        intro hmem
        obtain ⟨hlt_t, hle_z⟩ := (mem_blockingQuadrant (p := (t (σ j), z (σ j)))
          (q := (t (σ m), z (σ m)))).mp hmem
        have hmj : m < j := hst.lt_iff_lt.mp hlt_t
        have hlt_z : Z m.val < Z j.val := h m.val hmj
        simp only [Z, m.isLt, j.isLt, ↓reduceDIte] at hlt_z
        exact hlt_z.not_ge hle_z
      simp [hnot]
  rw [recordValueMeasure_def, Measure.map_apply measurable_snd MeasurableSet.univ, preimage_univ,
    recordSubmeasure_def, Measure.restrict_apply MeasurableSet.univ, univ_inter]
  conv_lhs => rw [hξ_eq]
  rw [hsum_apply]
  refine Finset.sum_congr rfl fun j _ ↦ ?_
  rw [Measure.dirac_apply' _ (measurableSet_blockingQuadrant_eq_zero _)]
  rw [← hξ_eq]
  by_cases hj : IsStrictRecord Z j.val
  · have hmem : (t (σ j), z (σ j)) ∈ {p | ξ (blockingQuadrant p) = 0} := (hrec_iff j).mpr hj
    rw [Set.indicator_of_mem hmem, Pi.one_apply, (recordIndicator_eq_one_iff Z j.val).mpr hj,
      Nat.cast_one]
  · have hnot : (t (σ j), z (σ j)) ∉ {p | ξ (blockingQuadrant p) = 0} := fun h ↦
      hj ((hrec_iff j).mp h)
    rw [Set.indicator_of_notMem hnot, (recordIndicator_eq_zero_iff Z j.val).mpr hj, Nat.cast_zero]

/-- If `firstExceedTime b ξ = ENNReal.ofReal s` and `ξ` puts no mass on `{s} × (a, b]`, then the
record values in `(a, b]` coincide with all record values of `ξ` restricted to `(0, s) × (a, b]`. -/
theorem recordValueMeasure_Ioc_eq_of_firstExceedTime {a b : ℝ} {s : Set.Ioi (0 : ℝ)}
    {ξ : Measure (Set.Ioi (0 : ℝ) × ℝ)}
    (hs : firstExceedTime b ξ = ENNReal.ofReal (s : ℝ))
    (hvert : ξ ({s} ×ˢ Ioc a b) = 0) :
    recordValueMeasure ξ (Ioc a b) =
      recordValueMeasure (ξ.restrict (Iio s ×ˢ Ioc a b)) univ := by
  have hupper0 : ξ (Iio s ×ˢ Ioi b) = 0 :=
    (firstExceedTime_ge_iff b ξ s).mp (le_of_eq hs.symm)
  have hafter : ∀ t : Set.Ioi (0 : ℝ), s < t → 0 < ξ (Iio t ×ˢ Ioi b) := by
    intro t hst
    by_contra h0
    have h0' : ξ (Iio t ×ˢ Ioi b) = 0 := le_antisymm (not_lt.mp h0) zero_le
    have hge := (firstExceedTime_ge_iff b ξ t).mpr h0'
    rw [hs] at hge
    exact ((ENNReal.ofReal_lt_ofReal_iff t.property).mpr hst).not_ge hge
  have hrec_lt : ∀ p ∈ Iio s ×ˢ Ioc a b,
      ξ (blockingQuadrant p) = 0 ↔
        (ξ.restrict (Iio s ×ˢ Ioc a b)) (blockingQuadrant p) = 0 := by
    intro p ⟨hp1, hp2⟩
    have hsplit : blockingQuadrant p =
        (blockingQuadrant p ∩ (Iio s ×ˢ Ioc a b)) ∪ (blockingQuadrant p ∩ (Iio s ×ˢ Ioi b)) := by
      ext ⟨t, z⟩
      simp only [mem_blockingQuadrant, mem_union, mem_inter_iff, mem_prod, mem_Iio, mem_Ioc,
        mem_Ioi]
      constructor
      · rintro ⟨ht, hz⟩
        have hts : t < s := lt_trans ht hp1
        by_cases hzb : z ≤ b
        · exact Or.inl ⟨⟨ht, hz⟩, hts, lt_of_lt_of_le hp2.1 hz, hzb⟩
        · exact Or.inr ⟨⟨ht, hz⟩, hts, lt_of_not_ge hzb⟩
      · rintro (⟨h, _⟩ | ⟨h, _⟩) <;> exact h
    have h0_upper : ξ (blockingQuadrant p ∩ (Iio s ×ˢ Ioi b)) = 0 :=
      le_antisymm ((measure_mono inter_subset_right).trans_eq hupper0) zero_le
    rw [Measure.restrict_apply (measurableSet_blockingQuadrant p)]
    constructor
    · intro h0
      exact le_antisymm ((measure_mono inter_subset_left).trans_eq h0) zero_le
    · intro h0
      have hle : ξ (blockingQuadrant p) ≤
          ξ (blockingQuadrant p ∩ (Iio s ×ˢ Ioc a b)) +
            ξ (blockingQuadrant p ∩ (Iio s ×ˢ Ioi b)) := by
        calc ξ (blockingQuadrant p)
            = ξ ((blockingQuadrant p ∩ (Iio s ×ˢ Ioc a b)) ∪
                (blockingQuadrant p ∩ (Iio s ×ˢ Ioi b))) := by rw [← hsplit]
          _ ≤ _ := measure_union_le _ _
      rw [h0, h0_upper, add_zero] at hle
      exact le_antisymm hle zero_le
  have hno_gt : ∀ p : Set.Ioi (0 : ℝ) × ℝ, s < p.1 → p.2 ≤ b →
      ξ (blockingQuadrant p) ≠ 0 := by
    intro p hsp hpb h0
    have hsub : Iio p.1 ×ˢ Ioi b ⊆ blockingQuadrant p := fun q hq ↦
      (mem_blockingQuadrant (p := p) (q := q)).mpr ⟨hq.1, le_trans hpb hq.2.le⟩
    exact (hafter p.1 hsp).ne' (le_antisymm ((measure_mono hsub).trans_eq h0) zero_le)
  rw [recordValueMeasure_def, recordValueMeasure_def,
    Measure.map_apply measurable_snd measurableSet_Ioc,
    Measure.map_apply measurable_snd MeasurableSet.univ, preimage_univ,
    recordSubmeasure_def, recordSubmeasure_def,
    Measure.restrict_apply (measurable_snd measurableSet_Ioc),
    Measure.restrict_apply MeasurableSet.univ, univ_inter,
    Measure.restrict_apply (measurableSet_blockingQuadrant_eq_zero _)]
  have hsplit_lhs :
      (Prod.snd ⁻¹' Ioc a b) ∩ {p | ξ (blockingQuadrant p) = 0} =
        ((Iio s ×ˢ Ioc a b) ∩ {p | ξ (blockingQuadrant p) = 0}) ∪
          (({s} ×ˢ Ioc a b) ∩ {p | ξ (blockingQuadrant p) = 0}) := by
    ext ⟨t, z⟩
    simp only [mem_inter_iff, mem_preimage, mem_Ioc, mem_ofPred_eq, mem_union, mem_prod,
      mem_Iio, mem_singleton_iff]
    constructor
    · rintro ⟨hz, h0⟩
      rcases lt_trichotomy t s with hlt | rfl | hgt
      · exact Or.inl ⟨⟨hlt, hz⟩, h0⟩
      · exact Or.inr ⟨⟨rfl, hz⟩, h0⟩
      · exact (hno_gt (t, z) hgt hz.2 h0).elim
    · rintro (⟨⟨_, hz⟩, h0⟩ | ⟨⟨_, hz⟩, h0⟩) <;> exact ⟨hz, h0⟩
  have hdisj : Disjoint ((Iio s ×ˢ Ioc a b) ∩ {p | ξ (blockingQuadrant p) = 0})
      (({s} ×ˢ Ioc a b) ∩ {p | ξ (blockingQuadrant p) = 0}) :=
    Set.disjoint_left.mpr fun p h1 h2 ↦ (lt_irrefl s) (h2.1.1 ▸ h1.1.1)
  have hm_eq : MeasurableSet (({s} ×ˢ Ioc a b) ∩ {p | ξ (blockingQuadrant p) = 0}) :=
    ((measurableSet_singleton s).prod measurableSet_Ioc).inter
      (measurableSet_blockingQuadrant_eq_zero ξ)
  have hzero_s : ξ (({s} ×ˢ Ioc a b) ∩ {p | ξ (blockingQuadrant p) = 0}) = 0 :=
    le_antisymm ((measure_mono inter_subset_left).trans_eq hvert) zero_le
  rw [hsplit_lhs, measure_union hdisj hm_eq, hzero_s, add_zero]
  congr 1
  ext p
  simp only [mem_inter_iff, mem_ofPred_eq]
  rw [and_comm (a := p ∈ Iio s ×ˢ Ioc a b)]
  exact and_congr_left fun hp ↦ hrec_lt p hp

/-- For any measurable `A ⊆ (b, ∞)`, `recordValueMeasure ξ A` depends only on the restriction of
`ξ` to the upper half-plane `(0, ∞) × (b, ∞)`. -/
theorem recordValueMeasure_restrict_Ioi_eq {b : ℝ}
    {ξ : Measure (Set.Ioi (0 : ℝ) × ℝ)} {A : Set ℝ} (hA : MeasurableSet A) (hAb : A ⊆ Ioi b) :
    recordValueMeasure (ξ.restrict (univ ×ˢ Ioi b)) A = recordValueMeasure ξ A := by
  rw [recordValueMeasure_def, recordValueMeasure_def,
    Measure.map_apply measurable_snd hA, Measure.map_apply measurable_snd hA,
    recordSubmeasure_def, recordSubmeasure_def,
    Measure.restrict_apply (measurable_snd hA), Measure.restrict_apply (measurable_snd hA),
    Measure.restrict_apply ((measurable_snd hA).inter (measurableSet_blockingQuadrant_eq_zero _))]
  have hsubA : Prod.snd ⁻¹' A ⊆ (univ : Set (Set.Ioi (0 : ℝ))) ×ˢ Ioi b := fun p hp ↦
    ⟨trivial, hAb hp⟩
  congr 1
  ext p
  simp only [mem_inter_iff, mem_preimage, mem_ofPred_eq]
  constructor
  · rintro ⟨⟨hpA, h0⟩, _⟩
    refine ⟨hpA, ?_⟩
    have hbq : blockingQuadrant p ⊆ (univ : Set (Set.Ioi (0 : ℝ))) ×ˢ Ioi b := fun q hq ↦
      ⟨trivial, lt_of_lt_of_le (hAb hpA) ((mem_blockingQuadrant (p := p) (q := q)).mp hq).2⟩
    rwa [Measure.restrict_apply (measurableSet_blockingQuadrant p),
      inter_eq_left.mpr hbq] at h0
  · rintro ⟨hpA, h0⟩
    refine ⟨⟨hpA, ?_⟩, hsubA hpA⟩
    rw [Measure.restrict_apply (measurableSet_blockingQuadrant p)]
    exact le_antisymm ((measure_mono inter_subset_left).trans_eq h0) zero_le

/-- For `a ≤ b`, `firstExceedTime a ξ` is the minimum of `firstExceedTime b ξ` and the first
arrival time in the strip `(0, ∞) × (a, b]`. -/
theorem firstExceedTime_eq_min {a b : ℝ} (hab : a ≤ b)
    (ξ : Measure (Set.Ioi (0 : ℝ) × ℝ)) :
    firstExceedTime a ξ =
      min (firstExceedTime b ξ)
        (∫⁻ t : Set.Ioi (0 : ℝ),
          {t : Set.Ioi (0 : ℝ) | ξ (Iio t ×ˢ Ioc a b) = 0}.indicator 1 t ∂timeLebesgue) := by
  have hsplit (t : Set.Ioi (0 : ℝ)) :
      ξ (Iio t ×ˢ Ioi a) = 0 ↔ ξ (Iio t ×ˢ Ioi b) = 0 ∧ ξ (Iio t ×ˢ Ioc a b) = 0 := by
    have hunion : Iio t ×ˢ Ioi a = (Iio t ×ˢ Ioi b) ∪ (Iio t ×ˢ Ioc a b) := by
      rw [← Set.prod_union, union_comm, Ioc_union_Ioi_eq_Ioi hab]
    rw [hunion, measure_union_null_iff]
  have hmeas_b : MeasurableSet {t : Set.Ioi (0 : ℝ) | ξ (Iio t ×ˢ Ioi b) = 0} :=
    measurableSet_eq_fun (Monotone.measurable fun _ _ h ↦
      measure_mono (Set.prod_mono (Iio_subset_Iio h) Subset.rfl)) measurable_const
  have hmeas_ab : MeasurableSet {t : Set.Ioi (0 : ℝ) | ξ (Iio t ×ˢ Ioc a b) = 0} :=
    measurableSet_eq_fun (Monotone.measurable fun _ _ h ↦
      measure_mono (Set.prod_mono (Iio_subset_Iio h) Subset.rfl)) measurable_const
  have hmeas_a : MeasurableSet {t : Set.Ioi (0 : ℝ) | ξ (Iio t ×ˢ Ioi a) = 0} :=
    measurableSet_eq_fun (Monotone.measurable fun _ _ h ↦
      measure_mono (Set.prod_mono (Iio_subset_Iio h) Subset.rfl)) measurable_const
  have hinter : {t : Set.Ioi (0 : ℝ) | ξ (Iio t ×ˢ Ioi a) = 0} =
      {t | ξ (Iio t ×ˢ Ioi b) = 0} ∩ {t | ξ (Iio t ×ˢ Ioc a b) = 0} := by
    ext t; exact hsplit t
  have hdown_b : ∀ {s t : Set.Ioi (0 : ℝ)}, s ≤ t →
      t ∈ {t | ξ (Iio t ×ˢ Ioi b) = 0} → s ∈ {t | ξ (Iio t ×ˢ Ioi b) = 0} :=
    fun hst ht ↦
      le_antisymm ((measure_mono (Set.prod_mono (Iio_subset_Iio hst) Subset.rfl)).trans_eq ht)
        zero_le
  have hdown_ab : ∀ {s t : Set.Ioi (0 : ℝ)}, s ≤ t →
      t ∈ {t | ξ (Iio t ×ˢ Ioc a b) = 0} → s ∈ {t | ξ (Iio t ×ˢ Ioc a b) = 0} :=
    fun hst ht ↦
      le_antisymm ((measure_mono (Set.prod_mono (Iio_subset_Iio hst) Subset.rfl)).trans_eq ht)
        zero_le
  have htot : {t : Set.Ioi (0 : ℝ) | ξ (Iio t ×ˢ Ioi b) = 0} ⊆
        {t | ξ (Iio t ×ˢ Ioc a b) = 0} ∨
      {t : Set.Ioi (0 : ℝ) | ξ (Iio t ×ˢ Ioc a b) = 0} ⊆
        {t | ξ (Iio t ×ˢ Ioi b) = 0} := by
    by_contra hnot
    rw [not_or] at hnot
    obtain ⟨t₁, ht₁b, ht₁ab⟩ := Set.not_subset.mp hnot.1
    obtain ⟨t₂, ht₂ab, ht₂b⟩ := Set.not_subset.mp hnot.2
    rcases le_total t₁ t₂ with h12 | h21
    · exact ht₁ab (hdown_ab h12 ht₂ab)
    · exact ht₂b (hdown_b h21 ht₁b)
  rw [firstExceedTime_def, firstExceedTime_def, lintegral_indicator_one hmeas_a,
    lintegral_indicator_one hmeas_b, lintegral_indicator_one hmeas_ab, hinter]
  rcases htot with hsub | hsub
  · rw [inter_eq_left.mpr hsub, min_eq_left (measure_mono hsub)]
  · rw [inter_eq_right.mpr hsub, min_eq_right (measure_mono hsub)]

/-- The strip first-exceedance integral is at least `x` iff the box `(0, x) × (a, b]` is
empty. -/
lemma firstExceedTime_strip_gt_iff {a b : ℝ} (ξ : Measure (Set.Ioi (0 : ℝ) × ℝ))
    (x : Set.Ioi (0 : ℝ)) :
    ENNReal.ofReal (x : ℝ) ≤
      ∫⁻ t : Set.Ioi (0 : ℝ),
        {t : Set.Ioi (0 : ℝ) | ξ (Iio t ×ˢ Ioc a b) = 0}.indicator 1 t ∂timeLebesgue ↔
      ξ (Iio x ×ˢ Ioc a b) = 0 := by
  have hmono : ∀ s₁ s₂ : Set.Ioi (0 : ℝ), s₁ ≤ s₂ →
      ξ (Iio s₂ ×ˢ Ioc a b) = 0 → ξ (Iio s₁ ×ˢ Ioc a b) = 0 := fun _ _ h12 h0 ↦
    le_antisymm ((measure_mono (Set.prod_mono (Iio_subset_Iio h12) Subset.rfl)).trans_eq h0) zero_le
  have hmeas_set : MeasurableSet {s : Set.Ioi (0 : ℝ) | ξ (Iio s ×ˢ Ioc a b) = 0} :=
    measurableSet_eq_fun (Monotone.measurable fun _ _ h ↦
      measure_mono (Set.prod_mono (Iio_subset_Iio h) Subset.rfl)) measurable_const
  constructor
  · intro hge
    by_contra hne
    have hcov_r : ∃ r : Set.Ioi (0 : ℝ), r < x ∧ 0 < ξ (Iio r ×ˢ Ioc a b) := by
      have hcov : Iio x ×ˢ Ioc a b =
          ⋃ (q : {q : ℚ // 0 < q}) (_ : (q.val : ℝ) < (x : ℝ)),
            Iio ⟨(q.val : ℝ), show (0 : ℝ) <
                (q.val : ℝ) by exact_mod_cast q.property⟩ ×ˢ Ioc a b := by
        ext ⟨s, z⟩
        simp only [mem_prod, mem_Iio, mem_Ioc, mem_iUnion]
        constructor
        · rintro ⟨hsx, hzu⟩
          obtain ⟨q, hsq, hqx⟩ := exists_rat_btwn (show (s : ℝ) < x from hsx)
          have hqpos : (0 : ℚ) < q := by
            have : (0 : ℝ) < (q : ℝ) := lt_trans s.property hsq
            exact_mod_cast this
          exact ⟨⟨q, hqpos⟩, hqx, hsq, hzu⟩
        · rintro ⟨q, hqx, hsq, hzu⟩
          exact ⟨lt_trans hsq hqx, hzu⟩
      by_contra hall
      push Not at hall
      apply hne
      rw [hcov, measure_iUnion_null_iff]
      intro q
      rw [measure_iUnion_null_iff]
      intro hqx
      exact le_antisymm (hall ⟨(q.val : ℝ), show (0 : ℝ) <
          (q.val : ℝ) by exact_mod_cast q.property⟩ hqx)
        zero_le
    obtain ⟨r, hrx, hrpos⟩ := hcov_r
    have hsub_r : {s : Set.Ioi (0 : ℝ) | ξ (Iio s ×ˢ Ioc a b) = 0} ⊆ Iio r := by
      intro s hs
      by_contra hnot
      exact hrpos.ne' (hmono r s (not_lt.mp hnot) hs)
    have hle : (∫⁻ t : Set.Ioi (0 : ℝ),
        {t | ξ (Iio t ×ˢ Ioc a b) = 0}.indicator 1 t ∂timeLebesgue) ≤ ENNReal.ofReal (r : ℝ) := by
      rw [lintegral_indicator_one hmeas_set, ← timeLebesgue_Iio r]
      exact measure_mono hsub_r
    exact (lt_of_le_of_lt (hge.trans hle) ((ENNReal.ofReal_lt_ofReal_iff x.property).mpr hrx)).false
  · intro h0
    have hsub : Iic x ⊆ {s : Set.Ioi (0 : ℝ) | ξ (Iio s ×ˢ Ioc a b) = 0} :=
      fun s hs ↦ hmono s x hs h0
    rw [lintegral_indicator_one hmeas_set, ← timeLebesgue_Iic x]
    exact measure_mono hsub

/-- Probability generating function of the total record count of a Poisson point process on the
finite box `(0, s) × (a, b]` with canonical intensity. -/
lemma lintegral_finiteBox_record_pgf_zero {a b : ℝ} (hab : a < b)
    (s : Set.Ioi (0 : ℝ)) {u : ℝ} (hu0 : 0 < u) (hu1 : u ≤ 1) :
    let Λ_box : Measure (Set.Ioi (0 : ℝ) × ℝ) :=
      (timeLebesgue.restrict (Iio s)).prod (expValueMeasure.restrict (Ioc a b))
    let Δ : ℝ := Real.exp (-a) - Real.exp (-b)
    ∫⁻ ξ, ENNReal.ofReal (u ^ (⌊(recordValueMeasureLoc ξ univ).toNNReal⌋₊))
        ∂Λ_box.finitePoissonLawOf =
      ∑' k : ℕ,
        ENNReal.ofReal (Real.exp (-((s : ℝ) * Δ)) * ((s : ℝ) * Δ) ^ k / (k ! : ℝ) *
          Ring.multichoose u k) := by
  intro Λ_box Δ
  have hΔ : 0 < Δ := sub_pos.mpr (Real.exp_lt_exp.mpr (neg_lt_neg hab))
  have hsΔ : 0 < (s : ℝ) * Δ := mul_pos s.property hΔ
  let r : ℝ≥0 := ⟨(s : ℝ) * Δ, hsΔ.le⟩
  let Q₁ : Measure (Set.Ioi (0 : ℝ)) :=
    (ENNReal.ofReal (s : ℝ))⁻¹ • timeLebesgue.restrict (Iio s)
  let Q₂ : Measure ℝ := (ENNReal.ofReal Δ)⁻¹ • expValueMeasure.restrict (Ioc a b)
  have hQ₁_prob : IsProbabilityMeasure Q₁ := by
    refine ⟨?_⟩
    simp only [Q₁, smul_apply, smul_eq_mul, Measure.restrict_apply_univ, timeLebesgue_Iio]
    exact ENNReal.inv_mul_cancel (ENNReal.ofReal_pos.mpr s.property).ne' ENNReal.ofReal_ne_top
  have hQ₂_prob : IsProbabilityMeasure Q₂ := by
    refine ⟨?_⟩
    simp only [Q₂, smul_apply, smul_eq_mul, Measure.restrict_apply_univ,
      expValueMeasure_Ioc hab.le]
    exact ENNReal.inv_mul_cancel (ENNReal.ofReal_pos.mpr hΔ).ne' ENNReal.ofReal_ne_top
  have hQ₁_noAtoms : NullSingletonClass Q₁ := by
    refine ⟨fun t ↦ ?_⟩
    simp only [Q₁, smul_apply, smul_eq_mul, Measure.restrict_apply (measurableSet_singleton t)]
    have h0 : timeLebesgue ({t} ∩ Iio s) = 0 :=
      le_antisymm ((measure_mono inter_subset_left).trans_eq (measure_singleton t)) zero_le
    rw [h0, mul_zero]
  have hQ₂_noAtoms : NullSingletonClass Q₂ := by
    refine ⟨fun z ↦ ?_⟩
    simp only [Q₂, smul_apply, smul_eq_mul, Measure.restrict_apply (measurableSet_singleton z)]
    have h0 : expValueMeasure ({z} ∩ Ioc a b) = 0 :=
      le_antisymm ((measure_mono inter_subset_left).trans_eq (measure_singleton z)) zero_le
    rw [h0, mul_zero]
  have hΛ_univ : Λ_box univ = (r : ℝ≥0∞) := by
    rw [← univ_prod_univ, Measure.prod_prod, Measure.restrict_apply_univ,
      Measure.restrict_apply_univ, timeLebesgue_Iio, expValueMeasure_Ioc hab.le,
      ← ENNReal.ofReal_mul s.property.le]
    exact ENNReal.ofReal_eq_coe_nnreal hsΔ.le
  have hΛ_norm : (Λ_box univ)⁻¹ • Λ_box = Q₁.prod Q₂ := by
    rw [hΛ_univ]
    have hcoe : ((r : ℝ≥0∞))⁻¹ = (ENNReal.ofReal (s : ℝ))⁻¹ * (ENNReal.ofReal Δ)⁻¹ := by
      have : (r : ℝ≥0∞) = ENNReal.ofReal (s : ℝ) * ENNReal.ofReal Δ := by
        rw [← ENNReal.ofReal_mul s.property.le]
        exact (ENNReal.ofReal_eq_coe_nnreal hsΔ.le).symm
      rw [this, ENNReal.mul_inv (Or.inl (ENNReal.ofReal_pos.mpr s.property).ne')
        (Or.inl ENNReal.ofReal_ne_top)]
    rw [hcoe, Measure.prod_smul_left, Measure.prod_smul_right, smul_smul]
  have hlaw_eq : Λ_box.finitePoissonLawOf = finitePoissonLaw r (Q₁.prod Q₂) := by
    rw [Measure.finitePoissonLawOf_def, hΛ_norm, hΛ_univ, ENNReal.toNNReal_coe]
  have hg_meas : Measurable fun ξ : Measure (Set.Ioi (0 : ℝ) × ℝ) ↦
      ENNReal.ofReal (u ^ (⌊(recordValueMeasureLoc ξ univ).toNNReal⌋₊)) := by
    have h1 : Measurable fun ξ : Measure (Set.Ioi (0 : ℝ) × ℝ) ↦
        ⌊(recordValueMeasureLoc ξ univ).toNNReal⌋₊ :=
      Nat.measurable_floor.comp (ENNReal.measurable_toNNReal.comp
        ((Measure.measurable_coe MeasurableSet.univ).comp measurable_recordValueMeasureLoc))
    exact ENNReal.measurable_ofReal.comp (Measurable.of_discrete.comp h1)
  rw [hlaw_eq, lintegral_finitePoissonLaw r (Q₁.prod Q₂) hg_meas,
    lintegral_countable']
  refine tsum_congr fun k ↦ ?_
  rw [poissonMeasure_singleton]
  have hinner :
      ∫⁻ x : ℕ → Set.Ioi (0 : ℝ) × ℝ,
          ENNReal.ofReal (u ^ ⌊(recordValueMeasureLoc
            (∑ i ∈ Finset.range k, Measure.dirac (x i)) univ).toNNReal⌋₊)
        ∂Measure.infinitePi (fun _ : ℕ ↦ Q₁.prod Q₂) =
        ENNReal.ofReal (Ring.multichoose u k) := by
    let restrictFin : (ℕ → Set.Ioi (0 : ℝ) × ℝ) → (Fin k → Set.Ioi (0 : ℝ) × ℝ) :=
      fun x i ↦ x i.val
    have hrest_meas : Measurable restrictFin :=
      measurable_pi_iff.mpr fun i ↦ measurable_pi_apply i.val
    have hrest_map : (Measure.infinitePi (fun _ : ℕ ↦ Q₁.prod Q₂)).map restrictFin =
        Measure.pi (fun _ : Fin k ↦ Q₁.prod Q₂) := by
      let emb : Fin k ≃ (Finset.range k) :=
        { toFun := fun i ↦ ⟨i.val, Finset.mem_range.mpr i.isLt⟩
          invFun := fun i ↦ ⟨i.val, Finset.mem_range.mp i.property⟩
          left_inv := fun _ ↦ rfl
          right_inv := fun _ ↦ rfl }
      have hdecomp : restrictFin =
          (MeasurableEquiv.piCongrLeft (fun _ : Fin k ↦ Set.Ioi (0 : ℝ) × ℝ) emb.symm) ∘
            (Finset.range k).restrict := by
        funext x i; rfl
      rw [hdecomp]
      have h1 := Measure.map_map (μ := Measure.infinitePi (fun _ : ℕ ↦ Q₁.prod Q₂))
        (MeasurableEquiv.measurable
          (MeasurableEquiv.piCongrLeft (fun _ : Fin k ↦ Set.Ioi (0 : ℝ) × ℝ) emb.symm))
        (Finset.measurable_restrict (Finset.range k))
      rw [← h1, Measure.infinitePi_map_restrict]
      exact (measurePreserving_piCongrLeft
        (fun _ : Fin k ↦ Q₁.prod Q₂) emb.symm).map_eq
    have hsum_eq (x : ℕ → Set.Ioi (0 : ℝ) × ℝ) :
        ∑ i ∈ Finset.range k, Measure.dirac (x i) =
          ∑ i : Fin k, Measure.dirac (restrictFin x i) :=
      (Fin.sum_univ_eq_sum_range (fun i ↦ Measure.dirac (x i)) k).symm
    simp_rw [hsum_eq]
    have hmeas_fin : Measurable fun p : Fin k → Set.Ioi (0 : ℝ) × ℝ ↦
        ENNReal.ofReal (u ^ ⌊(recordValueMeasureLoc
          (∑ i : Fin k, Measure.dirac (p i)) univ).toNNReal⌋₊) := by
      refine hg_meas.comp ?_
      exact Finset.measurable_fun_sum Finset.univ fun i _ ↦
        Measure.measurable_dirac.comp (measurable_pi_apply i)
    rw [← lintegral_map hmeas_fin hrest_meas, hrest_map]
    have hmp_split := measurePreserving_arrowProdEquivProdArrow (Set.Ioi (0 : ℝ)) ℝ (Fin k)
      (fun _ ↦ Q₁) (fun _ ↦ Q₂)
    have hsplit_map :
        (Measure.pi (fun _ : Fin k ↦ Q₁.prod Q₂)) =
          ((Measure.pi fun _ : Fin k ↦ Q₁).prod (Measure.pi fun _ : Fin k ↦ Q₂)).map
            (MeasurableEquiv.arrowProdEquivProdArrow (Set.Ioi (0 : ℝ)) ℝ (Fin k)).symm := by
      rw [← hmp_split.map_eq, Measure.map_map (MeasurableEquiv.measurable _)
        (MeasurableEquiv.measurable _)]
      simp
    have hmeas_comp_split : Measurable fun a : (Fin k → Set.Ioi (0 : ℝ)) × (Fin k → ℝ) ↦
        ENNReal.ofReal (u ^ ⌊(recordValueMeasureLoc
          (∑ i : Fin k, Measure.dirac (a.1 i, a.2 i)) univ).toNNReal⌋₊) :=
      hmeas_fin.comp
        (MeasurableEquiv.arrowProdEquivProdArrow (Set.Ioi (0 : ℝ)) ℝ (Fin k)).symm.measurable
    rw [hsplit_map, lintegral_map hmeas_fin (MeasurableEquiv.measurable _)]
    erw [lintegral_prod _ hmeas_comp_split.aemeasurable]
    have hno_tie_t : ∀ᵐ t : Fin k → Set.Ioi (0 : ℝ) ∂Measure.pi (fun _ : Fin k ↦ Q₁),
        Function.Injective t := by
      have hpair (i j : Fin k) (hij : i ≠ j) :
          (Measure.pi fun _ : Fin k ↦ Q₁) {t | t i = t j} = 0 := by
        let pairMap : (Fin k → Set.Ioi (0 : ℝ)) → Set.Ioi (0 : ℝ) × Set.Ioi (0 : ℝ) :=
          fun t ↦ (t i, t j)
        have hpair_law : (Measure.pi fun _ : Fin k ↦ Q₁).map pairMap = Q₁.prod Q₁ := by
          have hind : IndepFun (fun t : Fin k → Set.Ioi (0 : ℝ) ↦ t i)
              (fun t : Fin k → Set.Ioi (0 : ℝ) ↦ t j) (Measure.pi fun _ : Fin k ↦ Q₁) :=
            (iIndepFun_pi (fun _ ↦ measurable_id.aemeasurable)).indepFun hij
          rw [indepFun_iff_map_prod_eq_prod_map_map (measurable_pi_apply i).aemeasurable
            (measurable_pi_apply j).aemeasurable] at hind
          rw [hind, (measurePreserving_eval (fun _ : Fin k ↦ Q₁) i).map_eq,
            (measurePreserving_eval (fun _ : Fin k ↦ Q₁) j).map_eq]
        have hdiag : MeasurableSet {p : Set.Ioi (0 : ℝ) × Set.Ioi (0 : ℝ) | p.1 = p.2} :=
          measurableSet_eq_fun measurable_fst measurable_snd
        have hpre : {t : Fin k → Set.Ioi (0 : ℝ) | t i = t j} =
            pairMap ⁻¹' {p | p.1 = p.2} := rfl
        have hpm : Measurable pairMap := (measurable_pi_apply i).prodMk (measurable_pi_apply j)
        rw [hpre, ← Measure.map_apply hpm hdiag, hpair_law, Measure.prod_apply hdiag]
        refine lintegral_eq_zero_of_ae_eq_zero (ae_of_all _ fun x ↦ ?_)
        change Q₁ (Prod.mk x ⁻¹' {p : Set.Ioi (0 : ℝ) × Set.Ioi (0 : ℝ) | p.1 = p.2}) = 0
        have hsec : Prod.mk x ⁻¹' {p : Set.Ioi (0 : ℝ) × Set.Ioi (0 : ℝ) | p.1 = p.2} = {x} := by
          ext y; simp [eq_comm]
        rw [hsec, measure_singleton]
      have hbad : {t : Fin k → Set.Ioi (0 : ℝ) | ¬ Function.Injective t} =
          ⋃ (i : Fin k) (j : Fin k) (_ : i ≠ j), {t | t i = t j} := by
        ext t
        simp only [mem_ofPred_eq, Function.Injective, not_forall, mem_iUnion]
        exact ⟨fun ⟨i, j, hij, hne⟩ ↦ ⟨i, j, hne, hij⟩, fun ⟨i, j, hne, hij⟩ ↦ ⟨i, j, hij, hne⟩⟩
      rw [ae_iff, hbad, measure_iUnion_null_iff]
      intro i
      rw [measure_iUnion_null_iff]
      intro j
      rw [measure_iUnion_null_iff]
      intro hij
      exact hpair i j hij
    have hconst : ∀ᵐ t : Fin k → Set.Ioi (0 : ℝ) ∂Measure.pi (fun _ : Fin k ↦ Q₁),
        (∫⁻ z : Fin k → ℝ,
          ENNReal.ofReal (u ^ ⌊(recordValueMeasureLoc
            (∑ i : Fin k, Measure.dirac (t i, z i)) univ).toNNReal⌋₊)
          ∂Measure.pi (fun _ : Fin k ↦ Q₂)) = ENNReal.ofReal (Ring.multichoose u k) := by
      filter_upwards [hno_tie_t] with t ht
      let σ : Equiv.Perm (Fin k) := Tuple.sort t
      have heval_z (z : Fin k → ℝ) :
          ⌊(recordValueMeasureLoc (∑ i : Fin k, Measure.dirac (t i, z i)) univ).toNNReal⌋₊ =
            ∑ j ∈ Finset.range k,
              recordIndicator (fun m ↦ if hm : m < k then z (σ ⟨m, hm⟩) else 0) j := by
        have hfin : IsLocallyFiniteMeasure (∑ i : Fin k, Measure.dirac (t i, z i)) := by
          infer_instance
        rw [recordValueMeasureLoc_of_isLocallyFiniteMeasure,
          recordValueMeasure_finset_sum_dirac_of_injective ht z]
        rw [← Nat.cast_sum, ENNReal.toNNReal_natCast, Nat.floor_natCast,
          Fin.sum_univ_eq_sum_range]
      simp_rw [heval_z]
      have hmp_perm := measurePreserving_piCongrLeft (fun _ : Fin k ↦ Q₂) σ.symm
      have hperm_eq : (fun z : Fin k → ℝ ↦ fun j : Fin k ↦ z (σ j)) =
          ⇑(MeasurableEquiv.piCongrLeft (fun _ : Fin k ↦ ℝ) σ.symm) := by
        funext z j
        simp [MeasurableEquiv.piCongrLeft, Equiv.piCongrLeft]
      have hperm_map : (Measure.pi fun _ : Fin k ↦ Q₂).map (fun z j ↦ z (σ j)) =
          Measure.pi fun _ : Fin k ↦ Q₂ := by
        rw [hperm_eq]
        exact hmp_perm.map_eq
      let Y : ℕ → (ℕ → ℝ) → ℝ := fun m w ↦ w m
      have hinf_map :
          (Measure.infinitePi fun _ : ℕ ↦ Q₂).map (fun (w : ℕ → ℝ) (j : Fin k) ↦ w j.val) =
            Measure.pi fun _ : Fin k ↦ Q₂ := by
        let emb : Fin k ≃ Finset.range k :=
          { toFun := fun i ↦ ⟨i.val, Finset.mem_range.mpr i.isLt⟩
            invFun := fun i ↦ ⟨i.val, Finset.mem_range.mp i.property⟩
            left_inv := fun _ ↦ rfl
            right_inv := fun _ ↦ rfl }
        have hdecomp : (fun (w : ℕ → ℝ) (j : Fin k) ↦ w j.val) =
            (MeasurableEquiv.piCongrLeft (fun _ : Fin k ↦ ℝ) emb.symm) ∘
              (Finset.range k).restrict := by
          funext w j; rfl
        rw [hdecomp]
        have h1 := Measure.map_map (μ := Measure.infinitePi (fun _ : ℕ ↦ Q₂))
          (MeasurableEquiv.measurable (MeasurableEquiv.piCongrLeft (fun _ : Fin k ↦ ℝ) emb.symm))
          (Finset.measurable_restrict (Finset.range k))
        rw [← h1, Measure.infinitePi_map_restrict]
        exact (measurePreserving_piCongrLeft (fun _ : Fin k ↦ Q₂) emb.symm).map_eq
      let F : (Fin k → ℝ) → ℝ≥0∞ := fun v ↦
        ENNReal.ofReal (u ^ (∑ j ∈ Finset.range k,
          recordIndicator (fun m ↦ if hm : m < k then v ⟨m, hm⟩ else 0) j))
      have hf_meas : Measurable F := by
        have hrec_m (j : ℕ) (hj : j < k) :
            Measurable fun v : Fin k → ℝ ↦
              recordIndicator (fun m ↦ if hm : m < k then v ⟨m, hm⟩ else 0) j := by
          have hset : MeasurableSet
              {v : Fin k → ℝ | IsStrictRecord (fun m ↦ if hm : m < k then v ⟨m, hm⟩ else 0) j} := by
            have heq : {v : Fin k → ℝ |
                IsStrictRecord (fun m ↦ if hm : m < k then v ⟨m, hm⟩ else 0) j} =
                ⋂ m : {m : ℕ // m < j},
                  {v : Fin k → ℝ | v ⟨m.val, lt_trans m.property hj⟩ < v ⟨j, hj⟩} := by
              ext v
              simp only [mem_ofPred_eq, isStrictRecord_def, mem_iInter, Subtype.forall]
              constructor
              · intro h m hmj
                have hm : m < k := lt_trans hmj hj
                simpa [hm, hj] using h m hmj
              · intro h m hmj
                have hm : m < k := lt_trans hmj hj
                simpa [hm, hj] using h m hmj
            rw [heq]
            exact MeasurableSet.iInter fun m ↦
              measurableSet_lt (measurable_pi_apply _) (measurable_pi_apply _)
          classical
          have hite : (fun v : Fin k → ℝ ↦
              recordIndicator (fun m ↦ if hm : m < k then v ⟨m, hm⟩ else 0) j) =
              fun v ↦ if v ∈ {w : Fin k → ℝ |
                IsStrictRecord (fun m ↦ if hm : m < k then w ⟨m, hm⟩ else 0) j}
                then 1 else 0 := by
            funext v
            by_cases h : IsStrictRecord (fun m ↦ if hm : m < k then v ⟨m, hm⟩ else 0) j
            · simp [(recordIndicator_eq_one_iff _ _).mpr h, h]
            · simp [(recordIndicator_eq_zero_iff _ _).mpr h, h]
          rw [hite]
          exact Measurable.ite hset measurable_const measurable_const
        have hsum_m : Measurable fun v : Fin k → ℝ ↦
            ∑ j ∈ Finset.range k,
              recordIndicator (fun m ↦ if hm : m < k then v ⟨m, hm⟩ else 0) j :=
          Finset.measurable_fun_sum _ fun j hj ↦ hrec_m j (Finset.mem_range.mp hj)
        exact ENNReal.measurable_ofReal.comp (Measurable.of_discrete.comp hsum_m)
      let permMap : (Fin k → ℝ) → (Fin k → ℝ) := fun z j ↦ z (σ j)
      have hperm_meas : Measurable permMap :=
        measurable_pi_iff.mpr fun j ↦ measurable_pi_apply (σ j)
      let truncMap : (ℕ → ℝ) → (Fin k → ℝ) := fun w j ↦ w j.val
      have htrunc_meas : Measurable truncMap :=
        measurable_pi_iff.mpr fun j ↦ measurable_pi_apply j.val
      have hstep1 :
          (∫⁻ z : Fin k → ℝ, F (permMap z) ∂Measure.pi (fun _ : Fin k ↦ Q₂)) =
            ∫⁻ v : Fin k → ℝ, F v ∂Measure.pi (fun _ : Fin k ↦ Q₂) := by
        rw [← lintegral_map hf_meas hperm_meas, hperm_map]
      have hstep2 :
          (∫⁻ v : Fin k → ℝ, F v ∂Measure.pi (fun _ : Fin k ↦ Q₂)) =
            ∫⁻ w : ℕ → ℝ, F (truncMap w) ∂Measure.infinitePi (fun _ : ℕ ↦ Q₂) := by
        rw [← hinf_map, lintegral_map hf_meas htrunc_meas]
      change (∫⁻ z : Fin k → ℝ, F (permMap z) ∂Measure.pi (fun _ : Fin k ↦ Q₂)) = _
      rw [hstep1, hstep2]
      dsimp only [F, truncMap]
      have hcongr_w (w : ℕ → ℝ) :
          ∑ j ∈ Finset.range k,
              recordIndicator (fun m ↦ if hm : m < k then w m else 0) j =
            ∑ j ∈ Finset.range k, recordIndicator (fun m ↦ Y m w) j := by
        refine Finset.sum_congr rfl fun j hj ↦ ?_
        have hjk : j < k := Finset.mem_range.mp hj
        have hiff : IsStrictRecord (fun m ↦ if hm : m < k then w m else 0) j ↔
            IsStrictRecord (fun m ↦ Y m w) j := by
          simp only [isStrictRecord_def, Y, hjk, ↓reduceDIte]
          constructor
          · intro h m hmj; simpa [lt_trans hmj hjk] using h m hmj
          · intro h m hmj; simpa [lt_trans hmj hjk] using h m hmj
        by_cases h : IsStrictRecord (fun m ↦ Y m w) j
        · rw [(recordIndicator_eq_one_iff _ _).mpr (hiff.mpr h),
            (recordIndicator_eq_one_iff _ _).mpr h]
        · rw [(recordIndicator_eq_zero_iff _ _).mpr (fun h' ↦ h (hiff.mp h')),
            (recordIndicator_eq_zero_iff _ _).mpr h]
      simp_rw [hcongr_w]
      have hindY : iIndepFun Y (Measure.infinitePi fun _ : ℕ ↦ Q₂) :=
        iIndepFun_infinitePi (X := fun _ (z : ℝ) ↦ z) (fun _ ↦ measurable_id)
      have hidY (j : ℕ) : IdentDistrib (Y j) (Y 0)
          (Measure.infinitePi fun _ : ℕ ↦ Q₂) (Measure.infinitePi fun _ : ℕ ↦ Q₂) :=
        ⟨(measurable_pi_apply j).aemeasurable, (measurable_pi_apply 0).aemeasurable, by
          rw [(measurePreserving_eval_infinitePi (fun _ : ℕ ↦ Q₂) j).map_eq,
            (measurePreserving_eval_infinitePi (fun _ : ℕ ↦ Q₂) 0).map_eq]⟩
      have hnoAtomsY0 : NullSingletonClass
          ((Measure.infinitePi fun _ : ℕ ↦ Q₂).map (Y 0)) := by
        rw [(measurePreserving_eval_infinitePi (fun _ : ℕ ↦ Q₂) 0).map_eq]
        exact hQ₂_noAtoms
      have hint_real : Integrable
          (fun w : ℕ → ℝ ↦ u ^ (∑ j ∈ Finset.range k, recordIndicator (fun m ↦ Y m w) j))
          (Measure.infinitePi fun _ : ℕ ↦ Q₂) := by
        refine Integrable.of_bound ?_ 1 (ae_of_all _ fun w ↦ ?_)
        · have hm_w : Measurable fun w : ℕ → ℝ ↦
              u ^ (∑ j ∈ Finset.range k, recordIndicator (fun m ↦ Y m w) j) := by
            have h1 := hf_meas.comp htrunc_meas
            have h2 : (fun w : ℕ → ℝ ↦
                u ^ (∑ j ∈ Finset.range k, recordIndicator (fun m ↦ Y m w) j)) =
                fun w ↦ (F (truncMap w)).toReal := by
              funext w
              dsimp only [F, truncMap]
              rw [hcongr_w w, ENNReal.toReal_ofReal (pow_nonneg hu0.le _)]
            rw [h2]
            exact ENNReal.measurable_toReal.comp h1
          exact hm_w.aestronglyMeasurable
        · rw [Real.norm_eq_abs, abs_of_nonneg (pow_nonneg hu0.le _)]
          exact pow_le_one₀ hu0.le hu1
      rw [← ofReal_integral_eq_lintegral_ofReal hint_real (ae_of_all _ fun _ ↦ pow_nonneg hu0.le _),
        integral_pow_recordCount_of_iIndepFun_noAtoms hindY hidY k u,
        prod_one_add_div_eq_multichoose]
    rw [lintegral_congr_ae hconst, lintegral_const, measure_univ, mul_one]
  have hmc_nn : 0 ≤ Ring.multichoose u k := by
    rw [← prod_one_add_div_eq_multichoose]
    refine Finset.prod_nonneg fun j _ ↦ ?_
    have hj : 0 < (j : ℝ) + 1 := by positivity
    have : 1 + (u - 1) / ((j : ℝ) + 1) = (u + (j : ℝ)) / ((j : ℝ) + 1) := by
      field_simp [hj.ne']; ring
    rw [this]; positivity
  rw [hinner, ← ENNReal.ofReal_mul hmc_nn]
  congr 1
  change Ring.multichoose u k * (Real.exp (-((s : ℝ) * Δ)) * ((s : ℝ) * Δ) ^ k / (k ! : ℝ)) = _
  ring

/-- Joint indicator-PGF expectation for a Poisson point process on `(0, s) × (a, b]` with an
initial void sub-box `(0, x) × (a, b]`. -/
lemma lintegral_finiteBox_record_pgf_gt {a b : ℝ} (hab : a < b)
    (s : Set.Ioi (0 : ℝ)) {x : Set.Ioi (0 : ℝ)} (hxs : x < s)
    {u : ℝ} (hu0 : 0 < u) (hu1 : u ≤ 1) :
    let Λ_box : Measure (Set.Ioi (0 : ℝ) × ℝ) :=
      (timeLebesgue.restrict (Iio s)).prod (expValueMeasure.restrict (Ioc a b))
    let Δ : ℝ := Real.exp (-a) - Real.exp (-b)
    ∫⁻ ξ,
        {ξ : Measure (Set.Ioi (0 : ℝ) × ℝ) | ξ (Iio x ×ˢ Ioc a b) = 0}.indicator
          (fun ξ ↦ ENNReal.ofReal (u ^ (⌊(recordValueMeasureLoc ξ univ).toNNReal⌋₊))) ξ
        ∂Λ_box.finitePoissonLawOf =
      ∑' k : ℕ,
        ENNReal.ofReal (Real.exp (-((s : ℝ) * Δ)) * (((s : ℝ) - (x : ℝ)) * Δ) ^ k / (k ! : ℝ) *
          Ring.multichoose u k) := by
  intro Λ_box Δ
  have hΔ : 0 < Δ := sub_pos.mpr (Real.exp_lt_exp.mpr (neg_lt_neg hab))
  have hsx : 0 < (s : ℝ) - (x : ℝ) := sub_pos.mpr hxs
  let Λ₁ : Measure (Set.Ioi (0 : ℝ) × ℝ) :=
    (timeLebesgue.restrict (Iio x)).prod (expValueMeasure.restrict (Ioc a b))
  let Λ₂ : Measure (Set.Ioi (0 : ℝ) × ℝ) :=
    (timeLebesgue.restrict (Ico x s)).prod (expValueMeasure.restrict (Ioc a b))
  have hΛ_box_fin : IsFiniteMeasure Λ_box := by
    refine ⟨?_⟩
    rw [← univ_prod_univ, Measure.prod_prod, Measure.restrict_apply_univ,
      Measure.restrict_apply_univ, timeLebesgue_Iio, expValueMeasure_Ioc hab.le]
    exact ENNReal.mul_lt_top ENNReal.ofReal_lt_top ENNReal.ofReal_lt_top
  have hP_box : IsPoissonRandomMeasure Λ_box.finitePoissonLawOf id Λ_box := by
    refine isPoissonRandomMeasure_of_laplaceFunctional measurable_id fun f hf ↦ ?_
    exact Measure.laplaceFunctional_finitePoissonLawOf Λ_box hf
  let A₁ : Set (Set.Ioi (0 : ℝ) × ℝ) := Iio x ×ˢ Ioc a b
  let A₂ : Set (Set.Ioi (0 : ℝ) × ℝ) := Ico x s ×ˢ Ioc a b
  have hA₁ : MeasurableSet A₁ := measurableSet_Iio.prod measurableSet_Ioc
  have hA₂ : MeasurableSet A₂ := measurableSet_Ico.prod measurableSet_Ioc
  have hdisj : Disjoint A₁ A₂ :=
    Set.disjoint_left.mpr fun p h1 h2 ↦ (not_le_of_gt h1.1) h2.1.1
  have hind := hP_box.indepFun_restrict hA₁ hA₂ hdisj
  have hsupp_ae : ∀ᵐ ξ ∂Λ_box.finitePoissonLawOf, ξ (A₁ ∪ A₂)ᶜ = 0 := by
    have hΛ_compl : Λ_box (A₁ ∪ A₂)ᶜ = 0 := by
      have hunion : A₁ ∪ A₂ = Iio s ×ˢ Ioc a b := by
        rw [← Set.union_prod, Iio_union_Ico_eq_Iio hxs.le]
      have hΛ_eq : Λ_box = (timeLebesgue.prod expValueMeasure).restrict (Iio s ×ˢ Ioc a b) := by
        exact Measure.prod_restrict (Iio s) (Ioc a b)
      rw [hunion, hΛ_eq, Measure.restrict_apply (measurableSet_Iio.prod measurableSet_Ioc).compl]
      simp
    have hlaw := hP_box.hasLaw (hA₁.union hA₂).compl (by rw [hΛ_compl]; exact ENNReal.zero_lt_top)
    rw [hΛ_compl, ENNReal.toNNReal_zero, poissonMeasure_zero, Measure.map_dirac] at hlaw
    rw [ae_iff]
    simpa using hlaw.measure_eq (p := fun y : ℝ≥0∞ ↦ y ≠ 0) (measurableSet_singleton _).compl
  have hcongr_ae : ∀ᵐ ξ ∂Λ_box.finitePoissonLawOf,
      {ξ : Measure (Set.Ioi (0 : ℝ) × ℝ) | ξ (Iio x ×ˢ Ioc a b) = 0}.indicator
        (fun ξ ↦ ENNReal.ofReal (u ^ ⌊(recordValueMeasureLoc ξ univ).toNNReal⌋₊)) ξ =
      ({η : Measure (Set.Ioi (0 : ℝ) × ℝ) | η univ = 0}.indicator
        (1 : Measure (Set.Ioi (0 : ℝ) × ℝ) → ℝ≥0∞) (ξ.restrict A₁)) *
      ENNReal.ofReal (u ^ ⌊(recordValueMeasureLoc (ξ.restrict A₂) univ).toNNReal⌋₊) := by
    filter_upwards [hsupp_ae] with ξ hξ_compl
    have h1_iff : ξ (Iio x ×ˢ Ioc a b) = 0 ↔ ξ.restrict A₁ univ = 0 := by
      rw [Measure.restrict_apply_univ]
    by_cases h0 : ξ (Iio x ×ˢ Ioc a b) = 0
    · have h0' : ξ.restrict A₁ univ = 0 := h1_iff.mp h0
      rw [Set.indicator_of_mem h0, Set.indicator_of_mem h0', Pi.one_apply, one_mul]
      have hξ_eq : ξ = ξ.restrict A₂ := by
        ext E hE
        rw [Measure.restrict_apply hE]
        have hdecomp : E = (E ∩ A₂) ∪ (E ∩ A₁) ∪ (E ∩ (A₁ ∪ A₂)ᶜ) := by
          ext p
          by_cases hp1 : p ∈ A₁ <;> by_cases hp2 : p ∈ A₂ <;> simp [hp1, hp2]
        have h0_1 : ξ (E ∩ A₁) = 0 :=
          le_antisymm ((measure_mono inter_subset_right).trans_eq h0) zero_le
        have h0_c : ξ (E ∩ (A₁ ∪ A₂)ᶜ) = 0 :=
          le_antisymm ((measure_mono inter_subset_right).trans_eq hξ_compl) zero_le
        have hle1 : ξ E ≤ ξ (E ∩ A₂) := by
          calc ξ E = ξ ((E ∩ A₂) ∪ (E ∩ A₁) ∪ (E ∩ (A₁ ∪ A₂)ᶜ)) := by rw [← hdecomp]
            _ ≤ ξ ((E ∩ A₂) ∪ (E ∩ A₁)) + ξ (E ∩ (A₁ ∪ A₂)ᶜ) := measure_union_le _ _
            _ ≤ ξ (E ∩ A₂) + ξ (E ∩ A₁) + ξ (E ∩ (A₁ ∪ A₂)ᶜ) := by
                gcongr
                exact measure_union_le _ _
            _ = ξ (E ∩ A₂) := by rw [h0_1, h0_c, add_zero, add_zero]
        exact le_antisymm hle1 (measure_mono inter_subset_left)
      conv_lhs => rw [hξ_eq]
    · have h0' : ξ.restrict A₁ univ ≠ 0 := mt h1_iff.mpr h0
      rw [Set.indicator_of_notMem h0, Set.indicator_of_notMem h0', zero_mul]
  rw [lintegral_congr_ae hcongr_ae]
  let f₁ : Measure (Set.Ioi (0 : ℝ) × ℝ) → ℝ≥0∞ :=
    {η : Measure (Set.Ioi (0 : ℝ) × ℝ) | η univ = 0}.indicator 1
  let f₂ : Measure (Set.Ioi (0 : ℝ) × ℝ) → ℝ≥0∞ :=
    fun η ↦ ENNReal.ofReal (u ^ ⌊(recordValueMeasureLoc η univ).toNNReal⌋₊)
  have hf₁ : Measurable f₁ :=
    measurable_const.indicator
      (measurableSet_eq_fun (Measure.measurable_coe MeasurableSet.univ) measurable_const)
  have hf₂ : Measurable f₂ :=
    ENNReal.measurable_ofReal.comp (Measurable.of_discrete.comp
      (Nat.measurable_floor.comp (ENNReal.measurable_toNNReal.comp
        ((Measure.measurable_coe MeasurableSet.univ).comp measurable_recordValueMeasureLoc))))
  have hind_f : IndepFun (fun ξ ↦ f₁ (ξ.restrict A₁)) (fun ξ ↦ f₂ (ξ.restrict A₂))
      Λ_box.finitePoissonLawOf := hind.comp hf₁ hf₂
  have hm₁ : Measurable fun ξ : Measure (Set.Ioi (0 : ℝ) × ℝ) ↦ ξ.restrict A₁ :=
    Measure.measurable_of_measurable_coe _ fun E hE ↦ by
      simp_rw [Measure.restrict_apply hE]
      exact Measure.measurable_coe (hE.inter hA₁)
  have hm₂ : Measurable fun ξ : Measure (Set.Ioi (0 : ℝ) × ℝ) ↦ ξ.restrict A₂ :=
    Measure.measurable_of_measurable_coe _ fun E hE ↦ by
      simp_rw [Measure.restrict_apply hE]
      exact Measure.measurable_coe (hE.inter hA₂)
  have hmul :
      ∫⁻ ξ, f₁ (ξ.restrict A₁) * f₂ (ξ.restrict A₂) ∂Λ_box.finitePoissonLawOf =
        (∫⁻ ξ, f₁ (ξ.restrict A₁) ∂Λ_box.finitePoissonLawOf) *
        (∫⁻ ξ, f₂ (ξ.restrict A₂) ∂Λ_box.finitePoissonLawOf) := by
    let G₁ : Measure (Set.Ioi (0 : ℝ) × ℝ) → ℝ≥0∞ := f₁ ∘ fun ξ ↦ ξ.restrict A₁
    let G₂ : Measure (Set.Ioi (0 : ℝ) × ℝ) → ℝ≥0∞ := f₂ ∘ fun ξ ↦ ξ.restrict A₂
    have hG₁ : Measurable G₁ := hf₁.comp hm₁
    have hG₂ : Measurable G₂ := hf₂.comp hm₂
    have hprod := (indepFun_iff_map_prod_eq_prod_map_map hG₁.aemeasurable hG₂.aemeasurable).mp
      hind_f
    calc ∫⁻ ξ, G₁ ξ * G₂ ξ ∂Λ_box.finitePoissonLawOf
        = ∫⁻ p : ℝ≥0∞ × ℝ≥0∞, p.1 * p.2
            ∂Λ_box.finitePoissonLawOf.map (fun ξ ↦ (G₁ ξ, G₂ ξ)) :=
          (lintegral_map (f := fun p : ℝ≥0∞ × ℝ≥0∞ ↦ p.1 * p.2)
            (measurable_fst.mul measurable_snd) (hG₁.prodMk hG₂)).symm
      _ = ∫⁻ p : ℝ≥0∞ × ℝ≥0∞, p.1 * p.2
            ∂(Λ_box.finitePoissonLawOf.map G₁).prod (Λ_box.finitePoissonLawOf.map G₂) := by
          rw [hprod]
      _ = (∫⁻ y, y ∂Λ_box.finitePoissonLawOf.map G₁) *
          (∫⁻ z, z ∂Λ_box.finitePoissonLawOf.map G₂) :=
          lintegral_prod_mul measurable_id.aemeasurable measurable_id.aemeasurable
      _ = (∫⁻ ξ, G₁ ξ ∂Λ_box.finitePoissonLawOf) *
          (∫⁻ ξ, G₂ ξ ∂Λ_box.finitePoissonLawOf) := by
          rw [lintegral_map (f := fun y : ℝ≥0∞ ↦ y) measurable_id hG₁,
            lintegral_map (f := fun z : ℝ≥0∞ ↦ z) measurable_id hG₂]
  rw [hmul]
  have hfactor1 : ∫⁻ ξ, f₁ (ξ.restrict A₁) ∂Λ_box.finitePoissonLawOf =
      ENNReal.ofReal (Real.exp (-((x : ℝ) * Δ))) := by
    have hset : {ξ : Measure (Set.Ioi (0 : ℝ) × ℝ) | ξ.restrict A₁ univ = 0} =
        {ξ | ξ A₁ = 0} := by
      ext ξ; simp
    have hmeas_set : MeasurableSet {ξ : Measure (Set.Ioi (0 : ℝ) × ℝ) | ξ A₁ = 0} :=
      measurableSet_eq_fun (Measure.measurable_coe hA₁) measurable_const
    have hind_eq : (fun ξ : Measure (Set.Ioi (0 : ℝ) × ℝ) ↦ f₁ (ξ.restrict A₁)) =
        {ξ | ξ A₁ = 0}.indicator 1 := by
      funext ξ; simp only [f₁, ← hset]; rfl
    rw [hind_eq, lintegral_indicator_one hmeas_set]
    have hΛ₁ : Λ_box A₁ = ENNReal.ofReal ((x : ℝ) * Δ) := by
      rw [show A₁ = Iio x ×ˢ Ioc a b from rfl, Measure.prod_prod,
        Measure.restrict_apply measurableSet_Iio, Measure.restrict_apply measurableSet_Ioc,
        inter_eq_left.mpr (Iio_subset_Iio hxs.le), inter_self,
        timeLebesgue_Iio, expValueMeasure_Ioc hab.le, ← ENNReal.ofReal_mul x.property.le]
    have hlaw := hP_box.hasLaw hA₁ (by rw [hΛ₁]; exact ENNReal.ofReal_lt_top)
    have h1 := hlaw.measure_eq (p := fun y : ℝ≥0∞ ↦ y = 0) (measurableSet_singleton 0)
    rw [show ({y : ℝ≥0∞ | y = 0} : Set ℝ≥0∞) = {0} from rfl,
      Measure.map_apply Measurable.of_discrete (measurableSet_singleton 0)] at h1
    have hpre : (Nat.cast : ℕ → ℝ≥0∞) ⁻¹' {0} = {0} := by ext k; simp
    rw [hpre, poissonMeasure_singleton] at h1
    have hrate : ((Λ_box A₁).toNNReal : ℝ) = (x : ℝ) * Δ := by
      change (Λ_box A₁).toReal = (x : ℝ) * Δ
      rw [hΛ₁, ENNReal.toReal_ofReal (mul_nonneg x.property.le hΔ.le)]
    rw [hrate, pow_zero, mul_one, Nat.factorial_zero, Nat.cast_one, div_one] at h1
    exact h1
  have hfactor2 : ∫⁻ ξ, f₂ (ξ.restrict A₂) ∂Λ_box.finitePoissonLawOf =
      ∑' k : ℕ, ENNReal.ofReal (Real.exp (-(((s : ℝ) - (x : ℝ)) * Δ)) *
        (((s : ℝ) - (x : ℝ)) * Δ) ^ k / (k ! : ℝ) * Ring.multichoose u k) := by
    let shift : Set.Ioi (0 : ℝ) → Set.Ioi (0 : ℝ) :=
      fun t ↦ ⟨(t : ℝ) + (x : ℝ), add_pos t.property x.property⟩
    have hshift_strict : StrictMono shift := fun t₁ t₂ h ↦ by
      change (t₁ : ℝ) + (x : ℝ) < (t₂ : ℝ) + (x : ℝ); linarith [show (t₁ : ℝ) < t₂ from h]
    have hshift_meas : Measurable shift := (measurable_subtypeVal.add measurable_const).subtype_mk
    let s' : Set.Ioi (0 : ℝ) := ⟨(s : ℝ) - (x : ℝ), hsx⟩
    let Λ' : Measure (Set.Ioi (0 : ℝ) × ℝ) :=
      (timeLebesgue.restrict (Iio s')).prod (expValueMeasure.restrict (Ioc a b))
    have hΛ'_fin : IsFiniteMeasure Λ' := by
      refine ⟨?_⟩
      rw [← univ_prod_univ, Measure.prod_prod, Measure.restrict_apply_univ,
        Measure.restrict_apply_univ, timeLebesgue_Iio, expValueMeasure_Ioc hab.le]
      exact ENNReal.mul_lt_top ENNReal.ofReal_lt_top ENNReal.ofReal_lt_top
    have hmap_t : (timeLebesgue.restrict (Iio s')).map shift = timeLebesgue.restrict (Ioo x s) := by
      ext E hE
      rw [Measure.map_apply hshift_meas hE, Measure.restrict_apply (hshift_meas hE),
        Measure.restrict_apply hE, timeLebesgue_apply, timeLebesgue_apply]
      have himg : (Subtype.val : Set.Ioi (0 : ℝ) → ℝ) '' (shift ⁻¹' E ∩ Iio s') =
          (fun y : ℝ ↦ y + (x : ℝ)) ⁻¹'
            ((Subtype.val : Set.Ioi (0 : ℝ) → ℝ) '' (E ∩ Ioo x s)) := by
        ext y
        simp only [mem_image, mem_inter_iff, mem_preimage, mem_Iio, mem_Ioo, Subtype.exists]
        constructor
        · rintro ⟨t, ht, ⟨htE, hts'⟩, rfl⟩
          have ht0 : 0 < t := ht
          refine ⟨t + (x : ℝ), add_pos ht0 x.property, ⟨htE, ?_, ?_⟩, rfl⟩
          · change (x : ℝ) < t + (x : ℝ); linarith
          · change t + (x : ℝ) < (s : ℝ); linarith [show t < (s : ℝ) - (x : ℝ) from hts']
        · rintro ⟨w, hw, ⟨hwE, hxw, hws⟩, hwy⟩
          have hypos : 0 < y := by
            have : (x : ℝ) < y + (x : ℝ) := hwy.symm ▸ hxw
            linarith
          refine ⟨y, hypos, ⟨?_, ?_⟩, rfl⟩
          · have hsub : shift ⟨y, hypos⟩ = ⟨w, hw⟩ := Subtype.ext hwy.symm
            rwa [hsub]
          · change y < (s : ℝ) - (x : ℝ)
            have : y + (x : ℝ) < (s : ℝ) := hwy.symm ▸ hws
            linarith
      rw [himg, measure_preimage_add_right]
    have hIoo_eq_Ico : timeLebesgue.restrict (Ioo x s) = timeLebesgue.restrict (Ico x s) := by
      refine Measure.restrict_congr_set ?_
      rw [ae_eq_set]
      have h1 : (Ioo x s : Set (Set.Ioi (0 : ℝ))) \ Ico x s = ∅ :=
        sdiff_eq_empty.mpr Ioo_subset_Ico_self
      have h2 : (Ico x s : Set (Set.Ioi (0 : ℝ))) \ Ioo x s ⊆ {x} := by
        intro t ⟨⟨hxt, hts⟩, hnot⟩
        exact (eq_or_lt_of_le hxt).elim (fun h ↦ h.symm) (fun h ↦ absurd ⟨h, hts⟩ hnot)
      exact ⟨by rw [h1, measure_empty],
        le_antisymm ((measure_mono h2).trans_eq (measure_singleton x)) zero_le⟩
    have hΛ_map : Λ'.map (Prod.map shift id) = Λ_box.restrict A₂ := by
      have h1 : Λ'.map (Prod.map shift id) =
          ((timeLebesgue.restrict (Iio s')).map shift).prod
            ((expValueMeasure.restrict (Ioc a b)).map id) :=
        (Measure.map_prod_map _ _ hshift_meas measurable_id).symm
      rw [h1, hmap_t, hIoo_eq_Ico, Measure.map_id]
      change (timeLebesgue.restrict (Ico x s)).prod (expValueMeasure.restrict (Ioc a b)) =
        ((timeLebesgue.restrict (Iio s)).prod (expValueMeasure.restrict (Ioc a b))).restrict
          (Ico x s ×ˢ Ioc a b)
      rw [← Measure.prod_restrict, Measure.restrict_restrict measurableSet_Ico,
        Measure.restrict_restrict measurableSet_Ioc,
        inter_eq_left.mpr (Ico_subset_Iio_self), inter_self]
    have hPois_map : IsPoissonRandomMeasure Λ'.finitePoissonLawOf
        (fun ξ ↦ ξ.map (Prod.map shift id)) (Λ_box.restrict A₂) := by
      rw [← hΛ_map]
      have hP' : IsPoissonRandomMeasure Λ'.finitePoissonLawOf id Λ' :=
        isPoissonRandomMeasure_of_laplaceFunctional measurable_id fun f hf ↦
          Measure.laplaceFunctional_finitePoissonLawOf Λ' hf
      exact hP'.map (hshift_meas.prodMap measurable_id)
    have hPois_rest : IsPoissonRandomMeasure Λ_box.finitePoissonLawOf
        (fun ξ ↦ ξ.restrict A₂) (Λ_box.restrict A₂) :=
      hP_box.restrict hA₂
    have hlaw_eq2 : Λ_box.finitePoissonLawOf.map (fun ξ ↦ ξ.restrict A₂) =
        Λ'.finitePoissonLawOf.map (fun ξ ↦ ξ.map (Prod.map shift id)) :=
      hPois_rest.map_eq hPois_map
    rw [← lintegral_map hf₂ hm₂, hlaw_eq2,
      lintegral_map hf₂ (Measure.measurable_map _ (hshift_meas.prodMap measurable_id))]
    have hcongr2 : ∀ᵐ ξ ∂Λ'.finitePoissonLawOf,
        f₂ (ξ.map (Prod.map shift id)) = f₂ ξ := by
      have hfin_ae : ∀ᵐ ξ ∂Λ'.finitePoissonLawOf, IsFiniteMeasure ξ := by
        rw [Measure.finitePoissonLawOf_def]
        exact ae_isFiniteMeasure_finitePoissonLaw _ _
      filter_upwards [hfin_ae] with ξ _
      have hlf1 : IsLocallyFiniteMeasure ξ := inferInstance
      have hfin2 : IsFiniteMeasure (ξ.map (Prod.map shift id)) :=
        Measure.isFiniteMeasure_map ξ (Prod.map shift id)
      have hlf2 : IsLocallyFiniteMeasure (ξ.map (Prod.map shift id)) := inferInstance
      simp only [f₂, recordValueMeasureLoc_of_isLocallyFiniteMeasure,
        recordValueMeasure_map_strictMono ξ hshift_strict strictMono_id, Measure.map_id]
    rw [lintegral_congr_ae hcongr2]
    exact lintegral_finiteBox_record_pgf_zero hab s' hu0 hu1
  rw [hfactor1, hfactor2, ← ENNReal.tsum_mul_left]
  refine tsum_congr fun k ↦ ?_
  rw [← ENNReal.ofReal_mul (Real.exp_pos _).le]
  congr 1
  have hexp : Real.exp (-((x : ℝ) * Δ)) * Real.exp (-(((s : ℝ) - (x : ℝ)) * Δ)) =
      Real.exp (-((s : ℝ) * Δ)) := by
    rw [← Real.exp_add]; congr 1; ring
  calc Real.exp (-((x : ℝ) * Δ)) *
        (Real.exp (-(((s : ℝ) - (x : ℝ)) * Δ)) * (((s : ℝ) - (x : ℝ)) * Δ) ^ k / (k ! : ℝ) *
          Ring.multichoose u k)
      = (Real.exp (-((x : ℝ) * Δ)) * Real.exp (-(((s : ℝ) - (x : ℝ)) * Δ))) *
          (((s : ℝ) - (x : ℝ)) * Δ) ^ k / (k ! : ℝ) * Ring.multichoose u k := by ring
    _ = Real.exp (-((s : ℝ) * Δ)) * (((s : ℝ) - (x : ℝ)) * Δ) ^ k / (k ! : ℝ) *
          Ring.multichoose u k := by rw [hexp]


end FiniteBoxPGF

end ProbabilityTheory
