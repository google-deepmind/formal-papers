module

public import PaperLib.Probability.ExtremeValue.RecordPointProcess.PoissonRecordsMain

import Mathlib.Topology.Compactness.LocallyCompact
import TauCeti.MeasureTheory.Integral.Bind
import TauCeti.MeasureTheory.MeasurableSpace.CountablyGenerated
import TauCeti.MeasureTheory.Measure.IntegerValued.Atomic
import TauCeti.MeasureTheory.Measure.ProductKernel
import TauCeti.Probability.PointProcess.Poisson.Construction
import TauCeti.Probability.PointProcess.Poisson.IntegerValued
import TauCeti.Probability.PointProcess.Poisson.Laplace
import TauCeti.Probability.PointProcess.Poisson.LaplaceCharacterization
import TauCeti.Probability.RandomMeasure.Determination
import TauCeti.Probability.RandomMeasure.Law

/-!
# Cox-Mixture Record Invariance and Almost-Sure Box Regularity

This module proves Cox-process mixture invariance of planar record-value and record-time point
processes for random positive multipliers `c : Ω → ℝ≥0∞` (`0 < c ω < ∞` almost surely), together
with the almost-sure simplicity, absence of horizontal/vertical coordinate ties, and null box
frontier regularity properties required to apply the continuous mapping theorem on compact boxes
(`tendsto_integral_recordTimeBoxMeasure_of_vague` and
`tendsto_integral_recordValueBoxMeasure_of_vague`).

## Main declarations

- `ProbabilityTheory.isPoissonRandomMeasure_recordValueMeasureLoc_of_isCoxProcess`,
  `ProbabilityTheory.isPoissonRandomMeasure_recordTimeMeasureLoc_of_isCoxProcess`: for any directed
  Cox process `(N, fun ω ↦ c ω • canonicalRecordIntensity)` with `0 < c ω < ∞` almost surely,
  `recordValueMeasureLoc ∘ N` is a unit-rate Poisson random measure on `ℝ` (`volume`) and
  `recordTimeMeasureLoc ∘ N` is a Poisson random measure on `(0, ∞)` with intensity
  `invTimeMeasure` (`t⁻¹ dt`), independent of the law of `c`.
- `ProbabilityTheory.ae_frontier_recordBox_eq_zero_canonicalRecordIntensity`,
  `ProbabilityTheory.ae_simple_and_distinct_coords_canonicalRecordIntensity`,
  `ProbabilityTheory.ae_box_regularity_of_isCoxProcess`: almost-sure simplicity, absence of
  horizontal/vertical coordinate ties, and null box frontiers for canonical Poisson and Cox planar
  point processes.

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

/-! ### Cox-mixture record invariance via Markov-kernel realization -/

section CoxMixtureInvariance

private noncomputable def scaledCanonicalKernel :
    Kernel ℝ≥0∞ (Measure (Set.Ioi (0 : ℝ) × ℝ)) :=
  { toFun := fun c ↦
      if hc : c ≠ ∞ then
        @Measure.poissonLaw _ _ (c • canonicalRecordIntensity)
          (sigmaFinite_smul_canonicalRecordIntensity hc)
      else Measure.dirac 0
    measurable' := by
      let X := Set.Ioi (0 : ℝ) × ℝ
      let A : ℕ → Set X := disjointed (spanningSets canonicalRecordIntensity)
      let pieceMeas (n : ℕ) (c : ℝ≥0∞) : Measure X :=
        if c ≠ ∞ then c • canonicalRecordIntensity.restrict (A n) else 0
      have hpiece_meas (n : ℕ) : Measurable (pieceMeas n) := by
        refine Measurable.ite (measurableSet_singleton ∞).compl ?_ measurable_const
        refine Measure.measurable_of_measurable_coe _ fun s _ ↦ ?_
        simp_rw [smul_apply, smul_eq_mul]
        exact measurable_id.mul measurable_const
      let pieceLaw (n : ℕ) (c : ℝ≥0∞) : ProbabilityMeasure (Measure X) :=
        ⟨(pieceMeas n c).finitePoissonLawOf, inferInstance⟩
      have hpieceLaw_meas (n : ℕ) : Measurable (pieceLaw n) :=
        (Measure.measurable_finitePoissonLawOf.comp (hpiece_meas n)).subtype_mk
      let seqLaw (c : ℝ≥0∞) : Measure (ℕ → Measure X) :=
        Measure.infinitePi fun n : ℕ ↦ (pieceLaw n c : Measure (Measure X))
      have hseqLaw_meas : Measurable seqLaw :=
        TauCeti.MeasureTheory.measurable_infinitePi.comp (Measurable.of_eval hpieceLaw_meas)
      let sumLaw : ℝ≥0∞ → Measure (Measure X) := fun c ↦ (seqLaw c).map Measure.sum
      have hsumLaw_meas : Measurable sumLaw :=
        (Measure.measurable_map _ Measure.measurable_sum).comp hseqLaw_meas
      have heq_fn :
          (fun c : ℝ≥0∞ ↦
            if hc : c ≠ ∞ then
              @Measure.poissonLaw _ _ (c • canonicalRecordIntensity)
                (sigmaFinite_smul_canonicalRecordIntensity hc)
            else Measure.dirac 0) = sumLaw := by
        funext c
        by_cases hc : c ≠ ∞
        · rw [dite_eq_left_of_eq_true (eq_true hc)]
          let : SigmaFinite (c • canonicalRecordIntensity) :=
            sigmaFinite_smul_canonicalRecordIntensity hc
          have hmap_eq := Measure.map_eq_of_laplaceFunctional_eq
            (P := (c • canonicalRecordIntensity).poissonLaw) (Q := sumLaw c) (N := id) (M := id)
            measurable_id.aemeasurable measurable_id.aemeasurable fun f hf ↦ ?_
          · simpa only [Measure.map_id] using hmap_eq
          rw [Measure.laplaceFunctional_poissonLaw _ hf]
          dsimp only [sumLaw]
          rw [Measure.laplaceFunctional_map _ Measure.measurable_sum measurable_id hf]
          have hL_piece (n : ℕ) :
              (seqLaw c).laplaceFunctional (fun ξ ↦ ξ n) f =
                (ENNReal.expNeg (∫⁻ x, 1 - (ENNReal.expNeg (f x) : ℝ≥0∞)
                  ∂pieceMeas n c) : ℝ≥0∞) := by
            calc
              (seqLaw c).laplaceFunctional (fun ξ ↦ ξ n) f
                  = (pieceMeas n c).finitePoissonLawOf.laplaceFunctional id f := by
                    have hcomp := (measurePreserving_eval_infinitePi
                      (fun k : ℕ ↦ (pieceLaw k c : Measure (Measure X))) n).lintegral_comp
                      (Measure.measurable_expNeg_lintegral (N := id) measurable_id hf)
                    rw [Measure.laplaceFunctional_def, Measure.laplaceFunctional_def]
                    exact hcomp
              _ = _ := by
                    have hfin_piece : IsFiniteMeasure (pieceMeas n c) := ⟨by
                      have hp_eq : pieceMeas n c = c • canonicalRecordIntensity.restrict (A n) := by
                        change (if c ≠ ∞ then _ else _) = _
                        split_ifs
                        rfl
                      rw [hp_eq, smul_apply, smul_eq_mul,
                        Measure.restrict_apply MeasurableSet.univ, univ_inter]
                      exact ENNReal.mul_lt_top hc.lt_top
                        ((measure_mono (disjointed_subset _ n)).trans_lt
                          (measure_spanningSets_lt_top canonicalRecordIntensity n))⟩
                    exact Measure.laplaceFunctional_finitePoissonLawOf _ hf
          have hsum_lap := (iIndepFun_infinitePi (P := fun k : ℕ ↦
              (pieceLaw k c : Measure (Measure X)))
            (fun _ : ℕ ↦ measurable_id)).laplaceFunctional_sum_eq_expNeg
            (fun n ↦ measurable_pi_apply n) hf hL_piece
          have hsum_meas : Measure.sum (fun n : ℕ ↦ pieceMeas n c) =
              c • canonicalRecordIntensity := by
            ext s hs
            rw [Measure.sum_apply _ hs, smul_apply, smul_eq_mul]
            have hterm (n : ℕ) : pieceMeas n c s =
                c * canonicalRecordIntensity.poissonPiece n s := by
              change (if c ≠ ∞ then c • canonicalRecordIntensity.restrict (A n) else 0) s = _
              split_ifs
              rw [smul_apply, smul_eq_mul, Measure.poissonPiece_def]
            simp_rw [hterm, ENNReal.tsum_mul_left, ← Measure.sum_apply _ hs,
              Measure.sum_poissonPiece]
          rw [hsum_meas] at hsum_lap
          exact hsum_lap.symm
        · push Not at hc
          subst hc
          rw [dite_eq_right_of_eq_false (eq_false (not_not.mpr rfl))]
          dsimp only [sumLaw, seqLaw, pieceLaw, pieceMeas]
          simp only [ne_eq, not_true_eq_false, ↓reduceIte, Measure.finitePoissonLawOf_zero]
          change Measure.dirac 0 =
            (Measure.infinitePi fun _ : ℕ ↦ Measure.dirac (0 : Measure X)).map Measure.sum
          rw [Measure.infinitePi_dirac, Measure.map_dirac' Measure.measurable_sum]
          simp
      rw [heq_fn]
      exact hsumLaw_meas }

private instance instIsMarkovKernelScaledCanonicalKernel :
    IsMarkovKernel scaledCanonicalKernel := ⟨fun c ↦ by
  change IsProbabilityMeasure (if hc : c ≠ ∞ then _ else _)
  split_ifs with hc
  · let := sigmaFinite_smul_canonicalRecordIntensity hc
    infer_instance
  · infer_instance⟩

private lemma isCoxProcess_scaledCanonicalKernel {Ω : Type*} [MeasurableSpace Ω]
    {P : Measure Ω} [IsProbabilityMeasure P] {c : Ω → ℝ≥0∞}
    (hc_meas : Measurable c) (hctop : ∀ᵐ ω ∂P, c ω < ∞) :
    IsCoxProcess (P.compProd (scaledCanonicalKernel.comap c hc_meas))
      Prod.snd (fun p ↦ c p.1 • canonicalRecordIntensity) := by
  have hm_int : Measurable fun x : ℝ≥0∞ ↦ x • canonicalRecordIntensity :=
    Measure.measurable_of_measurable_coe _ fun s _ ↦ by
      simp_rw [smul_apply, smul_eq_mul]
      exact measurable_id.mul measurable_const
  refine isCoxProcess_iff.mpr ⟨inferInstance, measurable_snd, hm_int.comp (hc_meas.comp
    measurable_fst), fun h hh f hf ↦ ?_⟩
  have hmL : Measurable fun p : Ω × Measure (Set.Ioi (0 : ℝ) × ℝ) ↦
      h (c p.1 • canonicalRecordIntensity) *
        (ENNReal.expNeg (∫⁻ x, f x ∂p.2) : ℝ≥0∞) :=
    (hh.comp (hm_int.comp (hc_meas.comp measurable_fst))).mul (by fun_prop)
  have hmR : Measurable fun p : Ω × Measure (Set.Ioi (0 : ℝ) × ℝ) ↦
      h (c p.1 • canonicalRecordIntensity) *
        (ENNReal.expNeg (∫⁻ x, 1 - (ENNReal.expNeg (f x) : ℝ≥0∞)
          ∂(c p.1 • canonicalRecordIntensity)) : ℝ≥0∞) :=
    (hh.comp (hm_int.comp (hc_meas.comp measurable_fst))).mul
      (Measure.measurable_expNeg_lintegral (hm_int.comp (hc_meas.comp measurable_fst))
        (by fun_prop))
  rw [Measure.lintegral_compProd hmL, Measure.lintegral_compProd hmR]
  refine lintegral_congr_ae (hctop.mono fun ω hω ↦ ?_)
  dsimp only
  have hc_ne : c ω ≠ ∞ := hω.ne
  let : SigmaFinite (c ω • canonicalRecordIntensity) :=
    sigmaFinite_smul_canonicalRecordIntensity hc_ne
  have hexp_meas : Measurable fun b : Measure (Set.Ioi (0 : ℝ) × ℝ) ↦
      (ENNReal.expNeg (∫⁻ x, f x ∂b) : ℝ≥0∞) :=
    Measure.measurable_expNeg_lintegral (N := id) measurable_id hf
  rw [lintegral_const_mul _ hexp_meas, Kernel.comap_apply]
  have hker : scaledCanonicalKernel (c ω) = (c ω • canonicalRecordIntensity).poissonLaw := by
    change (if hc : c ω ≠ ∞ then _ else _) = _
    rw [dite_eq_left_of_eq_true (eq_true hc_ne)]
  rw [hker]
  have hlap := Measure.laplaceFunctional_poissonLaw (c ω • canonicalRecordIntensity) hf
  rw [Measure.laplaceFunctional_def] at hlap
  dsimp only [id_eq] at hlap
  rw [hlap, lintegral_const, measure_univ, mul_one]

private lemma map_eq_snd_compProd_scaledCanonicalKernel {Ω : Type*} [MeasurableSpace Ω]
    {P : Measure Ω} {N : Ω → Measure (Set.Ioi (0 : ℝ) × ℝ)} {c : Ω → ℝ≥0∞}
    (hc_meas : Measurable c) (hc_lt_top : ∀ᵐ ω ∂P, c ω < ∞)
    (hCox : IsCoxProcess P N (fun ω ↦ c ω • canonicalRecordIntensity)) :
    P.map N = (P.compProd (scaledCanonicalKernel.comap c hc_meas)).map Prod.snd := by
  let := hCox.isProbabilityMeasure
  let Q := P.compProd (scaledCanonicalKernel.comap c hc_meas)
  have hCox_Q := isCoxProcess_scaledCanonicalKernel hc_meas hc_lt_top
  have hm_int : Measurable fun x : ℝ≥0∞ ↦ x • canonicalRecordIntensity :=
    Measure.measurable_of_measurable_coe _ fun s _ ↦ by
      simp_rw [smul_apply, smul_eq_mul]
      exact measurable_id.mul measurable_const
  have hlaw_int : P.map (fun ω ↦ c ω • canonicalRecordIntensity) =
      Q.map (fun p ↦ c p.1 • canonicalRecordIntensity) := by
    have hcomp : (fun p : Ω × Measure (Set.Ioi (0 : ℝ) × ℝ) ↦ c p.1 • canonicalRecordIntensity) =
        ((fun x ↦ x • canonicalRecordIntensity) ∘ c) ∘ Prod.fst := rfl
    have hfst : Q.map Prod.fst = P := Measure.fst_compProd P _
    rw [hcomp, ← Measure.map_map (hm_int.comp hc_meas) measurable_fst, hfst]
    rfl
  exact hCox.map_eq_of_map_eq hCox_Q hlaw_int

/-- **Cox-mixture record-value invariance theorem.** Let
`(N, fun ω ↦ c ω • canonicalRecordIntensity)` be a directed Cox process under `P`, where the random
multiplier `c : Ω → ℝ≥0∞` satisfies `0 < c ω` and `c ω < ∞` `P`-almost surely. Then
`recordValueMeasureLoc ∘ N` is a unit-rate homogeneous Poisson random measure on `ℝ` (intensity
`volume`), independent of the law of `c`. -/
theorem isPoissonRandomMeasure_recordValueMeasureLoc_of_isCoxProcess {Ω : Type*}
    [MeasurableSpace Ω] {P : Measure Ω}
    {N : Ω → Measure (Set.Ioi (0 : ℝ) × ℝ)} {c : Ω → ℝ≥0∞}
    (hc_meas : Measurable c) (hc_pos : ∀ᵐ ω ∂P, 0 < c ω) (hc_lt_top : ∀ᵐ ω ∂P, c ω < ∞)
    (hCox : IsCoxProcess P N (fun ω ↦ c ω • canonicalRecordIntensity)) :
    IsPoissonRandomMeasure P (fun ω ↦ recordValueMeasureLoc (N ω)) volume := by
  let := hCox.isProbabilityMeasure
  let Q := P.compProd (scaledCanonicalKernel.comap c hc_meas)
  have hlaw_N : P.map N = Q.map Prod.snd :=
    map_eq_snd_compProd_scaledCanonicalKernel hc_meas hc_lt_top hCox
  have hPRM_Q : IsPoissonRandomMeasure Q (fun p ↦ recordValueMeasureLoc p.2) volume := by
    refine isPoissonRandomMeasure_of_laplaceFunctional
      (measurable_recordValueMeasureLoc.comp measurable_snd) fun f hf ↦ ?_
    rw [Measure.laplaceFunctional_def]
    have hm_integrand : Measurable fun p : Ω × Measure (Set.Ioi (0 : ℝ) × ℝ) ↦
        (ENNReal.expNeg (∫⁻ z, f z ∂recordValueMeasureLoc p.2) : ℝ≥0∞) :=
      Measure.measurable_expNeg_lintegral (measurable_recordValueMeasureLoc.comp measurable_snd) hf
    rw [Measure.lintegral_compProd hm_integrand]
    have hae : ∀ᵐ ω ∂P,
        (∫⁻ ξ, (ENNReal.expNeg (∫⁻ z, f z ∂recordValueMeasureLoc ξ) : ℝ≥0∞)
          ∂(scaledCanonicalKernel.comap c hc_meas) ω) =
        (ENNReal.expNeg
          (∫⁻ z, 1 - (ENNReal.expNeg (f z) : ℝ≥0∞) ∂(volume : Measure ℝ)) : ℝ≥0∞) := by
      filter_upwards [hc_pos, hc_lt_top] with ω hpos hlt
      have hc0 : c ω ≠ 0 := hpos.ne'
      have hctop : c ω ≠ ∞ := hlt.ne
      let : SigmaFinite (c ω • canonicalRecordIntensity) :=
        sigmaFinite_smul_canonicalRecordIntensity hctop
      rw [Kernel.comap_apply]
      have hker : scaledCanonicalKernel (c ω) = (c ω • canonicalRecordIntensity).poissonLaw := by
        change (if hc : c ω ≠ ∞ then _ else _) = _
        rw [dite_eq_left_of_eq_true (eq_true hctop)]
      rw [hker]
      have hP_c : IsPoissonRandomMeasure (c ω • canonicalRecordIntensity).poissonLaw id
          (c ω • canonicalRecordIntensity) :=
        isPoissonRandomMeasure_of_laplaceFunctional measurable_id fun g hg ↦
          Measure.laplaceFunctional_poissonLaw _ hg
      have hV_c := isPoissonRandomMeasure_recordValueMeasureLoc_smul hc0 hctop hP_c
      simpa only [Measure.laplaceFunctional_def, id_eq] using hV_c.laplaceFunctional_eq_expNeg hf
    rw [lintegral_congr_ae hae, lintegral_const, measure_univ, mul_one]
  refine hPRM_Q.of_identDistrib (measurable_recordValueMeasureLoc.comp hCox.measurable_left) ?_
  refine ⟨(measurable_recordValueMeasureLoc.comp measurable_snd).aemeasurable,
    (measurable_recordValueMeasureLoc.comp hCox.measurable_left).aemeasurable, ?_⟩
  change Q.map (recordValueMeasureLoc ∘ Prod.snd) = P.map (recordValueMeasureLoc ∘ N)
  rw [← Measure.map_map measurable_recordValueMeasureLoc measurable_snd,
    ← Measure.map_map measurable_recordValueMeasureLoc hCox.measurable_left, hlaw_N]

/-- **Cox-mixture record-time invariance theorem.** Let
`(N, fun ω ↦ c ω • canonicalRecordIntensity)` be a directed Cox process under `P`, where the random
multiplier `c : Ω → ℝ≥0∞` satisfies `0 < c ω` and `c ω < ∞` `P`-almost surely. Then
`recordTimeMeasureLoc ∘ N` is a Poisson random measure on `(0, ∞)` with logarithmic intensity
`invTimeMeasure` (`t⁻¹ dt`), independent of the law of `c`. -/
theorem isPoissonRandomMeasure_recordTimeMeasureLoc_of_isCoxProcess {Ω : Type*}
    [MeasurableSpace Ω] {P : Measure Ω}
    {N : Ω → Measure (Set.Ioi (0 : ℝ) × ℝ)} {c : Ω → ℝ≥0∞}
    (hc_meas : Measurable c) (hc_pos : ∀ᵐ ω ∂P, 0 < c ω) (hc_lt_top : ∀ᵐ ω ∂P, c ω < ∞)
    (hCox : IsCoxProcess P N (fun ω ↦ c ω • canonicalRecordIntensity)) :
    IsPoissonRandomMeasure P (fun ω ↦ recordTimeMeasureLoc (N ω)) invTimeMeasure := by
  let := hCox.isProbabilityMeasure
  let Q := P.compProd (scaledCanonicalKernel.comap c hc_meas)
  have hlaw_N : P.map N = Q.map Prod.snd :=
    map_eq_snd_compProd_scaledCanonicalKernel hc_meas hc_lt_top hCox
  have hPRM_Q : IsPoissonRandomMeasure Q (fun p ↦ recordTimeMeasureLoc p.2) invTimeMeasure := by
    refine isPoissonRandomMeasure_of_laplaceFunctional
      (measurable_recordTimeMeasureLoc.comp measurable_snd) fun f hf ↦ ?_
    rw [Measure.laplaceFunctional_def]
    have hm_integrand : Measurable fun p : Ω × Measure (Set.Ioi (0 : ℝ) × ℝ) ↦
        (ENNReal.expNeg (∫⁻ t, f t ∂recordTimeMeasureLoc p.2) : ℝ≥0∞) :=
      Measure.measurable_expNeg_lintegral (measurable_recordTimeMeasureLoc.comp measurable_snd) hf
    rw [Measure.lintegral_compProd hm_integrand]
    have hae : ∀ᵐ ω ∂P,
        (∫⁻ ξ, (ENNReal.expNeg (∫⁻ t, f t ∂recordTimeMeasureLoc ξ) : ℝ≥0∞)
          ∂(scaledCanonicalKernel.comap c hc_meas) ω) =
        (ENNReal.expNeg (∫⁻ t, 1 - (ENNReal.expNeg (f t) : ℝ≥0∞) ∂invTimeMeasure) : ℝ≥0∞) := by
      filter_upwards [hc_pos, hc_lt_top] with ω hpos hlt
      have hc0 : c ω ≠ 0 := hpos.ne'
      have hctop : c ω ≠ ∞ := hlt.ne
      let : SigmaFinite (c ω • canonicalRecordIntensity) :=
        sigmaFinite_smul_canonicalRecordIntensity hctop
      rw [Kernel.comap_apply]
      have hker : scaledCanonicalKernel (c ω) = (c ω • canonicalRecordIntensity).poissonLaw := by
        change (if hc : c ω ≠ ∞ then _ else _) = _
        rw [dite_eq_left_of_eq_true (eq_true hctop)]
      rw [hker]
      have hP_c : IsPoissonRandomMeasure (c ω • canonicalRecordIntensity).poissonLaw id
          (c ω • canonicalRecordIntensity) :=
        isPoissonRandomMeasure_of_laplaceFunctional measurable_id fun g hg ↦
          Measure.laplaceFunctional_poissonLaw _ hg
      have hT_c := isPoissonRandomMeasure_recordTimeMeasureLoc_smul hc0 hctop hP_c
      simpa only [Measure.laplaceFunctional_def, id_eq] using hT_c.laplaceFunctional_eq_expNeg hf
    rw [lintegral_congr_ae hae, lintegral_const, measure_univ, mul_one]
  refine hPRM_Q.of_identDistrib (measurable_recordTimeMeasureLoc.comp hCox.measurable_left) ?_
  refine ⟨(measurable_recordTimeMeasureLoc.comp measurable_snd).aemeasurable,
    (measurable_recordTimeMeasureLoc.comp hCox.measurable_left).aemeasurable, ?_⟩
  change Q.map (recordTimeMeasureLoc ∘ Prod.snd) = P.map (recordTimeMeasureLoc ∘ N)
  rw [← Measure.map_map measurable_recordTimeMeasureLoc measurable_snd,
    ← Measure.map_map measurable_recordTimeMeasureLoc hCox.measurable_left, hlaw_N]

end CoxMixtureInvariance

/-! ### Almost-sure simplicity, no-ties, and null-frontier regularity for CMT -/

section BoxRegularityForCMT

private lemma isCompact_Icc_Ioi (a b : Set.Ioi (0 : ℝ)) : IsCompact (Icc a b) := by
  refine Topology.IsInducing.subtypeVal.isCompact_iff.mpr ?_
  have himg : (Subtype.val : Set.Ioi (0 : ℝ) → ℝ) '' Icc a b = Icc (a : ℝ) (b : ℝ) := by
    ext x
    simp only [mem_image, mem_Icc, Subtype.exists]
    exact ⟨fun ⟨y, _, hy, hyx⟩ ↦ hyx ▸ hy, fun hx ↦ ⟨x, lt_of_lt_of_le a.property hx.1, hx, rfl⟩⟩
  rw [himg]
  exact isCompact_Icc

private lemma canonicalRecordIntensity_frontier_recordBox (t₀ T : Set.Ioi (0 : ℝ)) (a M : ℝ) :
    canonicalRecordIntensity (frontier (recordBox t₀ T a M)) = 0 := by
  have hsub : frontier (recordBox t₀ T a M) ⊆
      (({t₀} : Set (Set.Ioi (0 : ℝ))) ×ˢ univ) ∪
      (({T} : Set (Set.Ioi (0 : ℝ))) ×ˢ univ) ∪
      (univ ×ˢ ({a} : Set ℝ)) ∪
      (univ ×ˢ ({M} : Set ℝ)) := by
    intro ⟨t, z⟩ hfr
    rw [recordBox_def, frontier_prod_eq, mem_union] at hfr
    have hfr_Icc_Ioi (u v : Set.Ioi (0 : ℝ)) : frontier (Icc u v) ⊆ {u, v} := by
      intro s hs
      rw [frontier, (isCompact_Icc_Ioi u v).isClosed.closure_eq] at hs
      rcases hs with ⟨⟨hus, hsv⟩, hnotint⟩
      by_contra hne
      simp only [mem_insert_iff, mem_singleton_iff, not_or] at hne
      have hne1 : u ≠ s := Ne.symm hne.1
      have hlt1 : (u : ℝ) < (s : ℝ) := lt_of_le_of_ne hus (Subtype.coe_ne_coe.mpr hne1)
      have hlt2 : (s : ℝ) < (v : ℝ) := lt_of_le_of_ne hsv (Subtype.coe_ne_coe.mpr hne.2)
      have hopen : IsOpen (Ioo u v) := isOpen_Ioo
      exact hnotint (interior_maximal Ioo_subset_Icc_self hopen ⟨hlt1, hlt2⟩)
    have hfr_Icc_R : frontier (Icc a M) ⊆ {a, M} := by
      intro x hx
      rw [frontier, isClosed_Icc.closure_eq, interior_Icc] at hx
      rcases hx with ⟨⟨hax, hxM⟩, hnot⟩
      by_contra hne
      simp only [mem_insert_iff, mem_singleton_iff, not_or] at hne
      exact hnot ⟨lt_of_le_of_ne hax (Ne.symm hne.1), lt_of_le_of_ne hxM hne.2⟩
    rcases hfr with ⟨_, hz_fr⟩ | ⟨ht_fr, _⟩
    · rcases hfr_Icc_R hz_fr with rfl | rfl
      · exact Or.inl (Or.inr ⟨trivial, rfl⟩)
      · exact Or.inr ⟨trivial, rfl⟩
    · rcases hfr_Icc_Ioi t₀ T ht_fr with rfl | rfl
      · exact Or.inl (Or.inl (Or.inl ⟨rfl, trivial⟩))
      · exact Or.inl (Or.inl (Or.inr ⟨rfl, trivial⟩))
  have hnull_v (t : Set.Ioi (0 : ℝ)) : canonicalRecordIntensity ({t} ×ˢ univ) = 0 := by
    rw [canonicalRecordIntensity_def, Measure.prod_prod, measure_singleton, zero_mul]
  have hnull_h (z : ℝ) : canonicalRecordIntensity (univ ×ˢ {z}) = 0 := by
    rw [canonicalRecordIntensity_def, Measure.prod_prod, measure_singleton, mul_zero]
  refine le_antisymm ((measure_mono hsub).trans ?_) zero_le
  calc
    canonicalRecordIntensity
        (((({t₀} ×ˢ univ) ∪ ({T} ×ˢ univ)) ∪ (univ ×ˢ {a})) ∪ (univ ×ˢ {M}))
        ≤ canonicalRecordIntensity ((({t₀} ×ˢ univ) ∪ ({T} ×ˢ univ)) ∪ (univ ×ˢ {a})) +
            canonicalRecordIntensity (univ ×ˢ {M}) := measure_union_le _ _
    _ ≤ canonicalRecordIntensity (({t₀} ×ˢ univ) ∪ ({T} ×ˢ univ)) +
          canonicalRecordIntensity (univ ×ˢ {a}) +
          canonicalRecordIntensity (univ ×ˢ {M}) := add_le_add_left (measure_union_le _ _) _
    _ ≤ canonicalRecordIntensity ({t₀} ×ˢ univ) + canonicalRecordIntensity ({T} ×ˢ univ) +
          canonicalRecordIntensity (univ ×ˢ {a}) +
          canonicalRecordIntensity (univ ×ˢ {M}) :=
        add_le_add_left (add_le_add_left (measure_union_le _ _) _) _
    _ = 0 := by simp [hnull_v, hnull_h]

/-- **Null box frontier for canonical Poisson random measures.** For every compact box
`recordBox t₀ T a M`, a canonical planar Poisson random measure assigns zero mass to
`frontier (recordBox t₀ T a M)` almost surely. -/
theorem ae_frontier_recordBox_eq_zero_canonicalRecordIntensity {Ω : Type*} [MeasurableSpace Ω]
    {P : Measure Ω} {N : Ω → Measure (Set.Ioi (0 : ℝ) × ℝ)}
    (hN : IsPoissonRandomMeasure P N canonicalRecordIntensity)
    (t₀ T : Set.Ioi (0 : ℝ)) (a M : ℝ) :
    ∀ᵐ ω ∂P, N ω (frontier (recordBox t₀ T a M)) = 0 := by
  let := hN.isProbabilityMeasure
  have hnull := canonicalRecordIntensity_frontier_recordBox t₀ T a M
  have hmean : ∫⁻ ω, N ω (frontier (recordBox t₀ T a M)) ∂P = 0 := by
    have h1 := hN.lintegral_lintegral_eq
      (f := (frontier (recordBox t₀ T a M)).indicator (1 : Set.Ioi (0 : ℝ) × ℝ → ℝ≥0∞))
      (measurable_const.indicator isClosed_frontier.measurableSet)
    simpa only [lintegral_indicator_one isClosed_frontier.measurableSet, hnull] using h1
  exact (lintegral_eq_zero_iff
    ((Measure.measurable_coe isClosed_frontier.measurableSet).comp hN.measurable)).mp hmean

/-- **Almost-sure simplicity and pairwise distinct coordinates for canonical planar Poisson random
measures.** Almost every realization `N ω` of a canonical planar Poisson random measure is locally
finite, integer-valued, simple (`∀ p, N ω {p} ≤ 1`), and has no distinct atoms sharing a time or
value coordinate (`N ω {p} ≠ 0 → N ω {q} ≠ 0 → p ≠ q → p.1 ≠ q.1 ∧ p.2 ≠ q.2`). -/
theorem ae_simple_and_distinct_coords_canonicalRecordIntensity {Ω : Type*} [MeasurableSpace Ω]
    {P : Measure Ω} {N : Ω → Measure (Set.Ioi (0 : ℝ) × ℝ)}
    (hN : IsPoissonRandomMeasure P N canonicalRecordIntensity) :
    ∀ᵐ ω ∂P, IsLocallyFiniteMeasure (N ω) ∧ (N ω).IsIntegerValued ∧
      (∀ p, N ω {p} ≤ 1) ∧
      (∀ p q, N ω {p} ≠ 0 → N ω {q} ≠ 0 → p ≠ q → p.1 ≠ q.1 ∧ p.2 ≠ q.2) := by
  classical
  let := hN.isProbabilityMeasure
  let := locallyCompactSpace_Ioi_zero
  let := sigmaCompactSpace_Ioi_zero
  let K := CompactExhaustion.choice (Set.Ioi (0 : ℝ) × ℝ)
  let L_lf : Set (Measure (Set.Ioi (0 : ℝ) × ℝ)) := {ξ | IsLocallyFiniteMeasure ξ}
  have hL_lf : MeasurableSet L_lf := by
    have hEq : L_lf = ⋂ n : ℕ, {ξ | ξ (K n) < ∞} := by
      ext ξ; simp [L_lf, K.isLocallyFiniteMeasure_iff]
    rw [hEq]
    exact MeasurableSet.iInter fun n ↦
      measurableSet_lt (Measure.measurable_coe (K.isCompact n).measurableSet) measurable_const
  let D (n : ℕ) : Set (Set.Ioi (0 : ℝ) × ℝ) := disjointed (fun k ↦ (K k : Set _)) n
  have hD (n : ℕ) : MeasurableSet (D n) :=
    MeasurableSet.disjointed (fun k ↦ (K.isCompact k).measurableSet) n
  let κ (n : ℕ) :
      Kernel ((Set.Ioi (0 : ℝ) × ℝ) × Measure (Set.Ioi (0 : ℝ) × ℝ)) (Set.Ioi (0 : ℝ) × ℝ) :=
    { toFun := fun q ↦ if IsLocallyFiniteMeasure q.2 then q.2.restrict (D n) else 0
      measurable' := by
        refine Measurable.ite (measurable_snd hL_lf) ?_ measurable_const
        refine Measure.measurable_of_measurable_coe _ fun s hs ↦ ?_
        simp_rw [Measure.restrict_apply hs]
        exact (Measure.measurable_coe (hs.inter (hD n))).comp measurable_snd }
  have hκ_fin (n : ℕ) (q : (Set.Ioi (0 : ℝ) × ℝ) × Measure (Set.Ioi (0 : ℝ) × ℝ)) :
      IsFiniteMeasure (κ n q) := by
    change IsFiniteMeasure (if IsLocallyFiniteMeasure q.2 then q.2.restrict (D n) else 0)
    split_ifs with hlf
    · let : IsLocallyFiniteMeasure q.2 := hlf
      exact isFiniteMeasure_restrict.mpr
        ((measure_mono (disjointed_subset _ n)).trans_lt (K.isCompact n).measure_lt_top).ne
    · infer_instance
  let cross (p : Set.Ioi (0 : ℝ) × ℝ) : Set (Set.Ioi (0 : ℝ) × ℝ) :=
    ({p.1} ×ˢ univ) ∪ (univ ×ˢ {p.2})
  have hcross_meas (p : Set.Ioi (0 : ℝ) × ℝ) : MeasurableSet (cross p) :=
    ((measurableSet_singleton _).prod MeasurableSet.univ).union
      (MeasurableSet.univ.prod (measurableSet_singleton _))
  let E_cross :
      Set (((Set.Ioi (0 : ℝ) × ℝ) × Measure (Set.Ioi (0 : ℝ) × ℝ)) × (Set.Ioi (0 : ℝ) × ℝ)) :=
    {r | r.2.1 = r.1.1.1 ∨ r.2.2 = r.1.1.2}
  have hE_cross : MeasurableSet E_cross :=
    (measurableSet_eq_fun (measurable_fst.comp measurable_snd)
        (measurable_fst.comp (measurable_fst.comp measurable_fst))).union
      (measurableSet_eq_fun (measurable_snd.comp measurable_snd)
        (measurable_snd.comp (measurable_fst.comp measurable_fst)))
  have hmeas_eval : Measurable fun q : (Set.Ioi (0 : ℝ) × ℝ) × Measure (Set.Ioi (0 : ℝ) × ℝ) ↦
      if IsLocallyFiniteMeasure q.2 then q.2 (cross q.1) else 0 := by
    have heq : (fun q : (Set.Ioi (0 : ℝ) × ℝ) × Measure (Set.Ioi (0 : ℝ) × ℝ) ↦
          if IsLocallyFiniteMeasure q.2 then q.2 (cross q.1) else 0) =
        fun q ↦ ∑' n : ℕ, κ n q (Prod.mk q ⁻¹' E_cross) := by
      funext q
      by_cases hlf : IsLocallyFiniteMeasure q.2
      · simp only [hlf, ↓reduceIte]
        have hcov : cross q.1 = ⋃ n : ℕ, cross q.1 ∩ D n := by
          rw [← inter_iUnion, iUnion_disjointed, K.iUnion_eq, inter_univ]
        rw [hcov, measure_iUnion]
        · refine tsum_congr fun n ↦ ?_
          change q.2 (cross q.1 ∩ D n) =
            (if IsLocallyFiniteMeasure q.2 then q.2.restrict (D n) else 0) (Prod.mk q ⁻¹' E_cross)
          have hsec : Prod.mk q ⁻¹' E_cross = cross q.1 := by ext ⟨s, w⟩; simp [E_cross, cross]
          simp only [hlf, ↓reduceIte, hsec, Measure.restrict_apply (hcross_meas q.1)]
        · exact fun m n hmn ↦
            (disjoint_disjointed _ hmn).mono inter_subset_right inter_subset_right
        · exact fun n ↦ (hcross_meas q.1).inter (hD n)
      · simp only [hlf, ↓reduceIte]
        have hzero (n : ℕ) : κ n q (Prod.mk q ⁻¹' E_cross) = 0 := by
          change (if IsLocallyFiniteMeasure q.2 then q.2.restrict (D n) else 0) _ = 0
          simp [hlf]
        simp [hzero]
    rw [heq]
    exact Measurable.tsum fun n ↦
      Kernel.measurable_kernel_prodMk_left_of_finite hE_cross (hκ_fin n)
  let S_bad : Set ((Set.Ioi (0 : ℝ) × ℝ) × Measure (Set.Ioi (0 : ℝ) × ℝ)) :=
    {q | IsLocallyFiniteMeasure q.2 ∧ 1 < q.2 (cross q.1)}
  have hS_bad : MeasurableSet S_bad := by
    have hset : S_bad = {q | 1 < if IsLocallyFiniteMeasure q.2 then q.2 (cross q.1) else 0} := by
      ext q; by_cases hlf : IsLocallyFiniteMeasure q.2 <;> simp [S_bad, hlf]
    rw [hset]
    exact measurableSet_lt measurable_const hmeas_eval
  let g := S_bad.indicator (1 : (Set.Ioi (0 : ℝ) × ℝ) × Measure (Set.Ioi (0 : ℝ) × ℝ) → ℝ≥0∞)
  have hg : Measurable g := measurable_const.indicator hS_bad
  have hmecke_zero : ∫⁻ ω, ∫⁻ p, g (p, N ω) ∂N ω ∂P = 0 := by
    rw [hN.lintegral_mecke hg]
    refine lintegral_eq_zero_of_ae_eq_zero (ae_of_all _ fun p ↦ ?_)
    have hnull_p : canonicalRecordIntensity (cross p) = 0 := by
      refine le_antisymm ((measure_union_le _ _).trans ?_) zero_le
      rw [canonicalRecordIntensity_def, Measure.prod_prod, Measure.prod_prod,
        measure_singleton, measure_singleton, zero_mul, mul_zero, add_zero]
    have hae0 : ∀ᵐ ω ∂P, N ω (cross p) = 0 := by
      have h1 := hN.lintegral_lintegral_eq
        (f := (cross p).indicator (1 : Set.Ioi (0 : ℝ) × ℝ → ℝ≥0∞))
        (measurable_const.indicator (hcross_meas p))
      have hm0 : ∫⁻ ω, N ω (cross p) ∂P = 0 := by
        simpa only [lintegral_indicator_one (hcross_meas p), hnull_p] using h1
      exact (lintegral_eq_zero_iff
        ((Measure.measurable_coe (hcross_meas p)).comp hN.measurable)).mp hm0
    refine lintegral_eq_zero_of_ae_eq_zero ?_
    filter_upwards [hae0] with ω hω
    have hdir : Measure.dirac p (cross p) = 1 := by
      rw [Measure.dirac_apply' _ (hcross_meas p)]
      have hp_mem : p ∈ cross p := Or.inl ⟨rfl, trivial⟩
      simp [hp_mem]
    have hnot : (p, N ω + Measure.dirac p) ∉ S_bad := by
      intro ⟨_, hgt⟩
      rw [add_apply, hω, hdir, zero_add] at hgt
      exact lt_irrefl _ hgt
    simp [g, hnot]
  let κ₀ (n : ℕ) : Kernel (Measure (Set.Ioi (0 : ℝ) × ℝ)) (Set.Ioi (0 : ℝ) × ℝ) :=
    { toFun := fun ξ ↦ if IsLocallyFiniteMeasure ξ then ξ.restrict (D n) else 0
      measurable' := by
        refine Measurable.ite hL_lf ?_ measurable_const
        refine Measure.measurable_of_measurable_coe _ fun s hs ↦ ?_
        simp_rw [Measure.restrict_apply hs]
        exact Measure.measurable_coe (hs.inter (hD n)) }
  have hκ₀_fin (n : ℕ) (ξ : Measure (Set.Ioi (0 : ℝ) × ℝ)) : IsFiniteMeasure (κ₀ n ξ) := by
    change IsFiniteMeasure (if IsLocallyFiniteMeasure ξ then ξ.restrict (D n) else 0)
    split_ifs with hlf
    · let : IsLocallyFiniteMeasure ξ := hlf
      exact isFiniteMeasure_restrict.mpr
        ((measure_mono (disjointed_subset _ n)).trans_lt (K.isCompact n).measure_lt_top).ne
    · infer_instance
  have hmeas_sum : Measurable fun ξ : Measure (Set.Ioi (0 : ℝ) × ℝ) ↦
      ∑' n : ℕ, κ₀ n ξ (Prod.mk ξ ⁻¹' (Prod.swap ⁻¹' S_bad)) :=
    Measurable.tsum fun n ↦
      Kernel.measurable_kernel_prodMk_left_of_finite (measurable_swap hS_bad) (hκ₀_fin n)
  have hae_eq : (fun ω ↦ ∫⁻ p, g (p, N ω) ∂N ω) =ᵐ[P]
      fun ω ↦ ∑' n : ℕ, κ₀ n (N ω) (Prod.mk (N ω) ⁻¹' (Prod.swap ⁻¹' S_bad)) := by
    filter_upwards [hN.ae_isLocallyFiniteMeasure] with ω hlf
    have hsec : Prod.mk (N ω) ⁻¹' (Prod.swap ⁻¹' S_bad) = {p | (p, N ω) ∈ S_bad} := rfl
    have hsec_meas : MeasurableSet {p | (p, N ω) ∈ S_bad} :=
      (measurable_id.prodMk measurable_const) hS_bad
    have hlhs : ∫⁻ p, g (p, N ω) ∂N ω = N ω {p | (p, N ω) ∈ S_bad} := by
      have hind : (fun p ↦ g (p, N ω)) = {p | (p, N ω) ∈ S_bad}.indicator 1 := by
        funext p; by_cases hp : (p, N ω) ∈ S_bad <;> simp [g, hp]
      rw [hind, lintegral_indicator_one hsec_meas]
    rw [hlhs]
    have hcov : {p | (p, N ω) ∈ S_bad} = ⋃ n : ℕ, {p | (p, N ω) ∈ S_bad} ∩ D n := by
      rw [← inter_iUnion, iUnion_disjointed, K.iUnion_eq, inter_univ]
    rw [hcov, measure_iUnion]
    · refine tsum_congr fun n ↦ ?_
      change N ω ({p | (p, N ω) ∈ S_bad} ∩ D n) =
        (if IsLocallyFiniteMeasure (N ω) then (N ω).restrict (D n) else 0)
          (Prod.mk (N ω) ⁻¹' (Prod.swap ⁻¹' S_bad))
      simp only [hlf, ↓reduceIte, hsec, Measure.restrict_apply hsec_meas]
    · exact fun m n hmn ↦
        (disjoint_disjointed _ hmn).mono inter_subset_right inter_subset_right
    · exact fun n ↦ hsec_meas.inter (hD n)
  have hsum_zero : ∀ᵐ ω ∂P,
      ∑' n : ℕ, κ₀ n (N ω) (Prod.mk (N ω) ⁻¹' (Prod.swap ⁻¹' S_bad)) = 0 := by
    rw [lintegral_congr_ae hae_eq] at hmecke_zero
    exact (lintegral_eq_zero_iff (hmeas_sum.comp hN.measurable)).mp hmecke_zero
  filter_upwards [hN.ae_isLocallyFiniteMeasure, hN.ae_isIntegerValued, hae_eq, hsum_zero]
    with ω hlf hint heq h0
  have hint0 : ∫⁻ p, g (p, N ω) ∂N ω = 0 := heq.trans h0
  have hmeas_p : Measurable fun p ↦ g (p, N ω) :=
    hg.comp (measurable_id.prodMk measurable_const)
  have hae_p := (lintegral_eq_zero_iff hmeas_p).mp hint0
  have hcross_le_one : ∀ p, N ω {p} ≠ 0 → N ω (cross p) ≤ 1 := by
    intro p hp_ne
    by_contra hgt
    push Not at hgt
    have hmem_bad : (p, N ω) ∈ S_bad := ⟨hlf, hgt⟩
    have hgp : g (p, N ω) = 1 := Set.indicator_of_mem hmem_bad _
    have hnull_bad : N ω {q | g (q, N ω) ≠ 0} = 0 := ae_iff.mp hae_p
    have hsub_p : ({p} : Set _) ⊆ {q | g (q, N ω) ≠ 0} := by
      intro q hq; rw [mem_singleton_iff.mp hq]; simp [hgp]
    exact hp_ne (le_antisymm ((measure_mono hsub_p).trans_eq hnull_bad) zero_le)
  refine ⟨hlf, hint, ?_, ?_⟩
  · intro p
    by_cases hp : N ω {p} = 0
    · simp [hp]
    · have hp_sub : ({p} : Set _) ⊆ cross p := fun q hq ↦ by
        rw [mem_singleton_iff.mp hq]; exact Or.inl ⟨rfl, trivial⟩
      exact (measure_mono hp_sub).trans (hcross_le_one p hp)
  · intro p q hp hq hpq
    have hp1 : 1 ≤ N ω {p} := hint.one_le_apply hp
    have hq1 : 1 ≤ N ω {q} := hint.one_le_apply hq
    have hnot_cross : q ∉ cross p := by
      intro hqc
      have hdisj_pq : Disjoint ({p} : Set _) {q} :=
        Set.disjoint_singleton.mpr hpq
      have hsub_pq : ({p} ∪ {q} : Set _) ⊆ cross p := by
        intro r hr
        rcases hr with rfl | rfl
        · exact Or.inl ⟨rfl, trivial⟩
        · exact hqc
      have h2 : (2 : ℝ≥0∞) ≤ N ω (cross p) := by
        calc (2 : ℝ≥0∞) = 1 + 1 := by norm_num
          _ ≤ N ω {p} + N ω {q} := add_le_add hp1 hq1
          _ = N ω ({p} ∪ {q}) := (measure_union hdisj_pq (measurableSet_singleton q)).symm
          _ ≤ N ω (cross p) := measure_mono hsub_pq
      exact (not_le_of_gt (show (1 : ℝ≥0∞) < 2 by norm_num)) (h2.trans (hcross_le_one p hp))
    exact ⟨fun h1 ↦ hnot_cross (Or.inl ⟨h1.symm, trivial⟩),
      fun h2 ↦ hnot_cross (Or.inr ⟨trivial, h2.symm⟩)⟩

/-- **Almost-sure box regularity for directed Cox processes with `c ω • canonicalRecordIntensity`.**
For any directed Cox process `(N, fun ω ↦ c ω • canonicalRecordIntensity)` with `c ω < ∞` almost
surely and any compact box `recordBox t₀ T a M`, almost every realization `N ω` is locally finite,
integer-valued, simple (`∀ p, N ω {p} ≤ 1`), assigns zero mass to `frontier (recordBox t₀ T a M)`,
and has pairwise distinct coordinates on `recordBox t₀ T a M` — the exact regularity hypotheses of
`tendsto_integral_recordTimeBoxMeasure_of_vague` and
`tendsto_integral_recordValueBoxMeasure_of_vague`. -/
theorem ae_box_regularity_of_isCoxProcess {Ω : Type*} [MeasurableSpace Ω]
    {P : Measure Ω} {N : Ω → Measure (Set.Ioi (0 : ℝ) × ℝ)} {c : Ω → ℝ≥0∞}
    (hc_meas : Measurable c) (hc_lt_top : ∀ᵐ ω ∂P, c ω < ∞)
    (hCox : IsCoxProcess P N (fun ω ↦ c ω • canonicalRecordIntensity))
    (t₀ T : Set.Ioi (0 : ℝ)) (a M : ℝ) :
    ∀ᵐ ω ∂P, IsLocallyFiniteMeasure (N ω) ∧ (N ω).IsIntegerValued ∧
      (∀ p, N ω {p} ≤ 1) ∧
      N ω (frontier (recordBox t₀ T a M)) = 0 ∧
      (∀ p ∈ recordBox t₀ T a M, ∀ q ∈ recordBox t₀ T a M,
        N ω {p} ≠ 0 → N ω {q} ≠ 0 → p ≠ q → p.1 ≠ q.1) ∧
      (∀ p ∈ recordBox t₀ T a M, ∀ q ∈ recordBox t₀ T a M,
        N ω {p} ≠ 0 → N ω {q} ≠ 0 → p ≠ q → p.2 ≠ q.2) := by
  classical
  let := hCox.isProbabilityMeasure
  let := locallyCompactSpace_Ioi_zero
  let := sigmaCompactSpace_Ioi_zero
  have hS_bor : StandardBorelSpace (Set.Ioi (0 : ℝ)) := isOpen_Ioi.measurableSet.standardBorel
  let := hS_bor
  let Q := P.compProd (scaledCanonicalKernel.comap c hc_meas)
  have hlaw_N : P.map N = Q.map Prod.snd :=
    map_eq_snd_compProd_scaledCanonicalKernel hc_meas hc_lt_top hCox
  let X := Set.Ioi (0 : ℝ) × ℝ
  let K := CompactExhaustion.choice X
  obtain ⟨C, hC_count, hC_pi, hC_univ, hC_gen⟩ :=
    MeasurableSpace.exists_countable_isPiSystem_generateFrom (α := X)
  have hC_meas : ∀ A ∈ C, MeasurableSet A := fun A hA ↦ by
    rw [hC_gen]; exact MeasurableSpace.measurableSet_generateFrom hA
  let B_box := recordBox t₀ T a M
  let L_lf : Set (Measure X) := {ξ | IsLocallyFiniteMeasure ξ}
  have hL_lf : MeasurableSet L_lf := by
    have hEq : L_lf = ⋂ n : ℕ, {ξ | ξ (K n) < ∞} := by
      ext ξ; simp [L_lf, K.isLocallyFiniteMeasure_iff]
    rw [hEq]
    exact MeasurableSet.iInter fun n ↦
      measurableSet_lt (Measure.measurable_coe (K.isCompact n).measurableSet) measurable_const
  let L_int : Set (Measure X) :=
    {ξ | ∀ n : ℕ, ∀ A : C, ξ (A.val ∩ K n) ∈ Set.range (Nat.cast : ℕ → ℝ≥0∞)}
  have hL_int : MeasurableSet L_int := by
    let : Countable C := hC_count.to_subtype
    have hrng : MeasurableSet (Set.range (Nat.cast : ℕ → ℝ≥0∞)) :=
      (Set.countable_range _).measurableSet
    have hEq : L_int = ⋂ (n : ℕ) (A : C),
        {ξ : Measure X | ξ (A.val ∩ K n) ∈ Set.range (Nat.cast : ℕ → ℝ≥0∞)} := by
      ext ξ; simp [L_int]
    rw [hEq]
    exact MeasurableSet.iInter fun n ↦ MeasurableSet.iInter fun A ↦
      (Measure.measurable_coe ((hC_meas A.val A.property).inter (K.isCompact n).measurableSet)) hrng
  have h_int_of_mem {ξ : Measure X} (hlf : ξ ∈ L_lf) (hmem : ξ ∈ L_int) : ξ.IsIntegerValued := by
    let : IsLocallyFiniteMeasure ξ := hlf
    refine Measure.isIntegerValued_of_restrict K.iUnion_eq fun n ↦ ?_
    refine Measure.isIntegerValued_of_isPiSystem hC_gen hC_pi ?_ ?_
    · intro A hA
      rw [Measure.restrict_apply (hC_meas A hA)]
      obtain ⟨k, hk⟩ := hmem n ⟨A, hA⟩
      exact ⟨k, hk.symm⟩
    · rw [Measure.restrict_apply MeasurableSet.univ, univ_inter]
      obtain ⟨k, hk⟩ := hmem n ⟨univ, hC_univ⟩
      exact ⟨k, by simpa only [univ_inter] using hk.symm⟩
  let D (n : ℕ) : Set X := disjointed (fun k ↦ (K k : Set X)) n
  have hD (n : ℕ) : MeasurableSet (D n) :=
    MeasurableSet.disjointed (fun k ↦ (K.isCompact k).measurableSet) n
  let κ (n : ℕ) : Kernel (X × Measure X) X :=
    { toFun := fun q ↦ if IsLocallyFiniteMeasure q.2 then q.2.restrict (D n) else 0
      measurable' := by
        refine Measurable.ite (measurable_snd hL_lf) ?_ measurable_const
        refine Measure.measurable_of_measurable_coe _ fun s hs ↦ ?_
        simp_rw [Measure.restrict_apply hs]
        exact (Measure.measurable_coe (hs.inter (hD n))).comp measurable_snd }
  have hκ_fin (n : ℕ) (q : X × Measure X) : IsFiniteMeasure (κ n q) := by
    change IsFiniteMeasure (if IsLocallyFiniteMeasure q.2 then q.2.restrict (D n) else 0)
    split_ifs with hlf
    · let : IsLocallyFiniteMeasure q.2 := hlf
      exact isFiniteMeasure_restrict.mpr
        ((measure_mono (disjointed_subset _ n)).trans_lt (K.isCompact n).measure_lt_top).ne
    · infer_instance
  let cross (p : X) : Set X := ({p.1} ×ˢ univ) ∪ (univ ×ˢ {p.2})
  have hcross_meas (p : X) : MeasurableSet (cross p) :=
    ((measurableSet_singleton _).prod MeasurableSet.univ).union
      (MeasurableSet.univ.prod (measurableSet_singleton _))
  let E_cross : Set ((X × Measure X) × X) := {r | r.2.1 = r.1.1.1 ∨ r.2.2 = r.1.1.2}
  have hE_cross : MeasurableSet E_cross :=
    (measurableSet_eq_fun (measurable_fst.comp measurable_snd)
        (measurable_fst.comp (measurable_fst.comp measurable_fst))).union
      (measurableSet_eq_fun (measurable_snd.comp measurable_snd)
        (measurable_snd.comp (measurable_fst.comp measurable_fst)))
  have hmeas_eval : Measurable fun q : X × Measure X ↦
      if IsLocallyFiniteMeasure q.2 then q.2 (cross q.1) else 0 := by
    have heq : (fun q : X × Measure X ↦
          if IsLocallyFiniteMeasure q.2 then q.2 (cross q.1) else 0) =
        fun q ↦ ∑' n : ℕ, κ n q (Prod.mk q ⁻¹' E_cross) := by
      funext q
      by_cases hlf : IsLocallyFiniteMeasure q.2
      · simp only [hlf, ↓reduceIte]
        have hcov : cross q.1 = ⋃ n : ℕ, cross q.1 ∩ D n := by
          rw [← inter_iUnion, iUnion_disjointed, K.iUnion_eq, inter_univ]
        rw [hcov, measure_iUnion]
        · refine tsum_congr fun n ↦ ?_
          change q.2 (cross q.1 ∩ D n) =
            (if IsLocallyFiniteMeasure q.2 then q.2.restrict (D n) else 0) (Prod.mk q ⁻¹' E_cross)
          have hsec : Prod.mk q ⁻¹' E_cross = cross q.1 := by
            ext ⟨s, w⟩
            change s = q.1.1 ∨ w = q.1.2 ↔ (s, w) ∈ ({q.1.1} ×ˢ univ) ∪ (univ ×ˢ {q.1.2})
            simp
          simp only [hlf, ↓reduceIte, hsec, Measure.restrict_apply (hcross_meas q.1)]
        · exact fun m n hmn ↦
            (disjoint_disjointed _ hmn).mono inter_subset_right inter_subset_right
        · exact fun n ↦ (hcross_meas q.1).inter (hD n)
      · simp only [hlf, ↓reduceIte]
        have hzero (n : ℕ) : κ n q (Prod.mk q ⁻¹' E_cross) = 0 := by
          change (if IsLocallyFiniteMeasure q.2 then q.2.restrict (D n) else 0) _ = 0
          simp [hlf]
        simp [hzero]
    rw [heq]
    exact Measurable.tsum fun n ↦
      Kernel.measurable_kernel_prodMk_left_of_finite hE_cross (hκ_fin n)
  let S_bad : Set (X × Measure X) := {q | IsLocallyFiniteMeasure q.2 ∧ 1 < q.2 (cross q.1)}
  have hS_bad : MeasurableSet S_bad := by
    have hset : S_bad = {q | 1 < if IsLocallyFiniteMeasure q.2 then q.2 (cross q.1) else 0} := by
      ext q; by_cases hlf : IsLocallyFiniteMeasure q.2 <;> simp [S_bad, hlf]
    rw [hset]
    exact measurableSet_lt measurable_const hmeas_eval
  let κ₀ (n : ℕ) : Kernel (Measure X) X :=
    { toFun := fun ξ ↦ if IsLocallyFiniteMeasure ξ then ξ.restrict (D n) else 0
      measurable' := by
        refine Measurable.ite hL_lf ?_ measurable_const
        refine Measure.measurable_of_measurable_coe _ fun s hs ↦ ?_
        simp_rw [Measure.restrict_apply hs]
        exact Measure.measurable_coe (hs.inter (hD n)) }
  have hκ₀_fin (n : ℕ) (ξ : Measure X) : IsFiniteMeasure (κ₀ n ξ) := by
    change IsFiniteMeasure (if IsLocallyFiniteMeasure ξ then ξ.restrict (D n) else 0)
    split_ifs with hlf
    · let : IsLocallyFiniteMeasure ξ := hlf
      exact isFiniteMeasure_restrict.mpr
        ((measure_mono (disjointed_subset _ n)).trans_lt (K.isCompact n).measure_lt_top).ne
    · infer_instance
  let Φ_bad : Measure X → ℝ≥0∞ :=
    fun ξ ↦ ∑' n : ℕ, κ₀ n ξ (Prod.mk ξ ⁻¹' (Prod.swap ⁻¹' S_bad))
  have hΦ_bad_meas : Measurable Φ_bad :=
    Measurable.tsum fun n ↦
      Kernel.measurable_kernel_prodMk_left_of_finite (measurable_swap hS_bad) (hκ₀_fin n)
  let G_good : Set (Measure X) :=
    L_lf ∩ L_int ∩ {ξ | Φ_bad ξ = 0} ∩ {ξ | ξ (frontier B_box) = 0}
  have hG_good_meas : MeasurableSet G_good :=
    ((hL_lf.inter hL_int).inter (measurableSet_eq_fun hΦ_bad_meas measurable_const)).inter
      (measurableSet_eq_fun (Measure.measurable_coe isClosed_frontier.measurableSet)
        measurable_const)
  have hG_imp (ξ : Measure X) (hξ : ξ ∈ G_good) :
      IsLocallyFiniteMeasure ξ ∧ ξ.IsIntegerValued ∧ (∀ p, ξ {p} ≤ 1) ∧
        ξ (frontier B_box) = 0 ∧
        (∀ p ∈ B_box, ∀ q ∈ B_box, ξ {p} ≠ 0 → ξ {q} ≠ 0 → p ≠ q → p.1 ≠ q.1) ∧
        (∀ p ∈ B_box, ∀ q ∈ B_box, ξ {p} ≠ 0 → ξ {q} ≠ 0 → p ≠ q → p.2 ≠ q.2) := by
    rcases hξ with ⟨⟨⟨hlf, hmem_int⟩, hΦ0⟩, hfr0⟩
    have hint : ξ.IsIntegerValued := h_int_of_mem hlf hmem_int
    have hbad_null : ξ {p | (p, ξ) ∈ S_bad} = 0 := by
      have hsec : Prod.mk ξ ⁻¹' (Prod.swap ⁻¹' S_bad) = {p | (p, ξ) ∈ S_bad} := rfl
      have hsec_meas : MeasurableSet {p | (p, ξ) ∈ S_bad} :=
        (measurable_id.prodMk measurable_const) hS_bad
      have hcov : {p | (p, ξ) ∈ S_bad} = ⋃ n : ℕ, {p | (p, ξ) ∈ S_bad} ∩ D n := by
        rw [← inter_iUnion, iUnion_disjointed, K.iUnion_eq, inter_univ]
      rw [hcov, measure_iUnion
        (fun m n hmn ↦ (disjoint_disjointed _ hmn).mono inter_subset_right inter_subset_right)
        (fun n ↦ hsec_meas.inter (hD n))]
      have hterm (n : ℕ) : ξ ({p | (p, ξ) ∈ S_bad} ∩ D n) =
          κ₀ n ξ (Prod.mk ξ ⁻¹' (Prod.swap ⁻¹' S_bad)) := by
        have hlf' : IsLocallyFiniteMeasure ξ := hlf
        have hκ₀_eq : (κ₀ n ξ : Measure X) = ξ.restrict (D n) := by
          change (if IsLocallyFiniteMeasure ξ then ξ.restrict (D n) else 0) = _
          split_ifs
          rfl
        rw [hκ₀_eq, hsec, Measure.restrict_apply hsec_meas]
      exact (tsum_congr hterm).trans hΦ0
    have hcross_le_one : ∀ p, ξ {p} ≠ 0 → ξ (cross p) ≤ 1 := by
      intro p hp_ne
      by_contra hgt
      push Not at hgt
      have hsub_p : ({p} : Set X) ⊆ {q | (q, ξ) ∈ S_bad} := by
        intro q hq; rw [mem_singleton_iff.mp hq]; exact ⟨hlf, hgt⟩
      exact hp_ne (le_antisymm ((measure_mono hsub_p).trans_eq hbad_null) zero_le)
    have hsimple : ∀ p, ξ {p} ≤ 1 := fun p ↦ by
      by_cases hp : ξ {p} = 0
      · simp [hp]
      · exact (measure_mono (fun q hq ↦ by
          rw [mem_singleton_iff.mp hq]; exact Or.inl ⟨rfl, trivial⟩)).trans (hcross_le_one p hp)
    have hdist : ∀ p q, ξ {p} ≠ 0 → ξ {q} ≠ 0 → p ≠ q → p.1 ≠ q.1 ∧ p.2 ≠ q.2 := by
      intro p q hp hq hpq
      have hp1 : 1 ≤ ξ {p} := hint.one_le_apply hp
      have hq1 : 1 ≤ ξ {q} := hint.one_le_apply hq
      have hnot_cross : q ∉ cross p := by
        intro hqc
        have h2 : (2 : ℝ≥0∞) ≤ ξ (cross p) := by
          calc (2 : ℝ≥0∞) = 1 + 1 := by norm_num
            _ ≤ ξ {p} + ξ {q} := add_le_add hp1 hq1
            _ = ξ ({p} ∪ {q}) :=
                (measure_union (Set.disjoint_singleton.mpr hpq) (measurableSet_singleton q)).symm
            _ ≤ ξ (cross p) := measure_mono fun r hr ↦ by
                rcases hr with rfl | rfl
                · exact Or.inl ⟨rfl, trivial⟩
                · exact hqc
        exact (not_le_of_gt (show (1 : ℝ≥0∞) < 2 by norm_num)) (h2.trans (hcross_le_one p hp))
      exact ⟨fun h1 ↦ hnot_cross (Or.inl ⟨h1.symm, trivial⟩),
        fun h2 ↦ hnot_cross (Or.inr ⟨trivial, h2.symm⟩)⟩
    exact ⟨hlf, hint, hsimple, hfr0,
      fun p _ q _ hp hq hpq ↦ (hdist p q hp hq hpq).1,
      fun p _ q _ hp hq hpq ↦ (hdist p q hp hq hpq).2⟩
  have hQ_good : ∀ᵐ p ∂Q, p.2 ∈ G_good := by
    rw [ae_iff]
    change Q (Prod.snd ⁻¹' G_goodᶜ) = 0
    have hm_bad : Measurable fun p : Ω × Measure X ↦
        (Prod.snd ⁻¹' G_goodᶜ : Set (Ω × Measure X)).indicator (1 : Ω × Measure X → ℝ≥0∞) p :=
      measurable_const.indicator (measurable_snd hG_good_meas.compl)
    rw [← lintegral_indicator_one (measurable_snd hG_good_meas.compl),
      Measure.lintegral_compProd hm_bad]
    refine lintegral_eq_zero_of_ae_eq_zero (hc_lt_top.mono fun ω hlt ↦ ?_)
    change (∫⁻ b : Measure X,
        (Prod.snd ⁻¹' G_goodᶜ : Set (Ω × Measure X)).indicator
          (1 : Ω × Measure X → ℝ≥0∞) (ω, b)
        ∂(scaledCanonicalKernel.comap c hc_meas) ω) = (0 : ℝ≥0∞)
    have hctop : c ω ≠ ∞ := hlt.ne
    rw [Kernel.comap_apply]
    have hker : scaledCanonicalKernel (c ω) =
        @Measure.poissonLaw _ _ (c ω • canonicalRecordIntensity)
          (sigmaFinite_smul_canonicalRecordIntensity hctop) := by
      change (if hc : c ω ≠ ∞ then _ else _) = _
      rw [dite_eq_left_of_eq_true (eq_true hctop)]
    rw [hker]
    let : SigmaFinite (c ω • canonicalRecordIntensity) :=
      sigmaFinite_smul_canonicalRecordIntensity hctop
    have hind_eq : (fun ξ : Measure X ↦
          (Prod.snd ⁻¹' G_goodᶜ : Set (Ω × Measure X)).indicator
            (1 : Ω × Measure X → ℝ≥0∞) (ω, ξ)) =
        G_goodᶜ.indicator (1 : Measure X → ℝ≥0∞) := by
      funext ξ; by_cases hξ : ξ ∈ G_good <;> simp [hξ]
    simp_rw [hind_eq]
    rw [lintegral_indicator_one hG_good_meas.compl]
    by_cases hc0 : c ω = 0
    · have h0_law : @Measure.poissonLaw _ _ (c ω • canonicalRecordIntensity)
          (sigmaFinite_smul_canonicalRecordIntensity hctop) = Measure.dirac (0 : Measure X) := by
        have hsmul0 : c ω • canonicalRecordIntensity = 0 := by rw [hc0, zero_smul]
        have hP1 : IsPoissonRandomMeasure
            (@Measure.poissonLaw _ _ (c ω • canonicalRecordIntensity)
              (sigmaFinite_smul_canonicalRecordIntensity hctop))
            id (0 : Measure X) := by
          refine isPoissonRandomMeasure_of_laplaceFunctional measurable_id fun f hf ↦ ?_
          rw [Measure.laplaceFunctional_poissonLaw _ hf, hsmul0]
        have hP2 : IsPoissonRandomMeasure (Measure.dirac (0 : Measure X)) id (0 : Measure X) := by
          rw [← Measure.poissonLaw_zero]
          exact isPoissonRandomMeasure_of_laplaceFunctional measurable_id fun f hf ↦
            Measure.laplaceFunctional_poissonLaw _ hf
        simpa only [Measure.map_id] using hP1.map_eq hP2
      rw [h0_law, Measure.dirac_apply' _ hG_good_meas.compl]
      have h0_mem : (0 : Measure X) ∈ G_good := by
        refine ⟨⟨⟨inferInstance, fun n A ↦ ⟨0, by simp⟩⟩, ?_⟩, by simp⟩
        change ∑' n : ℕ, κ₀ n 0 _ = 0
        have hz (n : ℕ) : κ₀ n 0 (Prod.mk 0 ⁻¹' (Prod.swap ⁻¹' S_bad)) = 0 := by
          change (if IsLocallyFiniteMeasure (0 : Measure X) then (0 : Measure X).restrict (D n)
            else 0) _ = 0
          simp
        simp [hz]
      simp [h0_mem]
    · have hc_pos : 0 < (c ω).toReal := ENNReal.toReal_pos hc0 hctop
      let invScaleT : Set.Ioi (0 : ℝ) → Set.Ioi (0 : ℝ) :=
        fun t ↦ ⟨(c ω).toReal⁻¹ * (t : ℝ), mul_pos (inv_pos.mpr hc_pos) t.property⟩
      let scaleT : Set.Ioi (0 : ℝ) → Set.Ioi (0 : ℝ) :=
        fun t ↦ ⟨(c ω).toReal * (t : ℝ), mul_pos hc_pos t.property⟩
      have hinvScale_meas : Measurable invScaleT :=
        (measurable_const.mul measurable_subtypeVal).subtype_mk
      have hP_can : IsPoissonRandomMeasure canonicalRecordIntensity.poissonLaw id
          canonicalRecordIntensity :=
        isPoissonRandomMeasure_of_laplaceFunctional measurable_id fun g hg ↦
          Measure.laplaceFunctional_poissonLaw _ hg
      have hP_scaled : IsPoissonRandomMeasure canonicalRecordIntensity.poissonLaw
          (fun η ↦ η.map (Prod.map invScaleT id)) (c ω • canonicalRecordIntensity) := by
        have h := hP_can.map (hinvScale_meas.prodMap measurable_id)
        have hmap_Λ : canonicalRecordIntensity.map (Prod.map invScaleT id) =
            c ω • canonicalRecordIntensity := by
          rw [canonicalRecordIntensity_def,
            ← Measure.map_prod_map _ _ hinvScale_meas measurable_id, Measure.map_id,
            map_mul_timeLebesgue (inv_pos.mpr hc_pos), inv_inv,
            ENNReal.ofReal_toReal hctop]
          ext s hs
          rw [Measure.prod_apply hs, smul_apply, Measure.prod_apply hs,
            lintegral_smul_measure, smul_eq_mul]
        rwa [hmap_Λ] at h
      have hP_law : IsPoissonRandomMeasure (c ω • canonicalRecordIntensity).poissonLaw id
          (c ω • canonicalRecordIntensity) :=
        isPoissonRandomMeasure_of_laplaceFunctional measurable_id fun g hg ↦
          Measure.laplaceFunctional_poissonLaw _ hg
      have hmap_eq : canonicalRecordIntensity.poissonLaw.map
          (fun η ↦ η.map (Prod.map invScaleT id)) =
          (c ω • canonicalRecordIntensity).poissonLaw := by
        simpa only [Measure.map_id] using hP_scaled.map_eq hP_law
      let := isLocallyFiniteMeasure_smul_canonicalRecordIntensity hctop
      rw [← hmap_eq, Measure.map_apply (Measure.measurable_map _ (hinvScale_meas.prodMap
        measurable_id)) hG_good_meas.compl]
      have hfr_pre : canonicalRecordIntensity
          (Prod.map invScaleT id ⁻¹' frontier B_box) = 0 := by
        have heq_box : Prod.map invScaleT id ⁻¹' frontier B_box =
            frontier (recordBox (scaleT t₀) (scaleT T) a M) := by
          let hhomeo : Homeomorph (Set.Ioi (0 : ℝ) × ℝ) (Set.Ioi (0 : ℝ) × ℝ) :=
            { toFun := Prod.map invScaleT id
              invFun := Prod.map scaleT id
              left_inv := fun ⟨⟨t, ht⟩, z⟩ ↦ by
                ext <;> simp [scaleT, invScaleT, mul_inv_cancel_left₀ hc_pos.ne']
              right_inv := fun ⟨⟨t, ht⟩, z⟩ ↦ by
                ext <;> simp [scaleT, invScaleT, inv_mul_cancel_left₀ hc_pos.ne']
              continuous_toFun := ((continuous_const.mul continuous_subtypeVal).subtype_mk
                _).prodMap continuous_id
              continuous_invFun := ((continuous_const.mul continuous_subtypeVal).subtype_mk
                _).prodMap continuous_id }
          change hhomeo ⁻¹' frontier B_box = _
          rw [hhomeo.preimage_frontier]
          congr 1
          ext ⟨⟨t, ht⟩, z⟩
          change Prod.map invScaleT id (⟨t, ht⟩, z) ∈ B_box ↔ _
          simp only [B_box, recordBox_def, Prod.map_apply, id_eq, mem_prod, mem_Icc]
          refine and_congr_left fun _ ↦ ?_
          change (t₀ : ℝ) ≤ (c ω).toReal⁻¹ * t ∧ (c ω).toReal⁻¹ * t ≤ (T : ℝ) ↔
            (c ω).toReal * (t₀ : ℝ) ≤ t ∧ t ≤ (c ω).toReal * (T : ℝ)
          constructor
          · rintro ⟨h1, h2⟩
            refine ⟨?_, ?_⟩
            · simpa only [mul_inv_cancel_left₀ hc_pos.ne'] using
                mul_le_mul_of_nonneg_left h1 hc_pos.le
            · have ht_eq : t = (c ω).toReal * ((c ω).toReal⁻¹ * t) :=
                (mul_inv_cancel_left₀ hc_pos.ne' t).symm
              rw [ht_eq]
              exact mul_le_mul_of_nonneg_left h2 hc_pos.le
          · rintro ⟨h1, h2⟩
            have hinv_nonneg : 0 ≤ (c ω).toReal⁻¹ := (inv_pos.mpr hc_pos).le
            refine ⟨?_, ?_⟩
            · have ht₀_eq : (t₀ : ℝ) = (c ω).toReal⁻¹ * ((c ω).toReal * (t₀ : ℝ)) :=
                (inv_mul_cancel_left₀ hc_pos.ne' (t₀ : ℝ)).symm
              rw [ht₀_eq]
              exact mul_le_mul_of_nonneg_left h1 hinv_nonneg
            · simpa only [inv_mul_cancel_left₀ hc_pos.ne'] using
                mul_le_mul_of_nonneg_left h2 hinv_nonneg
        rw [heq_box]
        exact canonicalRecordIntensity_frontier_recordBox (scaleT t₀) (scaleT T) a M
      have hae_fr : ∀ᵐ η ∂canonicalRecordIntensity.poissonLaw,
          (η.map (Prod.map invScaleT id)) (frontier B_box) = 0 := by
        have hpre_m : MeasurableSet (Prod.map invScaleT (id : ℝ → ℝ) ⁻¹' frontier B_box) :=
          (hinvScale_meas.prodMap (measurable_id (α := ℝ)))
            (isClosed_frontier (s := B_box)).measurableSet
        have hmean : ∫⁻ η, η (Prod.map invScaleT id ⁻¹' frontier B_box)
            ∂canonicalRecordIntensity.poissonLaw = 0 := by
          have h1 := hP_can.lintegral_lintegral_eq
            (f := (Prod.map invScaleT id ⁻¹' frontier B_box).indicator (1 : X → ℝ≥0∞))
            (measurable_const.indicator hpre_m)
          simpa only [lintegral_indicator_one hpre_m, hfr_pre, id_eq] using h1
        have hae0 := (lintegral_eq_zero_iff (Measure.measurable_coe hpre_m)).mp hmean
        filter_upwards [hae0] with η hη
        rwa [Measure.map_apply (hinvScale_meas.prodMap measurable_id)
          (isClosed_frontier (s := B_box)).measurableSet]
      have hae_all : ∀ᵐ η ∂canonicalRecordIntensity.poissonLaw,
          η.map (Prod.map invScaleT id) ∈ G_good := by
        filter_upwards [ae_simple_and_distinct_coords_canonicalRecordIntensity hP_can,
          hP_scaled.ae_isLocallyFiniteMeasure, hP_scaled.ae_isIntegerValued, hae_fr]
          with η ⟨_, _, hsimp, hdist⟩ hlf_s hint_s hfr_s
        refine ⟨⟨⟨hlf_s, fun n A ↦ ?_⟩, ?_⟩, hfr_s⟩
        · obtain ⟨k, hk⟩ := hint_s.exists_eq_natCast
            ((hC_meas A.val A.property).inter (K.isCompact n).measurableSet)
            ((measure_mono inter_subset_right).trans_lt (K.isCompact n).measure_lt_top)
          exact ⟨k, hk.symm⟩
        · let ξ : Measure X := η.map (Prod.map invScaleT (id : ℝ → ℝ))
          have hbij : Bijective (Prod.map invScaleT (id : ℝ → ℝ)) :=
            ⟨fun ⟨t₁, z₁⟩ ⟨t₂, z₂⟩ h ↦ by
              simp only [Prod.map_apply, id_eq, Prod.mk.injEq] at h
              have ht : (c ω).toReal⁻¹ * (t₁ : ℝ) = (c ω).toReal⁻¹ * (t₂ : ℝ) :=
                congrArg Subtype.val h.1
              exact Prod.ext (Subtype.ext (mul_left_cancel₀ (inv_pos.mpr hc_pos).ne' ht)) h.2,
             fun ⟨t, z⟩ ↦ ⟨(scaleT t, z), by
              ext <;> simp [scaleT, invScaleT, inv_mul_cancel_left₀ hc_pos.ne']⟩⟩
          have hpre_sing (p : X) :
              Prod.map invScaleT (id : ℝ → ℝ) ⁻¹' {Prod.map invScaleT (id : ℝ → ℝ) p} = {p} := by
            ext r
            simp only [mem_preimage, mem_singleton_iff]
            exact ⟨fun h ↦ hbij.1 h, fun h ↦ congrArg _ h⟩
          have hsing_ξ (q : X) : ξ {q} ≤ 1 := by
            obtain ⟨p, rfl⟩ := hbij.2 q
            rw [Measure.map_apply (hinvScale_meas.prodMap measurable_id)
              (measurableSet_singleton _), hpre_sing p]
            exact hsimp p
          have hdist_ξ (q₁ q₂ : X) (hq₁ : ξ {q₁} ≠ 0) (hq₂ : ξ {q₂} ≠ 0)
              (hne : q₁ ≠ q₂) : q₁.1 ≠ q₂.1 ∧ q₁.2 ≠ q₂.2 := by
            obtain ⟨p₁, rfl⟩ := hbij.2 q₁
            obtain ⟨p₂, rfl⟩ := hbij.2 q₂
            have hp₁ : η {p₁} ≠ 0 := by
              rwa [Measure.map_apply (hinvScale_meas.prodMap measurable_id)
                (measurableSet_singleton _), hpre_sing p₁] at hq₁
            have hp₂ : η {p₂} ≠ 0 := by
              rwa [Measure.map_apply (hinvScale_meas.prodMap measurable_id)
                (measurableSet_singleton _), hpre_sing p₂] at hq₂
            have hpne : p₁ ≠ p₂ := fun h ↦ hne (congrArg _ h)
            obtain ⟨hd1, hd2⟩ := hdist p₁ p₂ hp₁ hp₂ hpne
            refine ⟨fun h1 ↦ hd1 ?_, hd2⟩
            have ht : (c ω).toReal⁻¹ * (p₁.1 : ℝ) = (c ω).toReal⁻¹ * (p₂.1 : ℝ) :=
              congrArg Subtype.val h1
            exact Subtype.ext (mul_left_cancel₀ (inv_pos.mpr hc_pos).ne' ht)
          have hS_empty : ξ {q | (q, ξ) ∈ S_bad} = 0 := by
            let : IsLocallyFiniteMeasure ξ := hlf_s
            have hint_ξ : ξ.IsIntegerValued := hint_s
            have hres_int : (ξ.restrict {q | (q, ξ) ∈ S_bad}).IsIntegerValued := hint_ξ.restrict
            have hnull_sing : NullSingletonClass (ξ.restrict {q | (q, ξ) ∈ S_bad}) := ⟨fun q₀ ↦ by
              by_cases hq₀_atom : ξ {q₀} = 0
              · exact le_antisymm ((Measure.restrict_apply_le _ _).trans_eq hq₀_atom) zero_le
              · by_cases hq₀_bad : (q₀, ξ) ∈ S_bad
                · exfalso
                  have hgt : 1 < ξ (cross q₀) := hq₀_bad.2
                  have hle1 : ξ (cross q₀) ≤ 1 := by
                    conv_lhs => rw [hint_ξ.eq_sum_smul_dirac]
                    rw [Measure.sum_apply _ (hcross_meas q₀)]
                    let x₀ : ξ.positiveSingletons :=
                      ⟨q₀, (Measure.mem_positiveSingletons_iff ξ q₀).mpr hq₀_atom⟩
                    have huniq : ∀ x : ξ.positiveSingletons, x ≠ x₀ →
                        (ξ {(x : X)} • Measure.dirac (x : X)) (cross q₀) = 0 := by
                      intro x hxne
                      rw [smul_apply, Measure.dirac_apply' _ (hcross_meas q₀)]
                      have hx_pos : ξ {(x : X)} ≠ 0 :=
                        (Measure.mem_positiveSingletons_iff ξ (x : X)).mp x.property
                      have hne_val : (x : X) ≠ q₀ := Subtype.coe_ne_coe.mpr hxne
                      obtain ⟨hd1, hd2⟩ := hdist_ξ (x : X) q₀ hx_pos hq₀_atom hne_val
                      have hxnot : (x : X) ∉ cross q₀ := by
                        rintro (⟨h1, _⟩ | ⟨_, h2⟩)
                        · exact hd1 h1
                        · exact hd2 h2
                      simp [hxnot]
                    rw [tsum_eq_single x₀ huniq, smul_apply,
                      Measure.dirac_apply' _ (hcross_meas q₀)]
                    have hq₀_mem : (x₀ : X) ∈ cross q₀ := Or.inl ⟨rfl, trivial⟩
                    rw [Set.indicator_of_mem hq₀_mem, Pi.one_apply, smul_eq_mul, mul_one]
                    exact hsing_ξ q₀
                  exact hgt.not_ge hle1
                · rw [Measure.restrict_apply (measurableSet_singleton q₀)]
                  have hsub0 : ({q₀} : Set X) ∩ {q | (q, ξ) ∈ S_bad} = ∅ := by
                    ext r
                    simp only [mem_inter_iff, mem_singleton_iff, mem_ofPred_eq,
                      mem_empty_iff_false, iff_false, not_and]
                    rintro rfl
                    exact hq₀_bad
                  rw [hsub0, measure_empty]⟩
            have hres_zero : ξ.restrict {q | (q, ξ) ∈ S_bad} = 0 :=
              hres_int.eq_zero_of_nullSingletonClass
            have h1 := congrArg (fun m : Measure X ↦ m univ) hres_zero
            simpa only [Measure.restrict_apply MeasurableSet.univ, univ_inter,
              FunLike.coe_zero, Pi.zero_apply] using h1
          change ∑' n : ℕ, κ₀ n ξ (Prod.mk ξ ⁻¹' (Prod.swap ⁻¹' S_bad)) = 0
          have hterm (n : ℕ) : κ₀ n ξ (Prod.mk ξ ⁻¹' (Prod.swap ⁻¹' S_bad)) = 0 := by
            have hlf_ξ : IsLocallyFiniteMeasure ξ := hlf_s
            have hκ₀_eq : (κ₀ n ξ : Measure X) = ξ.restrict (D n) := by
              change (if IsLocallyFiniteMeasure ξ then ξ.restrict (D n) else 0) = _
              split_ifs
              rfl
            have hsec : Prod.mk ξ ⁻¹' (Prod.swap ⁻¹' S_bad) = {q | (q, ξ) ∈ S_bad} := rfl
            rw [hκ₀_eq, hsec]
            exact le_antisymm ((Measure.restrict_apply_le _ _).trans_eq hS_empty) zero_le
          simp [hterm]
      exact ae_iff.mp hae_all
  have hQ_map : ∀ᵐ ξ ∂Q.map Prod.snd, ξ ∈ G_good :=
    (ae_map_iff measurable_snd.aemeasurable hG_good_meas).mpr hQ_good
  rw [← hlaw_N] at hQ_map
  have hP_good : ∀ᵐ ω ∂P, N ω ∈ G_good :=
    (ae_map_iff hCox.measurable_left.aemeasurable hG_good_meas).mp hQ_map
  filter_upwards [hP_good] with ω hω
  exact hG_imp (N ω) hω

end BoxRegularityForCMT

end ProbabilityTheory
