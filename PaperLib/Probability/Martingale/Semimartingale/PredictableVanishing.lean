module

public import PaperLib.Probability.Martingale.Semimartingale.Special
public import PaperLib.Probability.StochasticProcess.Optional.Cadlag
public import TauCeti.MeasureTheory.VectorMeasure.FiniteHorizon

import Mathlib.MeasureTheory.Integral.DominatedConvergence
import Mathlib.Probability.Distributions.Bernoulli
import TauCeti.Probability.Martingale.Basic
import TauCeti.Probability.Martingale.Local.Congruence
import TauCeti.Probability.Process.Predictable.Basic
import TauCeti.Probability.Process.Progressive

/-!
# Predictable Bounded-Variation Martingale Vanishing and Canonical Uniqueness

Continuous-time Meyer theorem that every strongly predictable càdlàg bounded-variation martingale
(and local martingale) on `[0, T]` with integrable total variation and zero initial value vanishes
almost surely, proved via $\pi$-$\lambda$ induction on the Doléans signed functional over
`MeasureTheory.Filtration.elementarySets`, together with canonical special semimartingale
uniqueness for general càdlàg predictable bounded-variation drifts and `[Nontrivial]` witnesses.

## Main declarations

* `PaperLib.ProbabilityTheory.abs_vectorMeasureIcc_le_totalVariationProcess`: variation bound on
  the finite-horizon Stieltjes vector measure `BoundedVariationOn.vectorMeasureIcc`.
* `PaperLib.ProbabilityTheory.integral_vectorMeasureIcc_section_eq_zero_of_predictable`: Doléans
  signed measure vanishing on all `ℱ.predictable` sets for càdlàg BV martingales.
* `PaperLib.ProbabilityTheory.ae_jumpProcess_eq_zero_of_martingale_of_isStronglyPredictable_bv_Icc`,
  `PaperLib.ProbabilityTheory.ae_continuousOn_Icc_of_martingale_of_isStronglyPredictable_bv_Icc`:
  every strongly predictable càdlàg BV martingale has zero jumps and is `P`-a.s. continuous on
  `[0, T]`.
* `PaperLib.ProbabilityTheory.ae_eq_zero_of_martingale_of_isStronglyPredictable_bv_Icc`,
  `PaperLib.ProbabilityTheory.isStronglyPredictable_stoppedProcess`,
  `PaperLib.ProbabilityTheory.ae_eq_zero_of_locally_martingale_of_isStronglyPredictable_bv_Icc`:
  Meyer's predictable BV martingale and local-martingale vanishing theorems on `[0, T]`.
* `PaperLib.ProbabilityTheory.ae_eq_of_isSpecialSemimartingaleDecomp_of_martingale_cadlag`,
  `PaperLib.ProbabilityTheory.ae_eq_of_isSpecialSemimartingaleDecomp_cadlag`: canonical
  decomposition uniqueness for general càdlàg predictable BV drifts without continuity assumptions.
* `PaperLib.ProbabilityTheory.exists_nontrivial_isStronglyPredictable_bv_martingale_vanishing`,
  `PaperLib.ProbabilityTheory.exists_nontrivial_cadlag_bv_martingale_not_vanishing`: positive and
  sharpness witnesses on `Bool`.
-/

public section

noncomputable section

open Filter Function MeasureTheory ProbabilityTheory Set TopologicalSpace
open scoped ENNReal NNReal Topology

namespace PaperLib.ProbabilityTheory

/-! ### Variation bound on finite-horizon Stieltjes vector measures -/

section VariationBound

variable {Ω : Type*}

/-- Every Borel set `S : Set ℝ≥0` has `|ν S| ≤ totalVariationProcess M 0 T ω` for the
finite-horizon Stieltjes vector measure `ν = (hM_bv).vectorMeasureIcc zero_le`. -/
theorem abs_vectorMeasureIcc_le_totalVariationProcess {M : ℝ≥0 → Ω → ℝ} {T : ℝ≥0} {ω : Ω}
    (hM_bv : BoundedVariationOn (fun t ↦ M t ω) (Set.Icc 0 T)) (S : Set ℝ≥0) :
    |(hM_bv.vectorMeasureIcc (zero_le : (0 : ℝ≥0) ≤ T)) S| ≤
      PaperLib.MeasureTheory.totalVariationProcess M 0 T ω := by
  have hF := (TauCeti.boundedVariationOn_IccExtend_iff (zero_le : (0 : ℝ≥0) ≤ T)).2 hM_bv
  have hvar_le : (hM_bv.vectorMeasureIcc (zero_le : (0 : ℝ≥0) ≤ T)).variation Set.univ ≤
      eVariationOn (fun t ↦ M t ω) (Set.Icc 0 T) := by
    calc (hM_bv.vectorMeasureIcc (zero_le : (0 : ℝ≥0) ≤ T)).variation Set.univ
        = (hF.vectorMeasure.restrict (Set.Ioc 0 T)).variation Set.univ := by
          rw [BoundedVariationOn.vectorMeasureIcc_def]
      _ = hF.vectorMeasure.variation (Set.Ioc 0 T) := by
          rw [VectorMeasure.variation_restrict measurableSet_Ioc, Measure.restrict_apply_univ]
      _ ≤ hF.vectorMeasure.variation Set.univ :=
          measure_mono (Set.subset_univ _)
      _ ≤ eVariationOn (Set.IccExtend zero_le ((fun t ↦ M t ω) ∘ Subtype.val)) Set.univ :=
          hF.variation_vectorMeasure_univ_le
      _ = eVariationOn (fun t ↦ M t ω) (Set.Icc 0 T) :=
          TauCeti.eVariationOn_IccExtend (fun t ↦ M t ω) zero_le
  have hfin : (hM_bv.vectorMeasureIcc (zero_le : (0 : ℝ≥0) ≤ T)).variation S ≠ ⊤ :=
    ne_top_of_le_ne_top hM_bv ((measure_mono (Set.subset_univ S)).trans hvar_le)
  have hnorm := VectorMeasure.norm_measure_le_variation
    (μ := hM_bv.vectorMeasureIcc (zero_le : (0 : ℝ≥0) ≤ T)) (E := S) hfin
  rw [Real.norm_eq_abs, measureReal_def] at hnorm
  rw [PaperLib.MeasureTheory.totalVariationProcess_eq_toReal_eVariationOn M zero_le ω]
  exact hnorm.trans <| ENNReal.toReal_mono hM_bv <|
    (measure_mono (Set.subset_univ S)).trans hvar_le

end VariationBound

/-! ### Doléans signed measure vanishing on predictable sets -/

section DoleansVanishing

variable {Ω : Type*} {mΩ : MeasurableSpace Ω} {ℱ : Filtration ℝ≥0 mΩ} {P : Measure Ω}

private lemma vectorMeasureIcc_Ioc_any {f : ℝ≥0 → ℝ} {T : ℝ≥0}
    (hf_bv : BoundedVariationOn f (Set.Icc 0 T))
    (hf_rc : ∀ x ∈ Set.Icc (0 : ℝ≥0) T, ContinuousWithinAt f (Set.Icc x T) x)
    (s t : ℝ≥0) :
    hf_bv.vectorMeasureIcc (zero_le : (0 : ℝ≥0) ≤ T) (Set.Ioc s t) =
      if s ≤ t then f (min t T) - f (min s T) else 0 := by
  split_ifs with hst
  · have hrestrict := congrArg (fun ν : VectorMeasure ℝ≥0 ℝ ↦ ν (Set.Ioc s t))
      (hf_bv.vectorMeasureIcc_restrict (zero_le : (0 : ℝ≥0) ≤ T))
    rw [VectorMeasure.restrict_apply _ measurableSet_Ioc measurableSet_Ioc] at hrestrict
    have hinter : Set.Ioc s t ∩ Set.Ioc 0 T = Set.Ioc (min s T) (min t T) := by
      ext x; simp only [Set.mem_inter_iff, Set.mem_Ioc, min_lt_iff, le_min_iff]
      constructor
      · rintro ⟨⟨hsx, hxt⟩, ⟨_, hxT⟩⟩; exact ⟨Or.inl hsx, hxt, hxT⟩
      · rintro ⟨hsx | hTx, hxt, hxT⟩
        · exact ⟨⟨hsx, hxt⟩, ⟨lt_of_le_of_lt zero_le hsx, hxT⟩⟩
        · exact absurd (hxT.trans_lt hTx) (lt_irrefl _)
    rw [← hrestrict, hinter]
    exact hf_bv.vectorMeasureIcc_Ioc zero_le
      (hf_rc _ ⟨zero_le, min_le_right _ _⟩)
      (hf_rc _ ⟨zero_le, min_le_right _ _⟩)
      ⟨zero_le, min_le_right _ _⟩ ⟨zero_le, min_le_right _ _⟩ (min_le_min_right T hst)
  · have hempty : Set.Ioc s t = ∅ := Set.Ioc_eq_empty (fun hlt ↦ hst hlt.le)
    rw [hempty, VectorMeasure.empty]

/-- **Doléans signed functional vanishing on predictable sets**: for a càdlàg bounded-variation
`(ℱ, P)`-martingale `M` clamped at `T` whose total variation on `[0, T]` is dominated by an
integrable majorant `g`, the signed section integral `ω ↦ (hM_bv ω).vectorMeasureIcc zero_le
{t | (t, ω) ∈ u}` is `AEStronglyMeasurable` and has zero `P`-expectation for every predictable
set `u ∈ ℱ.predictable`. -/
theorem integral_vectorMeasureIcc_section_eq_zero_of_predictable [IsFiniteMeasure P]
    {T : ℝ≥0} {M : ℝ≥0 → Ω → ℝ} {g : Ω → ℝ}
    (hM : Martingale (fun t ω ↦ M (min t T) ω) ℱ P)
    (hM_cadlag : ∀ ω, IsCadlag (fun t ↦ M t ω))
    (hM_bv : ∀ ω, BoundedVariationOn (fun t ↦ M t ω) (Set.Icc 0 T))
    (hg_int : Integrable g P)
    (hg_le : ∀ ω, PaperLib.MeasureTheory.totalVariationProcess M 0 T ω ≤ g ω)
    {u : Set (ℝ≥0 × Ω)} (hu : MeasurableSet[ℱ.predictable] u) :
    AEStronglyMeasurable
        (fun ω ↦ (hM_bv ω).vectorMeasureIcc (zero_le : (0 : ℝ≥0) ≤ T) {t | (t, ω) ∈ u}) P ∧
      ∫ ω, (hM_bv ω).vectorMeasureIcc (zero_le : (0 : ℝ≥0) ≤ T) {t | (t, ω) ∈ u} ∂P = 0 := by
  let ν : Ω → VectorMeasure ℝ≥0 ℝ := fun ω ↦ (hM_bv ω).vectorMeasureIcc (zero_le : (0 : ℝ≥0) ≤ T)
  have hrc (ω : Ω) (x : ℝ≥0) (_ : x ∈ Set.Icc (0 : ℝ≥0) T) :
      ContinuousWithinAt (fun t ↦ M t ω) (Set.Icc x T) x :=
    (continuousWithinAt_Ioi_iff_Ici.mp ((hM_cadlag ω).isRightContinuous x)).mono fun _ hy ↦ hy.1
  have hsection_meas {v : Set (ℝ≥0 × Ω)} (hv : MeasurableSet[ℱ.predictable] v) (ω : Ω) :
      MeasurableSet {t : ℝ≥0 | (t, ω) ∈ v} :=
    (ℱ.predictable_le_prod v hv).preimage (measurable_id.prodMk measurable_const)
  have hdom (v : Set (ℝ≥0 × Ω)) (ω : Ω) : ‖ν ω {t | (t, ω) ∈ v}‖ ≤ g ω := by
    rw [Real.norm_eq_abs]
    exact (abs_vectorMeasureIcc_le_totalVariationProcess (hM_bv ω) _).trans (hg_le ω)
  have hint_of_asm {v : Set (ℝ≥0 × Ω)}
      (h : AEStronglyMeasurable (fun ω ↦ ν ω {t | (t, ω) ∈ v}) P) :
      Integrable (fun ω ↦ ν ω {t | (t, ω) ∈ v}) P :=
    hg_int.mono' h (.of_forall (hdom v))
  refine MeasurableSpace.induction_on_inter
    (m := ℱ.predictable)
    (C := fun v _ ↦ AEStronglyMeasurable (fun ω ↦ ν ω {t | (t, ω) ∈ v}) P ∧
      ∫ ω, ν ω {t | (t, ω) ∈ v} ∂P = 0)
    ℱ.predictable_eq_generateFrom_elementarySets ℱ.isPiSystem_elementarySets
    ⟨by simpa only [Set.mem_empty_iff_false, Set.ofPred_false, VectorMeasure.empty] using
          aestronglyMeasurable_const,
      by simp only [Set.mem_empty_iff_false, Set.ofPred_false, VectorMeasure.empty, integral_zero]⟩
    ?_ ?_ ?_ u hu
  · intro v hv
    rcases (ℱ.mem_elementarySets_iff).mp hv with ⟨A, _, rfl⟩ | ⟨s, t, A, hA, rfl⟩
    · have h0 : (fun ω ↦ ν ω {r | (r, ω) ∈ ({(⊥ : ℝ≥0)} : Set ℝ≥0) ×ˢ A}) = fun _ ↦ (0 : ℝ) := by
        ext ω; by_cases hω : ω ∈ A
        · have hs : {r : ℝ≥0 | (r, ω) ∈ ({(⊥ : ℝ≥0)} : Set ℝ≥0) ×ˢ A} = {0} := by
            ext r; simp [hω]
          rw [hs]; exact (hM_bv ω).vectorMeasureIcc_singleton_left zero_le
        · have hs : {r : ℝ≥0 | (r, ω) ∈ ({(⊥ : ℝ≥0)} : Set ℝ≥0) ×ˢ A} = ∅ := by ext r; simp [hω]
          rw [hs, VectorMeasure.empty]
      rw [h0]; exact ⟨aestronglyMeasurable_const, integral_zero _ _⟩
    · have hfn : (fun ω ↦ ν ω {r | (r, ω) ∈ Set.Ioc s t ×ˢ A}) =
          if s ≤ t then A.indicator (fun ω ↦ M (min t T) ω - M (min s T) ω) else 0 := by
        ext ω
        by_cases hω : ω ∈ A
        · have hs : {r : ℝ≥0 | (r, ω) ∈ Set.Ioc s t ×ˢ A} = Set.Ioc s t := by ext r; simp [hω]
          rw [hs, vectorMeasureIcc_Ioc_any (hM_bv ω) (hrc ω) s t]
          split_ifs <;> simp [hω]
        · have hs : {r : ℝ≥0 | (r, ω) ∈ Set.Ioc s t ×ˢ A} = ∅ := by ext r; simp [hω]
          rw [hs, VectorMeasure.empty]; split_ifs <;> simp [hω]
      rw [hfn]
      split_ifs with hst
      · have hsm : StronglyMeasurable (A.indicator (fun ω ↦ M (min t T) ω - M (min s T) ω)) :=
          (((hM.stronglyMeasurable t).mono (ℱ.le t)).sub
            ((hM.stronglyMeasurable s).mono (ℱ.le s))).indicator (ℱ.le s A hA)
        refine ⟨hsm.aestronglyMeasurable, ?_⟩
        rw [integral_indicator (ℱ.le s A hA),
          integral_sub (hM.integrable t).integrableOn (hM.integrable s).integrableOn,
          hM.setIntegral_eq hst hA, sub_self]
      · exact ⟨aestronglyMeasurable_const, by simp⟩
  · intro v hv ⟨hasm, hint0⟩
    have hfn : (fun ω ↦ ν ω {r | (r, ω) ∈ vᶜ}) =
        fun ω ↦ (M (min T T) ω - M (min 0 T) ω) - ν ω {r | (r, ω) ∈ v} := by
      ext ω
      have hsec : {r : ℝ≥0 | (r, ω) ∈ vᶜ} = {r : ℝ≥0 | (r, ω) ∈ v}ᶜ := rfl
      rw [hsec, VectorMeasure.of_compl (hsection_meas hv ω)]
      have huniv := (hM_bv ω).vectorMeasureIcc_univ zero_le (hrc ω 0 ⟨le_rfl, zero_le⟩)
      simpa only [min_self, min_eq_left (zero_le : (0 : ℝ≥0) ≤ T)] using
        congrArg (· - ν ω {r | (r, ω) ∈ v}) huniv
    rw [hfn]
    have hdiff_asm : AEStronglyMeasurable (fun ω ↦ M (min T T) ω - M (min 0 T) ω) P :=
      (((hM.stronglyMeasurable T).mono (ℱ.le T)).sub
        ((hM.stronglyMeasurable 0).mono (ℱ.le 0))).aestronglyMeasurable
    have hdiff_int : Integrable (fun ω ↦ M (min T T) ω - M (min 0 T) ω) P :=
      (hM.integrable T).sub (hM.integrable 0)
    refine ⟨hdiff_asm.sub hasm, ?_⟩
    rw [integral_sub hdiff_int (hint_of_asm hasm), hint0, sub_zero,
      integral_sub (hM.integrable T) (hM.integrable 0)]
    have h0T := hM.setIntegral_eq (zero_le : (0 : ℝ≥0) ≤ T) MeasurableSet.univ
    simp only [Measure.restrict_univ] at h0T
    rw [h0T, sub_self]
  · intro f hdisj hf hih
    have hpt (ω : Ω) : Tendsto (fun N ↦ ∑ k ∈ Finset.range N, ν ω {r | (r, ω) ∈ f k}) atTop
        (𝓝 (ν ω {r | (r, ω) ∈ ⋃ k, f k})) := by
      have hsec : {r : ℝ≥0 | (r, ω) ∈ ⋃ k, f k} = ⋃ k, {r : ℝ≥0 | (r, ω) ∈ f k} := by
        ext r; simp
      rw [hsec]
      have hd : Pairwise (Disjoint on fun k ↦ {r : ℝ≥0 | (r, ω) ∈ f k}) := fun i j hij ↦
        Set.disjoint_left.mpr fun r hri hrj ↦ Set.disjoint_left.mp (hdisj hij) hri hrj
      exact ((ν ω).m_iUnion (fun k ↦ hsection_meas (hf k) ω) hd).tendsto_sum_nat
    have hpart_asm (N : ℕ) : AEStronglyMeasurable
        (fun ω ↦ ∑ k ∈ Finset.range N, ν ω {r | (r, ω) ∈ f k}) P :=
      Finset.aestronglyMeasurable_fun_sum _ fun k _ ↦ (hih k).1
    have hpart_bdd (N : ℕ) : ∀ᵐ ω ∂P,
        ‖∑ k ∈ Finset.range N, ν ω {r | (r, ω) ∈ f k}‖ ≤ g ω := .of_forall fun ω ↦ by
      have hd : Pairwise (Disjoint on fun k ↦ {r : ℝ≥0 | (r, ω) ∈ f k}) := fun i j hij ↦
        Set.disjoint_left.mpr fun r hri hrj ↦ Set.disjoint_left.mp (hdisj hij) hri hrj
      have hsum_eq : ∑ k ∈ Finset.range N, ν ω {r | (r, ω) ∈ f k} =
          ν ω (⋃ k ∈ Finset.range N, {r : ℝ≥0 | (r, ω) ∈ f k}) :=
        ((ν ω).of_biUnion_finset (fun i _ j _ hij ↦ hd hij)
          (fun k _ ↦ hsection_meas (hf k) ω)).symm
      rw [hsum_eq, Real.norm_eq_abs]
      exact (abs_vectorMeasureIcc_le_totalVariationProcess (hM_bv ω) _).trans (hg_le ω)
    have hlim_asm := aestronglyMeasurable_of_tendsto_ae atTop hpart_asm (.of_forall hpt)
    have htend := tendsto_integral_of_dominated_convergence _ hpart_asm hg_int hpart_bdd
      (.of_forall hpt)
    have hpart_int (N : ℕ) :
        ∫ ω, (∑ k ∈ Finset.range N, ν ω {r | (r, ω) ∈ f k}) ∂P = 0 := by
      rw [integral_finsetSum _ fun k _ ↦ hint_of_asm (hih k).1]
      exact Finset.sum_eq_zero fun k _ ↦ (hih k).2
    simp_rw [hpart_int] at htend
    exact ⟨hlim_asm, tendsto_nhds_unique htend tendsto_const_nhds⟩

end DoleansVanishing

/-! ### Meyer's predictable bounded-variation martingale vanishing theorem -/

section MeyerVanishing

variable {Ω : Type*} {mΩ : MeasurableSpace Ω} {ℱ : Filtration ℝ≥0 mΩ} {P : Measure Ω}

private lemma vectorMeasureIcc_countable_eq_tsum {f : ℝ≥0 → ℝ} {T : ℝ≥0}
    (hf_bv : BoundedVariationOn f (Set.Icc 0 T)) {S : Set ℝ≥0} (hS : S.Countable) :
    (hf_bv.vectorMeasureIcc (zero_le : (0 : ℝ≥0) ≤ T)) S =
      ∑' x : S, (hf_bv.vectorMeasureIcc (zero_le : (0 : ℝ≥0) ≤ T)) {(x : ℝ≥0)} := by
  have : Countable S := hS.to_subtype
  let ν := hf_bv.vectorMeasureIcc (zero_le : (0 : ℝ≥0) ≤ T)
  have hcov : S = ⋃ x : S, ({(x : ℝ≥0)} : Set ℝ≥0) := by ext y; simp
  have hd : Pairwise (Disjoint on fun x : S ↦ ({(x : ℝ≥0)} : Set ℝ≥0)) := fun x y hxy ↦
    Set.disjoint_singleton.mpr (Subtype.coe_ne_coe.mpr hxy)
  conv_lhs => rw [hcov]
  exact (ν.hasSum_of_disjoint_iUnion (fun _ ↦ measurableSet_singleton _) hd).tsum_eq.symm

private lemma ae_jumpProcess_nonpos_of_martingale_of_majorant
    [IsFiniteMeasure P] {T : ℝ≥0} {M : ℝ≥0 → Ω → ℝ} {g : Ω → ℝ}
    (hM : Martingale (fun t ω ↦ M (min t T) ω) ℱ P)
    (hM_pred : IsStronglyPredictable ℱ M)
    (hM_cadlag : ∀ ω, IsCadlag (fun t ↦ M t ω))
    (hM_bv : ∀ ω, BoundedVariationOn (fun t ↦ M t ω) (Set.Icc 0 T))
    (hg_int : Integrable g P)
    (hg_le : ∀ ω, PaperLib.MeasureTheory.totalVariationProcess M 0 T ω ≤ g ω) :
    ∀ᵐ ω ∂P, ∀ t ∈ Set.Ioc 0 T, jumpProcess M t ω ≤ 0 := by
  have hjump_pred : IsStronglyPredictable ℱ (jumpProcess M) := by
    have hleft := hM_pred.stronglyAdapted.isStronglyPredictable_leftLimProcess_of_isCadlag hM_cadlag
    have heq : jumpProcess M = fun t ω ↦ M t ω + (-1 : ℝ) * leftLimProcess M t ω := by
      ext t ω; simp [jumpProcess_apply]; ring
    rw [heq]; exact hM_pred.add (hleft.const_mul (-1))
  let u : Set (ℝ≥0 × Ω) := {p : ℝ≥0 × Ω | 0 < jumpProcess M p.1 p.2}
  have hu : MeasurableSet[ℱ.predictable] u :=
    hjump_pred.measurable isOpen_Ioi.measurableSet
  obtain ⟨hasm, hint0⟩ :=
    integral_vectorMeasureIcc_section_eq_zero_of_predictable hM hM_cadlag hM_bv hg_int hg_le hu
  let ν : Ω → VectorMeasure ℝ≥0 ℝ := fun ω ↦ (hM_bv ω).vectorMeasureIcc (zero_le : (0 : ℝ≥0) ≤ T)
  have hrc (ω : Ω) (x : ℝ≥0) (_ : x ∈ Set.Icc (0 : ℝ≥0) T) :
      ContinuousWithinAt (fun t ↦ M t ω) (Set.Icc x T) x :=
    (continuousWithinAt_Ioi_iff_Ici.mp ((hM_cadlag ω).isRightContinuous x)).mono fun _ hy ↦ hy.1
  have hval (ω : Ω) : ν ω {t | (t, ω) ∈ u} =
      ∑' x : ({t : ℝ≥0 | t ∈ Set.Ioc 0 T ∧ 0 < jumpProcess M t ω} : Set ℝ≥0),
        jumpProcess M (x : ℝ≥0) ω := by
    have hrestrict := congrArg (fun μ : VectorMeasure ℝ≥0 ℝ ↦ μ {t | (t, ω) ∈ u})
      ((hM_bv ω).vectorMeasureIcc_restrict (zero_le : (0 : ℝ≥0) ≤ T))
    have hsec_meas : MeasurableSet {t : ℝ≥0 | (t, ω) ∈ u} :=
      (ℱ.predictable_le_prod u hu).preimage (measurable_id.prodMk measurable_const)
    rw [VectorMeasure.restrict_apply _ measurableSet_Ioc hsec_meas] at hrestrict
    have hcnt : ({t : ℝ≥0 | (t, ω) ∈ u} ∩ Set.Ioc 0 T).Countable :=
      (countable_jumpProcess_ne_zero (hM_cadlag ω)).mono fun t ht ↦ ne_of_gt ht.1
    rw [← hrestrict, vectorMeasureIcc_countable_eq_tsum (hM_bv ω) hcnt]
    let e : ({t : ℝ≥0 | (t, ω) ∈ u} ∩ Set.Ioc 0 T : Set ℝ≥0) ≃
        ({t : ℝ≥0 | t ∈ Set.Ioc 0 T ∧ 0 < jumpProcess M t ω} : Set ℝ≥0) :=
      Equiv.subtypeEquivRight fun t ↦ by simp [u, and_comm]
    rw [← Equiv.tsum_eq e]
    refine tsum_congr fun x ↦ ?_
    have hx_mem : (x : ℝ≥0) ∈ Set.Ioc 0 T := x.property.2
    have hsing := (hM_bv ω).vectorMeasureIcc_singleton zero_le
      (hrc ω (x : ℝ≥0) ⟨hx_mem.1.le, hx_mem.2⟩) hx_mem
    have he_val : ((e x : ℝ≥0)) = (x : ℝ≥0) := rfl
    rw [he_val]
    simpa only [ν, jumpProcess_apply, leftLimProcess_apply] using hsing
  have hnonneg (ω : Ω) : 0 ≤ ν ω {t | (t, ω) ∈ u} := by
    rw [hval ω]; exact tsum_nonneg fun x ↦ x.property.2.le
  have hint_fn : Integrable (fun ω ↦ ν ω {t | (t, ω) ∈ u}) P :=
    hg_int.mono' hasm (.of_forall fun ω ↦ by
      rw [Real.norm_eq_abs]
      exact (abs_vectorMeasureIcc_le_totalVariationProcess (hM_bv ω) _).trans (hg_le ω))
  have hae0 : (fun ω ↦ ν ω {t | (t, ω) ∈ u}) =ᵐ[P] 0 :=
    (integral_eq_zero_iff_of_nonneg hnonneg hint_fn).mp hint0
  filter_upwards [hae0] with ω hω t ht
  by_contra! hpos
  have hcnt : ({r : ℝ≥0 | r ∈ Set.Ioc 0 T ∧ 0 < jumpProcess M r ω} : Set ℝ≥0).Countable :=
    (countable_jumpProcess_ne_zero (hM_cadlag ω)).mono fun _ hr ↦ ne_of_gt hr.2
  have : Countable ({r : ℝ≥0 | r ∈ Set.Ioc 0 T ∧ 0 < jumpProcess M r ω} : Set ℝ≥0) :=
    hcnt.to_subtype
  have hsumm : Summable (fun x : ({r : ℝ≥0 | r ∈ Set.Ioc 0 T ∧ 0 < jumpProcess M r ω} : Set ℝ≥0) ↦
      jumpProcess M (x : ℝ≥0) ω) := by
    have hd : Pairwise (Disjoint on fun x : ({r : ℝ≥0 | r ∈ Set.Ioc 0 T ∧
        0 < jumpProcess M r ω} : Set ℝ≥0) ↦ ({(x : ℝ≥0)} : Set ℝ≥0)) := fun x y hxy ↦
      Set.disjoint_singleton.mpr (Subtype.coe_ne_coe.mpr hxy)
    have hhas := (ν ω).hasSum_of_disjoint_iUnion (fun _ ↦ measurableSet_singleton _) hd
    refine hhas.summable.congr fun x ↦ ?_
    have hx_mem : (x : ℝ≥0) ∈ Set.Ioc 0 T := x.property.1
    simpa only [ν, jumpProcess_apply, leftLimProcess_apply] using
      (hM_bv ω).vectorMeasureIcc_singleton zero_le (hrc ω (x : ℝ≥0) ⟨hx_mem.1.le, hx_mem.2⟩) hx_mem
  have hle : jumpProcess M t ω ≤ ν ω {r | (r, ω) ∈ u} := by
    rw [hval ω]
    exact hsumm.le_tsum (⟨t, ht, hpos⟩ : {r : ℝ≥0 | r ∈ Set.Ioc 0 T ∧ 0 < jumpProcess M r ω})
      fun y _ ↦ y.property.2.le
  simp only [Pi.zero_apply] at hω; linarith

private lemma ae_jumpProcess_eq_zero_of_martingale_of_majorant
    [IsFiniteMeasure P] {T : ℝ≥0} {M : ℝ≥0 → Ω → ℝ} {g : Ω → ℝ}
    (hM : Martingale (fun t ω ↦ M (min t T) ω) ℱ P)
    (hM_pred : IsStronglyPredictable ℱ M)
    (hM_cadlag : ∀ ω, IsCadlag (fun t ↦ M t ω))
    (hM_bv : ∀ ω, BoundedVariationOn (fun t ↦ M t ω) (Set.Icc 0 T))
    (hg_int : Integrable g P)
    (hg_le : ∀ ω, PaperLib.MeasureTheory.totalVariationProcess M 0 T ω ≤ g ω) :
    ∀ᵐ ω ∂P, ∀ t ∈ Set.Ioc 0 T, jumpProcess M t ω = 0 := by
  have hpos := ae_jumpProcess_nonpos_of_martingale_of_majorant
    hM hM_pred hM_cadlag hM_bv hg_int hg_le
  let M' : ℝ≥0 → Ω → ℝ := fun t ω ↦ -M t ω
  have hnegM : Martingale (fun t ω ↦ M' (min t T) ω) ℱ P := hM.neg
  have hneg_pred : IsStronglyPredictable ℱ M' := by
    have heq : M' = fun t ω ↦ (-1 : ℝ) * M t ω := by ext t ω; simp [M']
    rw [heq]; exact hM_pred.const_mul (-1 : ℝ)
  have hneg_cadlag (ω : Ω) : IsCadlag (fun t ↦ M' t ω) :=
    ⟨fun t ↦ ((hM_cadlag ω).isRightContinuous t).neg,
      fun t ↦ ⟨-Function.leftLim (fun s ↦ M s ω) t,
        ((hM_cadlag ω).tendsto_nhdsLT_leftLim t).neg⟩⟩
  have hneg_evar (ω : Ω) :
      eVariationOn (fun t ↦ M' t ω) (Set.Icc 0 T) = eVariationOn (fun t ↦ M t ω) (Set.Icc 0 T) := by
    simp only [eVariationOn, M', edist_neg_neg]
  have hneg_bv (ω : Ω) : BoundedVariationOn (fun t ↦ M' t ω) (Set.Icc 0 T) := by
    rw [BoundedVariationOn, hneg_evar ω]; exact hM_bv ω
  have hneg_le (ω : Ω) : PaperLib.MeasureTheory.totalVariationProcess M' 0 T ω ≤ g ω := by
    rw [PaperLib.MeasureTheory.totalVariationProcess_eq_toReal_eVariationOn M' zero_le ω,
      hneg_evar ω,
      ← PaperLib.MeasureTheory.totalVariationProcess_eq_toReal_eVariationOn M zero_le ω]
    exact hg_le ω
  have hneg := ae_jumpProcess_nonpos_of_martingale_of_majorant
    hnegM hneg_pred hneg_cadlag hneg_bv hg_int hneg_le
  filter_upwards [hpos, hneg] with ω hle hge t ht
  have hge' : -jumpProcess M t ω ≤ 0 := by
    have hlim : Function.leftLim (fun s ↦ M' s ω) t = -Function.leftLim (fun s ↦ M s ω) t := by
      have : (𝓝[<] t).NeBot := nhdsLT_neBot_of_exists_lt ⟨0, ht.1⟩
      exact leftLim_eq_of_tendsto ((hM_cadlag ω).tendsto_nhdsLT_leftLim t).neg
    have hjt := hge t ht
    rw [jumpProcess_apply, leftLimProcess_apply, hlim] at hjt
    rw [jumpProcess_apply, leftLimProcess_apply]
    dsimp only [M'] at hjt; linarith
  have hle' := hle t ht
  linarith

/-- Every strongly predictable càdlàg bounded-variation `(ℱ, P)`-martingale on `[0, T]` with
integrable total variation has zero jumps on `(0, T]` `P`-almost surely. -/
theorem ae_jumpProcess_eq_zero_of_martingale_of_isStronglyPredictable_bv_Icc
    [IsFiniteMeasure P] {T : ℝ≥0} {M : ℝ≥0 → Ω → ℝ}
    (hM : Martingale (fun t ω ↦ M (min t T) ω) ℱ P)
    (hM_pred : IsStronglyPredictable ℱ M)
    (hM_cadlag : ∀ ω, IsCadlag (fun t ↦ M t ω))
    (hM_bv : ∀ ω, BoundedVariationOn (fun t ↦ M t ω) (Set.Icc 0 T))
    (hM_int : Integrable (fun ω ↦ PaperLib.MeasureTheory.totalVariationProcess M 0 T ω) P) :
    ∀ᵐ ω ∂P, ∀ t ∈ Set.Ioc 0 T, jumpProcess M t ω = 0 :=
  ae_jumpProcess_eq_zero_of_martingale_of_majorant hM hM_pred hM_cadlag hM_bv hM_int fun _ ↦ le_rfl

private lemma continuousOn_Icc_of_isCadlag_of_jump_eq_zero {T : ℝ≥0} {M : ℝ≥0 → Ω → ℝ} {ω : Ω}
    (hc : IsCadlag (fun t ↦ M t ω)) (hjump : ∀ t ∈ Set.Ioc 0 T, jumpProcess M t ω = 0) :
    ContinuousOn (fun t ↦ M t ω) (Set.Icc 0 T) := by
  intro t ht
  by_cases ht0 : t = 0
  · subst ht0
    exact (continuousWithinAt_Ioi_iff_Ici.mp (hc.isRightContinuous 0)).mono fun _ hy ↦ hy.1
  · have hpos : (0 : ℝ≥0) < t := pos_iff_ne_zero.mpr ht0
    have hl : Function.leftLim (fun s ↦ M s ω) t = M t ω := by
      have h0 := hjump t ⟨hpos, ht.2⟩
      simp only [jumpProcess_apply, leftLimProcess_apply, sub_eq_zero] at h0
      exact h0.symm
    have hleft : ContinuousWithinAt (fun s ↦ M s ω) (Set.Iio t) t := by
      rw [ContinuousWithinAt, ← hl]; exact hc.tendsto_nhdsLT_leftLim t
    have hright : ContinuousWithinAt (fun s ↦ M s ω) (Set.Ici t) t :=
      continuousWithinAt_Ioi_iff_Ici.mp (hc.isRightContinuous t)
    have hcont : ContinuousAt (fun s ↦ M s ω) t := by
      rw [← continuousWithinAt_univ, ← Set.Iio_union_Ici (a := t)]
      exact hleft.union hright
    exact hcont.continuousWithinAt

/-- Every strongly predictable càdlàg bounded-variation `(ℱ, P)`-martingale on `[0, T]` with
integrable total variation is `P`-almost surely continuous on `[0, T]`. -/
theorem ae_continuousOn_Icc_of_martingale_of_isStronglyPredictable_bv_Icc
    [IsFiniteMeasure P] {T : ℝ≥0} {M : ℝ≥0 → Ω → ℝ}
    (hM : Martingale (fun t ω ↦ M (min t T) ω) ℱ P)
    (hM_pred : IsStronglyPredictable ℱ M)
    (hM_cadlag : ∀ ω, IsCadlag (fun t ↦ M t ω))
    (hM_bv : ∀ ω, BoundedVariationOn (fun t ↦ M t ω) (Set.Icc 0 T))
    (hM_int : Integrable (fun ω ↦ PaperLib.MeasureTheory.totalVariationProcess M 0 T ω) P) :
    ∀ᵐ ω ∂P, ContinuousOn (fun t ↦ M t ω) (Set.Icc 0 T) :=
  (ae_jumpProcess_eq_zero_of_martingale_of_isStronglyPredictable_bv_Icc
    hM hM_pred hM_cadlag hM_bv hM_int).mono fun ω hj ↦
    continuousOn_Icc_of_isCadlag_of_jump_eq_zero (hM_cadlag ω) hj

private lemma ae_eq_zero_of_martingale_of_majorant
    [IsFiniteMeasure P] {T : ℝ≥0} {M : ℝ≥0 → Ω → ℝ} {g : Ω → ℝ}
    (hM : Martingale (fun t ω ↦ M (min t T) ω) ℱ P)
    (hM_pred : IsStronglyPredictable ℱ M)
    (hM0 : M 0 =ᵐ[P] 0)
    (hM_cadlag : ∀ ω, IsCadlag (fun t ↦ M t ω))
    (hM_bv : ∀ ω, BoundedVariationOn (fun t ↦ M t ω) (Set.Icc 0 T))
    (hg_int : Integrable g P)
    (hg_le : ∀ ω, PaperLib.MeasureTheory.totalVariationProcess M 0 T ω ≤ g ω)
    {t : ℝ≥0} (ht : t ∈ Set.Icc 0 T) : M t =ᵐ[P] 0 := by
  have hcont := (ae_jumpProcess_eq_zero_of_martingale_of_majorant
    hM hM_pred hM_cadlag hM_bv hg_int hg_le).mono fun ω hj ↦
    continuousOn_Icc_of_isCadlag_of_jump_eq_zero (hM_cadlag ω) hj
  exact ae_eq_zero_of_locally_martingale_of_continuous_bv_Icc
    (Locally.of_prop hM) hM0 (hcont.mono fun ω hc ↦ ⟨hc, hM_bv ω⟩) ht

/-- **Meyer's predictable bounded-variation martingale vanishing theorem**: any strongly predictable
càdlàg bounded-variation `(ℱ, P)`-martingale on `[0, T]` with integrable total variation and
`M 0 =ᵐ[P] 0` satisfies `M t =ᵐ[P] 0` for every `t ∈ [0, T]`. -/
theorem ae_eq_zero_of_martingale_of_isStronglyPredictable_bv_Icc
    [IsFiniteMeasure P] {T : ℝ≥0} {M : ℝ≥0 → Ω → ℝ}
    (hM : Martingale (fun t ω ↦ M (min t T) ω) ℱ P)
    (hM_pred : IsStronglyPredictable ℱ M)
    (hM0 : M 0 =ᵐ[P] 0)
    (hM_cadlag : ∀ ω, IsCadlag (fun t ↦ M t ω))
    (hM_bv : ∀ ω, BoundedVariationOn (fun t ↦ M t ω) (Set.Icc 0 T))
    (hM_int : Integrable (fun ω ↦ PaperLib.MeasureTheory.totalVariationProcess M 0 T ω) P)
    {t : ℝ≥0} (ht : t ∈ Set.Icc 0 T) : M t =ᵐ[P] 0 :=
  ae_eq_zero_of_martingale_of_majorant hM hM_pred hM0 hM_cadlag hM_bv hM_int (fun _ ↦ le_rfl) ht

/-! ### Stopped-process predictability, local-martingale upgrade, and canonical uniqueness -/

private lemma measurableSet_gt_of_isStoppingTime {τ : Ω → WithTop ℝ≥0}
    (hτ : IsStoppingTime ℱ τ) (t : ℝ≥0) : MeasurableSet[ℱ t] {ω | τ ω < (t : WithTop ℝ≥0)} := by
  by_cases ht : t = 0
  · subst ht; simp
  · have hcov : {ω | τ ω < (t : WithTop ℝ≥0)} =
        ⋃ q : {q : ℚ // (0 : ℚ) ≤ q ∧ (q : ℝ) < (t : ℝ)},
          {ω | τ ω ≤ WithTop.some (⟨(q : ℝ), by exact_mod_cast q.property.1⟩ : ℝ≥0)} := by
      ext ω; simp only [Set.mem_ofPred_eq, Set.mem_iUnion, Subtype.exists]
      constructor
      · intro hlt
        cases h : τ ω with
        | top => rw [h] at hlt; exact absurd hlt not_top_lt
        | coe u =>
          have hut : (u : ℝ) < (t : ℝ) := by exact_mod_cast WithTop.coe_lt_coe.mp (h ▸ hlt)
          obtain ⟨q, huq, hqt⟩ := exists_rat_btwn hut
          have hq0 : (0 : ℚ) ≤ q := by
            exact_mod_cast (show (0 : ℝ) ≤ (q : ℝ) from u.val_nonneg.trans huq.le)
          refine ⟨q, ⟨hq0, hqt⟩, WithTop.coe_le_coe.mpr ?_⟩
          exact show (u : ℝ) ≤ (q : ℝ) from huq.le
      · rintro ⟨q, ⟨hq0, hqt⟩, hle⟩
        exact hle.trans_lt (WithTop.coe_lt_coe.mpr (show (q : ℝ) < (t : ℝ) from hqt))
    rw [hcov]
    refine MeasurableSet.iUnion fun q ↦
      ℱ.mono ?_ _ (hτ ⟨(q : ℝ), by exact_mod_cast q.property.1⟩)
    exact show (q.val : ℝ) ≤ (t : ℝ) from q.property.2.le

private lemma stronglyMeasurable_indicator_gt_stoppedValue
    {M : ℝ≥0 → Ω → ℝ} (hM : IsStronglyProgressive ℱ M)
    {τ : Ω → WithTop ℝ≥0} (hτ : IsStoppingTime ℱ τ) (t : ℝ≥0) :
    StronglyMeasurable[ℱ t]
      (fun ω ↦ if τ ω < (t : WithTop ℝ≥0) then stoppedValue M τ ω else 0) := by
  have hsm : StronglyMeasurable[ℱ t] (stoppedValue M (fun ω ↦ min (τ ω) (t : WithTop ℝ≥0))) :=
    (stronglyMeasurable_stoppedValue_of_le hM (hτ.min_const t) fun _ ↦ min_le_right _ _)
  have hmeas : MeasurableSet[ℱ t] {ω | τ ω < (t : WithTop ℝ≥0)} :=
    measurableSet_gt_of_isStoppingTime hτ t
  have heq : (fun ω ↦ if τ ω < (t : WithTop ℝ≥0) then stoppedValue M τ ω else 0) =
      {ω | τ ω < (t : WithTop ℝ≥0)}.indicator
        (stoppedValue M (fun ω ↦ min (τ ω) (t : WithTop ℝ≥0))) := by
    ext ω; simp only [Set.indicator_apply, Set.mem_ofPred_eq]
    split_ifs with hlt
    · simp only [stoppedValue, min_eq_left hlt.le]
    · rfl
  rw [heq]; exact hsm.indicator hmeas

private lemma untopA_coe_nnreal (a : ℝ≥0) : (a : WithTop ℝ≥0).untopA = a := rfl

private lemma min_coe_nnreal_untopA (s a : ℝ≥0) :
    (min (s : WithTop ℝ≥0) (a : WithTop ℝ≥0)).untopA = min s a := by
  rw [← WithTop.coe_min]; rfl

/-- Stopping a strongly predictable process at an arbitrary stopping time `τ` preserves strong
predictability on any raw filtration `ℱ` on `ℝ≥0`. -/
theorem isStronglyPredictable_stoppedProcess {M : ℝ≥0 → Ω → ℝ}
    (hM_pred : IsStronglyPredictable ℱ M) {τ : Ω → WithTop ℝ≥0} (hτ : IsStoppingTime ℱ τ) :
    IsStronglyPredictable ℱ (MeasureTheory.stoppedProcess M τ) := by
  have hle_adp : StronglyAdapted ℱ (fun t ω ↦ if (t : WithTop ℝ≥0) ≤ τ ω then (1 : ℝ) else 0) := by
    intro t
    have heq : (fun ω ↦ if (t : WithTop ℝ≥0) ≤ τ ω then (1 : ℝ) else 0) =
        {ω' | τ ω' < (t : WithTop ℝ≥0)}ᶜ.indicator (fun _ ↦ (1 : ℝ)) := by
      ext ω; simp only [Set.indicator_apply, Set.mem_compl_iff, Set.mem_ofPred_eq, not_lt]
    change StronglyMeasurable[ℱ t] (fun ω ↦ if (t : WithTop ℝ≥0) ≤ τ ω then (1 : ℝ) else 0)
    rw [heq]
    exact (stronglyMeasurable_const (b := (1 : ℝ))).indicator
      (measurableSet_gt_of_isStoppingTime hτ t).compl
  have hle_pred : IsStronglyPredictable ℱ
      (fun t ω ↦ if (t : WithTop ℝ≥0) ≤ τ ω then (1 : ℝ) else 0) := by
    refine hle_adp.isStronglyPredictable_of_isLeftContinuous fun ω t ↦ ?_
    by_cases h : (t : WithTop ℝ≥0) ≤ τ ω
    · have hev : (fun s : ℝ≥0 ↦ if (s : WithTop ℝ≥0) ≤ τ ω then (1 : ℝ) else 0) =ᶠ[𝓝[<] t]
          fun _ ↦ (1 : ℝ) := by
        filter_upwards [self_mem_nhdsWithin] with s (hs : s < t)
        exact ite_eq_left_iff.mpr fun hn ↦ absurd ((WithTop.coe_lt_coe.mpr hs).le.trans h) hn
      rw [ContinuousWithinAt, ite_eq_left_iff.mpr fun hn ↦ absurd h hn]
      exact tendsto_const_nhds.congr' hev.symm
    · push Not at h
      cases hτw : τ ω with
      | top => rw [hτw] at h; exact absurd h not_top_lt
      | coe u =>
        have hut : u < t := WithTop.coe_lt_coe.mp (hτw ▸ h)
        have hev : (fun s : ℝ≥0 ↦ if (s : WithTop ℝ≥0) ≤ (u : WithTop ℝ≥0) then (1 : ℝ) else 0)
            =ᶠ[𝓝[<] t] fun _ ↦ (0 : ℝ) := by
          filter_upwards [nhdsWithin_le_nhds (Ioi_mem_nhds hut)] with s (hs : u < s)
          exact ite_eq_right_iff.mpr fun hle ↦ absurd (WithTop.coe_lt_coe.mpr hs) (not_lt.mpr hle)
        rw [ContinuousWithinAt,
          ite_eq_right_iff.mpr fun hle ↦ absurd (WithTop.coe_lt_coe.mpr hut) (not_lt.mpr hle)]
        exact tendsto_const_nhds.congr' hev.symm
  have hgt_pred : IsStronglyPredictable ℱ
      (fun t ω ↦ if τ ω < (t : WithTop ℝ≥0) then stoppedValue M τ ω else 0) := by
    refine StronglyAdapted.isStronglyPredictable_of_isLeftContinuous
      (fun t ↦ stronglyMeasurable_indicator_gt_stoppedValue hM_pred.isStronglyProgressive hτ t)
      fun ω t ↦ ?_
    by_cases h : τ ω < (t : WithTop ℝ≥0)
    · cases hτw : τ ω with
      | top => rw [hτw] at h; exact absurd h not_top_lt
      | coe u =>
        have hut : u < t := WithTop.coe_lt_coe.mp (hτw ▸ h)
        have hev : (fun s : ℝ≥0 ↦ if (u : WithTop ℝ≥0) < (s : WithTop ℝ≥0) then
              stoppedValue M τ ω else 0) =ᶠ[𝓝[<] t] fun _ ↦ stoppedValue M τ ω := by
          filter_upwards [nhdsWithin_le_nhds (Ioi_mem_nhds hut)] with s (hs : u < s)
          exact ite_eq_left_iff.mpr fun hn ↦ absurd (WithTop.coe_lt_coe.mpr hs) hn
        rw [ContinuousWithinAt, ite_eq_left_iff.mpr fun hn ↦ absurd (WithTop.coe_lt_coe.mpr hut) hn]
        exact tendsto_const_nhds.congr' hev.symm
    · have hle : (t : WithTop ℝ≥0) ≤ τ ω := le_of_not_gt h
      have hev : (fun s : ℝ≥0 ↦ if τ ω < (s : WithTop ℝ≥0) then stoppedValue M τ ω else 0)
          =ᶠ[𝓝[<] t] fun _ ↦ (0 : ℝ) := by
        filter_upwards [self_mem_nhdsWithin] with s (hs : s < t)
        exact ite_eq_right_iff.mpr fun hlt ↦
          absurd hlt (not_lt_of_ge ((WithTop.coe_lt_coe.mpr hs).le.trans hle))
      rw [ContinuousWithinAt, ite_eq_right_iff.mpr fun hlt ↦ absurd hlt h]
      exact tendsto_const_nhds.congr' hev.symm
  have hprod : IsStronglyPredictable ℱ
      (fun t ω ↦ (if (t : WithTop ℝ≥0) ≤ τ ω then (1 : ℝ) else 0) * M t ω) :=
    StronglyMeasurable.mul hle_pred hM_pred
  have hdecomp : MeasureTheory.stoppedProcess M τ = fun (t : ℝ≥0) (ω : Ω) ↦
      (if (t : WithTop ℝ≥0) ≤ τ ω then (1 : ℝ) else 0) * M t ω +
        (if τ ω < (t : WithTop ℝ≥0) then stoppedValue M τ ω else 0) := by
    ext t ω; by_cases h : (t : WithTop ℝ≥0) ≤ τ ω
    · simp only [MeasureTheory.stoppedProcess, min_eq_left h, untopA_coe_nnreal,
        h, ↓reduceIte, one_mul, not_lt_of_ge h, add_zero]
    · have hlt : τ ω < (t : WithTop ℝ≥0) := lt_of_not_ge h
      simp only [MeasureTheory.stoppedProcess, stoppedValue, min_eq_right hlt.le,
        h, ↓reduceIte, zero_mul, hlt, zero_add]
  rw [hdecomp]; exact hprod.add hgt_pred

private lemma isCadlag_stoppedProcess {f : ℝ≥0 → ℝ} (hf : IsCadlag f) (u : WithTop ℝ≥0) :
    IsCadlag (fun t : ℝ≥0 ↦ f (min (t : WithTop ℝ≥0) u).untopA) := by
  cases u with
  | top => simpa only [min_top_right, untopA_coe_nnreal] using hf
  | coe a =>
    have hfn : (fun t : ℝ≥0 ↦ f (min (t : WithTop ℝ≥0) (a : WithTop ℝ≥0)).untopA) =
        fun t : ℝ≥0 ↦ f (min t a) := funext fun t ↦ congrArg f (min_coe_nnreal_untopA t a)
    rw [hfn]
    refine ⟨fun t ↦ ?_, fun t ↦ ?_⟩
    · by_cases hta : t < a
      · have hev : (fun s ↦ f (min s a)) =ᶠ[𝓝[>] t] f := by
          filter_upwards [nhdsWithin_le_nhds (Iio_mem_nhds hta)] with s (hs : s < a)
          simp [min_eq_left hs.le]
        rw [ContinuousWithinAt, min_eq_left hta.le]
        exact (hf.isRightContinuous t).tendsto.congr' hev.symm
      · have hat : a ≤ t := le_of_not_gt hta
        have hev : (fun s ↦ f (min s a)) =ᶠ[𝓝[>] t] fun _ ↦ f a := by
          filter_upwards [self_mem_nhdsWithin] with s (hs : t < s)
          simp [min_eq_right (hat.trans hs.le)]
        rw [ContinuousWithinAt, min_eq_right hat]
        exact tendsto_const_nhds.congr' hev.symm
    · by_cases hta : t ≤ a
      · refine ⟨Function.leftLim f t, (hf.tendsto_nhdsLT_leftLim t).congr' ?_⟩
        filter_upwards [self_mem_nhdsWithin] with s (hs : s < t)
        simp [min_eq_left (hs.le.trans hta)]
      · have hat : a < t := lt_of_not_ge hta
        refine ⟨f a, tendsto_const_nhds.congr' ?_⟩
        filter_upwards [nhdsWithin_le_nhds (Ioi_mem_nhds hat)] with s (hs : a < s)
        simp [min_eq_right hs.le]

private lemma eVariationOn_stoppedProcess_le {f : ℝ≥0 → ℝ} (u : WithTop ℝ≥0) (T : ℝ≥0) :
    eVariationOn (fun t : ℝ≥0 ↦ f (min (t : WithTop ℝ≥0) u).untopA) (Set.Icc 0 T) ≤
      eVariationOn f (Set.Icc 0 T) := by
  cases u with
  | top => simpa only [min_top_right, untopA_coe_nnreal] using le_rfl
  | coe a =>
    have hfn : (fun t : ℝ≥0 ↦ f (min (t : WithTop ℝ≥0) (a : WithTop ℝ≥0)).untopA) =
        f ∘ fun t : ℝ≥0 ↦ min t a := funext fun t ↦ congrArg f (min_coe_nnreal_untopA t a)
    rw [hfn]
    exact eVariationOn.comp_le_of_monotoneOn f (fun t ↦ min t a)
      (fun _ _ _ _ hle ↦ min_le_min_right a hle)
      fun t ht ↦ ⟨zero_le, (min_le_left t a).trans ht.2⟩

/-- **Meyer's predictable bounded-variation local-martingale vanishing theorem**: any strongly
predictable càdlàg bounded-variation `(ℱ, P)`-local martingale on `[0, T]` with integrable total
variation and `M 0 =ᵐ[P] 0` vanishes `P`-almost surely at every `t ∈ [0, T]`. -/
theorem ae_eq_zero_of_locally_martingale_of_isStronglyPredictable_bv_Icc
    [IsFiniteMeasure P] {T : ℝ≥0} {M : ℝ≥0 → Ω → ℝ}
    (hM : Locally (fun Y ↦ Martingale Y ℱ P) ℱ (fun t ω ↦ M (min t T) ω) P)
    (hM_pred : IsStronglyPredictable ℱ M)
    (hM0 : M 0 =ᵐ[P] 0)
    (hM_cadlag : ∀ ω, IsCadlag (fun t ↦ M t ω))
    (hM_bv : ∀ ω, BoundedVariationOn (fun t ↦ M t ω) (Set.Icc 0 T))
    (hM_int : Integrable (fun ω ↦ PaperLib.MeasureTheory.totalVariationProcess M 0 T ω) P)
    {t : ℝ≥0} (ht : t ∈ Set.Icc 0 T) : M t =ᵐ[P] 0 := by
  have hstop_zero (n : ℕ) :
      {ω | (⊥ : WithTop ℝ≥0) < hM.localSeq n ω}.indicator
        (MeasureTheory.stoppedProcess M (hM.localSeq n) t) =ᵐ[P] 0 := by
    let τ := hM.localSeq n
    have hτ : IsStoppingTime ℱ τ := hM.isLocalizingSequence_localSeq.isStoppingTime n
    let N : ℝ≥0 → Ω → ℝ := fun s ω ↦
      {ω' | (⊥ : WithTop ℝ≥0) < τ ω'}.indicator (MeasureTheory.stoppedProcess M τ s) ω
    have hN_mart : Martingale (fun s ω ↦ N (min s T) ω) ℱ P := by
      have hloc := hM.stoppedProcess_localSeq n
      convert hloc using 1
      ext s ω
      have hcomm := congrFun₂ (stoppedProcess_indicator_comm'
        (s := {ω' | (⊥ : WithTop ℝ≥0) < τ ω'}) (u := fun i ω' ↦ M (min i T) ω') (τ := τ)) s ω
      change {ω' | (⊥ : WithTop ℝ≥0) < τ ω'}.indicator
          (MeasureTheory.stoppedProcess M τ (min s T)) ω =
        MeasureTheory.stoppedProcess
          (fun i ↦ {ω' | (⊥ : WithTop ℝ≥0) < τ ω'}.indicator (fun ω' ↦ M (min i T) ω')) τ s ω
      rw [hcomm]; simp only [Set.indicator_apply, Set.mem_ofPred_eq]
      split_ifs with hp
      · cases hτw : τ ω with
        | top =>
          simp only [MeasureTheory.stoppedProcess, hτw, min_top_right, untopA_coe_nnreal]
        | coe a =>
          simp only [MeasureTheory.stoppedProcess, hτw, min_coe_nnreal_untopA]
          congr 1; rw [min_assoc, min_comm T a, ← min_assoc]
      · rfl
    have hN_pred : IsStronglyPredictable ℱ N := by
      have hind_adp : StronglyAdapted ℱ
          (fun _ ω ↦ if (⊥ : WithTop ℝ≥0) < τ ω then (1 : ℝ) else 0) := fun s ↦ by
        have heq : (fun ω ↦ if (⊥ : WithTop ℝ≥0) < τ ω then (1 : ℝ) else 0) =
            {ω | (⊥ : WithTop ℝ≥0) < τ ω}.indicator (fun _ ↦ (1 : ℝ)) := by
          ext ω; simp [Set.indicator_apply]
        rw [heq]
        exact (stronglyMeasurable_const (b := (1 : ℝ))).indicator
          (ℱ.mono bot_le _ (hτ.measurableSet_gt ⊥))
      have hind_pred := hind_adp.isStronglyPredictable_of_continuous fun _ ↦ continuous_const
      have heq : N = fun s ω ↦
          (if (⊥ : WithTop ℝ≥0) < τ ω then (1 : ℝ) else 0) *
            MeasureTheory.stoppedProcess M τ s ω := by
        ext s ω; simp [N, Set.indicator_apply]
      rw [heq]
      exact StronglyMeasurable.mul hind_pred (isStronglyPredictable_stoppedProcess hM_pred hτ)
    have hN0 : N 0 =ᵐ[P] 0 := by
      filter_upwards [hM0] with ω hω
      simp only [N, Set.indicator_apply, Set.mem_ofPred_eq, Pi.zero_apply] at hω ⊢
      split_ifs with hp
      · simp [MeasureTheory.stoppedProcess, hω]
      · rfl
    have hN_cadlag (ω : Ω) : IsCadlag (fun s ↦ N s ω) := by
      by_cases hp : (⊥ : WithTop ℝ≥0) < τ ω
      · have heq : (fun s : ℝ≥0 ↦ N s ω) =
            fun s : ℝ≥0 ↦ M (min (s : WithTop ℝ≥0) (τ ω)).untopA ω :=
          funext fun s ↦ by
            simp only [N, Set.indicator_apply, Set.mem_ofPred_eq, hp, ↓reduceIte,
              MeasureTheory.stoppedProcess]
        rw [heq]; exact isCadlag_stoppedProcess (hM_cadlag ω) (τ ω)
      · have heq : (fun s : ℝ≥0 ↦ N s ω) = fun _ ↦ (0 : ℝ) :=
          funext fun s ↦ by simp only [N, Set.indicator_apply, Set.mem_ofPred_eq, hp, ↓reduceIte]
        rw [heq]; exact continuous_const.isCadlag
    have hN_evar (ω : Ω) :
        eVariationOn (fun s ↦ N s ω) (Set.Icc 0 T) ≤
          eVariationOn (fun s ↦ M s ω) (Set.Icc 0 T) := by
      by_cases hp : (⊥ : WithTop ℝ≥0) < τ ω
      · have heq : (fun s : ℝ≥0 ↦ N s ω) =
            fun s : ℝ≥0 ↦ M (min (s : WithTop ℝ≥0) (τ ω)).untopA ω :=
          funext fun s ↦ by
            simp only [N, Set.indicator_apply, Set.mem_ofPred_eq, hp, ↓reduceIte,
              MeasureTheory.stoppedProcess]
        rw [heq]; exact eVariationOn_stoppedProcess_le (f := fun s ↦ M s ω) (τ ω) T
      · have heq : (fun s : ℝ≥0 ↦ N s ω) = fun _ ↦ (0 : ℝ) :=
          funext fun s ↦ by simp only [N, Set.indicator_apply, Set.mem_ofPred_eq, hp, ↓reduceIte]
        rw [heq, eVariationOn.constant_on (by rintro _ ⟨_, _, rfl⟩ _ ⟨_, _, rfl⟩; rfl)]
        exact zero_le
    have hN_bv (ω : Ω) : BoundedVariationOn (fun s ↦ N s ω) (Set.Icc 0 T) :=
      ne_top_of_le_ne_top (hM_bv ω) (hN_evar ω)
    exact ae_eq_zero_of_martingale_of_majorant hN_mart hN_pred hN0 hN_cadlag hN_bv hM_int
      (fun ω ↦ by
        rw [PaperLib.MeasureTheory.totalVariationProcess_eq_toReal_eVariationOn N zero_le ω,
          PaperLib.MeasureTheory.totalVariationProcess_eq_toReal_eVariationOn M zero_le ω]
        exact ENNReal.toReal_mono (hM_bv ω) (hN_evar ω)) ht
  have hall : ∀ᵐ ω ∂P, ∀ n : ℕ, {ω' | (⊥ : WithTop ℝ≥0) < hM.localSeq n ω'}.indicator
      (MeasureTheory.stoppedProcess M (hM.localSeq n) t) ω = 0 :=
    ae_all_iff.mpr hstop_zero
  filter_upwards [hall, hM.isLocalizingSequence_localSeq.tendsto_top] with ω hω htop
  obtain ⟨n, hn⟩ := (htop.eventually (Ioi_mem_nhds (WithTop.coe_lt_top t))).exists
  have hpos : ω ∈ {ω' | (⊥ : WithTop ℝ≥0) < hM.localSeq n ω'} :=
    lt_of_le_of_lt (bot_le : (⊥ : WithTop ℝ≥0) ≤ (t : WithTop ℝ≥0)) hn
  have h0 := hω n
  rw [Set.indicator_of_mem hpos, MeasureTheory.stoppedProcess,
    min_eq_left hn.le, untopA_coe_nnreal] at h0
  exact h0

/-- **Canonical uniqueness of special semimartingale decompositions (true martingale difference,
càdlàg drifts)**: no continuity assumption is needed on `A₁` or `A₂` and no path assumption is
needed on `M₁` or `M₂`. -/
theorem ae_eq_of_isSpecialSemimartingaleDecomp_of_martingale_cadlag [IsFiniteMeasure P]
    {T : ℝ≥0} {X : ℝ≥0 → Ω → ℝ} {X₀ X₀' : Ω → ℝ} {M₁ M₂ A₁ A₂ : ℝ≥0 → Ω → ℝ}
    (h₁ : IsSpecialSemimartingaleDecomp ℱ P T X X₀ M₁ A₁)
    (h₂ : IsSpecialSemimartingaleDecomp ℱ P T X X₀' M₂ A₂)
    (hM_mart : Martingale (M₁ - M₂) ℱ P)
    (hA₁_cadlag : ∀ ω, IsCadlag (fun t ↦ A₁ t ω))
    (hA₂_cadlag : ∀ ω, IsCadlag (fun t ↦ A₂ t ω))
    (hA_int : Integrable (fun ω ↦ PaperLib.MeasureTheory.totalVariationProcess (A₂ - A₁) 0 T ω) P) :
    (X₀ =ᵐ[P] X₀') ∧
      (∀ t ∈ Set.Icc 0 T, M₁ t =ᵐ[P] M₂ t) ∧
      (∀ t ∈ Set.Icc 0 T, A₁ t =ᵐ[P] A₂ t) := by
  have hinit : X₀ =ᵐ[P] X₀' := by
    have h0 : (0 : ℝ≥0) ∈ Set.Icc 0 T := ⟨le_rfl, zero_le⟩
    filter_upwards [h₁.ae_eq_add h0, h₂.ae_eq_add h0, h₁.martingale_zero, h₂.martingale_zero,
      h₁.drift_zero, h₂.drift_zero] with ω hx1 hx2 hm1 hm2 ha1 ha2
    simp only [Pi.zero_apply] at hm1 hm2 ha1 ha2; linarith
  have hD_eq (t : ℝ≥0) (ht : t ∈ Set.Icc 0 T) : (M₁ - M₂) t =ᵐ[P] (A₂ - A₁) t := by
    filter_upwards [h₁.ae_eq_add ht, h₂.ae_eq_add ht, hinit] with ω hx1 hx2 h0
    simp only [Pi.sub_apply]; linarith
  have hB_pred : IsStronglyPredictable ℱ (A₂ - A₁) := by
    have heq : A₂ - A₁ = fun t ω ↦ A₂ t ω + (-1 : ℝ) * A₁ t ω := by
      ext t ω; simp only [Pi.sub_apply]; ring
    rw [heq]
    exact h₂.isStronglyPredictable_drift.add (h₁.isStronglyPredictable_drift.const_mul (-1))
  have hB_mart : Martingale (fun t ω ↦ (A₂ - A₁) (min t T) ω) ℱ P := by
    simpa only [min_comm T _] using (hM_mart.const_min T).congr
      (fun t ↦ (hB_pred.stronglyAdapted (min T t)).mono (ℱ.mono (min_le_right T t)))
      (fun t ↦ hD_eq (min T t) ⟨zero_le, min_le_left _ _⟩)
  have hB_cadlag (ω : Ω) : IsCadlag (fun t ↦ (A₂ - A₁) t ω) :=
    ⟨fun t ↦ ((hA₂_cadlag ω).isRightContinuous t).sub ((hA₁_cadlag ω).isRightContinuous t),
      fun t ↦ ⟨Function.leftLim (fun s ↦ A₂ s ω) t - Function.leftLim (fun s ↦ A₁ s ω) t,
        ((hA₂_cadlag ω).tendsto_nhdsLT_leftLim t).sub ((hA₁_cadlag ω).tendsto_nhdsLT_leftLim t)⟩⟩
  have hB_bv (ω : Ω) : BoundedVariationOn (fun t ↦ (A₂ - A₁) t ω) (Set.Icc 0 T) := by
    have h1 : BoundedVariationOn (fun t ↦ A₁ t ω) (Set.Icc 0 T) := by
      simpa only [Set.univ_inter] using
        h₁.locallyBoundedVariationOn_drift ω 0 T (Set.mem_univ _) (Set.mem_univ _)
    have h2 : BoundedVariationOn (fun t ↦ A₂ t ω) (Set.Icc 0 T) := by
      simpa only [Set.univ_inter] using
        h₂.locallyBoundedVariationOn_drift ω 0 T (Set.mem_univ _) (Set.mem_univ _)
    exact h2.sub h1
  have hB_zero : (A₂ - A₁) 0 =ᵐ[P] 0 := by
    filter_upwards [h₁.drift_zero, h₂.drift_zero] with ω h1 h2
    simp only [Pi.sub_apply, Pi.zero_apply] at h1 h2 ⊢; rw [h1, h2, sub_self]
  have hB_vanish (t : ℝ≥0) (ht : t ∈ Set.Icc 0 T) : (A₂ - A₁) t =ᵐ[P] 0 :=
    ae_eq_zero_of_martingale_of_isStronglyPredictable_bv_Icc
      hB_mart hB_pred hB_zero hB_cadlag hB_bv hA_int ht
  refine ⟨hinit, fun t ht ↦ ?_, fun t ht ↦ ?_⟩
  · filter_upwards [hD_eq t ht, hB_vanish t ht] with ω hd hb
    simp only [Pi.sub_apply, Pi.zero_apply] at hd hb; linarith
  · filter_upwards [hB_vanish t ht] with ω hb
    simp only [Pi.sub_apply, Pi.zero_apply] at hb; linarith

private lemma ae_forall_eq_of_isRightContinuous {X Y : ℝ≥0 → Ω → ℝ}
    (hX : ∀ ω, IsRightContinuous (fun t ↦ X t ω)) (hY : ∀ ω, IsRightContinuous (fun t ↦ Y t ω))
    (heq : ∀ t : ℝ≥0, X t =ᵐ[P] Y t) : ∀ᵐ ω ∂P, ∀ t : ℝ≥0, X t ω = Y t ω := by
  have hall_dense : ∀ᵐ ω ∂P, ∀ n : ℕ, X (denseSeq ℝ≥0 n) ω = Y (denseSeq ℝ≥0 n) ω :=
    ae_all_iff.mpr fun n ↦ heq (denseSeq ℝ≥0 n)
  filter_upwards [hall_dense] with ω hω t
  by_contra hne
  have hopen : IsOpen {p : ℝ × ℝ | p.1 ≠ p.2} := isClosed_diagonal.isOpen_compl
  have hcont : ContinuousWithinAt (fun s ↦ (X s ω, Y s ω)) (Set.Ioi t) t :=
    (hX ω t).prodMk (hY ω t)
  have hgt : t < t + 1 := lt_add_of_pos_right t zero_lt_one
  obtain ⟨u, htu, hu⟩ := (mem_nhdsGT_iff_exists_Ioo_subset' hgt).mp
    (hcont (hopen.mem_nhds hne))
  obtain ⟨n, hn⟩ := (denseRange_denseSeq ℝ≥0).exists_mem_open isOpen_Ioo (nonempty_Ioo.mpr htu)
  exact hu hn (hω n)

/-- **Canonical uniqueness of special semimartingale decompositions (local martingale difference,
càdlàg processes)**: for càdlàg `M₁ - M₂`, `A₁`, `A₂` with integrable `totalVariationProcess
(A₂ - A₁) 0 T`, no continuity assumption on the drifts is required. -/
theorem ae_eq_of_isSpecialSemimartingaleDecomp_cadlag [IsFiniteMeasure P]
    {T : ℝ≥0} {X : ℝ≥0 → Ω → ℝ} {X₀ X₀' : Ω → ℝ} {M₁ M₂ A₁ A₂ : ℝ≥0 → Ω → ℝ}
    (h₁ : IsSpecialSemimartingaleDecomp ℱ P T X X₀ M₁ A₁)
    (h₂ : IsSpecialSemimartingaleDecomp ℱ P T X X₀' M₂ A₂)
    (hM_loc : Locally (fun Y ↦ Martingale Y ℱ P) ℱ (fun t ω ↦ (M₁ - M₂) (min t T) ω) P)
    (hM_rc : ∀ ω, IsRightContinuous (fun t ↦ (M₁ - M₂) t ω))
    (hA₁_cadlag : ∀ ω, IsCadlag (fun t ↦ A₁ t ω))
    (hA₂_cadlag : ∀ ω, IsCadlag (fun t ↦ A₂ t ω))
    (hA_int : Integrable (fun ω ↦ PaperLib.MeasureTheory.totalVariationProcess (A₂ - A₁) 0 T ω) P) :
    (X₀ =ᵐ[P] X₀') ∧
      (∀ t ∈ Set.Icc 0 T, M₁ t =ᵐ[P] M₂ t) ∧
      (∀ t ∈ Set.Icc 0 T, A₁ t =ᵐ[P] A₂ t) := by
  have hinit : X₀ =ᵐ[P] X₀' := by
    have h0 : (0 : ℝ≥0) ∈ Set.Icc 0 T := ⟨le_rfl, zero_le⟩
    filter_upwards [h₁.ae_eq_add h0, h₂.ae_eq_add h0, h₁.martingale_zero, h₂.martingale_zero,
      h₁.drift_zero, h₂.drift_zero] with ω hx1 hx2 hm1 hm2 ha1 ha2
    simp only [Pi.zero_apply] at hm1 hm2 ha1 ha2; linarith
  have hD_eq (t : ℝ≥0) (ht : t ∈ Set.Icc 0 T) : (M₁ - M₂) t =ᵐ[P] (A₂ - A₁) t := by
    filter_upwards [h₁.ae_eq_add ht, h₂.ae_eq_add ht, hinit] with ω hx1 hx2 h0
    simp only [Pi.sub_apply]; linarith
  have hB_pred : IsStronglyPredictable ℱ (A₂ - A₁) := by
    have heq : A₂ - A₁ = fun t ω ↦ A₂ t ω + (-1 : ℝ) * A₁ t ω := by
      ext t ω; simp only [Pi.sub_apply]; ring
    rw [heq]
    exact h₂.isStronglyPredictable_drift.add (h₁.isStronglyPredictable_drift.const_mul (-1))
  have hB_cadlag (ω : Ω) : IsCadlag (fun t ↦ (A₂ - A₁) t ω) :=
    ⟨fun t ↦ ((hA₂_cadlag ω).isRightContinuous t).sub ((hA₁_cadlag ω).isRightContinuous t),
      fun t ↦ ⟨Function.leftLim (fun s ↦ A₂ s ω) t - Function.leftLim (fun s ↦ A₁ s ω) t,
        ((hA₂_cadlag ω).tendsto_nhdsLT_leftLim t).sub ((hA₁_cadlag ω).tendsto_nhdsLT_leftLim t)⟩⟩
  have hB_bv (ω : Ω) : BoundedVariationOn (fun t ↦ (A₂ - A₁) t ω) (Set.Icc 0 T) := by
    have h1 : BoundedVariationOn (fun t ↦ A₁ t ω) (Set.Icc 0 T) := by
      simpa only [Set.univ_inter] using
        h₁.locallyBoundedVariationOn_drift ω 0 T (Set.mem_univ _) (Set.mem_univ _)
    have h2 : BoundedVariationOn (fun t ↦ A₂ t ω) (Set.Icc 0 T) := by
      simpa only [Set.univ_inter] using
        h₂.locallyBoundedVariationOn_drift ω 0 T (Set.mem_univ _) (Set.mem_univ _)
    exact h2.sub h1
  have hrc_min {f : ℝ≥0 → ℝ} (hf : IsRightContinuous f) :
      IsRightContinuous (fun t ↦ f (min t T)) := fun t ↦ by
    by_cases ht : t < T
    · have hev : (fun s ↦ f (min s T)) =ᶠ[𝓝[>] t] f := by
        filter_upwards [nhdsWithin_le_nhds (Iio_mem_nhds ht)] with s (hs : s < T)
        simp [min_eq_left hs.le]
      rw [ContinuousWithinAt, min_eq_left ht.le]; exact (hf t).tendsto.congr' hev.symm
    · have hTt : T ≤ t := le_of_not_gt ht
      have hev : (fun s ↦ f (min s T)) =ᶠ[𝓝[>] t] fun _ ↦ f T := by
        filter_upwards [self_mem_nhdsWithin] with s (hs : t < s)
        simp [min_eq_right (hTt.trans hs.le)]
      rw [ContinuousWithinAt, min_eq_right hTt]; exact tendsto_const_nhds.congr' hev.symm
  have hind : ∀ᵐ ω ∂P, ∀ t : ℝ≥0, (M₁ - M₂) (min t T) ω = (A₂ - A₁) (min t T) ω :=
    ae_forall_eq_of_isRightContinuous (fun ω ↦ hrc_min (hM_rc ω))
      (fun ω ↦ hrc_min (hB_cadlag ω).isRightContinuous)
      fun t ↦ hD_eq (min t T) ⟨zero_le, min_le_right _ _⟩
  have hB_clamped_pred : IsStronglyPredictable ℱ (fun t ω ↦ (A₂ - A₁) (min t T) ω) := by
    have heq : (fun t ω ↦ (A₂ - A₁) (min t T) ω) =
        MeasureTheory.stoppedProcess (A₂ - A₁) (fun _ ↦ (T : WithTop ℝ≥0)) := by
      ext t ω; simp only [MeasureTheory.stoppedProcess, min_coe_nnreal_untopA]
    rw [heq]; exact isStronglyPredictable_stoppedProcess hB_pred (isStoppingTime_const ℱ T)
  have hB_loc : Locally (fun Y ↦ Martingale Y ℱ P) ℱ (fun t ω ↦ (A₂ - A₁) (min t T) ω) P :=
    hB_clamped_pred.isStronglyProgressive.locally_martingale_of_ae_stopped_eq
      hM_loc.isLocalizingSequence_localSeq
      (fun n ↦ hM_loc.stoppedProcess_localSeq n) fun n s ↦ by
        filter_upwards [hind] with ω hω
        have h1 := congrFun₂ (stoppedProcess_indicator_comm'
          (s := {ω' | (⊥ : WithTop ℝ≥0) < hM_loc.localSeq n ω'})
          (u := fun t ω' ↦ (M₁ - M₂) (min t T) ω') (τ := hM_loc.localSeq n)) s ω
        have h2 := congrFun₂ (stoppedProcess_indicator_comm'
          (s := {ω' | (⊥ : WithTop ℝ≥0) < hM_loc.localSeq n ω'})
          (u := fun t ω' ↦ (A₂ - A₁) (min t T) ω') (τ := hM_loc.localSeq n)) s ω
        rw [h1, h2]
        by_cases hp : ω ∈ {ω' | (⊥ : WithTop ℝ≥0) < hM_loc.localSeq n ω'}
        · rw [Set.indicator_of_mem hp, Set.indicator_of_mem hp]
          exact hω _
        · rw [Set.indicator_of_notMem hp, Set.indicator_of_notMem hp]
  have hB_zero : (A₂ - A₁) 0 =ᵐ[P] 0 := by
    filter_upwards [h₁.drift_zero, h₂.drift_zero] with ω h1 h2
    simp only [Pi.sub_apply, Pi.zero_apply] at h1 h2 ⊢; rw [h1, h2, sub_self]
  have hB_vanish (t : ℝ≥0) (ht : t ∈ Set.Icc 0 T) : (A₂ - A₁) t =ᵐ[P] 0 :=
    ae_eq_zero_of_locally_martingale_of_isStronglyPredictable_bv_Icc
      hB_loc hB_pred hB_zero hB_cadlag hB_bv hA_int ht
  refine ⟨hinit, fun t ht ↦ ?_, fun t ht ↦ ?_⟩
  · filter_upwards [hD_eq t ht, hB_vanish t ht] with ω hd hb
    simp only [Pi.sub_apply, Pi.zero_apply] at hd hb; linarith
  · filter_upwards [hB_vanish t ht] with ω hb
    simp only [Pi.sub_apply, Pi.zero_apply] at hb; linarith

end MeyerVanishing

/-! ### Non-vacuity and sharpness witnesses on `Bool` -/

section Witnesses

private noncomputable abbrev coinProb : Measure Bool :=
  bernoulliMeasure true false ⟨1 / 2, by norm_num, by norm_num⟩

private def jumpFiltration : Filtration ℝ≥0 (inferInstance : MeasurableSpace Bool) where
  seq t := if (1 : ℝ≥0) ≤ t then inferInstance else ⊥
  mono' s t hst := by
    dsimp only; split_ifs with hs ht
    · exact le_rfl
    · exact absurd (hs.trans hst) ht
    · exact bot_le
    · exact le_rfl
  le' t := by split_ifs; exacts [le_rfl, bot_le]

private def jumpMartingale (t : ℝ≥0) (b : Bool) : ℝ :=
  if (1 : ℝ≥0) ≤ t then (if b then 1 else -1) else 0

/-- Positive witness on `Bool`: a nontrivial filtered probability space satisfying all hypotheses of
Meyer's predictable BV martingale vanishing theorem. -/
theorem exists_nontrivial_isStronglyPredictable_bv_martingale_vanishing :
    ∃ (μ : Measure Bool) (ℱ : Filtration ℝ≥0 (inferInstance : MeasurableSpace Bool))
      (M : ℝ≥0 → Bool → ℝ), Nontrivial Bool ∧ IsProbabilityMeasure μ ∧
      Martingale (fun t ω ↦ M (min t 1) ω) ℱ μ ∧ IsStronglyPredictable ℱ M ∧ M 0 =ᵐ[μ] 0 ∧
      (∀ ω, IsCadlag (fun t ↦ M t ω)) ∧
      (∀ ω, BoundedVariationOn (fun t ↦ M t ω) (Set.Icc 0 1)) ∧
      Integrable (fun ω ↦ PaperLib.MeasureTheory.totalVariationProcess M 0 1 ω) μ ∧
      ∀ t ∈ Set.Icc (0 : ℝ≥0) 1, M t =ᵐ[μ] 0 := by
  refine ⟨coinProb, jumpFiltration, 0, inferInstance, inferInstance,
    martingale_zero ℝ _ _, stronglyMeasurable_const, EventuallyEq.rfl,
    fun _ ↦ continuous_const.isCadlag,
    fun _ ↦ by
      change eVariationOn (fun _ : ℝ≥0 ↦ (0 : ℝ)) (Set.Icc 0 1) ≠ ⊤
      rw [eVariationOn.constant_on (by rintro _ ⟨_, _, rfl⟩ _ ⟨_, _, rfl⟩; rfl)]; simp,
    by
      have h0 :
          (fun ω : Bool ↦ PaperLib.MeasureTheory.totalVariationProcess (0 : ℝ≥0 → Bool → ℝ) 0 1 ω) =
            fun _ ↦ 0 := funext fun ω ↦ by
        rw [PaperLib.MeasureTheory.totalVariationProcess_eq_toReal_eVariationOn _ zero_le ω]
        change (eVariationOn (fun _ : ℝ≥0 ↦ (0 : ℝ)) (Set.Icc 0 1)).toReal = 0
        rw [eVariationOn.constant_on (by rintro _ ⟨_, _, rfl⟩ _ ⟨_, _, rfl⟩; rfl),
          ENNReal.toReal_zero]
      rw [h0]; exact integrable_zero _ _ _,
    fun _ _ ↦ EventuallyEq.rfl⟩

/-- Sharpness witness on `Bool`: dropping `IsStronglyPredictable` allows a genuine càdlàg
bounded-variation `(ℱ, μ)`-martingale with `M 0 = 0` and integrable total variation (`= 1`) that
does not vanish at `t = 1`. -/
theorem exists_nontrivial_cadlag_bv_martingale_not_vanishing :
    ∃ (μ : Measure Bool) (ℱ : Filtration ℝ≥0 (inferInstance : MeasurableSpace Bool))
      (M : ℝ≥0 → Bool → ℝ), Nontrivial Bool ∧ IsProbabilityMeasure μ ∧
      Martingale (fun t ω ↦ M (min t 1) ω) ℱ μ ∧ M 0 =ᵐ[μ] 0 ∧
      (∀ ω, IsCadlag (fun t ↦ M t ω)) ∧
      (∀ ω, BoundedVariationOn (fun t ↦ M t ω) (Set.Icc 0 1)) ∧
      Integrable (fun ω ↦ PaperLib.MeasureTheory.totalVariationProcess M 0 1 ω) μ ∧
      ¬ (M 1 =ᵐ[μ] 0) ∧ ¬ IsStronglyPredictable ℱ M := by
  have hadp : StronglyAdapted jumpFiltration (fun t ω ↦ jumpMartingale (min t 1) ω) := fun t ↦ by
    change StronglyMeasurable[jumpFiltration t] (fun ω ↦ jumpMartingale (min t 1) ω)
    by_cases ht : (1 : ℝ≥0) ≤ t
    · have h1 : jumpFiltration t = (inferInstance : MeasurableSpace Bool) := by
        simp [jumpFiltration, ht]
      rw [h1]; exact Measurable.stronglyMeasurable Measurable.of_discrete
    · have h0 : jumpFiltration t = ⊥ := by simp [jumpFiltration, ht]
      have hfn : (fun ω ↦ jumpMartingale (min t 1) ω) = fun _ ↦ (0 : ℝ) := funext fun ω ↦ by
        simp [jumpMartingale, min_eq_left (le_of_not_ge ht), ht]
      rw [h0, hfn]; exact stronglyMeasurable_const
  have hint0 : ∫ ω, (if ω then (1 : ℝ) else -1) ∂coinProb = 0 := by
    rw [integral_bernoulliMeasure]; norm_num
  have hmart : Martingale (fun t ω ↦ jumpMartingale (min t 1) ω) jumpFiltration coinProb := by
    rw [hadp.martingale_iff_setIntegral_eq fun _ ↦ Integrable.of_finite]
    intro s t hst A hA
    by_cases hs : (1 : ℝ≥0) ≤ s
    · have ht : (1 : ℝ≥0) ≤ t := hs.trans hst
      simp [jumpMartingale, min_eq_right hs, min_eq_right ht]
    · have h0 : jumpFiltration s = ⊥ := by simp [jumpFiltration, hs]
      rw [h0] at hA
      rcases MeasurableSpace.measurableSet_bot_iff.mp hA with rfl | rfl
      · simp
      · simp only [Measure.restrict_univ, jumpMartingale, min_eq_left (le_of_not_ge hs), hs,
          ↓reduceIte, integral_zero]
        by_cases ht : (1 : ℝ≥0) ≤ t
        · simpa only [min_eq_right ht, le_rfl, ↓reduceIte] using hint0.symm
        · simp [min_eq_left (le_of_not_ge ht), ht]
  have hcadlag (b : Bool) : IsCadlag (fun t ↦ jumpMartingale t b) := by
    let c : ℝ := if b then 1 else -1
    refine ⟨fun t ↦ ?_, fun t ↦ ?_⟩
    · by_cases ht : (1 : ℝ≥0) ≤ t
      · have hev : (fun s ↦ jumpMartingale s b) =ᶠ[𝓝[>] t] fun _ ↦ c := by
          filter_upwards [self_mem_nhdsWithin] with s (hs : t < s)
          simp [jumpMartingale, ht.trans hs.le, c]
        rw [ContinuousWithinAt, show jumpMartingale t b = c by simp [jumpMartingale, ht, c]]
        exact tendsto_const_nhds.congr' hev.symm
      · have hlt : t < 1 := lt_of_not_ge ht
        have hev : (fun s ↦ jumpMartingale s b) =ᶠ[𝓝[>] t] fun _ ↦ (0 : ℝ) := by
          filter_upwards [nhdsWithin_le_nhds (Iio_mem_nhds hlt)] with s (hs : s < 1)
          simp [jumpMartingale, not_le_of_gt hs]
        rw [ContinuousWithinAt, show jumpMartingale t b = 0 by simp [jumpMartingale, ht]]
        exact tendsto_const_nhds.congr' hev.symm
    · by_cases ht : (1 : ℝ≥0) < t
      · refine ⟨c, tendsto_const_nhds.congr' ?_⟩
        filter_upwards [nhdsWithin_le_nhds (Ioi_mem_nhds ht)] with s (hs : 1 < s)
        simp [jumpMartingale, hs.le, c]
      · refine ⟨0, tendsto_const_nhds.congr' ?_⟩
        filter_upwards [self_mem_nhdsWithin] with s (hs : s < t)
        simp [jumpMartingale, not_le_of_gt (hs.trans_le (le_of_not_gt ht))]
  have hbv (b : Bool) : BoundedVariationOn (fun t ↦ jumpMartingale t b) (Set.Icc 0 1) := by
    have hmono : MonotoneOn (fun t ↦ if (1 : ℝ≥0) ≤ t then (1 : ℝ) else 0) (Set.Icc 0 1) := by
      intro x _ y _ hxy
      dsimp only; split_ifs with hx hy
      · exact le_rfl
      · exact absurd (hx.trans hxy) hy
      · norm_num
      · exact le_rfl
    have hbv1 : BoundedVariationOn (fun t ↦ if (1 : ℝ≥0) ≤ t then (1 : ℝ) else 0) (Set.Icc 0 1) :=
      hmono.boundedVariationOn (C := 1) fun x _ ↦ by split_ifs <;> norm_num
    have hbv0 : BoundedVariationOn (fun _ : ℝ≥0 ↦ (0 : ℝ)) (Set.Icc 0 1) := by
      change eVariationOn (fun _ : ℝ≥0 ↦ (0 : ℝ)) (Set.Icc 0 1) ≠ ⊤
      rw [eVariationOn.constant_on (by rintro _ ⟨_, _, rfl⟩ _ ⟨_, _, rfl⟩; rfl)]; simp
    cases b
    · have hneg : (fun t ↦ jumpMartingale t false) =
          fun t ↦ (0 : ℝ) - (if (1 : ℝ≥0) ≤ t then (1 : ℝ) else 0) := funext fun t ↦ by
        simp only [jumpMartingale, Bool.false_eq_true, ↓reduceIte]; split_ifs <;> norm_num
      rw [hneg]; exact hbv0.sub hbv1
    · exact hbv1
  have hnot0 : ¬ (jumpMartingale 1 =ᵐ[coinProb] 0) := by
    intro h
    have hpt : ∫ ω, (jumpMartingale 1 ω) ^ 2 ∂coinProb = 0 := by
      have h0 : (fun ω ↦ (jumpMartingale 1 ω) ^ 2) =ᵐ[coinProb] fun _ ↦ (0 : ℝ) :=
        h.mono fun ω hω ↦ by simp only [Pi.zero_apply] at hω; simp [hω]
      rw [integral_congr_ae h0, integral_zero]
    have hval : ∫ ω, (jumpMartingale 1 ω) ^ 2 ∂coinProb = 1 := by
      have hsq : (fun ω : Bool ↦ (jumpMartingale 1 ω) ^ 2) = fun _ ↦ (1 : ℝ) := funext fun b ↦ by
        cases b <;> simp [jumpMartingale]
      rw [hsq, integral_const]; simp
    linarith
  refine ⟨coinProb, jumpFiltration, jumpMartingale, inferInstance, inferInstance, hmart,
    .of_forall fun _ ↦ by simp [jumpMartingale], hcadlag, hbv, Integrable.of_finite, hnot0,
    fun hpred ↦ hnot0 (ae_eq_zero_of_martingale_of_isStronglyPredictable_bv_Icc hmart hpred
      (.of_forall fun _ ↦ by simp [jumpMartingale]) hcadlag hbv Integrable.of_finite
      ⟨zero_le, le_rfl⟩)⟩

end Witnesses

end PaperLib.ProbabilityTheory
