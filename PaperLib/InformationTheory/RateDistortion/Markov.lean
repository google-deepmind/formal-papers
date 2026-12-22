module

public import PaperLib.Probability.GraphicalModel.Graphoid

import Mathlib.MeasureTheory.Function.FactorsThrough
import Mathlib.MeasureTheory.Integral.Prod
import TauCeti.Probability.ConditionalProbability

/-!
# Conditioning, Mixture, and Radon–Nikodym Properties of Markov Chains

Preservation of measure-theoretic conditional independence (`SubsigmaCondIndep`) under
conditioning on events in the conditioning $\sigma$-algebra, under finite mixtures with disjoint
supports, and under piecewise switching with an independent variable, together with pushforward
invariance, Radon–Nikodym and finite-alphabet probability-product characterizations, the
Markov conditional expectation identity for nonnegative measurable functions, and canonical
finite-state Markov couplings `markovCoupling`.

## Main declarations

- `ProbabilityTheory.SubsigmaCondIndep.cond`
- `ProbabilityTheory.SubsigmaCondIndep.sigma_mixture`
- `ProbabilityTheory.SubsigmaCondIndep.piecewise_indep`
- `ProbabilityTheory.subsigmaCondIndep_map_triple_iff`
- `ProbabilityTheory.subsigmaCondIndep_iff_rnDeriv_factor`
- `ProbabilityTheory.subsigmaCondIndep_iff_measureReal_factor`
- `ProbabilityTheory.setIntegral_mul_of_subsigmaCondIndep`
- `ProbabilityTheory.map_restrict_eq_withDensity_of_subsigmaCondIndep`
- `ProbabilityTheory.lintegral_restrict_eq_lintegral_rnDeriv_mul`
- `ProbabilityTheory.integrableOn_iff_integrable_rnDeriv_mul_of_subsigmaCondIndep`
- `InformationTheory.markovCoupling`, `InformationTheory.markovCoupling_def`,
  `InformationTheory.markovCoupling_apply`, `InformationTheory.markovCoupling_smul_add_smul`,
  `InformationTheory.markovCoupling_map_snd`,
  `InformationTheory.markovCoupling_isProbabilityMeasure`,
  `InformationTheory.markovCoupling_map_fst_snd`,
  `InformationTheory.markovCoupling_restrict_fst_map_snd`,
  `InformationTheory.markovCoupling_subsigmaCondIndep`, `InformationTheory.markovCoupling_eq_self`,
  `InformationTheory.markovCoupling_map_prod_snd`,
  `InformationTheory.markovCoupling_restrict_snd_fst`.

## References

* Jiakun Liu, H. Vincent Poor, Iickho Song, Wenyi Zhang, *A Rate-Distortion Analysis for
  Composite Sources Under Subsource-Dependent Fidelity Criteria*, arXiv:2405.11818 (2024)
  (source licensed under CC BY 4.0).
-/

public section

noncomputable section

open scoped BigOperators ENNReal NNReal
open Function MeasureTheory ProbabilityTheory Set

namespace ProbabilityTheory

private lemma comap_prodMk {Ω β γ : Type*} [MeasurableSpace β]
    [MeasurableSpace γ] (V : Ω → β) (W : Ω → γ) :
    MeasurableSpace.comap W ‹_› ⊔ MeasurableSpace.comap V ‹_› =
      MeasurableSpace.comap (fun ω ↦ (V ω, W ω)) inferInstance := by
  refine le_antisymm (sup_le ?_ ?_) ?_
  · rintro _ ⟨C, hC, rfl⟩
    exact ⟨Set.univ ×ˢ C, MeasurableSet.univ.prod hC, by ext ω; simp⟩
  · rintro _ ⟨B, hB, rfl⟩
    exact ⟨B ×ˢ Set.univ, hB.prod MeasurableSet.univ, by ext ω; simp⟩
  · rintro _ ⟨A, hA, rfl⟩
    refine MeasurableSpace.induction_on_inter
      (C := fun A _ ↦ MeasurableSet[MeasurableSpace.comap W ‹_› ⊔ MeasurableSpace.comap V ‹_›]
        ((fun ω ↦ (V ω, W ω)) ⁻¹' A))
      generateFrom_prod.symm isPiSystem_prod (by simp)
      (by rintro _ ⟨B, hB, C, hC, rfl⟩
          exact (le_sup_right (a := MeasurableSpace.comap W ‹_›)
              (b := MeasurableSpace.comap V ‹_›) _ ⟨B, hB, rfl⟩).inter
            (le_sup_left (a := MeasurableSpace.comap W ‹_›)
              (b := MeasurableSpace.comap V ‹_›) _ ⟨C, hC, rfl⟩))
      (by intro t _ ht; exact ht.compl)
      (by intro f _ _ hf_ind
          rw [Set.preimage_iUnion]
          exact MeasurableSet.iUnion
            (m := MeasurableSpace.comap W ‹_› ⊔ MeasurableSpace.comap V ‹_›) hf_ind) A hA

private lemma condExp_indicator_eq_rnDeriv {Ω α : Type*} [mΩ : MeasurableSpace Ω]
    [MeasurableSpace α] {P : Measure Ω} [IsProbabilityMeasure P] {V : Ω → α}
    (hV : Measurable V) {E : Set Ω} (hE : MeasurableSet E) :
    P[E.indicator (fun _ ↦ (1 : ℝ)) | MeasurableSpace.comap V ‹_›] =ᵐ[P]
      fun ω ↦ (((P.restrict E).map V).rnDeriv (P.map V) (V ω)).toReal := by
  have hmV : MeasurableSpace.comap V ‹_› ≤ mΩ := hV.comap_le
  have hle : (P.restrict E).map V ≤ P.map V := Measure.map_mono Measure.restrict_le_self hV
  have hac : (P.restrict E).map V ≪ P.map V := Measure.absolutelyContinuous_of_le hle
  have hsm : StronglyMeasurable[MeasurableSpace.comap V ‹_›]
      (fun ω ↦ (((P.restrict E).map V).rnDeriv (P.map V) (V ω)).toReal) :=
    (Measure.measurable_rnDeriv _ _).ennreal_toReal.stronglyMeasurable.comp_measurable
      (measurable_iff_comap_le.mpr le_rfl)
  have hint : Integrable
      (fun ω ↦ (((P.restrict E).map V).rnDeriv (P.map V) (V ω)).toReal) P := by
    refine Integrable.mono' (integrable_const (1 : ℝ)) (hsm.aestronglyMeasurable.mono hmV) ?_
    filter_upwards [ae_of_ae_map hV.aemeasurable (Measure.rnDeriv_le_one_of_le hle)] with ω hω
    rw [Real.norm_of_nonneg ENNReal.toReal_nonneg]
    exact ENNReal.toReal_le_of_le_ofReal zero_le_one (by simpa using hω)
  refine (ae_eq_condExp_of_forall_setIntegral_eq hmV
    ((integrable_const (1 : ℝ)).indicator hE)
    (fun _ _ _ ↦ hint.integrableOn) ?_ hsm.aestronglyMeasurable).symm
  rintro _ ⟨B, hB, rfl⟩ _
  rw [← setIntegral_map hB
    (Measure.measurable_rnDeriv _ _).ennreal_toReal.aestronglyMeasurable hV.aemeasurable,
    integral_toReal (Measure.measurable_rnDeriv _ _).aemeasurable.restrict
      (ae_restrict_of_ae (Measure.rnDeriv_lt_top _ _)),
    Measure.setLIntegral_rnDeriv hac (s := B),
    setIntegral_indicator hE, setIntegral_const, smul_eq_mul, mul_one,
    Measure.map_apply hV hB, Measure.restrict_apply (hV hB), Measure.real, Set.inter_comm]

/-- Conditioning on an event measurable with respect to the conditioning $\sigma$-algebra preserves
`SubsigmaCondIndep`. -/
theorem SubsigmaCondIndep.cond {Ω : Type*} {mΩ : MeasurableSpace Ω}
    {m' m₁ m₂ : MeasurableSpace Ω} {μ : @Measure Ω mΩ} [IsFiniteMeasure μ]
    (hm' : m' ≤ mΩ) (hm₁ : m₁ ≤ mΩ) (hm₂ : m₂ ≤ mΩ)
    (h : SubsigmaCondIndep m' m₁ m₂ μ) {B : Set Ω} (hB : MeasurableSet[m'] B) :
    SubsigmaCondIndep m' m₁ m₂ (μ[|B]) := by
  rcases eq_or_ne (μ B) 0 with hB0 | hB_ne
  · intro t₁ _ t₂ _
    have hμ0 : μ[|B] = 0 := by
      rw [ProbabilityTheory.cond, hB0, Measure.restrict_eq_zero.mpr hB0, smul_zero]
    rw [hμ0]
    simp [Filter.EventuallyEq]
  · have : IsProbabilityMeasure (μ[|B]) := cond_isProbabilityMeasure hB_ne
    have hce_eq : ∀ {f : Ω → ℝ}, Integrable f μ → (μ[|B])[f | m'] =ᵐ[μ[|B]] μ[f | m'] := by
      intro f hf
      have hfB : Integrable f (μ[|B]) :=
        hf.integrableOn.smul_measure (ENNReal.inv_ne_top.mpr hB_ne)
      refine (ae_eq_condExp_of_forall_setIntegral_eq hm' hfB
        (fun s _ _ ↦ (integrable_condExp.integrableOn.smul_measure
          (ENNReal.inv_ne_top.mpr hB_ne)).integrableOn)
        (fun s hs _ ↦ ?_) stronglyMeasurable_condExp.aestronglyMeasurable).symm
      rw [ProbabilityTheory.cond, Measure.restrict_smul, integral_smul_measure,
        integral_smul_measure, Measure.restrict_restrict (hm' _ hs),
        setIntegral_condExp hm' hf (hs.inter hB)]
    intro t₁ ht₁ t₂ ht₂
    have h1 := hce_eq ((integrable_const (1 : ℝ)).indicator ((hm₁ _ ht₁).inter (hm₂ _ ht₂)))
    have h2 := hce_eq ((integrable_const (1 : ℝ)).indicator (hm₁ _ ht₁))
    have h3 := hce_eq ((integrable_const (1 : ℝ)).indicator (hm₂ _ ht₂))
    have hbase : μ[(t₁ ∩ t₂).indicator (fun _ ↦ (1 : ℝ)) | m'] =ᵐ[μ[|B]]
        μ[t₁.indicator (fun _ ↦ (1 : ℝ)) | m'] * μ[t₂.indicator (fun _ ↦ (1 : ℝ)) | m'] :=
      cond_absolutelyContinuous.ae_le (h ht₁ ht₂)
    filter_upwards [h1, h2, h3, hbase] with ω e1 e2 e3 eb
    simp only [Pi.mul_apply, e1, e2, e3, eb]

/-- Disjoint-support finite mixture preservation of `SubsigmaCondIndep`: if a finite-valued mixing
variable `Q_rv` selects conditional distributions supported on pairwise disjoint measurable sets
`B q`, and conditional independence holds within each positive-probability stratum, then it holds
unconditionally. -/
theorem SubsigmaCondIndep.sigma_mixture
    {Ω Q S Y Z : Type*} [mΩ : MeasurableSpace Ω] [Finite Q] [MeasurableSpace Q]
    [MeasurableSingletonClass Q] [MeasurableSpace S] [MeasurableSpace Y] [MeasurableSpace Z]
    {P : Measure Ω} [IsProbabilityMeasure P] {Q_rv : Ω → Q} {V_rv : Ω → S}
    {Y_rv : Ω → Y} {Z_rv : Ω → Z} (hQ : Measurable Q_rv) (hV : Measurable V_rv)
    (hY : Measurable Y_rv) (hZ : Measurable Z_rv) {B : Q → Set Y}
    (hB_meas : ∀ q, MeasurableSet (B q)) (hB_disj : Pairwise (Disjoint on B))
    (hB_supp : ∀ q, P (Q_rv ⁻¹' {q} ∩ Y_rv ⁻¹' (B q)ᶜ) = 0)
    (hCI : ∀ q, P (Q_rv ⁻¹' {q}) ≠ 0 →
      SubsigmaCondIndep (MeasurableSpace.comap Y_rv ‹_›)
        (MeasurableSpace.comap V_rv ‹_›) (MeasurableSpace.comap Z_rv ‹_›) (P[|Q_rv ⁻¹' {q}])) :
    SubsigmaCondIndep (MeasurableSpace.comap Y_rv ‹_›)
      (MeasurableSpace.comap V_rv ‹_›) (MeasurableSpace.comap Z_rv ‹_›) P := by
  have : Fintype Q := Fintype.ofFinite Q
  have hmY : MeasurableSpace.comap Y_rv ‹_› ≤ mΩ := hY.comap_le
  have hmV : MeasurableSpace.comap V_rv ‹_› ≤ mΩ := hV.comap_le
  have hmZ : MeasurableSpace.comap Z_rv ‹_› ≤ mΩ := hZ.comap_le
  rw [subsigmaCondIndep_iff_condExp_indicator_eq hmY hmV hmZ]
  intro t₁ ht₁
  let f : Ω → ℝ := t₁.indicator (fun _ ↦ (1 : ℝ))
  have hf_int : Integrable f P := (integrable_const (1 : ℝ)).indicator (hmV _ ht₁)
  have hex : ∀ q : Q, ∃ h_q : Y → ℝ, StronglyMeasurable h_q ∧
      (P[|Q_rv ⁻¹' {q}])[f | MeasurableSpace.comap Y_rv ‹_›] = h_q ∘ Y_rv := fun q ↦
    (stronglyMeasurable_condExp (μ := P[|Q_rv ⁻¹' {q}])
      (m := MeasurableSpace.comap Y_rv ‹_›) (f := f)).exists_eq_measurable_comp
  choose h_q hh_sm hh_eq using hex
  let gY : Y → ℝ := fun y ↦ ∑ q : Q, (B q).indicator (h_q q) y
  have hgY_meas : Measurable gY :=
    Finset.measurable_sum _ fun q _ ↦ (hh_sm q).measurable.indicator (hB_meas q)
  let g : Ω → ℝ := gY ∘ Y_rv
  have hg_sm : StronglyMeasurable[MeasurableSpace.comap Y_rv ‹_›] g :=
    hgY_meas.stronglyMeasurable.comp_measurable (measurable_iff_comap_le.mpr le_rfl)
  have hg_ae_q : ∀ q : Q, P (Q_rv ⁻¹' {q}) ≠ 0 →
      g =ᵐ[P[|Q_rv ⁻¹' {q}]] (P[|Q_rv ⁻¹' {q}])[f | MeasurableSpace.comap Y_rv ‹_›] := by
    intro q hq
    have hB_ae : ∀ᵐ ω ∂(P[|Q_rv ⁻¹' {q}]), Y_rv ω ∈ B q := by
      rw [ae_iff]
      have hsub : {ω | ¬ Y_rv ω ∈ B q} ⊆ Y_rv ⁻¹' (B q)ᶜ := fun ω hω ↦ hω
      refine measure_mono_null hsub ?_
      rw [cond_apply (hQ (measurableSet_singleton q)), mul_eq_zero]
      right
      exact hB_supp q
    filter_upwards [hB_ae] with ω hω
    dsimp [g, gY]
    rw [Finset.sum_eq_single q]
    · rw [Set.indicator_of_mem hω, hh_eq q, Function.comp_apply]
    · intro q' _ hq'
      have hnot : Y_rv ω ∉ B q' := Set.disjoint_left.mp (hB_disj hq'.symm) hω
      simp [hnot]
    · intro hmem; exact False.elim (hmem (Finset.mem_univ q))
  have hg_int : Integrable g P := by
    refine ⟨hg_sm.aestronglyMeasurable.mono hmY, ?_⟩
    have hpart : (⋃ q : Q, Q_rv ⁻¹' {q}) = Set.univ := by
      rw [← Set.preimage_iUnion, show (⋃ q : Q, ({q} : Set Q)) = Set.univ by ext q; simp,
        Set.preimage_univ]
    have hdisj : Pairwise (Disjoint on fun q : Q ↦ Q_rv ⁻¹' {q}) :=
      fun i j hij ↦ Disjoint.preimage Q_rv (Set.disjoint_singleton.mpr hij)
    rw [HasFiniteIntegral, ← setLIntegral_univ, ← hpart,
      lintegral_iUnion (fun q ↦ hQ (measurableSet_singleton q)) hdisj,
      tsum_fintype, ENNReal.sum_lt_top]
    intro q _
    rcases eq_or_ne (P (Q_rv ⁻¹' {q})) 0 with hq0 | hq_ne
    · rw [setLIntegral_measure_zero _ _ hq0]
      exact ENNReal.zero_lt_top
    · have : IsProbabilityMeasure (P[|Q_rv ⁻¹' {q}]) := cond_isProbabilityMeasure hq_ne
      have hint_q : Integrable g (P[|Q_rv ⁻¹' {q}]) :=
        integrable_condExp.congr (hg_ae_q q hq_ne).symm
      have hfin_q : HasFiniteIntegral g (P[|Q_rv ⁻¹' {q}]) := hint_q.2
      rw [HasFiniteIntegral, ProbabilityTheory.cond, lintegral_smul_measure] at hfin_q
      have hinv_ne : (P (Q_rv ⁻¹' {q}))⁻¹ ≠ 0 := ENNReal.inv_ne_zero.mpr (measure_ne_top P _)
      by_contra htop
      rw [not_lt, top_le_iff] at htop
      rw [htop, smul_eq_mul, ENNReal.mul_top hinv_ne] at hfin_q
      exact lt_irrefl ⊤ hfin_q
  have hg_setInt : ∀ s : Set Ω,
      MeasurableSet[MeasurableSpace.comap Z_rv ‹_› ⊔ MeasurableSpace.comap Y_rv ‹_›] s →
      ∫ ω in s, g ω ∂P = ∫ ω in s, f ω ∂P := by
    intro s hs
    have hs_meas : MeasurableSet s := sup_le hmZ hmY _ hs
    have hpart : (⋃ q : Q, s ∩ Q_rv ⁻¹' {q}) = s := by
      rw [← Set.inter_iUnion, ← Set.preimage_iUnion,
        show (⋃ q : Q, ({q} : Set Q)) = Set.univ by ext q; simp, Set.preimage_univ,
        Set.inter_univ]
    have hdisj : Pairwise (Disjoint on fun q : Q ↦ s ∩ Q_rv ⁻¹' {q}) :=
      fun i j hij ↦ (Disjoint.preimage Q_rv (Set.disjoint_singleton.mpr hij)).mono
        Set.inter_subset_right Set.inter_subset_right
    have h_sum_g := hasSum_integral_iUnion (fun q ↦ hs_meas.inter (hQ (measurableSet_singleton q)))
      hdisj hg_int.integrableOn
    have h_sum_f := hasSum_integral_iUnion (fun q ↦ hs_meas.inter (hQ (measurableSet_singleton q)))
      hdisj hf_int.integrableOn
    rw [hpart] at h_sum_g h_sum_f
    rw [← h_sum_g.tsum_eq, ← h_sum_f.tsum_eq]
    refine tsum_congr fun q ↦ ?_
    rcases eq_or_ne (P (Q_rv ⁻¹' {q})) 0 with hq0 | hq_ne
    · have h0 : P (s ∩ Q_rv ⁻¹' {q}) = 0 := measure_mono_null Set.inter_subset_right hq0
      rw [setIntegral_measure_zero _ h0, setIntegral_measure_zero _ h0]
    · have : IsProbabilityMeasure (P[|Q_rv ⁻¹' {q}]) := cond_isProbabilityMeasure hq_ne
      have hproj := (subsigmaCondIndep_iff_condExp_indicator_eq hmY hmV hmZ).mp (hCI q hq_ne) ht₁
      have h_ae_s : g =ᵐ[P[|Q_rv ⁻¹' {q}]]
          (P[|Q_rv ⁻¹' {q}])[f | MeasurableSpace.comap Z_rv ‹_› ⊔ MeasurableSpace.comap Y_rv ‹_›] :=
        (hg_ae_q q hq_ne).trans hproj.symm
      have hf_int_q : Integrable f (P[|Q_rv ⁻¹' {q}]) :=
        (integrable_const (1 : ℝ)).indicator (hmV _ ht₁)
      have h_int_q : ∫ ω in s, g ω ∂(P[|Q_rv ⁻¹' {q}]) = ∫ ω in s, f ω ∂(P[|Q_rv ⁻¹' {q}]) := by
        rw [setIntegral_congr_ae hs_meas (h_ae_s.mono fun _ h _ ↦ h),
          setIntegral_condExp (sup_le hmZ hmY) hf_int_q hs]
      have h_scale := congrArg ((P (Q_rv ⁻¹' {q})).toReal * ·) h_int_q
      rwa [ProbabilityTheory.cond, Measure.restrict_smul, integral_smul_measure,
        integral_smul_measure, Measure.restrict_restrict hs_meas, smul_eq_mul, smul_eq_mul,
        ← mul_assoc, ← mul_assoc, ENNReal.toReal_inv,
        mul_inv_cancel₀ (ENNReal.toReal_pos hq_ne (measure_ne_top P _)).ne',
        one_mul, one_mul] at h_scale
  have h1 : g =ᵐ[P] P[f | MeasurableSpace.comap Z_rv ‹_› ⊔ MeasurableSpace.comap Y_rv ‹_›] :=
    ae_eq_condExp_of_forall_setIntegral_eq (sup_le hmZ hmY) hf_int
      (fun _ _ _ ↦ hg_int.integrableOn) (fun s hs _ ↦ hg_setInt s hs)
      (hg_sm.aestronglyMeasurable.mono le_sup_right)
  have h2 : g =ᵐ[P] P[f | MeasurableSpace.comap Y_rv ‹_›] :=
    ae_eq_condExp_of_forall_setIntegral_eq hmY hf_int
      (fun _ _ _ ↦ hg_int.integrableOn)
      (fun s hs _ ↦ hg_setInt s (le_sup_right (a := MeasurableSpace.comap Z_rv ‹_›) _ hs))
      hg_sm.aestronglyMeasurable
  exact h1.symm.trans h2

/-- Piecewise switching between a Markov-dependent variable `X̂` and an independent variable `Ŷ`
along an `X`-measurable event `E` preserves `S ↔ X ↔ Z`. -/
theorem SubsigmaCondIndep.piecewise_indep
    {Ω S X Xhat : Type*} [mΩ : MeasurableSpace Ω] [MeasurableSpace S]
    [MeasurableSpace X] [MeasurableSpace Xhat] {P : Measure Ω} [IsProbabilityMeasure P]
    {S_rv : Ω → S} {X_rv : Ω → X} {Xhat_rv Yhat_rv : Ω → Xhat}
    (hS : Measurable S_rv) (hX : Measurable X_rv)
    (hXhat : Measurable Xhat_rv) (hYhat : Measurable Yhat_rv)
    (hCI : SubsigmaCondIndep (MeasurableSpace.comap X_rv ‹_›)
      (MeasurableSpace.comap S_rv ‹_›) (MeasurableSpace.comap Xhat_rv ‹_›) P)
    (hind : IndepFun (fun ω ↦ (S_rv ω, X_rv ω)) Yhat_rv P)
    {E : Set Ω} (hE : MeasurableSet[MeasurableSpace.comap X_rv ‹_›] E)
    [DecidablePred (· ∈ E)] :
    SubsigmaCondIndep (MeasurableSpace.comap X_rv ‹_›)
      (MeasurableSpace.comap S_rv ‹_›)
      (MeasurableSpace.comap (fun ω ↦ if ω ∈ E then Xhat_rv ω else Yhat_rv ω) ‹_›) P := by
  let Z_rv : Ω → Xhat := fun ω ↦ if ω ∈ E then Xhat_rv ω else Yhat_rv ω
  have hmX : MeasurableSpace.comap X_rv ‹_› ≤ mΩ := hX.comap_le
  have hmS : MeasurableSpace.comap S_rv ‹_› ≤ mΩ := hS.comap_le
  have hmXhat : MeasurableSpace.comap Xhat_rv ‹_› ≤ mΩ := hXhat.comap_le
  have hE_meas : MeasurableSet E := hmX _ hE
  have hmSX_le : MeasurableSpace.comap S_rv ‹_› ⊔ MeasurableSpace.comap X_rv ‹_› ≤
      MeasurableSpace.comap (fun ω ↦ (S_rv ω, X_rv ω)) inferInstance := by
    refine sup_le ?_ ?_
    · rintro _ ⟨A, hA, rfl⟩
      exact ⟨A ×ˢ Set.univ, hA.prod MeasurableSet.univ, by ext ω; simp⟩
    · rintro _ ⟨B, hB, rfl⟩
      exact ⟨Set.univ ×ˢ B, MeasurableSet.univ.prod hB, by ext ω; simp⟩
  intro t₁ ht₁ t₂ ⟨A, hA, ht₂⟩
  subst ht₂
  let C₁ : Set Ω := Xhat_rv ⁻¹' A
  let C₂ : Set Ω := Yhat_rv ⁻¹' A
  have hC₁ : MeasurableSet[MeasurableSpace.comap Xhat_rv ‹_›] C₁ := ⟨A, hA, rfl⟩
  have hC₂_meas : MeasurableSet C₂ := hYhat hA
  have h_ind_C₂ : ∀ {D : Set Ω},
      MeasurableSet[MeasurableSpace.comap S_rv ‹_› ⊔ MeasurableSpace.comap X_rv ‹_›] D →
      P.real (D ∩ C₂) = P.real D * P.real C₂ := by
    intro D hD
    obtain ⟨D', hD', rfl⟩ := hmSX_le _ hD
    have hmul := hind.measure_inter_preimage_eq_mul D' A hD' hA
    rw [Measure.real, Measure.real, Measure.real, hmul, ENNReal.toReal_mul]
  have hce_C₂ : P[C₂.indicator (fun _ ↦ (1 : ℝ)) | MeasurableSpace.comap X_rv ‹_›] =ᵐ[P]
      fun _ ↦ P.real C₂ := by
    refine (ae_eq_condExp_of_forall_setIntegral_eq hmX
      ((integrable_const (1 : ℝ)).indicator hC₂_meas)
      (fun _ _ _ ↦ (integrable_const (P.real C₂)).integrableOn)
      (fun s hs _ ↦ ?_) stronglyMeasurable_const.aestronglyMeasurable).symm
    rw [setIntegral_const, smul_eq_mul, setIntegral_indicator hC₂_meas,
      setIntegral_const, smul_eq_mul, mul_one,
      h_ind_C₂ (le_sup_right (a := MeasurableSpace.comap S_rv ‹_›) _ hs)]
  have hce_t₁C₂ : P[(t₁ ∩ C₂).indicator (fun _ ↦ (1 : ℝ)) | MeasurableSpace.comap X_rv ‹_›] =ᵐ[P]
      P[t₁.indicator (fun _ ↦ (1 : ℝ)) | MeasurableSpace.comap X_rv ‹_›] *
        P[C₂.indicator (fun _ ↦ (1 : ℝ)) | MeasurableSpace.comap X_rv ‹_›] := by
    have hconst : P[(t₁ ∩ C₂).indicator (fun _ ↦ (1 : ℝ)) | MeasurableSpace.comap X_rv ‹_›] =ᵐ[P]
        fun ω ↦ P[t₁.indicator (fun _ ↦ (1 : ℝ)) | MeasurableSpace.comap X_rv ‹_›] ω *
          P.real C₂ := by
      refine (ae_eq_condExp_of_forall_setIntegral_eq hmX
        ((integrable_const (1 : ℝ)).indicator ((hmS _ ht₁).inter hC₂_meas))
        (fun _ _ _ ↦ (integrable_condExp.mul_const (P.real C₂)).integrableOn)
        (fun s hs _ ↦ ?_)
        (stronglyMeasurable_condExp.mul stronglyMeasurable_const).aestronglyMeasurable).symm
      rw [integral_mul_const,
        setIntegral_condExp hmX ((integrable_const (1 : ℝ)).indicator (hmS _ ht₁)) hs,
        setIntegral_indicator (hmS _ ht₁), setIntegral_indicator ((hmS _ ht₁).inter hC₂_meas),
        setIntegral_const, setIntegral_const, smul_eq_mul, smul_eq_mul, mul_one, mul_one,
        ← Set.inter_assoc,
        h_ind_C₂ ((le_sup_right (a := MeasurableSpace.comap S_rv ‹_›) _ hs).inter
          (le_sup_left (b := MeasurableSpace.comap X_rv ‹_›) _ ht₁))]
    filter_upwards [hconst, hce_C₂] with ω h1 h2
    rw [h1, Pi.mul_apply, h2]
  have hZ_ind : (Z_rv ⁻¹' A).indicator (fun _ ↦ (1 : ℝ)) =
      E.indicator (fun _ ↦ (1 : ℝ)) * C₁.indicator (fun _ ↦ (1 : ℝ)) +
        Eᶜ.indicator (fun _ ↦ (1 : ℝ)) * C₂.indicator (fun _ ↦ (1 : ℝ)) := by
    classical
    funext ω
    simp only [Z_rv, C₁, C₂, Pi.add_apply, Pi.mul_apply, Set.indicator_apply,
      Set.mem_preimage, Set.mem_compl_iff]
    by_cases hω : ω ∈ E <;> simp [hω]
  have ht₁Z_ind : (t₁ ∩ Z_rv ⁻¹' A).indicator (fun _ ↦ (1 : ℝ)) =
      E.indicator (fun _ ↦ (1 : ℝ)) * (t₁ ∩ C₁).indicator (fun _ ↦ (1 : ℝ)) +
        Eᶜ.indicator (fun _ ↦ (1 : ℝ)) * (t₁ ∩ C₂).indicator (fun _ ↦ (1 : ℝ)) := by
    classical
    funext ω
    simp only [Z_rv, C₁, C₂, Pi.add_apply, Pi.mul_apply, Set.indicator_apply,
      Set.mem_inter_iff, Set.mem_preimage, Set.mem_compl_iff]
    by_cases hω : ω ∈ E <;> by_cases ht : ω ∈ t₁ <;> simp [hω, ht]
  have hE_sm : StronglyMeasurable[MeasurableSpace.comap X_rv ‹_›] (E.indicator (fun _ ↦ (1 : ℝ))) :=
    stronglyMeasurable_const.indicator hE
  have hEc_sm : StronglyMeasurable[MeasurableSpace.comap X_rv ‹_›]
      (Eᶜ.indicator (fun _ ↦ (1 : ℝ))) :=
    stronglyMeasurable_const.indicator hE.compl
  have hmul_ind : ∀ {S₁ S₂ : Set Ω},
      (S₁.indicator (fun _ ↦ (1 : ℝ)) * S₂.indicator (fun _ ↦ (1 : ℝ))) =
        (S₁ ∩ S₂).indicator (fun _ ↦ (1 : ℝ)) := by
    intro S₁ S₂
    funext ω
    by_cases h1 : ω ∈ S₁ <;> by_cases h2 : ω ∈ S₂ <;> simp [h1, h2]
  have h_lhs : P[(t₁ ∩ Z_rv ⁻¹' A).indicator (fun _ ↦ (1 : ℝ)) |
      MeasurableSpace.comap X_rv ‹_›] =ᵐ[P]
      E.indicator (fun _ ↦ (1 : ℝ)) *
        P[(t₁ ∩ C₁).indicator (fun _ ↦ (1 : ℝ)) | MeasurableSpace.comap X_rv ‹_›] +
      Eᶜ.indicator (fun _ ↦ (1 : ℝ)) *
        P[(t₁ ∩ C₂).indicator (fun _ ↦ (1 : ℝ)) | MeasurableSpace.comap X_rv ‹_›] := by
    rw [ht₁Z_ind]
    have hi1 :
        Integrable (E.indicator (fun _ ↦ (1 : ℝ)) * (t₁ ∩ C₁).indicator (fun _ ↦ (1 : ℝ))) P := by
      rw [hmul_ind]
      exact (integrable_const (1 : ℝ)).indicator (hE_meas.inter ((hmS _ ht₁).inter (hmXhat _ hC₁)))
    have hi2 :
        Integrable (Eᶜ.indicator (fun _ ↦ (1 : ℝ)) * (t₁ ∩ C₂).indicator (fun _ ↦ (1 : ℝ))) P := by
      rw [hmul_ind]
      exact (integrable_const (1 : ℝ)).indicator (hE_meas.compl.inter ((hmS _ ht₁).inter hC₂_meas))
    refine (condExp_add hi1 hi2 (MeasurableSpace.comap X_rv ‹_›)).trans ?_
    exact Filter.EventuallyEq.add
      (condExp_mul_of_stronglyMeasurable_left hE_sm hi1
        ((integrable_const (1 : ℝ)).indicator ((hmS _ ht₁).inter (hmXhat _ hC₁))))
      (condExp_mul_of_stronglyMeasurable_left hEc_sm hi2
        ((integrable_const (1 : ℝ)).indicator ((hmS _ ht₁).inter hC₂_meas)))
  have h_rhs2 : P[(Z_rv ⁻¹' A).indicator (fun _ ↦ (1 : ℝ)) |
      MeasurableSpace.comap X_rv ‹_›] =ᵐ[P]
      E.indicator (fun _ ↦ (1 : ℝ)) *
        P[C₁.indicator (fun _ ↦ (1 : ℝ)) | MeasurableSpace.comap X_rv ‹_›] +
      Eᶜ.indicator (fun _ ↦ (1 : ℝ)) *
        P[C₂.indicator (fun _ ↦ (1 : ℝ)) | MeasurableSpace.comap X_rv ‹_›] := by
    rw [hZ_ind]
    have hi1 : Integrable (E.indicator (fun _ ↦ (1 : ℝ)) * C₁.indicator (fun _ ↦ (1 : ℝ))) P := by
      rw [hmul_ind]
      exact (integrable_const (1 : ℝ)).indicator (hE_meas.inter (hmXhat _ hC₁))
    have hi2 : Integrable (Eᶜ.indicator (fun _ ↦ (1 : ℝ)) * C₂.indicator (fun _ ↦ (1 : ℝ))) P := by
      rw [hmul_ind]
      exact (integrable_const (1 : ℝ)).indicator (hE_meas.compl.inter hC₂_meas)
    refine (condExp_add hi1 hi2 (MeasurableSpace.comap X_rv ‹_›)).trans ?_
    exact Filter.EventuallyEq.add
      (condExp_mul_of_stronglyMeasurable_left hE_sm hi1
        ((integrable_const (1 : ℝ)).indicator (hmXhat _ hC₁)))
      (condExp_mul_of_stronglyMeasurable_left hEc_sm hi2
        ((integrable_const (1 : ℝ)).indicator hC₂_meas))
  filter_upwards [h_lhs, h_rhs2, hCI ht₁ hC₁, hce_t₁C₂] with ω hl hr hci1 hci2
  rw [hl, Pi.mul_apply, hr]
  simp only [Pi.add_apply, Pi.mul_apply, hci1, hci2]
  ring

/-- Pushing forward a triple `(U, V, W)` preserves and reflects `SubsigmaCondIndep`. -/
theorem subsigmaCondIndep_map_triple_iff
    {Ω α β γ : Type*} [MeasurableSpace Ω] [MeasurableSpace α] [MeasurableSpace β]
    [MeasurableSpace γ] {P : Measure Ω} [IsFiniteMeasure P]
    {U : Ω → α} {V : Ω → β} {W : Ω → γ}
    (hU : Measurable U) (hV : Measurable V) (hW : Measurable W) :
    SubsigmaCondIndep (MeasurableSpace.comap V ‹_›)
      (MeasurableSpace.comap U ‹_›) (MeasurableSpace.comap W ‹_›) P ↔
    SubsigmaCondIndep (MeasurableSpace.comap (fun p : α × β × γ ↦ p.2.1) ‹_›)
      (MeasurableSpace.comap (fun p : α × β × γ ↦ p.1) ‹_›)
      (MeasurableSpace.comap (fun p : α × β × γ ↦ p.2.2) ‹_›)
      (P.map fun ω ↦ (U ω, V ω, W ω)) := by
  let φ : Ω → α × β × γ := fun ω ↦ (U ω, V ω, W ω)
  have hφ : Measurable φ := hU.prodMk (hV.prodMk hW)
  let p₁ : α × β × γ → α := fun p ↦ p.1
  let p₂ : α × β × γ → β := fun p ↦ p.2.1
  let p₃ : α × β × γ → γ := fun p ↦ p.2.2
  have hm' : MeasurableSpace.comap p₂ ‹_› ≤ (inferInstance : MeasurableSpace (α × β × γ)) :=
    measurable_snd.fst.comap_le
  have hcomap_V : MeasurableSpace.comap V ‹_› = (MeasurableSpace.comap p₂ ‹_›).comap φ := by
    rw [MeasurableSpace.comap_comp]; rfl
  have hce_comp : ∀ {g : α × β × γ → ℝ}, Measurable g → Integrable g (P.map φ) →
      P[g ∘ φ | (MeasurableSpace.comap p₂ ‹_›).comap φ] =ᵐ[P]
        (P.map φ)[g | MeasurableSpace.comap p₂ ‹_›] ∘ φ := by
    intro g hg hg_int
    have hsm : StronglyMeasurable[(MeasurableSpace.comap p₂ ‹_›).comap φ]
        ((P.map φ)[g | MeasurableSpace.comap p₂ ‹_›] ∘ φ) :=
      stronglyMeasurable_condExp.comp_measurable (measurable_iff_comap_le.mpr le_rfl)
    have hint1 : Integrable (g ∘ φ) P := hg_int.comp_measurable hφ
    have hint2 : Integrable ((P.map φ)[g | MeasurableSpace.comap p₂ ‹_›] ∘ φ) P :=
      integrable_condExp.comp_measurable hφ
    refine (ae_eq_condExp_of_forall_setIntegral_eq
      ((MeasurableSpace.comap_mono hm').trans hφ.comap_le) hint1
      (fun _ _ _ ↦ hint2.integrableOn) ?_ hsm.aestronglyMeasurable).symm
    rintro _ ⟨s, hs, rfl⟩ _
    change ∫ x in φ ⁻¹' s, (P.map φ)[g | MeasurableSpace.comap p₂ ‹_›] (φ x) ∂P =
      ∫ x in φ ⁻¹' s, g (φ x) ∂P
    rw [← setIntegral_map (hm' _ hs) (stronglyMeasurable_condExp.mono hm').aestronglyMeasurable
      hφ.aemeasurable,
      ← setIntegral_map (hm' _ hs) hg.aestronglyMeasurable hφ.aemeasurable,
      setIntegral_condExp hm' hg_int hs]
  rw [hcomap_V]
  constructor
  · intro hCI t₁ ⟨A, hA, ht₁⟩ t₂ ⟨C, hC, ht₂⟩
    subst ht₁ ht₂
    let g₁ : α × β × γ → ℝ := (p₁ ⁻¹' A).indicator (fun _ ↦ (1 : ℝ))
    let g₂ : α × β × γ → ℝ := (p₃ ⁻¹' C).indicator (fun _ ↦ (1 : ℝ))
    let g₁₂ : α × β × γ → ℝ := ((p₁ ⁻¹' A) ∩ (p₃ ⁻¹' C)).indicator (fun _ ↦ (1 : ℝ))
    have hg₁ : Measurable g₁ := measurable_const.indicator (measurable_fst hA)
    have hg₂ : Measurable g₂ := measurable_const.indicator (measurable_snd.snd hC)
    have hg₁₂ : Measurable g₁₂ :=
      measurable_const.indicator ((measurable_fst hA).inter (measurable_snd.snd hC))
    have h1 := hce_comp hg₁ ((integrable_const (1 : ℝ)).indicator (measurable_fst hA))
    have h2 := hce_comp hg₂ ((integrable_const (1 : ℝ)).indicator (measurable_snd.snd hC))
    have h12 := hce_comp hg₁₂
      ((integrable_const (1 : ℝ)).indicator ((measurable_fst hA).inter (measurable_snd.snd hC)))
    have hCI_app := hCI ⟨A, hA, rfl⟩ ⟨C, hC, rfl⟩
    have hae : ∀ᵐ ω ∂P, (P.map φ)[g₁₂ | MeasurableSpace.comap p₂ ‹_›] (φ ω) =
        ((P.map φ)[g₁ | MeasurableSpace.comap p₂ ‹_›] *
          (P.map φ)[g₂ | MeasurableSpace.comap p₂ ‹_›]) (φ ω) := by
      filter_upwards [h1, h2, h12, hCI_app] with ω e1 e2 e12 eci
      have hg₁_c : g₁ ∘ φ = (U ⁻¹' A).indicator (fun _ ↦ (1 : ℝ)) := by
        ext ω'; by_cases h : U ω' ∈ A <;> simp [g₁, φ, p₁, h]
      have hg₂_c : g₂ ∘ φ = (W ⁻¹' C).indicator (fun _ ↦ (1 : ℝ)) := by
        ext ω'; by_cases h : W ω' ∈ C <;> simp [g₂, φ, p₃, h]
      have hg₁₂_c : g₁₂ ∘ φ = ((U ⁻¹' A) ∩ (W ⁻¹' C)).indicator (fun _ ↦ (1 : ℝ)) := by
        ext ω'
        by_cases h1' : U ω' ∈ A <;> by_cases h2' : W ω' ∈ C <;> simp [g₁₂, φ, p₁, p₃, h1', h2']
      rw [hg₁_c] at e1; rw [hg₂_c] at e2; rw [hg₁₂_c] at e12
      change ((P.map φ)[g₁₂ | MeasurableSpace.comap p₂ ‹_›] ∘ φ) ω = _
      rw [← e12, eci, Pi.mul_apply, e1, e2]; rfl
    exact (ae_map_iff hφ.aemeasurable
      (measurableSet_eq_fun (stronglyMeasurable_condExp.mono hm').measurable
        ((stronglyMeasurable_condExp.mul stronglyMeasurable_condExp).mono hm').measurable)).mpr hae
  · intro hCI t₁ ⟨A, hA, ht₁⟩ t₂ ⟨C, hC, ht₂⟩
    subst ht₁ ht₂
    let g₁ : α × β × γ → ℝ := (p₁ ⁻¹' A).indicator (fun _ ↦ (1 : ℝ))
    let g₂ : α × β × γ → ℝ := (p₃ ⁻¹' C).indicator (fun _ ↦ (1 : ℝ))
    let g₁₂ : α × β × γ → ℝ := ((p₁ ⁻¹' A) ∩ (p₃ ⁻¹' C)).indicator (fun _ ↦ (1 : ℝ))
    have hg₁ : Measurable g₁ := measurable_const.indicator (measurable_fst hA)
    have hg₂ : Measurable g₂ := measurable_const.indicator (measurable_snd.snd hC)
    have hg₁₂ : Measurable g₁₂ :=
      measurable_const.indicator ((measurable_fst hA).inter (measurable_snd.snd hC))
    have h1 := hce_comp hg₁ ((integrable_const (1 : ℝ)).indicator (measurable_fst hA))
    have h2 := hce_comp hg₂ ((integrable_const (1 : ℝ)).indicator (measurable_snd.snd hC))
    have h12 := hce_comp hg₁₂
      ((integrable_const (1 : ℝ)).indicator ((measurable_fst hA).inter (measurable_snd.snd hC)))
    have hCI_map := ae_of_ae_map hφ.aemeasurable (hCI ⟨A, hA, rfl⟩ ⟨C, hC, rfl⟩)
    have hg₁_c : g₁ ∘ φ = (U ⁻¹' A).indicator (fun _ ↦ (1 : ℝ)) := by
      ext ω'; by_cases h : U ω' ∈ A <;> simp [g₁, φ, p₁, h]
    have hg₂_c : g₂ ∘ φ = (W ⁻¹' C).indicator (fun _ ↦ (1 : ℝ)) := by
      ext ω'; by_cases h : W ω' ∈ C <;> simp [g₂, φ, p₃, h]
    have hg₁₂_c : g₁₂ ∘ φ = ((U ⁻¹' A) ∩ (W ⁻¹' C)).indicator (fun _ ↦ (1 : ℝ)) := by
      ext ω'
      by_cases h1' : U ω' ∈ A <;> by_cases h2' : W ω' ∈ C <;> simp [g₁₂, φ, p₁, p₃, h1', h2']
    rw [← hg₁_c, ← hg₂_c, ← hg₁₂_c]
    filter_upwards [h1, h2, h12, hCI_map] with ω e1 e2 e12 em
    rw [e12, Function.comp_apply, em]
    change _ = P[g₁ ∘ φ | MeasurableSpace.comap φ (MeasurableSpace.comap p₂ ‹_›)] ω *
      P[g₂ ∘ φ | MeasurableSpace.comap φ (MeasurableSpace.comap p₂ ‹_›)] ω
    rw [e1, e2]; rfl

/-- Radon–Nikodym characterization of `SubsigmaCondIndep` when the first variable takes values in a
finite measurable singleton space. -/
theorem subsigmaCondIndep_iff_rnDeriv_factor
    {Ω α β γ : Type*} [mΩ : MeasurableSpace Ω] [Finite α] [MeasurableSpace α]
    [MeasurableSingletonClass α] [MeasurableSpace β] [MeasurableSpace γ]
    {P : Measure Ω} [IsProbabilityMeasure P] {U : Ω → α} {V : Ω → β} {W : Ω → γ}
    (hU : Measurable U) (hV : Measurable V) (hW : Measurable W) :
    SubsigmaCondIndep (MeasurableSpace.comap V ‹_›)
      (MeasurableSpace.comap U ‹_›) (MeasurableSpace.comap W ‹_›) P ↔
    ∀ a : α,
      (fun p : β × γ ↦
        (((P.restrict (U ⁻¹' {a})).map (fun ω ↦ (V ω, W ω))).rnDeriv
          (P.map (fun ω ↦ (V ω, W ω))) p).toReal) =ᵐ[P.map (fun ω ↦ (V ω, W ω))]
      (fun p : β × γ ↦
        (((P.restrict (U ⁻¹' {a})).map V).rnDeriv (P.map V) p.1).toReal) := by
  have : Fintype α := Fintype.ofFinite α
  have hmV : MeasurableSpace.comap V ‹_› ≤ mΩ := hV.comap_le
  have hmU : MeasurableSpace.comap U ‹_› ≤ mΩ := hU.comap_le
  have hmW : MeasurableSpace.comap W ‹_› ≤ mΩ := hW.comap_le
  have hce_V : ∀ a : α,
      P[(U ⁻¹' {a}).indicator (fun _ ↦ (1 : ℝ)) | MeasurableSpace.comap V ‹_›] =ᵐ[P]
        fun ω ↦ (((P.restrict (U ⁻¹' {a})).map V).rnDeriv (P.map V) (V ω)).toReal :=
    fun a ↦ condExp_indicator_eq_rnDeriv hV (hU (measurableSet_singleton a))
  have hce_VW : ∀ a : α,
      P[(U ⁻¹' {a}).indicator (fun _ ↦ (1 : ℝ)) |
        MeasurableSpace.comap W ‹_› ⊔ MeasurableSpace.comap V ‹_›] =ᵐ[P]
        fun ω ↦ (((P.restrict (U ⁻¹' {a})).map (fun ω ↦ (V ω, W ω))).rnDeriv
          (P.map (fun ω ↦ (V ω, W ω))) (V ω, W ω)).toReal := by
    intro a
    rw [comap_prodMk V W]
    exact condExp_indicator_eq_rnDeriv (P := P) (hV.prodMk hW) (hU (measurableSet_singleton a))
  rw [subsigmaCondIndep_iff_condExp_indicator_eq hmV hmU hmW]
  constructor
  · intro hCI a
    have hproj := hCI ⟨{a}, measurableSet_singleton a, rfl⟩
    have hae : ∀ᵐ ω ∂P,
        (((P.restrict (U ⁻¹' {a})).map (fun ω ↦ (V ω, W ω))).rnDeriv
          (P.map (fun ω ↦ (V ω, W ω))) (V ω, W ω)).toReal =
        (((P.restrict (U ⁻¹' {a})).map V).rnDeriv (P.map V) (V ω)).toReal := by
      filter_upwards [hce_VW a, hce_V a, hproj] with ω e1 e2 ep
      rw [← e1, ← e2, ep]
    have hmeas_eq : MeasurableSet
        {p : β × γ |
          (((P.restrict (U ⁻¹' {a})).map (fun ω ↦ (V ω, W ω))).rnDeriv
            (P.map (fun ω ↦ (V ω, W ω))) p).toReal =
          (((P.restrict (U ⁻¹' {a})).map V).rnDeriv (P.map V) p.1).toReal} :=
      measurableSet_eq_fun (Measure.measurable_rnDeriv _ _).ennreal_toReal
        ((Measure.measurable_rnDeriv _ _).ennreal_toReal.comp measurable_fst)
    rw [Filter.EventuallyEq, ae_iff]
    change (P.map (fun ω ↦ (V ω, W ω))) ({p | _}ᶜ) = 0
    rw [Measure.map_apply (hV.prodMk hW) hmeas_eq.compl]
    exact measure_mono_null (fun ω hω ↦ hω) hae
  · rintro hfac _ ⟨A, hA, rfl⟩
    let sA : Finset α := A.toFinite.toFinset
    have hA_eq : A = (sA : Set α) := by ext a; simp [sA]
    have hind_sum : (U ⁻¹' A).indicator (fun _ ↦ (1 : ℝ)) =
        ∑ a ∈ sA, (U ⁻¹' {a}).indicator (fun _ ↦ (1 : ℝ)) := by
      funext ω
      rw [Finset.sum_apply, hA_eq]
      by_cases hω : U ω ∈ sA
      · rw [Set.indicator_of_mem (Set.mem_preimage.mpr hω), Finset.sum_eq_single (U ω)]
        · simp [Set.indicator]
        · intro b _ hb; simp [Set.indicator, hb.symm]
        · intro hm; exact False.elim (hm hω)
      · rw [Set.indicator_of_notMem (fun hm ↦ hω (Set.mem_preimage.mp hm))]
        symm
        refine Finset.sum_eq_zero fun b hb ↦ ?_
        have hne : U ω ≠ b := fun heq ↦ hω (heq ▸ hb)
        simp [Set.indicator, hne]
    rw [hind_sum]
    have h_ce1 := condExp_finsetSum (μ := P) (fun a (_ : a ∈ sA) ↦
      (integrable_const (1 : ℝ)).indicator (hU (measurableSet_singleton a)))
      (MeasurableSpace.comap W ‹_› ⊔ MeasurableSpace.comap V ‹_›)
    have h_ce2 := condExp_finsetSum (μ := P) (fun a (_ : a ∈ sA) ↦
      (integrable_const (1 : ℝ)).indicator (hU (measurableSet_singleton a)))
      (MeasurableSpace.comap V ‹_›)
    have hae_all : ∀ᵐ ω ∂P, ∀ a ∈ (sA : Set α),
        P[(U ⁻¹' {a}).indicator (fun _ ↦ (1 : ℝ)) |
          MeasurableSpace.comap W ‹_› ⊔ MeasurableSpace.comap V ‹_›] ω =
        P[(U ⁻¹' {a}).indicator (fun _ ↦ (1 : ℝ)) | MeasurableSpace.comap V ‹_›] ω := by
      rw [ae_ball_iff sA.countable_toSet]
      intro a _
      have hmap_a := ae_of_ae_map (hV.prodMk hW).aemeasurable (hfac a)
      filter_upwards [hce_VW a, hce_V a, hmap_a] with ω e1 e2 em
      rw [e1, e2, em]
    have hae_sum :
        (∑ a ∈ sA, P[(U ⁻¹' {a}).indicator (fun _ ↦ (1 : ℝ)) |
          MeasurableSpace.comap W ‹_› ⊔ MeasurableSpace.comap V ‹_›]) =ᵐ[P]
        (∑ a ∈ sA, P[(U ⁻¹' {a}).indicator (fun _ ↦ (1 : ℝ)) |
          MeasurableSpace.comap V ‹_›]) := by
      filter_upwards [hae_all] with ω hω
      simp only [Finset.sum_apply]
      exact Finset.sum_congr rfl fun a ha ↦ hω a ha
    exact h_ce1.trans (hae_sum.trans h_ce2.symm)

/-- Finite-alphabet probability-product characterization of `SubsigmaCondIndep`. -/
theorem subsigmaCondIndep_iff_measureReal_factor
    {Ω α β γ : Type*} [MeasurableSpace Ω] [Finite α] [MeasurableSpace α]
    [MeasurableSingletonClass α] [Finite β] [MeasurableSpace β] [MeasurableSingletonClass β]
    [Finite γ] [MeasurableSpace γ] [MeasurableSingletonClass γ]
    {P : Measure Ω} [IsProbabilityMeasure P] {U : Ω → α} {V : Ω → β} {W : Ω → γ}
    (hU : Measurable U) (hV : Measurable V) (hW : Measurable W) :
    SubsigmaCondIndep (MeasurableSpace.comap V ‹_›)
      (MeasurableSpace.comap U ‹_›) (MeasurableSpace.comap W ‹_›) P ↔
    ∀ (a : α) (b : β) (c : γ),
      P.real (U ⁻¹' {a} ∩ (V ⁻¹' {b} ∩ W ⁻¹' {c})) * P.real (V ⁻¹' {b}) =
        P.real (U ⁻¹' {a} ∩ V ⁻¹' {b}) * P.real (V ⁻¹' {b} ∩ W ⁻¹' {c}) := by
  have : Fintype α := Fintype.ofFinite α
  have : Fintype β := Fintype.ofFinite β
  have : Fintype γ := Fintype.ofFinite γ
  rw [subsigmaCondIndep_iff_rnDeriv_factor hU hV hW]
  let VW : Ω → β × γ := fun ω ↦ (V ω, W ω)
  have hVW : Measurable VW := hV.prodMk hW
  have hrn_bc : ∀ (a : α) (b : β) (c : γ),
      (((P.restrict (U ⁻¹' {a})).map VW).rnDeriv (P.map VW) (b, c)).toReal *
        P.real (V ⁻¹' {b} ∩ W ⁻¹' {c}) =
      P.real (U ⁻¹' {a} ∩ (V ⁻¹' {b} ∩ W ⁻¹' {c})) := by
    intro a b c
    have hac : (P.restrict (U ⁻¹' {a})).map VW ≪ P.map VW :=
      Measure.absolutelyContinuous_of_le (Measure.map_mono Measure.restrict_le_self hVW)
    have hset := Measure.setLIntegral_rnDeriv hac {(b, c)}
    rw [lintegral_singleton] at hset
    have hpre : VW ⁻¹' {(b, c)} = V ⁻¹' {b} ∩ W ⁻¹' {c} := by
      ext ω; simp [VW, Prod.ext_iff]
    have hinter : (V ⁻¹' {b} ∩ W ⁻¹' {c}) ∩ U ⁻¹' {a} =
        U ⁻¹' {a} ∩ (V ⁻¹' {b} ∩ W ⁻¹' {c}) := Set.inter_comm _ _
    rw [Measure.map_apply hVW (measurableSet_singleton (b, c)),
      Measure.map_apply hVW (measurableSet_singleton (b, c)),
      Measure.restrict_apply (hVW (measurableSet_singleton (b, c))),
      hpre, hinter] at hset
    have hreal := congrArg ENNReal.toReal hset
    rwa [ENNReal.toReal_mul] at hreal
  have hrn_b : ∀ (a : α) (b : β),
      (((P.restrict (U ⁻¹' {a})).map V).rnDeriv (P.map V) b).toReal *
        P.real (V ⁻¹' {b}) =
      P.real (U ⁻¹' {a} ∩ V ⁻¹' {b}) := by
    intro a b
    have hac : (P.restrict (U ⁻¹' {a})).map V ≪ P.map V :=
      Measure.absolutelyContinuous_of_le (Measure.map_mono Measure.restrict_le_self hV)
    have hset := Measure.setLIntegral_rnDeriv hac {b}
    rw [lintegral_singleton] at hset
    rw [Measure.map_apply hV (measurableSet_singleton b),
      Measure.map_apply hV (measurableSet_singleton b),
      Measure.restrict_apply (hV (measurableSet_singleton b)), Set.inter_comm] at hset
    have hreal := congrArg ENNReal.toReal hset
    rwa [ENNReal.toReal_mul] at hreal
  have hae_iff : ∀ a : α,
      ((fun p : β × γ ↦
        (((P.restrict (U ⁻¹' {a})).map VW).rnDeriv (P.map VW) p).toReal) =ᵐ[P.map VW]
       (fun p : β × γ ↦
        (((P.restrict (U ⁻¹' {a})).map V).rnDeriv (P.map V) p.1).toReal)) ↔
      ∀ (b : β) (c : γ), P (V ⁻¹' {b} ∩ W ⁻¹' {c}) ≠ 0 →
        (((P.restrict (U ⁻¹' {a})).map VW).rnDeriv (P.map VW) (b, c)).toReal =
          (((P.restrict (U ⁻¹' {a})).map V).rnDeriv (P.map V) b).toReal := by
    intro a
    have hpre : ∀ p : β × γ, (P.map VW) {p} = P (V ⁻¹' {p.1} ∩ W ⁻¹' {p.2}) := by
      intro ⟨b, c⟩
      rw [Measure.map_apply hVW (measurableSet_singleton (b, c))]
      congr 1; ext ω; simp [VW, Prod.ext_iff]
    constructor
    · intro hae b c hne
      by_contra heq
      have h0 : (P.map VW) {(b, c)} = 0 := by
        rw [Filter.EventuallyEq, ae_iff] at hae
        exact measure_mono_null (Set.singleton_subset_iff.mpr heq) hae
      rw [hpre] at h0
      exact hne h0
    · intro hpt
      rw [Filter.EventuallyEq, ae_iff]
      let S_bad : Finset (β × γ) := Finset.univ.filter fun p ↦
        (((P.restrict (U ⁻¹' {a})).map VW).rnDeriv (P.map VW) p).toReal ≠
          (((P.restrict (U ⁻¹' {a})).map V).rnDeriv (P.map V) p.1).toReal
      have hsub : {p : β × γ |
          (((P.restrict (U ⁻¹' {a})).map VW).rnDeriv (P.map VW) p).toReal ≠
            (((P.restrict (U ⁻¹' {a})).map V).rnDeriv (P.map V) p.1).toReal} ⊆
          ⋃ p ∈ S_bad, ({p} : Set (β × γ)) := by
        intro p hp
        exact Set.mem_biUnion (Finset.mem_filter.mpr ⟨Finset.mem_univ p, hp⟩) rfl
      refine measure_mono_null hsub ?_
      rw [measure_biUnion_finset (fun p _ q _ hpq ↦ Set.disjoint_singleton.mpr hpq)
        (fun p _ ↦ measurableSet_singleton p)]
      refine Finset.sum_eq_zero fun ⟨b, c⟩ hp ↦ ?_
      have hne := (Finset.mem_filter.mp hp).2
      rw [hpre]
      by_contra hpos
      exact hne (hpt b c hpos)
  constructor
  · intro h a b c
    rcases eq_or_ne (P (V ⁻¹' {b} ∩ W ⁻¹' {c})) 0 with h0 | hne
    · have h0' : P (U ⁻¹' {a} ∩ (V ⁻¹' {b} ∩ W ⁻¹' {c})) = 0 :=
        measure_mono_null Set.inter_subset_right h0
      simp [Measure.real, h0, h0']
    · have hpt := (hae_iff a).mp (h a) b c hne
      calc P.real (U ⁻¹' {a} ∩ (V ⁻¹' {b} ∩ W ⁻¹' {c})) * P.real (V ⁻¹' {b})
          = (((P.restrict (U ⁻¹' {a})).map VW).rnDeriv (P.map VW) (b, c)).toReal *
              P.real (V ⁻¹' {b} ∩ W ⁻¹' {c}) * P.real (V ⁻¹' {b}) := by rw [hrn_bc]
        _ = (((P.restrict (U ⁻¹' {a})).map V).rnDeriv (P.map V) b).toReal *
              P.real (V ⁻¹' {b}) * P.real (V ⁻¹' {b} ∩ W ⁻¹' {c}) := by rw [hpt]; ring
        _ = P.real (U ⁻¹' {a} ∩ V ⁻¹' {b}) * P.real (V ⁻¹' {b} ∩ W ⁻¹' {c}) := by rw [hrn_b]
  · intro h a
    rw [hae_iff]
    intro b c hne
    have hne_b : P (V ⁻¹' {b}) ≠ 0 :=
      fun h0 ↦ hne (measure_mono_null Set.inter_subset_left h0)
    have hr1 : P.real (V ⁻¹' {b} ∩ W ⁻¹' {c}) ≠ 0 :=
      (ENNReal.toReal_pos hne (measure_ne_top P _)).ne'
    have hr2 : P.real (V ⁻¹' {b}) ≠ 0 :=
      (ENNReal.toReal_pos hne_b (measure_ne_top P _)).ne'
    have hprod := h a b c
    rw [← hrn_bc a b c, ← hrn_b a b] at hprod
    have hprod' :
        (((P.restrict (U ⁻¹' {a})).map VW).rnDeriv (P.map VW) (b, c)).toReal *
          (P.real (V ⁻¹' {b} ∩ W ⁻¹' {c}) * P.real (V ⁻¹' {b})) =
        (((P.restrict (U ⁻¹' {a})).map V).rnDeriv (P.map V) b).toReal *
          (P.real (V ⁻¹' {b} ∩ W ⁻¹' {c}) * P.real (V ⁻¹' {b})) := by
      linarith
    exact mul_right_cancel₀ (mul_ne_zero hr1 hr2) hprod'

/-- Conditioning expectation formula under a Markov chain `S ↔ X ↔ X̂` for an `S`-measurable event
`E` and nonnegative measurable function `φ : X × Xhat → ℝ`. -/
theorem setIntegral_mul_of_subsigmaCondIndep
    {Ω S X Xhat : Type*} [mΩ : MeasurableSpace Ω] [MeasurableSpace S]
    [MeasurableSpace X] [MeasurableSpace Xhat] {P : Measure Ω} [IsProbabilityMeasure P]
    {S_rv : Ω → S} {X_rv : Ω → X} {Xhat_rv : Ω → Xhat}
    (hS : Measurable S_rv) (hX : Measurable X_rv) (hXhat : Measurable Xhat_rv)
    (hCI : SubsigmaCondIndep (MeasurableSpace.comap X_rv ‹_›)
      (MeasurableSpace.comap S_rv ‹_›) (MeasurableSpace.comap Xhat_rv ‹_›) P)
    {E : Set Ω} (hE : MeasurableSet[MeasurableSpace.comap S_rv ‹_›] E)
    {φ : X → Xhat → ℝ} (hφ_meas : Measurable (Function.uncurry φ))
    (hφ_nn : ∀ x xhat, 0 ≤ φ x xhat)
    (hφ_int : Integrable (fun ω ↦ φ (X_rv ω) (Xhat_rv ω)) P) :
    ∫ ω in E, φ (X_rv ω) (Xhat_rv ω) ∂P =
      ∫ ω, (((P.restrict E).map X_rv).rnDeriv (P.map X_rv) (X_rv ω)).toReal *
        φ (X_rv ω) (Xhat_rv ω) ∂P := by
  have hmX : MeasurableSpace.comap X_rv ‹_› ≤ mΩ := hX.comap_le
  have hmS : MeasurableSpace.comap S_rv ‹_› ≤ mΩ := hS.comap_le
  have hmXhat : MeasurableSpace.comap Xhat_rv ‹_› ≤ mΩ := hXhat.comap_le
  have hE_meas : MeasurableSet E := hmS _ hE
  let XXhat : Ω → X × Xhat := fun ω ↦ (X_rv ω, Xhat_rv ω)
  have hXXhat : Measurable XXhat := hX.prodMk hXhat
  have hmXXhat : MeasurableSpace.comap XXhat inferInstance ≤ mΩ := hXXhat.comap_le
  let r : X → ℝ := fun x ↦ (((P.restrict E).map X_rv).rnDeriv (P.map X_rv) x).toReal
  have hr_meas : Measurable r := (Measure.measurable_rnDeriv _ _).ennreal_toReal
  have hr_nn : ∀ x, 0 ≤ r x := fun _ ↦ ENNReal.toReal_nonneg
  have hce_X : P[E.indicator (fun _ ↦ (1 : ℝ)) | MeasurableSpace.comap X_rv ‹_›] =ᵐ[P]
      fun ω ↦ r (X_rv ω) := condExp_indicator_eq_rnDeriv hX hE_meas
  have hce_XXhat :
      P[E.indicator (fun _ ↦ (1 : ℝ)) | MeasurableSpace.comap XXhat inferInstance] =ᵐ[P]
        fun ω ↦ r (X_rv ω) := by
    rw [← comap_prodMk X_rv Xhat_rv]
    exact ((subsigmaCondIndep_iff_condExp_indicator_eq hmX hmS hmXhat).mp hCI hE).trans hce_X
  have hle_X : (P.restrict E).map X_rv ≤ P.map X_rv :=
    Measure.map_mono Measure.restrict_le_self hX
  have hr_le_one : ∀ᵐ ω ∂P, r (X_rv ω) ≤ 1 := by
    filter_upwards [ae_of_ae_map hX.aemeasurable (Measure.rnDeriv_le_one_of_le hle_X)] with ω hω
    exact ENNReal.toReal_le_of_le_ofReal zero_le_one (by simpa using hω)
  let g₁ : X × Xhat → ℝ≥0∞ := fun p ↦ ENNReal.ofReal (r p.1)
  let g₂ : X × Xhat → ℝ≥0∞ := fun p ↦ ENNReal.ofReal (Function.uncurry φ p)
  have hg₁_meas : Measurable g₁ := ENNReal.measurable_ofReal.comp (hr_meas.comp measurable_fst)
  have hg₂_meas : Measurable g₂ := ENNReal.measurable_ofReal.comp hφ_meas
  have hmap_eq : (P.restrict E).map XXhat = (P.map XXhat).withDensity g₁ := by
    ext A hA
    rw [Measure.map_apply hXXhat hA, Measure.restrict_apply (hXXhat hA),
      withDensity_apply _ hA, setLIntegral_map hA hg₁_meas hXXhat]
    have h_int_ind : ∫ ω in XXhat ⁻¹' A, E.indicator (fun _ ↦ (1 : ℝ)) ω ∂P =
        P.real (XXhat ⁻¹' A ∩ E) := by
      rw [setIntegral_indicator hE_meas, setIntegral_const, smul_eq_mul, mul_one]
    have h_int_eq : ∫ ω in XXhat ⁻¹' A, E.indicator (fun _ ↦ (1 : ℝ)) ω ∂P =
        ∫ ω in XXhat ⁻¹' A, r (X_rv ω) ∂P := by
      rw [← setIntegral_condExp hmXXhat ((integrable_const (1 : ℝ)).indicator hE_meas)
        ⟨A, hA, rfl⟩]
      exact setIntegral_congr_ae (hXXhat hA) (hce_XXhat.mono fun _ h _ ↦ h)
    have hr_int_on : IntegrableOn (fun ω ↦ r (X_rv ω)) (XXhat ⁻¹' A) P := by
      refine (integrableOn_const (C := (1 : ℝ)) (hs := measure_ne_top P _)).mono'
        (hr_meas.comp hX).aestronglyMeasurable.restrict ?_
      filter_upwards [ae_restrict_of_ae hr_le_one] with ω hω
      rw [Real.norm_of_nonneg (hr_nn _)]
      exact hω
    rw [← ENNReal.ofReal_toReal (measure_ne_top P (XXhat ⁻¹' A ∩ E)),
      ← Measure.real, ← h_int_ind, h_int_eq,
      ofReal_integral_eq_lintegral_ofReal hr_int_on
        (Filter.Eventually.of_forall fun ω ↦ hr_nn (X_rv ω))]
  have hφ_comp_meas : Measurable (fun ω ↦ φ (X_rv ω) (Xhat_rv ω)) := hφ_meas.comp hXXhat
  have hrφ_int : Integrable (fun ω ↦ r (X_rv ω) * φ (X_rv ω) (Xhat_rv ω)) P := by
    refine hφ_int.mono' ((hr_meas.comp hX).mul hφ_comp_meas).aestronglyMeasurable ?_
    filter_upwards [hr_le_one] with ω hω
    rw [Real.norm_of_nonneg (mul_nonneg (hr_nn _) (hφ_nn _ _))]
    exact mul_le_of_le_one_left (hφ_nn _ _) hω
  have hlint : ∫⁻ ω in E, ENNReal.ofReal (φ (X_rv ω) (Xhat_rv ω)) ∂P =
      ∫⁻ ω, ENNReal.ofReal (r (X_rv ω) * φ (X_rv ω) (Xhat_rv ω)) ∂P := by
    have h1 : ∫⁻ ω in E, ENNReal.ofReal (φ (X_rv ω) (Xhat_rv ω)) ∂P =
        ∫⁻ p, g₂ p ∂((P.restrict E).map XXhat) := by
      rw [lintegral_map hg₂_meas hXXhat]
      rfl
    have h2 : ∫⁻ p, g₂ p ∂((P.restrict E).map XXhat) =
        ∫⁻ p, (g₁ * g₂) p ∂(P.map XXhat) := by
      rw [hmap_eq, lintegral_withDensity_eq_lintegral_mul _ hg₁_meas hg₂_meas]
    have h3 : ∫⁻ p, (g₁ * g₂) p ∂(P.map XXhat) =
        ∫⁻ ω, ENNReal.ofReal (r (X_rv ω) * φ (X_rv ω) (Xhat_rv ω)) ∂P := by
      rw [lintegral_map (hg₁_meas.mul hg₂_meas) hXXhat]
      refine lintegral_congr fun ω ↦ ?_
      exact (ENNReal.ofReal_mul (hr_nn (X_rv ω))).symm
    exact h1.trans (h2.trans h3)
  rw [integral_eq_lintegral_of_nonneg_ae (Filter.Eventually.of_forall fun ω ↦ hφ_nn _ _)
    hφ_int.integrableOn.aestronglyMeasurable,
    integral_eq_lintegral_of_nonneg_ae
      (Filter.Eventually.of_forall fun ω ↦ mul_nonneg (hr_nn _) (hφ_nn _ _))
      hrφ_int.aestronglyMeasurable,
    hlint]

/-- Measure-level Radon–Nikodym factorization of the `(X, X̂)`-pushforward of `P.restrict E`
under a Markov chain `S ↔ X ↔ X̂` and an `S`-measurable event `E`. -/
theorem map_restrict_eq_withDensity_of_subsigmaCondIndep
    {Ω S X Xhat : Type*} [mΩ : MeasurableSpace Ω] [MeasurableSpace S]
    [MeasurableSpace X] [MeasurableSpace Xhat] {P : Measure Ω} [IsProbabilityMeasure P]
    {S_rv : Ω → S} {X_rv : Ω → X} {Xhat_rv : Ω → Xhat}
    (hS : Measurable S_rv) (hX : Measurable X_rv) (hXhat : Measurable Xhat_rv)
    (hCI : SubsigmaCondIndep (MeasurableSpace.comap X_rv ‹_›)
      (MeasurableSpace.comap S_rv ‹_›) (MeasurableSpace.comap Xhat_rv ‹_›) P)
    {E : Set Ω} (hE : MeasurableSet[MeasurableSpace.comap S_rv ‹_›] E) :
    (P.restrict E).map (fun ω ↦ (X_rv ω, Xhat_rv ω)) =
      (P.map (fun ω ↦ (X_rv ω, Xhat_rv ω))).withDensity
        (fun p ↦ ((P.restrict E).map X_rv).rnDeriv (P.map X_rv) p.1) := by
  have hmX : MeasurableSpace.comap X_rv ‹_› ≤ mΩ := hX.comap_le
  have hmS : MeasurableSpace.comap S_rv ‹_› ≤ mΩ := hS.comap_le
  have hmXhat : MeasurableSpace.comap Xhat_rv ‹_› ≤ mΩ := hXhat.comap_le
  have hE_meas : MeasurableSet E := hmS _ hE
  let XXhat : Ω → X × Xhat := fun ω ↦ (X_rv ω, Xhat_rv ω)
  have hXXhat : Measurable XXhat := hX.prodMk hXhat
  have hmXXhat : MeasurableSpace.comap XXhat inferInstance ≤ mΩ := hXXhat.comap_le
  let g₁ : X × Xhat → ℝ≥0∞ :=
    fun p ↦ ((P.restrict E).map X_rv).rnDeriv (P.map X_rv) p.1
  have hg₁_meas : Measurable g₁ := (Measure.measurable_rnDeriv _ _).comp measurable_fst
  have hr_le_one_ae : ((P.restrict E).map X_rv).rnDeriv (P.map X_rv) ≤ᵐ[P.map X_rv] 1 :=
    Measure.rnDeriv_le_one_of_le (Measure.map_mono Measure.restrict_le_self hX)
  have hr_le_one : ∀ᵐ ω ∂P, (((P.restrict E).map X_rv).rnDeriv (P.map X_rv) (X_rv ω)) ≤ 1 :=
    ae_of_ae_map hX.aemeasurable hr_le_one_ae
  have hce_X : P[E.indicator (fun _ ↦ (1 : ℝ)) | MeasurableSpace.comap X_rv ‹_›] =ᵐ[P]
      fun ω ↦ (((P.restrict E).map X_rv).rnDeriv (P.map X_rv) (X_rv ω)).toReal :=
    condExp_indicator_eq_rnDeriv hX hE_meas
  have hce_proj :
      P[E.indicator (fun _ ↦ (1 : ℝ)) |
        MeasurableSpace.comap Xhat_rv ‹_› ⊔ MeasurableSpace.comap X_rv ‹_›] =ᵐ[P]
      P[E.indicator (fun _ ↦ (1 : ℝ)) | MeasurableSpace.comap X_rv ‹_›] :=
    (subsigmaCondIndep_iff_condExp_indicator_eq hmX hmS hmXhat).mp hCI hE
  have hce_XXhat :
      P[E.indicator (fun _ ↦ (1 : ℝ)) | MeasurableSpace.comap XXhat inferInstance] =ᵐ[P]
        fun ω ↦ (((P.restrict E).map X_rv).rnDeriv (P.map X_rv) (X_rv ω)).toReal := by
    have hcom : MeasurableSpace.comap XXhat inferInstance =
        MeasurableSpace.comap Xhat_rv ‹_› ⊔ MeasurableSpace.comap X_rv ‹_› :=
      (comap_prodMk X_rv Xhat_rv).symm
    rw [hcom]
    exact hce_proj.trans hce_X
  ext A hA
  rw [Measure.map_apply hXXhat hA, Measure.restrict_apply (hXXhat hA),
    withDensity_apply _ hA, setLIntegral_map hA hg₁_meas hXXhat]
  have h_int_ind : ∫ ω in XXhat ⁻¹' A, E.indicator (fun _ ↦ (1 : ℝ)) ω ∂P =
      P.real (XXhat ⁻¹' A ∩ E) := by
    rw [setIntegral_indicator hE_meas, setIntegral_const, smul_eq_mul, mul_one, Set.inter_comm]
  have h_int_eq : ∫ ω in XXhat ⁻¹' A, E.indicator (fun _ ↦ (1 : ℝ)) ω ∂P =
      ∫ ω in XXhat ⁻¹' A, (((P.restrict E).map X_rv).rnDeriv (P.map X_rv) (X_rv ω)).toReal ∂P := by
    rw [← setIntegral_condExp hmXXhat ((integrable_const (1 : ℝ)).indicator hE_meas)
      ⟨A, hA, rfl⟩]
    exact setIntegral_congr_ae (hXXhat hA) (hce_XXhat.mono fun _ h _ ↦ h)
  have hr_int_on :
      IntegrableOn (fun ω ↦ (((P.restrict E).map X_rv).rnDeriv (P.map X_rv) (X_rv ω)).toReal)
        (XXhat ⁻¹' A) P := by
    refine (integrableOn_const (C := (1 : ℝ)) (hs := measure_ne_top P _)).mono'
      ((Measure.measurable_rnDeriv _ _).ennreal_toReal.comp hX).aestronglyMeasurable.restrict ?_
    filter_upwards [ae_restrict_of_ae hr_le_one] with ω hω
    rw [Real.norm_of_nonneg ENNReal.toReal_nonneg]
    exact (ENNReal.toReal_le_toReal (ne_top_of_le_ne_top ENNReal.one_ne_top hω)
      ENNReal.one_ne_top).mpr hω
  rw [← ENNReal.ofReal_toReal (measure_ne_top P (XXhat ⁻¹' A ∩ E)),
    ← Measure.real, ← h_int_ind, h_int_eq,
    ofReal_integral_eq_lintegral_ofReal hr_int_on
      (Filter.Eventually.of_forall fun _ ↦ ENNReal.toReal_nonneg)]
  refine setLIntegral_congr_fun_ae (hXXhat hA) ?_
  filter_upwards [hr_le_one] with ω hω _
  exact ENNReal.ofReal_toReal (ne_top_of_le_ne_top ENNReal.one_ne_top hω)

/-- Lebesgue-integral factorization under a Markov chain `S ↔ X ↔ X̂` for an `S`-measurable event
`E` and arbitrary measurable `g : X → Xhat → ℝ≥0∞`. -/
theorem lintegral_restrict_eq_lintegral_rnDeriv_mul
    {Ω S X Xhat : Type*} [mΩ : MeasurableSpace Ω] [MeasurableSpace S]
    [MeasurableSpace X] [MeasurableSpace Xhat] {P : Measure Ω} [IsProbabilityMeasure P]
    {S_rv : Ω → S} {X_rv : Ω → X} {Xhat_rv : Ω → Xhat}
    (hS : Measurable S_rv) (hX : Measurable X_rv) (hXhat : Measurable Xhat_rv)
    (hCI : SubsigmaCondIndep (MeasurableSpace.comap X_rv ‹_›)
      (MeasurableSpace.comap S_rv ‹_›) (MeasurableSpace.comap Xhat_rv ‹_›) P)
    {E : Set Ω} (hE : MeasurableSet[MeasurableSpace.comap S_rv ‹_›] E)
    {g : X → Xhat → ℝ≥0∞} (hg_meas : Measurable (Function.uncurry g)) :
    ∫⁻ ω in E, g (X_rv ω) (Xhat_rv ω) ∂P =
      ∫⁻ ω, ((P.restrict E).map X_rv).rnDeriv (P.map X_rv) (X_rv ω) *
        g (X_rv ω) (Xhat_rv ω) ∂P := by
  let XXhat : Ω → X × Xhat := fun ω ↦ (X_rv ω, Xhat_rv ω)
  have hXXhat : Measurable XXhat := hX.prodMk hXhat
  have hg₁_meas : Measurable (fun p : X × Xhat ↦
      ((P.restrict E).map X_rv).rnDeriv (P.map X_rv) p.1) :=
    (Measure.measurable_rnDeriv _ _).comp measurable_fst
  have hmap := map_restrict_eq_withDensity_of_subsigmaCondIndep hS hX hXhat hCI hE
  calc ∫⁻ ω in E, g (X_rv ω) (Xhat_rv ω) ∂P
      = ∫⁻ p, Function.uncurry g p ∂((P.restrict E).map XXhat) := by
        rw [lintegral_map hg_meas hXXhat]; rfl
    _ = ∫⁻ p, (((P.restrict E).map X_rv).rnDeriv (P.map X_rv) p.1 *
          Function.uncurry g p) ∂(P.map XXhat) := by
        rw [hmap, lintegral_withDensity_eq_lintegral_mul _ hg₁_meas hg_meas]; rfl
    _ = ∫⁻ ω, ((P.restrict E).map X_rv).rnDeriv (P.map X_rv) (X_rv ω) *
          g (X_rv ω) (Xhat_rv ω) ∂P := by
        exact lintegral_map (hg₁_meas.mul hg_meas) hXXhat

/-- Integrability equivalence and Bochner-integral factorization under a Markov chain `S ↔ X ↔ X̂`
for an `S`-measurable event `E` and nonnegative measurable `φ : X → Xhat → ℝ`, requiring no
global integrability hypothesis on `φ`. -/
theorem integrableOn_iff_integrable_rnDeriv_mul_of_subsigmaCondIndep
    {Ω S X Xhat : Type*} [mΩ : MeasurableSpace Ω] [MeasurableSpace S]
    [MeasurableSpace X] [MeasurableSpace Xhat] {P : Measure Ω} [IsProbabilityMeasure P]
    {S_rv : Ω → S} {X_rv : Ω → X} {Xhat_rv : Ω → Xhat}
    (hS : Measurable S_rv) (hX : Measurable X_rv) (hXhat : Measurable Xhat_rv)
    (hCI : SubsigmaCondIndep (MeasurableSpace.comap X_rv ‹_›)
      (MeasurableSpace.comap S_rv ‹_›) (MeasurableSpace.comap Xhat_rv ‹_›) P)
    {E : Set Ω} (hE : MeasurableSet[MeasurableSpace.comap S_rv ‹_›] E)
    {φ : X → Xhat → ℝ} (hφ_meas : Measurable (Function.uncurry φ))
    (hφ_nn : ∀ x xhat, 0 ≤ φ x xhat) :
    (IntegrableOn (fun ω ↦ φ (X_rv ω) (Xhat_rv ω)) E P ↔
      Integrable (fun ω ↦ (((P.restrict E).map X_rv).rnDeriv (P.map X_rv) (X_rv ω)).toReal *
        φ (X_rv ω) (Xhat_rv ω)) P) ∧
    ∫ ω in E, φ (X_rv ω) (Xhat_rv ω) ∂P =
      ∫ ω, (((P.restrict E).map X_rv).rnDeriv (P.map X_rv) (X_rv ω)).toReal *
        φ (X_rv ω) (Xhat_rv ω) ∂P := by
  have hXXhat : Measurable (fun ω ↦ (X_rv ω, Xhat_rv ω)) := hX.prodMk hXhat
  have hr_meas : Measurable (fun ω ↦
      (((P.restrict E).map X_rv).rnDeriv (P.map X_rv) (X_rv ω)).toReal) :=
    (Measure.measurable_rnDeriv _ _).ennreal_toReal.comp hX
  have hφ_comp_meas : Measurable (fun ω ↦ φ (X_rv ω) (Xhat_rv ω)) := hφ_meas.comp hXXhat
  have hr_le_one : ∀ᵐ ω ∂P, (((P.restrict E).map X_rv).rnDeriv (P.map X_rv) (X_rv ω)) ≤ 1 :=
    ae_of_ae_map hX.aemeasurable
      (Measure.rnDeriv_le_one_of_le (Measure.map_mono Measure.restrict_le_self hX))
  have hlint : ∫⁻ ω in E, ENNReal.ofReal (φ (X_rv ω) (Xhat_rv ω)) ∂P =
      ∫⁻ ω, ENNReal.ofReal ((((P.restrict E).map X_rv).rnDeriv (P.map X_rv) (X_rv ω)).toReal *
        φ (X_rv ω) (Xhat_rv ω)) ∂P := by
    rw [lintegral_restrict_eq_lintegral_rnDeriv_mul (g := fun x xhat ↦ ENNReal.ofReal (φ x xhat))
      hS hX hXhat hCI hE (ENNReal.measurable_ofReal.comp hφ_meas)]
    refine lintegral_congr_ae ?_
    filter_upwards [hr_le_one] with ω hω
    have hfin : ((P.restrict E).map X_rv).rnDeriv (P.map X_rv) (X_rv ω) ≠ ⊤ :=
      ne_top_of_le_ne_top ENNReal.one_ne_top hω
    rw [ENNReal.ofReal_mul ENNReal.toReal_nonneg, ENNReal.ofReal_toReal hfin]
  have hint_iff : IntegrableOn (fun ω ↦ φ (X_rv ω) (Xhat_rv ω)) E P ↔
      Integrable (fun ω ↦ (((P.restrict E).map X_rv).rnDeriv (P.map X_rv) (X_rv ω)).toReal *
        φ (X_rv ω) (Xhat_rv ω)) P := by
    have hfi1 : HasFiniteIntegral (fun ω ↦ φ (X_rv ω) (Xhat_rv ω)) (P.restrict E) ↔
        ∫⁻ ω in E, ENNReal.ofReal (φ (X_rv ω) (Xhat_rv ω)) ∂P < ⊤ := by
      rw [hasFiniteIntegral_iff_ofReal (Filter.Eventually.of_forall fun _ ↦ hφ_nn _ _)]
    have hfi2 : HasFiniteIntegral (fun ω ↦
          (((P.restrict E).map X_rv).rnDeriv (P.map X_rv) (X_rv ω)).toReal *
            φ (X_rv ω) (Xhat_rv ω)) P ↔
        ∫⁻ ω, ENNReal.ofReal ((((P.restrict E).map X_rv).rnDeriv (P.map X_rv) (X_rv ω)).toReal *
          φ (X_rv ω) (Xhat_rv ω)) ∂P < ⊤ := by
      rw [hasFiniteIntegral_iff_ofReal
        (Filter.Eventually.of_forall fun _ ↦ mul_nonneg ENNReal.toReal_nonneg (hφ_nn _ _))]
    constructor
    · intro h
      refine ⟨(hr_meas.mul hφ_comp_meas).aestronglyMeasurable, ?_⟩
      exact hfi2.mpr (hlint ▸ hfi1.mp h.2)
    · intro h
      refine ⟨hφ_comp_meas.aestronglyMeasurable.restrict, ?_⟩
      exact hfi1.mpr (hlint.symm ▸ hfi2.mp h.2)
  refine ⟨hint_iff, ?_⟩
  rw [integral_eq_lintegral_of_nonneg_ae (Filter.Eventually.of_forall fun ω ↦ hφ_nn _ _)
      hφ_comp_meas.aestronglyMeasurable.restrict,
    integral_eq_lintegral_of_nonneg_ae
      (Filter.Eventually.of_forall fun ω ↦ mul_nonneg ENNReal.toReal_nonneg (hφ_nn _ _))
      (hr_meas.mul hφ_comp_meas).aestronglyMeasurable,
    hlint]

end ProbabilityTheory

namespace InformationTheory

section MarkovCoupling

/-- Canonical Markov coupling of a finite-state joint measure `μ : Measure (S × X)` and a
channel-induced coupling `π : Measure (X × Xhat)` (with `π.fst = μ.snd`), constructed via
finite-state Radon–Nikodym densities without requiring standard Borel hypotheses on `X` or
`Xhat`. -/
def markovCoupling {S X Xhat : Type*} [Fintype S] [MeasurableSpace S]
    [MeasurableSpace X] [MeasurableSpace Xhat]
    (μ : Measure (S × X)) (π : Measure (X × Xhat)) : Measure (S × X × Xhat) :=
  ∑ s : S,
    (π.withDensity fun p ↦
      ((μ.restrict ({s} ×ˢ Set.univ)).map Prod.snd).rnDeriv (μ.map Prod.snd) p.1).map
      (fun p ↦ (s, p.1, p.2))

/-- Definitional unfolding of `markovCoupling`. -/
lemma markovCoupling_def {S X Xhat : Type*} [Fintype S] [MeasurableSpace S]
    [MeasurableSpace X] [MeasurableSpace Xhat]
    (μ : Measure (S × X)) (π : Measure (X × Xhat)) :
    markovCoupling μ π =
      ∑ s : S,
        (π.withDensity fun p ↦
          ((μ.restrict ({s} ×ˢ Set.univ)).map Prod.snd).rnDeriv (μ.map Prod.snd) p.1).map
          (fun p ↦ (s, p.1, p.2)) := by rfl

private lemma sum_rnDeriv_slice_ae_eq_one {S X : Type*} [Fintype S] [MeasurableSpace S]
    [MeasurableSingletonClass S] [MeasurableSpace X] (μ : Measure (S × X)) [IsFiniteMeasure μ] :
    (fun x : X ↦ ∑ s : S,
      ((μ.restrict ({s} ×ˢ Set.univ)).map Prod.snd).rnDeriv (μ.map Prod.snd) x) =ᵐ[μ.map Prod.snd]
      (fun _ ↦ (1 : ℝ≥0∞)) := by
  have hsum_meas : (∑ s : S, (μ.restrict ({s} ×ˢ Set.univ)).map Prod.snd) = μ.map Prod.snd := by
    ext E hE
    rw [FunLike.coe_sum, Finset.sum_apply, Measure.map_apply measurable_snd hE]
    have hdisj : Pairwise (Disjoint on fun s : S ↦ Prod.snd ⁻¹' E ∩ ({s} ×ˢ Set.univ)) := by
      intro s₁ s₂ hne
      rw [Function.onFun, Set.disjoint_left]
      intro p hp₁ hp₂
      exact hne (hp₁.2.1.symm.trans hp₂.2.1)
    have hunion : (⋃ s : S, Prod.snd ⁻¹' E ∩ ({s} ×ˢ Set.univ)) = Prod.snd ⁻¹' E := by
      ext ⟨s, x⟩; simp
    calc ∑ s : S, ((μ.restrict ({s} ×ˢ Set.univ)).map Prod.snd) E
        = ∑ s : S, μ (Prod.snd ⁻¹' E ∩ ({s} ×ˢ Set.univ)) :=
          Finset.sum_congr rfl fun s _ ↦ by
            rw [Measure.map_apply measurable_snd hE, Measure.restrict_apply (measurable_snd hE)]
      _ = μ (⋃ s : S, Prod.snd ⁻¹' E ∩ ({s} ×ˢ Set.univ)) := by
          rw [measure_iUnion hdisj fun s ↦
            (measurable_snd hE).inter ((measurableSet_singleton s).prod MeasurableSet.univ),
            tsum_fintype]
      _ = μ (Prod.snd ⁻¹' E) := by rw [hunion]
  have hwd : (μ.map Prod.snd).withDensity (fun x : X ↦ ∑ s : S,
      ((μ.restrict ({s} ×ˢ Set.univ)).map Prod.snd).rnDeriv (μ.map Prod.snd) x) =
      μ.map Prod.snd := by
    ext E hE
    rw [withDensity_apply _ hE, lintegral_finsetSum _ fun s _ ↦ Measure.measurable_rnDeriv _ _]
    have hterm : ∀ s : S, ∫⁻ x in E,
        ((μ.restrict ({s} ×ˢ Set.univ)).map Prod.snd).rnDeriv (μ.map Prod.snd) x ∂(μ.map Prod.snd) =
        ((μ.restrict ({s} ×ˢ Set.univ)).map Prod.snd) E := fun s ↦
      Measure.setLIntegral_rnDeriv
        (Measure.absolutelyContinuous_of_le
          (Measure.map_mono Measure.restrict_le_self measurable_snd))
        E
    simp_rw [hterm]
    rw [← Finset.sum_apply, ← FunLike.coe_sum, hsum_meas]
  have h1 := Measure.rnDeriv_withDensity (μ.map Prod.snd)
    (f := fun x : X ↦ ∑ s : S,
      ((μ.restrict ({s} ×ˢ Set.univ)).map Prod.snd).rnDeriv (μ.map Prod.snd) x)
    (Finset.measurable_sum Finset.univ fun s _ ↦
      Measure.measurable_rnDeriv ((μ.restrict ({s} ×ˢ Set.univ)).map Prod.snd) (μ.map Prod.snd))
  rw [hwd] at h1
  exact h1.symm.trans (Measure.rnDeriv_self (μ.map Prod.snd))

/-- Evaluation of `markovCoupling μ π` on a measurable set `E ⊆ S × X × Xhat`. -/
theorem markovCoupling_apply {S X Xhat : Type*} [Fintype S] [MeasurableSpace S]
    [MeasurableSpace X] [MeasurableSpace Xhat]
    (μ : Measure (S × X)) (π : Measure (X × Xhat)) {E : Set (S × X × Xhat)} (hE : MeasurableSet E) :
    markovCoupling μ π E =
      ∑ s : S, ∫⁻ p in (fun p : X × Xhat ↦ (s, p.1, p.2)) ⁻¹' E,
        ((μ.restrict ({s} ×ˢ Set.univ)).map Prod.snd).rnDeriv (μ.map Prod.snd) p.1 ∂π := by
  rw [markovCoupling_def, FunLike.coe_sum, Finset.sum_apply]
  refine Finset.sum_congr rfl fun s _ ↦ ?_
  have hφ : Measurable (fun p : X × Xhat ↦ (s, p.1, p.2)) :=
    measurable_const.prodMk (measurable_fst.prodMk measurable_snd)
  rw [Measure.map_apply hφ hE, withDensity_apply _ (hφ hE)]

/-- Linearity of `markovCoupling μ` under nonnegative linear combinations of `π`. -/
theorem markovCoupling_smul_add_smul {S X Xhat : Type*} [Fintype S] [MeasurableSpace S]
    [MeasurableSpace X] [MeasurableSpace Xhat]
    (μ : Measure (S × X)) (π₁ π₂ : Measure (X × Xhat)) (a b : ℝ≥0∞) :
    markovCoupling μ (a • π₁ + b • π₂) =
      a • markovCoupling μ π₁ + b • markovCoupling μ π₂ := by
  ext E hE
  rw [markovCoupling_apply μ _ hE, FunLike.coe_add, Pi.add_apply, FunLike.coe_smul,
    FunLike.coe_smul, Pi.smul_apply, Pi.smul_apply,
    markovCoupling_apply μ π₁ hE, markovCoupling_apply μ π₂ hE,
    Finset.smul_sum, Finset.smul_sum, ← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun s _ ↦ ?_
  rw [Measure.restrict_add, Measure.restrict_smul, Measure.restrict_smul,
    lintegral_add_measure, lintegral_smul_measure, lintegral_smul_measure, smul_eq_mul, smul_eq_mul]

/-- The `(X, Xhat)`-marginal of `markovCoupling μ π` equals `π` whenever `π.fst = μ.snd`. -/
theorem markovCoupling_map_snd {S X Xhat : Type*} [Fintype S] [MeasurableSpace S]
    [MeasurableSingletonClass S] [MeasurableSpace X] [MeasurableSpace Xhat]
    (μ : Measure (S × X)) [IsFiniteMeasure μ] (π : Measure (X × Xhat))
    (hπ : π.fst = μ.snd) :
    (markovCoupling μ π).map Prod.snd = π := by
  ext E hE
  rw [Measure.map_apply measurable_snd hE, markovCoupling_apply μ π (measurable_snd hE)]
  have hpre : ∀ s : S,
      (fun p : X × Xhat ↦ (s, p.1, p.2)) ⁻¹' (Prod.snd ⁻¹' E) = E := fun _ ↦ rfl
  simp_rw [hpre]
  rw [← lintegral_finsetSum Finset.univ
    (f := fun (s : S) (p : X × Xhat) ↦
      ((μ.restrict ({s} ×ˢ Set.univ)).map Prod.snd).rnDeriv (μ.map Prod.snd) p.1)
    (fun s _ ↦ (Measure.measurable_rnDeriv _ _).comp measurable_fst)]
  have hae : (fun p : X × Xhat ↦ ∑ s : S,
      ((μ.restrict ({s} ×ˢ Set.univ)).map Prod.snd).rnDeriv (μ.map Prod.snd) p.1) =ᵐ[π]
      (fun _ ↦ (1 : ℝ≥0∞)) := by
    have h1 : ∀ᵐ x ∂π.fst, (∑ s : S,
        ((μ.restrict ({s} ×ˢ Set.univ)).map Prod.snd).rnDeriv (μ.map Prod.snd) x) = 1 := by
      rw [hπ]; exact sum_rnDeriv_slice_ae_eq_one μ
    exact ae_of_ae_map measurable_fst.aemeasurable h1
  rw [setLIntegral_congr_fun_ae hE (hae.mono fun _ h _ ↦ h), setLIntegral_one]

/-- `markovCoupling μ π` is a probability measure whenever `μ` is finite, `π` is a probability
measure, and `π.fst = μ.snd`. -/
theorem markovCoupling_isProbabilityMeasure {S X Xhat : Type*} [Fintype S] [MeasurableSpace S]
    [MeasurableSingletonClass S] [MeasurableSpace X] [MeasurableSpace Xhat]
    (μ : Measure (S × X)) [IsFiniteMeasure μ] (π : Measure (X × Xhat)) [IsProbabilityMeasure π]
    (hπ : π.fst = μ.snd) :
    IsProbabilityMeasure (markovCoupling μ π) := by
  constructor
  have h := congrArg (fun m : Measure (X × Xhat) ↦ m Set.univ) (markovCoupling_map_snd μ π hπ)
  simpa [Measure.map_apply measurable_snd MeasurableSet.univ] using h

/-- The `(S, X)`-marginal of `markovCoupling μ π` equals `μ` whenever `π.fst = μ.snd`. -/
theorem markovCoupling_map_fst_snd {S X Xhat : Type*} [Fintype S] [MeasurableSpace S]
    [MeasurableSingletonClass S] [MeasurableSpace X] [MeasurableSpace Xhat]
    (μ : Measure (S × X)) [IsFiniteMeasure μ] (π : Measure (X × Xhat))
    (hπ : π.fst = μ.snd) :
    (markovCoupling μ π).map (fun t ↦ (t.1, t.2.1)) = μ := by
  have hproj : Measurable (fun t : S × X × Xhat ↦ (t.1, t.2.1)) :=
    measurable_fst.prodMk (measurable_fst.comp measurable_snd)
  ext E hE
  have hslice : ∀ s : S,
      ((markovCoupling μ π).map (fun t ↦ (t.1, t.2.1))) (E ∩ ({s} ×ˢ Set.univ)) =
        μ (E ∩ ({s} ×ˢ Set.univ)) := by
    intro s
    have hEs : MeasurableSet (E ∩ ({s} ×ˢ Set.univ)) :=
      hE.inter ((measurableSet_singleton s).prod MeasurableSet.univ)
    rw [Measure.map_apply hproj hEs, markovCoupling_apply μ π (hproj hEs),
      Finset.sum_eq_single s]
    · let A : Set X := Prod.mk s ⁻¹' E
      have hA : MeasurableSet A := (measurable_const.prodMk measurable_id) hE
      have hpre : (fun p : X × Xhat ↦ (s, p.1, p.2)) ⁻¹'
          ((fun t : S × X × Xhat ↦ (t.1, t.2.1)) ⁻¹' (E ∩ ({s} ×ˢ Set.univ))) =
          Prod.fst ⁻¹' A := by
        ext ⟨x, xhat⟩; simp [A]
      rw [hpre, ← setLIntegral_map hA (Measure.measurable_rnDeriv _ _) measurable_fst]
      change ∫⁻ x in A,
          ((μ.restrict ({s} ×ˢ Set.univ)).map Prod.snd).rnDeriv (μ.map Prod.snd) x ∂π.fst = _
      have hac : (μ.restrict ({s} ×ˢ Set.univ)).map Prod.snd ≪ μ.map Prod.snd :=
        Measure.absolutelyContinuous_of_le
          (Measure.map_mono Measure.restrict_le_self measurable_snd)
      rw [hπ, Measure.snd, Measure.setLIntegral_rnDeriv hac A,
        Measure.map_apply measurable_snd hA, Measure.restrict_apply (measurable_snd hA)]
      congr 1; ext ⟨s', x⟩; simp only [Set.mem_inter_iff, Set.mem_preimage, Set.mem_prod,
        Set.mem_singleton_iff, Set.mem_univ, and_true, A]
      exact ⟨fun ⟨hx, hs'⟩ ↦ ⟨hs'.symm ▸ hx, hs'⟩, fun ⟨hx, hs'⟩ ↦ ⟨hs' ▸ hx, hs'⟩⟩
    · intro s' _ hs'
      have hemp : (fun p : X × Xhat ↦ (s', p.1, p.2)) ⁻¹'
          ((fun t : S × X × Xhat ↦ (t.1, t.2.1)) ⁻¹' (E ∩ ({s} ×ˢ Set.univ))) = ∅ := by
        ext ⟨x, xhat⟩; simp [hs']
      rw [hemp, setLIntegral_empty]
    · intro h; exact False.elim (h (Finset.mem_univ s))
  have hdisj : Pairwise (Disjoint on fun s : S ↦ E ∩ ({s} ×ˢ Set.univ)) := by
    intro s₁ s₂ hne
    rw [Function.onFun, Set.disjoint_left]
    intro p hp₁ hp₂
    exact hne (hp₁.2.1.symm.trans hp₂.2.1)
  have hunion : (⋃ s : S, E ∩ ({s} ×ˢ Set.univ)) = E := by ext ⟨s, x⟩; simp
  have hmeas_s : ∀ s : S, MeasurableSet (E ∩ ({s} ×ˢ Set.univ)) := fun s ↦
    hE.inter ((measurableSet_singleton s).prod MeasurableSet.univ)
  rw [← hunion, measure_iUnion hdisj hmeas_s, measure_iUnion hdisj hmeas_s,
    tsum_fintype, tsum_fintype]
  exact Finset.sum_congr rfl fun s _ ↦ hslice s

/-- Pushing forward the `{s}`-slice of `markovCoupling μ π` to `X × Xhat` recovers the
Radon–Nikodym weighted measure `π.withDensity (fun p ↦ rnDeriv_s p.1)`. -/
theorem markovCoupling_restrict_fst_map_snd {S X Xhat : Type*} [Fintype S] [MeasurableSpace S]
    [MeasurableSingletonClass S] [MeasurableSpace X] [MeasurableSpace Xhat]
    (μ : Measure (S × X)) (π : Measure (X × Xhat)) (s : S) :
    ((markovCoupling μ π).restrict (Prod.fst ⁻¹' {s})).map Prod.snd =
      π.withDensity (fun p ↦
        ((μ.restrict ({s} ×ˢ Set.univ)).map Prod.snd).rnDeriv (μ.map Prod.snd) p.1) := by
  ext E hE
  have hEs : MeasurableSet (Prod.snd ⁻¹' E ∩ Prod.fst ⁻¹' {s}) :=
    (measurable_snd hE).inter (measurable_fst (measurableSet_singleton s))
  rw [Measure.map_apply measurable_snd hE, Measure.restrict_apply (measurable_snd hE),
    markovCoupling_apply μ π hEs, withDensity_apply _ hE, Finset.sum_eq_single s]
  · have hpre : (fun p : X × Xhat ↦ (s, p.1, p.2)) ⁻¹'
        (Prod.snd ⁻¹' E ∩ Prod.fst ⁻¹' {s}) = E := by ext ⟨x, xhat⟩; simp
    rw [hpre]
  · intro s' _ hs'
    have hemp : (fun p : X × Xhat ↦ (s', p.1, p.2)) ⁻¹'
        (Prod.snd ⁻¹' E ∩ Prod.fst ⁻¹' {s}) = ∅ := by ext ⟨x, xhat⟩; simp [hs']
    rw [hemp, setLIntegral_empty]
  · intro h; exact False.elim (h (Finset.mem_univ s))

/-- `markovCoupling μ π` satisfies the Markov chain `S ↔ X ↔ Xhat`. -/
theorem markovCoupling_subsigmaCondIndep {S X Xhat : Type*} [Fintype S] [MeasurableSpace S]
    [MeasurableSingletonClass S] [MeasurableSpace X] [MeasurableSpace Xhat]
    (μ : Measure (S × X)) [IsFiniteMeasure μ] (π : Measure (X × Xhat)) [IsProbabilityMeasure π]
    (hπ : π.fst = μ.snd) :
    SubsigmaCondIndep (MeasurableSpace.comap (fun t : S × X × Xhat ↦ t.2.1) ‹_›)
      (MeasurableSpace.comap (fun t : S × X × Xhat ↦ t.1) ‹_›)
      (MeasurableSpace.comap (fun t : S × X × Xhat ↦ t.2.2) ‹_›)
      (markovCoupling μ π) := by
  have : IsProbabilityMeasure (markovCoupling μ π) :=
    markovCoupling_isProbabilityMeasure μ π hπ
  rw [subsigmaCondIndep_iff_rnDeriv_factor
    (U := fun t : S × X × Xhat ↦ t.1) (V := fun t : S × X × Xhat ↦ t.2.1)
    (W := fun t : S × X × Xhat ↦ t.2.2)
    measurable_fst (measurable_fst.comp measurable_snd) (measurable_snd.comp measurable_snd)]
  intro s
  have hmap_snd : (markovCoupling μ π).map (fun t : S × X × Xhat ↦ (t.2.1, t.2.2)) = π :=
    markovCoupling_map_snd μ π hπ
  have hmap_fst_snd : (markovCoupling μ π).map (fun t : S × X × Xhat ↦ (t.1, t.2.1)) = μ :=
    markovCoupling_map_fst_snd μ π hπ
  have hmap_X : (markovCoupling μ π).map (fun t : S × X × Xhat ↦ t.2.1) = μ.map Prod.snd := by
    have hproj : Measurable (fun t : S × X × Xhat ↦ (t.1, t.2.1)) :=
      measurable_fst.prodMk (measurable_fst.comp measurable_snd)
    have hcomp : (fun t : S × X × Xhat ↦ t.2.1) = Prod.snd ∘ fun t ↦ (t.1, t.2.1) := rfl
    rw [hcomp, ← Measure.map_map measurable_snd hproj, hmap_fst_snd]
  have hmap_res_X :
      ((markovCoupling μ π).restrict (Prod.fst ⁻¹' {s})).map (fun t : S × X × Xhat ↦ t.2.1) =
        (μ.restrict ({s} ×ˢ Set.univ)).map Prod.snd := by
    have hX : Measurable (fun t : S × X × Xhat ↦ t.2.1) := measurable_fst.comp measurable_snd
    have hproj : Measurable (fun t : S × X × Xhat ↦ (t.1, t.2.1)) :=
      measurable_fst.prodMk hX
    ext A hA
    rw [Measure.map_apply hX hA, Measure.restrict_apply (hX hA),
      Measure.map_apply measurable_snd hA, Measure.restrict_apply (measurable_snd hA)]
    have hE := congrArg (fun m : Measure (S × X) ↦ m (Prod.snd ⁻¹' A ∩ ({s} ×ˢ Set.univ)))
      hmap_fst_snd
    rw [Measure.map_apply hproj
      ((measurable_snd hA).inter ((measurableSet_singleton s).prod MeasurableSet.univ))] at hE
    have hset : (fun t : S × X × Xhat ↦ t.2.1) ⁻¹' A ∩ Prod.fst ⁻¹' {s} =
        (fun t : S × X × Xhat ↦ (t.1, t.2.1)) ⁻¹' (Prod.snd ⁻¹' A ∩ {s} ×ˢ Set.univ) := by
      ext ⟨s', x, xhat⟩; simp
    rw [hset]; exact hE
  have hmap_res_snd :
      ((markovCoupling μ π).restrict (Prod.fst ⁻¹' {s})).map
        (fun t : S × X × Xhat ↦ (t.2.1, t.2.2)) =
      π.withDensity (fun p ↦
        ((μ.restrict ({s} ×ˢ Set.univ)).map Prod.snd).rnDeriv (μ.map Prod.snd) p.1) :=
    markovCoupling_restrict_fst_map_snd μ π s
  rw [hmap_snd, hmap_res_snd, hmap_X, hmap_res_X]
  filter_upwards [Measure.rnDeriv_withDensity π
    (f := fun p : X × Xhat ↦
      ((μ.restrict ({s} ×ˢ Set.univ)).map Prod.snd).rnDeriv (μ.map Prod.snd) p.1)
    ((Measure.measurable_rnDeriv _ _).comp measurable_fst)] with p hp
  rw [hp]

/-- Uniqueness of the Markov coupling: any probability measure `ν` on `S × X × Xhat` with
`(S, X)`-marginal `μ` satisfying `S ↔ X ↔ Xhat` equals `markovCoupling μ (ν.map Prod.snd)`. -/
theorem markovCoupling_eq_self {S X Xhat : Type*} [Fintype S] [MeasurableSpace S]
    [MeasurableSingletonClass S] [MeasurableSpace X] [MeasurableSpace Xhat]
    (μ : Measure (S × X)) (ν : Measure (S × X × Xhat)) [IsProbabilityMeasure ν]
    (hmarg : ν.map (fun t ↦ (t.1, t.2.1)) = μ)
    (hCI : SubsigmaCondIndep (MeasurableSpace.comap (fun t : S × X × Xhat ↦ t.2.1) ‹_›)
      (MeasurableSpace.comap (fun t : S × X × Xhat ↦ t.1) ‹_›)
      (MeasurableSpace.comap (fun t : S × X × Xhat ↦ t.2.2) ‹_›) ν) :
    markovCoupling μ (ν.map Prod.snd) = ν := by
  have hX : Measurable (fun t : S × X × Xhat ↦ t.2.1) := measurable_fst.comp measurable_snd
  have hproj : Measurable (fun t : S × X × Xhat ↦ (t.1, t.2.1)) := measurable_fst.prodMk hX
  have hmap_X : ν.map (fun t : S × X × Xhat ↦ t.2.1) = μ.map Prod.snd := by
    have hcomp : (fun t : S × X × Xhat ↦ t.2.1) = Prod.snd ∘ fun t ↦ (t.1, t.2.1) := rfl
    rw [hcomp, ← Measure.map_map measurable_snd hproj, hmarg]
  have hmap_res_X : ∀ s : S,
      (ν.restrict (Prod.fst ⁻¹' {s})).map (fun t : S × X × Xhat ↦ t.2.1) =
        (μ.restrict ({s} ×ˢ Set.univ)).map Prod.snd := by
    intro s
    ext A hA
    rw [Measure.map_apply hX hA, Measure.restrict_apply (hX hA),
      Measure.map_apply measurable_snd hA, Measure.restrict_apply (measurable_snd hA)]
    have hE := congrArg (fun m : Measure (S × X) ↦ m (Prod.snd ⁻¹' A ∩ ({s} ×ˢ Set.univ))) hmarg
    rw [Measure.map_apply hproj
      ((measurable_snd hA).inter ((measurableSet_singleton s).prod MeasurableSet.univ))] at hE
    have hset : (fun t : S × X × Xhat ↦ t.2.1) ⁻¹' A ∩ Prod.fst ⁻¹' {s} =
        (fun t : S × X × Xhat ↦ (t.1, t.2.1)) ⁻¹' (Prod.snd ⁻¹' A ∩ {s} ×ˢ Set.univ) := by
      ext ⟨s', x, xhat⟩; simp
    rw [hset]; exact hE
  ext E hE
  have hslice : ∀ s : S,
      markovCoupling μ (ν.map Prod.snd) (E ∩ Prod.fst ⁻¹' {s}) = ν (E ∩ Prod.fst ⁻¹' {s}) := by
    intro s
    let B : Set (X × Xhat) := (fun p : X × Xhat ↦ (s, p.1, p.2)) ⁻¹' E
    have hB : MeasurableSet B :=
      (measurable_const.prodMk (measurable_fst.prodMk measurable_snd)) hE
    have hLHS : markovCoupling μ (ν.map Prod.snd) (E ∩ Prod.fst ⁻¹' {s}) =
        ((markovCoupling μ (ν.map Prod.snd)).restrict (Prod.fst ⁻¹' {s})).map Prod.snd B := by
      rw [Measure.map_apply measurable_snd hB, Measure.restrict_apply (measurable_snd hB)]
      congr 1; ext ⟨s', x, xhat⟩
      simp only [Set.mem_inter_iff, Set.mem_preimage, Set.mem_singleton_iff, B]
      exact ⟨fun ⟨h1, h2⟩ ↦ ⟨h2 ▸ h1, h2⟩, fun ⟨h1, h2⟩ ↦ ⟨h2.symm ▸ h1, h2⟩⟩
    have hRHS : ν (E ∩ Prod.fst ⁻¹' {s}) =
        (ν.restrict (Prod.fst ⁻¹' {s})).map Prod.snd B := by
      rw [Measure.map_apply measurable_snd hB, Measure.restrict_apply (measurable_snd hB)]
      congr 1; ext ⟨s', x, xhat⟩
      simp only [Set.mem_inter_iff, Set.mem_preimage, Set.mem_singleton_iff, B]
      exact ⟨fun ⟨h1, h2⟩ ↦ ⟨h2 ▸ h1, h2⟩, fun ⟨h1, h2⟩ ↦ ⟨h2.symm ▸ h1, h2⟩⟩
    rw [hLHS, hRHS, markovCoupling_restrict_fst_map_snd]
    have hE_s : MeasurableSet[MeasurableSpace.comap (fun t : S × X × Xhat ↦ t.1) ‹_›]
        (Prod.fst ⁻¹' {s}) := ⟨{s}, measurableSet_singleton s, rfl⟩
    have hwd := map_restrict_eq_withDensity_of_subsigmaCondIndep
      (S_rv := fun t : S × X × Xhat ↦ t.1) (X_rv := fun t : S × X × Xhat ↦ t.2.1)
      (Xhat_rv := fun t : S × X × Xhat ↦ t.2.2)
      measurable_fst hX (measurable_snd.comp measurable_snd) hCI hE_s
    rw [hmap_X, hmap_res_X s] at hwd
    change ((ν.map Prod.snd).withDensity _) B = ((ν.restrict (Prod.fst ⁻¹' {s})).map Prod.snd) B
    exact (congrArg (fun m : Measure (X × Xhat) ↦ m B) hwd).symm
  have hdisj : Pairwise (Disjoint on fun s : S ↦ E ∩ Prod.fst ⁻¹' {s}) := by
    intro s₁ s₂ hne
    rw [Function.onFun, Set.disjoint_left]
    intro t ht₁ ht₂
    exact hne (ht₁.2.symm.trans ht₂.2)
  have hunion : (⋃ s : S, E ∩ Prod.fst ⁻¹' {s}) = E := by ext ⟨s, x, xhat⟩; simp
  have hmeas_s : ∀ s : S, MeasurableSet (E ∩ Prod.fst ⁻¹' {s}) := fun s ↦
    hE.inter (measurable_fst (measurableSet_singleton s))
  rw [← hunion, measure_iUnion hdisj hmeas_s, measure_iUnion hdisj hmeas_s,
    tsum_fintype, tsum_fintype]
  exact Finset.sum_congr rfl fun s _ ↦ hslice s

/-- Pushing forward `markovCoupling μ π` by a measurable map `g : X × Xhat → X × Y` preserving
the `X`-coordinate commutes with `markovCoupling`. -/
theorem markovCoupling_map_prod_snd {S X Xhat Y : Type*} [Fintype S] [MeasurableSpace S]
    [MeasurableSpace X] [MeasurableSpace Xhat] [MeasurableSpace Y]
    (μ : Measure (S × X)) (π : Measure (X × Xhat)) {g : X × Xhat → X × Y}
    (hg : Measurable g) (hg_fst : ∀ p, (g p).1 = p.1) :
    (markovCoupling μ π).map (fun t : S × X × Xhat ↦ (t.1, g t.2)) =
      markovCoupling μ (π.map g) := by
  have hφ : Measurable (fun t : S × X × Xhat ↦ (t.1, g t.2)) :=
    measurable_fst.prodMk (hg.comp measurable_snd)
  ext E hE
  rw [Measure.map_apply hφ hE, markovCoupling_apply μ π (hφ hE),
    markovCoupling_apply μ (π.map g) hE]
  refine Finset.sum_congr rfl fun s _ ↦ ?_
  let A : Set (X × Y) := (fun q : X × Y ↦ (s, q.1, q.2)) ⁻¹' E
  have hA : MeasurableSet A :=
    (measurable_const.prodMk (measurable_fst.prodMk measurable_snd)) hE
  have hpre : (fun p : X × Xhat ↦ (s, p.1, p.2)) ⁻¹'
      ((fun t : S × X × Xhat ↦ (t.1, g t.2)) ⁻¹' E) = g ⁻¹' A := rfl
  rw [hpre]
  have hrhs := setLIntegral_map (μ := π) hA
    (f := fun q : X × Y ↦
      ((μ.restrict ({s} ×ˢ Set.univ)).map Prod.snd).rnDeriv (μ.map Prod.snd) q.1)
    ((Measure.measurable_rnDeriv _ _).comp measurable_fst) hg
  rw [show ((fun p : X × Y ↦ (s, p.1, p.2)) ⁻¹' E) = A from rfl, hrhs]
  refine setLIntegral_congr_fun (hg hA) fun p _ ↦ ?_
  simp only [hg_fst p]

/-- Restricting `markovCoupling μ π` to an `X`-measurable event commutes with `markovCoupling`. -/
theorem markovCoupling_restrict_snd_fst {S X Xhat : Type*} [Fintype S] [MeasurableSpace S]
    [MeasurableSpace X] [MeasurableSpace Xhat]
    (μ : Measure (S × X)) (π : Measure (X × Xhat)) {E : Set X} (hE : MeasurableSet E) :
    (markovCoupling μ π).restrict ((fun t : S × X × Xhat ↦ t.2.1) ⁻¹' E) =
      markovCoupling μ (π.restrict (Prod.fst ⁻¹' E)) := by
  have hE' : MeasurableSet ((fun t : S × X × Xhat ↦ t.2.1) ⁻¹' E) :=
    (measurable_fst.comp measurable_snd) hE
  ext A hA
  rw [Measure.restrict_apply hA, markovCoupling_apply μ π (hA.inter hE'),
    markovCoupling_apply μ (π.restrict (Prod.fst ⁻¹' E)) hA]
  refine Finset.sum_congr rfl fun s _ ↦ ?_
  have hpre : (fun p : X × Xhat ↦ (s, p.1, p.2)) ⁻¹'
      (A ∩ (fun t : S × X × Xhat ↦ t.2.1) ⁻¹' E) =
      ((fun p : X × Xhat ↦ (s, p.1, p.2)) ⁻¹' A) ∩ (Prod.fst ⁻¹' E) := rfl
  have hAs : MeasurableSet ((fun p : X × Xhat ↦ (s, p.1, p.2)) ⁻¹' A) :=
    (measurable_const.prodMk (measurable_fst.prodMk measurable_snd)) hA
  rw [hpre, Measure.restrict_restrict hAs]

end MarkovCoupling

end InformationTheory

end
