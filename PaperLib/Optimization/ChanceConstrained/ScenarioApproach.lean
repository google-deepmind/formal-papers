module

public import PaperLib.Optimization.ChanceConstrained.PerturbedRiskLevel
public import PaperLib.Optimization.ChanceConstrained.ScenarioBetaBound
public import PaperLib.Optimization.ChanceConstrained.ScenarioSubproblem

import PaperLib.Optimization.ChanceConstrained.ScenarioBetaMeasure

/-!
# Convex Scenario Approach and Distributionally Robust RVD Guarantees

Reusable theory for the **convex scenario approach** (Calafiore–Campi; Campi–Garatti) and
its distributionally robust extensions under the **relative variation distance** (RVD), building on
`PaperLib.Optimization.ChanceConstrained.ScenarioSubproblem` and
`PaperLib.Optimization.ChanceConstrained.ScenarioBetaMeasure`:

1. **Measurability and product-measure subset factorization**:
   `ChanceConstrained.measurable_subsample`,
   `ChanceConstrained.measurableSet_violationEvent_scenarioSolution`, and
   `ChanceConstrained.measurable_violationProb_scenarioSolution`, plus binomial-moment
   pushforward identities feeding `ChanceConstrained.scenario_measure_tail_bound`.
2. **Finite-sample scenario guarantees and RVD bounds**: unconditional leave-one-out expected
   violation bound `ChanceConstrained.expectedViolationProb_scenario_le_div`, exact binomial-tail
   probability bound `ChanceConstrained.prob_violationProb_gt_le_scenarioTailBound`, and two-level
   and one-level distributionally robust RVD guarantees
   `ChanceConstrained.prob_violationProb_gt_le_scenarioTailBound_rvd` and
   `ChanceConstrained.expectedViolationProb_scenario_le_rvd`.
3. **Non-degenerate continuous witness**: `ChanceConstrained.exists_nonDegenerate_scenario_witness`,
   instantiating all hypotheses simultaneously on `[0, ∞)` under the uniform distribution on
   `[0, 1]` and verifying exact attainment of `scenarioTailBound 2 1 (1 / 2) = 1 / 4`.

## Main declarations

- `ChanceConstrained.measurable_subsample`,
  `ChanceConstrained.measurableSet_violationEvent_scenarioSolution`,
  `ChanceConstrained.measurable_violationProb_scenarioSolution`,
  `ChanceConstrained.expectedViolationProb_scenario_le_div`,
  `ChanceConstrained.prob_violationProb_gt_le_scenarioTailBound_of_card_le`,
  `ChanceConstrained.prob_violationProb_gt_le_scenarioTailBound`,
  `ChanceConstrained.prob_violationProb_gt_le_scenarioTailBound_rvd`,
  `ChanceConstrained.expectedViolationProb_scenario_le_rvd`,
  `ChanceConstrained.exists_nonDegenerate_scenario_witness`.
-/

@[expose] public section

open Filter MeasureTheory Set
open scoped ENNReal NNReal Topology

namespace ChanceConstrained

/-! ### 1. Measurability and product-measure subset factorization -/

section MeasurabilityAndSplit

variable {X Ξ : Type*}

/-- Subsample projection `D ↦ subsample D I` is measurable on `Fin m → Ξ`. -/
theorem measurable_subsample [MeasurableSpace Ξ] {m : ℕ} (I : Finset (Fin m)) :
    Measurable (fun D : Fin m → Ξ ↦ subsample D I) :=
  measurable_pi_iff.mpr fun _ ↦ measurable_pi_apply _

/-- Measurability of `violationEvent g (scenarioSolution Xset J g D I)` when `g` is jointly
measurable. -/
theorem measurableSet_violationEvent_scenarioSolution [Nonempty X] [MeasurableSpace X]
    [MeasurableSpace Ξ] (Xset : Set X) (J : X → ℝ) (g : X → Ξ → ℝ)
    (hm_joint : Measurable (Function.uncurry g)) {m : ℕ} (D : Fin m → Ξ) (I : Finset (Fin m)) :
    MeasurableSet (violationEvent g (scenarioSolution Xset J g D I)) :=
  measurableSet_violationEvent g _ (hm_joint.comp (measurable_const.prodMk measurable_id))

/-- Measurability of `D ↦ violationProb P g (scenarioSolution Xset J g D I)` for any finite
measure `P` when `g` is jointly measurable and `D ↦ scenarioSolution Xset J g D I` is measurable.
-/
theorem measurable_violationProb_scenarioSolution [Nonempty X] [MeasurableSpace X]
    [MeasurableSpace Ξ] (Xset : Set X) (J : X → ℝ) (g : X → Ξ → ℝ) (P : Measure Ξ)
    [IsFiniteMeasure P] (hm_joint : Measurable (Function.uncurry g)) {m : ℕ} (I : Finset (Fin m))
    (hsol : Measurable fun D : Fin m → Ξ ↦ scenarioSolution Xset J g D I) :
    Measurable fun D : Fin m → Ξ ↦ violationProb P g (scenarioSolution Xset J g D I) := by
  let S : Set ((Fin m → Ξ) × Ξ) := {p | 0 < g (scenarioSolution Xset J g p.1 I) p.2}
  have hSm : MeasurableSet S :=
    measurableSet_lt measurable_const
      (hm_joint.comp ((hsol.comp measurable_fst).prodMk measurable_snd))
  have hfn : (fun D : Fin m → Ξ ↦ violationProb P g (scenarioSolution Xset J g D I)) =
      fun D ↦ (P (Prod.mk D ⁻¹' S)).toReal := by
    ext D
    rw [violationProb_def, Measure.real]
    congr 2
  rw [hfn]
  exact (measurable_measure_prodMk_left_finite hSm).ennreal_toReal

private lemma binomPMF_eq_zero_of_lt {N i : ℕ} (hi : N < i) (α : ℝ) :
    binomPMF N i α = 0 := by
  rw [binomPMF_def, Nat.choose_eq_zero_of_lt hi]
  simp

/-- When `N < d`, `scenarioTailBound N d ε = 1` for every `ε : ℝ`. -/
theorem scenarioTailBound_eq_one_of_lt {N d : ℕ} (hNd : N < d) (ε : ℝ) :
    scenarioTailBound N d ε = 1 := by
  rw [scenarioTailBound_def]
  have hsplit : Finset.range d = Finset.range (N + 1) ∪ Finset.Ico (N + 1) d := by
    ext i
    simp only [Finset.mem_union, Finset.mem_range, Finset.mem_Ico]
    omega
  have hdisj : Disjoint (Finset.range (N + 1)) (Finset.Ico (N + 1) d) := by
    rw [Finset.disjoint_left]
    intro i hi1 hi2
    rw [Finset.mem_range] at hi1
    rw [Finset.mem_Ico] at hi2
    omega
  rw [hsplit, Finset.sum_union hdisj, sum_binomPMF_eq_one]
  have hzero : ∑ i ∈ Finset.Ico (N + 1) d, binomPMF N i ε = 0 :=
    Finset.sum_eq_zero fun i hi ↦ binomPMF_eq_zero_of_lt (Finset.mem_Ico.mp hi).1 ε
  rw [hzero, add_zero]

private lemma image_univ_succAbove {m : ℕ} (i : Fin (m + 1)) :
    Finset.univ.image i.succAbove = Finset.univ.erase i := by
  ext j
  simp

private lemma ae_unique_erase_of_ae_unique_succ {X Ξ : Type*} [MeasurableSpace Ξ]
    (Xset : Set X) (J : X → ℝ) (g : X → Ξ → ℝ) (Phat : Measure Ξ) [IsProbabilityMeasure Phat]
    {m : ℕ}
    (huniq_m : ∀ᵐ D' ∂(Measure.pi fun _ : Fin m ↦ Phat),
      ∃ x, IsScenarioUniqueMinimizer Xset J g D' Finset.univ x)
    (i : Fin (m + 1)) :
    ∀ᵐ D ∂(Measure.pi fun _ : Fin (m + 1) ↦ Phat),
      ∃ x, IsScenarioUniqueMinimizer Xset J g D (Finset.univ.erase i) x := by
  let e := MeasurableEquiv.piFinSuccAbove (fun _ : Fin (m + 1) ↦ Ξ) i
  have hmp : MeasurePreserving e (Measure.pi fun _ : Fin (m + 1) ↦ Phat)
      (Phat.prod (Measure.pi fun _ : Fin m ↦ Phat)) :=
    measurePreserving_piFinSuccAbove (fun _ : Fin (m + 1) ↦ Phat) i
  have hmp2 : MeasurePreserving (Prod.snd ∘ e) (Measure.pi fun _ : Fin (m + 1) ↦ Phat)
      (Measure.pi fun _ : Fin m ↦ Phat) :=
    (measurePreserving_snd (μ := Phat) (ν := Measure.pi fun _ : Fin m ↦ Phat)).comp hmp
  filter_upwards [hmp2.quasiMeasurePreserving.ae huniq_m] with D hD
  have hsub : (Prod.snd ∘ e) D = D ∘ i.succAbove := rfl
  rw [hsub] at hD
  simp only [isScenarioUniqueMinimizer_comp_iff, image_univ_succAbove] at hD
  exact hD

private noncomputable def subsetSplitEquiv (Ξ : Type*) [MeasurableSpace Ξ] {m k : ℕ}
    (I : Finset (Fin m)) (hIk : I.card = k) :
    (Fin m → Ξ) ≃ᵐ ((Fin k → Ξ) × (Fin (m - k) → Ξ)) :=
  let e₁ := MeasurableEquiv.piEquivPiSubtypeProd (fun _ : Fin m ↦ Ξ) (fun j ↦ j ∈ I)
  let eI : Fin k ≃ {j : Fin m // j ∈ I} := (I.orderIsoOfFin hIk).toEquiv
  let eL : ({j : Fin m // j ∈ I} → Ξ) ≃ᵐ (Fin k → Ξ) :=
    (MeasurableEquiv.piCongrLeft (fun _ ↦ Ξ) eI).symm
  let hcard_c : Fintype.card {j : Fin m // j ∉ I} = m - k := by
    rw [Fintype.card_subtype_compl, Fintype.card_fin, Fintype.card_coe, hIk]
  let eIc : Fin (m - k) ≃ {j : Fin m // j ∉ I} := (Fintype.equivFinOfCardEq hcard_c).symm
  let eR : ({j : Fin m // j ∉ I} → Ξ) ≃ᵐ (Fin (m - k) → Ξ) :=
    (MeasurableEquiv.piCongrLeft (fun _ ↦ Ξ) eIc).symm
  e₁.trans (eL.prodCongr eR)

private lemma measurePreserving_subsetSplitEquiv {Ξ : Type*} [MeasurableSpace Ξ]
    (Phat : Measure Ξ) [IsProbabilityMeasure Phat] {m k : ℕ} (I : Finset (Fin m))
    (hIk : I.card = k) :
    MeasurePreserving (subsetSplitEquiv Ξ I hIk)
      (Measure.pi fun _ : Fin m ↦ Phat)
      ((Measure.pi fun _ : Fin k ↦ Phat).prod (Measure.pi fun _ : Fin (m - k) ↦ Phat)) := by
  let e₁ := MeasurableEquiv.piEquivPiSubtypeProd (fun _ : Fin m ↦ Ξ) (fun j ↦ j ∈ I)
  let mp₁ := measurePreserving_piEquivPiSubtypeProd (fun _ : Fin m ↦ Phat) (fun j ↦ j ∈ I)
  have mp₁' : MeasurePreserving e₁ (Measure.pi fun _ : Fin m ↦ Phat)
      ((Measure.pi fun _ : {j : Fin m // j ∈ I} ↦ Phat).prod
        (Measure.pi fun _ : {j : Fin m // j ∉ I} ↦ Phat)) := by
    convert mp₁
  let eI : Fin k ≃ {j : Fin m // j ∈ I} := (I.orderIsoOfFin hIk).toEquiv
  have mpL : MeasurePreserving (MeasurableEquiv.piCongrLeft (fun _ ↦ Ξ) eI).symm
      (Measure.pi fun _ : {j : Fin m // j ∈ I} ↦ Phat) (Measure.pi fun _ : Fin k ↦ Phat) :=
    (measurePreserving_piCongrLeft (fun _ : {j : Fin m // j ∈ I} ↦ Phat) eI).symm
  let hcard_c : Fintype.card {j : Fin m // j ∉ I} = m - k := by
    rw [Fintype.card_subtype_compl, Fintype.card_fin, Fintype.card_coe, hIk]
  let eIc : Fin (m - k) ≃ {j : Fin m // j ∉ I} := (Fintype.equivFinOfCardEq hcard_c).symm
  have mpR : MeasurePreserving (MeasurableEquiv.piCongrLeft (fun _ ↦ Ξ) eIc).symm
      (Measure.pi fun _ : {j : Fin m // j ∉ I} ↦ Phat) (Measure.pi fun _ : Fin (m - k) ↦ Phat) :=
    (measurePreserving_piCongrLeft (fun _ : {j : Fin m // j ∉ I} ↦ Phat) eIc).symm
  exact (mpL.prod mpR).comp mp₁'

private lemma subsetSplitEquiv_snd_forall_iff {Ξ : Type*} [MeasurableSpace Ξ] {m k : ℕ}
    (I : Finset (Fin m)) (hIk : I.card = k) (D : Fin m → Ξ) (Q : Ξ → Prop) :
    (∀ q : Fin (m - k), Q ((subsetSplitEquiv Ξ I hIk D).2 q)) ↔ (∀ j ∉ I, Q (D j)) := by
  let hcard_c : Fintype.card {j : Fin m // j ∉ I} = m - k := by
    rw [Fintype.card_subtype_compl, Fintype.card_fin, Fintype.card_coe, hIk]
  let eIc : Fin (m - k) ≃ {j : Fin m // j ∉ I} := (Fintype.equivFinOfCardEq hcard_c).symm
  have happly : ∀ q : Fin (m - k), (subsetSplitEquiv Ξ I hIk D).2 q = D (eIc q).val := fun _ ↦ rfl
  simp only [happly]
  refine ⟨fun h j hj ↦ ?_, fun h q ↦ h (eIc q).val (eIc q).property⟩
  have hq := h (eIc.symm ⟨j, hj⟩)
  rwa [eIc.apply_symm_apply] at hq

private lemma measureReal_subsetSplit_event {X Ξ : Type*} [Nonempty X] [MeasurableSpace X]
    [MeasurableSpace Ξ] (Xset : Set X) (J : X → ℝ) (g : X → Ξ → ℝ) (Phat : Measure Ξ)
    [IsProbabilityMeasure Phat] (hm_joint : Measurable (Function.uncurry g))
    {m k : ℕ} (I : Finset (Fin m)) (hIk : I.card = k)
    (hsol_k : Measurable fun D' : Fin k → Ξ ↦ scenarioSolution Xset J g D' Finset.univ)
    {A : Set (Fin k → Ξ)} (hAm : MeasurableSet A) :
    let eCast : (Fin k → Ξ) ≃ᵐ (Fin I.card → Ξ) :=
      MeasurableEquiv.piCongrLeft (fun _ ↦ Ξ) (finCongr hIk.symm)
    let E_I : Set (Fin m → Ξ) :=
      {D | (eCast.symm (subsample D I)) ∈ A ∧
        ∀ j ∉ I, g (scenarioSolution Xset J g D I) (D j) ≤ 0}
    MeasurableSet E_I ∧
      (Measure.pi fun _ : Fin m ↦ Phat).real E_I =
        ∫ D' in A,
          (1 - violationProb Phat g (scenarioSolution Xset J g D' Finset.univ)) ^ (m - k)
          ∂(Measure.pi fun _ : Fin k ↦ Phat) := by
  intro eCast E_I
  let μk : Measure (Fin k → Ξ) := Measure.pi fun _ : Fin k ↦ Phat
  let μmk : Measure (Fin (m - k) → Ξ) := Measure.pi fun _ : Fin (m - k) ↦ Phat
  let Φ := subsetSplitEquiv Ξ I hIk
  let W : Set ((Fin k → Ξ) × (Fin (m - k) → Ξ)) :=
    {p | p.1 ∈ A ∧ ∀ q : Fin (m - k), g (scenarioSolution Xset J g p.1 Finset.univ) (p.2 q) ≤ 0}
  have hW_meas : MeasurableSet W := by
    have hW_eq : W = (Prod.fst ⁻¹' A) ∩
        ⋂ q : Fin (m - k), {p : (Fin k → Ξ) × (Fin (m - k) → Ξ) |
          g (scenarioSolution Xset J g p.1 Finset.univ) (p.2 q) ≤ 0} := by
      ext p; simp [W]
    rw [hW_eq]
    refine (hAm.preimage measurable_fst).inter (MeasurableSet.iInter fun q ↦ ?_)
    exact measurableSet_le
      (hm_joint.comp
        ((hsol_k.comp measurable_fst).prodMk ((measurable_pi_apply q).comp measurable_snd)))
      measurable_const
  have hcast_eq : ∀ D : Fin m → Ξ, eCast.symm (subsample D I) = (Φ D).1 := fun D ↦ by
    ext j
    have h1 : eCast.symm (subsample D I) j = D (I.orderIsoOfFin rfl (finCongr hIk.symm j)) := rfl
    have h2 : (Φ D).1 j = D (I.orderIsoOfFin hIk j) := rfl
    have hord :
        (I.orderIsoOfFin rfl (finCongr hIk.symm j) : Fin m) = (I.orderIsoOfFin hIk j : Fin m) := by
      subst hIk; rfl
    rw [h1, h2, hord]
  have hsol_eq : ∀ D : Fin m → Ξ,
      scenarioSolution Xset J g D I = scenarioSolution Xset J g (Φ D).1 Finset.univ := fun D ↦ by
    rw [← scenarioSolution_subsample_univ Xset J g D I, ← hcast_eq D]
    have himg : Finset.univ.image (finCongr hIk) = Finset.univ :=
      Finset.image_univ_of_surjective (finCongr hIk).surjective
    have hsub : subsample D I = (eCast.symm (subsample D I)) ∘ (finCongr hIk) := by
      ext q
      change subsample D I q = subsample D I (finCongr hIk.symm (finCongr hIk q))
      simp
    conv_lhs => rw [hsub]
    exact (scenarioSolution_comp_eq Xset J g _ (finCongr hIk) Finset.univ).trans (by rw [himg])
  have hpre : E_I = Φ ⁻¹' W := by
    ext D
    simp only [E_I, mem_preimage, mem_ofPred_eq, W]
    refine and_congr (by rw [hcast_eq D]) ?_
    rw [hsol_eq D]
    exact (subsetSplitEquiv_snd_forall_iff I hIk D
      (fun δ ↦ g (scenarioSolution Xset J g (Φ D).1 Finset.univ) δ ≤ 0)).symm
  have hE_meas : MeasurableSet E_I := hpre ▸ Φ.measurable hW_meas
  refine ⟨hE_meas, ?_⟩
  have hmp := measurePreserving_subsetSplitEquiv Phat I hIk
  rw [hpre, Measure.real, hmp.measure_preimage hW_meas.nullMeasurableSet,
    Measure.prod_apply hW_meas]
  classical
  have hsec : ∀ D' : Fin k → Ξ, μmk (Prod.mk D' ⁻¹' W) =
      if D' ∈ A then ENNReal.ofReal ((1 - violationProb Phat g
        (scenarioSolution Xset J g D' Finset.univ)) ^ (m - k)) else 0 := by
    intro D'
    split_ifs with hDA
    · have hsec_eq : Prod.mk D' ⁻¹' W =
          Set.univ.pi fun _ : Fin (m - k) ↦
            (violationEvent g (scenarioSolution Xset J g D' Finset.univ))ᶜ := by
        ext D2
        simp [W, hDA]
      rw [hsec_eq, Measure.pi_pi, Finset.prod_const, Finset.card_fin]
      have hm_ev := measurableSet_violationEvent_scenarioSolution Xset J g hm_joint D' Finset.univ
      have hcompl : Phat (violationEvent g (scenarioSolution Xset J g D' Finset.univ))ᶜ =
          ENNReal.ofReal
            (1 - violationProb Phat g (scenarioSolution Xset J g D' Finset.univ)) := by
        rw [prob_compl_eq_one_sub hm_ev, violationProb_def,
          ENNReal.ofReal_sub 1 measureReal_nonneg, ENNReal.ofReal_one, ofReal_measureReal]
      rw [hcompl, ENNReal.ofReal_pow (sub_nonneg.mpr (violationProb_le_one Phat g _))]
    · have hsec_empty : Prod.mk D' ⁻¹' W = ∅ := by
        ext D2
        simp [W, hDA]
      rw [hsec_empty, measure_empty]
  have hcongr_sec : ∫⁻ D' : Fin k → Ξ, μmk (Prod.mk D' ⁻¹' W) ∂μk =
      ∫⁻ D' : Fin k → Ξ,
        if D' ∈ A then ENNReal.ofReal ((1 - violationProb Phat g
          (scenarioSolution Xset J g D' Finset.univ)) ^ (m - k)) else 0 ∂μk :=
    lintegral_congr hsec
  rw [hcongr_sec]
  have hinter : ∫⁻ D' : Fin k → Ξ,
      (if D' ∈ A then ENNReal.ofReal ((1 - violationProb Phat g
        (scenarioSolution Xset J g D' Finset.univ)) ^ (m - k)) else 0) ∂μk =
      ∫⁻ D' in A, ENNReal.ofReal ((1 - violationProb Phat g
        (scenarioSolution Xset J g D' Finset.univ)) ^ (m - k)) ∂μk := by
    rw [← lintegral_indicator hAm]
    refine lintegral_congr fun D' ↦ ?_
    rw [Set.indicator_apply]
  rw [hinter]
  have hV_meas : Measurable fun D' : Fin k → Ξ ↦
      (1 - violationProb Phat g (scenarioSolution Xset J g D' Finset.univ)) ^ (m - k) :=
    (measurable_const.sub (measurable_violationProb_scenarioSolution Xset J g Phat hm_joint
      Finset.univ hsol_k)).pow_const (m - k)
  have hnonneg : ∀ D' : Fin k → Ξ,
      0 ≤ (1 - violationProb Phat g (scenarioSolution Xset J g D' Finset.univ)) ^ (m - k) :=
    fun D' ↦ pow_nonneg (sub_nonneg.mpr (violationProb_le_one Phat g _)) _
  have hint : IntegrableOn (fun D' : Fin k → Ξ ↦
      (1 - violationProb Phat g (scenarioSolution Xset J g D' Finset.univ)) ^ (m - k)) A μk := by
    refine IntegrableOn.of_bound (measure_lt_top μk A) hV_meas.aestronglyMeasurable 1 ?_
    filter_upwards [ae_restrict_mem hAm] with D' _
    rw [Real.norm_of_nonneg (hnonneg D')]
    exact pow_le_one₀ (sub_nonneg.mpr (violationProb_le_one Phat g _))
      (sub_le_self 1 (violationProb_nonneg Phat g _))
  rw [← ofReal_integral_eq_lintegral_ofReal hint.integrable (ae_of_all _ hnonneg),
    ENNReal.toReal_ofReal (setIntegral_nonneg hAm fun D' _ ↦ hnonneg D')]

end MeasurabilityAndSplit

/-! ### 2. Finite-sample scenario guarantees and RVD bounds -/

section ScenarioGuarantees

variable {X Ξ : Type*} [AddCommGroup X] [Module ℝ X] [FiniteDimensional ℝ X]
  [MeasurableSpace X] [MeasurableSpace Ξ]

private lemma preimage_piFinSuccAbove_violation {X : Type*} [Nonempty X]
    (Xset : Set X) (J : X → ℝ) (g : X → Ξ → ℝ) {N : ℕ} (i : Fin (N + 1)) :
    (MeasurableEquiv.piFinSuccAbove (fun _ : Fin (N + 1) ↦ Ξ) i) ⁻¹'
      {p : Ξ × (Fin N → Ξ) | 0 < g (scenarioSolution Xset J g p.2 Finset.univ) p.1} =
      {D : Fin (N + 1) → Ξ |
        0 < g (scenarioSolution Xset J g D (Finset.univ.erase i)) (D i)} := by
  ext D
  simp only [mem_preimage, mem_ofPred_eq]
  change 0 < g (scenarioSolution Xset J g (D ∘ i.succAbove) Finset.univ) (D i) ↔ _
  rw [scenarioSolution_comp_eq, image_univ_succAbove]

/-- **Unconditional leave-one-out expected violation bound**: for a convex scenario program on a
finite-dimensional real vector space `X`, if `Phat^N`-a.e. and `Phat^(N+1)`-a.e. samples admit a
unique minimizer, then `expectedViolationProb` under `Phat^N` is at most
`Module.finrank ℝ X / (N + 1)`. -/
theorem expectedViolationProb_scenario_le_div {Xset : Set X} (hX : Convex ℝ Xset) {J : X → ℝ}
    (hJ : ConvexOn ℝ Xset J) {g : X → Ξ → ℝ} (hg : ∀ δ, ConvexOn ℝ Xset (fun x ↦ g x δ))
    (Phat : Measure Ξ) [IsProbabilityMeasure Phat] (N : ℕ)
    (huniq_N : ∀ᵐ D ∂(Measure.pi fun _ : Fin N ↦ Phat),
      ∃ x, IsScenarioUniqueMinimizer Xset J g D Finset.univ x)
    (huniq_N1 : ∀ᵐ D ∂(Measure.pi fun _ : Fin (N + 1) ↦ Phat),
      ∃ x, IsScenarioUniqueMinimizer Xset J g D Finset.univ x)
    (hm_joint : Measurable (Function.uncurry g))
    (hsol_N : Measurable fun D : Fin N → Ξ ↦ scenarioSolution Xset J g D Finset.univ) :
    ∫ D, violationProb Phat g (scenarioSolution Xset J g D Finset.univ)
        ∂(Measure.pi fun _ : Fin N ↦ Phat) ≤
      (Module.finrank ℝ X : ℝ) / ((N : ℝ) + 1) := by
  let μN : Measure (Fin N → Ξ) := Measure.pi fun _ : Fin N ↦ Phat
  let μN1 : Measure (Fin (N + 1) → Ξ) := Measure.pi fun _ : Fin (N + 1) ↦ Phat
  let V : (Fin N → Ξ) → ℝ := fun D' ↦
    violationProb Phat g (scenarioSolution Xset J g D' Finset.univ)
  have hV_meas : Measurable V :=
    measurable_violationProb_scenarioSolution Xset J g Phat hm_joint Finset.univ hsol_N
  let E_joint : Set (Ξ × (Fin N → Ξ)) :=
    {p | 0 < g (scenarioSolution Xset J g p.2 Finset.univ) p.1}
  have hEj_meas : MeasurableSet E_joint :=
    measurableSet_lt measurable_const
      (hm_joint.comp ((hsol_N.comp measurable_snd).prodMk measurable_fst))
  have hEV_eq : ∫ D', V D' ∂μN = (Phat.prod μN).real E_joint := by
    have hprod_swap : (Phat.prod μN).real E_joint =
        (μN.prod Phat).real (Prod.swap ⁻¹' E_joint) := by
      rw [Measure.real, Measure.real, ← Measure.prod_swap,
        Measure.map_apply measurable_swap hEj_meas]
    have hswap_meas : MeasurableSet (Prod.swap ⁻¹' E_joint) := measurable_swap hEj_meas
    rw [hprod_swap, Measure.real, Measure.prod_apply hswap_meas]
    have hsec2 : ∀ D' : Fin N → Ξ,
        Prod.mk D' ⁻¹' (Prod.swap ⁻¹' E_joint) =
          violationEvent g (scenarioSolution Xset J g D' Finset.univ) := fun D' ↦ by
      ext δ; simp [E_joint, mem_violationEvent_iff]
    have hm_sec : Measurable fun D' : Fin N → Ξ ↦ Phat (Prod.mk D' ⁻¹' (Prod.swap ⁻¹' E_joint)) :=
      measurable_measure_prodMk_left_finite hswap_meas
    have hV_fn : V = fun D' ↦ (Phat (Prod.mk D' ⁻¹' (Prod.swap ⁻¹' E_joint))).toReal := by
      ext D'
      rw [hsec2 D']
      change violationProb Phat g (scenarioSolution Xset J g D' Finset.univ) = _
      rw [violationProb_def, Measure.real]
    rw [hV_fn]
    exact integral_toReal hm_sec.aemeasurable (ae_of_all _ fun _ ↦ measure_lt_top Phat _)
  let Ev : Fin (N + 1) → Set (Fin (N + 1) → Ξ) := fun i ↦
    {D | 0 < g (scenarioSolution Xset J g D (Finset.univ.erase i)) (D i)}
  have hEv_meas : ∀ i : Fin (N + 1), MeasurableSet (Ev i) := fun i ↦ by
    have hpre := preimage_piFinSuccAbove_violation Xset J g i
    change MeasurableSet {D : Fin (N + 1) → Ξ |
      0 < g (scenarioSolution Xset J g D (Finset.univ.erase i)) (D i)}
    rw [← hpre]
    exact (MeasurableEquiv.piFinSuccAbove (fun _ : Fin (N + 1) ↦ Ξ) i).measurable hEj_meas
  have hEv_prob : ∀ i : Fin (N + 1), μN1.real (Ev i) = ∫ D', V D' ∂μN := fun i ↦ by
    have hpre := preimage_piFinSuccAbove_violation Xset J g i
    have hmp := measurePreserving_piFinSuccAbove (fun _ : Fin (N + 1) ↦ Phat) i
    change μN1.real {D : Fin (N + 1) → Ξ |
      0 < g (scenarioSolution Xset J g D (Finset.univ.erase i)) (D i)} = _
    rw [hEV_eq, ← hpre, Measure.real, Measure.real,
      hmp.measure_preimage hEj_meas.nullMeasurableSet]
  have hsum_eq : ((N : ℝ) + 1) * ∫ D', V D' ∂μN =
      ∫ D, ∑ i : Fin (N + 1), (Ev i).indicator (fun _ ↦ (1 : ℝ)) D ∂μN1 := by
    have h1 : ((N : ℝ) + 1) * ∫ D', V D' ∂μN = ∑ i : Fin (N + 1), μN1.real (Ev i) := by
      rw [Finset.sum_congr rfl fun i _ ↦ hEv_prob i, Finset.sum_const, Finset.card_fin,
        nsmul_eq_mul, Nat.cast_add, Nat.cast_one]
    have hint_ev : ∀ i : Fin (N + 1),
        Integrable ((Ev i).indicator (fun _ ↦ (1 : ℝ))) μN1 := fun i ↦
      (integrable_const (1 : ℝ)).indicator (hEv_meas i)
    have h2 : ∑ i : Fin (N + 1), μN1.real (Ev i) =
        ∑ i : Fin (N + 1), ∫ D, (Ev i).indicator (fun _ ↦ (1 : ℝ)) D ∂μN1 :=
      Finset.sum_congr rfl fun i _ ↦ by
        rw [show (fun _ : Fin (N + 1) → Ξ ↦ (1 : ℝ)) = (1 : (Fin (N + 1) → Ξ) → ℝ) from rfl,
          integral_indicator_one (hEv_meas i)]
    rw [h1, h2, ← integral_finsetSum _ fun i _ ↦ hint_ev i]
  have hae_good : ∀ᵐ D ∂μN1,
      (∃ x, IsScenarioUniqueMinimizer Xset J g D Finset.univ x) ∧
        ∀ i : Fin (N + 1), ∃ x, IsScenarioUniqueMinimizer Xset J g D (Finset.univ.erase i) x := by
    refine huniq_N1.and ?_
    rw [ae_all_iff]
    exact fun i ↦ ae_unique_erase_of_ae_unique_succ Xset J g Phat huniq_N i
  have hae_le : ∀ᵐ D ∂μN1,
      (∑ i : Fin (N + 1), (Ev i).indicator (fun _ ↦ (1 : ℝ)) D) ≤ (Module.finrank ℝ X : ℝ) := by
    filter_upwards [hae_good] with D ⟨huniv, herase⟩
    have hsub : Finset.univ.filter (fun i : Fin (N + 1) ↦ D ∈ Ev i) ⊆
        supportConstraints Xset J g D := by
      intro i hi
      rw [Finset.mem_filter] at hi
      rw [mem_supportConstraints_iff]
      intro hmin
      have heq : scenarioSolution Xset J g D (Finset.univ.erase i) =
          scenarioSolution Xset J g D Finset.univ :=
        (scenarioSolution_spec (herase i)).eq_of_isScenarioUniqueMinimizer hmin
      have hfeas := (scenarioSolution_spec huniv).1.2 i (Finset.mem_univ i)
      have hpos : 0 < g (scenarioSolution Xset J g D (Finset.univ.erase i)) (D i) := hi.2
      rw [heq] at hpos
      exact hpos.not_ge hfeas
    have hsum_card : ∑ i : Fin (N + 1), (Ev i).indicator (fun _ ↦ (1 : ℝ)) D =
        ((Finset.univ.filter (fun i : Fin (N + 1) ↦ D ∈ Ev i)).card : ℝ) := by
      rw [Finset.card_eq_sum_ones, Nat.cast_sum, Finset.sum_filter]
      refine Finset.sum_congr rfl fun i _ ↦ ?_
      by_cases hi : D ∈ Ev i <;> simp [hi]
    rw [hsum_card]
    exact Nat.cast_le.mpr
      ((Finset.card_le_card hsub).trans (card_supportConstraints_le_finrank hX hJ hg huniv herase))
  have hint_sum : Integrable (fun D ↦ ∑ i : Fin (N + 1), (Ev i).indicator (fun _ ↦ (1 : ℝ)) D)
      μN1 :=
    integrable_finsetSum _ fun i _ ↦ (integrable_const (1 : ℝ)).indicator (hEv_meas i)
  have hbound : ((N : ℝ) + 1) * ∫ D', V D' ∂μN ≤ (Module.finrank ℝ X : ℝ) := by
    calc
      ((N : ℝ) + 1) * ∫ D', V D' ∂μN =
          ∫ D, ∑ i : Fin (N + 1), (Ev i).indicator (fun _ ↦ (1 : ℝ)) D ∂μN1 := hsum_eq
      _ ≤ ∫ _, (Module.finrank ℝ X : ℝ) ∂μN1 :=
          integral_mono_ae hint_sum (integrable_const _) hae_le
      _ = (Module.finrank ℝ X : ℝ) := by simp [μN1]
  have hpos : (0 : ℝ) < (N : ℝ) + 1 := by positivity
  exact (le_div_iff₀ hpos).mpr (by linarith)

end ScenarioGuarantees

section ScenarioTailGeneral

variable {X Ξ : Type*} [Nonempty X] [MeasurableSpace X] [MeasurableSpace Ξ]

/-- **Campi–Garatti finite-sample tail probability bound (general support bound `d`)**:
for any convex scenario problem where `supportConstraints` has cardinality at most `d`,
unique minimizers exist almost surely for `m ≥ d`, non-degeneracy holds at `d`, and the
solution maps and active-support events are measurable,
`Phat^N {D | ε < violationProb Phat g (scenarioSolution Xset J g D Finset.univ)} ≤`
`scenarioTailBound N d ε` for every `N : ℕ` and `ε ∈ [0, 1]`. -/
theorem prob_violationProb_gt_le_scenarioTailBound_of_card_le {Xset : Set X} {J : X → ℝ}
    {g : X → Ξ → ℝ} (Phat : Measure Ξ) [IsProbabilityMeasure Phat] (N d : ℕ)
    (huniq : ∀ m ≥ d, ∀ᵐ D ∂(Measure.pi fun _ : Fin m ↦ Phat),
      ∃ x, IsScenarioUniqueMinimizer Xset J g D Finset.univ x)
    (hcard : ∀ m ≥ d, ∀ᵐ D ∂(Measure.pi fun _ : Fin m ↦ Phat),
      (supportConstraints Xset J g D).card ≤ d)
    (hnd : IsScenarioNonDegenerate Xset J g Phat d)
    (hm_joint : Measurable (Function.uncurry g))
    (hsol : ∀ k, k ≤ d ∨ k = N →
      Measurable fun D' : Fin k → Ξ ↦ scenarioSolution Xset J g D' Finset.univ)
    (hSk_meas : ∀ k : Fin (d + 1),
      MeasurableSet {D' : Fin k.val → Ξ |
        (∃ x, IsScenarioUniqueMinimizer Xset J g D' Finset.univ x) ∧
          supportConstraints Xset J g D' = Finset.univ})
    {ε : ℝ} (hε : ε ∈ Set.Icc (0 : ℝ) 1) :
    (Measure.pi fun _ : Fin N ↦ Phat).real
        {D : Fin N → Ξ | ε < violationProb Phat g (scenarioSolution Xset J g D Finset.univ)} ≤
      scenarioTailBound N d ε := by
  by_cases hdN : d ≤ N
  · let V_k : (k : ℕ) → (Fin k → Ξ) → ℝ := fun _ D' ↦
      violationProb Phat g (scenarioSolution Xset J g D' Finset.univ)
    let S_k : ∀ k : Fin (d + 1), Set (Fin k.val → Ξ) := fun k ↦
      {D' | (∃ x, IsScenarioUniqueMinimizer Xset J g D' Finset.univ x) ∧
        supportConstraints Xset J g D' = Finset.univ}
    let μ : Fin (d + 1) → Measure ℝ := fun k ↦
      Measure.map (V_k k.val) ((Measure.pi fun _ : Fin k.val ↦ Phat).restrict (S_k k))
    have hV_k_meas : ∀ k : Fin (d + 1), Measurable (V_k k.val) := fun k ↦
      measurable_violationProb_scenarioSolution Xset J g Phat hm_joint Finset.univ
        (hsol k.val (Or.inl (Nat.lt_succ_iff.mp k.isLt)))
    have hfin : ∀ k : Fin (d + 1), IsFiniteMeasure (μ k) := fun k ↦ by
      dsimp only [μ]
      infer_instance
    have hcast_equiv : ∀ {k₁ k₂ : ℕ} (hk : k₁ = k₂) (D' : Fin k₂ → Ξ),
        let f : Fin k₁ ≃ Fin k₂ := finCongr hk
        ((∃ x, IsScenarioUniqueMinimizer Xset J g (D' ∘ f) Finset.univ x) ∧
          supportConstraints Xset J g (D' ∘ f) = Finset.univ ↔
          (∃ x, IsScenarioUniqueMinimizer Xset J g D' Finset.univ x) ∧
            supportConstraints Xset J g D' = Finset.univ) ∧
        V_k k₁ (D' ∘ f) = V_k k₂ D' := by
      intro k₁ k₂ hk D' f
      have himg_u : Finset.univ.image f = Finset.univ :=
        Finset.image_univ_of_surjective f.surjective
      have hsol_eq : scenarioSolution Xset J g (D' ∘ f) Finset.univ =
          scenarioSolution Xset J g D' Finset.univ :=
        (scenarioSolution_comp_eq Xset J g D' f Finset.univ).trans (by rw [himg_u])
      have huniq_eq : (∃ x, IsScenarioUniqueMinimizer Xset J g (D' ∘ f) Finset.univ x) ↔
          (∃ x, IsScenarioUniqueMinimizer Xset J g D' Finset.univ x) := by
        simp only [isScenarioUniqueMinimizer_comp_iff, himg_u]
      have hsupp_eq : supportConstraints Xset J g (D' ∘ f) = Finset.univ ↔
          supportConstraints Xset J g D' = Finset.univ := by
        rw [Finset.eq_univ_iff_forall, Finset.eq_univ_iff_forall]
        have himg_er : ∀ j : Fin k₁, (Finset.univ.erase j).image f = Finset.univ.erase (f j) := by
          intro j
          ext q
          simp only [Finset.mem_image, Finset.mem_erase, Finset.mem_univ, and_true]
          constructor
          · rintro ⟨a, haj, rfl⟩
            exact f.injective.ne haj
          · intro hq
            exact ⟨f.symm q, fun h ↦ hq ((f.apply_symm_apply q).symm.trans (congrArg f h)),
              f.apply_symm_apply q⟩
        constructor
        · intro h q
          have hj := h (f.symm q)
          rw [mem_supportConstraints_iff, hsol_eq, isScenarioUniqueMinimizer_comp_iff,
            himg_er (f.symm q), f.apply_symm_apply] at hj
          exact mem_supportConstraints_iff.mpr hj
        · intro h j
          have hfj := h (f j)
          rw [mem_supportConstraints_iff] at hfj
          rw [mem_supportConstraints_iff, hsol_eq, isScenarioUniqueMinimizer_comp_iff, himg_er j]
          exact hfj
      refine ⟨and_congr huniq_eq hsupp_eq, ?_⟩
      simp only [V_k, hsol_eq]
    have hGood_ae : ∀ {m : ℕ} (hm : d ≤ m),
        ∀ᵐ D ∂(Measure.pi fun _ : Fin m ↦ Phat),
          (∃ x, IsScenarioUniqueMinimizer Xset J g D Finset.univ x) ∧
          (supportConstraints Xset J g D).card ≤ d ∧
          IsScenarioUniqueMinimizer Xset J g D (supportConstraints Xset J g D)
            (scenarioSolution Xset J g D Finset.univ) :=
      fun {m} hm ↦ (huniq m hm).and ((hcard m hm).and (hnd m hm))
    have hsplit_sum : ∀ {m : ℕ} (hm : d ≤ m) {B : Set ℝ} (hBm : MeasurableSet B),
        let E_I : Finset (Fin m) → Set (Fin m → Ξ) := fun I ↦
          {D | ((∃ x, IsScenarioUniqueMinimizer Xset J g (subsample D I) Finset.univ x) ∧
              supportConstraints Xset J g (subsample D I) = Finset.univ) ∧
            (∀ j ∉ I, g (scenarioSolution Xset J g D I) (D j) ≤ 0) ∧
            V_k I.card (subsample D I) ∈ B}
        (∀ I : Finset (Fin m), I.card ≤ d → MeasurableSet (E_I I)) ∧
        (∑ k : Fin (d + 1), (m.choose k.val : ℝ) *
          ∫ u in B, (1 - u) ^ (m - k.val) ∂(μ k)) =
        (Measure.pi fun _ : Fin m ↦ Phat).real
          (⋃ I ∈ Finset.univ.filter (fun I : Finset (Fin m) ↦ I.card ≤ d), E_I I) := by
      intro m hm B hBm E_I
      have hterm : ∀ (k : Fin (d + 1)) (I : Finset (Fin m)) (hIk : I.card = k.val),
          MeasurableSet (E_I I) ∧
          (Measure.pi fun _ : Fin m ↦ Phat).real (E_I I) =
            ∫ u in B, (1 - u) ^ (m - k.val) ∂(μ k) := by
        intro k I hIk
        let A_k : Set (Fin k.val → Ξ) := S_k k ∩ (V_k k.val) ⁻¹' B
        have hAm : MeasurableSet A_k := (hSk_meas k).inter (hBm.preimage (hV_k_meas k))
        obtain ⟨hEm, hprob⟩ := measureReal_subsetSplit_event Xset J g Phat hm_joint I hIk
          (hsol k.val (Or.inl (Nat.lt_succ_iff.mp k.isLt))) hAm
        let eCast : (Fin k.val → Ξ) ≃ᵐ (Fin I.card → Ξ) :=
          MeasurableEquiv.piCongrLeft (fun _ ↦ Ξ) (finCongr hIk.symm)
        have hset_eq : E_I I =
            {D : Fin m → Ξ | (eCast.symm (subsample D I)) ∈ A_k ∧
              ∀ j ∉ I, g (scenarioSolution Xset J g D I) (D j) ≤ 0} := by
          ext D
          have hsub : subsample D I = (eCast.symm (subsample D I)) ∘ finCongr hIk := by
            ext q
            change subsample D I q = subsample D I (finCongr hIk.symm (finCongr hIk q))
            simp
          obtain ⟨h1, h2⟩ := hcast_equiv hIk (eCast.symm (subsample D I))
          rw [← hsub] at h1 h2
          simp only [E_I, mem_ofPred_eq, A_k, mem_inter_iff, mem_preimage, S_k]
          rw [h1, h2]
          tauto
        rw [hset_eq]
        refine ⟨hEm, hprob.trans ?_⟩
        have hmap_eq : ∫ u in B, (1 - u) ^ (m - k.val) ∂(μ k) =
            ∫ D' in (V_k k.val) ⁻¹' B, (1 - V_k k.val D') ^ (m - k.val)
              ∂((Measure.pi fun _ : Fin k.val ↦ Phat).restrict (S_k k)) := by
          refine setIntegral_map hBm ?_ (hV_k_meas k).aemeasurable
          exact ((continuous_const.sub continuous_id).pow (m - k.val)).aestronglyMeasurable
        rw [hmap_eq, Measure.restrict_restrict (hBm.preimage (hV_k_meas k)), inter_comm]
      have hE_meas : ∀ I : Finset (Fin m), I.card ≤ d → MeasurableSet (E_I I) := fun I hI ↦
        (hterm ⟨I.card, Nat.lt_succ_of_le hI⟩ I rfl).1
      refine ⟨hE_meas, ?_⟩
      have hGood_I : ∀ D : Fin m → Ξ,
          (∃ x, IsScenarioUniqueMinimizer Xset J g D Finset.univ x) →
          IsScenarioUniqueMinimizer Xset J g D (supportConstraints Xset J g D)
            (scenarioSolution Xset J g D Finset.univ) →
          ∀ I : Finset (Fin m), D ∈ E_I I → supportConstraints Xset J g D = I := by
        intro D huniv hndD I hDE
        have hI : ∃ x, IsScenarioUniqueMinimizer Xset J g D I x := by
          obtain ⟨x, hx⟩ := hDE.1.1
          simp only [isScenarioUniqueMinimizer_iff, scenarioFeasibleSet_subsample_univ] at hx
          exact ⟨x, hx⟩
        exact (supportConstraints_eq_iff_of_nonDegenerate huniv hI hndD).mpr ⟨hDE.1.2, hDE.2.1⟩
      have haedisj : Set.Pairwise ↑(Finset.univ.filter (fun I : Finset (Fin m) ↦ I.card ≤ d))
          (Function.onFun (AEDisjoint (Measure.pi fun _ : Fin m ↦ Phat)) E_I) := by
        intro I _ I' _ hne
        change (Measure.pi fun _ : Fin m ↦ Phat) (E_I I ∩ E_I I') = 0
        refine measure_mono_null (fun D ⟨hDI, hDI'⟩ ↦ ?_) (ae_iff.mp (hGood_ae hm))
        rintro ⟨huniv, _, hndD⟩
        exact hne ((hGood_I D huniv hndD I hDI).symm.trans (hGood_I D huniv hndD I' hDI'))
      have hbi : (Measure.pi fun _ : Fin m ↦ Phat).real
          (⋃ I ∈ Finset.univ.filter (fun I : Finset (Fin m) ↦ I.card ≤ d), E_I I) =
          ∑ I ∈ Finset.univ.filter (fun I : Finset (Fin m) ↦ I.card ≤ d),
            (Measure.pi fun _ : Fin m ↦ Phat).real (E_I I) :=
        measureReal_biUnion_finset₀ haedisj
          (fun I hI ↦ (hE_meas I (Finset.mem_filter.mp hI).2).nullMeasurableSet)
          (fun I _ ↦ measure_ne_top _ _)
      rw [hbi]
      have hpow_disj : Set.PairwiseDisjoint ↑(Finset.univ : Finset (Fin (d + 1)))
          (fun k : Fin (d + 1) ↦ (Finset.univ : Finset (Fin m)).powersetCard k.val) := by
        intro k₁ _ k₂ _ hne
        dsimp only [Function.onFun]
        rw [Finset.disjoint_left]
        intro I hI₁ hI₂
        rw [Finset.mem_powersetCard] at hI₁ hI₂
        exact hne (Fin.ext (hI₁.2.symm.trans hI₂.2))
      have hpow_eq : Finset.univ.filter (fun I : Finset (Fin m) ↦ I.card ≤ d) =
          Finset.univ.biUnion
            (fun k : Fin (d + 1) ↦ (Finset.univ : Finset (Fin m)).powersetCard k.val) := by
        ext I
        simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_biUnion,
          Finset.mem_powersetCard]
        exact ⟨fun h ↦ ⟨⟨I.card, Nat.lt_succ_of_le h⟩, ⟨Finset.subset_univ _, rfl⟩⟩,
          fun ⟨k, _, hk⟩ ↦ hk ▸ Nat.lt_succ_iff.mp k.isLt⟩
      rw [hpow_eq, Finset.sum_biUnion hpow_disj]
      refine Finset.sum_congr rfl fun k _ ↦ ?_
      have hcongr : ∑ I ∈ (Finset.univ : Finset (Fin m)).powersetCard k.val,
          (Measure.pi fun _ : Fin m ↦ Phat).real (E_I I) =
          ∑ _I ∈ (Finset.univ : Finset (Fin m)).powersetCard k.val,
            ∫ u in B, (1 - u) ^ (m - k.val) ∂(μ k) := by
        refine Finset.sum_congr rfl fun I hI ↦ ?_
        exact (hterm k I (Finset.mem_powersetCard.mp hI).2).2
      rw [hcongr, Finset.sum_const, Finset.card_powersetCard, Finset.card_fin, nsmul_eq_mul]
    have hmom : ∀ m ≥ d,
        (∑ k : Fin (d + 1), (m.choose k.val : ℝ) *
          ∫ u in Set.Icc (0 : ℝ) 1, (1 - u) ^ (m - k.val) ∂(μ k)) = 1 := by
      intro m hm
      obtain ⟨hE_meas, hsum⟩ := hsplit_sum hm measurableSet_Icc
      rw [hsum]
      let U : Set (Fin m → Ξ) :=
        ⋃ I ∈ Finset.univ.filter (fun I : Finset (Fin m) ↦ I.card ≤ d),
          {D | ((∃ x, IsScenarioUniqueMinimizer Xset J g (subsample D I) Finset.univ x) ∧
              supportConstraints Xset J g (subsample D I) = Finset.univ) ∧
            (∀ j ∉ I, g (scenarioSolution Xset J g D I) (D j) ≤ 0) ∧
            V_k I.card (subsample D I) ∈ Set.Icc (0 : ℝ) 1}
      have hUm : MeasurableSet U :=
        Finset.measurableSet_biUnion _ fun I hI ↦ hE_meas I (Finset.mem_filter.mp hI).2
      have hU_ae : ∀ᵐ D ∂(Measure.pi fun _ : Fin m ↦ Phat), D ∈ U := by
        filter_upwards [hGood_ae hm] with D ⟨huniv, hcardD, hndD⟩
        let I := supportConstraints Xset J g D
        have hI_card : I.card ≤ d := hcardD
        have hI_ex : ∃ x, IsScenarioUniqueMinimizer Xset J g D I x :=
          ⟨scenarioSolution Xset J g D Finset.univ, hndD⟩
        have hfact := (supportConstraints_eq_iff_of_nonDegenerate huniv hI_ex hndD).mp rfl
        have hsub_ex : ∃ x, IsScenarioUniqueMinimizer Xset J g (subsample D I) Finset.univ x := by
          obtain ⟨x, hx⟩ := hI_ex
          refine ⟨x, ?_⟩
          simp only [isScenarioUniqueMinimizer_iff, scenarioFeasibleSet_subsample_univ]
          exact hx
        refine mem_iUnion₂.mpr ⟨I, Finset.mem_filter.mpr ⟨Finset.mem_univ _, hI_card⟩,
          ⟨⟨hsub_ex, hfact.1⟩, hfact.2,
            violationProb_nonneg Phat g _, violationProb_le_one Phat g _⟩⟩
      have hU_eq1 : (Measure.pi fun _ : Fin m ↦ Phat) U = 1 := by
        have hc0 : (Measure.pi fun _ : Fin m ↦ Phat) Uᶜ = 0 := ae_iff.mp hU_ae
        have hadd := measure_add_measure_compl (μ := Measure.pi fun _ : Fin m ↦ Phat) hUm
        rw [hc0, add_zero, measure_univ] at hadd
        exact hadd
      change (Measure.pi fun _ : Fin m ↦ Phat).real U = 1
      rw [Measure.real, hU_eq1, ENNReal.toReal_one]
    have htail := scenario_measure_tail_bound hdN hfin hmom hε
    obtain ⟨hE_meas, hsum_N⟩ := hsplit_sum hdN measurableSet_Icc
    rw [hsum_N] at htail
    let U_ε : Set (Fin N → Ξ) :=
      ⋃ I ∈ Finset.univ.filter (fun I : Finset (Fin N) ↦ I.card ≤ d),
        {D | ((∃ x, IsScenarioUniqueMinimizer Xset J g (subsample D I) Finset.univ x) ∧
            supportConstraints Xset J g (subsample D I) = Finset.univ) ∧
          (∀ j ∉ I, g (scenarioSolution Xset J g D I) (D j) ≤ 0) ∧
          V_k I.card (subsample D I) ∈ Set.Icc (0 : ℝ) ε}
    let B_ε : Set (Fin N → Ξ) := {D : Fin N → Ξ | V_k N D ≤ ε}
    have hVN_meas : Measurable (V_k N) :=
      measurable_violationProb_scenarioSolution Xset J g Phat hm_joint Finset.univ
        (hsol N (Or.inr rfl))
    have hBm : MeasurableSet B_ε := measurableSet_le hVN_meas measurable_const
    have hsub_ae : ∀ᵐ D ∂(Measure.pi fun _ : Fin N ↦ Phat), D ∈ U_ε → D ∈ B_ε := by
      filter_upwards [hGood_ae hdN] with D ⟨huniv, _, hndD⟩ hDU
      rcases mem_iUnion₂.mp hDU with ⟨I, _, ⟨hsub_ex, hsupp_sub⟩, hrem, hVmem⟩
      have hI_ex : ∃ x, IsScenarioUniqueMinimizer Xset J g D I x := by
        obtain ⟨x, hx⟩ := hsub_ex
        simp only [isScenarioUniqueMinimizer_iff, scenarioFeasibleSet_subsample_univ] at hx
        exact ⟨x, hx⟩
      have hI_eq : supportConstraints Xset J g D = I :=
        (supportConstraints_eq_iff_of_nonDegenerate huniv hI_ex hndD).mpr ⟨hsupp_sub, hrem⟩
      have hsol_eq : scenarioSolution Xset J g D Finset.univ =
          scenarioSolution Xset J g (subsample D I) Finset.univ := by
        rw [scenarioSolution_subsample_univ]
        exact ((scenarioSolution_spec hI_ex).eq_of_isScenarioUniqueMinimizer
          (hI_eq ▸ hndD)).symm
      change V_k N D ≤ ε
      simp only [V_k, hsol_eq]
      exact (mem_Icc.mp hVmem).2
    have hU_le_B : (Measure.pi fun _ : Fin N ↦ Phat).real U_ε ≤
        (Measure.pi fun _ : Fin N ↦ Phat).real B_ε :=
      ENNReal.toReal_mono (measure_ne_top _ _) (measure_mono_ae hsub_ae)
    have hcompl_eq : {D : Fin N → Ξ | ε < V_k N D} = B_εᶜ := by
      ext D
      simp [B_ε, not_le]
    have hB_add : (Measure.pi fun _ : Fin N ↦ Phat).real B_ε +
        (Measure.pi fun _ : Fin N ↦ Phat).real B_εᶜ = 1 := by
      have hadd := measure_add_measure_compl (μ := Measure.pi fun _ : Fin N ↦ Phat) hBm
      rw [measure_univ] at hadd
      have htoReal := congrArg ENNReal.toReal hadd
      rw [ENNReal.toReal_add (measure_ne_top _ _) (measure_ne_top _ _), ENNReal.toReal_one]
        at htoReal
      exact htoReal
    have htail' : 1 - scenarioTailBound N d ε ≤ (Measure.pi fun _ : Fin N ↦ Phat).real B_ε :=
      htail.trans hU_le_B
    rw [hcompl_eq]
    linarith
  · push Not at hdN
    rw [scenarioTailBound_eq_one_of_lt hdN]
    exact (measureReal_mono (subset_univ _) (measure_ne_top _ _)).trans_eq probReal_univ

end ScenarioTailGeneral

section ScenarioGuarantees

variable {X Ξ : Type*} [AddCommGroup X] [Module ℝ X] [FiniteDimensional ℝ X]
  [MeasurableSpace X] [MeasurableSpace Ξ]

/-- **Campi–Garatti finite-sample tail probability bound** at `d = Module.finrank ℝ X`:
for a convex scenario problem on a finite-dimensional real vector space `X`, if `Phat^m`-a.e.
samples admit unique minimizers for `m ≥ Module.finrank ℝ X`, Campi–Garatti non-degeneracy holds,
and solution maps and active-support events are measurable, then the nominal violation tail
probability is bounded by `scenarioTailBound N (Module.finrank ℝ X) ε` for every `N : ℕ` and
`ε ∈ [0, 1]`. -/
theorem prob_violationProb_gt_le_scenarioTailBound {Xset : Set X} (hX : Convex ℝ Xset)
    {J : X → ℝ} (hJ : ConvexOn ℝ Xset J) {g : X → Ξ → ℝ}
    (hg : ∀ δ, ConvexOn ℝ Xset (fun x ↦ g x δ))
    (Phat : Measure Ξ) [IsProbabilityMeasure Phat] (N : ℕ)
    (huniq : ∀ m ≥ Module.finrank ℝ X, ∀ᵐ D ∂(Measure.pi fun _ : Fin m ↦ Phat),
      ∃ x, IsScenarioUniqueMinimizer Xset J g D Finset.univ x)
    (hnd : IsScenarioNonDegenerate Xset J g Phat (Module.finrank ℝ X))
    (hm_joint : Measurable (Function.uncurry g))
    (hsol : ∀ k, k ≤ Module.finrank ℝ X ∨ k = N →
      Measurable fun D' : Fin k → Ξ ↦ scenarioSolution Xset J g D' Finset.univ)
    (hSk_meas : ∀ k : Fin (Module.finrank ℝ X + 1),
      MeasurableSet {D' : Fin k.val → Ξ |
        (∃ x, IsScenarioUniqueMinimizer Xset J g D' Finset.univ x) ∧
          supportConstraints Xset J g D' = Finset.univ})
    {ε : ℝ} (hε : ε ∈ Set.Icc (0 : ℝ) 1) :
    (Measure.pi fun _ : Fin N ↦ Phat).real
        {D : Fin N → Ξ | ε < violationProb Phat g (scenarioSolution Xset J g D Finset.univ)} ≤
      scenarioTailBound N (Module.finrank ℝ X) ε := by
  have hcard : ∀ m ≥ Module.finrank ℝ X, ∀ᵐ D ∂(Measure.pi fun _ : Fin m ↦ Phat),
      (supportConstraints Xset J g D).card ≤ Module.finrank ℝ X := by
    intro m hm
    rcases eq_or_lt_of_le hm with rfl | hm_lt
    · exact ae_of_all _ fun D ↦ (Finset.card_le_univ _).trans_eq (Fintype.card_fin _)
    · obtain ⟨m', hm'⟩ := Nat.exists_eq_succ_of_ne_zero (by omega : m ≠ 0)
      subst hm'
      have hm'_ge : Module.finrank ℝ X ≤ m' := Nat.lt_succ_iff.mp hm_lt
      have herase_ae : ∀ᵐ D ∂(Measure.pi fun _ : Fin (m' + 1) ↦ Phat),
          ∀ i : Fin (m' + 1),
            ∃ x, IsScenarioUniqueMinimizer Xset J g D (Finset.univ.erase i) x := by
        rw [ae_all_iff]
        exact fun i ↦ ae_unique_erase_of_ae_unique_succ Xset J g Phat (huniq m' hm'_ge) i
      filter_upwards [huniq (m' + 1) hm, herase_ae] with D huniv herase
      exact card_supportConstraints_le_finrank hX hJ hg huniv herase
  exact prob_violationProb_gt_le_scenarioTailBound_of_card_le Phat N (Module.finrank ℝ X)
    huniq hcard hnd hm_joint hsol hSk_meas hε

/-- **Two-level distributionally robust scenario RVD guarantee**: under the hypotheses of
`prob_violationProb_gt_le_scenarioTailBound`, for every `P ∈ rvdAmbiguityBall Phat M` (`1 ≤ M`)
and `ε ∈ [0, 1]`, the probability under `Phat^N` that `violationProb P` exceeds `ε` is at most
`scenarioTailBound N (Module.finrank ℝ X) (ε / M)`. -/
theorem prob_violationProb_gt_le_scenarioTailBound_rvd {Xset : Set X} (hX : Convex ℝ Xset)
    {J : X → ℝ} (hJ : ConvexOn ℝ Xset J) {g : X → Ξ → ℝ}
    (hg : ∀ δ, ConvexOn ℝ Xset (fun x ↦ g x δ))
    (Phat : Measure Ξ) [IsProbabilityMeasure Phat] (N : ℕ) {M : ℝ} (hM : 1 ≤ M)
    (huniq : ∀ m ≥ Module.finrank ℝ X, ∀ᵐ D ∂(Measure.pi fun _ : Fin m ↦ Phat),
      ∃ x, IsScenarioUniqueMinimizer Xset J g D Finset.univ x)
    (hnd : IsScenarioNonDegenerate Xset J g Phat (Module.finrank ℝ X))
    (hm_joint : Measurable (Function.uncurry g))
    (hsol : ∀ k, k ≤ Module.finrank ℝ X ∨ k = N →
      Measurable fun D' : Fin k → Ξ ↦ scenarioSolution Xset J g D' Finset.univ)
    (hSk_meas : ∀ k : Fin (Module.finrank ℝ X + 1),
      MeasurableSet {D' : Fin k.val → Ξ |
        (∃ x, IsScenarioUniqueMinimizer Xset J g D' Finset.univ x) ∧
          supportConstraints Xset J g D' = Finset.univ})
    {P : Measure Ξ} (hP : P ∈ rvdAmbiguityBall Phat M) {ε : ℝ} (hε : ε ∈ Set.Icc (0 : ℝ) 1) :
    (Measure.pi fun _ : Fin N ↦ Phat).real
        {D : Fin N → Ξ | ε < violationProb P g (scenarioSolution Xset J g D Finset.univ)} ≤
      scenarioTailBound N (Module.finrank ℝ X) (ε / M) := by
  refine prob_violationProb_gt_le_of_isPerturbedRiskLevel (isPerturbedRiskLevel_rvd Phat hM)
    (fun D ↦ scenarioSolution Xset J g D Finset.univ) ?_
    (fun D ↦ measurableSet_violationEvent_scenarioSolution Xset J g hm_joint D Finset.univ) hP hε
  intro ε' hε'
  exact prob_violationProb_gt_le_scenarioTailBound hX hJ hg Phat N huniq hnd hm_joint hsol hSk_meas
    hε'

/-- **One-level distributionally robust scenario expected-violation bound**: for
`Module.finrank ℝ X ≤ N` and `1 ≤ M`, under the hypotheses of
`prob_violationProb_gt_le_scenarioTailBound`, every `P ∈ rvdAmbiguityBall Phat M` satisfies the
closed-form Beta-weighted binomial expected violation upper bound. -/
theorem expectedViolationProb_scenario_le_rvd {Xset : Set X} (hX : Convex ℝ Xset)
    {J : X → ℝ} (hJ : ConvexOn ℝ Xset J) {g : X → Ξ → ℝ}
    (hg : ∀ δ, ConvexOn ℝ Xset (fun x ↦ g x δ))
    (Phat : Measure Ξ) [IsProbabilityMeasure Phat] (N : ℕ) (hdN : Module.finrank ℝ X ≤ N)
    {M : ℝ} (hM : 1 ≤ M)
    (huniq : ∀ m ≥ Module.finrank ℝ X, ∀ᵐ D ∂(Measure.pi fun _ : Fin m ↦ Phat),
      ∃ x, IsScenarioUniqueMinimizer Xset J g D Finset.univ x)
    (hnd : IsScenarioNonDegenerate Xset J g Phat (Module.finrank ℝ X))
    (hm_joint : Measurable (Function.uncurry g))
    (hsol : ∀ k, k ≤ Module.finrank ℝ X ∨ k = N →
      Measurable fun D' : Fin k → Ξ ↦ scenarioSolution Xset J g D' Finset.univ)
    (hSk_meas : ∀ k : Fin (Module.finrank ℝ X + 1),
      MeasurableSet {D' : Fin k.val → Ξ |
        (∃ x, IsScenarioUniqueMinimizer Xset J g D' Finset.univ x) ∧
          supportConstraints Xset J g D' = Finset.univ})
    {P : Measure Ξ} (hP : P ∈ rvdAmbiguityBall Phat M) :
    ∫ D, violationProb P g (scenarioSolution Xset J g D Finset.univ)
        ∂(Measure.pi fun _ : Fin N ↦ Phat) ≤
      (∑ i ∈ Finset.Icc (Module.finrank ℝ X) N,
        binomPMF N i M⁻¹ * ((Module.finrank ℝ X : ℝ) / ((i : ℝ) + 1))) +
        scenarioTailBound N (Module.finrank ℝ X) M⁻¹ := by
  have _ : IsProbabilityMeasure P := (mem_rvdAmbiguityBall_iff.mp hP).1
  have hcont : Continuous fun ε : ℝ ↦ scenarioTailBound N (Module.finrank ℝ X) (ε / M) :=
    (continuous_scenarioTailBound N (Module.finrank ℝ X)).comp (continuous_id.div_const M)
  have hint := expectedViolationProb_le_integral (isPerturbedRiskLevel_rvd Phat hM)
    (fun D : Fin N → Ξ ↦ scenarioSolution Xset J g D Finset.univ)
    (fun ε hε ↦ prob_violationProb_gt_le_scenarioTailBound hX hJ hg Phat N huniq hnd hm_joint
      hsol hSk_meas hε)
    (fun D ↦ measurableSet_violationEvent_scenarioSolution Xset J g hm_joint D Finset.univ)
    hP
    (measurable_violationProb_scenarioSolution Xset J g P hm_joint Finset.univ
      (hsol N (Or.inr rfl)))
    (hcont.intervalIntegrable 0 1)
  have hM0 : M ≠ 0 := (zero_lt_one.trans_le hM).ne'
  exact hint.trans_eq (integral_scenarioTailBound_div hdN hM0)

end ScenarioGuarantees

/-! ### 3. Non-degenerate continuous witness -/

section Witness

private def witnessOptSol {m : ℕ} (D : Fin m → ℝ) (I : Finset (Fin m)) : ℝ :=
  if hI : I.Nonempty then max 0 (I.sup' hI D) else 0

private lemma witnessOptSol_nonneg {m : ℕ} (D : Fin m → ℝ) (I : Finset (Fin m)) :
    0 ≤ witnessOptSol D I := by
  dsimp only [witnessOptSol]
  split_ifs with hI
  · exact le_max_left _ _
  · exact le_rfl

private lemma sub_witnessOptSol_le_zero {m : ℕ} (D : Fin m → ℝ) {I : Finset (Fin m)}
    {i : Fin m} (hi : i ∈ I) :
    D i - witnessOptSol D I ≤ 0 := by
  have hI : I.Nonempty := ⟨i, hi⟩
  dsimp only [witnessOptSol]
  split_ifs
  · exact sub_nonpos.mpr ((Finset.le_sup' D hi).trans (le_max_right _ _))

private lemma witnessOptSol_le {m : ℕ} (D : Fin m → ℝ) (I : Finset (Fin m)) {y : ℝ}
    (hy0 : 0 ≤ y) (hyD : ∀ i ∈ I, D i - y ≤ 0) :
    witnessOptSol D I ≤ y := by
  dsimp only [witnessOptSol]
  split_ifs with hI
  · exact max_le hy0 (Finset.sup'_le hI _ fun i hi ↦ sub_nonpos.mp (hyD i hi))
  · exact hy0

/-- **Non-degenerate continuous scenario witness**: on `X = ℝ` (`finrank ℝ ℝ = 1`),
`Xset = Set.Ici 0`, `J = id`, `g x δ = δ - x`, and `Phat = volume.restrict (Set.Icc 0 1)`,
all hypotheses of `prob_violationProb_gt_le_scenarioTailBound` hold simultaneously,
`scenarioSolution` achieves exact equality `1 / 4 = scenarioTailBound 2 1 (1 / 2)` at `N = 2`,
and `expectedViolationProb ≤ 1 / 3`. -/
theorem exists_nonDegenerate_scenario_witness :
    let Xset : Set ℝ := Set.Ici 0
    let J : ℝ → ℝ := id
    let g : ℝ → ℝ → ℝ := fun x δ ↦ δ - x
    let Phat : Measure ℝ := volume.restrict (Set.Icc (0 : ℝ) 1)
    Convex ℝ Xset ∧ ConvexOn ℝ Xset J ∧ (∀ δ, ConvexOn ℝ Xset (fun x ↦ g x δ)) ∧
      IsProbabilityMeasure Phat ∧
      (∀ m ≥ Module.finrank ℝ ℝ, ∀ᵐ D ∂(Measure.pi fun _ : Fin m ↦ Phat),
        ∃ x, IsScenarioUniqueMinimizer Xset J g D Finset.univ x) ∧
      IsScenarioNonDegenerate Xset J g Phat (Module.finrank ℝ ℝ) ∧
      (Measure.pi fun _ : Fin 2 ↦ Phat).real
          {D | (1 / 2 : ℝ) < violationProb Phat g (scenarioSolution Xset J g D Finset.univ)} =
        scenarioTailBound 2 1 (1 / 2) ∧
      (∫ D, violationProb Phat g (scenarioSolution Xset J g D Finset.univ)
          ∂(Measure.pi fun _ : Fin 2 ↦ Phat)) ≤ 1 / 3 := by
  intro Xset J g Phat
  have hX : Convex ℝ Xset := convex_Ici 0
  have hJ : ConvexOn ℝ Xset J := convexOn_id hX
  have hg : ∀ δ, ConvexOn ℝ Xset (fun x ↦ g x δ) := fun δ ↦
    (convexOn_const δ hX).sub (convexOn_id hX)
  have hprob : IsProbabilityMeasure Phat := ⟨by simp [Phat, Real.volume_Icc]⟩
  have hnull : NullSingletonClass Phat := by
    dsimp only [Phat]
    infer_instance
  have hmin_eq : ∀ {m : ℕ} (D : Fin m → ℝ) (I : Finset (Fin m)),
      IsScenarioUniqueMinimizer Xset J g D I (witnessOptSol D I) := fun D I ↦
    ⟨⟨witnessOptSol_nonneg D I, fun _ hi ↦ sub_witnessOptSol_le_zero D hi⟩,
      fun _ hy hne ↦ lt_of_le_of_ne (witnessOptSol_le D I hy.1 hy.2) hne.symm⟩
  have huniq : ∀ m ≥ Module.finrank ℝ ℝ, ∀ᵐ D ∂(Measure.pi fun _ : Fin m ↦ Phat),
      ∃ x, IsScenarioUniqueMinimizer Xset J g D Finset.univ x := fun m _ ↦
    ae_of_all _ fun D ↦ ⟨_, hmin_eq D Finset.univ⟩
  have hsol_formula : ∀ {m : ℕ} (D : Fin m → ℝ) (I : Finset (Fin m)),
      scenarioSolution Xset J g D I = witnessOptSol D I := fun D I ↦
    scenarioSolution_eq_of_isScenarioUniqueMinimizer (hmin_eq D I)
  have hnd : IsScenarioNonDegenerate Xset J g Phat (Module.finrank ℝ ℝ) := by
    rw [isScenarioNonDegenerate_iff, Module.finrank_self]
    intro m hm
    have hpos_ae :
        ∀ᵐ D ∂(Measure.pi fun _ : Fin m ↦ Phat), ∀ i : Fin m, D i ∈ Set.Ioc (0 : ℝ) 1 := by
      rw [ae_all_iff]
      intro i
      have h1 : ∀ᵐ x ∂Phat, x ∈ Set.Ioc (0 : ℝ) 1 := by
        rw [ae_iff]
        have hsub : {x : ℝ | x ∉ Set.Ioc (0 : ℝ) 1} ∩ Set.Icc (0 : ℝ) 1 ⊆ {0} := by
          intro x ⟨hx1, hx2⟩
          simp only [Set.mem_Ioc, not_and, not_le] at hx1
          have hx0 : x ≤ 0 := by
            by_contra hgt
            push Not at hgt
            exact (hx1 hgt).not_ge hx2.2
          exact le_antisymm hx0 hx2.1
        have hm_set : MeasurableSet {x : ℝ | x ∉ Set.Ioc (0 : ℝ) 1} := measurableSet_Ioc.compl
        dsimp only [Phat]
        rw [Measure.restrict_apply hm_set]
        exact measure_mono_null hsub (measure_singleton 0)
      exact (measurePreserving_eval (fun _ : Fin m ↦ Phat) i).quasiMeasurePreserving.ae h1
    have hdistinct_ae : ∀ᵐ D ∂(Measure.pi fun _ : Fin m ↦ Phat),
        ∀ i j : Fin m, i ≠ j → D i ≠ D j := by
      rw [ae_all_iff]; intro i
      rw [ae_all_iff]; intro j
      by_cases hij : i = j
      · exact ae_of_all _ fun _ hne ↦ absurd hij hne
      · have hpair : (Measure.pi fun _ : Fin m ↦ Phat) {D : Fin m → ℝ | D i = D j} = 0 := by
          let e₁ := MeasurableEquiv.piEquivPiSubtypeProd (fun _ : Fin m ↦ ℝ) (fun k ↦ k = j)
          let mp₁ := measurePreserving_piEquivPiSubtypeProd (fun _ : Fin m ↦ Phat) (fun k ↦ k = j)
          let μL : Measure ({k : Fin m // k = j} → ℝ) := Measure.pi fun _ ↦ Phat
          let S : Set (({k : Fin m // k = j} → ℝ) × ({k : Fin m // k ≠ j} → ℝ)) :=
            {p | p.2 (⟨i, hij⟩ : {k : Fin m // k ≠ j}) = p.1 (⟨j, rfl⟩ : {k : Fin m // k = j})}
          have hSm : MeasurableSet S :=
            measurableSet_eq_fun ((measurable_pi_apply _).comp measurable_snd)
              ((measurable_pi_apply _).comp measurable_fst)
          have hpre : {D : Fin m → ℝ | D i = D j} = e₁ ⁻¹' S := by
            ext D
            simp [e₁, S, eq_comm]
          rw [hpre, mp₁.measure_preimage hSm.nullMeasurableSet, Measure.prod_apply_symm hSm]
          refine lintegral_eq_zero_of_ae_eq_zero (ae_of_all _ fun y ↦ ?_)
          let u : MeasurableEquiv ({k : Fin m // k = j} → ℝ) ℝ :=
            MeasurableEquiv.piUnique (fun _ : {k : Fin m // k = j} ↦ ℝ)
          have mpu : MeasurePreserving u μL Phat :=
            measurePreserving_piUnique (fun _ : {k : Fin m // k = j} ↦ Phat)
          have hsec : (fun x ↦ (x, y)) ⁻¹' S = u ⁻¹' {y ⟨i, hij⟩} := by
            ext x
            have hx : u x = x ⟨j, rfl⟩ := by
              change x default = x ⟨j, rfl⟩
              congr 1
            simp [S, hx, eq_comm]
          dsimp only
          rw [Pi.zero_apply, hsec]
          convert (mpu.measure_preimage
            (measurableSet_singleton (y ⟨i, hij⟩)).nullMeasurableSet).trans (measure_singleton _)
        rw [ae_iff]
        convert hpair using 2
        ext D
        simp [hij]
    filter_upwards [hpos_ae, hdistinct_ae] with D hDpos hDdist
    have hm_pos : 0 < m := lt_of_lt_of_le Nat.zero_lt_one hm
    have hne : (Finset.univ : Finset (Fin m)).Nonempty := ⟨⟨0, hm_pos⟩, Finset.mem_univ _⟩
    obtain ⟨i₀, _, hi₀_max⟩ := Finset.exists_mem_eq_sup' hne D
    have hopt_eq : ∀ I : Finset (Fin m), i₀ ∈ I → witnessOptSol D I = D i₀ := fun I hi₀I ↦ by
      have hI : I.Nonempty := ⟨i₀, hi₀I⟩
      dsimp only [witnessOptSol]
      split_ifs
      refine le_antisymm ?_ ((Finset.le_sup' D hi₀I).trans (le_max_right _ _))
      exact max_le (hDpos i₀).1.le
        (Finset.sup'_le hI _ fun j _ ↦ hi₀_max ▸ Finset.le_sup' D (Finset.mem_univ j))
    have hsol_univ : scenarioSolution Xset J g D Finset.univ = D i₀ := by
      rw [hsol_formula D Finset.univ, hopt_eq Finset.univ (Finset.mem_univ i₀)]
    have hsupp_eq : supportConstraints Xset J g D = {i₀} := by
      ext j
      rw [Finset.mem_singleton, mem_supportConstraints_iff, hsol_univ]
      rcases eq_or_ne j i₀ with rfl | hne_j
      · rw [eq_self_iff_true, iff_true]
        intro hmin
        have hlt : scenarioSolution Xset J g D (Finset.univ.erase j) < D j := by
          rw [hsol_formula D (Finset.univ.erase j)]
          dsimp only [witnessOptSol]
          split_ifs with her
          · refine max_lt (hDpos j).1 ((Finset.sup'_lt_iff her).mpr fun k hk ↦ ?_)
            rw [Finset.mem_erase] at hk
            exact lt_of_le_of_ne (hi₀_max ▸ Finset.le_sup' D (Finset.mem_univ k)) (hDdist k j hk.1)
          · exact (hDpos j).1
        have heq := (scenarioSolution_spec
          ⟨_, hmin_eq D (Finset.univ.erase j)⟩).eq_of_isScenarioUniqueMinimizer hmin
        exact hlt.ne heq
      · rw [iff_false_intro hne_j, iff_false, not_not]
        have hmem_er : i₀ ∈ Finset.univ.erase j :=
          Finset.mem_erase.mpr ⟨hne_j.symm, Finset.mem_univ _⟩
        rw [← hopt_eq (Finset.univ.erase j) hmem_er]
        exact hmin_eq D (Finset.univ.erase j)
    rw [hsupp_eq, hsol_univ, ← hopt_eq {i₀} (Finset.mem_singleton_self i₀)]
    exact hmin_eq D {i₀}
  have hm_joint : Measurable (Function.uncurry g) :=
    Measurable.sub measurable_snd measurable_fst
  have hsol_meas :
      ∀ m : ℕ, Measurable fun D : Fin m → ℝ ↦ scenarioSolution Xset J g D Finset.univ := by
    intro m
    rw [show (fun D : Fin m → ℝ ↦ scenarioSolution Xset J g D Finset.univ) =
        fun D : Fin m → ℝ ↦ witnessOptSol D Finset.univ from
      funext fun D ↦ hsol_formula D Finset.univ]
    rcases (Finset.univ : Finset (Fin m)).eq_empty_or_nonempty with hemp | hne
    · have hconst : (fun D : Fin m → ℝ ↦ witnessOptSol D Finset.univ) = fun _ ↦ 0 := by
        ext D; simp [witnessOptSol, hemp]
      rw [hconst]
      exact measurable_const
    · have hcongr : (fun D : Fin m → ℝ ↦ witnessOptSol D Finset.univ) =
          fun D : Fin m → ℝ ↦ max 0 ((Finset.univ : Finset (Fin m)).sup' hne D) := by
        ext D; simp [witnessOptSol, hne]
      rw [hcongr]
      have hcont_sup : Continuous fun D : Fin m → ℝ ↦
          (Finset.univ : Finset (Fin m)).sup' hne D := by
        classical
        suffices ∀ (s : Finset (Fin m)) (hs : s.Nonempty),
            Continuous fun D : Fin m → ℝ ↦ s.sup' hs D from this Finset.univ hne
        intro s hs
        induction hs using Finset.Nonempty.cons_induction with
        | singleton a =>
          simpa using continuous_apply a
        | cons a s' has hne_s ih =>
          have hfn : (fun D : Fin m → ℝ ↦
              (Finset.cons a s' has).sup' (Finset.cons_nonempty has) D) =
              fun D : Fin m → ℝ ↦ max (D a) (s'.sup' hne_s D) := by
            ext D; exact Finset.sup'_cons hne_s _
          rw [hfn]
          exact (continuous_apply a).max ih
      exact (continuous_const.max hcont_sup).measurable
  have htail_eq : (Measure.pi fun _ : Fin 2 ↦ Phat).real
      {D | (1 / 2 : ℝ) < violationProb Phat g (scenarioSolution Xset J g D Finset.univ)} =
      scenarioTailBound 2 1 (1 / 2) := by
    have hbox_ae : ∀ᵐ D ∂(Measure.pi fun _ : Fin 2 ↦ Phat),
        D 0 ∈ Set.Icc (0 : ℝ) 1 ∧ D 1 ∈ Set.Icc (0 : ℝ) 1 := by
      have h1 : ∀ i : Fin 2, ∀ᵐ D ∂(Measure.pi fun _ : Fin 2 ↦ Phat), D i ∈ Set.Icc (0 : ℝ) 1 := by
        intro i
        have hP1 : ∀ᵐ x ∂Phat, x ∈ Set.Icc (0 : ℝ) 1 := by
          rw [ae_iff]
          change Phat (Set.Icc (0 : ℝ) 1)ᶜ = 0
          dsimp only [Phat]
          rw [Measure.restrict_apply measurableSet_Icc.compl]
          simp
        exact (measurePreserving_eval (fun _ : Fin 2 ↦ Phat) i).quasiMeasurePreserving.ae hP1
      exact (h1 0).and (h1 1)
    have hvp_eq : ∀ {x : ℝ}, x ∈ Set.Icc (0 : ℝ) 1 → violationProb Phat g x = 1 - x := by
      intro x hx
      rw [violationProb_def, Measure.real]
      have hev : violationEvent g x = Set.Ioi x := by
        ext δ; simp [g, mem_violationEvent_iff, sub_pos]
      have hinter : Set.Ioi x ∩ Set.Icc (0 : ℝ) 1 = Set.Ioc x 1 := by
        ext δ
        simp only [mem_inter_iff, mem_Ioi, mem_Icc, mem_Ioc]
        exact ⟨fun ⟨h1, _, h3⟩ ↦ ⟨h1, h3⟩, fun ⟨h1, h2⟩ ↦ ⟨h1, hx.1.trans h1.le, h2⟩⟩
      dsimp only [Phat]
      rw [hev, Measure.restrict_apply measurableSet_Ioi, hinter, Real.volume_Ioc,
        ENNReal.toReal_ofReal (sub_nonneg.mpr hx.2)]
    have hcongr_ev : {D : Fin 2 → ℝ |
          (1 / 2 : ℝ) < violationProb Phat g (scenarioSolution Xset J g D Finset.univ)}
          =ᵐ[Measure.pi fun _ : Fin 2 ↦ Phat]
        {D : Fin 2 → ℝ | D 0 < 1 / 2 ∧ D 1 < 1 / 2} := by
      filter_upwards [hbox_ae] with D ⟨h0, h1⟩
      have hmax_mem : max (D 0) (D 1) ∈ Set.Icc (0 : ℝ) 1 :=
        ⟨le_max_of_le_left h0.1, max_le h0.2 h1.2⟩
      have hsol2 : scenarioSolution Xset J g D Finset.univ = max (D 0) (D 1) := by
        rw [hsol_formula D Finset.univ]
        dsimp only [witnessOptSol]
        split_ifs with hne2
        · have hsup2 : (Finset.univ : Finset (Fin 2)).sup' hne2 D = max (D 0) (D 1) := by
            refine le_antisymm (Finset.sup'_le hne2 _ fun i _ ↦ ?_) (max_le
              (Finset.le_sup' D (Finset.mem_univ 0)) (Finset.le_sup' D (Finset.mem_univ 1)))
            fin_cases i
            · exact le_max_left _ _
            · exact le_max_right _ _
          rw [hsup2, max_eq_right (le_max_of_le_left h0.1)]
        · exact absurd Finset.univ_nonempty hne2
      simp only [hsol2, hvp_eq hmax_mem]
      constructor
      · intro h
        have hlt : max (D 0) (D 1) < 1 / 2 := by linarith
        exact max_lt_iff.mp hlt
      · intro ⟨ha, hb⟩
        linarith [max_lt ha hb]
    rw [measureReal_congr hcongr_ev]
    have hprod_set : {D : Fin 2 → ℝ | D 0 < 1 / 2 ∧ D 1 < 1 / 2} =
        Set.univ.pi fun _ : Fin 2 ↦ Set.Iio (1 / 2 : ℝ) := by
      ext D
      simp only [mem_ofPred_eq, mem_univ_pi, mem_Iio, Fin.forall_fin_two]
    rw [hprod_set, Measure.real, Measure.pi_pi, Fin.prod_univ_two]
    have hhalf : Phat (Set.Iio (1 / 2 : ℝ)) = ENNReal.ofReal (1 / 2) := by
      have hinter : Set.Iio (1 / 2 : ℝ) ∩ Set.Icc (0 : ℝ) 1 = Set.Ico 0 (1 / 2) := by
        ext δ; simp only [mem_inter_iff, mem_Iio, mem_Icc, mem_Ico]
        exact ⟨fun ⟨h1, h2, _⟩ ↦ ⟨h2, h1⟩, fun ⟨h1, h2⟩ ↦ ⟨h2, h1, by linarith⟩⟩
      dsimp only [Phat]
      rw [Measure.restrict_apply measurableSet_Iio, hinter, Real.volume_Ico, sub_zero]
    rw [hhalf, ← ENNReal.ofReal_mul (by norm_num), ENNReal.toReal_ofReal (by norm_num)]
    simp [scenarioTailBound_def, binomPMF_def]
    norm_num
  have hexp_le : (∫ D, violationProb Phat g (scenarioSolution Xset J g D Finset.univ)
      ∂(Measure.pi fun _ : Fin 2 ↦ Phat)) ≤ 1 / 3 := by
    have hle := expectedViolationProb_scenario_le_div hX hJ hg Phat 2
      (huniq 2 (by simp)) (huniq 3 (by simp)) hm_joint (hsol_meas 2)
    rw [Module.finrank_self] at hle
    norm_num at hle
    exact hle
  exact ⟨hX, hJ, hg, hprob, huniq, hnd, htail_eq, hexp_le⟩

end Witness

end ChanceConstrained
