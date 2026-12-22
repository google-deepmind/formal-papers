module

public import PaperLib.Probability.PointProcess.CountingIntensity.Survival

import PaperLib.Probability.PointProcess.PoissonConfigMeasure
import PaperLib.Probability.PointProcess.SpecificEntropy
import PaperLib.Probability.StochasticGeometry.CampbellMecke.Basic
import Mathlib.MeasureTheory.Constructions.Projective
import Mathlib.MeasureTheory.Group.Integral
import TauCeti.MeasureTheory.Constructions.BorelSpace.Order
import TauCeti.Probability.PointProcess.Poisson.IntegerValued

/-!
# Inter-Arrival Uniqueness in Law and Linear Hawkes Specialization

Establishes inter-arrival uniqueness in law for orderly half-line counting processes with
history-determined stochastic intensities on general filtered probability spaces, specializes to
inhomogeneous and homogeneous linear Hawkes processes (including equality in law of the normalized
integrated centered intensity), and provides positive and sharpness witnesses.

## Main declarations

- `ProbabilityTheory.measurable_min_countingJumpTime_of_adapted`
- `ProbabilityTheory.map_countingJumpTime_eq_of_history_intensity`,
  `ProbabilityTheory.map_restrict_Ioi_eq_of_history_intensity`
- `ProbabilityTheory.hawkesHistoryIntensity`,
  `ProbabilityTheory.map_countingJumpTime_eq_of_linear_hawkes`,
  `ProbabilityTheory.map_restrict_Ioi_eq_of_linear_hawkes`,
  `ProbabilityTheory.map_restrict_Ioi_eq_of_homogeneous_linear_hawkes`,
  `ProbabilityTheory.map_integratedIntensity_eq_of_linear_hawkes`,
  `ProbabilityTheory.integral_integratedIntensity_eq_of_linear_hawkes`,
  `ProbabilityTheory.map_centered_integratedIntensity_div_sqrt_eq_of_linear_hawkes`
- `ProbabilityTheory.exists_isOrderlyCountingMeasure`,
  `ProbabilityTheory.exists_not_isOrderlyCountingMeasure`,
  `ProbabilityTheory.exists_same_intensity_different_law_without_orderliness`
-/

@[expose] public section
noncomputable section
open Filter Function MeasureTheory ProbabilityTheory Set
open scoped ENNReal NNReal Topology

namespace ProbabilityTheory

/-! ### Inter-Arrival Uniqueness in Law -/

section UniquenessInLaw

private lemma ext_prob_prod_ennreal {α : Type*} [MeasurableSpace α]
    (μ ν : Measure (α × ℝ≥0∞)) [IsProbabilityMeasure μ] [IsProbabilityMeasure ν]
    (hmarg : μ.map Prod.fst = ν.map Prod.fst)
    (htail : ∀ (E : Set α), MeasurableSet E → ∀ t : ℝ, 0 ≤ t →
      μ (E ×ˢ Ioi (ENNReal.ofReal t)) = ν (E ×ˢ Ioi (ENNReal.ofReal t))) :
    μ = ν := by
  let C : Set (Set α) := {E | MeasurableSet E}
  let D : Set (Set ℝ≥0∞) := insert univ (range Ioi)
  have hgenD : MeasurableSpace.generateFrom D = (inferInstance : MeasurableSpace ℝ≥0∞) := by
    apply le_antisymm
    · refine MeasurableSpace.generateFrom_le ?_; rintro _ (rfl | ⟨b, rfl⟩)
      · exact MeasurableSet.univ
      · exact measurableSet_Ioi
    · rw [BorelSpace.measurable_eq (α := ℝ≥0∞), borel_eq_generateFrom_Ioi]
      exact MeasurableSpace.generateFrom_mono (subset_insert _ _)
  have hpiD : IsPiSystem D := by
    rintro s1 (rfl | ⟨a, rfl⟩) s2 (rfl | ⟨b, rfl⟩) _
    · exact Or.inl (univ_inter univ)
    · exact Or.inr ⟨b, (univ_inter _).symm⟩
    · exact Or.inr ⟨a, (inter_univ _).symm⟩
    · exact Or.inr ⟨max a b, Ioi_inter_Ioi.symm⟩
  have hspanD : IsCountablySpanning D :=
    ⟨fun _ ↦ univ, fun _ ↦ mem_insert _ _, iUnion_const univ⟩
  have hgen : (inferInstance : MeasurableSpace (α × ℝ≥0∞)) =
      MeasurableSpace.generateFrom (Set.image2 (· ×ˢ ·) C D) :=
    (generateFrom_eq_prod MeasurableSpace.generateFrom_measurableSet hgenD
      isCountablySpanning_measurableSet hspanD).symm
  have hpiC : IsPiSystem C := fun _ hs _ ht _ ↦ hs.inter ht
  refine ext_of_generate_finite _ hgen (IsPiSystem.prod hpiC hpiD) ?_
    (by rw [measure_univ, measure_univ])
  rintro _ ⟨E, hE, F, hF, rfl⟩
  rcases hF with rfl | ⟨b, rfl⟩
  · have hpre : Prod.fst ⁻¹' E = E ×ˢ (univ : Set ℝ≥0∞) := by ext p; simp
    change μ (E ×ˢ univ) = ν (E ×ˢ univ)
    rw [← hpre, ← Measure.map_apply measurable_fst hE, hmarg, Measure.map_apply measurable_fst hE]
  · cases b with
    | top => simp
    | coe r =>
      have hr : ENNReal.ofReal (r : ℝ) = (r : ℝ≥0∞) := ENNReal.ofReal_coe_nnreal
      rw [← hr]; exact htail E hE r r.coe_nonneg

/-- Adaptedness of truncated jump times `min (countingJumpTime (M ω) k) (ENNReal.ofReal s)`
under adaptedness of window counts `ω ↦ M ω (Ioc 0 u)`. -/
theorem measurable_min_countingJumpTime_of_adapted {Ω : Type*} {m : MeasurableSpace Ω}
    {ℱ : Filtration ℝ m} {M : Ω → Measure ℝ}
    (hadap : ∀ s ≥ 0, Measurable[ℱ s] (fun ω ↦ M ω (Ioc 0 s)))
    (k : ℕ) {s : ℝ} (hs : 0 ≤ s) :
    Measurable[ℱ s] (fun ω ↦ min (countingJumpTime (M ω) k) (ENNReal.ofReal s)) := by
  let : MeasurableSpace Ω := ℱ s
  refine measurable_of_Iio fun b ↦ ?_
  by_cases hbs : ENNReal.ofReal s < b
  · have heq : {ω | min (countingJumpTime (M ω) k) (ENNReal.ofReal s) < b} = univ :=
      eq_univ_of_forall fun _ ↦ (min_le_right _ _).trans_lt hbs
    change MeasurableSet[ℱ s] {ω | min (countingJumpTime (M ω) k) (ENNReal.ofReal s) < b}
    rw [heq]; exact @MeasurableSet.univ Ω (ℱ s)
  · push Not at hbs
    have hlt_iff (ω : Ω) :
        min (countingJumpTime (M ω) k) (ENNReal.ofReal s) < b ↔
        ∃ q : ℚ, 0 ≤ (q : ℝ) ∧ ENNReal.ofReal (q : ℝ) < b ∧
          (k + 1 : ℝ≥0∞) ≤ M ω (Ioc 0 (q : ℝ)) := by
      have hmin : min (countingJumpTime (M ω) k) (ENNReal.ofReal s) < b ↔
          countingJumpTime (M ω) k < b := by
        rw [min_lt_iff]; exact ⟨fun h ↦ h.resolve_right hbs.not_gt, Or.inl⟩
      rw [hmin, countingJumpTime_def, Measure.occurrenceTime_lt_iff]
      refine ⟨fun ⟨u, hub, hku⟩ ↦ ?_, fun ⟨q, hq0, hqb, hkq⟩ ↦
        ⟨NNReal.mk (q : ℝ) hq0, by rwa [← ENNReal.ofReal_eq_coe_nnreal hq0],
          by rwa [map_toNNReal_restrict_Ioi_Iic]⟩⟩
      obtain ⟨v, huv, hvb⟩ := ENNReal.lt_iff_exists_nnreal_btwn.mp hub
      obtain ⟨q, huq, hqv⟩ := exists_rat_btwn (show (u : ℝ) < (v : ℝ) by exact_mod_cast huv)
      have hq0 : 0 ≤ (q : ℝ) := u.coe_nonneg.trans huq.le
      rw [map_toNNReal_restrict_Ioi_Iic] at hku
      exact ⟨q, hq0, ((ENNReal.ofReal_lt_coe_iff hq0).mpr hqv).trans hvb,
        hku.trans (measure_mono (Ioc_subset_Ioc_right huq.le))⟩
    have heq : {ω | min (countingJumpTime (M ω) k) (ENNReal.ofReal s) < b} =
        ⋃ q : ℚ, {ω | 0 ≤ (q : ℝ) ∧ ENNReal.ofReal (q : ℝ) < b ∧
          (k + 1 : ℝ≥0∞) ≤ M ω (Ioc 0 (q : ℝ))} := by
      ext ω; simp only [mem_ofPred_eq, mem_iUnion, hlt_iff]
    change MeasurableSet[ℱ s] {ω | min (countingJumpTime (M ω) k) (ENNReal.ofReal s) < b}
    rw [heq]; refine MeasurableSet.iUnion fun q ↦ ?_
    by_cases hq : 0 ≤ (q : ℝ) ∧ ENNReal.ofReal (q : ℝ) < b
    · have hqs : (q : ℝ) ≤ s :=
        (ENNReal.ofReal_le_ofReal_iff hs).mp (hq.2.le.trans hbs)
      rw [show {ω | 0 ≤ (q : ℝ) ∧ ENNReal.ofReal (q : ℝ) < b ∧
          (k + 1 : ℝ≥0∞) ≤ M ω (Ioc 0 (q : ℝ))} =
          {ω | (k + 1 : ℝ≥0∞) ≤ M ω (Ioc 0 (q : ℝ))} by ext ω; simp [hq.1, hq.2]]
      exact ℱ.mono hqs _ (measurableSet_le (@measurable_const ℝ≥0∞ Ω _ (ℱ q) _) (hadap q hq.1))
    · rw [show {ω | 0 ≤ (q : ℝ) ∧ ENNReal.ofReal (q : ℝ) < b ∧
          (k + 1 : ℝ≥0∞) ≤ M ω (Ioc 0 (q : ℝ))} = ∅ by
        ext ω; simp only [mem_ofPred_eq, mem_empty_iff_false, iff_false, not_and]
        exact fun h1 h2 _ ↦ hq ⟨h1, h2⟩]
      exact MeasurableSet.empty

private lemma measurable_countingJumpTime_of_adapted {Ω : Type*} {m : MeasurableSpace Ω}
    {ℱ : Filtration ℝ m} {M : Ω → Measure ℝ}
    (hadap : ∀ s ≥ 0, Measurable[ℱ s] (fun ω ↦ M ω (Ioc 0 s))) (k : ℕ) :
    Measurable[m] (fun ω ↦ countingJumpTime (M ω) k) := by
  refine measurable_of_Iio fun b ↦ ?_
  cases b with
  | top =>
    have heq : {ω | countingJumpTime (M ω) k < ∞} =
        ⋃ N : ℕ, {ω | min (countingJumpTime (M ω) k) (ENNReal.ofReal (N + 1 : ℝ)) <
          ENNReal.ofReal (N + 1 : ℝ)} := by
      ext ω; simp only [mem_iUnion, mem_ofPred_eq, min_lt_iff, lt_irrefl, or_false]
      exact ⟨fun hlt ↦ let ⟨N, hN⟩ := exists_nat_gt (countingJumpTime (M ω) k).toReal
        ⟨N, by rw [← ENNReal.ofReal_toReal hlt.ne]
               exact (ENNReal.ofReal_lt_ofReal_iff (by positivity)).mpr (by linarith)⟩,
        fun ⟨_, hN⟩ ↦ hN.trans_le le_top⟩
    change MeasurableSet {ω | countingJumpTime (M ω) k < ∞}; rw [heq]
    exact MeasurableSet.iUnion fun N ↦ ℱ.le (N + 1 : ℝ) _
      ((measurable_min_countingJumpTime_of_adapted hadap k (by positivity)) measurableSet_Iio)
  | coe r =>
    have heq : {ω | countingJumpTime (M ω) k < (r : ℝ≥0∞)} =
        {ω | min (countingJumpTime (M ω) k) (ENNReal.ofReal ((r : ℝ) + 1)) < (r : ℝ≥0∞)} := by
      ext ω; simp only [mem_ofPred_eq, min_lt_iff]
      have hr1 : ¬ (ENNReal.ofReal ((r : ℝ) + 1) < (r : ℝ≥0∞)) := by
        rw [not_lt, ← ENNReal.ofReal_coe_nnreal]; exact ENNReal.ofReal_le_ofReal (by linarith)
      simp [hr1]
    change MeasurableSet {ω | countingJumpTime (M ω) k < (r : ℝ≥0∞)}; rw [heq]
    exact ℱ.le ((r : ℝ) + 1) _ ((measurable_min_countingJumpTime_of_adapted hadap k
      (by positivity)) measurableSet_Iio)

private lemma survival_tail_formula {Ω : Type*} {m₀ : MeasurableSpace Ω}
    {P : Measure Ω} [IsProbabilityMeasure P] {ℱ : Filtration ℝ m₀}
    {M : Ω → Measure ℝ} {H lam : ℝ → Ω → ℝ}
    {Λ : (n : ℕ) → ℝ → (Fin n → ℝ≥0∞) → ℝ}
    (hord : IsOrderlyCountingMeasure M P)
    (hM_adap : ∀ s ≥ 0, Measurable[ℱ s] (fun ω ↦ M ω (Ioc 0 s)))
    (hH : ∀ t ≥ 0, ∀ᵐ ω ∂P, H t ω = (M ω).real (Ioc 0 t))
    (hint : IsStochasticIntensity ℱ P H lam)
    (hΛ_meas : ∀ n, Measurable (fun p : ℝ × (Fin n → ℝ≥0∞) ↦ Λ n p.1 p.2))
    (hΛ_nn : ∀ n t v, 0 ≤ t → 0 ≤ Λ n t v)
    (hΛ_loc : ∀ n v T, 0 ≤ T → IntegrableOn (fun u ↦ Λ n u v) (Ioc 0 T))
    (hagree : ∀ n : ℕ, ∀ᵐ ω ∂P, ∀ a b, 0 ≤ a → a ≤ b →
      (M ω).real (Ioc 0 a) = n → (M ω).real (Ioc 0 b) = n →
      ∫ u in Ioc a b, lam u ω = ∫ u in Ioc a b, Λ n u (fun j ↦ countingJumpTime (M ω) j))
    (n : ℕ) {E : Set (Fin n → ℝ≥0∞)} (hE : MeasurableSet E) {t : ℝ} (ht : 0 ≤ t) :
    P.real {ω | (fun j : Fin n ↦ countingJumpTime (M ω) j) ∈ E ∧
        ENNReal.ofReal t < countingJumpTime (M ω) n} =
      ∫ v in E, (if ∀ j : Fin n, v j ≤ ENNReal.ofReal t then
        Real.exp (-(∫ u in Ioc ((Finset.univ.sup fun j : Fin n ↦ v j).toReal) t, Λ n u v))
        else 1) ∂(P.map (fun ω (j : Fin n) ↦ countingJumpTime (M ω) j)) := by
  have hM_meas := measurable_countingJumpTime_of_adapted hM_adap
  let Tn : Ω → Fin n → ℝ≥0∞ := fun ω j ↦ countingJumpTime (M ω) j
  have hTn_meas : Measurable[m₀] Tn := measurable_pi_iff.mpr fun j ↦ hM_meas j
  let supJ (v : Fin n → ℝ≥0∞) : ℝ := (Finset.univ.sup fun j : Fin n ↦ v j).toReal
  have hsupJ_meas : Measurable supJ := by
    have hsup_enn {k : ℕ} : Measurable (fun v : Fin k → ℝ≥0∞ ↦ Finset.univ.sup fun j ↦ v j) := by
      induction k with
      | zero => simp
      | succ k ih =>
        have heq : (fun v : Fin (k + 1) → ℝ≥0∞ ↦ Finset.univ.sup fun j ↦ v j) =
            fun v ↦ (Finset.univ.sup fun i : Fin k ↦ v i.castSucc) ⊔ v (Fin.last k) := by
          ext v; rw [Fin.univ_castSuccEmb, Finset.sup_cons, Finset.sup_map, sup_comm]; rfl
        rw [heq]; exact (ih.comp (measurable_pi_iff.mpr fun i ↦ measurable_pi_apply i.castSucc)).sup
          (measurable_pi_apply (Fin.last k))
    exact ENNReal.measurable_toReal.comp hsup_enn
  have hcond_set : MeasurableSet {v : Fin n → ℝ≥0∞ | ∀ j : Fin n, v j ≤ ENNReal.ofReal t} := by
    rw [show {v : Fin n → ℝ≥0∞ | ∀ j : Fin n, v j ≤ ENNReal.ofReal t} =
      ⋂ j : Fin n, {v | v j ≤ ENNReal.ofReal t} by ext v; simp]
    exact MeasurableSet.iInter fun j ↦ measurableSet_le (measurable_pi_apply j) measurable_const
  have hF_meas : Measurable (fun v : Fin n → ℝ≥0∞ ↦
      if ∀ j : Fin n, v j ≤ ENNReal.ofReal t then
        Real.exp (-(∫ u in Ioc (supJ v) t, Λ n u v)) else 1) := by
    have hint_meas : Measurable (fun v : Fin n → ℝ≥0∞ ↦ ∫ u in Ioc (supJ v) t, Λ n u v) := by
      let g : (Fin n → ℝ≥0∞) → ℝ → ℝ := fun v u ↦ if u ∈ Ioc (supJ v) t then Λ n u v else 0
      have hg : Measurable (uncurry g) :=
        ((hΛ_meas n).comp measurable_swap).ite
          ((measurableSet_lt (hsupJ_meas.comp measurable_fst) measurable_snd).inter
            (measurableSet_le measurable_snd measurable_const)) measurable_const
      have hsm := hg.stronglyMeasurable.integral_prod_right (ν := volume)
      have heq (v : Fin n → ℝ≥0∞) : (∫ u, g v u) = ∫ u in Ioc (supJ v) t, Λ n u v := by
        rw [← integral_indicator measurableSet_Ioc]
        congr 1; ext u; dsimp only [g]
        by_cases hu : u ∈ Ioc (supJ v) t
        · rw [ite_eq_left hu, Set.indicator_of_mem hu]
        · rw [ite_eq_right hu, Set.indicator_of_notMem hu]
      simpa only [heq] using hsm.measurable
    exact (Real.continuous_exp.measurable.comp hint_meas.neg).ite hcond_set measurable_const
  have hRHS_map :
      ∫ v in E, (if ∀ j : Fin n, v j ≤ ENNReal.ofReal t then
        Real.exp (-(∫ u in Ioc (supJ v) t, Λ n u v)) else 1) ∂(P.map Tn) =
      ∫ ω in Tn ⁻¹' E, (if ∀ j : Fin n, Tn ω j ≤ ENNReal.ofReal t then
        Real.exp (-(∫ u in Ioc (supJ (Tn ω)) t, Λ n u (Tn ω))) else 1) ∂P := by
    rw [← integral_indicator hE, integral_map hTn_meas.aemeasurable
      (hF_meas.indicator hE).aestronglyMeasurable, ← integral_indicator (hTn_meas hE)]
    congr 1
  rw [hRHS_map]
  let S1 : Set Ω := {ω | Tn ω ∈ E ∧ ∀ j : Fin n, Tn ω j ≤ ENNReal.ofReal t}
  let S2 : Set Ω := {ω | Tn ω ∈ E ∧ ¬ ∀ j : Fin n, Tn ω j ≤ ENNReal.ofReal t}
  have hS1_meas : MeasurableSet S1 := (hTn_meas hE).inter (hTn_meas hcond_set)
  have hS2_meas : MeasurableSet S2 := (hTn_meas hE).inter (hTn_meas hcond_set).compl
  have hLHS_split : P.real {ω | Tn ω ∈ E ∧ ENNReal.ofReal t < countingJumpTime (M ω) n} =
      P.real (S1 ∩ {ω | ENNReal.ofReal t < countingJumpTime (M ω) n}) + P.real S2 := by
    have hS2_sub : S2 ∩ {ω | ENNReal.ofReal t < countingJumpTime (M ω) n} = S2 := by
      ext ω; simp only [mem_inter_iff, mem_ofPred_eq, S2, Tn, not_forall, not_le]
      exact ⟨fun h ↦ h.1, fun ⟨h1, j, hj⟩ ↦
        ⟨⟨h1, j, hj⟩, hj.trans_le (monotone_countingJumpTime (M ω) j.isLt.le)⟩⟩
    have hunion : {ω | Tn ω ∈ E ∧ ENNReal.ofReal t < countingJumpTime (M ω) n} =
        (S1 ∩ {ω | ENNReal.ofReal t < countingJumpTime (M ω) n}) ∪
          (S2 ∩ {ω | ENNReal.ofReal t < countingJumpTime (M ω) n}) := by
      ext ω; simp only [mem_ofPred_eq, mem_union, mem_inter_iff, S1, S2]
      by_cases hc : ∀ j : Fin n, Tn ω j ≤ ENNReal.ofReal t <;> simp [hc]
    have hdisj : Disjoint (S1 ∩ {ω | ENNReal.ofReal t < countingJumpTime (M ω) n})
        (S2 ∩ {ω | ENNReal.ofReal t < countingJumpTime (M ω) n}) :=
      Set.disjoint_left.mpr fun _ h1 h2 ↦ h2.1.2 h1.1.2
    rw [hunion, measureReal_union hdisj (hS2_meas.inter
      (measurableSet_lt measurable_const (hM_meas n))), hS2_sub]
  have hRHS_split : ∫ ω in Tn ⁻¹' E, (if ∀ j : Fin n, Tn ω j ≤ ENNReal.ofReal t then
        Real.exp (-(∫ u in Ioc (supJ (Tn ω)) t, Λ n u (Tn ω))) else 1) ∂P =
      (∫ ω in S1, Real.exp (-(∫ u in Ioc (supJ (Tn ω)) t, Λ n u (Tn ω))) ∂P) + P.real S2 := by
    have hunion : Tn ⁻¹' E = S1 ∪ S2 := by
      ext ω; simp only [mem_preimage, mem_union, S1, S2, mem_ofPred_eq]
      by_cases hc : ∀ j : Fin n, Tn ω j ≤ ENNReal.ofReal t <;> simp [hc]
    have hdisj : Disjoint S1 S2 := Set.disjoint_left.mpr fun _ h1 h2 ↦ h2.2 h1.2
    have hint_f : IntegrableOn (fun ω ↦ if ∀ j : Fin n, Tn ω j ≤ ENNReal.ofReal t then
        Real.exp (-(∫ u in Ioc (supJ (Tn ω)) t, Λ n u (Tn ω))) else 1) (S1 ∪ S2) P := by
      refine (integrableOn_const (C := 1) (measure_lt_top P _).ne).mono'
        (hF_meas.comp hTn_meas).aestronglyMeasurable (ae_of_all _ fun ω ↦ ?_)
      rw [Real.norm_eq_abs]; split_ifs
      · rw [abs_of_pos (Real.exp_pos _), Real.exp_le_one_iff, neg_nonpos]
        exact setIntegral_nonneg measurableSet_Ioc fun u hu ↦
          hΛ_nn n u (Tn ω) (ENNReal.toReal_nonneg.trans hu.1.le)
      · norm_num
    rw [hunion, setIntegral_union hdisj hS2_meas (hint_f.mono_set subset_union_left)
      (hint_f.mono_set subset_union_right)]
    congr 1
    · exact setIntegral_congr_fun hS1_meas fun _ hω ↦ ite_eq_left hω.2
    · rw [setIntegral_congr_fun hS2_meas fun _ hω ↦ ite_eq_right hω.2,
        setIntegral_const, smul_eq_mul, mul_one]
  rw [hLHS_split, hRHS_split]; congr 1
  cases n with
  | zero =>
    have hsup0 (v : Fin 0 → ℝ≥0∞) : supJ v = 0 := by simp [supJ]
    by_cases hE_ne : E.Nonempty
    · obtain ⟨v0, hv0⟩ := hE_ne
      have hS1_univ : S1 = univ := eq_univ_of_forall fun ω ↦
        ⟨(Subsingleton.elim (Tn ω) v0) ▸ hv0, fun j ↦ Fin.elim0 j⟩
      have hT0_meas : Measurable[ℱ 0]
          (fun ω (j : Fin 0) ↦ min (countingJumpTime (M ω) j) (ENNReal.ofReal 0)) := by
        let : MeasurableSpace Ω := ℱ 0
        exact measurable_pi_iff.mpr fun j ↦ Fin.elim0 j
      have hsurv := setIntegral_survival_of_history_intensity hord hH hint hΛ_meas hΛ_nn hΛ_loc
        hagree le_rfl ht (@MeasurableSet.univ Ω (ℱ 0)) (fun _ _ ↦ by simp) hT0_meas
      have hLHS_eq : P.real (S1 ∩ {ω | ENNReal.ofReal t < countingJumpTime (M ω) 0}) =
          P.real ((univ : Set Ω) ∩ {ω | (M ω).real (Ioc 0 t) = (0 : ℕ)}) := by
        refine measureReal_congr ?_; filter_upwards [hord] with ω hω
        simp only [hS1_univ, univ_inter, mem_ofPred_eq, Nat.cast_zero]
        exact ⟨fun hlt ↦ le_antisymm
            (by simpa using (orderly_count_le_iff_lt hω.1 hω.2.2 0 ht).mpr hlt) measureReal_nonneg,
          fun h0 ↦ (orderly_count_le_iff_lt hω.1 hω.2.2 0 ht).mp (by simp [h0])⟩
      rw [hLHS_eq, hsurv]; simp only [hS1_univ, Measure.restrict_univ, hsup0]; rfl
    · simp [show S1 = ∅ from eq_empty_of_forall_notMem fun ω hω ↦ hE_ne ⟨Tn ω, hω.1⟩]
  | succ m =>
    rcases eq_or_lt_of_le ht with rfl | ht_pos
    · have hS1_ae_empty : P S1 = 0 := by
        refine measure_mono_null (fun ω hω ↦ ?_) (ae_iff.mp (hord.mono fun ω hω ↦
          countingJumpTime_pos hω.2.2 0))
        have hle := hω.2 ⟨0, Nat.zero_lt_succ m⟩
        simp only [Tn, ENNReal.ofReal_zero] at hle; exact not_lt_of_ge hle
      rw [show P.real (S1 ∩ {ω | ENNReal.ofReal 0 < countingJumpTime (M ω) (m + 1)}) = 0 by
          rw [measureReal_def, measure_mono_null inter_subset_left hS1_ae_empty]; simp,
        Measure.restrict_eq_zero.mpr hS1_ae_empty, integral_zero_measure]
    · let grid (k p : ℕ) : ℝ := ((p : ℝ) + 1) * (2 : ℝ)⁻¹ ^ k * t
      have hgrid_pos (k p : ℕ) : 0 < grid k p := by dsimp [grid]; positivity
      have hgrid_le_t (k : ℕ) {p : ℕ} (hp : p ∈ Finset.range (2 ^ k)) : grid k p ≤ t := by
        have hp1 : ((p : ℝ) + 1) * (2 : ℝ)⁻¹ ^ k ≤ 1 := by
          rw [inv_pow, mul_inv_le_iff₀ (by positivity : (0 : ℝ) < (2 : ℝ) ^ k), one_mul]
          exact_mod_cast Nat.succ_le_of_lt (Finset.mem_range.mp hp)
        dsimp [grid]; exact mul_le_of_le_one_left ht_pos.le hp1
      let trunc (s : ℝ) (ω : Ω) : Fin (m + 1) → ℝ≥0∞ :=
        fun j ↦ min (countingJumpTime (M ω) j) (ENNReal.ofReal s)
      let B (k p : ℕ) : Set Ω :=
        {ω | trunc (grid k p) ω ∈ E ∧
          ENNReal.ofReal ((p : ℝ) * (2 : ℝ)⁻¹ ^ k * t) <
            min (countingJumpTime (M ω) m) (ENNReal.ofReal (grid k p)) ∧
          M ω (Ioc 0 (grid k p)) = ((m + 1 : ℕ) : ℝ≥0∞)}
      have htrunc_meas (s : ℝ) (hs0 : 0 ≤ s) : Measurable[ℱ s] (trunc s) := by
        let : MeasurableSpace Ω := ℱ s
        exact measurable_pi_iff.mpr fun j ↦ measurable_min_countingJumpTime_of_adapted hM_adap j hs0
      have hB_meas (k p : ℕ) : MeasurableSet[ℱ (grid k p)] (B k p) := by
        let s := grid k p; have hs0 : 0 ≤ s := (hgrid_pos k p).le
        have h1 : MeasurableSet[ℱ s] (trunc s ⁻¹' E) := htrunc_meas s hs0 hE
        have h2 : MeasurableSet[ℱ s]
            {ω | ENNReal.ofReal ((p : ℝ) * (2 : ℝ)⁻¹ ^ k * t) <
              min (countingJumpTime (M ω) m) (ENNReal.ofReal s)} :=
          measurableSet_lt (@measurable_const ℝ≥0∞ Ω _ (ℱ s) _)
            (measurable_min_countingJumpTime_of_adapted hM_adap m hs0)
        have h3 : MeasurableSet[ℱ s] {ω | M ω (Ioc 0 s) = ((m + 1 : ℕ) : ℝ≥0∞)} :=
          measurableSet_eq_fun (hM_adap s hs0) (@measurable_const ℝ≥0∞ Ω _ (ℱ s) _)
        have heq : B k p = trunc s ⁻¹' E ∩
            ({ω | ENNReal.ofReal ((p : ℝ) * (2 : ℝ)⁻¹ ^ k * t) <
              min (countingJumpTime (M ω) m) (ENNReal.ofReal s)} ∩
            {ω | M ω (Ioc 0 s) = ((m + 1 : ℕ) : ℝ≥0∞)}) := rfl
        rw [heq]; exact h1.inter (h2.inter h3)
      have hB_count (k p : ℕ) : B k p ⊆ {ω | (M ω).real (Ioc 0 (grid k p)) = (m + 1 : ℕ)} := by
        intro ω hω; simp only [mem_ofPred_eq, measureReal_def, hω.2.2, ENNReal.toReal_natCast]
      have hB_surv (k : ℕ) {p : ℕ} (hp : p ∈ Finset.range (2 ^ k)) :
          P.real (B k p ∩ {ω | (M ω).real (Ioc 0 t) = (m + 1 : ℕ)}) =
          ∫ ω in B k p, Real.exp (-(∫ u in Ioc (grid k p) t, Λ (m + 1) u (Tn ω))) ∂P :=
        setIntegral_survival_of_history_intensity hord hH hint hΛ_meas hΛ_nn hΛ_loc hagree
          (hgrid_pos k p).le (hgrid_le_t k hp) (hB_meas k p) (hB_count k p)
          (htrunc_meas _ (hgrid_pos k p).le)
      have hB_Tm_interval (k p : ℕ) {ω : Ω} (hω : ω ∈ B k p) :
          ENNReal.ofReal ((p : ℝ) * (2 : ℝ)⁻¹ ^ k * t) < countingJumpTime (M ω) m ∧
            countingJumpTime (M ω) m ≤ ENNReal.ofReal (grid k p) := by
        have hs0 : 0 ≤ grid k p := (hgrid_pos k p).le
        have hle : countingJumpTime (M ω) m ≤ ENNReal.ofReal (grid k p) := by
          rw [countingJumpTime_def, ENNReal.ofReal_eq_coe_nnreal hs0]
          refine Measure.occurrenceTime_le_of_le _ ?_
          rw [map_toNNReal_restrict_Ioi_Iic]; change (m : ℝ≥0∞) + 1 ≤ M ω (Ioc 0 (grid k p))
          rw [hω.2.2]; norm_cast
        exact ⟨by have hlt := hω.2.1; rwa [min_eq_left hle] at hlt, hle⟩
      have hB_disj (k : ℕ) : PairwiseDisjoint (↑(Finset.range (2 ^ k)) : Set ℕ) (B k) := by
        intro p _ q _ hpq; refine Set.disjoint_left.mpr fun ω hp_mem hq_mem ↦ ?_
        obtain ⟨hp1, hp2⟩ := hB_Tm_interval k p hp_mem
        obtain ⟨hq1, hq2⟩ := hB_Tm_interval k q hq_mem
        rcases lt_or_gt_of_ne hpq with hlt | hgt
        · have hle_pq : grid k p ≤ (q : ℝ) * (2 : ℝ)⁻¹ ^ k * t := by
            dsimp [grid]; have : (p : ℝ) + 1 ≤ (q : ℝ) := by exact_mod_cast hlt
            gcongr
          exact not_lt_of_ge (hp2.trans (ENNReal.ofReal_le_ofReal hle_pq)) hq1
        · have hle_qp : grid k q ≤ (p : ℝ) * (2 : ℝ)⁻¹ ^ k * t := by
            dsimp [grid]; have : (q : ℝ) + 1 ≤ (p : ℝ) := by exact_mod_cast hgt
            gcongr
          exact not_lt_of_ge (hq2.trans (ENNReal.ofReal_le_ofReal hle_qp)) hp1
      have hint_meas_s (s : ℝ) :
          Measurable[m₀] (fun ω' ↦ ∫ u in Ioc s t, Λ (m + 1) u (Tn ω')) := by
        let g : (Fin (m + 1) → ℝ≥0∞) → ℝ → ℝ := fun v u ↦ Λ (m + 1) u v
        have hg : Measurable (uncurry g) := (hΛ_meas (m + 1)).comp measurable_swap
        exact hg.stronglyMeasurable.integral_prod_right.measurable.comp hTn_meas
      let gk (k : ℕ) (ω : Ω) : ℝ := ∑ p ∈ Finset.range (2 ^ k),
        (B k p).indicator (fun ω' ↦ Real.exp (-(∫ u in Ioc (grid k p) t, Λ (m + 1) u (Tn ω')))) ω
      have hgk_int_eq (k : ℕ) :
          ∫ ω, gk k ω ∂P =
          ∑ p ∈ Finset.range (2 ^ k),
            P.real (B k p ∩ {ω | (M ω).real (Ioc 0 t) = (m + 1 : ℕ)}) := by
        have hterm_int (p : ℕ) (_ : p ∈ Finset.range (2 ^ k)) : Integrable
            ((B k p).indicator fun ω' ↦
              Real.exp (-(∫ u in Ioc (grid k p) t, Λ (m + 1) u (Tn ω')))) P := by
          refine ((integrable_const (1 : ℝ)).mono'
            (Real.continuous_exp.measurable.comp (hint_meas_s (grid k p)).neg).aestronglyMeasurable
            (ae_of_all P fun ω' ↦ ?_)).indicator (ℱ.le _ _ (hB_meas k p))
          change |Real.exp (-(∫ u in Ioc (grid k p) t, Λ (m + 1) u (Tn ω')))| ≤ 1
          rw [abs_of_pos (Real.exp_pos _), Real.exp_le_one_iff, neg_nonpos]
          exact setIntegral_nonneg measurableSet_Ioc fun u hu ↦
            hΛ_nn (m + 1) u (Tn ω') ((hgrid_pos k p).le.trans hu.1.le)
        rw [integral_finsetSum _ hterm_int]
        refine Finset.sum_congr rfl fun p hp ↦ ?_
        rw [integral_indicator (ℱ.le _ _ (hB_meas k p)), ← hB_surv k hp]
      have hpk_spec {x : ℝ} (hx_pos : 0 < x) (hx_le : x ≤ t) (k : ℕ) :
          (⌈x / ((2 : ℝ)⁻¹ ^ k * t)⌉₊ - 1 < 2 ^ k) ∧
          (((⌈x / ((2 : ℝ)⁻¹ ^ k * t)⌉₊ - 1 : ℕ) : ℝ) * (2 : ℝ)⁻¹ ^ k * t < x) ∧
          (x ≤ grid k (⌈x / ((2 : ℝ)⁻¹ ^ k * t)⌉₊ - 1)) ∧
          (grid k (⌈x / ((2 : ℝ)⁻¹ ^ k * t)⌉₊ - 1) ≤ x + (2 : ℝ)⁻¹ ^ k * t) := by
        set step : ℝ := (2 : ℝ)⁻¹ ^ k * t with hstep_def
        have hstep_pos : 0 < step := by positivity
        set c : ℕ := ⌈x / step⌉₊
        have hc_pos : 1 ≤ c := Nat.one_le_iff_ne_zero.mpr
          (Nat.ceil_pos.mpr (div_pos hx_pos hstep_pos)).ne'
        have hc_le : c ≤ 2 ^ k := by
          rw [Nat.ceil_le, div_le_iff₀ hstep_pos, hstep_def, inv_pow, ← mul_assoc,
            Nat.cast_pow, Nat.cast_ofNat,
            mul_inv_cancel₀ (pow_ne_zero k (two_ne_zero' ℝ)), one_mul]
          exact hx_le
        have hp_lt : c - 1 < 2 ^ k := by omega
        have hcp : (c : ℝ) = ((c - 1 : ℕ) : ℝ) + 1 := by
          have : c = (c - 1) + 1 := by omega
          conv_lhs => rw [this]
          push_cast; rfl
        have hp_lo : ((c - 1 : ℕ) : ℝ) * step < x := by
          have hlt_c : ((c - 1 : ℕ) : ℝ) < x / step := by
            by_contra hge; push Not at hge
            have hceil : c ≤ c - 1 := Nat.ceil_le.mpr hge
            omega
          rwa [lt_div_iff₀ hstep_pos] at hlt_c
        have hgrid_eq : grid k (c - 1) = (((c - 1 : ℕ) : ℝ) + 1) * step := by
          dsimp [grid]; rw [hstep_def]; ring
        have hp_hi : x ≤ grid k (c - 1) := by
          have hle_c : x / step ≤ (c : ℝ) := Nat.le_ceil _
          rw [div_le_iff₀ hstep_pos, hcp] at hle_c; rw [hgrid_eq]; exact hle_c
        have hp_up : grid k (c - 1) ≤ x + step := by
          rw [hgrid_eq]; linarith
        exact ⟨hp_lt, by rw [hstep_def, ← mul_assoc] at hp_lo; exact hp_lo, hp_hi, hp_up⟩
      have hLHS_sum_eq (k : ℕ) :
          ∑ p ∈ Finset.range (2 ^ k),
            P.real (B k p ∩ {ω | (M ω).real (Ioc 0 t) = (m + 1 : ℕ)}) =
          P.real (S1 ∩ {ω | ENNReal.ofReal t < countingJumpTime (M ω) (m + 1)}) := by
        have hM_real_meas : MeasurableSet {ω | (M ω).real (Ioc 0 t) = (m + 1 : ℕ)} :=
          measurableSet_eq_fun
            (((hM_adap t ht_pos.le).ennreal_toReal).mono (ℱ.le t) le_rfl) measurable_const
        have hdisj_inter : PairwiseDisjoint (↑(Finset.range (2 ^ k)) : Set ℕ)
            (fun p ↦ B k p ∩ {ω | (M ω).real (Ioc 0 t) = (m + 1 : ℕ)}) :=
          fun p hp q hq hpq ↦
            (hB_disj k hp hq hpq).mono inter_subset_left inter_subset_left
        rw [← measureReal_biUnion_finset hdisj_inter
          (fun p _ ↦ (ℱ.le _ _ (hB_meas k p)).inter hM_real_meas)]
        refine measureReal_congr ?_
        filter_upwards [hord] with ω hωord
        simp only [mem_iUnion, exists_prop, Finset.mem_range, mem_inter_iff, mem_ofPred_eq]
        refine ⟨?_, ?_⟩
        · rintro ⟨p, hp, hωB, hωt⟩
          obtain ⟨_, hp_le⟩ := hB_Tm_interval k p hωB
          have hall_le (j : Fin (m + 1)) : countingJumpTime (M ω) j ≤ ENNReal.ofReal (grid k p) :=
            (monotone_countingJumpTime (M ω) (Nat.le_of_lt_succ j.isLt)).trans hp_le
          have htrunc_eq : trunc (grid k p) ω = Tn ω := funext fun j ↦ min_eq_left (hall_le j)
          have hmemE : Tn ω ∈ E := by rw [← htrunc_eq]; exact hωB.1
          exact ⟨⟨hmemE, fun j ↦
            (hall_le j).trans (ENNReal.ofReal_le_ofReal (hgrid_le_t k (Finset.mem_range.mpr hp)))⟩,
            ((orderly_count_eq_iff hωord.1 hωord.2.2 (m + 1) ht_pos.le).mp hωt).2⟩
        · rintro ⟨⟨hE_mem, hall_t⟩, hgt_t⟩
          have hTm_le : countingJumpTime (M ω) m ≤ ENNReal.ofReal t :=
            hall_t ⟨m, Nat.lt_succ_self m⟩
          have hTm_ne : countingJumpTime (M ω) m ≠ ∞ :=
            ne_top_of_le_ne_top ENNReal.ofReal_ne_top hTm_le
          set x : ℝ := (countingJumpTime (M ω) m).toReal
          have hx_pos : 0 < x := ENNReal.toReal_pos (countingJumpTime_pos hωord.2.2 m).ne' hTm_ne
          have hx_le : x ≤ t := by
            simpa [ENNReal.toReal_ofReal ht_pos.le] using
              (ENNReal.toReal_le_toReal hTm_ne ENNReal.ofReal_ne_top).mpr hTm_le
          obtain ⟨hp_lt, hp_lo, hp_hi, _⟩ := hpk_spec hx_pos hx_le k
          set p := ⌈x / ((2 : ℝ)⁻¹ ^ k * t)⌉₊ - 1
          have hTm_hi : countingJumpTime (M ω) m ≤ ENNReal.ofReal (grid k p) :=
            ENNReal.ofReal_toReal hTm_ne ▸ ENNReal.ofReal_le_ofReal hp_hi
          have hall_grid (j : Fin (m + 1)) :
              countingJumpTime (M ω) j ≤ ENNReal.ofReal (grid k p) :=
            (monotone_countingJumpTime (M ω) (Nat.le_of_lt_succ j.isLt)).trans hTm_hi
          have htrunc_eq : trunc (grid k p) ω = Tn ω := funext fun j ↦ min_eq_left (hall_grid j)
          have hmemE : trunc (grid k p) ω ∈ E := by rw [htrunc_eq]; exact hE_mem
          have hcnt_grid : (M ω).real (Ioc 0 (grid k p)) = (m + 1 : ℕ) :=
            (orderly_count_eq_iff hωord.1 hωord.2.2 (m + 1) (hgrid_pos k p).le).mpr
              ⟨hall_grid, (ENNReal.ofReal_le_ofReal
                (hgrid_le_t k (Finset.mem_range.mpr hp_lt))).trans_lt hgt_t⟩
          have hcnt_enn : M ω (Ioc 0 (grid k p)) = ((m + 1 : ℕ) : ℝ≥0∞) := by
            obtain ⟨q, hq1, hq2⟩ := orderly_count_nat hωord.1 hωord.2.2 (hgrid_pos k p).le
            rw [hcnt_grid] at hq2; rwa [Nat.cast_inj.mp hq2.symm] at hq1
          refine ⟨p, hp_lt, ⟨hmemE, ?_, hcnt_enn⟩,
            (orderly_count_eq_iff hωord.1 hωord.2.2 (m + 1) ht_pos.le).mpr ⟨hall_t, hgt_t⟩⟩
          rw [min_eq_left hTm_hi, ← ENNReal.ofReal_toReal hTm_ne]
          exact (ENNReal.ofReal_lt_ofReal_iff hx_pos).mpr hp_lo
      have hsupJ_eq (ω : Ω) : supJ (Tn ω) = (countingJumpTime (M ω) m).toReal := by
        have hsup_enn : (Finset.univ.sup fun j : Fin (m + 1) ↦ Tn ω j) =
            countingJumpTime (M ω) m :=
          le_antisymm (Finset.sup_le fun j _ ↦
            monotone_countingJumpTime (M ω) (Nat.le_of_lt_succ j.isLt))
            (Finset.le_sup (f := fun j : Fin (m + 1) ↦ Tn ω j)
              (Finset.mem_univ ⟨m, Nat.lt_succ_self m⟩))
        dsimp [supJ]; rw [hsup_enn]
      have hgk_meas (k : ℕ) : Measurable[m₀] (gk k) := Finset.measurable_sum _ fun p _ ↦
        (Real.continuous_exp.measurable.comp (hint_meas_s (grid k p)).neg).indicator
          (ℱ.le _ _ (hB_meas k p))
      have hgk_bd (k : ℕ) (ω : Ω) : ‖gk k ω‖ ≤ 1 := by
        rw [Real.norm_eq_abs]
        by_cases hex : ∃ p ∈ Finset.range (2 ^ k), ω ∈ B k p
        · obtain ⟨p, hp, hωp⟩ := hex
          have hsingle : gk k ω =
              Real.exp (-(∫ u in Ioc (grid k p) t, Λ (m + 1) u (Tn ω))) := by
            dsimp only [gk]; rw [Finset.sum_eq_single p]
            · exact Set.indicator_of_mem hωp _
            · exact fun q hq hqp ↦ Set.indicator_of_notMem
                (fun hωq ↦ Set.disjoint_left.mp (hB_disj k hp hq hqp.symm) hωp hωq) _
            · exact fun hp' ↦ (hp' hp).elim
          rw [hsingle, abs_of_pos (Real.exp_pos _), Real.exp_le_one_iff, neg_nonpos]
          exact setIntegral_nonneg measurableSet_Ioc fun u hu ↦
            hΛ_nn (m + 1) u (Tn ω) ((hgrid_pos k p).le.trans hu.1.le)
        · push Not at hex
          rw [show gk k ω = 0 from
            Finset.sum_eq_zero fun p hp ↦ Set.indicator_of_notMem (hex p hp) _, abs_zero]
          exact zero_le_one
      have hgk_tendsto : ∀ᵐ ω ∂P, Tendsto (fun k ↦ gk k ω) atTop
          (𝓝 (S1.indicator (fun ω' ↦
            Real.exp (-(∫ u in Ioc (supJ (Tn ω')) t, Λ (m + 1) u (Tn ω')))) ω)) := by
        filter_upwards [hord] with ω hωord
        by_cases hωS1 : ω ∈ S1
        · rw [Set.indicator_of_mem hωS1]
          have hTm_le : countingJumpTime (M ω) m ≤ ENNReal.ofReal t :=
            hωS1.2 ⟨m, Nat.lt_succ_self m⟩
          have hTm_ne : countingJumpTime (M ω) m ≠ ∞ :=
            ne_top_of_le_ne_top ENNReal.ofReal_ne_top hTm_le
          have hTm_lt_m1 : countingJumpTime (M ω) m < countingJumpTime (M ω) (m + 1) :=
            countingJumpTime_strictMono_of_lt_top hωord.1 hωord.2.1 hωord.2.2
              (Nat.lt_succ_self m) hTm_ne
          set x : ℝ := (countingJumpTime (M ω) m).toReal
          have hx_pos : 0 < x := ENNReal.toReal_pos (countingJumpTime_pos hωord.2.2 m).ne' hTm_ne
          have hx_le : x ≤ t := by
            simpa [ENNReal.toReal_ofReal ht_pos.le] using
              (ENNReal.toReal_le_toReal hTm_ne ENNReal.ofReal_ne_top).mpr hTm_le
          rw [hsupJ_eq ω]
          obtain ⟨y, hxy, hy_lt_m1⟩ : ∃ y : ℝ, x < y ∧
              ENNReal.ofReal y < countingJumpTime (M ω) (m + 1) := by
            cases hm1 : countingJumpTime (M ω) (m + 1) with
            | top => exact ⟨x + 1, lt_add_one x, ENNReal.ofReal_lt_top⟩
            | coe r =>
              have hxr : x < (r : ℝ) := by
                rw [hm1] at hTm_lt_m1
                simpa using (ENNReal.toReal_lt_toReal hTm_ne ENNReal.coe_ne_top).mpr hTm_lt_m1
              exact ⟨(x + r) / 2, by linarith,
                by rw [ENNReal.ofReal_lt_coe_iff (by linarith)]; linarith⟩
          have hstep_zero : Tendsto (fun k : ℕ ↦ (2 : ℝ)⁻¹ ^ k * t) atTop (𝓝 0) := by
            simpa using (tendsto_pow_atTop_nhds_zero_of_lt_one
              (by norm_num : (0 : ℝ) ≤ 2⁻¹) (by norm_num : (2 : ℝ)⁻¹ < 1)).mul_const t
          have hev : ∀ᶠ k : ℕ in atTop, (2 : ℝ)⁻¹ ^ k * t < y - x :=
            hstep_zero.eventually (Iio_mem_nhds (sub_pos.mpr hxy))
          have hcont_int : ContinuousOn
              (fun s ↦ Real.exp (-(∫ u in Ioc s t, Λ (m + 1) u (Tn ω)))) (Icc 0 t) := by
            have hloc := hΛ_loc (m + 1) (Tn ω) t ht_pos.le
            have hc : ContinuousOn (fun s ↦ ∫ u in Ioc 0 s, Λ (m + 1) u (Tn ω)) (Icc 0 t) :=
              intervalIntegral.continuousOn_primitive
                (by rw [integrableOn_Icc_iff_integrableOn_Ioc]; exact hloc)
            have hsub (s : ℝ) (hs : s ∈ Icc 0 t) :
                (∫ u in Ioc s t, Λ (m + 1) u (Tn ω)) =
                (∫ u in Ioc 0 t, Λ (m + 1) u (Tn ω)) - (∫ u in Ioc 0 s, Λ (m + 1) u (Tn ω)) := by
              rw [← Ioc_union_Ioc_eq_Ioc hs.1 hs.2,
                setIntegral_union (Ioc_disjoint_Ioc_of_le le_rfl) measurableSet_Ioc
                  (hloc.mono_set (Ioc_subset_Ioc_right hs.2))
                  (hloc.mono_set (Ioc_subset_Ioc_left hs.1)), add_sub_cancel_left]
            exact Real.continuous_exp.comp_continuousOn ((continuousOn_const.sub hc).congr hsub).neg
          let pk (k : ℕ) : ℕ := ⌈x / ((2 : ℝ)⁻¹ ^ k * t)⌉₊ - 1
          have hsseq_mem (k : ℕ) : grid k (pk k) ∈ Icc 0 t :=
            ⟨(hgrid_pos k (pk k)).le,
              hgrid_le_t k (Finset.mem_range.mpr (hpk_spec hx_pos hx_le k).1)⟩
          have hsseq_lim : Tendsto (fun k ↦ grid k (pk k)) atTop (𝓝 x) :=
            tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds
              (by simpa using tendsto_const_nhds.add hstep_zero)
              (fun k ↦ (hpk_spec hx_pos hx_le k).2.2.1) (fun k ↦ (hpk_spec hx_pos hx_le k).2.2.2)
          have hval_lim : Tendsto
              (fun k ↦ Real.exp (-(∫ u in Ioc (grid k (pk k)) t, Λ (m + 1) u (Tn ω))))
              atTop (𝓝 (Real.exp (-(∫ u in Ioc x t, Λ (m + 1) u (Tn ω))))) :=
            (hcont_int x ⟨hx_pos.le, hx_le⟩).tendsto.comp
              (tendsto_nhdsWithin_of_tendsto_nhds_of_eventually_within _ hsseq_lim
                (Eventually.of_forall hsseq_mem))
          refine hval_lim.congr' ?_
          filter_upwards [hev] with k hk
          obtain ⟨hp_lt, hp_lo, hp_hi, hp_up⟩ := hpk_spec hx_pos hx_le k
          change pk k < 2 ^ k at hp_lt
          change (pk k : ℝ) * (2 : ℝ)⁻¹ ^ k * t < x at hp_lo
          change x ≤ grid k (pk k) at hp_hi
          change grid k (pk k) ≤ x + (2 : ℝ)⁻¹ ^ k * t at hp_up
          have hTm_hi : countingJumpTime (M ω) m ≤ ENNReal.ofReal (grid k (pk k)) :=
            ENNReal.ofReal_toReal hTm_ne ▸ ENNReal.ofReal_le_ofReal hp_hi
          have hall_grid (j : Fin (m + 1)) :
              countingJumpTime (M ω) j ≤ ENNReal.ofReal (grid k (pk k)) :=
            (monotone_countingJumpTime (M ω) (Nat.le_of_lt_succ j.isLt)).trans hTm_hi
          have htrunc_eq : trunc (grid k (pk k)) ω = Tn ω :=
            funext fun j ↦ min_eq_left (hall_grid j)
          have hmemE : trunc (grid k (pk k)) ω ∈ E := by rw [htrunc_eq]; exact hωS1.1
          have hgrid_lt_m1 : ENNReal.ofReal (grid k (pk k)) < countingJumpTime (M ω) (m + 1) :=
            (ENNReal.ofReal_le_ofReal (by linarith : grid k (pk k) ≤ y)).trans_lt hy_lt_m1
          have hcnt_grid : (M ω).real (Ioc 0 (grid k (pk k))) = (m + 1 : ℕ) :=
            (orderly_count_eq_iff hωord.1 hωord.2.2 (m + 1) (hgrid_pos k (pk k)).le).mpr
              ⟨hall_grid, hgrid_lt_m1⟩
          have hcnt_enn : M ω (Ioc 0 (grid k (pk k))) = ((m + 1 : ℕ) : ℝ≥0∞) := by
            obtain ⟨q, hq1, hq2⟩ := orderly_count_nat hωord.1 hωord.2.2 (hgrid_pos k (pk k)).le
            rw [hcnt_grid] at hq2; rwa [Nat.cast_inj.mp hq2.symm] at hq1
          have hωB : ω ∈ B k (pk k) := ⟨hmemE, by
            rw [min_eq_left hTm_hi, ← ENNReal.ofReal_toReal hTm_ne]
            exact (ENNReal.ofReal_lt_ofReal_iff hx_pos).mpr hp_lo, hcnt_enn⟩
          dsimp only [gk]; rw [Finset.sum_eq_single (pk k)]
          · exact (Set.indicator_of_mem hωB
              (fun ω' ↦ Real.exp (-(∫ u in Ioc (grid k (pk k)) t, Λ (m + 1) u (Tn ω'))))).symm
          · exact fun q hq hqp ↦ Set.indicator_of_notMem (fun hωq ↦ Set.disjoint_left.mp
              (hB_disj k (Finset.mem_range.mpr hp_lt) hq hqp.symm) hωB hωq) _
          · exact fun hp' ↦ (hp' (Finset.mem_range.mpr hp_lt)).elim
        · rw [Set.indicator_of_notMem hωS1]
          have hz (k : ℕ) : gk k ω = 0 := by
            refine Finset.sum_eq_zero fun p hp ↦ Set.indicator_of_notMem (fun hωB ↦ hωS1 ?_) _
            obtain ⟨_, hp_hi⟩ := hB_Tm_interval k p hωB
            have hall_grid (j : Fin (m + 1)) :
                countingJumpTime (M ω) j ≤ ENNReal.ofReal (grid k p) :=
              (monotone_countingJumpTime (M ω) (Nat.le_of_lt_succ j.isLt)).trans hp_hi
            have htrunc_eq : trunc (grid k p) ω = Tn ω :=
              funext fun j ↦ min_eq_left (hall_grid j)
            have hmemE : Tn ω ∈ E := by rw [← htrunc_eq]; exact hωB.1
            exact ⟨hmemE, fun j ↦
              (hall_grid j).trans (ENNReal.ofReal_le_ofReal (hgrid_le_t k hp))⟩
          simp_rw [hz]; exact tendsto_const_nhds
      have hlim_int := tendsto_integral_of_dominated_convergence (fun _ ↦ (1 : ℝ))
        (fun k ↦ (hgk_meas k).aestronglyMeasurable) (integrable_const (1 : ℝ))
        (fun k ↦ ae_of_all P (hgk_bd k)) hgk_tendsto
      rw [integral_indicator hS1_meas] at hlim_int
      have hconst : Tendsto (fun k : ℕ ↦ ∫ ω, gk k ω ∂P) atTop
          (𝓝 (P.real (S1 ∩ {ω | ENNReal.ofReal t < countingJumpTime (M ω) (m + 1)}))) := by
        simp_rw [hgk_int_eq, hLHS_sum_eq]; exact tendsto_const_nhds
      exact tendsto_nhds_unique hconst hlim_int

/-- **Inter-arrival uniqueness in law for orderly counting processes with history-determined
stochastic intensity (jump-time sequence).** If `(Ω₁, ℱ₁, P₁, M₁, H₁, lam₁)` and
`(Ω₂, ℱ₂, P₂, M₂, H₂, lam₂)` are two orderly counting processes on arbitrary filtered probability
spaces whose stochastic intensities are governed by the same history-intensity family `Λ`, then
their jump-time sequences `k ↦ countingJumpTime (Mᵢ ω) k` have the exact same law on `ℕ → ℝ≥0∞`. -/
theorem map_countingJumpTime_eq_of_history_intensity
    {Ω₁ Ω₂ : Type*} {m₁ : MeasurableSpace Ω₁} {m₂ : MeasurableSpace Ω₂}
    {P₁ : Measure Ω₁} {P₂ : Measure Ω₂} [IsProbabilityMeasure P₁] [IsProbabilityMeasure P₂]
    {ℱ₁ : Filtration ℝ m₁} {ℱ₂ : Filtration ℝ m₂}
    {M₁ : Ω₁ → Measure ℝ} {M₂ : Ω₂ → Measure ℝ}
    {H₁ lam₁ : ℝ → Ω₁ → ℝ} {H₂ lam₂ : ℝ → Ω₂ → ℝ}
    {Λ : (n : ℕ) → ℝ → (Fin n → ℝ≥0∞) → ℝ}
    (hord₁ : IsOrderlyCountingMeasure M₁ P₁) (hord₂ : IsOrderlyCountingMeasure M₂ P₂)
    (hM₁_adap : ∀ s ≥ 0, Measurable[ℱ₁ s] (fun ω ↦ M₁ ω (Ioc 0 s)))
    (hM₂_adap : ∀ s ≥ 0, Measurable[ℱ₂ s] (fun ω ↦ M₂ ω (Ioc 0 s)))
    (hH₁ : ∀ t ≥ 0, ∀ᵐ ω ∂P₁, H₁ t ω = (M₁ ω).real (Ioc 0 t))
    (hH₂ : ∀ t ≥ 0, ∀ᵐ ω ∂P₂, H₂ t ω = (M₂ ω).real (Ioc 0 t))
    (hint₁ : IsStochasticIntensity ℱ₁ P₁ H₁ lam₁)
    (hint₂ : IsStochasticIntensity ℱ₂ P₂ H₂ lam₂)
    (hΛ_meas : ∀ n, Measurable (fun p : ℝ × (Fin n → ℝ≥0∞) ↦ Λ n p.1 p.2))
    (hΛ_nn : ∀ n t v, 0 ≤ t → 0 ≤ Λ n t v)
    (hΛ_loc : ∀ n v T, 0 ≤ T → IntegrableOn (fun u ↦ Λ n u v) (Ioc 0 T))
    (hagree₁ : ∀ n : ℕ, ∀ᵐ ω ∂P₁, ∀ a b, 0 ≤ a → a ≤ b →
      (M₁ ω).real (Ioc 0 a) = n → (M₁ ω).real (Ioc 0 b) = n →
      ∫ u in Ioc a b, lam₁ u ω = ∫ u in Ioc a b, Λ n u (fun j ↦ countingJumpTime (M₁ ω) j))
    (hagree₂ : ∀ n : ℕ, ∀ᵐ ω ∂P₂, ∀ a b, 0 ≤ a → a ≤ b →
      (M₂ ω).real (Ioc 0 a) = n → (M₂ ω).real (Ioc 0 b) = n →
      ∫ u in Ioc a b, lam₂ u ω = ∫ u in Ioc a b, Λ n u (fun j ↦ countingJumpTime (M₂ ω) j)) :
    P₁.map (fun ω k ↦ countingJumpTime (M₁ ω) k) =
      P₂.map (fun ω k ↦ countingJumpTime (M₂ ω) k) := by
  have hM₁_meas := measurable_countingJumpTime_of_adapted hM₁_adap
  have hM₂_meas := measurable_countingJumpTime_of_adapted hM₂_adap
  have hprefix (n : ℕ) :
      P₁.map (fun ω (j : Fin n) ↦ countingJumpTime (M₁ ω) j) =
      P₂.map (fun ω (j : Fin n) ↦ countingJumpTime (M₂ ω) j) := by
    induction n with
    | zero =>
      have : IsProbabilityMeasure (P₁.map (fun ω (j : Fin 0) ↦ countingJumpTime (M₁ ω) j)) :=
        (Measure.isProbabilityMeasure_map_iff
          (measurable_pi_iff.mpr fun j ↦ Fin.elim0 j).aemeasurable).mpr inferInstance
      have : IsProbabilityMeasure (P₂.map (fun ω (j : Fin 0) ↦ countingJumpTime (M₂ ω) j)) :=
        (Measure.isProbabilityMeasure_map_iff
          (measurable_pi_iff.mpr fun j ↦ Fin.elim0 j).aemeasurable).mpr inferInstance
      exact Measure.ext_of_singleton fun x ↦ by
        rw [show ({x} : Set (Fin 0 → ℝ≥0∞)) = univ from
          eq_univ_of_forall fun y ↦ Subsingleton.elim y x, measure_univ, measure_univ]
    | succ n ih =>
      let f₁ : Ω₁ → (Fin n → ℝ≥0∞) × ℝ≥0∞ :=
        fun ω ↦ (fun j : Fin n ↦ countingJumpTime (M₁ ω) j, countingJumpTime (M₁ ω) n)
      let f₂ : Ω₂ → (Fin n → ℝ≥0∞) × ℝ≥0∞ :=
        fun ω ↦ (fun j : Fin n ↦ countingJumpTime (M₂ ω) j, countingJumpTime (M₂ ω) n)
      have hf₁ : Measurable f₁ :=
        (measurable_pi_iff.mpr fun j : Fin n ↦ hM₁_meas j).prodMk (hM₁_meas n)
      have hf₂ : Measurable f₂ :=
        (measurable_pi_iff.mpr fun j : Fin n ↦ hM₂_meas j).prodMk (hM₂_meas n)
      have : IsProbabilityMeasure (P₁.map f₁) :=
        (Measure.isProbabilityMeasure_map_iff hf₁.aemeasurable).mpr inferInstance
      have : IsProbabilityMeasure (P₂.map f₂) :=
        (Measure.isProbabilityMeasure_map_iff hf₂.aemeasurable).mpr inferInstance
      have hprod_eq : P₁.map f₁ = P₂.map f₂ := by
        refine ext_prob_prod_ennreal (P₁.map f₁) (P₂.map f₂) ?_ fun E hE t ht ↦ ?_
        · rw [Measure.map_map measurable_fst hf₁, Measure.map_map measurable_fst hf₂]; exact ih
        · rw [Measure.map_apply hf₁ (hE.prod measurableSet_Ioi),
            Measure.map_apply hf₂ (hE.prod measurableSet_Ioi)]
          apply (ENNReal.toReal_eq_toReal_iff' (measure_ne_top _ _) (measure_ne_top _ _)).mp
          change P₁.real {ω | (fun j : Fin n ↦ countingJumpTime (M₁ ω) j) ∈ E ∧
              ENNReal.ofReal t < countingJumpTime (M₁ ω) n} =
            P₂.real {ω | (fun j : Fin n ↦ countingJumpTime (M₂ ω) j) ∈ E ∧
              ENNReal.ofReal t < countingJumpTime (M₂ ω) n}
          rw [survival_tail_formula hord₁ hM₁_adap hH₁ hint₁ hΛ_meas hΛ_nn hΛ_loc hagree₁ n hE ht,
            survival_tail_formula hord₂ hM₂_adap hH₂ hint₂ hΛ_meas hΛ_nn hΛ_loc hagree₂ n hE ht, ih]
      let glue : (Fin n → ℝ≥0∞) × ℝ≥0∞ → (Fin (n + 1) → ℝ≥0∞) := fun p ↦ Fin.snoc p.1 p.2
      have hglue_meas : Measurable glue := measurable_pi_iff.mpr fun j ↦ by
        refine Fin.lastCases ?_ (fun i ↦ ?_) j
        · simp only [glue, Fin.snoc_last]; exact measurable_snd
        · simp only [glue, Fin.snoc_castSucc]; exact (measurable_pi_apply i).comp measurable_fst
      have hcomp₁ : glue ∘ f₁ = fun ω (j : Fin (n + 1)) ↦ countingJumpTime (M₁ ω) j := by
        ext ω j; refine Fin.lastCases ?_ (fun i ↦ ?_) j <;> simp [glue, f₁]
      have hcomp₂ : glue ∘ f₂ = fun ω (j : Fin (n + 1)) ↦ countingJumpTime (M₂ ω) j := by
        ext ω j; refine Fin.lastCases ?_ (fun i ↦ ?_) j <;> simp [glue, f₂]
      rw [← hcomp₁, ← hcomp₂, ← Measure.map_map hglue_meas hf₁, ← Measure.map_map hglue_meas hf₂,
        hprod_eq]
  let μ₁ := P₁.map (fun ω k ↦ countingJumpTime (M₁ ω) k)
  let μ₂ := P₂.map (fun ω k ↦ countingJumpTime (M₂ ω) k)
  have hT₁_meas : Measurable (fun ω k ↦ countingJumpTime (M₁ ω) k) :=
    measurable_pi_iff.mpr hM₁_meas
  have hT₂_meas : Measurable (fun ω k ↦ countingJumpTime (M₂ ω) k) :=
    measurable_pi_iff.mpr hM₂_meas
  have : IsProbabilityMeasure μ₁ :=
    (Measure.isProbabilityMeasure_map_iff hT₁_meas.aemeasurable).mpr inferInstance
  have hfin_eq (I : Finset ℕ) : μ₁.map I.restrict = μ₂.map I.restrict := by
    let N := I.sup id + 1
    let projI : (Fin N → ℝ≥0∞) → (∀ i : I, ℝ≥0∞) :=
      fun v i ↦ v ⟨i.val, Nat.lt_succ_of_le (I.le_sup (f := id) i.property)⟩
    have hprojI : Measurable projI := measurable_pi_iff.mpr fun _ ↦ measurable_pi_apply _
    have hc₁ : I.restrict ∘ (fun ω k ↦ countingJumpTime (M₁ ω) k) =
        projI ∘ (fun ω (j : Fin N) ↦ countingJumpTime (M₁ ω) j) := rfl
    have hc₂ : I.restrict ∘ (fun ω k ↦ countingJumpTime (M₂ ω) k) =
        projI ∘ (fun ω (j : Fin N) ↦ countingJumpTime (M₂ ω) j) := rfl
    dsimp only [μ₁, μ₂]
    rw [Measure.map_map (Finset.measurable_restrict I) hT₁_meas, hc₁,
      ← Measure.map_map hprojI (measurable_pi_iff.mpr fun j ↦ hM₁_meas j), hprefix N,
      Measure.map_map hprojI (measurable_pi_iff.mpr fun j ↦ hM₂_meas j), ← hc₂,
      ← Measure.map_map (Finset.measurable_restrict I) hT₂_meas]
  have (I : Finset ℕ) : IsFiniteMeasure (μ₁.map I.restrict) :=
    Measure.isFiniteMeasure_map μ₁ I.restrict
  exact IsProjectiveLimit.unique (P := fun I ↦ μ₁.map I.restrict) (fun _ ↦ rfl)
    (fun I ↦ (hfin_eq I).symm)

/-- **Inter-arrival uniqueness in law for orderly counting measures on `(0, ∞)`.** Under the
hypotheses of `map_countingJumpTime_eq_of_history_intensity`, the restricted random measures
`(M₁ ·).restrict (Ioi 0)` and `(M₂ ·).restrict (Ioi 0)` have the exact same law on `Measure ℝ`. -/
theorem map_restrict_Ioi_eq_of_history_intensity
    {Ω₁ Ω₂ : Type*} {m₁ : MeasurableSpace Ω₁} {m₂ : MeasurableSpace Ω₂}
    {P₁ : Measure Ω₁} {P₂ : Measure Ω₂} [IsProbabilityMeasure P₁] [IsProbabilityMeasure P₂]
    {ℱ₁ : Filtration ℝ m₁} {ℱ₂ : Filtration ℝ m₂}
    {M₁ : Ω₁ → Measure ℝ} {M₂ : Ω₂ → Measure ℝ}
    {H₁ lam₁ : ℝ → Ω₁ → ℝ} {H₂ lam₂ : ℝ → Ω₂ → ℝ}
    {Λ : (n : ℕ) → ℝ → (Fin n → ℝ≥0∞) → ℝ}
    (hord₁ : IsOrderlyCountingMeasure M₁ P₁) (hord₂ : IsOrderlyCountingMeasure M₂ P₂)
    (hM₁_adap : ∀ s ≥ 0, Measurable[ℱ₁ s] (fun ω ↦ M₁ ω (Ioc 0 s)))
    (hM₂_adap : ∀ s ≥ 0, Measurable[ℱ₂ s] (fun ω ↦ M₂ ω (Ioc 0 s)))
    (hH₁ : ∀ t ≥ 0, ∀ᵐ ω ∂P₁, H₁ t ω = (M₁ ω).real (Ioc 0 t))
    (hH₂ : ∀ t ≥ 0, ∀ᵐ ω ∂P₂, H₂ t ω = (M₂ ω).real (Ioc 0 t))
    (hint₁ : IsStochasticIntensity ℱ₁ P₁ H₁ lam₁)
    (hint₂ : IsStochasticIntensity ℱ₂ P₂ H₂ lam₂)
    (hΛ_meas : ∀ n, Measurable (fun p : ℝ × (Fin n → ℝ≥0∞) ↦ Λ n p.1 p.2))
    (hΛ_nn : ∀ n t v, 0 ≤ t → 0 ≤ Λ n t v)
    (hΛ_loc : ∀ n v T, 0 ≤ T → IntegrableOn (fun u ↦ Λ n u v) (Ioc 0 T))
    (hagree₁ : ∀ n : ℕ, ∀ᵐ ω ∂P₁, ∀ a b, 0 ≤ a → a ≤ b →
      (M₁ ω).real (Ioc 0 a) = n → (M₁ ω).real (Ioc 0 b) = n →
      ∫ u in Ioc a b, lam₁ u ω = ∫ u in Ioc a b, Λ n u (fun j ↦ countingJumpTime (M₁ ω) j))
    (hagree₂ : ∀ n : ℕ, ∀ᵐ ω ∂P₂, ∀ a b, 0 ≤ a → a ≤ b →
      (M₂ ω).real (Ioc 0 a) = n → (M₂ ω).real (Ioc 0 b) = n →
      ∫ u in Ioc a b, lam₂ u ω = ∫ u in Ioc a b, Λ n u (fun j ↦ countingJumpTime (M₂ ω) j)) :
    P₁.map (fun ω ↦ (M₁ ω).restrict (Ioi 0)) =
      P₂.map (fun ω ↦ (M₂ ω).restrict (Ioi 0)) := by
  have hjump_eq := map_countingJumpTime_eq_of_history_intensity hord₁ hord₂ hM₁_adap hM₂_adap
    hH₁ hH₂ hint₁ hint₂ hΛ_meas hΛ_nn hΛ_loc hagree₁ hagree₂
  have hT₁_meas : Measurable (fun ω k ↦ countingJumpTime (M₁ ω) k) :=
    measurable_pi_iff.mpr (measurable_countingJumpTime_of_adapted hM₁_adap)
  have hT₂_meas : Measurable (fun ω k ↦ countingJumpTime (M₂ ω) k) :=
    measurable_pi_iff.mpr (measurable_countingJumpTime_of_adapted hM₂_adap)
  have hae₁ : (fun ω ↦ (M₁ ω).restrict (Ioi 0)) =ᵐ[P₁]
      (measureOfJumpTimes ∘ fun ω k ↦ countingJumpTime (M₁ ω) k) :=
    hord₁.ae_restrict_Ioi_eq_sum_dirac
  have hae₂ : (fun ω ↦ (M₂ ω).restrict (Ioi 0)) =ᵐ[P₂]
      (measureOfJumpTimes ∘ fun ω k ↦ countingJumpTime (M₂ ω) k) :=
    hord₂.ae_restrict_Ioi_eq_sum_dirac
  rw [Measure.map_congr hae₁, Measure.map_congr hae₂,
    ← Measure.map_map measurable_measureOfJumpTimes hT₁_meas,
    ← Measure.map_map measurable_measureOfJumpTimes hT₂_meas, hjump_eq]

end UniquenessInLaw

/-! ### Inhomogeneous and Homogeneous Linear Hawkes Specialization -/

section LinearHawkes

/-- Canonical history-intensity family `Λ_n(t, v)` of a linear Hawkes process with baseline rate
`μ : ℝ → ℝ` and excitation kernel `φ : ℝ → ℝ`: `max (μ t) 0` plus the sum of
`max (φ (t - (v j).toReal)) 0` over prior jumps `0 < (v j).toReal < t`. -/
def hawkesHistoryIntensity (μ φ : ℝ → ℝ) (n : ℕ) (t : ℝ) (v : Fin n → ℝ≥0∞) : ℝ :=
  max (μ t) 0 + ∑ j : Fin n,
    if 0 < (v j).toReal ∧ (v j).toReal < t then max (φ (t - (v j).toReal)) 0 else 0

/-- Defining equation for `hawkesHistoryIntensity`. -/
theorem hawkesHistoryIntensity_def (μ φ : ℝ → ℝ) (n : ℕ) (t : ℝ) (v : Fin n → ℝ≥0∞) :
    hawkesHistoryIntensity μ φ n t v = max (μ t) 0 + ∑ j : Fin n,
      if 0 < (v j).toReal ∧ (v j).toReal < t then max (φ (t - (v j).toReal)) 0 else 0 := rfl

private lemma measurable_hawkesHistoryIntensity {μ φ : ℝ → ℝ}
    (hμ : Measurable μ) (hφ : Measurable φ) (n : ℕ) :
    Measurable (fun p : ℝ × (Fin n → ℝ≥0∞) ↦ hawkesHistoryIntensity μ φ n p.1 p.2) := by
  refine ((hμ.comp measurable_fst).max measurable_const).add (Finset.measurable_sum _ fun j _ ↦ ?_)
  have hj : Measurable (fun p : ℝ × (Fin n → ℝ≥0∞) ↦ (p.2 j).toReal) :=
    ((measurable_pi_apply j).comp measurable_snd).ennreal_toReal
  exact Measurable.ite
    ((measurableSet_lt measurable_const hj).inter (measurableSet_lt hj measurable_fst))
    ((hφ.comp (measurable_fst.sub hj)).max measurable_const) measurable_const

private lemma hawkesHistoryIntensity_nonneg (μ φ : ℝ → ℝ) (n : ℕ) (t : ℝ) (v : Fin n → ℝ≥0∞) :
    0 ≤ hawkesHistoryIntensity μ φ n t v := by
  refine add_nonneg (le_max_right _ _) (Finset.sum_nonneg fun j _ ↦ ?_)
  split_ifs <;> positivity

private lemma integrableOn_hawkesHistoryIntensity {μ φ : ℝ → ℝ}
    (hμ_nn : ∀ t ≥ 0, 0 ≤ μ t) (hφ_nn : ∀ t ≥ 0, 0 ≤ φ t)
    (hμ_loc : ∀ T ≥ 0, IntegrableOn μ (Ioc 0 T))
    (hφ_loc : ∀ T ≥ 0, IntegrableOn φ (Ioc 0 T))
    (n : ℕ) (v : Fin n → ℝ≥0∞) {T : ℝ} (hT : 0 ≤ T) :
    IntegrableOn (fun u ↦ hawkesHistoryIntensity μ φ n u v) (Ioc 0 T) := by
  have hbase : IntegrableOn (fun u ↦ max (μ u) 0) (Ioc 0 T) :=
    (hμ_loc T hT).congr_fun (fun u hu ↦ (max_eq_left (hμ_nn u hu.1.le)).symm) measurableSet_Ioc
  refine hbase.add (integrable_finsetSum Finset.univ fun j _ ↦ ?_)
  let τ : ℝ := (v j).toReal
  by_cases hτ : 0 < τ ∧ τ < T
  · let g : ℝ → ℝ := (Ioc 0 (T - τ)).indicator φ
    have hg_int : Integrable g volume :=
      (integrable_indicator_iff measurableSet_Ioc).mpr (hφ_loc (T - τ) (sub_nonneg.mpr hτ.2.le))
    have hshift : IntegrableOn (fun u ↦ g (u - τ)) (Ioc 0 T) :=
      (hg_int.comp_sub_right τ).integrableOn
    refine hshift.congr_fun (fun u hu ↦ ?_) measurableSet_Ioc
    by_cases hlt : τ < u
    · have hmem : u - τ ∈ Ioc 0 (T - τ) := ⟨sub_pos.mpr hlt, sub_le_sub_right hu.2 τ⟩
      simp [g, τ, hτ.1, hlt, indicator_of_mem hmem, max_eq_left (hφ_nn (u - τ) hmem.1.le)]
    · have hnot : u - τ ∉ Ioc 0 (T - τ) := fun hm ↦ hlt (sub_pos.mp hm.1)
      dsimp only [g]; rw [indicator_of_notMem hnot]; simp [τ, hlt]
  · refine (integrableOn_zero (s := Ioc 0 T)).congr_fun (fun u hu ↦ ?_) measurableSet_Ioc
    have hfalse : ¬ (0 < τ ∧ τ < u) := fun h ↦ hτ ⟨h.1, h.2.trans_le hu.2⟩
    simp [τ, hfalse]

private lemma restrict_Ioo_eq_sum_range_dirac {ν : Measure ℝ}
    (hint : (ν.restrict (Ioi 0)).IsIntegerValued)
    (hfin : ∀ T ≥ 0, ν (Ioc 0 T) < ∞) {u T : ℝ} (hu : u ∈ Ioc 0 T) :
    ν.restrict (Ioo 0 u) = ∑ k ∈ Finset.range ⌊ν.real (Ioc 0 T)⌋₊,
      if (countingJumpTime ν k).toReal < u then
        Measure.dirac (countingJumpTime ν k).toReal
      else 0 := by
  let m : ℕ := ⌊ν.real (Ioc 0 T)⌋₊
  have hT0 : 0 ≤ T := hu.1.le.trans hu.2
  have hm_eq : ν.real (Ioc 0 T) = (m : ℝ) := by
    obtain ⟨k, _, hk⟩ := orderly_count_nat hint hfin hT0
    rw [hk]; simp [m, hk]
  have hres : ν.restrict (Ioo 0 u) = (ν.restrict (Ioi 0)).restrict (Ioo 0 u) := by
    rw [Measure.restrict_restrict measurableSet_Ioo,
      inter_eq_self_of_subset_left Ioo_subset_Ioi_self]
  rw [hres, restrict_Ioi_eq_sum_dirac_countingJumpTime hint hfin]
  ext S hS
  rw [Measure.restrict_apply hS, Measure.sum_apply _ (hS.inter measurableSet_Ioo),
    FunLike.coe_sum, Finset.sum_apply]
  have hzero (k : ℕ) (hk : k ∉ Finset.range m) :
      (if countingJumpTime ν k ≠ ∞ then Measure.dirac (countingJumpTime ν k).toReal else 0)
        (S ∩ Ioo 0 u) = 0 := by
    have hmk : m ≤ k := not_lt.mp (Finset.mem_range.not.mp hk)
    split_ifs with hfk
    · have hgt : ENNReal.ofReal T < countingJumpTime ν k :=
        ((orderly_count_le_iff_lt hint hfin m hT0).mp (by linarith [hm_eq])).trans_le
          (monotone_countingJumpTime ν hmk)
      have hT_lt : T < (countingJumpTime ν k).toReal := by
        rw [← ENNReal.toReal_ofReal hT0]
        exact (ENNReal.toReal_lt_toReal ENNReal.ofReal_ne_top hfk).mpr hgt
      have hnot : (countingJumpTime ν k).toReal ∉ S ∩ Ioo 0 u := fun hm ↦
        (hm.2.2.trans_le hu.2).not_gt hT_lt
      simp [Measure.dirac_apply' _ (hS.inter measurableSet_Ioo), hnot]
    · simp
  rw [tsum_eq_sum hzero]
  refine Finset.sum_congr rfl fun k hk ↦ ?_
  have hkm : k < m := Finset.mem_range.mp hk
  have hle_T : countingJumpTime ν k ≤ ENNReal.ofReal T := by
    rw [countingJumpTime_le_ofReal_iff_measureReal hfin k hT0, hm_eq]; exact_mod_cast hkm
  have hfk : countingJumpTime ν k ≠ ∞ := ne_top_of_le_ne_top ENNReal.ofReal_ne_top hle_T
  have hpos_k : 0 < (countingJumpTime ν k).toReal :=
    ENNReal.toReal_pos (countingJumpTime_pos hfin k).ne' hfk
  by_cases hlt : (countingJumpTime ν k).toReal < u
  · simp only [hfk, ne_eq, not_false_eq_true, ite_true, hlt,
      Measure.dirac_apply' _ (hS.inter measurableSet_Ioo), Measure.dirac_apply' _ hS]
    by_cases hxS : (countingJumpTime ν k).toReal ∈ S <;> simp [hxS, hpos_k, hlt]
  · have hnot : (countingJumpTime ν k).toReal ∉ S ∩ Ioo 0 u := fun hm ↦ hlt hm.2.2
    simp [hfk, hlt, Measure.dirac_apply' _ (hS.inter measurableSet_Ioo), hnot]

private lemma integral_Ioo_eq_sum_range {ν : Measure ℝ}
    (hint : (ν.restrict (Ioi 0)).IsIntegerValued)
    (hfin : ∀ T ≥ 0, ν (Ioc 0 T) < ∞) (φ : ℝ → ℝ) {u T : ℝ} (hu : u ∈ Ioc 0 T) :
    ∫ s in Ioo 0 u, φ (u - s) ∂ν = ∑ k ∈ Finset.range ⌊ν.real (Ioc 0 T)⌋₊,
      if (countingJumpTime ν k).toReal < u then
        φ (u - (countingJumpTime ν k).toReal)
      else 0 := by
  rw [restrict_Ioo_eq_sum_range_dirac hint hfin hu,
    integral_finsetSum_measure fun k _ ↦ by split_ifs <;> simp [integrable_dirac]]
  refine Finset.sum_congr rfl fun k _ ↦ ?_
  split_ifs <;> simp [integral_dirac]

private lemma hawkes_agree_of_ae {Ω : Type*} {m : MeasurableSpace Ω} {P : Measure Ω}
    {M : Ω → Measure ℝ} {lam : ℝ → Ω → ℝ} {μ φ : ℝ → ℝ}
    (hord : IsOrderlyCountingMeasure M P)
    (hμ_nn : ∀ t ≥ 0, 0 ≤ μ t) (hφ_nn : ∀ t ≥ 0, 0 ≤ φ t)
    (hlam : ∀ᵐ ω ∂P, ∀ t ≥ 0, lam t ω = μ t + ∫ s in Ioo 0 t, φ (t - s) ∂(M ω)) (n : ℕ) :
    ∀ᵐ ω ∂P, ∀ a b, 0 ≤ a → a ≤ b →
      (M ω).real (Ioc 0 a) = n → (M ω).real (Ioc 0 b) = n →
      ∫ u in Ioc a b, lam u ω =
        ∫ u in Ioc a b, hawkesHistoryIntensity μ φ n u (fun j ↦ countingJumpTime (M ω) j) := by
  filter_upwards [hord.ae_isIntegerValued, hord.ae_Ioc_lt_top, hlam]
    with ω hint_ω hfin_ω hlam_ω a b ha _ hca hcb
  refine setIntegral_congr_fun measurableSet_Ioc fun u hu ↦ ?_
  have hu0 : 0 < u := ha.trans_lt hu.1
  have hub : u ∈ Ioc 0 b := ⟨hu0, hu.2⟩
  have hfloor : ⌊(M ω).real (Ioc 0 b)⌋₊ = n := by rw [hcb, Nat.floor_natCast]
  rw [hlam_ω u hu0.le, integral_Ioo_eq_sum_range hint_ω hfin_ω φ hub, hfloor,
    ← Fin.sum_univ_eq_sum_range, hawkesHistoryIntensity_def, max_eq_left (hμ_nn u hu0.le)]
  congr 1; refine Finset.sum_congr rfl fun j _ ↦ ?_
  have hle_a : countingJumpTime (M ω) j ≤ ENNReal.ofReal a := by
    rw [countingJumpTime_le_ofReal_iff_measureReal hfin_ω j ha, hca]; exact_mod_cast j.isLt
  have hfj : countingJumpTime (M ω) j ≠ ∞ := ne_top_of_le_ne_top ENNReal.ofReal_ne_top hle_a
  have hpos_j : 0 < (countingJumpTime (M ω) j).toReal :=
    ENNReal.toReal_pos (countingJumpTime_pos hfin_ω j).ne' hfj
  have hlt_u : (countingJumpTime (M ω) j).toReal < u :=
    ((ENNReal.toReal_le_toReal hfj ENNReal.ofReal_ne_top).mpr hle_a |>.trans_eq
      (ENNReal.toReal_ofReal ha)).trans_lt hu.1
  simp [hpos_j, hlt_u, max_eq_left (hφ_nn _ (sub_pos.mpr hlt_u).le)]

/-- **Inter-arrival uniqueness in law for inhomogeneous linear Hawkes processes.** On any two
filtered probability spaces `(Ω₁, ℱ₁, P₁)` and `(Ω₂, ℱ₂, P₂)`, if `M₁` and `M₂` are orderly
adapted counting measures whose `(ℱᵢ, Pᵢ)`-stochastic intensities satisfy
`lamᵢ t ω = μ t + ∫ s in Ioo 0 t, φ (t - s) ∂(Mᵢ ω)` `Pᵢ`-a.s. for all `t ≥ 0` (with non-negative
measurable locally integrable `μ, φ`), then their jump-time sequences have the exact same law on
`ℕ → ℝ≥0∞`. -/
theorem map_countingJumpTime_eq_of_linear_hawkes
    {Ω₁ Ω₂ : Type*} {m₁ : MeasurableSpace Ω₁} {m₂ : MeasurableSpace Ω₂}
    {P₁ : Measure Ω₁} {P₂ : Measure Ω₂} [IsProbabilityMeasure P₁] [IsProbabilityMeasure P₂]
    {ℱ₁ : Filtration ℝ m₁} {ℱ₂ : Filtration ℝ m₂}
    {M₁ : Ω₁ → Measure ℝ} {M₂ : Ω₂ → Measure ℝ}
    {H₁ lam₁ : ℝ → Ω₁ → ℝ} {H₂ lam₂ : ℝ → Ω₂ → ℝ} {μ φ : ℝ → ℝ}
    (hord₁ : IsOrderlyCountingMeasure M₁ P₁) (hord₂ : IsOrderlyCountingMeasure M₂ P₂)
    (hM₁_adap : ∀ s ≥ 0, Measurable[ℱ₁ s] (fun ω ↦ M₁ ω (Ioc 0 s)))
    (hM₂_adap : ∀ s ≥ 0, Measurable[ℱ₂ s] (fun ω ↦ M₂ ω (Ioc 0 s)))
    (hH₁ : ∀ t ≥ 0, ∀ᵐ ω ∂P₁, H₁ t ω = (M₁ ω).real (Ioc 0 t))
    (hH₂ : ∀ t ≥ 0, ∀ᵐ ω ∂P₂, H₂ t ω = (M₂ ω).real (Ioc 0 t))
    (hint₁ : IsStochasticIntensity ℱ₁ P₁ H₁ lam₁)
    (hint₂ : IsStochasticIntensity ℱ₂ P₂ H₂ lam₂)
    (hμ_meas : Measurable μ) (hφ_meas : Measurable φ)
    (hμ_nn : ∀ t ≥ 0, 0 ≤ μ t) (hφ_nn : ∀ t ≥ 0, 0 ≤ φ t)
    (hμ_loc : ∀ T ≥ 0, IntegrableOn μ (Ioc 0 T))
    (hφ_loc : ∀ T ≥ 0, IntegrableOn φ (Ioc 0 T))
    (hlam₁ : ∀ᵐ ω ∂P₁, ∀ t ≥ 0, lam₁ t ω = μ t + ∫ s in Ioo 0 t, φ (t - s) ∂(M₁ ω))
    (hlam₂ : ∀ᵐ ω ∂P₂, ∀ t ≥ 0, lam₂ t ω = μ t + ∫ s in Ioo 0 t, φ (t - s) ∂(M₂ ω)) :
    P₁.map (fun ω k ↦ countingJumpTime (M₁ ω) k) =
      P₂.map (fun ω k ↦ countingJumpTime (M₂ ω) k) :=
  map_countingJumpTime_eq_of_history_intensity hord₁ hord₂ hM₁_adap hM₂_adap hH₁ hH₂ hint₁ hint₂
    (measurable_hawkesHistoryIntensity hμ_meas hφ_meas)
    (fun n t v _ ↦ hawkesHistoryIntensity_nonneg μ φ n t v)
    (fun n v _ hT ↦ integrableOn_hawkesHistoryIntensity hμ_nn hφ_nn hμ_loc hφ_loc n v hT)
    (hawkes_agree_of_ae hord₁ hμ_nn hφ_nn hlam₁)
    (hawkes_agree_of_ae hord₂ hμ_nn hφ_nn hlam₂)

/-- **Uniqueness in law of the random counting measure on `(0, ∞)` for inhomogeneous linear Hawkes
processes.** Under the hypotheses of `map_countingJumpTime_eq_of_linear_hawkes`,
`(M₁ ·).restrict (Ioi 0)` and `(M₂ ·).restrict (Ioi 0)` have the exact same law on `Measure ℝ`. -/
theorem map_restrict_Ioi_eq_of_linear_hawkes
    {Ω₁ Ω₂ : Type*} {m₁ : MeasurableSpace Ω₁} {m₂ : MeasurableSpace Ω₂}
    {P₁ : Measure Ω₁} {P₂ : Measure Ω₂} [IsProbabilityMeasure P₁] [IsProbabilityMeasure P₂]
    {ℱ₁ : Filtration ℝ m₁} {ℱ₂ : Filtration ℝ m₂}
    {M₁ : Ω₁ → Measure ℝ} {M₂ : Ω₂ → Measure ℝ}
    {H₁ lam₁ : ℝ → Ω₁ → ℝ} {H₂ lam₂ : ℝ → Ω₂ → ℝ} {μ φ : ℝ → ℝ}
    (hord₁ : IsOrderlyCountingMeasure M₁ P₁) (hord₂ : IsOrderlyCountingMeasure M₂ P₂)
    (hM₁_adap : ∀ s ≥ 0, Measurable[ℱ₁ s] (fun ω ↦ M₁ ω (Ioc 0 s)))
    (hM₂_adap : ∀ s ≥ 0, Measurable[ℱ₂ s] (fun ω ↦ M₂ ω (Ioc 0 s)))
    (hH₁ : ∀ t ≥ 0, ∀ᵐ ω ∂P₁, H₁ t ω = (M₁ ω).real (Ioc 0 t))
    (hH₂ : ∀ t ≥ 0, ∀ᵐ ω ∂P₂, H₂ t ω = (M₂ ω).real (Ioc 0 t))
    (hint₁ : IsStochasticIntensity ℱ₁ P₁ H₁ lam₁)
    (hint₂ : IsStochasticIntensity ℱ₂ P₂ H₂ lam₂)
    (hμ_meas : Measurable μ) (hφ_meas : Measurable φ)
    (hμ_nn : ∀ t ≥ 0, 0 ≤ μ t) (hφ_nn : ∀ t ≥ 0, 0 ≤ φ t)
    (hμ_loc : ∀ T ≥ 0, IntegrableOn μ (Ioc 0 T))
    (hφ_loc : ∀ T ≥ 0, IntegrableOn φ (Ioc 0 T))
    (hlam₁ : ∀ᵐ ω ∂P₁, ∀ t ≥ 0, lam₁ t ω = μ t + ∫ s in Ioo 0 t, φ (t - s) ∂(M₁ ω))
    (hlam₂ : ∀ᵐ ω ∂P₂, ∀ t ≥ 0, lam₂ t ω = μ t + ∫ s in Ioo 0 t, φ (t - s) ∂(M₂ ω)) :
    P₁.map (fun ω ↦ (M₁ ω).restrict (Ioi 0)) =
      P₂.map (fun ω ↦ (M₂ ω).restrict (Ioi 0)) :=
  map_restrict_Ioi_eq_of_history_intensity hord₁ hord₂ hM₁_adap hM₂_adap hH₁ hH₂ hint₁ hint₂
    (measurable_hawkesHistoryIntensity hμ_meas hφ_meas)
    (fun n t v _ ↦ hawkesHistoryIntensity_nonneg μ φ n t v)
    (fun n v _ hT ↦ integrableOn_hawkesHistoryIntensity hμ_nn hφ_nn hμ_loc hφ_loc n v hT)
    (hawkes_agree_of_ae hord₁ hμ_nn hφ_nn hlam₁)
    (hawkes_agree_of_ae hord₂ hμ_nn hφ_nn hlam₂)

/-- **Homogeneous linear Hawkes specialization** with constant baseline `μ₀ ≥ 0` and excitation
kernel `φ` integrable on `[0, ∞)`: `(M₁ ·).restrict (Ioi 0)` and `(M₂ ·).restrict (Ioi 0)` have
the exact same law on `Measure ℝ`. -/
theorem map_restrict_Ioi_eq_of_homogeneous_linear_hawkes
    {Ω₁ Ω₂ : Type*} {m₁ : MeasurableSpace Ω₁} {m₂ : MeasurableSpace Ω₂}
    {P₁ : Measure Ω₁} {P₂ : Measure Ω₂} [IsProbabilityMeasure P₁] [IsProbabilityMeasure P₂]
    {ℱ₁ : Filtration ℝ m₁} {ℱ₂ : Filtration ℝ m₂}
    {M₁ : Ω₁ → Measure ℝ} {M₂ : Ω₂ → Measure ℝ}
    {H₁ lam₁ : ℝ → Ω₁ → ℝ} {H₂ lam₂ : ℝ → Ω₂ → ℝ} {μ₀ : ℝ} {φ : ℝ → ℝ}
    (hord₁ : IsOrderlyCountingMeasure M₁ P₁) (hord₂ : IsOrderlyCountingMeasure M₂ P₂)
    (hM₁_adap : ∀ s ≥ 0, Measurable[ℱ₁ s] (fun ω ↦ M₁ ω (Ioc 0 s)))
    (hM₂_adap : ∀ s ≥ 0, Measurable[ℱ₂ s] (fun ω ↦ M₂ ω (Ioc 0 s)))
    (hH₁ : ∀ t ≥ 0, ∀ᵐ ω ∂P₁, H₁ t ω = (M₁ ω).real (Ioc 0 t))
    (hH₂ : ∀ t ≥ 0, ∀ᵐ ω ∂P₂, H₂ t ω = (M₂ ω).real (Ioc 0 t))
    (hint₁ : IsStochasticIntensity ℱ₁ P₁ H₁ lam₁)
    (hint₂ : IsStochasticIntensity ℱ₂ P₂ H₂ lam₂)
    (hμ₀ : 0 ≤ μ₀) (hφ_meas : Measurable φ) (hφ_nn : ∀ t ≥ 0, 0 ≤ φ t)
    (hφ_int : IntegrableOn φ (Ici 0))
    (hlam₁ : ∀ᵐ ω ∂P₁, ∀ t ≥ 0, lam₁ t ω = μ₀ + ∫ s in Ioo 0 t, φ (t - s) ∂(M₁ ω))
    (hlam₂ : ∀ᵐ ω ∂P₂, ∀ t ≥ 0, lam₂ t ω = μ₀ + ∫ s in Ioo 0 t, φ (t - s) ∂(M₂ ω)) :
    P₁.map (fun ω ↦ (M₁ ω).restrict (Ioi 0)) =
      P₂.map (fun ω ↦ (M₂ ω).restrict (Ioi 0)) :=
  map_restrict_Ioi_eq_of_linear_hawkes hord₁ hord₂ hM₁_adap hM₂_adap hH₁ hH₂ hint₁ hint₂
    measurable_const hφ_meas (fun _ _ ↦ hμ₀) hφ_nn
    (fun _ _ ↦ integrableOn_const measure_Ioc_lt_top.ne)
    (fun _ _ ↦ hφ_int.mono_set (Ioc_subset_Ioi_self.trans Ioi_subset_Ici_self)) hlam₁ hlam₂

private def hawkesIntegratedFunctional (μ φ : ℝ → ℝ) (T : ℝ) (v : ℕ → ℝ≥0∞) : ℝ :=
  if T ≤ 0 then 0
  else ∫ t in Ioc 0 T, (max (μ t) 0 +
    (∑' k : ℕ, ENNReal.ofReal (if v k ≠ ∞ ∧ 0 < (v k).toReal ∧ (v k).toReal < t then
      max (φ (t - (v k).toReal)) 0 else 0)).toReal)

private lemma measurable_hawkesIntegratedFunctional {μ φ : ℝ → ℝ}
    (hμ : Measurable μ) (hφ : Measurable φ) (T : ℝ) :
    Measurable (hawkesIntegratedFunctional μ φ T) := by
  unfold hawkesIntegratedFunctional
  split_ifs with hT
  · exact measurable_const
  · let g : (ℕ → ℝ≥0∞) → ℝ → ℝ := fun v t ↦ max (μ t) 0 +
      (∑' k : ℕ, ENNReal.ofReal (if v k ≠ ∞ ∧ 0 < (v k).toReal ∧ (v k).toReal < t then
        max (φ (t - (v k).toReal)) 0 else 0)).toReal
    have hg : Measurable (uncurry g) := by
      refine ((hμ.comp measurable_snd).max measurable_const).add
        (Measurable.ennreal_toReal (Measurable.tsum fun k ↦ ?_))
      have hvk : Measurable (fun p : (ℕ → ℝ≥0∞) × ℝ ↦ p.1 k) :=
        (measurable_pi_apply k).comp measurable_fst
      have htr : Measurable (fun p : (ℕ → ℝ≥0∞) × ℝ ↦ (p.1 k).toReal) := hvk.ennreal_toReal
      have hcond : MeasurableSet
          {p : (ℕ → ℝ≥0∞) × ℝ | p.1 k ≠ ∞ ∧ 0 < (p.1 k).toReal ∧ (p.1 k).toReal < p.2} :=
        ((measurableSet_eq_fun hvk measurable_const).compl).inter
          ((measurableSet_lt measurable_const htr).inter (measurableSet_lt htr measurable_snd))
      exact (Measurable.ite hcond ((hφ.comp (measurable_snd.sub htr)).max measurable_const)
        measurable_const).ennreal_ofReal
    exact (hg.stronglyMeasurable.integral_prod_right
      (ν := volume.restrict (Ioc 0 T))).measurable

private lemma integratedIntensity_ae_eq_hawkesIntegratedFunctional
    {Ω : Type*} {m : MeasurableSpace Ω} {P : Measure Ω}
    {M : Ω → Measure ℝ} {lam : ℝ → Ω → ℝ} {μ φ : ℝ → ℝ}
    (hord : IsOrderlyCountingMeasure M P)
    (hμ_nn : ∀ t ≥ 0, 0 ≤ μ t) (hφ_nn : ∀ t ≥ 0, 0 ≤ φ t)
    (hlam : ∀ᵐ ω ∂P, ∀ t ≥ 0, lam t ω = μ t + ∫ s in Ioo 0 t, φ (t - s) ∂(M ω)) (T : ℝ) :
    integratedIntensity lam T =ᵐ[P]
      (hawkesIntegratedFunctional μ φ T ∘ fun ω k ↦ countingJumpTime (M ω) k) := by
  rcases le_or_gt T 0 with hT | hT
  · refine Eventually.of_forall fun ω ↦ ?_
    rw [integratedIntensity_eq_zero_of_nonpos lam hT ω]
    simp [hawkesIntegratedFunctional, hT]
  · filter_upwards [hord.ae_isIntegerValued, hord.ae_Ioc_lt_top, hlam]
      with ω hint_ω hfin_ω hlam_ω
    rw [integratedIntensity_apply]
    simp only [Function.comp_apply, hawkesIntegratedFunctional, not_le.mpr hT, ite_false]
    refine setIntegral_congr_fun measurableSet_Ioc fun t ht ↦ ?_
    rw [hlam_ω t ht.1.le, integral_Ioo_eq_sum_range hint_ω hfin_ω φ ht,
      max_eq_left (hμ_nn t ht.1.le)]
    congr 1
    let m₀ : ℕ := ⌊(M ω).real (Ioc 0 T)⌋₊
    have hm_eq : (M ω).real (Ioc 0 T) = (m₀ : ℝ) := by
      obtain ⟨k, _, hk⟩ := orderly_count_nat hint_ω hfin_ω hT.le
      rw [hk]; simp [m₀, hk]
    have hzero (k : ℕ) (hk : k ∉ Finset.range m₀) :
        ENNReal.ofReal (if countingJumpTime (M ω) k ≠ ∞ ∧
            0 < (countingJumpTime (M ω) k).toReal ∧ (countingJumpTime (M ω) k).toReal < t then
          max (φ (t - (countingJumpTime (M ω) k).toReal)) 0 else 0) = 0 := by
      have hmk : m₀ ≤ k := not_lt.mp (Finset.mem_range.not.mp hk)
      by_cases hfk : countingJumpTime (M ω) k ≠ ∞
      · have hgt : ENNReal.ofReal T < countingJumpTime (M ω) k :=
          ((orderly_count_le_iff_lt hint_ω hfin_ω m₀ hT.le).mp (by linarith [hm_eq])).trans_le
            (monotone_countingJumpTime (M ω) hmk)
        have hT_lt : T < (countingJumpTime (M ω) k).toReal := by
          rw [← ENNReal.toReal_ofReal hT.le]
          exact (ENNReal.toReal_lt_toReal ENNReal.ofReal_ne_top hfk).mpr hgt
        have hfalse : ¬ (countingJumpTime (M ω) k ≠ ∞ ∧
            0 < (countingJumpTime (M ω) k).toReal ∧ (countingJumpTime (M ω) k).toReal < t) :=
          fun h ↦ (h.2.2.trans_le ht.2).not_gt hT_lt
        simp [hfalse]
      · simp [hfk]
    rw [tsum_eq_sum hzero, ENNReal.toReal_sum (fun _ _ ↦ ENNReal.ofReal_ne_top)]
    refine Finset.sum_congr rfl fun k hk ↦ ?_
    have hkm : k < m₀ := Finset.mem_range.mp hk
    have hle_T : countingJumpTime (M ω) k ≤ ENNReal.ofReal T := by
      rw [countingJumpTime_le_ofReal_iff_measureReal hfin_ω k hT.le, hm_eq]; exact_mod_cast hkm
    have hfk : countingJumpTime (M ω) k ≠ ∞ := ne_top_of_le_ne_top ENNReal.ofReal_ne_top hle_T
    have hpos_k : 0 < (countingJumpTime (M ω) k).toReal :=
      ENNReal.toReal_pos (countingJumpTime_pos hfin_ω k).ne' hfk
    by_cases hlt : (countingJumpTime (M ω) k).toReal < t
    · have hnn : 0 ≤ φ (t - (countingJumpTime (M ω) k).toReal) := hφ_nn _ (sub_pos.mpr hlt).le
      simp [hfk, hpos_k, hlt, max_eq_left hnn, ENNReal.toReal_ofReal hnn]
    · simp [hlt]

/-- **Uniqueness in law of the integrated stochastic intensity `∫_{(0, T]} λ_t dt` for linear Hawkes
processes.** Under the hypotheses of `map_countingJumpTime_eq_of_linear_hawkes`, for every `T : ℝ`,
`integratedIntensity lam₁ T` under `P₁` and `integratedIntensity lam₂ T` under `P₂` have the exact
same law on `ℝ`. -/
theorem map_integratedIntensity_eq_of_linear_hawkes
    {Ω₁ Ω₂ : Type*} {m₁ : MeasurableSpace Ω₁} {m₂ : MeasurableSpace Ω₂}
    {P₁ : Measure Ω₁} {P₂ : Measure Ω₂} [IsProbabilityMeasure P₁] [IsProbabilityMeasure P₂]
    {ℱ₁ : Filtration ℝ m₁} {ℱ₂ : Filtration ℝ m₂}
    {M₁ : Ω₁ → Measure ℝ} {M₂ : Ω₂ → Measure ℝ}
    {H₁ lam₁ : ℝ → Ω₁ → ℝ} {H₂ lam₂ : ℝ → Ω₂ → ℝ} {μ φ : ℝ → ℝ}
    (hord₁ : IsOrderlyCountingMeasure M₁ P₁) (hord₂ : IsOrderlyCountingMeasure M₂ P₂)
    (hM₁_adap : ∀ s ≥ 0, Measurable[ℱ₁ s] (fun ω ↦ M₁ ω (Ioc 0 s)))
    (hM₂_adap : ∀ s ≥ 0, Measurable[ℱ₂ s] (fun ω ↦ M₂ ω (Ioc 0 s)))
    (hH₁ : ∀ t ≥ 0, ∀ᵐ ω ∂P₁, H₁ t ω = (M₁ ω).real (Ioc 0 t))
    (hH₂ : ∀ t ≥ 0, ∀ᵐ ω ∂P₂, H₂ t ω = (M₂ ω).real (Ioc 0 t))
    (hint₁ : IsStochasticIntensity ℱ₁ P₁ H₁ lam₁)
    (hint₂ : IsStochasticIntensity ℱ₂ P₂ H₂ lam₂)
    (hμ_meas : Measurable μ) (hφ_meas : Measurable φ)
    (hμ_nn : ∀ t ≥ 0, 0 ≤ μ t) (hφ_nn : ∀ t ≥ 0, 0 ≤ φ t)
    (hμ_loc : ∀ T ≥ 0, IntegrableOn μ (Ioc 0 T))
    (hφ_loc : ∀ T ≥ 0, IntegrableOn φ (Ioc 0 T))
    (hlam₁ : ∀ᵐ ω ∂P₁, ∀ t ≥ 0, lam₁ t ω = μ t + ∫ s in Ioo 0 t, φ (t - s) ∂(M₁ ω))
    (hlam₂ : ∀ᵐ ω ∂P₂, ∀ t ≥ 0, lam₂ t ω = μ t + ∫ s in Ioo 0 t, φ (t - s) ∂(M₂ ω)) (T : ℝ) :
    P₁.map (integratedIntensity lam₁ T) = P₂.map (integratedIntensity lam₂ T) := by
  have hjump := map_countingJumpTime_eq_of_linear_hawkes hord₁ hord₂ hM₁_adap hM₂_adap hH₁ hH₂
    hint₁ hint₂ hμ_meas hφ_meas hμ_nn hφ_nn hμ_loc hφ_loc hlam₁ hlam₂
  have hT₁ : Measurable (fun ω k ↦ countingJumpTime (M₁ ω) k) :=
    measurable_pi_iff.mpr (measurable_countingJumpTime_of_adapted hM₁_adap)
  have hT₂ : Measurable (fun ω k ↦ countingJumpTime (M₂ ω) k) :=
    measurable_pi_iff.mpr (measurable_countingJumpTime_of_adapted hM₂_adap)
  have hF : Measurable (hawkesIntegratedFunctional μ φ T) :=
    measurable_hawkesIntegratedFunctional hμ_meas hφ_meas T
  rw [Measure.map_congr
      (integratedIntensity_ae_eq_hawkesIntegratedFunctional hord₁ hμ_nn hφ_nn hlam₁ T),
    Measure.map_congr
      (integratedIntensity_ae_eq_hawkesIntegratedFunctional hord₂ hμ_nn hφ_nn hlam₂ T),
    ← Measure.map_map hF hT₁, ← Measure.map_map hF hT₂, hjump]

/-- **Mean equality of the integrated stochastic intensity for linear Hawkes processes.** Under the
hypotheses of `map_countingJumpTime_eq_of_linear_hawkes`, for every `T : ℝ`,
`∫ ω, integratedIntensity lam₁ T ω ∂P₁ = ∫ ω, integratedIntensity lam₂ T ω ∂P₂`. -/
theorem integral_integratedIntensity_eq_of_linear_hawkes
    {Ω₁ Ω₂ : Type*} {m₁ : MeasurableSpace Ω₁} {m₂ : MeasurableSpace Ω₂}
    {P₁ : Measure Ω₁} {P₂ : Measure Ω₂} [IsProbabilityMeasure P₁] [IsProbabilityMeasure P₂]
    {ℱ₁ : Filtration ℝ m₁} {ℱ₂ : Filtration ℝ m₂}
    {M₁ : Ω₁ → Measure ℝ} {M₂ : Ω₂ → Measure ℝ}
    {H₁ lam₁ : ℝ → Ω₁ → ℝ} {H₂ lam₂ : ℝ → Ω₂ → ℝ} {μ φ : ℝ → ℝ}
    (hord₁ : IsOrderlyCountingMeasure M₁ P₁) (hord₂ : IsOrderlyCountingMeasure M₂ P₂)
    (hM₁_adap : ∀ s ≥ 0, Measurable[ℱ₁ s] (fun ω ↦ M₁ ω (Ioc 0 s)))
    (hM₂_adap : ∀ s ≥ 0, Measurable[ℱ₂ s] (fun ω ↦ M₂ ω (Ioc 0 s)))
    (hH₁ : ∀ t ≥ 0, ∀ᵐ ω ∂P₁, H₁ t ω = (M₁ ω).real (Ioc 0 t))
    (hH₂ : ∀ t ≥ 0, ∀ᵐ ω ∂P₂, H₂ t ω = (M₂ ω).real (Ioc 0 t))
    (hint₁ : IsStochasticIntensity ℱ₁ P₁ H₁ lam₁)
    (hint₂ : IsStochasticIntensity ℱ₂ P₂ H₂ lam₂)
    (hμ_meas : Measurable μ) (hφ_meas : Measurable φ)
    (hμ_nn : ∀ t ≥ 0, 0 ≤ μ t) (hφ_nn : ∀ t ≥ 0, 0 ≤ φ t)
    (hμ_loc : ∀ T ≥ 0, IntegrableOn μ (Ioc 0 T))
    (hφ_loc : ∀ T ≥ 0, IntegrableOn φ (Ioc 0 T))
    (hlam₁ : ∀ᵐ ω ∂P₁, ∀ t ≥ 0, lam₁ t ω = μ t + ∫ s in Ioo 0 t, φ (t - s) ∂(M₁ ω))
    (hlam₂ : ∀ᵐ ω ∂P₂, ∀ t ≥ 0, lam₂ t ω = μ t + ∫ s in Ioo 0 t, φ (t - s) ∂(M₂ ω)) (T : ℝ) :
    ∫ ω, integratedIntensity lam₁ T ω ∂P₁ = ∫ ω, integratedIntensity lam₂ T ω ∂P₂ := by
  have hlaw := map_integratedIntensity_eq_of_linear_hawkes hord₁ hord₂ hM₁_adap hM₂_adap hH₁ hH₂
    hint₁ hint₂ hμ_meas hφ_meas hμ_nn hφ_nn hμ_loc hφ_loc hlam₁ hlam₂ T
  have hm₁ : AEMeasurable (integratedIntensity lam₁ T) P₁ :=
    (hint₁.integrable_integratedIntensity T).aemeasurable
  have hm₂ : AEMeasurable (integratedIntensity lam₂ T) P₂ :=
    (hint₂.integrable_integratedIntensity T).aemeasurable
  have h1 := integral_map hm₁ (aestronglyMeasurable_id (μ := P₁.map (integratedIntensity lam₁ T)))
  have h2 := integral_map hm₂ (aestronglyMeasurable_id (μ := P₂.map (integratedIntensity lam₂ T)))
  dsimp only [id_eq] at h1 h2
  rw [← h1, hlaw, h2]

/-- **Uniqueness in law of the normalized integrated centered intensity
`T^{-1/2} (∫_{(0, T]} λ_t dt - 𝔼[∫_{(0, T]} λ_t dt])` for linear Hawkes processes.** Under the
hypotheses of `map_countingJumpTime_eq_of_linear_hawkes`, for every `T : ℝ`, the normalized
centered integrated intensities under `P₁` and `P₂` have the exact same law on `ℝ`. -/
theorem map_centered_integratedIntensity_div_sqrt_eq_of_linear_hawkes
    {Ω₁ Ω₂ : Type*} {m₁ : MeasurableSpace Ω₁} {m₂ : MeasurableSpace Ω₂}
    {P₁ : Measure Ω₁} {P₂ : Measure Ω₂} [IsProbabilityMeasure P₁] [IsProbabilityMeasure P₂]
    {ℱ₁ : Filtration ℝ m₁} {ℱ₂ : Filtration ℝ m₂}
    {M₁ : Ω₁ → Measure ℝ} {M₂ : Ω₂ → Measure ℝ}
    {H₁ lam₁ : ℝ → Ω₁ → ℝ} {H₂ lam₂ : ℝ → Ω₂ → ℝ} {μ φ : ℝ → ℝ}
    (hord₁ : IsOrderlyCountingMeasure M₁ P₁) (hord₂ : IsOrderlyCountingMeasure M₂ P₂)
    (hM₁_adap : ∀ s ≥ 0, Measurable[ℱ₁ s] (fun ω ↦ M₁ ω (Ioc 0 s)))
    (hM₂_adap : ∀ s ≥ 0, Measurable[ℱ₂ s] (fun ω ↦ M₂ ω (Ioc 0 s)))
    (hH₁ : ∀ t ≥ 0, ∀ᵐ ω ∂P₁, H₁ t ω = (M₁ ω).real (Ioc 0 t))
    (hH₂ : ∀ t ≥ 0, ∀ᵐ ω ∂P₂, H₂ t ω = (M₂ ω).real (Ioc 0 t))
    (hint₁ : IsStochasticIntensity ℱ₁ P₁ H₁ lam₁)
    (hint₂ : IsStochasticIntensity ℱ₂ P₂ H₂ lam₂)
    (hμ_meas : Measurable μ) (hφ_meas : Measurable φ)
    (hμ_nn : ∀ t ≥ 0, 0 ≤ μ t) (hφ_nn : ∀ t ≥ 0, 0 ≤ φ t)
    (hμ_loc : ∀ T ≥ 0, IntegrableOn μ (Ioc 0 T))
    (hφ_loc : ∀ T ≥ 0, IntegrableOn φ (Ioc 0 T))
    (hlam₁ : ∀ᵐ ω ∂P₁, ∀ t ≥ 0, lam₁ t ω = μ t + ∫ s in Ioo 0 t, φ (t - s) ∂(M₁ ω))
    (hlam₂ : ∀ᵐ ω ∂P₂, ∀ t ≥ 0, lam₂ t ω = μ t + ∫ s in Ioo 0 t, φ (t - s) ∂(M₂ ω)) (T : ℝ) :
    P₁.map (fun ω ↦ (integratedIntensity lam₁ T ω -
        ∫ ω', integratedIntensity lam₁ T ω' ∂P₁) / Real.sqrt T) =
      P₂.map (fun ω ↦ (integratedIntensity lam₂ T ω -
        ∫ ω', integratedIntensity lam₂ T ω' ∂P₂) / Real.sqrt T) := by
  have hlaw := map_integratedIntensity_eq_of_linear_hawkes hord₁ hord₂ hM₁_adap hM₂_adap hH₁ hH₂
    hint₁ hint₂ hμ_meas hφ_meas hμ_nn hφ_nn hμ_loc hφ_loc hlam₁ hlam₂ T
  have hmean := integral_integratedIntensity_eq_of_linear_hawkes hord₁ hord₂ hM₁_adap hM₂_adap
    hH₁ hH₂ hint₁ hint₂ hμ_meas hφ_meas hμ_nn hφ_nn hμ_loc hφ_loc hlam₁ hlam₂ T
  let c : ℝ := ∫ ω', integratedIntensity lam₂ T ω' ∂P₂
  let normMap : ℝ → ℝ := fun x ↦ (x - c) / Real.sqrt T
  have hnorm_meas : Measurable normMap := (measurable_id.sub measurable_const).div measurable_const
  have hm₁ : Measurable (integratedIntensity lam₁ T) :=
    (hint₁.adapted_integratedIntensity T).mono (ℱ₁.le T) le_rfl
  have hm₂ : Measurable (integratedIntensity lam₂ T) :=
    (hint₂.adapted_integratedIntensity T).mono (ℱ₂.le T) le_rfl
  rw [hmean, show (fun ω ↦ (integratedIntensity lam₁ T ω - c) / Real.sqrt T) =
      normMap ∘ integratedIntensity lam₁ T from rfl,
    show (fun ω ↦ (integratedIntensity lam₂ T ω - c) / Real.sqrt T) =
      normMap ∘ integratedIntensity lam₂ T from rfl,
    ← Measure.map_map hnorm_meas hm₁, ← Measure.map_map hnorm_meas hm₂, hlaw]

end LinearHawkes

/-! ### Positive, Negative, and Sharpness Witnesses -/

section Witnesses

/-- **Positive witness**: the canonical unit-rate Poisson random measure on `ℝ`
(`P = volume.poissonLaw`, `M = id` on the nontrivial carrier `Measure ℝ`) is an orderly counting
measure admitting constant `(ℱ_t^M, P)`-stochastic intensity `1` (which is simultaneously a
homogeneous linear Hawkes process with `μ₀ = 1` and `φ = 0`). -/
theorem exists_isOrderlyCountingMeasure :
    ∃ (Ω : Type) (m : MeasurableSpace Ω) (_ : Nontrivial Ω) (P : Measure Ω)
      (_ : IsProbabilityMeasure P) (ℱ : Filtration ℝ m) (M : Ω → Measure ℝ)
      (H lam : ℝ → Ω → ℝ),
      IsOrderlyCountingMeasure M P ∧
      (∀ s ≥ 0, Measurable[ℱ s] (fun ω ↦ M ω (Ioc 0 s))) ∧
      (∀ t ≥ 0, ∀ᵐ ω ∂P, H t ω = (M ω).real (Ioc 0 t)) ∧
      IsStochasticIntensity ℱ P H lam ∧
      (∀ᵐ ω ∂P, ∀ t ≥ 0, lam t ω = 1 + ∫ s in Ioo 0 t, (0 : ℝ → ℝ) (t - s) ∂(M ω)) := by
  let P : Measure (Measure ℝ) := (volume : Measure ℝ).poissonLaw
  let M : Measure ℝ → Measure ℝ := id
  let ℱ : Filtration ℝ (inferInstance : MeasurableSpace (Measure ℝ)) :=
    poissonRestrictionFiltration M
  let H : ℝ → Measure ℝ → ℝ := fun t ω ↦ (M ω).real (Ioc 0 t)
  let lam : ℝ → Measure ℝ → ℝ := fun _ _ ↦ 1
  have hnt : Nontrivial (Measure ℝ) := ⟨0, Measure.dirac 0, fun h ↦ by
    have h0 := congrArg (· {0}) h
    simp at h0⟩
  have hord : IsOrderlyCountingMeasure M P := by
    filter_upwards [ae_isSimpleLocallyFiniteIntegerValued_poissonLaw (volume : Measure ℝ)]
      with μ ⟨hlf, hint, hsimp⟩
    have : IsLocallyFiniteMeasure μ := hlf
    dsimp only [M, id_eq]
    exact ⟨hint.restrict, fun x _ ↦ hsimp x,
      fun T _ ↦ (measure_mono Ioc_subset_Icc_self).trans_lt isCompact_Icc.measure_lt_top⟩
  have hadap (s : ℝ) (_ : 0 ≤ s) : Measurable[ℱ s] (fun ω ↦ M ω (Ioc 0 s)) := by
    rw [poissonRestrictionFiltration_apply_of_measurable measurable_id s]
    have heq : (fun ω : Measure ℝ ↦ M ω (Ioc 0 s)) =
        (fun ν : Measure ℝ ↦ ν univ) ∘ (fun ω : Measure ℝ ↦ (M ω).restrict (Ioc 0 s)) := by
      ext ω; simp [M, Measure.restrict_apply MeasurableSet.univ]
    rw [heq]
    exact (Measure.measurable_coe MeasurableSet.univ).comp (comap_measurable _)
  have hwd : (volume : Measure ℝ).withDensity (fun _ : ℝ ↦ ENNReal.ofReal (1 : ℝ)) = volume := by
    simp
  have hprm : TauCeti.Probability.IsPoissonRandomMeasure P M
      ((volume : Measure ℝ).withDensity fun _ : ℝ ↦ ENNReal.ofReal (1 : ℝ)) := by
    rw [hwd]; exact TauCeti.Probability.isPoissonRandomMeasure_poissonLaw volume
  have hint : IsStochasticIntensity ℱ P H lam :=
    hprm.isStochasticIntensity_withDensity (fun _ _ ↦ zero_le_one)
      (fun _ _ ↦ integrableOn_const measure_Ioc_lt_top.ne)
  exact ⟨Measure ℝ, inferInstance, hnt, P, inferInstance, ℱ, M, H, lam, hord, hadap,
    fun _ _ ↦ Eventually.of_forall fun _ ↦ rfl, hint,
    Eventually.of_forall fun _ _ _ ↦ by simp [lam]⟩

/-- **Negative witness**: a deterministic integer-valued locally finite measure with a double atom
`(2 : ℝ≥0∞) • Measure.dirac 1` violates `IsOrderlyCountingMeasure`. -/
theorem exists_not_isOrderlyCountingMeasure :
    ∃ (Ω : Type) (_ : MeasurableSpace Ω) (_ : Nontrivial Ω) (P : Measure Ω)
      (_ : IsProbabilityMeasure P) (M : Ω → Measure ℝ),
      (∀ᵐ ω ∂P, ((M ω).restrict (Ioi 0)).IsIntegerValued) ∧
      (∀ᵐ ω ∂P, ∀ T ≥ 0, M ω (Ioc 0 T) < ∞) ∧
      ¬ IsOrderlyCountingMeasure M P := by
  let P : Measure ℝ := Measure.dirac 0
  let M : ℝ → Measure ℝ := fun _ ↦ Measure.dirac (1 : ℝ) + Measure.dirac (1 : ℝ)
  refine ⟨ℝ, inferInstance, inferInstance, P, inferInstance, M,
    Eventually.of_forall fun _ ↦
      ((Measure.isIntegerValued_dirac 1).add (Measure.isIntegerValued_dirac 1)).restrict,
    Eventually.of_forall fun _ T _ ↦ ?_, fun hord ↦ ?_⟩
  · dsimp only [M]; rw [add_apply, Measure.dirac_apply' _ measurableSet_Ioc]
    by_cases h1 : (1 : ℝ) ∈ Ioc 0 T <;> simp [h1]
  · have hm : MeasurableSet {ω : ℝ | M ω {1} ≤ 1} :=
      measurableSet_le ((Measure.measurable_coe (measurableSet_singleton 1)).comp measurable_const)
        measurable_const
    have h1 : M 0 {1} ≤ 1 := (ae_dirac_iff hm).mp
      (hord.ae_singleton_le_one.mono fun ω hω ↦ hω 1 zero_lt_one)
    dsimp only [M] at h1
    rw [add_apply, Measure.dirac_apply' _ (measurableSet_singleton 1),
      Set.indicator_of_mem (Set.mem_singleton 1), Pi.one_apply] at h1
    norm_num at h1

/-- **Sharpness witness for orderliness (`∀ x > 0, M ω {x} ≤ 1`)**: dropping simplicity while
keeping integer-valuedness on `(0, ∞)`, local finiteness on `(0, T]`, adaptedness, and the exact
same deterministic stochastic intensity `lam = 1` breaks uniqueness in law on `(0, ∞)`.
Specifically, a unit-jump rate-`1` Poisson process `N` and a double-jump process `2 • N'` driven by
a rate-`1 / 2` Poisson process `N'` both have stochastic intensity `1`, yet assign different
probabilities (`e⁻¹ ≠ 0`) to `{ν | ν (Ioc 0 1) = 1}`. -/
theorem exists_same_intensity_different_law_without_orderliness :
    ∃ (Ω : Type) (m : MeasurableSpace Ω) (P₁ P₂ : Measure Ω)
      (_ : IsProbabilityMeasure P₁) (_ : IsProbabilityMeasure P₂)
      (ℱ₁ ℱ₂ : Filtration ℝ m) (M₁ M₂ : Ω → Measure ℝ) (H₁ H₂ : ℝ → Ω → ℝ),
      IsOrderlyCountingMeasure M₁ P₁ ∧
      (∀ᵐ ω ∂P₂, ((M₂ ω).restrict (Ioi 0)).IsIntegerValued) ∧
      (∀ᵐ ω ∂P₂, ∀ T ≥ 0, M₂ ω (Ioc 0 T) < ∞) ∧
      (∀ s ≥ 0, Measurable[ℱ₁ s] (fun ω ↦ M₁ ω (Ioc 0 s))) ∧
      (∀ s ≥ 0, Measurable[ℱ₂ s] (fun ω ↦ M₂ ω (Ioc 0 s))) ∧
      (∀ t ≥ 0, ∀ᵐ ω ∂P₁, H₁ t ω = (M₁ ω).real (Ioc 0 t)) ∧
      (∀ t ≥ 0, ∀ᵐ ω ∂P₂, H₂ t ω = (M₂ ω).real (Ioc 0 t)) ∧
      IsStochasticIntensity ℱ₁ P₁ H₁ (fun _ _ ↦ 1) ∧
      IsStochasticIntensity ℱ₂ P₂ H₂ (fun _ _ ↦ 1) ∧
      P₁.map (fun ω ↦ (M₁ ω).restrict (Ioi 0)) ≠
        P₂.map (fun ω ↦ (M₂ ω).restrict (Ioi 0)) := by
  let μ₁ : Measure ℝ := volume
  let μ₂ : Measure ℝ := volume.withDensity (fun _ : ℝ ↦ ENNReal.ofReal (1 / 2))
  let P₁ : Measure (Measure ℝ) := μ₁.poissonLaw
  let P₂ : Measure (Measure ℝ) := μ₂.poissonLaw
  let M₁ : Measure ℝ → Measure ℝ := id
  let M₂ : Measure ℝ → Measure ℝ := fun ω ↦ ω + ω
  let ℱ : Filtration ℝ (inferInstance : MeasurableSpace (Measure ℝ)) :=
    poissonRestrictionFiltration id
  let H₁ : ℝ → Measure ℝ → ℝ := fun t ω ↦ (M₁ ω).real (Ioc 0 t)
  let H₂ : ℝ → Measure ℝ → ℝ := fun t ω ↦ (M₂ ω).real (Ioc 0 t)
  have hadap₁ (s : ℝ) (_ : 0 ≤ s) : Measurable[ℱ s] (fun ω ↦ M₁ ω (Ioc 0 s)) := by
    rw [poissonRestrictionFiltration_apply_of_measurable measurable_id s]
    have heq : (fun ω : Measure ℝ ↦ M₁ ω (Ioc 0 s)) =
        (fun ν : Measure ℝ ↦ ν univ) ∘ (fun ω : Measure ℝ ↦ ω.restrict (Ioc 0 s)) := by
      ext ω; simp [M₁, Measure.restrict_apply MeasurableSet.univ]
    rw [heq]; exact (Measure.measurable_coe MeasurableSet.univ).comp (comap_measurable _)
  have hadap₂ (s : ℝ) (hs : 0 ≤ s) : Measurable[ℱ s] (fun ω ↦ M₂ ω (Ioc 0 s)) := by
    have heq : (fun ω : Measure ℝ ↦ M₂ ω (Ioc 0 s)) =
        fun ω ↦ M₁ ω (Ioc 0 s) + M₁ ω (Ioc 0 s) := rfl
    rw [heq]; exact (hadap₁ s hs).add (hadap₁ s hs)
  have hord₁ : IsOrderlyCountingMeasure M₁ P₁ := by
    filter_upwards [ae_isSimpleLocallyFiniteIntegerValued_poissonLaw (volume : Measure ℝ)]
      with μ ⟨hlf, hint, hsimp⟩
    have : IsLocallyFiniteMeasure μ := hlf
    dsimp only [M₁, id_eq]
    exact ⟨hint.restrict, fun x _ ↦ hsimp x,
      fun T _ ↦ (measure_mono Ioc_subset_Icc_self).trans_lt isCompact_Icc.measure_lt_top⟩
  have hprm₁ : TauCeti.Probability.IsPoissonRandomMeasure P₁ id μ₁ :=
    TauCeti.Probability.isPoissonRandomMeasure_poissonLaw μ₁
  have hprm₂ : TauCeti.Probability.IsPoissonRandomMeasure P₂ id μ₂ :=
    TauCeti.Probability.isPoissonRandomMeasure_poissonLaw μ₂
  have hint_M₂ : ∀ᵐ ω ∂P₂, ((M₂ ω).restrict (Ioi 0)).IsIntegerValued := by
    filter_upwards [hprm₂.ae_isIntegerValued] with ω hω
    exact (hω.add hω).restrict
  have hμ₂_fin (T : ℝ) (_ : 0 ≤ T) : μ₂ (Ioc 0 T) < ∞ := by
    rw [withDensity_apply _ measurableSet_Ioc, setLIntegral_const]
    exact ENNReal.mul_lt_top ENNReal.ofReal_lt_top measure_Ioc_lt_top
  have hfin_M₂ : ∀ᵐ ω ∂P₂, ∀ T ≥ 0, M₂ ω (Ioc 0 T) < ∞ := by
    filter_upwards [hprm₂.ae_forall_lt_top_Ioc hμ₂_fin] with ω hω T _
    exact ENNReal.add_lt_top.mpr ⟨hω T, hω T⟩
  have hwd₁ : μ₁.withDensity (fun _ : ℝ ↦ ENNReal.ofReal (1 : ℝ)) = μ₁ := by simp [μ₁]
  have hint₁ : IsStochasticIntensity ℱ P₁ H₁ (fun _ _ ↦ 1) := by
    have hp : TauCeti.Probability.IsPoissonRandomMeasure P₁ id
        (volume.withDensity fun _ : ℝ ↦ ENNReal.ofReal (1 : ℝ)) := by
      rw [hwd₁]; exact hprm₁
    exact hp.isStochasticIntensity_withDensity (fun _ _ ↦ zero_le_one)
      (fun _ _ ↦ integrableOn_const measure_Ioc_lt_top.ne)
  have hint₂_half : IsStochasticIntensity ℱ P₂ (fun t ω ↦ ω.real (Ioc 0 t))
      (fun _ _ ↦ (1 / 2 : ℝ)) :=
    hprm₂.isStochasticIntensity_withDensity (fun _ _ ↦ by norm_num)
      (fun _ _ ↦ integrableOn_const measure_Ioc_lt_top.ne)
  have hint₂ : IsStochasticIntensity ℱ P₂ H₂ (fun _ _ ↦ 1) := by
    refine ⟨fun _ _ _ ↦ zero_le_one, fun _ _ _ ↦ integrableOn_const measure_Ioc_lt_top.ne,
      fun t ↦ ?_, fun t ↦ ?_, ?_⟩
    · have heq : integratedIntensity (fun _ (_ : Measure ℝ) ↦ (1 : ℝ)) t =
          fun _ ↦ max t 0 := by ext ω; simp [Real.volume_real_Ioc]
      rw [heq]; exact @measurable_const ℝ (Measure ℝ) _ (ℱ t) _
    · exact (integrable_const (max t 0)).congr
        (Eventually.of_forall fun _ ↦ by simp [Real.volume_real_Ioc])
    · let X : ℝ → Measure ℝ → ℝ := (2 : ℝ) •
        compensatedCount (fun t ω ↦ ω.real (Ioc 0 t)) (fun _ _ ↦ (1 / 2 : ℝ))
      have hmartX : Martingale X ℱ P₂ := hint₂_half.martingale_compensatedCount.smul (2 : ℝ)
      have hH₂_adap : Adapted ℱ H₂ := fun t ↦ by
        rcases le_or_gt t 0 with ht | ht
        · have heq : H₂ t = 0 := by ext ω; simp [H₂, M₂, Ioc_eq_empty (not_lt.mpr ht)]
          rw [heq]; exact @measurable_const ℝ (Measure ℝ) _ (ℱ t) _
        · exact (hadap₂ t ht.le).ennreal_toReal
      have hcomp_adap : StronglyAdapted ℱ (compensatedCount H₂ (fun _ _ ↦ 1)) :=
        hH₂_adap.stronglyAdapted.sub
          (stronglyAdapted_const' ℱ fun t ↦ ∫ s in Ioc 0 t, (1 : ℝ))
      have hae (t : ℝ) : compensatedCount H₂ (fun _ _ ↦ 1) t =ᵐ[P₂] X t := by
        rcases le_or_gt t 0 with ht | ht
        · refine Eventually.of_forall fun ω ↦ ?_
          simp [X, H₂, M₂, Ioc_eq_empty (not_lt.mpr ht)]
        · filter_upwards [hprm₂.ae_forall_lt_top_Ioc hμ₂_fin] with ω hω
          have hfin_t : ω (Ioc 0 t) ≠ ∞ := (hω t).ne
          have hadd : (M₂ ω).real (Ioc 0 t) = 2 * ω.real (Ioc 0 t) := by
            change (ω + ω).real (Ioc 0 t) = 2 * ω.real (Ioc 0 t)
            rw [measureReal_def, measureReal_def, add_apply, ENNReal.toReal_add hfin_t hfin_t]
            ring
          simp only [X, H₂, Pi.smul_apply, smul_eq_mul, compensatedCount_apply,
            integratedIntensity_apply, setIntegral_const, smul_eq_mul, Real.volume_real_Ioc, hadd]
          ring
      refine ⟨hcomp_adap, fun {s t} hst ↦ ?_⟩
      exact (condExp_congr_ae (hae t)).trans ((hmartX.condExp_ae_eq hst).trans (hae s).symm)
  have hne : P₁.map (fun ω ↦ (M₁ ω).restrict (Ioi 0)) ≠
      P₂.map (fun ω ↦ (M₂ ω).restrict (Ioi 0)) := by
    intro heq
    let S : Set (Measure ℝ) := {ν | ν (Ioc 0 1) = 1}
    have hS : MeasurableSet S :=
      measurableSet_eq_fun (Measure.measurable_coe measurableSet_Ioc) measurable_const
    have hmeas₁ : Measurable (fun ω : Measure ℝ ↦ (M₁ ω).restrict (Ioi 0)) :=
      Measure.measurable_restrict measurableSet_Ioi
    have hmeas₂ : Measurable (fun ω : Measure ℝ ↦ (M₂ ω).restrict (Ioi 0)) :=
      (Measure.measurable_restrict measurableSet_Ioi).comp (measurable_id.add measurable_id)
    have heval := congrArg (· S) heq
    rw [Measure.map_apply hmeas₁ hS, Measure.map_apply hmeas₂ hS] at heval
    have hpre₁ : (fun ω : Measure ℝ ↦ (M₁ ω).restrict (Ioi 0)) ⁻¹' S =
        {ω : Measure ℝ | ω (Ioc 0 1) = 1} := by
      ext ω; simp [S, M₁, Measure.restrict_apply measurableSet_Ioc, Ioc_inter_Ioi]
    have hpre₂ : (fun ω : Measure ℝ ↦ (M₂ ω).restrict (Ioi 0)) ⁻¹' S =
        {ω : Measure ℝ | M₂ ω (Ioc 0 1) = 1} := by
      ext ω; simp [S, Measure.restrict_apply measurableSet_Ioc, Ioc_inter_Ioi]
    rw [hpre₁, hpre₂] at heval
    have hp₁_pos : P₁ {ω : Measure ℝ | ω (Ioc 0 1) = 1} ≠ 0 := by
      have hfin₁ : μ₁ (Ioc (0 : ℝ) 1) < ∞ := by simp [μ₁]
      have hmap₁ := (hprm₁.hasLaw measurableSet_Ioc hfin₁).map_eq
      dsimp only [id_eq] at hmap₁
      have hpre_cast : (fun ω : Measure ℝ ↦ ω (Ioc 0 1)) ⁻¹' ({1} : Set ℝ≥0∞) =
          {ω : Measure ℝ | ω (Ioc 0 1) = 1} := by ext ω; simp
      rw [← hpre_cast, ← Measure.map_apply (Measure.measurable_coe measurableSet_Ioc)
        (measurableSet_singleton 1), hmap₁,
        Measure.map_apply Measurable.of_discrete (measurableSet_singleton 1)]
      have hpre_nat : (Nat.cast : ℕ → ℝ≥0∞) ⁻¹' ({1} : Set ℝ≥0∞) = {1} := by
        ext k; simp
      have hvol : (μ₁ (Ioc (0 : ℝ) 1)).toNNReal = 1 := by simp [μ₁]
      rw [hpre_nat, hvol]
      intro hzero
      have hr := poissonMeasure_real_singleton_pos 1 (zero_lt_one' ℝ≥0)
      simp [measureReal_def, hzero] at hr
    have hp₂_zero : P₂ {ω : Measure ℝ | M₂ ω (Ioc 0 1) = 1} = 0 := by
      rw [measure_eq_zero_iff_ae_notMem]
      filter_upwards [hprm₂.ae_exists_eq_natCast measurableSet_Ioc (hμ₂_fin 1 zero_le_one)]
        with ω ⟨k, hk⟩
      have hk' : ω (Ioc 0 1) = (k : ℝ≥0∞) := hk
      intro hmem
      change (ω + ω) (Ioc 0 1) = 1 at hmem
      rw [add_apply, hk'] at hmem
      have hnat : k + k = 1 := by exact_mod_cast hmem
      omega
    exact hp₁_pos (heval.trans hp₂_zero)
  exact ⟨Measure ℝ, inferInstance, P₁, P₂, inferInstance, inferInstance, ℱ, ℱ, M₁, M₂, H₁, H₂,
    hord₁, hint_M₂, hfin_M₂, hadap₁, hadap₂,
    fun _ _ ↦ Eventually.of_forall fun _ ↦ rfl,
    fun _ _ ↦ Eventually.of_forall fun _ ↦ rfl,
    hint₁, hint₂, hne⟩

end Witnesses

end ProbabilityTheory
