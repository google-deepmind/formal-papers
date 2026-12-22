module

public import PaperLib.Probability.BrownianMotion.BridgeSupremum

import PaperLib.Probability.BrownianMotion.ReflectionHitting.ReflectionLaw
import PaperLib.Probability.BrownianMotion.StrongMarkov

/-!
# Vervaat Transformation, Brownian Excursion Measure, and Bridge Endpoint Regularity

This module constructs the deterministic path-space functionals and canonical probability measures
underlying standard one-dimensional Brownian excursions on `C(unitInterval, ℝ)`, together with the
endpoint, time-reversal, and running-maximum regularity of `stdBrownianBridgeMeasure`:

1. **Interval argmin (`ProbabilityTheory.intervalArgmin`, `ProbabilityTheory.unitIntervalArgmin`)**:
   earliest minimizer on closed subintervals `Set.Icc a b` of `unitInterval`, attainment,
   monotonicity of sublevel infima, and joint Borel measurability on
   `C(unitInterval, ℝ) × unitInterval × unitInterval`.
2. **Vervaat transformation and standard excursion measure
   (`ProbabilityTheory.vervaatPin`, `ProbabilityTheory.vervaatCyclicShift`,
   `ProbabilityTheory.vervaatTransform`, `ProbabilityTheory.vervaatExcursionMeasure`)**:
   endpoint pinning, jointly continuous cyclic rotation, measurability of `vervaatTransform`,
   nonnegativity, strict positivity under unique global minimizer, and pushforward definition of
   `vervaatExcursionMeasure`.
3. **Time reversal and folded-normal endpoint regularity of `stdBrownianBridgeMeasure`**:
   endpoint vanishing `γ 0 = 0 ∧ γ 1 = 0`, time-reversal invariance under `bridgeReverse`,
   absence of one-sided linear-drift minima (via `hasLaw_processRunningMax_foldedNormalMeasure` as
   `T → 0+`), negative global minimum `ae_min_neg_stdBrownianBridge`, and fixed-interval interior
   minima `ae_interior_min_at_stdBrownianBridge`.

## Main declarations

* `ProbabilityTheory.intervalArgmin`, `ProbabilityTheory.intervalArgmin_mem_Icc`,
  `ProbabilityTheory.apply_intervalArgmin_eq_sInf`, `ProbabilityTheory.measurable_intervalArgmin`.
* `ProbabilityTheory.unitIntervalArgmin`, `ProbabilityTheory.apply_globalArgmin_eq_sInf`,
  `ProbabilityTheory.measurable_globalArgmin`.
* `ProbabilityTheory.vervaatPin`, `ProbabilityTheory.vervaatCyclicShift`,
  `ProbabilityTheory.vervaatTransform`, `ProbabilityTheory.measurable_vervaatTransform`,
  `ProbabilityTheory.vervaatExcursionMeasure`.
* `ProbabilityTheory.bridgeReverse`, `ProbabilityTheory.stdBrownianBridgeMeasure_map_bridgeReverse`,
  `ProbabilityTheory.ae_eval_zero_one_stdBrownianBridge`,
  `ProbabilityTheory.ae_min_neg_stdBrownianBridge`,
  `ProbabilityTheory.ae_interior_min_at_stdBrownianBridge`.

## References

* Valentin Féray, Kelvin Rivera-Lopez, *The permuton limit of random recursive separable
  permutations*, arXiv:2306.04278 (2023) (source licensed under CC BY 4.0).
-/

@[expose] public section

noncomputable section

open Filter MeasureTheory Set
open scoped ENNReal NNReal Topology unitInterval

namespace ProbabilityTheory

/-! ### 1. Interval Argmin and Joint Borel Measurability -/

section IntervalArgmin

private lemma isCompact_image_Icc (γ : C(unitInterval, ℝ)) (a b : unitInterval) :
    IsCompact (γ '' Set.Icc a b) :=
  isCompact_Icc.image γ.continuous

private lemma sInf_image_Icc_mem (γ : C(unitInterval, ℝ)) {a b : unitInterval} (hab : a ≤ b) :
    sInf (γ '' Set.Icc a b) ∈ γ '' Set.Icc a b :=
  (isCompact_image_Icc γ a b).sInf_mem ((nonempty_Icc.mpr hab).image γ)

private lemma argminSet_nonempty (γ : C(unitInterval, ℝ)) {a b : unitInterval} (hab : a ≤ b) :
    {t : unitInterval | t ∈ Set.Icc a b ∧ γ t = sInf (γ '' Set.Icc a b)}.Nonempty := by
  obtain ⟨t, ht, hgt⟩ := sInf_image_Icc_mem γ hab
  exact ⟨t, ht, hgt⟩

private lemma argminSet_isClosed (γ : C(unitInterval, ℝ)) (a b : unitInterval) :
    IsClosed {t : unitInterval | t ∈ Set.Icc a b ∧ γ t = sInf (γ '' Set.Icc a b)} :=
  isClosed_Icc.inter (isClosed_eq γ.continuous continuous_const)

/-- Earliest minimizer of `γ : C(unitInterval, ℝ)` on `Set.Icc a b` when `a ≤ b`, defaulting to
`a` when `b < a`. -/
def intervalArgmin (γ : C(unitInterval, ℝ)) (a b : unitInterval) : unitInterval :=
  if a ≤ b then sInf {t : unitInterval | t ∈ Set.Icc a b ∧ γ t = sInf (γ '' Set.Icc a b)}
  else a

/-- Definitional unfolding of `intervalArgmin`. -/
theorem intervalArgmin_def (γ : C(unitInterval, ℝ)) (a b : unitInterval) :
    intervalArgmin γ a b =
      if a ≤ b then sInf {t : unitInterval | t ∈ Set.Icc a b ∧ γ t = sInf (γ '' Set.Icc a b)}
      else a := rfl

private lemma sInf_mem_of_nonempty_isClosed_unitInterval {S : Set unitInterval}
    (hne : S.Nonempty) (hc : IsClosed S) : sInf S ∈ S := by
  have hcomp : IsCompact (Subtype.val '' S) := hc.isCompact.image continuous_subtypeVal
  have hmem : sInf (Subtype.val '' S) ∈ Subtype.val '' S := hcomp.sInf_mem (hne.image Subtype.val)
  rw [← Set.Icc.coe_sInf zero_le_one hne] at hmem
  rcases hmem with ⟨t, ht, hval⟩
  exact Subtype.val_injective hval ▸ ht

/-- For `a ≤ b`, `intervalArgmin γ a b` belongs to `Set.Icc a b`. -/
theorem intervalArgmin_mem_Icc (γ : C(unitInterval, ℝ)) {a b : unitInterval} (hab : a ≤ b) :
    intervalArgmin γ a b ∈ Set.Icc a b := by
  rw [intervalArgmin_def, ite_eq_left_iff.mpr (fun h ↦ absurd hab h)]
  exact (sInf_mem_of_nonempty_isClosed_unitInterval (argminSet_nonempty γ hab)
    (argminSet_isClosed γ a b)).1

/-- For `a ≤ b`, `γ (intervalArgmin γ a b)` attains the infimum `sInf (γ '' Set.Icc a b)`. -/
theorem apply_intervalArgmin_eq_sInf (γ : C(unitInterval, ℝ)) {a b : unitInterval} (hab : a ≤ b) :
    γ (intervalArgmin γ a b) = sInf (γ '' Set.Icc a b) := by
  rw [intervalArgmin_def, ite_eq_left_iff.mpr (fun h ↦ absurd hab h)]
  exact (sInf_mem_of_nonempty_isClosed_unitInterval (argminSet_nonempty γ hab)
    (argminSet_isClosed γ a b)).2

/-- For `a ≤ b` and every `t ∈ Set.Icc a b`, `γ (intervalArgmin γ a b) ≤ γ t`. -/
theorem apply_intervalArgmin_le (γ : C(unitInterval, ℝ)) {a b t : unitInterval}
    (hab : a ≤ b) (ht : t ∈ Set.Icc a b) : γ (intervalArgmin γ a b) ≤ γ t := by
  rw [apply_intervalArgmin_eq_sInf γ hab]
  exact csInf_le (isCompact_image_Icc γ a b).bddBelow ⟨t, ht, rfl⟩

/-- Earliest-minimizer property: if `t ∈ Set.Icc a b` attains `sInf (γ '' Set.Icc a b)`, then
`intervalArgmin γ a b ≤ t`. -/
theorem intervalArgmin_le_of_eq_sInf (γ : C(unitInterval, ℝ)) {a b t : unitInterval}
    (hab : a ≤ b) (ht : t ∈ Set.Icc a b) (hmin : γ t = sInf (γ '' Set.Icc a b)) :
    intervalArgmin γ a b ≤ t := by
  rw [intervalArgmin_def, ite_eq_left_iff.mpr (fun h ↦ absurd hab h)]
  exact csInf_le (OrderBot.bddBelow _) ⟨ht, hmin⟩

private lemma intervalArgmin_le_iff (γ : C(unitInterval, ℝ)) {a b c : unitInterval}
    (hab : a ≤ b) :
    intervalArgmin γ a b ≤ c ↔
      a ≤ c ∧ sInf (γ '' Set.Icc a (min b c)) ≤ sInf (γ '' Set.Icc a b) := by
  constructor
  · intro hle
    have hmem := intervalArgmin_mem_Icc γ hab
    refine ⟨hmem.1.trans hle, ?_⟩
    have hm_sub : intervalArgmin γ a b ∈ Set.Icc a (min b c) := ⟨hmem.1, le_min hmem.2 hle⟩
    rw [← apply_intervalArgmin_eq_sInf γ hab]
    exact csInf_le (isCompact_image_Icc γ a (min b c)).bddBelow ⟨_, hm_sub, rfl⟩
  · rintro ⟨hac, hle⟩
    have hsub : Set.Icc a (min b c) ⊆ Set.Icc a b :=
      Set.Icc_subset_Icc_right (min_le_left b c)
    have h_eq : sInf (γ '' Set.Icc a (min b c)) = sInf (γ '' Set.Icc a b) :=
      le_antisymm hle (csInf_le_csInf (isCompact_image_Icc γ a b).bddBelow
        ((nonempty_Icc.mpr (le_min hab hac)).image γ) (Set.image_mono hsub))
    obtain ⟨t, ht, hgt⟩ := sInf_image_Icc_mem γ (le_min hab hac)
    exact (intervalArgmin_le_of_eq_sInf γ hab (hsub ht) (hgt.trans h_eq)).trans
      (ht.2.trans (min_le_right b c))

private def clampUnit (a b t : unitInterval) : unitInterval :=
  max a (min t b)

private lemma clampUnit_mem_Icc {a b : unitInterval} (hab : a ≤ b) (t : unitInterval) :
    clampUnit a b t ∈ Set.Icc a b :=
  ⟨le_max_left _ _, max_le hab (min_le_right _ _)⟩

private lemma clampUnit_eq_self {a b t : unitInterval} (ht : t ∈ Set.Icc a b) :
    clampUnit a b t = t := by
  rw [clampUnit, min_eq_left ht.2, max_eq_right ht.1]

private lemma coe_clampUnit (a b t : unitInterval) :
    (clampUnit a b t : ℝ) = max (a : ℝ) (min (t : ℝ) (b : ℝ)) := by
  have hm : Monotone (Subtype.val : unitInterval → ℝ) := fun _ _ h ↦ h
  rw [clampUnit, hm.map_max, hm.map_min]

/-- Joint continuity of `(γ, a, b) ↦ sInf (γ '' Set.Icc a b)` on `{a ≤ b}`. -/
theorem sInf_Icc_continuousOn :
    ContinuousOn
      (fun p : C(unitInterval, ℝ) × unitInterval × unitInterval ↦
        sInf (p.1 '' Set.Icc p.2.1 p.2.2))
      {p | p.2.1 ≤ p.2.2} := by
  rw [Metric.continuousOn_iff]
  rintro ⟨γ, a, b⟩ hab ε hε
  obtain ⟨δ, hδ, hγδ⟩ := Metric.uniformContinuous_iff.mp
    (CompactSpace.uniformContinuous_of_continuous γ.continuous) (ε / 2) (half_pos hε)
  refine ⟨min δ (ε / 2), lt_min hδ (half_pos hε), ?_⟩
  rintro ⟨γ', a', b'⟩ ha'b' hdist
  have hγ_dist : ‖γ' - γ‖ < ε / 2 := by
    rw [← dist_eq_norm]
    exact (lt_of_le_of_lt (le_max_left _ _) hdist).trans_le (min_le_right _ _)
  have ha_dist : dist a' a < δ := (lt_of_le_of_lt
    ((le_max_left _ _).trans (le_max_right _ _)) hdist).trans_le (min_le_left _ _)
  have hb_dist : dist b' b < δ := (lt_of_le_of_lt
    ((le_max_right _ _).trans (le_max_right _ _)) hdist).trans_le (min_le_left _ _)
  have hpt : ∀ t : unitInterval,
      |γ' (clampUnit a' b' t) - γ (clampUnit a b t)| < ε := fun t ↦ by
    have h1 : |γ' (clampUnit a' b' t) - γ (clampUnit a' b' t)| < ε / 2 := by
      have hle := (γ' - γ).norm_coe_le_norm (clampUnit a' b' t)
      rw [sub_apply, Real.norm_eq_abs] at hle
      exact hle.trans_lt hγ_dist
    have hp_dist : dist (clampUnit a' b' t) (clampUnit a b t) < δ := by
      rw [Subtype.dist_eq, Real.dist_eq, coe_clampUnit, coe_clampUnit]
      have hmin : |min (t : ℝ) (b' : ℝ) - min (t : ℝ) (b : ℝ)| ≤ |(b' : ℝ) - (b : ℝ)| := by
        calc |min (t : ℝ) (b' : ℝ) - min (t : ℝ) (b : ℝ)|
            ≤ max |(t : ℝ) - (t : ℝ)| |(b' : ℝ) - (b : ℝ)| := abs_min_sub_min_le_max _ _ _ _
          _ = |(b' : ℝ) - (b : ℝ)| := by simp [abs_nonneg]
      exact (abs_max_sub_max_le_max _ _ _ _).trans_lt (max_lt ha_dist (hmin.trans_lt hb_dist))
    have h2 : |γ (clampUnit a' b' t) - γ (clampUnit a b t)| < ε / 2 := by
      simpa [Real.dist_eq] using hγδ hp_dist
    exact (abs_sub_le _ (γ (clampUnit a' b' t)) _).trans_lt (by linarith)
  have hsInf_eq (f : C(unitInterval, ℝ)) {u v : unitInterval} (huv : u ≤ v) :
      sInf (f '' Set.Icc u v) = sInf (Set.range fun t : unitInterval ↦ f (clampUnit u v t)) := by
    congr 1; ext y; constructor
    · rintro ⟨t, ht, rfl⟩; exact ⟨t, congrArg f (clampUnit_eq_self ht)⟩
    · rintro ⟨t, rfl⟩; exact ⟨_, clampUnit_mem_Icc huv t, rfl⟩
  rw [Real.dist_eq, hsInf_eq γ' ha'b', hsInf_eq γ hab]
  have hc' : Continuous (fun t ↦ γ' (clampUnit a' b' t)) :=
    γ'.continuous.comp (continuous_const.max (continuous_id.min continuous_const))
  have hc : Continuous (fun t ↦ γ (clampUnit a b t)) :=
    γ.continuous.comp (continuous_const.max (continuous_id.min continuous_const))
  obtain ⟨t₁, ht₁⟩ := (isCompact_range hc').sInf_mem (Set.range_nonempty _)
  obtain ⟨t₂, ht₂⟩ := (isCompact_range hc).sInf_mem (Set.range_nonempty _)
  have hlow₁ : sInf (Set.range fun t : unitInterval ↦ γ' (clampUnit a' b' t)) ≤
      γ' (clampUnit a' b' t₂) :=
    csInf_le (isCompact_range hc').bddBelow (Set.mem_range_self t₂)
  have hlow₂ : sInf (Set.range fun t : unitInterval ↦ γ (clampUnit a b t)) ≤
      γ (clampUnit a b t₁) :=
    csInf_le (isCompact_range hc).bddBelow (Set.mem_range_self t₁)
  rw [abs_sub_lt_iff]
  exact ⟨by linarith [(abs_sub_lt_iff.mp (hpt t₂)).1, ht₂],
    by linarith [(abs_sub_lt_iff.mp (hpt t₁)).2, ht₁]⟩

/-- Joint Borel measurability of `(γ, a, b) ↦ intervalArgmin γ a b` on
`C(unitInterval, ℝ) × unitInterval × unitInterval`. -/
@[fun_prop]
theorem measurable_intervalArgmin :
    Measurable (fun p : C(unitInterval, ℝ) × unitInterval × unitInterval ↦
      intervalArgmin p.1 p.2.1 p.2.2) := by
  refine measurable_of_Iic fun c ↦ ?_
  let K : Set (C(unitInterval, ℝ) × unitInterval × unitInterval) :=
    {p | p.2.1 ≤ p.2.2 ∧ p.2.1 ≤ c}
  have hK_closed : IsClosed K :=
    (isClosed_le (continuous_fst.comp continuous_snd) (continuous_snd.comp continuous_snd)).inter
      (isClosed_le (continuous_fst.comp continuous_snd) continuous_const)
  let S₁ : Set K :=
    {x | sInf (x.val.1 '' Set.Icc x.val.2.1 (min x.val.2.2 c)) ≤
      sInf (x.val.1 '' Set.Icc x.val.2.1 x.val.2.2)}
  have hc₁ : Continuous (fun x : K ↦ sInf (x.val.1 '' Set.Icc x.val.2.1 (min x.val.2.2 c))) :=
    sInf_Icc_continuousOn.comp_continuous
      ((continuous_fst.comp continuous_subtypeVal).prodMk
        ((continuous_fst.comp (continuous_snd.comp continuous_subtypeVal)).prodMk
          ((continuous_snd.comp (continuous_snd.comp continuous_subtypeVal)).min
            continuous_const)))
      fun x ↦ le_min x.property.1 x.property.2
  have hc₂ : Continuous (fun x : K ↦ sInf (x.val.1 '' Set.Icc x.val.2.1 x.val.2.2)) :=
    sInf_Icc_continuousOn.comp_continuous continuous_subtypeVal fun x ↦ x.property.1
  have himg_closed : IsClosed (Subtype.val '' S₁) :=
    hK_closed.isClosedEmbedding_subtypeVal.isClosed_iff_image_isClosed.mp (isClosed_le hc₁ hc₂)
  have hset : (fun p : C(unitInterval, ℝ) × unitInterval × unitInterval ↦
      intervalArgmin p.1 p.2.1 p.2.2) ⁻¹' Set.Iic c =
      (Subtype.val '' S₁) ∪
        ({p : C(unitInterval, ℝ) × unitInterval × unitInterval | ¬ p.2.1 ≤ p.2.2} ∩
          {p | p.2.1 ≤ c}) := by
    ext p
    simp only [mem_preimage, mem_Iic, mem_union, mem_image, Subtype.exists, mem_inter_iff,
      mem_ofPred_eq, K, S₁]
    by_cases hle : p.2.1 ≤ p.2.2
    · constructor
      · intro hc
        obtain ⟨hac, hinf⟩ := (intervalArgmin_le_iff p.1 hle).mp hc
        exact Or.inl ⟨p, ⟨hle, hac⟩, hinf, rfl⟩
      · rintro (⟨q, ⟨_, hqc⟩, hinf, rfl⟩ | ⟨hne, _⟩)
        · exact (intervalArgmin_le_iff q.1 hle).mpr ⟨hqc, hinf⟩
        · exact absurd hle hne
    · rw [intervalArgmin_def, ite_eq_right_iff.mpr (fun h ↦ absurd h hle)]
      constructor
      · intro hpc; exact Or.inr ⟨hle, hpc⟩
      · rintro (⟨q, ⟨hqle, _⟩, _, rfl⟩ | ⟨_, hpc⟩)
        · exact absurd hqle hle
        · exact hpc
  rw [hset]
  exact himg_closed.measurableSet.union
    ((isClosed_le (continuous_fst.comp continuous_snd)
      (continuous_snd.comp continuous_snd)).measurableSet.compl.inter
      (isClosed_le (continuous_fst.comp continuous_snd) continuous_const).measurableSet)

/-- Earliest global minimizer of `γ : C(unitInterval, ℝ)` on `[0, 1]`. -/
def unitIntervalArgmin (γ : C(unitInterval, ℝ)) : unitInterval :=
  intervalArgmin γ 0 1

/-- Definitional unfolding of `unitIntervalArgmin`. -/
theorem unitIntervalArgmin_def (γ : C(unitInterval, ℝ)) :
    unitIntervalArgmin γ = intervalArgmin γ 0 1 := rfl

/-- `γ (unitIntervalArgmin γ)` equals the global minimum `sInf (Set.range γ)`. -/
theorem apply_globalArgmin_eq_sInf (γ : C(unitInterval, ℝ)) :
    γ (unitIntervalArgmin γ) = sInf (Set.range γ) := by
  have himg : γ '' Set.Icc (0 : unitInterval) 1 = Set.range γ := by
    rw [← unitInterval.univ_eq_Icc, Set.image_univ]
  rw [unitIntervalArgmin_def, apply_intervalArgmin_eq_sInf γ zero_le_one, himg]

/-- Global minimality: `γ (unitIntervalArgmin γ) ≤ γ t` for all `t : unitInterval`. -/
theorem apply_globalArgmin_le (γ : C(unitInterval, ℝ)) (t : unitInterval) :
    γ (unitIntervalArgmin γ) ≤ γ t :=
  apply_intervalArgmin_le γ zero_le_one ⟨t.property.1, t.property.2⟩

/-- Earliest global minimizer property: if `γ t = sInf (Set.range γ)`, then
`unitIntervalArgmin γ ≤ t`. -/
theorem globalArgmin_le_of_eq_sInf (γ : C(unitInterval, ℝ)) {t : unitInterval}
    (hmin : γ t = sInf (Set.range γ)) : unitIntervalArgmin γ ≤ t := by
  have himg : γ '' Set.Icc (0 : unitInterval) 1 = Set.range γ := by
    rw [← unitInterval.univ_eq_Icc, Set.image_univ]
  exact intervalArgmin_le_of_eq_sInf γ zero_le_one ⟨t.property.1, t.property.2⟩ (himg ▸ hmin)

/-- Borel measurability of `unitIntervalArgmin : C(unitInterval, ℝ) → unitInterval`. -/
@[fun_prop]
theorem measurable_globalArgmin : Measurable unitIntervalArgmin :=
  measurable_intervalArgmin.comp (measurable_id.prodMk (measurable_const.prodMk measurable_const))

end IntervalArgmin

/-! ### 2. Vervaat Transformation and Standard Brownian Excursion Measure -/

section VervaatTransform

/-- **Vervaat endpoint pinning**: subtracts the affine chord connecting `(0, γ 0)` to `(1, γ 1)`,
mapping `γ ↦ (t ↦ γ t - (1 - t) * γ 0 - t * γ 1)`. -/
def vervaatPin (γ : C(unitInterval, ℝ)) : C(unitInterval, ℝ) where
  toFun t := γ t - (1 - (t : ℝ)) * γ 0 - (t : ℝ) * γ 1
  continuous_toFun :=
    (γ.continuous.sub ((continuous_const.sub continuous_subtypeVal).mul continuous_const)).sub
      (continuous_subtypeVal.mul continuous_const)

/-- Definitional unfolding of `vervaatPin`. -/
theorem vervaatPin_def (γ : C(unitInterval, ℝ)) :
    vervaatPin γ =
      ⟨fun t ↦ γ t - (1 - (t : ℝ)) * γ 0 - (t : ℝ) * γ 1,
        (γ.continuous.sub ((continuous_const.sub continuous_subtypeVal).mul continuous_const)).sub
          (continuous_subtypeVal.mul continuous_const)⟩ := rfl

/-- Pointwise evaluation of `vervaatPin`. -/
@[simp, grind =]
theorem vervaatPin_apply (γ : C(unitInterval, ℝ)) (t : unitInterval) :
    vervaatPin γ t = γ t - (1 - (t : ℝ)) * γ 0 - (t : ℝ) * γ 1 := rfl

/-- `vervaatPin γ` vanishes at `t = 0`. -/
theorem vervaatPin_zero (γ : C(unitInterval, ℝ)) : vervaatPin γ 0 = 0 := by
  simp

/-- `vervaatPin γ` vanishes at `t = 1`. -/
theorem vervaatPin_one (γ : C(unitInterval, ℝ)) : vervaatPin γ 1 = 0 := by
  simp

/-- `vervaatPin γ` fixes `γ` whenever `γ 0 = 0 ∧ γ 1 = 0`. -/
theorem vervaatPin_eq_self {γ : C(unitInterval, ℝ)} (h0 : γ 0 = 0) (h1 : γ 1 = 0) :
    vervaatPin γ = γ := by
  ext t; simp [h0, h1]

/-- `vervaatPin` is idempotent. -/
@[simp]
theorem vervaatPin_idem (γ : C(unitInterval, ℝ)) : vervaatPin (vervaatPin γ) = vervaatPin γ :=
  vervaatPin_eq_self (vervaatPin_zero γ) (vervaatPin_one γ)

/-- `vervaatPin : C(unitInterval, ℝ) → C(unitInterval, ℝ)` is continuous. -/
@[continuity, fun_prop]
theorem continuous_vervaatPin : Continuous vervaatPin := by
  refine ContinuousMap.continuous_of_continuous_uncurry vervaatPin ?_
  change Continuous (fun p : C(unitInterval, ℝ) × unitInterval ↦
    p.1 p.2 - (1 - (p.2 : ℝ)) * p.1 0 - (p.2 : ℝ) * p.1 1)
  have hev0 : Continuous (fun p : C(unitInterval, ℝ) × unitInterval ↦ p.1 0) :=
    (continuous_eval_const 0).comp continuous_fst
  have hev1 : Continuous (fun p : C(unitInterval, ℝ) × unitInterval ↦ p.1 1) :=
    (continuous_eval_const 1).comp continuous_fst
  have ht : Continuous (fun p : C(unitInterval, ℝ) × unitInterval ↦ (p.2 : ℝ)) :=
    continuous_subtypeVal.comp continuous_snd
  exact (continuous_eval.sub ((continuous_const.sub ht).mul hev0)).sub (ht.mul hev1)

/-- **Cyclic shift** of the endpoint-pinned path `γ' = vervaatPin γ` starting at `τ : unitInterval`,
setting `(vervaatCyclicShift τ γ) t = γ' (τ + t mod 1) - γ' τ`. -/
def vervaatCyclicShift (τ : unitInterval) (γ : C(unitInterval, ℝ)) : C(unitInterval, ℝ) where
  toFun t :=
    if (τ : ℝ) + (t : ℝ) ≤ 1 then
      vervaatPin γ (Set.projIcc 0 1 zero_le_one ((τ : ℝ) + (t : ℝ))) - vervaatPin γ τ
    else
      vervaatPin γ (Set.projIcc 0 1 zero_le_one ((τ : ℝ) + (t : ℝ) - 1)) - vervaatPin γ τ
  continuous_toFun := by
    have hproj : Continuous (Set.projIcc (0 : ℝ) 1 zero_le_one) := by fun_prop
    have h1 : Continuous (fun t : unitInterval ↦
        vervaatPin γ (Set.projIcc 0 1 zero_le_one ((τ : ℝ) + (t : ℝ))) - vervaatPin γ τ) :=
      ((vervaatPin γ).continuous.comp
        (hproj.comp (continuous_const.add continuous_subtypeVal))).sub continuous_const
    have h2 : Continuous (fun t : unitInterval ↦
        vervaatPin γ (Set.projIcc 0 1 zero_le_one ((τ : ℝ) + (t : ℝ) - 1)) - vervaatPin γ τ) :=
      ((vervaatPin γ).continuous.comp
        (hproj.comp ((continuous_const.add continuous_subtypeVal).sub continuous_const))).sub
        continuous_const
    refine Continuous.if_le h1 h2 (continuous_const.add continuous_subtypeVal) continuous_const
      fun t ht ↦ ?_
    have ht' : (τ : ℝ) + (t : ℝ) = 1 := ht
    rw [ht', sub_self]
    have hproj1 : Set.projIcc (0 : ℝ) 1 zero_le_one 1 = 1 := by ext; simp
    have hproj0 : Set.projIcc (0 : ℝ) 1 zero_le_one 0 = 0 := by ext; simp
    rw [hproj1, hproj0, vervaatPin_one, vervaatPin_zero]

/-- Definitional unfolding of `vervaatCyclicShift`. -/
theorem vervaatCyclicShift_def (τ : unitInterval) (γ : C(unitInterval, ℝ)) (t : unitInterval) :
    vervaatCyclicShift τ γ t =
      if h : (τ : ℝ) + (t : ℝ) ≤ 1 then
        vervaatPin γ ⟨(τ : ℝ) + (t : ℝ), add_nonneg τ.property.1 t.property.1, h⟩ - vervaatPin γ τ
      else
        vervaatPin γ ⟨(τ : ℝ) + (t : ℝ) - 1, sub_nonneg.mpr (not_le.mp h).le,
          by linarith [τ.property.2, t.property.2]⟩ - vervaatPin γ τ := by
  change (if (τ : ℝ) + (t : ℝ) ≤ 1 then _ else _) = _
  by_cases h : (τ : ℝ) + (t : ℝ) ≤ 1
  · simp only [h, ↓reduceIte, ↓reduceDIte]
    congr 2; apply Subtype.ext
    rw [Set.coe_projIcc, min_eq_right h, max_eq_right (add_nonneg τ.property.1 t.property.1)]
  · simp only [h, ↓reduceIte, ↓reduceDIte]
    congr 2; apply Subtype.ext
    rw [Set.coe_projIcc, min_eq_right (by linarith [τ.property.2, t.property.2] : (τ : ℝ) +
        (t : ℝ) - 1 ≤ 1),
      max_eq_right (sub_nonneg.mpr (not_le.mp h).le)]

/-- Joint continuity of `(τ, γ) ↦ vervaatCyclicShift τ γ` on `unitInterval × C(unitInterval, ℝ)`. -/
@[continuity, fun_prop]
theorem continuous_vervaatCyclicShift :
    Continuous (fun p : unitInterval × C(unitInterval, ℝ) ↦ vervaatCyclicShift p.1 p.2) := by
  refine ContinuousMap.continuous_of_continuous_uncurry _ ?_
  change Continuous (fun p : (unitInterval × C(unitInterval, ℝ)) × unitInterval ↦
    if (p.1.1 : ℝ) + (p.2 : ℝ) ≤ 1 then
      vervaatPin p.1.2 (Set.projIcc 0 1 zero_le_one ((p.1.1 : ℝ) + (p.2 : ℝ))) -
        vervaatPin p.1.2 p.1.1
    else
      vervaatPin p.1.2 (Set.projIcc 0 1 zero_le_one ((p.1.1 : ℝ) + (p.2 : ℝ) - 1)) -
        vervaatPin p.1.2 p.1.1)
  have hproj : Continuous (Set.projIcc (0 : ℝ) 1 zero_le_one) := by fun_prop
  have hpin : Continuous (fun p : (unitInterval × C(unitInterval, ℝ)) × unitInterval ↦
      vervaatPin p.1.2) := continuous_vervaatPin.comp (continuous_snd.comp continuous_fst)
  have hτ : Continuous (fun p : (unitInterval × C(unitInterval, ℝ)) × unitInterval ↦
      p.1.1) := continuous_fst.comp continuous_fst
  have hτR : Continuous (fun p : (unitInterval × C(unitInterval, ℝ)) × unitInterval ↦
      (p.1.1 : ℝ)) := continuous_subtypeVal.comp hτ
  have htR : Continuous (fun p : (unitInterval × C(unitInterval, ℝ)) × unitInterval ↦
      (p.2 : ℝ)) := continuous_subtypeVal.comp continuous_snd
  have hf₁ : Continuous (fun p : (unitInterval × C(unitInterval, ℝ)) × unitInterval ↦
      vervaatPin p.1.2 (Set.projIcc 0 1 zero_le_one ((p.1.1 : ℝ) + (p.2 : ℝ))) -
        vervaatPin p.1.2 p.1.1) :=
    (continuous_eval.comp (hpin.prodMk (hproj.comp (hτR.add htR)))).sub
      (continuous_eval.comp (hpin.prodMk hτ))
  have hf₂ : Continuous (fun p : (unitInterval × C(unitInterval, ℝ)) × unitInterval ↦
      vervaatPin p.1.2 (Set.projIcc 0 1 zero_le_one ((p.1.1 : ℝ) + (p.2 : ℝ) - 1)) -
        vervaatPin p.1.2 p.1.1) :=
    (continuous_eval.comp (hpin.prodMk (hproj.comp ((hτR.add htR).sub continuous_const)))).sub
      (continuous_eval.comp (hpin.prodMk hτ))
  refine Continuous.if_le hf₁ hf₂ (hτR.add htR) continuous_const fun p hp ↦ ?_
  have hp' : (p.1.1 : ℝ) + (p.2 : ℝ) = 1 := hp
  rw [hp', sub_self]
  have h1 : Set.projIcc (0 : ℝ) 1 zero_le_one 1 = 1 := by ext; simp
  have h0 : Set.projIcc (0 : ℝ) 1 zero_le_one 0 = 0 := by ext; simp
  rw [h1, h0, vervaatPin_one, vervaatPin_zero]

/-- **Vervaat transformation** on `C(unitInterval, ℝ)`: pins endpoints via `vervaatPin` and
cyclically shifts to the earliest global minimizer `unitIntervalArgmin (vervaatPin γ)`. -/
def vervaatTransform (γ : C(unitInterval, ℝ)) : C(unitInterval, ℝ) :=
  vervaatCyclicShift (unitIntervalArgmin (vervaatPin γ)) γ

/-- Definitional unfolding of `vervaatTransform`. -/
theorem vervaatTransform_def (γ : C(unitInterval, ℝ)) :
    vervaatTransform γ = vervaatCyclicShift (unitIntervalArgmin (vervaatPin γ)) γ := rfl

/-- Pointwise evaluation of `vervaatTransform γ` at `t : unitInterval`. -/
theorem vervaatTransform_apply (γ : C(unitInterval, ℝ)) (t : unitInterval) :
    vervaatTransform γ t =
      if h : (unitIntervalArgmin (vervaatPin γ) : ℝ) + (t : ℝ) ≤ 1 then
        vervaatPin γ ⟨(unitIntervalArgmin (vervaatPin γ) : ℝ) + (t : ℝ),
          add_nonneg (unitIntervalArgmin (vervaatPin γ)).property.1 t.property.1, h⟩ -
          vervaatPin γ (unitIntervalArgmin (vervaatPin γ))
      else
        vervaatPin γ ⟨(unitIntervalArgmin (vervaatPin γ) : ℝ) + (t : ℝ) - 1,
          sub_nonneg.mpr (not_le.mp h).le,
          by linarith [(unitIntervalArgmin (vervaatPin γ)).property.2, t.property.2]⟩ -
          vervaatPin γ (unitIntervalArgmin (vervaatPin γ)) :=
  vervaatCyclicShift_def _ γ t

/-- `vervaatTransform γ` vanishes at `t = 0`. -/
@[simp]
theorem vervaatTransform_zero (γ : C(unitInterval, ℝ)) : vervaatTransform γ 0 = 0 := by
  rw [vervaatTransform_apply]
  have h0 : ((0 : unitInterval) : ℝ) = 0 := rfl
  have hle : (unitIntervalArgmin (vervaatPin γ) : ℝ) + ((0 : unitInterval) : ℝ) ≤ 1 := by
    rw [h0, add_zero]; exact (unitIntervalArgmin (vervaatPin γ)).property.2
  rw [dite_eq_left_of_eq_true (eq_true hle)]
  have hsub : (⟨(unitIntervalArgmin (vervaatPin γ) : ℝ) + ((0 : unitInterval) : ℝ),
      add_nonneg (unitIntervalArgmin (vervaatPin γ)).property.1 (0 : unitInterval).property.1,
        hle⟩ : unitInterval) =
      unitIntervalArgmin (vervaatPin γ) := by ext; simp
  rw [hsub, sub_self]

/-- `vervaatTransform γ` vanishes at `t = 1`. -/
@[simp]
theorem vervaatTransform_one (γ : C(unitInterval, ℝ)) : vervaatTransform γ 1 = 0 := by
  rw [vervaatTransform_apply]
  have h1coe : ((1 : unitInterval) : ℝ) = 1 := rfl
  rcases eq_or_lt_of_le (unitIntervalArgmin (vervaatPin γ)).property.1 with h0 | hpos
  · have hτ0 : unitIntervalArgmin (vervaatPin γ) = 0 := Subtype.ext h0.symm
    have hle : (unitIntervalArgmin (vervaatPin γ) : ℝ) + ((1 : unitInterval) : ℝ) ≤ 1 := by
      simp [hτ0]
    rw [dite_eq_left_of_eq_true (eq_true hle)]
    have h1 : (⟨(unitIntervalArgmin (vervaatPin γ) : ℝ) + ((1 : unitInterval) : ℝ),
        add_nonneg (unitIntervalArgmin (vervaatPin γ)).property.1
            (1 : unitInterval).property.1, hle⟩ :
        unitInterval) = 1 := by ext; simp [hτ0]
    rw [h1, hτ0, vervaatPin_one, vervaatPin_zero, sub_self]
  · have hnot : ¬ (unitIntervalArgmin (vervaatPin γ) : ℝ) + ((1 : unitInterval) : ℝ) ≤ 1 := by
      rw [h1coe]; linarith
    rw [dite_eq_right_of_eq_false (eq_false hnot)]
    have hτ' : (⟨(unitIntervalArgmin (vervaatPin γ) : ℝ) + ((1 : unitInterval) : ℝ) - 1,
        sub_nonneg.mpr (not_le.mp hnot).le,
        by linarith [(unitIntervalArgmin (vervaatPin γ)).property.2,
            (1 : unitInterval).property.2]⟩ :
        unitInterval) = unitIntervalArgmin (vervaatPin γ) := by ext; simp
    rw [hτ', sub_self]

/-- Nonnegativity of `vervaatTransform γ` everywhere on `[0, 1]`. -/
theorem vervaatTransform_nonneg (γ : C(unitInterval, ℝ)) (t : unitInterval) :
    0 ≤ vervaatTransform γ t := by
  rw [vervaatTransform_apply]
  split_ifs with h
  · exact sub_nonneg.mpr (apply_globalArgmin_le (vervaatPin γ) _)
  · exact sub_nonneg.mpr (apply_globalArgmin_le (vervaatPin γ) _)

/-- If `vervaatPin γ` has a unique global minimizer, then `0 < vervaatTransform γ t` for every
interior time `t ∈ Set.Ioo (0 : unitInterval) 1`. -/
theorem vervaatTransform_pos_of_unique_globalArgmin {γ : C(unitInterval, ℝ)}
    (huniq : ∀ u : unitInterval, vervaatPin γ u = vervaatPin γ (unitIntervalArgmin (vervaatPin γ)) →
      u = unitIntervalArgmin (vervaatPin γ))
    {t : unitInterval} (ht : t ∈ Set.Ioo (0 : unitInterval) 1) :
    0 < vervaatTransform γ t := by
  rw [vervaatTransform_apply]
  have ht0 : (0 : ℝ) < (t : ℝ) := ht.1
  have ht1 : (t : ℝ) < 1 := ht.2
  split_ifs with h
  · let u : unitInterval := ⟨(unitIntervalArgmin (vervaatPin γ) : ℝ) + (t : ℝ),
      add_nonneg (unitIntervalArgmin (vervaatPin γ)).property.1 t.property.1, h⟩
    have hne : u ≠ unitIntervalArgmin (vervaatPin γ) := fun hu ↦
      ht0.ne' (by have := congrArg Subtype.val hu; dsimp [u] at this; linarith)
    exact sub_pos.mpr (lt_of_le_of_ne (apply_globalArgmin_le (vervaatPin γ) u)
      fun heq ↦ hne (huniq u heq.symm))
  · let u : unitInterval := ⟨(unitIntervalArgmin (vervaatPin γ) : ℝ) + (t : ℝ) - 1,
      sub_nonneg.mpr (not_le.mp h).le,
      by linarith [(unitIntervalArgmin (vervaatPin γ)).property.2, t.property.2]⟩
    have hne : u ≠ unitIntervalArgmin (vervaatPin γ) := fun hu ↦
      ht1.ne (by have := congrArg Subtype.val hu; dsimp [u] at this; linarith)
    exact sub_pos.mpr (lt_of_le_of_ne (apply_globalArgmin_le (vervaatPin γ) u)
      fun heq ↦ hne (huniq u heq.symm))

/-- Borel measurability of `vervaatTransform : C(unitInterval, ℝ) → C(unitInterval, ℝ)`. -/
@[fun_prop]
theorem measurable_vervaatTransform : Measurable vervaatTransform :=
  continuous_vervaatCyclicShift.measurable.comp
    ((measurable_globalArgmin.comp continuous_vervaatPin.measurable).prodMk measurable_id)

/-- **Standard Brownian excursion probability measure** on `C(unitInterval, ℝ)`, defined as the
pushforward of `stdBrownianBridgeMeasure` under `vervaatTransform`. -/
def vervaatExcursionMeasure : ProbabilityMeasure C(unitInterval, ℝ) :=
  stdBrownianBridgeMeasure.map vervaatTransform

/-- Definitional unfolding of `vervaatExcursionMeasure`. -/
theorem vervaatExcursionMeasure_def :
    vervaatExcursionMeasure = stdBrownianBridgeMeasure.map vervaatTransform := rfl

/-- Coercion of `vervaatExcursionMeasure` to `Measure C(unitInterval, ℝ)`. -/
@[simp, grind =]
theorem coe_vervaatExcursionMeasure :
    (vervaatExcursionMeasure : Measure C(unitInterval, ℝ)) =
      (stdBrownianBridgeMeasure : Measure C(unitInterval, ℝ)).map vervaatTransform := rfl

end VervaatTransform

/-! ### 3. Bridge Endpoint, Time-Reversal, and Running-Maximum Regularity -/

section BridgeEndpointRegularity

/-- Path-space restriction of `gluedWienerProcess` to `C(unitInterval, ℝ)`. -/
private def gluedRestrict : (ℕ → C(unitInterval, ℝ)) → C(unitInterval, ℝ) :=
  unitIntervalRestrict gluedWienerProcess continuous_gluedWienerProcess

private lemma measurable_gluedRestrict : Measurable gluedRestrict :=
  measurable_unitIntervalRestrict continuous_gluedWienerProcess measurable_gluedWienerProcess

private lemma map_gluedRestrict :
    stdWienerInfinitePi.map gluedRestrict = (stdWienerMeasure : Measure C(unitInterval, ℝ)) :=
  (hasLaw_unitIntervalRestrict_stdWienerMeasure isPreBrownianReal_gluedWienerProcess
    continuous_gluedWienerProcess).map_eq

private lemma stdBrownianBridgeMeasure_eq_map_glued :
    (stdBrownianBridgeMeasure : Measure C(unitInterval, ℝ)) =
      stdWienerInfinitePi.map (bridgeProjCLM ∘ gluedRestrict) := by
  rw [coe_stdBrownianBridgeMeasure, ← map_gluedRestrict,
    Measure.map_map bridgeProjCLM.continuous.measurable measurable_gluedRestrict]

private lemma bridgeProjCLM_gluedRestrict_apply (ω : ℕ → C(unitInterval, ℝ)) (t : unitInterval) :
    (bridgeProjCLM (gluedRestrict ω)) t =
      brownianBridge 1 gluedWienerProcess ⟨t.val, t.property.1⟩ ω := by
  have ht_le : (⟨t.val, t.property.1⟩ : ℝ≥0) ≤ 1 :=
      NNReal.coe_le_coe.mp (show t.val ≤ 1 from t.property.2)
  simp only [bridgeProjCLM_apply, gluedRestrict, unitIntervalRestrict_apply]
  rw [brownianBridge_of_le (zero_lt_one : (0 : ℝ≥0) < 1) ht_le,
    show (⟨(1 : unitInterval).val, (1 : unitInterval).property.1⟩ : ℝ≥0) = 1 from by ext; simp]
  simp; rfl

/-- Almost every path under `stdBrownianBridgeMeasure` vanishes at both endpoints `0` and `1`. -/
theorem ae_eval_zero_one_stdBrownianBridge :
    ∀ᵐ (γ : C(unitInterval, ℝ)) ∂(stdBrownianBridgeMeasure : Measure C(unitInterval, ℝ)),
      γ 0 = 0 ∧ γ 1 = 0 := by
  have h0 : ∀ᵐ (γ : C(unitInterval, ℝ)) ∂(stdBrownianBridgeMeasure : Measure C(unitInterval, ℝ)),
      γ 0 = 0 := by
    have hlaw : HasLaw (fun γ : C(unitInterval, ℝ) ↦ γ 0) (gaussianReal 0 (0 : ℝ≥0))
        stdBrownianBridgeMeasure := by
      refine ⟨(ContinuousMap.measurable_eval 0).aemeasurable, ?_⟩
      rw [(hasLaw_eval_stdBrownianBridgeMeasure 0).map_eq]
      congr 1; apply NNReal.coe_injective; simp; rfl
    rw [gaussianReal_zero_var] at hlaw
    exact hlaw.ae_eq_of_dirac
  have h1 : ∀ᵐ (γ : C(unitInterval, ℝ)) ∂(stdBrownianBridgeMeasure : Measure C(unitInterval, ℝ)),
      γ 1 = 0 := by
    have hlaw : HasLaw (fun γ : C(unitInterval, ℝ) ↦ γ 1) (gaussianReal 0 (0 : ℝ≥0))
        stdBrownianBridgeMeasure := by
      refine ⟨(ContinuousMap.measurable_eval 1).aemeasurable, ?_⟩
      rw [(hasLaw_eval_stdBrownianBridgeMeasure 1).map_eq]
      congr 1; apply NNReal.coe_injective; simp; rfl
    rw [gaussianReal_zero_var] at hlaw
    exact hlaw.ae_eq_of_dirac
  exact h0.and h1

/-- Time reversal `γ ↦ (t ↦ γ (1 - t))` on `C(unitInterval, ℝ)`. -/
def bridgeReverse (γ : C(unitInterval, ℝ)) : C(unitInterval, ℝ) :=
  γ.comp ⟨unitInterval.symm, unitInterval.continuous_symm⟩

/-- Pointwise evaluation of `bridgeReverse`. -/
@[simp, grind =]
theorem bridgeReverse_apply (γ : C(unitInterval, ℝ)) (t : unitInterval) :
    bridgeReverse γ t = γ (unitInterval.symm t) := rfl

/-- `bridgeReverse` is an involution on `C(unitInterval, ℝ)`. -/
@[simp]
theorem bridgeReverse_bridgeReverse (γ : C(unitInterval, ℝ)) :
    bridgeReverse (bridgeReverse γ) = γ := by
  ext t; simp

/-- `bridgeReverse : C(unitInterval, ℝ) → C(unitInterval, ℝ)` is continuous. -/
@[continuity, fun_prop]
theorem continuous_bridgeReverse : Continuous bridgeReverse :=
  ContinuousMap.continuous_precomp ⟨unitInterval.symm, unitInterval.continuous_symm⟩

/-- **Time-reversal invariance of `stdBrownianBridgeMeasure`** on `C(unitInterval, ℝ)`. -/
theorem stdBrownianBridgeMeasure_map_bridgeReverse :
    (stdBrownianBridgeMeasure : Measure C(unitInterval, ℝ)).map bridgeReverse =
      stdBrownianBridgeMeasure := by
  refine Measure.eq_iff_forall_finset_map_evalFinset_eq.mpr fun J ↦ ?_
  rw [Measure.map_map (ContinuousMap.measurable_evalFinset J) continuous_bridgeReverse.measurable,
    stdBrownianBridgeMeasure_eq_map_glued,
    Measure.map_map ((ContinuousMap.measurable_evalFinset J).comp
      continuous_bridgeReverse.measurable)
      (bridgeProjCLM.continuous.measurable.comp measurable_gluedRestrict),
    Measure.map_map (ContinuousMap.measurable_evalFinset J)
      (bridgeProjCLM.continuous.measurable.comp measurable_gluedRestrict)]
  let Jnn : Finset ℝ≥0 := J.image (fun t : unitInterval ↦ (⟨t.val, t.property.1⟩ : ℝ≥0))
  have hid := identDistrib_restrict_timeReversedBridge isPreBrownianReal_gluedWienerProcess
    (zero_lt_one : (0 : ℝ≥0) < 1) Jnn
  let π : (Jnn → ℝ) → (J → ℝ) :=
      fun x t ↦ x ⟨⟨t.val.val, t.val.property.1⟩, Finset.mem_image_of_mem _ t.property⟩
  have hπ : Measurable π := measurable_pi_iff.mpr fun t ↦ measurable_pi_apply _
  have hcomp_rev :
      ((ContinuousMap.evalFinset J ∘ bridgeReverse) ∘ (bridgeProjCLM ∘ gluedRestrict)) =
        π ∘ (fun ω ↦ Jnn.restrict (timeReversedBridge 1 gluedWienerProcess · ω)) := by
    ext ω t
    simp only [Function.comp_apply, ContinuousMap.evalFinset_apply, Finset.restrict_def,
      bridgeReverse_apply, π, timeReversedBridge_def]
    let u : ℝ≥0 := ⟨t.val.val, t.val.property.1⟩
    have ht_le : u ≤ 1 := NNReal.coe_le_coe.mp (show t.val.val ≤ 1 from t.val.property.2)
    have hsymm_nn : (⟨(unitInterval.symm t.val).val, (unitInterval.symm t.val).property.1⟩ : ℝ≥0) =
        (1 : ℝ≥0) - min u (1 : ℝ≥0) := by
      apply NNReal.coe_injective
      change (unitInterval.symm t.val : ℝ) = (((1 : ℝ≥0) - min u (1 : ℝ≥0) : ℝ≥0) : ℝ)
      rw [min_eq_left ht_le, NNReal.coe_sub ht_le]
      rfl
    rw [bridgeProjCLM_gluedRestrict_apply ω (unitInterval.symm t.val), hsymm_nn]
  have hcomp_fwd :
      (ContinuousMap.evalFinset J ∘ (bridgeProjCLM ∘ gluedRestrict)) =
        π ∘ (fun ω ↦ Jnn.restrict (brownianBridge 1 gluedWienerProcess · ω)) := by
    ext ω t
    simp only [Function.comp_apply, ContinuousMap.evalFinset_apply, Finset.restrict_def, π]
    exact bridgeProjCLM_gluedRestrict_apply ω t.val
  rw [hcomp_rev, hcomp_fwd]
  exact (hid.comp hπ).map_eq

private lemma gaussianReal_map_inv_sqrt_Icc {v : ℝ≥0} (hv : 0 < v) (r : ℝ) :
    gaussianReal 0 v (Set.Icc (-r) r) =
      gaussianReal 0 1 (Set.Icc (-(r / Real.sqrt (v : ℝ))) (r / Real.sqrt (v : ℝ))) := by
  have hv_pos : 0 < (v : ℝ) := NNReal.coe_pos.mpr hv
  have hsqrt : 0 < Real.sqrt (v : ℝ) := Real.sqrt_pos.mpr hv_pos
  have hmap : (gaussianReal 0 v).map (fun x : ℝ ↦ (Real.sqrt (v : ℝ))⁻¹ * x) =
      gaussianReal 0 1 := by
    rw [gaussianReal_map_const_mul]
    congr 1
    · ring
    · ext; change ((Real.sqrt (v : ℝ))⁻¹) ^ 2 * (v : ℝ) = 1
      rw [inv_pow, Real.sq_sqrt hv_pos.le, inv_mul_cancel₀ hv_pos.ne']
  rw [← hmap, Measure.map_apply (measurable_const_mul _) measurableSet_Icc]
  congr 1; ext x
  simp only [mem_preimage, mem_Icc, div_eq_inv_mul]
  constructor
  · rintro ⟨h1, h2⟩
    refine ⟨?_, mul_le_mul_of_nonneg_left h2 (inv_pos.mpr hsqrt).le⟩
    have h := mul_le_mul_of_nonneg_left h1 (inv_pos.mpr hsqrt).le
    linarith [show (Real.sqrt (v : ℝ))⁻¹ * -r = -((Real.sqrt (v : ℝ))⁻¹ * r) by ring]
  · rintro ⟨h1, h2⟩
    refine ⟨?_, ?_⟩
    · have h := mul_le_mul_of_nonneg_left h1 hsqrt.le
      have h' : Real.sqrt (v : ℝ) * ((Real.sqrt (v : ℝ))⁻¹ * x) = x := by
        rw [← mul_assoc, mul_inv_cancel₀ hsqrt.ne', one_mul]
      linarith [show Real.sqrt (v : ℝ) * -((Real.sqrt (v : ℝ))⁻¹ * r) = -r by
        rw [mul_neg, ← mul_assoc, mul_inv_cancel₀ hsqrt.ne', one_mul]]
    · have h := mul_le_mul_of_nonneg_left h2 hsqrt.le
      have h1' : Real.sqrt (v : ℝ) * ((Real.sqrt (v : ℝ))⁻¹ * x) = x := by
        rw [← mul_assoc, mul_inv_cancel₀ hsqrt.ne', one_mul]
      have h2' : Real.sqrt (v : ℝ) * ((Real.sqrt (v : ℝ))⁻¹ * r) = r := by
        rw [← mul_assoc, mul_inv_cancel₀ hsqrt.ne', one_mul]
      linarith

/-- For fixed `x < y` in `unitInterval` and slope `l : ℝ`, `stdBrownianBridgeMeasure`-almost no
path satisfies `γ x + l * x ≤ γ t + l * t` throughout `Set.Icc x y`. -/
theorem ae_not_min_at_left_of_bridge_drift {x y : unitInterval} (hxy : x < y) (l : ℝ) :
    (stdBrownianBridgeMeasure : Measure C(unitInterval, ℝ))
      {γ : C(unitInterval, ℝ) | ∀ t ∈ Set.Icc x y, γ x + l * (x : ℝ) ≤ γ t + l * (t : ℝ)} = 0 := by
  let E : Set C(unitInterval, ℝ) :=
    {γ | ∀ t ∈ Set.Icc x y, γ x + l * (x : ℝ) ≤ γ t + l * (t : ℝ)}
  have hE_closed : IsClosed E := by
    have hE_eq : E = ⋂ t ∈ Set.Icc x y,
        {γ : C(unitInterval, ℝ) | γ x + l * (x : ℝ) ≤ γ t + l * (t : ℝ)} := by
      ext γ; simp [E]
    rw [hE_eq]
    refine isClosed_biInter fun (t : unitInterval) _ ↦ isClosed_le
      ((continuous_eval_const x).add continuous_const)
      ((continuous_eval_const t).add continuous_const)
  rw [stdBrownianBridgeMeasure_eq_map_glued,
    Measure.map_apply (bridgeProjCLM.continuous.measurable.comp measurable_gluedRestrict)
      hE_closed.measurableSet]
  let x₀ : ℝ≥0 := ⟨x.val, x.property.1⟩
  let τ : (ℕ → C(unitInterval, ℝ)) → WithTop ℝ≥0 := fun _ ↦ (x₀ : WithTop ℝ≥0)
  let S : ℝ≥0 → (ℕ → C(unitInterval, ℝ)) → ℝ := fun s ω ↦
    -shiftedBrownian gluedWienerProcess τ s ω
  have hmeas_w : ∀ t, StronglyMeasurable (gluedWienerProcess t) :=
    fun t ↦ (measurable_gluedWienerProcess t).stronglyMeasurable
  have hfilt_w := isPreBrownianReal_gluedWienerProcess.isFilteredPreBrownianReal_natural hmeas_w
  have hτ_stop : IsStoppingTime (Filtration.natural gluedWienerProcess hmeas_w) τ :=
    isStoppingTime_const (Filtration.natural gluedWienerProcess hmeas_w) x₀
  have hS_bm : IsBrownianReal S stdWienerInfinitePi :=
    (hfilt_w.isBrownianReal_shiftedBrownian (Eventually.of_forall continuous_gluedWienerProcess)
      hτ_stop (Eventually.of_forall fun _ ↦ WithTop.coe_ne_top)).neg
  have hS_cont : ∀ ω, Continuous (S · ω) := fun ω ↦
    ((continuous_gluedWienerProcess ω).comp (continuous_id.add continuous_const)).sub
      continuous_const |>.neg
  have hS_zero : ∀ ω, S 0 ω = 0 := fun ω ↦ by
    change -(gluedWienerProcess (0 + x₀) ω - gluedWienerProcess x₀ ω) = 0
    rw [zero_add, sub_self, neg_zero]
  have hS_sm : ∀ s, StronglyMeasurable (S s) := fun s ↦ by
    have hS_fun : S s = fun ω ↦ -(gluedWienerProcess (s + x₀) ω - gluedWienerProcess x₀ ω) := rfl
    rw [hS_fun]
    exact ((measurable_gluedWienerProcess (s + x₀)).sub
      (measurable_gluedWienerProcess x₀)).neg.stronglyMeasurable
  have hS_filt := hS_bm.toIsPreBrownianReal.isFilteredPreBrownianReal_natural hS_sm
  have hN_null : ∀ N : ℕ,
      stdWienerInfinitePi ({ω | |gluedWienerProcess 1 ω - l| ≤ (N : ℝ)} ∩
        ((bridgeProjCLM ∘ gluedRestrict) ⁻¹' E)) = 0 := fun N ↦ by
    let T : ℕ → ℝ≥0 := fun m ↦
      ⟨((y : ℝ) - (x : ℝ)) / ((m : ℝ) + 1),
        div_nonneg (sub_nonneg.mpr (Subtype.coe_le_coe.mpr hxy.le)) (by positivity)⟩
    have hT_pos (m : ℕ) : 0 < T m := by
      rw [← NNReal.coe_pos]
      exact div_pos (sub_pos.mpr (Subtype.coe_lt_coe.mpr hxy)) (by positivity)
    have hsub (m : ℕ) :
        {ω | |gluedWienerProcess 1 ω - l| ≤ (N : ℝ)} ∩
          ((bridgeProjCLM ∘ gluedRestrict) ⁻¹' E) ⊆
          {ω | processRunningMax S (T m) ω ≤ (T m : ℝ) * (N : ℝ)} := by
      rintro ω ⟨hbd, hE⟩
      refine (processRunningMax_le_iff (hS_cont ω) (T m) ((T m : ℝ) * (N : ℝ))).mpr
        fun s ⟨_, hsT⟩ ↦ ?_
      have hs_le_yx : (s : ℝ) ≤ (y : ℝ) - (x : ℝ) :=
        (NNReal.coe_le_coe.mpr hsT).trans (div_le_self
          (sub_nonneg.mpr (Subtype.coe_le_coe.mpr hxy.le))
          (by linarith [show (0 : ℝ) ≤ m from Nat.cast_nonneg m]))
      let t : unitInterval := ⟨(x : ℝ) + (s : ℝ),
        add_nonneg x.property.1 s.coe_nonneg, by linarith [y.property.2]⟩
      have ht_mem : t ∈ Set.Icc x y :=
        ⟨Subtype.coe_le_coe.mp (by dsimp [t]; linarith [s.coe_nonneg]),
          Subtype.coe_le_coe.mp (by dsimp [t]; linarith)⟩
      have hineq := hE t ht_mem
      simp only [Function.comp_apply, bridgeProjCLM_gluedRestrict_apply] at hineq
      have hxt_eq : (⟨t.val, t.property.1⟩ : ℝ≥0) = s + x₀ :=
        NNReal.coe_injective (by change (x : ℝ) + (s : ℝ) = (s : ℝ) + (x : ℝ); ring)
      have hx_le1 : (x₀ : ℝ≥0) ≤ 1 := NNReal.coe_le_coe.mp (show x.val ≤ 1 from x.property.2)
      have ht_le1 : (⟨t.val, t.property.1⟩ : ℝ≥0) ≤ 1 :=
          NNReal.coe_le_coe.mp (show t.val ≤ 1 from t.property.2)
      rw [brownianBridge_of_le (zero_lt_one : (0 : ℝ≥0) < 1) hx_le1,
        brownianBridge_of_le (zero_lt_one : (0 : ℝ≥0) < 1) ht_le1, hxt_eq] at hineq
      have hS_eq : S s ω = -(gluedWienerProcess (s + x₀) ω - gluedWienerProcess x₀ ω) := rfl
      have hdiff : S s ω ≤ (s : ℝ) * (l - gluedWienerProcess 1 ω) := by
        rw [hS_eq]
        have ht_coe : (t : ℝ) = (x : ℝ) + (s : ℝ) := rfl
        have hx₀_coe : (x₀ : ℝ) = (x : ℝ) := rfl
        have hst_coe : ((s + x₀ : ℝ≥0) : ℝ) = (x : ℝ) + (s : ℝ) := by
          rw [NNReal.coe_add, hx₀_coe, add_comm]
        rw [hst_coe, hx₀_coe, ht_coe, NNReal.coe_one, div_one, div_one] at hineq
        linarith
      have hbd' : |l - gluedWienerProcess 1 ω| ≤ (N : ℝ) := by
        dsimp only [mem_ofPred_eq] at hbd
        rwa [abs_sub_comm]
      exact hdiff.trans ((mul_le_mul_of_nonneg_left (le_abs_self _) s.coe_nonneg).trans
        (mul_le_mul (NNReal.coe_le_coe.mpr hsT) hbd' (abs_nonneg _) (T m).coe_nonneg))
    have hprob (m : ℕ) :
        stdWienerInfinitePi {ω | processRunningMax S (T m) ω ≤ (T m : ℝ) * (N : ℝ)} =
          gaussianReal 0 1 (Set.Icc (-(Real.sqrt (T m : ℝ) * (N : ℝ)))
            (Real.sqrt (T m : ℝ) * (N : ℝ))) := by
      have hlaw := hS_filt.hasLaw_processRunningMax_foldedNormalMeasure hS_cont hS_zero (hT_pos m)
      have hsqrt_pos : 0 < Real.sqrt (T m : ℝ) := Real.sqrt_pos.mpr (NNReal.coe_pos.mpr (hT_pos m))
      have hsq : (Real.sqrt (T m : ℝ) ^ 2).toNNReal = T m := by
        ext; rw [Real.coe_toNNReal _ (sq_nonneg _), Real.sq_sqrt (T m).coe_nonneg]
      rw [hlaw.measure_eq measurableSet_Iic,
        TauCeti.Probability.foldedNormalMeasure_of_scale_pos hsqrt_pos, hsq]
      change ((gaussianReal 0 (T m)).map abs) (Set.Iic ((T m : ℝ) * (N : ℝ))) = _
      rw [Measure.map_apply continuous_abs.measurable measurableSet_Iic]
      have hpre : abs ⁻¹' Set.Iic ((T m : ℝ) * (N : ℝ)) =
          Set.Icc (-((T m : ℝ) * (N : ℝ))) ((T m : ℝ) * (N : ℝ)) := by ext z; exact abs_le
      rw [hpre, gaussianReal_map_inv_sqrt_Icc (hT_pos m)]
      have hdiv : (T m : ℝ) * (N : ℝ) / Real.sqrt (T m : ℝ) = Real.sqrt (T m : ℝ) * (N : ℝ) := by
        rw [div_eq_iff hsqrt_pos.ne']
        calc (T m : ℝ) * (N : ℝ) = (Real.sqrt (T m : ℝ) * Real.sqrt (T m : ℝ)) * (N : ℝ) := by
              rw [Real.mul_self_sqrt (T m).coe_nonneg]
          _ = Real.sqrt (T m : ℝ) * (N : ℝ) * Real.sqrt (T m : ℝ) := by ring
      rw [hdiv]
    let A : ℕ → Set ℝ := fun m ↦
      Set.Icc (-(Real.sqrt (T m : ℝ) * (N : ℝ))) (Real.sqrt (T m : ℝ) * (N : ℝ))
    have hA_anti : Antitone A := fun m n hmn z hz ↦ by
      have hT_anti : (T n : ℝ) ≤ (T m : ℝ) :=
        div_le_div_of_nonneg_left (sub_nonneg.mpr (Subtype.coe_le_coe.mpr hxy.le))
          (by positivity) (by exact_mod_cast Nat.add_le_add_right hmn 1)
      have hsq_le : Real.sqrt (T n : ℝ) * (N : ℝ) ≤ Real.sqrt (T m : ℝ) * (N : ℝ) :=
        mul_le_mul_of_nonneg_right (Real.sqrt_le_sqrt hT_anti) (Nat.cast_nonneg N)
      exact ⟨by linarith [hz.1], hz.2.trans hsq_le⟩
    have hA_inter : ⋂ m : ℕ, A m = {0} := by
      ext z
      simp only [mem_iInter, mem_Icc, mem_singleton_iff, A]
      constructor
      · intro hz
        have hT_lim : Tendsto (fun m : ℕ ↦ (T m : ℝ)) atTop (𝓝 0) :=
          tendsto_const_nhds.div_atTop
            (tendsto_atTop_add_const_right atTop (1 : ℝ) tendsto_natCast_atTop_atTop)
        have hlim_r : Tendsto (fun m : ℕ ↦ Real.sqrt (T m : ℝ) * (N : ℝ)) atTop (𝓝 0) := by
          simpa using ((Real.continuous_sqrt.tendsto 0).comp hT_lim).mul_const (N : ℝ)
        have hle0 : z ≤ 0 := le_of_tendsto_of_tendsto' tendsto_const_nhds hlim_r fun m ↦ (hz m).2
        have hge0 : 0 ≤ z := by
          have := le_of_tendsto_of_tendsto' hlim_r.neg tendsto_const_nhds fun m ↦ (hz m).1
          simpa using this
        exact le_antisymm hle0 hge0
      · rintro rfl m
        have hnn : 0 ≤ Real.sqrt (T m : ℝ) * (N : ℝ) := by positivity
        exact ⟨by linarith, hnn⟩
    have hlim_gauss : Tendsto (fun m : ℕ ↦ gaussianReal 0 1 (A m)) atTop (𝓝 0) := by
      have := nullSingletonClass_gaussianReal (μ := 0) (v := 1) one_ne_zero
      have h := tendsto_measure_iInter_atTop (μ := gaussianReal 0 1)
        (fun m ↦ measurableSet_Icc.nullMeasurableSet) hA_anti ⟨0, measure_ne_top _ _⟩
      rwa [hA_inter, measure_singleton] at h
    exact le_antisymm (ge_of_tendsto hlim_gauss
      (Eventually.of_forall fun m ↦ (measure_mono (hsub m)).trans_eq (hprob m))) zero_le
  have huniv :
      (bridgeProjCLM ∘ gluedRestrict) ⁻¹' E =
        ⋃ N : ℕ, {ω | |gluedWienerProcess 1 ω - l| ≤ (N : ℝ)} ∩
          ((bridgeProjCLM ∘ gluedRestrict) ⁻¹' E) := by
    ext ω
    simp only [mem_preimage, mem_iUnion, mem_inter_iff, mem_ofPred_eq]
    refine ⟨fun h ↦ ?_, fun ⟨_, _, h⟩ ↦ h⟩
    obtain ⟨N, hN⟩ := exists_nat_ge |gluedWienerProcess 1 ω - l|
    exact ⟨N, hN, h⟩
  rw [huniv]
  exact measure_iUnion_null hN_null

/-- Under `stdBrownianBridgeMeasure`, almost every path achieves a strictly negative value. -/
theorem ae_min_neg_stdBrownianBridge :
    ∀ᵐ (γ : C(unitInterval, ℝ)) ∂(stdBrownianBridgeMeasure : Measure C(unitInterval, ℝ)),
      ∃ t : unitInterval, γ t < 0 := by
  have hnull : (stdBrownianBridgeMeasure : Measure C(unitInterval, ℝ))
      {γ : C(unitInterval, ℝ) | ∀ t ∈ Set.Icc (0 : unitInterval) 1,
        γ 0 + 0 * ((0 : unitInterval) : ℝ) ≤ γ t + 0 * (t : ℝ)} = 0 :=
    ae_not_min_at_left_of_bridge_drift (zero_lt_one : (0 : unitInterval) < 1) 0
  have hae_not : ∀ᵐ (γ : C(unitInterval, ℝ))
      ∂(stdBrownianBridgeMeasure : Measure C(unitInterval, ℝ)), ∃ t : unitInterval, γ t < γ 0 := by
    rw [ae_iff]
    refine measure_mono_null (fun γ hγ ↦ ?_) hnull
    simp only [mem_ofPred_eq, not_exists, not_lt, zero_mul, add_zero] at hγ ⊢
    exact fun t _ ↦ hγ t
  filter_upwards [ae_eval_zero_one_stdBrownianBridge, hae_not] with γ ⟨h0, _⟩ ⟨t, ht⟩
  exact ⟨t, h0 ▸ ht⟩

/-- Almost every path under `stdBrownianBridgeMeasure` takes strictly negative values arbitrarily
close to both `0` and `1`. -/
theorem ae_near_zero_and_one_neg_stdBrownianBridge :
    ∀ᵐ (γ : C(unitInterval, ℝ)) ∂(stdBrownianBridgeMeasure : Measure C(unitInterval, ℝ)),
      (∀ ε : ℝ, 0 < ε → ∃ t : unitInterval, 0 < (t : ℝ) ∧ (t : ℝ) ≤ ε ∧ γ t < 0) ∧
      (∀ ε : ℝ, 0 < ε → ∃ t : unitInterval, 1 - ε ≤ (t : ℝ) ∧ (t : ℝ) < 1 ∧ γ t < 0) := by
  have h0_seq : ∀ᵐ (γ : C(unitInterval, ℝ))
      ∂(stdBrownianBridgeMeasure : Measure C(unitInterval, ℝ)),
      ∀ n : ℕ, ∃ t : unitInterval, 0 < (t : ℝ) ∧ (t : ℝ) ≤ ((n : ℝ) + 1)⁻¹ ∧ γ t < 0 := by
    refine ae_all_iff.mpr fun n ↦ ?_
    let y : unitInterval := ⟨((n : ℝ) + 1)⁻¹, by positivity,
      inv_le_one_of_one_le₀ (by linarith [show (0 : ℝ) ≤ n from Nat.cast_nonneg n])⟩
    have hy : (0 : unitInterval) < y := Subtype.coe_lt_coe.mp (by dsimp [y]; positivity)
    have hnull := ae_not_min_at_left_of_bridge_drift hy 0
    have hnot : ∀ᵐ (γ : C(unitInterval, ℝ))
        ∂(stdBrownianBridgeMeasure : Measure C(unitInterval, ℝ)),
        ∃ t ∈ Set.Icc (0 : unitInterval) y, γ t < γ 0 := by
      rw [ae_iff]
      refine measure_mono_null (fun γ hγ ↦ ?_) hnull
      simp only [mem_ofPred_eq, not_exists, not_and, not_lt, zero_mul, add_zero] at hγ ⊢
      exact hγ
    filter_upwards [ae_eval_zero_one_stdBrownianBridge, hnot] with γ ⟨h0, _⟩ ⟨t, ht, hlt⟩
    rw [h0] at hlt
    have ht0 : 0 < (t : ℝ) := lt_of_le_of_ne t.property.1 fun heq ↦
      lt_irrefl (0 : ℝ) (by rwa [show t = 0 from Subtype.ext heq.symm, h0] at hlt)
    exact ⟨t, ht0, ht.2, hlt⟩
  have h1_seq : ∀ᵐ (γ : C(unitInterval, ℝ))
      ∂(stdBrownianBridgeMeasure : Measure C(unitInterval, ℝ)),
      ∀ n : ℕ, ∃ t : unitInterval, 1 - ((n : ℝ) + 1)⁻¹ ≤ (t : ℝ) ∧ (t : ℝ) < 1 ∧ γ t < 0 := by
    have hrev : ∀ᵐ (γ : C(unitInterval, ℝ))
        ∂((stdBrownianBridgeMeasure : Measure C(unitInterval, ℝ)).map bridgeReverse),
        ∀ n : ℕ, ∃ t : unitInterval, 0 < (t : ℝ) ∧ (t : ℝ) ≤ ((n : ℝ) + 1)⁻¹ ∧ γ t < 0 := by
      rw [stdBrownianBridgeMeasure_map_bridgeReverse]
      exact h0_seq
    have hpull := ae_of_ae_map continuous_bridgeReverse.measurable.aemeasurable hrev
    filter_upwards [hpull] with γ hγ n
    obtain ⟨s, hs0, hs_le, hlt⟩ := hγ n
    refine ⟨unitInterval.symm s, ?_, ?_, hlt⟩
    · simp only [unitInterval.coe_symm_eq]; linarith
    · simp only [unitInterval.coe_symm_eq]; linarith
  filter_upwards [h0_seq, h1_seq] with γ h0 h1
  refine ⟨fun ε hε ↦ ?_, fun ε hε ↦ ?_⟩
  · obtain ⟨n, hn⟩ := exists_nat_one_div_lt hε
    obtain ⟨t, ht0, ht_le, hlt⟩ := h0 n
    exact ⟨t, ht0, ht_le.trans (by simpa [one_div] using hn.le), hlt⟩
  · obtain ⟨n, hn⟩ := exists_nat_one_div_lt hε
    obtain ⟨t, ht_ge, ht1, hlt⟩ := h1 n
    have hn' : ((n : ℝ) + 1)⁻¹ ≤ ε := by simpa [one_div] using hn.le
    exact ⟨t, by linarith, ht1, hlt⟩

/-- For fixed `x < y` in `unitInterval`, almost every Brownian bridge path does not attain its
minimum on `[x, y]` at either endpoint `x` or `y`. -/
theorem ae_interior_min_at_stdBrownianBridge {x y : unitInterval} (hxy : x < y) :
    ∀ᵐ (γ : C(unitInterval, ℝ)) ∂(stdBrownianBridgeMeasure : Measure C(unitInterval, ℝ)),
      sInf (γ '' Set.Icc x y) < γ x ∧ sInf (γ '' Set.Icc x y) < γ y := by
  have hx : ∀ᵐ (γ : C(unitInterval, ℝ))
      ∂(stdBrownianBridgeMeasure : Measure C(unitInterval, ℝ)),
      sInf (γ '' Set.Icc x y) < γ x := by
    have hnull := ae_not_min_at_left_of_bridge_drift hxy 0
    rw [ae_iff]
    refine measure_mono_null (fun (γ : C(unitInterval, ℝ)) hγ ↦ ?_) hnull
    simp only [mem_ofPred_eq, not_lt, zero_mul, add_zero] at hγ ⊢
    intro t ht
    exact hγ.trans (csInf_le (isCompact_image_Icc γ x y).bddBelow ⟨t, ht, rfl⟩)
  have hy : ∀ᵐ (γ : C(unitInterval, ℝ))
      ∂(stdBrownianBridgeMeasure : Measure C(unitInterval, ℝ)),
      sInf (γ '' Set.Icc x y) < γ y := by
    have hsymm : unitInterval.symm y < unitInterval.symm x := unitInterval.symm_lt_symm.mpr hxy
    have hnull := ae_not_min_at_left_of_bridge_drift hsymm 0
    have hrev : ∀ᵐ (γ : C(unitInterval, ℝ))
        ∂((stdBrownianBridgeMeasure : Measure C(unitInterval, ℝ)).map bridgeReverse),
        sInf (γ '' Set.Icc (unitInterval.symm y) (unitInterval.symm x)) <
          γ (unitInterval.symm y) := by
      rw [stdBrownianBridgeMeasure_map_bridgeReverse, ae_iff]
      refine measure_mono_null (fun (γ : C(unitInterval, ℝ)) hγ ↦ ?_) hnull
      simp only [mem_ofPred_eq, not_lt, zero_mul, add_zero] at hγ ⊢
      intro t ht
      exact hγ.trans (csInf_le (isCompact_image_Icc γ _ _).bddBelow ⟨t, ht, rfl⟩)
    have hpull := ae_of_ae_map continuous_bridgeReverse.measurable.aemeasurable hrev
    filter_upwards [hpull] with γ hγ
    have himg : (bridgeReverse γ) '' Set.Icc (unitInterval.symm y) (unitInterval.symm x) =
        γ '' Set.Icc x y := by
      ext z; constructor
      · rintro ⟨t, ht, rfl⟩
        exact ⟨unitInterval.symm t,
          ⟨unitInterval.le_symm_comm.mp ht.2, unitInterval.symm_le_comm.mp ht.1⟩, rfl⟩
      · rintro ⟨t, ht, rfl⟩
        exact ⟨unitInterval.symm t,
          ⟨unitInterval.symm_le_symm.mpr ht.2, unitInterval.symm_le_symm.mpr ht.1⟩, by simp⟩
    simpa [himg] using hγ
  exact hx.and hy

end BridgeEndpointRegularity

end ProbabilityTheory
