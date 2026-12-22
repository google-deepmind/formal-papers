module

public import PaperLib.Probability.ConvexOrder.Increasing

import Mathlib.MeasureTheory.Measure.Haar.OfBasis

/-!
# Fréchet Maxima, Co-monotone Sums, and Meilijson–Nádas Convex Majorization

Dependence-free extremal bounds in stochastic and increasing convex orders on `ℝ`:
1. Fréchet upper bound (`frechetMaxSurvival`), extremal law (`frechetMaxMeasure`), and explicit
   maximally dependent couplings (`frechetMaxCouplingLaw`, `frechetMaxCouplingRV`).
2. Co-monotone sum law (`comonotoneSumMeasure`), convex majorization of sums
   (`convexOrder_map_sum_comonotoneSumMeasure`, `convexOrder_map_sum_smul`), marginal monotonicity,
   and the series-parallel master theorem
   (`isIncreasingConvexOrder_map_sum_sup'_comonotoneFrechet`).
3. Meilijson–Nádas partial-sum maximum bound (`partialSumMax`, `meilijsonNadasPointwise_le`), dual
   envelope (`meilijsonNadasEnvelope`), constrained envelope, slope `-1` modification
   (`slopeNegOneMod`), and unconditional series-parallel tightness.

## Main declarations

In `namespace ProbabilityTheory`: `frechetMaxSurvival`, `frechetMaxMeasure`,
`survivalFun_map_sup'_le_frechetMaxSurvival`, `survivalFun_frechetMaxMeasure_eq`,
`isStochasticallyDominated_map_sup'_frechetMaxMeasure`,
`isIncreasingConvexOrder_map_sup'_frechetMaxMeasure`, `frechetMaxMeasure_eq_condRightMeasure`,
`frechetMaxCouplingLaw`, `frechetMaxCouplingRV`, `map_frechetMaxCouplingRV_eq`,
`map_sup'_frechetMaxCouplingRV_const_eq`, `survivalFun_map_sup'_frechetMaxCouplingRV_eq`,
`exists_sum_survivalFun_eq_one`, `comonotoneSum`, `comonotoneSumMeasure`,
`setIntegral_survivalQuantile_map_antitoneOn`, `convexOrder_map_sum_comonotoneSumMeasure`,
`convexOrder_map_sum_smul`, `isIncreasingConvexOrder_map_sum_sup'_comonotoneFrechet`,
`partialSumMax`, `meilijsonNadasPointwise_le`, `meilijsonNadasEnvelope`,
`meilijsonNadasConstrainedEnvelope`, `callPriceMeasure_partialSumMax_le_meilijsonNadasEnvelope`,
`convexOn_meilijsonNadasEnvelope`, `slopeNegOneMod`,
`callPriceMeasure_comonotoneSumMeasure_frechetMaxMeasure_eq_meilijsonNadasEnvelope`.

## References

* Isaac Meilijson, *Convex bounds for last passage percolation with dependent identically
  distributed weights*, arXiv:2603.22541 (2026) (source licensed under CC BY 4.0).
-/

@[expose] public section

open MeasureTheory Filter Set
open scoped NNReal ENNReal Topology ProbabilityTheory

namespace ProbabilityTheory

section Helpers

private lemma isProbabilityMeasure_volume_Ioo :
    IsProbabilityMeasure (volume.restrict (Set.Ioo (0 : ℝ) 1)) :=
  ⟨by rw [Measure.restrict_apply_univ, Real.volume_Ioo, sub_zero, ENNReal.ofReal_one]⟩

private lemma map_survivalQuantile_affine {μ : Measure ℝ} {a c : ℝ} (hc : 0 < c) :
    (volume.restrict (Set.Ioo (0 : ℝ) 1)).map (fun u : ℝ ↦ survivalQuantile μ (a + c * u)) =
      (ENNReal.ofReal c)⁻¹ • (volume.restrict (Set.Ioo a (a + c))).map (survivalQuantile μ) := by
  have hq := measurable_survivalQuantile μ
  have hm : Measurable (fun u : ℝ ↦ a + c * u) := by fun_prop
  have haff : (volume.restrict (Set.Ioo (0 : ℝ) 1)).map (fun u : ℝ ↦ a + c * u) =
      (ENNReal.ofReal c)⁻¹ • volume.restrict (Set.Ioo a (a + c)) := Measure.ext fun s hs ↦ by
    rw [Measure.map_apply hm hs, Measure.restrict_apply (hm hs), smul_apply,
      Measure.restrict_apply hs, smul_eq_mul,
      show (fun u : ℝ ↦ a + c * u) ⁻¹' s ∩ Set.Ioo (0 : ℝ) 1 =
        (fun u : ℝ ↦ c * u) ⁻¹' ((fun x : ℝ ↦ a + x) ⁻¹' (s ∩ Set.Ioo a (a + c))) by
        ext u; simp only [mem_inter_iff, mem_preimage, mem_Ioo]
        exact ⟨fun ⟨h, _, _⟩ ↦ ⟨h, by nlinarith, by nlinarith⟩,
          fun ⟨h, _, _⟩ ↦ ⟨h, by nlinarith, by nlinarith⟩⟩,
      Real.volume_preimage_mul_left hc.ne', abs_of_pos (inv_pos.mpr hc),
      ENNReal.ofReal_inv_of_pos hc, measure_preimage_add volume a]
  rw [show (fun u : ℝ ↦ survivalQuantile μ (a + c * u)) = survivalQuantile μ ∘ (a + c * ·) from rfl,
    ← Measure.map_map hq hm, haff, Measure.map_smul _ hq.aemeasurable]

private lemma measurable_finset_sup' {Ω ι : Type*} [MeasurableSpace Ω] {s : Finset ι}
    (hs : s.Nonempty) {X : ι → Ω → ℝ} (hX : ∀ i ∈ s, Measurable (X i)) :
    Measurable (fun ω ↦ s.sup' hs fun i ↦ X i ω) := by
  induction hs using Finset.Nonempty.cons_induction with
  | singleton a => simpa using hX a (Finset.mem_singleton_self a)
  | cons a t ha ht ih =>
    rw [show (fun ω ↦ (t.cons a ha).sup' (Finset.cons_nonempty ha) fun i ↦ X i ω) =
        fun ω ↦ max (X a ω) (t.sup' ht fun i ↦ X i ω) from
        funext fun ω ↦ Finset.sup'_cons (f := fun i ↦ X i ω) (H := ht)]
    exact (hX a (Finset.mem_cons_self a t)).max (ih fun i hi ↦ hX i (Finset.mem_cons.mpr (.inr hi)))

private lemma integrable_finset_sup' {Ω ι : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    {s : Finset ι} (hs : s.Nonempty) {X : ι → Ω → ℝ} (hX : ∀ i ∈ s, Integrable (X i) P) :
    Integrable (fun ω ↦ s.sup' hs fun i ↦ X i ω) P := by
  induction hs using Finset.Nonempty.cons_induction with
  | singleton a => simpa using hX a (Finset.mem_singleton_self a)
  | cons a t ha ht ih =>
    rw [show (fun ω ↦ (t.cons a ha).sup' (Finset.cons_nonempty ha) fun i ↦ X i ω) =
        fun ω ↦ max (X a ω) (t.sup' ht fun i ↦ X i ω) from
        funext fun ω ↦ Finset.sup'_cons (f := fun i ↦ X i ω) (H := ht)]
    exact (hX a (Finset.mem_cons_self a t)).sup (ih fun i hi ↦ hX i (Finset.mem_cons.mpr (.inr hi)))

private lemma integrable_of_map_id {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} {X : Ω → ℝ}
    (hXm : Measurable X) (hX : Integrable id (P.map X)) : Integrable X P :=
  (integrable_map_measure aestronglyMeasurable_id hXm.aemeasurable).mp hX

private lemma hasFiniteFirstMoment_map {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    [IsProbabilityMeasure P] {X : Ω → ℝ} (hXm : Measurable X) (hX : Integrable X P) :
    HasFiniteFirstMoment (P.map X) :=
  hasFiniteFirstMoment_iff.mpr ⟨(Measure.isProbabilityMeasure_map_iff hXm.aemeasurable).mpr
    inferInstance, (integrable_map_measure aestronglyMeasurable_id hXm.aemeasurable).mpr hX⟩

private lemma integrable_callPayoff_comp {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    [IsProbabilityMeasure P] {X : Ω → ℝ} (hXm : Measurable X) (hXi : Integrable X P) (v : ℝ) :
    Integrable (fun ω ↦ callPayoff v (X ω)) P :=
  have hf := hasFiniteFirstMoment_map hXm hXi; have := hf.isProbabilityMeasure
  (integrable_map_measure (lipschitzWith_one_callPayoff_right v).continuous.aestronglyMeasurable
    hXm.aemeasurable).mp (integrable_callPayoff_of_integrable_id hf.integrable_id v)

private lemma callPriceMeasure_map_eq {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} {X : Ω → ℝ}
    (hXm : Measurable X) (v : ℝ) : callPriceMeasure (P.map X) v = ∫ ω, callPayoff v (X ω) ∂P := by
  rw [callPriceMeasure_apply, integral_map hXm.aemeasurable
    (lipschitzWith_one_callPayoff_right v).continuous.aestronglyMeasurable]

private lemma callPriceMeasure_sub_eq_setIntegral_Ioo {ν : Measure ℝ} [IsProbabilityMeasure ν]
    (hν : Integrable id ν) {a b : ℝ} (hab : a ≤ b) :
    callPriceMeasure ν a - callPriceMeasure ν b = ∫ x in Set.Ioo a b, survivalFun ν x := by
  rw [callPriceMeasure_eq_setIntegral_survivalFun hν a,
    callPriceMeasure_eq_setIntegral_survivalFun hν b, ← Set.Ioc_union_Ioi_eq_Ioi hab,
    setIntegral_union (Set.disjoint_left.mpr fun _ (h1 : _ ∈ Set.Ioc a b) h2 ↦ h1.2.not_gt h2)
      measurableSet_Ioi ((integrableOn_survivalFun_Ioi hν a).mono_set
        fun _ (h : _ ∈ Set.Ioc a b) ↦ h.1) (integrableOn_survivalFun_Ioi hν b),
    add_sub_cancel_right, setIntegral_congr_set Ioo_ae_eq_Ioc.symm]

private lemma setIntegral_survivalQuantile_div_nat {μ : Measure ℝ} {n : ℕ} (hn : 1 ≤ n) (p : ℝ) :
    ∫ u in Set.Ioo 0 p, survivalQuantile μ (u / (n : ℝ)) =
      (n : ℝ) * ∫ w in Set.Ioo 0 (p / (n : ℝ)), survivalQuantile μ w := by
  have hn_pos : (0 : ℝ) < (n : ℝ) := by positivity
  have hm := Measure.integral_comp_mul_left (g := fun w : ℝ ↦
    (Set.Ioo 0 (p / (n : ℝ))).indicator (survivalQuantile μ) w) (n : ℝ)⁻¹
  simp only [inv_inv, abs_of_pos hn_pos, smul_eq_mul] at hm
  rw [setIntegral_congr_fun measurableSet_Ioo fun _ _ ↦ by rw [div_eq_inv_mul],
    ← integral_indicator measurableSet_Ioo, ← integral_indicator measurableSet_Ioo, ← hm]
  congr 1; ext u; by_cases hu : u ∈ Set.Ioo 0 p
  · rw [Set.indicator_of_mem hu, Set.indicator_of_mem (show (n : ℝ)⁻¹ * u ∈ Set.Ioo 0 (p / (n : ℝ))
      from ⟨mul_pos (inv_pos.mpr hn_pos) hu.1,
        by rw [div_eq_inv_mul]; exact mul_lt_mul_of_pos_left hu.2 (inv_pos.mpr hn_pos)⟩)]
  · rw [Set.indicator_of_notMem hu, Set.indicator_of_notMem fun (h : _ ∈ Set.Ioo _ _) ↦ hu
      ⟨by nlinarith [h.1, inv_pos.mpr hn_pos],
        (mul_lt_mul_iff_right₀ (inv_pos.mpr hn_pos)).mp (div_eq_inv_mul p n ▸ h.2)⟩]

end Helpers

/-! ### Part 1: Fréchet upper bound and maximally dependent maxima -/

section FrechetMax

variable {Ω ι : Type*}

/-- Pointwise Fréchet survival upper bound `min 1 (∑ i ∈ s, survivalFun (μ i) x)`. -/
noncomputable def frechetMaxSurvival (s : Finset ι) (μ : ι → Measure ℝ) (x : ℝ) : ℝ :=
  min 1 (∑ i ∈ s, survivalFun (μ i) x)

lemma frechetMaxSurvival_def (s : Finset ι) (μ : ι → Measure ℝ) :
    frechetMaxSurvival s μ = fun x ↦ min 1 (∑ i ∈ s, survivalFun (μ i) x) := by rfl

@[simp, grind =] lemma frechetMaxSurvival_apply (s : Finset ι) (μ : ι → Measure ℝ) (x : ℝ) :
    frechetMaxSurvival s μ x = min 1 (∑ i ∈ s, survivalFun (μ i) x) := by rfl

lemma frechetMaxSurvival_nonneg (s : Finset ι) (μ : ι → Measure ℝ) (x : ℝ) :
    0 ≤ frechetMaxSurvival s μ x :=
  le_min zero_le_one (Finset.sum_nonneg fun i _ ↦ survivalFun_nonneg (μ i) x)

lemma frechetMaxSurvival_le_one (s : Finset ι) (μ : ι → Measure ℝ) (x : ℝ) :
    frechetMaxSurvival s μ x ≤ 1 := min_le_left _ _

lemma antitone_frechetMaxSurvival (s : Finset ι) (μ : ι → Measure ℝ) :
    Antitone (frechetMaxSurvival s μ) := fun _ _ hxy ↦
  min_le_min_left 1 (Finset.sum_le_sum fun i _ ↦ antitone_survivalFun (μ i) hxy)

/-- Identical-marginal Fréchet extremal maximum law for `n` copies of `μ`. -/
noncomputable def frechetMaxMeasure (μ : Measure ℝ) (n : ℕ) : Measure ℝ :=
  (volume.restrict (Set.Ioo (0 : ℝ) 1)).map fun u ↦ survivalQuantile μ (u / (n : ℝ))

lemma frechetMaxMeasure_def (μ : Measure ℝ) (n : ℕ) : frechetMaxMeasure μ n =
    (volume.restrict (Set.Ioo (0 : ℝ) 1)).map fun u ↦ survivalQuantile μ (u / (n : ℝ)) := by rfl

/-- The Fréchet extremal maximum law `frechetMaxMeasure μ n` is a probability measure. -/
instance isProbabilityMeasure_frechetMaxMeasure (μ : Measure ℝ) (n : ℕ) :
    IsProbabilityMeasure (frechetMaxMeasure μ n) :=
  have := isProbabilityMeasure_volume_Ioo
  (Measure.isProbabilityMeasure_map_iff
    ((measurable_survivalQuantile μ).comp (measurable_id.div_const _)).aemeasurable).mpr
    inferInstance

/-- Exact survival function of `frechetMaxMeasure μ n` for `n ≥ 1` (no continuity needed). -/
theorem survivalFun_frechetMaxMeasure_eq {μ : Measure ℝ} {n : ℕ}
    (hn : 1 ≤ n) (x : ℝ) :
    survivalFun (frechetMaxMeasure μ n) x = min 1 ((n : ℝ) * survivalFun μ x) := by
  have hp : (0 : ℝ) < (n : ℝ) := by positivity
  have hg : (1 : ℝ) ≤ (n : ℝ) := by exact_mod_cast hn
  have hm : Measurable (fun u : ℝ ↦ survivalQuantile μ (u / (n : ℝ))) :=
    (measurable_survivalQuantile μ).comp (measurable_id.div_const _)
  rw [survivalFun_eq_measureReal_Ioi, measureReal_def, frechetMaxMeasure_def,
    Measure.map_apply hm measurableSet_Ioi, Measure.restrict_apply (hm measurableSet_Ioi),
    show (fun u : ℝ ↦ survivalQuantile μ (u / (n : ℝ))) ⁻¹' Set.Ioi x ∩ Set.Ioo 0 1 =
      Set.Ioo 0 (min 1 ((n : ℝ) * survivalFun μ x)) by
      ext u; simp only [mem_inter_iff, mem_preimage, mem_Ioi, mem_Ioo, lt_min_iff]
      exact ⟨fun ⟨hx, h0, h1⟩ ↦ ⟨h0, h1, ((div_lt_iff₀ hp).mp ((lt_survivalQuantile_iff
          (div_pos h0 hp) ((div_lt_one hp).mpr (h1.trans_le hg))).mp hx)).trans_eq (mul_comm _ _)⟩,
        fun ⟨h0, h1, h2⟩ ↦ ⟨(lt_survivalQuantile_iff (div_pos h0 hp) ((div_lt_one hp).mpr
          (h1.trans_le hg))).mpr (by rwa [div_lt_iff₀ hp, mul_comm]), h0, h1⟩⟩,
    Real.volume_Ioo, sub_zero,
    ENNReal.toReal_ofReal (le_min zero_le_one (mul_nonneg hp.le (survivalFun_nonneg μ x)))]

/-- For a single copy (`n = 1`), the Fréchet extremal maximum law of a probability measure `μ` is
`μ` itself. -/
@[simp] theorem frechetMaxMeasure_one (μ : Measure ℝ) [IsProbabilityMeasure μ] :
    frechetMaxMeasure μ 1 = μ :=
  (survivalFun_eq_iff _ _).mp fun x ↦ by
    rw [survivalFun_frechetMaxMeasure_eq le_rfl, Nat.cast_one, one_mul,
      min_eq_right (survivalFun_le_one μ x)]

/-- Exact upper survival quantile of `frechetMaxMeasure μ n` for `n ≥ 1` and `u < 1`. -/
theorem survivalQuantile_frechetMaxMeasure {μ : Measure ℝ} {n : ℕ}
    (hn : 1 ≤ n) {u : ℝ} (hu1 : u < 1) :
    survivalQuantile (frechetMaxMeasure μ n) u = survivalQuantile μ (u / (n : ℝ)) := by
  have hp : (0 : ℝ) < (n : ℝ) := by positivity
  rw [survivalQuantile_apply, survivalQuantile_apply]
  refine Measure.quantile_eq_of_le_cdf_iff _ _ fun x ↦ ?_
  have hiff (ν : Measure ℝ) (r : ℝ) : 1 - r ≤ cdf ν x ↔ survivalFun ν x ≤ r := by
    rw [survivalFun_def]; exact ⟨fun h ↦ by linarith, fun h ↦ by linarith⟩
  rw [hiff, hiff, survivalFun_frechetMaxMeasure_eq hn x, min_le_iff,
    or_iff_right (not_le.mpr hu1), mul_comm, ← le_div_iff₀ hp]

/-- `frechetMaxMeasure μ n` preserves finite first moments for every `n ≥ 1`. -/
theorem hasFiniteFirstMoment_frechetMaxMeasure {μ : Measure ℝ} (hμ : HasFiniteFirstMoment μ)
    {n : ℕ} (hn : 1 ≤ n) : HasFiniteFirstMoment (frechetMaxMeasure μ n) := by
  have := hμ.isProbabilityMeasure; have hp : (0 : ℝ) < (n : ℝ) := by positivity
  have hg : (1 : ℝ) ≤ (n : ℝ) := by exact_mod_cast hn
  have h := map_survivalQuantile_affine (μ := μ) (a := 0) (c := (n : ℝ)⁻¹) (inv_pos.mpr hp)
  rw [zero_add, ENNReal.ofReal_inv_of_pos hp, inv_inv] at h
  refine hasFiniteFirstMoment_iff.mpr ⟨inferInstance, ?_⟩
  rw [show frechetMaxMeasure μ n = (ENNReal.ofReal (n : ℝ)) •
      (volume.restrict (Set.Ioo 0 (n : ℝ)⁻¹)).map (survivalQuantile μ) by
      rw [frechetMaxMeasure_def, ← h]; congr 1; ext u; rw [zero_add, inv_mul_eq_div]]
  refine Integrable.smul_measure ?_ ENNReal.ofReal_ne_top
  rw [integrable_map_measure aestronglyMeasurable_id (measurable_survivalQuantile μ).aemeasurable]
  exact ((integrableOn_survivalQuantile_iff μ).mpr hμ.integrable_id).mono_set
    (Set.Ioo_subset_Ioo_right ((inv_le_one₀ hp).mpr hg))

/-- For continuous `cdf μ` and `n ≥ 2`, `frechetMaxMeasure μ n` equals the right-tail law. -/
theorem frechetMaxMeasure_eq_condRightMeasure {μ : Measure ℝ} [IsProbabilityMeasure μ]
    (hcont : Continuous (cdf μ)) {n : ℕ} (hn : 2 ≤ n) :
    frechetMaxMeasure μ n = condRightMeasure μ (survivalQuantile μ (1 / (n : ℝ))) := by
  have hp0 : (0 : ℝ) < 1 / (n : ℝ) := by positivity
  have := isProbabilityMeasure_condRightMeasure ((survivalFun_survivalQuantile hcont hp0
    ((div_lt_one (by positivity)).mpr (by exact_mod_cast (by omega : 1 < n)))).symm ▸ hp0)
  exact (survivalFun_eq_iff _ _).mp fun x ↦ by
    rw [survivalFun_frechetMaxMeasure_eq (by omega : 1 ≤ n) x,
      survivalFun_condRightMeasure_survivalQuantile_inv hcont hn x]

/-- Call-price bound `callPriceMeasure (frechetMaxMeasure μ n) x ≤ n * callPriceMeasure μ x`. -/
theorem callPriceMeasure_frechetMaxMeasure_le_mul {μ : Measure ℝ} (hμ : HasFiniteFirstMoment μ)
    {n : ℕ} (hn : 1 ≤ n) (x : ℝ) :
    callPriceMeasure (frechetMaxMeasure μ n) x ≤ (n : ℝ) * callPriceMeasure μ x := by
  have := hμ.isProbabilityMeasure
  rw [callPriceMeasure_eq_setIntegral_survivalFun
      (hasFiniteFirstMoment_frechetMaxMeasure hμ hn).integrable_id x,
    callPriceMeasure_eq_setIntegral_survivalFun hμ.integrable_id x, ← integral_const_mul]
  exact setIntegral_mono_on
    (integrableOn_survivalFun_Ioi (hasFiniteFirstMoment_frechetMaxMeasure hμ hn).integrable_id x)
    ((integrableOn_survivalFun_Ioi hμ.integrable_id x).const_mul _) measurableSet_Ioi fun t _ ↦ by
      rw [survivalFun_frechetMaxMeasure_eq hn t]; exact min_le_right _ _

section Bounds
variable [MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]

/-- **Fréchet upper bound** for maxima of any finite nonempty family of real random variables. -/
theorem survivalFun_map_sup'_le_frechetMaxSurvival {s : Finset ι} (hs : s.Nonempty) {X : ι → Ω → ℝ}
    (hX : ∀ i ∈ s, Measurable (X i)) (x : ℝ) :
    survivalFun (P.map fun ω ↦ s.sup' hs fun i ↦ X i ω) x ≤
      frechetMaxSurvival s (fun i ↦ P.map (X i)) x := by
  have hM := measurable_finset_sup' hs hX
  have : IsProbabilityMeasure (P.map fun ω ↦ s.sup' hs fun i ↦ X i ω) :=
    (Measure.isProbabilityMeasure_map_iff hM.aemeasurable).mpr inferInstance
  refine le_min (survivalFun_le_one _ x) ?_
  rw [survivalFun_eq_measureReal_Ioi, measureReal_def, Measure.map_apply hM measurableSet_Ioi,
    show (fun ω ↦ s.sup' hs fun i ↦ X i ω) ⁻¹' Set.Ioi x = ⋃ i ∈ s, X i ⁻¹' Set.Ioi x by
      ext ω; simp [Finset.lt_sup'_iff]]
  refine (ENNReal.toReal_mono (ENNReal.sum_ne_top.mpr fun _ _ ↦ measure_ne_top P _)
    (measure_biUnion_finset_le s _)).trans_eq ?_
  rw [ENNReal.toReal_sum fun _ _ ↦ measure_ne_top P _]
  exact Finset.sum_congr rfl fun i hi ↦ by
    have : IsProbabilityMeasure (P.map (X i)) :=
      (Measure.isProbabilityMeasure_map_iff (hX i hi).aemeasurable).mpr inferInstance
    rw [survivalFun_eq_measureReal_Ioi, measureReal_def,
      Measure.map_apply (hX i hi) measurableSet_Ioi]

/-- Identical-marginal Fréchet upper bound. -/
theorem survivalFun_map_sup'_le_min_one_mul {s : Finset ι} (hs : s.Nonempty) {X : ι → Ω → ℝ}
    {μ : Measure ℝ} (hX : ∀ i ∈ s, Measurable (X i)) (hlaw : ∀ i ∈ s, P.map (X i) = μ) (x : ℝ) :
    survivalFun (P.map fun ω ↦ s.sup' hs fun i ↦ X i ω) x ≤
      min 1 ((s.card : ℝ) * survivalFun μ x) :=
  (survivalFun_map_sup'_le_frechetMaxSurvival hs hX x).trans_eq <| by
    rw [frechetMaxSurvival_apply, Finset.sum_congr rfl fun i hi ↦ by rw [hlaw i hi],
      Finset.sum_const, nsmul_eq_mul]

/-- First-order stochastic dominance of `frechetMaxMeasure μ s.card` over any dependent maximum. -/
theorem isStochasticallyDominated_map_sup'_frechetMaxMeasure {s : Finset ι} (hs : s.Nonempty)
    {X : ι → Ω → ℝ} {μ : Measure ℝ}
    (hX : ∀ i ∈ s, Measurable (X i)) (hlaw : ∀ i ∈ s, P.map (X i) = μ) :
    IsStochasticallyDominated (P.map fun ω ↦ s.sup' hs fun i ↦ X i ω)
      (frechetMaxMeasure μ s.card) := by
  have : IsProbabilityMeasure (P.map fun ω ↦ s.sup' hs fun i ↦ X i ω) :=
    (Measure.isProbabilityMeasure_map_iff (measurable_finset_sup' hs hX).aemeasurable).mpr
      inferInstance
  refine (isStochasticallyDominated_iff_cdf_le _ _).mpr fun x ↦ ?_
  have hS := (survivalFun_map_sup'_le_min_one_mul hs hX hlaw x).trans_eq
    (survivalFun_frechetMaxMeasure_eq hs.card_pos x).symm
  rw [survivalFun_def, survivalFun_def] at hS; linarith

/-- Increasing convex dominance of `frechetMaxMeasure μ s.card` over any dependent maximum. -/
theorem isIncreasingConvexOrder_map_sup'_frechetMaxMeasure {s : Finset ι} (hs : s.Nonempty)
    {X : ι → Ω → ℝ} {μ : Measure ℝ} (hμ : HasFiniteFirstMoment μ)
    (hX : ∀ i ∈ s, Measurable (X i)) (hlaw : ∀ i ∈ s, P.map (X i) = μ) :
    IsIncreasingConvexOrder (P.map fun ω ↦ s.sup' hs fun i ↦ X i ω)
      (frechetMaxMeasure μ s.card) :=
  have := hμ.isProbabilityMeasure
  (isStochasticallyDominated_map_sup'_frechetMaxMeasure hs hX hlaw).isIncreasingConvexOrder
    (hasFiniteFirstMoment_map (measurable_finset_sup' hs hX) (integrable_finset_sup' hs fun i hi ↦
      integrable_of_map_id (hX i hi) (hlaw i hi ▸ hμ.integrable_id)))
    (hasFiniteFirstMoment_frechetMaxMeasure hμ hs.card_pos)

end Bounds

section Coupling

/-- Product measure on `ι × ℝ` for the explicit maximally dependent coupling. -/
noncomputable def frechetMaxCouplingLaw [MeasurableSpace ι] (s : Finset ι) (p : ι → ℝ) :
    Measure (ι × ℝ) :=
  (∑ i ∈ s, ENNReal.ofReal (p i) • Measure.dirac i).prod (volume.restrict (Set.Ioo (0 : ℝ) 1))

lemma frechetMaxCouplingLaw_def [MeasurableSpace ι] (s : Finset ι) (p : ι → ℝ) :
    frechetMaxCouplingLaw s p = (∑ i ∈ s, ENNReal.ofReal (p i) • Measure.dirac i).prod
      (volume.restrict (Set.Ioo (0 : ℝ) 1)) := by rfl

private lemma dirac_sum_univ [MeasurableSpace ι] (s : Finset ι) (p : ι → ℝ) :
    (∑ i ∈ s, ENNReal.ofReal (p i) • Measure.dirac i) Set.univ = ∑ i ∈ s, ENNReal.ofReal (p i) := by
  simp only [FunLike.coe_sum, Finset.sum_apply, smul_apply,
    Measure.dirac_apply' _ MeasurableSet.univ, Set.indicator_univ, Pi.one_apply, smul_eq_mul,
    mul_one]

/-- The coupling law `frechetMaxCouplingLaw s p` is a probability measure whenever the weights `p`
are nonnegative on `s` and sum to `1`. -/
theorem isProbabilityMeasure_frechetMaxCouplingLaw [MeasurableSpace ι] {s : Finset ι} {p : ι → ℝ}
    (hp0 : ∀ i ∈ s, 0 ≤ p i) (hp1 : ∑ i ∈ s, p i = 1) :
    IsProbabilityMeasure (frechetMaxCouplingLaw s p) := by
  have := isProbabilityMeasure_volume_Ioo
  have : IsProbabilityMeasure (∑ i ∈ s, ENNReal.ofReal (p i) • Measure.dirac i) :=
    ⟨by rw [dirac_sum_univ, ← ENNReal.ofReal_sum_of_nonneg hp0, hp1, ENNReal.ofReal_one]⟩
  rw [frechetMaxCouplingLaw_def]; infer_instance

private lemma frechetMaxCouplingLaw_apply [MeasurableSpace ι] [DiscreteMeasurableSpace ι]
    {s : Finset ι} {p : ι → ℝ} {A : Set (ι × ℝ)} (hA : MeasurableSet A) :
    frechetMaxCouplingLaw s p A =
      ∑ i ∈ s, ENNReal.ofReal (p i) * (volume.restrict (Set.Ioo (0 : ℝ) 1)) (Prod.mk i ⁻¹' A) := by
  have := isProbabilityMeasure_volume_Ioo
  have : IsFiniteMeasure (∑ i ∈ s, ENNReal.ofReal (p i) • Measure.dirac i) :=
    ⟨by rw [dirac_sum_univ]; exact ENNReal.sum_lt_top.mpr fun _ _ ↦ ENNReal.ofReal_lt_top⟩
  rw [frechetMaxCouplingLaw_def, Measure.prod_apply hA, lintegral_finsetSum_measure]
  exact Finset.sum_congr rfl fun i _ ↦ by rw [lintegral_smul_measure, lintegral_dirac, smul_eq_mul]

/-- Coordinate random variables of the explicit maximally dependent coupling. -/
noncomputable def frechetMaxCouplingRV [DecidableEq ι] (μ : ι → Measure ℝ) (p : ι → ℝ) (j : ι)
    (z : ι × ℝ) : ℝ := if z.1 = j then survivalQuantile (μ j) (p j * z.2)
  else survivalQuantile (μ j) (p j + (1 - p j) * z.2)

lemma frechetMaxCouplingRV_def [DecidableEq ι] (μ : ι → Measure ℝ) (p : ι → ℝ) (j : ι) :
    frechetMaxCouplingRV μ p j = fun z ↦ if z.1 = j then survivalQuantile (μ j) (p j * z.2)
      else survivalQuantile (μ j) (p j + (1 - p j) * z.2) := by rfl

@[simp, grind =] lemma frechetMaxCouplingRV_apply [DecidableEq ι] (μ : ι → Measure ℝ) (p : ι → ℝ)
    (j : ι) (z : ι × ℝ) : frechetMaxCouplingRV μ p j z =
      if z.1 = j then survivalQuantile (μ j) (p j * z.2)
      else survivalQuantile (μ j) (p j + (1 - p j) * z.2) := by rfl

variable [DecidableEq ι] [MeasurableSpace ι] [DiscreteMeasurableSpace ι]

/-- Each coordinate random variable `frechetMaxCouplingRV μ p j` is Borel measurable. -/
@[fun_prop] theorem measurable_frechetMaxCouplingRV (μ : ι → Measure ℝ) (p : ι → ℝ) (j : ι) :
    Measurable (frechetMaxCouplingRV μ p j) :=
  Measurable.ite (measurable_fst (measurableSet_singleton j))
    ((measurable_survivalQuantile (μ j)).comp (measurable_const.mul measurable_snd))
    ((measurable_survivalQuantile (μ j)).comp
      (measurable_const.add (measurable_const.mul measurable_snd)))

/-- Exact marginal faithfulness of the maximally dependent coupling (no continuity needed). -/
theorem map_frechetMaxCouplingRV_eq {s : Finset ι} {μ : ι → Measure ℝ} {p : ι → ℝ}
    (hp0 : ∀ i ∈ s, 0 ≤ p i) (hp1 : ∑ i ∈ s, p i = 1) {j : ι} (hj : j ∈ s)
    [IsProbabilityMeasure (μ j)] :
    (frechetMaxCouplingLaw s p).map (frechetMaxCouplingRV μ p j) = μ j := by
  have hm := measurable_frechetMaxCouplingRV μ p j; have hq := measurable_survivalQuantile (μ j)
  have h1m : Measurable (fun u : ℝ ↦ survivalQuantile (μ j) (0 + p j * u)) := hq.comp (by fun_prop)
  have h2m : Measurable (fun u : ℝ ↦ survivalQuantile (μ j) (p j + (1 - p j) * u)) :=
    hq.comp (by fun_prop)
  refine Measure.ext fun A hA ↦ ?_
  rw [Measure.map_apply hm hA, frechetMaxCouplingLaw_apply (hm hA), ← Finset.add_sum_erase s _ hj,
    show (volume.restrict (Set.Ioo (0 : ℝ) 1)) (Prod.mk j ⁻¹' (frechetMaxCouplingRV μ p j ⁻¹' A)) =
      ((volume.restrict (Set.Ioo (0 : ℝ) 1)).map (fun u ↦ survivalQuantile (μ j) (0 + p j * u))) A
      by rw [Measure.map_apply h1m hA]; congr 1; ext u; simp,
    Finset.sum_congr rfl fun i hi ↦ by
      rw [show (volume.restrict (Set.Ioo (0 : ℝ) 1))
          (Prod.mk i ⁻¹' (frechetMaxCouplingRV μ p j ⁻¹' A)) =
          ((volume.restrict (Set.Ioo (0 : ℝ) 1)).map
            (fun u ↦ survivalQuantile (μ j) (p j + (1 - p j) * u))) A by
          rw [Measure.map_apply h2m hA]; congr 1; ext u; simp [Finset.ne_of_mem_erase hi]],
    ← Finset.sum_mul, ← ENNReal.ofReal_sum_of_nonneg fun i hi ↦ hp0 i (Finset.mem_of_mem_erase hi),
    show ∑ i ∈ s.erase j, p i = 1 - p j by linarith [Finset.add_sum_erase s p hj]]
  have hle : p j ≤ 1 := by
    linarith [Finset.add_sum_erase s p hj,
      Finset.sum_nonneg fun i (hi : i ∈ s.erase j) ↦ hp0 i (Finset.mem_of_mem_erase hi)]
  have h01 : (fun u : ℝ ↦ survivalQuantile (μ j) (0 + 1 * u)) = survivalQuantile (μ j) := by
    ext u; simp
  rcases (hp0 j hj).eq_or_lt with h0 | hp
  · rw [← h0, ENNReal.ofReal_zero, zero_mul, zero_add, sub_zero, ENNReal.ofReal_one, one_mul,
      h01, map_survivalQuantile_volume_Ioo (μ j)]
  · rcases hle.eq_or_lt with h1 | hlt
    · rw [h1, sub_self, ENNReal.ofReal_zero, zero_mul, add_zero, ENNReal.ofReal_one, one_mul,
        h01, map_survivalQuantile_volume_Ioo (μ j)]
    · have ha1 := map_survivalQuantile_affine (μ := μ j) (a := 0) (c := p j) hp
      have ha2 := map_survivalQuantile_affine (μ := μ j) (a := p j) (c := 1 - p j) (sub_pos.mpr hlt)
      rw [zero_add] at ha1; rw [add_sub_cancel] at ha2
      have hae : (Set.Ioo (0 : ℝ) (p j) ∪ Set.Ioo (p j) 1 : Set ℝ) =ᵐ[volume] Set.Ioo 0 1 := by
        rw [← Set.Ioo_union_Ico_eq_Ioo hp hlt.le]
        exact EventuallyEqSet.rfl.union Ioo_ae_eq_Ico
      rw [ha1, ha2, smul_apply, smul_apply, smul_eq_mul, smul_eq_mul, ← mul_assoc, ← mul_assoc,
        ENNReal.mul_inv_cancel (ENNReal.ofReal_pos.mpr hp).ne' ENNReal.ofReal_ne_top,
        ENNReal.mul_inv_cancel (ENNReal.ofReal_pos.mpr (sub_pos.mpr hlt)).ne' ENNReal.ofReal_ne_top,
        one_mul, one_mul, Measure.map_apply hq hA, Measure.map_apply hq hA,
        Measure.restrict_apply (hq hA), Measure.restrict_apply (hq hA),
        ← measure_union (Set.disjoint_left.mpr fun _ (a : _ ∈ _ ∩ Set.Ioo _ _)
          (b : _ ∈ _ ∩ Set.Ioo _ _) ↦ a.2.2.not_gt b.2.1) ((hq hA).inter measurableSet_Ioo),
        ← Set.inter_union_distrib_left, measure_congr (EventuallyEqSet.rfl.inter hae),
        ← Measure.restrict_apply (hq hA), ← Measure.map_apply hq hA,
        map_survivalQuantile_volume_Ioo (μ j)]

/-- Identical-marginal attainment: uniform weights yield `frechetMaxMeasure μ s.card`. -/
theorem map_sup'_frechetMaxCouplingRV_const_eq {s : Finset ι} (hs : s.Nonempty) (μ : Measure ℝ) :
    (frechetMaxCouplingLaw s (fun _ ↦ 1 / (s.card : ℝ))).map
        (fun z ↦ s.sup' hs fun j ↦ frechetMaxCouplingRV (fun _ ↦ μ)
          (fun _ ↦ 1 / (s.card : ℝ)) j z) = frechetMaxMeasure μ s.card := by
  have hc : (0 : ℝ) < (s.card : ℝ) := by exact_mod_cast hs.card_pos
  have hms := measurable_finset_sup' hs fun j _ ↦
    measurable_frechetMaxCouplingRV (fun _ ↦ μ) (fun _ ↦ 1 / (s.card : ℝ)) j
  have hmq : Measurable (fun u : ℝ ↦ survivalQuantile μ (u / (s.card : ℝ))) :=
    (measurable_survivalQuantile μ).comp (measurable_id.div_const _)
  have hpt : ∀ i ∈ s, ∀ u ∈ Set.Ioo (0 : ℝ) 1, (s.sup' hs fun j ↦ frechetMaxCouplingRV
      (fun _ ↦ μ) (fun _ ↦ 1 / (s.card : ℝ)) j (i, u)) = survivalQuantile μ (u / (s.card : ℝ)) :=
    fun i hi u hu ↦ le_antisymm ((Finset.sup'_le_iff hs _).mpr fun j hj ↦ by
      rw [frechetMaxCouplingRV_apply]; dsimp only; split_ifs with hij
      · rw [one_div_mul_eq_div]
      · have hc2 : (2 : ℝ) ≤ (s.card : ℝ) := by
          exact_mod_cast Finset.one_lt_card.mpr ⟨i, hi, j, hj, hij⟩
        have hlt1 : (1 : ℝ) / (s.card : ℝ) < 1 := (div_lt_one hc).mpr (by linarith)
        exact antitoneOn_survivalQuantile μ
          ⟨div_pos hu.1 hc, (div_lt_one hc).mpr (by linarith [hu.2])⟩
          ⟨by nlinarith [hu.1, div_pos zero_lt_one hc], by nlinarith [hu.2, hlt1]⟩
          (by rw [div_eq_inv_mul, one_div]; nlinarith [hu.1, hu.2, inv_pos.mpr hc,
            show (s.card : ℝ)⁻¹ < 1 by rwa [← one_div]]))
      ((Finset.le_sup' (fun j ↦ frechetMaxCouplingRV (fun _ ↦ μ)
        (fun _ ↦ 1 / (s.card : ℝ)) j (i, u)) hi).trans_eq'
        (by rw [frechetMaxCouplingRV_apply]; dsimp only; rw [ite_eq_left rfl, one_div_mul_eq_div]))
  refine Measure.ext fun A hA ↦ ?_
  rw [Measure.map_apply hms hA, frechetMaxCouplingLaw_apply (hms hA), frechetMaxMeasure_def,
    Measure.map_apply hmq hA]
  have heq : ∀ i ∈ s, (volume.restrict (Set.Ioo (0 : ℝ) 1)) (Prod.mk i ⁻¹' ((fun z ↦ s.sup' hs
      fun j ↦ frechetMaxCouplingRV (fun _ ↦ μ) (fun _ ↦ 1 / (s.card : ℝ)) j z) ⁻¹' A)) =
      (volume.restrict (Set.Ioo (0 : ℝ) 1)) ((fun u ↦ survivalQuantile μ (u / (s.card : ℝ))) ⁻¹' A)
    := fun i hi ↦ by
      rw [Measure.restrict_apply (measurable_prodMk_left (hms hA)), Measure.restrict_apply (hmq hA)]
      congr 1; ext u; simp only [mem_inter_iff, mem_preimage]
      exact ⟨fun ⟨_, hu⟩ ↦ ⟨by rwa [← hpt i hi u hu], hu⟩,
        fun ⟨_, hu⟩ ↦ ⟨by rwa [hpt i hi u hu], hu⟩⟩
  rw [Finset.sum_congr rfl fun i hi ↦ by rw [heq i hi], ← Finset.sum_mul,
    ← ENNReal.ofReal_sum_of_nonneg (fun _ _ ↦ by positivity), Finset.sum_const, nsmul_eq_mul,
    mul_one_div_cancel hc.ne', ENNReal.ofReal_one, one_mul]

/-- Heterogeneous attainment of the Fréchet upper bound when `∑ i ∈ s, survivalFun (μ i) x₀ = 1`. -/
theorem survivalFun_map_sup'_frechetMaxCouplingRV_eq {s : Finset ι} (hs : s.Nonempty)
    {μ : ι → Measure ℝ} {x₀ : ℝ}
    (hx₀ : ∑ i ∈ s, survivalFun (μ i) x₀ = 1) (x : ℝ) :
    survivalFun ((frechetMaxCouplingLaw s (fun i ↦ survivalFun (μ i) x₀)).map
        fun z ↦ s.sup' hs fun j ↦ frechetMaxCouplingRV μ (fun i ↦ survivalFun (μ i) x₀) j z) x =
      frechetMaxSurvival s μ x := by
  let p : ι → ℝ := fun i ↦ survivalFun (μ i) x₀
  have hp0 : ∀ i ∈ s, 0 ≤ p i := fun i _ ↦ survivalFun_nonneg (μ i) x₀
  have := isProbabilityMeasure_frechetMaxCouplingLaw hp0 hx₀
  have hms := measurable_finset_sup' hs fun j _ ↦ measurable_frechetMaxCouplingRV μ p j
  have : IsProbabilityMeasure ((frechetMaxCouplingLaw s p).map
      fun z ↦ s.sup' hs fun j ↦ frechetMaxCouplingRV μ p j z) :=
    (Measure.isProbabilityMeasure_map_iff hms.aemeasurable).mpr inferInstance
  rw [survivalFun_eq_measureReal_Ioi, measureReal_def, Measure.map_apply hms measurableSet_Ioi,
    frechetMaxCouplingLaw_apply (hms measurableSet_Ioi),
    ENNReal.toReal_sum fun i _ ↦ ENNReal.mul_ne_top ENNReal.ofReal_ne_top (measure_ne_top _ _)]
  have hterm : ∀ i ∈ s, (ENNReal.ofReal (p i) * (volume.restrict (Set.Ioo (0 : ℝ) 1))
      (Prod.mk i ⁻¹' ((fun z ↦ s.sup' hs fun j ↦
        frechetMaxCouplingRV μ p j z) ⁻¹' Set.Ioi x))).toReal =
      min (p i) (survivalFun (μ i) x) := fun i hi ↦ by
    rcases (hp0 i hi).eq_or_lt with h0 | hpos
    · rw [← h0, ENNReal.ofReal_zero, zero_mul, ENNReal.toReal_zero,
        min_eq_left (survivalFun_nonneg (μ i) x)]
    · have hpt : ∀ u ∈ Set.Ioo (0 : ℝ) 1, (s.sup' hs fun j ↦ frechetMaxCouplingRV μ p j (i, u)) =
          survivalQuantile (μ i) (p i * u) := fun u hu ↦
        le_antisymm ((Finset.sup'_le_iff hs _).mpr fun j hj ↦ by
          rw [frechetMaxCouplingRV_apply]; dsimp only; split_ifs with hij
          · subst hij; exact le_rfl
          · have hpj : p j < 1 := by
              have h2 : p i + p j ≤ ∑ k ∈ s, p k := by
                rw [← Finset.sum_pair hij]; exact Finset.sum_le_sum_of_subset_of_nonneg
                  (Finset.insert_subset_iff.mpr ⟨hi, Finset.singleton_subset_iff.mpr hj⟩)
                  fun k hk _ ↦ hp0 k hk
              linarith
            exact ((survivalQuantile_le_iff (by nlinarith [hp0 j hj, hu.1, hpj])
              (by nlinarith [hu.2, hpj])).mpr (by nlinarith [hu.1, hpj])).trans
              ((lt_survivalQuantile_iff (mul_pos hpos hu.1)
                (by nlinarith [hu.2, survivalFun_le_one (μ i) x₀])).mpr (by nlinarith [hu.2])).le)
          ((Finset.le_sup' (fun j ↦ frechetMaxCouplingRV μ p j (i, u)) hi).trans_eq' (by simp))
      rw [Measure.restrict_apply (measurable_prodMk_left (hms measurableSet_Ioi)),
        show (Prod.mk i ⁻¹' ((fun z ↦ s.sup' hs fun j ↦
          frechetMaxCouplingRV μ p j z) ⁻¹' Set.Ioi x)) ∩ Set.Ioo (0 : ℝ) 1 =
          Set.Ioo 0 (min 1 (survivalFun (μ i) x / p i)) by
          ext u; simp only [mem_inter_iff, mem_preimage, mem_Ioi, mem_Ioo, lt_min_iff]
          exact ⟨fun ⟨hx, h0, h1⟩ ↦ ⟨h0, h1, (lt_div_iff₀' hpos).mpr ((lt_survivalQuantile_iff
              (mul_pos hpos h0) (by nlinarith [survivalFun_le_one (μ i) x₀])).mp
              (hpt u ⟨h0, h1⟩ ▸ hx))⟩,
            fun ⟨h0, h1, h2⟩ ↦ ⟨hpt u ⟨h0, h1⟩ ▸ (lt_survivalQuantile_iff (mul_pos hpos h0)
              (by nlinarith [survivalFun_le_one (μ i) x₀])).mpr ((lt_div_iff₀' hpos).mp h2),
              h0, h1⟩⟩,
        Real.volume_Ioo, sub_zero, ENNReal.toReal_mul, ENNReal.toReal_ofReal hpos.le,
        ENNReal.toReal_ofReal (le_min zero_le_one (div_nonneg (survivalFun_nonneg (μ i) x)
          hpos.le)), mul_min_of_nonneg _ _ hpos.le, mul_one, mul_div_cancel₀ _ hpos.ne']
  rw [Finset.sum_congr rfl hterm, frechetMaxSurvival_apply]
  rcases le_total x x₀ with hle | hle
  · have hg (i : ι) : p i ≤ survivalFun (μ i) x := antitone_survivalFun (μ i) hle
    rw [Finset.sum_congr rfl fun i _ ↦ min_eq_left (hg i), hx₀,
      min_eq_left (hx₀ ▸ Finset.sum_le_sum fun i _ ↦ hg i)]
  · have hl (i : ι) : survivalFun (μ i) x ≤ p i := antitone_survivalFun (μ i) hle
    rw [Finset.sum_congr rfl fun i _ ↦ min_eq_right (hl i),
      min_eq_right ((Finset.sum_le_sum fun i _ ↦ hl i).trans_eq hx₀)]

end Coupling

/-- Existence of `x₀` with `∑ i ∈ s, survivalFun (μ i) x₀ = 1` for `2 ≤ s.card` and continuous
CDFs. -/
theorem exists_sum_survivalFun_eq_one {s : Finset ι} (hs : 2 ≤ s.card) {μ : ι → Measure ℝ}
    (hcont : ∀ i ∈ s, Continuous (cdf (μ i))) : ∃ x₀ : ℝ, ∑ i ∈ s, survivalFun (μ i) x₀ = 1 := by
  let g : ℝ → ℝ := fun x ↦ ∑ i ∈ s, survivalFun (μ i) x
  have hgc : Continuous g := continuous_finsetSum s fun i hi ↦ by
    rw [show survivalFun (μ i) = fun x ↦ 1 - cdf (μ i) x from funext (survivalFun_def (μ i))]
    exact continuous_const.sub (hcont i hi)
  obtain ⟨a, ha⟩ := ((by simpa [g] using tendsto_finsetSum s fun i _ ↦
    tendsto_survivalFun_atBot (μ i) : Tendsto g atBot (𝓝 (s.card : ℝ))).eventually
    (Ioi_mem_nhds (by exact_mod_cast (by omega : 1 < s.card) : (1 : ℝ) < s.card))).exists
  obtain ⟨b, hb⟩ := ((by simpa [g] using tendsto_finsetSum s fun i _ ↦
    tendsto_survivalFun_atTop (μ i) : Tendsto g atTop (𝓝 0)).eventually
    (Iio_mem_nhds zero_lt_one)).exists
  rcases le_total a b with hab | hba
  · exact (intermediate_value_Icc' hab hgc.continuousOn ⟨hb.le, ha.le⟩).imp fun _ h ↦ h.2
  · exact (intermediate_value_Icc hba hgc.continuousOn ⟨hb.le, ha.le⟩).imp fun _ h ↦ h.2

end FrechetMax

/-! ### Part 2: Co-monotone coupling, convex majorization of sums, and series-parallel dominance -/

section ComonotoneSum

variable {Ω ι κ : Type*}

/-- Co-monotone sum function `u ↦ ∑ i ∈ s, survivalQuantile (μ i) u`. -/
noncomputable def comonotoneSum (s : Finset ι) (μ : ι → Measure ℝ) (u : ℝ) : ℝ :=
  ∑ i ∈ s, survivalQuantile (μ i) u

lemma comonotoneSum_def (s : Finset ι) (μ : ι → Measure ℝ) :
    comonotoneSum s μ = fun u ↦ ∑ i ∈ s, survivalQuantile (μ i) u := by rfl

@[simp, grind =] lemma comonotoneSum_apply (s : Finset ι) (μ : ι → Measure ℝ) (u : ℝ) :
    comonotoneSum s μ u = ∑ i ∈ s, survivalQuantile (μ i) u := by rfl

/-- The co-monotone sum function `comonotoneSum s μ` is antitone on `Set.Ioo 0 1`. -/
theorem antitoneOn_comonotoneSum (s : Finset ι) (μ : ι → Measure ℝ) :
    AntitoneOn (comonotoneSum s μ) (Set.Ioo 0 1) := fun _ hu₁ _ hu₂ hle ↦
  Finset.sum_le_sum fun i _ ↦ antitoneOn_survivalQuantile (μ i) hu₁ hu₂ hle

/-- The co-monotone sum function `comonotoneSum s μ` is Borel measurable. -/
@[fun_prop] theorem measurable_comonotoneSum (s : Finset ι) (μ : ι → Measure ℝ) :
    Measurable (comonotoneSum s μ) :=
  Finset.measurable_sum s fun i _ ↦ measurable_survivalQuantile (μ i)

/-- The co-monotone sum law of a finite family `μ : ι → Measure ℝ` over `s : Finset ι`. -/
noncomputable def comonotoneSumMeasure (s : Finset ι) (μ : ι → Measure ℝ) : Measure ℝ :=
  (volume.restrict (Set.Ioo (0 : ℝ) 1)).map (comonotoneSum s μ)

lemma comonotoneSumMeasure_def (s : Finset ι) (μ : ι → Measure ℝ) :
    comonotoneSumMeasure s μ = (volume.restrict (Set.Ioo (0 : ℝ) 1)).map (comonotoneSum s μ) := by
  rfl

/-- The co-monotone sum law `comonotoneSumMeasure s μ` is a probability measure. -/
instance isProbabilityMeasure_comonotoneSumMeasure (s : Finset ι) (μ : ι → Measure ℝ) :
    IsProbabilityMeasure (comonotoneSumMeasure s μ) :=
  have := isProbabilityMeasure_volume_Ioo
  (Measure.isProbabilityMeasure_map_iff (measurable_comonotoneSum s μ).aemeasurable).mpr
    inferInstance

/-- The co-monotone sum law `comonotoneSumMeasure s μ` has a finite first moment whenever each
marginal `μ i` (`i ∈ s`) does. -/
theorem hasFiniteFirstMoment_comonotoneSumMeasure {s : Finset ι} {μ : ι → Measure ℝ}
    (hμ : ∀ i ∈ s, HasFiniteFirstMoment (μ i)) : HasFiniteFirstMoment (comonotoneSumMeasure s μ) :=
  hasFiniteFirstMoment_iff.mpr ⟨inferInstance, by
    rw [comonotoneSumMeasure_def,
      integrable_map_measure aestronglyMeasurable_id (measurable_comonotoneSum s μ).aemeasurable]
    exact integrable_finsetSum s fun i hi ↦ have := (hμ i hi).isProbabilityMeasure
      (integrableOn_survivalQuantile_iff (μ i)).mpr (hμ i hi).integrable_id⟩

/-- The mean of `comonotoneSumMeasure s μ` equals the sum of the marginal means `∫ x, x ∂(μ i)`
over `i ∈ s` whenever each `μ i` has a finite first moment. -/
theorem integral_id_comonotoneSumMeasure {s : Finset ι} {μ : ι → Measure ℝ}
    (hμ : ∀ i ∈ s, HasFiniteFirstMoment (μ i)) :
    ∫ x, x ∂(comonotoneSumMeasure s μ) = ∑ i ∈ s, ∫ x, x ∂(μ i) := by
  rw [comonotoneSumMeasure_def, integral_map (f := fun x : ℝ ↦ x)
    (measurable_comonotoneSum s μ).aemeasurable aestronglyMeasurable_id]
  change ∫ u in Set.Ioo (0 : ℝ) 1, ∑ i ∈ s, survivalQuantile (μ i) u = _
  rw [integral_finsetSum s fun i hi ↦ have := (hμ i hi).isProbabilityMeasure
    (integrableOn_survivalQuantile_iff (μ i)).mpr (hμ i hi).integrable_id]
  exact Finset.sum_congr rfl fun i hi ↦
    have := (hμ i hi).isProbabilityMeasure; setIntegral_survivalQuantile_eq_integral (μ i)

/-- Upper quantile tail integral of the pushforward of an antitone integrable function on `(0, 1)`.
-/
theorem setIntegral_survivalQuantile_map_antitoneOn {f : ℝ → ℝ} (hf_meas : Measurable f)
    (hf_anti : AntitoneOn f (Set.Ioo 0 1)) (hf_int : IntegrableOn f (Set.Ioo 0 1))
    {p : ℝ} (hp0 : 0 < p) (hp1 : p < 1) :
    ∫ u in Set.Ioo 0 p, survivalQuantile ((volume.restrict (Set.Ioo (0 : ℝ) 1)).map f) u =
      ∫ u in Set.Ioo 0 p, f u := by
  have := isProbabilityMeasure_volume_Ioo; set ν := (volume.restrict (Set.Ioo (0 : ℝ) 1)).map f
  have hνf := hasFiniteFirstMoment_map hf_meas hf_int; have := hνf.isProbabilityMeasure
  have hci (x : ℝ) : IntegrableOn (fun u ↦ callPayoff x (f u)) (Set.Ioo 0 1) :=
    integrable_callPayoff_comp hf_meas hf_int x
  have hsub₁ : Set.Ioo (0 : ℝ) p ⊆ Set.Ioo 0 1 := Set.Ioo_subset_Ioo_right hp1.le
  refine le_antisymm ?_ ?_
  · have hfp : callPriceMeasure ν (f p) = (∫ u in Set.Ioo 0 p, f u) - p * f p := by
      rw [callPriceMeasure_map_eq hf_meas, ← Set.Ioo_union_Ico_eq_Ioo hp0 hp1.le,
        setIntegral_union (Set.disjoint_left.mpr fun _ (h1 : _ ∈ Set.Ioo 0 p) (h2 : _ ∈ Set.Ico p 1)
          ↦ h1.2.not_ge h2.1) measurableSet_Ico ((hci _).mono_set hsub₁)
          ((hci _).mono_set fun _ hw ↦ ⟨hp0.trans_le hw.1, hw.2⟩),
        setIntegral_eq_zero_of_forall_eq_zero (fun u (hu : u ∈ Set.Ico p 1) ↦
          callPayoff_of_le (hf_anti ⟨hp0, hp1⟩ ⟨hp0.trans_le hu.1, hu.2⟩ hu.1)), add_zero,
        setIntegral_congr_fun measurableSet_Ioo (fun u hu ↦
          callPayoff_of_ge (hf_anti ⟨hu.1, hu.2.trans hp1⟩ ⟨hp0, hp1⟩ hu.2.le)),
        integral_sub (hf_int.mono_set hsub₁) (integrableOn_const (hs := measure_Ioo_lt_top.ne)),
        setIntegral_const, smul_eq_mul, Real.volume_real_Ioo_of_le hp0.le, sub_zero]
    linarith [setIntegral_survivalQuantile_Ioo_le hνf.integrable_id hp0 hp1 (f p)]
  · set x := survivalQuantile ν p
    have h1 : ∫ u in Set.Ioo 0 p, (f u - x) ≤ callPriceMeasure ν x := by
      rw [callPriceMeasure_map_eq hf_meas]
      exact (setIntegral_mono_on
        ((hf_int.mono_set hsub₁).sub (integrableOn_const (hs := measure_Ioo_lt_top.ne)))
        ((hci x).mono_set hsub₁) measurableSet_Ioo fun _ _ ↦ sub_le_callPayoff x _).trans
        (setIntegral_mono_set (hci x) (ae_of_all _ fun _ ↦ callPayoff_nonneg x _)
          (Eventually.of_forall hsub₁))
    rw [integral_sub (hf_int.mono_set hsub₁) (integrableOn_const (hs := measure_Ioo_lt_top.ne)),
      setIntegral_const, smul_eq_mul, Real.volume_real_Ioo_of_le hp0.le, sub_zero] at h1
    linarith [setIntegral_survivalQuantile_Ioo_eq hνf.integrable_id hp0 hp1]

/-- Additivity of upper quantile tail integrals for `comonotoneSumMeasure s μ`. -/
theorem setIntegral_survivalQuantile_comonotoneSumMeasure {s : Finset ι} {μ : ι → Measure ℝ}
    (hμ : ∀ i ∈ s, HasFiniteFirstMoment (μ i)) {p : ℝ} (hp0 : 0 < p) (hp1 : p < 1) :
    ∫ u in Set.Ioo 0 p, survivalQuantile (comonotoneSumMeasure s μ) u =
      ∑ i ∈ s, ∫ u in Set.Ioo 0 p, survivalQuantile (μ i) u := by
  have hint : IntegrableOn (comonotoneSum s μ) (Set.Ioo 0 1) :=
    integrable_finsetSum s fun i hi ↦ have := (hμ i hi).isProbabilityMeasure
      (integrableOn_survivalQuantile_iff (μ i)).mpr (hμ i hi).integrable_id
  rw [comonotoneSumMeasure_def, setIntegral_survivalQuantile_map_antitoneOn
    (measurable_comonotoneSum s μ) (antitoneOn_comonotoneSum s μ) hint hp0 hp1]
  exact integral_finsetSum s fun i hi ↦ have := (hμ i hi).isProbabilityMeasure
    ((integrableOn_survivalQuantile_iff (μ i)).mpr (hμ i hi).integrable_id).mono_set
      (Set.Ioo_subset_Ioo_right hp1.le)

/-- Pointwise subadditivity of stop-loss call payoffs over finite sums. -/
theorem callPayoff_sum_le_sum_callPayoff (s : Finset ι) (v y : ι → ℝ) :
    callPayoff (∑ i ∈ s, v i) (∑ i ∈ s, y i) ≤ ∑ i ∈ s, callPayoff (v i) (y i) := by
  rw [callPayoff_apply]
  refine max_le ?_ (Finset.sum_nonneg fun i _ ↦ callPayoff_nonneg (v i) (y i))
  rw [← Finset.sum_sub_distrib]; exact Finset.sum_le_sum fun i _ ↦ sub_le_callPayoff (v i) (y i)

/-- Monotonicity of `comonotoneSumMeasure` in the marginals under `IsIncreasingConvexOrder`. -/
theorem isIncreasingConvexOrder_comonotoneSumMeasure_of_isIncreasingConvexOrder {s : Finset ι}
    {μ ν : ι → Measure ℝ} (h : ∀ i ∈ s, IsIncreasingConvexOrder (μ i) (ν i)) :
    IsIncreasingConvexOrder (comonotoneSumMeasure s μ) (comonotoneSumMeasure s ν) := by
  have hμ : ∀ i ∈ s, HasFiniteFirstMoment (μ i) := fun i hi ↦ (h i hi).hasFiniteFirstMoment_left
  have hν : ∀ i ∈ s, HasFiniteFirstMoment (ν i) := fun i hi ↦ (h i hi).hasFiniteFirstMoment_right
  refine ((tfae_isIncreasingConvexOrder_real
    (hasFiniteFirstMoment_comonotoneSumMeasure hμ).integrable_id
    (hasFiniteFirstMoment_comonotoneSumMeasure hν).integrable_id).out 1 5).mpr fun p hp ↦ ?_
  rw [setIntegral_survivalQuantile_comonotoneSumMeasure hμ hp.1 hp.2,
    setIntegral_survivalQuantile_comonotoneSumMeasure hν hp.1 hp.2]
  exact Finset.sum_le_sum fun i hi ↦
    have := (hμ i hi).isProbabilityMeasure; have := (hν i hi).isProbabilityMeasure
    (((tfae_isIncreasingConvexOrder_real (hμ i hi).integrable_id
      (hν i hi).integrable_id).out 1 5).mp (h i hi) :
      ∀ q ∈ Set.Ioo (0 : ℝ) 1, ∫ u in Set.Ioo 0 q, survivalQuantile (μ i) u ≤
        ∫ u in Set.Ioo 0 q, survivalQuantile (ν i) u) p hp

/-- Monotonicity of `comonotoneSumMeasure` in the marginals under `ConvexOrder`. -/
theorem convexOrder_comonotoneSumMeasure_of_convexOrder {s : Finset ι} {μ ν : ι → Measure ℝ}
    (h : ∀ i ∈ s, ConvexOrder (μ i) (ν i)) :
    ConvexOrder (comonotoneSumMeasure s μ) (comonotoneSumMeasure s ν) :=
  isIncreasingConvexOrder_and_integral_eq_iff_convexOrder.mp
    ⟨isIncreasingConvexOrder_comonotoneSumMeasure_of_isIncreasingConvexOrder
      fun i hi ↦ (h i hi).isIncreasingConvexOrder, by
      rw [integral_id_comonotoneSumMeasure fun i hi ↦ (h i hi).hasFiniteFirstMoment_left,
        integral_id_comonotoneSumMeasure fun i hi ↦ (h i hi).hasFiniteFirstMoment_right]
      exact Finset.sum_congr rfl fun i hi ↦ (h i hi).integral_id_eq⟩

/-- Identical-marginal co-monotone sum reduces to linear scaling `x ↦ s.card * x`. -/
theorem comonotoneSumMeasure_const (s : Finset ι) (μ : Measure ℝ) [IsProbabilityMeasure μ] :
    comonotoneSumMeasure s (fun _ ↦ μ) = μ.map fun x : ℝ ↦ (s.card : ℝ) * x := by
  rw [comonotoneSumMeasure_def, show comonotoneSum s (fun _ ↦ μ) =
      (fun x : ℝ ↦ (s.card : ℝ) * x) ∘ survivalQuantile μ by ext u; simp,
    ← Measure.map_map (by fun_prop) (measurable_survivalQuantile μ),
    map_survivalQuantile_volume_Ioo μ]

/-- Explicit quantile representation of a co-monotone sum of Fréchet extremal laws. -/
theorem comonotoneSumMeasure_frechetMaxMeasure_eq {s : Finset ι} {μ : Measure ℝ}
    {n : ι → ℕ} (hn : ∀ i ∈ s, 1 ≤ n i) :
    comonotoneSumMeasure s (fun i ↦ frechetMaxMeasure μ (n i)) =
      (volume.restrict (Set.Ioo (0 : ℝ) 1)).map
        fun u ↦ ∑ i ∈ s, survivalQuantile μ (u / (n i : ℝ)) := by
  rw [comonotoneSumMeasure_def]
  exact Measure.map_congr (ae_restrict_of_forall_mem measurableSet_Ioo fun _ hu ↦
    Finset.sum_congr rfl fun i hi ↦ survivalQuantile_frechetMaxMeasure (hn i hi) hu.2)

section SumMajorization
variable [MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]

/-- **Co-monotone convex majorization (increasing convex order)** for finite sums. -/
theorem isIncreasingConvexOrder_map_sum_comonotoneSumMeasure {s : Finset ι} {Y : ι → Ω → ℝ}
    (hYm : ∀ i ∈ s, Measurable (Y i)) (hYi : ∀ i ∈ s, Integrable (Y i) P) :
    IsIncreasingConvexOrder (P.map fun ω ↦ ∑ i ∈ s, Y i ω)
      (comonotoneSumMeasure s fun i ↦ P.map (Y i)) := by
  have hSm := Finset.measurable_sum s hYm; have hSi := integrable_finsetSum s hYi
  have hSf := hasFiniteFirstMoment_map hSm hSi; have := hSf.isProbabilityMeasure
  have hμf : ∀ i ∈ s, HasFiniteFirstMoment (P.map (Y i)) := fun i hi ↦
    hasFiniteFirstMoment_map (hYm i hi) (hYi i hi)
  refine ((tfae_isIncreasingConvexOrder_real hSf.integrable_id
    (hasFiniteFirstMoment_comonotoneSumMeasure hμf).integrable_id).out 1 5).mpr fun p hp ↦ ?_
  rw [setIntegral_survivalQuantile_comonotoneSumMeasure hμf hp.1 hp.2]
  let v : ι → ℝ := fun i ↦ survivalQuantile (P.map (Y i)) p
  have hcp (i : ι) (hi : i ∈ s) := integrable_callPayoff_comp (hYm i hi) (hYi i hi) (v i)
  have hcl : callPriceMeasure (P.map fun ω ↦ ∑ i ∈ s, Y i ω) (∑ i ∈ s, v i) ≤
      ∑ i ∈ s, callPriceMeasure (P.map (Y i)) (v i) := by
    rw [callPriceMeasure_map_eq hSm, Finset.sum_congr rfl fun i hi ↦
      callPriceMeasure_map_eq (hYm i hi) (v i), ← integral_finsetSum s hcp]
    exact integral_mono (integrable_callPayoff_comp hSm hSi _) (integrable_finsetSum s hcp)
      fun ω ↦ callPayoff_sum_le_sum_callPayoff s v (fun i ↦ Y i ω)
  have hse : ∑ i ∈ s, ∫ u in Set.Ioo 0 p, survivalQuantile (P.map (Y i)) u =
      p * ∑ i ∈ s, v i + ∑ i ∈ s, callPriceMeasure (P.map (Y i)) (v i) := by
    rw [Finset.mul_sum, ← Finset.sum_add_distrib]
    exact Finset.sum_congr rfl fun i hi ↦ have := (hμf i hi).isProbabilityMeasure
      setIntegral_survivalQuantile_Ioo_eq (hμf i hi).integrable_id hp.1 hp.2
  linarith [setIntegral_survivalQuantile_Ioo_le hSf.integrable_id hp.1 hp.2 (∑ i ∈ s, v i)]

/-- Call-price domination of a finite sum by the co-monotone sum of its marginals. -/
theorem callPriceMeasure_map_sum_le_comonotoneSumMeasure {s : Finset ι} {Y : ι → Ω → ℝ}
    (hYm : ∀ i ∈ s, Measurable (Y i)) (hYi : ∀ i ∈ s, Integrable (Y i) P) (x : ℝ) :
    callPriceMeasure (P.map fun ω ↦ ∑ i ∈ s, Y i ω) x ≤
      callPriceMeasure (comonotoneSumMeasure s fun i ↦ P.map (Y i)) x := by
  have hicx := isIncreasingConvexOrder_map_sum_comonotoneSumMeasure hYm hYi
  have := hicx.hasFiniteFirstMoment_left.isProbabilityMeasure
  exact (((tfae_isIncreasingConvexOrder_real hicx.hasFiniteFirstMoment_left.integrable_id
    hicx.hasFiniteFirstMoment_right.integrable_id).out 1 3).mp hicx : ∀ y, _ ≤ _) x

/-- **Hardy–Littlewood–Pólya / Meilijson–Nádas convex majorization of sums** in `ConvexOrder`. -/
theorem convexOrder_map_sum_comonotoneSumMeasure {s : Finset ι} {Y : ι → Ω → ℝ}
    (hYm : ∀ i ∈ s, Measurable (Y i)) (hYi : ∀ i ∈ s, Integrable (Y i) P) :
    ConvexOrder (P.map fun ω ↦ ∑ i ∈ s, Y i ω) (comonotoneSumMeasure s fun i ↦ P.map (Y i)) :=
  isIncreasingConvexOrder_and_integral_eq_iff_convexOrder.mp
    ⟨isIncreasingConvexOrder_map_sum_comonotoneSumMeasure hYm hYi, by
      rw [integral_map (f := fun x : ℝ ↦ x) (Finset.measurable_sum s hYm).aemeasurable
          aestronglyMeasurable_id, integral_finsetSum s hYi,
        integral_id_comonotoneSumMeasure fun i hi ↦ hasFiniteFirstMoment_map (hYm i hi) (hYi i hi)]
      exact Finset.sum_congr rfl fun i hi ↦
        (integral_map (f := fun x : ℝ ↦ x) (hYm i hi).aemeasurable aestronglyMeasurable_id).symm⟩

/-- Combined sum-and-marginal dominance in `IsIncreasingConvexOrder`. -/
theorem isIncreasingConvexOrder_map_sum_comonotoneSumMeasure_of_le {s : Finset ι} {Y : ι → Ω → ℝ}
    {ν : ι → Measure ℝ} (hYm : ∀ i ∈ s, Measurable (Y i))
    (h : ∀ i ∈ s, IsIncreasingConvexOrder (P.map (Y i)) (ν i)) :
    IsIncreasingConvexOrder (P.map fun ω ↦ ∑ i ∈ s, Y i ω) (comonotoneSumMeasure s ν) :=
  (isIncreasingConvexOrder_map_sum_comonotoneSumMeasure hYm fun i hi ↦
    integrable_of_map_id (hYm i hi) (h i hi).hasFiniteFirstMoment_left.integrable_id).trans
    (isIncreasingConvexOrder_comonotoneSumMeasure_of_isIncreasingConvexOrder h)

/-- Identical-marginal convex majorization: `∑ i ∈ s, Y i ≼_cx s.card • Y₁`. -/
theorem convexOrder_map_sum_smul {s : Finset ι} {Y : ι → Ω → ℝ} {μ : Measure ℝ}
    (hμ : HasFiniteFirstMoment μ) (hYm : ∀ i ∈ s, Measurable (Y i))
    (hlaw : ∀ i ∈ s, P.map (Y i) = μ) :
    ConvexOrder (P.map fun ω ↦ ∑ i ∈ s, Y i ω) (μ.map fun x : ℝ ↦ (s.card : ℝ) * x) := by
  have := hμ.isProbabilityMeasure
  have hcx := convexOrder_map_sum_comonotoneSumMeasure hYm fun i hi ↦
    integrable_of_map_id (hYm i hi) (hlaw i hi ▸ hμ.integrable_id)
  have heq : comonotoneSumMeasure s (fun i ↦ P.map (Y i)) = comonotoneSumMeasure s (fun _ ↦ μ) := by
    rw [comonotoneSumMeasure_def, comonotoneSumMeasure_def]; congr 1; ext u
    simp only [comonotoneSum_apply]; exact Finset.sum_congr rfl fun i hi ↦ by rw [hlaw i hi]
  rwa [heq, comonotoneSumMeasure_const] at hcx

/-- **Series-parallel master theorem**: sums of block maxima are dominated in
`IsIncreasingConvexOrder` by the co-monotone sum of Fréchet extremal laws. -/
theorem isIncreasingConvexOrder_map_sum_sup'_comonotoneFrechet {s : Finset ι} {B : ι → Finset κ}
    (hB : ∀ i, (B i).Nonempty) {X : ι → κ → Ω → ℝ} {μ : Measure ℝ} (hμ : HasFiniteFirstMoment μ)
    (hX : ∀ i ∈ s, ∀ j ∈ B i, Measurable (X i j))
    (hlaw : ∀ i ∈ s, ∀ j ∈ B i, P.map (X i j) = μ) :
    IsIncreasingConvexOrder (P.map fun ω ↦ ∑ i ∈ s, (B i).sup' (hB i) fun j ↦ X i j ω)
      (comonotoneSumMeasure s fun i ↦ frechetMaxMeasure μ (B i).card) :=
  isIncreasingConvexOrder_map_sum_comonotoneSumMeasure_of_le
    (fun i hi ↦ measurable_finset_sup' (hB i) (hX i hi))
    (fun i hi ↦ isIncreasingConvexOrder_map_sup'_frechetMaxMeasure (hB i) hμ (hX i hi) (hlaw i hi))

end SumMajorization

end ComonotoneSum

/-! ### Part 3: General Meilijson–Nádas partial-sum maximum bound and series-parallel tightness -/

section MeilijsonNadas

variable {Ω ι κ : Type*}

/-- Maximum of partial sums `max_{k ∈ K} ∑_{n ∈ I k} x n`. -/
def partialSumMax (K : Finset κ) (hK : K.Nonempty) (I : κ → Finset ι) (x : ι → ℝ) : ℝ :=
  K.sup' hK fun k ↦ ∑ n ∈ I k, x n

lemma partialSumMax_def (K : Finset κ) (hK : K.Nonempty) (I : κ → Finset ι) :
    partialSumMax K hK I = fun x ↦ K.sup' hK fun k ↦ ∑ n ∈ I k, x n := by rfl

@[simp, grind =] lemma partialSumMax_apply (K : Finset κ) (hK : K.Nonempty) (I : κ → Finset ι)
    (x : ι → ℝ) : partialSumMax K hK I x = K.sup' hK fun k ↦ ∑ n ∈ I k, x n := by rfl

/-- **Meilijson–Nádas pointwise inequality** for `partialSumMax`. -/
theorem meilijsonNadasPointwise_le {s : Finset ι} {K : Finset κ} (hK : K.Nonempty)
    {I : κ → Finset ι} (hsub : ∀ k ∈ K, I k ⊆ s) (x v : ι → ℝ) (t : ℝ) :
    callPayoff t (partialSumMax K hK I x) ≤
      ∑ n ∈ s, callPayoff (v n) (x n) + callPayoff t (partialSumMax K hK I v) := by
  rw [callPayoff_apply]
  refine max_le ?_ (add_nonneg (Finset.sum_nonneg fun n _ ↦ callPayoff_nonneg (v n) (x n))
    (callPayoff_nonneg t _))
  rw [partialSumMax_apply, sub_le_iff_le_add]
  refine (Finset.sup'_le_iff hK _).mpr fun k hk ↦ ?_
  have h1 : (∑ n ∈ I k, x n) - ∑ n ∈ I k, v n ≤ ∑ n ∈ s, callPayoff (v n) (x n) := by
    rw [← Finset.sum_sub_distrib]
    exact (Finset.sum_le_sum fun n _ ↦ sub_le_callPayoff (v n) (x n)).trans
      (Finset.sum_le_sum_of_subset_of_nonneg (hsub k hk) fun n _ _ ↦ callPayoff_nonneg (v n) (x n))
  have h2 : (∑ n ∈ I k, v n) - t ≤ callPayoff t (partialSumMax K hK I v) :=
    (sub_le_sub_right (Finset.le_sup' (fun k' ↦ ∑ n ∈ I k', v n) hk) t).trans
      (sub_le_callPayoff t _)
  linarith

section Envelope
variable (s : Finset ι) (K : Finset κ) (hK : K.Nonempty) (I : κ → Finset ι) (μ : ι → Measure ℝ)

/-- The Meilijson–Nádas dual convex upper bound envelope `B(t)`. -/
noncomputable def meilijsonNadasEnvelope (t : ℝ) : ℝ :=
  ⨅ v : ι → ℝ, (∑ n ∈ s, callPriceMeasure (μ n) (v n) + callPayoff t (partialSumMax K hK I v))

lemma meilijsonNadasEnvelope_def : meilijsonNadasEnvelope s K hK I μ = fun t ↦ ⨅ v : ι → ℝ,
    (∑ n ∈ s, callPriceMeasure (μ n) (v n) + callPayoff t (partialSumMax K hK I v)) := by rfl

@[simp, grind =] lemma meilijsonNadasEnvelope_apply (t : ℝ) :
    meilijsonNadasEnvelope s K hK I μ t = ⨅ v : ι → ℝ,
      (∑ n ∈ s, callPriceMeasure (μ n) (v n) + callPayoff t (partialSumMax K hK I v)) := by rfl

lemma meilijsonNadasEnvelope_nonneg (t : ℝ) : 0 ≤ meilijsonNadasEnvelope s K hK I μ t :=
  le_ciInf fun v ↦ add_nonneg
    (Finset.sum_nonneg fun n _ ↦ callPriceMeasure_nonneg (μ n) (v n)) (callPayoff_nonneg t _)

lemma meilijsonNadasEnvelope_le (t : ℝ) (v : ι → ℝ) : meilijsonNadasEnvelope s K hK I μ t ≤
    ∑ n ∈ s, callPriceMeasure (μ n) (v n) + callPayoff t (partialSumMax K hK I v) :=
  ciInf_le ⟨0, fun _ ⟨w, hw⟩ ↦ hw ▸ add_nonneg
    (Finset.sum_nonneg fun n _ ↦ callPriceMeasure_nonneg (μ n) (w n)) (callPayoff_nonneg t _)⟩ v

/-- `meilijsonNadasEnvelope` is antitone in the strike `t`. -/
theorem antitone_meilijsonNadasEnvelope : Antitone (meilijsonNadasEnvelope s K hK I μ) :=
  fun _ _ hle ↦ le_ciInf fun v ↦ (meilijsonNadasEnvelope_le s K hK I μ _ v).trans <| by
    rw [callPayoff_apply, callPayoff_apply]
    exact add_le_add_right (max_le_max_right 0 (sub_le_sub_left hle _)) _

/-- `meilijsonNadasEnvelope` has slope at least `-1`: `B(t₁) - B(t₂) ≤ t₂ - t₁` for `t₁ ≤ t₂`. -/
theorem meilijsonNadasEnvelope_sub_le {t₁ t₂ : ℝ} (hle : t₁ ≤ t₂) :
    meilijsonNadasEnvelope s K hK I μ t₁ - meilijsonNadasEnvelope s K hK I μ t₂ ≤ t₂ - t₁ := by
  have h1 : meilijsonNadasEnvelope s K hK I μ t₁ - (t₂ - t₁) ≤
      meilijsonNadasEnvelope s K hK I μ t₂ := le_ciInf fun v ↦ by
    have hcp : callPayoff t₁ (partialSumMax K hK I v) ≤
        callPayoff t₂ (partialSumMax K hK I v) + (t₂ - t₁) := by
      rw [callPayoff_apply]
      exact max_le (by linarith [sub_le_callPayoff t₂ (partialSumMax K hK I v)])
        (add_nonneg (callPayoff_nonneg t₂ _) (sub_nonneg.mpr hle))
    linarith [meilijsonNadasEnvelope_le s K hK I μ t₁ v]
  linarith

/-- Constrained Meilijson–Nádas dual envelope over `{v | partialSumMax K hK I v ≤ t}`. -/
noncomputable def meilijsonNadasConstrainedEnvelope (t : ℝ) : ℝ :=
  ⨅ v : {v : ι → ℝ // partialSumMax K hK I v ≤ t}, ∑ n ∈ s, callPriceMeasure (μ n) (v.val n)

lemma meilijsonNadasConstrainedEnvelope_def : meilijsonNadasConstrainedEnvelope s K hK I μ =
    fun t ↦ ⨅ v : {v : ι → ℝ // partialSumMax K hK I v ≤ t},
      ∑ n ∈ s, callPriceMeasure (μ n) (v.val n) := by rfl

@[simp, grind =] lemma meilijsonNadasConstrainedEnvelope_apply (t : ℝ) :
    meilijsonNadasConstrainedEnvelope s K hK I μ t =
      ⨅ v : {v : ι → ℝ // partialSumMax K hK I v ≤ t},
        ∑ n ∈ s, callPriceMeasure (μ n) (v.val n) := by rfl

end Envelope

/-- `meilijsonNadasEnvelope` is convex on `ℝ` whenever every `μ n` (`n ∈ s`) has finite first
moment. -/
theorem convexOn_meilijsonNadasEnvelope {s : Finset ι} (K : Finset κ) (hK : K.Nonempty)
    (I : κ → Finset ι) {μ : ι → Measure ℝ} (hμ : ∀ n ∈ s, HasFiniteFirstMoment (μ n)) :
    ConvexOn ℝ Set.univ (meilijsonNadasEnvelope s K hK I μ) := by
  refine ⟨convex_univ, fun t₁ _ t₂ _ a b ha hb hab ↦ ?_⟩; simp only [smul_eq_mul]
  rcases ha.eq_or_lt with rfl | ha_pos; · simp [show b = 1 by linarith]
  rcases hb.eq_or_lt with rfl | hb_pos; · simp [show a = 1 by linarith]
  let F : ℝ → (ι → ℝ) → ℝ := fun t v ↦
    ∑ n ∈ s, callPriceMeasure (μ n) (v n) + callPayoff t (partialSumMax K hK I v)
  have hpair (v₁ v₂ : ι → ℝ) :
      meilijsonNadasEnvelope s K hK I μ (a * t₁ + b * t₂) ≤ a * F t₁ v₁ + b * F t₂ v₂ := by
    let v : ι → ℝ := fun n ↦ a * v₁ n + b * v₂ n
    have hM : partialSumMax K hK I v ≤
        a * partialSumMax K hK I v₁ + b * partialSumMax K hK I v₂ :=
      (Finset.sup'_le_iff hK _).mpr fun k hk ↦ by
        rw [show ∑ n ∈ I k, v n = a * ∑ n ∈ I k, v₁ n + b * ∑ n ∈ I k, v₂ n by
          simp only [v, Finset.sum_add_distrib, Finset.mul_sum]]
        exact add_le_add
          (mul_le_mul_of_nonneg_left (Finset.le_sup' (fun k' ↦ ∑ n ∈ I k', v₁ n) hk) ha)
          (mul_le_mul_of_nonneg_left (Finset.le_sup' (fun k' ↦ ∑ n ∈ I k', v₂ n) hk) hb)
    have hcp : callPayoff (a * t₁ + b * t₂) (partialSumMax K hK I v) ≤
        a * callPayoff t₁ (partialSumMax K hK I v₁) +
          b * callPayoff t₂ (partialSumMax K hK I v₂) := by
      have := mul_le_mul_of_nonneg_left (sub_le_callPayoff t₁ (partialSumMax K hK I v₁)) ha
      have := mul_le_mul_of_nonneg_left (sub_le_callPayoff t₂ (partialSumMax K hK I v₂)) hb
      rw [callPayoff_apply]; exact max_le (by linarith)
        (add_nonneg (mul_nonneg ha (callPayoff_nonneg t₁ _))
          (mul_nonneg hb (callPayoff_nonneg t₂ _)))
    have hsum : ∑ n ∈ s, callPriceMeasure (μ n) (v n) ≤
        a * ∑ n ∈ s, callPriceMeasure (μ n) (v₁ n) +
          b * ∑ n ∈ s, callPriceMeasure (μ n) (v₂ n) := by
      rw [Finset.mul_sum, Finset.mul_sum, ← Finset.sum_add_distrib]
      exact Finset.sum_le_sum fun n hn ↦ have := (hμ n hn).isProbabilityMeasure
        by simpa only [v, smul_eq_mul] using
          (convexOn_callPriceMeasure (hμ n hn).integrable_id).2 (mem_univ _) (mem_univ _) ha hb hab
    linarith [meilijsonNadasEnvelope_le s K hK I μ (a * t₁ + b * t₂) v]
  have h1 (v₂ : ι → ℝ) : meilijsonNadasEnvelope s K hK I μ (a * t₁ + b * t₂) - b * F t₂ v₂ ≤
      a * meilijsonNadasEnvelope s K hK I μ t₁ := (div_le_iff₀' ha_pos).mp <|
    le_ciInf fun v₁ ↦ (div_le_iff₀' ha_pos).mpr (by linarith [hpair v₁ v₂])
  have h2 : meilijsonNadasEnvelope s K hK I μ (a * t₁ + b * t₂) -
      a * meilijsonNadasEnvelope s K hK I μ t₁ ≤ b * meilijsonNadasEnvelope s K hK I μ t₂ :=
    (div_le_iff₀' hb_pos).mp <| le_ciInf fun v₂ ↦ (div_le_iff₀' hb_pos).mpr (by linarith [h1 v₂])
  linarith

/-- **Meilijson–Nádas expectation bound (fixed trial vector `v`)** for `partialSumMax`. -/
theorem callPriceMeasure_partialSumMax_le_sum_add [MeasurableSpace Ω] {P : Measure Ω}
    [IsProbabilityMeasure P] {s : Finset ι} {K : Finset κ} (hK : K.Nonempty) {I : κ → Finset ι}
    (hsub : ∀ k ∈ K, I k ⊆ s) {X : ι → Ω → ℝ} (hXm : ∀ n ∈ s, Measurable (X n))
    (hXi : ∀ n ∈ s, Integrable (X n) P) (v : ι → ℝ) (t : ℝ) :
    callPriceMeasure (P.map fun ω ↦ partialSumMax K hK I fun n ↦ X n ω) t ≤
      ∑ n ∈ s, callPriceMeasure (P.map (X n)) (v n) + callPayoff t (partialSumMax K hK I v) := by
  have hMm : Measurable (fun ω ↦ partialSumMax K hK I fun n ↦ X n ω) :=
    measurable_finset_sup' hK fun k hk ↦ Finset.measurable_sum (I k) fun n hn ↦ hXm n (hsub k hk hn)
  have hMi : Integrable (fun ω ↦ partialSumMax K hK I fun n ↦ X n ω) P :=
    integrable_finset_sup' hK fun k hk ↦ integrable_finsetSum (I k) fun n hn ↦ hXi n (hsub k hk hn)
  have hcp (n : ι) (hn : n ∈ s) := integrable_callPayoff_comp (hXm n hn) (hXi n hn) (v n)
  rw [callPriceMeasure_map_eq hMm, Finset.sum_congr rfl fun n hn ↦
      callPriceMeasure_map_eq (hXm n hn) (v n), ← integral_finsetSum s hcp,
    show callPayoff t (partialSumMax K hK I v) = ∫ _ : Ω, callPayoff t (partialSumMax K hK I v) ∂P
      by rw [integral_const, probReal_univ, one_smul],
    ← integral_add (integrable_finsetSum s hcp) (integrable_const _)]
  exact integral_mono (integrable_callPayoff_comp hMm hMi t)
    ((integrable_finsetSum s hcp).add (integrable_const _))
    fun ω ↦ meilijsonNadasPointwise_le hK hsub (fun n ↦ X n ω) v t

/-- **Meilijson–Nádas envelope bound** for `partialSumMax`. -/
theorem callPriceMeasure_partialSumMax_le_meilijsonNadasEnvelope [MeasurableSpace Ω] {P : Measure Ω}
    [IsProbabilityMeasure P] {s : Finset ι} {K : Finset κ} (hK : K.Nonempty) {I : κ → Finset ι}
    (hsub : ∀ k ∈ K, I k ⊆ s) {X : ι → Ω → ℝ} (hXm : ∀ n ∈ s, Measurable (X n))
    (hXi : ∀ n ∈ s, Integrable (X n) P) (t : ℝ) :
    callPriceMeasure (P.map fun ω ↦ partialSumMax K hK I fun n ↦ X n ω) t ≤
      meilijsonNadasEnvelope s K hK I (fun n ↦ P.map (X n)) t :=
  le_ciInf fun v ↦ callPriceMeasure_partialSumMax_le_sum_add hK hsub hXm hXi v t

private lemma nonempty_constrained_thresholds {K : Finset κ} (hK : K.Nonempty) {I : κ → Finset ι}
    (hI : ∀ k ∈ K, (I k).Nonempty) (t : ℝ) :
    Nonempty {v : ι → ℝ // partialSumMax K hK I v ≤ t} :=
  ⟨⟨fun _ ↦ min 0 t, (Finset.sup'_le_iff hK _).mpr fun k hk ↦ by
    rw [Finset.sum_const, nsmul_eq_mul]
    have hc : (1 : ℝ) ≤ ((I k).card : ℝ) := by exact_mod_cast (hI k hk).card_pos
    rcases le_total 0 t with ht | ht
    · rw [min_eq_left ht, mul_zero]; exact ht
    · rw [min_eq_right ht]; nlinarith⟩⟩

lemma meilijsonNadasConstrainedEnvelope_nonneg (s : Finset ι) {K : Finset κ} (hK : K.Nonempty)
    {I : κ → Finset ι} (hI : ∀ k ∈ K, (I k).Nonempty) (μ : ι → Measure ℝ) (t : ℝ) :
    0 ≤ meilijsonNadasConstrainedEnvelope s K hK I μ t :=
  have := nonempty_constrained_thresholds hK hI t
  le_ciInf fun v ↦ Finset.sum_nonneg fun n _ ↦ callPriceMeasure_nonneg (μ n) (v.val n)

/-- The unconstrained Meilijson–Nádas envelope is bounded above by the constrained envelope. -/
theorem meilijsonNadasEnvelope_le_constrainedEnvelope (s : Finset ι) {K : Finset κ}
    (hK : K.Nonempty) {I : κ → Finset ι} (hI : ∀ k ∈ K, (I k).Nonempty) (μ : ι → Measure ℝ)
    (t : ℝ) :
    meilijsonNadasEnvelope s K hK I μ t ≤ meilijsonNadasConstrainedEnvelope s K hK I μ t :=
  have := nonempty_constrained_thresholds hK hI t
  le_ciInf fun v ↦ by simpa only [callPayoff_of_le v.property, add_zero] using
    meilijsonNadasEnvelope_le s K hK I μ t v.val

/-- Exact infimal-convolution identity `B(t) = ⨅ x ≥ t, (B_c(x) + (x - t))`. -/
theorem meilijsonNadasEnvelope_eq_iInf_constrainedEnvelope (s : Finset ι) {K : Finset κ}
    (hK : K.Nonempty) {I : κ → Finset ι} (hI : ∀ k ∈ K, (I k).Nonempty) (μ : ι → Measure ℝ)
    (t : ℝ) :
    meilijsonNadasEnvelope s K hK I μ t =
      ⨅ x : {x : ℝ // t ≤
          x}, (meilijsonNadasConstrainedEnvelope s K hK I μ x.val + (x.val - t)) := by
  have : Nonempty {x : ℝ // t ≤ x} := ⟨⟨t, le_rfl⟩⟩
  have hbx : BddBelow (Set.range fun x : {x : ℝ // t ≤ x} ↦
      meilijsonNadasConstrainedEnvelope s K hK I μ x.val + (x.val - t)) :=
    ⟨0, fun _ ⟨x, hx⟩ ↦ hx ▸ add_nonneg
      (meilijsonNadasConstrainedEnvelope_nonneg s hK hI μ x.val) (sub_nonneg.mpr x.property)⟩
  refine le_antisymm (le_ciInf fun x ↦ ?_) (le_ciInf fun v ↦ ?_)
  · have := nonempty_constrained_thresholds hK hI x.val
    have hle : meilijsonNadasEnvelope s K hK I μ t - (x.val - t) ≤
        meilijsonNadasConstrainedEnvelope s K hK I μ x.val := le_ciInf fun v ↦ by
      have hcp : callPayoff t (partialSumMax K hK I v.val) ≤ x.val - t := by
        rw [callPayoff_apply]; exact max_le (sub_le_sub_right v.property t)
            (sub_nonneg.mpr x.property)
      linarith [meilijsonNadasEnvelope_le s K hK I μ t v.val]
    linarith
  · let x : {x : ℝ // t ≤ x} := ⟨max t (partialSumMax K hK I v), le_max_left _ _⟩
    have hbv : BddBelow (Set.range fun w : {w : ι → ℝ // partialSumMax K hK I w ≤ x.val} ↦
        ∑ n ∈ s, callPriceMeasure (μ n) (w.val n)) :=
      ⟨0, fun _ ⟨w, hw⟩ ↦ hw ▸ Finset.sum_nonneg fun n _ ↦ callPriceMeasure_nonneg _ _⟩
    have h1 := ciInf_le hbx x
    have h2 : meilijsonNadasConstrainedEnvelope s K hK I μ x.val ≤
        ∑ n ∈ s, callPriceMeasure (μ n) (v n) := ciInf_le hbv ⟨v, le_max_right _ _⟩
    have hxt : x.val - t = callPayoff t (partialSumMax K hK I v) := by
      dsimp only [x]; rw [callPayoff_apply, ← max_sub_sub_right, sub_self, max_comm]
    linarith

/-- Slope `-1` linear modification of `f : ℝ → ℝ` below threshold `x₀`. -/
noncomputable def slopeNegOneMod (f : ℝ → ℝ) (x₀ t : ℝ) : ℝ :=
  if t ≤ x₀ then f x₀ + (x₀ - t) else f t

lemma slopeNegOneMod_def (f : ℝ → ℝ) (x₀ : ℝ) :
    slopeNegOneMod f x₀ = fun t ↦ if t ≤ x₀ then f x₀ + (x₀ - t) else f t := by rfl

@[simp, grind =] lemma slopeNegOneMod_apply (f : ℝ → ℝ) (x₀ t : ℝ) :
    slopeNegOneMod f x₀ t = if t ≤ x₀ then f x₀ + (x₀ - t) else f t := by rfl

lemma slopeNegOneMod_nonneg {f : ℝ → ℝ} (hf : ∀ x, 0 ≤ f x) (x₀ t : ℝ) :
    0 ≤ slopeNegOneMod f x₀ t := by
  rw [slopeNegOneMod_apply]; split_ifs
  · linarith [hf x₀]
  · exact hf t

/-- `slopeNegOneMod f x₀` is antitone whenever `f` is antitone. -/
theorem antitone_slopeNegOneMod {f : ℝ → ℝ} (hf : Antitone f) (x₀ : ℝ) :
    Antitone (slopeNegOneMod f x₀) := fun t₁ t₂ hle ↦ by
  simp only [slopeNegOneMod_apply]; split_ifs with h1 h2 h2
  · linarith
  · exact absurd (hle.trans h1) h2
  · linarith [hf (not_le.mp h1).le]
  · exact hf hle

/-- Convexity of the slope `-1` modification when `f` is convex with right-slope `≥ -1` at `x₀`. -/
theorem convexOn_slopeNegOneMod {f : ℝ → ℝ} (hf : ConvexOn ℝ Set.univ f) {x₀ : ℝ}
    (hslope : ∀ x, x₀ ≤ x → f x₀ - f x ≤ x - x₀) : ConvexOn ℝ Set.univ (slopeNegOneMod f x₀) := by
  have haux {t₁ t₂ a b : ℝ} (ht₁ : t₁ ≤ x₀) (ht₂ : x₀ < t₂) (ha : 0 ≤ a) (hb : 0 ≤ b)
      (hab : a + b = 1) :
      slopeNegOneMod f x₀ (a * t₁ + b * t₂) ≤ a * (f x₀ + (x₀ - t₁)) + b * f t₂ := by
    have ha1 : a = 1 - b := by linarith
    rw [slopeNegOneMod_apply]; split_ifs with hm
    · have := mul_le_mul_of_nonneg_left (hslope t₂ ht₂.le) hb; rw [ha1]; linarith
    · set t := a * t₁ + b * t₂; have ht_gt : x₀ < t := not_le.mp hm
      have hd : 0 < t₂ - x₀ := sub_pos.mpr ht₂
      have ht_le : t ≤ t₂ := by
        have := mul_le_mul_of_nonneg_left (ht₁.trans ht₂.le) ha
        rw [show t = a * t₁ + b * t₂ from rfl]; rw [ha1] at this ⊢; linarith
      set lam := (t - x₀) / (t₂ - x₀)
      have hcomb : (1 - lam) * x₀ + lam * t₂ = t := by
        dsimp only [lam]; field_simp [hd.ne']; ring
      have hconv := hf.2 (mem_univ x₀) (mem_univ t₂) (sub_nonneg.mpr ((div_le_one hd).mpr
        (by linarith))) (div_nonneg (sub_nonneg.mpr ht_gt.le) hd.le) (sub_add_cancel 1 lam)
      simp only [smul_eq_mul] at hconv; rw [show (1 - (t - x₀) / (t₂ - x₀)) * x₀ +
        (t - x₀) / (t₂ - x₀) * t₂ = t from hcomb] at hconv
      have hdiff : b - lam = a * (x₀ - t₁) / (t₂ - x₀) := by
        dsimp only [lam]; rw [eq_div_iff hd.ne', sub_mul, div_mul_cancel₀ _ hd.ne',
          show t = a * t₁ + b * t₂ from rfl, ha1]; ring
      have hkey : (b - lam) * (f x₀ - f t₂) ≤ a * (x₀ - t₁) :=
        (mul_le_mul_of_nonneg_left (hslope t₂ ht₂.le) (by
          rw [hdiff]; exact div_nonneg (mul_nonneg ha (sub_nonneg.mpr ht₁)) hd.le)).trans_eq
          (by rw [hdiff, div_mul_cancel₀ _ hd.ne'])
      have halg : (1 - lam) * f x₀ + lam * f t₂ - (a * f x₀ + b * f t₂) =
          (b - lam) * (f x₀ - f t₂) := by rw [ha1]; ring
      linarith
  refine ⟨convex_univ, fun t₁ _ t₂ _ a b ha hb hab ↦ ?_⟩
  simp only [smul_eq_mul]; have ha1 : a = 1 - b := by linarith
  by_cases h1 : t₁ ≤ x₀ <;> by_cases h2 : t₂ ≤ x₀
  · have hm : a * t₁ + b * t₂ ≤ x₀ := by
      have := mul_le_mul_of_nonneg_left h1 ha; have := mul_le_mul_of_nonneg_left h2 hb
      linarith [show a * x₀ + b * x₀ = x₀ by rw [ha1]; ring]
    rw [slopeNegOneMod_apply, slopeNegOneMod_apply, slopeNegOneMod_apply,
      ite_eq_left h1, ite_eq_left h2, ite_eq_left hm, ha1]; ring_nf; exact le_rfl
  · rw [slopeNegOneMod_apply f x₀ t₁, slopeNegOneMod_apply f x₀ t₂, ite_eq_left h1, ite_eq_right h2]
    exact haux h1 (not_le.mp h2) ha hb hab
  · rw [slopeNegOneMod_apply f x₀ t₁, slopeNegOneMod_apply f x₀ t₂, ite_eq_right h1, ite_eq_left h2,
      add_comm (a * t₁), add_comm (a * f t₁)]
    exact haux h2 (not_le.mp h1) hb ha (add_comm a b ▸ hab)
  · have hm : ¬ a * t₁ + b * t₂ ≤ x₀ := not_le.mpr (by
      rcases ha.eq_or_lt with rfl | ha'
      · rw [show b = 1 by linarith]; linarith [not_le.mp h2]
      · have := mul_lt_mul_of_pos_left (not_le.mp h1) ha'
        have := mul_le_mul_of_nonneg_left (not_le.mp h2).le hb
        linarith [show a * x₀ + b * x₀ = x₀ by rw [ha1]; ring])
    rw [slopeNegOneMod_apply, slopeNegOneMod_apply, slopeNegOneMod_apply,
      ite_eq_right h1, ite_eq_right h2, ite_eq_right hm]
    simpa only [smul_eq_mul] using hf.2 (mem_univ t₁) (mem_univ t₂) ha hb hab

/-- The slope `-1` modification preserves call-price upper bounds for finite-first-moment laws. -/
theorem callPriceMeasure_le_slopeNegOneMod {μ : Measure ℝ} (hμ : HasFiniteFirstMoment μ)
    {f : ℝ → ℝ} (hf : ∀ x, callPriceMeasure μ x ≤ f x) (x₀ t : ℝ) :
    callPriceMeasure μ t ≤ slopeNegOneMod f x₀ t := by
  have := hμ.isProbabilityMeasure; rw [slopeNegOneMod_apply]; split_ifs with hle
  · have hlip : callPriceMeasure μ t - callPriceMeasure μ x₀ ≤ x₀ - t := by
      rw [callPriceMeasure_sub_eq_setIntegral_Ioo hμ.integrable_id hle]
      exact (setIntegral_mono_on ((integrableOn_survivalFun_Ioi hμ.integrable_id t).mono_set
        fun _ (h : _ ∈ Set.Ioo _ _) ↦ h.1) (integrableOn_const (hs := measure_Ioo_lt_top.ne))
        measurableSet_Ioo fun x _ ↦ survivalFun_le_one μ x).trans_eq
        (by rw [setIntegral_const, smul_eq_mul, Real.volume_real_Ioo_of_le hle, mul_one])
    linarith [hf x₀]
  · exact hf t

/-! #### Series-parallel tightness of `meilijsonNadasEnvelope` -/

section SeriesParallel

variable [Fintype ι]

private noncomputable def spF (B : ι → Finset κ) (μ : Measure ℝ) (u : ℝ) : ℝ :=
  ∑ i : ι, survivalQuantile μ (u / ((B i).card : ℝ))

private lemma measurable_spF (B : ι → Finset κ) (μ : Measure ℝ) : Measurable (spF B μ) :=
  Finset.measurable_sum Finset.univ fun _ _ ↦
    (measurable_survivalQuantile μ).comp (measurable_id.div_const _)

private lemma antitoneOn_spF {B : ι → Finset κ} (hB : ∀ i, (B i).Nonempty) (μ : Measure ℝ) :
    AntitoneOn (spF B μ) (Set.Ioo 0 1) := fun _ hu₁ _ hu₂ hle ↦
  Finset.sum_le_sum fun i _ ↦ antitoneOn_survivalQuantile μ
    ⟨div_pos hu₁.1 (by exact_mod_cast (hB i).card_pos), (div_lt_one
      (by exact_mod_cast (hB i).card_pos)).mpr (hu₁.2.trans_le (by exact_mod_cast (hB i).card_pos))⟩
    ⟨div_pos hu₂.1 (by exact_mod_cast (hB i).card_pos), (div_lt_one
      (by exact_mod_cast (hB i).card_pos)).mpr (hu₂.2.trans_le (by exact_mod_cast (hB i).card_pos))⟩
    (div_le_div_of_nonneg_right hle (by positivity))

private lemma integrableOn_spF {B : ι → Finset κ} (hB : ∀ i, (B i).Nonempty) {μ : Measure ℝ}
    (hμ : HasFiniteFirstMoment μ) : IntegrableOn (spF B μ) (Set.Ioo 0 1) :=
  integrable_finsetSum Finset.univ fun i _ ↦ integrable_of_map_id
    ((measurable_survivalQuantile μ).comp (measurable_id.div_const _))
    (hasFiniteFirstMoment_frechetMaxMeasure hμ (hB i).card_pos).integrable_id

private lemma spF_sum_callPrice {B : ι → Finset κ} (hB : ∀ i, (B i).Nonempty) {μ : Measure ℝ}
    (hμ : HasFiniteFirstMoment μ) {u : ℝ} (hu : u ∈ Set.Ioo (0 : ℝ) 1) :
    ∑ i : ι, ((B i).card : ℝ) * callPriceMeasure μ (survivalQuantile μ (u / ((B i).card : ℝ))) =
      (∫ w in Set.Ioo 0 u, spF B μ w) - u * spF B μ u := by
  have := hμ.isProbabilityMeasure
  have hQi (i : ι) : IntegrableOn (fun w ↦ survivalQuantile μ (w / ((B i).card : ℝ)))
      (Set.Ioo 0 1) := integrable_of_map_id
    ((measurable_survivalQuantile μ).comp (measurable_id.div_const _))
    (hasFiniteFirstMoment_frechetMaxMeasure hμ (hB i).card_pos).integrable_id
  rw [show ∫ w in Set.Ioo 0 u, spF B μ w = ∑ i : ι,
      ∫ w in Set.Ioo 0 u, survivalQuantile μ (w / ((B i).card : ℝ)) from
      integral_finsetSum Finset.univ fun i _ ↦ (hQi i).mono_set (Set.Ioo_subset_Ioo_right hu.2.le),
    spF, Finset.mul_sum, ← Finset.sum_sub_distrib]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  have hp : (0 : ℝ) < ((B i).card : ℝ) := by exact_mod_cast (hB i).card_pos
  have hg : (1 : ℝ) ≤ ((B i).card : ℝ) := by exact_mod_cast (hB i).card_pos
  have hq := congrArg (((B i).card : ℝ) * ·) (setIntegral_survivalQuantile_Ioo_eq hμ.integrable_id
    (div_pos hu.1 hp) ((div_lt_one hp).mpr (hu.2.trans_le hg)))
  rw [mul_add, ← mul_assoc, mul_div_cancel₀ _ hp.ne',
    ← setIntegral_survivalQuantile_div_nat (μ := μ) (hB i).card_pos u] at hq
  linarith

private lemma survivalFun_map_antitoneOn_bounds {F : ℝ → ℝ} (hFm : Measurable F)
    (hFa : AntitoneOn F (Set.Ioo 0 1)) {u : ℝ} (hu : u ∈ Set.Ioo (0 : ℝ) 1) :
    (∀ x, F u ≤ x → survivalFun ((volume.restrict (Set.Ioo (0 : ℝ) 1)).map F) x ≤ u) ∧
    (∀ x, x < F u → u ≤ survivalFun ((volume.restrict (Set.Ioo (0 : ℝ) 1)).map F) x) := by
  have := isProbabilityMeasure_volume_Ioo
  have : IsProbabilityMeasure ((volume.restrict (Set.Ioo (0 : ℝ) 1)).map F) :=
    (Measure.isProbabilityMeasure_map_iff hFm.aemeasurable).mpr inferInstance
  refine ⟨fun x hx ↦ ?_, fun x hx ↦ ?_⟩
  · rw [survivalFun_eq_measureReal_Ioi, measureReal_def, Measure.map_apply hFm measurableSet_Ioi,
      Measure.restrict_apply (hFm measurableSet_Ioi)]
    have hsub : F ⁻¹' Set.Ioi x ∩ Set.Ioo (0 : ℝ) 1 ⊆ Set.Ioo 0 u := fun w ⟨hwt, hw0, hw1⟩ ↦
      ⟨hw0, lt_of_not_ge fun huw ↦ hwt.not_ge ((hFa hu ⟨hw0, hw1⟩ huw).trans hx)⟩
    exact (ENNReal.toReal_mono measure_Ioo_lt_top.ne (measure_mono hsub)).trans_eq
      (by rw [Real.volume_Ioo, sub_zero, ENNReal.toReal_ofReal hu.1.le])
  · rw [survivalFun_eq_measureReal_Ioi, measureReal_def, Measure.map_apply hFm measurableSet_Ioi,
      Measure.restrict_apply (hFm measurableSet_Ioi)]
    have hsub : Set.Ioo (0 : ℝ) u ⊆ F ⁻¹' Set.Ioi x ∩ Set.Ioo (0 : ℝ) 1 := fun w ⟨hw0, hwu⟩ ↦
      ⟨hx.trans_le (hFa ⟨hw0, hwu.trans hu.2⟩ hu hwu.le), hw0, hwu.trans hu.2⟩
    have hfin : volume (F ⁻¹' Set.Ioi x ∩ Set.Ioo (0 : ℝ) 1) ≠ ⊤ :=
      ((measure_mono Set.inter_subset_right).trans_lt measure_Ioo_lt_top).ne
    exact (by rw [Real.volume_Ioo, sub_zero, ENNReal.toReal_ofReal hu.1.le] :
      u = (volume (Set.Ioo (0 : ℝ) u)).toReal).trans_le
      (ENNReal.toReal_mono hfin (measure_mono hsub))

variable [DecidableEq ι] [DecidableEq κ]

private noncomputable abbrev spEnv (B : ι → Finset κ) (hB : ∀ i, (B i).Nonempty) (μ : Measure ℝ) :
    ℝ → ℝ := meilijsonNadasEnvelope (Finset.univ.sigma B) (Fintype.piFinset B)
  (Fintype.piFinset_nonempty.mpr hB)
  (fun k ↦ Finset.univ.image fun i ↦ (⟨i, k i⟩ : Σ _ : ι, κ)) (fun _ ↦ μ)

private lemma partialSumMax_seriesParallel {B : ι → Finset κ} (hB : ∀ i, (B i).Nonempty)
    (v : (Σ _ : ι, κ) → ℝ) :
    partialSumMax (Fintype.piFinset B) (Fintype.piFinset_nonempty.mpr hB)
        (fun k ↦ Finset.univ.image fun i ↦ (⟨i, k i⟩ : Σ _ : ι, κ)) v =
      ∑ i : ι, (B i).sup' (hB i) fun j ↦ v ⟨i, j⟩ := by
  have hinj (k : ι → κ) : Function.Injective (fun i : ι ↦ (⟨i, k i⟩ : Σ _ : ι, κ)) :=
    fun _ _ h ↦ congrArg Sigma.fst h
  refine le_antisymm ((Finset.sup'_le_iff _ _).mpr fun k hk ↦ ?_) ?_
  · rw [Finset.sum_image (fun _ _ _ _ h ↦ hinj k h)]
    exact Finset.sum_le_sum fun i _ ↦
      Finset.le_sup' (fun j ↦ v ⟨i, j⟩) (Fintype.mem_piFinset.mp hk i)
  · choose k₀ hk₀_mem hk₀_eq using fun i ↦ Finset.exists_mem_eq_sup' (hB i) fun j ↦ v ⟨i, j⟩
    refine (Finset.le_sup' (fun k : ι → κ ↦
        ∑ e ∈ Finset.univ.image fun i ↦ (⟨i, k i⟩ : Σ _ : ι, κ), v e)
      (Fintype.mem_piFinset.mpr hk₀_mem)).trans_eq' ?_
    rw [Finset.sum_image (fun _ _ _ _ h ↦ hinj k₀ h)]
    exact Finset.sum_congr rfl fun i _ ↦ (hk₀_eq i).symm

private lemma callPriceMeasure_seriesParallel_le_envelope {B : ι → Finset κ}
    (hB : ∀ i, (B i).Nonempty) {μ : Measure ℝ} (hμ : HasFiniteFirstMoment μ) (t : ℝ) :
    callPriceMeasure (comonotoneSumMeasure Finset.univ fun i ↦ frechetMaxMeasure μ (B i).card) t ≤
      spEnv B hB μ t := by
  have := hμ.isProbabilityMeasure; have := isProbabilityMeasure_volume_Ioo
  have hQm (i : ι) : Measurable (fun u : ℝ ↦ survivalQuantile μ (u / ((B i).card : ℝ))) :=
    (measurable_survivalQuantile μ).comp (measurable_id.div_const _)
  have hν_eq : (comonotoneSumMeasure Finset.univ fun i ↦ frechetMaxMeasure μ (B i).card) =
      (volume.restrict (Set.Ioo (0 : ℝ) 1)).map (spF B μ) :=
    comonotoneSumMeasure_frechetMaxMeasure_eq fun i _ ↦ (hB i).card_pos
  refine le_ciInf fun v ↦ ?_
  let w : ι → ℝ := fun i ↦ (B i).sup' (hB i) fun j ↦ v ⟨i, j⟩
  rw [partialSumMax_seriesParallel hB v]
  have hcp (i : ι) := integrable_callPayoff_comp (hQm i) (integrable_of_map_id (hQm i)
    (hasFiniteFirstMoment_frechetMaxMeasure hμ (hB i).card_pos).integrable_id) (w i)
  have h1 : callPriceMeasure (comonotoneSumMeasure Finset.univ fun i ↦
      frechetMaxMeasure μ (B i).card) t ≤
      ∑ i : ι, callPriceMeasure (frechetMaxMeasure μ (B i).card) (w i) +
        callPayoff t (∑ i : ι, w i) := by
    rw [hν_eq, callPriceMeasure_map_eq (measurable_spF B μ), Finset.sum_congr rfl fun i _ ↦ by
        rw [frechetMaxMeasure_def, callPriceMeasure_map_eq (hQm i)],
      ← integral_finsetSum Finset.univ fun i _ ↦ hcp i,
      show callPayoff t (∑ i : ι, w i) = ∫ _ in Set.Ioo (0 : ℝ) 1, callPayoff t (∑ i : ι, w i) by
        rw [setIntegral_const, smul_eq_mul, Real.volume_real_Ioo_of_le zero_le_one, sub_zero,
          one_mul],
      ← integral_add (integrable_finsetSum Finset.univ fun i _ ↦ hcp i)
        (integrableOn_const (hs := measure_Ioo_lt_top.ne))]
    refine integral_mono
      (integrable_callPayoff_comp (measurable_spF B μ) (integrableOn_spF hB hμ) t)
      ((integrable_finsetSum Finset.univ fun i _ ↦ hcp i).add
        (integrableOn_const (hs := measure_Ioo_lt_top.ne))) fun u ↦ ?_
    rw [callPayoff_apply]; refine max_le ?_ (add_nonneg (Finset.sum_nonneg fun i _ ↦
      callPayoff_nonneg _ _) (callPayoff_nonneg t _))
    have hs : spF B μ u - ∑ i : ι, w i ≤ ∑ i : ι, callPayoff (w i)
        (survivalQuantile μ (u / ((B i).card : ℝ))) := by
      rw [spF, ← Finset.sum_sub_distrib]; exact Finset.sum_le_sum fun i _ ↦ sub_le_callPayoff _ _
    linarith [sub_le_callPayoff t (∑ i : ι, w i)]
  have h2 : ∑ i : ι, callPriceMeasure (frechetMaxMeasure μ (B i).card) (w i) ≤
      ∑ e ∈ Finset.univ.sigma B, callPriceMeasure μ (v e) := by
    rw [Finset.sum_sigma]; refine Finset.sum_le_sum fun i _ ↦
      (callPriceMeasure_frechetMaxMeasure_le_mul hμ (hB i).card_pos (w i)).trans ?_
    rw [← nsmul_eq_mul, ← Finset.sum_const]
    exact Finset.sum_le_sum fun j hj ↦
      antitone_callPriceMeasure hμ.integrable_id (Finset.le_sup' (fun j' ↦ v ⟨i, j'⟩) hj)
  linarith

private lemma envelope_seriesParallel_le_at_spF {B : ι → Finset κ} (hB : ∀ i, (B i).Nonempty)
    {μ : Measure ℝ} (hμ : HasFiniteFirstMoment μ) {u : ℝ} (hu : u ∈ Set.Ioo (0 : ℝ) 1) :
    spEnv B hB μ (spF B μ u) ≤ callPriceMeasure
      (comonotoneSumMeasure Finset.univ fun i ↦ frechetMaxMeasure μ (B i).card) (spF B μ u) := by
  have := hμ.isProbabilityMeasure
  have hν_eq : (comonotoneSumMeasure Finset.univ fun i ↦ frechetMaxMeasure μ (B i).card) =
      (volume.restrict (Set.Ioo (0 : ℝ) 1)).map (spF B μ) :=
    comonotoneSumMeasure_frechetMaxMeasure_eq fun i _ ↦ (hB i).card_pos
  have hν_ffm := hasFiniteFirstMoment_comonotoneSumMeasure (s := Finset.univ)
    fun i _ ↦ hasFiniteFirstMoment_frechetMaxMeasure hμ (hB i).card_pos
  refine (meilijsonNadasEnvelope_le _ _ _ _ _ _
    fun e ↦ survivalQuantile μ (u / ((B e.1).card : ℝ))).trans ?_
  rw [Finset.sum_sigma, partialSumMax_seriesParallel hB]
  simp only [Finset.sup'_const, Finset.sum_const, nsmul_eq_mul]
  rw [spF_sum_callPrice hB hμ hu, show (∑ x : ι, survivalQuantile μ (u / ((B x).card : ℝ))) =
    spF B μ u from rfl, callPayoff_self, add_zero,
    ← setIntegral_survivalQuantile_map_antitoneOn (measurable_spF B μ) (antitoneOn_spF hB μ)
      (integrableOn_spF hB hμ) hu.1 hu.2, ← hν_eq]
  linarith [setIntegral_survivalQuantile_Ioo_le hν_ffm.integrable_id hu.1 hu.2 (spF B μ u)]

/-- **Series-parallel tightness of `meilijsonNadasEnvelope`**: for any finite family of nonempty
blocks `B i` with common finite-first-moment marginal `μ`, the dual envelope equals the call price
of `comonotoneSumMeasure Finset.univ (frechetMaxMeasure μ (B ·).card)` at every strike `t : ℝ`. -/
theorem callPriceMeasure_comonotoneSumMeasure_frechetMaxMeasure_eq_meilijsonNadasEnvelope
    {B : ι → Finset κ} (hB : ∀ i, (B i).Nonempty) {μ : Measure ℝ}
    (hμ : HasFiniteFirstMoment μ) (t : ℝ) :
    callPriceMeasure (comonotoneSumMeasure Finset.univ fun i ↦ frechetMaxMeasure μ (B i).card) t =
      meilijsonNadasEnvelope (Finset.univ.sigma B) (Fintype.piFinset B)
        (Fintype.piFinset_nonempty.mpr hB)
        (fun k ↦ Finset.univ.image fun i ↦ (⟨i, k i⟩ : Σ _ : ι, κ)) (fun _ ↦ μ) t := by
  refine le_antisymm (callPriceMeasure_seriesParallel_le_envelope hB hμ t) ?_
  change spEnv B hB μ t ≤ _; have := hμ.isProbabilityMeasure
  set ν := comonotoneSumMeasure Finset.univ fun i ↦ frechetMaxMeasure μ (B i).card
  have hν_eq : ν = (volume.restrict (Set.Ioo (0 : ℝ) 1)).map (spF B μ) :=
    comonotoneSumMeasure_frechetMaxMeasure_eq fun i _ ↦ (hB i).card_pos
  have hν_int : Integrable id ν := (hasFiniteFirstMoment_comonotoneSumMeasure (s := Finset.univ)
    fun i _ ↦ hasFiniteFirstMoment_frechetMaxMeasure hμ (hB i).card_pos).integrable_id
  have hbds {u : ℝ} (hu : u ∈ Set.Ioo (0 : ℝ) 1) :=
    survivalFun_map_antitoneOn_bounds (measurable_spF B μ) (antitoneOn_spF hB μ) hu
  have hsub_le {u : ℝ} (hu : u ∈ Set.Ioo (0 : ℝ) 1) (hle : spF B μ u ≤ t) :
      callPriceMeasure ν (spF B μ u) - callPriceMeasure ν t ≤ u * (t - spF B μ u) := by
    rw [callPriceMeasure_sub_eq_setIntegral_Ioo hν_int hle]
    exact (setIntegral_mono_on ((integrableOn_survivalFun_Ioi hν_int _).mono_set
      fun _ (h : _ ∈ Set.Ioo _ _) ↦ h.1) (integrableOn_const (hs := measure_Ioo_lt_top.ne))
      measurableSet_Ioo fun x hx ↦ hν_eq.symm ▸ (hbds hu).1 x hx.1.le).trans_eq
      (by rw [setIntegral_const, smul_eq_mul, Real.volume_real_Ioo_of_le hle, mul_comm])
  have hle_sub {u : ℝ} (hu : u ∈ Set.Ioo (0 : ℝ) 1) (hlt : t < spF B μ u) :
      u * (spF B μ u - t) ≤ callPriceMeasure ν t - callPriceMeasure ν (spF B μ u) := by
    rw [callPriceMeasure_sub_eq_setIntegral_Ioo hν_int hlt.le]
    exact (by rw [setIntegral_const, smul_eq_mul, Real.volume_real_Ioo_of_le hlt.le, mul_comm] :
      u * (spF B μ u - t) = ∫ _ in Set.Ioo t (spF B μ u), u).trans_le
      (setIntegral_mono_on (integrableOn_const (hs := measure_Ioo_lt_top.ne))
        ((integrableOn_survivalFun_Ioi hν_int _).mono_set fun _ (h : _ ∈ Set.Ioo _ _) ↦ h.1)
        measurableSet_Ioo fun x hx ↦ hν_eq.symm ▸ (hbds hu).2 x hx.2)
  have hF_gt {u : ℝ} (hu : u ∈ Set.Ioo (0 : ℝ) 1) (hup : u < survivalFun ν t) : t < spF B μ u :=
    lt_of_not_ge fun hle ↦ hup.not_ge (hν_eq.symm ▸ (hbds hu).1 t hle)
  have hF_le {u : ℝ} (hu : u ∈ Set.Ioo (0 : ℝ) 1) (hpu : survivalFun ν t < u) : spF B μ u ≤ t :=
    le_of_not_gt fun hlt ↦ hpu.not_ge (hν_eq.symm ▸ (hbds hu).2 t hlt)
  have hhalf_mem : (1 / 2 : ℝ) ∈ Set.Ioo (0 : ℝ) 1 := ⟨by norm_num, by norm_num⟩
  have hmin_mul {c M δ : ℝ} (hM : 0 ≤ M) (hδ : 0 < δ) : min c (δ / (M + 1)) * M ≤ δ :=
    (mul_le_mul_of_nonneg_right (min_le_right _ _) hM).trans <|
      (div_mul_eq_mul_div _ _ _).trans_le ((div_le_iff₀ (by linarith)).mpr (by nlinarith))
  refine le_of_forall_pos_le_add fun δ hδ ↦ ?_
  rcases (survivalFun_nonneg ν t).eq_or_lt with hp0 | hp0
  · have hhalf : spF B μ (1 / 2) ≤ t := hF_le hhalf_mem (by linarith)
    let u := min (1 / 4 : ℝ) (δ / (t - spF B μ (1 / 2) + 1))
    have hu_le : u ≤ 1 / 4 := min_le_left _ _
    have hu : u ∈ Set.Ioo (0 : ℝ) 1 :=
      ⟨lt_min (by norm_num) (div_pos hδ (by linarith)), by linarith⟩
    have hFu : spF B μ u ≤ t := hF_le hu (by linarith [hu.1])
    have h1 : spEnv B hB μ t ≤ spEnv B hB μ (spF B μ u) :=
      antitone_meilijsonNadasEnvelope _ _ _ _ _ hFu
    have h2 : spEnv B hB μ (spF B μ u) ≤ callPriceMeasure ν (spF B μ u) :=
      envelope_seriesParallel_le_at_spF hB hμ hu
    have h3 := hsub_le hu hFu
    have h4 := antitoneOn_spF hB μ hu hhalf_mem (by linarith)
    have h5 : u * (t - spF B μ (1 / 2)) ≤ δ := hmin_mul (by linarith) hδ
    nlinarith [hu.1]
  · rcases (survivalFun_le_one ν t).eq_or_lt with hp1 | hp1
    · have hhalf : t < spF B μ (1 / 2) := hF_gt hhalf_mem (by linarith)
      let ε := min (1 / 4 : ℝ) (δ / (spF B μ (1 / 2) - t + 1))
      have hε : 0 < ε := lt_min (by norm_num) (div_pos hδ (by linarith))
      have hε_le : ε ≤ 1 / 4 := min_le_left _ _
      have hu : 1 - ε ∈ Set.Ioo (0 : ℝ) 1 := ⟨by linarith, by linarith⟩
      have hFu : t < spF B μ (1 - ε) := hF_gt hu (by linarith [hu.2])
      have h1 : spEnv B hB μ t - spEnv B hB μ (spF B μ (1 - ε)) ≤ spF B μ (1 - ε) - t :=
        meilijsonNadasEnvelope_sub_le _ _ _ _ _ hFu.le
      have h2 : spEnv B hB μ (spF B μ (1 - ε)) ≤ callPriceMeasure ν (spF B μ (1 - ε)) :=
        envelope_seriesParallel_le_at_spF hB hμ hu
      have h3 := hle_sub hu hFu
      have h4 := antitoneOn_spF hB μ hhalf_mem hu (by linarith)
      have h5 : ε * (spF B μ (1 / 2) - t) ≤ δ := hmin_mul (by linarith) hδ
      nlinarith
    · set p := survivalFun ν t
      have hp2 : p / 2 ∈ Set.Ioo (0 : ℝ) 1 := ⟨by linarith, by linarith⟩
      have hp12 : (p + 1) / 2 ∈ Set.Ioo (0 : ℝ) 1 := ⟨by linarith, by linarith⟩
      let M : ℝ := spF B μ (p / 2) - spF B μ ((p + 1) / 2)
      have hM : 0 ≤ M := sub_nonneg.mpr (antitoneOn_spF hB μ hp2 hp12 (by linarith))
      let ε := min (min (p / 4) ((1 - p) / 4)) (δ / (2 * M + 1))
      have hε : 0 < ε := lt_min (lt_min (by linarith) (by linarith)) (div_pos hδ (by linarith))
      have hεp : ε ≤ p / 4 := (min_le_left _ _).trans (min_le_left _ _)
      have hε1 : ε ≤ (1 - p) / 4 := (min_le_left _ _).trans (min_le_right _ _)
      have hu₁ : p - ε ∈ Set.Ioo (0 : ℝ) 1 := ⟨by linarith, by linarith⟩
      have hu₂ : p + ε ∈ Set.Ioo (0 : ℝ) 1 := ⟨by linarith, by linarith⟩
      have hFu₁ : t < spF B μ (p - ε) := hF_gt hu₁ (by linarith)
      have hFu₂ : spF B μ (p + ε) ≤ t := hF_le hu₂ (by linarith)
      have hd : 0 < spF B μ (p - ε) - spF B μ (p + ε) := by linarith
      let θ : ℝ := (t - spF B μ (p + ε)) / (spF B μ (p - ε) - spF B μ (p + ε))
      have hθ0 : 0 ≤ θ := div_nonneg (by linarith) hd.le
      have hθ1 : θ ≤ 1 := (div_le_one hd).mpr (by linarith)
      have ht_comb : (1 - θ) * spF B μ (p + ε) + θ * spF B μ (p - ε) = t := by
        dsimp only [θ]; field_simp [hd.ne']; ring
      have hco : ConvexOn ℝ Set.univ (spEnv B hB μ) :=
        convexOn_meilijsonNadasEnvelope _ _ _ fun _ _ ↦ hμ
      have hconv := hco.2 (mem_univ (spF B μ (p + ε))) (mem_univ (spF B μ (p - ε)))
        (sub_nonneg.mpr hθ1) hθ0 (sub_add_cancel 1 θ)
      simp only [smul_eq_mul, ht_comb] at hconv
      have h1 := envelope_seriesParallel_le_at_spF hB hμ hu₂
      have h2 := envelope_seriesParallel_le_at_spF hB hμ hu₁
      have h3 := hsub_le hu₂ hFu₂; have h4 := hle_sub hu₁ hFu₁
      have hbd1 := antitoneOn_spF hB μ hp2 hu₁ (by linarith)
      have hbd2 := antitoneOn_spF hB μ hu₂ hp12 (by linarith)
      have h2εM : ε * (2 * M) ≤ δ := hmin_mul (by linarith) hδ
      have hgap : (1 - θ) * (t - spF B μ (p + ε)) = θ * (spF B μ (p - ε) - t) := by linarith
      have hgapM : (1 - θ) * (t - spF B μ (p + ε)) ≤ M := by
        have := mul_le_mul_of_nonneg_left (show t - spF B μ (p + ε) ≤ M by dsimp [M]; linarith)
          (sub_nonneg.mpr hθ1)
        nlinarith
      nlinarith

end SeriesParallel

end MeilijsonNadas

end ProbabilityTheory
