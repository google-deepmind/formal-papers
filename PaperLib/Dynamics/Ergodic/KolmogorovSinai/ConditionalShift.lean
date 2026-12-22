module

public import PaperLib.InformationTheory.Entropy.Shannon
public import Mathlib.Probability.Kernel.Disintegration.StandardBorel
public import TauCeti.Probability.Process.PathLaw.Basic
public import TauCeti.Probability.Process.PathLaw.Shift

/-!
# Conditional Laws and Conditional Entropy on Countable-Alphabet Shifts

Conditional single-coordinate distributions `Q_n(· | y_0, …, y_{n-1})`, conditional Shannon
entropy `H_ν(y_n | y_0, …, y_{n-1})`, discrete data-processing for countable Shannon entropy, the
unconditional `ℝ≥0∞` conditional–KL identity, and monotonicity of conditional entropy along
stationary coordinate processes.

## Main declarations

- `MeasureTheory.shannonEntropy_map_le`: discrete data-processing inequality `H(f_# μ) ≤ H(μ)`
  on countable alphabets.
- `MeasureTheory.prefixNextMap`, `MeasureTheory.condCoordLaw`, `MeasureTheory.condShiftEntropy`:
  the conditional distribution kernel `Q_n(· | y_0, …, y_{n-1})` of coordinate `y_n` given the
  length-`n` prefix, together with its conditional Shannon entropy `H_ν(y_n | y_0, …, y_{n-1})`.
- `MeasureTheory.condCoordLaw_apply_of_ne_zero`,
  `MeasureTheory.measure_prefixProj_inter_eq_mul_condCoordLaw`,
  `MeasureTheory.condShiftEntropy_zero`: basic disintegration evaluations.
- `MeasureTheory.lintegral_klDiv_condCoordLaw_add_condShiftEntropy_eval`,
  `MeasureTheory.lintegral_klDiv_condCoordLaw_add_condShiftEntropy`: unconditional `ℝ≥0∞` identity
  `H_ν(y_n | y_0, …, y_{n-1}) + ∫⁻ a, D(Q_n(· | a) ‖ p) d(prefixProj_# ν) = H_×(q, p)`.
- `MeasureTheory.condShiftEntropy_le_shannonEntropy`,
  `MeasureTheory.condShiftEntropy_antitone`: conditioning upper bound and monotonicity in `n`.

## References

* Farhod Haydarov, Shirali Kadyrov, Mirmukhsin Makhmudov, Khudoyor Mamayusupov, *Effective
  Intrinsic Ergodicity for renewal-type potentials on S-gap shifts*, arXiv:2606.17031 (2026)
  (source licensed under CC BY 4.0).
-/

@[expose] public section

open Filter Finset Function InformationTheory ProbabilityTheory TauCeti.Probability
open scoped ENNReal MeasureTheory NNReal Topology

namespace MeasureTheory

section Maps

/-- Pair projection reading the length-`n` prefix together with the `n`-th coordinate. -/
def prefixNextMap (A : Type*) (n : ℕ) (y : ℕ → A) : (Fin n → A) × A :=
  (prefixProj A n y, y n)

/-- Pointwise evaluation of `prefixNextMap`. -/
@[simp, grind =]
theorem prefixNextMap_apply (A : Type*) (n : ℕ) (y : ℕ → A) :
    prefixNextMap A n y = (prefixProj A n y, y n) := rfl

/-- `prefixNextMap A n` is measurable. -/
theorem measurable_prefixNextMap (A : Type*) [MeasurableSpace A] (n : ℕ) :
    Measurable (prefixNextMap A n) :=
  (measurable_prefixProj n).prodMk (measurable_pi_apply n)

private lemma fst_map_prefixNextMap {A : Type*} [MeasurableSpace A]
    (ν : Measure (ℕ → A)) (n : ℕ) :
    (ν.map (prefixNextMap A n)).fst = ν.map (prefixProj A n) := by
  rw [Measure.fst, Measure.map_map measurable_fst (measurable_prefixNextMap A n)]
  rfl

end Maps

section CountableUtilities

private lemma tsum_measure_singleton_eq_univ {α : Type*} [MeasurableSpace α]
    [DiscreteMeasurableSpace α] [Countable α] (μ : Measure α) :
    ∑' x : α, μ {x} = μ Set.univ := by
  have h := lintegral_countable' (μ := μ) (fun _ ↦ (1 : ℝ≥0∞))
  simpa using h.symm

private lemma measure_eq_tsum_subtype {α : Type*} [MeasurableSpace α]
    [DiscreteMeasurableSpace α] [Countable α] (μ : Measure α) (s : Set α) :
    μ s = ∑' x : s, μ {(x : α)} := by
  have h := lintegral_countable (μ := μ) (fun _ ↦ (1 : ℝ≥0∞)) s.to_countable
  simpa using h

private lemma hasSum_measureReal_singleton {α : Type*} [MeasurableSpace α]
    [DiscreteMeasurableSpace α] [Countable α] (μ : Measure α) [IsFiniteMeasure μ] :
    HasSum (fun x : α ↦ μ.real {x}) (μ.real Set.univ) := by
  let f : α → ℝ≥0 := fun x ↦ (μ {x}).toNNReal
  have hts : ∑' x : α, (f x : ℝ≥0∞) = μ Set.univ := by
    simp_rw [f, ENNReal.coe_toNNReal (measure_ne_top μ _)]
    exact tsum_measure_singleton_eq_univ μ
  have hne : ∑' x : α, (f x : ℝ≥0∞) ≠ ∞ := hts ▸ measure_ne_top μ Set.univ
  have hf_sum : Summable f := ENNReal.tsum_coe_ne_top_iff_summable.mp hne
  have hcoe : ((∑' x : α, f x : ℝ≥0) : ℝ≥0∞) = μ Set.univ := by
    rw [ENNReal.coe_tsum hf_sum, hts]
  have hr : ((∑' x : α, f x : ℝ≥0) : ℝ) = μ.real Set.univ := by
    rw [← ENNReal.coe_toReal, hcoe]; rfl
  rw [← hr]
  exact NNReal.hasSum_coe.mpr hf_sum.hasSum

private lemma negMulLog_tsum_le {ι : Type*} (u : ι → ℝ) (hu0 : ∀ i, 0 ≤ u i)
    (hu_sum : Summable u) (hu1 : ∑' i, u i ≤ 1) :
    ENNReal.ofReal (Real.negMulLog (∑' i, u i)) ≤
      ∑' i, ENNReal.ofReal (Real.negMulLog (u i)) := by
  set S : ℝ := ∑' i, u i
  have hS0 : 0 ≤ S := tsum_nonneg hu0
  rcases eq_or_lt_of_le hS0 with hS_eq | hS_pos
  · simp [← hS_eq]
  · have hlogS : 0 ≤ -Real.log S := neg_nonneg.mpr (Real.log_nonpos hS0 hu1)
    have hpt (i : ι) : ENNReal.ofReal (u i * (-Real.log S)) ≤
        ENNReal.ofReal (Real.negMulLog (u i)) := by
      refine ENNReal.ofReal_le_ofReal ?_
      rcases eq_or_lt_of_le (hu0 i) with hi0 | hi_pos
      · simp [← hi0]
      · have hi_le_S : u i ≤ S := Summable.le_tsum hu_sum i (fun j _ ↦ hu0 j)
        have hlog : Real.log (u i) ≤ Real.log S := Real.log_le_log hi_pos hi_le_S
        rw [Real.negMulLog]
        nlinarith [hi_pos]
    calc ENNReal.ofReal (Real.negMulLog S)
        = ENNReal.ofReal S * ENNReal.ofReal (-Real.log S) := by
            rw [Real.negMulLog, show -S * Real.log S = S * (-Real.log S) by ring,
              ENNReal.ofReal_mul hS0]
      _ = (∑' i, ENNReal.ofReal (u i)) * ENNReal.ofReal (-Real.log S) := by
            rw [ENNReal.ofReal_tsum_of_nonneg hu0 hu_sum]
      _ = ∑' i, ENNReal.ofReal (u i * (-Real.log S)) := by
            rw [← ENNReal.tsum_mul_right]
            exact tsum_congr fun i ↦ (ENNReal.ofReal_mul (hu0 i)).symm
      _ ≤ ∑' i, ENNReal.ofReal (Real.negMulLog (u i)) := tsum_le_tsum hpt

/-- Discrete data-processing inequality on countable alphabets: pushing a probability measure `μ`
forward along any map `f` does not increase discrete Shannon entropy. -/
theorem shannonEntropy_map_le {α β : Type*} [MeasurableSpace α] [DiscreteMeasurableSpace α]
    [Countable α] [MeasurableSpace β] [DiscreteMeasurableSpace β] [Countable β]
    (μ : Measure α) [IsProbabilityMeasure μ] (f : α → β) :
    shannonEntropy (μ.map f) ≤ shannonEntropy μ := by
  rw [shannonEntropy_def, shannonEntropy_def]
  have hfib (b : β) : ENNReal.ofReal (Real.negMulLog ((μ.map f).real {b})) ≤
      ∑' a : (f ⁻¹' {b} : Set α), ENNReal.ofReal (Real.negMulLog (μ.real {(a : α)})) := by
    have hpre : (μ.map f) {b} = μ (f ⁻¹' {b}) :=
      Measure.map_apply Measurable.of_discrete (measurableSet_singleton b)
    let u : (f ⁻¹' {b} : Set α) → ℝ := fun a ↦ μ.real {(a : α)}
    have hu0 : ∀ a, 0 ≤ u a := fun _ ↦ measureReal_nonneg
    have hu_full : Summable (fun a : α ↦ μ.real {a}) := (hasSum_measureReal_singleton μ).summable
    have hu_sum : Summable u := hu_full.comp_injective Subtype.coe_injective
    have hts : ∑' a : (f ⁻¹' {b} : Set α), u a = (μ.map f).real {b} := by
      have heq : ENNReal.ofReal (∑' a, u a) = ENNReal.ofReal ((μ.map f).real {b}) := by
        rw [ENNReal.ofReal_tsum_of_nonneg hu0 hu_sum]
        simp_rw [u, ofReal_measureReal (measure_ne_top μ _)]
        rw [← measure_eq_tsum_subtype μ (f ⁻¹' {b}), ← hpre,
          ofReal_measureReal (measure_ne_top (μ.map f) _)]
      exact (ENNReal.ofReal_eq_ofReal_iff (tsum_nonneg hu0) measureReal_nonneg).mp heq
    have hu1 : ∑' a, u a ≤ 1 := by
      rw [hts]
      exact (measureReal_mono (μ := μ.map f) (Set.subset_univ {b})).trans_eq probReal_univ
    calc ENNReal.ofReal (Real.negMulLog ((μ.map f).real {b}))
        = ENNReal.ofReal (Real.negMulLog (∑' a, u a)) := by rw [hts]
      _ ≤ ∑' a, ENNReal.ofReal (Real.negMulLog (u a)) := negMulLog_tsum_le u hu0 hu_sum hu1
  have hpart : (∑' b : β, ∑' a : (f ⁻¹' {b} : Set α),
        ENNReal.ofReal (Real.negMulLog (μ.real {(a : α)}))) =
      ∑' a : α, ENNReal.ofReal (Real.negMulLog (μ.real {a})) := by
    have hdisj : Set.PairwiseDisjoint (Set.univ : Set β) (fun b ↦ f ⁻¹' {b}) :=
      fun _ _ _ _ hne ↦ (Set.disjoint_singleton.mpr hne).preimage f
    have hunion : (⋃ b : β, f ⁻¹' {b}) = Set.univ := by ext a; simp
    have hbi := _root_.tsum_iUnion
      (f := fun a : α ↦ ENNReal.ofReal (Real.negMulLog (μ.real {a}))) hdisj
    rw [hunion] at hbi
    rw [← hbi]
    exact (Equiv.Set.univ α).tsum_eq
      (fun a ↦ ENNReal.ofReal (Real.negMulLog (μ.real {a})))
  exact (tsum_le_tsum hfib).trans_eq hpart

private lemma jensen_negMulLog_ennreal {ι : Type*} (w : ι → ℝ≥0)
    (hw : ∑' i, (w i : ℝ≥0∞) = 1) (u : ι → ℝ) (hu0 : ∀ i, 0 ≤ u i) (hu1 : ∀ i, u i ≤ 1) :
    ∑' i, (w i : ℝ≥0∞) * ENNReal.ofReal (Real.negMulLog (u i)) ≤
      ENNReal.ofReal (Real.negMulLog (∑' i, (w i : ℝ) * u i)) := by
  have hw_sum : Summable w := ENNReal.tsum_coe_ne_top_iff_summable.mp (hw ▸ ENNReal.one_ne_top)
  have hw_real_sum : Summable (fun i ↦ (w i : ℝ)) := NNReal.summable_coe.mpr hw_sum
  have hwu_sum : Summable (fun i ↦ (w i : ℝ) * u i) :=
    Summable.of_nonneg_of_le (fun i ↦ mul_nonneg (w i).coe_nonneg (hu0 i))
      (fun i ↦ mul_le_of_le_one_right (w i).coe_nonneg (hu1 i)) hw_real_sum
  have hw_real_one : ∑' i, (w i : ℝ) = 1 := by
    have hcoe : ENNReal.ofReal (∑' i, (w i : ℝ)) = 1 := by
      rw [ENNReal.ofReal_tsum_of_nonneg (fun i ↦ (w i).coe_nonneg) hw_real_sum]
      simpa [ENNReal.ofReal_coe_nnreal] using hw
    exact ENNReal.ofReal_eq_one.mp hcoe
  set U : ℝ := ∑' i, (w i : ℝ) * u i
  have hU0 : 0 ≤ U := tsum_nonneg fun i ↦ mul_nonneg (w i).coe_nonneg (hu0 i)
  have hU1 : U ≤ 1 := by
    calc U ≤ ∑' i, (w i : ℝ) := hwu_sum.tsum_le_tsum
          (fun i ↦ mul_le_of_le_one_right (w i).coe_nonneg (hu1 i)) hw_real_sum
      _ = 1 := hw_real_one
  rcases eq_or_lt_of_le hU0 with hU_eq | hU_pos
  · have hzero (i : ι) : (w i : ℝ) * u i = 0 :=
      le_antisymm
        ((hwu_sum.le_tsum i (fun j _ ↦ mul_nonneg (w j).coe_nonneg (hu0 j))).trans_eq
          hU_eq.symm)
        (mul_nonneg (w i).coe_nonneg (hu0 i))
    have hlhs : ∑' i, (w i : ℝ≥0∞) * ENNReal.ofReal (Real.negMulLog (u i)) = 0 := by
      refine tsum_eq_zero_iff.mpr fun i ↦ ?_
      rcases mul_eq_zero.mp (hzero i) with hwi | hui
      · have hwi0 : w i = 0 := by exact_mod_cast hwi
        simp [hwi0]
      · simp [hui]
    simp [hlhs, ← hU_eq]
  · have hlogU : 0 ≤ -Real.log U := neg_nonneg.mpr (Real.log_nonpos hU0 hU1)
    have htan (t : ℝ) (ht0 : 0 ≤ t) :
        Real.negMulLog t + t ≤ t * (-Real.log U) + U := by
      have hkl := mul_nonneg hU_pos.le (klFun_nonneg (div_nonneg ht0 hU_pos.le))
      rw [klFun_apply] at hkl
      have hkl' : t * Real.log (t / U) + U - t ≥ 0 := by
        have hid : U * (t / U * Real.log (t / U) + 1 - t / U) = t * Real.log (t / U) + U - t := by
          field_simp [hU_pos.ne']
        linarith
      rcases eq_or_lt_of_le ht0 with rfl | ht_pos
      · simp [hU_pos.le]
      · rw [Real.log_div ht_pos.ne' hU_pos.ne'] at hkl'
        rw [Real.negMulLog]
        linarith
    have hpt (i : ι) :
        (w i : ℝ≥0∞) * ENNReal.ofReal (Real.negMulLog (u i)) +
          (w i : ℝ≥0∞) * ENNReal.ofReal (u i) ≤
        (w i : ℝ≥0∞) * ENNReal.ofReal (u i * (-Real.log U)) +
          (w i : ℝ≥0∞) * ENNReal.ofReal U := by
      rw [← mul_add, ← mul_add,
        ← ENNReal.ofReal_add (Real.negMulLog_nonneg (hu0 i) (hu1 i)) (hu0 i),
        ← ENNReal.ofReal_add (mul_nonneg (hu0 i) hlogU) hU0]
      exact mul_le_mul_right (ENNReal.ofReal_le_ofReal (htan (u i) (hu0 i))) _
    have hsum := tsum_le_tsum hpt
    rw [tsum_add, tsum_add] at hsum
    have hU_enn : ∑' i, (w i : ℝ≥0∞) * ENNReal.ofReal (u i) = ENNReal.ofReal U := by
      calc ∑' i, (w i : ℝ≥0∞) * ENNReal.ofReal (u i)
          = ∑' i, ENNReal.ofReal ((w i : ℝ) * u i) := tsum_congr fun i ↦ by
              rw [← ENNReal.ofReal_coe_nnreal, ENNReal.ofReal_mul (w i).coe_nonneg]
        _ = ENNReal.ofReal U :=
              (ENNReal.ofReal_tsum_of_nonneg (fun i ↦ mul_nonneg (w i).coe_nonneg (hu0 i))
                hwu_sum).symm
    have hmul_log : ∑' i, (w i : ℝ≥0∞) * ENNReal.ofReal (u i * (-Real.log U)) =
        ENNReal.ofReal U * ENNReal.ofReal (-Real.log U) := by
      calc ∑' i, (w i : ℝ≥0∞) * ENNReal.ofReal (u i * (-Real.log U))
          = ∑' i, ((w i : ℝ≥0∞) * ENNReal.ofReal (u i)) * ENNReal.ofReal (-Real.log U) :=
              tsum_congr fun i ↦ by rw [ENNReal.ofReal_mul (hu0 i), mul_assoc]
        _ = (∑' i, (w i : ℝ≥0∞) * ENNReal.ofReal (u i)) * ENNReal.ofReal (-Real.log U) :=
              ENNReal.tsum_mul_right
        _ = ENNReal.ofReal U * ENNReal.ofReal (-Real.log U) := by rw [hU_enn]
    have hconst_U : ∑' i, (w i : ℝ≥0∞) * ENNReal.ofReal U = ENNReal.ofReal U := by
      rw [ENNReal.tsum_mul_right, hw, one_mul]
    rw [hU_enn, hmul_log, hconst_U, ← ENNReal.ofReal_mul hU0,
      show U * (-Real.log U) = Real.negMulLog U by rw [Real.negMulLog]; ring] at hsum
    exact (ENNReal.add_le_add_iff_right ENNReal.ofReal_ne_top).mp hsum

end CountableUtilities

section CondLawAndEntropy

variable {A : Type*} [MeasurableSpace A] [DiscreteMeasurableSpace A] [Countable A] [Nonempty A]

/-- Conditional distribution kernel `Q_n(· | a)` of the `n`-th coordinate given the length-`n`
prefix `a : Fin n → A`. -/
noncomputable def condCoordLaw (ν : Measure (ℕ → A)) [IsProbabilityMeasure ν] (n : ℕ) :
    Kernel (Fin n → A) A :=
  (ν.map (prefixNextMap A n)).condKernel

/-- Definitional unfolding of `condCoordLaw`. -/
lemma condCoordLaw_def (ν : Measure (ℕ → A)) [IsProbabilityMeasure ν] (n : ℕ) :
    condCoordLaw ν n = (ν.map (prefixNextMap A n)).condKernel := rfl

/-- `condCoordLaw ν n` is a Markov kernel. -/
instance isMarkovKernel_condCoordLaw (ν : Measure (ℕ → A)) [IsProbabilityMeasure ν] (n : ℕ) :
    IsMarkovKernel (condCoordLaw ν n) := by
  rw [condCoordLaw_def]
  infer_instance

/-- Evaluation of `condCoordLaw ν n a` at any prefix `a` of positive cylinder probability. -/
theorem condCoordLaw_apply_of_ne_zero {ν : Measure (ℕ → A)} [IsProbabilityMeasure ν]
    {n : ℕ} {a : Fin n → A} (ha : ν.map (prefixProj A n) {a} ≠ 0) (s : Set A) :
    condCoordLaw ν n a s =
      (ν.map (prefixProj A n) {a})⁻¹ *
        ν (prefixProj A n ⁻¹' {a} ∩ (fun y : ℕ → A ↦ y n) ⁻¹' s) := by
  rw [condCoordLaw_def]
  have ha' : (ν.map (prefixNextMap A n)).fst {a} ≠ 0 := by rwa [fst_map_prefixNextMap]
  rw [Measure.condKernel_apply_of_ne_zero ha' s, fst_map_prefixNextMap,
    Measure.map_apply (measurable_prefixNextMap A n)
      ((measurableSet_singleton a).prod MeasurableSet.of_discrete)]
  congr 2

/-- Disintegration product formula on cylinder prefixes:
`ν(prefix = a ∧ y_n ∈ s) = ν(prefix = a) * Q_n(s | a)` for all `a : Fin n → A` and `s : Set A`. -/
theorem measure_prefixProj_inter_eq_mul_condCoordLaw {ν : Measure (ℕ → A)}
    [IsProbabilityMeasure ν] (n : ℕ) (a : Fin n → A) (s : Set A) :
    ν (prefixProj A n ⁻¹' {a} ∩ (fun y : ℕ → A ↦ y n) ⁻¹' s) =
      ν.map (prefixProj A n) {a} * condCoordLaw ν n a s := by
  by_cases ha : ν.map (prefixProj A n) {a} = 0
  · have hle : ν (prefixProj A n ⁻¹' {a} ∩ (fun y : ℕ → A ↦ y n) ⁻¹' s) ≤
        ν.map (prefixProj A n) {a} := by
      rw [Measure.map_apply (measurable_prefixProj n) (measurableSet_singleton a)]
      exact measure_mono Set.inter_subset_left
    have h0 : ν (prefixProj A n ⁻¹' {a} ∩ (fun y : ℕ → A ↦ y n) ⁻¹' s) = 0 :=
      le_antisymm (hle.trans_eq ha) bot_le
    rw [h0, ha, zero_mul]
  · rw [condCoordLaw_apply_of_ne_zero ha s, ← mul_assoc,
      ENNReal.mul_inv_cancel ha (measure_ne_top _ _), one_mul]

/-- Conditional Shannon entropy `H_ν(y_n | y_0, …, y_{n-1}) = ∫⁻ a, H(Q_n(· | a)) d(prefixProj_# ν)`
in `[0, ∞]`. -/
noncomputable def condShiftEntropy (ν : Measure (ℕ → A)) [IsProbabilityMeasure ν] (n : ℕ) :
    ℝ≥0∞ :=
  ∫⁻ a : Fin n → A, shannonEntropy (condCoordLaw ν n a) ∂(ν.map (prefixProj A n))

/-- Definitional unfolding of `condShiftEntropy`. -/
lemma condShiftEntropy_def (ν : Measure (ℕ → A)) [IsProbabilityMeasure ν] (n : ℕ) :
    condShiftEntropy ν n =
      ∫⁻ a : Fin n → A, shannonEntropy (condCoordLaw ν n a) ∂(ν.map (prefixProj A n)) := rfl

private lemma measurable_shannonEntropy_condCoordLaw (ν : Measure (ℕ → A))
    [IsProbabilityMeasure ν] (n : ℕ) :
    Measurable fun a : Fin n → A ↦ shannonEntropy (condCoordLaw ν n a) := by
  simp_rw [shannonEntropy_def]
  refine Measurable.tsum fun b ↦ ?_
  have hcoe : Measurable fun a : Fin n → A ↦ condCoordLaw ν n a {b} :=
    Kernel.measurable_coe _ (measurableSet_singleton b)
  exact (Real.continuous_negMulLog.measurable.comp hcoe.ennreal_toReal).ennreal_ofReal

/-- At `n = 0`, `condShiftEntropy ν 0` equals the one-coordinate Shannon entropy
`shannonEntropy (ν.map (· 0))`. -/
@[simp]
theorem condShiftEntropy_zero (ν : Measure (ℕ → A)) [IsProbabilityMeasure ν] :
    condShiftEntropy ν 0 = shannonEntropy (ν.map (· 0)) := by
  rw [condShiftEntropy_def, lintegral_countable']
  have huniq : Unique (Fin 0 → A) := Pi.uniqueOfIsEmpty fun _ ↦ A
  let a₀ : Fin 0 → A := default
  rw [tsum_eq_single a₀ fun x hx ↦ absurd (Subsingleton.elim x a₀) hx]
  have hpre : prefixProj A 0 ⁻¹' {a₀} = Set.univ := by
    ext y; simp [Subsingleton.elim (prefixProj A 0 y) a₀]
  have ha1 : ν.map (prefixProj A 0) {a₀} = 1 := by
    rw [Measure.map_apply (measurable_prefixProj 0) (measurableSet_singleton a₀), hpre,
      measure_univ]
  have hker : condCoordLaw ν 0 a₀ = ν.map (· 0) := by
    ext s hs
    rw [condCoordLaw_apply_of_ne_zero (by simp [ha1]) s, ha1, inv_one, one_mul, hpre,
      Set.univ_inter, Measure.map_apply (measurable_pi_apply 0) hs]
  rw [ha1, mul_one, hker]

omit [Nonempty A] in
private lemma pmfCrossEntropy_toPMF_eq_lintegral (q p : Measure A)
    [IsProbabilityMeasure q] [IsProbabilityMeasure p] :
    pmfCrossEntropy q.toPMF p.toPMF =
      ∫⁻ b : A, (-ENNReal.log (p {b})).toENNReal ∂q := by
  rw [pmfCrossEntropy_def, lintegral_countable']
  refine tsum_congr fun b ↦ ?_
  rw [Measure.toPMF_apply, Measure.toPMF_apply, mul_comm]

/-- Unconditional `ℝ≥0∞` conditional-KL decomposition for any probability measure `ν` on `ℕ → A`:
`H_ν(y_n | y_0, …, y_{n-1}) + ∫⁻ a, D(Q_n(· | a) ‖ p) d(prefixProj_# ν) = H_×(ν_n, p)`. -/
theorem lintegral_klDiv_condCoordLaw_add_condShiftEntropy_eval
    (ν : Measure (ℕ → A)) [IsProbabilityMeasure ν] (n : ℕ)
    (p : Measure A) [IsProbabilityMeasure p] :
    condShiftEntropy ν n +
        ∫⁻ a : Fin n → A, klDiv (condCoordLaw ν n a) p ∂(ν.map (prefixProj A n)) =
      pmfCrossEntropy (ν.map fun y : ℕ → A ↦ y n).toPMF p.toPMF := by
  rw [condShiftEntropy_def, ← lintegral_add_left (measurable_shannonEntropy_condCoordLaw ν n)]
  have hpt (a : Fin n → A) :
      shannonEntropy (condCoordLaw ν n a) + klDiv (condCoordLaw ν n a) p =
        ∫⁻ b : A, (-ENNReal.log (p {b})).toENNReal ∂(condCoordLaw ν n a) := by
    have hq_to : (condCoordLaw ν n a).toPMF.toMeasure = condCoordLaw ν n a :=
      Measure.toPMF_toMeasure _
    have hp_to : p.toPMF.toMeasure = p := Measure.toPMF_toMeasure p
    have hce := pmfCrossEntropy_eq_pmfShannonEntropy_add_klDiv (condCoordLaw ν n a).toPMF p.toPMF
    rw [← shannonEntropy_toMeasure, hq_to, hp_to, pmfCrossEntropy_toPMF_eq_lintegral] at hce
    exact hce.symm
  simp_rw [hpt]
  let g : A → ℝ≥0∞ := fun b ↦ (-ENNReal.log (p {b})).toENNReal
  have hg : Measurable g := Measurable.of_discrete
  have hcomp := Measure.lintegral_compProd (μ := ν.map (prefixProj A n)) (κ := condCoordLaw ν n)
    (f := fun z : (Fin n → A) × A ↦ (g ∘ Prod.snd) z) (hg.comp measurable_snd)
  have hdis : (ν.map (prefixProj A n)) ⊗ₘ condCoordLaw ν n = ν.map (prefixNextMap A n) := by
    rw [← fst_map_prefixNextMap ν n, condCoordLaw_def]
    exact (ν.map (prefixNextMap A n)).disintegrate (ν.map (prefixNextMap A n)).condKernel
  calc ∫⁻ a : Fin n → A, ∫⁻ b : A, g b ∂(condCoordLaw ν n a) ∂(ν.map (prefixProj A n))
      = ∫⁻ x : (Fin n → A) × A,
          (g ∘ Prod.snd) x ∂((ν.map (prefixProj A n)) ⊗ₘ condCoordLaw ν n) := hcomp.symm
    _ = ∫⁻ x : (Fin n → A) × A, (g ∘ Prod.snd) x ∂(ν.map (prefixNextMap A n)) := by rw [hdis]
    _ = ∫⁻ y : ℕ → A, g (y n) ∂ν := by
          rw [lintegral_map (hg.comp measurable_snd) (measurable_prefixNextMap A n)]
          rfl
    _ = pmfCrossEntropy (ν.map fun y : ℕ → A ↦ y n).toPMF p.toPMF := by
          rw [pmfCrossEntropy_toPMF_eq_lintegral, lintegral_map hg (measurable_pi_apply n)]

/-- Unconditional `ℝ≥0∞` conditional-KL decomposition for a shift-invariant probability measure
`ν` on `ℕ → A`:
`H_ν(y_n | y_0, …, y_{n-1}) + ∫⁻ a, D(Q_n(· | a) ‖ p) d(prefixProj_# ν) = H_×(ν_0, p)`. -/
theorem lintegral_klDiv_condCoordLaw_add_condShiftEntropy
    {ν : Measure (ℕ → A)} [IsProbabilityMeasure ν]
    (hν : MeasurePreserving (shift A) ν ν) (n : ℕ)
    (p : Measure A) [IsProbabilityMeasure p] :
    condShiftEntropy ν n +
        ∫⁻ a : Fin n → A, klDiv (condCoordLaw ν n a) p ∂(ν.map (prefixProj A n)) =
      pmfCrossEntropy (ν.map (· 0)).toPMF p.toPMF := by
  have heval : ν.map (fun y : ℕ → A ↦ y n) = ν.map (· 0) := by
    have hcomp : (fun y : ℕ → A ↦ y n) = (fun y : ℕ → A ↦ y 0) ∘ (shift A)^[n] := by
      funext y; simp [shift_iterate_apply]
    rw [hcomp, ← Measure.map_map (measurable_pi_apply 0) (hν.iterate n).measurable,
      (hν.iterate n).map_eq]
  simpa only [heval] using lintegral_klDiv_condCoordLaw_add_condShiftEntropy_eval ν n p

/-- For any shift-invariant probability measure `ν` and `n : ℕ`,
`H_ν(y_n | y_0, …, y_{n-1}) ≤ H(ν_0)`. -/
theorem condShiftEntropy_le_shannonEntropy {ν : Measure (ℕ → A)} [IsProbabilityMeasure ν]
    (hν : MeasurePreserving (shift A) ν ν) (n : ℕ) :
    condShiftEntropy ν n ≤ shannonEntropy (ν.map (· 0)) := by
  have h := lintegral_klDiv_condCoordLaw_add_condShiftEntropy hν n (ν.map (· 0))
  rw [pmfCrossEntropy_self, ← shannonEntropy_toMeasure, Measure.toPMF_toMeasure] at h
  exact le_self_add.trans_eq h

/-- Conditioning reduces conditional shift entropy: `n ↦ H_ν(y_n | y_0, …, y_{n-1})` is
antitone for any shift-invariant probability measure `ν` on `ℕ → A`. -/
theorem condShiftEntropy_antitone {ν : Measure (ℕ → A)} [IsProbabilityMeasure ν]
    (hν : MeasurePreserving (shift A) ν ν) : Antitone (condShiftEntropy ν) := by
  refine antitone_nat_of_succ_le fun n ↦ ?_
  let μ₀ := ν.map (prefixProj A n)
  let μ₁ := ν.map (prefixProj A (n + 1))
  have hshift_proj : ν.map (fun y : ℕ → A ↦ prefixProj A n (shift A y)) = μ₀ := by
    rw [show (fun y : ℕ → A ↦ prefixProj A n (shift A y)) = prefixProj A n ∘ shift A from rfl,
      ← Measure.map_map (measurable_prefixProj n) hν.measurable, hν.map_eq]
  have h_sum_b (b : Fin n → A) (s : Set A) :
      ∑' a₀ : A, ν (prefixProj A (n + 1) ⁻¹' {Fin.cons a₀ b} ∩ (fun y ↦ y (n + 1)) ⁻¹' s) =
        ν ((fun y ↦ prefixProj A n (shift A y)) ⁻¹' {b} ∩ (fun y ↦ (shift A y) n) ⁻¹' s) := by
    have hdisj : Pairwise (Disjoint on fun a₀ : A ↦
        prefixProj A (n + 1) ⁻¹' {Fin.cons a₀ b} ∩ (fun y ↦ y (n + 1)) ⁻¹' s) := by
      intro a₁ a₂ hne
      refine Set.disjoint_left.mpr fun y ⟨h1, _⟩ ⟨h2, _⟩ ↦ ?_
      have hc1 : y 0 = a₁ := by simpa [prefixProj_apply] using congrFun h1 0
      have hc2 : y 0 = a₂ := by simpa [prefixProj_apply] using congrFun h2 0
      exact hne (hc1.symm.trans hc2)
    have hunion : (⋃ a₀ : A, prefixProj A (n + 1) ⁻¹' {Fin.cons a₀ b} ∩
          (fun y ↦ y (n + 1)) ⁻¹' s) =
        ((fun y ↦ prefixProj A n (shift A y)) ⁻¹' {b} ∩ (fun y ↦ (shift A y) n) ⁻¹' s) := by
      ext y
      simp only [Set.mem_iUnion, Set.mem_inter_iff, Set.mem_preimage, Set.mem_singleton_iff,
        funext_iff, Fin.forall_fin_succ, prefixProj_apply, Fin.cons_zero, Fin.cons_succ,
        shift_apply]
      exact ⟨fun ⟨a₀, ⟨_, hb⟩, hy⟩ ↦ ⟨hb, hy⟩, fun ⟨hb, hy⟩ ↦ ⟨y 0, ⟨rfl, hb⟩, hy⟩⟩
    rw [← hunion, measure_iUnion hdisj fun a₀ ↦
      ((measurable_prefixProj (n + 1)) (measurableSet_singleton _)).inter
        ((measurable_pi_apply (n + 1)) MeasurableSet.of_discrete)]
  have h_b_bound (b : Fin n → A) :
      ∑' a₀ : A, μ₁ {Fin.cons a₀ b} * shannonEntropy (condCoordLaw ν (n + 1) (Fin.cons a₀ b)) ≤
        μ₀ {b} * shannonEntropy (condCoordLaw ν n b) := by
    by_cases hb0 : μ₀ {b} = 0
    · have hle0 (a₀ : A) : μ₁ {Fin.cons a₀ b} ≤ μ₀ {b} := by
        rw [Measure.map_apply (measurable_prefixProj (n + 1)) (measurableSet_singleton _),
          ← hshift_proj,
          show (fun y : ℕ → A ↦ prefixProj A n (shift A y)) = prefixProj A n ∘ shift A from rfl,
          Measure.map_apply ((measurable_prefixProj n).comp hν.measurable)
            (measurableSet_singleton b)]
        refine measure_mono fun y hy ↦ ?_
        have h' := congrFun hy
        ext i
        simpa [prefixProj_apply, shift_apply] using h' i.succ
      have hz (a₀ : A) : μ₁ {Fin.cons a₀ b} = 0 := le_antisymm ((hle0 a₀).trans_eq hb0) bot_le
      simp [hb0, hz]
    · let w : A → ℝ≥0 := fun a₀ ↦ ((μ₀ {b})⁻¹ * μ₁ {Fin.cons a₀ b}).toNNReal
      have hw_mul (a₀ : A) : (w a₀ : ℝ≥0∞) = (μ₀ {b})⁻¹ * μ₁ {Fin.cons a₀ b} :=
        ENNReal.coe_toNNReal (ENNReal.mul_ne_top (ENNReal.inv_ne_top.mpr hb0) (measure_ne_top _ _))
      have hw_eq (a₀ : A) : μ₁ {Fin.cons a₀ b} = μ₀ {b} * (w a₀ : ℝ≥0∞) := by
        rw [hw_mul a₀, ← mul_assoc, ENNReal.mul_inv_cancel hb0 (measure_ne_top _ _), one_mul]
      have hw_sum_eq : ∑' a₀ : A, (w a₀ : ℝ≥0∞) = 1 := by
        simp_rw [hw_mul, ENNReal.tsum_mul_left]
        have h1 : ∑' a₀ : A, μ₁ {Fin.cons a₀ b} = μ₀ {b} := by
          have hs := h_sum_b b Set.univ
          simp only [Set.preimage_univ, Set.inter_univ] at hs
          simp_rw [μ₁, Measure.map_apply (measurable_prefixProj (n + 1))
            (measurableSet_singleton _)]
          rw [← hshift_proj, show (fun y : ℕ → A ↦ prefixProj A n (shift A y)) =
              prefixProj A n ∘ shift A from rfl,
            Measure.map_apply ((measurable_prefixProj n).comp hν.measurable)
              (measurableSet_singleton b)]
          exact hs
        rw [h1, ENNReal.inv_mul_cancel hb0 (measure_ne_top _ _)]
      have hcoord_x (x : A) :
          ∑' a₀ : A, (w a₀ : ℝ≥0∞) * ENNReal.ofReal
              (Real.negMulLog ((condCoordLaw ν (n + 1) (Fin.cons a₀ b)).real {x})) ≤
            ENNReal.ofReal (Real.negMulLog ((condCoordLaw ν n b).real {x})) := by
        let u : A → ℝ := fun a₀ ↦ (condCoordLaw ν (n + 1) (Fin.cons a₀ b)).real {x}
        have hu0 : ∀ a₀, 0 ≤ u a₀ := fun _ ↦ measureReal_nonneg
        have hu1 : ∀ a₀, u a₀ ≤ 1 := fun a₀ ↦ by
          have h := measureReal_mono (μ := condCoordLaw ν (n + 1) (Fin.cons a₀ b))
            (Set.subset_univ {x})
          rwa [probReal_univ] at h
        have hmix : ∑' a₀ : A, (w a₀ : ℝ) * u a₀ = (condCoordLaw ν n b).real {x} := by
          have heq : ENNReal.ofReal (∑' a₀ : A, (w a₀ : ℝ) * u a₀) =
              ENNReal.ofReal ((condCoordLaw ν n b).real {x}) := by
            have hsum_wu : Summable (fun a₀ : A ↦ (w a₀ : ℝ) * u a₀) := by
              have hw_s : Summable (fun a₀ : A ↦ (w a₀ : ℝ)) := NNReal.summable_coe.mpr
                (ENNReal.tsum_coe_ne_top_iff_summable.mp (hw_sum_eq ▸ ENNReal.one_ne_top))
              exact Summable.of_nonneg_of_le (fun a₀ ↦ mul_nonneg (w a₀).coe_nonneg (hu0 a₀))
                (fun a₀ ↦ mul_le_of_le_one_right (w a₀).coe_nonneg (hu1 a₀)) hw_s
            rw [ENNReal.ofReal_tsum_of_nonneg (fun a₀ ↦ mul_nonneg (w a₀).coe_nonneg (hu0 a₀))
              hsum_wu]
            calc ∑' a₀ : A, ENNReal.ofReal ((w a₀ : ℝ) * u a₀)
                = ∑' a₀ : A, (μ₀ {b})⁻¹ * (μ₁ {Fin.cons a₀ b} *
                    condCoordLaw ν (n + 1) (Fin.cons a₀ b) {x}) := by
                      refine tsum_congr fun a₀ ↦ ?_
                      rw [ENNReal.ofReal_mul (w a₀).coe_nonneg, ENNReal.ofReal_coe_nnreal,
                        ofReal_measureReal (measure_ne_top _ _), hw_mul a₀, mul_assoc]
              _ = (μ₀ {b})⁻¹ * ∑' a₀ : A,
                    ν (prefixProj A (n + 1) ⁻¹' {Fin.cons a₀ b} ∩
                      (fun y : ℕ → A ↦ y (n + 1)) ⁻¹' {x}) := by
                    rw [ENNReal.tsum_mul_left]
                    congr 1
                    exact tsum_congr fun a₀ ↦
                      (measure_prefixProj_inter_eq_mul_condCoordLaw (n + 1)
                        (Fin.cons a₀ b) {x}).symm
              _ = (μ₀ {b})⁻¹ * ν ((fun y : ℕ → A ↦ prefixProj A n (shift A y)) ⁻¹' {b} ∩
                    (fun y : ℕ → A ↦ (shift A y) n) ⁻¹' {x}) := by rw [h_sum_b b {x}]
              _ = (μ₀ {b})⁻¹ * ν.map (shift A)
                    (prefixProj A n ⁻¹' {b} ∩ (fun y : ℕ → A ↦ y n) ⁻¹' {x}) := by
                    rw [Measure.map_apply hν.measurable
                      (((measurable_prefixProj n) (measurableSet_singleton _)).inter
                        ((measurable_pi_apply n) (measurableSet_singleton x)))]
                    rfl
              _ = (μ₀ {b})⁻¹ * ν (prefixProj A n ⁻¹' {b} ∩ (fun y : ℕ → A ↦ y n) ⁻¹' {x}) := by
                    rw [hν.map_eq]
              _ = condCoordLaw ν n b {x} := (condCoordLaw_apply_of_ne_zero hb0 {x}).symm
              _ = ENNReal.ofReal ((condCoordLaw ν n b).real {x}) :=
                    (ofReal_measureReal (measure_ne_top _ _)).symm
          exact (ENNReal.ofReal_eq_ofReal_iff (tsum_nonneg fun a₀ ↦
            mul_nonneg (w a₀).coe_nonneg (hu0 a₀)) measureReal_nonneg).mp heq
        simpa only [u, hmix] using jensen_negMulLog_ennreal w hw_sum_eq u hu0 hu1
      calc ∑' a₀ : A,
            μ₁ {Fin.cons a₀ b} * shannonEntropy (condCoordLaw ν (n + 1) (Fin.cons a₀ b))
          = μ₀ {b} * ∑' a₀ : A, (w a₀ : ℝ≥0∞) *
              shannonEntropy (condCoordLaw ν (n + 1) (Fin.cons a₀ b)) := by
              rw [← ENNReal.tsum_mul_left]
              exact tsum_congr fun a₀ ↦ by rw [← mul_assoc, ← hw_eq a₀]
        _ = μ₀ {b} * ∑' a₀ : A, ∑' x : A, (w a₀ : ℝ≥0∞) *
              ENNReal.ofReal
                (Real.negMulLog ((condCoordLaw ν (n + 1) (Fin.cons a₀ b)).real {x})) := by
              congr 1
              exact tsum_congr fun a₀ ↦ by rw [shannonEntropy_def, ENNReal.tsum_mul_left]
        _ = μ₀ {b} * ∑' x : A, ∑' a₀ : A, (w a₀ : ℝ≥0∞) *
              ENNReal.ofReal
                (Real.negMulLog ((condCoordLaw ν (n + 1) (Fin.cons a₀ b)).real {x})) := by
              rw [tsum_comm]
        _ ≤ μ₀ {b} * ∑' x : A, ENNReal.ofReal (Real.negMulLog ((condCoordLaw ν n b).real {x})) :=
              mul_le_mul_right (tsum_le_tsum hcoord_x) _
        _ = μ₀ {b} * shannonEntropy (condCoordLaw ν n b) := by rw [← shannonEntropy_def]
  calc condShiftEntropy ν (n + 1)
      = ∑' a : Fin (n + 1) → A, μ₁ {a} * shannonEntropy (condCoordLaw ν (n + 1) a) := by
          rw [condShiftEntropy_def, lintegral_countable']
          exact tsum_congr fun a ↦ mul_comm _ _
    _ = ∑' p : A × (Fin n → A),
          μ₁ {Fin.cons p.1 p.2} * shannonEntropy (condCoordLaw ν (n + 1) (Fin.cons p.1 p.2)) :=
          ((Fin.consEquiv fun _ ↦ A).tsum_eq
            (fun a ↦ μ₁ {a} * shannonEntropy (condCoordLaw ν (n + 1) a))).symm
    _ = ∑' b : Fin n → A, ∑' a₀ : A,
          μ₁ {Fin.cons a₀ b} * shannonEntropy (condCoordLaw ν (n + 1) (Fin.cons a₀ b)) := by
          rw [tsum_prod', tsum_comm]
    _ ≤ ∑' b : Fin n → A, μ₀ {b} * shannonEntropy (condCoordLaw ν n b) := tsum_le_tsum h_b_bound
    _ = condShiftEntropy ν n := by
          rw [condShiftEntropy_def, lintegral_countable']
          exact tsum_congr fun b ↦ mul_comm _ _

end CondLawAndEntropy

end MeasureTheory
