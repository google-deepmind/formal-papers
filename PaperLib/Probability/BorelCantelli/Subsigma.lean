module

public import Mathlib.Probability.Distributions.Bernoulli
public import Mathlib.Probability.Independence.Conditional
public import Mathlib.Probability.ProductMeasure

import Mathlib.MeasureTheory.Function.ConditionalExpectation.PullOut
import Mathlib.MeasureTheory.Function.ConditionalExpectation.Real
import Mathlib.MeasureTheory.Integral.DominatedConvergence
import Mathlib.Probability.BorelCantelli
import Mathlib.Probability.Independence.InfinitePi

/-!
# Single-$\sigma$-Algebra Conditional Borel–Cantelli Calculus and Quantitative Bounds

Conditional event probabilities `MeasureTheory.condSetProb` given $m \le m_0$, conditional essential
infima `MeasureTheory.condEssInf`, conditional first Borel–Cantelli and $m_{\mathrm{step}}$-chain
Barndorff-Nielsen theorems, conditional event independence
`ProbabilityTheory.IsCondIndepEventFamily` (bridged to `ProbabilityTheory.iCondIndepSet`),
conditional Chung–Erdős and Cauchy–Schwarz bounds, exponential and variance-ratio conditional union
bounds, a finitary conditional Kochen–Stone jump theorem, and a witness on `Bool × (ℕ → Bool)`.

## Main declarations

- `MeasureTheory.condSetProb`, `_def`, `_apply`, `_empty`, `_univ`,
  `stronglyMeasurable_condSetProb`, `integrable_condSetProb`, `condSetProb_nonneg_ae`,
  `condSetProb_le_one_ae`, `condSetProb_compl_ae`, `condSetProb_mono_ae`,
  `condSetProb_mono_of_ae_subset`, `condSetProb_add_ae`,
  `condSetProb_biUnion_le_ae`, `condSetProb_eq_zero_of_measure_eq_zero`,
  `measure_eq_zero_of_condSetProb_eq_zero`, `condSetProb_eq_one_of_measure_compl_eq_zero`,
  `measure_compl_eq_zero_of_condSetProb_eq_one`, `ae_tendsto_condSetProb_iUnion_of_monotone`,
  `ae_tendsto_condSetProb_iInter_of_antitone`, `condSetProb_iUnion_le_tsum_ae`,
  `condSetProb_biUnion_Ici_le_tsum_ae`, `MeasureTheory.condEssInf`, `_def`, `measurable_condEssInf`,
  `condEssInf_le_ae`, `ae_forall_condEssInf_of_ae`, `condSetProb_limsup_eq_zero_of_summable_ae`,
  `Set.biUnion_Ici_eq_biUnion_range_chain_union`,
  `MeasureTheory.condSetProb_limsup_eq_zero_of_tendsto_zero_of_summable_chain`.
- `ProbabilityTheory.IsCondIndepEventFamily`, `isCondIndepEventFamily_def`,
  `isCondIndepEventFamily_iff`, `IsCondIndepEventFamily.comp_injective`,
  `IsCondIndepEventFamily.comp_equiv`, `IsCondIndepEventFamily.compl`,
  `isCondIndepEventFamily_iff_iCondIndepSet`, `sq_sum_condSetProb_le_condSetProb_biUnion_mul_ae`,
  `sq_sum_condSetProb_le_sum_inter_ae`, `one_sub_exp_neg_le_condSetProb_biUnion_ae`,
  `sq_max_sub_mul_condSetProb_compl_biUnion_le_var_ae`, `mul_condSetProb_compl_biUnion_le_var_ae`,
  `condSetProb_compl_biUnion_le_div_ae`, `ae_exists_condSetProb_biUnion_add_ge_ratio`,
  `exists_prod_bernoulli_condSetProb_separation`.

## References

* B. L. S. Prakasa Rao, *Remarks on some conditional generalized Borel-Cantelli lemmas*,
  arXiv:2211.15964 (2022) (source licensed under CC BY 4.0).
-/

public section

open Filter Finset MeasureTheory Set
open scoped ENNReal MeasureTheory ProbabilityTheory Topology

namespace Set

/-- Exact `m_step`-step first-entry decomposition of a tail union `(⋃ k ≥ n, E k)`. -/
theorem biUnion_Ici_eq_biUnion_range_chain_union {Ω : Type*} (E : ℕ → Set Ω) (n m_step : ℕ) :
    (⋃ k ≥ n, E k) = (⋃ r ∈ Finset.range m_step, E (n + r)) ∪
      ⋃ j ≥ n, ((⋂ r ∈ Finset.range m_step, (E (j + r))ᶜ) ∩ E (j + m_step)) := by
  classical
  ext ω; simp only [mem_iUnion, mem_union, Finset.mem_range, mem_inter_iff, mem_iInter,
    mem_compl_iff]
  refine ⟨?_, fun h ↦ h.elim (fun ⟨r, _, hr⟩ ↦ ⟨n + r, Nat.le_add_right n r, hr⟩)
    fun ⟨j, hnj, _, hj⟩ ↦ ⟨j + m_step, hnj.trans (Nat.le_add_right j m_step), hj⟩⟩
  rintro ⟨k, hnk, hk⟩
  let k₀ := Nat.find (⟨k, hnk, hk⟩ : ∃ j, n ≤ j ∧ ω ∈ E j)
  have hk₀ := Nat.find_spec (⟨k, hnk, hk⟩ : ∃ j, n ≤ j ∧ ω ∈ E j)
  by_cases hlt : k₀ < n + m_step
  · exact Or.inl ⟨k₀ - n, by omega, by rw [Nat.add_sub_cancel' hk₀.1]; exact hk₀.2⟩
  · exact Or.inr ⟨k₀ - m_step, by omega, fun r hr hm ↦ Nat.find_min
      (⟨k, hnk, hk⟩ : ∃ j, n ≤ j ∧ ω ∈ E j) (by omega) ⟨by omega, hm⟩,
      by rw [Nat.sub_add_cancel (by omega)]; exact hk₀.2⟩

end Set

namespace MeasureTheory

section CondSetProb
variable {Ω : Type*} {m m₀ : MeasurableSpace Ω}
section
variable (m)

/-- Conditional probability of `A : Set Ω` given `m`, as `μ[A.indicator (1 : Ω → ℝ) | m]`. -/
@[expose] noncomputable def condSetProb (μ : Measure[m₀] Ω) (A : Set Ω) : Ω → ℝ :=
  μ[A.indicator (1 : Ω → ℝ) | m]

theorem condSetProb_def (μ : Measure[m₀] Ω) (A : Set Ω) :
    condSetProb m μ A = μ[A.indicator (1 : Ω → ℝ) | m] := rfl

theorem condSetProb_apply (μ : Measure[m₀] Ω) (A : Set Ω) (ω : Ω) :
    condSetProb m μ A ω = μ[A.indicator (1 : Ω → ℝ) | m] ω := rfl

@[simp] theorem condSetProb_empty (μ : Measure[m₀] Ω) : condSetProb m μ ∅ = 0 := by
  rw [condSetProb_def, Set.indicator_empty, ← Pi.zero_def, condExp_zero]

/-- `condSetProb m μ A` is strongly `m`-measurable. -/
theorem stronglyMeasurable_condSetProb (μ : Measure[m₀] Ω) (A : Set Ω) :
    StronglyMeasurable[m] (condSetProb m μ A) := stronglyMeasurable_condExp

/-- `condSetProb m μ A` is `μ`-integrable. -/
theorem integrable_condSetProb (μ : Measure[m₀] Ω) (A : Set Ω) :
    Integrable (condSetProb m μ A) μ := integrable_condExp

/-- Conditional event probabilities are `μ`-almost everywhere nonnegative. -/
theorem condSetProb_nonneg_ae (μ : Measure[m₀] Ω) (A : Set Ω) : 0 ≤ᵐ[μ] condSetProb m μ A :=
  condExp_nonneg (ae_of_all _ fun _ ↦ Set.indicator_apply_nonneg fun _ ↦ zero_le_one)

/-- Conditional event probabilities are `μ`-almost everywhere at most `1`. -/
theorem condSetProb_le_one_ae (μ : Measure[m₀] Ω) (A : Set Ω) : condSetProb m μ A ≤ᵐ[μ] 1 :=
  condExp_le_nonneg_const zero_le_one
    (ae_of_all _ fun ω ↦ Set.indicator_le_self' (fun _ _ ↦ zero_le_one) ω)

/-- Monotonicity of `condSetProb` under set inclusion on a finite measure space. -/
theorem condSetProb_mono_ae (μ : Measure[m₀] Ω) [IsFiniteMeasure μ] {A B : Set Ω}
    (hA : MeasurableSet[m₀] A) (hB : MeasurableSet[m₀] B) (hAB : A ⊆ B) :
    condSetProb m μ A ≤ᵐ[μ] condSetProb m μ B :=
  condExp_mono ((integrable_const (1 : ℝ)).indicator hA) ((integrable_const 1).indicator hB)
    (ae_of_all _ fun ω ↦ Set.indicator_le_indicator_of_subset hAB (fun _ ↦ zero_le_one) ω)

/-- Monotonicity of `condSetProb` under a.e. inclusion `∀ᵐ ω ∂μ, ω ∈ A → ω ∈ B`. -/
theorem condSetProb_mono_of_ae_subset (μ : Measure[m₀] Ω) [IsFiniteMeasure μ] {A B : Set Ω}
    (hA : MeasurableSet[m₀] A) (hB : MeasurableSet[m₀] B) (hAB : ∀ᵐ ω ∂μ, ω ∈ A → ω ∈ B) :
    condSetProb m μ A ≤ᵐ[μ] condSetProb m μ B := by
  refine condExp_mono ((integrable_const (1 : ℝ)).indicator hA) ((integrable_const 1).indicator hB)
    (hAB.mono fun ω hω ↦ ?_)
  by_cases hωA : ω ∈ A
  · simp [hωA, hω hωA]
  · rw [Set.indicator_of_notMem hωA]; exact Set.indicator_apply_nonneg fun _ ↦ zero_le_one

/-- Finite additivity of `condSetProb` for disjoint measurable events. -/
theorem condSetProb_add_ae (μ : Measure[m₀] Ω) [IsFiniteMeasure μ] {A B : Set Ω}
    (hA : MeasurableSet[m₀] A) (hB : MeasurableSet[m₀] B) (hdisj : Disjoint A B) :
    condSetProb m μ (A ∪ B) =ᵐ[μ] condSetProb m μ A + condSetProb m μ B := by
  rw [condSetProb_def, Set.indicator_union_of_disjoint hdisj]
  exact condExp_add ((integrable_const (1 : ℝ)).indicator hA) ((integrable_const 1).indicator hB) m

/-- Finite subadditivity of `condSetProb` over a `Finset ι` on a finite measure space. -/
theorem condSetProb_biUnion_le_ae {ι : Type*} (μ : Measure[m₀] Ω) [IsFiniteMeasure μ]
    (s : Finset ι) {A : ι → Set Ω} (hA : ∀ i ∈ s, MeasurableSet[m₀] (A i)) :
    condSetProb m μ (⋃ i ∈ s, A i) ≤ᵐ[μ] ∑ i ∈ s, condSetProb m μ (A i) := by
  have hind : (⋃ i ∈ s, A i).indicator (1 : Ω → ℝ) ≤ᵐ[μ] ∑ i ∈ s, (A i).indicator (1 : Ω → ℝ) :=
    ae_of_all _ fun ω ↦ by
      rw [Finset.sum_apply]; by_cases hω : ω ∈ ⋃ i ∈ s, A i
      · rw [Set.indicator_of_mem hω, Pi.one_apply]; obtain ⟨i, his, hi⟩ := Set.mem_iUnion₂.mp hω
        exact (Set.indicator_of_mem hi (1 : Ω → ℝ)).symm.trans_le (Finset.single_le_sum
          (f := fun j ↦ (A j).indicator (1 : Ω → ℝ) ω)
          (fun j _ ↦ Set.indicator_apply_nonneg fun _ ↦ zero_le_one) his)
      · rw [Set.indicator_of_notMem hω]
        exact Finset.sum_nonneg fun j _ ↦ Set.indicator_apply_nonneg fun _ ↦ zero_le_one
  exact (condExp_mono (m := m) ((integrable_const (1 : ℝ)).indicator
      (Finset.measurableSet_biUnion s hA)) (integrable_finsetSum' s fun i hi ↦
      (integrable_const 1).indicator (hA i hi)) hind).trans_eq
    (condExp_finsetSum (fun i hi ↦ (integrable_const 1).indicator (hA i hi)) m)

/-- A `μ`-null set has `μ`-almost surely zero conditional probability. -/
theorem condSetProb_eq_zero_of_measure_eq_zero {μ : Measure[m₀] Ω} {A : Set Ω} (hμA : μ A = 0) :
    condSetProb m μ A =ᵐ[μ] 0 :=
  (condExp_congr_ae (by rw [EventuallyEq, ae_iff]; exact measure_mono_null (fun _ hω ↦
    Classical.by_contradiction fun h ↦ hω (Set.indicator_of_notMem h _)) hμA)).trans
    (EventuallyEq.of_eq condExp_zero)

end

/-- Conditional probability of `Set.univ` is `1` when `m ≤ m₀` on a finite measure space. -/
theorem condSetProb_univ {μ : Measure[m₀] Ω} (hm : m ≤ m₀) [IsFiniteMeasure μ] :
    condSetProb m μ Set.univ = 1 := by
  rw [condSetProb_def, Set.indicator_univ]; exact condExp_const hm (1 : ℝ)

/-- Complement rule `condSetProb m μ Aᶜ =ᵐ[μ] 1 - condSetProb m μ A`. -/
theorem condSetProb_compl_ae {μ : Measure[m₀] Ω} (hm : m ≤ m₀) [IsFiniteMeasure μ] {A : Set Ω}
    (hA : MeasurableSet[m₀] A) : condSetProb m μ Aᶜ =ᵐ[μ] 1 - condSetProb m μ A := by
  rw [condSetProb_def, show Aᶜ.indicator (1 : Ω → ℝ) = (1 : Ω → ℝ) - A.indicator 1 from by
    ext ω; by_cases hω : ω ∈ A <;> simp [hω]]
  refine (condExp_sub (integrable_const (1 : ℝ)) ((integrable_const 1).indicator hA) m).trans ?_
  rw [show (1 : Ω → ℝ) = fun _ ↦ 1 from rfl, condExp_const hm (1 : ℝ)]; rfl

private theorem condSetProb_union_le_ae (m : MeasurableSpace Ω) (μ : Measure[m₀] Ω)
    [IsFiniteMeasure μ] {A B : Set Ω} (hA : MeasurableSet[m₀] A) (hB : MeasurableSet[m₀] B) :
    condSetProb m μ (A ∪ B) ≤ᵐ[μ] condSetProb m μ A + condSetProb m μ B :=
  (condExp_mono (m := m) ((integrable_const (1 : ℝ)).indicator (hA.union hB))
    (((integrable_const 1).indicator hA).add ((integrable_const 1).indicator hB))
    (ae_of_all _ fun ω ↦ by by_cases h1 : ω ∈ A <;> by_cases h2 : ω ∈ B <;> simp [h1, h2])).trans_eq
    (condExp_add ((integrable_const 1).indicator hA) ((integrable_const 1).indicator hB) m)

/-- Converse nullity criterion when `m ≤ m₀` on a finite measure space. -/
theorem measure_eq_zero_of_condSetProb_eq_zero {μ : Measure[m₀] Ω} (hm : m ≤ m₀) [IsFiniteMeasure μ]
    {A : Set Ω} (hA : MeasurableSet[m₀] A) (hzero : condSetProb m μ A =ᵐ[μ] 0) : μ A = 0 :=
  (measureReal_eq_zero_iff (measure_ne_top μ A)).mp (by
    rw [← integral_indicator_one hA, ← integral_condExp hm, ← condSetProb_def,
      integral_congr_ae hzero]; simp)

/-- A co-null set has `μ`-almost surely conditional probability `1` when `m ≤ m₀`. -/
theorem condSetProb_eq_one_of_measure_compl_eq_zero {μ : Measure[m₀] Ω} (hm : m ≤ m₀)
    [IsFiniteMeasure μ] {A : Set Ω} (hcompl : μ Aᶜ = 0) : condSetProb m μ A =ᵐ[μ] 1 :=
  (condExp_congr_ae ((measure_eq_zero_iff_ae_notMem.mp hcompl).mono fun _ hω ↦
    Set.indicator_of_mem (Classical.not_not.mp hω) _)).trans
    (EventuallyEq.of_eq (condExp_const hm (1 : ℝ)))

/-- Converse full-measure criterion when `m ≤ m₀` on a finite measure space. -/
theorem measure_compl_eq_zero_of_condSetProb_eq_one {μ : Measure[m₀] Ω} (hm : m ≤ m₀)
    [IsFiniteMeasure μ] {A : Set Ω} (hA : MeasurableSet[m₀] A)
    (hone : condSetProb m μ A =ᵐ[μ] 1) : μ Aᶜ = 0 :=
  measure_eq_zero_of_condSetProb_eq_zero hm hA.compl (by
    filter_upwards [condSetProb_compl_ae hm hA, hone] with ω hc h1
    simp only [Pi.sub_apply, Pi.one_apply, Pi.zero_apply] at hc h1 ⊢; rw [hc, h1, sub_self])

/-- Monotone upward continuity of `condSetProb` along increasing sequences of measurable sets. -/
theorem ae_tendsto_condSetProb_iUnion_of_monotone (μ : Measure[m₀] Ω) (hm : m ≤ m₀)
    [IsFiniteMeasure μ] {A : ℕ → Set Ω} (hA : ∀ n, MeasurableSet[m₀] (A n)) (hmono : Monotone A) :
    ∀ᵐ ω ∂μ, Tendsto (fun n ↦ condSetProb m μ (A n) ω) atTop
      (𝓝 (condSetProb m μ (⋃ n, A n) ω)) := by
  let f : ℕ → Ω → ℝ := fun n ↦ condSetProb m μ (A n); let F : Ω → ℝ := condSetProb m μ (⋃ n, A n)
  have hF : MeasurableSet[m₀] (⋃ n, A n) := MeasurableSet.iUnion hA
  have h_all : ∀ᵐ ω ∂μ, (∀ n, 0 ≤ f n ω) ∧ (∀ n, f n ω ≤ f (n + 1) ω) ∧
      (∀ n, f n ω ≤ F ω) ∧ F ω ≤ 1 := by
    filter_upwards [ae_all_iff.mpr fun n ↦ condSetProb_nonneg_ae m μ (A n),
      ae_all_iff.mpr fun n ↦ condSetProb_mono_ae m μ (hA n) (hA (n + 1)) (hmono (Nat.le_succ n)),
      ae_all_iff.mpr fun n ↦ condSetProb_mono_ae m μ (hA n) hF (Set.subset_iUnion A n),
      condSetProb_le_one_ae m μ (⋃ n, A n)] with ω a b c d; exact ⟨a, b, c, d⟩
  let L : Ω → ℝ := fun ω ↦ ⨆ n, f n ω
  have hL_lim : ∀ᵐ ω ∂μ, Tendsto (fun n ↦ f n ω) atTop (𝓝 (L ω)) := h_all.mono fun _ ⟨_, hi, hl,
    _⟩ ↦ tendsto_atTop_ciSup (monotone_nat_of_le_succ hi) ⟨_, Set.forall_mem_range.mpr hl⟩
  have hL_le : L ≤ᵐ[μ] F := h_all.mono fun _ ⟨_, _, hle, _⟩ ↦ ciSup_le hle
  have hL_int : Integrable L μ := Integrable.mono' (integrable_const (1 : ℝ))
    (aestronglyMeasurable_of_tendsto_ae atTop (fun n ↦
      ((stronglyMeasurable_condSetProb m μ (A n)).mono hm).aestronglyMeasurable) hL_lim)
    (by filter_upwards [h_all, hL_le] with ω ⟨h0, _, hl, h1⟩ hLF
        rw [Real.norm_of_nonneg ((h0 0).trans (le_ciSup ⟨_, Set.forall_mem_range.mpr hl⟩ 0))]
        exact hLF.trans h1)
  have h_int : Tendsto (fun n ↦ ∫ ω, (F ω - f n ω) ∂μ) atTop (𝓝 (∫ ω, (F ω - L ω) ∂μ)) :=
    tendsto_integral_of_dominated_convergence (fun _ ↦ (1 : ℝ)) (fun n ↦
      ((stronglyMeasurable_condSetProb m μ _).mono hm |>.sub
        ((stronglyMeasurable_condSetProb m μ (A n)).mono hm)).aestronglyMeasurable)
      (integrable_const 1) (fun n ↦ h_all.mono fun ω ⟨h0, _, hle, _⟩ ↦ by
        rw [Real.norm_of_nonneg (sub_nonneg.mpr (hle n))]; linarith [h0 n])
      (hL_lim.mono fun _ hω ↦ tendsto_const_nhds.sub hω)
  have h_meas : Tendsto (fun n ↦ ∫ ω, (F ω - f n ω) ∂μ) atTop (𝓝 0) := by
    simp_rw [fun n ↦ show ∫ ω, (F ω - f n ω) ∂μ = μ.real (⋃ k, A k) - μ.real (A n) by
      rw [integral_sub (integrable_condSetProb m μ _) (integrable_condSetProb m μ (A n))]
      simp only [condSetProb_def, integral_condExp hm, integral_indicator_one hF,
        integral_indicator_one (hA n)]]
    simpa [measureReal_def, sub_self] using (tendsto_const_nhds (x := μ.real (⋃ k, A k))).sub
      ((ENNReal.tendsto_toReal (measure_ne_top μ (⋃ k, A k))).comp
        (tendsto_measure_iUnion_atTop hmono))
  have h_eq : F - L =ᵐ[μ] 0 := (integral_eq_zero_iff_of_nonneg_ae (hL_le.mono fun _ h ↦
    sub_nonneg.mpr h) ((integrable_condSetProb m μ _).sub hL_int)).mp
    (tendsto_nhds_unique h_int h_meas)
  filter_upwards [hL_lim, h_eq] with ω hlim heq
  have hFL : L ω = F ω := by have h0 : F ω - L ω = 0 := heq; linarith
  dsimp only [F, f] at hlim hFL; rwa [← hFL]

/-- Monotone downward continuity of `condSetProb` along decreasing sequences of measurable sets. -/
theorem ae_tendsto_condSetProb_iInter_of_antitone (μ : Measure[m₀] Ω) (hm : m ≤ m₀)
    [IsFiniteMeasure μ] {A : ℕ → Set Ω} (hA : ∀ n, MeasurableSet[m₀] (A n)) (hanti : Antitone A) :
    ∀ᵐ ω ∂μ, Tendsto (fun n ↦ condSetProb m μ (A n) ω) atTop
      (𝓝 (condSetProb m μ (⋂ n, A n) ω)) := by
  have hc_all : ∀ᵐ ω ∂μ, ∀ n, condSetProb m μ (A n) ω = 1 - condSetProb m μ (A n)ᶜ ω :=
    ae_all_iff.mpr fun n ↦ (condSetProb_compl_ae (μ := μ) hm (hA n)).mono fun ω hω ↦ by
      simp only [Pi.sub_apply, Pi.one_apply] at hω; linarith
  filter_upwards [ae_tendsto_condSetProb_iUnion_of_monotone μ hm (fun n ↦ (hA n).compl)
      fun _ _ hmn ↦ Set.compl_subset_compl.mpr (hanti hmn),
    hc_all, condSetProb_compl_ae hm (MeasurableSet.iInter hA)] with ω hlim hωn hωi
  rw [← Set.compl_iInter A] at hlim; simp only [Pi.sub_apply, Pi.one_apply] at hωi
  have hsub := (tendsto_const_nhds (x := (1 : ℝ))).sub hlim
  rw [hωi, sub_sub_cancel] at hsub; simpa only [← hωn] using hsub

/-- Countable subadditivity of `condSetProb` on the event where the series is summable. -/
theorem condSetProb_iUnion_le_tsum_ae (μ : Measure[m₀] Ω) (hm : m ≤ m₀) [IsFiniteMeasure μ]
    {A : ℕ → Set Ω} (hA : ∀ n, MeasurableSet[m₀] (A n)) :
    ∀ᵐ ω ∂μ, Summable (fun n ↦ condSetProb m μ (A n) ω) →
      condSetProb m μ (⋃ n, A n) ω ≤ ∑' n, condSetProb m μ (A n) ω := by
  let B : ℕ → Set Ω := fun N ↦ ⋃ n ∈ Finset.range N, A n
  have hlim := ae_tendsto_condSetProb_iUnion_of_monotone μ hm
    (fun N ↦ Finset.measurableSet_biUnion (Finset.range N) fun n _ ↦ hA n)
    (monotone_nat_of_le_succ fun N ↦ Set.iUnion₂_subset fun n hn ↦ Set.subset_iUnion₂
      (s := fun n _ ↦ A n) n (Finset.mem_range.mpr (Nat.lt_succ_of_lt (Finset.mem_range.mp hn))))
  rw [show (⋃ N, B N) = ⋃ n, A n by ext ω; simp only [B, Set.mem_iUnion, Finset.mem_range]; exact
    ⟨fun ⟨_, n, _, h⟩ ↦ ⟨n, h⟩, fun ⟨n, h⟩ ↦ ⟨n + 1, n, Nat.lt_succ_self n, h⟩⟩] at hlim
  have hsub : ∀ᵐ ω ∂μ, ∀ N : ℕ, condSetProb m μ (B N) ω ≤ ∑ n ∈ Finset.range N,
      condSetProb m μ (A n) ω := ae_all_iff.mpr fun N ↦
    (condSetProb_biUnion_le_ae m μ (Finset.range N) fun n _ ↦ hA n).mono fun ω hω ↦ by
      simp only [Finset.sum_apply] at hω; exact hω
  filter_upwards [hlim, hsub] with ω hω_lim hω_sub hsum
  exact le_of_tendsto_of_tendsto hω_lim hsum.hasSum.tendsto_sum_nat (Eventually.of_forall hω_sub)

/-- Tail-union countable subadditivity of `condSetProb` on `⋃ k ≥ N, A k`. -/
theorem condSetProb_biUnion_Ici_le_tsum_ae (μ : Measure[m₀] Ω) (hm : m ≤ m₀) [IsFiniteMeasure μ]
    {A : ℕ → Set Ω} (hA : ∀ n, MeasurableSet[m₀] (A n)) (N : ℕ) :
    ∀ᵐ ω ∂μ, Summable (fun k ↦ condSetProb m μ (A (N + k)) ω) →
      condSetProb m μ (⋃ k ≥ N, A k) ω ≤ ∑' k, condSetProb m μ (A (N + k)) ω := by
  rw [show (⋃ k ≥ N, A k) = ⋃ k : ℕ, A (N + k) by ext ω; simp only [Set.mem_iUnion]; exact
    ⟨fun ⟨k, hNk, hk⟩ ↦ ⟨k - N, by rwa [Nat.add_sub_cancel' hNk]⟩,
      fun ⟨k, hk⟩ ↦ ⟨N + k, Nat.le_add_right N k, hk⟩⟩]
  exact condSetProb_iUnion_le_tsum_ae μ hm (fun k ↦ hA (N + k))

end CondSetProb

section CondEssInf
variable {Ω : Type*} {m m₀ : MeasurableSpace Ω}
section
variable (m)

/-- Conditional essential infimum of `X : Ω → ℕ` given `m`. -/
@[expose] noncomputable def condEssInf (μ : Measure[m₀] Ω) (X : Ω → ℕ) (ω : Ω) : ℕ :=
  sInf {k : ℕ | 0 < condSetProb m μ {ω' | X ω' ≤ k} ω}

theorem condEssInf_def (μ : Measure[m₀] Ω) (X : Ω → ℕ) (ω : Ω) :
    condEssInf m μ X ω = sInf {k : ℕ | 0 < condSetProb m μ {ω' | X ω' ≤ k} ω} := rfl

/-- `condEssInf m μ X` is `m`-measurable for any `X : Ω → ℕ`. -/
theorem measurable_condEssInf (μ : Measure[m₀] Ω) (X : Ω → ℕ) :
    Measurable[m] (condEssInf m μ X) := by
  classical
  let E : ℕ → Set Ω := fun k ↦ {ω | 0 < condSetProb m μ {ω' | X ω' ≤ k} ω}
  have hE : ∀ k, MeasurableSet[m] (E k) := fun k ↦ @measurableSet_lt _ _ _ _ _ m _ _ _ _ _
    measurable_const (stronglyMeasurable_condSetProb m μ _).measurable
  intro s _; rw [show condEssInf m μ X ⁻¹' s = ⋃ n ∈ s, condEssInf m μ X ⁻¹' {n} by ext ω; simp]
  refine MeasurableSet.biUnion (Set.to_countable s) fun n _ ↦ ?_
  cases n with
  | zero =>
    rw [show condEssInf m μ X ⁻¹' {0} = E 0 ∪ ⋂ k : ℕ, (E k)ᶜ by
      ext ω; simp only [Set.mem_preimage, Set.mem_singleton_iff, condEssInf_def, Nat.sInf_eq_zero,
        Set.mem_union, Set.mem_iInter, Set.mem_compl_iff, Set.mem_ofPred_eq, E]
      exact or_congr Iff.rfl Set.eq_empty_iff_forall_notMem]
    exact (hE 0).union (MeasurableSet.iInter fun k ↦ (hE k).compl)
  | succ n =>
    rw [show condEssInf m μ X ⁻¹' {n + 1} = E (n + 1) ∩ ⋂ k ∈ Finset.range (n + 1), (E k)ᶜ by
      ext ω; simp only [Set.mem_preimage, Set.mem_singleton_iff, condEssInf_def, Set.mem_inter_iff,
        Set.mem_iInter, Finset.mem_range, Set.mem_compl_iff, Set.mem_ofPred_eq, E]
      refine ⟨fun h ↦ ⟨?_, fun k hk ↦ Nat.notMem_of_lt_sInf (h.symm ▸ hk)⟩, fun ⟨hn, hlt⟩ ↦
        le_antisymm (Nat.sInf_le hn) (not_lt.mp fun hlt2 ↦ hlt _ hlt2 (Nat.sInf_mem (s :=
          {k | 0 < condSetProb m μ {ω' | X ω' ≤ k} ω}) ⟨n + 1, hn⟩))⟩
      have hmem := Nat.sInf_mem (Nat.nonempty_of_sInf_eq_succ h); rwa [h] at hmem]
    exact (hE (n + 1)).inter (Finset.measurableSet_biInter _ fun k _ ↦ (hE k).compl)

end

/-- On a finite measure space with `m ≤ m₀` and `X` measurable, `condEssInf m μ X ≤ X` a.e. -/
theorem condEssInf_le_ae {μ : Measure[m₀] Ω} (hm : m ≤ m₀) [IsFiniteMeasure μ] {X : Ω → ℕ}
    (hX : Measurable[m₀] X) : ∀ᵐ ω ∂μ, condEssInf m μ X ω ≤ X ω := by
  let A : ℕ → Set Ω := fun k ↦ {ω | X ω ≤ k}
  let B : ℕ → Set Ω := fun k ↦ {ω | condSetProb m μ (A k) ω ≤ 0}
  have hA : ∀ k, MeasurableSet[m₀] (A k) := fun k ↦ hX measurableSet_Iic
  have hB : ∀ k, MeasurableSet[m] (B k) := fun k ↦ @measurableSet_le _ _ _ _ _ m _ _ _ _ _
    (stronglyMeasurable_condSetProb m μ (A k)).measurable measurable_const
  have hnull : ∀ k, μ (B k ∩ A k) = 0 := fun k ↦ by
    have hle : ∫ ω in B k, condSetProb m μ (A k) ω ∂μ ≤ 0 := (setIntegral_mono_on
      (integrable_condSetProb m μ (A k)).integrableOn (integrable_const (0 : ℝ)).integrableOn
      (hm _ (hB k)) fun _ hω ↦ hω).trans_eq (by simp)
    have heq : ∫ ω in B k, condSetProb m μ (A k) ω ∂μ = μ.real (B k ∩ A k) := by
      change ∫ ω in B k, μ[(A k).indicator (fun _ ↦ (1 : ℝ)) | m] ω ∂μ = _
      rw [setIntegral_condExp hm ((integrable_const (1 : ℝ)).indicator (hA k)) (hB k),
        setIntegral_indicator (hA k), setIntegral_const, smul_eq_mul, mul_one]
    exact (measureReal_eq_zero_iff (measure_ne_top μ _)).mp
      (le_antisymm (heq ▸ hle) measureReal_nonneg)
  rw [ae_iff]; refine measure_mono_null (fun ω hω ↦ Set.mem_iUnion.mpr ⟨X ω, ?_⟩)
    (measure_iUnion_null hnull)
  exact ⟨show condSetProb m μ (A (X ω)) ω ≤ 0 from not_lt.mp fun hpos ↦ hω (Nat.sInf_le hpos),
    show X ω ≤ X ω from le_rfl⟩

/-- Transfer of almost-everywhere `m`-measurable predicates from `X` to `condEssInf m μ X`. -/
theorem ae_forall_condEssInf_of_ae {μ : Measure[m₀] Ω} (hm : m ≤ m₀) [IsFiniteMeasure μ]
    {X : Ω → ℕ} (hX : Measurable[m₀] X) {Q : ℕ → Ω → Prop}
    (hQm : ∀ k, MeasurableSet[m] {ω | Q k ω}) (hQX : ∀ᵐ ω ∂μ, Q (X ω) ω) :
    ∀ᵐ ω ∂μ, Q (condEssInf m μ X ω) ω := by
  let A : ℕ → Set Ω := fun k ↦ {ω | X ω ≤ k}
  have hA : ∀ k, MeasurableSet[m₀] (A k) := fun k ↦ hX measurableSet_Iic
  have h_ne : ∀ᵐ ω ∂μ, ∃ k : ℕ, 0 < condSetProb m μ (A k) ω := by
    have htend := ae_tendsto_condSetProb_iUnion_of_monotone μ hm hA fun _ _ hab _ h ↦ h.trans hab
    rw [show (⋃ k : ℕ, A k) = Set.univ by ext ω; simpa [A] using ⟨X ω, le_rfl⟩,
      condSetProb_univ hm] at htend
    exact htend.mono fun _ hω ↦ (hω.eventually (Ioi_mem_nhds zero_lt_one)).exists
  have hS_null : ∀ k : ℕ, μ {ω | condEssInf m μ X ω = k ∧ ¬ Q k ω} = 0 := fun k ↦ by
    let S : Set Ω := {ω | condEssInf m μ X ω = k ∧ ¬ Q k ω}
    have hS_m : MeasurableSet[m] S :=
      ((measurable_condEssInf m μ X) (measurableSet_singleton k)).inter (hQm k).compl
    have hdisj_ae : μ (S ∩ A k) = 0 := by
      have hbad : ∀ᵐ ω ∂μ, ω ∉ S ∩ A k := by
        filter_upwards [condEssInf_le_ae hm hX, hQX] with ω hle hq ⟨⟨hinf, hnq⟩, hxk⟩
        exact hnq ((le_antisymm hxk (hinf ▸ hle)) ▸ hq)
      rw [ae_iff] at hbad; simpa only [Set.compl_def, Classical.not_not, Set.ofPred_mem_eq]
        using hbad
    have hint0 : ∫ ω in S, condSetProb m μ (A k) ω ∂μ = 0 := by
      change ∫ ω in S, μ[(A k).indicator (fun _ ↦ (1 : ℝ)) | m] ω ∂μ = 0
      rw [setIntegral_condExp hm ((integrable_const (1 : ℝ)).indicator (hA k)) hS_m,
        setIntegral_indicator (hA k), setIntegral_const, measureReal_def, hdisj_ae,
        ENNReal.toReal_zero, zero_smul]
    have hae0 := (setIntegral_eq_zero_iff_of_nonneg_ae (ae_restrict_of_ae
      (condSetProb_nonneg_ae m μ (A k))) (integrable_condSetProb m μ (A k)).integrableOn).mp hint0
    rw [Filter.EventuallyEq, ae_restrict_iff' (hm _ hS_m)] at hae0
    have hS_ae : ∀ᵐ ω ∂μ, ω ∉ S := by
      filter_upwards [h_ne, hae0] with ω ⟨j, hj⟩ hz hmem
      have hm := Nat.sInf_mem (s := {r : ℕ | 0 < condSetProb m μ (A r) ω}) ⟨j, hj⟩
      change 0 < condSetProb m μ (A (condEssInf m μ X ω)) ω at hm; rw [hmem.1] at hm
      exact hm.ne' (hz hmem)
    rw [ae_iff] at hS_ae; simpa only [Set.compl_def, Classical.not_not, Set.ofPred_mem_eq]
      using hS_ae
  rw [ae_iff]; exact measure_mono_null (fun ω hω ↦ Set.mem_iUnion.mpr ⟨condEssInf m μ X ω,
    show condEssInf m μ X ω = condEssInf m μ X ω ∧ ¬ Q (condEssInf m μ X ω) ω from ⟨rfl, hω⟩⟩)
    (measure_iUnion_null hS_null)

end CondEssInf

section ConditionalBorelCantelli
variable {Ω : Type*} {m m₀ : MeasurableSpace Ω}

private theorem tendsto_tsum_add_nat_zero (f : ℕ → ℝ) :
    Tendsto (fun N : ℕ ↦ ∑' k : ℕ, f (N + k)) atTop (𝓝 0) :=
  (tendsto_sum_nat_add f).congr fun N ↦ tsum_congr fun k ↦ by rw [add_comm]

/-- Conditional first Borel–Cantelli lemma given a single sub-$\sigma$-algebra `m ≤ m₀`. -/
theorem condSetProb_limsup_eq_zero_of_summable_ae {μ : Measure[m₀] Ω} [IsFiniteMeasure μ]
    (hm : m ≤ m₀) {A : ℕ → Set Ω} (hA : ∀ n, MeasurableSet[m₀] (A n))
    (hsum : ∀ᵐ ω ∂μ, Summable (fun n ↦ condSetProb m μ (A n) ω)) :
    condSetProb m μ (limsup A atTop) =ᵐ[μ] 0 ∧ μ (limsup A atTop) = 0 := by
  let T : ℕ → Set Ω := fun N ↦ ⋃ k ≥ N, A k
  have hT_meas : ∀ N, MeasurableSet[m₀] (T N) := fun N ↦
    MeasurableSet.iUnion fun k ↦ MeasurableSet.iUnion fun (_ : k ≥ N) ↦ hA k
  have hT_inter : (⋂ N, T N) = limsup A atTop := by rw [limsup_eq_iInf_iSup_of_nat]; rfl
  have hlim := ae_tendsto_condSetProb_iInter_of_antitone μ hm hT_meas
    fun _ _ hmn ↦ Set.iUnion₂_mono' fun k hk ↦ ⟨k, hmn.trans hk, Subset.rfl⟩
  rw [hT_inter] at hlim
  have hce0 : condSetProb m μ (limsup A atTop) =ᵐ[μ] 0 := by
    filter_upwards [hlim, ae_all_iff.mpr fun N ↦ condSetProb_biUnion_Ici_le_tsum_ae μ hm hA N,
      hsum, condSetProb_nonneg_ae m μ (limsup A atTop)] with ω hω_lim hω_bd hω_sum hω_nn
    exact le_antisymm (le_of_tendsto_of_tendsto hω_lim
      (tendsto_tsum_add_nat_zero fun k ↦ condSetProb m μ (A k) ω) (Eventually.of_forall fun N ↦
        hω_bd N (((summable_nat_add_iff N).mpr hω_sum).congr fun k ↦ by rw [add_comm]))) hω_nn
  exact ⟨hce0, measure_eq_zero_of_condSetProb_eq_zero hm
    (hT_inter ▸ MeasurableSet.iInter hT_meas) hce0⟩

/-- Conditional `m_step`-step Barndorff-Nielsen theorem given `m ≤ m₀`. -/
theorem condSetProb_limsup_eq_zero_of_tendsto_zero_of_summable_chain {μ : Measure[m₀] Ω}
    [IsFiniteMeasure μ] (hm : m ≤ m₀) {A : ℕ → Set Ω} (hA : ∀ n, MeasurableSet[m₀] (A n))
    (m_step : ℕ) (htend : ∀ᵐ ω ∂μ, Tendsto (fun n ↦ condSetProb m μ (A n) ω) atTop (𝓝 0))
    (hchain : ∀ᵐ ω ∂μ, Summable (fun n ↦
      condSetProb m μ ((⋂ r ∈ Finset.range m_step, (A (n + r))ᶜ) ∩ A (n + m_step)) ω)) :
    condSetProb m μ (limsup A atTop) =ᵐ[μ] 0 ∧ μ (limsup A atTop) = 0 := by
  let C : ℕ → Set Ω := fun n ↦ (⋂ r ∈ Finset.range m_step, (A (n + r))ᶜ) ∩ A (n + m_step)
  have hC_meas : ∀ n, MeasurableSet[m₀] (C n) := fun n ↦
    (Finset.measurableSet_biInter _ fun r _ ↦ (hA (n + r)).compl).inter (hA (n + m_step))
  have hlim_meas : MeasurableSet[m₀] (limsup A atTop) := by
    rw [limsup_eq_iInf_iSup_of_nat]
    exact MeasurableSet.iInter fun _ ↦ MeasurableSet.iUnion fun n ↦
      MeasurableSet.iUnion fun (_ : _ ≤ n) ↦ hA n
  have hbound : ∀ᵐ ω ∂μ, ∀ N : ℕ, Summable (fun j ↦ condSetProb m μ (C (N + j)) ω) →
      condSetProb m μ (limsup A atTop) ω ≤ (∑ r ∈ Finset.range m_step,
        condSetProb m μ (A (N + r)) ω) + ∑' j, condSetProb m μ (C (N + j)) ω :=
    ae_all_iff.mpr fun N ↦ by
      have h1 := condSetProb_mono_ae m μ hlim_meas (MeasurableSet.iUnion fun k ↦
        MeasurableSet.iUnion fun (_ : k ≥ N) ↦ hA k) (by
          rw [limsup_eq_iInf_iSup_of_nat]; exact Set.iInter_subset (fun m ↦ ⋃ k ≥ m, A k) N)
      have h2 := condSetProb_union_le_ae m μ (Finset.measurableSet_biUnion (Finset.range m_step)
        fun r _ ↦ hA (N + r)) (MeasurableSet.iUnion fun j ↦
          MeasurableSet.iUnion fun (_ : j ≥ N) ↦ hC_meas j)
      filter_upwards [h1, h2, condSetProb_biUnion_le_ae m μ (Finset.range m_step)
        (fun r _ ↦ hA (N + r)), condSetProb_biUnion_Ici_le_tsum_ae μ hm hC_meas N]
        with ω hω1 hω2 hω3 hω4 hsum
      rw [Set.biUnion_Ici_eq_biUnion_range_chain_union A N m_step] at hω1
      exact hω1.trans (hω2.trans (add_le_add (by simpa [Finset.sum_apply] using hω3) (hω4 hsum)))
  have hce0 : condSetProb m μ (limsup A atTop) =ᵐ[μ] 0 := by
    filter_upwards [htend, hchain, hbound, condSetProb_nonneg_ae m μ (limsup A atTop)]
      with ω hω_t hω_c hω_bd hω_nn
    have h_head : Tendsto (fun N ↦ ∑ r ∈ Finset.range m_step, condSetProb m μ (A (N + r)) ω)
        atTop (𝓝 0) := by
      simpa using tendsto_finsetSum (Finset.range m_step) fun r _ ↦
        hω_t.comp (tendsto_add_atTop_nat r)
    exact le_antisymm (le_of_tendsto_of_tendsto tendsto_const_nhds (by
      simpa using h_head.add (tendsto_tsum_add_nat_zero (fun j ↦ condSetProb m μ (C j) ω)))
      (Eventually.of_forall fun N ↦ hω_bd N (((summable_nat_add_iff N (f := fun n ↦
        condSetProb m μ (C n) ω)).mpr hω_c).congr fun k ↦ by rw [add_comm]))) hω_nn
  exact ⟨hce0, measure_eq_zero_of_condSetProb_eq_zero hm hlim_meas hce0⟩

end ConditionalBorelCantelli

end MeasureTheory

namespace ProbabilityTheory

section CondIndepEventFamily

/-- Conditional independence of `A : ι → Set Ω` given `m`. -/
@[expose] def IsCondIndepEventFamily {Ω ι : Type*} {m₀ : MeasurableSpace Ω}
    (m : MeasurableSpace Ω) (μ : Measure[m₀] Ω) (A : ι → Set Ω) : Prop :=
  ∀ S : Finset ι, condSetProb m μ (⋂ i ∈ S, A i) =ᵐ[μ] ∏ i ∈ S, condSetProb m μ (A i)

theorem isCondIndepEventFamily_def {Ω ι : Type*} {m₀ : MeasurableSpace Ω}
    (m : MeasurableSpace Ω) (μ : Measure[m₀] Ω) (A : ι → Set Ω) :
    IsCondIndepEventFamily m μ A =
      (∀ S : Finset ι, condSetProb m μ (⋂ i ∈ S, A i) =ᵐ[μ] ∏ i ∈ S, condSetProb m μ (A i)) := rfl

theorem isCondIndepEventFamily_iff {Ω ι : Type*} {m₀ : MeasurableSpace Ω}
    {m : MeasurableSpace Ω} {μ : Measure[m₀] Ω} {A : ι → Set Ω} :
    IsCondIndepEventFamily m μ A ↔
      ∀ S : Finset ι, condSetProb m μ (⋂ i ∈ S, A i) =ᵐ[μ] ∏ i ∈ S, condSetProb m μ (A i) := Iff.rfl

/-- Preservation of `IsCondIndepEventFamily` under injective reindexing `φ : κ → ι`. -/
theorem IsCondIndepEventFamily.comp_injective {Ω ι κ : Type*} {m₀ : MeasurableSpace Ω}
    {m : MeasurableSpace Ω} {μ : Measure[m₀] Ω} {A : ι → Set Ω}
    (h : IsCondIndepEventFamily m μ A) {φ : κ → ι} (hφ : Function.Injective φ) :
    IsCondIndepEventFamily m μ (fun k ↦ A (φ k)) := by
  classical
  intro S; have h_img := h (S.image φ)
  rwa [Finset.set_biInter_finset_image, Finset.prod_image hφ.injOn] at h_img

/-- Equivalence invariance of `IsCondIndepEventFamily` along `e : κ ≃ ι`. -/
theorem IsCondIndepEventFamily.comp_equiv {Ω ι κ : Type*} {m₀ : MeasurableSpace Ω}
    {m : MeasurableSpace Ω} {μ : Measure[m₀] Ω} {A : ι → Set Ω} (e : κ ≃ ι) :
    IsCondIndepEventFamily m μ (fun k ↦ A (e k)) ↔ IsCondIndepEventFamily m μ A :=
  ⟨fun h ↦ by simpa only [Equiv.apply_symm_apply] using h.comp_injective e.symm.injective,
    fun h ↦ h.comp_injective e.injective⟩

/-- Complement stability of `IsCondIndepEventFamily` without `[StandardBorelSpace Ω]`. -/
theorem IsCondIndepEventFamily.compl {Ω ι : Type*} {m : MeasurableSpace Ω}
    [m₀ : MeasurableSpace Ω] (hm : m ≤ m₀) {μ : Measure Ω} [IsFiniteMeasure μ] {A : ι → Set Ω}
    (h_ind : IsCondIndepEventFamily m μ A) (hA : ∀ i, MeasurableSet (A i)) :
    IsCondIndepEventFamily m μ (fun i ↦ (A i)ᶜ) := by
  classical
  have hmix : ∀ (S T : Finset ι), Disjoint S T →
      condSetProb m μ ((⋂ i ∈ S, (A i)ᶜ) ∩ ⋂ j ∈ T, A j) =ᵐ[μ]
        (∏ i ∈ S, condSetProb m μ (A i)ᶜ) * (∏ j ∈ T, condSetProb m μ (A j)) := by
    intro S; induction S using Finset.induction_on with
    | empty => intro T _; simpa using h_ind T
    | @insert a S' ha ih =>
      intro T hdisj
      have haT := (Finset.disjoint_insert_left.mp hdisj).1
      have hST := (Finset.disjoint_insert_left.mp hdisj).2
      let E : Set Ω := (⋂ i ∈ S', (A i)ᶜ) ∩ ⋂ j ∈ T, A j
      have hE : MeasurableSet E := (Finset.measurableSet_biInter S' fun i _ ↦
        (hA i).compl).inter (Finset.measurableSet_biInter T fun j _ ↦ hA j)
      have hadd := condSetProb_add_ae m μ (hE.inter (hA a).compl) (hE.inter (hA a))
        (disjoint_compl_left.mono Set.inter_subset_right Set.inter_subset_right)
      rw [show (E ∩ (A a)ᶜ) ∪ (E ∩ A a) = E by ext ω; by_cases hω : ω ∈ A a <;> simp [hω]] at hadd
      have h1 : (⋂ i ∈ insert a S', (A i)ᶜ) ∩ ⋂ j ∈ T, A j = E ∩ (A a)ᶜ := by
        ext ω; simp [E, Set.mem_inter_iff]; tauto
      have h2 : (⋂ i ∈ S', (A i)ᶜ) ∩ ⋂ j ∈ insert a T, A j = E ∩ A a := by
        ext ω; simp [E, Set.mem_inter_iff]; tauto
      have ih2 := ih (insert a T) (Finset.disjoint_insert_right.mpr ⟨ha, hST⟩)
      rw [h2] at ih2; rw [h1]
      filter_upwards [hadd, ih T hST, ih2, condSetProb_compl_ae hm (hA a)] with ω haω h1ω h2ω hcω
      simp only [E, Finset.prod_apply, Finset.prod_insert ha, Finset.prod_insert haT,
        Pi.add_apply, Pi.mul_apply, Pi.sub_apply, Pi.one_apply] at haω h1ω h2ω hcω ⊢
      rw [hcω]; linarith
  intro S; simpa using hmix S ∅ (Finset.disjoint_empty_right S)

/-- Equivalence between `IsCondIndepEventFamily` and `iCondIndepSet` on standard Borel spaces. -/
theorem isCondIndepEventFamily_iff_iCondIndepSet {Ω ι : Type*} {m : MeasurableSpace Ω}
    [m₀ : MeasurableSpace Ω] [StandardBorelSpace Ω] (hm : m ≤ m₀) {μ : Measure Ω}
    [IsFiniteMeasure μ] {A : ι → Set Ω} (hA : ∀ i, MeasurableSet (A i)) :
    IsCondIndepEventFamily m μ A ↔ iCondIndepSet m hm A μ := by
  rw [iCondIndepSet_iff m hm A hA μ, isCondIndepEventFamily_iff]; rfl

end CondIndepEventFamily

section ConditionalChungErdosAndQuantitative
variable {Ω ι : Type*} {m : MeasurableSpace Ω} [m₀ : MeasurableSpace Ω]

private lemma ae_eq_finset_sum {μ : Measure Ω} {s : Finset ι} {f g : ι → Ω → ℝ}
    (h : ∀ i ∈ s, f i =ᵐ[μ] g i) : (∑ i ∈ s, f i) =ᵐ[μ] ∑ i ∈ s, g i := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | insert a s ha ih =>
    simp only [Finset.sum_insert ha]
    exact (h a (Finset.mem_insert_self a s)).add (ih fun i hi ↦ h i (Finset.mem_insert_of_mem hi))

private lemma integrable_sum_indicator_sq {μ : Measure Ω} [IsFiniteMeasure μ] (s : Finset ι)
    {A : ι → Set Ω} (hA : ∀ i ∈ s, MeasurableSet (A i)) :
    Integrable (fun ω ↦ (∑ i ∈ s, (A i).indicator (1 : Ω → ℝ) ω) ^ 2) μ := by
  refine (integrable_finsetSum' s fun i hi ↦ integrable_finsetSum' s fun j hj ↦
    (integrable_const (1 : ℝ)).indicator ((hA i hi).inter (hA j hj))).congr
    (ae_of_all _ fun ω ↦ ?_)
  simp_rw [sq, Finset.sum_apply, Finset.sum_mul, Finset.mul_sum]
  exact Finset.sum_congr rfl fun i _ ↦ Finset.sum_congr rfl fun j _ ↦ by
    rw [← Pi.mul_apply, ← Set.inter_indicator_one]; rfl

private lemma condExp_sum_indicator_sq {μ : Measure Ω} [IsFiniteMeasure μ] (s : Finset ι)
    {A : ι → Set Ω} (hA : ∀ i ∈ s, MeasurableSet (A i)) :
    μ[fun ω ↦ (∑ i ∈ s, (A i).indicator (1 : Ω → ℝ) ω) ^ 2 | m] =ᵐ[μ]
      ∑ i ∈ s, ∑ j ∈ s, condSetProb m μ (A i ∩ A j) := by
  rw [show (fun ω ↦ (∑ i ∈ s, (A i).indicator (1 : Ω → ℝ) ω) ^ 2) =
      ∑ i ∈ s, ∑ j ∈ s, (A i ∩ A j).indicator (1 : Ω → ℝ) by
    ext ω; simp_rw [sq, Finset.sum_apply, Finset.sum_mul, Finset.mul_sum]
    exact Finset.sum_congr rfl fun i _ ↦ Finset.sum_congr rfl fun j _ ↦
      by rw [← Pi.mul_apply, ← Set.inter_indicator_one]]
  exact (condExp_finsetSum (fun i hi ↦ integrable_finsetSum' s fun j hj ↦
    (integrable_const (1 : ℝ)).indicator ((hA i hi).inter (hA j hj))) m).trans
    (ae_eq_finset_sum fun i hi ↦ condExp_finsetSum
      (fun j hj ↦ (integrable_const 1).indicator ((hA i hi).inter (hA j hj))) m)

private lemma quad_discriminant_le_mul {a b c : ℝ} (hb : 0 ≤ b)
    (hquad : ∀ t : ℝ, 0 ≤ c - 2 * t * a + t ^ 2 * b) : a ^ 2 ≤ b * c := by
  by_cases hb0 : b = 0
  · subst hb0; have ha0 : a = 0 := by
      by_contra hane
      have hid : 2 * ((c + 1) / (2 * a)) * a = c + 1 := by field_simp [mul_ne_zero two_ne_zero hane]
      linarith [hquad ((c + 1) / (2 * a))]
    simp [ha0]
  · have hbp : 0 < b := lt_of_le_of_ne hb (Ne.symm hb0)
    have hid : b * (c - 2 * (a / b) * a + (a / b) ^ 2 * b) = b * c - a ^ 2 := by
      field_simp [hbp.ne']; ring
    linarith [mul_nonneg hbp.le (hquad (a / b))]

/-- Conditional finite Chung–Erdős inequality in product form on any finite measure space. -/
theorem sq_sum_condSetProb_le_condSetProb_biUnion_mul_ae {μ : Measure Ω} [IsFiniteMeasure μ]
    (s : Finset ι) {A : ι → Set Ω} (hA : ∀ i ∈ s, MeasurableSet (A i)) :
    (∑ i ∈ s, condSetProb m μ (A i)) ^ 2 ≤ᵐ[μ]
      condSetProb m μ (⋃ i ∈ s, A i) * ∑ i ∈ s, ∑ j ∈ s, condSetProb m μ (A i ∩ A j) := by
  let U : Set Ω := ⋃ i ∈ s, A i; let u : Ω → ℝ := U.indicator (1 : Ω → ℝ)
  let f : Ω → ℝ := ∑ i ∈ s, (A i).indicator (1 : Ω → ℝ)
  have hu_int : Integrable u μ :=
    (integrable_const (1 : ℝ)).indicator (Finset.measurableSet_biUnion s hA)
  have hf_int : Integrable f μ :=
    integrable_finsetSum' s fun i hi ↦ (integrable_const (1 : ℝ)).indicator (hA i hi)
  have hf2_int : Integrable (fun ω ↦ f ω ^ 2) μ := by
    simpa [f, Finset.sum_apply] using integrable_sum_indicator_sq s hA
  have huf : ∀ ω, u ω * f ω = f ω := fun ω ↦ by
    simp only [u, f, Finset.sum_apply, Finset.mul_sum]
    exact Finset.sum_congr rfl fun i hi ↦ by rw [← Pi.mul_apply, ← Set.inter_indicator_one,
      Set.inter_eq_self_of_subset_right fun x hx ↦ Set.mem_iUnion₂.mpr ⟨i, hi, hx⟩]
  have hu2 : ∀ ω, u ω ^ 2 = u ω := fun ω ↦ by by_cases hω : ω ∈ U <;> simp [u, hω]
  have hce_f : μ[f | m] =ᵐ[μ] ∑ i ∈ s, condSetProb m μ (A i) :=
    condExp_finsetSum (fun i hi ↦ (integrable_const (1 : ℝ)).indicator (hA i hi)) m
  have hce_f2 : μ[fun ω ↦ f ω ^ 2 | m] =ᵐ[μ] ∑ i ∈ s, ∑ j ∈ s, condSetProb m μ (A i ∩ A j) := by
    simpa [f, Finset.sum_apply] using condExp_sum_indicator_sq (m := m) s hA
  have hq : ∀ q : ℚ, ∀ᵐ ω ∂μ, 0 ≤ (∑ i ∈ s, ∑ j ∈ s, condSetProb m μ (A i ∩ A j) ω) -
      2 * (q : ℝ) * (∑ i ∈ s, condSetProb m μ (A i) ω) + (q : ℝ) ^ 2 * condSetProb m μ U ω :=
    fun q ↦ by
      have hexp : (fun ω ↦ (f ω - (q : ℝ) * u ω) ^ 2) =
          ((fun ω ↦ f ω ^ 2) - (2 * (q : ℝ)) • f) + ((q : ℝ) ^ 2) • u := by
        ext ω; simp only [Pi.add_apply, Pi.sub_apply, Pi.smul_apply, smul_eq_mul]
        calc (f ω - (q : ℝ) * u ω) ^ 2
            = f ω ^ 2 - 2 * (q : ℝ) * (u ω * f ω) + (q : ℝ) ^ 2 * u ω ^ 2 := by ring
          _ = f ω ^ 2 - 2 * (q : ℝ) * f ω + (q : ℝ) ^ 2 * u ω := by rw [huf ω, hu2 ω]
      have hce_nn := condExp_nonneg (m := m) (ae_of_all μ fun ω ↦ sq_nonneg (f ω - (q : ℝ) * u ω))
      rw [hexp] at hce_nn
      filter_upwards [hce_nn, condExp_add (hf2_int.sub (hf_int.smul (2 * (q : ℝ))))
          (hu_int.smul ((q : ℝ) ^ 2)) m, condExp_sub hf2_int (hf_int.smul (2 * (q : ℝ))) m,
          condExp_smul (μ := μ) (2 * (q : ℝ)) f m, condExp_smul (μ := μ) ((q : ℝ) ^ 2) u m,
          hce_f, hce_f2] with ω hc e1 e2 e3 e4 ef ef2
      simp only [Pi.zero_apply, Pi.add_apply, Pi.sub_apply, Pi.smul_apply, smul_eq_mul,
        Finset.sum_apply] at hc e1 e2 e3 e4 ef ef2
      rw [e1, e2, e3, e4, ef, ef2] at hc; simpa [condSetProb_apply, u, mul_assoc] using hc
  filter_upwards [ae_all_iff.mpr hq, condSetProb_nonneg_ae m μ U] with ω hωq hUnn
  simp only [Pi.pow_apply, Pi.mul_apply, Finset.sum_apply]
  exact quad_discriminant_le_mul hUnn fun t ↦
    Rat.denseRange_cast.induction_on t (isClosed_le continuous_const (by fun_prop)) hωq

/-- Conditional Cauchy–Schwarz inequality for event indicators on any finite measure space. -/
theorem sq_sum_condSetProb_le_sum_inter_ae {μ : Measure Ω} [IsFiniteMeasure μ] (s : Finset ι)
    {A : ι → Set Ω} (hA : ∀ i ∈ s, MeasurableSet (A i)) :
    (∑ i ∈ s, condSetProb m μ (A i)) ^ 2 ≤ᵐ[μ]
      ∑ i ∈ s, ∑ j ∈ s, condSetProb m μ (A i ∩ A j) := by
  have h_each := (ae_ball_iff (Finset.countable_toSet s)).mpr fun i _ ↦
    (ae_ball_iff (Finset.countable_toSet s)).mpr fun j _ ↦ condSetProb_nonneg_ae m μ (A i ∩ A j)
  filter_upwards [sq_sum_condSetProb_le_condSetProb_biUnion_mul_ae (m := m) s hA,
    condSetProb_le_one_ae m μ (⋃ i ∈ s, A i), h_each] with ω hce h1 hnn
  have hV_nn : 0 ≤ ∑ i ∈ s, ∑ j ∈ s, condSetProb m μ (A i ∩ A j) ω :=
    Finset.sum_nonneg fun i hi ↦ Finset.sum_nonneg fun j hj ↦ hnn i hi j hj
  simp only [Pi.pow_apply, Pi.mul_apply, Pi.one_apply, Finset.sum_apply] at hce h1 ⊢
  exact hce.trans (by nlinarith)

/-- Exponential union lower bound for conditionally independent events given `m ≤ m₀`. -/
theorem one_sub_exp_neg_le_condSetProb_biUnion_ae (hm : m ≤ m₀) {μ : Measure Ω}
    [IsFiniteMeasure μ] {A : ι → Set Ω} (h_ind : IsCondIndepEventFamily m μ A) (s : Finset ι)
    (hA : ∀ i ∈ s, MeasurableSet (A i)) :
    ∀ᵐ ω ∂μ, 1 - Real.exp (-∑ i ∈ s, condSetProb m μ (A i) ω) ≤
      condSetProb m μ (⋃ i ∈ s, A i) ω := by
  have h_compl := (h_ind.comp_injective Subtype.val_injective).compl hm
    (fun i ↦ hA i.val i.property) Finset.univ
  rw [show (⋂ i ∈ (Finset.univ : Finset s), (A i.val)ᶜ) = (⋃ i ∈ s, A i)ᶜ by ext ω; simp] at h_compl
  have h_each : ∀ᵐ ω ∂μ, ∀ i ∈ s, condSetProb m μ (A i)ᶜ ω = 1 - condSetProb m μ (A i) ω ∧
      0 ≤ condSetProb m μ (A i) ω ∧ condSetProb m μ (A i) ω ≤ 1 :=
    (ae_ball_iff (Finset.countable_toSet s)).mpr fun i hi ↦ by
      filter_upwards [condSetProb_compl_ae hm (hA i hi), condSetProb_nonneg_ae m μ (A i),
        condSetProb_le_one_ae m μ (A i)] with ω hc h0 h1; exact ⟨hc, h0, h1⟩
  filter_upwards [condSetProb_compl_ae hm (Finset.measurableSet_biUnion s hA),
    h_compl, h_each] with ω hUc hprod heach
  simp only [Pi.sub_apply, Pi.one_apply, Finset.prod_apply] at hUc hprod
  have hprod' : (∏ i ∈ s, (1 - condSetProb m μ (A i) ω)) = condSetProb m μ (⋃ i ∈ s, A i)ᶜ ω :=
    calc ∏ i ∈ s, (1 - condSetProb m μ (A i) ω)
        = ∏ i ∈ s, condSetProb m μ (A i)ᶜ ω := Finset.prod_congr rfl fun i hi ↦ (heach i hi).1.symm
      _ = ∏ i ∈ s.attach, condSetProb m μ (A i.val)ᶜ ω := (Finset.prod_attach s _).symm
      _ = ∏ i : s, condSetProb m μ (A i.val)ᶜ ω := by simp
      _ = condSetProb m μ (⋃ i ∈ s, A i)ᶜ ω := hprod.symm
  have hle : ∏ i ∈ s, (1 - condSetProb m μ (A i) ω) ≤
      Real.exp (-∑ i ∈ s, condSetProb m μ (A i) ω) := by
    rw [← Finset.sum_neg_distrib, Real.exp_sum]
    exact Finset.prod_le_prod₀ (fun i hi ↦ sub_nonneg.mpr (heach i hi).2.2)
      fun i hi ↦ Real.one_sub_le_exp_neg (condSetProb m μ (A i) ω)
  linarith

/-- Quantitative variance-control bound for the complement of `⋃ i ∈ s₂, A i`, guarded via
`max 0 (S - K)`. -/
theorem sq_max_sub_mul_condSetProb_compl_biUnion_le_var_ae [DecidableEq ι] (hm : m ≤ m₀)
    {μ : Measure Ω} [IsFiniteMeasure μ] {s₁ s₂ : Finset ι} (hdisj : Disjoint s₁ s₂)
    {A : ι → Set Ω} (hA : ∀ i ∈ s₁ ∪ s₂, MeasurableSet (A i)) {K : Ω → ℝ} (hKm : Measurable[m] K)
    (hK : ∀ ω, ∑ i ∈ s₁, (A i).indicator (1 : Ω → ℝ) ω ≤ K ω) :
    ∀ᵐ ω ∂μ, (max 0 ((∑ i ∈ s₁ ∪ s₂, condSetProb m μ (A i) ω) - K ω)) ^ 2 *
        condSetProb m μ (⋃ i ∈ s₂, A i)ᶜ ω ≤
      (∑ i ∈ s₁ ∪ s₂, ∑ j ∈ s₁ ∪ s₂, condSetProb m μ (A i ∩ A j) ω) -
        (∑ i ∈ s₁ ∪ s₂, condSetProb m μ (A i) ω) ^ 2 := by
  let s : Finset ι := s₁ ∪ s₂; let E₂ : Set Ω := (⋃ i ∈ s₂, A i)ᶜ
  let u₂ : Ω → ℝ := E₂.indicator (1 : Ω → ℝ); let N : Ω → ℝ := ∑ i ∈ s, (A i).indicator (1 : Ω → ℝ)
  let S : Ω → ℝ := ∑ i ∈ s, condSetProb m μ (A i)
  let V : Ω → ℝ := ∑ i ∈ s, ∑ j ∈ s, condSetProb m μ (A i ∩ A j)
  let M : Ω → ℝ := fun ω ↦ max 0 (S ω - K ω)
  have hu₂_int : Integrable u₂ μ := (integrable_const (1 : ℝ)).indicator
    (Finset.measurableSet_biUnion s₂ fun i hi ↦ hA i (Finset.mem_union_right s₁ hi)).compl
  have hN_int : Integrable N μ :=
    integrable_finsetSum' s fun i hi ↦ (integrable_const (1 : ℝ)).indicator (hA i hi)
  have hN2_int : Integrable (fun ω ↦ N ω ^ 2) μ := by
    simpa [N, Finset.sum_apply] using integrable_sum_indicator_sq s hA
  have hS_sm : StronglyMeasurable[m] S :=
    Finset.stronglyMeasurable_sum s fun i _ ↦ stronglyMeasurable_condSetProb m μ (A i)
  have hS_bds : ∀ᵐ ω ∂μ, 0 ≤ S ω ∧ S ω ≤ (s.card : ℝ) := by
    filter_upwards [(ae_ball_iff (Finset.countable_toSet s)).mpr fun i _ ↦
      (condSetProb_nonneg_ae m μ (A i)).and (condSetProb_le_one_ae m μ (A i))] with ω hω
    simp only [S, Finset.sum_apply]; exact ⟨Finset.sum_nonneg fun i hi ↦ (hω i hi).1,
      (Finset.sum_le_sum fun i hi ↦ (hω i hi).2).trans_eq (by simp)⟩
  have hS_L2 : MemLp S 2 μ := MemLp.of_bound (hS_sm.mono hm).aestronglyMeasurable (s.card : ℝ)
    (hS_bds.mono fun _ ⟨h0, _⟩ ↦ by rwa [Real.norm_of_nonneg h0])
  have hS2_int : Integrable (fun ω ↦ S ω ^ 2) μ := by
    simpa only [Real.norm_eq_abs, sq_abs] using hS_L2.integrable_norm_pow (by norm_num)
  have hN_L2 : MemLp N 2 μ := MemLp.of_bound hN_int.aestronglyMeasurable (s.card : ℝ)
    (ae_of_all _ fun ω ↦ by
      have h0 : 0 ≤ N ω := by simp only [N, Finset.sum_apply]; exact Finset.sum_nonneg fun _ _ ↦
        Set.indicator_apply_nonneg fun _ ↦ zero_le_one
      rw [Real.norm_of_nonneg h0]; simp only [N, Finset.sum_apply]
      exact (Finset.sum_le_sum (g := fun _ ↦ (1 : ℝ)) fun _ _ ↦
        Set.indicator_le_self' (fun _ _ ↦ zero_le_one) ω).trans_eq (by simp))
  have hSN_int : Integrable (fun ω ↦ S ω * N ω) μ := hS_L2.integrable_mul hN_L2
  have hM_sm : StronglyMeasurable[m] M :=
    (measurable_const.max (hS_sm.measurable.sub hKm)).stronglyMeasurable
  have hM2_int : Integrable (fun ω ↦ M ω ^ 2 * u₂ ω) μ := by
    refine Integrable.mono' (integrable_const ((s.card : ℝ) ^ 2))
      (((hM_sm.pow 2).mono hm).aestronglyMeasurable.mul hu₂_int.aestronglyMeasurable) ?_
    filter_upwards [hS_bds] with ω ⟨_, hsc⟩
    have hK0 : 0 ≤ K ω := (Finset.sum_nonneg fun _ _ ↦ Set.indicator_apply_nonneg
      fun _ ↦ zero_le_one : 0 ≤ ∑ i ∈ s₁, (A i).indicator (1 : Ω → ℝ) ω).trans (hK ω)
    have hM_le : M ω ≤ (s.card : ℝ) := max_le (Nat.cast_nonneg _) (by linarith)
    rw [Real.norm_of_nonneg (mul_nonneg (sq_nonneg _)
      (show 0 ≤ u₂ ω from Set.indicator_nonneg (fun _ _ ↦ zero_le_one) ω))]
    exact (mul_le_mul_of_nonneg_left (Set.indicator_le_self' (fun _ _ ↦ zero_le_one) ω)
      (sq_nonneg _)).trans (by rw [mul_one]; exact pow_le_pow_left₀ (le_max_left 0 _) hM_le 2)
  have h_pt : ∀ ω, M ω ^ 2 * u₂ ω ≤ (S ω - N ω) ^ 2 := fun ω ↦ by
    by_cases hω : ω ∈ E₂
    · have hN2_zero : ∑ i ∈ s₂, (A i).indicator (1 : Ω → ℝ) ω = 0 := Finset.sum_eq_zero fun i hi ↦
        Set.indicator_of_notMem (fun hmem ↦ hω (Set.mem_iUnion₂.mpr ⟨i, hi, hmem⟩)) _
      have hNK : N ω ≤ K ω := (show N ω = ∑ i ∈ s₁, (A i).indicator (1 : Ω → ℝ) ω by
        simp only [N, s, Finset.sum_apply]; rw [Finset.sum_union hdisj, hN2_zero, add_zero]) ▸ hK ω
      simp only [u₂, Set.indicator_of_mem hω, Pi.one_apply, mul_one]; dsimp only [M]
      by_cases hKS : K ω ≤ S ω
      · rw [max_eq_right (sub_nonneg.mpr hKS)]; exact pow_le_pow_left₀ (sub_nonneg.mpr hKS)
          (by linarith) 2
      · rw [max_eq_left (sub_nonpos.mpr (not_le.mp hKS).le)]; simpa using sq_nonneg (S ω - N ω)
    · simp only [u₂, Set.indicator_of_notMem hω, mul_zero]; exact sq_nonneg _
  have h_rhs_eq : (fun ω ↦ (S ω - N ω) ^ 2) =
      ((fun ω ↦ S ω ^ 2) - (2 : ℝ) • (fun ω ↦ S ω * N ω)) + fun ω ↦ N ω ^ 2 := by
    ext ω; simp only [Pi.add_apply, Pi.sub_apply, Pi.smul_apply, smul_eq_mul]; ring
  have hce_mono := condExp_mono (m := m) hM2_int ((hS2_int.sub (hSN_int.smul (2 : ℝ))).add hN2_int)
    (ae_of_all _ fun ω ↦ (h_pt ω).trans_eq (congrFun h_rhs_eq ω))
  have hce_N : μ[N | m] =ᵐ[μ] S :=
    condExp_finsetSum (fun i hi ↦ (integrable_const (1 : ℝ)).indicator (hA i hi)) m
  have hce_SN : μ[fun ω ↦ S ω * N ω | m] =ᵐ[μ] fun ω ↦ S ω ^ 2 := by
    have hp := condExp_mul_of_stronglyMeasurable_left (m := m) hS_sm hSN_int hN_int
    change μ[fun ω ↦ S ω * N ω | m] =ᵐ[μ] S * μ[N | m] at hp
    filter_upwards [hp, hce_N] with ω hpω hω
    rw [hpω]; simp only [Pi.mul_apply] at hω ⊢; rw [hω, sq]
  have hce_N2 : μ[fun ω ↦ N ω ^ 2 | m] =ᵐ[μ] V := by
    simpa [N, Finset.sum_apply] using condExp_sum_indicator_sq (m := m) s hA
  have hl : μ[fun ω ↦ M ω ^ 2 * u₂ ω | m] =ᵐ[μ] (fun ω ↦ M ω ^ 2) * μ[u₂ | m] :=
    condExp_mul_of_stronglyMeasurable_left (m := m) (hM_sm.pow 2) hM2_int hu₂_int
  have hce_S2 : μ[fun ω ↦ S ω ^ 2 | m] = fun ω ↦ S ω ^ 2 :=
    condExp_of_stronglyMeasurable hm (hS_sm.pow 2) hS2_int
  filter_upwards [hce_mono, hl, condExp_add (hS2_int.sub (hSN_int.smul (2 : ℝ))) hN2_int m,
    condExp_sub hS2_int (hSN_int.smul (2 : ℝ)) m, condExp_smul (μ := μ) (2 : ℝ)
      (fun ω ↦ S ω * N ω) m, hce_SN, hce_N2] with ω hmω hlω e1 e2 e3 esn en2
  simp only [Pi.mul_apply, Pi.add_apply, Pi.sub_apply, Pi.smul_apply, smul_eq_mul]
    at hmω hlω e1 e2 e3 esn en2 ⊢
  rw [hlω] at hmω; rw [e1, e2, e3, hce_S2, esn, en2] at hmω
  simp only [M, S, V, E₂, u₂, Finset.sum_apply, condSetProb_apply] at hmω ⊢; linarith

/-- Variance-control bound for `(S - K) ^ 2 * condSetProb m μ (⋃ i ∈ s₂, A i)ᶜ` when `K ≤ S`. -/
theorem mul_condSetProb_compl_biUnion_le_var_ae [DecidableEq ι] (hm : m ≤ m₀) {μ : Measure Ω}
    [IsFiniteMeasure μ] {s₁ s₂ : Finset ι} (hdisj : Disjoint s₁ s₂) {A : ι → Set Ω}
    (hA : ∀ i ∈ s₁ ∪ s₂, MeasurableSet (A i)) {K : Ω → ℝ} (hKm : Measurable[m] K)
    (hK : ∀ ω, ∑ i ∈ s₁, (A i).indicator (1 : Ω → ℝ) ω ≤ K ω)
    (hKS : ∀ᵐ ω ∂μ, K ω ≤ ∑ i ∈ s₁ ∪ s₂, condSetProb m μ (A i) ω) :
    (fun ω ↦ ((∑ i ∈ s₁ ∪ s₂, condSetProb m μ (A i) ω) - K ω) ^ 2 *
      condSetProb m μ (⋃ i ∈ s₂, A i)ᶜ ω) ≤ᵐ[μ]
      fun ω ↦ (∑ i ∈ s₁ ∪ s₂, ∑ j ∈ s₁ ∪ s₂, condSetProb m μ (A i ∩ A j) ω) -
        (∑ i ∈ s₁ ∪ s₂, condSetProb m μ (A i) ω) ^ 2 := by
  filter_upwards [sq_max_sub_mul_condSetProb_compl_biUnion_le_var_ae (ι := ι) hm hdisj hA hKm hK,
    hKS] with ω hω hle
  rwa [max_eq_right (sub_nonneg.mpr hle)] at hω

/-- Quantitative complement ratio bound where `K < S` and `V ≤ (1 + ε) * S ^ 2`. -/
theorem condSetProb_compl_biUnion_le_div_ae [DecidableEq ι] (hm : m ≤ m₀) {μ : Measure Ω}
    [IsFiniteMeasure μ] {s₁ s₂ : Finset ι} (hdisj : Disjoint s₁ s₂) {A : ι → Set Ω}
    (hA : ∀ i ∈ s₁ ∪ s₂, MeasurableSet (A i)) {K : Ω → ℝ} (hKm : Measurable[m] K)
    (hK : ∀ ω, ∑ i ∈ s₁, (A i).indicator (1 : Ω → ℝ) ω ≤ K ω) (ε : ℝ) :
    ∀ᵐ ω ∂μ, K ω < ∑ i ∈ s₁ ∪ s₂, condSetProb m μ (A i) ω →
      ∑ i ∈ s₁ ∪ s₂, ∑ j ∈ s₁ ∪ s₂, condSetProb m μ (A i ∩ A j) ω ≤
        (1 + ε) * (∑ i ∈ s₁ ∪ s₂, condSetProb m μ (A i) ω) ^ 2 →
      condSetProb m μ (⋃ i ∈ s₂, A i)ᶜ ω ≤
        ε * (∑ i ∈ s₁ ∪ s₂, condSetProb m μ (A i) ω) ^ 2 /
          ((∑ i ∈ s₁ ∪ s₂, condSetProb m μ (A i) ω) - K ω) ^ 2 := by
  filter_upwards [sq_max_sub_mul_condSetProb_compl_biUnion_le_var_ae (ι := ι) hm hdisj hA hKm hK]
    with ω hω hKS hV
  have hSK_pos : 0 < (∑ i ∈ s₁ ∪ s₂, condSetProb m μ (A i) ω) - K ω := sub_pos.mpr hKS
  rw [max_eq_right hSK_pos.le] at hω; rw [le_div_iff₀ (sq_pos_of_pos hSK_pos), mul_comm]; linarith

/-- Conditional Kochen–Stone finitary jump theorem on a finite measure space with `m ≤ m₀`. -/
theorem ae_exists_condSetProb_biUnion_add_ge_ratio (hm : m ≤ m₀) {μ : Measure Ω}
    [IsFiniteMeasure μ] {A : ℕ → Set Ω} (hA : ∀ n, MeasurableSet (A n)) (M ℓ : ℕ) (g : ℕ → ℕ)
    (hdiv : ∀ᵐ ω ∂μ,
      Tendsto (fun N ↦ ∑ k ∈ Finset.range N, condSetProb m μ (A k) ω) atTop atTop) :
    ∀ᵐ ω ∂μ, ∃ n > M, ∀ j ∈ Finset.Icc n (g n),
      condSetProb m μ (⋃ k ∈ Finset.Ico M n, A k) ω + (2 : ℝ)⁻¹ ^ ℓ ≥
        (∑ k ∈ Finset.range j, condSetProb m μ (A k) ω) ^ 2 /
          (∑ i ∈ Finset.range j, ∑ k ∈ Finset.range j, condSetProb m μ (A i ∩ A k) ω) := by
  let S : ℕ → Ω → ℝ := fun N ω ↦ ∑ k ∈ Finset.range N, condSetProb m μ (A k) ω
  let V : ℕ → Ω → ℝ := fun N ω ↦
    ∑ i ∈ Finset.range N, ∑ k ∈ Finset.range N, condSetProb m μ (A i ∩ A k) ω
  let U : ℕ → Set Ω := fun n ↦ ⋃ k ∈ Finset.Ico M n, A k; let Uinf : Set Ω := ⋃ k ≥ M, A k
  have hU_m : ∀ n, MeasurableSet (U n) := fun n ↦ Finset.measurableSet_biUnion _ fun k _ ↦ hA k
  have hUinf_m : MeasurableSet Uinf :=
    MeasurableSet.iUnion fun k ↦ MeasurableSet.iUnion fun (_ : k ≥ M) ↦ hA k
  have h_Ulim := ae_tendsto_condSetProb_iUnion_of_monotone μ hm hU_m
    fun _ _ hab ↦ Set.biUnion_subset_biUnion_left (Finset.Ico_subset_Ico_right hab)
  rw [show (⋃ n, U n) = Uinf by ext ω; simp only [U, Uinf, Set.mem_iUnion, Finset.mem_Ico]; exact
    ⟨fun ⟨_, k, ⟨hMk, _⟩, hk⟩ ↦ ⟨k, hMk, hk⟩,
      fun ⟨k, hMk, hk⟩ ↦ ⟨k + 1, k, ⟨hMk, Nat.lt_succ_self k⟩, hk⟩⟩] at h_Ulim
  have h_ce_tail : ∀ᵐ ω ∂μ, ∀ j : ℕ, (∑ k ∈ Finset.Ico M j, condSetProb m μ (A k) ω) ^ 2 ≤
      condSetProb m μ (⋃ k ∈ Finset.Ico M j, A k) ω *
        ∑ i ∈ Finset.Ico M j, ∑ k ∈ Finset.Ico M j, condSetProb m μ (A i ∩ A k) ω :=
    ae_all_iff.mpr fun j ↦ (sq_sum_condSetProb_le_condSetProb_biUnion_mul_ae (m := m) (μ := μ)
      (Finset.Ico M j) fun k _ ↦ hA k).mono fun ω hω ↦ by
        simp only [Pi.pow_apply, Pi.mul_apply, Finset.sum_apply] at hω; exact hω
  have h_cs_pref : ∀ᵐ ω ∂μ, ∀ j : ℕ, S j ω ^ 2 ≤ V j ω :=
    ae_all_iff.mpr fun j ↦ (sq_sum_condSetProb_le_sum_inter_ae (m := m) (μ := μ)
      (Finset.range j) fun k _ ↦ hA k).mono fun ω hω ↦ by
        simp only [Pi.pow_apply, Finset.sum_apply] at hω; exact hω
  filter_upwards [hdiv, h_Ulim,
    ae_all_iff.mpr fun i ↦ ae_all_iff.mpr fun k ↦ condSetProb_nonneg_ae m μ (A i ∩ A k),
    ae_all_iff.mpr fun k ↦ condSetProb_nonneg_ae m μ (A k),
    ae_all_iff.mpr fun j ↦ condSetProb_mono_ae m μ (hU_m j) hUinf_m (Set.iUnion₂_subset fun k hk ↦
      Set.subset_iUnion₂ (s := fun n (_ : M ≤ n) ↦ A n) k (Finset.mem_Ico.mp hk).1),
    h_ce_tail, h_cs_pref, condSetProb_nonneg_ae m μ Uinf]
    with ω hω_div hω_Ulim hω_nn hω_Snn hω_mono hω_tail hω_cs hω_Unn
  let ε : ℝ := (2 : ℝ)⁻¹ ^ (ℓ + 1); have hε_pos : 0 < ε := by positivity
  obtain ⟨N₂, hN₂⟩ := Metric.tendsto_atTop.mp hω_Ulim ε hε_pos
  have h_err_lim : Tendsto (fun j ↦ 1 - (1 - S M ω / S j ω) ^ 2) atTop (𝓝 0) := by
    dsimp only [S]
    simpa using (tendsto_const_nhds (x := (1 : ℝ))).sub ((((tendsto_const_nhds (x := (1 : ℝ))).sub
      ((tendsto_const_nhds (x := ∑ k ∈ Finset.range M, condSetProb m μ (A k) ω)).div_atTop
        hω_div))).pow 2)
  obtain ⟨N₀, hN₀⟩ := (hω_div.eventually_gt_atTop (max 0 (S M ω))).exists_forall_of_atTop
  obtain ⟨N₁, hN₁⟩ := (h_err_lim.eventually_le_const hε_pos).exists_forall_of_atTop
  let n : ℕ := max (M + 1) (max N₀ (max N₁ N₂))
  refine ⟨n, lt_of_lt_of_le (Nat.lt_succ_self M) (le_max_left _ _), fun j hj ↦ ?_⟩
  have hnj := (Finset.mem_Icc.mp hj).1
  have hMj : M ≤ j := (Nat.lt_of_lt_of_le (Nat.lt_succ_self M) ((le_max_left _ _).trans hnj)).le
  have hSj_gt := hN₀ j (((le_max_left _ _).trans (le_max_right _ _)).trans hnj)
  have hSj_pos : 0 < S j ω := (le_max_left 0 _).trans_lt hSj_gt
  have hVj_pos : 0 < V j ω := (sq_pos_of_pos hSj_pos).trans_le (hω_cs j)
  have h_split := Finset.sum_range_add_sum_Ico (fun k ↦ condSetProb m μ (A k) ω) hMj
  have h_sub : Finset.Ico M j ⊆ Finset.range j :=
    fun k hk ↦ Finset.mem_range.mpr (Finset.mem_Ico.mp hk).2
  have hV_tail_le : (∑ i ∈ Finset.Ico M j, ∑ k ∈ Finset.Ico M j,
      condSetProb m μ (A i ∩ A k) ω) ≤ V j ω :=
    (Finset.sum_le_sum fun i _ ↦ Finset.sum_le_sum_of_subset_of_nonneg h_sub
      fun k _ _ ↦ hω_nn i k).trans (Finset.sum_le_sum_of_subset_of_nonneg h_sub
        fun i _ _ ↦ Finset.sum_nonneg fun k _ ↦ hω_nn i k)
  have h_fac_le : (1 - S M ω / S j ω) ^ 2 * (S j ω ^ 2 / V j ω) ≤ condSetProb m μ Uinf ω := by
    rw [show (1 - S M ω / S j ω) ^ 2 * (S j ω ^ 2 / V j ω) = (S j ω - S M ω) ^ 2 / V j ω by
      field_simp [hSj_pos.ne', hVj_pos.ne'], div_le_iff₀ hVj_pos]
    calc (S j ω - S M ω) ^ 2 = (∑ k ∈ Finset.Ico M j, condSetProb m μ (A k) ω) ^ 2 := by
          rw [show S j ω - S M ω = ∑ k ∈ Finset.Ico M j, condSetProb m μ (A k) ω by
            dsimp only [S]; linarith]
      _ ≤ condSetProb m μ (⋃ k ∈ Finset.Ico M j, A k) ω * ∑ i ∈ Finset.Ico M j,
            ∑ k ∈ Finset.Ico M j, condSetProb m μ (A i ∩ A k) ω := hω_tail j
      _ ≤ condSetProb m μ Uinf ω * V j ω := mul_le_mul (hω_mono j) hV_tail_le
            (Finset.sum_nonneg fun i _ ↦ Finset.sum_nonneg fun k _ ↦ hω_nn i k) hω_Unn
  have h_Uinf_le : condSetProb m μ Uinf ω ≤ condSetProb m μ (U n) ω + ε := by
    have hd := hN₂ n (((le_max_right _ _).trans (le_max_right _ _)).trans (le_max_right _ _))
    rw [Real.dist_eq] at hd; linarith [abs_sub_le_iff.mp hd.le]
  have h_err :=
    hN₁ j ((((le_max_left _ _).trans (le_max_right _ _)).trans (le_max_right _ _)).trans hnj)
  have h_err_nn : 0 ≤ 1 - (1 - S M ω / S j ω) ^ 2 := by
    have h0 : 0 ≤ S M ω / S j ω := div_nonneg (Finset.sum_nonneg fun k _ ↦ hω_Snn k) hSj_pos.le
    have hlt1 : S M ω / S j ω ≤ 1 := (div_le_one hSj_pos).mpr ((le_max_right 0 _).trans hSj_gt.le)
    nlinarith
  have h1 := mul_le_mul_of_nonneg_left ((div_le_one hVj_pos).mpr (hω_cs j)) h_err_nn
  have hε_add : ε + ε = (2 : ℝ)⁻¹ ^ ℓ := by dsimp only [ε]; rw [pow_succ']; ring
  change condSetProb m μ (U n) ω + (2 : ℝ)⁻¹ ^ ℓ ≥ S j ω ^ 2 / V j ω; linarith

end ConditionalChungErdosAndQuantitative

section ProductBernoulliWitness

private lemma bernoulli_true_real (r : unitInterval) :
    (bernoulliMeasure true false r).real {true} = (r : ℝ) :=
  bernoulliMeasure_real_apply_of_mem_of_notMem r (measurableSet_singleton true)
    (Set.mem_singleton true) (by decide)

private lemma infinitePi_bernoulli_eval_true_real (q : unitInterval) (n : ℕ) :
    (Measure.infinitePi (fun _ : ℕ ↦ bernoulliMeasure true false q)).real
      {x : ℕ → Bool | x n = true} = (q : ℝ) := by
  rw [show {x : ℕ → Bool | x n = true} = (fun x : ℕ → Bool ↦ x n) ⁻¹' {true} from rfl,
    measureReal_def, ← Measure.map_apply (measurable_pi_apply n) (measurableSet_singleton true),
    Measure.infinitePi_map_eval, ← measureReal_def, bernoulli_true_real]

private lemma condSetProb_comap_fst_prod_singleton {β : Type*} [MeasurableSpace β]
    (μ₁ : Measure Bool) [IsFiniteMeasure μ₁] (μ₂ : Measure β) [IsProbabilityMeasure μ₂]
    {T : Set β} (hT : MeasurableSet T) :
    condSetProb (MeasurableSpace.comap Prod.fst inferInstance) (μ₁.prod μ₂)
      (({true} : Set Bool) ×ˢ T) =ᵐ[μ₁.prod μ₂] fun ω ↦ if ω.1 then μ₂.real T else 0 := by
  let instProd : MeasurableSpace (Bool × β) := Prod.instMeasurableSpace
  let m : MeasurableSpace (Bool × β) := MeasurableSpace.comap Prod.fst inferInstance
  let E : Set (Bool × β) := ({true} : Set Bool) ×ˢ T
  let g : Bool × β → ℝ := fun ω ↦ if ω.1 then μ₂.real T else 0
  have hE : @MeasurableSet (Bool × β) instProd E := (measurableSet_singleton true).prod hT
  have hm : m ≤ instProd := measurable_fst.comap_le
  have hg_sm : StronglyMeasurable[m] g := (Measurable.comp (f := Prod.fst)
    (g := fun b : Bool ↦ if b then μ₂.real T else 0) measurable_from_top
    (Measurable.of_comap_le le_rfl)).stronglyMeasurable
  have hg_int : Integrable g (μ₁.prod μ₂) := Integrable.of_mem_Icc (min 0 (μ₂.real T))
    (max 0 (μ₂.real T)) (hg_sm.mono hm).aestronglyMeasurable.aemeasurable
    (ae_of_all _ fun ω ↦ by by_cases h : ω.1 <;> simp [g, h])
  refine (ae_eq_condExp_of_forall_setIntegral_eq hm ((integrable_const (1 : ℝ)).indicator hE)
    (fun _ _ _ ↦ hg_int.integrableOn) (fun S hS _ ↦ ?_) hg_sm.aestronglyMeasurable).symm
  rcases hS with ⟨B, hB, rfl⟩
  have hg_ind : Set.indicator (B ×ˢ Set.univ) g =
      Set.indicator ((B ∩ {true}) ×ˢ Set.univ) (fun _ ↦ μ₂.real T) := by
    ext ω; dsimp only [Set.indicator, g]; split_ifs <;> simp_all
  have hlhs : ∫ ω in B ×ˢ Set.univ, g ω ∂μ₁.prod μ₂ = μ₁.real (B ∩ {true}) * μ₂.real T := by
    rw [← integral_indicator (hB.prod MeasurableSet.univ), hg_ind,
      integral_indicator ((hB.inter (measurableSet_singleton true)).prod MeasurableSet.univ),
      setIntegral_const, smul_eq_mul, measureReal_def, Measure.prod_prod, measure_univ, mul_one,
      ← measureReal_def]
  have hrhs : ∫ ω in B ×ˢ Set.univ, E.indicator (fun _ ↦ (1 : ℝ)) ω ∂μ₁.prod μ₂ =
      μ₁.real (B ∩ {true}) * μ₂.real T := by
    rw [setIntegral_indicator hE, setIntegral_const, smul_eq_mul, mul_one,
      show (B ×ˢ Set.univ) ∩ E = (B ∩ {true}) ×ˢ T by ext ω; simp [E, and_assoc, and_left_comm],
      measureReal_def, Measure.prod_prod, ENNReal.toReal_mul, ← measureReal_def, ← measureReal_def]
  change ∫ ω in Prod.fst ⁻¹' B, g ω ∂μ₁.prod μ₂ =
    ∫ ω in Prod.fst ⁻¹' B, E.indicator (fun _ ↦ (1 : ℝ)) ω ∂μ₁.prod μ₂
  rw [show (Prod.fst : Bool × β → Bool) ⁻¹' B = B ×ˢ Set.univ by ext ω; simp, hlhs, hrhs]

private lemma iIndepSet_infinitePi_eval_true (q : unitInterval) :
    iIndepSet (fun n : ℕ ↦ {x : ℕ → Bool | x n = true})
      (Measure.infinitePi (fun _ : ℕ ↦ bernoulliMeasure true false q)) := by
  classical
  have hfun := iIndepFun_infinitePi (P := fun _ : ℕ ↦ bernoulliMeasure true false q)
    (X := fun _ (b : Bool) ↦ b) (fun _ ↦ measurable_id)
  rw [iIndepSet_iff]; intro S f hf
  have h_ex : ∀ i ∈ S, ∃ s : Set Bool, MeasurableSet s ∧ f i = (fun x : ℕ → Bool ↦ x i) ⁻¹' s := by
    intro i hi; rcases measurableSet_generateFrom_singleton_iff.mp (hf i hi) with h | h | h | h
    · exact ⟨∅, MeasurableSet.empty, h⟩
    · exact ⟨{true}, measurableSet_singleton true, h⟩
    · exact ⟨{true}ᶜ, (measurableSet_singleton true).compl, h⟩
    · exact ⟨Set.univ, MeasurableSet.univ, h⟩
  choose s hs hfeq using h_ex
  let s' (i : ℕ) : Set Bool := if hi : i ∈ S then s i hi else Set.univ
  have h1 : (⋂ i ∈ S, f i) = ⋂ i ∈ S, (fun x : ℕ → Bool ↦ x i) ⁻¹' s' i :=
    Set.iInter₂_congr fun i hi ↦ by simp only [s', hi, ↓reduceDIte, hfeq i hi]
  have h2 : (∏ i ∈ S, (Measure.infinitePi (fun _ : ℕ ↦ bernoulliMeasure true false q)) (f i)) =
      ∏ i ∈ S, (Measure.infinitePi (fun _ : ℕ ↦ bernoulliMeasure true false q))
        ((fun x : ℕ → Bool ↦ x i) ⁻¹' s' i) :=
    Finset.prod_congr rfl fun i hi ↦ by simp only [s', hi, ↓reduceDIte, hfeq i hi]
  rw [h1, h2]; exact hfun.measure_inter_preimage_eq_mul S fun i hi ↦ by
    simp only [s', hi, ↓reduceDIte]; exact hs i hi

private lemma prod_bernoulli_essInf_gap (p q : unitInterval) (hp0 : 0 < (p : ℝ))
    (hq0 : 0 < (q : ℝ)) (hq1 : (q : ℝ) < 1) :
    let μ_fst : Measure Bool := bernoulliMeasure true false p
    let μ_snd : Measure (ℕ → Bool) := Measure.infinitePi (fun _ : ℕ ↦ bernoulliMeasure true false q)
    let μ : Measure (Bool × (ℕ → Bool)) := μ_fst.prod μ_snd
    let X : Bool × (ℕ → Bool) → ℕ := fun ω ↦ if ω.1 then (if ω.2 0 then 0 else 1) else 2
    (condEssInf (MeasurableSpace.comap Prod.fst inferInstance) μ X =ᵐ[μ]
        fun ω ↦ if ω.1 then 0 else 2) ∧
      0 < μ.real {ω | condEssInf (MeasurableSpace.comap Prod.fst inferInstance) μ X ω < X ω} := by
  intro μ_fst μ_snd μ X
  have hm0 : MeasurableSet ({x : ℕ → Bool | x 0 = true}) :=
    (measurableSet_singleton true).preimage (measurable_pi_apply 0)
  have hX0 : condSetProb (MeasurableSpace.comap Prod.fst inferInstance) μ {ω' | X ω' ≤ 0} =ᵐ[μ]
      fun ω ↦ if ω.1 then (q : ℝ) else 0 := by
    rw [show {ω' : Bool × (ℕ → Bool) | X ω' ≤ 0} = ({true} : Set Bool) ×ˢ {x | x 0 = true} by
      ext ω; by_cases h1 : ω.1 <;> by_cases h2 : ω.2 0 <;> simp [X, h1, h2]]
    filter_upwards [condSetProb_comap_fst_prod_singleton μ_fst μ_snd hm0] with ω hω
    simpa [μ_snd, infinitePi_bernoulli_eval_true_real q 0] using hω
  have hX1 : condSetProb (MeasurableSpace.comap Prod.fst inferInstance) μ {ω' | X ω' ≤ 1} =ᵐ[μ]
      fun ω ↦ if ω.1 then (1 : ℝ) else 0 := by
    rw [show {ω' : Bool × (ℕ → Bool) | X ω' ≤ 1} = ({true} : Set Bool) ×ˢ Set.univ by
      ext ω; by_cases h1 : ω.1 <;> by_cases h2 : ω.2 0 <;> simp [X, h1, h2]]
    simpa using condSetProb_comap_fst_prod_singleton μ_fst μ_snd MeasurableSet.univ
  have hX2 : condSetProb (MeasurableSpace.comap Prod.fst inferInstance) μ {ω' | X ω' ≤ 2} = 1 := by
    rw [show {ω' : Bool × (ℕ → Bool) | X ω' ≤ 2} = Set.univ by
      ext ω; by_cases h1 : ω.1 <;> by_cases h2 : ω.2 0 <;> simp [X, h1, h2]]
    exact condSetProb_univ measurable_fst.comap_le
  have h_essInf : condEssInf (MeasurableSpace.comap Prod.fst inferInstance) μ X =ᵐ[μ]
      fun ω ↦ if ω.1 then 0 else 2 := by
    filter_upwards [hX0, hX1] with ω h0 h1
    have hpos2 : 0 < condSetProb (MeasurableSpace.comap Prod.fst inferInstance) μ
        {ω' | X ω' ≤ 2} ω := by rw [hX2]; exact zero_lt_one
    rw [condEssInf_def]; by_cases hb : ω.1
    · simp only [hb, ↓reduceIte] at h0 ⊢; refine le_antisymm (Nat.sInf_le ?_) (Nat.zero_le _)
      change 0 < condSetProb _ μ {ω' | X ω' ≤ 0} ω; rw [h0]; exact hq0
    · simp only [hb, Bool.false_eq_true, ↓reduceIte] at h0 h1 ⊢
      refine le_antisymm (Nat.sInf_le hpos2) (by
        by_contra hlt
        have hm := Nat.sInf_mem (⟨2, hpos2⟩ :
          ({k : ℕ | 0 < condSetProb _ μ {ω' | X ω' ≤ k} ω}).Nonempty)
        change 0 < condSetProb _ μ {ω' | X ω' ≤ condEssInf _ μ X ω} ω at hm
        have hlt2 : condEssInf (MeasurableSpace.comap Prod.fst inferInstance) μ X ω < 2 :=
          not_le.mp hlt
        rcases (by omega : condEssInf (MeasurableSpace.comap Prod.fst inferInstance) μ X ω = 0 ∨
            condEssInf (MeasurableSpace.comap Prod.fst inferInstance) μ X ω = 1) with hk | hk <;>
          rw [hk] at hm <;> [rw [h0] at hm; rw [h1] at hm] <;> exact lt_irrefl 0 hm)
  refine ⟨h_essInf, ?_⟩
  let G : Set (Bool × (ℕ → Bool)) := ({true} : Set Bool) ×ˢ {x : ℕ → Bool | x 0 = false}
  have h_snd : μ_snd.real {x : ℕ → Bool | x 0 = false} = 1 - (q : ℝ) := by
    rw [show {x : ℕ → Bool | x 0 = false} = (fun x : ℕ → Bool ↦ x 0) ⁻¹' {false} from rfl,
      measureReal_def, ← Measure.map_apply (measurable_pi_apply 0) (measurableSet_singleton false),
      Measure.infinitePi_map_eval, ← measureReal_def,
      bernoulliMeasure_real_apply_of_notMem_of_mem q (measurableSet_singleton false) (by decide)
        (Set.mem_singleton false)]
  have hG : μ.real G = (p : ℝ) * (1 - (q : ℝ)) := by
    rw [measureReal_def, Measure.prod_prod, ENNReal.toReal_mul, ← measureReal_def,
      ← measureReal_def, bernoulli_true_real p, h_snd]
  exact (hG ▸ mul_pos hp0 (sub_pos.mpr hq1)).trans_le (ENNReal.toReal_mono (measure_ne_top μ _)
    (measure_mono_ae (h_essInf.mono fun ω hω ⟨h1, h2⟩ ↦ by
      simp only [Set.mem_singleton_iff, Set.mem_ofPred_eq] at h1 h2
      change condEssInf (MeasurableSpace.comap Prod.fst inferInstance) μ X ω < X ω
      rw [hω, show X ω = 1 by simp [X, h1, h2]]; simp [h1])))

/-- Non-vacuity and separation witness on `Bool × (ℕ → Bool)` with product measure
`(bernoulliMeasure true false p).prod (Measure.infinitePi (fun _ ↦ bernoulliMeasure true false q))`
and strict sub-$\sigma$-algebra `MeasurableSpace.comap Prod.fst inferInstance`. -/
theorem exists_prod_bernoulli_condSetProb_separation (p q : unitInterval)
    (hp0 : 0 < (p : ℝ)) (hp1 : (p : ℝ) < 1) (hq0 : 0 < (q : ℝ)) (hq1 : (q : ℝ) < 1) :
    let μ_fst : Measure Bool := bernoulliMeasure true false p
    let μ_snd : Measure (ℕ → Bool) := Measure.infinitePi (fun _ : ℕ ↦ bernoulliMeasure true false q)
    let μ : Measure (Bool × (ℕ → Bool)) := μ_fst.prod μ_snd
    let A : ℕ → Set (Bool × (ℕ → Bool)) := fun n ↦ {ω | ω.1 = true ∧ ω.2 n = true}
    let X : Bool × (ℕ → Bool) → ℕ := fun ω ↦ if ω.1 then (if ω.2 0 then 0 else 1) else 2
    MeasurableSpace.comap (Prod.fst : Bool × (ℕ → Bool) → Bool) inferInstance <
        Prod.instMeasurableSpace ∧
      (∀ n, MeasurableSet (A n)) ∧ Measurable X ∧
      (∀ n, condSetProb (MeasurableSpace.comap Prod.fst inferInstance) μ (A n) =ᵐ[μ]
        fun ω ↦ if ω.1 then (q : ℝ) else 0) ∧
      IsCondIndepEventFamily (MeasurableSpace.comap Prod.fst inferInstance) μ A ∧
      ¬ IndepSet (A 0) (A 1) μ ∧
      condSetProb (MeasurableSpace.comap Prod.fst inferInstance) μ (limsup A atTop) =ᵐ[μ]
        (fun ω ↦ if ω.1 then 1 else 0) ∧
      μ.real (limsup A atTop) = (p : ℝ) ∧
      condEssInf (MeasurableSpace.comap Prod.fst inferInstance) μ X =ᵐ[μ]
        (fun ω ↦ if ω.1 then 0 else 2) ∧
      0 < μ.real {ω | condEssInf (MeasurableSpace.comap Prod.fst inferInstance) μ X ω < X ω} := by
  intro μ_fst μ_snd μ A X
  have hA_eq : ∀ n, A n = ({true} : Set Bool) ×ˢ {x : ℕ → Bool | x n = true} := fun n ↦ by
    ext ω; simp [A]
  have h_em : ∀ n, MeasurableSet ({x : ℕ → Bool | x n = true}) := fun n ↦
    (measurableSet_singleton true).preimage (measurable_pi_apply n)
  have hA_m : ∀ n, MeasurableSet (A n) := fun n ↦
    (hA_eq n) ▸ (measurableSet_singleton true).prod (h_em n)
  have hX_m : Measurable X := Measurable.ite (measurable_fst (measurableSet_singleton true))
    (Measurable.ite (measurable_snd (h_em 0)) measurable_const measurable_const) measurable_const
  have hm_lt : MeasurableSpace.comap (Prod.fst : Bool × (ℕ → Bool) → Bool) inferInstance <
      Prod.instMeasurableSpace := by
    refine lt_of_le_of_ne measurable_fst.comap_le fun heq ↦ ?_
    rcases (heq.symm ▸ hA_m 0) with ⟨B, _, hB⟩
    have ht1 : (true, fun _ : ℕ ↦ true) ∈ Prod.fst ⁻¹' B := by rw [hB]; simp [A]
    have ht2 : (true, fun _ : ℕ ↦ false) ∈ Prod.fst ⁻¹' B := ht1; rw [hB] at ht2; simp [A] at ht2
  have h_ce_An : ∀ n, condSetProb (MeasurableSpace.comap Prod.fst inferInstance) μ (A n) =ᵐ[μ]
      fun ω ↦ if ω.1 then (q : ℝ) else 0 := fun n ↦ by
    rw [hA_eq n]; filter_upwards [condSetProb_comap_fst_prod_singleton μ_fst μ_snd (h_em n)]
      with ω hω; simpa [μ_snd, infinitePi_bernoulli_eval_true_real q n] using hω
  have h_pi : ∀ S : Finset ℕ, μ_snd.real (Set.pi (S : Set ℕ) fun _ ↦ ({true} : Set Bool)) =
      (q : ℝ) ^ S.card := fun S ↦ by
    rw [measureReal_def, Measure.infinitePi_pi _ fun _ _ ↦ measurableSet_singleton true,
      ENNReal.toReal_prod, Finset.prod_congr rfl fun _ _ ↦ show
        (bernoulliMeasure true false q {true}).toReal = (q : ℝ) from by
          rw [← measureReal_def, bernoulli_true_real q], Finset.prod_const]
  have h_pr : ∀ T : Set (ℕ → Bool), μ.real (({true} : Set Bool) ×ˢ T) = (p : ℝ) * μ_snd.real T :=
    fun T ↦ by rw [measureReal_def, Measure.prod_prod, ENNReal.toReal_mul, ← measureReal_def,
      ← measureReal_def, bernoulli_true_real p]
  have h_ind : IsCondIndepEventFamily (MeasurableSpace.comap Prod.fst inferInstance) μ A := by
    intro S; by_cases hS : S = ∅
    · subst hS; simpa using EventuallyEq.of_eq (condSetProb_univ (μ := μ) measurable_fst.comap_le)
    · obtain ⟨i₀, hi₀⟩ := Finset.ne_empty_iff_nonempty.mp hS
      have h_lhs := condSetProb_comap_fst_prod_singleton μ_fst μ_snd
        (MeasurableSet.pi (Finset.countable_toSet S) fun _ _ ↦ measurableSet_singleton true)
      rw [← show (⋂ i ∈ S, A i) = ({true} : Set Bool) ×ˢ Set.pi (S : Set ℕ) (fun _ ↦ {true}) by
        ext ω; simp only [A, Set.mem_iInter, Finset.mem_coe, Set.mem_prod, Set.mem_singleton_iff,
          Set.mem_pi, Set.mem_ofPred_eq]; exact ⟨fun h ↦ ⟨(h i₀ hi₀).1, fun i hi ↦ (h i hi).2⟩,
            fun ⟨h1, h2⟩ i hi ↦ ⟨h1, h2 i hi⟩⟩] at h_lhs
      have h_rhs :
          (∏ i ∈ S, condSetProb (MeasurableSpace.comap Prod.fst inferInstance) μ (A i)) =ᵐ[μ]
            fun ω ↦ if ω.1 then (q : ℝ) ^ S.card else 0 := by
        filter_upwards [(ae_ball_iff (Finset.countable_toSet S)).mpr fun i _ ↦ h_ce_An i]
          with ω hω; rw [Finset.prod_apply, Finset.prod_congr rfl hω]; by_cases h1 : ω.1
        · simp only [h1, ↓reduceIte, Finset.prod_const]
        · simp only [h1, Bool.false_eq_true, ↓reduceIte, Finset.prod_const]
          rw [zero_pow (Finset.card_ne_zero.mpr ⟨i₀, hi₀⟩)]
      exact h_lhs.trans (by rw [h_pi S]; exact h_rhs.symm)
  have h_not : ¬ IndepSet (A 0) (A 1) μ := fun hind ↦ by
    have hre := congrArg ENNReal.toReal ((IndepSet_iff _ _ μ).mp hind (A 0) (A 1)
      (MeasurableSpace.measurableSet_generateFrom rfl)
      (MeasurableSpace.measurableSet_generateFrom rfl))
    have hi01 : A 0 ∩ A 1 = ({true} : Set Bool) ×ˢ Set.pi ({0, 1} : Finset ℕ) fun _ ↦ {true} := by
      ext ω; simp only [A, Set.mem_inter_iff, Set.mem_prod, Set.mem_singleton_iff, Set.mem_pi,
        Finset.mem_coe, Finset.mem_insert, Finset.mem_singleton, Set.mem_ofPred_eq]
      exact ⟨fun ⟨⟨h1, h2⟩, _, h3⟩ ↦ ⟨h1, fun i hi ↦ by rcases hi with rfl | rfl <;> assumption⟩,
        fun ⟨h1, h2⟩ ↦ ⟨⟨h1, h2 0 (by simp)⟩, h1, h2 1 (by simp)⟩⟩
    rw [ENNReal.toReal_mul, ← measureReal_def, ← measureReal_def, ← measureReal_def,
      show μ.real (A 0 ∩ A 1) = (p : ℝ) * (q : ℝ) ^ 2 by
        rw [hi01, h_pr, h_pi {0, 1}, show ({0, 1} : Finset ℕ).card = 2 from rfl],
      show μ.real (A 0) = (p : ℝ) * (q : ℝ) by
        rw [hA_eq 0, h_pr, infinitePi_bernoulli_eval_true_real q 0],
      show μ.real (A 1) = (p : ℝ) * (q : ℝ) by
        rw [hA_eq 1, h_pr, infinitePi_bernoulli_eval_true_real q 1]] at hre
    exact (mul_pos (mul_pos hp0 (sub_pos.mpr hp1)) (sq_pos_of_pos hq0)).ne'
      (by linarith : (p : ℝ) * (1 - (p : ℝ)) * (q : ℝ) ^ 2 = 0)
  let E : ℕ → Set (ℕ → Bool) := fun n ↦ {x : ℕ → Bool | x n = true}
  have hEe : ∀ n, μ_snd (E n) = ENNReal.ofReal (q : ℝ) := fun n ↦ by
    rw [← ofReal_measureReal (h := measure_ne_top μ_snd _), infinitePi_bernoulli_eval_true_real q n]
  have hE_div : (∑' n, μ_snd (E n)) = ∞ := by
    rw [tsum_congr hEe]
    exact ENNReal.tsum_const_eq_top_of_ne_zero (ENNReal.ofReal_pos.mpr hq0).ne'
  have hT_r : μ_snd.real (limsup E atTop) = 1 := by
    rw [measureReal_def, measure_limsup_eq_one (s := E) h_em (iIndepSet_infinitePi_eval_true q)
      hE_div, ENNReal.toReal_one]
  have h_lim_eq : limsup A atTop = ({true} : Set Bool) ×ˢ limsup E atTop := by
    ext ω; simp only [mem_limsup_iff_frequently_mem, Filter.frequently_atTop, A, E, Set.mem_prod,
      Set.mem_singleton_iff, Set.mem_ofPred_eq]
    exact ⟨fun h ↦ ⟨(h 0).choose_spec.2.1, fun n ↦ let ⟨m, hm, _, hm2⟩ := h n; ⟨m, hm, hm2⟩⟩,
      fun ⟨h1, h2⟩ n ↦ let ⟨m, hm, hm2⟩ := h2 n; ⟨m, hm, h1, hm2⟩⟩
  have hT_meas : MeasurableSet (limsup E atTop) := by
    rw [limsup_eq_iInf_iSup_of_nat]
    exact MeasurableSet.iInter fun _ ↦ MeasurableSet.iUnion fun n ↦
      MeasurableSet.iUnion fun (_ : _ ≤ n) ↦ h_em n
  have h_ce_lim :
      condSetProb (MeasurableSpace.comap Prod.fst inferInstance) μ (limsup A atTop) =ᵐ[μ]
        fun ω ↦ if ω.1 then 1 else 0 := by
    rw [h_lim_eq]; simpa [hT_r] using condSetProb_comap_fst_prod_singleton μ_fst μ_snd hT_meas
  obtain ⟨h_essInf, h_gap⟩ := prod_bernoulli_essInf_gap p q hp0 hq0 hq1
  exact ⟨hm_lt, hA_m, hX_m, h_ce_An, h_ind, h_not, h_ce_lim,
    by rw [h_lim_eq, h_pr, hT_r, mul_one], h_essInf, h_gap⟩

end ProductBernoulliWitness

end ProbabilityTheory

end
