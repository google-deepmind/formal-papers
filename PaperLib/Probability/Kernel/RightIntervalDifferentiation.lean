module

public import Mathlib.Probability.Kernel.CondDistrib
import Mathlib.MeasureTheory.Constructions.BorelSpace.Order
import Mathlib.MeasureTheory.Function.ContinuousMapDense
import Mathlib.MeasureTheory.Measure.Regular

/-!
# Right-Interval Differentiation of Finite Borel Measures and Conditional Distributions

This module develops one-dimensional right-interval (`Set.Ico y (y + t)` as $t \downarrow 0$)
Lebesgue differentiation for arbitrary finite Borel measures on $\mathbb{R}$, together with
positive-ray support sets and a disintegration bridge to `ProbabilityTheory.condDistrib`:
1. Positive-ray support sets `ProbabilityTheory.posSupport` and `ProbabilityTheory.rightPosSupport`,
   their Borel measurability, inclusion `rightPosSupport μ ⊆ posSupport μ`, and the full-measure
   property `μ (Set.Ioi 0 \ rightPosSupport μ) = 0`, deduced from the full-line right-interval
   support `MeasureTheory.rightIcoSupport`.
2. A finite Besicovitch 2-coloring covering lemma for open intervals on $\mathbb{R}$
   (`MeasureTheory.exists_two_disjoint_subfamilies_Ioo`), exact pointwise differentiation at atoms
   of $\mu$ (`MeasureTheory.tendsto_setIntegral_Ico_div_measureReal_of_pos_singleton`), and a
   weak-$(1, 1)$ maximal inequality for half-open right intervals `Set.Ico y (y + t)`
   (`MeasureTheory.measure_Ico_maximal_gt_le`) proved via compact approximation and left-endpoint
   open interval fattening.
3. The 1D right-interval Lebesgue differentiation theorem
   `MeasureTheory.ae_tendsto_setIntegral_Ico_div_measureReal` for any finite Borel measure $\mu$ on
   $\mathbb{R}$ and any $f \in L^1(\mu)$, together with Lebesgue density points for
   `Set.Ico y (y + t)` (`MeasureTheory.ae_tendsto_measureReal_inter_Ico_div`).
4. Disintegration along `ProbabilityTheory.condDistrib` bridging right-interval empirical
   conditional ratios to the regular conditional distribution kernel
   (`ProbabilityTheory.ae_tendsto_condRatio_eq_condDistrib`,
   `ProbabilityTheory.ae_tendsto_condTailRatio_eq_condDistrib_Ioi`, and
   `ProbabilityTheory.ae_restrict_Ioi_mem_rightPosSupport_and_tendsto_condTailRatio`).

## Main declarations

- `ProbabilityTheory.posSupport`, `ProbabilityTheory.posSupport_def`,
  `ProbabilityTheory.mem_posSupport_iff`, `ProbabilityTheory.measurableSet_posSupport`: positive
  topological support $\{y > 0 : \forall \delta > 0,\ \mu((y - \delta, y + \delta)) > 0\}$.
- `ProbabilityTheory.rightPosSupport`, `ProbabilityTheory.rightPosSupport_def`,
  `ProbabilityTheory.mem_rightPosSupport_iff`,
  `ProbabilityTheory.rightPosSupport_subset_posSupport`,
  `ProbabilityTheory.measurableSet_rightPosSupport`,
  `ProbabilityTheory.measure_Ioi_diff_rightPosSupport_eq_zero`,
  `ProbabilityTheory.ae_restrict_Ioi_mem_rightPosSupport`,
  `ProbabilityTheory.measureReal_Ico_pos_of_mem_rightPosSupport`: positive right-interval support
  and full-measure property on $(0, \infty)$.
- `MeasureTheory.rightIcoSupport`, `MeasureTheory.rightIcoSupport_def`,
  `MeasureTheory.mem_rightIcoSupport_iff`, `MeasureTheory.measurableSet_rightIcoSupport`,
  `MeasureTheory.measure_compl_rightIcoSupport_eq_zero`, `MeasureTheory.ae_mem_rightIcoSupport`:
  full-line right-interval support $\{y \in \mathbb{R} : \forall t > 0,\ \mu([y, y + t)) > 0\}$.
- `MeasureTheory.exists_two_disjoint_subfamilies_Ioo`: finite 1D Besicovitch 2-coloring covering
  lemma for open intervals.
- `MeasureTheory.tendsto_measureReal_Ioo_sub_left`,
  `MeasureTheory.tendsto_setIntegral_Ico_div_measureReal_of_pos_singleton`,
  `MeasureTheory.measure_Ico_maximal_gt_le`,
  `MeasureTheory.ae_tendsto_setIntegral_Ico_div_measureReal`,
  `MeasureTheory.ae_tendsto_setIntegral_Ico_div_measureReal_of_bounded`,
  `MeasureTheory.ae_tendsto_measureReal_inter_Ico_div`: left-endpoint continuity, exact atom
  limit, weak-$(1, 1)$ maximal inequality, right-interval Lebesgue differentiation, and density
  points for arbitrary finite Borel measures on $\mathbb{R}$.
- `ProbabilityTheory.setIntegral_condDistrib_Ico_eq_measureReal`,
  `ProbabilityTheory.ae_tendsto_condRatio_eq_condDistrib`,
  `ProbabilityTheory.ae_tendsto_condTailRatio_eq_condDistrib_Ioi`,
  `ProbabilityTheory.ae_restrict_Ioi_mem_rightPosSupport_and_tendsto_condTailRatio`,
  `ProbabilityTheory.exists_rightPosSupport_ssubset_posSupport`: bridges from right-interval
  ratios to `ProbabilityTheory.condDistrib` and strict-inclusion support witness.

## References

* Zhaolei Cui, Yuebao Wang, *A Breiman's theorem for conditional dependent random vector and its
  applications to risk theory*, arXiv:2404.17404 (2024) (source licensed under CC BY 4.0).
-/

public section

open MeasureTheory Set Filter
open scoped ENNReal Topology

namespace MeasureTheory

section RightIcoSupport

/-- The full-line right-interval support of a Borel measure $\mu$ on $\mathbb{R}$: all points
$y \in \mathbb{R}$ such that every right half-open interval $[y, y + t)$ ($t > 0$) has positive
$\mu$-measure. -/
@[expose] def rightIcoSupport (μ : Measure ℝ) : Set ℝ :=
  {y : ℝ | ∀ t > 0, 0 < μ (Set.Ico y (y + t))}

/-- Definitional expansion of `MeasureTheory.rightIcoSupport`. -/
lemma rightIcoSupport_def (μ : Measure ℝ) :
    rightIcoSupport μ = {y : ℝ | ∀ t > 0, 0 < μ (Set.Ico y (y + t))} := rfl

/-- Membership characterization for `MeasureTheory.rightIcoSupport`. -/
lemma mem_rightIcoSupport_iff {μ : Measure ℝ} {y : ℝ} :
    y ∈ rightIcoSupport μ ↔ ∀ t > 0, 0 < μ (Set.Ico y (y + t)) := Iff.rfl

private def nullLeftRay (μ : Measure ℝ) (r : ℚ) : Set ℝ :=
  {y : ℝ | y < (r : ℝ) ∧ μ (Set.Ico y (r : ℝ)) = 0}

private lemma nullLeftRay_upward {μ : Measure ℝ} {r : ℚ} {y z : ℝ}
    (hy : y ∈ nullLeftRay μ r) (hyz : y ≤ z) (hzr : z < (r : ℝ)) :
    z ∈ nullLeftRay μ r :=
  ⟨hzr, le_antisymm ((measure_mono (Ico_subset_Ico_left hyz)).trans hy.2.le) bot_le⟩

private lemma nullLeftRay_cases (μ : Measure ℝ) (r : ℚ) :
    (nullLeftRay μ r = ∅) ∨
      (∃ a : ℝ, nullLeftRay μ r = Ico a (r : ℝ) ∧ μ (Ico a (r : ℝ)) = 0) ∨
      (∃ a : ℝ, nullLeftRay μ r = Ioo a (r : ℝ) ∧
        ∃ y : ℕ → ℝ, (∀ n, y n ∈ nullLeftRay μ r) ∧
          Ioo a (r : ℝ) ⊆ ⋃ n, Ico (y n) (r : ℝ)) ∨
      (nullLeftRay μ r = Iio (r : ℝ) ∧
        ∃ y : ℕ → ℝ, (∀ n, y n ∈ nullLeftRay μ r) ∧
          Iio (r : ℝ) ⊆ ⋃ n, Ico (y n) (r : ℝ)) := by
  by_cases hne : (nullLeftRay μ r).Nonempty
  · by_cases hbdd : BddBelow (nullLeftRay μ r)
    · let a := sInf (nullLeftRay μ r)
      by_cases ha : a ∈ nullLeftRay μ r
      · refine Or.inr (Or.inl ⟨a, ?_, ha.2⟩)
        ext y
        refine ⟨fun hy ↦ ⟨csInf_le hbdd hy, hy.1⟩, fun hy ↦ nullLeftRay_upward ha hy.1 hy.2⟩
      · refine Or.inr (Or.inr (Or.inl ⟨a, ?_⟩))
        have hIoo : nullLeftRay μ r = Ioo a (r : ℝ) := by
          ext y
          refine ⟨fun hy ↦ ⟨lt_of_le_of_ne (csInf_le hbdd hy) (fun h ↦ ha (h ▸ hy)), hy.1⟩,
            fun hy ↦ ?_⟩
          obtain ⟨z, hz, hzy⟩ := exists_lt_of_csInf_lt hne hy.1
          exact nullLeftRay_upward hz hzy.le hy.2
        have hy_seq : ∀ n : ℕ, ∃ y ∈ nullLeftRay μ r, y < a + 1 / (n + 1 : ℝ) := by
          intro n
          exact exists_lt_of_csInf_lt hne (lt_add_of_pos_right a (by positivity))
        choose y hy_mem hy_lt using hy_seq
        refine ⟨hIoo, y, hy_mem, fun z hz ↦ ?_⟩
        obtain ⟨n, hn⟩ := exists_nat_one_div_lt (sub_pos.mpr hz.1)
        refine mem_iUnion.mpr ⟨n, ?_, hz.2⟩
        linarith [hy_lt n]
    · refine Or.inr (Or.inr (Or.inr ⟨?_, ?_⟩))
      · ext y
        refine ⟨fun hy ↦ hy.1, fun hy ↦ ?_⟩
        rw [not_bddBelow_iff] at hbdd
        obtain ⟨z, hz, hzy⟩ := hbdd y
        exact nullLeftRay_upward hz hzy.le hy
      · have hy_seq : ∀ n : ℕ, ∃ y ∈ nullLeftRay μ r, y < -(n : ℝ) := by
          intro n
          rw [not_bddBelow_iff] at hbdd
          exact hbdd (-(n : ℝ))
        choose y hy_mem hy_lt using hy_seq
        refine ⟨y, hy_mem, fun z hz ↦ ?_⟩
        obtain ⟨n, hn⟩ := exists_nat_gt (-z)
        refine mem_iUnion.mpr ⟨n, ?_, hz⟩
        linarith [hy_lt n]
  · exact Or.inl (not_nonempty_iff_eq_empty.mp hne)

private lemma measurableSet_nullLeftRay (μ : Measure ℝ) (r : ℚ) :
    MeasurableSet (nullLeftRay μ r) := by
  rcases nullLeftRay_cases μ r with h0 | ⟨a, hIco, _⟩ | ⟨a, hIoo, _⟩ | ⟨hIio, _⟩
  · rw [h0]; exact MeasurableSet.empty
  · rw [hIco]; exact measurableSet_Ico
  · rw [hIoo]; exact measurableSet_Ioo
  · rw [hIio]; exact measurableSet_Iio

private lemma measure_nullLeftRay_eq_zero (μ : Measure ℝ) (r : ℚ) :
    μ (nullLeftRay μ r) = 0 := by
  rcases nullLeftRay_cases μ r with h0 | ⟨a, hIco, hμ⟩ | ⟨a, hIoo, y, hy, hsub⟩ |
    ⟨hIio, y, hy, hsub⟩
  · rw [h0, measure_empty]
  · rw [hIco, hμ]
  · rw [hIoo]
    exact measure_mono_null hsub (measure_iUnion_null fun n ↦ (hy n).2)
  · rw [hIio]
    exact measure_mono_null hsub (measure_iUnion_null fun n ↦ (hy n).2)

private lemma compl_rightIcoSupport_eq_iUnion (μ : Measure ℝ) :
    (rightIcoSupport μ)ᶜ = ⋃ r : ℚ, nullLeftRay μ r := by
  ext y
  simp only [mem_compl_iff, mem_rightIcoSupport_iff, mem_iUnion, nullLeftRay, mem_ofPred_eq]
  push Not
  refine ⟨fun ⟨t, ht, hμ⟩ ↦ ?_, fun ⟨r, hyr, hμ⟩ ↦ ⟨(r : ℝ) - y, sub_pos.mpr hyr, ?_⟩⟩
  · obtain ⟨r, hyr, hrt⟩ := exists_rat_btwn (lt_add_of_pos_right y ht)
    exact ⟨r, hyr, le_antisymm ((measure_mono (Ico_subset_Ico_right hrt.le)).trans hμ) bot_le⟩
  · simpa [add_sub_cancel] using hμ

/-- The right-interval support `MeasureTheory.rightIcoSupport μ` is Borel measurable for every
Borel measure $\mu$ on $\mathbb{R}$. -/
theorem measurableSet_rightIcoSupport (μ : Measure ℝ) : MeasurableSet (rightIcoSupport μ) := by
  rw [← MeasurableSet.compl_iff, compl_rightIcoSupport_eq_iUnion]
  exact MeasurableSet.iUnion (measurableSet_nullLeftRay μ)

/-- The complement of `MeasureTheory.rightIcoSupport μ` has $\mu$-measure zero for every Borel
measure $\mu$ on $\mathbb{R}$. -/
theorem measure_compl_rightIcoSupport_eq_zero (μ : Measure ℝ) :
    μ (rightIcoSupport μ)ᶜ = 0 := by
  rw [compl_rightIcoSupport_eq_iUnion]
  exact measure_iUnion_null (measure_nullLeftRay_eq_zero μ)

/-- Almost every point $y \in \mathbb{R}$ with respect to $\mu$ belongs to
`MeasureTheory.rightIcoSupport μ`, i.e. $\mu([y, y + t)) > 0$ for all $t > 0$. -/
theorem ae_mem_rightIcoSupport (μ : Measure ℝ) : ∀ᵐ y ∂μ, y ∈ rightIcoSupport μ := by
  rw [ae_iff]
  exact measure_compl_rightIcoSupport_eq_zero μ

end RightIcoSupport

end MeasureTheory

namespace ProbabilityTheory

section SupportSets

/-- The positive topological support of a Borel measure $\mu$ on $\mathbb{R}$: all $y > 0$
such that every symmetric open neighborhood $(y - \delta, y + \delta)$ ($\delta > 0$) has
positive $\mu$-measure. -/
@[expose] def posSupport (μ : Measure ℝ) : Set ℝ :=
  {y : ℝ | 0 < y ∧ ∀ δ > 0, 0 < μ (Set.Ioo (y - δ) (y + δ))}

/-- Definitional expansion of `ProbabilityTheory.posSupport`. -/
lemma posSupport_def (μ : Measure ℝ) :
    posSupport μ = {y : ℝ | 0 < y ∧ ∀ δ > 0, 0 < μ (Set.Ioo (y - δ) (y + δ))} := rfl

/-- Membership characterization for `ProbabilityTheory.posSupport`. -/
lemma mem_posSupport_iff {μ : Measure ℝ} {y : ℝ} :
    y ∈ posSupport μ ↔ 0 < y ∧ ∀ δ > 0, 0 < μ (Set.Ioo (y - δ) (y + δ)) := Iff.rfl

/-- The positive right-interval support of a Borel measure $\mu$ on $\mathbb{R}$: all $y > 0$
such that every right half-open interval $[y, y + t)$ ($t > 0$) has positive $\mu$-measure. -/
@[expose] def rightPosSupport (μ : Measure ℝ) : Set ℝ :=
  {y : ℝ | 0 < y ∧ ∀ t > 0, 0 < μ (Set.Ico y (y + t))}

/-- Definitional expansion of `ProbabilityTheory.rightPosSupport`. -/
lemma rightPosSupport_def (μ : Measure ℝ) :
    rightPosSupport μ = {y : ℝ | 0 < y ∧ ∀ t > 0, 0 < μ (Set.Ico y (y + t))} := rfl

/-- Membership characterization for `ProbabilityTheory.rightPosSupport`. -/
lemma mem_rightPosSupport_iff {μ : Measure ℝ} {y : ℝ} :
    y ∈ rightPosSupport μ ↔ 0 < y ∧ ∀ t > 0, 0 < μ (Set.Ico y (y + t)) := Iff.rfl

/-- The positive right-interval support is contained in the positive topological support. -/
theorem rightPosSupport_subset_posSupport (μ : Measure ℝ) :
    rightPosSupport μ ⊆ posSupport μ := by
  intro y hy
  refine ⟨hy.1, fun δ hδ ↦ ?_⟩
  refine lt_of_lt_of_le (hy.2 δ hδ) (measure_mono ?_)
  exact fun v hv ↦ ⟨by linarith [hv.1], hv.2⟩

/-- `ProbabilityTheory.posSupport μ` is Borel measurable for every Borel measure $\mu$ on
$\mathbb{R}$. -/
theorem measurableSet_posSupport (μ : Measure ℝ) : MeasurableSet (posSupport μ) := by
  have hclosed : IsClosed {y : ℝ | ∀ δ > 0, 0 < μ (Set.Ioo (y - δ) (y + δ))} := by
    rw [← isOpen_compl_iff, isOpen_iff_forall_mem_open]
    intro y hy
    simp only [mem_compl_iff, mem_ofPred_eq] at hy
    push Not at hy
    obtain ⟨δ, hδ, hμ⟩ := hy
    have hμ0 : μ (Set.Ioo (y - δ) (y + δ)) = 0 := le_antisymm hμ bot_le
    refine ⟨Set.Ioo (y - δ / 2) (y + δ / 2), fun z hz ↦ ?_, isOpen_Ioo,
      ⟨by linarith, by linarith⟩⟩
    simp only [mem_compl_iff, mem_ofPred_eq]
    push Not
    refine ⟨δ / 2, half_pos hδ, ?_⟩
    have hsub : Set.Ioo (z - δ / 2) (z + δ / 2) ⊆ Set.Ioo (y - δ) (y + δ) :=
      fun w hw ↦ ⟨by linarith [hz.1, hw.1], by linarith [hz.2, hw.2]⟩
    exact (measure_mono hsub).trans hμ0.le
  have heq : posSupport μ = Set.Ioi 0 ∩ {y : ℝ | ∀ δ > 0, 0 < μ (Set.Ioo (y - δ) (y + δ))} :=
    rfl
  rw [heq]
  exact measurableSet_Ioi.inter hclosed.measurableSet

/-- `ProbabilityTheory.rightPosSupport μ` is Borel measurable for every Borel measure $\mu$ on
$\mathbb{R}$. -/
theorem measurableSet_rightPosSupport (μ : Measure ℝ) : MeasurableSet (rightPosSupport μ) := by
  have heq : rightPosSupport μ = Set.Ioi 0 ∩ MeasureTheory.rightIcoSupport μ := rfl
  rw [heq]
  exact measurableSet_Ioi.inter (MeasureTheory.measurableSet_rightIcoSupport μ)

/-- For every Borel measure $\mu$ on $\mathbb{R}$, the complement of
`ProbabilityTheory.rightPosSupport μ` inside $(0, \infty)$ has $\mu$-measure zero. -/
theorem measure_Ioi_diff_rightPosSupport_eq_zero (μ : Measure ℝ) :
    μ (Set.Ioi 0 \ rightPosSupport μ) = 0 := by
  have hsub : Set.Ioi 0 \ rightPosSupport μ ⊆ (MeasureTheory.rightIcoSupport μ)ᶜ := by
    intro y hy
    simp only [Set.mem_sdiff, mem_Ioi, mem_rightPosSupport_iff, not_and] at hy
    exact hy.2 hy.1
  exact measure_mono_null hsub (MeasureTheory.measure_compl_rightIcoSupport_eq_zero μ)

/-- Almost every $y \in (0, \infty)$ with respect to $\mu|_{(0, \infty)}$ belongs to
`ProbabilityTheory.rightPosSupport μ`. -/
theorem ae_restrict_Ioi_mem_rightPosSupport (μ : Measure ℝ) :
    ∀ᵐ y ∂(μ.restrict (Set.Ioi 0)), y ∈ rightPosSupport μ := by
  rw [ae_restrict_iff' measurableSet_Ioi]
  have hnull : μ {y | y ∈ Set.Ioi 0 ∧ y ∉ rightPosSupport μ} = 0 :=
    measure_Ioi_diff_rightPosSupport_eq_zero μ
  filter_upwards [compl_mem_ae_iff.mpr hnull] with y hy hyIoi
  by_contra hnot
  exact hy ⟨hyIoi, hnot⟩

/-- For a finite Borel measure $\mu$ on $\mathbb{R}$ and $y \in \mathrm{rightPosSupport}(\mu)$,
every right half-open interval $[y, y + t)$ ($t > 0$) has strictly positive real measure. -/
theorem measureReal_Ico_pos_of_mem_rightPosSupport (μ : Measure ℝ) [IsFiniteMeasure μ]
    {y : ℝ} (hy : y ∈ rightPosSupport μ) {t : ℝ} (ht : 0 < t) :
    0 < μ.real (Set.Ico y (y + t)) :=
  ENNReal.toReal_pos ((hy.2 t ht).ne') (measure_ne_top μ _)

end SupportSets

end ProbabilityTheory

namespace MeasureTheory

section IntervalCovering

/-- Finite 1D Besicovitch 2-coloring covering lemma: any finite family of open intervals
$(a_i, b_i)$ indexed by $i \in s$ has two disjoint subcollections $s_0, s_1 \subseteq s$, each
consisting of pairwise disjoint open intervals, whose union equals $\bigcup_{i \in s} (a_i, b_i)$.
-/
theorem exists_two_disjoint_subfamilies_Ioo {ι : Type*} (s : Finset ι) (a b : ι → ℝ) :
    ∃ s₀ s₁ : Finset ι, s₀ ⊆ s ∧ s₁ ⊆ s ∧ Disjoint s₀ s₁ ∧
      (s₀ : Set ι).PairwiseDisjoint (fun i ↦ Set.Ioo (a i) (b i)) ∧
      (s₁ : Set ι).PairwiseDisjoint (fun i ↦ Set.Ioo (a i) (b i)) ∧
      (⋃ i ∈ s, Set.Ioo (a i) (b i)) =
        (⋃ i ∈ s₀, Set.Ioo (a i) (b i)) ∪ (⋃ i ∈ s₁, Set.Ioo (a i) (b i)) := by
  classical
  let U : Set ℝ := ⋃ i ∈ s, Set.Ioo (a i) (b i)
  let P : Finset (Finset ι) := s.powerset.filter (fun t ↦ U ⊆ ⋃ i ∈ t, Set.Ioo (a i) (b i))
  have hsP : s ∈ P := Finset.mem_filter.mpr ⟨Finset.mem_powerset_self s, Subset.rfl⟩
  obtain ⟨t, htP, htmin⟩ := Finset.exists_min_image P Finset.card ⟨s, hsP⟩
  have hts : t ⊆ s := Finset.mem_powerset.mp (Finset.mem_filter.mp htP).1
  have htU : U ⊆ ⋃ i ∈ t, Set.Ioo (a i) (b i) := (Finset.mem_filter.mp htP).2
  have ht_nonred : ∀ i ∈ t, ¬ (Set.Ioo (a i) (b i) ⊆ ⋃ j ∈ t.erase i, Set.Ioo (a j) (b j)) := by
    intro i hit hsub
    have herase_P : t.erase i ∈ P := by
      refine Finset.mem_filter.mpr ⟨Finset.mem_powerset.mpr ((Finset.erase_subset i t).trans hts),
        htU.trans (iUnion₂_subset fun j hj ↦ ?_)⟩
      by_cases hji : j = i
      · subst hji; exact hsub
      · exact subset_iUnion₂ (s := fun k _ ↦ Set.Ioo (a k) (b k)) j (Finset.mem_erase.mpr ⟨hji, hj⟩)
    have hcard : t.card ≤ (t.erase i).card := htmin (t.erase i) herase_P
    have hlt : (t.erase i).card < t.card := Finset.card_erase_lt_of_mem hit
    omega
  have ha_inj : Set.InjOn a t := by
    intro i hi j hj haij
    by_contra hne
    rcases le_total (b i) (b j) with hbij | hbji
    · refine ht_nonred i hi (fun x hx ↦ mem_iUnion₂.mpr ⟨j, Finset.mem_erase.mpr
        ⟨Ne.symm hne, hj⟩, haij ▸ hx.1, hx.2.trans_le hbij⟩)
    · refine ht_nonred j hj (fun x hx ↦ mem_iUnion₂.mpr ⟨i, Finset.mem_erase.mpr ⟨hne, hi⟩,
        haij.symm ▸ hx.1, hx.2.trans_le hbji⟩)
  let A : Finset ℝ := t.image a
  let k : ℕ := A.card
  let e : Fin k ≃o A := A.orderIsoOfFin rfl
  let f : Fin k → ι := fun m ↦ Classical.choose (Finset.mem_image.mp (e m).property)
  have hf_mem : ∀ m, f m ∈ t :=
    fun m ↦ (Classical.choose_spec (Finset.mem_image.mp (e m).property)).1
  have hf_a : ∀ m, a (f m) = (e m : ℝ) :=
    fun m ↦ (Classical.choose_spec (Finset.mem_image.mp (e m).property)).2
  have hf_inj : Function.Injective f := by
    intro m n hmn
    have he : (e m : ℝ) = (e n : ℝ) := by rw [← hf_a m, ← hf_a n, hmn]
    exact e.injective (Subtype.ext he)
  have hf_surj : ∀ i ∈ t, ∃ m, f m = i := by
    intro i hi
    have hai : a i ∈ A := Finset.mem_image_of_mem a hi
    obtain ⟨m, hm⟩ := e.surjective ⟨a i, hai⟩
    refine ⟨m, ha_inj (hf_mem m) hi ?_⟩
    rw [hf_a m, hm]
  have ha_mono : ∀ {m n : Fin k}, m < n → a (f m) < a (f n) := by
    intro m n hmn
    rw [hf_a m, hf_a n]
    exact e.strictMono hmn
  have hb_mono : ∀ {m n : Fin k}, m < n → b (f m) < b (f n) := by
    intro m n hmn
    by_contra hle
    push Not at hle
    have hne : f n ≠ f m := fun h ↦ hmn.ne (hf_inj h).symm
    refine ht_nonred (f n) (hf_mem n) (fun x hx ↦ ?_)
    exact mem_iUnion₂.mpr ⟨f m, Finset.mem_erase.mpr ⟨hne.symm, hf_mem m⟩,
      (ha_mono hmn).trans hx.1, hx.2.trans_le hle⟩
  have hdisj_step : ∀ {m n : Fin k}, m.val + 2 ≤ n.val → b (f m) ≤ a (f n) := by
    intro m n hmn
    by_contra hlt
    push Not at hlt
    have hk_lt : m.val + 1 < k := by omega
    let mid : Fin k := ⟨m.val + 1, hk_lt⟩
    have hm_mid : m < mid := Nat.lt_succ_self m.val
    have hmid_n : mid < n := hmn
    have hfm_ne : f m ≠ f mid := fun h ↦ hm_mid.ne (hf_inj h)
    have hfn_ne : f n ≠ f mid := fun h ↦ hmid_n.ne.symm (hf_inj h)
    refine ht_nonred (f mid) (hf_mem mid) (fun x hx ↦ ?_)
    rcases lt_or_ge x (b (f m)) with hxb | hbx
    · exact mem_iUnion₂.mpr ⟨f m, Finset.mem_erase.mpr ⟨hfm_ne, hf_mem m⟩,
        (ha_mono hm_mid).trans hx.1, hxb⟩
    · exact mem_iUnion₂.mpr ⟨f n, Finset.mem_erase.mpr ⟨hfn_ne, hf_mem n⟩,
        lt_of_lt_of_le hlt hbx, hx.2.trans (hb_mono hmid_n)⟩
  let I₀ : Finset (Fin k) := Finset.univ.filter (fun m : Fin k ↦ Even m.val)
  let I₁ : Finset (Fin k) := Finset.univ.filter (fun m : Fin k ↦ Odd m.val)
  let s₀ : Finset ι := I₀.image f
  let s₁ : Finset ι := I₁.image f
  have hs₀_sub : s₀ ⊆ s := by
    intro i hi
    obtain ⟨m, _, rfl⟩ := Finset.mem_image.mp hi
    exact hts (hf_mem m)
  have hs₁_sub : s₁ ⊆ s := by
    intro i hi
    obtain ⟨m, _, rfl⟩ := Finset.mem_image.mp hi
    exact hts (hf_mem m)
  have hs_disj : Disjoint s₀ s₁ := by
    rw [Finset.disjoint_left]
    intro i hi0 hi1
    obtain ⟨m, hm, rfl⟩ := Finset.mem_image.mp hi0
    obtain ⟨n, hn, hmn⟩ := Finset.mem_image.mp hi1
    have hmn' : m = n := hf_inj hmn.symm
    subst hmn'
    have hev : Even m.val := (Finset.mem_filter.mp hm).2
    have hod : Odd m.val := (Finset.mem_filter.mp hn).2
    exact (Nat.not_even_iff_odd.mpr hod) hev
  have hpair : ∀ (I : Finset (Fin k)),
      (∀ m ∈ I, ∀ n ∈ I, m ≠ n → m.val + 2 ≤ n.val ∨ n.val + 2 ≤ m.val) →
      ((I.image f : Finset ι) : Set ι).PairwiseDisjoint (fun i ↦ Set.Ioo (a i) (b i)) := by
    intro I hgap i hi j hj hij
    rw [Finset.mem_coe, Finset.mem_image] at hi hj
    obtain ⟨m, hm, rfl⟩ := hi
    obtain ⟨n, hn, rfl⟩ := hj
    have hmn : m ≠ n := fun h ↦ hij (congrArg f h)
    rw [Function.onFun, Set.disjoint_left]
    intro x hx1 hx2
    rcases hgap m hm n hn hmn with hgap1 | hgap2
    · exact absurd (hx1.2.trans_le (hdisj_step hgap1)) (not_lt_of_ge hx2.1.le)
    · exact absurd (hx2.2.trans_le (hdisj_step hgap2)) (not_lt_of_ge hx1.1.le)
  have hp₀ : (s₀ : Set ι).PairwiseDisjoint (fun i ↦ Set.Ioo (a i) (b i)) := by
    refine hpair I₀ fun m hm n hn hmn ↦ ?_
    obtain ⟨p, hp⟩ := (Finset.mem_filter.mp hm).2
    obtain ⟨q, hq⟩ := (Finset.mem_filter.mp hn).2
    have hne : m.val ≠ n.val := fun h ↦ hmn (Fin.ext h)
    omega
  have hp₁ : (s₁ : Set ι).PairwiseDisjoint (fun i ↦ Set.Ioo (a i) (b i)) := by
    refine hpair I₁ fun m hm n hn hmn ↦ ?_
    obtain ⟨p, hp⟩ := (Finset.mem_filter.mp hm).2
    obtain ⟨q, hq⟩ := (Finset.mem_filter.mp hn).2
    have hne : m.val ≠ n.val := fun h ↦ hmn (Fin.ext h)
    omega
  have hU_eq : U = (⋃ i ∈ s₀, Set.Ioo (a i) (b i)) ∪ (⋃ i ∈ s₁, Set.Ioo (a i) (b i)) := by
    refine Subset.antisymm ?_ ?_
    · refine htU.trans (iUnion₂_subset fun i hit ↦ ?_)
      obtain ⟨m, rfl⟩ := hf_surj i hit
      rcases Nat.even_or_odd m.val with hm0 | hm1
      · refine subset_union_of_subset_left ?_ _
        exact subset_iUnion₂ (s := fun k _ ↦ Set.Ioo (a k) (b k)) (f m)
          (Finset.mem_image_of_mem f (Finset.mem_filter.mpr ⟨Finset.mem_univ _, hm0⟩))
      · refine subset_union_of_subset_right ?_ _
        exact subset_iUnion₂ (s := fun k _ ↦ Set.Ioo (a k) (b k)) (f m)
          (Finset.mem_image_of_mem f (Finset.mem_filter.mpr ⟨Finset.mem_univ _, hm1⟩))
    · refine union_subset (iUnion₂_subset fun i hi ↦ ?_) (iUnion₂_subset fun i hi ↦ ?_)
      · exact subset_iUnion₂ (s := fun k _ ↦ Set.Ioo (a k) (b k)) i (hs₀_sub hi)
      · exact subset_iUnion₂ (s := fun k _ ↦ Set.Ioo (a k) (b k)) i (hs₁_sub hi)
  exact ⟨s₀, s₁, hs₀_sub, hs₁_sub, hs_disj, hp₀, hp₁, hU_eq⟩

end IntervalCovering

section RightIntervalDifferentiation

private lemma tendsto_measure_Ioo_sub_self_nhdsGT (μ : Measure ℝ) [IsFiniteMeasure μ]
    (y : ℝ) : Tendsto (fun δ : ℝ ↦ μ (Set.Ioo (y - δ) y)) (𝓝[>] (0 : ℝ)) (𝓝 0) := by
  have hseq : Tendsto (fun n : ℕ ↦ μ (Set.Ioo (y - 1 / (n + 1 : ℝ)) y)) atTop (𝓝 0) := by
    have hinter : ⋂ n : ℕ, Set.Ioo (y - 1 / (n + 1 : ℝ)) y = ∅ := by
      ext x
      simp only [mem_iInter, mem_Ioo, mem_empty_iff_false, iff_false]
      intro h
      obtain ⟨n, hn⟩ := exists_nat_one_div_lt (sub_pos.mpr (h 0).2)
      exact (lt_sub_iff_add_lt.mpr (by linarith)).not_ge (h n).1.le
    rw [← measure_empty (μ := μ), ← hinter]
    refine tendsto_measure_iInter_atTop (fun _ ↦ measurableSet_Ioo.nullMeasurableSet)
      (fun m n hmn ↦ Ioo_subset_Ioo_left ?_) ⟨0, measure_ne_top μ _⟩
    have hle : (1 : ℝ) / (n + 1 : ℝ) ≤ 1 / (m + 1 : ℝ) := by gcongr
    linarith
  rw [ENNReal.tendsto_nhds_zero]
  intro ε hε
  obtain ⟨n, hn⟩ := (ENNReal.tendsto_nhds_zero.mp hseq ε hε).exists
  filter_upwards [Ioo_mem_nhdsGT (by positivity : (0 : ℝ) < 1 / (n + 1 : ℝ))] with δ hδ
  exact (measure_mono (Ioo_subset_Ioo_left (by linarith [hδ.2]))).trans hn

/-- Left-endpoint continuity of finite Borel measures on `ℝ`: as $\delta \downarrow 0$,
$\mu((y - \delta, a)) \to \mu([y, a))$ in $\mathbb{R}_{\ge 0}^\infty$. -/
private lemma tendsto_measure_Ioo_sub_left (μ : Measure ℝ) [IsFiniteMeasure μ] (y a : ℝ) :
    Tendsto (fun δ : ℝ ↦ μ (Set.Ioo (y - δ) a)) (𝓝[>] (0 : ℝ)) (𝓝 (μ (Set.Ico y a))) := by
  have hle : ∀ δ : ℝ, 0 < δ → μ (Set.Ico y a) ≤ μ (Set.Ioo (y - δ) a) := fun δ hδ ↦
    measure_mono fun x hx ↦ ⟨by linarith [hx.1], hx.2⟩
  have hge : ∀ δ : ℝ, 0 < δ →
      μ (Set.Ioo (y - δ) a) ≤ μ (Set.Ico y a) + μ (Set.Ioo (y - δ) y) := by
    intro δ _
    refine (measure_mono fun x hx ↦ ?_).trans (measure_union_le _ _)
    by_cases hxy : x < y
    · exact Or.inr ⟨hx.1, hxy⟩
    · exact Or.inl ⟨not_lt.mp hxy, hx.2⟩
  have h_up : Tendsto (fun δ : ℝ ↦ μ (Set.Ico y a) + μ (Set.Ioo (y - δ) y))
      (𝓝[>] (0 : ℝ)) (𝓝 (μ (Set.Ico y a))) := by
    simpa using (tendsto_measure_Ioo_sub_self_nhdsGT μ y).const_add (μ (Set.Ico y a))
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le'
    (tendsto_const_nhds :
      Tendsto (fun _ : ℝ ↦ μ (Set.Ico y a)) (𝓝[>] (0 : ℝ)) (𝓝 (μ (Set.Ico y a)))) h_up ?_ ?_
  · filter_upwards [self_mem_nhdsWithin] with δ hδ using hle δ hδ
  · filter_upwards [self_mem_nhdsWithin] with δ hδ using hge δ hδ

/-- Left-endpoint continuity of finite Borel real measures on `ℝ`: as $\delta \downarrow 0$,
$\mu.\mathrm{real}((y - \delta, a)) \to \mu.\mathrm{real}([y, a))$. -/
theorem tendsto_measureReal_Ioo_sub_left (μ : Measure ℝ) [IsFiniteMeasure μ] (y a : ℝ) :
    Tendsto (fun δ : ℝ ↦ μ.real (Set.Ioo (y - δ) a))
      (𝓝[>] (0 : ℝ)) (𝓝 (μ.real (Set.Ico y a))) := by
  simpa only [measureReal_def, Function.comp_def] using
    (ENNReal.tendsto_toReal (measure_ne_top μ _)).comp (tendsto_measure_Ioo_sub_left μ y a)

private lemma tendsto_measure_Ioo_right_nhdsGT (μ : Measure ℝ) [IsFiniteMeasure μ] (y : ℝ) :
    Tendsto (fun t : ℝ ↦ μ (Set.Ioo y (y + t))) (𝓝[>] (0 : ℝ)) (𝓝 0) := by
  have hseq : Tendsto (fun n : ℕ ↦ μ (Set.Ioo y (y + 1 / (n + 1 : ℝ)))) atTop (𝓝 0) := by
    have hinter : ⋂ n : ℕ, Set.Ioo y (y + 1 / (n + 1 : ℝ)) = ∅ := by
      ext x
      simp only [mem_iInter, mem_Ioo, mem_empty_iff_false, iff_false]
      intro h
      obtain ⟨n, hn⟩ := exists_nat_one_div_lt (sub_pos.mpr (h 0).1)
      linarith [(h n).2]
    rw [← measure_empty (μ := μ), ← hinter]
    refine tendsto_measure_iInter_atTop (fun _ ↦ measurableSet_Ioo.nullMeasurableSet)
      (fun m n hmn ↦ Ioo_subset_Ioo_right ?_) ⟨0, measure_ne_top μ _⟩
    have hle : (1 : ℝ) / (n + 1 : ℝ) ≤ 1 / (m + 1 : ℝ) := by gcongr
    linarith
  rw [ENNReal.tendsto_nhds_zero]
  intro ε hε
  obtain ⟨n, hn⟩ := (ENNReal.tendsto_nhds_zero.mp hseq ε hε).exists
  filter_upwards [Ioo_mem_nhdsGT (by positivity : (0 : ℝ) < 1 / (n + 1 : ℝ))] with t ht
  exact (measure_mono (Ioo_subset_Ioo_right (by linarith [ht.2]))).trans hn

/-- At any atom $y$ of a finite Borel measure $\mu$ on $\mathbb{R}$ ($\mu(\{y\}) > 0$) and for
any $f \in L^1(\mu)$, the right-interval average
$\frac{1}{\mu([y, y + t))} \int_{[y, y + t)} f\,d\mu$ converges pointwise to $f(y)$ as
$t \downarrow 0$. -/
theorem tendsto_setIntegral_Ico_div_measureReal_of_pos_singleton (μ : Measure ℝ)
    [IsFiniteMeasure μ] {f : ℝ → ℝ} (hf : Integrable f μ) {y : ℝ} (hy : 0 < μ {y}) :
    Tendsto (fun t : ℝ ↦ (∫ v in Set.Ico y (y + t), f v ∂μ) / μ.real (Set.Ico y (y + t)))
      (𝓝[>] (0 : ℝ)) (𝓝 (f y)) := by
  have hy_real : 0 < μ.real {y} := ENNReal.toReal_pos hy.ne' (measure_ne_top μ _)
  have hden : Tendsto (fun t : ℝ ↦ μ.real (Set.Ico y (y + t)))
      (𝓝[>] (0 : ℝ)) (𝓝 (μ.real {y})) := by
    have hIoo : Tendsto (fun t : ℝ ↦ μ.real (Set.Ioo y (y + t))) (𝓝[>] (0 : ℝ)) (𝓝 0) := by
      simpa only [measureReal_def, ENNReal.toReal_zero, Function.comp_def] using
        (ENNReal.tendsto_toReal ENNReal.zero_ne_top).comp (tendsto_measure_Ioo_right_nhdsGT μ y)
    have hEq : ∀ᶠ t in 𝓝[>] (0 : ℝ),
        μ.real {y} + μ.real (Set.Ioo y (y + t)) = μ.real (Set.Ico y (y + t)) := by
      filter_upwards [self_mem_nhdsWithin] with t ht
      have hsplit : Set.Ico y (y + t) = {y} ∪ Set.Ioo y (y + t) := by
        ext v
        simp only [mem_Ico, mem_union, mem_singleton_iff, mem_Ioo]
        exact ⟨fun hv ↦ hv.1.eq_or_lt.imp_left (·.symm) |>.imp_right (fun h ↦ ⟨h, hv.2⟩),
          fun hv ↦ hv.elim (fun h ↦ ⟨h.symm.le, h ▸ lt_add_of_pos_right y ht⟩)
            (fun h ↦ ⟨h.1.le, h.2⟩)⟩
      have hdisj : Disjoint {y} (Set.Ioo y (y + t)) :=
        disjoint_singleton_left.mpr fun h ↦ lt_irrefl y h.1
      rw [hsplit, measureReal_union hdisj measurableSet_Ioo]
    simpa using (hIoo.const_add (μ.real {y})).congr' hEq
  have hnum : Tendsto (fun t : ℝ ↦ ∫ v in Set.Ico y (y + t), f v ∂μ)
      (𝓝[>] (0 : ℝ)) (𝓝 (μ.real {y} * f y)) := by
    have hIoo_int : Tendsto (fun t : ℝ ↦ ∫ v in Set.Ioo y (y + t), f v ∂μ)
        (𝓝[>] (0 : ℝ)) (𝓝 0) := by
      rw [Metric.tendsto_nhds]
      intro ε hε
      let ν : Measure ℝ := μ.withDensity (fun v ↦ ENNReal.ofReal |f v|)
      have hν : IsFiniteMeasure ν := isFiniteMeasure_withDensity_ofReal hf.abs.hasFiniteIntegral
      have hν_tend : Tendsto (fun t : ℝ ↦ ν.real (Set.Ioo y (y + t))) (𝓝[>] (0 : ℝ)) (𝓝 0) := by
        simpa only [measureReal_def, ENNReal.toReal_zero, Function.comp_def] using
          (ENNReal.tendsto_toReal ENNReal.zero_ne_top).comp (tendsto_measure_Ioo_right_nhdsGT ν y)
      filter_upwards [(Metric.tendsto_nhds.mp hν_tend) ε hε] with t ht
      rw [Real.dist_eq, sub_zero] at ht ⊢
      have hbound : ‖∫ v in Set.Ioo y (y + t), f v ∂μ‖ ≤ ν.real (Set.Ioo y (y + t)) := by
        calc
          ‖∫ v in Set.Ioo y (y + t), f v ∂μ‖
              ≤ ∫ v in Set.Ioo y (y + t), ‖f v‖ ∂μ := norm_integral_le_integral_norm _
          _ = ν.real (Set.Ioo y (y + t)) := by
            rw [withDensity_real_apply_eq_integral _ (Eventually.of_forall fun _ _ ↦
              ENNReal.ofReal_lt_top) measurableSet_Ioo.nullMeasurableSet]
            · refine integral_congr_ae (Eventually.of_forall fun v ↦ ?_)
              dsimp only
              rw [ENNReal.toReal_ofReal (abs_nonneg _), Real.norm_eq_abs]
            · exact (ENNReal.continuous_ofReal.comp_aestronglyMeasurable
                hf.abs.aestronglyMeasurable).aemeasurable.restrict
      exact hbound.trans_lt (lt_of_abs_lt ht)
    have hEq : ∀ᶠ t in 𝓝[>] (0 : ℝ),
        μ.real {y} * f y + ∫ v in Set.Ioo y (y + t), f v ∂μ =
          ∫ v in Set.Ico y (y + t), f v ∂μ := by
      filter_upwards [self_mem_nhdsWithin] with t ht
      have hsplit : Set.Ico y (y + t) = {y} ∪ Set.Ioo y (y + t) := by
        ext v
        simp only [mem_Ico, mem_union, mem_singleton_iff, mem_Ioo]
        exact ⟨fun hv ↦ hv.1.eq_or_lt.imp_left (·.symm) |>.imp_right (fun h ↦ ⟨h, hv.2⟩),
          fun hv ↦ hv.elim (fun h ↦ ⟨h.symm.le, h ▸ lt_add_of_pos_right y ht⟩)
            (fun h ↦ ⟨h.1.le, h.2⟩)⟩
      have hdisj : Disjoint {y} (Set.Ioo y (y + t)) :=
        disjoint_singleton_left.mpr fun h ↦ lt_irrefl y h.1
      rw [hsplit, setIntegral_union hdisj measurableSet_Ioo hf.integrableOn hf.integrableOn,
        integral_singleton, smul_eq_mul]
    simpa using (hIoo_int.const_add (μ.real {y} * f y)).congr' hEq
  have hdiv := hnum.div hden hy_real.ne'
  rwa [mul_div_cancel_left₀ (f y) hy_real.ne'] at hdiv

private lemma exists_monotone_rat_tendsto_left {t : ℝ} (ht : 0 < t) :
    ∃ q : ℕ → ℚ, Monotone q ∧ (∀ n, 0 < (q n : ℝ) ∧ (q n : ℝ) < t) ∧
      Tendsto (fun n ↦ (q n : ℝ)) atTop (𝓝 t) := by
  have hseq : ∀ n : ℕ, ∃ r : ℚ, max 0 (t - t / (n + 2 : ℝ)) < (r : ℝ) ∧ (r : ℝ) < t := by
    intro n
    refine exists_rat_btwn (max_lt ht ?_)
    have hpos : 0 < t / (n + 2 : ℝ) := div_pos ht (by positivity)
    linarith
  choose r hr_lt hr_gt using hseq
  let q : ℕ → ℚ := fun n ↦ Nat.rec (r 0) (fun k qk ↦ max qk (r (k + 1))) n
  have hq_btwn : ∀ n, 0 < (Rat.cast (q n) : ℝ) ∧ (Rat.cast (q n) : ℝ) < t := by
    intro n
    induction n with
    | zero => exact ⟨(le_max_left _ _).trans_lt (hr_lt 0), hr_gt 0⟩
    | succ k ih =>
      rcases le_total (q k) (r (k + 1)) with hle | hle
      · have hmax : q (k + 1) = r (k + 1) := max_eq_right hle
        rw [hmax]
        exact ⟨(le_max_left (0 : ℝ) _).trans_lt (hr_lt (k + 1)), hr_gt (k + 1)⟩
      · have hmax : q (k + 1) = q k := max_eq_left hle
        rw [hmax]
        exact ih
  refine ⟨q, monotone_nat_of_le_succ fun k ↦ le_max_left _ _, hq_btwn, ?_⟩
  have h_low : Tendsto (fun n : ℕ ↦ t - t * (n + 2 : ℝ)⁻¹) atTop (𝓝 t) := by
    have hdiv : Tendsto (fun n : ℕ ↦ (n + 2 : ℝ)⁻¹) atTop (𝓝 0) :=
      tendsto_inv_atTop_zero.comp (tendsto_atTop_add_const_right _ 2 tendsto_natCast_atTop_atTop)
    simpa using (tendsto_const_nhds.sub (hdiv.const_mul t))
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le h_low tendsto_const_nhds ?_ ?_
  · intro n
    dsimp only
    have hr_le_q : r n ≤ q n := by
      cases n with
      | zero => exact le_rfl
      | succ k => exact le_max_right _ _
    have h_low_le : t - t * (n + 2 : ℝ)⁻¹ ≤ (r n : ℝ) := by
      rw [← div_eq_mul_inv]
      exact (le_max_right (0 : ℝ) _).trans (hr_lt n).le
    exact h_low_le.trans (by exact_mod_cast hr_le_q)
  · intro n
    dsimp only
    exact (hq_btwn n).2.le

/-- Weak-$(1, 1)$ maximal inequality for right half-open intervals `[y, y + t)` on `ℝ`: for any
finite Borel measure $\mu$ on $\mathbb{R}$, $h \in L^1(\mu)$, and $\varepsilon > 0$,
$$\mu\bigl(\{y \in \mathbb{R} : \exists t > 0,\
  \varepsilon\,\mu([y, y + t)) < \int_{[y, y + t)} |h|\,d\mu\}\bigr)
  \le \frac{2}{\varepsilon} \int_{\mathbb{R}} |h|\,d\mu.$$ -/
theorem measure_Ico_maximal_gt_le (μ : Measure ℝ) [IsFiniteMeasure μ] {h : ℝ → ℝ}
    (hh : Integrable h μ) {ε : ℝ} (hε : 0 < ε) :
    μ {y : ℝ | ∃ t > 0, ε * μ.real (Set.Ico y (y + t)) < ∫ v in Set.Ico y (y + t), |h v| ∂μ} ≤
      ENNReal.ofReal ((2 / ε) * ∫ v, |h v| ∂μ) := by
  let ν : Measure ℝ := μ.withDensity (fun v ↦ ENNReal.ofReal |h v|)
  have hν : IsFiniteMeasure ν := isFiniteMeasure_withDensity_ofReal hh.abs.hasFiniteIntegral
  let E : Set ℝ :=
    {y : ℝ | ∃ t > 0, ε * μ.real (Set.Ico y (y + t)) < ∫ v in Set.Ico y (y + t), |h v| ∂μ}
  have hν_Ico : ∀ y t : ℝ,
      ν.real (Set.Ico y (y + t)) = ∫ v in Set.Ico y (y + t), |h v| ∂μ := by
    intro y t
    rw [withDensity_real_apply_eq_integral _ (Eventually.of_forall fun _ _ ↦ ENNReal.ofReal_lt_top)
      measurableSet_Ico.nullMeasurableSet]
    · refine integral_congr_ae (Eventually.of_forall fun v ↦ ?_)
      dsimp only
      rw [ENNReal.toReal_ofReal (abs_nonneg _)]
    · exact (ENNReal.continuous_ofReal.comp_aestronglyMeasurable
        hh.abs.aestronglyMeasurable).aemeasurable.restrict
  have hν_univ : ν.real Set.univ = ∫ v, |h v| ∂μ := by
    rw [withDensity_real_apply_eq_integral _ (Eventually.of_forall fun _ _ ↦ ENNReal.ofReal_lt_top)
      MeasurableSet.univ.nullMeasurableSet]
    · rw [Measure.restrict_univ]
      refine integral_congr_ae (Eventually.of_forall fun v ↦ ?_)
      dsimp only
      rw [ENNReal.toReal_ofReal (abs_nonneg _)]
    · exact (ENNReal.continuous_ofReal.comp_aestronglyMeasurable
        hh.abs.aestronglyMeasurable).aemeasurable.restrict
  have hE_eq : E = ⋃ q : {q : ℚ // 0 < q},
      {y : ℝ | ε * μ.real (Set.Ico y (y + (q.val : ℝ))) < ν.real (Set.Ico y (y +
        (q.val : ℝ)))} := by
    ext y
    simp only [E, mem_ofPred_eq, mem_iUnion, Subtype.exists]
    refine ⟨fun ⟨t, ht, hlt⟩ ↦ ?_, fun ⟨q, hq, hlt⟩ ↦ ⟨(q : ℝ), by exact_mod_cast hq, ?_⟩⟩
    · have hν_lt : ε * μ.real (Set.Ico y (y + t)) < ν.real (Set.Ico y (y + t)) := by
        rwa [hν_Ico]
      obtain ⟨q, hq_mono, hq_btwn, hq_lim⟩ := exists_monotone_rat_tendsto_left ht
      have hUnion_q : ⋃ n : ℕ, Set.Ico y (y + (q n : ℝ)) = Set.Ico y (y + t) := by
        ext v
        simp only [mem_iUnion, mem_Ico]
        refine ⟨fun ⟨n, hvy, hvn⟩ ↦ ⟨hvy, hvn.trans (by linarith [(hq_btwn n).2])⟩,
          fun ⟨hvy, hvt⟩ ↦ ?_⟩
        obtain ⟨n, hn⟩ := ((tendsto_order.1 hq_lim).1 (v - y) (by linarith)).exists
        exact ⟨n, hvy, by linarith⟩
      have h_tend_meas : ∀ (m : Measure ℝ) [IsFiniteMeasure m],
          Tendsto (fun n ↦ m.real (Set.Ico y (y + (q n : ℝ))))
            atTop (𝓝 (m.real (Set.Ico y (y + t)))) := by
        intro m _
        have h_enn : Tendsto (fun n ↦ m (Set.Ico y (y + (q n : ℝ))))
            atTop (𝓝 (m (Set.Ico y (y + t)))) := by
          rw [← hUnion_q]
          refine tendsto_measure_iUnion_atTop fun m₁ n₁ hmn ↦ Ico_subset_Ico_right ?_
          exact add_le_add_right (by exact_mod_cast hq_mono hmn) y
        simpa only [measureReal_def, Function.comp_def] using
          (ENNReal.tendsto_toReal (measure_ne_top m _)).comp h_enn
      have hdiff_tend : Tendsto
          (fun n ↦ ν.real (Set.Ico y (y + (q n : ℝ))) - ε * μ.real (Set.Ico y (y + (q n : ℝ))))
          atTop (𝓝 (ν.real (Set.Ico y (y + t)) - ε * μ.real (Set.Ico y (y + t)))) :=
        (h_tend_meas ν).sub ((h_tend_meas μ).const_mul ε)
      obtain ⟨n, hn⟩ := ((tendsto_order.1 hdiff_tend).1 0 (sub_pos.mpr hν_lt)).exists
      exact ⟨q n, by exact_mod_cast (hq_btwn n).1, sub_pos.mp hn⟩
    · rwa [← hν_Ico]
  have hE_meas : MeasurableSet E := by
    rw [hE_eq]
    refine MeasurableSet.iUnion fun q ↦ ?_
    have hm_Ico : ∀ (m : Measure ℝ) [IsFiniteMeasure m],
        Measurable (fun y : ℝ ↦ m.real (Set.Ico y (y + (q.val : ℝ)))) := by
      intro m _
      have hIio : Measurable (fun z : ℝ ↦ m.real (Set.Iio z)) :=
        Monotone.measurable fun z₁ z₂ hz ↦ measureReal_mono (Iio_subset_Iio hz)
      have hsub : (fun y : ℝ ↦ m.real (Set.Ico y (y + (q.val : ℝ)))) =
          fun y : ℝ ↦ m.real (Set.Iio (y + (q.val : ℝ))) - m.real (Set.Iio y) := by
        ext y
        have hq_pos : (0 : ℝ) < q.val := by exact_mod_cast q.property
        have hsplit : Set.Iio (y + (q.val : ℝ)) = Set.Iio y ∪ Set.Ico y (y + (q.val : ℝ)) := by
          ext v
          simp only [mem_Iio, mem_union, mem_Ico]
          exact ⟨fun hv ↦ lt_or_ge v y |>.imp_right (fun h ↦ ⟨h, hv⟩),
            fun hv ↦ hv.elim (fun h ↦ h.trans (by linarith)) (·.2)⟩
        have hdisj : Disjoint (Set.Iio y) (Set.Ico y (y + (q.val : ℝ))) :=
          disjoint_left.mpr fun v hv1 hv2 ↦ hv1.not_ge hv2.1
        rw [hsplit, measureReal_union hdisj measurableSet_Ico, add_sub_cancel_left]
      rw [hsub]
      exact (hIio.comp (continuous_id.add continuous_const).measurable).sub hIio
    exact measurableSet_lt ((hm_Ico μ).const_mul ε) (hm_Ico ν)
  have hK_bound : ∀ K : Set ℝ, K ⊆ E → IsCompact K →
      μ.real K ≤ (2 / ε) * ν.real Set.univ := by
    intro K hKE hKc
    have h_open : ∀ y : ℝ, y ∈ K → ∃ δ > 0, ∃ t > 0,
        ε * μ.real (Set.Ioo (y - δ) (y + t)) < ν.real (Set.Ioo (y - δ) (y + t)) := by
      intro y hyK
      obtain ⟨t, ht, hlt⟩ := hKE hyK
      have hlt' : ε * μ.real (Set.Ico y (y + t)) < ν.real (Set.Ico y (y + t)) := by
        rwa [hν_Ico]
      have h_tend := (tendsto_measureReal_Ioo_sub_left μ y (y + t)).const_mul ε
      have h_ev := (tendsto_order.1 h_tend).2 (ν.real (Set.Ico y (y + t))) hlt'
      obtain ⟨δ, hδ_lt, hδ_pos⟩ := (h_ev.and self_mem_nhdsWithin).exists
      refine ⟨δ, hδ_pos, t, ht, ?_⟩
      have h2 : ν.real (Set.Ico y (y + t)) ≤ ν.real (Set.Ioo (y - δ) (y + t)) :=
        measureReal_mono fun v hv ↦ ⟨by linarith [hv.1], hv.2⟩
      exact hδ_lt.trans_le h2
    let aK : K → ℝ := fun y ↦ y.val - (Classical.choose (h_open y.val y.property))
    let bK : K → ℝ := fun y ↦
      y.val + Classical.choose (Classical.choose_spec (h_open y.val y.property)).2
    have hK_cov : K ⊆ ⋃ y : K, Set.Ioo (aK y) (bK y) := by
      intro y hy
      refine mem_iUnion.mpr ⟨⟨y, hy⟩, ?_⟩
      have hδ := (Classical.choose_spec (h_open y hy)).1
      have ht := (Classical.choose_spec (Classical.choose_spec (h_open y hy)).2).1
      exact ⟨by linarith, by linarith⟩
    obtain ⟨F, hF⟩ := hKc.elim_finite_subcover (fun y : K ↦ Set.Ioo (aK y) (bK y))
      (fun _ ↦ isOpen_Ioo) hK_cov
    obtain ⟨F₀, F₁, _, _, _, hp₀, hp₁, hU_eq⟩ := exists_two_disjoint_subfamilies_Ioo F aK bK
    have h_ineq : ∀ y : K, ε * μ.real (Set.Ioo (aK y) (bK y)) <
        ν.real (Set.Ioo (aK y) (bK y)) :=
      fun y ↦ (Classical.choose_spec (Classical.choose_spec (h_open y.val y.property)).2).2
    have h_col : ∀ (G : Finset K),
        (G : Set K).PairwiseDisjoint (fun y ↦ Set.Ioo (aK y) (bK y)) →
        μ.real (⋃ y ∈ G, Set.Ioo (aK y) (bK y)) ≤ ε⁻¹ * ν.real Set.univ := by
      intro G hG
      rw [measureReal_biUnion_finset hG (fun _ _ ↦ measurableSet_Ioo)
        (fun _ _ ↦ measure_ne_top μ _)]
      calc
        ∑ y ∈ G, μ.real (Set.Ioo (aK y) (bK y))
            ≤ ∑ y ∈ G, ε⁻¹ * ν.real (Set.Ioo (aK y) (bK y)) := by
              refine Finset.sum_le_sum fun y _ ↦ ?_
              exact (le_inv_mul_iff₀ hε).mpr (by linarith [h_ineq y])
        _ = ε⁻¹ * ∑ y ∈ G, ν.real (Set.Ioo (aK y) (bK y)) := (Finset.mul_sum _ _ _).symm
        _ = ε⁻¹ * ν.real (⋃ y ∈ G, Set.Ioo (aK y) (bK y)) := by
              rw [measureReal_biUnion_finset hG (fun _ _ ↦ measurableSet_Ioo)
                (fun _ _ ↦ measure_ne_top ν _)]
        _ ≤ ε⁻¹ * ν.real Set.univ :=
              mul_le_mul_of_nonneg_left (measureReal_mono (subset_univ _) (measure_ne_top ν _))
                (by positivity)
    calc
      μ.real K ≤ μ.real (⋃ y ∈ F, Set.Ioo (aK y) (bK y)) :=
            measureReal_mono hF (measure_ne_top μ _)
      _ = μ.real ((⋃ y ∈ F₀, Set.Ioo (aK y) (bK y)) ∪ (⋃ y ∈ F₁, Set.Ioo (aK y) (bK y))) := by
            rw [hU_eq]
      _ ≤ μ.real (⋃ y ∈ F₀, Set.Ioo (aK y) (bK y)) +
            μ.real (⋃ y ∈ F₁, Set.Ioo (aK y) (bK y)) := measureReal_union_le _ _
      _ ≤ ε⁻¹ * ν.real Set.univ + ε⁻¹ * ν.real Set.univ := add_le_add (h_col F₀ hp₀) (h_col F₁ hp₁)
      _ = (2 / ε) * ν.real Set.univ := by ring
  have hE_real : μ.real E ≤ (2 / ε) * ν.real Set.univ := by
    refine le_of_forall_pos_le_add fun η hη ↦ ?_
    obtain ⟨K, hKE, hKc, hKlt⟩ :=
      hE_meas.exists_isCompact_sdiff_lt (measure_ne_top μ E) (ENNReal.ofReal_pos.mpr hη).ne'
    have hE_split : μ.real E ≤ μ.real K + μ.real (E \ K) := by
      classical
      have hsub : E ⊆ K ∪ (E \ K) := fun x hx ↦
        if hxK : x ∈ K then Or.inl hxK else Or.inr ⟨hx, hxK⟩
      exact (measureReal_mono hsub (measure_ne_top μ _)).trans (measureReal_union_le _ _)
    have hdiff_le : μ.real (E \ K) ≤ η := by
      rw [measureReal_def]
      exact ENNReal.toReal_le_of_le_ofReal hη.le hKlt.le
    linarith [hK_bound K hKE hKc]
  change μ E ≤ ENNReal.ofReal ((2 / ε) * ∫ v, |h v| ∂μ)
  rw [← hν_univ, ← ENNReal.ofReal_toReal (measure_ne_top μ E), ← measureReal_def]
  exact ENNReal.ofReal_le_ofReal hE_real

/-- **1D Right-Interval Lebesgue Differentiation Theorem**: for any finite Borel measure $\mu$ on
$\mathbb{R}$ and any integrable function $f \in L^1(\mu)$, for $\mu$-almost every
$y \in \mathbb{R}$,
$$\lim_{t \downarrow 0} \frac{1}{\mu([y, y + t))} \int_{[y, y + t)} f(v)\,d\mu(v) = f(y).$$ -/
theorem ae_tendsto_setIntegral_Ico_div_measureReal (μ : Measure ℝ) [IsFiniteMeasure μ]
    {f : ℝ → ℝ} (hf : Integrable f μ) :
    ∀ᵐ y ∂μ,
      Tendsto (fun t : ℝ ↦ (∫ v in Set.Ico y (y + t), f v ∂μ) / μ.real (Set.Ico y (y + t)))
        (𝓝[>] (0 : ℝ)) (𝓝 (f y)) := by
  have hbad_eps : ∀ ε : ℝ, 0 < ε →
      μ {y : ℝ | ¬ ∀ᶠ t in 𝓝[>] (0 : ℝ),
        |(∫ v in Set.Ico y (y + t), f v ∂μ) / μ.real (Set.Ico y (y + t)) - f y| ≤ ε} = 0 := by
    intro ε hε
    let Bad : Set ℝ := {y : ℝ | ¬ ∀ᶠ t in 𝓝[>] (0 : ℝ),
      |(∫ v in Set.Ico y (y + t), f v ∂μ) / μ.real (Set.Ico y (y + t)) - f y| ≤ ε}
    suffices hδ : ∀ δ : ℝ, 0 < δ → μ Bad ≤ ENNReal.ofReal δ by
      refine le_antisymm (le_of_forall_pos_le_add fun r hr ↦ ?_) bot_le
      rcases eq_top_or_lt_top r with rfl | hr_top
      · exact le_top
      · have hr_pos : 0 < r.toReal := ENNReal.toReal_pos hr.ne' hr_top.ne
        calc
          μ Bad ≤ ENNReal.ofReal r.toReal := hδ r.toReal hr_pos
          _ = r := ENNReal.ofReal_toReal hr_top.ne
          _ ≤ 0 + r := le_add_self
    intro δ hδ
    let η : ℝ := ε * δ / 10
    have hη : 0 < η := by positivity
    obtain ⟨g, _, hg_int_sub, hg_cont, hg_int⟩ :=
      hf.exists_hasCompactSupport_integral_sub_le hη
    let h : ℝ → ℝ := fun v ↦ f v - g v
    have hh_int : Integrable h μ := hf.sub hg_int
    have hh_L1 : ∫ v, |h v| ∂μ ≤ η := by
      simpa only [h, Real.norm_eq_abs] using hg_int_sub
    let M : Set ℝ :=
      {y : ℝ | ∃ t > 0, (ε / 3) * μ.real (Set.Ico y (y + t)) < ∫ v in Set.Ico y (y + t), |h v| ∂μ}
    let L : Set ℝ := {y : ℝ | ε / 3 ≤ |h y|}
    have hBad_sub : Bad ⊆ (rightIcoSupport μ)ᶜ ∪ M ∪ L := by
      intro y hy
      by_contra hnot
      simp only [mem_union, mem_compl_iff, not_or, not_not] at hnot
      obtain ⟨⟨hy_supp, hy_M⟩, hy_L⟩ := hnot
      have hy_M' : ∀ t > 0, ∫ v in Set.Ico y (y + t), |h v| ∂μ ≤
          (ε / 3) * μ.real (Set.Ico y (y + t)) := by
        intro t ht
        simpa [M] using fun h_lt ↦ hy_M ⟨t, ht, h_lt⟩
      have hy_L' : |h y| < ε / 3 := by simpa [L] using hy_L
      obtain ⟨r, hr_pos, hr⟩ :=
        Metric.continuousAt_iff.mp (hg_cont.continuousAt (x := y)) (ε / 3) (by positivity)
      have hev : ∀ᶠ t in 𝓝[>] (0 : ℝ),
          |(∫ v in Set.Ico y (y + t), f v ∂μ) / μ.real (Set.Ico y (y + t)) - f y| ≤ ε := by
        filter_upwards [Ioo_mem_nhdsGT hr_pos] with t ht
        have ht0 : 0 < t := ht.1
        have hμ_pos : 0 < μ.real (Set.Ico y (y + t)) :=
          ENNReal.toReal_pos (hy_supp t ht0).ne' (measure_ne_top μ _)
        have hsplit_int : ∫ v in Set.Ico y (y + t), f v ∂μ =
            (∫ v in Set.Ico y (y + t), g v ∂μ) + ∫ v in Set.Ico y (y + t), h v ∂μ := by
          rw [← integral_add hg_int.integrableOn hh_int.integrableOn]
          refine setIntegral_congr_fun measurableSet_Ico fun v _ ↦ ?_
          simp [h]
        have hg_err : |(∫ v in Set.Ico y (y + t), g v ∂μ) / μ.real (Set.Ico y (y + t)) - g y| ≤
            ε / 3 := by
          have hsub : (∫ v in Set.Ico y (y + t), g v ∂μ) / μ.real (Set.Ico y (y + t)) - g y =
              (∫ v in Set.Ico y (y + t), (g v - g y) ∂μ) / μ.real (Set.Ico y (y + t)) := by
            rw [integral_sub hg_int.integrableOn (integrableOn_const (measure_ne_top μ _)),
              setIntegral_const, smul_eq_mul, sub_div, mul_div_cancel_left₀ _ hμ_pos.ne']
          rw [hsub, abs_div, abs_of_pos hμ_pos, div_le_iff₀ hμ_pos]
          calc
            |∫ v in Set.Ico y (y + t), (g v - g y) ∂μ|
                ≤ ∫ v in Set.Ico y (y + t), |g v - g y| ∂μ := by
                  simpa only [Real.norm_eq_abs] using
                    norm_integral_le_integral_norm (fun v ↦ g v - g y)
            _ ≤ ∫ _ in Set.Ico y (y + t), (ε / 3) ∂μ := by
                  refine setIntegral_mono_on (hg_int.integrableOn.sub (integrableOn_const
                    (measure_ne_top μ _))).abs (integrableOn_const (measure_ne_top μ _))
                    measurableSet_Ico fun v hv ↦ ?_
                  have hdist : dist v y < r := by
                    rw [Real.dist_eq, abs_of_nonneg (sub_nonneg.mpr hv.1)]
                    linarith [hv.2, ht.2]
                  have hgv := hr hdist
                  rw [Real.dist_eq] at hgv
                  exact hgv.le
            _ = (ε / 3) * μ.real (Set.Ico y (y + t)) := by
                  rw [setIntegral_const, smul_eq_mul, mul_comm]
        have hh_err : |(∫ v in Set.Ico y (y + t), h v ∂μ) / μ.real (Set.Ico y (y + t))| ≤
            ε / 3 := by
          rw [abs_div, abs_of_pos hμ_pos, div_le_iff₀ hμ_pos]
          calc
            |∫ v in Set.Ico y (y + t), h v ∂μ|
                ≤ ∫ v in Set.Ico y (y + t), |h v| ∂μ := by
                  simpa only [Real.norm_eq_abs] using norm_integral_le_integral_norm h
            _ ≤ (ε / 3) * μ.real (Set.Ico y (y + t)) := hy_M' t ht0
        have hdecomp : (∫ v in Set.Ico y (y + t), f v ∂μ) / μ.real (Set.Ico y (y + t)) - f y =
            ((∫ v in Set.Ico y (y + t), g v ∂μ) / μ.real (Set.Ico y (y + t)) - g y) +
              (∫ v in Set.Ico y (y + t), h v ∂μ) / μ.real (Set.Ico y (y + t)) - h y := by
          rw [hsplit_int, add_div]
          simp [h]; ring
        rw [hdecomp]
        calc
          |((∫ v in Set.Ico y (y + t), g v ∂μ) / μ.real (Set.Ico y (y + t)) - g y) +
              (∫ v in Set.Ico y (y + t), h v ∂μ) / μ.real (Set.Ico y (y + t)) - h y|
              ≤ |(∫ v in Set.Ico y (y + t), g v ∂μ) / μ.real (Set.Ico y (y + t)) - g y| +
                  |(∫ v in Set.Ico y (y + t), h v ∂μ) / μ.real (Set.Ico y (y + t))| + |h y| := by
                have h1 := abs_sub
                  (((∫ v in Set.Ico y (y + t), g v ∂μ) / μ.real (Set.Ico y (y + t)) - g y) +
                    (∫ v in Set.Ico y (y + t), h v ∂μ) / μ.real (Set.Ico y (y + t))) (h y)
                have h2 := abs_add_le
                  ((∫ v in Set.Ico y (y + t), g v ∂μ) / μ.real (Set.Ico y (y + t)) - g y)
                  ((∫ v in Set.Ico y (y + t), h v ∂μ) / μ.real (Set.Ico y (y + t)))
                linarith
          _ ≤ ε / 3 + ε / 3 + ε / 3 := by linarith
          _ = ε := by ring
      exact hy hev
    have hM_bound : μ M ≤ ENNReal.ofReal ((6 / ε) * η) := by
      refine (measure_Ico_maximal_gt_le μ hh_int (by positivity : 0 < ε / 3)).trans ?_
      refine ENNReal.ofReal_le_ofReal ?_
      have hdiv_eq : 2 / (ε / 3) = 6 / ε := by ring
      rw [hdiv_eq]
      exact mul_le_mul_of_nonneg_left hh_L1 (by positivity)
    have hL_bound : μ L ≤ ENNReal.ofReal ((3 / ε) * η) := by
      have hmarkov := mul_meas_ge_le_integral_of_nonneg (μ := μ)
        (Eventually.of_forall fun v ↦ abs_nonneg (h v)) hh_int.abs (ε / 3)
      have hL_real : μ.real L ≤ (3 / ε) * η := by
        have hmul : (ε / 3) * μ.real L ≤ η := hmarkov.trans hh_L1
        have hdiv : μ.real L ≤ η / (ε / 3) := (le_div_iff₀ (by positivity : 0 < ε / 3)).mpr
          (by linarith)
        have hdiv_eq : η / (ε / 3) = (3 / ε) * η := by ring
        rwa [← hdiv_eq]
      rw [← ENNReal.ofReal_toReal (measure_ne_top μ L), ← measureReal_def]
      exact ENNReal.ofReal_le_ofReal hL_real
    calc
      μ Bad ≤ μ ((rightIcoSupport μ)ᶜ ∪ M ∪ L) := measure_mono hBad_sub
      _ ≤ μ ((rightIcoSupport μ)ᶜ ∪ M) + μ L := measure_union_le _ _
      _ ≤ (μ (rightIcoSupport μ)ᶜ + μ M) + μ L := by gcongr; exact measure_union_le _ _
      _ = μ M + μ L := by rw [measure_compl_rightIcoSupport_eq_zero μ, zero_add]
      _ ≤ ENNReal.ofReal ((6 / ε) * η) + ENNReal.ofReal ((3 / ε) * η) :=
            add_le_add hM_bound hL_bound
      _ = ENNReal.ofReal ((6 / ε) * η + (3 / ε) * η) :=
            (ENNReal.ofReal_add (by positivity) (by positivity)).symm
      _ ≤ ENNReal.ofReal δ := by
            refine ENNReal.ofReal_le_ofReal ?_
            have hsimp : (6 / ε) * η + (3 / ε) * η = (9 / 10) * δ := by
              simp only [η]
              field_simp
              ring
            linarith [hsimp]
  rw [ae_iff]
  have hsub : {y : ℝ | ¬ Tendsto (fun t : ℝ ↦
      (∫ v in Set.Ico y (y + t), f v ∂μ) / μ.real (Set.Ico y (y + t)))
      (𝓝[>] (0 : ℝ)) (𝓝 (f y))} ⊆ ⋃ n : ℕ, {y : ℝ | ¬ ∀ᶠ t in 𝓝[>] (0 : ℝ),
        |(∫ v in Set.Ico y (y + t), f v ∂μ) / μ.real (Set.Ico y (y + t)) - f y| ≤
          1 / (n + 1 : ℝ)} := by
    intro y hy
    by_contra hnot
    simp only [mem_iUnion, mem_ofPred_eq, not_exists, not_not] at hnot
    refine hy (Metric.tendsto_nhds.mpr fun ε hε ↦ ?_)
    obtain ⟨n, hn⟩ := exists_nat_one_div_lt hε
    filter_upwards [hnot n] with t ht
    simpa only [Real.dist_eq] using lt_of_le_of_lt ht hn
  exact measure_mono_null hsub
    (measure_iUnion_null fun n ↦ hbad_eps (1 / (n + 1 : ℝ)) (by positivity))

/-- Bounded-measurable variant of `MeasureTheory.ae_tendsto_setIntegral_Ico_div_measureReal`. -/
theorem ae_tendsto_setIntegral_Ico_div_measureReal_of_bounded (μ : Measure ℝ) [IsFiniteMeasure μ]
    {f : ℝ → ℝ} (hf_meas : AEMeasurable f μ) {C : ℝ} (hf_bd : ∀ y, |f y| ≤ C) :
    ∀ᵐ y ∂μ,
      Tendsto (fun t : ℝ ↦ (∫ v in Set.Ico y (y + t), f v ∂μ) / μ.real (Set.Ico y (y + t)))
        (𝓝[>] (0 : ℝ)) (𝓝 (f y)) := by
  have hint : Integrable f μ :=
    Integrable.of_bound hf_meas.aestronglyMeasurable C (Eventually.of_forall fun y ↦ by
      simpa only [Real.norm_eq_abs] using hf_bd y)
  exact ae_tendsto_setIntegral_Ico_div_measureReal μ hint

/-- Right-interval Lebesgue density points for measurable subsets of $\mathbb{R}$: for any finite
Borel measure $\mu$ on $\mathbb{R}$ and any measurable set $s \subseteq \mathbb{R}$,
$\mu.\mathrm{real}(s \cap [y, y + t)) / \mu.\mathrm{real}([y, y + t)) \to \mathbf{1}_s(y)$
as $t \downarrow 0$ for $\mu$-almost every $y \in \mathbb{R}$. -/
theorem ae_tendsto_measureReal_inter_Ico_div (μ : Measure ℝ) [IsFiniteMeasure μ]
    {s : Set ℝ} (hs : MeasurableSet s) :
    ∀ᵐ y ∂μ,
      Tendsto
        (fun t : ℝ ↦ μ.real (s ∩ Set.Ico y (y + t)) / μ.real (Set.Ico y (y + t)))
        (𝓝[>] (0 : ℝ)) (𝓝 (s.indicator (fun _ ↦ (1 : ℝ)) y)) := by
  let f : ℝ → ℝ := s.indicator (fun _ ↦ (1 : ℝ))
  have hf : Integrable f μ := (integrable_const (1 : ℝ)).indicator hs
  filter_upwards [ae_tendsto_setIntegral_Ico_div_measureReal μ hf] with y hy
  refine hy.congr fun t ↦ ?_
  dsimp only [f]
  rw [setIntegral_indicator hs, setIntegral_const, smul_eq_mul, mul_one, inter_comm]

end RightIntervalDifferentiation

end MeasureTheory

namespace ProbabilityTheory

section CondDistribBridge

/-- Disintegration identity relating the `condDistrib` integral over $[y, y + t)$ to the joint
tail probability $P(X \in s,\ Y \in [y, y + t))$. -/
theorem setIntegral_condDistrib_Ico_eq_measureReal
    {Ω 𝒳 : Type*} [MeasurableSpace Ω] [MeasurableSpace 𝒳] [StandardBorelSpace 𝒳] [Nonempty 𝒳]
    {P : Measure Ω} [IsFiniteMeasure P] {X : Ω → 𝒳} {Y : Ω → ℝ}
    (hX : AEMeasurable X P) (hY : AEMeasurable Y P) {s : Set 𝒳} (hs : MeasurableSet s)
    (y t : ℝ) :
    ∫ v in Set.Ico y (y + t), (condDistrib X Y P v).real s ∂(P.map Y) =
      P.real {ω | X ω ∈ s ∧ Y ω ∈ Set.Ico y (y + t)} := by
  have hf_meas : Measurable (fun v ↦ condDistrib X Y P v s) := Kernel.measurable_coe _ hs
  have h_comp : ∫ v in Set.Ico y (y + t), (condDistrib X Y P v).real s ∂(P.map Y) =
      (∫⁻ v in Set.Ico y (y + t), condDistrib X Y P v s ∂(P.map Y)).toReal := by
    simp_rw [measureReal_def]
    rw [integral_toReal hf_meas.aemeasurable.restrict]
    exact Eventually.of_forall fun v ↦ measure_lt_top _ _
  have h_prod : ∫⁻ v in Set.Ico y (y + t), condDistrib X Y P v s ∂(P.map Y) =
      P {ω | X ω ∈ s ∧ Y ω ∈ Set.Ico y (y + t)} := by
    calc
      ∫⁻ v in Set.Ico y (y + t), condDistrib X Y P v s ∂(P.map Y)
          = ((P.map Y) ⊗ₘ condDistrib X Y P) (Set.Ico y (y + t) ×ˢ s) := by
            rw [Measure.compProd_apply_prod measurableSet_Ico hs]
      _ = (P.map fun ω ↦ (Y ω, X ω)) (Set.Ico y (y + t) ×ˢ s) := by
            rw [compProd_map_condDistrib hY hX]
      _ = P ((fun ω ↦ (Y ω, X ω)) ⁻¹' (Set.Ico y (y + t) ×ˢ s)) :=
            Measure.map_apply_of_aemeasurable (hY.prodMk hX) (measurableSet_Ico.prod hs)
      _ = P {ω | X ω ∈ s ∧ Y ω ∈ Set.Ico y (y + t)} := by
            congr 1; ext ω; simp [and_comm]
  rw [h_comp, h_prod, measureReal_def]

/-- Right-interval empirical conditional ratio convergence to `ProbabilityTheory.condDistrib`:
for any measurable set $s$ in a nonempty standard Borel space $\mathcal{X}$,
$$\lim_{t \downarrow 0} \frac{P(X \in s,\ Y \in [y, y + t))}{P(Y \in [y, y + t))} =
\mathrm{condDistrib}(X, Y, P)(y)(s)$$
for $(P.\mathrm{map}\,Y)$-almost every $y \in \mathbb{R}$. -/
theorem ae_tendsto_condRatio_eq_condDistrib
    {Ω 𝒳 : Type*} [MeasurableSpace Ω] [MeasurableSpace 𝒳] [StandardBorelSpace 𝒳] [Nonempty 𝒳]
    {P : Measure Ω} [IsFiniteMeasure P] {X : Ω → 𝒳} {Y : Ω → ℝ}
    (hX : AEMeasurable X P) (hY : AEMeasurable Y P) {s : Set 𝒳} (hs : MeasurableSet s) :
    ∀ᵐ y ∂(P.map Y),
      Tendsto
        (fun t : ℝ ↦
          P.real {ω | X ω ∈ s ∧ Y ω ∈ Set.Ico y (y + t)} /
            P.real {ω | Y ω ∈ Set.Ico y (y + t)})
        (𝓝[>] (0 : ℝ)) (𝓝 ((condDistrib X Y P y).real s)) := by
  let f : ℝ → ℝ := fun v ↦ (condDistrib X Y P v).real s
  have hf_meas : Measurable f := (Kernel.measurable_coe _ hs).ennreal_toReal
  have hf_bd : ∀ v, |f v| ≤ 1 := fun v ↦ by
    rw [abs_of_nonneg measureReal_nonneg]
    exact measureReal_le_one
  have hdiff := MeasureTheory.ae_tendsto_setIntegral_Ico_div_measureReal_of_bounded
    (P.map Y) hf_meas.aemeasurable hf_bd
  filter_upwards [hdiff] with y hy
  refine hy.congr fun t ↦ ?_
  rw [setIntegral_condDistrib_Ico_eq_measureReal hX hY hs y t]
  congr 1
  simp_rw [measureReal_def]
  rw [Measure.map_apply_of_aemeasurable hY measurableSet_Ico]
  rfl

/-- Right-interval tail-probability ratio convergence to the conditional survival probability
$\mathrm{condDistrib}(X, Y, P)(y)((x, \infty))$ for real-valued random variables
$X, Y : \Omega \to \mathbb{R}$. -/
theorem ae_tendsto_condTailRatio_eq_condDistrib_Ioi
    {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} [IsFiniteMeasure P]
    {X Y : Ω → ℝ} (hX : AEMeasurable X P) (hY : AEMeasurable Y P) (x : ℝ) :
    ∀ᵐ y ∂(P.map Y),
      Tendsto
        (fun t : ℝ ↦
          P.real {ω | x < X ω ∧ Y ω ∈ Set.Ico y (y + t)} /
            P.real {ω | Y ω ∈ Set.Ico y (y + t)})
        (𝓝[>] (0 : ℝ)) (𝓝 ((condDistrib X Y P y).real (Set.Ioi x))) := by
  simpa only [mem_Ioi] using ae_tendsto_condRatio_eq_condDistrib hX hY measurableSet_Ioi

/-- Joint $(0, \infty)$-restricted bridge combining `ProbabilityTheory.rightPosSupport` and
`ProbabilityTheory.ae_tendsto_condTailRatio_eq_condDistrib_Ioi`: for
$(P.\mathrm{map}\,Y)|_{(0, \infty)}$-almost every $y$,
$y \in \mathrm{rightPosSupport}(P.\mathrm{map}\,Y)$ (so every conditioning interval $[y, y + t)$
has strictly positive probability) and the empirical conditional tail ratio converges to
$\mathrm{condDistrib}(X, Y, P)(y)((x, \infty))$. -/
theorem ae_restrict_Ioi_mem_rightPosSupport_and_tendsto_condTailRatio
    {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} [IsFiniteMeasure P]
    {X Y : Ω → ℝ} (hX : AEMeasurable X P) (hY : AEMeasurable Y P) (x : ℝ) :
    ∀ᵐ y ∂((P.map Y).restrict (Set.Ioi 0)),
      y ∈ rightPosSupport (P.map Y) ∧
        Tendsto
          (fun t : ℝ ↦
            P.real {ω | x < X ω ∧ Y ω ∈ Set.Ico y (y + t)} /
              P.real {ω | Y ω ∈ Set.Ico y (y + t)})
          (𝓝[>] (0 : ℝ)) (𝓝 ((condDistrib X Y P y).real (Set.Ioi x))) := by
  have h1 := ae_restrict_Ioi_mem_rightPosSupport (P.map Y)
  have h2 := ae_mono (Measure.restrict_le_self (s := Set.Ioi (0 : ℝ)))
    (ae_tendsto_condTailRatio_eq_condDistrib_Ioi hX hY x)
  exact h1.and h2

/-- Nontrivial witness on $\mu = \mathrm{volume}|_{[0, 1]}$ showing that
`ProbabilityTheory.rightPosSupport` is nonempty ($1/2 \in \mathrm{rightPosSupport}(\mu)$) and can
be strictly smaller than `ProbabilityTheory.posSupport` ($1 \in \mathrm{posSupport}(\mu)$ while
$1 \notin \mathrm{rightPosSupport}(\mu)$). -/
theorem exists_rightPosSupport_ssubset_posSupport :
    ∃ μ : Measure ℝ, IsFiniteMeasure μ ∧
      (1 / 2 : ℝ) ∈ rightPosSupport μ ∧ 1 ∈ posSupport μ ∧ 1 ∉ rightPosSupport μ := by
  let μ : Measure ℝ := volume.restrict (Set.Icc (0 : ℝ) 1)
  have hfin : IsFiniteMeasure μ := ⟨by simp [μ]⟩
  refine ⟨μ, hfin, ?_, ?_, ?_⟩
  · refine ⟨by norm_num, fun t ht ↦ ?_⟩
    let δ : ℝ := min t (1 / 2)
    have hδ : 0 < δ := lt_min ht (by norm_num)
    have hsub : Set.Ico (1 / 2 : ℝ) (1 / 2 + δ) ⊆ Set.Ico (1 / 2) (1 / 2 + t) ∩ Set.Icc 0 1 :=
      fun x hx ↦ ⟨⟨hx.1, hx.2.trans_le (by linarith [min_le_left t (1 / 2)])⟩,
        ⟨by linarith [hx.1], by linarith [hx.2, min_le_right t (1 / 2)]⟩⟩
    rw [Measure.restrict_apply measurableSet_Ico]
    refine lt_of_lt_of_le ?_ (measure_mono hsub)
    rw [Real.volume_Ico, add_sub_cancel_left]
    exact ENNReal.ofReal_pos.mpr hδ
  · refine ⟨zero_lt_one, fun δ hδ ↦ ?_⟩
    let ε : ℝ := min δ 1
    have hε : 0 < ε := lt_min hδ zero_lt_one
    have hsub : Set.Ioo (1 - ε) 1 ⊆ Set.Ioo (1 - δ) (1 + δ) ∩ Set.Icc 0 1 :=
      fun x hx ↦ ⟨⟨by linarith [hx.1, min_le_left δ 1], by linarith [hx.2]⟩,
        ⟨by linarith [hx.1, min_le_right δ 1], hx.2.le⟩⟩
    rw [Measure.restrict_apply measurableSet_Ioo]
    refine lt_of_lt_of_le ?_ (measure_mono hsub)
    rw [Real.volume_Ioo, sub_sub_cancel]
    exact ENNReal.ofReal_pos.mpr hε
  · intro h1
    have hlt := h1.2 1 zero_lt_one
    rw [Measure.restrict_apply measurableSet_Ico] at hlt
    have hinter : Set.Ico (1 : ℝ) (1 + 1) ∩ Set.Icc 0 1 ⊆ ({1} : Set ℝ) := by
      intro x hx
      simp only [mem_inter_iff, mem_Ico, mem_Icc, mem_singleton_iff] at hx ⊢
      linarith [hx.1.1, hx.2.2]
    have hzero : volume (Set.Ico (1 : ℝ) (1 + 1) ∩ Set.Icc 0 1) = 0 :=
      measure_mono_null hinter Real.volume_singleton
    simp [hzero] at hlt

end CondDistribBridge

end ProbabilityTheory
