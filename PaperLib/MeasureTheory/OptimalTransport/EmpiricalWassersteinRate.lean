module

public import PaperLib.MeasureTheory.OptimalTransport.MomentCompactness
public import PaperLib.MeasureTheory.OptimalTransport.QuantizationCoupling

import Mathlib.MeasureTheory.Integral.Pi
import TauCeti.MeasureTheory.OptimalTransport.Wasserstein.Measurable

/-!
# Uniform Empirical $W_1$ Convergence Rates on Moment Balls

This module establishes uniform-over-moment-balls quantitative and qualitative empirical
$1$-Wasserstein convergence on proper and finite-dimensional real normed spaces, built on
`TauCeti.wassersteinEDist`, `TauCeti.Probability.empiricalMeasureOfFintype`,
`MeasureTheory.wassersteinMomentBall`, `MeasureTheory.quantizedMeasure`, and
`MeasureTheory.IsDiscreteCoupling`:

1. **Measurable partition quantization** (`MeasureTheory.quantizeMap`,
   `MeasureTheory.exists_measurablePartition_ball`): finite measurable $\varepsilon$-covers of
   `Metric.ball 0 M` on proper normed groups and pushforward identifications.
2. **Residual discrete coupling** (`MeasureTheory.residualCoupling`,
   `MeasureTheory.wassersteinEDist_one_finiteProbMeasure_le_of_dist_le`): finite-grid
   $W_1$--$\ell_1$ stability keeping $\min(w_1(i), w_2(i))$ on the diagonal.
3. **Binomial $L^1$ concentration** (`MeasureTheory.integral_abs_empiricalFreq_sub_measureReal_le`):
   $1 / (2\sqrt{n})$ bound under `Measure.pi` via Cauchy--Schwarz and orthogonality.
4. **Uniform empirical $W_1$ rates**: Giry measurability, quantitative rate bounds, uniform
   convergence over `wassersteinMomentBall p₁ p₂ R` for `1 < p₂.toReal`, and specializations to
   finite-dimensional spaces, `wassersteinMomentBall 2 2 R`, and `EuclideanSpace ℝ (Fin d)`.
5. **Non-vacuity and sharpness witnesses on $\mathbb{R}$**: exact $n = 1$ expectation `1` for
   `halfDiracZeroTwo ∈ wassersteinMomentBall 2 2 2`, failure on `wassersteinMomentBall 1 1 1`,
   and negative membership `diracProba 2 ∉ wassersteinMomentBall 2 2 1`.

## Main declarations

- `MeasureTheory.quantizeMap`, `MeasureTheory.quantizeMap_def`,
  `MeasureTheory.quantizeMap_of_mem`, `MeasureTheory.quantizeMap_of_notMem`,
  `MeasureTheory.measurable_quantizeMap`, `MeasureTheory.map_quantizeMap`,
  `MeasureTheory.empiricalMeasureOfFintype_comp_quantizeMap`,
  `MeasureTheory.exists_measurablePartition_ball`
- `MeasureTheory.residualCoupling`, `MeasureTheory.residualCoupling_def`,
  `MeasureTheory.residualCoupling_nonneg`, `MeasureTheory.isDiscreteCoupling_residualCoupling`,
  `MeasureTheory.wassersteinEDist_one_finiteProbMeasure_le_of_dist_le`,
  `MeasureTheory.wassersteinEDist_one_finiteProbMeasure_le_of_norm_le`,
  `MeasureTheory.wassersteinEDist_one_finiteProbMeasure_toReal_le_of_norm_le`
- `MeasureTheory.integral_abs_empiricalFreq_sub_measureReal_le`,
  `MeasureTheory.integral_sum_abs_quantizedWeights_empirical_sub_le`
- `MeasureTheory.measurable_wassersteinEDist_empiricalMeasureOfFintype`,
  `MeasureTheory.measurable_wassersteinEDist_toReal_empiricalMeasureOfFintype`,
  `MeasureTheory.setIntegral_norm_le_of_hasFiniteMoment`,
  `MeasureTheory.integral_wassersteinEDist_one_empiricalMeasureOfFintype_le`,
  `MeasureTheory.integral_wassersteinEDist_one_empiricalMeasureOfFintype_mem_ball_le`,
  `MeasureTheory.exists_forall_integral_wassersteinEDist_one_empiricalMeasureOfFintype_lt`,
  `MeasureTheory.exists_forall_integral_wassersteinEDist_one_empiricalMeasureOfFintype_lt_fd`,
  `MeasureTheory.exists_forall_integral_wassersteinEDist_one_empiricalMeasureOfFintype_lt_two_two`,
  `MeasureTheory.exists_forall_integral_wassersteinEDist_one_empiricalMeasureOfFintype_lt_euclidean`
- `MeasureTheory.exists_halfDiracZeroTwo_empirical_w1_witness`,
  `MeasureTheory.not_uniform_empiricalWassersteinRate_one_one`,
  `MeasureTheory.exists_notMem_wassersteinMomentBall_two_two`

## References

* Irina Wang, Cole Becker, Bart Van Parys, Bartolomeo Stellato, *Mean Robust Optimization*,
  arXiv:2207.10820 (2022) (source licensed under CC BY 4.0).
-/

@[expose] public section

noncomputable section

open Filter Function Set Topology
open scoped ENNReal NNReal

namespace MeasureTheory

/-! ### 1. Measurable partition quantization maps and proper-ball coverings -/

section PartitionQuantizeMap

variable {ι X : Type*}

/-- Quantization map associated with cells `Q : ι → Set X` and centers `c : ι → X`, mapping
`x ∈ Q i` to `c i` and acting as the identity off `⋃ i, Q i`. -/
def quantizeMap (Q : ι → Set X) (c : ι → X) (x : X) : X :=
  have := Classical.propDecidable (∃ i, x ∈ Q i)
  if h : ∃ i, x ∈ Q i then c (Classical.choose h) else x

/-- Definitional equation for `MeasureTheory.quantizeMap`. -/
theorem quantizeMap_def (Q : ι → Set X) (c : ι → X) (x : X) :
    quantizeMap Q c x = (have := Classical.propDecidable (∃ i, x ∈ Q i)
      if h : ∃ i, x ∈ Q i then c (Classical.choose h) else x) := rfl

/-- On a pairwise disjoint cell family `Q`, `MeasureTheory.quantizeMap Q c` maps `x ∈ Q i` to
`c i`. -/
theorem quantizeMap_of_mem {Q : ι → Set X} (hQ_disj : Pairwise (Disjoint on Q)) (c : ι → X)
    {i : ι} {x : X} (hx : x ∈ Q i) : quantizeMap Q c x = c i := by
  classical
  rw [quantizeMap_def]; split_ifs with h
  · congr 1; by_contra hne; exact (hQ_disj hne).le_bot ⟨Classical.choose_spec h, hx⟩
  · exact False.elim (h ⟨i, hx⟩)

/-- Off `⋃ i, Q i`, `MeasureTheory.quantizeMap Q c` reduces to the identity. -/
@[simp, grind =]
theorem quantizeMap_of_notMem (Q : ι → Set X) (c : ι → X) {x : X} (hx : ∀ i, x ∉ Q i) :
    quantizeMap Q c x = x := by
  classical
  rw [quantizeMap_def]; split_ifs with h
  · obtain ⟨i, hi⟩ := h; exact False.elim (hx i hi)
  · rfl

/-- Measurability of `MeasureTheory.quantizeMap Q c` for a countable measurable disjoint cover. -/
theorem measurable_quantizeMap [Countable ι] [MeasurableSpace X] {Q : ι → Set X}
    (hQ_meas : ∀ i, MeasurableSet (Q i)) (hQ_disj : Pairwise (Disjoint on Q))
    (hQ_cover : (⋃ i, Q i) = Set.univ) (c : ι → X) : Measurable (quantizeMap Q c) := by
  classical
  intro s _
  have hpre : quantizeMap Q c ⁻¹' s = ⋃ (i : ι) (_ : c i ∈ s), Q i := by
    ext x; simp only [mem_preimage, mem_iUnion, exists_prop]
    refine ⟨fun hx ↦ ?_, fun ⟨i, hci, hi⟩ ↦ by rwa [quantizeMap_of_mem hQ_disj c hi]⟩
    obtain ⟨i, hi⟩ := mem_iUnion.1 (hQ_cover ▸ mem_univ x)
    exact ⟨i, by rwa [quantizeMap_of_mem hQ_disj c hi] at hx, hi⟩
  rw [hpre]; exact MeasurableSet.iUnion fun i ↦ MeasurableSet.iUnion fun _ ↦ hQ_meas i

variable [Fintype ι] [MeasurableSpace X]

/-- Pushing `μ` forward along `MeasureTheory.quantizeMap Q c` yields
`MeasureTheory.quantizedMeasure μ Q c`. -/
theorem map_quantizeMap (μ : Measure X) {Q : ι → Set X} (hQ_meas : ∀ i, MeasurableSet (Q i))
    (hQ_disj : Pairwise (Disjoint on Q)) (hQ_cover : (⋃ i, Q i) = Set.univ) (c : ι → X) :
    μ.map (quantizeMap Q c) = quantizedMeasure μ Q c := by
  classical
  refine Measure.ext fun s hs ↦ ?_
  rw [Measure.map_apply (measurable_quantizeMap hQ_meas hQ_disj hQ_cover c) hs,
    quantizedMeasure_apply μ Q c hs]
  have hpre : quantizeMap Q c ⁻¹' s = ⋃ i ∈ Finset.univ.filter (fun i ↦ c i ∈ s), Q i := by
    ext x; simp only [mem_preimage, Finset.mem_filter, Finset.mem_univ, true_and, mem_iUnion,
      exists_prop]
    refine ⟨fun hx ↦ ?_, fun ⟨i, hci, hi⟩ ↦ by rwa [quantizeMap_of_mem hQ_disj c hi]⟩
    obtain ⟨i, hi⟩ := mem_iUnion.1 (hQ_cover ▸ mem_univ x)
    exact ⟨i, by rwa [quantizeMap_of_mem hQ_disj c hi] at hx, hi⟩
  rw [hpre, measure_biUnion_finset (fun i _ j _ hij ↦ hQ_disj hij) (fun i _ ↦ hQ_meas i),
    Finset.sum_filter]
  refine Finset.sum_congr rfl fun i _ ↦ ?_; by_cases hci : c i ∈ s <;> simp [hci]

/-- The empirical measure of `quantizeMap Q c ∘ x` equals `finiteProbMeasure c` with weights
`quantizedWeights (empiricalMeasureOfFintype x : Measure X) Q`. -/
theorem empiricalMeasureOfFintype_comp_quantizeMap {κ : Type*} [Fintype κ] [Nonempty κ]
    {Q : ι → Set X} (hQ_meas : ∀ i, MeasurableSet (Q i)) (hQ_disj : Pairwise (Disjoint on Q))
    (hQ_cover : (⋃ i, Q i) = Set.univ) (c : ι → X) (x : κ → X) :
    (TauCeti.Probability.empiricalMeasureOfFintype (quantizeMap Q c ∘ x) : Measure X) =
      finiteProbMeasure c
        (quantizedWeights (TauCeti.Probability.empiricalMeasureOfFintype x : Measure X) Q) := by
  have hm := measurable_quantizeMap hQ_meas hQ_disj hQ_cover c
  rw [← TauCeti.Probability.map_empiricalMeasureOfFintype hm x, ProbabilityMeasure.toMeasure_map,
    map_quantizeMap _ hQ_meas hQ_disj hQ_cover c, quantizedMeasure_eq_finiteProbMeasure]

end PartitionQuantizeMap

section ProperBallCovering

/-- **Finite measurable ball quantization.** On any proper normed group `E`, for `0 ≤ M` and
`0 < ε`, there exists a finite measurable partition `Q : Fin (K + 1) → Set E` covering `Set.univ`
with centers `c : Fin (K + 1) → E` in `Metric.closedBall 0 M`, interior cells inside
`Metric.ball (c i.castSucc) ε ∩ Metric.ball 0 M`, and exterior cell `(Metric.ball 0 M)ᶜ` at `0`. -/
theorem exists_measurablePartition_ball {E : Type*} [NormedAddCommGroup E] [ProperSpace E]
    [MeasurableSpace E] [OpensMeasurableSpace E] {M ε : ℝ} (hM : 0 ≤ M) (hε : 0 < ε) :
    ∃ (K : ℕ) (Q : Fin (K + 1) → Set E) (c : Fin (K + 1) → E),
      (∀ i, MeasurableSet (Q i)) ∧ Pairwise (Disjoint on Q) ∧ (⋃ i, Q i) = Set.univ ∧
        (∀ i, ‖c i‖ ≤ M) ∧
        (∀ i : Fin K, Q i.castSucc ⊆ Metric.ball (c i.castSucc) ε ∩ Metric.ball 0 M) ∧
        Q (Fin.last K) = (Metric.ball (0 : E) M)ᶜ ∧ c (Fin.last K) = 0 := by
  classical
  obtain ⟨S, hS_cov⟩ := (isCompact_closedBall (0 : E) M).elim_finite_subcover
    (fun y : Metric.closedBall (0 : E) M ↦ Metric.ball (y : E) ε)
    (fun _ ↦ Metric.isOpen_ball) fun x hx ↦ mem_iUnion.2 ⟨⟨x, hx⟩, Metric.mem_ball_self hε⟩
  let K : ℕ := S.card
  let e : Fin K ≃ S := S.equivFin.symm
  let U : Fin K → Set E := fun i ↦
    Metric.ball ((e i : Metric.closedBall (0 : E) M) : E) ε ∩ Metric.ball (0 : E) M
  have hU_meas : ∀ i : Fin K, MeasurableSet (U i) :=
    fun _ ↦ measurableSet_ball.inter measurableSet_ball
  let Q₀ : Fin K → Set E := fun i ↦ U i \ ⋃ (j : Fin K) (_ : j < i), U j
  have hQ₀_meas : ∀ i : Fin K, MeasurableSet (Q₀ i) := fun i ↦
    (hU_meas i).diff (MeasurableSet.iUnion fun j ↦ MeasurableSet.iUnion fun _ ↦ hU_meas j)
  have hQ₀_sub : ∀ i : Fin K, Q₀ i ⊆ U i := fun _ ↦ sdiff_subset
  have hQ₀_disj : Pairwise (Disjoint on Q₀) := fun i j hij ↦ by
    rw [onFun, Set.disjoint_left]; intro x hxi hxj
    rcases lt_or_gt_of_ne hij with hlt | hgt
    · exact hxj.2 (mem_iUnion.2 ⟨i, mem_iUnion.2 ⟨hlt, hxi.1⟩⟩)
    · exact hxi.2 (mem_iUnion.2 ⟨j, mem_iUnion.2 ⟨hgt, hxj.1⟩⟩)
  have hQ₀_union : (⋃ i : Fin K, Q₀ i) = Metric.ball (0 : E) M := by
    ext x; simp only [mem_iUnion]
    refine ⟨fun ⟨i, hi⟩ ↦ (hQ₀_sub i hi).2, fun hx ↦ ?_⟩
    have hx_cov := hS_cov (Metric.ball_subset_closedBall hx)
    simp only [mem_iUnion, exists_prop] at hx_cov; obtain ⟨y, hyS, hyx⟩ := hx_cov
    let Sx := Finset.univ.filter fun i : Fin K ↦ x ∈ U i
    have hSx : Sx.Nonempty := by
      refine ⟨e.symm ⟨y, hyS⟩, Finset.mem_filter.2 ⟨Finset.mem_univ _, ?_, hx⟩⟩
      have he : ((e (e.symm ⟨y, hyS⟩) : Metric.closedBall (0 : E) M) : E) = y :=
        congrArg (fun z : S ↦ ((z : Metric.closedBall (0 : E) M) : E)) (e.apply_symm_apply ⟨y, hyS⟩)
      simpa only [he] using hyx
    refine ⟨Sx.min' hSx, (Finset.mem_filter.1 (Finset.min'_mem Sx hSx)).2, fun hmem ↦ ?_⟩
    simp only [mem_iUnion, exists_prop] at hmem; obtain ⟨j, hjm, hxj⟩ := hmem
    exact (Finset.min'_le Sx j (Finset.mem_filter.2 ⟨Finset.mem_univ j, hxj⟩)).not_gt hjm
  let Q : Fin (K + 1) → Set E := Fin.snoc Q₀ (Metric.ball (0 : E) M)ᶜ
  let c : Fin (K + 1) → E :=
    Fin.snoc (fun i : Fin K ↦ ((e i : Metric.closedBall (0 : E) M) : E)) 0
  have hQ_meas : ∀ i : Fin (K + 1), MeasurableSet (Q i) :=
    Fin.lastCases (by simpa only [Q, Fin.snoc_last] using measurableSet_ball.compl)
      fun i ↦ by simpa only [Q, Fin.snoc_castSucc] using hQ₀_meas i
  have hQ_disj : Pairwise (Disjoint on Q) := by
    intro i j hij
    refine Fin.lastCases (motive := fun i ↦ i ≠ j → Disjoint (Q i) (Q j)) ?_ ?_ i hij
    · intro hnj; obtain ⟨j', rfl⟩ := Fin.exists_castSucc_eq.2 hnj.symm
      simpa only [Q, Fin.snoc_last, Fin.snoc_castSucc] using
        disjoint_compl_left.mono_right fun x hx ↦ (hQ₀_sub j' hx).2
    · intro i' hij'
      refine Fin.lastCases (motive := fun j ↦ i'.castSucc ≠ j → Disjoint (Q i'.castSucc) (Q j))
        ?_ ?_ j hij'
      · intro _; simpa only [Q, Fin.snoc_last, Fin.snoc_castSucc] using
          disjoint_compl_right.mono_left fun x hx ↦ (hQ₀_sub i' hx).2
      · intro j' hij''; simpa only [Q, Fin.snoc_castSucc] using
          hQ₀_disj fun h ↦ hij'' (congrArg Fin.castSucc h)
  have hQ_cover : (⋃ i : Fin (K + 1), Q i) = Set.univ := by
    ext x; simp only [mem_iUnion, mem_univ, iff_true]
    by_cases hx : x ∈ Metric.ball (0 : E) M
    · obtain ⟨i, hi⟩ := mem_iUnion.1 (hQ₀_union.symm ▸ hx)
      exact ⟨i.castSucc, by simpa only [Q, Fin.snoc_castSucc] using hi⟩
    · exact ⟨Fin.last K, by simpa only [Q, Fin.snoc_last, mem_compl_iff] using hx⟩
  have hc_norm : ∀ i : Fin (K + 1), ‖c i‖ ≤ M :=
    Fin.lastCases (by simpa only [c, Fin.snoc_last, norm_zero] using hM) fun i ↦ by
      simpa only [c, Fin.snoc_castSucc, Metric.mem_closedBall, dist_zero_right] using
        (e i).val.property
  refine ⟨K, Q, c, hQ_meas, hQ_disj, hQ_cover, hc_norm, fun i ↦ ?_, by simp [Q], by simp [c]⟩
  simpa only [Q, c, Fin.snoc_castSucc] using hQ₀_sub i

end ProperBallCovering

/-! ### 2. Residual discrete coupling and finite-grid $W_1$--$\ell_1$ bound -/

section ResidualCoupling

variable {ι : Type*} [Fintype ι]

/-- Explicit discrete coupling matrix keeping `min (w₁ i) (w₂ i)` on the diagonal `(i, i)` and
pairing residual positive/negative excesses. -/
def residualCoupling [DecidableEq ι] (w₁ w₂ : ι → ℝ) (i j : ι) : ℝ :=
  (if i = j then min (w₁ i) (w₂ i) else 0) +
    max (w₁ i - w₂ i) 0 * max (w₂ j - w₁ j) 0 / ∑ k, max (w₁ k - w₂ k) 0

/-- Definitional equation for `MeasureTheory.residualCoupling`. -/
theorem residualCoupling_def [DecidableEq ι] (w₁ w₂ : ι → ℝ) (i j : ι) :
    residualCoupling w₁ w₂ i j = (if i = j then min (w₁ i) (w₂ i) else 0) +
      max (w₁ i - w₂ i) 0 * max (w₂ j - w₁ j) 0 / ∑ k, max (w₁ k - w₂ k) 0 := rfl

/-- Nonnegativity of `MeasureTheory.residualCoupling w₁ w₂` for nonnegative weight vectors. -/
theorem residualCoupling_nonneg [DecidableEq ι] {w₁ w₂ : ι → ℝ} (hw₁ : ∀ i, 0 ≤ w₁ i)
    (hw₂ : ∀ i, 0 ≤ w₂ i) (i j : ι) : 0 ≤ residualCoupling w₁ w₂ i j := by
  rw [residualCoupling_def]
  refine add_nonneg ?_ (div_nonneg (mul_nonneg (le_max_right _ _) (le_max_right _ _))
    (Finset.sum_nonneg fun _ _ ↦ le_max_right _ _))
  split_ifs; exacts [le_min (hw₁ i) (hw₂ i), le_rfl]

private lemma sum_posPart_sub_eq_sum_posPart_sub_symm {w₁ w₂ : ι → ℝ} (hw₁ : IsWeightVec w₁)
    (hw₂ : IsWeightVec w₂) : ∑ k, max (w₂ k - w₁ k) 0 = ∑ k, max (w₁ k - w₂ k) 0 := by
  have hdiff : ∑ k, (max (w₁ k - w₂ k) 0 - max (w₂ k - w₁ k) 0) = 0 := by
    have hpt : ∀ k, max (w₁ k - w₂ k) 0 - max (w₂ k - w₁ k) 0 = w₁ k - w₂ k := fun k ↦ by
      rcases le_total (w₁ k) (w₂ k) with h | h <;> simp [sub_nonpos.2, sub_nonneg.2, h]
    simp_rw [hpt, Finset.sum_sub_distrib, hw₁.sum_eq_one, hw₂.sum_eq_one, sub_self]
  rw [Finset.sum_sub_distrib, sub_eq_zero] at hdiff; exact hdiff.symm

private lemma sum_abs_sub_eq_two_mul_sum_posPart (w₁ w₂ : ι → ℝ) (hw₁ : IsWeightVec w₁)
    (hw₂ : IsWeightVec w₂) : ∑ k, |w₁ k - w₂ k| = 2 * ∑ k, max (w₁ k - w₂ k) 0 := by
  have hpt : ∀ k, |w₁ k - w₂ k| = max (w₁ k - w₂ k) 0 + max (w₂ k - w₁ k) 0 := fun k ↦ by
    rcases le_total (w₁ k) (w₂ k) with h | h
    · rw [abs_of_nonpos (sub_nonpos.2 h), max_eq_right (sub_nonpos.2 h),
        max_eq_left (sub_nonneg.2 h), zero_add, neg_sub]
    · rw [abs_of_nonneg (sub_nonneg.2 h), max_eq_left (sub_nonneg.2 h),
        max_eq_right (sub_nonpos.2 h), add_zero]
  simp_rw [hpt, Finset.sum_add_distrib, sum_posPart_sub_eq_sum_posPart_sub_symm hw₁ hw₂, two_mul]

/-- `MeasureTheory.residualCoupling w₁ w₂` is a `MeasureTheory.IsDiscreteCoupling` of `w₁`
and `w₂`. -/
theorem isDiscreteCoupling_residualCoupling [DecidableEq ι] {w₁ w₂ : ι → ℝ}
    (hw₁ : IsWeightVec w₁) (hw₂ : IsWeightVec w₂) :
    IsDiscreteCoupling w₁ w₂ (residualCoupling w₁ w₂) := by
  let r : ℝ := ∑ k, max (w₁ k - w₂ k) 0
  have hr_symm : ∑ k, max (w₂ k - w₁ k) 0 = r := sum_posPart_sub_eq_sum_posPart_sub_symm hw₁ hw₂
  have hr_nonneg : 0 ≤ r := Finset.sum_nonneg fun _ _ ↦ le_max_right _ _
  have hmin_add : ∀ a b : ℝ, min a b + max (a - b) 0 = a := fun a b ↦ by
    rcases le_total a b with h | h
    · rw [min_eq_left h, max_eq_right (sub_nonpos.2 h), add_zero]
    · rw [min_eq_right h, max_eq_left (sub_nonneg.2 h), add_sub_cancel]
  have hEq_of_r0 : r = 0 → ∀ k, w₁ k = w₂ k := fun hr0 k ↦ by
    have hpos : ∀ m, w₁ m ≤ w₂ m := fun m ↦ by
      have hm0 : max (w₁ m - w₂ m) 0 = 0 := le_antisymm ((Finset.single_le_sum
        (fun m' _ ↦ le_max_right (w₁ m' - w₂ m') 0) (Finset.mem_univ m)).trans hr0.le)
        (le_max_right _ _)
      linarith [le_max_left (w₁ m - w₂ m) 0]
    have hdiff0 : ∑ m, (w₂ m - w₁ m) = 0 := by
      rw [Finset.sum_sub_distrib, hw₂.sum_eq_one, hw₁.sum_eq_one, sub_self]
    linarith [(Finset.sum_eq_zero_iff_of_nonneg (fun m _ ↦ sub_nonneg.2 (hpos m))).1 hdiff0 k
      (Finset.mem_univ k)]
  refine ⟨residualCoupling_nonneg hw₁.nonneg hw₂.nonneg, fun i ↦ ?_, fun j ↦ ?_⟩
  · simp only [residualCoupling_def, Finset.sum_add_distrib, Finset.sum_ite_eq, Finset.mem_univ,
      ↓reduceIte, ← Finset.sum_div, ← Finset.mul_sum, hr_symm]
    rcases eq_or_lt_of_le hr_nonneg with hr0 | hr_pos
    · rw [show (∑ k, max (w₁ k - w₂ k) 0) = 0 from hr0.symm, div_zero, add_zero,
        hEq_of_r0 hr0.symm i, min_self]
    · rw [mul_div_cancel_right₀ _ hr_pos.ne', hmin_add]
  · simp only [residualCoupling_def, Finset.sum_add_distrib, Finset.sum_ite_eq', Finset.mem_univ,
      ↓reduceIte, ← Finset.sum_div, ← Finset.sum_mul]
    rcases eq_or_lt_of_le hr_nonneg with hr0 | hr_pos
    · rw [show (∑ k, max (w₁ k - w₂ k) 0) = 0 from hr0.symm, div_zero, add_zero,
        hEq_of_r0 hr0.symm j, min_self]
    · rw [show ∑ k, max (w₁ k - w₂ k) 0 = r from rfl, mul_comm r _,
        mul_div_cancel_right₀ _ hr_pos.ne', min_comm, hmin_add]

/-- **Finite-grid $W_1$--$\ell_1$ bound on pseudometric spaces.** If `dist (c i) (c j) ≤ D` for
all `i, j`, then `W₁(finiteProbMeasure c w₁, finiteProbMeasure c w₂) ≤ (D / 2) ∑ i, |w₁ i - w₂ i|`.
-/
theorem wassersteinEDist_one_finiteProbMeasure_le_of_dist_le {X : Type*} [PseudoMetricSpace X]
    [MeasurableSpace X] [MeasurableSingletonClass X] (c : ι → X) {w₁ w₂ : ι → ℝ}
    (hw₁ : IsWeightVec w₁) (hw₂ : IsWeightVec w₂) {D : ℝ} (hD : ∀ i j, dist (c i) (c j) ≤ D) :
    TauCeti.wassersteinEDist 1 (finiteProbMeasure c w₁) (finiteProbMeasure c w₂) ≤
      ENNReal.ofReal ((D / 2) * ∑ i, |w₁ i - w₂ i|) := by
  classical
  have hW := isDiscreteCoupling_residualCoupling hw₁ hw₂
  have hle := wassersteinEDist_finiteProbMeasure_rpow_le_of_isDiscreteCoupling
    one_ne_zero ENNReal.one_ne_top c c hW
  simp only [ENNReal.toReal_one, ENNReal.rpow_one] at hle
  refine hle.trans ?_
  have hterm : ∀ i j, ENNReal.ofReal (residualCoupling w₁ w₂ i j) * edist (c i) (c j) =
      ENNReal.ofReal (residualCoupling w₁ w₂ i j * dist (c i) (c j)) :=
    fun i j ↦ by rw [edist_dist, ENNReal.ofReal_mul (hW.nonneg i j)]
  simp_rw [hterm, ← ENNReal.ofReal_sum_of_nonneg (fun j _ ↦ mul_nonneg (hW.nonneg _ j) dist_nonneg),
    ← ENNReal.ofReal_sum_of_nonneg (fun i _ ↦ Finset.sum_nonneg fun j _ ↦
      mul_nonneg (hW.nonneg i j) dist_nonneg)]
  refine ENNReal.ofReal_le_ofReal ?_
  let r : ℝ := ∑ k, max (w₁ k - w₂ k) 0
  have hr_symm : ∑ k, max (w₂ k - w₁ k) 0 = r := sum_posPart_sub_eq_sum_posPart_sub_symm hw₁ hw₂
  have hr_nonneg : 0 ≤ r := Finset.sum_nonneg fun _ _ ↦ le_max_right _ _
  have hcost_pt : ∀ i j, residualCoupling w₁ w₂ i j * dist (c i) (c j) ≤
      (max (w₁ i - w₂ i) 0 * max (w₂ j - w₁ j) 0 / r) * D := fun i j ↦ by
    rw [residualCoupling_def, add_mul]
    have hdiag : (if i = j then min (w₁ i) (w₂ i) else 0) * dist (c i) (c j) = 0 := by
      split_ifs with hij <;> simp [hij]
    rw [hdiag, zero_add]
    exact mul_le_mul_of_nonneg_left (hD i j)
      (div_nonneg (mul_nonneg (le_max_right _ _) (le_max_right _ _)) hr_nonneg)
  calc
    ∑ i, ∑ j, residualCoupling w₁ w₂ i j * dist (c i) (c j)
        ≤ ∑ i, ∑ j, (max (w₁ i - w₂ i) 0 * max (w₂ j - w₁ j) 0 / r) * D :=
          Finset.sum_le_sum fun i _ ↦ Finset.sum_le_sum fun j _ ↦ hcost_pt i j
    _ = (r * r / r) * D := by
          simp_rw [← Finset.sum_mul, ← Finset.sum_div, ← Finset.mul_sum, hr_symm]
          rw [← Finset.sum_mul]
    _ = (D / 2) * ∑ i, |w₁ i - w₂ i| := by
          rw [sum_abs_sub_eq_two_mul_sum_posPart w₁ w₂ hw₁ hw₂]
          rcases eq_or_lt_of_le hr_nonneg with hr0 | hr_pos
          · have hr0' : ∑ k, max (w₁ k - w₂ k) 0 = 0 := hr0.symm
            rw [show r = 0 from hr0', zero_mul, zero_div, zero_mul, hr0', mul_zero, mul_zero]
          · rw [mul_div_cancel_right₀ _ hr_pos.ne']; ring

/-- **Finite-grid $W_1$--$\ell_1$ bound on normed groups.** If `‖c i‖ ≤ B` for all `i`, then
`W₁(finiteProbMeasure c w₁, finiteProbMeasure c w₂) ≤ B * ∑ i, |w₁ i - w₂ i|`. -/
theorem wassersteinEDist_one_finiteProbMeasure_le_of_norm_le {E : Type*} [NormedAddCommGroup E]
    [MeasurableSpace E] [MeasurableSingletonClass E] (c : ι → E) {w₁ w₂ : ι → ℝ}
    (hw₁ : IsWeightVec w₁) (hw₂ : IsWeightVec w₂) {B : ℝ} (hB : ∀ i, ‖c i‖ ≤ B) :
    TauCeti.wassersteinEDist 1 (finiteProbMeasure c w₁) (finiteProbMeasure c w₂) ≤
      ENNReal.ofReal (B * ∑ i, |w₁ i - w₂ i|) := by
  have h := wassersteinEDist_one_finiteProbMeasure_le_of_dist_le c hw₁ hw₂ fun i j ↦ by
    calc dist (c i) (c j) = ‖c i - c j‖ := dist_eq_norm _ _
      _ ≤ ‖c i‖ + ‖c j‖ := norm_sub_le _ _
      _ ≤ B + B := add_le_add (hB i) (hB j)
      _ = 2 * B := (two_mul B).symm
  rwa [mul_div_cancel_left₀ B two_ne_zero] at h

/-- Real-valued finite-grid $W_1$--$\ell_1$ bound on normed groups. -/
theorem wassersteinEDist_one_finiteProbMeasure_toReal_le_of_norm_le {E : Type*}
    [NormedAddCommGroup E] [MeasurableSpace E] [MeasurableSingletonClass E] (c : ι → E)
    {w₁ w₂ : ι → ℝ} (hw₁ : IsWeightVec w₁) (hw₂ : IsWeightVec w₂) {B : ℝ}
    (hB : ∀ i, ‖c i‖ ≤ B) :
    (TauCeti.wassersteinEDist 1 (finiteProbMeasure c w₁) (finiteProbMeasure c w₂)).toReal ≤
      B * ∑ i, |w₁ i - w₂ i| :=
  ENNReal.toReal_le_of_le_ofReal (mul_nonneg ((norm_nonneg (c hw₁.nonempty.some)).trans (hB _))
    (Finset.sum_nonneg fun _ _ ↦ abs_nonneg _))
    (wassersteinEDist_one_finiteProbMeasure_le_of_norm_le c hw₁ hw₂ hB)

end ResidualCoupling

/-! ### 3. Binomial $L^1$ concentration under `Measure.pi` -/

section BinomialL1

private lemma abs_integral_le_sqrt_integral_sq {Ω : Type*} [MeasurableSpace Ω] (P : Measure Ω)
    [IsProbabilityMeasure P] {g : Ω → ℝ} (hg : Integrable (fun ω ↦ g ω ^ 2) P)
    (hg1 : Integrable g P) : ∫ ω, |g ω| ∂P ≤ Real.sqrt (∫ ω, g ω ^ 2 ∂P) := by
  let m : ℝ := ∫ ω, |g ω| ∂P
  have hnonneg : 0 ≤ ∫ ω, (|g ω| - m) ^ 2 ∂P := integral_nonneg fun _ ↦ sq_nonneg _
  have hpt : ∀ ω, (|g ω| - m) ^ 2 = (g ω ^ 2 - 2 * m * |g ω|) + m ^ 2 := fun ω ↦ by
    rw [sub_sq, sq_abs]; ring
  simp_rw [hpt] at hnonneg
  have hsub : Integrable (fun ω ↦ g ω ^ 2 - 2 * m * |g ω|) P := hg.sub (hg1.abs.const_mul (2 * m))
  rw [integral_add hsub (integrable_const _), integral_sub hg (hg1.abs.const_mul (2 * m)),
    integral_const_mul, integral_const, Measure.real_def, measure_univ, ENNReal.toReal_one,
    one_smul] at hnonneg
  exact Real.le_sqrt_of_sq_le (by dsimp only [m] at hnonneg ⊢; linarith)

private lemma quantizedWeights_empiricalMeasureOfFintype {X : Type*} [MeasurableSpace X]
    {ι κ : Type*} [Fintype ι] [Nonempty ι] {Q : κ → Set X} {i : κ} (hQi : MeasurableSet (Q i))
    (x : ι → X) :
    quantizedWeights (TauCeti.Probability.empiricalMeasureOfFintype x : Measure X) Q i =
      (Fintype.card ι : ℝ)⁻¹ * ∑ j : ι, (Q i).indicator 1 (x j) := by
  rw [quantizedWeights_def, TauCeti.Probability.empiricalMeasureOfFintype_apply hQi,
    ENNReal.toReal_mul, ENNReal.toReal_inv, ENNReal.toReal_natCast,
    ENNReal.toReal_sum (fun j _ ↦ by by_cases hx : x j ∈ Q i <;> simp [hx])]
  congr 1; refine Finset.sum_congr rfl fun j _ ↦ ?_; by_cases hx : x j ∈ Q i <;> simp [hx]

private lemma integrable_abs_quantizedWeights_empirical_sub {X : Type*} [MeasurableSpace X]
    (μ : Measure X) [IsProbabilityMeasure μ] {ι κ : Type*} [Fintype ι] [Nonempty ι]
    {Q : κ → Set X} (hQ_meas : ∀ i, MeasurableSet (Q i)) (i : κ) :
    Integrable (fun x : ι → X ↦
      |quantizedWeights (TauCeti.Probability.empiricalMeasureOfFintype x : Measure X) Q i -
        quantizedWeights μ Q i|) (Measure.pi fun _ : ι ↦ μ) := by
  have hm : Measurable fun x : ι → X ↦
      |((Fintype.card ι : ℝ)⁻¹ * ∑ j : ι, (Q i).indicator 1 (x j)) - μ.real (Q i)| :=
    continuous_abs.measurable.comp (((Finset.measurable_sum _ fun j _ ↦
      (measurable_const.indicator (hQ_meas i)).comp (measurable_pi_apply j)).const_mul _).sub
      measurable_const)
  have hrew : ∀ x : ι → X,
      |quantizedWeights (TauCeti.Probability.empiricalMeasureOfFintype x : Measure X) Q i -
          quantizedWeights μ Q i| =
        |((Fintype.card ι : ℝ)⁻¹ * ∑ j : ι, (Q i).indicator 1 (x j)) - μ.real (Q i)| :=
    fun x ↦ by rw [quantizedWeights_empiricalMeasureOfFintype (hQ_meas i), quantizedWeights_def,
      Measure.real_def]
  refine (integrable_const (2 : ℝ)).mono'
    (by simpa only [hrew] using hm.aestronglyMeasurable) (ae_of_all _ fun x ↦ ?_)
  rw [Real.norm_eq_abs, abs_abs, abs_le]
  have hle : ∀ (ν : Measure X) [IsProbabilityMeasure ν], quantizedWeights ν Q i ≤ 1 := fun ν _ ↦ by
    rw [quantizedWeights_def]
    exact (ENNReal.toReal_mono (measure_ne_top _ univ)
      (measure_mono (subset_univ (Q i)))).trans_eq (by simp)
  have h1 := ENNReal.toReal_nonneg (a := (TauCeti.Probability.empiricalMeasureOfFintype x :
    Measure X) (Q i))
  have h1' := hle (TauCeti.Probability.empiricalMeasureOfFintype x : Measure X)
  have h2 := ENNReal.toReal_nonneg (a := μ (Q i))
  have h2' := hle μ
  rw [← quantizedWeights_def] at h1 h2; constructor <;> linarith

/-- **Binomial $L^1$ bound under product measure.** The expected absolute deviation of the
empirical frequency `(card ι)⁻¹ * ∑ j, S.indicator 1 (x j)` from `μ.real S` under
`Measure.pi (fun _ : ι ↦ μ)` is at most `1 / (2 * Real.sqrt (Fintype.card ι))`. -/
theorem integral_abs_empiricalFreq_sub_measureReal_le {X : Type*} [MeasurableSpace X]
    (μ : Measure X) [IsProbabilityMeasure μ] {ι : Type*} [Fintype ι] [Nonempty ι]
    {S : Set X} (hS : MeasurableSet S) :
    ∫ x : ι → X, |((Fintype.card ι : ℝ)⁻¹ * ∑ j : ι, S.indicator 1 (x j)) - μ.real S|
      ∂(Measure.pi fun _ : ι ↦ μ) ≤ 1 / (2 * Real.sqrt (Fintype.card ι)) := by
  classical
  let P : Measure (ι → X) := Measure.pi fun _ : ι ↦ μ
  let p : ℝ := μ.real S
  let f : X → ℝ := fun y ↦ S.indicator 1 y - p
  have hf_meas : Measurable f := (measurable_const.indicator hS).sub measurable_const
  have hf_bound : ∀ y, |f y| ≤ 1 := fun y ↦ by
    have hp0 : 0 ≤ p := measureReal_nonneg
    have hp1 : p ≤ 1 := by
      simpa only [p, Measure.real_def, measure_univ, ENNReal.toReal_one] using
        measureReal_mono (μ := μ) (subset_univ S)
    by_cases hy : y ∈ S
    · simp only [f, indicator_of_mem hy, Pi.one_apply, abs_le]; constructor <;> linarith
    · simpa only [f, indicator_of_notMem hy, zero_sub, abs_neg, abs_of_nonneg hp0] using hp1
  have hf_int : Integrable f μ := (integrable_const (1 : ℝ)).mono' hf_meas.aestronglyMeasurable
    (ae_of_all _ fun y ↦ by simpa only [Real.norm_eq_abs] using hf_bound y)
  have hf_sq_int : Integrable (fun y ↦ f y ^ 2) μ :=
    (integrable_const (1 : ℝ)).mono' (hf_meas.pow_const 2).aestronglyMeasurable
      (ae_of_all _ fun y ↦ by
        rw [Real.norm_of_nonneg (sq_nonneg _)]
        simpa only [sq_abs, one_pow] using pow_le_pow_left₀ (abs_nonneg _) (hf_bound y) 2)
  have hind_int : Integrable (S.indicator (1 : X → ℝ)) μ :=
    (integrable_indicator_iff hS).2 (integrableOn_const (hs := measure_ne_top μ S))
  have hf_mean : ∫ y, f y ∂μ = 0 := by
    rw [integral_sub hind_int (integrable_const p), integral_indicator_one hS, integral_const]
    simp [Measure.real_def, p]
  have hf_var_le : ∫ y, f y ^ 2 ∂μ ≤ 1 / 4 := by
    have hpt : ∀ y, f y ^ 2 = (1 - 2 * p) * S.indicator 1 y + p ^ 2 := fun y ↦ by
      by_cases hy : y ∈ S
      · simp [f, hy]; ring
      · simp [f, hy]
    simp_rw [hpt]
    rw [integral_add (hind_int.const_mul _) (integrable_const _), integral_const_mul,
      integral_indicator_one hS, integral_const]
    simp only [Measure.real_def, measure_univ, ENNReal.toReal_one, smul_eq_mul, one_mul]
    dsimp only [p]; rw [Measure.real_def]; nlinarith [sq_nonneg ((μ S).toReal - 1 / 2)]
  let n : ℝ := Fintype.card ι
  have hn_pos : 0 < n := Nat.cast_pos.2 Fintype.card_pos
  let g : (ι → X) → ℝ := fun x ↦ n⁻¹ * ∑ j : ι, f (x j)
  have hg_eq : ∀ x : ι → X,
      ((Fintype.card ι : ℝ)⁻¹ * ∑ j : ι, S.indicator 1 (x j)) - μ.real S = g x := fun x ↦ by
    simp only [g, f, Finset.sum_sub_distrib, Finset.sum_const, Finset.card_univ, nsmul_eq_mul,
      mul_sub, n]; rw [← mul_assoc, inv_mul_cancel₀ hn_pos.ne', one_mul]
  simp_rw [hg_eq]
  have hg_int : Integrable g P :=
    (integrable_finsetSum _ fun j _ ↦ integrable_comp_eval hf_int).const_mul _
  have hprod_int : ∀ j k : ι, Integrable (fun x : ι → X ↦ f (x j) * f (x k)) P := fun j k ↦
    (integrable_const (1 : ℝ)).mono' (((hf_meas.comp (measurable_pi_apply j)).mul
      (hf_meas.comp (measurable_pi_apply k))).aestronglyMeasurable) (ae_of_all _ fun x ↦ by
        rw [Real.norm_eq_abs, abs_mul]
        simpa only [mul_one] using mul_le_mul (hf_bound (x j)) (hf_bound (x k))
          (abs_nonneg _) zero_le_one)
  have hg_sq_eq : ∀ x : ι → X, g x ^ 2 = n⁻¹ ^ 2 * ∑ j : ι, ∑ k : ι, f (x j) * f (x k) :=
    fun x ↦ by
      dsimp only [g]; rw [mul_pow, sq, sq]; congr 1; rw [Finset.sum_mul]; simp only [Finset.mul_sum]
  have hg_sq_int : Integrable (fun x : ι → X ↦ g x ^ 2) P := by
    simp_rw [hg_sq_eq]
    exact (integrable_finsetSum _ fun j _ ↦
      integrable_finsetSum _ fun k _ ↦ hprod_int j k).const_mul _
  have hcross : ∀ j k : ι, j ≠ k → ∫ x : ι → X, f (x j) * f (x k) ∂P = 0 := fun j k hjk ↦ by
    let h : ι → X → ℝ := fun i y ↦ if i = j then f y else if i = k then f y else 1
    have hpt : ∀ x : ι → X, f (x j) * f (x k) = ∏ i : ι, h i (x i) := fun x ↦ by
      rw [← Finset.mul_prod_erase Finset.univ _ (Finset.mem_univ j),
        ← Finset.mul_prod_erase (Finset.univ.erase j) _
          (Finset.mem_erase.2 ⟨hjk.symm, Finset.mem_univ k⟩)]
      have hrest : ∏ i ∈ (Finset.univ.erase j).erase k, h i (x i) = 1 := Finset.prod_eq_one
        fun i hi ↦ by
          simp [h, (Finset.mem_erase.1 hi).1, (Finset.mem_erase.1 (Finset.mem_erase.1 hi).2).1]
      simp [h, hjk.symm, hrest]
    simp_rw [hpt, P, integral_fintype_prod_eq_prod]
    exact Finset.prod_eq_zero (Finset.mem_univ j) (by simp [h, hf_mean])
  have hg_var : ∫ x : ι → X, g x ^ 2 ∂P ≤ n⁻¹ * (1 / 4) := by
    simp_rw [hg_sq_eq]
    rw [integral_const_mul, integral_finsetSum _ fun j _ ↦
      integrable_finsetSum _ fun k _ ↦ hprod_int j k]
    have hsum : ∑ j : ι, ∫ x : ι → X, ∑ k : ι, f (x j) * f (x k) ∂P =
        ∑ _j : ι, ∫ y, f y ^ 2 ∂μ := Finset.sum_congr rfl fun j _ ↦ by
      rw [integral_finsetSum _ fun k _ ↦ hprod_int j k,
        Finset.sum_eq_single j (fun k _ hkj ↦ hcross j k hkj.symm) (by simp)]
      simp_rw [← sq]
      exact integral_comp_eval (μ := fun _ : ι ↦ μ) hf_sq_int.aestronglyMeasurable
    rw [hsum, Finset.sum_const, Finset.card_univ, nsmul_eq_mul, ← mul_assoc,
      show n⁻¹ ^ 2 * n = n⁻¹ by rw [sq, mul_assoc, inv_mul_cancel₀ hn_pos.ne', mul_one]]
    exact mul_le_mul_of_nonneg_left hf_var_le (inv_nonneg.2 hn_pos.le)
  refine (abs_integral_le_sqrt_integral_sq P hg_sq_int hg_int).trans
    ((Real.sqrt_le_sqrt hg_var).trans_eq ?_)
  rw [Real.sqrt_mul (inv_nonneg.2 hn_pos.le), Real.sqrt_inv,
    show (1 / 4 : ℝ) = (1 / 2) ^ 2 by norm_num, Real.sqrt_sq (by norm_num),
    inv_mul_eq_div, div_eq_div_iff (Real.sqrt_ne_zero'.2 hn_pos)
      (mul_ne_zero two_ne_zero (Real.sqrt_ne_zero'.2 hn_pos))]; ring

/-- Expected $\ell_1$ deviation of quantized empirical weights from true cell weights over a finite
measurable partition `Q : κ → Set X` under `Measure.pi (fun _ : ι ↦ μ)`. -/
theorem integral_sum_abs_quantizedWeights_empirical_sub_le {X : Type*} [MeasurableSpace X]
    (μ : Measure X) [IsProbabilityMeasure μ] {ι κ : Type*} [Fintype ι] [Nonempty ι] [Fintype κ]
    {Q : κ → Set X} (hQ_meas : ∀ i, MeasurableSet (Q i)) :
    ∫ x : ι → X,
        ∑ i : κ, |quantizedWeights (TauCeti.Probability.empiricalMeasureOfFintype x : Measure X) Q i
          - quantizedWeights μ Q i|
      ∂(Measure.pi fun _ : ι ↦ μ) ≤
      (Fintype.card κ : ℝ) / (2 * Real.sqrt (Fintype.card ι)) := by
  rw [integral_finsetSum _ fun i _ ↦ integrable_abs_quantizedWeights_empirical_sub μ hQ_meas i]
  calc
    ∑ i : κ, ∫ x : ι → X,
        |quantizedWeights (TauCeti.Probability.empiricalMeasureOfFintype x : Measure X) Q i -
          quantizedWeights μ Q i| ∂(Measure.pi fun _ : ι ↦ μ)
        ≤ ∑ _i : κ, (1 / (2 * Real.sqrt (Fintype.card ι))) := by
          refine Finset.sum_le_sum fun i _ ↦ ?_
          simp_rw [quantizedWeights_empiricalMeasureOfFintype (hQ_meas i), quantizedWeights_def,
            ← Measure.real_def]
          exact integral_abs_empiricalFreq_sub_measureReal_le μ (hQ_meas i)
    _ = (Fintype.card κ : ℝ) / (2 * Real.sqrt (Fintype.card ι)) := by
          simp [Finset.sum_const]; ring

end BinomialL1

/-! ### 4. Measurability and uniform empirical $W_1$ convergence over moment balls -/

section EmpiricalRate

/-- Giry measurability of `x ↦ TauCeti.wassersteinEDist p μ (empiricalMeasureOfFintype x)`. -/
@[fun_prop]
theorem measurable_wassersteinEDist_empiricalMeasureOfFintype {X : Type*} [PseudoEMetricSpace X]
    [PolishSpace X] [MeasurableSpace X] [BorelSpace X] {ι : Type*} [Fintype ι] [Nonempty ι]
    (p : ℝ≥0∞) (μ : Measure X) [IsProbabilityMeasure μ] :
    Measurable fun x : ι → X ↦
      TauCeti.wassersteinEDist p μ (TauCeti.Probability.empiricalMeasureOfFintype x : Measure X) :=
  (TauCeti.measurable_wassersteinEDist p).comp
    (measurable_const (a := (⟨μ, inferInstance⟩ : ProbabilityMeasure X)).prodMk
      TauCeti.Probability.measurable_empiricalMeasureOfFintype)

/-- Real-valued Giry measurability of empirical Wasserstein distances. -/
@[fun_prop]
theorem measurable_wassersteinEDist_toReal_empiricalMeasureOfFintype {X : Type*}
    [PseudoEMetricSpace X] [PolishSpace X] [MeasurableSpace X] [BorelSpace X] {ι : Type*}
    [Fintype ι] [Nonempty ι] (p : ℝ≥0∞) (μ : Measure X) [IsProbabilityMeasure μ] :
    Measurable fun x : ι → X ↦
      (TauCeti.wassersteinEDist p μ
        (TauCeti.Probability.empiricalMeasureOfFintype x : Measure X)).toReal :=
  (measurable_wassersteinEDist_empiricalMeasureOfFintype p μ).ennreal_toReal

/-- First-moment tail bound:
`∫ x in {x | M ≤ ‖x‖}, ‖x‖ ∂μ ≤ moment p.toReal μ / M ^ (p.toReal - 1)` for `1 ≤ p.toReal`. -/
theorem setIntegral_norm_le_of_hasFiniteMoment {E : Type*} [NormedAddCommGroup E]
    [MeasurableSpace E] [OpensMeasurableSpace E] {p : ℝ≥0∞} (hp : 1 ≤ p.toReal)
    {μ : Measure E} [IsFiniteMeasure μ] (hμ : TauCeti.HasFiniteMoment p μ) {M : ℝ}
    (hM : 0 < M) :
    ∫ x in {x : E | M ≤ ‖x‖}, ‖x‖ ∂μ ≤ moment p.toReal μ / M ^ (p.toReal - 1) := by
  have hint1 : Integrable (fun x : E ↦ ‖x‖) μ := by
    simpa only [Real.rpow_one] using integrable_norm_rpow_of_hasFiniteMoment hμ zero_le_one hp
  have hintp : Integrable (fun x : E ↦ ‖x‖ ^ p.toReal) μ :=
    integrable_norm_rpow_of_hasFiniteMoment hμ (zero_le_one.trans hp) le_rfl
  have hs : MeasurableSet {x : E | M ≤ ‖x‖} :=
    measurableSet_le measurable_const continuous_norm.measurable
  have hden : 0 < M ^ (p.toReal - 1) := Real.rpow_pos_of_pos hM _
  calc
    ∫ x in {x : E | M ≤ ‖x‖}, ‖x‖ ∂μ
        ≤ ∫ x in {x : E | M ≤ ‖x‖}, ‖x‖ ^ p.toReal / M ^ (p.toReal - 1) ∂μ :=
          setIntegral_mono_on hint1.integrableOn (hintp.div_const _).integrableOn hs fun x hx ↦ by
            simpa only [Real.rpow_one] using norm_rpow_le_norm_rpow_div_rpow hM hx hp
    _ = (∫ x in {x : E | M ≤ ‖x‖}, ‖x‖ ^ p.toReal ∂μ) / M ^ (p.toReal - 1) := integral_div _ _
    _ ≤ (∫ x, ‖x‖ ^ p.toReal ∂μ) / M ^ (p.toReal - 1) :=
          div_le_div_of_nonneg_right
            (setIntegral_le_integral hintp (ae_of_all _ fun _ ↦ by positivity)) hden.le
    _ = moment p.toReal μ / M ^ (p.toReal - 1) := by rw [moment_def]

private lemma quantizeMap_displacement_le {E : Type*} [NormedAddCommGroup E] {K : ℕ}
    {Q : Fin (K + 1) → Set E} (hQ_disj : Pairwise (Disjoint on Q))
    (hQ_cover : (⋃ i, Q i) = Set.univ) {c : Fin (K + 1) → E} {M ε : ℝ}
    (hQ_ball : ∀ i : Fin K, Q i.castSucc ⊆ Metric.ball (c i.castSucc) ε ∩ Metric.ball 0 M)
    (hQ_last : Q (Fin.last K) = (Metric.ball (0 : E) M)ᶜ) (hc_last : c (Fin.last K) = 0)
    (x : E) :
    ‖x - quantizeMap Q c x‖ ≤ (Metric.ball (0 : E) M).indicator (fun _ ↦ ε) x +
      (Metric.ball (0 : E) M)ᶜ.indicator (fun y ↦ ‖y‖) x := by
  by_cases hx : x ∈ Metric.ball (0 : E) M
  · obtain ⟨i, hi⟩ := mem_iUnion.1 (hQ_cover ▸ mem_univ x)
    refine Fin.lastCases (motive := fun i ↦ x ∈ Q i → _)
      (fun hil ↦ by rw [hQ_last] at hil; exact absurd hx hil) (fun i' hii' ↦ ?_) i hi
    rw [quantizeMap_of_mem hQ_disj c hii', indicator_of_mem hx,
      indicator_of_notMem (by simp [hx]), add_zero, ← dist_eq_norm]
    exact (Metric.mem_ball.1 (hQ_ball i' hii').1).le
  · have hil : x ∈ Q (Fin.last K) := by rw [hQ_last]; exact mem_compl hx
    rw [quantizeMap_of_mem hQ_disj c hil, hc_last, sub_zero, indicator_of_notMem hx,
      indicator_of_mem (mem_compl hx), zero_add]

private lemma integral_quantizeMap_displacement_le {E : Type*} [NormedAddCommGroup E]
    [SecondCountableTopology E] [MeasurableSpace E] [BorelSpace E] {p : ℝ≥0∞}
    (hp : 1 ≤ p.toReal) {μ : Measure E} [IsProbabilityMeasure μ]
    (hμ : TauCeti.HasFiniteMoment p μ) {K : ℕ} {Q : Fin (K + 1) → Set E}
    (hQ_meas : ∀ i, MeasurableSet (Q i)) (hQ_disj : Pairwise (Disjoint on Q))
    (hQ_cover : (⋃ i, Q i) = Set.univ) {c : Fin (K + 1) → E} {M ε : ℝ} (hM : 0 < M) (hε : 0 < ε)
    (hQ_ball : ∀ i : Fin K, Q i.castSucc ⊆ Metric.ball (c i.castSucc) ε ∩ Metric.ball 0 M)
    (hQ_last : Q (Fin.last K) = (Metric.ball (0 : E) M)ᶜ) (hc_last : c (Fin.last K) = 0) :
    Integrable (fun x : E ↦ ‖x - quantizeMap Q c x‖) μ ∧
      ∫ x : E, ‖x - quantizeMap Q c x‖ ∂μ ≤ ε + moment p.toReal μ / M ^ (p.toReal - 1) := by
  have hmT := measurable_quantizeMap hQ_meas hQ_disj hQ_cover c
  have hint_norm : Integrable (fun x : E ↦ ‖x‖) μ := by
    simpa only [Real.rpow_one] using integrable_norm_rpow_of_hasFiniteMoment hμ zero_le_one hp
  have hint_ind1 : Integrable ((Metric.ball (0 : E) M).indicator (fun _ ↦ ε)) μ :=
    (integrable_indicator_iff measurableSet_ball).2 (integrableOn_const (hs := measure_ne_top μ _))
  have hint_ind2 : Integrable ((Metric.ball (0 : E) M)ᶜ.indicator (fun y : E ↦ ‖y‖)) μ :=
    (integrable_indicator_iff measurableSet_ball.compl).2 hint_norm.integrableOn
  have hdisp_int : Integrable (fun x : E ↦ ‖x - quantizeMap Q c x‖) μ :=
    (hint_ind1.add hint_ind2).mono'
      (continuous_norm.measurable.comp (measurable_id.sub hmT)).aestronglyMeasurable
      (ae_of_all _ fun x ↦ by
        rw [Real.norm_of_nonneg (norm_nonneg _)]
        exact quantizeMap_displacement_le hQ_disj hQ_cover hQ_ball hQ_last hc_last x)
  refine ⟨hdisp_int, ?_⟩
  have hcompl_eq : (Metric.ball (0 : E) M)ᶜ = {x : E | M ≤ ‖x‖} := by
    ext x; simp [Metric.mem_ball, dist_zero_right]
  calc
    ∫ x : E, ‖x - quantizeMap Q c x‖ ∂μ
        ≤ ∫ x : E, (Metric.ball (0 : E) M).indicator (fun _ ↦ ε) x +
            (Metric.ball (0 : E) M)ᶜ.indicator (fun y ↦ ‖y‖) x ∂μ :=
          integral_mono hdisp_int (hint_ind1.add hint_ind2)
            (quantizeMap_displacement_le hQ_disj hQ_cover hQ_ball hQ_last hc_last)
    _ = ∫ _ in Metric.ball (0 : E) M, ε ∂μ + ∫ x in (Metric.ball (0 : E) M)ᶜ, ‖x‖ ∂μ := by
          rw [integral_add hint_ind1 hint_ind2, integral_indicator measurableSet_ball,
            integral_indicator measurableSet_ball.compl]
    _ ≤ ε + moment p.toReal μ / M ^ (p.toReal - 1) := by
          refine add_le_add ?_ (hcompl_eq ▸ setIntegral_norm_le_of_hasFiniteMoment hp hμ hM)
          rw [setIntegral_const, smul_eq_mul]
          have hμ_le : μ.real (Metric.ball (0 : E) M) ≤ 1 := by
            simpa only [Measure.real_def, measure_univ, ENNReal.toReal_one] using
              measureReal_mono (μ := μ) (subset_univ (Metric.ball (0 : E) M))
          exact (mul_le_mul_of_nonneg_right hμ_le hε.le).trans_eq (one_mul ε)

/-- **Quantitative uniform empirical $W_1$ rate bound.** On any proper normed additive commutative
group `E`, for `1 ≤ p.toReal` and `M, ε > 0`, there exists `K : ℕ` depending only on `(E, M, ε)`
such that for all `n ≥ 1` and probability measures `μ` with `TauCeti.HasFiniteMoment p μ`,
`∫ x, W₁(μ, empiricalMeasureOfFintype x).toReal ∂μ^⊗n ≤ 2*(ε + M_p(μ)/M^(p-1)) + M*(K+1)/(2√n)`.
-/
theorem integral_wassersteinEDist_one_empiricalMeasureOfFintype_le {E : Type*}
    [NormedAddCommGroup E] [ProperSpace E] [MeasurableSpace E] [BorelSpace E]
    {p : ℝ≥0∞} (hp : 1 ≤ p.toReal) {M ε : ℝ} (hM : 0 < M) (hε : 0 < ε) :
    ∃ K : ℕ, ∀ (n : ℕ) [NeZero n] (μ : Measure E) [IsProbabilityMeasure μ],
      TauCeti.HasFiniteMoment p μ →
      ∫ x : Fin n → E, (TauCeti.wassersteinEDist 1 μ
          (TauCeti.Probability.empiricalMeasureOfFintype x : Measure E)).toReal
        ∂(Measure.pi fun _ : Fin n ↦ μ) ≤
        2 * (ε + moment p.toReal μ / M ^ (p.toReal - 1)) +
          M * ((K : ℝ) + 1) / (2 * Real.sqrt n) := by
  obtain ⟨K, Q, c, hQ_meas, hQ_disj, hQ_cover, hc_norm, hQ_ball, hQ_last, hc_last⟩ :=
    exists_measurablePartition_ball (E := E) hM.le hε
  refine ⟨K, fun n _ μ _ hμ ↦ ?_⟩
  let T : E → E := quantizeMap Q c
  have hT_meas : Measurable T := measurable_quantizeMap hQ_meas hQ_disj hQ_cover c
  obtain ⟨hdisp_int, hdisp_le⟩ := integral_quantizeMap_displacement_le hp hμ hQ_meas hQ_disj
    hQ_cover hM hε hQ_ball hQ_last hc_last
  let P : Measure (Fin n → E) := Measure.pi fun _ : Fin n ↦ μ
  have hpt : ∀ x : Fin n → E,
      (TauCeti.wassersteinEDist 1 μ
        (TauCeti.Probability.empiricalMeasureOfFintype x : Measure E)).toReal ≤
        ∫ y : E, ‖y - T y‖ ∂μ +
          M * ∑ i : Fin (K + 1),
            |quantizedWeights (TauCeti.Probability.empiricalMeasureOfFintype x : Measure E) Q i -
              quantizedWeights μ Q i| +
          (∑ j : Fin n, ‖x j - T (x j)‖) / n := fun x ↦ by
    let emp : Measure E := (TauCeti.Probability.empiricalMeasureOfFintype x : Measure E)
    let empQ : Measure E := (TauCeti.Probability.empiricalMeasureOfFintype (T ∘ x) : Measure E)
    have htri : TauCeti.wassersteinEDist 1 μ emp ≤ TauCeti.wassersteinEDist 1 μ (μ.map T) +
        TauCeti.wassersteinEDist 1 (μ.map T) empQ + TauCeti.wassersteinEDist 1 empQ emp :=
      (TauCeti.wassersteinEDist_triangle (X := E) measurable_edist le_rfl μ (μ.map T) emp).trans
        ((add_le_add le_rfl (TauCeti.wassersteinEDist_triangle (X := E) measurable_edist le_rfl
          (μ.map T) empQ emp)).trans_eq (add_assoc _ _ _).symm)
    have hb1 : TauCeti.wassersteinEDist 1 μ (μ.map T) ≤
        ENNReal.ofReal (∫ y : E, ‖y - T y‖ ∂μ) := by
      have hmap := TauCeti.wassersteinEDist_map_le (X := E) (μ := μ) measurable_edist
        hT_meas.aemeasurable 1
      have hmeas : AEStronglyMeasurable (fun y : E ↦ edist y (T y)) μ :=
        (measurable_id.edist hT_meas).aestronglyMeasurable
      rw [eLpNorm_one_eq_lintegral_eNorm hmeas] at hmap; simp only [eNorm_eq_self] at hmap
      refine hmap.trans_eq ?_
      rw [ofReal_integral_eq_lintegral_ofReal hdisp_int (ae_of_all _ fun _ ↦ norm_nonneg _)]
      exact lintegral_congr fun y ↦ by rw [edist_dist, dist_eq_norm]
    have hb2 : TauCeti.wassersteinEDist 1 (μ.map T) empQ ≤
        ENNReal.ofReal (M * ∑ i : Fin (K + 1),
          |quantizedWeights emp Q i - quantizedWeights μ Q i|) := by
      dsimp only [empQ]
      rw [map_quantizeMap μ hQ_meas hQ_disj hQ_cover c, quantizedMeasure_eq_finiteProbMeasure,
        empiricalMeasureOfFintype_comp_quantizeMap hQ_meas hQ_disj hQ_cover c x]
      have hwμ := isWeightVec_quantizedWeights (μ := μ) hQ_meas hQ_disj
        (by rw [hQ_cover, compl_univ, measure_empty])
      have hwemp := isWeightVec_quantizedWeights (μ := emp) hQ_meas hQ_disj
        (by rw [hQ_cover, compl_univ, measure_empty])
      refine (wassersteinEDist_one_finiteProbMeasure_le_of_norm_le c hwμ hwemp hc_norm).trans_eq ?_
      congr 2; exact Finset.sum_congr rfl fun i _ ↦ abs_sub_comm _ _
    have hb3 : TauCeti.wassersteinEDist 1 empQ emp ≤
        ENNReal.ofReal ((∑ j : Fin n, ‖x j - T (x j)‖) / n) := by
      rw [TauCeti.wassersteinEDist_comm (X := E) measurable_edist 1 empQ emp]
      exact wassersteinEDist_one_empiricalMeasureOfFintype_fin_le n x (T ∘ x)
    have ha : 0 ≤ ∫ y : E, ‖y - T y‖ ∂μ := integral_nonneg fun _ ↦ norm_nonneg _
    have hb : 0 ≤ M * ∑ i : Fin (K + 1), |quantizedWeights emp Q i - quantizedWeights μ Q i| :=
      mul_nonneg hM.le (Finset.sum_nonneg fun _ _ ↦ abs_nonneg _)
    have hc : 0 ≤ (∑ j : Fin n, ‖x j - T (x j)‖) / n :=
      div_nonneg (Finset.sum_nonneg fun _ _ ↦ norm_nonneg _) (Nat.cast_nonneg _)
    refine ENNReal.toReal_le_of_le_ofReal (add_nonneg (add_nonneg ha hb) hc) (htri.trans ?_)
    rw [ENNReal.ofReal_add (add_nonneg ha hb) hc, ENNReal.ofReal_add ha hb]
    exact add_le_add (add_le_add hb1 hb2) hb3
  have hweight_int : Integrable (fun x : Fin n → E ↦ ∑ i : Fin (K + 1),
      |quantizedWeights (TauCeti.Probability.empiricalMeasureOfFintype x : Measure E) Q i -
        quantizedWeights μ Q i|) P :=
    integrable_finsetSum _ fun i _ ↦ integrable_abs_quantizedWeights_empirical_sub μ hQ_meas i
  have hcomp : ∀ j : Fin n, Integrable (fun x : Fin n → E ↦ ‖x j - T (x j)‖) P :=
    fun j ↦ integrable_comp_eval (μ := fun _ : Fin n ↦ μ) hdisp_int
  have hemp_disp_int : Integrable (fun x : Fin n → E ↦ (∑ j : Fin n, ‖x j - T (x j)‖) / n) P :=
    (integrable_finsetSum Finset.univ fun j _ ↦ hcomp j).div_const _
  have hadd1 : Integrable (fun x : Fin n → E ↦ ∫ y : E, ‖y - T y‖ ∂μ + M * ∑ i : Fin (K + 1),
      |quantizedWeights (TauCeti.Probability.empiricalMeasureOfFintype x : Measure E) Q i -
        quantizedWeights μ Q i|) P := (integrable_const _).add (hweight_int.const_mul M)
  have hlhs_int : Integrable (fun x : Fin n → E ↦ (TauCeti.wassersteinEDist 1 μ
      (TauCeti.Probability.empiricalMeasureOfFintype x : Measure E)).toReal) P :=
    (hadd1.add hemp_disp_int).mono'
      (measurable_wassersteinEDist_toReal_empiricalMeasureOfFintype 1 μ).aestronglyMeasurable
      (ae_of_all _ fun x ↦ by rw [Real.norm_of_nonneg ENNReal.toReal_nonneg]; exact hpt x)
  have hweight_exp := integral_sum_abs_quantizedWeights_empirical_sub_le (ι := Fin n)
    (κ := Fin (K + 1)) μ hQ_meas
  simp only [Fintype.card_fin, Nat.cast_add, Nat.cast_one] at hweight_exp
  have hemp_disp_exp :
      ∫ x : Fin n → E, (∑ j : Fin n, ‖x j - T (x j)‖) / n ∂P = ∫ y : E, ‖y - T y‖ ∂μ := by
    rw [integral_div, integral_finsetSum Finset.univ fun j _ ↦ hcomp j]
    have hj : ∀ j : Fin n, ∫ x : Fin n → E, ‖x j - T (x j)‖ ∂P = ∫ y : E, ‖y - T y‖ ∂μ :=
      fun j ↦ integral_comp_eval (μ := fun _ : Fin n ↦ μ) hdisp_int.aestronglyMeasurable
    simp_rw [hj, Finset.sum_const, Finset.card_fin, nsmul_eq_mul]
    exact mul_div_cancel_left₀ _ (Nat.cast_ne_zero.2 (NeZero.ne n))
  calc
    ∫ x : Fin n → E, (TauCeti.wassersteinEDist 1 μ
        (TauCeti.Probability.empiricalMeasureOfFintype x : Measure E)).toReal ∂P
        ≤ ∫ x : Fin n → E, (∫ y : E, ‖y - T y‖ ∂μ + M * ∑ i : Fin (K + 1),
            |quantizedWeights (TauCeti.Probability.empiricalMeasureOfFintype x : Measure E) Q i -
              quantizedWeights μ Q i| + (∑ j : Fin n, ‖x j - T (x j)‖) / n) ∂P :=
          integral_mono hlhs_int (hadd1.add hemp_disp_int) hpt
    _ = ∫ y : E, ‖y - T y‖ ∂μ + M * ∫ x : Fin n → E, ∑ i : Fin (K + 1),
          |quantizedWeights (TauCeti.Probability.empiricalMeasureOfFintype x : Measure E) Q i -
            quantizedWeights μ Q i| ∂P +
          ∫ x : Fin n → E, (∑ j : Fin n, ‖x j - T (x j)‖) / n ∂P := by
          rw [integral_add hadd1 hemp_disp_int,
            integral_add (integrable_const _) (hweight_int.const_mul M), integral_const,
            Measure.real_def, measure_univ, ENNReal.toReal_one, one_smul, integral_const_mul]
    _ ≤ (ε + moment p.toReal μ / M ^ (p.toReal - 1)) +
          M * (((K : ℝ) + 1) / (2 * Real.sqrt n)) +
          (ε + moment p.toReal μ / M ^ (p.toReal - 1)) := by rw [hemp_disp_exp]; gcongr
    _ = 2 * (ε + moment p.toReal μ / M ^ (p.toReal - 1)) +
          M * ((K : ℝ) + 1) / (2 * Real.sqrt n) := by ring

/-- Moment-ball quantitative uniform empirical $W_1$ bound over `wassersteinMomentBall p₁ p₂ R`. -/
theorem integral_wassersteinEDist_one_empiricalMeasureOfFintype_mem_ball_le {E : Type*}
    [NormedAddCommGroup E] [ProperSpace E] [MeasurableSpace E] [BorelSpace E]
    (p₁ : ℝ≥0∞) {p₂ : ℝ≥0∞} (hp₂ : 1 ≤ p₂.toReal) {R M ε : ℝ} (hM : 0 < M) (hε : 0 < ε) :
    ∃ K : ℕ, ∀ (n : ℕ) [NeZero n] {μ : TauCeti.WassersteinSpace p₁ E},
      μ ∈ wassersteinMomentBall p₁ p₂ R →
      ∫ x : Fin n → E, (TauCeti.wassersteinEDist 1 ((μ : ProbabilityMeasure E) : Measure E)
          (TauCeti.Probability.empiricalMeasureOfFintype x : Measure E)).toReal
        ∂(Measure.pi fun _ : Fin n ↦ ((μ : ProbabilityMeasure E) : Measure E)) ≤
        2 * (ε + R / M ^ (p₂.toReal - 1)) + M * ((K : ℝ) + 1) / (2 * Real.sqrt n) := by
  obtain ⟨K, hK⟩ := integral_wassersteinEDist_one_empiricalMeasureOfFintype_le (E := E) hp₂ hM hε
  refine ⟨K, fun n _ μ hμ ↦ (hK n ((μ : ProbabilityMeasure E) : Measure E)
    (hasFiniteMoment_of_mem_wassersteinMomentBall hμ)).trans ?_⟩
  have hden : 0 < M ^ (p₂.toReal - 1) := Real.rpow_pos_of_pos hM _
  have hmom := moment_le_of_mem_wassersteinMomentBall hμ; gcongr

/-- **Uniform empirical $W_1$ convergence over moment balls.** On any proper normed additive
commutative group `E`, for `p₁ : ℝ≥0∞`, `p₂ : ℝ≥0∞` with `1 < p₂.toReal`, `R : ℝ`, and `η > 0`,
there exists `N > 0` such that for all `n ≥ N` (`[NeZero n]`) and all
`μ ∈ wassersteinMomentBall p₁ p₂ R`, the empirical $W_1$ distance is measurable and its
expectation under `μ^⊗n` is strictly less than `η`. -/
theorem exists_forall_integral_wassersteinEDist_one_empiricalMeasureOfFintype_lt {E : Type*}
    [NormedAddCommGroup E] [ProperSpace E] [MeasurableSpace E] [BorelSpace E]
    (p₁ : ℝ≥0∞) {p₂ : ℝ≥0∞} (hp₂ : 1 < p₂.toReal) (R : ℝ) {η : ℝ} (hη : 0 < η) :
    ∃ N : ℕ, 0 < N ∧ ∀ (n : ℕ) [NeZero n], N ≤ n →
      ∀ μ ∈ wassersteinMomentBall (E := E) p₁ p₂ R,
      Measurable (fun x : Fin n → E ↦
        (TauCeti.wassersteinEDist 1 ((μ : ProbabilityMeasure E) : Measure E)
          (TauCeti.Probability.empiricalMeasureOfFintype x : Measure E)).toReal) ∧
      ∫ x : Fin n → E, (TauCeti.wassersteinEDist 1 ((μ : ProbabilityMeasure E) : Measure E)
          (TauCeti.Probability.empiricalMeasureOfFintype x : Measure E)).toReal
        ∂(Measure.pi fun _ : Fin n ↦ ((μ : ProbabilityMeasure E) : Measure E)) < η := by
  have hlimM : Tendsto (fun M : ℝ ↦ R / M ^ (p₂.toReal - 1)) atTop (𝓝 0) := by
    simpa using tendsto_const_nhds.div_atTop (tendsto_rpow_atTop (sub_pos.2 hp₂))
  obtain ⟨M₀, hM₀⟩ :=
    (hlimM.eventually (ge_mem_nhds (show 0 < η / 6 by linarith))).exists_forall_of_atTop
  let M : ℝ := max M₀ 1
  have hM_pos : 0 < M := lt_of_lt_of_le zero_lt_one (le_max_right M₀ 1)
  have hM_tail : R / M ^ (p₂.toReal - 1) ≤ η / 6 := hM₀ M (le_max_left M₀ 1)
  obtain ⟨K, hK⟩ := integral_wassersteinEDist_one_empiricalMeasureOfFintype_mem_ball_le (E := E)
    p₁ hp₂.le (R := R) hM_pos (show 0 < η / 6 by linarith)
  let C : ℝ := M * ((K : ℝ) + 1) / 2
  have hlimN : Tendsto (fun n : ℕ ↦ C / Real.sqrt n) atTop (𝓝 0) := by
    have hsqrt : Tendsto (fun n : ℕ ↦ Real.sqrt n) atTop atTop :=
      ((tendsto_rpow_atTop (by norm_num : (0 : ℝ) < 1 / 2)).comp
        tendsto_natCast_atTop_atTop).congr fun n ↦ (Real.sqrt_eq_rpow n).symm
    simpa using tendsto_const_nhds.div_atTop hsqrt
  obtain ⟨N₀, hN₀⟩ :=
    (hlimN.eventually (gt_mem_nhds (show 0 < η / 3 by linarith))).exists_forall_of_atTop
  refine ⟨max N₀ 1, lt_of_lt_of_le zero_lt_one (le_max_right N₀ 1), fun n _ hn μ hμ ↦ ⟨?_, ?_⟩⟩
  · exact measurable_wassersteinEDist_toReal_empiricalMeasureOfFintype 1
      ((μ : ProbabilityMeasure E) : Measure E)
  · have hbound := hK n hμ
    have hN : C / Real.sqrt n < η / 3 := hN₀ n ((le_max_left N₀ 1).trans hn)
    rw [show M * ((K : ℝ) + 1) / (2 * Real.sqrt n) = C / Real.sqrt n by dsimp [C]; ring] at hbound
    linarith

/-- Specialization of uniform empirical $W_1$ convergence to any finite-dimensional real normed
space `E`. -/
theorem exists_forall_integral_wassersteinEDist_one_empiricalMeasureOfFintype_lt_fd
    {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
    [MeasurableSpace E] [BorelSpace E] (p₁ : ℝ≥0∞) {p₂ : ℝ≥0∞} (hp₂ : 1 < p₂.toReal) (R : ℝ)
    {η : ℝ} (hη : 0 < η) :
    ∃ N : ℕ, 0 < N ∧ ∀ (n : ℕ) [NeZero n], N ≤ n →
      ∀ μ ∈ wassersteinMomentBall (E := E) p₁ p₂ R,
      Measurable (fun x : Fin n → E ↦
        (TauCeti.wassersteinEDist 1 ((μ : ProbabilityMeasure E) : Measure E)
          (TauCeti.Probability.empiricalMeasureOfFintype x : Measure E)).toReal) ∧
      ∫ x : Fin n → E, (TauCeti.wassersteinEDist 1 ((μ : ProbabilityMeasure E) : Measure E)
          (TauCeti.Probability.empiricalMeasureOfFintype x : Measure E)).toReal
        ∂(Measure.pi fun _ : Fin n ↦ ((μ : ProbabilityMeasure E) : Measure E)) < η :=
  exists_forall_integral_wassersteinEDist_one_empiricalMeasureOfFintype_lt p₁ hp₂ R hη

/-- Specialization of uniform empirical $W_1$ convergence to `wassersteinMomentBall 2 2 R`. -/
theorem exists_forall_integral_wassersteinEDist_one_empiricalMeasureOfFintype_lt_two_two
    {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
    [MeasurableSpace E] [BorelSpace E] (R : ℝ) {η : ℝ} (hη : 0 < η) :
    ∃ N : ℕ, 0 < N ∧ ∀ (n : ℕ) [NeZero n], N ≤ n →
      ∀ μ ∈ wassersteinMomentBall (E := E) 2 2 R,
      Measurable (fun x : Fin n → E ↦
        (TauCeti.wassersteinEDist 1 ((μ : ProbabilityMeasure E) : Measure E)
          (TauCeti.Probability.empiricalMeasureOfFintype x : Measure E)).toReal) ∧
      ∫ x : Fin n → E, (TauCeti.wassersteinEDist 1 ((μ : ProbabilityMeasure E) : Measure E)
          (TauCeti.Probability.empiricalMeasureOfFintype x : Measure E)).toReal
        ∂(Measure.pi fun _ : Fin n ↦ ((μ : ProbabilityMeasure E) : Measure E)) < η :=
  exists_forall_integral_wassersteinEDist_one_empiricalMeasureOfFintype_lt 2
    (by norm_num : (1 : ℝ) < (2 : ℝ≥0∞).toReal) R hη

/-- Specialization of uniform empirical $W_1$ convergence to `EuclideanSpace ℝ (Fin d)`. -/
theorem exists_forall_integral_wassersteinEDist_one_empiricalMeasureOfFintype_lt_euclidean
    (d : ℕ) [MeasurableSpace (EuclideanSpace ℝ (Fin d))] [BorelSpace (EuclideanSpace ℝ (Fin d))]
    (p₁ : ℝ≥0∞) {p₂ : ℝ≥0∞} (hp₂ : 1 < p₂.toReal) (R : ℝ) {η : ℝ} (hη : 0 < η) :
    ∃ N : ℕ, 0 < N ∧ ∀ (n : ℕ) [NeZero n], N ≤ n →
      ∀ μ ∈ wassersteinMomentBall (E := EuclideanSpace ℝ (Fin d)) p₁ p₂ R,
      Measurable (fun x : Fin n → EuclideanSpace ℝ (Fin d) ↦
        (TauCeti.wassersteinEDist 1 ((μ : ProbabilityMeasure (EuclideanSpace ℝ (Fin d))) :
            Measure (EuclideanSpace ℝ (Fin d)))
          (TauCeti.Probability.empiricalMeasureOfFintype x :
            Measure (EuclideanSpace ℝ (Fin d)))).toReal) ∧
      ∫ x : Fin n → EuclideanSpace ℝ (Fin d),
        (TauCeti.wassersteinEDist 1 ((μ : ProbabilityMeasure (EuclideanSpace ℝ (Fin d))) :
            Measure (EuclideanSpace ℝ (Fin d)))
          (TauCeti.Probability.empiricalMeasureOfFintype x :
            Measure (EuclideanSpace ℝ (Fin d)))).toReal
        ∂(Measure.pi fun _ : Fin n ↦
          ((μ : ProbabilityMeasure (EuclideanSpace ℝ (Fin d))) :
            Measure (EuclideanSpace ℝ (Fin d)))) < η :=
  exists_forall_integral_wassersteinEDist_one_empiricalMeasureOfFintype_lt p₁ hp₂ R hη

end EmpiricalRate

/-! ### 5. Non-vacuity and sharpness witnesses on $\mathbb{R}$ -/

section Witnesses

private lemma two_inv_add_two_inv_ennreal : ((2 : ℝ≥0∞)⁻¹) + ((2 : ℝ≥0∞)⁻¹) = 1 := by
  simpa only [one_div] using ENNReal.add_halves (1 : ℝ≥0∞)

private lemma empiricalMeasureOfFintype_const {X : Type*} [MeasurableSpace X] (N : ℕ)
    [NeZero N] (x₀ : X) :
    (TauCeti.Probability.empiricalMeasureOfFintype (fun _ : Fin N ↦ x₀) : Measure X) =
      Measure.dirac x₀ := by
  rw [TauCeti.Probability.empiricalMeasureOfFintype_toMeasure, ← Finset.sum_smul,
    Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul,
    ENNReal.mul_inv_cancel (Nat.cast_ne_zero.2 (NeZero.ne N)) (ENNReal.natCast_ne_top N), one_smul]

private lemma integral_two_dirac (a b : ℝ≥0∞) (ha : a ≠ ∞) (hb : b ≠ ∞) (y : ℝ) (f : ℝ → ℝ) :
    ∫ x : ℝ, f x ∂(a • Measure.dirac 0 + b • Measure.dirac y) =
      a.toReal * f 0 + b.toReal * f y := by
  rw [integral_add_measure ((integrable_dirac (by simp)).smul_measure ha)
      ((integrable_dirac (by simp)).smul_measure hb),
    integral_smul_measure, integral_smul_measure, integral_dirac, integral_dirac,
    smul_eq_mul, smul_eq_mul]

private lemma two_point_w1_dirac (a b : ℝ≥0∞) (ha : a ≠ ∞) (hb : b ≠ ∞) (y z : ℝ)
    (hprob : IsProbabilityMeasure (a • Measure.dirac (0 : ℝ) + b • Measure.dirac y)) :
    (TauCeti.wassersteinEDist 1 (a • Measure.dirac 0 + b • Measure.dirac y)
      (Measure.dirac z)).toReal = a.toReal * |0 - z| + b.toReal * |y - z| := by
  have hf_meas : Measurable fun x : ℝ ↦ edist x z := measurable_id.edist measurable_const
  have haes : AEStronglyMeasurable (fun x : ℝ ↦ edist x z)
      (a • Measure.dirac 0 + b • Measure.dirac y) := hf_meas.aestronglyMeasurable
  rw [@TauCeti.wassersteinEDist_dirac_right ℝ _ _ _ measurable_edist 1 _ hprob z,
    eLpNorm_one_eq_lintegral_eNorm haes]
  simp only [eNorm_eq_self]
  rw [lintegral_add_measure, lintegral_smul_measure, lintegral_smul_measure,
    lintegral_dirac' _ hf_meas, lintegral_dirac' _ hf_meas, smul_eq_mul, smul_eq_mul,
    ENNReal.toReal_add (ENNReal.mul_ne_top ha (edist_ne_top 0 z))
      (ENNReal.mul_ne_top hb (edist_ne_top y z)),
    ENNReal.toReal_mul, ENNReal.toReal_mul, edist_dist, edist_dist, Real.dist_eq, Real.dist_eq,
    ENNReal.toReal_ofReal (abs_nonneg _), ENNReal.toReal_ofReal (abs_nonneg _)]

private lemma integrable_wassersteinEDist_one_empirical_real (N : ℕ) [NeZero N]
    (ν : Measure ℝ) [IsProbabilityMeasure ν] (hν : TauCeti.HasFiniteMoment 1 ν) :
    Integrable (fun x : Fin N → ℝ ↦ (TauCeti.wassersteinEDist 1 ν
      (TauCeti.Probability.empiricalMeasureOfFintype x : Measure ℝ)).toReal)
      (Measure.pi fun _ : Fin N ↦ ν) := by
  have hlt1 : TauCeti.wassersteinEDist 1 ν (Measure.dirac (0 : ℝ)) ≠ ∞ := by
    rw [TauCeti.wassersteinEDist_dirac_right measurable_edist]
    have hmem : MemLp (fun x : ℝ ↦ edist x 0) 1 ν := by
      simpa only [edist_comm] using
        hν.memLp (measurable_const.edist measurable_id).aestronglyMeasurable
    exact hmem.eLpNorm_ne_top
  let C : ℝ := (TauCeti.wassersteinEDist 1 ν (Measure.dirac (0 : ℝ))).toReal
  have hpt : ∀ x : Fin N → ℝ, (TauCeti.wassersteinEDist 1 ν
      (TauCeti.Probability.empiricalMeasureOfFintype x : Measure ℝ)).toReal ≤
      C + (∑ j : Fin N, ‖x j‖) / N := fun x ↦ by
    have htri := TauCeti.wassersteinEDist_triangle (X := ℝ) measurable_edist le_rfl ν
      (Measure.dirac (0 : ℝ)) (TauCeti.Probability.empiricalMeasureOfFintype x : Measure ℝ)
    have hb2 : TauCeti.wassersteinEDist 1 (Measure.dirac (0 : ℝ))
        (TauCeti.Probability.empiricalMeasureOfFintype x : Measure ℝ) ≤
        ENNReal.ofReal ((∑ j : Fin N, ‖x j‖) / N) := by
      rw [← empiricalMeasureOfFintype_const N (0 : ℝ)]
      simpa only [zero_sub, norm_neg] using
        wassersteinEDist_one_empiricalMeasureOfFintype_fin_le N (fun _ : Fin N ↦ (0 : ℝ)) x
    have hc0 : 0 ≤ (∑ j : Fin N, ‖x j‖) / N :=
      div_nonneg (Finset.sum_nonneg fun _ _ ↦ norm_nonneg _) (Nat.cast_nonneg _)
    refine ENNReal.toReal_le_of_le_ofReal (add_nonneg ENNReal.toReal_nonneg hc0) (htri.trans ?_)
    rw [ENNReal.ofReal_add ENNReal.toReal_nonneg hc0]
    exact add_le_add (by rw [ENNReal.ofReal_toReal hlt1]) hb2
  have hnorm_int : Integrable (fun y : ℝ ↦ ‖y‖) ν := by
    simpa only [Real.rpow_one] using
      integrable_norm_rpow_of_hasFiniteMoment hν zero_le_one (by simp)
  have hcomp : ∀ j : Fin N, Integrable (fun x : Fin N → ℝ ↦ ‖x j‖) (Measure.pi fun _ : Fin N ↦ ν) :=
    fun j ↦ integrable_comp_eval hnorm_int
  have hrhs_int : Integrable (fun x : Fin N → ℝ ↦ C + (∑ j : Fin N, ‖x j‖) / N)
      (Measure.pi fun _ : Fin N ↦ ν) :=
    (integrable_const _).add ((integrable_finsetSum Finset.univ fun j _ ↦ hcomp j).div_const _)
  exact hrhs_int.mono'
    (measurable_wassersteinEDist_toReal_empiricalMeasureOfFintype 1 ν).aestronglyMeasurable
    (ae_of_all _ fun x ↦ by rw [Real.norm_of_nonneg ENNReal.toReal_nonneg]; exact hpt x)

/-- **Active positive witness on `ℝ`.** `halfDiracZeroTwo ∈ wassersteinMomentBall 2 2 2` has exact
expected $1$-sample empirical $W_1$ error `1` at `n = 1`. -/
theorem exists_halfDiracZeroTwo_empirical_w1_witness :
    ∃ μ : TauCeti.WassersteinSpace 2 ℝ,
      μ ∈ wassersteinMomentBall 2 2 2 ∧
      ∫ x : Fin 1 → ℝ, (TauCeti.wassersteinEDist 1 ((μ : ProbabilityMeasure ℝ) : Measure ℝ)
          (TauCeti.Probability.empiricalMeasureOfFintype x : Measure ℝ)).toReal
        ∂(Measure.pi fun _ : Fin 1 ↦ ((μ : ProbabilityMeasure ℝ) : Measure ℝ)) = 1 := by
  have hprob : IsProbabilityMeasure halfDiracZeroTwo :=
    ⟨by simp [halfDiracZeroTwo_def, two_inv_add_two_inv_ennreal]⟩
  have hmom : TauCeti.HasFiniteMoment 2 halfDiracZeroTwo := by
    have : IsFiniteMeasure ((2 : ℝ≥0∞)⁻¹ • Measure.dirac (2 : ℝ)) :=
      Measure.smul_finite _ (by simp)
    rw [halfDiracZeroTwo_def]
    exact ((TauCeti.hasFiniteMoment_dirac 2 0).smul_measure (by simp)).add_measure
      ((TauCeti.hasFiniteMoment_dirac 2 2).smul_measure (by simp))
  let μ : TauCeti.WassersteinSpace 2 ℝ :=
    TauCeti.WassersteinSpace.mk ⟨halfDiracZeroTwo, hprob⟩ hmom
  have hμ_meas : ((μ : ProbabilityMeasure ℝ) : Measure ℝ) = halfDiracZeroTwo :=
    congrArg ProbabilityMeasure.toMeasure (TauCeti.WassersteinSpace.coe_mk _ _)
  refine ⟨μ, mem_wassersteinMomentBall_iff.2 ⟨hμ_meas ▸ hmom, ?_⟩, ?_⟩
  · rw [hμ_meas, moment_def, halfDiracZeroTwo_def, integral_two_dirac _ _ (by simp) (by simp)]
    norm_num
  · rw [hμ_meas]
    let g : ℝ → ℝ := fun y ↦
      (TauCeti.wassersteinEDist 1 halfDiracZeroTwo (Measure.dirac y)).toReal
    have hfn : ∀ x : Fin 1 → ℝ, (TauCeti.wassersteinEDist 1 halfDiracZeroTwo
        (TauCeti.Probability.empiricalMeasureOfFintype x : Measure ℝ)).toReal =
        g (MeasurableEquiv.funUnique (Fin 1) ℝ x) := fun x ↦ by
      rw [show (TauCeti.Probability.empiricalMeasureOfFintype x : Measure ℝ) = Measure.dirac (x 0)
        by rw [TauCeti.Probability.empiricalMeasureOfFintype_toMeasure, Fin.sum_univ_one]; simp]
      rfl
    simp_rw [hfn]
    have hmp : ∫ x : Fin 1 → ℝ, g (MeasurableEquiv.funUnique (Fin 1) ℝ x)
        ∂(Measure.pi fun _ : Fin 1 ↦ halfDiracZeroTwo) = ∫ y : ℝ, g y ∂halfDiracZeroTwo :=
      (measurePreserving_funUnique halfDiracZeroTwo (Fin 1)).integral_comp' g
    rw [hmp]
    have hprob' : IsProbabilityMeasure
        ((2 : ℝ≥0∞)⁻¹ • Measure.dirac (0 : ℝ) + (2 : ℝ≥0∞)⁻¹ • Measure.dirac 2) :=
      halfDiracZeroTwo_def ▸ hprob
    have h0 : g 0 = 1 := by
      dsimp only [g]
      rw [halfDiracZeroTwo_def, two_point_w1_dirac _ _ (by simp) (by simp) 2 0 hprob']; norm_num
    have h2 : g 2 = 1 := by
      dsimp only [g]
      rw [halfDiracZeroTwo_def, two_point_w1_dirac _ _ (by simp) (by simp) 2 2 hprob']; norm_num
    dsimp only [g] at h0 h2 ⊢; rw [halfDiracZeroTwo_def] at h0 h2 ⊢
    rw [integral_two_dirac _ _ (by simp) (by simp), h0, h2]; norm_num

/-- **Sharpness of `1 < p₂.toReal` on `ℝ`.** Uniform empirical $W_1$ convergence fails on the
boundary moment ball `wassersteinMomentBall (E := ℝ) 1 1 1`. -/
theorem not_uniform_empiricalWassersteinRate_one_one :
    ¬ ∃ N : ℕ, 0 < N ∧ ∀ (n : ℕ) [NeZero n], N ≤ n →
      ∀ μ ∈ wassersteinMomentBall (E := ℝ) 1 1 1,
        ∫ x : Fin n → ℝ, (TauCeti.wassersteinEDist 1 ((μ : ProbabilityMeasure ℝ) : Measure ℝ)
            (TauCeti.Probability.empiricalMeasureOfFintype x : Measure ℝ)).toReal
          ∂(Measure.pi fun _ : Fin n ↦ ((μ : ProbabilityMeasure ℝ) : Measure ℝ)) < 1 / 2 := by
  rintro ⟨N, hN_pos, hN⟩; have : NeZero N := ⟨hN_pos.ne'⟩
  let a : ℕ → ℝ≥0∞ := fun k ↦ 1 - ((k : ℝ≥0∞) + 2)⁻¹
  let b : ℕ → ℝ≥0∞ := fun k ↦ ((k : ℝ≥0∞) + 2)⁻¹
  have hab (k : ℕ) : a k + b k = 1 :=
    tsub_add_cancel_of_le (ENNReal.inv_le_one.2 (by norm_cast; omega))
  have ha_ne (k : ℕ) : a k ≠ ∞ := (ENNReal.add_ne_top.1 (hab k ▸ ENNReal.one_ne_top)).1
  have hb_ne (k : ℕ) : b k ≠ ∞ := (ENNReal.add_ne_top.1 (hab k ▸ ENNReal.one_ne_top)).2
  let ν : ℕ → Measure ℝ := fun k ↦ a k • Measure.dirac 0 + b k • Measure.dirac ((k : ℝ) + 2)
  have hν_prob (k : ℕ) : IsProbabilityMeasure (ν k) := ⟨by simp [ν, hab k]⟩
  have hν_mom (k : ℕ) : TauCeti.HasFiniteMoment 1 (ν k) := by
    have : IsFiniteMeasure (b k • Measure.dirac ((k : ℝ) + 2)) := Measure.smul_finite _ (hb_ne k)
    exact ((TauCeti.hasFiniteMoment_dirac 1 0).smul_measure (ha_ne k)).add_measure
      ((TauCeti.hasFiniteMoment_dirac 1 ((k : ℝ) + 2)).smul_measure (hb_ne k))
  have hb_toReal (k : ℕ) : (b k).toReal = ((k : ℝ) + 2)⁻¹ := by
    simp [b, ENNReal.toReal_inv, ENNReal.toReal_add]
  have ha_toReal (k : ℕ) : (a k).toReal = 1 - ((k : ℝ) + 2)⁻¹ := by
    rw [← hb_toReal k, ← ENNReal.toReal_one]
    exact ENNReal.toReal_sub_of_le (ENNReal.inv_le_one.2 (by norm_cast; omega)) ENNReal.one_ne_top
  have hν_ball (k : ℕ) :
      TauCeti.WassersteinSpace.mk (⟨ν k, hν_prob k⟩ : ProbabilityMeasure ℝ) (hν_mom k) ∈
        wassersteinMomentBall (E := ℝ) 1 1 1 := by
    have hcoe : ((TauCeti.WassersteinSpace.mk (⟨ν k, hν_prob k⟩ : ProbabilityMeasure ℝ)
        (hν_mom k) : ProbabilityMeasure ℝ) : Measure ℝ) = ν k :=
      congrArg ProbabilityMeasure.toMeasure (TauCeti.WassersteinSpace.coe_mk _ _)
    refine mem_wassersteinMomentBall_iff.2 ⟨by rw [hcoe]; exact hν_mom k, ?_⟩
    rw [hcoe, moment_def]; dsimp only [ν]
    rw [integral_two_dirac _ _ (ha_ne k) (hb_ne k)]
    simp only [ENNReal.toReal_one, Real.rpow_one, Real.norm_eq_abs, abs_zero, mul_zero,
      zero_add, abs_of_pos (by positivity : (0 : ℝ) < (k : ℝ) + 2), hb_toReal k]
    rw [inv_mul_cancel₀ (by positivity)]
  have hlim : Tendsto (fun k : ℕ ↦ (1 - ((k : ℝ) + 2)⁻¹) ^ N) atTop (𝓝 1) := by
    have hinv : Tendsto (fun k : ℕ ↦ ((k : ℝ) + 2)⁻¹) atTop (𝓝 0) :=
      tendsto_inv_atTop_zero.comp
        ((tendsto_natCast_atTop_atTop (R := ℝ)).atTop_add (tendsto_const_nhds (x := (2 : ℝ))))
    simpa only [sub_zero, one_pow] using ((tendsto_const_nhds (x := (1 : ℝ))).sub hinv).pow N
  obtain ⟨k, hk⟩ := ((tendsto_order.1 hlim).1 (1 / 2) (by norm_num)).exists
  let μ : TauCeti.WassersteinSpace 1 ℝ :=
    TauCeti.WassersteinSpace.mk (⟨ν k, hν_prob k⟩ : ProbabilityMeasure ℝ) (hν_mom k)
  have hμ_eq : ((μ : ProbabilityMeasure ℝ) : Measure ℝ) = ν k :=
    congrArg ProbabilityMeasure.toMeasure (TauCeti.WassersteinSpace.coe_mk _ _)
  have hlt := hN N le_rfl μ (hν_ball k); rw [hμ_eq] at hlt
  let P : Measure (Fin N → ℝ) := Measure.pi fun _ : Fin N ↦ ν k
  let A : Set (Fin N → ℝ) := Set.univ.pi fun _ ↦ ({0} : Set ℝ)
  have hA_meas : MeasurableSet A := MeasurableSet.univ_pi fun _ ↦ measurableSet_singleton (0 : ℝ)
  have hPA : (P A).toReal = (1 - ((k : ℝ) + 2)⁻¹) ^ N := by
    rw [Measure.pi_pi]
    simp only [Finset.prod_const, Finset.card_univ, Fintype.card_fin, ENNReal.toReal_pow]
    have h0 : ν k {0} = a k := by
      have hne0 : (k : ℝ) + 2 ∉ ({0} : Set ℝ) := by simp only [mem_singleton_iff]; linarith
      rw [show ν k = a k • Measure.dirac 0 + b k • Measure.dirac ((k : ℝ) + 2) from rfl,
        add_apply, smul_apply, smul_apply, Measure.dirac_apply' _ (measurableSet_singleton _),
        Measure.dirac_apply' _ (measurableSet_singleton _), indicator_of_mem (mem_singleton _),
        indicator_of_notMem hne0, Pi.one_apply, smul_eq_mul, mul_one, smul_eq_mul, mul_zero,
        add_zero]
    rw [h0, ha_toReal k]
  have hw0 : (TauCeti.wassersteinEDist 1 (ν k) (Measure.dirac (0 : ℝ))).toReal = 1 := by
    dsimp only [ν]
    rw [two_point_w1_dirac (a k) (b k) (ha_ne k) (hb_ne k) ((k : ℝ) + 2) 0 (hν_prob k),
      sub_zero, sub_zero, abs_zero, mul_zero, zero_add,
      abs_of_pos (by positivity : (0 : ℝ) < (k : ℝ) + 2), hb_toReal k]
    exact inv_mul_cancel₀ (by positivity)
  have hf_ge : ∀ x ∈ A, (1 : ℝ) ≤ (TauCeti.wassersteinEDist 1 (ν k)
      (TauCeti.Probability.empiricalMeasureOfFintype x : Measure ℝ)).toReal := fun x hx ↦ by
    rw [show x = fun _ : Fin N ↦ (0 : ℝ) from funext fun j ↦ by
      simpa only [mem_singleton_iff] using hx j (mem_univ j), empiricalMeasureOfFintype_const, hw0]
  have hf_int := integrable_wassersteinEDist_one_empirical_real N (ν k) (hν_mom k)
  rw [← hPA] at hk
  have hge : (1 / 2 : ℝ) < ∫ x : Fin N → ℝ, (TauCeti.wassersteinEDist 1 (ν k)
      (TauCeti.Probability.empiricalMeasureOfFintype x : Measure ℝ)).toReal ∂P := by
    calc (1 / 2 : ℝ) < (P A).toReal := hk
      _ = ∫ _ in A, (1 : ℝ) ∂P := by simp [Measure.real_def]
      _ ≤ ∫ x in A, (TauCeti.wassersteinEDist 1 (ν k)
            (TauCeti.Probability.empiricalMeasureOfFintype x : Measure ℝ)).toReal ∂P :=
          setIntegral_mono_on (integrableOn_const (hs := measure_ne_top P A)) hf_int.integrableOn
            hA_meas hf_ge
      _ ≤ ∫ x : Fin N → ℝ, (TauCeti.wassersteinEDist 1 (ν k)
            (TauCeti.Probability.empiricalMeasureOfFintype x : Measure ℝ)).toReal ∂P :=
          setIntegral_le_integral hf_int (ae_of_all _ fun _ ↦ ENNReal.toReal_nonneg)
  linarith

/-- **Negative membership witness on `ℝ`.** `diracProba 2 ∉ wassersteinMomentBall 2 2 1`. -/
theorem exists_notMem_wassersteinMomentBall_two_two :
    ∃ μ : TauCeti.WassersteinSpace 2 ℝ, μ ∉ wassersteinMomentBall 2 2 1 := by
  let μ : TauCeti.WassersteinSpace 2 ℝ :=
    TauCeti.WassersteinSpace.mk (diracProba (2 : ℝ))
      (by simpa only [diracProba, ProbabilityMeasure.coe_mk] using
        TauCeti.hasFiniteMoment_dirac 2 (2 : ℝ))
  refine ⟨μ, fun hμ ↦ ?_⟩
  have hle := moment_le_of_mem_wassersteinMomentBall hμ
  have hdir : ((μ : ProbabilityMeasure ℝ) : Measure ℝ) = Measure.dirac 2 :=
    congrArg ProbabilityMeasure.toMeasure (TauCeti.WassersteinSpace.coe_mk _ _)
  rw [hdir, moment_dirac] at hle; norm_num at hle

end Witnesses

end MeasureTheory
