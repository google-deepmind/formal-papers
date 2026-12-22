module

public import Mathlib.MeasureTheory.Function.ConvergenceInDistribution

import Mathlib.MeasureTheory.Measure.Lebesgue.Basic
import Mathlib.Topology.Algebra.Module.Cardinality

/-!
# Multivariate Distribution Function Convergence on `Fin d → ℝ` and `ℝ × ℝ`

This module formalizes the multivariate cumulative distribution function criterion for weak
convergence of Borel probability measures and random vectors on `Fin d → ℝ` and `ℝ × ℝ`
(following Witting and Müller-Funk, *Mathematische Statistik II*, 1995):

1. **Joint distribution functions and marginal continuity points**:
   `MeasureTheory.jointCdf` evaluates `μ.real (Set.pi Set.univ fun k ↦ Set.Iic (x k))`, and
   `MeasureTheory.IsJointCdfContinuityPt` records that every coordinate marginal assigns zero mass
   to `{x k}`. For finite measures on `Fin d → ℝ`, each coordinate marginal has countably many
   atoms, so marginal continuity points are dense in every coordinate.
2. **Half-open boxes and inclusion–exclusion**:
   `MeasureTheory.openClosedBox` models `∏ k, (a k, b k]`, whose finite-measure mass is expressed
   via `Finset.prod_sub` as the alternating sum over `s : Finset (Fin d)` of
   `(-1 : ℝ) ^ s.card * jointCdf μ (fun k ↦ if k ∈ s then a k else b k)` for `a ≤ b`.
3. **Multivariate continuity-point convergence criteria**:
   `MeasureTheory.tendsto_probabilityMeasure_of_tendsto_jointCdf` deduces weak convergence on
   `Fin d → ℝ` along any countably generated filter from convergence of `jointCdf` at all
   `IsJointCdfContinuityPt` points via `IsPiSystem.tendsto_probabilityMeasure_of_tendsto_of_mem`,
   yielding equivalences for weak convergence and `MeasureTheory.TendstoInDistribution` on
   `Fin d → ℝ` and on `ℝ × ℝ` via `Homeomorph.finTwoArrow`.
4. **Sharpness counterexamples**:
   examples on `ℝ × ℝ` and `Fin 2 → ℝ` show failure of CDF convergence at a discontinuity atom
   despite convergence in distribution, and failure of weak convergence when CDF convergence holds
   only at discontinuity points.

## Main declarations

* `MeasureTheory.jointCdf`, `MeasureTheory.jointCdf_def`, `MeasureTheory.jointCdf_apply`,
  `MeasureTheory.jointCdf_nonneg`, `MeasureTheory.jointCdf_le_one`,
  `MeasureTheory.jointCdf_mono`, `MeasureTheory.jointCdf_map`.
* `MeasureTheory.IsJointCdfContinuityPt`, `MeasureTheory.isJointCdfContinuityPt_iff`,
  `MeasureTheory.IsJointCdfContinuityPt.continuousAt_jointCdf`,
  `MeasureTheory.countable_marginal_singleton_ne_zero`,
  `MeasureTheory.dense_marginal_singleton_eq_zero`,
  `MeasureTheory.exists_mem_Ioo_marginal_singleton_eq_zero`.
* `MeasureTheory.openClosedBox`, `MeasureTheory.openClosedBox_def`,
  `MeasureTheory.mem_openClosedBox`, `MeasureTheory.measureReal_openClosedBox_eq_sum`.
* `MeasureTheory.tendsto_probabilityMeasure_of_tendsto_jointCdf`,
  `MeasureTheory.tendsto_probabilityMeasure_iff_tendsto_jointCdf`,
  `MeasureTheory.tendsto_probabilityMeasure_iff_forall_continuousAt_tendsto_jointCdf`,
  `MeasureTheory.tendstoInDistribution_of_tendsto_jointCdf`,
  `MeasureTheory.tendstoInDistribution_iff_tendsto_jointCdf`,
  `MeasureTheory.tendstoInDistribution_prodMk_of_tendsto_measureReal_le`.
* `MeasureTheory.exists_tendstoInDistribution_prodMk_not_tendsto_measureReal_le_at_atom`,
  `MeasureTheory.exists_not_tendsto_probabilityMeasure_of_tendsto_not_isJointCdfContinuityPt`.

## References

* Dietmar Ferger, *On the supremum and its location of the standardized uniform empirical
  process*, arXiv:2512.17674 (2025) (source licensed under CC BY 4.0).
-/

public section

open Filter Set
open scoped ENNReal NNReal Topology

namespace MeasureTheory

/-! ### Joint cumulative distribution functions and marginal continuity points -/

section JointCdf

/-- The multivariate cumulative distribution function of a Borel measure `μ` on `Fin d → ℝ`,
evaluated at `x : Fin d → ℝ` as the real measure of the lower orthant `∏ k, (-∞, x k]`. -/
noncomputable def jointCdf {d : ℕ} (μ : Measure (Fin d → ℝ)) (x : Fin d → ℝ) : ℝ :=
  μ.real (Set.pi Set.univ fun k ↦ Set.Iic (x k))

/-- Function-level unfolding of `MeasureTheory.jointCdf`. -/
theorem jointCdf_def {d : ℕ} (μ : Measure (Fin d → ℝ)) :
    jointCdf μ = fun x ↦ μ.real (Set.pi Set.univ fun k ↦ Set.Iic (x k)) := by rfl

/-- Pointwise evaluation of `MeasureTheory.jointCdf`. -/
@[simp, grind =]
theorem jointCdf_apply {d : ℕ} (μ : Measure (Fin d → ℝ)) (x : Fin d → ℝ) :
    jointCdf μ x = μ.real (Set.pi Set.univ fun k ↦ Set.Iic (x k)) := by rfl

/-- Every multivariate cumulative distribution function is nonnegative. -/
theorem jointCdf_nonneg {d : ℕ} (μ : Measure (Fin d → ℝ)) (x : Fin d → ℝ) :
    0 ≤ jointCdf μ x := measureReal_nonneg

/-- For a Borel probability measure on `Fin d → ℝ`, `jointCdf μ x` is at most `1`. -/
theorem jointCdf_le_one {d : ℕ} (μ : Measure (Fin d → ℝ)) [IsProbabilityMeasure μ]
    (x : Fin d → ℝ) : jointCdf μ x ≤ 1 := by
  rw [jointCdf_apply]; exact measureReal_le_one

/-- For a finite Borel measure on `Fin d → ℝ`, `jointCdf μ` is monotone coordinatewise. -/
theorem jointCdf_mono {d : ℕ} (μ : Measure (Fin d → ℝ)) [IsFiniteMeasure μ]
    {x y : Fin d → ℝ} (hxy : x ≤ y) : jointCdf μ x ≤ jointCdf μ y := by
  rw [jointCdf_apply, jointCdf_apply]
  exact measureReal_mono fun _ hz k _ ↦ (hz k (mem_univ k)).trans (hxy k)

/-- The joint cumulative distribution function of a pushforward along an a.e.-measurable random
vector `X : Ω → Fin d → ℝ` equals the real probability of the event `∀ k, X ω k ≤ x k`. -/
theorem jointCdf_map {Ω : Type*} [MeasurableSpace Ω] (μ : Measure Ω) {d : ℕ}
    {X : Ω → Fin d → ℝ} (hX : AEMeasurable X μ) (x : Fin d → ℝ) :
    jointCdf (μ.map X) x = μ.real {ω | ∀ k : Fin d, X ω k ≤ x k} := by
  rw [jointCdf_apply, map_measureReal_apply_of_aemeasurable hX
    (MeasurableSet.univ_pi fun _ ↦ measurableSet_Iic)]
  congr 1; ext ω; simp [Pi.le_def]

/-- Predicate asserting that `x : Fin d → ℝ` is a marginal continuity point of `μ`: every
coordinate marginal `μ.map (fun y ↦ y k)` assigns mass `0` to `{x k}`. -/
def IsJointCdfContinuityPt {d : ℕ} (μ : Measure (Fin d → ℝ)) (x : Fin d → ℝ) : Prop :=
  ∀ k : Fin d, (μ.map (fun y : Fin d → ℝ ↦ y k)) {x k} = 0

/-- Characterization of `MeasureTheory.IsJointCdfContinuityPt`. -/
theorem isJointCdfContinuityPt_iff {d : ℕ} (μ : Measure (Fin d → ℝ)) (x : Fin d → ℝ) :
    IsJointCdfContinuityPt μ x ↔ ∀ k : Fin d, (μ.map (fun y : Fin d → ℝ ↦ y k)) {x k} = 0 :=
  Iff.rfl

/-- At a marginal continuity point `x`, each coordinate hyperplane `{y | y k = x k}` is `μ`-null. -/
theorem IsJointCdfContinuityPt.measure_coord_eq_zero {d : ℕ} {μ : Measure (Fin d → ℝ)}
    {x : Fin d → ℝ} (hx : IsJointCdfContinuityPt μ x) (k : Fin d) :
    μ {y : Fin d → ℝ | y k = x k} = 0 := by
  have hpre : {y : Fin d → ℝ | y k = x k} = (fun y : Fin d → ℝ ↦ y k) ⁻¹' {x k} := rfl
  rw [hpre, ← Measure.map_apply (continuous_apply k).measurable (measurableSet_singleton (x k))]
  exact hx k

/-- At a marginal continuity point `x`, the topological boundary of the lower orthant
`∏ k, (-∞, x k]` carries zero `μ`-measure. -/
theorem IsJointCdfContinuityPt.measure_frontier_pi_Iic_eq_zero {d : ℕ} {μ : Measure (Fin d → ℝ)}
    {x : Fin d → ℝ} (hx : IsJointCdfContinuityPt μ x) :
    μ (frontier (Set.pi Set.univ fun k ↦ Set.Iic (x k))) = 0 := by
  have hsub :
      frontier (Set.pi Set.univ fun k ↦ Set.Iic (x k)) ⊆ ⋃ k : Fin d, {y | y k = x k} := by
    intro y hy
    have hle : ∀ k : Fin d, y k ≤ x k := by
      have hy_cl : y ∈ Set.pi Set.univ fun k ↦ Set.Iic (x k) := by
        simpa only [(isClosed_set_pi fun _ _ ↦ isClosed_Iic).closure_eq] using hy.1
      exact fun k ↦ hy_cl k (mem_univ k)
    have hnot_lt : y ∉ Set.pi Set.univ fun k ↦ Set.Iio (x k) := fun hy_int ↦
      hy.2 (interior_maximal (pi_mono fun k _ ↦ Iio_subset_Iic_self)
        (isOpen_set_pi Set.finite_univ fun _ _ ↦ isOpen_Iio) hy_int)
    simp only [Set.mem_pi, mem_univ, mem_Iio, forall_const, not_forall, not_lt] at hnot_lt
    rcases hnot_lt with ⟨k, hk⟩
    exact mem_iUnion.2 ⟨k, le_antisymm (hle k) hk⟩
  exact measure_mono_null hsub (measure_iUnion_null fun k ↦ hx.measure_coord_eq_zero k)

/-- Every marginal continuity point of a finite measure `μ` on `Fin d → ℝ` is a continuity point
of `jointCdf μ`. -/
theorem IsJointCdfContinuityPt.continuousAt_jointCdf {d : ℕ} {μ : Measure (Fin d → ℝ)}
    [IsFiniteMeasure μ] {x : Fin d → ℝ} (hx : IsJointCdfContinuityPt μ x) :
    ContinuousAt (jointCdf μ) x := by
  let U : ℕ → Set (Fin d → ℝ) := fun n ↦ Set.pi Set.univ fun k ↦ Set.Iic (x k + 1 / (n + 1 : ℝ))
  let L : ℕ → Set (Fin d → ℝ) := fun n ↦ Set.pi Set.univ fun k ↦ Set.Iic (x k - 1 / (n + 1 : ℝ))
  have hU_inter : (⋂ n : ℕ, U n) = Set.pi Set.univ fun k ↦ Set.Iic (x k) := by
    ext y; simp only [mem_iInter, U, Set.mem_pi, mem_univ, mem_Iic, forall_const]
    refine ⟨fun h k ↦ le_of_forall_pos_le_add fun ε hε ↦ ?_,
      fun h n k ↦ (h k).trans (le_add_of_nonneg_right (by positivity))⟩
    obtain ⟨n, hn⟩ := exists_nat_one_div_lt hε
    exact (h n k).trans (by gcongr)
  have hU_tendsto : Tendsto (fun n : ℕ ↦ jointCdf μ (fun k ↦ x k + 1 / (n + 1 : ℝ))) atTop
      (𝓝 (jointCdf μ x)) := by
    have ht := (ENNReal.tendsto_toReal (measure_ne_top μ _)).comp (tendsto_measure_iInter_atTop
      (s := U) (fun _ ↦ (MeasurableSet.univ_pi fun _ ↦ measurableSet_Iic).nullMeasurableSet)
      (fun m n hmn y hy k hk ↦ (hy k hk).trans (by gcongr)) ⟨0, measure_ne_top μ _⟩)
    simpa only [Function.comp_def, U, hU_inter, ← measureReal_def, ← jointCdf_apply] using ht
  have hL_union : (⋃ n : ℕ, L n) = Set.pi Set.univ fun k ↦ Set.Iio (x k) := by
    ext y; simp only [mem_iUnion, L, Set.mem_pi, mem_univ, mem_Iic, mem_Iio, forall_const]
    refine ⟨fun ⟨n, hn⟩ k ↦ (hn k).trans_lt (sub_lt_self _ (by positivity)), fun hy ↦ ?_⟩
    rcases isEmpty_or_nonempty (Fin d) with hd | hd
    · exact ⟨0, fun k ↦ isEmptyElim k⟩
    · obtain ⟨n, hn⟩ := exists_nat_one_div_lt
        ((Finset.lt_inf'_iff Finset.univ_nonempty).2 fun k _ ↦ sub_pos.2 (hy k))
      exact ⟨n, fun k ↦ by
        have hk := hn.le.trans (Finset.inf'_le (fun k : Fin d ↦ x k - y k) (Finset.mem_univ k))
        linarith⟩
  have h_ae : (Set.pi Set.univ fun k ↦ Set.Iio (x k)) =ᵐ[μ]
      Set.pi Set.univ fun k ↦ Set.Iic (x k) := by
    refine (ae_subset.2 (measure_mono_null (fun y hy ↦ ?_) (measure_empty (μ := μ)))).antisymm ?_
    · simp only [Set.mem_sdiff, Set.mem_pi, mem_univ, mem_Iio, mem_Iic, forall_const] at hy
      exact False.elim (hy.2 fun k ↦ (hy.1 k).le)
    · refine ae_subset.2 (measure_mono_null (fun y hy ↦ ?_)
        (measure_iUnion_null fun k ↦ hx.measure_coord_eq_zero k))
      simp only [Set.mem_sdiff, Set.mem_pi, mem_univ, mem_Iic, mem_Iio, forall_const, not_forall,
        not_lt] at hy
      rcases hy.2 with ⟨k, hk⟩; exact mem_iUnion.2 ⟨k, le_antisymm (hy.1 k) hk⟩
  have hL_tendsto : Tendsto (fun n : ℕ ↦ jointCdf μ (fun k ↦ x k - 1 / (n + 1 : ℝ))) atTop
      (𝓝 (jointCdf μ x)) := by
    have ht := (ENNReal.tendsto_toReal (measure_ne_top μ _)).comp
      (tendsto_measure_iUnion_atTop (s := L) fun m n hmn y hy k hk ↦ (hy k hk).trans (by gcongr))
    rw [hL_union, measure_congr h_ae] at ht
    simpa only [Function.comp_def, L, ← measureReal_def, ← jointCdf_apply] using ht
  rw [Metric.continuousAt_iff]; intro ε hε
  obtain ⟨N₁, hN₁⟩ := eventually_atTop.1 (hU_tendsto.eventually (Metric.ball_mem_nhds _ hε))
  obtain ⟨N₂, hN₂⟩ := eventually_atTop.1 (hL_tendsto.eventually (Metric.ball_mem_nhds _ hε))
  set N : ℕ := max N₁ N₂
  refine ⟨1 / (N + 1 : ℝ), by positivity, fun {y} hy ↦ ?_⟩
  have hbounds : ∀ k : Fin d, x k - 1 / (N + 1 : ℝ) ≤ y k ∧ y k ≤ x k + 1 / (N + 1 : ℝ) := by
    intro k; have hk := (dist_pi_lt_iff (by positivity)).1 hy k
    rw [Real.dist_eq, abs_lt] at hk; exact ⟨by linarith, by linarith⟩
  have h1 := jointCdf_mono μ fun k ↦ (hbounds k).1
  have h2 := jointCdf_mono μ fun k ↦ (hbounds k).2
  have hU_lt := (abs_lt.1 (by simpa only [Real.dist_eq] using hN₁ N (le_max_left N₁ N₂))).2
  have hL_gt := (abs_lt.1 (by simpa only [Real.dist_eq] using hN₂ N (le_max_right N₁ N₂))).1
  rw [Real.dist_eq, abs_lt]; exact ⟨by linarith, by linarith⟩

/-- For a finite Borel measure on `Fin d → ℝ`, each coordinate marginal assigns nonzero mass to
at most countably many points of `ℝ`. -/
theorem countable_marginal_singleton_ne_zero {d : ℕ} (μ : Measure (Fin d → ℝ))
    [IsFiniteMeasure μ] (k : Fin d) :
    {r : ℝ | (μ.map (fun y : Fin d → ℝ ↦ y k)) {r} ≠ 0}.Countable := by
  have h := Measure.countable_meas_level_set_pos (μ := μ) (continuous_apply k).measurable
  convert h using 1; ext r
  rw [mem_ofPred_eq, mem_ofPred_eq,
    Measure.map_apply (continuous_apply k).measurable (measurableSet_singleton r), pos_iff_ne_zero]
  rfl

/-- For a finite Borel measure on `Fin d → ℝ`, the continuity points of each coordinate marginal
form a dense subset of `ℝ`. -/
theorem dense_marginal_singleton_eq_zero {d : ℕ} (μ : Measure (Fin d → ℝ))
    [IsFiniteMeasure μ] (k : Fin d) :
    Dense {r : ℝ | (μ.map (fun y : Fin d → ℝ ↦ y k)) {r} = 0} := by
  have heq : {r : ℝ | (μ.map (fun y : Fin d → ℝ ↦ y k)) {r} = 0} =
      ({r : ℝ | (μ.map (fun y : Fin d → ℝ ↦ y k)) {r} ≠ 0})ᶜ := by ext r; simp
  rw [heq]; exact (countable_marginal_singleton_ne_zero μ k).dense_compl ℝ

/-- Every nonempty open interval `(a, b)` contains a continuity point of the `k`-th coordinate
marginal of a finite measure on `Fin d → ℝ`. -/
theorem exists_mem_Ioo_marginal_singleton_eq_zero {d : ℕ} (μ : Measure (Fin d → ℝ))
    [IsFiniteMeasure μ] (k : Fin d) {a b : ℝ} (hab : a < b) :
    ∃ r ∈ Set.Ioo a b, (μ.map (fun y : Fin d → ℝ ↦ y k)) {r} = 0 :=
  (dense_marginal_singleton_eq_zero μ k).inter_open_nonempty (Set.Ioo a b) isOpen_Ioo
    (nonempty_Ioo.2 hab)

end JointCdf

/-! ### Half-open boxes and inclusion–exclusion formula -/

section OpenClosedBox

/-- The half-open box `∏ k, (a k, b k]` in `Fin d → ℝ`. -/
def openClosedBox {d : ℕ} (a b : Fin d → ℝ) : Set (Fin d → ℝ) :=
  Set.pi Set.univ fun k ↦ Set.Ioc (a k) (b k)

/-- Unfolding of `MeasureTheory.openClosedBox`. -/
theorem openClosedBox_def {d : ℕ} (a b : Fin d → ℝ) :
    openClosedBox a b = Set.pi Set.univ fun k ↦ Set.Ioc (a k) (b k) := by rfl

/-- Coordinatewise membership characterization for `MeasureTheory.openClosedBox`. -/
theorem mem_openClosedBox {d : ℕ} {a b y : Fin d → ℝ} :
    y ∈ openClosedBox a b ↔ ∀ k : Fin d, a k < y k ∧ y k ≤ b k := by simp [openClosedBox]

/-- Every half-open box `openClosedBox a b` is Borel measurable. -/
theorem measurableSet_openClosedBox {d : ℕ} (a b : Fin d → ℝ) :
    MeasurableSet (openClosedBox a b) := MeasurableSet.univ_pi fun _ ↦ measurableSet_Ioc

/-- The intersection of two half-open boxes is the half-open box with coordinatewise maximum
lower bounds and minimum upper bounds. -/
theorem openClosedBox_inter_openClosedBox {d : ℕ} (a₁ b₁ a₂ b₂ : Fin d → ℝ) :
    openClosedBox a₁ b₁ ∩ openClosedBox a₂ b₂ =
      openClosedBox (fun k ↦ max (a₁ k) (a₂ k)) (fun k ↦ min (b₁ k) (b₂ k)) := by
  ext y; simp only [mem_inter_iff, mem_openClosedBox, max_lt_iff, le_min_iff]
  exact ⟨fun ⟨h₁, h₂⟩ k ↦ ⟨⟨(h₁ k).1, (h₂ k).1⟩, ⟨(h₁ k).2, (h₂ k).2⟩⟩,
    fun h ↦ ⟨fun k ↦ ⟨(h k).1.1, (h k).2.1⟩, fun k ↦ ⟨(h k).1.2, (h k).2.2⟩⟩⟩

/-- If `a ≤ b` fails at some coordinate, `openClosedBox a b` is empty. -/
theorem openClosedBox_eq_empty_of_not_le {d : ℕ} {a b : Fin d → ℝ} (hab : ¬ a ≤ b) :
    openClosedBox a b = ∅ := by
  rw [eq_empty_iff_forall_notMem]
  exact fun _ hy ↦ hab fun k ↦ (mem_openClosedBox.1 hy k).1.le.trans (mem_openClosedBox.1 hy k).2

/-- **Inclusion–exclusion box probability formula**: for any finite Borel measure `μ` on
`Fin d → ℝ` and endpoints `a ≤ b`, the real measure of `openClosedBox a b` equals the alternating
sum of `jointCdf μ` over the `2 ^ d` corners `(if k ∈ s then a k else b k)`. -/
theorem measureReal_openClosedBox_eq_sum {d : ℕ} (μ : Measure (Fin d → ℝ)) [IsFiniteMeasure μ]
    {a b : Fin d → ℝ} (hab : a ≤ b) :
    μ.real (openClosedBox a b) =
      ∑ s : Finset (Fin d),
        (-1 : ℝ) ^ s.card * jointCdf μ (fun k ↦ if k ∈ s then a k else b k) := by
  have h_ind_coord : ∀ (k : Fin d) (t : ℝ),
      (Set.Ioc (a k) (b k)).indicator (1 : ℝ → ℝ) t =
        (Set.Iic (b k)).indicator (1 : ℝ → ℝ) t - (Set.Iic (a k)).indicator (1 : ℝ → ℝ) t := by
    intro k t
    by_cases hta : t ≤ a k
    · simp [hta, hta.trans (hab k), show t ∉ Set.Ioc (a k) (b k) from fun ht ↦ ht.1.not_ge hta]
    · by_cases htb : t ≤ b k
      · simp [hta, htb, show t ∈ Set.Ioc (a k) (b k) from ⟨lt_of_not_ge hta, htb⟩]
      · simp [hta, htb, show t ∉ Set.Ioc (a k) (b k) from fun ht ↦ htb ht.2]
  have h_ind_pi : ∀ (c y : Fin d → ℝ),
      (Set.pi Set.univ fun k ↦ Set.Iic (c k)).indicator (1 : (Fin d → ℝ) → ℝ) y =
        ∏ k : Fin d, (Set.Iic (c k)).indicator (1 : ℝ → ℝ) (y k) := fun c y ↦ by
    by_cases hy : ∀ k : Fin d, y k ≤ c k
    · rw [indicator_of_mem (fun k _ ↦ hy k)]; simp [hy]
    · have hym : y ∉ Set.pi Set.univ fun k ↦ Set.Iic (c k) := fun h ↦ hy fun k ↦ h k (mem_univ k)
      rw [indicator_of_notMem hym]
      obtain ⟨k, hk⟩ := not_forall.1 hy
      exact (Finset.prod_eq_zero (Finset.mem_univ k) (by simp [hk])).symm
  have h_ind_box : ∀ y : Fin d → ℝ,
      (openClosedBox a b).indicator (1 : (Fin d → ℝ) → ℝ) y =
        ∑ s : Finset (Fin d), (-1 : ℝ) ^ s.card *
          (Set.pi Set.univ fun k ↦ Set.Iic (if k ∈ s then a k else b k)).indicator
            (1 : (Fin d → ℝ) → ℝ) y := by
    intro y
    have h_lhs : (openClosedBox a b).indicator (1 : (Fin d → ℝ) → ℝ) y =
        ∏ k : Fin d, (Set.Ioc (a k) (b k)).indicator (1 : ℝ → ℝ) (y k) := by
      by_cases hy : y ∈ openClosedBox a b
      · rw [indicator_of_mem hy]
        exact (Finset.prod_eq_one fun k _ ↦ by simp [mem_openClosedBox.1 hy k]).symm
      · rw [indicator_of_notMem hy]
        have hy' : ¬ ∀ k : Fin d, y k ∈ Set.Ioc (a k) (b k) := by simpa [mem_openClosedBox] using hy
        obtain ⟨k, hk⟩ := not_forall.1 hy'
        exact (Finset.prod_eq_zero (Finset.mem_univ k) (indicator_of_notMem hk _)).symm
    rw [h_lhs]; simp_rw [h_ind_coord]
    rw [Finset.prod_sub (s := (Finset.univ : Finset (Fin d)))
      (fun k ↦ (Set.Iic (b k)).indicator (1 : ℝ → ℝ) (y k))
      (fun k ↦ (Set.Iic (a k)).indicator (1 : ℝ → ℝ) (y k)), Finset.powerset_univ]
    refine Finset.sum_congr rfl fun s _ ↦ ?_
    rw [mul_assoc, h_ind_pi]; congr 1
    rw [← Finset.prod_sdiff (Finset.subset_univ s)]; congr 1
    · exact Finset.prod_congr rfl fun k hk ↦ by simp [(Finset.mem_sdiff.1 hk).2]
    · exact Finset.prod_congr rfl fun k hk ↦ by simp [hk]
  calc
    μ.real (openClosedBox a b)
      = ∫ y, (openClosedBox a b).indicator (1 : (Fin d → ℝ) → ℝ) y ∂μ :=
        (integral_indicator_one (measurableSet_openClosedBox a b)).symm
    _ = ∫ y, (∑ s : Finset (Fin d), (-1 : ℝ) ^ s.card *
          (Set.pi Set.univ fun k ↦ Set.Iic (if k ∈ s then a k else b k)).indicator
            (1 : (Fin d → ℝ) → ℝ) y) ∂μ := integral_congr_ae (ae_of_all _ h_ind_box)
    _ = ∑ s : Finset (Fin d), ∫ y, (-1 : ℝ) ^ s.card *
          (Set.pi Set.univ fun k ↦ Set.Iic (if k ∈ s then a k else b k)).indicator
            (1 : (Fin d → ℝ) → ℝ) y ∂μ :=
        integral_finsetSum _ fun s _ ↦
          ((integrable_indicator_iff (MeasurableSet.univ_pi fun _ ↦ measurableSet_Iic)).2
            (integrable_const _).integrableOn).const_mul _
    _ = ∑ s : Finset (Fin d), (-1 : ℝ) ^ s.card *
          jointCdf μ (fun k ↦ if k ∈ s then a k else b k) :=
        Finset.sum_congr rfl fun s _ ↦ by
          rw [integral_const_mul,
            integral_indicator_one (MeasurableSet.univ_pi fun _ ↦ measurableSet_Iic),
            jointCdf_apply]

end OpenClosedBox

/-! ### Multivariate and bivariate convergence criteria -/

section Convergence

private lemma exists_continuity_box_around {d : ℕ} (μ : Measure (Fin d → ℝ)) [IsFiniteMeasure μ]
    (x : Fin d → ℝ) {ε : ℝ} (hε : 0 < ε) :
    ∃ a b : Fin d → ℝ, IsJointCdfContinuityPt μ a ∧ IsJointCdfContinuityPt μ b ∧
      (∀ k : Fin d, a k ∈ Set.Ioo (x k - ε) (x k)) ∧
      (∀ k : Fin d, b k ∈ Set.Ioo (x k) (x k + ε)) := by
  have ha : ∀ k : Fin d, ∃ r ∈ Set.Ioo (x k - ε) (x k), (μ.map (fun y ↦ y k)) {r} = 0 :=
    fun k ↦ exists_mem_Ioo_marginal_singleton_eq_zero μ k (by linarith)
  have hb : ∀ k : Fin d, ∃ r ∈ Set.Ioo (x k) (x k + ε), (μ.map (fun y ↦ y k)) {r} = 0 :=
    fun k ↦ exists_mem_Ioo_marginal_singleton_eq_zero μ k (by linarith)
  exact ⟨fun k ↦ (ha k).choose, fun k ↦ (hb k).choose,
    fun k ↦ (ha k).choose_spec.2, fun k ↦ (hb k).choose_spec.2,
    fun k ↦ (ha k).choose_spec.1, fun k ↦ (hb k).choose_spec.1⟩

/-- Weak convergence of probability measures on `Fin d → ℝ` implies convergence of `jointCdf`
at every marginal continuity point of the limiting probability measure. -/
theorem tendsto_jointCdf_of_tendsto_probabilityMeasure {d : ℕ} {ι : Type*} {l : Filter ι}
    {μs : ι → ProbabilityMeasure (Fin d → ℝ)} {ν : ProbabilityMeasure (Fin d → ℝ)}
    (h : Tendsto μs l (𝓝 ν)) {x : Fin d → ℝ}
    (hx : IsJointCdfContinuityPt (ν : Measure (Fin d → ℝ)) x) :
    Tendsto (fun i ↦ jointCdf (μs i : Measure (Fin d → ℝ)) x) l
      (𝓝 (jointCdf (ν : Measure (Fin d → ℝ)) x)) := by
  have hmeas := ProbabilityMeasure.tendsto_measure_of_null_frontier_of_tendsto' h
    hx.measure_frontier_pi_Iic_eq_zero
  simpa only [jointCdf_apply, measureReal_def, Function.comp_def] using
    (ENNReal.tendsto_toReal (measure_ne_top (ν : Measure (Fin d → ℝ)) _)).comp hmeas

/-- Weak convergence of probability measures on `Fin d → ℝ` implies convergence of `jointCdf`
at every continuity point of the limiting joint distribution function. -/
theorem tendsto_jointCdf_of_tendsto_probabilityMeasure_of_continuousAt {d : ℕ} {ι : Type*}
    {l : Filter ι} {μs : ι → ProbabilityMeasure (Fin d → ℝ)} {ν : ProbabilityMeasure (Fin d → ℝ)}
    (h : Tendsto μs l (𝓝 ν)) {x : Fin d → ℝ}
    (hx : ContinuousAt (jointCdf (ν : Measure (Fin d → ℝ))) x) :
    Tendsto (fun i ↦ jointCdf (μs i : Measure (Fin d → ℝ)) x) l
      (𝓝 (jointCdf (ν : Measure (Fin d → ℝ)) x)) := by
  rw [Metric.tendsto_nhds]; intro ε hε
  obtain ⟨δ, hδ, hball⟩ := (Metric.continuousAt_iff.1 hx) (ε / 2) (half_pos hε)
  obtain ⟨a, b, ha_cont, hb_cont, ha_mem, hb_mem⟩ :=
    exists_continuity_box_around (ν : Measure (Fin d → ℝ)) x hδ
  have ha_cdf : |jointCdf (ν : Measure (Fin d → ℝ)) a - jointCdf (ν : Measure (Fin d → ℝ)) x| <
      ε / 2 := by
    simpa only [Real.dist_eq] using hball ((dist_pi_lt_iff hδ).2 fun k ↦ by
      have hk := ha_mem k
      rw [Real.dist_eq, abs_lt]; exact ⟨by linarith [hk.1], by linarith [hk.2]⟩)
  have hb_cdf : |jointCdf (ν : Measure (Fin d → ℝ)) b - jointCdf (ν : Measure (Fin d → ℝ)) x| <
      ε / 2 := by
    simpa only [Real.dist_eq] using hball ((dist_pi_lt_iff hδ).2 fun k ↦ by
      have hk := hb_mem k
      rw [Real.dist_eq, abs_lt]; exact ⟨by linarith [hk.1], by linarith [hk.2]⟩)
  have ha_ev := (Metric.tendsto_nhds.1 (tendsto_jointCdf_of_tendsto_probabilityMeasure h ha_cont))
    (ε / 2) (half_pos hε)
  have hb_ev := (Metric.tendsto_nhds.1 (tendsto_jointCdf_of_tendsto_probabilityMeasure h hb_cont))
    (ε / 2) (half_pos hε)
  filter_upwards [ha_ev, hb_ev] with i hia hib
  rw [abs_lt] at ha_cdf hb_cdf; rw [Real.dist_eq, abs_lt] at hia hib ⊢
  have hmono_low := jointCdf_mono (μs i : Measure (Fin d → ℝ)) fun k ↦ (ha_mem k).2.le
  have hmono_high := jointCdf_mono (μs i : Measure (Fin d → ℝ)) fun k ↦ (hb_mem k).1.le
  exact ⟨by linarith, by linarith⟩

/-- **Multivariate CDF convergence criterion** (Witting–Müller-Funk): along any countably
generated filter `l`, a family of probability measures `μs : ι → ProbabilityMeasure (Fin d → ℝ)`
converges weakly to `ν` if `jointCdf (μs i)` converges to `jointCdf ν` at every marginal
continuity point `IsJointCdfContinuityPt (ν : Measure (Fin d → ℝ)) x`. -/
theorem tendsto_probabilityMeasure_of_tendsto_jointCdf {d : ℕ} {ι : Type*} {l : Filter ι}
    [l.IsCountablyGenerated] {μs : ι → ProbabilityMeasure (Fin d → ℝ)}
    {ν : ProbabilityMeasure (Fin d → ℝ)}
    (h : ∀ x : Fin d → ℝ, IsJointCdfContinuityPt (ν : Measure (Fin d → ℝ)) x →
      Tendsto (fun i ↦ jointCdf (μs i : Measure (Fin d → ℝ)) x) l
        (𝓝 (jointCdf (ν : Measure (Fin d → ℝ)) x))) :
    Tendsto μs l (𝓝 ν) := by
  set S : Set (Set (Fin d → ℝ)) :=
    {s | ∃ a b : Fin d → ℝ, IsJointCdfContinuityPt (ν : Measure (Fin d → ℝ)) a ∧
      IsJointCdfContinuityPt (ν : Measure (Fin d → ℝ)) b ∧ s = openClosedBox a b}
  have hpi : IsPiSystem S := by
    rintro _ ⟨a₁, b₁, ha₁, hb₁, rfl⟩ _ ⟨a₂, b₂, ha₂, hb₂, rfl⟩ -
    refine ⟨fun k ↦ max (a₁ k) (a₂ k), fun k ↦ min (b₁ k) (b₂ k), ?_, ?_,
      openClosedBox_inter_openClosedBox a₁ b₁ a₂ b₂⟩
    · intro k; dsimp only; rcases max_choice (a₁ k) (a₂ k) with hm | hm <;> rw [hm]
      exacts [ha₁ k, ha₂ k]
    · intro k; dsimp only; rcases min_choice (b₁ k) (b₂ k) with hm | hm <;> rw [hm]
      exacts [hb₁ k, hb₂ k]
  refine hpi.tendsto_probabilityMeasure_of_tendsto_of_mem ?_ ?_ ?_
  · rintro _ ⟨a, b, -, -, rfl⟩; exact measurableSet_openClosedBox a b
  · intro u hu x hx
    obtain ⟨ε, hε, hball⟩ := Metric.mem_nhds_iff.1 (hu.mem_nhds hx)
    obtain ⟨a, b, ha_cont, hb_cont, ha_mem, hb_mem⟩ :=
      exists_continuity_box_around (ν : Measure (Fin d → ℝ)) x hε
    refine ⟨openClosedBox a b, ⟨a, b, ha_cont, hb_cont, rfl⟩, ?_, fun y hy ↦ hball ?_⟩
    · exact mem_of_superset ((isOpen_set_pi Set.finite_univ fun _ _ ↦ isOpen_Ioo).mem_nhds
        fun k _ ↦ ⟨(ha_mem k).2, (hb_mem k).1⟩) (pi_mono fun k _ ↦ Ioo_subset_Ioc_self)
    · rw [Metric.mem_ball, dist_pi_lt_iff hε]; intro k
      have hyk := mem_openClosedBox.1 hy k
      rw [Real.dist_eq, abs_lt]; exact ⟨by linarith [(ha_mem k).1], by linarith [(hb_mem k).2]⟩
  · rintro _ ⟨a, b, ha, hb, rfl⟩
    by_cases hab : a ≤ b
    · rw [← NNReal.tendsto_coe]
      have hcoe (ρ : ProbabilityMeasure (Fin d → ℝ)) :
          (ρ (openClosedBox a b) : ℝ) = (ρ : Measure (Fin d → ℝ)).real (openClosedBox a b) :=
        (ProbabilityMeasure.measureReal_eq_coe_coeFn ρ (openClosedBox a b)).symm
      simp_rw [hcoe, measureReal_openClosedBox_eq_sum _ hab]
      refine tendsto_finsetSum _ fun s _ ↦ Filter.Tendsto.const_mul _ (h _ fun k ↦ ?_)
      by_cases hks : k ∈ s <;> simp only [hks, ↓reduceIte] <;> [exact ha k; exact hb k]
    · simp only [openClosedBox_eq_empty_of_not_le hab, ProbabilityMeasure.coeFn_empty]
      exact tendsto_const_nhds

/-- Along any countably generated filter, weak convergence of probability measures on `Fin d → ℝ`
is equivalent to convergence of `jointCdf` at all marginal continuity points of the limit
measure. -/
theorem tendsto_probabilityMeasure_iff_tendsto_jointCdf {d : ℕ} {ι : Type*} {l : Filter ι}
    [l.IsCountablyGenerated] {μs : ι → ProbabilityMeasure (Fin d → ℝ)}
    {ν : ProbabilityMeasure (Fin d → ℝ)} :
    Tendsto μs l (𝓝 ν) ↔
      ∀ x : Fin d → ℝ, IsJointCdfContinuityPt (ν : Measure (Fin d → ℝ)) x →
        Tendsto (fun i ↦ jointCdf (μs i : Measure (Fin d → ℝ)) x) l
          (𝓝 (jointCdf (ν : Measure (Fin d → ℝ)) x)) :=
  ⟨fun h _ hx ↦ tendsto_jointCdf_of_tendsto_probabilityMeasure h hx,
    tendsto_probabilityMeasure_of_tendsto_jointCdf⟩

/-- Along any countably generated filter, weak convergence of probability measures on `Fin d → ℝ`
is equivalent to convergence of `jointCdf` at all continuity points of the limiting joint
distribution function. -/
theorem tendsto_probabilityMeasure_iff_forall_continuousAt_tendsto_jointCdf {d : ℕ} {ι : Type*}
    {l : Filter ι} [l.IsCountablyGenerated] {μs : ι → ProbabilityMeasure (Fin d → ℝ)}
    {ν : ProbabilityMeasure (Fin d → ℝ)} :
    Tendsto μs l (𝓝 ν) ↔
      ∀ x : Fin d → ℝ, ContinuousAt (jointCdf (ν : Measure (Fin d → ℝ))) x →
        Tendsto (fun i ↦ jointCdf (μs i : Measure (Fin d → ℝ)) x) l
          (𝓝 (jointCdf (ν : Measure (Fin d → ℝ)) x)) :=
  ⟨fun h _ hx ↦ tendsto_jointCdf_of_tendsto_probabilityMeasure_of_continuousAt h hx,
    fun h ↦ tendsto_probabilityMeasure_of_tendsto_jointCdf fun x hx ↦ h x hx.continuousAt_jointCdf⟩

/-- Convergence in distribution of `Fin d → ℝ`-valued random vectors along a countably generated
filter follows from pointwise convergence of `jointCdf` of their laws at all marginal continuity
points of the limiting law. -/
theorem tendstoInDistribution_of_tendsto_jointCdf {d : ℕ} {ι Ω' : Type*} {Ω : ι → Type*}
    {m : ∀ i, MeasurableSpace (Ω i)} {P : (i : ι) → Measure (Ω i)}
    [∀ i, IsProbabilityMeasure (P i)] {m' : MeasurableSpace Ω'} {μ' : Measure Ω'}
    [IsProbabilityMeasure μ'] {l : Filter ι} [l.IsCountablyGenerated]
    {X : (i : ι) → Ω i → Fin d → ℝ} {Z : Ω' → Fin d → ℝ}
    (hX : ∀ i, AEMeasurable (X i) (P i)) (hZ : AEMeasurable Z μ')
    (h : ∀ x : Fin d → ℝ, IsJointCdfContinuityPt (μ'.map Z) x →
      Tendsto (fun i ↦ jointCdf ((P i).map (X i)) x) l (𝓝 (jointCdf (μ'.map Z) x))) :
    TendstoInDistribution X l Z P μ' :=
  ⟨hX, hZ, tendsto_probabilityMeasure_of_tendsto_jointCdf h⟩

/-- Along a countably generated filter, `Fin d → ℝ`-valued random vectors converge in distribution
if and only if their joint distribution functions converge at all marginal continuity points of the
limiting law. -/
theorem tendstoInDistribution_iff_tendsto_jointCdf {d : ℕ} {ι Ω' : Type*} {Ω : ι → Type*}
    {m : ∀ i, MeasurableSpace (Ω i)} {P : (i : ι) → Measure (Ω i)}
    [∀ i, IsProbabilityMeasure (P i)] {m' : MeasurableSpace Ω'} {μ' : Measure Ω'}
    [IsProbabilityMeasure μ'] {l : Filter ι} [l.IsCountablyGenerated]
    {X : (i : ι) → Ω i → Fin d → ℝ} {Z : Ω' → Fin d → ℝ}
    (hX : ∀ i, AEMeasurable (X i) (P i)) (hZ : AEMeasurable Z μ') :
    TendstoInDistribution X l Z P μ' ↔
      ∀ x : Fin d → ℝ, IsJointCdfContinuityPt (μ'.map Z) x →
        Tendsto (fun i ↦ jointCdf ((P i).map (X i)) x) l (𝓝 (jointCdf (μ'.map Z) x)) :=
  ⟨fun h _ hx ↦ tendsto_jointCdf_of_tendsto_probabilityMeasure h.tendsto hx,
    tendstoInDistribution_of_tendsto_jointCdf hX hZ⟩

/-- Bivariate specialization to `ℝ × ℝ` via `Homeomorph.finTwoArrow`: a pair of real random
variables `(X i, Y i)` converges in distribution to `(Z, W)` along a countably generated filter
provided `(P i).real {ω | X i ω ≤ x ∧ Y i ω ≤ y}` converges to `μ'.real {ω | Z ω ≤ x ∧ W ω ≤ y}`
at every `(x, y)` where both marginal singletons `μ' {ω | Z ω = x}` and `μ' {ω | W ω = y}` vanish.
-/
theorem tendstoInDistribution_prodMk_of_tendsto_measureReal_le {ι Ω' : Type*} {Ω : ι → Type*}
    {m : ∀ i, MeasurableSpace (Ω i)} {P : (i : ι) → Measure (Ω i)}
    [∀ i, IsProbabilityMeasure (P i)] {m' : MeasurableSpace Ω'} {μ' : Measure Ω'}
    [IsProbabilityMeasure μ'] {l : Filter ι} [l.IsCountablyGenerated]
    {X Y : (i : ι) → Ω i → ℝ} {Z W : Ω' → ℝ}
    (hX : ∀ i, AEMeasurable (X i) (P i)) (hY : ∀ i, AEMeasurable (Y i) (P i))
    (hZ : AEMeasurable Z μ') (hW : AEMeasurable W μ')
    (h : ∀ x y : ℝ, μ' {ω | Z ω = x} = 0 ∧ μ' {ω | W ω = y} = 0 →
      Tendsto (fun i ↦ (P i).real {ω | X i ω ≤ x ∧ Y i ω ≤ y}) l
        (𝓝 (μ'.real {ω | Z ω ≤ x ∧ W ω ≤ y}))) :
    TendstoInDistribution (fun i ω ↦ (X i ω, Y i ω)) l (fun ω ↦ (Z ω, W ω)) P μ' := by
  let e : (Fin 2 → ℝ) ≃ₜ ℝ × ℝ := Homeomorph.finTwoArrow
  let X' : (i : ι) → Ω i → Fin 2 → ℝ := fun i ω ↦ e.symm (X i ω, Y i ω)
  let Z' : Ω' → Fin 2 → ℝ := fun ω ↦ e.symm (Z ω, W ω)
  have hX' : ∀ i, AEMeasurable (X' i) (P i) :=
    fun i ↦ e.symm.continuous.measurable.comp_aemeasurable ((hX i).prodMk (hY i))
  have hZ' : AEMeasurable Z' μ' := e.symm.continuous.measurable.comp_aemeasurable (hZ.prodMk hW)
  have h_fin2 : TendstoInDistribution X' l Z' P μ' := by
    refine tendstoInDistribution_of_tendsto_jointCdf hX' hZ' fun x hx ↦ ?_
    have hZ_null : μ' {ω | Z ω = x 0} = 0 := by
      have h0 := hx 0
      rw [AEMeasurable.map_map_of_aemeasurable (continuous_apply 0).aemeasurable hZ',
        show (fun y : Fin 2 → ℝ ↦ y 0) ∘ Z' = Z from rfl,
        Measure.map_apply_of_aemeasurable hZ (measurableSet_singleton (x 0))] at h0
      exact h0
    have hW_null : μ' {ω | W ω = x 1} = 0 := by
      have h1 := hx 1
      rw [AEMeasurable.map_map_of_aemeasurable (continuous_apply 1).aemeasurable hZ',
        show (fun y : Fin 2 → ℝ ↦ y 1) ∘ Z' = W from rfl,
        Measure.map_apply_of_aemeasurable hW (measurableSet_singleton (x 1))] at h1
      exact h1
    have h_eq_lhs : ∀ i, jointCdf ((P i).map (X' i)) x =
        (P i).real {ω | X i ω ≤ x 0 ∧ Y i ω ≤ x 1} := fun i ↦ by
      rw [jointCdf_map (P i) (hX' i) x]; congr 1; ext ω; simp [X', e, Fin.forall_fin_two]
    have h_eq_rhs : jointCdf (μ'.map Z') x = μ'.real {ω | Z ω ≤ x 0 ∧ W ω ≤ x 1} := by
      rw [jointCdf_map μ' hZ' x]; congr 1; ext ω; simp [Z', e, Fin.forall_fin_two]
    simpa only [h_eq_lhs, h_eq_rhs] using h (x 0) (x 1) ⟨hZ_null, hW_null⟩
  exact h_fin2.continuous_comp e.continuous

end Convergence

/-! ### Sharpness counterexamples -/

section Witnesses

/-- Counterexample showing that convergence in distribution does not imply CDF convergence at a
marginal atom: on `(ℝ, volume.restrict (Icc 0 1))`, `(ω + 1/(n+1), 1/(n+1))` converges in
distribution to `(ω, 0)`, even though its joint distribution function at the discontinuity point
`(1/2, 0)` equals `0` for all `n` rather than `1/2`. -/
theorem exists_tendstoInDistribution_prodMk_not_tendsto_measureReal_le_at_atom :
    ∃ (μ₀ : Measure ℝ) (_ : IsProbabilityMeasure μ₀) (X Y : ℕ → ℝ → ℝ) (Z W : ℝ → ℝ),
      TendstoInDistribution (fun n ω ↦ (X n ω, Y n ω)) atTop (fun ω ↦ (Z ω, W ω))
        (fun _ ↦ μ₀) μ₀ ∧
      ∃ x y : ℝ, μ₀ {ω | W ω = y} ≠ 0 ∧
        ¬ Tendsto (fun n ↦ μ₀.real {ω | X n ω ≤ x ∧ Y n ω ≤ y}) atTop
          (𝓝 (μ₀.real {ω | Z ω ≤ x ∧ W ω ≤ y})) := by
  let μ₀ : Measure ℝ := volume.restrict (Set.Icc (0 : ℝ) 1)
  have hμ₀ : IsProbabilityMeasure μ₀ := ⟨by simp [μ₀, Real.volume_Icc]⟩
  let X : ℕ → ℝ → ℝ := fun n ω ↦ ω + 1 / (n + 1 : ℝ)
  let Y : ℕ → ℝ → ℝ := fun n _ ↦ 1 / (n + 1 : ℝ)
  let Z : ℝ → ℝ := id
  let W : ℝ → ℝ := fun _ ↦ 0
  have h_real_Iic : ∀ t : ℝ, μ₀.real (Set.Iic t) = max (min 1 t) 0 := fun t ↦ by
    have hinter : Set.Icc (0 : ℝ) 1 ∩ Set.Iic t = Set.Icc (0 : ℝ) (min 1 t) := by
      ext ω; simp [and_assoc]
    rw [measureReal_def, Measure.restrict_apply measurableSet_Iic, Set.inter_comm, hinter,
      Real.volume_Icc, sub_zero, ENNReal.toReal_ofReal']
  have h_tendsto : TendstoInDistribution (fun n ω ↦ (X n ω, Y n ω)) atTop (fun ω ↦ (Z ω, W ω))
      (fun _ ↦ μ₀) μ₀ := by
    refine tendstoInDistribution_prodMk_of_tendsto_measureReal_le
      (fun n ↦ by fun_prop) (fun n ↦ by fun_prop) (by fun_prop) (by fun_prop) ?_
    rintro x y ⟨_, hy⟩
    have hy_ne : y ≠ 0 := fun hy0 ↦ by
      subst hy0; rw [show {ω : ℝ | W ω = 0} = Set.univ from by ext; simp [W], measure_univ] at hy
      exact one_ne_zero hy
    rcases lt_or_gt_of_ne hy_ne with hy_lt | hy_gt
    · have hlhs : ∀ n : ℕ, {ω : ℝ | X n ω ≤ x ∧ Y n ω ≤ y} = ∅ := fun n ↦ by
        ext ω; simp only [mem_ofPred_eq, mem_empty_iff_false, iff_false, not_and, not_le, Y]
        exact fun _ ↦ hy_lt.trans (by positivity)
      have hrhs : {ω : ℝ | Z ω ≤ x ∧ W ω ≤ y} = ∅ := by
        ext ω; simp only [mem_ofPred_eq, mem_empty_iff_false, iff_false, not_and, not_le, W]
        exact fun _ ↦ hy_lt
      simp only [hlhs, hrhs, measureReal_empty]; exact tendsto_const_nhds
    · have hev : ∀ᶠ n : ℕ in atTop, 1 / (n + 1 : ℝ) ≤ y :=
        (tendsto_one_div_add_atTop_nhds_zero_nat.eventually (eventually_lt_nhds hy_gt)).mono
          fun _ h ↦ h.le
      rw [show {ω : ℝ | Z ω ≤ x ∧ W ω ≤ y} = Set.Iic x from by ext ω; simp [Z, W, hy_gt.le],
        h_real_Iic]
      have h_lim : Tendsto (fun n : ℕ ↦ max (min 1 (x - 1 / (n + 1 : ℝ))) 0) atTop
          (𝓝 (max (min 1 x) 0)) :=
        ((by fun_prop : Continuous fun t : ℝ ↦ max (min 1 t) 0).tendsto x).comp <| by
          simpa only [sub_zero] using
            (tendsto_const_nhds (x := x)).sub tendsto_one_div_add_atTop_nhds_zero_nat
      refine h_lim.congr' ?_
      filter_upwards [hev] with n hn
      have hset : {ω : ℝ | X n ω ≤ x ∧ Y n ω ≤ y} = Set.Iic (x - 1 / (n + 1 : ℝ)) := by
        ext ω; simp only [mem_ofPred_eq, mem_Iic, X, Y]
        exact ⟨fun ⟨h1, _⟩ ↦ by linarith, fun h1 ↦ ⟨by linarith, hn⟩⟩
      rw [hset, h_real_Iic]
  refine ⟨μ₀, hμ₀, X, Y, Z, W, h_tendsto, 1 / 2, 0, ?_, ?_⟩
  · rw [show {ω : ℝ | W ω = 0} = Set.univ from by ext; simp [W], measure_univ]; exact one_ne_zero
  · have hlhs : ∀ n : ℕ, μ₀.real {ω : ℝ | X n ω ≤ 1 / 2 ∧ Y n ω ≤ 0} = 0 := fun n ↦ by
      have hem : {ω : ℝ | X n ω ≤ 1 / 2 ∧ Y n ω ≤ 0} = ∅ := by
        ext ω; simp only [mem_ofPred_eq, mem_empty_iff_false, iff_false, not_and, not_le, Y]
        intro _; positivity
      rw [hem, measureReal_empty]
    have hrhs : μ₀.real {ω : ℝ | Z ω ≤ 1 / 2 ∧ W ω ≤ 0} = 1 / 2 := by
      rw [show {ω : ℝ | Z ω ≤ 1 / 2 ∧ W ω ≤ 0} = Set.Iic (1 / 2) from by ext ω; simp [Z, W],
        h_real_Iic]; norm_num
    rw [hrhs]; simp_rw [hlhs]
    intro hconv; have h01 := tendsto_nhds_unique hconv tendsto_const_nhds; norm_num at h01

/-- Counterexample showing that CDF convergence at discontinuity points alone does not imply weak
convergence: there exist probability measures `μ₀, ν₀` on `Fin 2 → ℝ` such that `ν₀` has genuine
marginal discontinuity points (in fact `ν₀ {0} = 1 / 2`), the constant sequence `fun _ ↦ μ₀`
satisfies `jointCdf μ₀ x → jointCdf ν₀ x` at every point `x` where
`¬ IsJointCdfContinuityPt (ν₀ : Measure (Fin 2 → ℝ)) x`, yet `fun _ ↦ μ₀` does not converge weakly
to `ν₀`. -/
theorem exists_not_tendsto_probabilityMeasure_of_tendsto_not_isJointCdfContinuityPt :
    ∃ (μ₀ ν₀ : ProbabilityMeasure (Fin 2 → ℝ)),
      (∃ x : Fin 2 → ℝ, ¬ IsJointCdfContinuityPt (ν₀ : Measure (Fin 2 → ℝ)) x) ∧
      (∀ x : Fin 2 → ℝ, ¬ IsJointCdfContinuityPt (ν₀ : Measure (Fin 2 → ℝ)) x →
        Tendsto (fun _ : ℕ ↦ jointCdf (μ₀ : Measure (Fin 2 → ℝ)) x) atTop
          (𝓝 (jointCdf (ν₀ : Measure (Fin 2 → ℝ)) x))) ∧
      ¬ Tendsto (fun _ : ℕ ↦ μ₀) atTop (𝓝 ν₀) := by
  let u : Measure ℝ := volume.restrict (Set.Icc (1 : ℝ) 2)
  have hu_prob : IsProbabilityMeasure u := ⟨by simp [u, Real.volume_Icc]; norm_num⟩
  let u2 : Measure (Fin 2 → ℝ) := Measure.pi (fun _ : Fin 2 ↦ u)
  let ν₀m : Measure (Fin 2 → ℝ) := (1 / 2 : ℝ≥0∞) • Measure.dirac 0 + (1 / 2 : ℝ≥0∞) • u2
  let μ₀m : Measure (Fin 2 → ℝ) :=
    (1 / 2 : ℝ≥0∞) • Measure.dirac 0 + (1 / 2 : ℝ≥0∞) • Measure.dirac (fun _ ↦ 3)
  have hν₀_prob : IsProbabilityMeasure ν₀m := ⟨by simp [ν₀m, ENNReal.inv_two_add_inv_two]⟩
  have hμ₀_prob : IsProbabilityMeasure μ₀m := ⟨by simp [μ₀m, ENNReal.inv_two_add_inv_two]⟩
  let ν₀ : ProbabilityMeasure (Fin 2 → ℝ) := ⟨ν₀m, hν₀_prob⟩
  let μ₀ : ProbabilityMeasure (Fin 2 → ℝ) := ⟨μ₀m, hμ₀_prob⟩
  have hν₀_coe : (ν₀ : Measure (Fin 2 → ℝ)) = ν₀m := rfl
  have hμ₀_coe : (μ₀ : Measure (Fin 2 → ℝ)) = μ₀m := rfl
  have hu2_coord : ∀ (k : Fin 2) (r : ℝ), (u2.map (fun y : Fin 2 → ℝ ↦ y k)) {r} = 0 := by
    intro k r; rw [(measurePreserving_eval (fun _ : Fin 2 ↦ u) k).map_eq]
    exact nonpos_iff_eq_zero.1 ((Measure.restrict_apply_le _ _).trans (by simp))
  have hu_Iic_zero : u (Set.Iic (0 : ℝ)) = 0 := by
    rw [Measure.restrict_apply measurableSet_Iic,
      show Set.Iic (0 : ℝ) ∩ Set.Icc 1 2 = ∅ from by
        ext r; simp only [mem_inter_iff, mem_Iic, mem_Icc, mem_empty_iff_false, iff_false, not_and]
        intro h1 h2; linarith,
      measure_empty]
  have hu_Iic_two : u (Set.Iic (2 : ℝ)) = 1 := by
    rw [Measure.restrict_apply measurableSet_Iic,
      show Set.Iic (2 : ℝ) ∩ Set.Icc 1 2 = Set.Icc 1 2 from Set.inter_eq_right.2 fun _ hr ↦ hr.2,
      Real.volume_Icc]
    norm_num
  have h_not_cont_zero : ¬ IsJointCdfContinuityPt (ν₀ : Measure (Fin 2 → ℝ)) 0 := by
    intro h0; have hcoord := h0 0; simp only [hν₀_coe, Pi.zero_apply] at hcoord
    have hm : Measurable (fun y : Fin 2 → ℝ ↦ y 0) := (continuous_apply 0).measurable
    rw [Measure.map_apply hm (measurableSet_singleton 0), add_apply, smul_apply, smul_apply,
      smul_eq_mul, smul_eq_mul] at hcoord
    have hdir : Measure.dirac (0 : Fin 2 → ℝ) ((fun y : Fin 2 → ℝ ↦ y 0) ⁻¹' {0}) = 1 := by
      rw [Measure.dirac_apply' _ (hm (measurableSet_singleton 0))]; simp
    rw [hdir, mul_one] at hcoord
    have hge : (1 / 2 : ℝ≥0∞) ≤ 0 := by rw [← hcoord]; exact le_self_add
    norm_num at hge
  have h_nu_coord : ∀ (k : Fin 2) {r : ℝ}, r ≠ 0 →
      (ν₀m.map (fun y : Fin 2 → ℝ ↦ y k)) {r} = 0 := by
    intro k r hr
    have hm : Measurable (fun y : Fin 2 → ℝ ↦ y k) := (continuous_apply k).measurable
    rw [Measure.map_apply hm (measurableSet_singleton r), add_apply, smul_apply, smul_apply,
      smul_eq_mul, smul_eq_mul]
    have hdir : Measure.dirac (0 : Fin 2 → ℝ) ((fun y : Fin 2 → ℝ ↦ y k) ⁻¹' {r}) = 0 := by
      rw [Measure.dirac_apply' _ (hm (measurableSet_singleton r))]; simp [ne_comm.1 hr]
    have hu2_val : u2 ((fun y : Fin 2 → ℝ ↦ y k) ⁻¹' {r}) = 0 := by
      rw [← Measure.map_apply hm (measurableSet_singleton r)]; exact hu2_coord k r
    rw [hdir, hu2_val, mul_zero, add_zero]
  refine ⟨μ₀, ν₀, ⟨0, h_not_cont_zero⟩, ?_, ?_⟩
  · intro x hx
    have hex : ∃ k : Fin 2, x k = 0 := by
      by_contra hne; push Not at hne
      exact hx fun k ↦ hν₀_coe ▸ h_nu_coord k (hne k)
    rcases hex with ⟨k, hk⟩
    have hu2_box : u2 (Set.pi Set.univ fun j ↦ Set.Iic (x j)) = 0 := by
      rw [Measure.pi_pi]; exact Finset.prod_eq_zero (Finset.mem_univ k) (by rw [hk, hu_Iic_zero])
    have hdir3_box :
        Measure.dirac (fun _ : Fin 2 ↦ (3 : ℝ)) (Set.pi Set.univ fun j ↦ Set.Iic (x j)) = 0 := by
      rw [Measure.dirac_apply' _ (MeasurableSet.univ_pi fun _ ↦ measurableSet_Iic)]
      refine indicator_of_notMem (fun hmem ↦ ?_) _
      have h3 : (3 : ℝ) ≤ x k := hmem k (mem_univ k); linarith [hk]
    have h_eq : jointCdf (μ₀ : Measure (Fin 2 → ℝ)) x = jointCdf (ν₀ : Measure (Fin 2 → ℝ)) x := by
      simp only [jointCdf_apply, measureReal_def, hμ₀_coe, hν₀_coe, μ₀m, ν₀m,
        add_apply, smul_apply, smul_eq_mul, hu2_box, hdir3_box, mul_zero, add_zero]
    rw [h_eq]; exact tendsto_const_nhds
  · intro h_tendsto
    let x₂ : Fin 2 → ℝ := fun _ ↦ 2
    have hx₂ : IsJointCdfContinuityPt (ν₀ : Measure (Fin 2 → ℝ)) x₂ :=
      fun k ↦ hν₀_coe ▸ h_nu_coord k (by norm_num [x₂])
    have h_cdf_tendsto := tendsto_jointCdf_of_tendsto_probabilityMeasure h_tendsto hx₂
    have hdir0 :
        Measure.dirac (0 : Fin 2 → ℝ) (Set.pi Set.univ fun j ↦ Set.Iic (x₂ j)) = 1 := by
      rw [Measure.dirac_apply' _ (MeasurableSet.univ_pi fun _ ↦ measurableSet_Iic)]
      exact indicator_of_mem (fun j _ ↦ by simp [x₂]) _
    have hdir3 :
        Measure.dirac (fun _ : Fin 2 ↦ (3 : ℝ)) (Set.pi Set.univ fun j ↦ Set.Iic (x₂ j)) = 0 := by
      rw [Measure.dirac_apply' _ (MeasurableSet.univ_pi fun _ ↦ measurableSet_Iic)]
      exact indicator_of_notMem
        (fun hmem ↦ by have h3 := hmem 0 (mem_univ 0); norm_num [x₂] at h3) _
    have hμ₀_val : jointCdf (μ₀ : Measure (Fin 2 → ℝ)) x₂ = 1 / 2 := by
      rw [jointCdf_apply, measureReal_def, hμ₀_coe, add_apply, smul_apply, smul_apply,
        smul_eq_mul, smul_eq_mul, hdir0, hdir3, mul_one, mul_zero, add_zero]; norm_num
    have hu2_val : u2 (Set.pi Set.univ fun j ↦ Set.Iic (x₂ j)) = 1 := by
      rw [Measure.pi_pi]; exact Finset.prod_eq_one fun j _ ↦ by simp [x₂, hu_Iic_two]
    have hν₀_val : jointCdf (ν₀ : Measure (Fin 2 → ℝ)) x₂ = 1 := by
      rw [jointCdf_apply, measureReal_def, hν₀_coe, add_apply, smul_apply, smul_apply,
        smul_eq_mul, smul_eq_mul, hdir0, hu2_val, mul_one]
      simp [one_div, ENNReal.inv_two_add_inv_two]
    rw [hμ₀_val, hν₀_val] at h_cdf_tendsto
    have heq := tendsto_nhds_unique h_cdf_tendsto tendsto_const_nhds; norm_num at heq

end Witnesses

end MeasureTheory
