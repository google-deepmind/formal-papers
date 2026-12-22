module

public import Mathlib.MeasureTheory.Integral.Bochner.Basic
public import Mathlib.Topology.MetricSpace.Lipschitz
public import TauCeti.MeasureTheory.OptimalTransport.MetricMeasure.Basic

import Mathlib.MeasureTheory.Integral.IntegrableOn
import TauCeti.MeasureTheory.Measure.Portmanteau
import TauCeti.MeasureTheory.Measure.Prokhorov

/-!
# Boundedly Finite Measures, Local Weak* Convergence, and Local Prokhorov Compactness

Boundedly finite Borel measures on metric spaces, sequential local weak* convergence against
bounded continuous functions with bounded support, moving-ball Portmanteau inequalities, and the
local Prokhorov sequential precompactness theorem on complete separable metric spaces.

## References

* David Bate, *Characterising rectifiable metric spaces using tangent spaces*, arXiv:2109.12371
  (2021) (source licensed under CC BY 4.0).
-/

@[expose] public section

open Bornology (IsBounded)
open Filter Function Metric Set
open scoped ENNReal NNReal Topology

namespace MeasureTheory

/-! ### Boundedly finite measures -/

section BoundedlyFinite
/-- A measure on a bornological measurable space is boundedly finite if every bounded set has
finite measure. -/
def IsBoundedlyFinite {X : Type*} [Bornology X] [MeasurableSpace X] (μ : Measure X) : Prop :=
  ∀ s : Set X, IsBounded s → μ s < ∞

/-- Definitional unfolding of `MeasureTheory.IsBoundedlyFinite`. -/
lemma isBoundedlyFinite_def {X : Type*} [Bornology X] [MeasurableSpace X] (μ : Measure X) :
    IsBoundedlyFinite μ = ∀ s : Set X, IsBounded s → μ s < ∞ := rfl

@[simp, grind =]
lemma isBoundedlyFinite_iff {X : Type*} [Bornology X] [MeasurableSpace X] {μ : Measure X} :
    IsBoundedlyFinite μ ↔ ∀ s : Set X, IsBounded s → μ s < ∞ := Iff.rfl

variable {X : Type*} [Bornology X] [MeasurableSpace X]

lemma IsBoundedlyFinite.measure_lt_top {μ : Measure X} (hμ : IsBoundedlyFinite μ) {s : Set X}
    (hs : IsBounded s) : μ s < ∞ := hμ s hs

lemma IsBoundedlyFinite.measure_ne_top {μ : Measure X} (hμ : IsBoundedlyFinite μ) {s : Set X}
    (hs : IsBounded s) : μ s ≠ ∞ := (hμ s hs).ne

/-- Every finite measure is boundedly finite. -/
lemma IsBoundedlyFinite.of_isFiniteMeasure (μ : Measure X) [IsFiniteMeasure μ] :
    IsBoundedlyFinite μ := fun s _ ↦ MeasureTheory.measure_lt_top μ s

/-- The zero measure is boundedly finite. -/
lemma IsBoundedlyFinite.zero : IsBoundedlyFinite (0 : Measure X) := .of_isFiniteMeasure 0

/-- Every Dirac measure is boundedly finite. -/
lemma IsBoundedlyFinite.dirac (x : X) : IsBoundedlyFinite (Measure.dirac x) := .of_isFiniteMeasure _

/-- The sum of two boundedly finite measures is boundedly finite. -/
lemma IsBoundedlyFinite.add {μ ν : Measure X} (hμ : IsBoundedlyFinite μ)
    (hν : IsBoundedlyFinite ν) : IsBoundedlyFinite (μ + ν) :=
  fun s hs ↦ ENNReal.add_lt_top.mpr ⟨hμ s hs, hν s hs⟩

/-- Scaling a boundedly finite measure by a finite constant preserves bounded finiteness. -/
lemma IsBoundedlyFinite.smul {μ : Measure X} (hμ : IsBoundedlyFinite μ) {c : ℝ≥0∞} (hc : c ≠ ∞) :
    IsBoundedlyFinite (c • μ) := fun s hs ↦ ENNReal.mul_lt_top hc.lt_top (hμ s hs)

/-- Restricting a boundedly finite measure to any set preserves bounded finiteness. -/
lemma IsBoundedlyFinite.restrict {μ : Measure X} (hμ : IsBoundedlyFinite μ) (t : Set X) :
    IsBoundedlyFinite (μ.restrict t) :=
  fun s hs ↦ (Measure.restrict_apply_le t s).trans_lt (hμ s hs)

/-- A boundedly finite measure restricted to a bounded set is finite. -/
lemma IsBoundedlyFinite.isFiniteMeasure_restrict {μ : Measure X} (hμ : IsBoundedlyFinite μ)
    {s : Set X} (hs : IsBounded s) : IsFiniteMeasure (μ.restrict s) :=
  ⟨by rw [Measure.restrict_apply_univ]; exact hμ s hs⟩

/-- A finite sum of boundedly finite measures is boundedly finite. -/
lemma IsBoundedlyFinite.finset_sum {ι : Type*} {s : Finset ι} {f : ι → Measure X}
    (hf : ∀ i ∈ s, IsBoundedlyFinite (f i)) : IsBoundedlyFinite (∑ i ∈ s, f i) := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | @insert a s ha ih =>
    rw [Finset.sum_insert ha]
    exact (hf a (Finset.mem_insert_self a s)).add (ih fun i hi ↦ hf i (Finset.mem_insert_of_mem hi))
end BoundedlyFinite

section BoundedlyFiniteMetric
variable {X : Type*} [PseudoMetricSpace X] [MeasurableSpace X]

lemma IsBoundedlyFinite.measure_closedBall_lt_top {μ : Measure X} (hμ : IsBoundedlyFinite μ)
    (x : X) (r : ℝ) : μ (closedBall x r) < ∞ := hμ _ isBounded_closedBall

lemma IsBoundedlyFinite.measure_ball_lt_top {μ : Measure X} (hμ : IsBoundedlyFinite μ)
    (x : X) (r : ℝ) : μ (ball x r) < ∞ := hμ _ isBounded_ball

/-- Every boundedly finite measure on a pseudometric space is locally finite. -/
lemma IsBoundedlyFinite.isLocallyFiniteMeasure {μ : Measure X} (hμ : IsBoundedlyFinite μ) :
    IsLocallyFiniteMeasure μ :=
  ⟨fun x ↦ ⟨ball x 1, ball_mem_nhds x one_pos, hμ.measure_ball_lt_top x 1⟩⟩

/-- Every boundedly finite measure on a pseudometric space is $\sigma$-finite. -/
lemma IsBoundedlyFinite.sigmaFinite {μ : Measure X}
    (hμ : IsBoundedlyFinite μ) : SigmaFinite μ := by
  rcases isEmpty_or_nonempty X with _ | hne
  · exact ⟨⟨⟨fun _ ↦ ∅, fun _ ↦ trivial, fun _ ↦ by simp,
      by simp [Set.eq_empty_of_isEmpty (univ : Set X)]⟩⟩⟩
  · obtain ⟨x⟩ := hne
    exact ⟨⟨⟨fun n ↦ closedBall x n, fun _ ↦ trivial, fun n ↦ hμ.measure_closedBall_lt_top x n,
      by ext y; simp⟩⟩⟩

/-- Any continuous bounded function with bounded topological support is integrable against a
boundedly finite Borel measure. -/
lemma IsBoundedlyFinite.integrable_of_continuous [OpensMeasurableSpace X] {μ : Measure X}
    (hμ : IsBoundedlyFinite μ) {g : X → ℝ} (hg : Continuous g) (hbd : IsBounded (range g))
    (hsupp : IsBounded (tsupport g)) : Integrable g μ := by
  obtain ⟨C, hC⟩ := isBounded_iff_subset_closedBall (0 : ℝ) |>.mp hbd
  refine ((integrableOn_const (C := max C 0) (hs := (hμ _ hsupp).ne)).integrable_indicator
    (isClosed_tsupport g).measurableSet).mono' hg.aestronglyMeasurable (ae_of_all _ fun y ↦ ?_)
  by_cases hy : y ∈ tsupport g
  · simp only [hy, indicator_of_mem, Real.norm_eq_abs]
    exact (le_max_left C 0).trans' (by simpa [Real.dist_eq] using hC (mem_range_self y))
  · simp [hy, image_eq_zero_of_notMem_tsupport hy]

/-- The reference measure of a `TauCeti.MetricMeasureSpace` is boundedly finite. -/
lemma isBoundedlyFinite_of_metricMeasureSpace {Y : Type*} [MetricSpace Y] [MeasurableSpace Y]
    [CompleteSpace Y] [SecondCountableTopology Y] [BorelSpace Y]
    (M : TauCeti.MetricMeasureSpace Y) : IsBoundedlyFinite M.reference := M.finite_bounded

/-- Package a boundedly finite Borel measure on a complete separable metric space as a
`TauCeti.MetricMeasureSpace`. -/
def IsBoundedlyFinite.toMetricMeasureSpace {Y : Type*} [MetricSpace Y] [MeasurableSpace Y]
    [CompleteSpace Y] [SecondCountableTopology Y] [BorelSpace Y] {μ : Measure Y}
    (hμ : IsBoundedlyFinite μ) : TauCeti.MetricMeasureSpace Y := ⟨μ, hμ⟩

@[simp]
lemma IsBoundedlyFinite.reference_toMetricMeasureSpace {Y : Type*} [MetricSpace Y]
    [MeasurableSpace Y] [CompleteSpace Y] [SecondCountableTopology Y] [BorelSpace Y]
    {μ : Measure Y} (hμ : IsBoundedlyFinite μ) : hμ.toMetricMeasureSpace.reference = μ := rfl
end BoundedlyFiniteMetric

/-- Concrete non-vacuity and non-tautology witnesses for `MeasureTheory.IsBoundedlyFinite` on
$\mathbb{R}$: $\sum_{n \in \mathbb{N}} \delta_n$ is infinite yet boundedly finite, while counting
measure is not boundedly finite. -/
theorem exists_isBoundedlyFinite_and_not_real :
    (∃ μ : Measure ℝ, IsBoundedlyFinite μ ∧ μ univ = ∞) ∧
      ¬ IsBoundedlyFinite (Measure.count : Measure ℝ) := by
  refine ⟨⟨Measure.sum fun n : ℕ ↦ Measure.dirac (n : ℝ), fun s hs ↦ ?_, ?_⟩, fun h ↦ ?_⟩
  · obtain ⟨R, hR⟩ := isBounded_iff_subset_closedBall (0 : ℝ) |>.mp hs
    obtain ⟨N, hN⟩ := exists_nat_gt R; refine (measure_mono hR).trans_lt ?_
    rw [Measure.sum_apply _ isClosed_closedBall.measurableSet, tsum_eq_sum (s := Finset.range N)]
    · exact ENNReal.sum_lt_top.mpr fun _ _ ↦ MeasureTheory.measure_lt_top _ _
    · intro n hn; rw [Measure.dirac_apply' _ isClosed_closedBall.measurableSet, indicator_of_notMem]
      rw [mem_closedBall, Real.dist_eq, sub_zero, abs_of_nonneg (Nat.cast_nonneg n), not_le]
      exact hN.trans_le (Nat.cast_le.mpr (not_lt.mp (Finset.mem_range.not.mp hn)))
  · rw [Measure.sum_apply _ MeasurableSet.univ]
    simp only [Measure.dirac_apply' _ MeasurableSet.univ, indicator_of_mem (mem_univ _),
      Pi.one_apply]
    exact ENNReal.tsum_const_eq_top_of_ne_zero one_ne_zero
  · have hfin := h _ (isBounded_closedBall (x := (0 : ℝ)) (r := 1))
    rw [Measure.count_apply_infinite (Real.closedBall_eq_Icc ▸ Icc_infinite (by norm_num))] at hfin
    exact lt_irrefl ∞ hfin

/-! ### Local weak* convergence and Portmanteau inequalities -/

section LocalWeak
variable {X : Type*} [TopologicalSpace X] [Bornology X] [MeasurableSpace X]
/-- Sequential local weak* convergence: integrals converge against every bounded continuous
real-valued function with bounded topological support. -/
def TendstoLocalWeak (μs : ℕ → Measure X) (μ : Measure X) : Prop :=
  ∀ g : X → ℝ, Continuous g → IsBounded (range g) → IsBounded (tsupport g) →
    Tendsto (fun i ↦ ∫ y, g y ∂(μs i)) atTop (𝓝 (∫ y, g y ∂μ))

/-- Definitional unfolding of `MeasureTheory.TendstoLocalWeak`. -/
lemma tendstoLocalWeak_def (μs : ℕ → Measure X) (μ : Measure X) :
    TendstoLocalWeak μs μ = ∀ g : X → ℝ, Continuous g → IsBounded (range g) →
      IsBounded (tsupport g) → Tendsto (fun i ↦ ∫ y, g y ∂(μs i)) atTop (𝓝 (∫ y, g y ∂μ)) := rfl

@[simp, grind =]
lemma tendstoLocalWeak_iff {μs : ℕ → Measure X} {μ : Measure X} :
    TendstoLocalWeak μs μ ↔ ∀ g : X → ℝ, Continuous g → IsBounded (range g) →
      IsBounded (tsupport g) → Tendsto (fun i ↦ ∫ y, g y ∂(μs i)) atTop (𝓝 (∫ y, g y ∂μ)) := Iff.rfl

/-- Constant sequences converge locally weak* to themselves. -/
lemma TendstoLocalWeak.const (μ : Measure X) : TendstoLocalWeak (fun _ ↦ μ) μ :=
  fun _ _ _ _ ↦ tendsto_const_nhds

/-- Passing to a subsequence preserves local weak* convergence. -/
lemma TendstoLocalWeak.comp {μs : ℕ → Measure X} {μ : Measure X} (h : TendstoLocalWeak μs μ)
    {φ : ℕ → ℕ} (hφ : Tendsto φ atTop atTop) : TendstoLocalWeak (μs ∘ φ) μ :=
  fun g hgc hgb hgs ↦ (h g hgc hgb hgs).comp hφ
end LocalWeak

section RadialCutoff
variable {X : Type*}
private lemma isBounded_range_Icc {g : X → ℝ} {c d : ℝ} (h : ∀ y, g y ∈ Icc c d) :
    IsBounded (range g) := (isBounded_Icc c d).subset (range_subset_iff.mpr h)

private lemma abs_min_const_sub_le (c a b : ℝ) : |min c a - min c b| ≤ |a - b| := by
  have h := abs_min_sub_min_le_max c a c b
  rwa [sub_self, abs_zero, max_eq_right (abs_nonneg _)] at h

variable [PseudoMetricSpace X]
/-- Normalized radial cutoff equal to `1` on `closedBall x a` and `0` off `closedBall x b`. -/
noncomputable def unitRadialCutoff (x : X) (a b : ℝ) (y : X) : ℝ :=
  max 0 (min 1 ((b - dist y x) / (b - a)))

/-- Definitional unfolding of `MeasureTheory.unitRadialCutoff`. -/
lemma unitRadialCutoff_def (x : X) (a b : ℝ) (y : X) :
    unitRadialCutoff x a b y = max 0 (min 1 ((b - dist y x) / (b - a))) := rfl

lemma unitRadialCutoff_nonneg (x : X) (a b : ℝ) (y : X) :
    0 ≤ unitRadialCutoff x a b y := le_max_left _ _

lemma unitRadialCutoff_le_one (x : X) (a b : ℝ) (y : X) :
    unitRadialCutoff x a b y ≤ 1 := max_le zero_le_one (min_le_left _ _)

lemma unitRadialCutoff_eq_one {x y : X} {a b : ℝ} (hab : a < b) (hy : y ∈ closedBall x a) :
    unitRadialCutoff x a b y = 1 := by
  rw [unitRadialCutoff, min_eq_left ((one_le_div (sub_pos.mpr hab)).mpr
    (by linarith [mem_closedBall.mp hy])), max_eq_right zero_le_one]

lemma unitRadialCutoff_eq_zero {x y : X} {a b : ℝ} (hab : a < b)
    (hy : y ∉ closedBall x b) : unitRadialCutoff x a b y = 0 := by
  rw [unitRadialCutoff, max_eq_left <| (min_le_right _ _).trans <| div_nonpos_of_nonpos_of_nonneg
    (by linarith [not_le.mp (mem_closedBall.not.mp hy)]) (sub_pos.mpr hab).le]

lemma lipschitzWith_unitRadialCutoff (x : X) {a b : ℝ} (hab : a < b) :
    LipschitzWith (1 / (b - a)).toNNReal (unitRadialCutoff x a b) := by
  have hba : 0 < b - a := sub_pos.mpr hab; refine LipschitzWith.of_dist_le_mul fun y z ↦ ?_
  rw [Real.coe_toNNReal _ (by positivity), Real.dist_eq, unitRadialCutoff, unitRadialCutoff,
    max_comm 0, max_comm 0]
  refine ((abs_max_sub_max_le_abs ..).trans (abs_min_const_sub_le 1 ..)).trans ?_
  rw [← sub_div, sub_sub_sub_cancel_left, abs_div, abs_of_pos hba, abs_sub_comm, one_div,
    div_eq_inv_mul]; exact mul_le_mul_of_nonneg_left (abs_dist_sub_le y z x) (inv_nonneg.mpr hba.le)

lemma tsupport_unitRadialCutoff_subset (x : X) {a b : ℝ} (hab : a < b) :
    tsupport (unitRadialCutoff x a b) ⊆ closedBall x b :=
  closure_minimal (fun _ hy ↦ by_contra fun hnb ↦ hy (unitRadialCutoff_eq_zero hab hnb))
    isClosed_closedBall
end RadialCutoff

section Portmanteau
variable {X : Type*} [PseudoMetricSpace X] [MeasurableSpace X] [OpensMeasurableSpace X]

private lemma lintegral_cutoff_le (μ : Measure X) (x : X) {a b : ℝ} (hab : a < b) :
    (∫⁻ y, ENNReal.ofReal (unitRadialCutoff x a b y) ∂μ) ≤ μ (closedBall x b) := by
  rw [← setLIntegral_one, ← lintegral_indicator isClosed_closedBall.measurableSet]
  refine lintegral_mono fun y ↦ ?_; by_cases hy : y ∈ closedBall x b
  · simpa [hy] using ENNReal.ofReal_le_one.mpr (unitRadialCutoff_le_one x a b y)
  · simp [hy, unitRadialCutoff_eq_zero hab hy]

private lemma ofReal_int_cutoff (μ : Measure X) (hμ : IsBoundedlyFinite μ) (x : X) {a b : ℝ}
    (hab : a < b) : ENNReal.ofReal (∫ y, unitRadialCutoff x a b y ∂μ) =
      ∫⁻ y, ENNReal.ofReal (unitRadialCutoff x a b y) ∂μ :=
  ofReal_integral_eq_lintegral_ofReal (hμ.integrable_of_continuous
    (lipschitzWith_unitRadialCutoff x hab).continuous
    (isBounded_range_Icc fun _ ↦ ⟨unitRadialCutoff_nonneg .., unitRadialCutoff_le_one ..⟩)
    (isBounded_closedBall.subset (tsupport_unitRadialCutoff_subset x hab)))
    (ae_of_all _ (unitRadialCutoff_nonneg _ _ _))

private lemma measure_le_ofReal_int_cutoff (μ : Measure X) (hμ : IsBoundedlyFinite μ) (x : X)
    {a b : ℝ} (hab : a < b) :
    μ (closedBall x a) ≤ ENNReal.ofReal (∫ y, unitRadialCutoff x a b y ∂μ) := by
  rw [ofReal_int_cutoff μ hμ x hab, ← setLIntegral_one,
    ← lintegral_indicator isClosed_closedBall.measurableSet]
  exact lintegral_mono fun y ↦ by
    by_cases hy : y ∈ closedBall x a <;> simp [hy, unitRadialCutoff_eq_one hab]

private lemma ofReal_int_cutoff_le_measure (μ : Measure X) (hμ : IsBoundedlyFinite μ) (x : X)
    {a b : ℝ} (hab : a < b) :
    ENNReal.ofReal (∫ y, unitRadialCutoff x a b y ∂μ) ≤ μ (closedBall x b) :=
  (ofReal_int_cutoff μ hμ x hab).trans_le (lintegral_cutoff_le μ x hab)

omit [OpensMeasurableSpace X] in
private lemma tendsto_ofReal_int_cutoff {μs : ℕ → Measure X} {μ : Measure X}
    (hlim : TendstoLocalWeak μs μ) (x : X) {a b : ℝ} (hab : a < b) :
    Tendsto (fun i ↦ ENNReal.ofReal (∫ y, unitRadialCutoff x a b y ∂(μs i))) atTop
      (𝓝 (ENNReal.ofReal (∫ y, unitRadialCutoff x a b y ∂μ))) :=
  (ENNReal.continuous_ofReal.tendsto _).comp <| hlim _
    (lipschitzWith_unitRadialCutoff x hab).continuous
    (isBounded_range_Icc fun _ ↦ ⟨unitRadialCutoff_nonneg .., unitRadialCutoff_le_one ..⟩)
    (isBounded_closedBall.subset (tsupport_unitRadialCutoff_subset x hab))

/-- Portmanteau upper semicontinuity on any closed bounded set under local weak* convergence. -/
theorem TendstoLocalWeak.limsup_closed_le {μs : ℕ → Measure X} {μ : Measure X}
    (hlim : TendstoLocalWeak μs μ) (hμs : ∀ i, IsBoundedlyFinite (μs i))
    (hμ : IsBoundedlyFinite μ) {C : Set X} (hC : IsClosed C) (hCbd : IsBounded C) :
    limsup (fun i ↦ μs i C) atTop ≤ μ C := by
  rcases C.eq_empty_or_nonempty with rfl | ⟨c₀, hc₀⟩; · simp
  obtain ⟨R, hR⟩ := isBounded_iff_subset_closedBall c₀ |>.mp hCbd
  let N : ℕ → Set X := fun n ↦ {y : X | infDist y C ≤ 1 / ((n : ℝ) + 1)}
  have hN_cl : ∀ n, IsClosed (N n) := fun _ ↦ isClosed_le (continuous_infDist_pt C) continuous_const
  have hN_bd : ∀ n, IsBounded (N n) := fun n ↦
    (isBounded_closedBall (x := c₀) (r := R + 1 / ((n : ℝ) + 1) + 1)).subset fun y hy ↦ by
      obtain ⟨w, hwC, _⟩ := (infDist_lt_iff ⟨c₀, hc₀⟩).mp
        (lt_of_le_of_lt (hy : infDist y C ≤ _) (lt_add_one _))
      rw [mem_closedBall]; linarith [dist_triangle y w c₀, mem_closedBall.mp (hR hwC)]
  have hstep : ∀ n : ℕ, limsup (fun i ↦ μs i C) atTop ≤ μ (N n) := fun n ↦ by
    let g : X → ℝ := fun y ↦ max 0 (1 - ((n : ℝ) + 1) * infDist y C)
    have hg0 : ∀ y, 0 ≤ g y := fun _ ↦ le_max_left _ _
    have hg1 : ∀ y, g y ≤ 1 := fun _ ↦
      max_le zero_le_one (sub_le_self 1 (mul_nonneg (by positivity) infDist_nonneg))
    have hgc : Continuous g := continuous_const.max
      (continuous_const.sub (continuous_const.mul (continuous_infDist_pt C)))
    have hgsupp : tsupport g ⊆ N n := closure_minimal (fun y hy ↦ by_contra fun hnot ↦ by
      have hlt : 1 / ((n : ℝ) + 1) < infDist y C := not_le.mp hnot
      rw [div_lt_iff₀ (by positivity : (0 : ℝ) < (n : ℝ) + 1)] at hlt
      exact hy (max_eq_left (sub_nonpos.mpr (by linarith)))) (hN_cl n)
    have hgb := isBounded_range_Icc fun y ↦ ⟨hg0 y, hg1 y⟩; have hgs := (hN_bd n).subset hgsupp
    refine (limsup_le_limsup (Eventually.of_forall fun i ↦ ?_)).trans
      (((ENNReal.continuous_ofReal.tendsto _).comp (hlim g hgc hgb hgs)).limsup_eq.trans_le ?_)
    · dsimp only [Function.comp_apply]
      rw [ofReal_integral_eq_lintegral_ofReal ((hμs i).integrable_of_continuous hgc hgb hgs)
        (ae_of_all _ hg0), ← setLIntegral_one, ← lintegral_indicator hC.measurableSet]
      exact lintegral_mono fun y ↦ by by_cases hy : y ∈ C <;> simp [hy, g, infDist_zero_of_mem]
    · rw [ofReal_integral_eq_lintegral_ofReal (hμ.integrable_of_continuous hgc hgb hgs)
        (ae_of_all _ hg0), ← setLIntegral_one, ← lintegral_indicator (hN_cl n).measurableSet]
      refine lintegral_mono fun y ↦ ?_; by_cases hy : y ∈ N n
      · simpa [hy] using ENNReal.ofReal_le_one.mpr (hg1 y)
      · simp [image_eq_zero_of_notMem_tsupport fun hm ↦ hy (hgsupp hm)]
  have hinter : (⋂ n : ℕ, N n) = C := Subset.antisymm (fun y hy ↦ by
    rw [← hC.closure_eq, mem_closure_iff_infDist_zero ⟨c₀, hc₀⟩]
    exact le_antisymm (le_of_forall_pos_le_add fun ε hε ↦ let ⟨n, hn⟩ := exists_nat_one_div_lt hε
      by linarith [show infDist y C ≤ 1 / ((n : ℝ) + 1) from mem_iInter.mp hy n]) infDist_nonneg)
    (subset_iInter fun n y hy ↦ by
      change infDist y C ≤ 1 / ((n : ℝ) + 1); rw [infDist_zero_of_mem hy]; positivity)
  have htend := tendsto_measure_iInter_atTop (s := N)
    (fun n ↦ (hN_cl n).measurableSet.nullMeasurableSet)
    (fun m n hmn y hy ↦ (hy : infDist y C ≤ _).trans
      (one_div_le_one_div_of_le (by positivity : (0 : ℝ) < (m : ℝ) + 1) (by gcongr)))
    ⟨0, (hμ _ (hN_bd 0)).ne⟩
  rw [hinter] at htend; exact ge_of_tendsto htend (Eventually.of_forall hstep)

/-- Moving-ball lower semicontinuity under local weak* convergence: if $\mu_i \rightharpoonup \mu$
and $x_i \to x$, then $\mu(B(x, r)) \le \liminf_i \mu_i(B(x_i, r))$ for every $r > 0$. -/
theorem TendstoLocalWeak.measure_ball_le_liminf {μs : ℕ → Measure X} {μ : Measure X}
    (hlim : TendstoLocalWeak μs μ) (hμs : ∀ i, IsBoundedlyFinite (μs i))
    (hμ : IsBoundedlyFinite μ) {xs : ℕ → X} {x : X} (hx : Tendsto xs atTop (𝓝 x)) {r : ℝ}
    (hr : 0 < r) : μ (ball x r) ≤ liminf (fun i ↦ μs i (ball (xs i) r)) atTop := by
  have hstep : ∀ ε : ℝ, 0 < ε →
      μ (closedBall x (r - ε)) ≤ liminf (fun i ↦ μs i (ball (xs i) r)) atTop := fun ε hε ↦ by
    have hab : r - ε < r - ε / 2 := by linarith
    refine (measure_le_ofReal_int_cutoff μ hμ x hab).trans <|
      (tendsto_ofReal_int_cutoff hlim x hab).liminf_eq.symm.trans_le <| liminf_le_liminf ?_
    filter_upwards [hx.eventually (ball_mem_nhds x (half_pos hε))] with i hi
    refine (ofReal_int_cutoff_le_measure (μs i) (hμs i) x hab).trans (measure_mono fun y hy ↦ ?_)
    rw [mem_ball]; linarith [dist_triangle y x (xs i), mem_closedBall.mp hy,
      show dist x (xs i) < ε / 2 by rwa [dist_comm, ← mem_ball]]
  have hunion : ball x r = ⋃ n : ℕ, closedBall x (r - r / ((n : ℝ) + 2)) := by
    ext y; simp only [mem_ball, mem_iUnion, mem_closedBall]
    refine ⟨fun hy ↦ ?_, fun ⟨n, hn⟩ ↦ by linarith [div_pos hr (by positivity : (0 : ℝ) < n + 2)]⟩
    obtain ⟨n, hn⟩ := exists_nat_one_div_lt (div_pos (sub_pos.mpr hy) hr)
    have h1 : 1 / ((n : ℝ) + 2) < (r - dist y x) / r := lt_of_le_of_lt (by gcongr; linarith) hn
    have hm := mul_lt_mul_of_pos_left h1 hr; rw [mul_div_cancel₀ _ hr.ne'] at hm
    exact ⟨n, by linarith [show r * (1 / ((n : ℝ) + 2)) = r / (n + 2) by ring]⟩
  have hmono : Monotone fun n : ℕ ↦ closedBall x (r - r / ((n : ℝ) + 2)) :=
    fun _ _ hmn ↦ closedBall_subset_closedBall (by gcongr)
  rw [hunion, hmono.measure_iUnion]; exact iSup_le fun n ↦ hstep _ (by positivity)

/-- Moving-ball upper semicontinuity under local weak* convergence: if $\mu_i \rightharpoonup \mu$
and $x_i \to x$, then $\limsup_i \mu_i(\overline{B}(x_i, r)) \le \mu(\overline{B}(x, r))$. -/
theorem TendstoLocalWeak.limsup_closedBall_le {μs : ℕ → Measure X} {μ : Measure X}
    (hlim : TendstoLocalWeak μs μ) (hμs : ∀ i, IsBoundedlyFinite (μs i))
    (hμ : IsBoundedlyFinite μ) {xs : ℕ → X} {x : X} (hx : Tendsto xs atTop (𝓝 x)) (r : ℝ) :
    limsup (fun i ↦ μs i (closedBall (xs i) r)) atTop ≤ μ (closedBall x r) := by
  have hstep : ∀ n : ℕ, limsup (fun i ↦ μs i (closedBall (xs i) r)) atTop ≤
      μ (closedBall x (r + 1 / ((n : ℝ) + 1))) := fun n ↦ by
    let ε : ℝ := 1 / ((n : ℝ) + 1)
    have hab : r + ε / 2 < r + ε := by linarith [show 0 < ε by positivity]
    refine (limsup_le_limsup ?_).trans <| (tendsto_ofReal_int_cutoff hlim x hab).limsup_eq.trans_le
      (ofReal_int_cutoff_le_measure μ hμ x hab)
    filter_upwards [hx.eventually (ball_mem_nhds x (by positivity : 0 < ε / 2))] with i hi
    refine (measure_mono fun y hy ↦ ?_).trans (measure_le_ofReal_int_cutoff (μs i) (hμs i) x hab)
    rw [mem_closedBall]; linarith [dist_triangle y (xs i) x, mem_closedBall.mp hy, mem_ball.mp hi]
  have hinter : (⋂ n : ℕ, closedBall x (r + 1 / ((n : ℝ) + 1))) = closedBall x r := by
    ext y; simp only [mem_iInter, mem_closedBall]
    exact ⟨fun hy ↦ le_of_forall_pos_le_add fun ε hε ↦
      let ⟨n, hn⟩ := exists_nat_one_div_lt hε; by linarith [hy n],
      fun hy n ↦ by linarith [show (0 : ℝ) < 1 / ((n : ℝ) + 1) by positivity]⟩
  have htend := tendsto_measure_iInter_atTop (s := fun n : ℕ ↦ closedBall x (r + 1 / ((n : ℝ) + 1)))
    (fun _ ↦ isClosed_closedBall.measurableSet.nullMeasurableSet)
    (fun _ _ hmn ↦ closedBall_subset_closedBall (by gcongr))
    ⟨0, (hμ.measure_closedBall_lt_top x _).ne⟩
  rw [hinter] at htend; exact ge_of_tendsto htend (Eventually.of_forall hstep)
end Portmanteau

/-! ### Local Prokhorov compactness theorem -/

section LocalProkhorov
variable {X : Type*} [PseudoMetricSpace X] [MeasurableSpace X]

/-- A family of measures is locally bounded and tight relative to a basepoint `x` if every closed
ball about `x` has uniformly bounded mass and uniformly small mass outside some compact set. -/
def IsLocallyTightBounded (x : X) (S : Set (Measure X)) : Prop :=
  (∀ r : ℝ, 0 < r → ∃ M : ℝ≥0, ∀ μ ∈ S, μ (closedBall x r) ≤ M) ∧
  (∀ r : ℝ, 0 < r → ∀ ε : ℝ≥0∞, 0 < ε → ∃ K : Set X, IsCompact K ∧
    ∀ μ ∈ S, μ (closedBall x r \ K) ≤ ε)

/-- Definitional unfolding of `MeasureTheory.IsLocallyTightBounded`. -/
lemma isLocallyTightBounded_def (x : X) (S : Set (Measure X)) :
    IsLocallyTightBounded x S =
      ((∀ r : ℝ, 0 < r → ∃ M : ℝ≥0, ∀ μ ∈ S, μ (closedBall x r) ≤ M) ∧
      (∀ r : ℝ, 0 < r → ∀ ε : ℝ≥0∞, 0 < ε → ∃ K : Set X, IsCompact K ∧
        ∀ μ ∈ S, μ (closedBall x r \ K) ≤ ε)) := rfl

@[simp, grind =]
lemma isLocallyTightBounded_iff {x : X} {S : Set (Measure X)} :
    IsLocallyTightBounded x S ↔
      (∀ r : ℝ, 0 < r → ∃ M : ℝ≥0, ∀ μ ∈ S, μ (closedBall x r) ≤ M) ∧
      (∀ r : ℝ, 0 < r → ∀ ε : ℝ≥0∞, 0 < ε → ∃ K : Set X, IsCompact K ∧
        ∀ μ ∈ S, μ (closedBall x r \ K) ≤ ε) := Iff.rfl

private lemma exists_localProkhorov_weight [BorelSpace X] {x : X} {S : Set (Measure X)}
    (hS : IsLocallyTightBounded x S) :
    ∃ (w : X → ℝ≥0) (c : ℕ → ℝ≥0), Continuous w ∧ (∀ n, 0 < c n) ∧
      (∀ n : ℕ, ∀ {y : X}, y ∈ closedBall x n → c n ≤ w y) ∧
      (∀ y, 0 < w y) ∧ (∀ y, (w y : ℝ≥0∞) ≤ 1) ∧
      (∀ μ ∈ S, (μ.withDensity fun y ↦ (w y : ℝ≥0∞)) univ ≤ 1) ∧
      (∀ μ ∈ S, ∀ N : ℕ, (μ.withDensity fun y ↦ (w y : ℝ≥0∞))
        (closedBall x (N + 1 : ℝ))ᶜ ≤ ENNReal.ofReal ((1 / 2 : ℝ) ^ N)) := by
  choose M hM using fun n : ℕ ↦ hS.1 (n + 1) (by positivity)
  let c : ℕ → ℝ≥0 := fun n ↦ (2 ^ (n + 1) * (M n + 1))⁻¹
  have hc_pos : ∀ n, 0 < c n := fun _ ↦ inv_pos.mpr (by positivity)
  have hc_le : ∀ n, (c n : ℝ) ≤ (1 / 2 : ℝ) ^ (n + 1) := fun n ↦ by
    simp only [c, NNReal.coe_inv, NNReal.coe_mul, NNReal.coe_pow, NNReal.coe_ofNat, NNReal.coe_add,
      NNReal.coe_one, one_div, inv_pow]
    exact inv_anti₀ (by positivity)
      (le_mul_of_one_le_right (by positivity) (by linarith [NNReal.coe_nonneg (M n)]))
  let ψ : ℕ → X → ℝ≥0 := fun n y ↦ (unitRadialCutoff x n (n + 1 : ℝ) y).toNNReal
  have hψ_cont : ∀ n, Continuous (ψ n) := fun _ ↦
    continuous_real_toNNReal.comp (lipschitzWith_unitRadialCutoff x (by linarith)).continuous
  have hsumm_half : Summable (fun n : ℕ ↦ (1 / 2 : ℝ) ^ (n + 1)) :=
    summable_geometric_two.comp_injective Nat.succ_injective
  have hsumm_c : Summable (fun n ↦ (c n : ℝ)) :=
    Summable.of_nonneg_of_le (fun n ↦ (c n).val_nonneg) hc_le hsumm_half
  have hterm_bd : ∀ n y, ((c n * ψ n y : ℝ≥0) : ℝ) ≤ (c n : ℝ) := fun n y ↦ by
    rw [NNReal.coe_mul]; exact mul_le_of_le_one_right (c n).val_nonneg (show (ψ n y : ℝ) ≤ 1 by
      simpa [ψ] using NNReal.coe_le_coe.mpr (Real.toNNReal_le_one.mpr (unitRadialCutoff_le_one ..)))
  have hsumm_term : ∀ y, Summable (fun k ↦ c k * ψ k y) := fun y ↦
    NNReal.summable_coe.mp <| Summable.of_nonneg_of_le (fun _ ↦ NNReal.coe_nonneg _)
      (fun k ↦ hterm_bd k y) hsumm_c
  let w : X → ℝ≥0 := fun y ↦ ∑' n, c n * ψ n y
  have hw_cont : Continuous w := continuous_induced_rng.mpr <| by
    convert continuous_tsum (fun n ↦ NNReal.continuous_coe.comp (continuous_const.mul (hψ_cont n)))
      hsumm_c fun n y ↦ (Real.norm_of_nonneg (NNReal.coe_nonneg _)).trans_le (hterm_bd n y) using 1
    ext y; exact NNReal.coe_tsum
  have hw_ge : ∀ (n : ℕ) {y : X}, y ∈ closedBall x n → c n ≤ w y := fun n y hy ↦ by
    have h1 : ψ n y = 1 := by simp [ψ, unitRadialCutoff_eq_one (by linarith : (n : ℝ) < n + 1) hy]
    simpa [w, h1] using (hsumm_term y).le_tsum n (fun _ _ ↦ bot_le)
  have hw_pos : ∀ y, 0 < w y := fun y ↦
    let ⟨n, hn⟩ := exists_nat_ge (dist y x); (hc_pos n).trans_le (hw_ge n (mem_closedBall.mpr hn))
  have hw_le1 : ∀ y, (w y : ℝ≥0∞) ≤ 1 := fun y ↦ ENNReal.coe_le_one_iff.mpr <| by
    have h1 : (∑' n : ℕ, (1 / 2 : ℝ) ^ (n + 1)) = 1 := by
      simp_rw [pow_succ', tsum_mul_left, tsum_geometric_two]; norm_num
    have hle : (w y : ℝ) ≤ 1 := by
      rw [NNReal.coe_tsum]
      exact (Summable.tsum_le_tsum (fun k ↦ hterm_bd k y) (NNReal.summable_coe.mpr (hsumm_term y))
        hsumm_c).trans ((hsumm_c.tsum_le_tsum hc_le hsumm_half).trans_eq h1)
    exact_mod_cast hle
  have hterm : ∀ μ ∈ S, ∀ n : ℕ, (c n : ℝ≥0∞) * ∫⁻ y, (ψ n y : ℝ≥0∞) ∂μ ≤
      ENNReal.ofReal ((1 / 2 : ℝ) ^ (n + 1)) := fun μ hμ n ↦
    (mul_le_mul_of_nonneg_left ((lintegral_cutoff_le μ x (by linarith)).trans (hM n μ hμ)) bot_le
      ).trans <| by
        rw [← ENNReal.coe_mul, ← ENNReal.ofReal_coe_nnreal]; refine ENNReal.ofReal_le_ofReal ?_
        rw [NNReal.coe_mul, show (c n : ℝ) = ((2 : ℝ) ^ (n + 1) * ((M n : ℝ) + 1))⁻¹ by simp [c],
          inv_mul_eq_div, div_le_iff₀ (by positivity)]
        have hpow : (0 : ℝ) < (2 : ℝ) ^ (n + 1) := by positivity
        exact (by linarith : (M n : ℝ) ≤ (M n : ℝ) + 1).trans_eq (by
          rw [one_div, inv_pow, ← mul_assoc, inv_mul_cancel₀ hpow.ne', one_mul])
  have htail_gen : ∀ μ ∈ S, ∀ (N : ℕ) (E : Set X), MeasurableSet E →
      (∀ n < N, ∀ y ∈ E, ψ n y = 0) →
      (μ.withDensity fun y ↦ (w y : ℝ≥0∞)) E ≤ ENNReal.ofReal ((1 / 2 : ℝ) ^ N) := by
    intro μ hμ N E hEm hzero; rw [withDensity_apply _ hEm]
    have hcoe : (fun y ↦ (w y : ℝ≥0∞)) = fun y ↦ ∑' n, (c n : ℝ≥0∞) * (ψ n y : ℝ≥0∞) := by
      ext y; rw [ENNReal.coe_tsum (hsumm_term y)]; simp only [ENNReal.coe_mul]
    rw [hcoe, lintegral_tsum (f := fun n y ↦ (c n : ℝ≥0∞) * (ψ n y : ℝ≥0∞)) fun n ↦
      (measurable_const.mul (ENNReal.continuous_coe.comp (hψ_cont n)).measurable).aemeasurable]
    let b : ℕ → ℝ := fun n ↦ if n < N then 0 else (1 / 2 : ℝ) ^ (n + 1)
    have hsumm_b : Summable b := Summable.of_nonneg_of_le
      (fun n ↦ by dsimp [b]; split_ifs <;> positivity)
      (fun n ↦ by dsimp [b]; split_ifs <;> [positivity; exact le_rfl]) hsumm_half
    have hle : ∀ n, ∫⁻ y in E, (c n : ℝ≥0∞) * (ψ n y : ℝ≥0∞) ∂μ ≤ ENNReal.ofReal (b n) := fun n ↦ by
      by_cases hn : n < N
      · rw [setLIntegral_congr_fun hEm (g := fun _ ↦ 0) fun y hy ↦ by simp [hzero n hn y hy],
          lintegral_zero]; exact bot_le
      · simp only [b, hn, ↓reduceIte]
        rw [lintegral_const_mul (c n : ℝ≥0∞) (f := fun y ↦ (ψ n y : ℝ≥0∞))
          (ENNReal.continuous_coe.comp (hψ_cont n)).measurable]
        exact (mul_le_mul_of_nonneg_left
          ((lintegral_mono_set (subset_univ E)).trans_eq (setLIntegral_univ _)) bot_le).trans
            (hterm μ hμ n)
    refine (tsum_le_tsum hle).trans <|
      (ENNReal.ofReal_tsum_of_nonneg (fun n ↦ by dsimp [b]; split_ifs <;> positivity) hsumm_b
        ).symm.trans_le (ENNReal.ofReal_le_ofReal ?_)
    rw [← hsumm_b.sum_add_tsum_nat_add N, Finset.sum_eq_zero (fun n hn ↦ by
      simp [b, Finset.mem_range.mp hn]), zero_add]
    have hf : ∀ k : ℕ, b (k + N) = ((1 / 2 : ℝ) ^ N * (1 / 2 : ℝ)) * (1 / 2 : ℝ) ^ k := fun k ↦ by
      have hnot : ¬ k + N < N := by omega
      simp only [b, hnot, ↓reduceIte]; rw [show k + N + 1 = N + 1 + k by omega, pow_add, pow_succ]
    simp_rw [hf, tsum_mul_left, tsum_geometric_two]; linarith
  refine ⟨w, c, hw_cont, hc_pos, hw_ge, hw_pos, hw_le1, fun μ hμ ↦ ?_, fun μ hμ N ↦ ?_⟩
  · simpa using htail_gen μ hμ 0 univ MeasurableSet.univ (fun _ h ↦ absurd h (Nat.not_lt_zero _))
  · exact htail_gen μ hμ N (closedBall x (N + 1 : ℝ))ᶜ isClosed_closedBall.measurableSet.compl
      fun n hn y hy ↦ by
        have hnot : y ∉ closedBall x (n + 1 : ℝ) := fun hm ↦ hy <|
          closedBall_subset_closedBall (by exact_mod_cast Nat.succ_le_succ hn.le) hm
        simp [ψ, unitRadialCutoff_eq_zero (by linarith : (n : ℝ) < n + 1) hnot]
end LocalProkhorov

section LocalProkhorovProof
variable {X : Type*} [MetricSpace X] [CompleteSpace X] [SecondCountableTopology X]
  [MeasurableSpace X] [BorelSpace X]

omit [SecondCountableTopology X] [BorelSpace X] in
/-- On a complete metric space, uniform finite $\frac{1}{m+1}$-net coverings with geometrically
decaying exceptional mass produce a single compact set with uniform exceptional mass bound. -/
lemma exists_isCompact_sdiff_le_of_finset_covers {x : X} {r : ℝ} {S : Set (Measure X)} {ε : ℝ≥0∞}
    (hcov : ∀ m : ℕ, ∃ F : Finset X, ∀ μ ∈ S,
      μ (closedBall x r \ ⋃ y ∈ F, closedBall y (1 / ((m : ℝ) + 1))) ≤ ε / 2 ^ (m + 2)) :
    ∃ K : Set X, IsCompact K ∧ ∀ μ ∈ S, μ (closedBall x r \ K) ≤ ε := by
  choose F hF using hcov
  let K : Set X := closedBall x r ∩ ⋂ m : ℕ, ⋃ y ∈ F m, closedBall y (1 / ((m : ℝ) + 1))
  have hK_cl : IsClosed K := isClosed_closedBall.inter <| isClosed_iInter fun m ↦
    (F m).finite_toSet.isClosed_biUnion fun _ _ ↦ isClosed_closedBall
  have hK_tb : TotallyBounded K := totallyBounded_iff.mpr fun δ hδ ↦ by
    obtain ⟨m, hm⟩ := exists_nat_one_div_lt hδ
    refine ⟨(F m : Set X), (F m).finite_toSet, fun z hz ↦ ?_⟩
    obtain ⟨y, hyF, hzy⟩ := mem_iUnion₂.mp (mem_iInter.mp hz.2 m)
    exact mem_iUnion₂.mpr ⟨y, hyF, closedBall_subset_ball hm hzy⟩
  refine ⟨K, isCompact_iff_totallyBounded_isComplete.mpr ⟨hK_tb, hK_cl.isComplete⟩, fun μ hμ ↦ ?_⟩
  have hdiff : closedBall x r \ K ⊆
      ⋃ m : ℕ, closedBall x r \ ⋃ y ∈ F m, closedBall y (1 / ((m : ℝ) + 1)) := by
    rintro z ⟨hzB, hzK⟩
    have : ∃ m, z ∉ ⋃ y ∈ F m, closedBall y (1 / ((m : ℝ) + 1)) := by
      by_contra hall; push Not at hall; exact hzK ⟨hzB, mem_iInter.mpr hall⟩
    obtain ⟨m, hm⟩ := this; exact mem_iUnion.mpr ⟨m, hzB, hm⟩
  have hgeom : (∑' j : ℕ, ((2 : ℝ≥0∞)⁻¹) ^ (j + 2)) = (2 : ℝ≥0∞)⁻¹ := by
    have h1 : (1 - (2 : ℝ≥0∞)⁻¹)⁻¹ = 2 := by
      rw [show (1 : ℝ≥0∞) - 2⁻¹ = 2⁻¹ from ENNReal.sub_eq_of_eq_add
        (ENNReal.inv_ne_top.mpr (by norm_num))
        (by simpa [one_div] using (ENNReal.add_halves (1 : ℝ≥0∞)).symm), inv_inv]
    rw [show (fun j : ℕ ↦ ((2 : ℝ≥0∞)⁻¹) ^ (j + 2)) =
        fun j ↦ ((2 : ℝ≥0∞)⁻¹) ^ 2 * ((2 : ℝ≥0∞)⁻¹) ^ j by ext j; rw [add_comm, pow_add],
      ENNReal.tsum_mul_left, ENNReal.tsum_geometric, h1, sq, mul_assoc,
      ENNReal.inv_mul_cancel (by norm_num) (by norm_num), mul_one]
  exact ((measure_mono hdiff).trans (measure_iUnion_le _)).trans <|
    (tsum_le_tsum fun m ↦ hF m μ hμ).trans <| by
      simp_rw [div_eq_mul_inv, ENNReal.tsum_mul_left, ENNReal.inv_pow]
      rw [hgeom]; exact mul_le_of_le_one_right bot_le (ENNReal.inv_le_one.mpr (by norm_num))

omit [CompleteSpace X] [SecondCountableTopology X] in
private lemma exists_subseq_tendstoLocalWeak_of_isLocallyTightBounded {x : X} {S : Set (Measure X)}
    (hS : IsLocallyTightBounded x S) {μs : ℕ → Measure X} (hμs : ∀ i, μs i ∈ S) :
    ∃ (μ : Measure X) (φ : ℕ → ℕ), IsBoundedlyFinite μ ∧ StrictMono φ ∧
      TendstoLocalWeak (μs ∘ φ) μ := by
  obtain ⟨w, c, hw_cont, hc_pos, hw_ge, hw_pos, hw_le1, hmass_S, htail_S⟩ :=
    exists_localProkhorov_weight hS
  let σ : ℕ → Measure X := fun i ↦ (μs i).withDensity (fun y ↦ (w y : ℝ≥0∞))
  have hTight : IsTightMeasureSet (range σ) := by
    rw [isTightMeasureSet_iff_exists_isCompact_measure_compl_le]; intro ε hε
    rcases eq_or_ne ε ∞ with rfl | _; · exact ⟨∅, isCompact_empty, fun _ _ ↦ le_top⟩
    have hε2 : 0 < ε / 2 := ENNReal.div_pos hε.ne' (by norm_num)
    have htail : Tendsto (fun N : ℕ ↦ ENNReal.ofReal ((1 / 2 : ℝ) ^ N)) atTop (𝓝 0) := by
      simpa only [Function.comp_def, ENNReal.ofReal_zero] using
        (ENNReal.continuous_ofReal.tendsto 0).comp
          (tendsto_pow_atTop_nhds_zero_of_lt_one (by norm_num) (by norm_num : (1 / 2 : ℝ) < 1))
    obtain ⟨N, hN⟩ := (htail.eventually (ge_mem_nhds hε2)).exists
    obtain ⟨K, hKcomp, hK⟩ := hS.2 (N + 1 : ℝ) (by positivity) (ε / 2) hε2
    refine ⟨K, hKcomp, ?_⟩; rintro - ⟨i, rfl⟩
    have hpart1 : σ i (closedBall x (N + 1 : ℝ) \ K) ≤ ε / 2 := by
      rw [withDensity_apply _ (isClosed_closedBall.measurableSet.diff hKcomp.measurableSet)]
      exact (setLIntegral_mono_ae (by fun_prop) (ae_of_all _ fun y _ ↦ hw_le1 y)).trans
        ((setLIntegral_one _).trans_le (hK (μs i) (hμs i)))
    exact ((measure_mono fun y hy ↦ by
      by_cases h : y ∈ closedBall x (N + 1 : ℝ) <;> [exact Or.inl ⟨h, hy⟩; exact Or.inr h]).trans
      (measure_union_le _ _)).trans <|
      (add_le_add hpart1 ((htail_S (μs i) (hμs i) N).trans hN)).trans_eq (ENNReal.add_halves ε)
  obtain ⟨ρ, φ, hρ_fin, hφ, -, -, hρ_lim⟩ :=
    TauCeti.exists_subseq_tendsto_integral_of_isTightMeasureSet σ (S := range σ) 1
      (by rintro _ ⟨i, rfl⟩; simpa only [ENNReal.coe_one] using hmass_S (μs i) (hμs i))
      hTight (Frequently.of_forall fun i ↦ mem_range_self i)
  have : IsFiniteMeasure ρ := hρ_fin
  let μ : Measure X := ρ.withDensity (fun y ↦ ((w y)⁻¹ : ℝ≥0))
  have hwInv_cont : Continuous fun y ↦ (w y)⁻¹ := hw_cont.inv₀ fun y ↦ (hw_pos y).ne'
  have hμ_bd : IsBoundedlyFinite μ := fun s hs ↦ by
    obtain ⟨R, hR⟩ := isBounded_iff_subset_closedBall x |>.mp hs; obtain ⟨n, hn⟩ := exists_nat_ge R
    refine ((measure_mono (hR.trans (closedBall_subset_closedBall hn))).trans_eq
      (withDensity_apply _ isClosed_closedBall.measurableSet)).trans_lt ?_
    exact ((setLIntegral_mono_ae (by fun_prop) (ae_of_all _ fun y hy ↦
      ENNReal.coe_le_coe.mpr (inv_anti₀ (hc_pos n) (hw_ge n hy)))).trans_eq
      (setLIntegral_const _ _)).trans_lt
      (ENNReal.mul_lt_top ENNReal.coe_lt_top (MeasureTheory.measure_lt_top ρ _))
  refine ⟨μ, φ, hμ_bd, hφ, fun g hgc hgb hgs ↦ ?_⟩
  obtain ⟨R, hR⟩ := isBounded_iff_subset_closedBall x |>.mp hgs; obtain ⟨n, hn⟩ := exists_nat_ge R
  obtain ⟨C, hC⟩ := isBounded_iff_subset_closedBall (0 : ℝ) |>.mp hgb
  let ffun : X → ℝ := fun y ↦ g y * ((w y : ℝ)⁻¹)
  have hf_bd : ∀ y, |ffun y| ≤ max C 0 * ((c n : ℝ)⁻¹) := fun y ↦ by
    dsimp only [ffun]; rw [abs_mul, abs_inv, abs_of_nonneg (NNReal.coe_nonneg (w y))]
    by_cases hy : y ∈ tsupport g
    · exact mul_le_mul ((show |g y| ≤ C by simpa [Real.dist_eq] using hC (mem_range_self y)).trans
        (le_max_left C 0)) (inv_anti₀ (NNReal.coe_pos.mpr (hc_pos n))
        (by exact_mod_cast hw_ge n (closedBall_subset_closedBall hn (hR hy))))
        (inv_nonneg.mpr (w y).val_nonneg) (le_max_right C 0)
    · simp only [image_eq_zero_of_notMem_tsupport hy, abs_zero, zero_mul]
      exact mul_nonneg (le_max_right C 0) (inv_nonneg.mpr (c n).val_nonneg)
  let f : BoundedContinuousFunction X ℝ := BoundedContinuousFunction.mkOfBound
    ⟨ffun, hgc.mul ((NNReal.continuous_coe.comp hw_cont).inv₀ fun y ↦
      NNReal.coe_ne_zero.mpr (hw_pos y).ne')⟩ (2 * (max C 0 * (c n : ℝ)⁻¹)) fun y z ↦ by
      simp only [ContinuousMap.coe_mk, Real.dist_eq]
      linarith [abs_sub (ffun y) (ffun z), hf_bd y, hf_bd z]
  have hleft : ∀ k, (∫ y, f y ∂(σ (φ k))) = ∫ y, g y ∂(μs (φ k)) := fun k ↦ by
    rw [integral_withDensity_eq_integral_smul hw_cont.measurable]
    refine integral_congr_ae (ae_of_all _ fun y ↦ ?_)
    have hwy : (w y : ℝ) ≠ 0 := NNReal.coe_ne_zero.mpr (hw_pos y).ne'
    simp only [f, BoundedContinuousFunction.mkOfBound_coe, ContinuousMap.coe_mk, ffun,
      NNReal.smul_def, smul_eq_mul]; rw [mul_left_comm, mul_inv_cancel₀ hwy, mul_one]
  have hright : (∫ y, f y ∂ρ) = ∫ y, g y ∂μ := by
    rw [integral_withDensity_eq_integral_smul hwInv_cont.measurable]
    exact integral_congr_ae (ae_of_all _ fun y ↦ by simp [f, ffun, NNReal.smul_def, mul_comm])
  simpa only [Function.comp_apply, hleft, hright] using hρ_lim f

/-- **Local Prokhorov's theorem** on a complete separable metric space: a family of boundedly finite
Borel measures is locally bounded and tight if and only if it is sequentially precompact in the
local weak* topology. -/
theorem isLocallyTightBounded_iff_seqPrecompact (x : X) {S : Set (Measure X)}
    (hS_bd : ∀ μ ∈ S, IsBoundedlyFinite μ) :
    IsLocallyTightBounded x S ↔ ∀ μs : ℕ → Measure X, (∀ i, μs i ∈ S) →
      ∃ (μ : Measure X) (φ : ℕ → ℕ), IsBoundedlyFinite μ ∧ StrictMono φ ∧
        TendstoLocalWeak (μs ∘ φ) μ := by
  refine ⟨fun hS _ hμs ↦ exists_subseq_tendstoLocalWeak_of_isLocallyTightBounded hS hμs,
    fun hpre ↦ ⟨fun r _ ↦ ?_, fun r _ ε hε ↦ ?_⟩⟩
  · by_contra hnot; push Not at hnot
    have hch : ∀ n : ℕ, ∃ μ ∈ S, (n : ℝ≥0∞) < μ (closedBall x r) := fun n ↦
      let ⟨μ, hμ, hlt⟩ := hnot n; ⟨μ, hμ, by simpa using hlt⟩
    choose μs hμs hμs_gt using hch; obtain ⟨μ, φ, hμ_bd, hφ, hlim⟩ := hpre μs hμs
    have hup := hlim.limsup_closedBall_le (fun i ↦ hS_bd _ (hμs _)) hμ_bd
      (tendsto_const_nhds (x := x)) r
    exact (hμ_bd.measure_closedBall_lt_top x r).not_ge <| ENNReal.iSup_natCast ▸ iSup_le fun n ↦
      ((limsup_const (n : ℝ≥0∞)).symm.trans_le (limsup_le_limsup (eventually_atTop.mpr ⟨n,
        fun i hi ↦ (Nat.cast_le.mpr (hi.trans (hφ.id_le i))).trans (hμs_gt (φ i)).le⟩))).trans hup
  · rcases eq_or_ne ε ∞ with rfl | _; · exact ⟨∅, isCompact_empty, fun _ _ ↦ le_top⟩
    have : Nonempty X := ⟨x⟩; obtain ⟨u, hu⟩ := TopologicalSpace.exists_dense_seq X
    refine exists_isCompact_sdiff_le_of_finset_covers fun m ↦ ?_
    let δ : ℝ := 1 / ((m : ℝ) + 1); let η : ℝ≥0∞ := ε / 2 ^ (m + 2)
    have hη : 0 < η := ENNReal.div_pos hε.ne' (ENNReal.pow_ne_top (by norm_num))
    suffices ∃ N : ℕ, ∀ μ ∈ S, μ (closedBall x r \ ⋃ k < N, ball (u k) δ) ≤ η by
      classical
      obtain ⟨N, hN⟩ := this
      refine ⟨(Finset.range N).image u,
        fun μ hμ ↦ (measure_mono <| sdiff_subset_sdiff_right ?_).trans (hN μ hμ)⟩
      exact iUnion₂_subset fun k hk ↦ (subset_biUnion_of_mem
        (Finset.mem_image.mpr ⟨k, Finset.mem_range.mpr hk, rfl⟩)).trans' ball_subset_closedBall
    by_contra hnot; push Not at hnot; choose μs hμs hμs_gt using hnot
    obtain ⟨μ, φ, hμ_bd, hφ, hlim⟩ := hpre μs hμs
    let C : ℕ → Set X := fun n ↦ closedBall x r \ ⋃ k < n, ball (u k) δ
    have hC_cl : ∀ n, IsClosed (C n) := fun _ ↦
      isClosed_closedBall.sdiff (isOpen_iUnion fun _ ↦ isOpen_iUnion fun _ ↦ isOpen_ball)
    have hC_ge : ∀ n, η ≤ μ (C n) := fun n ↦
      ((limsup_const η).symm.trans_le (limsup_le_limsup (eventually_atTop.mpr ⟨n, fun i hi ↦
        (hμs_gt (φ i)).le.trans (measure_mono (sdiff_subset_sdiff_right (iUnion_mono fun _ ↦
          iUnion_subset_iUnion_const fun hk ↦ lt_of_lt_of_le hk (hi.trans (hφ.id_le i)))))⟩))).trans
      (hlim.limsup_closed_le (fun i ↦ hS_bd _ (hμs _)) hμ_bd (hC_cl n)
        (isBounded_closedBall.subset sdiff_subset))
    have hC_inter : (⋂ n : ℕ, C n) = ∅ := eq_empty_iff_forall_notMem.mpr fun y hy ↦ by
      obtain ⟨k, hk⟩ := denseRange_iff.mp hu y δ (by positivity)
      exact (mem_iInter.mp hy (k + 1)).2 (mem_iUnion₂.mpr ⟨k, Nat.lt_succ_self k, mem_ball.mpr hk⟩)
    have htend := tendsto_measure_iInter_atTop (s := C)
      (fun n ↦ (hC_cl n).measurableSet.nullMeasurableSet)
      (fun _ _ hmn ↦ sdiff_subset_sdiff_right (iUnion_mono fun _ ↦
        iUnion_subset_iUnion_const fun hk ↦ lt_of_lt_of_le hk hmn))
      ⟨0, (measure_mono sdiff_subset |>.trans_lt (hμ_bd.measure_closedBall_lt_top x r)).ne⟩
    rw [hC_inter, measure_empty] at htend
    exact hη.not_ge (le_of_tendsto_of_tendsto' tendsto_const_nhds htend hC_ge)

/-- Every locally weak*-convergent sequence of boundedly finite Borel measures on a complete
separable metric space is, together with its limit, locally bounded and tight. -/
theorem isLocallyTightBounded_of_tendstoLocalWeak (x : X) {μs : ℕ → Measure X}
    {μ : Measure X} (hμs : ∀ i, IsBoundedlyFinite (μs i)) (hμ : IsBoundedlyFinite μ)
    (hw : TendstoLocalWeak μs μ) : IsLocallyTightBounded x (range μs ∪ {μ}) := by
  have hS_bf : ∀ ν ∈ range μs ∪ {μ}, IsBoundedlyFinite ν := by
    rintro ν (⟨i, rfl⟩ | hmem); exacts [hμs i, mem_singleton_iff.mp hmem ▸ hμ]
  refine (isLocallyTightBounded_iff_seqPrecompact x hS_bf).mpr fun νs hνs ↦ ?_
  by_cases hconst : ∃ ρ : Measure X, Set.Infinite { n : ℕ | νs n = ρ }
  · obtain ⟨ρ, hinf⟩ := hconst
    obtain ⟨φ, hφ_mono, hφ_eq⟩ := Nat.exists_strictMono_subsequence (P := fun n ↦ νs n = ρ)
      fun N ↦ let ⟨n, hn, hlt⟩ := hinf.exists_gt N; ⟨n, hlt, hn⟩
    exact ⟨ρ, φ, hS_bf ρ (hφ_eq 0 ▸ hνs (φ 0)), hφ_mono,
      (show νs ∘ φ = fun _ ↦ ρ from funext hφ_eq) ▸ TendstoLocalWeak.const ρ⟩
  · push Not at hconst; obtain ⟨N₀, hN₀⟩ := (hconst μ).bddAbove
    choose k hk using fun j : ℕ ↦ (hνs (N₀ + 1 + j)).resolve_right fun hm ↦ by
      have := hN₀ (mem_singleton_iff.mp hm); omega
    have hk_top : Tendsto k atTop atTop := tendsto_atTop_atTop.mpr fun M ↦ by
      obtain ⟨J, hJ⟩ := ((Finset.finite_toSet (Finset.range M)).biUnion fun m _ ↦
        (hconst (μs m)).preimage (add_right_injective (N₀ + 1)).injOn).bddAbove
      exact ⟨J + 1, fun j hj ↦ by_contra fun hlt ↦ by
        have := hJ (mem_biUnion (Finset.mem_range.mpr (not_le.mp hlt)) (hk j).symm); omega⟩
    exact ⟨μ, fun j ↦ N₀ + 1 + j, hμ, fun _ _ h ↦ Nat.add_lt_add_left h _,
      (show νs ∘ (fun j ↦ N₀ + 1 + j) = μs ∘ k from funext fun j ↦ (hk j).symm) ▸ hw.comp hk_top⟩
end LocalProkhorovProof

end MeasureTheory
