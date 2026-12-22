module

public import Mathlib.Topology.MetricSpace.Polish
public import PaperLib.Probability.Cdf.Basic
public import TauCeti.MeasureTheory.Measure.ProbabilityMeasure.Cdf

import Mathlib.MeasureTheory.Constructions.UnitInterval
import Mathlib.MeasureTheory.Function.ConvergenceInDistribution
import Mathlib.MeasureTheory.Measure.Prod
import Mathlib.Topology.Algebra.Module.Cardinality
import PaperLib.Probability.FunctionalLimit.DyadicInterleaving
import TauCeti.MeasureTheory.Measure.Portmanteau

/-!
# Skorokhod's Representation Theorem on the Real Line and Polish Spaces

This module proves Skorokhod's representation theorem on the real line (via generalized inverse
quantile functions and `ProbabilityTheory.IsCdf`) and on arbitrary Polish spaces (via universal
Blackwell–Dubins randomized-radius Borel partition trees and dyadic digit interleaving on the unit
interval), together with counterexamples demonstrating that changing the underlying probability
space can be necessary and that weak convergence cannot be omitted:

1. **Real-line quantile convergence and `IsCdf` Skorokhod representation**: pointwise and a.e.
   convergence of `Measure.quantile` along arbitrary filters, the measure-level representation on
   `(0, 1)`, Borel measurability of `genInvCdf`, and the `IsCdf` Skorokhod representations.
2. **Null-frontier measurable partition trees**: existence
   (`MeasureTheory.Measure.exists_null_frontier_partition_tree`) of refining countable Borel
   partitions of any separable metric space into `μ`-null-frontier sets of exponentially shrinking
   closure diameter.
3. **Canonical universal Polish-space Skorokhod map**: the Blackwell–Dubins representative
   `PaperLib.Probability.skorokhodRep` on `(0, 1)` (and `[0, 1)`), depending only on `μ`,
   together with its Borel measurability, pushforward law identity, almost-sure weak continuity
   along arbitrary filters, and exact Dirac identity.
4. **General Polish-space Skorokhod representation and converse**: measure-level representation on
   `(ℝ, volume.restrict (Set.Ico 0 1))`, the weak-convergence converse and equivalence, and
   random-element coupling (`MeasureTheory.TendstoInDistribution.exists_identDistrib_ae_tendsto`).
5. **Counterexamples**: the alternating Rademacher sequence on `(0, 1)` (necessity of changing the
   probability space) and the alternating Dirac sequence (necessity of weak convergence).

## Main declarations

* `ProbabilityTheory.tendsto_quantile_of_tendsto_of_continuousWithinAt`,
  `ProbabilityTheory.ae_tendsto_quantile_of_tendsto_probabilityMeasure`,
  `ProbabilityTheory.exists_measurable_cdf_ae_tendsto_volume_Ioo_of_tendsto`,
  `ProbabilityTheory.IsCdf.measurable_genInvCdf`,
  `ProbabilityTheory.IsCdf.ae_tendsto_genInvCdf_of_forall_continuousAt_tendsto`,
  `ProbabilityTheory.IsCdf.exists_ae_tendsto_of_forall_continuousAt_tendsto`: real-line quantile
  and `IsCdf` Skorokhod representation theorems.
* `MeasureTheory.Measure.exists_null_frontier_partition_tree`: nested countable Borel partition
  trees with null boundaries and shrinking closure diameters.
* `PaperLib.Probability.skorokhodRep`, `PaperLib.Probability.measurable_skorokhodRep`,
  `PaperLib.Probability.map_skorokhodRep_volume_Ioo`,
  `PaperLib.Probability.map_skorokhodRep_volume_Ico`,
  `PaperLib.Probability.ae_continuousAt_skorokhodRep`,
  `PaperLib.Probability.ae_tendsto_skorokhodRep_of_tendsto`,
  `PaperLib.Probability.skorokhodRep_dirac`: canonical universal (Blackwell–Dubins) Skorokhod
  representation on complete separable metric Borel spaces.
* `PaperLib.Probability.tendsto_of_ae_tendsto_map`,
  `PaperLib.Probability.tendsto_iff_exists_measurable_ae_tendsto_Ico`,
  `MeasureTheory.ProbabilityMeasure.exists_measurable_ae_tendsto_of_tendsto`,
  `MeasureTheory.TendstoInDistribution.exists_identDistrib_ae_tendsto`: Polish-space Skorokhod
  representation and weak-convergence equivalence.
* `ProbabilityTheory.tendstoInDistribution_altRademacher_not_ae_tendsto_and_skorokhod`,
  `ProbabilityTheory.exists_tendstoInDistribution_not_ae_tendsto_and_skorokhod`,
  `ProbabilityTheory.not_exists_ae_tendsto_coupling_of_alternating_dirac`: sharpness
  counterexamples.

## References

* A. V. Skorokhod, *Limit Theorems for Stochastic Processes*, Theory Probab. Appl. 1 (1956),
  261–290, DOI:10.1137/1101022.
* D. Blackwell and L. E. Dubins, *An Extension of Skorohod's Almost Sure Representation Theorem*,
  Proc. Amer. Math. Soc. 89 (1983), 691–692, DOI:10.1090/S0002-9939-1983-0718998-0.
* P. Billingsley, *Convergence of Probability Measures*, 2nd ed., Wiley, 1999,
  DOI:10.1002/9780470316962.
* O. Kallenberg, *Foundations of Modern Probability*, 3rd ed., Springer, 2021,
  DOI:10.1007/978-3-030-61871-1.
* Benjamin Smith, *A Self-Contained Proof of the Portmanteau Theorem*, arXiv:2609.09689 (2026)
  (source licensed under CC BY 4.0).
-/

public section

open BoundedContinuousFunction Filter Function MeasureTheory ProbabilityTheory Set
open scoped ENNReal NNReal Topology

/-! ### Real-line quantile convergence and `IsCdf` Skorokhod representation -/

namespace ProbabilityTheory

/-- Along any weakly convergent family of probability measures on `ℝ`, the lower quantile functions
converge at every level `u ∈ (0, 1)` at which the limiting quantile function is continuous within
`(0, 1)`. -/
theorem tendsto_quantile_of_tendsto_of_continuousWithinAt {ι : Type*} {l : Filter ι}
    {μs : ι → ProbabilityMeasure ℝ} {μ : ProbabilityMeasure ℝ} (hμs : Tendsto μs l (𝓝 μ))
    {u : ℝ} (hu : u ∈ Ioo (0 : ℝ) 1)
    (hcont : ContinuousWithinAt (μ : Measure ℝ).quantile (Ioo 0 1) u) :
    Tendsto (fun i ↦ (μs i : Measure ℝ).quantile u) l (𝓝 ((μ : Measure ℝ).quantile u)) := by
  have hdense : Dense {x : ℝ | ¬ ContinuousAt (cdf (μ : Measure ℝ)) x}ᶜ :=
    ((cdf (μ : Measure ℝ)).mono.countable_not_continuousAt).dense_compl ℝ
  refine tendsto_order.2 ⟨fun a ha ↦ ?_, fun b hb ↦ ?_⟩
  · obtain ⟨x, ⟨hax, hxq⟩, hx_cont⟩ :=
      hdense.inter_open_nonempty (Ioo a ((μ : Measure ℝ).quantile u)) isOpen_Ioo
        (nonempty_Ioo.2 ha)
    have hcdf_lt : cdf (μ : Measure ℝ) x < u :=
      ((μ : Measure ℝ).lt_quantile_iff hu.1 hu.2).1 hxq
    have h_ev :=
      (ProbabilityMeasure.tendsto_cdf_of_tendsto_of_continuousAt hμs
        (not_not.1 hx_cont)).eventually (gt_mem_nhds hcdf_lt)
    filter_upwards [h_ev] with i hi
    exact hax.trans (((μs i : Measure ℝ).lt_quantile_iff hu.1 hu.2).2 hi)
  · set m := ((μ : Measure ℝ).quantile u + b) / 2
    have hqm : (μ : Measure ℝ).quantile u < m := by dsimp [m]; linarith
    have hmb : m < b := by dsimp [m]; linarith
    have hca : ContinuousAt (μ : Measure ℝ).quantile u :=
      hcont.continuousAt (Ioo_mem_nhds hu.1 hu.2)
    obtain ⟨δ, hδ0, hδ⟩ := Metric.mem_nhds_iff.1 (hca.eventually (gt_mem_nhds hqm))
    set v := u + min (δ / 2) ((1 - u) / 2)
    have huv : u < v := by
      have : 0 < min (δ / 2) ((1 - u) / 2) := lt_min (half_pos hδ0) (by linarith [hu.2])
      linarith
    have hv1 : v < 1 := by
      have : min (δ / 2) ((1 - u) / 2) ≤ (1 - u) / 2 := min_le_right _ _
      linarith [hu.2]
    have hv_ball : v ∈ Metric.ball u δ := by
      rw [Metric.mem_ball, Real.dist_eq, abs_of_pos (sub_pos.2 huv)]
      have h1 : v - u ≤ δ / 2 := by dsimp [v]; exact add_sub_cancel_left u _ ▸ min_le_left _ _
      linarith
    have hqv : (μ : Measure ℝ).quantile v < m := hδ hv_ball
    obtain ⟨y, ⟨hmy, hyb⟩, hy_cont⟩ :=
      hdense.inter_open_nonempty (Ioo m b) isOpen_Ioo (nonempty_Ioo.2 hmb)
    have hvcdf : v ≤ cdf (μ : Measure ℝ) y :=
      ((μ : Measure ℝ).quantile_le_iff (hu.1.trans huv) hv1).1 (hqv.trans hmy).le
    have hucdf : u < cdf (μ : Measure ℝ) y := huv.trans_le hvcdf
    have h_ev :=
      (ProbabilityMeasure.tendsto_cdf_of_tendsto_of_continuousAt hμs
        (not_not.1 hy_cont)).eventually (lt_mem_nhds hucdf)
    filter_upwards [h_ev] with i hi
    exact (((μs i : Measure ℝ).quantile_le_iff hu.1 hu.2).2 hi.le).trans_lt hyb

/-- Along any weakly convergent family of probability measures on `ℝ`, the quantile functions
converge almost everywhere with respect to Lebesgue measure restricted to `(0, 1)`. -/
theorem ae_tendsto_quantile_of_tendsto_probabilityMeasure {ι : Type*} {l : Filter ι}
    {μs : ι → ProbabilityMeasure ℝ} {μ : ProbabilityMeasure ℝ} (hμs : Tendsto μs l (𝓝 μ)) :
    ∀ᵐ u ∂volume.restrict (Ioo (0 : ℝ) 1),
      Tendsto (fun i ↦ (μs i : Measure ℝ).quantile u) l (𝓝 ((μ : Measure ℝ).quantile u)) := by
  refine (ae_restrict_iff' measurableSet_Ioo).2 ?_
  filter_upwards [((μ : Measure ℝ).monotoneOn_quantile).countable_not_continuousWithinAt.ae_notMem
    volume] with u hnot hu
  exact tendsto_quantile_of_tendsto_of_continuousWithinAt hμs hu
    (by_contra fun hc ↦ hnot ⟨hu, hc⟩)

/-- **Real-line Skorokhod representation on `(0, 1)`.** Given `Tendsto μs l (𝓝 μ)` in
`ProbabilityMeasure ℝ`, the quantile maps on `(ℝ, volume.restrict (Ioo 0 1))` are measurable, have
exact pushforward laws `μs i` and `μ` (and matching `ProbabilityTheory.cdf`), and converge almost
everywhere along `l`. -/
theorem exists_measurable_cdf_ae_tendsto_volume_Ioo_of_tendsto {ι : Type*} {l : Filter ι}
    {μs : ι → ProbabilityMeasure ℝ} {μ : ProbabilityMeasure ℝ} (hμs : Tendsto μs l (𝓝 μ)) :
    ∃ (Y : ι → ℝ → ℝ) (Y₀ : ℝ → ℝ),
      (∀ i, Measurable (Y i)) ∧ Measurable Y₀ ∧
      (∀ i, (volume.restrict (Ioo (0 : ℝ) 1)).map (Y i) = (μs i : Measure ℝ)) ∧
      (volume.restrict (Ioo (0 : ℝ) 1)).map Y₀ = (μ : Measure ℝ) ∧
      (∀ i, cdf ((volume.restrict (Ioo (0 : ℝ) 1)).map (Y i)) = cdf (μs i : Measure ℝ)) ∧
      cdf ((volume.restrict (Ioo (0 : ℝ) 1)).map Y₀) = cdf (μ : Measure ℝ) ∧
      ∀ᵐ u ∂volume.restrict (Ioo (0 : ℝ) 1), Tendsto (fun i ↦ Y i u) l (𝓝 (Y₀ u)) := by
  refine ⟨fun i ↦ (μs i : Measure ℝ).quantile, (μ : Measure ℝ).quantile,
    fun i ↦ (μs i : Measure ℝ).measurable_quantile, (μ : Measure ℝ).measurable_quantile,
    fun i ↦ (μs i : Measure ℝ).map_quantile_volume_Ioo,
    (μ : Measure ℝ).map_quantile_volume_Ioo,
    fun i ↦ by rw [(μs i : Measure ℝ).map_quantile_volume_Ioo],
    by rw [(μ : Measure ℝ).map_quantile_volume_Ioo],
    ae_tendsto_quantile_of_tendsto_probabilityMeasure hμs⟩

/-- For any cumulative distribution function `F`, its lower generalized inverse `genInvCdf F` is
Borel measurable on `ℝ`. -/
theorem IsCdf.measurable_genInvCdf {F : ℝ → ℝ} (hF : IsCdf F) :
    Measurable (genInvCdf F) := by
  have hq : genInvCdf F = hF.toStieltjesFunction.measure.quantile := by
    ext u
    exact (hF.quantile_measure u).symm
  rw [hq]
  exact hF.toStieltjesFunction.measure.measurable_quantile

/-- For cumulative distribution functions `F_n` converging to `F` at every continuity point of `F`
along a countably generated filter `l`, the lower generalized inverses `genInvCdf (F_n i)` and
`genInvCdf F` are Borel measurable on `ℝ`, push `volume.restrict (Ioo 0 1)` forward to laws with
cumulative distribution functions `F_n i` and `F`, and satisfy `genInvCdf (F_n i) u → genInvCdf F u`
for `volume.restrict (Ioo 0 1)`-almost every `u`. -/
theorem IsCdf.ae_tendsto_genInvCdf_of_forall_continuousAt_tendsto
    {ι : Type*} {l : Filter ι} [l.IsCountablyGenerated]
    {F_n : ι → ℝ → ℝ} {F : ℝ → ℝ} (hFn : ∀ i, IsCdf (F_n i)) (hF : IsCdf F)
    (hlim : ∀ x, ContinuousAt F x → Tendsto (fun i ↦ F_n i x) l (𝓝 (F x))) :
    (∀ i, Measurable (genInvCdf (F_n i))) ∧ Measurable (genInvCdf F) ∧
    (∀ i, (cdf ((volume.restrict (Ioo (0 : ℝ) 1)).map (genInvCdf (F_n i))) : ℝ → ℝ) = F_n i) ∧
    (cdf ((volume.restrict (Ioo (0 : ℝ) 1)).map (genInvCdf F)) : ℝ → ℝ) = F ∧
    ∀ᵐ u ∂volume.restrict (Ioo (0 : ℝ) 1),
      Tendsto (fun i ↦ genInvCdf (F_n i) u) l (𝓝 (genInvCdf F u)) := by
  let μs : ι → ProbabilityMeasure ℝ :=
    fun i ↦ ⟨(hFn i).toStieltjesFunction.measure, (hFn i).isProbabilityMeasure_measure⟩
  let μ : ProbabilityMeasure ℝ := ⟨hF.toStieltjesFunction.measure, hF.isProbabilityMeasure_measure⟩
  have hcdf_s (i : ι) : (cdf (μs i : Measure ℝ) : ℝ → ℝ) = F_n i := (hFn i).cdf_measure
  have hcdf_0 : (cdf (μ : Measure ℝ) : ℝ → ℝ) = F := hF.cdf_measure
  have hweak : Tendsto μs l (𝓝 μ) := by
    rw [ProbabilityMeasure.tendsto_iff_forall_continuousAt_tendsto_cdf]
    intro x hx
    rw [hcdf_0] at hx
    simpa only [hcdf_s, hcdf_0] using hlim x hx
  have hq_s (i : ι) : (μs i : Measure ℝ).quantile = genInvCdf (F_n i) := by
    ext u
    exact (hFn i).quantile_measure u
  have hq_0 : (μ : Measure ℝ).quantile = genInvCdf F := by
    ext u
    exact hF.quantile_measure u
  refine ⟨fun i ↦ (hFn i).measurable_genInvCdf, hF.measurable_genInvCdf, fun i ↦ ?_, ?_, ?_⟩
  · have hmap : (volume.restrict (Ioo (0 : ℝ) 1)).map (genInvCdf (F_n i)) = (μs i : Measure ℝ) := by
      rw [← hq_s i]
      exact (μs i : Measure ℝ).map_quantile_volume_Ioo
    rw [hmap, hcdf_s i]
  · have hmap : (volume.restrict (Ioo (0 : ℝ) 1)).map (genInvCdf F) = (μ : Measure ℝ) := by
      rw [← hq_0]
      exact (μ : Measure ℝ).map_quantile_volume_Ioo
    rw [hmap, hcdf_0]
  · simpa only [hq_s, hq_0] using ae_tendsto_quantile_of_tendsto_probabilityMeasure hweak

/-- **Skorokhod's representation theorem for cumulative distribution functions on `ℝ`.** If
`F_n : ℕ → ℝ → ℝ` and `F : ℝ → ℝ` satisfy `IsCdf` and `F_n n x → F x` at every continuity point
`x` of `F`, then there exist a probability space `(Ω, mΩ, P)` and measurable random variables
`Y : ℕ → Ω → ℝ` and `Y₀ : Ω → ℝ` with cumulative distribution functions `F_n n` and `F` such that
`Y n ω → Y₀ ω` almost surely. -/
theorem IsCdf.exists_ae_tendsto_of_forall_continuousAt_tendsto
    {F_n : ℕ → ℝ → ℝ} {F : ℝ → ℝ} (hFn : ∀ n, IsCdf (F_n n)) (hF : IsCdf F)
    (hlim : ∀ x, ContinuousAt F x → Tendsto (fun n ↦ F_n n x) atTop (𝓝 (F x))) :
    ∃ (Ω : Type) (_ : MeasurableSpace Ω) (P : Measure Ω) (_ : IsProbabilityMeasure P)
      (Y : ℕ → Ω → ℝ) (Y₀ : Ω → ℝ),
      (∀ n, Measurable (Y n)) ∧ Measurable Y₀ ∧
      (∀ n, (cdf (P.map (Y n)) : ℝ → ℝ) = F_n n) ∧
      (cdf (P.map Y₀) : ℝ → ℝ) = F ∧
      ∀ᵐ ω ∂P, Tendsto (fun n ↦ Y n ω) atTop (𝓝 (Y₀ ω)) := by
  obtain ⟨hmeas_n, hmeas_0, hcdf_n, hcdf_0, hae⟩ :=
    IsCdf.ae_tendsto_genInvCdf_of_forall_continuousAt_tendsto hFn hF hlim
  have hP : IsProbabilityMeasure (volume.restrict (Ioo (0 : ℝ) 1)) := ⟨by simp⟩
  exact ⟨ℝ, inferInstance, volume.restrict (Ioo (0 : ℝ) 1), hP,
    fun n ↦ genInvCdf (F_n n), genInvCdf F, hmeas_n, hmeas_0, hcdf_n, hcdf_0, hae⟩

end ProbabilityTheory

/-! ### Null-frontier measurable partition trees on separable metric spaces -/

namespace MeasureTheory.Measure

private def buildCell {E : Type*} (basePart : ℕ → ℕ → Set E) : ∀ k : ℕ, (Fin k → ℕ) → Set E
  | 0, _ => univ
  | k + 1, α => buildCell basePart k (Fin.init α) ∩ basePart k (α (Fin.last k))

/-- On any separable metric space equipped with an s-finite Borel-compatible measure `μ`, there
exists a nested sequence of countable measurable partitions `cell k : (Fin k → ℕ) → Set E` such
that `cell 0 _ = univ`, the children `cell (k + 1) (Fin.snoc β j)` partition `cell k β`, every cell
has `μ`-null frontier, and for `k ≥ 1` every `closure (cell k α)` has diameter at most
`(1 / 2) ^ k`. -/
theorem exists_null_frontier_partition_tree
    {E : Type*} [MetricSpace E] [TopologicalSpace.SeparableSpace E]
    [MeasurableSpace E] [OpensMeasurableSpace E] (μ : Measure E) [SFinite μ] :
    ∃ cell : ∀ k : ℕ, (Fin k → ℕ) → Set E,
      (∀ α, cell 0 α = univ) ∧
      (∀ k (β : Fin k → ℕ), Pairwise (Disjoint on fun j : ℕ ↦ cell (k + 1) (Fin.snoc β j))) ∧
      (∀ k (β : Fin k → ℕ), (⋃ j : ℕ, cell (k + 1) (Fin.snoc β j)) = cell k β) ∧
      (∀ k α, MeasurableSet (cell k α)) ∧
      (∀ k, Pairwise (Disjoint on cell k)) ∧
      (∀ k, (⋃ α : Fin k → ℕ, cell k α) = univ) ∧
      (∀ k α, μ (frontier (cell k α)) = 0) ∧
      ∀ k ≥ 1, ∀ (α : Fin k → ℕ), ∀ x ∈ closure (cell k α), ∀ y ∈ closure (cell k α),
        dist x y ≤ (1 / 2 : ℝ) ^ k := by
  rcases isEmpty_or_nonempty E with hE | hE
  · exact ⟨fun _ _ ↦ ∅, fun _ ↦ (univ_eq_empty_iff.2 hE).symm, fun _ _ _ _ _ ↦ disjoint_empty _,
      fun _ _ ↦ iUnion_const _, fun _ _ ↦ .empty, fun _ _ _ _ ↦ disjoint_empty _,
      fun _ ↦ (iUnion_const _).trans (univ_eq_empty_iff.2 hE).symm, fun _ _ ↦ by simp,
      fun _ _ _ x _ ↦ False.elim (hE.false x)⟩
  obtain ⟨u, hu⟩ := TopologicalSpace.exists_dense_seq E
  have hpow_lt (k : ℕ) : (1 / 2 : ℝ) ^ (k + 3) < (1 / 2 : ℝ) ^ (k + 2) := by
    have hpos : (0 : ℝ) < (1 / 2 : ℝ) ^ (k + 2) := by positivity
    rw [pow_succ]; linarith
  choose ρ hρ_mem hρ_null using fun k : ℕ ↦
    μ.exists_forall_null_frontier_thickening (fun m : ℕ ↦ ({u m} : Set E)) (hpow_lt k)
  simp only [Metric.thickening_singleton] at hρ_null
  let basePart (k : ℕ) : ℕ → Set E := disjointed (fun m ↦ Metric.ball (u m) (ρ k))
  have hbase_meas (k m : ℕ) : MeasurableSet (basePart k m) :=
    disjointedRec (p := MeasurableSet) (fun _ _ ht ↦ ht.diff measurableSet_ball) measurableSet_ball
  have hbase_disj (k : ℕ) : Pairwise (Disjoint on basePart k) := disjoint_disjointed _
  have hbase_union (k : ℕ) : (⋃ m : ℕ, basePart k m) = univ := by
    rw [iUnion_disjointed, eq_univ_iff_forall]; intro x
    obtain ⟨m, hm⟩ := (Metric.denseRange_iff.1 hu) x (ρ k) (lt_trans (by positivity) (hρ_mem k).1)
    exact mem_iUnion.2 ⟨m, Metric.mem_ball.2 hm⟩
  have hbase_front (k m : ℕ) : μ (frontier (basePart k m)) = 0 := by
    refine disjointedRec (p := fun t ↦ μ (frontier t) = 0) (fun t j ht ↦ ?_) (hρ_null k m)
    rw [Set.sdiff_eq]; exact null_frontier_inter ht (by rw [frontier_compl]; exact hρ_null k j)
  have hbase_diam (k m : ℕ) {x y : E}
      (hx : x ∈ closure (basePart k m)) (hy : y ∈ closure (basePart k m)) :
      dist x y ≤ (1 / 2 : ℝ) ^ (k + 1) := by
    have hsub : closure (basePart k m) ⊆ Metric.closedBall (u m) (ρ k) :=
      Metric.isClosed_closedBall.closure_subset_iff.2
        ((disjointed_subset _ m).trans Metric.ball_subset_closedBall)
    have hxu : dist x (u m) ≤ ρ k := Metric.mem_closedBall.1 (hsub hx)
    have hyu : dist y (u m) ≤ ρ k := Metric.mem_closedBall.1 (hsub hy)
    have htri : dist x y ≤ dist x (u m) + dist y (u m) := by
      simpa [dist_comm] using dist_triangle x (u m) y
    have htwo : 2 * (1 / 2 : ℝ) ^ (k + 2) = (1 / 2 : ℝ) ^ (k + 1) := by ring
    linarith [(hρ_mem k).2]
  let cell := buildCell basePart
  have hcell_snoc (k : ℕ) (β : Fin k → ℕ) (j : ℕ) :
      cell (k + 1) (Fin.snoc β j) = cell k β ∩ basePart k j := by
    simp only [cell, buildCell, Fin.init_snoc, Fin.snoc_last]
  refine ⟨cell, fun _ ↦ rfl, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · intro k β i j hij
    rw [onFun, hcell_snoc, hcell_snoc]
    exact (hbase_disj k hij).mono inter_subset_right inter_subset_right
  · intro k β; simp_rw [hcell_snoc, ← inter_iUnion, hbase_union, inter_univ]
  · intro k; induction k with
    | zero => exact fun _ ↦ .univ
    | succ k ih => exact fun α ↦ (ih (Fin.init α)).inter (hbase_meas k _)
  · intro k; induction k with
    | zero => exact fun α₁ α₂ hne ↦ (hne (Subsingleton.elim α₁ α₂)).elim
    | succ k ih =>
      intro α₁ α₂ hne
      by_cases hinit : Fin.init α₁ = Fin.init α₂
      · have hlast : α₁ (Fin.last k) ≠ α₂ (Fin.last k) := fun h ↦
          hne (by rw [← Fin.snoc_init_self α₁, ← Fin.snoc_init_self α₂, hinit, h])
        exact (hbase_disj k hlast).mono inter_subset_right inter_subset_right
      · exact (ih hinit).mono inter_subset_left inter_subset_left
  · intro k; induction k with
    | zero => exact iUnion_const univ
    | succ k ih =>
      rw [eq_univ_iff_forall]; intro x
      obtain ⟨β, hβ⟩ := mem_iUnion.1 (ih.symm ▸ mem_univ x)
      obtain ⟨j, hj⟩ := mem_iUnion.1 ((hbase_union k).symm ▸ mem_univ x)
      exact mem_iUnion.2 ⟨Fin.snoc β j, by rw [hcell_snoc]; exact ⟨hβ, hj⟩⟩
  · intro k; induction k with
    | zero => exact fun _ ↦ by simp [cell, buildCell]
    | succ k ih => exact fun α ↦ null_frontier_inter (ih (Fin.init α)) (hbase_front k _)
  · intro k hk α x hx y hy
    obtain ⟨m, rfl⟩ := Nat.exists_eq_add_of_le' hk
    have hsub : closure (cell (m + 1) α) ⊆ closure (basePart m (α (Fin.last m))) :=
      closure_mono inter_subset_right
    exact hbase_diam m (α (Fin.last m)) (hsub hx) (hsub hy)

end MeasureTheory.Measure

/-! ### Universal randomized-radius Polish-space Skorokhod construction -/

section UniversalSkorokhodConstruction

private lemma iUnion_Ico_eq_of_monotone_tendsto {S : ℕ → ℝ} {R : ℝ}
    (hmono : Monotone S) (htend : Tendsto S atTop (𝓝 R)) :
    (⋃ j : ℕ, Ico (S j) (S (j + 1))) = Ico (S 0) R := by
  refine Subset.antisymm (iUnion_subset fun j t ht ↦ ?_) fun t ht ↦ ?_
  · exact ⟨(hmono (Nat.zero_le j)).trans ht.1,
      ht.2.trans_le (ge_of_tendsto htend (eventually_atTop.2 ⟨j + 1, fun _ hm ↦ hmono hm⟩))⟩
  · classical
    have hex : ∃ n : ℕ, t < S n := (htend.eventually (lt_mem_nhds ht.2)).exists
    set m := Nat.find hex
    have hm_spec : t < S m := Nat.find_spec hex
    have hm_pos : 0 < m := Nat.pos_of_ne_zero fun hm0 ↦ (hm0 ▸ hm_spec).not_ge ht.1
    refine mem_iUnion.2 ⟨m - 1, ?_, ?_⟩
    · exact not_lt.1 (Nat.find_min hex (Nat.sub_lt hm_pos zero_lt_one))
    · rwa [Nat.sub_add_cancel hm_pos]

private lemma pairwise_disjoint_Ico_of_monotone {S : ℕ → ℝ} (hmono : Monotone S) :
    Pairwise (Disjoint on fun j : ℕ ↦ Ico (S j) (S (j + 1))) := by
  intro i j hij
  rw [onFun, Set.disjoint_left]
  rcases lt_or_gt_of_ne hij with hlt | hgt
  · intro t hti htj
    exact (hti.2.trans_le (hmono (Nat.succ_le_of_lt hlt))).not_ge htj.1
  · intro t hti htj
    exact (htj.2.trans_le (hmono (Nat.succ_le_of_lt hgt))).not_ge hti.1

private lemma tendsto_sum_range_measureReal_iUnion {E : Type*} [MeasurableSpace E]
    (ν : Measure E) [IsFiniteMeasure ν] {s : ℕ → Set E}
    (hs_meas : ∀ j, MeasurableSet (s j)) (hs_disj : Pairwise (Disjoint on s)) :
    Tendsto (fun n ↦ ∑ j ∈ Finset.range n, ν.real (s j)) atTop (𝓝 (ν.real (⋃ j, s j))) := by
  have hsum : HasSum (fun j ↦ ν (s j)) (ν (⋃ j, s j)) := by
    rw [measure_iUnion hs_disj hs_meas]
    exact CompleteLattice.summable.hasSum
  have hreal := (ENNReal.tendsto_toReal (measure_ne_top ν _)).comp hsum.tendsto_sum_nat
  refine hreal.congr fun n ↦ ?_
  simp only [Function.comp_apply, measureReal_def]
  exact ENNReal.toReal_sum fun j _ ↦ measure_ne_top ν (s j)

private noncomputable def dyadicRad (u : ℝ) (k : ℕ) : ℝ :=
  (1 / 2 : ℝ) ^ (k + 3) * (1 + u)

private lemma pow_lt_dyadicRad {u : ℝ} (hu : u ∈ Ioo (0 : ℝ) 1) (k : ℕ) :
    (1 / 2 : ℝ) ^ (k + 3) < dyadicRad u k := by
  have hpos : (0 : ℝ) < (1 / 2 : ℝ) ^ (k + 3) := by positivity
  unfold dyadicRad; nlinarith [hu.1]

private lemma dyadicRad_lt_pow {u : ℝ} (hu : u ∈ Ioo (0 : ℝ) 1) (k : ℕ) :
    dyadicRad u k < (1 / 2 : ℝ) ^ (k + 2) := by
  have hpos : (0 : ℝ) < (1 / 2 : ℝ) ^ (k + 3) := by positivity
  calc dyadicRad u k < (1 / 2 : ℝ) ^ (k + 3) * 2 :=
        mul_lt_mul_of_pos_left (by linarith [hu.2]) hpos
    _ = (1 / 2 : ℝ) ^ (k + 2) := by rw [pow_succ]; ring

private noncomputable def radBall {X : Type*} [MetricSpace X] [TopologicalSpace.SeparableSpace X]
    (hX : Nonempty X) (u : ℝ) (k j : ℕ) : Set X :=
  Metric.ball (@TopologicalSpace.denseSeq X _ _ hX j) (dyadicRad u k)

private noncomputable def radBase {X : Type*} [MetricSpace X] [TopologicalSpace.SeparableSpace X]
    (hX : Nonempty X) (u : ℝ) (k j : ℕ) : Set X :=
  disjointed (radBall hX u k) j

private noncomputable def radCell {X : Type*} [MetricSpace X] [TopologicalSpace.SeparableSpace X]
    (hX : Nonempty X) (u : ℝ) : ∀ k : ℕ, (Fin k → ℕ) → Set X
  | 0, _ => univ
  | k + 1, α => radCell hX u k (Fin.init α) ∩ radBase hX u k (α (Fin.last k))

private noncomputable def radCenter {X : Type*} [MetricSpace X] [TopologicalSpace.SeparableSpace X]
    (hX : Nonempty X) (m : ℕ) (α : Fin (m + 1) → ℕ) : X :=
  @TopologicalSpace.denseSeq X _ _ hX (α (Fin.last m))

private noncomputable def defaultPt {X : Type*} [MeasurableSpace X]
    (ν : ProbabilityMeasure X) : X := by
  classical
  exact if h : ∃ x : X, (ν : Measure X) {x} ≠ 0 then h.choose else ν.nonempty.some

section RadGeometry

variable {X : Type*} [MetricSpace X] [TopologicalSpace.SeparableSpace X]

private lemma radCell_snoc (hX : Nonempty X) (u : ℝ) (k : ℕ) (β : Fin k → ℕ) (j : ℕ) :
    radCell hX u (k + 1) (Fin.snoc β j) = radCell hX u k β ∩ radBase hX u k j := by
  simp only [radCell, Fin.init_snoc, Fin.snoc_last]

private lemma iUnion_radBase (hX : Nonempty X) {u : ℝ} (hu : u ∈ Ioo (0 : ℝ) 1) (k : ℕ) :
    (⋃ j : ℕ, radBase hX u k j) = univ := by
  rw [show radBase hX u k = disjointed (radBall hX u k) from rfl, iUnion_disjointed,
    eq_univ_iff_forall]
  intro x
  obtain ⟨j, hj⟩ := (Metric.denseRange_iff.1 (@TopologicalSpace.denseRange_denseSeq X _ _ hX)) x _
    (by positivity : (0 : ℝ) < (1 / 2 : ℝ) ^ (k + 3))
  exact mem_iUnion.2 ⟨j, Metric.mem_ball.2 (hj.trans (pow_lt_dyadicRad hu k))⟩

private lemma child_disjoint_radCell (hX : Nonempty X) (u : ℝ) (k : ℕ) (β : Fin k → ℕ) :
    Pairwise (Disjoint on fun j : ℕ ↦ radCell hX u (k + 1) (Fin.snoc β j)) := by
  intro i j hij
  rw [onFun, radCell_snoc, radCell_snoc]
  exact (disjoint_disjointed (radBall hX u k) hij).mono inter_subset_right inter_subset_right

private lemma child_iUnion_radCell (hX : Nonempty X) {u : ℝ} (hu : u ∈ Ioo (0 : ℝ) 1)
    (k : ℕ) (β : Fin k → ℕ) :
    (⋃ j : ℕ, radCell hX u (k + 1) (Fin.snoc β j)) = radCell hX u k β := by
  simp_rw [radCell_snoc, ← inter_iUnion, iUnion_radBase hX hu k, inter_univ]

private lemma pairwise_disjoint_radCell (hX : Nonempty X) (u : ℝ) :
    ∀ k : ℕ, Pairwise (Disjoint on radCell hX u k)
  | 0 => fun α₁ α₂ hne ↦ (hne (Subsingleton.elim α₁ α₂)).elim
  | k + 1 => fun α₁ α₂ hne ↦ by
    by_cases hinit : Fin.init α₁ = Fin.init α₂
    · have hlast : α₁ (Fin.last k) ≠ α₂ (Fin.last k) := fun h ↦
        hne (by rw [← Fin.snoc_init_self α₁, ← Fin.snoc_init_self α₂, hinit, h])
      exact (disjoint_disjointed (radBall hX u k) hlast).mono inter_subset_right inter_subset_right
    · exact (pairwise_disjoint_radCell hX u k hinit).mono inter_subset_left inter_subset_left

private lemma iUnion_radCell (hX : Nonempty X) {u : ℝ} (hu : u ∈ Ioo (0 : ℝ) 1) :
    ∀ k : ℕ, (⋃ α : Fin k → ℕ, radCell hX u k α) = univ
  | 0 => iUnion_const univ
  | k + 1 => by
    rw [eq_univ_iff_forall]; intro x
    obtain ⟨β, hβ⟩ := mem_iUnion.1 ((iUnion_radCell hX hu k).symm ▸ mem_univ x)
    obtain ⟨j, hj⟩ := mem_iUnion.1 ((iUnion_radBase hX hu k).symm ▸ mem_univ x)
    exact mem_iUnion.2 ⟨Fin.snoc β j, by rw [radCell_snoc]; exact ⟨hβ, hj⟩⟩

private lemma dist_radCenter_lt (hX : Nonempty X) {u : ℝ} (hu : u ∈ Ioo (0 : ℝ) 1)
    {m : ℕ} {α : Fin (m + 1) → ℕ} {x : X} (hx : x ∈ radCell hX u (m + 1) α) :
    dist (radCenter hX m α) x < (1 / 2 : ℝ) ^ (m + 2) := by
  have hball : x ∈ radBall hX u m (α (Fin.last m)) :=
    disjointed_subset (radBall hX u m) (α (Fin.last m)) hx.2
  rw [radBall, Metric.mem_ball, dist_comm] at hball
  exact hball.trans (dyadicRad_lt_pow hu m)

private lemma dist_le_of_mem_closure_radCell (hX : Nonempty X) {u : ℝ} (hu : u ∈ Ioo (0 : ℝ) 1)
    {k : ℕ} (hk : 1 ≤ k) (α : Fin k → ℕ) {x y : X}
    (hx : x ∈ closure (radCell hX u k α)) (hy : y ∈ closure (radCell hX u k α)) :
    dist x y ≤ (1 / 2 : ℝ) ^ k := by
  obtain ⟨m, rfl⟩ := Nat.exists_eq_add_of_le' hk
  have hsub : closure (radCell hX u (m + 1) α) ⊆
      Metric.closedBall (radCenter hX m α) (dyadicRad u m) :=
    Metric.isClosed_closedBall.closure_subset_iff.2
      (inter_subset_right.trans ((disjointed_subset _ _).trans Metric.ball_subset_closedBall))
  have h1 : dist x (radCenter hX m α) ≤ dyadicRad u m := Metric.mem_closedBall.1 (hsub hx)
  have h2 : dist y (radCenter hX m α) ≤ dyadicRad u m := Metric.mem_closedBall.1 (hsub hy)
  have hhi : dyadicRad u m < (1 / 2 : ℝ) ^ (m + 2) := dyadicRad_lt_pow hu m
  have htri : dist x y ≤ dist x (radCenter hX m α) + dist y (radCenter hX m α) := by
    simpa [dist_comm] using dist_triangle x (radCenter hX m α) y
  have htwo : 2 * (1 / 2 : ℝ) ^ (m + 2) = (1 / 2 : ℝ) ^ (m + 1) := by ring
  linarith

private noncomputable def radSpaceApprox (hX : Nonempty X) (u : ℝ) (m : ℕ) (x : X) : X := by
  classical
  exact if h : ∃ α : Fin (m + 1) → ℕ, x ∈ radCell hX u (m + 1) α then
    radCenter hX m h.choose
  else hX.some

private lemma radSpaceApprox_of_mem (hX : Nonempty X) (u : ℝ) {m : ℕ} {α : Fin (m + 1) → ℕ}
    {x : X} (hx : x ∈ radCell hX u (m + 1) α) :
    radSpaceApprox hX u m x = radCenter hX m α := by
  have hex : ∃ α' : Fin (m + 1) → ℕ, x ∈ radCell hX u (m + 1) α' := ⟨α, hx⟩
  unfold radSpaceApprox; simp only [hex, ↓reduceDIte]
  have heq : hex.choose = α := by
    by_contra hne
    exact Set.disjoint_left.1 (pairwise_disjoint_radCell hX u (m + 1) hne) hex.choose_spec hx
  rw [heq]

private lemma tendsto_radSpaceApprox (hX : Nonempty X) {u : ℝ} (hu : u ∈ Ioo (0 : ℝ) 1) (x : X) :
    Tendsto (fun m ↦ radSpaceApprox hX u m x) atTop (𝓝 x) := by
  rw [Metric.tendsto_nhds]; intro ε hε
  obtain ⟨M, hM⟩ := exists_pow_lt_of_lt_one hε (by norm_num : (1 / 2 : ℝ) < 1)
  filter_upwards [eventually_ge_atTop M] with m hm
  obtain ⟨α, hα⟩ := mem_iUnion.1 ((iUnion_radCell hX hu (m + 1)).symm ▸ mem_univ x)
  rw [radSpaceApprox_of_mem hX u hα]
  have hpow : (1 / 2 : ℝ) ^ (m + 2) ≤ (1 / 2 : ℝ) ^ M :=
    pow_le_pow_of_le_one (by positivity) (by norm_num) (by omega)
  exact (dist_radCenter_lt hX hu hα).trans (hpow.trans_lt hM)

end RadGeometry

section RadMeasure

variable {X : Type*} [MetricSpace X] [TopologicalSpace.SeparableSpace X] [MeasurableSpace X]

private noncomputable def goodRadiusSet (μ : ProbabilityMeasure X) : Set ℝ :=
  Ioo (0 : ℝ) 1 ∩ ⋂ (k : ℕ) (j : ℕ),
    {u : ℝ | (μ : Measure X)
      {x : X | dist x (@TopologicalSpace.denseSeq X _ _ μ.nonempty j) = dyadicRad u k} = 0}

private lemma null_frontier_radCell {μ : ProbabilityMeasure X} {u : ℝ} (hu : u ∈ goodRadiusSet μ) :
    ∀ (k : ℕ) (α : Fin k → ℕ), (μ : Measure X) (frontier (radCell μ.nonempty u k α)) = 0 := by
  have hball (k j : ℕ) : (μ : Measure X) (frontier (radBall μ.nonempty u k j)) = 0 := by
    refine le_antisymm ((measure_mono fun x hx ↦ ?_).trans
      (le_of_eq (mem_iInter.1 (mem_iInter.1 hu.2 k) j))) bot_le
    have hcl : dist x (@TopologicalSpace.denseSeq X _ _ μ.nonempty j) ≤ dyadicRad u k :=
      Metric.mem_closedBall.1 (Metric.closure_ball_subset_closedBall hx.1)
    have hnot : ¬ dist x (@TopologicalSpace.denseSeq X _ _ μ.nonempty j) < dyadicRad u k := by
      have h := hx.2; rwa [radBall, Metric.isOpen_ball.interior_eq, Metric.mem_ball] at h
    exact le_antisymm hcl (not_lt.1 hnot)
  have hbase (k j : ℕ) : (μ : Measure X) (frontier (radBase μ.nonempty u k j)) = 0 := by
    refine disjointedRec (p := fun t ↦ (μ : Measure X) (frontier t) = 0) (fun t i ht ↦ ?_)
      (hball k j)
    rw [Set.sdiff_eq]
    exact null_frontier_inter ht (by rw [frontier_compl]; exact hball k i)
  intro k
  induction k with
  | zero => exact fun _ ↦ by simp [radCell]
  | succ k ih => exact fun α ↦ null_frontier_inter (ih (Fin.init α)) (hbase k _)

private noncomputable def radLeftEnd (ν : ProbabilityMeasure X) (u : ℝ) :
    ∀ k : ℕ, (Fin k → ℕ) → ℝ
  | 0, _ => 0
  | k + 1, α =>
    radLeftEnd ν u k (Fin.init α) +
      ∑ j ∈ Finset.range (α (Fin.last k)),
        (ν : Measure X).real (radCell ν.nonempty u (k + 1) (Fin.snoc (Fin.init α) j))

private noncomputable def radRightEnd (ν : ProbabilityMeasure X) (u : ℝ) (k : ℕ)
    (α : Fin k → ℕ) : ℝ :=
  radLeftEnd ν u k α + (ν : Measure X).real (radCell ν.nonempty u k α)

private noncomputable def radSubInt (ν : ProbabilityMeasure X) (u : ℝ) (k : ℕ)
    (α : Fin k → ℕ) : Set ℝ :=
  Ico (radLeftEnd ν u k α) (radRightEnd ν u k α)

private lemma radLeftEnd_snoc (ν : ProbabilityMeasure X) (u : ℝ) (k : ℕ) (β : Fin k → ℕ) (n : ℕ) :
    radLeftEnd ν u (k + 1) (Fin.snoc β n) =
      radLeftEnd ν u k β +
        ∑ j ∈ Finset.range n,
          (ν : Measure X).real (radCell ν.nonempty u (k + 1) (Fin.snoc β j)) := by
  simp only [radLeftEnd, Fin.init_snoc, Fin.snoc_last]

private lemma radRightEnd_snoc_eq_leftEnd_succ (ν : ProbabilityMeasure X) (u : ℝ) (k : ℕ)
    (β : Fin k → ℕ) (n : ℕ) :
    radRightEnd ν u (k + 1) (Fin.snoc β n) = radLeftEnd ν u (k + 1) (Fin.snoc β (n + 1)) := by
  rw [radRightEnd, radLeftEnd_snoc, radLeftEnd_snoc, Finset.sum_range_succ, add_assoc]

private lemma monotone_radLeftEnd_snoc (ν : ProbabilityMeasure X) (u : ℝ) (k : ℕ) (β : Fin k → ℕ) :
    Monotone (fun n : ℕ ↦ radLeftEnd ν u (k + 1) (Fin.snoc β n)) :=
  monotone_nat_of_le_succ fun n ↦ by
    rw [← radRightEnd_snoc_eq_leftEnd_succ, radRightEnd]
    exact le_add_of_nonneg_right measureReal_nonneg

private lemma nonempty_radCell_of_mem_radSubInt {ν : ProbabilityMeasure X} {u v : ℝ}
    {k : ℕ} {α : Fin k → ℕ} (hv : v ∈ radSubInt ν u k α) :
    (radCell ν.nonempty u k α).Nonempty := by
  have hlt : radLeftEnd ν u k α < radRightEnd ν u k α := hv.1.trans_lt hv.2
  rw [radRightEnd, lt_add_iff_pos_right] at hlt
  exact ne_empty_iff_nonempty.1 fun hemp ↦ by simp [hemp] at hlt

private noncomputable def radApprox (ν : ProbabilityMeasure X) (u : ℝ) (m : ℕ) (v : ℝ) : X := by
  classical
  exact if h : ∃ α : Fin (m + 1) → ℕ, v ∈ radSubInt ν u (m + 1) α then
    radCenter ν.nonempty m h.choose
  else defaultPt ν

private noncomputable def radApproxProd (ν : ProbabilityMeasure X) (m : ℕ) (p : ℝ × ℝ) : X :=
  if p.1 ∈ Ioo (0 : ℝ) 1 ∧ p.2 ∈ Ico (0 : ℝ) 1 then radApprox ν p.1 m p.2 else defaultPt ν

private noncomputable def radLimitProd (ν : ProbabilityMeasure X) (p : ℝ × ℝ) : X :=
  have : Nonempty X := ν.nonempty
  if p.1 ∈ Ioo (0 : ℝ) 1 ∧ p.2 ∈ Ico (0 : ℝ) 1 then
    limUnder atTop (fun m ↦ radApprox ν p.1 m p.2)
  else defaultPt ν

end RadMeasure

section RadBorel

variable {X : Type*} [MetricSpace X] [TopologicalSpace.SeparableSpace X]
variable [MeasurableSpace X] [BorelSpace X]

private lemma measurableSet_radCell (hX : Nonempty X) (u : ℝ) :
    ∀ (k : ℕ) (α : Fin k → ℕ), MeasurableSet (radCell hX u k α)
  | 0, _ => .univ
  | k + 1, α => (measurableSet_radCell hX u k (Fin.init α)).inter
      (MeasurableSet.disjointed (fun _ ↦ Metric.isOpen_ball.measurableSet) _)

private lemma measurable_measureReal_radCell (ν : ProbabilityMeasure X) :
    ∀ (k : ℕ) (α : Fin k → ℕ),
      Measurable fun u : ℝ ↦ (ν : Measure X).real (radCell ν.nonempty u k α) := by
  have hball (k j : ℕ) : MeasurableSet {p : ℝ × X | p.2 ∈ radBall ν.nonempty p.1 k j} :=
    (isOpen_lt (continuous_snd.dist continuous_const)
      (continuous_const.mul (continuous_const.add continuous_fst))).measurableSet
  have hbase (k j : ℕ) : MeasurableSet {p : ℝ × X | p.2 ∈ radBase ν.nonempty p.1 k j} := by
    have heq : {p : ℝ × X | p.2 ∈ radBase ν.nonempty p.1 k j} =
        disjointed (fun m ↦ {p : ℝ × X | p.2 ∈ radBall ν.nonempty p.1 k m}) j := by
      ext ⟨u, x⟩; simp [radBase, disjointed_eq_inter_compl]
    rw [heq]; exact MeasurableSet.disjointed (hball k) j
  have hcell : ∀ (k : ℕ) (α : Fin k → ℕ),
      MeasurableSet {p : ℝ × X | p.2 ∈ radCell ν.nonempty p.1 k α} := by
    intro k
    induction k with
    | zero => exact fun _ ↦ .univ
    | succ k ih => exact fun α ↦ (ih (Fin.init α)).inter (hbase k (α (Fin.last k)))
  intro k α
  exact ENNReal.measurable_toReal.comp
    (measurable_measure_prodMk_left (ν := (ν : Measure X)) (hcell k α))

private lemma measurableSet_goodRadiusSet (μ : ProbabilityMeasure X) :
    MeasurableSet (goodRadiusSet μ) := by
  refine measurableSet_Ioo.inter (MeasurableSet.iInter fun k ↦ MeasurableSet.iInter fun j ↦ ?_)
  let c : X := @TopologicalSpace.denseSeq X _ _ μ.nonempty j
  have hcl : Measurable fun u : ℝ ↦ (μ : Measure X) (Metric.closedBall c (dyadicRad u k)) :=
    measurable_measure_prodMk_left (ν := (μ : Measure X))
      (isClosed_le (continuous_snd.dist continuous_const)
        (continuous_const.mul (continuous_const.add continuous_fst))).measurableSet
  have hop : Measurable fun u : ℝ ↦ (μ : Measure X) (Metric.ball c (dyadicRad u k)) :=
    measurable_measure_prodMk_left (ν := (μ : Measure X))
      (isOpen_lt (continuous_snd.dist continuous_const)
        (continuous_const.mul (continuous_const.add continuous_fst))).measurableSet
  have heq : {u : ℝ | (μ : Measure X) {x : X | dist x c = dyadicRad u k} = 0} =
      {u : ℝ | (μ : Measure X) (Metric.closedBall c (dyadicRad u k)) =
        (μ : Measure X) (Metric.ball c (dyadicRad u k))} := by
    ext u
    have hsphere : {x : X | dist x c = dyadicRad u k} =
        Metric.closedBall c (dyadicRad u k) \ Metric.ball c (dyadicRad u k) := by ext x; simp
    rw [mem_ofPred_eq, mem_ofPred_eq, hsphere,
      measure_sdiff Metric.ball_subset_closedBall Metric.isOpen_ball.nullMeasurableSet
        (measure_ne_top _ _), tsub_eq_zero_iff_le]
    exact ⟨fun h ↦ le_antisymm h (measure_mono Metric.ball_subset_closedBall), fun h ↦ h.le⟩
  rw [heq]; exact measurableSet_eq_fun hcl hop

private lemma ae_mem_goodRadiusSet (μ : ProbabilityMeasure X) :
    ∀ᵐ u ∂volume.restrict (Ioo (0 : ℝ) 1), u ∈ goodRadiusSet μ := by
  have hkj (k j : ℕ) : ∀ᵐ u ∂volume.restrict (Ioo (0 : ℝ) 1),
      (μ : Measure X)
        {x : X | dist x (@TopologicalSpace.denseSeq X _ _ μ.nonempty j) = dyadicRad u k} = 0 := by
    let S : Ioo (0 : ℝ) 1 → Set X := fun u ↦
      {x : X | dist x (@TopologicalSpace.denseSeq X _ _ μ.nonempty j) = dyadicRad u.val k}
    have hS_meas (u : Ioo (0 : ℝ) 1) : MeasurableSet (S u) :=
      (isClosed_eq (continuous_id.dist continuous_const) continuous_const).measurableSet
    have hS_disj : Pairwise (Disjoint on S) := by
      intro u v huv; rw [onFun, Set.disjoint_left]; intro x hxu hxv
      have hrad : dyadicRad u.val k = dyadicRad v.val k := hxu.symm.trans hxv
      unfold dyadicRad at hrad
      exact huv (Subtype.ext (by have := mul_left_cancel₀ (by positivity) hrad; linarith))
    have hcnt : {u : Ioo (0 : ℝ) 1 | (μ : Measure X) (S u) ≠ 0}.Countable := by
      simpa [pos_iff_ne_zero] using Measure.countable_meas_pos_of_disjoint_iUnion hS_meas hS_disj
    rw [ae_restrict_iff' measurableSet_Ioo]
    filter_upwards [compl_mem_ae_iff.2 ((hcnt.image Subtype.val).measure_zero volume)]
      with u hu huIoo
    exact by_contra fun hne ↦ hu ⟨⟨u, huIoo⟩, hne, rfl⟩
  have hall : ∀ᵐ u ∂volume.restrict (Ioo (0 : ℝ) 1), ∀ (k j : ℕ),
      (μ : Measure X)
        {x : X | dist x (@TopologicalSpace.denseSeq X _ _ μ.nonempty j) = dyadicRad u k} = 0 := by
    rw [ae_all_iff]; intro k; rw [ae_all_iff]; exact hkj k
  filter_upwards [ae_restrict_mem measurableSet_Ioo, hall] with u huIoo hu_null
  exact ⟨huIoo, mem_iInter.2 fun k ↦ mem_iInter.2 fun j ↦ hu_null k j⟩

private lemma iUnion_child_radSubInt (ν : ProbabilityMeasure X) {u : ℝ} (hu : u ∈ Ioo (0 : ℝ) 1)
    (k : ℕ) (β : Fin k → ℕ) :
    (⋃ j : ℕ, radSubInt ν u (k + 1) (Fin.snoc β j)) = radSubInt ν u k β := by
  have htend : Tendsto (fun n : ℕ ↦ radLeftEnd ν u (k + 1) (Fin.snoc β n)) atTop
      (𝓝 (radRightEnd ν u k β)) := by
    simp_rw [radLeftEnd_snoc, radRightEnd, ← child_iUnion_radCell ν.nonempty hu k β]
    exact tendsto_const_nhds.add (tendsto_sum_range_measureReal_iUnion (ν : Measure X)
      (fun j ↦ measurableSet_radCell ν.nonempty u (k + 1) (Fin.snoc β j))
      (child_disjoint_radCell ν.nonempty u k β))
  have h0 : radLeftEnd ν u (k + 1) (Fin.snoc β 0) = radLeftEnd ν u k β := by
    rw [radLeftEnd_snoc, Finset.range_zero, Finset.sum_empty, add_zero]
  simp_rw [radSubInt, radRightEnd_snoc_eq_leftEnd_succ]
  rw [iUnion_Ico_eq_of_monotone_tendsto (monotone_radLeftEnd_snoc ν u k β) htend, h0]

private lemma radSubInt_subset_init (ν : ProbabilityMeasure X) {u : ℝ} (hu : u ∈ Ioo (0 : ℝ) 1)
    (k : ℕ) (α : Fin (k + 1) → ℕ) :
    radSubInt ν u (k + 1) α ⊆ radSubInt ν u k (Fin.init α) := by
  conv_lhs => rw [← Fin.snoc_init_self α]
  rw [← iUnion_child_radSubInt ν hu k (Fin.init α)]
  exact subset_iUnion (fun j : ℕ ↦ radSubInt ν u (k + 1) (Fin.snoc (Fin.init α) j)) (α (Fin.last k))

private lemma pairwise_disjoint_radSubInt (ν : ProbabilityMeasure X) {u : ℝ}
    (hu : u ∈ Ioo (0 : ℝ) 1) :
    ∀ k : ℕ, Pairwise (Disjoint on radSubInt ν u k)
  | 0 => fun α₁ α₂ hne ↦ (hne (Subsingleton.elim α₁ α₂)).elim
  | k + 1 => fun α₁ α₂ hne ↦ by
    by_cases hinit : Fin.init α₁ = Fin.init α₂
    · have hlast : α₁ (Fin.last k) ≠ α₂ (Fin.last k) := fun h ↦
        hne (by rw [← Fin.snoc_init_self α₁, ← Fin.snoc_init_self α₂, hinit, h])
      rw [onFun, ← Fin.snoc_init_self α₁, ← Fin.snoc_init_self α₂, hinit]
      have hpair := pairwise_disjoint_Ico_of_monotone
        (monotone_radLeftEnd_snoc ν u k (Fin.init α₂))
      simpa only [onFun, radSubInt, radRightEnd_snoc_eq_leftEnd_succ] using hpair hlast
    · exact (pairwise_disjoint_radSubInt ν hu k hinit).mono
        (radSubInt_subset_init ν hu k α₁) (radSubInt_subset_init ν hu k α₂)

private lemma iUnion_radSubInt (ν : ProbabilityMeasure X) {u : ℝ} (hu : u ∈ Ioo (0 : ℝ) 1) :
    ∀ k : ℕ, (⋃ α : Fin k → ℕ, radSubInt ν u k α) = Ico (0 : ℝ) 1
  | 0 => by
    have h0 (α : Fin 0 → ℕ) : radSubInt ν u 0 α = Ico (0 : ℝ) 1 := by
      simp [radSubInt, radLeftEnd, radRightEnd, radCell]
    simp_rw [h0]; exact iUnion_const _
  | k + 1 => by
    refine Subset.antisymm (iUnion_subset fun α ↦ ?_) fun v hv ↦ ?_
    · exact (radSubInt_subset_init ν hu k α).trans
        ((subset_iUnion (radSubInt ν u k) (Fin.init α)).trans (iUnion_radSubInt ν hu k).subset)
    · obtain ⟨β, hβ⟩ := mem_iUnion.1 ((iUnion_radSubInt ν hu k).symm ▸ hv)
      obtain ⟨j, hj⟩ := mem_iUnion.1 ((iUnion_child_radSubInt ν hu k β).symm ▸ hβ)
      exact mem_iUnion.2 ⟨Fin.snoc β j, hj⟩

private lemma radSubInt_subset_Ico (ν : ProbabilityMeasure X) {u : ℝ} (hu : u ∈ Ioo (0 : ℝ) 1)
    (k : ℕ) (α : Fin k → ℕ) : radSubInt ν u k α ⊆ Ico (0 : ℝ) 1 :=
  (subset_iUnion (radSubInt ν u k) α).trans (iUnion_radSubInt ν hu k).subset

private lemma measure_restrict_radSubInt (ν : ProbabilityMeasure X) {u : ℝ}
    (hu : u ∈ Ioo (0 : ℝ) 1) (k : ℕ) (α : Fin k → ℕ) :
    (volume.restrict (Ico (0 : ℝ) 1)) (radSubInt ν u k α) =
      (ν : Measure X) (radCell ν.nonempty u k α) := by
  have hsub := radSubInt_subset_Ico ν hu k α
  rw [radSubInt] at hsub ⊢
  rw [Measure.restrict_apply measurableSet_Ico, inter_eq_left.2 hsub, Real.volume_Ico,
    radRightEnd, add_sub_cancel_left, measureReal_def,
    ENNReal.ofReal_toReal (measure_ne_top (ν : Measure X) _)]

private lemma exists_fin_add_mem_radSubInt (ν : ProbabilityMeasure X) {u : ℝ}
    (hu : u ∈ Ioo (0 : ℝ) 1) {v : ℝ} :
    ∀ (d k : ℕ) (α : Fin k → ℕ), v ∈ radSubInt ν u k α →
      ∃ β : Fin (k + d) → ℕ, v ∈ radSubInt ν u (k + d) β ∧
        radCell ν.nonempty u (k + d) β ⊆ radCell ν.nonempty u k α
  | 0, _, α, hv => ⟨α, hv, Subset.rfl⟩
  | d + 1, k, α, hv => by
    obtain ⟨β, hβ, hsub⟩ := exists_fin_add_mem_radSubInt ν hu d k α hv
    obtain ⟨j, hj⟩ := mem_iUnion.1 ((iUnion_child_radSubInt ν hu (k + d) β).symm ▸ hβ)
    exact ⟨Fin.snoc β j, hj, inter_subset_left.trans (by rwa [Fin.init_snoc])⟩

private lemma measurable_radLeftEnd (ν : ProbabilityMeasure X) :
    ∀ (k : ℕ) (α : Fin k → ℕ), Measurable fun u : ℝ ↦ radLeftEnd ν u k α
  | 0, _ => measurable_const
  | k + 1, α => (measurable_radLeftEnd ν k (Fin.init α)).add
      (Finset.measurable_sum _ fun _ _ ↦ measurable_measureReal_radCell ν (k + 1) _)

private lemma continuousAt_measureReal_radCell (μ : ProbabilityMeasure X) {u : ℝ}
    (hu : u ∈ goodRadiusSet μ) (k : ℕ) (α : Fin k → ℕ) :
    ContinuousAt (fun ν : ProbabilityMeasure X ↦ (ν : Measure X).real (radCell μ.nonempty u k α))
      μ :=
  (ENNReal.tendsto_toReal (measure_ne_top (μ : Measure X) _)).comp
    (ProbabilityMeasure.tendsto_measure_of_null_frontier_of_tendsto'
      (tendsto_id : Tendsto id (𝓝 μ) (𝓝 μ)) (null_frontier_radCell hu k α))

private lemma continuousAt_radLeftEnd (μ : ProbabilityMeasure X) {u : ℝ}
    (hu : u ∈ goodRadiusSet μ) :
    ∀ (k : ℕ) (α : Fin k → ℕ),
      ContinuousAt (fun ν : ProbabilityMeasure X ↦ radLeftEnd ν u k α) μ
  | 0, _ => continuousAt_const
  | k + 1, α => by
    refine (continuousAt_radLeftEnd μ hu k (Fin.init α)).add ?_
    have hsum : ∀ n : ℕ, ContinuousAt (fun ν : ProbabilityMeasure X ↦
        ∑ j ∈ Finset.range n,
          (ν : Measure X).real (radCell ν.nonempty u (k + 1) (Fin.snoc (Fin.init α) j))) μ := by
      intro n
      induction n with
      | zero => simpa only [Finset.range_zero, Finset.sum_empty] using continuousAt_const
      | succ n ih =>
        simp_rw [Finset.sum_range_succ]
        exact ih.add (continuousAt_measureReal_radCell μ hu (k + 1) (Fin.snoc (Fin.init α) n))
    exact hsum (α (Fin.last k))

private lemma radApprox_of_mem (ν : ProbabilityMeasure X) {u v : ℝ} (hu : u ∈ Ioo (0 : ℝ) 1)
    {m : ℕ} {α : Fin (m + 1) → ℕ} (hv : v ∈ radSubInt ν u (m + 1) α) :
    radApprox ν u m v = radCenter ν.nonempty m α := by
  have hex : ∃ α' : Fin (m + 1) → ℕ, v ∈ radSubInt ν u (m + 1) α' := ⟨α, hv⟩
  unfold radApprox; simp only [hex, ↓reduceDIte]
  have heq : hex.choose = α := by
    by_contra hne
    exact Set.disjoint_left.1 (pairwise_disjoint_radSubInt ν hu (m + 1) hne) hex.choose_spec hv
  rw [heq]

private lemma radApprox_of_notMem (ν : ProbabilityMeasure X) {u v : ℝ} (hu : u ∈ Ioo (0 : ℝ) 1)
    (m : ℕ) (hv : v ∉ Ico (0 : ℝ) 1) : radApprox ν u m v = defaultPt ν := by
  have hnot : ¬ ∃ α : Fin (m + 1) → ℕ, v ∈ radSubInt ν u (m + 1) α :=
    fun ⟨α, hα⟩ ↦ hv (radSubInt_subset_Ico ν hu (m + 1) α hα)
  unfold radApprox; simp only [hnot, ↓reduceDIte]

private lemma cauchySeq_radApprox (ν : ProbabilityMeasure X) {u v : ℝ}
    (hu : u ∈ Ioo (0 : ℝ) 1) (hv : v ∈ Ico (0 : ℝ) 1) :
    CauchySeq (fun m ↦ radApprox ν u m v) := by
  refine cauchySeq_of_dist_le_of_summable (fun m ↦ (1 / 2 : ℝ) * (1 / 2 : ℝ) ^ m) (fun m ↦ ?_)
    (summable_geometric_two.mul_left _)
  obtain ⟨α, hα⟩ := mem_iUnion.1 ((iUnion_radSubInt ν hu (m + 2)).symm ▸ hv)
  rw [radApprox_of_mem ν hu (radSubInt_subset_init ν hu (m + 1) α hα), radApprox_of_mem ν hu hα]
  obtain ⟨y, hy⟩ := nonempty_radCell_of_mem_radSubInt hα
  have h1 := dist_radCenter_lt ν.nonempty hu (inter_subset_left hy)
  have h2 := dist_radCenter_lt ν.nonempty hu hy
  have htri : dist (radCenter ν.nonempty m (Fin.init α)) (radCenter ν.nonempty (m + 1) α) ≤
      dist (radCenter ν.nonempty m (Fin.init α)) y + dist (radCenter ν.nonempty (m + 1) α) y := by
    simpa [dist_comm] using dist_triangle (radCenter ν.nonempty m (Fin.init α)) y
      (radCenter ν.nonempty (m + 1) α)
  have hpos : (0 : ℝ) ≤ (1 / 2 : ℝ) ^ m := by positivity
  have hring : (1 / 2 : ℝ) ^ (m + 2) + (1 / 2 : ℝ) ^ (m + 3) = (3 / 8 : ℝ) * (1 / 2 : ℝ) ^ m := by
    ring
  linarith

private lemma measurable_radApproxProd (ν : ProbabilityMeasure X) (m : ℕ) :
    Measurable (radApproxProd ν m) := by
  intro s _
  let E (α : Fin (m + 1) → ℕ) : Set (ℝ × ℝ) :=
    {p : ℝ × ℝ | p.1 ∈ Ioo (0 : ℝ) 1 ∧ p.2 ∈ radSubInt ν p.1 (m + 1) α}
  have hE_meas (α : Fin (m + 1) → ℕ) : MeasurableSet (E α) := by
    have heq : E α = (Prod.fst ⁻¹' Ioo (0 : ℝ) 1) ∩
        ({p : ℝ × ℝ | radLeftEnd ν p.1 (m + 1) α ≤ p.2} ∩
          {p : ℝ × ℝ | p.2 < radRightEnd ν p.1 (m + 1) α}) := by
      ext p; simp [E, radSubInt, mem_Ico, and_assoc]
    rw [heq]
    have hmL : Measurable fun p : ℝ × ℝ ↦ radLeftEnd ν p.1 (m + 1) α :=
      (measurable_radLeftEnd ν (m + 1) α).comp measurable_fst
    have hmR : Measurable fun p : ℝ × ℝ ↦ radRightEnd ν p.1 (m + 1) α :=
      hmL.add ((measurable_measureReal_radCell ν (m + 1) α).comp measurable_fst)
    exact (measurable_fst measurableSet_Ioo).inter
      ((measurableSet_le hmL measurable_snd).inter (measurableSet_lt measurable_snd hmR))
  have hpre : radApproxProd ν m ⁻¹' s =
      ((Ioo (0 : ℝ) 1 ×ˢ Ico (0 : ℝ) 1)ᶜ ∩ {p | defaultPt ν ∈ s}) ∪
        ⋃ α : Fin (m + 1) → ℕ, (E α ∩ {p | radCenter ν.nonempty m α ∈ s}) := by
    ext p
    by_cases hp : p.1 ∈ Ioo (0 : ℝ) 1 ∧ p.2 ∈ Ico (0 : ℝ) 1
    · obtain ⟨α, hα⟩ := mem_iUnion.1 ((iUnion_radSubInt ν hp.1 (m + 1)).symm ▸ hp.2)
      simp only [mem_preimage, radApproxProd, hp, and_self, ↓reduceIte, radApprox_of_mem ν hp.1 hα,
        mem_union, mem_inter_iff, mem_compl_iff, mem_prod, not_true_eq_false, false_and, false_or,
        mem_iUnion, mem_ofPred_eq]
      refine ⟨fun hs ↦ ⟨α, ⟨hp.1, hα⟩, hs⟩, ?_⟩
      rintro ⟨α', ⟨_, hα'⟩, hs⟩
      have heq : α' = α := by_contra fun hne ↦
        Set.disjoint_left.1 (pairwise_disjoint_radSubInt ν hp.1 (m + 1) hne) hα' hα
      rwa [← heq]
    · simp only [mem_preimage, radApproxProd, hp, ↓reduceIte, mem_union, mem_inter_iff,
        mem_compl_iff, mem_prod, not_false_eq_true, true_and, mem_iUnion, mem_ofPred_eq]
      exact ⟨Or.inl, fun h ↦ h.elim id fun ⟨α, ⟨hu, hα⟩, _⟩ ↦
        False.elim (hp ⟨hu, radSubInt_subset_Ico ν hu (m + 1) α hα⟩)⟩
  rw [hpre]
  exact ((measurableSet_Ioo.prod measurableSet_Ico).compl.inter (.const _)).union
    (MeasurableSet.iUnion fun α ↦ (hE_meas α).inter (.const _))

private lemma measurable_radApprox (ν : ProbabilityMeasure X) {u : ℝ} (hu : u ∈ Ioo (0 : ℝ) 1)
    (m : ℕ) : Measurable (radApprox ν u m) := by
  have heq : radApprox ν u m = fun v ↦ radApproxProd ν m (u, v) := by
    ext v; dsimp only [radApproxProd]
    by_cases hv : v ∈ Ico (0 : ℝ) 1
    · simp [hu, hv]
    · simp [hu, hv, radApprox_of_notMem ν hu m hv]
  rw [heq]; exact (measurable_radApproxProd ν m).comp (measurable_const.prodMk measurable_id)

private lemma measurable_radSpaceApprox (hX : Nonempty X) {u : ℝ} (hu : u ∈ Ioo (0 : ℝ) 1)
    (m : ℕ) : Measurable (radSpaceApprox hX u m) := by
  intro s _
  have hpre : radSpaceApprox hX u m ⁻¹' s =
      ⋃ α : Fin (m + 1) → ℕ, (radCell hX u (m + 1) α ∩ {x | radCenter hX m α ∈ s}) := by
    ext x
    obtain ⟨α, hα⟩ := mem_iUnion.1 ((iUnion_radCell hX hu (m + 1)).symm ▸ mem_univ x)
    simp only [mem_preimage, radSpaceApprox_of_mem hX u hα, mem_iUnion, mem_inter_iff,
      mem_ofPred_eq]
    refine ⟨fun hs ↦ ⟨α, hα, hs⟩, ?_⟩
    rintro ⟨α', hα', hs⟩
    have heq : α' = α := by_contra fun hne ↦
      Set.disjoint_left.1 (pairwise_disjoint_radCell hX u (m + 1) hne) hα' hα
    rwa [← heq]
  rw [hpre]
  exact MeasurableSet.iUnion fun α ↦ (measurableSet_radCell hX u (m + 1) α).inter (.const _)

private lemma map_radApprox_eq_map_radSpaceApprox (ν : ProbabilityMeasure X) {u : ℝ}
    (hu : u ∈ Ioo (0 : ℝ) 1) (m : ℕ) :
    (volume.restrict (Ico (0 : ℝ) 1)).map (radApprox ν u m) =
      (ν : Measure X).map (radSpaceApprox ν.nonempty u m) := by
  classical
  have hmeas_a := measurable_radApprox ν hu m
  have hmeas_s := measurable_radSpaceApprox ν.nonempty hu m
  ext s hs
  rw [Measure.map_apply hmeas_a hs, Measure.map_apply hmeas_s hs]
  set U := volume.restrict (Ico (0 : ℝ) 1)
  have hpre_U : radApprox ν u m ⁻¹' s ∩ Ico (0 : ℝ) 1 =
      ⋃ α : Fin (m + 1) → ℕ,
        (if radCenter ν.nonempty m α ∈ s then radSubInt ν u (m + 1) α else ∅) := by
    ext v; simp only [mem_inter_iff, mem_preimage, mem_iUnion]
    refine ⟨fun ⟨hs_v, hv⟩ ↦ ?_, fun ⟨α, hα⟩ ↦ ?_⟩
    · obtain ⟨α, hα⟩ := mem_iUnion.1 ((iUnion_radSubInt ν hu (m + 1)).symm ▸ hv)
      rw [radApprox_of_mem ν hu hα] at hs_v; exact ⟨α, by simp [hs_v, hα]⟩
    · split_ifs at hα with hrep
      · rw [radApprox_of_mem ν hu hα]; exact ⟨hrep, radSubInt_subset_Ico ν hu (m + 1) α hα⟩
      · exact False.elim hα
  have hpre_ν : radSpaceApprox ν.nonempty u m ⁻¹' s =
      ⋃ α : Fin (m + 1) → ℕ,
        (if radCenter ν.nonempty m α ∈ s then radCell ν.nonempty u (m + 1) α else ∅) := by
    ext x
    obtain ⟨α, hα⟩ := mem_iUnion.1 ((iUnion_radCell ν.nonempty hu (m + 1)).symm ▸ mem_univ x)
    simp only [mem_preimage, radSpaceApprox_of_mem ν.nonempty u hα, mem_iUnion]
    refine ⟨fun hs_x ↦ ⟨α, by simp [hs_x, hα]⟩, fun ⟨α', hα'⟩ ↦ ?_⟩
    split_ifs at hα' with hrep
    · have heq : α' = α := by_contra fun hne ↦
        Set.disjoint_left.1 (pairwise_disjoint_radCell ν.nonempty u (m + 1) hne) hα' hα
      rwa [← heq]
    · exact False.elim hα'
  have hU_eq : U (radApprox ν u m ⁻¹' s) = U (radApprox ν u m ⁻¹' s ∩ Ico (0 : ℝ) 1) := by
    rw [Measure.restrict_apply (hmeas_a hs),
      Measure.restrict_apply ((hmeas_a hs).inter measurableSet_Ico), inter_assoc, inter_self]
  have hd_U : Pairwise (Disjoint on fun α : Fin (m + 1) → ℕ ↦
      if radCenter ν.nonempty m α ∈ s then radSubInt ν u (m + 1) α else ∅) := fun α₁ α₂ hne ↦
    (pairwise_disjoint_radSubInt ν hu (m + 1) hne).mono
      (by dsimp only; split_ifs <;> [exact Subset.rfl; exact empty_subset _])
      (by dsimp only; split_ifs <;> [exact Subset.rfl; exact empty_subset _])
  have hm_U (α : Fin (m + 1) → ℕ) :
      MeasurableSet (if radCenter ν.nonempty m α ∈ s then radSubInt ν u (m + 1) α else ∅) := by
    split_ifs <;> [exact measurableSet_Ico; exact .empty]
  have hd_ν : Pairwise (Disjoint on fun α : Fin (m + 1) → ℕ ↦
      if radCenter ν.nonempty m α ∈ s then radCell ν.nonempty u (m + 1) α else ∅) := fun α₁ α₂ hne ↦
    (pairwise_disjoint_radCell ν.nonempty u (m + 1) hne).mono
      (by dsimp only; split_ifs <;> [exact Subset.rfl; exact empty_subset _])
      (by dsimp only; split_ifs <;> [exact Subset.rfl; exact empty_subset _])
  have hm_ν (α : Fin (m + 1) → ℕ) :
      MeasurableSet
        (if radCenter ν.nonempty m α ∈ s then radCell ν.nonempty u (m + 1) α else ∅) := by
    split_ifs <;> [exact measurableSet_radCell ν.nonempty u (m + 1) α; exact .empty]
  rw [hU_eq, hpre_U, hpre_ν, measure_iUnion hd_U hm_U, measure_iUnion hd_ν hm_ν]
  refine tsum_congr fun α ↦ ?_
  split_ifs
  · exact measure_restrict_radSubInt ν hu (m + 1) α
  · simp

end RadBorel

section RadComplete

variable {X : Type*} [MetricSpace X] [CompleteSpace X] [TopologicalSpace.SeparableSpace X]
variable [MeasurableSpace X] [BorelSpace X]

private lemma tendsto_radApproxProd (ν : ProbabilityMeasure X) (p : ℝ × ℝ) :
    Tendsto (fun m ↦ radApproxProd ν m p) atTop (𝓝 (radLimitProd ν p)) := by
  dsimp only [radApproxProd, radLimitProd]
  by_cases hp : p.1 ∈ Ioo (0 : ℝ) 1 ∧ p.2 ∈ Ico (0 : ℝ) 1
  · simp only [hp, and_self, ↓reduceIte]; exact (cauchySeq_radApprox ν hp.1 hp.2).tendsto_limUnder
  · simp only [hp, ↓reduceIte]; exact tendsto_const_nhds

private lemma measurable_radLimitProd (ν : ProbabilityMeasure X) :
    Measurable (radLimitProd ν) :=
  measurable_of_tendsto_metrizable (measurable_radApproxProd ν)
    (tendsto_pi_nhds.2 (tendsto_radApproxProd ν))

private lemma radLimitProd_mem_closure_radCell (ν : ProbabilityMeasure X) {u v : ℝ}
    (hu : u ∈ Ioo (0 : ℝ) 1) {k : ℕ} {α : Fin k → ℕ} (hv : v ∈ radSubInt ν u k α) :
    radLimitProd ν (u, v) ∈ closure (radCell ν.nonempty u k α) := by
  have hv0 : v ∈ Ico (0 : ℝ) 1 := radSubInt_subset_Ico ν hu k α hv
  choose β hβ_mem hβ_sub using fun d : ℕ ↦ exists_fin_add_mem_radSubInt ν hu (d + 1) k α hv
  have hy_ex (d : ℕ) := nonempty_radCell_of_mem_radSubInt (hβ_mem d)
  let y (d : ℕ) : X := (hy_ex d).some
  have hlim_a : Tendsto (fun d ↦ radApprox ν u (k + d) v) atTop (𝓝 (radLimitProd ν (u, v))) := by
    have h1 := tendsto_radApproxProd ν (u, v)
    simp only [radApproxProd, hu, hv0, and_self, ↓reduceIte] at h1
    simpa [Nat.add_comm] using (tendsto_add_atTop_iff_nat k).2 h1
  have hlim_y : Tendsto y atTop (𝓝 (radLimitProd ν (u, v))) := by
    rw [Metric.tendsto_nhds] at hlim_a ⊢; intro ε hε
    obtain ⟨M, hM⟩ := exists_pow_lt_of_lt_one (half_pos hε) (by norm_num : (1 / 2 : ℝ) < 1)
    filter_upwards [hlim_a (ε / 2) (half_pos hε), eventually_ge_atTop M] with d hd1 hd2
    have ha_eq : radApprox ν u (k + d) v = radCenter ν.nonempty (k + d) (β d) :=
      radApprox_of_mem ν hu (hβ_mem d)
    have hdist_ay : dist (y d) (radApprox ν u (k + d) v) < (1 / 2 : ℝ) ^ (k + d + 2) := by
      rw [ha_eq, dist_comm]
      exact dist_radCenter_lt ν.nonempty hu (hy_ex d).some_mem
    have hpow : (1 / 2 : ℝ) ^ (k + d + 2) ≤ (1 / 2 : ℝ) ^ M :=
      pow_le_pow_of_le_one (by positivity) (by norm_num) (by omega)
    calc dist (y d) (radLimitProd ν (u, v))
        ≤ dist (y d) (radApprox ν u (k + d) v) +
            dist (radApprox ν u (k + d) v) (radLimitProd ν (u, v)) := dist_triangle _ _ _
      _ < ε / 2 + ε / 2 := add_lt_add (hdist_ay.trans_le hpow |>.trans hM) hd1
      _ = ε := add_halves ε
  exact isClosed_closure.mem_of_tendsto hlim_y
    (Eventually.of_forall fun d ↦ subset_closure (hβ_sub d (hy_ex d).some_mem))

private lemma map_radLimitProd_mk_volume_Ico (ν : ProbabilityMeasure X) {u : ℝ}
    (hu : u ∈ Ioo (0 : ℝ) 1) :
    (volume.restrict (Ico (0 : ℝ) 1)).map (fun v ↦ radLimitProd ν (u, v)) = (ν : Measure X) := by
  set U := volume.restrict (Ico (0 : ℝ) 1)
  have hU : IsProbabilityMeasure U := ⟨by simp [U]⟩
  have hφ : Measurable (fun v ↦ radLimitProd ν (u, v)) :=
    (measurable_radLimitProd ν).comp (measurable_const.prodMk measurable_id)
  have : IsProbabilityMeasure (U.map (fun v ↦ radLimitProd ν (u, v))) :=
    (Measure.isProbabilityMeasure_map_iff hφ.aemeasurable).2 hU
  have htend_a (v : ℝ) : Tendsto (fun m ↦ radApprox ν u m v) atTop (𝓝 (radLimitProd ν (u, v))) := by
    have h1 := tendsto_radApproxProd ν (u, v)
    by_cases hv : v ∈ Ico (0 : ℝ) 1
    · simpa only [radApproxProd, hu, hv, and_self, ↓reduceIte] using h1
    · simp only [radLimitProd, hu, hv, and_false, ↓reduceIte, radApprox_of_notMem ν hu _ hv]
      exact tendsto_const_nhds
  refine ext_of_forall_integral_eq_of_IsFiniteMeasure fun f : X →ᵇ ℝ ↦ ?_
  have hint_lhs : Tendsto (fun m ↦ ∫ v, f (radApprox ν u m v) ∂U) atTop
      (𝓝 (∫ x, f x ∂(U.map (fun v ↦ radLimitProd ν (u, v))))) := by
    rw [integral_map hφ.aemeasurable f.continuous.aestronglyMeasurable]
    exact tendsto_integral_of_dominated_convergence (fun _ ↦ ‖f‖)
      (fun m ↦ (f.continuous.measurable.comp (measurable_radApprox ν hu m)).aestronglyMeasurable)
      (integrable_const ‖f‖) (fun _ ↦ Eventually.of_forall fun _ ↦ f.norm_coe_le_norm _)
      (Eventually.of_forall fun v ↦ (f.continuous.tendsto _).comp (htend_a v))
  have hint_rhs : Tendsto (fun m ↦ ∫ x, f (radSpaceApprox ν.nonempty u m x) ∂(ν : Measure X))
      atTop (𝓝 (∫ x, f x ∂(ν : Measure X))) :=
    tendsto_integral_of_dominated_convergence (fun _ ↦ ‖f‖)
      (fun m ↦ (f.continuous.measurable.comp
        (measurable_radSpaceApprox ν.nonempty hu m)).aestronglyMeasurable)
      (integrable_const ‖f‖) (fun _ ↦ Eventually.of_forall fun _ ↦ f.norm_coe_le_norm _)
      (Eventually.of_forall fun x ↦
        (f.continuous.tendsto x).comp (tendsto_radSpaceApprox ν.nonempty hu x))
  have heq_m (m : ℕ) : ∫ v, f (radApprox ν u m v) ∂U =
      ∫ x, f (radSpaceApprox ν.nonempty u m x) ∂(ν : Measure X) := by
    rw [← integral_map (measurable_radApprox ν hu m).aemeasurable
        f.continuous.aestronglyMeasurable,
      ← integral_map (measurable_radSpaceApprox ν.nonempty hu m).aemeasurable
        f.continuous.aestronglyMeasurable,
      map_radApprox_eq_map_radSpaceApprox ν hu m]
  exact tendsto_nhds_unique hint_lhs (by simpa only [heq_m] using hint_rhs)

private lemma continuousAt_radLimitProd (μ : ProbabilityMeasure X) {u v : ℝ}
    (hu : u ∈ goodRadiusSet μ) (hv : v ∈ Ico (0 : ℝ) 1)
    (hnot : ∀ (k : ℕ) (α : Fin k → ℕ), v ≠ radLeftEnd μ u k α ∧ v ≠ radRightEnd μ u k α) :
    ContinuousAt (fun ν : ProbabilityMeasure X ↦ radLimitProd ν (u, v)) μ := by
  rw [ContinuousAt, Metric.tendsto_nhds]; intro ε hε
  obtain ⟨m, hm⟩ := exists_pow_lt_of_lt_one hε (by norm_num : (1 / 2 : ℝ) < 1)
  set k := m + 1
  have hpow : (1 / 2 : ℝ) ^ k < ε :=
    (pow_le_pow_of_le_one (by positivity) (by norm_num) (Nat.le_succ m)).trans_lt hm
  obtain ⟨α, hα⟩ := mem_iUnion.1 ((iUnion_radSubInt μ hu.1 k).symm ▸ hv)
  have hcontR := (continuousAt_radLeftEnd μ hu k α).add (continuousAt_measureReal_radCell μ hu k α)
  filter_upwards [(continuousAt_radLeftEnd μ hu k α).eventually
      (gt_mem_nhds (lt_of_le_of_ne hα.1 (hnot k α).1.symm)),
    hcontR.eventually (lt_mem_nhds hα.2)] with ν hν₁ hν₂
  exact (dist_le_of_mem_closure_radCell μ.nonempty hu.1 (Nat.succ_pos m) α
    (radLimitProd_mem_closure_radCell ν hu.1 ⟨hν₁.le, hν₂⟩)
    (radLimitProd_mem_closure_radCell μ hu.1 hα)).trans_lt hpow

end RadComplete

end UniversalSkorokhodConstruction

/-! ### Canonical universal Polish-space Skorokhod representation -/

namespace PaperLib.Probability

/-- **Canonical universal (Blackwell–Dubins) Skorokhod representative** of a Borel probability
measure `μ` on a separable metric space `X`, realized on the unit interval `(0, 1)` (and `[0, 1)`)
with Lebesgue measure.

For `t ∈ (0, 1)`, binary digit interleaving splits `t` into `(u, v) ∈ (0, 1) × [0, 1)`: the random
radius parameter `u` generates a nested sequence of countable Borel partitions of `X`, and `v`
traverses the nested interval subdivision of `[0, 1)` weighted by `μ`. Because the map depends only
on `μ` (and not on any converging family or limit), it simultaneously couples all weakly convergent
families on `X`. -/
noncomputable def skorokhodRep {X : Type*} [MetricSpace X] [TopologicalSpace.SeparableSpace X]
    [MeasurableSpace X] [hB : BorelSpace X] (μ : ProbabilityMeasure X) : ℝ → X :=
  fun t ↦ @radLimitProd X _ _ (borel X) (hB.measurable_eq ▸ μ) (dyadicSplit t)

private lemma skorokhodRep_eq_radLimitProd {X : Type*} [MetricSpace X]
    [TopologicalSpace.SeparableSpace X] [MeasurableSpace X] [hB : BorelSpace X]
    (μ : ProbabilityMeasure X) :
    skorokhodRep μ = fun t ↦ radLimitProd μ (dyadicSplit t) := by
  cases hB.measurable_eq; rfl

/-- The canonical Skorokhod representative `PaperLib.Probability.skorokhodRep μ` is Borel
measurable on any complete separable metric Borel space `X`. -/
theorem measurable_skorokhodRep {X : Type*} [MetricSpace X] [CompleteSpace X]
    [TopologicalSpace.SeparableSpace X] [MeasurableSpace X] [BorelSpace X]
    (μ : ProbabilityMeasure X) :
    Measurable (skorokhodRep μ) := by
  rw [skorokhodRep_eq_radLimitProd]
  exact (measurable_radLimitProd μ).comp measurable_dyadicSplit

/-- The pushforward of Lebesgue measure restricted to `(0, 1)` under
`PaperLib.Probability.skorokhodRep μ` equals `(μ : Measure X)`. -/
theorem map_skorokhodRep_volume_Ioo {X : Type*} [MetricSpace X] [CompleteSpace X]
    [TopologicalSpace.SeparableSpace X] [MeasurableSpace X] [BorelSpace X]
    (μ : ProbabilityMeasure X) :
    (volume.restrict (Ioo (0 : ℝ) 1)).map (skorokhodRep μ) = (μ : Measure X) := by
  rw [skorokhodRep_eq_radLimitProd, show (fun t ↦ radLimitProd μ (dyadicSplit t)) =
      radLimitProd μ ∘ dyadicSplit from rfl,
    ← Measure.map_map (measurable_radLimitProd μ) measurable_dyadicSplit,
    map_dyadicSplit_volume_Ioo]
  refine Measure.ext fun s hs ↦ ?_
  rw [Measure.map_apply (measurable_radLimitProd μ) hs,
    Measure.prod_apply ((measurable_radLimitProd μ) hs)]
  have hcongr : (fun u : ℝ ↦ (volume.restrict (Ico (0 : ℝ) 1))
      (Prod.mk u ⁻¹' (radLimitProd μ ⁻¹' s))) =ᶠ[ae (volume.restrict (Ioo (0 : ℝ) 1))]
      fun _ ↦ (μ : Measure X) s := by
    filter_upwards [ae_restrict_mem measurableSet_Ioo] with u hu
    have hmeas_u : Measurable fun v : ℝ ↦ radLimitProd μ (u, v) :=
      (measurable_radLimitProd μ).comp (measurable_const.prodMk measurable_id)
    rw [show Prod.mk u ⁻¹' (radLimitProd μ ⁻¹' s) = (fun v ↦ radLimitProd μ (u, v)) ⁻¹' s from rfl,
      ← Measure.map_apply hmeas_u hs, map_radLimitProd_mk_volume_Ico μ hu]
  rw [lintegral_congr_ae hcongr, lintegral_const]; simp [Measure.restrict_apply MeasurableSet.univ]

/-- The pushforward of Lebesgue measure restricted to `[0, 1)` under
`PaperLib.Probability.skorokhodRep μ` equals `(μ : Measure X)`. -/
theorem map_skorokhodRep_volume_Ico {X : Type*} [MetricSpace X] [CompleteSpace X]
    [TopologicalSpace.SeparableSpace X] [MeasurableSpace X] [BorelSpace X]
    (μ : ProbabilityMeasure X) :
    (volume.restrict (Ico (0 : ℝ) 1)).map (skorokhodRep μ) = (μ : Measure X) := by
  rw [← restrict_Ioo_eq_restrict_Ico]; exact map_skorokhodRep_volume_Ioo μ

/-- **Blackwell–Dubins almost-sure weak continuity**: for every Borel probability measure `μ` on a
complete separable metric space `X`, the map `ν ↦ PaperLib.Probability.skorokhodRep ν t` is
continuous at `μ` for `volume.restrict (Ioo 0 1)`-almost every `t`. -/
theorem ae_continuousAt_skorokhodRep {X : Type*} [MetricSpace X] [CompleteSpace X]
    [TopologicalSpace.SeparableSpace X] [MeasurableSpace X] [BorelSpace X]
    (μ : ProbabilityMeasure X) :
    ∀ᵐ t ∂volume.restrict (Ioo (0 : ℝ) 1),
      ContinuousAt (fun ν : ProbabilityMeasure X ↦ skorokhodRep ν t) μ := by
  simp_rw [skorokhodRep_eq_radLimitProd]
  let GoodUV : Set (ℝ × ℝ) :=
    {p : ℝ × ℝ | p.1 ∈ goodRadiusSet μ ∧ p.2 ∈ Ico (0 : ℝ) 1 ∧
      ∀ (k : ℕ) (α : Fin k → ℕ), p.2 ≠ radLeftEnd μ p.1 k α ∧ p.2 ≠ radRightEnd μ p.1 k α}
  have hGoodUV_meas : MeasurableSet GoodUV := by
    have heq : GoodUV = (Prod.fst ⁻¹' goodRadiusSet μ) ∩ ((Prod.snd ⁻¹' Ico (0 : ℝ) 1) ∩
        ⋂ (k : ℕ) (α : Fin k → ℕ),
          {p : ℝ × ℝ | p.2 = radLeftEnd μ p.1 k α}ᶜ ∩
            {p : ℝ × ℝ | p.2 = radRightEnd μ p.1 k α}ᶜ) := by
      ext p; simp [GoodUV, and_assoc]
    rw [heq]
    refine (measurable_fst (measurableSet_goodRadiusSet μ)).inter
      ((measurable_snd measurableSet_Ico).inter
        (MeasurableSet.iInter fun k ↦ MeasurableSet.iInter fun α ↦ ?_))
    have hmL : Measurable fun p : ℝ × ℝ ↦ radLeftEnd μ p.1 k α :=
      (measurable_radLeftEnd μ k α).comp measurable_fst
    have hmR : Measurable fun p : ℝ × ℝ ↦ radRightEnd μ p.1 k α :=
      hmL.add ((measurable_measureReal_radCell μ k α).comp measurable_fst)
    exact (measurableSet_eq_fun measurable_snd hmL).compl.inter
      (measurableSet_eq_fun measurable_snd hmR).compl
  have hae_prod : ∀ᵐ p ∂(volume.restrict (Ioo (0 : ℝ) 1)).prod (volume.restrict (Ico (0 : ℝ) 1)),
      p ∈ GoodUV := by
    change ∀ᵐ p : ℝ × ℝ ∂(volume.restrict (Ioo (0 : ℝ) 1)).prod (volume.restrict (Ico (0 : ℝ) 1)),
      p.1 ∈ goodRadiusSet μ ∧ p.2 ∈ Ico (0 : ℝ) 1 ∧
        ∀ (k : ℕ) (α : Fin k → ℕ), p.2 ≠ radLeftEnd μ p.1 k α ∧ p.2 ≠ radRightEnd μ p.1 k α
    rw [Measure.ae_prod_iff_ae_ae hGoodUV_meas]
    filter_upwards [ae_mem_goodRadiusSet μ] with u hu
    have hne (k : ℕ) (α : Fin k → ℕ) : ∀ᵐ v ∂volume.restrict (Ico (0 : ℝ) 1),
        v ≠ radLeftEnd μ u k α ∧ v ≠ radRightEnd μ u k α := by
      have hnull : volume ({radLeftEnd μ u k α, radRightEnd μ u k α} : Set ℝ) = 0 :=
        (Set.toFinite _).measure_zero volume
      filter_upwards [ae_restrict_of_ae (compl_mem_ae_iff.2 hnull)] with v hv
      simpa only [mem_insert_iff, mem_singleton_iff, not_or] using hv
    have hall : ∀ᵐ v ∂volume.restrict (Ico (0 : ℝ) 1),
        ∀ (k : ℕ) (α : Fin k → ℕ), v ≠ radLeftEnd μ u k α ∧ v ≠ radRightEnd μ u k α := by
      rw [ae_all_iff]; intro k; rw [ae_all_iff]; exact hne k
    filter_upwards [ae_restrict_mem measurableSet_Ico, hall] with v hv hend; exact ⟨hu, hv, hend⟩
  rw [← map_dyadicSplit_volume_Ioo] at hae_prod
  filter_upwards [(ae_map_iff measurable_dyadicSplit.aemeasurable hGoodUV_meas).1 hae_prod]
    with t ⟨hu, hv, hend⟩
  exact continuousAt_radLimitProd μ hu hv hend

/-- **Universal Skorokhod convergence on `(0, 1)` along arbitrary filters**: whenever `μs` converges
weakly to `μ` along any filter `l` on a complete separable metric Borel space `X`, the canonical
representatives satisfy `skorokhodRep (μs i) t → skorokhodRep μ t` for
`volume.restrict (Ioo 0 1)`-almost every `t`. -/
theorem ae_tendsto_skorokhodRep_of_tendsto {X : Type*} [MetricSpace X] [CompleteSpace X]
    [TopologicalSpace.SeparableSpace X] [MeasurableSpace X] [BorelSpace X]
    {ι : Type*} {l : Filter ι} {μs : ι → ProbabilityMeasure X} {μ : ProbabilityMeasure X}
    (hμs : Tendsto μs l (𝓝 μ)) :
    ∀ᵐ t ∂volume.restrict (Ioo (0 : ℝ) 1),
      Tendsto (fun i ↦ skorokhodRep (μs i) t) l (𝓝 (skorokhodRep μ t)) := by
  filter_upwards [ae_continuousAt_skorokhodRep μ] with t ht; exact ht.tendsto.comp hμs

/-- The canonical Skorokhod representative of a Dirac point mass `δ_c` is identically equal
to `c` everywhere on `ℝ`. -/
theorem skorokhodRep_dirac {X : Type*} [MetricSpace X] [CompleteSpace X]
    [TopologicalSpace.SeparableSpace X] [MeasurableSpace X] [BorelSpace X] (c : X) :
    skorokhodRep ⟨Measure.dirac c, Measure.dirac.isProbabilityMeasure⟩ = fun _ ↦ c := by
  let δ : ProbabilityMeasure X := ⟨Measure.dirac c, Measure.dirac.isProbabilityMeasure⟩
  change skorokhodRep δ = fun _ ↦ c; rw [skorokhodRep_eq_radLimitProd]
  have hdef : defaultPt δ = c := by
    classical
    have hex : ∃ x : X, (δ : Measure X) {x} ≠ 0 := ⟨c, by simp [δ]⟩
    dsimp only [defaultPt]; rw [dite_eq_left hex]; by_contra hne
    exact hex.choose_spec (by
      change (Measure.dirac c) {hex.choose} = 0
      rw [Measure.dirac_apply' c (measurableSet_singleton _),
        indicator_of_notMem (mem_singleton_iff.not.2 (Ne.symm hne))])
  ext t; dsimp only [radLimitProd]
  by_cases hp : (dyadicSplit t).1 ∈ Ioo (0 : ℝ) 1 ∧ (dyadicSplit t).2 ∈ Ico (0 : ℝ) 1
  · rw [ite_eq_left hp]
    have htend_c : Tendsto (fun m ↦ radApprox δ (dyadicSplit t).1 m (dyadicSplit t).2) atTop
        (𝓝 c) := by
      rw [Metric.tendsto_atTop]; intro ε hε
      obtain ⟨M, hM⟩ := exists_pow_lt_of_lt_one hε (by norm_num : (1 / 2 : ℝ) < 1)
      refine ⟨M, fun m hm ↦ ?_⟩
      obtain ⟨α, hα⟩ := mem_iUnion.1 ((iUnion_radSubInt δ hp.1 (m + 1)).symm ▸ hp.2)
      rw [radApprox_of_mem δ hp.1 hα]
      have hpos : 0 < (δ : Measure X).real (radCell δ.nonempty (dyadicSplit t).1 (m + 1) α) := by
        have hlt := hα.1.trans_lt hα.2; rw [radRightEnd] at hlt; linarith
      have hc_mem : c ∈ radCell δ.nonempty (dyadicSplit t).1 (m + 1) α := by
        by_contra hnc
        have h0 : (Measure.dirac c) (radCell δ.nonempty (dyadicSplit t).1 (m + 1) α) = 0 := by
          rw [Measure.dirac_apply' c (measurableSet_radCell δ.nonempty _ _ _),
            indicator_of_notMem hnc]
        simp [δ, Measure.real, h0] at hpos
      have hpow : (1 / 2 : ℝ) ^ (m + 2) ≤ (1 / 2 : ℝ) ^ M :=
        pow_le_pow_of_le_one (by positivity) (by norm_num) (by omega)
      exact (dist_radCenter_lt δ.nonempty hp.1 hc_mem).trans_le hpow |>.trans hM
    exact tendsto_nhds_unique (cauchySeq_radApprox δ hp.1 hp.2).tendsto_limUnder htend_c
  · rw [ite_eq_right hp]; exact hdef

/-- Almost-sure convergence of coupled random elements along a countably generated filter implies
weak convergence of their pushforward probability measures. -/
theorem tendsto_of_ae_tendsto_map {X : Type*} {Ω : Type*} {ι : Type*} {l : Filter ι}
    [l.IsCountablyGenerated] [TopologicalSpace X] [MeasurableSpace X] [OpensMeasurableSpace X]
    [MeasurableSpace Ω] {μ : Measure Ω} [IsProbabilityMeasure μ]
    {Ps : ι → ProbabilityMeasure X} {P : ProbabilityMeasure X}
    {Ys : ι → Ω → X} {Y : Ω → X} (hYs : ∀ i, AEMeasurable (Ys i) μ)
    (hY : AEMeasurable Y μ) (hlaw_n : ∀ i, μ.map (Ys i) = (Ps i : Measure X))
    (hlaw : μ.map Y = (P : Measure X))
    (hae : ∀ᵐ ω ∂μ, Tendsto (fun i ↦ Ys i ω) l (𝓝 (Y ω))) :
    Tendsto Ps l (𝓝 P) := by
  have hdist := tendstoInDistribution_of_ae_tendsto hYs hY hae
  have hPs : Ps = fun i ↦ ⟨μ.map (Ys i), (Measure.isProbabilityMeasure_map_iff (hYs i)).2 ‹_›⟩ := by
    ext i s _; exact (congrArg (fun ν : Measure X ↦ ν s) (hlaw_n i)).symm
  have hP : P = ⟨μ.map Y, (Measure.isProbabilityMeasure_map_iff hY).2 ‹_›⟩ := by
    ext s _; exact (congrArg (fun ν : Measure X ↦ ν s) hlaw).symm
  rw [hPs, hP]; exact hdist.tendsto

end PaperLib.Probability

/-! ### General Polish-space Skorokhod representation theorems -/

namespace MeasureTheory.ProbabilityMeasure

/-- **Skorokhod's representation theorem for probability measures on a Polish space.** Given a
family `μs` of Borel probability measures on a Polish space `E` converging weakly to `μ` along any
filter `l`, there exist measurable maps `Y i : ℝ → E` and `Y₀ : ℝ → E` pushing
`volume.restrict (Ico 0 1)` forward to `μs i` and `μ` and converging
`volume.restrict (Ico 0 1)`-almost everywhere along `l`. -/
theorem exists_measurable_ae_tendsto_of_tendsto
    {E : Type*} [TopologicalSpace E] [PolishSpace E] [MeasurableSpace E] [BorelSpace E]
    {ι : Type*} {l : Filter ι} {μs : ι → ProbabilityMeasure E} {μ : ProbabilityMeasure E}
    (hμs : Tendsto μs l (𝓝 μ)) :
    ∃ (Y : ι → ℝ → E) (Y₀ : ℝ → E),
      (∀ i, Measurable (Y i)) ∧ Measurable Y₀ ∧
      (∀ i, (volume.restrict (Ico (0 : ℝ) 1)).map (Y i) = (μs i : Measure E)) ∧
      (volume.restrict (Ico (0 : ℝ) 1)).map Y₀ = (μ : Measure E) ∧
      ∀ᵐ t ∂volume.restrict (Ico (0 : ℝ) 1), Tendsto (fun i ↦ Y i t) l (𝓝 (Y₀ t)) := by
  let _ := TopologicalSpace.upgradeIsCompletelyMetrizable E
  open PaperLib.Probability in
  refine ⟨fun i ↦ skorokhodRep (μs i), skorokhodRep μ, fun i ↦ measurable_skorokhodRep (μs i),
    measurable_skorokhodRep μ, fun i ↦ map_skorokhodRep_volume_Ico (μs i),
    map_skorokhodRep_volume_Ico μ,
    by rw [← restrict_Ioo_eq_restrict_Ico]; exact ae_tendsto_skorokhodRep_of_tendsto hμs⟩

end MeasureTheory.ProbabilityMeasure

namespace PaperLib.Probability

/-- Weak convergence along a countably generated filter on a Polish Borel space is equivalent to
the existence of an almost-surely convergent measurable coupling on
`(ℝ, volume.restrict (Ico 0 1))`. -/
theorem tendsto_iff_exists_measurable_ae_tendsto_Ico
    {E : Type*} [TopologicalSpace E] [PolishSpace E] [MeasurableSpace E] [BorelSpace E]
    {ι : Type*} {l : Filter ι} [l.IsCountablyGenerated]
    {μs : ι → ProbabilityMeasure E} {μ : ProbabilityMeasure E} :
    Tendsto μs l (𝓝 μ) ↔
      ∃ (Y : ι → ℝ → E) (Y₀ : ℝ → E),
        (∀ i, Measurable (Y i)) ∧ Measurable Y₀ ∧
        (∀ i, (volume.restrict (Ico (0 : ℝ) 1)).map (Y i) = (μs i : Measure E)) ∧
        (volume.restrict (Ico (0 : ℝ) 1)).map Y₀ = (μ : Measure E) ∧
        ∀ᵐ t ∂volume.restrict (Ico (0 : ℝ) 1), Tendsto (fun i ↦ Y i t) l (𝓝 (Y₀ t)) := by
  have _ : IsProbabilityMeasure (volume.restrict (Ico (0 : ℝ) 1)) := ⟨by simp⟩
  refine ⟨ProbabilityMeasure.exists_measurable_ae_tendsto_of_tendsto, ?_⟩
  rintro ⟨Y, Y₀, hY, hY₀, hmap_i, hmap, hae⟩
  exact tendsto_of_ae_tendsto_map (fun i ↦ (hY i).aemeasurable) hY₀.aemeasurable hmap_i hmap hae

end PaperLib.Probability

namespace MeasureTheory

/-- **Skorokhod's representation theorem for random elements in a Polish space.** If a family `X` of
random elements in a Polish Borel space `E` converges in distribution along `l` to `Z`, there exist
a probability space `(Ω₀, mΩ₀, P)` and measurable random elements `Y i : Ω₀ → E` and `Y₀ : Ω₀ → E`
with `IdentDistrib (Y i) (X i) P (μ i)` and `IdentDistrib Y₀ Z P μ'` such that `Y i ω → Y₀ ω`
almost surely along `l`. -/
theorem TendstoInDistribution.exists_identDistrib_ae_tendsto
    {E : Type*} [TopologicalSpace E] [PolishSpace E] [MeasurableSpace E] [BorelSpace E]
    {ι Ω' : Type*} {Ω : ι → Type*} {m : ∀ i, MeasurableSpace (Ω i)}
    {μ : (i : ι) → Measure (Ω i)} [∀ i, IsProbabilityMeasure (μ i)]
    {m' : MeasurableSpace Ω'} {μ' : Measure Ω'} [IsProbabilityMeasure μ']
    {X : (i : ι) → Ω i → E} {Z : Ω' → E} {l : Filter ι}
    (h : TendstoInDistribution X l Z μ μ') :
    ∃ (Ω₀ : Type) (_ : MeasurableSpace Ω₀) (P : Measure Ω₀) (_ : IsProbabilityMeasure P)
      (Y : ι → Ω₀ → E) (Y₀ : Ω₀ → E),
      (∀ i, Measurable (Y i)) ∧ Measurable Y₀ ∧
      (∀ i, IdentDistrib (Y i) (X i) P (μ i)) ∧
      IdentDistrib Y₀ Z P μ' ∧
      ∀ᵐ ω ∂P, Tendsto (fun i ↦ Y i ω) l (𝓝 (Y₀ ω)) := by
  obtain ⟨Y, Y₀, hYm, hY₀m, hYmap, hY₀map, hae⟩ :=
    ProbabilityMeasure.exists_measurable_ae_tendsto_of_tendsto h.tendsto
  have hP : IsProbabilityMeasure (volume.restrict (Ico (0 : ℝ) 1)) := ⟨by simp⟩
  exact ⟨ℝ, inferInstance, volume.restrict (Ico (0 : ℝ) 1), hP, Y, Y₀, hYm, hY₀m,
    fun i ↦ ⟨(hYm i).aemeasurable, h.forall_aemeasurable i, hYmap i⟩,
    ⟨hY₀m.aemeasurable, h.aemeasurable_limit, hY₀map⟩, hae⟩

end MeasureTheory

/-! ### Counterexamples and sharpness of hypotheses -/

namespace ProbabilityTheory

private lemma eq_of_tendsto_even_odd {α : Type*} [TopologicalSpace α] [T2Space α]
    {u : ℕ → α} {a b c : α} (hu : Tendsto u atTop (𝓝 c))
    (heven : ∀ k, u (2 * k) = a) (hodd : ∀ k, u (2 * k + 1) = b) : a = b := by
  have h1 : Tendsto (fun _ : ℕ ↦ a) atTop (𝓝 c) :=
    (hu.comp (tendsto_atTop_mono (fun k : ℕ ↦ Nat.le_mul_of_pos_left k two_pos) tendsto_id)).congr
      heven
  have h2 : Tendsto (fun _ : ℕ ↦ b) atTop (𝓝 c) :=
    (hu.comp (tendsto_atTop_mono
      (fun k : ℕ ↦ (Nat.le_mul_of_pos_left k two_pos).trans (Nat.le_succ _))
      tendsto_id)).congr hodd
  exact (tendsto_nhds_unique tendsto_const_nhds h1).trans
    (tendsto_nhds_unique h2 tendsto_const_nhds)

/-- **Necessity of changing the probability space in Skorokhod's theorem (explicit alternating
Rademacher counterexample).** For `P₀ = volume.restrict (Ioo 0 1)` on `ℝ`,
`X₀ ω = if ω < 1 / 2 then 1 else -1`, and `X n ω = if Even n then X₀ ω else -X₀ ω`, the random
variables `X n` and `X₀` are Borel measurable, `X` converges in distribution to `X₀` under `P₀` and
admits an almost-surely convergent Skorokhod coupling on a probability space `(Ω', mΩ', P')`, yet
`X n ω` diverges at every `ω ∈ ℝ` and fails to converge `P₀`-almost surely to any random variable
`Z : ℝ → ℝ`. -/
theorem tendstoInDistribution_altRademacher_not_ae_tendsto_and_skorokhod
    (P₀ : Measure ℝ) [IsProbabilityMeasure P₀]
    (hP₀ : P₀ = volume.restrict (Ioo (0 : ℝ) 1))
    (X₀ : ℝ → ℝ) (hX₀ : ∀ ω, X₀ ω = if ω < 1 / 2 then 1 else -1)
    (X : ℕ → ℝ → ℝ) (hX : ∀ n ω, X n ω = if Even n then X₀ ω else -X₀ ω) :
    (∀ n, Measurable (X n)) ∧ Measurable X₀ ∧
      TendstoInDistribution X atTop X₀ (fun _ ↦ P₀) P₀ ∧
      (∃ (Ω' : Type) (_ : MeasurableSpace Ω') (P' : Measure Ω') (_ : IsProbabilityMeasure P')
        (Y : ℕ → Ω' → ℝ) (Y₀ : Ω' → ℝ),
        (∀ n, Measurable (Y n)) ∧ Measurable Y₀ ∧
        (∀ n, IdentDistrib (Y n) (X n) P' P₀) ∧
        IdentDistrib Y₀ X₀ P' P₀ ∧
        ∀ᵐ ω ∂P', Tendsto (fun n ↦ Y n ω) atTop (𝓝 (Y₀ ω))) ∧
      (∀ ω : ℝ, ¬ ∃ L : ℝ, Tendsto (fun n ↦ X n ω) atTop (𝓝 L)) ∧
      ¬ ∃ Z : ℝ → ℝ, ∀ᵐ ω ∂P₀, Tendsto (fun n ↦ X n ω) atTop (𝓝 (Z ω)) := by
  have hX₀_eq : X₀ = fun ω : ℝ ↦ if ω < 1 / 2 then (1 : ℝ) else -1 := funext hX₀
  have hX₀_meas : Measurable X₀ := by
    rw [hX₀_eq]
    exact Measurable.ite (measurableSet_lt measurable_id measurable_const) measurable_const
      measurable_const
  have hX_meas (n : ℕ) : Measurable (X n) := by
    by_cases hn : Even n
    · exact (show X n = X₀ from funext fun ω ↦ by simp [hX n ω, hn]) ▸ hX₀_meas
    · exact (show X n = -X₀ from funext fun ω ↦ by simp [hX n ω, hn]) ▸ hX₀_meas.neg
  have hrefl_map : P₀.map (fun ω : ℝ ↦ 1 - ω) = P₀ := by
    ext s hs
    have hm : Measurable (fun ω : ℝ ↦ 1 - ω) := measurable_const.sub measurable_id
    rw [hP₀, Measure.map_apply hm hs, Measure.restrict_apply (hm hs), Measure.restrict_apply hs]
    have hset : ((fun ω : ℝ ↦ 1 - ω) ⁻¹' s) ∩ Ioo (0 : ℝ) 1 =
        (fun ω : ℝ ↦ 1 - ω) ⁻¹' (s ∩ Ioo (0 : ℝ) 1) := by
      ext ω
      simp only [mem_inter_iff, mem_preimage, mem_Ioo]
      exact ⟨fun ⟨hs, h0, h1⟩ ↦ ⟨hs, by linarith, by linarith⟩,
        fun ⟨hs, h0, h1⟩ ↦ ⟨hs, by linarith, by linarith⟩⟩
    rw [hset]
    exact (Measure.measurePreserving_sub_left volume (1 : ℝ)).measure_preimage
      (hs.inter measurableSet_Ioo).nullMeasurableSet
  have hident (n : ℕ) : IdentDistrib (X 0) (X n) P₀ P₀ := by
    have hX0 : X 0 = X₀ := funext fun ω ↦ by simp [hX 0 ω]
    by_cases hn : Even n
    · rw [hX0, show X n = X₀ from funext fun ω ↦ by simp [hX n ω, hn]]
      exact IdentDistrib.refl hX₀_meas.aemeasurable
    · refine ⟨(hX_meas 0).aemeasurable, (hX_meas n).aemeasurable, ?_⟩
      have hae : X n =ᵐ[P₀] (X₀ ∘ fun ω : ℝ ↦ 1 - ω) := by
        rw [hP₀]
        refine (ae_restrict_iff' measurableSet_Ioo).2 ?_
        filter_upwards [(Set.countable_singleton (1 / 2 : ℝ)).ae_notMem volume] with ω hne _
        have hne' : ω ≠ 1 / 2 := hne
        simp only [Function.comp_apply, hX n ω, hn, ↓reduceIte, hX₀ ω, hX₀ (1 - ω)]
        split_ifs
        · linarith
        · norm_num
        · norm_num
        · exfalso; apply hne'; linarith
      have hm_sub : Measurable (fun ω : ℝ ↦ 1 - ω) := measurable_const.sub measurable_id
      rw [hX0, Measure.map_congr hae, ← Measure.map_map hX₀_meas hm_sub, hrefl_map]
  have hX0 : X 0 = X₀ := funext fun ω ↦ by simp [hX 0 ω]
  have htdist : TendstoInDistribution X atTop X₀ (fun _ ↦ P₀) P₀ :=
    tendstoInDistribution_of_identDistrib 0 hident
      (by rw [hX0]; exact IdentDistrib.refl hX₀_meas.aemeasurable)
  have hdiv (ω : ℝ) : ¬ ∃ L : ℝ, Tendsto (fun n ↦ X n ω) atTop (𝓝 L) := by
    rintro ⟨L, hL⟩
    have heq : X₀ ω = -X₀ ω :=
      eq_of_tendsto_even_odd hL (fun k ↦ by simp [hX (2 * k) ω]) fun k ↦ by
        have hnot : ¬ Even (2 * k + 1) := by simp
        simp [hX (2 * k + 1) ω, hnot]
    rw [hX₀ ω] at heq
    split_ifs at heq <;> norm_num at heq
  have hnot_ae : ¬ ∃ Z : ℝ → ℝ, ∀ᵐ ω ∂P₀, Tendsto (fun n ↦ X n ω) atTop (𝓝 (Z ω)) := by
    rintro ⟨Z, hae⟩
    obtain ⟨ω, hω⟩ := hae.exists
    exact hdiv ω ⟨Z ω, hω⟩
  exact ⟨hX_meas, hX₀_meas, htdist, htdist.exists_identDistrib_ae_tendsto, hdiv, hnot_ae⟩

/-- **Necessity of changing the probability space in Skorokhod's theorem.** On
`(ℝ, volume.restrict (Ioo 0 1))`, the explicit alternating Rademacher sequence
`X n ω = if Even n then X₀ ω else -X₀ ω` with `X₀ ω = if ω < 1 / 2 then 1 else -1` converges in
distribution to `X₀` and admits an almost-surely convergent Skorokhod coupling, yet diverges at
every `ω ∈ ℝ` and fails to converge almost surely to any random variable on the original space. -/
theorem exists_tendstoInDistribution_not_ae_tendsto_and_skorokhod :
    ∃ (P₀ : Measure ℝ) (_ : IsProbabilityMeasure P₀) (X : ℕ → ℝ → ℝ) (X₀ : ℝ → ℝ),
      P₀ = volume.restrict (Ioo (0 : ℝ) 1) ∧
      (∀ ω, X₀ ω = if ω < 1 / 2 then 1 else -1) ∧
      (∀ n ω, X n ω = if Even n then X₀ ω else -X₀ ω) ∧
      (∀ n, Measurable (X n)) ∧ Measurable X₀ ∧
      TendstoInDistribution X atTop X₀ (fun _ ↦ P₀) P₀ ∧
      (∃ (Ω' : Type) (_ : MeasurableSpace Ω') (P' : Measure Ω') (_ : IsProbabilityMeasure P')
        (Y : ℕ → Ω' → ℝ) (Y₀ : Ω' → ℝ),
        (∀ n, Measurable (Y n)) ∧ Measurable Y₀ ∧
        (∀ n, IdentDistrib (Y n) (X n) P' P₀) ∧
        IdentDistrib Y₀ X₀ P' P₀ ∧
        ∀ᵐ ω ∂P', Tendsto (fun n ↦ Y n ω) atTop (𝓝 (Y₀ ω))) ∧
      (∀ ω : ℝ, ¬ ∃ L : ℝ, Tendsto (fun n ↦ X n ω) atTop (𝓝 L)) ∧
      ¬ ∃ Z : ℝ → ℝ, ∀ᵐ ω ∂P₀, Tendsto (fun n ↦ X n ω) atTop (𝓝 (Z ω)) := by
  let P₀ : Measure ℝ := volume.restrict (Ioo (0 : ℝ) 1)
  have hP₀ : IsProbabilityMeasure P₀ := ⟨by simp [P₀]⟩
  let X₀ : ℝ → ℝ := fun ω ↦ if ω < 1 / 2 then 1 else -1
  let X : ℕ → ℝ → ℝ := fun n ω ↦ if Even n then X₀ ω else -X₀ ω
  obtain ⟨hXm, hX₀m, htdist, hskor, hdiv, hnot_ae⟩ :=
    tendstoInDistribution_altRademacher_not_ae_tendsto_and_skorokhod P₀ rfl
      X₀ (fun _ ↦ rfl) X (fun _ _ ↦ rfl)
  exact ⟨P₀, hP₀, X, X₀, rfl, fun _ ↦ rfl, fun _ _ ↦ rfl,
    hXm, hX₀m, htdist, hskor, hdiv, hnot_ae⟩

/-- **Necessity of weak convergence in Skorokhod's theorem.** For the alternating sequence of Dirac
probability measures `μs n = if Even n then δ₀ else δ₁` on `ℝ`, `μs` does not converge weakly and
there exist no probability space `(Ω', mΩ', P')` and measurable random variables `Y : ℕ → Ω' → ℝ`
and `Y₀ : Ω' → ℝ` with laws `P'.map (Y n) = μs n` converging almost surely. -/
theorem not_exists_ae_tendsto_coupling_of_alternating_dirac.{u}
    (μs : ℕ → ProbabilityMeasure ℝ)
    (hμs : ∀ n, (μs n : Measure ℝ) = if Even n then Measure.dirac 0 else Measure.dirac 1) :
    (¬ ∃ μ : ProbabilityMeasure ℝ, Tendsto μs atTop (𝓝 μ)) ∧
    ¬ ∃ (Ω' : Type u) (_ : MeasurableSpace Ω') (P' : Measure Ω') (_ : IsProbabilityMeasure P')
      (Y : ℕ → Ω' → ℝ) (Y₀ : Ω' → ℝ),
      (∀ n, Measurable (Y n)) ∧ Measurable Y₀ ∧
      (∀ n, P'.map (Y n) = (μs n : Measure ℝ)) ∧
      ∀ᵐ ω ∂P', Tendsto (fun n ↦ Y n ω) atTop (𝓝 (Y₀ ω)) := by
  have hnot_weak : ¬ ∃ μ : ProbabilityMeasure ℝ, Tendsto μs atTop (𝓝 μ) := by
    rintro ⟨μ, hμ⟩
    let δ₀ : ProbabilityMeasure ℝ := (Measure.dirac 0).toProbabilityMeasure
    let δ₁ : ProbabilityMeasure ℝ := (Measure.dirac 1).toProbabilityMeasure
    have heq : δ₀ = δ₁ :=
      eq_of_tendsto_even_odd (α := ProbabilityMeasure ℝ) hμ
        (fun k ↦ ProbabilityMeasure.toMeasure_injective (by simp [δ₀, hμs (2 * k)]))
        (fun k ↦ ProbabilityMeasure.toMeasure_injective (by
          have hnot : ¬ Even (2 * k + 1) := by simp
          simp [δ₁, hμs (2 * k + 1), hnot]))
    have hm : (Measure.dirac (0 : ℝ)) {(0 : ℝ)} = (Measure.dirac (1 : ℝ)) {(0 : ℝ)} :=
      congrArg (fun ν : ProbabilityMeasure ℝ ↦ (ν : Measure ℝ) {(0 : ℝ)}) heq
    simp at hm
  refine ⟨hnot_weak, ?_⟩
  rintro ⟨Ω', _, P', hP', Y, Y₀, hYm, hY₀m, hmap, hae⟩
  have htdist : TendstoInDistribution Y atTop Y₀ (fun _ ↦ P') P' :=
    tendstoInDistribution_of_ae_tendsto (fun n ↦ (hYm n).aemeasurable) hY₀m.aemeasurable hae
  apply hnot_weak
  refine ⟨⟨P'.map Y₀, (Measure.isProbabilityMeasure_map_iff hY₀m.aemeasurable).2 hP'⟩, ?_⟩
  exact htdist.tendsto.congr (fun n ↦ ProbabilityMeasure.toMeasure_injective (by simp [hmap n]))

end ProbabilityTheory
