module

public import PaperLib.MeasureTheory.Measure.PolishVagueMeasure
public import PaperLib.Probability.RandomMeasure.VagueConvergence
public import Mathlib.MeasureTheory.Measure.ProbabilityMeasure
public import Mathlib.MeasureTheory.Measure.Tight
public import Mathlib.Topology.MetricSpace.Polish
public import TauCeti.MeasureTheory.Measure.IntegerValued.Basic

import Mathlib.MeasureTheory.Function.Floor
import Mathlib.MeasureTheory.Measure.Prokhorov
import Mathlib.Topology.Compactification.OnePoint.Basic
import Mathlib.Topology.Metrizable.Urysohn
import TauCeti.MeasureTheory.Measure.Measurability

/-!
# Space of Locally Finite Counting Measures and Vague Convergence

This module establishes the vague closedness and Giry measurability of the subset of
integer-valued measures in `MeasureTheory.LocallyFiniteMeasure X` on locally compact
second-countable Hausdorff (LCSC) Borel spaces, and constructs the canonical Polish Borel carrier
`MeasureTheory.CountingMeasure X` of locally finite integer-valued measures (counting measures
allowing multiplicities) under standard Lean axioms.

## Main declarations

* `MeasureTheory.LocallyFiniteMeasure.isClosed_setOf_isIntegerValued`,
  `MeasureTheory.LocallyFiniteMeasure.measurableSet_isIntegerValued`,
  `MeasureTheory.measurableSet_isLocallyFiniteMeasure_and_isIntegerValued`: vague closedness of
  integer-valued locally finite measures and Giry measurability of locally finite integer-valued
  measures.
* `MeasureTheory.CountingMeasure`, `MeasureTheory.CountingMeasure.toLocallyFiniteMeasure`,
  `MeasureTheory.CountingMeasure.toMeasure`, `MeasureTheory.CountingMeasure.mkOfMeasure`,
  `MeasureTheory.CountingMeasure.ofMeasure`, `MeasureTheory.CountingMeasure.dirac`,
  `MeasureTheory.CountingMeasure.restrict`, `MeasureTheory.CountingMeasure.countNat`,
  `MeasureTheory.CountingMeasure.mapHomeomorph`, `MeasureTheory.CountingMeasure.shift`:
  bundled locally finite integer-valued measures with monoid structure, restriction, integer set
  counts, homeomorphic pushforwards, and group shifts.
* `MeasureTheory.CountingMeasure.instTopologicalSpace`,
  `MeasureTheory.CountingMeasure.isClosedEmbedding_toLocallyFiniteMeasure`,
  `MeasureTheory.CountingMeasure.instPolishSpace`,
  `MeasureTheory.CountingMeasure.instMeasurableSpace`,
  `MeasureTheory.CountingMeasure.borel_eq_comap_toMeasure`,
  `MeasureTheory.CountingMeasure.measurable_ofMeasure`,
  `MeasureTheory.CountingMeasure.measurable_restrict`,
  `MeasureTheory.CountingMeasure.measurable_countNat`:
  vague Polish topology and Borel–Giry measurable structure on `CountingMeasure X`.
* `MeasureTheory.CountingMeasure.isCompact_closure_setOf_forall_measure_le`,
  `ProbabilityTheory.isTightMeasureSet_of_forall_lintegral_compact_le`,
  `ProbabilityTheory.isCompact_closure_of_forall_lintegral_compact_le`,
  `ProbabilityTheory.probabilityMeasure_eq_iff_forall_laplace_compactlySupported`,
  `ProbabilityTheory.tendsto_probabilityMeasure_iff_forall_laplace_compactlySupported`:
  vague relative compactness, Prokhorov tightness from bounded expected compact masses, and
  Kallenberg's Laplace uniqueness and convergence criteria on `CountingMeasure X`.
* `MeasureTheory.CountingMeasure.tendsto_dirac_neg_inv_add_dirac_inv_two_nsmul_dirac_zero`,
  `MeasureTheory.LocallyFiniteMeasure.not_isIntegerValued_one_half_smul_dirac_zero`:
  concrete vague multiplicity-coalescence and fractional-atom separation witnesses on `ℝ`.

## References

* Yan Ru Pei, *Uniform displacement bounds and Gibbs limits for periodic one-dimensional Riesz
  gases*, arXiv:2609.28503 (2026) (source licensed under CC BY 4.0).
-/

public section

noncomputable section

open Filter Finset Function MeasureTheory ProbabilityTheory Set Topology TopologicalSpace
open scoped BigOperators CompactlySupported ENNReal NNReal Topology

namespace MeasureTheory

namespace LocallyFiniteMeasure

/-! ### Continuous addition and homeomorphic pushforward on `LocallyFiniteMeasure` -/

section General

variable {X Y : Type*} [TopologicalSpace X] [MeasurableSpace X]
  [TopologicalSpace Y] [MeasurableSpace Y]

/-- Addition on `LocallyFiniteMeasure X` is jointly continuous in the vague topology when open
sets of `X` are measurable. -/
instance instContinuousAdd [OpensMeasurableSpace X] :
    ContinuousAdd (LocallyFiniteMeasure X) where
  continuous_add := by
    rw [continuous_iff_continuousAt]
    intro p
    rw [ContinuousAt, tendsto_iff_forall_integral_tendsto]
    intro f
    have heq (q : LocallyFiniteMeasure X × LocallyFiniteMeasure X) :
        ∫ x, f x ∂((q.1 + q.2 : LocallyFiniteMeasure X) : Measure X) =
          ∫ x, f x ∂(q.1 : Measure X) + ∫ x, f x ∂(q.2 : Measure X) := by
      rw [toMeasure_add, integral_add_measure f.integrable f.integrable]
    simp_rw [heq]
    exact (((continuous_integral f).comp continuous_fst).add
      ((continuous_integral f).comp continuous_snd)).continuousAt

private lemma isLocallyFiniteMeasure_map_homeomorph [BorelSpace X] [BorelSpace Y]
    (μ : Measure X) [IsLocallyFiniteMeasure μ] (e : X ≃ₜ Y) :
    IsLocallyFiniteMeasure (μ.map e) := by
  refine ⟨fun y ↦ ?_⟩
  obtain ⟨U, hU, hfin⟩ := μ.finiteAt_nhds (e.symm y)
  let M : Set X := toMeasurable μ U
  have hM_meas : MeasurableSet M := measurableSet_toMeasurable μ U
  have hpre_meas : MeasurableSet (e.symm ⁻¹' M) := e.symm.continuous.measurable hM_meas
  have hpre_nhds : e.symm ⁻¹' M ∈ 𝓝 y :=
    Filter.mem_of_superset (e.symm.continuous.continuousAt hU)
      (preimage_mono (subset_toMeasurable μ U))
  refine ⟨e.symm ⁻¹' M, hpre_nhds, ?_⟩
  rw [Measure.map_apply e.continuous.measurable hpre_meas]
  have hcomp : e ⁻¹' (e.symm ⁻¹' M) = M := by
    ext x; simp
  rwa [hcomp, measure_toMeasurable]

private def compHomeomorphCc (f : C_c(Y, ℝ)) (e : X ≃ₜ Y) : C_c(X, ℝ) :=
  ⟨f.toContinuousMap.comp ⟨e, e.continuous⟩, f.hasCompactSupport.comp_homeomorph e⟩

private def mapLocallyFiniteMeasure [BorelSpace X] [BorelSpace Y] (e : X ≃ₜ Y)
    (μ : LocallyFiniteMeasure X) : LocallyFiniteMeasure Y :=
  ⟨(μ : Measure X).map e, isLocallyFiniteMeasure_map_homeomorph (μ : Measure X) e⟩

private lemma toMeasure_mapLocallyFiniteMeasure [BorelSpace X] [BorelSpace Y] (e : X ≃ₜ Y)
    (μ : LocallyFiniteMeasure X) :
    (mapLocallyFiniteMeasure e μ : Measure Y) = (μ : Measure X).map e := rfl

/-- Pushforward of locally finite measures along a homeomorphism `e : X ≃ₜ Y` between Borel spaces
is a homeomorphism in the vague topology. -/
def mapHomeomorph [BorelSpace X] [BorelSpace Y] (e : X ≃ₜ Y) :
    LocallyFiniteMeasure X ≃ₜ LocallyFiniteMeasure Y where
  toFun := mapLocallyFiniteMeasure e
  invFun := mapLocallyFiniteMeasure e.symm
  left_inv μ := by
    ext s hs
    rw [toMeasure_mapLocallyFiniteMeasure, toMeasure_mapLocallyFiniteMeasure,
      Measure.map_map e.symm.continuous.measurable e.continuous.measurable]
    have hid : (e.symm ∘ e : X → X) = id := funext e.left_inv
    rw [hid, Measure.map_id]
  right_inv ν := by
    ext s hs
    rw [toMeasure_mapLocallyFiniteMeasure, toMeasure_mapLocallyFiniteMeasure,
      Measure.map_map e.continuous.measurable e.symm.continuous.measurable]
    have hid : (e ∘ e.symm : Y → Y) = id := funext e.right_inv
    rw [hid, Measure.map_id]
  continuous_toFun := by
    rw [continuous_iff_continuousAt]
    intro μ
    rw [ContinuousAt, tendsto_iff_forall_integral_tendsto]
    intro f
    have heq (ν : LocallyFiniteMeasure X) :
        ∫ y, f y ∂((ν : Measure X).map e) = ∫ x, compHomeomorphCc f e x ∂(ν : Measure X) :=
      integral_map e.continuous.measurable.aemeasurable f.continuous.aestronglyMeasurable
    simp_rw [toMeasure_mapLocallyFiniteMeasure, heq]
    exact (continuous_integral (compHomeomorphCc f e)).continuousAt
  continuous_invFun := by
    rw [continuous_iff_continuousAt]
    intro ν
    rw [ContinuousAt, tendsto_iff_forall_integral_tendsto]
    intro f
    have heq (η : LocallyFiniteMeasure Y) :
        ∫ x, f x ∂((η : Measure Y).map e.symm) =
          ∫ y, compHomeomorphCc f e.symm y ∂(η : Measure Y) :=
      integral_map e.symm.continuous.measurable.aemeasurable f.continuous.aestronglyMeasurable
    simp_rw [toMeasure_mapLocallyFiniteMeasure, heq]
    exact (continuous_integral (compHomeomorphCc f e.symm)).continuousAt

@[simp, norm_cast, grind =]
theorem toMeasure_mapHomeomorph [BorelSpace X] [BorelSpace Y] (e : X ≃ₜ Y)
    (μ : LocallyFiniteMeasure X) :
    ((mapHomeomorph e μ : LocallyFiniteMeasure Y) : Measure Y) = (μ : Measure X).map e := by rfl

end General

/-! ### Vague closedness of integer-valued measures on LCSC spaces -/

section LCSC

variable {X : Type*} [TopologicalSpace X] [SecondCountableTopology X]
  [LocallyCompactSpace X] [T2Space X] [MeasurableSpace X] [BorelSpace X]

private lemma frontier_biInter_subset {α ι : Type*} [TopologicalSpace α]
    (F : Finset ι) (B : ι → Set α) :
    frontier (⋂ j ∈ F, B j) ⊆ ⋃ j ∈ F, frontier (B j) := by
  classical
  induction F using Finset.induction_on with
  | empty => simp
  | insert a s ha ih =>
    simp only [Finset.mem_insert, iInter_iInter_eq_or_left, iUnion_iUnion_eq_or_left]
    exact (frontier_inter_subset _ _).trans
      (union_subset_union inter_subset_left (inter_subset_right.trans ih))

private lemma exists_natCast_of_tendsto_measure_of_isIntegerValued
    {μs : ℕ → LocallyFiniteMeasure X} {μ : LocallyFiniteMeasure X}
    (hμs : ∀ k, (μs k : Measure X).IsIntegerValued)
    (hlim : Tendsto μs atTop (𝓝 μ)) {A : Set X}
    (hA_meas : MeasurableSet A) (hA_comp : IsCompact (closure A))
    (hA_fr : (μ : Measure X) (frontier A) = 0) :
    ∃ n : ℕ, (μ : Measure X) A = n := by
  have htend : Tendsto (fun k ↦ (μs k : Measure X) A) atTop (𝓝 ((μ : Measure X) A)) :=
    Measure.tendsto_measure_of_null_frontier_of_tendsto_integral_compactlySupported
      (tendsto_iff_forall_integral_tendsto.mp hlim) hA_meas hA_comp hA_fr
  have hfin : (μ : Measure X) A < ∞ :=
    (measure_mono subset_closure).trans_lt hA_comp.measure_lt_top
  have hev_lt : ∀ᶠ k in atTop, (μs k : Measure X) A < ∞ := htend.eventually (gt_mem_nhds hfin)
  have htendR : Tendsto (fun k ↦ ((μs k : Measure X) A).toReal) atTop
      (𝓝 (((μ : Measure X) A).toReal)) :=
    (ENNReal.continuousAt_toReal hfin.ne).tendsto.comp htend
  have hnat_ev : ∀ᶠ k in atTop, ∃ n : ℕ, ((μs k : Measure X) A).toReal = (n : ℝ) := by
    filter_upwards [hev_lt] with k hk
    obtain ⟨n, hn⟩ := (hμs k).exists_eq_natCast hA_meas hk
    exact ⟨n, by simp [hn]⟩
  have hclose : ∀ᶠ k in atTop, |((μs k : Measure X) A).toReal - ((μ : Measure X) A).toReal| <
      1 / 4 :=
    (Metric.tendsto_nhds.mp htendR) (1 / 4) (by norm_num)
  obtain ⟨k₀, ⟨n₀, hn₀⟩, hk₀⟩ := (hnat_ev.and hclose).exists
  have heq_ev : ∀ᶠ k in atTop, ((μs k : Measure X) A).toReal = (n₀ : ℝ) := by
    filter_upwards [hnat_ev, hclose] with k ⟨n, hn⟩ hk
    have hdiff : |(n : ℝ) - (n₀ : ℝ)| < 1 / 2 := by
      have h1 := abs_sub_le (((μs k : Measure X) A).toReal) (((μ : Measure X) A).toReal)
        (((μs k₀ : Measure X) A).toReal)
      rw [abs_sub_comm (((μ : Measure X) A).toReal) (((μs k₀ : Measure X) A).toReal)] at h1
      have h2 : |((μs k : Measure X) A).toReal - ((μs k₀ : Measure X) A).toReal| < 1 / 2 := by
        linarith
      simpa only [hn, hn₀] using h2
    have hne : n = n₀ := by
      by_contra h
      have h1 : (1 : ℝ) ≤ |(n : ℝ) - (n₀ : ℝ)| := by
        rcases lt_or_gt_of_ne h with hlt | hgt
        · have : (n : ℝ) + 1 ≤ (n₀ : ℝ) := by exact_mod_cast hlt
          rw [abs_of_neg (by linarith)]; linarith
        · have : (n₀ : ℝ) + 1 ≤ (n : ℝ) := by exact_mod_cast hgt
          rw [abs_of_pos (by linarith)]; linarith
      linarith
    rw [hn, hne]
  have hR : ((μ : Measure X) A).toReal = (n₀ : ℝ) :=
    tendsto_nhds_unique htendR (tendsto_const_nhds.congr' (heq_ev.mono fun _ h ↦ h.symm))
  exact ⟨n₀, by rw [← ENNReal.ofReal_toReal hfin.ne, hR, ENNReal.ofReal_natCast]⟩

omit [SecondCountableTopology X] [LocallyCompactSpace X] [T2Space X] in
private lemma borel_eq_generateFrom_finset_biInter {B : ℕ → Set X}
    (hB_open : ∀ j, IsOpen (B j))
    (hB_basis : ∀ {x : X} {U : Set X}, x ∈ U → IsOpen U → ∃ j : ℕ, x ∈ B j ∧ B j ⊆ U) :
    ‹MeasurableSpace X› =
      MeasurableSpace.generateFrom
        {A : Set X | ∃ F : Finset ℕ, F.Nonempty ∧ A = ⋂ j ∈ F, B j} := by
  let P : Set (Set X) := {A | ∃ F : Finset ℕ, F.Nonempty ∧ A = ⋂ j ∈ F, B j}
  have hB_mem_P (j : ℕ) : B j ∈ P := ⟨{j}, singleton_nonempty j, by simp⟩
  refine le_antisymm ?_ (MeasurableSpace.generateFrom_le fun A hA ↦ by
    obtain ⟨F, -, rfl⟩ := hA
    exact (isOpen_biInter_finset fun j _ ↦ hB_open j).measurableSet)
  rw [BorelSpace.measurable_eq (α := X), borel]
  refine MeasurableSpace.generateFrom_le fun U hU ↦ ?_
  have hU_eq : U = ⋃ (j : ℕ) (_ : B j ⊆ U), B j := by
    ext x
    simp only [mem_iUnion, exists_prop]
    exact ⟨fun hx ↦ let ⟨j, hxj, hjU⟩ := hB_basis hx hU; ⟨j, hjU, hxj⟩,
      fun ⟨_, hjU, hxj⟩ ↦ hjU hxj⟩
  rw [hU_eq]
  exact MeasurableSet.iUnion fun j ↦ MeasurableSet.iUnion fun _ ↦
    MeasurableSpace.measurableSet_generateFrom (hB_mem_P j)

/-- **Vague closedness of integer-valued measures**: on an LCSC Hausdorff Borel space `X`, the set
`{μ : LocallyFiniteMeasure X | (μ : Measure X).IsIntegerValued}` is closed in the vague
topology. -/
theorem isClosed_setOf_isIntegerValued :
    IsClosed {μ : LocallyFiniteMeasure X | (μ : Measure X).IsIntegerValued} := by
  classical
  rcases isEmpty_or_nonempty X with hX | hX
  · suffices {μ : LocallyFiniteMeasure X | (μ : Measure X).IsIntegerValued} = Set.univ by
      rw [this]; exact isClosed_univ
    ext μ
    simp [Subsingleton.elim (μ : Measure X) 0]
  rw [← isSeqClosed_iff_isClosed]
  intro μs μ hμs hlim
  let _ : MetricSpace X := TopologicalSpace.metrizableSpaceMetric X
  obtain ⟨d, hd⟩ := TopologicalSpace.exists_dense_seq X
  have hrad (i m : ℕ) : ∃ r ∈ Set.Ioo (1 / (m + 2 : ℝ)) (1 / (m + 1 : ℝ)),
      (μ : Measure X) (frontier (Metric.ball (d i) r)) = 0 := by
    have hab : (1 / (m + 2 : ℝ)) < 1 / (m + 1 : ℝ) :=
      one_div_lt_one_div_of_lt (by positivity) (by linarith)
    obtain ⟨r, hr, hfr⟩ := Measure.exists_forall_null_frontier_thickening (μ : Measure X)
      (fun _ : Unit ↦ ({d i} : Set X)) hab
    refine ⟨r, hr, ?_⟩
    simpa only [Metric.thickening_singleton] using hfr ()
  choose r hr_mem hr_fr using hrad
  let rawBall : ℕ × ℕ → Set X := fun p ↦ Metric.ball (d p.1) (r p.1 p.2)
  let good : Set (ℕ × ℕ) := {p | IsCompact (closure (rawBall p))}
  have hbasis_good : ∀ {x : X} {U : Set X}, x ∈ U → IsOpen U →
      ∃ p ∈ good, x ∈ rawBall p ∧ rawBall p ⊆ U := by
    intro x U hx hU
    obtain ⟨K, hKc, hKnhds⟩ := exists_compact_mem_nhds x
    obtain ⟨δ₁, hδ₁, hsubK⟩ := Metric.mem_nhds_iff.mp hKnhds
    obtain ⟨δ₂, hδ₂, hsubU⟩ := Metric.isOpen_iff.mp hU x hx
    let δ : ℝ := min δ₁ δ₂
    have hδ : 0 < δ := lt_min hδ₁ hδ₂
    obtain ⟨m, hm⟩ := exists_nat_one_div_lt (show 0 < δ / 3 by positivity)
    obtain ⟨i, hi⟩ := Metric.denseRange_iff.mp hd x (1 / (m + 2 : ℝ)) (by positivity)
    have hx_in : x ∈ rawBall (i, m) :=
      Metric.mem_ball.mpr (hi.trans (hr_mem i m).1)
    have hcl_sub : closure (rawBall (i, m)) ⊆ Metric.ball x δ := by
      refine Metric.closure_ball_subset_closedBall.trans fun y hy ↦ ?_
      rw [Metric.mem_closedBall] at hy
      rw [Metric.mem_ball]
      have h1 : r i m < 1 / (m + 1 : ℝ) := (hr_mem i m).2
      have h2 : 1 / (m + 2 : ℝ) < 1 / (m + 1 : ℝ) :=
        one_div_lt_one_div_of_lt (by positivity) (by linarith)
      calc dist y x ≤ dist y (d i) + dist (d i) x := dist_triangle y (d i) x
        _ ≤ r i m + dist x (d i) := by rw [dist_comm (d i) x]; linarith
        _ < 1 / (m + 1 : ℝ) + 1 / (m + 1 : ℝ) := by linarith
        _ < δ / 3 + δ / 3 := by linarith
        _ < δ := by linarith
    have hp_good : (i, m) ∈ good :=
      hKc.of_isClosed_subset isClosed_closure
        (hcl_sub.trans ((Metric.ball_subset_ball (min_le_left _ _)).trans hsubK))
    exact ⟨(i, m), hp_good, hx_in, subset_closure.trans
      (hcl_sub.trans ((Metric.ball_subset_ball (min_le_right _ _)).trans hsubU))⟩
  obtain ⟨x₀⟩ := hX
  obtain ⟨p₀, hp₀_good, -, -⟩ := hbasis_good (mem_univ x₀) isOpen_univ
  let e : ℕ ≃ ℕ × ℕ := Nat.pairEquiv.symm
  let B : ℕ → Set X := fun j ↦ if e j ∈ good then rawBall (e j) else rawBall p₀
  have hB_open (j : ℕ) : IsOpen (B j) := by
    dsimp only [B]; split_ifs <;> exact Metric.isOpen_ball
  have hB_comp (j : ℕ) : IsCompact (closure (B j)) := by
    dsimp only [B]; split_ifs with hj
    · exact hj
    · exact hp₀_good
  have hB_fr (j : ℕ) : (μ : Measure X) (frontier (B j)) = 0 := by
    dsimp only [B]; split_ifs <;> exact hr_fr _ _
  have hB_basis : ∀ {x : X} {U : Set X}, x ∈ U → IsOpen U → ∃ j : ℕ, x ∈ B j ∧ B j ⊆ U := by
    intro x U hx hU
    obtain ⟨p, hp_good, hxp, hpU⟩ := hbasis_good hx hU
    refine ⟨e.symm p, ?_⟩
    have heq : B (e.symm p) = rawBall p := by simp [B, hp_good]
    rw [heq]
    exact ⟨hxp, hpU⟩
  have hB_cover : (⋃ j : ℕ, B j) = Set.univ := by
    refine Set.eq_univ_iff_forall.mpr fun x ↦ ?_
    obtain ⟨j, hxj, -⟩ := hB_basis (mem_univ x) isOpen_univ
    exact mem_iUnion.mpr ⟨j, hxj⟩
  let P : Set (Set X) := {A | ∃ F : Finset ℕ, F.Nonempty ∧ A = ⋂ j ∈ F, B j}
  have hB_mem_P (j : ℕ) : B j ∈ P := ⟨{j}, singleton_nonempty j, by simp⟩
  have hP_open {A : Set X} (hA : A ∈ P) : IsOpen A := by
    obtain ⟨F, -, rfl⟩ := hA
    exact isOpen_biInter_finset fun j _ ↦ hB_open j
  have hP_pi : IsPiSystem P := by
    rintro A₁ ⟨F₁, hF₁, rfl⟩ A₂ ⟨F₂, hF₂, rfl⟩ -
    refine ⟨F₁ ∪ F₂, hF₁.mono subset_union_left, ?_⟩
    ext x; simp [or_imp, forall_and]
  have hP_gen : ‹MeasurableSpace X› = MeasurableSpace.generateFrom P :=
    borel_eq_generateFrom_finset_biInter hB_open hB_basis
  have hP_nat {A : Set X} (hA : A ∈ P) : ∃ n : ℕ, (μ : Measure X) A = n := by
    obtain ⟨F, ⟨j₀, hj₀⟩, rfl⟩ := hA
    have hsub : (⋂ j ∈ F, B j) ⊆ B j₀ := biInter_subset_of_mem hj₀
    have hcomp : IsCompact (closure (⋂ j ∈ F, B j)) :=
      (hB_comp j₀).of_isClosed_subset isClosed_closure (closure_mono hsub)
    have hfr : (μ : Measure X) (frontier (⋂ j ∈ F, B j)) = 0 :=
      nonpos_iff_eq_zero.mp ((measure_mono (frontier_biInter_subset F B)).trans
        ((measure_biUnion_finset_le F _).trans (by simp [hB_fr])))
    exact exists_natCast_of_tendsto_measure_of_isIntegerValued hμs hlim
      (isOpen_biInter_finset fun j _ ↦ hB_open j).measurableSet hcomp hfr
  refine Measure.isIntegerValued_of_restrict hB_cover fun j₀ ↦ ?_
  refine Measure.isIntegerValued_of_isPiSystem hP_gen hP_pi (fun A hA ↦ ?_) ?_
  · rw [Measure.restrict_apply (hP_open hA).measurableSet]
    by_cases hne : (A ∩ B j₀).Nonempty
    · exact hP_nat (hP_pi A hA (B j₀) (hB_mem_P j₀) hne)
    · rw [not_nonempty_iff_eq_empty.mp hne, measure_empty]
      exact ⟨0, by simp⟩
  · rw [Measure.restrict_apply_univ]
    exact hP_nat (hB_mem_P j₀)

/-- On an LCSC Hausdorff Borel space `X`,
`{μ : LocallyFiniteMeasure X | (μ : Measure X).IsIntegerValued}` is Borel measurable. -/
theorem measurableSet_isIntegerValued :
    MeasurableSet {μ : LocallyFiniteMeasure X | (μ : Measure X).IsIntegerValued} :=
  isClosed_setOf_isIntegerValued.measurableSet

end LCSC

end LocallyFiniteMeasure

/-- On an LCSC Hausdorff Borel space `X`, the set of locally finite integer-valued measures is
measurable in the Giry σ-algebra on `Measure X`. -/
theorem measurableSet_isLocallyFiniteMeasure_and_isIntegerValued {X : Type*}
    [TopologicalSpace X] [SecondCountableTopology X] [LocallyCompactSpace X] [T2Space X]
    [MeasurableSpace X] [BorelSpace X] :
    MeasurableSet {μ : Measure X | IsLocallyFiniteMeasure μ ∧ μ.IsIntegerValued} := by
  classical
  let π : Measure X → LocallyFiniteMeasure X :=
    fun μ ↦ if h : IsLocallyFiniteMeasure μ then (⟨μ, h⟩ : LocallyFiniteMeasure X) else 0
  have hπ_coe (μ : Measure X) :
      (π μ : Measure X) = if IsLocallyFiniteMeasure μ then μ else 0 := by
    by_cases hlf : IsLocallyFiniteMeasure μ
    · simp only [π, hlf, ↓reduceDIte, ↓reduceIte]; rfl
    · simp only [π, hlf, ↓reduceDIte, ↓reduceIte, LocallyFiniteMeasure.toMeasure_zero]
  have hπ_meas : Measurable π := by
    rw [LocallyFiniteMeasure.measurable_iff_toMeasure]
    simp_rw [hπ_coe]
    exact Measurable.ite measurableSet_isLocallyFiniteMeasure measurable_id measurable_const
  have hset_eq : {μ : Measure X | IsLocallyFiniteMeasure μ ∧ μ.IsIntegerValued} =
      {μ : Measure X | IsLocallyFiniteMeasure μ} ∩
        π ⁻¹' {ν : LocallyFiniteMeasure X | (ν : Measure X).IsIntegerValued} := by
    ext μ
    simp only [Set.mem_inter_iff, Set.mem_ofPred_eq, Set.mem_preimage, hπ_coe]
    split_ifs with hlf
    · simp [hlf]
    · simp [hlf]
  rw [hset_eq]
  exact measurableSet_isLocallyFiniteMeasure.inter
    (LocallyFiniteMeasure.measurableSet_isIntegerValued.preimage hπ_meas)

/-! ### Canonical carrier `CountingMeasure X` and algebraic/structural API -/

section CountingMeasureCarrier

/-- The space of locally finite integer-valued measures (counting measures allowing multiplicities)
on a topological measurable space `X`. -/
def CountingMeasure (X : Type*) [TopologicalSpace X] [MeasurableSpace X] : Type _ :=
  { μ : LocallyFiniteMeasure X // (μ : Measure X).IsIntegerValued }

namespace CountingMeasure

section Basic

variable {X : Type*} [TopologicalSpace X] [MeasurableSpace X]

/-- Inclusion of `CountingMeasure X` into `LocallyFiniteMeasure X`. -/
def toLocallyFiniteMeasure (ω : CountingMeasure X) : LocallyFiniteMeasure X := ω.val

/-- Coercion from `CountingMeasure X` to `Measure X`. -/
@[coe]
def toMeasure (ω : CountingMeasure X) : Measure X := (ω.toLocallyFiniteMeasure : Measure X)

/-- Every counting measure coerces to its underlying `Measure X`. -/
instance instCoeOutMeasure : CoeOut (CountingMeasure X) (Measure X) := ⟨toMeasure⟩

/-- Definitional characterization of `CountingMeasure.toMeasure`. -/
theorem toMeasure_def (ω : CountingMeasure X) :
    ω.toMeasure = (ω.toLocallyFiniteMeasure : Measure X) := by rfl

@[simp, grind =]
theorem coe_toLocallyFiniteMeasure (ω : CountingMeasure X) :
    (ω.toLocallyFiniteMeasure : Measure X) = (ω : Measure X) := by rfl

/-- The underlying measure of a `CountingMeasure X` is locally finite. -/
instance instIsLocallyFiniteMeasure (ω : CountingMeasure X) :
    IsLocallyFiniteMeasure (ω : Measure X) :=
  LocallyFiniteMeasure.instIsLocallyFiniteMeasure ω.toLocallyFiniteMeasure

/-- The underlying measure of a `CountingMeasure X` is integer-valued. -/
@[simp]
theorem isIntegerValued_toMeasure (ω : CountingMeasure X) :
    (ω : Measure X).IsIntegerValued := ω.prop

/-- `toLocallyFiniteMeasure` is injective. -/
theorem toLocallyFiniteMeasure_injective :
    Injective (toLocallyFiniteMeasure (X := X)) := Subtype.coe_injective

/-- Coercion from `CountingMeasure X` to `Measure X` is injective. -/
theorem toMeasure_injective : Injective ((↑) : CountingMeasure X → Measure X) :=
  LocallyFiniteMeasure.toMeasure_injective.comp toLocallyFiniteMeasure_injective

/-- Extensionality for `CountingMeasure X` via equality on measurable sets. -/
@[ext]
theorem ext {ω₁ ω₂ : CountingMeasure X}
    (h : ∀ s : Set X, MeasurableSet s → (ω₁ : Measure X) s = (ω₂ : Measure X) s) :
    ω₁ = ω₂ :=
  toMeasure_injective (Measure.ext h)

/-- Constructor for `CountingMeasure X` from a `Measure X` together with proofs of local finiteness
and integrality. -/
def mkOfMeasure (μ : Measure X) (hlf : IsLocallyFiniteMeasure μ) (hint : μ.IsIntegerValued) :
    CountingMeasure X :=
  ⟨⟨μ, hlf⟩, hint⟩

@[simp, grind =]
theorem toLocallyFiniteMeasure_mkOfMeasure (μ : Measure X) (hlf : IsLocallyFiniteMeasure μ)
    (hint : μ.IsIntegerValued) :
    (mkOfMeasure μ hlf hint).toLocallyFiniteMeasure = ⟨μ, hlf⟩ := by rfl

@[simp, norm_cast, grind =]
theorem toMeasure_mkOfMeasure (μ : Measure X) (hlf : IsLocallyFiniteMeasure μ)
    (hint : μ.IsIntegerValued) :
    ((mkOfMeasure μ hlf hint : CountingMeasure X) : Measure X) = μ := by rfl

/-- The zero counting measure. -/
instance instZero : Zero (CountingMeasure X) :=
  ⟨mkOfMeasure 0 inferInstance Measure.isIntegerValued_zero⟩

/-- Default inhabitant of `CountingMeasure X` is `0`. -/
instance instInhabited : Inhabited (CountingMeasure X) := ⟨0⟩

/-- Superposition (addition) of counting measures. -/
instance instAdd : Add (CountingMeasure X) :=
  ⟨fun ω₁ ω₂ ↦ mkOfMeasure ((ω₁ : Measure X) + (ω₂ : Measure X))
    (by
      rw [← coe_toLocallyFiniteMeasure, ← coe_toLocallyFiniteMeasure,
        ← LocallyFiniteMeasure.toMeasure_add]
      infer_instance)
    (ω₁.isIntegerValued_toMeasure.add ω₂.isIntegerValued_toMeasure)⟩

omit [TopologicalSpace X] in
private lemma isIntegerValued_nsmul (n : ℕ) {μ : Measure X} (hμ : μ.IsIntegerValued) :
    (n • μ).IsIntegerValued := by
  induction n with
  | zero => simp
  | succ k ih =>
    rw [succ_nsmul]
    exact ih.add hμ

/-- Natural-number scalar multiplication on `CountingMeasure X`. -/
instance instSMulNat : SMul ℕ (CountingMeasure X) :=
  ⟨fun n ω ↦ mkOfMeasure (n • (ω : Measure X))
    (by
      rw [← coe_toLocallyFiniteMeasure, ← LocallyFiniteMeasure.toMeasure_nsmul]
      infer_instance)
    (by exact isIntegerValued_nsmul n ω.isIntegerValued_toMeasure)⟩

@[simp, grind =]
theorem toLocallyFiniteMeasure_zero :
    (0 : CountingMeasure X).toLocallyFiniteMeasure = 0 := by rfl

@[simp, norm_cast, grind =]
theorem toMeasure_zero : ((0 : CountingMeasure X) : Measure X) = 0 := by rfl

@[simp, grind =]
theorem toLocallyFiniteMeasure_add (ω₁ ω₂ : CountingMeasure X) :
    (ω₁ + ω₂).toLocallyFiniteMeasure = ω₁.toLocallyFiniteMeasure + ω₂.toLocallyFiniteMeasure := by
  rfl

@[simp, norm_cast, grind =]
theorem toMeasure_add (ω₁ ω₂ : CountingMeasure X) :
    ((ω₁ + ω₂ : CountingMeasure X) : Measure X) = (ω₁ : Measure X) + (ω₂ : Measure X) := by rfl

@[simp, grind =]
theorem toLocallyFiniteMeasure_nsmul (n : ℕ) (ω : CountingMeasure X) :
    (n • ω).toLocallyFiniteMeasure = n • ω.toLocallyFiniteMeasure := by rfl

@[simp, norm_cast, grind =]
theorem toMeasure_nsmul (n : ℕ) (ω : CountingMeasure X) :
    ((n • ω : CountingMeasure X) : Measure X) = n • (ω : Measure X) := by rfl

/-- `CountingMeasure X` forms an additive commutative monoid under measure superposition. -/
instance instAddCommMonoid : AddCommMonoid (CountingMeasure X) :=
  toMeasure_injective.addCommMonoid toMeasure toMeasure_zero toMeasure_add fun ω n ↦
    toMeasure_nsmul n ω

/-- Inclusion into `LocallyFiniteMeasure X` as an additive monoid homomorphism. -/
def toLocallyFiniteMeasureAddMonoidHom : CountingMeasure X →+ LocallyFiniteMeasure X where
  toFun := toLocallyFiniteMeasure
  map_zero' := toLocallyFiniteMeasure_zero
  map_add' := toLocallyFiniteMeasure_add

@[simp, grind =]
theorem toLocallyFiniteMeasureAddMonoidHom_apply (ω : CountingMeasure X) :
    toLocallyFiniteMeasureAddMonoidHom ω = ω.toLocallyFiniteMeasure := by rfl

/-- Coercion to `Measure X` as an additive monoid homomorphism. -/
def toMeasureAddMonoidHom : CountingMeasure X →+ Measure X where
  toFun := toMeasure
  map_zero' := toMeasure_zero
  map_add' := toMeasure_add

@[simp, grind =]
theorem toMeasureAddMonoidHom_apply (ω : CountingMeasure X) :
    toMeasureAddMonoidHom ω = (ω : Measure X) := by rfl

@[simp, grind =]
theorem toLocallyFiniteMeasure_sum {ι : Type*} (s : Finset ι) (ω : ι → CountingMeasure X) :
    (∑ i ∈ s, ω i).toLocallyFiniteMeasure = ∑ i ∈ s, (ω i).toLocallyFiniteMeasure :=
  map_sum toLocallyFiniteMeasureAddMonoidHom ω s

@[simp, norm_cast, grind =]
theorem toMeasure_sum {ι : Type*} (s : Finset ι) (ω : ι → CountingMeasure X) :
    ((∑ i ∈ s, ω i : CountingMeasure X) : Measure X) = ∑ i ∈ s, (ω i : Measure X) :=
  map_sum toMeasureAddMonoidHom ω s

/-- Total projection from `Measure X` to `CountingMeasure X`, preserving locally finite
integer-valued measures and mapping all other measures to `0`. -/
def ofMeasure (μ : Measure X) : CountingMeasure X :=
  @dite _ (IsLocallyFiniteMeasure μ ∧ μ.IsIntegerValued) (Classical.propDecidable _)
    (fun h ↦ mkOfMeasure μ h.1 h.2) (fun _ ↦ 0)

/-- Definitional characterization of `CountingMeasure.ofMeasure`. -/
theorem ofMeasure_def (μ : Measure X)
    [Decidable (IsLocallyFiniteMeasure μ ∧ μ.IsIntegerValued)] :
    ofMeasure μ =
      if h : IsLocallyFiniteMeasure μ ∧ μ.IsIntegerValued then mkOfMeasure μ h.1 h.2 else 0 := by
  by_cases h : IsLocallyFiniteMeasure μ ∧ μ.IsIntegerValued
  · simp [ofMeasure, h]
  · simp [ofMeasure, h]

@[simp]
theorem mkOfMeasure_toMeasure (ω : CountingMeasure X)
    (hlf : IsLocallyFiniteMeasure (ω : Measure X))
    (hint : (ω : Measure X).IsIntegerValued) :
    mkOfMeasure (ω : Measure X) hlf hint = ω := by
  ext s hs; rfl

@[simp]
theorem ofMeasure_of_isIntegerValued {μ : Measure X} [hlf : IsLocallyFiniteMeasure μ]
    (hint : μ.IsIntegerValued) :
    ofMeasure μ = mkOfMeasure μ hlf hint := by
  have h : IsLocallyFiniteMeasure μ ∧ μ.IsIntegerValued := ⟨hlf, hint⟩
  simp [ofMeasure, h]

/-- Coercing `ofMeasure μ` back to `Measure X` recovers `μ` when `μ` is locally finite and
integer-valued. -/
@[norm_cast]
theorem toMeasure_ofMeasure_of_isIntegerValued {μ : Measure X} [IsLocallyFiniteMeasure μ]
    (hint : μ.IsIntegerValued) :
    ((ofMeasure μ : CountingMeasure X) : Measure X) = μ := by
  rw [ofMeasure_of_isIntegerValued hint, toMeasure_mkOfMeasure]

/-- Any measure that is either not locally finite or not integer-valued is sent to `0` by
`ofMeasure`. -/
theorem ofMeasure_eq_zero {μ : Measure X} (h : ¬ (IsLocallyFiniteMeasure μ ∧ μ.IsIntegerValued)) :
    ofMeasure μ = 0 := by
  simp [ofMeasure, h]

/-- Projecting the underlying `Measure X` of a `CountingMeasure X` via `ofMeasure` recovers the
original counting measure. -/
theorem ofMeasure_toMeasure (ω : CountingMeasure X) :
    ofMeasure (ω : Measure X) = ω := by
  simp

/-- Dirac point mass at `x : X` as a `CountingMeasure X`. -/
def dirac (x : X) : CountingMeasure X :=
  mkOfMeasure (Measure.dirac x) inferInstance (Measure.isIntegerValued_dirac x)

/-- Definitional characterization of `CountingMeasure.dirac`. -/
theorem dirac_def (x : X) :
    dirac x = mkOfMeasure (Measure.dirac x) inferInstance (Measure.isIntegerValued_dirac x) := by
  rfl

@[simp, grind =]
theorem toLocallyFiniteMeasure_dirac (x : X) :
    (dirac x).toLocallyFiniteMeasure = LocallyFiniteMeasure.dirac x := by rfl

@[simp, norm_cast, grind =]
theorem toMeasure_dirac (x : X) :
    ((dirac x : CountingMeasure X) : Measure X) = Measure.dirac x := by rfl

/-- Restriction of a counting measure `ω` to an arbitrary subset `A : Set X`. -/
def restrict (ω : CountingMeasure X) (A : Set X) : CountingMeasure X :=
  mkOfMeasure ((ω : Measure X).restrict A) inferInstance ω.isIntegerValued_toMeasure.restrict

/-- Definitional characterization of `CountingMeasure.restrict`. -/
theorem restrict_def (ω : CountingMeasure X) (A : Set X) :
    ω.restrict A =
      mkOfMeasure ((ω : Measure X).restrict A) inferInstance
        ω.isIntegerValued_toMeasure.restrict := by rfl

@[simp, norm_cast, grind =]
theorem toMeasure_restrict (ω : CountingMeasure X) (A : Set X) :
    ((ω.restrict A : CountingMeasure X) : Measure X) = (ω : Measure X).restrict A := by rfl

@[simp]
theorem restrict_univ (ω : CountingMeasure X) : ω.restrict Set.univ = ω := by
  ext s hs; simp

@[simp]
theorem restrict_empty (ω : CountingMeasure X) : ω.restrict ∅ = 0 := by
  ext s hs; simp

@[simp]
theorem zero_restrict (A : Set X) : (0 : CountingMeasure X).restrict A = 0 := by
  ext s hs; simp

@[simp]
theorem add_restrict (ω₁ ω₂ : CountingMeasure X) (A : Set X) :
    (ω₁ + ω₂).restrict A = ω₁.restrict A + ω₂.restrict A := by
  ext s hs; simp [Measure.restrict_add]

/-- Iterated restriction of a counting measure along a measurable set `A`. -/
theorem restrict_restrict (ω : CountingMeasure X) {A B : Set X} (hA : MeasurableSet A) :
    (ω.restrict B).restrict A = ω.restrict (A ∩ B) := by
  ext s hs
  simp [Measure.restrict_restrict hA]

/-- Natural-number point count of `ω : CountingMeasure X` in `A : Set X`, defined as
`⌊(ω : Measure X).real A⌋₊` (taking value `0` if `(ω : Measure X) A = ∞`). -/
def countNat (ω : CountingMeasure X) (A : Set X) : ℕ :=
  ⌊(ω : Measure X).real A⌋₊

/-- Definitional characterization of `CountingMeasure.countNat`. -/
theorem countNat_def (ω : CountingMeasure X) (A : Set X) :
    ω.countNat A = ⌊(ω : Measure X).real A⌋₊ := by rfl

@[simp]
theorem countNat_empty (ω : CountingMeasure X) : ω.countNat ∅ = 0 := by
  simp [countNat]

@[simp]
theorem zero_countNat (A : Set X) : (0 : CountingMeasure X).countNat A = 0 := by
  simp [countNat]

/-- On any measurable set `A` of finite mass `(ω : Measure X) A < ∞`, `ω.countNat A` recovers the
exact `ℝ≥0∞`-valued measure `(ω : Measure X) A`. -/
theorem natCast_countNat_eq_measure {ω : CountingMeasure X} {A : Set X}
    (hA : MeasurableSet A) (hfin : (ω : Measure X) A < ∞) :
    ((ω.countNat A : ℕ) : ℝ≥0∞) = (ω : Measure X) A := by
  obtain ⟨n, hn⟩ := ω.isIntegerValued_toMeasure.exists_eq_natCast hA hfin
  have hreal : (ω : Measure X).real A = (n : ℝ) := by simp [Measure.real, hn]
  rw [countNat_def, hreal, Nat.floor_natCast, hn]

/-- On any measurable set `A` of finite mass `(ω : Measure X) A < ∞`, `ω.countNat A` recovers the
real-valued measure `(ω : Measure X).real A`. -/
theorem natCast_countNat_eq_measureReal {ω : CountingMeasure X} {A : Set X}
    (hA : MeasurableSet A) (hfin : (ω : Measure X) A < ∞) :
    ((ω.countNat A : ℕ) : ℝ) = (ω : Measure X).real A := by
  rw [Measure.real, ← natCast_countNat_eq_measure hA hfin, ENNReal.toReal_natCast]

/-- On any measurable relatively compact set `A` (`IsCompact (closure A)`), `ω.countNat A` recovers
the exact `ℝ≥0∞`-valued measure `(ω : Measure X) A`. -/
theorem natCast_countNat_eq_measure_of_isCompact_closure {ω : CountingMeasure X} {A : Set X}
    (hA : MeasurableSet A) (hAc : IsCompact (closure A)) :
    ((ω.countNat A : ℕ) : ℝ≥0∞) = (ω : Measure X) A :=
  natCast_countNat_eq_measure hA ((measure_mono subset_closure).trans_lt hAc.measure_lt_top)

/-- On any measurable relatively compact set `A` (`IsCompact (closure A)`), `ω.countNat A` recovers
the real-valued measure `(ω : Measure X).real A`. -/
theorem natCast_countNat_eq_measureReal_of_isCompact_closure {ω : CountingMeasure X} {A : Set X}
    (hA : MeasurableSet A) (hAc : IsCompact (closure A)) :
    ((ω.countNat A : ℕ) : ℝ) = (ω : Measure X).real A :=
  natCast_countNat_eq_measureReal hA ((measure_mono subset_closure).trans_lt hAc.measure_lt_top)

/-- Finite additivity of `countNat` across superpositions on finite-mass measurable sets. -/
theorem add_countNat {ω₁ ω₂ : CountingMeasure X} {A : Set X}
    (hA : MeasurableSet A) (h₁ : (ω₁ : Measure X) A < ∞) (h₂ : (ω₂ : Measure X) A < ∞) :
    (ω₁ + ω₂).countNat A = ω₁.countNat A + ω₂.countNat A := by
  have h12_fin : ((ω₁ + ω₂ : CountingMeasure X) : Measure X) A < ∞ := by
    rw [toMeasure_add, add_apply]
    exact ENNReal.add_lt_top.mpr ⟨h₁, h₂⟩
  have h1 := natCast_countNat_eq_measure hA h₁
  have h2 := natCast_countNat_eq_measure hA h₂
  have h12 := natCast_countNat_eq_measure hA h12_fin
  have hsum : (((ω₁ + ω₂).countNat A : ℕ) : ℝ≥0∞) =
      ((ω₁.countNat A + ω₂.countNat A : ℕ) : ℝ≥0∞) := by
    rw [h12, toMeasure_add, add_apply, Nat.cast_add, h1, h2]
  exact_mod_cast hsum

end Basic

/-! ### Vague topology, homeomorphic pushforward, shifts, Polish space, and Borel structure -/

section VagueTopology

variable {X Y : Type*} [TopologicalSpace X] [MeasurableSpace X]
  [TopologicalSpace Y] [MeasurableSpace Y]

/-- The vague topology on `CountingMeasure X`, induced from `LocallyFiniteMeasure X`. -/
instance instTopologicalSpace : TopologicalSpace (CountingMeasure X) :=
  TopologicalSpace.induced toLocallyFiniteMeasure inferInstance

/-- `toLocallyFiniteMeasure` is topologically inducing. -/
theorem isInducing_toLocallyFiniteMeasure :
    IsInducing (toLocallyFiniteMeasure (X := X)) := ⟨rfl⟩

/-- `toLocallyFiniteMeasure` is a topological embedding. -/
theorem isEmbedding_toLocallyFiniteMeasure :
    IsEmbedding (toLocallyFiniteMeasure (X := X)) :=
  ⟨isInducing_toLocallyFiniteMeasure, toLocallyFiniteMeasure_injective⟩

/-- `toLocallyFiniteMeasure` is continuous. -/
@[fun_prop]
theorem continuous_toLocallyFiniteMeasure :
    Continuous (toLocallyFiniteMeasure (X := X)) :=
  isInducing_toLocallyFiniteMeasure.continuous

/-- Vague convergence in `CountingMeasure X` is equivalent to convergence of integrals against all
compactly supported continuous real test functions `f : C_c(X, ℝ)`. -/
theorem tendsto_iff_forall_integral_tendsto {ι : Type*} {l : Filter ι}
    {ωs : ι → CountingMeasure X} {ω : CountingMeasure X} :
    Tendsto ωs l (𝓝 ω) ↔
      ∀ f : C_c(X, ℝ), Tendsto (fun i ↦ ∫ x, f x ∂(ωs i : Measure X)) l
        (𝓝 (∫ x, f x ∂(ω : Measure X))) :=
  isInducing_toLocallyFiniteMeasure.tendsto_nhds_iff.trans
    LocallyFiniteMeasure.tendsto_iff_forall_integral_tendsto

/-- For every `f : C_c(X, ℝ)`, `ω ↦ ∫ x, f x ∂ω` is continuous on `CountingMeasure X`. -/
@[fun_prop]
theorem continuous_integral (f : C_c(X, ℝ)) :
    Continuous (fun ω : CountingMeasure X ↦ ∫ x, f x ∂(ω : Measure X)) :=
  (LocallyFiniteMeasure.continuous_integral f).comp continuous_toLocallyFiniteMeasure

/-- For every `f : C_c(X, ℝ)`, the Laplace test functional `ω ↦ exp (- ∫ x, f x ∂ω)` is continuous
on `CountingMeasure X`. -/
@[fun_prop]
theorem continuous_exp_neg_integral (f : C_c(X, ℝ)) :
    Continuous (fun ω : CountingMeasure X ↦ Real.exp (- ∫ x, f x ∂(ω : Measure X))) :=
  (LocallyFiniteMeasure.continuous_exp_neg_integral f).comp continuous_toLocallyFiniteMeasure

/-- Superposition `(· + ·)` on `CountingMeasure X` is jointly continuous in the vague topology
when open sets of `X` are measurable. -/
instance instContinuousAdd [OpensMeasurableSpace X] : ContinuousAdd (CountingMeasure X) where
  continuous_add := by
    rw [isInducing_toLocallyFiniteMeasure.continuous_iff]
    exact (continuous_add (M := LocallyFiniteMeasure X)).comp
      (continuous_toLocallyFiniteMeasure.prodMap continuous_toLocallyFiniteMeasure)

/-- Pushforward of counting measures along a homeomorphism `e : X ≃ₜ Y` between Borel spaces as a
homeomorphism in the vague topology. -/
def mapHomeomorph [BorelSpace X] [BorelSpace Y] (e : X ≃ₜ Y) :
    CountingMeasure X ≃ₜ CountingMeasure Y where
  toFun ω := mkOfMeasure ((ω : Measure X).map e)
    (by
      rw [← coe_toLocallyFiniteMeasure, ← LocallyFiniteMeasure.toMeasure_mapHomeomorph]
      infer_instance)
    ω.isIntegerValued_toMeasure.map
  invFun η := mkOfMeasure ((η : Measure Y).map e.symm)
    (by
      rw [← coe_toLocallyFiniteMeasure, ← LocallyFiniteMeasure.toMeasure_mapHomeomorph]
      infer_instance)
    η.isIntegerValued_toMeasure.map
  left_inv ω := toLocallyFiniteMeasure_injective
    ((LocallyFiniteMeasure.mapHomeomorph e).left_inv ω.toLocallyFiniteMeasure)
  right_inv η := toLocallyFiniteMeasure_injective
    ((LocallyFiniteMeasure.mapHomeomorph e).right_inv η.toLocallyFiniteMeasure)
  continuous_toFun := by
    rw [isInducing_toLocallyFiniteMeasure.continuous_iff]
    exact (LocallyFiniteMeasure.mapHomeomorph e).continuous.comp continuous_toLocallyFiniteMeasure
  continuous_invFun := by
    rw [isInducing_toLocallyFiniteMeasure.continuous_iff]
    exact (LocallyFiniteMeasure.mapHomeomorph e.symm).continuous.comp
      continuous_toLocallyFiniteMeasure

@[simp, grind =]
theorem toLocallyFiniteMeasure_mapHomeomorph [BorelSpace X] [BorelSpace Y] (e : X ≃ₜ Y)
    (ω : CountingMeasure X) :
    (mapHomeomorph e ω).toLocallyFiniteMeasure =
      LocallyFiniteMeasure.mapHomeomorph e ω.toLocallyFiniteMeasure := by rfl

@[simp, norm_cast, grind =]
theorem toMeasure_mapHomeomorph [BorelSpace X] [BorelSpace Y] (e : X ≃ₜ Y)
    (ω : CountingMeasure X) :
    ((mapHomeomorph e ω : CountingMeasure Y) : Measure Y) = (ω : Measure X).map e := by rfl

@[simp]
theorem mapHomeomorph_zero [BorelSpace X] [BorelSpace Y] (e : X ≃ₜ Y) :
    mapHomeomorph e (0 : CountingMeasure X) = 0 := by
  ext s hs; simp

@[simp]
theorem mapHomeomorph_add [BorelSpace X] [BorelSpace Y] (e : X ≃ₜ Y)
    (ω₁ ω₂ : CountingMeasure X) :
    mapHomeomorph e (ω₁ + ω₂) = mapHomeomorph e ω₁ + mapHomeomorph e ω₂ := by
  ext s hs; simp [Measure.map_add _ _ e.continuous.measurable]

@[simp]
theorem mapHomeomorph_dirac [BorelSpace X] [BorelSpace Y] (e : X ≃ₜ Y) (x : X) :
    mapHomeomorph e (dirac x) = dirac (e x) := by
  ext s hs; simp [Measure.map_dirac' e.continuous.measurable]

/-- Right-translation shift `ω ↦ (· + t)_# ω` on `CountingMeasure X` for a Borel space `X` with
continuous group addition. -/
def shift [BorelSpace X] [AddGroup X] [ContinuousAdd X] (t : X) (ω : CountingMeasure X) :
    CountingMeasure X :=
  mapHomeomorph (Homeomorph.addRight t) ω

/-- Definitional characterization of `CountingMeasure.shift`. -/
theorem shift_def [BorelSpace X] [AddGroup X] [ContinuousAdd X] (t : X) (ω : CountingMeasure X) :
    shift t ω = mapHomeomorph (Homeomorph.addRight t) ω := by rfl

@[simp, norm_cast, grind =]
theorem toMeasure_shift [BorelSpace X] [AddGroup X] [ContinuousAdd X]
    (t : X) (ω : CountingMeasure X) :
    ((shift t ω : CountingMeasure X) : Measure X) = (ω : Measure X).map (· + t) := by rfl

@[fun_prop]
theorem continuous_shift [BorelSpace X] [AddGroup X] [ContinuousAdd X] (t : X) :
    Continuous (shift t : CountingMeasure X → CountingMeasure X) :=
  (mapHomeomorph (Homeomorph.addRight t)).continuous

@[simp]
theorem shift_zero_elem [BorelSpace X] [AddGroup X] [ContinuousAdd X] (ω : CountingMeasure X) :
    shift (0 : X) ω = ω := by
  ext s hs; simp

@[simp]
theorem shift_zero [BorelSpace X] [AddGroup X] [ContinuousAdd X] (t : X) :
    shift t (0 : CountingMeasure X) = 0 :=
  mapHomeomorph_zero (Homeomorph.addRight t)

@[simp]
theorem shift_add [BorelSpace X] [AddGroup X] [ContinuousAdd X]
    (t : X) (ω₁ ω₂ : CountingMeasure X) :
    shift t (ω₁ + ω₂) = shift t ω₁ + shift t ω₂ :=
  mapHomeomorph_add (Homeomorph.addRight t) ω₁ ω₂

@[simp]
theorem shift_dirac [BorelSpace X] [AddGroup X] [ContinuousAdd X] (t x : X) :
    shift t (dirac x) = dirac (x + t) :=
  mapHomeomorph_dirac (Homeomorph.addRight t) x

/-- Composition law for translation shifts on `CountingMeasure X`. -/
theorem shift_shift [BorelSpace X] [AddGroup X] [ContinuousAdd X]
    (s t : X) (ω : CountingMeasure X) :
    shift t (shift s ω) = shift (s + t) ω := by
  ext A hA
  simp only [toMeasure_shift]
  rw [Measure.map_map (continuous_add_const t).measurable (continuous_add_const s).measurable]
  have hcomp : ((· + t) ∘ (· + s) : X → X) = (· + (s + t)) := funext fun x ↦ add_assoc x s t
  rw [hcomp]

/-- The Borel measurable space on `CountingMeasure X` associated with the vague topology. -/
instance instMeasurableSpace : MeasurableSpace (CountingMeasure X) :=
  borel (CountingMeasure X)

/-- `CountingMeasure X` is a `BorelSpace` with respect to the vague topology. -/
instance instBorelSpace : BorelSpace (CountingMeasure X) := ⟨rfl⟩

/-- `toLocallyFiniteMeasure` is Borel measurable. -/
@[fun_prop]
theorem measurable_toLocallyFiniteMeasure :
    Measurable (toLocallyFiniteMeasure (X := X)) :=
  continuous_toLocallyFiniteMeasure.measurable

@[fun_prop]
theorem measurable_mapHomeomorph [BorelSpace X] [BorelSpace Y] (e : X ≃ₜ Y) :
    Measurable (mapHomeomorph e : CountingMeasure X → CountingMeasure Y) :=
  (mapHomeomorph e).continuous.measurable

@[fun_prop]
theorem measurable_shift [BorelSpace X] [AddGroup X] [ContinuousAdd X] (t : X) :
    Measurable (shift t : CountingMeasure X → CountingMeasure X) :=
  (continuous_shift t).measurable

/-- Range of `toLocallyFiniteMeasure` is the set of integer-valued locally finite measures. -/
theorem range_toLocallyFiniteMeasure :
    Set.range (toLocallyFiniteMeasure (X := X)) =
      {μ : LocallyFiniteMeasure X | (μ : Measure X).IsIntegerValued} := by
  ext μ
  exact ⟨fun ⟨ω, hω⟩ ↦ hω ▸ ω.isIntegerValued_toMeasure, fun hμ ↦ ⟨⟨μ, hμ⟩, rfl⟩⟩

/-- The vague Borel σ-algebra on `CountingMeasure X` coincides with the pullback of the Borel
σ-algebra on `LocallyFiniteMeasure X`. -/
theorem borel_eq_comap_toLocallyFiniteMeasure :
    borel (CountingMeasure X) =
      MeasurableSpace.comap (toLocallyFiniteMeasure (X := X)) inferInstance := by
  rw [isInducing_toLocallyFiniteMeasure.eq_induced, borel_comap,
    BorelSpace.measurable_eq (α := LocallyFiniteMeasure X)]

/-- A map into `CountingMeasure X` is measurable iff its composition with `toLocallyFiniteMeasure`
is measurable. -/
theorem measurable_iff_toLocallyFiniteMeasure {Ω : Type*} [MeasurableSpace Ω]
    {ξ : Ω → CountingMeasure X} :
    Measurable ξ ↔ Measurable (fun ω ↦ (ξ ω).toLocallyFiniteMeasure) := by
  change @Measurable Ω (CountingMeasure X) _ (borel (CountingMeasure X)) ξ ↔ _
  rw [borel_eq_comap_toLocallyFiniteMeasure, measurable_iff_comap_le, MeasurableSpace.comap_comp]
  exact ⟨fun h ↦ Measurable.of_comap_le h, fun h ↦ h.comap_le⟩

end VagueTopology

section LCSC

variable {X : Type*} [TopologicalSpace X] [SecondCountableTopology X]
  [LocallyCompactSpace X] [T2Space X] [MeasurableSpace X] [BorelSpace X]

/-- On an LCSC Hausdorff Borel space `X`, `toLocallyFiniteMeasure` is a closed topological
embedding. -/
theorem isClosedEmbedding_toLocallyFiniteMeasure :
    IsClosedEmbedding (toLocallyFiniteMeasure (X := X)) := by
  refine ⟨isEmbedding_toLocallyFiniteMeasure, ?_⟩
  rw [range_toLocallyFiniteMeasure]
  exact LocallyFiniteMeasure.isClosed_setOf_isIntegerValued

/-- On an LCSC Hausdorff Borel space `X`, `CountingMeasure X` is Hausdorff. -/
instance instT2Space : T2Space (CountingMeasure X) :=
  isEmbedding_toLocallyFiniteMeasure.t2Space

/-- On an LCSC Hausdorff Borel space `X`, `CountingMeasure X` is second-countable. -/
instance instSecondCountableTopology : SecondCountableTopology (CountingMeasure X) :=
  isInducing_toLocallyFiniteMeasure.secondCountableTopology

/-- On an LCSC Hausdorff Borel space `X`, `CountingMeasure X` is metrizable. -/
instance instMetrizableSpace : MetrizableSpace (CountingMeasure X) :=
  isEmbedding_toLocallyFiniteMeasure.metrizableSpace

omit [MeasurableSpace X] [BorelSpace X] in
private lemma polishSpace_of_lcsc : PolishSpace X := by
  let K : CompactExhaustion X := CompactExhaustion.choice X
  obtain ⟨B, hB_count, -, hB⟩ := exists_countable_basis X
  let B' : Set (Set (OnePoint X)) :=
    (Set.image ((↑) : X → OnePoint X) '' B) ∪
      Set.range fun n : ℕ ↦ ((↑) '' K n : Set (OnePoint X))ᶜ
  have hB'_open : ∀ u ∈ B', IsOpen u := by
    rintro u (⟨s, hsB, rfl⟩ | ⟨n, rfl⟩)
    · exact OnePoint.isOpen_image_coe.mpr (hB.isOpen hsB)
    · exact OnePoint.isOpen_compl_image_coe.mpr ⟨(K.isCompact n).isClosed, K.isCompact n⟩
  have hB'_basis : IsTopologicalBasis B' := by
    refine isTopologicalBasis_of_isOpen_of_nhds hB'_open fun x u hxu hu_open ↦ ?_
    induction x using OnePoint.rec with
    | infty =>
      obtain ⟨n, hn⟩ := K.exists_superset_of_isCompact
        ((OnePoint.isOpen_iff_of_mem hxu).mp hu_open).2
      refine ⟨((↑) '' K n : Set (OnePoint X))ᶜ, Or.inr ⟨n, rfl⟩,
        Set.mem_compl OnePoint.infty_notMem_image_coe, fun z hz ↦ ?_⟩
      induction z using OnePoint.rec with
      | infty => exact hxu
      | coe y => by_contra hyu; exact hz ⟨y, hn hyu, rfl⟩
    | coe y =>
      obtain ⟨s, hsB, hys, hsu⟩ := hB.exists_subset_of_mem_open hxu
        (hu_open.preimage OnePoint.continuous_coe)
      exact ⟨((↑) : X → OnePoint X) '' s, Or.inl ⟨s, hsB, rfl⟩, ⟨y, hys, rfl⟩,
        fun _ ⟨_, hw, hz⟩ ↦ hz ▸ hsu hw⟩
  have _ : SecondCountableTopology (OnePoint X) :=
    hB'_basis.secondCountableTopology ((hB_count.image _).union (Set.countable_range _))
  let _ : MetricSpace (OnePoint X) := TopologicalSpace.metrizableSpaceMetric (OnePoint X)
  have _ : PolishSpace (Set.range ((↑) : X → OnePoint X)) := OnePoint.isOpen_range_coe.polishSpace
  exact OnePoint.isOpenEmbedding_coe.isEmbedding.toHomeomorph.isClosedEmbedding.polishSpace

/-- On an LCSC Hausdorff Borel space `X`, `CountingMeasure X` is a `PolishSpace` in the vague
topology. -/
instance instPolishSpace : PolishSpace (CountingMeasure X) :=
  let _ : PolishSpace X := polishSpace_of_lcsc
  isClosedEmbedding_toLocallyFiniteMeasure.polishSpace

/-- **Borel–Giry identity for `CountingMeasure X`**: on an LCSC Hausdorff Borel space `X`, the
vague Borel σ-algebra on `CountingMeasure X` coincides with the pullback of the Giry σ-algebra on
`Measure X`. -/
theorem borel_eq_comap_toMeasure :
    borel (CountingMeasure X) =
      MeasurableSpace.comap (toMeasure (X := X)) inferInstance := by
  rw [borel_eq_comap_toLocallyFiniteMeasure,
    BorelSpace.measurable_eq (α := LocallyFiniteMeasure X),
    LocallyFiniteMeasure.borel_eq_comap_toMeasure, MeasurableSpace.comap_comp]
  rfl

/-- Coercion `toMeasure : CountingMeasure X → Measure X` is measurable on LCSC Hausdorff Borel
spaces. -/
@[fun_prop]
theorem measurable_toMeasure : Measurable (toMeasure (X := X)) :=
  LocallyFiniteMeasure.measurable_toMeasure.comp measurable_toLocallyFiniteMeasure

/-- A map into `CountingMeasure X` is Borel measurable iff its underlying `Measure X`-valued random
measure is Giry measurable. -/
theorem measurable_iff_toMeasure {Ω : Type*} [MeasurableSpace Ω]
    {ξ : Ω → CountingMeasure X} :
    Measurable ξ ↔ Measurable (fun ω ↦ (ξ ω : Measure X)) :=
  measurable_iff_toLocallyFiniteMeasure.trans LocallyFiniteMeasure.measurable_iff_toMeasure

/-- On an LCSC Hausdorff Borel space `X`, the total projection `ofMeasure : Measure X →
CountingMeasure X` is measurable. -/
@[fun_prop]
theorem measurable_ofMeasure : Measurable (ofMeasure (X := X)) := by
  classical
  rw [measurable_iff_toMeasure]
  have heq : (fun μ : Measure X ↦ (ofMeasure μ : Measure X)) =
      fun μ : Measure X ↦ if IsLocallyFiniteMeasure μ ∧ μ.IsIntegerValued then μ else 0 := by
    ext μ
    by_cases h : IsLocallyFiniteMeasure μ ∧ μ.IsIntegerValued
    · obtain ⟨hlf, hint⟩ := h
      have : IsLocallyFiniteMeasure μ := hlf
      simp [hlf, hint]
    · simp [ofMeasure_eq_zero h, h]
  rw [heq]
  exact Measurable.ite measurableSet_isLocallyFiniteMeasure_and_isIntegerValued
    measurable_id measurable_const

/-- Restriction to a Borel measurable set `A` is measurable on `CountingMeasure X`. -/
@[fun_prop]
theorem measurable_restrict {A : Set X} (hA : MeasurableSet A) :
    Measurable (fun ω : CountingMeasure X ↦ ω.restrict A) := by
  rw [measurable_iff_toMeasure, Measure.measurable_measure]
  intro s hs
  simp_rw [toMeasure_restrict, Measure.restrict_apply hs]
  exact (Measure.measurable_coe (hs.inter hA)).comp measurable_toMeasure

/-- Integer set count `ω ↦ ω.countNat A` is measurable on `CountingMeasure X` for every Borel
measurable set `A : Set X`. -/
@[fun_prop]
theorem measurable_countNat {A : Set X} (hA : MeasurableSet A) :
    Measurable (fun ω : CountingMeasure X ↦ ω.countNat A) := by
  have heq : (fun ω : CountingMeasure X ↦ ω.countNat A) =
      fun ω : CountingMeasure X ↦ ⌊((ω : Measure X) A).toReal⌋₊ := rfl
  rw [heq]
  exact Nat.measurable_floor.comp
    (((Measure.measurable_coe hA).comp measurable_toMeasure).ennreal_toReal)

/-- **Vague relative compactness on `CountingMeasure X`**: for any compact exhaustion `K` of an
LCSC Hausdorff Borel space `X` and bounds `M : ℕ → ℝ≥0`, the vague closure of
`{ω : CountingMeasure X | ∀ m, (ω : Measure X) (K m) ≤ M m}` is compact. -/
theorem isCompact_closure_setOf_forall_measure_le (K : CompactExhaustion X) (M : ℕ → ℝ≥0) :
    IsCompact (closure {ω : CountingMeasure X | ∀ m, (ω : Measure X) (K m) ≤ M m}) := by
  let T : Set (LocallyFiniteMeasure X) :=
    {μ : LocallyFiniteMeasure X | ∀ m, (μ : Measure X) (K m) ≤ M m}
  have hpre_comp : IsCompact (toLocallyFiniteMeasure ⁻¹' closure T) :=
    isClosedEmbedding_toLocallyFiniteMeasure.isCompact_preimage
      (LocallyFiniteMeasure.isCompact_closure_setOf_forall_measure_le K M)
  have hpre_closed : IsClosed (toLocallyFiniteMeasure ⁻¹' closure T) :=
    isClosed_closure.preimage continuous_toLocallyFiniteMeasure
  refine hpre_comp.of_isClosed_subset isClosed_closure (closure_minimal ?_ hpre_closed)
  intro ω hω
  exact subset_closure hω

end LCSC

end CountingMeasure

end CountingMeasureCarrier

end MeasureTheory

/-! ### Tightness and Kallenberg's Laplace characterization on `CountingMeasure X` -/

namespace ProbabilityTheory

section TightnessAndLaplace

variable {X : Type*} [TopologicalSpace X] [SecondCountableTopology X]
  [LocallyCompactSpace X] [T2Space X] [MeasurableSpace X] [BorelSpace X]

/-- **Tightness of random counting measure laws from bounded expected compact masses**: if a family
`S : Set (ProbabilityMeasure (CountingMeasure X))` has uniformly bounded expected mass on every
stage `K m` of a compact exhaustion `K` of `X`, then the underlying set of probability measures is
tight on `CountingMeasure X`. -/
theorem isTightMeasureSet_of_forall_lintegral_compact_le
    (K : CompactExhaustion X) {S : Set (ProbabilityMeasure (CountingMeasure X))}
    (hbdd : ∀ m : ℕ, ∃ C : ℝ, ∀ P ∈ S,
      ∫⁻ ω, (ω : Measure X) (K m) ∂(P : Measure (CountingMeasure X)) ≤ ENNReal.ofReal C) :
    IsTightMeasureSet
      {((P : ProbabilityMeasure (CountingMeasure X)) : Measure (CountingMeasure X)) | P ∈ S} := by
  rw [isTightMeasureSet_iff_exists_isCompact_measure_compl_le]
  intro ε hε
  by_cases hε_top : ε = ∞
  · refine ⟨∅, isCompact_empty, ?_⟩
    rintro - ⟨P, -, rfl⟩; simp [hε_top]
  have hε_pos : 0 < ε.toReal := ENNReal.toReal_pos hε.ne' hε_top
  choose C hC using hbdd
  let c : ℕ → ℝ≥0 := fun m ↦ (max (C m) 0).toNNReal
  let δ : ℕ → ℝ := fun m ↦ ε.toReal / 2 ^ (m + 1)
  have hδ_pos (m : ℕ) : 0 < δ m := by positivity
  let M : ℕ → ℝ≥0 := fun m ↦ ⟨(c m : ℝ) / δ m + 1, by positivity⟩
  let A : Set (CountingMeasure X) :=
    {ω : CountingMeasure X | ∀ m, (ω : Measure X) (K m) ≤ M m}
  refine ⟨closure A, CountingMeasure.isCompact_closure_setOf_forall_measure_le K M, ?_⟩
  rintro - ⟨P, hPS, rfl⟩
  have hcompl_sub : (closure A)ᶜ ⊆
      ⋃ m : ℕ, {ω : CountingMeasure X | (M m : ℝ≥0∞) ≤ (ω : Measure X) (K m)} := by
    intro ω hω
    have hnotA : ω ∉ A := fun h ↦ hω (subset_closure h)
    simp only [A, mem_ofPred_eq, not_forall, not_le] at hnotA
    obtain ⟨m, hm⟩ := hnotA
    exact mem_iUnion.mpr ⟨m, hm.le⟩
  have hterm_le (m : ℕ) :
      (P : Measure (CountingMeasure X))
          {ω : CountingMeasure X | (M m : ℝ≥0∞) ≤ (ω : Measure X) (K m)} ≤
        ENNReal.ofReal (δ m) := by
    have hmeas : AEMeasurable (fun ω : CountingMeasure X ↦ (ω : Measure X) (K m))
        (P : Measure (CountingMeasure X)) :=
      ((Measure.measurable_coe (K.isCompact m).isClosed.measurableSet).comp
        CountingMeasure.measurable_toMeasure).aemeasurable
    have hM_real : (M m : ℝ) = (c m : ℝ) / δ m + 1 := rfl
    have hM_pos : (0 : ℝ) < M m := by rw [hM_real]; positivity
    have hM_ne_zero : (M m : ℝ≥0∞) ≠ 0 := by exact_mod_cast hM_pos.ne'
    have hmarkov := meas_ge_le_lintegral_div hmeas hM_ne_zero ENNReal.coe_ne_top
    have hc_eq : ENNReal.ofReal (C m) ≤ (c m : ℝ≥0∞) := by
      rw [← ENNReal.ofReal_coe_nnreal]
      exact ENNReal.ofReal_le_ofReal
        ((le_max_left (C m) 0).trans (Real.coe_toNNReal _ (le_max_right _ _)).ge)
    have hdiv_le : ((c m : ℝ≥0∞) / (M m : ℝ≥0∞)) ≤ ENNReal.ofReal (δ m) := by
      rw [← ENNReal.ofReal_coe_nnreal, ← ENNReal.ofReal_coe_nnreal,
        ← ENNReal.ofReal_div_of_pos hM_pos]
      refine ENNReal.ofReal_le_ofReal ?_
      rw [div_le_iff₀ hM_pos, hM_real]
      have h1 : δ m * ((c m : ℝ) / δ m + 1) = (c m : ℝ) + δ m := by
        rw [mul_add, mul_div_cancel₀ _ (hδ_pos m).ne', mul_one]
      linarith [hδ_pos m]
    exact hmarkov.trans ((ENNReal.div_le_div_right ((hC m P hPS).trans hc_eq) _).trans hdiv_le)
  calc (P : Measure (CountingMeasure X)) (closure A)ᶜ
      ≤ (P : Measure (CountingMeasure X))
          (⋃ m : ℕ, {ω : CountingMeasure X | (M m : ℝ≥0∞) ≤ (ω : Measure X) (K m)}) :=
        measure_mono hcompl_sub
    _ ≤ ∑' m : ℕ, (P : Measure (CountingMeasure X))
          {ω : CountingMeasure X | (M m : ℝ≥0∞) ≤ (ω : Measure X) (K m)} :=
        measure_iUnion_le _
    _ ≤ ∑' m : ℕ, ENNReal.ofReal (δ m) := tsum_le_tsum hterm_le
    _ = ENNReal.ofReal (∑' m : ℕ, ε.toReal / 2 / 2 ^ m) := by
        have heq (m : ℕ) : δ m = ε.toReal / 2 / 2 ^ m := by
          dsimp only [δ]; rw [pow_succ', div_div]
        simp_rw [heq]
        exact (ENNReal.ofReal_tsum_of_nonneg (fun m ↦ by positivity)
          (summable_geometric_two' ε.toReal)).symm
    _ = ε := by rw [tsum_geometric_two', ENNReal.ofReal_toReal hε_top]

/-- **Prokhorov relative compactness from bounded expected compact masses**: if a family
`S : Set (ProbabilityMeasure (CountingMeasure X))` has uniformly bounded expected mass on every
stage of a compact exhaustion `K` of `X`, then `closure S` is compact in
`ProbabilityMeasure (CountingMeasure X)`. -/
theorem isCompact_closure_of_forall_lintegral_compact_le
    (K : CompactExhaustion X) {S : Set (ProbabilityMeasure (CountingMeasure X))}
    (hbdd : ∀ m : ℕ, ∃ C : ℝ, ∀ P ∈ S,
      ∫⁻ ω, (ω : Measure X) (K m) ∂(P : Measure (CountingMeasure X)) ≤ ENNReal.ofReal C) :
    IsCompact (closure S) :=
  isCompact_closure_of_isTightMeasureSet (isTightMeasureSet_of_forall_lintegral_compact_le K hbdd)

/-- Indexed tightness criterion on `ProbabilityMeasure (CountingMeasure X)` from bounded expected
compact masses. -/
theorem isTightMeasureSet_range_of_forall_lintegral_compact_le
    {ι : Type*} (K : CompactExhaustion X) (Ps : ι → ProbabilityMeasure (CountingMeasure X))
    (hbdd : ∀ m : ℕ, ∃ C : ℝ, ∀ i : ι,
      ∫⁻ ω, (ω : Measure X) (K m) ∂(Ps i : Measure (CountingMeasure X)) ≤ ENNReal.ofReal C) :
    IsTightMeasureSet
      {((P : ProbabilityMeasure (CountingMeasure X)) : Measure (CountingMeasure X)) |
        P ∈ Set.range Ps} := by
  refine isTightMeasureSet_of_forall_lintegral_compact_le K fun m ↦ ?_
  obtain ⟨C, hC⟩ := hbdd m
  refine ⟨C, ?_⟩
  rintro P ⟨i, rfl⟩
  exact hC i

/-- **Laplace uniqueness on `ProbabilityMeasure (CountingMeasure X)`**: on an LCSC Hausdorff Borel
space `X`, two probability laws `P₁` and `P₂` on `CountingMeasure X` are equal if and only if their
Laplace functionals agree on all nonnegative compactly supported continuous functions
`f : C_c(X, ℝ)`. -/
theorem probabilityMeasure_eq_iff_forall_laplace_compactlySupported
    (P₁ P₂ : ProbabilityMeasure (CountingMeasure X)) :
    P₁ = P₂ ↔
      ∀ f : C_c(X, ℝ), (∀ x, 0 ≤ f x) →
        ∫ ω, Real.exp (- ∫ x, f x ∂(ω : Measure X))
            ∂(P₁ : Measure (CountingMeasure X)) =
          ∫ ω, Real.exp (- ∫ x, f x ∂(ω : Measure X))
            ∂(P₂ : Measure (CountingMeasure X)) := by
  have hmap_inj :
      ProbabilityMeasure.map P₁ CountingMeasure.toLocallyFiniteMeasure =
        ProbabilityMeasure.map P₂ CountingMeasure.toLocallyFiniteMeasure ↔ P₁ = P₂ := by
    refine ⟨fun h ↦ ProbabilityMeasure.toMeasure_injective (Measure.ext fun E hE ↦ ?_),
      fun h ↦ h ▸ rfl⟩
    have hE' : MeasurableSet E := hE
    rw [BorelSpace.measurable_eq (α := CountingMeasure X),
      CountingMeasure.borel_eq_comap_toLocallyFiniteMeasure] at hE'
    obtain ⟨F, hF, rfl⟩ := hE'
    have hm := congrArg (fun Q : ProbabilityMeasure (LocallyFiniteMeasure X) ↦
      (Q : Measure (LocallyFiniteMeasure X)) F) h
    simpa only [ProbabilityMeasure.toMeasure_map,
      Measure.map_apply CountingMeasure.measurable_toLocallyFiniteMeasure hF] using hm
  have hP₁_eq : ProbabilityMeasure.map P₁ CountingMeasure.toLocallyFiniteMeasure =
      ProbabilityMeasure.map ⟨(P₁ : Measure (CountingMeasure X)), P₁.prop⟩
        CountingMeasure.toLocallyFiniteMeasure := rfl
  have hP₂_eq : ProbabilityMeasure.map P₂ CountingMeasure.toLocallyFiniteMeasure =
      ProbabilityMeasure.map ⟨(P₂ : Measure (CountingMeasure X)), P₂.prop⟩
        CountingMeasure.toLocallyFiniteMeasure := rfl
  rw [← hmap_inj, hP₁_eq, hP₂_eq]
  exact probabilityMeasure_map_eq_iff_forall_laplace_compactlySupported
    CountingMeasure.measurable_toLocallyFiniteMeasure
    CountingMeasure.measurable_toLocallyFiniteMeasure

/-- **Kallenberg's Laplace convergence theorem on `ProbabilityMeasure (CountingMeasure X)`**: on an
LCSC Hausdorff Borel space `X`, a sequence `Ps : ℕ → ProbabilityMeasure (CountingMeasure X)`
converges weakly to `P : ProbabilityMeasure (CountingMeasure X)` if and only if its Laplace
functionals converge pointwise on all nonnegative `f : C_c(X, ℝ)`. -/
theorem tendsto_probabilityMeasure_iff_forall_laplace_compactlySupported
    {Ps : ℕ → ProbabilityMeasure (CountingMeasure X)}
    {P : ProbabilityMeasure (CountingMeasure X)} :
    Tendsto Ps atTop (𝓝 P) ↔
      ∀ f : C_c(X, ℝ), (∀ x, 0 ≤ f x) →
        Tendsto (fun n ↦ ∫ ω, Real.exp (- ∫ x, f x ∂(ω : Measure X))
          ∂(Ps n : Measure (CountingMeasure X))) atTop
          (𝓝 (∫ ω, Real.exp (- ∫ x, f x ∂(ω : Measure X))
            ∂(P : Measure (CountingMeasure X)))) := by
  have hι_meas : Measurable (CountingMeasure.toLocallyFiniteMeasure (X := X)) :=
    CountingMeasure.measurable_toLocallyFiniteMeasure
  have hι_closed : IsClosedEmbedding (CountingMeasure.toLocallyFiniteMeasure (X := X)) :=
    CountingMeasure.isClosedEmbedding_toLocallyFiniteMeasure
  have _ (n : ℕ) : IsProbabilityMeasure (Ps n : Measure (CountingMeasure X)) := (Ps n).prop
  have _ : IsProbabilityMeasure (P : Measure (CountingMeasure X)) := P.prop
  refine ⟨fun hlim ↦ ?_, fun hlap ↦ ?_⟩
  · have hmap_lim : Tendsto
        (fun n ↦ ProbabilityMeasure.map ⟨(Ps n : Measure (CountingMeasure X)), (Ps n).prop⟩
          CountingMeasure.toLocallyFiniteMeasure)
        atTop (𝓝 (ProbabilityMeasure.map ⟨(P : Measure (CountingMeasure X)), P.prop⟩
          CountingMeasure.toLocallyFiniteMeasure)) :=
      ((ProbabilityMeasure.continuous_map CountingMeasure.continuous_toLocallyFiniteMeasure).tendsto
        P).comp hlim
    exact (tendsto_probabilityMeasure_map_iff_forall_laplace_compactlySupported
      (P := fun n ↦ (Ps n : Measure (CountingMeasure X)))
      (P' := (P : Measure (CountingMeasure X)))
      (fun _ ↦ hι_meas) hι_meas).mp hmap_lim
  · have hmap_lim : Tendsto
        (fun n ↦ ProbabilityMeasure.map (Ps n) CountingMeasure.toLocallyFiniteMeasure) atTop
        (𝓝 (ProbabilityMeasure.map P CountingMeasure.toLocallyFiniteMeasure)) :=
      (tendsto_probabilityMeasure_map_iff_forall_laplace_compactlySupported
        (P := fun n ↦ (Ps n : Measure (CountingMeasure X)))
        (P' := (P : Measure (CountingMeasure X)))
        (fun _ ↦ hι_meas) hι_meas).mpr hlap
    refine MeasureTheory.tendsto_of_forall_isClosed_limsup_le' fun F hF ↦ ?_
    have hF_img : IsClosed (CountingMeasure.toLocallyFiniteMeasure '' F) :=
      hι_closed.isClosedMap F hF
    have hpre_eq : CountingMeasure.toLocallyFiniteMeasure ⁻¹'
        (CountingMeasure.toLocallyFiniteMeasure '' F) = F :=
      Set.preimage_image_eq F hι_closed.injective
    have heq_n (n : ℕ) :
        ((ProbabilityMeasure.map (Ps n) CountingMeasure.toLocallyFiniteMeasure :
          ProbabilityMeasure (LocallyFiniteMeasure X)) : Measure (LocallyFiniteMeasure X))
            (CountingMeasure.toLocallyFiniteMeasure '' F) =
          (Ps n : Measure (CountingMeasure X)) F := by
      rw [ProbabilityMeasure.toMeasure_map, Measure.map_apply hι_meas hF_img.measurableSet,
        hpre_eq]
    have heq_P :
        ((ProbabilityMeasure.map P CountingMeasure.toLocallyFiniteMeasure :
          ProbabilityMeasure (LocallyFiniteMeasure X)) : Measure (LocallyFiniteMeasure X))
            (CountingMeasure.toLocallyFiniteMeasure '' F) =
          (P : Measure (CountingMeasure X)) F := by
      rw [ProbabilityMeasure.toMeasure_map, Measure.map_apply hι_meas hF_img.measurableSet,
        hpre_eq]
    have hlimsup := ProbabilityMeasure.limsup_measure_closed_le_of_tendsto hmap_lim hF_img
    simpa only [heq_n, heq_P] using hlimsup

end TightnessAndLaplace

end ProbabilityTheory

/-! ### Concrete multiplicity-coalescence and fractional-atom witnesses on `ℝ` -/

namespace MeasureTheory

namespace CountingMeasure

/-- **Multiplicity coalescence witness on `ℝ`**: the simple two-atom counting measures
`δ_{-(1/(n+1))} + δ_{1/(n+1)}` converge vaguely in `CountingMeasure ℝ` to the multiplicity-two
counting measure `2 • δ_0`, demonstrating that vague closure of simple configurations requires
allowing integer multiplicities greater than `1`. -/
theorem tendsto_dirac_neg_inv_add_dirac_inv_two_nsmul_dirac_zero :
    Tendsto
      (fun n : ℕ ↦ dirac (-(1 / (n + 1 : ℝ))) + dirac (1 / (n + 1 : ℝ)))
      atTop (𝓝 ((2 : ℕ) • dirac (0 : ℝ))) := by
  rw [tendsto_iff_forall_integral_tendsto]
  intro f
  have h_inv : Tendsto (fun n : ℕ ↦ (1 / (n + 1 : ℝ))) atTop (𝓝 (0 : ℝ)) :=
    tendsto_one_div_add_atTop_nhds_zero_nat
  have h_neg : Tendsto (fun n : ℕ ↦ -(1 / (n + 1 : ℝ))) atTop (𝓝 (0 : ℝ)) := by
    simpa using h_inv.neg
  have hf_lhs (n : ℕ) :
      ∫ x, f x ∂((dirac (-(1 / (n + 1 : ℝ))) + dirac (1 / (n + 1 : ℝ)) :
        CountingMeasure ℝ) : Measure ℝ) =
        f (-(1 / (n + 1 : ℝ))) + f (1 / (n + 1 : ℝ)) := by
    rw [toMeasure_add, toMeasure_dirac, toMeasure_dirac,
      integral_add_measure f.integrable f.integrable, integral_dirac, integral_dirac]
  have hf_rhs :
      ∫ x, f x ∂(((2 : ℕ) • dirac (0 : ℝ) : CountingMeasure ℝ) : Measure ℝ) =
        f 0 + f 0 := by
    rw [two_nsmul, toMeasure_add, toMeasure_dirac,
      integral_add_measure f.integrable f.integrable, integral_dirac]
  simp_rw [hf_lhs, hf_rhs]
  exact ((f.continuous.tendsto 0).comp h_neg).add ((f.continuous.tendsto 0).comp h_inv)

/-- For every `n : ℕ`, the two atoms `-(1 / (n + 1 : ℝ))` and `1 / (n + 1 : ℝ)` are distinct,
whereas the limit measure `(2 : ℕ) • dirac (0 : ℝ)` assigns count `2` to `{0}`. -/
theorem neg_inv_ne_inv_and_countNat_two_nsmul_dirac_zero (n : ℕ) :
    (-(1 / (n + 1 : ℝ))) ≠ (1 / (n + 1 : ℝ)) ∧
      ((2 : ℕ) • dirac (0 : ℝ)).countNat ({0} : Set ℝ) = 2 := by
  refine ⟨by linarith [show (0 : ℝ) < 1 / (n + 1 : ℝ) by positivity], ?_⟩
  have hreal : (((2 : ℕ) • dirac (0 : ℝ) : CountingMeasure ℝ) : Measure ℝ).real ({0} : Set ℝ) =
      2 := by
    simp [Measure.real]
  rw [countNat_def, hreal]
  norm_num

end CountingMeasure

namespace LocallyFiniteMeasure

/-- **Fractional-atom non-integrality witness on `ℝ`**: the locally finite measure `(1 / 2) • δ_0`
belongs to `LocallyFiniteMeasure ℝ` but is not integer-valued, showing that `CountingMeasure ℝ` is
a proper closed subset of `LocallyFiniteMeasure ℝ`. -/
theorem not_isIntegerValued_one_half_smul_dirac_zero :
    ¬ (((1 / 2 : ℝ≥0) • dirac (0 : ℝ) : LocallyFiniteMeasure ℝ) : Measure ℝ).IsIntegerValued := by
  have heq : (((1 / 2 : ℝ≥0) • dirac (0 : ℝ) : LocallyFiniteMeasure ℝ) : Measure ℝ) =
      (((1 / 2 : ℝ≥0) : ℝ≥0∞) • Measure.dirac (0 : ℝ)) := by
    rw [toMeasure_smul, toMeasure_dirac, ENNReal.smul_def]
  rw [heq, Measure.isIntegerValued_smul_dirac_iff]
  have hc : ((1 / 2 : ℝ≥0) : ℝ≥0∞) = (1 / 2 : ℝ≥0∞) := by norm_num
  rw [hc]
  rintro (⟨n, hn⟩ | htop)
  · rcases n with _ | m
    · norm_num at hn
    · have hlt : (1 / 2 : ℝ≥0∞) < (m + 1 : ℕ) := by
        calc (1 / 2 : ℝ≥0∞) < 1 := by norm_num
          _ ≤ (m + 1 : ℕ) := by exact_mod_cast Nat.succ_pos m
      exact hlt.ne hn
  · exact (by norm_num : (1 / 2 : ℝ≥0∞) ≠ ∞) htop

end LocallyFiniteMeasure

end MeasureTheory
