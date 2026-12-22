module

public import PaperLib.Probability.BanachRegularVariation.ParetoExponentMeasure
public import Mathlib.MeasureTheory.Function.ConvergenceInMeasure

import Mathlib.Topology.Metrizable.Uniformity

/-!
# Convergence in Probability and Second-Moment Continuity on `(0, ∞]`

This module defines convergence in probability `LocallyFiniteMeasure.TendstoInProbTo` for families
of random locally finite measures toward a deterministic vague limit, proves its equivalence with
metrizable convergence in measure and with test-integral convergence in measure on locally compact
second-countable Hausdorff Borel spaces, and establishes both bounded-interval second-moment
continuity under vague convergence on `Set.Ioi (0 : ℝ≥0∞)` and sharp escaping-tail counterexamples
on the unbounded interval `[1, ∞]`.

## Main declarations

* `MeasureTheory.LocallyFiniteMeasure.TendstoInProbTo`,
  `MeasureTheory.LocallyFiniteMeasure.tendstoInProbTo_def`,
  `MeasureTheory.LocallyFiniteMeasure.tendstoInProbTo_iff`,
  `MeasureTheory.LocallyFiniteMeasure.TendstoInProbTo.comp_tendsto`,
  `MeasureTheory.LocallyFiniteMeasure.TendstoInProbTo.mono_left`,
  `MeasureTheory.LocallyFiniteMeasure.TendstoInProbTo.continuousAt_comp`,
  `MeasureTheory.LocallyFiniteMeasure.tendstoInProbTo_iff_tendstoInMeasure`,
  `MeasureTheory.LocallyFiniteMeasure.tendstoInProbTo_iff_forall_tendstoInMeasure`,
  `MeasureTheory.LocallyFiniteMeasure.tendstoInProbTo_Ioi_ennreal_iff_forall_tendstoInMeasure`:
  convergence in probability of random locally finite measures via vague open neighborhoods,
  continuous mapping into pseudometric spaces, metrizable convergence in measure, and compactly
  supported test integrals.
* `MeasureTheory.LocallyFiniteMeasure.tendsto_setIntegral_sq_Icc_of_vague`,
  `MeasureTheory.LocallyFiniteMeasure.tendsto_setLIntegral_sq_Icc_of_vague`,
  `MeasureTheory.LocallyFiniteMeasure.tendsto_setIntegral_sq_Icc_paretoRay_of_vague`,
  `MeasureTheory.LocallyFiniteMeasure.tendsto_setLIntegral_sq_Icc_paretoRay_of_vague`,
  `MeasureTheory.LocallyFiniteMeasure.continuousAt_setIntegral_sq_Icc_of_null_endpoints`,
  `MeasureTheory.LocallyFiniteMeasure.continuousAt_setIntegral_sq_Icc_paretoRay`:
  vague continuity of second moments over compact positive-real intervals `[a, b]` with null
  endpoints, specialized in particular to `paretoRayLFMeasure α hα`.
* `LocallyFiniteMeasure.exists_tendsto_vague_paretoRay_not_tendsto_setLint_sq_Ici_one`,
  `LocallyFiniteMeasure.exists_tendsto_vague_paretoRay_not_tendsto_setIntegral_sq_Ici_one`,
  `LocallyFiniteMeasure.exists_tendsto_vague_paretoRay_tendsto_atTop_setIntegral_sq_Ici_one`:
  escaping-point-mass counterexamples showing that vague convergence to `paretoRayLFMeasure 3`
  fails to preserve either `lintegral` or Bochner second moments over `[1, ∞]`.

## References

* Mihyun Kim, Piotr Kokoszka, *Extremal correlation coefficient for functional data*,
  arXiv:2405.17318 (2024) (source licensed under CC BY 4.0).
-/

public section

noncomputable section

open Filter Function MeasureTheory ProbabilityTheory Set Topology TopologicalSpace
open scoped CompactlySupported ENNReal NNReal Topology

namespace MeasureTheory

namespace LocallyFiniteMeasure

local instance instLocallyCompactSpaceIoiENNRealVague :
    LocallyCompactSpace (Set.Ioi (0 : ℝ≥0∞)) :=
  isOpen_Ioi.locallyCompactSpace

/-! ### 1. Convergence in probability of random locally finite measures -/

section TendstoInProbTo

/-- Convergence in probability of a family of random locally finite measures `Γ : ι → Ω →
LocallyFiniteMeasure X` along a filter `l` to a deterministic limit `γ : LocallyFiniteMeasure X`,
defined via vague open neighborhoods of `γ`. -/
def TendstoInProbTo {Ω ι X : Type*} [MeasurableSpace Ω] [TopologicalSpace X] [MeasurableSpace X]
    (P : Measure Ω) (Γ : ι → Ω → LocallyFiniteMeasure X) (l : Filter ι)
    (γ : LocallyFiniteMeasure X) : Prop :=
  ∀ U : Set (LocallyFiniteMeasure X), IsOpen U → γ ∈ U →
    Tendsto (fun i ↦ P {ω | Γ i ω ∉ U}) l (𝓝 0)

/-- Definitional unfolding of `MeasureTheory.LocallyFiniteMeasure.TendstoInProbTo`. -/
theorem tendstoInProbTo_def {Ω ι X : Type*} [MeasurableSpace Ω] [TopologicalSpace X]
    [MeasurableSpace X] (P : Measure Ω) (Γ : ι → Ω → LocallyFiniteMeasure X) (l : Filter ι)
    (γ : LocallyFiniteMeasure X) :
    TendstoInProbTo P Γ l γ =
      ∀ U : Set (LocallyFiniteMeasure X), IsOpen U → γ ∈ U →
        Tendsto (fun i ↦ P {ω | Γ i ω ∉ U}) l (𝓝 0) := by
  rfl

/-- Characterization of `MeasureTheory.LocallyFiniteMeasure.TendstoInProbTo` via vague open
neighborhoods. -/
theorem tendstoInProbTo_iff {Ω ι X : Type*} [MeasurableSpace Ω] [TopologicalSpace X]
    [MeasurableSpace X] {P : Measure Ω} {Γ : ι → Ω → LocallyFiniteMeasure X} {l : Filter ι}
    {γ : LocallyFiniteMeasure X} :
    TendstoInProbTo P Γ l γ ↔
      ∀ U : Set (LocallyFiniteMeasure X), IsOpen U → γ ∈ U →
        Tendsto (fun i ↦ P {ω | Γ i ω ∉ U}) l (𝓝 0) := by
  rw [tendstoInProbTo_def]

/-- Composition with a filter map preserves `TendstoInProbTo`. -/
theorem TendstoInProbTo.comp_tendsto {Ω ι κ X : Type*} [MeasurableSpace Ω] [TopologicalSpace X]
    [MeasurableSpace X] {P : Measure Ω} {Γ : ι → Ω → LocallyFiniteMeasure X} {l : Filter ι}
    {l' : Filter κ} {γ : LocallyFiniteMeasure X} {u : κ → ι}
    (h : TendstoInProbTo P Γ l γ) (hu : Tendsto u l' l) :
    TendstoInProbTo P (fun k ↦ Γ (u k)) l' γ :=
  fun U hU hγ ↦ (h U hU hγ).comp hu

/-- Monotonicity in the left filter for `TendstoInProbTo`. -/
theorem TendstoInProbTo.mono_left {Ω ι X : Type*} [MeasurableSpace Ω] [TopologicalSpace X]
    [MeasurableSpace X] {P : Measure Ω} {Γ : ι → Ω → LocallyFiniteMeasure X}
    {l₁ l₂ : Filter ι} {γ : LocallyFiniteMeasure X}
    (h : TendstoInProbTo P Γ l₂ γ) (hl : l₁ ≤ l₂) :
    TendstoInProbTo P Γ l₁ γ :=
  fun U hU hγ ↦ (h U hU hγ).mono_left hl

/-- Continuous mapping theorem in probability at a deterministic vague limit `γ` into any
pseudometric space `Y`. -/
theorem TendstoInProbTo.continuousAt_comp {Ω ι X Y : Type*} [MeasurableSpace Ω] [TopologicalSpace X]
    [MeasurableSpace X] [PseudoMetricSpace Y] {P : Measure Ω}
    {Γ : ι → Ω → LocallyFiniteMeasure X} {l : Filter ι} {γ : LocallyFiniteMeasure X}
    (hΓ : TendstoInProbTo P Γ l γ) {h : LocallyFiniteMeasure X → Y} (hh : ContinuousAt h γ) :
    TendstoInMeasure P (fun i ω ↦ h (Γ i ω)) l (fun _ ↦ h γ) := by
  rw [tendstoInMeasure_iff_dist]
  intro ε hε
  obtain ⟨U, hU_sub, hU_open, hγ_mem⟩ :=
    mem_nhds_iff.mp (hh.preimage_mem_nhds (Metric.ball_mem_nhds (h γ) hε))
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds (hΓ U hU_open hγ_mem)
    (fun _ ↦ bot_le) (fun i ↦ measure_mono fun ω hω hmem ↦ ?_)
  exact not_lt_of_ge hω (Metric.mem_ball.mp (hU_sub hmem))

/-- On an LCSC Hausdorff Borel space `X`, `TendstoInProbTo` is equivalent to `TendstoInMeasure`
with respect to a metrizing metric for the vague topology. -/
theorem tendstoInProbTo_iff_tendstoInMeasure {Ω ι X : Type*} [MeasurableSpace Ω]
    [TopologicalSpace X] [SecondCountableTopology X] [LocallyCompactSpace X] [T2Space X]
    [MeasurableSpace X] [BorelSpace X] {P : Measure Ω}
    {Γ : ι → Ω → LocallyFiniteMeasure X} {l : Filter ι} {γ : LocallyFiniteMeasure X} :
    let _ : MetricSpace (LocallyFiniteMeasure X) :=
      TopologicalSpace.metrizableSpaceMetric (LocallyFiniteMeasure X)
    TendstoInProbTo P Γ l γ ↔ TendstoInMeasure P Γ l (fun _ ↦ γ) := by
  intro
  rw [tendstoInProbTo_iff, tendstoInMeasure_iff_dist]
  constructor
  · intro h ε hε
    have hball_eq : ∀ i, {ω | ε ≤ dist (Γ i ω) γ} = {ω | Γ i ω ∉ Metric.ball γ ε} := fun i ↦ by
      ext ω
      simp [Metric.mem_ball, not_lt]
    simp_rw [hball_eq]
    exact h (Metric.ball γ ε) Metric.isOpen_ball (Metric.mem_ball_self hε)
  · intro h U hU hγ
    obtain ⟨ε, hε, hball⟩ := Metric.isOpen_iff.mp hU γ hγ
    refine tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds (h ε hε)
      (fun _ ↦ bot_le) (fun i ↦ measure_mono fun ω hω ↦ ?_)
    exact not_lt.mp fun hlt ↦ hω (hball (Metric.mem_ball.mpr hlt))

/-- On an LCSC Hausdorff Borel space `X`, convergence in probability of random locally finite
measures `Γ i ω` to `γ` holds if and only if `∫ x, f x ∂(Γ i ω)` converges in measure to
`∫ x, f x ∂γ` for every `f : C_c(X, ℝ)`. -/
theorem tendstoInProbTo_iff_forall_tendstoInMeasure {Ω ι X : Type*} [MeasurableSpace Ω]
    [TopologicalSpace X] [SecondCountableTopology X] [LocallyCompactSpace X] [T2Space X]
    [MeasurableSpace X] [BorelSpace X] {P : Measure Ω}
    {Γ : ι → Ω → LocallyFiniteMeasure X} {l : Filter ι} {γ : LocallyFiniteMeasure X} :
    TendstoInProbTo P Γ l γ ↔
      ∀ f : C_c(X, ℝ),
        TendstoInMeasure P (fun i ω ↦ ∫ x, f x ∂(Γ i ω : Measure X)) l
          (fun _ ↦ ∫ x, f x ∂(γ : Measure X)) := by
  constructor
  · intro hΓ f
    exact hΓ.continuousAt_comp (continuous_integral f).continuousAt
  · intro h U hU hγ
    obtain ⟨G, hG⟩ := exists_isEmbedding_pi_nat_prod (X := X)
    let Φ : LocallyFiniteMeasure X → (ℕ × ℕ) → ℝ :=
      fun μ p ↦ ∫ x, G p.1 p.2 x ∂(μ : Measure X)
    have hU_mem : U ∈ 𝓝 γ := hU.mem_nhds hγ
    rw [hG.isInducing.nhds_eq_comap] at hU_mem
    obtain ⟨W, hW_mem, hW_sub⟩ := Filter.mem_comap.mp hU_mem
    rw [nhds_pi] at hW_mem
    obtain ⟨I, t, ht_mem, ht_sub⟩ := Filter.mem_pi'.mp hW_mem
    by_cases hIne : I.Nonempty
    · have hδ_ex : ∀ p ∈ I, ∃ δ : ℝ, 0 < δ ∧ Metric.ball (Φ γ p) δ ⊆ t p := fun p _ ↦
        Metric.mem_nhds_iff.mp (ht_mem p)
      let δ_fun : (ℕ × ℕ) → ℝ := fun p ↦ if hp : p ∈ I then (hδ_ex p hp).choose else 1
      let δ : ℝ := I.inf' hIne δ_fun
      have hδ_pos : 0 < δ := by
        rw [Finset.lt_inf'_iff]
        intro p hp
        simp only [δ_fun, hp, ↓reduceDIte]
        exact (hδ_ex p hp).choose_spec.1
      have hcov : ∀ i, {ω | Γ i ω ∉ U} ⊆
          ⋃ p ∈ I, {ω | δ ≤ dist (Φ (Γ i ω) p) (Φ γ p)} := by
        intro i ω hω
        by_contra hnot
        simp only [mem_iUnion, mem_ofPred_eq, not_exists, not_le] at hnot
        have hmem_pi : Φ (Γ i ω) ∈ Set.pi (↑I) t := by
          intro p hp
          have hpI : p ∈ I := hp
          have hball : dist (Φ (Γ i ω) p) (Φ γ p) < δ_fun p :=
            (hnot p hpI).trans_le (Finset.inf'_le δ_fun hpI)
          simp only [δ_fun, hpI, ↓reduceDIte] at hball
          exact (hδ_ex p hpI).choose_spec.2 (Metric.mem_ball.mpr hball)
        exact hω (hW_sub (ht_sub hmem_pi))
      have hsum_ind : ∀ J : Finset (ℕ × ℕ),
          (∀ p ∈ J, Tendsto (fun i ↦ P {ω | δ ≤ dist (Φ (Γ i ω) p) (Φ γ p)}) l (𝓝 0)) →
          Tendsto (fun i ↦ ∑ p ∈ J, P {ω | δ ≤ dist (Φ (Γ i ω) p) (Φ γ p)}) l (𝓝 0) := by
        intro J
        induction J using Finset.induction with
        | empty => intro _; simp [tendsto_const_nhds]
        | insert p s hp ih =>
          intro hJ
          simp only [Finset.sum_insert hp]
          simpa only [zero_add] using (hJ p (Finset.mem_insert_self p s)).add
            (ih fun q hq ↦ hJ q (Finset.mem_insert_of_mem hq))
      have hsum_lim := hsum_ind I fun p _ ↦
        (tendstoInMeasure_iff_dist.mp (h (G p.1 p.2))) δ hδ_pos
      refine tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds hsum_lim
        (fun _ ↦ bot_le) (fun i ↦ (measure_mono (hcov i)).trans (measure_biUnion_finset_le I _))
    · rw [Finset.not_nonempty_iff_eq_empty] at hIne
      have hU_univ : U = Set.univ := by
        ext μ
        simp only [mem_univ, iff_true]
        exact hW_sub (ht_sub (by simp [hIne]))
      have hzero : (fun i ↦ P {ω | Γ i ω ∉ U}) = fun _ ↦ 0 := funext fun i ↦ by simp [hU_univ]
      rw [hzero]
      exact tendsto_const_nhds

/-- Specialization of `tendstoInProbTo_iff_forall_tendstoInMeasure` to `Set.Ioi (0 : ℝ≥0∞)`
without requiring callers to provide a `LocallyCompactSpace (Set.Ioi (0 : ℝ≥0∞))` instance. -/
theorem tendstoInProbTo_Ioi_ennreal_iff_forall_tendstoInMeasure {Ω ι : Type*} [MeasurableSpace Ω]
    {P : Measure Ω} {Γ : ι → Ω → LocallyFiniteMeasure (Set.Ioi (0 : ℝ≥0∞))} {l : Filter ι}
    {γ : LocallyFiniteMeasure (Set.Ioi (0 : ℝ≥0∞))} :
    TendstoInProbTo P Γ l γ ↔
      ∀ f : C_c(Set.Ioi (0 : ℝ≥0∞), ℝ),
        TendstoInMeasure P
          (fun i ω ↦ ∫ x, f x ∂(Γ i ω : Measure (Set.Ioi (0 : ℝ≥0∞)))) l
          (fun _ ↦ ∫ x, f x ∂(γ : Measure (Set.Ioi (0 : ℝ≥0∞)))) :=
  tendstoInProbTo_iff_forall_tendstoInMeasure

end TendstoInProbTo

/-! ### 2. Bounded-interval second-moment continuity vs unbounded tail counterexamples -/

section SecondMoment

private lemma integrableOn_sq_Icc_of_locallyFinite
    (μ : LocallyFiniteMeasure (Set.Ioi (0 : ℝ≥0∞))) {a b : ℝ} (ha : 0 < a) (hab : a ≤ b) :
    IntegrableOn (fun x : Set.Ioi (0 : ℝ≥0∞) ↦ x.val.toReal ^ 2)
      {x : Set.Ioi (0 : ℝ≥0∞) | ENNReal.ofReal a ≤ x.val ∧ x.val ≤ ENNReal.ofReal b}
      (μ : Measure (Set.Ioi (0 : ℝ≥0∞))) := by
  let S : Set (Set.Ioi (0 : ℝ≥0∞)) :=
    {x | ENNReal.ofReal a ≤ x.val ∧ x.val ≤ ENNReal.ofReal b}
  have hS_comp : IsCompact S := isCompact_Icc_real_to_Ioi_ennreal ha b
  have hS_meas : MeasurableSet S := hS_comp.isClosed.measurableSet
  have hmeas : Measurable (fun x : Set.Ioi (0 : ℝ≥0∞) ↦ x.val.toReal ^ 2) := by fun_prop
  refine ⟨hmeas.aestronglyMeasurable.restrict, ?_⟩
  rw [HasFiniteIntegral]
  have hle : (∫⁻ x in S, ‖x.val.toReal ^ 2‖ₑ ∂(μ : Measure (Set.Ioi (0 : ℝ≥0∞)))) ≤
      ENNReal.ofReal (b ^ 2) * (μ : Measure (Set.Ioi (0 : ℝ≥0∞))) S := by
    calc ∫⁻ x in S, ‖x.val.toReal ^ 2‖ₑ ∂(μ : Measure (Set.Ioi (0 : ℝ≥0∞)))
        = ∫⁻ x in S, ENNReal.ofReal (x.val.toReal ^ 2) ∂(μ : Measure (Set.Ioi (0 : ℝ≥0∞))) := by
          refine setLIntegral_congr_fun hS_meas fun x _ ↦ ?_
          rw [← ofReal_norm, Real.norm_eq_abs, abs_of_nonneg (sq_nonneg _)]
      _ ≤ ∫⁻ _ in S, ENNReal.ofReal (b ^ 2) ∂(μ : Measure (Set.Ioi (0 : ℝ≥0∞))) := by
          refine setLIntegral_mono_ae' hS_meas (ae_of_all _ fun x hx ↦ ENNReal.ofReal_le_ofReal ?_)
          have hxb : x.val.toReal ≤ b := by
            rw [← ENNReal.toReal_ofReal (ha.trans_le hab).le]
            exact ENNReal.toReal_mono ENNReal.ofReal_ne_top hx.2
          exact sq_le_sq' (by linarith [ENNReal.toReal_nonneg (a := x.val)]) hxb
      _ = ENNReal.ofReal (b ^ 2) * (μ : Measure (Set.Ioi (0 : ℝ≥0∞))) S := setLIntegral_const _ _
  exact hle.trans_lt (ENNReal.mul_lt_top ENNReal.ofReal_lt_top hS_comp.measure_lt_top)

private lemma eventually_setIntegral_sq_Icc_lt_of_vague {ι : Type*} {l : Filter ι}
    {γs : ι → LocallyFiniteMeasure (Set.Ioi (0 : ℝ≥0∞))}
    {γ : LocallyFiniteMeasure (Set.Ioi (0 : ℝ≥0∞))} (h : Tendsto γs l (𝓝 γ))
    {a b δ : ℝ} (ha : 0 < a) (hab : a ≤ b) (hδ : 0 < δ) :
    ∀ᶠ i in l,
      ∫ r in {x : Set.Ioi (0 : ℝ≥0∞) | ENNReal.ofReal a ≤ x.val ∧ x.val ≤ ENNReal.ofReal b},
          r.val.toReal ^ 2 ∂(γs i : Measure (Set.Ioi (0 : ℝ≥0∞))) <
        (∫ r in {x : Set.Ioi (0 : ℝ≥0∞) | ENNReal.ofReal a ≤ x.val ∧ x.val ≤ ENNReal.ofReal b},
          r.val.toReal ^ 2 ∂(γ : Measure (Set.Ioi (0 : ℝ≥0∞)))) + δ := by
  let S : Set (Set.Ioi (0 : ℝ≥0∞)) :=
    {x | ENNReal.ofReal a ≤ x.val ∧ x.val ≤ ENNReal.ofReal b}
  have hS_meas : MeasurableSet S := (isCompact_Icc_real_to_Ioi_ennreal ha b).isClosed.measurableSet
  let I : ℝ := ∫ r in S, r.val.toReal ^ 2 ∂(γ : Measure (Set.Ioi (0 : ℝ≥0∞)))
  let ε : ℕ → ℝ := fun n ↦ a / 2 / ((n : ℝ) + 1)
  have hε_pos (n : ℕ) : 0 < ε n := by positivity
  have hε_le (n : ℕ) : ε n ≤ a / 2 :=
    div_le_self (by positivity) (by linarith [Nat.cast_nonneg (α := ℝ) n])
  let S_n : ℕ → Set (Set.Ioi (0 : ℝ≥0∞)) := fun n ↦
    {x | ENNReal.ofReal (a - ε n) ≤ x.val ∧ x.val ≤ ENNReal.ofReal (b + ε n)}
  let D : ℕ → Set (Set.Ioi (0 : ℝ≥0∞)) := fun n ↦ S_n n \ S
  have hD_meas (n : ℕ) : MeasurableSet (D n) :=
    ((isCompact_Icc_real_to_Ioi_ennreal (by linarith [hε_le n])
      (b + ε n)).isClosed.measurableSet).diff hS_meas
  have hD_anti : Antitone D := by
    intro m n hmn x ⟨⟨hxm₁, hxm₂⟩, hxS⟩
    have hε_mn : ε n ≤ ε m :=
      div_le_div_of_nonneg_left (by positivity) (by positivity) (by gcongr)
    exact ⟨⟨(ENNReal.ofReal_le_ofReal (by linarith)).trans hxm₁,
      hxm₂.trans (ENNReal.ofReal_le_ofReal (by linarith))⟩, hxS⟩
  have hD_fin : (γ : Measure (Set.Ioi (0 : ℝ≥0∞))) (D 0) ≠ ∞ :=
    ((measure_mono Set.sdiff_subset).trans_lt
      (isCompact_Icc_real_to_Ioi_ennreal (by linarith [hε_le 0]) (b + ε 0)).measure_lt_top).ne
  have hD_empty : (⋂ n : ℕ, D n) = ∅ := by
    rw [eq_empty_iff_forall_notMem]
    intro x hx
    rw [mem_iInter] at hx
    have hx_ne : x.val ≠ ∞ := ne_top_of_le_ne_top ENNReal.ofReal_ne_top (hx 0).1.2
    rcases not_and_or.mp (hx 0).2 with hlt | hgt
    · have hx_lt : x.val.toReal < a := by
        rw [← ENNReal.toReal_ofReal ha.le]
        exact ENNReal.toReal_strict_mono ENNReal.ofReal_ne_top (not_le.mp hlt)
      obtain ⟨n, hn⟩ := exists_nat_one_div_lt (show 0 < (a - x.val.toReal) / (a / 2) by
        have : 0 < a - x.val.toReal := by linarith
        positivity)
      have hε_lt : ε n < a - x.val.toReal := by
        calc ε n = (a / 2) * (1 / ((n : ℝ) + 1)) := by dsimp only [ε]; ring
          _ < (a / 2) * ((a - x.val.toReal) / (a / 2)) := by gcongr
          _ = a - x.val.toReal := by field_simp
      have hle' : a - ε n ≤ x.val.toReal := by
        have h1 := ENNReal.toReal_mono hx_ne (hx n).1.1
        rwa [ENNReal.toReal_ofReal (by linarith [hε_le n])] at h1
      linarith
    · have hx_gt : b < x.val.toReal := by
        rw [← ENNReal.toReal_ofReal (ha.trans_le hab).le]
        exact ENNReal.toReal_strict_mono hx_ne (not_le.mp hgt)
      obtain ⟨n, hn⟩ := exists_nat_one_div_lt (show 0 < (x.val.toReal - b) / (a / 2) by
        have : 0 < x.val.toReal - b := by linarith
        positivity)
      have hε_lt : ε n < x.val.toReal - b := by
        calc ε n = (a / 2) * (1 / ((n : ℝ) + 1)) := by dsimp only [ε]; ring
          _ < (a / 2) * ((x.val.toReal - b) / (a / 2)) := by gcongr
          _ = x.val.toReal - b := by field_simp
      have hle' : x.val.toReal ≤ b + ε n := by
        have h1 := ENNReal.toReal_mono ENNReal.ofReal_ne_top (hx n).1.2
        rwa [ENNReal.toReal_ofReal (by linarith [hε_pos n])] at h1
      linarith
  have hD_lim : Tendsto (fun n ↦ (γ : Measure (Set.Ioi (0 : ℝ≥0∞))) (D n)) atTop (𝓝 0) := by
    have h1 := tendsto_measure_iInter_atTop (fun n ↦ (hD_meas n).nullMeasurableSet) hD_anti
      ⟨0, hD_fin⟩
    rwa [hD_empty, measure_empty] at h1
  have hD_real_lim :
      Tendsto (fun n ↦ (b + a / 2) ^ 2 * (γ : Measure (Set.Ioi (0 : ℝ≥0∞))).real (D n))
        atTop (𝓝 0) := by
    have h2 := (ENNReal.tendsto_toReal ENNReal.zero_ne_top).comp hD_lim
    simp only [ENNReal.toReal_zero, Measure.real_def] at h2 ⊢
    simpa using h2.const_mul ((b + a / 2) ^ 2)
  obtain ⟨n, hn⟩ := (hD_real_lim.eventually (gt_mem_nhds (half_pos hδ))).exists
  let χ := rayTrapezoid (a - ε n) a b (b + ε n) (by linarith [hε_le n])
    (by linarith [hε_pos n]) hab (by linarith [hε_pos n])
  let f := raySqMul χ (tsupport_rayTrapezoid_subset _ _ _ _)
  have hf_ge_ind (μ : LocallyFiniteMeasure (Set.Ioi (0 : ℝ≥0∞))) :
      ∫ r in S, r.val.toReal ^ 2 ∂(μ : Measure (Set.Ioi (0 : ℝ≥0∞))) ≤
        ∫ r, f r ∂(μ : Measure (Set.Ioi (0 : ℝ≥0∞))) := by
    rw [← integral_indicator hS_meas]
    refine integral_mono ((integrableOn_sq_Icc_of_locallyFinite μ ha hab).integrable_indicator
      hS_meas) f.integrable fun x ↦ ?_
    by_cases hx : x ∈ S
    · rw [indicator_of_mem hx, raySqMul_apply, rayTrapezoid_eq_one _ _ _ _ hx.1 hx.2, mul_one]
    · rw [indicator_of_notMem hx, raySqMul_apply]
      exact mul_nonneg (sq_nonneg _) (rayTrapezoid_nonneg _ _ _ _ x)
  have hf_close : ∫ r, f r ∂(γ : Measure (Set.Ioi (0 : ℝ≥0∞))) < I + δ / 2 := by
    have hdiff : ∫ r, f r ∂(γ : Measure (Set.Ioi (0 : ℝ≥0∞))) - I =
        ∫ r in D n, f r ∂(γ : Measure (Set.Ioi (0 : ℝ≥0∞))) := by
      have hind : I = ∫ r, S.indicator (fun x ↦ x.val.toReal ^ 2) r
          ∂(γ : Measure (Set.Ioi (0 : ℝ≥0∞))) :=
        (integral_indicator hS_meas).symm
      rw [hind, ← integral_sub f.integrable
        ((integrableOn_sq_Icc_of_locallyFinite γ ha hab).integrable_indicator hS_meas),
        ← integral_indicator (hD_meas n)]
      refine integral_congr_ae (ae_of_all _ fun x ↦ ?_)
      change f x - S.indicator (fun x ↦ x.val.toReal ^ 2) x = (D n).indicator f x
      by_cases hxS : x ∈ S
      · have hxD : x ∉ D n := fun hd ↦ hd.2 hxS
        rw [indicator_of_mem hxS, indicator_of_notMem hxD, raySqMul_apply,
          rayTrapezoid_eq_one _ _ _ _ hxS.1 hxS.2, mul_one, sub_self]
      · by_cases hxSn : x ∈ S_n n
        · rw [indicator_of_notMem hxS, indicator_of_mem (⟨hxSn, hxS⟩ : x ∈ D n), sub_zero]
        · have hxD : x ∉ D n := fun hd ↦ hxSn hd.1
          have hx_not_supp : x ∉ tsupport χ := fun hm ↦
            hxSn (tsupport_rayTrapezoid_subset _ _ _ _ hm)
          rw [indicator_of_notMem hxS, indicator_of_notMem hxD, raySqMul_apply,
            image_eq_zero_of_notMem_tsupport hx_not_supp, mul_zero, sub_zero]
    have hbound_Dn : ∫ r in D n, f r ∂(γ : Measure (Set.Ioi (0 : ℝ≥0∞))) ≤
        (b + a / 2) ^ 2 * (γ : Measure (Set.Ioi (0 : ℝ≥0∞))).real (D n) := by
      have hDn_fin : (γ : Measure (Set.Ioi (0 : ℝ≥0∞))) (D n) < ∞ :=
        (measure_mono (fun _ hx ↦ hD_anti (Nat.zero_le n) hx)).trans_lt hD_fin.lt_top
      have hind_bd : ∫ r in D n, f r ∂(γ : Measure (Set.Ioi (0 : ℝ≥0∞))) ≤
          ∫ _ in D n, (b + a / 2) ^ 2 ∂(γ : Measure (Set.Ioi (0 : ℝ≥0∞))) := by
        refine setIntegral_mono_on f.integrable.integrableOn
          (integrableOn_const (hs := hDn_fin.ne)) (hD_meas n) fun x hx ↦ ?_
        have hxb : x.val.toReal ≤ b + a / 2 := by
          rw [← ENNReal.toReal_ofReal (by linarith : 0 ≤ b + a / 2)]
          exact ENNReal.toReal_mono ENNReal.ofReal_ne_top
            (hx.1.2.trans (ENNReal.ofReal_le_ofReal (by linarith [hε_le n])))
        have hsq : x.val.toReal ^ 2 ≤ (b + a / 2) ^ 2 :=
          sq_le_sq' (by linarith [ENNReal.toReal_nonneg (a := x.val)]) hxb
        rw [raySqMul_apply]
        exact (mul_le_of_le_one_right (sq_nonneg _) (rayTrapezoid_le_one _ _ _ _ x)).trans hsq
      rwa [setIntegral_const, smul_eq_mul, mul_comm] at hind_bd
    linarith
  have hvague := ((tendsto_iff_forall_integral_tendsto.mp h) f).eventually
    (Iio_mem_nhds hf_close)
  filter_upwards [hvague] with i hi
  exact (hf_ge_ind (γs i)).trans_lt (hi.trans_le (by linarith))

private lemma eventually_lt_setIntegral_sq_Icc_of_vague {ι : Type*} {l : Filter ι}
    {γs : ι → LocallyFiniteMeasure (Set.Ioi (0 : ℝ≥0∞))}
    {γ : LocallyFiniteMeasure (Set.Ioi (0 : ℝ≥0∞))} (h : Tendsto γs l (𝓝 γ))
    {a b δ : ℝ} (ha : 0 < a) (hab : a ≤ b) (hδ : 0 < δ)
    (hγa : (γ : Measure (Set.Ioi (0 : ℝ≥0∞)))
        {⟨ENNReal.ofReal a, ENNReal.ofReal_pos.mpr ha⟩} = 0)
    (hγb : (γ : Measure (Set.Ioi (0 : ℝ≥0∞)))
        {⟨ENNReal.ofReal b, ENNReal.ofReal_pos.mpr (ha.trans_le hab)⟩} = 0) :
    ∀ᶠ i in l,
      (∫ r in {x : Set.Ioi (0 : ℝ≥0∞) | ENNReal.ofReal a ≤ x.val ∧ x.val ≤ ENNReal.ofReal b},
          r.val.toReal ^ 2 ∂(γ : Measure (Set.Ioi (0 : ℝ≥0∞)))) - δ <
        ∫ r in {x : Set.Ioi (0 : ℝ≥0∞) | ENNReal.ofReal a ≤ x.val ∧ x.val ≤ ENNReal.ofReal b},
          r.val.toReal ^ 2 ∂(γs i : Measure (Set.Ioi (0 : ℝ≥0∞))) := by
  let S : Set (Set.Ioi (0 : ℝ≥0∞)) :=
    {x | ENNReal.ofReal a ≤ x.val ∧ x.val ≤ ENNReal.ofReal b}
  have hS_comp : IsCompact S := isCompact_Icc_real_to_Ioi_ennreal ha b
  have hS_meas : MeasurableSet S := hS_comp.isClosed.measurableSet
  let I : ℝ := ∫ r in S, r.val.toReal ^ 2 ∂(γ : Measure (Set.Ioi (0 : ℝ≥0∞)))
  rcases eq_or_lt_of_le hab with rfl | hab_lt
  · have hS_eq : S = {⟨ENNReal.ofReal a, ENNReal.ofReal_pos.mpr ha⟩} := by
      ext x
      simp only [S, mem_ofPred_eq, mem_singleton_iff, Subtype.ext_iff]
      exact (le_antisymm_iff.trans and_comm).symm
    have hI0 : I = 0 := by
      dsimp only [I]
      rw [hS_eq]
      exact setIntegral_measure_zero _ hγa
    filter_upwards with i
    have hnn : 0 ≤ ∫ r in S, r.val.toReal ^ 2 ∂(γs i : Measure (Set.Ioi (0 : ℝ≥0∞))) :=
      setIntegral_nonneg hS_meas fun _ _ ↦ sq_nonneg _
    linarith
  · let pt_a : Set.Ioi (0 : ℝ≥0∞) := ⟨ENNReal.ofReal a, ENNReal.ofReal_pos.mpr ha⟩
    let pt_b : Set.Ioi (0 : ℝ≥0∞) :=
      ⟨ENNReal.ofReal b, ENNReal.ofReal_pos.mpr (ha.trans_le hab)⟩
    let η : ℕ → ℝ := fun n ↦ (b - a) / 3 / ((n : ℝ) + 1)
    have hη_pos (n : ℕ) : 0 < η n := by positivity
    have hη_le (n : ℕ) : η n ≤ (b - a) / 3 :=
      div_le_self (by positivity) (by linarith [Nat.cast_nonneg (α := ℝ) n])
    let T_n : ℕ → Set (Set.Ioi (0 : ℝ≥0∞)) := fun n ↦
      {x | ENNReal.ofReal (a + η n) ≤ x.val ∧ x.val ≤ ENNReal.ofReal (b - η n)}
    let E : ℕ → Set (Set.Ioi (0 : ℝ≥0∞)) := fun n ↦ S \ T_n n
    have hE_meas (n : ℕ) : MeasurableSet (E n) :=
      hS_meas.diff ((isCompact_Icc_real_to_Ioi_ennreal (by linarith [hη_pos n])
        (b - η n)).isClosed.measurableSet)
    have hE_anti : Antitone E := by
      intro m n hmn x ⟨hxS, hxTm⟩
      have hη_mn : η n ≤ η m :=
        div_le_div_of_nonneg_left (by positivity) (by positivity) (by gcongr)
      exact ⟨hxS, fun hxTn ↦ hxTm ⟨(ENNReal.ofReal_le_ofReal (by linarith)).trans hxTn.1,
        hxTn.2.trans (ENNReal.ofReal_le_ofReal (by linarith))⟩⟩
    have hE_fin : (γ : Measure (Set.Ioi (0 : ℝ≥0∞))) (E 0) ≠ ∞ :=
      ((measure_mono Set.sdiff_subset).trans_lt hS_comp.measure_lt_top).ne
    have hE_inter_sub : (⋂ n : ℕ, E n) ⊆ {pt_a} ∪ {pt_b} := by
      intro x hx
      have hxS : x ∈ S := (mem_iInter.mp hx 0).1
      have hx_ne : x.val ≠ ∞ := ne_top_of_le_ne_top ENNReal.ofReal_ne_top hxS.2
      have ha_le : a ≤ x.val.toReal := by
        rw [← ENNReal.toReal_ofReal ha.le]
        exact ENNReal.toReal_mono hx_ne hxS.1
      have hb_ge : x.val.toReal ≤ b := by
        rw [← ENNReal.toReal_ofReal (ha.trans hab_lt).le]
        exact ENNReal.toReal_mono ENNReal.ofReal_ne_top hxS.2
      simp only [mem_union, mem_singleton_iff, Subtype.ext_iff, pt_a, pt_b]
      by_contra hnot
      push Not at hnot
      have hx_a : a < x.val.toReal := lt_of_le_of_ne ha_le fun heq ↦
        hnot.1 (by rw [heq, ENNReal.ofReal_toReal hx_ne])
      have hx_b : x.val.toReal < b := lt_of_le_of_ne hb_ge fun heq ↦
        hnot.2 (by rw [← heq, ENNReal.ofReal_toReal hx_ne])
      let d : ℝ := min (x.val.toReal - a) (b - x.val.toReal)
      have hd_pos : 0 < d := lt_min (by linarith) (by linarith)
      obtain ⟨n, hn⟩ := exists_nat_one_div_lt (show 0 < d / ((b - a) / 3) by positivity)
      have hη_lt : η n < d := by
        calc η n = ((b - a) / 3) * (1 / ((n : ℝ) + 1)) := by dsimp only [η]; ring
          _ < ((b - a) / 3) * (d / ((b - a) / 3)) := by gcongr
          _ = d := by field_simp
      have hx_mem : x ∈ T_n n := by
        dsimp only [T_n, mem_ofPred_eq]
        rw [← ENNReal.ofReal_toReal hx_ne]
        exact ⟨ENNReal.ofReal_le_ofReal (by linarith [hη_lt.trans_le (min_le_left _ _)]),
          ENNReal.ofReal_le_ofReal (by linarith [hη_lt.trans_le (min_le_right _ _)])⟩
      exact (mem_iInter.mp hx n).2 hx_mem
    have hE_null : (γ : Measure (Set.Ioi (0 : ℝ≥0∞))) (⋂ n : ℕ, E n) = 0 :=
      measure_mono_null hE_inter_sub (measure_union_null hγa hγb)
    have hE_lim : Tendsto (fun n ↦ (γ : Measure (Set.Ioi (0 : ℝ≥0∞))) (E n)) atTop (𝓝 0) := by
      have h1 := tendsto_measure_iInter_atTop (fun n ↦ (hE_meas n).nullMeasurableSet) hE_anti
        ⟨0, hE_fin⟩
      rwa [hE_null] at h1
    have hE_real_lim :
        Tendsto (fun n ↦ b ^ 2 * (γ : Measure (Set.Ioi (0 : ℝ≥0∞))).real (E n)) atTop (𝓝 0) := by
      have h2 := (ENNReal.tendsto_toReal ENNReal.zero_ne_top).comp hE_lim
      simp only [ENNReal.toReal_zero, Measure.real_def] at h2 ⊢
      simpa using h2.const_mul (b ^ 2)
    obtain ⟨n, hn⟩ := (hE_real_lim.eventually (gt_mem_nhds (half_pos hδ))).exists
    let χ := rayTrapezoid a (a + η n) (b - η n) b ha (by linarith [hη_pos n])
      (by linarith [hη_le n]) (by linarith [hη_pos n])
    let f := raySqMul χ (tsupport_rayTrapezoid_subset _ _ _ _)
    have hf_le_ind (μ : LocallyFiniteMeasure (Set.Ioi (0 : ℝ≥0∞))) :
        ∫ r, f r ∂(μ : Measure (Set.Ioi (0 : ℝ≥0∞))) ≤
          ∫ r in S, r.val.toReal ^ 2 ∂(μ : Measure (Set.Ioi (0 : ℝ≥0∞))) := by
      rw [← integral_indicator hS_meas]
      refine integral_mono f.integrable
        ((integrableOn_sq_Icc_of_locallyFinite μ ha hab).integrable_indicator hS_meas) fun x ↦ ?_
      by_cases hx : x ∈ S
      · rw [indicator_of_mem hx, raySqMul_apply]
        exact mul_le_of_le_one_right (sq_nonneg _) (rayTrapezoid_le_one _ _ _ _ x)
      · have hx_not_supp : x ∉ tsupport χ := fun hm ↦
          hx (tsupport_rayTrapezoid_subset _ _ _ _ hm)
        rw [indicator_of_notMem hx, raySqMul_apply,
          image_eq_zero_of_notMem_tsupport hx_not_supp, mul_zero]
    have hf_close : I - δ / 2 < ∫ r, f r ∂(γ : Measure (Set.Ioi (0 : ℝ≥0∞))) := by
      have hdiff : I - ∫ r, f r ∂(γ : Measure (Set.Ioi (0 : ℝ≥0∞))) =
          ∫ r in E n, (r.val.toReal ^ 2 - f r) ∂(γ : Measure (Set.Ioi (0 : ℝ≥0∞))) := by
        have hind : I = ∫ r, S.indicator (fun x ↦ x.val.toReal ^ 2) r
            ∂(γ : Measure (Set.Ioi (0 : ℝ≥0∞))) :=
          (integral_indicator hS_meas).symm
        rw [hind, ← integral_sub
          ((integrableOn_sq_Icc_of_locallyFinite γ ha hab).integrable_indicator hS_meas)
          f.integrable, ← integral_indicator (hE_meas n)]
        refine integral_congr_ae (ae_of_all _ fun x ↦ ?_)
        change S.indicator (fun x ↦ x.val.toReal ^ 2) x - f x =
          (E n).indicator (fun r ↦ r.val.toReal ^ 2 - f r) x
        by_cases hxS : x ∈ S
        · by_cases hxT : x ∈ T_n n
          · have hxE : x ∉ E n := fun he ↦ he.2 hxT
            rw [indicator_of_mem hxS, indicator_of_notMem hxE, raySqMul_apply,
              rayTrapezoid_eq_one _ _ _ _ hxT.1 hxT.2, mul_one, sub_self]
          · rw [indicator_of_mem hxS, indicator_of_mem (⟨hxS, hxT⟩ : x ∈ E n)]
        · have hx_not_supp : x ∉ tsupport χ := fun hm ↦
            hxS (tsupport_rayTrapezoid_subset _ _ _ _ hm)
          have hxE : x ∉ E n := fun he ↦ hxS he.1
          rw [indicator_of_notMem hxS, indicator_of_notMem hxE, raySqMul_apply,
            image_eq_zero_of_notMem_tsupport hx_not_supp, mul_zero, sub_zero]
      have hbound_En : ∫ r in E n, (r.val.toReal ^ 2 - f r) ∂(γ : Measure (Set.Ioi (0 : ℝ≥0∞))) ≤
          b ^ 2 * (γ : Measure (Set.Ioi (0 : ℝ≥0∞))).real (E n) := by
        have hEn_fin : (γ : Measure (Set.Ioi (0 : ℝ≥0∞))) (E n) < ∞ :=
          (measure_mono (fun _ hx ↦ hE_anti (Nat.zero_le n) hx)).trans_lt hE_fin.lt_top
        have hind_bd :
            ∫ r in E n, (r.val.toReal ^ 2 - f r) ∂(γ : Measure (Set.Ioi (0 : ℝ≥0∞))) ≤
              ∫ _ in E n, b ^ 2 ∂(γ : Measure (Set.Ioi (0 : ℝ≥0∞))) := by
          refine setIntegral_mono_on
            (((integrableOn_sq_Icc_of_locallyFinite γ ha hab).mono_set Set.sdiff_subset).sub
              f.integrable.integrableOn)
            (integrableOn_const (hs := hEn_fin.ne)) (hE_meas n) fun x hx ↦ ?_
          have hxb : x.val.toReal ≤ b := by
            rw [← ENNReal.toReal_ofReal (ha.trans hab_lt).le]
            exact ENNReal.toReal_mono ENNReal.ofReal_ne_top hx.1.2
          have hsq : x.val.toReal ^ 2 ≤ b ^ 2 :=
            sq_le_sq' (by linarith [ENNReal.toReal_nonneg (a := x.val)]) hxb
          have hf_nn : 0 ≤ f x := by
            rw [raySqMul_apply]
            exact mul_nonneg (sq_nonneg _) (rayTrapezoid_nonneg _ _ _ _ x)
          linarith
        rwa [setIntegral_const, smul_eq_mul, mul_comm] at hind_bd
      linarith
    have hvague := ((tendsto_iff_forall_integral_tendsto.mp h) f).eventually
      (Ioi_mem_nhds hf_close)
    filter_upwards [hvague] with i hi
    linarith [hf_le_ind (γs i)]

/-- Vague convergence on `Set.Ioi (0 : ℝ≥0∞)` implies convergence of the second-moment Bochner
integral over any compact real interval `[a, b]` (`0 < a ≤ b`) whose endpoints have zero
`γ`-measure. -/
theorem tendsto_setIntegral_sq_Icc_of_vague {ι : Type*} {l : Filter ι}
    {γs : ι → LocallyFiniteMeasure (Set.Ioi (0 : ℝ≥0∞))}
    {γ : LocallyFiniteMeasure (Set.Ioi (0 : ℝ≥0∞))} (h : Tendsto γs l (𝓝 γ))
    {a b : ℝ} (ha : 0 < a) (hab : a ≤ b)
    (hγa : (γ : Measure (Set.Ioi (0 : ℝ≥0∞))) {⟨ENNReal.ofReal a, ENNReal.ofReal_pos.mpr ha⟩} = 0)
    (hγb : (γ : Measure (Set.Ioi (0 : ℝ≥0∞)))
        {⟨ENNReal.ofReal b, ENNReal.ofReal_pos.mpr (ha.trans_le hab)⟩} = 0) :
    Tendsto
      (fun i ↦
        ∫ r in {x : Set.Ioi (0 : ℝ≥0∞) | ENNReal.ofReal a ≤ x.val ∧ x.val ≤ ENNReal.ofReal b},
          r.val.toReal ^ 2 ∂(γs i : Measure (Set.Ioi (0 : ℝ≥0∞)))) l
      (𝓝 (∫ r in {x : Set.Ioi (0 : ℝ≥0∞) | ENNReal.ofReal a ≤ x.val ∧ x.val ≤ ENNReal.ofReal b},
          r.val.toReal ^ 2 ∂(γ : Measure (Set.Ioi (0 : ℝ≥0∞))))) := by
  rw [Metric.tendsto_nhds]
  intro δ hδ
  filter_upwards [eventually_setIntegral_sq_Icc_lt_of_vague h ha hab hδ,
    eventually_lt_setIntegral_sq_Icc_of_vague h ha hab hδ hγa hγb] with i hi_up hi_lo
  rw [Real.dist_eq, abs_lt]
  exact ⟨by linarith, by linarith⟩

/-- Vague convergence on `Set.Ioi (0 : ℝ≥0∞)` implies convergence of the second-moment `lintegral`
over any compact real interval `[a, b]` (`0 < a ≤ b`) whose endpoints have zero `γ`-measure. -/
theorem tendsto_setLIntegral_sq_Icc_of_vague {ι : Type*} {l : Filter ι}
    {γs : ι → LocallyFiniteMeasure (Set.Ioi (0 : ℝ≥0∞))}
    {γ : LocallyFiniteMeasure (Set.Ioi (0 : ℝ≥0∞))} (h : Tendsto γs l (𝓝 γ))
    {a b : ℝ} (ha : 0 < a) (hab : a ≤ b)
    (hγa : (γ : Measure (Set.Ioi (0 : ℝ≥0∞))) {⟨ENNReal.ofReal a, ENNReal.ofReal_pos.mpr ha⟩} = 0)
    (hγb : (γ : Measure (Set.Ioi (0 : ℝ≥0∞)))
        {⟨ENNReal.ofReal b, ENNReal.ofReal_pos.mpr (ha.trans_le hab)⟩} = 0) :
    Tendsto
      (fun i ↦
        ∫⁻ r in {x : Set.Ioi (0 : ℝ≥0∞) | ENNReal.ofReal a ≤ x.val ∧ x.val ≤ ENNReal.ofReal b},
          ENNReal.ofReal (r.val.toReal ^ 2) ∂(γs i : Measure (Set.Ioi (0 : ℝ≥0∞)))) l
      (𝓝 (∫⁻ r in {x : Set.Ioi (0 : ℝ≥0∞) | ENNReal.ofReal a ≤ x.val ∧ x.val ≤ ENNReal.ofReal b},
          ENNReal.ofReal (r.val.toReal ^ 2) ∂(γ : Measure (Set.Ioi (0 : ℝ≥0∞))))) := by
  have hcont := ENNReal.tendsto_ofReal (tendsto_setIntegral_sq_Icc_of_vague h ha hab hγa hγb)
  have h_eq (μ : LocallyFiniteMeasure (Set.Ioi (0 : ℝ≥0∞))) :
      ENNReal.ofReal
          (∫ r in {x : Set.Ioi (0 : ℝ≥0∞) | ENNReal.ofReal a ≤ x.val ∧ x.val ≤ ENNReal.ofReal b},
            r.val.toReal ^ 2 ∂(μ : Measure (Set.Ioi (0 : ℝ≥0∞)))) =
        ∫⁻ r in {x : Set.Ioi (0 : ℝ≥0∞) | ENNReal.ofReal a ≤ x.val ∧ x.val ≤ ENNReal.ofReal b},
          ENNReal.ofReal (r.val.toReal ^ 2) ∂(μ : Measure (Set.Ioi (0 : ℝ≥0∞))) :=
    ofReal_integral_eq_lintegral_ofReal (integrableOn_sq_Icc_of_locallyFinite μ ha hab)
      (ae_of_all _ fun _ ↦ sq_nonneg _)
  simpa only [h_eq] using hcont

/-- Specialization of `tendsto_setIntegral_sq_Icc_of_vague` to `paretoRayLFMeasure α hα`. -/
theorem tendsto_setIntegral_sq_Icc_paretoRay_of_vague {ι : Type*} {l : Filter ι}
    {γs : ι → LocallyFiniteMeasure (Set.Ioi (0 : ℝ≥0∞))}
    {α : ℝ} (hα : 0 < α) (h : Tendsto γs l (𝓝 (paretoRayLFMeasure α hα)))
    {a b : ℝ} (ha : 0 < a) (hab : a ≤ b) :
    Tendsto
      (fun i ↦
        ∫ r in {x : Set.Ioi (0 : ℝ≥0∞) | ENNReal.ofReal a ≤ x.val ∧ x.val ≤ ENNReal.ofReal b},
          r.val.toReal ^ 2 ∂(γs i : Measure (Set.Ioi (0 : ℝ≥0∞)))) l
      (𝓝 (∫ r in {x : Set.Ioi (0 : ℝ≥0∞) | ENNReal.ofReal a ≤ x.val ∧ x.val ≤ ENNReal.ofReal b},
          r.val.toReal ^ 2 ∂paretoRayMeasure α)) := by
  rw [← paretoRayLFMeasure_toMeasure α hα]
  exact tendsto_setIntegral_sq_Icc_of_vague h ha hab (by simp [paretoRayMeasure_singleton])
    (by simp [paretoRayMeasure_singleton])

/-- Specialization of `tendsto_setLIntegral_sq_Icc_of_vague` to `paretoRayLFMeasure α hα`. -/
theorem tendsto_setLIntegral_sq_Icc_paretoRay_of_vague {ι : Type*} {l : Filter ι}
    {γs : ι → LocallyFiniteMeasure (Set.Ioi (0 : ℝ≥0∞))}
    {α : ℝ} (hα : 0 < α) (h : Tendsto γs l (𝓝 (paretoRayLFMeasure α hα)))
    {a b : ℝ} (ha : 0 < a) (hab : a ≤ b) :
    Tendsto
      (fun i ↦
        ∫⁻ r in {x : Set.Ioi (0 : ℝ≥0∞) | ENNReal.ofReal a ≤ x.val ∧ x.val ≤ ENNReal.ofReal b},
          ENNReal.ofReal (r.val.toReal ^ 2) ∂(γs i : Measure (Set.Ioi (0 : ℝ≥0∞)))) l
      (𝓝 (∫⁻ r in {x : Set.Ioi (0 : ℝ≥0∞) | ENNReal.ofReal a ≤ x.val ∧ x.val ≤ ENNReal.ofReal b},
          ENNReal.ofReal (r.val.toReal ^ 2) ∂paretoRayMeasure α)) := by
  rw [← paretoRayLFMeasure_toMeasure α hα]
  exact tendsto_setLIntegral_sq_Icc_of_vague h ha hab (by simp [paretoRayMeasure_singleton])
    (by simp [paretoRayMeasure_singleton])

/-- Vague `ContinuousAt` of the bounded-interval second-moment functional at any locally finite
measure `γ` assigning zero mass to the endpoints `a` and `b`. -/
theorem continuousAt_setIntegral_sq_Icc_of_null_endpoints
    (γ : LocallyFiniteMeasure (Set.Ioi (0 : ℝ≥0∞))) {a b : ℝ} (ha : 0 < a) (hab : a ≤ b)
    (hγa : (γ : Measure (Set.Ioi (0 : ℝ≥0∞))) {⟨ENNReal.ofReal a, ENNReal.ofReal_pos.mpr ha⟩} = 0)
    (hγb : (γ : Measure (Set.Ioi (0 : ℝ≥0∞)))
        {⟨ENNReal.ofReal b, ENNReal.ofReal_pos.mpr (ha.trans_le hab)⟩} = 0) :
    ContinuousAt
      (fun ν : LocallyFiniteMeasure (Set.Ioi (0 : ℝ≥0∞)) ↦
        ∫ r in {x : Set.Ioi (0 : ℝ≥0∞) | ENNReal.ofReal a ≤ x.val ∧ x.val ≤ ENNReal.ofReal b},
          r.val.toReal ^ 2 ∂(ν : Measure (Set.Ioi (0 : ℝ≥0∞))))
      γ :=
  tendsto_setIntegral_sq_Icc_of_vague tendsto_id ha hab hγa hγb

/-- Vague `ContinuousAt` of the bounded-interval second-moment functional at `paretoRayLFMeasure α
hα`. -/
theorem continuousAt_setIntegral_sq_Icc_paretoRay {α a b : ℝ} (hα : 0 < α) (ha : 0 < a)
    (hab : a ≤ b) :
    ContinuousAt
      (fun ν : LocallyFiniteMeasure (Set.Ioi (0 : ℝ≥0∞)) ↦
        ∫ r in {x : Set.Ioi (0 : ℝ≥0∞) | ENNReal.ofReal a ≤ x.val ∧ x.val ≤ ENNReal.ofReal b},
          r.val.toReal ^ 2 ∂(ν : Measure (Set.Ioi (0 : ℝ≥0∞))))
      (paretoRayLFMeasure α hα) :=
  continuousAt_setIntegral_sq_Icc_of_null_endpoints (paretoRayLFMeasure α hα) ha hab
    (by simp [paretoRayMeasure_singleton]) (by simp [paretoRayMeasure_singleton])

private lemma tendsto_paretoRay_add_dirac_of_weight_tendsto_zero {c : ℕ → ℝ≥0}
    (hc : Tendsto (fun n ↦ (c n : ℝ)) atTop (𝓝 0)) (x : ℕ → Set.Ioi (0 : ℝ≥0∞)) :
    Tendsto (fun n ↦ paretoRayLFMeasure 3 (by norm_num) + c n • dirac (x n))
      atTop (𝓝 (paretoRayLFMeasure 3 (by norm_num))) := by
  have : IsLocallyFiniteMeasure (paretoRayMeasure 3) :=
    isLocallyFiniteMeasure_paretoRayMeasure (by norm_num)
  rw [tendsto_iff_forall_integral_tendsto]
  intro f
  let M : ℝ := ‖f.toBoundedContinuousFunction‖
  have hbd (y : Set.Ioi (0 : ℝ≥0∞)) : |f y| ≤ M :=
    f.toBoundedContinuousFunction.norm_coe_le_norm y
  have hint_eq (n : ℕ) :
      ∫ y, f y ∂((paretoRayLFMeasure 3 (by norm_num) + c n • dirac (x n) :
          LocallyFiniteMeasure (Set.Ioi (0 : ℝ≥0∞))) : Measure (Set.Ioi (0 : ℝ≥0∞))) =
        ∫ y, f y ∂paretoRayMeasure 3 + (c n : ℝ) * f (x n) := by
    have hf1 : Integrable (f : Set.Ioi (0 : ℝ≥0∞) → ℝ) (paretoRayMeasure 3) := f.integrable
    have hf2 : Integrable (f : Set.Ioi (0 : ℝ≥0∞) → ℝ) (c n • Measure.dirac (x n)) :=
      (f.toBoundedContinuousFunction.integrable (Measure.dirac (x n))).smul_measure
        ENNReal.coe_ne_top
    simp only [toMeasure_add, toMeasure_smul, toMeasure_dirac, paretoRayLFMeasure_toMeasure]
    rw [integral_add_measure hf1 hf2, integral_smul_nnreal_measure, NNReal.smul_def, smul_eq_mul,
      integral_dirac' (f : Set.Ioi (0 : ℝ≥0∞) → ℝ) (x n) f.continuous.stronglyMeasurable]
  simp_rw [hint_eq, paretoRayLFMeasure_toMeasure]
  have hrem : Tendsto (fun n ↦ (c n : ℝ) * f (x n)) atTop (𝓝 0) := by
    have hM : Tendsto (fun n ↦ (c n : ℝ) * M) atTop (𝓝 0) := by simpa using hc.mul_const M
    rw [Metric.tendsto_nhds] at hM ⊢
    intro ε hε
    filter_upwards [hM ε hε] with n hn
    rw [Real.dist_eq, sub_zero] at hn ⊢
    have hle : |(c n : ℝ) * f (x n)| ≤ (c n : ℝ) * M := by
      rw [abs_mul, abs_of_nonneg (NNReal.coe_nonneg _)]
      exact mul_le_mul_of_nonneg_left (hbd (x n)) (NNReal.coe_nonneg _)
    rw [abs_of_nonneg (mul_nonneg (NNReal.coe_nonneg _) (norm_nonneg _))] at hn
    exact hle.trans_lt hn
  simpa using tendsto_const_nhds.add hrem

private lemma integrableOn_paretoRay_add_dirac_Ici (c : ℝ≥0) (x : Set.Ioi (0 : ℝ≥0∞)) :
    IntegrableOn (fun r : Set.Ioi (0 : ℝ≥0∞) ↦ r.val.toReal ^ 2) {y | (1 : ℝ≥0∞) ≤ y.val}
      ((paretoRayLFMeasure 3 (by norm_num) + c • dirac x :
          LocallyFiniteMeasure (Set.Ioi (0 : ℝ≥0∞))) : Measure (Set.Ioi (0 : ℝ≥0∞))) := by
  let S₁ : Set (Set.Ioi (0 : ℝ≥0∞)) := {y | (1 : ℝ≥0∞) ≤ y.val}
  have hint_p : IntegrableOn (fun r : Set.Ioi (0 : ℝ≥0∞) ↦ r.val.toReal ^ 2) S₁
      (paretoRayMeasure 3) := by
    simpa [S₁] using integrableOn_sq_paretoRayMeasure_Ici (α := 3) (a := 1) (by norm_num) one_pos
  have hint_d : IntegrableOn (fun r : Set.Ioi (0 : ℝ≥0∞) ↦ r.val.toReal ^ 2) S₁
      (c • Measure.dirac x) := by
    rw [IntegrableOn, Measure.restrict_smul]
    exact ((integrable_dirac (by simp)).mono_measure Measure.restrict_le_self).smul_measure
      ENNReal.coe_ne_top
  simp only [toMeasure_add, toMeasure_smul, toMeasure_dirac, paretoRayLFMeasure_toMeasure]
  exact hint_p.add_measure hint_d

private lemma setIntegral_paretoRay_add_dirac_Ici (c : ℝ≥0) (r₀ : ℝ) (hr₀ : 1 ≤ r₀) :
    ∫ r in {y : Set.Ioi (0 : ℝ≥0∞) | (1 : ℝ≥0∞) ≤ y.val}, r.val.toReal ^ 2
      ∂((paretoRayLFMeasure 3 (by norm_num) +
          c • dirac (realToIoiENNReal r₀) :
          LocallyFiniteMeasure (Set.Ioi (0 : ℝ≥0∞))) : Measure (Set.Ioi (0 : ℝ≥0∞))) =
      3 + (c : ℝ) * r₀ ^ 2 := by
  let S₁ : Set (Set.Ioi (0 : ℝ≥0∞)) := {y | (1 : ℝ≥0∞) ≤ y.val}
  have hS₁_meas : MeasurableSet S₁ :=
    (isClosed_le continuous_const continuous_subtypeVal).measurableSet
  have hmeas_sq : Measurable (fun r : Set.Ioi (0 : ℝ≥0∞) ↦ r.val.toReal ^ 2) := by fun_prop
  have hr₀_pos : 0 < r₀ := zero_lt_one.trans_le hr₀
  have hx_mem : realToIoiENNReal r₀ ∈ S₁ := by
    dsimp only [S₁, mem_ofPred_eq]
    rw [realToIoiENNReal_of_pos hr₀_pos]
    simpa using ENNReal.ofReal_le_ofReal hr₀
  have hint_p : Integrable (fun r : Set.Ioi (0 : ℝ≥0∞) ↦ r.val.toReal ^ 2)
      ((paretoRayMeasure 3).restrict S₁) := by
    simpa [IntegrableOn, S₁] using
      integrableOn_sq_paretoRayMeasure_Ici (α := 3) (a := 1) (by norm_num) one_pos
  have hint_d : Integrable (fun r : Set.Ioi (0 : ℝ≥0∞) ↦ r.val.toReal ^ 2)
      ((c • Measure.dirac (realToIoiENNReal r₀)).restrict S₁) := by
    rw [Measure.restrict_smul]
    exact ((integrable_dirac (by simp)).mono_measure Measure.restrict_le_self).smul_measure
      ENNReal.coe_ne_top
  simp only [toMeasure_add, toMeasure_smul, toMeasure_dirac, paretoRayLFMeasure_toMeasure,
    Measure.restrict_add]
  rw [integral_add_measure hint_p hint_d, Measure.restrict_smul, integral_smul_nnreal_measure,
    NNReal.smul_def, smul_eq_mul, setIntegral_sq_paretoRayMeasure_Ici_three_one,
    setIntegral_dirac' hmeas_sq.stronglyMeasurable (realToIoiENNReal r₀) hS₁_meas,
    ite_eq_left_iff.mpr (fun h ↦ absurd hx_mem h),
    toReal_val_realToIoiENNReal_of_pos hr₀_pos]

/-- **Unbounded-interval `lintegral` counterexample on `[1, ∞]`**: there exists a sequence of
locally finite measures `γ_n` converging vaguely to `paretoRayLFMeasure 3` whose second-moment
`lintegral` over `{x | 1 ≤ x.val}` equals `4` for every `n`, while the limit measure has
second-moment `lintegral` `3`. -/
theorem exists_tendsto_vague_paretoRay_not_tendsto_setLint_sq_Ici_one :
    ∃ γs : ℕ → LocallyFiniteMeasure (Set.Ioi (0 : ℝ≥0∞)),
      Tendsto γs atTop (𝓝 (paretoRayLFMeasure 3 (by norm_num))) ∧
      (∀ n : ℕ, ∫⁻ r in {x : Set.Ioi (0 : ℝ≥0∞) | (1 : ℝ≥0∞) ≤ x.val},
        ENNReal.ofReal (r.val.toReal ^ 2) ∂(γs n : Measure (Set.Ioi (0 : ℝ≥0∞))) = 4) ∧
      ¬ Tendsto (fun n ↦ ∫⁻ r in {x : Set.Ioi (0 : ℝ≥0∞) | (1 : ℝ≥0∞) ≤ x.val},
          ENNReal.ofReal (r.val.toReal ^ 2) ∂(γs n : Measure (Set.Ioi (0 : ℝ≥0∞)))) atTop
          (𝓝 (∫⁻ r in {x : Set.Ioi (0 : ℝ≥0∞) | (1 : ℝ≥0∞) ≤ x.val},
            ENNReal.ofReal (r.val.toReal ^ 2)
            ∂(paretoRayLFMeasure 3 (by norm_num) : Measure (Set.Ioi (0 : ℝ≥0∞))))) := by
  let c : ℕ → ℝ≥0 := fun n ↦ (1 / ((n : ℝ) + 1) ^ 2).toNNReal
  let γs : ℕ → LocallyFiniteMeasure (Set.Ioi (0 : ℝ≥0∞)) :=
    fun n ↦ paretoRayLFMeasure 3 (by norm_num) + c n • dirac (realToIoiENNReal ((n : ℝ) + 1))
  have hc_lim : Tendsto (fun n ↦ (c n : ℝ)) atTop (𝓝 0) := by
    have heq : (fun n : ℕ ↦ (c n : ℝ)) = fun n : ℕ ↦ ((n : ℝ) + 1)⁻¹ ^ 2 := by
      ext n; dsimp only [c]; rw [Real.coe_toNNReal _ (by positivity), one_div, inv_pow]
    rw [heq]
    have h1 : Tendsto (fun n : ℕ ↦ ((n : ℝ) + 1)⁻¹) atTop (𝓝 0) := by
      simpa [one_div] using tendsto_one_div_add_atTop_nhds_zero_nat (𝕜 := ℝ)
    simpa using h1.pow 2
  have hvague : Tendsto γs atTop (𝓝 (paretoRayLFMeasure 3 (by norm_num))) :=
    tendsto_paretoRay_add_dirac_of_weight_tendsto_zero hc_lim _
  have hval (n : ℕ) :
      ∫⁻ r in {x : Set.Ioi (0 : ℝ≥0∞) | (1 : ℝ≥0∞) ≤ x.val},
        ENNReal.ofReal (r.val.toReal ^ 2) ∂(γs n : Measure (Set.Ioi (0 : ℝ≥0∞))) = 4 := by
    have hint_n := integrableOn_paretoRay_add_dirac_Ici (c n) (realToIoiENNReal ((n : ℝ) + 1))
    have h1 := ofReal_integral_eq_lintegral_ofReal hint_n (ae_of_all _ fun _ ↦ sq_nonneg _)
    rw [setIntegral_paretoRay_add_dirac_Ici (c n) ((n : ℝ) + 1) (by linarith)] at h1
    have hc_mul : (c n : ℝ) * ((n : ℝ) + 1) ^ 2 = 1 := by
      dsimp only [c]; rw [Real.coe_toNNReal _ (by positivity)]
      have hne : ((n : ℝ) + 1) ^ 2 ≠ 0 := by positivity
      field_simp [hne]
    rw [hc_mul, show (3 : ℝ) + 1 = 4 by norm_num] at h1; rw [← h1]; norm_num
  refine ⟨γs, hvague, hval, fun hlim ↦ ?_⟩
  simp_rw [hval, paretoRayLFMeasure_toMeasure,
    setLIntegral_sq_paretoRayMeasure_Ici_three_one] at hlim
  have h34 : (3 : ℝ≥0∞) = 4 := tendsto_nhds_unique hlim tendsto_const_nhds
  norm_num at h34

/-- **Unbounded-interval finite-Bochner counterexample on `[1, ∞]`**: the same vaguely convergent
sequence `γ_n` has finite second moment (`IntegrableOn`) on `{x | 1 ≤ x.val}` for every `n`, with
constant Bochner integral `4 ≠ 3`. -/
theorem exists_tendsto_vague_paretoRay_not_tendsto_setIntegral_sq_Ici_one :
    ∃ γs : ℕ → LocallyFiniteMeasure (Set.Ioi (0 : ℝ≥0∞)),
      Tendsto γs atTop (𝓝 (paretoRayLFMeasure 3 (by norm_num))) ∧
      (∀ n : ℕ, IntegrableOn (fun r : Set.Ioi (0 : ℝ≥0∞) ↦ r.val.toReal ^ 2)
        {x | (1 : ℝ≥0∞) ≤ x.val} (γs n : Measure (Set.Ioi (0 : ℝ≥0∞)))) ∧
      (∀ n : ℕ, ∫ r in {x : Set.Ioi (0 : ℝ≥0∞) | (1 : ℝ≥0∞) ≤ x.val}, r.val.toReal ^ 2
        ∂(γs n : Measure (Set.Ioi (0 : ℝ≥0∞))) = 4) ∧
      ¬ Tendsto (fun n ↦ ∫ r in {x : Set.Ioi (0 : ℝ≥0∞) | (1 : ℝ≥0∞) ≤ x.val}, r.val.toReal ^ 2
          ∂(γs n : Measure (Set.Ioi (0 : ℝ≥0∞)))) atTop
          (𝓝 (∫ r in {x : Set.Ioi (0 : ℝ≥0∞) | (1 : ℝ≥0∞) ≤ x.val}, r.val.toReal ^ 2
            ∂(paretoRayLFMeasure 3 (by norm_num) : Measure (Set.Ioi (0 : ℝ≥0∞))))) := by
  let c : ℕ → ℝ≥0 := fun n ↦ (1 / ((n : ℝ) + 1) ^ 2).toNNReal
  let γs : ℕ → LocallyFiniteMeasure (Set.Ioi (0 : ℝ≥0∞)) :=
    fun n ↦ paretoRayLFMeasure 3 (by norm_num) + c n • dirac (realToIoiENNReal ((n : ℝ) + 1))
  have hc_lim : Tendsto (fun n ↦ (c n : ℝ)) atTop (𝓝 0) := by
    have heq : (fun n : ℕ ↦ (c n : ℝ)) = fun n : ℕ ↦ ((n : ℝ) + 1)⁻¹ ^ 2 := by
      ext n; dsimp only [c]; rw [Real.coe_toNNReal _ (by positivity), one_div, inv_pow]
    rw [heq]
    have h1 : Tendsto (fun n : ℕ ↦ ((n : ℝ) + 1)⁻¹) atTop (𝓝 0) := by
      simpa [one_div] using tendsto_one_div_add_atTop_nhds_zero_nat (𝕜 := ℝ)
    simpa using h1.pow 2
  have hval (n : ℕ) : ∫ r in {x : Set.Ioi (0 : ℝ≥0∞) | (1 : ℝ≥0∞) ≤ x.val}, r.val.toReal ^ 2
      ∂(γs n : Measure (Set.Ioi (0 : ℝ≥0∞))) = 4 := by
    rw [setIntegral_paretoRay_add_dirac_Ici (c n) ((n : ℝ) + 1) (by linarith)]
    dsimp only [c]; rw [Real.coe_toNNReal _ (by positivity)]
    have hne : ((n : ℝ) + 1) ^ 2 ≠ 0 := by positivity
    field_simp [hne]; norm_num
  refine ⟨γs, tendsto_paretoRay_add_dirac_of_weight_tendsto_zero hc_lim _,
    fun n ↦ integrableOn_paretoRay_add_dirac_Ici (c n) (realToIoiENNReal ((n : ℝ) + 1)), hval,
    fun hlim ↦ ?_⟩
  simp_rw [hval, paretoRayLFMeasure_toMeasure,
    setIntegral_sq_paretoRayMeasure_Ici_three_one] at hlim
  have h34 : (3 : ℝ) = 4 := tendsto_nhds_unique hlim tendsto_const_nhds
  norm_num at h34

/-- **Unbounded-interval blow-up counterexample on `[1, ∞]`**: weighting the escaping point mass
at `n + 1` by `(n + 1)⁻¹` preserves vague convergence to `paretoRayLFMeasure 3` and finite
second moment at every index `n`, while the second moment over `{x | 1 ≤ x.val}` equals
`3 + (n + 1)` and diverges to `+∞`. -/
theorem exists_tendsto_vague_paretoRay_tendsto_atTop_setIntegral_sq_Ici_one :
    ∃ γs : ℕ → LocallyFiniteMeasure (Set.Ioi (0 : ℝ≥0∞)),
      Tendsto γs atTop (𝓝 (paretoRayLFMeasure 3 (by norm_num))) ∧
      (∀ n : ℕ, IntegrableOn (fun r : Set.Ioi (0 : ℝ≥0∞) ↦ r.val.toReal ^ 2)
        {x | (1 : ℝ≥0∞) ≤ x.val} (γs n : Measure (Set.Ioi (0 : ℝ≥0∞)))) ∧
      (∀ n : ℕ, ∫ r in {x : Set.Ioi (0 : ℝ≥0∞) | (1 : ℝ≥0∞) ≤ x.val}, r.val.toReal ^ 2
        ∂(γs n : Measure (Set.Ioi (0 : ℝ≥0∞))) = 3 + ((n : ℝ) + 1)) ∧
      Tendsto (fun n ↦ ∫ r in {x : Set.Ioi (0 : ℝ≥0∞) | (1 : ℝ≥0∞) ≤ x.val}, r.val.toReal ^ 2
        ∂(γs n : Measure (Set.Ioi (0 : ℝ≥0∞)))) atTop atTop := by
  let c : ℕ → ℝ≥0 := fun n ↦ (1 / ((n : ℝ) + 1)).toNNReal
  let γs : ℕ → LocallyFiniteMeasure (Set.Ioi (0 : ℝ≥0∞)) :=
    fun n ↦ paretoRayLFMeasure 3 (by norm_num) + c n • dirac (realToIoiENNReal ((n : ℝ) + 1))
  have hc_lim : Tendsto (fun n ↦ (c n : ℝ)) atTop (𝓝 0) := by
    have heq : (fun n : ℕ ↦ (c n : ℝ)) = fun n : ℕ ↦ 1 / ((n : ℝ) + 1) := by
      ext n; dsimp only [c]; rw [Real.coe_toNNReal _ (by positivity)]
    exact heq ▸ tendsto_one_div_add_atTop_nhds_zero_nat
  have hval (n : ℕ) : ∫ r in {x : Set.Ioi (0 : ℝ≥0∞) | (1 : ℝ≥0∞) ≤ x.val}, r.val.toReal ^ 2
      ∂(γs n : Measure (Set.Ioi (0 : ℝ≥0∞))) = 3 + ((n : ℝ) + 1) := by
    rw [setIntegral_paretoRay_add_dirac_Ici (c n) ((n : ℝ) + 1) (by linarith)]
    dsimp only [c]; rw [Real.coe_toNNReal _ (by positivity)]
    have hne : (n : ℝ) + 1 ≠ 0 := by positivity
    field_simp [hne]
  refine ⟨γs, tendsto_paretoRay_add_dirac_of_weight_tendsto_zero hc_lim _,
    fun n ↦ integrableOn_paretoRay_add_dirac_Ici (c n) (realToIoiENNReal ((n : ℝ) + 1)), hval, ?_⟩
  simp_rw [hval]
  exact tendsto_const_nhds.add_atTop (tendsto_natCast_atTop_atTop.atTop_add tendsto_const_nhds)

end SecondMoment

end LocallyFiniteMeasure

end MeasureTheory

end

end
