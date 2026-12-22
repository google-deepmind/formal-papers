module

public import PaperLib.Probability.StochasticGeometry.CampbellMecke.Basic
public import PaperLib.Probability.StochasticGeometry.CampbellMecke.Covariance
public import PaperLib.Probability.StochasticGeometry.CampbellMecke.FactorialMoment
public import PaperLib.Probability.StochasticGeometry.CampbellMecke.Mecke
public import Mathlib.MeasureTheory.Function.Floor
public import Mathlib.Probability.ProductMeasure
public import TauCeti.MeasureTheory.Measure.NNReal
public import TauCeti.Probability.PointProcess.OccurrenceTime.Gap
public import TauCeti.Probability.PointProcess.OccurrenceTime.Stopping
public import TauCeti.Probability.PointProcess.Poisson.IntegerValued

import PaperLib.Probability.PointProcess.PoissonConfigMeasure
import Mathlib.Probability.Independence.InfinitePi
import TauCeti.Probability.Independence.InfinitePi

/-!
# Ulam–Harris Hawkes–Oakes Cluster Tree and Point Measure

Constructs the canonical Galton–Watson / Hawkes–Oakes branching cluster tree on Ulam–Harris words
`List ℕ` indexed by child arrival configurations `Measure ℝ≥0`, establishes subtree self-similarity
and mutual independence under `Measure.infinitePi`, reconstructs finite integer-valued point
measures on `ℝ≥0` from their `occurrenceTime` sequences, and defines the cluster point measure
`clusterMeasure`, total cluster size `clusterSize`, and depth-`d` truncations `clusterSizeLe`.

## Main declarations

- `ProbabilityTheory.offspringIntensity`, `ProbabilityTheory.hawkesClusterLaw`,
  `ProbabilityTheory.clusterBirthTime`, `ProbabilityTheory.clusterSubtree`
- `ProbabilityTheory.measurePreserving_clusterSubtree`,
  `ProbabilityTheory.iIndepFun_clusterSubtree`, `ProbabilityTheory.indepFun_root_clusterSubtree`,
  `ProbabilityTheory.map_root_prod_clusterSubtree`
- `ProbabilityTheory.occurrenceTime_lt_top_iff_of_isIntegerValued`,
  `ProbabilityTheory.eq_sum_range_dirac_occurrenceTime`
- `ProbabilityTheory.clusterMeasure`, `ProbabilityTheory.clusterSizeENN`,
  `ProbabilityTheory.clusterSize`, `ProbabilityTheory.clusterSizeLe`,
  `ProbabilityTheory.clusterMeasure_eq_dirac_add_sum`, `ProbabilityTheory.clusterSizeLe_succ`
-/

public section
noncomputable section

open Filter Function MeasureTheory ProbabilityTheory Real Set TauCeti TauCeti.Probability
open scoped ENNReal NNReal Topology

namespace ProbabilityTheory

/-! ### 1. Offspring Intensity, Infinite-Product Cluster Law, and Subtree Decomposition -/

/-- Offspring arrival intensity measure on `ℝ≥0` associated with a causal kernel `φ : ℝ → ℝ`. -/
def offspringIntensity (φ : ℝ → ℝ) : Measure ℝ≥0 :=
  nnvolume.withDensity fun t : ℝ≥0 ↦ ENNReal.ofReal (φ (t : ℝ))

/-- Definitional unfolding of `offspringIntensity`. -/
theorem offspringIntensity_def (φ : ℝ → ℝ) :
    offspringIntensity φ = nnvolume.withDensity fun t : ℝ≥0 ↦ ENNReal.ofReal (φ (t : ℝ)) := (rfl)

@[simp, grind =] theorem offspringIntensity_apply (φ : ℝ → ℝ) {s : Set ℝ≥0} (hs : MeasurableSet s) :
    offspringIntensity φ s = ∫⁻ t in s, ENNReal.ofReal (φ (t : ℝ)) ∂nnvolume :=
  withDensity_apply _ hs

/-- `offspringIntensity φ` is `σ`-finite for every `φ : ℝ → ℝ`. -/
instance instSigmaFiniteOffspringIntensity (φ : ℝ → ℝ) :
    SigmaFinite (offspringIntensity φ) := by
  rw [offspringIntensity_def]; infer_instance

/-- The offspring intensity measure is atomless (`NullSingletonClass`) for any kernel `φ`. -/
instance instNullSingletonClassOffspringIntensity (φ : ℝ → ℝ) :
    NullSingletonClass (offspringIntensity φ) := by
  rw [offspringIntensity_def]; infer_instance

/-- Total mass of `offspringIntensity φ` over `ℝ≥0` for measurable nonnegative integrable `φ`. -/
theorem offspringIntensity_univ {φ : ℝ → ℝ} (hφ : Measurable φ) (hφ₀ : ∀ t ≥ 0, 0 ≤ φ t)
    (hφi : IntegrableOn φ (Ici 0)) :
    offspringIntensity φ univ = ENNReal.ofReal (∫ t in Ici 0, φ t) := by
  have hint : Integrable (fun t : ℝ≥0 ↦ φ (t : ℝ)) nnvolume :=
    (integrable_map_measure hφ.aestronglyMeasurable
      NNReal.continuous_coe.measurable.aemeasurable).mp (by rwa [map_coe_nnvolume])
  rw [offspringIntensity_apply φ .univ, Measure.restrict_univ,
    ← ofReal_integral_eq_lintegral_ofReal hint
      (Eventually.of_forall fun t ↦ hφ₀ (t : ℝ) t.coe_nonneg),
    ← map_coe_nnvolume,
    integral_map NNReal.continuous_coe.measurable.aemeasurable hφ.aestronglyMeasurable]

/-- `offspringIntensity φ` is a finite measure whenever `φ` is measurable, nonnegative on `[0, ∞)`,
and integrable on `[0, ∞)`. -/
theorem isFiniteMeasure_offspringIntensity {φ : ℝ → ℝ} (hφ : Measurable φ)
    (hφ₀ : ∀ t ≥ 0, 0 ≤ φ t) (hφi : IntegrableOn φ (Ici 0)) :
    IsFiniteMeasure (offspringIntensity φ) :=
  ⟨by rw [offspringIntensity_univ hφ hφ₀ hφi]; exact ENNReal.ofReal_lt_top⟩

/-- Infinite-product Ulam–Harris Hawkes–Oakes cluster law on `List ℕ → Measure ℝ≥0`, assigning
i.i.d. offspring Poisson processes `(offspringIntensity φ).poissonLaw` to each vertex. -/
def hawkesClusterLaw (φ : ℝ → ℝ) : Measure (List ℕ → Measure ℝ≥0) :=
  Measure.infinitePi fun _ : List ℕ ↦ (offspringIntensity φ).poissonLaw

/-- Definitional unfolding of `hawkesClusterLaw`. -/
theorem hawkesClusterLaw_def (φ : ℝ → ℝ) :
    hawkesClusterLaw φ = Measure.infinitePi fun _ : List ℕ ↦ (offspringIntensity φ).poissonLaw :=
  (rfl)

/-- `hawkesClusterLaw φ` is a probability measure for every `φ : ℝ → ℝ`. -/
instance instIsProbabilityMeasureHawkesClusterLaw (φ : ℝ → ℝ) :
    IsProbabilityMeasure (hawkesClusterLaw φ) := by
  rw [hawkesClusterLaw_def]; infer_instance

/-- Birth time `clusterBirthTime ω u ∈ ℝ≥0∞` of node `u : List ℕ` in the Ulam–Harris cluster tree
`ω : List ℕ → Measure ℝ≥0`, where `[]` is born at `0` and `i :: u` is the `i`-th child of `u`. -/
def clusterBirthTime (ω : List ℕ → Measure ℝ≥0) : List ℕ → ℝ≥0∞
  | [] => 0
  | i :: u => clusterBirthTime ω u + (ω u).occurrenceTime i

/-- Definitional unfolding of `clusterBirthTime`. -/
theorem clusterBirthTime_def (ω : List ℕ → Measure ℝ≥0) :
    clusterBirthTime ω = fun
      | [] => 0
      | i :: u => clusterBirthTime ω u + (ω u).occurrenceTime i := by
  ext (_ | ⟨i, u⟩) <;> rfl

@[simp, grind =] theorem clusterBirthTime_nil (ω : List ℕ → Measure ℝ≥0) :
    clusterBirthTime ω [] = 0 := (rfl)

@[simp, grind =] theorem clusterBirthTime_cons (ω : List ℕ → Measure ℝ≥0) (i : ℕ) (u : List ℕ) :
    clusterBirthTime ω (i :: u) = clusterBirthTime ω u + (ω u).occurrenceTime i := (rfl)

/-- For every fixed Ulam–Harris word `u : List ℕ`, `ω ↦ clusterBirthTime ω u` is measurable. -/
@[fun_prop] theorem measurable_clusterBirthTime (u : List ℕ) :
    Measurable fun ω : List ℕ → Measure ℝ≥0 ↦ clusterBirthTime ω u := by
  induction u with
  | nil => exact measurable_const
  | cons i u ih =>
    change Measurable fun ω : List ℕ → Measure ℝ≥0 ↦ clusterBirthTime ω u + (ω u).occurrenceTime i
    exact Measurable.add ih ((Measure.measurable_occurrenceTime i).comp (measurable_pi_apply u))

/-- Subtree shift `clusterSubtree i ω : List ℕ → Measure ℝ≥0` rooted at the `i`-th child `[i]` of
the immigrant `[]`, mapping `u ↦ ω (u ++ [i])`. -/
def clusterSubtree (i : ℕ) (ω : List ℕ → Measure ℝ≥0) : List ℕ → Measure ℝ≥0 :=
  fun u ↦ ω (u ++ [i])

/-- Definitional unfolding of `clusterSubtree`. -/
theorem clusterSubtree_def (i : ℕ) (ω : List ℕ → Measure ℝ≥0) :
    clusterSubtree i ω = fun u ↦ ω (u ++ [i]) := (rfl)

@[simp, grind =] theorem clusterSubtree_apply (i : ℕ) (ω : List ℕ → Measure ℝ≥0) (u : List ℕ) :
    clusterSubtree i ω u = ω (u ++ [i]) := (rfl)

/-- Measurability of the `i`-th subtree projection `clusterSubtree i`. -/
@[fun_prop] theorem measurable_clusterSubtree (i : ℕ) :
    Measurable (clusterSubtree i) :=
  measurable_pi_iff.mpr fun u ↦ measurable_pi_apply (u ++ [i])

/-- Birth-time shift identity along the `i`-th subtree:
`clusterBirthTime ω (u ++ [i]) = (ω []).occurrenceTime i + clusterBirthTime (clusterSubtree i ω) u`.
-/
theorem clusterBirthTime_append_singleton (ω : List ℕ → Measure ℝ≥0) (i : ℕ) (u : List ℕ) :
    clusterBirthTime ω (u ++ [i]) =
      (ω []).occurrenceTime i + clusterBirthTime (clusterSubtree i ω) u := by
  induction u with
  | nil => simp
  | cons j u ih =>
    simp only [List.cons_append, clusterBirthTime_cons, ih, clusterSubtree_apply, add_assoc]

/-- Each subtree projection `clusterSubtree i` preserves `hawkesClusterLaw φ`. -/
theorem measurePreserving_clusterSubtree (φ : ℝ → ℝ) (i : ℕ) :
    MeasurePreserving (clusterSubtree i) (hawkesClusterLaw φ) (hawkesClusterLaw φ) := by
  refine ⟨measurable_clusterSubtree i, ?_⟩
  rw [hawkesClusterLaw_def]
  exact Measure.map_infinitePi_infinitePi_of_inj
    (f := fun u : List ℕ ↦ u ++ [i]) (fun _ _ h ↦ List.append_inj_left' h rfl)

/-- Under `hawkesClusterLaw φ`, the subtrees `(clusterSubtree i)_{i : ℕ}` are mutually
independent. -/
theorem iIndepFun_clusterSubtree (φ : ℝ → ℝ) :
    iIndepFun clusterSubtree (hawkesClusterLaw φ) := by
  have hinj : Function.Injective (fun p : ℕ × List ℕ ↦ p.2 ++ [p.1]) := by
    rintro ⟨i₁, u₁⟩ ⟨i₂, u₂⟩ h
    obtain ⟨hu, hi⟩ := List.append_inj' h rfl
    exact Prod.ext (List.singleton_inj.mp hi) hu
  have hmap : (hawkesClusterLaw φ).map (fun ω (i : ℕ) (u : List ℕ) ↦ ω (u ++ [i])) =
      Measure.infinitePi (fun _ : ℕ ↦ hawkesClusterLaw φ) := by
    have h1 := Measure.map_infinitePi_infinitePi_of_inj
      (P := fun _ : List ℕ ↦ (offspringIntensity φ).poissonLaw) hinj
    have hcurry := Measure.infinitePi_map_curry
      (μ := fun (_ : ℕ) (_ : List ℕ) ↦ (offspringIntensity φ).poissonLaw)
    rw [hawkesClusterLaw_def]
    have hcomp : (fun ω (i : ℕ) (u : List ℕ) ↦ ω (u ++ [i])) =
        (MeasurableEquiv.curry ℕ (List ℕ) (Measure ℝ≥0)) ∘
          (fun (ω : List ℕ → Measure ℝ≥0) (p : ℕ × List ℕ) ↦ ω (p.2 ++ [p.1])) := rfl
    rw [hcomp, ← Measure.map_map (MeasurableEquiv.curry _ _ _).measurable (by fun_prop), h1, hcurry]
  rw [iIndepFun_iff_map_fun_eq_infinitePi_map (fun i ↦ measurable_clusterSubtree i)]
  simp_rw [(measurePreserving_clusterSubtree φ _).map_eq]
  exact hmap

/-- Under `hawkesClusterLaw φ`, the root offspring configuration `ω ↦ ω []` is independent of the
entire sequence of subtrees `ω ↦ (fun i : ℕ ↦ clusterSubtree i ω)`. -/
theorem indepFun_root_clusterSubtree (φ : ℝ → ℝ) :
    IndepFun (fun ω : List ℕ → Measure ℝ≥0 ↦ ω [])
      (fun ω (i : ℕ) ↦ clusterSubtree i ω) (hawkesClusterLaw φ) := by
  let S : Set (List ℕ) := {[]}
  let T : Set (List ℕ) := {w | ∃ i u, w = u ++ [i]}
  have hST : Disjoint S T := by
    rw [Set.disjoint_left]
    rintro _ rfl ⟨i, u, h⟩
    cases u <;> simp at h
  have hind := indepFun_domRestrict_infinitePi
    (fun _ : List ℕ ↦ (offspringIntensity φ).poissonLaw) hST
  have h1 : Measurable fun x : S → Measure ℝ≥0 ↦ x ⟨[], rfl⟩ := measurable_pi_apply _
  have h2 : Measurable fun (y : T → Measure ℝ≥0) (i : ℕ) (u : List ℕ) ↦
      y ⟨u ++ [i], ⟨i, u, rfl⟩⟩ :=
    measurable_pi_iff.mpr fun i ↦ measurable_pi_iff.mpr fun u ↦ measurable_pi_apply _
  rw [hawkesClusterLaw_def]
  exact hind.comp h1 h2

/-- Under `hawkesClusterLaw φ`, the joint law of `(ω [], fun i ↦ clusterSubtree i ω)` is the
product `(offspringIntensity φ).poissonLaw.prod (Measure.infinitePi fun _ ↦ hawkesClusterLaw φ)`. -/
theorem map_root_prod_clusterSubtree (φ : ℝ → ℝ) :
    (hawkesClusterLaw φ).map (fun ω ↦ (ω [], fun i : ℕ ↦ clusterSubtree i ω)) =
      ((offspringIntensity φ).poissonLaw).prod
        (Measure.infinitePi fun _ : ℕ ↦ hawkesClusterLaw φ) := by
  have hm1 : Measurable fun ω : List ℕ → Measure ℝ≥0 ↦ ω [] := measurable_pi_apply []
  have hm2 : Measurable fun (ω : List ℕ → Measure ℝ≥0) (i : ℕ) ↦ clusterSubtree i ω :=
    measurable_pi_iff.mpr measurable_clusterSubtree
  rw [(indepFun_root_clusterSubtree φ).map_prod_eq_prod_map_map hm1.aemeasurable hm2.aemeasurable]
  congr 1
  · rw [hawkesClusterLaw_def, Measure.infinitePi_map_eval]
  · rw [(iIndepFun_iff_map_fun_eq_infinitePi_map measurable_clusterSubtree).mp
      (iIndepFun_clusterSubtree φ)]
    simp_rw [(measurePreserving_clusterSubtree φ _).map_eq]

/-! ### 2. Occurrence-Time Reconstruction, `clusterMeasure`, and Depth Truncations -/

/-- For a finite integer-valued measure `ν` on `ℝ≥0`, the `i`-th occurrence time is finite if and
only if `i < ⌊(ν univ).toNNReal⌋₊`. -/
theorem occurrenceTime_lt_top_iff_of_isIntegerValued (ν : Measure ℝ≥0) [IsFiniteMeasure ν]
    (hint : ν.IsIntegerValued) (i : ℕ) :
    ν.occurrenceTime i < ∞ ↔ i < ⌊(ν univ).toNNReal⌋₊ := by
  obtain ⟨k, hk⟩ := hint.exists_eq_natCast MeasurableSet.univ (measure_lt_top ν univ)
  have hk_floor : ⌊(ν univ).toNNReal⌋₊ = k := by simp [hk]
  rw [hk_floor, lt_top_iff_ne_top, Ne, Measure.occurrenceTime_eq_top_iff, not_forall]
  constructor
  · rintro ⟨t, ht⟩
    have hle : (i + 1 : ℝ≥0∞) ≤ k := by
      rw [← hk]
      exact (not_lt.mp ht).trans (measure_mono (subset_univ _))
    exact Nat.succ_le_iff.mp (by exact_mod_cast hle)
  · intro hik
    have hmono : Monotone fun n : ℕ ↦ Iic (n : ℝ≥0) :=
      fun _ _ hmn ↦ Iic_subset_Iic.mpr (by exact_mod_cast hmn)
    have hsup : ⨆ n : ℕ, ν (Iic (n : ℝ≥0)) = ν univ := by
      rw [← hmono.measure_iUnion]
      congr 1; ext x; simp only [mem_iUnion, mem_Iic, mem_univ, iff_true]
      exact exists_nat_ge x
    have hlt : (i : ℝ≥0∞) < ⨆ n : ℕ, ν (Iic (n : ℝ≥0)) := by rw [hsup, hk]; exact_mod_cast hik
    obtain ⟨n, hn⟩ := lt_iSup_iff.mp hlt
    obtain ⟨m, hm⟩ := hint.exists_eq_natCast measurableSet_Iic (measure_lt_top ν _)
    refine ⟨n, not_lt.mpr ?_⟩
    rw [hm] at hn ⊢
    have him : i < m := by exact_mod_cast hn
    exact_mod_cast Nat.succ_le_of_lt him

/-- Every finite integer-valued measure `ν` on `ℝ≥0` equals the finite sum of Dirac masses at its
first `⌊(ν univ).toNNReal⌋₊` occurrence times. -/
theorem eq_sum_range_dirac_occurrenceTime (ν : Measure ℝ≥0) [IsFiniteMeasure ν]
    (hint : ν.IsIntegerValued) :
    ν = ∑ i ∈ Finset.range ⌊(ν univ).toNNReal⌋₊,
      Measure.dirac (ν.occurrenceTime i).toNNReal := by
  let k := ⌊(ν univ).toNNReal⌋₊
  refine Measure.ext_of_Iic ν _ fun t ↦ ?_
  obtain ⟨m, hm⟩ := hint.exists_eq_natCast measurableSet_Iic (measure_lt_top ν _)
  have hmk : m ≤ k := by
    obtain ⟨k₀, hk₀⟩ := hint.exists_eq_natCast MeasurableSet.univ (measure_lt_top ν univ)
    have hk_eq : k = k₀ := by simp [k, hk₀]
    rw [hk_eq]
    have hle : (m : ℝ≥0∞) ≤ k₀ := by rw [← hm, ← hk₀]; exact measure_mono (subset_univ _)
    exact_mod_cast hle
  rw [hm, sum_apply]
  have hiff (i : ℕ) (hi : i ∈ Finset.range k) :
      Measure.dirac (ν.occurrenceTime i).toNNReal (Iic t) = if i < m then 1 else 0 := by
    have hfin : ν.occurrenceTime i < ∞ :=
      (occurrenceTime_lt_top_iff_of_isIntegerValued ν hint i).mpr (Finset.mem_range.mp hi)
    rw [Measure.dirac_apply' _ measurableSet_Iic]
    have hle_iff : (ν.occurrenceTime i).toNNReal ≤ t ↔ i < m := by
      rw [← ENNReal.coe_le_coe, ENNReal.coe_toNNReal hfin.ne, ν.occurrenceTime_le_iff, hm]
      exact_mod_cast Nat.succ_le_iff
    by_cases him : i < m
    · simp [Set.indicator_of_mem (mem_Iic.mpr (hle_iff.mpr him)), him]
    · simp [Set.indicator_of_notMem (mt mem_Iic.mp (mt hle_iff.mp him)), him]
  rw [Finset.sum_congr rfl hiff, Finset.sum_ite, Finset.sum_const_zero, add_zero,
    Finset.sum_const, nsmul_one]
  have hcard : ((Finset.range k).filter (· < m)).card = m := by
    rw [show (Finset.range k).filter (· < m) = Finset.range m by
      ext i; simp only [Finset.mem_filter, Finset.mem_range]; omega, Finset.card_range]
  rw [hcard]

/-- Point measure on `ℝ` of all finite birth times in the Ulam–Harris cluster tree `ω`. -/
def clusterMeasure (ω : List ℕ → Measure ℝ≥0) : Measure ℝ :=
  Measure.sum fun u : List ℕ ↦
    if clusterBirthTime ω u ≠ ∞ then Measure.dirac (clusterBirthTime ω u).toReal else 0

/-- Definitional unfolding of `clusterMeasure`. -/
theorem clusterMeasure_def (ω : List ℕ → Measure ℝ≥0) :
    clusterMeasure ω = Measure.sum fun u : List ℕ ↦
      if clusterBirthTime ω u ≠ ∞ then Measure.dirac (clusterBirthTime ω u).toReal else 0 := (rfl)

@[simp, grind =] theorem clusterMeasure_apply (ω : List ℕ → Measure ℝ≥0) {s : Set ℝ}
    (hs : MeasurableSet s) :
    clusterMeasure ω s = ∑' u : List ℕ,
      if clusterBirthTime ω u ≠ ∞ then s.indicator 1 (clusterBirthTime ω u).toReal else 0 := by
  rw [clusterMeasure_def, Measure.sum_apply _ hs]
  refine tsum_congr fun u ↦ ?_
  by_cases hu : clusterBirthTime ω u ≠ ∞
  · simp [hu, Measure.dirac_apply' _ hs]
  · simp [hu]

/-- Giry measurability of `ω ↦ clusterMeasure ω`. -/
@[fun_prop] theorem measurable_clusterMeasure :
    Measurable clusterMeasure := by
  refine Measure.measurable_of_measurable_coe _ fun s hs ↦ ?_
  simp_rw [clusterMeasure_apply _ hs]
  refine Measurable.tsum fun u ↦ Measurable.ite ?_ ?_ measurable_const
  · exact (measurableSet_singleton ∞).compl.preimage (measurable_clusterBirthTime u)
  · exact (measurable_const.indicator hs).comp
      (ENNReal.measurable_toReal.comp (measurable_clusterBirthTime u))

/-- Every atom of `clusterMeasure ω` lies in `[0, ∞)`, so `clusterMeasure ω (Iio 0) = 0`. -/
theorem clusterMeasure_Iio_zero (ω : List ℕ → Measure ℝ≥0) :
    clusterMeasure ω (Iio 0) = 0 := by
  rw [clusterMeasure_apply ω measurableSet_Iio, tsum_eq_zero_iff]
  intro u
  split_ifs with hu
  · exact Set.indicator_of_notMem (not_lt.mpr ENNReal.toReal_nonneg) _
  · rfl

/-- Extended-real total cluster size `clusterSizeENN ω := clusterMeasure ω univ`. -/
def clusterSizeENN (ω : List ℕ → Measure ℝ≥0) : ℝ≥0∞ :=
  clusterMeasure ω univ

/-- Definitional unfolding of `clusterSizeENN`. -/
theorem clusterSizeENN_def (ω : List ℕ → Measure ℝ≥0) :
    clusterSizeENN ω = clusterMeasure ω univ := (rfl)

/-- `clusterSizeENN ω` equals the series over `u : List ℕ` of `[clusterBirthTime ω u ≠ ∞]`. -/
theorem clusterSizeENN_eq_tsum (ω : List ℕ → Measure ℝ≥0) :
    clusterSizeENN ω = ∑' u : List ℕ, if clusterBirthTime ω u ≠ ∞ then 1 else 0 := by
  rw [clusterSizeENN_def, clusterMeasure_apply ω .univ]
  simp

/-- Measurability of `clusterSizeENN`. -/
@[fun_prop] theorem measurable_clusterSizeENN :
    Measurable clusterSizeENN :=
  (Measure.measurable_coe .univ).comp measurable_clusterMeasure

/-- Real-valued total cluster size `clusterSize ω := (clusterSizeENN ω).toReal`. -/
def clusterSize (ω : List ℕ → Measure ℝ≥0) : ℝ :=
  (clusterSizeENN ω).toReal

/-- Definitional unfolding of `clusterSize`. -/
theorem clusterSize_def (ω : List ℕ → Measure ℝ≥0) :
    clusterSize ω = (clusterSizeENN ω).toReal := (rfl)

/-- Measurability of `clusterSize`. -/
@[fun_prop] theorem measurable_clusterSize :
    Measurable clusterSize :=
  ENNReal.measurable_toReal.comp measurable_clusterSizeENN

/-- Nonnegativity of `clusterSize ω`. -/
theorem clusterSize_nonneg (ω : List ℕ → Measure ℝ≥0) : 0 ≤ clusterSize ω :=
  ENNReal.toReal_nonneg

/-- Since the immigrant root `[]` is born at `0 < ∞`, `1 ≤ clusterSizeENN ω`. -/
theorem one_le_clusterSizeENN (ω : List ℕ → Measure ℝ≥0) : 1 ≤ clusterSizeENN ω := by
  rw [clusterSizeENN_eq_tsum]
  exact (by simp : (1 : ℝ≥0∞) = if clusterBirthTime ω [] ≠ ∞ then 1 else 0) ▸
    le_tsum (fun u : List ℕ ↦ if clusterBirthTime ω u ≠ ∞ then (1 : ℝ≥0∞) else 0) []

/-- When `clusterSizeENN ω < ∞`, `1 ≤ clusterSize ω`. -/
theorem one_le_clusterSize {ω : List ℕ → Measure ℝ≥0} (hfin : clusterSizeENN ω < ∞) :
    1 ≤ clusterSize ω := by
  rw [clusterSize_def, ← ENNReal.toReal_one]
  exact ENNReal.toReal_mono hfin.ne (one_le_clusterSizeENN ω)

/-- Depth-`d` truncated extended-real cluster size counting nodes `u` of generation `u.length ≤ d`
with finite birth time. -/
def clusterSizeLe (d : ℕ) (ω : List ℕ → Measure ℝ≥0) : ℝ≥0∞ :=
  ∑' u : {u : List ℕ // u.length ≤ d}, if clusterBirthTime ω u.val ≠ ∞ then 1 else 0

/-- Definitional unfolding of `clusterSizeLe`. -/
theorem clusterSizeLe_def (d : ℕ) (ω : List ℕ → Measure ℝ≥0) :
    clusterSizeLe d ω =
      ∑' u : {u : List ℕ // u.length ≤ d}, if clusterBirthTime ω u.val ≠ ∞ then 1 else 0 := (rfl)

/-- Measurability of `clusterSizeLe d`. -/
@[fun_prop] theorem measurable_clusterSizeLe (d : ℕ) :
    Measurable (clusterSizeLe d) := by
  refine Measurable.tsum fun u ↦ Measurable.ite ?_ measurable_const measurable_const
  exact (measurableSet_singleton ∞).compl.preimage (measurable_clusterBirthTime u.val)

/-- At depth `0`, only the root `[]` has length `≤ 0`, so `clusterSizeLe 0 ω = 1`. -/
@[simp, grind =] theorem clusterSizeLe_zero (ω : List ℕ → Measure ℝ≥0) :
    clusterSizeLe 0 ω = 1 := by
  let u₀ : {u : List ℕ // u.length ≤ 0} := ⟨[], le_rfl⟩
  rw [clusterSizeLe_def, tsum_eq_single u₀]
  · simp [u₀]
  · rintro ⟨u, hu⟩ hne
    exact False.elim (hne (Subtype.ext (List.eq_nil_of_length_eq_zero (Nat.eq_zero_of_le_zero hu))))

private lemma tsum_list_eq_nil_add (f : List ℕ → ℝ≥0∞) :
    (∑' w : List ℕ, f w) = f [] + ∑' i : ℕ, ∑' u : List ℕ, f (u ++ [i]) := by
  have h1 := (CompleteLattice.summable.tsum_add_tsum_compl (s := ({[]} : Set (List ℕ)))
    (f := f) CompleteLattice.summable).symm
  rw [h1]
  congr 1
  · rw [tsum_singleton]
  · let e : (ℕ × List ℕ) ≃ ↑(({[]} : Set (List ℕ))ᶜ) :=
      { toFun := fun ⟨i, u⟩ ↦ ⟨u ++ [i], by simp⟩
        invFun := fun ⟨w, hw⟩ ↦ match h : w.reverse with
          | [] => absurd (List.reverse_eq_nil_iff.mp h) (by simpa using hw)
          | i :: v => (i, v.reverse)
        left_inv := fun ⟨i, u⟩ ↦ by
          dsimp only; split
          · rename_i heq; simp at heq
          · rename_i j v heq; simp only [List.reverse_append, List.reverse_cons,
              List.reverse_nil, List.nil_append, List.singleton_append, List.cons.injEq] at heq
            rcases heq with ⟨rfl, hv⟩
            simp [← hv]
        right_inv := fun ⟨w, hw⟩ ↦ by
          apply Subtype.ext; dsimp only; split
          · rename_i heq; exact absurd (List.reverse_eq_nil_iff.mp heq) (by simpa using hw)
          · rename_i i v heq
            have hr := congrArg List.reverse heq
            simpa using hr.symm }
    rw [← e.tsum_eq]
    simpa [e] using tsum_prod (f := fun (i : ℕ) (u : List ℕ) ↦ f (u ++ [i]))

private lemma tsum_list_depth_eq_nil_add (d : ℕ) (f : List ℕ → ℝ≥0∞) :
    (∑' w : {w : List ℕ // w.length ≤ d + 1}, f w.val) =
      f [] + ∑' i : ℕ, ∑' u : {u : List ℕ // u.length ≤ d}, f (u.val ++ [i]) := by
  let w₀ : {w : List ℕ // w.length ≤ d + 1} := ⟨[], Nat.zero_le _⟩
  have h1 := (CompleteLattice.summable.tsum_add_tsum_compl (s := ({w₀} : Set _))
    (f := fun w : {w : List ℕ // w.length ≤ d + 1} ↦ f w.val)
    CompleteLattice.summable).symm
  rw [h1]
  congr 1
  · simp [w₀]
  · let e : (ℕ × {u : List ℕ // u.length ≤ d}) ≃ ↑(({w₀} : Set _)ᶜ) :=
      { toFun := fun ⟨i, ⟨u, hu⟩⟩ ↦ ⟨⟨u ++ [i], by simp [hu]⟩, by simp [w₀]⟩
        invFun := fun ⟨⟨w, hw⟩, hne⟩ ↦ match h : w.reverse with
          | [] => absurd (List.reverse_eq_nil_iff.mp h) (by simpa [w₀] using hne)
          | i :: v => (i, ⟨v.reverse, by
              have hl : w.reverse.length ≤ d + 1 := by simpa using hw
              rw [h] at hl; simpa using Nat.le_of_succ_le_succ hl⟩)
        left_inv := fun ⟨i, ⟨u, hu⟩⟩ ↦ by
          dsimp only; split
          · rename_i heq; simp at heq
          · rename_i j v heq; simp only [List.reverse_append, List.reverse_cons,
              List.reverse_nil, List.nil_append, List.singleton_append, List.cons.injEq] at heq
            rcases heq with ⟨rfl, hv⟩
            ext <;> simp [← hv]
        right_inv := fun ⟨⟨w, hw⟩, hne⟩ ↦ by
          apply Subtype.ext; apply Subtype.ext; dsimp only; split
          · rename_i heq; exact absurd (List.reverse_eq_nil_iff.mp heq) (by simpa [w₀] using hne)
          · rename_i i v heq
            have hr := congrArg List.reverse heq
            simpa using hr.symm }
    rw [← e.tsum_eq]
    simpa [e] using tsum_prod (f :=
        fun (i : ℕ) (u : {u : List ℕ // u.length ≤ d}) ↦ f (u.val ++ [i]))

/-- Exact 1-step branching recursion for `clusterSizeLe`:
`clusterSizeLe (d + 1) ω = 1 + ∑' i, if (ω []).occurrenceTime i ≠ ∞ then ... else 0`. -/
theorem clusterSizeLe_succ (d : ℕ) (ω : List ℕ → Measure ℝ≥0) :
    clusterSizeLe (d + 1) ω = 1 + ∑' i : ℕ,
      if (ω []).occurrenceTime i ≠ ∞ then clusterSizeLe d (clusterSubtree i ω) else 0 := by
  rw [clusterSizeLe_def, tsum_list_depth_eq_nil_add d
    (fun w ↦ if clusterBirthTime ω w ≠ ∞ then (1 : ℝ≥0∞) else 0)]
  simp only [clusterBirthTime_nil, ne_eq, ENNReal.zero_ne_top, not_false_eq_true, ↓reduceIte]
  congr 1
  refine tsum_congr fun i ↦ ?_
  split_ifs with hi
  · simp [clusterBirthTime_append_singleton, hi]
  · rw [clusterSizeLe_def]
    refine tsum_congr fun u ↦ ?_
    simp [clusterBirthTime_append_singleton, ENNReal.add_eq_top, hi]

/-- Exact 1-step branching decomposition of `clusterMeasure ω`: a unit atom at `0` plus the
shifted subtree point measures at each finite root child arrival time. -/
theorem clusterMeasure_eq_dirac_add_sum (ω : List ℕ → Measure ℝ≥0) :
    clusterMeasure ω = Measure.dirac 0 + Measure.sum fun i : ℕ ↦
      if (ω []).occurrenceTime i ≠ ∞ then
        (clusterMeasure (clusterSubtree i ω)).map (· + ((ω []).occurrenceTime i).toReal)
      else 0 := by
  ext s hs
  rw [clusterMeasure_apply ω hs, tsum_list_eq_nil_add, add_apply, Measure.dirac_apply' _ hs,
    Measure.sum_apply _ hs]
  simp only [clusterBirthTime_nil, ne_eq, ENNReal.zero_ne_top, not_false_eq_true, ↓reduceIte,
    ENNReal.toReal_zero]
  congr 1
  refine tsum_congr fun i ↦ ?_
  split_ifs with hi
  · simp [clusterBirthTime_append_singleton, hi]
  · rw [Measure.map_apply (measurable_add_const _) hs,
      clusterMeasure_apply _ (hs.preimage (measurable_add_const _))]
    refine tsum_congr fun u ↦ ?_
    by_cases hu : clusterBirthTime (clusterSubtree i ω) u ≠ ∞
    · have hsum : (ω []).occurrenceTime i + clusterBirthTime (clusterSubtree i ω) u ≠ ∞ := by
        simp [ENNReal.add_eq_top, hi, hu]
      rw [clusterBirthTime_append_singleton, ite_eq_left_of_eq_true _ _ (eq_true hsum),
        ite_eq_left_of_eq_true _ _ (eq_true hu), ENNReal.toReal_add hi hu,
        add_comm ((ω []).occurrenceTime i).toReal]
      rfl
    · push Not at hu
      simp [clusterBirthTime_append_singleton, hu]

/-- Monotonicity of `d ↦ clusterSizeLe d ω`. -/
theorem monotone_clusterSizeLe (ω : List ℕ → Measure ℝ≥0) :
    Monotone fun d : ℕ ↦ clusterSizeLe d ω := by
  intro d₁ d₂ hd
  let emb : {u : List ℕ // u.length ≤ d₁} → {u : List ℕ // u.length ≤ d₂} :=
    fun ⟨u, hu⟩ ↦ ⟨u, hu.trans hd⟩
  have hemb : Function.Injective emb := fun ⟨_, _⟩ ⟨_, _⟩ h ↦ Subtype.ext (Subtype.mk.inj h)
  simpa only [clusterSizeLe_def] using
    tsum_comp_le_tsum_of_injective hemb
      (fun u : {u : List ℕ // u.length ≤
          d₂} ↦ if clusterBirthTime ω u.val ≠ ∞ then (1 : ℝ≥0∞) else 0)

/-- As `d → ∞`, `clusterSizeLe d ω` increases to `clusterSizeENN ω`. -/
theorem iSup_clusterSizeLe (ω : List ℕ → Measure ℝ≥0) :
    (⨆ d : ℕ, clusterSizeLe d ω) = clusterSizeENN ω := by
  rw [clusterSizeENN_eq_tsum]
  refine le_antisymm ?_ ?_
  · refine iSup_le fun d ↦ ?_
    simpa only [clusterSizeLe_def] using
      tsum_comp_le_tsum_of_injective Subtype.val_injective
        (fun u : List ℕ ↦ if clusterBirthTime ω u ≠ ∞ then (1 : ℝ≥0∞) else 0)
  · rw [tsum_eq_iSup_sum]
    refine iSup_le fun s ↦ ?_
    let d := s.sup List.length
    refine le_iSup_of_le d ?_
    rw [clusterSizeLe_def]
    let emb : {u // u ∈ s} ↪ {u : List ℕ // u.length ≤ d} :=
      ⟨fun ⟨u, hu⟩ ↦ ⟨u, Finset.le_sup hu⟩,
        fun ⟨_, _⟩ ⟨_, _⟩ h ↦ Subtype.ext (Subtype.mk.inj h)⟩
    calc ∑ u ∈ s, (if clusterBirthTime ω u ≠ ∞ then (1 : ℝ≥0∞) else 0)
        = ∑ u ∈ s.attach.map emb,
            (if clusterBirthTime ω u.val ≠ ∞ then (1 : ℝ≥0∞) else 0) := by
          rw [Finset.sum_map, ← s.sum_attach]; rfl
      _ ≤ ∑' u : {u : List ℕ // u.length ≤ d},
            if clusterBirthTime ω u.val ≠ ∞ then (1 : ℝ≥0∞) else 0 :=
          sum_le_tsum (s.attach.map emb)

/-- Under `hawkesClusterLaw φ`, `ω ↦ ω []` is a Poisson random measure with intensity
`offspringIntensity φ`. -/
theorem isPoissonRandomMeasure_root (φ : ℝ → ℝ) :
    IsPoissonRandomMeasure (hawkesClusterLaw φ)
      (fun ω : List ℕ → Measure ℝ≥0 ↦ ω []) (offspringIntensity φ) := by
  have hm : Measurable fun ω : List ℕ → Measure ℝ≥0 ↦ ω [] := measurable_pi_apply []
  exact (isPoissonRandomMeasure_poissonLaw (offspringIntensity φ)).of_identDistrib hm
    ⟨measurable_id.aemeasurable, hm.aemeasurable, by
      rw [Measure.map_id, hawkesClusterLaw_def, Measure.infinitePi_map_eval]⟩

/-- Almost-sure finite-range representation of `clusterSizeLe (d + 1)` under `hawkesClusterLaw φ`
when `φ` is measurable, nonnegative, and integrable on `[0, ∞)`. -/
theorem ae_clusterSizeLe_succ_eq_sum_range {φ : ℝ → ℝ} (hφ : Measurable φ)
    (hφ₀ : ∀ t ≥ 0, 0 ≤ φ t) (hφi : IntegrableOn φ (Ici 0)) (d : ℕ) :
    ∀ᵐ ω ∂hawkesClusterLaw φ,
      clusterSizeLe (d + 1) ω = 1 + ∑ i ∈ Finset.range ⌊(ω [] univ).toNNReal⌋₊,
        clusterSizeLe d (clusterSubtree i ω) := by
  have := isFiniteMeasure_offspringIntensity hφ hφ₀ hφi
  have hp := isPoissonRandomMeasure_root φ
  filter_upwards [hp.ae_lt_top .univ (measure_lt_top _ _), hp.ae_isIntegerValued] with ω hfin hint
  have : IsFiniteMeasure (ω []) := ⟨hfin⟩
  let s := Finset.range ⌊(ω [] univ).toNNReal⌋₊
  let f : ℕ → ℝ≥0∞ := fun i ↦
    if (ω []).occurrenceTime i ≠ ∞ then clusterSizeLe d (clusterSubtree i ω) else 0
  rw [clusterSizeLe_succ]
  change 1 + ∑' i : ℕ, f i = _
  rw [tsum_eq_sum (s := s)]
  · congr 1
    refine Finset.sum_congr rfl fun i hi ↦ ?_
    have hlt := (occurrenceTime_lt_top_iff_of_isIntegerValued (ω []) hint i).mpr
      (Finset.mem_range.mp hi)
    simp [f, hlt.ne]
  · intro i hi
    have hge : ¬ i < ⌊(ω [] univ).toNNReal⌋₊ := mt Finset.mem_range.mpr hi
    have htop : ¬ (ω []).occurrenceTime i < ∞ :=
      mt (occurrenceTime_lt_top_iff_of_isIntegerValued (ω []) hint i).mp hge
    simp [f, top_unique (not_lt.mp htop)]

end ProbabilityTheory
