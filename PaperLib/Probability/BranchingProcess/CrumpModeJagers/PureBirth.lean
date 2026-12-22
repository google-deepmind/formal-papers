module

public import PaperLib.Probability.BranchingProcess.CrumpModeJagers.Explosion
public import TauCeti.Probability.Distributions.Exponential.Basic
public import TauCeti.Probability.Distributions.Gamma.Basic

import TauCeti.Probability.Distributions.Gamma.PDF
import TauCeti.Probability.Independence.InfinitePi

/-!
# Pure Birth Crump–Mode–Jagers Processes, Rate Monotonicity, and Gamma Tail Bounds

Specializes the Crump–Mode–Jagers (CMJ) branching process framework of
`PaperLib.Probability.BranchingProcess.CrumpModeJagers.Basic` and
`PaperLib.Probability.BranchingProcess.CrumpModeJagers.Explosion` to pure birth reproduction point
processes driven by independent exponential inter-arrival waiting times of positive rates
`r : ℕ → ℝ`.

We construct the deterministic renewal point-measure map `pureBirthPointMap` and interarrival
extraction `pureBirthInterarrival`, define the pure birth point-process law `pureBirthLaw r`,
prove the single-lineage renewal dichotomy and Chernoff–Laplace intensity bound governed by
`Summable (fun k ↦ (r k)⁻¹)`, establish stochastic rate monotonicity of `cmjExplosionTime` via
a common unit-rate exponential coupling, prove the integer-shape Gamma lower tail estimate, and
deduce almost-sure distinctness of all Ulam–Harris birth times together with atomlessness of
`cmjExplosionTime` on `[0, ∞)`.

## Main declarations

- `PaperLib.ProbabilityTheory.pureBirthPointMap`,
  `PaperLib.ProbabilityTheory.pureBirthPointMap_def`,
  `PaperLib.ProbabilityTheory.pureBirthPointMap_apply`,
  `PaperLib.ProbabilityTheory.pureBirthPointMap_Iic`,
  `PaperLib.ProbabilityTheory.measurable_pureBirthPointMap`,
  `PaperLib.ProbabilityTheory.occurrenceTime_pureBirthPointMap`
- `PaperLib.ProbabilityTheory.pureBirthInterarrival`,
  `PaperLib.ProbabilityTheory.pureBirthInterarrival_def`,
  `PaperLib.ProbabilityTheory.measurable_pureBirthInterarrival`,
  `PaperLib.ProbabilityTheory.pureBirthInterarrival_pureBirthPointMap`
- `PaperLib.ProbabilityTheory.pureBirthLaw`, `PaperLib.ProbabilityTheory.pureBirthLaw_def`,
  `PaperLib.ProbabilityTheory.instIsProbabilityMeasurePureBirthLaw`,
  `PaperLib.ProbabilityTheory.isProbabilityMeasure_pureBirthLaw`,
  `PaperLib.ProbabilityTheory.ae_occurrenceTime_pureBirthLaw_lt_top`,
  `PaperLib.ProbabilityTheory.ae_occurrenceTime_pureBirthLaw_eq_sum`,
  `PaperLib.ProbabilityTheory.iIndepFun_interarrival_pureBirthLaw`,
  `PaperLib.ProbabilityTheory.hasLaw_interarrival_pureBirthLaw`,
  `PaperLib.ProbabilityTheory.hasLaw_coe_interarrival_pureBirthLaw`
- `PaperLib.ProbabilityTheory.lintegral_pureBirthLaw_Iic`,
  `PaperLib.ProbabilityTheory.measureReal_sum_exp_le_chernoff`,
  `PaperLib.ProbabilityTheory.isExplosiveCMJ_pureBirthLaw_of_summable_inv`,
  `PaperLib.ProbabilityTheory.ae_isLocallyFiniteMeasure_pureBirthLaw_of_not_summable_inv`,
  `PaperLib.ProbabilityTheory.ae_atom_zero_pureBirthLaw_of_not_summable_inv`
- `PaperLib.ProbabilityTheory.cmjLaw_pureBirthLaw_cmjExplosionTime_le_mono`,
  `PaperLib.ProbabilityTheory.isNonExplosiveCMJ_pureBirthLaw_of_le`
- `PaperLib.ProbabilityTheory.hasLaw_sum_iid_expMeasure_gammaMeasure`,
  `PaperLib.ProbabilityTheory.measureReal_Iic_gammaMeasure_nat_ge`
- `PaperLib.ProbabilityTheory.ae_injective_clusterBirthTime_pureBirthLaw`,
  `PaperLib.ProbabilityTheory.cmjLaw_pureBirthLaw_cmjExplosionTime_eq_coe_zero`

## References

* Oleksii Galganov, Andrii Ilienko, *Explosion and non-explosion in pure birth
  Crump--Mode--Jagers branching processes*, arXiv:2601.06850 (2026) (source licensed under CC BY
  4.0).
-/

public section
noncomputable section

open Filter Function MeasureTheory ProbabilityTheory Real Set TauCeti TauCeti.Probability
open scoped ENNReal NNReal Topology

namespace PaperLib.ProbabilityTheory

/-! ### 1. Renewal Point-Measure Map and Interarrival Extraction -/

/-- Renewal point measure on `ℝ≥0` placing Dirac atoms at the cumulative partial sums
`∑ j ∈ Finset.range (k + 1), e j` (`k : ℕ`) of an interarrival sequence `e : ℕ → ℝ≥0`. -/
def pureBirthPointMap (e : ℕ → ℝ≥0) : Measure ℝ≥0 :=
  Measure.sum fun k : ℕ ↦ Measure.dirac (∑ j ∈ Finset.range (k + 1), e j)

/-- Definitional unfolding of `pureBirthPointMap`. -/
theorem pureBirthPointMap_def (e : ℕ → ℝ≥0) :
    pureBirthPointMap e =
      Measure.sum fun k : ℕ ↦ Measure.dirac (∑ j ∈ Finset.range (k + 1), e j) := (rfl)

@[simp, grind =] theorem pureBirthPointMap_apply (e : ℕ → ℝ≥0) {s : Set ℝ≥0}
    (hs : MeasurableSet s) :
    pureBirthPointMap e s = ∑' k : ℕ, s.indicator 1 (∑ j ∈ Finset.range (k + 1), e j) := by
  rw [pureBirthPointMap_def, Measure.sum_apply _ hs]
  exact tsum_congr fun k ↦ Measure.dirac_apply' _ hs

/-- Cumulative count of renewal arrivals in `[0, t]` under `pureBirthPointMap e`. -/
@[grind =] theorem pureBirthPointMap_Iic (e : ℕ → ℝ≥0) (t : ℝ≥0) :
    pureBirthPointMap e (Iic t) =
      ∑' k : ℕ, if ∑ j ∈ Finset.range (k + 1), e j ≤ t then 1 else 0 := by
  rw [pureBirthPointMap_apply e measurableSet_Iic]
  refine tsum_congr fun k ↦ ?_
  by_cases hk : ∑ j ∈ Finset.range (k + 1), e j ≤ t <;> simp [hk]

/-- Giry measurability of `pureBirthPointMap`. -/
@[fun_prop] theorem measurable_pureBirthPointMap : Measurable pureBirthPointMap := by
  refine Measure.measurable_of_measurable_coe _ fun s hs ↦ ?_
  simp_rw [pureBirthPointMap_apply _ hs]
  exact Measurable.tsum fun k ↦ (measurable_const.indicator hs).comp
    (Finset.measurable_sum _ fun j _ ↦ measurable_pi_apply j)

private lemma monotone_range_sum_nnreal (e : ℕ → ℝ≥0) :
    Monotone fun k : ℕ ↦ ∑ j ∈ Finset.range (k + 1), e j := fun _ _ hmn ↦
  Finset.sum_le_sum_of_subset (Finset.range_mono (Nat.add_le_add_right hmn 1))

/-- For every interarrival sequence `e : ℕ → ℝ≥0`, the `k`-th occurrence time of
`pureBirthPointMap e` equals the `(k + 1)`-st partial sum `∑ j ∈ Finset.range (k + 1), e j`. -/
@[simp, grind =] theorem occurrenceTime_pureBirthPointMap (e : ℕ → ℝ≥0) (k : ℕ) :
    (pureBirthPointMap e).occurrenceTime k =
      ((∑ j ∈ Finset.range (k + 1), e j : ℝ≥0) : ℝ≥0∞) := by
  let s : ℕ → ℝ≥0 := fun m ↦ ∑ j ∈ Finset.range (m + 1), e j
  refine le_antisymm ?_ ?_
  · refine (pureBirthPointMap e).occurrenceTime_le_of_le ?_
    rw [pureBirthPointMap_Iic]
    calc (k + 1 : ℝ≥0∞) = ∑ _m ∈ Finset.range (k + 1), (1 : ℝ≥0∞) := by simp
      _ = ∑ m ∈ Finset.range (k + 1), if s m ≤ s k then (1 : ℝ≥0∞) else 0 :=
          Finset.sum_congr rfl fun m hm ↦ by
            simp only [s, monotone_range_sum_nnreal e (Nat.le_of_lt_succ (Finset.mem_range.mp hm)),
              ↓reduceIte]
      _ ≤ ∑' m : ℕ, if s m ≤ s k then (1 : ℝ≥0∞) else 0 := sum_le_tsum _
  · rw [Measure.occurrenceTime_def, le_iInf_iff]; intro t
    rw [le_iInf_iff]; intro ht
    by_contra hnot
    have hgt : t < s k := ENNReal.coe_lt_coe.mp (lt_of_not_ge hnot)
    rw [pureBirthPointMap_Iic] at ht
    have hsum_eq : (∑' m : ℕ, if s m ≤ t then (1 : ℝ≥0∞) else 0) =
        ∑ m ∈ Finset.range k, if s m ≤ t then (1 : ℝ≥0∞) else 0 := by
      refine tsum_eq_sum fun m hm ↦ ?_
      have hkm : k ≤ m := le_of_not_gt (mt Finset.mem_range.mpr hm)
      simp only [s, not_le.mpr (hgt.trans_le (monotone_range_sum_nnreal e hkm)), ↓reduceIte]
    have hle_k : (∑ m ∈ Finset.range k, if s m ≤ t then (1 : ℝ≥0∞) else 0) ≤ (k : ℝ≥0∞) := by
      calc (∑ m ∈ Finset.range k, if s m ≤ t then (1 : ℝ≥0∞) else 0)
          ≤ ∑ _m ∈ Finset.range k, (1 : ℝ≥0∞) :=
            Finset.sum_le_sum fun _ _ ↦ by split_ifs <;> simp
        _ = (k : ℝ≥0∞) := by simp
    exact Nat.not_succ_le_self k (by exact_mod_cast ht.trans (hsum_eq ▸ hle_k))

/-- Interarrival waiting time `Δ_j(ν)` extracted from the ordered occurrence times of `ν`,
with `Δ_0(ν) = τ_0(ν).toNNReal` and `Δ_j(ν) = τ_j(ν).toNNReal - τ_{j - 1}(ν).toNNReal` for
`j ≥ 1`. -/
def pureBirthInterarrival (ν : Measure ℝ≥0) (j : ℕ) : ℝ≥0 :=
  (ν.occurrenceTime j).toNNReal - if j = 0 then 0 else (ν.occurrenceTime (j - 1)).toNNReal

/-- Definitional unfolding of `pureBirthInterarrival`. -/
theorem pureBirthInterarrival_def (ν : Measure ℝ≥0) (j : ℕ) :
    pureBirthInterarrival ν j =
      (ν.occurrenceTime j).toNNReal - if j = 0 then 0 else (ν.occurrenceTime (j - 1)).toNNReal :=
  (rfl)

/-- Measurability of the `j`-th interarrival functional `ν ↦ pureBirthInterarrival ν j`. -/
@[fun_prop] theorem measurable_pureBirthInterarrival (j : ℕ) :
    Measurable fun ν : Measure ℝ≥0 ↦ pureBirthInterarrival ν j := by
  unfold pureBirthInterarrival
  by_cases hj : j = 0
  · simp only [hj, ↓reduceIte, tsub_zero]; fun_prop
  · simp only [hj, ↓reduceIte]; fun_prop

/-- Extracting interarrivals from `pureBirthPointMap e` recovers `e` identically. -/
@[simp, grind =] theorem pureBirthInterarrival_pureBirthPointMap (e : ℕ → ℝ≥0) (j : ℕ) :
    pureBirthInterarrival (pureBirthPointMap e) j = e j := by
  cases j with
  | zero => simp [pureBirthInterarrival_def]
  | succ m =>
    simp only [pureBirthInterarrival_def, Nat.succ_ne_zero, ↓reduceIte, Nat.add_sub_cancel,
      occurrenceTime_pureBirthPointMap, ENNReal.toNNReal_coe, Finset.sum_range_succ,
      add_tsub_cancel_left]

/-! ### 2. Pure Birth Point-Process Law and Independent Exponential Interarrivals -/

/-- Pure birth point-process law on `Measure ℝ≥0` with rate sequence `r : ℕ → ℝ`, obtained as the
pushforward of `Measure.infinitePi (fun j ↦ nnrealExpMeasure (r j))` along `pureBirthPointMap`. -/
def pureBirthLaw (r : ℕ → ℝ) : Measure (Measure ℝ≥0) :=
  (Measure.infinitePi fun j : ℕ ↦ TauCeti.Probability.nnrealExpMeasure (r j)).map
    pureBirthPointMap

/-- Definitional unfolding of `pureBirthLaw`. -/
theorem pureBirthLaw_def (r : ℕ → ℝ) :
    pureBirthLaw r =
      (Measure.infinitePi fun j : ℕ ↦ TauCeti.Probability.nnrealExpMeasure (r j)).map
        pureBirthPointMap := (rfl)

/-- For a positive rate sequence `r` (`[Fact (∀ j, 0 < r j)]`), `pureBirthLaw r` is a probability
measure. -/
instance instIsProbabilityMeasurePureBirthLaw (r : ℕ → ℝ) [hr : Fact (∀ j, 0 < r j)] :
    IsProbabilityMeasure (pureBirthLaw r) := by
  have _ : ∀ j : ℕ, IsProbabilityMeasure (nnrealExpMeasure (r j)) :=
    fun j ↦ isProbabilityMeasure_nnrealExpMeasure (hr.out j)
  exact ⟨by rw [pureBirthLaw_def, Measure.map_apply measurable_pureBirthPointMap MeasurableSet.univ]
            simp⟩

/-- For a positive rate sequence `r`, `pureBirthLaw r` is a probability measure. -/
theorem isProbabilityMeasure_pureBirthLaw {r : ℕ → ℝ} (hr : ∀ j, 0 < r j) :
    IsProbabilityMeasure (pureBirthLaw r) := by
  have _ : Fact (∀ j, 0 < r j) := ⟨hr⟩
  infer_instance

/-- Under `pureBirthLaw r` (`r > 0`), all occurrence times `ν.occurrenceTime k` are almost surely
finite. -/
theorem ae_occurrenceTime_pureBirthLaw_lt_top {r : ℕ → ℝ} (hr : ∀ k, 0 < r k) :
    ∀ᵐ ν ∂pureBirthLaw r, ∀ k : ℕ, ν.occurrenceTime k < ∞ := by
  have _ : ∀ j : ℕ, IsProbabilityMeasure (nnrealExpMeasure (r j)) :=
    fun j ↦ isProbabilityMeasure_nnrealExpMeasure (hr j)
  have hmeas : MeasurableSet {ν : Measure ℝ≥0 | ∀ k : ℕ, ν.occurrenceTime k < ∞} := by
    have heq : {ν : Measure ℝ≥0 | ∀ k : ℕ, ν.occurrenceTime k < ∞} =
        ⋂ k : ℕ, {ν : Measure ℝ≥0 | ν.occurrenceTime k < ∞} := by ext ν; simp
    rw [heq]
    exact MeasurableSet.iInter fun k ↦
      measurableSet_lt (Measure.measurable_occurrenceTime k) measurable_const
  rw [pureBirthLaw_def, ae_map_iff measurable_pureBirthPointMap.aemeasurable hmeas]
  exact Eventually.of_forall fun e k ↦ by simp

/-- Under `pureBirthLaw r` (`r > 0`), each occurrence time `ν.occurrenceTime k` almost surely
equals the partial sum of the first `k + 1` interarrivals. -/
theorem ae_occurrenceTime_pureBirthLaw_eq_sum {r : ℕ → ℝ} (hr : ∀ k, 0 < r k) :
    ∀ᵐ ν ∂pureBirthLaw r, ∀ k : ℕ,
      ν.occurrenceTime k =
        ((∑ j ∈ Finset.range (k + 1), pureBirthInterarrival ν j : ℝ≥0) : ℝ≥0∞) := by
  have _ : ∀ j : ℕ, IsProbabilityMeasure (nnrealExpMeasure (r j)) :=
    fun j ↦ isProbabilityMeasure_nnrealExpMeasure (hr j)
  have hmeas : MeasurableSet {ν : Measure ℝ≥0 | ∀ k : ℕ,
      ν.occurrenceTime k =
        ((∑ j ∈ Finset.range (k + 1), pureBirthInterarrival ν j : ℝ≥0) : ℝ≥0∞)} := by
    have heq : {ν : Measure ℝ≥0 | ∀ k : ℕ,
        ν.occurrenceTime k =
          ((∑ j ∈ Finset.range (k + 1), pureBirthInterarrival ν j : ℝ≥0) : ℝ≥0∞)} =
        ⋂ k : ℕ, {ν : Measure ℝ≥0 | ν.occurrenceTime k =
          ((∑ j ∈ Finset.range (k + 1), pureBirthInterarrival ν j : ℝ≥0) : ℝ≥0∞)} := by
      ext ν; simp
    rw [heq]
    exact MeasurableSet.iInter fun k ↦
      measurableSet_eq_fun (Measure.measurable_occurrenceTime k) (by fun_prop)
  rw [pureBirthLaw_def, ae_map_iff measurable_pureBirthPointMap.aemeasurable hmeas]
  exact Eventually.of_forall fun e k ↦ by simp

private lemma map_interarrival_pureBirthLaw {r : ℕ → ℝ} (hr : ∀ j, 0 < r j) :
    (pureBirthLaw r).map (fun (ν : Measure ℝ≥0) (j : ℕ) ↦ pureBirthInterarrival ν j) =
      Measure.infinitePi fun j : ℕ ↦ nnrealExpMeasure (r j) := by
  have _ : ∀ j : ℕ, IsProbabilityMeasure (nnrealExpMeasure (r j)) :=
    fun j ↦ isProbabilityMeasure_nnrealExpMeasure (hr j)
  rw [pureBirthLaw_def, Measure.map_map (by fun_prop) measurable_pureBirthPointMap]
  have hcomp : ((fun (ν : Measure ℝ≥0) (j : ℕ) ↦ pureBirthInterarrival ν j) ∘ pureBirthPointMap) =
      id := by ext e j; simp
  rw [hcomp, Measure.map_id]

/-- Under `pureBirthLaw r` (`r > 0`), the interarrival waiting times
`(pureBirthInterarrival · j)_{j : ℕ}` are mutually independent. -/
theorem iIndepFun_interarrival_pureBirthLaw {r : ℕ → ℝ} (hr : ∀ j, 0 < r j) :
    iIndepFun (fun (j : ℕ) (ν : Measure ℝ≥0) ↦ pureBirthInterarrival ν j) (pureBirthLaw r) := by
  have _ : ∀ j : ℕ, IsProbabilityMeasure (nnrealExpMeasure (r j)) :=
    fun j ↦ isProbabilityMeasure_nnrealExpMeasure (hr j)
  have _ : IsProbabilityMeasure (pureBirthLaw r) := isProbabilityMeasure_pureBirthLaw hr
  rw [iIndepFun_iff_map_fun_eq_infinitePi_map measurable_pureBirthInterarrival,
    map_interarrival_pureBirthLaw hr]
  refine congrArg Measure.infinitePi (funext fun j ↦ ?_)
  have h1 : (fun ν : Measure ℝ≥0 ↦ pureBirthInterarrival ν j) =
      (fun e : ℕ → ℝ≥0 ↦ e j) ∘
        (fun (ν : Measure ℝ≥0) (k : ℕ) ↦ pureBirthInterarrival ν k) := rfl
  rw [h1, ← Measure.map_map (measurable_pi_apply j) (by fun_prop),
    map_interarrival_pureBirthLaw hr, Measure.infinitePi_map_eval]

/-- Under `pureBirthLaw r` (`r > 0`), the `j`-th interarrival waiting time has law
`nnrealExpMeasure (r j)`. -/
theorem hasLaw_interarrival_pureBirthLaw {r : ℕ → ℝ} (hr : ∀ j, 0 < r j) (j : ℕ) :
    HasLaw (fun ν : Measure ℝ≥0 ↦ pureBirthInterarrival ν j)
      (nnrealExpMeasure (r j)) (pureBirthLaw r) := by
  have _ : ∀ k : ℕ, IsProbabilityMeasure (nnrealExpMeasure (r k)) :=
    fun k ↦ isProbabilityMeasure_nnrealExpMeasure (hr k)
  refine ⟨(measurable_pureBirthInterarrival j).aemeasurable, ?_⟩
  have h1 : (fun ν : Measure ℝ≥0 ↦ pureBirthInterarrival ν j) =
      (fun e : ℕ → ℝ≥0 ↦ e j) ∘
        (fun (ν : Measure ℝ≥0) (k : ℕ) ↦ pureBirthInterarrival ν k) := rfl
  rw [h1, ← Measure.map_map (measurable_pi_apply j) (by fun_prop),
    map_interarrival_pureBirthLaw hr, Measure.infinitePi_map_eval]

private lemma map_coe_nnrealExpMeasure {s : ℝ} (hs : 0 < s) :
    (nnrealExpMeasure s).map (fun x : ℝ≥0 ↦ (x : ℝ)) = expMeasure s := by
  have _ : IsProbabilityMeasure (expMeasure s) := isProbabilityMeasure_expMeasure hs
  rw [nnrealExpMeasure_def,
    Measure.map_map NNReal.continuous_coe.measurable measurable_real_toNNReal]
  have hae : (fun x : ℝ ↦ ((Real.toNNReal x : ℝ≥0) : ℝ)) =ᵐ[expMeasure s] id := by
    filter_upwards [ae_pos_expMeasure s] with x hx
    simp [Real.coe_toNNReal x hx.le]
  change (expMeasure s).map (fun x : ℝ ↦ ((Real.toNNReal x : ℝ≥0) : ℝ)) = expMeasure s
  rw [Measure.map_congr hae, Measure.map_id]

/-- Under `pureBirthLaw r` (`r > 0`), the real-coerced `j`-th interarrival waiting time has law
`expMeasure (r j)`. -/
theorem hasLaw_coe_interarrival_pureBirthLaw {r : ℕ → ℝ} (hr : ∀ j, 0 < r j) (j : ℕ) :
    HasLaw (fun ν : Measure ℝ≥0 ↦ (pureBirthInterarrival ν j : ℝ))
      (expMeasure (r j)) (pureBirthLaw r) :=
  (⟨NNReal.continuous_coe.measurable.aemeasurable, map_coe_nnrealExpMeasure (hr j)⟩ :
    HasLaw (fun x : ℝ≥0 ↦ (x : ℝ)) (expMeasure (r j)) (nnrealExpMeasure (r j))).comp
    (hasLaw_interarrival_pureBirthLaw hr j)

/-! ### 3. Renewal Dichotomy and Chernoff–Laplace Intensity Bound -/

private lemma map_comp_coe_infinitePi_nnrealExpMeasure {r : ℕ → ℝ} (hr : ∀ j, 0 < r j) :
    (Measure.infinitePi fun j : ℕ ↦ nnrealExpMeasure (r j)).map
        (fun (e : ℕ → ℝ≥0) (j : ℕ) ↦ (e j : ℝ)) =
      Measure.infinitePi fun j : ℕ ↦ expMeasure (r j) := by
  have _ : ∀ j : ℕ, IsProbabilityMeasure (nnrealExpMeasure (r j)) :=
    fun j ↦ isProbabilityMeasure_nnrealExpMeasure (hr j)
  have _ : ∀ j : ℕ, IsProbabilityMeasure (expMeasure (r j)) :=
    fun j ↦ isProbabilityMeasure_expMeasure (hr j)
  let μ := Measure.infinitePi fun j : ℕ ↦ nnrealExpMeasure (r j)
  have hind : iIndepFun (fun (j : ℕ) (e : ℕ → ℝ≥0) ↦ (e j : ℝ)) μ :=
    (iIndepFun_eval_infinitePi _).comp (fun _ ↦ fun x : ℝ≥0 ↦ (x : ℝ))
      (fun _ ↦ NNReal.continuous_coe.measurable)
  rw [(iIndepFun_iff_map_fun_eq_infinitePi_map (fun _ ↦ by fun_prop)).mp hind]
  refine congrArg Measure.infinitePi (funext fun j ↦ ?_)
  have h1 : (fun e : ℕ → ℝ≥0 ↦ (e j : ℝ)) =
      (fun x : ℝ≥0 ↦ (x : ℝ)) ∘ (fun e : ℕ → ℝ≥0 ↦ e j) := rfl
  rw [h1, ← Measure.map_map NNReal.continuous_coe.measurable (measurable_pi_apply j),
    Measure.infinitePi_map_eval, map_coe_nnrealExpMeasure (hr j)]

/-- Expected arrival count `∫⁻ ν, ν (Iic t) ∂pureBirthLaw r` equals the series of partial-sum
lower-tail probabilities `∑' n, P(∑ k ∈ range (n + 1), E_k ≤ t)`. -/
theorem lintegral_pureBirthLaw_Iic {r : ℕ → ℝ} (hr : ∀ k, 0 < r k) (t : ℝ≥0) :
    ∫⁻ ν, ν (Iic t) ∂pureBirthLaw r =
      ∑' n : ℕ, (Measure.infinitePi fun j : ℕ ↦ expMeasure (r j))
        {e | ∑ k ∈ Finset.range (n + 1), e k ≤ (t : ℝ)} := by
  have hmeas_sum : ∀ n : ℕ, Measurable fun e : ℕ → ℝ≥0 ↦ ∑ k ∈ Finset.range (n + 1), e k :=
    fun n ↦ Finset.measurable_sum _ fun k _ ↦ measurable_pi_apply k
  rw [pureBirthLaw_def,
    lintegral_map (Measure.measurable_coe measurableSet_Iic) measurable_pureBirthPointMap]
  simp_rw [pureBirthPointMap_Iic]
  rw [lintegral_tsum fun n ↦ (Measurable.ite (measurableSet_le (hmeas_sum n) measurable_const)
    measurable_const measurable_const).aemeasurable]
  refine tsum_congr fun n ↦ ?_
  let An : Set (ℕ → ℝ≥0) := {e | ∑ k ∈ Finset.range (n + 1), e k ≤ t}
  let Bn : Set (ℕ → ℝ) := {e | ∑ k ∈ Finset.range (n + 1), e k ≤ (t : ℝ)}
  have hAn : MeasurableSet An := measurableSet_le (hmeas_sum n) measurable_const
  have hBn : MeasurableSet Bn := measurableSet_le
    (Finset.measurable_sum _ fun k _ ↦ measurable_pi_apply k) measurable_const
  have hpre : (fun (e : ℕ → ℝ≥0) (j : ℕ) ↦ (e j : ℝ)) ⁻¹' Bn = An := by
    ext e; simp only [An, Bn, mem_preimage, mem_ofPred_eq, ← NNReal.coe_le_coe, NNReal.coe_sum]
  have h1 : (fun e : ℕ → ℝ≥0 ↦ if ∑ k ∈ Finset.range (n + 1), e k ≤ t then (1 : ℝ≥0∞) else 0) =
      An.indicator (fun _ ↦ (1 : ℝ≥0∞)) := by
    ext e; simp [An, Set.indicator]
  rw [h1, lintegral_indicator_const hAn, one_mul, ← hpre, ← Measure.map_apply (by fun_prop) hBn,
    map_comp_coe_infinitePi_nnrealExpMeasure hr]

/-- Chernoff–Laplace lower-tail bound for sums of independent exponential random variables:
`P(∑ k ∈ range (n + 1), E_k ≤ t) ≤ exp (θ * t) * ∏ k ∈ range (n + 1), r_k / (r_k + θ)` for
every `θ > 0`. -/
theorem measureReal_sum_exp_le_chernoff {r : ℕ → ℝ} (hr : ∀ k, 0 < r k) (n : ℕ)
    {t : ℝ} (_ht : 0 ≤ t) {θ : ℝ} (hθ : 0 < θ) :
    (Measure.infinitePi fun j : ℕ ↦ expMeasure (r j)).real
        {e | ∑ k ∈ Finset.range (n + 1), e k ≤ t} ≤
      Real.exp (θ * t) * ∏ k ∈ Finset.range (n + 1), (r k / (r k + θ)) := by
  have _ : ∀ j : ℕ, IsProbabilityMeasure (expMeasure (r j)) :=
    fun j ↦ isProbabilityMeasure_expMeasure (hr j)
  let μ := Measure.infinitePi fun j : ℕ ↦ expMeasure (r j)
  let X : ℕ → (ℕ → ℝ) → ℝ := fun k e ↦ e k
  have hind : iIndepFun X μ := iIndepFun_eval_infinitePi _
  have hint_k : ∀ k ∈ Finset.range (n + 1), Integrable (fun e ↦ Real.exp (-θ * X k e)) μ := by
    intro k _
    have hmap : μ.map (X k) = expMeasure (r k) :=
      Measure.infinitePi_map_eval (μ := fun j : ℕ ↦ expMeasure (r j)) k
    have hf_meas : AEStronglyMeasurable (fun x : ℝ ↦ Real.exp (-θ * x)) (μ.map (X k)) :=
      (Real.continuous_exp.comp (continuous_const.mul continuous_id')).aestronglyMeasurable
    refine (integrable_map_measure hf_meas (measurable_pi_apply k).aemeasurable).mp ?_
    rw [hmap, integrable_exp_mul_expMeasure_iff (hr k)]; linarith [hr k]
  have hcher := measure_le_le_exp_mul_mgf (μ := μ)
    (X := ∑ k ∈ Finset.range (n + 1), X k) t (by linarith : -θ ≤ 0)
    (hind.integrable_exp_mul_sum (fun k ↦ measurable_pi_apply k) hint_k)
  simp only [Finset.sum_apply, X, neg_neg,
    hind.mgf_sum (fun k ↦ measurable_pi_apply k) (Finset.range (n + 1))] at hcher
  have hfac_le : ∀ k : ℕ, mgf (X k) μ (-θ) ≤ r k / (r k + θ) := fun k ↦ by
    have hmap : μ.map (fun e : ℕ → ℝ ↦ e k) = expMeasure (r k) :=
      Measure.infinitePi_map_eval (μ := fun j : ℕ ↦ expMeasure (r j)) k
    rw [← mgf_id_map (measurable_pi_apply k).aemeasurable, hmap,
      mgf_id_expMeasure (hr k) (by linarith [hr k] : -θ < r k), sub_neg_eq_add]
  have hprod_le : (∏ k ∈ Finset.range (n + 1), mgf (X k) μ (-θ)) ≤
      ∏ k ∈ Finset.range (n + 1), (r k / (r k + θ)) := by
    induction Finset.range (n + 1) using Finset.induction_on with
    | empty => simp
    | @insert k s hk ih =>
      rw [Finset.prod_insert hk, Finset.prod_insert hk]
      exact mul_le_mul (hfac_le k) ih (Finset.prod_nonneg fun _ _ ↦ mgf_nonneg)
        (div_nonneg (hr k).le (by linarith [hr k]))
  exact hcher.trans (mul_le_mul_of_nonneg_left hprod_le (Real.exp_pos _).le)

/-- **Convergent reciprocal-rate explosion**: if `r k > 0` for all `k` and
`Summable (fun k ↦ (r k)⁻¹)`, then the pure birth CMJ process is explosive
(`IsExplosiveCMJ (pureBirthLaw r)`). -/
theorem isExplosiveCMJ_pureBirthLaw_of_summable_inv {r : ℕ → ℝ} (hr : ∀ k, 0 < r k)
    (hsum : Summable fun k ↦ (r k)⁻¹) :
    IsExplosiveCMJ (pureBirthLaw r) := by
  have _ : ∀ j : ℕ, IsProbabilityMeasure (nnrealExpMeasure (r j)) :=
    fun j ↦ isProbabilityMeasure_nnrealExpMeasure (hr j)
  have _ : IsProbabilityMeasure (pureBirthLaw r) := isProbabilityMeasure_pureBirthLaw hr
  let μ := Measure.infinitePi fun j : ℕ ↦ nnrealExpMeasure (r j)
  have hlint_k : ∀ k : ℕ, ∫⁻ e : ℕ → ℝ≥0, (e k : ℝ≥0∞) ∂μ = ENNReal.ofReal ((r k)⁻¹) := by
    intro k
    have _ : IsProbabilityMeasure (expMeasure (r k)) := isProbabilityMeasure_expMeasure (hr k)
    have hmap : μ.map (fun e : ℕ → ℝ≥0 ↦ e k) = nnrealExpMeasure (r k) :=
      Measure.infinitePi_map_eval (μ := fun j : ℕ ↦ nnrealExpMeasure (r j)) k
    have hlint1 : ∫⁻ e : ℕ → ℝ≥0, (e k : ℝ≥0∞) ∂μ =
        ∫⁻ x : ℝ≥0, (x : ℝ≥0∞) ∂(μ.map (fun e : ℕ → ℝ≥0 ↦ e k)) :=
      (lintegral_map (by fun_prop) (measurable_pi_apply k)).symm
    rw [hlint1, hmap, nnrealExpMeasure_def, lintegral_map (by fun_prop) measurable_real_toNNReal]
    have hae : (fun y : ℝ ↦ ((Real.toNNReal y : ℝ≥0) : ℝ≥0∞)) =ᵐ[expMeasure (r k)]
        fun y : ℝ ↦ ENNReal.ofReal y :=
      (ae_pos_expMeasure (r k)).mono fun y hy ↦ by
        simp [ENNReal.ofReal, Real.toNNReal_of_nonneg hy.le]
    have hnonneg : (0 : ℝ → ℝ) ≤ᵐ[expMeasure (r k)] fun y : ℝ ↦ y :=
      (ae_pos_expMeasure (r k)).mono fun _ hy ↦ hy.le
    rw [lintegral_congr_ae hae,
      ← ofReal_integral_eq_lintegral_ofReal (by simpa using integrable_pow_expMeasure (hr k) 1)
        hnonneg, integral_id_expMeasure (hr k)]
  have hlint_sum : ∫⁻ e : ℕ → ℝ≥0, (∑' k : ℕ, (e k : ℝ≥0∞)) ∂μ < ∞ := by
    rw [lintegral_tsum fun k ↦
      (by fun_prop : Measurable fun e : ℕ → ℝ≥0 ↦ (e k : ℝ≥0∞)).aemeasurable]
    simp_rw [hlint_k]
    rw [← ENNReal.ofReal_tsum_of_nonneg (fun k ↦ inv_nonneg.mpr (hr k).le) hsum]
    exact ENNReal.ofReal_lt_top
  have hmeas_inf : MeasurableSet {ν : Measure ℝ≥0 | ∃ t : ℝ≥0, ν (Iic t) = ∞} := by
    have heq : {ν : Measure ℝ≥0 | ∃ t : ℝ≥0, ν (Iic t) = ∞} =
        ⋃ n : ℕ, {ν : Measure ℝ≥0 | ν (Iic (n : ℝ≥0)) = ∞} := by
      ext ν; simp only [mem_ofPred_eq, mem_iUnion]
      refine ⟨fun ⟨t, ht⟩ ↦ ?_, fun ⟨n, hn⟩ ↦ ⟨n, hn⟩⟩
      obtain ⟨n, hn⟩ := exists_nat_ge t
      exact ⟨n, top_unique (ht ▸ measure_mono (Iic_subset_Iic.mpr hn))⟩
    rw [heq]
    exact MeasurableSet.iUnion fun n ↦
      measurableSet_eq_fun (Measure.measurable_coe measurableSet_Iic) measurable_const
  have hae_law : ∀ᵐ ν ∂pureBirthLaw r, ∃ t : ℝ≥0, ν (Iic t) = ∞ := by
    rw [pureBirthLaw_def, ae_map_iff measurable_pureBirthPointMap.aemeasurable hmeas_inf]
    filter_upwards [ae_lt_top (by fun_prop) hlint_sum.ne] with e he
    let T : ℝ≥0 := (∑' k : ℕ, (e k : ℝ≥0∞)).toNNReal
    refine ⟨T, ?_⟩
    rw [pureBirthPointMap_Iic]
    have hle : ∀ k : ℕ, ∑ j ∈ Finset.range (k + 1), e j ≤ T := by
      intro k
      rw [← ENNReal.coe_le_coe, ENNReal.coe_toNNReal he.ne]
      push_cast
      exact sum_le_tsum _
    simp [hle]
  have hae_root : ∀ᵐ ω ∂cmjLaw (pureBirthLaw r), ∃ t : ℝ≥0, ω [] (Iic t) = ∞ := by
    have hmap : (cmjLaw (pureBirthLaw r)).map (fun ω : List ℕ → Measure ℝ≥0 ↦ ω []) =
        pureBirthLaw r := by rw [cmjLaw_def, Measure.infinitePi_map_eval]
    have hae' : ∀ᵐ ν ∂(cmjLaw (pureBirthLaw r)).map (fun ω ↦ ω []), ∃ t : ℝ≥0, ν (Iic t) = ∞ := by
      rwa [hmap]
    exact (ae_map_iff (measurable_pi_apply []).aemeasurable hmeas_inf).mp hae'
  rw [isExplosiveCMJ_iff_ae]
  filter_upwards [hae_root] with ω hω
  exact (cmjExplosionTime_lt_top_iff_root_or_clusterSubtree ω).mpr (Or.inl hω)

private lemma one_add_sum_le_prod_one_add {a : ℕ → ℝ} (ha : ∀ k, 0 ≤ a k) (N : ℕ) :
    1 + ∑ k ∈ Finset.range N, a k ≤ ∏ k ∈ Finset.range N, (1 + a k) := by
  induction N with
  | zero => simp
  | succ N ih =>
    rw [Finset.sum_range_succ, Finset.prod_range_succ]
    have hS : 0 ≤ ∑ k ∈ Finset.range N, a k := Finset.sum_nonneg fun k _ ↦ ha k
    have haN : 0 ≤ a N := ha N
    nlinarith

private lemma ae_tsum_ofReal_eq_top_of_not_summable_inv {r : ℕ → ℝ} (hr : ∀ k, 0 < r k)
    (hdiv : ¬ Summable fun k ↦ (r k)⁻¹) :
    ∀ᵐ e : ℕ → ℝ ∂Measure.infinitePi fun j : ℕ ↦ expMeasure (r j),
      (∑' k : ℕ, ENNReal.ofReal (e k)) = ∞ := by
  have _ : ∀ j : ℕ, IsProbabilityMeasure (expMeasure (r j)) :=
    fun j ↦ isProbabilityMeasure_expMeasure (hr j)
  let μ := Measure.infinitePi fun j : ℕ ↦ expMeasure (r j)
  let S : (ℕ → ℝ) → ℝ≥0∞ := fun e ↦ ∑' k : ℕ, ENNReal.ofReal (e k)
  let g : (ℕ → ℝ) → ℝ := fun e ↦ if S e = ∞ then 0 else Real.exp (-(S e).toReal)
  have hg_meas : Measurable g := by
    have hS : Measurable S := by fun_prop
    refine Measurable.ite (measurableSet_eq_fun hS measurable_const) measurable_const (by fun_prop)
  have hg_nonneg : ∀ e, 0 ≤ g e := fun e ↦ by dsimp only [g]; split_ifs <;> positivity
  have hg_le_one : ∀ e, g e ≤ 1 := fun e ↦ by
    dsimp only [g]; split_ifs
    · exact zero_le_one
    · exact Real.exp_le_one_iff.mpr (neg_nonpos.mpr ENNReal.toReal_nonneg)
  have hg_int : Integrable g μ :=
    Integrable.of_bound hg_meas.aestronglyMeasurable 1
      (Eventually.of_forall fun e ↦ by rw [Real.norm_of_nonneg (hg_nonneg e)]; exact hg_le_one e)
  have hint_le : ∀ N : ℕ, ∫ e, g e ∂μ ≤ (1 + ∑ k ∈ Finset.range N, (r k)⁻¹)⁻¹ := by
    intro N
    let fN : (ℕ → ℝ) → ℝ := fun e ↦ Real.exp (-1 * (∑ k ∈ Finset.range N, fun e' : ℕ → ℝ ↦ e' k) e)
    have hint_k : ∀ k ∈ Finset.range N, Integrable (fun e : ℕ → ℝ ↦ Real.exp (-1 * e k)) μ := by
      intro k _
      have hmap : μ.map (fun e : ℕ → ℝ ↦ e k) = expMeasure (r k) :=
        Measure.infinitePi_map_eval (μ := fun j : ℕ ↦ expMeasure (r j)) k
      have hf_meas : AEStronglyMeasurable (fun x : ℝ ↦ Real.exp (-1 * x))
          (μ.map (fun e : ℕ → ℝ ↦ e k)) :=
        (Real.continuous_exp.comp (continuous_const.mul continuous_id')).aestronglyMeasurable
      refine (integrable_map_measure hf_meas (measurable_pi_apply k).aemeasurable).mp ?_
      rw [hmap, integrable_exp_mul_expMeasure_iff (hr k)]; linarith [hr k]
    have hae_pos : ∀ᵐ e ∂μ, ∀ k : ℕ, 0 < e k := by
      rw [ae_all_iff]; intro k
      have hmap : μ.map (fun e : ℕ → ℝ ↦ e k) = expMeasure (r k) :=
        Measure.infinitePi_map_eval (μ := fun j : ℕ ↦ expMeasure (r j)) k
      have hae' : ∀ᵐ x ∂μ.map (fun e : ℕ → ℝ ↦ e k), 0 < x := by
        rw [hmap]; exact ae_pos_expMeasure (r k)
      exact (ae_map_iff (measurable_pi_apply k).aemeasurable measurableSet_Ioi).mp hae'
    have hae_le : g ≤ᵐ[μ] fN := by
      filter_upwards [hae_pos] with e he
      dsimp only [g, fN]
      split_ifs with htop
      · exact (Real.exp_pos _).le
      · refine Real.exp_le_exp.mpr ?_
        simp only [Finset.sum_apply, neg_mul, one_mul, neg_le_neg_iff]
        rw [← ENNReal.ofReal_le_iff_le_toReal htop,
          ENNReal.ofReal_sum_of_nonneg fun k _ ↦ (he k).le]
        exact sum_le_tsum _
    have hfN_eq : ∫ e, fN e ∂μ = ∏ k ∈ Finset.range N, (r k / (r k + 1)) := by
      change mgf (∑ k ∈ Finset.range N, fun e : ℕ → ℝ ↦ e k) μ (-1) = _
      rw [(iIndepFun_eval_infinitePi _).mgf_sum (fun k ↦ measurable_pi_apply k) (Finset.range N)]
      refine Finset.prod_congr rfl fun k _ ↦ ?_
      have hmap : μ.map (fun e : ℕ → ℝ ↦ e k) = expMeasure (r k) :=
        Measure.infinitePi_map_eval (μ := fun j : ℕ ↦ expMeasure (r j)) k
      rw [← mgf_id_map (measurable_pi_apply k).aemeasurable, hmap,
        mgf_id_expMeasure (hr k) (by linarith [hr k] : -1 < r k), sub_neg_eq_add]
    have hprod_le : ∏ k ∈ Finset.range N, (r k / (r k + 1)) ≤
        (1 + ∑ k ∈ Finset.range N, (r k)⁻¹)⁻¹ := by
      have hfac : ∀ k ∈ Finset.range N, r k / (r k + 1) = (1 + (r k)⁻¹)⁻¹ := fun k _ ↦ by
        have hrk : r k ≠ 0 := (hr k).ne'
        have hrk1 : r k + 1 ≠ 0 := by linarith [hr k]
        field_simp
      have hden_pos : 0 < 1 + ∑ k ∈ Finset.range N, (r k)⁻¹ := by
        have : 0 ≤ ∑ k ∈ Finset.range N, (r k)⁻¹ :=
          Finset.sum_nonneg fun k _ ↦ inv_nonneg.mpr (hr k).le
        linarith
      rw [Finset.prod_congr rfl hfac, Finset.prod_inv_distrib]
      exact inv_anti₀ hden_pos
        (one_add_sum_le_prod_one_add (fun k ↦ inv_nonneg.mpr (hr k).le) N)
    exact (integral_mono_ae hg_int
      ((iIndepFun_eval_infinitePi _).integrable_exp_mul_sum (fun k ↦ measurable_pi_apply k) hint_k)
      hae_le).trans (hfN_eq ▸ hprod_le)
  have htend_bound : Tendsto (fun N : ℕ ↦ (1 + ∑ k ∈ Finset.range N, (r k)⁻¹)⁻¹) atTop (𝓝 0) :=
    tendsto_inv_atTop_zero.comp (tendsto_atTop_add_const_left atTop 1
      ((not_summable_iff_tendsto_nat_atTop_of_nonneg fun k ↦ inv_nonneg.mpr (hr k).le).mp hdiv))
  have hint_zero : ∫ e, g e ∂μ = 0 :=
    le_antisymm (le_of_tendsto_of_tendsto' tendsto_const_nhds htend_bound hint_le)
      (integral_nonneg hg_nonneg)
  filter_upwards [(integral_eq_zero_iff_of_nonneg hg_nonneg hg_int).mp hint_zero] with e he
  by_contra hne
  have hpos : 0 < g e := by dsimp only [g]; rw [ite_eq_right hne]; exact Real.exp_pos _
  rw [he] at hpos
  exact lt_irrefl 0 hpos

/-- **Divergent reciprocal-rate local finiteness**: if `r k > 0` for all `k` and
`¬ Summable (fun k ↦ (r k)⁻¹)`, then `pureBirthLaw r`-almost every point measure `ν` is locally
finite on `ℝ≥0`. -/
theorem ae_isLocallyFiniteMeasure_pureBirthLaw_of_not_summable_inv {r : ℕ → ℝ}
    (hr : ∀ k, 0 < r k) (hdiv : ¬ Summable fun k ↦ (r k)⁻¹) :
    ∀ᵐ ν ∂pureBirthLaw r, IsLocallyFiniteMeasure ν := by
  let μ := Measure.infinitePi fun j : ℕ ↦ nnrealExpMeasure (r j)
  have hcoe_meas : Measurable fun (e : ℕ → ℝ≥0) (j : ℕ) ↦ (e j : ℝ) :=
    measurable_pi_iff.mpr fun j ↦ NNReal.continuous_coe.measurable.comp (measurable_pi_apply j)
  have hmeas_top : MeasurableSet {e : ℕ → ℝ | (∑' k : ℕ, ENNReal.ofReal (e k)) = ∞} :=
    measurableSet_eq_fun (by fun_prop) measurable_const
  have hae_pi : ∀ᵐ e : ℕ → ℝ≥0 ∂μ, (∑' k : ℕ, (e k : ℝ≥0∞)) = ∞ := by
    have hae' : ∀ᵐ e' ∂μ.map (fun (e : ℕ → ℝ≥0) (j : ℕ) ↦ (e j : ℝ)),
        (∑' k : ℕ, ENNReal.ofReal (e' k)) = ∞ := by
      rw [map_comp_coe_infinitePi_nnrealExpMeasure hr]
      exact ae_tsum_ofReal_eq_top_of_not_summable_inv hr hdiv
    simpa [ENNReal.ofReal] using (ae_map_iff hcoe_meas.aemeasurable hmeas_top).mp hae'
  have hmeas_lf : MeasurableSet {ν : Measure ℝ≥0 | IsLocallyFiniteMeasure ν} := by
    have heq : {ν : Measure ℝ≥0 | IsLocallyFiniteMeasure ν} =
        ⋂ n : ℕ, {ν : Measure ℝ≥0 | ν (Iic (n : ℝ≥0)) < ∞} := by
      ext ν; simp only [mem_ofPred_eq, mem_iInter]
      refine ⟨fun _ n ↦ measure_Iic_lt_top, fun hfin ↦ ⟨fun x ↦ ?_⟩⟩
      obtain ⟨n, hn⟩ := exists_nat_gt x
      exact ⟨Iic (n : ℝ≥0), Iic_mem_nhds hn, hfin n⟩
    rw [heq]
    exact MeasurableSet.iInter fun n ↦
      measurableSet_lt (Measure.measurable_coe measurableSet_Iic) measurable_const
  rw [pureBirthLaw_def, ae_map_iff measurable_pureBirthPointMap.aemeasurable hmeas_lf]
  filter_upwards [hae_pi] with e he
  refine ⟨fun x ↦ ?_⟩
  have hlt : ((x + 1 : ℝ≥0) : ℝ≥0∞) < ⨆ N : ℕ, ∑ k ∈ Finset.range N, (e k : ℝ≥0∞) := by
    rw [← ENNReal.tsum_eq_iSup_nat, he]; exact ENNReal.coe_lt_top
  obtain ⟨N, hN⟩ := lt_iSup_iff.mp hlt
  have hxN : x + 1 < ∑ k ∈ Finset.range N, e k := by
    rw [← ENNReal.coe_lt_coe]; push_cast; exact hN
  refine ⟨Iic (x + 1), Iic_mem_nhds (lt_add_one x), ?_⟩
  rw [pureBirthPointMap_Iic]
  have hsum_eq : (∑' m : ℕ, if ∑ j ∈ Finset.range (m + 1), e j ≤ x + 1 then (1 : ℝ≥0∞) else 0) =
      ∑ m ∈ Finset.range N, if ∑ j ∈ Finset.range (m + 1), e j ≤ x + 1 then (1 : ℝ≥0∞) else 0 := by
    refine tsum_eq_sum fun m hm ↦ ?_
    have hm_ge : N ≤ m := le_of_not_gt (mt Finset.mem_range.mpr hm)
    have hnot_le : ¬ ∑ j ∈ Finset.range (m + 1), e j ≤ x + 1 :=
      not_le.mpr (hxN.trans_le (Finset.sum_le_sum_of_subset (Finset.range_mono (by omega))))
    simp [hnot_le]
  rw [hsum_eq]
  exact ENNReal.sum_lt_top.mpr fun _ _ ↦ by split_ifs <;> simp

/-- Under divergent reciprocal rates (`¬ Summable (fun k ↦ (r k)⁻¹)`), `pureBirthLaw r`-almost
every point measure `ν` assigns zero mass to `{0}`. -/
theorem ae_atom_zero_pureBirthLaw_of_not_summable_inv {r : ℕ → ℝ}
    (hr : ∀ k, 0 < r k) (hdiv : ¬ Summable fun k ↦ (r k)⁻¹) :
    ∀ᵐ ν ∂pureBirthLaw r, ν {0} = 0 := by
  have _ : ∀ j : ℕ, IsProbabilityMeasure (nnrealExpMeasure (r j)) :=
    fun j ↦ isProbabilityMeasure_nnrealExpMeasure (hr j)
  let μ := Measure.infinitePi fun j : ℕ ↦ nnrealExpMeasure (r j)
  have hmeas_zero : MeasurableSet {ν : Measure ℝ≥0 | ν {0} = 0} :=
    measurableSet_eq_fun (Measure.measurable_coe (measurableSet_singleton 0)) measurable_const
  have hae_e0 : ∀ᵐ e : ℕ → ℝ≥0 ∂μ, 0 < e 0 := by
    have hmap : μ.map (fun e : ℕ → ℝ≥0 ↦ e 0) = nnrealExpMeasure (r 0) :=
      Measure.infinitePi_map_eval (μ := fun j : ℕ ↦ nnrealExpMeasure (r j)) 0
    have hae' : ∀ᵐ x : ℝ≥0 ∂nnrealExpMeasure (r 0), 0 < x := by
      rw [nnrealExpMeasure_def, ae_map_iff measurable_real_toNNReal.aemeasurable measurableSet_Ioi]
      exact (ae_pos_expMeasure (r 0)).mono fun _ hy ↦ Real.toNNReal_pos.mpr hy
    have hae'' : ∀ᵐ x : ℝ≥0 ∂μ.map (fun e ↦ e 0), 0 < x := by rwa [hmap]
    exact (ae_map_iff (measurable_pi_apply 0).aemeasurable measurableSet_Ioi).mp hae''
  have hae_pt : ∀ᵐ ν ∂pureBirthLaw r, ν {0} = 0 := by
    rw [pureBirthLaw_def, ae_map_iff measurable_pureBirthPointMap.aemeasurable hmeas_zero]
    filter_upwards [hae_e0] with e he0
    rw [pureBirthPointMap_apply e (measurableSet_singleton 0), tsum_eq_zero_iff]
    intro k
    have hpos : 0 < ∑ j ∈ Finset.range (k + 1), e j :=
      he0.trans_le (Finset.single_le_sum (f := fun j ↦ e j) (fun _ _ ↦ by positivity)
        (Finset.mem_range.mpr (Nat.zero_lt_succ k)))
    exact Set.indicator_of_notMem hpos.ne' _
  filter_upwards [ae_isLocallyFiniteMeasure_pureBirthLaw_of_not_summable_inv hr hdiv, hae_pt]
    with ν _ hν0
  exact hν0

/-! ### 4. Stochastic Rate Monotonicity -/

private def pureBirthScaleTree (r : ℕ → ℝ) (w : List ℕ × ℕ → ℝ) (u : List ℕ) : Measure ℝ≥0 :=
  pureBirthPointMap fun k : ℕ ↦ Real.toNNReal ((r k)⁻¹ * w (u, k))

@[fun_prop] private lemma measurable_pureBirthScaleTree (r : ℕ → ℝ) :
    Measurable (pureBirthScaleTree r) :=
  measurable_pi_iff.mpr fun u ↦ measurable_pureBirthPointMap.comp
    (measurable_pi_iff.mpr fun k ↦ by fun_prop)

private lemma map_pureBirthScaleTree {r : ℕ → ℝ} (hr : ∀ k, 0 < r k) :
    (Measure.infinitePi fun _ : List ℕ × ℕ ↦ expMeasure 1).map (pureBirthScaleTree r) =
      cmjLaw (pureBirthLaw r) := by
  have _ : IsProbabilityMeasure (expMeasure 1) := isProbabilityMeasure_expMeasure zero_lt_one
  have _ : ∀ k : ℕ, IsProbabilityMeasure (nnrealExpMeasure (r k)) :=
    fun k ↦ isProbabilityMeasure_nnrealExpMeasure (hr k)
  have _ : IsProbabilityMeasure (pureBirthLaw r) := isProbabilityMeasure_pureBirthLaw hr
  let P0 := Measure.infinitePi fun _ : List ℕ × ℕ ↦ expMeasure 1
  let f1 : (List ℕ × ℕ → ℝ) → List ℕ → ℕ → ℝ≥0 :=
    fun w u k ↦ Real.toNNReal ((r k)⁻¹ * w (u, k))
  let f2 : (List ℕ → ℕ → ℝ≥0) → List ℕ → Measure ℝ≥0 := fun g u ↦ pureBirthPointMap (g u)
  let g1 : (List ℕ × ℕ → ℝ) → List ℕ × ℕ → ℝ≥0 := fun w p ↦ Real.toNNReal ((r p.2)⁻¹ * w p)
  have hmap1 : P0.map f1 = Measure.infinitePi fun _ : List ℕ ↦
      Measure.infinitePi fun k : ℕ ↦ nnrealExpMeasure (r k) := by
    have hg1_ind : iIndepFun (fun (p : List ℕ × ℕ) (w : List ℕ × ℕ → ℝ) ↦ g1 w p) P0 :=
      (iIndepFun_eval_infinitePi _).comp
        (fun (p : List ℕ × ℕ) (x : ℝ) ↦ Real.toNNReal ((r p.2)⁻¹ * x)) (fun _ ↦ by fun_prop)
    have hg1_map : P0.map g1 =
        Measure.infinitePi fun p : List ℕ × ℕ ↦ nnrealExpMeasure (r p.2) := by
      change P0.map (fun w p ↦ g1 w p) = _
      rw [(iIndepFun_iff_map_fun_eq_infinitePi_map (fun _ ↦ by fun_prop)).mp hg1_ind]
      refine congrArg Measure.infinitePi (funext fun p ↦ ?_)
      have hm1 : Measurable (fun x : ℝ ↦ Real.toNNReal ((r p.2)⁻¹ * x)) := by fun_prop
      have hcomp1 : P0.map (fun w : List ℕ × ℕ → ℝ ↦ Real.toNNReal ((r p.2)⁻¹ * w p)) =
          (P0.map (fun w ↦ w p)).map (fun x : ℝ ↦ Real.toNNReal ((r p.2)⁻¹ * x)) :=
        (Measure.map_map hm1 (measurable_pi_apply p)).symm
      have hcomp2 : (expMeasure 1).map (fun x : ℝ ↦ Real.toNNReal ((r p.2)⁻¹ * x)) =
          ((expMeasure 1).map (fun x : ℝ ↦ (r p.2)⁻¹ * x)).map Real.toNNReal :=
        (Measure.map_map measurable_real_toNNReal (measurable_const_mul _)).symm
      change P0.map (fun w ↦ Real.toNNReal ((r p.2)⁻¹ * w p)) = _
      rw [hcomp1, Measure.infinitePi_map_eval (μ := fun _ : List ℕ × ℕ ↦ expMeasure 1) p,
        hcomp2, expMeasure_map_const_mul (inv_pos.mpr (hr p.2)), one_div, inv_inv (r p.2),
        nnrealExpMeasure_def]
    have hf1_eq : f1 = (MeasurableEquiv.curry (List ℕ) ℕ ℝ≥0) ∘ g1 := rfl
    rw [hf1_eq, ← Measure.map_map (MeasurableEquiv.curry (List ℕ) ℕ ℝ≥0).measurable (by fun_prop),
      hg1_map,
      Measure.infinitePi_map_curry (μ := fun (_ : List ℕ) (k : ℕ) ↦ nnrealExpMeasure (r k))]
  have hmap2 : (Measure.infinitePi fun _ : List ℕ ↦
        Measure.infinitePi fun k : ℕ ↦ nnrealExpMeasure (r k)).map f2 =
      cmjLaw (pureBirthLaw r) := by
    let Q := Measure.infinitePi fun _ : List ℕ ↦
      Measure.infinitePi fun k : ℕ ↦ nnrealExpMeasure (r k)
    have hind2 : iIndepFun (fun (u : List ℕ) (g : List ℕ → ℕ → ℝ≥0) ↦ f2 g u) Q :=
      (iIndepFun_eval_infinitePi _).comp (fun _ ↦ pureBirthPointMap)
        (fun _ ↦ measurable_pureBirthPointMap)
    change Q.map (fun g u ↦ f2 g u) = _
    rw [(iIndepFun_iff_map_fun_eq_infinitePi_map (fun _ ↦ by fun_prop)).mp hind2, cmjLaw_def]
    refine congrArg Measure.infinitePi (funext fun u ↦ ?_)
    have h1 : (fun g : List ℕ → ℕ → ℝ≥0 ↦ f2 g u) = pureBirthPointMap ∘ (fun g ↦ g u) := rfl
    rw [h1, ← Measure.map_map measurable_pureBirthPointMap (measurable_pi_apply u),
      Measure.infinitePi_map_eval, pureBirthLaw_def]
  change P0.map (f2 ∘ f1) = _
  rw [← Measure.map_map (by fun_prop) (by fun_prop), hmap1, hmap2]

private lemma cmjExplosionTime_pureBirthScaleTree_anti {r r' : ℕ → ℝ}
    (hr : ∀ k, 0 < r k) (hle : ∀ k, r k ≤ r' k) (w : List ℕ × ℕ → ℝ) :
    cmjExplosionTime (pureBirthScaleTree r' w) ≤ cmjExplosionTime (pureBirthScaleTree r w) := by
  have hocc : ∀ (u : List ℕ) (k : ℕ),
      (pureBirthScaleTree r' w u).occurrenceTime k ≤
        (pureBirthScaleTree r w u).occurrenceTime k := by
    intro u k
    simp only [pureBirthScaleTree, occurrenceTime_pureBirthPointMap, ENNReal.coe_le_coe]
    refine Finset.sum_le_sum fun j _ ↦ ?_
    rcases le_or_gt 0 (w (u, j)) with hw | hw
    · exact Real.toNNReal_mono (mul_le_mul_of_nonneg_right (inv_anti₀ (hr j) (hle j)) hw)
    · have hle0 : (r' j)⁻¹ * w (u, j) ≤ 0 :=
        mul_nonpos_of_nonneg_of_nonpos (inv_nonneg.mpr ((hr j).trans_le (hle j)).le) hw.le
      simp [Real.toNNReal_of_nonpos hle0]
  have hbt : ∀ u : List ℕ,
      clusterBirthTime (pureBirthScaleTree r' w) u ≤
        clusterBirthTime (pureBirthScaleTree r w) u := by
    intro u
    induction u with
    | nil => simp
    | cons i u ih => simp only [clusterBirthTime_cons]; exact add_le_add ih (hocc u i)
  have hord : ∀ n : ℕ,
      cmjBirthTimeOrd (pureBirthScaleTree r' w) n ≤ cmjBirthTimeOrd (pureBirthScaleTree r w) n := by
    intro n
    simp only [cmjBirthTimeOrd_def, Measure.occurrenceTime_def, le_iInf_iff]
    intro t ht
    refine iInf_le_of_le t (iInf_le_of_le (ht.trans ?_) le_rfl)
    rw [cmjPointMeasure_Iic, cmjPointMeasure_Iic]
    refine tsum_le_tsum fun u ↦ ?_
    by_cases hu : clusterBirthTime (pureBirthScaleTree r w) u ≤ (t : ℝ≥0∞)
    · simp [hu, (hbt u).trans hu]
    · simp [hu]
  rw [cmjExplosionTime_def, cmjExplosionTime_def]
  exact iSup_mono hord

/-- **Stochastic rate monotonicity of explosion time**: if `0 < r k ≤ r' k` for all `k : ℕ`, then
`cmjExplosionTime` under `cmjLaw (pureBirthLaw r')` dominates `cmjExplosionTime` under
`cmjLaw (pureBirthLaw r)` from below (`P_r(τ_∞ ≤ t) ≤ P_{r'}(τ_∞ ≤ t)` for all `t : ℝ≥0∞`). -/
theorem cmjLaw_pureBirthLaw_cmjExplosionTime_le_mono {r r' : ℕ → ℝ}
    (hr : ∀ k, 0 < r k) (hle : ∀ k, r k ≤ r' k) (t : ℝ≥0∞) :
    cmjLaw (pureBirthLaw r) {ω | cmjExplosionTime ω ≤ t} ≤
      cmjLaw (pureBirthLaw r') {ω | cmjExplosionTime ω ≤ t} := by
  have hr' : ∀ k, 0 < r' k := fun k ↦ (hr k).trans_le (hle k)
  have hset : MeasurableSet {ω : List ℕ → Measure ℝ≥0 | cmjExplosionTime ω ≤ t} :=
    measurableSet_le measurable_cmjExplosionTime measurable_const
  rw [← map_pureBirthScaleTree hr, ← map_pureBirthScaleTree hr',
    Measure.map_apply (measurable_pureBirthScaleTree r) hset,
    Measure.map_apply (measurable_pureBirthScaleTree r') hset]
  exact measure_mono fun w hw ↦ (cmjExplosionTime_pureBirthScaleTree_anti hr hle w).trans hw

/-- **Rate-monotonicity corollary for non-explosion**: if `0 < r k ≤ r' k` for all `k : ℕ` and the
faster pure birth CMJ process `pureBirthLaw r'` is non-explosive, then `pureBirthLaw r` is also
non-explosive. -/
theorem isNonExplosiveCMJ_pureBirthLaw_of_le {r r' : ℕ → ℝ}
    (hr : ∀ k, 0 < r k) (hle : ∀ k, r k ≤ r' k) (h : IsNonExplosiveCMJ (pureBirthLaw r')) :
    IsNonExplosiveCMJ (pureBirthLaw r) := by
  rw [isNonExplosiveCMJ_iff] at h ⊢
  have hcov : cmjExplosionEvent = ⋃ n : ℕ, {ω | cmjExplosionTime ω ≤ (n : ℝ≥0∞)} := by
    ext ω; simp only [mem_cmjExplosionEvent_iff, mem_iUnion, mem_ofPred_eq]
    refine ⟨fun hlt ↦ ?_, fun ⟨n, hn⟩ ↦ hn.trans_lt (ENNReal.natCast_lt_top n)⟩
    obtain ⟨n, hn⟩ := exists_nat_ge (cmjExplosionTime ω).toNNReal
    refine ⟨n, ?_⟩
    rw [← ENNReal.coe_toNNReal hlt.ne]; exact_mod_cast hn
  rw [hcov, measure_iUnion_null_iff]
  intro n
  have hle_n : cmjLaw (pureBirthLaw r') {ω | cmjExplosionTime ω ≤ (n : ℝ≥0∞)} = 0 :=
    le_antisymm (h ▸ measure_mono fun ω hω ↦
      (mem_cmjExplosionEvent_iff ω).mpr (hω.trans_lt (ENNReal.natCast_lt_top n))) zero_le
  exact le_antisymm ((cmjLaw_pureBirthLaw_cmjExplosionTime_le_mono hr hle (n : ℝ≥0∞)).trans
    (le_of_eq hle_n)) zero_le

/-! ### 5. Integer-Shape Gamma Lower Tail Estimate -/

/-- The sum `∑ j ∈ Finset.range d, Y j` of `d ≥ 1` mutually independent `expMeasure α` random
variables (`α > 0`) has the integer-shape Gamma law `gammaMeasure (d : ℝ) α`. -/
theorem hasLaw_sum_iid_expMeasure_gammaMeasure {Ω : Type*} [MeasurableSpace Ω]
    {P : Measure Ω} {d : ℕ} (hd : 1 ≤ d) {α : ℝ} (hα : 0 < α)
    {Y : ℕ → Ω → ℝ} (hind : iIndepFun Y P) (hlaw : ∀ j < d, HasLaw (Y j) (expMeasure α) P) :
    HasLaw (fun ω ↦ ∑ j ∈ Finset.range d, Y j ω) (gammaMeasure (d : ℝ) α) P := by
  have _ : SigmaFinite (expMeasure α) := by rw [expMeasure]; infer_instance
  let Y' : Fin d → Ω → ℝ := fun j ↦ Y j.val
  have hind' : iIndepFun Y' P := hind.precomp (Fin.val_injective (n := d))
  have hmeas' : ∀ j : Fin d, AEMeasurable (Y' j) P := fun j ↦ (hlaw j.val j.isLt).aemeasurable
  have hrec : ∀ k : ℕ, (hk : k < d) →
      HasLaw (fun ω ↦ ∑ j ∈ Finset.range (k + 1), Y j ω)
        (gammaMeasure ((k + 1 : ℕ) : ℝ) α) P := by
    intro k
    induction k with
    | zero =>
      intro hk
      have h1 : (fun ω ↦ ∑ j ∈ Finset.range 1, Y j ω) = Y 0 := by ext ω; simp
      rw [h1, Nat.cast_one]; exact hlaw 0 hk
    | succ k ih =>
      intro hk
      let s : Finset (Fin d) := Finset.univ.filter fun j : Fin d ↦ j.val < k + 1
      let idx : Fin d := ⟨k + 1, hk⟩
      have hind_step : IndepFun (∑ j ∈ s, Y' j) (Y' idx) P :=
        hind'.indepFun_finsetSum_of_notMem₀ hmeas' (by simp [s, idx])
      have hsum_eq : (∑ j ∈ s, Y' j) = fun ω ↦ ∑ j ∈ Finset.range (k + 1), Y j ω := by
        ext ω; simp only [Finset.sum_apply, s, Y']
        refine Finset.sum_nbij' (fun j : Fin d ↦ j.val)
          (fun m ↦ if hm : m < d then ⟨m, hm⟩ else ⟨0, by omega⟩)
          (fun _ hj ↦ Finset.mem_range.mpr (Finset.mem_filter.mp hj).2)
          (fun m hm ↦ by
            have hm' : m < d := Nat.lt_of_lt_of_le (Finset.mem_range.mp hm) (Nat.le_of_lt hk)
            simp only [Finset.mem_filter, Finset.mem_univ, hm', ↓reduceDIte, true_and]
            exact Finset.mem_range.mp hm)
          (fun j _ ↦ by simp [j.isLt])
          (fun m hm ↦ by
            have hm' : m < d := Nat.lt_of_lt_of_le (Finset.mem_range.mp hm) (Nat.le_of_lt hk)
            simp [hm'])
          (fun j _ ↦ rfl)
      rw [hsum_eq] at hind_step
      have hadd := hind_step.hasLaw_add (ih (Nat.lt_of_succ_lt hk)) (hlaw (k + 1) hk)
      rw [expMeasure, gammaMeasure_conv_gammaMeasure (by positivity) zero_lt_one hα] at hadd
      have hcast : (((k + 1 : ℕ) : ℝ) + 1) = ((k + 1 + 1 : ℕ) : ℝ) := by push_cast; ring
      have hfun_eq : (fun ω ↦ ∑ j ∈ Finset.range (k + 1), Y j ω) + Y (k + 1) =
          fun ω ↦ ∑ j ∈ Finset.range (k + 1 + 1), Y j ω := by
        ext ω; simp [Finset.sum_range_succ]
      rwa [hcast, hfun_eq] at hadd
  obtain ⟨k, rfl⟩ := Nat.exists_eq_add_of_le' hd
  exact hrec k (Nat.lt_succ_self k)

private lemma factorial_le_pow_self (d : ℕ) : d.factorial ≤ d ^ d := by
  induction d with
  | zero => simp
  | succ d ih =>
    rw [Nat.factorial_succ, pow_succ']
    exact Nat.mul_le_mul_left (d + 1) (ih.trans (Nat.pow_le_pow_left (Nat.le_succ d) d))

/-- **Lower tail bound for integer-shape Gamma distributions**: for `d ≥ 1`, `α > 0`, and `t > 0`,
`exp (-(α * t)) * (α * t / d) ^ d ≤ ((α * t) ^ d * exp (-(α * t))) / d!
≤ (gammaMeasure d α).real (Iic t)`. -/
theorem measureReal_Iic_gammaMeasure_nat_ge {d : ℕ} (hd : 1 ≤ d) {α t : ℝ}
    (hα : 0 < α) (ht : 0 < t) :
    Real.exp (-(α * t)) * ((α * t / d) ^ d) ≤
      ((α * t) ^ d * Real.exp (-(α * t))) / (d.factorial : ℝ) ∧
    ((α * t) ^ d * Real.exp (-(α * t))) / (d.factorial : ℝ) ≤
      (gammaMeasure (d : ℝ) α).real (Iic t) := by
  have hd_pos : (0 : ℝ) < (d : ℝ) := Nat.cast_pos.mpr (by omega)
  have _ : IsProbabilityMeasure (gammaMeasure (d : ℝ) α) :=
    isProbabilityMeasure_gammaMeasure hd_pos hα
  constructor
  · have hnum : 0 ≤ (α * t) ^ d * Real.exp (-(α * t)) := by positivity
    have hfac_le : (d.factorial : ℝ) ≤ (d : ℝ) ^ d := by exact_mod_cast factorial_le_pow_self d
    rw [div_pow, mul_comm (Real.exp (-(α * t))), div_mul_eq_mul_div]
    exact div_le_div_of_nonneg_left hnum (Nat.cast_pos.mpr (Nat.factorial_pos d)) hfac_le
  · have hcdf : (gammaMeasure (d : ℝ) α).real (Iic t) =
        ∫ x in Iic t, gammaPDFReal (d : ℝ) α x := by
      rw [← cdf_eq_real, cdf_gammaMeasure_eq_integral hd_pos hα t]
    have hint := integrable_gammaPDFReal hd_pos hα
    have hzero : ∫ x in Iic (0 : ℝ), gammaPDFReal (d : ℝ) α x = 0 := by
      rw [integral_Iic_eq_integral_Iio, setIntegral_congr_fun measurableSet_Iio
        (fun x hx ↦ by rw [gammaPDFReal, ite_eq_right (not_le.mpr hx)])]
      exact integral_zero _ _
    have hsplit : ∫ x in Iic t, gammaPDFReal (d : ℝ) α x =
        ∫ x in (0 : ℝ)..t, gammaPDFReal (d : ℝ) α x := by
      rw [← Iic_union_Ioc_eq_Iic ht.le,
        setIntegral_union (Iic_disjoint_Ioc le_rfl) measurableSet_Ioc
          hint.integrableOn hint.integrableOn,
        hzero, zero_add, intervalIntegral.integral_of_le ht.le]
    let c : ℝ := α ^ d / ((d - 1).factorial : ℝ) * Real.exp (-(α * t))
    have hmono : ∫ x in (0 : ℝ)..t, c * x ^ (d - 1) ≤
        ∫ x in (0 : ℝ)..t, gammaPDFReal (d : ℝ) α x := by
      rw [intervalIntegral.integral_of_le ht.le, intervalIntegral.integral_of_le ht.le]
      refine setIntegral_mono_on (Continuous.integrableOn_Ioc (by fun_prop))
        hint.integrableOn measurableSet_Ioc fun x hx ↦ ?_
      rw [gammaPDFReal_nat_eq hd hx.1.le]
      have hexp : Real.exp (-(α * t)) ≤ Real.exp (-(α * x)) :=
        Real.exp_le_exp.mpr (by nlinarith [hx.2])
      have hnum2 : 0 ≤ α ^ d / ((d - 1).factorial : ℝ) * x ^ (d - 1) :=
        mul_nonneg (div_nonneg (pow_nonneg hα.le _) (Nat.cast_nonneg _)) (pow_nonneg hx.1.le _)
      calc c * x ^ (d - 1)
          = (α ^ d / ((d - 1).factorial : ℝ) * x ^ (d - 1)) * Real.exp (-(α * t)) := by
            dsimp only [c]; ring
        _ ≤ (α ^ d / ((d - 1).factorial : ℝ) * x ^ (d - 1)) * Real.exp (-(α * x)) :=
            mul_le_mul_of_nonneg_left hexp hnum2
    have heval : ∫ x in (0 : ℝ)..t, c * x ^ (d - 1) =
        ((α * t) ^ d * Real.exp (-(α * t))) / (d.factorial : ℝ) := by
      have hd1 : (d : ℝ) = ((d - 1 : ℕ) : ℝ) + 1 := by exact_mod_cast (Nat.sub_add_cancel hd).symm
      rw [intervalIntegral.integral_const_mul, integral_pow, Nat.sub_add_cancel hd,
        zero_pow (by omega), sub_zero, ← hd1]
      have hfac : (d : ℝ) * ((d - 1).factorial : ℝ) = (d.factorial : ℝ) := by
        exact_mod_cast Nat.mul_factorial_pred (by omega : d ≠ 0)
      dsimp only [c]
      rw [mul_pow, ← hfac]
      have hd_ne : (d : ℝ) ≠ 0 := hd_pos.ne'
      have hfac_ne : ((d - 1).factorial : ℝ) ≠ 0 :=
        Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero _)
      field_simp
    rw [hcdf, hsplit, ← heval]
    exact hmono

/-! ### 6. Distinctness of Birth Times and Atomlessness of Explosion Time -/

private def pureBirthTreeReal (r : ℕ → ℝ) (w : List ℕ × ℕ → ℝ) : List ℕ → ℝ
  | [] => 0
  | i :: u => pureBirthTreeReal r w u + ∑ j ∈ Finset.range (i + 1), (r j)⁻¹ * w (u, j)

private def pureBirthCoeff : List ℕ → List ℕ × ℕ → ℕ
  | [], _ => 0
  | i :: u, (x, j) => pureBirthCoeff u (x, j) + if x = u ∧ j ≤ i then 1 else 0

private def zeroAt {ι : Type*} (p₀ : ι) (w : ι → ℝ) (p : ι) : ℝ := by
  classical
  exact if p = p₀ then 0 else w p

@[simp] private lemma zeroAt_self {ι : Type*} (p₀ : ι) (w : ι → ℝ) : zeroAt p₀ w p₀ = 0 := by
  classical
  simp [zeroAt]

private lemma zeroAt_of_ne {ι : Type*} {p p₀ : ι} (hp : p ≠ p₀) (w : ι → ℝ) :
    zeroAt p₀ w p = w p := by
  classical
  simp [zeroAt, hp]

private lemma pureBirthTreeReal_decomp (r : ℕ → ℝ) (w : List ℕ × ℕ → ℝ) (p₀ : List ℕ × ℕ)
    (v : List ℕ) :
    pureBirthTreeReal r w v =
      (pureBirthCoeff v p₀ : ℝ) * (r p₀.2)⁻¹ * w p₀ +
        pureBirthTreeReal r (zeroAt p₀ w) v := by
  rcases p₀ with ⟨x₀, j₀⟩
  induction v with
  | nil => simp [pureBirthTreeReal, pureBirthCoeff]
  | cons i u ih =>
    simp only [pureBirthTreeReal, pureBirthCoeff, Nat.cast_add]
    have hsum : (∑ j ∈ Finset.range (i + 1), (r j)⁻¹ * w (u, j)) =
        ((if x₀ = u ∧ j₀ ≤ i then (1 : ℕ) else 0 : ℕ) : ℝ) * (r j₀)⁻¹ * w (x₀, j₀) +
          ∑ j ∈ Finset.range (i + 1), (r j)⁻¹ * zeroAt (x₀, j₀) w (u, j) := by
      by_cases hx : x₀ = u ∧ j₀ ≤ i
      · rcases hx with ⟨rfl, hj⟩
        have hmem : j₀ ∈ Finset.range (i + 1) := Finset.mem_range.mpr (Nat.lt_succ_of_le hj)
        rw [ite_eq_left ⟨rfl, hj⟩, Nat.cast_one, one_mul,
          ← Finset.add_sum_erase _ _ hmem, ← Finset.add_sum_erase _ _ hmem]
        simp only [zeroAt_self, mul_zero, zero_add]
        refine congrArg ((r j₀)⁻¹ * w (x₀, j₀) + ·) (Finset.sum_congr rfl fun j hj' ↦ ?_)
        have hne : (x₀, j) ≠ (x₀, j₀) := fun h ↦
          (Finset.mem_erase.mp hj').1 (Prod.mk.inj h).2
        rw [zeroAt_of_ne hne]
      · rw [ite_eq_right hx, Nat.cast_zero, zero_mul, zero_mul, zero_add]
        refine Finset.sum_congr rfl fun j hj ↦ ?_
        have hne : (u, j) ≠ (x₀, j₀) := by
          rintro h; obtain ⟨rfl, rfl⟩ := Prod.mk.inj h
          exact hx ⟨rfl, Nat.le_of_lt_succ (Finset.mem_range.mp hj)⟩
        rw [zeroAt_of_ne hne]
    rw [ih, hsum]; ring

private lemma pureBirthCoeff_eq_zero_of_length_le {v : List ℕ} {p : List ℕ × ℕ}
    (hlen : v.length ≤ p.1.length) :
    pureBirthCoeff v p = 0 := by
  rcases p with ⟨x, j⟩
  dsimp only at hlen
  induction v with
  | nil => rfl
  | cons i u ih =>
    simp only [List.length_cons] at hlen
    have hne : x ≠ u := fun h ↦ by subst h; omega
    simp [pureBirthCoeff, ih (by omega), hne]

private lemma exists_suffix_of_pureBirthCoeff_pos {v : List ℕ} {x : List ℕ} {j : ℕ}
    (hpos : 0 < pureBirthCoeff v (x, j)) :
    ∃ m ≥ j, (m :: x) <:+ v := by
  induction v with
  | nil => simp [pureBirthCoeff] at hpos
  | cons i u ih =>
    simp only [pureBirthCoeff] at hpos
    by_cases hx : x = u ∧ j ≤ i
    · rcases hx with ⟨rfl, hj⟩; exact ⟨i, hj, List.suffix_rfl⟩
    · simp only [hx, ↓reduceIte, add_zero] at hpos
      obtain ⟨m, hm, hsuf⟩ := ih hpos
      exact ⟨m, hm, hsuf.trans ⟨[i], rfl⟩⟩

private lemma exists_pureBirthCoeff_ne_of_length_le {u v : List ℕ}
    (hlen : v.length ≤ u.length) (huv : u ≠ v) :
    ∃ p₀ : List ℕ × ℕ, pureBirthCoeff u p₀ ≠ pureBirthCoeff v p₀ := by
  cases u with
  | nil => exact absurd (List.eq_nil_of_length_eq_zero (Nat.eq_zero_of_le_zero hlen)).symm huv
  | cons i u' =>
    have hc1 : pureBirthCoeff (i :: u') (u', i) = 1 := by
      simp [pureBirthCoeff, pureBirthCoeff_eq_zero_of_length_le (v := u') (p := (u', i)) le_rfl]
    by_cases h1 : pureBirthCoeff v (u', i) = 1
    · obtain ⟨m, hm, hsuf⟩ := exists_suffix_of_pureBirthCoeff_pos (h1 ▸ zero_lt_one)
      have hlen_eq : (m :: u').length = v.length := by
        have h1' := hsuf.length_le; simp only [List.length_cons] at hlen h1' ⊢; omega
      have hv_eq : m :: u' = v := hsuf.eq_of_length hlen_eq
      have hgt : i < m := lt_of_le_of_ne hm fun h ↦ huv (by rw [← hv_eq, h])
      refine ⟨(u', m), ?_⟩
      have hcm : pureBirthCoeff v (u', m) = 1 := by
        rw [← hv_eq]
        simp [pureBirthCoeff, pureBirthCoeff_eq_zero_of_length_le (v := u') (p := (u', m)) le_rfl]
      have hci : pureBirthCoeff (i :: u') (u', m) = 0 := by
        simp [pureBirthCoeff, pureBirthCoeff_eq_zero_of_length_le (v := u') (p := (u', m)) le_rfl,
          not_le.mpr hgt]
      omega
    · exact ⟨(u', i), by omega⟩

private lemma exists_pureBirthCoeff_ne {u v : List ℕ} (huv : u ≠ v) :
    ∃ p₀ : List ℕ × ℕ, pureBirthCoeff u p₀ ≠ pureBirthCoeff v p₀ := by
  rcases le_total v.length u.length with hle | hle
  · exact exists_pureBirthCoeff_ne_of_length_le hle huv
  · obtain ⟨p₀, hp₀⟩ := exists_pureBirthCoeff_ne_of_length_le hle huv.symm
    exact ⟨p₀, hp₀.symm⟩

private def zeroExtendCompl {ι : Type*} (p₀ : ι) (y : ({p₀}ᶜ : Set ι) → ℝ) (p : ι) : ℝ := by
  classical
  exact if hp : p ∈ ({p₀}ᶜ : Set ι) then y ⟨p, hp⟩ else 0

private lemma measurable_zeroExtendCompl {ι : Type*} (p₀ : ι) :
    Measurable (zeroExtendCompl p₀) := by
  classical
  refine measurable_pi_iff.mpr fun p ↦ ?_
  change Measurable fun y : ({p₀}ᶜ : Set ι) → ℝ ↦ if hp : p ∈ ({p₀}ᶜ : Set ι) then y ⟨p, hp⟩ else 0
  by_cases hp : p ∈ ({p₀}ᶜ : Set ι)
  · simp only [hp, ↓reduceDIte]
    exact measurable_pi_apply (⟨p, hp⟩ : ({p₀}ᶜ : Set ι))
  · simp only [hp, ↓reduceDIte]; exact measurable_const

private lemma zeroExtendCompl_domRestrict {ι : Type*} (p₀ : ι) (w : ι → ℝ) :
    zeroExtendCompl p₀ (({p₀}ᶜ : Set ι).domRestrict w) = zeroAt p₀ w := by
  classical
  ext p
  by_cases hp : p = p₀
  · subst hp; simp [zeroExtendCompl, zeroAt]
  · simp [zeroExtendCompl, zeroAt, hp]

private lemma null_eq_zeroExtendCompl_exp {ι : Type*} (p₀ : ι)
    (g : (({p₀}ᶜ : Set ι) → ℝ) → ℝ) (hg : Measurable g) :
    (Measure.infinitePi fun _ : ι ↦ expMeasure 1)
        {w | w p₀ = g (({p₀}ᶜ : Set ι).domRestrict w)} = 0 := by
  have _ : IsProbabilityMeasure (expMeasure 1) := isProbabilityMeasure_expMeasure zero_lt_one
  let P0 := Measure.infinitePi fun _ : ι ↦ expMeasure 1
  let S : Set ι := {p₀}ᶜ
  let Y : (ι → ℝ) → S → ℝ := S.domRestrict
  have hY : Measurable Y := Set.measurable_restrict S
  have hind : IndepFun (fun w : ι → ℝ ↦ w p₀) Y P0 :=
    (indepFun_domRestrict_infinitePi (fun _ : ι ↦ expMeasure 1)
      (disjoint_singleton_left.mpr (Set.notMem_compl_iff.mpr (Set.mem_singleton p₀)))).comp
      (measurable_pi_apply (⟨p₀, Set.mem_singleton p₀⟩ : ({p₀} : Set ι))) measurable_id
  have hX_map : P0.map (fun w : ι → ℝ ↦ w p₀) = expMeasure 1 :=
    Measure.infinitePi_map_eval (μ := fun _ : ι ↦ expMeasure 1) p₀
  let E : Set (ℝ × (S → ℝ)) := {p | p.1 = g p.2}
  have hE : MeasurableSet E := measurableSet_eq_fun measurable_fst (hg.comp measurable_snd)
  have hpre : (fun w : ι → ℝ ↦ (w p₀, Y w)) ⁻¹' E =
      {w | w p₀ = g (({p₀}ᶜ : Set ι).domRestrict w)} := rfl
  rw [← hpre, ← Measure.map_apply ((measurable_pi_apply p₀).prodMk hY) hE,
    hind.map_prod_eq_prod_map_map (measurable_pi_apply p₀).aemeasurable hY.aemeasurable,
    hX_map, Measure.prod_apply_symm hE]
  refine lintegral_eq_zero_of_ae_eq_zero (Eventually.of_forall fun y ↦ ?_)
  have hsec : (fun x : ℝ ↦ (x, y)) ⁻¹' E = ({g y} : Set ℝ) := by ext x; simp [E]
  simp [hsec]

private lemma ae_pos_infinitePi_expMeasure_one :
    ∀ᵐ w : List ℕ × ℕ → ℝ ∂Measure.infinitePi fun _ : List ℕ × ℕ ↦ expMeasure 1,
      ∀ p : List ℕ × ℕ, 0 < w p := by
  have _ : IsProbabilityMeasure (expMeasure 1) := isProbabilityMeasure_expMeasure zero_lt_one
  let P0 := Measure.infinitePi fun _ : List ℕ × ℕ ↦ expMeasure 1
  rw [ae_all_iff]; intro p
  have hmap : P0.map (fun w : List ℕ × ℕ → ℝ ↦ w p) = expMeasure 1 :=
    Measure.infinitePi_map_eval (μ := fun _ : List ℕ × ℕ ↦ expMeasure 1) p
  have hae' : ∀ᵐ x ∂P0.map (fun w : List ℕ × ℕ → ℝ ↦ w p), 0 < x := by
    rw [hmap]; exact ae_pos_expMeasure 1
  exact (ae_map_iff (measurable_pi_apply p).aemeasurable measurableSet_Ioi).mp hae'

private lemma pureBirthTreeReal_nonneg {r : ℕ → ℝ} (hr : ∀ k, 0 < r k)
    {w : List ℕ × ℕ → ℝ} (hw : ∀ p : List ℕ × ℕ, 0 < w p) (z : List ℕ) :
    0 ≤ pureBirthTreeReal r w z := by
  induction z with
  | nil => simp [pureBirthTreeReal]
  | cons i u ih =>
    simp only [pureBirthTreeReal]
    exact add_nonneg ih (Finset.sum_nonneg fun k _ ↦
      mul_nonneg (inv_nonneg.mpr (hr k).le) (hw (u, k)).le)

private lemma clusterBirthTime_pureBirthScaleTree_eq_ofReal {r : ℕ → ℝ} (hr : ∀ k, 0 < r k)
    {w : List ℕ × ℕ → ℝ} (hw : ∀ p : List ℕ × ℕ, 0 < w p) (v : List ℕ) :
    clusterBirthTime (pureBirthScaleTree r w) v = ENNReal.ofReal (pureBirthTreeReal r w v) := by
  induction v with
  | nil => simp [pureBirthTreeReal]
  | cons i u ih =>
    simp only [clusterBirthTime_cons, pureBirthScaleTree, occurrenceTime_pureBirthPointMap,
      pureBirthTreeReal, ih]
    have hsum_eq :
        ((∑ j ∈ Finset.range (i + 1), Real.toNNReal ((r j)⁻¹ * w (u, j)) : ℝ≥0) : ℝ≥0∞) =
          ENNReal.ofReal (∑ j ∈ Finset.range (i + 1), (r j)⁻¹ * w (u, j)) := by
      rw [ENNReal.ofReal_sum_of_nonneg fun j _ ↦
        mul_nonneg (inv_nonneg.mpr (hr j).le) (hw (u, j)).le]
      push_cast
      refine Finset.sum_congr rfl fun j _ ↦ ?_
      simp [ENNReal.ofReal, Real.toNNReal_of_nonneg
        (mul_nonneg (inv_nonneg.mpr (hr j).le) (hw (u, j)).le)]
    rw [hsum_eq, ← ENNReal.ofReal_add (pureBirthTreeReal_nonneg hr hw u)
      (Finset.sum_nonneg fun j _ ↦ mul_nonneg (inv_nonneg.mpr (hr j).le) (hw (u, j)).le)]

private lemma measurable_pureBirthTreeReal (r : ℕ → ℝ) (v : List ℕ) :
    Measurable fun w : List ℕ × ℕ → ℝ ↦ pureBirthTreeReal r w v := by
  induction v with
  | nil => exact measurable_const
  | cons i u ih =>
    exact ih.add
      (Finset.measurable_sum _ fun j _ ↦ measurable_const.mul (measurable_pi_apply (u, j)))

/-- **Almost-sure finiteness and distinctness of all birth times**: under `cmjLaw (pureBirthLaw r)`
(`r > 0`), almost surely every Ulam–Harris node `u : List ℕ` is born in finite time and
`u ↦ clusterBirthTime ω u` is injective. -/
theorem ae_injective_clusterBirthTime_pureBirthLaw {r : ℕ → ℝ} (hr : ∀ k, 0 < r k) :
    ∀ᵐ ω ∂cmjLaw (pureBirthLaw r),
      (∀ u : List ℕ, clusterBirthTime ω u < ∞) ∧ Function.Injective (clusterBirthTime ω) := by
  have _ : IsProbabilityMeasure (expMeasure 1) := isProbabilityMeasure_expMeasure zero_lt_one
  let P0 := Measure.infinitePi fun _ : List ℕ × ℕ ↦ expMeasure 1
  have hmeas_set : MeasurableSet {ω : List ℕ → Measure ℝ≥0 |
      (∀ u : List ℕ, clusterBirthTime ω u < ∞) ∧ Function.Injective (clusterBirthTime ω)} := by
    have heq : {ω : List ℕ → Measure ℝ≥0 |
        (∀ u : List ℕ, clusterBirthTime ω u < ∞) ∧ Function.Injective (clusterBirthTime ω)} =
        (⋂ u : List ℕ, {ω | clusterBirthTime ω u < ∞}) ∩
          ⋂ (p : {p : List ℕ × List ℕ // p.1 ≠ p.2}),
            {ω | clusterBirthTime ω p.val.1 ≠ clusterBirthTime ω p.val.2} := by
      ext ω; simp only [mem_ofPred_eq, mem_inter_iff, mem_iInter, Subtype.forall, Prod.forall,
        Function.Injective]
      exact ⟨fun ⟨h1, h2⟩ ↦ ⟨h1, fun u v huv hbt ↦ huv (h2 hbt)⟩,
        fun ⟨h1, h2⟩ ↦ ⟨h1, fun {u v} hbt ↦ by_contra fun huv ↦ h2 u v huv hbt⟩⟩
    rw [heq]
    exact (MeasurableSet.iInter fun u ↦
      measurableSet_lt (measurable_clusterBirthTime u) measurable_const).inter
      (MeasurableSet.iInter fun p ↦ (measurableSet_eq_fun (measurable_clusterBirthTime p.val.1)
        (measurable_clusterBirthTime p.val.2)).compl)
  rw [← map_pureBirthScaleTree hr,
    ae_map_iff (measurable_pureBirthScaleTree r).aemeasurable hmeas_set]
  have hae_pair : ∀ᵐ w ∂P0, ∀ p : {p : List ℕ × List ℕ // p.1 ≠ p.2},
      pureBirthTreeReal r w p.val.1 ≠ pureBirthTreeReal r w p.val.2 := by
    rw [ae_all_iff]
    rintro ⟨⟨u, v⟩, huv⟩
    obtain ⟨p₀, hp₀⟩ := exists_pureBirthCoeff_ne huv
    let S : Set (List ℕ × ℕ) := {p₀}ᶜ
    let c : ℝ := ((pureBirthCoeff u p₀ : ℝ) - (pureBirthCoeff v p₀ : ℝ)) * (r p₀.2)⁻¹
    have hc : c ≠ 0 := mul_ne_zero (sub_ne_zero.mpr (by exact_mod_cast hp₀))
      (inv_ne_zero (hr p₀.2).ne')
    let g : (S → ℝ) → ℝ := fun y ↦
      -(pureBirthTreeReal r (zeroExtendCompl p₀ y) u -
        pureBirthTreeReal r (zeroExtendCompl p₀ y) v) / c
    have hg : Measurable g :=
      (((measurable_pureBirthTreeReal r u).comp (measurable_zeroExtendCompl p₀)).sub
        ((measurable_pureBirthTreeReal r v).comp (measurable_zeroExtendCompl p₀))).neg.div_const c
    have hnull := null_eq_zeroExtendCompl_exp p₀ g hg
    rw [ae_iff]
    have hsub : {w : List ℕ × ℕ → ℝ | ¬ pureBirthTreeReal r w u ≠ pureBirthTreeReal r w v} =
        {w | w p₀ = g (S.domRestrict w)} := by
      ext w; simp only [mem_ofPred_eq, not_not]
      have hdiff : pureBirthTreeReal r w u - pureBirthTreeReal r w v =
          c * w p₀ + (pureBirthTreeReal r (zeroExtendCompl p₀ (S.domRestrict w)) u -
            pureBirthTreeReal r (zeroExtendCompl p₀ (S.domRestrict w)) v) := by
        rw [zeroExtendCompl_domRestrict, pureBirthTreeReal_decomp r w p₀ u,
          pureBirthTreeReal_decomp r w p₀ v]
        dsimp only [c]; ring
      constructor
      · intro heq
        have h0 : c * w p₀ +
            (pureBirthTreeReal r (zeroExtendCompl p₀ (S.domRestrict w)) u -
              pureBirthTreeReal r (zeroExtendCompl p₀ (S.domRestrict w)) v) = 0 := by
          rw [← hdiff, heq, sub_self]
        dsimp only [g]; rw [eq_div_iff hc]; linarith [h0]
      · intro hwp
        have hmul := (eq_div_iff hc).mp hwp
        exact sub_eq_zero.mp (by rw [hdiff]; linarith)
    rwa [hsub]
  filter_upwards [ae_pos_infinitePi_expMeasure_one, hae_pair] with w hw hpair
  refine ⟨fun u ↦ ?_, fun {u v} hbt ↦ ?_⟩
  · rw [clusterBirthTime_pureBirthScaleTree_eq_ofReal hr hw u]; exact ENNReal.ofReal_lt_top
  · by_contra huv
    rw [clusterBirthTime_pureBirthScaleTree_eq_ofReal hr hw u,
      clusterBirthTime_pureBirthScaleTree_eq_ofReal hr hw v] at hbt
    exact hpair ⟨(u, v), huv⟩ ((ENNReal.ofReal_eq_ofReal_iff
      (pureBirthTreeReal_nonneg hr hw u) (pureBirthTreeReal_nonneg hr hw v)).mp hbt)

private lemma cmjExplosionTime_pureBirthScaleTree_decomp {r : ℕ → ℝ} (hr : ∀ k, 0 < r k)
    {w : List ℕ × ℕ → ℝ} (hw : ∀ p : List ℕ × ℕ, 0 < w p) :
    cmjExplosionTime (pureBirthScaleTree r w) =
      ENNReal.ofReal ((r 0)⁻¹ * w ([], 0)) +
        cmjExplosionTime (pureBirthScaleTree r (zeroAt ([], 0) w)) := by
  let w' := zeroAt ([], 0) w
  let e₀ : ℝ≥0 := Real.toNNReal ((r 0)⁻¹ * w ([], 0))
  have he₀_eq : (e₀ : ℝ≥0∞) = ENNReal.ofReal ((r 0)⁻¹ * w ([], 0)) := by
    simp [e₀, ENNReal.ofReal, Real.toNNReal_of_nonneg
      (mul_nonneg (inv_nonneg.mpr (hr 0).le) (hw ([], 0)).le)]
  have hbt_nonnil : ∀ {v : List ℕ}, v ≠ [] →
      clusterBirthTime (pureBirthScaleTree r w) v =
        (e₀ : ℝ≥0∞) + clusterBirthTime (pureBirthScaleTree r w') v := by
    intro v hv
    have hsnoc : ∃ (u : List ℕ) (i : ℕ), v = u ++ [i] := by
      cases hrev : v.reverse with
      | nil => exact absurd (List.reverse_eq_nil_iff.mp hrev) hv
      | cons i ur =>
        refine ⟨ur.reverse, i, ?_⟩
        have hr := congrArg List.reverse hrev
        simpa using hr
    obtain ⟨u, i, rfl⟩ := hsnoc
    rw [clusterBirthTime_append_singleton, clusterBirthTime_append_singleton]
    have hsub : clusterSubtree i (pureBirthScaleTree r w) =
        clusterSubtree i (pureBirthScaleTree r w') := by
      funext z; simp only [clusterSubtree_apply, pureBirthScaleTree, w']
      congr 1; funext k
      have hne : (z ++ [i], k) ≠ (([] : List ℕ), (0 : ℕ)) := by simp
      rw [zeroAt_of_ne hne]
    have hroot_i : (pureBirthScaleTree r w []).occurrenceTime i =
        (e₀ : ℝ≥0∞) + (pureBirthScaleTree r w' []).occurrenceTime i := by
      simp only [pureBirthScaleTree, occurrenceTime_pureBirthPointMap, ← ENNReal.coe_add,
        ENNReal.coe_inj]
      rw [Finset.sum_range_succ', Finset.sum_range_succ']
      have hw0 : Real.toNNReal ((r 0)⁻¹ * w' ([], 0)) = 0 := by simp [w']
      rw [hw0, add_zero, add_comm]
      congr 1
      refine Finset.sum_congr rfl fun j _ ↦ ?_
      have hne : (([] : List ℕ), j + 1) ≠ (([] : List ℕ), (0 : ℕ)) := by simp
      dsimp only [w']; rw [zeroAt_of_ne hne]
    rw [hsub, hroot_i, add_assoc]
  have hpm_lt : ∀ t < e₀, cmjPointMeasure (pureBirthScaleTree r w) (Iic t) = 1 := by
    intro t ht
    rw [cmjPointMeasure_Iic, tsum_eq_single ([] : List ℕ)]
    · simp
    · intro v hv
      have hge : (e₀ : ℝ≥0∞) ≤ clusterBirthTime (pureBirthScaleTree r w) v := by
        rw [hbt_nonnil hv]; exact le_self_add
      simp [not_le.mpr ((ENNReal.coe_lt_coe.mpr ht).trans_le hge)]
  have hpm_add : ∀ s : ℝ≥0,
      cmjPointMeasure (pureBirthScaleTree r w) (Iic (e₀ + s)) =
        cmjPointMeasure (pureBirthScaleTree r w') (Iic s) := by
    intro s
    rw [cmjPointMeasure_Iic, cmjPointMeasure_Iic]
    have hsplit : ∀ f : List ℕ → ℝ≥0∞,
        (∑' v : List ℕ, f v) = f [] + ∑' v : {v : List ℕ // v ≠ []}, f v.val := fun f ↦ by
      have h1 := (CompleteLattice.summable.tsum_add_tsum_compl (s := ({[]} : Set (List ℕ)))
        (f := f) CompleteLattice.summable).symm
      rw [h1, tsum_singleton]; rfl
    conv_lhs =>
      rw [hsplit (fun v ↦ if clusterBirthTime (pureBirthScaleTree r w) v ≤ ((e₀ + s : ℝ≥0) : ℝ≥0∞)
        then (1 : ℝ≥0∞) else 0)]
    conv_rhs =>
      rw [hsplit (fun v ↦ if clusterBirthTime (pureBirthScaleTree r w') v ≤ (s : ℝ≥0∞)
        then (1 : ℝ≥0∞) else 0)]
    simp only [clusterBirthTime_nil, zero_le, ↓reduceIte]
    congr 1
    refine tsum_congr fun v ↦ ?_
    simp only [hbt_nonnil v.property, ENNReal.coe_add, ENNReal.add_le_add_iff_left
        ENNReal.coe_ne_top]
  have hord : ∀ n : ℕ,
      cmjBirthTimeOrd (pureBirthScaleTree r w) (n + 1) =
        (e₀ : ℝ≥0∞) + cmjBirthTimeOrd (pureBirthScaleTree r w') (n + 1) := by
    intro n
    apply ENNReal.eq_of_forall_le_nnreal_iff
    intro t
    simp only [cmjBirthTimeOrd_def]
    rcases lt_or_ge t e₀ with ht | ht
    · have hlhs : ¬ (cmjPointMeasure (pureBirthScaleTree r w)).occurrenceTime (n + 1) ≤
          (t : ℝ≥0∞) := by
        let u : ℝ≥0 := (t + e₀) / 2
        have htu : t < u := by
          change (t : ℝ) < ((t : ℝ) + (e₀ : ℝ)) / 2; linarith [show (t : ℝ) < (e₀ : ℝ) from ht]
        have hue : u < e₀ := by
          change ((t : ℝ) + (e₀ : ℝ)) / 2 < (e₀ : ℝ); linarith [show (t : ℝ) < (e₀ : ℝ) from ht]
        rw [(cmjPointMeasure (pureBirthScaleTree r w)).occurrenceTime_le_iff_of_measure_Iic_ne_top
          (n + 1) t ⟨u, htu, by rw [hpm_lt u hue]; exact ENNReal.one_ne_top⟩, hpm_lt t ht]
        exact not_le.mpr (by exact_mod_cast (show 1 < n + 1 + 1 by omega))
      have hrhs : ¬ (e₀ : ℝ≥0∞) +
          (cmjPointMeasure (pureBirthScaleTree r w')).occurrenceTime (n + 1) ≤ (t : ℝ≥0∞) :=
        fun hle ↦ not_le.mpr (ENNReal.coe_lt_coe.mpr ht) (le_self_add.trans hle)
      simp [hlhs, hrhs]
    · obtain ⟨s, rfl⟩ := exists_add_of_le ht
      rw [ENNReal.coe_add, ENNReal.add_le_add_iff_left ENNReal.coe_ne_top]
      constructor
      · intro hle
        refine ENNReal.le_of_forall_pos_le_add fun ε hε _ ↦ ?_
        have hlt_rhs : ((e₀ + s : ℝ≥0) : ℝ≥0∞) < ((e₀ + (s + ε) : ℝ≥0) : ℝ≥0∞) := by
          exact_mod_cast (show (e₀ : ℝ) + s < e₀ + (s + ε) by linarith [show (0 : ℝ) < ε from hε])
        have hlt : (cmjPointMeasure (pureBirthScaleTree r w)).occurrenceTime (n + 1) <
            ((e₀ + (s + ε) : ℝ≥0) : ℝ≥0∞) :=
          (ENNReal.coe_add e₀ s ▸ hle).trans_lt hlt_rhs
        obtain ⟨u, hu_lt, hu_mass⟩ :=
          ((cmjPointMeasure (pureBirthScaleTree r w)).occurrenceTime_lt_iff (n + 1) _).mp hlt
        have hue : e₀ ≤ u := by
          by_contra hlt_e
          rw [hpm_lt u (lt_of_not_ge hlt_e)] at hu_mass
          exact not_le.mpr (by exact_mod_cast (show 1 < n + 1 + 1 by omega)) hu_mass
        obtain ⟨s', rfl⟩ := exists_add_of_le hue
        have hs'_lt : s' < s + ε := lt_of_add_lt_add_left (ENNReal.coe_lt_coe.mp hu_lt)
        rw [hpm_add s'] at hu_mass
        rw [← ENNReal.coe_add]
        exact ((cmjPointMeasure (pureBirthScaleTree r w')).occurrenceTime_le_of_le
          (n := n + 1) hu_mass).trans (ENNReal.coe_le_coe.mpr hs'_lt.le)
      · intro hle
        refine ENNReal.le_of_forall_pos_le_add fun ε hε _ ↦ ?_
        have hlt_rhs : (s : ℝ≥0∞) < ((s + ε : ℝ≥0) : ℝ≥0∞) := by
          exact_mod_cast (show (s : ℝ) < s + ε by linarith [show (0 : ℝ) < ε from hε])
        have hlt : (cmjPointMeasure (pureBirthScaleTree r w')).occurrenceTime (n + 1) <
            ((s + ε : ℝ≥0) : ℝ≥0∞) :=
          hle.trans_lt hlt_rhs
        obtain ⟨s', hs'_lt, hs'_mass⟩ :=
          ((cmjPointMeasure (pureBirthScaleTree r w')).occurrenceTime_lt_iff (n + 1) _).mp hlt
        have hmass : (((n + 1 : ℕ) : ℝ≥0∞) + 1) ≤
            cmjPointMeasure (pureBirthScaleTree r w) (Iic (e₀ + s')) := by
          rw [hpm_add s']; exact hs'_mass
        have hle_u : ((e₀ + s' : ℝ≥0) : ℝ≥0∞) ≤ ((e₀ + s : ℝ≥0) : ℝ≥0∞) + (ε : ℝ≥0∞) := by
          rw [← ENNReal.coe_add, ENNReal.coe_le_coe, add_assoc]
          exact add_le_add le_rfl (ENNReal.coe_lt_coe.mp hs'_lt).le
        exact ((cmjPointMeasure (pureBirthScaleTree r w)).occurrenceTime_le_of_le
          (n := n + 1) hmass).trans hle_u
  have hsup : ∀ u : List ℕ × ℕ → ℝ, cmjExplosionTime (pureBirthScaleTree r u) =
      ⨆ n : ℕ, cmjBirthTimeOrd (pureBirthScaleTree r u) (n + 1) := by
    intro u
    rw [cmjExplosionTime_def]
    refine le_antisymm (iSup_le fun n ↦ ?_) (iSup_le fun n ↦ le_iSup _ (n + 1))
    exact (monotone_cmjBirthTimeOrd (pureBirthScaleTree r u) (Nat.le_succ n)).trans
      (le_iSup (fun m ↦ cmjBirthTimeOrd (pureBirthScaleTree r u) (m + 1)) n)
  rw [hsup w, hsup w']; simp_rw [hord]; rw [← ENNReal.add_iSup, he₀_eq]

/-- **Atomlessness of the explosion time on `[0, ∞)`**: for every positive rate sequence
`r : ℕ → ℝ` and every finite `c : ℝ≥0`, `cmjLaw (pureBirthLaw r) {ω | cmjExplosionTime ω = c} = 0`.
-/
theorem cmjLaw_pureBirthLaw_cmjExplosionTime_eq_coe_zero {r : ℕ → ℝ} (hr : ∀ k, 0 < r k)
    (c : ℝ≥0) :
    cmjLaw (pureBirthLaw r) {ω | cmjExplosionTime ω = (c : ℝ≥0∞)} = 0 := by
  let p₀ : List ℕ × ℕ := ([], 0)
  let S : Set (List ℕ × ℕ) := {p₀}ᶜ
  let g : (S → ℝ) → ℝ := fun y ↦
    r 0 * ((c : ℝ) - (cmjExplosionTime (pureBirthScaleTree r (zeroExtendCompl p₀ y))).toReal)
  have hg : Measurable g :=
    measurable_const.mul (measurable_const.sub (ENNReal.measurable_toReal.comp
      (measurable_cmjExplosionTime.comp
        ((measurable_pureBirthScaleTree r).comp (measurable_zeroExtendCompl p₀)))))
  have hset : MeasurableSet {ω : List ℕ → Measure ℝ≥0 | cmjExplosionTime ω = (c : ℝ≥0∞)} :=
    measurableSet_eq_fun measurable_cmjExplosionTime measurable_const
  rw [← map_pureBirthScaleTree hr, Measure.map_apply (measurable_pureBirthScaleTree r) hset]
  refine measure_mono_null_ae
    (ae_pos_infinitePi_expMeasure_one.mono fun w hw hmem ↦ ?_)
    (null_eq_zeroExtendCompl_exp p₀ g hg)
  have hdecomp := cmjExplosionTime_pureBirthScaleTree_decomp hr hw
  change cmjExplosionTime (pureBirthScaleTree r w) = (c : ℝ≥0∞) at hmem
  rw [hdecomp, ← zeroExtendCompl_domRestrict] at hmem
  let τ' : ℝ≥0∞ := cmjExplosionTime (pureBirthScaleTree r (zeroExtendCompl p₀ (S.domRestrict w)))
  have hτ'_fin : τ' ≠ ∞ := ((le_add_self.trans hmem.le).trans_lt ENNReal.coe_lt_top).ne
  have hreal_eq : (r 0)⁻¹ * w p₀ + τ'.toReal = (c : ℝ) := by
    have h1 := congrArg ENNReal.toReal hmem
    rw [ENNReal.toReal_add ENNReal.ofReal_ne_top hτ'_fin,
      ENNReal.toReal_ofReal (mul_nonneg (inv_nonneg.mpr (hr 0).le) (hw p₀).le),
      ENNReal.coe_toReal] at h1
    exact h1
  change w p₀ = r 0 * ((c : ℝ) - τ'.toReal)
  have hr0 : r 0 ≠ 0 := (hr 0).ne'
  have hmul := congrArg (r 0 * ·) hreal_eq
  rw [mul_add, ← mul_assoc, mul_inv_cancel₀ hr0, one_mul] at hmul
  linarith

end PaperLib.ProbabilityTheory
