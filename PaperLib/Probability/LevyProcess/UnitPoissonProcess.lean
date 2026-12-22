module

public import PaperLib.Probability.LevyProcess.Basic

import Mathlib.Probability.Independence.InfinitePi
import Mathlib.Probability.StrongLaw
import Mathlib.Topology.Algebra.Order.Floor
import TauCeti.Probability.Distributions.Poisson.Basic

/-!
# Unit-Rate Poisson Processes, Independent Families, and Functional Strong Law

This module defines unit-rate Poisson processes on arbitrary probability spaces as càdlàg
subordinators vanishing on `(-∞, 0]` with Poisson one-dimensional marginals, constructs
independent families indexed by arbitrary types on infinite product probability spaces, and proves
almost sure integer-valuedness together with the scalar functional strong law of large numbers
(Ethier--Kurtz, 1986; Pang--Talreja--Whitt, 2007).

## Main declarations

- `ProbabilityTheory.IsUnitPoissonProcess`, `ProbabilityTheory.isUnitPoissonProcess_iff`:
  characterization of a real-valued unit-rate Poisson process on `(Ω, P)` and projection API
  (`.isSubordinator`, `.isLevyProcess`, `.isProbabilityMeasure`, `.zero_of_nonpos`, `.monotoneOn`,
  `.nonneg`, `.isCadlag`, `.hasLaw`).
- `ProbabilityTheory.isUnitPoissonProcess_unitPoissonProcess`: canonical realization via the
  Poisson random measure subordinator of `δ₁`.
- `ProbabilityTheory.IsUnitPoissonProcess.ae_natCast_range`: almost every sample path takes values
  in `ℕ` simultaneously at all `t ∈ ℝ`.
- `ProbabilityTheory.IsIndepUnitPoissonFamily`, `ProbabilityTheory.isIndepUnitPoissonFamily_iff`,
  `ProbabilityTheory.exists_indepUnitPoissonFamily`: universe-polymorphic construction of mutually
  independent unit-rate Poisson processes indexed by any `ι : Type u`.
- `ProbabilityTheory.IsUnitPoissonProcess.ae_tendsto_div_atTop`,
  `ProbabilityTheory.IsUnitPoissonProcess.ae_tendstoUniformlyOn_scaled`: almost sure asymptotic
  rate `N(u)/u → 1` and compact-uniform convergence of `u ↦ N(n u)/n` to `id`.
- `ProbabilityTheory.not_isUnitPoissonProcess_deterministic_drift`: negative sharpness witness
  showing deterministic unit-speed drift is not a unit-rate Poisson process.

## References

* Andrew Daw, Chloe Pache, Angela Zhou, *Due Process on Hold: A Queueing Framework for Improving
  Access in SNAP*, arXiv:2605.15165 (2026) (source licensed under CC BY 4.0).
-/

public section

open Filter MeasureTheory Metric Set
open scoped ENNReal NNReal Topology

namespace ProbabilityTheory

universe u

section UnitPoissonProcess

variable {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} {N : ℝ → Ω → ℝ}

/-- A real-valued stochastic process `N` on `(Ω, P)` is a *unit-rate Poisson process* if it is a
càdlàg subordinator vanishing on `(-∞, 0]` whose time-`t` marginal for every `t ≥ 0` is the
rate-`t` Poisson law pushed forward along `Nat.cast : ℕ → ℝ`. -/
def IsUnitPoissonProcess (P : Measure Ω) (N : ℝ → Ω → ℝ) : Prop :=
  IsSubordinator P N ∧ (∀ ω, ∀ ⦃t : ℝ⦄, t ≤ 0 → N t ω = 0) ∧
    ∀ ⦃t : ℝ⦄, 0 ≤ t → HasLaw (N t) ((poissonMeasure t.toNNReal).map (Nat.cast : ℕ → ℝ)) P

/-- Definitional characterization of `ProbabilityTheory.IsUnitPoissonProcess`. -/
@[simp, grind =] theorem isUnitPoissonProcess_iff : IsUnitPoissonProcess P N ↔
    IsSubordinator P N ∧ (∀ ω, ∀ ⦃t : ℝ⦄, t ≤ 0 → N t ω = 0) ∧
      ∀ ⦃t : ℝ⦄, 0 ≤ t → HasLaw (N t) ((poissonMeasure t.toNNReal).map (Nat.cast : ℕ → ℝ)) P :=
  Iff.rfl

/-- Underlying subordinator property of a unit-rate Poisson process. -/
theorem IsUnitPoissonProcess.isSubordinator (h : IsUnitPoissonProcess P N) :
    IsSubordinator P N := h.1

/-- Underlying Lévy process property of a unit-rate Poisson process. -/
theorem IsUnitPoissonProcess.isLevyProcess (h : IsUnitPoissonProcess P N) :
    IsLevyProcess P N := h.1.isLevyProcess

/-- The ambient measure of a unit-rate Poisson process is a probability measure. -/
theorem IsUnitPoissonProcess.isProbabilityMeasure (h : IsUnitPoissonProcess P N) :
    IsProbabilityMeasure P := h.1.isLevyProcess.isProbabilityMeasure

/-- A unit-rate Poisson process vanishes at all nonpositive times. -/
theorem IsUnitPoissonProcess.zero_of_nonpos (h : IsUnitPoissonProcess P N) (ω : Ω) {t : ℝ}
    (ht : t ≤ 0) : N t ω = 0 := h.2.1 ω ht

/-- Every sample path of a unit-rate Poisson process is monotone on `[0, ∞)`. -/
theorem IsUnitPoissonProcess.monotoneOn (h : IsUnitPoissonProcess P N) (ω : Ω) :
    MonotoneOn (N · ω) (Ici 0) := h.1.monotoneOn ω

/-- Every sample path of a unit-rate Poisson process is nonnegative at all times `t ≥ 0`. -/
theorem IsUnitPoissonProcess.nonneg (h : IsUnitPoissonProcess P N) (ω : Ω) {t : ℝ}
    (ht : 0 ≤ t) : 0 ≤ N t ω := h.1.nonneg ω ht

/-- Every sample path of a unit-rate Poisson process is càdlàg on `ℝ≥0`. -/
theorem IsUnitPoissonProcess.isCadlag (h : IsUnitPoissonProcess P N) (ω : Ω) :
    IsCadlag (fun t : ℝ≥0 ↦ N (t : ℝ) ω) := h.1.isLevyProcess.isCadlag ω

/-- The time-`t` marginal of a unit-rate Poisson process (`t ≥ 0`) is Poisson with rate `t`. -/
theorem IsUnitPoissonProcess.hasLaw (h : IsUnitPoissonProcess P N) {t : ℝ} (ht : 0 ≤ t) :
    HasLaw (N t) ((poissonMeasure t.toNNReal).map (Nat.cast : ℕ → ℝ)) P := h.2.2 ht

/-- The canonical `unitPoissonProcess` satisfies `IsUnitPoissonProcess` under its Poisson random
measure law. -/
theorem isUnitPoissonProcess_unitPoissonProcess :
    IsUnitPoissonProcess
      (((volume.restrict (Ioi (0 : ℝ))).prod (Measure.dirac (1 : ℝ))).poissonLaw)
      unitPoissonProcess := by
  refine ⟨?_, ?_, fun t ht ↦ hasLaw_unitPoissonProcess ht⟩
  · rw [unitPoissonProcess_def]
    exact isSubordinator_prmSubordinator isSubordinatorLevyMeasure_dirac_one
  · intro ω t ht
    rcases eq_or_lt_of_le ht with rfl | hlt
    · rw [unitPoissonProcess_def]
      exact (isSubordinator_prmSubordinator isSubordinatorLevyMeasure_dirac_one).1.zero_apply ω
    · classical
      rw [unitPoissonProcess_def, prmSubordinator_def]
      exact ite_eq_right_iff.mpr fun hc ↦ absurd hc.2.1 hlt.not_ge

/-- The range of `Nat.cast : ℕ → ℝ` is closed in `ℝ`. -/
private lemma isClosed_range_natCast : IsClosed (Set.range (Nat.cast : ℕ → ℝ)) := by
  rw [← isSeqClosed_iff_isClosed]
  intro u x hu hx
  obtain ⟨N, hN⟩ := Metric.tendsto_atTop.mp hx (1 / 2) (by norm_num)
  obtain ⟨k, hk⟩ := hu N
  refine ⟨k, tendsto_nhds_unique
    (tendsto_atTop_of_eventually_const (i₀ := N) fun n hn ↦ ?_) hx⟩
  obtain ⟨m, hm⟩ := hu n
  have hd : |(m : ℝ) - (k : ℝ)| < 1 := by
    calc |(m : ℝ) - (k : ℝ)|
        = dist (u n) (u N) := by rw [hm, hk, Real.dist_eq]
      _ ≤ dist (u n) x + dist (u N) x := dist_triangle_right _ _ _
      _ < 1 / 2 + 1 / 2 := add_lt_add (hN n hn) (hN N le_rfl)
      _ = 1 := by norm_num
  have hmk : m = k := by
    by_contra hne
    rcases lt_or_gt_of_ne hne with hlt | hgt
    · have h1 : (m + 1 : ℕ) ≤ k := Nat.succ_le_of_lt hlt
      have h2 : (m : ℝ) + 1 ≤ (k : ℝ) := by exact_mod_cast h1
      rw [abs_sub_comm, abs_of_nonneg (by linarith)] at hd
      linarith
    · have h1 : (k + 1 : ℕ) ≤ m := Nat.succ_le_of_lt hgt
      have h2 : (k : ℝ) + 1 ≤ (m : ℝ) := by exact_mod_cast h1
      rw [abs_of_nonneg (by linarith)] at hd
      linarith
  rw [← hm, hmk]

/-- Almost every sample path of a unit-rate Poisson process takes values in `ℕ` at all times
`t ∈ ℝ`. -/
theorem IsUnitPoissonProcess.ae_natCast_range (h : IsUnitPoissonProcess P N) :
    ∀ᵐ ω ∂P, ∀ t : ℝ, ∃ k : ℕ, N t ω = (k : ℝ) := by
  have hclosed : IsClosed (Set.range (Nat.cast : ℕ → ℝ)) := isClosed_range_natCast
  have hmset : MeasurableSet (Set.range (Nat.cast : ℕ → ℝ)) := hclosed.measurableSet
  have hae_rat : ∀ q : ℚ, ∀ᵐ ω ∂P, N (q : ℝ) ω ∈ Set.range (Nat.cast : ℕ → ℝ) := fun q ↦ by
    by_cases hq : 0 ≤ (q : ℝ)
    · have hl := h.hasLaw hq
      refine (ae_map_iff hl.aemeasurable hmset).mp ?_
      rw [hl.map_eq, ae_map_iff (Measurable.of_discrete (f := (Nat.cast : ℕ → ℝ))).aemeasurable
        hmset]
      exact Filter.Eventually.of_forall fun n ↦ mem_range_self n
    · exact Filter.Eventually.of_forall fun ω ↦
        ⟨0, by simp [h.zero_of_nonpos ω (le_of_not_ge hq)]⟩
  filter_upwards [ae_all_iff.mpr hae_rat] with ω hω t
  by_cases ht : 0 ≤ t
  · have hmem : N t ω ∈ Set.range (Nat.cast : ℕ → ℝ) := by
      have hseq : ∀ m : ℕ, ∃ q : ℚ, t < (q : ℝ) ∧ (q : ℝ) < t + 1 / ((m : ℝ) + 1) := fun m ↦
        exists_rat_btwn (lt_add_of_pos_right t (by positivity))
      choose u hu1 hu2 using hseq
      have htend_real : Tendsto (fun m : ℕ ↦ (u m : ℝ)) atTop (𝓝 t) := by
        refine tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds ?_
          (fun m ↦ (hu1 m).le) (fun m ↦ (hu2 m).le)
        simpa using tendsto_const_nhds.add (tendsto_one_div_add_atTop_nhds_zero_nat (𝕜 := ℝ))
      have htend_nn : Tendsto
          (fun m : ℕ ↦ (⟨(u m : ℝ), le_of_lt (ht.trans_lt (hu1 m))⟩ : ℝ≥0))
          atTop (𝓝 (⟨t, ht⟩ : ℝ≥0)) :=
        NNReal.tendsto_coe.mp htend_real
      have htend_u : Tendsto
          (fun m : ℕ ↦ (⟨(u m : ℝ), le_of_lt (ht.trans_lt (hu1 m))⟩ : ℝ≥0))
          atTop (𝓝[>] (⟨t, ht⟩ : ℝ≥0)) :=
        tendsto_nhdsWithin_iff.mpr ⟨htend_nn, Filter.Eventually.of_forall fun m ↦
          show (⟨t, ht⟩ : ℝ≥0) < ⟨(u m : ℝ), _⟩ from Nonneg.mk_lt_mk.mpr (hu1 m)⟩
      have hrc : Tendsto (fun m : ℕ ↦ N (u m : ℝ) ω) atTop (𝓝 (N t ω)) :=
        ((h.isCadlag ω).isRightContinuous ⟨t, ht⟩).tendsto.comp htend_u
      exact hclosed.mem_of_tendsto hrc (Filter.Eventually.of_forall fun m ↦ hω (u m))
    rcases hmem with ⟨k, hk⟩
    exact ⟨k, hk.symm⟩
  · exact ⟨0, by simp [h.zero_of_nonpos ω (le_of_not_ge ht)]⟩

/-- A family of processes `N : ι → ℝ → Ω → ℝ` is an *independent unit-rate Poisson family* if the
path-valued random elements `ω ↦ (t ↦ N i t ω)` are mutually independent under `P` and each
coordinate process `N i` is a unit-rate Poisson process. -/
def IsIndepUnitPoissonFamily {ι : Type*} (P : Measure Ω) (N : ι → ℝ → Ω → ℝ) : Prop :=
  iIndepFun (fun i ω (t : ℝ) ↦ N i t ω) P ∧ ∀ i, IsUnitPoissonProcess P (N i)

/-- Definitional characterization of `ProbabilityTheory.IsIndepUnitPoissonFamily`. -/
@[simp, grind =] theorem isIndepUnitPoissonFamily_iff {ι : Type*} {N : ι → ℝ → Ω → ℝ} :
    IsIndepUnitPoissonFamily P N ↔
      iIndepFun (fun i ω (t : ℝ) ↦ N i t ω) P ∧ ∀ i, IsUnitPoissonProcess P (N i) :=
  Iff.rfl

/-- Existence of an independent family of unit-rate Poisson processes indexed by an arbitrary type
`ι : Type u`, constructed on the product space `ι → Measure (ℝ × ℝ)` equipped with
`Measure.infinitePi`. -/
theorem exists_indepUnitPoissonFamily (ι : Type u) :
    ∃ (Ω : Type u) (_ : MeasurableSpace Ω) (P : Measure Ω) (N : ι → ℝ → Ω → ℝ),
      IsIndepUnitPoissonFamily P N := by
  let Q : Measure (Measure (ℝ × ℝ)) :=
    ((volume.restrict (Ioi (0 : ℝ))).prod (Measure.dirac (1 : ℝ))).poissonLaw
  have hunit : IsUnitPoissonProcess Q unitPoissonProcess :=
    isUnitPoissonProcess_unitPoissonProcess
  have hQprob : IsProbabilityMeasure Q := hunit.isProbabilityMeasure
  let P : Measure (ι → Measure (ℝ × ℝ)) := Measure.infinitePi (fun _ : ι ↦ Q)
  let N : ι → ℝ → (ι → Measure (ℝ × ℝ)) → ℝ := fun i t ω ↦ unitPoissonProcess t (ω i)
  have hm_unit : ∀ t : ℝ, Measurable (unitPoissonProcess t) := fun t ↦ by
    by_cases ht : 0 ≤ t
    · exact hunit.isLevyProcess.measurable_eval ht
    · have heq : unitPoissonProcess t = fun _ ↦ (0 : ℝ) :=
        funext fun ω ↦ hunit.zero_of_nonpos ω (le_of_not_ge ht)
      rw [heq]; exact measurable_const
  have hm_path : Measurable (fun ω : Measure (ℝ × ℝ) ↦ fun t : ℝ ↦ unitPoissonProcess t ω) :=
    measurable_pi_iff.mpr fun t ↦ hm_unit t
  refine ⟨ι → Measure (ℝ × ℝ), inferInstance, P, N, ?_, fun i ↦ ?_⟩
  · exact iIndepFun_infinitePi (P := fun _ : ι ↦ Q) (X := fun _ ω t ↦ unitPoissonProcess t ω)
      fun _ ↦ hm_path
  · have hmp : MeasurePreserving (Function.eval i) P Q :=
      measurePreserving_eval_infinitePi (fun _ : ι ↦ Q) i
    have hm_eval : Measurable (Function.eval i : (ι → Measure (ℝ × ℝ)) → Measure (ℝ × ℝ)) :=
      measurable_pi_apply i
    have hlevy_prob : IsLevyProcessInProb P (N i) := by
      rw [isLevyProcessInProb_iff]
      refine ⟨inferInstance, fun t _ ↦ (hm_unit t).comp hm_eval,
        Filter.Eventually.of_forall fun ω ↦ hunit.isLevyProcess.zero_apply (ω i), ?_, ?_, ?_⟩
      · rw [hasIndepIncrements_iff_nat]
        intro t ht
        have hi := (hasIndepIncrements_iff_nat.mp hunit.isLevyProcess.hasIndepIncrements) t ht
        rw [iIndepFun_iff_measure_inter_preimage_eq_mul] at hi ⊢
        intro S sets hsets
        have hsets' : ∀ k ∈ S, MeasurableSet ((fun ω : Measure (ℝ × ℝ) ↦
            unitPoissonProcess (t (k + 1) : ℝ) ω - unitPoissonProcess (t k : ℝ) ω) ⁻¹' sets k) :=
          fun k hk ↦ ((hm_unit (t (k + 1) : ℝ)).sub (hm_unit (t k : ℝ))) (hsets k hk)
        have hpre : (⋂ k ∈ S, (fun ω : ι → Measure (ℝ × ℝ) ↦
            N i (t (k + 1) : ℝ) ω - N i (t k : ℝ) ω) ⁻¹' sets k) =
            Function.eval i ⁻¹' (⋂ k ∈ S, (fun ω : Measure (ℝ × ℝ) ↦
              unitPoissonProcess (t (k + 1) : ℝ) ω - unitPoissonProcess (t k : ℝ) ω) ⁻¹'
                sets k) := by
          ext ω; simp [N]
        rw [hpre, hmp.measure_preimage (S.measurableSet_biInter hsets').nullMeasurableSet,
          hi S hsets]
        refine Finset.prod_congr rfl fun k hk ↦ ?_
        exact (hmp.measure_preimage (hsets' k hk).nullMeasurableSet).symm
      · intro s t hs hst
        have hm_sub : Measurable
            (fun ω : Measure (ℝ × ℝ) ↦ unitPoissonProcess t ω - unitPoissonProcess s ω) :=
          (hm_unit t).sub (hm_unit s)
        have hf1 : (fun ω : ι → Measure (ℝ × ℝ) ↦ N i t ω - N i s ω) =
            (fun ω : Measure (ℝ × ℝ) ↦ unitPoissonProcess t ω - unitPoissonProcess s ω) ∘
              Function.eval i := rfl
        have hf2 : N i (t - s) = unitPoissonProcess (t - s) ∘ Function.eval i := rfl
        rw [hf1, hf2, ← Measure.map_map hm_sub hm_eval,
          ← Measure.map_map (hm_unit (t - s)) hm_eval, hmp.map_eq]
        exact hunit.isLevyProcess.map_sub_eq hs hst
      · intro t ht ε hε
        have heq : (fun s : ℝ ↦ P {ω | ε < ‖N i s ω - N i t ω‖}) =
            fun s : ℝ ↦ Q {ω | ε < ‖unitPoissonProcess s ω - unitPoissonProcess t ω‖} := by
          funext s
          have hms : MeasurableSet {ω : Measure (ℝ × ℝ) |
              ε < ‖unitPoissonProcess s ω - unitPoissonProcess t ω‖} :=
            measurableSet_lt measurable_const (((hm_unit s).sub (hm_unit t)).norm)
          exact hmp.measure_preimage hms.nullMeasurableSet
        rw [heq]
        exact hunit.isLevyProcess.tendsto_measure_norm_sub_gt ht hε
    refine ⟨⟨⟨hlevy_prob, fun ω ↦ hunit.isCadlag (ω i),
        fun ω ↦ hunit.isLevyProcess.zero_apply (ω i)⟩, fun ω ↦ hunit.monotoneOn (ω i)⟩,
      fun ω t ht ↦ hunit.zero_of_nonpos (ω i) ht, fun t ht ↦ ?_⟩
    exact ⟨((hm_unit t).comp hm_eval).aemeasurable, by
      have hf : N i t = unitPoissonProcess t ∘ Function.eval i := rfl
      rw [hf, ← Measure.map_map (hm_unit t) hm_eval, hmp.map_eq,
        (hunit.hasLaw ht).map_eq]⟩

/-- Scalar functional strong law of large numbers for a unit-rate Poisson process:
`N(u)/u → 1` as `u → +∞` almost surely. -/
theorem IsUnitPoissonProcess.ae_tendsto_div_atTop (h : IsUnitPoissonProcess P N) :
    ∀ᵐ ω ∂P, Tendsto (fun u : ℝ ↦ N u ω / u) atTop (𝓝 1) := by
  have : IsProbabilityMeasure P := h.isProbabilityMeasure
  let X : ℕ → Ω → ℝ := fun k ω ↦ N ((k + 1 : ℕ) : ℝ) ω - N (k : ℝ) ω
  have hX0 : X 0 = N 1 := funext fun ω ↦ by simp [X, h.isLevyProcess.zero_apply ω]
  have hint : Integrable (X 0) P := by
    rw [hX0]
    have hlp : MemLp id (1 : ℝ≥0) ((poissonMeasure (1 : ℝ).toNNReal).map (Nat.cast : ℕ → ℝ)) :=
      TauCeti.Probability.memLp_id_map_cast_poissonMeasure (1 : ℝ).toNNReal 1
    have hint_law : Integrable id ((poissonMeasure (1 : ℝ).toNNReal).map (Nat.cast : ℕ → ℝ)) :=
      memLp_one_iff_integrable.mp hlp
    rw [← (h.hasLaw zero_le_one).map_eq] at hint_law
    exact (integrable_map_measure hint_law.aestronglyMeasurable
      (h.hasLaw zero_le_one).aemeasurable).mp hint_law
  have hmean : ∫ ω, X 0 ω ∂P = 1 := by
    rw [hX0]
    simpa using TauCeti.Probability.integral_of_hasLaw_map_cast_poissonMeasure
      (h.hasLaw zero_le_one)
  have hindep : Pairwise (Function.onFun (· ⟂ᵢ[P] ·) X) := by
    have hmono : Monotone (fun k : ℕ ↦ (k : ℝ≥0)) := fun _ _ hab ↦ Nat.cast_le.mpr hab
    have hi := (hasIndepIncrements_iff_nat.mp h.isLevyProcess.hasIndepIncrements)
      (fun k : ℕ ↦ (k : ℝ≥0)) hmono
    exact fun i j hij ↦ hi.indepFun hij
  have hident : ∀ k : ℕ, IdentDistrib (X k) (X 0) P P := fun k ↦ by
    rw [hX0]
    have hsub := h.isLevyProcess.identDistrib_sub (Nat.cast_nonneg k)
      (show (k : ℝ) ≤ ((k + 1 : ℕ) : ℝ) by exact_mod_cast Nat.le_succ k)
    simpa [X, Nat.cast_add, Nat.cast_one] using hsub
  have hslln := strong_law_ae_real X hint hindep hident
  rw [hmean] at hslln
  filter_upwards [hslln] with ω hω
  have hsum : ∀ m : ℕ, (∑ k ∈ Finset.range m, X k ω) = N (m : ℝ) ω := fun m ↦ by
    simpa [X, h.isLevyProcess.zero_apply ω] using
      Finset.sum_range_sub (fun k : ℕ ↦ N (k : ℝ) ω) m
  have hnat : Tendsto (fun m : ℕ ↦ N (m : ℝ) ω / (m : ℝ)) atTop (𝓝 1) := by
    simpa only [hsum] using hω
  have hfl_top : Tendsto (fun u : ℝ ↦ ⌊u⌋₊) atTop atTop :=
    tendsto_atTop_atTop.mpr fun m ↦ ⟨(m : ℝ), fun _ hu ↦ Nat.le_floor hu⟩
  have hlow : Tendsto (fun u : ℝ ↦ N ((⌊u⌋₊ : ℕ) : ℝ) ω / ((⌊u⌋₊ : ℕ) : ℝ) *
      (((⌊u⌋₊ : ℕ) : ℝ) / u)) atTop (𝓝 1) := by
    have h1 := hnat.comp hfl_top
    have h2 : Tendsto (fun u : ℝ ↦ ((⌊u⌋₊ : ℕ) : ℝ) / u) atTop (𝓝 1) := by
      refine tendsto_of_tendsto_of_tendsto_of_le_of_le' (g := fun u : ℝ ↦ 1 - 1 / u)
        (h := fun _ ↦ (1 : ℝ)) ?_ tendsto_const_nhds ?_ ?_
      · simpa [one_div] using (tendsto_const_nhds (x := (1 : ℝ))).sub
          ((tendsto_const_nhds (x := (1 : ℝ))).div_atTop tendsto_id)
      · filter_upwards [eventually_gt_atTop (0 : ℝ)] with u hu
        have hlt : u - 1 < (⌊u⌋₊ : ℝ) := by linarith [Nat.lt_floor_add_one u]
        have hle : (u - 1) / u ≤ (⌊u⌋₊ : ℝ) / u := div_le_div_of_nonneg_right hlt.le hu.le
        simpa [sub_div, div_self hu.ne'] using hle
      · filter_upwards [eventually_gt_atTop (0 : ℝ)] with u hu
        exact (div_le_one hu).mpr (Nat.floor_le hu.le)
    simpa using h1.mul h2
  have hhigh : Tendsto (fun u : ℝ ↦ N (((⌊u⌋₊ + 1 : ℕ) : ℝ)) ω / (((⌊u⌋₊ + 1 : ℕ) : ℝ)) *
      ((((⌊u⌋₊ + 1 : ℕ) : ℝ)) / u)) atTop (𝓝 1) := by
    have h1 := (hnat.comp (tendsto_add_atTop_nat 1)).comp hfl_top
    have h2 : Tendsto (fun u : ℝ ↦ (((⌊u⌋₊ + 1 : ℕ) : ℝ)) / u) atTop (𝓝 1) := by
      refine tendsto_of_tendsto_of_tendsto_of_le_of_le' (g := fun _ ↦ (1 : ℝ))
        (h := fun u : ℝ ↦ 1 + 1 / u) tendsto_const_nhds ?_ ?_ ?_
      · simpa [one_div] using (tendsto_const_nhds (x := (1 : ℝ))).add
          ((tendsto_const_nhds (x := (1 : ℝ))).div_atTop tendsto_id)
      · filter_upwards [eventually_gt_atTop (0 : ℝ)] with u hu
        exact (one_le_div hu).mpr (by push_cast; exact (Nat.lt_floor_add_one u).le)
      · filter_upwards [eventually_gt_atTop (0 : ℝ)] with u hu
        have hle : (⌊u⌋₊ : ℝ) + 1 ≤ u + 1 := by linarith [Nat.floor_le hu.le]
        have hdiv : ((⌊u⌋₊ : ℝ) + 1) / u ≤ (u + 1) / u := div_le_div_of_nonneg_right hle hu.le
        simpa [Nat.cast_add, Nat.cast_one, add_div, div_self hu.ne'] using hdiv
    simpa using h1.mul h2
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le' hlow hhigh ?_ ?_
  · filter_upwards [eventually_ge_atTop (1 : ℝ)] with u hu
    have hu_pos : 0 < u := lt_of_lt_of_le zero_lt_one hu
    have hfl_pos : (0 : ℝ) < (⌊u⌋₊ : ℝ) := by exact_mod_cast Nat.floor_pos.mpr hu
    have hmono : N ((⌊u⌋₊ : ℕ) : ℝ) ω ≤ N u ω :=
      h.monotoneOn ω (Nat.cast_nonneg _) hu_pos.le (Nat.floor_le hu_pos.le)
    calc N ((⌊u⌋₊ : ℕ) : ℝ) ω / ((⌊u⌋₊ : ℕ) : ℝ) * (((⌊u⌋₊ : ℕ) : ℝ) / u)
        = N ((⌊u⌋₊ : ℕ) : ℝ) ω / u := by field_simp [hfl_pos.ne', hu_pos.ne']
      _ ≤ N u ω / u := div_le_div_of_nonneg_right hmono hu_pos.le
  · filter_upwards [eventually_ge_atTop (1 : ℝ)] with u hu
    have hu_pos : 0 < u := lt_of_lt_of_le zero_lt_one hu
    have hfl1_pos : (0 : ℝ) < ((⌊u⌋₊ + 1 : ℕ) : ℝ) := by positivity
    have hmono : N u ω ≤ N (((⌊u⌋₊ + 1 : ℕ) : ℝ)) ω :=
      h.monotoneOn ω hu_pos.le hfl1_pos.le (by push_cast; exact (Nat.lt_floor_add_one u).le)
    calc N u ω / u ≤ N (((⌊u⌋₊ + 1 : ℕ) : ℝ)) ω / u :=
          div_le_div_of_nonneg_right hmono hu_pos.le
      _ = N (((⌊u⌋₊ + 1 : ℕ) : ℝ)) ω / (((⌊u⌋₊ + 1 : ℕ) : ℝ)) *
          ((((⌊u⌋₊ + 1 : ℕ) : ℝ)) / u) := by field_simp [hfl1_pos.ne', hu_pos.ne']

/-- Deterministic uniform functional strong law on compact intervals `[0, U]` for any monotone
nonnegative path `f : ℝ → ℝ` satisfying `f(0) = 0` and `f(u)/u → 1` as `u → +∞`. -/
private lemma tendstoUniformlyOn_scaled_of_monotoneOn {f : ℝ → ℝ}
    (hf0 : f 0 = 0) (hf_mono : MonotoneOn f (Ici 0))
    (hf_tend : Tendsto (fun u : ℝ ↦ f u / u) atTop (𝓝 1)) {U : ℝ} (hU : 0 ≤ U) :
    TendstoUniformlyOn (fun (n : ℕ) (u : ℝ) ↦ f ((n : ℝ) * u) / (n : ℝ)) id atTop (Icc 0 U) := by
  rw [Metric.tendstoUniformlyOn_iff]
  intro ε hε
  obtain ⟨R, hR⟩ := Metric.tendsto_atTop.mp hf_tend (ε / (2 * (U + 1))) (by positivity)
  set R₀ : ℝ := max R 1
  have hR₀_pos : 0 < R₀ := lt_of_lt_of_le zero_lt_one (le_max_right R 1)
  have hbound_R₀ : ∀ u ≥ R₀, |f u - u| ≤ (ε / (2 * (U + 1))) * u := fun u hu ↦ by
    have hu_pos : 0 < u := lt_of_lt_of_le hR₀_pos hu
    have hd : |f u / u - 1| < ε / (2 * (U + 1)) := by
      simpa [Real.dist_eq] using hR u ((le_max_left R 1).trans hu)
    have hmul : |f u / u - 1| * u = |f u - u| := by
      calc |f u / u - 1| * u = |f u / u - 1| * |u| := by rw [abs_of_pos hu_pos]
        _ = |(f u / u - 1) * u| := (abs_mul _ _).symm
        _ = |f u - u| := by rw [sub_mul, div_mul_cancel₀ _ hu_pos.ne', one_mul]
    rw [← hmul]
    exact mul_le_mul_of_nonneg_right hd.le hu_pos.le
  set M : ℝ := max (f R₀) R₀
  obtain ⟨N0, hN0⟩ := exists_nat_gt (M / ε)
  refine eventually_atTop.mpr ⟨max N0 1, fun n hn u hu ↦ ?_⟩
  have hn_pos : (0 : ℝ) < (n : ℝ) := by
    exact_mod_cast lt_of_lt_of_le Nat.zero_lt_one (le_of_max_le_right hn)
  have hn_gt : M / ε < (n : ℝ) := lt_of_lt_of_le hN0 (by exact_mod_cast le_of_max_le_left hn)
  have hrew : f ((n : ℝ) * u) / (n : ℝ) - u = (f ((n : ℝ) * u) - (n : ℝ) * u) / (n : ℝ) := by
    field_simp [hn_pos.ne']
  rw [Real.dist_eq, abs_sub_comm, id_eq, hrew, abs_div, abs_of_pos hn_pos, div_lt_iff₀ hn_pos]
  by_cases hnu : R₀ ≤ (n : ℝ) * u
  · calc |f ((n : ℝ) * u) - (n : ℝ) * u|
        ≤ (ε / (2 * (U + 1))) * ((n : ℝ) * u) := hbound_R₀ _ hnu
      _ ≤ (ε / (2 * (U + 1))) * ((n : ℝ) * U) := by gcongr; exact hu.2
      _ < ε * (n : ℝ) := by
          have hfrac : U / (2 * (U + 1)) < 1 := by rw [div_lt_one (by positivity)]; linarith
          calc (ε / (2 * (U + 1))) * ((n : ℝ) * U)
              = (U / (2 * (U + 1))) * (ε * (n : ℝ)) := by ring
            _ < 1 * (ε * (n : ℝ)) := mul_lt_mul_of_pos_right hfrac (mul_pos hε hn_pos)
            _ = ε * (n : ℝ) := one_mul _
  · push Not at hnu
    have hnu_nn : 0 ≤ (n : ℝ) * u := mul_nonneg hn_pos.le hu.1
    have hf_le : f ((n : ℝ) * u) ≤ M :=
      (hf_mono hnu_nn hR₀_pos.le hnu.le).trans (le_max_left _ _)
    have hnu_le : (n : ℝ) * u ≤ M := hnu.le.trans (le_max_right _ _)
    have hf_ge : 0 ≤ f ((n : ℝ) * u) := hf0 ▸ hf_mono le_rfl hnu_nn hnu_nn
    have habs : |f ((n : ℝ) * u) - (n : ℝ) * u| ≤ M :=
      abs_sub_le_iff.mpr ⟨by linarith, by linarith⟩
    have hMn : M < ε * (n : ℝ) := by linarith [(div_lt_iff₀ hε).mp hn_gt]
    exact habs.trans_lt hMn

/-- Almost sure compact-uniform functional strong law for a unit-rate Poisson process:
for almost every `ω` and every horizon `U ≥ 0`, `u ↦ N(n u, ω) / n` converges uniformly on
`[0, U]` to the identity function as `n → ∞`. -/
theorem IsUnitPoissonProcess.ae_tendstoUniformlyOn_scaled (h : IsUnitPoissonProcess P N) :
    ∀ᵐ ω ∂P, ∀ U : ℝ, 0 ≤ U →
      TendstoUniformlyOn (fun (n : ℕ) (u : ℝ) ↦ N ((n : ℝ) * u) ω / (n : ℝ))
        id atTop (Icc 0 U) := by
  filter_upwards [h.ae_tendsto_div_atTop] with ω hω U hU
  exact tendstoUniformlyOn_scaled_of_monotoneOn (h.isLevyProcess.zero_apply ω)
    (h.monotoneOn ω) hω hU

/-- Negative sharpness witness: a deterministic unit-speed drift `N(t, ω) = max t 0` is a
càdlàg subordinator vanishing on `(-∞, 0]`, yet fails `IsUnitPoissonProcess` because its time-`1`
marginal is a point mass at `1` rather than the rate-`1` Poisson law. -/
theorem not_isUnitPoissonProcess_deterministic_drift :
    ¬ IsUnitPoissonProcess (Measure.dirac (0 : ℝ)) (fun t _ ↦ max t 0) := by
  intro h
  have hlaw := h.hasLaw zero_le_one
  have hm := congrArg (fun μ : Measure ℝ ↦ μ {(0 : ℝ)}) hlaw.map_eq
  rw [Measure.map_apply (by fun_prop) (measurableSet_singleton 0),
    Measure.map_apply (Measurable.of_discrete (f := (Nat.cast : ℕ → ℝ)))
      (measurableSet_singleton 0)] at hm
  have hpreL : (fun _ : ℝ ↦ max (1 : ℝ) 0) ⁻¹' {(0 : ℝ)} = ∅ := by ext x; simp
  have hpreR : (Nat.cast : ℕ → ℝ) ⁻¹' {(0 : ℝ)} = {(0 : ℕ)} := by ext n; simp
  rw [hpreL, hpreR, measure_empty] at hm
  have hne : poissonMeasure (1 : ℝ).toNNReal {(0 : ℕ)} ≠ 0 :=
    (TauCeti.Probability.poissonMeasure_singleton_ne_zero_iff _ 0).mpr (Or.inr rfl)
  exact hne hm.symm

end UnitPoissonProcess

end ProbabilityTheory
