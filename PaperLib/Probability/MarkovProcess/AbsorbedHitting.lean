module

public import PaperLib.Probability.MarkovProcess.ForwardKolmogorov
public import Mathlib.Dynamics.HittingTime
public import Mathlib.Probability.ConditionalProbability

import Mathlib.Analysis.Calculus.Deriv.Slope
import Mathlib.Analysis.SpecialFunctions.ImproperIntegrals
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
import TauCeti.Analysis.Matrix.Normed

/-!
# Absorbed Hitting Laws, Mean Hitting Times, Survival Derivatives, and Hazard Rates

Deterministic sample-path coupling between the canonical Poisson-uniformized inhomogeneous jump
chain `ProbabilityTheory.inhomogeneousJumpChain` and its `A`-absorbed counterpart driven by
`Matrix.absorbedGenerator A Q`, measurability and atomlessness of the first hitting time
`Function.hittingAfter (fun s : ℝ≥0 ↦ inhomogeneousJumpChain Q Λ i₀ s ω) A 0`, exact pre-absorption
survival and conditional state distributions, Tonelli / layer-cake expected hitting times,
right-hand and two-sided survival derivatives, right-hand conditional hazard rates, and two-state
exponential absorption and non-Metzler sharpness witnesses.

## Main declarations

* `ProbabilityTheory.forall_notMem_iff_absorbed_notMem`,
  `ProbabilityTheory.eq_and_forall_notMem_iff_absorbed_eq`,
  `ProbabilityTheory.ofReal_lt_hittingAfter_iff_absorbed_notMem`,
  `ProbabilityTheory.measurable_hittingAfter_inhomogeneousJumpChain`,
  `ProbabilityTheory.jumpChainMeasure_hittingAfter_eq_ofReal`.
* `ProbabilityTheory.absorbedSurvival_pos`,
  `ProbabilityTheory.jumpChainMeasure_real_lt_hittingAfter`,
  `ProbabilityTheory.jumpChainMeasure_real_le_hittingAfter`,
  `ProbabilityTheory.jumpChainMeasure_real_forall_notMem`,
  `ProbabilityTheory.cond_real_inhomogeneousJumpChain_eq_of_notMem`,
  `ProbabilityTheory.cond_toReal_inhomogeneousJumpChain_eq_of_notMem`,
  `ProbabilityTheory.lintegral_hittingAfter_eq_setLIntegral`,
  `ProbabilityTheory.lintegral_hittingAfter_lt_top_of_integrableOn`,
  `ProbabilityTheory.toReal_lintegral_hittingAfter_eq_setIntegral`.
* `ProbabilityTheory.hasDerivWithinAt_markovEvolution_absorbedGenerator`,
  `ProbabilityTheory.hasDerivAt_markovEvolution_absorbedGenerator`,
  `ProbabilityTheory.hasDerivWithinAt_jumpChainMeasure_real_le_hittingAfter`,
  `ProbabilityTheory.hasDerivAt_jumpChainMeasure_real_le_hittingAfter`,
  `ProbabilityTheory.tendsto_cond_hazard_hittingAfter`,
  `ProbabilityTheory.tendsto_cond_toReal_hazard_hittingAfter`.
* `ProbabilityTheory.boolAbsorbingGenerator`,
  `ProbabilityTheory.isLocallyIntegrableGenerator_boolAbsorbingGenerator`,
  `ProbabilityTheory.survival_boolAbsorbingGenerator`,
  `ProbabilityTheory.mean_hittingTime_boolAbsorbingGenerator`,
  `ProbabilityTheory.tendsto_hazard_boolAbsorbingGenerator`,
  `ProbabilityTheory.not_isMarkovGenerator_absorbedGenerator_badBool`.

## References

* Bernd Heidergott, Frank den Hollander, Ines Lindner, Azadeh Parvaneh, *Optimal Structure of
  Signal Networks for Efficient Information Aggregation*, arXiv:2505.21350 (2025) (source
  licensed under CC BY 4.0).
-/

public section

open Filter MeasureTheory Set
open scoped ENNReal Matrix NNReal Topology

namespace ProbabilityTheory

/-! ### 1. First hitting time and pointwise coupling with absorbed jump chain -/

section PathCoupling
variable {S : Type*} [Fintype S] [DecidableEq S]

private lemma jumpChainStep_absorbed_eq_of_forall_notMem (A : Set S) [DecidablePred (· ∈ A)]
    (Q : ℝ → Matrix S S ℝ) (Λ : ℝ) {i₀ : S} (hi₀ : i₀ ∉ A) (ω : JumpChainSample) :
    ∀ m : ℕ,
      ((∀ r ≤ m, jumpChainStep Q Λ i₀ r ω ∉ A) →
        jumpChainStep (Matrix.absorbedGenerator A Q) Λ i₀ m ω = jumpChainStep Q Λ i₀ m ω) ∧
      ((∃ r ≤ m, jumpChainStep Q Λ i₀ r ω ∈ A) →
        jumpChainStep (Matrix.absorbedGenerator A Q) Λ i₀ m ω ∈ A)
  | 0 => ⟨fun _ ↦ rfl, fun ⟨r, hr, hmem⟩ ↦ by
      have hr0 : r = 0 := Nat.eq_zero_of_le_zero hr
      subst hr0; exact absurd hmem (by simpa using hi₀)⟩
  | m + 1 => by
    let _ : Nonempty S := ⟨i₀⟩
    obtain ⟨ih_eq, ih_mem⟩ := jumpChainStep_absorbed_eq_of_forall_notMem A Q Λ hi₀ ω m
    have hstay (hprev_mem : jumpChainStep (Matrix.absorbedGenerator A Q) Λ i₀ m ω ∈ A) :
        jumpChainStep (Matrix.absorbedGenerator A Q) Λ i₀ (m + 1) ω =
          jumpChainStep (Matrix.absorbedGenerator A Q) Λ i₀ m ω := by
      have h1 : Matrix.uniformizedChain
          (Matrix.absorbedGenerator A Q (TauCeti.Probability.arrival jumpGap (m + 1) ω : ℝ)) Λ
          (jumpChainStep (Matrix.absorbedGenerator A Q) Λ i₀ m ω)
          (jumpChainStep (Matrix.absorbedGenerator A Q) Λ i₀ m ω) = 1 := by
        rw [Matrix.uniformizedChain_diag, Matrix.absorbedGenerator_apply_of_mem _ _ hprev_mem,
          mul_zero, add_zero]
      have h0 : ∀ j, j ≠ jumpChainStep (Matrix.absorbedGenerator A Q) Λ i₀ m ω →
          Matrix.uniformizedChain
            (Matrix.absorbedGenerator A Q (TauCeti.Probability.arrival jumpGap (m + 1) ω : ℝ)) Λ
            (jumpChainStep (Matrix.absorbedGenerator A Q) Λ i₀ m ω) j = 0 := fun j hne ↦ by
        rw [Matrix.uniformizedChain_of_ne _ _ hne.symm,
          Matrix.absorbedGenerator_apply_of_mem _ _ hprev_mem, mul_zero]
      rw [jumpChainStep_succ, selectFromRow_of_dirac h1 h0]
    have hstep_eq (hprev_eq : jumpChainStep (Matrix.absorbedGenerator A Q) Λ i₀ m ω =
          jumpChainStep Q Λ i₀ m ω) (hprev_not : jumpChainStep Q Λ i₀ m ω ∉ A) :
        jumpChainStep (Matrix.absorbedGenerator A Q) Λ i₀ (m + 1) ω =
          jumpChainStep Q Λ i₀ (m + 1) ω := by
      have hrow : Matrix.uniformizedChain
          (Matrix.absorbedGenerator A Q (TauCeti.Probability.arrival jumpGap (m + 1) ω : ℝ)) Λ
          (jumpChainStep (Matrix.absorbedGenerator A Q) Λ i₀ m ω) =
          Matrix.uniformizedChain
            (Q (TauCeti.Probability.arrival jumpGap (m + 1) ω : ℝ)) Λ
            (jumpChainStep Q Λ i₀ m ω) := by
        ext j; rw [hprev_eq, Matrix.uniformizedChain_apply, Matrix.uniformizedChain_apply,
          Matrix.absorbedGenerator_apply_of_notMem _ _ hprev_not]
      rw [jumpChainStep_succ, jumpChainStep_succ, hrow]
    constructor
    · intro hnot
      exact hstep_eq (ih_eq fun r hr ↦ hnot r (Nat.le_succ_of_le hr)) (hnot m (Nat.le_succ m))
    · rintro ⟨r, hr, hmem⟩
      rcases Nat.eq_or_lt_of_le hr with rfl | hr_lt
      · by_cases hm_hit : ∃ r' ≤ m, jumpChainStep Q Λ i₀ r' ω ∈ A
        · have hprev_mem := ih_mem hm_hit; rwa [hstay hprev_mem]
        · push Not at hm_hit
          rwa [hstep_eq (ih_eq hm_hit) (hm_hit m le_rfl)]
      · have hprev_mem := ih_mem ⟨r, Nat.le_of_lt_succ hr_lt, hmem⟩; rwa [hstay hprev_mem]

private lemma jumpChainStep_notMem_iff_absorbed (A : Set S) [DecidablePred (· ∈ A)]
    (Q : ℝ → Matrix S S ℝ) (Λ : ℝ) {i₀ : S} (hi₀ : i₀ ∉ A) (ω : JumpChainSample) (m : ℕ) :
    (∀ r ≤ m, jumpChainStep Q Λ i₀ r ω ∉ A) ↔
      jumpChainStep (Matrix.absorbedGenerator A Q) Λ i₀ m ω ∉ A := by
  obtain ⟨h1, h2⟩ := jumpChainStep_absorbed_eq_of_forall_notMem A Q Λ hi₀ ω m
  refine ⟨fun hnot ↦ ?_, fun habs r hr hmem ↦ habs (h2 ⟨r, hr, hmem⟩)⟩
  rw [h1 hnot]; exact hnot m le_rfl

/-- **Pointwise sample-path survival coupling**: for every `ω : JumpChainSample` and `t ≥ 0`,
`inhomogeneousJumpChain Q Λ i₀` avoids `A` on `[0, t]` iff the absorbed chain at time `t` lies
outside `A`. -/
theorem forall_notMem_iff_absorbed_notMem (A : Set S) [DecidablePred (· ∈ A)]
    (Q : ℝ → Matrix S S ℝ) (Λ : ℝ) {i₀ : S} (hi₀ : i₀ ∉ A) {t : ℝ} (ht : 0 ≤ t)
    (ω : JumpChainSample) :
    (∀ u ∈ Icc 0 t, inhomogeneousJumpChain Q Λ i₀ u ω ∉ A) ↔
      inhomogeneousJumpChain (Matrix.absorbedGenerator A Q) Λ i₀ t ω ∉ A := by
  by_cases hω : Tendsto (fun n ↦ TauCeti.Probability.arrival jumpGap n ω) atTop atTop
  · set m := TauCeti.Probability.renewalCountNat jumpGap (Real.toNNReal t) ω
    rw [inhomogeneousJumpChain_def, ← jumpChainStep_notMem_iff_absorbed A Q Λ hi₀ ω m]
    constructor
    · intro hall r hr
      have harr_le := (TauCeti.Probability.monotone_arrival jumpGap ω hr).trans
        (TauCeti.Probability.arrival_renewalCountNat_le hω (Real.toNNReal t))
      have hstep := hall (TauCeti.Probability.arrival jumpGap r ω : ℝ)
        ⟨(TauCeti.Probability.arrival jumpGap r ω).coe_nonneg, by
          simpa [Real.coe_toNNReal t ht] using NNReal.coe_le_coe.mpr harr_le⟩
      have hcnt : TauCeti.Probability.renewalCountNat jumpGap
          (TauCeti.Probability.arrival jumpGap r ω) ω = r :=
        (TauCeti.Probability.renewalCountNat_eq_iff hω).mpr
          ⟨le_rfl, (strictMono_arrival_jumpGap ω) (Nat.lt_succ_self r)⟩
      rwa [inhomogeneousJumpChain_def, Real.toNNReal_coe, hcnt] at hstep
    · intro hall u ⟨_, hut⟩
      exact hall _ (TauCeti.Probability.monotone_renewalCountNat jumpGap ω (Real.toNNReal_mono hut))
  · constructor
    · intro _; simpa [inhomogeneousJumpChain_def, hω] using hi₀
    · intro _ u _; simpa [inhomogeneousJumpChain_def, hω] using hi₀

/-- **Pointwise statewise coupling**: for `j ∉ A`, `t ≥ 0`, and every `ω : JumpChainSample`,
visiting `j` at time `t` while avoiding `A` on `[0, t]` coincides with `X_abs t ω = j`. -/
theorem eq_and_forall_notMem_iff_absorbed_eq (A : Set S) [DecidablePred (· ∈ A)]
    (Q : ℝ → Matrix S S ℝ) (Λ : ℝ) {i₀ j : S} (hi₀ : i₀ ∉ A) (hj : j ∉ A) {t : ℝ} (ht : 0 ≤ t)
    (ω : JumpChainSample) :
    (inhomogeneousJumpChain Q Λ i₀ t ω = j ∧
        ∀ u ∈ Icc 0 t, inhomogeneousJumpChain Q Λ i₀ u ω ∉ A) ↔
      inhomogeneousJumpChain (Matrix.absorbedGenerator A Q) Λ i₀ t ω = j := by
  by_cases hω : Tendsto (fun n ↦ TauCeti.Probability.arrival jumpGap n ω) atTop atTop
  · set m := TauCeti.Probability.renewalCountNat jumpGap (Real.toNNReal t) ω
    obtain ⟨h_eq, _⟩ := jumpChainStep_absorbed_eq_of_forall_notMem A Q Λ hi₀ ω m
    constructor
    · rintro ⟨hXt, hall⟩
      have hm_not : ∀ r ≤ m, jumpChainStep Q Λ i₀ r ω ∉ A := by
        rw [jumpChainStep_notMem_iff_absorbed A Q Λ hi₀ ω m]
        exact (forall_notMem_iff_absorbed_notMem A Q Λ hi₀ ht ω).mp hall
      simpa [inhomogeneousJumpChain_def, m, h_eq hm_not] using hXt
    · intro hXabs
      have habs_not : inhomogeneousJumpChain (Matrix.absorbedGenerator A Q) Λ i₀ t ω ∉ A := by
        simpa [hXabs] using hj
      have hall := (forall_notMem_iff_absorbed_notMem A Q Λ hi₀ ht ω).mpr habs_not
      have hm_not : ∀ r ≤ m, jumpChainStep Q Λ i₀ r ω ∉ A := by
        rw [jumpChainStep_notMem_iff_absorbed A Q Λ hi₀ ω m]; exact habs_not
      refine ⟨?_, hall⟩; simpa [inhomogeneousJumpChain_def, m, h_eq hm_not] using hXabs
  · have h1 : inhomogeneousJumpChain Q Λ i₀ t ω = i₀ := by simp [inhomogeneousJumpChain_def, hω]
    have h2 : inhomogeneousJumpChain (Matrix.absorbedGenerator A Q) Λ i₀ t ω = i₀ := by
      simp [inhomogeneousJumpChain_def, hω]
    rw [h1, h2]
    exact ⟨And.left, fun h ↦ ⟨h, fun u _ ↦ by
      have hu : inhomogeneousJumpChain Q Λ i₀ u ω = i₀ := by simp [inhomogeneousJumpChain_def, hω]
      rwa [hu, h]⟩⟩

/-- **Hitting-time strict-tail coupling**: for every `ω : JumpChainSample` and `t ≥ 0`,
`ENNReal.ofReal t < Function.hittingAfter (fun s : ℝ≥0 ↦ inhomogeneousJumpChain Q Λ i₀ s ω) A 0`
iff `inhomogeneousJumpChain (Matrix.absorbedGenerator A Q) Λ i₀ t ω ∉ A`. -/
theorem ofReal_lt_hittingAfter_iff_absorbed_notMem (A : Set S) [DecidablePred (· ∈ A)]
    (Q : ℝ → Matrix S S ℝ) (Λ : ℝ) {i₀ : S} (hi₀ : i₀ ∉ A) {t : ℝ} (ht : 0 ≤ t)
    (ω : JumpChainSample) :
    ENNReal.ofReal t <
        Function.hittingAfter (fun s : ℝ≥0 ↦ inhomogeneousJumpChain Q Λ i₀ s ω) A 0 ↔
      inhomogeneousJumpChain (Matrix.absorbedGenerator A Q) Λ i₀ t ω ∉ A := by
  rw [← forall_notMem_iff_absorbed_notMem A Q Λ hi₀ ht ω]
  constructor
  · intro hlt u ⟨hu0, hut⟩ hmem
    have hle_hit :
        Function.hittingAfter (fun s : ℝ≥0 ↦ inhomogeneousJumpChain Q Λ i₀ s ω) A 0 ≤
          ENNReal.ofReal u :=
      Function.hittingAfter_le_of_mem (t := Real.toNNReal u) zero_le
        (by simpa [Real.coe_toNNReal u hu0] using hmem)
    exact not_le.mpr (hlt.trans_le hle_hit) (ENNReal.ofReal_le_ofReal hut)
  · intro hall
    obtain ⟨δ, hδ_pos, hconst⟩ := exists_Ico_inhomogeneousJumpChain_eq Q Λ i₀ ht ω
    have h_ge : ENNReal.ofReal (t + δ) ≤
        Function.hittingAfter (fun s : ℝ≥0 ↦ inhomogeneousJumpChain Q Λ i₀ s ω) A 0 := by
      refine Function.le_hittingAfter fun s _ hmem_s ↦ ?_
      by_contra hlt_s
      have hlt_s' : (s : ℝ≥0∞) < ENNReal.ofReal (t + δ) := not_le.mp hlt_s
      have hs_lt : (s : ℝ) < t + δ := by
        rw [ENNReal.ofReal_eq_coe_nnreal (by linarith)] at hlt_s'
        exact_mod_cast ENNReal.coe_lt_coe.mp hlt_s'
      by_cases hst : (s : ℝ) < t
      · exact hall s ⟨s.coe_nonneg, hst.le⟩ hmem_s
      · rw [hconst s ⟨not_lt.mp hst, hs_lt⟩] at hmem_s
        exact hall t (⟨ht, le_rfl⟩ : t ∈ Icc 0 t) hmem_s
    exact ((ENNReal.ofReal_lt_ofReal_iff_of_nonneg ht).mpr (by linarith)).trans_le h_ge

/-- Measurability of `ω ↦ Function.hittingAfter (fun s : ℝ≥0 ↦ inhomogeneousJumpChain Q Λ i₀ s ω)
A 0` for measurable `Q`. -/
theorem measurable_hittingAfter_inhomogeneousJumpChain (A : Set S) {Q : ℝ → Matrix S S ℝ}
    (hQ : Measurable Q) (Λ : ℝ) (i₀ : S) :
    Measurable (fun ω ↦
      Function.hittingAfter (fun s : ℝ≥0 ↦ inhomogeneousJumpChain Q Λ i₀ s ω) A 0) := by
  classical
  by_cases hi₀ : i₀ ∈ A
  · have hzero : (fun ω ↦
        Function.hittingAfter (fun s : ℝ≥0 ↦ inhomogeneousJumpChain Q Λ i₀ s ω) A 0) =
        fun _ ↦ (0 : ℝ≥0∞) := by
      ext ω
      exact Function.hittingAfter_eq_start (by simpa using hi₀)
    rw [hzero]; exact measurable_const
  · refine measurable_of_Ioi fun c ↦ ?_
    cases c with
    | top => simp
    | coe r =>
      have hset : (fun ω ↦
            Function.hittingAfter (fun s : ℝ≥0 ↦ inhomogeneousJumpChain Q Λ i₀ s ω) A 0) ⁻¹'
              Ioi (r : WithTop ℝ≥0) =
          {ω | inhomogeneousJumpChain (Matrix.absorbedGenerator A Q) Λ i₀ r ω ∉ A} := by
        ext ω
        have hlt := ofReal_lt_hittingAfter_iff_absorbed_notMem A Q Λ hi₀ r.coe_nonneg ω
        rwa [ENNReal.ofReal_coe_nnreal] at hlt
      have hcompl :
          {ω | inhomogeneousJumpChain (Matrix.absorbedGenerator A Q) Λ i₀ r ω ∉ A} =
            (⋃ a ∈ Finset.univ.filter (· ∈ A),
              {ω | inhomogeneousJumpChain (Matrix.absorbedGenerator A Q) Λ i₀ r ω = a})ᶜ := by
        ext ω; simp only [mem_ofPred_eq, mem_compl_iff, mem_iUnion, Finset.mem_filter,
          Finset.mem_univ, true_and, not_exists]
        exact ⟨fun h a ha h_eq ↦ h (h_eq ▸ ha), fun h hmem ↦ h _ hmem rfl⟩
      rw [hset, hcompl]
      exact (MeasurableSet.biUnion (Finset.countable_toSet _) fun a _ ↦
        measurableSet_inhomogeneousJumpChain_eq (Matrix.measurable_absorbedGenerator A hQ) Λ i₀
          r a).compl

/-- Atomlessness of `Function.hittingAfter (fun s : ℝ≥0 ↦ inhomogeneousJumpChain Q Λ i₀ s ω) A 0`
under `jumpChainMeasure Λ` for `Λ > 0` and `i₀ ∉ A`: every deterministic instant `t ≥ 0` is hit
with probability `0`. -/
theorem jumpChainMeasure_hittingAfter_eq_ofReal (A : Set S)
    (Q : ℝ → Matrix S S ℝ) {Λ : ℝ} (hΛ : 0 < Λ) {i₀ : S} (hi₀ : i₀ ∉ A) {t : ℝ} (ht : 0 ≤ t) :
    jumpChainMeasure Λ
      {ω | Function.hittingAfter (fun s : ℝ≥0 ↦ inhomogeneousJumpChain Q Λ i₀ s ω) A 0 =
        ENNReal.ofReal t} = 0 := by
  classical
  rcases eq_or_lt_of_le ht with rfl | ht_pos
  · rw [show {ω | Function.hittingAfter (fun s : ℝ≥0 ↦ inhomogeneousJumpChain Q Λ i₀ s ω) A 0 =
        ENNReal.ofReal 0} = ∅ by
      ext ω; simp only [mem_ofPred_eq, mem_empty_iff_false, iff_false]
      intro h0
      have hlt := (ofReal_lt_hittingAfter_iff_absorbed_notMem A Q Λ hi₀ le_rfl ω).mpr
        (by simpa using hi₀)
      rw [h0] at hlt; exact lt_irrefl _ hlt, measure_empty]
  · have hsub :
        {ω | Function.hittingAfter (fun s : ℝ≥0 ↦ inhomogeneousJumpChain Q Λ i₀ s ω) A 0 =
          ENNReal.ofReal t} ⊆
        {ω | ¬ Tendsto (fun m ↦ TauCeti.Probability.arrival jumpGap m ω) atTop atTop} ∪
          ⋃ m : ℕ, {ω | (TauCeti.Probability.arrival jumpGap (m + 1) ω : ℝ) = t} := by
      intro ω hω
      by_cases hnonexp : Tendsto (fun m ↦ TauCeti.Probability.arrival jumpGap m ω) atTop atTop
      · refine Or.inr (mem_iUnion.mpr ?_)
        set m := TauCeti.Probability.renewalCountNat jumpGap (Real.toNNReal t) ω
        have hle_nn := TauCeti.Probability.arrival_renewalCountNat_le hnonexp (Real.toNNReal t)
        have hlt_nn := TauCeti.Probability.lt_arrival_renewalCountNat_succ hnonexp (Real.toNNReal t)
        have hle_r : (TauCeti.Probability.arrival jumpGap m ω : ℝ) ≤ t := by
          simpa [Real.coe_toNNReal t ht] using NNReal.coe_le_coe.mpr hle_nn
        rcases eq_or_lt_of_le hle_r with heq_r | hlt_r
        · rcases m with _ | k
          · simp at heq_r; exact absurd heq_r.symm ht_pos.ne'
          · exact ⟨k, heq_r⟩
        · exfalso
          set s : ℝ := ((TauCeti.Probability.arrival jumpGap m ω : ℝ) + t) / 2
          have hs0 : 0 ≤ s := by
            dsimp [s]; linarith [(TauCeti.Probability.arrival jumpGap m ω).coe_nonneg]
          have hs_ge_m : (TauCeti.Probability.arrival jumpGap m ω : ℝ) ≤ s := by
            dsimp [s]; linarith
          have hs_lt_t : s < t := by dsimp [s]; linarith
          have ht_lt_next : t < (TauCeti.Probability.arrival jumpGap (m + 1) ω : ℝ) := by
            simpa [Real.coe_toNNReal t ht] using NNReal.coe_lt_coe.mpr hlt_nn
          have hs_cnt : TauCeti.Probability.renewalCountNat jumpGap (Real.toNNReal s) ω = m :=
            (TauCeti.Probability.renewalCountNat_eq_iff hnonexp).mpr
              ⟨by rw [← NNReal.coe_le_coe, Real.coe_toNNReal s hs0]; exact hs_ge_m,
               by rw [← NNReal.coe_lt_coe, Real.coe_toNNReal s hs0]
                  exact hs_lt_t.trans ht_lt_next⟩
          have hX_eq : inhomogeneousJumpChain (Matrix.absorbedGenerator A Q) Λ i₀ s ω =
              inhomogeneousJumpChain (Matrix.absorbedGenerator A Q) Λ i₀ t ω := by
            simp [inhomogeneousJumpChain_def, hs_cnt, m]
          by_cases hmem : inhomogeneousJumpChain (Matrix.absorbedGenerator A Q) Λ i₀ t ω ∈ A
          · have hs_not : ¬ ENNReal.ofReal s <
                Function.hittingAfter (fun r : ℝ≥0 ↦ inhomogeneousJumpChain Q Λ i₀ r ω) A 0 := by
              rw [ofReal_lt_hittingAfter_iff_absorbed_notMem A Q Λ hi₀ hs0 ω, hX_eq]
              exact not_not.mpr hmem
            have hlt_tau :
                Function.hittingAfter (fun r : ℝ≥0 ↦ inhomogeneousJumpChain Q Λ i₀ r ω) A 0 ≤
                  ENNReal.ofReal s := not_lt.mp hs_not
            rw [mem_ofPred_eq.mp hω] at hlt_tau
            have hs_ge := (ENNReal.ofReal_le_ofReal_iff hs0).mp hlt_tau
            linarith
          · have ht_lt :=
              (ofReal_lt_hittingAfter_iff_absorbed_notMem A Q Λ hi₀ ht ω).mpr hmem
            rw [mem_ofPred_eq.mp hω] at ht_lt; exact lt_irrefl _ ht_lt
      · exact Or.inl hnonexp
    refine measure_mono_null hsub
      (measure_union_null (ae_iff.mp (ae_tendsto_arrival_jumpGap hΛ)) ?_)
    refine measure_iUnion_null fun m ↦ ?_
    have hlaw_arr := TauCeti.Probability.hasLaw_arrival_gammaMeasure
      (iIndepFun_jumpGap Λ) (hasLaw_jumpGap hΛ) (n := m + 1) (Nat.succ_ne_zero m)
    rw [hlaw_arr.measure_eq (MeasurableSet.singleton t)]
    exact measure_singleton t

end PathCoupling

/-! ### 2. Survival, pre-absorption conditional distribution, and mean hitting time -/

section SurvivalAndConditional
variable {S : Type*} [Fintype S] [DecidableEq S]

/-- **Strict survival positivity**: if `Q` is a locally integrable Markov generator and `i₀ ∉ A`,
then `0 < 1 - ∑ a ∈ Finset.univ.filter (· ∈ A), markovEvolution (absorbedGenerator A Q) 0 t i₀ a`
for all `t ≥ 0`. -/
theorem absorbedSurvival_pos (A : Set S) [DecidablePred (· ∈ A)] {Q : ℝ → Matrix S S ℝ}
    (ha : Matrix.IsLocallyIntegrableGenerator Q) {i₀ : S} (hi₀ : i₀ ∉ A) {t : ℝ} (ht : 0 ≤ t) :
    0 < 1 - ∑ a ∈ Finset.univ.filter (· ∈ A),
      Matrix.markovEvolution (Matrix.absorbedGenerator A Q) 0 t i₀ a := by
  have ha_abs := ha.absorbedGenerator A
  have hst := Matrix.isStochasticMatrix_markovEvolution ha_abs le_rfl ht
  have hsplit := Finset.sum_filter_add_sum_filter_not (Finset.univ : Finset S) (· ∈ A)
    (fun j ↦ Matrix.markovEvolution (Matrix.absorbedGenerator A Q) 0 t i₀ j)
  rw [hst.row_sum i₀] at hsplit
  have hdiff : 1 - ∑ a ∈ Finset.univ.filter (· ∈ A),
      Matrix.markovEvolution (Matrix.absorbedGenerator A Q) 0 t i₀ a =
      ∑ j ∈ Finset.univ.filter (· ∉ A),
        Matrix.markovEvolution (Matrix.absorbedGenerator A Q) 0 t i₀ j := by linarith
  rw [hdiff]
  have hle : Matrix.markovEvolution (Matrix.absorbedGenerator A Q) 0 t i₀ i₀ ≤
      ∑ j ∈ Finset.univ.filter (· ∉ A),
        Matrix.markovEvolution (Matrix.absorbedGenerator A Q) 0 t i₀ j :=
    Finset.single_le_sum (fun j _ ↦ hst.nonneg i₀ j)
      (Finset.mem_filter.mpr ⟨Finset.mem_univ _, hi₀⟩)
  exact (lt_of_lt_of_le (Real.exp_pos _)
    (Matrix.markovEvolution_diag_ge_exp ha_abs le_rfl ht i₀)).trans_le hle

/-- **Exact strict-tail survival formula** for the first hitting time of `A` at `t ≥ 0`. -/
theorem jumpChainMeasure_real_lt_hittingAfter (A : Set S) [DecidablePred (· ∈ A)]
    {Q : ℝ → Matrix S S ℝ} (ha : Matrix.IsLocallyIntegrableGenerator Q) {Λ : ℝ} (hΛ : 0 < Λ)
    (hbdd : ∀ t ≥ 0, ∀ i, Matrix.departureRate (Q t) i ≤ Λ) {i₀ : S} (hi₀ : i₀ ∉ A)
    {t : ℝ} (ht : 0 ≤ t) :
    (jumpChainMeasure Λ).real
      {ω | ENNReal.ofReal t <
        Function.hittingAfter (fun s : ℝ≥0 ↦ inhomogeneousJumpChain Q Λ i₀ s ω) A 0} =
      1 - ∑ a ∈ Finset.univ.filter (· ∈ A),
        Matrix.markovEvolution (Matrix.absorbedGenerator A Q) 0 t i₀ a := by
  have ha_abs := ha.absorbedGenerator A
  have hbdd_abs : ∀ u ≥ 0, ∀ i, Matrix.departureRate (Matrix.absorbedGenerator A Q u) i ≤ Λ :=
    fun u hu i ↦ (Matrix.departureRate_absorbedGenerator_le A
      (ha.isMarkovGenerator hu).isMetzler i).trans (hbdd u hu i)
  have hset :
      {ω | ENNReal.ofReal t <
        Function.hittingAfter (fun s : ℝ≥0 ↦ inhomogeneousJumpChain Q Λ i₀ s ω) A 0} =
      (⋃ a ∈ Finset.univ.filter (· ∈ A),
        {ω | inhomogeneousJumpChain (Matrix.absorbedGenerator A Q) Λ i₀ t ω = a})ᶜ := by
    ext ω; rw [mem_ofPred_eq, ofReal_lt_hittingAfter_iff_absorbed_notMem A Q Λ hi₀ ht ω]
    simp only [mem_compl_iff, mem_iUnion, mem_ofPred_eq, Finset.mem_filter, Finset.mem_univ,
      true_and, not_exists]
    exact ⟨fun h a ha h_eq ↦ h (h_eq ▸ ha), fun h hmem ↦ h _ hmem rfl⟩
  have hdisj : PairwiseDisjoint ((Finset.univ.filter (· ∈ A) : Finset S) : Set S)
      (fun a ↦ {ω | inhomogeneousJumpChain (Matrix.absorbedGenerator A Q) Λ i₀ t ω = a}) :=
    fun a₁ _ a₂ _ hne ↦ Set.disjoint_left.mpr fun ω h1 h2 ↦
      hne ((mem_ofPred_eq.mp h1).symm.trans (mem_ofPred_eq.mp h2))
  have hunion_meas : MeasurableSet (⋃ a ∈ Finset.univ.filter (· ∈ A),
      {ω | inhomogeneousJumpChain (Matrix.absorbedGenerator A Q) Λ i₀ t ω = a}) :=
    MeasurableSet.biUnion (Finset.countable_toSet _) fun a _ ↦
      measurableSet_inhomogeneousJumpChain_eq ha_abs.measurable Λ i₀ t a
  rw [hset, measureReal_compl hunion_meas, probReal_univ,
    measureReal_biUnion_finset hdisj fun a _ ↦
      measurableSet_inhomogeneousJumpChain_eq ha_abs.measurable Λ i₀ t a]
  congr 1
  exact Finset.sum_congr rfl fun a _ ↦
    inhomogeneousJumpChain_prob_eq_markovEvolution ha_abs hΛ hbdd_abs i₀ a ht

/-- **Exact weak-tail survival formula** for the first hitting time of `A` at `t ≥ 0`. -/
theorem jumpChainMeasure_real_le_hittingAfter (A : Set S) [DecidablePred (· ∈ A)]
    {Q : ℝ → Matrix S S ℝ} (ha : Matrix.IsLocallyIntegrableGenerator Q) {Λ : ℝ} (hΛ : 0 < Λ)
    (hbdd : ∀ t ≥ 0, ∀ i, Matrix.departureRate (Q t) i ≤ Λ) {i₀ : S} (hi₀ : i₀ ∉ A)
    {t : ℝ} (ht : 0 ≤ t) :
    (jumpChainMeasure Λ).real
      {ω | ENNReal.ofReal t ≤
        Function.hittingAfter (fun s : ℝ≥0 ↦ inhomogeneousJumpChain Q Λ i₀ s ω) A 0} =
      1 - ∑ a ∈ Finset.univ.filter (· ∈ A),
        Matrix.markovEvolution (Matrix.absorbedGenerator A Q) 0 t i₀ a := by
  have hae :
      {ω | ENNReal.ofReal t ≤
          Function.hittingAfter (fun s : ℝ≥0 ↦ inhomogeneousJumpChain Q Λ i₀ s ω) A 0} =ᵐ[
          jumpChainMeasure Λ]
        {ω | ENNReal.ofReal t <
          Function.hittingAfter (fun s : ℝ≥0 ↦ inhomogeneousJumpChain Q Λ i₀ s ω) A 0} := by
    have hnull := jumpChainMeasure_hittingAfter_eq_ofReal A Q hΛ hi₀ ht
    have hae_ne : ∀ᵐ ω ∂jumpChainMeasure Λ,
        Function.hittingAfter (fun s : ℝ≥0 ↦ inhomogeneousJumpChain Q Λ i₀ s ω) A 0 ≠
          ENNReal.ofReal t :=
      ae_iff.mpr (by simpa using hnull)
    filter_upwards [hae_ne] with ω hω
    exact ⟨fun hle ↦ lt_of_le_of_ne hle (Ne.symm hω), fun hlt ↦ hlt.le⟩
  rw [measureReal_congr hae]
  exact jumpChainMeasure_real_lt_hittingAfter A ha hΛ hbdd hi₀ ht

/-- **Exact pathwise non-hitting probability** over `[0, t]` (`t ≥ 0`). -/
theorem jumpChainMeasure_real_forall_notMem (A : Set S) [DecidablePred (· ∈ A)]
    {Q : ℝ → Matrix S S ℝ} (ha : Matrix.IsLocallyIntegrableGenerator Q) {Λ : ℝ} (hΛ : 0 < Λ)
    (hbdd : ∀ t ≥ 0, ∀ i, Matrix.departureRate (Q t) i ≤ Λ) {i₀ : S} (hi₀ : i₀ ∉ A)
    {t : ℝ} (ht : 0 ≤ t) :
    (jumpChainMeasure Λ).real
      {ω | ∀ u ∈ Icc 0 t, inhomogeneousJumpChain Q Λ i₀ u ω ∉ A} =
      1 - ∑ a ∈ Finset.univ.filter (· ∈ A),
        Matrix.markovEvolution (Matrix.absorbedGenerator A Q) 0 t i₀ a := by
  rw [show {ω | ∀ u ∈ Icc 0 t, inhomogeneousJumpChain Q Λ i₀ u ω ∉ A} =
      {ω | ENNReal.ofReal t <
        Function.hittingAfter (fun s : ℝ≥0 ↦ inhomogeneousJumpChain Q Λ i₀ s ω) A 0} by
    ext ω; rw [mem_ofPred_eq, mem_ofPred_eq,
      ofReal_lt_hittingAfter_iff_absorbed_notMem A Q Λ hi₀ ht ω,
      forall_notMem_iff_absorbed_notMem A Q Λ hi₀ ht ω]]
  exact jumpChainMeasure_real_lt_hittingAfter A ha hΛ hbdd hi₀ ht

/-- **Pre-absorption conditional state distribution**: conditional on not hitting `A` on `[0, t]`,
the time-`t` conditional probability of `j ∉ A` is `p_abs t j / (1 - ∑_{a ∈ A} p_abs t a)`. -/
theorem cond_real_inhomogeneousJumpChain_eq_of_notMem (A : Set S) [DecidablePred (· ∈ A)]
    {Q : ℝ → Matrix S S ℝ} (ha : Matrix.IsLocallyIntegrableGenerator Q) {Λ : ℝ} (hΛ : 0 < Λ)
    (hbdd : ∀ t ≥ 0, ∀ i, Matrix.departureRate (Q t) i ≤ Λ) {i₀ j : S} (hi₀ : i₀ ∉ A) (hj : j ∉ A)
    {t : ℝ} (ht : 0 ≤ t) :
    ((jumpChainMeasure Λ)[{ω | inhomogeneousJumpChain Q Λ i₀ t ω = j} |
        {ω | ∀ u ∈ Icc 0 t, inhomogeneousJumpChain Q Λ i₀ u ω ∉ A}]).toReal =
      Matrix.markovEvolution (Matrix.absorbedGenerator A Q) 0 t i₀ j /
        (1 - ∑ a ∈ Finset.univ.filter (· ∈ A),
          Matrix.markovEvolution (Matrix.absorbedGenerator A Q) 0 t i₀ a) := by
  have ha_abs := ha.absorbedGenerator A
  have hbdd_abs : ∀ u ≥ 0, ∀ i, Matrix.departureRate (Matrix.absorbedGenerator A Q u) i ≤ Λ :=
    fun u hu i ↦ (Matrix.departureRate_absorbedGenerator_le A
      (ha.isMarkovGenerator hu).isMetzler i).trans (hbdd u hu i)
  let S_ev : Set JumpChainSample := {ω | ∀ u ∈ Icc 0 t, inhomogeneousJumpChain Q Λ i₀ u ω ∉ A}
  have hS_meas : MeasurableSet S_ev := by
    rw [show S_ev = (⋃ a ∈ Finset.univ.filter (· ∈ A),
        {ω | inhomogeneousJumpChain (Matrix.absorbedGenerator A Q) Λ i₀ t ω = a})ᶜ by
      ext ω; dsimp [S_ev]; rw [forall_notMem_iff_absorbed_notMem A Q Λ hi₀ ht ω]
      simp only [mem_compl_iff, mem_iUnion, mem_ofPred_eq, Finset.mem_filter, Finset.mem_univ,
        true_and, not_exists]
      exact ⟨fun h a ha h_eq ↦ h (h_eq ▸ ha), fun h hmem ↦ h _ hmem rfl⟩]
    exact (MeasurableSet.biUnion (Finset.countable_toSet _) fun a _ ↦
      measurableSet_inhomogeneousJumpChain_eq ha_abs.measurable Λ i₀ t a).compl
  have hinter : S_ev ∩ {ω | inhomogeneousJumpChain Q Λ i₀ t ω = j} =
      {ω | inhomogeneousJumpChain (Matrix.absorbedGenerator A Q) Λ i₀ t ω = j} := by
    ext ω; simp only [mem_inter_iff, mem_ofPred_eq, S_ev]
    rw [and_comm]; exact eq_and_forall_notMem_iff_absorbed_eq A Q Λ hi₀ hj ht ω
  rw [ProbabilityTheory.cond_apply hS_meas, hinter, ENNReal.toReal_mul, ENNReal.toReal_inv,
    ← measureReal_def, ← measureReal_def, div_eq_inv_mul,
    jumpChainMeasure_real_forall_notMem A ha hΛ hbdd hi₀ ht,
    inhomogeneousJumpChain_prob_eq_markovEvolution ha_abs hΛ hbdd_abs i₀ j ht]

/-- `Measure.real` form of the pre-absorption conditional state distribution. -/
theorem cond_toReal_inhomogeneousJumpChain_eq_of_notMem (A : Set S) [DecidablePred (· ∈ A)]
    {Q : ℝ → Matrix S S ℝ} (ha : Matrix.IsLocallyIntegrableGenerator Q) {Λ : ℝ} (hΛ : 0 < Λ)
    (hbdd : ∀ t ≥ 0, ∀ i, Matrix.departureRate (Q t) i ≤ Λ) {i₀ j : S} (hi₀ : i₀ ∉ A) (hj : j ∉ A)
    {t : ℝ} (ht : 0 ≤ t) :
    ((jumpChainMeasure Λ)[|{ω | ∀ u ∈ Icc 0 t, inhomogeneousJumpChain Q Λ i₀ u ω ∉ A}]).real
        {ω | inhomogeneousJumpChain Q Λ i₀ t ω = j} =
      Matrix.markovEvolution (Matrix.absorbedGenerator A Q) 0 t i₀ j /
        (1 - ∑ a ∈ Finset.univ.filter (· ∈ A),
          Matrix.markovEvolution (Matrix.absorbedGenerator A Q) 0 t i₀ a) :=
  cond_real_inhomogeneousJumpChain_eq_of_notMem A ha hΛ hbdd hi₀ hj ht

/-- **Extended expected hitting time** via Tonelli / layer-cake integration over `t ∈ (0, ∞)`. -/
theorem lintegral_hittingAfter_eq_setLIntegral (A : Set S) [DecidablePred (· ∈ A)]
    {Q : ℝ → Matrix S S ℝ} (ha : Matrix.IsLocallyIntegrableGenerator Q) {Λ : ℝ} (hΛ : 0 < Λ)
    (hbdd : ∀ t ≥ 0, ∀ i, Matrix.departureRate (Q t) i ≤ Λ) {i₀ : S} (hi₀ : i₀ ∉ A) :
    ∫⁻ ω, Function.hittingAfter (fun s : ℝ≥0 ↦ inhomogeneousJumpChain Q Λ i₀ s ω) A 0
        ∂jumpChainMeasure Λ =
      ∫⁻ t in Ioi (0 : ℝ), ENNReal.ofReal (1 - ∑ a ∈ Finset.univ.filter (· ∈ A),
        Matrix.markovEvolution (Matrix.absorbedGenerator A Q) 0 t i₀ a) := by
  let τ : JumpChainSample → ℝ≥0∞ :=
    fun ω ↦ Function.hittingAfter (fun s : ℝ≥0 ↦ inhomogeneousJumpChain Q Λ i₀ s ω) A 0
  have hmτ : Measurable τ := measurable_hittingAfter_inhomogeneousJumpChain A ha.measurable Λ i₀
  have hpoint (ω : JumpChainSample) :
      τ ω = ∫⁻ t in Ioi (0 : ℝ), {s : ℝ | ENNReal.ofReal s < τ ω}.indicator 1 t := by
    have hset : {s : ℝ | ENNReal.ofReal s < τ ω} ∩ Ioi (0 : ℝ) =
          Ioo (0 : ℝ) (τ ω).toReal ∪ (if τ ω = ⊤ then Ioi (0 : ℝ) else ∅) := by
      ext s; rcases eq_or_ne (τ ω) ⊤ with htop | hntop
      · simp [htop]
      · simp only [mem_inter_iff, mem_ofPred_eq, mem_Ioi, mem_union, mem_Ioo, hntop, ↓reduceIte,
          mem_empty_iff_false, or_false]
        exact ⟨fun ⟨hs_lt, hs_pos⟩ ↦
            ⟨hs_pos, (ENNReal.ofReal_lt_iff_lt_toReal hs_pos.le hntop).mp hs_lt⟩,
          fun ⟨hs_pos, hs_lt⟩ ↦
            ⟨(ENNReal.ofReal_lt_iff_lt_toReal hs_pos.le hntop).mpr hs_lt, hs_pos⟩⟩
    rw [lintegral_indicator_one (measurableSet_lt ENNReal.measurable_ofReal measurable_const)]
    rcases eq_or_ne (τ ω) ⊤ with htop | hntop
    · rw [Measure.restrict_apply' measurableSet_Ioi, hset, ite_eq_left htop,
        union_eq_right.mpr Ioo_subset_Ioi_self, Real.volume_Ioi, htop]
    · rw [Measure.restrict_apply' measurableSet_Ioi, hset, ite_eq_right hntop, union_empty,
        Real.volume_Ioo, sub_zero, ENNReal.ofReal_toReal hntop]
  let find : JumpChainSample × ℝ → ℝ≥0∞ := fun p ↦
    if ENNReal.ofReal p.2 < τ p.1 then 1 else 0
  have hpoint' (ω : JumpChainSample) :
      τ ω = ∫⁻ t in Ioi (0 : ℝ), find (ω, t) :=
    (hpoint ω).trans (setLIntegral_congr_fun measurableSet_Ioi fun t _ ↦ by
      dsimp [find]; by_cases ht : ENNReal.ofReal t < τ ω <;> simp [ht])
  have hm_prod : Measurable find :=
    Measurable.ite (measurableSet_lt (ENNReal.measurable_ofReal.comp measurable_snd)
      (hmτ.comp measurable_fst)) measurable_const measurable_const
  rw [lintegral_congr hpoint', lintegral_lintegral_swap hm_prod.aemeasurable]
  refine setLIntegral_congr_fun measurableSet_Ioi fun t ht ↦ ?_
  have hind_eq : (fun ω ↦ find (ω, t)) = ({ω' | ENNReal.ofReal t < τ ω'}.indicator 1) := by
    ext ω; dsimp [find]; by_cases h : ENNReal.ofReal t < τ ω <;> simp [h]
  have hmeas_ev : MeasurableSet {ω' | ENNReal.ofReal t < τ ω'} :=
    measurableSet_lt measurable_const hmτ
  rw [hind_eq, lintegral_indicator_one hmeas_ev, ← ofReal_measureReal,
    jumpChainMeasure_real_lt_hittingAfter A ha hΛ hbdd hi₀ ht.le]

/-- Finiteness of the expected first hitting time whenever the absorbed survival curve is
integrable on `(0, ∞)`. -/
theorem lintegral_hittingAfter_lt_top_of_integrableOn (A : Set S) [DecidablePred (· ∈ A)]
    {Q : ℝ → Matrix S S ℝ} (ha : Matrix.IsLocallyIntegrableGenerator Q) {Λ : ℝ} (hΛ : 0 < Λ)
    (hbdd : ∀ t ≥ 0, ∀ i, Matrix.departureRate (Q t) i ≤ Λ) {i₀ : S} (hi₀ : i₀ ∉ A)
    (hint : IntegrableOn (fun t ↦ 1 - ∑ a ∈ Finset.univ.filter (· ∈ A),
      Matrix.markovEvolution (Matrix.absorbedGenerator A Q) 0 t i₀ a) (Ioi 0)) :
    ∫⁻ ω, Function.hittingAfter (fun s : ℝ≥0 ↦ inhomogeneousJumpChain Q Λ i₀ s ω) A 0
        ∂jumpChainMeasure Λ < ⊤ := by
  rw [lintegral_hittingAfter_eq_setLIntegral A ha hΛ hbdd hi₀]; exact hint.lintegral_lt_top

/-- Exact real-valued expected hitting time formula when the absorbed survival curve is integrable
on `(0, ∞)`. -/
theorem toReal_lintegral_hittingAfter_eq_setIntegral (A : Set S) [DecidablePred (· ∈ A)]
    {Q : ℝ → Matrix S S ℝ} (ha : Matrix.IsLocallyIntegrableGenerator Q) {Λ : ℝ} (hΛ : 0 < Λ)
    (hbdd : ∀ t ≥ 0, ∀ i, Matrix.departureRate (Q t) i ≤ Λ) {i₀ : S} (hi₀ : i₀ ∉ A)
    (hint : IntegrableOn (fun t ↦ 1 - ∑ a ∈ Finset.univ.filter (· ∈ A),
      Matrix.markovEvolution (Matrix.absorbedGenerator A Q) 0 t i₀ a) (Ioi 0)) :
    (∫⁻ ω, Function.hittingAfter (fun s : ℝ≥0 ↦ inhomogeneousJumpChain Q Λ i₀ s ω) A 0
        ∂jumpChainMeasure Λ).toReal =
      ∫ t in Ioi (0 : ℝ), (1 - ∑ a ∈ Finset.univ.filter (· ∈ A),
        Matrix.markovEvolution (Matrix.absorbedGenerator A Q) 0 t i₀ a) := by
  rw [lintegral_hittingAfter_eq_setLIntegral A ha hΛ hbdd hi₀]
  have hnn : 0 ≤ᵐ[volume.restrict (Ioi (0 : ℝ))] fun t ↦
      1 - ∑ a ∈ Finset.univ.filter (· ∈ A),
        Matrix.markovEvolution (Matrix.absorbedGenerator A Q) 0 t i₀ a := by
    filter_upwards [ae_restrict_mem measurableSet_Ioi] with t ht
    exact (absorbedSurvival_pos A ha hi₀ ht.le).le
  rw [← ofReal_integral_eq_lintegral_ofReal hint hnn, ENNReal.toReal_ofReal]
  exact setIntegral_nonneg measurableSet_Ioi fun t ht ↦ (absorbedSurvival_pos A ha hi₀ ht.le).le

end SurvivalAndConditional

/-! ### 3. Survival derivative and right-hand conditional hazard rate -/

section SurvivalDerivAndHazard
variable {S : Type*} [Fintype S] [DecidableEq S]

private lemma integrable_absorbedEvolution_mul_entry (A : Set S) [DecidablePred (· ∈ A)]
    {Q : ℝ → Matrix S S ℝ} (ha : Matrix.IsLocallyIntegrableGenerator Q)
    (i₀ j : S) {t : ℝ} (ht : 0 ≤ t) :
    IntervalIntegrable (fun u ↦ (Matrix.markovEvolution (Matrix.absorbedGenerator A Q) 0 u *
      Matrix.absorbedGenerator A Q u) i₀ j) volume 0 t := by
  have ha_abs := ha.absorbedGenerator A
  rw [intervalIntegrable_iff_integrableOn_Icc_of_le ht]
  open scoped Matrix.Norms.Operator in
  let _ := Matrix.linftyOpTopologicalSpace S S ℝ
  have hcont := Matrix.continuousOn_markovEvolution ha_abs le_rfl ht
  have hm : AEStronglyMeasurable (fun u ↦
      (Matrix.markovEvolution (Matrix.absorbedGenerator A Q) 0 u *
        Matrix.absorbedGenerator A Q u) i₀ j) (volume.restrict (Icc 0 t)) :=
    Finset.aestronglyMeasurable_fun_sum Finset.univ fun k _ ↦
      (((continuous_apply_apply i₀ k).comp_continuousOn hcont).aestronglyMeasurable
        measurableSet_Icc).mul ha_abs.measurable.eval_matrix.aestronglyMeasurable
  refine ((ha_abs.integrableOn_totalOffDiagRate ht).const_mul (Fintype.card S : ℝ)).mono' hm ?_
  filter_upwards [ae_restrict_mem measurableSet_Icc] with u hu
  have hQ := ha_abs.isMarkovGenerator hu.1
  have hst := Matrix.isStochasticMatrix_markovEvolution ha_abs le_rfl hu.1
  rw [Real.norm_eq_abs]
  calc |(Matrix.markovEvolution (Matrix.absorbedGenerator A Q) 0 u *
        Matrix.absorbedGenerator A Q u) i₀ j|
    _ ≤ ∑ k : S, |Matrix.markovEvolution (Matrix.absorbedGenerator A Q) 0 u i₀ k| *
          |Matrix.absorbedGenerator A Q u k j| :=
        (Finset.abs_sum_le_sum_abs _ _).trans_eq (Finset.sum_congr rfl fun _ _ ↦ abs_mul _ _)
    _ ≤ ∑ _k : S, 1 * Matrix.totalOffDiagRate (Matrix.absorbedGenerator A Q u) :=
        Finset.sum_le_sum fun k _ ↦ mul_le_mul
          (by rw [abs_of_nonneg (hst.nonneg i₀ k)]
              exact (Finset.single_le_sum (fun l _ ↦ hst.nonneg i₀ l)
                (Finset.mem_univ k)).trans_eq (hst.row_sum i₀))
          (Matrix.abs_apply_le_totalOffDiagRate hQ k j) (abs_nonneg _) zero_le_one
    _ = (Fintype.card S : ℝ) * Matrix.totalOffDiagRate (Matrix.absorbedGenerator A Q u) := by simp

private lemma continuousWithinAt_absorbed_integrand (A : Set S) [DecidablePred (· ∈ A)]
    {Q : ℝ → Matrix S S ℝ} (ha : Matrix.IsLocallyIntegrableGenerator Q)
    {t : ℝ} (ht : 0 ≤ t) (hQt : ContinuousAt Q t) (i₀ j : S) :
    ContinuousWithinAt (fun u ↦ (Matrix.markovEvolution (Matrix.absorbedGenerator A Q) 0 u *
      Matrix.absorbedGenerator A Q u) i₀ j) (Ioi t) t := by
  have hcont_Q (k : S) : ContinuousAt (fun u ↦ Matrix.absorbedGenerator A Q u k j) t := by
    by_cases hk : k ∈ A
    · exact (continuousAt_const (x := t) (y := (0 : ℝ))).congr
        (Eventually.of_forall fun u ↦ (Matrix.absorbedGenerator_apply_of_mem Q u hk j).symm)
    · have h1 : ContinuousAt (fun u ↦ Q u k j) t :=
        ((continuousAt_pi.mp (continuousAt_pi.mp hQt k)) j)
      exact h1.congr (Eventually.of_forall fun u ↦
        (Matrix.absorbedGenerator_apply_of_notMem Q u hk j).symm)
  have ha_abs := ha.absorbedGenerator A
  open scoped Matrix.Norms.Operator in
  let _ := Matrix.linftyOpTopologicalSpace S S ℝ
  have hcont_P := Matrix.continuousOn_markovEvolution ha_abs le_rfl (by linarith : 0 ≤ t + 1)
  have hcont_entry (k : S) : ContinuousWithinAt
      (fun u ↦ Matrix.markovEvolution (Matrix.absorbedGenerator A Q) 0 u i₀ k) (Ioi t) t := by
    have hc := ((continuous_apply_apply i₀ k).comp_continuousOn hcont_P).continuousWithinAt
      (x := t) ⟨ht, by linarith⟩
    exact hc.mono_of_mem_nhdsWithin (mem_nhdsWithin.mpr ⟨Ioo (t - 1) (t + 1), isOpen_Ioo,
      ⟨by linarith, by linarith⟩, fun u ⟨hu1, hu2⟩ ↦ ⟨ht.trans hu2.le, hu1.2.le⟩⟩)
  simp only [Matrix.mul_apply]
  have hterm (k : S) : ContinuousWithinAt (fun u ↦
      Matrix.markovEvolution (Matrix.absorbedGenerator A Q) 0 u i₀ k *
        Matrix.absorbedGenerator A Q u k j) (Ioi t) t :=
    (hcont_entry k).mul (hcont_Q k).continuousWithinAt
  exact tendsto_finsetSum Finset.univ fun k _ ↦ hterm k

/-- Right-hand derivative of the absorbed evolution entry
`s ↦ markovEvolution (absorbedGenerator A Q) 0 s i₀ j` on `[t, ∞)` at any `t ≥ 0` where `Q` is
continuous. -/
theorem hasDerivWithinAt_markovEvolution_absorbedGenerator (A : Set S) [DecidablePred (· ∈ A)]
    {Q : ℝ → Matrix S S ℝ} (ha : Matrix.IsLocallyIntegrableGenerator Q)
    {t : ℝ} (ht : 0 ≤ t) (hQt : ContinuousAt Q t) (i₀ j : S) :
    HasDerivWithinAt (fun s ↦ Matrix.markovEvolution (Matrix.absorbedGenerator A Q) 0 s i₀ j)
      ((Matrix.markovEvolution (Matrix.absorbedGenerator A Q) 0 t *
        Matrix.absorbedGenerator A Q t) i₀ j) (Ici t) t := by
  have ha_abs := ha.absorbedGenerator A
  set g : ℝ → ℝ := fun u ↦
    (Matrix.markovEvolution (Matrix.absorbedGenerator A Q) 0 u *
      Matrix.absorbedGenerator A Q u) i₀ j
  have hint_t : IntervalIntegrable g volume 0 t :=
    integrable_absorbedEvolution_mul_entry A ha i₀ j ht
  have hint_r : IntervalIntegrable g volume 0 (t + 1) :=
    integrable_absorbedEvolution_mul_entry A ha i₀ j (by linarith)
  have hcont_w := continuousWithinAt_absorbed_integrand A ha ht hQt i₀ j
  have hmeas_g : StronglyMeasurableAtFilter g (𝓝[>] t) :=
    ⟨Ioo t (t + 1), Ioo_mem_nhdsGT (by linarith),
      (((intervalIntegrable_iff_integrableOn_Icc_of_le (by linarith : 0 ≤ t + 1)).mp
        hint_r).1).mono_measure (Measure.restrict_mono (Ioo_subset_Icc_self.trans
          (Icc_subset_Icc_left ht)) le_rfl)⟩
  have hderiv := (hasDerivWithinAt_const t (Ici t) ((1 : Matrix S S ℝ) i₀ j)).add
    (intervalIntegral.integral_hasDerivWithinAt_right (a := 0) (b := t) (s := Ici t)
      (t := Ioi t) hint_t hmeas_g hcont_w)
  rw [zero_add] at hderiv
  refine hderiv.congr_of_eventuallyEq (Eventually.mono self_mem_nhdsWithin fun s hs ↦ ?_) ?_
  · exact Matrix.markovEvolution_apply_eq_one_add_integral ha_abs le_rfl (ht.trans hs) i₀ j
  · exact Matrix.markovEvolution_apply_eq_one_add_integral ha_abs le_rfl ht i₀ j

/-- Two-sided derivative of `s ↦ markovEvolution (absorbedGenerator A Q) 0 s i₀ j` at any `t > 0`
where `Q` is continuous. -/
theorem hasDerivAt_markovEvolution_absorbedGenerator (A : Set S) [DecidablePred (· ∈ A)]
    {Q : ℝ → Matrix S S ℝ} (ha : Matrix.IsLocallyIntegrableGenerator Q)
    {t : ℝ} (ht : 0 < t) (hQt : ContinuousAt Q t) (i₀ j : S) :
    HasDerivAt (fun s ↦ Matrix.markovEvolution (Matrix.absorbedGenerator A Q) 0 s i₀ j)
      ((Matrix.markovEvolution (Matrix.absorbedGenerator A Q) 0 t *
        Matrix.absorbedGenerator A Q t) i₀ j) t := by
  have ha_abs := ha.absorbedGenerator A
  set g : ℝ → ℝ := fun u ↦
    (Matrix.markovEvolution (Matrix.absorbedGenerator A Q) 0 u *
      Matrix.absorbedGenerator A Q u) i₀ j
  have hint_t : IntervalIntegrable g volume 0 t :=
    integrable_absorbedEvolution_mul_entry A ha i₀ j ht.le
  have hint_r : IntervalIntegrable g volume 0 (t + 1) :=
    integrable_absorbedEvolution_mul_entry A ha i₀ j (by linarith)
  have hcont_Q (k : S) : ContinuousAt (fun u ↦ Matrix.absorbedGenerator A Q u k j) t := by
    by_cases hk : k ∈ A
    · exact (continuousAt_const (x := t) (y := (0 : ℝ))).congr
        (Eventually.of_forall fun u ↦ (Matrix.absorbedGenerator_apply_of_mem Q u hk j).symm)
    · have h1 : ContinuousAt (fun u ↦ Q u k j) t :=
        ((continuousAt_pi.mp (continuousAt_pi.mp hQt k)) j)
      exact h1.congr (Eventually.of_forall fun u ↦
        (Matrix.absorbedGenerator_apply_of_notMem Q u hk j).symm)
  open scoped Matrix.Norms.Operator in
  let _ := Matrix.linftyOpTopologicalSpace S S ℝ
  have hcont_P := Matrix.continuousOn_markovEvolution ha_abs le_rfl (by linarith : 0 ≤ t + 1)
  have hcont_g : ContinuousAt g t := by
    have hcont_entry (k : S) : ContinuousAt
        (fun u ↦ Matrix.markovEvolution (Matrix.absorbedGenerator A Q) 0 u i₀ k) t :=
      (((continuous_apply_apply i₀ k).comp_continuousOn hcont_P).continuousWithinAt
        (x := t) ⟨ht.le, by linarith⟩).continuousAt (Icc_mem_nhds ht (by linarith))
    simp only [g, Matrix.mul_apply]
    exact tendsto_finsetSum Finset.univ fun k _ ↦ (hcont_entry k).mul (hcont_Q k)
  have hmeas_g : StronglyMeasurableAtFilter g (𝓝 t) :=
    ⟨Ioo 0 (t + 1), Ioo_mem_nhds ht (by linarith),
      (((intervalIntegrable_iff_integrableOn_Icc_of_le (by linarith : 0 ≤ t + 1)).mp
        hint_r).1).mono_measure (Measure.restrict_mono Ioo_subset_Icc_self le_rfl)⟩
  have hderiv := (hasDerivAt_const t ((1 : Matrix S S ℝ) i₀ j)).add
    (intervalIntegral.integral_hasDerivAt_right hint_t hmeas_g hcont_g)
  rw [zero_add] at hderiv
  refine hderiv.congr_of_eventuallyEq ?_
  filter_upwards [Ioi_mem_nhds ht] with s hs
  exact Matrix.markovEvolution_apply_eq_one_add_integral ha_abs le_rfl hs.le i₀ j

private lemma absorbed_exit_rate_sum_eq (A : Set S) [DecidablePred (· ∈ A)]
    (Q : ℝ → Matrix S S ℝ) (t : ℝ) (i₀ : S) :
    (∑ a ∈ Finset.univ.filter (· ∈ A),
      (Matrix.markovEvolution (Matrix.absorbedGenerator A Q) 0 t *
        Matrix.absorbedGenerator A Q t) i₀ a) =
      ∑ j ∈ Finset.univ.filter (· ∉ A), ∑ a ∈ Finset.univ.filter (· ∈ A),
        Matrix.markovEvolution (Matrix.absorbedGenerator A Q) 0 t i₀ j * Q t j a := by
  simp only [Matrix.mul_apply]; rw [Finset.sum_comm]
  calc ∑ j : S, ∑ a ∈ Finset.univ.filter (· ∈ A),
        Matrix.markovEvolution (Matrix.absorbedGenerator A Q) 0 t i₀ j *
          Matrix.absorbedGenerator A Q t j a
    _ = (∑ j ∈ Finset.univ.filter (· ∉ A), ∑ a ∈ Finset.univ.filter (· ∈ A),
          Matrix.markovEvolution (Matrix.absorbedGenerator A Q) 0 t i₀ j *
            Matrix.absorbedGenerator A Q t j a) +
        (∑ j ∈ Finset.univ.filter (· ∈ A), ∑ a ∈ Finset.univ.filter (· ∈ A),
          Matrix.markovEvolution (Matrix.absorbedGenerator A Q) 0 t i₀ j *
            Matrix.absorbedGenerator A Q t j a) := by
        rw [add_comm, Finset.sum_filter_add_sum_filter_not]
    _ = ∑ j ∈ Finset.univ.filter (· ∉ A), ∑ a ∈ Finset.univ.filter (· ∈ A),
          Matrix.markovEvolution (Matrix.absorbedGenerator A Q) 0 t i₀ j * Q t j a := by
        have hzero : ∑ j ∈ Finset.univ.filter (· ∈ A), ∑ a ∈ Finset.univ.filter (· ∈ A),
            Matrix.markovEvolution (Matrix.absorbedGenerator A Q) 0 t i₀ j *
              Matrix.absorbedGenerator A Q t j a = 0 :=
          Finset.sum_eq_zero fun j hj ↦ Finset.sum_eq_zero fun a _ ↦ by
            rw [Matrix.absorbedGenerator_apply_of_mem _ _ (Finset.mem_filter.mp hj).2, mul_zero]
        rw [hzero, add_zero]
        refine Finset.sum_congr rfl fun j hj ↦ Finset.sum_congr rfl fun a _ ↦ ?_
        rw [Matrix.absorbedGenerator_apply_of_notMem _ _ (Finset.mem_filter.mp hj).2]

/-- **Right-hand survival derivative** on `[t, ∞)` at any `t ≥ 0` where `Q` is continuous. -/
theorem hasDerivWithinAt_jumpChainMeasure_real_le_hittingAfter (A : Set S)
    [DecidablePred (· ∈ A)] {Q : ℝ → Matrix S S ℝ} (ha : Matrix.IsLocallyIntegrableGenerator Q)
    {Λ : ℝ} (hΛ : 0 < Λ) (hbdd : ∀ u ≥ 0, ∀ i, Matrix.departureRate (Q u) i ≤ Λ)
    {i₀ : S} (hi₀ : i₀ ∉ A) {t : ℝ} (ht : 0 ≤ t) (hQt : ContinuousAt Q t) :
    HasDerivWithinAt (fun s ↦ (jumpChainMeasure Λ).real
        {ω | ENNReal.ofReal s ≤
          Function.hittingAfter (fun r : ℝ≥0 ↦ inhomogeneousJumpChain Q Λ i₀ r ω) A 0})
      (-(∑ j ∈ Finset.univ.filter (· ∉ A), ∑ a ∈ Finset.univ.filter (· ∈ A),
        Matrix.markovEvolution (Matrix.absorbedGenerator A Q) 0 t i₀ j * Q t j a))
      (Ici t) t := by
  have hsum : HasDerivWithinAt (fun s ↦ 1 - ∑ a ∈ Finset.univ.filter (· ∈ A),
      Matrix.markovEvolution (Matrix.absorbedGenerator A Q) 0 s i₀ a)
      (-(∑ j ∈ Finset.univ.filter (· ∉ A), ∑ a ∈ Finset.univ.filter (· ∈ A),
        Matrix.markovEvolution (Matrix.absorbedGenerator A Q) 0 t i₀ j * Q t j a))
      (Ici t) t := by
    have hsum_d := HasDerivWithinAt.fun_sum (u := Finset.univ.filter (· ∈ A)) fun a _ ↦
      hasDerivWithinAt_markovEvolution_absorbedGenerator A ha ht hQt i₀ a
    have hd := (hasDerivWithinAt_const t (Ici t) (1 : ℝ)).sub hsum_d
    rw [zero_sub, absorbed_exit_rate_sum_eq] at hd; exact hd
  refine hsum.congr_of_eventuallyEq (Eventually.mono self_mem_nhdsWithin fun s hs ↦ ?_) ?_
  · exact jumpChainMeasure_real_le_hittingAfter A ha hΛ hbdd hi₀ (ht.trans hs)
  · exact jumpChainMeasure_real_le_hittingAfter A ha hΛ hbdd hi₀ ht

/-- **Two-sided survival derivative** at any `t > 0` where `Q` is continuous. -/
theorem hasDerivAt_jumpChainMeasure_real_le_hittingAfter (A : Set S) [DecidablePred (· ∈ A)]
    {Q : ℝ → Matrix S S ℝ} (ha : Matrix.IsLocallyIntegrableGenerator Q) {Λ : ℝ} (hΛ : 0 < Λ)
    (hbdd : ∀ u ≥ 0, ∀ i, Matrix.departureRate (Q u) i ≤ Λ) {i₀ : S} (hi₀ : i₀ ∉ A)
    {t : ℝ} (ht : 0 < t) (hQt : ContinuousAt Q t) :
    HasDerivAt (fun s ↦ (jumpChainMeasure Λ).real
        {ω | ENNReal.ofReal s ≤
          Function.hittingAfter (fun r : ℝ≥0 ↦ inhomogeneousJumpChain Q Λ i₀ r ω) A 0})
      (-(∑ j ∈ Finset.univ.filter (· ∉ A), ∑ a ∈ Finset.univ.filter (· ∈ A),
        Matrix.markovEvolution (Matrix.absorbedGenerator A Q) 0 t i₀ j * Q t j a)) t := by
  have hsum : HasDerivAt (fun s ↦ 1 - ∑ a ∈ Finset.univ.filter (· ∈ A),
      Matrix.markovEvolution (Matrix.absorbedGenerator A Q) 0 s i₀ a)
      (-(∑ j ∈ Finset.univ.filter (· ∉ A), ∑ a ∈ Finset.univ.filter (· ∈ A),
        Matrix.markovEvolution (Matrix.absorbedGenerator A Q) 0 t i₀ j * Q t j a)) t := by
    have hsum_d := HasDerivAt.fun_sum (u := Finset.univ.filter (· ∈ A)) fun a _ ↦
      hasDerivAt_markovEvolution_absorbedGenerator A ha ht hQt i₀ a
    have hd := (hasDerivAt_const t (1 : ℝ)).sub hsum_d
    rw [zero_sub, absorbed_exit_rate_sum_eq] at hd; exact hd
  refine hsum.congr_of_eventuallyEq ?_
  filter_upwards [Ioi_mem_nhds ht] with s hs
  exact jumpChainMeasure_real_le_hittingAfter A ha hΛ hbdd hi₀ hs.le

/-- **Right-hand conditional hazard rate** at any `t ≥ 0` where `Q` is continuous:
`Δ⁻¹ * P(τ_A ≤ t + Δ | τ_A ≥ t) → (∑_{j ∉ A} ∑_{a ∈ A} p_abs(t, j) Q(t)_{j, a}) / S_A(t)`
as `Δ → 0⁺`. -/
theorem tendsto_cond_hazard_hittingAfter (A : Set S) [DecidablePred (· ∈ A)]
    {Q : ℝ → Matrix S S ℝ} (ha : Matrix.IsLocallyIntegrableGenerator Q) {Λ : ℝ} (hΛ : 0 < Λ)
    (hbdd : ∀ u ≥ 0, ∀ i, Matrix.departureRate (Q u) i ≤ Λ) {i₀ : S} (hi₀ : i₀ ∉ A)
    {t : ℝ} (ht : 0 ≤ t) (hQt : ContinuousAt Q t) :
    Tendsto (fun Δ : ℝ ↦ Δ⁻¹ *
        ((jumpChainMeasure Λ)[
          {ω | Function.hittingAfter (fun r : ℝ≥0 ↦ inhomogeneousJumpChain Q Λ i₀ r ω) A 0 ≤
            ENNReal.ofReal (t + Δ)} |
          {ω | ENNReal.ofReal t ≤
            Function.hittingAfter (fun r : ℝ≥0 ↦ inhomogeneousJumpChain Q Λ i₀ r ω) A 0}]).toReal)
      (𝓝[>] (0 : ℝ))
      (𝓝 ((∑ j ∈ Finset.univ.filter (· ∉ A), ∑ a ∈ Finset.univ.filter (· ∈ A),
          Matrix.markovEvolution (Matrix.absorbedGenerator A Q) 0 t i₀ j * Q t j a) /
        (1 - ∑ a ∈ Finset.univ.filter (· ∈ A),
          Matrix.markovEvolution (Matrix.absorbedGenerator A Q) 0 t i₀ a))) := by
  let τ : JumpChainSample → ℝ≥0∞ :=
    fun ω ↦ Function.hittingAfter (fun r : ℝ≥0 ↦ inhomogeneousJumpChain Q Λ i₀ r ω) A 0
  let S_fun : ℝ → ℝ := fun s ↦ (jumpChainMeasure Λ).real {ω | ENNReal.ofReal s ≤ τ ω}
  have hS_eq : S_fun t = 1 - ∑ a ∈ Finset.univ.filter (· ∈ A),
      Matrix.markovEvolution (Matrix.absorbedGenerator A Q) 0 t i₀ a :=
    jumpChainMeasure_real_le_hittingAfter A ha hΛ hbdd hi₀ ht
  have hderiv :=
    hasDerivWithinAt_jumpChainMeasure_real_le_hittingAfter A ha hΛ hbdd hi₀ ht hQt
  have hslop := (hasDerivWithinAt_iff_tendsto_slope' self_notMem_Ioi).mp
    (hderiv.mono Ioi_subset_Ici_self)
  have hmap_add : Tendsto (fun Δ : ℝ ↦ t + Δ) (𝓝[>] (0 : ℝ)) (𝓝[>] t) := by
    rw [tendsto_nhdsWithin_iff]
    refine ⟨?_, Eventually.mono self_mem_nhdsWithin fun _ (hΔ : 0 < _) ↦
      lt_add_of_pos_right t hΔ⟩
    have hcont_add : Tendsto (fun Δ : ℝ ↦ t + Δ) (𝓝 (0 : ℝ)) (𝓝 (t + 0)) :=
      (continuousAt_const.add continuousAt_id).tendsto
    rw [add_zero] at hcont_add
    exact hcont_add.mono_left nhdsWithin_le_nhds
  have hslop_zero : Tendsto (fun Δ : ℝ ↦ Δ⁻¹ * (S_fun (t + Δ) - S_fun t)) (𝓝[>] 0)
      (𝓝 (-(∑ j ∈ Finset.univ.filter (· ∉ A), ∑ a ∈ Finset.univ.filter (· ∈ A),
        Matrix.markovEvolution (Matrix.absorbedGenerator A Q) 0 t i₀ j * Q t j a))) := by
    refine (hslop.comp hmap_add).congr' ?_
    filter_upwards [self_mem_nhdsWithin] with Δ _
    change slope (fun s ↦ (jumpChainMeasure Λ).real {ω | ENNReal.ofReal s ≤ τ ω}) t (t + Δ) = _
    rw [slope_def_field]; dsimp [S_fun]; rw [add_sub_cancel_left, div_eq_inv_mul]
  have hneg_div := (hslop_zero.neg).div_const (S_fun t)
  rw [neg_neg, hS_eq] at hneg_div
  refine hneg_div.congr' ?_
  filter_upwards [self_mem_nhdsWithin] with Δ (hΔ : 0 < Δ)
  have hmτ := measurable_hittingAfter_inhomogeneousJumpChain A ha.measurable Λ i₀
  have hSt_meas : MeasurableSet {ω | ENNReal.ofReal t ≤ τ ω} := hmτ measurableSet_Ici
  have hS_split : {ω | ENNReal.ofReal t ≤ τ ω} =
      ({ω | ENNReal.ofReal t ≤ τ ω} ∩ {ω | τ ω ≤ ENNReal.ofReal (t + Δ)}) ∪
        {ω | ENNReal.ofReal (t + Δ) < τ ω} := by
    ext ω; simp only [mem_union, mem_inter_iff, mem_ofPred_eq]
    refine ⟨fun hle ↦ (le_or_gt (τ ω) (ENNReal.ofReal (t + Δ))).imp (⟨hle, ·⟩) id, ?_⟩
    rintro (⟨h1, _⟩ | h2)
    · exact h1
    · exact (ENNReal.ofReal_le_ofReal (by linarith)).trans h2.le
  have hdisj : Disjoint ({ω | ENNReal.ofReal t ≤ τ ω} ∩ {ω | τ ω ≤ ENNReal.ofReal (t + Δ)})
      {ω | ENNReal.ofReal (t + Δ) < τ ω} :=
    Set.disjoint_left.mpr fun ω h1 h2 ↦
      not_lt.mpr (mem_ofPred_eq.mp h1.2) (mem_ofPred_eq.mp h2)
  have hadd := measureReal_union (μ := jumpChainMeasure Λ) hdisj (hmτ measurableSet_Ioi)
    (measure_ne_top _ _) (measure_ne_top _ _)
  rw [← hS_split] at hadd
  have h_sub : (jumpChainMeasure Λ).real
      ({ω | ENNReal.ofReal t ≤ τ ω} ∩ {ω | τ ω ≤ ENNReal.ofReal (t + Δ)}) =
      S_fun t - S_fun (t + Δ) := by
    have hlt_eq :=
      jumpChainMeasure_real_lt_hittingAfter A ha hΛ hbdd hi₀ (by linarith : 0 ≤ t + Δ)
    have hle_eq :=
      jumpChainMeasure_real_le_hittingAfter A ha hΛ hbdd hi₀ (by linarith : 0 ≤ t + Δ)
    have h2_eq : (jumpChainMeasure Λ).real {ω | ENNReal.ofReal (t + Δ) < τ ω} = S_fun (t + Δ) := by
      dsimp [S_fun]; rw [hlt_eq, hle_eq]
    linarith
  rw [ProbabilityTheory.cond_apply hSt_meas, ENNReal.toReal_mul, ENNReal.toReal_inv,
    ← measureReal_def, ← measureReal_def]
  change -(Δ⁻¹ * (S_fun (t + Δ) - (1 - ∑ a ∈ Finset.univ.filter (· ∈ A),
      Matrix.markovEvolution (Matrix.absorbedGenerator A Q) 0 t i₀ a))) /
      (1 - ∑ a ∈ Finset.univ.filter (· ∈ A),
        Matrix.markovEvolution (Matrix.absorbedGenerator A Q) 0 t i₀ a) =
    Δ⁻¹ * ((S_fun t)⁻¹ * (jumpChainMeasure Λ).real
      ({ω | ENNReal.ofReal t ≤ τ ω} ∩ {ω | τ ω ≤ ENNReal.ofReal (t + Δ)}))
  rw [h_sub, hS_eq]; ring

/-- `Measure.real` form of the right-hand conditional hazard limit at `t ≥ 0`. -/
theorem tendsto_cond_toReal_hazard_hittingAfter (A : Set S) [DecidablePred (· ∈ A)]
    {Q : ℝ → Matrix S S ℝ} (ha : Matrix.IsLocallyIntegrableGenerator Q) {Λ : ℝ} (hΛ : 0 < Λ)
    (hbdd : ∀ u ≥ 0, ∀ i, Matrix.departureRate (Q u) i ≤ Λ) {i₀ : S} (hi₀ : i₀ ∉ A)
    {t : ℝ} (ht : 0 ≤ t) (hQt : ContinuousAt Q t) :
    Tendsto (fun Δ : ℝ ↦ Δ⁻¹ *
        ((jumpChainMeasure Λ)[|{ω | ENNReal.ofReal t ≤
            Function.hittingAfter (fun r : ℝ≥0 ↦ inhomogeneousJumpChain Q Λ i₀ r ω) A 0}]).real
          {ω | Function.hittingAfter (fun r : ℝ≥0 ↦ inhomogeneousJumpChain Q Λ i₀ r ω) A 0 ≤
            ENNReal.ofReal (t + Δ)})
      (𝓝[>] (0 : ℝ))
      (𝓝 ((∑ j ∈ Finset.univ.filter (· ∉ A), ∑ a ∈ Finset.univ.filter (· ∈ A),
          Matrix.markovEvolution (Matrix.absorbedGenerator A Q) 0 t i₀ j * Q t j a) /
        (1 - ∑ a ∈ Finset.univ.filter (· ∈ A),
          Matrix.markovEvolution (Matrix.absorbedGenerator A Q) 0 t i₀ a))) :=
  tendsto_cond_hazard_hittingAfter A ha hΛ hbdd hi₀ ht hQt

end SurvivalDerivAndHazard

/-! ### 4. Concrete two-state absorption and sharpness witnesses -/

section Witnesses

/-- Constant two-state generator jumping `false → true` at unit rate and absorbed at `true`. -/
@[expose]
def boolAbsorbingGenerator (_t : ℝ) : Matrix Bool Bool ℝ :=
  Matrix.of fun i j ↦
    match i, j with
    | false, false => -1
    | false, true => 1
    | true, _ => 0

theorem isLocallyIntegrableGenerator_boolAbsorbingGenerator :
    Matrix.IsLocallyIntegrableGenerator boolAbsorbingGenerator := by
  refine Matrix.isLocallyIntegrableGenerator_const ?_
  change (Matrix.of fun i j : Bool ↦ match i, j with
    | false, false => (-1 : ℝ) | false, true => 1 | true, _ => 0).IsMarkovGenerator
  rw [Matrix.isMarkovGenerator_iff]
  refine ⟨Matrix.isMetzler_iff.mpr fun i j hij ↦ ?_, fun i ↦ ?_⟩
  · cases i <;> cases j <;> simp at hij ⊢
  · cases i <;> simp

private lemma departureRate_boolAbsorbingGenerator_le (u : ℝ) (_hu : u ≥ 0) (i : Bool) :
    Matrix.departureRate (boolAbsorbingGenerator u) i ≤ 1 := by
  cases i <;> simp [Matrix.departureRate_def, boolAbsorbingGenerator]

private lemma absorbedGenerator_boolAbsorbingGenerator :
    Matrix.absorbedGenerator ({true} : Set Bool) boolAbsorbingGenerator =
      boolAbsorbingGenerator := by
  ext u i j; cases i <;> cases j <;> simp [Matrix.absorbedGenerator_apply, boolAbsorbingGenerator]

private lemma markovEvolution_boolAbsorbingGenerator {t : ℝ} (ht : 0 ≤ t) :
    Matrix.markovEvolution boolAbsorbingGenerator 0 t false true = 1 - Real.exp (-t) := by
  let Y : ℝ → Matrix Bool Bool ℝ := fun u ↦ Matrix.of fun i j ↦
    match i, j with
    | false, false => Real.exp (-u)
    | false, true => 1 - Real.exp (-u)
    | true, false => 0
    | true, true => 1
  open scoped Matrix.Norms.Operator in
  let _ := Matrix.linftyOpTopologicalSpace Bool Bool ℝ
  have hY_cont : ContinuousOn Y (Icc 0 t) := by
    rw [continuousOn_iff_continuous_domRestrict]
    refine continuous_matrix fun i j ↦ ?_
    cases i <;> cases j
    · exact ((Real.continuous_exp.comp continuous_neg).continuousOn).domRestrict
    · exact ((continuous_const.sub
        (Real.continuous_exp.comp continuous_neg)).continuousOn).domRestrict
    · exact continuous_const
    · exact continuous_const
  have hY_sol : ∀ s ∈ Icc 0 t, Y s = 1 + ∫ u in (0 : ℝ)..s, Y u * boolAbsorbingGenerator u := by
    intro s _
    have hYQ_cont : Continuous fun u ↦ Y u * boolAbsorbingGenerator u := by
      refine continuous_matrix fun i j ↦ ?_
      cases i <;> cases j <;> simp only [Matrix.mul_apply, Fintype.sum_bool, Y,
        boolAbsorbingGenerator, Matrix.of_apply, mul_neg, mul_one, mul_zero, add_zero, zero_add]
      · exact (Real.continuous_exp.comp continuous_neg).neg
      · exact Real.continuous_exp.comp continuous_neg
      · exact continuous_const
      · exact continuous_const
    let entryCLM (i j : Bool) : Matrix Bool Bool ℝ →L[ℝ] ℝ :=
      { toFun := fun M ↦ M i j, map_add' := fun _ _ ↦ rfl, map_smul' := fun _ _ ↦ rfl,
        cont := continuous_apply_apply i j }
    ext i j
    have hcomm := (entryCLM i j).intervalIntegral_comp_comm
      (hYQ_cont.intervalIntegrable (μ := volume) 0 s)
    change Y s i j = (1 : Matrix Bool Bool ℝ) i j +
      (entryCLM i j) (∫ u in (0 : ℝ)..s, Y u * boolAbsorbingGenerator u)
    rw [← hcomm]
    change Y s i j = (1 : Matrix Bool Bool ℝ) i j +
      ∫ u in (0 : ℝ)..s, (Y u * boolAbsorbingGenerator u) i j
    have hderiv (u : ℝ) :
        HasDerivAt (fun r ↦ Y r i j) ((Y u * boolAbsorbingGenerator u) i j) u := by
      cases i <;> cases j
      · simpa [Y, boolAbsorbingGenerator, Matrix.mul_apply, Fintype.sum_bool] using
          ((hasDerivAt_id u).neg.exp).congr_deriv (by simp)
      · have hd : HasDerivAt (fun r : ℝ ↦ (1 : ℝ) - Real.exp (-r)) (Real.exp (-u)) u :=
          ((hasDerivAt_const u (1 : ℝ)).sub ((hasDerivAt_id u).neg.exp)).congr_deriv (by simp)
        simpa [Y, boolAbsorbingGenerator, Matrix.mul_apply, Fintype.sum_bool] using hd
      · simpa [Y, boolAbsorbingGenerator, Matrix.mul_apply, Fintype.sum_bool] using
          hasDerivAt_const u (0 : ℝ)
      · simpa [Y, boolAbsorbingGenerator, Matrix.mul_apply, Fintype.sum_bool] using
          hasDerivAt_const u (1 : ℝ)
    have hftc := intervalIntegral.integral_eq_sub_of_hasDerivAt (fun u _ ↦ hderiv u)
      (((continuous_apply_apply i j).comp hYQ_cont).intervalIntegrable 0 s)
    have hy0 : Y 0 i j = (1 : Matrix Bool Bool ℝ) i j := by cases i <;> cases j <;> simp [Y]
    linarith
  have heq := Matrix.eqOn_markovEvolution_of_eq_integral
    isLocallyIntegrableGenerator_boolAbsorbingGenerator le_rfl ht hY_cont hY_sol ⟨ht, le_rfl⟩
  simpa [Y] using (congrArg (fun M : Matrix Bool Bool ℝ ↦ M false true) heq).symm

/-- Exact unit-rate exponential survival on `Bool` for `boolAbsorbingGenerator`. -/
theorem survival_boolAbsorbingGenerator {t : ℝ} (ht : 0 ≤ t) :
    (jumpChainMeasure 1).real
        {ω | ENNReal.ofReal t ≤
          Function.hittingAfter
            (fun r : ℝ≥0 ↦ inhomogeneousJumpChain boolAbsorbingGenerator 1 false r ω)
            ({true} : Set Bool) 0} =
      Real.exp (-t) := by
  rw [jumpChainMeasure_real_le_hittingAfter ({true} : Set Bool)
      isLocallyIntegrableGenerator_boolAbsorbingGenerator zero_lt_one
      departureRate_boolAbsorbingGenerator_le (by simp) ht,
    absorbedGenerator_boolAbsorbingGenerator]
  have hfilter : (Finset.univ.filter (· ∈ ({true} : Set Bool))) = {true} := by ext b; simp
  rw [hfilter, Finset.sum_singleton, markovEvolution_boolAbsorbingGenerator ht]; ring

/-- Exact unit mean hitting time for `boolAbsorbingGenerator` starting from `false`. -/
theorem mean_hittingTime_boolAbsorbingGenerator :
    (∫⁻ ω, Function.hittingAfter
      (fun r : ℝ≥0 ↦ inhomogeneousJumpChain boolAbsorbingGenerator 1 false r ω)
      ({true} : Set Bool) 0 ∂jumpChainMeasure 1).toReal = 1 := by
  have hsurv (t : ℝ) (ht : 0 ≤ t) :
      1 - ∑ a ∈ Finset.univ.filter (· ∈ ({true} : Set Bool)),
        Matrix.markovEvolution (Matrix.absorbedGenerator ({true} : Set Bool)
          boolAbsorbingGenerator) 0 t false a = Real.exp (-t) := by
    have hfilter : (Finset.univ.filter (· ∈ ({true} : Set Bool))) = {true} := by ext b; simp
    rw [absorbedGenerator_boolAbsorbingGenerator, hfilter, Finset.sum_singleton,
      markovEvolution_boolAbsorbingGenerator ht]; ring
  have hint : IntegrableOn (fun t ↦ 1 - ∑ a ∈ Finset.univ.filter (· ∈ ({true} : Set Bool)),
      Matrix.markovEvolution (Matrix.absorbedGenerator ({true} : Set Bool)
        boolAbsorbingGenerator) 0 t false a) (Ioi 0) :=
    (integrableOn_exp_neg_Ioi 0).congr_fun (fun t ht ↦ (hsurv t ht.le).symm) measurableSet_Ioi
  rw [toReal_lintegral_hittingAfter_eq_setIntegral ({true} : Set Bool)
      isLocallyIntegrableGenerator_boolAbsorbingGenerator zero_lt_one
      departureRate_boolAbsorbingGenerator_le (by simp) hint,
    setIntegral_congr_fun measurableSet_Ioi fun t ht ↦ hsurv t ht.le, integral_exp_neg_Ioi_zero]

/-- Constant unit right-hand hazard rate for `boolAbsorbingGenerator` at every `t ≥ 0`. -/
theorem tendsto_hazard_boolAbsorbingGenerator {t : ℝ} (ht : 0 ≤ t) :
    Tendsto (fun Δ : ℝ ↦ Δ⁻¹ *
        ((jumpChainMeasure 1)[
          {ω | Function.hittingAfter
              (fun r : ℝ≥0 ↦ inhomogeneousJumpChain boolAbsorbingGenerator 1 false r ω)
              ({true} : Set Bool) 0 ≤ ENNReal.ofReal (t + Δ)} |
          {ω | ENNReal.ofReal t ≤
            Function.hittingAfter
              (fun r : ℝ≥0 ↦ inhomogeneousJumpChain boolAbsorbingGenerator 1 false r ω)
              ({true} : Set Bool) 0}]).toReal)
      (𝓝[>] (0 : ℝ)) (𝓝 1) := by
  have hcont : ContinuousAt boolAbsorbingGenerator t :=
    continuousAt_const (y := boolAbsorbingGenerator t)
  have hlim := tendsto_cond_hazard_hittingAfter ({true} : Set Bool)
    isLocallyIntegrableGenerator_boolAbsorbingGenerator zero_lt_one
    departureRate_boolAbsorbingGenerator_le (by simp : (false : Bool) ∉ ({true} : Set Bool))
    ht hcont
  have hval : (∑ j ∈ Finset.univ.filter (· ∉ ({true} : Set Bool)),
      ∑ a ∈ Finset.univ.filter (· ∈ ({true} : Set Bool)),
        Matrix.markovEvolution (Matrix.absorbedGenerator ({true} : Set Bool)
          boolAbsorbingGenerator) 0 t false j * boolAbsorbingGenerator t j a) /
      (1 - ∑ a ∈ Finset.univ.filter (· ∈ ({true} : Set Bool)),
        Matrix.markovEvolution (Matrix.absorbedGenerator ({true} : Set Bool)
          boolAbsorbingGenerator) 0 t false a) = 1 := by
    have hf1 : Finset.univ.filter (· ∉ ({true} : Set Bool)) = {false} := by
      ext b; cases b <;> simp
    have hf2 : Finset.univ.filter (· ∈ ({true} : Set Bool)) = {true} := by
      ext b; cases b <;> simp
    have hdiag : Matrix.markovEvolution boolAbsorbingGenerator 0 t false false = Real.exp (-t) := by
      have hsum := (Matrix.isStochasticMatrix_markovEvolution
        isLocallyIntegrableGenerator_boolAbsorbingGenerator le_rfl ht).row_sum false
      rw [Fintype.sum_bool, markovEvolution_boolAbsorbingGenerator ht] at hsum; linarith
    rw [absorbedGenerator_boolAbsorbingGenerator, hf1, hf2, Finset.sum_singleton,
      Finset.sum_singleton, Finset.sum_singleton]
    rw [markovEvolution_boolAbsorbingGenerator ht, hdiag]
    have hq : boolAbsorbingGenerator t false true = 1 := rfl
    rw [hq, mul_one, show 1 - (1 - Real.exp (-t)) = Real.exp (-t) by ring]
    exact div_self (Real.exp_pos _).ne'
  rw [hval] at hlim; exact hlim

/-- Negative sharpness witness: a matrix with zero row sums whose non-target row has a negative
off-diagonal entry does not become a Markov generator under `Matrix.absorbedGenerator`. -/
theorem not_isMarkovGenerator_absorbedGenerator_badBool :
    let M : ℝ → Matrix Bool Bool ℝ := fun _ ↦ Matrix.of fun i j ↦
      match i, j with
      | false, false => 1
      | false, true => -1
      | true, _ => 0
    (∀ t i, ∑ j, M t i j = 0) ∧
      ¬ (Matrix.absorbedGenerator ({true} : Set Bool) M 0).IsMarkovGenerator := by
  intro M
  refine ⟨fun t i ↦ by cases i <;> simp [M], fun h ↦ ?_⟩
  have hnonneg := h.offDiag (show (false : Bool) ≠ true by decide)
  have hval : Matrix.absorbedGenerator ({true} : Set Bool) M 0 false true = -1 := by
    simp [Matrix.absorbedGenerator_apply, M]
  linarith

end Witnesses

end ProbabilityTheory

