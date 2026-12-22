module

public import PaperLib.Probability.MarkovProcess.RateEvolution
public import Mathlib.MeasureTheory.Constructions.UnitInterval
public import TauCeti.Probability.Renewal.Exponential.Basic

import PaperLib.Analysis.ODE.Caratheodory
import Mathlib.Analysis.Normed.Group.FunctionSeries
import Mathlib.Analysis.SpecialFunctions.ExpDeriv
import Mathlib.MeasureTheory.Integral.DominatedConvergence
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
import Mathlib.MeasureTheory.Integral.IntervalIntegral.LebesgueDifferentiationThm
import TauCeti.Analysis.Matrix.Normed
import TauCeti.MeasureTheory.Function.AbsolutelyContinuous.Comp
import TauCeti.MeasureTheory.Integral.IntervalIntegral.AbsolutelyContinuousFun
import TauCeti.Probability.Independence.InfinitePi

/-!
# Canonical Poisson-Uniformized Jump Chain Construction

Sample space `ProbabilityTheory.JumpChainSample`, canonical product probability measure
`ProbabilityTheory.jumpChainMeasure`, inter-arrival gaps `ProbabilityTheory.jumpGap`, measurable
one-step row selector `ProbabilityTheory.selectFromRow`, discrete post-jump states
`ProbabilityTheory.jumpChainStep`, and continuous-time uniformized trajectory
`ProbabilityTheory.inhomogeneousJumpChain` along with pathwise regularity and measurability.

## Main declarations

* `Matrix.absorbedGenerator`, `Matrix.absorbedGenerator_def`, `Matrix.absorbedGenerator_apply`,
  `Matrix.absorbedGenerator_apply_of_mem`, `Matrix.absorbedGenerator_apply_of_notMem`,
  `Matrix.measurable_absorbedGenerator`, `Matrix.isMarkovGenerator_absorbedGenerator`,
  `Matrix.departureRate_absorbedGenerator`, `Matrix.departureRate_absorbedGenerator_le`,
  `Matrix.totalOffDiagRate_absorbedGenerator_le`,
  `Matrix.IsLocallyIntegrableGenerator.absorbedGenerator`.
* `ProbabilityTheory.JumpChainSample`, `ProbabilityTheory.jumpChainMeasure`,
  `ProbabilityTheory.instIsProbabilityMeasureJumpChainMeasure`, `ProbabilityTheory.jumpGap`,
  `ProbabilityTheory.jumpGap_pos`, `ProbabilityTheory.strictMono_arrival_jumpGap`,
  `ProbabilityTheory.measurable_jumpGap`, `ProbabilityTheory.iIndepFun_jumpGap`,
  `ProbabilityTheory.hasLaw_jumpGap`, `ProbabilityTheory.ae_tendsto_arrival_jumpGap`,
  `ProbabilityTheory.selectFromRow`, `ProbabilityTheory.selectFromRow_of_dirac`,
  `ProbabilityTheory.volume_real_selectFromRow_eq`,
  `ProbabilityTheory.measurableSet_selectFromRow_eq`, `ProbabilityTheory.measurable_selectFromRow`,
  `ProbabilityTheory.jumpChainStep`, `ProbabilityTheory.inhomogeneousJumpChain`,
  `ProbabilityTheory.inhomogeneousJumpChain_of_nonpos`,
  `ProbabilityTheory.measurable_inhomogeneousJumpChain`,
  `ProbabilityTheory.exists_Ico_inhomogeneousJumpChain_eq`.

## References

* Bernd Heidergott, Frank den Hollander, Ines Lindner, Azadeh Parvaneh, *Optimal Structure of
  Signal Networks for Efficient Information Aggregation*, arXiv:2505.21350 (2025) (source
  licensed under CC BY 4.0).
-/

@[expose] public section

open Filter MeasureTheory Set
open scoped ENNReal Matrix NNReal Topology unitInterval

/-! ### 1. Absorbed time-inhomogeneous Markov generators -/

namespace Matrix

section AbsorbedBasic
variable {S : Type*}

/-- The `A`-absorbed matrix family obtained from `Q : ℝ → Matrix S S ℝ` by zeroing out every row
`i ∈ A` and keeping every row `i ∉ A` unchanged. -/
def absorbedGenerator (A : Set S) [DecidablePred (· ∈ A)]
    (Q : ℝ → Matrix S S ℝ) (t : ℝ) : Matrix S S ℝ :=
  Matrix.of fun i j ↦ if i ∈ A then 0 else Q t i j

theorem absorbedGenerator_def (A : Set S) [DecidablePred (· ∈ A)]
    (Q : ℝ → Matrix S S ℝ) (t : ℝ) :
    absorbedGenerator A Q t = Matrix.of fun i j ↦ if i ∈ A then 0 else Q t i j := rfl

@[simp, grind =] theorem absorbedGenerator_apply (A : Set S) [DecidablePred (· ∈ A)]
    (Q : ℝ → Matrix S S ℝ) (t : ℝ) (i j : S) :
    absorbedGenerator A Q t i j = if i ∈ A then 0 else Q t i j := rfl

/-- At any absorbing state `i ∈ A`, every entry in row `i` of `absorbedGenerator A Q t` vanishes. -/
theorem absorbedGenerator_apply_of_mem {A : Set S} [DecidablePred (· ∈ A)]
    (Q : ℝ → Matrix S S ℝ) (t : ℝ) {i : S} (hi : i ∈ A) (j : S) :
    absorbedGenerator A Q t i j = 0 := by simp [hi]

/-- Outside `A`, row `i` of `absorbedGenerator A Q t` agrees with row `i` of `Q t`. -/
theorem absorbedGenerator_apply_of_notMem {A : Set S} [DecidablePred (· ∈ A)]
    (Q : ℝ → Matrix S S ℝ) (t : ℝ) {i : S} (hi : i ∉ A) (j : S) :
    absorbedGenerator A Q t i j = Q t i j := by simp [hi]

/-- Measurability of `Q` transfers to `absorbedGenerator A Q`. -/
theorem measurable_absorbedGenerator (A : Set S) [DecidablePred (· ∈ A)]
    {Q : ℝ → Matrix S S ℝ} (hQ : Measurable Q) : Measurable (absorbedGenerator A Q) := by
  refine Measurable.of_eval_matrix _ fun i _ ↦ ?_
  by_cases hi : i ∈ A <;> [simp [hi]; simpa [hi] using hQ.eval_matrix]

end AbsorbedBasic

section AbsorbedFintype
variable {S : Type*} [Fintype S]

/-- Absorbing a Markov generator `Q t` on `A` preserves `Matrix.IsMarkovGenerator`. -/
theorem isMarkovGenerator_absorbedGenerator (A : Set S) [DecidablePred (· ∈ A)]
    {Q : ℝ → Matrix S S ℝ} {t : ℝ} (hQ : (Q t).IsMarkovGenerator) :
    (absorbedGenerator A Q t).IsMarkovGenerator := by
  rw [isMarkovGenerator_iff]; refine ⟨isMetzler_iff.mpr fun i j hij ↦ ?_, fun i ↦ ?_⟩
  · by_cases hi : i ∈ A <;> [simp [hi]; simpa [hi] using hQ.offDiag hij]
  · by_cases hi : i ∈ A <;> [simp [hi]; simpa [hi] using hQ.row_sum i]

variable [DecidableEq S]

/-- Exact departure rate of `absorbedGenerator A Q t` at state `i`. -/
theorem departureRate_absorbedGenerator (A : Set S) [DecidablePred (· ∈ A)]
    (Q : ℝ → Matrix S S ℝ) (t : ℝ) (i : S) :
    departureRate (absorbedGenerator A Q t) i = if i ∈ A then 0 else departureRate (Q t) i := by
  by_cases hi : i ∈ A <;> simp [departureRate_def, hi]

/-- When `Q t` is Metzler, absorbing on `A` does not increase any state's departure rate. -/
theorem departureRate_absorbedGenerator_le (A : Set S) [DecidablePred (· ∈ A)]
    {Q : ℝ → Matrix S S ℝ} {t : ℝ} (hQ : (Q t).IsMetzler) (i : S) :
    departureRate (absorbedGenerator A Q t) i ≤ departureRate (Q t) i := by
  rw [departureRate_absorbedGenerator]; split_ifs
  · exact departureRate_nonneg hQ i
  · exact le_rfl

/-- When `Q t` is Metzler, absorbing on `A` does not increase `totalOffDiagRate`. -/
theorem totalOffDiagRate_absorbedGenerator_le (A : Set S) [DecidablePred (· ∈ A)]
    {Q : ℝ → Matrix S S ℝ} {t : ℝ} (hQ : (Q t).IsMetzler) :
    totalOffDiagRate (absorbedGenerator A Q t) ≤ totalOffDiagRate (Q t) := by
  simp only [totalOffDiagRate_eq_sum_departureRate]
  exact Finset.sum_le_sum fun i _ ↦ departureRate_absorbedGenerator_le A hQ i

/-- Locally integrable time-dependent Markov generators are closed under absorption on `A`. -/
theorem IsLocallyIntegrableGenerator.absorbedGenerator {Q : ℝ → Matrix S S ℝ}
    (ha : IsLocallyIntegrableGenerator Q) (A : Set S) [DecidablePred (· ∈ A)] :
    IsLocallyIntegrableGenerator (Matrix.absorbedGenerator A Q) := by
  have hm := measurable_absorbedGenerator A ha.measurable
  refine ⟨hm, fun t ht ↦ isMarkovGenerator_absorbedGenerator A (ha.isMarkovGenerator ht),
    fun T hT ↦ (ha.integrableOn_totalOffDiagRate hT).mono'
      (Finset.measurable_sum _ fun _ _ ↦ Finset.measurable_sum _ fun _ _ ↦
        hm.eval_matrix).aestronglyMeasurable ?_⟩
  filter_upwards [ae_restrict_mem measurableSet_Icc] with t ht
  have hQt := ha.isMarkovGenerator ht.1
  rw [Real.norm_eq_abs, abs_of_nonneg (totalOffDiagRate_nonneg
    (isMarkovGenerator_absorbedGenerator A hQt).isMetzler)]
  exact totalOffDiagRate_absorbedGenerator_le A hQt.isMetzler

end AbsorbedFintype
end Matrix

/-! ### 2. Canonical Poisson-uniformized jump chain -/

namespace ProbabilityTheory

/-- Canonical sample space `(ℕ → ℝ) × (ℕ → unitInterval)` carrying independent exponential clock
increments and uniform `[0, 1]` jump selectors. -/
abbrev JumpChainSample : Type := (ℕ → ℝ) × (ℕ → unitInterval)

/-- Independent exponential clock sequence measure on `ℕ → ℝ` with clamped positive rate. -/
noncomputable def jumpClockMeasure (Λ : ℝ) : Measure (ℕ → ℝ) :=
  Measure.infinitePi fun _ : ℕ ↦ expMeasure (if 0 < Λ then Λ else 1)

/-- Independent uniform `[0, 1]` jump-selector sequence measure on `ℕ → unitInterval`. -/
noncomputable def jumpUnifSeqMeasure : Measure (ℕ → unitInterval) :=
  Measure.infinitePi fun _ : ℕ ↦ (volume : Measure unitInterval)

private lemma clampedRate_pos (Λ : ℝ) : 0 < (if 0 < Λ then Λ else 1) := by
  split_ifs with h <;> [exact h; exact zero_lt_one]

local instance instIsProbabilityMeasureExpClamped (Λ : ℝ) :
    IsProbabilityMeasure (expMeasure (if 0 < Λ then Λ else 1)) :=
  isProbabilityMeasure_expMeasure (clampedRate_pos Λ)

instance instIsProbabilityMeasureJumpClockMeasure (Λ : ℝ) :
    IsProbabilityMeasure (jumpClockMeasure Λ) := by unfold jumpClockMeasure; infer_instance

instance instIsProbabilityMeasureJumpUnifSeqMeasure :
    IsProbabilityMeasure jumpUnifSeqMeasure := by unfold jumpUnifSeqMeasure; infer_instance

/-- Canonical product probability measure on `JumpChainSample` with exponential clock rate `Λ`
(clamped to rate `1` when `Λ ≤ 0` so `jumpChainMeasure Λ` is unconditionally a probability
measure). -/
noncomputable def jumpChainMeasure (Λ : ℝ) : Measure JumpChainSample :=
  (Measure.infinitePi fun _ : ℕ ↦ expMeasure (if 0 < Λ then Λ else 1)).prod
    (Measure.infinitePi fun _ : ℕ ↦ (volume : Measure unitInterval))

theorem jumpChainMeasure_def (Λ : ℝ) :
    jumpChainMeasure Λ =
      (Measure.infinitePi fun _ : ℕ ↦ expMeasure (if 0 < Λ then Λ else 1)).prod
        (Measure.infinitePi fun _ : ℕ ↦ (volume : Measure unitInterval)) := rfl

theorem jumpChainMeasure_eq_prod (Λ : ℝ) :
    jumpChainMeasure Λ = (jumpClockMeasure Λ).prod jumpUnifSeqMeasure := rfl

/-- Unconditional probability-measure instance for `jumpChainMeasure Λ`. -/
instance instIsProbabilityMeasureJumpChainMeasure (Λ : ℝ) :
    IsProbabilityMeasure (jumpChainMeasure Λ) := by
  rw [jumpChainMeasure_eq_prod]; infer_instance

/-- When `0 < Λ`, `jumpChainMeasure Λ` uses `expMeasure Λ` without clamping. -/
theorem jumpChainMeasure_of_pos {Λ : ℝ} (hΛ : 0 < Λ) :
    jumpChainMeasure Λ =
      (Measure.infinitePi fun _ : ℕ ↦ expMeasure Λ).prod
        (Measure.infinitePi fun _ : ℕ ↦ (volume : Measure unitInterval)) := by
  simp [jumpChainMeasure_def, hΛ]

/-- Strictly positive `r`-th inter-arrival gap on `JumpChainSample`, equal to `ω.1 r` when
`0 < ω.1 r` and `1` otherwise. -/
noncomputable def jumpGap (r : ℕ) (ω : JumpChainSample) : ℝ≥0 :=
  if 0 < ω.1 r then Real.toNNReal (ω.1 r) else 1

theorem jumpGap_def (r : ℕ) (ω : JumpChainSample) :
    jumpGap r ω = if 0 < ω.1 r then Real.toNNReal (ω.1 r) else 1 := rfl

/-- Clock-coordinate `r`-th inter-arrival gap on `ℕ → ℝ`. -/
noncomputable def clockGap (r : ℕ) (ξ : ℕ → ℝ) : ℝ≥0 :=
  if 0 < ξ r then Real.toNNReal (ξ r) else 1

theorem clockGap_def (r : ℕ) (ξ : ℕ → ℝ) :
    clockGap r ξ = if 0 < ξ r then Real.toNNReal (ξ r) else 1 := rfl

/-- Every inter-arrival gap `jumpGap r ω` is strictly positive on every sample point `ω`. -/
theorem jumpGap_pos (r : ℕ) (ω : JumpChainSample) : 0 < jumpGap r ω := by
  rw [jumpGap_def]; split_ifs with h <;> [exact Real.toNNReal_pos.mpr h; exact zero_lt_one]

/-- Pointwise strict monotonicity of the arrival epochs `m ↦ arrival jumpGap m ω` for every `ω`. -/
theorem strictMono_arrival_jumpGap (ω : JumpChainSample) :
    StrictMono fun m ↦ TauCeti.Probability.arrival jumpGap m ω :=
  strictMono_nat_of_lt_succ fun m ↦ by
    simpa [TauCeti.Probability.arrival_succ] using jumpGap_pos m ω

@[fun_prop] theorem measurable_clockGap (r : ℕ) : Measurable (clockGap r) := by
  unfold clockGap
  exact Measurable.ite (measurableSet_lt measurable_const (measurable_pi_apply r))
    (measurable_pi_apply r).real_toNNReal measurable_const

/-- Measurability of the `r`-th inter-arrival gap `jumpGap r`. -/
@[fun_prop] theorem measurable_jumpGap (r : ℕ) : Measurable (jumpGap r) :=
  (measurable_clockGap r).comp measurable_fst

theorem iIndepFun_clockGap (Λ : ℝ) : iIndepFun clockGap (jumpClockMeasure Λ) :=
  iIndepFun_infinitePi
    (X := fun _ (x : ℝ) ↦ if 0 < x then Real.toNNReal x else (1 : ℝ≥0))
    fun _ ↦ Measurable.ite (measurableSet_lt measurable_const measurable_id)
      measurable_real_toNNReal measurable_const

private lemma jumpChainMeasure_map_fst (Λ : ℝ) :
    (jumpChainMeasure Λ).map Prod.fst = jumpClockMeasure Λ := by
  rw [jumpChainMeasure_eq_prod]; exact Measure.fst_prod

/-- Mutual independence of the inter-arrival gaps `(jumpGap r)_{r : ℕ}` under `jumpChainMeasure Λ`.
-/
theorem iIndepFun_jumpGap (Λ : ℝ) : iIndepFun jumpGap (jumpChainMeasure Λ) := by
  rw [iIndepFun_iff_map_fun_eq_infinitePi_map measurable_jumpGap]
  have hm_clock : Measurable fun (ξ : ℕ → ℝ) r ↦ clockGap r ξ :=
    measurable_pi_iff.mpr measurable_clockGap
  rw [show (fun ω r ↦ jumpGap r ω) = (fun ξ r ↦ clockGap r ξ) ∘ Prod.fst from rfl,
    ← Measure.map_map hm_clock measurable_fst, jumpChainMeasure_map_fst,
    (iIndepFun_iff_map_fun_eq_infinitePi_map measurable_clockGap).mp (iIndepFun_clockGap Λ)]
  congr 1; funext r
  rw [show jumpGap r = clockGap r ∘ Prod.fst from rfl,
    ← Measure.map_map (measurable_clockGap r) measurable_fst, jumpChainMeasure_map_fst]

theorem hasLaw_clockGap {Λ : ℝ} (hΛ : 0 < Λ) (r : ℕ) :
    HasLaw (fun ξ ↦ (clockGap r ξ : ℝ)) (expMeasure (Real.toNNReal Λ)) (jumpClockMeasure Λ) := by
  have heval : HasLaw (fun ξ : ℕ → ℝ ↦ ξ r) (expMeasure Λ) (jumpClockMeasure Λ) := by
    refine ⟨(measurable_pi_apply r).aemeasurable, ?_⟩; unfold jumpClockMeasure
    simpa [hΛ] using Measure.infinitePi_map_eval
      (fun _ : ℕ ↦ expMeasure (if 0 < Λ then Λ else 1)) r
  rw [Real.coe_toNNReal Λ hΛ.le]; refine heval.congr ?_
  filter_upwards [TauCeti.Probability.ae_pos_of_hasLaw_expMeasure heval] with ξ hξ
  simp [clockGap, hξ, Real.coe_toNNReal _ hξ.le]

/-- When `0 < Λ`, each real-coerced gap `(jumpGap r ω : ℝ)` has law
`expMeasure (Real.toNNReal Λ)` under `jumpChainMeasure Λ`. -/
theorem hasLaw_jumpGap {Λ : ℝ} (hΛ : 0 < Λ) (r : ℕ) :
    HasLaw (fun ω ↦ (jumpGap r ω : ℝ)) (expMeasure (Real.toNNReal Λ)) (jumpChainMeasure Λ) := by
  have hm_coe := (measurable_clockGap r).coe_nnreal_real
  refine ⟨(hm_coe.comp measurable_fst).aemeasurable, ?_⟩
  rw [show (fun ω : JumpChainSample ↦ (jumpGap r ω : ℝ)) =
      (fun ξ : ℕ → ℝ ↦ (clockGap r ξ : ℝ)) ∘ Prod.fst from rfl,
    ← Measure.map_map hm_coe measurable_fst, jumpChainMeasure_map_fst,
    (hasLaw_clockGap hΛ r).map_eq]

/-- When `0 < Λ`, the arrival epochs `arrival jumpGap m` tend to `∞` almost surely under
`jumpChainMeasure Λ`. -/
theorem ae_tendsto_arrival_jumpGap {Λ : ℝ} (hΛ : 0 < Λ) :
    ∀ᵐ ω ∂jumpChainMeasure Λ,
      Tendsto (fun m ↦ TauCeti.Probability.arrival jumpGap m ω) atTop atTop :=
  TauCeti.Probability.ae_tendsto_arrival_atTop_of_expMeasure
    (iIndepFun_jumpGap Λ) (hasLaw_jumpGap hΛ)

/-! #### Explicit cumulative-sum one-step row selector -/

section RowSelector

private lemma measurableSet_dite_fin_find {α : Type*} [MeasurableSpace α] {n : ℕ}
    {P : α → Fin n → Prop} (hP : ∀ k : Fin n, MeasurableSet {x | P x k})
    {fb : α → Fin n} (hfb : ∀ k : Fin n, MeasurableSet {x | fb x = k}) (k : Fin n) :
    MeasurableSet {x |
      (by classical exact if h : ∃ r : Fin n, P x r then Fin.find (P x) h else fb x) = k} := by
  have hset : {x |
      (by classical exact if h : ∃ r : Fin n, P x r then Fin.find (P x) h else fb x) = k} =
      ({x | P x k} ∩ ⋂ j : {j : Fin n // j < k}, {x | P x j.val}ᶜ) ∪
        ((⋂ r : Fin n, {x | P x r}ᶜ) ∩ {x | fb x = k}) := by
    ext x; classical
    simp only [mem_ofPred_eq, mem_union, mem_inter_iff, mem_iInter, mem_compl_iff, Subtype.forall]
    by_cases hex : ∃ r : Fin n, P x r
    · rw [dite_eq_left hex, Fin.find_eq_iff hex]
      exact ⟨Or.inl, fun h ↦ h.elim id fun ⟨hall, _⟩ ↦ let ⟨r, hr⟩ := hex; absurd hr (hall r)⟩
    · rw [dite_eq_right hex]; have hall := not_exists.mp hex
      exact ⟨fun h ↦ Or.inr ⟨hall, h⟩,
        fun h ↦ h.elim (fun ⟨hPk, _⟩ ↦ absurd hPk (hall k)) And.right⟩
  rw [hset]
  exact ((hP k).inter (MeasurableSet.iInter fun j : {j : Fin n // j < k} ↦ (hP j.val).compl)).union
    ((MeasurableSet.iInter fun r ↦ (hP r).compl).inter (hfb k))

variable {S : Type*} [Fintype S] [Nonempty S]

/-- Explicit measurable one-step selector choosing a state in `S` from a row vector `row : S → ℝ`
and a uniform sample `u : unitInterval` via cumulative sums along `Fintype.equivFin S`. -/
noncomputable def selectFromRow (row : S → ℝ) (u : unitInterval) : S := by
  classical
  let e := Fintype.equivFin S
  let fb : Fin (Fintype.card S) :=
    if hpos : ∃ k, 0 < row (e.symm k) then Fin.find _ hpos else ⟨0, Fintype.card_pos⟩
  exact e.symm (if hlt : ∃ k,
      (u : ℝ) < ∑ j ∈ Finset.univ.filter (· ≤ k), row (e.symm j) then Fin.find _ hlt else fb)

theorem selectFromRow_def (row : S → ℝ) (u : unitInterval) :
    selectFromRow row u = by
      classical
      let e := Fintype.equivFin S
      let fb : Fin (Fintype.card S) :=
        if hpos : ∃ k, 0 < row (e.symm k) then Fin.find _ hpos else ⟨0, Fintype.card_pos⟩
      exact e.symm (if hlt : ∃ k,
          (u : ℝ) < ∑ j ∈ Finset.univ.filter (· ≤ k), row (e.symm j) then Fin.find _ hlt else fb) :=
  rfl

/-- A deterministic Dirac row (`row i = 1` and `row j = 0` for `j ≠ i`) selects `i` at **every**
`u : unitInterval` (including both endpoints `0` and `1`). -/
theorem selectFromRow_of_dirac {row : S → ℝ} {i : S} (hi : row i = 1)
    (hother : ∀ j, j ≠ i → row j = 0) (u : unitInterval) :
    selectFromRow row u = i := by
  classical
  rw [selectFromRow_def]
  let k₀ : Fin (Fintype.card S) := Fintype.equivFin S i
  have hrow_symm (k : Fin (Fintype.card S)) :
      row ((Fintype.equivFin S).symm k) = if k = k₀ then 1 else 0 := by
    by_cases hk : k = k₀
    · rw [hk, ite_eq_left rfl]; simpa [k₀] using hi
    · rw [ite_eq_right hk]
      exact hother _ fun h ↦ hk (by simpa [k₀] using congrArg (Fintype.equivFin S) h)
  have hpos : ∃ k : Fin (Fintype.card S), 0 < row ((Fintype.equivFin S).symm k) :=
    ⟨k₀, by simp [hrow_symm]⟩
  have hfb : Fin.find (fun k ↦ 0 < row ((Fintype.equivFin S).symm k)) hpos = k₀ := by
    rw [Fin.find_eq_iff]; refine ⟨by simp [hrow_symm], fun j hjk ↦ ?_⟩
    simp [hrow_symm, Fin.ne_of_lt hjk]
  have hcum (k : Fin (Fintype.card S)) :
      (∑ j ∈ Finset.univ.filter (· ≤ k), row ((Fintype.equivFin S).symm j)) =
        if k₀ ≤ k then 1 else 0 := by
    simp_rw [hrow_symm]; by_cases hk : k₀ ≤ k
    · rw [ite_eq_left hk, Finset.sum_eq_single k₀ (fun b _ hbk ↦ by simp [hbk]) (by simp [hk])]
      simp
    · rw [ite_eq_right hk]; exact Finset.sum_eq_zero fun b hb ↦ by
        rw [Finset.mem_filter] at hb; simp [show b ≠ k₀ from fun h ↦ hk (h ▸ hb.2)]
  suffices h : (if hlt : ∃ k,
        (u : ℝ) < ∑ j ∈ Finset.univ.filter (· ≤ k), row ((Fintype.equivFin S).symm j) then
        Fin.find _ hlt
      else if hpos' : ∃ k, 0 < row ((Fintype.equivFin S).symm k) then Fin.find _ hpos'
      else ⟨0, Fintype.card_pos⟩) = k₀ by
    change (Fintype.equivFin S).symm _ = i; rw [h]; exact (Fintype.equivFin S).symm_apply_apply i
  by_cases hu1 : (u : ℝ) < 1
  · have hlt : ∃ k,
        (u : ℝ) < ∑ j ∈ Finset.univ.filter (· ≤ k), row ((Fintype.equivFin S).symm j) :=
      ⟨k₀, by simpa [hcum] using hu1⟩
    rw [dite_eq_left hlt, Fin.find_eq_iff]
    refine ⟨by simpa [hcum] using hu1, fun j hjk ↦ ?_⟩
    rw [hcum, ite_eq_right (not_le.mpr hjk)]; exact not_lt.mpr u.property.1
  · have hnlt : ¬ ∃ k,
        (u : ℝ) < ∑ j ∈ Finset.univ.filter (· ≤ k), row ((Fintype.equivFin S).symm j) := by
      rintro ⟨k, hk⟩; rw [hcum] at hk; by_cases hk₀ : k₀ ≤ k
      · rw [ite_eq_left hk₀] at hk; exact hu1 hk
      · rw [ite_eq_right hk₀] at hk; exact not_lt.mpr u.property.1 hk
    rw [dite_eq_right hnlt, dite_eq_left hpos, hfb]

/-- For any probability vector `row` (`0 ≤ row j` and `∑ j, row j = 1`), `selectFromRow row` pushes
`volume` on `unitInterval` to the discrete distribution `row`. -/
theorem volume_real_selectFromRow_eq {row : S → ℝ} (hnn : ∀ j, 0 ≤ row j)
    (hsum : ∑ j, row j = 1) (j : S) :
    (volume : Measure unitInterval).real {u | selectFromRow row u = j} = row j := by
  classical
  let k : Fin (Fintype.card S) := Fintype.equivFin S j
  have hsum_fin : ∑ r : Fin (Fintype.card S), row ((Fintype.equivFin S).symm r) = 1 := by
    simpa using (Equiv.sum_comp (Fintype.equivFin S).symm row).trans hsum
  let a_val : ℝ := ∑ r ∈ Finset.univ.filter (· < k), row ((Fintype.equivFin S).symm r)
  let b_val : ℝ := ∑ r ∈ Finset.univ.filter (· ≤ k), row ((Fintype.equivFin S).symm r)
  have hfilter_eq : Finset.univ.filter (· ≤ k) = insert k (Finset.univ.filter (· < k)) := by
    ext r; simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_insert]
    exact ⟨fun h ↦ (eq_or_lt_of_le' h).imp Eq.symm id, fun h ↦ h.elim le_of_eq le_of_lt⟩
  have hb_eq : b_val = a_val + row j := by
    dsimp [a_val, b_val]
    rw [hfilter_eq, Finset.sum_insert (by simp), (Fintype.equivFin S).symm_apply_apply]; ring
  have ha0 : 0 ≤ a_val := Finset.sum_nonneg fun _ _ ↦ hnn _
  have hab : a_val ≤ b_val := by linarith [hnn j]
  have hb1 : b_val ≤ 1 := by
    rw [← hsum_fin]; exact Finset.sum_le_univ_sum_of_nonneg fun _ ↦ hnn _
  have hae : ({u : unitInterval | selectFromRow row u = j} : Set unitInterval) =ᵐ[volume]
      Ico ⟨a_val, ha0, hab.trans hb1⟩ ⟨b_val, ha0.trans hab, hb1⟩ := by
    filter_upwards [show ∀ᵐ u : unitInterval ∂volume, u ≠ (1 : unitInterval) by
      rw [ae_iff]; simp] with u hu1
    have hu_lt1 : (u : ℝ) < 1 := lt_of_le_of_ne u.property.2 fun h ↦ hu1 (Subtype.ext h)
    have hlt_ex : ∃ r : Fin (Fintype.card S),
        (u : ℝ) < ∑ m ∈ Finset.univ.filter (· ≤ r), row ((Fintype.equivFin S).symm m) := by
      refine ⟨⟨Fintype.card S - 1, Nat.sub_lt Fintype.card_pos zero_lt_one⟩, ?_⟩
      have hall : Finset.univ.filter
          (· ≤ (⟨Fintype.card S - 1, Nat.sub_lt Fintype.card_pos zero_lt_one⟩ :
            Fin (Fintype.card S))) = Finset.univ := by
        ext r; simp only [Finset.mem_filter, Finset.mem_univ, true_and, iff_true,
          Fin.le_iff_val_le_val]; omega
      rwa [hall, hsum_fin]
    have hsel : selectFromRow row u = j ↔
        Fin.find (fun r ↦
          (u : ℝ) < ∑ m ∈ Finset.univ.filter (· ≤ r), row ((Fintype.equivFin S).symm m))
          hlt_ex = k := by
      rw [selectFromRow_def]
      change (Fintype.equivFin S).symm (if hlt : _ then Fin.find _ hlt else _) = j ↔ _
      rw [dite_eq_left hlt_ex]
      exact ⟨fun h ↦ by simpa [k] using congrArg (Fintype.equivFin S) h,
        fun h ↦ by simpa [k] using congrArg (Fintype.equivFin S).symm h⟩
    rw [mem_ofPred_eq, hsel, Fin.find_eq_iff]
    refine ⟨fun ⟨huk, hmin⟩ ↦ ⟨?_, huk⟩, fun ⟨hau, hub⟩ ↦ ⟨hub, fun r hrk ↦ ?_⟩⟩
    · rcases Nat.eq_zero_or_pos k.val with hk0 | hkpos
      · have hempty : Finset.univ.filter (· < k) = ∅ := by ext m; simp [Fin.lt_def, hk0]
        change a_val ≤ (u : ℝ); dsimp [a_val]; rw [hempty, Finset.sum_empty]; exact u.property.1
      · let k' : Fin (Fintype.card S) := ⟨k.val - 1, by omega⟩
        have hnPk' := not_lt.mp (hmin k' (by rw [Fin.lt_def]; dsimp [k']; omega))
        have hflt : Finset.univ.filter (· ≤ k') = Finset.univ.filter (· < k) := by
          ext m; simp only [Finset.mem_filter, Finset.mem_univ, true_and,
            Fin.le_iff_val_le_val, Fin.lt_def]; dsimp [k']; omega
        rwa [hflt] at hnPk'
    · push Not
      have hsub : Finset.univ.filter (· ≤ r) ⊆ Finset.univ.filter (· < k) := fun m hm ↦ by
        rw [Finset.mem_filter] at hm ⊢; exact ⟨hm.1, lt_of_le_of_lt hm.2 hrk⟩
      exact (Finset.sum_le_sum_of_subset_of_nonneg hsub fun _ _ _ ↦ hnn _).trans hau
  rw [measureReal_congr hae, measureReal_def, unitInterval.volume_Ico,
    ENNReal.toReal_ofReal (sub_nonneg.mpr hab)]
  change b_val - a_val = row j; linarith [hb_eq]

/-- Every fiber `{(row, u) | selectFromRow row u = j}` is measurable in `(S → ℝ) × unitInterval`.
-/
theorem measurableSet_selectFromRow_eq (j : S) :
    MeasurableSet {p : (S → ℝ) × unitInterval | selectFromRow p.1 p.2 = j} := by
  let P₁ : (S → ℝ) × unitInterval → Fin (Fintype.card S) → Prop :=
    fun p r ↦ 0 < p.1 ((Fintype.equivFin S).symm r)
  let fb₁ : (S → ℝ) × unitInterval → Fin (Fintype.card S) := fun p ↦ by
    classical
    exact if hpos : ∃ r, P₁ p r then Fin.find (P₁ p) hpos else ⟨0, Fintype.card_pos⟩
  let P₂ : (S → ℝ) × unitInterval → Fin (Fintype.card S) → Prop :=
    fun p r ↦ (p.2 : ℝ) < ∑ m ∈ Finset.univ.filter (· ≤ r), p.1 ((Fintype.equivFin S).symm m)
  have hconst_meas (k : Fin (Fintype.card S)) : MeasurableSet
      {p : (S → ℝ) × unitInterval | (⟨0, Fintype.card_pos⟩ : Fin (Fintype.card S)) = k} := by
    by_cases h : (⟨0, Fintype.card_pos⟩ : Fin (Fintype.card S)) = k
    · rw [show {p : (S → ℝ) × unitInterval |
          (⟨0, Fintype.card_pos⟩ : Fin (Fintype.card S)) = k} = univ by ext; simp [h]]
      exact MeasurableSet.univ
    · rw [show {p : (S → ℝ) × unitInterval |
          (⟨0, Fintype.card_pos⟩ : Fin (Fintype.card S)) = k} = ∅ by
        ext; simp only [mem_ofPred_eq, mem_empty_iff_false, iff_false]; exact h]
      exact MeasurableSet.empty
  have hfb_meas : ∀ k, MeasurableSet {p | fb₁ p = k} :=
    measurableSet_dite_fin_find (P := P₁) (fb := fun _ ↦ ⟨0, Fintype.card_pos⟩)
      (fun r ↦ measurableSet_lt measurable_const
        ((measurable_pi_apply ((Fintype.equivFin S).symm r)).comp measurable_fst)) hconst_meas
  have hmain := measurableSet_dite_fin_find (P := P₂) (fb := fb₁)
    (fun r ↦ measurableSet_lt (measurable_subtypeVal.comp measurable_snd)
      (Finset.measurable_sum _ fun m _ ↦
        (measurable_pi_apply ((Fintype.equivFin S).symm m)).comp measurable_fst))
    hfb_meas (Fintype.equivFin S j)
  convert hmain using 1
  ext p; rw [mem_ofPred_eq, mem_ofPred_eq, selectFromRow_def]
  exact ⟨fun h ↦ by simpa [P₁, P₂, fb₁] using congrArg (Fintype.equivFin S) h,
    fun h ↦ by simpa [P₁, P₂, fb₁] using congrArg (Fintype.equivFin S).symm h⟩

/-- Joint measurability of `(row, u) ↦ selectFromRow row u` for any measurable structure on `S`. -/
theorem measurable_selectFromRow [MeasurableSpace S] :
    Measurable fun p : (S → ℝ) × unitInterval ↦ selectFromRow p.1 p.2 := by
  intro E _; classical
  rw [show (fun p : (S → ℝ) × unitInterval ↦ selectFromRow p.1 p.2) ⁻¹' E =
      ⋃ j ∈ Finset.univ.filter (· ∈ E), {p | selectFromRow p.1 p.2 = j} by ext; simp]
  exact MeasurableSet.biUnion (Finset.countable_toSet _) fun j _ ↦ measurableSet_selectFromRow_eq j

end RowSelector

/-! #### Post-jump chain states and continuous-time uniformized trajectory -/

section Trajectory
variable {S : Type*} [Fintype S] [DecidableEq S]

/-- Discrete post-`m`-th-jump state `Z_m(ω)` driven by `Matrix.uniformizedChain (Q (T_{m+1}(ω))) Λ`
and uniform sample `ω.2 m`, starting from `i₀` at `m = 0`. -/
noncomputable def jumpChainStep (Q : ℝ → Matrix S S ℝ) (Λ : ℝ) (i₀ : S) :
    ℕ → JumpChainSample → S
  | 0, _ => i₀
  | m + 1, ω =>
    let _ : Nonempty S := ⟨i₀⟩
    selectFromRow
      (Matrix.uniformizedChain (Q (TauCeti.Probability.arrival jumpGap (m + 1) ω : ℝ)) Λ
        (jumpChainStep Q Λ i₀ m ω))
      (ω.2 m)

@[simp, grind =] theorem jumpChainStep_zero (Q : ℝ → Matrix S S ℝ) (Λ : ℝ) (i₀ : S)
    (ω : JumpChainSample) : jumpChainStep Q Λ i₀ 0 ω = i₀ := rfl

theorem jumpChainStep_succ (Q : ℝ → Matrix S S ℝ) (Λ : ℝ) (i₀ : S) (m : ℕ)
    (ω : JumpChainSample) :
    jumpChainStep Q Λ i₀ (m + 1) ω =
      let _ : Nonempty S := ⟨i₀⟩
      selectFromRow
        (Matrix.uniformizedChain (Q (TauCeti.Probability.arrival jumpGap (m + 1) ω : ℝ)) Λ
          (jumpChainStep Q Λ i₀ m ω))
        (ω.2 m) := rfl

/-- Canonical continuous-time Poisson-uniformized inhomogeneous Markov jump chain trajectory
`X_t(ω) = Z_{N_t(ω)}(ω)`. -/
noncomputable def inhomogeneousJumpChain (Q : ℝ → Matrix S S ℝ) (Λ : ℝ) (i₀ : S)
    (t : ℝ) (ω : JumpChainSample) : S :=
  jumpChainStep Q Λ i₀ (TauCeti.Probability.renewalCountNat jumpGap (Real.toNNReal t) ω) ω

theorem inhomogeneousJumpChain_def (Q : ℝ → Matrix S S ℝ) (Λ : ℝ) (i₀ : S)
    (t : ℝ) (ω : JumpChainSample) :
    inhomogeneousJumpChain Q Λ i₀ t ω =
      jumpChainStep Q Λ i₀ (TauCeti.Probability.renewalCountNat jumpGap (Real.toNNReal t) ω) ω :=
  rfl

private lemma renewalCountNat_jumpGap_zero (ω : JumpChainSample) :
    TauCeti.Probability.renewalCountNat jumpGap 0 ω = 0 := by
  by_cases hω : Tendsto (fun n ↦ TauCeti.Probability.arrival jumpGap n ω) atTop atTop
  · refine (TauCeti.Probability.renewalCountNat_eq_iff hω).mpr ⟨by simp, ?_⟩
    simpa [TauCeti.Probability.arrival_succ] using jumpGap_pos 0 ω
  · exact TauCeti.Probability.renewalCountNat_eq_zero_of_not_tendsto jumpGap hω 0

/-- At all nonpositive times `t ≤ 0` and on **every** sample path `ω`, `inhomogeneousJumpChain`
equals the initial state `i₀`. -/
theorem inhomogeneousJumpChain_of_nonpos (Q : ℝ → Matrix S S ℝ) (Λ : ℝ) (i₀ : S)
    {t : ℝ} (ht : t ≤ 0) (ω : JumpChainSample) :
    inhomogeneousJumpChain Q Λ i₀ t ω = i₀ := by
  rw [inhomogeneousJumpChain_def, Real.toNNReal_of_nonpos ht, renewalCountNat_jumpGap_zero,
    jumpChainStep_zero]

@[simp, grind =] theorem inhomogeneousJumpChain_zero (Q : ℝ → Matrix S S ℝ) (Λ : ℝ) (i₀ : S)
    (ω : JumpChainSample) : inhomogeneousJumpChain Q Λ i₀ 0 ω = i₀ :=
  inhomogeneousJumpChain_of_nonpos Q Λ i₀ le_rfl ω

/-- For measurable `Q`, every fiber `{ω | jumpChainStep Q Λ i₀ m ω = j}` is measurable. -/
theorem measurableSet_jumpChainStep_eq {Q : ℝ → Matrix S S ℝ} (hQ : Measurable Q)
    (Λ : ℝ) (i₀ : S) :
    ∀ (m : ℕ) (j : S), MeasurableSet {ω : JumpChainSample | jumpChainStep Q Λ i₀ m ω = j}
  | 0, j => by by_cases h : i₀ = j <;> simp [h]
  | m + 1, j => by
    let _ : Nonempty S := ⟨i₀⟩
    have hm_arr :=
      (TauCeti.Probability.measurable_arrival measurable_jumpGap (m + 1)).coe_nnreal_real
    have hm_row (k : S) : Measurable fun ω : JumpChainSample ↦
        Matrix.uniformizedChain (Q (TauCeti.Probability.arrival jumpGap (m + 1) ω : ℝ)) Λ k :=
      measurable_pi_iff.mpr fun _ ↦
        measurable_const.add (measurable_const.mul ((hQ.comp hm_arr).eval_matrix))
    rw [show {ω : JumpChainSample | jumpChainStep Q Λ i₀ (m + 1) ω = j} =
        ⋃ k : S, ({ω | jumpChainStep Q Λ i₀ m ω = k} ∩
          {ω | selectFromRow
            (Matrix.uniformizedChain (Q (TauCeti.Probability.arrival jumpGap (m + 1) ω : ℝ)) Λ k)
            (ω.2 m) = j}) by ext ω; simp [jumpChainStep_succ]]
    exact MeasurableSet.iUnion fun k ↦ (measurableSet_jumpChainStep_eq hQ Λ i₀ m k).inter
      ((measurableSet_selectFromRow_eq j).preimage
        ((hm_row k).prodMk ((measurable_pi_apply m).comp measurable_snd)))

/-- For measurable `Q`, every fiber `{ω | inhomogeneousJumpChain Q Λ i₀ t ω = j}` is measurable. -/
theorem measurableSet_inhomogeneousJumpChain_eq {Q : ℝ → Matrix S S ℝ} (hQ : Measurable Q)
    (Λ : ℝ) (i₀ : S) (t : ℝ) (j : S) :
    MeasurableSet {ω : JumpChainSample | inhomogeneousJumpChain Q Λ i₀ t ω = j} := by
  have hm_cnt := TauCeti.Probability.measurable_renewalCountNat measurable_jumpGap (Real.toNNReal t)
  rw [show {ω : JumpChainSample | inhomogeneousJumpChain Q Λ i₀ t ω = j} =
      ⋃ m : ℕ, ({ω | TauCeti.Probability.renewalCountNat jumpGap (Real.toNNReal t) ω = m} ∩
        {ω | jumpChainStep Q Λ i₀ m ω = j}) by ext; simp [inhomogeneousJumpChain_def]]
  exact MeasurableSet.iUnion fun m ↦
    (hm_cnt (MeasurableSet.singleton m)).inter (measurableSet_jumpChainStep_eq hQ Λ i₀ m j)

/-- Measurability of `ω ↦ inhomogeneousJumpChain Q Λ i₀ t ω` for measurable `Q`. -/
theorem measurable_inhomogeneousJumpChain [MeasurableSpace S] {Q : ℝ → Matrix S S ℝ}
    (hQ : Measurable Q) (Λ : ℝ) (i₀ : S) (t : ℝ) :
    Measurable (inhomogeneousJumpChain Q Λ i₀ t) := by
  intro E _; classical
  rw [show inhomogeneousJumpChain Q Λ i₀ t ⁻¹' E =
      ⋃ j ∈ Finset.univ.filter (· ∈ E), {ω | inhomogeneousJumpChain Q Λ i₀ t ω = j} by ext; simp]
  exact MeasurableSet.biUnion (Finset.countable_toSet _) fun j _ ↦
    measurableSet_inhomogeneousJumpChain_eq hQ Λ i₀ t j

/-- Deterministic piecewise right-constancy: for every `t ≥ 0` and every sample point `ω`, the
trajectory `s ↦ inhomogeneousJumpChain Q Λ i₀ s ω` is constant on `[t, t + δ)` for some `δ > 0`. -/
theorem exists_Ico_inhomogeneousJumpChain_eq (Q : ℝ → Matrix S S ℝ) (Λ : ℝ) (i₀ : S)
    {t : ℝ} (ht : 0 ≤ t) (ω : JumpChainSample) :
    ∃ δ > 0, ∀ s ∈ Ico t (t + δ),
      inhomogeneousJumpChain Q Λ i₀ s ω = inhomogeneousJumpChain Q Λ i₀ t ω := by
  by_cases hω : Tendsto (fun n ↦ TauCeti.Probability.arrival jumpGap n ω) atTop atTop
  · set m := TauCeti.Probability.renewalCountNat jumpGap (Real.toNNReal t) ω
    have hlt_nn := TauCeti.Probability.lt_arrival_renewalCountNat_succ hω (Real.toNNReal t)
    have hle_nn := TauCeti.Probability.arrival_renewalCountNat_le hω (Real.toNNReal t)
    have hlt : t < (TauCeti.Probability.arrival jumpGap (m + 1) ω : ℝ) := by
      simpa [Real.coe_toNNReal t ht] using NNReal.coe_lt_coe.mpr hlt_nn
    refine ⟨(TauCeti.Probability.arrival jumpGap (m + 1) ω : ℝ) - t, sub_pos.mpr hlt,
      fun s ⟨hts, hsd⟩ ↦ ?_⟩
    have hs_eq : TauCeti.Probability.renewalCountNat jumpGap (Real.toNNReal s) ω = m :=
      (TauCeti.Probability.renewalCountNat_eq_iff hω).mpr
        ⟨hle_nn.trans (Real.toNNReal_mono hts), by
          rw [← NNReal.coe_lt_coe, Real.coe_toNNReal s (ht.trans hts)]; linarith⟩
    simp only [inhomogeneousJumpChain_def, hs_eq, m]
  · exact ⟨1, zero_lt_one, fun s _ ↦ by simp [inhomogeneousJumpChain_def, hω]⟩

end Trajectory
end ProbabilityTheory

