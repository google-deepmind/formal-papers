module

public import PaperLib.Probability.MarkovChain.ExponentialRace
public import TauCeti.Probability.Kernel.PMF
public import TauCeti.Probability.Process.MarkovChain
import Mathlib.Analysis.PSeries

/-!
# Nonlinear Balls-in-Bins Processes and Rubin's Monopoly Theorem

Formalization of discrete-time nonlinear balls-in-bins Markov chains with feedback function
`f : ℕ → ℝ` (`∀ k, 0 < f k`) on a finite nonempty bin type `S`, together with Rubin's exponential
embedding proof of almost-sure monopoly whenever `Summable (fun k ↦ (f k)⁻¹)`.

At each discrete step from a bin-count configuration `η : S → ℕ`, a single ball is placed into bin
`v : S` with probability proportional to `f (η v)`. The one-step transition kernel
`ballsInBinsKernel` and the Ionescu–Tulcea path law `ballsInBinsLaw` on `ℕ → (S → ℕ)` realize the
balls-in-bins process. Coupling the chain to Rubin's infinite exponential clock array via
`rubinClockMeasure` and `rubinClockMeasure_restrict_map_advance` yields
`ballsInBinsLaw_monopolyEvent_eq_one`.

## Main declarations

- `ProbabilityTheory.ballsInBinsAdd`: deterministic single-ball increment
  `Function.update η v (η v + 1)`.
- `ProbabilityTheory.ballsInBinsPMF`, `ProbabilityTheory.ballsInBinsKernel`,
  `ProbabilityTheory.ballsInBinsLaw`: one-step feedback PMF, discrete Markov kernel, and
  Ionescu–Tulcea trajectory law starting from `η₀ : S → ℕ`.
- `ProbabilityTheory.ae_pure_add_ballsInBinsLaw`: almost-sure pure-addition trajectory property.
- `ProbabilityTheory.ballsInBinsMonopolyEvent`,
  `ProbabilityTheory.ballsInBinsMonopolyEvent_iff_exists`,
  `ProbabilityTheory.measurableSet_ballsInBinsMonopolyEvent`: monopoly event and its measurability.
- `ProbabilityTheory.ballsInBinsLaw_monopolyEvent_eq_one`: Rubin's monopoly theorem under
  `Summable (fun k ↦ (f k)⁻¹)` (Davis 1990; Pemantle 2007 Thm 1.5; Oliveira 2008 Thm 1.1).
- `ProbabilityTheory.ballsInBinsLaw_monopolyEvent_subsingleton`: unconditional monopoly for a
  single-bin configuration space.
- `ProbabilityTheory.ballsInBinsLaw_quadratic_monopoly_fin_two`: concrete non-degenerate witness on
  `Fin 2` with quadratic feedback `f k = (k + 1) ^ 2`.

## References

* Dirk Erhard, Guilherme Reis, *Stochastic processes with competing reinforcements*,
  arXiv:2105.00880 (2021) (source licensed under CC BY 4.0).
-/

public section

noncomputable section

open MeasureTheory Set Finset
open scoped ENNReal BigOperators

namespace ProbabilityTheory

/-! ### 1. Single-ball increment, transition PMF, Markov kernel, and path law -/

section ProcessDefs

/-- Single-ball increment of a bin-count vector `η : S → ℕ` at bin `v : S`. -/
def ballsInBinsAdd {S : Type*} [DecidableEq S] (η : S → ℕ) (v : S) : S → ℕ :=
  Function.update η v (η v + 1)

/-- Defining formula for `ballsInBinsAdd`. -/
theorem ballsInBinsAdd_def {S : Type*} [DecidableEq S] (η : S → ℕ) (v : S) :
    ballsInBinsAdd η v = Function.update η v (η v + 1) := by rfl

@[simp]
theorem ballsInBinsAdd_apply_self {S : Type*} [DecidableEq S] (η : S → ℕ) (v : S) :
    ballsInBinsAdd η v v = η v + 1 := by simp [ballsInBinsAdd]

@[simp]
theorem ballsInBinsAdd_apply_of_ne {S : Type*} [DecidableEq S] (η : S → ℕ) (v : S) {w : S}
    (hw : w ≠ v) :
    ballsInBinsAdd η v w = η w := by simp [ballsInBinsAdd, hw]

/-- Adding a ball to distinct bins produces distinct bin-count configurations. -/
theorem ballsInBinsAdd_right_injective {S : Type*} [DecidableEq S] (η : S → ℕ) :
    Function.Injective (ballsInBinsAdd η) := by
  intro u v h; by_contra huv
  have hval := congrFun h u; simp [ballsInBinsAdd, huv] at hval

@[simp]
theorem ballsInBinsAdd_inj {S : Type*} [DecidableEq S] (η : S → ℕ) {u v : S} :
    ballsInBinsAdd η u = ballsInBinsAdd η v ↔ u = v :=
  (ballsInBinsAdd_right_injective η).eq_iff

private lemma sum_feedback_div_eq_one {S : Type*} [Fintype S] [Nonempty S]
    {f : ℕ → ℝ} (hf : ∀ k, 0 < f k) (η : S → ℕ) :
    ∑ v : S, ENNReal.ofReal (f (η v) / ∑ w : S, f (η w)) = 1 := by
  have hsum_pos : 0 < ∑ w : S, f (η w) :=
    Finset.sum_pos (fun w _ ↦ hf (η w)) Finset.univ_nonempty
  have hnonneg : ∀ v : S, 0 ≤ f (η v) / ∑ w : S, f (η w) :=
    fun v ↦ div_nonneg (hf (η v)).le hsum_pos.le
  rw [← ENNReal.ofReal_sum_of_nonneg fun v _ ↦ hnonneg v, ← Finset.sum_div,
    div_self hsum_pos.ne', ENNReal.ofReal_one]

/-- One-step balls-in-bins transition probability mass function on `S → ℕ` with feedback `f`. -/
def ballsInBinsPMF {S : Type*} [Fintype S] [Nonempty S] [DecidableEq S]
    (f : ℕ → ℝ) (hf : ∀ k, 0 < f k) (η : S → ℕ) : PMF (S → ℕ) :=
  (PMF.ofFintype (fun v : S ↦ ENNReal.ofReal (f (η v) / ∑ w : S, f (η w)))
    (sum_feedback_div_eq_one hf η)).map (ballsInBinsAdd η)

@[simp]
theorem ballsInBinsPMF_apply_add {S : Type*} [Fintype S] [Nonempty S] [DecidableEq S]
    (f : ℕ → ℝ) (hf : ∀ k, 0 < f k) (η : S → ℕ) (v : S) :
    ballsInBinsPMF f hf η (ballsInBinsAdd η v) =
      ENNReal.ofReal (f (η v) / ∑ w : S, f (η w)) := by
  rw [ballsInBinsPMF, PMF.map_apply]
  simp

theorem ballsInBinsPMF_apply_of_forall_ne {S : Type*} [Fintype S] [Nonempty S] [DecidableEq S]
    (f : ℕ → ℝ) (hf : ∀ k, 0 < f k) (η η' : S → ℕ) (h : ∀ v : S, η' ≠ ballsInBinsAdd η v) :
    ballsInBinsPMF f hf η η' = 0 := by rw [ballsInBinsPMF, PMF.map_apply]; simp [h]

/-- Homogeneous Markov kernel on `S → ℕ` for the nonlinear balls-in-bins process with feedback
`f`. -/
def ballsInBinsKernel {S : Type*} [Fintype S] [Nonempty S] [DecidableEq S]
    (f : ℕ → ℝ) (hf : ∀ k, 0 < f k) : Kernel (S → ℕ) (S → ℕ) :=
  Kernel.ofPMF (ballsInBinsPMF (S := S) f hf)

/-- Defining formula for `ballsInBinsKernel`. -/
theorem ballsInBinsKernel_def {S : Type*} [Fintype S] [Nonempty S] [DecidableEq S]
    (f : ℕ → ℝ) (hf : ∀ k, 0 < f k) :
    ballsInBinsKernel (S := S) f hf = Kernel.ofPMF (ballsInBinsPMF (S := S) f hf) := by rfl

/-- `ballsInBinsKernel` is a Markov kernel. -/
instance instIsMarkovKernelBallsInBinsKernel {S : Type*} [Fintype S] [Nonempty S] [DecidableEq S]
    (f : ℕ → ℝ) (hf : ∀ k, 0 < f k) :
    IsMarkovKernel (ballsInBinsKernel (S := S) f hf) := by
  rw [ballsInBinsKernel_def]; infer_instance

@[simp]
theorem ballsInBinsKernel_apply_singleton {S : Type*} [Fintype S] [Nonempty S] [DecidableEq S]
    (f : ℕ → ℝ) (hf : ∀ k, 0 < f k) (η η' : S → ℕ) :
    ballsInBinsKernel f hf η {η'} = ballsInBinsPMF f hf η η' := by
  rw [ballsInBinsKernel_def, Kernel.ofPMF_apply_singleton]

/-- One-step transition probability of placing a ball into bin `v` from state `η`. -/
theorem ballsInBinsKernel_apply_singleton_add {S : Type*} [Fintype S] [Nonempty S] [DecidableEq S]
    (f : ℕ → ℝ) (hf : ∀ k, 0 < f k) (η : S → ℕ) (v : S) :
    ballsInBinsKernel f hf η {ballsInBinsAdd η v} =
      ENNReal.ofReal (f (η v) / ∑ w : S, f (η w)) := by
  rw [ballsInBinsKernel_apply_singleton, ballsInBinsPMF_apply_add]

/-- Path law of the balls-in-bins Markov chain on `ℕ → (S → ℕ)` started from `η₀ : S → ℕ`. -/
def ballsInBinsLaw {S : Type*} [Fintype S] [Nonempty S] [DecidableEq S]
    (f : ℕ → ℝ) (hf : ∀ k, 0 < f k) (η₀ : S → ℕ) : Measure (ℕ → (S → ℕ)) :=
  TauCeti.Probability.markovChainLaw (Measure.dirac η₀) (ballsInBinsKernel f hf)

/-- Defining formula for `ballsInBinsLaw`. -/
theorem ballsInBinsLaw_def {S : Type*} [Fintype S] [Nonempty S] [DecidableEq S]
    (f : ℕ → ℝ) (hf : ∀ k, 0 < f k) (η₀ : S → ℕ) :
    ballsInBinsLaw f hf η₀ =
      TauCeti.Probability.markovChainLaw (Measure.dirac η₀) (ballsInBinsKernel f hf) := by rfl

/-- `ballsInBinsLaw` is a probability measure on trajectory space. -/
instance instIsProbabilityMeasureBallsInBinsLaw {S : Type*} [Fintype S] [Nonempty S]
    [DecidableEq S] (f : ℕ → ℝ) (hf : ∀ k, 0 < f k) (η₀ : S → ℕ) :
    IsProbabilityMeasure (ballsInBinsLaw f hf η₀) := by
  rw [ballsInBinsLaw_def]; infer_instance

/-- Almost every trajectory under `ballsInBinsLaw` starts at `η₀` and adds exactly one ball to
some bin at every discrete time step. -/
theorem ae_pure_add_ballsInBinsLaw {S : Type*} [Fintype S] [Nonempty S] [DecidableEq S]
    (f : ℕ → ℝ) (hf : ∀ k, 0 < f k) (η₀ : S → ℕ) :
    ∀ᵐ ξ ∂ballsInBinsLaw f hf η₀, ξ 0 = η₀ ∧ ∀ n, ∃ v : S, ξ (n + 1) = ballsInBinsAdd (ξ n) v := by
  have h0 : ∀ᵐ ξ ∂ballsInBinsLaw f hf η₀, ξ 0 = η₀ := by
    rw [ballsInBinsLaw_def]
    exact TauCeti.Probability.markovChainLaw_dirac_ae_apply_zero (ballsInBinsKernel f hf) η₀
  have hstep : ∀ n : ℕ, ∀ᵐ ξ ∂ballsInBinsLaw f hf η₀,
      ∃ v : S, ξ (n + 1) = ballsInBinsAdd (ξ n) v := fun n ↦ by
    let G : Set ((S → ℕ) × (S → ℕ)) := {p | ∃ v : S, p.2 = ballsInBinsAdd p.1 v}
    have hGm : MeasurableSet G := Set.Countable.measurableSet (Set.to_countable G)
    have hpair : (ballsInBinsLaw f hf η₀).map (fun ξ ↦ (ξ n, ξ (n + 1))) =
        ((ballsInBinsLaw f hf η₀).map (fun ξ ↦ ξ n)) ⊗ₘ ballsInBinsKernel f hf := by
      rw [ballsInBinsLaw_def]
      exact TauCeti.Probability.markovChainLaw_map_pair_succ (Measure.dirac η₀)
        (ballsInBinsKernel f hf) n
    have hcomp_one : (((ballsInBinsLaw f hf η₀).map (fun ξ ↦ ξ n)) ⊗ₘ
        ballsInBinsKernel f hf) Gᶜ = 0 := by
      rw [Measure.compProd_apply hGm.compl]
      have hker : ∀ η : S → ℕ, ballsInBinsKernel f hf η (Prod.mk η ⁻¹' Gᶜ) = 0 := fun η ↦ by
        have hrange : Prod.mk η ⁻¹' G = Set.range (ballsInBinsAdd η) := by
          ext η'; simp [G, Set.mem_range, eq_comm]
        rw [Set.preimage_compl, hrange, ballsInBinsKernel_def, Kernel.ofPMF_apply,
          PMF.toMeasure_apply_eq_zero_iff _ (MeasurableSet.of_discrete), Set.disjoint_left]
        intro η' hsupp hmem
        exact hsupp (ballsInBinsPMF_apply_of_forall_ne f hf η η' fun v h ↦ hmem ⟨v, h.symm⟩)
      simp_rw [hker]
      exact lintegral_const 0 |>.trans (zero_mul _)
    rw [← hpair, Measure.map_apply ((measurable_pi_apply n).prodMk (measurable_pi_apply (n + 1)))
      hGm.compl] at hcomp_one
    exact mem_ae_iff.mpr (by simpa [G] using hcomp_one)
  rw [← ae_all_iff] at hstep
  filter_upwards [h0, hstep] with ξ hξ0 hξs
  exact ⟨hξ0, hξs⟩

end ProcessDefs

/-! ### 2. Monopoly event and measurability -/

section MonopolyEvent

/-- The **monopoly event** on `ℕ → (S → ℕ)`: there exists a unique bin `w : S` that receives
every ball from some finite time `m` onward. -/
def ballsInBinsMonopolyEvent (S : Type*) [DecidableEq S] : Set (ℕ → (S → ℕ)) :=
  {ξ | ∃! w : S, ∃ m : ℕ, ∀ n ≥ m, ξ (n + 1) = ballsInBinsAdd (ξ n) w}

/-- Defining formula for `ballsInBinsMonopolyEvent`. -/
theorem ballsInBinsMonopolyEvent_def (S : Type*) [DecidableEq S] :
    ballsInBinsMonopolyEvent S =
      {ξ | ∃! w : S, ∃ m : ℕ, ∀ n ≥ m, ξ (n + 1) = ballsInBinsAdd (ξ n) w} := by rfl

/-- On `ℕ → (S → ℕ)`, uniqueness of the eventual monopolist follows automatically from existence
because `ballsInBinsAdd (ξ n)` is injective. -/
theorem ballsInBinsMonopolyEvent_iff_exists {S : Type*} [DecidableEq S] {ξ : ℕ → (S → ℕ)} :
    ξ ∈ ballsInBinsMonopolyEvent S ↔
      ∃ w : S, ∃ m : ℕ, ∀ n ≥ m, ξ (n + 1) = ballsInBinsAdd (ξ n) w := by
  constructor
  · rintro ⟨w, hw, _⟩; exact ⟨w, hw⟩
  · rintro ⟨w, m, hm⟩
    refine ⟨w, ⟨m, hm⟩, ?_⟩
    rintro u ⟨mu, hmu⟩
    have hu := hmu (max m mu) (le_max_right m mu)
    have hw := hm (max m mu) (le_max_left m mu)
    exact ballsInBinsAdd_right_injective (ξ (max m mu)) (hu.symm.trans hw)

/-- Measurability of `ballsInBinsMonopolyEvent S` for a countable bin type `S`. -/
theorem measurableSet_ballsInBinsMonopolyEvent (S : Type*) [Countable S] [DecidableEq S] :
    MeasurableSet (ballsInBinsMonopolyEvent S) := by
  have heq : ballsInBinsMonopolyEvent S = ⋃ w : S, ⋃ m : ℕ, ⋂ n : {n : ℕ // m ≤ n},
      {ξ : ℕ → (S → ℕ) | ξ (n.val + 1) = ballsInBinsAdd (ξ n.val) w} := by
    ext ξ; simp [ballsInBinsMonopolyEvent_iff_exists]
  rw [heq]
  refine MeasurableSet.iUnion fun w ↦ MeasurableSet.iUnion fun m ↦ MeasurableSet.iInter fun n ↦ ?_
  have hadd : Measurable (fun η : S → ℕ ↦ ballsInBinsAdd η w) := by
    rw [measurable_pi_iff]; intro u
    have hu_meas : Measurable (fun η : S → ℕ ↦ η u) := measurable_pi_apply u
    by_cases hu : u = w
    · subst hu; simpa [ballsInBinsAdd] using hu_meas.add_const 1
    · simpa [ballsInBinsAdd, hu] using hu_meas
  exact measurableSet_eq_fun (measurable_pi_apply (n.val + 1))
    (hadd.comp (measurable_pi_apply n.val))

end MonopolyEvent

/-! ### 3. Rubin's exponential embedding proof of monopoly -/

section RubinCoupling

/-- Deterministic measurable selector for the winning bin at step `0` of Rubin's clock array
(returning a fixed fallback `Classical.arbitrary S` outside the union of winning events). -/
private def rubinPickWinner {S : Type*} [Fintype S] [Nonempty S] (ω : S → ℕ → ℝ) : S :=
  by classical
     exact if h : ∃ v : S, ω ∈ rubinClockWinsAt v then Classical.choose h
       else Classical.arbitrary S

private lemma rubinPickWinner_eq_of_mem {S : Type*} [Fintype S] [Nonempty S] {ω : S → ℕ → ℝ}
    {v : S} (hv : ω ∈ rubinClockWinsAt v) :
    rubinPickWinner ω = v := by
  classical
  have h : ∃ u : S, ω ∈ rubinClockWinsAt u := ⟨v, hv⟩
  have hspec := Classical.choose_spec h
  have heq : rubinPickWinner ω = Classical.choose h := by
    unfold rubinPickWinner
    exact dite_eq_left h
  rw [heq]
  by_contra hne
  exact lt_asymm ((mem_rubinClockWinsAt.mp hspec).2 v (Ne.symm hne))
    ((mem_rubinClockWinsAt.mp hv).2 (Classical.choose h) hne)

private lemma measurableSet_rubinPickWinner_eq {S : Type*} [Fintype S] [Nonempty S] (v : S) :
    MeasurableSet {ω : S → ℕ → ℝ | rubinPickWinner ω = v} := by
  classical
  have heq : {ω : S → ℕ → ℝ | rubinPickWinner ω = v} =
      rubinClockWinsAt v ∪
        (if v = Classical.arbitrary S then (⋃ u : S, rubinClockWinsAt u)ᶜ else ∅) := by
    ext ω
    by_cases hex : ∃ u : S, ω ∈ rubinClockWinsAt u
    · rcases hex with ⟨u, hu⟩
      have hpick : rubinPickWinner ω = u := rubinPickWinner_eq_of_mem hu
      simp only [Set.mem_ofPred_eq, hpick, Set.mem_union]
      constructor
      · rintro rfl; exact Or.inl hu
      · rintro (hv | hright)
        · by_contra huv
          exact lt_asymm ((mem_rubinClockWinsAt.mp hu).2 v (Ne.symm huv))
            ((mem_rubinClockWinsAt.mp hv).2 u huv)
        · split_ifs at hright
          · exact False.elim (hright (Set.mem_iUnion.mpr ⟨u, hu⟩))
          · exact False.elim hright
    · have hpick : rubinPickWinner ω = Classical.arbitrary S := by
        unfold rubinPickWinner; exact dite_eq_right hex
      have hnotU : ω ∉ ⋃ z : S, rubinClockWinsAt z := by simpa [Set.mem_iUnion] using hex
      have hnotv : ω ∉ rubinClockWinsAt v := fun hv ↦ hex ⟨v, hv⟩
      simp only [Set.mem_ofPred_eq, hpick, Set.mem_union, hnotv, false_or]
      split_ifs with hva
      · exact iff_of_true hva.symm hnotU
      · exact iff_of_false (Ne.symm hva) (Set.notMem_empty _)
  rw [heq]
  refine (measurableSet_rubinClockWinsAt v).union ?_
  split_ifs
  · exact (MeasurableSet.iUnion fun u ↦ measurableSet_rubinClockWinsAt u).compl
  · exact MeasurableSet.empty

private def rubinStepPair {S : Type*} [Fintype S] [Nonempty S] [DecidableEq S] :
    (S → ℕ) × (S → ℕ → ℝ) → (S → ℕ) × (S → ℕ → ℝ)
  | (η, ω) =>
    let v := rubinPickWinner ω
    (ballsInBinsAdd η v, rubinClockAdvance v ω)

private lemma measurable_rubinStepPair {S : Type*} [Fintype S] [Nonempty S] [DecidableEq S] :
    Measurable (rubinStepPair : (S → ℕ) × (S → ℕ → ℝ) → (S → ℕ) × (S → ℕ → ℝ)) := by
  have hv_set : ∀ v : S, MeasurableSet {p : (S → ℕ) × (S → ℕ → ℝ) | rubinPickWinner p.2 = v} :=
    fun v ↦ measurable_snd (measurableSet_rubinPickWinner_eq v)
  have h1 : Measurable fun p : (S → ℕ) × (S → ℕ → ℝ) ↦
      ballsInBinsAdd p.1 (rubinPickWinner p.2) := by
    refine measurable_pi_iff.mpr fun w ↦ measurable_to_countable' fun k ↦ ?_
    have heq :
        (fun p : (S → ℕ) × (S → ℕ → ℝ) ↦ ballsInBinsAdd p.1 (rubinPickWinner p.2) w) ⁻¹' {k} =
          ⋃ v : S, {p : (S → ℕ) × (S → ℕ → ℝ) | rubinPickWinner p.2 = v} ∩
            ((fun η : S → ℕ ↦ ballsInBinsAdd η v w) ∘ Prod.fst) ⁻¹' {k} := by
      ext p; simp [Set.mem_iUnion]
    rw [heq]
    refine MeasurableSet.iUnion fun v ↦ (hv_set v).inter ?_
    have hadd_w : Measurable fun η : S → ℕ ↦ ballsInBinsAdd η v w := by
      have hw_meas : Measurable (fun η : S → ℕ ↦ η w) := measurable_pi_apply w
      by_cases hw : w = v
      · subst hw; simpa [ballsInBinsAdd] using hw_meas.add_const 1
      · simpa [ballsInBinsAdd, hw] using hw_meas
    exact (hadd_w.comp measurable_fst) (measurableSet_singleton k)
  have h2 : Measurable fun p : (S → ℕ) × (S → ℕ → ℝ) ↦
      rubinClockAdvance (rubinPickWinner p.2) p.2 := by
    rw [measurable_pi_iff]; intro w; rw [measurable_pi_iff]; intro k
    refine measurable_iff_comap_le.mpr fun B hB ↦ ?_
    rcases hB with ⟨B, hB, rfl⟩
    have heq :
        (fun p : (S → ℕ) × (S → ℕ → ℝ) ↦ rubinClockAdvance (rubinPickWinner p.2) p.2 w k) ⁻¹' B =
          ⋃ v : S, {p : (S → ℕ) × (S → ℕ → ℝ) | rubinPickWinner p.2 = v} ∩
            ((fun ω : S → ℕ → ℝ ↦ rubinClockAdvance v ω w k) ∘ Prod.snd) ⁻¹' B := by
      ext p; simp [Set.mem_iUnion]
    change MeasurableSet
      ((fun p : (S → ℕ) × (S → ℕ → ℝ) ↦ rubinClockAdvance (rubinPickWinner p.2) p.2 w k) ⁻¹' B)
    rw [heq]
    refine MeasurableSet.iUnion fun v ↦ (hv_set v).inter ?_
    have hw_meas : Measurable (fun ω : S → ℕ → ℝ ↦ ω w) := measurable_pi_apply w
    have hm_v : Measurable fun p : (S → ℕ) × (S → ℕ → ℝ) ↦ rubinClockAdvance v p.2 w k :=
      (measurable_pi_apply k).comp
        (hw_meas.comp ((measurable_rubinClockAdvance v).comp measurable_snd))
    exact hm_v hB
  exact h1.prodMk h2

private def rubinIter {S : Type*} [Fintype S] [Nonempty S] [DecidableEq S]
    (η₀ : S → ℕ) (n : ℕ) (ω : S → ℕ → ℝ) : (S → ℕ) × (S → ℕ → ℝ) :=
  (rubinStepPair^[n]) (η₀, ω)

private lemma measurable_rubinIter {S : Type*} [Fintype S] [Nonempty S] [DecidableEq S]
    (η₀ : S → ℕ) (n : ℕ) : Measurable (rubinIter η₀ n) := by
  have hiter : Measurable (rubinStepPair^[n] :
      (S → ℕ) × (S → ℕ → ℝ) → (S → ℕ) × (S → ℕ → ℝ)) := by
    induction n with
    | zero => exact measurable_id
    | succ n ih => simpa [Function.iterate_succ] using ih.comp measurable_rubinStepPair
  exact hiter.comp (measurable_const.prodMk measurable_id)

private def rubinTraj {S : Type*} [Fintype S] [Nonempty S] [DecidableEq S]
    (η₀ : S → ℕ) (ω : S → ℕ → ℝ) (n : ℕ) : S → ℕ := (rubinIter η₀ n ω).1

private def rubinClockAt {S : Type*} [Fintype S] [Nonempty S] [DecidableEq S]
    (η₀ : S → ℕ) (n : ℕ) (ω : S → ℕ → ℝ) : S → ℕ → ℝ := (rubinIter η₀ n ω).2

private def rubinChoiceAt {S : Type*} [Fintype S] [Nonempty S] [DecidableEq S]
    (η₀ : S → ℕ) (n : ℕ) (ω : S → ℕ → ℝ) : S := rubinPickWinner (rubinClockAt η₀ n ω)

private lemma rubinTraj_zero {S : Type*} [Fintype S] [Nonempty S] [DecidableEq S]
    (η₀ : S → ℕ) (ω : S → ℕ → ℝ) : rubinTraj η₀ ω 0 = η₀ := rfl

private lemma rubinClockAt_zero {S : Type*} [Fintype S] [Nonempty S] [DecidableEq S]
    (η₀ : S → ℕ) (ω : S → ℕ → ℝ) : rubinClockAt η₀ 0 ω = ω := rfl

private lemma rubinTraj_succ {S : Type*} [Fintype S] [Nonempty S] [DecidableEq S]
    (η₀ : S → ℕ) (ω : S → ℕ → ℝ) (n : ℕ) :
    rubinTraj η₀ ω (n + 1) = ballsInBinsAdd (rubinTraj η₀ ω n) (rubinChoiceAt η₀ n ω) := by
  simp [rubinTraj, rubinClockAt, rubinChoiceAt, rubinIter, Function.iterate_succ_apply',
    rubinStepPair]

private lemma rubinClockAt_succ {S : Type*} [Fintype S] [Nonempty S] [DecidableEq S]
    (η₀ : S → ℕ) (ω : S → ℕ → ℝ) (n : ℕ) :
    rubinClockAt η₀ (n + 1) ω =
      rubinClockAdvance (rubinChoiceAt η₀ n ω) (rubinClockAt η₀ n ω) := by
  simp [rubinClockAt, rubinChoiceAt, rubinIter, Function.iterate_succ_apply', rubinStepPair]

private lemma measurable_rubinTraj_coord {S : Type*} [Fintype S] [Nonempty S] [DecidableEq S]
    (η₀ : S → ℕ) (n : ℕ) : Measurable (fun ω : S → ℕ → ℝ ↦ rubinTraj η₀ ω n) :=
  measurable_fst.comp (measurable_rubinIter η₀ n)

private lemma measurable_rubinClockAt {S : Type*} [Fintype S] [Nonempty S] [DecidableEq S]
    (η₀ : S → ℕ) (n : ℕ) : Measurable (rubinClockAt η₀ n) :=
  measurable_snd.comp (measurable_rubinIter η₀ n)

private lemma rubinClockMeasure_restrict_prefix_map_clock {S : Type*} [Fintype S] [Nonempty S]
    [DecidableEq S] {f : ℕ → ℝ} (hf : ∀ k, 0 < f k) (η₀ : S → ℕ) :
    ∀ (n : ℕ) (w : Fin (n + 1) → (S → ℕ)),
      ((rubinClockMeasure fun v k ↦ f (η₀ v + k)).restrict
          {ω | ∀ i : Fin (n + 1), rubinTraj η₀ ω i.val = w i}).map (rubinClockAt η₀ n) =
        ((Measure.dirac η₀ {w 0}) *
            ∏ i : Fin n, ballsInBinsKernel f hf (w i.castSucc) {w i.succ}) •
          rubinClockMeasure fun v k ↦ f (w (Fin.last n) v + k) := by
  intro n
  induction n with
  | zero =>
    intro w
    by_cases hw : w 0 = η₀
    · have hset : {ω : S → ℕ → ℝ | ∀ i : Fin 1, rubinTraj η₀ ω i.val = w i} = Set.univ := by
        ext ω; simp [hw, rubinTraj_zero, Fin.forall_fin_one]
      rw [hset, Measure.restrict_univ,
        show (rubinClockAt η₀ 0 : (S → ℕ → ℝ) → S → ℕ → ℝ) = id from rfl, Measure.map_id]
      simp [hw]
    · have hset : {ω : S → ℕ → ℝ | ∀ i : Fin 1, rubinTraj η₀ ω i.val = w i} = ∅ := by
        ext ω; simp [rubinTraj_zero, Fin.forall_fin_one, Ne.symm hw]
      rw [hset, Measure.restrict_empty, Measure.map_zero]
      simp [Ne.symm hw]
  | succ n ih =>
    intro w
    let rates_n : S → ℕ → ℝ := fun v k ↦ f (w (Fin.last n).castSucc v + k)
    have hrates_n : ∀ v k, 0 < rates_n v k := fun v k ↦ hf _
    let _ : ∀ v k, IsProbabilityMeasure (expMeasure (rates_n v k)) :=
      fun v k ↦ isProbabilityMeasure_expMeasure (hrates_n v k)
    let _ : IsProbabilityMeasure (rubinClockMeasure rates_n) :=
      isProbabilityMeasure_rubinClockMeasure hrates_n
    let E_prev : Set (S → ℕ → ℝ) :=
      {ω | ∀ i : Fin (n + 1), rubinTraj η₀ ω i.val = w i.castSucc}
    have hE_prev : MeasurableSet E_prev := by
      have heq : E_prev = ⋂ i : Fin (n + 1),
          {ω | rubinTraj η₀ ω i.val = w i.castSucc} := by ext ω; simp [E_prev]
      rw [heq]
      exact MeasurableSet.iInter fun i ↦
        (measurable_rubinTraj_coord η₀ i.val) (measurableSet_singleton _)
    let mass_prev : ℝ≥0∞ := (Measure.dirac η₀ {w 0}) *
      ∏ i : Fin n, ballsInBinsKernel f hf (w i.castSucc.castSucc) {w i.succ.castSucc}
    have h_ih : ((rubinClockMeasure fun v k ↦ f (η₀ v + k)).restrict E_prev).map
        (rubinClockAt η₀ n) = mass_prev • rubinClockMeasure rates_n := by
      have h0 := ih (Fin.init w)
      have hset : {ω : S → ℕ → ℝ | ∀ i : Fin (n + 1), rubinTraj η₀ ω i.val = Fin.init w i} =
          E_prev := by ext ω; simp [E_prev, Fin.init]
      have hmass : (Measure.dirac η₀ {Fin.init w 0}) *
          ∏ i : Fin n, ballsInBinsKernel f hf (Fin.init w i.castSucc) {Fin.init w i.succ} =
          mass_prev := by simp [mass_prev, Fin.init, Fin.castSucc_succ]
      have hlast : (fun v k ↦ f (Fin.init w (Fin.last n) v + k)) = rates_n := by
        simp [rates_n, Fin.init]
      rw [hset, hmass, hlast] at h0
      exact h0
    have h_ae_eq : ∀ᵐ ω ∂((rubinClockMeasure fun v k ↦ f (η₀ v + k)).restrict E_prev),
        rubinTraj η₀ ω n = w (Fin.last n).castSucc := by
      rw [ae_iff]
      have hnull :
          {ω : S → ℕ → ℝ | ¬ rubinTraj η₀ ω n = w (Fin.last n).castSucc} ∩ E_prev = ∅ := by
        ext ω
        simp only [Set.mem_inter_iff, Set.mem_ofPred_eq, Set.mem_empty_iff_false, iff_false,
          not_and, E_prev]
        intro hne hprev
        exact hne (hprev (Fin.last n))
      rw [Measure.restrict_apply' hE_prev, hnull, measure_empty]
    have hsub : {ω : S → ℕ → ℝ | ∀ i : Fin (n + 2), rubinTraj η₀ ω i.val = w i} =
        {ω | rubinTraj η₀ ω (n + 1) = w (Fin.last (n + 1))} ∩ E_prev := by
      ext ω
      simp only [Set.mem_ofPred_eq, Set.mem_inter_iff, E_prev]
      exact ⟨fun h ↦ ⟨h (Fin.last (n + 1)), fun i ↦ h i.castSucc⟩,
        fun ⟨h2, h1⟩ i ↦ Fin.lastCases h2 (fun j ↦ h1 j) i⟩
    by_cases hstep : ∃ v₀ : S, w (Fin.last (n + 1)) = ballsInBinsAdd (w (Fin.last n).castSucc) v₀
    · rcases hstep with ⟨v₀, hv₀⟩
      have h_ae_win : ∀ᵐ ω ∂((rubinClockMeasure fun v k ↦ f (η₀ v + k)).restrict E_prev),
          rubinClockAt η₀ n ω ∈ ⋃ v : S, rubinClockWinsAt v := by
        have hm : MeasurableSet (⋃ v : S, rubinClockWinsAt v) :=
          MeasurableSet.iUnion fun v ↦ measurableSet_rubinClockWinsAt v
        have hcomp : rubinClockAt η₀ n ⁻¹' (⋃ v : S, rubinClockWinsAt v)ᶜ =
            {ω | ¬ rubinClockAt η₀ n ω ∈ ⋃ v : S, rubinClockWinsAt v} := rfl
        have hnull_u : (rubinClockMeasure rates_n) (⋃ v : S, rubinClockWinsAt v)ᶜ = 0 :=
          ae_iff.mp (ae_mem_iUnion_rubinClockWinsAt hrates_n)
        rw [ae_iff, ← hcomp, ← Measure.map_apply (measurable_rubinClockAt η₀ n) hm.compl, h_ih,
          smul_apply, smul_eq_mul, hnull_u, mul_zero]
      have hlast_ae :
          {ω : S → ℕ → ℝ | rubinTraj η₀ ω (n + 1) = w (Fin.last (n + 1))} =ᵐ[(rubinClockMeasure
              fun v k ↦ f (η₀ v + k)).restrict E_prev]
            rubinClockAt η₀ n ⁻¹' rubinClockWinsAt v₀ := by
        filter_upwards [h_ae_eq, h_ae_win] with ω hω_eq hω_win
        change rubinTraj η₀ ω (n + 1) = w (Fin.last (n + 1)) ↔
          rubinClockAt η₀ n ω ∈ rubinClockWinsAt v₀
        rw [rubinTraj_succ, hω_eq, hv₀, ballsInBinsAdd_inj]
        rcases Set.mem_iUnion.mp hω_win with ⟨u, hu⟩
        rw [rubinChoiceAt, rubinPickWinner_eq_of_mem hu]
        exact ⟨fun huv ↦ huv ▸ hu, fun hv ↦ by
          by_contra huv
          exact lt_asymm ((mem_rubinClockWinsAt.mp hu).2 v₀ (Ne.symm huv))
            ((mem_rubinClockWinsAt.mp hv).2 u huv)⟩
      have hres_eq : ((rubinClockMeasure fun v k ↦ f (η₀ v + k)).restrict
          {ω | ∀ i : Fin (n + 2), rubinTraj η₀ ω i.val = w i}) =
          ((rubinClockMeasure fun v k ↦ f (η₀ v + k)).restrict E_prev).restrict
            (rubinClockAt η₀ n ⁻¹' rubinClockWinsAt v₀) := by
        rw [hsub, ← Measure.restrict_restrict' hE_prev]
        exact Measure.restrict_congr_set hlast_ae
      have hcongr_adv : ∀ᵐ ω ∂(((rubinClockMeasure fun v k ↦ f (η₀ v + k)).restrict E_prev).restrict
          (rubinClockAt η₀ n ⁻¹' rubinClockWinsAt v₀)),
          rubinClockAt η₀ (n + 1) ω = rubinClockAdvance v₀ (rubinClockAt η₀ n ω) := by
        rw [ae_restrict_iff' ((measurable_rubinClockAt η₀ n) (measurableSet_rubinClockWinsAt v₀))]
        exact ae_of_all _ fun ω hω ↦ by
          rw [rubinClockAt_succ, rubinChoiceAt, rubinPickWinner_eq_of_mem hω]
      rw [hres_eq, Measure.map_congr hcongr_adv,
        show (fun x ↦ rubinClockAdvance v₀ (rubinClockAt η₀ n x)) =
          rubinClockAdvance v₀ ∘ rubinClockAt η₀ n from rfl,
        ← Measure.map_map (measurable_rubinClockAdvance v₀) (measurable_rubinClockAt η₀ n),
        ← Measure.restrict_map (measurable_rubinClockAt η₀ n) (measurableSet_rubinClockWinsAt v₀),
        h_ih, Measure.restrict_smul, Measure.map_smul,
        rubinClockMeasure_restrict_map_advance hrates_n v₀, smul_smul]
      · have hrates_eq : rubinShiftRates rates_n v₀ =
            fun v k ↦ f (w (Fin.last (n + 1)) v + k) := by
          funext v k; rw [hv₀]
          by_cases hv : v = v₀
          · subst hv; simp [rates_n, add_comm, add_left_comm]
          · simp [rates_n, hv]
        have hprod_eq : mass_prev * ENNReal.ofReal (rates_n v₀ 0 / ∑ z, rates_n z 0) =
            (Measure.dirac η₀ {w 0}) *
              ∏ i : Fin (n + 1), ballsInBinsKernel f hf (w i.castSucc) {w i.succ} := by
          rw [Fin.prod_univ_castSucc, ← mul_assoc]
          congr 1
          · have hsucc : (Fin.last n).succ = Fin.last (n + 1) := Fin.succ_last n
            rw [hsucc, hv₀, ballsInBinsKernel_apply_singleton_add]; simp [rates_n]
        rw [hrates_eq, hprod_eq]
      · exact (measurable_rubinClockAdvance v₀).aemeasurable
    · have hempty : ∀ᵐ ω ∂((rubinClockMeasure fun v k ↦ f (η₀ v + k)).restrict E_prev),
          rubinTraj η₀ ω (n + 1) ≠ w (Fin.last (n + 1)) := by
        filter_upwards [h_ae_eq] with ω hω
        rw [rubinTraj_succ, hω]
        exact fun heq ↦ hstep ⟨rubinChoiceAt η₀ n ω, heq.symm⟩
      have hzero_res : (rubinClockMeasure fun v k ↦ f (η₀ v + k)).restrict
          {ω | ∀ i : Fin (n + 2), rubinTraj η₀ ω i.val = w i} = 0 := by
        rw [hsub, ← Measure.restrict_restrict' hE_prev, Measure.restrict_eq_zero]
        simpa [not_not] using ae_iff.mp hempty
      have hker0 : ballsInBinsKernel f hf (w (Fin.last n).castSucc) {w (Fin.last (n + 1))} = 0 := by
        rw [ballsInBinsKernel_apply_singleton]
        exact ballsInBinsPMF_apply_of_forall_ne f hf _ _ fun v h ↦ hstep ⟨v, h⟩
      rw [hzero_res, Measure.map_zero, Fin.prod_univ_castSucc, Fin.succ_last, hker0,
        mul_zero, mul_zero, zero_smul]

private lemma hasLaw_rubinTraj {S : Type*} [Fintype S] [Nonempty S] [DecidableEq S]
    {f : ℕ → ℝ} (hf : ∀ k, 0 < f k) (η₀ : S → ℕ) :
    HasLaw (fun ω n ↦ rubinTraj η₀ ω n) (ballsInBinsLaw f hf η₀)
      (rubinClockMeasure fun v k ↦ f (η₀ v + k)) := by
  let P := rubinClockMeasure fun v k ↦ f (η₀ v + k)
  let _ : IsProbabilityMeasure P := isProbabilityMeasure_rubinClockMeasure fun v k ↦ hf _
  have hmeas : ∀ n, AEMeasurable (fun ω ↦ rubinTraj η₀ ω n) P :=
    fun n ↦ (measurable_rubinTraj_coord η₀ n).aemeasurable
  rw [ballsInBinsLaw_def,
    TauCeti.Probability.hasLaw_markovChainLaw_iff_prefixLaw_singleton
      (Measure.dirac η₀) (ballsInBinsKernel f hf) hmeas]
  intro n w
  have h1 := TauCeti.Probability.prefixLaw_singleton_eq_measure
    (X := fun k ω ↦ rubinTraj η₀ ω k) (fun i ↦ hmeas i.val) w
  have h2 := congrArg (fun ν : Measure (S → ℕ → ℝ) ↦ ν Set.univ)
    (rubinClockMeasure_restrict_prefix_map_clock hf η₀ n w)
  rw [Measure.map_apply (measurable_rubinClockAt η₀ n) MeasurableSet.univ, Set.preimage_univ,
    Measure.restrict_apply_univ, smul_apply, smul_eq_mul] at h2
  have _ : IsProbabilityMeasure (rubinClockMeasure fun v k ↦ f (w (Fin.last n) v + k)) :=
    isProbabilityMeasure_rubinClockMeasure fun v k ↦ hf _
  rw [measure_univ, mul_one] at h2
  rw [h1]
  simpa using h2

private lemma rubinTraj_invariant {S : Type*} [Fintype S] [Nonempty S] [DecidableEq S]
    (η₀ : S → ℕ) (ω : S → ℕ → ℝ) (hpos : ∀ v k, 0 < ω v k)
    (hne : ∀ u v : S, u ≠ v → ∀ a b : ℕ,
      (∑ i ∈ Finset.range (a + 1), ω u i) ≠ ∑ j ∈ Finset.range (b + 1), ω v j) :
    ∀ n : ℕ, ∃ T : ℝ, 0 ≤ T ∧
      (∀ v : S, η₀ v ≤ rubinTraj η₀ ω n v) ∧
      (∀ v : S, 0 < rubinClockAt η₀ n ω v 0) ∧
      (∀ v : S, T + rubinClockAt η₀ n ω v 0 =
        ∑ j ∈ Finset.range (rubinTraj η₀ ω n v - η₀ v + 1), ω v j) ∧
      (∀ v : S, ∀ k : ℕ, rubinClockAt η₀ n ω v (k + 1) =
        ω v (rubinTraj η₀ ω n v - η₀ v + (k + 1))) := by
  intro n
  induction n with
  | zero =>
    refine ⟨0, le_rfl, fun _ ↦ le_rfl, fun v ↦ hpos v 0, fun v ↦ ?_, fun v k ↦ ?_⟩ <;>
      simp [rubinTraj_zero, rubinClockAt_zero]
  | succ n ih =>
    rcases ih with ⟨T, hT, hle, hc_pos, hsum, htail⟩
    have hc_ne : ∀ u v : S, u ≠ v → rubinClockAt η₀ n ω u 0 ≠ rubinClockAt η₀ n ω v 0 := by
      intro u v huv h
      exact hne u v huv _ _ ((hsum u).symm.trans (by rw [h]; exact hsum v))
    obtain ⟨v₀, _, hv₀_min⟩ := Finset.exists_min_image Finset.univ
      (fun v : S ↦ rubinClockAt η₀ n ω v 0) Finset.univ_nonempty
    have hwin : rubinClockAt η₀ n ω ∈ rubinClockWinsAt v₀ := mem_rubinClockWinsAt.mpr
      ⟨hc_pos v₀, fun w hw ↦ lt_of_le_of_ne (hv₀_min w (Finset.mem_univ w)) (hc_ne v₀ w hw.symm)⟩
    have hpick : rubinChoiceAt η₀ n ω = v₀ := rubinPickWinner_eq_of_mem hwin
    refine ⟨T + rubinClockAt η₀ n ω v₀ 0, add_nonneg hT (hc_pos v₀).le, ?_, ?_, ?_, ?_⟩
    · intro v; rw [rubinTraj_succ, hpick]
      by_cases hv : v = v₀
      · subst hv; rw [ballsInBinsAdd_apply_self]; exact Nat.le_add_right_of_le (hle v)
      · simp [hv, hle v]
    · intro v; rw [rubinClockAt_succ, hpick]
      by_cases hv : v = v₀
      · subst hv; rw [rubinClockAdvance_apply_self, htail v 0]; exact hpos v _
      · rw [rubinClockAdvance_apply_zero_of_ne v₀ _ hv]
        exact sub_pos.mpr ((mem_rubinClockWinsAt.mp hwin).2 v hv)
    · intro v; rw [rubinTraj_succ, rubinClockAt_succ, hpick]
      by_cases hv : v = v₀
      · subst hv
        have hidx : rubinTraj η₀ ω n v + 1 - η₀ v = rubinTraj η₀ ω n v - η₀ v + 1 :=
          Nat.sub_add_comm (hle v)
        rw [ballsInBinsAdd_apply_self, rubinClockAdvance_apply_self, htail v 0, hidx,
          Finset.sum_range_succ, ← hsum v]
      · rw [ballsInBinsAdd_apply_of_ne _ _ hv, rubinClockAdvance_apply_zero_of_ne v₀ _ hv]
        linarith [hsum v]
    · intro v k; rw [rubinTraj_succ, rubinClockAt_succ, hpick]
      by_cases hv : v = v₀
      · subst hv
        have hidx : rubinTraj η₀ ω n v + 1 - η₀ v = rubinTraj η₀ ω n v - η₀ v + 1 :=
          Nat.sub_add_comm (hle v)
        rw [ballsInBinsAdd_apply_self, rubinClockAdvance_apply_self, htail v (k + 1), hidx]
        ring_nf
      · rw [ballsInBinsAdd_apply_of_ne _ _ hv, rubinClockAdvance_apply_succ_of_ne v₀ _ hv k,
          htail v k]

end RubinCoupling

/-! ### 4. Main monopoly theorems and concrete witness -/

section MainTheorems

/-- **Rubin's Balls-in-Bins Monopoly Theorem.** On a finite nonempty bin set `S`, if the strictly
positive feedback `f : ℕ → ℝ` satisfies `∑ k, (f k)⁻¹ < ∞`, then for every initial configuration
`η₀ : S → ℕ`, the balls-in-bins Markov chain concentrates its total probability `1` on the monopoly
event. -/
theorem ballsInBinsLaw_monopolyEvent_eq_one
    {S : Type*} [Fintype S] [Nonempty S] [DecidableEq S]
    {f : ℕ → ℝ} (hf : ∀ k, 0 < f k) (hsum : Summable fun k ↦ (f k)⁻¹) (η₀ : S → ℕ) :
    ballsInBinsLaw f hf η₀ (ballsInBinsMonopolyEvent S) = 1 := by
  let rates : S → ℕ → ℝ := fun v k ↦ f (η₀ v + k)
  have hrates : ∀ v k, 0 < rates v k := fun v k ↦ hf _
  let P := rubinClockMeasure rates
  let _ : IsProbabilityMeasure P := isProbabilityMeasure_rubinClockMeasure hrates
  have hrates_sum : ∀ v : S, Summable fun k ↦ (rates v k)⁻¹ := fun v ↦
    ((summable_nat_add_iff (η₀ v)).mpr hsum).congr fun k ↦ by simp [rates, add_comm]
  have htsum_ne : ∀ᵐ ω ∂P, ∀ u v : S, u ≠ v → (∑' k, ω u k) ≠ ∑' k, ω v k := by
    simp_rw [ae_all_iff]; intro u v huv
    exact ae_tsum_ne_tsum_rubinClockMeasure hrates huv (hrates_sum u) (hrates_sum v)
  have hsummable : ∀ᵐ ω ∂P, ∀ v : S, Summable (ω v) :=
    ae_all_iff.mpr fun v ↦ ae_summable_rubinClockMeasure hrates (hrates_sum v)
  have hae_mono : ∀ᵐ ω ∂P, (fun n ↦ rubinTraj η₀ ω n) ∈ ballsInBinsMonopolyEvent S := by
    filter_upwards [ae_pos_rubinClockMeasure hrates, ae_partialSum_ne_rubinClockMeasure hrates,
      hsummable, htsum_ne] with ω hpos hne hsum_ω htsum_ω
    rw [ballsInBinsMonopolyEvent_iff_exists]
    obtain ⟨w₀, _, hw₀_min⟩ := Finset.exists_min_image Finset.univ
      (fun v : S ↦ ∑' k, ω v k) Finset.univ_nonempty
    have hw₀_lt : ∀ v : S, v ≠ w₀ → (∑' k, ω w₀ k) < ∑' k, ω v k := fun v hv ↦
      lt_of_le_of_ne (hw₀_min v (Finset.mem_univ v)) (htsum_ω w₀ v hv.symm)
    have hbound_exists : ∀ v : S, v ≠ w₀ →
        ∃ M : ℕ, (∑' k, ω w₀ k) < ∑ j ∈ Finset.range (M + 1), ω v j := fun v hv ↦
      ((((hsum_ω v).hasSum.tendsto_sum_nat).comp (Filter.tendsto_add_atTop_nat 1)).eventually
        (eventually_gt_nhds (hw₀_lt v hv))).exists
    let M : S → ℕ := fun v ↦ if h : v ≠ w₀ then Classical.choose (hbound_exists v h) else 0
    have hM_spec : ∀ v : S, v ≠ w₀ →
        (∑' k, ω w₀ k) < ∑ j ∈ Finset.range (M v + 1), ω v j := fun v hv ↦ by
      simpa [M, hv] using Classical.choose_spec (hbound_exists v hv)
    have hinv := rubinTraj_invariant η₀ ω hpos hne
    have h_choice_bound : ∀ n : ℕ, ∀ v : S, v ≠ w₀ → rubinTraj η₀ ω n v - η₀ v ≤ M v := by
      intro n
      induction n with
      | zero => intro v _; simp [rubinTraj_zero]
      | succ n ihn =>
        intro v hv
        rcases hinv n with ⟨T, _, hle, hc_pos, hsum_n, _⟩
        have hstep_le : ∀ w : S,
            ∑ j ∈ Finset.range (rubinTraj η₀ ω n (rubinChoiceAt η₀ n ω) -
              η₀ (rubinChoiceAt η₀ n ω) + 1), ω (rubinChoiceAt η₀ n ω) j ≤
            ∑ j ∈ Finset.range (rubinTraj η₀ ω n w - η₀ w + 1), ω w j := by
          intro w
          have hc_ne : ∀ a b : S, a ≠ b → rubinClockAt η₀ n ω a 0 ≠ rubinClockAt η₀ n ω b 0 :=
            fun a b hab heq ↦ hne a b hab _ _ ((hsum_n a).symm.trans (by rw [heq]; exact hsum_n b))
          obtain ⟨u, _, hu_min⟩ := Finset.exists_min_image Finset.univ
            (fun a : S ↦ rubinClockAt η₀ n ω a 0) Finset.univ_nonempty
          have hwin_u : rubinClockAt η₀ n ω ∈ rubinClockWinsAt u := mem_rubinClockWinsAt.mpr
            ⟨hc_pos u, fun b hb ↦ lt_of_le_of_ne (hu_min b (Finset.mem_univ b)) (hc_ne u b hb.symm)⟩
          rw [rubinChoiceAt, rubinPickWinner_eq_of_mem hwin_u, ← hsum_n u, ← hsum_n w]
          exact add_le_add (le_refl T) (hu_min w (Finset.mem_univ w))
        rw [rubinTraj_succ]
        by_cases hpick : rubinChoiceAt η₀ n ω = v
        · rw [hpick, ballsInBinsAdd_apply_self]
          have hlt_eq : rubinTraj η₀ ω n v - η₀ v < M v := by
            refine lt_of_le_of_ne (ihn v hv) fun heq_M ↦ ?_
            have hle_w₀ := hstep_le w₀
            rw [hpick, heq_M] at hle_w₀
            exact not_lt_of_ge (hle_w₀.trans
              ((hsum_ω w₀).sum_le_tsum _ fun j _ ↦ (hpos w₀ j).le)) (hM_spec v hv)
          have hle_n := hle v
          omega
        · rw [ballsInBinsAdd_apply_of_ne _ _ (Ne.symm hpick)]; exact ihn v hv
    let N : ℕ → ℕ := fun n ↦ ∑ v ∈ Finset.univ.erase w₀, (rubinTraj η₀ ω n v - η₀ v)
    have hN_mono : Monotone N := monotone_nat_of_le_succ fun n ↦ Finset.sum_le_sum fun v _ ↦ by
      rw [rubinTraj_succ]
      by_cases hv : v = rubinChoiceAt η₀ n ω
      · rw [hv, ballsInBinsAdd_apply_self]; omega
      · rw [ballsInBinsAdd_apply_of_ne _ _ hv]
    have hN_bound : ∀ n : ℕ, N n ≤ ∑ v ∈ Finset.univ.erase w₀, M v := fun n ↦
      Finset.sum_le_sum fun v hv ↦ h_choice_bound n v (Finset.ne_of_mem_erase hv)
    obtain ⟨m, hm⟩ : ∃ m : ℕ, ∀ n ≥ m, N n = N m := by
      have hne_set : (Set.range N).Nonempty := ⟨N 0, 0, rfl⟩
      have hbdd : BddAbove (Set.range N) :=
        ⟨∑ v ∈ Finset.univ.erase w₀, M v, by rintro _ ⟨n, rfl⟩; exact hN_bound n⟩
      obtain ⟨m, hm_eq⟩ := Nat.sSup_mem hne_set hbdd
      exact ⟨m, fun n hn ↦ le_antisymm (by rw [hm_eq]; exact le_csSup hbdd ⟨n, rfl⟩) (hN_mono hn)⟩
    refine ⟨w₀, m, fun n hn ↦ ?_⟩
    rw [rubinTraj_succ]
    suffices hch : rubinChoiceAt η₀ n ω = w₀ by rw [hch]
    by_contra hne_w₀
    have hN_lt : N n < N (n + 1) := by
      refine Finset.sum_lt_sum (fun v _ ↦ ?_)
        ⟨rubinChoiceAt η₀ n ω, Finset.mem_erase.mpr ⟨hne_w₀, Finset.mem_univ _⟩, ?_⟩
      · rw [rubinTraj_succ]
        by_cases hv : v = rubinChoiceAt η₀ n ω
        · rw [hv, ballsInBinsAdd_apply_self]; omega
        · rw [ballsInBinsAdd_apply_of_ne _ _ hv]
      · rw [rubinTraj_succ, ballsInBinsAdd_apply_self]
        have hle_n := (hinv n).choose_spec.2.1 (rubinChoiceAt η₀ n ω)
        omega
    have h1 := hm n hn; have h2 := hm (n + 1) (Nat.le_succ_of_le hn)
    omega
  have hlaw := hasLaw_rubinTraj hf η₀
  have htraj_meas : Measurable (fun ω n ↦ rubinTraj η₀ ω n) :=
    measurable_pi_iff.mpr fun n ↦ measurable_rubinTraj_coord η₀ n
  rw [← hlaw.map_eq, Measure.map_apply htraj_meas (measurableSet_ballsInBinsMonopolyEvent S)]
  exact (ae_iff_prob_eq_one ((measurableSet_ballsInBinsMonopolyEvent S).mem.comp htraj_meas)).mp
    hae_mono

/-- On a subsingleton bin type `S` (`|S| = 1`), monopoly holds almost surely for every strictly
positive feedback function `f` without requiring summability of `(f k)⁻¹`. -/
theorem ballsInBinsLaw_monopolyEvent_subsingleton
    {S : Type*} [Fintype S] [Nonempty S] [Subsingleton S] [DecidableEq S]
    (f : ℕ → ℝ) (hf : ∀ k, 0 < f k) (η₀ : S → ℕ) :
    ballsInBinsLaw f hf η₀ (ballsInBinsMonopolyEvent S) = 1 := by
  have hae : ∀ᵐ ξ ∂ballsInBinsLaw f hf η₀, ξ ∈ ballsInBinsMonopolyEvent S := by
    filter_upwards [ae_pure_add_ballsInBinsLaw f hf η₀] with ξ ⟨_, hstep⟩
    rw [ballsInBinsMonopolyEvent_iff_exists]
    let w₀ := Classical.arbitrary S
    refine ⟨w₀, 0, fun n _ ↦ ?_⟩
    rcases hstep n with ⟨v, hv⟩
    rwa [Subsingleton.elim v w₀] at hv
  exact (mem_ae_iff_prob_eq_one (measurableSet_ballsInBinsMonopolyEvent S)).mp hae

/-- Concrete non-degenerate monopoly witness on `Fin 2` with quadratic feedback
`f k = (k + 1) ^ 2`: the process exhibits monopoly with probability `1`, and starting from the zero
state `(0, 0)` each bin is selected at step `1` with probability `1 / 2`. -/
theorem ballsInBinsLaw_quadratic_monopoly_fin_two (η₀ : Fin 2 → ℕ) :
    ballsInBinsLaw (fun k : ℕ ↦ ((k + 1 : ℝ) ^ 2)) (fun _ ↦ by positivity) η₀
        (ballsInBinsMonopolyEvent (Fin 2)) = 1 ∧
      ballsInBinsKernel (fun k : ℕ ↦ ((k + 1 : ℝ) ^ 2)) (fun _ ↦ by positivity)
        (fun _ : Fin 2 ↦ 0) {ballsInBinsAdd (fun _ : Fin 2 ↦ 0) 0} = ENNReal.ofReal (1 / 2) := by
  have hsum : Summable fun k : ℕ ↦ (((k + 1 : ℝ) ^ 2)⁻¹) := by
    have h2 : Summable fun n : ℕ ↦ ((n : ℝ) ^ (2 : ℝ))⁻¹ :=
      Real.summable_nat_rpow_inv.mpr (by norm_num : (1 : ℝ) < 2)
    have h2' : Summable fun n : ℕ ↦ ((n : ℝ) ^ 2)⁻¹ := h2.congr fun n ↦ by simp
    exact ((summable_nat_add_iff 1).mpr h2').congr fun k ↦ by simp
  refine ⟨ballsInBinsLaw_monopolyEvent_eq_one (fun _ ↦ by positivity) hsum η₀, ?_⟩
  rw [ballsInBinsKernel_apply_singleton_add]; norm_num

end MainTheorems
end ProbabilityTheory
end
end
