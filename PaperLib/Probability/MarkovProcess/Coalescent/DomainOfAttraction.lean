module

public import PaperLib.Probability.MarkovProcess.Coalescent.Cannings
public import PaperLib.Probability.MarkovProcess.Coalescent.Convergence
public import PaperLib.Probability.MarkovProcess.Coalescent.Exchangeable

import Mathlib.Analysis.SpecialFunctions.Gamma.Beta
import Mathlib.MeasureTheory.Integral.Bochner.Set
import TauCeti.Probability.Distributions.Beta.Basic

/-!
# Domains of Attraction of Continuous- and Discrete-Time Exchangeable Coalescents

This module formalizes the Möhle–Sagitov convergence criteria (Möhle 2000; Möhle and Sagitov 2001;
Möhle 2010; Schweinsberg 2003) for ancestral processes of exchangeable coalescent families into
continuous-time Pitman–Sagitov $\Lambda$-coalescents on `SkorokhodSpace (FinPartition n)` and
discrete-time coalescent chains on `ℕ → FinPartition n`:

* **Finite-partition time-scaled CTMC convergence & ancestral path laws**:
  `ProbabilityTheory.tendsto_finPartition_timeScaleCadlag_ctmcPathLaw`,
  `ProbabilityTheory.ancestralScaledMeasure`, `ProbabilityTheory.ancestralScaledProbMeasure`,
  `ProbabilityTheory.ancestralDiscreteProbMeasure`,
  `ProbabilityTheory.InContinuousDomainOfAttraction`, and
  `ProbabilityTheory.InDiscreteDomainOfAttraction`.
* **Consistency alternating-sum approximation & $\Lambda$-coalescent domain of attraction**:
  `ProbabilityTheory.IsCoalescentProbFamily.abs_sub_alternatingSum_le_simultaneous` expresses
  single-merger collision probabilities $\Phi_{1 + s}(m, 1, \dots, 1)$ as alternating binomial
  sums of $\Phi_1(m + i)$ up to a constant multiple of the simultaneous pair-merger probability
  $\Phi_2(2, 2)$, yielding `ProbabilityTheory.inContinuousDomainOfAttraction_lambdaCoalescentLaw`.
* **Continuous-time specializations & Cannings Wright–Fisher witness**:
  `ProbabilityTheory.inContinuousDomainOfAttraction_kingmanCoalescentLaw`,
  `ProbabilityTheory.inContinuousDomainOfAttraction_kingmanCoalescentLaw_of_mixedMultinomial`,
  `ProbabilityTheory.inContinuousDomainOfAttraction_betaCoalescentLaw`,
  `ProbabilityTheory.inContinuousDomainOfAttraction_bolthausenSznitmanCoalescentLaw`, and
  `ProbabilityTheory.inContinuousDomainOfAttraction_wrightFisher`.
* **Discrete-time domain of attraction theorems**:
  `ProbabilityTheory.inDiscreteDomainOfAttraction_discreteCoalescentLaw`,
  `ProbabilityTheory.inDiscreteDomainOfAttraction_poissonDirichletZero`, and
  `ProbabilityTheory.inDiscreteDomainOfAttraction_starShaped`.

## Main declarations

* `ProbabilityTheory.tendsto_finPartition_timeScaleCadlag_ctmcPathLaw`: Skorokhod $J_1$ weak
  convergence of time-scaled `discreteCoalescentLaw` path measures to `ctmcPathLaw`.
* `ProbabilityTheory.ancestralScaledMeasure`, `ProbabilityTheory.ancestralScaledProbMeasure`,
  `ProbabilityTheory.ancestralDiscreteProbMeasure`: scaled continuous-time and unscaled
  discrete-time ancestral coalescent laws.
* `ProbabilityTheory.InContinuousDomainOfAttraction`,
  `ProbabilityTheory.InDiscreteDomainOfAttraction`: domain-of-attraction predicates for sequences
  of collision probability families across all finite sample sizes `n ≥ 1`.
* `ProbabilityTheory.IsCoalescentProbFamily.abs_sub_alternatingSum_le_simultaneous`:
  consistency-based alternating-sum approximation for single-merger probabilities.
* `ProbabilityTheory.inContinuousDomainOfAttraction_lambdaCoalescentLaw` and its Kingman,
  mixed-multinomial Kingman, $\mathrm{Beta}(2 - \alpha, \alpha)$, Bolthausen–Sznitman, and
  Wright–Fisher specializations.
* `ProbabilityTheory.inDiscreteDomainOfAttraction_discreteCoalescentLaw`,
  `ProbabilityTheory.inDiscreteDomainOfAttraction_poissonDirichletZero`,
  `ProbabilityTheory.inDiscreteDomainOfAttraction_starShaped`: weak convergence in
  `ProbabilityMeasure (ℕ → FinPartition n)` to discrete-time exchangeable coalescents.

## Formalization notes

None.

## References

* Thierry Huillet, Martin Möhle, *Asymptotic genealogies for a class of generalized
  Wright-Fisher models*, arXiv:2106.10939 (2021) (source licensed under CC BY 4.0).
-/

public section

open Filter MeasureTheory Set TopologicalSpace
open scoped ENNReal NNReal Matrix Topology

namespace ProbabilityTheory

/-! ### 1. Finite-partition time-scaled CTMC convergence and ancestral law definitions -/

section DomainOfAttractionDefs

/-- **Finite-partition time-scaled CTMC convergence**: if `Φ N` is a coalescent collision
probability family for every `N`, `c N > 0` tends to `0`, `Q` is a conservative Markov generator on
`FinPartition n`, and `(coalescentTransitionMatrix (Φ N) n π π') / c N → Q π π'` for all
`π ≠ π'`, then the time-scaled càdlàg path laws of `discreteCoalescentLaw (Φ N) (hΦ N) n hn`
converge weakly in `ProbabilityMeasure (SkorokhodSpace (FinPartition n))` to
`ctmcPathLaw Q hQ ⊥`. -/
theorem tendsto_finPartition_timeScaleCadlag_ctmcPathLaw
    {Φ : ℕ → (j : ℕ) → (Fin j → ℕ) → ℝ} (hΦ : ∀ N, IsCoalescentProbFamily (Φ N))
    {n : ℕ} (hn : 1 ≤ n) {Q : Matrix (FinPartition n) (FinPartition n) ℝ}
    (hQ : Q.IsMarkovGenerator) {c : ℕ → ℝ} (hc_pos : ∀ N, 0 < c N)
    (hc_zero : Tendsto c atTop (𝓝 0))
    (hlim : ∀ π π' : FinPartition n, π ≠ π' →
      Tendsto (fun N ↦ coalescentTransitionMatrix (Φ N) n π π' / c N) atTop (𝓝 (Q π π'))) :
    Tendsto
      (fun N ↦
        ((discreteCoalescentLaw (Φ N) (hΦ N) n hn).map
          (timeScaleCadlag (1 / c N) (one_div_nonneg.mpr (hc_pos N).le))).toProbabilityMeasure)
      atTop
      (𝓝 (ctmcPathLaw Q hQ (⊥ : FinPartition n)).toProbabilityMeasure) :=
  tendsto_timeScaledMarkovChain_ctmcPathLaw (⊥ : FinPartition n) hQ hc_pos hc_zero
    (fun N ↦ (hΦ N).isStochasticMatrix_coalescentTransitionMatrix hn) hlim

/-- Time-scaled ancestral coalescent path measure on `SkorokhodSpace (FinPartition n)` at time
scale `1 / c`, when `Φ` is a coalescent collision probability family, `1 ≤ n`, and `0 < c`;
defaults to `0` off this domain. -/
@[expose] noncomputable def ancestralScaledMeasure (Φ : (j : ℕ) → (Fin j → ℕ) → ℝ) (n : ℕ) (c : ℝ) :
    Measure (SkorokhodSpace (FinPartition n)) := by
  classical
  exact if h : IsCoalescentProbFamily Φ ∧ 1 ≤ n ∧ 0 < c then
    (discreteCoalescentLaw Φ h.1 n h.2.1).map
      (timeScaleCadlag (1 / c) (one_div_nonneg.mpr h.2.2.le))
  else 0

/-- Unfolding formula for `ProbabilityTheory.ancestralScaledMeasure`. -/
lemma ancestralScaledMeasure_def (Φ : (j : ℕ) → (Fin j → ℕ) → ℝ) (n : ℕ) (c : ℝ) :
    ancestralScaledMeasure Φ n c =
      by
        classical
        exact if h : IsCoalescentProbFamily Φ ∧ 1 ≤ n ∧ 0 < c then
          (discreteCoalescentLaw Φ h.1 n h.2.1).map
            (timeScaleCadlag (1 / c) (one_div_nonneg.mpr h.2.2.le))
        else 0 := rfl

@[simp] lemma ancestralScaledMeasure_of_valid {Φ : (j : ℕ) → (Fin j → ℕ) → ℝ}
    (hΦ : IsCoalescentProbFamily Φ) {n : ℕ} (hn : 1 ≤ n) {c : ℝ} (hc : 0 < c) :
    ancestralScaledMeasure Φ n c =
      (discreteCoalescentLaw Φ hΦ n hn).map
        (timeScaleCadlag (1 / c) (one_div_nonneg.mpr hc.le)) := by
  classical
  simpa [ancestralScaledMeasure] using dite_eq_left_of_eq_true (eq_true ⟨hΦ, hn, hc⟩)

/-- `ancestralScaledMeasure Φ n c` is a probability measure whenever `IsCoalescentProbFamily Φ`,
`1 ≤ n`, and `0 < c`. -/
theorem isProbabilityMeasure_ancestralScaledMeasure {Φ : (j : ℕ) → (Fin j → ℕ) → ℝ}
    (hΦ : IsCoalescentProbFamily Φ) {n : ℕ} (hn : 1 ≤ n) {c : ℝ} (hc : 0 < c) :
    IsProbabilityMeasure (ancestralScaledMeasure Φ n c) := by
  rw [ancestralScaledMeasure_of_valid hΦ hn hc]
  exact (Measure.isProbabilityMeasure_map_iff
    (measurable_timeScaleCadlag _ _).aemeasurable).mpr inferInstance

/-- Canonical `ProbabilityMeasure (SkorokhodSpace (FinPartition n))` wrapper for the time-scaled
ancestral process; equals `ancestralScaledMeasure Φ n c` when valid and `Measure.dirac default`
otherwise. -/
@[expose] noncomputable def ancestralScaledProbMeasure (Φ : (j : ℕ) → (Fin j → ℕ) → ℝ) (n : ℕ)
    (c : ℝ) : ProbabilityMeasure (SkorokhodSpace (FinPartition n)) := by
  classical
  exact if h : IsCoalescentProbFamily Φ ∧ 1 ≤ n ∧ 0 < c then
    @Measure.toProbabilityMeasure _ _ (ancestralScaledMeasure Φ n c)
      (isProbabilityMeasure_ancestralScaledMeasure h.1 h.2.1 h.2.2)
  else ⟨Measure.dirac default, Measure.dirac.isProbabilityMeasure⟩

/-- Unfolding formula for `ProbabilityTheory.ancestralScaledProbMeasure`. -/
lemma ancestralScaledProbMeasure_def (Φ : (j : ℕ) → (Fin j → ℕ) → ℝ) (n : ℕ) (c : ℝ) :
    ancestralScaledProbMeasure Φ n c =
      by
        classical
        exact if h : IsCoalescentProbFamily Φ ∧ 1 ≤ n ∧ 0 < c then
          @Measure.toProbabilityMeasure _ _ (ancestralScaledMeasure Φ n c)
            (isProbabilityMeasure_ancestralScaledMeasure h.1 h.2.1 h.2.2)
        else ⟨Measure.dirac default, Measure.dirac.isProbabilityMeasure⟩ := rfl

lemma ancestralScaledProbMeasure_coe_of_valid {Φ : (j : ℕ) → (Fin j → ℕ) → ℝ}
    (hΦ : IsCoalescentProbFamily Φ) {n : ℕ} (hn : 1 ≤ n) {c : ℝ} (hc : 0 < c) :
    (ancestralScaledProbMeasure Φ n c : Measure (SkorokhodSpace (FinPartition n))) =
      (discreteCoalescentLaw Φ hΦ n hn).map
        (timeScaleCadlag (1 / c) (one_div_nonneg.mpr hc.le)) := by
  classical
  have hdef : ancestralScaledProbMeasure Φ n c =
      @Measure.toProbabilityMeasure _ _ (ancestralScaledMeasure Φ n c)
        (isProbabilityMeasure_ancestralScaledMeasure hΦ hn hc) :=
    dite_eq_left_of_eq_true (eq_true ⟨hΦ, hn, hc⟩)
  rw [hdef, Measure.coe_toProbabilityMeasure, ancestralScaledMeasure_of_valid hΦ hn hc]

@[simp] lemma ancestralScaledProbMeasure_eq_toProbabilityMeasure
    {Φ : (j : ℕ) → (Fin j → ℕ) → ℝ}
    (hΦ : IsCoalescentProbFamily Φ) {n : ℕ} (hn : 1 ≤ n) {c : ℝ} (hc : 0 < c) :
    ancestralScaledProbMeasure Φ n c =
      ((discreteCoalescentLaw Φ hΦ n hn).map
        (timeScaleCadlag (1 / c) (one_div_nonneg.mpr hc.le))).toProbabilityMeasure :=
  ProbabilityMeasure.toMeasure_injective (ancestralScaledProbMeasure_coe_of_valid hΦ hn hc)

/-- Canonical `ProbabilityMeasure (ℕ → FinPartition n)` wrapper for the discrete-time ancestral
process `discreteCoalescentLaw Φ hΦ n hn` when `IsCoalescentProbFamily Φ` and `1 ≤ n`. -/
@[expose] noncomputable def ancestralDiscreteProbMeasure (Φ : (j : ℕ) → (Fin j → ℕ) → ℝ)
    (n : ℕ) : ProbabilityMeasure (ℕ → FinPartition n) := by
  classical
  exact if h : IsCoalescentProbFamily Φ ∧ 1 ≤ n then
    @Measure.toProbabilityMeasure _ _ (discreteCoalescentLaw Φ h.1 n h.2) inferInstance
  else ⟨Measure.dirac default, Measure.dirac.isProbabilityMeasure⟩

/-- Unfolding formula for `ProbabilityTheory.ancestralDiscreteProbMeasure`. -/
lemma ancestralDiscreteProbMeasure_def (Φ : (j : ℕ) → (Fin j → ℕ) → ℝ) (n : ℕ) :
    ancestralDiscreteProbMeasure Φ n =
      by
        classical
        exact if h : IsCoalescentProbFamily Φ ∧ 1 ≤ n then
          @Measure.toProbabilityMeasure _ _ (discreteCoalescentLaw Φ h.1 n h.2) inferInstance
        else ⟨Measure.dirac default, Measure.dirac.isProbabilityMeasure⟩ := rfl

lemma ancestralDiscreteProbMeasure_coe_of_valid {Φ : (j : ℕ) → (Fin j → ℕ) → ℝ}
    (hΦ : IsCoalescentProbFamily Φ) {n : ℕ} (hn : 1 ≤ n) :
    (ancestralDiscreteProbMeasure Φ n : Measure (ℕ → FinPartition n)) =
      discreteCoalescentLaw Φ hΦ n hn := by
  classical
  have hdef : ancestralDiscreteProbMeasure Φ n =
      @Measure.toProbabilityMeasure _ _ (discreteCoalescentLaw Φ hΦ n hn) inferInstance :=
    dite_eq_left_of_eq_true (eq_true ⟨hΦ, hn⟩)
  rw [hdef, Measure.coe_toProbabilityMeasure]

@[simp] lemma ancestralDiscreteProbMeasure_eq_toProbabilityMeasure
    {Φ : (j : ℕ) → (Fin j → ℕ) → ℝ}
    (hΦ : IsCoalescentProbFamily Φ) {n : ℕ} (hn : 1 ≤ n) :
    ancestralDiscreteProbMeasure Φ n = (discreteCoalescentLaw Φ hΦ n hn).toProbabilityMeasure :=
  ProbabilityMeasure.toMeasure_injective (ancestralDiscreteProbMeasure_coe_of_valid hΦ hn)

/-- A sequence of collision probability families `Φ N` lies in the **continuous-time domain of
attraction** of a continuous-time coalescent family `limitLaw` along time scales `c N` if `Φ N` is
eventually a `IsCoalescentProbFamily`, `c N` is eventually positive with `c N → 0`, every
`limitLaw n` (`n ≥ 1`) is a probability measure, and for every `n ≥ 1` the time-scaled ancestral
path laws `ancestralScaledProbMeasure (Φ N) n (c N)` converge weakly in
`ProbabilityMeasure (SkorokhodSpace (FinPartition n))` to `(limitLaw n).toProbabilityMeasure`. -/
@[expose] def InContinuousDomainOfAttraction
    (Φ : ℕ → (j : ℕ) → (Fin j → ℕ) → ℝ) (c : ℕ → ℝ)
    (limitLaw : ∀ n : ℕ, Measure (SkorokhodSpace (FinPartition n))) : Prop :=
  (∀ᶠ N in atTop, IsCoalescentProbFamily (Φ N) ∧ 0 < c N) ∧
    Tendsto c atTop (𝓝 0) ∧
    (∀ (n : ℕ), 1 ≤ n → IsProbabilityMeasure (limitLaw n)) ∧
    ∀ (n : ℕ), 1 ≤ n → ∀ [IsProbabilityMeasure (limitLaw n)],
      Tendsto (fun N ↦ ancestralScaledProbMeasure (Φ N) n (c N)) atTop
        (𝓝 (limitLaw n).toProbabilityMeasure)

/-- Characterization of `ProbabilityTheory.InContinuousDomainOfAttraction`. -/
@[simp] lemma inContinuousDomainOfAttraction_iff
    {Φ : ℕ → (j : ℕ) → (Fin j → ℕ) → ℝ} {c : ℕ → ℝ}
    {limitLaw : ∀ n : ℕ, Measure (SkorokhodSpace (FinPartition n))} :
    InContinuousDomainOfAttraction Φ c limitLaw ↔
      (∀ᶠ N in atTop, IsCoalescentProbFamily (Φ N) ∧ 0 < c N) ∧
        Tendsto c atTop (𝓝 0) ∧
        (∀ (n : ℕ), 1 ≤ n → IsProbabilityMeasure (limitLaw n)) ∧
        ∀ (n : ℕ), 1 ≤ n → ∀ [IsProbabilityMeasure (limitLaw n)],
          Tendsto (fun N ↦ ancestralScaledProbMeasure (Φ N) n (c N)) atTop
            (𝓝 (limitLaw n).toProbabilityMeasure) := Iff.rfl

/-- A sequence of collision probability families `Φ N` lies in the **discrete-time domain of
attraction** of a discrete-time coalescent family `limitLaw` if `Φ N` is eventually a
`IsCoalescentProbFamily`, every `limitLaw n hn` (`n ≥ 1`) is a probability measure, and for every
`n ≥ 1` the discrete ancestral laws `ancestralDiscreteProbMeasure (Φ N) n` converge weakly in
`ProbabilityMeasure (ℕ → FinPartition n)` to `(limitLaw n hn).toProbabilityMeasure`. -/
@[expose] def InDiscreteDomainOfAttraction
    (Φ : ℕ → (j : ℕ) → (Fin j → ℕ) → ℝ)
    (limitLaw : ∀ (n : ℕ), 1 ≤ n → Measure (ℕ → FinPartition n)) : Prop :=
  (∀ᶠ N in atTop, IsCoalescentProbFamily (Φ N)) ∧
    (∀ (n : ℕ) (hn : 1 ≤ n), IsProbabilityMeasure (limitLaw n hn)) ∧
    ∀ (n : ℕ) (hn : 1 ≤ n) [IsProbabilityMeasure (limitLaw n hn)],
      Tendsto (fun N ↦ ancestralDiscreteProbMeasure (Φ N) n) atTop
        (𝓝 (limitLaw n hn).toProbabilityMeasure)

/-- Characterization of `ProbabilityTheory.InDiscreteDomainOfAttraction`. -/
@[simp] lemma inDiscreteDomainOfAttraction_iff
    {Φ : ℕ → (j : ℕ) → (Fin j → ℕ) → ℝ}
    {limitLaw : ∀ (n : ℕ), 1 ≤ n → Measure (ℕ → FinPartition n)} :
    InDiscreteDomainOfAttraction Φ limitLaw ↔
      (∀ᶠ N in atTop, IsCoalescentProbFamily (Φ N)) ∧
        (∀ (n : ℕ) (hn : 1 ≤ n), IsProbabilityMeasure (limitLaw n hn)) ∧
        ∀ (n : ℕ) (hn : 1 ≤ n) [IsProbabilityMeasure (limitLaw n hn)],
          Tendsto (fun N ↦ ancestralDiscreteProbMeasure (Φ N) n) atTop
            (𝓝 (limitLaw n hn).toProbabilityMeasure) := Iff.rfl

end DomainOfAttractionDefs

/-! ### 2. Consistency alternating-sum identity and Möhle–Sagitov $\Lambda$-convergence -/

section LambdaDomainOfAttraction

private lemma apply_cons_succ {Φ : (j : ℕ) → (Fin j → ℕ) → ℝ}
    (hΦ : IsCoalescentProbFamily Φ) (m s : ℕ) (hm : 1 ≤ m) :
    Φ (s + 2) (Fin.cons m (fun _ : Fin (s + 1) ↦ 1)) =
      Φ (s + 1) (Fin.cons m (fun _ : Fin s ↦ 1)) -
        Φ (s + 1) (Fin.cons (m + 1) (fun _ : Fin s ↦ 1)) -
        ∑ r : Fin s,
          Φ (s + 1) (Fin.cons m (Function.update (fun _ : Fin s ↦ 1) r 2)) := by
  have hcons_pos : ∀ i : Fin (s + 1), 1 ≤ Fin.cons (α := fun _ ↦ ℕ) m (fun _ : Fin s ↦ 1) i :=
    Fin.cases hm (fun _ ↦ le_rfl)
  have hrec := hΦ.consistent (s + 1) (Fin.cons m (fun _ : Fin s ↦ 1)) hcons_pos
  have hsnoc : Φ (s + 2) (Fin.snoc (Fin.cons m (fun _ : Fin s ↦ 1)) 1) =
      Φ (s + 2) (Fin.cons m (fun _ : Fin (s + 1) ↦ 1)) := by
    congr 1; ext i
    refine Fin.lastCases ?_ (fun j ↦ ?_) i
    · simp [Fin.snoc_last]
    · rw [Fin.snoc_castSucc]
      refine Fin.cases rfl (fun _ ↦ rfl) j
  have hsum_upd :
      (∑ i : Fin (s + 1),
        Φ (s + 1) (Function.update (Fin.cons (α := fun _ ↦ ℕ) m (fun _ : Fin s ↦ 1)) i
          (Fin.cons (α := fun _ ↦ ℕ) m (fun _ : Fin s ↦ 1) i + 1))) =
        Φ (s + 1) (Fin.cons (m + 1) (fun _ : Fin s ↦ 1)) +
          ∑ r : Fin s, Φ (s + 1) (Fin.cons m (Function.update (fun _ : Fin s ↦ 1) r 2)) := by
    rw [Fin.sum_univ_succ]
    congr 1
    · congr 1; ext i; refine Fin.cases rfl (fun _ ↦ rfl) i
    · refine Finset.sum_congr rfl fun r _ ↦ ?_
      congr 1; ext i
      refine Fin.cases ?_ (fun t ↦ ?_) i
      · rw [Function.update_of_ne (Fin.succ_ne_zero r).symm]; rfl
      · by_cases htr : t = r
        · subst htr; simp
        · rw [Function.update_of_ne (Fin.succ_inj.ne.mpr htr), Fin.cons_succ, Fin.cons_succ,
            Function.update_of_ne htr]
  rw [hsnoc, hsum_upd] at hrec
  linarith

/-- **Consistency alternating-sum approximation for single mergers**: for any `s : ℕ`, there exists
a combinatorial constant `C : ℕ` depending only on `s` such that for every coalescent collision
probability family `Φ` and every `m ≥ 2`, the single-merger probability
`Φ (s + 1) (Fin.cons m (fun _ : Fin s ↦ 1))` differs from the alternating binomial sum
`∑ i ∈ Finset.range (s + 1), (-1) ^ i * s.choose i * Φ 1 ![m + i]` by at most
`C * Φ 2 ![2, 2]`. -/
theorem IsCoalescentProbFamily.abs_sub_alternatingSum_le_simultaneous :
    ∀ s : ℕ, ∃ C : ℕ, ∀ {Φ : (j : ℕ) → (Fin j → ℕ) → ℝ}, IsCoalescentProbFamily Φ →
      ∀ m : ℕ, 2 ≤ m →
        |Φ (s + 1) (Fin.cons m (fun _ : Fin s ↦ 1)) -
            ∑ i ∈ Finset.range (s + 1),
              (-1 : ℝ) ^ i * (s.choose i : ℝ) * Φ 1 ![m + i]| ≤
          (C : ℝ) * Φ 2 ![2, 2]
  | 0 => ⟨0, fun {Φ} _ m _ ↦ by
    have h1 : Φ (0 + 1) (Fin.cons m (fun _ : Fin 0 ↦ 1)) = Φ 1 ![m] := by
      congr 1; ext i; fin_cases i; rfl
    simp [h1]⟩
  | s + 1 => by
    obtain ⟨C, hC⟩ := IsCoalescentProbFamily.abs_sub_alternatingSum_le_simultaneous s
    refine ⟨2 * C + s, fun {Φ} hΦ m hm ↦ ?_⟩
    have hm1 : 1 ≤ m := by omega
    have hm_succ : 2 ≤ m + 1 := by omega
    have hrec := apply_cons_succ hΦ m s hm1
    let S : ℕ → ℕ → ℝ := fun r k ↦
      ∑ i ∈ Finset.range (r + 1), (-1 : ℝ) ^ i * (r.choose i : ℝ) * Φ 1 ![k + i]
    have hbinom : S (s + 1) m = S s m - S s (m + 1) := by
      dsimp only [S]
      have h1 : ∑ i ∈ Finset.range (s + 2),
          (-1 : ℝ) ^ i * ((s + 1).choose i : ℝ) * Φ 1 ![m + i] =
          Φ 1 ![m] + ∑ i ∈ Finset.range (s + 1),
            (-1 : ℝ) ^ (i + 1) * ((s + 1).choose (i + 1) : ℝ) * Φ 1 ![m + (i + 1)] := by
        rw [Finset.sum_range_succ']
        simp [add_comm]
      have hsplit_left :
          ∑ i ∈ Finset.range (s + 1), (-1 : ℝ) ^ i * (s.choose i : ℝ) * Φ 1 ![m + i] =
            Φ 1 ![m] + ∑ i ∈ Finset.range s,
              (-1 : ℝ) ^ (i + 1) * (s.choose (i + 1) : ℝ) * Φ 1 ![m + (i + 1)] := by
        rw [Finset.sum_range_succ']
        simp [add_comm]
      have hsplit_right :
          ∑ i ∈ Finset.range (s + 1), (-1 : ℝ) ^ i * (s.choose i : ℝ) * Φ 1 ![m + 1 + i] =
            ∑ i ∈ Finset.range s, (-1 : ℝ) ^ i * (s.choose i : ℝ) * Φ 1 ![m + (i + 1)] +
              (-1 : ℝ) ^ s * (s.choose s : ℝ) * Φ 1 ![m + (s + 1)] := by
        rw [Finset.sum_range_succ]
        refine congrArg₂ (· + ·) (Finset.sum_congr rfl fun i _ ↦ ?_) ?_
        · rw [show m + 1 + i = m + (i + 1) by omega]
        · rw [show m + 1 + s = m + (s + 1) by omega]
      have hmid :
          ∑ i ∈ Finset.range (s + 1),
            (-1 : ℝ) ^ (i + 1) * ((s + 1).choose (i + 1) : ℝ) * Φ 1 ![m + (i + 1)] =
            (∑ i ∈ Finset.range s,
              (-1 : ℝ) ^ (i + 1) * (s.choose (i + 1) : ℝ) * Φ 1 ![m + (i + 1)]) -
              (∑ i ∈ Finset.range s, (-1 : ℝ) ^ i * (s.choose i : ℝ) * Φ 1 ![m + (i + 1)]) -
              (-1 : ℝ) ^ s * (s.choose s : ℝ) * Φ 1 ![m + (s + 1)] := by
        rw [Finset.sum_range_succ]
        have hsum_step :
            ∑ i ∈ Finset.range s,
              (-1 : ℝ) ^ (i + 1) * ((s + 1).choose (i + 1) : ℝ) * Φ 1 ![m + (i + 1)] =
              ∑ i ∈ Finset.range s,
                ((-1 : ℝ) ^ (i + 1) * (s.choose (i + 1) : ℝ) * Φ 1 ![m + (i + 1)] -
                  (-1 : ℝ) ^ i * (s.choose i : ℝ) * Φ 1 ![m + (i + 1)]) := by
          refine Finset.sum_congr rfl fun i _ ↦ ?_
          rw [Nat.choose_succ_succ, Nat.cast_add, pow_succ]
          ring
        rw [hsum_step, Finset.sum_sub_distrib, Nat.choose_self, Nat.choose_self, Nat.cast_one,
          pow_succ]
        ring
      rw [h1, hsplit_left, hsplit_right, hmid]
      ring
    have herr_bnd : ∀ r : Fin s,
        0 ≤ Φ (s + 1) (Fin.cons m (Function.update (fun _ : Fin s ↦ 1) r 2)) ∧
        Φ (s + 1) (Fin.cons m (Function.update (fun _ : Fin s ↦ 1) r 2)) ≤ Φ 2 ![2, 2] := by
      intro r
      have hkpos : ∀ i : Fin (s + 1),
          1 ≤ Fin.cons (α := fun _ ↦ ℕ) m (Function.update (fun _ : Fin s ↦ 1) r 2) i := by
        refine Fin.cases hm1 (fun j ↦ ?_)
        by_cases hj : j = r <;> simp [hj]
      refine ⟨hΦ.nonneg _ _ hkpos, ?_⟩
      let σ : Equiv.Perm (Fin (s + 1)) := Equiv.swap 1 r.succ
      have hperm := hΦ.perm (s + 1) σ
        (Fin.cons (α := fun _ ↦ ℕ) m (Function.update (fun _ : Fin s ↦ 1) r 2))
      rw [← hperm]
      have h2le : 2 ≤ s + 1 := by have := r.isLt; omega
      refine hΦ.mono h2le (fun i ↦ by fin_cases i <;> norm_num) (fun i ↦ hkpos (σ i)) ?_
      rintro ⟨i, hi⟩
      rcases i with _ | i
      · have h0ne1 : (0 : Fin (s + 1)) ≠ 1 := by
          intro h; have := congrArg Fin.val h; simp [Nat.mod_eq_of_lt h2le] at this
        have h0ne2 : (0 : Fin (s + 1)) ≠ r.succ := (Fin.succ_ne_zero r).symm
        have hσ0 : σ 0 = 0 := Equiv.swap_apply_of_ne_of_ne h0ne1 h0ne2
        change 2 ≤ Fin.cons (α := fun _ ↦ ℕ) m (Function.update (fun _ : Fin s ↦ 1) r 2) (σ 0)
        rw [hσ0]
        exact hm
      · have hi0 : i = 0 := by omega
        subst hi0
        have hσ1 : σ 1 = r.succ := Equiv.swap_apply_left _ _
        have hcast1 : Fin.castLE h2le ⟨1, hi⟩ = (1 : Fin (s + 1)) :=
          Fin.ext (by simp [Nat.mod_eq_of_lt h2le])
        change 2 ≤ Fin.cons (α := fun _ ↦ ℕ) m (Function.update (fun _ : Fin s ↦ 1) r 2)
          (σ (Fin.castLE h2le ⟨1, hi⟩))
        rw [hcast1, hσ1]
        simp
    have hsum_abs : |∑ r : Fin s,
        Φ (s + 1) (Fin.cons m (Function.update (fun _ : Fin s ↦ 1) r 2))| ≤
        (s : ℝ) * Φ 2 ![2, 2] := by
      rw [abs_of_nonneg (Finset.sum_nonneg fun r _ ↦ (herr_bnd r).1)]
      calc ∑ r : Fin s, Φ (s + 1) (Fin.cons m (Function.update (fun _ : Fin s ↦ 1) r 2))
          ≤ ∑ _r : Fin s, Φ 2 ![2, 2] := Finset.sum_le_sum fun r _ ↦ (herr_bnd r).2
        _ = (s : ℝ) * Φ 2 ![2, 2] := by simp
    have h1 := hC hΦ m hm
    have h2 := hC hΦ (m + 1) hm_succ
    have hdiff : Φ (s + 2) (Fin.cons m (fun _ : Fin (s + 1) ↦ 1)) - S (s + 1) m =
        (Φ (s + 1) (Fin.cons m (fun _ : Fin s ↦ 1)) - S s m) -
          (Φ (s + 1) (Fin.cons (m + 1) (fun _ : Fin s ↦ 1)) - S s (m + 1)) -
          ∑ r : Fin s, Φ (s + 1) (Fin.cons m (Function.update (fun _ : Fin s ↦ 1) r 2)) := by
      rw [hrec, hbinom]; ring
    change |Φ (s + 2) (Fin.cons m (fun _ : Fin (s + 1) ↦ 1)) - S (s + 1) m| ≤
      ((2 * C + s : ℕ) : ℝ) * Φ 2 ![2, 2]
    rw [hdiff]
    have htri : ∀ a b c : ℝ, |a - b - c| ≤ |a| + |b| + |c| := fun a b c ↦
      (abs_sub _ _).trans (add_le_add (abs_sub _ _) le_rfl)
    refine (htri _ _ _).trans ?_
    push_cast
    linarith

private lemma two_le_of_not_single_merger {n : ℕ} {π π' : FinPartition n} (hlt : π < π')
    (hnot : ¬ ∃ i₀ : Fin π'.numBlocks,
      FinPartition.mergerSizes π π' i₀ = π.numBlocks + 1 - π'.numBlocks ∧
        ∀ i : Fin π'.numBlocks, i ≠ i₀ → FinPartition.mergerSizes π π' i = 1) :
    ∃ i₁ i₂ : Fin π'.numBlocks, i₁ ≠ i₂ ∧
      2 ≤ FinPartition.mergerSizes π π' i₁ ∧ 2 ≤ FinPartition.mergerSizes π π' i₂ := by
  have hle : π ≤ π' := hlt.le
  have hnb_lt : π'.numBlocks < π.numBlocks := by
    have hanti := FinPartition.numBlocks_anti hle
    rcases eq_or_lt_of_le hanti with heq | hlt_nb
    · exact absurd (FinPartition.eq_of_le_of_numBlocks_eq hle heq) hlt.ne
    · exact hlt_nb
  have hsum := FinPartition.sum_mergerSizes hle
  have h1le := FinPartition.one_le_mergerSizes hle
  obtain ⟨i₁, hi₁⟩ : ∃ i₁ : Fin π'.numBlocks, 2 ≤ FinPartition.mergerSizes π π' i₁ := by
    by_contra! hlt2
    have hall1 : ∀ i : Fin π'.numBlocks, FinPartition.mergerSizes π π' i = 1 := fun i ↦ by
      have := h1le i; have := hlt2 i; omega
    have hsum1 : ∑ i : Fin π'.numBlocks, FinPartition.mergerSizes π π' i = π'.numBlocks := by
      simp_rw [hall1, Finset.sum_const, Finset.card_univ, Fintype.card_fin, smul_eq_mul, mul_one]
    omega
  obtain ⟨i₂, hi₂ne, hi₂⟩ : ∃ i₂ : Fin π'.numBlocks,
      i₂ ≠ i₁ ∧ 2 ≤ FinPartition.mergerSizes π π' i₂ := by
    by_contra! hle1
    have hother : ∀ i : Fin π'.numBlocks, i ≠ i₁ → FinPartition.mergerSizes π π' i = 1 :=
      fun i hi ↦ by have := h1le i; have := hle1 i hi; omega
    have hsplit := Finset.add_sum_erase Finset.univ (FinPartition.mergerSizes π π')
      (Finset.mem_univ i₁)
    have herase : ∑ i ∈ Finset.univ.erase i₁, FinPartition.mergerSizes π π' i =
        π'.numBlocks - 1 := by
      rw [Finset.sum_congr rfl fun i hi ↦ hother i (Finset.ne_of_mem_erase hi),
        Finset.sum_const, Finset.card_erase_of_mem (Finset.mem_univ i₁), Finset.card_univ,
        Fintype.card_fin, smul_eq_mul, mul_one]
    have hi₁_eq : FinPartition.mergerSizes π π' i₁ = π.numBlocks + 1 - π'.numBlocks := by
      have hpos : 1 ≤ π'.numBlocks := by
        rcases Fin.pos_iff_nonempty.mpr ⟨i₁⟩ with hpos; exact hpos
      omega
    exact hnot ⟨i₁, hi₁_eq, hother⟩
  exact ⟨i₁, i₂, hi₂ne.symm, hi₁, hi₂⟩

private lemma alternating_integral_eq_lambdaMergerRate (Λ : Measure ℝ) [IsFiniteMeasure Λ]
    (m s : ℕ) (hm : 2 ≤ m) :
    (∑ i ∈ Finset.range (s + 1),
      (-1 : ℝ) ^ i * (s.choose i : ℝ) *
        ∫ x in Icc (0 : ℝ) 1, x ^ (m + i - 2) ∂Λ) =
      lambdaMergerRate Λ (m + s) m := by
  have hm_le : m ≤ m + s := Nat.le_add_right m s
  rw [lambdaMergerRate_def, ite_eq_left_of_eq_true _ _ (eq_true ⟨hm, hm_le⟩)]
  have hint : ∀ i : ℕ, IntegrableOn (fun x : ℝ ↦ (-1 : ℝ) ^ i * (s.choose i : ℝ) * x ^ (m + i - 2))
      (Icc 0 1) Λ := fun i ↦ by
    refine Integrable.of_bound
      ((measurable_const.mul ((measurable_id.pow_const _))).aestronglyMeasurable)
      ((s.choose i : ℝ)) (ae_restrict_of_forall_mem measurableSet_Icc fun x hx ↦ ?_)
    rw [Real.norm_eq_abs, abs_mul, abs_mul, abs_pow, abs_neg, abs_one, one_pow, one_mul,
      Nat.abs_cast, abs_pow, abs_of_nonneg hx.1]
    calc (s.choose i : ℝ) * x ^ (m + i - 2)
        ≤ (s.choose i : ℝ) * 1 ^ (m + i - 2) :=
          mul_le_mul_of_nonneg_left (pow_le_pow_left₀ hx.1 hx.2 _) (Nat.cast_nonneg _)
      _ = (s.choose i : ℝ) := by simp
  have hsum_int :
      (∑ i ∈ Finset.range (s + 1),
        (-1 : ℝ) ^ i * (s.choose i : ℝ) * ∫ x in Icc (0 : ℝ) 1, x ^ (m + i - 2) ∂Λ) =
        ∫ x in Icc (0 : ℝ) 1,
          ∑ i ∈ Finset.range (s + 1),
            (-1 : ℝ) ^ i * (s.choose i : ℝ) * x ^ (m + i - 2) ∂Λ := by
    calc (∑ i ∈ Finset.range (s + 1),
          (-1 : ℝ) ^ i * (s.choose i : ℝ) * ∫ x in Icc (0 : ℝ) 1, x ^ (m + i - 2) ∂Λ)
        = ∑ i ∈ Finset.range (s + 1),
            ∫ x in Icc (0 : ℝ) 1, (-1 : ℝ) ^ i * (s.choose i : ℝ) * x ^ (m + i - 2) ∂Λ :=
          Finset.sum_congr rfl fun i _ ↦ (integral_const_mul _ _).symm
      _ = ∫ x in Icc (0 : ℝ) 1,
            ∑ i ∈ Finset.range (s + 1),
              (-1 : ℝ) ^ i * (s.choose i : ℝ) * x ^ (m + i - 2) ∂Λ :=
          (integral_finsetSum (Finset.range (s + 1)) fun i _ ↦ hint i).symm
  rw [hsum_int]
  refine setIntegral_congr_fun measurableSet_Icc fun x _ ↦ ?_
  have hbin : (1 - x) ^ s =
      ∑ i ∈ Finset.range (s + 1), (-1 : ℝ) ^ i * (s.choose i : ℝ) * x ^ i := by
    have h := add_pow (-x) (1 : ℝ) s
    rw [show -x + 1 = 1 - x by ring] at h
    rw [h]
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    rw [neg_pow, one_pow, mul_one]
    ring
  rw [show m + s - m = s by omega, hbin, Finset.mul_sum]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  rw [show m + i - 2 = (m - 2) + i by omega, pow_add]
  ring

private lemma lambdaOffDiagRate_eq_lambdaMergerRate (Λ : Measure ℝ) {n : ℕ}
    {π π' : FinPartition n} (hlt : π < π')
    (hm_ge : π.numBlocks + 1 - π'.numBlocks ≥ 2)
    (i₀ : Fin π'.numBlocks)
    (hi₀ : FinPartition.mergerSizes π π' i₀ = π.numBlocks + 1 - π'.numBlocks)
    (hother : ∀ i : Fin π'.numBlocks, i ≠ i₀ → FinPartition.mergerSizes π π' i = 1) :
    lambdaOffDiagRate Λ π π' =
      lambdaMergerRate Λ π.numBlocks (π.numBlocks + 1 - π'.numBlocks) := by
  have hdef : lambdaOffDiagRate Λ π π' =
      (by
        classical
        exact if π < π' ∧ π.numBlocks + 1 - π'.numBlocks ≥ 2 ∧
          ∃ i₀ : Fin π'.numBlocks, FinPartition.mergerSizes π π' i₀ =
            π.numBlocks + 1 - π'.numBlocks ∧
            ∀ i : Fin π'.numBlocks, i ≠ i₀ → FinPartition.mergerSizes π π' i = 1 then
          lambdaMergerRate Λ π.numBlocks (π.numBlocks + 1 - π'.numBlocks) else 0) := rfl
  rw [hdef]
  classical
  exact ite_eq_left_of_eq_true _ _ (eq_true ⟨hlt, hm_ge, i₀, hi₀, hother⟩)

private lemma lambdaOffDiagRate_eq_zero (Λ : Measure ℝ) {n : ℕ} {π π' : FinPartition n}
    (hneg : ¬ (π < π' ∧ π.numBlocks + 1 - π'.numBlocks ≥ 2 ∧
      ∃ i₀ : Fin π'.numBlocks, FinPartition.mergerSizes π π' i₀ =
        π.numBlocks + 1 - π'.numBlocks ∧
        ∀ i : Fin π'.numBlocks, i ≠ i₀ → FinPartition.mergerSizes π π' i = 1)) :
    lambdaOffDiagRate Λ π π' = 0 := by
  have hdef : lambdaOffDiagRate Λ π π' =
      (by
        classical
        exact if π < π' ∧ π.numBlocks + 1 - π'.numBlocks ≥ 2 ∧
          ∃ i₀ : Fin π'.numBlocks, FinPartition.mergerSizes π π' i₀ =
            π.numBlocks + 1 - π'.numBlocks ∧
            ∀ i : Fin π'.numBlocks, i ≠ i₀ → FinPartition.mergerSizes π π' i = 1 then
          lambdaMergerRate Λ π.numBlocks (π.numBlocks + 1 - π'.numBlocks) else 0) := rfl
  rw [hdef]
  classical
  exact ite_eq_right_of_eq_false _ _ (eq_false hneg)

/-- **Möhle–Sagitov convergence theorem to a $\Lambda$-coalescent**: if `Λ` is a finite Borel
measure on `ℝ`, `Φ N` is eventually a coalescent collision probability family, `c N > 0` tends to
`0`, every single-merger probability satisfies
`Φ N 1 ![k] / c N → ∫ x in Icc 0 1, x ^ (k - 2) ∂Λ` for `k ≥ 2`, and simultaneous pair-merger
probabilities satisfy `Φ N 2 ![2, 2] / c N → 0`, then `Φ` lies in the continuous-time domain of
attraction of `lambdaCoalescentLaw Λ` with time scaling `c`. -/
theorem inContinuousDomainOfAttraction_lambdaCoalescentLaw
    (Λ : Measure ℝ) [IsFiniteMeasure Λ]
    {Φ : ℕ → (j : ℕ) → (Fin j → ℕ) → ℝ} {c : ℕ → ℝ}
    (hvalid : ∀ᶠ N in atTop, IsCoalescentProbFamily (Φ N) ∧ 0 < c N)
    (hc_zero : Tendsto c atTop (𝓝 0))
    (hsingle : ∀ k : ℕ, 2 ≤ k →
      Tendsto (fun N ↦ Φ N 1 ![k] / c N) atTop
        (𝓝 (∫ x in Icc (0 : ℝ) 1, x ^ (k - 2) ∂Λ)))
    (hsimul : Tendsto (fun N ↦ Φ N 2 ![2, 2] / c N) atTop (𝓝 0)) :
    InContinuousDomainOfAttraction Φ c (lambdaCoalescentLaw Λ) := by
  refine ⟨hvalid, hc_zero, fun n _ ↦ inferInstance, fun n hn _ ↦ ?_⟩
  obtain ⟨N₀, hN₀⟩ := eventually_atTop.mp hvalid
  let Φ' : ℕ → (j : ℕ) → (Fin j → ℕ) → ℝ := fun N ↦ Φ (N + N₀)
  let c' : ℕ → ℝ := fun N ↦ c (N + N₀)
  have hΦ' : ∀ N, IsCoalescentProbFamily (Φ' N) := fun N ↦ (hN₀ (N + N₀) (by omega)).1
  have hc'_pos : ∀ N, 0 < c' N := fun N ↦ (hN₀ (N + N₀) (by omega)).2
  have hc'_zero : Tendsto c' atTop (𝓝 0) :=
    hc_zero.comp (tendsto_add_atTop_nat N₀)
  have hsingle' : ∀ k : ℕ, 2 ≤ k →
      Tendsto (fun N ↦ Φ' N 1 ![k] / c' N) atTop
        (𝓝 (∫ x in Icc (0 : ℝ) 1, x ^ (k - 2) ∂Λ)) := fun k hk ↦
    (hsingle k hk).comp (tendsto_add_atTop_nat N₀)
  have hsimul' : Tendsto (fun N ↦ Φ' N 2 ![2, 2] / c' N) atTop (𝓝 0) :=
    hsimul.comp (tendsto_add_atTop_nat N₀)
  have hlim_gen : ∀ π π' : FinPartition n, π ≠ π' →
      Tendsto (fun N ↦ coalescentTransitionMatrix (Φ' N) n π π' / c' N) atTop
        (𝓝 (lambdaCoalescentGenerator Λ n π π')) := by
    intro π π' hne
    rw [lambdaCoalescentGenerator_of_ne Λ hne]
    by_cases hlt : π < π'
    · by_cases hsingle_m : π.numBlocks + 1 - π'.numBlocks ≥ 2 ∧
          ∃ i₀ : Fin π'.numBlocks, FinPartition.mergerSizes π π' i₀ =
            π.numBlocks + 1 - π'.numBlocks ∧
            ∀ i : Fin π'.numBlocks, i ≠ i₀ → FinPartition.mergerSizes π π' i = 1
      · obtain ⟨hm_ge, i₀, hi₀, hother⟩ := hsingle_m
        let m : ℕ := π.numBlocks + 1 - π'.numBlocks
        let s : ℕ := π'.numBlocks - 1
        have hnb_pos : 1 ≤ π'.numBlocks := by
          rcases Fin.pos_iff_nonempty.mpr ⟨i₀⟩ with hpos; exact hpos
        have hs1 : s + 1 = π'.numBlocks := by omega
        have hms : m + s = π.numBlocks := by
          have hanti := FinPartition.numBlocks_anti hlt.le
          omega
        have htrans_eq : ∀ N, coalescentTransitionMatrix (Φ' N) n π π' =
            Φ' N (s + 1) (Fin.cons m (fun _ : Fin s ↦ 1)) := fun N ↦ by
          rw [coalescentTransitionMatrix_of_le (Φ' N) hlt.le]
          let σ : Equiv.Perm (Fin π'.numBlocks) := Equiv.swap ⟨0, hnb_pos⟩ i₀
          have hperm := (hΦ' N).perm π'.numBlocks σ (FinPartition.mergerSizes π π')
          rw [← hperm]
          refine (hΦ' N).congr_cast hs1.symm _ _ fun r ↦ ?_
          have hforall : ∀ q : Fin (s + 1),
              Fin.cons (α := fun _ ↦ ℕ) m (fun _ : Fin s ↦ 1) q =
                FinPartition.mergerSizes π π' (σ (q.cast hs1)) := by
            intro q
            refine Fin.cases ?_ (fun t ↦ ?_) q
            · have h0_cast : ((0 : Fin (s + 1)).cast hs1) = (⟨0, hnb_pos⟩ : Fin π'.numBlocks) :=
                rfl
              rw [h0_cast, Equiv.swap_apply_left]
              exact hi₀.symm
            · have ht_ne : (t.succ.cast hs1) ≠ (⟨0, hnb_pos⟩ : Fin π'.numBlocks) := by
                simp [Fin.ext_iff]
              have hswap_ne : σ (t.succ.cast hs1) ≠ i₀ := by
                intro heq
                have := Equiv.injective σ (heq.trans (Equiv.swap_apply_left ⟨0, hnb_pos⟩ i₀).symm)
                exact ht_ne this
              exact (hother _ hswap_ne).symm
          simpa [Function.comp_apply] using (hforall (r.cast hs1.symm)).symm
        have hrate_eq : lambdaOffDiagRate Λ π π' = lambdaMergerRate Λ (m + s) m := by
          rw [lambdaOffDiagRate_eq_lambdaMergerRate Λ hlt hm_ge i₀ hi₀ hother, hms]
        rw [hrate_eq]
        simp_rw [htrans_eq]
        obtain ⟨C, hC⟩ := IsCoalescentProbFamily.abs_sub_alternatingSum_le_simultaneous s
        let S_N : ℕ → ℝ := fun N ↦
          ∑ i ∈ Finset.range (s + 1),
            (-1 : ℝ) ^ i * (s.choose i : ℝ) * (Φ' N 1 ![m + i] / c' N)
        have hS_lim : Tendsto S_N atTop (𝓝 (lambdaMergerRate Λ (m + s) m)) := by
          rw [← alternating_integral_eq_lambdaMergerRate Λ m s hm_ge]
          refine tendsto_finsetSum _ fun i _ ↦ ?_
          exact (hsingle' (m + i) (by omega)).const_mul _
        have hbound_ev : ∀ N, |Φ' N (s + 1) (Fin.cons m (fun _ : Fin s ↦ 1)) / c' N - S_N N| ≤
            (C : ℝ) * (Φ' N 2 ![2, 2] / c' N) := fun N ↦ by
          have hc_pos := hc'_pos N
          have hsub : Φ' N (s + 1) (Fin.cons m (fun _ : Fin s ↦ 1)) / c' N - S_N N =
              (Φ' N (s + 1) (Fin.cons m (fun _ : Fin s ↦ 1)) -
                ∑ i ∈ Finset.range (s + 1), (-1 : ℝ) ^ i * (s.choose i : ℝ) * Φ' N 1 ![m + i]) /
                c' N := by
            dsimp only [S_N]
            rw [sub_div, Finset.sum_div]
            refine congrArg (fun x : ℝ ↦ Φ' N (s + 1) (Fin.cons m (fun _ : Fin s ↦ 1)) / c' N - x)
              (Finset.sum_congr rfl fun i _ ↦ ?_)
            ring
          rw [hsub, abs_div, abs_of_pos hc_pos, div_le_iff₀ hc_pos]
          calc |Φ' N (s + 1) (Fin.cons m (fun _ : Fin s ↦ 1)) -
                ∑ i ∈ Finset.range (s + 1), (-1 : ℝ) ^ i * (s.choose i : ℝ) * Φ' N 1 ![m + i]|
              ≤ (C : ℝ) * Φ' N 2 ![2, 2] := hC (hΦ' N) m hm_ge
            _ = (C : ℝ) * (Φ' N 2 ![2, 2] / c' N) * c' N := by
                field_simp [hc_pos.ne']
        have hdiff_zero : Tendsto
            (fun N ↦ Φ' N (s + 1) (Fin.cons m (fun _ : Fin s ↦ 1)) / c' N - S_N N)
            atTop (𝓝 0) := by
          rw [tendsto_zero_iff_abs_tendsto_zero]
          refine tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds
            (by simpa using hsimul'.const_mul (C : ℝ)) (fun _ ↦ abs_nonneg _) hbound_ev
        simpa using hdiff_zero.add hS_lim
      · have hnot_single : ¬ ∃ i₀ : Fin π'.numBlocks,
            FinPartition.mergerSizes π π' i₀ = π.numBlocks + 1 - π'.numBlocks ∧
              ∀ i : Fin π'.numBlocks, i ≠ i₀ → FinPartition.mergerSizes π π' i = 1 := by
          intro hex
          rcases hex with ⟨i₀, hi₀, hother⟩
          have hanti := FinPartition.numBlocks_anti hlt.le
          have hnb_ne : π'.numBlocks ≠ π.numBlocks := fun heq ↦
            hlt.ne (FinPartition.eq_of_le_of_numBlocks_eq hlt.le heq)
          have hm2 : π.numBlocks + 1 - π'.numBlocks ≥ 2 := by omega
          exact hsingle_m ⟨hm2, i₀, hi₀, hother⟩
        obtain ⟨i₁, i₂, hi₁₂, hi₁, hi₂⟩ := two_le_of_not_single_merger hlt hnot_single
        have hrate0 : lambdaOffDiagRate Λ π π' = 0 :=
          lambdaOffDiagRate_eq_zero Λ (fun h ↦ hsingle_m h.2)
        rw [hrate0]
        have hle_sim : ∀ N, 0 ≤ coalescentTransitionMatrix (Φ' N) n π π' / c' N ∧
            coalescentTransitionMatrix (Φ' N) n π π' / c' N ≤ Φ' N 2 ![2, 2] / c' N := fun N ↦ by
          rw [coalescentTransitionMatrix_of_le (Φ' N) hlt.le]
          have h0 : 0 ≤ Φ' N π'.numBlocks (FinPartition.mergerSizes π π') :=
            (hΦ' N).nonneg _ _ (FinPartition.one_le_mergerSizes hlt.le)
          have h2le : 2 ≤ π'.numBlocks := by
            have hcard := Fintype.card_le_of_injective (fun b : Bool ↦ if b then i₁ else i₂)
              (fun a b hab ↦ by cases a <;> cases b <;> simp_all)
            simpa using hcard
          have hperm_le : Φ' N π'.numBlocks (FinPartition.mergerSizes π π') ≤
              Φ' N 2 ![2, 2] := by
            let f : Fin 2 ↪ Fin π'.numBlocks :=
              ⟨![i₁, i₂], fun a b hab ↦ by
                fin_cases a <;> fin_cases b
                · rfl
                · exact (hi₁₂ hab).elim
                · exact (hi₁₂ hab.symm).elim
                · rfl⟩
            obtain ⟨τ, hτ⟩ := Equiv.Perm.exists_extending_pair
              (Fin.castLE h2le) f (Fin.castLE_injective h2le) f.injective
            rw [← (hΦ' N).perm π'.numBlocks τ (FinPartition.mergerSizes π π')]
            refine (hΦ' N).mono h2le (fun i ↦ by fin_cases i <;> norm_num)
              (fun i ↦ FinPartition.one_le_mergerSizes hlt.le _) fun i ↦ ?_
            rw [Function.comp_apply, hτ i]
            fin_cases i
            · exact hi₁
            · exact hi₂
          exact ⟨div_nonneg h0 (hc'_pos N).le, div_le_div_of_nonneg_right hperm_le (hc'_pos N).le⟩
        exact tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds hsimul'
          (fun N ↦ (hle_sim N).1) (fun N ↦ (hle_sim N).2)
    · have hnot_le : ¬ π ≤ π' := fun hle ↦ hlt (lt_of_le_of_ne hle hne)
      have hrate0 : lambdaOffDiagRate Λ π π' = 0 :=
        lambdaOffDiagRate_eq_zero Λ (fun h ↦ hlt h.1)
      simp_rw [coalescentTransitionMatrix_of_not_le _ hnot_le, zero_div, hrate0]
      exact tendsto_const_nhds
  have hshift := tendsto_finPartition_timeScaleCadlag_ctmcPathLaw hΦ' hn
    (isMarkovGenerator_lambdaCoalescentGenerator Λ n) hc'_pos hc'_zero hlim_gen
  rw [← tendsto_add_atTop_iff_nat N₀]
  refine hshift.congr fun N ↦ ?_
  exact (ancestralScaledProbMeasure_eq_toProbabilityMeasure (hΦ' N) hn (hc'_pos N)).symm

end LambdaDomainOfAttraction

/-! ### 3. Continuous-time specializations: Kingman, Beta, Bolthausen–Sznitman, Wright–Fisher -/

section ContinuousSpecializations

/-- **Möhle–Kingman convergence criterion**: for any eventually valid sequence of coalescent
collision probability families `Φ N` with `c N > 0`, `c N → 0`, `Φ N 1 ![2] / c N → 1`,
`Φ N 1 ![3] / c N → 0`, and `Φ N 2 ![2, 2] / c N → 0`, `Φ` lies in the continuous-time domain of
attraction of `kingmanCoalescentLaw` at time scaling `c`. -/
theorem inContinuousDomainOfAttraction_kingmanCoalescentLaw
    {Φ : ℕ → (j : ℕ) → (Fin j → ℕ) → ℝ} {c : ℕ → ℝ}
    (hvalid : ∀ᶠ N in atTop, IsCoalescentProbFamily (Φ N) ∧ 0 < c N)
    (hc_zero : Tendsto c atTop (𝓝 0))
    (h2 : Tendsto (fun N ↦ Φ N 1 ![2] / c N) atTop (𝓝 1))
    (h3 : Tendsto (fun N ↦ Φ N 1 ![3] / c N) atTop (𝓝 0))
    (h22 : Tendsto (fun N ↦ Φ N 2 ![2, 2] / c N) atTop (𝓝 0)) :
    InContinuousDomainOfAttraction Φ c kingmanCoalescentLaw := by
  refine inContinuousDomainOfAttraction_lambdaCoalescentLaw (Measure.dirac 0)
    hvalid hc_zero (fun k hk ↦ ?_) h22
  have hrest : (Measure.dirac (0 : ℝ)).restrict (Icc 0 1) = Measure.dirac 0 := by
    classical
    rw [restrict_dirac' measurableSet_Icc]
    exact ite_eq_left_of_eq_true _ _ (eq_true ⟨le_rfl, zero_le_one⟩)
  rw [hrest, integral_dirac]
  rcases eq_or_lt_of_le hk with rfl | hk3
  · simpa using h2
  · have hk3_le : 3 ≤ k := hk3
    have hpow0 : (0 : ℝ) ^ (k - 2) = 0 := zero_pow (by omega)
    rw [hpow0]
    refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds h3
      (hvalid.mono fun N hN ↦ div_nonneg
        (hN.1.nonneg 1 ![k] (fun i ↦ by fin_cases i; exact (by omega : 1 ≤ k))) hN.2.le)
      (hvalid.mono fun N hN ↦ div_le_div_of_nonneg_right
        (hN.1.mono_same (fun i ↦ by fin_cases i; norm_num)
          (fun i ↦ by fin_cases i; exact hk3_le))
        hN.2.le)

/-- **Mixed multinomial Möhle–Kingman theorem**: for a sequence of exchangeable simplex weights
`W N` on probability spaces `(Ω N, μ N)` with population sizes `N ≥ 1` and time scales `c N > 0`
satisfying `c N → 0`, `coalescenceProb (μ N) (W N) / c N → 1`, and
`mixedMultinomialPhi (μ N) (W N) 1 ![3] / c N → 0`, the Cannings models lie in the domain of
attraction of `kingmanCoalescentLaw` (using Cauchy–Schwarz `Φ_2(2,2) ≤ Φ_1(3)`). -/
theorem inContinuousDomainOfAttraction_kingmanCoalescentLaw_of_mixedMultinomial
    {Ω : ℕ → Type*} [∀ N, MeasurableSpace (Ω N)]
    (μ : ∀ N, Measure (Ω N)) [∀ N, IsProbabilityMeasure (μ N)]
    {size : ℕ → ℕ} (hsize : ∀ᶠ N in atTop, 1 ≤ size N)
    (W : ∀ N, Fin (size N) → Ω N → ℝ) (hW : ∀ N, IsExchangeableSimplexWeights (μ N) (W N))
    {c : ℕ → ℝ} (hc_pos : ∀ᶠ N in atTop, 0 < c N) (hc_zero : Tendsto c atTop (𝓝 0))
    (h2 : Tendsto (fun N ↦ coalescenceProb (μ N) (W N) / c N) atTop (𝓝 1))
    (h3 : Tendsto (fun N ↦ mixedMultinomialPhi (μ N) (W N) 1 ![3] / c N) atTop (𝓝 0)) :
    InContinuousDomainOfAttraction (fun N ↦ mixedMultinomialPhi (μ N) (W N)) c
      kingmanCoalescentLaw := by
  have hvalid : ∀ᶠ N in atTop,
      IsCoalescentProbFamily (mixedMultinomialPhi (μ N) (W N)) ∧ 0 < c N := by
    filter_upwards [hsize, hc_pos] with N hN hcN
    exact ⟨isCoalescentProbFamily_mixedMultinomialPhi hN (hW N), hcN⟩
  have h2' : Tendsto (fun N ↦ mixedMultinomialPhi (μ N) (W N) 1 ![2] / c N) atTop (𝓝 1) := by
    simpa [coalescenceProb_def] using h2
  have h22 : Tendsto (fun N ↦ mixedMultinomialPhi (μ N) (W N) 2 ![2, 2] / c N) atTop (𝓝 0) := by
    refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds h3 ?_ ?_
    · filter_upwards [hsize, hc_pos] with N hN hcN
      exact div_nonneg ((isCoalescentProbFamily_mixedMultinomialPhi hN (hW N)).nonneg 2 ![2, 2]
        (fun i ↦ by fin_cases i <;> norm_num)) hcN.le
    · filter_upwards [hsize, hc_pos] with N hN hcN
      exact div_le_div_of_nonneg_right (mixedMultinomialPhi_two_two_le_three hN (hW N)) hcN.le
  exact inContinuousDomainOfAttraction_kingmanCoalescentLaw hvalid hc_zero h2' h3 h22

/-- **General $\mathrm{Beta}(2 - \alpha, \alpha)$-coalescent domain of attraction**:
if `α ∈ (0, 2)`, `Φ N` is eventually a `IsCoalescentProbFamily`, `c N > 0` tends to `0`,
`Φ N 1 ![k] / c N → beta ((k : ℝ) - α) α / beta (2 - α) α` for all `k ≥ 2`, and
`Φ N 2 ![2, 2] / c N → 0`, then `Φ` lies in the domain of attraction of `betaCoalescentLaw α`. -/
theorem inContinuousDomainOfAttraction_betaCoalescentLaw
    {α : ℝ} (hα0 : 0 < α) (hα2 : α < 2)
    {Φ : ℕ → (j : ℕ) → (Fin j → ℕ) → ℝ} {c : ℕ → ℝ}
    (hvalid : ∀ᶠ N in atTop, IsCoalescentProbFamily (Φ N) ∧ 0 < c N)
    (hc_zero : Tendsto c atTop (𝓝 0))
    (hsingle : ∀ k : ℕ, 2 ≤ k →
      Tendsto (fun N ↦ Φ N 1 ![k] / c N) atTop
        (𝓝 (beta ((k : ℝ) - α) α / beta (2 - α) α)))
    (hsimul : Tendsto (fun N ↦ Φ N 2 ![2, 2] / c N) atTop (𝓝 0)) :
    InContinuousDomainOfAttraction Φ c (betaCoalescentLaw α) := by
  have : IsProbabilityMeasure (betaMeasure (2 - α) α) :=
    isProbabilityMeasureBeta (sub_pos.mpr hα2) hα0
  refine inContinuousDomainOfAttraction_lambdaCoalescentLaw (betaMeasure (2 - α) α)
    hvalid hc_zero (fun k hk ↦ ?_) hsimul
  have hrate := lambdaMergerRate_betaMeasure hα0 hα2 hk le_rfl
  rw [lambdaMergerRate_def, ite_eq_left_of_eq_true _ _ (eq_true ⟨hk, le_rfl⟩)] at hrate
  simp only [Nat.sub_self, pow_zero, mul_one] at hrate
  rw [hrate]
  simpa using hsingle k hk

/-- **Bolthausen–Sznitman coalescent domain of attraction**:
if `Φ N` is eventually a `IsCoalescentProbFamily`, `c N > 0` tends to `0`,
`Φ N 1 ![k] / c N → 1 / ((k : ℝ) - 1)` for all `k ≥ 2`, and `Φ N 2 ![2, 2] / c N → 0`, then `Φ`
lies in the domain of attraction of `bolthausenSznitmanCoalescentLaw`. -/
theorem inContinuousDomainOfAttraction_bolthausenSznitmanCoalescentLaw
    {Φ : ℕ → (j : ℕ) → (Fin j → ℕ) → ℝ} {c : ℕ → ℝ}
    (hvalid : ∀ᶠ N in atTop, IsCoalescentProbFamily (Φ N) ∧ 0 < c N)
    (hc_zero : Tendsto c atTop (𝓝 0))
    (hsingle : ∀ k : ℕ, 2 ≤ k →
      Tendsto (fun N ↦ Φ N 1 ![k] / c N) atTop (𝓝 (1 / ((k : ℝ) - 1))))
    (hsimul : Tendsto (fun N ↦ Φ N 2 ![2, 2] / c N) atTop (𝓝 0)) :
    InContinuousDomainOfAttraction Φ c bolthausenSznitmanCoalescentLaw := by
  have hbeta := inContinuousDomainOfAttraction_betaCoalescentLaw zero_lt_one (by norm_num)
    hvalid hc_zero (fun k hk ↦ ?_) hsimul
  · simpa only [InContinuousDomainOfAttraction, betaCoalescentLaw_one_eq_bolthausenSznitman]
      using hbeta
  · have hk1 : (k : ℝ) - 1 ≠ 0 := by
      have : (2 : ℝ) ≤ (k : ℝ) := by exact_mod_cast hk
      linarith
    have hbeta11 : beta (2 - (1 : ℝ)) 1 = 1 := by norm_num [beta, Real.Gamma_one, Real.Gamma_two]
    have hk_pos : 0 < (k : ℝ) - 1 := by
      have : (2 : ℝ) ≤ (k : ℝ) := by exact_mod_cast hk
      linarith
    have hbeta_val : beta ((k : ℝ) - 1) 1 / beta (2 - (1 : ℝ)) 1 = 1 / ((k : ℝ) - 1) := by
      rw [hbeta11, div_one, beta, Real.Gamma_one, mul_one,
        show (k : ℝ) - 1 + 1 = ((k : ℝ) - 1) + 1 by ring, Real.Gamma_add_one hk1]
      field_simp [hk_pos.ne']
    rw [hbeta_val]
    exact hsingle k hk

/-- **Wright–Fisher witness**: the haploid Wright–Fisher model (`W_i = 1 / (N + 1)`) on any
probability space `(Ω, μ)` lies in the continuous-time domain of attraction of Kingman's
coalescent with time scale `c N = 1 / ((N : ℝ) + 1)`. -/
theorem inContinuousDomainOfAttraction_wrightFisher {Ω : Type*} [MeasurableSpace Ω]
    (μ : Measure Ω) [IsProbabilityMeasure μ] :
    InContinuousDomainOfAttraction
      (fun N ↦ mixedMultinomialPhi μ (wrightFisherWeights Ω (N + 1)))
      (fun N ↦ 1 / ((N : ℝ) + 1))
      kingmanCoalescentLaw := by
  have hvalid : ∀ᶠ N in atTop, 1 ≤ N + 1 := Eventually.of_forall fun _ ↦ Nat.le_add_left 1 _
  have hc_pos : ∀ᶠ N : ℕ in atTop, 0 < 1 / ((N : ℝ) + 1) :=
    Eventually.of_forall fun N : ℕ ↦ by positivity
  have hc_zero : Tendsto (fun N : ℕ ↦ 1 / ((N : ℝ) + 1)) atTop (𝓝 0) :=
    tendsto_one_div_add_atTop_nhds_zero_nat
  have h2 : Tendsto (fun N : ℕ ↦
      coalescenceProb μ (wrightFisherWeights Ω (N + 1)) / (1 / ((N : ℝ) + 1))) atTop (𝓝 1) := by
    refine tendsto_const_nhds.congr (fun N ↦ ?_)
    have hcw := coalescenceProb_wrightFisherWeights μ (Nat.le_add_left 1 N)
    push_cast at hcw
    rw [hcw, div_self (by positivity)]
  have h3_eq : ∀ N : ℕ,
      mixedMultinomialPhi μ (wrightFisherWeights Ω (N + 1)) 1 ![3] / (1 / ((N : ℝ) + 1)) =
        1 / ((N : ℝ) + 1) := fun N ↦ by
    rw [mixedMultinomialPhi_of_le μ _ (Nat.le_add_left 1 N) ![3], Nat.descFactorial_one]
    simp only [wrightFisherWeights_apply, Fin.prod_univ_one, Matrix.cons_val_zero, integral_const,
      probReal_univ, one_smul]
    have hN0 : (N : ℝ) + 1 ≠ 0 := by positivity
    push_cast
    field_simp [hN0]
  have h3 : Tendsto (fun N : ℕ ↦
      mixedMultinomialPhi μ (wrightFisherWeights Ω (N + 1)) 1 ![3] / (1 / ((N : ℝ) + 1)))
      atTop (𝓝 0) := by
    simp_rw [h3_eq]
    exact hc_zero
  exact inContinuousDomainOfAttraction_kingmanCoalescentLaw_of_mixedMultinomial
    (fun _ ↦ μ) hvalid (fun N ↦ wrightFisherWeights Ω (N + 1))
    (fun N ↦ isExchangeableSimplexWeights_wrightFisherWeights μ (Nat.le_add_left 1 N))
    hc_pos hc_zero h2 h3

end ContinuousSpecializations

/-! ### 4. Discrete-time domains of attraction (general, $\mathrm{PD}(\alpha, 0)$, star-shaped) -/

section DiscreteDomainOfAttraction

/-- **Discrete-time coalescent domain of attraction**: if `Φ N` is eventually a coalescent collision
probability family and `Φ N j k → Φ₀ j k` for every `(j, k)` against a limiting coalescent family
`Φ₀`, then `Φ` lies in the discrete-time domain of attraction of `discreteCoalescentLaw Φ₀ hΦ₀`. -/
theorem inDiscreteDomainOfAttraction_discreteCoalescentLaw
    {Φ : ℕ → (j : ℕ) → (Fin j → ℕ) → ℝ}
    {Φ₀ : (j : ℕ) → (Fin j → ℕ) → ℝ} (hΦ₀ : IsCoalescentProbFamily Φ₀)
    (hvalid : ∀ᶠ N in atTop, IsCoalescentProbFamily (Φ N))
    (hlim : ∀ j (k : Fin j → ℕ), Tendsto (fun N ↦ Φ N j k) atTop (𝓝 (Φ₀ j k))) :
    InDiscreteDomainOfAttraction Φ (fun n hn ↦ discreteCoalescentLaw Φ₀ hΦ₀ n hn) := by
  refine ⟨hvalid, fun n hn ↦ inferInstance, fun n hn _ ↦ ?_⟩
  obtain ⟨N₀, hN₀⟩ := eventually_atTop.mp hvalid
  let Φ' : ℕ → (j : ℕ) → (Fin j → ℕ) → ℝ := fun N ↦ Φ (N + N₀)
  have hΦ' : ∀ N, IsCoalescentProbFamily (Φ' N) := fun N ↦ hN₀ (N + N₀) (by omega)
  have hmat : ∀ π π' : FinPartition n,
      Tendsto (fun N ↦ coalescentTransitionMatrix (Φ' N) n π π') atTop
        (𝓝 (coalescentTransitionMatrix Φ₀ n π π')) := by
    intro π π'
    by_cases hle : π ≤ π'
    · simp_rw [coalescentTransitionMatrix_of_le _ hle]
      exact (hlim _ _).comp (tendsto_add_atTop_nat N₀)
    · simp_rw [coalescentTransitionMatrix_of_not_le _ hle]
      exact tendsto_const_nhds
  have hshift := tendsto_markovChainLaw_of_tendsto_matrix (⊥ : FinPartition n)
    (fun N ↦ (hΦ' N).isStochasticMatrix_coalescentTransitionMatrix hn)
    (hΦ₀.isStochasticMatrix_coalescentTransitionMatrix hn) hmat
  rw [← tendsto_add_atTop_iff_nat N₀]
  refine hshift.congr fun N ↦ ?_
  change (discreteCoalescentLaw (Φ' N) (hΦ' N) n hn).toProbabilityMeasure =
    ancestralDiscreteProbMeasure (Φ (N + N₀)) n
  exact (ancestralDiscreteProbMeasure_eq_toProbabilityMeasure (hΦ' N) hn).symm

/-- **Discrete-time $\mathrm{PD}(\alpha, 0)$-coalescent domain of attraction**:
if `α ∈ (0, 1)`, `Φ N` is eventually a coalescent collision probability family, and
`Φ N j k → poissonDirichletZeroPhi α j k` for all `(j, k)`, then `Φ` lies in the discrete-time
domain of attraction of `poissonDirichletZeroDiscreteCoalescentLaw hα0 hα1`. -/
theorem inDiscreteDomainOfAttraction_poissonDirichletZero
    {α : ℝ} (hα0 : 0 < α) (hα1 : α < 1)
    {Φ : ℕ → (j : ℕ) → (Fin j → ℕ) → ℝ}
    (hvalid : ∀ᶠ N in atTop, IsCoalescentProbFamily (Φ N))
    (hlim : ∀ j (k : Fin j → ℕ),
      Tendsto (fun N ↦ Φ N j k) atTop (𝓝 (poissonDirichletZeroPhi α j k))) :
    InDiscreteDomainOfAttraction Φ (poissonDirichletZeroDiscreteCoalescentLaw hα0 hα1) :=
  inDiscreteDomainOfAttraction_discreteCoalescentLaw
    (isCoalescentProbFamily_poissonDirichletZeroPhi hα0 hα1) hvalid hlim

/-- **Discrete-time star-shaped coalescent domain of attraction**:
if `Φ N` is eventually a coalescent collision probability family and
`Φ N j k → starShapedPhi j k` for all `(j, k)`, then `Φ` lies in the discrete-time domain of
attraction of `starShapedDiscreteCoalescentLaw`. -/
theorem inDiscreteDomainOfAttraction_starShaped
    {Φ : ℕ → (j : ℕ) → (Fin j → ℕ) → ℝ}
    (hvalid : ∀ᶠ N in atTop, IsCoalescentProbFamily (Φ N))
    (hlim : ∀ j (k : Fin j → ℕ),
      Tendsto (fun N ↦ Φ N j k) atTop (𝓝 (starShapedPhi j k))) :
    InDiscreteDomainOfAttraction Φ starShapedDiscreteCoalescentLaw :=
  inDiscreteDomainOfAttraction_discreteCoalescentLaw
    isCoalescentProbFamily_starShapedPhi hvalid hlim

end DiscreteDomainOfAttraction

end ProbabilityTheory
