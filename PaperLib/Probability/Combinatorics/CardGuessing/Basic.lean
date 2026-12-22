module

public import PaperLib.Probability.ProbabilityMassFunction.SimplexRounding
public import Mathlib.NumberTheory.Harmonic.Defs

import TauCeti.Probability.ProbabilityMassFunction.Finite

/-!
# Complete-Feedback Card Guessing: Prefix Laws, Optimality, and Uniform Benchmarks

General discrete probability framework for complete-feedback card guessing over a finite deck
distribution $\mu \in \mathrm{PMF}(\mathrm{Fin}\,n \to \alpha)$. After revealing the prefix
$(w_0, \dots, w_{k-1})$, the player guesses $w_k$ using a deterministic strategy, a Markov
randomized strategy, or a measurable strategy driven by independent auxiliary randomness on an
arbitrary probability space $(\Omega, P)$. Maximizing the conditional next-card probability after
every positive-probability prefix is globally optimal across all three classes. For distinct-card
permutation decks, this yields the uniform harmonic benchmark $H_n$ and sharp total variation
comparison bounds. All results are proved under standard Lean axioms
(`propext`, `Classical.choice`, `Quot.sound`).

## Main definitions

- `PaperLib.ProbabilityTheory.deckPrefix`, `PaperLib.ProbabilityTheory.prefixProb`,
  `PaperLib.ProbabilityTheory.jointPrefixNextProb`,
  `PaperLib.ProbabilityTheory.condNextCardProb`: deck prefixes, prefix probabilities, joint
  prefix-next-card probabilities, and conditional next-card laws.
- `PaperLib.ProbabilityTheory.DetCardStrategy`, `PaperLib.ProbabilityTheory.RandCardStrategy`,
  `PaperLib.ProbabilityTheory.DetCardStrategy.toRand`,
  `PaperLib.ProbabilityTheory.correctCount`, `PaperLib.ProbabilityTheory.expectedCorrect`,
  `PaperLib.ProbabilityTheory.expectedCorrectRand`,
  `PaperLib.ProbabilityTheory.auxCorrectCount`,
  `PaperLib.ProbabilityTheory.IsLocallyOptimalStrategy`: strategy classes, expected correct-guess
  counts, and local optimality.
- `PaperLib.ProbabilityTheory.permDeckPMF`, `PaperLib.ProbabilityTheory.remainingCards`,
  `PaperLib.ProbabilityTheory.uniformPermPMF`: permutation decks, remaining-card sets, and the
  uniform permutation distribution.

## Main results

- `PaperLib.ProbabilityTheory.IsLocallyOptimalStrategy.expectedCorrect_le`,
  `.isGreatest_expectedCorrect`, `.expectedCorrectRand_le`, `.isGreatest_expectedCorrectRand`,
  `.integral_auxCorrectCount_le`, `.isGreatest_integral_auxCorrectCount`: local-to-global
  optimality across deterministic, randomized, and independent auxiliary-randomness strategies.
- `PaperLib.ProbabilityTheory.condNextCardProb_uniformPermPMF`,
  `PaperLib.ProbabilityTheory.expectedCorrect_uniformPermPMF_eq_harmonic`,
  `PaperLib.ProbabilityTheory.harmonic_le_expectedCorrect_of_isLocallyOptimal`: uniform
  conditional next-card law and the uniform harmonic benchmark $H_n$.
- `PaperLib.ProbabilityTheory.abs_expectedCorrect_permDeckPMF_sub_le_finTvDist`,
  `PaperLib.ProbabilityTheory.expectedCorrect_permDeckPMF_sub_harmonic_le`,
  `PaperLib.ProbabilityTheory.finTvDist_pmf_eq_sSup_finset`: total variation comparison bounds and
  the event-supremum characterization of discrete total variation distance.

## References

- P. Diaconis and R. L. Graham, *The Analysis of Sequential Experiments with Feedback to
  Subjects*, Ann. Statist. **9** (1981), no. 1, 3–23, `doi:10.1214/aos/1176345329`.
- O. Kallenberg, *Foundations of Modern Probability*, 3rd ed., Springer, 2021,
  `doi:10.1007/978-3-030-61871-1`.
* Markus Kuba, *Card guessing after an asymmetric riffle shuffle*, arXiv:2601.16607 (2026)
  (source licensed under CC BY 4.0).
-/

public section

open scoped BigOperators ENNReal
open MeasureTheory ProbabilityTheory

namespace PaperLib.ProbabilityTheory

/-! ### Deck Prefixes and Conditional Next-Card Laws -/

section DeckPrefix

variable {n : ℕ} {α : Type*}

/-- The prefix of length `k.val` of a deck word `w : Fin n → α`, recording the cards revealed
strictly before round `k`. -/
@[expose]
def deckPrefix (k : Fin n) (w : Fin n → α) : Fin k.val → α :=
  fun j ↦ w ⟨j.val, lt_trans j.isLt k.isLt⟩

lemma deckPrefix_def (k : Fin n) (w : Fin n → α) :
    deckPrefix k w = fun j : Fin k.val ↦ w ⟨j.val, lt_trans j.isLt k.isLt⟩ := rfl

@[simp, grind =]
lemma deckPrefix_apply (k : Fin n) (w : Fin n → α) (j : Fin k.val) :
    deckPrefix k w j = w ⟨j.val, lt_trans j.isLt k.isLt⟩ := rfl

variable [Fintype α] [DecidableEq α]

/-- The marginal probability that a random deck distributed according to `μ` begins with the
prefix `h : Fin k.val → α`. -/
noncomputable def prefixProb (μ : PMF (Fin n → α)) (k : Fin n) (h : Fin k.val → α) : ℝ :=
  ∑ w ∈ Finset.univ.filter (fun w : Fin n → α ↦ deckPrefix k w = h), (μ w).toReal

lemma prefixProb_def (μ : PMF (Fin n → α)) (k : Fin n) (h : Fin k.val → α) :
    prefixProb μ k h =
      ∑ w ∈ Finset.univ.filter (fun w : Fin n → α ↦ deckPrefix k w = h), (μ w).toReal := by
  rfl

/-- Every prefix probability is nonnegative. -/
lemma prefixProb_nonneg (μ : PMF (Fin n → α)) (k : Fin n) (h : Fin k.val → α) :
    0 ≤ prefixProb μ k h := Finset.sum_nonneg fun _ _ ↦ ENNReal.toReal_nonneg

/-- Every prefix probability is at most $1$. -/
lemma prefixProb_le_one (μ : PMF (Fin n → α)) (k : Fin n) (h : Fin k.val → α) :
    prefixProb μ k h ≤ 1 := by
  rw [prefixProb_def, ← PMF.sum_toReal_eq_one μ]
  exact Finset.sum_le_univ_sum_of_nonneg fun _ ↦ ENNReal.toReal_nonneg

/-- Summing prefix probabilities over all prefixes of length `k.val` yields $1$. -/
lemma sum_prefixProb_eq_one (μ : PMF (Fin n → α)) (k : Fin n) :
    ∑ h : Fin k.val → α, prefixProb μ k h = 1 := by
  simp_rw [prefixProb_def]
  rw [Finset.sum_fiberwise_of_maps_to (fun _ _ ↦ Finset.mem_univ _)]
  exact PMF.sum_toReal_eq_one μ

/-- A prefix `h` has positive probability if and only if some deck word extending `h` has positive
real probability under `μ`. -/
lemma prefixProb_pos_iff (μ : PMF (Fin n → α)) (k : Fin n) (h : Fin k.val → α) :
    0 < prefixProb μ k h ↔ ∃ w : Fin n → α, deckPrefix k w = h ∧ 0 < (μ w).toReal := by
  rw [prefixProb_def, Finset.sum_pos_iff_of_nonneg (fun _ _ ↦ ENNReal.toReal_nonneg)]
  exact ⟨fun ⟨w, hw, hp⟩ ↦ ⟨w, (Finset.mem_filter.mp hw).2, hp⟩,
    fun ⟨w, hw, hp⟩ ↦ ⟨w, Finset.mem_filter.mpr ⟨Finset.mem_univ w, hw⟩, hp⟩⟩

/-- For the initial round (`k.val = 0`), the empty prefix has probability $1$. -/
lemma prefixProb_of_val_eq_zero (μ : PMF (Fin n → α)) {k : Fin n} (hk : k.val = 0)
    (h : Fin k.val → α) :
    prefixProb μ k h = 1 := by
  rw [prefixProb_def]
  have hfilt : Finset.univ.filter (fun w : Fin n → α ↦ deckPrefix k w = h) = Finset.univ := by
    ext w
    simp only [Finset.mem_filter, Finset.mem_univ, true_and, iff_true]
    exact funext fun j ↦ absurd (hk ▸ j.isLt) (Nat.not_lt_zero j.val)
  rw [hfilt, PMF.sum_toReal_eq_one]

/-- The joint probability that a random deck distributed according to `μ` has prefix `h` before
round `k` and card `c` at round `k`. -/
noncomputable def jointPrefixNextProb (μ : PMF (Fin n → α)) (k : Fin n)
    (h : Fin k.val → α) (c : α) : ℝ :=
  ∑ w ∈ Finset.univ.filter (fun w : Fin n → α ↦ deckPrefix k w = h ∧ w k = c), (μ w).toReal

lemma jointPrefixNextProb_def (μ : PMF (Fin n → α)) (k : Fin n) (h : Fin k.val → α) (c : α) :
    jointPrefixNextProb μ k h c =
      ∑ w ∈ Finset.univ.filter (fun w : Fin n → α ↦ deckPrefix k w = h ∧ w k = c),
        (μ w).toReal := by rfl

/-- Every joint prefix-and-next-card probability is nonnegative. -/
lemma jointPrefixNextProb_nonneg (μ : PMF (Fin n → α)) (k : Fin n) (h : Fin k.val → α) (c : α) :
    0 ≤ jointPrefixNextProb μ k h c := Finset.sum_nonneg fun _ _ ↦ ENNReal.toReal_nonneg

/-- Summing joint prefix-and-next-card probabilities over `c` recovers the prefix probability. -/
lemma sum_jointPrefixNextProb_eq_prefixProb (μ : PMF (Fin n → α)) (k : Fin n)
    (h : Fin k.val → α) :
    ∑ c : α, jointPrefixNextProb μ k h c = prefixProb μ k h := by
  simp_rw [jointPrefixNextProb_def, prefixProb_def]
  have hrew : ∀ c : α,
      Finset.univ.filter (fun w : Fin n → α ↦ deckPrefix k w = h ∧ w k = c) =
        (Finset.univ.filter (fun w : Fin n → α ↦ deckPrefix k w = h)).filter (fun w ↦ w k = c) :=
    fun c ↦ by ext w; simp
  simp_rw [hrew]
  exact Finset.sum_fiberwise_of_maps_to (fun _ _ ↦ Finset.mem_univ _) _

/-- The joint probability of prefix `h` and next card `c` is at most the prefix probability. -/
lemma jointPrefixNextProb_le_prefixProb (μ : PMF (Fin n → α)) (k : Fin n)
    (h : Fin k.val → α) (c : α) :
    jointPrefixNextProb μ k h c ≤ prefixProb μ k h := by
  rw [← sum_jointPrefixNextProb_eq_prefixProb μ k h]
  exact Finset.single_le_sum (fun c' _ ↦ jointPrefixNextProb_nonneg μ k h c') (Finset.mem_univ c)

/-- The conditional probability that the card at round `k` equals `c` given the revealed prefix
`h : Fin k.val → α`, totalized to $0$ when `prefixProb μ k h = 0`. -/
noncomputable def condNextCardProb (μ : PMF (Fin n → α)) (k : Fin n)
    (h : Fin k.val → α) (c : α) : ℝ :=
  jointPrefixNextProb μ k h c / prefixProb μ k h

lemma condNextCardProb_def (μ : PMF (Fin n → α)) (k : Fin n) (h : Fin k.val → α) (c : α) :
    condNextCardProb μ k h c = jointPrefixNextProb μ k h c / prefixProb μ k h := by rfl

/-- Every conditional next-card probability is nonnegative. -/
lemma condNextCardProb_nonneg (μ : PMF (Fin n → α)) (k : Fin n) (h : Fin k.val → α) (c : α) :
    0 ≤ condNextCardProb μ k h c :=
  div_nonneg (jointPrefixNextProb_nonneg μ k h c) (prefixProb_nonneg μ k h)

/-- Every conditional next-card probability is at most $1$. -/
lemma condNextCardProb_le_one (μ : PMF (Fin n → α)) (k : Fin n) (h : Fin k.val → α) (c : α) :
    condNextCardProb μ k h c ≤ 1 :=
  div_le_one_of_le₀ (jointPrefixNextProb_le_prefixProb μ k h c) (prefixProb_nonneg μ k h)

/-- After any prefix `h` of positive probability, the conditional probabilities sum to $1$. -/
lemma sum_condNextCardProb_eq_one_of_pos (μ : PMF (Fin n → α)) (k : Fin n) {h : Fin k.val → α}
    (hpos : 0 < prefixProb μ k h) :
    ∑ c : α, condNextCardProb μ k h c = 1 := by
  simp_rw [condNextCardProb_def, ← Finset.sum_div, sum_jointPrefixNextProb_eq_prefixProb]
  exact div_self hpos.ne'

/-- Multiplying the prefix probability by the conditional next-card probability unconditionally
recovers the joint probability (including when the prefix probability vanishes). -/
lemma prefixProb_mul_condNextCardProb (μ : PMF (Fin n → α)) (k : Fin n)
    (h : Fin k.val → α) (c : α) :
    prefixProb μ k h * condNextCardProb μ k h c = jointPrefixNextProb μ k h c := by
  by_cases h0 : prefixProb μ k h = 0
  · rw [h0, zero_mul, le_antisymm ((jointPrefixNextProb_le_prefixProb μ k h c).trans_eq h0)
      (jointPrefixNextProb_nonneg μ k h c)]
  · rw [condNextCardProb_def, mul_div_cancel₀ _ h0]

/-- At the initial round (`k.val = 0`), the conditional next-card probability reduces to the
unconditional marginal probability of card `c` at position `k`. -/
lemma condNextCardProb_of_val_eq_zero (μ : PMF (Fin n → α)) {k : Fin n} (hk : k.val = 0)
    (h : Fin k.val → α) (c : α) :
    condNextCardProb μ k h c =
      ∑ w ∈ Finset.univ.filter (fun w : Fin n → α ↦ w k = c), (μ w).toReal := by
  rw [condNextCardProb_def, prefixProb_of_val_eq_zero μ hk h, div_one, jointPrefixNextProb_def]
  congr 1; ext w
  simp only [Finset.mem_filter, Finset.mem_univ, true_and, and_iff_right_iff_imp]
  exact fun _ ↦ funext fun j ↦ absurd (hk ▸ j.isLt) (Nat.not_lt_zero j.val)

end DeckPrefix

/-! ### Complete-Feedback Strategies and Local-to-Global Optimality -/

section Strategies

/-- A deterministic complete-feedback card-guessing strategy for a deck of `n` cards with values in
`α`: at each round `k`, it maps the revealed prefix of length `k.val` to a guessed card in `α`. -/
abbrev DetCardStrategy (n : ℕ) (α : Type*) :=
  ∀ k : Fin n, (Fin k.val → α) → α

/-- A randomized complete-feedback card-guessing strategy for a deck of `n` cards with values in
`α`: at each round `k`, it maps the revealed prefix of length `k.val` to a `PMF` over guesses in
`α`. -/
abbrev RandCardStrategy (n : ℕ) (α : Type*) :=
  ∀ k : Fin n, (Fin k.val → α) → PMF α

/-- View a deterministic complete-feedback strategy as a randomized strategy assigning Dirac mass
to each deterministic guess. -/
noncomputable def DetCardStrategy.toRand {n : ℕ} {α : Type*} (G : DetCardStrategy n α) :
    RandCardStrategy n α := fun k h ↦ PMF.pure (G k h)

lemma DetCardStrategy.toRand_def {n : ℕ} {α : Type*} (G : DetCardStrategy n α) :
    G.toRand = fun k h ↦ PMF.pure (G k h) := by rfl

@[simp, grind =]
lemma DetCardStrategy.toRand_apply {n : ℕ} {α : Type*} (G : DetCardStrategy n α)
    (k : Fin n) (h : Fin k.val → α) :
    G.toRand k h = PMF.pure (G k h) := by rfl

variable {n : ℕ} {α : Type*}

/-- The total number of correct guesses made by a deterministic complete-feedback strategy `G` on
a realized deck `w : Fin n → α`. -/
def correctCount [DecidableEq α] (G : DetCardStrategy n α) (w : Fin n → α) : ℕ :=
  (Finset.univ.filter fun k : Fin n ↦ G k (deckPrefix k w) = w k).card

lemma correctCount_def [DecidableEq α] (G : DetCardStrategy n α) (w : Fin n → α) :
    correctCount G w =
      (Finset.univ.filter fun k : Fin n ↦ G k (deckPrefix k w) = w k).card := by rfl

/-- A deterministic strategy makes at most `n` correct guesses on any deck of length `n`. -/
lemma correctCount_le [DecidableEq α] (G : DetCardStrategy n α) (w : Fin n → α) :
    correctCount G w ≤ n := by
  simpa [correctCount_def] using
    Finset.card_le_univ (Finset.univ.filter fun k : Fin n ↦ G k (deckPrefix k w) = w k)

/-- The expected total number of correct guesses of a randomized complete-feedback strategy `A`
under deck distribution `μ`. -/
noncomputable def expectedCorrectRand [Fintype α] (μ : PMF (Fin n → α))
    (A : RandCardStrategy n α) : ℝ :=
  ∑ w : Fin n → α, (μ w).toReal * ∑ k : Fin n, (A k (deckPrefix k w) (w k)).toReal

lemma expectedCorrectRand_def [Fintype α] (μ : PMF (Fin n → α)) (A : RandCardStrategy n α) :
    expectedCorrectRand μ A =
      ∑ w : Fin n → α, (μ w).toReal * ∑ k : Fin n, (A k (deckPrefix k w) (w k)).toReal := by rfl

section ExpectedCorrect

variable [Fintype α] [DecidableEq α]

/-- The expected total number of correct guesses of a deterministic strategy `G` under deck
distribution `μ`. -/
noncomputable def expectedCorrect (μ : PMF (Fin n → α)) (G : DetCardStrategy n α) : ℝ :=
  ∑ w : Fin n → α, (μ w).toReal * (correctCount G w : ℝ)

lemma expectedCorrect_def (μ : PMF (Fin n → α)) (G : DetCardStrategy n α) :
    expectedCorrect μ G = ∑ w : Fin n → α, (μ w).toReal * (correctCount G w : ℝ) := by rfl

/-- The expected number of correct guesses of a deterministic strategy is nonnegative. -/
lemma expectedCorrect_nonneg (μ : PMF (Fin n → α)) (G : DetCardStrategy n α) :
    0 ≤ expectedCorrect μ G :=
  Finset.sum_nonneg fun _ _ ↦ mul_nonneg ENNReal.toReal_nonneg (Nat.cast_nonneg _)

/-- The expected number of correct guesses of a deterministic strategy is at most `n`. -/
lemma expectedCorrect_le (μ : PMF (Fin n → α)) (G : DetCardStrategy n α) :
    expectedCorrect μ G ≤ (n : ℝ) :=
  PMF.sum_toReal_mul_le μ Finset.univ (Nat.cast_nonneg n) fun w _ ↦
    Nat.cast_le.mpr (correctCount_le G w)

/-- Expressing the expected reward of a randomized complete-feedback strategy as a sum over rounds
and revealed prefixes weighted by conditional next-card probabilities. -/
lemma expectedCorrectRand_eq_sum_condNextCardProb (μ : PMF (Fin n → α))
    (A : RandCardStrategy n α) :
    expectedCorrectRand μ A =
      ∑ k : Fin n, ∑ h : Fin k.val → α,
        prefixProb μ k h * ∑ c : α, (A k h c).toReal * condNextCardProb μ k h c := by
  rw [expectedCorrectRand_def]
  simp_rw [Finset.mul_sum]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun k _ ↦ ?_
  rw [← Finset.sum_fiberwise_of_maps_to (s := Finset.univ) (t := Finset.univ)
    (g := fun w : Fin n → α ↦ (deckPrefix k w, w k)) (fun _ _ ↦ Finset.mem_univ _),
    Fintype.sum_prod_type]
  refine Finset.sum_congr rfl fun h _ ↦ Finset.sum_congr rfl fun c _ ↦ ?_
  have hfilt :
      Finset.univ.filter (fun w : Fin n → α ↦ (deckPrefix k w, w k) = (h, c)) =
        Finset.univ.filter (fun w : Fin n → α ↦ deckPrefix k w = h ∧ w k = c) := by
    ext w; simp [Prod.ext_iff]
  rw [hfilt, Finset.sum_congr rfl (g := fun w ↦ (μ w).toReal * (A k h c).toReal) fun w hw ↦ by
      obtain ⟨hh, hc⟩ := (Finset.mem_filter.mp hw).2; rw [hh, hc],
    ← Finset.sum_mul, ← jointPrefixNextProb_def, ← prefixProb_mul_condNextCardProb]
  ring

/-- Viewing a deterministic strategy as a randomized strategy preserves its expected reward. -/
lemma expectedCorrectRand_toRand (μ : PMF (Fin n → α)) (G : DetCardStrategy n α) :
    expectedCorrectRand μ G.toRand = expectedCorrect μ G := by
  rw [expectedCorrectRand_def, expectedCorrect_def]
  refine Finset.sum_congr rfl fun w _ ↦ congrArg _ ?_
  rw [correctCount_def, Finset.card_filter, Nat.cast_sum]
  refine Finset.sum_congr rfl fun k _ ↦ ?_
  rw [DetCardStrategy.toRand_apply, PMF.pure_apply]
  by_cases h : G k (deckPrefix k w) = w k <;> simp [h, Ne.symm]

/-- Expressing the expected reward of a deterministic complete-feedback strategy via prefix
probabilities and conditional next-card probabilities. -/
lemma expectedCorrect_eq_sum_condNextCardProb (μ : PMF (Fin n → α)) (G : DetCardStrategy n α) :
    expectedCorrect μ G =
      ∑ k : Fin n, ∑ h : Fin k.val → α,
        prefixProb μ k h * condNextCardProb μ k h (G k h) := by
  rw [← expectedCorrectRand_toRand, expectedCorrectRand_eq_sum_condNextCardProb]
  refine Finset.sum_congr rfl fun k _ ↦ Finset.sum_congr rfl fun h _ ↦ congrArg _ ?_
  rw [Finset.sum_eq_single (G k h)]
  · simp [DetCardStrategy.toRand_apply]
  · intro c _ hc; simp [DetCardStrategy.toRand_apply, PMF.pure_apply, hc]
  · exact fun hmem ↦ (hmem (Finset.mem_univ _)).elim

end ExpectedCorrect

section AuxiliaryRandomness

variable {Ω Υ : Type*}

/-- The real-valued total number of correct guesses made on sample point `ω` by a complete-feedback
strategy `A` using auxiliary randomness `U : Ω → Υ` against a random deck `W : Ω → Fin n → α`. -/
def auxCorrectCount [DecidableEq α] (A : ∀ k : Fin n, (Fin k.val → α) → Υ → α)
    (W : Ω → Fin n → α) (U : Ω → Υ) (ω : Ω) : ℝ :=
  ∑ k : Fin n, if A k (deckPrefix k (W ω)) (U ω) = W ω k then (1 : ℝ) else 0

lemma auxCorrectCount_def [DecidableEq α] (A : ∀ k : Fin n, (Fin k.val → α) → Υ → α)
    (W : Ω → Fin n → α) (U : Ω → Υ) (ω : Ω) :
    auxCorrectCount A W U ω =
      ∑ k : Fin n, if A k (deckPrefix k (W ω)) (U ω) = W ω k then (1 : ℝ) else 0 := by rfl

variable [Fintype α] [DecidableEq α] [MeasurableSpace α] [DiscreteMeasurableSpace α]
variable [MeasurableSpace Ω] [MeasurableSpace Υ]

private lemma measureReal_deck_event (P : Measure Ω) {μ : PMF (Fin n → α)}
    {W : Ω → Fin n → α} (hW_meas : Measurable W) (hW_law : P.map W = μ.toMeasure)
    (k : Fin n) (h : Fin k.val → α) (c : α) :
    P.real {ω | deckPrefix k (W ω) = h ∧ W ω k = c} = jointPrefixNextProb μ k h c := by
  let S : Set (Fin n → α) := {w : Fin n → α | deckPrefix k w = h ∧ w k = c}
  have hS : MeasurableSet S := MeasurableSet.of_discrete
  change P.real (W ⁻¹' S) = jointPrefixNextProb μ k h c
  rw [MeasureTheory.measureReal_def, ← Measure.map_apply hW_meas hS, hW_law,
    PMF.toMeasure_apply_eq_tsum μ S, tsum_fintype,
    ENNReal.toReal_sum fun w _ ↦ by
      by_cases hw : w ∈ S
      · simpa [Set.indicator_of_mem hw] using μ.apply_ne_top w
      · simp [Set.indicator_of_notMem hw]]
  rw [jointPrefixNextProb_def, Finset.sum_filter]
  refine Finset.sum_congr rfl fun w _ ↦ ?_
  by_cases hw : w ∈ S
  · simp [Set.indicator_of_mem hw, show deckPrefix k w = h ∧ w k = c from hw]
  · simp [Set.indicator_of_notMem hw, show ¬ (deckPrefix k w = h ∧ w k = c) from hw]

/-- Under independence of the random deck `W` (with law `μ`) and the auxiliary variable `U`, the
joint probability of prefix `h`, next card `c`, and auxiliary event `{U ∈ B}` factorizes as the
product of `jointPrefixNextProb μ k h c` and `P.real {ω | U ω ∈ B}`. -/
lemma measureReal_aux_prefix_next_eq (P : Measure Ω) {μ : PMF (Fin n → α)}
    {W : Ω → Fin n → α} {U : Ω → Υ}
    (hW_meas : Measurable W) (hW_law : P.map W = μ.toMeasure)
    (hWU : IndepFun W U P) {B : Set Υ} (hB : MeasurableSet B)
    (k : Fin n) (h : Fin k.val → α) (c : α) :
    P.real {ω | deckPrefix k (W ω) = h ∧ W ω k = c ∧ U ω ∈ B} =
      jointPrefixNextProb μ k h c * P.real {ω | U ω ∈ B} := by
  let S : Set (Fin n → α) := {w : Fin n → α | deckPrefix k w = h ∧ w k = c}
  have hS : MeasurableSet S := MeasurableSet.of_discrete
  have heq : {ω | deckPrefix k (W ω) = h ∧ W ω k = c ∧ U ω ∈ B} = W ⁻¹' S ∩ U ⁻¹' B := by
    ext ω; simp [S, and_assoc]
  rw [heq, MeasureTheory.measureReal_def, hWU.measure_inter_preimage_eq_mul S B hS hB,
    ENNReal.toReal_mul, ← MeasureTheory.measureReal_def, ← MeasureTheory.measureReal_def]
  exact congrArg (· * P.real (U ⁻¹' B)) (measureReal_deck_event P hW_meas hW_law k h c)

/-- Expectation identity for a complete-feedback strategy `A` using independent auxiliary randomness
`U`: the Bochner integral of `auxCorrectCount A W U` equals the sum over rounds and prefixes of the
conditional next-card probabilities averaged against `P.real {ω | A k h (U ω) = c}`. -/
theorem integral_auxCorrectCount_eq (P : Measure Ω) [IsProbabilityMeasure P]
    {μ : PMF (Fin n → α)} {W : Ω → Fin n → α} {U : Ω → Υ}
    (hW_meas : Measurable W) (hU_meas : Measurable U) (hW_law : P.map W = μ.toMeasure)
    (hWU : IndepFun W U P)
    (A : ∀ k : Fin n, (Fin k.val → α) → Υ → α)
    (hA_meas : ∀ (k : Fin n) (h : Fin k.val → α), Measurable (A k h)) :
    ∫ ω, auxCorrectCount A W U ω ∂P =
      ∑ k : Fin n, ∑ h : Fin k.val → α,
        prefixProb μ k h *
          ∑ c : α, P.real {ω | A k h (U ω) = c} * condNextCardProb μ k h c := by
  let E (k : Fin n) (h : Fin k.val → α) (c : α) : Set Ω :=
    {ω | deckPrefix k (W ω) = h ∧ W ω k = c ∧ A k h (U ω) = c}
  let hit (k : Fin n) (ω : Ω) : ℝ := if A k (deckPrefix k (W ω)) (U ω) = W ω k then 1 else 0
  have hE_meas (k : Fin n) (h : Fin k.val → α) (c : α) : MeasurableSet (E k h c) := by
    have h1 : MeasurableSet (W ⁻¹' {w : Fin n → α | deckPrefix k w = h ∧ w k = c}) :=
      hW_meas MeasurableSet.of_discrete
    have h2 : MeasurableSet ((A k h ∘ U) ⁻¹' {c}) :=
      ((hA_meas k h).comp hU_meas) (measurableSet_singleton c)
    convert h1.inter h2 using 1; ext ω; simp [E, and_assoc]
  have hround_eq (k : Fin n) :
      hit k = fun ω ↦ ∑ p : (Fin k.val → α) × α, (E k p.1 p.2).indicator (fun _ ↦ (1 : ℝ)) ω := by
    funext ω; dsimp only [hit]
    rw [Finset.sum_eq_single (deckPrefix k (W ω), W ω k)]
    · by_cases hhit : A k (deckPrefix k (W ω)) (U ω) = W ω k <;> simp [E, hhit]
    · rintro ⟨h, c⟩ _ hne
      apply Set.indicator_of_notMem; rintro ⟨hh, hc, _⟩; exact hne (Prod.ext hh.symm hc.symm)
    · exact fun hmem ↦ (hmem (Finset.mem_univ _)).elim
  have hround_int (k : Fin n) : Integrable (hit k) P := by
    rw [hround_eq k]
    exact integrable_finsetSum _ fun p _ ↦ (integrable_const (1 : ℝ)).indicator (hE_meas k p.1 p.2)
  rw [show (fun ω ↦ auxCorrectCount A W U ω) = fun ω ↦ ∑ k : Fin n, hit k ω from
      funext fun ω ↦ auxCorrectCount_def A W U ω,
    integral_finsetSum _ fun k _ ↦ hround_int k]
  refine Finset.sum_congr rfl fun k _ ↦ ?_
  rw [hround_eq k,
    integral_finsetSum _ fun p _ ↦ (integrable_const (1 : ℝ)).indicator (hE_meas k p.1 p.2)]
  simp_rw [integral_indicator_const _ (hE_meas k _ _), smul_eq_mul, mul_one]
  rw [Fintype.sum_prod_type]
  refine Finset.sum_congr rfl fun h _ ↦ ?_
  rw [Finset.mul_sum]
  refine Finset.sum_congr rfl fun c _ ↦ ?_
  have hfac := measureReal_aux_prefix_next_eq P hW_meas hW_law hWU
    (hA_meas k h (measurableSet_singleton c)) k h c
  change P.real {ω | deckPrefix k (W ω) = h ∧ W ω k = c ∧ U ω ∈ (A k h) ⁻¹' {c}} = _
  rw [hfac, ← prefixProb_mul_condNextCardProb]
  change (prefixProb μ k h * condNextCardProb μ k h c) * P.real {ω | A k h (U ω) = c} = _
  ring

end AuxiliaryRandomness

section LocalOptimality

variable [Fintype α] [DecidableEq α]

/-- A deterministic complete-feedback strategy `G` is locally optimal for a deck distribution `μ`
if after every prefix `h` of positive probability, `G k h` maximizes the conditional next-card
probability over all cards `c : α`. -/
@[expose]
def IsLocallyOptimalStrategy (μ : PMF (Fin n → α)) (G : DetCardStrategy n α) : Prop :=
  ∀ (k : Fin n) (h : Fin k.val → α),
    0 < prefixProb μ k h → ∀ c : α, condNextCardProb μ k h c ≤ condNextCardProb μ k h (G k h)

lemma isLocallyOptimalStrategy_def (μ : PMF (Fin n → α)) (G : DetCardStrategy n α) :
    IsLocallyOptimalStrategy μ G =
      (∀ (k : Fin n) (h : Fin k.val → α), 0 < prefixProb μ k h →
        ∀ c : α, condNextCardProb μ k h c ≤ condNextCardProb μ k h (G k h)) := rfl

@[grind =]
lemma isLocallyOptimalStrategy_iff {μ : PMF (Fin n → α)} {G : DetCardStrategy n α} :
    IsLocallyOptimalStrategy μ G ↔
      ∀ (k : Fin n) (h : Fin k.val → α), 0 < prefixProb μ k h →
        ∀ c : α, condNextCardProb μ k h c ≤ condNextCardProb μ k h (G k h) := Iff.rfl

/-- Positive witness on `Fin 2`: for the Dirac deck on `id : Fin 2 → Fin 2`, guessing `k` at round
`k` is locally optimal. -/
lemma exists_isLocallyOptimalStrategy_fin_two :
    ∃ (μ : PMF (Fin 2 → Fin 2)) (G : DetCardStrategy 2 (Fin 2)), IsLocallyOptimalStrategy μ G := by
  refine ⟨PMF.pure id, fun k _ ↦ k, fun k h hpos c ↦ ?_⟩
  have hid : deckPrefix k (id : Fin 2 → Fin 2) = h := by
    obtain ⟨w, hw, hwpos⟩ := (prefixProb_pos_iff (PMF.pure id) k h).mp hpos
    have hwid : w = id := by by_contra hne; simp [PMF.pure_apply, hne] at hwpos
    exact hwid ▸ hw
  have hge : 1 ≤ jointPrefixNextProb (PMF.pure (id : Fin 2 → Fin 2)) k h k := by
    rw [jointPrefixNextProb_def]
    simpa [PMF.pure_apply] using Finset.single_le_sum
      (s := Finset.univ.filter (fun w : Fin 2 → Fin 2 ↦ deckPrefix k w = h ∧ w k = k))
      (f := fun w : Fin 2 → Fin 2 ↦ ((PMF.pure (id : Fin 2 → Fin 2)) w).toReal)
      (fun _ _ ↦ ENNReal.toReal_nonneg) (Finset.mem_filter.mpr ⟨Finset.mem_univ _, hid, rfl⟩)
  exact (condNextCardProb_le_one _ _ _ _).trans <| by
    rw [condNextCardProb_def, le_div_iff₀ hpos, one_mul]
    exact (prefixProb_le_one _ _ _).trans hge

/-- Negative witness on `Fin 2`: for the Dirac deck on `id : Fin 2 → Fin 2`, always guessing `1`
is not locally optimal. -/
lemma exists_not_isLocallyOptimalStrategy_fin_two :
    ∃ (μ : PMF (Fin 2 → Fin 2)) (G : DetCardStrategy 2 (Fin 2)),
      ¬ IsLocallyOptimalStrategy μ G := by
  refine ⟨PMF.pure id, fun _ _ ↦ 1, fun hopt ↦ ?_⟩
  let h0 : Fin (0 : Fin 2).val → Fin 2 := Fin.elim0
  have hpos : 0 < prefixProb (PMF.pure id) 0 h0 := by
    rw [prefixProb_of_val_eq_zero _ rfl h0]; norm_num
  have hle := hopt 0 h0 hpos 0
  rw [condNextCardProb_of_val_eq_zero _ rfl h0 0, condNextCardProb_of_val_eq_zero _ rfl h0 1] at hle
  have h0_eq : ∑ w ∈ Finset.univ.filter (fun w : Fin 2 → Fin 2 ↦ w 0 = 0),
      ((PMF.pure (id : Fin 2 → Fin 2)) w).toReal = 1 := by
    rw [Finset.sum_eq_single (id : Fin 2 → Fin 2)]
    · simp [PMF.pure_apply]
    · intro _ _ hw; simp [PMF.pure_apply, hw]
    · exact fun hnot ↦ (hnot (Finset.mem_filter.mpr ⟨Finset.mem_univ _, rfl⟩)).elim
  have h1_eq : ∑ w ∈ Finset.univ.filter (fun w : Fin 2 → Fin 2 ↦ w 0 = 1),
      ((PMF.pure (id : Fin 2 → Fin 2)) w).toReal = 0 :=
    Finset.sum_eq_zero fun w hw ↦ by
      have hne : w ≠ id := fun heq ↦ by simpa [heq] using (Finset.mem_filter.mp hw).2
      simp [PMF.pure_apply, hne]
  linarith

/-- Any locally optimal deterministic strategy maximizes the expected number of correct guesses
among all randomized complete-feedback strategies. -/
theorem IsLocallyOptimalStrategy.expectedCorrectRand_le {μ : PMF (Fin n → α)}
    {G : DetCardStrategy n α} (hG : IsLocallyOptimalStrategy μ G) (A : RandCardStrategy n α) :
    expectedCorrectRand μ A ≤ expectedCorrect μ G := by
  rw [expectedCorrectRand_eq_sum_condNextCardProb, expectedCorrect_eq_sum_condNextCardProb]
  refine Finset.sum_le_sum fun k _ ↦ Finset.sum_le_sum fun h _ ↦ ?_
  by_cases hpos : 0 < prefixProb μ k h
  · exact mul_le_mul_of_nonneg_left
      (PMF.sum_toReal_mul_le (A k h) Finset.univ (condNextCardProb_nonneg μ k h (G k h))
        fun c _ ↦ hG k h hpos c) hpos.le
  · rw [le_antisymm (not_lt.mp hpos) (prefixProb_nonneg μ k h), zero_mul, zero_mul]

/-- Any locally optimal deterministic strategy achieves the greatest expected number of correct
guesses among all randomized complete-feedback strategies. -/
theorem IsLocallyOptimalStrategy.isGreatest_expectedCorrectRand {μ : PMF (Fin n → α)}
    {G : DetCardStrategy n α} (hG : IsLocallyOptimalStrategy μ G) :
    IsGreatest (Set.range (expectedCorrectRand μ)) (expectedCorrect μ G) :=
  ⟨⟨G.toRand, expectedCorrectRand_toRand μ G⟩, fun _ ⟨A, hA⟩ ↦ hA ▸ hG.expectedCorrectRand_le A⟩

/-- Any locally optimal deterministic strategy maximizes the expected number of correct guesses
among all deterministic complete-feedback strategies. -/
theorem IsLocallyOptimalStrategy.expectedCorrect_le {μ : PMF (Fin n → α)}
    {G : DetCardStrategy n α} (hG : IsLocallyOptimalStrategy μ G) (H : DetCardStrategy n α) :
    expectedCorrect μ H ≤ expectedCorrect μ G := by
  rw [← expectedCorrectRand_toRand μ H]; exact hG.expectedCorrectRand_le H.toRand

/-- Any locally optimal deterministic strategy achieves the greatest expected number of correct
guesses among all deterministic complete-feedback strategies. -/
theorem IsLocallyOptimalStrategy.isGreatest_expectedCorrect {μ : PMF (Fin n → α)}
    {G : DetCardStrategy n α} (hG : IsLocallyOptimalStrategy μ G) :
    IsGreatest (Set.range (expectedCorrect μ)) (expectedCorrect μ G) :=
  ⟨⟨G, rfl⟩, fun _ ⟨H, hH⟩ ↦ hH ▸ hG.expectedCorrect_le H⟩

/-- Any locally optimal deterministic strategy maximizes the expected number of correct guesses
among all measurable complete-feedback strategies driven by independent auxiliary randomness `U`. -/
theorem IsLocallyOptimalStrategy.integral_auxCorrectCount_le {Ω Υ : Type*}
    [MeasurableSpace α] [DiscreteMeasurableSpace α] [MeasurableSpace Ω] [MeasurableSpace Υ]
    (P : Measure Ω) [IsProbabilityMeasure P]
    {μ : PMF (Fin n → α)} {G : DetCardStrategy n α} (hG : IsLocallyOptimalStrategy μ G)
    {W : Ω → Fin n → α} {U : Ω → Υ}
    (hW_meas : Measurable W) (hU_meas : Measurable U) (hW_law : P.map W = μ.toMeasure)
    (hWU : IndepFun W U P) (A : ∀ k : Fin n, (Fin k.val → α) → Υ → α)
    (hA_meas : ∀ (k : Fin n) (h : Fin k.val → α), Measurable (A k h)) :
    ∫ ω, auxCorrectCount A W U ω ∂P ≤ expectedCorrect μ G := by
  rw [integral_auxCorrectCount_eq P hW_meas hU_meas hW_law hWU A hA_meas,
    expectedCorrect_eq_sum_condNextCardProb]
  refine Finset.sum_le_sum fun k _ ↦ Finset.sum_le_sum fun h _ ↦ ?_
  by_cases hpos : 0 < prefixProb μ k h
  · refine mul_le_mul_of_nonneg_left ?_ hpos.le
    have hsum_one : ∑ c : α, P.real {ω | A k h (U ω) = c} = 1 := by
      have hdisj : Set.PairwiseDisjoint (Finset.univ : Finset α)
          (fun c : α ↦ {ω | A k h (U ω) = c}) :=
        fun _ _ _ _ hne ↦ Set.disjoint_left.mpr fun _ h1 h2 ↦ hne (h1.symm.trans h2)
      rw [← MeasureTheory.measureReal_biUnion_finset hdisj
          (fun c _ ↦ ((hA_meas k h).comp hU_meas) (measurableSet_singleton c)),
        show (⋃ c ∈ (Finset.univ : Finset α), {ω | A k h (U ω) = c}) = Set.univ by ext; simp,
        probReal_univ]
    exact (Finset.sum_le_sum fun c _ ↦
        mul_le_mul_of_nonneg_left (hG k h hpos c) MeasureTheory.measureReal_nonneg).trans_eq <| by
      rw [← Finset.sum_mul, hsum_one, one_mul]
  · rw [le_antisymm (not_lt.mp hpos) (prefixProb_nonneg μ k h), zero_mul, zero_mul]

/-- Any locally optimal deterministic strategy achieves the greatest expected number of correct
guesses among all measurable complete-feedback strategies driven by independent auxiliary
randomness `U`. -/
theorem IsLocallyOptimalStrategy.isGreatest_integral_auxCorrectCount {Ω Υ : Type*}
    [MeasurableSpace α] [DiscreteMeasurableSpace α] [MeasurableSpace Ω] [MeasurableSpace Υ]
    (P : Measure Ω) [IsProbabilityMeasure P]
    {μ : PMF (Fin n → α)} {G : DetCardStrategy n α} (hG : IsLocallyOptimalStrategy μ G)
    {W : Ω → Fin n → α} {U : Ω → Υ}
    (hW_meas : Measurable W) (hU_meas : Measurable U) (hW_law : P.map W = μ.toMeasure)
    (hWU : IndepFun W U P) :
    IsGreatest
      ((fun A : ∀ k : Fin n, (Fin k.val → α) → Υ → α ↦ ∫ ω, auxCorrectCount A W U ω ∂P) ''
        {A | ∀ (k : Fin n) (h : Fin k.val → α), Measurable (A k h)})
      (expectedCorrect μ G) := by
  refine ⟨⟨fun k h _ ↦ G k h, fun _ _ ↦ measurable_const, ?_⟩, fun _ ⟨A, hA_meas, hA⟩ ↦
    hA ▸ hG.integral_auxCorrectCount_le P hW_meas hU_meas hW_law hWU A hA_meas⟩
  dsimp only
  rw [integral_auxCorrectCount_eq P hW_meas hU_meas hW_law hWU (fun k h _ ↦ G k h)
    (fun _ _ ↦ measurable_const), expectedCorrect_eq_sum_condNextCardProb]
  refine Finset.sum_congr rfl fun k _ ↦ Finset.sum_congr rfl fun h _ ↦ congrArg _ ?_
  rw [Finset.sum_eq_single (G k h)]
  · rw [show {_ω : Ω | G k h = G k h} = Set.univ by ext; simp, probReal_univ, one_mul]
  · intro c _ hc
    rw [show {_ω : Ω | G k h = c} = ∅ by ext; simp [Ne.symm hc],
      MeasureTheory.measureReal_empty, zero_mul]
  · exact fun hmem ↦ (hmem (Finset.mem_univ _)).elim

end LocalOptimality

end Strategies

/-! ### Permutation Decks, Uniform Harmonic Benchmark, and Total Variation Bounds -/

section PermDeck

/-- Pushforward of a permutation distribution `ν : PMF (Equiv.Perm (Fin n))` to a deck
distribution on `Fin n → Fin n`. -/
noncomputable def permDeckPMF {n : ℕ} (ν : PMF (Equiv.Perm (Fin n))) : PMF (Fin n → Fin n) :=
  ν.map fun σ : Equiv.Perm (Fin n) ↦ (σ : Fin n → Fin n)

lemma permDeckPMF_def {n : ℕ} (ν : PMF (Equiv.Perm (Fin n))) :
    permDeckPMF ν = ν.map fun σ : Equiv.Perm (Fin n) ↦ (σ : Fin n → Fin n) := by rfl

@[simp, grind =]
lemma permDeckPMF_apply_coe {n : ℕ} (ν : PMF (Equiv.Perm (Fin n))) (σ : Equiv.Perm (Fin n)) :
    permDeckPMF ν (σ : Fin n → Fin n) = ν σ := by
  rw [permDeckPMF_def, PMF.map_apply, tsum_eq_single σ]
  · simp
  · intro τ hτ
    have hne : (σ : Fin n → Fin n) ≠ (τ : Fin n → Fin n) :=
      fun heq ↦ hτ (DFunLike.coe_injective heq).symm
    simp [hne]

/-- `permDeckPMF ν` assigns probability $0$ to every non-injective word `w : Fin n → Fin n`. -/
lemma permDeckPMF_apply_of_not_injective {n : ℕ} (ν : PMF (Equiv.Perm (Fin n)))
    {w : Fin n → Fin n} (hw : ¬ Function.Injective w) :
    permDeckPMF ν w = 0 := by
  rw [permDeckPMF_def, PMF.map_apply, tsum_eq_zero_iff]
  intro σ
  have hne : w ≠ (σ : Fin n → Fin n) := fun heq ↦ hw (heq ▸ σ.injective)
  simp [hne]

/-- The expected number of correct guesses under `permDeckPMF ν` equals the expectation of
`correctCount G σ` over permutations `σ : Equiv.Perm (Fin n)`. -/
lemma expectedCorrect_permDeckPMF {n : ℕ} (ν : PMF (Equiv.Perm (Fin n)))
    (G : DetCardStrategy n (Fin n)) :
    expectedCorrect (permDeckPMF ν) G =
      ∑ σ : Equiv.Perm (Fin n), (ν σ).toReal * (correctCount G σ : ℝ) := by
  rw [expectedCorrect_def, ← Finset.sum_subset (Finset.subset_univ
    (Finset.univ.image fun σ : Equiv.Perm (Fin n) ↦ (σ : Fin n → Fin n)))]
  · rw [Finset.sum_image fun _ _ _ _ h ↦ DFunLike.coe_injective h]
    exact Finset.sum_congr rfl fun σ _ ↦ by rw [permDeckPMF_apply_coe]
  · intro w _ hw
    have hnotinj : ¬ Function.Injective w := fun hinj ↦
      hw (Finset.mem_image.mpr ⟨Equiv.ofBijective w
        (Finite.injective_iff_bijective.mp hinj), Finset.mem_univ _, rfl⟩)
    rw [permDeckPMF_apply_of_not_injective ν hnotinj, ENNReal.toReal_zero, zero_mul]

/-- The finite set of cards in `α` that have not yet appeared in the revealed prefix
`h : Fin m → α`. -/
def remainingCards {α : Type*} [Fintype α] [DecidableEq α] {m : ℕ} (h : Fin m → α) : Finset α :=
  Finset.univ \ Finset.univ.image h

lemma remainingCards_def {α : Type*} [Fintype α] [DecidableEq α] {m : ℕ} (h : Fin m → α) :
    remainingCards h = Finset.univ \ Finset.univ.image h := by rfl

@[grind =]
lemma mem_remainingCards_iff {α : Type*} [Fintype α] [DecidableEq α] {m : ℕ} (h : Fin m → α)
    (c : α) :
    c ∈ remainingCards h ↔ ∀ j : Fin m, h j ≠ c := by simp [remainingCards_def]

/-- For an injective prefix `h : Fin m → α`, exactly `Fintype.card α - m` cards remain. -/
lemma card_remainingCards_of_injective {α : Type*} [Fintype α] [DecidableEq α] {m : ℕ}
    {h : Fin m → α} (hh : Function.Injective h) :
    (remainingCards h).card = Fintype.card α - m := by
  rw [remainingCards_def, Finset.card_sdiff_of_subset (Finset.subset_univ _), Finset.card_univ,
    Finset.card_image_of_injective _ hh, Finset.card_univ, Fintype.card_fin]

/-- Whenever strictly fewer than `Fintype.card α` cards have been revealed, at least one card
remains. -/
lemma remainingCards_nonempty {α : Type*} [Fintype α] [DecidableEq α] {m : ℕ}
    (hm : m < Fintype.card α) (h : Fin m → α) :
    (remainingCards h).Nonempty := by
  rw [← Finset.card_pos, remainingCards_def, Finset.card_sdiff_of_subset (Finset.subset_univ _),
    Finset.card_univ]
  have himg : (Finset.univ.image h).card ≤ m := Finset.card_image_le.trans_eq (Fintype.card_fin m)
  omega

/-- Under any permutation deck distribution `permDeckPMF ν`, guessing a card `c` that has already
been revealed (`c ∉ remainingCards h`) has conditional probability $0$. -/
lemma condNextCardProb_permDeckPMF_eq_zero_of_notMem_remainingCards {n : ℕ}
    (ν : PMF (Equiv.Perm (Fin n))) (k : Fin n) (h : Fin k.val → Fin n) {c : Fin n}
    (hc : c ∉ remainingCards h) :
    condNextCardProb (permDeckPMF ν) k h c = 0 := by
  rw [condNextCardProb_def, show jointPrefixNextProb (permDeckPMF ν) k h c = 0 from by
    rw [jointPrefixNextProb_def]
    refine Finset.sum_eq_zero fun w hw ↦ ?_
    obtain ⟨hh, hwk⟩ := (Finset.mem_filter.mp hw).2
    have hnot : ¬ ∀ j : Fin k.val, h j ≠ c := by simpa [mem_remainingCards_iff] using hc
    push Not at hnot; obtain ⟨j, hj⟩ := hnot
    have hnotinj : ¬ Function.Injective w := fun hinj ↦
      (ne_of_lt j.isLt) (congrArg Fin.val (hinj <| by
        change deckPrefix k w j = w k; rw [hh, hj, hwk]))
    rw [permDeckPMF_apply_of_not_injective ν hnotinj, ENNReal.toReal_zero], zero_div]

/-- The uniform probability mass function on `Equiv.Perm (Fin n)`, assigning probability
`(n!)⁻¹` to every permutation. -/
noncomputable def uniformPermPMF (n : ℕ) : PMF (Equiv.Perm (Fin n)) :=
  PMF.ofFintype (fun _ : Equiv.Perm (Fin n) ↦ ((Nat.factorial n : ℝ≥0∞))⁻¹) (by
    rw [Finset.sum_const, Finset.card_univ, Fintype.card_perm, Fintype.card_fin, nsmul_eq_mul]
    exact ENNReal.mul_inv_cancel (Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero n))
      (ENNReal.natCast_ne_top _))

lemma uniformPermPMF_def (n : ℕ) :
    uniformPermPMF n =
      PMF.ofFintype (fun _ : Equiv.Perm (Fin n) ↦ ((Nat.factorial n : ℝ≥0∞))⁻¹) (by
        rw [Finset.sum_const, Finset.card_univ, Fintype.card_perm, Fintype.card_fin, nsmul_eq_mul]
        exact ENNReal.mul_inv_cancel (Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero n))
          (ENNReal.natCast_ne_top _)) := by rfl

@[simp, grind =]
lemma uniformPermPMF_apply_toReal (n : ℕ) (σ : Equiv.Perm (Fin n)) :
    (uniformPermPMF n σ).toReal = ((Nat.factorial n : ℝ))⁻¹ := by
  rw [uniformPermPMF_def, PMF.ofFintype_apply, ENNReal.toReal_inv, ENNReal.toReal_natCast]

private lemma injective_of_prefixProb_permDeckPMF_pos {n : ℕ} (ν : PMF (Equiv.Perm (Fin n)))
    {k : Fin n} {h : Fin k.val → Fin n} (hpos : 0 < prefixProb (permDeckPMF ν) k h) :
    Function.Injective h := by
  obtain ⟨w, hw, hwpos⟩ := (prefixProb_pos_iff (permDeckPMF ν) k h).mp hpos
  have hwinj : Function.Injective w := by
    by_contra hnot
    exact absurd (by rwa [permDeckPMF_apply_of_not_injective ν hnot, ENNReal.toReal_zero] at hwpos)
      (lt_irrefl (0 : ℝ))
  intro j₁ j₂ hjeq
  exact Fin.ext (congrArg (Fin.val : Fin n → ℕ)
    (hwinj (by simpa [← hw, deckPrefix_apply] using hjeq)))

private lemma exists_perm_deckPrefix_eq {n : ℕ} {k : Fin n} {h : Fin k.val → Fin n}
    (hh : Function.Injective h) :
    ∃ σ : Equiv.Perm (Fin n), deckPrefix k (σ : Fin n → Fin n) = h := by
  have hcard :
      Fintype.card {j : Fin n // k.val ≤ j.val} =
        Fintype.card {c : Fin n // c ∈ remainingCards h} := by
    rw [Fintype.card_subtype, Fintype.card_subtype]
    have hrem : (Finset.univ.filter fun c : Fin n ↦ c ∈ remainingCards h).card = n - k.val := by
      rw [show (Finset.univ.filter fun c : Fin n ↦ c ∈ remainingCards h) = remainingCards h by
          ext c; simp only [Finset.mem_filter, Finset.mem_univ, true_and],
        card_remainingCards_of_injective hh, Fintype.card_fin]
    have hlt_card : (Finset.univ.filter fun j : Fin n ↦ j.val < k.val).card = k.val :=
      (Finset.card_nbij (fun j : Fin n ↦ j.val)
        (fun _ hj ↦ Finset.mem_range.mpr (Finset.mem_filter.mp hj).2)
        (fun _ _ _ _ heq ↦ Fin.ext heq)
        (fun m hm ↦ ⟨⟨m, lt_trans (Finset.mem_range.mp hm) k.isLt⟩,
          Finset.mem_filter.mpr ⟨Finset.mem_univ _, Finset.mem_range.mp hm⟩, rfl⟩)).trans
        (Finset.card_range k.val)
    rw [hrem, show (Finset.univ.filter fun j : Fin n ↦ k.val ≤ j.val) =
        Finset.univ \ (Finset.univ.filter fun j : Fin n ↦ j.val < k.val) by ext j; simp [not_lt],
      Finset.card_sdiff_of_subset (Finset.subset_univ _), Finset.card_univ, Fintype.card_fin,
      hlt_card]
  let e := Fintype.equivOfCardEq hcard
  let f : Fin n → Fin n := fun j ↦
    if hj : j.val < k.val then h ⟨j.val, hj⟩ else (e ⟨j, Nat.le_of_not_lt hj⟩).val
  have hfinj : Function.Injective f := fun j₁ j₂ hjeq ↦ by
    by_cases h1 : j₁.val < k.val <;> by_cases h2 : j₂.val < k.val <;>
      simp only [f, h1, h2, ↓reduceDIte] at hjeq
    · exact Fin.ext (congrArg (Fin.val : Fin k.val → ℕ) (hh hjeq))
    · exact absurd hjeq ((mem_remainingCards_iff h _).mp
        (e ⟨j₂, Nat.le_of_not_lt h2⟩).property ⟨j₁.val, h1⟩)
    · exact absurd hjeq.symm ((mem_remainingCards_iff h _).mp
        (e ⟨j₁, Nat.le_of_not_lt h1⟩).property ⟨j₂.val, h2⟩)
    · exact congrArg Subtype.val (e.injective (Subtype.ext hjeq))
  refine ⟨Equiv.ofBijective f (Finite.injective_iff_bijective.mp hfinj), funext fun j ↦ ?_⟩
  change f ⟨j.val, lt_trans j.isLt k.isLt⟩ = h j
  simp only [f, j.isLt, ↓reduceDIte]

private lemma prefixProb_uniformPermPMF_pos_iff {n : ℕ} (k : Fin n) (h : Fin k.val → Fin n) :
    0 < prefixProb (permDeckPMF (uniformPermPMF n)) k h ↔ Function.Injective h := by
  refine ⟨injective_of_prefixProb_permDeckPMF_pos (uniformPermPMF n), fun hh ↦ ?_⟩
  obtain ⟨σ, hσ⟩ := exists_perm_deckPrefix_eq hh
  rw [prefixProb_pos_iff]
  exact ⟨σ, hσ, by rw [permDeckPMF_apply_coe, uniformPermPMF_apply_toReal]; positivity⟩

private lemma sum_inv_sub_eq_harmonic (n : ℕ) :
    ∑ k : Fin n, (1 : ℝ) / ((n - k.val : ℕ) : ℝ) = (harmonic n : ℝ) := by
  rw [harmonic, Rat.cast_sum]
  refine Finset.sum_nbij (fun k : Fin n ↦ n - 1 - k.val)
    (fun k _ ↦ Finset.mem_range.mpr (by omega))
    (fun k₁ _ k₂ _ heq ↦ Fin.ext (by dsimp only at heq; omega))
    (fun i hi ↦ ⟨⟨n - 1 - i, by have := Finset.mem_range.mp hi; omega⟩,
      Finset.mem_univ _, by dsimp only; have := Finset.mem_range.mp hi; omega⟩)
    (fun k _ ↦ by rw [show n - k.val = n - 1 - k.val + 1 by omega,
      Rat.cast_inv, Rat.cast_natCast, one_div])

/-- Under the uniform permutation distribution `uniformPermPMF n`, after any prefix `h` of
positive probability, every remaining card `c ∈ remainingCards h` is equally likely with
conditional probability `1 / (n - k.val)`. -/
theorem condNextCardProb_uniformPermPMF {n : ℕ} (k : Fin n) {h : Fin k.val → Fin n}
    (hpos : 0 < prefixProb (permDeckPMF (uniformPermPMF n)) k h) {c : Fin n}
    (hc : c ∈ remainingCards h) :
    condNextCardProb (permDeckPMF (uniformPermPMF n)) k h c = 1 / ((n - k.val : ℕ) : ℝ) := by
  have hh : Function.Injective h := injective_of_prefixProb_permDeckPMF_pos (uniformPermPMF n) hpos
  have hsym : ∀ c₁ ∈ remainingCards h, ∀ c₂ ∈ remainingCards h,
      jointPrefixNextProb (permDeckPMF (uniformPermPMF n)) k h c₁ =
        jointPrefixNextProb (permDeckPMF (uniformPermPMF n)) k h c₂ := by
    intro c₁ hc₁ c₂ hc₂
    rw [jointPrefixNextProb_def, jointPrefixNextProb_def]
    let swap : Equiv.Perm (Fin n) := Equiv.swap c₁ c₂
    have hpref_pres : ∀ w : Fin n → Fin n,
        deckPrefix k w = h → deckPrefix k (fun j ↦ swap (w j)) = h := fun w hpref ↦
      funext fun j ↦ by
        rw [deckPrefix_apply, show w ⟨j.val, lt_trans j.isLt k.isLt⟩ = h j from congrFun hpref j]
        exact Equiv.swap_apply_of_ne_of_ne
          ((mem_remainingCards_iff h c₁).mp hc₁ j) ((mem_remainingCards_iff h c₂).mp hc₂ j)
    refine Finset.sum_nbij (fun w : Fin n → Fin n ↦ fun j ↦ swap (w j))
      (fun w hw ↦ by
        obtain ⟨hp, hk⟩ := (Finset.mem_filter.mp hw).2
        exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, hpref_pres w hp,
          by dsimp only; rw [hk]; exact Equiv.swap_apply_left c₁ c₂⟩)
      (fun _ _ _ _ heq ↦ funext fun j ↦ swap.injective (congrFun heq j))
      (fun w hw ↦ by
        obtain ⟨hp, hk⟩ := (Finset.mem_filter.mp hw).2
        exact ⟨fun j ↦ swap (w j), Finset.mem_filter.mpr ⟨Finset.mem_univ _, hpref_pres w hp,
          by dsimp only; rw [hk]; exact Equiv.swap_apply_right c₁ c₂⟩,
          funext fun j ↦ Equiv.swap_apply_self c₁ c₂ (w j)⟩)
      (fun w _ ↦ by
        by_cases hinj : Function.Injective w
        · let σ : Equiv.Perm (Fin n) :=
            Equiv.ofBijective w (Finite.injective_iff_bijective.mp hinj)
          have hσ : (σ : Fin n → Fin n) = w := rfl
          have hτ : ((swap * σ : Equiv.Perm (Fin n)) : Fin n → Fin n) = fun j ↦ swap (w j) := rfl
          rw [← hτ, ← hσ, permDeckPMF_apply_coe, permDeckPMF_apply_coe,
            uniformPermPMF_apply_toReal, uniformPermPMF_apply_toReal]
        · have hnot' : ¬ Function.Injective (fun j ↦ swap (w j)) :=
            fun h' ↦ hinj fun _ _ hij ↦ h' (congrArg swap hij)
          rw [permDeckPMF_apply_of_not_injective _ hinj,
            permDeckPMF_apply_of_not_injective _ hnot'])
  have hsum :
      ((n - k.val : ℕ) : ℝ) * condNextCardProb (permDeckPMF (uniformPermPMF n)) k h c = 1 := by
    have h1 := sum_condNextCardProb_eq_one_of_pos (permDeckPMF (uniformPermPMF n)) k hpos
    rw [← Finset.sum_subset (Finset.subset_univ (remainingCards h))] at h1
    · rw [Finset.sum_congr rfl
          (g := fun _ ↦ condNextCardProb (permDeckPMF (uniformPermPMF n)) k h c)
          (fun d hd ↦ by rw [condNextCardProb_def, condNextCardProb_def, hsym d hd c hc]),
        Finset.sum_const, nsmul_eq_mul, card_remainingCards_of_injective hh,
        Fintype.card_fin] at h1
      exact h1
    · exact fun _ _ hd ↦ condNextCardProb_permDeckPMF_eq_zero_of_notMem_remainingCards _ k h hd
  have hpos_rem : (0 : ℝ) < ((n - k.val : ℕ) : ℝ) := Nat.cast_pos.mpr (Nat.sub_pos_of_lt k.isLt)
  exact eq_div_of_mul_eq hpos_rem.ne' (by linarith)

/-- Under the uniform permutation distribution `uniformPermPMF n`, every deterministic strategy `G`
that guesses a remaining card after every injective prefix achieves expected reward equal to the
$n$-th harmonic number `harmonic n`. -/
theorem expectedCorrect_uniformPermPMF_eq_harmonic {n : ℕ} (G : DetCardStrategy n (Fin n))
    (hG : ∀ (k : Fin n) (h : Fin k.val → Fin n), Function.Injective h → G k h ∈ remainingCards h) :
    expectedCorrect (permDeckPMF (uniformPermPMF n)) G = (harmonic n : ℝ) := by
  rw [expectedCorrect_eq_sum_condNextCardProb, ← sum_inv_sub_eq_harmonic n]
  refine Finset.sum_congr rfl fun k _ ↦ ?_
  rw [Finset.sum_congr rfl (g := fun h ↦
        prefixProb (permDeckPMF (uniformPermPMF n)) k h * (1 / ((n - k.val : ℕ) : ℝ))) fun h _ ↦ by
      by_cases hpos : 0 < prefixProb (permDeckPMF (uniformPermPMF n)) k h
      · exact congrArg _ (condNextCardProb_uniformPermPMF k hpos
          (hG k h ((prefixProb_uniformPermPMF_pos_iff k h).mp hpos)))
      · rw [le_antisymm (not_lt.mp hpos) (prefixProb_nonneg _ _ _), zero_mul, zero_mul],
    ← Finset.sum_mul, sum_prefixProb_eq_one, one_mul]

/-- For any permutation distribution `ν`, any locally optimal strategy achieves expected reward at
least the uniform harmonic benchmark `harmonic n`. -/
theorem harmonic_le_expectedCorrect_of_isLocallyOptimal {n : ℕ} (ν : PMF (Equiv.Perm (Fin n)))
    {G : DetCardStrategy n (Fin n)} (hG : IsLocallyOptimalStrategy (permDeckPMF ν) G) :
    (harmonic n : ℝ) ≤ expectedCorrect (permDeckPMF ν) G := by
  rw [expectedCorrect_eq_sum_condNextCardProb, ← sum_inv_sub_eq_harmonic n]
  refine Finset.sum_le_sum fun k _ ↦ ?_
  have hpos_rem : (0 : ℝ) < ((n - k.val : ℕ) : ℝ) := Nat.cast_pos.mpr (Nat.sub_pos_of_lt k.isLt)
  rw [show 1 / ((n - k.val : ℕ) : ℝ) = ∑ h : Fin k.val → Fin n,
      prefixProb (permDeckPMF ν) k h * (1 / ((n - k.val : ℕ) : ℝ)) by
    rw [← Finset.sum_mul, sum_prefixProb_eq_one, one_mul]]
  refine Finset.sum_le_sum fun h _ ↦ ?_
  by_cases hpos : 0 < prefixProb (permDeckPMF ν) k h
  · refine mul_le_mul_of_nonneg_left ?_ hpos.le
    have hh : Function.Injective h := injective_of_prefixProb_permDeckPMF_pos ν hpos
    have h1 := sum_condNextCardProb_eq_one_of_pos (permDeckPMF ν) k hpos
    rw [← Finset.sum_subset (Finset.subset_univ (remainingCards h))] at h1
    · have hle : (1 : ℝ) ≤ ((n - k.val : ℕ) : ℝ) *
          condNextCardProb (permDeckPMF ν) k h (G k h) :=
        h1.symm.trans_le <| (Finset.sum_le_sum fun c _ ↦ hG k h hpos c).trans_eq <| by
          rw [Finset.sum_const, nsmul_eq_mul, card_remainingCards_of_injective hh, Fintype.card_fin]
      exact (div_le_iff₀ hpos_rem).mpr (by linarith)
    · exact fun _ _ hc ↦ condNextCardProb_permDeckPMF_eq_zero_of_notMem_remainingCards ν k h hc
  · rw [le_antisymm (not_lt.mp hpos) (prefixProb_nonneg _ _ _), zero_mul, zero_mul]

/-- Sharp total variation comparison bound for permutation decks: for any two permutation
distributions `ν₁, ν₂` and any deterministic strategy `G`, the difference in expected correct
guesses is bounded by `n * finTvDist ν₁.toProbDist ν₂.toProbDist`. -/
theorem abs_expectedCorrect_permDeckPMF_sub_le_finTvDist {n : ℕ}
    (ν₁ ν₂ : PMF (Equiv.Perm (Fin n))) (G : DetCardStrategy n (Fin n)) :
    |expectedCorrect (permDeckPMF ν₁) G - expectedCorrect (permDeckPMF ν₂) G| ≤
      (n : ℝ) * finTvDist ν₁.toProbDist ν₂.toProbDist := by
  rw [expectedCorrect_permDeckPMF, expectedCorrect_permDeckPMF, finTvDist_apply]
  let d : Equiv.Perm (Fin n) → ℝ := fun σ ↦ ν₁.toProbDist σ - ν₂.toProbDist σ
  have hconst : ∑ σ : Equiv.Perm (Fin n), d σ * ((n : ℝ) / 2) = 0 := by
    rw [← Finset.sum_mul]
    simp [d, Finset.sum_sub_distrib, PMF.toProbDist_apply, PMF.sum_toReal_eq_one]
  have hshift :
      (∑ σ : Equiv.Perm (Fin n), (ν₁ σ).toReal * (correctCount G σ : ℝ)) -
        (∑ σ : Equiv.Perm (Fin n), (ν₂ σ).toReal * (correctCount G σ : ℝ)) =
      ∑ σ : Equiv.Perm (Fin n), d σ * ((correctCount G σ : ℝ) - (n : ℝ) / 2) := by
    rw [← sub_zero (_ - _), ← hconst, ← Finset.sum_sub_distrib, ← Finset.sum_sub_distrib]
    exact Finset.sum_congr rfl fun _ _ ↦ by simp only [d, PMF.toProbDist_apply]; ring
  rw [hshift]
  refine (Finset.abs_sum_le_sum_abs _ _).trans <|
    (Finset.sum_le_sum (g := fun σ ↦ |d σ| * ((n : ℝ) / 2)) fun σ _ ↦ ?_).trans_eq
      (by rw [← Finset.sum_mul]; ring)
  rw [abs_mul]
  refine mul_le_mul_of_nonneg_left (abs_le.mpr ?_) (abs_nonneg _)
  have : (0 : ℝ) ≤ (correctCount G σ : ℝ) := Nat.cast_nonneg _
  have hn : (correctCount G σ : ℝ) ≤ (n : ℝ) := Nat.cast_le.mpr (correctCount_le G σ)
  exact ⟨by linarith, by linarith⟩

/-- Excess expected reward above the uniform harmonic benchmark `harmonic n` for a strategy `G`
that always guesses a remaining card is bounded by
`n * finTvDist ν.toProbDist (uniformPermPMF n).toProbDist`. -/
theorem expectedCorrect_permDeckPMF_sub_harmonic_le {n : ℕ} (ν : PMF (Equiv.Perm (Fin n)))
    (G : DetCardStrategy n (Fin n))
    (hG : ∀ (k : Fin n) (h : Fin k.val → Fin n), Function.Injective h → G k h ∈ remainingCards h) :
    expectedCorrect (permDeckPMF ν) G - (harmonic n : ℝ) ≤
      (n : ℝ) * finTvDist ν.toProbDist (uniformPermPMF n).toProbDist := by
  rw [← expectedCorrect_uniformPermPMF_eq_harmonic G hG]
  exact (le_abs_self _).trans
    (abs_expectedCorrect_permDeckPMF_sub_le_finTvDist ν (uniformPermPMF n) G)

/-- Event-supremum characterization of normalized discrete total variation distance between two
probability mass functions `P, Q : PMF Ω` on a finite space `Ω`. -/
theorem finTvDist_pmf_eq_sSup_finset {Ω : Type*} [Fintype Ω] (P Q : PMF Ω) :
    finTvDist P.toProbDist Q.toProbDist =
      sSup (Set.range fun B : Finset Ω ↦
        |(∑ ω ∈ B, (P ω).toReal) - ∑ ω ∈ B, (Q ω).toReal|) := by
  classical
  let d : Ω → ℝ := fun ω ↦ (P ω).toReal - (Q ω).toReal
  let Bpos : Finset Ω := Finset.univ.filter fun ω : Ω ↦ 0 ≤ d ω
  have hsum_zero : ∑ ω : Ω, d ω = 0 := by
    simp [d, Finset.sum_sub_distrib, PMF.sum_toReal_eq_one]
  have hpos_nonneg : 0 ≤ ∑ ω ∈ Bpos, d ω :=
    Finset.sum_nonneg fun ω hω ↦ (Finset.mem_filter.mp hω).2
  have hneg : ∀ ω, ω ∉ Bpos → d ω < 0 := fun ω hω ↦
    lt_of_not_ge fun hge ↦ hω (Finset.mem_filter.mpr ⟨Finset.mem_univ ω, hge⟩)
  have htv_eq : finTvDist P.toProbDist Q.toProbDist = ∑ ω ∈ Bpos, d ω := by
    rw [finTvDist_apply]
    have hcompl_eq : ∑ ω ∈ Bposᶜ, (-d ω) = ∑ ω ∈ Bpos, d ω := by
      have hsplit := Finset.sum_add_sum_compl Bpos d
      rw [hsum_zero] at hsplit; rw [Finset.sum_neg_distrib]; linarith
    have h1 : ∑ ω ∈ Bpos, |d ω| = ∑ ω ∈ Bpos, d ω :=
      Finset.sum_congr rfl fun ω hω ↦ abs_of_nonneg (Finset.mem_filter.mp hω).2
    have h2 : ∑ ω ∈ Bposᶜ, |d ω| = ∑ ω ∈ Bposᶜ, (-d ω) :=
      Finset.sum_congr rfl fun ω hω ↦ abs_of_neg (hneg ω (Finset.mem_compl.mp hω))
    change (1 / 2 : ℝ) * ∑ ω : Ω, |d ω| = _
    rw [← Finset.sum_add_sum_compl Bpos (fun ω ↦ |d ω|), h1, h2, hcompl_eq]; ring
  have hupper : ∀ B : Finset Ω, ∑ ω ∈ B, d ω ≤ ∑ ω ∈ Bpos, d ω := fun B ↦ by
    have hsplitB : ∑ ω ∈ B, d ω = (∑ ω ∈ B ∩ Bpos, d ω) + ∑ ω ∈ B \ Bpos, d ω := by
      rw [← Finset.sum_union (Finset.disjoint_left.mpr fun _ h1 h2 ↦
        (Finset.mem_sdiff.mp h2).2 (Finset.mem_inter.mp h1).2),
        Finset.union_comm, Finset.sdiff_union_inter]
    have h1 : ∑ ω ∈ B ∩ Bpos, d ω ≤ ∑ ω ∈ Bpos, d ω :=
      Finset.sum_le_sum_of_subset_of_nonneg Finset.inter_subset_right
        fun _ hω _ ↦ (Finset.mem_filter.mp hω).2
    have h2 : ∑ ω ∈ B \ Bpos, d ω ≤ 0 :=
      Finset.sum_nonpos fun ω hω ↦ (hneg ω (Finset.mem_sdiff.mp hω).2).le
    linarith
  symm
  refine IsGreatest.csSup_eq ⟨⟨Bpos, ?_⟩, ?_⟩
  · dsimp only; rw [htv_eq, ← Finset.sum_sub_distrib, abs_of_nonneg hpos_nonneg]
  · rintro _ ⟨B, rfl⟩
    dsimp only; rw [htv_eq, ← Finset.sum_sub_distrib, abs_le]
    have hcomplB := Finset.sum_add_sum_compl B d
    rw [hsum_zero] at hcomplB
    exact ⟨by linarith [hupper Bᶜ], hupper B⟩

end PermDeck

end PaperLib.ProbabilityTheory
