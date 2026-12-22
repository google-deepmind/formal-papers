/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The PaperLib contributors
-/
module

public import PaperLib.Computability.ComputableAnalysis.CauchyReal
public import PaperLib.MeasureTheory.Constructions.BinaryExpansion
public import TauCeti.Computability.SingleOracle.Evaln

import Mathlib.Probability.Independence.InfinitePi
import PaperLib.Computability.TuringDegree.Enumeration.Basic
import TauCeti.Computability.RE
import TauCeti.Computability.SingleOracle.Primrec

/-!
# Probabilistic Computability and the de Leeuw–Moore–Shannon–Shapiro Theorems

This module formalizes probabilistic Turing computability in the model of de Leeuw, Moore,
Shannon, and Shapiro (1956), using single-oracle partial recursive programs
(`TauCeti.Oracle.Single.Code`) equipped with an independent Bernoulli coin-tossing tape
(`MeasureTheory.cantorBernoulliMeasure`) accessed via `Computability.boolTapeOracle`. All results
are proved unconditionally under standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`):

- **Coin-toss tape oracle and finite-stage cylinders**: `boolTapeOracle`, `boolListAnswers`,
  `probMachineEvent`, `probMachineStageEvent`, `probMachineAcceptWords`, cylinder decomposition,
  measurability, stage monotonicity, and mutual disjointness across distinct outputs.
- **Bernoulli output probabilities and rational stage approximation**: `probMachineOutputProb`,
  `probMachineStageProb`, monotone limit `probMachineOutputProb_eq_iSup`, uniqueness above `1 / 2`,
  `wordBernoulliWeightRat`, `probMachineStageProbRat`, and explicit stage error bounds.
- **Computable-bias equivalence (Theorems 1–2)**: recursive enumerability of
  `{(n, m) | r < P(n ↦ m)}` for computable bias `p ≤ 1` and computable threshold `r`, partial and
  total computability above `1 / 2`, and equivalence with `Nat.Partrec` and `Computable`.
- **Non-computable bias separation (Theorem 3)**: a single fixed machine encoding arbitrary
  binary sequences `φ : ℕ → Bool` into a Bernoulli bias `p ≤ 1` with success probability `≥ 2 / 3`,
  computing non-computable sets when the bias is non-computable.

## Main definitions

- `Computability.boolTapeOracle`: coin-tossing tape oracle `ℕ → ℕ` induced by `ω : ℕ → Bool`.
- `Computability.boolListAnswers`: finite prefix answer function induced by `w : List Bool`.
- `Computability.probMachineEvent`, `Computability.probMachineStageEvent`: full and stage-`s`
  halting events of a probabilistic machine on input `n` with output `m`.
- `Computability.probMachineAcceptWords`: duplicate-free list of length-`s` accepting prefix words.
- `Computability.probMachineOutputProb`, `Computability.probMachineStageProb`: exact full and
  stage-`s` Bernoulli output probabilities under `MeasureTheory.cantorBernoulliMeasure p`.
- `Computability.wordBernoulliWeightRat`, `Computability.probMachineStageProbRat`: rational
  Bernoulli word weights and stage-`s` output probabilities.

## Main results

- `Computability.probMachineStageEvent_eq_biUnion_wordCylinder`,
  `Computability.measurableSet_probMachineEvent`, `Computability.disjoint_probMachineEvent`:
  cylinder decomposition, Borel measurability, and pairwise disjointness of output events.
- `Computability.probMachineOutputProb_eq_iSup`,
  `Computability.eq_of_half_lt_probMachineOutputProb`,
  `Computability.computable_probMachineStageProbRat`,
  `Computability.abs_probMachineStageProb_sub_rat_le`: monotone stage limit, uniqueness above
  `1 / 2`, computability of rational stage probabilities, and explicit stage approximation error.
- `Computability.rePred_probMachineOutputProb_gt_of_isComputablePoint`,
  `Computability.rePred_probMachineOutputProb_gt`: recursive enumerability above computable
  thresholds for computable bias `p ≤ 1`.
- `Computability.partrec_of_probMachine_gt_half`,
  `Computability.computable_of_probMachine_gt_half`,
  `Computability.partrec_iff_exists_probMachine`,
  `Computability.computable_iff_exists_probMachine`: equivalence between computable-bias
  probabilistic machines (threshold `> 1 / 2`) and partial recursive / computable functions.
- `Computability.exists_probMachine_encoding_boolSeq`,
  `Computability.exists_incomputable_of_probMachine_noncomputable_bias`: universal bias-encoding
  machine and separation for non-computable biases.

## References

- K. de Leeuw, E. F. Moore, C. E. Shannon, and N. Shapiro, *Computability by Probabilistic
  Machines*, in *Automata Studies* (C. E. Shannon and J. McCarthy, eds.), Annals of Mathematics
  Studies **34**, Princeton University Press, Princeton, NJ, 1956, pp. 183–212,
  doi:10.1515/9781400882618.
- R. G. Downey and D. R. Hirschfeldt, *Algorithmic Randomness and Complexity*, Springer, New York,
  2010, doi:10.1007/978-0-387-68441-3, ISBN 978-0-387-95567-4.
- S. Arora and B. Barak, *Computational Complexity: A Modern Approach*, Cambridge University Press,
  Cambridge, 2009, ISBN 978-0-521-42426-4.
- O. Kallenberg, *Foundations of Modern Probability*, 3rd ed., Springer, Cham, 2021,
  doi:10.1007/978-3-030-61871-1, ISBN 978-3-030-61871-1.
* Michael Stephen Fiske, *Dynamic Level Sets*, arXiv:2602.22530 (2026) (source licensed under CC
  BY 4.0).

## Tags

probabilistic Turing machine, computable real, Bernoulli measure, de Leeuw-Moore-Shannon-Shapiro
-/

public section

namespace Computability

open scoped ENNReal NNReal
open Encodable Denumerable MeasureTheory ProbabilityTheory TauCeti.Oracle.Single

/-! ### Coin-toss tape oracle and stage-`s` finite prefix semantics -/

section StageSemantics

/-- Coin-tossing tape oracle `ℕ → ℕ` induced by an infinite binary sequence `ω : ℕ → Bool`,
returning `(ω z).toNat` (`0` for `false`, `1` for `true`) at query address `z`. -/
def boolTapeOracle (ω : ℕ → Bool) (z : ℕ) : ℕ :=
  (ω z).toNat

/-- Definitional formula for `Computability.boolTapeOracle`. -/
theorem boolTapeOracle_def (ω : ℕ → Bool) :
    boolTapeOracle ω = fun z ↦ (ω z).toNat := by rfl

/-- Pointwise evaluation formula for `Computability.boolTapeOracle`. -/
@[simp, grind =]
theorem boolTapeOracle_apply (ω : ℕ → Bool) (z : ℕ) :
    boolTapeOracle ω z = (ω z).toNat := by rfl

/-- Finite binary prefix oracle answers `ℕ → ℕ` induced by `w : List Bool`, defaulting to `0`
beyond `w.length`. -/
def boolListAnswers (w : List Bool) (z : ℕ) : ℕ :=
  (w.getD z false).toNat

/-- Definitional formula for `Computability.boolListAnswers`. -/
theorem boolListAnswers_def (w : List Bool) :
    boolListAnswers w = fun z ↦ (w.getD z false).toNat := by rfl

/-- Pointwise evaluation formula for `Computability.boolListAnswers`. -/
@[simp, grind =]
theorem boolListAnswers_apply (w : List Bool) (z : ℕ) :
    boolListAnswers w z = (w.getD z false).toNat := by rfl

/-- On every coordinate `z < w.length`, `boolListAnswers w z` agrees with `boolTapeOracle ω z`
whenever `ω ∈ PiNat.wordCylinder w`. -/
theorem boolListAnswers_eq_boolTapeOracle_of_mem_wordCylinder {w : List Bool} {ω : ℕ → Bool}
    (hω : ω ∈ PiNat.wordCylinder w) {z : ℕ} (hz : z < w.length) :
    boolListAnswers w z = boolTapeOracle ω z := by
  rw [boolListAnswers_apply, boolTapeOracle_apply, List.getD_eq_getElem?_getD,
    List.getElem?_eq_getElem hz, Option.getD_some, PiNat.mem_wordCylinder_iff.mp hω z hz]

/-- Event of coin-toss sequences `ω : ℕ → Bool` on which single-oracle program `c` outputs `m` on
input `n` with oracle `boolTapeOracle ω`. -/
def probMachineEvent (c : Code) (n m : ℕ) : Set (ℕ → Bool) :=
  {ω | m ∈ Code.eval (boolTapeOracle ω : ℕ →. ℕ) c n}

/-- Definitional equality for `Computability.probMachineEvent`. -/
theorem probMachineEvent_def (c : Code) (n m : ℕ) :
    probMachineEvent c n m = {ω | m ∈ Code.eval (boolTapeOracle ω : ℕ →. ℕ) c n} := by rfl

/-- Membership characterization for `Computability.probMachineEvent`. -/
@[simp, grind =]
theorem mem_probMachineEvent_iff {c : Code} {n m : ℕ} {ω : ℕ → Bool} :
    ω ∈ probMachineEvent c n m ↔ m ∈ Code.eval (boolTapeOracle ω : ℕ →. ℕ) c n := by rfl

/-- Stage-`s` event of coin-toss sequences `ω : ℕ → Bool` on which bounded evaluation of `c` at
fuel `s` on input `n` against `boolTapeOracle ω` halts with output `m`. -/
def probMachineStageEvent (c : Code) (s n m : ℕ) : Set (ℕ → Bool) :=
  {ω | ∃ d, Code.evaln (fun z ↦ some (boolTapeOracle ω z)) s c n = some d ∧ d.output = m}

/-- Definitional equality for `Computability.probMachineStageEvent`. -/
theorem probMachineStageEvent_def (c : Code) (s n m : ℕ) :
    probMachineStageEvent c s n m =
      {ω | ∃ d,
        Code.evaln (fun z ↦ some (boolTapeOracle ω z)) s c n = some d ∧ d.output = m} := by
  rfl

/-- Membership characterization for `Computability.probMachineStageEvent`. -/
theorem mem_probMachineStageEvent_iff {c : Code} {s n m : ℕ} {ω : ℕ → Bool} :
    ω ∈ probMachineStageEvent c s n m ↔
      ∃ d, Code.evaln (fun z ↦ some (boolTapeOracle ω z)) s c n = some d ∧ d.output = m := by
  rfl

/-- Duplicate-free list of all binary words `w` of length `s` on which stage-`s` bounded
evaluation of `c` at input `n` against `boolListAnswers w` halts with output `m`. -/
def probMachineAcceptWords (c : Code) (s n m : ℕ) : List (List Bool) :=
  (allBinaryWords s).filter fun w ↦
    (Code.evaln (fun z ↦ some (boolListAnswers w z)) s c n).map Code.Halt.output == some m

/-- Definitional formula for `Computability.probMachineAcceptWords`. -/
theorem probMachineAcceptWords_def (c : Code) (s n m : ℕ) :
    probMachineAcceptWords c s n m = (allBinaryWords s).filter fun w ↦
      (Code.evaln (fun z ↦ some (boolListAnswers w z)) s c n).map Code.Halt.output == some m := by
  rfl

/-- Membership characterization for `Computability.probMachineAcceptWords`. -/
theorem mem_probMachineAcceptWords_iff {c : Code} {s n m : ℕ} {w : List Bool} :
    w ∈ probMachineAcceptWords c s n m ↔ w.length = s ∧
      ∃ d, Code.evaln (fun z ↦ some (boolListAnswers w z)) s c n = some d ∧ d.output = m := by
  rw [probMachineAcceptWords_def, List.mem_filter, mem_allBinaryWords_iff, beq_iff_eq,
    Option.map_eq_some_iff]

/-- Every word in `probMachineAcceptWords c s n m` has length `s`. -/
theorem length_mem_probMachineAcceptWords {c : Code} {s n m : ℕ} {w : List Bool}
    (hw : w ∈ probMachineAcceptWords c s n m) : w.length = s :=
  (mem_probMachineAcceptWords_iff.mp hw).1

private lemma nodup_allBinaryWords (d : ℕ) : (allBinaryWords d).Nodup := by
  induction d with
  | zero => simp [allBinaryWords_zero]
  | succ d ih =>
    rw [allBinaryWords_succ, List.nodup_append]
    refine ⟨ih.map fun _ _ h ↦ by simpa using h, ih.map fun _ _ h ↦ by simpa using h, ?_⟩
    rintro _ hw₁ _ hw₂ rfl
    rcases List.mem_map.mp hw₁ with ⟨_, _, h₁⟩
    rcases List.mem_map.mp hw₂ with ⟨_, _, h₂⟩
    exact absurd (h₁.trans h₂.symm) (by simp)

/-- `probMachineAcceptWords c s n m` contains no duplicate words. -/
theorem nodup_probMachineAcceptWords (c : Code) (s n m : ℕ) :
    (probMachineAcceptWords c s n m).Nodup :=
  (nodup_allBinaryWords s).filter _

private lemma primrec_bool_toNat : Primrec Bool.toNat :=
  (Primrec.cond Primrec.id (Primrec.const 1) (Primrec.const 0)).of_eq fun b ↦ by cases b <;> rfl

private lemma primrec₂_boolListAnswers : Primrec₂ boolListAnswers :=
  (primrec_bool_toNat.comp (Primrec.list_getD false)).to₂

/-- Enumerating `probMachineAcceptWords` is primitive recursive in `(c, s, n, m)`. -/
theorem primrec_probMachineAcceptWords :
    Primrec fun p : Code × ℕ × ℕ × ℕ ↦
      probMachineAcceptWords p.1 p.2.1 p.2.2.1 p.2.2.2 := by
  have hσ : Primrec₂ fun (w : List Bool) (z : ℕ) ↦ some (boolListAnswers w z) :=
    (Primrec.option_some.comp primrec₂_boolListAnswers).to₂
  have hrun : Primrec fun q : List Bool × (Code × ℕ × ℕ × ℕ) ↦
      Code.evaln (fun z ↦ some (boolListAnswers q.1 z)) q.2.2.1 q.2.1 q.2.2.2.1 :=
    (Code.primrec_evaln hσ).comp <|
      (Primrec.fst (α := List Bool) (β := Code × ℕ × ℕ × ℕ)).pair <|
        (Primrec.fst.comp (Primrec.snd.comp Primrec.snd)).pair <|
          (Primrec.fst.comp Primrec.snd).pair
            (Primrec.fst.comp (Primrec.snd.comp (Primrec.snd.comp Primrec.snd)))
  have hevaln : Primrec fun q : List Bool × (Code × ℕ × ℕ × ℕ) ↦
      (Code.evaln (fun z ↦ some (boolListAnswers q.1 z)) q.2.2.1 q.2.1 q.2.2.2.1).map
        Code.Halt.output :=
    Primrec.option_map hrun (Code.Halt.primrec_output.comp Primrec.snd).to₂
  have hR : PrimrecRel fun (w : List Bool) (p : Code × ℕ × ℕ × ℕ) ↦
      (Code.evaln (fun z ↦ some (boolListAnswers w z)) p.2.1 p.1 p.2.2.1).map
        Code.Halt.output = some p.2.2.2 :=
    Primrec.eq.comp hevaln
      (Primrec.option_some.comp
        (Primrec.snd.comp (Primrec.snd.comp (Primrec.snd.comp Primrec.snd))))
  refine (hR.listFilter.comp
    (primrec_allBinaryWords.comp (Primrec.fst.comp Primrec.snd)) Primrec.id).of_eq fun p ↦ ?_
  rw [probMachineAcceptWords_def]
  exact List.filter_congr fun w _ ↦ Bool.eq_iff_iff.mpr (by simp)

/-- Stage events `probMachineStageEvent c s n m` are monotone in the stage `s`. -/
theorem monotone_probMachineStageEvent (c : Code) (n m : ℕ) :
    Monotone fun s ↦ probMachineStageEvent c s n m :=
  fun _ _ hle _ ⟨d, hd, hm⟩ ↦ ⟨d, Code.evaln_mono hle hd, hm⟩

/-- The full event `probMachineEvent c n m` is the countable union of its finite-stage events. -/
theorem probMachineEvent_eq_iUnion_stage (c : Code) (n m : ℕ) :
    probMachineEvent c n m = ⋃ s : ℕ, probMachineStageEvent c s n m := by
  ext ω
  simp only [mem_probMachineEvent_iff, Set.mem_iUnion, mem_probMachineStageEvent_iff]
  exact Code.mem_eval_iff_exists_evaln (σ := fun z ↦ some (boolTapeOracle ω z))
    (fun z y ↦ by simp [eq_comm])

private lemma evaln_boolListAnswers_iff_of_mem_wordCylinder {w : List Bool} {ω : ℕ → Bool}
    {s : ℕ} {c : Code} {n : ℕ} (hs : w.length = s) (hω : ω ∈ PiNat.wordCylinder w) :
    Code.evaln (fun z ↦ some (boolListAnswers w z)) s c n =
      Code.evaln (fun z ↦ some (boolTapeOracle ω z)) s c n := by
  refine Option.ext fun d ↦ ⟨fun hd ↦ ?_, fun hd ↦ ?_⟩ <;>
    exact Code.evaln_eq_some_of_eqOn hd fun z hz ↦ by
      have hzu : z < w.length :=
        (Set.mem_Iio.mp hz).trans_le ((Code.evaln_use_le hd).trans_eq hs.symm)
      rw [boolListAnswers_eq_boolTapeOracle_of_mem_wordCylinder hω hzu]

/-- Finite-cylinder decomposition: `probMachineStageEvent c s n m` is the finite union of word
cylinders `PiNat.wordCylinder w` over `w ∈ probMachineAcceptWords c s n m`. -/
theorem probMachineStageEvent_eq_biUnion_wordCylinder (c : Code) (s n m : ℕ) :
    probMachineStageEvent c s n m =
      ⋃ w ∈ probMachineAcceptWords c s n m, PiNat.wordCylinder w := by
  ext ω
  simp only [mem_probMachineStageEvent_iff, Set.mem_iUnion, mem_probMachineAcceptWords_iff,
    exists_prop]
  refine ⟨fun ⟨d, hd, hm⟩ ↦ ?_, fun ⟨w, ⟨hwlen, d, hd, hm⟩, hω⟩ ↦ ?_⟩
  · have hmem : ω ∈ PiNat.wordCylinder (prefixWord ω s) :=
      mem_wordCylinder_iff_isPrefix_prefixWord.mpr (by simp)
    refine ⟨prefixWord ω s, ⟨length_prefixWord ω s, d, ?_, hm⟩, hmem⟩
    rwa [evaln_boolListAnswers_iff_of_mem_wordCylinder (length_prefixWord ω s) hmem]
  · refine ⟨d, ?_, hm⟩
    rwa [← evaln_boolListAnswers_iff_of_mem_wordCylinder hwlen hω]

/-- Every finite-stage event `probMachineStageEvent c s n m` is measurable. -/
@[measurability]
theorem measurableSet_probMachineStageEvent (c : Code) (s n m : ℕ) :
    MeasurableSet (probMachineStageEvent c s n m) := by
  rw [probMachineStageEvent_eq_biUnion_wordCylinder]
  exact MeasurableSet.biUnion (Set.to_countable _) fun w _ ↦ PiNat.measurableSet_wordCylinder w

/-- Every probabilistic machine output event `probMachineEvent c n m` is measurable. -/
@[measurability]
theorem measurableSet_probMachineEvent (c : Code) (n m : ℕ) :
    MeasurableSet (probMachineEvent c n m) := by
  rw [probMachineEvent_eq_iUnion_stage]
  exact MeasurableSet.iUnion fun s ↦ measurableSet_probMachineStageEvent c s n m

/-- Events corresponding to distinct outputs `m₁ ≠ m₂` on the same input `n` are disjoint. -/
theorem disjoint_probMachineEvent (c : Code) (n : ℕ) {m₁ m₂ : ℕ} (hne : m₁ ≠ m₂) :
    Disjoint (probMachineEvent c n m₁) (probMachineEvent c n m₂) := by
  rw [Set.disjoint_left]
  intro ω h₁ h₂
  exact hne (Part.mem_unique h₁ h₂)

end StageSemantics

/-! ### Bernoulli output probabilities and rational stage approximation -/

section StageProbabilities

/-- Probability `(cantorBernoulliMeasure p).real (probMachineEvent c n m)` that single-oracle
program `c` on input `n` outputs `m` under Bernoulli coin-flip measure of bias `p`. -/
noncomputable def probMachineOutputProb (p : ℝ≥0) (c : Code) (n m : ℕ) : ℝ :=
  (cantorBernoulliMeasure p).real (probMachineEvent c n m)

/-- Definitional formula for `Computability.probMachineOutputProb`. -/
theorem probMachineOutputProb_def (p : ℝ≥0) (c : Code) (n m : ℕ) :
    probMachineOutputProb p c n m =
      (cantorBernoulliMeasure p).real (probMachineEvent c n m) := by rfl

/-- Stage-`s` output probability
`(cantorBernoulliMeasure p).real (probMachineStageEvent c s n m)`. -/
noncomputable def probMachineStageProb (p : ℝ≥0) (c : Code) (s n m : ℕ) : ℝ :=
  (cantorBernoulliMeasure p).real (probMachineStageEvent c s n m)

/-- Definitional formula for `Computability.probMachineStageProb`. -/
theorem probMachineStageProb_def (p : ℝ≥0) (c : Code) (s n m : ℕ) :
    probMachineStageProb p c s n m =
      (cantorBernoulliMeasure p).real (probMachineStageEvent c s n m) := by rfl

/-- `probMachineOutputProb p c n m` is nonnegative. -/
theorem probMachineOutputProb_nonneg (p : ℝ≥0) (c : Code) (n m : ℕ) :
    0 ≤ probMachineOutputProb p c n m :=
  measureReal_nonneg

/-- `probMachineOutputProb p c n m` is at most `1`. -/
theorem probMachineOutputProb_le_one (p : ℝ≥0) (c : Code) (n m : ℕ) :
    probMachineOutputProb p c n m ≤ 1 :=
  measureReal_le_one

/-- Output probabilities for distinct outputs `m₁ ≠ m₂` sum to at most `1`. -/
theorem probMachineOutputProb_add_le_one (p : ℝ≥0) (c : Code) (n : ℕ) {m₁ m₂ : ℕ}
    (hne : m₁ ≠ m₂) :
    probMachineOutputProb p c n m₁ + probMachineOutputProb p c n m₂ ≤ 1 := by
  rw [probMachineOutputProb_def, probMachineOutputProb_def,
    ← measureReal_union (disjoint_probMachineEvent c n hne)
      (measurableSet_probMachineEvent c n m₂)]
  exact measureReal_le_one

/-- At most one output `m` can have `probMachineOutputProb p c n m > 1 / 2`. -/
theorem eq_of_half_lt_probMachineOutputProb {p : ℝ≥0} {c : Code} {n m₁ m₂ : ℕ}
    (h₁ : (1 / 2 : ℝ) < probMachineOutputProb p c n m₁)
    (h₂ : (1 / 2 : ℝ) < probMachineOutputProb p c n m₂) : m₁ = m₂ := by
  by_contra hne
  have hle := probMachineOutputProb_add_le_one p c n hne
  linarith

/-- `probMachineStageProb p c s n m` is nonnegative. -/
theorem probMachineStageProb_nonneg (p : ℝ≥0) (c : Code) (s n m : ℕ) :
    0 ≤ probMachineStageProb p c s n m :=
  measureReal_nonneg

/-- `probMachineStageProb p c s n m` is at most `1`. -/
theorem probMachineStageProb_le_one (p : ℝ≥0) (c : Code) (s n m : ℕ) :
    probMachineStageProb p c s n m ≤ 1 :=
  measureReal_le_one

/-- Stage probabilities `probMachineStageProb p c s n m` are monotone in `s`. -/
theorem monotone_probMachineStageProb (p : ℝ≥0) (c : Code) (n m : ℕ) :
    Monotone fun s ↦ probMachineStageProb p c s n m :=
  fun _ _ hle ↦ measureReal_mono (monotone_probMachineStageEvent c n m hle)

/-- Every stage probability is bounded above by the full output probability. -/
theorem probMachineStageProb_le_outputProb (p : ℝ≥0) (c : Code) (s n m : ℕ) :
    probMachineStageProb p c s n m ≤ probMachineOutputProb p c n m :=
  measureReal_mono ((probMachineEvent_eq_iUnion_stage c n m).symm ▸
    Set.subset_iUnion (fun k ↦ probMachineStageEvent c k n m) s)

/-- The stage probabilities converge to the full output probability as `s → ∞`. -/
theorem tendsto_probMachineStageProb (p : ℝ≥0) (c : Code) (n m : ℕ) :
    Filter.Tendsto (fun s ↦ probMachineStageProb p c s n m) Filter.atTop
      (nhds (probMachineOutputProb p c n m)) := by
  have htend :
      Filter.Tendsto (fun s ↦ cantorBernoulliMeasure p (probMachineStageEvent c s n m))
        Filter.atTop (nhds (cantorBernoulliMeasure p (probMachineEvent c n m))) := by
    rw [probMachineEvent_eq_iUnion_stage]
    exact MeasureTheory.tendsto_measure_iUnion_atTop (monotone_probMachineStageEvent c n m)
  have hcont := (ENNReal.continuousAt_toReal
    (measure_ne_top (cantorBernoulliMeasure p) (probMachineEvent c n m))).tendsto
  exact hcont.comp htend

/-- Monotone supremum formula:
`probMachineOutputProb p c n m = ⨆ s, probMachineStageProb p c s n m`. -/
theorem probMachineOutputProb_eq_iSup (p : ℝ≥0) (c : Code) (n m : ℕ) :
    probMachineOutputProb p c n m = ⨆ s : ℕ, probMachineStageProb p c s n m :=
  tendsto_nhds_unique (tendsto_probMachineStageProb p c n m)
    (tendsto_atTop_ciSup (monotone_probMachineStageProb p c n m)
      ⟨1, fun _ ⟨_, hs⟩ ↦ hs ▸ probMachineStageProb_le_one p c _ n m⟩)

/-- A strict lower bound `r < probMachineOutputProb p c n m` holds iff it already holds at some
finite stage `s`. -/
theorem lt_probMachineOutputProb_iff_exists_stage {p : ℝ≥0} {c : Code} {n m : ℕ} {r : ℝ} :
    r < probMachineOutputProb p c n m ↔ ∃ s : ℕ, r < probMachineStageProb p c s n m := by
  rw [probMachineOutputProb_eq_iSup]
  exact lt_ciSup_iff ⟨1, fun _ ⟨_, hs⟩ ↦ hs ▸ probMachineStageProb_le_one p c _ n m⟩

/-- Rational Bernoulli weight of a binary word `w` under rational zero-probability `q`, defined as
the product of `q` for each `false` entry and `1 - q` for each `true` entry. -/
def wordBernoulliWeightRat (q : ℚ) (w : List Bool) : ℚ :=
  (w.map fun b ↦ if b then 1 - q else q).prod

/-- Definitional formula for `Computability.wordBernoulliWeightRat`. -/
theorem wordBernoulliWeightRat_def (q : ℚ) (w : List Bool) :
    wordBernoulliWeightRat q w = (w.map fun b ↦ if b then 1 - q else q).prod := by rfl

/-- The Bernoulli weight of the empty word `[]` is `1`. -/
@[simp, grind =]
theorem wordBernoulliWeightRat_nil (q : ℚ) : wordBernoulliWeightRat q [] = 1 := by rfl

/-- Prepending bit `b` to `w` multiplies `wordBernoulliWeightRat q w` by
`if b then 1 - q else q`. -/
@[simp, grind =]
theorem wordBernoulliWeightRat_cons (q : ℚ) (b : Bool) (w : List Bool) :
    wordBernoulliWeightRat q (b :: w) =
      (if b then 1 - q else q) * wordBernoulliWeightRat q w := by
  simp [wordBernoulliWeightRat_def]

/-- Rational stage-`s` output probability of `c` outputting `m` on input `n` under coin bias `q`.
-/
def probMachineStageProbRat (q : ℚ) (c : Code) (s n m : ℕ) : ℚ :=
  ((probMachineAcceptWords c s n m).map (wordBernoulliWeightRat q)).sum

/-- Definitional formula for `Computability.probMachineStageProbRat`. -/
theorem probMachineStageProbRat_def (q : ℚ) (c : Code) (s n m : ℕ) :
    probMachineStageProbRat q c s n m =
      ((probMachineAcceptWords c s n m).map (wordBernoulliWeightRat q)).sum := by rfl

private lemma computable_list_foldl {α β σ : Type*}
    [Primcodable α] [Primcodable β] [Primcodable σ]
    {l : α → List β} {z : α → σ} {op : α → σ × β → σ}
    (hl : Computable l) (hz : Computable z) (hop : Computable₂ op) :
    Computable fun a ↦ (l a).foldl (fun s b ↦ op a (s, b)) (z a) := by
  have hstep := Computable.option_casesOn (α := α × ℕ × σ)
    (Computable.list_getElem?.comp (hl.comp Computable.fst) (Computable.fst.comp Computable.snd))
    (Computable.snd.comp Computable.snd)
    (hop.comp (Computable.fst.comp Computable.fst)
      ((Computable.snd.comp (Computable.snd.comp Computable.fst)).pair Computable.snd)).to₂
  have hrec := Computable.nat_rec (α := α × ℕ) Computable.snd (hz.comp Computable.fst)
    (hstep.comp ((Computable.fst.comp Computable.fst).pair Computable.snd)).to₂
  refine (hrec.comp (Computable.id.pair (Computable.list_length.comp hl))).of_eq fun a ↦ ?_
  suffices ∀ k : ℕ, Nat.rec (z a) (fun k ih ↦ Option.casesOn (l a)[k]? ih fun b ↦ op a (ih, b)) k
      = ((l a).take k).foldl (fun s b ↦ op a (s, b)) (z a) by simpa using this (l a).length
  intro k
  induction k with
  | zero => rfl
  | succ k ih =>
    dsimp only
    rw [ih]
    by_cases hk : k < (l a).length
    · rw [List.getElem?_eq_getElem hk, List.take_succ_eq_append_getElem hk, List.foldl_append]
      rfl
    · have hle : (l a).length ≤ k := not_lt.mp hk
      rw [List.getElem?_eq_none hle, List.take_of_length_le hle,
        List.take_of_length_le (hle.trans (Nat.le_succ k))]

private lemma computable_wordBernoulliWeightRat :
    Computable fun p : ℚ × List Bool ↦ wordBernoulliWeightRat p.1 p.2 := by
  have hstep : Computable₂ fun (p : ℚ × List Bool) (sb : ℚ × Bool) ↦
      sb.1 * (if sb.2 then 1 - p.1 else p.1) :=
    Computable₂.mk <| (computable_rat_mul.comp (Computable.fst.comp Computable.snd)
      (Computable.cond (Computable.snd.comp Computable.snd)
        (computable_rat_sub.comp (Computable.const (1 : ℚ)) (Computable.fst.comp Computable.fst))
        (Computable.fst.comp Computable.fst))).of_eq fun x ↦ by cases x.2.2 <;> simp
  refine (computable_list_foldl Computable.snd (Computable.const (1 : ℚ)) hstep).of_eq
    fun ⟨q, w⟩ ↦ by rw [wordBernoulliWeightRat_def, List.prod_eq_foldl, List.foldl_map]

/-- `probMachineStageProbRat` is computable in `(q, c, s, n, m)`. -/
theorem computable_probMachineStageProbRat :
    Computable fun p : ℚ × Code × ℕ × ℕ × ℕ ↦
      probMachineStageProbRat p.1 p.2.1 p.2.2.1 p.2.2.2.1 p.2.2.2.2 := by
  have hlist : Computable fun p : ℚ × Code × ℕ × ℕ × ℕ ↦
      (probMachineAcceptWords p.2.1 p.2.2.1 p.2.2.2.1 p.2.2.2.2).map
        (wordBernoulliWeightRat p.1) :=
    Computable.list_map (primrec_probMachineAcceptWords.to_comp.comp Computable.snd)
      (computable_wordBernoulliWeightRat.comp
        ((Computable.fst.comp Computable.fst).pair Computable.snd)).to₂
  have hadd : Computable₂ fun (_ : ℚ × Code × ℕ × ℕ × ℕ) (sq : ℚ × ℚ) ↦ sq.1 + sq.2 :=
    Computable₂.mk <| computable_rat_add.comp (Computable.fst.comp Computable.snd)
      (Computable.snd.comp Computable.snd)
  refine (computable_list_foldl hlist (Computable.const (0 : ℚ)) hadd).of_eq fun p ↦ ?_
  rw [probMachineStageProbRat_def, List.sum_eq_foldl]

private lemma cantorBernoulliMeasure_real_wordCylinder {p : ℝ≥0} (hp : p ≤ 1) (w : List Bool) :
    (cantorBernoulliMeasure p).real (PiNat.wordCylinder w) =
      ∏ i : Fin w.length, if w[i.val]'i.isLt then (1 - (p : ℝ)) else (p : ℝ) := by
  rw [MeasureTheory.measureReal_def, cantorBernoulliMeasure_wordCylinder hp w,
    ENNReal.toReal_prod]
  exact Finset.prod_congr rfl fun i _ ↦ by cases w[i.val]'i.isLt <;> simp [hp]

private lemma wordBernoulliWeightRat_cast {q : ℚ} (w : List Bool) :
    (wordBernoulliWeightRat q w : ℝ) =
      ∏ i : Fin w.length, if w[i.val]'i.isLt then (1 - (q : ℝ)) else (q : ℝ) := by
  induction w with
  | nil => simp
  | cons b w ih =>
    rw [wordBernoulliWeightRat_cons, Rat.cast_mul, ih]
    have hsplit := Fin.prod_univ_succ
      (fun i : Fin (w.length + 1) ↦ if (b :: w)[i.val]'i.isLt then (1 - (q : ℝ)) else (q : ℝ))
    cases b <;> simpa using hsplit.symm

private lemma abs_prod_sub_prod_le {d : ℕ} {a b : Fin d → ℝ} {δ : ℝ}
    (ha : ∀ i, a i ∈ Set.Icc (0 : ℝ) 1) (hb : ∀ i, b i ∈ Set.Icc (0 : ℝ) 1)
    (hδ : ∀ i, |a i - b i| ≤ δ) :
    |∏ i : Fin d, a i - ∏ i : Fin d, b i| ≤ (d : ℝ) * δ := by
  induction d with
  | zero => simp
  | succ d ih =>
    rw [Fin.prod_univ_succ, Fin.prod_univ_succ]
    rw [show a 0 * (∏ i : Fin d, a i.succ) - b 0 * (∏ i : Fin d, b i.succ) =
        (a 0 - b 0) * (∏ i : Fin d, a i.succ) +
          b 0 * ((∏ i : Fin d, a i.succ) - ∏ i : Fin d, b i.succ) by ring]
    have hpa0 : 0 ≤ ∏ i : Fin d, a i.succ := Finset.prod_nonneg fun i _ ↦ (ha i.succ).1
    have hpa1 : ∏ i : Fin d, a i.succ ≤ 1 :=
      Finset.prod_le_one₀ (fun i _ ↦ (ha i.succ).1) fun i _ ↦ (ha i.succ).2
    have hb0 : |b 0| ≤ 1 := abs_le.mpr ⟨by linarith [(hb 0).1], (hb 0).2⟩
    have hrec := ih (fun i ↦ ha i.succ) (fun i ↦ hb i.succ) (fun i ↦ hδ i.succ)
    calc |((a 0 - b 0) * ∏ i : Fin d, a i.succ) +
            b 0 * (∏ i : Fin d, a i.succ - ∏ i : Fin d, b i.succ)|
        ≤ |a 0 - b 0| * |∏ i : Fin d, a i.succ| +
            |b 0| * |∏ i : Fin d, a i.succ - ∏ i : Fin d, b i.succ| := by
          rw [← abs_mul, ← abs_mul]; exact abs_add_le _ _
      _ ≤ δ * 1 + 1 * ((d : ℝ) * δ) := by
          refine add_le_add (mul_le_mul (hδ 0) (by rwa [abs_of_nonneg hpa0])
            (abs_nonneg _) (le_trans (abs_nonneg _) (hδ 0)))
            (mul_le_mul hb0 hrec (abs_nonneg _) zero_le_one)
      _ = ((d + 1 : ℕ) : ℝ) * δ := by push_cast; ring

private lemma length_allBinaryWords (s : ℕ) : (allBinaryWords s).length = 2 ^ s := by
  induction s with
  | zero => simp [allBinaryWords_zero]
  | succ s ih =>
    simp only [allBinaryWords_succ, List.length_append, List.length_map, ih, pow_succ]
    omega

/-- Finite-additivity formula for `probMachineStageProb` over the pairwise disjoint cylinders of
length-`s` accepting words. -/
private lemma probMachineStageProb_eq_sum_wordCylinder (p : ℝ≥0) (c : Code) (s n m : ℕ) :
    probMachineStageProb p c s n m =
      ∑ w ∈ (probMachineAcceptWords c s n m).toFinset,
        (cantorBernoulliMeasure p).real (PiNat.wordCylinder w) := by
  let W := probMachineAcceptWords c s n m
  rw [probMachineStageProb_def, probMachineStageEvent_eq_biUnion_wordCylinder,
    show (⋃ w ∈ W, PiNat.wordCylinder w) = ⋃ w ∈ W.toFinset, PiNat.wordCylinder w by
      ext ω; simp only [Set.mem_iUnion, List.mem_toFinset],
    measureReal_biUnion_finset _ fun w _ ↦ PiNat.measurableSet_wordCylinder w]
  intro w₁ hw₁ w₂ hw₂ hne
  dsimp only [Function.onFun]
  rw [PiNat.disjoint_wordCylinder_iff]
  have hlen₁ := length_mem_probMachineAcceptWords (List.mem_toFinset.mp hw₁)
  have hlen₂ := length_mem_probMachineAcceptWords (List.mem_toFinset.mp hw₂)
  have hpre {u v : List Bool} (hl : u.length = v.length) (h : ∃ r, u ++ r = v) : u = v := by
    rcases h with ⟨r, rfl⟩
    simp only [List.length_append] at hl
    simp [List.eq_nil_of_length_eq_zero (by omega : r.length = 0)]
  rintro (h | h)
  · exact hne (hpre (hlen₁.trans hlen₂.symm) h)
  · exact hne (hpre (hlen₂.trans hlen₁.symm) h).symm

/-- Explicit error bound between the exact Bernoulli stage probability
`probMachineStageProb p c s n m` and its rational approximation
`probMachineStageProbRat q c s n m`. -/
theorem abs_probMachineStageProb_sub_rat_le {p : ℝ≥0} (hp : p ≤ 1) {q : ℚ}
    (hq₀ : 0 ≤ q) (hq₁ : q ≤ 1) (c : Code) (s n m : ℕ) :
    |probMachineStageProb p c s n m - (probMachineStageProbRat q c s n m : ℝ)| ≤
      (2 : ℝ) ^ s * (s : ℝ) * |(p : ℝ) - (q : ℝ)| := by
  let W := probMachineAcceptWords c s n m
  have hnodup : W.Nodup := nodup_probMachineAcceptWords c s n m
  have hrat : (probMachineStageProbRat q c s n m : ℝ) =
      ∑ w ∈ W.toFinset, (wordBernoulliWeightRat q w : ℝ) := by
    rw [probMachineStageProbRat_def, Rat.cast_list_sum, List.map_map]
    exact (List.sum_toFinset (fun w ↦ (wordBernoulliWeightRat q w : ℝ)) hnodup).symm
  rw [probMachineStageProb_eq_sum_wordCylinder, hrat, ← Finset.sum_sub_distrib]
  have hword : ∀ w ∈ W.toFinset, |(cantorBernoulliMeasure p).real (PiNat.wordCylinder w) -
        (wordBernoulliWeightRat q w : ℝ)| ≤ (s : ℝ) * |(p : ℝ) - (q : ℝ)| := by
    intro w hw
    have hwlen : w.length = s := length_mem_probMachineAcceptWords (List.mem_toFinset.mp hw)
    rw [cantorBernoulliMeasure_real_wordCylinder hp w, wordBernoulliWeightRat_cast w]
    have hp0 : (0 : ℝ) ≤ p := p.val_nonneg
    have hp1 : (p : ℝ) ≤ 1 := NNReal.coe_le_one.mpr hp
    have hq0r : (0 : ℝ) ≤ q := by exact_mod_cast hq₀
    have hq1r : (q : ℝ) ≤ 1 := by exact_mod_cast hq₁
    have hdiff := abs_prod_sub_prod_le
      (a := fun i : Fin w.length ↦ if w[i.val]'i.isLt then (1 - (p : ℝ)) else (p : ℝ))
      (b := fun i : Fin w.length ↦ if w[i.val]'i.isLt then (1 - (q : ℝ)) else (q : ℝ))
      (δ := |(p : ℝ) - (q : ℝ)|)
      (fun i ↦ by cases w[i.val]'i.isLt <;> simp only [↓reduceIte, Bool.false_eq_true] <;>
        exact ⟨by linarith, by linarith⟩)
      (fun i ↦ by cases w[i.val]'i.isLt <;> simp only [↓reduceIte, Bool.false_eq_true] <;>
        exact ⟨by linarith, by linarith⟩)
      (fun i ↦ by cases w[i.val]'i.isLt <;> simp [abs_sub_comm (q : ℝ)])
    simpa [hwlen] using hdiff
  have hcard : W.toFinset.card ≤ 2 ^ s := by
    rw [List.toFinset_card_of_nodup hnodup, ← length_allBinaryWords s]
    exact List.length_filter_le _ _
  calc |∑ w ∈ W.toFinset, ((cantorBernoulliMeasure p).real (PiNat.wordCylinder w) -
          (wordBernoulliWeightRat q w : ℝ))|
      ≤ ∑ w ∈ W.toFinset, |(cantorBernoulliMeasure p).real (PiNat.wordCylinder w) -
          (wordBernoulliWeightRat q w : ℝ)| := Finset.abs_sum_le_sum_abs _ _
    _ ≤ ∑ _w ∈ W.toFinset, (s : ℝ) * |(p : ℝ) - (q : ℝ)| := Finset.sum_le_sum hword
    _ = (W.toFinset.card : ℝ) * ((s : ℝ) * |(p : ℝ) - (q : ℝ)|) := by
          rw [Finset.sum_const, nsmul_eq_mul]
    _ ≤ (2 : ℝ) ^ s * ((s : ℝ) * |(p : ℝ) - (q : ℝ)|) := by gcongr; exact_mod_cast hcard
    _ = (2 : ℝ) ^ s * (s : ℝ) * |(p : ℝ) - (q : ℝ)| := by ring

end StageProbabilities

/-! ### Computable-bias equivalence (de Leeuw–Moore–Shannon–Shapiro 1956) -/

section ComputableBiasTheorems

private def clampUnit (q : ℚ) : ℚ := if q ≤ 0 then 0 else if 1 ≤ q then 1 else q

private lemma clampUnit_nonneg (q : ℚ) : 0 ≤ clampUnit q := by
  dsimp only [clampUnit]; split_ifs <;> linarith

private lemma clampUnit_le_one (q : ℚ) : clampUnit q ≤ 1 := by
  dsimp only [clampUnit]; split_ifs <;> linarith

private lemma abs_sub_clampUnit_le {p : ℝ} (hp0 : 0 ≤ p) (hp1 : p ≤ 1) (q : ℚ) :
    |p - (clampUnit q : ℝ)| ≤ |p - (q : ℝ)| := by
  dsimp only [clampUnit]; split_ifs with hq0 hq1
  · have hqr : (q : ℝ) ≤ 0 := by exact_mod_cast hq0
    rw [Rat.cast_zero, sub_zero, abs_of_nonneg hp0, abs_of_nonneg (by linarith)]; linarith
  · have hqr : 1 ≤ (q : ℝ) := by exact_mod_cast hq1
    rw [Rat.cast_one, abs_sub_comm, abs_of_nonneg (by linarith),
      abs_sub_comm, abs_of_nonneg (by linarith)]; linarith
  · rfl

private lemma computable_clampUnit : Computable clampUnit := by
  have h0 : Computable fun q : ℚ ↦ decide (q ≤ 0) :=
    (ComputablePred.computable_of_manyOneReducible
      ⟨fun q : ℚ ↦ (q, 0), Computable.id.pair (Computable.const 0),
        fun _ ↦ Iff.rfl⟩ computablePred_rat_le).decide
  have h1 : Computable fun q : ℚ ↦ decide (1 ≤ q) :=
    (ComputablePred.computable_of_manyOneReducible
      ⟨fun q : ℚ ↦ (1, q), (Computable.const 1).pair Computable.id,
        fun _ ↦ Iff.rfl⟩ computablePred_rat_le).decide
  exact (Computable.cond h0 (Computable.const 0)
    (Computable.cond h1 (Computable.const 1) Computable.id)).of_eq fun q ↦ by
    dsimp only [clampUnit]; by_cases hq0 : q ≤ 0 <;> by_cases hq1 : 1 ≤ q <;> simp [hq0, hq1]

private lemma two_pow_mul_le_two_pow_two_mul (s : ℕ) :
    (2 : ℝ) ^ s * (s : ℝ) ≤ (2 : ℝ) ^ (2 * s) := by
  have hs : (s : ℝ) ≤ (2 : ℝ) ^ s := by exact_mod_cast Nat.lt_two_pow_self.le
  calc (2 : ℝ) ^ s * (s : ℝ) ≤ (2 : ℝ) ^ s * (2 : ℝ) ^ s := by gcongr
    _ = (2 : ℝ) ^ (2 * s) := by rw [← pow_add, two_mul]

/-- If the Bernoulli coin bias `p ≤ 1` and threshold `r : ℝ` are both `cauchyRepReal`-computable,
then the set of pairs `(n, m)` with `r < probMachineOutputProb p c n m` is computably
enumerable. -/
theorem rePred_probMachineOutputProb_gt_of_isComputablePoint {p : ℝ≥0} (hp : p ≤ 1)
    (hp_comp : cauchyRepReal.IsComputablePoint (p : ℝ)) {r : ℝ}
    (hr_comp : cauchyRepReal.IsComputablePoint r) (c : Code) :
    REPred fun nm : ℕ × ℕ ↦ r < probMachineOutputProb p c nm.1 nm.2 := by
  -- Step 1: Extract computable rational Cauchy sequences for `p` (clamped to `[0, 1]`) and `r`.
  obtain ⟨gp, hgp_comp, hgp_mem⟩ := Weihrauch.Representation.isComputablePoint_iff.mp hp_comp
  obtain ⟨gr, hgr_comp, hgr_mem⟩ := Weihrauch.Representation.isComputablePoint_iff.mp hr_comp
  let qp : ℕ → ℚ := fun l ↦ clampUnit (Denumerable.ofNat ℚ (gp l))
  let mr : ℕ → ℚ := fun k ↦ Denumerable.ofNat ℚ (gr k)
  have hqp_comp : Computable qp := computable_clampUnit.comp ((Computable.ofNat ℚ).comp hgp_comp)
  have hmr_comp : Computable mr := (Computable.ofNat ℚ).comp hgr_comp
  have hqp_err : ∀ l : ℕ, |(p : ℝ) - (qp l : ℝ)| ≤ (2 : ℝ) ^ (-(l : ℤ)) := fun l ↦
    (abs_sub_clampUnit_le (NNReal.coe_nonneg p) (by exact_mod_cast hp) _).trans
      (abs_sub_ofNat_le_of_mem_cauchyRepReal hgp_mem l)
  have hmr_err : ∀ k : ℕ, |r - (mr k : ℝ)| ≤ (2 : ℝ) ^ (-(k : ℤ)) :=
    abs_sub_ofNat_le_of_mem_cauchyRepReal hgr_mem
  -- Step 2: Build the computable witness predicate testing the stage-`s` gap against `2 * 2^(-k)`.
  have hs : Computable fun q : (ℕ × ℕ) × ℕ ↦ q.2.unpair.1 :=
    Computable.fst.comp (Computable.unpair.comp Computable.snd)
  have hk : Computable fun q : (ℕ × ℕ) × ℕ ↦ q.2.unpair.2 :=
    Computable.snd.comp (Computable.unpair.comp Computable.snd)
  have hl : Computable fun q : (ℕ × ℕ) × ℕ ↦ 2 * q.2.unpair.1 + q.2.unpair.2 :=
    Primrec.nat_add.to_comp.comp (Primrec.nat_mul.to_comp.comp (Computable.const 2) hs) hk
  have htol : Computable fun q : (ℕ × ℕ) × ℕ ↦ (2 : ℚ) * (1 / 2 : ℚ) ^ q.2.unpair.2 :=
    computable_rat_mul.comp (Computable.const 2)
      (computable_rat_pow.comp (Computable.const (1 / 2)) hk)
  have hstage : Computable fun q : (ℕ × ℕ) × ℕ ↦
      probMachineStageProbRat (qp (2 * q.2.unpair.1 + q.2.unpair.2)) c q.2.unpair.1
        q.1.1 q.1.2 :=
    (computable_probMachineStageProbRat.comp ((hqp_comp.comp hl).pair ((Computable.const c).pair
      (hs.pair ((Computable.fst.comp Computable.fst).pair
        (Computable.snd.comp Computable.fst)))))).of_eq fun _ ↦ rfl
  have hpred : ComputablePred fun q : (ℕ × ℕ) × ℕ ↦
      (2 : ℚ) * (1 / 2 : ℚ) ^ q.2.unpair.2 <
        probMachineStageProbRat (qp (2 * q.2.unpair.1 + q.2.unpair.2)) c q.2.unpair.1
          q.1.1 q.1.2 - mr q.2.unpair.2 :=
    ComputablePred.computable_of_manyOneReducible
      ⟨_, (htol.pair
        ((computable_rat_sub.comp hstage (hmr_comp.comp hk)).of_eq fun _ ↦ rfl)).of_eq
          fun _ ↦ rfl, fun _ ↦ Iff.rfl⟩ computablePred_rat_lt
  have hre : REPred fun nm : ℕ × ℕ ↦ ∃ sk : ℕ,
      (2 : ℚ) * (1 / 2 : ℚ) ^ sk.unpair.2 <
        probMachineStageProbRat (qp (2 * sk.unpair.1 + sk.unpair.2)) c sk.unpair.1
          nm.1 nm.2 - mr sk.unpair.2 := ComputablePred.rePred_exists hpred
  -- Step 3: Show the existential rational test is equivalent to `r < probMachineOutputProb`.
  refine hre.of_eq fun ⟨n, m⟩ ↦ ?_
  dsimp only
  rw [lt_probMachineOutputProb_iff_exists_stage]
  have hcast_tol : ∀ k : ℕ, (((2 : ℚ) * (1 / 2 : ℚ) ^ k : ℚ) : ℝ) =
      2 * (2 : ℝ) ^ (-(k : ℤ)) := fun k ↦ by
    push_cast; rw [one_div, inv_pow, zpow_neg, zpow_natCast]
  have herr_stage : ∀ s k : ℕ, |probMachineStageProb p c s n m -
        (probMachineStageProbRat (qp (2 * s + k)) c s n m : ℝ)| ≤ (2 : ℝ) ^ (-(k : ℤ)) := by
    intro s k
    have hbnd := abs_probMachineStageProb_sub_rat_le hp
      (clampUnit_nonneg _) (clampUnit_le_one _) c s n m (q := qp (2 * s + k))
    have h2 : (2 : ℝ) ^ s * (s : ℝ) * |(p : ℝ) - (qp (2 * s + k) : ℝ)| ≤
        (2 : ℝ) ^ (2 * s) * (2 : ℝ) ^ (-((2 * s + k : ℕ) : ℤ)) :=
      mul_le_mul (two_pow_mul_le_two_pow_two_mul s) (hqp_err (2 * s + k))
        (abs_nonneg _) (by positivity)
    have hexp : (2 : ℝ) ^ (2 * s) * (2 : ℝ) ^ (-((2 * s + k : ℕ) : ℤ)) =
        (2 : ℝ) ^ (-(k : ℤ)) := by
      rw [← zpow_natCast (2 : ℝ) (2 * s), ← zpow_add₀ (by norm_num)]; congr 1; omega
    exact hbnd.trans (h2.trans_eq hexp)
  constructor
  · rintro ⟨sk, hlt⟩
    let s := sk.unpair.1
    let k := sk.unpair.2
    have hltr : 2 * (2 : ℝ) ^ (-(k : ℤ)) <
        (probMachineStageProbRat (qp (2 * s + k)) c s n m : ℝ) - (mr k : ℝ) := by
      rw [← hcast_tol k]; exact_mod_cast hlt
    have hs1 := (abs_le.mp (herr_stage s k)).1
    have hr1 := (abs_le.mp (hmr_err k)).2
    exact ⟨s, by linarith⟩
  · rintro ⟨s, hlt⟩
    have htend : Filter.Tendsto (fun k : ℕ ↦ (4 : ℝ) * (2 : ℝ) ^ (-(k : ℤ)))
        Filter.atTop (nhds 0) := by
      simpa [zpow_neg, zpow_natCast, inv_pow] using
        (tendsto_pow_atTop_nhds_zero_of_lt_one (r := (2⁻¹ : ℝ)) (by positivity)
          (by norm_num)).const_mul (4 : ℝ)
    obtain ⟨k, hk⟩ := (htend.eventually (gt_mem_nhds (sub_pos.mpr hlt))).exists
    refine ⟨Nat.pair s k, ?_⟩
    have hs1 := (abs_le.mp (herr_stage s k)).2
    have hr1 := (abs_le.mp (hmr_err k)).1
    have hltr : (((2 : ℚ) * (1 / 2 : ℚ) ^ k : ℚ) : ℝ) <
        ((probMachineStageProbRat (qp (2 * s + k)) c s n m - mr k : ℚ) : ℝ) := by
      rw [hcast_tol k, Rat.cast_sub]; linarith
    rw [Nat.unpair_pair]; exact_mod_cast hltr

/-- **Computable-bias threshold enumerability** (de Leeuw–Moore–Shannon–Shapiro 1956): for any
computable coin bias `p ≤ 1` and rational threshold `r : ℚ`,
`{(n, m) | r < probMachineOutputProb p c n m}` is computably enumerable (`REPred`). -/
theorem rePred_probMachineOutputProb_gt {p : ℝ≥0} (hp : p ≤ 1)
    (hp_comp : cauchyRepReal.IsComputablePoint (p : ℝ)) (c : Code) (r : ℚ) :
    REPred fun nm : ℕ × ℕ ↦ (r : ℝ) < probMachineOutputProb p c nm.1 nm.2 :=
  rePred_probMachineOutputProb_gt_of_isComputablePoint hp hp_comp
    (isComputablePoint_cauchyRepReal_rat r) c

/-- **Computable-bias partial computability** (de Leeuw–Moore–Shannon–Shapiro 1956): any partial
function `f : ℕ →. ℕ` whose graph is realized by a probabilistic machine `c` with computable coin
bias `p ≤ 1` at probability strictly exceeding `1 / 2` is partial recursive (`Nat.Partrec`). -/
theorem partrec_of_probMachine_gt_half {p : ℝ≥0} (hp : p ≤ 1)
    (hp_comp : cauchyRepReal.IsComputablePoint (p : ℝ)) (c : Code) {f : ℕ →. ℕ}
    (hf : ∀ n m : ℕ, m ∈ f n ↔ (1 / 2 : ℝ) < probMachineOutputProb p c n m) :
    Nat.Partrec f := by
  have hre := rePred_probMachineOutputProb_gt hp hp_comp c (1 / 2)
  have hgraph : REPred fun nm : ℕ × ℕ ↦ nm.2 ∈ f nm.1 :=
    hre.of_eq fun ⟨n, m⟩ ↦ by simpa [Rat.cast_div] using (hf n m).symm
  exact Partrec.nat_iff.mp (PaperLib.partrec_iff_rePred_graph.mpr hgraph)

/-- **Computable-bias total computability** (de Leeuw–Moore–Shannon–Shapiro 1956): any total
function `f : ℕ → ℕ` realized by a probabilistic machine `c` with computable coin bias `p ≤ 1` at
probability strictly exceeding `1 / 2` on every input is computable. -/
theorem computable_of_probMachine_gt_half {p : ℝ≥0} (hp : p ≤ 1)
    (hp_comp : cauchyRepReal.IsComputablePoint (p : ℝ)) (c : Code) {f : ℕ → ℕ}
    (hf : ∀ n : ℕ, (1 / 2 : ℝ) < probMachineOutputProb p c n (f n)) :
    Computable f := by
  have hre := rePred_probMachineOutputProb_gt hp hp_comp c (1 / 2)
  have hgraph : REPred fun nm : ℕ × ℕ ↦ f nm.1 = nm.2 := by
    refine hre.of_eq fun ⟨n, m⟩ ↦ ?_; push_cast
    exact ⟨fun h ↦ eq_of_half_lt_probMachineOutputProb (hf n) h, fun h ↦ h ▸ hf n⟩
  exact PaperLib.computable_iff_rePred_graph.mpr hgraph

/-- Exact equivalence between partial recursive functions (`Nat.Partrec`) and functions computed
with probability strictly greater than `1 / 2` under any fixed computable bias `p ≤ 1`. -/
theorem partrec_iff_exists_probMachine {p : ℝ≥0} (hp : p ≤ 1)
    (hp_comp : cauchyRepReal.IsComputablePoint (p : ℝ)) (f : ℕ →. ℕ) :
    Nat.Partrec f ↔
      ∃ c : Code, ∀ n m : ℕ, m ∈ f n ↔ (1 / 2 : ℝ) < probMachineOutputProb p c n m := by
  refine ⟨fun hf ↦ ?_, fun ⟨c, hc⟩ ↦ partrec_of_probMachine_gt_half hp hp_comp c hc⟩
  obtain ⟨c, hc⟩ := Code.exists_forall_eval_eq_of_partrec hf
  refine ⟨c, fun n m ↦ ?_⟩
  by_cases hm : m ∈ f n
  · have huniv : probMachineEvent c n m = Set.univ := by
      ext ω; simp [probMachineEvent_def, hc (boolTapeOracle ω : ℕ →. ℕ), hm]
    rw [probMachineOutputProb_def, huniv, measureReal_def, measure_univ]; norm_num [hm]
  · have hempty : probMachineEvent c n m = ∅ := by
      ext ω; simp [probMachineEvent_def, hc (boolTapeOracle ω : ℕ →. ℕ), hm]
    rw [probMachineOutputProb_def, hempty, measureReal_empty]; norm_num [hm]

/-- Exact equivalence between total computable functions and total functions computed with
probability strictly greater than `1 / 2` under any fixed computable bias `p ≤ 1`. -/
theorem computable_iff_exists_probMachine {p : ℝ≥0} (hp : p ≤ 1)
    (hp_comp : cauchyRepReal.IsComputablePoint (p : ℝ)) (f : ℕ → ℕ) :
    Computable f ↔
      ∃ c : Code, ∀ n : ℕ, (1 / 2 : ℝ) < probMachineOutputProb p c n (f n) := by
  refine ⟨fun hf ↦ ?_, fun ⟨c, hc⟩ ↦ computable_of_probMachine_gt_half hp hp_comp c hc⟩
  obtain ⟨c, hc⟩ := (partrec_iff_exists_probMachine hp hp_comp (f : ℕ →. ℕ)).mp
    (Partrec.nat_iff.mp hf.partrec)
  exact ⟨c, fun n ↦ (hc n (f n)).mp (Part.mem_some_iff.mpr rfl)⟩

end ComputableBiasTheorems

/-! ### Non-computable bias separation (de Leeuw–Moore–Shannon–Shapiro 1956) -/

section NonComputableBiasConverse

private def addPairNat (q : ℕ) : ℕ := q.unpair.1 + q.unpair.2

private def sampleBoundNat (n : ℕ) : ℕ := 64 * 8 ^ (2 * n)

private def majorityModTestNat (p : ℕ) : ℕ :=
  (decide (32 * 8 ^ p.unpair.1 ≤ p.unpair.2 % (64 * 8 ^ p.unpair.1))).toNat

private lemma computable_addPairNat : Computable addPairNat :=
  (Primrec.nat_add.comp (Primrec.fst.comp Primrec.unpair)
    (Primrec.snd.comp Primrec.unpair)).to_comp.of_eq fun _ ↦ rfl

private lemma computable_sampleBoundNat : Computable sampleBoundNat :=
  (Primrec.nat_mul.comp (Primrec.const 64)
    (Primrec.nat_pow.comp (Primrec.const 8)
      (Primrec.nat_mul.comp (Primrec.const 2) Primrec.id))).to_comp.of_eq fun _ ↦ rfl

private lemma computable_majorityModTestNat : Computable majorityModTestNat := by
  have hM : Primrec fun q : ℕ ↦ 64 * 8 ^ q.unpair.1 := Primrec.nat_mul.comp (Primrec.const 64)
    (Primrec.nat_pow.comp (Primrec.const 8) (Primrec.fst.comp Primrec.unpair))
  have hH : Primrec fun q : ℕ ↦ 32 * 8 ^ q.unpair.1 := Primrec.nat_mul.comp (Primrec.const 32)
    (Primrec.nat_pow.comp (Primrec.const 8) (Primrec.fst.comp Primrec.unpair))
  have hdec : Primrec fun q : ℕ ↦
      decide (32 * 8 ^ q.unpair.1 ≤ q.unpair.2 % (64 * 8 ^ q.unpair.1)) :=
    (Primrec.nat_le.comp hH (Primrec.nat_mod.comp (Primrec.snd.comp Primrec.unpair) hM)).decide
  exact (primrec_bool_toNat.comp hdec).to_comp.of_eq fun _ ↦ rfl

private noncomputable def partrecCodeOfNat {f : ℕ → ℕ} (hf : Computable f) : Code :=
  (Nat.Partrec.Code.exists_code.mp (Partrec.nat_iff.mp hf.partrec)).choose.toSingleOracleCode

private lemma eval_partrecCodeOfNat {f : ℕ → ℕ} (hf : Computable f) (O : ℕ →. ℕ) (n : ℕ) :
    Code.eval O (partrecCodeOfNat hf) n = Part.some (f n) := by
  have h := (Nat.Partrec.Code.exists_code.mp (Partrec.nat_iff.mp hf.partrec)).choose_spec
  rw [partrecCodeOfNat, Code.eval_toSingleOracleCode, h]; rfl

private noncomputable def oracleSumStepCode : Code :=
  Code.comp (partrecCodeOfNat computable_addPairNat)
    (Code.pair (Code.comp Code.right Code.right)
      (Code.comp Code.oracle (Code.comp Code.left Code.right)))

private noncomputable def universalBiasCode : Code :=
  Code.comp (partrecCodeOfNat computable_majorityModTestNat)
    (Code.pair (partrecCodeOfNat Computable.id)
      (Code.comp (Code.prec Code.zero oracleSumStepCode)
        (Code.pair Code.zero (partrecCodeOfNat computable_sampleBoundNat))))

private lemma eval_pair_some {O : ℕ →. ℕ} {cf cg : Code} {n a b : ℕ}
    (ha : Code.eval O cf n = Part.some a) (hb : Code.eval O cg n = Part.some b) :
    Code.eval O (Code.pair cf cg) n = Part.some (Nat.pair a b) := by simp [ha, hb, Seq.seq]

private lemma partBind {a : ℕ} {f : ℕ →. ℕ} : (Part.some a >>= f) = f a := Part.bind_some a f

private lemma eval_prec_oracleSumStepCode (O : ℕ → ℕ) (k : ℕ) :
    Code.eval (O : ℕ →. ℕ) (Code.prec Code.zero oracleSumStepCode) (Nat.pair 0 k) =
      Part.some (∑ i ∈ Finset.range k, O i) := by
  induction k with
  | zero => simp
  | succ k ih =>
    let x := Nat.pair 0 (Nat.pair k (∑ i ∈ Finset.range k, O i))
    have hl : Code.eval (O : ℕ →. ℕ) (Code.comp Code.right Code.right) x =
        Part.some (∑ i ∈ Finset.range k, O i) := by
      simp [x, Code.eval_comp, partBind]
    have ho : Code.eval (O : ℕ →. ℕ) (Code.comp Code.oracle (Code.comp Code.left Code.right)) x =
        Part.some (O k) := by
      simp only [x, Code.eval_comp, Code.eval_right, Nat.unpair_pair, partBind,
        Code.eval_left, Code.eval_oracle]; rfl
    have hstep : Code.eval (O : ℕ →. ℕ) oracleSumStepCode x =
        Part.some (∑ i ∈ Finset.range (k + 1), O i) := by
      rw [oracleSumStepCode, Code.eval_comp, eval_pair_some hl ho, partBind,
        eval_partrecCodeOfNat, addPairNat, Nat.unpair_pair, Finset.sum_range_succ]
    rw [Code.eval_prec_succ, ih]; change Part.bind (Part.some _) _ = _; rw [Part.bind_some, hstep]

private lemma eval_universalBiasCode (O : ℕ → ℕ) (n : ℕ) :
    Code.eval (O : ℕ →. ℕ) universalBiasCode n =
      Part.some (decide (32 * 8 ^ n ≤
        (∑ i ∈ Finset.range (64 * 8 ^ (2 * n)), O i) % (64 * 8 ^ n))).toNat := by
  have hsum : Code.eval (O : ℕ →. ℕ)
      (Code.comp (Code.prec Code.zero oracleSumStepCode)
        (Code.pair Code.zero (partrecCodeOfNat computable_sampleBoundNat))) n =
      Part.some (∑ i ∈ Finset.range (sampleBoundNat n), O i) := by
    rw [Code.eval_comp, eval_pair_some (Code.eval_zero n) (eval_partrecCodeOfNat _ _ n),
      partBind, eval_prec_oracleSumStepCode]
  rw [universalBiasCode, Code.eval_comp, eval_pair_some (eval_partrecCodeOfNat _ _ n) hsum,
    partBind, eval_partrecCodeOfNat, majorityModTestNat, Nat.unpair_pair,
    sampleBoundNat]; rfl

private def digit8 (b : Bool) : ℝ := if b then 5 else 1

private lemma digit8_nonneg (b : Bool) : 0 ≤ digit8 b := by cases b <;> norm_num [digit8]

private lemma one_le_digit8 (b : Bool) : 1 ≤ digit8 b := by cases b <;> norm_num [digit8]

private lemma digit8_le_five (b : Bool) : digit8 b ≤ 5 := by cases b <;> norm_num [digit8]

private noncomputable def biasTail8 (φ : ℕ → Bool) : ℝ :=
  ∑' k : ℕ, digit8 (φ k) / (8 : ℝ) ^ (k + 1)

private lemma hasSum_div_eight_pow_add (c : ℝ) (m : ℕ) :
    HasSum (fun k : ℕ ↦ c / (8 : ℝ) ^ (k + (m + 1))) (c / (7 * (8 : ℝ) ^ m)) := by
  have hgeo := (hasSum_geometric_of_lt_one (r := (1 / 8 : ℝ)) (by positivity)
    (by norm_num)).mul_left (c / (8 : ℝ) ^ (m + 1))
  have heq : (fun k : ℕ ↦ (c / (8 : ℝ) ^ (m + 1)) * (1 / 8 : ℝ) ^ k) =
      fun k : ℕ ↦ c / (8 : ℝ) ^ (k + (m + 1)) := by
    funext k; rw [div_pow, one_pow, pow_add]; ring
  have hsum : (c / (8 : ℝ) ^ (m + 1)) * (1 - (1 / 8 : ℝ))⁻¹ = c / (7 * (8 : ℝ) ^ m) := by
    rw [pow_succ]; field_simp; norm_num
  rwa [heq, hsum] at hgeo

private lemma summable_biasTail8 (φ : ℕ → Bool) :
    Summable fun k : ℕ ↦ digit8 (φ k) / (8 : ℝ) ^ (k + 1) :=
  Summable.of_nonneg_of_le
    (fun k ↦ div_nonneg (digit8_nonneg (φ k)) (by positivity))
    (fun k ↦ div_le_div_of_nonneg_right (digit8_le_five (φ k)) (by positivity))
    (hasSum_div_eight_pow_add 5 0).summable

private lemma biasTail8_bounds (φ : ℕ → Bool) : 1 / 7 ≤ biasTail8 φ ∧ biasTail8 φ ≤ 5 / 7 := by
  have hsum := summable_biasTail8 φ
  have h1 := hasSum_div_eight_pow_add 1 0
  have h5 := hasSum_div_eight_pow_add 5 0
  have h1e : (1 : ℝ) / 7 = ∑' k : ℕ, (1 : ℝ) / (8 : ℝ) ^ (k + 1) := by simpa using h1.tsum_eq.symm
  have h5e : ∑' k : ℕ, (5 : ℝ) / (8 : ℝ) ^ (k + 1) = 5 / 7 := by simpa using h5.tsum_eq
  exact ⟨h1e.trans_le (h1.summable.tsum_le_tsum
      (fun k ↦ div_le_div_of_nonneg_right (one_le_digit8 (φ k)) (by positivity)) hsum),
    (hsum.tsum_le_tsum
      (fun k ↦ div_le_div_of_nonneg_right (digit8_le_five (φ k)) (by positivity))
      h5.summable).trans_eq h5e⟩

private lemma eight_pow_mul_biasTail8_decomp (φ : ℕ → Bool) (n : ℕ) :
    ∃ I : ℕ, ∃ R : ℝ, 1 / 56 ≤ R ∧ R ≤ 5 / 56 ∧
      (8 : ℝ) ^ n * biasTail8 φ = (I : ℝ) + digit8 (φ n) / 8 + R := by
  have hsum := summable_biasTail8 φ
  let I : ℕ := ∑ k ∈ Finset.range n, (if φ k then 5 else 1) * 8 ^ (n - 1 - k)
  let R : ℝ := ∑' j : ℕ, digit8 (φ (j + (n + 1))) / (8 : ℝ) ^ (j + 2)
  have h1 := hasSum_div_eight_pow_add 1 1
  have h5 := hasSum_div_eight_pow_add 5 1
  have h1e : (1 : ℝ) / 56 = ∑' j : ℕ, (1 : ℝ) / (8 : ℝ) ^ (j + 2) := by
    rw [show (1 : ℝ) / (7 * (8 : ℝ) ^ 1) = 1 / 56 by norm_num] at h1; exact h1.tsum_eq.symm
  have h5e : ∑' j : ℕ, (5 : ℝ) / (8 : ℝ) ^ (j + 2) = 5 / 56 := by
    rw [show (5 : ℝ) / (7 * (8 : ℝ) ^ 1) = 5 / 56 by norm_num] at h5; exact h5.tsum_eq
  have hR_sum : Summable fun j : ℕ ↦ digit8 (φ (j + (n + 1))) / (8 : ℝ) ^ (j + 2) :=
    Summable.of_nonneg_of_le
      (fun j ↦ div_nonneg (digit8_nonneg _) (by positivity))
      (fun j ↦ div_le_div_of_nonneg_right (digit8_le_five _) (by positivity))
      h5.summable
  refine ⟨I, R, h1e.trans_le (h1.summable.tsum_le_tsum (fun j ↦
      div_le_div_of_nonneg_right (one_le_digit8 _) (by positivity)) hR_sum),
    (hR_sum.tsum_le_tsum (fun j ↦
      div_le_div_of_nonneg_right (digit8_le_five _) (by positivity))
      h5.summable).trans_eq h5e, ?_⟩
  have hI_eq : (8 : ℝ) ^ n * (∑ k ∈ Finset.range n, digit8 (φ k) / (8 : ℝ) ^ (k + 1)) =
      (I : ℝ) := by
    rw [Finset.mul_sum]; push_cast [I]
    refine Finset.sum_congr rfl fun k hk ↦ ?_
    rw [Finset.mem_range] at hk
    rw [show (8 : ℝ) ^ n = (8 : ℝ) ^ (n - 1 - k) * (8 : ℝ) ^ (k + 1) by
      rw [← pow_add]; congr 1; omega]
    cases φ k <;> simp [digit8]; field_simp
  have htail_eq :
      (8 : ℝ) ^ n * (∑' j : ℕ, digit8 (φ (j + (n + 1))) / (8 : ℝ) ^ (j + (n + 1) + 1)) = R := by
    rw [← tsum_mul_left]; refine tsum_congr fun j ↦ ?_
    rw [show (8 : ℝ) ^ (j + (n + 1) + 1) = (8 : ℝ) ^ n * (8 : ℝ) ^ (j + 2) by
      rw [← pow_add]; congr 1; omega]
    field_simp
  have hmid : (8 : ℝ) ^ n * (digit8 (φ n) / (8 : ℝ) ^ (n + 1)) = digit8 (φ n) / 8 := by
    rw [pow_succ', div_mul_eq_div_div, mul_div_cancel₀ _ (by positivity)]
  rw [biasTail8, ← hsum.sum_add_tsum_nat_add (n + 1), Finset.sum_range_succ, mul_add, mul_add,
    hI_eq, hmid, htail_eq]

private lemma mod_decide_of_abs_sub_lt {n S I : ℕ} {b : Bool} {R : ℝ}
    (hR1 : 1 / 56 ≤ R) (hR2 : R ≤ 5 / 56)
    (hclose : |(S : ℝ) - ((64 * 8 ^ n : ℕ) : ℝ) * ((I : ℝ) + digit8 b / 8 + R)| <
      ((64 * 8 ^ n : ℕ) : ℝ) / 8) :
    decide (32 * 8 ^ n ≤ S % (64 * 8 ^ n)) = b := by
  set M : ℕ := 64 * 8 ^ n
  set H : ℕ := 32 * 8 ^ n
  have hMpos : (0 : ℝ) < (M : ℝ) := by positivity
  have hM2 : (M : ℝ) = 2 * (H : ℝ) := by exact_mod_cast (show M = 2 * H by simp [M, H]; ring)
  obtain ⟨hlo, hhi⟩ := abs_lt.mp hclose
  cases b
  · rw [show digit8 false = 1 by rfl] at hlo hhi
    have hMI : M * I < S := by exact_mod_cast (by nlinarith : (M * I : ℝ) < S)
    have hSH : S < M * I + H := by exact_mod_cast (by nlinarith : (S : ℝ) < M * I + H)
    rw [show S = M * I + (S - M * I) by omega, Nat.mul_add_mod, Nat.mod_eq_of_lt (by omega)]
    simp [not_le.mpr (by omega : S - M * I < H)]
  · rw [show digit8 true = 5 by rfl] at hlo hhi
    have hMIH : M * I + H < S := by exact_mod_cast (by nlinarith : (M * I : ℝ) + H < S)
    have hSM : S < M * I + M := by exact_mod_cast (by nlinarith : (S : ℝ) < M * I + M)
    rw [show S = M * I + (S - M * I) by omega, Nat.mul_add_mod, Nat.mod_eq_of_lt (by omega)]
    simp [(by omega : H ≤ S - M * I)]

private lemma measurable_boolToNat_apply (i : ℕ) :
    Measurable fun ω : ℕ → Bool ↦ ((ω i).toNat : ℝ) :=
  (Measurable.of_discrete (f := fun b : Bool ↦ (b.toNat : ℝ))).comp (measurable_pi_apply i)

private lemma memLp_boolToNat_apply (p : ℝ≥0) (i : ℕ) :
    MemLp (fun ω : ℕ → Bool ↦ ((ω i).toNat : ℝ)) 2 (cantorBernoulliMeasure p) :=
  MemLp.of_bound (measurable_boolToNat_apply i).aestronglyMeasurable 1
    (ae_of_all _ fun ω ↦ by cases ω i <;> simp)

private lemma memLp_and_integral_sum_boolToNat {p : ℝ≥0} (hp : p ≤ 1) (N : ℕ) :
    let μ := cantorBernoulliMeasure p
    let X : ℕ → (ℕ → Bool) → ℝ := fun i ω ↦ ((ω i).toNat : ℝ)
    MemLp (fun ω ↦ ∑ i ∈ Finset.range N, X i ω) 2 μ ∧
      (∫ ω, ∑ i ∈ Finset.range N, X i ω ∂μ) = (N : ℝ) * (1 - (p : ℝ)) := by
  intro μ X
  have hintX : ∀ i : ℕ, Integrable (X i) μ := fun i ↦
    Integrable.of_bound (measurable_boolToNat_apply i).aestronglyMeasurable 1
      (ae_of_all _ fun ω ↦ by cases h : ω i <;> simp [X, h])
  have hmeanX : ∀ i : ℕ, (∫ ω, X i ω ∂μ) = 1 - (p : ℝ) := fun i ↦ by
    have hmap : Measure.map (fun ω : ℕ → Bool ↦ ω i) μ = (cantorBernoulliPMF p).toMeasure :=
      Measure.infinitePi_map_eval _ i
    let f₀ : Bool → ℝ := fun b ↦ (b.toNat : ℝ)
    have h0 : ∫ ω, X i ω ∂μ = ∫ b : Bool, f₀ b ∂(cantorBernoulliPMF p).toMeasure := by
      rw [← hmap, MeasureTheory.integral_map (measurable_pi_apply i).aemeasurable
        (Measurable.of_discrete (f := f₀)).aestronglyMeasurable]
    rw [h0, MeasureTheory.integral_fintype Integrable.of_finite, Fintype.sum_bool]
    have htrue : ((cantorBernoulliPMF p).toMeasure).real {true} = 1 - (p : ℝ) := by
      rw [MeasureTheory.measureReal_def,
        PMF.toMeasure_apply_singleton _ _ (measurableSet_singleton _),
        cantorBernoulliPMF_apply_true hp, ENNReal.coe_toReal, NNReal.coe_sub hp, NNReal.coe_one]
    simp [f₀, htrue]
  induction N with
  | zero => exact ⟨MemLp.zero, by simp⟩
  | succ N ih =>
    rcases ih with ⟨ih_lp, ih_int⟩
    rw [show (fun ω ↦ ∑ i ∈ Finset.range (N + 1), X i ω) =
        (fun ω ↦ (∑ i ∈ Finset.range N, X i ω) + X N ω) by ext ω; rw [Finset.sum_range_succ]]
    refine ⟨ih_lp.add (memLp_boolToNat_apply p N), ?_⟩
    rw [MeasureTheory.integral_add (ih_lp.integrable (by norm_num)) (hintX N), ih_int, hmeanX N]
    push_cast; ring

/-- Variance bound `Var(∑_{i < N} (ω i).toNat) ≤ N / 4` under `cantorBernoulliMeasure p`. -/
private lemma variance_sum_boolToNat_le (p : ℝ≥0) (N : ℕ) :
    variance (fun ω : ℕ → Bool ↦ ∑ i ∈ Finset.range N, ((ω i).toNat : ℝ))
      (cantorBernoulliMeasure p) ≤ (N : ℝ) / 4 := by
  let μ := cantorBernoulliMeasure p
  let X : ℕ → (ℕ → Bool) → ℝ := fun i ω ↦ ((ω i).toNat : ℝ)
  have hindep : iIndepFun X μ :=
    iIndepFun_infinitePi (fun _ ↦ Measurable.of_discrete (f := fun b : Bool ↦ (b.toNat : ℝ)))
  have hvarS : variance (fun ω ↦ ∑ i ∈ Finset.range N, X i ω) μ =
      ∑ i ∈ Finset.range N, variance (X i) μ := by
    rw [show (fun ω ↦ ∑ i ∈ Finset.range N, X i ω) = ∑ i ∈ Finset.range N, X i by
      ext ω; simp [X]]
    exact IndepFun.variance_sum (fun i _ ↦ memLp_boolToNat_apply p i)
      fun _ _ _ _ hij ↦ hindep.indepFun hij
  rw [hvarS]
  refine (Finset.sum_le_sum (g := fun _ ↦ (1 / 4 : ℝ)) fun i _ ↦ ?_).trans_eq
    (by simp [div_eq_mul_inv])
  have hle := variance_le_sub_mul_sub (μ := μ) (a := 0) (b := 1) (X := X i)
    (ae_of_all _ fun ω ↦ by cases h : ω i <;> simp [X, h])
    (measurable_boolToNat_apply i).aemeasurable
  exact hle.trans (by nlinarith [sq_nonneg (2 * (∫ x, X i x ∂μ) - 1)])

/-- **Universal bias-encoding machine** (de Leeuw–Moore–Shannon–Shapiro 1956): there exists
a single fixed probabilistic machine `c` such that for every sequence `φ : ℕ → Bool`, there is a
Bernoulli coin bias `p ≤ 1` with `probMachineOutputProb p c n (φ n).toNat ≥ 2 / 3` for all
`n : ℕ`. -/
theorem exists_probMachine_encoding_boolSeq :
    ∃ c : Code, ∀ φ : ℕ → Bool, ∃ p : ℝ≥0, p ≤ 1 ∧
      ∀ n : ℕ, (2 / 3 : ℝ) ≤ probMachineOutputProb p c n (φ n).toNat := by
  -- Step 1: Fix `universalBiasCode` and encode `φ` into the Bernoulli bias `p = 1 - biasTail8 φ`.
  refine ⟨universalBiasCode, fun φ ↦ ?_⟩
  obtain ⟨hb_lo, hb_hi⟩ := biasTail8_bounds φ
  let p : ℝ≥0 := ⟨1 - biasTail8 φ, by linarith⟩
  have hp : p ≤ 1 := by exact_mod_cast (by linarith : (1 : ℝ) - biasTail8 φ ≤ 1)
  have h1subp : (1 : ℝ) - (p : ℝ) = biasTail8 φ := by
    change 1 - (1 - biasTail8 φ) = biasTail8 φ; ring
  refine ⟨p, hp, fun n ↦ ?_⟩
  -- Step 2: Apply Chebyshev's inequality to the sum `S` of the first `N = 64 * 8^(2n)` coin flips.
  let μ := cantorBernoulliMeasure p
  let M : ℕ := 64 * 8 ^ n
  let N : ℕ := 64 * 8 ^ (2 * n)
  let S : (ℕ → Bool) → ℝ := fun ω ↦ ∑ i ∈ Finset.range N, ((ω i).toNat : ℝ)
  obtain ⟨hmemLpS, hintS⟩ := memLp_and_integral_sum_boolToNat hp N
  have hvarS_le : variance S μ ≤ (N : ℝ) / 4 := variance_sum_boolToNat_le p N
  have hcheb := meas_ge_le_variance_div_sq hmemLpS (by positivity : (0 : ℝ) < (M : ℝ) / 8)
  rw [hintS] at hcheb
  have hratio : ((N : ℝ) / 4) / ((M : ℝ) / 8) ^ 2 = (1 / 4 : ℝ) := by
    dsimp only [N, M]; push_cast
    rw [show (8 : ℝ) ^ (2 * n) = ((8 : ℝ) ^ n) ^ 2 by rw [mul_comm 2 n, pow_mul]]
    have h8 : (8 : ℝ) ^ n ≠ 0 := by positivity
    field_simp [h8]; norm_num
  let bad : Set (ℕ → Bool) := {ω | (M : ℝ) / 8 ≤ |S ω - (N : ℝ) * (1 - (p : ℝ))|}
  have hbad_meas : MeasurableSet bad := measurableSet_Ici.preimage
    (continuous_abs.measurable.comp
      ((Finset.measurable_sum _ fun i _ ↦ measurable_boolToNat_apply i).sub measurable_const))
  have hbad_real : μ.real bad ≤ 1 / 4 := by
    rw [MeasureTheory.measureReal_def]
    exact (ENNReal.toReal_mono ENNReal.ofReal_ne_top (hcheb.trans <| ENNReal.ofReal_le_ofReal <|
      (div_le_div_of_nonneg_right hvarS_le (by positivity)).trans_eq hratio)).trans_eq
      (ENNReal.toReal_ofReal (by norm_num))
  have hgood_real : 3 / 4 ≤ μ.real badᶜ := by
    rw [MeasureTheory.measureReal_compl hbad_meas, measureReal_def, measure_univ]
    norm_num; linarith
  -- Step 3: On `badᶜ`, the base-8 digit `φ n` is recovered verbatim by `universalBiasCode`.
  obtain ⟨I, R, hR1, hR2, hdecomp⟩ := eight_pow_mul_biasTail8_decomp φ n
  have hmean_eq : (N : ℝ) * (1 - (p : ℝ)) = (M : ℝ) * ((I : ℝ) + digit8 (φ n) / 8 + R) := by
    rw [h1subp, show (N : ℝ) = (M : ℝ) * (8 : ℝ) ^ n by
      dsimp only [N, M]; push_cast; rw [show 2 * n = n + n by omega, pow_add]; ring,
      mul_assoc, hdecomp]
  have hsub : badᶜ ⊆ probMachineEvent universalBiasCode n (φ n).toNat := by
    intro ω hω
    have hlt : |((∑ i ∈ Finset.range N, (ω i).toNat : ℕ) : ℝ) -
        (M : ℝ) * ((I : ℝ) + digit8 (φ n) / 8 + R)| < (M : ℝ) / 8 := by
      rw [← show S ω = ((∑ i ∈ Finset.range N, (ω i).toNat : ℕ) : ℝ) by
        dsimp only [S]; push_cast; rfl, ← hmean_eq]
      simpa [bad] using hω
    have hdec := mod_decide_of_abs_sub_lt hR1 hR2 hlt
    rw [mem_probMachineEvent_iff, eval_universalBiasCode, Part.mem_some_iff]
    change (φ n).toNat = (decide (32 * 8 ^ n ≤
        (∑ i ∈ Finset.range N, boolTapeOracle ω i) % (64 * 8 ^ n))).toNat
    simp only [boolTapeOracle_apply, hdec]
  exact le_trans (by norm_num) (hgood_real.trans (MeasureTheory.measureReal_mono hsub))

/-- **Non-computable bias separation**: there exist a probabilistic machine `c`, a non-computable
Bernoulli coin bias `p ≤ 1`, and a non-computable Boolean predicate `f : ℕ → Bool` such that
`probMachineOutputProb p c n (f n).toNat ≥ 2 / 3` for every `n : ℕ`. -/
theorem exists_incomputable_of_probMachine_noncomputable_bias :
    ∃ (c : Code) (p : ℝ≥0) (f : ℕ → Bool),
      p ≤ 1 ∧ ¬ cauchyRepReal.IsComputablePoint (p : ℝ) ∧ ¬ Computable f ∧
        ∀ n : ℕ, (2 / 3 : ℝ) ≤ probMachineOutputProb p c n (f n).toNat := by
  classical
  obtain ⟨c, hc⟩ := exists_probMachine_encoding_boolSeq
  obtain ⟨A, -, hAnot, -⟩ := exists_computable_injective_not_computablePred_range
  let f : ℕ → Bool := fun n ↦ decide (n ∈ A)
  have hf_not : ¬ Computable f := fun hf ↦
    hAnot (ComputablePred.computable_iff.mpr ⟨f, hf, funext fun n ↦ by simp [f]⟩)
  obtain ⟨p, hp, hprob⟩ := hc f
  have hp_not : ¬ cauchyRepReal.IsComputablePoint (p : ℝ) := by
    intro hp_comp
    have htoNat : Computable fun n ↦ (f n).toNat :=
      computable_of_probMachine_gt_half hp hp_comp c fun n ↦ by linarith [hprob n]
    refine hf_not ((Primrec.eq.decide.to_comp.comp htoNat (Computable.const 1)).of_eq fun n ↦ ?_)
    cases f n <;> simp
  exact ⟨c, p, f, hp, hp_not, hf_not, hprob⟩

end NonComputableBiasConverse

end Computability
