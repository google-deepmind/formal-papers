/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The PaperLib contributors
-/
module

public import PaperLib.Computability.AlgorithmicRandomness.UniversalTest
public import PaperLib.Computability.ComputableAnalysis.EffectiveEncoding
public import PaperLib.Computability.TuringDegree.SingleOracle.Enumeration
public import Mathlib.Data.Set.Card
public import Mathlib.ModelTheory.LanguageMap

import Mathlib.Analysis.SpecificLimits.Normed

/-!
# Guessability, Computable Trees Avoiding Martin-Löf Tests, and Structure Oracles

This module develops polynomial-width c.e. prefix guessability, a computable infinite binary tree
avoiding the first level of the universal Martin-Löf test, and oracle collapse for first-order
structure oracles, proved unconditionally under standard Lean axioms (`propext`,
`Classical.choice`, `Quot.sound`):

- **Oracle-relative and unrelativized guessability**: `Computability.IsGuessableIn` and
  `Computability.IsGuessable`, oracle inclusion monotonicity, guessability of oracle-computable
  sequences and the constant `false` sequence, and `Computability.IsMartinLofRandom.not_isGuessable`
  via Solovay's c.e. cylinder-series finiteness theorem.
- **Computable random-complement tree**: reusing `Computability.IsBinaryTree`,
  `Computability.infinitePaths`, and König's lemma
  (`Computability.IsBinaryTree.nonempty_infinitePaths`), the primitive-recursive stage list
  `Computability.universalMLStageWords` and computable tree `Computability.randomComplementTree`
  capturing the complement of `Computability.universalMLTest 1`, whose infinite paths are
  Martin-Löf random and non-guessable.
- **Structure oracles and oracle collapse**: general oracle collapse for partial-recursive oracle
  sets (`Nat.RecursiveIn.partrec_of_forall_partrec`, `ComputableIn.computable_of_forall_partrec`,
  `ComputablePredIn.computablePred_of_forall_partrec`, `REPredIn.rePred_of_forall_partrec`,
  `Computability.IsGuessableIn.isGuessable_of_forall_partrec`), the universe-polymorphic
  first-order structure oracle set `Computability.structureOracleSet`, language-homomorphism
  reduct inclusion, oracle collapse for computable structures, and separation witnesses.

## Main definitions

- `Computability.IsGuessableIn`, `Computability.IsGuessable`: oracle-relative and unrelativized
  polynomial-width c.e. prefix guessability on `ℕ → Bool`.
- `Computability.universalMLStageWords`: primitive-recursive stage-`s` finite word list for
  `Computability.universalMLTest 1`.
- `Computability.randomComplementTree`: computable binary tree of words avoiding
  `Computability.universalMLStageWords s` for `s ≤ τ.length`.
- `Computability.structureFunOracle`, `Computability.structureRelOracle`,
  `Computability.structureOracleSet`: partial oracle encodings of the functions and relations of a
  first-order `L`-structure on a `Primcodable` carrier.

## Main results

- `Computability.isGuessable_iff`, `Computability.IsGuessableIn.mono`,
  `Computability.IsGuessable.isGuessableIn`, `Computability.IsGuessableIn.of_computableIn`,
  `Computability.IsGuessable.of_computable`, `Computability.isGuessable_const_false`,
  `Computability.IsMartinLofRandom.not_isGuessable`,
  `Computability.IsGuessable.not_isMartinLofRandom`: structural properties of guessability and
  non-guessability of Martin-Löf random sequences.
- `Computability.primrec_universalMLStageWords`, `Computability.biUnion_universalMLStageWords_eq`,
  `Computability.primrecPred_mem_randomComplementTree`,
  `Computability.computablePred_mem_randomComplementTree`,
  `Computability.nil_mem_randomComplementTree`, `Computability.isBinaryTree_randomComplementTree`,
  `Computability.mem_infinitePaths_randomComplementTree_iff`,
  `Computability.isMartinLofRandom_of_mem_infinitePaths_randomComplementTree`,
  `Computability.not_isGuessable_of_mem_infinitePaths_randomComplementTree`,
  `Computability.infinite_randomComplementTree`,
  `Computability.exists_mem_infinitePaths_randomComplementTree`,
  `Computability.exists_isMartinLofRandom_and_not_isGuessable`: effectivity, path
  characterization, randomness, and non-emptiness of `Computability.randomComplementTree`.
- `Nat.RecursiveIn.partrec_of_forall_partrec`, `ComputableIn.computable_of_forall_partrec`,
  `ComputablePredIn.computablePred_of_forall_partrec`, `REPredIn.rePred_of_forall_partrec`,
  `Computability.IsGuessableIn.isGuessable_of_forall_partrec`,
  `Computability.structureOracleSet_reduct_subset`,
  `Computability.computableIn_funMap_structureOracleSet`,
  `Computability.computablePredIn_relMap_structureOracleSet`,
  `Computability.forall_partrec_structureOracleSet`,
  `Computability.isGuessable_of_isGuessableIn_structureOracleSet`,
  `Computability.isGuessableIn_structureOracleSet_iff`,
  `Computability.exists_computable_structure_isGuessableIn_iff`,
  `Computability.exists_structure_isGuessableIn_and_not_isGuessable`: oracle collapse for
  partial-recursive oracle sets and computable first-order structures, plus separation witnesses.

## References

- [P. Odifreddi, *Classical Recursion Theory: The Theory of Functions and Sets of Natural
  Numbers*][odifreddi1989] (1989), Elsevier Science Publishing Co., Inc., ISBN 9780444872951.
- [R. I. Soare, *Recursively enumerable sets and degrees*][soare1987] (1987), Springer-Verlag,
  Berlin, doi:10.1007/978-3-662-02460-7, ISBN 3-540-15299-7, MR882921.
- R. G. Downey and D. R. Hirschfeldt, *Algorithmic Randomness and Complexity*, Springer, 2010.
- A. Nies, *Computability and Randomness*, Oxford University Press, 2009.
* Patrick Lutz, James Walsh, *A theory satisfying a strong version of Tennenbaum's theorem*,
  arXiv:2309.11598 (2023) (source licensed under CC BY 4.0).

## Tags

algorithmic randomness, Martin-Löf randomness, Solovay test, guessability, binary tree,
König's lemma, first-order structure, oracle collapse
-/

public section

open PaperLib.Computability

section OracleCollapse

/-- If every oracle in `G` is partial recursive, then every partial function `Nat.RecursiveIn G`
is partial recursive. -/
theorem Nat.RecursiveIn.partrec_of_forall_partrec {G : Set (ℕ →. ℕ)} {f : ℕ →. ℕ}
    (hG : ∀ g ∈ G, Nat.Partrec g) (hf : Nat.RecursiveIn G f) : Nat.Partrec f :=
  hf.partrec_of_oracle hG

/-- If every oracle in `G` is partial recursive, then every `G`-computable total function between
`Primcodable` types is computable. -/
theorem ComputableIn.computable_of_forall_partrec {α β : Type*} [Primcodable α] [Primcodable β]
    {G : Set (ℕ →. ℕ)} {f : α → β} (hG : ∀ g ∈ G, Nat.Partrec g) (hf : ComputableIn G f) :
    Computable f :=
  hf.partrec_of_forall_partrec hG

/-- If every oracle in `G` is partial recursive, then every `G`-computable predicate on a
`Primcodable` type is computable. -/
theorem ComputablePredIn.computablePred_of_forall_partrec {α : Type*} [Primcodable α]
    {G : Set (ℕ →. ℕ)} {p : α → Prop} (hG : ∀ g ∈ G, Nat.Partrec g)
    (hp : ComputablePredIn G p) : ComputablePred p := by
  obtain ⟨f, hf, hfp⟩ := computablePredIn_iff.mp hp
  exact ComputablePred.computable_iff.mpr
    ⟨f, hf.computable_of_forall_partrec hG, funext fun a ↦ propext (hfp a)⟩

/-- If every oracle in `G` is partial recursive, then every `G`-c.e. predicate on a `Primcodable`
type is computably enumerable. -/
theorem REPredIn.rePred_of_forall_partrec {α : Type*} [Primcodable α] {G : Set (ℕ →. ℕ)}
    {p : α → Prop} (hG : ∀ g ∈ G, Nat.Partrec g) (hp : REPredIn G p) : REPred p := by
  rw [rePredIn_iff] at hp
  exact hp.partrec_of_forall_partrec hG

end OracleCollapse

namespace Computability

open scoped ENNReal NNReal

section Guessability

/-- An infinite binary sequence `X : ℕ → Bool` is guessable relative to an oracle set `G` if
there exist a `G`-c.e. relation `P : ℕ × List Bool → Prop` and a constant `C : ℕ` such that every
word guessed at level `n` has length `n`, at most `C * n ^ 2` words are guessed at each level
`n ≥ 1`, and every initial segment `prefixWord X n` is guessed at level `n`. -/
@[expose] def IsGuessableIn (G : Set (ℕ →. ℕ)) (X : ℕ → Bool) : Prop :=
  ∃ (P : ℕ × List Bool → Prop) (C : ℕ),
    REPredIn G P ∧
    (∀ n σ, P (n, σ) → σ.length = n) ∧
    (∀ n, 1 ≤ n → ({σ : List Bool | P (n, σ)}).encard ≤ C * n ^ 2) ∧
    (∀ n, P (n, prefixWord X n))

/-- Definitional characterization of `Computability.IsGuessableIn`. -/
lemma isGuessableIn_def (G : Set (ℕ →. ℕ)) (X : ℕ → Bool) :
    IsGuessableIn G X =
      (∃ (P : ℕ × List Bool → Prop) (C : ℕ),
        REPredIn G P ∧
        (∀ n σ, P (n, σ) → σ.length = n) ∧
        (∀ n, 1 ≤ n → ({σ : List Bool | P (n, σ)}).encard ≤ C * n ^ 2) ∧
        (∀ n, P (n, prefixWord X n))) := rfl

/-- Logical characterization of `Computability.IsGuessableIn`. -/
@[simp, grind =] lemma isGuessableIn_iff {G : Set (ℕ →. ℕ)} {X : ℕ → Bool} :
    IsGuessableIn G X ↔
      ∃ (P : ℕ × List Bool → Prop) (C : ℕ),
        REPredIn G P ∧
        (∀ n σ, P (n, σ) → σ.length = n) ∧
        (∀ n, 1 ≤ n → ({σ : List Bool | P (n, σ)}).encard ≤ C * n ^ 2) ∧
        (∀ n, P (n, prefixWord X n)) := Iff.rfl

/-- Unrelativized guessability of an infinite binary sequence `X : ℕ → Bool`. -/
@[expose] def IsGuessable (X : ℕ → Bool) : Prop := IsGuessableIn ∅ X

/-- Definitional characterization of `Computability.IsGuessable`. -/
lemma isGuessable_def (X : ℕ → Bool) : IsGuessable X = IsGuessableIn ∅ X := rfl

/-- Characterization of `Computability.IsGuessable` in terms of unrelativized `REPred`. -/
@[simp, grind =] theorem isGuessable_iff {X : ℕ → Bool} :
    IsGuessable X ↔
      ∃ (P : ℕ × List Bool → Prop) (C : ℕ),
        REPred P ∧
        (∀ n σ, P (n, σ) → σ.length = n) ∧
        (∀ n, 1 ≤ n → ({σ : List Bool | P (n, σ)}).encard ≤ C * n ^ 2) ∧
        (∀ n, P (n, prefixWord X n)) := by
  rw [isGuessable_def, isGuessableIn_iff]
  simp only [rePredIn_empty_iff]

/-- Oracle monotonicity of `Computability.IsGuessableIn`. -/
theorem IsGuessableIn.mono {G₁ G₂ : Set (ℕ →. ℕ)} {X : ℕ → Bool} (hsub : G₁ ⊆ G₂)
    (hX : IsGuessableIn G₁ X) : IsGuessableIn G₂ X := by
  obtain ⟨P, C, hP, hlen, hcard, hpref⟩ := hX
  exact ⟨P, C, hP.mono hsub, hlen, hcard, hpref⟩

/-- Every guessable sequence is guessable relative to any oracle set `G`. -/
theorem IsGuessable.isGuessableIn (G : Set (ℕ →. ℕ)) {X : ℕ → Bool} (hX : IsGuessable X) :
    IsGuessableIn G X :=
  IsGuessableIn.mono (Set.empty_subset G) hX

/-- Every `G`-computable binary sequence `X : ℕ → Bool` is `G`-guessable. -/
theorem IsGuessableIn.of_computableIn {G : Set (ℕ →. ℕ)} {X : ℕ → Bool}
    (hX : ComputableIn G X) : IsGuessableIn G X := by
  have hmap : ComputableIn G (fun n : ℕ ↦ (List.range n).map X) :=
    (ComputableIn₂.list_range_map (f := fun (_ : Unit) n ↦ X n)
      (hX.comp ComputableIn.snd)).comp ((ComputableIn.const ()).pair ComputableIn.id)
  have hprefComp : ComputableIn G (prefixWord X) := by
    refine hmap.of_eq fun n ↦ congrArg Part.some ?_
    refine List.ext_getElem (by simp) fun i hi₁ _ ↦ ?_
    simp
  have heqBool : ComputableIn G (fun p : ℕ × List Bool ↦ decide (p.2 = prefixWord X p.1)) :=
    (Primrec.eq.decide.to_comp.computableIn).comp
      (ComputableIn.snd.pair (hprefComp.comp ComputableIn.fst))
  let P : ℕ × List Bool → Prop := fun p ↦ p.2 = prefixWord X p.1
  have hP_comp : ComputablePredIn G P :=
    computablePredIn_iff.mpr ⟨_, heqBool, fun p ↦ decide_eq_true_iff.symm⟩
  refine ⟨P, 1, hP_comp.rePredIn, fun n σ hσ ↦ ?_, fun n hn ↦ ?_, fun n ↦ rfl⟩
  · simp only [P] at hσ
    rw [hσ, length_prefixWord]
  have hset : {σ : List Bool | P (n, σ)} = {prefixWord X n} := by
    ext σ; simp [P]
  rw [hset, Set.encard_singleton]
  exact Nat.cast_le.mpr (by nlinarith)

/-- Every computable binary sequence `X : ℕ → Bool` is guessable. -/
theorem IsGuessable.of_computable {X : ℕ → Bool} (hX : Computable X) : IsGuessable X :=
  IsGuessableIn.of_computableIn hX.computableIn

/-- The constant `false` sequence is guessable. -/
theorem isGuessable_const_false : IsGuessable (fun _ : ℕ ↦ false) :=
  IsGuessable.of_computable (Computable.const false)

/-- Non-vacuity witness: there exists a guessable binary sequence. -/
theorem exists_isGuessable : ∃ X : ℕ → Bool, IsGuessable X :=
  ⟨fun _ ↦ false, isGuessable_const_false⟩

/-- If every oracle in `G` is partial recursive, then `G`-guessability collapses to unrelativized
guessability. -/
theorem IsGuessableIn.isGuessable_of_forall_partrec {G : Set (ℕ →. ℕ)} {X : ℕ → Bool}
    (hG : ∀ g ∈ G, Nat.Partrec g) (hX : IsGuessableIn G X) : IsGuessable X := by
  obtain ⟨P, C, hP, hlen, hcard, hpref⟩ := isGuessableIn_iff.mp hX
  exact isGuessable_iff.mpr
    ⟨P, C, _root_.REPredIn.rePred_of_forall_partrec hG hP, hlen, hcard, hpref⟩

private lemma tsum_nat_sq_mul_two_inv_pow_ne_top :
    (∑' n : ℕ, (n : ℝ≥0∞) ^ 2 * (2 : ℝ≥0∞)⁻¹ ^ n) ≠ ⊤ := by
  let f : ℕ → ℝ≥0 := fun n ↦ (n : ℝ≥0) ^ 2 * (2 : ℝ≥0)⁻¹ ^ n
  have hf_sum : Summable fun n : ℕ ↦ (f n : ℝ) := by
    simpa [f] using summable_pow_mul_geometric_of_norm_lt_one 2 (r := (2 : ℝ)⁻¹) (by norm_num)
  have hne : (∑' n : ℕ, (f n : ℝ≥0∞)) ≠ ⊤ :=
    ENNReal.tsum_coe_ne_top_iff_summable_coe.mpr hf_sum
  have heq : (fun n : ℕ ↦ (f n : ℝ≥0∞)) = fun n : ℕ ↦ (n : ℝ≥0∞) ^ 2 * (2 : ℝ≥0∞)⁻¹ ^ n := by
    funext n
    simp [f, ENNReal.coe_mul, ENNReal.coe_pow, ENNReal.coe_ofNat, ENNReal.inv_pow]
  rwa [heq] at hne

private lemma tsum_guessable_level_le {P : ℕ × List Bool → Prop} {C : ℕ}
    (hlen : ∀ n σ, P (n, σ) → σ.length = n)
    (hcard : ∀ n, 1 ≤ n → ({σ : List Bool | P (n, σ)}).encard ≤ C * n ^ 2) (n : ℕ) :
    (∑' σ : {σ : List Bool | P (n, σ) ∧ 1 ≤ n}, (2 : ℝ≥0∞)⁻¹ ^ σ.val.length) ≤
      (C : ℝ≥0∞) * ((n : ℝ≥0∞) ^ 2 * (2 : ℝ≥0∞)⁻¹ ^ n) := by
  by_cases hn : 1 ≤ n
  · have hSfin : {σ : List Bool | P (n, σ)}.Finite :=
      Set.finite_of_encard_le_coe (hcard n hn)
    have hSubEq : {σ : List Bool | P (n, σ) ∧ 1 ≤ n} = {σ : List Bool | P (n, σ)} := by
      ext σ; simp [hn]
    let _ : Fintype {σ : List Bool | P (n, σ) ∧ 1 ≤ n} := by
      rw [hSubEq]; exact hSfin.fintype
    have hcard_le : Fintype.card {σ : List Bool | P (n, σ) ∧ 1 ≤ n} ≤ C * n ^ 2 := by
      rw [← Nat.cast_le (α := ℕ∞), Set.coe_fintypeCard, hSubEq]
      exact hcard n hn
    calc (∑' σ : {σ : List Bool | P (n, σ) ∧ 1 ≤ n}, (2 : ℝ≥0∞)⁻¹ ^ σ.val.length)
        = ∑ σ : {σ : List Bool | P (n, σ) ∧ 1 ≤ n}, (2 : ℝ≥0∞)⁻¹ ^ σ.val.length := tsum_fintype _
      _ = ∑ _σ : {σ : List Bool | P (n, σ) ∧ 1 ≤ n}, (2 : ℝ≥0∞)⁻¹ ^ n := by
          refine Finset.sum_congr rfl fun σ _ ↦ ?_
          rw [hlen n σ.val σ.property.1]
      _ = (Fintype.card {σ : List Bool | P (n, σ) ∧ 1 ≤ n} : ℝ≥0∞) * (2 : ℝ≥0∞)⁻¹ ^ n := by
          rw [Finset.sum_const, Finset.card_univ, nsmul_eq_mul]
      _ ≤ ((C * n ^ 2 : ℕ) : ℝ≥0∞) * (2 : ℝ≥0∞)⁻¹ ^ n :=
          mul_le_mul' (Nat.cast_le.mpr hcard_le) le_rfl
      _ = (C : ℝ≥0∞) * ((n : ℝ≥0∞) ^ 2 * (2 : ℝ≥0∞)⁻¹ ^ n) := by
          push_cast; ring
  · have hempty : IsEmpty {σ : List Bool | P (n, σ) ∧ 1 ≤ n} := ⟨fun ⟨_, h⟩ ↦ hn h.2⟩
    simp

private lemma tsum_guessable_ne_top {P : ℕ × List Bool → Prop} {C : ℕ}
    (hlen : ∀ n σ, P (n, σ) → σ.length = n)
    (hcard : ∀ n, 1 ≤ n → ({σ : List Bool | P (n, σ)}).encard ≤ C * n ^ 2) :
    (∑' p : {p : ℕ × List Bool | P p ∧ 1 ≤ p.1}, (2 : ℝ≥0∞)⁻¹ ^ p.val.2.length) ≠ ⊤ := by
  let e : {p : ℕ × List Bool | P p ∧ 1 ≤ p.1} ≃
      Σ n : ℕ, {σ : List Bool | P (n, σ) ∧ 1 ≤ n} :=
    { toFun := fun p ↦ ⟨p.val.1, ⟨p.val.2, p.property⟩⟩
      invFun := fun q ↦ ⟨(q.1, q.2.val), q.2.property⟩
      left_inv := fun _ ↦ rfl
      right_inv := fun _ ↦ rfl }
  have hsum_le :
      (∑' p : {p : ℕ × List Bool | P p ∧ 1 ≤ p.1}, (2 : ℝ≥0∞)⁻¹ ^ p.val.2.length) ≤
        (C : ℝ≥0∞) * ∑' n : ℕ, (n : ℝ≥0∞) ^ 2 * (2 : ℝ≥0∞)⁻¹ ^ n := by
    calc (∑' p : {p : ℕ × List Bool | P p ∧ 1 ≤ p.1}, (2 : ℝ≥0∞)⁻¹ ^ p.val.2.length)
        = ∑' q : (Σ n : ℕ, {σ : List Bool | P (n, σ) ∧ 1 ≤ n}),
            (2 : ℝ≥0∞)⁻¹ ^ q.2.val.length :=
          Equiv.tsum_eq e (fun q ↦ (2 : ℝ≥0∞)⁻¹ ^ q.2.val.length)
      _ = ∑' n : ℕ, ∑' σ : {σ : List Bool | P (n, σ) ∧ 1 ≤ n}, (2 : ℝ≥0∞)⁻¹ ^ σ.val.length :=
          tsum_sigma' _
      _ ≤ ∑' n : ℕ, (C : ℝ≥0∞) * ((n : ℝ≥0∞) ^ 2 * (2 : ℝ≥0∞)⁻¹ ^ n) :=
          tsum_le_tsum (tsum_guessable_level_le hlen hcard)
      _ = (C : ℝ≥0∞) * ∑' n : ℕ, (n : ℝ≥0∞) ^ 2 * (2 : ℝ≥0∞)⁻¹ ^ n :=
          ENNReal.tsum_mul_left
  exact ne_top_of_le_ne_top
    (ENNReal.mul_ne_top (ENNReal.natCast_ne_top (n := C)) tsum_nat_sq_mul_two_inv_pow_ne_top)
    hsum_le

/-- **Non-guessability of Martin-Löf random sequences**: no Martin-Löf random binary sequence is
guessable. -/
theorem IsMartinLofRandom.not_isGuessable {X : ℕ → Bool} (hX : IsMartinLofRandom X) :
    ¬ IsGuessable X := by
  intro hG
  obtain ⟨P, C, hP, hlen, hcard, hpref⟩ := isGuessable_iff.mp hG
  -- Step 1: Restrict to positive lengths `1 ≤ p.1` and obtain a c.e. finite-measure series.
  let R : ℕ × List Bool → Prop := fun p ↦ P p ∧ 1 ≤ p.1
  have hge1 : REPred (fun p : ℕ × List Bool ↦ 1 ≤ p.1) :=
    (Primrec.nat_le.comp (Primrec.const 1) Primrec.fst).computablePred.to_re
  have hR : REPred R :=
    rePredIn_empty_iff.mp ((rePredIn_empty_iff.mpr hP).and (rePredIn_empty_iff.mpr hge1))
  have hsum : (∑' p : {p : ℕ × List Bool | R p}, (2 : ℝ≥0∞)⁻¹ ^ p.val.2.length) ≠ ⊤ :=
    tsum_guessable_ne_top hlen hcard
  -- Step 2: Apply Solovay finiteness and inject `{n | 1 ≤ n}` via `n ↦ (n, prefixWord X n)`.
  have hfin : {p : ℕ × List Bool | R p ∧ X ∈ PiNat.wordCylinder p.2}.Finite :=
    solovay_finite_of_isMartinLofRandom hR hsum hX
  have hinj : Function.Injective (fun n : ℕ ↦ (n, prefixWord X n)) := fun _ _ h ↦
    (Prod.mk.inj h).1
  have hfin_ici : ({n : ℕ | 1 ≤ n}).Finite := by
    refine (hfin.preimage hinj.injOn).subset fun n hn ↦ ?_
    exact ⟨⟨hpref n, hn⟩, prefixWord_self_mem_wordCylinder X n⟩
  have hinf_ici : ({n : ℕ | 1 ≤ n}).Infinite :=
    Set.infinite_of_injective_forall_mem Nat.succ_injective fun _ ↦ Nat.succ_pos _
  exact hinf_ici hfin_ici

/-- Every guessable binary sequence fails to be Martin-Löf random. -/
theorem IsGuessable.not_isMartinLofRandom {X : ℕ → Bool} (hX : IsGuessable X) :
    ¬ IsMartinLofRandom X :=
  fun hrand ↦ hrand.not_isGuessable hX

end Guessability

section RandomComplementTree

private theorem mem_infinitePaths_iff_prefixWord {R : Set (List Bool)} {X : ℕ → Bool} :
    X ∈ infinitePaths R ↔ ∀ n : ℕ, prefixWord X n ∈ R := by
  simp only [mem_infinitePaths_iff, prefixWord_def]

/-- Stage-`s` finite list of cylinder words generated up to index `s` in `universalMLTest 1`. -/
@[expose] def universalMLStageWords (s : ℕ) : List (List Bool) :=
  (List.range (s + 1)).flatMap fun e ↦ trimmedStageList e (1 + e + 1) s

/-- Definitional characterization of `Computability.universalMLStageWords`. -/
lemma universalMLStageWords_def (s : ℕ) :
    universalMLStageWords s =
      (List.range (s + 1)).flatMap fun e ↦ trimmedStageList e (1 + e + 1) s := rfl

/-- `Computability.universalMLStageWords` is primitive recursive. -/
theorem primrec_universalMLStageWords : Primrec universalMLStageWords := by
  have harg : Primrec (fun p : ℕ × ℕ ↦ ((p.2, 1 + p.2 + 1), p.1)) :=
    (Primrec.snd.pair
      (Primrec.succ.comp (Primrec.nat_add.comp (Primrec.const 1) Primrec.snd))).pair Primrec.fst
  have htrim : Primrec₂ (fun (s e : ℕ) ↦ trimmedStageList e (1 + e + 1) s) :=
    primrec_trimmedStageList.comp harg
  exact Primrec.list_flatMap (Primrec.list_range.comp Primrec.succ) htrim

/-- The cylinder union over all stages of `Computability.universalMLStageWords` equals
`universalMLTest 1`. -/
theorem biUnion_universalMLStageWords_eq :
    (⋃ s : ℕ, ⋃ σ ∈ universalMLStageWords s, PiNat.wordCylinder σ) = universalMLTest 1 := by
  ext X
  simp only [universalMLStageWords_def, universalMLTest_def, trimmedOpenSet_def,
    Set.mem_iUnion, List.mem_flatMap, List.mem_range, exists_prop]
  constructor
  · rintro ⟨s, σ, ⟨e, _, hσ⟩, hXσ⟩
    exact ⟨e, s, σ, hσ, hXσ⟩
  · rintro ⟨e, s, σ, hσ, hXσ⟩
    refine ⟨max s e, σ, ⟨e, Nat.lt_succ_of_le (le_max_right s e), ?_⟩, hXσ⟩
    exact mem_trimmedStageList_of_le (le_max_left s e) hσ

/-- The computable binary tree of words avoiding every stage-`s` cylinder word of
`universalMLTest 1` up to stage `s ≤ τ.length`. -/
@[expose] def randomComplementTree : Set (List Bool) :=
  {τ : List Bool | ∀ s ≤ τ.length, ∀ σ ∈ universalMLStageWords s, ¬ (σ <+: τ)}

/-- Definitional characterization of `Computability.randomComplementTree`. -/
lemma randomComplementTree_def :
    randomComplementTree =
      {τ : List Bool | ∀ s ≤ τ.length, ∀ σ ∈ universalMLStageWords s, ¬ (σ <+: τ)} := rfl

/-- Membership characterization for `Computability.randomComplementTree`. -/
@[simp, grind =] lemma mem_randomComplementTree_iff {τ : List Bool} :
    τ ∈ randomComplementTree ↔
      ∀ s ≤ τ.length, ∀ σ ∈ universalMLStageWords s, ¬ (σ <+: τ) := Iff.rfl

/-- Membership in `Computability.randomComplementTree` is primitive recursive. -/
theorem primrecPred_mem_randomComplementTree : PrimrecPred (· ∈ randomComplementTree) := by
  have hinner : PrimrecRel (fun (s : ℕ) (τ : List Bool) ↦
      ∀ σ ∈ universalMLStageWords s, ¬ (σ <+: τ)) :=
    (PrimrecRel.forall_mem_list List.primrecRel_isPrefix.not).comp
      (primrec_universalMLStageWords.comp Primrec.fst) Primrec.snd
  have houter : PrimrecPred (fun τ : List Bool ↦
      ∀ s ∈ List.range (τ.length + 1), ∀ σ ∈ universalMLStageWords s, ¬ (σ <+: τ)) :=
    (PrimrecRel.forall_mem_list hinner).comp
      (Primrec.list_range.comp (Primrec.succ.comp Primrec.list_length)) Primrec.id
  refine houter.of_eq fun τ ↦ ?_
  simp only [mem_randomComplementTree_iff, List.mem_range, Nat.lt_succ_iff]

/-- Membership in `Computability.randomComplementTree` is computable. -/
theorem computablePred_mem_randomComplementTree : ComputablePred (· ∈ randomComplementTree) :=
  primrecPred_mem_randomComplementTree.computablePred

/-- The empty word `[]` belongs to `Computability.randomComplementTree`. -/
theorem nil_mem_randomComplementTree : [] ∈ randomComplementTree := by
  intro s hs σ hσ
  have hs0 : s = 0 := Nat.eq_zero_of_le_zero hs
  subst hs0
  simp [universalMLStageWords_def] at hσ

/-- `Computability.randomComplementTree` is a binary tree (`Computability.IsBinaryTree`). -/
theorem isBinaryTree_randomComplementTree : IsBinaryTree randomComplementTree := by
  rw [isBinaryTree_iff]
  intro ρ τ hpref hτ s hs σ hσ hσρ
  exact hτ s (hs.trans hpref.length_le) σ hσ (hσρ.trans hpref)

/-- Any infinite path through `Computability.randomComplementTree` avoids `universalMLTest 1`. -/
theorem notMem_universalMLTest_one_of_mem_infinitePaths {X : ℕ → Bool}
    (hX : X ∈ infinitePaths randomComplementTree) : X ∉ universalMLTest 1 := by
  intro hmem
  rw [← biUnion_universalMLStageWords_eq] at hmem
  simp only [Set.mem_iUnion, exists_prop] at hmem
  rcases hmem with ⟨s, σ, hσ, hXσ⟩
  let n := max s σ.length
  have hpref : σ <+: prefixWord X n :=
    (mem_wordCylinder_iff_isPrefix (le_max_right s σ.length)).mp hXσ
  have hmemTree : prefixWord X n ∈ randomComplementTree :=
    (mem_infinitePaths_iff_prefixWord.mp hX) n
  exact hmemTree s ((length_prefixWord X n).symm ▸ le_max_left s σ.length) σ hσ hpref

/-- An infinite binary sequence `X` is a path through `Computability.randomComplementTree` if and
only if `X ∉ universalMLTest 1`. -/
theorem mem_infinitePaths_randomComplementTree_iff {X : ℕ → Bool} :
    X ∈ infinitePaths randomComplementTree ↔ X ∉ universalMLTest 1 := by
  refine ⟨notMem_universalMLTest_one_of_mem_infinitePaths, fun hnot ↦ ?_⟩
  rw [mem_infinitePaths_iff_prefixWord]
  intro n s _ σ hσ hpref
  apply hnot
  rw [← biUnion_universalMLStageWords_eq]
  simp only [Set.mem_iUnion, exists_prop]
  exact ⟨s, σ, hσ, hpref.wordCylinder_subset (prefixWord_self_mem_wordCylinder X n)⟩

/-- Every infinite path through `Computability.randomComplementTree` is Martin-Löf random. -/
theorem isMartinLofRandom_of_mem_infinitePaths_randomComplementTree {X : ℕ → Bool}
    (hX : X ∈ infinitePaths randomComplementTree) : IsMartinLofRandom X := by
  refine isMartinLofRandom_iff.mpr fun V hV hmem ↦ ?_
  obtain ⟨k, hk⟩ := subset_universalMLTest_of_isMartinLofTest hV
  exact notMem_universalMLTest_one_of_mem_infinitePaths hX
    (hk 1 (Set.mem_iInter.mp hmem (1 + k)))

/-- No infinite path through `Computability.randomComplementTree` is guessable. -/
theorem not_isGuessable_of_mem_infinitePaths_randomComplementTree {X : ℕ → Bool}
    (hX : X ∈ infinitePaths randomComplementTree) : ¬ IsGuessable X :=
  (isMartinLofRandom_of_mem_infinitePaths_randomComplementTree hX).not_isGuessable

/-- `Computability.randomComplementTree` is infinite. -/
theorem infinite_randomComplementTree : randomComplementTree.Infinite := by
  have hex : ∃ X : ℕ → Bool, X ∉ universalMLTest 1 := by
    by_contra! hall
    have huniv : universalMLTest 1 = Set.univ := Set.eq_univ_iff_forall.mpr hall
    have hle := isMartinLofTest_universalMLTest.measure_le 1
    rw [huniv, fairCoinMeasure_univ, pow_one] at hle
    norm_num at hle
  obtain ⟨X, hX⟩ := hex
  have hpath : X ∈ infinitePaths randomComplementTree :=
    mem_infinitePaths_randomComplementTree_iff.mpr hX
  have hinj : Function.Injective (prefixWord X) := fun _ _ h ↦ by
    simpa only [length_prefixWord] using congr_arg List.length h
  refine (Set.infinite_range_of_injective hinj).mono ?_
  rintro _ ⟨n, rfl⟩
  exact (mem_infinitePaths_iff_prefixWord.mp hpath) n

/-- `Computability.randomComplementTree` admits an infinite path (via König's lemma). -/
theorem exists_mem_infinitePaths_randomComplementTree :
    (infinitePaths randomComplementTree).Nonempty :=
  isBinaryTree_randomComplementTree.nonempty_infinitePaths infinite_randomComplementTree

/-- Separation witness: there exists a Martin-Löf random binary sequence that is not guessable. -/
theorem exists_isMartinLofRandom_and_not_isGuessable :
    ∃ X : ℕ → Bool, IsMartinLofRandom X ∧ ¬ IsGuessable X := by
  obtain ⟨X, hX⟩ := exists_mem_infinitePaths_randomComplementTree
  exact ⟨X, isMartinLofRandom_of_mem_infinitePaths_randomComplementTree hX,
    not_isGuessable_of_mem_infinitePaths_randomComplementTree hX⟩

end RandomComplementTree

section StructureOracles

universe u₀ u v₀ v

/-- Partial oracle `ℕ →. ℕ` encoding the `n`-ary function symbol interpretation
`FirstOrder.Language.Structure.funMap f` on a `Primcodable` structure `M`. -/
@[expose] def structureFunOracle (L : FirstOrder.Language.{u, v}) (M : Type*) [Primcodable M]
    [L.Structure M] {n : ℕ} (f : L.Functions n) : ℕ →. ℕ :=
  fun k ↦ Part.bind (@Encodable.decode (Fin n → M) Primcodable.toEncodable k : Part (Fin n → M))
    fun x ↦ Part.some (Encodable.encode (FirstOrder.Language.Structure.funMap f x))

/-- Partial oracle `ℕ →. ℕ` encoding the characteristic function of the `n`-ary relation symbol
interpretation `FirstOrder.Language.Structure.RelMap R` on a `Primcodable` structure `M`. -/
@[expose] noncomputable def structureRelOracle (L : FirstOrder.Language.{u, v}) (M : Type*)
    [Primcodable M] [L.Structure M] {n : ℕ} (R : L.Relations n) : ℕ →. ℕ :=
  fun k ↦ Part.bind (@Encodable.decode (Fin n → M) Primcodable.toEncodable k : Part (Fin n → M))
    fun x ↦ Part.some (@Encodable.encode Bool Primcodable.toEncodable
      (@decide (FirstOrder.Language.Structure.RelMap R x) (Classical.propDecidable _)))

/-- The oracle set `Set (ℕ →. ℕ)` encoding every function and relation symbol interpretation of an
`L`-structure on a `Primcodable` carrier `M`. -/
@[expose] noncomputable def structureOracleSet (L : FirstOrder.Language.{u, v}) (M : Type*)
    [Primcodable M] [L.Structure M] : Set (ℕ →. ℕ) :=
  {g : ℕ →. ℕ |
    (∃ (n : ℕ) (f : L.Functions n), g = structureFunOracle L M f) ∨
    (∃ (n : ℕ) (R : L.Relations n), g = structureRelOracle L M R)}

/-- Definitional characterization of `Computability.structureOracleSet`. -/
lemma structureOracleSet_def (L : FirstOrder.Language.{u, v}) (M : Type*) [Primcodable M]
    [L.Structure M] :
    structureOracleSet L M =
      {g : ℕ →. ℕ |
        (∃ (n : ℕ) (f : L.Functions n), g = structureFunOracle L M f) ∨
        (∃ (n : ℕ) (R : L.Relations n), g = structureRelOracle L M R)} := rfl

/-- Membership characterization for `Computability.structureOracleSet`. -/
@[simp, grind =] lemma mem_structureOracleSet_iff (L : FirstOrder.Language.{u, v}) (M : Type*)
    [Primcodable M] [L.Structure M] {g : ℕ →. ℕ} :
    g ∈ structureOracleSet L M ↔
      (∃ (n : ℕ) (f : L.Functions n), g = structureFunOracle L M f) ∨
      (∃ (n : ℕ) (R : L.Relations n), g = structureRelOracle L M R) := Iff.rfl

/-- Every function oracle `structureFunOracle L M f` belongs to `structureOracleSet L M`. -/
lemma structureFunOracle_mem_structureOracleSet (L : FirstOrder.Language.{u, v}) (M : Type*)
    [Primcodable M] [L.Structure M] {n : ℕ} (f : L.Functions n) :
    structureFunOracle L M f ∈ structureOracleSet L M :=
  Or.inl ⟨n, f, rfl⟩

/-- Every relation oracle `structureRelOracle L M R` belongs to `structureOracleSet L M`. -/
lemma structureRelOracle_mem_structureOracleSet (L : FirstOrder.Language.{u, v}) (M : Type*)
    [Primcodable M] [L.Structure M] {n : ℕ} (R : L.Relations n) :
    structureRelOracle L M R ∈ structureOracleSet L M :=
  Or.inr ⟨n, R, rfl⟩

/-- Along any language homomorphism `ι : L₀ →ᴸ L`, the structure oracle set of the `L₀`-reduct of
an `L`-structure `M` is contained in `structureOracleSet L M`. -/
theorem structureOracleSet_reduct_subset {L₀ : FirstOrder.Language.{u₀, v₀}}
    {L : FirstOrder.Language.{u, v}} (ι : FirstOrder.Language.LHom L₀ L) (M : Type*)
    [Primcodable M] [L.Structure M] :
    @structureOracleSet L₀ M _ (ι.reduct M) ⊆ structureOracleSet L M := by
  rintro g (⟨n, f, rfl⟩ | ⟨n, R, rfl⟩)
  · exact Or.inl ⟨n, ι.onFunction f, rfl⟩
  · exact Or.inr ⟨n, ι.onRelation R, rfl⟩

/-- Every function symbol interpretation `Structure.funMap f` on `M` is computable relative to
`structureOracleSet L M`. -/
theorem computableIn_funMap_structureOracleSet (L : FirstOrder.Language.{u, v}) (M : Type*)
    [Primcodable M] [L.Structure M] {n : ℕ} (f : L.Functions n) :
    ComputableIn (structureOracleSet L M)
      (fun x : Fin n → M ↦ FirstOrder.Language.Structure.funMap f x) := by
  refine Nat.RecursiveIn.of_eq
    (Nat.RecursiveIn.oracle (structureFunOracle L M f)
      (structureFunOracle_mem_structureOracleSet L M f)) fun k ↦ ?_
  simp [structureFunOracle, Part.map_some]

/-- Every relation symbol interpretation `Structure.RelMap R` on `M` is a computable predicate
relative to `structureOracleSet L M`. -/
theorem computablePredIn_relMap_structureOracleSet (L : FirstOrder.Language.{u, v}) (M : Type*)
    [Primcodable M] [L.Structure M] {n : ℕ} (R : L.Relations n) :
    ComputablePredIn (structureOracleSet L M)
      (fun x : Fin n → M ↦ FirstOrder.Language.Structure.RelMap R x) := by
  let b : (Fin n → M) → Bool := fun x ↦
    @decide (FirstOrder.Language.Structure.RelMap R x) (Classical.propDecidable _)
  refine computablePredIn_iff.mpr ⟨b, Nat.RecursiveIn.of_eq
    (Nat.RecursiveIn.oracle (structureRelOracle L M R)
      (structureRelOracle_mem_structureOracleSet L M R)) fun k ↦ ?_,
    fun x ↦ (@decide_eq_true_iff _ (Classical.propDecidable _)).symm⟩
  simp [structureRelOracle, b, Part.map_some]

/-- If every function symbol and relation symbol of an `L`-structure `M` is computable on `M`, then
every oracle in `structureOracleSet L M` is partial recursive. -/
theorem forall_partrec_structureOracleSet {L : FirstOrder.Language.{u, v}} {M : Type*}
    [Primcodable M] [L.Structure M]
    (hf : ∀ {n : ℕ} (f : L.Functions n),
      Computable (fun x : Fin n → M ↦ FirstOrder.Language.Structure.funMap f x))
    (hR : ∀ {n : ℕ} (R : L.Relations n),
      ComputablePred (fun x : Fin n → M ↦ FirstOrder.Language.Structure.RelMap R x)) :
    ∀ g ∈ structureOracleSet L M, Nat.Partrec g := by
  rintro g (⟨n, f, rfl⟩ | ⟨n, R, rfl⟩)
  · refine Nat.Partrec.of_eq (hf f) fun k ↦ ?_
    simp [structureFunOracle, Part.map_some]
  · obtain ⟨inst, hcomp⟩ := hR R
    have hcomp' : Computable (fun x : Fin n → M ↦
        @decide (FirstOrder.Language.Structure.RelMap R x) (Classical.propDecidable _)) := by
      refine hcomp.of_eq fun x ↦ ?_
      by_cases h : FirstOrder.Language.Structure.RelMap R x <;> simp [h]
    refine Nat.Partrec.of_eq hcomp' fun k ↦ ?_
    simp [structureRelOracle, Part.map_some]

/-- **Structure Oracle Collapse**: if every operation and relation of an `L`-structure `M` is
computable on `M`, then every sequence guessable relative to `structureOracleSet L M` is
unrelativized guessable. -/
theorem isGuessable_of_isGuessableIn_structureOracleSet {L : FirstOrder.Language.{u, v}}
    {M : Type*} [Primcodable M] [L.Structure M]
    (hf : ∀ {n : ℕ} (f : L.Functions n),
      Computable (fun x : Fin n → M ↦ FirstOrder.Language.Structure.funMap f x))
    (hR : ∀ {n : ℕ} (R : L.Relations n),
      ComputablePred (fun x : Fin n → M ↦ FirstOrder.Language.Structure.RelMap R x))
    {X : ℕ → Bool} (hX : IsGuessableIn (structureOracleSet L M) X) : IsGuessable X :=
  hX.isGuessable_of_forall_partrec (forall_partrec_structureOracleSet hf hR)

/-- For a computable `L`-structure `M`, `IsGuessableIn (structureOracleSet L M) X` is equivalent
to `IsGuessable X`. -/
theorem isGuessableIn_structureOracleSet_iff {L : FirstOrder.Language.{u, v}} {M : Type*}
    [Primcodable M] [L.Structure M]
    (hf : ∀ {n : ℕ} (f : L.Functions n),
      Computable (fun x : Fin n → M ↦ FirstOrder.Language.Structure.funMap f x))
    (hR : ∀ {n : ℕ} (R : L.Relations n),
      ComputablePred (fun x : Fin n → M ↦ FirstOrder.Language.Structure.RelMap R x))
    {X : ℕ → Bool} :
    IsGuessableIn (structureOracleSet L M) X ↔ IsGuessable X :=
  ⟨isGuessable_of_isGuessableIn_structureOracleSet hf hR,
    IsGuessable.isGuessableIn (structureOracleSet L M)⟩

/-- Benchmark instantiation: there exists a first-order language `L` with nonempty function and
relation symbols and a computable `L`-structure on `ℕ` whose structure oracle collapses to
unrelativized guessability. -/
theorem exists_computable_structure_isGuessableIn_iff :
    ∃ (L : FirstOrder.Language.{0, 0}) (_ : L.Structure ℕ),
      Nonempty (Σ n, L.Functions n) ∧ Nonempty (Σ n, L.Relations n) ∧
      (∀ g ∈ structureOracleSet L ℕ, Nat.Partrec g) ∧
      ∀ X : ℕ → Bool, IsGuessableIn (structureOracleSet L ℕ) X ↔ IsGuessable X := by
  let L : FirstOrder.Language.{0, 0} :=
    ⟨fun n ↦ if n = 1 then PUnit else Empty, fun n ↦ if n = 2 then PUnit else Empty⟩
  let inst : L.Structure ℕ :=
    { funMap := fun {n} f x ↦
        match n, f with
        | 1, PUnit.unit => Nat.succ (x 0)
      RelMap := fun {n} R x ↦
        match n, R with
        | 2, PUnit.unit => x 0 < x 1 }
  have hf : ∀ {n : ℕ} (f : L.Functions n),
      Computable (fun x : Fin n → ℕ ↦ FirstOrder.Language.Structure.funMap f x) := by
    intro n f
    rcases n with _ | _ | n
    · exact f.elim
    · cases f
      exact Computable.succ.comp (Primrec.fin_app.to_comp.comp Computable.id (Computable.const 0))
    · exact f.elim
  have hR : ∀ {n : ℕ} (R : L.Relations n),
      ComputablePred (fun x : Fin n → ℕ ↦ FirstOrder.Language.Structure.RelMap R x) := by
    intro n R
    rcases n with _ | _ | _ | n
    · exact R.elim
    · exact R.elim
    · cases R
      exact (Primrec.nat_lt.comp (Primrec.fin_app.comp Primrec.id (Primrec.const 0))
        (Primrec.fin_app.comp Primrec.id (Primrec.const 1))).computablePred
    · exact R.elim
  refine ⟨L, inst, ⟨⟨1, PUnit.unit⟩⟩, ⟨⟨2, PUnit.unit⟩⟩,
    forall_partrec_structureOracleSet hf hR,
    fun X ↦ isGuessableIn_structureOracleSet_iff hf hR⟩

/-- Separation witness: there exist a first-order language `L`, an `L`-structure on `ℕ`, and a
Martin-Löf random binary sequence `X` that is guessable relative to `structureOracleSet L ℕ` yet
not unrelativized guessable. -/
theorem exists_structure_isGuessableIn_and_not_isGuessable :
    ∃ (L : FirstOrder.Language.{0, 0}) (_ : L.Structure ℕ) (X : ℕ → Bool),
      IsMartinLofRandom X ∧ IsGuessableIn (structureOracleSet L ℕ) X ∧ ¬ IsGuessable X := by
  obtain ⟨X, hrand, hnot⟩ := exists_isMartinLofRandom_and_not_isGuessable
  let L : FirstOrder.Language.{0, 0} :=
    ⟨fun _ ↦ Empty, fun n ↦ if n = 1 then PUnit else Empty⟩
  let _ : L.Structure ℕ :=
    { funMap := fun {n} f ↦ f.elim
      RelMap := fun {n} R x ↦
        match n, R with
        | 1, PUnit.unit => X (x 0) = true }
  have hrel : ComputablePredIn (structureOracleSet L ℕ) (fun k : ℕ ↦ X k = true) := by
    have hconst : ComputableIn (structureOracleSet L ℕ) (fun (k : ℕ) (_ : Fin 1) ↦ k) :=
      ((Primrec.fin_curry (f := fun (k : ℕ) (_ : Fin 1) ↦ k)).mpr Primrec.fst).computableIn
    exact ((computablePredIn_relMap_structureOracleSet L ℕ (n := 1) PUnit.unit).preimage
      hconst).of_eq fun _ ↦ Iff.rfl
  obtain ⟨b, hb, hbeq⟩ := computablePredIn_iff.mp hrel
  have hXcomp : ComputableIn (structureOracleSet L ℕ) X := by
    refine hb.of_eq fun k ↦ congrArg Part.some ?_
    have hk := hbeq k
    cases hXk : X k <;> cases hbk : b k <;> simp_all
  exact ⟨L, inferInstance, X, hrand, IsGuessableIn.of_computableIn hXcomp, hnot⟩

end StructureOracles

end Computability
