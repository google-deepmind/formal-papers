module

public import PaperLib.Meta.Megatheorem
public import PaperLib.Computability.AlgorithmicRandomness.KTrivial

import PaperLib.Computability.AlgorithmicRandomness.BaseForRandomness
import PaperLib.Computability.AlgorithmicRandomness.KjosHanssenCover
import PaperLib.Computability.AlgorithmicRandomness.NiesBounding

/-!
# C.e. K-Trivial Bounding and Universal Oracle Covering of K-Trivial Sequences

This module derives the canonical published theorems of Nies and Kjos-Hanssen characterizing
K-trivial binary sequences via c.e. K-trivial Turing upper bounds and c.e. open coverings of a
level of the relativized universal Martin-Löf test of fair-coin measure strictly below `1`,
preceded by unconditional computable base cases and hypothesis-sharpness witnesses proved under
standard Lean axioms:

1. **Unconditional base cases and sharpness counterexamples (standard Lean axioms)**:
   - Computable base case for Nies's c.e. K-trivial bounding theorem
     (`Computability.exists_ce_isKTrivial_cover_of_computable_base`) and computable base case for
     Kjos-Hanssen–Nies's universal-oracle-test covering characterization
     (`Computability.exists_ceOpenSet_universalOracleMLTest_cover_of_computable_base`).
   - Sharpness of the strict inequality `fairCoinMeasure V < 1` in the universal-oracle-test
     covering characterization
     (`Computability.exists_not_isKTrivial_universalOracleMLTest_subset_univ_sharpness`), showing
     that relaxing `< 1` to `≤ 1` admits Martin-Löf random (non-K-trivial) sequences.
   - Sharpness of non-randomness for computable Turing upper bounds
     (`Computability.not_exists_computable_turingReducible_of_isMartinLofRandom_sharpness`).
2. **Derived Nies and Kjos-Hanssen–Nies characterizations**:
   Both former standalone megatheorems are now proved as `@[megatheorem_corollary]` consequences of
   the single consolidated pillar `PaperLib.Computability.nies_ce_isLowForMartinLofRandom_cover`
   together with the standard-Lean-axioms formalizations in
   `PaperLib.Computability.AlgorithmicRandomness.KjosHanssenCover`,
   `PaperLib.Computability.AlgorithmicRandomness.KuceraGacs`, and
   `PaperLib.Computability.AlgorithmicRandomness.BaseForRandomness`:
   - **Nies's C.e. K-Trivial Bounding Theorem** (`Computability.nies_ce_ktrivial_cover`): every
     K-trivial binary sequence is Turing reducible to a computably enumerable K-trivial binary
     sequence.
   - **Kjos-Hanssen–Nies Universal-Oracle-Cover Characterization**
     (`Computability.kjosHanssen_nies_ktrivial_iff_universalOracleCover`): `X` is K-trivial iff
     some level `universalOracleMLTest X i` of the universal `X`-Martin-Löf test is contained in
     an unrelativized c.e. open set `V` of `fairCoinMeasure V < 1`.
3. **API consequences**:
   - Unconditional (standard Lean axioms) sufficient covering criterion
     (`Computability.isKTrivial_of_universalOracleMLTest_subset_ceOpenSet`).
   - `@[megatheorem_corollary]` dot-notation projections, downward closure of `IsKTrivial` under
     `TuringReducible` (`Computability.IsKTrivial.mono_turingReducible`), and invariance under
     `TuringEquivalent` (`Computability.isKTrivial_congr_turingEquivalent`).

## Main declarations

- `Computability.exists_ce_isKTrivial_cover_of_computable_base`,
  `Computability.exists_ceOpenSet_universalOracleMLTest_cover_of_computable_base`,
  `Computability.exists_not_isKTrivial_universalOracleMLTest_subset_univ_sharpness`,
  `Computability.not_exists_computable_turingReducible_of_isMartinLofRandom_sharpness`,
  `Computability.isKTrivial_of_universalOracleMLTest_subset_ceOpenSet`:
  unmarked theorems proved under standard Lean axioms.
- `Computability.nies_ce_ktrivial_cover`,
  `Computability.kjosHanssen_nies_ktrivial_iff_universalOracleCover`,
  `Computability.IsKTrivial.exists_ce_isKTrivial_turingReducible`,
  `Computability.IsKTrivial.exists_ceOpenSet_cover_universalOracleMLTest`,
  `Computability.IsKTrivial.mono_turingReducible`,
  `Computability.isKTrivial_congr_turingEquivalent`: `@[megatheorem_corollary]` consequences of
  `PaperLib.Computability.nies_ce_isLowForMartinLofRandom_cover`.

## References

- André Nies (2005), *"Lowness properties and randomness"*, *Advances in Mathematics* 197(1),
  274–305, Theorem 4.1, Corollary 5.5, and Theorem 5.9,
  DOI `10.1016/j.aim.2004.10.006`.
- Bjørn Kjos-Hanssen (2007), *"Low for random reals and positive-measure domination"*,
  *Proceedings of the American Mathematical Society* 135(11), 3703–3709, Theorem 3.2,
  DOI `10.1090/s0002-9939-07-08648-0`.
- Denis R. Hirschfeldt, André Nies, and Frank Stephan (2007), *"Using random sets as oracles"*,
  *Journal of the London Mathematical Society* (2) 75(3), 610–622, Theorem 3.2,
  DOI `10.1112/jlms/jdm009`.
- André Nies (2009), *Computability and Randomness*, Oxford Logic Guides 51, Oxford University
  Press, Oxford, Theorems 5.1.11, 5.3.22, and Corollary 5.3.28, ISBN `978-0-19-923076-1`,
  DOI `10.1093/acprof:oso/9780199230761.001.0001`.
- Rodney G. Downey and Denis R. Hirschfeldt (2010), *Algorithmic Randomness and Complexity*,
  Theory and Applications of Computability, Springer, New York, Theorem 11.4.4,
  ISBN `978-0-387-95567-4`, DOI `10.1007/978-0-387-68441-3`.
* Antonio Montalban, Theodore A. Slaman, *K-trivials are NCR*, arXiv:0812.1600 (2008) (source
  licensed under CC-PDDC).
-/

open PaperLib.Computability

public section

namespace Computability

section BaseCasesAndSharpness

/-- Unconditional computable base case of Nies's c.e. K-trivial bounding theorem: every computable
binary sequence `X` is Turing reducible to the c.e. K-trivial sequence `fun _ ↦ false`. -/
theorem exists_ce_isKTrivial_cover_of_computable_base {X : ℕ → Bool} (hX : Computable X) :
    ∃ A : ℕ → Bool, REPred (fun n : ℕ ↦ A n = true) ∧ IsKTrivial A ∧
      TuringReducible (boolSeqSet X).oracle (boolSeqSet A).oracle :=
  ⟨fun _ ↦ false, ((Computable.const false).computablePred).to_re, isKTrivial_false,
    turingReducible_boolSeqSet_false_iff.mpr hX⟩

/-- Unconditional computable base case of the Kjos-Hanssen–Nies universal-oracle-test covering
characterization: for every computable binary sequence `X`, level `1` of
`universalOracleMLTest X` is itself an unrelativized c.e. open set of fair-coin measure strictly
less than `1`. -/
theorem exists_ceOpenSet_universalOracleMLTest_cover_of_computable_base {X : ℕ → Bool}
    (hX : Computable X) :
    ∃ (i : ℕ) (V : Set (ℕ → Bool)),
      IsCEOpenSet V ∧ fairCoinMeasure V < 1 ∧ universalOracleMLTest X i ⊆ V := by
  refine ⟨1, universalOracleMLTest X 1, ?_, ?_, subset_rfl⟩
  · exact isOracleCEOpenSet_false_iff.mp <|
      ((isOracleMartinLofTest_universalOracleMLTest X).isOracleCEOpenSet 1).mono_turingReducible
        (turingReducible_boolSeqSet_false_iff.mpr hX)
  · exact ((isOracleMartinLofTest_universalOracleMLTest X).measure_le 1).trans_lt (by norm_num)

/-- Hypothesis-sharpness witness for `fairCoinMeasure V < 1`: relaxing `< 1` to `≤ 1` allows
`V = Set.univ` to cover `universalOracleMLTest X 0` for a Martin-Löf random (hence non-K-trivial)
sequence `X`. -/
theorem exists_not_isKTrivial_universalOracleMLTest_subset_univ_sharpness :
    ∃ (X : ℕ → Bool) (V : Set (ℕ → Bool)),
      ¬ IsKTrivial X ∧ IsCEOpenSet V ∧ fairCoinMeasure V ≤ 1 ∧
        universalOracleMLTest X 0 ⊆ V := by
  obtain ⟨X, hX⟩ := exists_isMartinLofRandom
  exact ⟨X, Set.univ, not_isKTrivial_of_isMartinLofRandom hX, isCEOpenSet_univ,
    fairCoinMeasure_univ.le, Set.subset_univ _⟩

/-- Sharpness witness: no Martin-Löf random sequence `X` is Turing reducible to a computable
binary sequence `A`. -/
theorem not_exists_computable_turingReducible_of_isMartinLofRandom_sharpness {X : ℕ → Bool}
    (hX : IsMartinLofRandom X) :
    ¬ ∃ A : ℕ → Bool, Computable A ∧
      TuringReducible (boolSeqSet X).oracle (boolSeqSet A).oracle := by
  rintro ⟨A, hA, hXA⟩
  have hXcomp : Computable X :=
    turingReducible_boolSeqSet_false_iff.mp
      (hXA.trans (turingReducible_boolSeqSet_false_iff.mpr hA))
  exact not_isMartinLofRandom_of_computable hXcomp hX

end BaseCasesAndSharpness

section PublishedPillars

/-- **Nies's C.e. K-Trivial Bounding Theorem** (André Nies (2005), *"Lowness properties and
randomness"*, *Advances in Mathematics* 197(1), 274–305, Corollary 5.5; André Nies (2009),
*Computability and Randomness*, Oxford Logic Guides 51, Oxford University Press, Corollary
5.3.28): every K-trivial binary sequence `X : ℕ → Bool` is Turing reducible to a computably
enumerable K-trivial binary sequence `A : ℕ → Bool`. -/
@[megatheorem_corollary]
theorem nies_ce_ktrivial_cover {X : ℕ → Bool} (hX : IsKTrivial X) :
    ∃ A : ℕ → Bool, REPred (fun n : ℕ ↦ A n = true) ∧ IsKTrivial A ∧
      TuringReducible (boolSeqSet X).oracle (boolSeqSet A).oracle := by
  obtain ⟨A, hA_re, hA_low, hXA⟩ := nies_ce_isLowForMartinLofRandom_cover hX
  exact ⟨A, hA_re, isKTrivial_of_isLowForMartinLofRandom hA_low, hXA⟩

/-- **Kjos-Hanssen–Nies Universal-Oracle-Cover Characterization of K-Triviality** (Bjørn
Kjos-Hanssen (2007), *"Low for random reals and positive-measure domination"*, *Proceedings of the
American Mathematical Society* 135(11), 3703–3709, Theorem 3.2; André Nies (2005), *"Lowness
properties and randomness"*, *Advances in Mathematics* 197(1), 274–305, Theorem 5.9; André Nies
(2009), *Computability and Randomness*, Oxford Logic Guides 51, Oxford University Press, Theorems
5.1.11 and 5.3.22): a binary sequence `X : ℕ → Bool` is K-trivial if and only if there exist a
level `i : ℕ` and an unrelativized c.e. open set `V : Set (ℕ → Bool)` of fair-coin measure
strictly less than `1` containing `universalOracleMLTest X i`. -/
@[megatheorem_corollary]
theorem kjosHanssen_nies_ktrivial_iff_universalOracleCover {X : ℕ → Bool} :
    IsKTrivial X ↔
      ∃ (i : ℕ) (V : Set (ℕ → Bool)),
        IsCEOpenSet V ∧ fairCoinMeasure V < 1 ∧ universalOracleMLTest X i ⊆ V := by
  constructor
  · intro hX
    obtain ⟨A, _, hA_low, hXA⟩ := nies_ce_isLowForMartinLofRandom_cover hX
    exact isLowForMartinLofRandom_iff_exists_ceOpenSet_cover_universalOracleMLTest.mp
      (hA_low.mono_turingReducible hXA)
  · intro hcov
    exact isKTrivial_of_isLowForMartinLofRandom
      (isLowForMartinLofRandom_iff_exists_ceOpenSet_cover_universalOracleMLTest.mpr hcov)

end PublishedPillars

section MegatheoremCorollaries

/-- Dot-notation projection of `Computability.nies_ce_ktrivial_cover`: every K-trivial sequence is
Turing reducible to a c.e. K-trivial sequence. -/
@[megatheorem_corollary]
theorem IsKTrivial.exists_ce_isKTrivial_turingReducible {X : ℕ → Bool} (hX : IsKTrivial X) :
    ∃ A : ℕ → Bool, REPred (fun n : ℕ ↦ A n = true) ∧ IsKTrivial A ∧
      TuringReducible (boolSeqSet X).oracle (boolSeqSet A).oracle :=
  nies_ce_ktrivial_cover hX

/-- Forward direction of `Computability.kjosHanssen_nies_ktrivial_iff_universalOracleCover`: every
K-trivial sequence `X` admits a level `i` and a c.e. open set `V` with `fairCoinMeasure V < 1`
covering `universalOracleMLTest X i`. -/
@[megatheorem_corollary]
theorem IsKTrivial.exists_ceOpenSet_cover_universalOracleMLTest {X : ℕ → Bool}
    (hX : IsKTrivial X) :
    ∃ (i : ℕ) (V : Set (ℕ → Bool)),
      IsCEOpenSet V ∧ fairCoinMeasure V < 1 ∧ universalOracleMLTest X i ⊆ V :=
  kjosHanssen_nies_ktrivial_iff_universalOracleCover.mp hX

/-- Converse direction of `Computability.kjosHanssen_nies_ktrivial_iff_universalOracleCover`,
proved unconditionally under standard Lean axioms via Kjos-Hanssen's covering characterization,
Kučera–Gács, and Hirschfeldt–Nies–Stephan's hungry-sets theorem: if `universalOracleMLTest X i ⊆ V`
for an unrelativized c.e. open set `V` of fair-coin measure `< 1`, then `X` is K-trivial. -/
theorem isKTrivial_of_universalOracleMLTest_subset_ceOpenSet {X : ℕ → Bool} {i : ℕ}
    {V : Set (ℕ → Bool)} (hV : IsCEOpenSet V) (hmeas : fairCoinMeasure V < 1)
    (hsub : universalOracleMLTest X i ⊆ V) : IsKTrivial X :=
  isKTrivial_of_isLowForMartinLofRandom
    (isLowForMartinLofRandom_iff_exists_ceOpenSet_cover_universalOracleMLTest.mpr
      ⟨i, V, hV, hmeas, hsub⟩)

/-- **Downward Turing Closure of K-Triviality**: if `(boolSeqSet Y).oracle` is Turing reducible to
`(boolSeqSet X).oracle` and `X` is K-trivial, then `Y` is K-trivial. -/
@[megatheorem_corollary]
theorem IsKTrivial.mono_turingReducible {X Y : ℕ → Bool}
    (hYX : TuringReducible (boolSeqSet Y).oracle (boolSeqSet X).oracle) (hX : IsKTrivial X) :
    IsKTrivial Y := by
  obtain ⟨i, V, hV, hmeas, hsub⟩ := hX.exists_ceOpenSet_cover_universalOracleMLTest
  have hYtestX : IsOracleMartinLofTest X (universalOracleMLTest Y) :=
    (isOracleMartinLofTest_universalOracleMLTest Y).mono_turingReducible hYX
  obtain ⟨k, hk⟩ := subset_universalOracleMLTest_of_isOracleMartinLofTest hYtestX
  exact isKTrivial_of_universalOracleMLTest_subset_ceOpenSet hV hmeas ((hk i).trans hsub)

/-- Turing-equivalent binary sequences have the same K-triviality status. -/
@[megatheorem_corollary]
theorem isKTrivial_congr_turingEquivalent {X Y : ℕ → Bool}
    (h : TuringEquivalent (boolSeqSet X).oracle (boolSeqSet Y).oracle) :
    IsKTrivial X ↔ IsKTrivial Y :=
  ⟨fun hX ↦ hX.mono_turingReducible h.2, fun hY ↦ hY.mono_turingReducible h.1⟩

end MegatheoremCorollaries

end Computability
