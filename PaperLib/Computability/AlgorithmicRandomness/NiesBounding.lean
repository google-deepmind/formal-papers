module

public import PaperLib.Computability.AlgorithmicRandomness.KTrivial
public import PaperLib.Meta.Megatheorem

/-!
# Nies's C.e. Low-for-Martin-Löf-Random Bounding Theorem

This module isolates the single published megatheorem underpinning the equivalence between
K-triviality, lowness for Martin-Löf randomness, and c.e. bounding in algorithmic randomness:
André Nies's **C.e. Low-for-Martin-Löf-Random Bounding Theorem** (proved via the golden-run
decanting method).

Combined with the standard-Lean-axioms formalizations in
`PaperLib.Computability.AlgorithmicRandomness.KjosHanssenCover`,
`PaperLib.Computability.AlgorithmicRandomness.KuceraGacs`, and
`PaperLib.Computability.AlgorithmicRandomness.BaseForRandomness`, this single pillar implies
both Nies's c.e. K-trivial bounding theorem and the full Kjos-Hanssen–Nies universal-oracle-cover
characterization of K-triviality in `PaperLib.Computability.AlgorithmicRandomness.KTrivialLowness`.

## Main declarations

- `PaperLib.Computability.nies_ce_isLowForMartinLofRandom_cover`: every K-trivial binary sequence
  `X: ℕ → Bool` is Turing reducible to a c.e. binary sequence `A: ℕ → Bool` that is low for
  Martin-Löf randomness.

## References

- André Nies (2005), *"Lowness properties and randomness"*, *Advances in Mathematics* 197(1),
  274–305, Theorem 4.1, Corollary 5.5, and Theorem 5.9,
  DOI `10.1016/j.aim.2004.10.006`, MR `2172844`, zbMATH `1092.03034`.
- André Nies (2009), *Computability and Randomness*, Oxford Logic Guides 51, Oxford University
  Press, Oxford, Theorems 5.3.22 and 5.3.28 and §5.5, ISBN `978-0-19-923076-1`,
  DOI `10.1093/acprof:oso/9780199230761.001.0001`.
- Rodney G. Downey and Denis R. Hirschfeldt (2010), *Algorithmic Randomness and Complexity*,
  Theory and Applications of Computability, Springer, New York, Theorem 11.4.4,
  ISBN `978-0-387-95567-4`, DOI `10.1007/978-0-387-68441-3`, zbMATH `1221.68005`.

-
:
  `PaperLib.Computability.nies_ce_isLowForMartinLofRandom_cover`.
-/

open Computability

public section

namespace PaperLib.Computability

/-- **Nies's C.e. Low-for-Martin-Löf-Random Bounding Theorem**: every K-trivial binary sequence
`X : ℕ → Bool` is Turing reducible to a computably enumerable binary sequence `A : ℕ → Bool`
that is low for Martin-Löf randomness.

*References*:
- André Nies (2005), *"Lowness properties and randomness"*, *Advances in Mathematics* 197(1),
  274–305, Theorem 4.1, Corollary 5.5, and Theorem 5.9,
  DOI `10.1016/j.aim.2004.10.006`, MR `2172844`, zbMATH `1092.03034`.
- André Nies (2009), *Computability and Randomness*, Oxford Logic Guides 51, Oxford University
  Press, Oxford, Theorems 5.3.22 and 5.3.28 and §5.5, ISBN `978-0-19-923076-1`,
  DOI `10.1093/acprof:oso/9780199230761.001.0001`.
- Rodney G. Downey and Denis R. Hirschfeldt (2010), *Algorithmic Randomness and Complexity*,
  Theory and Applications of Computability, Springer, New York, Theorem 11.4.4,
  ISBN `978-0-387-95567-4`, DOI `10.1007/978-0-387-68441-3`, zbMATH `1221.68005`. -/
megatheorem nies_ce_isLowForMartinLofRandom_cover {X : ℕ → Bool} (hX : IsKTrivial X) :
    ∃ A : ℕ → Bool,
      REPred (fun n : ℕ ↦ A n = true) ∧
      IsLowForMartinLofRandom A ∧
      TuringReducible (boolSeqSet X).oracle (boolSeqSet A).oracle

/-- Unconditional standard-Lean-axioms base case of
`PaperLib.Computability.nies_ce_isLowForMartinLofRandom_cover`: every computable sequence `X` is
bounded by the constant-`false` sequence `A = fun _ ↦ false`. -/
private theorem nies_ce_isLowForMartinLofRandom_cover_of_computable {X : ℕ → Bool}
    (hX : Computable X) :
    ∃ A : ℕ → Bool,
      REPred (fun n : ℕ ↦ A n = true) ∧
      IsLowForMartinLofRandom A ∧
      TuringReducible (boolSeqSet X).oracle (boolSeqSet A).oracle := by
  refine ⟨fun _ ↦ false, ?_, isLowForMartinLofRandom_false,
    turingReducible_boolSeqSet_false_iff.mpr hX⟩
  exact (Primrec.eq.comp (Primrec.const false) (Primrec.const true)).computablePred.to_re

/-- Standard-Lean-axioms hypothesis-sharpness witness for
`PaperLib.Computability.nies_ce_isLowForMartinLofRandom_cover`: there exists a binary sequence `X`
(any Martin-Löf random sequence) that is neither K-trivial nor Turing reducible to any
low-for-Martin-Löf-random sequence, showing that the `IsKTrivial X` hypothesis is essential. -/
private theorem exists_not_ce_isLowForMartinLofRandom_cover :
    ∃ X : ℕ → Bool, ¬ IsKTrivial X ∧
      ¬ ∃ A : ℕ → Bool,
        REPred (fun n : ℕ ↦ A n = true) ∧
        IsLowForMartinLofRandom A ∧
        TuringReducible (boolSeqSet X).oracle (boolSeqSet A).oracle := by
  obtain ⟨X, hX⟩ := exists_isMartinLofRandom
  refine ⟨X, not_isKTrivial_of_isMartinLofRandom hX, ?_⟩
  rintro ⟨A, _, hA_low, hXA⟩
  exact not_isLowForMartinLofRandom_of_isMartinLofRandom hX (hA_low.mono_turingReducible hXA)

end PaperLib.Computability
