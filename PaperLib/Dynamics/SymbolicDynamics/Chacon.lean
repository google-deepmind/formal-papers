module

public import PaperLib.Dynamics.Ergodic.UniqueErgodicity
public import PaperLib.Dynamics.SymbolicDynamics.UniqueErgodicity
public import PaperLib.Dynamics.TopologicalEntropy.Symbolic

import Mathlib.Data.Int.Interval
import Mathlib.Dynamics.TopologicalEntropy.Semiconj

/-!
# The Chacón Subshift: Words, Minimality, Complexity, Zero Entropy, and Strict Ergodicity

This module formalizes the binary Chacón-3 substitution words `Dynamics.chaconWord`, the canonical
two-sided Chacón sequence `Dynamics.chaconSeq`, the factor language `Dynamics.chaconFactorSet`, and
the two-sided Chacón subshift `Dynamics.chaconSubshift : Subshift Bool ℤ := Subshift.ofBiFactors
chaconFactorSet`, establishing its combinatorial, topological, entropy, aperiodicity, and strict
ergodicity properties:

1. **Chacón-3 substitution words and tile decomposition**:
   `chaconWord 0 = [false]` and
   `chaconWord (n + 1) = chaconWord n ++ chaconWord n ++ [true] ++ chaconWord n`, with exact length
   `(chaconWord n).length = (3 ^ (n + 1) - 1) / 2` (`2 * (chaconWord n).length + 1 = 3 ^ (n + 1)`),
   plus the level-`m` tile list `chaconFullTiles m k` decomposing `chaconWord (m + k)` into `3 ^ k`
   tiles in `{chaconWord m, chaconWord m ++ [true]}`.
2. **Canonical two-sided Chacón sequence, hull equivalence, and minimality**:
   Pasting the stabilizing prefixes and suffixes yields `chaconSeq : ℤ → Bool` with
   `biSlice chaconSeq (-(chaconWord n).length : ℤ) (2 * (chaconWord n).length) =
   chaconWord n ++ chaconWord n`. The factor subshift `chaconSubshift := Subshift.ofBiFactors
   chaconFactorSet` equals `Subshift.hull {chaconSeq}`, is nonempty, and is minimal under
   `chaconSubshift.restrictShift 1` (`isMinimalSubset_chaconSubshift`).
3. **Aperiodicity and infiniteness**:
   Using the `[true]` spacer offset between Copy 2 and Copy 3 of `chaconWord n` inside
   `chaconWord (n + 1)` together with minimality, `chaconSubshift` has no periodic points
   (`aperiodic_chaconSubshift`) and is infinite (`infinite_chaconSubshift`).
4. **Linear factor complexity, zero topological entropy, and strict ergodicity**:
   `chaconSubshift.biComplexity m ≤ 4 * (6 * m + 3)`, yielding zero topological entropy both on
   `ℤ → Bool` (`coverEntropy_twoSidedShift_chaconSubshift_eq_zero`) and on `chaconSubshift`
   (`coverEntropy_chaconSubshift_eq_zero`). Uniform tile-counting across `chaconFullTiles` and
   Oxtoby's combinatorial criterion yield `isUniquelyErgodic_chaconSubshift` and
   `isStrictlyErgodic_chaconSubshift`.

Measure-theoretic weak mixing (`isWeaklyMixing_chaconSubshift`) and non-Toeplitz separation are
established in `PaperLib.Dynamics.SymbolicDynamics.ChaconMixing`.

## Main declarations

- `Dynamics.chaconWord`, `Dynamics.chaconWord_length`, `Dynamics.two_mul_chaconWord_length_add_one`,
  `Dynamics.chaconTileAux`, `Dynamics.chaconFullTiles`, `Dynamics.flatten_chaconFullTiles`,
  `Dynamics.not_true_true_isInfix_chaconWord`.
- `Dynamics.chaconSeq`, `Dynamics.chaconFactorSet`, `Dynamics.chaconSubshift`,
  `Dynamics.chaconSubshift_eq_hull_chaconSeq`, `Dynamics.isMinimalSubset_chaconSubshift`.
- `Dynamics.not_periodic_chaconSeq`, `Dynamics.aperiodic_chaconSubshift`,
  `Dynamics.infinite_chaconSubshift`.
- `Dynamics.biComplexity_chaconSubshift_le`,
  `Dynamics.coverEntropy_twoSidedShift_chaconSubshift_eq_zero`,
  `Dynamics.coverEntropy_chaconSubshift_eq_zero`.
- `Dynamics.isUniquelyErgodic_chaconSubshift`, `Dynamics.isStrictlyErgodic_chaconSubshift`.
- `Dynamics.const_false_not_mem_chaconSubshift`, `Dynamics.const_true_not_mem_chaconSubshift`,
  `Dynamics.exists_nontrivial_mem_and_not_mem_chaconSubshift`.
-/

@[expose] public section

open ENNReal ExpGrowth Filter Function MeasureTheory Set SymbolicDynamics.FullShift Topology

namespace Dynamics

/-! ### 1. Chacón-3 Substitution Words and Level-`m` Tile Decompositions -/

section Words

/-- Classic binary Chacón-3 words: `chaconWord 0 = [false]` and
`chaconWord (n + 1) = chaconWord n ++ chaconWord n ++ [true] ++ chaconWord n`. -/
def chaconWord : ℕ → List Bool
  | 0 => [false]
  | n + 1 => chaconWord n ++ chaconWord n ++ [true] ++ chaconWord n

/-- Base word `chaconWord 0 = [false]`. -/
@[simp, grind =]
theorem chaconWord_zero : chaconWord 0 = [false] := rfl

/-- Recursive unfolding of `chaconWord (n + 1)`. -/
@[simp, grind =]
theorem chaconWord_succ (n : ℕ) :
    chaconWord (n + 1) = chaconWord n ++ chaconWord n ++ [true] ++ chaconWord n := rfl

/-- Level-1 Chacón word `[false, false, true, false]`. -/
theorem chaconWord_one : chaconWord 1 = [false, false, true, false] := rfl

/-- Exact algebraic identity `2 * (chaconWord n).length + 1 = 3 ^ (n + 1)`. -/
theorem two_mul_chaconWord_length_add_one (n : ℕ) :
    2 * (chaconWord n).length + 1 = 3 ^ (n + 1) := by
  induction n with
  | zero => decide
  | succ n ih =>
    simp only [chaconWord_succ, List.length_append, List.length_singleton]
    rw [pow_succ]; omega

/-- Exact length formula `(chaconWord n).length = (3 ^ (n + 1) - 1) / 2`. -/
theorem chaconWord_length (n : ℕ) : (chaconWord n).length = (3 ^ (n + 1) - 1) / 2 := by
  have := two_mul_chaconWord_length_add_one n; omega

/-- Recurrence `(chaconWord (n + 1)).length = 3 * (chaconWord n).length + 1`. -/
theorem chaconWord_length_succ (n : ℕ) :
    (chaconWord (n + 1)).length = 3 * (chaconWord n).length + 1 := by
  simp only [chaconWord_succ, List.length_append, List.length_singleton]; omega

/-- Every Chacón word has strictly positive length. -/
theorem chaconWord_length_pos (n : ℕ) : 0 < (chaconWord n).length := by
  have h := two_mul_chaconWord_length_add_one n
  have h3 : 3 ≤ 3 ^ (n + 1) := by
    simpa using Nat.pow_le_pow_right (by decide : 1 ≤ 3) (Nat.succ_le_succ (Nat.zero_le n))
  omega

/-- Every Chacón word is nonempty. -/
theorem chaconWord_ne_nil (n : ℕ) : chaconWord n ≠ [] :=
  List.ne_nil_of_length_pos (chaconWord_length_pos n)

/-- Strict monotonicity of `n ↦ (chaconWord n).length`. -/
theorem chaconWord_length_strictMono : StrictMono (fun n ↦ (chaconWord n).length) :=
  strictMono_nat_of_lt_succ fun n ↦ by
    rw [chaconWord_length_succ]; have := chaconWord_length_pos n; omega

/-- Monotonicity of `n ↦ (chaconWord n).length`. -/
theorem chaconWord_length_mono : Monotone (fun n ↦ (chaconWord n).length) :=
  chaconWord_length_strictMono.monotone

/-- Linear lower bound `n + 1 ≤ (chaconWord n).length`. -/
theorem add_one_le_chaconWord_length (n : ℕ) : n + 1 ≤ (chaconWord n).length := by
  induction n with
  | zero => simp
  | succ n ih => rw [chaconWord_length_succ]; omega

/-- `chaconWord n` is a prefix of `chaconWord (n + 1)`. -/
theorem chaconWord_isPrefix_succ (n : ℕ) : chaconWord n <+: chaconWord (n + 1) := by
  rw [chaconWord_succ, List.append_assoc, List.append_assoc]
  exact List.prefix_append _ _

/-- `chaconWord m` is a prefix of `chaconWord n` whenever `m ≤ n`. -/
theorem chaconWord_isPrefix_of_le {m n : ℕ} (hmn : m ≤ n) : chaconWord m <+: chaconWord n := by
  induction n, hmn using Nat.le_induction with
  | base => exact List.prefix_refl _
  | succ k _ ih => exact ih.trans (chaconWord_isPrefix_succ k)

/-- `chaconWord n` is a suffix of `chaconWord (n + 1)`. -/
theorem chaconWord_isSuffix_succ (n : ℕ) : chaconWord n <:+ chaconWord (n + 1) := by
  rw [chaconWord_succ]; exact List.suffix_append _ _

/-- `chaconWord m` is a suffix of `chaconWord n` whenever `m ≤ n`. -/
theorem chaconWord_isSuffix_of_le {m n : ℕ} (hmn : m ≤ n) : chaconWord m <:+ chaconWord n := by
  induction n, hmn using Nat.le_induction with
  | base => exact List.suffix_refl _
  | succ k _ ih => exact ih.trans (chaconWord_isSuffix_succ k)

/-- Prefix-index stability: `(chaconWord n)[k] = (chaconWord m)[k]` whenever `m ≤ n` and
`k < (chaconWord m).length`. -/
theorem getElem_chaconWord_of_le {m n k : ℕ} (hmn : m ≤ n) (hk : k < (chaconWord m).length) :
    (chaconWord n)[k]'(hk.trans_le (chaconWord_length_mono hmn)) = (chaconWord m)[k]'hk := by
  obtain ⟨t, ht⟩ := chaconWord_isPrefix_of_le hmn
  have h1 : (chaconWord m ++ t)[k]'(by rw [List.length_append]; omega) =
      (chaconWord n)[k]'(hk.trans_le (chaconWord_length_mono hmn)) := by congr 1
  rw [← h1, List.getElem_append_left hk]

/-- Suffix-index stability: `(chaconWord n)[(chaconWord n).length - d] =
(chaconWord m)[(chaconWord m).length - d]` whenever `m ≤ n` and `1 ≤ d ≤ (chaconWord m).length`. -/
theorem getElem_chaconWord_sub_of_le {m n d : ℕ} (hmn : m ≤ n) (hd1 : 1 ≤ d)
    (hd : d ≤ (chaconWord m).length) :
    (chaconWord n)[(chaconWord n).length - d]'(by
      have hle : (chaconWord m).length ≤ (chaconWord n).length := chaconWord_length_mono hmn
      omega) =
      (chaconWord m)[(chaconWord m).length - d]'(by omega) := by
  obtain ⟨s, hs⟩ := chaconWord_isSuffix_of_le hmn
  have hslen : s.length + (chaconWord m).length = (chaconWord n).length := by
    have h := congrArg List.length hs; rwa [List.length_append] at h
  have h1 : (s ++ chaconWord m)[s.length + ((chaconWord m).length - d)]'(by
      rw [List.length_append]; omega) =
      (chaconWord n)[(chaconWord n).length - d]'(by omega) := by congr 1; omega
  rw [← h1, List.getElem_append_right (Nat.le_add_right _ _)]
  congr 1; omega

/-- Auxiliary list of level-`m` prefix tiles in `chaconWord (m + k)`. -/
def chaconTileAux (m : ℕ) : ℕ → List (List Bool)
  | 0 => []
  | k + 1 =>
    chaconTileAux m k ++ [chaconWord m] ++ chaconTileAux m k ++
      [chaconWord m ++ [true]] ++ chaconTileAux m k

/-- Definitional base case `chaconTileAux m 0 = []`. -/
@[simp, grind =]
theorem chaconTileAux_zero (m : ℕ) : chaconTileAux m 0 = [] := rfl

/-- Definitional step case for `chaconTileAux m (k + 1)`. -/
theorem chaconTileAux_succ (m k : ℕ) :
    chaconTileAux m (k + 1) =
      chaconTileAux m k ++ [chaconWord m] ++ chaconTileAux m k ++
        [chaconWord m ++ [true]] ++ chaconTileAux m k := rfl

/-- Decomposition `chaconWord (m + k) = (chaconTileAux m k).flatten ++ chaconWord m`. -/
theorem chaconWord_eq_flatten_chaconTileAux (m k : ℕ) :
    chaconWord (m + k) = (chaconTileAux m k).flatten ++ chaconWord m := by
  induction k with
  | zero => simp [chaconTileAux]
  | succ k ih =>
    rw [Nat.add_succ, chaconWord_succ, ih]
    simp [chaconTileAux, List.flatten_append, List.append_assoc]

/-- Every tile in `chaconTileAux m k` is `chaconWord m` or `chaconWord m ++ [true]`. -/
theorem mem_chaconTileAux_cases {m k : ℕ} {w : List Bool} (hw : w ∈ chaconTileAux m k) :
    w = chaconWord m ∨ w = chaconWord m ++ [true] := by
  induction k with
  | zero => simp [chaconTileAux] at hw
  | succ k ih =>
    simp only [chaconTileAux, List.mem_append, List.mem_singleton] at hw
    rcases hw with (((h | rfl) | h) | rfl) | h
    · exact ih h
    · exact Or.inl rfl
    · exact ih h
    · exact Or.inr rfl
    · exact ih h

/-- `(chaconTileAux m k).length + 1 = 3 ^ k`. -/
theorem length_chaconTileAux (m k : ℕ) : (chaconTileAux m k).length + 1 = 3 ^ k := by
  induction k with
  | zero => simp [chaconTileAux]
  | succ k ih =>
    simp only [chaconTileAux, List.length_append, List.length_singleton]
    rw [pow_succ]; omega

/-- Full level-`m` tile list of `chaconWord (m + k)`. -/
def chaconFullTiles (m k : ℕ) : List (List Bool) :=
  chaconTileAux m k ++ [chaconWord m]

/-- Definitional unfolding of `Dynamics.chaconFullTiles`. -/
theorem chaconFullTiles_def (m k : ℕ) :
    chaconFullTiles m k = chaconTileAux m k ++ [chaconWord m] := rfl

/-- `(chaconFullTiles m k).flatten = chaconWord (m + k)`. -/
@[simp]
theorem flatten_chaconFullTiles (m k : ℕ) :
    (chaconFullTiles m k).flatten = chaconWord (m + k) := by
  simp [chaconFullTiles, chaconWord_eq_flatten_chaconTileAux]

/-- Every tile in `chaconFullTiles m k` is `chaconWord m` or `chaconWord m ++ [true]`. -/
theorem mem_chaconFullTiles_cases {m k : ℕ} {w : List Bool} (hw : w ∈ chaconFullTiles m k) :
    w = chaconWord m ∨ w = chaconWord m ++ [true] := by
  simp only [chaconFullTiles, List.mem_append, List.mem_singleton] at hw
  rcases hw with h | rfl
  · exact mem_chaconTileAux_cases h
  · exact Or.inl rfl

/-- `(chaconFullTiles m k).length = 3 ^ k`. -/
@[simp]
theorem length_chaconFullTiles (m k : ℕ) : (chaconFullTiles m k).length = 3 ^ k := by
  simpa [chaconFullTiles] using length_chaconTileAux m k

/-- Exact count of spacer tiles `chaconWord m ++ [true]` in `chaconTileAux m k`. -/
theorem count_spacer_chaconTileAux (m k : ℕ) :
    (chaconTileAux m k).count (chaconWord m ++ [true]) = (3 ^ k - 1) / 2 := by
  have hne : chaconWord m ≠ chaconWord m ++ [true] := by
    intro h; have hl := congrArg List.length h; simp at hl
  have hodd : ∀ r : ℕ, ∃ q : ℕ, 3 ^ r = 2 * q + 1 := fun r ↦ by
    induction r with
    | zero => exact ⟨0, rfl⟩
    | succ r ihr => rcases ihr with ⟨q, hq⟩; exact ⟨3 * q + 1, by rw [pow_succ, hq]; omega⟩
  induction k with
  | zero => simp [chaconTileAux]
  | succ k ih =>
    rw [chaconTileAux_succ]
    simp only [List.count_append, List.count_singleton, beq_iff_eq, hne, ↓reduceIte, ih]
    rcases hodd k with ⟨q, hq⟩
    rw [pow_succ, hq]; omega

/-- Exact count of spacer tiles `chaconWord m ++ [true]` in `chaconFullTiles m k`. -/
theorem count_spacer_chaconFullTiles (m k : ℕ) :
    (chaconFullTiles m k).count (chaconWord m ++ [true]) = (3 ^ k - 1) / 2 := by
  have hne : chaconWord m ≠ chaconWord m ++ [true] := by
    intro h; have hl := congrArg List.length h; simp at hl
  rw [chaconFullTiles_def, List.count_append, List.count_singleton,
    ite_eq_right_iff.mpr fun h ↦ (hne (beq_iff_eq.mp h)).elim, add_zero]
  exact count_spacer_chaconTileAux m k

/-- Every `chaconWord n` starts with `false`. -/
@[simp]
theorem getElem_chaconWord_zero (n : ℕ) :
    (chaconWord n)[0]'(chaconWord_length_pos n) = false := by
  simpa using getElem_chaconWord_of_le (Nat.zero_le n) (by simp : 0 < (chaconWord 0).length)

/-- Every `chaconWord n` ends with `false`. -/
theorem getElem_chaconWord_last (n : ℕ) :
    (chaconWord n)[(chaconWord n).length - 1]'(by have := chaconWord_length_pos n; omega) =
      false := by
  simpa using getElem_chaconWord_sub_of_le (m := 0) (n := n) (d := 1) (Nat.zero_le n) le_rfl
    (by simp)

/-- `[true, true]` never occurs as an infix of any `chaconWord n`. -/
theorem not_true_true_isInfix_chaconWord (n : ℕ) : ¬ ([true, true] <:+: chaconWord n) := by
  have htiles : ∀ L : List (List Bool),
      (∀ w ∈ L, w = [false] ∨ w = [false, true]) → ¬ ([true, true] <:+: L.flatten) := by
    intro L hL
    induction L with
    | nil => rintro ⟨s, t, hst⟩; have := congrArg List.length hst; simp at this
    | cons w rest ih =>
      rcases hL w List.mem_cons_self with rfl | rfl
      · rintro ⟨s, t, hst⟩
        cases s with
        | nil => simp at hst
        | cons a s' =>
          simp only [List.cons_append, List.flatten_cons, List.cons.injEq] at hst
          exact ih (fun v hv ↦ hL v (List.mem_cons_of_mem _ hv)) ⟨s', t, hst.2⟩
      · rintro ⟨s, t, hst⟩
        cases s with
        | nil => simp at hst
        | cons a s₁ =>
          cases s₁ with
          | nil =>
            simp only [List.cons_append, List.nil_append, List.flatten_cons,
              List.cons.injEq] at hst
            rcases rest with _ | ⟨w₂, rest'⟩
            · simp at hst
            · rcases hL w₂ (List.mem_cons_of_mem _ List.mem_cons_self) with rfl | rfl <;>
                simp at hst
          | cons b s₂ =>
            simp only [List.cons_append, List.flatten_cons, List.cons.injEq] at hst
            exact ih (fun v hv ↦ hL v (List.mem_cons_of_mem _ hv)) ⟨s₂, t, hst.2.2⟩
  have h := htiles (chaconFullTiles 0 n) fun w hw ↦ by
    simpa using mem_chaconFullTiles_cases hw
  rwa [flatten_chaconFullTiles, zero_add] at h

end Words

/-! ### 2. Canonical Two-Sided Chacón Sequence, Factor Subshift, and Minimality -/

section SubshiftAndMinimality

/-- Canonical two-sided Chacón sequence `chaconSeq : ℤ → Bool`, pasting the stabilizing prefixes
`chaconWord n` on `[0, ∞)` with the stabilizing suffixes `chaconWord n` on `(-∞, -1]`. -/
def chaconSeq (k : ℤ) : Bool :=
  if hk : 0 ≤ k then
    (chaconWord (k.toNat + 1))[k.toNat]'(by
      have := add_one_le_chaconWord_length (k.toNat + 1); omega)
  else
    let d : ℕ := (-k).toNat
    (chaconWord d)[(chaconWord d).length - d]'(by
      have hd : 1 ≤ d := by dsimp [d]; omega
      have hlen := add_one_le_chaconWord_length d; omega)

/-- Definitional unfolding of `Dynamics.chaconSeq`. -/
theorem chaconSeq_def (k : ℤ) :
    chaconSeq k =
      if hk : 0 ≤ k then
        (chaconWord (k.toNat + 1))[k.toNat]'(by
          have := add_one_le_chaconWord_length (k.toNat + 1); omega)
      else
        let d : ℕ := (-k).toNat
        (chaconWord d)[(chaconWord d).length - d]'(by
          have hd : 1 ≤ d := by dsimp [d]; omega
          have hlen := add_one_le_chaconWord_length d; omega) := rfl

/-- For every `n : ℕ` and `k < (chaconWord n).length`, `chaconSeq k = (chaconWord n)[k]`. -/
theorem chaconSeq_natCast_eq {n k : ℕ} (hk : k < (chaconWord n).length) :
    chaconSeq (k : ℤ) = (chaconWord n)[k]'hk := by
  rw [chaconSeq_def, dite_eq_left_iff.mpr fun h ↦ (h (Int.natCast_nonneg k)).elim]
  simp only [Int.toNat_natCast]
  rcases le_total (k + 1) n with hle | hle
  · exact (getElem_chaconWord_of_le hle
      (by have := add_one_le_chaconWord_length (k + 1); omega)).symm
  · exact getElem_chaconWord_of_le hle hk

/-- For every `n : ℕ` and `1 ≤ d ≤ (chaconWord n).length`,
`chaconSeq (-(d : ℤ)) = (chaconWord n)[(chaconWord n).length - d]`. -/
theorem chaconSeq_neg_natCast_eq {n d : ℕ} (hd1 : 1 ≤ d) (hd : d ≤ (chaconWord n).length) :
    chaconSeq (-(d : ℤ)) = (chaconWord n)[(chaconWord n).length - d]'(by omega) := by
  have hneg : ¬ (0 ≤ -(d : ℤ)) := by omega
  rw [chaconSeq_def]; split_ifs; dsimp only
  have hd_eq : (- -(d : ℤ)).toNat = d := by omega
  have hcongr : (chaconWord (- -(d : ℤ)).toNat)[(chaconWord (- -(d : ℤ)).toNat).length -
      (- -(d : ℤ)).toNat]'(by
        have := add_one_le_chaconWord_length (- -(d : ℤ)).toNat; omega) =
      (chaconWord d)[(chaconWord d).length - d]'(by
        have := add_one_le_chaconWord_length d; omega) := by simp only [hd_eq]
  rw [hcongr]
  rcases le_total d n with hle | hle
  · exact (getElem_chaconWord_sub_of_le hle hd1
      (by have := add_one_le_chaconWord_length d; omega)).symm
  · exact getElem_chaconWord_sub_of_le hle hd1 hd

/-- Nonnegative slice identity: `biSlice chaconSeq 0 (chaconWord n).length = chaconWord n`. -/
@[simp]
theorem biSlice_chaconSeq_zero (n : ℕ) :
    InfiniteWord.biSlice chaconSeq 0 (chaconWord n).length = chaconWord n := by
  refine List.ext_getElem (by simp) fun k hk _ ↦ ?_
  rw [InfiniteWord.length_biSlice] at hk
  rw [InfiniteWord.getElem_biSlice, zero_add, chaconSeq_natCast_eq hk]

/-- Negative slice identity:
`biSlice chaconSeq (-((chaconWord n).length : ℤ)) (chaconWord n).length = chaconWord n`. -/
theorem biSlice_chaconSeq_neg (n : ℕ) :
    InfiniteWord.biSlice chaconSeq (-((chaconWord n).length : ℤ)) (chaconWord n).length =
      chaconWord n := by
  refine List.ext_getElem (by simp) fun k hk _ ↦ ?_
  rw [InfiniteWord.length_biSlice] at hk
  rw [InfiniteWord.getElem_biSlice]
  set d : ℕ := (chaconWord n).length - k
  have hcoord : -((chaconWord n).length : ℤ) + (k : ℤ) = -(d : ℤ) := by dsimp [d]; omega
  rw [hcoord, chaconSeq_neg_natCast_eq (n := n) (by dsimp [d]; omega) (by dsimp [d]; omega)]
  congr 1; dsimp [d]; omega

/-- Centered double-word slice identity:
`biSlice chaconSeq (-((chaconWord n).length : ℤ)) (2 * (chaconWord n).length) =
chaconWord n ++ chaconWord n`. -/
theorem biSlice_chaconSeq_centered (n : ℕ) :
    InfiniteWord.biSlice chaconSeq (-((chaconWord n).length : ℤ)) (2 * (chaconWord n).length) =
      chaconWord n ++ chaconWord n := by
  rw [Nat.two_mul, InfiniteWord.biSlice_add, neg_add_cancel, biSlice_chaconSeq_neg,
    biSlice_chaconSeq_zero]

/-- `chaconWord n ++ chaconWord n` is a prefix of `chaconWord (n + 1)`. -/
theorem chaconWord_append_self_isPrefix_succ (n : ℕ) :
    chaconWord n ++ chaconWord n <+: chaconWord (n + 1) := by
  rw [chaconWord_succ, List.append_assoc]; exact List.prefix_append _ _

/-- The language of all finite contiguous factors of the Chacón words `chaconWord n`. -/
def chaconFactorSet : Set (List Bool) :=
  {u : List Bool | ∃ n : ℕ, u <:+: chaconWord n}

/-- Definitional unfolding of `Dynamics.chaconFactorSet`. -/
theorem chaconFactorSet_def :
    chaconFactorSet = {u : List Bool | ∃ n : ℕ, u <:+: chaconWord n} := rfl

/-- Membership characterization for `Dynamics.chaconFactorSet`. -/
@[simp, grind =]
theorem mem_chaconFactorSet_iff {u : List Bool} :
    u ∈ chaconFactorSet ↔ ∃ n : ℕ, u <:+: chaconWord n := Iff.rfl

/-- The two-sided Chacón subshift `chaconSubshift : Subshift Bool ℤ`, defined via
`Subshift.ofBiFactors chaconFactorSet` as the subshift of all configurations whose contiguous
finite factors belong to `chaconFactorSet`. -/
def chaconSubshift : Subshift Bool ℤ :=
  Subshift.ofBiFactors chaconFactorSet

/-- Definitional unfolding of `Dynamics.chaconSubshift`. -/
theorem chaconSubshift_def : chaconSubshift = Subshift.ofBiFactors chaconFactorSet := rfl

/-- Membership characterization for `Dynamics.chaconSubshift`. -/
@[simp, grind =]
theorem mem_chaconSubshift_iff {x : ℤ → Bool} :
    x ∈ chaconSubshift ↔ ∀ (i : ℤ) (m : ℕ), InfiniteWord.biSlice x i m ∈ chaconFactorSet :=
  Iff.rfl

private lemma biSlice_isInfix_of_bounds {x : ℤ → Bool} {a i : ℤ} {m n : ℕ} (hle : a ≤ i)
    (hge : i + (n : ℤ) ≤ a + (m : ℤ)) :
    InfiniteWord.biSlice x i n <:+: InfiniteWord.biSlice x a m := by
  let d : ℕ := (i - a).toNat
  let r : ℕ := m - (d + n)
  have hd : a + (d : ℤ) = i := by omega
  refine ⟨InfiniteWord.biSlice x a d, InfiniteWord.biSlice x (i + (n : ℤ)) r, ?_⟩
  conv_rhs => rw [show m = d + n + r by omega]
  rw [InfiniteWord.biSlice_add, InfiniteWord.biSlice_add, hd, Nat.cast_add, ← add_assoc, hd]

/-- Every slice of `chaconSeq` belongs to `chaconFactorSet`. -/
theorem biSlice_chaconSeq_mem_chaconFactorSet (i : ℤ) (m : ℕ) :
    InfiniteWord.biSlice chaconSeq i m ∈ chaconFactorSet := by
  set N : ℕ := i.natAbs + m + 1
  have hN : N + 1 ≤ (chaconWord N).length := add_one_le_chaconWord_length N
  have h1 : -((chaconWord N).length : ℤ) ≤ i := by omega
  have h2 : i + (m : ℤ) ≤
      -((chaconWord N).length : ℤ) + ((2 * (chaconWord N).length : ℕ) : ℤ) := by omega
  have hinfix : InfiniteWord.biSlice chaconSeq i m <:+: chaconWord N ++ chaconWord N := by
    rw [← biSlice_chaconSeq_centered N]
    exact biSlice_isInfix_of_bounds h1 h2
  exact ⟨N + 1, hinfix.trans (chaconWord_append_self_isPrefix_succ N).isInfix⟩

/-- The canonical configuration `chaconSeq` belongs to `chaconSubshift`. -/
theorem chaconSeq_mem_chaconSubshift : chaconSeq ∈ chaconSubshift :=
  biSlice_chaconSeq_mem_chaconFactorSet

/-- `chaconSubshift` is nonempty as a set of configurations. -/
theorem chaconSubshift_carrier_nonempty : (chaconSubshift : Set (ℤ → Bool)).Nonempty :=
  ⟨chaconSeq, chaconSeq_mem_chaconSubshift⟩

/-- `chaconSubshift` is nonempty as a subtype. -/
instance nonempty_chaconSubshift : Nonempty chaconSubshift :=
  chaconSubshift_carrier_nonempty.to_subtype

/-- The factor language of `chaconSeq` equals `chaconFactorSet`. -/
theorem biLanguage_chaconSeq : InfiniteWord.biLanguage chaconSeq = chaconFactorSet := by
  ext u; constructor
  · rintro ⟨i, hi⟩; rw [← hi]; exact biSlice_chaconSeq_mem_chaconFactorSet i u.length
  · rintro ⟨n, s, t, hst⟩
    have hslice := biSlice_chaconSeq_zero n
    have hlen : s.length + (u.length + t.length) = (chaconWord n).length := by
      have h := congrArg List.length hst; simpa [List.length_append, add_assoc] using h
    rw [← hst] at hslice
    refine ⟨(s.length : ℤ), ?_⟩
    have hdrop := congrArg (List.drop s.length) hslice
    rw [InfiniteWord.biSlice_drop, zero_add, List.append_assoc,
      List.drop_append_of_le_length le_rfl, List.drop_length, List.nil_append] at hdrop
    have htake := congrArg (List.take u.length) hdrop
    rwa [InfiniteWord.biSlice_take,
      Nat.min_eq_left (by simp only [List.length_append]; omega),
      List.take_append_of_le_length le_rfl, List.take_length] at htake

/-- `chaconSubshift` coincides with the closed shift-orbit hull `Subshift.hull {chaconSeq}`. -/
theorem chaconSubshift_eq_hull_chaconSeq :
    chaconSubshift = Subshift.hull ({chaconSeq} : Set (ℤ → Bool)) := by
  ext x
  rw [mem_chaconSubshift_iff, mem_hull_singleton_iff_biLanguage_subset, biLanguage_chaconSeq]
  exact ⟨fun hx u ⟨i, hi⟩ ↦ hi ▸ hx i u.length,
    fun hx i m ↦ hx ⟨i, by rw [InfiniteWord.length_biSlice]⟩⟩

/-- Factor language of `chaconSubshift`: `chaconSubshift.biLanguage = chaconFactorSet`. -/
@[simp]
theorem biLanguage_chaconSubshift : chaconSubshift.biLanguage = chaconFactorSet := by
  rw [chaconSubshift_eq_hull_chaconSeq, Subshift.biLanguage_hull_singleton, biLanguage_chaconSeq]

/-- Length-`n` factor language of `chaconSubshift`. -/
theorem biLanguageOfLength_chaconSubshift (n : ℕ) :
    chaconSubshift.biLanguageOfLength n = {u ∈ chaconFactorSet | u.length = n} := by
  ext u; constructor
  · intro hu
    have hlen := Subshift.length_eq_of_mem_biLanguageOfLength hu
    have hu' : u ∈ chaconSubshift.biLanguageOfLength u.length := hlen ▸ hu
    have hmem : u ∈ chaconSubshift.biLanguage :=
      Subshift.mem_biLanguage_iff_mem_biLanguageOfLength.mpr hu'
    rw [biLanguage_chaconSubshift] at hmem
    exact ⟨hmem, hlen⟩
  · rintro ⟨hu, rfl⟩
    rw [← biLanguage_chaconSubshift] at hu
    exact Subshift.mem_biLanguage_iff_mem_biLanguageOfLength.mp hu

private lemma isInfix_of_length_le_flatten {m : ℕ} {L : List (List Bool)}
    (hL : ∀ w ∈ L, w = chaconWord m ∨ w = chaconWord m ++ [true]) {v : List Bool}
    (hv_sub : v <:+: L.flatten) (hv_len : 2 * (chaconWord m).length + 2 ≤ v.length) :
    chaconWord m <:+: v := by
  induction L generalizing v with
  | nil =>
    rcases hv_sub with ⟨s, t, hst⟩
    have hl := congrArg List.length hst
    simp only [List.length_append, List.flatten_nil, List.length_nil] at hl
    have := chaconWord_length_pos m; omega
  | cons w rest ih =>
    have hw_len : w.length ≤ (chaconWord m).length + 1 := by
      rcases hL w List.mem_cons_self with rfl | rfl <;> simp
    rcases hv_sub with ⟨s, t, hst⟩
    rw [List.flatten_cons] at hst
    by_cases hs : w.length ≤ s.length
    · refine ih (fun u hu ↦ hL u (List.mem_cons_of_mem _ hu)) ⟨s.drop w.length, t, ?_⟩ hv_len
      have hd := congrArg (List.drop w.length) hst
      rwa [List.append_assoc, List.drop_append_of_le_length hs,
        List.drop_append_of_le_length le_rfl, List.drop_length, List.nil_append,
        ← List.append_assoc] at hd
    · push Not at hs
      let p : List Bool := w.drop s.length
      have hp_len : p.length = w.length - s.length := List.length_drop
      have hrest_ne : rest ≠ [] := by
        rintro rfl; have hl := congrArg List.length hst
        simp only [List.flatten_nil, List.append_nil, List.length_append] at hl; omega
      rcases rest with _ | ⟨w₂, rest'⟩
      · exact (hrest_ne rfl).elim
      · have hw₂_pref : chaconWord m <+: w₂ := by
          rcases hL w₂ (List.mem_cons_of_mem _ List.mem_cons_self) with rfl | rfl
          · exact List.prefix_refl _
          · exact List.prefix_append _ _
        obtain ⟨q, hq⟩ := hw₂_pref
        have hst' : s ++ (v ++ t) = s ++ (p ++ chaconWord m ++ (q ++ rest'.flatten)) := by
          have hw_eq : s ++ p = w := by
            have htake : w.take s.length = s := by
              have ht := congrArg (List.take s.length) hst
              rw [List.append_assoc, List.take_append_of_le_length le_rfl, List.take_length,
                List.take_append_of_le_length hs.le] at ht
              exact ht.symm
            simpa [p, htake] using List.take_append_drop s.length w
          calc
            s ++ (v ++ t) = s ++ v ++ t := (List.append_assoc _ _ _).symm
            _ = w ++ (w₂ :: rest').flatten := hst
            _ = (s ++ p) ++ (chaconWord m ++ q ++ rest'.flatten) := by
              rw [hw_eq, List.flatten_cons, hq]
            _ = s ++ (p ++ chaconWord m ++ (q ++ rest'.flatten)) := by simp [List.append_assoc]
        have hvt : v ++ t = p ++ chaconWord m ++ (q ++ rest'.flatten) :=
          List.append_cancel_left hst'
        have hv_take : (p ++ chaconWord m).length ≤ v.length := by rw [List.length_append]; omega
        have hpref := congrArg (List.take (p ++ chaconWord m).length) hvt
        rw [List.take_append_of_le_length hv_take, List.take_append_of_le_length le_rfl,
          List.take_length] at hpref
        exact ⟨p, v.drop (p ++ chaconWord m).length, by
          conv_rhs => rw [← List.take_append_drop (p ++ chaconWord m).length v, hpref]⟩

/-- Every factor `v ∈ chaconFactorSet` of length `≥ 2 * (chaconWord m).length + 2` contains
`chaconWord m` as an infix. -/
theorem chaconWord_isInfix_of_mem_chaconFactorSet {m : ℕ} {v : List Bool}
    (hv : v ∈ chaconFactorSet) (hlen : 2 * (chaconWord m).length + 2 ≤ v.length) :
    chaconWord m <:+: v := by
  rcases hv with ⟨n, hvn⟩
  have hv_max : v <:+: chaconWord (max m n) :=
    hvn.trans (chaconWord_isPrefix_of_le (le_max_right m n)).isInfix
  have hmk : m + (max m n - m) = max m n := Nat.add_sub_of_le (le_max_left m n)
  rw [← hmk, ← flatten_chaconFullTiles] at hv_max
  exact isInfix_of_length_le_flatten (fun _ hw ↦ mem_chaconFullTiles_cases hw) hv_max hlen

/-- **Minimality of the Chacón subshift.** `chaconSubshift` is minimal under the unit forward shift
`chaconSubshift.restrictShift 1`. -/
theorem isMinimalSubset_chaconSubshift :
    IsMinimalSubset (chaconSubshift.restrictShift 1) Set.univ := by
  rw [Subshift.isMinimalSubset_restrictShift_iff_forall_exists_infix]
  refine ⟨chaconSubshift_carrier_nonempty, ?_⟩
  intro u hu
  rw [biLanguage_chaconSubshift, mem_chaconFactorSet_iff] at hu
  rcases hu with ⟨m, hum⟩
  refine ⟨2 * (chaconWord m).length + 2, fun v hv ↦ ?_⟩
  rw [biLanguageOfLength_chaconSubshift] at hv
  exact hum.trans (chaconWord_isInfix_of_mem_chaconFactorSet hv.1 hv.2.ge)

/-- `[true, true]` never occurs in any configuration `x ∈ chaconSubshift`: if `x k = true`, then
`x (k + 1) = false`. -/
theorem eq_false_succ_of_eq_true_mem_chaconSubshift {x : ℤ → Bool} (hx : x ∈ chaconSubshift)
    {k : ℤ} (hk : x k = true) : x (k + 1) = false := by
  by_contra hne
  have hk1 : x (k + 1) = true := by revert hne; cases x (k + 1) <;> simp
  have hslice : InfiniteWord.biSlice x k 2 = [true, true] := by
    refine List.ext_getElem (by simp) fun j hj _ ↦ ?_
    rw [InfiniteWord.length_biSlice] at hj
    interval_cases j <;> simp [hk, hk1]
  obtain ⟨n, hn⟩ := (mem_chaconSubshift_iff.mp hx) k 2
  rw [hslice] at hn
  exact not_true_true_isInfix_chaconWord n hn

end SubshiftAndMinimality

/-! ### 3. Aperiodicity and Infiniteness -/

section Aperiodicity

/-- `chaconSeq` has no positive shift period: for every `p > 0`, `shift p chaconSeq ≠ chaconSeq`. -/
theorem not_periodic_chaconSeq {p : ℕ} (hp : 0 < p) :
    shift (p : ℤ) chaconSeq ≠ chaconSeq := by
  intro hper
  have hper_at : ∀ z : ℤ, chaconSeq (z + (p : ℤ)) = chaconSeq z := fun z ↦ by
    have h := congrFun hper z; rwa [shift_apply, add_comm] at h
  let n : ℕ := p + 1
  let h : ℕ := (chaconWord n).length
  have h_gt_p : p < h := by
    have := add_one_le_chaconWord_length n; dsimp [h, n] at *; omega
  have hh1 : (chaconWord (n + 1)).length = 3 * h + 1 := chaconWord_length_succ n
  have hh2 : (chaconWord (n + 2)).length = 3 * (3 * h + 1) + 1 := by
    rw [chaconWord_length_succ, hh1]
  have hspacer : chaconSeq ((2 * h : ℕ) : ℤ) = true := by
    rw [chaconSeq_natCast_eq (n := n + 1) (by omega)]
    have hlen12 : (chaconWord n ++ chaconWord n).length = 2 * h := by
      simp [List.length_append, h]; omega
    have hlen12t : (chaconWord n ++ chaconWord n ++ [true]).length = 2 * h + 1 := by
      simp [List.length_append, h]; omega
    have h1 : (chaconWord n ++ chaconWord n ++ [true] ++ chaconWord n)[2 * h]'(by
        simp [List.length_append, h]; omega) = true := by
      rw [List.getElem_append_left (by rw [hlen12t]; omega),
        List.getElem_append_right (by rw [hlen12])]
      simp [hlen12]
    exact h1
  have hcopy2 : (chaconWord n)[h - p]'(by omega) = true := by
    have hidx : ((h + (h - p) : ℕ) : ℤ) + (p : ℤ) = ((2 * h : ℕ) : ℤ) := by omega
    have hseq : chaconSeq ((h + (h - p) : ℕ) : ℤ) = true := by
      rw [← hper_at, hidx, hspacer]
    rw [chaconSeq_natCast_eq (n := n + 1) (by omega)] at hseq
    have hlen12 : (chaconWord n ++ chaconWord n).length = 2 * h := by
      simp [List.length_append, h]; omega
    have hlen12t : (chaconWord n ++ chaconWord n ++ [true]).length = 2 * h + 1 := by
      simp [List.length_append, h]; omega
    have h1 : (chaconWord n ++ chaconWord n ++ [true] ++ chaconWord n)[h + (h - p)]'(by
        simp [List.length_append, h]; omega) = (chaconWord n)[h - p]'(by omega) := by
      rw [List.getElem_append_left (by rw [hlen12t]; omega),
        List.getElem_append_left (by rw [hlen12]; omega),
        List.getElem_append_right (by change h ≤ h + (h - p); omega)]
      congr 1
      change h + (h - p) - h = h - p
      omega
    exact h1.symm.trans hseq
  have hcopy3 : chaconSeq ((2 * h + 1 + (h - p) : ℕ) : ℤ) = true := by
    rw [chaconSeq_natCast_eq (n := n + 1) (by omega)]
    have hlenL : (chaconWord n ++ chaconWord n ++ [true]).length = 2 * h + 1 := by
      simp [List.length_append, h]; omega
    have h1 : (chaconWord n ++ chaconWord n ++ [true] ++ chaconWord n)[2 * h + 1 + (h - p)]'(by
        simp [List.length_append, h]; omega) = (chaconWord n)[h - p]'(by omega) := by
      rw [List.getElem_append_right (by rw [hlenL]; omega)]
      congr 1; rw [hlenL]; omega
    exact h1.trans hcopy2
  have htrue_at_3h1 : chaconSeq ((3 * h + 1 : ℕ) : ℤ) = true := by
    have hidx : ((2 * h + 1 + (h - p) : ℕ) : ℤ) + (p : ℤ) = ((3 * h + 1 : ℕ) : ℤ) := by omega
    rw [← hidx, hper_at]; exact hcopy3
  have hfalse_at_3h1 : chaconSeq ((3 * h + 1 : ℕ) : ℤ) = false := by
    rw [chaconSeq_natCast_eq (n := n + 2) (by omega)]
    have hlenA : (chaconWord (n + 1) ++ chaconWord (n + 1)).length = 2 * (3 * h + 1) := by
      rw [List.length_append, hh1]; omega
    have hlenB : (chaconWord (n + 1) ++ chaconWord (n + 1) ++ [true]).length =
        2 * (3 * h + 1) + 1 := by rw [List.length_append, hlenA]; rfl
    have h1 : (chaconWord (n + 1) ++ chaconWord (n + 1) ++ [true] ++
        chaconWord (n + 1))[3 * h + 1]'(by rw [List.length_append, hlenB, hh1]; omega) =
        (chaconWord (n + 1))[0]'(chaconWord_length_pos (n + 1)) := by
      rw [List.getElem_append_left (by rw [hlenB]; omega),
        List.getElem_append_left (by rw [hlenA]; omega),
        List.getElem_append_right (by rw [hh1])]
      congr 1
      rw [hh1, Nat.sub_self]
    exact h1.trans (getElem_chaconWord_zero (n + 1))
  exact Bool.false_ne_true (hfalse_at_3h1.symm.trans htrue_at_3h1)

/-- **Aperiodicity of the Chacón subshift.** No configuration `x ∈ chaconSubshift` is periodic under
any positive iterate of `chaconSubshift.restrictShift 1`. -/
theorem aperiodic_chaconSubshift (x : chaconSubshift) {p : ℕ} (hp : 0 < p) :
    (chaconSubshift.restrictShift 1)^[p] x ≠ x := by
  intro hfix
  let P : Set (ℤ → Bool) := {z : ℤ → Bool | shift (p : ℤ) z = z}
  have hP_closed : IsClosed P := by
    have hEq : P = ⋂ k : ℤ, {z : ℤ → Bool | z ((p : ℤ) + k) = z k} := by
      ext z; simp [P, funext_iff, shift_apply]
    rw [hEq]
    exact isClosed_iInter fun k ↦ isClosed_eq (continuous_apply _) (continuous_apply _)
  let Y : Subshift Bool ℤ :=
    { carrier := (chaconSubshift : Set (ℤ → Bool)) ∩ P
      isClosed := chaconSubshift.isClosed.inter hP_closed
      mapsTo := fun s z hz ↦ ⟨chaconSubshift.mapsTo s hz.1, by
        ext k; change z (s + ((p : ℤ) + k)) = z (s + k)
        rw [show s + ((p : ℤ) + k) = (p : ℤ) + (s + k) by ring]
        exact congrFun hz.2 (s + k)⟩ }
  have hxP : x.val ∈ P := by
    have hval := congrArg Subtype.val hfix; rwa [Subshift.coe_restrictShift_iterate] at hval
  have hY_eq : Y = chaconSubshift :=
    ((Subshift.isMinimalSubset_restrictShift_iff_forall_subshift chaconSubshift).mp
      isMinimalSubset_chaconSubshift).2 Y ⟨x.val, x.property, hxP⟩ (fun _ hz ↦ hz.1)
  have hseqY : chaconSeq ∈ Y := hY_eq.symm ▸ chaconSeq_mem_chaconSubshift
  exact not_periodic_chaconSeq hp hseqY.2

/-- **Infiniteness of the Chacón subshift.** Because `chaconSubshift` is nonempty and has no
periodic points, its underlying type is infinite. -/
instance infinite_chaconSubshift : Infinite chaconSubshift := by
  let x₀ : chaconSubshift := ⟨chaconSeq, chaconSeq_mem_chaconSubshift⟩
  refine Infinite.of_injective (fun k : ℕ ↦ (chaconSubshift.restrictShift 1)^[k] x₀) ?_
  intro a b hab
  dsimp only at hab
  rcases lt_trichotomy a b with hlt | rfl | hgt
  · exfalso
    have hba : (b - a) + a = b := Nat.sub_add_cancel hlt.le
    rw [← hba, Function.iterate_add_apply] at hab
    exact aperiodic_chaconSubshift _ (Nat.sub_pos_of_lt hlt) hab.symm
  · rfl
  · exfalso
    have hab' : (a - b) + b = a := Nat.sub_add_cancel hgt.le
    rw [← hab', Function.iterate_add_apply] at hab
    exact aperiodic_chaconSubshift _ (Nat.sub_pos_of_lt hgt) hab

end Aperiodicity

/-! ### 4. Tile Decompositions, Linear Factor Complexity, and Zero Entropy -/

section ComplexityAndEntropy

private lemma prefix_tile_decomp {m : ℕ} :
    ∀ {R : List (List Bool)},
      (∀ z ∈ R, z = chaconWord m ∨ z = chaconWord m ++ [true]) →
      ∀ {y : List Bool}, y <+: R.flatten →
      ∃ (M : List (List Bool)) (q : List Bool),
        (∀ z ∈ M, z = chaconWord m ∨ z = chaconWord m ++ [true]) ∧
        y = M.flatten ++ q ∧ q.length ≤ (chaconWord m).length + 1
  | [], _, y, ⟨r, hr⟩ => by
    simp only [List.flatten_nil, List.append_eq_nil_iff] at hr
    rcases hr with ⟨rfl, rfl⟩
    exact ⟨[], [], fun _ h ↦ False.elim (List.not_mem_nil h), rfl, by simp⟩
  | u₀ :: R', hR, y, ⟨r, hr⟩ => by
    rw [List.flatten_cons] at hr
    have hu₀_le : u₀.length ≤ (chaconWord m).length + 1 := by
      rcases hR u₀ List.mem_cons_self with rfl | rfl <;> simp
    by_cases hy : u₀.length ≤ y.length
    · have hy_drop : y.drop u₀.length <+: R'.flatten := ⟨r, by
        have hd := congrArg (List.drop u₀.length) hr
        rwa [List.drop_append_of_le_length hy, List.drop_append_of_le_length le_rfl,
          List.drop_length, List.nil_append] at hd⟩
      obtain ⟨M', q, hM', hyeq, hq⟩ :=
        prefix_tile_decomp (fun z hz ↦ hR z (List.mem_cons_of_mem _ hz)) hy_drop
      have hy_full : y = u₀ ++ y.drop u₀.length := by
        have htake : y.take u₀.length = u₀ := by
          have ht := congrArg (List.take u₀.length) hr
          rwa [List.take_append_of_le_length hy, List.take_append_of_le_length le_rfl,
            List.take_length] at ht
        simpa [htake] using (List.take_append_drop u₀.length y).symm
      refine ⟨u₀ :: M', q, ?_, ?_, hq⟩
      · intro z hz
        rcases List.mem_cons.mp hz with rfl | hz'
        · exact hR z List.mem_cons_self
        · exact hM' z hz'
      · rw [hy_full, hyeq, List.flatten_cons, List.append_assoc]
    · exact ⟨[], y, fun _ h ↦ False.elim (List.not_mem_nil h), by simp, by omega⟩

/-- Every infix `v <:+: L.flatten` of a list `L` of level-`m` tiles decomposes as
`v = p ++ M.flatten ++ q` with `M` a list of level-`m` tiles and boundary remainders `p, q` of
length `≤ (chaconWord m).length + 1`. -/
theorem infix_tile_decomp {m : ℕ} :
    ∀ {L : List (List Bool)},
      (∀ z ∈ L, z = chaconWord m ∨ z = chaconWord m ++ [true]) →
      ∀ {v : List Bool}, v <:+: L.flatten →
      ∃ (p : List Bool) (M : List (List Bool)) (q : List Bool),
        (∀ z ∈ M, z = chaconWord m ∨ z = chaconWord m ++ [true]) ∧
        v = p ++ M.flatten ++ q ∧
        p.length ≤ (chaconWord m).length + 1 ∧
        q.length ≤ (chaconWord m).length + 1
  | [], _, v, ⟨s, t, hst⟩ => by
    have hl := congrArg List.length hst
    simp only [List.length_append, List.flatten_nil, List.length_nil] at hl
    have hv : v = [] := List.eq_nil_of_length_eq_zero (by omega)
    subst hv
    exact ⟨[], [], [], fun _ h ↦ False.elim (List.not_mem_nil h), rfl, by simp, by simp⟩
  | w :: rest, hL, v, ⟨s, t, hst⟩ => by
    rw [List.flatten_cons] at hst
    by_cases hs : w.length ≤ s.length
    · refine infix_tile_decomp (fun z hz ↦ hL z (List.mem_cons_of_mem _ hz))
        ⟨s.drop w.length, t, ?_⟩
      have hd := congrArg (List.drop w.length) hst
      rwa [List.append_assoc, List.drop_append_of_le_length hs,
        List.drop_append_of_le_length le_rfl, List.drop_length, List.nil_append,
        ← List.append_assoc] at hd
    · push Not at hs
      let p : List Bool := w.drop s.length
      have hp_le : p.length ≤ (chaconWord m).length + 1 := by
        rw [List.length_drop]
        rcases hL w List.mem_cons_self with rfl | rfl
        · exact Nat.le_succ_of_le (Nat.sub_le _ _)
        · simp
      have hsp : s ++ p = w := by
        have htake : w.take s.length = s := by
          have ht := congrArg (List.take s.length) hst
          rw [List.append_assoc, List.take_append_of_le_length le_rfl, List.take_length,
            List.take_append_of_le_length hs.le] at ht
          exact ht.symm
        simpa [p, htake] using List.take_append_drop s.length w
      have hvt : v ++ t = p ++ rest.flatten := by
        have hst' : s ++ (v ++ t) = s ++ (p ++ rest.flatten) := by
          calc
            s ++ (v ++ t) = s ++ v ++ t := (List.append_assoc _ _ _).symm
            _ = w ++ rest.flatten := hst
            _ = (s ++ p) ++ rest.flatten := by rw [hsp]
            _ = s ++ (p ++ rest.flatten) := List.append_assoc _ _ _
        exact List.append_cancel_left hst'
      by_cases hv_p : v.length ≤ p.length
      · exact ⟨v, [], [], fun _ h ↦ False.elim (List.not_mem_nil h), by simp,
          hv_p.trans hp_le, by simp⟩
      · push Not at hv_p
        have hv_split : v = p ++ v.drop p.length := by
          have htake : v.take p.length = p := by
            have ht := congrArg (List.take p.length) hvt
            rwa [List.take_append_of_le_length hv_p.le, List.take_append_of_le_length le_rfl,
              List.take_length] at ht
          simpa [htake] using (List.take_append_drop p.length v).symm
        have hv'_pref : v.drop p.length <+: rest.flatten := ⟨t, by
          have hd := congrArg (List.drop p.length) hvt
          rwa [List.drop_append_of_le_length hv_p.le, List.drop_append_of_le_length le_rfl,
            List.drop_length, List.nil_append] at hd⟩
        obtain ⟨M, q, hM, hyeq, hq⟩ :=
          prefix_tile_decomp (fun z hz ↦ hL z (List.mem_cons_of_mem _ hz)) hv'_pref
        exact ⟨p, M, q, hM, by rw [hv_split, hyeq, List.append_assoc], hp_le, hq⟩

/-- **Linear factor complexity upper bound for the Chacón subshift.** For every `N : ℕ`,
`chaconSubshift.biComplexity N ≤ 4 * (6 * N + 3)`. -/
theorem biComplexity_chaconSubshift_le (N : ℕ) :
    chaconSubshift.biComplexity N ≤ 4 * (6 * N + 3) := by
  rcases Nat.eq_zero_or_pos N with rfl | hN
  · rw [Subshift.biComplexity_zero chaconSubshift_carrier_nonempty]; omega
  · have hex_m : ∃ m : ℕ, N ≤ (chaconWord m).length ∧ (chaconWord m).length ≤ 3 * N := by
      let S : Set ℕ := {m : ℕ | N ≤ (chaconWord m).length}
      have hS_ne : S.Nonempty := ⟨N, le_trans (Nat.le_succ N) (add_one_le_chaconWord_length N)⟩
      classical
      let m := Nat.find hS_ne
      have hm : N ≤ (chaconWord m).length := Nat.find_spec hS_ne
      rcases Nat.eq_zero_or_pos m with hm0 | hm_pos
      · refine ⟨m, hm, ?_⟩
        rw [hm0] at hm ⊢; simp only [chaconWord_zero, List.length_singleton] at hm ⊢; omega
      · obtain ⟨r, hr⟩ := Nat.exists_eq_succ_of_ne_zero hm_pos.ne'
        have hr_not : ¬ (N ≤ (chaconWord r).length) := Nat.find_min hS_ne (by omega)
        refine ⟨m, hm, ?_⟩; rw [hr, chaconWord_length_succ]; omega
    rcases hex_m with ⟨m, hm_ge, hm_le⟩
    let L : ℕ := 2 * ((chaconWord m).length + 1) + 1
    let pairWord : (Bool × Bool) → List Bool := fun p ↦
      (if p.1 then chaconWord m ++ [true] else chaconWord m) ++
        (if p.2 then chaconWord m ++ [true] else chaconWord m)
    let Φ : (Bool × Bool) × Fin L → List Bool := fun q ↦
      ((pairWord q.1).drop q.2.val).take N
    have hsub : chaconSubshift.biLanguageOfLength N ⊆ Set.range Φ := by
      intro u hu
      rw [biLanguageOfLength_chaconSubshift] at hu
      rcases hu with ⟨⟨n, hun⟩, hulen⟩
      let M : ℕ := max m n
      have hu_M : u <:+: (chaconFullTiles m (M - m)).flatten := by
        rw [flatten_chaconFullTiles, Nat.add_sub_of_le (le_max_left m n)]
        exact hun.trans (chaconWord_isPrefix_of_le (le_max_right m n)).isInfix
      have htwo : ∃ a b : Bool, u <:+: pairWord (a, b) := by
        suffices ∀ (T : List (List Bool)),
            (∀ w ∈ T, w = chaconWord m ∨ w = chaconWord m ++ [true]) →
            u <:+: T.flatten → ∃ a b : Bool, u <:+: pairWord (a, b) from
          this _ (fun _ hw ↦ mem_chaconFullTiles_cases hw) hu_M
        intro T hT huT
        induction T with
        | nil =>
          rcases huT with ⟨s, t, hst⟩
          have hl := congrArg List.length hst
          simp only [List.length_append, List.flatten_nil, List.length_nil] at hl
          have hu_nil : u = [] := List.eq_nil_of_length_eq_zero (by omega)
          exact ⟨false, false, hu_nil ▸ List.nil_infix⟩
        | cons w rest ih =>
          rcases huT with ⟨s, t, hst⟩
          rw [List.flatten_cons] at hst
          by_cases hs : w.length ≤ s.length
          · refine ih (fun z hz ↦ hT z (List.mem_cons_of_mem _ hz)) ⟨s.drop w.length, t, ?_⟩
            have hd := congrArg (List.drop w.length) hst
            rwa [List.append_assoc, List.drop_append_of_le_length hs,
              List.drop_append_of_le_length le_rfl, List.drop_length, List.nil_append,
              ← List.append_assoc] at hd
          · push Not at hs
            obtain ⟨a, rfl⟩ : ∃ a : Bool, w = if a then chaconWord m ++ [true] else chaconWord m :=
              (hT w List.mem_cons_self).elim (⟨false, ·⟩) (⟨true, ·⟩)
            rcases rest with _ | ⟨w₂, rest'⟩
            · simp only [List.flatten_nil, List.append_nil] at hst
              exact ⟨a, false, s, t ++ chaconWord m, by simp [pairWord, ← List.append_assoc, hst]⟩
            · obtain ⟨b, rfl⟩ :
                  ∃ b : Bool, w₂ = if b then chaconWord m ++ [true] else chaconWord m :=
                (hT w₂ (List.mem_cons_of_mem _ List.mem_cons_self)).elim (⟨false, ·⟩) (⟨true, ·⟩)
              have hsu_le : (s ++ u).length ≤ (pairWord (a, b)).length := by
                have hw₂_ge : (chaconWord m).length ≤
                    (if b then chaconWord m ++ [true] else chaconWord m).length := by
                  cases b <;> simp
                dsimp [pairWord]; simp only [List.length_append]; omega
              have htake := congrArg (List.take (s ++ u).length) hst
              rw [List.take_append_of_le_length le_rfl, List.take_length, List.flatten_cons,
                ← List.append_assoc, List.take_append_of_le_length hsu_le] at htake
              refine ⟨a, b, s, (pairWord (a, b)).drop (s ++ u).length, ?_⟩
              dsimp [pairWord] at htake ⊢
              nth_rw 1 [htake]
              exact List.take_append_drop _ _
      obtain ⟨a, b, s, t, hst⟩ := htwo
      have hs_lt : s.length < L := by
        have hl := congrArg List.length hst
        have hpair_le : (pairWord (a, b)).length ≤ 2 * ((chaconWord m).length + 1) := by
          dsimp [pairWord]; cases a <;> cases b <;> simp <;> omega
        rw [List.length_append, List.length_append] at hl; dsimp [L]; omega
      refine ⟨((a, b), ⟨s.length, hs_lt⟩), ?_⟩
      dsimp [Φ]
      rw [← hst, List.append_assoc, List.drop_append_of_le_length le_rfl, List.drop_length,
        List.nil_append, ← hulen, List.take_append_of_le_length le_rfl, List.take_length]
    have hcard_range : (Set.range Φ).ncard ≤ 4 * L := by
      rw [← Set.image_univ]
      refine (Set.ncard_image_le (Set.toFinite _)).trans_eq ?_
      rw [Set.ncard_univ, Nat.card_eq_fintype_card]; simp [Fintype.card_prod]
    calc
      chaconSubshift.biComplexity N = (chaconSubshift.biLanguageOfLength N).ncard := rfl
      _ ≤ (Set.range Φ).ncard := Set.ncard_le_ncard hsub (Set.finite_range Φ)
      _ ≤ 4 * L := hcard_range
      _ ≤ 4 * (6 * N + 3) := by dsimp [L]; omega

private lemma ncard_twoSidedWordSet_chaconSubshift_eq (n : ℕ) :
    (twoSidedWordSet (chaconSubshift : Set (ℤ → Bool)) n).ncard =
      chaconSubshift.biComplexity n := by
  let f : (Fin n → Bool) → List Bool := List.ofFn
  have hinj : Function.Injective f := fun _ _ h ↦ List.ofFn_inj.mp h
  have himg : f '' twoSidedWordSet (chaconSubshift : Set (ℤ → Bool)) n =
      chaconSubshift.biLanguageOfLength n := by
    ext u
    simp only [Set.mem_image, mem_twoSidedWordSet_iff, Subshift.mem_biLanguageOfLength_iff_zero]
    constructor
    · rintro ⟨w, ⟨x, hx, hxw⟩, rfl⟩
      refine ⟨x, hx, List.ext_getElem (by simp [f]) fun k hk _ ↦ ?_⟩
      rw [InfiniteWord.length_biSlice] at hk
      rw [InfiniteWord.getElem_biSlice, zero_add]
      simpa [f] using hxw ⟨k, hk⟩
    · rintro ⟨x, hx, rfl⟩
      refine ⟨fun k ↦ x (k.val : ℤ), ⟨x, hx, fun _ ↦ rfl⟩,
        List.ext_getElem (by simp [f]) fun k hk _ ↦ by simp [f, InfiniteWord.getElem_biSlice]⟩
  rw [Subshift.biComplexity_def, ← himg, Set.ncard_image_of_injective _ hinj]

/-- **Zero topological entropy on `ℤ → Bool`.** The Bowen–Dinaburg topological entropy of
`twoSidedShift Bool` on `(chaconSubshift : Set (ℤ → Bool))` equals `0`. -/
theorem coverEntropy_twoSidedShift_chaconSubshift_eq_zero :
    coverEntropy ⇑(twoSidedShift Bool) (chaconSubshift : Set (ℤ → Bool)) = 0 := by
  have hinv : ⇑(twoSidedShift Bool) '' (chaconSubshift : Set (ℤ → Bool)) =
      (chaconSubshift : Set (ℤ → Bool)) := by
    ext x; constructor
    · rintro ⟨y, hy, rfl⟩; rw [coe_twoSidedShift_eq_fullShift]; exact chaconSubshift.mapsTo 1 hy
    · intro hx
      refine ⟨shift (-1 : ℤ) x, chaconSubshift.mapsTo (-1) hx, ?_⟩
      rw [coe_twoSidedShift_eq_fullShift]; ext k; simp [shift_apply]
  rw [coverEntropy_twoSidedShift_eq_expGrowthSup hinv]
  have hle : expGrowthSup
        (fun n ↦ ((twoSidedWordSet (chaconSubshift : Set (ℤ → Bool)) n).ncard : ℝ≥0∞)) ≤
      expGrowthSup (fun n : ℕ ↦ ((24 * n + 12 : ℕ) : ℝ≥0∞)) := by
    refine expGrowthSup_monotone fun n ↦ ?_
    rw [ncard_twoSidedWordSet_chaconSubshift_eq]
    exact Nat.cast_le.mpr (by have := biComplexity_chaconSubshift_le n; omega)
  have hpoly : expGrowthSup (fun n : ℕ ↦ ((24 * n + 12 : ℕ) : ℝ≥0∞)) ≤ 0 := by
    have hle_eps : ∀ ε : ℝ, 0 < ε →
        expGrowthSup (fun n : ℕ ↦ ((24 * n + 12 : ℕ) : ℝ≥0∞)) ≤ (ε : EReal) := by
      intro ε hε
      have hexp_pos : (0 : ℝ) < Real.exp ε := Real.exp_pos ε
      have hlt1 : (Real.exp ε)⁻¹ < 1 := inv_lt_one_of_one_lt₀ (Real.one_lt_exp_iff.mpr hε)
      have hlim : Tendsto (fun n : ℕ ↦ (24 * (n : ℝ) + 12) * ((Real.exp ε)⁻¹) ^ n)
          atTop (𝓝 0) := by
        have h1 : Tendsto (fun n : ℕ ↦ (n : ℝ) * ((Real.exp ε)⁻¹) ^ n) atTop (𝓝 0) := by
          simpa using tendsto_pow_const_mul_const_pow_of_lt_one 1 (inv_nonneg.mpr hexp_pos.le) hlt1
        have h2 : Tendsto (fun n : ℕ ↦ ((Real.exp ε)⁻¹) ^ n) atTop (𝓝 0) :=
          _root_.tendsto_pow_atTop_nhds_zero_of_lt_one (inv_nonneg.mpr hexp_pos.le) hlt1
        simpa [add_mul, mul_assoc] using (h1.const_mul 24).add (h2.const_mul 12)
      have hev : ∀ᶠ n : ℕ in atTop, ((24 * n + 12 : ℕ) : ℝ≥0∞) ≤
          (ENNReal.ofReal (Real.exp ε)) ^ n := by
        filter_upwards [hlim.eventually (gt_mem_nhds zero_lt_one)] with n hn
        have hreal : 24 * (n : ℝ) + 12 ≤ (Real.exp ε) ^ n := by
          have hmul := mul_le_mul_of_nonneg_right hn.le (pow_nonneg hexp_pos.le n)
          rwa [mul_assoc, ← mul_pow, inv_mul_cancel₀ hexp_pos.ne', one_pow, mul_one,
            one_mul] at hmul
        calc
          ((24 * n + 12 : ℕ) : ℝ≥0∞)
              = ENNReal.ofReal (24 * (n : ℝ) + 12) := by
                rw [← ENNReal.ofReal_natCast]; push_cast; rfl
          _ ≤ ENNReal.ofReal ((Real.exp ε) ^ n) := ENNReal.ofReal_le_ofReal hreal
          _ = (ENNReal.ofReal (Real.exp ε)) ^ n := ENNReal.ofReal_pow hexp_pos.le n
      refine (expGrowthSup_eventually_monotone hev).trans ?_
      rw [expGrowthSup_pow, ENNReal.log_ofReal_of_pos hexp_pos, Real.log_exp]
    by_contra hgt
    push Not at hgt
    set g := expGrowthSup (fun n : ℕ ↦ ((24 * n + 12 : ℕ) : ℝ≥0∞))
    rcases eq_or_ne g ⊤ with htop | hne_top
    · have h1 := hle_eps 1 zero_lt_one
      rw [htop] at h1
      exact EReal.coe_ne_top (1 : ℝ) (top_le_iff.mp h1)
    · have hne_bot : g ≠ ⊥ := ne_of_gt (lt_of_le_of_lt bot_le hgt)
      set r : ℝ := g.toReal
      have hg_eq : (r : EReal) = g := EReal.coe_toReal hne_top hne_bot
      have hr_pos : 0 < r := by
        have hlt : ((0 : ℝ) : EReal) < (r : EReal) := by rwa [hg_eq]
        exact EReal.coe_lt_coe_iff.mp hlt
      have hhalf : (r : EReal) ≤ ((r / 2 : ℝ) : EReal) := by
        rw [hg_eq]; exact hle_eps (r / 2) (half_pos hr_pos)
      have hhalf_real : r ≤ r / 2 := EReal.coe_le_coe_iff.mp hhalf
      linarith
  have hnonneg : (0 : EReal) ≤ expGrowthSup
      (fun n ↦ ((twoSidedWordSet (chaconSubshift : Set (ℤ → Bool)) n).ncard : ℝ≥0∞)) := by
    rw [← expGrowthSup_const one_ne_zero ENNReal.one_ne_top]
    refine expGrowthSup_monotone fun n ↦ ?_
    have hne : (twoSidedWordSet (chaconSubshift : Set (ℤ → Bool)) n).Nonempty :=
      ⟨fun k ↦ chaconSeq (k.val : ℤ), chaconSeq, chaconSeq_mem_chaconSubshift, fun _ ↦ rfl⟩
    exact_mod_cast hne.ncard_pos
  exact le_antisymm (hle.trans hpoly) hnonneg

/-- **Zero topological entropy of the Chacón subshift.** The Bowen–Dinaburg topological entropy of
the restricted shift `chaconSubshift.restrictShift 1` on `Set.univ` equals `0`. -/
theorem coverEntropy_chaconSubshift_eq_zero :
    coverEntropy (chaconSubshift.restrictShift 1) Set.univ = 0 := by
  have hconj : Function.Semiconj (Subtype.val : chaconSubshift → (ℤ → Bool))
      (chaconSubshift.restrictShift 1) ⇑(twoSidedShift Bool) := by
    intro x; rw [Subshift.coe_restrictShift, coe_twoSidedShift_eq_fullShift]
  have heq := coverEntropy_image_of_comap (inferInstance : UniformSpace (ℤ → Bool)) hconj Set.univ
  rw [Subtype.coe_image_univ, coverEntropy_twoSidedShift_chaconSubshift_eq_zero] at heq
  exact heq.symm

end ComplexityAndEntropy

/-! ### 5. Uniform Word Frequencies, Unique Ergodicity, and Strict Ergodicity -/

section UniqueErgodicity

private lemma abs_le_of_sum_eq {x a b B₁ B₂ : ℝ} (heq : x = a + b) (ha : |a| ≤ B₁)
    (hb : |b| ≤ B₂) : |x| ≤ B₁ + B₂ :=
  heq ▸ (abs_add_le a b).trans (add_le_add ha hb)

private lemma abs_le_of_sum3_eq {x a b c B₁ B₂ B₃ : ℝ} (heq : x = a + b + c) (ha : |a| ≤ B₁)
    (hb : |b| ≤ B₂) (hc : |c| ≤ B₃) : |x| ≤ B₁ + B₂ + B₃ :=
  abs_le_of_sum_eq heq (abs_le_of_sum_eq rfl ha hb) hc

private lemma abs_occ_append_sub_le (u w₁ w₂ : List Bool) :
    |(InfiniteWord.wordOccurrenceCount u (w₁ ++ w₂) : ℝ) -
      ((InfiniteWord.wordOccurrenceCount u w₁ : ℝ) +
        (InfiniteWord.wordOccurrenceCount u w₂ : ℝ))| ≤ (u.length : ℝ) := by
  have hge : (InfiniteWord.wordOccurrenceCount u w₁ : ℝ) +
      (InfiniteWord.wordOccurrenceCount u w₂ : ℝ) ≤
      (InfiniteWord.wordOccurrenceCount u (w₁ ++ w₂) : ℝ) := by
    exact_mod_cast InfiniteWord.wordOccurrenceCount_append_ge u w₁ w₂
  have hle : (InfiniteWord.wordOccurrenceCount u (w₁ ++ w₂) : ℝ) ≤
      (InfiniteWord.wordOccurrenceCount u w₁ : ℝ) +
        (InfiniteWord.wordOccurrenceCount u w₂ : ℝ) + (u.length : ℝ) := by
    have h1 : InfiniteWord.wordOccurrenceCount u (w₁ ++ w₂) ≤
        InfiniteWord.wordOccurrenceCount u w₁ +
          InfiniteWord.wordOccurrenceCount u w₂ + u.length := by
      have := InfiniteWord.wordOccurrenceCount_append_le u w₁ w₂; omega
    exact_mod_cast h1
  rw [abs_of_nonneg (by linarith)]; linarith

private lemma abs_occ_sub_of_tile_list (u : List Bool) {m : ℕ} :
    ∀ {M : List (List Bool)},
      (∀ w ∈ M, w = chaconWord m ∨ w = chaconWord m ++ [true]) →
      |(InfiniteWord.wordOccurrenceCount u M.flatten : ℝ) -
        (M.length : ℝ) * (InfiniteWord.wordOccurrenceCount u (chaconWord m) : ℝ)| ≤
        (M.length : ℝ) * (2 * (u.length : ℝ) + 1)
  | [], _ => by simp
  | w :: rest, hM => by
    rw [List.flatten_cons, List.length_cons]
    have ih := abs_occ_sub_of_tile_list u fun z hz ↦ hM z (List.mem_cons_of_mem _ hz)
    have hw_diff :
        |(InfiniteWord.wordOccurrenceCount u w : ℝ) -
          (InfiniteWord.wordOccurrenceCount u (chaconWord m) : ℝ)| ≤ (u.length : ℝ) + 1 := by
      rcases hM w List.mem_cons_self with rfl | rfl
      · rw [sub_self, abs_zero]; positivity
      · have h2 : |(InfiniteWord.wordOccurrenceCount u [true] : ℝ)| ≤ 1 := by
          rw [abs_of_nonneg (Nat.cast_nonneg _)]
          exact_mod_cast InfiniteWord.wordOccurrenceCount_le_length u [true]
        exact abs_le_of_sum_eq (by ring) (abs_occ_append_sub_le u (chaconWord m) [true]) h2
    push_cast
    exact (abs_le_of_sum3_eq (by ring) (abs_occ_append_sub_le u w rest.flatten) hw_diff ih).trans
      (by linarith)

private lemma abs_len_sub_of_tile_list {m : ℕ} :
    ∀ {M : List (List Bool)},
      (∀ w ∈ M, w = chaconWord m ∨ w = chaconWord m ++ [true]) →
      |(M.flatten.length : ℝ) - (M.length : ℝ) * ((chaconWord m).length : ℝ)| ≤ (M.length : ℝ)
  | [], _ => by simp
  | w :: rest, hM => by
    rw [List.flatten_cons, List.length_append, List.length_cons]
    have ih := abs_len_sub_of_tile_list fun z hz ↦ hM z (List.mem_cons_of_mem _ hz)
    have hw : |(w.length : ℝ) - ((chaconWord m).length : ℝ)| ≤ 1 := by
      rcases hM w List.mem_cons_self with rfl | rfl <;> simp
    push_cast
    exact (abs_le_of_sum_eq (by ring) hw ih).trans (by linarith)

private lemma tile_list_length_ge {m : ℕ} :
    ∀ {T : List (List Bool)},
      (∀ w ∈ T, w = chaconWord m ∨ w = chaconWord m ++ [true]) →
      T.length * (chaconWord m).length ≤ T.flatten.length
  | [], _ => by simp
  | w :: T', hT => by
    rw [List.flatten_cons, List.length_append, List.length_cons, Nat.add_one_mul]
    have ih := tile_list_length_ge fun z hz ↦ hT z (List.mem_cons_of_mem _ hz)
    have hw : (chaconWord m).length ≤ w.length := by
      rcases hT w List.mem_cons_self with rfl | rfl <;> simp
    omega

private lemma abs_wordFrequency_sub_chaconWord_le (u : List Bool) (m : ℕ) {v : List Bool}
    (hv : v ∈ chaconFactorSet) (hv_pos : 0 < v.length) :
    |InfiniteWord.wordFrequency u v -
        (InfiniteWord.wordOccurrenceCount u (chaconWord m) : ℝ) / ((chaconWord m).length : ℝ)| ≤
      (4 * ((chaconWord m).length + 1 : ℝ) + 2 * (u.length : ℝ)) / (v.length : ℝ) +
        (2 * (u.length : ℝ) + 2) / ((chaconWord m).length : ℝ) := by
  rcases hv with ⟨n, hvn⟩
  let K : ℕ := max m n
  have hvK : v <:+: (chaconFullTiles m (K - m)).flatten := by
    rw [flatten_chaconFullTiles, Nat.add_sub_of_le (le_max_left m n)]
    exact hvn.trans (chaconWord_isPrefix_of_le (le_max_right m n)).isInfix
  obtain ⟨p, M, q, hM, rfl, hp_le, hq_le⟩ :=
    infix_tile_decomp (fun _ hw ↦ mem_chaconFullTiles_cases hw) hvK
  set hm : ℝ := ((chaconWord m).length : ℝ)
  set N : ℝ := ((p ++ M.flatten ++ q).length : ℝ)
  have hm_pos : 0 < hm := Nat.cast_pos.mpr (chaconWord_length_pos m)
  have hN_pos : 0 < N := Nat.cast_pos.mpr hv_pos
  have hp_real : (p.length : ℝ) ≤ hm + 1 := by
    simpa [hm] using (Nat.cast_le.mpr hp_le : (p.length : ℝ) ≤ _)
  have hq_real : (q.length : ℝ) ≤ hm + 1 := by
    simpa [hm] using (Nat.cast_le.mpr hq_le : (q.length : ℝ) ≤ _)
  have hM_div : (M.length : ℝ) / N ≤ 1 / hm := by
    rw [div_le_div_iff₀ hN_pos hm_pos, one_mul]
    have hnat : M.length * (chaconWord m).length ≤ (p ++ M.flatten ++ q).length := by
      have := tile_list_length_ge hM; simp only [List.length_append]; omega
    dsimp [hm, N]; exact_mod_cast hnat
  have hocc_v_M :
      |(InfiniteWord.wordOccurrenceCount u (p ++ M.flatten ++ q) : ℝ) -
        (InfiniteWord.wordOccurrenceCount u M.flatten : ℝ)| ≤
      2 * (hm + 1) + 2 * (u.length : ℝ) := by
    have hpq : |(InfiniteWord.wordOccurrenceCount u p : ℝ) +
        (InfiniteWord.wordOccurrenceCount u q : ℝ)| ≤ 2 * (hm + 1) := by
      have hp_occ : (InfiniteWord.wordOccurrenceCount u p : ℝ) ≤ (p.length : ℝ) :=
        Nat.cast_le.mpr (InfiniteWord.wordOccurrenceCount_le_length u p)
      have hq_occ : (InfiniteWord.wordOccurrenceCount u q : ℝ) ≤ (q.length : ℝ) :=
        Nat.cast_le.mpr (InfiniteWord.wordOccurrenceCount_le_length u q)
      rw [abs_of_nonneg (by positivity)]; linarith
    exact (abs_le_of_sum3_eq (by ring) (abs_occ_append_sub_le u (p ++ M.flatten) q)
      (abs_occ_append_sub_le u p M.flatten) hpq).trans (by linarith)
  have hlen_N_M : |N - (M.length : ℝ) * hm| ≤ 2 * (hm + 1) + (M.length : ℝ) := by
    have hN_eq : N = (p.length : ℝ) + (M.flatten.length : ℝ) + (q.length : ℝ) := by
      dsimp [N]; simp only [List.length_append]; push_cast; ring
    have hpq_abs : |(p.length : ℝ) + (q.length : ℝ)| ≤ 2 * (hm + 1) := by
      rw [abs_of_nonneg (by positivity)]; linarith
    exact abs_le_of_sum_eq (by rw [hN_eq]; ring) hpq_abs (abs_len_sub_of_tile_list hM)
  set fm : ℝ := (InfiniteWord.wordOccurrenceCount u (chaconWord m) : ℝ) / hm
  have hfm_nonneg : 0 ≤ fm := div_nonneg (Nat.cast_nonneg _) hm_pos.le
  have hfm_le_one : fm ≤ 1 :=
    (div_le_one hm_pos).mpr
      (Nat.cast_le.mpr (InfiniteWord.wordOccurrenceCount_le_length u (chaconWord m)))
  have hnum :
      |(InfiniteWord.wordOccurrenceCount u (p ++ M.flatten ++ q) : ℝ) - N * fm| ≤
      (4 * (hm + 1) + 2 * (u.length : ℝ)) + (M.length : ℝ) * (2 * (u.length : ℝ) + 2) := by
    have hm_mul_fm : (M.length : ℝ) * (InfiniteWord.wordOccurrenceCount u (chaconWord m) : ℝ) =
        ((M.length : ℝ) * hm) * fm := by dsimp [fm]; field_simp
    have h3 : |((M.length : ℝ) * hm - N) * fm| ≤ 2 * (hm + 1) + (M.length : ℝ) := by
      rw [abs_mul, abs_sub_comm, abs_of_nonneg hfm_nonneg]
      exact (mul_le_mul_of_nonneg_left hfm_le_one (abs_nonneg _)).trans
        ((mul_one _).le.trans hlen_N_M)
    exact (abs_le_of_sum3_eq (by rw [hm_mul_fm]; ring) hocc_v_M
      (abs_occ_sub_of_tile_list u hM) h3).trans (by linarith)
  have hfreq_eq :
      InfiniteWord.wordFrequency u (p ++ M.flatten ++ q) - fm =
        ((InfiniteWord.wordOccurrenceCount u (p ++ M.flatten ++ q) : ℝ) - N * fm) / N := by
    rw [InfiniteWord.wordFrequency_def]
    change (InfiniteWord.wordOccurrenceCount u (p ++ M.flatten ++ q) : ℝ) / N - fm = _
    field_simp
  rw [hfreq_eq, abs_div, abs_of_pos hN_pos]
  calc
    |(InfiniteWord.wordOccurrenceCount u (p ++ M.flatten ++ q) : ℝ) - N * fm| / N
        ≤ ((4 * (hm + 1) + 2 * (u.length : ℝ)) +
            (M.length : ℝ) * (2 * (u.length : ℝ) + 2)) / N :=
          div_le_div_of_nonneg_right hnum hN_pos.le
    _ = (4 * (hm + 1) + 2 * (u.length : ℝ)) / N +
          ((M.length : ℝ) / N) * (2 * (u.length : ℝ) + 2) := by ring
    _ ≤ (4 * (hm + 1) + 2 * (u.length : ℝ)) / N +
          (1 / hm) * (2 * (u.length : ℝ) + 2) := by gcongr
    _ = (4 * (hm + 1) + 2 * (u.length : ℝ)) / N +
          (2 * (u.length : ℝ) + 2) / hm := by ring

/-- **Unique ergodicity of the Chacón subshift.** The restricted unit shift
`chaconSubshift.restrictShift 1` admits a unique invariant Borel probability measure. -/
theorem isUniquelyErgodic_chaconSubshift :
    IsUniquelyErgodic (chaconSubshift.restrictShift 1) := by
  rw [Subshift.isUniquelyErgodic_restrictShift_iff_forall_eps]
  intro u
  let seq : ℕ → ℝ := fun m ↦
    (InfiniteWord.wordOccurrenceCount u (chaconWord m) : ℝ) / ((chaconWord m).length : ℝ)
  let C : ℝ := 2 * (u.length : ℝ) + 2
  have hC_pos : 0 < C := by dsimp [C]; positivity
  have hseq_cauchy : CauchySeq seq := by
    rw [Metric.cauchySeq_iff]
    intro ε hε
    obtain ⟨m₀, hm₀⟩ := exists_nat_gt (8 * C / ε)
    have hm₀_div : C / ((m₀ + 1 : ℕ) : ℝ) < ε / 8 := by
      have hm₀_pos : (0 : ℝ) < ((m₀ + 1 : ℕ) : ℝ) := by positivity
      rw [div_lt_iff₀ hm₀_pos]
      have h1 := (div_lt_iff₀ hε).mp hm₀
      have h2 : (m₀ : ℝ) < ((m₀ + 1 : ℕ) : ℝ) := by push_cast; linarith
      nlinarith
    refine ⟨m₀, fun k hk m hm ↦ ?_⟩
    rw [Real.dist_eq]
    let B : ℝ := max (4 * ((chaconWord m).length + 1 : ℝ) + 2 * (u.length : ℝ))
      (4 * ((chaconWord k).length + 1 : ℝ) + 2 * (u.length : ℝ))
    obtain ⟨R, hR⟩ := exists_nat_gt (B / (ε / 8))
    have hR_pos : (0 : ℝ) < ((chaconWord R).length : ℝ) :=
      Nat.cast_pos.mpr (chaconWord_length_pos R)
    have hB_lt : B / ((chaconWord R).length : ℝ) < ε / 8 := by
      rw [div_lt_iff₀ hR_pos]
      have h1 := (div_lt_iff₀ (by positivity : 0 < ε / 8)).mp hR
      have hlenR : ((R + 1 : ℕ) : ℝ) ≤ ((chaconWord R).length : ℝ) :=
        Nat.cast_le.mpr (add_one_le_chaconWord_length R)
      have h2 : (R : ℝ) < ((chaconWord R).length : ℝ) := by push_cast at hlenR; linarith
      nlinarith
    have hR_m : (4 * ((chaconWord m).length + 1 : ℝ) + 2 * (u.length : ℝ)) /
        ((chaconWord R).length : ℝ) < ε / 8 :=
      (div_le_div_of_nonneg_right (le_max_left _ _) hR_pos.le).trans_lt hB_lt
    have hR_k : (4 * ((chaconWord k).length + 1 : ℝ) + 2 * (u.length : ℝ)) /
        ((chaconWord R).length : ℝ) < ε / 8 :=
      (div_le_div_of_nonneg_right (le_max_right _ _) hR_pos.le).trans_lt hB_lt
    have hb_m := abs_wordFrequency_sub_chaconWord_le u m ⟨R, List.infix_refl _⟩
      (chaconWord_length_pos R)
    have hb_k := abs_wordFrequency_sub_chaconWord_le u k ⟨R, List.infix_refl _⟩
      (chaconWord_length_pos R)
    have hC_m : C / ((chaconWord m).length : ℝ) < ε / 8 := by
      have hlen_m : ((m₀ + 1 : ℕ) : ℝ) ≤ ((chaconWord m).length : ℝ) :=
        Nat.cast_le.mpr ((Nat.add_le_add_right hm 1).trans (add_one_le_chaconWord_length m))
      exact (div_le_div_of_nonneg_left hC_pos.le (by positivity) hlen_m).trans_lt hm₀_div
    have hC_k : C / ((chaconWord k).length : ℝ) < ε / 8 := by
      have hlen_k : ((m₀ + 1 : ℕ) : ℝ) ≤ ((chaconWord k).length : ℝ) :=
        Nat.cast_le.mpr ((Nat.add_le_add_right hk 1).trans (add_one_le_chaconWord_length k))
      exact (div_le_div_of_nonneg_left hC_pos.le (by positivity) hlen_k).trans_lt hm₀_div
    have htri := abs_sub_le (seq k) (InfiniteWord.wordFrequency u (chaconWord R)) (seq m)
    have hsymm : |seq k - InfiniteWord.wordFrequency u (chaconWord R)| =
        |InfiniteWord.wordFrequency u (chaconWord R) - seq k| := abs_sub_comm _ _
    rw [hsymm] at htri
    dsimp [seq, C] at hb_m hb_k hC_m hC_k htri ⊢
    linarith
  obtain ⟨L, hL⟩ := cauchySeq_tendsto_of_complete hseq_cauchy
  refine ⟨L, fun ε hε ↦ ?_⟩
  obtain ⟨m₁, hm₁⟩ := Metric.tendsto_atTop.mp hL (ε / 3) (by positivity)
  obtain ⟨m₂, hm₂⟩ := exists_nat_gt (C / (ε / 3))
  let m : ℕ := max m₁ m₂
  have hm_L : |seq m - L| < ε / 3 := by simpa [Real.dist_eq] using hm₁ m (le_max_left _ _)
  have hm_C : C / ((chaconWord m).length : ℝ) < ε / 3 := by
    have h1 : m₂ + 1 ≤ (chaconWord m).length :=
      (Nat.add_le_add_right (le_max_right m₁ m₂) 1).trans (add_one_le_chaconWord_length m)
    have h2 : ((m₂ + 1 : ℕ) : ℝ) ≤ ((chaconWord m).length : ℝ) := Nat.cast_le.mpr h1
    have hlen_m : (m₂ : ℝ) < ((chaconWord m).length : ℝ) := by push_cast at h2; linarith
    have hm_pos : (0 : ℝ) < ((chaconWord m).length : ℝ) :=
      Nat.cast_pos.mpr (chaconWord_length_pos m)
    rw [div_lt_iff₀ hm_pos]
    have h3 := (div_lt_iff₀ (by positivity : 0 < ε / 3)).mp hm₂
    nlinarith
  let A : ℝ := 4 * ((chaconWord m).length + 1 : ℝ) + 2 * (u.length : ℝ)
  obtain ⟨N₀, hN₀⟩ := exists_nat_gt (A / (ε / 3))
  refine ⟨N₀ + 1, fun N hN v hv ↦ ?_⟩
  rw [biLanguageOfLength_chaconSubshift] at hv
  rcases hv with ⟨hv_fac, hv_len⟩
  have hb := abs_wordFrequency_sub_chaconWord_le u m hv_fac (by omega)
  have hA_lt : A / (v.length : ℝ) < ε / 3 := by
    rw [hv_len]
    have hN_pos : (0 : ℝ) < (N : ℝ) := Nat.cast_pos.mpr (by omega)
    rw [div_lt_iff₀ hN_pos]
    have h1 := (div_lt_iff₀ (by positivity : 0 < ε / 3)).mp hN₀
    have h2 : (N₀ : ℝ) < (N : ℝ) := Nat.cast_lt.mpr (by omega)
    have hA_nn : 0 ≤ A := by dsimp [A]; positivity
    nlinarith
  have htri := abs_sub_le (InfiniteWord.wordFrequency u v) (seq m) L
  dsimp [seq, A, C] at hb hm_C hA_lt htri
  linarith

/-- **Strict ergodicity of the Chacón subshift.** `chaconSubshift.restrictShift 1` is continuous,
minimal, and uniquely ergodic. -/
theorem isStrictlyErgodic_chaconSubshift :
    IsStrictlyErgodic (chaconSubshift.restrictShift 1) :=
  ⟨chaconSubshift.continuous_restrictShift 1, isMinimalSubset_chaconSubshift,
    isUniquelyErgodic_chaconSubshift⟩

end UniqueErgodicity

/-! ### 6. Separation Witnesses -/

section Witnesses

/-- The constant-`false` sequence does not belong to `chaconSubshift`. -/
theorem const_false_not_mem_chaconSubshift : (fun _ : ℤ ↦ false) ∉ chaconSubshift := by
  intro hmem
  have hlang := ((Subshift.isMinimalSubset_restrictShift_iff_biLanguage_eq chaconSubshift).mp
    isMinimalSubset_chaconSubshift).2 _ hmem
  have htrue : [true] ∈ chaconSubshift.biLanguage := by
    rw [biLanguage_chaconSubshift, mem_chaconFactorSet_iff]
    exact ⟨1, [false, false], [false], rfl⟩
  rw [← hlang] at htrue
  rcases htrue with ⟨i, hi⟩
  simp at hi

/-- The constant-`true` sequence does not belong to `chaconSubshift`. -/
theorem const_true_not_mem_chaconSubshift : (fun _ : ℤ ↦ true) ∉ chaconSubshift := by
  intro hmem
  have h := eq_false_succ_of_eq_true_mem_chaconSubshift hmem (k := 0) rfl
  exact Bool.noConfusion h

/-- Non-vacuity separation witness on `ℤ → Bool`: `chaconSubshift` is a proper nonempty subshift of
the full two-sided shift on `Bool`. -/
theorem exists_nontrivial_mem_and_not_mem_chaconSubshift :
    ∃ x y : ℤ → Bool, x ∈ chaconSubshift ∧ y ∉ chaconSubshift :=
  ⟨chaconSeq, fun _ ↦ false, chaconSeq_mem_chaconSubshift, const_false_not_mem_chaconSubshift⟩

end Witnesses

end Dynamics
