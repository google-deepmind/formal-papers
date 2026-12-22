module

public import PaperLib.Probability.RandomWalk.ReflectionPrinciple.BinaryTrajectory
public import TauCeti.Probability.MarkovChain.Examples.IntegerWalk.Basic

import PaperLib.Probability.RandomWalk.ReflectionPrinciple.RunningMax

/-!
# Origin Return and Origin Visit Distributions for Symmetric Nearest-Neighbor Walks

For a finite binary step word `ε : Fin n → Bool` driving the clamped nearest-neighbor trajectory
`binaryWalkPos 0 ε` started at the origin `0`, `originReturnCount ε` counts the positive return
times `j ∈ {1, …, n}` with `binaryWalkPos 0 ε j = 0`, and `originVisitCount ε` counts all visit
times `j ∈ {0, …, n}` (so `originVisitCount ε = originReturnCount ε + 1`). Because returning to
`0` requires equal numbers of upward and downward steps, returns occur exclusively at even times,
capping `originReturnCount ε` at `n / 2` and making odd-horizon counts `2 * m + 1` agree
pathwise with their `2 * m` prefixes.

Combining post-hitting reflection (`reflectBinarySteps 1 0`) at `k = 0` with first-return and
first-passage decompositions by induction on `k` yields the exact combinatorial count
`#{ε : Fin (2 * m) → Bool | originReturnCount ε = k} = 2 ^ k * (2 * m - k).choose m` (for
`k ≤ 2 * m`) and the corresponding fair-Bernoulli probabilities under standard Lean axioms.

## Main declarations

- `ProbabilityTheory.originReturnCount`, `ProbabilityTheory.originVisitCount`: positive-time
  origin return and nonnegative-time origin visit counters on `Fin n → Bool`, with zero-horizon,
  `+ 1` shift (`originVisitCount_eq_add_one`), bit-negation invariance (`originReturnCount_not`,
  `originVisitCount_not`), prefix upward-step formula (`binaryWalkPos_zero_eq_two_mul_card_sub`),
  equal-prefix characterization (`originReturnCount_eq_card_equal_prefix`,
  `originVisitCount_eq_card_equal_prefix`), even-time parity (`binaryWalkPos_zero_mod_two`),
  half-horizon bound (`originReturnCount_le_half`, `originVisitCount_le_half_add_one`), and
  odd-horizon truncation (`originReturnCount_two_mul_add_one`,
  `originVisitCount_two_mul_add_one`).
- `ProbabilityTheory.card_originReturnCount_zero`,
  `ProbabilityTheory.card_originReturnCount_two_mul`,
  `ProbabilityTheory.card_originReturnCount_two_mul_of_le`,
  `ProbabilityTheory.card_originVisitCount_two_mul`: exact combinatorial counts of binary words of
  even length `2 * m` with `k` positive returns (or `k + 1` visits) to the origin.
- `ProbabilityTheory.measure_originReturnCount_even`,
  `ProbabilityTheory.measureReal_originReturnCount_two_mul`,
  `ProbabilityTheory.measureReal_originReturnCount_even`,
  `ProbabilityTheory.measureReal_originVisitCount_even`,
  `ProbabilityTheory.measureReal_originReturnCount_two_mul_add_one`,
  `ProbabilityTheory.measureReal_originVisitCount_two_mul_add_one`,
  `ProbabilityTheory.measureReal_originReturnCount_four`,
  `ProbabilityTheory.measureReal_originReturnCount_one_ne`: product Bernoulli distribution of
  origin returns and visits at `(p : ℝ) = 1 / 2`, odd-horizon measure invariance, concrete `n = 4`
  probabilities `(3 / 8, 3 / 8, 1 / 4)`, and odd-horizon sharpness at `n = 1, k = 0`.

## References

* Siddhartha Banerjee, Alankrita Bhatt, Christina Lee Yu, *The SMART approach to
  instance-optimal online learning*, arXiv:2402.17720 (2024) (source licensed under CC BY 4.0).
-/

public section

open Finset MeasureTheory
open scoped ENNReal

namespace ProbabilityTheory

open TauCeti.Probability

/-! ### Origin return and origin visit counters -/

section Counters

/-- Number of positive times `j ∈ {1, …, n}` at which the nearest-neighbor trajectory
`binaryWalkPos 0 ε` started at `0` returns to the origin `0`. -/
def originReturnCount {n : ℕ} (ε : Fin n → Bool) : ℕ :=
  ((Finset.Icc 1 n).filter (fun j ↦ binaryWalkPos 0 ε j = 0)).card

/-- Definitional expansion of `originReturnCount`. -/
theorem originReturnCount_def {n : ℕ} (ε : Fin n → Bool) :
    originReturnCount ε = ((Finset.Icc 1 n).filter (fun j ↦ binaryWalkPos 0 ε j = 0)).card := by
  rfl

/-- Number of times `j ∈ {0, …, n}` (including the initial time `0`) at which the
nearest-neighbor trajectory `binaryWalkPos 0 ε` started at `0` visits the origin `0`. -/
def originVisitCount {n : ℕ} (ε : Fin n → Bool) : ℕ :=
  ((Finset.range (n + 1)).filter (fun j ↦ binaryWalkPos 0 ε j = 0)).card

/-- Definitional expansion of `originVisitCount`. -/
theorem originVisitCount_def {n : ℕ} (ε : Fin n → Bool) :
    originVisitCount ε =
      ((Finset.range (n + 1)).filter (fun j ↦ binaryWalkPos 0 ε j = 0)).card := by
  rfl

/-- At horizon `0`, there are `0` positive-time returns to the origin. -/
@[simp, grind =]
theorem originReturnCount_zero (ε : Fin 0 → Bool) : originReturnCount ε = 0 := by
  simp [originReturnCount]

/-- Including time `0` (where `binaryWalkPos 0 ε 0 = 0`) adds exactly one visit to
`originReturnCount ε`. -/
@[simp]
theorem originVisitCount_eq_add_one {n : ℕ} (ε : Fin n → Bool) :
    originVisitCount ε = originReturnCount ε + 1 := by
  have hrange : Finset.range (n + 1) = insert 0 (Finset.Icc 1 n) := by
    ext j
    simp only [mem_range, mem_insert, mem_Icc]
    omega
  rw [originVisitCount_def, originReturnCount_def, hrange, filter_insert, binaryWalkPos_zero]
  simp

/-- At horizon `0`, the walk visits the origin once (at initial time `0`). -/
@[grind =]
theorem originVisitCount_zero (ε : Fin 0 → Bool) : originVisitCount ε = 1 := by
  simp

/-- Negating every bit of `ε` preserves `originReturnCount`. -/
@[simp]
theorem originReturnCount_not {n : ℕ} (ε : Fin n → Bool) :
    originReturnCount (fun i ↦ !ε i) = originReturnCount ε := by
  simp only [originReturnCount_def]
  congr 1
  refine filter_congr fun j _ ↦ ?_
  have hneg := binaryWalkPos_neg 0 ε j
  simp only [neg_zero] at hneg
  rw [hneg, neg_eq_zero]

/-- Negating every bit of `ε` preserves `originVisitCount`. -/
theorem originVisitCount_not {n : ℕ} (ε : Fin n → Bool) :
    originVisitCount (fun i ↦ !ε i) = originVisitCount ε := by
  simp

/-- Prefix upward-step formula: for every time `j ≤ n`, `binaryWalkPos 0 ε j` equals twice the
number of upward (`true`) steps strictly before `j` minus `j`. -/
theorem binaryWalkPos_zero_eq_two_mul_card_sub {n j : ℕ} (ε : Fin n → Bool) (hj : j ≤ n) :
    binaryWalkPos 0 ε j =
      2 * ((Finset.univ.filter (fun i : Fin n ↦ i.val < j ∧ ε i = true)).card : ℤ) - j := by
  rw [binaryWalkPos_def, zero_add]
  set S : Finset (Fin n) := {i : Fin n | i.val < j}
  rw [← sum_filter_add_sum_filter_not S (fun i : Fin n ↦ ε i = true)]
  have hS_card : S.card = j := by
    rw [← card_range j]
    refine card_bij (fun i hi ↦ i.val) (fun i hi ↦ mem_range.mpr (mem_filter.mp hi).2)
      (fun _ _ _ _ h ↦ Fin.ext h) fun r hr ↦ ?_
    exact ⟨⟨r, lt_of_lt_of_le (mem_range.mp hr) hj⟩,
      mem_filter.mpr ⟨mem_univ _, mem_range.mp hr⟩, rfl⟩
  have ht_eq : S.filter (fun i : Fin n ↦ ε i = true) =
      Finset.univ.filter (fun i : Fin n ↦ i.val < j ∧ ε i = true) := by
    ext i; simp [S]
  have ht : ∑ i ∈ S with ε i = true, binaryStep (ε i) =
      ((Finset.univ.filter (fun i : Fin n ↦ i.val < j ∧ ε i = true)).card : ℤ) := by
    rw [sum_congr rfl fun i hi ↦ by rw [(mem_filter.mp hi).2, binaryStep_true], sum_const, ht_eq]
    simp
  have hf : ∑ i ∈ S with ε i ≠ true, binaryStep (ε i) =
      -((S.filter (fun i : Fin n ↦ ε i ≠ true)).card : ℤ) := by
    rw [sum_congr rfl fun i hi ↦ by
      rw [Bool.eq_false_iff.mpr (mem_filter.mp hi).2, binaryStep_false], sum_const]
    simp
  have hc : (Finset.univ.filter (fun i : Fin n ↦ i.val < j ∧ ε i = true)).card +
      (S.filter (fun i : Fin n ↦ ε i ≠ true)).card = j := by
    rw [← ht_eq, card_filter_add_card_filter_not, hS_card]
  rw [ht, hf]
  omega

/-- Parity constraint on origin visits: if `j ≤ n` and `binaryWalkPos 0 ε j = 0`, then `j` is
even. -/
theorem binaryWalkPos_zero_mod_two {n j : ℕ} {ε : Fin n → Bool} (hj : j ≤ n)
    (h0 : binaryWalkPos 0 ε j = 0) : Even j := by
  rw [binaryWalkPos_zero_eq_two_mul_card_sub ε hj] at h0
  refine ⟨(Finset.univ.filter (fun i : Fin n ↦ i.val < j ∧ ε i = true)).card, ?_⟩
  omega

/-- A trajectory of length `n` can return to the origin at most `n / 2` positive times. -/
theorem originReturnCount_le_half {n : ℕ} (ε : Fin n → Bool) :
    originReturnCount ε ≤ n / 2 := by
  rw [originReturnCount_def]
  have hcard : (Finset.Icc 1 (n / 2)).card = n / 2 := by simp
  rw [← hcard]
  refine card_le_card_of_injOn (fun j ↦ j / 2) ?_ ?_
  · intro j hj
    simp only [mem_coe, mem_filter, mem_Icc] at hj ⊢
    obtain ⟨r, rfl⟩ := binaryWalkPos_zero_mod_two hj.1.2 hj.2
    omega
  · intro j₁ hj₁ j₂ hj₂ hdiv
    dsimp only at hdiv
    simp only [mem_coe, mem_filter, mem_Icc] at hj₁ hj₂
    obtain ⟨r₁, rfl⟩ := binaryWalkPos_zero_mod_two hj₁.1.2 hj₁.2
    obtain ⟨r₂, rfl⟩ := binaryWalkPos_zero_mod_two hj₂.1.2 hj₂.2
    omega

/-- A trajectory of length `n` visits the origin at most `n / 2 + 1` times on `{0, …, n}`. -/
theorem originVisitCount_le_half_add_one {n : ℕ} (ε : Fin n → Bool) :
    originVisitCount ε ≤ n / 2 + 1 := by
  rw [originVisitCount_eq_add_one]
  exact Nat.add_le_add_right (originReturnCount_le_half ε) 1

private lemma binaryWalkPos_castSucc_prefix {n : ℕ} (x : ℤ) (ε : Fin (n + 1) → Bool) {j : ℕ}
    (hj : j ≤ n) :
    binaryWalkPos x (fun i : Fin n ↦ ε i.castSucc) j = binaryWalkPos x ε j := by
  simp only [binaryWalkPos_def]
  congr 1
  refine sum_bij (fun i _ ↦ i.castSucc) ?_ (fun _ _ _ _ h ↦ Fin.castSucc_injective n h) ?_
    (fun _ _ ↦ rfl)
  · intro i hi
    exact mem_filter.mpr ⟨mem_univ _, by simpa using (mem_filter.mp hi).2⟩
  · intro i hi
    have hij : i.val < j := (mem_filter.mp hi).2
    exact ⟨⟨i.val, lt_of_lt_of_le hij hj⟩, mem_filter.mpr ⟨mem_univ _, hij⟩, Fin.ext rfl⟩

/-- Because odd time `2 * m + 1` cannot be an origin visit, `originReturnCount` on
`Fin (2 * m + 1) → Bool` depends only on the first `2 * m` steps. -/
theorem originReturnCount_two_mul_add_one {m : ℕ} (ε : Fin (2 * m + 1) → Bool) :
    originReturnCount ε = originReturnCount (fun i : Fin (2 * m) ↦ ε i.castSucc) := by
  simp only [originReturnCount_def]
  congr 1
  ext j
  simp only [mem_filter, mem_Icc]
  constructor
  · rintro ⟨⟨hj1, hj2⟩, hj0⟩
    have hj_even : Even j := binaryWalkPos_zero_mod_two hj2 hj0
    have hle : j ≤ 2 * m := by obtain ⟨r, rfl⟩ := hj_even; omega
    exact ⟨⟨hj1, hle⟩, (binaryWalkPos_castSucc_prefix 0 ε hle).trans hj0⟩
  · rintro ⟨⟨hj1, hle⟩, hj0⟩
    exact ⟨⟨hj1, by omega⟩, (binaryWalkPos_castSucc_prefix 0 ε hle).symm.trans hj0⟩

/-- Odd-horizon reduction for `originVisitCount`: the visit count up to `2 * m + 1` equals the
visit count of the `2 * m`-step prefix. -/
theorem originVisitCount_two_mul_add_one {m : ℕ} (ε : Fin (2 * m + 1) → Bool) :
    originVisitCount ε = originVisitCount (fun i : Fin (2 * m) ↦ ε i.castSucc) := by
  rw [originVisitCount_eq_add_one, originVisitCount_eq_add_one,
    originReturnCount_two_mul_add_one]

/-- Equal-counts characterization of `originReturnCount`: positive return times are precisely the
times `j ∈ {1, …, n}` where twice the prefix upward-step count equals `j`. -/
theorem originReturnCount_eq_card_equal_prefix {n : ℕ} (ε : Fin n → Bool) :
    originReturnCount ε =
      ((Finset.Icc 1 n).filter fun j ↦
        2 * (Finset.univ.filter (fun i : Fin n ↦ i.val < j ∧ ε i = true)).card = j).card := by
  rw [originReturnCount_def]
  congr 1
  refine filter_congr fun j hj ↦ ?_
  rw [binaryWalkPos_zero_eq_two_mul_card_sub ε (mem_Icc.mp hj).2]
  omega

/-- Equal-counts characterization of `originVisitCount`: visit times on `{0, …, n}` are precisely
the prefix lengths `j` with equal numbers of `true` and `false` steps (`2 * #{true < j} = j`). -/
theorem originVisitCount_eq_card_equal_prefix {n : ℕ} (ε : Fin n → Bool) :
    originVisitCount ε =
      ((Finset.range (n + 1)).filter fun j ↦
        2 * (Finset.univ.filter (fun i : Fin n ↦ i.val < j ∧ ε i = true)).card = j).card := by
  rw [originVisitCount_def]
  congr 1
  refine filter_congr fun j hj ↦ ?_
  rw [binaryWalkPos_zero_eq_two_mul_card_sub ε (Nat.lt_succ_iff.mp (mem_range.mp hj))]
  omega

end Counters

/-! ### Combinatorial distribution via reflection and first-return decomposition -/

section Combinatorics

private lemma card_words_true_eq (n r : ℕ) :
    #{ε : Fin n → Bool | #{j : Fin n | ε j = true} = r} = n.choose r := by
  have heq : #{ε : Fin n → Bool | #{j : Fin n | ε j = true} = r} =
      #(powersetCard r (univ : Finset (Fin n))) := by
    refine card_bij (fun ε _ ↦ univ.filter fun j : Fin n ↦ ε j = true) ?_ ?_ ?_
    · intro ε hε
      exact mem_powersetCard.mpr ⟨subset_univ _, (mem_filter.mp hε).2⟩
    · intro ε₁ _ ε₂ _ h
      ext j
      have hj := Finset.ext_iff.mp h j
      simp only [mem_filter, mem_univ, true_and] at hj
      cases h1 : ε₁ j <;> cases h2 : ε₂ j <;> simp_all
    · intro s hs
      refine ⟨fun j ↦ decide (j ∈ s), ?_, ?_⟩
      · simp [(mem_powersetCard.mp hs).2]
      · ext j; simp
  rw [heq, card_powersetCard, card_fin]

private lemma binaryWalkPos_cons {m : ℕ} (x : ℤ) (b : Bool) (η : Fin m → Bool) (k : ℕ) :
    binaryWalkPos x (Fin.cons (α := fun _ ↦ Bool) b η) (k + 1) =
      binaryWalkPos (x + binaryStep b) η k := by
  simp only [binaryWalkPos_def, add_assoc]
  congr 1
  have hsplit : ({j : Fin (m + 1) | j.val < k + 1} : Finset (Fin (m + 1))) =
      insert 0 (({i : Fin m | i.val < k} : Finset (Fin m)).map
        ⟨Fin.succ, Fin.succ_injective m⟩) := by
    ext j; refine Fin.cases (by simp) (fun _ ↦ by simp) j
  rw [hsplit, sum_insert (by simp), Fin.cons_zero, sum_map]
  simp

private lemma binaryWalkPos_one_not {n : ℕ} (ζ : Fin n → Bool) (k : ℕ) :
    binaryWalkPos 1 (fun i ↦ !ζ i) k = 2 - binaryWalkPos 1 ζ k := by
  have h1 := binaryWalkPos_eq_add_zero 1 (fun i ↦ !ζ i) k
  have h2 := binaryWalkPos_neg 0 ζ k
  have h3 := binaryWalkPos_eq_add_zero 1 ζ k
  simp only [neg_zero] at h2
  linarith

private lemma exists_hit_zero_of_end_nonpos {n : ℕ} {ζ : Fin n → Bool}
    (hend : binaryWalkPos 1 ζ n ≤ 0) :
    ∃ t ≤ n, binaryWalkPos 1 ζ t = 0 := by
  have h0 : binaryWalkPos (-1) (fun i ↦ !ζ i) 0 ≤ 0 := by simp
  have hn : 0 ≤ binaryWalkPos (-1) (fun i ↦ !ζ i) n := by
    have hneg := binaryWalkPos_neg 1 ζ n
    linarith
  obtain ⟨t, htn, ht0⟩ := exists_eq_of_unit_step (f := binaryWalkPos (-1) (fun i ↦ !ζ i)) h0 hn
    (fun k _ ↦ abs_binaryWalkPos_succ_sub_le_one (-1) (fun i ↦ !ζ i) k)
  refine ⟨t, htn, ?_⟩
  have hneg := binaryWalkPos_neg 1 ζ t
  linarith

/-- Base case `k = 0`: the number of binary words of length `2 * m` that never return to `0` at
positive times `1, …, 2 * m` equals `(2 * m).choose m`. -/
theorem card_originReturnCount_zero (m : ℕ) :
    #{ε : Fin (2 * m) → Bool | originReturnCount ε = 0} = (2 * m).choose m := by
  rcases m with _ | d
  · simp
  · set N := 2 * d + 1
    set NoRet : Finset (Fin (N + 1) → Bool) := univ.filter fun ε ↦ originReturnCount ε = 0
    have hNoRet_part : NoRet.card =
        #(NoRet.filter fun ε ↦ ε 0 = true) + #(NoRet.filter fun ε ↦ ε 0 ≠ true) :=
      (card_filter_add_card_filter_not (s := NoRet) (p := fun ε ↦ ε 0 = true)).symm
    have hNoRet_symm : #(NoRet.filter fun ε ↦ ε 0 ≠ true) =
        #(NoRet.filter fun ε ↦ ε 0 = true) := by
      refine card_bij (fun ε _ ↦ fun i ↦ !ε i) ?_ ?_ ?_
      · intro ε hε
        rcases mem_filter.mp hε with ⟨hεN, h0⟩
        refine mem_filter.mpr ⟨mem_filter.mpr ⟨mem_univ _, ?_⟩, ?_⟩
        · rw [originReturnCount_not]; exact (mem_filter.mp hεN).2
        · simp [Bool.eq_false_iff.mpr h0]
      · intro ε₁ _ ε₂ _ h
        ext i; simpa using congrFun h i
      · intro ε hε
        rcases mem_filter.mp hε with ⟨hεN, h0⟩
        refine ⟨fun i ↦ !ε i, ?_, by ext i; simp⟩
        refine mem_filter.mpr ⟨mem_filter.mpr ⟨mem_univ _, ?_⟩, ?_⟩
        · rw [originReturnCount_not]; exact (mem_filter.mp hεN).2
        · simp [h0]
    set Good : Finset (Fin N → Bool) := univ.filter fun η ↦ ∀ t ≤ N, binaryWalkPos 1 η t ≠ 0
    have hhead_bij : #(NoRet.filter fun ε ↦ ε 0 = true) = Good.card := by
      refine card_bij (fun ε _ ↦ Fin.tail ε) ?_ ?_ ?_
      · intro ε hε
        rcases mem_filter.mp hε with ⟨hεN, h0⟩
        have hcons : Fin.cons (α := fun _ ↦ Bool) true (Fin.tail ε) = ε := by
          simpa [h0] using Fin.cons_self_tail ε
        have hzero : originReturnCount ε = 0 := (mem_filter.mp hεN).2
        rw [originReturnCount_def, card_eq_zero, filter_eq_empty_iff] at hzero
        refine mem_filter.mpr ⟨mem_univ _, fun t htN ht0 ↦ ?_⟩
        have hstep := binaryWalkPos_cons 0 true (Fin.tail ε) t
        rw [hcons, zero_add, binaryStep_true] at hstep
        exact hzero (mem_Icc.mpr ⟨by omega, by omega⟩) (hstep.trans ht0)
      · intro ε₁ hε₁ ε₂ hε₂ htail
        have h0₁ : ε₁ 0 = true := (mem_filter.mp hε₁).2
        have h0₂ : ε₂ 0 = true := (mem_filter.mp hε₂).2
        rw [← Fin.cons_self_tail ε₁, ← Fin.cons_self_tail ε₂, h0₁, h0₂, htail]
      · intro η hη
        have hη_avoid : ∀ t ≤ N, binaryWalkPos 1 η t ≠ 0 := (mem_filter.mp hη).2
        refine ⟨Fin.cons (α := fun _ ↦ Bool) true η, ?_, by simp⟩
        refine mem_filter.mpr ⟨mem_filter.mpr ⟨mem_univ _, ?_⟩, rfl⟩
        rw [originReturnCount_def, card_eq_zero, filter_eq_empty_iff]
        intro j hj hpos
        rw [mem_Icc] at hj
        obtain ⟨t, rfl⟩ : ∃ t, j = t + 1 := ⟨j - 1, by omega⟩
        rw [binaryWalkPos_cons, zero_add, binaryStep_true] at hpos
        exact hη_avoid t (by omega) hpos
    set Upper : Finset (Fin N → Bool) := univ.filter fun η ↦ 2 ≤ binaryWalkPos 1 η N
    set Bad : Finset (Fin N → Bool) := Upper.filter fun η ↦ ¬ ∀ t ≤ N, binaryWalkPos 1 η t ≠ 0
    set Upper4 : Finset (Fin N → Bool) := Upper.filter fun η ↦ 4 ≤ binaryWalkPos 1 η N
    set Exact2 : Finset (Fin N → Bool) := Upper.filter fun η ↦ ¬ 4 ≤ binaryWalkPos 1 η N
    have hGood_eq : Good = Upper.filter fun η ↦ ∀ t ≤ N, binaryWalkPos 1 η t ≠ 0 := by
      ext η
      simp only [Good, Upper, mem_filter, mem_univ, true_and]
      refine ⟨fun havoid ↦ ⟨?_, havoid⟩, And.right⟩
      by_contra hlt2
      have hpos_end := binaryWalkPos_end 1 η
      have hle0 : binaryWalkPos 1 η N ≤ 0 := by omega
      obtain ⟨t, htN, ht0⟩ := exists_hit_zero_of_end_nonpos hle0
      exact havoid t htN ht0
    have hBad_bij : Bad.card = Upper4.card := by
      refine card_bij (fun η _ ↦ fun i ↦ !(reflectBinarySteps 1 0 η i)) ?_ ?_ ?_
      · intro η hη
        rcases mem_filter.mp hη with ⟨hU, hhit⟩
        push Not at hhit
        have h2 : 2 ≤ binaryWalkPos 1 η N := (mem_filter.mp hU).2
        have hτ : Function.hittingAfter (binaryWalkPos 1 η) {0} 0 ≤ (N : WithTop ℕ) :=
          hittingAfter_binaryWalkPos_le_nat_iff.mpr hhit
        have hrefl := binaryWalkPos_reflectBinarySteps_of_ge hτ
        have hnot := binaryWalkPos_one_not (reflectBinarySteps 1 0 η) N
        have hge4 : 4 ≤ binaryWalkPos 1 (fun i ↦ !(reflectBinarySteps 1 0 η i)) N := by linarith
        exact mem_filter.mpr ⟨mem_filter.mpr ⟨mem_univ _, by linarith⟩, hge4⟩
      · intro η₁ _ η₂ _ h
        have h' : reflectBinarySteps 1 0 η₁ = reflectBinarySteps 1 0 η₂ := by
          ext i; simpa using congrFun h i
        simpa using congrArg (reflectBinarySteps 1 0) h'
      · intro ξ hξ
        have h4 : 4 ≤ binaryWalkPos 1 ξ N := (mem_filter.mp hξ).2
        set ζ : Fin N → Bool := fun i ↦ !ξ i
        have hζ_end : binaryWalkPos 1 ζ N ≤ -2 := by
          have hnot := binaryWalkPos_one_not ξ N; linarith
        have hτ_ζ : Function.hittingAfter (binaryWalkPos 1 ζ) {0} 0 ≤ (N : WithTop ℕ) :=
          hittingAfter_binaryWalkPos_le_nat_iff.mpr (exists_hit_zero_of_end_nonpos (by linarith))
        set η := reflectBinarySteps 1 0 ζ
        refine ⟨η, ?_, ?_⟩
        · have hη_end : 2 ≤ binaryWalkPos 1 η N := by
            have hrefl := binaryWalkPos_reflectBinarySteps_of_ge hτ_ζ; linarith
          have hτ_η : Function.hittingAfter (binaryWalkPos 1 η) {0} 0 ≤ (N : WithTop ℕ) := by
            rwa [hittingAfter_reflectBinarySteps]
          obtain ⟨t, htN, ht0⟩ := hittingAfter_binaryWalkPos_le_nat_iff.mp hτ_η
          exact mem_filter.mpr ⟨mem_filter.mpr ⟨mem_univ _, hη_end⟩,
            fun havoid ↦ havoid t htN ht0⟩
        · dsimp only [η, ζ]
          rw [reflectBinarySteps_involutive]
          ext i
          simp
    have hExact2_card : Exact2.card = N.choose (d + 1) := by
      have heq : Exact2 =
          univ.filter fun η : Fin N → Bool ↦ #{i : Fin N | η i = true} = d + 1 := by
        ext η
        simp only [Exact2, Upper, mem_filter, mem_univ, true_and, binaryWalkPos_end]
        omega
      rw [heq, card_words_true_eq]
    have hpart1 : (Upper.filter fun η ↦ ∀ t ≤ N, binaryWalkPos 1 η t ≠ 0).card + Bad.card =
        Upper.card :=
      card_filter_add_card_filter_not (s := Upper) (p := fun η ↦ ∀ t ≤ N, binaryWalkPos 1 η t ≠ 0)
    have hpart2 : Upper4.card + Exact2.card = Upper.card :=
      card_filter_add_card_filter_not (s := Upper) (p := fun η ↦ 4 ≤ binaryWalkPos 1 η N)
    have hGood_card : Good.card = N.choose (d + 1) := by
      rw [hGood_eq]; omega
    have hchoose : 2 * N.choose (d + 1) = (N + 1).choose (d + 1) := by
      have hsymm : N.choose d = N.choose (d + 1) := by
        rw [← Nat.choose_symm (by omega : d ≤ N)]
        congr 1
        omega
      have hpasc : N.choose d + N.choose (d + 1) = (N + 1).choose (d + 1) :=
        (Nat.choose_succ_succ N d).symm
      omega
    change NoRet.card = (N + 1).choose (d + 1)
    omega

private def appendWord {a b : ℕ} (u : Fin a → Bool) (v : Fin b → Bool) : Fin (a + b) → Bool :=
  fun i ↦ if h : i.val < a then u ⟨i.val, h⟩ else v ⟨i.val - a, by omega⟩

private def prefixWord {a b : ℕ} (w : Fin (a + b) → Bool) : Fin a → Bool :=
  fun i ↦ w ⟨i.val, by omega⟩

private def suffixWord {a b : ℕ} (w : Fin (a + b) → Bool) : Fin b → Bool :=
  fun i ↦ w ⟨a + i.val, by omega⟩

private lemma prefixWord_appendWord {a b : ℕ} (u : Fin a → Bool) (v : Fin b → Bool) :
    prefixWord (appendWord u v) = u := by
  ext i; simp [prefixWord, appendWord, i.isLt]

private lemma suffixWord_appendWord {a b : ℕ} (u : Fin a → Bool) (v : Fin b → Bool) :
    suffixWord (appendWord u v) = v := by
  ext i
  simp only [suffixWord, appendWord]
  split_ifs with h
  · omega
  · congr 1
    exact Fin.ext (by dsimp; omega)

private lemma appendWord_prefix_suffix {a b : ℕ} (w : Fin (a + b) → Bool) :
    appendWord (prefixWord w) (suffixWord w) = w := by
  ext i
  simp only [appendWord, prefixWord, suffixWord]
  split_ifs with h
  · rfl
  · congr 1
    exact Fin.ext (by dsimp; omega)

private lemma binaryWalkPos_appendWord_of_le {a b : ℕ} (x : ℤ) (u : Fin a → Bool)
    (v : Fin b → Bool) {j : ℕ} (hj : j ≤ a) :
    binaryWalkPos x (appendWord u v) j = binaryWalkPos x u j := by
  simp only [binaryWalkPos_def]
  congr 1
  refine sum_bij (fun i hi ↦ ⟨i.val, lt_of_lt_of_le (mem_filter.mp hi).2 hj⟩)
    (fun i hi ↦ mem_filter.mpr ⟨mem_univ _, (mem_filter.mp hi).2⟩)
    (fun i₁ _ i₂ _ h ↦ Fin.ext (by simpa using congrArg Fin.val h))
    (fun i hi ↦ ⟨⟨i.val, by omega⟩, mem_filter.mpr ⟨mem_univ _, (mem_filter.mp hi).2⟩, rfl⟩) ?_
  intro i hi
  have hlt : i.val < a := lt_of_lt_of_le (mem_filter.mp hi).2 hj
  simp [appendWord, hlt]

private lemma binaryWalkPos_appendWord_add {a b : ℕ} (x : ℤ) (u : Fin a → Bool)
    (v : Fin b → Bool) (t : ℕ) :
    binaryWalkPos x (appendWord u v) (a + t) = binaryWalkPos (binaryWalkPos x u a) v t := by
  simp only [binaryWalkPos_def, add_assoc]
  congr 1
  set S : Finset (Fin (a + b)) := {i : Fin (a + b) | i.val < a + t}
  rw [← sum_filter_add_sum_filter_not S (fun i ↦ i.val < a)]
  have hleft : ∑ i ∈ S with i.val < a, binaryStep (appendWord u v i) =
      ∑ i : Fin a with i.val < a, binaryStep (u i) := by
    refine sum_bij (fun i hi ↦ ⟨i.val, (mem_filter.mp hi).2⟩)
      (fun i hi ↦ mem_filter.mpr ⟨mem_univ _, (mem_filter.mp hi).2⟩)
      (fun i₁ _ i₂ _ h ↦ Fin.ext (by simpa using congrArg Fin.val h))
      (fun i _ ↦ ⟨⟨i.val, by omega⟩,
        mem_filter.mpr ⟨mem_filter.mpr ⟨mem_univ _, by dsimp; omega⟩, i.isLt⟩, rfl⟩) ?_
    intro i hi
    simp [appendWord, (mem_filter.mp hi).2]
  have hright : ∑ i ∈ S with ¬ i.val < a, binaryStep (appendWord u v i) =
      ∑ i : Fin b with i.val < t, binaryStep (v i) := by
    refine sum_bij (fun i hi ↦ ⟨i.val - a, by
        rcases mem_filter.mp hi with ⟨hiS, hge⟩
        have hlt := (mem_filter.mp hiS).2
        omega⟩)
      (fun i hi ↦ by
        rcases mem_filter.mp hi with ⟨hiS, hge⟩
        have hlt := (mem_filter.mp hiS).2
        exact mem_filter.mpr ⟨mem_univ _, by dsimp; omega⟩)
      (fun i₁ hi₁ i₂ hi₂ h ↦ by
        have hge₁ := (mem_filter.mp hi₁).2
        have hge₂ := (mem_filter.mp hi₂).2
        have hv : i₁.val - a = i₂.val - a := by simpa using congrArg Fin.val h
        exact Fin.ext (by omega))
      (fun j hj ↦ by
        have hjt : j.val < t := (mem_filter.mp hj).2
        refine ⟨⟨a + j.val, by omega⟩,
          mem_filter.mpr ⟨mem_filter.mpr ⟨mem_univ _, by dsimp; omega⟩, by simp⟩, ?_⟩
        exact Fin.ext (by dsimp; omega)) ?_
    intro i hi
    have hge := (mem_filter.mp hi).2
    simp [appendWord, hge]
  rw [hleft, hright]

private abbrev firstReturnZeroWords (r : ℕ) : Finset (Fin (2 * r) → Bool) :=
  univ.filter fun u ↦
    binaryWalkPos 0 u (2 * r) = 0 ∧ ∀ j : Fin (2 * r - 1), binaryWalkPos 0 u (j.val + 1) ≠ 0

private abbrev firstHitOneWords (r : ℕ) : Finset (Fin (2 * r - 1) → Bool) :=
  univ.filter fun u ↦
    binaryWalkPos 0 u (2 * r - 1) = 1 ∧ ∀ j : Fin (2 * r - 2), binaryWalkPos 0 u (j.val + 1) ≠ 1

private lemma card_firstReturnZeroWords_eq_two_mul {r : ℕ} (hr : 1 ≤ r) :
    (firstReturnZeroWords r).card = 2 * (firstHitOneWords r).card := by
  have hm : (2 * r - 1) + 1 = 2 * r := by omega
  let e : (Fin ((2 * r - 1) + 1) → Bool) ≃ (Fin (2 * r) → Bool) :=
    Equiv.arrowCongr (finCongr hm) (Equiv.refl Bool)
  set F0 : Finset (Fin ((2 * r - 1) + 1) → Bool) :=
    univ.filter fun u ↦
      binaryWalkPos 0 u (2 * r) = 0 ∧ ∀ j : Fin (2 * r - 1), binaryWalkPos 0 u (j.val + 1) ≠ 0
  have he_card : (firstReturnZeroWords r).card = F0.card := by
    refine card_bij (fun u _ ↦ e.symm u) ?_ (fun _ _ _ _ h ↦ e.symm.injective h) ?_
    · intro u hu
      have hcongr (j : ℕ) : binaryWalkPos 0 (e.symm u) j = binaryWalkPos 0 u j :=
        binaryWalkPos_congr_fin hm.symm 0 u j
      rcases (mem_filter.mp hu).2 with ⟨hend, havoid⟩
      exact mem_filter.mpr
        ⟨mem_univ _, by rwa [hcongr], fun j ↦ by rw [hcongr]; exact havoid j⟩
    · intro w hw
      have hcongr (j : ℕ) : binaryWalkPos 0 (e w) j = binaryWalkPos 0 w j :=
        binaryWalkPos_congr_fin hm 0 w j
      rcases (mem_filter.mp hw).2 with ⟨hend, havoid⟩
      refine ⟨e w, mem_filter.mpr ⟨mem_univ _, by rwa [hcongr],
        fun j ↦ by rw [hcongr]; exact havoid j⟩, e.symm_apply_apply w⟩
  have hpart : F0.card = #(F0.filter fun w ↦ w 0 = false) + #(F0.filter fun w ↦ w 0 ≠ false) :=
    (card_filter_add_card_filter_not (s := F0) (p := fun w ↦ w 0 = false)).symm
  have hsymm : #(F0.filter fun w ↦ w 0 ≠ false) = #(F0.filter fun w ↦ w 0 = false) := by
    refine card_bij (fun w _ ↦ fun i ↦ !w i) ?_
      (fun w₁ _ w₂ _ h ↦ by ext i; simpa using congrFun h i) ?_
    · intro w hw
      rcases mem_filter.mp hw with ⟨hwF, h0⟩
      rcases (mem_filter.mp hwF).2 with ⟨hend, havoid⟩
      have hneg (j : ℕ) : binaryWalkPos 0 (fun i ↦ !w i) j = -binaryWalkPos 0 w j := by
        simpa using binaryWalkPos_neg 0 w j
      refine mem_filter.mpr ⟨mem_filter.mpr ⟨mem_univ _, ?_, ?_⟩, ?_⟩
      · rw [hneg, hend, neg_zero]
      · intro j; rw [hneg, neg_ne_zero]; exact havoid j
      · cases hb : w 0 <;> simp_all
    · intro w hw
      rcases mem_filter.mp hw with ⟨hwF, h0⟩
      rcases (mem_filter.mp hwF).2 with ⟨hend, havoid⟩
      have hneg (j : ℕ) : binaryWalkPos 0 (fun i ↦ !w i) j = -binaryWalkPos 0 w j := by
        simpa using binaryWalkPos_neg 0 w j
      refine ⟨fun i ↦ !w i, mem_filter.mpr ⟨mem_filter.mpr ⟨mem_univ _, ?_, ?_⟩, ?_⟩,
        by ext i; simp⟩
      · rw [hneg, hend, neg_zero]
      · intro j; rw [hneg, neg_ne_zero]; exact havoid j
      · simp [h0]
  have hfalse : #(F0.filter fun w ↦ w 0 = false) = (firstHitOneWords r).card := by
    refine card_bij (fun w _ ↦ Fin.tail w) ?_ ?_ ?_
    · intro w hw
      rcases mem_filter.mp hw with ⟨hwF, h0⟩
      rcases (mem_filter.mp hwF).2 with ⟨hend, havoid⟩
      have hcons : Fin.cons (α := fun _ ↦ Bool) false (Fin.tail w) = w := by
        simpa [h0] using Fin.cons_self_tail w
      have hstep (t : ℕ) : binaryWalkPos 0 w (t + 1) = -1 + binaryWalkPos 0 (Fin.tail w) t := by
        conv_lhs => rw [← hcons]
        rw [binaryWalkPos_cons, zero_add, binaryStep_false, binaryWalkPos_eq_add_zero]
      refine mem_filter.mpr ⟨mem_univ _, ?_, fun t h1 ↦ ?_⟩
      · have he := (congrArg (binaryWalkPos 0 w) hm).symm.trans (hstep (2 * r - 1))
        linarith
      · exact havoid ⟨t.val + 1, by omega⟩ (by rw [hstep]; linarith)
    · intro w₁ hw₁ w₂ hw₂ htail
      rw [← Fin.cons_self_tail w₁, ← Fin.cons_self_tail w₂,
        (mem_filter.mp hw₁).2, (mem_filter.mp hw₂).2, htail]
    · intro ξ hξ
      rcases (mem_filter.mp hξ).2 with ⟨hend, havoid⟩
      set w := Fin.cons (α := fun _ ↦ Bool) false ξ
      have hstep (t : ℕ) : binaryWalkPos 0 w (t + 1) = -1 + binaryWalkPos 0 ξ t := by
        rw [binaryWalkPos_cons, zero_add, binaryStep_false, binaryWalkPos_eq_add_zero]
      refine ⟨w, mem_filter.mpr ⟨mem_filter.mpr ⟨mem_univ _, ?_, ?_⟩, rfl⟩, by simp [w]⟩
      · have he := (congrArg (binaryWalkPos 0 w) hm).symm.trans (hstep (2 * r - 1))
        linarith
      · intro j h0
        rcases eq_or_lt_of_le (Nat.zero_le j.val) with h1 | hgt0
        · have h1' := hstep 0
          rw [binaryWalkPos_zero] at h1'
          rw [← h1] at h0
          linarith
        · have hj_eq : j.val + 1 = (j.val - 1 + 1) + 1 := by omega
          rw [hj_eq, hstep] at h0
          exact havoid ⟨j.val - 1, by omega⟩ (by dsimp; linarith)
  omega

private def firstReturnHalf {n : ℕ} (ε : Fin n → Bool) : ℕ :=
  if h : ((Finset.Icc 1 n).filter (fun j ↦ binaryWalkPos 0 ε j = 0)).Nonempty then
    (((Finset.Icc 1 n).filter (fun j ↦ binaryWalkPos 0 ε j = 0)).min' h) / 2
  else 0

private lemma append_firstReturnZero_props {m r : ℕ} (hr : r ∈ Finset.Icc 1 m)
    {u : Fin (2 * r) → Bool} (hu : u ∈ firstReturnZeroWords r)
    (v : Fin (2 * (m - r)) → Bool) :
    let hmr : 2 * r + 2 * (m - r) = 2 * m := by rw [mem_Icc] at hr; omega
    let ε := Equiv.arrowCongr (finCongr hmr) (Equiv.refl Bool) (appendWord u v)
    originReturnCount ε = originReturnCount v + 1 ∧ firstReturnHalf ε = r := by
  intro hmr ε
  rcases mem_Icc.mp hr with ⟨hr1, hrm⟩
  rcases (mem_filter.mp hu).2 with ⟨hu_end, hu_avoid⟩
  have hpos (j : ℕ) : binaryWalkPos 0 ε j = binaryWalkPos 0 (appendWord u v) j :=
    binaryWalkPos_congr_fin hmr 0 (appendWord u v) j
  set R := (Finset.Icc 1 (2 * m)).filter (fun j ↦ binaryWalkPos 0 ε j = 0)
  set Rv := (Finset.Icc 1 (2 * (m - r))).filter (fun t ↦ binaryWalkPos 0 v t = 0)
  have hR_eq : R = insert (2 * r) (Rv.image (fun t ↦ 2 * r + t)) := by
    ext j
    simp only [R, Rv, mem_filter, mem_Icc, mem_insert, mem_image]
    constructor
    · rintro ⟨⟨hj1, hj2⟩, hj0⟩
      rw [hpos] at hj0
      rcases lt_trichotomy j (2 * r) with hlt | rfl | hgt
      · exfalso
        rw [binaryWalkPos_appendWord_of_le 0 u v (by omega)] at hj0
        have hj_eq : j = (j - 1) + 1 := by omega
        rw [hj_eq] at hj0
        exact hu_avoid ⟨j - 1, by omega⟩ hj0
      · exact Or.inl rfl
      · refine Or.inr ⟨j - 2 * r, ⟨⟨by omega, by omega⟩, ?_⟩, by omega⟩
        have hadd := binaryWalkPos_appendWord_add 0 u v (j - 2 * r)
        rw [show 2 * r + (j - 2 * r) = j by omega, hu_end] at hadd
        exact hadd.symm.trans hj0
    · rintro (rfl | ⟨t, ⟨⟨ht1, ht2⟩, ht0⟩, rfl⟩)
      · refine ⟨⟨by omega, by omega⟩, ?_⟩
        rw [hpos, binaryWalkPos_appendWord_of_le 0 u v le_rfl, hu_end]
      · refine ⟨⟨by omega, by omega⟩, ?_⟩
        rw [hpos, binaryWalkPos_appendWord_add, hu_end, ht0]
  have hnot_mem : 2 * r ∉ Rv.image (fun t ↦ 2 * r + t) := by
    simp only [mem_image, Rv, mem_filter, mem_Icc, not_exists, not_and]
    intro t ht _; omega
  have hcard : originReturnCount ε = originReturnCount v + 1 := by
    rw [originReturnCount_def, originReturnCount_def]
    change R.card = Rv.card + 1
    rw [hR_eq, card_insert_of_notMem hnot_mem,
      card_image_of_injective _ (add_right_injective (2 * r)), add_comm]
  have hne : R.Nonempty := by rw [hR_eq]; exact insert_nonempty _ _
  have hmin : R.min' hne = 2 * r := by
    refine le_antisymm (Finset.min'_le R (2 * r) (by rw [hR_eq]; exact mem_insert_self _ _)) ?_
    refine Finset.le_min' R hne (2 * r) fun j hj ↦ ?_
    rw [hR_eq, mem_insert, mem_image] at hj
    rcases hj with rfl | ⟨t, _, rfl⟩ <;> omega
  refine ⟨hcard, ?_⟩
  simp only [firstReturnHalf]
  split_ifs with h
  · have hmin' : ((Finset.Icc 1 (2 * m)).filter (fun j ↦ binaryWalkPos 0 ε j = 0)).min' h =
        2 * r := hmin
    rw [hmin']
    omega
  · exact absurd hne h

private lemma card_originReturnCount_succ_recurrence (m k : ℕ) :
    #{ε : Fin (2 * m) → Bool | originReturnCount ε = k + 1} =
      ∑ r ∈ Finset.Icc 1 m,
        (firstReturnZeroWords r).card *
          #{v : Fin (2 * (m - r)) → Bool | originReturnCount v = k} := by
  set S : Finset (Fin (2 * m) → Bool) := univ.filter fun ε ↦ originReturnCount ε = k + 1
  have hbiUnion : S = (Finset.Icc 1 m).biUnion
      (fun r ↦ S.filter fun ε ↦ firstReturnHalf ε = r) := by
    ext ε
    simp only [mem_biUnion, mem_filter, mem_Icc]
    refine ⟨fun hε ↦ ⟨firstReturnHalf ε, ?_, hε, rfl⟩, fun ⟨_, _, hε, _⟩ ↦ hε⟩
    have hcard : originReturnCount ε = k + 1 := (mem_filter.mp hε).2
    set R := (Finset.Icc 1 (2 * m)).filter (fun j ↦ binaryWalkPos 0 ε j = 0)
    have hne : R.Nonempty := card_pos.mp (by rw [← originReturnCount_def, hcard]; omega)
    have hmem : R.min' hne ∈ R := min'_mem R hne
    rcases mem_filter.mp hmem with ⟨hI, h0⟩
    rw [mem_Icc] at hI
    obtain ⟨r, hr⟩ := binaryWalkPos_zero_mod_two hI.2 h0
    have hhalf : firstReturnHalf ε = R.min' hne / 2 := by
      simp only [firstReturnHalf]
      split_ifs with h
      · rfl
      · exact absurd hne h
    rw [hhalf]
    omega
  have hdisj : (Finset.Icc 1 m : Set ℕ).PairwiseDisjoint
      (fun r ↦ S.filter fun ε ↦ firstReturnHalf ε = r) := by
    intro r₁ _ r₂ _ hne
    simp only [Function.onFun, disjoint_filter]
    intro ε _ h₁ h₂
    exact hne (h₁.symm.trans h₂)
  change S.card = _
  rw [hbiUnion, card_biUnion hdisj]
  refine sum_congr rfl fun r hr ↦ ?_
  rw [← card_product]
  have hmr : 2 * r + 2 * (m - r) = 2 * m := by rw [mem_Icc] at hr; omega
  let e : (Fin (2 * r + 2 * (m - r)) → Bool) ≃ (Fin (2 * m) → Bool) :=
    Equiv.arrowCongr (finCongr hmr) (Equiv.refl Bool)
  symm
  refine card_bij (fun p _ ↦ e (appendWord p.1 p.2)) ?_ ?_ ?_
  · intro p hp
    rcases mem_product.mp hp with ⟨hu, hv⟩
    have hv_cnt : originReturnCount p.2 = k := (mem_filter.mp hv).2
    obtain ⟨hcnt, hhalf⟩ := append_firstReturnZero_props hr hu p.2
    have hcnt' : originReturnCount (e (appendWord p.1 p.2)) = originReturnCount p.2 + 1 := hcnt
    exact mem_filter.mpr ⟨mem_filter.mpr ⟨mem_univ _, by omega⟩, hhalf⟩
  · intro p₁ _ p₂ _ heq
    have happ := e.injective heq
    have h1 : p₁.1 = p₂.1 := by
      rw [← prefixWord_appendWord p₁.1 p₁.2, ← prefixWord_appendWord p₂.1 p₂.2, happ]
    have h2 : p₁.2 = p₂.2 := by
      rw [← suffixWord_appendWord p₁.1 p₁.2, ← suffixWord_appendWord p₂.1 p₂.2, happ]
    exact Prod.ext h1 h2
  · intro ε hε
    rcases mem_filter.mp hε with ⟨hεS, hhalf⟩
    have hcnt_ε : originReturnCount ε = k + 1 := (mem_filter.mp hεS).2
    set u := prefixWord (e.symm ε)
    set v := suffixWord (e.symm ε)
    have hrec : e (appendWord u v) = ε := by
      simp [u, v, appendWord_prefix_suffix]
    set R := (Finset.Icc 1 (2 * m)).filter (fun j ↦ binaryWalkPos 0 ε j = 0)
    have hne : R.Nonempty := card_pos.mp (by rw [← originReturnCount_def, hcnt_ε]; omega)
    have hmin_mem : R.min' hne ∈ R := min'_mem R hne
    rcases mem_filter.mp hmin_mem with ⟨hI, h0⟩
    obtain ⟨q, hq⟩ := binaryWalkPos_zero_mod_two (mem_Icc.mp hI).2 h0
    have hhalf_eq : R.min' hne / 2 = r := by
      have hd : firstReturnHalf ε = R.min' hne / 2 := by
        simp only [firstReturnHalf]
        split_ifs with h
        · rfl
        · exact absurd hne h
      omega
    have hmin_eq : R.min' hne = 2 * r := by omega
    have hu_mem : u ∈ firstReturnZeroWords r := by
      refine mem_filter.mpr ⟨mem_univ _, ?_, fun j hj0 ↦ ?_⟩
      · have hpos : binaryWalkPos 0 u (2 * r) = binaryWalkPos 0 ε (2 * r) := by
          rw [← hrec, binaryWalkPos_congr_fin hmr, binaryWalkPos_appendWord_of_le 0 u v le_rfl]
        rw [hpos, ← hmin_eq]
        exact h0
      · have hpos : binaryWalkPos 0 ε (j.val + 1) = binaryWalkPos 0 u (j.val + 1) := by
          rw [← hrec, binaryWalkPos_congr_fin hmr,
            binaryWalkPos_appendWord_of_le 0 u v (by omega)]
        have hjR : j.val + 1 ∈ R := mem_filter.mpr
          ⟨mem_Icc.mpr ⟨by omega, by rw [mem_Icc] at hr; omega⟩, hpos.trans hj0⟩
        have hle := Finset.min'_le R (j.val + 1) hjR
        omega
    obtain ⟨hcnt_uv, _⟩ := append_firstReturnZero_props hr hu_mem v
    have hv_cnt : originReturnCount v = k := by
      have hc : originReturnCount (e (appendWord u v)) = originReturnCount v + 1 := hcnt_uv
      rw [hrec, hcnt_ε] at hc
      omega
    exact ⟨(u, v), mem_product.mpr ⟨hu_mem, mem_filter.mpr ⟨mem_univ _, hv_cnt⟩⟩, hrec⟩

private abbrev hitTargetWords (m k : ℕ) : Finset (Fin (2 * m - k) → Bool) :=
  univ.filter fun w ↦ binaryWalkPos 0 w (2 * m - k) = (k : ℤ)

private lemma card_hitTargetWords (m k : ℕ) :
    (hitTargetWords m k).card = if k ≤ m then (2 * m - k).choose m else 0 := by
  split_ifs with hkm
  · have heq : hitTargetWords m k =
        univ.filter fun w : Fin (2 * m - k) → Bool ↦ #{i : Fin (2 * m - k) | w i = true} = m := by
      ext w
      simp only [hitTargetWords, mem_filter, mem_univ, true_and, binaryWalkPos_end]
      omega
    rw [heq, card_words_true_eq]
  · rw [card_eq_zero, eq_empty_iff_forall_notMem]
    intro w hw
    have hend : binaryWalkPos 0 w (2 * m - k) = (k : ℤ) := (mem_filter.mp hw).2
    rw [binaryWalkPos_end] at hend
    have hle : #{i : Fin (2 * m - k) | w i = true} ≤ 2 * m - k := by
      simpa using card_filter_le (univ : Finset (Fin (2 * m - k))) (fun i ↦ w i = true)
    omega

private def firstHitOneIdx {L : ℕ} (w : Fin L → Bool) : ℕ :=
  if h : ((Finset.Icc 1 L).filter (fun j ↦ binaryWalkPos 0 w j = 1)).Nonempty then
    (((Finset.Icc 1 L).filter (fun j ↦ binaryWalkPos 0 w j = 1)).min' h + 1) / 2
  else 0

private lemma append_firstHitOne_props {m k r : ℕ} (hr : r ∈ Finset.Icc 1 (m - k))
    {u : Fin (2 * r - 1) → Bool} (hu : u ∈ firstHitOneWords r)
    (v : Fin (2 * (m - r) - k) → Bool) :
    let hmr : (2 * r - 1) + (2 * (m - r) - k) = 2 * m - (k + 1) := by
      rw [mem_Icc] at hr; omega
    let w := Equiv.arrowCongr (finCongr hmr) (Equiv.refl Bool) (appendWord u v)
    (w ∈ hitTargetWords m (k + 1) ↔ v ∈ hitTargetWords (m - r) k) ∧ firstHitOneIdx w = r := by
  intro hmr w
  rw [mem_Icc] at hr
  rcases (mem_filter.mp hu).2 with ⟨hu_end, hu_avoid⟩
  have hpos (j : ℕ) : binaryWalkPos 0 w j = binaryWalkPos 0 (appendWord u v) j :=
    binaryWalkPos_congr_fin hmr 0 (appendWord u v) j
  have hend_w : binaryWalkPos 0 w (2 * m - (k + 1)) =
      1 + binaryWalkPos 0 v (2 * (m - r) - k) := by
    rw [hpos, ← hmr, binaryWalkPos_appendWord_add, hu_end, binaryWalkPos_eq_add_zero]
  have htarget_iff : w ∈ hitTargetWords m (k + 1) ↔ v ∈ hitTargetWords (m - r) k := by
    simp only [hitTargetWords, mem_filter, mem_univ, true_and, hend_w]
    omega
  set H := (Finset.Icc 1 (2 * m - (k + 1))).filter (fun j ↦ binaryWalkPos 0 w j = 1)
  have hmem_2r1 : 2 * r - 1 ∈ H := by
    refine mem_filter.mpr ⟨mem_Icc.mpr ⟨by omega, by omega⟩, ?_⟩
    rw [hpos, binaryWalkPos_appendWord_of_le 0 u v le_rfl, hu_end]
  have hne : H.Nonempty := ⟨2 * r - 1, hmem_2r1⟩
  have hmin : H.min' hne = 2 * r - 1 := by
    refine le_antisymm (Finset.min'_le H (2 * r - 1) hmem_2r1) ?_
    refine Finset.le_min' H hne (2 * r - 1) fun j hj ↦ ?_
    by_contra hlt
    rcases mem_filter.mp hj with ⟨hjI, hj1⟩
    rw [mem_Icc] at hjI
    rw [hpos, binaryWalkPos_appendWord_of_le 0 u v (by omega)] at hj1
    have hj_eq : j = (j - 1) + 1 := by omega
    rw [hj_eq] at hj1
    exact hu_avoid ⟨j - 1, by omega⟩ hj1
  refine ⟨htarget_iff, ?_⟩
  simp only [firstHitOneIdx]
  split_ifs with h
  · have hmin' :
        ((Finset.Icc 1 (2 * m - (k + 1))).filter (fun j ↦ binaryWalkPos 0 w j = 1)).min' h =
          2 * r - 1 := hmin
    rw [hmin']
    omega
  · exact absurd hne h

private lemma card_hitTargetWords_succ_recurrence (m k : ℕ) :
    (hitTargetWords m (k + 1)).card =
      ∑ r ∈ Finset.Icc 1 m, (firstHitOneWords r).card * (hitTargetWords (m - r) k).card := by
  by_cases hkm : k + 1 ≤ m
  · have hsum_ext : ∑ r ∈ Finset.Icc 1 m,
          (firstHitOneWords r).card * (hitTargetWords (m - r) k).card =
        ∑ r ∈ Finset.Icc 1 (m - k),
          (firstHitOneWords r).card * (hitTargetWords (m - r) k).card := by
      symm
      refine sum_subset (Icc_subset_Icc_right (by omega)) fun r hr hnot ↦ ?_
      rw [mem_Icc] at hr hnot
      rw [card_hitTargetWords (m - r) k, ite_eq_right_iff.mpr fun hle ↦ absurd hle (by omega),
        mul_zero]
    rw [hsum_ext]
    set L := 2 * m - (k + 1)
    set S : Finset (Fin L → Bool) := univ.filter fun w ↦ binaryWalkPos 0 w L = ((k + 1 : ℕ) : ℤ)
    have hbiUnion : S = (Finset.Icc 1 (m - k)).biUnion
        (fun r ↦ S.filter fun w ↦ firstHitOneIdx w = r) := by
      ext w
      simp only [mem_biUnion, mem_filter, mem_Icc]
      refine ⟨fun hw ↦ ⟨firstHitOneIdx w, ?_, hw, rfl⟩, fun ⟨_, _, hw, _⟩ ↦ hw⟩
      have hend : binaryWalkPos 0 w L = ((k + 1 : ℕ) : ℤ) := (mem_filter.mp hw).2
      obtain ⟨j₀, hj₀L, hj₀1⟩ := exists_eq_of_unit_step (f := binaryWalkPos 0 w) (a := 1)
        (r := L) (by simp) (by omega) (fun j _ ↦ abs_binaryWalkPos_succ_sub_le_one 0 w j)
      have hj₀_pos : 1 ≤ j₀ := by
        rcases eq_or_lt_of_le (Nat.zero_le j₀) with rfl | hpos
        · simp at hj₀1
        · exact hpos
      set H := (Finset.Icc 1 L).filter (fun j ↦ binaryWalkPos 0 w j = 1)
      have hne : H.Nonempty := ⟨j₀, mem_filter.mpr ⟨mem_Icc.mpr ⟨hj₀_pos, hj₀L⟩, hj₀1⟩⟩
      set τ := H.min' hne
      have hτ_mem : τ ∈ H := min'_mem H hne
      rcases mem_filter.mp hτ_mem with ⟨hτI, hτ1⟩
      rw [mem_Icc] at hτI
      have hτ_odd : 2 * (Finset.univ.filter (fun i : Fin L ↦ i.val < τ ∧ w i = true)).card =
          τ + 1 := by
        have hp := binaryWalkPos_zero_eq_two_mul_card_sub w hτI.2
        omega
      have hidx : firstHitOneIdx w = (τ + 1) / 2 := by
        simp only [firstHitOneIdx]
        split_ifs with h
        · rfl
        · exact absurd hne h
      rw [hidx]
      set r := (τ + 1) / 2
      have hτ_eq : τ = 2 * r - 1 := by omega
      refine ⟨by omega, ?_⟩
      have hsplit : τ + (L - τ) = L := by omega
      let eL : (Fin (τ + (L - τ)) → Bool) ≃ (Fin L → Bool) :=
        Equiv.arrowCongr (finCongr hsplit) (Equiv.refl Bool)
      set u := prefixWord (eL.symm w)
      set v := suffixWord (eL.symm w)
      have hw_eq : eL (appendWord u v) = w := by simp [u, v, appendWord_prefix_suffix]
      have hu_τ : binaryWalkPos 0 u τ = 1 := by
        have hp : binaryWalkPos 0 u τ = binaryWalkPos 0 w τ := by
          rw [← hw_eq, binaryWalkPos_congr_fin hsplit,
            binaryWalkPos_appendWord_of_le 0 u v le_rfl]
        exact hp.trans hτ1
      have hv_end : binaryWalkPos 0 v (L - τ) = (k : ℤ) := by
        have hadd := (congrArg (binaryWalkPos 0 (appendWord u v)) hsplit).symm.trans
          (binaryWalkPos_appendWord_add 0 u v (L - τ))
        rw [hu_τ, binaryWalkPos_eq_add_zero 1 v (L - τ)] at hadd
        have hp : binaryWalkPos 0 w L = 1 + binaryWalkPos 0 v (L - τ) := by
          rw [← hw_eq, binaryWalkPos_congr_fin hsplit, hadd]
        omega
      have hv_le : #{i : Fin (L - τ) | v i = true} ≤ L - τ := by
        simpa using card_filter_le (univ : Finset (Fin (L - τ))) (fun i ↦ v i = true)
      rw [binaryWalkPos_end] at hv_end
      omega
    have hdisj : (Finset.Icc 1 (m - k) : Set ℕ).PairwiseDisjoint
        (fun r ↦ S.filter fun w ↦ firstHitOneIdx w = r) := by
      intro r₁ _ r₂ _ hne
      simp only [Function.onFun, disjoint_filter]
      intro w _ h₁ h₂
      exact hne (h₁.symm.trans h₂)
    change S.card = _
    rw [hbiUnion, card_biUnion hdisj]
    refine sum_congr rfl fun r hr ↦ ?_
    rw [← card_product]
    have hmr : (2 * r - 1) + (2 * (m - r) - k) = L := by rw [mem_Icc] at hr; omega
    let e : (Fin ((2 * r - 1) + (2 * (m - r) - k)) → Bool) ≃ (Fin L → Bool) :=
      Equiv.arrowCongr (finCongr hmr) (Equiv.refl Bool)
    symm
    refine card_bij (fun p _ ↦ e (appendWord p.1 p.2)) ?_ ?_ ?_
    · intro p hp
      rcases mem_product.mp hp with ⟨hu, hv⟩
      obtain ⟨htiff, hidx⟩ := append_firstHitOne_props hr hu p.2
      exact mem_filter.mpr ⟨htiff.mpr hv, hidx⟩
    · intro p₁ _ p₂ _ heq
      have happ := e.injective heq
      have h1 : p₁.1 = p₂.1 := by
        rw [← prefixWord_appendWord p₁.1 p₁.2, ← prefixWord_appendWord p₂.1 p₂.2, happ]
      have h2 : p₁.2 = p₂.2 := by
        rw [← suffixWord_appendWord p₁.1 p₁.2, ← suffixWord_appendWord p₂.1 p₂.2, happ]
      exact Prod.ext h1 h2
    · intro w hw
      rcases mem_filter.mp hw with ⟨hwS, hidx⟩
      set u := prefixWord (e.symm w)
      set v := suffixWord (e.symm w)
      have hrec : e (appendWord u v) = w := by simp [u, v, appendWord_prefix_suffix]
      have hend : binaryWalkPos 0 w L = ((k + 1 : ℕ) : ℤ) := (mem_filter.mp hwS).2
      obtain ⟨j₀, hj₀L, hj₀1⟩ := exists_eq_of_unit_step (f := binaryWalkPos 0 w) (a := 1)
        (r := L) (by simp) (by omega) (fun j _ ↦ abs_binaryWalkPos_succ_sub_le_one 0 w j)
      have hj₀_pos : 1 ≤ j₀ := by
        rcases eq_or_lt_of_le (Nat.zero_le j₀) with rfl | hpos
        · simp at hj₀1
        · exact hpos
      set H := (Finset.Icc 1 L).filter (fun j ↦ binaryWalkPos 0 w j = 1)
      have hne : H.Nonempty := ⟨j₀, mem_filter.mpr ⟨mem_Icc.mpr ⟨hj₀_pos, hj₀L⟩, hj₀1⟩⟩
      rcases mem_filter.mp (min'_mem H hne) with ⟨hτI, hτ1⟩
      have hτ_odd :
          2 * (Finset.univ.filter (fun i : Fin L ↦ i.val < H.min' hne ∧ w i = true)).card =
            H.min' hne + 1 := by
        have hp := binaryWalkPos_zero_eq_two_mul_card_sub w (mem_Icc.mp hτI).2
        omega
      have hidx_eq : (H.min' hne + 1) / 2 = r := by
        have hd : firstHitOneIdx w = (H.min' hne + 1) / 2 := by
          simp only [firstHitOneIdx]
          split_ifs with h
          · rfl
          · exact absurd hne h
        omega
      have hmin_eq : H.min' hne = 2 * r - 1 := by rw [mem_Icc] at hr; omega
      have hu_mem : u ∈ firstHitOneWords r := by
        refine mem_filter.mpr ⟨mem_univ _, ?_, fun j hj1 ↦ ?_⟩
        · have hp : binaryWalkPos 0 u (2 * r - 1) = binaryWalkPos 0 w (2 * r - 1) := by
            rw [← hrec, binaryWalkPos_congr_fin hmr,
              binaryWalkPos_appendWord_of_le 0 u v le_rfl]
          rw [hp, ← hmin_eq]
          exact hτ1
        · have hp : binaryWalkPos 0 w (j.val + 1) = binaryWalkPos 0 u (j.val + 1) := by
            rw [← hrec, binaryWalkPos_congr_fin hmr,
              binaryWalkPos_appendWord_of_le 0 u v (by omega)]
          have hjH : j.val + 1 ∈ H := mem_filter.mpr
            ⟨mem_Icc.mpr ⟨by omega, by rw [mem_Icc] at hr; omega⟩, hp.trans hj1⟩
          have hle := Finset.min'_le H (j.val + 1) hjH
          omega
      obtain ⟨htiff, _⟩ := append_firstHitOne_props hr hu_mem v
      have hv_mem : v ∈ hitTargetWords (m - r) k := htiff.mp (by rwa [hrec])
      exact ⟨(u, v), mem_product.mpr ⟨hu_mem, hv_mem⟩, hrec⟩
  · rw [card_hitTargetWords m (k + 1), ite_eq_right_iff.mpr fun hle ↦ absurd hle hkm]
    symm
    refine sum_eq_zero fun r hr ↦ ?_
    rw [mem_Icc] at hr
    rw [card_hitTargetWords (m - r) k, ite_eq_right_iff.mpr fun hle ↦ absurd hle (by omega),
      mul_zero]

/-- **Exact Origin-Return Distribution** (combinatorial count): among the `2 ^ (2 * m)` binary
step words of even length `2 * m`, the number with `originReturnCount ε = k` equals
`2 ^ k * (2 * m - k).choose m` for `k ≤ m` and `0` for `m < k`. -/
theorem card_originReturnCount_two_mul (m k : ℕ) :
    #{ε : Fin (2 * m) → Bool | originReturnCount ε = k} =
      if k ≤ m then 2 ^ k * (2 * m - k).choose m else 0 := by
  have hmain : ∀ k m : ℕ, #{ε : Fin (2 * m) → Bool | originReturnCount ε = k} =
      2 ^ k * (hitTargetWords m k).card := by
    intro k₀
    induction k₀ with
    | zero =>
      intro m₀
      rw [card_originReturnCount_zero, card_hitTargetWords m₀ 0]
      simp
    | succ k₀ ih =>
      intro m₀
      rw [card_originReturnCount_succ_recurrence, card_hitTargetWords_succ_recurrence, mul_sum]
      refine sum_congr rfl fun r hr ↦ ?_
      rw [card_firstReturnZeroWords_eq_two_mul (mem_Icc.mp hr).1, ih (m₀ - r), pow_succ]
      ring
  rw [hmain k m, card_hitTargetWords, mul_ite, mul_zero]

/-- Uncluttered form of `card_originReturnCount_two_mul` for `k ≤ 2 * m` (since
`(2 * m - k).choose m = 0` automatically whenever `m < k ≤ 2 * m`). -/
theorem card_originReturnCount_two_mul_of_le {m k : ℕ} (hk : k ≤ 2 * m) :
    #{ε : Fin (2 * m) → Bool | originReturnCount ε = k} = 2 ^ k * (2 * m - k).choose m := by
  rw [card_originReturnCount_two_mul]
  split_ifs with hkm
  · rfl
  · rw [Nat.choose_eq_zero_of_lt (by omega : 2 * m - k < m), mul_zero]

/-- Exact combinatorial count of binary words of even length `2 * m` with `k + 1` total visits to
`0` on `{0, …, 2 * m}`. -/
theorem card_originVisitCount_two_mul (m k : ℕ) :
    #{ε : Fin (2 * m) → Bool | originVisitCount ε = k + 1} =
      if k ≤ m then 2 ^ k * (2 * m - k).choose m else 0 := by
  rw [← card_originReturnCount_two_mul]
  congr 1
  ext ε
  simp

end Combinatorics

/-! ### Fair-Bernoulli measure corollaries and sharpness witnesses -/

section MeasureCorollaries

private lemma pi_bernoulliMeasure_filter_of_half {n : ℕ} {p : unitInterval}
    (hp : (p : ℝ) = 1 / 2) (Q : (Fin n → Bool) → Prop) [DecidablePred Q] :
    (Measure.pi fun _ : Fin n ↦ bernoulliMeasure true false p) {ε | Q ε} =
      #{ε : Fin n → Bool | Q ε} • ENNReal.ofReal ((1 / 2 : ℝ) ^ n) := by
  set F : Finset (Fin n → Bool) := univ.filter Q
  have hset : {ε : Fin n → Bool | Q ε} = (F : Set (Fin n → Bool)) := by ext ε; simp [F]
  rw [hset, ← sum_measure_singleton]
  have hsing (ε : Fin n → Bool) :
      (Measure.pi fun _ : Fin n ↦ bernoulliMeasure true false p) {ε} =
        ENNReal.ofReal ((1 / 2 : ℝ) ^ n) := by
    rw [pi_bernoulliMeasure_singleton, hp, show (1 : ℝ) - 1 / 2 = 1 / 2 by norm_num, ← pow_add]
    have hle : #{j : Fin n | ε j = true} ≤ n := by
      simpa using card_filter_le (univ : Finset (Fin n)) (fun j : Fin n ↦ ε j = true)
    rw [Nat.add_sub_of_le hle]
  rw [sum_congr rfl fun ε _ ↦ hsing ε, sum_const]

/-- `ℝ≥0∞` product fair-Bernoulli measure of `{ε : Fin n → Bool | originReturnCount ε = k}` at
even horizon `n` and `k ≤ n`. -/
theorem measure_originReturnCount_even {n : ℕ} (hn : Even n) {k : ℕ} (hk : k ≤ n)
    {p : unitInterval} (hp : (p : ℝ) = 1 / 2) :
    (Measure.pi fun _ : Fin n ↦ bernoulliMeasure true false p) {ε | originReturnCount ε = k} =
      ENNReal.ofReal ((1 / (2 : ℝ) ^ (n - k)) * (Nat.choose (n - k) (n / 2) : ℝ)) := by
  obtain ⟨m, hm⟩ := hn
  have h2m : n = 2 * m := by omega
  subst h2m
  rw [pi_bernoulliMeasure_filter_of_half hp, card_originReturnCount_two_mul_of_le hk,
    nsmul_eq_mul, ← ENNReal.ofReal_natCast,
    ← ENNReal.ofReal_mul (Nat.cast_nonneg _)]
  congr 1
  have hdiv : (2 * m) / 2 = m := by omega
  rw [hdiv, Nat.cast_mul, Nat.cast_pow, Nat.cast_ofNat]
  have hpow : (2 : ℝ) ^ (2 * m) = (2 : ℝ) ^ (2 * m - k) * (2 : ℝ) ^ k := by
    rw [← pow_add, Nat.sub_add_cancel hk]
  have h2k : (2 : ℝ) ^ k ≠ 0 := pow_ne_zero k (by norm_num)
  rw [one_div_pow, hpow]
  field_simp [h2k]

/-- Unrestricted `Measure.real` probability of `{ε | originReturnCount ε = k}` on `Fin (2 * m)`
for fair-Bernoulli steps `(p : ℝ) = 1 / 2`. -/
theorem measureReal_originReturnCount_two_mul (m k : ℕ) {p : unitInterval}
    (hp : (p : ℝ) = 1 / 2) :
    (Measure.pi fun _ : Fin (2 * m) ↦ bernoulliMeasure true false p).real
        {ε | originReturnCount ε = k} =
      if k ≤ m then (1 / (2 : ℝ) ^ (2 * m - k)) * (Nat.choose (2 * m - k) m : ℝ) else 0 := by
  rw [measureReal_def, pi_bernoulliMeasure_filter_of_half hp, card_originReturnCount_two_mul]
  split_ifs with hkm
  · rw [nsmul_eq_mul, ENNReal.toReal_mul, ENNReal.toReal_natCast,
      ENNReal.toReal_ofReal (by positivity), Nat.cast_mul, Nat.cast_pow, Nat.cast_ofNat]
    have hpow : (2 : ℝ) ^ (2 * m) = (2 : ℝ) ^ (2 * m - k) * (2 : ℝ) ^ k := by
      rw [← pow_add, Nat.sub_add_cancel (by omega)]
    have h2k : (2 : ℝ) ^ k ≠ 0 := pow_ne_zero k (by norm_num)
    rw [one_div_pow, hpow]
    field_simp [h2k]
  · simp

/-- **Exact Fair-Bernoulli Origin-Return Probability** at even horizon `n` (`k ≤ n`):
`P(originReturnCount = k) = (1 / 2 ^ (n - k)) * (n - k).choose (n / 2)`. -/
theorem measureReal_originReturnCount_even {n : ℕ} (hn : Even n) {k : ℕ} (hk : k ≤ n)
    {p : unitInterval} (hp : (p : ℝ) = 1 / 2) :
    (Measure.pi fun _ : Fin n ↦ bernoulliMeasure true false p).real
        {ε | originReturnCount ε = k} =
      (1 / (2 : ℝ) ^ (n - k)) * (Nat.choose (n - k) (n / 2) : ℝ) := by
  rw [measureReal_def, measure_originReturnCount_even hn hk hp,
    ENNReal.toReal_ofReal (by positivity)]

/-- **Exact Fair-Bernoulli Origin-Visit Probability** at even horizon `n` (`k ≤ n`):
`P(originVisitCount = k + 1) = (1 / 2 ^ (n - k)) * (n - k).choose (n / 2)`. -/
theorem measureReal_originVisitCount_even {n : ℕ} (hn : Even n) {k : ℕ} (hk : k ≤ n)
    {p : unitInterval} (hp : (p : ℝ) = 1 / 2) :
    (Measure.pi fun _ : Fin n ↦ bernoulliMeasure true false p).real
        {ε | originVisitCount ε = k + 1} =
      (1 / (2 : ℝ) ^ (n - k)) * (Nat.choose (n - k) (n / 2) : ℝ) := by
  have hset : ({ε : Fin n → Bool | originVisitCount ε = k + 1}) =
      {ε : Fin n → Bool | originReturnCount ε = k} := by
    ext ε; simp
  rw [hset, measureReal_originReturnCount_even hn hk hp]

private lemma card_true_snoc {n : ℕ} (η : Fin n → Bool) (b : Bool) :
    #{j : Fin (n + 1) | Fin.snoc (α := fun _ ↦ Bool) η b j = true} =
      #{i : Fin n | η i = true} + (if b then 1 else 0) := by
  have hsplit : ({j : Fin (n + 1) | Fin.snoc (α := fun _ ↦ Bool) η b j = true} :
      Finset (Fin (n + 1))) =
      (({i : Fin n | η i = true} : Finset (Fin n)).map
        ⟨Fin.castSucc, Fin.castSucc_injective n⟩) ∪
        (if b then {Fin.last n} else ∅) := by
    ext j
    refine Fin.lastCases ?_ (fun i ↦ ?_) j
    · cases b <;> simp [Fin.castSucc_ne_last]
    · cases b <;> simp [Fin.castSucc_ne_last]
  have hdisj : Disjoint
      (({i : Fin n | η i = true} : Finset (Fin n)).map ⟨Fin.castSucc, Fin.castSucc_injective n⟩)
      (if b then ({Fin.last n} : Finset (Fin (n + 1))) else ∅) := by
    cases b <;> simp [Fin.castSucc_ne_last]
  rw [hsplit, card_union_of_disjoint hdisj, card_map]
  cases b <;> simp

private lemma measure_pi_castSucc_preimage {n : ℕ} (p : unitInterval)
    (Q : (Fin n → Bool) → Prop) :
    (Measure.pi fun _ : Fin (n + 1) ↦ bernoulliMeasure true false p)
        {ε | Q (fun i ↦ ε i.castSucc)} =
      (Measure.pi fun _ : Fin n ↦ bernoulliMeasure true false p) {η | Q η} := by
  classical
  set F : Finset (Fin n → Bool) := univ.filter Q
  set F' : Finset (Fin (n + 1) → Bool) := univ.filter fun ε ↦ Q (fun i ↦ ε i.castSucc)
  have hset : {η : Fin n → Bool | Q η} = (F : Set (Fin n → Bool)) := by ext η; simp [F]
  have hset' : {ε : Fin (n + 1) → Bool | Q (fun i ↦ ε i.castSucc)} =
      (F' : Set (Fin (n + 1) → Bool)) := by ext ε; simp [F']
  rw [hset, hset', ← sum_measure_singleton, ← sum_measure_singleton]
  have hbij : ∑ ε ∈ F', (Measure.pi fun _ : Fin (n + 1) ↦ bernoulliMeasure true false p) {ε} =
      ∑ x ∈ F ×ˢ (univ : Finset Bool),
        (Measure.pi fun _ : Fin (n + 1) ↦ bernoulliMeasure true false p)
          {Fin.snoc (α := fun _ ↦ Bool) x.1 x.2} := by
    symm
    refine sum_bij (fun x _ ↦ Fin.snoc (α := fun _ ↦ Bool) x.1 x.2) ?_ ?_ ?_ (fun _ _ ↦ rfl)
    · intro x hx
      have hQ : Q x.1 := (mem_filter.mp (mem_product.mp hx).1).2
      exact mem_filter.mpr ⟨mem_univ _, by simpa using hQ⟩
    · intro x₁ _ x₂ _ h
      have h1 : x₁.1 = x₂.1 := by
        ext i; simpa using congrFun h i.castSucc
      have h2 : x₁.2 = x₂.2 := by
        simpa using congrFun h (Fin.last n)
      exact Prod.ext h1 h2
    · intro ε hε
      refine ⟨(fun i ↦ ε i.castSucc, ε (Fin.last n)),
        mem_product.mpr ⟨mem_filter.mpr ⟨mem_univ _, (mem_filter.mp hε).2⟩, mem_univ _⟩,
        Fin.snoc_init_self ε⟩
  rw [hbij, sum_product]
  refine sum_congr rfl fun η _ ↦ ?_
  dsimp only
  have huniv_bool : (univ : Finset Bool) = {true, false} := by decide
  rw [huniv_bool, sum_pair (by decide : (true : Bool) ≠ false), pi_bernoulliMeasure_singleton,
    pi_bernoulliMeasure_singleton, pi_bernoulliMeasure_singleton,
    card_true_snoc η true, card_true_snoc η false]
  simp only [ite_true, Bool.false_eq_true, ite_false, add_zero]
  set u := #{i : Fin n | η i = true}
  have hu : u ≤ n := by
    simpa [u] using card_filter_le (univ : Finset (Fin n)) (fun i ↦ η i = true)
  have hsub1 : n + 1 - (u + 1) = n - u := by omega
  have hsub2 : n + 1 - u = n - u + 1 := by omega
  rw [hsub1, hsub2]
  have hp0 : 0 ≤ (p : ℝ) := p.property.1
  have hp1 : 0 ≤ 1 - (p : ℝ) := sub_nonneg.mpr p.property.2
  rw [← ENNReal.ofReal_add (by positivity) (by positivity)]
  congr 1
  ring

/-- Odd-horizon parity invariance for `originReturnCount` under any product Bernoulli measure:
the distribution at horizon `2 * m + 1` equals the distribution at horizon `2 * m`. -/
theorem measureReal_originReturnCount_two_mul_add_one (m k : ℕ) (p : unitInterval) :
    (Measure.pi fun _ : Fin (2 * m + 1) ↦ bernoulliMeasure true false p).real
        {ε | originReturnCount ε = k} =
      (Measure.pi fun _ : Fin (2 * m) ↦ bernoulliMeasure true false p).real
        {ε | originReturnCount ε = k} := by
  have hset : ({ε : Fin (2 * m + 1) → Bool | originReturnCount ε = k}) =
      {ε : Fin (2 * m + 1) → Bool | originReturnCount (fun i ↦ ε i.castSucc) = k} := by
    ext ε; rw [Set.mem_ofPred_eq, Set.mem_ofPred_eq, originReturnCount_two_mul_add_one]
  rw [measureReal_def, measureReal_def, hset,
    measure_pi_castSucc_preimage p (fun η ↦ originReturnCount η = k)]

/-- Odd-horizon parity invariance for `originVisitCount` under any product Bernoulli measure:
the distribution at horizon `2 * m + 1` equals the distribution at horizon `2 * m`. -/
theorem measureReal_originVisitCount_two_mul_add_one (m k : ℕ) (p : unitInterval) :
    (Measure.pi fun _ : Fin (2 * m + 1) ↦ bernoulliMeasure true false p).real
        {ε | originVisitCount ε = k} =
      (Measure.pi fun _ : Fin (2 * m) ↦ bernoulliMeasure true false p).real
        {ε | originVisitCount ε = k} := by
  have hset : ({ε : Fin (2 * m + 1) → Bool | originVisitCount ε = k}) =
      {ε : Fin (2 * m + 1) → Bool | originVisitCount (fun i ↦ ε i.castSucc) = k} := by
    ext ε; rw [Set.mem_ofPred_eq, Set.mem_ofPred_eq, originVisitCount_two_mul_add_one]
  rw [measureReal_def, measureReal_def, hset,
    measure_pi_castSucc_preimage p (fun η ↦ originVisitCount η = k)]

/-- Concrete `n = 4` non-vacuity witness: for fair coin flips `(p : ℝ) = 1 / 2`, the origin-return
probabilities for `k = 0, 1, 2` equal `3 / 8, 3 / 8, 1 / 4`, summing to `1`. -/
theorem measureReal_originReturnCount_four {p : unitInterval} (hp : (p : ℝ) = 1 / 2) :
    (Measure.pi fun _ : Fin 4 ↦ bernoulliMeasure true false p).real
        {ε | originReturnCount ε = 0} = 3 / 8 ∧
    (Measure.pi fun _ : Fin 4 ↦ bernoulliMeasure true false p).real
        {ε | originReturnCount ε = 1} = 3 / 8 ∧
    (Measure.pi fun _ : Fin 4 ↦ bernoulliMeasure true false p).real
        {ε | originReturnCount ε = 2} = 1 / 4 ∧
    (3 / 8 : ℝ) + 3 / 8 + 1 / 4 = 1 := by
  have hev : Even 4 := ⟨2, rfl⟩
  have h0 := measureReal_originReturnCount_even hev (k := 0) (by omega) hp
  have h1 := measureReal_originReturnCount_even hev (k := 1) (by omega) hp
  have h2 := measureReal_originReturnCount_even hev (k := 2) (by omega) hp
  have hc0 : Nat.choose 4 2 = 6 := by decide
  have hc1 : Nat.choose 3 2 = 3 := by decide
  have hc2 : Nat.choose 2 2 = 1 := by decide
  refine ⟨?_, ?_, ?_, by norm_num⟩
  · simp only [Nat.sub_zero, show 4 / 2 = 2 by rfl, hc0] at h0
    linarith
  · simp only [show 4 - 1 = 3 by rfl, show 4 / 2 = 2 by rfl, hc1] at h1
    linarith
  · simp only [show 4 - 2 = 2 by rfl, show 4 / 2 = 2 by rfl, hc2] at h2
    linarith

/-- Sharpness of the `Even n` hypothesis in `measureReal_originReturnCount_even`: at odd horizon
`n = 1` and `k = 0` with `(p : ℝ) = 1 / 2`, `P(originReturnCount = 0) = 1`, whereas the formal
even-horizon expression `(1 / 2 ^ (1 - 0)) * (1 - 0).choose (1 / 2)` evaluates to `1 / 2 ≠ 1`. -/
theorem measureReal_originReturnCount_one_ne {p : unitInterval} (hp : (p : ℝ) = 1 / 2) :
    (Measure.pi fun _ : Fin 1 ↦ bernoulliMeasure true false p).real
        {ε | originReturnCount ε = 0} ≠
      (1 / (2 : ℝ) ^ (1 - 0)) * (Nat.choose (1 - 0) (1 / 2) : ℝ) := by
  have hlhs : (Measure.pi fun _ : Fin 1 ↦ bernoulliMeasure true false p).real
      {ε | originReturnCount ε = 0} = 1 := by
    have h1 := measureReal_originReturnCount_two_mul_add_one 0 0 p
    have h0 := measureReal_originReturnCount_even (Even.zero) (k := 0) le_rfl hp
    simp only [Nat.sub_zero, Nat.zero_div, Nat.choose_self,
      Nat.cast_one, pow_zero, div_self (one_ne_zero' ℝ), mul_one] at h0
    simpa using h1.trans h0
  rw [hlhs]
  have hc : Nat.choose 1 0 = 1 := by decide
  simp only [Nat.sub_zero, show 1 / 2 = 0 by rfl, hc, Nat.cast_one, pow_one, mul_one]
  norm_num

end MeasureCorollaries

end ProbabilityTheory
