module

public import PaperLib.Combinatorics.SimpleGraph.AlspachCycle.ZigZagOrbit
public import PaperLib.Combinatorics.SimpleGraph.CycleDecomposition

import Mathlib.Algebra.BigOperators.Intervals
import Mathlib.Data.Finset.Interval
import Mathlib.Data.Nat.GCD.Basic
import Mathlib.Data.ZMod.QuotientRing
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Zify

/-!
# Even-Cycle Decompositions in the Base Range

This module establishes the base range `4 ≤ m ≤ n < 2 * m` of the even Alspach–Gavlas cycle
decomposition theorem: for every even integer `m ≥ 4`, every finite vertex type `V` of even order
`n` with `m ≤ n < 2 * m` and `m ∣ n * (n - 2) / 2`, and every `1`-factor `I` of `completeGraph V`,
the graph `completeGraph V \ I` admits a `C_m`-decomposition.

## Main definitions

* `PaperLib.SimpleGraph.evenBaseSeqR`, `PaperLib.SimpleGraph.evenBaseSeqSign`: zero-sum signed
  base difference sequences of length `a ≥ 3` modulo `s ≥ a + 1`.
* `PaperLib.SimpleGraph.evenCoprimeX`, `PaperLib.SimpleGraph.evenCoprimeY`,
  `PaperLib.SimpleGraph.evenCoprimeZ`: coprime quotient triple on `{0, ..., b - 1}`.

## Main results

* `PaperLib.SimpleGraph.evenBaseSeq_sum_zero`, `PaperLib.SimpleGraph.evenBaseSeq_partialSums_inj`:
  the signed base sequence sums to zero and its partial sums are pairwise distinct modulo `s`.
* `PaperLib.SimpleGraph.evenCoprimeTriple_inj`,
  `PaperLib.SimpleGraph.evenCoprimeTriple_coprime`: injectivity and coprimality of the quotient
  triple modulo `2 * b`.
* `PaperLib.SimpleGraph.even_cycle_decomp_base_range`: even base-range `C_m`-decomposition of
  `completeGraph V \ I` for `m ≤ Fintype.card V < 2 * m`.

## References

* B. Alspach and H. Gavlas, *Cycle decompositions of $K_n$ and $K_n - I$*, J. Combin. Theory
  Ser. B **81** (2001), no. 1, 77–99.
* Jehyun Lee, Melissa Keranen, *Uniformly resolvable decompositions of $K_v$ into $1$-factors
  and odd $n$-star factors*, arXiv:2504.15148 (2025) (source licensed under CC BY 4.0).
-/

public section

namespace PaperLib.SimpleGraph

open _root_.SimpleGraph

/-! ### Zero-Sum Signed Base Sequences Modulo `s` -/

/-- The residue `r_i ∈ {1, ..., s - 1}` of the zero-sum signed base sequence of length `a ≥ 3`
modulo `s ≥ a + 1`, defined across the six cases of `a mod 4` and `s = a + 1` vs `s ≥ a + 2`. -/
def evenBaseSeqR (a s : ℕ) (i : Fin a) : ℕ :=
  let u := a / 4
  if a % 4 = 0 then
    if i.val = a - 1 then 2 * u else if i.val < 2 * u - 1 then i.val + 1 else i.val + 2
  else if a % 4 = 3 then
    if i.val = a - 1 then 2 * u + 2 else if i.val < 2 * u + 1 then i.val + 1 else i.val + 2
  else if a % 4 = 2 then
    if a + 2 ≤ s then
      if i.val = a - 1 then 2 * u + 3 else if i.val = a - 2 then a + 1
      else if i.val < 2 * u + 2 then i.val + 1 else i.val + 2
    else if i.val = a - 1 then 2 * u + 1 else i.val + 1
  else if a + 2 ≤ s then
    if i.val = a - 1 then 2 * u + 2 else if i.val = a - 2 then a + 1
    else if i.val < 2 * u + 1 then i.val + 1 else i.val + 2
  else if i.val = a - 1 then 2 * u else i.val + 1

/-- The sign `σ_i ∈ {+1, -1}` of the zero-sum signed base sequence of length `a`: alternating
`(-1)^i` for `i < a - 1`, and `-1` (resp. `+1`) at `i = a - 1` when `a` is even (resp. odd). -/
def evenBaseSeqSign (a : ℕ) (i : Fin a) : ℤ :=
  if i.val = a - 1 then if Even a then -1 else 1
  else if Even i.val then 1 else -1

/-- Every sign in `evenBaseSeqSign` lies in `{+1, -1}`. -/
theorem evenBaseSeqSign_eq_pm_one (a : ℕ) (i : Fin a) :
    evenBaseSeqSign a i = 1 ∨ evenBaseSeqSign a i = -1 := by
  unfold evenBaseSeqSign; split_ifs <;> simp

/-- The initial residue of the zero-sum signed base sequence is always `1`. -/
@[simp]
theorem evenBaseSeqR_zero {a s : ℕ} (ha : 3 ≤ a) :
    evenBaseSeqR a s ⟨0, by omega⟩ = 1 := by
  unfold evenBaseSeqR; dsimp only; split_ifs <;> omega

/-- The initial sign of the zero-sum signed base sequence is `+1`. -/
@[simp]
theorem evenBaseSeqSign_zero {a : ℕ} (ha : 2 ≤ a) :
    evenBaseSeqSign a ⟨0, by omega⟩ = 1 := by
  simp only [evenBaseSeqSign, show (0 : ℕ) ≠ a - 1 by omega, Even.zero, ↓reduceIte]

/-- The final sign of the zero-sum signed base sequence is `-1` (even `a`) or `+1` (odd `a`). -/
@[simp]
theorem evenBaseSeqSign_last {a : ℕ} (ha : 1 ≤ a) :
    evenBaseSeqSign a ⟨a - 1, by omega⟩ = if Even a then -1 else 1 := by
  simp only [evenBaseSeqSign, ↓reduceIte]

/-- Every residue in `evenBaseSeqR a s` lies in `{1, ..., s - 1}` when `a ≥ 3` and `s ≥ a + 1`. -/
theorem evenBaseSeqR_range {a s : ℕ} (ha : 3 ≤ a) (hs : a + 1 ≤ s) (i : Fin a) :
    1 ≤ evenBaseSeqR a s i ∧ evenBaseSeqR a s i < s := by
  have hi := i.isLt
  unfold evenBaseSeqR; dsimp only; split_ifs <;> omega

private lemma sum_Ico_alt_linear (k n c : ℕ) :
    (Finset.Ico k (k + 2 * n)).sum
      (fun i ↦ (if Even i then (1 : ℤ) else -1) * ((i : ℤ) + (c : ℤ))) =
      if Even k then -(n : ℤ) else (n : ℤ) := by
  induction n with
  | zero => simp
  | succ n ih =>
    have hsplit : k + 2 * (n + 1) = (k + 2 * n) + 1 + 1 := by omega
    rw [hsplit, Finset.sum_Ico_succ_top (by omega), Finset.sum_Ico_succ_top (by omega), ih]
    by_cases hk : Even k
    · have h1 : Even (k + 2 * n) := by obtain ⟨t, rfl⟩ := hk; exact ⟨t + n, by omega⟩
      have h2 : ¬ Even (k + 2 * n + 1) := by obtain ⟨t, rfl⟩ := hk; rw [Nat.even_iff]; omega
      simp only [hk, h1, h2, ↓reduceIte]; push_cast; ring
    · have h1 : ¬ Even (k + 2 * n) := by rw [Nat.even_iff] at hk ⊢; omega
      have h2 : Even (k + 2 * n + 1) := by rw [Nat.even_iff] at hk ⊢; omega
      simp only [hk, h1, h2, ↓reduceIte]; push_cast; ring

private lemma sum_Ico_alt_const (k n : ℕ) :
    (Finset.Ico k (k + 2 * n)).sum (fun i ↦ if Even i then (1 : ℤ) else -1) = 0 := by
  induction n with
  | zero => simp
  | succ n ih =>
    have hsplit : k + 2 * (n + 1) = (k + 2 * n) + 1 + 1 := by omega
    rw [hsplit, Finset.sum_Ico_succ_top (by omega), Finset.sum_Ico_succ_top (by omega), ih]
    by_cases hk : Even (k + 2 * n)
    · have h2 : ¬ Even (k + 2 * n + 1) := by obtain ⟨t, ht⟩ := hk; rw [Nat.even_iff]; omega
      simp only [hk, h2, ↓reduceIte]; ring
    · have h2 : Even (k + 2 * n + 1) := by rw [Nat.even_iff] at hk ⊢; omega
      simp only [hk, h2, ↓reduceIte]; ring

/-- The sum of the signs `evenBaseSeqSign a` is `0` when `a` is even and `1` when `a` is odd. -/
theorem evenBaseSeqSign_sum {a : ℕ} (ha : 3 ≤ a) :
    Finset.univ.sum (evenBaseSeqSign a) = if Even a then 0 else 1 := by
  let g : ℕ → ℤ := fun i ↦ if hi : i < a then evenBaseSeqSign a ⟨i, hi⟩ else 0
  have h1 : Finset.univ.sum (evenBaseSeqSign a) = (Finset.range a).sum g := by
    rw [← Fin.sum_univ_eq_sum_range g a]
    exact Finset.sum_congr rfl fun i _ ↦ by simp only [g, i.isLt, ↓reduceDIte]
  have hrng : Finset.range a = Finset.range ((a - 1) + 1) := by congr 1; omega
  rw [h1, hrng, Finset.sum_range_succ]
  have hlast : g (a - 1) = if Even a then -1 else 1 := by
    simp only [g, show a - 1 < a by omega, ↓reduceDIte, evenBaseSeqSign, ↓reduceIte]
  have hinit : (Finset.range (a - 1)).sum g =
      (Finset.Ico 0 (a - 1)).sum (fun i ↦ if Even i then (1 : ℤ) else -1) := by
    rw [Nat.Ico_zero_eq_range]
    refine Finset.sum_congr rfl fun i hi ↦ ?_
    rw [Finset.mem_range] at hi
    simp only [g, show i < a by omega, ↓reduceDIte, evenBaseSeqSign,
      show i ≠ a - 1 by omega, ↓reduceIte]
  change (Finset.range (a - 1)).sum g + g (a - 1) = _
  rw [hlast, hinit]
  by_cases he : Even a
  · obtain ⟨t, ht⟩ := he
    have hsplit : a - 1 = 0 + 2 * (t - 1) + 1 := by omega
    rw [hsplit, Finset.sum_Ico_succ_top (by omega), sum_Ico_alt_const]
    have hev0 : Even (0 + 2 * (t - 1)) := ⟨t - 1, by omega⟩
    have hea : Even a := ⟨t, ht⟩
    simp only [hev0, hea, ↓reduceIte]; ring
  · have hodd : a % 2 = 1 := by rw [Nat.even_iff] at he; omega
    rw [show a - 1 = 0 + 2 * (a / 2) by omega, sum_Ico_alt_const]
    simp only [he, ↓reduceIte]; ring

private def evenBaseSeqRNat (a s i : ℕ) : ℕ :=
  if hi : i < a then evenBaseSeqR a s ⟨i, hi⟩ else 0

private lemma evenBaseSeq_sum_init {a s : ℕ} (ha : 3 ≤ a) :
    Finset.univ.sum (fun i : Fin a ↦ evenBaseSeqSign a i * (evenBaseSeqR a s i : ℤ)) =
      (Finset.Ico 0 (a - 1)).sum
        (fun i ↦ (if Even i then (1 : ℤ) else -1) * (evenBaseSeqRNat a s i : ℤ)) +
      (if Even a then (-1 : ℤ) else 1) * (evenBaseSeqRNat a s (a - 1) : ℤ) := by
  let g : ℕ → ℤ := fun i ↦
    if hi : i < a then evenBaseSeqSign a ⟨i, hi⟩ * (evenBaseSeqR a s ⟨i, hi⟩ : ℤ) else 0
  have h1 : Finset.univ.sum (fun i : Fin a ↦ evenBaseSeqSign a i * (evenBaseSeqR a s i : ℤ)) =
      (Finset.range a).sum g := by
    rw [← Fin.sum_univ_eq_sum_range g a]
    exact Finset.sum_congr rfl fun i _ ↦ by simp only [g, i.isLt, ↓reduceDIte]
  have hrng : Finset.range a = Finset.range ((a - 1) + 1) := by congr 1; omega
  rw [h1, hrng, Finset.sum_range_succ, ← Nat.Ico_zero_eq_range]
  congr 1
  · refine Finset.sum_congr rfl fun i hi ↦ ?_
    rw [Finset.mem_Ico] at hi
    simp only [evenBaseSeqRNat, show i < a by omega, ↓reduceDIte, evenBaseSeqSign,
      show i ≠ a - 1 by omega, ↓reduceIte]
  · simp only [evenBaseSeqRNat, show a - 1 < a by omega, ↓reduceDIte, evenBaseSeqSign, ↓reduceIte]

private lemma sum_Ico_alt_congr {a s k₁ k₂ c : ℕ}
    (h : ∀ i, k₁ ≤ i → i < k₂ → ∃ hi : i < a, evenBaseSeqR a s ⟨i, hi⟩ = i + c) :
    (Finset.Ico k₁ k₂).sum
      (fun i ↦ (if Even i then (1 : ℤ) else -1) * (evenBaseSeqRNat a s i : ℤ)) =
      (Finset.Ico k₁ k₂).sum
        (fun i ↦ (if Even i then (1 : ℤ) else -1) * ((i : ℤ) + (c : ℤ))) :=
  Finset.sum_congr rfl fun i hi ↦ by
    rw [Finset.mem_Ico] at hi
    obtain ⟨hia, hval⟩ := h i hi.1 hi.2
    simp only [evenBaseSeqRNat, hia, ↓reduceDIte, hval]; push_cast; ring

private lemma evenBaseSeqRNat_eq_val {a s i v : ℕ} (hi : i < a)
    (h : evenBaseSeqR a s ⟨i, hi⟩ = v) : evenBaseSeqRNat a s i = v := by
  simp only [evenBaseSeqRNat, hi, ↓reduceDIte, h]

/-- The zero-sum signed base sequence has total signed sum `0` in all six cases. -/
theorem evenBaseSeq_sum_zero {a s : ℕ} (ha : 3 ≤ a) (hs : a + 1 ≤ s) :
    Finset.univ.sum (fun i : Fin a ↦ evenBaseSeqSign a i * (evenBaseSeqR a s i : ℤ)) = 0 := by
  rw [evenBaseSeq_sum_init ha]
  set u := a / 4
  by_cases h0 : a % 4 = 0
  · have hu : 1 ≤ u := by omega
    have hea : Even a := ⟨2 * u, by omega⟩
    rw [evenBaseSeqRNat_eq_val (a := a) (s := s) (i := a - 1) (v := 2 * u) (by omega)
      (by unfold evenBaseSeqR; dsimp only; split_ifs <;> omega)]
    rw [show Finset.Ico 0 (a - 1) = Finset.Ico 0 (2 * u - 1) ∪
          Finset.Ico (2 * u - 1) (2 * u - 1 + 2 * u) by
        rw [Finset.Ico_union_Ico_eq_Ico (by omega) (by omega)]; congr 1; omega,
      Finset.sum_union (Finset.Ico_disjoint_Ico_consecutive 0 (2 * u - 1) _),
      show 2 * u - 1 = (2 * u - 2) + 1 by omega, Finset.sum_Ico_succ_top (by omega),
      sum_Ico_alt_congr (c := 1) fun i _ hi ↦
        ⟨by omega, by unfold evenBaseSeqR; dsimp only; split_ifs <;> omega⟩,
      sum_Ico_alt_congr (c := 2) fun i hi1 hi2 ↦
        ⟨by omega, by unfold evenBaseSeqR; dsimp only; split_ifs <;> omega⟩,
      evenBaseSeqRNat_eq_val (a := a) (s := s) (i := 2 * u - 2) (v := 2 * u - 1) (by omega)
        (by unfold evenBaseSeqR; dsimp only; split_ifs <;> omega),
      show 2 * u - 2 = 0 + 2 * (u - 1) by omega, sum_Ico_alt_linear 0 (u - 1) 1,
      show 0 + 2 * (u - 1) + 1 = 2 * u - 1 by omega, sum_Ico_alt_linear (2 * u - 1) u 2]
    have hev : Even (0 + 2 * (u - 1)) := ⟨u - 1, by omega⟩
    have hodd : ¬ Even (2 * u - 1) := by rw [Nat.even_iff]; omega
    have h2u : 1 ≤ 2 * u := by omega
    simp only [Even.zero, hev, hodd, hea, ↓reduceIte]; zify [hu, h2u]; ring
  · by_cases h3 : a % 4 = 3
    · have hea : ¬ Even a := by rw [Nat.even_iff]; omega
      rw [evenBaseSeqRNat_eq_val (a := a) (s := s) (i := a - 1) (v := 2 * u + 2) (by omega)
          (by unfold evenBaseSeqR; dsimp only; split_ifs <;> omega),
        show a - 1 = (4 * u + 1) + 1 by omega, Finset.sum_Ico_succ_top (by omega),
        show Finset.Ico 0 (4 * u + 1) = Finset.Ico 0 (2 * u + 1) ∪
            Finset.Ico (2 * u + 1) (2 * u + 1 + 2 * u) by
          rw [Finset.Ico_union_Ico_eq_Ico (by omega) (by omega)]; congr 1; omega,
        Finset.sum_union (Finset.Ico_disjoint_Ico_consecutive 0 (2 * u + 1) _),
        Finset.sum_Ico_succ_top (by omega),
        sum_Ico_alt_congr (c := 1) fun i _ hi ↦
          ⟨by omega, by unfold evenBaseSeqR; dsimp only; split_ifs <;> omega⟩,
        sum_Ico_alt_congr (c := 2) fun i hi1 hi2 ↦
          ⟨by omega, by unfold evenBaseSeqR; dsimp only; split_ifs <;> omega⟩,
        evenBaseSeqRNat_eq_val (a := a) (s := s) (i := 2 * u) (v := 2 * u + 1) (by omega)
          (by unfold evenBaseSeqR; dsimp only; split_ifs <;> omega),
        evenBaseSeqRNat_eq_val (a := a) (s := s) (i := 4 * u + 1) (v := 4 * u + 3) (by omega)
          (by unfold evenBaseSeqR; dsimp only; split_ifs <;> omega),
        sum_Ico_alt_linear (2 * u + 1) u 2, show (2 * u : ℕ) = 0 + 2 * u by omega,
        sum_Ico_alt_linear 0 u 1]
      have hev : Even (0 + 2 * u) := ⟨u, by omega⟩
      have ho1 : ¬ Even (0 + 2 * u + 1) := by rw [Nat.even_iff]; omega
      have ho2 : ¬ Even (4 * u + 1) := by rw [Nat.even_iff]; omega
      simp only [Even.zero, hev, ho1, ho2, hea, ↓reduceIte]; push_cast; ring
    · by_cases h2 : a % 4 = 2
      · have hu : 1 ≤ u := by omega
        have hea : Even a := ⟨2 * u + 1, by omega⟩
        by_cases hs2 : a + 2 ≤ s
        · rw [evenBaseSeqRNat_eq_val (a := a) (s := s) (i := a - 1) (v := 2 * u + 3) (by omega)
              (by unfold evenBaseSeqR; dsimp only; split_ifs <;> omega),
            show a - 1 = (4 * u) + 1 by omega, Finset.sum_Ico_succ_top (by omega),
            show Finset.Ico 0 (4 * u) = Finset.Ico 0 (2 * u + 2) ∪
                Finset.Ico (2 * u + 2) (2 * u + 2 + 2 * (u - 1)) by
              rw [Finset.Ico_union_Ico_eq_Ico (by omega) (by omega)]; congr 1; omega,
            Finset.sum_union (Finset.Ico_disjoint_Ico_consecutive 0 (2 * u + 2) _),
            sum_Ico_alt_congr (c := 1) fun i _ hi ↦
              ⟨by omega, by unfold evenBaseSeqR; dsimp only; split_ifs <;> omega⟩,
            sum_Ico_alt_congr (c := 2) fun i hi1 hi2 ↦
              ⟨by omega, by unfold evenBaseSeqR; dsimp only; split_ifs <;> omega⟩,
            evenBaseSeqRNat_eq_val (a := a) (s := s) (i := 4 * u) (v := 4 * u + 3) (by omega)
              (by unfold evenBaseSeqR; dsimp only; split_ifs <;> omega),
            show 2 * u + 2 = 0 + 2 * (u + 1) by omega, sum_Ico_alt_linear 0 (u + 1) 1,
            show 0 + 2 * (u + 1) = 2 * u + 2 by omega, sum_Ico_alt_linear (2 * u + 2) (u - 1) 2]
          have hev1 : Even (2 * u + 2) := ⟨u + 1, by omega⟩
          have hev2 : Even (4 * u) := ⟨2 * u, by omega⟩
          simp only [Even.zero, hev1, hev2, hea, ↓reduceIte]; zify [hu]; ring
        · rw [evenBaseSeqRNat_eq_val (a := a) (s := s) (i := a - 1) (v := 2 * u + 1) (by omega)
              (by unfold evenBaseSeqR; dsimp only; split_ifs <;> omega),
            show a - 1 = (4 * u) + 1 by omega, Finset.sum_Ico_succ_top (by omega),
            sum_Ico_alt_congr (c := 1) fun i _ hi ↦
              ⟨by omega, by unfold evenBaseSeqR; dsimp only; split_ifs <;> omega⟩,
            evenBaseSeqRNat_eq_val (a := a) (s := s) (i := 4 * u) (v := 4 * u + 1) (by omega)
              (by unfold evenBaseSeqR; dsimp only; split_ifs <;> omega),
            show 4 * u = 0 + 2 * (2 * u) by omega, sum_Ico_alt_linear 0 (2 * u) 1]
          have hev : Even (0 + 2 * (2 * u)) := ⟨2 * u, by omega⟩
          simp only [Even.zero, hev, hea, ↓reduceIte]; push_cast; ring
      · have hu : 1 ≤ u := by omega
        have hea : ¬ Even a := by rw [Nat.even_iff]; omega
        by_cases hs2 : a + 2 ≤ s
        · rw [evenBaseSeqRNat_eq_val (a := a) (s := s) (i := a - 1) (v := 2 * u + 2) (by omega)
              (by unfold evenBaseSeqR; dsimp only; split_ifs <;> omega),
            show a - 1 = (4 * u - 1) + 1 by omega, Finset.sum_Ico_succ_top (by omega),
            show Finset.Ico 0 (4 * u - 1) = Finset.Ico 0 (2 * u + 1) ∪
                Finset.Ico (2 * u + 1) (2 * u + 1 + 2 * (u - 1)) by
              rw [Finset.Ico_union_Ico_eq_Ico (by omega) (by omega)]; congr 1; omega,
            Finset.sum_union (Finset.Ico_disjoint_Ico_consecutive 0 (2 * u + 1) _),
            Finset.sum_Ico_succ_top (by omega),
            sum_Ico_alt_congr (c := 1) fun i _ hi ↦
              ⟨by omega, by unfold evenBaseSeqR; dsimp only; split_ifs <;> omega⟩,
            sum_Ico_alt_congr (c := 2) fun i hi1 hi2 ↦
              ⟨by omega, by unfold evenBaseSeqR; dsimp only; split_ifs <;> omega⟩,
            evenBaseSeqRNat_eq_val (a := a) (s := s) (i := 2 * u) (v := 2 * u + 1) (by omega)
              (by unfold evenBaseSeqR; dsimp only; split_ifs <;> omega),
            evenBaseSeqRNat_eq_val (a := a) (s := s) (i := 4 * u - 1) (v := 4 * u + 2) (by omega)
              (by unfold evenBaseSeqR; dsimp only; split_ifs <;> omega),
            sum_Ico_alt_linear (2 * u + 1) (u - 1) 2, show (2 * u : ℕ) = 0 + 2 * u by omega,
            sum_Ico_alt_linear 0 u 1]
          have hev : Even (0 + 2 * u) := ⟨u, by omega⟩
          have ho1 : ¬ Even (0 + 2 * u + 1) := by rw [Nat.even_iff]; omega
          have ho2 : ¬ Even (4 * u - 1) := by rw [Nat.even_iff]; omega
          simp only [Even.zero, hev, ho1, ho2, hea, ↓reduceIte]; zify [hu]; ring
        · rw [evenBaseSeqRNat_eq_val (a := a) (s := s) (i := a - 1) (v := 2 * u) (by omega)
              (by unfold evenBaseSeqR; dsimp only; split_ifs <;> omega),
            sum_Ico_alt_congr (c := 1) fun i _ hi ↦
              ⟨by omega, by unfold evenBaseSeqR; dsimp only; split_ifs <;> omega⟩,
            show a - 1 = 0 + 2 * (2 * u) by omega, sum_Ico_alt_linear 0 (2 * u) 1]
          simp only [Even.zero, hea, ↓reduceIte]; push_cast; ring

private lemma evenBaseSeqR_strictMono_init {a s : ℕ} (ha : 3 ≤ a)
    {i j : ℕ} (hij : i < j) (hj : j < a - 1) :
    evenBaseSeqR a s ⟨i, by omega⟩ < evenBaseSeqR a s ⟨j, by omega⟩ := by
  unfold evenBaseSeqR; dsimp only; split_ifs <;> omega

/-- The partial sums `P_i = ∑_{j < i} σ_j r_j` (`0 ≤ i < a`) of the zero-sum signed base sequence
are pairwise distinct modulo `s`. -/
theorem evenBaseSeq_partialSums_inj {a s : ℕ} (ha : 3 ≤ a) (hs : a + 1 ≤ s) :
    Function.Injective fun i : Fin a ↦
      (blockPartialSum (fun r ↦ evenBaseSeqSign a r *
          (evenBaseSeqR a s r : ℤ)) i.val : ZMod s) := by
  let t : ℕ → ℕ := evenBaseSeqRNat a s
  have hpos : ∀ k < a - 1, 0 < t k := fun k hk ↦ by
    simp only [t, evenBaseSeqRNat, show k < a by omega, ↓reduceDIte]
    exact (evenBaseSeqR_range ha hs ⟨k, by omega⟩).1
  have hlt : ∀ k < a - 1, t k < s := fun k hk ↦ by
    simp only [t, evenBaseSeqRNat, show k < a by omega, ↓reduceDIte]
    exact (evenBaseSeqR_range ha hs ⟨k, by omega⟩).2
  have hmono : ∀ j k, j < k → k < a - 1 → t j < t k := fun j k hjk hk ↦ by
    simp only [t, evenBaseSeqRNat, show j < a by omega, show k < a by omega, ↓reduceDIte]
    exact evenBaseSeqR_strictMono_init ha hjk hk
  have heq_zz : ∀ k ≤ a - 1,
      blockPartialSum (fun r ↦ evenBaseSeqSign a r * (evenBaseSeqR a s r : ℤ)) k =
        zigZagVertex t k := by
    intro k
    induction k with
    | zero => intro _; simp
    | succ k ih =>
      intro hk
      rw [blockPartialSum_succ _ (by omega), ih (by omega), zigZagVertex_succ]
      simp only [evenBaseSeqSign, show k ≠ a - 1 by omega, ↓reduceIte, t, evenBaseSeqRNat,
        show k < a by omega, ↓reduceDIte]
      split_ifs <;> ring
  intro i₁ i₂ heq
  dsimp only at heq
  apply Fin.ext
  have hi₁ : i₁.val ≤ a - 1 := by omega
  have hi₂ : i₂.val ≤ a - 1 := by omega
  rw [heq_zz i₁.val hi₁, heq_zz i₂.val hi₂] at heq
  exact zigZagVertex_injective_zmod (by omega) hpos hmono hlt hi₁ hi₂ heq

private lemma evenBaseSeqR_inj_of_no_collision {a s : ℕ} (ha : 3 ≤ a)
    (hnc : a % 4 = 0 ∨ a % 4 = 3 ∨ a + 2 ≤ s) :
    Function.Injective (evenBaseSeqR a s) := by
  intro i₁ i₂ heq
  apply Fin.ext
  by_contra hne
  rcases lt_or_gt_of_ne hne with hlt | hgt
  · by_cases h2 : i₂.val < a - 1
    · exact ne_of_lt (evenBaseSeqR_strictMono_init ha hlt h2) heq
    · have hi2 : i₂.val = a - 1 := by omega
      have : i₁.val < a - 1 := by omega
      unfold evenBaseSeqR at heq; dsimp only at heq
      rcases hnc with h0 | h3 | hs2 <;> split_ifs at heq <;> omega
  · by_cases h1 : i₁.val < a - 1
    · exact ne_of_gt (evenBaseSeqR_strictMono_init ha hgt h1) heq
    · have hi1 : i₁.val = a - 1 := by omega
      have : i₂.val < a - 1 := by omega
      unfold evenBaseSeqR at heq; dsimp only at heq
      rcases hnc with h0 | h3 | hs2 <;> split_ifs at heq <;> omega

private lemma evenBaseSeqR_eq_imp_case4 {a s : ℕ} (ha : 3 ≤ a) (h2 : a % 4 = 2)
    (hs : ¬ a + 2 ≤ s) {i₁ i₂ : Fin a} (heq : evenBaseSeqR a s i₁ = evenBaseSeqR a s i₂) :
    i₁ = i₂ ∨ (i₁.val = 2 * (a / 4) ∧ i₂.val = a - 1) ∨ (i₁.val = a - 1 ∧
        i₂.val = 2 * (a / 4)) := by
  by_cases h : i₁ = i₂
  · exact Or.inl h
  · right
    have hne : i₁.val ≠ i₂.val := fun h' ↦ h (Fin.ext h')
    have hi1 := i₁.isLt; have := i₂.isLt
    unfold evenBaseSeqR at heq; dsimp only at heq
    split_ifs at heq <;> omega

private lemma evenBaseSeqR_eq_imp_case6 {a s : ℕ} (ha : 3 ≤ a) (h1 : a % 4 = 1)
    (hs : ¬ a + 2 ≤ s) {i₁ i₂ : Fin a} (heq : evenBaseSeqR a s i₁ = evenBaseSeqR a s i₂) :
    i₁ = i₂ ∨ (i₁.val = 2 * (a / 4) - 1 ∧ i₂.val = a - 1) ∨
      (i₁.val = a - 1 ∧ i₂.val = 2 * (a / 4) - 1) := by
  by_cases h : i₁ = i₂
  · exact Or.inl h
  · right
    have hne : i₁.val ≠ i₂.val := fun h' ↦ h (Fin.ext h')
    have hi1 := i₁.isLt; have := i₂.isLt
    unfold evenBaseSeqR at heq; dsimp only at heq
    split_ifs at heq <;> omega

/-! ### Coprime Quotient Triple on `{0, ..., b - 1}` -/

/-- First coordinate `x(j) = j` of the coprime quotient triple. -/
def evenCoprimeX (j : ℕ) : ℕ := j

/-- Second coordinate `y(j)` of the coprime quotient triple on `{0, ..., b - 1}`: `j` for
`j < b / 2` and `j + 1` for `j ≥ b / 2`. -/
def evenCoprimeY (b j : ℕ) : ℕ := if j < b / 2 then j else j + 1

/-- Third coordinate `z(j)` of the coprime quotient triple on `{0, ..., b - 1}`: `2 * j + 1` for
`j < b / 2` and `2 * (j - b / 2 + 1)` for `j ≥ b / 2`. -/
def evenCoprimeZ (b j : ℕ) : ℕ := if j < b / 2 then 2 * j + 1 else 2 * (j - b / 2 + 1)

/-- Lower-branch evaluation of `evenCoprimeY`. -/
@[simp]
theorem evenCoprimeY_of_lt {b j : ℕ} (h : j < b / 2) : evenCoprimeY b j = j := by
  simp only [evenCoprimeY, h, ↓reduceIte]

/-- Upper-branch evaluation of `evenCoprimeY`. -/
@[simp]
theorem evenCoprimeY_of_ge {b j : ℕ} (h : b / 2 ≤ j) : evenCoprimeY b j = j + 1 := by
  simp only [evenCoprimeY, not_lt_of_ge h, ↓reduceIte]

/-- Lower-branch evaluation of `evenCoprimeZ`. -/
@[simp]
theorem evenCoprimeZ_of_lt {b j : ℕ} (h : j < b / 2) : evenCoprimeZ b j = 2 * j + 1 := by
  simp only [evenCoprimeZ, h, ↓reduceIte]

/-- Upper-branch evaluation of `evenCoprimeZ`. -/
@[simp]
theorem evenCoprimeZ_of_ge {b j : ℕ} (h : b / 2 ≤ j) :
    evenCoprimeZ b j = 2 * (j - b / 2 + 1) := by
  simp only [evenCoprimeZ, not_lt_of_ge h, ↓reduceIte]

/-- All three coordinates of the coprime quotient triple land in `{0, ..., b - 1}`. -/
theorem evenCoprimeTriple_lt {b : ℕ} (hb : 2 ≤ b) (j : Fin (b - 1)) :
    evenCoprimeX j.val < b ∧ evenCoprimeY b j.val < b ∧ evenCoprimeZ b j.val < b := by
  have hj := j.isLt
  unfold evenCoprimeX evenCoprimeY evenCoprimeZ
  refine ⟨by omega, ?_, ?_⟩ <;> split_ifs <;> omega

/-- Each coordinate `x`, `y`, `z` of the coprime quotient triple is injective on
`Fin (b - 1)`. -/
theorem evenCoprimeTriple_inj (b : ℕ) :
    Function.Injective (fun j : Fin (b - 1) ↦ evenCoprimeX j.val) ∧
    Function.Injective (fun j : Fin (b - 1) ↦ evenCoprimeY b j.val) ∧
    Function.Injective (fun j : Fin (b - 1) ↦ evenCoprimeZ b j.val) := by
  refine ⟨fun j₁ j₂ h ↦ Fin.ext h, fun j₁ j₂ h ↦ Fin.ext ?_, fun j₁ j₂ h ↦ Fin.ext ?_⟩
  · have := j₁.isLt; have := j₂.isLt
    dsimp only at h; unfold evenCoprimeY at h; split_ifs at h <;> omega
  · have := j₁.isLt; have := j₂.isLt
    dsimp only at h; unfold evenCoprimeZ at h; split_ifs at h <;> omega

/-- For every `0 ≤ j ≤ b - 2`, the integer `u_j = x(j) + y(j) - z(j)` is coprime to `2 * b`. -/
theorem evenCoprimeTriple_coprime {b : ℕ} (hb : 2 ≤ b) (j : Fin (b - 1)) :
    Nat.Coprime
      ((evenCoprimeX j.val : ℤ) + (evenCoprimeY b j.val : ℤ) - (evenCoprimeZ b j.val : ℤ)).natAbs
      (2 * b) := by
  have hj := j.isLt
  unfold evenCoprimeX evenCoprimeY evenCoprimeZ
  by_cases hlt : j.val < b / 2
  · simp only [hlt, ↓reduceIte]
    have hval : ((j.val : ℤ) + (j.val : ℤ) - ((2 * j.val + 1 : ℕ) : ℤ)) = -1 := by push_cast; ring
    rw [hval]; simp
  · simp only [hlt, ↓reduceIte]
    have hge1 : b / 2 ≤ j.val := by omega
    have hge2 : 1 ≤ 2 * (b / 2) := by omega
    have hval : (j.val : ℤ) + ((j.val + 1 : ℕ) : ℤ) - ((2 * (j.val - b / 2 + 1) : ℕ) : ℤ) =
        ((2 * (b / 2) - 1 : ℕ) : ℤ) := by
      zify [hge1, hge2]; ring
    rw [hval, Int.natAbs_natCast]
    apply Nat.Coprime.mul_right
    · exact (Nat.coprime_two_right).2 (by rw [Nat.odd_iff]; omega)
    · rw [Nat.coprime_iff_gcd_eq_one]
      have hdvd : Nat.gcd (2 * (b / 2) - 1) b ∣ b - (2 * (b / 2) - 1) :=
        Nat.dvd_sub (Nat.gcd_dvd_right _ _) (Nat.gcd_dvd_left _ _)
      by_cases hev : Even b
      · have hdiff : b - (2 * (b / 2) - 1) = 1 := by obtain ⟨t, rfl⟩ := hev; omega
        rw [hdiff] at hdvd; exact Nat.dvd_one.1 hdvd
      · have hdiff : b - (2 * (b / 2) - 1) = 2 := by rw [Nat.even_iff] at hev; omega
        rw [hdiff] at hdvd
        have hodd : ¬ 2 ∣ b := fun h2 ↦ hev (even_iff_two_dvd.2 h2)
        have hle : Nat.gcd (2 * (b / 2) - 1) b ≤ 2 := Nat.le_of_dvd (by omega) hdvd
        have hpos : 0 < Nat.gcd (2 * (b / 2) - 1) b := Nat.gcd_pos_of_pos_right _ (by omega)
        have hne2 : Nat.gcd (2 * (b / 2) - 1) b ≠ 2 := fun h2 ↦
          hodd (h2 ▸ Nat.gcd_dvd_right _ _)
        omega

/-! ### Local Reflected Even-Cycle Decomposition -/

private def baseReflectedGraph (h : ℕ) (T : Set ℕ) : SimpleGraph (ZMod (2 * h) ⊕ Fin 2) where
  Adj u v :=
    match u, v with
    | Sum.inl x, Sum.inl y => (circulantGraph (2 * h) T).Adj x y
    | Sum.inl _, Sum.inr _ => True
    | Sum.inr _, Sum.inl _ => True
    | Sum.inr _, Sum.inr _ => False
  symm := ⟨fun u v h ↦ by
    cases u <;> cases v <;> simp only [circulantGraph_adj] at h ⊢
    exact ⟨h.1.symm, h.2.imp fun _ hd ↦ ⟨hd.1, hd.2.symm⟩⟩⟩
  loopless := ⟨fun u h ↦ by cases u <;> simp at h⟩

private lemma local_zmod_step_eq {h d₁ d₂ : ℕ} (h1p : 1 ≤ d₁) (h1l : d₁ < h)
    (h2p : 1 ≤ d₂) (h2l : d₂ < h)
    (hpm : (d₁ : ZMod (2 * h)) = (d₂ : ZMod (2 * h)) ∨
      (d₁ : ZMod (2 * h)) = -(d₂ : ZMod (2 * h))) : d₁ = d₂ := by
  have : NeZero (2 * h) := ⟨by omega⟩
  rcases hpm with heq | hneg
  · have hval := congrArg ZMod.val heq
    rw [ZMod.val_natCast_of_lt (by omega), ZMod.val_natCast_of_lt (by omega)] at hval; exact hval
  · have hsum : ((d₁ + d₂ : ℕ) : ZMod (2 * h)) = 0 := by push_cast; linear_combination hneg
    have := Nat.le_of_dvd (by omega) ((ZMod.natCast_eq_zero_iff (d₁ + d₂) (2 * h)).1 hsum); omega

private lemma local_zmod_step_ne_neg {h d : ℕ} (hdp : 1 ≤ d) (hdl : d < h) :
    (d : ZMod (2 * h)) ≠ -(d : ZMod (2 * h)) := fun heq ↦ by
  have hsum : ((2 * d : ℕ) : ZMod (2 * h)) = 0 := by push_cast; linear_combination heq
  have := Nat.le_of_dvd (by omega) ((ZMod.natCast_eq_zero_iff (2 * d) (2 * h)).1 hsum); omega

private lemma local_zz_edge_eq_imp {h L : ℕ} {t : ℕ → ℕ}
    (hpos : ∀ i < L, 0 < t i) (hmono : ∀ i j, i < j → j < L → t i < t j)
    (hlt : ∀ i < L, t i < h) {i₁ i₂ : ℕ} (hi₁ : i₁ < L) (hi₂ : i₂ < L) {c₁ c₂ : ZMod (2 * h)}
    (heq : s((zigZagVertex t i₁ : ZMod (2 * h)) + c₁,
             (zigZagVertex t (i₁ + 1) : ZMod (2 * h)) + c₁) =
           s((zigZagVertex t i₂ : ZMod (2 * h)) + c₂,
             (zigZagVertex t (i₂ + 1) : ZMod (2 * h)) + c₂)) : i₁ = i₂ ∧ c₁ = c₂ := by
  have hdiff_eq : (t i₁ : ZMod (2 * h)) = (t i₂ : ZMod (2 * h)) ∨
      (t i₁ : ZMod (2 * h)) = -(t i₂ : ZMod (2 * h)) := by
    rcases Sym2.eq_iff.1 heq with ⟨e1, e2⟩ | ⟨e1, e2⟩
    · have hd := congrArg₂ (· - ·) e2 e1
      simp only [add_sub_add_right_eq_sub, zigZagVertex_succ] at hd
      split_ifs at hd <;> push_cast at hd
      · exact Or.inl (by linear_combination hd)
      · exact Or.inr (by linear_combination hd)
      · exact Or.inr (by linear_combination -hd)
      · exact Or.inl (by linear_combination -hd)
    · have hd := congrArg₂ (· - ·) e2 e1
      simp only [add_sub_add_right_eq_sub, zigZagVertex_succ] at hd
      split_ifs at hd <;> push_cast at hd
      · exact Or.inr (by linear_combination hd)
      · exact Or.inl (by linear_combination hd)
      · exact Or.inl (by linear_combination -hd)
      · exact Or.inr (by linear_combination -hd)
  have hteq := local_zmod_step_eq (hpos i₁ hi₁) (hlt i₁ hi₁) (hpos i₂ hi₂) (hlt i₂ hi₂) hdiff_eq
  have hieq : i₁ = i₂ := by
    rcases lt_trichotomy i₁ i₂ with hlt' | rfl | hgt'
    · exact absurd hteq (ne_of_lt (hmono i₁ i₂ hlt' hi₂))
    · rfl
    · exact absurd hteq (ne_of_gt (hmono i₂ i₁ hgt' hi₁))
  subst hieq; refine ⟨rfl, ?_⟩
  rcases Sym2.eq_iff.1 heq with ⟨e1, _⟩ | ⟨e1, e2⟩
  · linear_combination e1
  · exfalso; have hd := congrArg₂ (· - ·) e2 e1
    simp only [add_sub_add_right_eq_sub, zigZagVertex_succ] at hd
    split_ifs at hd <;> push_cast at hd
    · exact local_zmod_step_ne_neg (hpos i₁ hi₁) (hlt i₁ hi₁) (by linear_combination hd)
    · exact local_zmod_step_ne_neg (hpos i₁ hi₁) (hlt i₁ hi₁) (by linear_combination -hd)

private lemma local_zmod_bool_shift_ne {h : ℕ} {j₁ j₂ : Fin h} (hne : j₁ ≠ j₂) (b₁ b₂ : Bool) :
    (if b₁ then (h : ZMod (2 * h)) else 0) + (j₁.val : ZMod (2 * h)) ≠
    (if b₂ then (h : ZMod (2 * h)) else 0) + (j₂.val : ZMod (2 * h)) := by
  have : NeZero (2 * h) := ⟨by have := j₁.isLt; omega⟩
  have h_eq : ∀ a b : Fin h, (a.val : ZMod (2 * h)) = (b.val : ZMod (2 * h)) → a = b :=
      fun a b e ↦ by
    apply Fin.ext; have hv := congrArg ZMod.val e
    rwa [ZMod.val_natCast_of_lt (by omega), ZMod.val_natCast_of_lt (by omega)] at hv
  have h_sh : ∀ a b : Fin h, (a.val : ZMod (2 * h)) ≠ (b.val : ZMod (2 * h)) + (h : ZMod (2 * h)) :=
    fun a b e ↦ by
      have hv := congrArg ZMod.val e
      rw [ZMod.val_natCast_of_lt (by omega), ← Nat.cast_add,
        ZMod.val_natCast_of_lt (by omega)] at hv; omega
  intro he
  cases b₁ <;> cases b₂ <;> simp only [Bool.false_eq_true, ↓reduceIte, zero_add] at he
  · exact hne (h_eq j₁ j₂ he)
  · exact h_sh j₁ j₂ (by linear_combination he)
  · exact h_sh j₂ j₁ (by linear_combination -he)
  · exact hne (h_eq j₁ j₂ (by linear_combination he))

private lemma local_zmod_decomp_half {h : ℕ} (hh : 1 ≤ h) (z : ZMod (2 * h)) :
    ∃ j : Fin h, z = (j.val : ZMod (2 * h)) ∨ z = (h : ZMod (2 * h)) + (j.val : ZMod (2 * h)) := by
  have : NeZero (2 * h) := ⟨by omega⟩
  by_cases hlt : z.val < h
  · exact ⟨⟨z.val, hlt⟩, Or.inl (ZMod.natCast_zmod_val z).symm⟩
  · refine ⟨⟨z.val - h, by have := z.val_lt; omega⟩, Or.inr ?_⟩
    rw [← Nat.cast_add, show h + (z.val - h) = z.val by omega, ZMod.natCast_zmod_val]

private lemma local_zmod_val_add_one {N : ℕ} (hN : 2 ≤ N) (r : ZMod N) :
    (r + 1).val = if r.val + 1 < N then r.val + 1 else 0 := by
  have : NeZero N := ⟨by omega⟩; have : Fact (1 < N) := ⟨by omega⟩
  have hlt : r.val < N := r.val_lt
  rw [ZMod.val_add, ZMod.val_one]
  split_ifs with hlt2
  · exact Nat.mod_eq_of_lt hlt2
  · rw [show r.val + 1 = N by omega, Nat.mod_self]

private lemma baseReflected_even_decomp {h k : ℕ} (hh : 2 ≤ h) (hk : 2 ≤ k)
    {T : Finset ℕ} (hT_sub : ∀ d ∈ T, 1 ≤ d ∧ d < h) (hT_card : T.card = k - 2) :
    (baseReflectedGraph h (T : Set ℕ)).HasHDecomposition (cycleGraph (2 * k)) := by
  have : NeZero (2 * h) := ⟨by omega⟩; have : NeZero (2 * k) := ⟨by omega⟩
  have : Fact (1 < 2 * k) := ⟨by omega⟩; let L := k - 2
  let eT : Fin L ≃o T := T.orderIsoOfFin hT_card
  let t : ℕ → ℕ := fun i ↦ if hi : i < L then (eT ⟨i, hi⟩).val else 0
  have hpos : ∀ i < L, 0 < t i := fun i hi ↦ by
    simp only [t, hi, ↓reduceDIte]; exact (hT_sub _ (eT ⟨i, hi⟩).property).1
  have hlt : ∀ i < L, t i < h := fun i hi ↦ by
    simp only [t, hi, ↓reduceDIte]; exact (hT_sub _ (eT ⟨i, hi⟩).property).2
  have hmono : ∀ i j, i < j → j < L → t i < t j := fun i j hij hj ↦ by
    simp only [t, lt_trans hij hj, hj, ↓reduceDIte]; exact eT.strictMono (Fin.mk_lt_mk.2 hij)
  have ht_mem : ∀ i < L, t i ∈ (T : Set ℕ) := fun i hi ↦ by
    simp only [t, hi, ↓reduceDIte, Finset.mem_coe]; exact (eT ⟨i, hi⟩).property
  have ht_surj : ∀ d ∈ (T : Set ℕ), ∃ i < L, t i = d := fun d hd ↦
    ⟨(eT.symm ⟨d, hd⟩).val, (eT.symm ⟨d, hd⟩).isLt, by
      simp only [t, (eT.symm ⟨d, hd⟩).isLt, ↓reduceDIte, Fin.eta, OrderIso.apply_symm_apply]⟩
  have hv_inj : ∀ r ≤ L, ∀ s ≤ L,
      (zigZagVertex t r : ZMod (2 * h)) = (zigZagVertex t s : ZMod (2 * h)) → r = s :=
    fun r hr s hs heq ↦ zigZagVertex_injective_zmod (by omega) hpos hmono hlt hr hs
      (by simpa using congrArg (ZMod.castHom ⟨2, by ring⟩ (ZMod h)) heq)
  have hv_disj : ∀ r ≤ L, ∀ s ≤ L,
      (zigZagVertex t r : ZMod (2 * h)) ≠
        (zigZagVertex t s : ZMod (2 * h)) + (h : ZMod (2 * h)) :=
    fun r hr s hs ↦ zigZagVertex_disjoint_shift_zmod (by omega) hpos hmono hlt hr hs
  have hstep_adj : ∀ {i : ℕ}, i < L → ∀ (c : ZMod (2 * h)),
      (circulantGraph (2 * h) (T : Set ℕ)).Adj
        ((zigZagVertex t i : ZMod (2 * h)) + c)
        ((zigZagVertex t (i + 1) : ZMod (2 * h)) + c) := fun {i} hi c ↦ by
    have hti_pos := hpos i hi; have hti_lt := hlt i hi
    have hdiff : ((zigZagVertex t (i + 1) : ZMod (2 * h)) + c) -
        ((zigZagVertex t i : ZMod (2 * h)) + c) =
        if Even i then (t i : ZMod (2 * h)) else -(t i : ZMod (2 * h)) := by
      rw [zigZagVertex_succ]; split_ifs <;> push_cast <;> ring
    have hne : (t i : ZMod (2 * h)) ≠ 0 := fun h0 ↦ by
      have := Nat.le_of_dvd hti_pos ((ZMod.natCast_eq_zero_iff (t i) (2 * h)).1 h0); omega
    rw [circulantGraph_adj]
    refine ⟨fun heq ↦ ?_, t i, ht_mem i hi, ?_⟩
    · have h0 : ((zigZagVertex t (i + 1) : ZMod (2 * h)) + c) -
          ((zigZagVertex t i : ZMod (2 * h)) + c) = 0 := by rw [heq, sub_self]
      rw [hdiff] at h0; split_ifs at h0
      · exact hne h0
      · exact hne (neg_eq_zero.1 h0)
    · split_ifs at hdiff
      · exact Or.inl hdiff
      · exact Or.inr (by linear_combination -hdiff)
  let f : Fin h → ZMod (2 * k) → ZMod (2 * h) ⊕ Fin 2 := fun j r ↦
    if r.val = 0 then Sum.inr 0
    else if r.val ≤ k - 1 then
      Sum.inl ((zigZagVertex t (r.val - 1) : ZMod (2 * h)) + (j.val : ZMod (2 * h)))
    else if r.val = k then Sum.inr 1
    else
      Sum.inl ((zigZagVertex t (2 * k - 1 - r.val) : ZMod (2 * h)) +
        (h : ZMod (2 * h)) + (j.val : ZMod (2 * h)))
  have hf_inj : ∀ j : Fin h, Function.Injective (f j) := by
    intro j r₁ r₂ heq; have hr₁ := r₁.val_lt; have hr₂ := r₂.val_lt
    apply ZMod.val_injective (2 * k); dsimp only [f] at heq
    split_ifs at heq
    all_goals try omega
    all_goals try cases heq
    · have := hv_inj (r₁.val - 1) (by omega) (r₂.val - 1) (by omega)
        (add_right_cancel (Sum.inl.inj heq)); omega
    · exact absurd (by linear_combination Sum.inl.inj heq)
        (hv_disj (r₁.val - 1) (by omega) (2 * k - 1 - r₂.val) (by omega))
    · exact absurd (by linear_combination -(Sum.inl.inj heq))
        (hv_disj (r₂.val - 1) (by omega) (2 * k - 1 - r₁.val) (by omega))
    · have := hv_inj (2 * k - 1 - r₁.val) (by omega) (2 * k - 1 - r₂.val) (by omega)
        (by linear_combination Sum.inl.inj heq); omega
  let φ : Fin h → ZMod (2 * k) ↪ ZMod (2 * h) ⊕ Fin 2 := fun j ↦ ⟨f j, hf_inj j⟩
  have hval_s := local_zmod_val_add_one (by omega : 2 ≤ 2 * k)
  apply hasHDecomposition_cycleGraph_of_embeddings (by omega : 3 ≤ 2 * k) φ
  · intro j r; have hr := r.val_lt
    simp only [φ, Function.Embedding.coeFn_mk, f, hval_s]
    by_cases h0 : r.val = 0
    · simp only [h0, ↓reduceIte, zero_add, show (1 : ℕ) < 2 * k by omega,
        show (1 : ℕ) ≠ 0 by omega, show 1 ≤ k - 1 by omega, baseReflectedGraph]
    · by_cases h1 : r.val + 1 ≤ k - 1
      · simp only [h0, ↓reduceIte, show r.val ≤ k - 1 by omega, show r.val + 1 < 2 * k by omega,
          show r.val + 1 ≠ 0 by omega, h1, baseReflectedGraph]
        rw [show r.val + 1 - 1 = (r.val - 1) + 1 by omega]
        exact hstep_adj (by omega) (j.val : ZMod (2 * h))
      · by_cases h2 : r.val = k - 1
        · simp only [h2, show k - 1 ≠ 0 by omega, le_rfl, show k - 1 + 1 = k by omega,
            show k < 2 * k by omega, show k ≠ 0 by omega, show ¬ k ≤ k - 1 by omega,
            ↓reduceIte, baseReflectedGraph]
        · by_cases h3 : r.val = k
          · simp only [h3, show k ≠ 0 by omega, show ¬ k ≤ k - 1 by omega, ↓reduceIte,
              show k + 1 < 2 * k by omega, show k + 1 ≠ 0 by omega,
              show ¬ k + 1 ≤ k - 1 by omega, show k + 1 ≠ k by omega, baseReflectedGraph]
          · by_cases h4 : r.val + 1 < 2 * k
            · simp only [show r.val ≠ 0 by omega, show ¬ r.val ≤ k - 1 by omega,
                show r.val ≠ k by omega, ↓reduceIte, h4, show r.val + 1 ≠ 0 by omega,
                show ¬ r.val + 1 ≤ k - 1 by omega, show r.val + 1 ≠ k by omega, baseReflectedGraph]
              rw [show 2 * k - 1 - r.val = (2 * k - 1 - (r.val + 1)) + 1 by omega,
                add_assoc, add_assoc]
              exact (hstep_adj (by omega) ((h : ZMod (2 * h)) + j.val)).symm
            · simp only [show r.val = 2 * k - 1 by omega, show 2 * k - 1 ≠ 0 by omega,
                show ¬ 2 * k - 1 ≤ k - 1 by omega, show 2 * k - 1 ≠ k by omega,
                show ¬ 2 * k - 1 + 1 < 2 * k by omega, ↓reduceIte, baseReflectedGraph]
  · intro j₁ j₂ hne r₁ r₂ heq
    have hcase : ∀ (j : Fin h) (r : ZMod (2 * k)),
        (∃ b : Bool, s(φ j r, φ j (r + 1)) =
          s(Sum.inr 0, Sum.inl ((if b then (h : ZMod (2 * h)) else 0) + j.val))) ∨
        (∃ b : Bool, s(φ j r, φ j (r + 1)) =
          s(Sum.inr 1, Sum.inl ((zigZagVertex t L : ZMod (2 * h)) +
            (if b then (h : ZMod (2 * h)) else 0) + j.val))) ∨
        (∃ i < L, ∃ b : Bool, s(φ j r, φ j (r + 1)) =
          s(Sum.inl ((zigZagVertex t i : ZMod (2 * h)) +
              ((if b then (h : ZMod (2 * h)) else 0) + j.val)),
            Sum.inl ((zigZagVertex t (i + 1) : ZMod (2 * h)) +
              ((if b then (h : ZMod (2 * h)) else 0) + j.val)))) := by
      intro j r; have hr := r.val_lt
      simp only [φ, Function.Embedding.coeFn_mk, f, hval_s]
      by_cases h0 : r.val = 0
      · left; exact ⟨false, by simp only [h0, ↓reduceIte, zero_add, show (1 : ℕ) < 2 * k by omega,
          show (1 : ℕ) ≠ 0 by omega, show 1 ≤ k - 1 by omega, Nat.sub_self, zigZagVertex_zero,
          Int.cast_zero, zero_add, Bool.false_eq_true]⟩
      · by_cases h1 : r.val + 1 ≤ k - 1
        · right; right; exact ⟨r.val - 1, by omega, false, by
            simp only [h0, show r.val ≤ k - 1 by omega, show r.val + 1 < 2 * k by omega,
              show r.val + 1 ≠ 0 by omega, h1, ↓reduceIte, Bool.false_eq_true, zero_add,
              show r.val + 1 - 1 = r.val - 1 + 1 by omega]⟩
        · by_cases h2 : r.val = k - 1
          · right; left; exact ⟨false, by
              simp only [h2, show k - 1 ≠ 0 by omega, le_rfl, show k - 1 + 1 = k by omega,
                show k < 2 * k by omega, show k ≠ 0 by omega, show ¬ k ≤ k - 1 by omega,
                ↓reduceIte, Bool.false_eq_true, add_zero, show k - 1 - 1 = L by omega,
                Sym2.eq_swap]⟩
          · by_cases h3 : r.val = k
            · right; left; exact ⟨true, by
                simp only [h3, show k ≠ 0 by omega, show ¬ k ≤ k - 1 by omega,
                  show k + 1 < 2 * k by omega, show k + 1 ≠ 0 by omega,
                  show ¬ k + 1 ≤ k - 1 by omega, show k + 1 ≠ k by omega, ↓reduceIte,
                  show 2 * k - 1 - (k + 1) = L by omega]⟩
            · by_cases h4 : r.val + 1 < 2 * k
              · right; right; refine ⟨2 * k - 1 - (r.val + 1), by omega, true, ?_⟩
                simp only [show r.val ≠ 0 by omega, show ¬ r.val ≤ k - 1 by omega,
                  show r.val ≠ k by omega, ↓reduceIte, h4, show r.val + 1 ≠ 0 by omega,
                  show ¬ r.val + 1 ≤ k - 1 by omega, show r.val + 1 ≠ k by omega]
                rw [show 2 * k - 1 - r.val = 2 * k - 1 - (r.val + 1) + 1 by omega,
                  add_assoc, add_assoc, Sym2.eq_swap]
              · left; exact ⟨true, by
                  simp only [show r.val = 2 * k - 1 by omega, show 2 * k - 1 ≠ 0 by omega,
                    show ¬ 2 * k - 1 ≤ k - 1 by omega, show 2 * k - 1 ≠ k by omega,
                    show ¬ 2 * k - 1 + 1 < 2 * k by omega, ↓reduceIte, Nat.sub_self,
                    zigZagVertex_zero, Int.cast_zero, zero_add, Sym2.eq_swap]⟩
    rcases hcase j₁ r₁ with ⟨b₁, hA⟩ | ⟨b₁, hA⟩ | ⟨i₁, hi₁, b₁, hA⟩ <;>
    rcases hcase j₂ r₂ with ⟨b₂, hB⟩ | ⟨b₂, hB⟩ | ⟨i₂, hi₂, b₂, hB⟩ <;>
    rw [hA, hB] at heq <;>
    try (simp [Sym2.eq, Sym2.rel_iff'] at heq; done)
    · simp only [Sym2.eq, Sym2.rel_iff', Prod.mk.injEq, Prod.swap_prod_mk, Sum.inl.injEq,
        reduceCtorEq, false_and, or_false, true_and] at heq
      exact local_zmod_bool_shift_ne hne b₁ b₂ heq
    · simp only [Sym2.eq, Sym2.rel_iff', Prod.mk.injEq, Prod.swap_prod_mk, Sum.inl.injEq,
        reduceCtorEq, false_and, or_false, true_and] at heq
      exact local_zmod_bool_shift_ne hne b₁ b₂ (by linear_combination heq)
    · have heq' : s((zigZagVertex t i₁ : ZMod (2 * h)) +
            ((if b₁ then (h : ZMod (2 * h)) else 0) + j₁.val),
          (zigZagVertex t (i₁ + 1) : ZMod (2 * h)) +
            ((if b₁ then (h : ZMod (2 * h)) else 0) + j₁.val)) =
          s((zigZagVertex t i₂ : ZMod (2 * h)) +
            ((if b₂ then (h : ZMod (2 * h)) else 0) + j₂.val),
          (zigZagVertex t (i₂ + 1) : ZMod (2 * h)) +
            ((if b₂ then (h : ZMod (2 * h)) else 0) + j₂.val)) := by
        rw [Sym2.eq_iff] at heq ⊢
        rcases heq with ⟨e1, e2⟩ | ⟨e1, e2⟩
        · exact Or.inl ⟨Sum.inl.inj e1, Sum.inl.inj e2⟩
        · exact Or.inr ⟨Sum.inl.inj e1, Sum.inl.inj e2⟩
      exact local_zmod_bool_shift_ne hne b₁ b₂
        (local_zz_edge_eq_imp hpos hmono hlt hi₁ hi₂ heq').2
  · have hcov_inr : ∀ (b : Fin 2) (x : ZMod (2 * h)),
        ∃ (j : Fin h) (r : ZMod (2 * k)), s(Sum.inr b, Sum.inl x) = s(φ j r, φ j (r + 1)) := by
      intro b x; fin_cases b <;> dsimp
      · obtain ⟨j, hj | hj⟩ := local_zmod_decomp_half (by omega) x
        · refine ⟨j, 0, ?_⟩
          simp only [φ, Function.Embedding.coeFn_mk, f, zero_add, ZMod.val_zero, ZMod.val_one,
            show (1 : ℕ) ≠ 0 by omega, show 1 ≤ k - 1 by omega, ↓reduceIte, Nat.sub_self,
            zigZagVertex_zero, Int.cast_zero, hj]
        · refine ⟨j, ((2 * k - 1 : ℕ) : ZMod (2 * k)), ?_⟩
          have hrv : (((2 * k - 1 : ℕ) : ZMod (2 * k))).val = 2 * k - 1 :=
            ZMod.val_natCast_of_lt (by omega)
          simp only [φ, Function.Embedding.coeFn_mk, f, hval_s, hrv, show 2 * k - 1 ≠ 0 by omega,
            show ¬ 2 * k - 1 ≤ k - 1 by omega, show 2 * k - 1 ≠ k by omega,
            show ¬ 2 * k - 1 + 1 < 2 * k by omega, ↓reduceIte, Nat.sub_self, zigZagVertex_zero,
            Int.cast_zero, zero_add, hj, Sym2.eq_swap]
      · obtain ⟨j, hj | hj⟩ :=
          local_zmod_decomp_half (by omega) (x - (zigZagVertex t L : ZMod (2 * h)))
        · refine ⟨j, ((k - 1 : ℕ) : ZMod (2 * k)), ?_⟩
          have hrv : (((k - 1 : ℕ) : ZMod (2 * k))).val = k - 1 := ZMod.val_natCast_of_lt (by omega)
          have h1 : φ j ((k - 1 : ℕ) : ZMod (2 * k)) = Sum.inl x := by
            simp only [φ, Function.Embedding.coeFn_mk, f, hrv, show k - 1 ≠ 0 by omega, le_rfl,
              ↓reduceIte, show k - 1 - 1 = L by omega, Sum.inl.injEq]; linear_combination -hj
          rw [h1]; simp only [φ, Function.Embedding.coeFn_mk, f, hval_s, hrv,
            show k - 1 + 1 = k by omega, show k < 2 * k by omega, show k ≠ 0 by omega,
            show ¬ k ≤ k - 1 by omega, ↓reduceIte, Sym2.eq_swap]
        · refine ⟨j, (k : ZMod (2 * k)), ?_⟩
          have hrv : ((k : ZMod (2 * k))).val = k := ZMod.val_natCast_of_lt (by omega)
          have h2 : φ j ((k : ZMod (2 * k)) + 1) = Sum.inl x := by
            simp only [φ, Function.Embedding.coeFn_mk, f, hval_s, hrv, show k + 1 < 2 * k by omega,
              show k + 1 ≠ 0 by omega, show ¬ k + 1 ≤ k - 1 by omega, show k + 1 ≠ k by omega,
              ↓reduceIte, show 2 * k - 1 - (k + 1) = L by omega, Sum.inl.injEq]
            linear_combination -hj
          rw [h2]; simp only [φ, Function.Embedding.coeFn_mk, f, hrv, show k ≠ 0 by omega,
            show ¬ k ≤ k - 1 by omega, ↓reduceIte]
    intro u v huv
    cases u with
    | inl x =>
      cases v with
      | inr b => obtain ⟨j, r, hr⟩ := hcov_inr b x; exact ⟨j, r, by rw [Sym2.eq_swap, hr]⟩
      | inl y =>
        simp only [baseReflectedGraph, circulantGraph_adj] at huv
        rcases huv with ⟨_, d, hd, hxy⟩; obtain ⟨i, hi, rfl⟩ := ht_surj d hd
        have horient : ∃ a b : ZMod (2 * h), s(x, y) = s(a, b) ∧
            b - a = (zigZagVertex t (i + 1) : ZMod (2 * h)) -
              (zigZagVertex t i : ZMod (2 * h)) := by
          rw [zigZagVertex_succ]; by_cases he : Even i
          · simp only [he, ↓reduceIte]
            exact hxy.elim (fun h1 ↦ ⟨x, y, rfl, by push_cast; linear_combination h1⟩)
              (fun h1 ↦ ⟨y, x, Sym2.eq_swap, by push_cast; linear_combination h1⟩)
          · simp only [he, ↓reduceIte]
            exact hxy.elim (fun h1 ↦ ⟨y, x, Sym2.eq_swap, by push_cast; linear_combination -h1⟩)
              (fun h1 ↦ ⟨x, y, rfl, by push_cast; linear_combination -h1⟩)
        obtain ⟨a, b, hsab, hba⟩ := horient
        obtain ⟨j, hj | hj⟩ :=
          local_zmod_decomp_half (by omega) (a - (zigZagVertex t i : ZMod (2 * h)))
        · refine ⟨j, ((i + 1 : ℕ) : ZMod (2 * k)), ?_⟩
          have hrv : (((i + 1 : ℕ) : ZMod (2 * k))).val = i + 1 := ZMod.val_natCast_of_lt (by omega)
          have h1 : φ j ((i + 1 : ℕ) : ZMod (2 * k)) = Sum.inl a := by
            simp only [φ, Function.Embedding.coeFn_mk, f, hrv, show i + 1 ≠ 0 by omega,
              show i + 1 ≤ k - 1 by omega, ↓reduceIte, Nat.add_sub_cancel, Sum.inl.injEq]
            linear_combination -hj
          have h2 : φ j (((i + 1 : ℕ) : ZMod (2 * k)) + 1) = Sum.inl b := by
            simp only [φ, Function.Embedding.coeFn_mk, f, hval_s, hrv,
              show i + 1 + 1 < 2 * k by omega, show i + 1 + 1 ≠ 0 by omega,
              show i + 1 + 1 ≤ k - 1 by omega, ↓reduceIte, Nat.add_sub_cancel, Sum.inl.injEq]
            linear_combination -hj - hba
          rw [h1, h2]; exact congrArg (Sym2.map Sum.inl) hsab
        · refine ⟨j, ((2 * k - 2 - i : ℕ) : ZMod (2 * k)), ?_⟩
          have hrv : (((2 * k - 2 - i : ℕ) : ZMod (2 * k))).val = 2 * k - 2 - i :=
            ZMod.val_natCast_of_lt (by omega)
          have h1 : φ j ((2 * k - 2 - i : ℕ) : ZMod (2 * k)) = Sum.inl b := by
            simp only [φ, Function.Embedding.coeFn_mk, f, hrv, show 2 * k - 2 - i ≠ 0 by omega,
              show ¬ 2 * k - 2 - i ≤ k - 1 by omega, show 2 * k - 2 - i ≠ k by omega, ↓reduceIte,
              show 2 * k - 1 - (2 * k - 2 - i) = i + 1 by omega, Sum.inl.injEq]
            linear_combination -hj - hba
          have h2 : φ j (((2 * k - 2 - i : ℕ) : ZMod (2 * k)) + 1) = Sum.inl a := by
            simp only [φ, Function.Embedding.coeFn_mk, f, hval_s, hrv,
              show 2 * k - 2 - i + 1 < 2 * k by omega, show 2 * k - 2 - i + 1 ≠ 0 by omega,
              show ¬ 2 * k - 2 - i + 1 ≤ k - 1 by omega, show 2 * k - 2 - i + 1 ≠ k by omega,
              ↓reduceIte, show 2 * k - 1 - (2 * k - 2 - i + 1) = i by omega, Sum.inl.injEq]
            linear_combination -hj
          rw [h1, h2, Sym2.eq_swap (a := Sum.inl b)]; exact congrArg (Sym2.map Sum.inl) hsab
    | inr b => cases v with | inr _ => exact absurd huv id | inl x => exact hcov_inr b x

/-! ### Standard `1`-Factor Reduction and Block-Tuple Assembly -/

private def stdEvenPartner (h : ℕ) : ZMod (2 * h) ⊕ Fin 2 → ZMod (2 * h) ⊕ Fin 2
  | Sum.inl x => Sum.inl (x + (h : ZMod (2 * h)))
  | Sum.inr c => Sum.inr (c + 1)

private theorem isOneFactor_stdEvenPartner {h : ℕ} (hh : 1 ≤ h) :
    (completeGraph (ZMod (2 * h) ⊕ Fin 2)).IsOneFactor (stdEvenPartner h) := by
  have : NeZero (2 * h) := ⟨by omega⟩
  refine ⟨fun u ↦ ?_, fun u ↦ ?_⟩
  · cases u with
    | inl x =>
      simp only [stdEvenPartner, add_assoc]
      have h2h : (h : ZMod (2 * h)) + (h : ZMod (2 * h)) = 0 := by
        have : ((2 * h : ℕ) : ZMod (2 * h)) = 0 := ZMod.natCast_self (2 * h)
        push_cast at this; linear_combination this
      rw [h2h, add_zero]
    | inr c => fin_cases c <;> rfl
  · cases u with
    | inl x =>
      simp only [top_adj, ne_eq, stdEvenPartner, Sum.inl.injEq]
      intro heq
      have hh0 : (h : ZMod (2 * h)) = 0 := by linear_combination -heq
      have := Nat.le_of_dvd hh ((ZMod.natCast_eq_zero_iff h (2 * h)).1 hh0)
      omega
    | inr c =>
      simp only [top_adj, ne_eq, stdEvenPartner, Sum.inr.injEq]
      fin_cases c <;> decide

private lemma completeGraph_sdiff_stdEven_eq_reflected {h : ℕ} (hh : 2 ≤ h) :
    completeGraph (ZMod (2 * h) ⊕ Fin 2) \ (isOneFactor_stdEvenPartner (by omega)).toSimpleGraph =
      baseReflectedGraph h ((Finset.Ico 1 h : Finset ℕ) : Set ℕ) := by
  have : NeZero (2 * h) := ⟨by omega⟩
  ext u v
  rw [sdiff_adj, top_adj, IsOneFactor.toSimpleGraph_adj]
  cases u with
  | inl x =>
    cases v with
    | inl y =>
      simp only [stdEvenPartner, ne_eq, Sum.inl.injEq, baseReflectedGraph, circulantGraph_adj,
        Finset.mem_coe, Finset.mem_Ico]
      constructor
      · rintro ⟨hne, hnh⟩
        refine ⟨hne, ?_⟩
        set w := y - x
        have hw_ne0 : w.val ≠ 0 := fun h0 ↦ hne (sub_eq_zero.1 (by
          change w = 0; rw [← ZMod.natCast_zmod_val w, h0, Nat.cast_zero])).symm
        have hw_neh : w.val ≠ h := fun hh0 ↦ hnh (by
          have hw_eq : w = (h : ZMod (2 * h)) := by rw [← ZMod.natCast_zmod_val w, hh0]
          linear_combination -hw_eq)
        have hw_lt : w.val < 2 * h := w.val_lt
        by_cases hlt : w.val < h
        · exact ⟨w.val, ⟨by omega, hlt⟩, Or.inl (ZMod.natCast_zmod_val w).symm⟩
        · refine ⟨2 * h - w.val, ⟨by omega, by omega⟩, Or.inr ?_⟩
          have hsum : ((2 * h - w.val : ℕ) : ZMod (2 * h)) + (w.val : ZMod (2 * h)) = 0 := by
            rw [← Nat.cast_add, show 2 * h - w.val + w.val = 2 * h by omega, ZMod.natCast_self]
          rw [ZMod.natCast_zmod_val] at hsum
          linear_combination -hsum
      · rintro ⟨hne, d, ⟨hd1, hdh⟩, hpm⟩
        refine ⟨hne, fun heq ↦ ?_⟩
        rcases hpm with h1 | h1
        · have hdh_eq : (d : ZMod (2 * h)) = (h : ZMod (2 * h)) := by linear_combination -h1 - heq
          have hv := congrArg ZMod.val hdh_eq
          rw [ZMod.val_natCast_of_lt (by omega), ZMod.val_natCast_of_lt (by omega)] at hv; omega
        · have hsum : ((d + h : ℕ) : ZMod (2 * h)) = 0 := by push_cast; linear_combination -h1 + heq
          have := Nat.le_of_dvd (by omega) ((ZMod.natCast_eq_zero_iff (d + h) (2 * h)).1 hsum)
          omega
    | inr c => simp [stdEvenPartner, baseReflectedGraph]
  | inr c =>
    cases v with
    | inl y => simp [stdEvenPartner, baseReflectedGraph]
    | inr c' =>
      simp only [stdEvenPartner, ne_eq, Sum.inr.injEq, baseReflectedGraph, iff_false, not_and,
        Classical.not_not]
      fin_cases c <;> fin_cases c' <;> decide

private lemma baseReflectedGraph_split {h : ℕ} {S : Finset ℕ}
    (hS : ∀ d ∈ S, 1 ≤ d ∧ d < h) :
    baseReflectedGraph h ((Finset.Ico 1 h : Finset ℕ) : Set ℕ) =
      baseReflectedGraph h (((Finset.Ico 1 h \ S : Finset ℕ) : Set ℕ)) ⊔
        (circulantGraph (2 * h) (S : Set ℕ)).map Function.Embedding.inl ∧
    Disjoint
      (baseReflectedGraph h (((Finset.Ico 1 h \ S : Finset ℕ) : Set ℕ)))
      ((circulantGraph (2 * h) (S : Set ℕ)).map Function.Embedding.inl) := by
  have hsub : S ⊆ Finset.Ico 1 h := fun d hd ↦ Finset.mem_Ico.2 (hS d hd)
  have hunion : ((Finset.Ico 1 h \ S : Finset ℕ) : Set ℕ) ∪ (S : Set ℕ) =
      ((Finset.Ico 1 h : Finset ℕ) : Set ℕ) := by
    rw [← Finset.coe_union, Finset.sdiff_union_of_subset hsub]
  refine ⟨?_, ?_⟩
  · ext u v
    cases u with
    | inl x =>
      cases v with
      | inl y =>
        simp only [baseReflectedGraph, sup_adj, map_adj, Function.Embedding.inl_apply,
          Sum.inl.injEq, exists_eq_right_right, exists_eq_right]
        rw [← hunion, circulantGraph_union, sup_adj]
      | inr c => simp [baseReflectedGraph, map_adj]
    | inr c =>
      cases v with
      | inl y => simp [baseReflectedGraph, map_adj]
      | inr c' => simp [baseReflectedGraph, map_adj]
  · rw [disjoint_iff_inf_le]
    intro u v ⟨h1, h2⟩
    cases u with
    | inl x =>
      cases v with
      | inl y =>
        simp only [baseReflectedGraph, map_adj, Function.Embedding.inl_apply,
          Sum.inl.injEq, exists_eq_right_right, exists_eq_right] at h1 h2
        have hdisj : Disjoint (circulantGraph (2 * h) ((Finset.Ico 1 h \ S : Finset ℕ) : Set ℕ))
            (circulantGraph (2 * h) (S : Set ℕ)) := by
          apply circulantGraph_disjoint
          · intro d hd; rw [Finset.mem_coe, Finset.mem_sdiff, Finset.mem_Ico] at hd; omega
          · intro d hd; rw [Finset.mem_coe] at hd; have := hS d hd; omega
          · rw [Finset.disjoint_coe]; exact disjoint_sdiff_self_left
        exact (disjoint_iff_inf_le.1 hdisj) ⟨h1, h2⟩
      | inr c => simp [map_adj] at h2
    | inr c => simp [map_adj] at h2

private lemma even_cycle_decomp_of_block_tuples {k h a b s p : ℕ}
    (hk : 2 ≤ k) (hh : 2 ≤ h) (hkh : k ≤ h) (ha : 2 ≤ a) (hb : 2 ≤ b) (hs : 2 ≤ s)
    (hab : a * b = k) (hbs : b * s = h) (hap : a * p = h - k + 1)
    (d : Fin p → Fin a → ℕ) (σ : Fin p → Fin a → ℤ) (u : Fin p → ℤ)
    (hσ : ∀ j i, σ j i = 1 ∨ σ j i = -1)
    (hd_range : ∀ j i, 1 ≤ d j i ∧ d j i < h)
    (hd_inj : Function.Injective (fun x : Fin p × Fin a ↦ d x.1 x.2))
    (hP_inj : ∀ j : Fin p, Function.Injective fun i : Fin a ↦
      (blockPartialSum (fun r ↦ σ j r * (d j r : ℤ)) i.val : ZMod s))
    (hsum : ∀ j : Fin p,
      Finset.univ.sum (fun r : Fin a ↦ σ j r * (d j r : ℤ)) = u j * (s : ℤ))
    (hcop : ∀ j : Fin p, Nat.Coprime (u j).natAbs (2 * b)) :
    (baseReflectedGraph h ((Finset.Ico 1 h : Finset ℕ) : Set ℕ)).HasHDecomposition
      (cycleGraph (2 * k)) := by
  let S : Finset ℕ := Finset.univ.image (fun x : Fin p × Fin a ↦ d x.1 x.2)
  have hS_sub : ∀ x ∈ S, 1 ≤ x ∧ x < h := by
    intro x hx; rcases Finset.mem_image.1 hx with ⟨⟨j, i⟩, _, rfl⟩; exact hd_range j i
  have hS_card : S.card = a * p := by
    rw [Finset.card_image_of_injective _ hd_inj, Finset.card_univ, Fintype.card_prod,
      Fintype.card_fin, Fintype.card_fin, mul_comm]
  obtain ⟨hsplit, hdisj⟩ := baseReflectedGraph_split hS_sub
  rw [hsplit]
  apply hasHDecomposition_sup_of_disjoint hdisj
  · have hT_sub : ∀ x ∈ Finset.Ico 1 h \ S, 1 ≤ x ∧ x < h := fun x hx ↦
      Finset.mem_Ico.1 (Finset.mem_sdiff.1 hx).1
    have hS_le : S ⊆ Finset.Ico 1 h := fun x hx ↦ Finset.mem_Ico.2 (hS_sub x hx)
    have hT_card : (Finset.Ico 1 h \ S).card = k - 2 := by
      rw [Finset.card_sdiff_of_subset hS_le, Nat.card_Ico, hS_card]; omega
    exact baseReflected_even_decomp hh hk hT_sub hT_card
  · apply hasHDecomposition_map_embedding
    have h2h : 2 * h = (2 * b) * s := by rw [← hbs]; ring
    have h2k : 2 * k = a * (2 * b) := by rw [← hab]; ring
    have hS_eq : circulantGraph (2 * h) (S : Set ℕ) =
        ⨆ j ∈ (Finset.univ : Finset (Fin p)), circulantGraph (2 * h) (Set.range (d j)) := by
      ext x y
      simp only [circulantGraph_adj, iSup_adj, Finset.mem_univ, iSup_pos, Set.mem_range,
        Finset.mem_coe, S, Finset.mem_image, true_and, Prod.exists]
      exact ⟨fun ⟨hne, _, ⟨j, i, rfl⟩, hpm⟩ ↦ ⟨j, hne, d j i, ⟨i, rfl⟩, hpm⟩,
        fun ⟨j, hne, _, ⟨i, rfl⟩, hpm⟩ ↦ ⟨hne, d j i, ⟨j, i, rfl⟩, hpm⟩⟩
    rw [hS_eq]
    apply hasHDecomposition_biSup_of_pairwiseDisjoint
    · intro j₁ _ j₂ _ hne
      apply circulantGraph_disjoint
      · rintro _ ⟨i, rfl⟩; have := hd_range j₁ i; omega
      · rintro _ ⟨i, rfl⟩; have := hd_range j₂ i; omega
      · rw [Set.disjoint_left]
        rintro _ ⟨i₁, rfl⟩ ⟨i₂, h⟩
        exact hne (congrArg Prod.fst (hd_inj (a₁ := (j₁, i₁)) (a₂ := (j₂, i₂)) h.symm))
    · intro j _
      rw [h2h, h2k]
      exact blockOrbit_circulant_decomp ha (by omega : 2 ≤ 2 * b) hs (d j) (σ j) (hσ j)
        (fun i ↦ by have := hd_range j i; omega)
        (fun i₁ i₂ h ↦ congrArg Prod.snd (hd_inj (a₁ := (j, i₁)) (a₂ := (j, i₂)) h))
        (hP_inj j) (u j) (hsum j) (hcop j)

private lemma even_cycle_decomp_of_quotients {k h a b s p : ℕ}
    (hk : 2 ≤ k) (hh : 2 ≤ h) (hkh : k ≤ h) (ha : 3 ≤ a) (hb : 2 ≤ b) (hs : a + 1 ≤ s)
    (hab : a * b = k) (hbs : b * s = h) (hap : a * p = h - k + 1)
    (c : Fin p → Fin a → ℕ) (u : Fin p → ℤ)
    (hc_lt : ∀ j i, c j i < b)
    (hd_inj : Function.Injective (fun x : Fin p × Fin a ↦
      c x.1 x.2 * s + evenBaseSeqR a s x.2))
    (hsum : ∀ j : Fin p,
      Finset.univ.sum (fun i : Fin a ↦ evenBaseSeqSign a i * (c j i : ℤ)) = u j)
    (hcop : ∀ j : Fin p, Nat.Coprime (u j).natAbs (2 * b)) :
    (baseReflectedGraph h ((Finset.Ico 1 h : Finset ℕ) : Set ℕ)).HasHDecomposition
      (cycleGraph (2 * k)) := by
  let d : Fin p → Fin a → ℕ := fun j i ↦ c j i * s + evenBaseSeqR a s i
  let σ : Fin p → Fin a → ℤ := fun _ i ↦ evenBaseSeqSign a i
  apply even_cycle_decomp_of_block_tuples hk hh hkh (by omega) hb (by omega) hab hbs hap d σ u
  · intro _ i; exact evenBaseSeqSign_eq_pm_one a i
  · intro j i
    have hr := evenBaseSeqR_range ha hs i
    have hc := hc_lt j i
    have hle : c j i * s + s ≤ b * s := by
      rw [show c j i * s + s = (c j i + 1) * s by ring]
      exact Nat.mul_le_mul_right s hc
    dsimp only [d]; rw [← hbs]; omega
  · exact hd_inj
  · intro j
    have hmod : ∀ n ≤ a - 1,
        (blockPartialSum (fun r ↦ σ j r * (d j r : ℤ)) n : ZMod s) =
          (blockPartialSum
            (fun r ↦ evenBaseSeqSign a r * (evenBaseSeqR a s r : ℤ)) n : ZMod s) := by
      intro n
      induction n with
      | zero => intro _; simp
      | succ n ih =>
        intro hn
        rw [blockPartialSum_succ _ (by omega), blockPartialSum_succ _ (by omega)]
        push_cast; rw [ih (by omega)]; simp only [σ, d]
        push_cast; rw [ZMod.natCast_self]; ring
    intro i₁ i₂ heq
    dsimp only at heq
    rw [hmod i₁.val (by omega), hmod i₂.val (by omega)] at heq
    exact evenBaseSeq_partialSums_inj ha hs heq
  · intro j
    have hexp : Finset.univ.sum (fun i : Fin a ↦ σ j i * (d j i : ℤ)) =
        Finset.univ.sum (fun i : Fin a ↦ evenBaseSeqSign a i * (c j i : ℤ)) * (s : ℤ) +
        Finset.univ.sum (fun i : Fin a ↦ evenBaseSeqSign a i * (evenBaseSeqR a s i : ℤ)) := by
      rw [Finset.sum_mul, ← Finset.sum_add_distrib]
      refine Finset.sum_congr rfl fun i _ ↦ ?_
      simp only [σ, d]; push_cast; ring
    rw [hexp, hsum j, evenBaseSeq_sum_zero ha hs, add_zero]
  · exact hcop

private lemma lifted_diff_eq_iff {a s : ℕ} (ha : 3 ≤ a) (hs : a + 1 ≤ s)
    {c₁ c₂ : ℕ} {i₁ i₂ : Fin a}
    (heq : c₁ * s + evenBaseSeqR a s i₁ = c₂ * s + evenBaseSeqR a s i₂) :
    c₁ = c₂ ∧ evenBaseSeqR a s i₁ = evenBaseSeqR a s i₂ := by
  have h1 := evenBaseSeqR_range ha hs i₁
  have h2 := evenBaseSeqR_range ha hs i₂
  have hmod := congrArg (· % s) heq
  rw [Nat.mul_add_mod_self_right, Nat.mul_add_mod_self_right,
    Nat.mod_eq_of_lt h1.2, Nat.mod_eq_of_lt h2.2] at hmod
  have hdiv := congrArg (· / s) heq
  rw [mul_comm c₁ s, mul_comm c₂ s, Nat.mul_add_div (by omega), Nat.mul_add_div (by omega),
    Nat.div_eq_of_lt h1.2, Nat.div_eq_of_lt h2.2] at hdiv
  exact ⟨by omega, hmod⟩

private lemma sum_fin_add_delta {a : ℕ} (σ : Fin a → ℤ) (c : Fin a → ℕ) (base : ℕ)
    (S : Finset (Fin a)) (hzero : ∀ i, i ∉ S → c i = base) :
    Finset.univ.sum (fun i ↦ σ i * (c i : ℤ)) =
      Finset.univ.sum σ * (base : ℤ) +
        S.sum (fun i ↦ σ i * ((c i : ℤ) - (base : ℤ))) := by
  rw [Finset.sum_mul]
  have hS : S.sum (fun i ↦ σ i * ((c i : ℤ) - (base : ℤ))) =
      Finset.univ.sum (fun i ↦ σ i * ((c i : ℤ) - (base : ℤ))) := by
    refine Finset.sum_subset (Finset.subset_univ S) fun i _ hi ↦ ?_
    rw [hzero i hi]; ring
  rw [hS, ← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun i _ ↦ by ring

private lemma even_base_case_d_eq_one {k : ℕ} (hk : 2 ≤ k) :
    (baseReflectedGraph k ((Finset.Ico 1 k : Finset ℕ) : Set ℕ)).HasHDecomposition
      (cycleGraph (2 * k)) := by
  let S : Finset ℕ := {1}
  have hS_sub : ∀ d ∈ S, 1 ≤ d ∧ d < k := by
    intro d hd; rw [Finset.mem_singleton] at hd; subst hd; omega
  obtain ⟨hsplit, hdisj⟩ := baseReflectedGraph_split hS_sub
  rw [hsplit]
  apply hasHDecomposition_sup_of_disjoint hdisj
  · have hT_sub : ∀ d ∈ Finset.Ico 1 k \ S, 1 ≤ d ∧ d < k := fun d hd ↦
      Finset.mem_Ico.1 (Finset.mem_sdiff.1 hd).1
    have hS_le : S ⊆ Finset.Ico 1 k := fun d hd ↦ Finset.mem_Ico.2 (hS_sub d hd)
    have hT_card : (Finset.Ico 1 k \ S).card = k - 2 := by
      rw [Finset.card_sdiff_of_subset hS_le, Nat.card_Ico, Finset.card_singleton]; omega
    exact baseReflected_even_decomp hk hk hT_sub hT_card
  · apply hasHDecomposition_map_embedding
    have hS_coe : (S : Set ℕ) = {1} := Finset.coe_singleton 1
    rw [hS_coe]
    exact circulantGraph_singleton_hasHDecomposition (by omega) (Nat.coprime_one_left (2 * k))

private lemma even_base_case_a_eq_two {k h b p : ℕ}
    (hk : 2 ≤ k) (hh : 2 ≤ h) (hkh : k ≤ h) (hb : 3 ≤ b) (hb_odd : Odd b)
    (hpb : p ≤ b - 1) (hab : 2 * b = k) (hbs : b * 3 = h)
    (hap : 2 * p = h - k + 1) :
    (baseReflectedGraph h ((Finset.Ico 1 h : Finset ℕ) : Set ℕ)).HasHDecomposition
      (cycleGraph (2 * k)) := by
  let d : Fin p → Fin 2 → ℕ := fun j i ↦ 3 * (2 * (j.val / 2) + i.val) + (j.val % 2 + 1)
  let σ : Fin p → Fin 2 → ℤ := fun _ i ↦ if i.val = 0 then -1 else 1
  apply even_cycle_decomp_of_block_tuples hk hh hkh le_rfl (by omega) (by omega) hab hbs hap
    d σ (fun _ ↦ 1)
  · intro _ i; simp only [σ]; split_ifs <;> simp
  · intro j i
    have hj := j.isLt; have hi := i.isLt
    obtain ⟨m, rfl⟩ := hb_odd
    dsimp only [d]; omega
  · rintro ⟨j₁, i₁⟩ ⟨j₂, i₂⟩ heq
    dsimp only [d] at heq
    have hmod := congrArg (· % 3) heq
    have hdiv := congrArg (· / 3) heq
    have hi1 := i₁.isLt; have hi2 := i₂.isLt
    have hj1m : j₁.val % 2 + 1 < 3 := by omega
    have hj2m : j₂.val % 2 + 1 < 3 := by omega
    rw [Nat.mul_add_mod, Nat.mul_add_mod, Nat.mod_eq_of_lt hj1m, Nat.mod_eq_of_lt hj2m] at hmod
    rw [Nat.mul_add_div (by omega), Nat.mul_add_div (by omega),
      Nat.div_eq_of_lt hj1m, Nat.div_eq_of_lt hj2m] at hdiv
    exact Prod.ext (Fin.ext (by dsimp only; omega)) (Fin.ext (by dsimp only; omega))
  · intro j i₁ i₂ heq
    have hd0_ne : ((d j 0 : ℕ) : ZMod 3) ≠ 0 := fun h0 ↦ by
      have hdvd := (ZMod.natCast_eq_zero_iff (d j 0) 3).1 h0
      dsimp only [d] at hdvd; omega
    have hP0 : blockPartialSum (fun r ↦ σ j r * (d j r : ℤ)) 0 = 0 := blockPartialSum_zero _
    have hP1 : blockPartialSum (fun r ↦ σ j r * (d j r : ℤ)) 1 = -(d j 0 : ℤ) := by
      rw [blockPartialSum_succ _ (by omega), blockPartialSum_zero]
      simp only [σ, ↓reduceIte, neg_one_mul, zero_add]; rfl
    fin_cases i₁ <;> fin_cases i₂
    · rfl
    · exfalso; change (blockPartialSum _ 0 : ZMod 3) = (blockPartialSum _ 1 : ZMod 3) at heq
      rw [hP0, hP1] at heq
      simp only [Int.cast_zero, Int.cast_neg, Int.cast_natCast] at heq
      exact hd0_ne (neg_eq_zero.1 heq.symm)
    · exfalso; change (blockPartialSum _ 1 : ZMod 3) = (blockPartialSum _ 0 : ZMod 3) at heq
      rw [hP0, hP1] at heq
      simp only [Int.cast_zero, Int.cast_neg, Int.cast_natCast] at heq
      exact hd0_ne (neg_eq_zero.1 heq)
    · rfl
  · intro j
    rw [Fin.sum_univ_two]
    simp only [σ, d, Fin.val_zero, Fin.val_one, ↓reduceIte, one_ne_zero]
    push_cast; ring
  · intro _; simp

private lemma even_base_case_a_ge_three {k h a b s p : ℕ}
    (hk : 2 ≤ k) (hh : 2 ≤ h) (hkh : k ≤ h) (ha : 3 ≤ a) (hb : 2 ≤ b) (hs : a + 1 ≤ s)
    (hp1 : 1 ≤ p) (hpb : p ≤ b - 1) (hab : a * b = k) (hbs : b * s = h)
    (hap : a * p = h - k + 1) :
    (baseReflectedGraph h ((Finset.Ico 1 h : Finset ℕ) : Set ℕ)).HasHDecomposition
      (cycleGraph (2 * k)) := by
  by_cases ha_even : Even a
  · by_cases hnc : a % 4 = 0 ∨ a + 2 ≤ s
    · -- Subcase 2b(i): a even, no repeated residue
      let c : Fin p → Fin a → ℕ := fun j i ↦ if i.val = 0 then j.val + 1 else j.val
      apply even_cycle_decomp_of_quotients hk hh hkh ha hb hs hab hbs hap c (fun _ ↦ 1)
      · intro j i; have := j.isLt; simp only [c]; split_ifs <;> omega
      · rintro ⟨j₁, i₁⟩ ⟨j₂, i₂⟩ heq
        obtain ⟨hc, hr⟩ := lifted_diff_eq_iff ha hs heq
        have hi : i₁ = i₂ :=
          evenBaseSeqR_inj_of_no_collision ha (hnc.elim Or.inl (fun h ↦ Or.inr (Or.inr h))) hr
        subst hi
        dsimp only [c] at hc
        exact Prod.ext (Fin.ext (by dsimp only; split_ifs at hc <;> omega)) rfl
      · intro j
        let i0 : Fin a := ⟨0, by omega⟩
        rw [sum_fin_add_delta (evenBaseSeqSign a) (c j) j.val {i0} (fun i hi ↦ by
          have hne : i.val ≠ 0 := fun h0 ↦ hi (Finset.mem_singleton.2 (Fin.ext h0))
          simp only [c, hne, ↓reduceIte])]
        rw [evenBaseSeqSign_sum ha, Finset.sum_singleton]
        simp only [ha_even, ↓reduceIte, zero_mul, zero_add, i0, evenBaseSeqSign,
          show (0 : ℕ) ≠ a - 1 by omega, Even.zero, c]
        push_cast; ring
      · intro _; simp
    · -- Subcase 2b(ii): a = 4u + 2 ≥ 6, s = a + 1
      have h2 : a % 4 = 2 := by obtain ⟨t, ht⟩ := ha_even; omega
      have hs_not : ¬ a + 2 ≤ s := fun h ↦ hnc (Or.inr h)
      have hs_eq : s = a + 1 := by omega
      have ha6 : 6 ≤ a := by omega
      have hap_eq : a * p = b + 1 := by
        have hba : h = a * b + b := by rw [← hbs, hs_eq]; ring
        omega
      have h2pb : 2 * p < b := by nlinarith
      set u := a / 4
      let c : Fin p → Fin a → ℕ := fun j i ↦
        if i.val = 2 * u then 2 * j.val + 1
        else if i.val = a - 1 then 2 * j.val
        else j.val
      apply even_cycle_decomp_of_quotients hk hh hkh ha hb hs hab hbs hap c (fun _ ↦ 1)
      · intro j i; have := j.isLt; simp only [c]; split_ifs <;> omega
      · rintro ⟨j₁, i₁⟩ ⟨j₂, i₂⟩ heq
        obtain ⟨hc, hr⟩ := lifted_diff_eq_iff ha hs heq
        rcases evenBaseSeqR_eq_imp_case4 ha h2 hs_not hr with rfl | ⟨hA, hB⟩ | ⟨hA, hB⟩
        · dsimp only [c] at hc
          exact Prod.ext (Fin.ext (by dsimp only; split_ifs at hc <;> omega)) rfl
        · exfalso; dsimp only [c, u] at hc
          rw [hA, hB] at hc
          simp only [show a - 1 ≠ 2 * (a / 4) by omega, ↓reduceIte] at hc; omega
        · exfalso; dsimp only [c, u] at hc
          rw [hA, hB] at hc
          simp only [show a - 1 ≠ 2 * (a / 4) by omega, ↓reduceIte] at hc; omega
      · intro j
        let iA : Fin a := ⟨2 * u, by omega⟩
        let iB : Fin a := ⟨a - 1, by omega⟩
        have hAB : iA ≠ iB := fun h ↦ by have := congrArg Fin.val h; dsimp [iA, iB] at this; omega
        rw [sum_fin_add_delta (evenBaseSeqSign a) (c j) j.val {iA, iB} (fun i hi ↦ by
          simp only [Finset.mem_insert, Finset.mem_singleton, not_or] at hi
          have h1 : i.val ≠ 2 * u := fun h ↦ hi.1 (Fin.ext h)
          have h2' : i.val ≠ a - 1 := fun h ↦ hi.2 (Fin.ext h)
          simp only [c, h1, h2', ↓reduceIte])]
        rw [evenBaseSeqSign_sum ha, Finset.sum_pair hAB]
        have hev2u : Even (2 * u) := ⟨u, by omega⟩
        simp only [ha_even, ↓reduceIte, zero_mul, zero_add, iA, iB, evenBaseSeqSign,
          show 2 * u ≠ a - 1 by omega, show a - 1 ≠ 2 * u by omega, hev2u, c]
        push_cast; ring
      · intro _; simp
  · by_cases hnc : a % 4 = 3 ∨ a + 2 ≤ s
    · -- Subcase 2b(iii): a odd, no repeated residue
      let c : Fin p → Fin a → ℕ := fun j i ↦
        if i.val = 0 then evenCoprimeX j.val
        else if i.val = 1 then evenCoprimeZ b j.val
        else if i.val = a - 1 then evenCoprimeY b j.val
        else j.val
      let u_fn : Fin p → ℤ := fun j ↦
        (evenCoprimeX j.val : ℤ) + (evenCoprimeY b j.val : ℤ) - (evenCoprimeZ b j.val : ℤ)
      apply even_cycle_decomp_of_quotients hk hh hkh ha hb hs hab hbs hap c u_fn
      · intro j i
        have hlt := evenCoprimeTriple_lt hb ⟨j.val, by have := j.isLt; omega⟩
        dsimp only at hlt; have := j.isLt
        simp only [c]; split_ifs <;> omega
      · rintro ⟨j₁, i₁⟩ ⟨j₂, i₂⟩ heq
        obtain ⟨hc, hr⟩ := lifted_diff_eq_iff ha hs heq
        have hi : i₁ = i₂ := evenBaseSeqR_inj_of_no_collision ha (Or.inr hnc) hr
        subst hi
        obtain ⟨hx, hy, hz⟩ := evenCoprimeTriple_inj b
        have hj1 : j₁.val < b - 1 := by have := j₁.isLt; omega
        have hj2 : j₂.val < b - 1 := by have := j₂.isLt; omega
        dsimp only [c] at hc
        refine Prod.ext (Fin.ext ?_) rfl
        dsimp only
        split_ifs at hc
        · exact congrArg (Fin.val (n := b - 1)) (hx (a₁ := ⟨j₁.val, hj1⟩) (a₂ := ⟨j₂.val, hj2⟩) hc)
        · exact congrArg (Fin.val (n := b - 1)) (hz (a₁ := ⟨j₁.val, hj1⟩) (a₂ := ⟨j₂.val, hj2⟩) hc)
        · exact congrArg (Fin.val (n := b - 1)) (hy (a₁ := ⟨j₁.val, hj1⟩) (a₂ := ⟨j₂.val, hj2⟩) hc)
        · exact hc
      · intro j
        let i0 : Fin a := ⟨0, by omega⟩; let i1 : Fin a := ⟨1, by omega⟩
        let i2 : Fin a := ⟨a - 1, by omega⟩
        have h01 : i0 ≠ i1 := fun h ↦ by have := congrArg Fin.val h; dsimp [i0, i1] at this; omega
        have h02 : i0 ≠ i2 := fun h ↦ by have := congrArg Fin.val h; dsimp [i0, i2] at this; omega
        have h12 : i1 ≠ i2 := fun h ↦ by have := congrArg Fin.val h; dsimp [i1, i2] at this; omega
        rw [sum_fin_add_delta (evenBaseSeqSign a) (c j) j.val {i0, i1, i2} (fun i hi ↦ by
          simp only [Finset.mem_insert, Finset.mem_singleton, not_or] at hi
          simp only [c, show i.val ≠ 0 from fun h ↦ hi.1 (Fin.ext h),
            show i.val ≠ 1 from fun h ↦ hi.2.1 (Fin.ext h),
            show i.val ≠ a - 1 from fun h ↦ hi.2.2 (Fin.ext h), ↓reduceIte])]
        rw [evenBaseSeqSign_sum ha,
          Finset.sum_insert
            (by simp only [Finset.mem_insert, Finset.mem_singleton, not_or]; exact ⟨h01, h02⟩),
          Finset.sum_pair h12]
        have hne1 : ¬ Even (1 : ℕ) := by decide
        simp only [ha_even, ↓reduceIte, one_mul, i0, i1, i2, evenBaseSeqSign,
          show (0 : ℕ) ≠ a - 1 by omega, show (1 : ℕ) ≠ a - 1 by omega,
          show (1 : ℕ) ≠ 0 by omega, show a - 1 ≠ 0 by omega, show a - 1 ≠ 1 by omega,
          Even.zero, hne1, c, u_fn]
        ring
      · intro j; exact evenCoprimeTriple_coprime hb ⟨j.val, by have := j.isLt; omega⟩
    · -- Subcase 2b(iv): a = 4u + 1 ≥ 5, s = a + 1
      have h1 : a % 4 = 1 := by rw [Nat.even_iff] at ha_even; omega
      have hs_not : ¬ a + 2 ≤ s := fun h ↦ hnc (Or.inr h)
      have hs_eq : s = a + 1 := by omega
      have ha5 : 5 ≤ a := by omega
      have hap_eq : a * p = b + 1 := by have hba : h = a * b + b := by rw [← hbs, hs_eq]; ring
                                        omega
      have h2pb : 2 * p + 2 ≤ b := by nlinarith
      set u := a / 4
      have : 1 ≤ u := by omega
      let c : Fin p → Fin a → ℕ := fun j i ↦
        if i.val = 2 * u - 1 then 4 * (j.val / 2) + j.val % 2
        else if i.val = a - 1 then 4 * (j.val / 2) + j.val % 2 + 2
        else if i.val = 2 * u + 1 then 2 * j.val + 1 else j.val
      apply even_cycle_decomp_of_quotients hk hh hkh ha hb hs hab hbs hap c (fun _ ↦ 1)
      · intro j i; have := j.isLt; simp only [c]; split_ifs <;> omega
      · rintro ⟨j₁, i₁⟩ ⟨j₂, i₂⟩ heq
        obtain ⟨hc, hr⟩ := lifted_diff_eq_iff ha hs heq
        rcases evenBaseSeqR_eq_imp_case6 ha h1 hs_not hr with rfl | ⟨hA, hB⟩ | ⟨hA, hB⟩
        · dsimp only [c] at hc
          exact Prod.ext (Fin.ext (by dsimp only; split_ifs at hc <;> omega)) rfl
        · exfalso; dsimp only [c, u] at hc; rw [hA, hB] at hc
          simp only [show a - 1 ≠ 2 * (a / 4) - 1 by omega, ↓reduceIte] at hc; omega
        · exfalso; dsimp only [c, u] at hc; rw [hA, hB] at hc
          simp only [show a - 1 ≠ 2 * (a / 4) - 1 by omega, ↓reduceIte] at hc; omega
      · intro j
        let iA : Fin a := ⟨2 * u - 1, by omega⟩; let iB : Fin a := ⟨a - 1, by omega⟩
        let iC : Fin a := ⟨2 * u + 1, by omega⟩
        have hAB : iA ≠ iB := fun h ↦ by have := congrArg Fin.val h; dsimp [iA, iB] at this; omega
        have hAC : iA ≠ iC := fun h ↦ by have := congrArg Fin.val h; dsimp [iA, iC] at this; omega
        have hBC : iB ≠ iC := fun h ↦ by have := congrArg Fin.val h; dsimp [iB, iC] at this; omega
        rw [sum_fin_add_delta (evenBaseSeqSign a) (c j) j.val {iA, iB, iC} (fun i hi ↦ by
          simp only [Finset.mem_insert, Finset.mem_singleton, not_or] at hi
          simp only [c, show i.val ≠ 2 * u - 1 from fun h ↦ hi.1 (Fin.ext h),
            show i.val ≠ a - 1 from fun h ↦ hi.2.1 (Fin.ext h),
            show i.val ≠ 2 * u + 1 from fun h ↦ hi.2.2 (Fin.ext h), ↓reduceIte])]
        rw [evenBaseSeqSign_sum ha,
          Finset.sum_insert
            (by simp only [Finset.mem_insert, Finset.mem_singleton, not_or]; exact ⟨hAB, hAC⟩),
          Finset.sum_pair hBC]
        have ho1 : ¬ Even (2 * u - 1) := by rw [Nat.even_iff]; omega
        have ho3 : ¬ Even (2 * u + 1) := by rw [Nat.even_iff]; omega
        simp only [ha_even, ↓reduceIte, one_mul, iA, iB, iC, evenBaseSeqSign,
          show 2 * u - 1 ≠ a - 1 by omega, show a - 1 ≠ 2 * u - 1 by omega,
          show 2 * u + 1 ≠ 2 * u - 1 by omega, show 2 * u + 1 ≠ a - 1 by omega, ho1, ho3, c]
        push_cast; ring
      · intro _; simp

private lemma even_base_case2 {k r : ℕ} (hk : 2 ≤ k) (hkr : k < r) (hr2k : r < 2 * k)
    (hkdvd : k ∣ r * (r - 1)) (hd1 : r - k ≠ 1) :
    (baseReflectedGraph (r - 1) ((Finset.Ico 1 (r - 1) : Finset ℕ) : Set ℕ)).HasHDecomposition
      (cycleGraph (2 * k)) := by
  set h := r - 1; have hr_eq : h + 1 = r := (by omega)
  have hh : 2 ≤ h := (by omega); have hkh : k ≤ h := (by omega)
  set a := Nat.gcd k r; set b := k / a; set q := r / a
  have ha_dvd_k : a ∣ k := Nat.gcd_dvd_left k r
  have ha_dvd_r : a ∣ r := Nat.gcd_dvd_right k r
  have hab : a * b = k := Nat.mul_div_cancel' ha_dvd_k
  have haq : a * q = r := Nat.mul_div_cancel' ha_dvd_r
  have ha_pos : 0 < a := Nat.gcd_pos_of_pos_left r (by omega)
  have hcop_bq : Nat.Coprime b q := Nat.coprime_div_gcd_div_gcd ha_pos
  have hb_dvd_h : b ∣ h := by
    have h1 : a * b ∣ a * (q * h) := by rw [hab, ← mul_assoc, haq]; exact hkdvd
    exact hcop_bq.dvd_of_dvd_mul_left ((Nat.mul_dvd_mul_iff_left ha_pos).1 h1)
  have hcop_ab : Nat.Coprime a b := by
    have hcop_rh : Nat.Coprime r h := by
      rw [Nat.coprime_iff_gcd_eq_one]
      have hd : Nat.gcd r h ∣ r - h := Nat.dvd_sub (Nat.gcd_dvd_left _ _) (Nat.gcd_dvd_right _ _)
      rw [show r - h = 1 by omega] at hd; exact Nat.dvd_one.1 hd
    exact (hcop_rh.coprime_dvd_left ha_dvd_r).coprime_dvd_right hb_dvd_h
  set s := h / b; have hbs : b * s = h := Nat.mul_div_cancel' hb_dvd_h
  have ha2 : 2 ≤ a := by
    by_contra hlt2; have ha1 : a = 1 := (by omega)
    have hbk : b = k := by rw [← hab, ha1, one_mul]
    rw [hbk] at hb_dvd_h; obtain ⟨c, hc⟩ := hb_dvd_h
    have hc1 : c = 1 := (by nlinarith)
    rw [hc1, mul_one] at hc; omega
  have hb_pos : 0 < b := Nat.pos_of_ne_zero fun hb0 ↦ by rw [hb0, mul_zero] at hab; omega
  have hb2 : 2 ≤ b := by
    by_contra hlt2; have hb1 : b = 1 := (by omega)
    have hak : a = k := by rw [← hab, hb1, mul_one]
    rw [hak] at ha_dvd_r; obtain ⟨c, hc⟩ := ha_dvd_r
    have : 1 < c ∧ c < 2 := ⟨by nlinarith, by nlinarith⟩; omega
  have hbq : b < q := (by nlinarith); have hq2b : q < 2 * b := (by nlinarith)
  set p := q - b; have hp1 : 1 ≤ p := (by omega); have hpb : p ≤ b - 1 := (by omega)
  have hap : a * p = h - k + 1 := by
    have h1 : a * p = a * q - a * b := Nat.mul_sub a q b
    rw [haq, hab] at h1; omega
  have has : a + 1 ≤ s := by
    have hle : a ≤ s := (by nlinarith)
    by_contra hlt_s; have : s = a := (by omega)
    have hr_eq' : r = a * b + 1 := (by nlinarith)
    have hdvd1 : a ∣ 1 := by
      have : a ∣ r - a * b := Nat.dvd_sub ha_dvd_r ⟨b, rfl⟩
      rwa [show r - a * b = 1 by omega] at this
    have := Nat.dvd_one.1 hdvd1; omega
  have hs2a : s < 2 * a := (by nlinarith)
  by_cases ha_eq2 : a = 2
  · have hs3 : s = 3 := (by omega)
    have hb_odd : Odd b := (Nat.coprime_two_left).1 (ha_eq2 ▸ hcop_ab)
    have hb3 : 3 ≤ b := by obtain ⟨m, hm⟩ := hb_odd; omega
    rw [ha_eq2] at hab hap; rw [hs3] at hbs
    exact even_base_case_a_eq_two hk hh hkh hb3 hb_odd hpb hab hbs hap
  · exact even_base_case_a_ge_three hk hh hkh (by omega) hb2 has hp1 hpb hab hbs hap

/-! ### Main Base-Range Theorem -/

/-- **Even base-range theorem**: for every even `m ≥ 4`, every finite vertex type `V` of even
cardinality `n` satisfying `m ≤ n < 2 * m` and `m ∣ n * (n - 2) / 2`, and every `1`-factor `I`
of `completeGraph V`, the graph `completeGraph V \ I` admits a `C_m`-decomposition. -/
theorem even_cycle_decomp_base_range {V : Type*} [Fintype V] {I : SimpleGraph V} {m : ℕ}
    (hI : (completeGraph V).IsKFactor I 1) (hm_even : Even m) (hn_even : Even (Fintype.card V))
    (hm4 : 4 ≤ m) (hmn : m ≤ Fintype.card V) (hlt : Fintype.card V < 2 * m)
    (hdvd : m ∣ Fintype.card V * (Fintype.card V - 2) / 2) :
    (completeGraph V \ I).HasHDecomposition (cycleGraph m) := by
  rcases eq_or_lt_of_le hmn with hmeq | hmlt
  · rw [hmeq]; exact walecki_even_hasHDecomposition hn_even (by omega) hI
  · obtain ⟨k, rfl⟩ := hm_even; rw [← two_mul] at *
    obtain ⟨r, hr⟩ := hn_even
    have hr_eq : Fintype.card V = 2 * r := (by omega)
    have hk : 2 ≤ k := (by omega); have hkr : k < r := (by omega)
    have hr2k : r < 2 * k := (by omega)
    have hkdvd : k ∣ r * (r - 1) := by
      have hdiv : Fintype.card V * (Fintype.card V - 2) / 2 = 2 * (r * (r - 1)) := by
        rw [hr_eq, show 2 * r - 2 = 2 * (r - 1) by omega,
          show 2 * r * (2 * (r - 1)) = 2 * (2 * (r * (r - 1))) by ring,
          Nat.mul_div_right _ (by omega)]
      rw [hdiv] at hdvd; exact (Nat.mul_dvd_mul_iff_left (by omega : 0 < 2)).1 hdvd
    set h := r - 1; have hh : 2 ≤ h := (by omega); have : NeZero (2 * h) := ⟨by omega⟩
    have hcard : Fintype.card (ZMod (2 * h) ⊕ Fin 2) = Fintype.card V := by
      rw [Fintype.card_sum, ZMod.card, Fintype.card_fin, hr_eq]; omega
    obtain ⟨eG⟩ := completeGraph_sdiff_iso_of_isKFactor_one hcard
      (isOneFactor_stdEvenPartner (by omega)).isKFactor_toSimpleGraph hI
    suffices href : (baseReflectedGraph h ((Finset.Ico 1 h : Finset ℕ) : Set ℕ)).HasHDecomposition
        (cycleGraph (2 * k)) by
      rw [← completeGraph_sdiff_stdEven_eq_reflected hh] at href
      exact href.congr eG Iso.refl
    by_cases hd1 : r - k = 1
    · have hhk : h = k := (by omega); rw [hhk]; exact even_base_case_d_eq_one hk
    · exact even_base_case2 hk hkr hr2k hkdvd hd1

end PaperLib.SimpleGraph
