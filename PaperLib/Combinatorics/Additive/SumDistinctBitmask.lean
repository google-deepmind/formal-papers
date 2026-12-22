module

public import PaperLib.Combinatorics.Additive.SumDistinct

import Mathlib.Data.Nat.Bitwise
import Mathlib.Tactic.FinCases

/-!
# Bitmask Reflection Certifiers for the $ES$-Sequence and Sum-Distinct Subsets

Pure-kernel bitmask reflection engine in namespace `Nat` for certifying finite sum-distinct witness
sets (`Nat.checkListSD`), non-existence of finite sum-distinct subsets of `{1, ..., hi}` of fixed
cardinality under Erdős–Moser quadratic-sum pruning (`Nat.dfsPrim`) and bounded low-element
cardinality constraints (`Nat.dfsBddPrim`), exact certified values `Nat.esSeq_five` (`13`),
`Nat.esSeq_six` (`24`), and `Nat.esSeq_seven` (`44`), and certified small-subset obstructions on
small initial intervals `{1, ..., hi}`.

## Main declarations

* `Nat.topSqPrim`, `Nat.checkLastPrim`, `Nat.dfsStepPrim`, `Nat.dfsPrim`: Erdős–Moser-pruned
  bitmask DFS certifier using `Nat` kernel primitives.
* `Nat.minNat`, `Nat.maxSqBddPrim`, `Nat.dfsStepBddPrim`, `Nat.dfsBddPrim`, `Nat.allRange`,
  `Nat.checkBranch1`, `Nat.checkListSD`: bounded low-element cardinality certifier
  (`#(A.filter (· ≤ lowCut)) ≥ nl`), range combinator, and positive witness checker.
* `Nat.MaskEncodes`, `Nat.hasDistinctSubsetSums_of_checkListSD`,
  `Nat.not_exists_hasDistinctSubsetSums_of_dfsPrim_false`, `Nat.dfsBddPrim_false_sound`,
  `Nat.not_exists_of_allRange_checkBranch1`: formal soundness theorems connecting the computable
  bitmask evaluators to `Finset.HasDistinctSubsetSums`.
* `Nat.esSeq_five`, `Nat.esSeq_six`, `Nat.esSeq_seven`: exact certified values `ES(5) = 13`,
  `ES(6) = 24`, and `ES(7) = 44`.
* `Nat.mem_twelve_of_hasDistinctSubsetSums_Icc_thirteen`,
  `Nat.card_filter_le_five_of_hasDistinctSubsetSums_Icc_fifteen`,
  `Nat.card_filter_le_nine_le_ge_twentyfour_of_hasDistinctSubsetSums_Icc_thirty`: certified
  small-subset obstructions on `{1, ..., 13}`, `{1, ..., 15}`, and `{1, ..., 30}`.

## References

* Arun J Manattu, Aparna Lakshmanan S, *Erd\H{o}s Conjecture and AR-Labeling*, arXiv:2502.19182
  (2025) (source licensed under CC BY 4.0).
-/

@[expose] public section

namespace Nat

open Finset

/-! ### 1. Kernel Bitmask Evaluators and Witness Checkers -/

/-- Fast kernel specialization of `Nat.topSqSum m k` using `Nat` primitives for `k ≤ 6`. -/
def topSqPrim (m : ℕ) : ℕ → ℕ
  | 0 => 0
  | 1 => Nat.mul m m
  | 2 => Nat.add (Nat.mul m m) (Nat.mul (Nat.sub m 1) (Nat.sub m 1))
  | 3 => Nat.add (Nat.add (Nat.mul m m) (Nat.mul (Nat.sub m 1) (Nat.sub m 1)))
      (Nat.mul (Nat.sub m 2) (Nat.sub m 2))
  | 4 => Nat.add (Nat.add (Nat.add (Nat.mul m m) (Nat.mul (Nat.sub m 1) (Nat.sub m 1)))
      (Nat.mul (Nat.sub m 2) (Nat.sub m 2))) (Nat.mul (Nat.sub m 3) (Nat.sub m 3))
  | 5 => Nat.add (Nat.add (Nat.add (Nat.add (Nat.mul m m)
      (Nat.mul (Nat.sub m 1) (Nat.sub m 1))) (Nat.mul (Nat.sub m 2) (Nat.sub m 2)))
      (Nat.mul (Nat.sub m 3) (Nat.sub m 3))) (Nat.mul (Nat.sub m 4) (Nat.sub m 4))
  | 6 => Nat.add (Nat.add (Nat.add (Nat.add (Nat.add (Nat.mul m m)
      (Nat.mul (Nat.sub m 1) (Nat.sub m 1))) (Nat.mul (Nat.sub m 2) (Nat.sub m 2)))
      (Nat.mul (Nat.sub m 3) (Nat.sub m 3))) (Nat.mul (Nat.sub m 4) (Nat.sub m 4)))
      (Nat.mul (Nat.sub m 5) (Nat.sub m 5))
  | k => Nat.topSqSum m k

/-- Base-case `r = 1` check: returns `true` iff some `x ∈ {1, ..., hi}` satisfying
`needSq ≤ curSq + x ^ 2` does not collide with the subset-sum bitmask `mask`. -/
def checkLastPrim (needSq hi mask curSq : ℕ) : Bool :=
  match Nat.blt (Nat.add curSq (Nat.mul hi hi)) needSq with
  | true => false
  | false =>
    match hi with
    | 0 => false
    | h + 1 =>
      match Nat.beq (Nat.land mask (Nat.shiftLeft mask (h + 1))) 0 with
      | true => true
      | false => checkLastPrim needSq h mask curSq

/-- Structural recursion loop over `hi` for `Nat.dfsPrim`, checking candidates `h + 1` down to `1`
until `curSq + topSqPrim (h + 1) rem < needSq`. -/
def dfsStepPrim (needSq rem : ℕ) (rec : ℕ → ℕ → ℕ → Bool)
    (hi mask curSq : ℕ) : Bool :=
  match hi with
  | 0 => false
  | h + 1 =>
    let h1 := h + 1
    match Nat.blt (Nat.add curSq (topSqPrim h1 rem)) needSq with
    | true => false
    | false =>
      let sh := Nat.shiftLeft mask h1
      match Nat.beq (Nat.land mask sh) 0 with
      | true =>
        match rec h (Nat.lor mask sh) (Nat.add curSq (Nat.mul h1 h1)) with
        | true => true
        | false => dfsStepPrim needSq rem rec h mask curSq
      | false => dfsStepPrim needSq rem rec h mask curSq

/-- Erdős–Moser-pruned bitmask DFS searching for `r` elements in `{1, ..., hi}` extending the
prefix encoded by `(mask, curSq)` while maintaining distinct subset sums and reaching square sum at
least `needSq`. -/
def dfsPrim (needSq : ℕ) : ℕ → ℕ → ℕ → ℕ → Bool
  | 0, _, _, _ => true
  | 1, hi, mask, curSq => checkLastPrim needSq hi mask curSq
  | r + 1, hi, mask, curSq =>
    match Nat.blt (Nat.add curSq (topSqPrim hi (r + 1))) needSq with
    | true => false
    | false => dfsStepPrim needSq (r + 1) (dfsPrim needSq r) hi mask curSq

/-- Kernel-friendly minimum of two natural numbers. -/
def minNat (a b : ℕ) : ℕ :=
  match Nat.ble a b with
  | true => a
  | false => b

/-- Upper bound on the sum of squares of `rem` elements in `{1, ..., hi}` containing at least
`needLow` elements at most `lowCut`. -/
def maxSqBddPrim (hi lowCut needLow rem : ℕ) : ℕ :=
  match needLow with
  | 0 => topSqPrim hi rem
  | _ =>
    let s := minNat needLow rem
    Nat.add (topSqPrim hi (Nat.sub rem s)) (topSqPrim (minNat hi lowCut) s)

/-- Structural recursion loop over `hi` for `Nat.dfsBddPrim`, tracking remaining required low
elements `≤ lowCut`. -/
def dfsStepBddPrim (needSq lowCut needLow rem : ℕ) (rec : ℕ → ℕ → ℕ → ℕ → Bool)
    (hi mask curSq : ℕ) : Bool :=
  match hi with
  | 0 => false
  | h + 1 =>
    let h1 := h + 1
    match Nat.blt (Nat.add curSq (maxSqBddPrim h1 lowCut needLow rem)) needSq with
    | true => false
    | false =>
      let sh := Nat.shiftLeft mask h1
      match Nat.beq (Nat.land mask sh) 0 with
      | false => dfsStepBddPrim needSq lowCut needLow rem rec h mask curSq
      | true =>
        let ok := match needLow with
          | 0 => rec 0 h (Nat.lor mask sh) (Nat.add curSq (Nat.mul h1 h1))
          | k + 1 =>
            match Nat.ble h1 lowCut with
            | true => rec k h (Nat.lor mask sh) (Nat.add curSq (Nat.mul h1 h1))
            | false => rec (k + 1) h (Nat.lor mask sh) (Nat.add curSq (Nat.mul h1 h1))
        match ok with
        | true => true
        | false => dfsStepBddPrim needSq lowCut needLow rem rec h mask curSq

/-- Erdős–Moser-pruned bitmask DFS additionally requiring at least `nl` chosen elements in
`{1, ..., lowCut}`. -/
def dfsBddPrim (needSq lowCut : ℕ) : ℕ → ℕ → ℕ → ℕ → ℕ → Bool
  | 0, _, _, _, _ => true
  | 1, 0, hi, mask, curSq => checkLastPrim needSq hi mask curSq
  | 1, 1, hi, mask, curSq => checkLastPrim needSq (minNat hi lowCut) mask curSq
  | 1, _ + 2, _, _, _ => false
  | r + 1, nl, hi, mask, curSq =>
    match Nat.blt (Nat.add curSq (maxSqBddPrim hi lowCut nl (r + 1))) needSq with
    | true => false
    | false =>
      match Nat.blt hi (r + 1) || Nat.blt (minNat hi lowCut) nl with
      | true => false
      | false =>
        let top := match Nat.ble (r + 1) nl with
          | true => minNat hi lowCut
          | false => hi
        dfsStepBddPrim needSq lowCut nl (r + 1) (dfsBddPrim needSq lowCut r) top mask curSq

/-- Evaluates `f` across the contiguous range `[a, a + n)` without list allocation. -/
def allRange (f : ℕ → Bool) : ℕ → ℕ → Bool
  | _, 0 => true
  | a, n + 1 =>
    match f a with
    | true => allRange f (a + 1) n
    | false => false

/-- Branch helper checking that no `r`-element extension below `x` succeeds once `x` is appended
to `(mask, curSq)`. -/
def checkBranch1 (needSq r mask curSq x : ℕ) : Bool :=
  let sh := Nat.shiftLeft mask x
  match Nat.beq (Nat.land mask sh) 0 with
  | false => true
  | true => !dfsPrim needSq r (x - 1) (Nat.lor mask sh) (Nat.add curSq (Nat.mul x x))

/-- Positive witness verifier: checks sequentially via bitmask collisions that all entries of `xs`
form a set with distinct subset sums. -/
def checkListSD (mask : ℕ) : List ℕ → Bool
  | [] => true
  | x :: xs =>
    let sh := Nat.shiftLeft mask x
    match Nat.beq (Nat.land mask sh) 0 with
    | true => checkListSD (Nat.lor mask sh) xs
    | false => false

/-! ### 2. Soundness of the Bitmask Invariant and Search Prunings -/

/-- `MaskEncodes P mask` states that bit `s` of `mask` is `true` iff `s` is a subset sum of `P`. -/
def MaskEncodes (P : Finset ℕ) (mask : ℕ) : Prop :=
  ∀ s : ℕ, mask.testBit s = true ↔ ∃ T ⊆ P, ∑ y ∈ T, y = s

/-- The singleton bitmask `1` encodes the subset sums of `∅`. -/
theorem maskEncodes_empty : MaskEncodes ∅ 1 := by
  intro s
  rw [Nat.testBit_one_eq_true_iff_self_eq_zero]
  constructor
  · rintro rfl; exact ⟨∅, Finset.Subset.refl _, rfl⟩
  · rintro ⟨T, hT, hsum⟩
    rw [Finset.subset_empty] at hT
    subst hT
    simpa using hsum.symm

/-- Updating `mask ↦ mask ||| (mask <<< x)` maintains `MaskEncodes (insert x P)` when `x ∉ P`. -/
theorem maskEncodes_insert {P : Finset ℕ} {mask x : ℕ} (hx : x ∉ P)
    (hm : MaskEncodes P mask) :
    MaskEncodes (insert x P) (mask ||| (mask <<< x)) := by
  intro s
  rw [Nat.testBit_lor, Bool.or_eq_true, Nat.testBit_shiftLeft, Bool.and_eq_true, decide_eq_true_eq]
  constructor
  · rintro (hs | ⟨hle, hsx⟩)
    · obtain ⟨T, hTP, rfl⟩ := (hm s).1 hs
      exact ⟨T, hTP.trans (Finset.subset_insert _ _), rfl⟩
    · obtain ⟨T, hTP, hsum⟩ := (hm (s - x)).1 hsx
      have hxT : x ∉ T := fun hmem ↦ hx (hTP hmem)
      refine ⟨insert x T, Finset.insert_subset_insert x hTP, ?_⟩
      rw [Finset.sum_insert hxT, hsum, add_comm]
      exact Nat.sub_add_cancel hle
  · rintro ⟨T, hT, rfl⟩
    by_cases hxT : x ∈ T
    · right
      have hTe : T.erase x ⊆ P := fun y hy ↦ by
        obtain ⟨hne, hyT⟩ := Finset.mem_erase.1 hy
        exact (Finset.mem_insert.1 (hT hyT)).resolve_left hne
      have hxle : x ≤ ∑ y ∈ T, y := by
        rw [← Finset.add_sum_erase T (fun y ↦ y) hxT]
        exact Nat.le_add_right _ _
      have hsub : ∑ y ∈ T.erase x, y = (∑ y ∈ T, y) - x := by
        have hadd := Finset.add_sum_erase T (fun y ↦ y) hxT
        omega
      exact ⟨hxle, (hm _).2 ⟨T.erase x, hTe, hsub⟩⟩
    · left
      have hTP : T ⊆ P := fun y hy ↦
        (Finset.mem_insert.1 (hT hy)).resolve_left (fun h ↦ hxT (h ▸ hy))
      exact (hm _).2 ⟨T, hTP, rfl⟩

/-- If `insert x P` has distinct subset sums and `x ∉ P`, then `mask &&& (mask <<< x) = 0`. -/
theorem land_shiftLeft_eq_zero_of_hasDistinctSubsetSums
    {P : Finset ℕ} {mask x : ℕ} (hm : MaskEncodes P mask)
    (hx : x ∉ P) (hsd : (insert x P).HasDistinctSubsetSums) :
    mask &&& (mask <<< x) = 0 := by
  apply Nat.eq_of_testBit_eq
  intro s
  rw [Nat.zero_testBit, Bool.eq_false_iff]
  intro ht
  rw [Nat.testBit_land, Bool.and_eq_true, Nat.testBit_shiftLeft, Bool.and_eq_true,
    decide_eq_true_eq] at ht
  obtain ⟨hs, hle, hsx⟩ := ht
  obtain ⟨T, hTP, hT⟩ := (hm s).1 hs
  obtain ⟨S, hSP, hS⟩ := (hm (s - x)).1 hsx
  have hxS : x ∉ S := fun h ↦ hx (hSP h)
  have heq : insert x S = T := by
    refine Finset.hasDistinctSubsetSums_iff.1 hsd
      (Finset.insert_subset_insert x hSP) (hTP.trans (Finset.subset_insert _ _)) ?_
    rw [Finset.sum_insert hxS, hS, hT, add_comm]
    exact Nat.sub_add_cancel hle
  have : x ∈ T := heq ▸ Finset.mem_insert_self x S
  exact hx (hTP this)

/-- If `mask &&& (mask <<< x) = 0` and `P` has distinct subset sums, then `x ∉ P` and
`insert x P` has distinct subset sums. -/
theorem hasDistinctSubsetSums_insert_of_land_eq_zero
    {P : Finset ℕ} {mask x : ℕ} (hm : MaskEncodes P mask)
    (hsd : P.HasDistinctSubsetSums) (hland : mask &&& (mask <<< x) = 0) :
    (insert x P).HasDistinctSubsetSums ∧ x ∉ P := by
  have hxnot : x ∉ P := by
    intro hmem
    have h0 : mask.testBit 0 = true := (hm 0).2 ⟨∅, Finset.empty_subset _, rfl⟩
    have hxbit : mask.testBit x = true :=
      (hm x).2 ⟨{x}, Finset.singleton_subset_iff.2 hmem, by simp⟩
    have hland_bit := congrArg (fun n ↦ n.testBit x) hland
    rw [Nat.testBit_land, Nat.testBit_shiftLeft, Nat.zero_testBit] at hland_bit
    simp [hxbit, h0] at hland_bit
  refine ⟨?_, hxnot⟩
  rw [Finset.hasDistinctSubsetSums_iff]
  intro S hS T hT hsum
  by_cases hxS : x ∈ S <;> by_cases hxT : x ∈ T
  · have hSe : S.erase x ⊆ P := fun y hy ↦ by
      obtain ⟨hne, hyS⟩ := Finset.mem_erase.1 hy
      exact (Finset.mem_insert.1 (hS hyS)).resolve_left hne
    have hTe : T.erase x ⊆ P := fun y hy ↦ by
      obtain ⟨hne, hyT⟩ := Finset.mem_erase.1 hy
      exact (Finset.mem_insert.1 (hT hyT)).resolve_left hne
    have hsum_e : ∑ y ∈ S.erase x, y = ∑ y ∈ T.erase x, y := by
      have h1 := Finset.add_sum_erase S (fun y ↦ y) hxS
      have h2 := Finset.add_sum_erase T (fun y ↦ y) hxT
      omega
    have heq := Finset.hasDistinctSubsetSums_iff.1 hsd hSe hTe hsum_e
    rw [← Finset.insert_erase hxS, ← Finset.insert_erase hxT, heq]
  · have hSe : S.erase x ⊆ P := fun y hy ↦ by
      obtain ⟨hne, hyS⟩ := Finset.mem_erase.1 hy
      exact (Finset.mem_insert.1 (hS hyS)).resolve_left hne
    have hTP : T ⊆ P := fun y hy ↦
      (Finset.mem_insert.1 (hT hy)).resolve_left (fun h ↦ hxT (h ▸ hy))
    have hsle : x ≤ ∑ y ∈ T, y := by
      rw [← hsum, ← Finset.add_sum_erase S (fun y ↦ y) hxS]
      exact Nat.le_add_right _ _
    have hs1 : mask.testBit (∑ y ∈ T, y) = true := (hm _).2 ⟨T, hTP, rfl⟩
    have hs2 : mask.testBit ((∑ y ∈ T, y) - x) = true := by
      refine (hm _).2 ⟨S.erase x, hSe, ?_⟩
      have h1 := Finset.add_sum_erase S (fun y ↦ y) hxS
      omega
    have hland_bit := congrArg (fun n ↦ n.testBit (∑ y ∈ T, y)) hland
    rw [Nat.testBit_land, Nat.testBit_shiftLeft, Nat.zero_testBit] at hland_bit
    simp [hs1, hsle, hs2] at hland_bit
  · have hSP : S ⊆ P := fun y hy ↦
      (Finset.mem_insert.1 (hS hy)).resolve_left (fun h ↦ hxS (h ▸ hy))
    have hTe : T.erase x ⊆ P := fun y hy ↦ by
      obtain ⟨hne, hyT⟩ := Finset.mem_erase.1 hy
      exact (Finset.mem_insert.1 (hT hyT)).resolve_left hne
    have hsle : x ≤ ∑ y ∈ S, y := by
      rw [hsum, ← Finset.add_sum_erase T (fun y ↦ y) hxT]
      exact Nat.le_add_right _ _
    have hs1 : mask.testBit (∑ y ∈ S, y) = true := (hm _).2 ⟨S, hSP, rfl⟩
    have hs2 : mask.testBit ((∑ y ∈ S, y) - x) = true := by
      refine (hm _).2 ⟨T.erase x, hTe, ?_⟩
      have h1 := Finset.add_sum_erase T (fun y ↦ y) hxT
      omega
    have hland_bit := congrArg (fun n ↦ n.testBit (∑ y ∈ S, y)) hland
    rw [Nat.testBit_land, Nat.testBit_shiftLeft, Nat.zero_testBit] at hland_bit
    simp [hs1, hsle, hs2] at hland_bit
  · have hSP : S ⊆ P := fun y hy ↦
      (Finset.mem_insert.1 (hS hy)).resolve_left (fun h ↦ hxS (h ▸ hy))
    have hTP : T ⊆ P := fun y hy ↦
      (Finset.mem_insert.1 (hT hy)).resolve_left (fun h ↦ hxT (h ▸ hy))
    exact Finset.hasDistinctSubsetSums_iff.1 hsd hSP hTP hsum

private lemma checkListSD_sound_aux :
    ∀ (xs : List ℕ) (P : Finset ℕ) (mask : ℕ),
      MaskEncodes P mask → P.HasDistinctSubsetSums →
      checkListSD mask xs = true →
      (P ∪ xs.toFinset).HasDistinctSubsetSums ∧ (P ∪ xs.toFinset).card = P.card + xs.length := by
  intro xs
  induction xs with
  | nil =>
    intro P mask _ hsd _
    simpa using hsd
  | cons x xs ih =>
    intro P mask hm hsd hchk
    have hland_eq : Nat.land mask (Nat.shiftLeft mask x) = 0 := by
      unfold checkListSD at hchk
      dsimp only at hchk
      cases h : Nat.beq (Nat.land mask (Nat.shiftLeft mask x)) 0
      · rw [h] at hchk; cases hchk
      · exact Nat.beq_eq.mp h
    have hchk' : checkListSD (Nat.lor mask (Nat.shiftLeft mask x)) xs = true := by
      unfold checkListSD at hchk
      dsimp only at hchk
      rw [Nat.beq_eq.mpr hland_eq] at hchk
      exact hchk
    have hland' : mask &&& (mask <<< x) = 0 := hland_eq
    obtain ⟨hsd1, hxnot⟩ := hasDistinctSubsetSums_insert_of_land_eq_zero hm hsd hland'
    have hm1 : MaskEncodes (insert x P) (Nat.lor mask (Nat.shiftLeft mask x)) :=
      maskEncodes_insert hxnot hm
    obtain ⟨hsd2, hcard2⟩ := ih (insert x P) _ hm1 hsd1 hchk'
    have hunion : P ∪ (x :: xs).toFinset = insert x P ∪ xs.toFinset := by
      ext y; simp [Finset.mem_insert]
    rw [hunion]
    refine ⟨hsd2, ?_⟩
    rw [hcard2, Finset.card_insert_of_notMem hxnot, List.length_cons]
    omega

/-- Soundness of `Nat.checkListSD`: if `checkListSD 1 xs = true`, then `xs.toFinset` has distinct
subset sums and cardinality `xs.length`. -/
theorem hasDistinctSubsetSums_of_checkListSD {xs : List ℕ} (h : checkListSD 1 xs = true) :
    xs.toFinset.HasDistinctSubsetSums ∧ xs.toFinset.card = xs.length := by
  simpa using checkListSD_sound_aux xs ∅ 1 maskEncodes_empty Finset.hasDistinctSubsetSums_empty h

private lemma topSqPrim_eq_topSqSum (m k : ℕ) : topSqPrim m k = Nat.topSqSum m k := by
  rcases k with _ | _ | _ | _ | _ | _ | _ | k
  · rfl
  · simp [topSqPrim, Nat.topSqSum_succ_right, Nat.topSqSum_zero_right, sq]
  · simp [topSqPrim, Nat.topSqSum_succ_right, Nat.topSqSum_zero_right, sq]
  · simp [topSqPrim, Nat.topSqSum_succ_right, Nat.topSqSum_zero_right, sq]
  · simp [topSqPrim, Nat.topSqSum_succ_right, Nat.topSqSum_zero_right, sq]
  · simp [topSqPrim, Nat.topSqSum_succ_right, Nat.topSqSum_zero_right, sq]
  · simp [topSqPrim, Nat.topSqSum_succ_right, Nat.topSqSum_zero_right, sq]
  · rfl

private lemma minNat_eq_min (a b : ℕ) : minNat a b = min a b := by
  unfold minNat
  cases h : Nat.ble a b
  · have : ¬ a ≤ b := by
      intro hle
      have ht : Nat.ble a b = true := Nat.ble_eq.mpr hle
      rw [ht] at h
      cases h
    rw [min_eq_right (by omega)]
  · have : a ≤ b := Nat.ble_eq.mp h
    rw [min_eq_left this]

private lemma maxSqBddPrim_eq (hi lowCut nl rem : ℕ) :
    maxSqBddPrim hi lowCut nl rem =
      if nl = 0 then Nat.topSqSum hi rem
      else Nat.topSqSum hi (rem - min nl rem) + Nat.topSqSum (min hi lowCut) (min nl rem) := by
  cases nl with
  | zero => simp [maxSqBddPrim, topSqPrim_eq_topSqSum]
  | succ k =>
    simp [maxSqBddPrim, minNat_eq_min, topSqPrim_eq_topSqSum]

private lemma sq_bound_split {P R : Finset ℕ} {needSq hi curSq : ℕ}
    (hcurSq : curSq = ∑ p ∈ P, p ^ 2)
    (hdisj : Disjoint P R)
    (hsub : R ⊆ Finset.Icc 1 hi)
    (hsd : (P ∪ R).HasDistinctSubsetSums)
    (hneed : 3 * needSq ≤ 4 ^ (P.card + R.card) - 1) :
    needSq ≤ curSq + Nat.topSqSum hi R.card := by
  have hem := Finset.erdos_moser_bound hsd
  rw [Finset.card_union_of_disjoint hdisj, Finset.sum_union hdisj, ← hcurSq] at hem
  have htop := Nat.sum_sq_le_topSqSum hsub
  omega

private lemma sq_bound_bdd {P R : Finset ℕ} {needSq hi lowCut nl curSq : ℕ}
    (hcurSq : curSq = ∑ p ∈ P, p ^ 2)
    (hdisj : Disjoint P R)
    (hsub : R ⊆ Finset.Icc 1 hi)
    (hnl : nl ≤ (R.filter (· ≤ lowCut)).card)
    (hsd : (P ∪ R).HasDistinctSubsetSums)
    (hneed : 3 * needSq ≤ 4 ^ (P.card + R.card) - 1) :
    needSq ≤ curSq +
      (if nl = 0 then Nat.topSqSum hi R.card
       else Nat.topSqSum hi (R.card - min nl R.card) +
         Nat.topSqSum (min hi lowCut) (min nl R.card)) := by
  split_ifs with h0
  · exact sq_bound_split hcurSq hdisj hsub hsd hneed
  · have hleR : nl ≤ R.card := hnl.trans (Finset.card_filter_le _ _)
    rw [min_eq_left hleR]
    obtain ⟨S₀, hS₀sub, hS₀card⟩ := Finset.exists_subset_card_eq hnl
    have hS₀R : S₀ ⊆ R := hS₀sub.trans (Finset.filter_subset _ _)
    have hS₀_icc : S₀ ⊆ Finset.Icc 1 (min hi lowCut) := fun x hx ↦ by
      have hxIcc := Finset.mem_Icc.1 (hsub (hS₀R hx))
      have hxlow := (Finset.mem_filter.1 (hS₀sub hx)).2
      exact Finset.mem_Icc.2 ⟨hxIcc.1, le_min hxIcc.2 hxlow⟩
    have hrest_icc : R \ S₀ ⊆ Finset.Icc 1 hi := Finset.sdiff_subset.trans hsub
    have hsum_split : ∑ a ∈ R, a ^ 2 = (∑ a ∈ R \ S₀, a ^ 2) + ∑ a ∈ S₀, a ^ 2 := by
      rw [← Finset.sum_sdiff hS₀R, add_comm]
    have hcard_rest : (R \ S₀).card = R.card - nl := by
      rw [Finset.card_sdiff_of_subset hS₀R, hS₀card]
    have h1 := Nat.sum_sq_le_topSqSum hrest_icc
    rw [hcard_rest] at h1
    have h2 := Nat.sum_sq_le_topSqSum hS₀_icc
    rw [hS₀card] at h2
    have hem := Finset.erdos_moser_bound hsd
    rw [Finset.card_union_of_disjoint hdisj, Finset.sum_union hdisj, ← hcurSq] at hem
    omega

private lemma checkLastPrim_sound {needSq hi mask curSq : ℕ}
    (hfalse : checkLastPrim needSq hi mask curSq = false) :
    ∀ {P R : Finset ℕ}, MaskEncodes P mask → curSq = ∑ p ∈ P, p ^ 2 →
      Disjoint P R → R ⊆ Finset.Icc 1 hi → R.card = 1 →
      (P ∪ R).HasDistinctSubsetSums → 3 * needSq ≤ 4 ^ (P.card + 1) - 1 → False := by
  induction hi with
  | zero =>
    intro P R _ _ _ hsub hcard _ _
    obtain ⟨a, ha⟩ := Finset.card_eq_one.1 hcard
    have hmem : a ∈ Finset.Icc 1 0 := hsub (ha ▸ Finset.mem_singleton_self a)
    simp at hmem
  | succ h ih =>
    intro P R hm hcurSq hdisj hsub hcard hsd hneed
    unfold checkLastPrim at hfalse
    cases hblt : Nat.blt (Nat.add curSq (Nat.mul (h + 1) (h + 1))) needSq
    · rw [hblt] at hfalse
      dsimp only at hfalse
      cases hbeq : Nat.beq (Nat.land mask (Nat.shiftLeft mask (h + 1))) 0
      · rw [hbeq] at hfalse
        dsimp only at hfalse
        by_cases hmem : h + 1 ∈ R
        · obtain ⟨a, ha⟩ := Finset.card_eq_one.1 hcard
          have ha_eq : h + 1 = a := by simpa [ha] using hmem
          subst ha_eq
          have hnotP : h + 1 ∉ P := Finset.disjoint_right.1 hdisj hmem
          have hsub_ins : insert (h + 1) P ⊆ P ∪ R := fun x hx ↦ by
            rcases Finset.mem_insert.1 hx with rfl | hxP
            · exact Finset.mem_union_right _ hmem
            · exact Finset.mem_union_left _ hxP
          have hland :=
            land_shiftLeft_eq_zero_of_hasDistinctSubsetSums hm hnotP (hsd.subset hsub_ins)
          have hland' : Nat.land mask (Nat.shiftLeft mask (h + 1)) = 0 := hland
          rw [hland'] at hbeq
          simp at hbeq
        · have hsub' : R ⊆ Finset.Icc 1 h := fun x hx ↦ by
            have h1 := Finset.mem_Icc.1 (hsub hx)
            have hne : x ≠ h + 1 := fun he ↦ hmem (he ▸ hx)
            exact Finset.mem_Icc.2 ⟨h1.1, by omega⟩
          exact ih hfalse hm hcurSq hdisj hsub' hcard hsd hneed
      · rw [hbeq] at hfalse
        cases hfalse
    · have hlt : curSq + (h + 1) ^ 2 < needSq := by
        simpa [Nat.blt_eq, Nat.add_eq, Nat.mul_eq, sq] using hblt
      have hsq := sq_bound_split hcurSq hdisj hsub hsd (by rw [hcard]; exact hneed)
      rw [hcard, Nat.topSqSum_succ_right, Nat.topSqSum_zero_right, zero_add, Nat.sub_zero] at hsq
      omega

private lemma dfsStepPrim_sound {needSq r : ℕ}
    (hrec : ∀ {hi mask curSq : ℕ}, dfsPrim needSq r hi mask curSq = false →
      ∀ {P R : Finset ℕ}, MaskEncodes P mask → curSq = ∑ p ∈ P, p ^ 2 →
        Disjoint P R → R ⊆ Finset.Icc 1 hi → R.card = r →
        (P ∪ R).HasDistinctSubsetSums → 3 * needSq ≤ 4 ^ (P.card + r) - 1 → False) :
    ∀ {hi mask curSq : ℕ},
      dfsStepPrim needSq (r + 1) (dfsPrim needSq r) hi mask curSq = false →
      ∀ {P R : Finset ℕ}, MaskEncodes P mask → curSq = ∑ p ∈ P, p ^ 2 →
        Disjoint P R → R ⊆ Finset.Icc 1 hi → R.card = r + 1 →
        (P ∪ R).HasDistinctSubsetSums → 3 * needSq ≤ 4 ^ (P.card + (r + 1)) - 1 → False := by
  intro hi
  induction hi with
  | zero =>
    intro mask curSq _ P R _ _ _ hsub hcard _ _
    have hne : R.Nonempty := Finset.card_pos.1 (by omega)
    obtain ⟨a, ha⟩ := hne
    have hmem := Finset.mem_Icc.1 (hsub ha)
    omega
  | succ h ih =>
    intro mask curSq hfalse P R hm hcurSq hdisj hsub hcard hsd hneed
    unfold dfsStepPrim at hfalse
    dsimp only at hfalse
    cases hblt : Nat.blt (Nat.add curSq (topSqPrim (h + 1) (r + 1))) needSq
    · rw [hblt] at hfalse
      dsimp only at hfalse
      by_cases hmem : h + 1 ∈ R
      · have hnotP : h + 1 ∉ P := Finset.disjoint_right.1 hdisj hmem
        have hsub_ins : insert (h + 1) P ⊆ P ∪ R := fun x hx ↦ by
          rcases Finset.mem_insert.1 hx with rfl | hxP
          · exact Finset.mem_union_right _ hmem
          · exact Finset.mem_union_left _ hxP
        have hland := land_shiftLeft_eq_zero_of_hasDistinctSubsetSums hm hnotP (hsd.subset hsub_ins)
        have hbeq : Nat.beq (Nat.land mask (Nat.shiftLeft mask (h + 1))) 0 = true :=
          Nat.beq_eq.mpr hland
        rw [hbeq] at hfalse
        dsimp only at hfalse
        cases hrec_b : dfsPrim needSq r h (Nat.lor mask (Nat.shiftLeft mask (h + 1)))
            (Nat.add curSq (Nat.mul (h + 1) (h + 1)))
        · have hm' : MaskEncodes (insert (h + 1) P)
              (Nat.lor mask (Nat.shiftLeft mask (h + 1))) :=
            maskEncodes_insert hnotP hm
          have hcurSq' : Nat.add curSq (Nat.mul (h + 1) (h + 1)) =
              ∑ p ∈ insert (h + 1) P, p ^ 2 := by
            rw [Nat.add_eq, Nat.mul_eq, Finset.sum_insert hnotP, hcurSq, sq, add_comm]
          have hdisj' : Disjoint (insert (h + 1) P) (R.erase (h + 1)) := by
            rw [Finset.disjoint_left]
            intro x hx hxR
            rw [Finset.mem_erase] at hxR
            rcases Finset.mem_insert.1 hx with rfl | hxP
            · exact hxR.1 rfl
            · exact Finset.disjoint_left.1 hdisj hxP hxR.2
          have hsub' : R.erase (h + 1) ⊆ Finset.Icc 1 h := fun x hx ↦ by
            obtain ⟨hne, hxR⟩ := Finset.mem_erase.1 hx
            have h1 := Finset.mem_Icc.1 (hsub hxR)
            exact Finset.mem_Icc.2 ⟨h1.1, by omega⟩
          have hcard' : (R.erase (h + 1)).card = r := by
            rw [Finset.card_erase_of_mem hmem, hcard]
            simp
          have hunion' : insert (h + 1) P ∪ R.erase (h + 1) = P ∪ R := by
            ext x
            simp only [Finset.mem_union, Finset.mem_insert, Finset.mem_erase]
            by_cases hx : x = h + 1
            · subst hx; simp [hmem]
            · simp [hx]
          have hsd' : (insert (h + 1) P ∪ R.erase (h + 1)).HasDistinctSubsetSums := hunion' ▸ hsd
          have hcard_ins : (insert (h + 1) P).card + r = P.card + (r + 1) := by
            rw [Finset.card_insert_of_notMem hnotP]
            omega
          exact hrec hrec_b hm' hcurSq' hdisj' hsub' hcard' hsd' (hcard_ins ▸ hneed)
        · rw [hrec_b] at hfalse
          cases hfalse
      · have hsub' : R ⊆ Finset.Icc 1 h := fun x hx ↦ by
          have h1 := Finset.mem_Icc.1 (hsub hx)
          have hne : x ≠ h + 1 := fun he ↦ hmem (he ▸ hx)
          exact Finset.mem_Icc.2 ⟨h1.1, by omega⟩
        cases hbeq : Nat.beq (Nat.land mask (Nat.shiftLeft mask (h + 1))) 0
        · rw [hbeq] at hfalse
          exact ih hfalse hm hcurSq hdisj hsub' hcard hsd hneed
        · rw [hbeq] at hfalse
          dsimp only at hfalse
          cases hrec_b : dfsPrim needSq r h (Nat.lor mask (Nat.shiftLeft mask (h + 1)))
              (Nat.add curSq (Nat.mul (h + 1) (h + 1)))
          · rw [hrec_b] at hfalse
            exact ih hfalse hm hcurSq hdisj hsub' hcard hsd hneed
          · rw [hrec_b] at hfalse
            cases hfalse
    · have hlt : curSq + topSqPrim (h + 1) (r + 1) < needSq := by
        simpa [Nat.blt_eq, Nat.add_eq] using hblt
      rw [topSqPrim_eq_topSqSum] at hlt
      have hsq := sq_bound_split hcurSq hdisj hsub hsd (by rw [hcard]; exact hneed)
      rw [hcard] at hsq
      omega

/-- Soundness of `Nat.dfsPrim`: if `dfsPrim needSq r hi mask curSq = false`, then no `r`-element
subset `R ⊆ Finset.Icc 1 hi` disjoint from `P` can make `P ∪ R` sum-distinct when
`3 * needSq ≤ 4 ^ (P.card + r) - 1`. -/
theorem dfsPrim_false_sound {needSq r : ℕ} :
    ∀ {hi mask curSq : ℕ}, dfsPrim needSq r hi mask curSq = false →
      ∀ {P R : Finset ℕ}, MaskEncodes P mask → curSq = ∑ p ∈ P, p ^ 2 →
        Disjoint P R → R ⊆ Finset.Icc 1 hi → R.card = r →
        (P ∪ R).HasDistinctSubsetSums → 3 * needSq ≤ 4 ^ (P.card + r) - 1 → False := by
  induction r with
  | zero =>
    intro hi mask curSq hfalse
    simp [dfsPrim] at hfalse
  | succ r ih =>
    cases r with
    | zero =>
      intro hi mask curSq hfalse P R hm hcurSq hdisj hsub hcard hsd hneed
      exact checkLastPrim_sound hfalse hm hcurSq hdisj hsub hcard hsd hneed
    | succ r' =>
      intro hi mask curSq hfalse P R hm hcurSq hdisj hsub hcard hsd hneed
      have hfalse' : (match Nat.blt (Nat.add curSq (topSqPrim hi (r' + 2))) needSq with
          | true => false
          | false => dfsStepPrim needSq (r' + 2) (dfsPrim needSq (r' + 1)) hi mask curSq) =
          false := hfalse
      cases hblt : Nat.blt (Nat.add curSq (topSqPrim hi (r' + 2))) needSq
      · rw [hblt] at hfalse'
        exact dfsStepPrim_sound ih hfalse' hm hcurSq hdisj hsub hcard hsd hneed
      · have hlt : curSq + topSqPrim hi (r' + 2) < needSq := by
          simpa [Nat.blt_eq, Nat.add_eq] using hblt
        rw [topSqPrim_eq_topSqSum] at hlt
        have hsq := sq_bound_split hcurSq hdisj hsub hsd (by rw [hcard]; exact hneed)
        rw [hcard, show r' + 1 + 1 = r' + 2 from rfl] at hsq
        omega

/-- Top-level specialization of `Nat.dfsPrim_false_sound` at `P = ∅`, `mask = 1`, `curSq = 0`. -/
theorem not_exists_hasDistinctSubsetSums_of_dfsPrim_false {needSq r hi : ℕ}
    (hfalse : dfsPrim needSq r hi 1 0 = false) (hneed : 3 * needSq ≤ 4 ^ r - 1) :
    ∀ A : Finset ℕ, A ⊆ Finset.Icc 1 hi → A.card = r → ¬ A.HasDistinctSubsetSums := by
  intro A hsub hcard hsd
  refine dfsPrim_false_sound hfalse maskEncodes_empty rfl (Finset.disjoint_empty_left A) hsub hcard
    (by simpa using hsd) (by simpa using hneed)

private lemma dfsStepBddPrim_sound {needSq lowCut r : ℕ}
    (hrec : ∀ {nl hi mask curSq : ℕ}, dfsBddPrim needSq lowCut r nl hi mask curSq = false →
      ∀ {P R : Finset ℕ}, MaskEncodes P mask → curSq = ∑ p ∈ P, p ^ 2 →
        Disjoint P R → R ⊆ Finset.Icc 1 hi → R.card = r →
        nl ≤ (R.filter (· ≤ lowCut)).card →
        (P ∪ R).HasDistinctSubsetSums → 3 * needSq ≤ 4 ^ (P.card + r) - 1 → False) :
    ∀ {nl hi mask curSq : ℕ},
      dfsStepBddPrim needSq lowCut nl (r + 1) (dfsBddPrim needSq lowCut r) hi mask curSq = false →
      ∀ {P R : Finset ℕ}, MaskEncodes P mask → curSq = ∑ p ∈ P, p ^ 2 →
        Disjoint P R → R ⊆ Finset.Icc 1 hi → R.card = r + 1 →
        nl ≤ (R.filter (· ≤ lowCut)).card →
        (P ∪ R).HasDistinctSubsetSums → 3 * needSq ≤ 4 ^ (P.card + (r + 1)) - 1 → False := by
  intro nl hi
  induction hi with
  | zero =>
    intro mask curSq _ P R _ _ _ hsub hcard _ _ _
    have hne : R.Nonempty := Finset.card_pos.1 (by omega)
    obtain ⟨a, ha⟩ := hne
    have hmem := Finset.mem_Icc.1 (hsub ha)
    omega
  | succ h ih =>
    intro mask curSq hfalse P R hm hcurSq hdisj hsub hcard hnl hsd hneed
    unfold dfsStepBddPrim at hfalse
    dsimp only at hfalse
    cases hblt : Nat.blt (Nat.add curSq (maxSqBddPrim (h + 1) lowCut nl (r + 1))) needSq
    · rw [hblt] at hfalse
      dsimp only at hfalse
      by_cases hmem : h + 1 ∈ R
      · have hnotP : h + 1 ∉ P := Finset.disjoint_right.1 hdisj hmem
        have hsub_ins : insert (h + 1) P ⊆ P ∪ R := fun x hx ↦ by
          rcases Finset.mem_insert.1 hx with rfl | hxP
          · exact Finset.mem_union_right _ hmem
          · exact Finset.mem_union_left _ hxP
        have hland := land_shiftLeft_eq_zero_of_hasDistinctSubsetSums hm hnotP (hsd.subset hsub_ins)
        have hbeq : Nat.beq (Nat.land mask (Nat.shiftLeft mask (h + 1))) 0 = true :=
          Nat.beq_eq.mpr hland
        rw [hbeq] at hfalse
        dsimp only at hfalse
        have hm' : MaskEncodes (insert (h + 1) P)
            (Nat.lor mask (Nat.shiftLeft mask (h + 1))) :=
          maskEncodes_insert hnotP hm
        have hcurSq' : Nat.add curSq (Nat.mul (h + 1) (h + 1)) =
            ∑ p ∈ insert (h + 1) P, p ^ 2 := by
          rw [Nat.add_eq, Nat.mul_eq, Finset.sum_insert hnotP, hcurSq, sq, add_comm]
        have hdisj' : Disjoint (insert (h + 1) P) (R.erase (h + 1)) := by
          rw [Finset.disjoint_left]
          intro x hx hxR
          rw [Finset.mem_erase] at hxR
          rcases Finset.mem_insert.1 hx with rfl | hxP
          · exact hxR.1 rfl
          · exact Finset.disjoint_left.1 hdisj hxP hxR.2
        have hsub' : R.erase (h + 1) ⊆ Finset.Icc 1 h := fun x hx ↦ by
          obtain ⟨hne, hxR⟩ := Finset.mem_erase.1 hx
          have h1 := Finset.mem_Icc.1 (hsub hxR)
          exact Finset.mem_Icc.2 ⟨h1.1, by omega⟩
        have hcard' : (R.erase (h + 1)).card = r := by
          rw [Finset.card_erase_of_mem hmem, hcard]
          simp
        have hunion' : insert (h + 1) P ∪ R.erase (h + 1) = P ∪ R := by
          ext x
          simp only [Finset.mem_union, Finset.mem_insert, Finset.mem_erase]
          by_cases hx : x = h + 1
          · subst hx; simp [hmem]
          · simp [hx]
        have hsd' : (insert (h + 1) P ∪ R.erase (h + 1)).HasDistinctSubsetSums := hunion' ▸ hsd
        have hcard_ins : (insert (h + 1) P).card + r = P.card + (r + 1) := by
          rw [Finset.card_insert_of_notMem hnotP]
          omega
        cases nl with
        | zero =>
          dsimp only at hfalse
          cases hrec_b : dfsBddPrim needSq lowCut r 0 h
              (Nat.lor mask (Nat.shiftLeft mask (h + 1)))
              (Nat.add curSq (Nat.mul (h + 1) (h + 1)))
          · exact hrec hrec_b hm' hcurSq' hdisj' hsub' hcard' (Nat.zero_le _) hsd'
              (hcard_ins ▸ hneed)
          · rw [hrec_b] at hfalse
            cases hfalse
        | succ k =>
          dsimp only at hfalse
          cases hble : Nat.ble (h + 1) lowCut
          · rw [hble] at hfalse
            dsimp only at hfalse
            have hnot_le : ¬ h + 1 ≤ lowCut := by
              intro hle
              have ht : Nat.ble (h + 1) lowCut = true := Nat.ble_eq.mpr hle
              rw [ht] at hble
              cases hble
            have hfilt_eq : (R.erase (h + 1)).filter (· ≤ lowCut) = R.filter (· ≤ lowCut) := by
              ext x
              simp only [Finset.mem_filter, Finset.mem_erase]
              constructor
              · rintro ⟨⟨_, hx⟩, hxl⟩; exact ⟨hx, hxl⟩
              · rintro ⟨hx, hxl⟩
                exact ⟨⟨fun he ↦ hnot_le (he ▸ hxl), hx⟩, hxl⟩
            have hnl' : k + 1 ≤ ((R.erase (h + 1)).filter (· ≤ lowCut)).card := by
              rw [hfilt_eq]; exact hnl
            cases hrec_b : dfsBddPrim needSq lowCut r (k + 1) h
                (Nat.lor mask (Nat.shiftLeft mask (h + 1)))
                (Nat.add curSq (Nat.mul (h + 1) (h + 1)))
            · exact hrec hrec_b hm' hcurSq' hdisj' hsub' hcard' hnl' hsd' (hcard_ins ▸ hneed)
            · rw [hrec_b] at hfalse
              cases hfalse
          · rw [hble] at hfalse
            dsimp only at hfalse
            have hle_cut : h + 1 ≤ lowCut := Nat.ble_eq.mp hble
            have hfilt_ins : (R.filter (· ≤ lowCut)) =
                insert (h + 1) ((R.erase (h + 1)).filter (· ≤ lowCut)) := by
              ext x
              simp only [Finset.mem_insert, Finset.mem_filter, Finset.mem_erase]
              by_cases hx : x = h + 1
              · subst hx; simp [hmem, hle_cut]
              · simp [hx]
            have hnot_filt : h + 1 ∉ (R.erase (h + 1)).filter (· ≤ lowCut) := by
              simp [Finset.mem_filter, Finset.mem_erase]
            have hnl' : k ≤ ((R.erase (h + 1)).filter (· ≤ lowCut)).card := by
              rw [hfilt_ins, Finset.card_insert_of_notMem hnot_filt] at hnl
              omega
            cases hrec_b : dfsBddPrim needSq lowCut r k h
                (Nat.lor mask (Nat.shiftLeft mask (h + 1)))
                (Nat.add curSq (Nat.mul (h + 1) (h + 1)))
            · exact hrec hrec_b hm' hcurSq' hdisj' hsub' hcard' hnl' hsd' (hcard_ins ▸ hneed)
            · rw [hrec_b] at hfalse
              cases hfalse
      · have hsub' : R ⊆ Finset.Icc 1 h := fun x hx ↦ by
          have h1 := Finset.mem_Icc.1 (hsub hx)
          have hne : x ≠ h + 1 := fun he ↦ hmem (he ▸ hx)
          exact Finset.mem_Icc.2 ⟨h1.1, by omega⟩
        cases hbeq : Nat.beq (Nat.land mask (Nat.shiftLeft mask (h + 1))) 0
        · rw [hbeq] at hfalse
          exact ih hfalse hm hcurSq hdisj hsub' hcard hnl hsd hneed
        · rw [hbeq] at hfalse
          dsimp only at hfalse
          cases hmatch : (match nl with
            | 0 => dfsBddPrim needSq lowCut r 0 h (Nat.lor mask (Nat.shiftLeft mask (h + 1)))
                (Nat.add curSq (Nat.mul (h + 1) (h + 1)))
            | k + 1 =>
              match Nat.ble (h + 1) lowCut with
              | true => dfsBddPrim needSq lowCut r k h
                  (Nat.lor mask (Nat.shiftLeft mask (h + 1)))
                  (Nat.add curSq (Nat.mul (h + 1) (h + 1)))
              | false => dfsBddPrim needSq lowCut r (k + 1) h
                  (Nat.lor mask (Nat.shiftLeft mask (h + 1)))
                  (Nat.add curSq (Nat.mul (h + 1) (h + 1))))
          · rw [hmatch] at hfalse
            exact ih hfalse hm hcurSq hdisj hsub' hcard hnl hsd hneed
          · rw [hmatch] at hfalse
            cases hfalse
    · have hlt : curSq + maxSqBddPrim (h + 1) lowCut nl (r + 1) < needSq := by
        simpa [Nat.blt_eq, Nat.add_eq] using hblt
      rw [maxSqBddPrim_eq] at hlt
      have hsq := sq_bound_bdd hcurSq hdisj hsub hnl hsd (by rw [hcard]; exact hneed)
      rw [hcard] at hsq
      omega

/-- Soundness of `Nat.dfsBddPrim`: if `dfsBddPrim needSq lowCut r nl hi mask curSq = false`,
then no `r`-element subset `R ⊆ Finset.Icc 1 hi` disjoint from `P` with at least `nl` elements
`≤ lowCut` can make `P ∪ R` sum-distinct when `3 * needSq ≤ 4 ^ (P.card + r) - 1`. -/
theorem dfsBddPrim_false_sound {needSq lowCut r : ℕ} :
    ∀ {nl hi mask curSq : ℕ}, dfsBddPrim needSq lowCut r nl hi mask curSq = false →
      ∀ {P R : Finset ℕ}, MaskEncodes P mask → curSq = ∑ p ∈ P, p ^ 2 →
        Disjoint P R → R ⊆ Finset.Icc 1 hi → R.card = r →
        nl ≤ (R.filter (· ≤ lowCut)).card →
        (P ∪ R).HasDistinctSubsetSums → 3 * needSq ≤ 4 ^ (P.card + r) - 1 → False := by
  induction r with
  | zero =>
    intro nl hi mask curSq hfalse
    simp [dfsBddPrim] at hfalse
  | succ r ih =>
    cases r with
    | zero =>
      intro nl hi mask curSq hfalse P R hm hcurSq hdisj hsub hcard hnl hsd hneed
      rcases nl with _ | _ | _
      · exact checkLastPrim_sound hfalse hm hcurSq hdisj hsub hcard hsd hneed
      · have hfilt_eq : R.filter (· ≤ lowCut) = R := by
          apply Finset.eq_of_subset_of_card_le (Finset.filter_subset _ _)
          omega
        have hsub' : R ⊆ Finset.Icc 1 (minNat hi lowCut) := fun x hx ↦ by
          have h1 := Finset.mem_Icc.1 (hsub hx)
          have hx_filt : x ∈ R.filter (· ≤ lowCut) := hfilt_eq.symm ▸ hx
          have h2 : x ≤ lowCut := (Finset.mem_filter.1 hx_filt).2
          rw [minNat_eq_min]
          exact Finset.mem_Icc.2 ⟨h1.1, le_min h1.2 h2⟩
        exact checkLastPrim_sound hfalse hm hcurSq hdisj hsub' hcard hsd hneed
      · have hle : (R.filter (· ≤ lowCut)).card ≤ 1 := by
          calc (R.filter (· ≤ lowCut)).card ≤ R.card := Finset.card_filter_le _ _
            _ = 1 := hcard
        omega
    | succ r' =>
      intro nl hi mask curSq hfalse P R hm hcurSq hdisj hsub hcard hnl hsd hneed
      have hfalse' : (match Nat.blt (Nat.add curSq (maxSqBddPrim hi lowCut nl (r' + 2))) needSq with
          | true => false
          | false =>
            match Nat.blt hi (r' + 2) || Nat.blt (minNat hi lowCut) nl with
            | true => false
            | false =>
              let top := match Nat.ble (r' + 2) nl with | true => minNat hi lowCut | false => hi
              dfsStepBddPrim needSq lowCut nl (r' + 2) (dfsBddPrim needSq lowCut (r' + 1))
                top mask curSq) = false := hfalse
      cases hblt : Nat.blt (Nat.add curSq (maxSqBddPrim hi lowCut nl (r' + 2))) needSq
      · rw [hblt] at hfalse'
        dsimp only at hfalse'
        cases hchk : (Nat.blt hi (r' + 2) || Nat.blt (minNat hi lowCut) nl)
        · rw [hchk] at hfalse'
          dsimp only at hfalse'
          cases hble : Nat.ble (r' + 2) nl
          · rw [hble] at hfalse'
            exact dfsStepBddPrim_sound ih hfalse' hm hcurSq hdisj hsub hcard hnl hsd hneed
          · rw [hble] at hfalse'
            have hle_nl : r' + 2 ≤ nl := Nat.ble_eq.mp hble
            have hfilt_eq : R.filter (· ≤ lowCut) = R := by
              apply Finset.eq_of_subset_of_card_le (Finset.filter_subset _ _)
              omega
            have hsub' : R ⊆ Finset.Icc 1 (minNat hi lowCut) := fun x hx ↦ by
              have h1 := Finset.mem_Icc.1 (hsub hx)
              have hx_filt : x ∈ R.filter (· ≤ lowCut) := hfilt_eq.symm ▸ hx
              have h2 : x ≤ lowCut := (Finset.mem_filter.1 hx_filt).2
              rw [minNat_eq_min]
              exact Finset.mem_Icc.2 ⟨h1.1, le_min h1.2 h2⟩
            exact dfsStepBddPrim_sound ih hfalse' hm hcurSq hdisj hsub' hcard hnl hsd hneed
        · simp only [Bool.or_eq_true, Nat.blt_eq, minNat_eq_min] at hchk
          rcases hchk with hlt_hi | hlt_min
          · have hle : R.card ≤ (Finset.Icc 1 hi).card := Finset.card_le_card hsub
            rw [Nat.card_Icc] at hle
            omega
          · have hsub_filt : R.filter (· ≤ lowCut) ⊆ Finset.Icc 1 (min hi lowCut) := fun x hx ↦ by
              obtain ⟨hxR, hxlow⟩ := Finset.mem_filter.1 hx
              have h1 := Finset.mem_Icc.1 (hsub hxR)
              exact Finset.mem_Icc.2 ⟨h1.1, le_min h1.2 hxlow⟩
            have hle : (R.filter (· ≤ lowCut)).card ≤ (Finset.Icc 1 (min hi lowCut)).card :=
              Finset.card_le_card hsub_filt
            rw [Nat.card_Icc] at hle
            omega
      · have hlt : curSq + maxSqBddPrim hi lowCut nl (r' + 2) < needSq := by
          simpa [Nat.blt_eq, Nat.add_eq] using hblt
        rw [maxSqBddPrim_eq] at hlt
        have hsq := sq_bound_bdd hcurSq hdisj hsub hnl hsd (by rw [hcard]; exact hneed)
        rw [hcard, show r' + 1 + 1 = r' + 2 from rfl] at hsq
        omega

/-- Universal characterization of `Nat.allRange`. -/
theorem allRange_eq_true {f : ℕ → Bool} {a n : ℕ} :
    allRange f a n = true ↔ ∀ x, a ≤ x → x < a + n → f x = true := by
  induction n generalizing a with
  | zero => simp [allRange]; omega
  | succ n ih =>
    unfold allRange
    cases hf : f a
    · simp only [Bool.false_eq_true, false_iff, not_forall]
      exact ⟨a, le_rfl, by omega, by simp [hf]⟩
    · dsimp only
      rw [ih]
      constructor
      · intro h x hax hlt
        by_cases hxa : x = a
        · exact hxa ▸ hf
        · exact h x (by omega) (by omega)
      · intro h x hax hlt
        exact h x (by omega) (by omega)

/-- Concatenating two contiguous `Nat.allRange` certificates `[a, a + m)` and
`[a + m, a + m + n)` yields `[a, a + (m + n))`. -/
theorem allRange_append {f : ℕ → Bool} {a m n : ℕ}
    (hm : allRange f a m = true) (hn : allRange f (a + m) n = true) :
    allRange f a (m + n) = true := by
  rw [allRange_eq_true] at hm hn ⊢
  intro x hax hlt
  by_cases hxm : x < a + m
  · exact hm x hax hxm
  · exact hn x (by omega) (by omega)

/-- Lifts `allRange (checkBranch1 needSq r mask curSq) a n = true` to non-existence of any
sum-distinct extension `(x, R)` with `x ∈ [a, a + n)` and `R ⊆ Icc 1 (x - 1)` of size `r`. -/
theorem not_exists_of_allRange_checkBranch1 {needSq r a n : ℕ}
    {P : Finset ℕ} {mask curSq : ℕ}
    (hm : MaskEncodes P mask) (hcurSq : curSq = ∑ p ∈ P, p ^ 2)
    (hall : allRange (checkBranch1 needSq r mask curSq) a n = true)
    (hneed : 3 * needSq ≤ 4 ^ (P.card + (r + 1)) - 1) :
    ∀ ⦃x : ℕ⦄, a ≤ x → x < a + n →
      ∀ ⦃R : Finset ℕ⦄, Disjoint (insert x P) R → x ∉ P →
        R ⊆ Finset.Icc 1 (x - 1) → R.card = r →
        ¬ (insert x P ∪ R).HasDistinctSubsetSums := by
  intro x hax hlt R hdisj hxP hsub hcard hsd
  have hchk := (allRange_eq_true.1 hall) x hax hlt
  unfold checkBranch1 at hchk
  have hsub_ins : insert x P ⊆ insert x P ∪ R := Finset.subset_union_left
  have hland := land_shiftLeft_eq_zero_of_hasDistinctSubsetSums hm hxP (hsd.subset hsub_ins)
  have hbeq : Nat.beq (Nat.land mask (Nat.shiftLeft mask x)) 0 = true :=
    Nat.beq_eq.mpr hland
  have hchk' : (!dfsPrim needSq r (x - 1) (Nat.lor mask (Nat.shiftLeft mask x))
      (Nat.add curSq (Nat.mul x x))) = true := by
    have hchk0 := hchk
    dsimp only at hchk0
    rw [hbeq] at hchk0
    exact hchk0
  have hfalse : dfsPrim needSq r (x - 1) (Nat.lor mask (Nat.shiftLeft mask x))
      (Nat.add curSq (Nat.mul x x)) = false := by
    simpa [Bool.not_eq_true'] using hchk'
  have hm' : MaskEncodes (insert x P) (Nat.lor mask (Nat.shiftLeft mask x)) :=
    maskEncodes_insert hxP hm
  have hcurSq' : Nat.add curSq (Nat.mul x x) = ∑ p ∈ insert x P, p ^ 2 := by
    rw [Nat.add_eq, Nat.mul_eq, Finset.sum_insert hxP, hcurSq, sq, add_comm]
  have hcard_ins : (insert x P).card + r = P.card + (r + 1) := by
    rw [Finset.card_insert_of_notMem hxP]
    omega
  exact dfsPrim_false_sound hfalse hm' hcurSq' hdisj hsub hcard hsd (hcard_ins ▸ hneed)

/-! ### 3. Certified Exact Values `ES(5) = 13`, `ES(6) = 24`, `ES(7) = 44` -/

private lemma check_es5_lower : dfsPrim 341 5 12 1 0 = false := by decide
private lemma check_es5_upper : checkListSD 1 [6, 9, 11, 12, 13] = true := by decide

/-- Exact value `ES(5) = 13`. -/
@[simp]
theorem esSeq_five : esSeq 5 = 13 := by
  refine le_antisymm ?_ ?_
  · obtain ⟨hsd, _⟩ := hasDistinctSubsetSums_of_checkListSD check_es5_upper
    refine esSeq_le_of_exists ⟨[6, 9, 11, 12, 13].toFinset, ?_, by simp, hsd⟩
    intro x hx
    simp only [List.mem_toFinset, List.mem_cons, List.not_mem_nil, or_false] at hx
    rcases hx with rfl | rfl | rfl | rfl | rfl <;> decide
  · refine lt_esSeq_of_not_exists ?_
    exact not_exists_hasDistinctSubsetSums_of_dfsPrim_false check_es5_lower (by decide)

private lemma check_es6_lower : dfsPrim 1365 6 23 1 0 = false := by decide
private lemma check_es6_upper : checkListSD 1 [11, 17, 20, 22, 23, 24] = true := by decide

/-- Exact value `ES(6) = 24`. -/
@[simp]
theorem esSeq_six : esSeq 6 = 24 := by
  refine le_antisymm ?_ ?_
  · obtain ⟨hsd, _⟩ := hasDistinctSubsetSums_of_checkListSD check_es6_upper
    refine esSeq_le_of_exists ⟨[11, 17, 20, 22, 23, 24].toFinset, ?_, by simp, hsd⟩
    intro x hx
    simp only [List.mem_toFinset, List.mem_cons, List.not_mem_nil, or_false] at hx
    rcases hx with rfl | rfl | rfl | rfl | rfl | rfl <;> decide
  · refine lt_esSeq_of_not_exists ?_
    exact not_exists_hasDistinctSubsetSums_of_dfsPrim_false check_es6_lower (by decide)

private lemma check_es7_upper : checkListSD 1 [20, 31, 37, 40, 42, 43, 44] = true := by decide

private lemma es7_le30 : dfsPrim 5461 7 30 1 0 = false := by decide
private lemma es7_31_37 : allRange (checkBranch1 5461 6 1 0) 31 7 = true := by decide
private lemma es7_38 : allRange (checkBranch1 5461 6 1 0) 38 1 = true := by decide

private def mask1 (x1 : ℕ) : ℕ := Nat.lor 1 (Nat.shiftLeft 1 x1)

private lemma es7_39_a : allRange (checkBranch1 5461 5 (mask1 39) (39 * 39)) 1 37 = true := by
  decide
private lemma es7_39_b : allRange (checkBranch1 5461 5 (mask1 39) (39 * 39)) 38 1 = true := by
  decide

private lemma es7_40_a : allRange (checkBranch1 5461 5 (mask1 40) (40 * 40)) 1 37 = true := by
  decide
private lemma es7_40_b : allRange (checkBranch1 5461 5 (mask1 40) (40 * 40)) 38 1 = true := by
  decide
private lemma es7_40_c : allRange (checkBranch1 5461 5 (mask1 40) (40 * 40)) 39 1 = true := by
  decide

private lemma es7_41_a : allRange (checkBranch1 5461 5 (mask1 41) (41 * 41)) 1 36 = true := by
  decide
private lemma es7_41_b : allRange (checkBranch1 5461 5 (mask1 41) (41 * 41)) 37 2 = true := by
  decide
private lemma es7_41_c : allRange (checkBranch1 5461 5 (mask1 41) (41 * 41)) 39 1 = true := by
  decide
private lemma es7_41_40_a :
    allRange (checkBranch1 5461 4 (Nat.lor (mask1 41) (Nat.shiftLeft (mask1 41) 40))
      (41 * 41 + 40 * 40)) 1 38 = true := by decide
private lemma es7_41_40_b :
    allRange (checkBranch1 5461 4 (Nat.lor (mask1 41) (Nat.shiftLeft (mask1 41) 40))
      (41 * 41 + 40 * 40)) 39 1 = true := by decide

private lemma es7_42_a : allRange (checkBranch1 5461 5 (mask1 42) (42 * 42)) 1 36 = true := by
  decide
private lemma es7_42_b : allRange (checkBranch1 5461 5 (mask1 42) (42 * 42)) 37 1 = true := by
  decide
private lemma es7_42_c : allRange (checkBranch1 5461 5 (mask1 42) (42 * 42)) 38 1 = true := by
  decide
private lemma es7_42_d : allRange (checkBranch1 5461 5 (mask1 42) (42 * 42)) 39 1 = true := by
  decide
private lemma es7_42_40_a :
    allRange (checkBranch1 5461 4 (Nat.lor (mask1 42) (Nat.shiftLeft (mask1 42) 40))
      (42 * 42 + 40 * 40)) 1 37 = true := by decide
private lemma es7_42_40_b :
    allRange (checkBranch1 5461 4 (Nat.lor (mask1 42) (Nat.shiftLeft (mask1 42) 40))
      (42 * 42 + 40 * 40)) 38 2 = true := by decide
private lemma es7_42_41_a :
    allRange (checkBranch1 5461 4 (Nat.lor (mask1 42) (Nat.shiftLeft (mask1 42) 41))
      (42 * 42 + 41 * 41)) 1 38 = true := by decide
private lemma es7_42_41_b :
    allRange (checkBranch1 5461 4 (Nat.lor (mask1 42) (Nat.shiftLeft (mask1 42) 41))
      (42 * 42 + 41 * 41)) 39 2 = true := by decide

private lemma es7_43_a : allRange (checkBranch1 5461 5 (mask1 43) (43 * 43)) 1 36 = true := by
  decide
private lemma es7_43_b : allRange (checkBranch1 5461 5 (mask1 43) (43 * 43)) 37 1 = true := by
  decide
private lemma es7_43_c : allRange (checkBranch1 5461 5 (mask1 43) (43 * 43)) 38 1 = true := by
  decide
private lemma es7_43_d : allRange (checkBranch1 5461 5 (mask1 43) (43 * 43)) 39 1 = true := by
  decide
private lemma es7_43_40_a :
    allRange (checkBranch1 5461 4 (Nat.lor (mask1 43) (Nat.shiftLeft (mask1 43) 40))
      (43 * 43 + 40 * 40)) 1 37 = true := by decide
private lemma es7_43_40_b :
    allRange (checkBranch1 5461 4 (Nat.lor (mask1 43) (Nat.shiftLeft (mask1 43) 40))
      (43 * 43 + 40 * 40)) 38 2 = true := by decide
private lemma es7_43_41_a :
    allRange (checkBranch1 5461 4 (Nat.lor (mask1 43) (Nat.shiftLeft (mask1 43) 41))
      (43 * 43 + 41 * 41)) 1 38 = true := by decide
private lemma es7_43_41_b :
    allRange (checkBranch1 5461 4 (Nat.lor (mask1 43) (Nat.shiftLeft (mask1 43) 41))
      (43 * 43 + 41 * 41)) 39 2 = true := by decide
private lemma es7_43_42_a :
    allRange (checkBranch1 5461 4 (Nat.lor (mask1 43) (Nat.shiftLeft (mask1 43) 42))
      (43 * 43 + 42 * 42)) 1 38 = true := by decide
private lemma es7_43_42_b :
    allRange (checkBranch1 5461 4 (Nat.lor (mask1 43) (Nat.shiftLeft (mask1 43) 42))
      (43 * 43 + 42 * 42)) 39 3 = true := by decide

private lemma not_exists_es7_x1_step {x1 : ℕ} {A : Finset ℕ} (hneA : A.Nonempty)
    (hx1max : x1 = A.max' hneA)
    (hcard : A.card = 7) (hsub : A ⊆ Finset.Icc 1 43) (hsd : A.HasDistinctSubsetSums) :
    ∀ ⦃lo len : ℕ⦄, allRange (checkBranch1 5461 5 (mask1 x1) (x1 * x1)) lo len = true →
      ∀ x2 ∈ A.erase x1, lo ≤ x2 → x2 < lo + len →
        (∀ y ∈ A.erase x1, y ≤ x2) → False := by
  intro lo len hall x2 hx2 hlo hlt hmax2
  have hx1A : x1 ∈ A := hx1max ▸ Finset.max'_mem A hneA
  have hm1 : MaskEncodes ({x1} : Finset ℕ) (mask1 x1) := by
    simpa [mask1] using maskEncodes_insert (Finset.notMem_empty x1) maskEncodes_empty
  have hcurSq1 : x1 * x1 = ∑ p ∈ ({x1} : Finset ℕ), p ^ 2 := by simp [sq]
  have hx2ne : x2 ≠ x1 := (Finset.mem_erase.1 hx2).1
  have hx2A : x2 ∈ A := (Finset.mem_erase.1 hx2).2
  have hRsub : (A.erase x1).erase x2 ⊆ Finset.Icc 1 (x2 - 1) := fun y hy ↦ by
    obtain ⟨hy2, hy1, hyA⟩ := by simpa [Finset.mem_erase] using hy
    have h1 := Finset.mem_Icc.1 (hsub hyA)
    have hy_le : y ≤ x2 := hmax2 y (Finset.mem_erase.2 ⟨hy1, hyA⟩)
    exact Finset.mem_Icc.2 ⟨h1.1, by omega⟩
  have hRcard : ((A.erase x1).erase x2).card = 5 := by
    rw [Finset.card_erase_of_mem hx2, Finset.card_erase_of_mem hx1A, hcard]
  have hdisj : Disjoint (insert x2 ({x1} : Finset ℕ)) ((A.erase x1).erase x2) := by
    rw [Finset.disjoint_left]
    intro z hz hR
    simp only [Finset.mem_insert, Finset.mem_singleton] at hz
    simp only [Finset.mem_erase] at hR
    rcases hz with rfl | rfl <;> tauto
  have hunion : insert x2 ({x1} : Finset ℕ) ∪ (A.erase x1).erase x2 = A := by
    ext z
    simp only [Finset.mem_union, Finset.mem_insert, Finset.mem_singleton, Finset.mem_erase]
    by_cases hz1 : z = x1
    · subst hz1; simp [hx1A]
    · by_cases hz2 : z = x2
      · subst hz2; simp [hx2A]
      · simp [hz1, hz2]
  have hneed1 : 3 * 5461 ≤ 4 ^ (({x1} : Finset ℕ).card + (5 + 1)) - 1 := by
    rw [Finset.card_singleton]; decide
  have hsd' : (insert x2 ({x1} : Finset ℕ) ∪ (A.erase x1).erase x2).HasDistinctSubsetSums := by
    rw [hunion]; exact hsd
  exact not_exists_of_allRange_checkBranch1 hm1 hcurSq1 hall hneed1 hlo hlt hdisj
    (by simp [hx2ne]) hRsub hRcard hsd'

private lemma not_exists_es7_x12_step {x1 x2 len : ℕ} {A : Finset ℕ} (hneA : A.Nonempty)
    (hx1max : x1 = A.max' hneA)
    (hx2_mem : x2 ∈ A.erase x1) (hx2_max : ∀ y ∈ A.erase x1, y ≤ x2)
    (hcard : A.card = 7) (hsub : A ⊆ Finset.Icc 1 43) (hsd : A.HasDistinctSubsetSums)
    (hlen : x2 - 1 ≤ len)
    (hall : allRange (checkBranch1 5461 4 (Nat.lor (mask1 x1) (Nat.shiftLeft (mask1 x1) x2))
      (x1 * x1 + x2 * x2)) 1 len = true) : False := by
  have hx1A : x1 ∈ A := hx1max ▸ Finset.max'_mem A hneA
  have hx2ne : x2 ≠ x1 := (Finset.mem_erase.1 hx2_mem).1
  have hx2A : x2 ∈ A := (Finset.mem_erase.1 hx2_mem).2
  have hne_rem : ((A.erase x1).erase x2).Nonempty := by
    rw [← Finset.card_pos, Finset.card_erase_of_mem hx2_mem, Finset.card_erase_of_mem hx1A, hcard]
    decide
  let x3 := ((A.erase x1).erase x2).max' hne_rem
  have hx3_mem : x3 ∈ (A.erase x1).erase x2 := Finset.max'_mem _ _
  have hm1 : MaskEncodes ({x1} : Finset ℕ) (mask1 x1) := by
    simpa [mask1] using maskEncodes_insert (Finset.notMem_empty x1) maskEncodes_empty
  have hx2not : x2 ∉ ({x1} : Finset ℕ) := by simp [hx2ne]
  have hm2 : MaskEncodes (insert x2 ({x1} : Finset ℕ))
      (Nat.lor (mask1 x1) (Nat.shiftLeft (mask1 x1) x2)) :=
    maskEncodes_insert hx2not hm1
  have hcurSq2 : x1 * x1 + x2 * x2 = ∑ p ∈ insert x2 ({x1} : Finset ℕ), p ^ 2 := by
    rw [Finset.sum_insert hx2not, Finset.sum_singleton, sq, sq, add_comm]
  have hx3ne2 : x3 ≠ x2 := (Finset.mem_erase.1 hx3_mem).1
  have hx3ne1 : x3 ≠ x1 := (Finset.mem_erase.1 (Finset.mem_erase.1 hx3_mem).2).1
  have hx3A : x3 ∈ A := (Finset.mem_erase.1 (Finset.mem_erase.1 hx3_mem).2).2
  have hx3_icc : 1 ≤ x3 ∧ x3 ≤ 43 := Finset.mem_Icc.1 (hsub hx3A)
  have hx3_le2 : x3 ≤ x2 := hx2_max x3 (Finset.mem_erase.1 hx3_mem).2
  have hx3_lt2 : x3 < 1 + len := by omega
  have hRsub : (((A.erase x1).erase x2).erase x3) ⊆ Finset.Icc 1 (x3 - 1) := fun y hy ↦ by
    obtain ⟨_, hy2, hy1, hyA⟩ := by simpa [Finset.mem_erase] using hy
    have h1 := Finset.mem_Icc.1 (hsub hyA)
    have hle : y ≤ x3 :=
      Finset.le_max' _ y (Finset.mem_erase.2 ⟨hy2, Finset.mem_erase.2 ⟨hy1, hyA⟩⟩)
    exact Finset.mem_Icc.2 ⟨h1.1, by omega⟩
  have hRcard : (((A.erase x1).erase x2).erase x3).card = 4 := by
    rw [Finset.card_erase_of_mem hx3_mem, Finset.card_erase_of_mem hx2_mem,
      Finset.card_erase_of_mem hx1A, hcard]
  have hdisj : Disjoint (insert x3 (insert x2 ({x1} : Finset ℕ)))
      (((A.erase x1).erase x2).erase x3) := by
    rw [Finset.disjoint_left]
    intro z hz hR
    simp only [Finset.mem_insert, Finset.mem_singleton] at hz
    simp only [Finset.mem_erase] at hR
    rcases hz with rfl | rfl | rfl <;> tauto
  have hunion :
      insert x3 (insert x2 ({x1} : Finset ℕ)) ∪ (((A.erase x1).erase x2).erase x3) = A := by
    ext z
    simp only [Finset.mem_union, Finset.mem_insert, Finset.mem_singleton, Finset.mem_erase]
    by_cases hz1 : z = x1
    · subst hz1; simp [hx1A]
    · by_cases hz2 : z = x2
      · subst hz2; simp [hx2A]
      · by_cases hz3 : z = x3
        · subst hz3; simp [hx3A]
        · simp [hz1, hz2, hz3]
  have hneed2 : 3 * 5461 ≤ 4 ^ ((insert x2 ({x1} : Finset ℕ)).card + (4 + 1)) - 1 := by
    rw [Finset.card_insert_of_notMem hx2not, Finset.card_singleton]; decide
  have hsd' : (insert x3 (insert x2 ({x1} : Finset ℕ)) ∪
      (((A.erase x1).erase x2).erase x3)).HasDistinctSubsetSums := by
    rw [hunion]; exact hsd
  exact not_exists_of_allRange_checkBranch1 hm2 hcurSq2 hall hneed2 hx3_icc.1 hx3_lt2 hdisj
    (by simp [hx3ne1, hx3ne2]) hRsub hRcard hsd'

private lemma es7_x1_39 {A : Finset ℕ} (hneA : A.Nonempty) (hx1max : (39 : ℕ) = A.max' hneA)
    (hcard : A.card = 7) (hsub : A ⊆ Finset.Icc 1 43) (hsd : A.HasDistinctSubsetSums) : False := by
  have hx1A : (39 : ℕ) ∈ A := hx1max ▸ Finset.max'_mem A hneA
  have hne2 : (A.erase 39).Nonempty := by
    rw [← Finset.card_pos, Finset.card_erase_of_mem hx1A, hcard]; decide
  obtain ⟨x2, hx2_def⟩ : ∃ x2, x2 = (A.erase 39).max' hne2 := ⟨_, rfl⟩
  have hx2_mem : x2 ∈ A.erase 39 := hx2_def ▸ Finset.max'_mem _ hne2
  have hx2_max : ∀ y ∈ A.erase 39, y ≤ x2 := fun y hy ↦ hx2_def ▸ Finset.le_max' _ y hy
  have hx2ne : x2 ≠ 39 := (Finset.mem_erase.1 hx2_mem).1
  have hx2A : x2 ∈ A := (Finset.mem_erase.1 hx2_mem).2
  have hx2_le : x2 ≤ 39 := hx1max ▸ Finset.le_max' A x2 hx2A
  have hx2_lo : 1 ≤ x2 := (Finset.mem_Icc.1 (hsub hx2A)).1
  exact not_exists_es7_x1_step hneA hx1max hcard hsub hsd (allRange_append es7_39_a es7_39_b)
    x2 hx2_mem hx2_lo (by omega) hx2_max

private lemma es7_x1_40 {A : Finset ℕ} (hneA : A.Nonempty) (hx1max : (40 : ℕ) = A.max' hneA)
    (hcard : A.card = 7) (hsub : A ⊆ Finset.Icc 1 43) (hsd : A.HasDistinctSubsetSums) : False := by
  have hx1A : (40 : ℕ) ∈ A := hx1max ▸ Finset.max'_mem A hneA
  have hne2 : (A.erase 40).Nonempty := by
    rw [← Finset.card_pos, Finset.card_erase_of_mem hx1A, hcard]; decide
  obtain ⟨x2, hx2_def⟩ : ∃ x2, x2 = (A.erase 40).max' hne2 := ⟨_, rfl⟩
  have hx2_mem : x2 ∈ A.erase 40 := hx2_def ▸ Finset.max'_mem _ hne2
  have hx2_max : ∀ y ∈ A.erase 40, y ≤ x2 := fun y hy ↦ hx2_def ▸ Finset.le_max' _ y hy
  have hx2ne : x2 ≠ 40 := (Finset.mem_erase.1 hx2_mem).1
  have hx2A : x2 ∈ A := (Finset.mem_erase.1 hx2_mem).2
  have hx2_le : x2 ≤ 40 := hx1max ▸ Finset.le_max' A x2 hx2A
  have hx2_lo : 1 ≤ x2 := (Finset.mem_Icc.1 (hsub hx2A)).1
  exact not_exists_es7_x1_step hneA hx1max hcard hsub hsd
    (allRange_append (allRange_append es7_40_a es7_40_b) es7_40_c)
    x2 hx2_mem hx2_lo (by omega) hx2_max

private lemma es7_x1_41 {A : Finset ℕ} (hneA : A.Nonempty) (hx1max : (41 : ℕ) = A.max' hneA)
    (hcard : A.card = 7) (hsub : A ⊆ Finset.Icc 1 43) (hsd : A.HasDistinctSubsetSums) : False := by
  have hx1A : (41 : ℕ) ∈ A := hx1max ▸ Finset.max'_mem A hneA
  have hne2 : (A.erase 41).Nonempty := by
    rw [← Finset.card_pos, Finset.card_erase_of_mem hx1A, hcard]; decide
  obtain ⟨x2, hx2_def⟩ : ∃ x2, x2 = (A.erase 41).max' hne2 := ⟨_, rfl⟩
  have hx2_mem : x2 ∈ A.erase 41 := hx2_def ▸ Finset.max'_mem _ hne2
  have hx2_max : ∀ y ∈ A.erase 41, y ≤ x2 := fun y hy ↦ hx2_def ▸ Finset.le_max' _ y hy
  have hx2ne : x2 ≠ 41 := (Finset.mem_erase.1 hx2_mem).1
  have hx2A : x2 ∈ A := (Finset.mem_erase.1 hx2_mem).2
  have hx2_le : x2 ≤ 41 := hx1max ▸ Finset.le_max' A x2 hx2A
  have hx2_lo : 1 ≤ x2 := (Finset.mem_Icc.1 (hsub hx2A)).1
  by_cases hx2_40 : x2 = 40
  · rw [hx2_40] at hx2_mem hx2_max
    exact not_exists_es7_x12_step hneA hx1max hx2_mem hx2_max hcard hsub hsd (by decide)
      (allRange_append es7_41_40_a es7_41_40_b)
  · exact not_exists_es7_x1_step hneA hx1max hcard hsub hsd
      (allRange_append (allRange_append es7_41_a es7_41_b) es7_41_c)
      x2 hx2_mem hx2_lo (by omega) hx2_max

private lemma es7_x1_42 {A : Finset ℕ} (hneA : A.Nonempty) (hx1max : (42 : ℕ) = A.max' hneA)
    (hcard : A.card = 7) (hsub : A ⊆ Finset.Icc 1 43) (hsd : A.HasDistinctSubsetSums) : False := by
  have hx1A : (42 : ℕ) ∈ A := hx1max ▸ Finset.max'_mem A hneA
  have hne2 : (A.erase 42).Nonempty := by
    rw [← Finset.card_pos, Finset.card_erase_of_mem hx1A, hcard]; decide
  obtain ⟨x2, hx2_def⟩ : ∃ x2, x2 = (A.erase 42).max' hne2 := ⟨_, rfl⟩
  have hx2_mem : x2 ∈ A.erase 42 := hx2_def ▸ Finset.max'_mem _ hne2
  have hx2_max : ∀ y ∈ A.erase 42, y ≤ x2 := fun y hy ↦ hx2_def ▸ Finset.le_max' _ y hy
  have hx2ne : x2 ≠ 42 := (Finset.mem_erase.1 hx2_mem).1
  have hx2A : x2 ∈ A := (Finset.mem_erase.1 hx2_mem).2
  have hx2_le : x2 ≤ 42 := hx1max ▸ Finset.le_max' A x2 hx2A
  have hx2_lo : 1 ≤ x2 := (Finset.mem_Icc.1 (hsub hx2A)).1
  by_cases hx2_41 : x2 = 41
  · rw [hx2_41] at hx2_mem hx2_max
    exact not_exists_es7_x12_step hneA hx1max hx2_mem hx2_max hcard hsub hsd (by decide)
      (allRange_append es7_42_41_a es7_42_41_b)
  · by_cases hx2_40 : x2 = 40
    · rw [hx2_40] at hx2_mem hx2_max
      exact not_exists_es7_x12_step hneA hx1max hx2_mem hx2_max hcard hsub hsd (by decide)
        (allRange_append es7_42_40_a es7_42_40_b)
    · exact not_exists_es7_x1_step hneA hx1max hcard hsub hsd
        (allRange_append (allRange_append (allRange_append es7_42_a es7_42_b) es7_42_c) es7_42_d)
        x2 hx2_mem hx2_lo (by omega) hx2_max

private lemma es7_x1_43 {A : Finset ℕ} (hneA : A.Nonempty) (hx1max : (43 : ℕ) = A.max' hneA)
    (hcard : A.card = 7) (hsub : A ⊆ Finset.Icc 1 43) (hsd : A.HasDistinctSubsetSums) : False := by
  have hx1A : (43 : ℕ) ∈ A := hx1max ▸ Finset.max'_mem A hneA
  have hne2 : (A.erase 43).Nonempty := by
    rw [← Finset.card_pos, Finset.card_erase_of_mem hx1A, hcard]; decide
  obtain ⟨x2, hx2_def⟩ : ∃ x2, x2 = (A.erase 43).max' hne2 := ⟨_, rfl⟩
  have hx2_mem : x2 ∈ A.erase 43 := hx2_def ▸ Finset.max'_mem _ hne2
  have hx2_max : ∀ y ∈ A.erase 43, y ≤ x2 := fun y hy ↦ hx2_def ▸ Finset.le_max' _ y hy
  have hx2ne : x2 ≠ 43 := (Finset.mem_erase.1 hx2_mem).1
  have hx2A : x2 ∈ A := (Finset.mem_erase.1 hx2_mem).2
  have hx2_le : x2 ≤ 43 := hx1max ▸ Finset.le_max' A x2 hx2A
  have hx2_lo : 1 ≤ x2 := (Finset.mem_Icc.1 (hsub hx2A)).1
  by_cases hx2_42 : x2 = 42
  · rw [hx2_42] at hx2_mem hx2_max
    exact not_exists_es7_x12_step hneA hx1max hx2_mem hx2_max hcard hsub hsd (by decide)
      (allRange_append es7_43_42_a es7_43_42_b)
  · by_cases hx2_41 : x2 = 41
    · rw [hx2_41] at hx2_mem hx2_max
      exact not_exists_es7_x12_step hneA hx1max hx2_mem hx2_max hcard hsub hsd (by decide)
        (allRange_append es7_43_41_a es7_43_41_b)
    · by_cases hx2_40 : x2 = 40
      · rw [hx2_40] at hx2_mem hx2_max
        exact not_exists_es7_x12_step hneA hx1max hx2_mem hx2_max hcard hsub hsd (by decide)
          (allRange_append es7_43_40_a es7_43_40_b)
      · exact not_exists_es7_x1_step hneA hx1max hcard hsub hsd
          (allRange_append (allRange_append (allRange_append es7_43_a es7_43_b) es7_43_c) es7_43_d)
          x2 hx2_mem hx2_lo (by omega) hx2_max

private lemma es7_x1_not_exists {A : Finset ℕ} (hsub : A ⊆ Finset.Icc 1 43) (hcard : A.card = 7)
    (hsd : A.HasDistinctSubsetSums) : False := by
  have hneA : A.Nonempty := Finset.card_pos.1 (by omega)
  obtain ⟨x1, hx1_def⟩ : ∃ x1, x1 = A.max' hneA := ⟨_, rfl⟩
  have hx1A : x1 ∈ A := hx1_def ▸ Finset.max'_mem A hneA
  have hx1_icc : 1 ≤ x1 ∧ x1 ≤ 43 := Finset.mem_Icc.1 (hsub hx1A)
  by_cases hle30 : x1 ≤ 30
  · have hsub30 : A ⊆ Finset.Icc 1 30 := fun y hy ↦ by
      have hy1 := (Finset.mem_Icc.1 (hsub hy)).1
      have hyle : y ≤ x1 := hx1_def ▸ Finset.le_max' A y hy
      exact Finset.mem_Icc.2 ⟨hy1, hyle.trans hle30⟩
    exact not_exists_hasDistinctSubsetSums_of_dfsPrim_false es7_le30 (by decide) A hsub30 hcard hsd
  · by_cases hle38 : x1 ≤ 38
    · have hRsub : A.erase x1 ⊆ Finset.Icc 1 (x1 - 1) := fun y hy ↦ by
        obtain ⟨hy1, hyA⟩ := Finset.mem_erase.1 hy
        have h1 := (Finset.mem_Icc.1 (hsub hyA)).1
        have hyle : y ≤ x1 := hx1_def ▸ Finset.le_max' A y hyA
        exact Finset.mem_Icc.2 ⟨h1, by omega⟩
      have hRcard : (A.erase x1).card = 6 := by rw [Finset.card_erase_of_mem hx1A, hcard]
      have hdisj : Disjoint (insert x1 (∅ : Finset ℕ)) (A.erase x1) := by simp
      have hunion : insert x1 (∅ : Finset ℕ) ∪ A.erase x1 = A := by
        ext z; simp only [Finset.mem_union, Finset.mem_insert, Finset.notMem_empty, or_false,
          Finset.mem_erase]
        by_cases hz : z = x1 <;> simp [hz, hx1A]
      have hsd' : (insert x1 (∅ : Finset ℕ) ∪ A.erase x1).HasDistinctSubsetSums := by
        rw [hunion]; exact hsd
      exact not_exists_of_allRange_checkBranch1 maskEncodes_empty rfl
        (allRange_append es7_31_37 es7_38) (by decide) (by omega) (by omega)
        hdisj (Finset.notMem_empty x1) hRsub hRcard hsd'
    · by_cases h39 : x1 = 39
      · exact es7_x1_39 hneA (h39 ▸ hx1_def) hcard hsub hsd
      · by_cases h40 : x1 = 40
        · exact es7_x1_40 hneA (h40 ▸ hx1_def) hcard hsub hsd
        · by_cases h41 : x1 = 41
          · exact es7_x1_41 hneA (h41 ▸ hx1_def) hcard hsub hsd
          · by_cases h42 : x1 = 42
            · exact es7_x1_42 hneA (h42 ▸ hx1_def) hcard hsub hsd
            · exact es7_x1_43 hneA ((by omega : x1 = 43) ▸ hx1_def) hcard hsub hsd

/-- Exact value `ES(7) = 44`. -/
@[simp]
theorem esSeq_seven : esSeq 7 = 44 := by
  refine le_antisymm ?_ ?_
  · obtain ⟨hsd, hcard⟩ := hasDistinctSubsetSums_of_checkListSD check_es7_upper
    refine esSeq_le_of_exists
      ⟨[20, 31, 37, 40, 42, 43, 44].toFinset, ?_, by simp, hsd⟩
    intro x hx
    simp only [List.mem_toFinset, List.mem_cons, List.not_mem_nil, or_false] at hx
    rcases hx with rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> decide
  · exact lt_esSeq_of_not_exists fun A hsub hcard hsd ↦ es7_x1_not_exists hsub hcard hsd

/-! ### 4. Certified Small-Subset Obstructions for Graph $AR$-Labelings -/

/-- `{3, 5, 6, 7}` is the unique `4`-element subset of `{1, ..., 7}` with distinct subset sums. -/
theorem eq_3567_of_hasDistinctSubsetSums_Icc_seven {A : Finset ℕ}
    (hsub : A ⊆ Finset.Icc 1 7) (hcard : A.card = 4) (hsd : A.HasDistinctSubsetSums) :
    A = {3, 5, 6, 7} := by
  have hfin : ∀ B ∈ (Finset.Icc 1 7).powersetCard 4,
      (B.powerset.image (fun S ↦ ∑ x ∈ S, x)).card = 2 ^ B.card → B = {3, 5, 6, 7} := by
    decide
  exact hfin A (Finset.mem_powersetCard.2 ⟨hsub, hcard⟩)
    (Finset.hasDistinctSubsetSums_iff_card_image.1 hsd)

private lemma check_k6_obs :
    dfsPrim 341 4 11 (Nat.lor 1 (Nat.shiftLeft 1 13)) 169 = false := by decide

/-- Any `5`-element sum-distinct subset of `{1, ..., 13}` containing `13` must contain `12`
(used for $K_6$ edge-labeling non-existence). -/
theorem mem_twelve_of_hasDistinctSubsetSums_Icc_thirteen {A : Finset ℕ}
    (hsub : A ⊆ Finset.Icc 1 13) (hcard : A.card = 5) (h13 : 13 ∈ A)
    (hsd : A.HasDistinctSubsetSums) : 12 ∈ A := by
  by_contra h12
  have hm1 : MaskEncodes ({13} : Finset ℕ) (Nat.lor 1 (Nat.shiftLeft 1 13)) := by
    simpa using maskEncodes_insert (Finset.notMem_empty 13) maskEncodes_empty
  have hcurSq1 : (169 : ℕ) = ∑ p ∈ ({13} : Finset ℕ), p ^ 2 := by decide
  have hRsub : A.erase 13 ⊆ Finset.Icc 1 11 := fun x hx ↦ by
    obtain ⟨hne13, hxA⟩ := Finset.mem_erase.1 hx
    have hxIcc := Finset.mem_Icc.1 (hsub hxA)
    have hne12 : x ≠ 12 := fun h ↦ h12 (h ▸ hxA)
    exact Finset.mem_Icc.2 ⟨hxIcc.1, by omega⟩
  have hRcard : (A.erase 13).card = 4 := by rw [Finset.card_erase_of_mem h13, hcard]
  have hdisj : Disjoint ({13} : Finset ℕ) (A.erase 13) :=
    Finset.disjoint_singleton_left.2 (Finset.notMem_erase 13 A)
  have hunion : ({13} : Finset ℕ) ∪ A.erase 13 = A := by
    ext x
    simp only [Finset.mem_union, Finset.mem_singleton, Finset.mem_erase]
    by_cases hx : x = 13 <;> simp [hx, h13]
  have hsd' : (({13} : Finset ℕ) ∪ A.erase 13).HasDistinctSubsetSums := by
    rw [hunion]; exact hsd
  exact dfsPrim_false_sound check_k6_obs hm1 hcurSq1 hdisj hRsub hRcard hsd' (by decide)

private lemma check_k35_obs : dfsBddPrim 341 5 5 2 15 1 0 = false := by decide

/-- Every `5`-element sum-distinct subset of `{1, ..., 15}` contains at most one element `≤ 5`
(used for $K_{3,5}$ edge-labeling non-existence). -/
theorem card_filter_le_five_of_hasDistinctSubsetSums_Icc_fifteen {A : Finset ℕ}
    (hsub : A ⊆ Finset.Icc 1 15) (hcard : A.card = 5) (hsd : A.HasDistinctSubsetSums) :
    (A.filter (· ≤ 5)).card ≤ 1 := by
  by_contra hgt
  have hnl : 2 ≤ (A.filter (· ≤ 5)).card := by omega
  exact dfsBddPrim_false_sound check_k35_obs maskEncodes_empty rfl
    (Finset.disjoint_empty_left A) hsub hcard hnl (by simpa using hsd) (by decide)

private lemma check_k56_r1_lo :
    allRange (fun x0 ↦ !dfsBddPrim 1365 9 5 2 23 (mask1 x0) (x0 * x0)) 24 4 = true := by decide
private lemma check_k56_r1_hi :
    allRange (fun x0 ↦ !dfsBddPrim 1365 9 5 2 23 (mask1 x0) (x0 * x0)) 28 3 = true := by decide
private lemma check_k56_r2 :
    allRange (fun x0 ↦
      allRange (fun x1 ↦
        let m := mask1 x0;
        !dfsBddPrim 1365 9 4 3 23 (Nat.lor m (Nat.shiftLeft m x1)) (x0 * x0 + x1 * x1))
        24 (x0 - 24))
      25 6 = true := by decide

/-- For every `6`-element sum-distinct subset `A ⊆ {1, ..., 30}`, the number of elements `≤ 9` is
at most the number of elements `≥ 24` (used for $K_{5,6}$ edge-labeling non-existence). -/
theorem card_filter_le_nine_le_ge_twentyfour_of_hasDistinctSubsetSums_Icc_thirty {A : Finset ℕ}
    (hsub : A ⊆ Finset.Icc 1 30) (hcard : A.card = 6) (hsd : A.HasDistinctSubsetSums) :
    (A.filter (· ≤ 9)).card ≤ (A.filter (24 ≤ ·)).card := by
  let H : Finset ℕ := A.filter (24 ≤ ·)
  let R : Finset ℕ := A.filter (· < 24)
  have hHsubA : H ⊆ A := Finset.filter_subset _ _
  have hdisjHR : Disjoint H R := by
    rw [Finset.disjoint_left]
    intro x hxH hxR
    have hx1 : 24 ≤ x := (Finset.mem_filter.1 hxH).2
    have hx2 : x < 24 := (Finset.mem_filter.1 hxR).2
    omega
  have hunionHR : H ∪ R = A := by
    ext x
    simp only [H, R, Finset.mem_union, Finset.mem_filter]
    exact ⟨fun h ↦ h.elim And.left And.left,
      fun hx ↦ if h24 : 24 ≤ x then Or.inl ⟨hx, h24⟩ else Or.inr ⟨hx, by omega⟩⟩
  have hRsub23 : R ⊆ Finset.Icc 1 23 := fun x hx ↦ by
    obtain ⟨hxA, hxlt⟩ := Finset.mem_filter.1 hx
    have h1 := (Finset.mem_Icc.1 (hsub hxA)).1
    exact Finset.mem_Icc.2 ⟨h1, by omega⟩
  have hfilt9 : (R.filter (· ≤ 9)).card = (A.filter (· ≤ 9)).card := by
    congr 1
    ext x
    simp only [R, Finset.mem_filter]
    constructor
    · rintro ⟨⟨hxA, _⟩, hx9⟩; exact ⟨hxA, hx9⟩
    · rintro ⟨hxA, hx9⟩; exact ⟨⟨hxA, by omega⟩, hx9⟩
  have hcard_sum : H.card + R.card = 6 := by
    rw [← Finset.card_union_of_disjoint hdisjHR, hunionHR, hcard]
  have hH_pos : 1 ≤ H.card := by
    by_contra h0
    have hH0 : H = ∅ := Finset.card_eq_zero.1 (by omega)
    have hA23 : A ⊆ Finset.Icc 1 23 := fun x hx ↦ by
      have hxlt : x < 24 := by
        by_contra hge
        have hxH : x ∈ H := Finset.mem_filter.2 ⟨hx, by omega⟩
        rw [hH0] at hxH
        simp at hxH
      exact Finset.mem_Icc.2 ⟨(Finset.mem_Icc.1 (hsub hx)).1, by omega⟩
    have hlt6 := lt_esSeq_of_not_exists (n := 6) (m := 23) (fun B hB1 hB2 hB3 ↦ by
      have := esSeq_le_of_subset_Icc hB1 hB2 hB3
      rw [esSeq_six] at this
      omega)
    have := esSeq_le_of_subset_Icc hA23 hcard hsd
    omega
  by_contra hbad
  change ¬ (A.filter (· ≤ 9)).card ≤ H.card at hbad
  have hlow_gt : H.card + 1 ≤ (R.filter (· ≤ 9)).card := by rw [hfilt9]; omega
  rcases Nat.lt_trichotomy H.card 2 with hH1 | hH2 | hHge3
  · have hHcard1 : H.card = 1 := by omega
    obtain ⟨x0, hx0eq⟩ := Finset.card_eq_one.1 hHcard1
    have hx0H : x0 ∈ H := hx0eq ▸ Finset.mem_singleton_self x0
    have hx0A : x0 ∈ A := hHsubA hx0H
    have hx0_lo : 24 ≤ x0 := (Finset.mem_filter.1 hx0H).2
    have hx0_hi : x0 ≤ 30 := (Finset.mem_Icc.1 (hsub hx0A)).2
    have hall1 := (allRange_eq_true.1 (allRange_append check_k56_r1_lo check_k56_r1_hi))
      x0 hx0_lo (by omega)
    have hfalse1 : dfsBddPrim 1365 9 5 2 23 (mask1 x0) (x0 * x0) = false := by
      simpa [Bool.not_eq_true'] using hall1
    have hm1 : MaskEncodes H (mask1 x0) := by
      rw [hx0eq]
      simpa [mask1] using maskEncodes_insert (Finset.notMem_empty x0) maskEncodes_empty
    have hsq1 : x0 * x0 = ∑ p ∈ H, p ^ 2 := by rw [hx0eq, Finset.sum_singleton, sq]
    have hRcard5 : R.card = 5 := by omega
    have hnl2 : 2 ≤ (R.filter (· ≤ 9)).card := by omega
    exact dfsBddPrim_false_sound hfalse1 hm1 hsq1 hdisjHR hRsub23 hRcard5 hnl2
      (hunionHR ▸ hsd) (by rw [hHcard1]; decide)
  · obtain ⟨a, b, hab, hHeq⟩ := Finset.card_eq_two.1 hH2
    have hpair_step : ∀ ⦃u v : ℕ⦄, u < v → H = {u, v} → False := fun u v huv hHuv ↦ by
      have huH : u ∈ H := hHuv ▸ Finset.mem_insert_self u {v}
      have hvH : v ∈ H := hHuv ▸ Finset.mem_insert_of_mem (Finset.mem_singleton_self v)
      have hu_lo : 24 ≤ u := (Finset.mem_filter.1 huH).2
      have hv_hi : v ≤ 30 := (Finset.mem_Icc.1 (hsub (hHsubA hvH))).2
      have hchk_v := (allRange_eq_true.1 check_k56_r2) v (by omega) (by omega)
      have hchk_u := (allRange_eq_true.1 hchk_v) u hu_lo (by omega)
      dsimp only at hchk_u
      have hfalse2 : dfsBddPrim 1365 9 4 3 23
          (Nat.lor (mask1 v) (Nat.shiftLeft (mask1 v) u)) (v * v + u * u) = false := by
        simpa [Bool.not_eq_true'] using hchk_u
      have hm_v : MaskEncodes ({v} : Finset ℕ) (mask1 v) := by
        simpa [mask1] using maskEncodes_insert (Finset.notMem_empty v) maskEncodes_empty
      have hunotv : u ∉ ({v} : Finset ℕ) := by simp [huv.ne]
      have hm2 : MaskEncodes H (Nat.lor (mask1 v) (Nat.shiftLeft (mask1 v) u)) := by
        rw [hHuv]
        exact maskEncodes_insert hunotv hm_v
      have hsq2 : v * v + u * u = ∑ p ∈ H, p ^ 2 := by
        rw [hHuv, Finset.sum_insert hunotv, Finset.sum_singleton, sq, sq, add_comm]
      have hRcard4 : R.card = 4 := by omega
      have hnl3 : 3 ≤ (R.filter (· ≤ 9)).card := by omega
      exact dfsBddPrim_false_sound hfalse2 hm2 hsq2 hdisjHR hRsub23 hRcard4 hnl3
        (hunionHR ▸ hsd) (by rw [hH2]; decide)
    rcases lt_trichotomy a b with hlt | heq | hgt
    · exact hpair_step hlt hHeq
    · exact hab heq
    · exact hpair_step hgt (by rw [Finset.pair_comm]; exact hHeq)
  · have hleR : (R.filter (· ≤ 9)).card ≤ R.card := Finset.card_filter_le _ _
    omega

end Nat
