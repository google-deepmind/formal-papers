module

public import PaperLib.Analysis.SpecificLimits.Lacunary
public import Mathlib.Analysis.SpecialFunctions.Log.Basic
public import Mathlib.Data.Set.Card

import Mathlib.Tactic.Positivity

/-!
# Bounded-Ratio Interval Cardinality and Zygmund's Uniform Difference Lemma

Let `a : ℕ → ℝ` be a positive sequence satisfying the Hadamard lacunarity condition
`q * a k ≤ a (k + 1)` with `1 < q`. This module formalizes two classical counting pillars of
lacunary analysis (Zygmund, *Trigonometric Series*, Vol. I):

1. **Bounded-ratio interval cardinality**: on `[K₀, ∞)`, the indices `k` landing in `[A, B]`
   (`0 < A ≤ B`) form a finite set of cardinality at most
   `⌊Real.log (B / A) / Real.log q⌋₊ + 1`, yielding global bounds on `ℕ` for eventually lacunary
   sequences (`K₀ + ⌊Real.log (B / A) / Real.log q⌋₊ + 1`) and `A`-independent bounds on
   `[A, C * A]` (`1 ≤ C`).
2. **Zygmund's uniform difference lemma**: for every `c ≥ 0`, the off-diagonal difference fiber
   `{p : ℕ × ℕ | p.1 ≠ p.2 ∧ a p.1 - a p.2 = c}` is finite and uniformly bounded in cardinality
   by `Real.zygmundDiffBound q = ⌊Real.log (q / (q - 1)) / Real.log q⌋₊ + 1` (or
   `K₀ + Real.zygmundDiffBound q` when `a` is strictly increasing and eventually `q`-lacunary
   from `K₀`), with `1`-indexed and natural/integer-sequence specializations, the dyadic positive
   witness `2 ^ k`, and the arithmetic progression sharpness counterexample `k`.

## Main declarations

* `Real.zygmundDiffBound`, `Real.zygmundDiffBound_def`, `Real.zygmundDiffBound_pos`,
  `Real.zygmundDiffBound_two`: explicit `q`-only bound
  `⌊Real.log (q / (q - 1)) / Real.log q⌋₊ + 1` in Zygmund's uniform difference lemma.
* `Real.finite_setOf_ge_and_mem_Icc_of_mul_le`,
  `Real.ncard_setOf_ge_and_mem_Icc_le_of_mul_le`,
  `Real.card_filter_mem_Icc_le_of_mul_le`,
  `Real.finite_setOf_mem_Icc_of_mul_le`,
  `Real.ncard_setOf_mem_Icc_le_of_mul_le`,
  `Real.card_filter_mem_Icc_le_add_of_mul_le`,
  `Real.finite_setOf_ge_and_le_mul_le_of_mul_le`,
  `Real.ncard_setOf_ge_and_le_mul_le_of_mul_le`,
  `Real.card_filter_le_mul_le_of_mul_le`,
  `Real.finite_setOf_le_mul_le_of_mul_le`,
  `Real.ncard_setOf_le_mul_le_of_mul_le`,
  `Real.IsLacunarySeq.finite_setOf_mem_Icc`,
  `Real.IsLacunarySeq.exists_ncard_setOf_le_mul_le`: bounded-ratio interval cardinality bounds.
* `Real.finite_offDiag_sub_eq_of_strictMono_of_mul_le`,
  `Real.ncard_offDiag_sub_eq_le_of_strictMono_of_mul_le`,
  `Real.card_filter_offDiag_sub_eq_le_of_strictMono_of_mul_le`,
  `Real.finite_offDiag_Ici_one_sub_eq_of_strictMonoOn_of_mul_le`,
  `Real.ncard_offDiag_Ici_one_sub_eq_le_of_strictMonoOn_of_mul_le`,
  `Real.card_filter_Icc_one_offDiag_sub_eq_le_of_strictMonoOn_of_mul_le`,
  `Real.finite_offDiag_sub_eq_of_mul_le`,
  `Real.ncard_offDiag_sub_eq_le_of_mul_le`,
  `Real.card_filter_offDiag_sub_eq_le_of_mul_le`,
  `Real.finite_offDiag_Ici_one_sub_eq_of_mul_le`,
  `Real.ncard_offDiag_Ici_one_sub_eq_le_of_mul_le`,
  `Real.card_filter_Icc_one_offDiag_sub_eq_le_of_mul_le`,
  `Real.IsLacunarySeq.finite_offDiag_sub_eq`,
  `Real.IsLacunarySeq.exists_ncard_offDiag_sub_eq_le`: Zygmund's uniform difference lemma for real
  sequences.
* `Nat.finite_offDiag_Ici_one_intCast_sub_eq_of_mul_le`,
  `Nat.ncard_offDiag_Ici_one_intCast_sub_eq_le_of_mul_le`,
  `Nat.card_filter_Icc_one_offDiag_intCast_sub_eq_le_of_mul_le`,
  `Nat.finite_offDiag_Ici_one_eq_add_of_mul_le`,
  `Nat.ncard_offDiag_Ici_one_eq_add_le_of_mul_le`,
  `Nat.card_filter_Icc_one_offDiag_eq_add_le_of_mul_le`,
  `Nat.finite_offDiag_intCast_sub_eq_of_strictMono_of_mul_le`,
  `Nat.ncard_offDiag_intCast_sub_eq_le_of_strictMono_of_mul_le`,
  `Nat.card_filter_offDiag_intCast_sub_eq_le_of_strictMono_of_mul_le`,
  `Nat.finite_offDiag_eq_add_of_strictMono_of_mul_le`,
  `Nat.ncard_offDiag_eq_add_le_of_strictMono_of_mul_le`,
  `Nat.card_filter_offDiag_eq_add_le_of_strictMono_of_mul_le`: integer-difference and
  natural-addition corollaries for `m : ℕ → ℕ`.
* `Nat.ncard_offDiag_Ici_one_two_pow_intCast_sub_eq_le`,
  `Nat.ncard_offDiag_two_pow_intCast_sub_eq_one`,
  `Nat.card_filter_Icc_one_offDiag_id_intCast_sub_eq_one`,
  `Nat.not_exists_bound_card_filter_Icc_one_offDiag_id_intCast_sub_eq_one`: geometric witness and
  arithmetic-progression sharpness counterexample.

## References

* Christoph Aistleitner, Lorenz Frühwirth, Joscha Prochno, *Diophantine conditions in the law of
  the iterated logarithm for lacunary systems*, arXiv:2310.20257 (2023) (source licensed under
  CC BY 4.0).
-/

@[expose] public section

open Finset Set

namespace Real

/-! ### Bounded-ratio interval cardinality for Hadamard-lacunary sequences -/

section IntervalCardinality

private lemma pow_add_mul_le_of_mul_le {a : ℕ → ℝ} {q : ℝ} {K₀ j : ℕ}
    (hq0 : 0 ≤ q) (hstep : ∀ k ≥ K₀, q * a k ≤ a (k + 1))
    (hj : K₀ ≤ j) (d : ℕ) :
    q ^ d * a j ≤ a (j + d) := by
  induction d with
  | zero => simp
  | succ d ih =>
    calc
      q ^ (d + 1) * a j = q * (q ^ d * a j) := by rw [pow_succ']; ring
      _ ≤ q * a (j + d) := mul_le_mul_of_nonneg_left ih hq0
      _ ≤ a (j + d + 1) := hstep (j + d) (Nat.le_add_right_of_le hj)

private lemma pow_sub_mul_le_of_mul_le {a : ℕ → ℝ} {q : ℝ} {K₀ : ℕ}
    (hq0 : 0 ≤ q) (hstep : ∀ k ≥ K₀, q * a k ≤ a (k + 1))
    {j k : ℕ} (hj : K₀ ≤ j) (hjk : j ≤ k) :
    q ^ (k - j) * a j ≤ a k := by
  obtain ⟨d, rfl⟩ := Nat.exists_eq_add_of_le hjk
  rw [Nat.add_sub_cancel_left]
  exact pow_add_mul_le_of_mul_le hq0 hstep hj d

private lemma strictMonoOn_Ici_of_pos_of_mul_le {a : ℕ → ℝ} {q : ℝ} {K₀ : ℕ}
    (hq : 1 < q) (hpos : ∀ k ≥ K₀, 0 < a k) (hstep : ∀ k ≥ K₀, q * a k ≤ a (k + 1)) :
    StrictMonoOn a (Set.Ici K₀) := by
  intro j hj k _ hjk
  have hq0 : 0 < q := lt_trans zero_lt_one hq
  have hgt1 : 1 < q ^ (k - j) := one_lt_pow₀ hq (Nat.sub_ne_zero_of_lt hjk)
  calc
    a j = 1 * a j := (one_mul _).symm
    _ < q ^ (k - j) * a j := mul_lt_mul_of_pos_right hgt1 (hpos j hj)
    _ ≤ a k := pow_sub_mul_le_of_mul_le hq0.le hstep hj hjk.le

private lemma subset_Icc_add_floor_of_least {a : ℕ → ℝ} {q A B : ℝ} {K₀ k₀ : ℕ}
    (hq : 1 < q) (hA : 0 < A) (hAB : A ≤ B)
    (hLac : ∀ k ≥ K₀, 0 < a k ∧ q * a k ≤ a (k + 1))
    (hk₀_mem : k₀ ∈ {k : ℕ | K₀ ≤ k ∧ A ≤ a k ∧ a k ≤ B})
    (hk₀_min : ∀ k ∈ {k : ℕ | K₀ ≤ k ∧ A ≤ a k ∧ a k ≤ B}, k₀ ≤ k) :
    {k : ℕ | K₀ ≤ k ∧ A ≤ a k ∧ a k ≤ B} ⊆
      (Finset.Icc k₀ (k₀ + ⌊Real.log (B / A) / Real.log q⌋₊) : Set ℕ) := by
  intro k hk
  rw [Finset.coe_Icc, Set.mem_Icc]
  have hk₀_le : k₀ ≤ k := hk₀_min k hk
  refine ⟨hk₀_le, ?_⟩
  have hq0 : 0 < q := lt_trans zero_lt_one hq
  have hlogq : 0 < Real.log q := Real.log_pos hq
  have hAk₀_pos : 0 < a k₀ := (hLac k₀ hk₀_mem.1).1
  have hratio_ge : 1 ≤ B / A := (one_le_div hA).mpr hAB
  have hBdivA_pos : 0 < B / A := lt_of_lt_of_le zero_lt_one hratio_ge
  have hpow_mul : q ^ (k - k₀) * a k₀ ≤ a k :=
    pow_sub_mul_le_of_mul_le hq0.le (fun m hm ↦ (hLac m hm).2) hk₀_mem.1 hk₀_le
  have hpow : q ^ (k - k₀) ≤ B / A := by
    rw [le_div_iff₀ hA]
    calc
      q ^ (k - k₀) * A ≤ q ^ (k - k₀) * a k₀ :=
        mul_le_mul_of_nonneg_left hk₀_mem.2.1 (pow_nonneg hq0.le _)
      _ ≤ a k := hpow_mul
      _ ≤ B := hk.2.2
  have hpow_pos : 0 < q ^ (k - k₀) :=
    pos_of_mul_pos_left (lt_of_lt_of_le hAk₀_pos (by
      calc a k₀ = 1 * a k₀ := (one_mul _).symm
        _ ≤ q ^ (k - k₀) * a k₀ := mul_le_mul_of_nonneg_right (one_le_pow₀ hq.le) hAk₀_pos.le))
      hAk₀_pos.le
  have hlog_le : Real.log (q ^ (k - k₀)) ≤ Real.log (B / A) :=
    (Real.log_le_log_iff hpow_pos hBdivA_pos).mpr hpow
  rw [Real.log_pow] at hlog_le
  have hsub : k - k₀ ≤ ⌊Real.log (B / A) / Real.log q⌋₊ :=
    Nat.le_floor ((le_div_iff₀ hlogq).mpr hlog_le)
  omega

/-- If `1 < q`, `0 < A`, `A ≤ B`, and `0 < a k ∧ q * a k ≤ a (k + 1)` for all `k ≥ K₀`, then the
index set `{k : ℕ | K₀ ≤ k ∧ A ≤ a k ∧ a k ≤ B}` is finite. -/
theorem finite_setOf_ge_and_mem_Icc_of_mul_le {a : ℕ → ℝ} {q A B : ℝ} {K₀ : ℕ}
    (hq : 1 < q) (hA : 0 < A) (hAB : A ≤ B)
    (hLac : ∀ k ≥ K₀, 0 < a k ∧ q * a k ≤ a (k + 1)) :
    {k : ℕ | K₀ ≤ k ∧ A ≤ a k ∧ a k ≤ B}.Finite := by
  classical
  set S : Set ℕ := {k : ℕ | K₀ ≤ k ∧ A ≤ a k ∧ a k ≤ B}
  rcases S.eq_empty_or_nonempty with hS | hS
  · rw [hS]
    exact Set.finite_empty
  · let k₀ : ℕ := Nat.find hS
    have hk₀_mem : k₀ ∈ S := Nat.find_spec hS
    have hk₀_min : ∀ k ∈ S, k₀ ≤ k := fun k hk ↦ Nat.find_min' hS hk
    exact (Finset.finite_toSet _).subset
      (subset_Icc_add_floor_of_least hq hA hAB hLac hk₀_mem hk₀_min)

/-- **Bounded-ratio interval cardinality on `[K₀, ∞)`**: if `1 < q`, `0 < A`, `A ≤ B`, and
`0 < a k ∧ q * a k ≤ a (k + 1)` for all `k ≥ K₀`, then `{k : ℕ | K₀ ≤ k ∧ A ≤ a k ∧ a k ≤ B}`
has cardinality at most `⌊Real.log (B / A) / Real.log q⌋₊ + 1`. -/
theorem ncard_setOf_ge_and_mem_Icc_le_of_mul_le {a : ℕ → ℝ} {q A B : ℝ} {K₀ : ℕ}
    (hq : 1 < q) (hA : 0 < A) (hAB : A ≤ B)
    (hLac : ∀ k ≥ K₀, 0 < a k ∧ q * a k ≤ a (k + 1)) :
    {k : ℕ | K₀ ≤ k ∧ A ≤ a k ∧ a k ≤ B}.ncard ≤
      ⌊Real.log (B / A) / Real.log q⌋₊ + 1 := by
  classical
  set S : Set ℕ := {k : ℕ | K₀ ≤ k ∧ A ≤ a k ∧ a k ≤ B}
  rcases S.eq_empty_or_nonempty with hS | hS
  · rw [hS, Set.ncard_empty]
    exact Nat.zero_le _
  · let k₀ : ℕ := Nat.find hS
    have hk₀_mem : k₀ ∈ S := Nat.find_spec hS
    have hk₀_min : ∀ k ∈ S, k₀ ≤ k := fun k hk ↦ Nat.find_min' hS hk
    let L : ℕ := ⌊Real.log (B / A) / Real.log q⌋₊
    have hsub : S ⊆ (Finset.Icc k₀ (k₀ + L) : Set ℕ) :=
      subset_Icc_add_floor_of_least hq hA hAB hLac hk₀_mem hk₀_min
    have hcard : #(Finset.Icc k₀ (k₀ + L)) = L + 1 := by
      rw [Nat.card_Icc]
      omega
    calc
      S.ncard ≤ ((Finset.Icc k₀ (k₀ + L) : Finset ℕ) : Set ℕ).ncard :=
        Set.ncard_le_ncard hsub (Finset.finite_toSet _)
      _ = #(Finset.Icc k₀ (k₀ + L)) := Set.ncard_coe_finset _
      _ = L + 1 := hcard

/-- Finite-subset interval cardinality on `[K₀, ∞)`: if `1 < q`, `0 < A`, `A ≤ B`,
`0 < a k ∧ q * a k ≤ a (k + 1)` for all `k ≥ K₀`, and `s : Finset ℕ` satisfies `∀ k ∈ s, K₀ ≤ k`,
then `#(s.filter fun k ↦ A ≤ a k ∧ a k ≤ B) ≤ ⌊Real.log (B / A) / Real.log q⌋₊ + 1`. -/
theorem card_filter_mem_Icc_le_of_mul_le {a : ℕ → ℝ} {q A B : ℝ} {K₀ : ℕ}
    (hq : 1 < q) (hA : 0 < A) (hAB : A ≤ B)
    (hLac : ∀ k ≥ K₀, 0 < a k ∧ q * a k ≤ a (k + 1))
    (s : Finset ℕ) (hs : ∀ k ∈ s, K₀ ≤ k) :
    #(s.filter fun k ↦ A ≤ a k ∧ a k ≤ B) ≤
      ⌊Real.log (B / A) / Real.log q⌋₊ + 1 := by
  have hsub : ((s.filter fun k ↦ A ≤ a k ∧ a k ≤ B : Finset ℕ) : Set ℕ) ⊆
      {k : ℕ | K₀ ≤ k ∧ A ≤ a k ∧ a k ≤ B} := by
    intro k hk
    rw [Finset.mem_coe, Finset.mem_filter] at hk
    exact ⟨hs k hk.1, hk.2⟩
  calc
    #(s.filter fun k ↦ A ≤ a k ∧ a k ≤ B)
      = ((s.filter fun k ↦ A ≤ a k ∧ a k ≤ B : Finset ℕ) : Set ℕ).ncard :=
        (Set.ncard_coe_finset _).symm
    _ ≤ {k : ℕ | K₀ ≤ k ∧ A ≤ a k ∧ a k ≤ B}.ncard :=
        Set.ncard_le_ncard hsub (finite_setOf_ge_and_mem_Icc_of_mul_le hq hA hAB hLac)
    _ ≤ ⌊Real.log (B / A) / Real.log q⌋₊ + 1 :=
        ncard_setOf_ge_and_mem_Icc_le_of_mul_le hq hA hAB hLac

/-- Eventually lacunary interval finiteness: if `1 < q`, `0 < A`, `A ≤ B`, and
`0 < a k ∧ q * a k ≤ a (k + 1)` for all `k ≥ K₀`, then `{k : ℕ | A ≤ a k ∧ a k ≤ B}` is
finite. -/
theorem finite_setOf_mem_Icc_of_mul_le {a : ℕ → ℝ} {q A B : ℝ} {K₀ : ℕ}
    (hq : 1 < q) (hA : 0 < A) (hAB : A ≤ B)
    (hLac : ∀ k ≥ K₀, 0 < a k ∧ q * a k ≤ a (k + 1)) :
    {k : ℕ | A ≤ a k ∧ a k ≤ B}.Finite := by
  have hsub : {k : ℕ | A ≤ a k ∧ a k ≤ B} ⊆
      (Finset.range K₀ : Set ℕ) ∪ {k : ℕ | K₀ ≤ k ∧ A ≤ a k ∧ a k ≤ B} := by
    intro k hk
    rcases lt_or_ge k K₀ with hklt | hkge
    · exact Or.inl (Finset.mem_coe.mpr (Finset.mem_range.mpr hklt))
    · exact Or.inr ⟨hkge, hk⟩
  exact ((Finset.finite_toSet _).union
    (finite_setOf_ge_and_mem_Icc_of_mul_le hq hA hAB hLac)).subset hsub

/-- **Eventually lacunary interval cardinality**: if `1 < q`, `0 < A`, `A ≤ B`, and
`0 < a k ∧ q * a k ≤ a (k + 1)` for all `k ≥ K₀`, then `{k : ℕ | A ≤ a k ∧ a k ≤ B}` has
cardinality at most `K₀ + ⌊Real.log (B / A) / Real.log q⌋₊ + 1`. -/
theorem ncard_setOf_mem_Icc_le_of_mul_le {a : ℕ → ℝ} {q A B : ℝ} {K₀ : ℕ}
    (hq : 1 < q) (hA : 0 < A) (hAB : A ≤ B)
    (hLac : ∀ k ≥ K₀, 0 < a k ∧ q * a k ≤ a (k + 1)) :
    {k : ℕ | A ≤ a k ∧ a k ≤ B}.ncard ≤
      K₀ + ⌊Real.log (B / A) / Real.log q⌋₊ + 1 := by
  let S₀ : Set ℕ := (Finset.range K₀ : Set ℕ)
  let S₁ : Set ℕ := {k : ℕ | K₀ ≤ k ∧ A ≤ a k ∧ a k ≤ B}
  have hsub : {k : ℕ | A ≤ a k ∧ a k ≤ B} ⊆ S₀ ∪ S₁ := by
    intro k hk
    rcases lt_or_ge k K₀ with hklt | hkge
    · exact Or.inl (Finset.mem_coe.mpr (Finset.mem_range.mpr hklt))
    · exact Or.inr ⟨hkge, hk⟩
  have hfin : (S₀ ∪ S₁).Finite :=
    (Finset.finite_toSet _).union (finite_setOf_ge_and_mem_Icc_of_mul_le hq hA hAB hLac)
  have hS₀ : S₀.ncard = K₀ := by
    rw [Set.ncard_coe_finset, Finset.card_range]
  have hS₁ : S₁.ncard ≤ ⌊Real.log (B / A) / Real.log q⌋₊ + 1 :=
    ncard_setOf_ge_and_mem_Icc_le_of_mul_le hq hA hAB hLac
  calc
    {k : ℕ | A ≤ a k ∧ a k ≤ B}.ncard ≤ (S₀ ∪ S₁).ncard :=
      Set.ncard_le_ncard hsub hfin
    _ ≤ S₀.ncard + S₁.ncard := Set.ncard_union_le S₀ S₁
    _ ≤ K₀ + (⌊Real.log (B / A) / Real.log q⌋₊ + 1) := by omega
    _ = K₀ + ⌊Real.log (B / A) / Real.log q⌋₊ + 1 := by omega

/-- Finite-subset interval cardinality for eventually lacunary sequences: for any `s : Finset ℕ`,
`#(s.filter fun k ↦ A ≤ a k ∧ a k ≤ B) ≤ K₀ + ⌊Real.log (B / A) / Real.log q⌋₊ + 1`. -/
theorem card_filter_mem_Icc_le_add_of_mul_le {a : ℕ → ℝ} {q A B : ℝ} {K₀ : ℕ}
    (hq : 1 < q) (hA : 0 < A) (hAB : A ≤ B)
    (hLac : ∀ k ≥ K₀, 0 < a k ∧ q * a k ≤ a (k + 1)) (s : Finset ℕ) :
    #(s.filter fun k ↦ A ≤ a k ∧ a k ≤ B) ≤
      K₀ + ⌊Real.log (B / A) / Real.log q⌋₊ + 1 := by
  have hsub : ((s.filter fun k ↦ A ≤ a k ∧ a k ≤ B : Finset ℕ) : Set ℕ) ⊆
      {k : ℕ | A ≤ a k ∧ a k ≤ B} := by
    intro k hk
    rw [Finset.mem_coe, Finset.mem_filter] at hk
    exact hk.2
  calc
    #(s.filter fun k ↦ A ≤ a k ∧ a k ≤ B)
      = ((s.filter fun k ↦ A ≤ a k ∧ a k ≤ B : Finset ℕ) : Set ℕ).ncard :=
        (Set.ncard_coe_finset _).symm
    _ ≤ {k : ℕ | A ≤ a k ∧ a k ≤ B}.ncard :=
        Set.ncard_le_ncard hsub (finite_setOf_mem_Icc_of_mul_le hq hA hAB hLac)
    _ ≤ K₀ + ⌊Real.log (B / A) / Real.log q⌋₊ + 1 :=
        ncard_setOf_mem_Icc_le_of_mul_le hq hA hAB hLac

/-- Multiplicative-window finiteness on `[K₀, ∞)`: if `1 < q`, `0 < A`, `1 ≤ C`, and
`0 < a k ∧ q * a k ≤ a (k + 1)` for all `k ≥ K₀`, then
`{k : ℕ | K₀ ≤ k ∧ A ≤ a k ∧ a k ≤ C * A}` is finite. -/
theorem finite_setOf_ge_and_le_mul_le_of_mul_le {a : ℕ → ℝ} {q A C : ℝ} {K₀ : ℕ}
    (hq : 1 < q) (hA : 0 < A) (hC : 1 ≤ C)
    (hLac : ∀ k ≥ K₀, 0 < a k ∧ q * a k ≤ a (k + 1)) :
    {k : ℕ | K₀ ≤ k ∧ A ≤ a k ∧ a k ≤ C * A}.Finite :=
  finite_setOf_ge_and_mem_Icc_of_mul_le hq hA (le_mul_of_one_le_left hA.le hC) hLac

/-- **Scale-invariant interval cardinality on `[K₀, ∞)`**: if `1 < q`, `0 < A`, `1 ≤ C`, and
`0 < a k ∧ q * a k ≤ a (k + 1)` for all `k ≥ K₀`, then
`{k : ℕ | K₀ ≤ k ∧ A ≤ a k ∧ a k ≤ C * A}` has cardinality at most
`⌊Real.log C / Real.log q⌋₊ + 1`, independent of `A`. -/
theorem ncard_setOf_ge_and_le_mul_le_of_mul_le {a : ℕ → ℝ} {q A C : ℝ} {K₀ : ℕ}
    (hq : 1 < q) (hA : 0 < A) (hC : 1 ≤ C)
    (hLac : ∀ k ≥ K₀, 0 < a k ∧ q * a k ≤ a (k + 1)) :
    {k : ℕ | K₀ ≤ k ∧ A ≤ a k ∧ a k ≤ C * A}.ncard ≤
      ⌊Real.log C / Real.log q⌋₊ + 1 := by
  have h := ncard_setOf_ge_and_mem_Icc_le_of_mul_le hq hA (le_mul_of_one_le_left hA.le hC) hLac
  rwa [mul_div_cancel_right₀ C hA.ne'] at h

/-- Scale-invariant finite-subset interval cardinality on `[K₀, ∞)`: for any `s : Finset ℕ` with
`∀ k ∈ s, K₀ ≤ k`, `#(s.filter fun k ↦ A ≤ a k ∧ a k ≤ C * A) ≤ ⌊Real.log C / Real.log q⌋₊ + 1`. -/
theorem card_filter_le_mul_le_of_mul_le {a : ℕ → ℝ} {q A C : ℝ} {K₀ : ℕ}
    (hq : 1 < q) (hA : 0 < A) (hC : 1 ≤ C)
    (hLac : ∀ k ≥ K₀, 0 < a k ∧ q * a k ≤ a (k + 1))
    (s : Finset ℕ) (hs : ∀ k ∈ s, K₀ ≤ k) :
    #(s.filter fun k ↦ A ≤ a k ∧ a k ≤ C * A) ≤
      ⌊Real.log C / Real.log q⌋₊ + 1 := by
  have h := card_filter_mem_Icc_le_of_mul_le hq hA (le_mul_of_one_le_left hA.le hC) hLac s hs
  rwa [mul_div_cancel_right₀ C hA.ne'] at h

/-- Multiplicative-window finiteness for eventually lacunary sequences: if `1 < q`, `0 < A`,
`1 ≤ C`, and `0 < a k ∧ q * a k ≤ a (k + 1)` for all `k ≥ K₀`, then
`{k : ℕ | A ≤ a k ∧ a k ≤ C * A}` is finite. -/
theorem finite_setOf_le_mul_le_of_mul_le {a : ℕ → ℝ} {q A C : ℝ} {K₀ : ℕ}
    (hq : 1 < q) (hA : 0 < A) (hC : 1 ≤ C)
    (hLac : ∀ k ≥ K₀, 0 < a k ∧ q * a k ≤ a (k + 1)) :
    {k : ℕ | A ≤ a k ∧ a k ≤ C * A}.Finite :=
  finite_setOf_mem_Icc_of_mul_le hq hA (le_mul_of_one_le_left hA.le hC) hLac

/-- **Scale-invariant eventually lacunary interval cardinality**: if `1 < q`, `0 < A`, `1 ≤ C`,
and `0 < a k ∧ q * a k ≤ a (k + 1)` for all `k ≥ K₀`, then `{k : ℕ | A ≤ a k ∧ a k ≤ C * A}` has
cardinality at most `K₀ + ⌊Real.log C / Real.log q⌋₊ + 1`, independent of `A`. -/
theorem ncard_setOf_le_mul_le_of_mul_le {a : ℕ → ℝ} {q A C : ℝ} {K₀ : ℕ}
    (hq : 1 < q) (hA : 0 < A) (hC : 1 ≤ C)
    (hLac : ∀ k ≥ K₀, 0 < a k ∧ q * a k ≤ a (k + 1)) :
    {k : ℕ | A ≤ a k ∧ a k ≤ C * A}.ncard ≤
      K₀ + ⌊Real.log C / Real.log q⌋₊ + 1 := by
  have h := ncard_setOf_mem_Icc_le_of_mul_le hq hA (le_mul_of_one_le_left hA.le hC) hLac
  rwa [mul_div_cancel_right₀ C hA.ne'] at h

/-- For a lacunary sequence `Real.IsLacunarySeq a` and any `0 < A ≤ B`, the set
`{k : ℕ | A ≤ a k ∧ a k ≤ B}` is finite. -/
theorem IsLacunarySeq.finite_setOf_mem_Icc {a : ℕ → ℝ} (ha : IsLacunarySeq a) {A B : ℝ}
    (hA : 0 < A) (hAB : A ≤ B) :
    {k : ℕ | A ≤ a k ∧ a k ≤ B}.Finite := by
  rcases isLacunarySeq_iff.mp ha with ⟨hpos, q, hq, hstep⟩
  exact finite_setOf_mem_Icc_of_mul_le (K₀ := 0) hq hA hAB fun k _ ↦ ⟨hpos k, hstep k⟩

/-- For a lacunary sequence `Real.IsLacunarySeq a` and any ratio bound `1 ≤ C`, there exists an
explicit bound `M : ℕ` independent of `A` such that for every `0 < A`,
`{k : ℕ | A ≤ a k ∧ a k ≤ C * A}` is finite and has cardinality at most `M`. -/
theorem IsLacunarySeq.exists_ncard_setOf_le_mul_le {a : ℕ → ℝ} (ha : IsLacunarySeq a) {C : ℝ}
    (hC : 1 ≤ C) :
    ∃ M : ℕ, ∀ A : ℝ, 0 < A →
      {k : ℕ | A ≤ a k ∧ a k ≤ C * A}.Finite ∧
        {k : ℕ | A ≤ a k ∧ a k ≤ C * A}.ncard ≤ M := by
  rcases isLacunarySeq_iff.mp ha with ⟨hpos, q, hq, hstep⟩
  have hLac : ∀ k ≥ 0, 0 < a k ∧ q * a k ≤ a (k + 1) := fun k _ ↦ ⟨hpos k, hstep k⟩
  refine ⟨⌊Real.log C / Real.log q⌋₊ + 1, fun A hA ↦ ⟨?_, ?_⟩⟩
  · exact finite_setOf_le_mul_le_of_mul_le hq hA hC hLac
  · simpa only [zero_add] using ncard_setOf_le_mul_le_of_mul_le hq hA hC hLac

end IntervalCardinality

/-! ### Zygmund's uniform difference lemma for real sequences -/

section ZygmundDifference

/-- Explicit uniform upper bound `⌊Real.log (q / (q - 1)) / Real.log q⌋₊ + 1` in Zygmund's
difference lemma for `q`-lacunary sequences. -/
noncomputable def zygmundDiffBound (q : ℝ) : ℕ :=
  ⌊Real.log (q / (q - 1)) / Real.log q⌋₊ + 1

/-- Unfolding characterization of `Real.zygmundDiffBound`. -/
theorem zygmundDiffBound_def (q : ℝ) :
    zygmundDiffBound q = ⌊Real.log (q / (q - 1)) / Real.log q⌋₊ + 1 :=
  rfl

@[simp]
theorem zygmundDiffBound_pos (q : ℝ) : 0 < zygmundDiffBound q :=
  Nat.succ_pos _

/-- At the dyadic growth factor `q = 2`, `Real.zygmundDiffBound 2 = 2`. -/
@[simp, grind =]
theorem zygmundDiffBound_two : zygmundDiffBound 2 = 2 := by
  rw [zygmundDiffBound_def]
  have hlog2 : Real.log 2 ≠ 0 := (Real.log_pos one_lt_two).ne'
  have hdiv : (2 : ℝ) / (2 - 1) = 2 := by norm_num
  rw [hdiv, div_self hlog2]
  norm_num

private lemma fst_image_offDiag_sub_eq_subset_of_strictMono {a : ℕ → ℝ} {q c : ℝ} {K₀ : ℕ}
    (hq : 1 < q) (hmono : StrictMono a) (hpos : ∀ k, 0 < a k)
    (hstep : ∀ k ≥ K₀, q * a k ≤ a (k + 1)) (hc : 0 < c) :
    Prod.fst '' {p : ℕ × ℕ | p.1 ≠ p.2 ∧ a p.1 - a p.2 = c} ⊆
      (Finset.Icc 1 K₀ : Set ℕ) ∪
        {k : ℕ | K₀ ≤ k ∧ c ≤ a k ∧ a k ≤ (q / (q - 1)) * c} := by
  rintro k ⟨⟨k', j⟩, ⟨hne, hsub⟩, rfl⟩
  dsimp only at hne hsub ⊢
  have hjk_lt : j < k' := by
    by_contra hge
    have hkle : k' ≤ j := Nat.le_of_not_lt hge
    have hale : a k' ≤ a j := hmono.monotone hkle
    linarith
  have hk1 : 1 ≤ k' := Nat.succ_le_of_lt (lt_of_le_of_lt (Nat.zero_le j) hjk_lt)
  rcases le_or_gt k' K₀ with hk_le | hk_gt
  · exact Or.inl (Finset.mem_coe.mpr (Finset.mem_Icc.mpr ⟨hk1, hk_le⟩))
  · refine Or.inr ⟨hk_gt.le, ?_, ?_⟩
    · linarith [hpos j]
    · have hkpred_ge : K₀ ≤ k' - 1 := by omega
      have hj_le : j ≤ k' - 1 := by omega
      have hq0 : 0 < q := lt_trans zero_lt_one hq
      have hq1 : 0 < q - 1 := sub_pos.mpr hq
      have haj_le : a j ≤ a (k' - 1) := hmono.monotone hj_le
      have hstep_pred : q * a (k' - 1) ≤ a k' := by
        simpa only [Nat.sub_add_cancel hk1] using hstep (k' - 1) hkpred_ge
      have hqj_le : q * a j ≤ a k' :=
        (mul_le_mul_of_nonneg_left haj_le hq0.le).trans hstep_pred
      have hmul_sub : (q - 1) * a j ≤ c := by linarith
      have hmul_ak : (q - 1) * a k' ≤ q * c := by
        calc
          (q - 1) * a k' = (q - 1) * (a j + c) := by rw [← hsub, add_sub_cancel]
          _ = (q - 1) * a j + (q - 1) * c := by ring
          _ ≤ c + (q - 1) * c := by linarith
          _ = q * c := by ring
      exact ((le_div_iff₀ hq1).mpr (by linarith)).trans_eq (div_mul_eq_mul_div q (q - 1) c).symm

/-- **Zygmund's uniform difference finiteness (`StrictMono` + eventual lacunarity)**: if `1 < q`,
`StrictMono a`, `∀ k, 0 < a k`, and `∀ k ≥ K₀, q * a k ≤ a (k + 1)`, then for every `c ≥ 0`,
`{p : ℕ × ℕ | p.1 ≠ p.2 ∧ a p.1 - a p.2 = c}` is finite. -/
theorem finite_offDiag_sub_eq_of_strictMono_of_mul_le {a : ℕ → ℝ} {q c : ℝ} {K₀ : ℕ}
    (hq : 1 < q) (hmono : StrictMono a) (hpos : ∀ k, 0 < a k)
    (hstep : ∀ k ≥ K₀, q * a k ≤ a (k + 1)) (hc : 0 ≤ c) :
    {p : ℕ × ℕ | p.1 ≠ p.2 ∧ a p.1 - a p.2 = c}.Finite := by
  let P : Set (ℕ × ℕ) := {p : ℕ × ℕ | p.1 ≠ p.2 ∧ a p.1 - a p.2 = c}
  rcases eq_or_lt_of_le hc with rfl | hc_pos
  · have hemp : P = ∅ := by
      ext ⟨k, j⟩
      simp only [P, Set.mem_ofPred_eq, Set.mem_empty_iff_false, iff_false, not_and]
      intro hne hsub
      exact hne (hmono.injective (sub_eq_zero.mp hsub))
    change P.Finite
    rw [hemp]
    exact Set.finite_empty
  · have hinj : Set.InjOn Prod.fst P := by
      intro p₁ hp₁ p₂ hp₂ hfst
      have ha_eq : a p₁.2 = a p₂.2 := by linarith [hp₁.2, hp₂.2, congrArg a hfst]
      exact Prod.ext hfst (hmono.injective ha_eq)
    have hC : 1 ≤ q / (q - 1) := (one_le_div (sub_pos.mpr hq)).mpr (by linarith)
    have hLac : ∀ k ≥ K₀, 0 < a k ∧ q * a k ≤ a (k + 1) := fun k hk ↦ ⟨hpos k, hstep k hk⟩
    have hfin_union :
        ((Finset.Icc 1 K₀ : Set ℕ) ∪
          {k : ℕ | K₀ ≤ k ∧ c ≤ a k ∧ a k ≤ (q / (q - 1)) * c}).Finite :=
      (Finset.finite_toSet _).union
        (finite_setOf_ge_and_le_mul_le_of_mul_le hq hc_pos hC hLac)
    have hfin_img : (Prod.fst '' P).Finite :=
      hfin_union.subset (fst_image_offDiag_sub_eq_subset_of_strictMono hq hmono hpos hstep hc_pos)
    exact Set.Finite.of_finite_image hfin_img hinj

/-- **Zygmund's uniform difference lemma (`StrictMono` + eventual lacunarity)**: if `1 < q`,
`StrictMono a`, `∀ k, 0 < a k`, and `∀ k ≥ K₀, q * a k ≤ a (k + 1)`, then for every `c ≥ 0`,
`{p : ℕ × ℕ | p.1 ≠ p.2 ∧ a p.1 - a p.2 = c}` has cardinality at most
`K₀ + ⌊Real.log (q / (q - 1)) / Real.log q⌋₊ + 1`. -/
theorem ncard_offDiag_sub_eq_le_of_strictMono_of_mul_le {a : ℕ → ℝ} {q c : ℝ} {K₀ : ℕ}
    (hq : 1 < q) (hmono : StrictMono a) (hpos : ∀ k, 0 < a k)
    (hstep : ∀ k ≥ K₀, q * a k ≤ a (k + 1)) (hc : 0 ≤ c) :
    {p : ℕ × ℕ | p.1 ≠ p.2 ∧ a p.1 - a p.2 = c}.ncard ≤
      K₀ + ⌊Real.log (q / (q - 1)) / Real.log q⌋₊ + 1 := by
  let P : Set (ℕ × ℕ) := {p : ℕ × ℕ | p.1 ≠ p.2 ∧ a p.1 - a p.2 = c}
  rcases eq_or_lt_of_le hc with rfl | hc_pos
  · have hemp : P = ∅ := by
      ext ⟨k, j⟩
      simp only [P, Set.mem_ofPred_eq, Set.mem_empty_iff_false, iff_false, not_and]
      intro hne hsub
      exact hne (hmono.injective (sub_eq_zero.mp hsub))
    rw [show {p : ℕ × ℕ | p.1 ≠ p.2 ∧ a p.1 - a p.2 = 0} = P from rfl, hemp, Set.ncard_empty]
    exact Nat.zero_le _
  · have hinj : Set.InjOn Prod.fst P := by
      intro p₁ hp₁ p₂ hp₂ hfst
      have ha_eq : a p₁.2 = a p₂.2 := by linarith [hp₁.2, hp₂.2, congrArg a hfst]
      exact Prod.ext hfst (hmono.injective ha_eq)
    let U₀ : Set ℕ := (Finset.Icc 1 K₀ : Set ℕ)
    let U₁ : Set ℕ := {k : ℕ | K₀ ≤ k ∧ c ≤ a k ∧ a k ≤ (q / (q - 1)) * c}
    have hC : 1 ≤ q / (q - 1) := (one_le_div (sub_pos.mpr hq)).mpr (by linarith)
    have hLac : ∀ k ≥ K₀, 0 < a k ∧ q * a k ≤ a (k + 1) := fun k hk ↦ ⟨hpos k, hstep k hk⟩
    have hfin_U : (U₀ ∪ U₁).Finite :=
      (Finset.finite_toSet _).union (finite_setOf_ge_and_le_mul_le_of_mul_le hq hc_pos hC hLac)
    have hU₀ : U₀.ncard = K₀ := by
      rw [Set.ncard_coe_finset, Nat.card_Icc]
      omega
    have hU₁ : U₁.ncard ≤ ⌊Real.log (q / (q - 1)) / Real.log q⌋₊ + 1 :=
      ncard_setOf_ge_and_le_mul_le_of_mul_le hq hc_pos hC hLac
    have hf : ∀ p ∈ P, p.1 ∈ U₀ ∪ U₁ := fun p hp ↦
      fst_image_offDiag_sub_eq_subset_of_strictMono hq hmono hpos hstep hc_pos ⟨p, hp, rfl⟩
    calc
      P.ncard ≤ (U₀ ∪ U₁).ncard := Set.ncard_le_ncard_of_injOn Prod.fst hf hinj hfin_U
      _ ≤ U₀.ncard + U₁.ncard := Set.ncard_union_le U₀ U₁
      _ ≤ K₀ + (⌊Real.log (q / (q - 1)) / Real.log q⌋₊ + 1) := by omega
      _ = K₀ + ⌊Real.log (q / (q - 1)) / Real.log q⌋₊ + 1 := by omega

/-- Finite-subset Zygmund difference bound under `StrictMono` and eventual lacunarity: for any
`S : Finset ℕ` and `c ≥ 0`,
`#((S ×ˢ S).filter fun p ↦ p.1 ≠ p.2 ∧ a p.1 - a p.2 = c) ≤ K₀ + zygmundDiffBound q`. -/
theorem card_filter_offDiag_sub_eq_le_of_strictMono_of_mul_le {a : ℕ → ℝ} {q c : ℝ} {K₀ : ℕ}
    (hq : 1 < q) (hmono : StrictMono a) (hpos : ∀ k, 0 < a k)
    (hstep : ∀ k ≥ K₀, q * a k ≤ a (k + 1)) (hc : 0 ≤ c) (S : Finset ℕ) :
    #((S ×ˢ S).filter fun p ↦ p.1 ≠ p.2 ∧ a p.1 - a p.2 = c) ≤
      K₀ + ⌊Real.log (q / (q - 1)) / Real.log q⌋₊ + 1 := by
  let F : Finset (ℕ × ℕ) := (S ×ˢ S).filter fun p ↦ p.1 ≠ p.2 ∧ a p.1 - a p.2 = c
  have hsub : (F : Set (ℕ × ℕ)) ⊆ {p : ℕ × ℕ | p.1 ≠ p.2 ∧ a p.1 - a p.2 = c} := by
    intro p hp
    rw [Finset.mem_coe, Finset.mem_filter] at hp
    exact hp.2
  calc
    #F = (F : Set (ℕ × ℕ)).ncard := (Set.ncard_coe_finset _).symm
    _ ≤ {p : ℕ × ℕ | p.1 ≠ p.2 ∧ a p.1 - a p.2 = c}.ncard :=
      Set.ncard_le_ncard hsub (finite_offDiag_sub_eq_of_strictMono_of_mul_le hq hmono hpos hstep hc)
    _ ≤ K₀ + ⌊Real.log (q / (q - 1)) / Real.log q⌋₊ + 1 :=
      ncard_offDiag_sub_eq_le_of_strictMono_of_mul_le hq hmono hpos hstep hc

/-- **Global Zygmund uniform difference finiteness**: if `1 < q`, `∀ k, 0 < a k`, and
`∀ k, q * a k ≤ a (k + 1)`, then for every `c ≥ 0`,
`{p : ℕ × ℕ | p.1 ≠ p.2 ∧ a p.1 - a p.2 = c}` is finite. -/
theorem finite_offDiag_sub_eq_of_mul_le {a : ℕ → ℝ} {q c : ℝ}
    (hq : 1 < q) (hpos : ∀ k, 0 < a k) (hstep : ∀ k, q * a k ≤ a (k + 1)) (hc : 0 ≤ c) :
    {p : ℕ × ℕ | p.1 ≠ p.2 ∧ a p.1 - a p.2 = c}.Finite := by
  have ha : IsLacunarySeq a := isLacunarySeq_iff.mpr ⟨hpos, q, hq, hstep⟩
  exact finite_offDiag_sub_eq_of_strictMono_of_mul_le (K₀ := 0) hq ha.strictMono hpos
    (fun k _ ↦ hstep k) hc

/-- **Global Zygmund uniform difference lemma**: if `1 < q`, `∀ k, 0 < a k`, and
`∀ k, q * a k ≤ a (k + 1)`, then for every `c ≥ 0`,
`{p : ℕ × ℕ | p.1 ≠ p.2 ∧ a p.1 - a p.2 = c}` has cardinality at most
`⌊Real.log (q / (q - 1)) / Real.log q⌋₊ + 1` (`= Real.zygmundDiffBound q`), depending only on
`q`. -/
theorem ncard_offDiag_sub_eq_le_of_mul_le {a : ℕ → ℝ} {q c : ℝ}
    (hq : 1 < q) (hpos : ∀ k, 0 < a k) (hstep : ∀ k, q * a k ≤ a (k + 1)) (hc : 0 ≤ c) :
    {p : ℕ × ℕ | p.1 ≠ p.2 ∧ a p.1 - a p.2 = c}.ncard ≤
      ⌊Real.log (q / (q - 1)) / Real.log q⌋₊ + 1 := by
  have ha : IsLacunarySeq a := isLacunarySeq_iff.mpr ⟨hpos, q, hq, hstep⟩
  simpa only [zero_add] using
    ncard_offDiag_sub_eq_le_of_strictMono_of_mul_le (K₀ := 0) hq ha.strictMono hpos
      (fun k _ ↦ hstep k) hc

/-- **Global finite-subset Zygmund uniform difference bound**: if `1 < q`, `∀ k, 0 < a k`, and
`∀ k, q * a k ≤ a (k + 1)`, then for every `c ≥ 0` and every `S : Finset ℕ`,
`#((S ×ˢ S).filter fun p ↦ p.1 ≠ p.2 ∧ a p.1 - a p.2 = c) ≤
  ⌊Real.log (q / (q - 1)) / Real.log q⌋₊ + 1`. -/
theorem card_filter_offDiag_sub_eq_le_of_mul_le {a : ℕ → ℝ} {q c : ℝ}
    (hq : 1 < q) (hpos : ∀ k, 0 < a k) (hstep : ∀ k, q * a k ≤ a (k + 1))
    (hc : 0 ≤ c) (S : Finset ℕ) :
    #((S ×ˢ S).filter fun p ↦ p.1 ≠ p.2 ∧ a p.1 - a p.2 = c) ≤
      ⌊Real.log (q / (q - 1)) / Real.log q⌋₊ + 1 := by
  have ha : IsLacunarySeq a := isLacunarySeq_iff.mpr ⟨hpos, q, hq, hstep⟩
  simpa only [zero_add] using
    card_filter_offDiag_sub_eq_le_of_strictMono_of_mul_le (K₀ := 0) hq ha.strictMono hpos
      (fun k _ ↦ hstep k) hc S

/-- **`1`-indexed Zygmund difference finiteness (`StrictMonoOn` + eventual lacunarity)**: if
`1 < q`, `StrictMonoOn a (Set.Ici 1)`, `∀ k ≥ 1, 0 < a k`, and `∀ k ≥ K₀, q * a k ≤ a (k + 1)`
(`1 ≤ K₀`), then for every `c ≥ 0`,
`{p : ℕ × ℕ | 1 ≤ p.1 ∧ 1 ≤ p.2 ∧ p.1 ≠ p.2 ∧ a p.1 - a p.2 = c}` is finite. -/
theorem finite_offDiag_Ici_one_sub_eq_of_strictMonoOn_of_mul_le {a : ℕ → ℝ} {q c : ℝ} {K₀ : ℕ}
    (hq : 1 < q) (hK₀ : 1 ≤ K₀) (hmono : StrictMonoOn a (Set.Ici 1))
    (hpos : ∀ k ≥ 1, 0 < a k) (hstep : ∀ k ≥ K₀, q * a k ≤ a (k + 1)) (hc : 0 ≤ c) :
    {p : ℕ × ℕ | 1 ≤ p.1 ∧ 1 ≤ p.2 ∧ p.1 ≠ p.2 ∧ a p.1 - a p.2 = c}.Finite := by
  let b : ℕ → ℝ := fun k ↦ a (k + 1)
  have hb_mono : StrictMono b := fun i j hij ↦
    hmono (Nat.le_add_left 1 i) (Nat.le_add_left 1 j) (Nat.add_lt_add_right hij 1)
  have hb_pos : ∀ k, 0 < b k := fun k ↦ hpos (k + 1) (Nat.le_add_left 1 k)
  have hb_step : ∀ k ≥ K₀ - 1, q * b k ≤ b (k + 1) := fun k hk ↦
    hstep (k + 1) (by omega)
  have hfin_b : {p : ℕ × ℕ | p.1 ≠ p.2 ∧ b p.1 - b p.2 = c}.Finite :=
    finite_offDiag_sub_eq_of_strictMono_of_mul_le hq hb_mono hb_pos hb_step hc
  let f : ℕ × ℕ → ℕ × ℕ := fun p ↦ (p.1 + 1, p.2 + 1)
  have hsub : {p : ℕ × ℕ | 1 ≤ p.1 ∧ 1 ≤ p.2 ∧ p.1 ≠ p.2 ∧ a p.1 - a p.2 = c} ⊆
      f '' {p : ℕ × ℕ | p.1 ≠ p.2 ∧ b p.1 - b p.2 = c} := by
    rintro ⟨k, j⟩ ⟨hk1, hj1, hne, hdiff⟩
    refine ⟨(k - 1, j - 1), ⟨by omega, ?_⟩, ?_⟩
    · simp only [b, Nat.sub_add_cancel hk1, Nat.sub_add_cancel hj1, hdiff]
    · simp only [f, Nat.sub_add_cancel hk1, Nat.sub_add_cancel hj1]
  exact (hfin_b.image f).subset hsub

/-- **`1`-indexed Zygmund difference lemma (`StrictMonoOn` + eventual lacunarity)**: if `1 < q`,
`StrictMonoOn a (Set.Ici 1)`, `∀ k ≥ 1, 0 < a k`, and `∀ k ≥ K₀, q * a k ≤ a (k + 1)` (`1 ≤ K₀`),
then for every `c ≥ 0`, `{p : ℕ × ℕ | 1 ≤ p.1 ∧ 1 ≤ p.2 ∧ p.1 ≠ p.2 ∧ a p.1 - a p.2 = c}` has
cardinality at most `(K₀ - 1) + ⌊Real.log (q / (q - 1)) / Real.log q⌋₊ + 1`. -/
theorem ncard_offDiag_Ici_one_sub_eq_le_of_strictMonoOn_of_mul_le {a : ℕ → ℝ} {q c : ℝ} {K₀ : ℕ}
    (hq : 1 < q) (hK₀ : 1 ≤ K₀) (hmono : StrictMonoOn a (Set.Ici 1))
    (hpos : ∀ k ≥ 1, 0 < a k) (hstep : ∀ k ≥ K₀, q * a k ≤ a (k + 1)) (hc : 0 ≤ c) :
    {p : ℕ × ℕ | 1 ≤ p.1 ∧ 1 ≤ p.2 ∧ p.1 ≠ p.2 ∧ a p.1 - a p.2 = c}.ncard ≤
      (K₀ - 1) + ⌊Real.log (q / (q - 1)) / Real.log q⌋₊ + 1 := by
  let b : ℕ → ℝ := fun k ↦ a (k + 1)
  have hb_mono : StrictMono b := fun i j hij ↦
    hmono (Nat.le_add_left 1 i) (Nat.le_add_left 1 j) (Nat.add_lt_add_right hij 1)
  have hb_pos : ∀ k, 0 < b k := fun k ↦ hpos (k + 1) (Nat.le_add_left 1 k)
  have hb_step : ∀ k ≥ K₀ - 1, q * b k ≤ b (k + 1) := fun k hk ↦
    hstep (k + 1) (by omega)
  let Sb : Set (ℕ × ℕ) := {p : ℕ × ℕ | p.1 ≠ p.2 ∧ b p.1 - b p.2 = c}
  have hfin_b : Sb.Finite :=
    finite_offDiag_sub_eq_of_strictMono_of_mul_le hq hb_mono hb_pos hb_step hc
  let g : ℕ × ℕ → ℕ × ℕ := fun p ↦ (p.1 - 1, p.2 - 1)
  let Sa : Set (ℕ × ℕ) := {p : ℕ × ℕ | 1 ≤ p.1 ∧ 1 ≤ p.2 ∧ p.1 ≠ p.2 ∧ a p.1 - a p.2 = c}
  have hg_maps : ∀ p ∈ Sa, g p ∈ Sb := by
    rintro ⟨k, j⟩ ⟨hk1, hj1, hne, hdiff⟩
    refine ⟨by dsimp [g]; omega, ?_⟩
    simp only [g, b, Nat.sub_add_cancel hk1, Nat.sub_add_cancel hj1, hdiff]
  have hg_inj : Set.InjOn g Sa := by
    rintro ⟨k₁, j₁⟩ ⟨hk₁, hj₁, _⟩ ⟨k₂, j₂⟩ ⟨hk₂, hj₂, _⟩ hgeq
    simp only [g, Prod.mk.injEq] at hgeq
    exact Prod.ext (by omega) (by omega)
  calc
    Sa.ncard ≤ Sb.ncard := Set.ncard_le_ncard_of_injOn g hg_maps hg_inj hfin_b
    _ ≤ (K₀ - 1) + ⌊Real.log (q / (q - 1)) / Real.log q⌋₊ + 1 :=
      ncard_offDiag_sub_eq_le_of_strictMono_of_mul_le hq hb_mono hb_pos hb_step hc

/-- Finite-horizon `1`-indexed Zygmund bound under `StrictMonoOn a (Set.Ici 1)` and eventual
lacunarity from `K₀` (`1 ≤ K₀`). -/
theorem card_filter_Icc_one_offDiag_sub_eq_le_of_strictMonoOn_of_mul_le {a : ℕ → ℝ} {q c : ℝ}
    {K₀ : ℕ} (hq : 1 < q) (hK₀ : 1 ≤ K₀) (hmono : StrictMonoOn a (Set.Ici 1))
    (hpos : ∀ k ≥ 1, 0 < a k) (hstep : ∀ k ≥ K₀, q * a k ≤ a (k + 1)) (hc : 0 ≤ c) (N : ℕ) :
    #((Finset.Icc 1 N ×ˢ Finset.Icc 1 N).filter fun p ↦ p.1 ≠ p.2 ∧ a p.1 - a p.2 = c) ≤
      (K₀ - 1) + ⌊Real.log (q / (q - 1)) / Real.log q⌋₊ + 1 := by
  let F : Finset (ℕ × ℕ) :=
    (Finset.Icc 1 N ×ˢ Finset.Icc 1 N).filter fun p ↦ p.1 ≠ p.2 ∧ a p.1 - a p.2 = c
  let Sa : Set (ℕ × ℕ) := {p : ℕ × ℕ | 1 ≤ p.1 ∧ 1 ≤ p.2 ∧ p.1 ≠ p.2 ∧ a p.1 - a p.2 = c}
  have hsub : (F : Set (ℕ × ℕ)) ⊆ Sa := by
    rintro ⟨k, j⟩ hp
    rw [Finset.mem_coe, Finset.mem_filter, Finset.mem_product, Finset.mem_Icc, Finset.mem_Icc]
      at hp
    exact ⟨hp.1.1.1, hp.1.2.1, hp.2.1, hp.2.2⟩
  calc
    #F = (F : Set (ℕ × ℕ)).ncard := (Set.ncard_coe_finset _).symm
    _ ≤ Sa.ncard := Set.ncard_le_ncard hsub
      (finite_offDiag_Ici_one_sub_eq_of_strictMonoOn_of_mul_le hq hK₀ hmono hpos hstep hc)
    _ ≤ (K₀ - 1) + ⌊Real.log (q / (q - 1)) / Real.log q⌋₊ + 1 :=
      ncard_offDiag_Ici_one_sub_eq_le_of_strictMonoOn_of_mul_le hq hK₀ hmono hpos hstep hc

/-- **`1`-indexed Zygmund uniform difference finiteness**: if `1 < q`, `∀ k ≥ 1, 0 < a k`, and
`∀ k ≥ 1, q * a k ≤ a (k + 1)`, then for every `c ≥ 0`,
`{p : ℕ × ℕ | 1 ≤ p.1 ∧ 1 ≤ p.2 ∧ p.1 ≠ p.2 ∧ a p.1 - a p.2 = c}` is finite. -/
theorem finite_offDiag_Ici_one_sub_eq_of_mul_le {a : ℕ → ℝ} {q c : ℝ}
    (hq : 1 < q) (hpos : ∀ k ≥ 1, 0 < a k) (hstep : ∀ k ≥ 1, q * a k ≤ a (k + 1)) (hc : 0 ≤ c) :
    {p : ℕ × ℕ | 1 ≤ p.1 ∧ 1 ≤ p.2 ∧ p.1 ≠ p.2 ∧ a p.1 - a p.2 = c}.Finite :=
  finite_offDiag_Ici_one_sub_eq_of_strictMonoOn_of_mul_le hq le_rfl
    (strictMonoOn_Ici_of_pos_of_mul_le hq hpos hstep) hpos hstep hc

/-- **`1`-indexed Zygmund uniform difference lemma**: if `1 < q`, `∀ k ≥ 1, 0 < a k`, and
`∀ k ≥ 1, q * a k ≤ a (k + 1)`, then for every `c ≥ 0`,
`{p : ℕ × ℕ | 1 ≤ p.1 ∧ 1 ≤ p.2 ∧ p.1 ≠ p.2 ∧ a p.1 - a p.2 = c}` has cardinality at most
`⌊Real.log (q / (q - 1)) / Real.log q⌋₊ + 1`. -/
theorem ncard_offDiag_Ici_one_sub_eq_le_of_mul_le {a : ℕ → ℝ} {q c : ℝ}
    (hq : 1 < q) (hpos : ∀ k ≥ 1, 0 < a k) (hstep : ∀ k ≥ 1, q * a k ≤ a (k + 1)) (hc : 0 ≤ c) :
    {p : ℕ × ℕ | 1 ≤ p.1 ∧ 1 ≤ p.2 ∧ p.1 ≠ p.2 ∧ a p.1 - a p.2 = c}.ncard ≤
      ⌊Real.log (q / (q - 1)) / Real.log q⌋₊ + 1 := by
  simpa only [Nat.sub_self, zero_add] using
    ncard_offDiag_Ici_one_sub_eq_le_of_strictMonoOn_of_mul_le hq le_rfl
      (strictMonoOn_Ici_of_pos_of_mul_le hq hpos hstep) hpos hstep hc

/-- **`1`-indexed finite-horizon Zygmund uniform difference bound**: if `1 < q`,
`∀ k ≥ 1, 0 < a k`, and `∀ k ≥ 1, q * a k ≤ a (k + 1)`, then for every `c ≥ 0` and every `N : ℕ`,
`#((Finset.Icc 1 N ×ˢ Finset.Icc 1 N).filter fun p ↦ p.1 ≠ p.2 ∧ a p.1 - a p.2 = c) ≤
  ⌊Real.log (q / (q - 1)) / Real.log q⌋₊ + 1`. -/
theorem card_filter_Icc_one_offDiag_sub_eq_le_of_mul_le {a : ℕ → ℝ} {q c : ℝ}
    (hq : 1 < q) (hpos : ∀ k ≥ 1, 0 < a k) (hstep : ∀ k ≥ 1, q * a k ≤ a (k + 1))
    (hc : 0 ≤ c) (N : ℕ) :
    #((Finset.Icc 1 N ×ˢ Finset.Icc 1 N).filter fun p ↦ p.1 ≠ p.2 ∧ a p.1 - a p.2 = c) ≤
      ⌊Real.log (q / (q - 1)) / Real.log q⌋₊ + 1 := by
  simpa only [Nat.sub_self, zero_add] using
    card_filter_Icc_one_offDiag_sub_eq_le_of_strictMonoOn_of_mul_le hq le_rfl
      (strictMonoOn_Ici_of_pos_of_mul_le hq hpos hstep) hpos hstep hc N

/-- For a lacunary sequence `Real.IsLacunarySeq a` and any `c ≥ 0`, the off-diagonal difference
set `{p : ℕ × ℕ | p.1 ≠ p.2 ∧ a p.1 - a p.2 = c}` is finite. -/
theorem IsLacunarySeq.finite_offDiag_sub_eq {a : ℕ → ℝ} (ha : IsLacunarySeq a) {c : ℝ}
    (hc : 0 ≤ c) :
    {p : ℕ × ℕ | p.1 ≠ p.2 ∧ a p.1 - a p.2 = c}.Finite := by
  rcases isLacunarySeq_iff.mp ha with ⟨hpos, q, hq, hstep⟩
  exact finite_offDiag_sub_eq_of_mul_le hq hpos hstep hc

/-- For a lacunary sequence `Real.IsLacunarySeq a`, there exists a uniform bound `M : ℕ`
independent of `c` such that for every `c ≥ 0`, `{p : ℕ × ℕ | p.1 ≠ p.2 ∧ a p.1 - a p.2 = c}` is
finite and has cardinality at most `M`. -/
theorem IsLacunarySeq.exists_ncard_offDiag_sub_eq_le {a : ℕ → ℝ} (ha : IsLacunarySeq a) :
    ∃ M : ℕ, ∀ c : ℝ, 0 ≤ c →
      {p : ℕ × ℕ | p.1 ≠ p.2 ∧ a p.1 - a p.2 = c}.Finite ∧
        {p : ℕ × ℕ | p.1 ≠ p.2 ∧ a p.1 - a p.2 = c}.ncard ≤ M := by
  rcases isLacunarySeq_iff.mp ha with ⟨hpos, q, hq, hstep⟩
  refine ⟨zygmundDiffBound q, fun c hc ↦ ⟨?_, ?_⟩⟩
  · exact finite_offDiag_sub_eq_of_mul_le hq hpos hstep hc
  · rw [zygmundDiffBound_def]
    exact ncard_offDiag_sub_eq_le_of_mul_le hq hpos hstep hc

end ZygmundDifference

end Real

/-! ### Natural-number and integer-difference specializations -/

namespace Nat

section NatZygmundDifference

/-- **`1`-indexed integer-difference finiteness for lacunary natural sequences**: if `1 < q`,
`∀ k ≥ 1, 0 < m k`, and `∀ k ≥ 1, q * (m k : ℝ) ≤ (m (k + 1) : ℝ)`, then for every `c : ℤ` with
`0 ≤ c`, `{p : ℕ × ℕ | 1 ≤ p.1 ∧ 1 ≤ p.2 ∧ p.1 ≠ p.2 ∧ (m p.1 : ℤ) - (m p.2 : ℤ) = c}` is
finite. -/
theorem finite_offDiag_Ici_one_intCast_sub_eq_of_mul_le {m : ℕ → ℕ} {q : ℝ} {c : ℤ}
    (hq : 1 < q) (hpos : ∀ k ≥ 1, 0 < m k)
    (hstep : ∀ k ≥ 1, q * (m k : ℝ) ≤ (m (k + 1) : ℝ)) (hc : 0 ≤ c) :
    {p : ℕ × ℕ | 1 ≤ p.1 ∧ 1 ≤ p.2 ∧ p.1 ≠ p.2 ∧ (m p.1 : ℤ) - (m p.2 : ℤ) = c}.Finite := by
  have hfin := Real.finite_offDiag_Ici_one_sub_eq_of_mul_le (a := fun k ↦ (m k : ℝ))
    (c := (c : ℝ)) hq (fun k hk ↦ Nat.cast_pos.mpr (hpos k hk)) hstep
    (Int.cast_nonneg hc : (0 : ℝ) ≤ (c : ℝ))
  refine hfin.subset ?_
  rintro ⟨k, j⟩ ⟨hk1, hj1, hne, hdiff⟩
  refine ⟨hk1, hj1, hne, ?_⟩
  have heq : ((m k : ℤ) - (m j : ℤ) : ℝ) = (c : ℝ) := by exact_mod_cast hdiff
  simpa using heq

/-- **`1`-indexed integer-difference Zygmund bound for lacunary natural sequences**: if `1 < q`,
`∀ k ≥ 1, 0 < m k`, and `∀ k ≥ 1, q * (m k : ℝ) ≤ (m (k + 1) : ℝ)`, then for every `c : ℤ` with
`0 ≤ c`, `{p : ℕ × ℕ | 1 ≤ p.1 ∧ 1 ≤ p.2 ∧ p.1 ≠ p.2 ∧ (m p.1 : ℤ) - (m p.2 : ℤ) = c}` has
cardinality at most `⌊Real.log (q / (q - 1)) / Real.log q⌋₊ + 1`. -/
theorem ncard_offDiag_Ici_one_intCast_sub_eq_le_of_mul_le {m : ℕ → ℕ} {q : ℝ} {c : ℤ}
    (hq : 1 < q) (hpos : ∀ k ≥ 1, 0 < m k)
    (hstep : ∀ k ≥ 1, q * (m k : ℝ) ≤ (m (k + 1) : ℝ)) (hc : 0 ≤ c) :
    {p : ℕ × ℕ | 1 ≤ p.1 ∧ 1 ≤ p.2 ∧ p.1 ≠ p.2 ∧ (m p.1 : ℤ) - (m p.2 : ℤ) = c}.ncard ≤
      ⌊Real.log (q / (q - 1)) / Real.log q⌋₊ + 1 := by
  have hfin := Real.finite_offDiag_Ici_one_sub_eq_of_mul_le (a := fun k ↦ (m k : ℝ))
    (c := (c : ℝ)) hq (fun k hk ↦ Nat.cast_pos.mpr (hpos k hk)) hstep
    (Int.cast_nonneg hc : (0 : ℝ) ≤ (c : ℝ))
  have hle := Real.ncard_offDiag_Ici_one_sub_eq_le_of_mul_le (a := fun k ↦ (m k : ℝ))
    (c := (c : ℝ)) hq (fun k hk ↦ Nat.cast_pos.mpr (hpos k hk)) hstep
    (Int.cast_nonneg hc : (0 : ℝ) ≤ (c : ℝ))
  refine (Set.ncard_le_ncard ?_ hfin).trans hle
  rintro ⟨k, j⟩ ⟨hk1, hj1, hne, hdiff⟩
  refine ⟨hk1, hj1, hne, ?_⟩
  have heq : ((m k : ℤ) - (m j : ℤ) : ℝ) = (c : ℝ) := by exact_mod_cast hdiff
  simpa using heq

/-- **`1`-indexed finite-horizon integer-difference Zygmund bound for lacunary natural sequences**:
for every `c : ℤ` with `0 ≤ c` and every `N : ℕ`,
`#((Finset.Icc 1 N ×ˢ Finset.Icc 1 N).filter fun p ↦ p.1 ≠ p.2 ∧ (m p.1 : ℤ) - (m p.2 : ℤ) = c) ≤
  ⌊Real.log (q / (q - 1)) / Real.log q⌋₊ + 1`. -/
theorem card_filter_Icc_one_offDiag_intCast_sub_eq_le_of_mul_le {m : ℕ → ℕ} {q : ℝ} {c : ℤ}
    (hq : 1 < q) (hpos : ∀ k ≥ 1, 0 < m k)
    (hstep : ∀ k ≥ 1, q * (m k : ℝ) ≤ (m (k + 1) : ℝ)) (hc : 0 ≤ c) (N : ℕ) :
    #((Finset.Icc 1 N ×ˢ Finset.Icc 1 N).filter fun p ↦
        p.1 ≠ p.2 ∧ (m p.1 : ℤ) - (m p.2 : ℤ) = c) ≤
      ⌊Real.log (q / (q - 1)) / Real.log q⌋₊ + 1 := by
  let F : Finset (ℕ × ℕ) := (Finset.Icc 1 N ×ˢ Finset.Icc 1 N).filter fun p ↦
    p.1 ≠ p.2 ∧ (m p.1 : ℤ) - (m p.2 : ℤ) = c
  have hsub : (F : Set (ℕ × ℕ)) ⊆
      {p : ℕ × ℕ | 1 ≤ p.1 ∧ 1 ≤ p.2 ∧ p.1 ≠ p.2 ∧ (m p.1 : ℤ) - (m p.2 : ℤ) = c} := by
    rintro ⟨k, j⟩ hp
    rw [Finset.mem_coe, Finset.mem_filter, Finset.mem_product, Finset.mem_Icc, Finset.mem_Icc]
      at hp
    exact ⟨hp.1.1.1, hp.1.2.1, hp.2.1, hp.2.2⟩
  calc
    #F = (F : Set (ℕ × ℕ)).ncard := (Set.ncard_coe_finset _).symm
    _ ≤ {p : ℕ × ℕ | 1 ≤ p.1 ∧ 1 ≤ p.2 ∧ p.1 ≠ p.2 ∧ (m p.1 : ℤ) - (m p.2 : ℤ) = c}.ncard :=
      Set.ncard_le_ncard hsub
        (finite_offDiag_Ici_one_intCast_sub_eq_of_mul_le hq hpos hstep hc)
    _ ≤ ⌊Real.log (q / (q - 1)) / Real.log q⌋₊ + 1 :=
      ncard_offDiag_Ici_one_intCast_sub_eq_le_of_mul_le hq hpos hstep hc

/-- **`1`-indexed additive-equation finiteness for lacunary natural sequences**: for any `d : ℕ`,
`{p : ℕ × ℕ | 1 ≤ p.1 ∧ 1 ≤ p.2 ∧ p.1 ≠ p.2 ∧ m p.1 = m p.2 + d}` is finite. -/
theorem finite_offDiag_Ici_one_eq_add_of_mul_le {m : ℕ → ℕ} {q : ℝ} (d : ℕ)
    (hq : 1 < q) (hpos : ∀ k ≥ 1, 0 < m k)
    (hstep : ∀ k ≥ 1, q * (m k : ℝ) ≤ (m (k + 1) : ℝ)) :
    {p : ℕ × ℕ | 1 ≤ p.1 ∧ 1 ≤ p.2 ∧ p.1 ≠ p.2 ∧ m p.1 = m p.2 + d}.Finite := by
  have hfin := finite_offDiag_Ici_one_intCast_sub_eq_of_mul_le (m := m) (c := (d : ℤ))
    hq hpos hstep (Int.natCast_nonneg d)
  refine hfin.subset ?_
  rintro ⟨k, j⟩ ⟨hk1, hj1, hne, hadd⟩
  exact ⟨hk1, hj1, hne, by omega⟩

/-- **`1`-indexed additive-equation Zygmund bound for lacunary natural sequences**: for any
`d : ℕ`, `{p : ℕ × ℕ | 1 ≤ p.1 ∧ 1 ≤ p.2 ∧ p.1 ≠ p.2 ∧ m p.1 = m p.2 + d}` has cardinality at
most `⌊Real.log (q / (q - 1)) / Real.log q⌋₊ + 1`. -/
theorem ncard_offDiag_Ici_one_eq_add_le_of_mul_le {m : ℕ → ℕ} {q : ℝ} (d : ℕ)
    (hq : 1 < q) (hpos : ∀ k ≥ 1, 0 < m k)
    (hstep : ∀ k ≥ 1, q * (m k : ℝ) ≤ (m (k + 1) : ℝ)) :
    {p : ℕ × ℕ | 1 ≤ p.1 ∧ 1 ≤ p.2 ∧ p.1 ≠ p.2 ∧ m p.1 = m p.2 + d}.ncard ≤
      ⌊Real.log (q / (q - 1)) / Real.log q⌋₊ + 1 := by
  have hfin := finite_offDiag_Ici_one_intCast_sub_eq_of_mul_le (m := m) (c := (d : ℤ))
    hq hpos hstep (Int.natCast_nonneg d)
  have hle := ncard_offDiag_Ici_one_intCast_sub_eq_le_of_mul_le (m := m) (c := (d : ℤ))
    hq hpos hstep (Int.natCast_nonneg d)
  refine (Set.ncard_le_ncard ?_ hfin).trans hle
  rintro ⟨k, j⟩ ⟨hk1, hj1, hne, hadd⟩
  exact ⟨hk1, hj1, hne, by omega⟩

/-- **`1`-indexed finite-horizon additive-equation Zygmund bound for lacunary natural sequences**:
for any `d N : ℕ`,
`#((Finset.Icc 1 N ×ˢ Finset.Icc 1 N).filter fun p ↦ p.1 ≠ p.2 ∧ m p.1 = m p.2 + d) ≤
  ⌊Real.log (q / (q - 1)) / Real.log q⌋₊ + 1`. -/
theorem card_filter_Icc_one_offDiag_eq_add_le_of_mul_le {m : ℕ → ℕ} {q : ℝ} (d : ℕ)
    (hq : 1 < q) (hpos : ∀ k ≥ 1, 0 < m k)
    (hstep : ∀ k ≥ 1, q * (m k : ℝ) ≤ (m (k + 1) : ℝ)) (N : ℕ) :
    #((Finset.Icc 1 N ×ˢ Finset.Icc 1 N).filter fun p ↦ p.1 ≠ p.2 ∧ m p.1 = m p.2 + d) ≤
      ⌊Real.log (q / (q - 1)) / Real.log q⌋₊ + 1 := by
  have hle := card_filter_Icc_one_offDiag_intCast_sub_eq_le_of_mul_le (m := m) (c := (d : ℤ))
    hq hpos hstep (Int.natCast_nonneg d) N
  refine (Finset.card_le_card ?_).trans hle
  intro p hp
  rw [Finset.mem_filter] at hp ⊢
  exact ⟨hp.1, hp.2.1, by omega⟩

/-- **Integer-difference finiteness (`StrictMono` + eventual lacunarity)**: if `1 < q`,
`StrictMono m`, `∀ k, 0 < m k`, and `∀ k ≥ K₀, q * (m k : ℝ) ≤ (m (k + 1) : ℝ)`, then for every
`c : ℤ` with `0 ≤ c`, `{p : ℕ × ℕ | p.1 ≠ p.2 ∧ (m p.1 : ℤ) - (m p.2 : ℤ) = c}` is finite. -/
theorem finite_offDiag_intCast_sub_eq_of_strictMono_of_mul_le {m : ℕ → ℕ} {q : ℝ} {c : ℤ} {K₀ : ℕ}
    (hq : 1 < q) (hmono : StrictMono m) (hpos : ∀ k, 0 < m k)
    (hstep : ∀ k ≥ K₀, q * (m k : ℝ) ≤ (m (k + 1) : ℝ)) (hc : 0 ≤ c) :
    {p : ℕ × ℕ | p.1 ≠ p.2 ∧ (m p.1 : ℤ) - (m p.2 : ℤ) = c}.Finite := by
  have hfin := Real.finite_offDiag_sub_eq_of_strictMono_of_mul_le (a := fun k ↦ (m k : ℝ))
    (c := (c : ℝ)) hq (fun i j hij ↦ Nat.cast_lt.mpr (hmono hij))
    (fun k ↦ Nat.cast_pos.mpr (hpos k)) hstep (Int.cast_nonneg hc : (0 : ℝ) ≤ (c : ℝ))
  refine hfin.subset ?_
  rintro ⟨k, j⟩ ⟨hne, hdiff⟩
  refine ⟨hne, ?_⟩
  have heq : ((m k : ℤ) - (m j : ℤ) : ℝ) = (c : ℝ) := by exact_mod_cast hdiff
  simpa using heq

/-- **Integer-difference Zygmund bound (`StrictMono` + eventual lacunarity)**: if `1 < q`,
`StrictMono m`, `∀ k, 0 < m k`, and `∀ k ≥ K₀, q * (m k : ℝ) ≤ (m (k + 1) : ℝ)`, then for every
`c : ℤ` with `0 ≤ c`, `{p : ℕ × ℕ | p.1 ≠ p.2 ∧ (m p.1 : ℤ) - (m p.2 : ℤ) = c}` has cardinality at
most `K₀ + ⌊Real.log (q / (q - 1)) / Real.log q⌋₊ + 1`. -/
theorem ncard_offDiag_intCast_sub_eq_le_of_strictMono_of_mul_le {m : ℕ → ℕ} {q : ℝ} {c : ℤ} {K₀ : ℕ}
    (hq : 1 < q) (hmono : StrictMono m) (hpos : ∀ k, 0 < m k)
    (hstep : ∀ k ≥ K₀, q * (m k : ℝ) ≤ (m (k + 1) : ℝ)) (hc : 0 ≤ c) :
    {p : ℕ × ℕ | p.1 ≠ p.2 ∧ (m p.1 : ℤ) - (m p.2 : ℤ) = c}.ncard ≤
      K₀ + ⌊Real.log (q / (q - 1)) / Real.log q⌋₊ + 1 := by
  have hfin := Real.finite_offDiag_sub_eq_of_strictMono_of_mul_le (a := fun k ↦ (m k : ℝ))
    (c := (c : ℝ)) hq (fun i j hij ↦ Nat.cast_lt.mpr (hmono hij))
    (fun k ↦ Nat.cast_pos.mpr (hpos k)) hstep (Int.cast_nonneg hc : (0 : ℝ) ≤ (c : ℝ))
  have hle := Real.ncard_offDiag_sub_eq_le_of_strictMono_of_mul_le (a := fun k ↦ (m k : ℝ))
    (c := (c : ℝ)) hq (fun i j hij ↦ Nat.cast_lt.mpr (hmono hij))
    (fun k ↦ Nat.cast_pos.mpr (hpos k)) hstep (Int.cast_nonneg hc : (0 : ℝ) ≤ (c : ℝ))
  refine (Set.ncard_le_ncard ?_ hfin).trans hle
  rintro ⟨k, j⟩ ⟨hne, hdiff⟩
  refine ⟨hne, ?_⟩
  have heq : ((m k : ℤ) - (m j : ℤ) : ℝ) = (c : ℝ) := by exact_mod_cast hdiff
  simpa using heq

/-- **Finite-horizon integer-difference Zygmund bound (`StrictMono` + eventual lacunarity)**:
for any `S : Finset ℕ` and `0 ≤ c : ℤ`,
`#((S ×ˢ S).filter fun p ↦ p.1 ≠ p.2 ∧ (m p.1 : ℤ) - (m p.2 : ℤ) = c) ≤
  K₀ + ⌊Real.log (q / (q - 1)) / Real.log q⌋₊ + 1`. -/
theorem card_filter_offDiag_intCast_sub_eq_le_of_strictMono_of_mul_le {m : ℕ → ℕ} {q : ℝ} {c : ℤ}
    {K₀ : ℕ} (hq : 1 < q) (hmono : StrictMono m) (hpos : ∀ k, 0 < m k)
    (hstep : ∀ k ≥ K₀, q * (m k : ℝ) ≤ (m (k + 1) : ℝ)) (hc : 0 ≤ c) (S : Finset ℕ) :
    #((S ×ˢ S).filter fun p ↦ p.1 ≠ p.2 ∧ (m p.1 : ℤ) - (m p.2 : ℤ) = c) ≤
      K₀ + ⌊Real.log (q / (q - 1)) / Real.log q⌋₊ + 1 := by
  let F : Finset (ℕ × ℕ) :=
    (S ×ˢ S).filter fun p ↦ p.1 ≠ p.2 ∧ (m p.1 : ℤ) - (m p.2 : ℤ) = c
  have hsub : (F : Set (ℕ × ℕ)) ⊆
      {p : ℕ × ℕ | p.1 ≠ p.2 ∧ (m p.1 : ℤ) - (m p.2 : ℤ) = c} := by
    rintro ⟨k, j⟩ hp
    rw [Finset.mem_coe, Finset.mem_filter] at hp
    exact hp.2
  calc
    #F = (F : Set (ℕ × ℕ)).ncard := (Set.ncard_coe_finset _).symm
    _ ≤ {p : ℕ × ℕ | p.1 ≠ p.2 ∧ (m p.1 : ℤ) - (m p.2 : ℤ) = c}.ncard :=
      Set.ncard_le_ncard hsub
        (finite_offDiag_intCast_sub_eq_of_strictMono_of_mul_le hq hmono hpos hstep hc)
    _ ≤ K₀ + ⌊Real.log (q / (q - 1)) / Real.log q⌋₊ + 1 :=
      ncard_offDiag_intCast_sub_eq_le_of_strictMono_of_mul_le hq hmono hpos hstep hc

/-- **Additive-equation finiteness (`StrictMono` + eventual lacunarity)**: for any `d : ℕ`,
`{p : ℕ × ℕ | p.1 ≠ p.2 ∧ m p.1 = m p.2 + d}` is finite. -/
theorem finite_offDiag_eq_add_of_strictMono_of_mul_le {m : ℕ → ℕ} {q : ℝ} {K₀ : ℕ} (d : ℕ)
    (hq : 1 < q) (hmono : StrictMono m) (hpos : ∀ k, 0 < m k)
    (hstep : ∀ k ≥ K₀, q * (m k : ℝ) ≤ (m (k + 1) : ℝ)) :
    {p : ℕ × ℕ | p.1 ≠ p.2 ∧ m p.1 = m p.2 + d}.Finite := by
  have hfin := finite_offDiag_intCast_sub_eq_of_strictMono_of_mul_le (m := m) (c := (d : ℤ))
    hq hmono hpos hstep (Int.natCast_nonneg d)
  refine hfin.subset ?_
  rintro ⟨k, j⟩ ⟨hne, hadd⟩
  exact ⟨hne, by omega⟩

/-- **Additive-equation Zygmund bound (`StrictMono` + eventual lacunarity)**: for any `d : ℕ`,
`{p : ℕ × ℕ | p.1 ≠ p.2 ∧ m p.1 = m p.2 + d}` has cardinality at most
`K₀ + ⌊Real.log (q / (q - 1)) / Real.log q⌋₊ + 1`. -/
theorem ncard_offDiag_eq_add_le_of_strictMono_of_mul_le {m : ℕ → ℕ} {q : ℝ} {K₀ : ℕ} (d : ℕ)
    (hq : 1 < q) (hmono : StrictMono m) (hpos : ∀ k, 0 < m k)
    (hstep : ∀ k ≥ K₀, q * (m k : ℝ) ≤ (m (k + 1) : ℝ)) :
    {p : ℕ × ℕ | p.1 ≠ p.2 ∧ m p.1 = m p.2 + d}.ncard ≤
      K₀ + ⌊Real.log (q / (q - 1)) / Real.log q⌋₊ + 1 := by
  have hfin := finite_offDiag_intCast_sub_eq_of_strictMono_of_mul_le (m := m) (c := (d : ℤ))
    hq hmono hpos hstep (Int.natCast_nonneg d)
  have hle := ncard_offDiag_intCast_sub_eq_le_of_strictMono_of_mul_le (m := m) (c := (d : ℤ))
    hq hmono hpos hstep (Int.natCast_nonneg d)
  refine (Set.ncard_le_ncard ?_ hfin).trans hle
  rintro ⟨k, j⟩ ⟨hne, hadd⟩
  exact ⟨hne, by omega⟩

/-- **Finite-subset additive-equation Zygmund bound (`StrictMono` + eventual lacunarity)**: for any
`d : ℕ` and `S : Finset ℕ`,
`#((S ×ˢ S).filter fun p ↦ p.1 ≠ p.2 ∧ m p.1 = m p.2 + d) ≤
  K₀ + ⌊Real.log (q / (q - 1)) / Real.log q⌋₊ + 1`. -/
theorem card_filter_offDiag_eq_add_le_of_strictMono_of_mul_le {m : ℕ → ℕ} {q : ℝ} {K₀ : ℕ} (d : ℕ)
    (hq : 1 < q) (hmono : StrictMono m) (hpos : ∀ k, 0 < m k)
    (hstep : ∀ k ≥ K₀, q * (m k : ℝ) ≤ (m (k + 1) : ℝ)) (S : Finset ℕ) :
    #((S ×ˢ S).filter fun p ↦ p.1 ≠ p.2 ∧ m p.1 = m p.2 + d) ≤
      K₀ + ⌊Real.log (q / (q - 1)) / Real.log q⌋₊ + 1 := by
  have hle := card_filter_offDiag_intCast_sub_eq_le_of_strictMono_of_mul_le (m := m) (c := (d : ℤ))
    hq hmono hpos hstep (Int.natCast_nonneg d) S
  refine (Finset.card_le_card ?_).trans hle
  intro p hp
  rw [Finset.mem_filter] at hp ⊢
  exact ⟨hp.1, hp.2.1, by omega⟩

end NatZygmundDifference

/-! ### Active non-vacuity witness and arithmetic-progression sharpness -/

section ZygmundWitnesses

/-- **Active positive witness (`m k = 2 ^ k`, `q = 2`)**: for every `c : ℤ` with `0 ≤ c`,
the `1`-indexed difference fiber `{p : ℕ × ℕ | 1 ≤ p.1 ∧ 1 ≤ p.2 ∧ p.1 ≠ p.2 ∧
((2 ^ p.1 : ℕ) : ℤ) - ((2 ^ p.2 : ℕ) : ℤ) = c}` has cardinality at most `2`. -/
theorem ncard_offDiag_Ici_one_two_pow_intCast_sub_eq_le {c : ℤ} (hc : 0 ≤ c) :
    {p : ℕ × ℕ | 1 ≤ p.1 ∧ 1 ≤ p.2 ∧ p.1 ≠ p.2 ∧
      ((2 ^ p.1 : ℕ) : ℤ) - ((2 ^ p.2 : ℕ) : ℤ) = c}.ncard ≤ 2 := by
  have h := ncard_offDiag_Ici_one_intCast_sub_eq_le_of_mul_le (m := fun k ↦ 2 ^ k) (q := 2)
    one_lt_two (fun k _ ↦ pow_pos (by decide : 0 < 2) k)
    (fun k _ ↦ by push_cast; rw [pow_succ, mul_comm]) hc
  rwa [← Real.zygmundDiffBound_def, Real.zygmundDiffBound_two] at h

/-- **Exact realization for the dyadic witness (`m k = 2 ^ k`)**: for `c = 1`, the difference
fiber `{p : ℕ × ℕ | p.1 ≠ p.2 ∧ ((2 ^ p.1 : ℕ) : ℤ) - ((2 ^ p.2 : ℕ) : ℤ) = 1}` is the singleton
`{(1, 0)}` and has cardinality `1`. -/
theorem ncard_offDiag_two_pow_intCast_sub_eq_one :
    {p : ℕ × ℕ | p.1 ≠ p.2 ∧ ((2 ^ p.1 : ℕ) : ℤ) - ((2 ^ p.2 : ℕ) : ℤ) = 1}.ncard = 1 := by
  have hset :
      {p : ℕ × ℕ | p.1 ≠ p.2 ∧ ((2 ^ p.1 : ℕ) : ℤ) - ((2 ^ p.2 : ℕ) : ℤ) = 1} = {(1, 0)} := by
    ext ⟨k, j⟩
    simp only [Set.mem_ofPred_eq, Set.mem_singleton_iff, Prod.mk.injEq]
    constructor
    · rintro ⟨hne, hdiff⟩
      have hlt : j < k := by
        by_contra hge
        have hkle : k ≤ j := Nat.le_of_not_lt hge
        have hpow : (2 ^ k : ℤ) ≤ (2 ^ j : ℤ) := by
          exact_mod_cast Nat.pow_le_pow_right (by decide : 1 ≤ 2) hkle
        have hdiff' : (2 ^ k : ℤ) - (2 ^ j : ℤ) = 1 := by exact_mod_cast hdiff
        omega
      have hj0 : j = 0 := by
        by_contra hj_pos
        have hj1 : 1 ≤ j := Nat.pos_of_ne_zero hj_pos
        have hk2 : 2 ≤ k := by omega
        have heven1 : (2 : ℤ) ∣ (2 ^ k : ℤ) := by
          have : 2 ∣ 2 ^ k := dvd_pow_self 2 (by omega)
          exact_mod_cast this
        have heven2 : (2 : ℤ) ∣ (2 ^ j : ℤ) := by
          have : 2 ∣ 2 ^ j := dvd_pow_self 2 hj_pos
          exact_mod_cast this
        have heven_sub : (2 : ℤ) ∣ (2 ^ k : ℤ) - (2 ^ j : ℤ) := Int.dvd_sub heven1 heven2
        have hdiff' : (2 ^ k : ℤ) - (2 ^ j : ℤ) = 1 := by exact_mod_cast hdiff
        rw [hdiff'] at heven_sub
        omega
      subst hj0
      have hk_eq : 2 ^ k = 2 := by
        have hdiff' : (2 ^ k : ℤ) - 1 = 1 := by simpa using hdiff
        exact_mod_cast show (2 ^ k : ℤ) = 2 by omega
      have hk1 : k = 1 := by
        rcases lt_trichotomy k 1 with hlt1 | rfl | hgt1
        · have : k = 0 := by omega
          subst this; norm_num at hk_eq
        · rfl
        · have hge2 : 2 ^ 2 ≤ 2 ^ k := Nat.pow_le_pow_right (by decide : 1 ≤ 2) hgt1
          omega
      exact ⟨hk1, rfl⟩
    · rintro ⟨rfl, rfl⟩
      norm_num
  rw [hset, Set.ncard_singleton]

/-- **Sharpness counterexample identity (`m k = k`, ratio `q = 1`)**: for every `N : ℕ`, the
arithmetic progression `m k = k` has exactly `N` pairs `(k, j) ∈ Icc 1 (N + 1) × Icc 1 (N + 1)`
with `k ≠ j` and `(k : ℤ) - (j : ℤ) = 1`. -/
theorem card_filter_Icc_one_offDiag_id_intCast_sub_eq_one (N : ℕ) :
    #((Finset.Icc 1 (N + 1) ×ˢ Finset.Icc 1 (N + 1)).filter fun p ↦
        p.1 ≠ p.2 ∧ (p.1 : ℤ) - (p.2 : ℤ) = 1) = N := by
  let S : Finset (ℕ × ℕ) := (Finset.Icc 1 (N + 1) ×ˢ Finset.Icc 1 (N + 1)).filter fun p ↦
    p.1 ≠ p.2 ∧ (p.1 : ℤ) - (p.2 : ℤ) = 1
  have hS : S = (Finset.Icc 1 N).image (fun j ↦ (j + 1, j)) := by
    ext ⟨k, j⟩
    simp only [S, Finset.mem_filter, Finset.mem_product, Finset.mem_Icc, Finset.mem_image,
      Prod.mk.injEq]
    constructor
    · rintro ⟨⟨⟨hk1, hkN⟩, ⟨hj1, hjN⟩⟩, hne, hdiff⟩
      refine ⟨j, ⟨hj1, by omega⟩, by omega, rfl⟩
    · rintro ⟨i, ⟨hi1, hiN⟩, rfl, rfl⟩
      refine ⟨⟨⟨by omega, by omega⟩, ⟨hi1, by omega⟩⟩, by omega, ?_⟩
      push_cast
      ring
  change #S = N
  rw [hS, Finset.card_image_of_injective]
  · simp
  · intro i₁ i₂ h
    simp only [Prod.mk.injEq] at h
    exact h.2

/-- **Sharpness of `1 < q` in Zygmund's uniform difference lemma**: for the strictly increasing,
positive sequence `m k = k` (whose consecutive ratios satisfy `1 * (m k : ℝ) ≤ (m (k + 1) : ℝ)`
for `k ≥ 1`), no uniform constant `C : ℕ` bounds
`#((Finset.Icc 1 N ×ˢ Finset.Icc 1 N).filter fun p ↦ p.1 ≠ p.2 ∧ (p.1 : ℤ) - (p.2 : ℤ) = 1)`
across all `N : ℕ`. -/
theorem not_exists_bound_card_filter_Icc_one_offDiag_id_intCast_sub_eq_one :
    ¬ ∃ C : ℕ, ∀ N : ℕ,
      #((Finset.Icc 1 N ×ˢ Finset.Icc 1 N).filter fun p ↦
          p.1 ≠ p.2 ∧ (p.1 : ℤ) - (p.2 : ℤ) = 1) ≤ C := by
  rintro ⟨C, hC⟩
  have h := hC (C + 2)
  rw [show C + 2 = (C + 1) + 1 from rfl,
    card_filter_Icc_one_offDiag_id_intCast_sub_eq_one (C + 1)] at h
  omega

end ZygmundWitnesses

end Nat
