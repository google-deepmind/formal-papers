/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The PaperLib contributors
-/
module

public import PaperLib.Computability.CommunicationComplexity.BooleanFourier
public import PaperLib.Probability.Combinatorics.LittlewoodOfford

import Mathlib.Combinatorics.SetFamily.LYM

/-!
# Erdős's Chain-Free Sperner Theorem and Open-Interval Littlewood–Offord Bounds

This module develops Pascal-row LYM majorization for the sum `Nat.sumLargestChoose k n` of the `k`
largest binomial coefficients in row `n`, proves Erdős's `k`-chain-free generalization of Sperner's
theorem (`Finset.card_le_sumLargestChoose_of_not_exists_strictMono_chain`), and derives Erdős's
open-interval `k`-step Littlewood–Offord anti-concentration inequalities in `{±1}` Rademacher
(`CommunicationComplexity.boolSign`), `{0, 1}` Boolean, and ordered-prefix forms on
`ProbabilityTheory.uniformBoolCubeMeasure`.

## Main definitions

- `Nat.sumLargestChoose`: sum of the `k` largest binomial coefficients in row `n` of Pascal's
  triangle.

## Main results

- `Nat.sumLargestChoose_def`, `Nat.sumLargestChoose_zero_left`, `Nat.sumLargestChoose_one_left`,
  `Nat.sumLargestChoose_of_ge`, `Nat.sum_le_sumLargestChoose_of_sum_div_choose_le`,
  `Nat.sum_choose_le_sumLargestChoose`, `Nat.sup_sum_choose_eq_sumLargestChoose`,
  `Nat.sumLargestChoose_mono_left`, `Nat.monotone_sumLargestChoose_left`: definitional API,
  Pascal-row LYM majorization, extremal subset characterization, and monotonicity in `k`.
- `Finset.card_le_sumLargestChoose_of_not_exists_strictMono_chain`: Erdős's `k`-chain-free Sperner
  theorem bounding `𝒜.card` by `Nat.sumLargestChoose k (Fintype.card α)`.
- `ProbabilityTheory.ncard_boolCube_boolSignSum_mem_Ioo_le`,
  `ProbabilityTheory.uniformBoolCubeMeasure_real_boolSignSum_mem_Ioo_le`,
  `ProbabilityTheory.uniformBoolCubeMeasure_real_boolSum_mem_Ioo_le`,
  `ProbabilityTheory.uniformBoolCubeMeasure_real_boolSignSum_mem_Ioo_prefix_le`: Erdős's
  open-interval `k`-step Littlewood–Offord counting and probability bounds.

## References

- P. Erdős, *On a lemma of Littlewood and Offord*, Bull. Amer. Math. Soc. **51** (1945), 898–902,
  `doi:10.1090/s0002-9904-1945-08454-7`.
- D. J. Kleitman, *On a lemma of Littlewood and Offord on the distribution of certain sums*, Math.
  Z. **90** (1965), 251–259, `doi:10.1007/bf01158565`.
- D. J. Kleitman, *On a lemma of Littlewood and Offord on the distributions of linear
  combinations of vectors*, Adv. Math. **5** (1970), 155–157,
  `doi:10.1016/0001-8708(70)90038-1`.
- T. Tao and V. H. Vu, *Additive Combinatorics*, Cambridge University Press (2006),
  `doi:10.1017/cbo9780511755149`.
- N. Alon and J. H. Spencer, *The Probabilistic Method*, Wiley (2000),
  `doi:10.1002/0471722154`.
* Vojtěch Dvořák, Ohad Klein, *Probability Mass of Rademacher Sums Beyond One Standard
  Deviation*, arXiv:2104.10005 (2022) (source licensed under CC BY 4.0).

## Tags

Littlewood-Offord inequality, Sperner theorem, chain-free set family, LYM inequality,
Boolean hypercube, anti-concentration
-/

public section

namespace Nat

section SumLargestChoose

/-- Sum of the `k` largest binomial coefficients in row `n` of Pascal's triangle. -/
@[expose] def sumLargestChoose (k n : ℕ) : ℕ :=
  ∑ j ∈ Finset.range (min k (n + 1)), n.choose ((n + 1 - min k (n + 1)) / 2 + j)

/-- Definitional unfolding of `Nat.sumLargestChoose`. -/
theorem sumLargestChoose_def (k n : ℕ) :
    sumLargestChoose k n =
      ∑ j ∈ Finset.range (min k (n + 1)), n.choose ((n + 1 - min k (n + 1)) / 2 + j) := rfl

/-- Zero-term base case `Nat.sumLargestChoose 0 n = 0`. -/
@[simp, grind =]
theorem sumLargestChoose_zero_left (n : ℕ) : sumLargestChoose 0 n = 0 := by
  simp [sumLargestChoose_def]

/-- Single-term specialization `Nat.sumLargestChoose 1 n = n.choose (n / 2)`. -/
@[simp, grind =]
theorem sumLargestChoose_one_left (n : ℕ) :
    sumLargestChoose 1 n = n.choose (n / 2) := by
  rw [sumLargestChoose_def, min_eq_left (by omega)]
  simp

/-- When `n + 1 ≤ k`, the sum of the `k` largest binomial coefficients in row `n` is `2 ^ n`. -/
theorem sumLargestChoose_of_ge {k n : ℕ} (h : n + 1 ≤ k) : sumLargestChoose k n = 2 ^ n := by
  rw [sumLargestChoose_def, min_eq_right h, Nat.sub_self, Nat.zero_div]
  simp_rw [Nat.zero_add]
  exact sum_range_choose n

private lemma choose_mono_left_half {n a b : ℕ} (hab : a ≤ b) (hb : b ≤ n / 2) :
    n.choose a ≤ n.choose b := by
  induction b with
  | zero =>
    obtain rfl := Nat.eq_zero_of_le_zero hab
    rfl
  | succ b ih =>
    rcases eq_or_lt_of_le hab with rfl | hlt
    · rfl
    · exact (ih (Nat.lt_succ_iff.mp hlt) (Nat.le_of_succ_le hb)).trans
        (choose_le_succ_of_lt_half_left (Nat.lt_of_succ_le hb))

private lemma choose_le_choose_of_min_le {n a b : ℕ} (ha : a ≤ n) (hb : b ≤ n)
    (hmin : min a (n - a) ≤ min b (n - b)) : n.choose a ≤ n.choose b := by
  have hsymm (r : ℕ) (hr : r ≤ n) : n.choose (min r (n - r)) = n.choose r := by
    rcases le_total r (n - r) with h | h
    · exact congrArg n.choose (min_eq_left h)
    · rw [min_eq_right h, choose_symm hr]
  rw [← hsymm a ha, ← hsymm b hb]
  exact choose_mono_left_half hmin (by omega)

/-- Real LYM majorization inequality for Pascal's triangle: if `0 ≤ w i ≤ n.choose i` for all
`0 ≤ i ≤ n` and `∑ i, w i / n.choose i ≤ k`, then `∑ i, w i ≤ Nat.sumLargestChoose k n`. -/
theorem sum_le_sumLargestChoose_of_sum_div_choose_le {k n : ℕ} {w : ℕ → ℝ}
    (hw : ∀ i ∈ Finset.range (n + 1), 0 ≤ w i ∧ w i ≤ n.choose i)
    (hlym : ∑ i ∈ Finset.range (n + 1), w i / (n.choose i : ℝ) ≤ k) :
    ∑ i ∈ Finset.range (n + 1), w i ≤ sumLargestChoose k n := by
  -- Step 1: Handle the full-row regime `n + 1 ≤ k`.
  rcases le_or_gt (n + 1) k with hnk | hkn
  · rw [sumLargestChoose_of_ge hnk, ← sum_range_choose n, cast_sum]
    exact Finset.sum_le_sum fun i hi ↦ (hw i hi).2
  -- Step 2: Compare inner and outer terms against the threshold `M = n.choose lo`.
  · let lo := (n + 1 - k) / 2
    let I := Finset.Ico lo (lo + k)
    let M : ℝ := n.choose lo
    have hI_sub : I ⊆ Finset.range (n + 1) := fun i hi ↦ by
      obtain ⟨_, hi_lt⟩ := Finset.mem_Ico.mp hi
      exact Finset.mem_range.mpr (by omega)
    have hI_sum : (∑ i ∈ I, (n.choose i : ℝ)) = sumLargestChoose k n := by
      rw [sumLargestChoose_def, min_eq_left hkn.le, ← cast_sum,
        Finset.sum_Ico_eq_sum_range n.choose lo (lo + k), add_tsub_cancel_left]
    have h_in : ∀ i ∈ I, w i - (n.choose i : ℝ) ≤ (w i / (n.choose i : ℝ) - 1) * M :=
      fun i hi ↦ by
        have hi_le : i ≤ n := Finset.mem_range_succ_iff.mp (hI_sub hi)
        have hci : (0 : ℝ) < n.choose i := cast_pos.mpr (choose_pos hi_le)
        obtain ⟨hlo_le, hi_lt⟩ := Finset.mem_Ico.mp hi
        have hM_le : M ≤ n.choose i :=
          Nat.cast_le.mpr (choose_le_choose_of_min_le (by omega) hi_le (by omega))
        have heq : w i - (n.choose i : ℝ) = (w i / (n.choose i : ℝ) - 1) * n.choose i := by
          rw [sub_mul, div_mul_cancel₀ _ hci.ne', one_mul]
        exact heq ▸ mul_le_mul_of_nonpos_left hM_le
          (sub_nonpos.mpr ((div_le_one hci).mpr (hw i (hI_sub hi)).2))
    have h_out : ∀ i ∈ Finset.range (n + 1) \ I, w i ≤ (w i / (n.choose i : ℝ)) * M :=
      fun i hi ↦ by
        obtain ⟨hi_r, hi_nI⟩ := Finset.mem_sdiff.mp hi
        have hi_le : i ≤ n := Finset.mem_range_succ_iff.mp hi_r
        have hci : (0 : ℝ) < n.choose i := cast_pos.mpr (choose_pos hi_le)
        rw [Finset.mem_Ico] at hi_nI
        exact (div_mul_cancel₀ (w i) hci.ne').symm.trans_le (mul_le_mul_of_nonneg_left
          (Nat.cast_le.mpr (choose_le_choose_of_min_le hi_le (by omega) (by omega)))
          (div_nonneg (hw i hi_r).1 hci.le))
    -- Step 3: Sum inner and outer bounds and apply the LYM hypothesis.
    have hsum_in : ∑ i ∈ I, w i - ∑ i ∈ I, (n.choose i : ℝ) ≤
        (∑ i ∈ I, w i / (n.choose i : ℝ) - k) * M := by
      have hc : I.card = k := by simp [I]
      exact (Finset.sum_sub_distrib ..).symm.trans_le <| (Finset.sum_le_sum h_in).trans_eq <| by
        rw [← Finset.sum_mul, Finset.sum_sub_distrib, Finset.sum_const, hc, nsmul_one]
    have hsum_out : ∑ i ∈ Finset.range (n + 1) \ I, w i ≤
        (∑ i ∈ Finset.range (n + 1) \ I, w i / (n.choose i : ℝ)) * M :=
      (Finset.sum_le_sum h_out).trans_eq (Finset.sum_mul ..).symm
    have hsplit_w := Finset.sum_sdiff hI_sub (f := w)
    have hadd_M : (∑ i ∈ Finset.range (n + 1) \ I, w i / (n.choose i : ℝ)) * M +
        (∑ i ∈ I, w i / (n.choose i : ℝ) - k) * M =
          (∑ i ∈ Finset.range (n + 1), w i / (n.choose i : ℝ) - k) * M := by
      rw [← add_mul, ← add_sub_assoc, Finset.sum_sdiff hI_sub]
    linarith [mul_nonpos_of_nonpos_of_nonneg (sub_nonpos.mpr hlym) (cast_nonneg _ : 0 ≤ M)]

/-- Every `J ⊆ range (n + 1)` with `J.card ≤ k` satisfies
`∑ i ∈ J, n.choose i ≤ Nat.sumLargestChoose k n`. -/
theorem sum_choose_le_sumLargestChoose {J : Finset ℕ} {k n : ℕ}
    (hJ : J ⊆ Finset.range (n + 1)) (hcard : J.card ≤ k) :
    ∑ i ∈ J, n.choose i ≤ sumLargestChoose k n := by
  classical
  let w : ℕ → ℝ := fun i ↦ if i ∈ J then (n.choose i : ℝ) else 0
  have hw : ∀ i ∈ Finset.range (n + 1), 0 ≤ w i ∧ w i ≤ n.choose i := fun i _ ↦ by
    by_cases hiJ : i ∈ J <;> simp [w, hiJ]
  have hdiv : ∀ i ∈ Finset.range (n + 1),
      w i / (n.choose i : ℝ) = if i ∈ J then (1 : ℝ) else 0 := fun i hi ↦ by
    have hp : (0 : ℝ) < n.choose i := cast_pos.mpr (choose_pos (Finset.mem_range_succ_iff.mp hi))
    by_cases hiJ : i ∈ J <;> simp [w, hiJ, div_self hp.ne']
  have hlym : ∑ i ∈ Finset.range (n + 1), w i / (n.choose i : ℝ) ≤ k := by
    rw [Finset.sum_congr rfl hdiv, Finset.sum_boole, Finset.filter_mem_eq_inter,
      Finset.inter_eq_right.mpr hJ]
    exact_mod_cast hcard
  simpa only [w, ← Finset.sum_filter, Finset.filter_mem_eq_inter, Finset.inter_eq_right.mpr hJ,
    ← cast_sum, cast_le] using sum_le_sumLargestChoose_of_sum_div_choose_le hw hlym

/-- Extremal characterization of `Nat.sumLargestChoose k n` over subsets of `range (n + 1)` of
cardinality at most `k`. -/
theorem sup_sum_choose_eq_sumLargestChoose (k n : ℕ) :
    ((Finset.range (n + 1)).powerset.filter (fun J ↦ J.card ≤ k)).sup
        (fun J ↦ ∑ i ∈ J, n.choose i) = sumLargestChoose k n := by
  refine le_antisymm (Finset.sup_le fun J hJ ↦ sum_choose_le_sumLargestChoose
      (Finset.mem_powerset.mp (Finset.mem_filter.mp hJ).1) (Finset.mem_filter.mp hJ).2) ?_
  let m := min k (n + 1)
  let lo := (n + 1 - m) / 2
  have hmem : Finset.Ico lo (lo + m) ∈
      (Finset.range (n + 1)).powerset.filter (fun J ↦ J.card ≤ k) :=
    Finset.mem_filter.mpr ⟨Finset.mem_powerset.mpr fun i hi ↦ by
      obtain ⟨_, hi_lt⟩ := Finset.mem_Ico.mp hi
      exact Finset.mem_range.mpr (by omega), by simp [m]⟩
  have hsum : ∑ i ∈ Finset.Ico lo (lo + m), n.choose i = sumLargestChoose k n := by
    rw [sumLargestChoose_def, Finset.sum_Ico_eq_sum_range n.choose lo (lo + m),
      add_tsub_cancel_left]
  exact hsum ▸ Finset.le_sup (f := fun J ↦ ∑ i ∈ J, n.choose i) hmem

/-- `Nat.sumLargestChoose k n` is monotone in `k`. -/
theorem sumLargestChoose_mono_left {k₁ k₂ : ℕ} (h : k₁ ≤ k₂) (n : ℕ) :
    sumLargestChoose k₁ n ≤ sumLargestChoose k₂ n := by
  rw [← sup_sum_choose_eq_sumLargestChoose k₁ n, ← sup_sum_choose_eq_sumLargestChoose k₂ n]
  exact Finset.sup_mono fun J hJ ↦
    Finset.mem_filter.mpr ⟨(Finset.mem_filter.mp hJ).1, (Finset.mem_filter.mp hJ).2.trans h⟩

/-- `k ↦ Nat.sumLargestChoose k n` is monotone for every fixed `n`. -/
theorem monotone_sumLargestChoose_left (n : ℕ) : Monotone fun k ↦ sumLargestChoose k n :=
  fun _ _ h ↦ sumLargestChoose_mono_left h n

end SumLargestChoose

end Nat

namespace Finset

open scoped FinsetFamily

section ChainSperner

private def HasChainTo {α : Type*} (𝒜 : Finset (Finset α)) (A : Finset α) (m : ℕ) : Prop :=
  ∃ c : Fin (m + 1) → Finset α, StrictMono c ∧ (∀ i, c i ∈ 𝒜) ∧ c (Fin.last m) = A

private lemma lt_of_hasChainTo {α : Type*} {𝒜 : Finset (Finset α)} {A : Finset α} {m k : ℕ}
    (hchain : ¬ ∃ c : Fin (k + 1) → Finset α, StrictMono c ∧ ∀ i, c i ∈ 𝒜)
    (hm : HasChainTo 𝒜 A m) : m < k := by
  by_contra hge
  obtain ⟨c, hc, hc𝒜, _⟩ := hm
  exact hchain ⟨fun i ↦ c (Fin.castLE (by omega) i),
    fun i j hij ↦ hc (by simpa using hij), fun i ↦ hc𝒜 _⟩

private lemma hasChainTo_succ_of_ssubset {α : Type*} {𝒜 : Finset (Finset α)} {A B : Finset α}
    {m : ℕ} (hm : HasChainTo 𝒜 A m) (hB : B ∈ 𝒜) (hAB : A ⊂ B) :
    HasChainTo 𝒜 B (m + 1) := by
  obtain ⟨c, hc, hc𝒜, hlast⟩ := hm
  refine ⟨Fin.snoc c B, fun i j hij ↦ ?_,
    fun i ↦ Fin.lastCases (by simpa using hB) (fun i₀ ↦ by simpa using hc𝒜 i₀) i, by simp⟩
  refine Fin.lastCases ?_ (fun j₀ ↦ ?_) j hij
  · intro hij'
    refine Fin.lastCases (fun hlt ↦ (lt_irrefl _ hlt).elim) (fun i₀ _ ↦ ?_) i hij'
    rw [Fin.snoc_castSucc, Fin.snoc_last]
    exact (hc.monotone (Fin.le_last i₀)).trans_lt (hlast.symm ▸ hAB)
  · intro hij'
    refine Fin.lastCases (fun hlt ↦ absurd hlt (not_lt_of_ge (Fin.le_last _))) (fun i₀ hij₀ ↦ ?_)
      i hij'
    rw [Fin.snoc_castSucc, Fin.snoc_castSucc]
    exact hc (Fin.castSucc_lt_castSucc_iff.mp hij₀)

/-- **Erdős's `k`-chain-free Sperner theorem**: if a family `𝒜 : Finset (Finset α)` over a finite
ground type `α` contains no strictly increasing chain `c 0 ⊂ c 1 ⊂ ⋯ ⊂ c k` of `k + 1` subsets,
then `𝒜.card ≤ Nat.sumLargestChoose k (Fintype.card α)`. -/
theorem card_le_sumLargestChoose_of_not_exists_strictMono_chain {α : Type*} [Fintype α]
    {𝒜 : Finset (Finset α)} {k : ℕ}
    (hchain : ¬ ∃ c : Fin (k + 1) → Finset α, StrictMono c ∧ ∀ i, c i ∈ 𝒜) :
    𝒜.card ≤ Nat.sumLargestChoose k (Fintype.card α) := by
  classical
  let n := Fintype.card α
  -- Step 1: Handle `k = 0` and grade `𝒜` by maximal chain length `rk A < k`.
  rcases Nat.eq_zero_or_pos k with rfl | hk
  · have h𝒜 : 𝒜 = ∅ := eq_empty_iff_forall_notMem.mpr fun A hA ↦
      hchain ⟨fun _ ↦ A, fun i j hij ↦ by omega, fun _ ↦ hA⟩
    simp [h𝒜]
  · let valid (A : Finset α) : Finset ℕ := (range k).filter (HasChainTo 𝒜 A)
    have hne {A : Finset α} (hA : A ∈ 𝒜) : (valid A).Nonempty :=
      ⟨0, mem_filter.mpr ⟨mem_range.mpr hk, ⟨fun _ ↦ A, fun _ _ h ↦ by omega, fun _ ↦ hA, rfl⟩⟩⟩
    let rk (A : Finset α) : ℕ := if hA : A ∈ 𝒜 then (valid A).max' (hne hA) else 0
    have hrk_mem {A : Finset α} (hA : A ∈ 𝒜) : rk A ∈ valid A := by
      simp only [rk, hA, ↓reduceDIte]
      exact max'_mem _ _
    have hrk_ssub {A B : Finset α} (hA : A ∈ 𝒜) (hB : B ∈ 𝒜) (hAB : A ⊂ B) :
        rk A + 1 ≤ rk B := by
      have hBc := hasChainTo_succ_of_ssubset (mem_filter.mp (hrk_mem hA)).2 hB hAB
      simp only [rk, hB, ↓reduceDIte]
      exact le_max' _ _ (mem_filter.mpr ⟨mem_range.mpr (lt_of_hasChainTo hchain hBc), hBc⟩)
    -- Step 2: Partition into `k` antichains and sum the LYM inequality across fibers.
    let layer (m : ℕ) : Finset (Finset α) := 𝒜.filter (fun A ↦ rk A = m)
    have hanti (m : ℕ) : IsAntichain (· ⊆ ·) (layer m : Set (Finset α)) :=
      fun A hA B hB hne' hAB ↦ by
        obtain ⟨hA𝒜, hrkA⟩ := mem_filter.mp hA
        obtain ⟨hB𝒜, hrkB⟩ := mem_filter.mp hB
        have hstep := hrk_ssub hA𝒜 hB𝒜 (ssubset_of_subset_of_ne hAB hne')
        omega
    have hslice (r : ℕ) : ∑ m ∈ range k, (((layer m) # r).card : ℝ) = (𝒜 # r).card := by
      have hp : (𝒜 # r).card = ∑ m ∈ range k, ((𝒜 # r).filter (fun A ↦ rk A = m)).card :=
        card_eq_sum_card_fiberwise fun A hA ↦ (mem_filter.mp (hrk_mem (mem_slice.mp hA).1)).1
      have hc : ∀ m ∈ range k, ((layer m) # r) = (𝒜 # r).filter (fun A ↦ rk A = m) :=
        fun m _ ↦ by
          ext A
          simp only [layer, mem_slice, mem_filter]
          tauto
      exact_mod_cast (sum_congr rfl fun m hm ↦ congrArg card (hc m hm)).trans hp.symm
    have hlym : ∑ r ∈ range (n + 1), ((𝒜 # r).card : ℝ) / n.choose r ≤ k := by
      calc ∑ r ∈ range (n + 1), ((𝒜 # r).card : ℝ) / n.choose r
        _ = ∑ m ∈ range k, ∑ r ∈ range (n + 1), (((layer m) # r).card : ℝ) / n.choose r := by
          rw [← sum_comm]
          refine sum_congr rfl fun r _ ↦ by rw [← sum_div, hslice r]
        _ ≤ ∑ _ ∈ range k, (1 : ℝ) :=
          sum_le_sum fun m _ ↦ lubell_yamamoto_meshalkin_inequality_sum_card_div_choose (hanti m)
        _ = k := by simp
    -- Step 3: Apply Pascal-row LYM majorization across cardinality slices.
    have hw : ∀ r ∈ range (n + 1),
        0 ≤ ((𝒜 # r).card : ℝ) ∧ ((𝒜 # r).card : ℝ) ≤ n.choose r := fun r _ ↦
      ⟨Nat.cast_nonneg _, by exact_mod_cast (sized_slice (𝒜 := 𝒜) (r := r)).card_le⟩
    have hmaj := Nat.sum_le_sumLargestChoose_of_sum_div_choose_le hw hlym
    have htot : ∑ r ∈ range (n + 1), (𝒜 # r).card = 𝒜.card :=
      (sum_congr rfl fun r _ ↦ by congr 1).trans
        (card_eq_sum_card_fiberwise (fun A _ ↦ mem_range_succ_iff.mpr A.card_le_univ)).symm
    rw [← Nat.cast_sum, htot] at hmaj
    exact_mod_cast hmaj

end ChainSperner

end Finset

namespace ProbabilityTheory

open CommunicationComplexity

section ChainLittlewoodOfford

private lemma boolSignSum_sub_of_subset {ι : Type*} [Fintype ι] [DecidableEq ι] {T : Finset ι}
    {w : ι → ℝ} {x₁ x₂ : ι → Bool} (hout : ∀ i, i ∉ T → x₁ i = x₂ i)
    (hsub : Finset.univ.filter (fun j : T ↦ if 0 ≤ w j.val then !x₁ j.val else x₁ j.val) ⊆
      Finset.univ.filter (fun j : T ↦ if 0 ≤ w j.val then !x₂ j.val else x₂ j.val)) :
    (∑ i, w i * boolSign (x₂ i)) - (∑ i, w i * boolSign (x₁ i)) =
      2 * ∑ j ∈ Finset.univ.filter (fun j : T ↦ if 0 ≤ w j.val then !x₂ j.val else x₂ j.val) \
        Finset.univ.filter (fun j : T ↦ if 0 ≤
            w j.val then !x₁ j.val else x₁ j.val), |w j.val| := by
  let A := Finset.univ.filter (fun j : T ↦ if 0 ≤ w j.val then !x₁ j.val else x₁ j.val)
  let B := Finset.univ.filter (fun j : T ↦ if 0 ≤ w j.val then !x₂ j.val else x₂ j.val)
  change _ = 2 * ∑ j ∈ B \ A, |w j.val|
  have hdiff : (∑ i, w i * boolSign (x₂ i)) - (∑ i, w i * boolSign (x₁ i)) =
      ∑ j : T, (w j.val * boolSign (x₂ j.val) - w j.val * boolSign (x₁ j.val)) := by
    rw [← Finset.sum_sub_distrib, ← Finset.sum_filter_add_sum_filter_not Finset.univ (· ∈ T)]
    have h0 : ∑ i ∈ Finset.univ.filter (· ∉ T),
        (w i * boolSign (x₂ i) - w i * boolSign (x₁ i)) = 0 :=
      Finset.sum_eq_zero fun i hi ↦ by rw [hout i (Finset.mem_filter.mp hi).2, sub_self]
    rw [h0, add_zero, Finset.filter_mem_eq_inter, Finset.univ_inter, ← Finset.sum_coe_sort T]
  rw [hdiff, Finset.mul_sum]
  have hterm (j : T) : w j.val * boolSign (x₂ j.val) - w j.val * boolSign (x₁ j.val) =
      if j ∈ B \ A then 2 * |w j.val| else 0 := by
    have hjAB : j ∈ A → j ∈ B := fun h ↦ hsub h
    by_cases hnn : 0 ≤ w j.val
    · have hjA : j ∈ A ↔ x₁ j.val = false := by simp [A, hnn]
      have hjB : j ∈ B ↔ x₂ j.val = false := by simp [B, hnn]
      cases hx₁ : x₁ j.val <;> cases hx₂ : x₂ j.val
      · simp [hjA, hjB, hx₁, hx₂]
      · exact absurd (hjAB (hjA.mpr hx₁)) (by simp [hjB, hx₂])
      · simp only [hjA, hjB, hx₁, hx₂, Finset.mem_sdiff, Bool.true_eq_false, not_false_eq_true,
          and_self, ↓reduceIte, boolSign_false, boolSign_true, abs_of_nonneg hnn]
        ring
      · simp [hjA, hjB, hx₁, hx₂]
    · have hjA : j ∈ A ↔ x₁ j.val = true := by simp [A, hnn]
      have hjB : j ∈ B ↔ x₂ j.val = true := by simp [B, hnn]
      cases hx₁ : x₁ j.val <;> cases hx₂ : x₂ j.val
      · simp [hjA, hjB, hx₁, hx₂]
      · simp only [hjA, hjB, hx₁, hx₂, Finset.mem_sdiff, Bool.false_eq_true, not_false_eq_true,
          and_self, ↓reduceIte, boolSign_true, boolSign_false, abs_of_neg (not_le.mp hnn)]
        ring
      · exact absurd (hjAB (hjA.mpr hx₁)) (by simp [hjB, hx₂])
      · simp [hjA, hjB, hx₁, hx₂]
  simp_rw [hterm, ← Finset.sum_filter]
  congr 1
  ext j
  simp

private lemma le_card_sdiff_of_strictMono {β : Type*} [DecidableEq β] {k : ℕ}
    {c : Fin (k + 1) → Finset β} (hc : StrictMono c) (m : Fin (k + 1)) :
    (m : ℕ) ≤ (c m \ c 0).card := by
  induction m using Fin.induction with
  | zero => exact Nat.zero_le _
  | succ i ih =>
    have hss := hc i.castSucc_lt_succ
    obtain ⟨a, ha₁, ha₀⟩ := (Finset.ssubset_iff_of_subset hss.subset).mp hss
    have hsub : insert a (c i.castSucc \ c 0) ⊆ c i.succ \ c 0 := fun x hx ↦ by
      rcases Finset.mem_insert.mp hx with rfl | hx'
      · exact Finset.mem_sdiff.mpr ⟨ha₁, fun h0 ↦ ha₀ (hc.monotone (Fin.zero_le _) h0)⟩
      · exact Finset.mem_sdiff.mpr ⟨hss.subset (Finset.mem_sdiff.mp hx').1,
          (Finset.mem_sdiff.mp hx').2⟩
    have hc' := Finset.card_le_card hsub
    rw [Finset.card_insert_of_notMem fun h ↦ ha₀ (Finset.mem_sdiff.mp h).1] at hc'
    exact Fin.val_succ i ▸ (Nat.add_le_add_right ih 1).trans hc'

/-- Counting form of Erdős's `k`-step Littlewood–Offord inequality on `ι → Bool` using
`CommunicationComplexity.boolSign`. -/
theorem ncard_boolCube_boolSignSum_mem_Ioo_le {ι : Type*} [Fintype ι]
    (T : Finset ι) {w : ι → ℝ} {k : ℕ} {α : ℝ}
    (hsum : ∀ K ⊆ T, K.card = k → α ≤ ∑ i ∈ K, |w i|) (c : ℝ) :
    {x : ι → Bool | (∑ i, w i * boolSign (x i)) ∈ Set.Ioo (c - α) (c + α)}.ncard ≤
      2 ^ (Fintype.card ι - T.card) * Nat.sumLargestChoose k T.card := by
  classical
  -- Step 1: Partition the event along outside coordinates `Tᶜ` and map each fiber into `𝒫(T)`.
  let E := Finset.univ.filter fun x : ι → Bool ↦
    (∑ i, w i * boolSign (x i)) ∈ Set.Ioo (c - α) (c + α)
  have hEc : {x : ι → Bool | (∑ i, w i * boolSign (x i)) ∈ Set.Ioo (c - α) (c + α)}.ncard =
      E.card := by
    rw [← Set.ncard_coe_finset]
    congr 1
    ext x
    simp [E]
  rw [hEc]
  let outside : (ι → Bool) → ({j : ι // j ∉ T} → Bool) := fun x j ↦ x j.val
  let toSubset : (ι → Bool) → Finset T :=
    fun x ↦ Finset.univ.filter fun j : T ↦ if 0 ≤ w j.val then !x j.val else x j.val
  -- Step 2: Show each fiber image is `(k + 1)`-chain-free and bounded by Erdős's theorem.
  have hfiber (y : {j : ι // j ∉ T} → Bool) :
      (E.filter fun x ↦ outside x = y).card ≤ Nat.sumLargestChoose k T.card := by
    let Ey := E.filter fun x ↦ outside x = y
    have hinj : Set.InjOn toSubset (Ey : Set (ι → Bool)) := fun x₁ hx₁ x₂ hx₂ hEq ↦ by
      ext j
      by_cases hj : j ∈ T
      · have hm := Finset.ext_iff.mp hEq ⟨j, hj⟩
        simp only [toSubset, Finset.mem_filter, Finset.mem_univ, true_and] at hm
        split_ifs at hm <;> (cases hx₁ : x₁ j <;> cases hx₂ : x₂ j <;> simp_all)
      · exact congrFun
          ((Finset.mem_filter.mp hx₁).2.trans (Finset.mem_filter.mp hx₂).2.symm) ⟨j, hj⟩
    have hno : ¬ ∃ ch : Fin (k + 1) → Finset T, StrictMono ch ∧ ∀ m, ch m ∈ Ey.image toSubset := by
      rintro ⟨ch, hmono, hmem⟩
      obtain ⟨x₀, hx₀Ey, hx₀eq⟩ := Finset.mem_image.mp (hmem 0)
      obtain ⟨x₁, hx₁Ey, hx₁eq⟩ := Finset.mem_image.mp (hmem (Fin.last k))
      obtain ⟨hx₀E, hx₀out⟩ := Finset.mem_filter.mp hx₀Ey
      obtain ⟨hx₁E, hx₁out⟩ := Finset.mem_filter.mp hx₁Ey
      have hdiff := boolSignSum_sub_of_subset
        (fun i hi ↦ congrFun (hx₀out.trans hx₁out.symm) ⟨i, hi⟩)
        (hx₀eq.symm ▸ hx₁eq.symm ▸ hmono.monotone (Fin.zero_le _))
      let D : Finset ι := (ch (Fin.last k) \ ch 0).map ⟨Subtype.val, Subtype.val_injective⟩
      have hDT : D ⊆ T := fun i hi ↦ by
        obtain ⟨j, _, rfl⟩ := Finset.mem_map.mp hi
        exact j.property
      obtain ⟨K, hKD, hKc⟩ := Finset.exists_subset_card_eq
        (show k ≤ D.card by simpa [D] using le_card_sdiff_of_strictMono hmono (Fin.last k))
      have hge : α ≤ ∑ j ∈ toSubset x₁ \ toSubset x₀, |w j.val| :=
        (hsum K (hKD.trans hDT) hKc).trans <|
          (Finset.sum_le_sum_of_subset_of_nonneg hKD fun _ _ _ ↦ abs_nonneg _).trans_eq
            (by simp [D, hx₀eq, hx₁eq])
      have hx₀I := Set.mem_Ioo.mp (Finset.mem_filter.mp hx₀E).2
      have hx₁I := Set.mem_Ioo.mp (Finset.mem_filter.mp hx₁E).2
      linarith
    rw [← Finset.card_image_of_injOn hinj]
    simpa [Fintype.card_coe] using
      Finset.card_le_sumLargestChoose_of_not_exists_strictMono_chain hno
  -- Step 3: Sum fiber bounds over all `2 ^ (|ι| - |T|)` outer assignments.
  calc E.card
    _ = ∑ y : {j : ι // j ∉ T} → Bool, (E.filter fun x ↦ outside x = y).card := by
      rw [← Finset.card_eq_sum_card_fiberwise fun x _ ↦ Finset.mem_univ (outside x)]
    _ ≤ ∑ _ : {j : ι // j ∉ T} → Bool, Nat.sumLargestChoose k T.card :=
      Finset.sum_le_sum fun y _ ↦ hfiber y
    _ = 2 ^ (Fintype.card ι - T.card) * Nat.sumLargestChoose k T.card := by
      rw [Finset.sum_const, Finset.card_univ, Fintype.card_fun, Fintype.card_bool, smul_eq_mul,
        Fintype.card_subtype_compl, Fintype.card_coe]

/-- **Erdős's open-interval `k`-step Littlewood–Offord inequality (`±1` sign form)**: if every
`k`-subset `K ⊆ T` satisfies `α ≤ ∑ i ∈ K, |w i|`, then for every `c : ℝ` the probability that
`∑ i, w i * CommunicationComplexity.boolSign (x i) ∈ Set.Ioo (c - α) (c + α)` is at most
`Nat.sumLargestChoose k T.card / 2 ^ T.card`. -/
theorem uniformBoolCubeMeasure_real_boolSignSum_mem_Ioo_le {ι : Type*} [Fintype ι]
    (T : Finset ι) {w : ι → ℝ} {k : ℕ} {α : ℝ}
    (hsum : ∀ K ⊆ T, K.card = k → α ≤ ∑ i ∈ K, |w i|) (c : ℝ) :
    (uniformBoolCubeMeasure ι).real
        {x : ι → Bool | (∑ i, w i * boolSign (x i)) ∈ Set.Ioo (c - α) (c + α)} ≤
      (Nat.sumLargestChoose k T.card : ℝ) / 2 ^ T.card := by
  rw [uniformBoolCubeMeasure_real_apply, div_le_div_iff₀ (by positivity) (by positivity)]
  have hc : ({x : ι → Bool | (∑ i, w i * boolSign (x i)) ∈
      Set.Ioo (c - α) (c + α)}.ncard : ℝ) ≤
        2 ^ (Fintype.card ι - T.card) * (Nat.sumLargestChoose k T.card : ℝ) := by
    exact_mod_cast ncard_boolCube_boolSignSum_mem_Ioo_le T hsum c
  calc ({x : ι → Bool | (∑ i, w i * boolSign (x i)) ∈
        Set.Ioo (c - α) (c + α)}.ncard : ℝ) * 2 ^ T.card
    _ ≤ 2 ^ (Fintype.card ι - T.card) * (Nat.sumLargestChoose k T.card : ℝ) * 2 ^ T.card :=
      mul_le_mul_of_nonneg_right hc (by positivity)
    _ = (Nat.sumLargestChoose k T.card : ℝ) * (2 ^ (Fintype.card ι - T.card) * 2 ^ T.card) := by
      ring
    _ = (Nat.sumLargestChoose k T.card : ℝ) * 2 ^ Fintype.card ι := by
      rw [← pow_add, Nat.sub_add_cancel T.card_le_univ]

/-- **Erdős's open-interval `k`-step Littlewood–Offord inequality (`{0, 1}` Boolean form)**: if
every `k`-subset `K ⊆ T` satisfies `α ≤ ∑ i ∈ K, |v i|`, then for every `c : ℝ` the probability
that `∑ i, (if x i then v i else 0) ∈ Set.Ioo (c - α / 2) (c + α / 2)` is at most
`Nat.sumLargestChoose k T.card / 2 ^ T.card`. -/
theorem uniformBoolCubeMeasure_real_boolSum_mem_Ioo_le {ι : Type*} [Fintype ι]
    (T : Finset ι) {v : ι → ℝ} {k : ℕ} {α : ℝ}
    (hsum : ∀ K ⊆ T, K.card = k → α ≤ ∑ i ∈ K, |v i|) (c : ℝ) :
    (uniformBoolCubeMeasure ι).real
        {x : ι → Bool | (∑ i, if x i then v i else 0) ∈ Set.Ioo (c - α / 2) (c + α / 2)} ≤
      (Nat.sumLargestChoose k T.card : ℝ) / 2 ^ T.card := by
  let μ := (∑ i, v i) / 2
  have hset : {x : ι → Bool | (∑ i, if x i then v i else 0) ∈ Set.Ioo (c - α / 2) (c + α / 2)} =
      {x : ι → Bool | (∑ i, (-v i / 2) * boolSign (x i)) ∈
        Set.Ioo ((c - μ) - α / 2) ((c - μ) + α / 2)} := by
    ext x
    have hlin : (∑ i, if x i then v i else 0) = μ + ∑ i, (-v i / 2) * boolSign (x i) := by
      simp only [μ, Finset.sum_div, ← Finset.sum_add_distrib]
      refine Finset.sum_congr rfl fun i _ ↦ ?_
      cases x i
      · simp only [Bool.false_eq_true, ↓reduceIte, boolSign_false, mul_one]
        ring
      · simp only [↓reduceIte, boolSign_true, mul_neg, mul_one, neg_div]
        ring
    simp only [Set.mem_ofPred_eq, Set.mem_Ioo, hlin]
    constructor <;> intro ⟨h₁, h₂⟩ <;> constructor <;> linarith
  rw [hset]
  refine uniformBoolCubeMeasure_real_boolSignSum_mem_Ioo_le T (fun K hKT hKcard ↦ ?_) (c - μ)
  have habs : ∑ i ∈ K, |-v i / 2| = (∑ i ∈ K, |v i|) / 2 := by
    rw [Finset.sum_div]
    exact Finset.sum_congr rfl fun i _ ↦ by
      rw [neg_div, abs_neg, abs_div, abs_of_pos (two_pos : (0 : ℝ) < 2)]
  linarith [hsum K hKT hKcard]

private lemma card_filter_fin_Ico {s a b : ℕ} (hb : b ≤ s) :
    (Finset.univ.filter fun i : Fin s ↦ a ≤ (i : ℕ) ∧ (i : ℕ) < b).card = b - a := by
  have himg : (Finset.univ.filter fun i : Fin s ↦ a ≤ (i : ℕ) ∧ (i : ℕ) < b).image Fin.val =
      Finset.Ico a b := by
    ext n
    simp only [Finset.mem_image, Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_Ico]
    exact ⟨by rintro ⟨i, hi, rfl⟩; exact hi,
      fun ⟨ha, hnb⟩ ↦ ⟨⟨n, hnb.trans_le hb⟩, ⟨ha, hnb⟩, rfl⟩⟩
  rw [← Finset.card_image_of_injective _ Fin.val_injective, himg, Nat.card_Ico]

/-- Ordered-prefix specialization of Erdős's `k`-step Littlewood–Offord inequality on `Fin s`,
conditioning on coordinates outside the first `t ≤ s` weights when those weights are nonincreasing
and their last `k` terms sum to at least `α`. -/
theorem uniformBoolCubeMeasure_real_boolSignSum_mem_Ioo_prefix_le {s t k : ℕ} {w : Fin s → ℝ}
    {α : ℝ} (hkt : k ≤ t) (ht : t ≤ s)
    (hw_anti : ∀ i j : Fin s, (i : ℕ) ≤ j → (j : ℕ) < t → w j ≤ w i)
    (htail : α ≤ ∑ j ∈ Finset.univ.filter (fun i : Fin s ↦ t - k ≤ (i : ℕ) ∧ (i : ℕ) < t), w j)
    (c : ℝ) :
    (uniformBoolCubeMeasure (Fin s)).real
        {x | (∑ i, w i * boolSign (x i)) ∈ Set.Ioo (c - α) (c + α)} ≤
      (Nat.sumLargestChoose k t : ℝ) / 2 ^ t := by
  -- Step 1: Take `T = {0, ..., t - 1}` and compare any `k`-subset `K ⊆ T` against the tail `L`.
  let T : Finset (Fin s) := Finset.univ.filter fun i : Fin s ↦ 0 ≤ (i : ℕ) ∧ (i : ℕ) < t
  let L : Finset (Fin s) := Finset.univ.filter fun i : Fin s ↦ t - k ≤ (i : ℕ) ∧ (i : ℕ) < t
  have hTcard : T.card = t := (card_filter_fin_Ico ht).trans (Nat.sub_zero t)
  have hLcard : L.card = k := (card_filter_fin_Ico ht).trans (Nat.sub_sub_self hkt)
  rw [← hTcard]
  refine uniformBoolCubeMeasure_real_boolSignSum_mem_Ioo_le T (fun K hKT hKcard ↦ ?_) c
  have hsdiff_card : (L \ K).card = (K \ L).card := by
    have h₁ := Finset.card_sdiff_add_card_inter L K
    have h₂ := Finset.card_sdiff_add_card_inter K L
    rw [Finset.inter_comm L K] at h₁
    omega
  -- Step 2: By monotonicity of `w`, swapping `L \ K` for `K \ L` cannot decrease the sum.
  have hsdiff_le : ∑ j ∈ L \ K, w j ≤ ∑ i ∈ K \ L, w i := by
    rcases (L \ K).eq_empty_or_nonempty with hemp | ⟨j₀, hj₀⟩
    · simp [hemp, show K \ L = ∅ from Finset.card_eq_zero.mp (by rw [← hsdiff_card, hemp]; rfl)]
    · obtain ⟨hlo_j₀, hj₀_lt⟩ := (Finset.mem_filter.mp (Finset.mem_sdiff.mp hj₀).1).2
      let p : Fin s := ⟨t - k, by omega⟩
      have h_le_p : ∀ j ∈ L \ K, w j ≤ w p := fun j hj ↦
        hw_anti p j (Finset.mem_filter.mp (Finset.mem_sdiff.mp hj).1).2.1
          (Finset.mem_filter.mp (Finset.mem_sdiff.mp hj).1).2.2
      have h_ge_p : ∀ i ∈ K \ L, w p ≤ w i := fun i hi ↦ by
        obtain ⟨hiK, hiL⟩ := Finset.mem_sdiff.mp hi
        have hiT : (i : ℕ) < t := (Finset.mem_filter.mp (hKT hiK)).2.2
        simp only [L, Finset.mem_filter, Finset.mem_univ, true_and] at hiL
        exact hw_anti i p (by dsimp [p]; omega) (by dsimp [p]; omega)
      exact (Finset.sum_le_sum h_le_p).trans <|
        (by simp [hsdiff_card] : ∑ _ ∈ L \ K, w p = ∑ _ ∈ K \ L, w p).trans_le
          (Finset.sum_le_sum h_ge_p)
  have hL : ∑ j ∈ L, w j = ∑ j ∈ L \ K, w j + ∑ j ∈ L ∩ K, w j := by
    rw [← Finset.sum_union (Finset.disjoint_sdiff_inter L K), Finset.sdiff_union_inter]
  have hK : ∑ i ∈ K, w i = ∑ i ∈ K \ L, w i + ∑ i ∈ L ∩ K, w i := by
    rw [Finset.inter_comm L K, ← Finset.sum_union (Finset.disjoint_sdiff_inter K L),
      Finset.sdiff_union_inter]
  exact (htail.trans (by linarith)).trans (Finset.sum_le_sum fun i _ ↦ le_abs_self (w i))

end ChainLittlewoodOfford

end ProbabilityTheory
