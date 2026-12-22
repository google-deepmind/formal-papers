module

public import PaperLib.Combinatorics.SetFamily.MatchingSaturation
public import Mathlib.Algebra.Order.Archimedean.Real.Basic
public import Mathlib.Algebra.Order.Floor.Defs
public import Mathlib.Basic.Real.Basic

import PaperLib.Combinatorics.SetFamily.CliqueSaturationDefect
import PaperLib.Combinatorics.SetFamily.ErdosMatching
import PaperLib.Combinatorics.SetFamily.UpwardShift
import Mathlib.Algebra.Order.Floor.Semiring
import Mathlib.Algebra.Order.Ring.Pow
import Mathlib.Data.Nat.Choose.Basic
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Edge Bounds for Saturated Hypergraphs Below Maximum Clique Size

This module formalizes boundary rigidity, sharpness counterexamples, and the Guo–Lu–Peng /
Łuczak–Mieczkowska edge bound for `s`-matching-saturated `k`-uniform hypergraphs whose `k`-clique
number lies in `[(1 - ε) * k * s, k * s + k - 3]`:

1. **Boundary rigidity and sharpness**:
   - `Finset.eq_powersetCard_of_isSetMatchingSaturated_of_card_eq` and
     `Finset.setCliqueNum_eq_of_isSetMatchingSaturated_of_card_eq` show that on `k * s + k - 1`
     vertices (`1 ≤ k`), every `s`-matching-saturated `k`-graph is the complete `k`-graph with
     `setCliqueNum k ℱ = Fintype.card α`.
   - `Finset.exists_clique_gt_saturatedCliqueBound` and
     `Finset.exists_not_saturated_gt_saturatedCliqueBound` prove for all `k ≥ 3` and all
     sufficiently small `ε > 0` that neither `setCliqueNum k ℱ ≤ k * s + k - 3` nor
     `IsSetMatchingSaturated k s ℱ` may be omitted.
2. **Guo–Lu–Peng / Łuczak–Mieczkowska saturated clique bound**:
   - `Finset.card_le_of_isSetMatchingSaturated_setCliqueNum_le` and its existential specialization
     `Finset.exists_eps_card_le_of_isSetMatchingSaturated_setCliqueNum_le`.

## Main declarations

- `Finset.eq_powersetCard_of_isSetMatchingSaturated_of_card_eq`,
  `Finset.setCliqueNum_eq_of_isSetMatchingSaturated_of_card_eq`,
  `Finset.exists_clique_gt_saturatedCliqueBound`,
  `Finset.exists_not_saturated_gt_saturatedCliqueBound`.
- `Finset.card_le_of_isSetMatchingSaturated_setCliqueNum_le`,
  `Finset.exists_eps_card_le_of_isSetMatchingSaturated_setCliqueNum_le`.

## References

* Mingyang Guo, Hongliang Lu, *A stability result for almost perfect matchings*,
  arXiv:2404.09720 (2024) (source licensed under CC0 1.0).
-/

@[expose] public section

open scoped Nat

namespace Finset

/-! ### 1. Exact boundary characterization and sharpness counterexamples -/

section BoundaryAndSharpness

/-- On `k * s + k - 1` vertices (`1 ≤ k`), every `s`-matching-saturated `k`-uniform family equals
the complete `k`-uniform family `univ.powersetCard k`. -/
theorem eq_powersetCard_of_isSetMatchingSaturated_of_card_eq
    {α : Type*} [Fintype α] [DecidableEq α] {k s : ℕ}
    (hk : 1 ≤ k) (hn : Fintype.card α = k * s + k - 1)
    {ℱ : Finset (Finset α)} (hsat : IsSetMatchingSaturated k s ℱ) :
    ℱ = univ.powersetCard k := by
  obtain ⟨hsz, _, hfull⟩ := isSetMatchingSaturated_iff.mp hsat
  refine eq_of_subset_of_not_ssubset
    (fun F hF ↦ mem_powersetCard.mpr ⟨subset_univ F, hsz hF⟩) ?_
  intro hss
  obtain ⟨F, hFpow, hFnot⟩ := exists_of_ssubset hss
  have hFk : #F = k := (mem_powersetCard.mp hFpow).2
  have hm := hfull hFk hFnot
  obtain ⟨M, hM, hMcard⟩ := exists_isSetMatching_card_eq_setMatchingNum (insert F ℱ)
  have hMle : #M * k ≤ Fintype.card α := by
    have hsum : ∑ A ∈ M, #A = #M * k := by
      have hcardA : ∀ A ∈ M, #A = k := fun A hAM ↦ by
        rcases mem_insert.mp (hM.1 hAM) with rfl | hAℱ
        · exact hFk
        · exact hsz hAℱ
      calc ∑ A ∈ M, #A = ∑ _A ∈ M, k := sum_congr rfl hcardA
        _ = #M * k := by simp
    calc #M * k = ∑ A ∈ M, #A := hsum.symm
      _ = #(M.biUnion id) := (card_biUnion fun A hA B hB hAB ↦ hM.2 hA hB hAB).symm
      _ ≤ #(univ : Finset α) := card_le_card (subset_univ _)
      _ = Fintype.card α := card_univ
  have hmul : (s + 1) * k = k * s + k := by ring
  rw [hMcard, hm, hmul, hn] at hMle
  omega

/-- On `k * s + k - 1` vertices (`1 ≤ k`), every `s`-matching-saturated `k`-uniform family has
`k`-clique number equal to `Fintype.card α`. -/
theorem setCliqueNum_eq_of_isSetMatchingSaturated_of_card_eq
    {α : Type*} [Fintype α] [DecidableEq α] {k s : ℕ}
    (hk : 1 ≤ k) (hn : Fintype.card α = k * s + k - 1)
    {ℱ : Finset (Finset α)} (hsat : IsSetMatchingSaturated k s ℱ) :
    setCliqueNum k ℱ = Fintype.card α := by
  rw [eq_powersetCard_of_isSetMatchingSaturated_of_card_eq hk hn hsat]
  refine le_antisymm (setCliqueNum_le_card_univ k _) ?_
  rw [← card_univ (α := α)]
  exact card_le_setCliqueNum_of_isSetClique
    (isSetClique_iff.mpr fun A _ hAk ↦ mem_powersetCard.mpr ⟨subset_univ A, hAk⟩)

/-- Helper: partitioning a finite set `S` of cardinality `k * s` into `s` pairwise disjoint
`k`-subsets yields a matching of size `s` in `S.powersetCard k`. -/
private lemma exists_pairwiseDisjoint_powersetCard_of_card_eq_mul
    {α : Type*} {k : ℕ} (hk : 1 ≤ k) :
    ∀ s : ℕ, ∀ S : Finset α, #S = k * s →
      ∃ M : Finset (Finset α),
        M ⊆ S.powersetCard k ∧ (M : Set (Finset α)).PairwiseDisjoint id ∧ #M = s := by
  classical
  intro s
  induction s with
  | zero =>
    intro S _
    refine ⟨∅, empty_subset _, ?_, card_empty⟩
    rw [coe_empty]
    exact Set.pairwiseDisjoint_empty
  | succ s ih =>
    intro S hS
    have hkS : k ≤ #S := by
      have : k * (s + 1) = k * s + k := by ring
      omega
    obtain ⟨A, hAS, hAk⟩ := exists_subset_card_eq hkS
    have hSA : #(S \ A) = k * s := by
      rw [card_sdiff_of_subset hAS, hS, hAk]
      have : k * (s + 1) = k * s + k := by ring
      omega
    obtain ⟨M₀, hM₀sub, hM₀disj, hM₀card⟩ := ih (S \ A) hSA
    have hAM₀ : A ∉ M₀ := fun hmem ↦ by
      have hsub := (mem_powersetCard.mp (hM₀sub hmem)).1
      have hdisj : Disjoint A (S \ A) := disjoint_sdiff_self_right
      have hne : A.Nonempty := card_pos.mp (by omega)
      obtain ⟨x, hxA⟩ := hne
      exact Finset.disjoint_left.mp hdisj hxA (hsub hxA)
    refine ⟨insert A M₀, ?_, ?_, ?_⟩
    · refine insert_subset (mem_powersetCard.mpr ⟨hAS, hAk⟩) ?_
      exact hM₀sub.trans (powersetCard_mono sdiff_subset)
    · rw [coe_insert]
      refine hM₀disj.insert fun B hB _ ↦ ?_
      have hBsub := (mem_powersetCard.mp (hM₀sub hB)).1
      exact disjoint_sdiff_self_right.mono_right hBsub
    · rw [card_insert_of_notMem hAM₀, hM₀card]

private lemma finMatchingClique_eq_powersetCard_initialSegment (k s : ℕ) :
    finMatchingClique (k * s + k) k s =
      (finInitialSegment (k * s + k) (k * s + k - 1)).powersetCard k := by
  ext F
  have hmul : k * (s + 1) - 1 = k * s + k - 1 := by ring_nf
  simp only [mem_finMatchingClique, mem_powersetCard, subset_iff, mem_finInitialSegment, hmul]
  tauto

private lemma isSetMatchingSaturated_finMatchingClique {k s : ℕ} (hk : 1 ≤ k) :
    IsSetMatchingSaturated k s (finMatchingClique (k * s + k) k s) := by
  refine isSetMatchingSaturated_iff.mpr
    ⟨sized_finMatchingClique (k * s + k) k s,
     setMatchingNum_finMatchingClique_le (k * s + k) k s hk,
     fun F hFk hFnot ↦ ?_⟩
  refine le_antisymm ?_ ?_
  · have := setMatchingNum_insert_le F (finMatchingClique (k * s + k) k s)
    have := setMatchingNum_finMatchingClique_le (k * s + k) k s hk
    omega
  · have hmul : k * (s + 1) - 1 = k * s + k - 1 := by ring_nf
    obtain ⟨v, hvF, hvge⟩ : ∃ v ∈ F, ¬ v.val < k * s + k - 1 := by
      by_contra h
      push Not at h
      exact hFnot (mem_finMatchingClique.mpr ⟨hFk, fun i hi ↦ hmul ▸ h i hi⟩)
    have hv_val : v.val = k * s + k - 1 := by
      have := v.isLt
      omega
    let I := finInitialSegment (k * s + k) (k * s + k - 1)
    have hIcard : #I = k * s + k - 1 := card_finInitialSegment_of_le (Nat.sub_le _ 1)
    have hvnotI : v ∉ I := by
      rw [mem_finInitialSegment]
      omega
    have hIF : #(I ∩ F) = k - 1 := by
      have hsub : I ∩ F ⊆ F.erase v := fun x hx ↦ by
        obtain ⟨hxI, hxF⟩ := mem_inter.mp hx
        exact mem_erase.mpr ⟨fun hxv ↦ hvnotI (hxv ▸ hxI), hxF⟩
      have hsup : F.erase v ⊆ I ∩ F := fun x hx ↦ by
        obtain ⟨hxv, hxF⟩ := mem_erase.mp hx
        refine mem_inter.mpr ⟨mem_finInitialSegment.mpr ?_, hxF⟩
        have hxlt := x.isLt
        have hvalne : x.val ≠ v.val := fun heq ↦ hxv (Fin.ext heq)
        omega
      have heq : I ∩ F = F.erase v := Subset.antisymm hsub hsup
      rw [heq, card_erase_of_mem hvF, hFk]
    have hsdiff : #(I \ F) = k * s := by
      have h := card_sdiff_add_card_inter I F
      rw [hIcard, hIF] at h
      omega
    obtain ⟨M₀, hM₀sub, hM₀disj, hM₀card⟩ :=
      exists_pairwiseDisjoint_powersetCard_of_card_eq_mul hk s (I \ F) hsdiff
    have hM₀cl : M₀ ⊆ finMatchingClique (k * s + k) k s := by
      rw [finMatchingClique_eq_powersetCard_initialSegment]
      exact hM₀sub.trans (powersetCard_mono sdiff_subset)
    have hFM₀ : F ∉ M₀ := fun hmem ↦ by
      have hsub := (mem_powersetCard.mp (hM₀sub hmem)).1
      exact (mem_sdiff.mp (hsub hvF)).2 hvF
    have hM : IsSetMatching (insert F M₀) (insert F (finMatchingClique (k * s + k) k s)) := by
      rw [isSetMatching_def]
      refine ⟨insert_subset (mem_insert_self _ _) (hM₀cl.trans (subset_insert _ _)), ?_⟩
      rw [coe_insert]
      exact hM₀disj.insert fun B hB _ ↦
        disjoint_sdiff_self_right.mono_right (mem_powersetCard.mp (hM₀sub hB)).1
    calc s + 1 = #(insert F M₀) := by rw [card_insert_of_notMem hFM₀, hM₀card]
      _ ≤ setMatchingNum (insert F (finMatchingClique (k * s + k) k s)) :=
        le_setMatchingNum_of_isSetMatching hM

private lemma setCliqueNum_finMatchingClique {k s : ℕ} (hk : 1 ≤ k) :
    setCliqueNum k (finMatchingClique (k * s + k) k s) = k * s + k - 1 := by
  let I := finInitialSegment (k * s + k) (k * s + k - 1)
  have hIcard : #I = k * s + k - 1 := card_finInitialSegment_of_le (Nat.sub_le _ 1)
  refine le_antisymm ?_ ?_
  · rw [setCliqueNum_le_iff]
    intro U hU
    by_contra hgt
    have hkU : k ≤ #U := by omega
    by_cases hsub : U ⊆ I
    · have := card_le_card hsub
      rw [hIcard] at this
      omega
    · rw [not_subset] at hsub
      obtain ⟨v, hvU, hvnotI⟩ := hsub
      have hcard_er : k - 1 ≤ #(U.erase v) := by
        rw [card_erase_of_mem hvU]
        omega
      obtain ⟨A, hAU, hAk⟩ := exists_subset_card_eq hcard_er
      have hvnotA : v ∉ A := fun hmem ↦ (mem_erase.mp (hAU hmem)).1 rfl
      let B := insert v A
      have hBU : B ⊆ U := insert_subset hvU (hAU.trans (erase_subset v U))
      have hBk : #B = k := by
        rw [card_insert_of_notMem hvnotA, hAk]
        omega
      have hBcl := isSetClique_iff.mp hU hBU hBk
      rw [finMatchingClique_eq_powersetCard_initialSegment] at hBcl
      exact hvnotI ((mem_powersetCard.mp hBcl).1 (mem_insert_self v A))
  · have hIcl : IsSetClique k (finMatchingClique (k * s + k) k s) I := by
      rw [isSetClique_iff_powersetCard_subset, finMatchingClique_eq_powersetCard_initialSegment]
    calc k * s + k - 1 = #I := hIcard.symm
      _ ≤ setCliqueNum k (finMatchingClique (k * s + k) k s) :=
        card_le_setCliqueNum_of_isSetClique hIcl

private lemma bernoulli_one_sub_mul_le_pow {t : ℝ} (ht1 : t ≤ 1) (m : ℕ) :
    1 - (m : ℝ) * t ≤ (1 - t) ^ m := by
  have h := one_add_mul_le_pow (a := -t) (by linarith) m
  have heq1 : 1 + (m : ℝ) * (-t) = 1 - (m : ℝ) * t := by ring
  have heq2 : (1 + (-t)) ^ m = (1 - t) ^ m := by ring
  linarith

private lemma real_choose_ratio_bound {n a r : ℕ} (ha : r ≤ a) (han : a ≤ n) (hn : 0 < n) :
    ((a - r : ℝ) / (n : ℝ)) ^ r * (n.choose r : ℝ) ≤ (a.choose r : ℝ) := by
  have hdesc : ∀ j : ℕ, j ≤ r →
      (a - (r : ℝ)) ^ j * (n.descFactorial j : ℝ) ≤
        (n : ℝ) ^ j * (a.descFactorial j : ℝ) := by
    intro j hj
    induction j with
    | zero => simp
    | succ j ih =>
      have hjr : j ≤ r := Nat.le_of_succ_le hj
      have ha_sub : (0 : ℝ) ≤ a - (r : ℝ) := by
        have : (r : ℝ) ≤ a := Nat.cast_le.mpr ha
        linarith
      have hfactor : (a - (r : ℝ)) * ((n - j : ℕ) : ℝ) ≤ (n : ℝ) * ((a - j : ℕ) : ℝ) := by
        have hnj : j ≤ n := hjr.trans (ha.trans han)
        have haj : j ≤ a := hjr.trans ha
        rw [Nat.cast_sub hnj, Nat.cast_sub haj]
        have hr_ge : (j : ℝ) ≤ (r : ℝ) := Nat.cast_le.mpr hjr
        have hna : (a : ℝ) ≤ (n : ℝ) := Nat.cast_le.mpr han
        nlinarith
      rw [Nat.descFactorial_succ, Nat.descFactorial_succ, Nat.cast_mul, Nat.cast_mul,
        pow_succ, pow_succ]
      have hih := ih hjr
      have hmul1 :
          (a - (r : ℝ)) ^ j * (a - (r : ℝ)) * (((n - j : ℕ) : ℝ) * (n.descFactorial j : ℝ)) =
            ((a - (r : ℝ)) * ((n - j : ℕ) : ℝ)) *
              ((a - (r : ℝ)) ^ j * (n.descFactorial j : ℝ)) := by ring
      have hmul2 :
          (n : ℝ) ^ j * (n : ℝ) * (((a - j : ℕ) : ℝ) * (a.descFactorial j : ℝ)) =
            ((n : ℝ) * ((a - j : ℕ) : ℝ)) * ((n : ℝ) ^ j * (a.descFactorial j : ℝ)) := by ring
      rw [hmul1, hmul2]
      refine mul_le_mul hfactor hih (by positivity) (by positivity)
  have hr := hdesc r le_rfl
  rw [Nat.descFactorial_eq_factorial_mul_choose, Nat.descFactorial_eq_factorial_mul_choose,
    Nat.cast_mul, Nat.cast_mul] at hr
  have hfac_pos : (0 : ℝ) < ((r ! : ℕ) : ℝ) := Nat.cast_pos.mpr (Nat.factorial_pos r)
  have hr' : (a - (r : ℝ)) ^ r * (n.choose r : ℝ) ≤ (n : ℝ) ^ r * (a.choose r : ℝ) := by
    have hr1 : ((r ! : ℕ) : ℝ) * ((a - (r : ℝ)) ^ r * (n.choose r : ℝ)) ≤
        ((r ! : ℕ) : ℝ) * ((n : ℝ) ^ r * (a.choose r : ℝ)) := by linarith
    exact le_of_mul_le_mul_left hr1 hfac_pos
  have hn_pos : (0 : ℝ) < (n : ℝ) ^ r := pow_pos (Nat.cast_pos.mpr hn) r
  have hdiv : ((a - (r : ℝ)) / (n : ℝ)) ^ r * (n.choose r : ℝ) =
      ((a - (r : ℝ)) ^ r * (n.choose r : ℝ)) / (n : ℝ) ^ r := by
    rw [div_pow, div_mul_eq_mul_div]
  rw [hdiv, div_le_iff₀ hn_pos]
  linarith

private lemma choose_ge_two_of_two_le_le_half {n r : ℕ} (hr : 2 ≤ r) (hrn : 2 * r ≤ n) :
    n.choose 2 ≤ n.choose r := by
  have hdesc : ∀ m : ℕ, 2 ≤ m → 2 * m ≤ n → n.choose 2 ≤ n.choose m := by
    intro m hm2 hmn
    induction m with
    | zero => omega
    | succ m ih =>
      rcases eq_or_lt_of_le hm2 with h2 | hgt
      · have hm1 : m = 1 := by omega
        subst hm1
        exact le_rfl
      · have hm_ge : 2 ≤ m := by omega
        have hstep : n.choose m ≤ n.choose (m + 1) := by
          have hmul := Nat.choose_succ_right_eq n m
          have hsub : m + 1 ≤ n - m := by omega
          have : n.choose m * (m + 1) ≤ n.choose m * (n - m) :=
            Nat.mul_le_mul_left _ hsub
          rw [← hmul] at this
          exact Nat.le_of_mul_le_mul_right this (Nat.succ_pos m)
        exact (ih hm_ge (by omega)).trans hstep
  exact hdesc r hr hrn

private lemma real_ratio_lb_of_eps {k : ℕ} (hk : 3 ≤ k) {ε : ℝ}
    (hε0 : 0 < ε) (hε_le : ε ≤ 1 / (100 * (k : ℝ) ^ 4)) :
    ∃ s₀ : ℕ, 0 < s₀ ∧ ∀ s : ℕ, s₀ ≤ s →
      let n := k * s + k
      let a := Nat.floor ((1 - ε) * ((k * s : ℕ) : ℝ))
      k - 1 ≤ a ∧ a ≤ n ∧
        (3.1 : ℝ) * (n.choose (k - 1) : ℝ) < (3.9 : ℝ) * (a.choose (k - 1) : ℝ) := by
  have hkpos : (0 : ℝ) < (k : ℝ) := by exact_mod_cast (by omega : 0 < k)
  have hk3 : (3 : ℝ) ≤ (k : ℝ) := by exact_mod_cast hk
  have hε_small : ε ≤ 1 / 8100 := by
    have hk4 : (81 : ℝ) ≤ (k : ℝ) ^ 4 := by
      have hk2 : (9 : ℝ) ≤ (k : ℝ) ^ 2 := by nlinarith
      have hk4' : (81 : ℝ) ≤ (k : ℝ) ^ 2 * (k : ℝ) ^ 2 := by nlinarith
      nlinarith [show (k : ℝ) ^ 4 = (k : ℝ) ^ 2 * (k : ℝ) ^ 2 by ring]
    have h100 : (8100 : ℝ) ≤ 100 * (k : ℝ) ^ 4 := by linarith
    exact hε_le.trans (one_div_le_one_div_of_le (by norm_num) h100)
  obtain ⟨s₀, hs₀⟩ := exists_nat_gt ((k : ℝ) + 2)
  obtain ⟨s₁, hs₁⟩ := exists_nat_gt ((8000 : ℝ) * ((k : ℝ) ^ 2 + (k : ℝ)))
  refine ⟨max (max s₀ s₁) 1, lt_of_lt_of_le Nat.zero_lt_one (le_max_right _ _), fun s hs ↦ ?_⟩
  have hs_s₀ : s₀ ≤ s := le_trans (le_trans (le_max_left _ _) (le_max_left _ _)) hs
  have hs_s₁ : s₁ ≤ s := le_trans (le_trans (le_max_right _ _) (le_max_left _ _)) hs
  have hs_real0 : (k : ℝ) + 2 < (s : ℝ) := hs₀.trans_le (Nat.cast_le.mpr hs_s₀)
  have hs_real1 : (8000 : ℝ) * ((k : ℝ) ^ 2 + (k : ℝ)) < (s : ℝ) :=
    hs₁.trans_le (Nat.cast_le.mpr hs_s₁)
  set n := k * s + k
  set a := Nat.floor ((1 - ε) * ((k * s : ℕ) : ℝ))
  have hk_mul_s : ((k * s : ℕ) : ℝ) = (k : ℝ) * (s : ℝ) := by
    push_cast
    ring
  have ha_ge : (1 - ε) * ((k : ℝ) * (s : ℝ)) - 1 < (a : ℝ) := by
    have hlt := Nat.sub_one_lt_floor ((1 - ε) * ((k * s : ℕ) : ℝ))
    rwa [← hk_mul_s]
  have ha_le : (a : ℝ) ≤ (1 - ε) * ((k : ℝ) * (s : ℝ)) := by
    have hnonneg : 0 ≤ (1 - ε) * ((k * s : ℕ) : ℝ) := by
      have h1e : 0 ≤ 1 - ε := by linarith
      have hks : 0 ≤ ((k * s : ℕ) : ℝ) := Nat.cast_nonneg _
      exact mul_nonneg h1e hks
    have hle := Nat.floor_le hnonneg
    rwa [← hk_mul_s]
  have hn_real : (n : ℝ) = (k : ℝ) * (s : ℝ) + (k : ℝ) := by
    push_cast [n]
    ring
  have han : a ≤ n := by
    rw [← Nat.cast_le (α := ℝ)]
    have h1 : (1 - ε) * ((k : ℝ) * (s : ℝ)) ≤ (k : ℝ) * (s : ℝ) := by
      have : 0 ≤ (k : ℝ) * (s : ℝ) := by positivity
      nlinarith
    linarith
  have hka : k - 1 ≤ a := by
    rw [← Nat.cast_le (α := ℝ)]
    have hk_sub : ((k - 1 : ℕ) : ℝ) = (k : ℝ) - 1 := by
      rw [Nat.cast_sub (by omega : 1 ≤ k), Nat.cast_one]
    rw [hk_sub]
    have h99 : (0.99 : ℝ) ≤ 1 - ε := by linarith
    have hks1 : (0.99 : ℝ) * ((k : ℝ) * (s : ℝ)) ≤ (1 - ε) * ((k : ℝ) * (s : ℝ)) := by
      have : 0 ≤ (k : ℝ) * (s : ℝ) := by positivity
      nlinarith
    have hk3_mul : (k : ℝ) ≤ (0.99 : ℝ) * ((k : ℝ) * (s : ℝ)) := by nlinarith
    linarith
  refine ⟨hka, han, ?_⟩
  have hratio := real_choose_ratio_bound hka han (by omega : 0 < n)
  set t : ℝ := ε + ((2 * (k : ℝ)) / (n : ℝ))
  have hn_pos : (0 : ℝ) < (n : ℝ) := by positivity
  have ht_nonneg : 0 ≤ t := by positivity
  have hkn_bound : (2 * (k : ℝ)) / (n : ℝ) ≤ 1 / (4000 * (k : ℝ)) := by
    rw [div_le_div_iff₀ hn_pos (by positivity)]
    have hmul1 : (2 * (k : ℝ)) * (4000 * (k : ℝ)) = 8000 * (k : ℝ) ^ 2 := by ring
    have hmul2 : (1 : ℝ) * (n : ℝ) = (k : ℝ) * (s : ℝ) + (k : ℝ) := by linarith
    have h8000 : (8000 : ℝ) * (k : ℝ) ^ 2 ≤ (k : ℝ) * (s : ℝ) := by nlinarith
    linarith
  have hεk_bound : ε ≤ 1 / (100 * (k : ℝ) ^ 2) := by
    have hk2 : (k : ℝ) ^ 2 ≤ (k : ℝ) ^ 4 := by
      have h1 : (1 : ℝ) ≤ (k : ℝ) ^ 2 := by nlinarith
      calc (k : ℝ) ^ 2 = (k : ℝ) ^ 2 * 1 := by ring
        _ ≤ (k : ℝ) ^ 2 * (k : ℝ) ^ 2 := mul_le_mul_of_nonneg_left h1 (by positivity)
        _ = (k : ℝ) ^ 4 := by ring
    exact hε_le.trans (one_div_le_one_div_of_le (by positivity) (by linarith))
  have ht_k_bound : ((k - 1 : ℕ) : ℝ) * t ≤ (0.02 : ℝ) := by
    have hk_sub : ((k - 1 : ℕ) : ℝ) ≤ (k : ℝ) := by
      rw [Nat.cast_sub (by omega : 1 ≤ k), Nat.cast_one]
      linarith
    have ht_inv : t ≤ 1 / (100 * (k : ℝ) ^ 2) + 1 / (4000 * (k : ℝ)) :=
      add_le_add hεk_bound hkn_bound
    have hkt1 : (k : ℝ) * (1 / (100 * (k : ℝ) ^ 2)) = 1 / (100 * (k : ℝ)) := by field_simp
    have hkt2 : (k : ℝ) * (1 / (4000 * (k : ℝ))) = 1 / 4000 := by field_simp
    have hk_inv : (1 : ℝ) / (100 * (k : ℝ)) ≤ 1 / 300 :=
      one_div_le_one_div_of_le (by norm_num) (by linarith)
    calc ((k - 1 : ℕ) : ℝ) * t ≤ (k : ℝ) * t := mul_le_mul_of_nonneg_right hk_sub ht_nonneg
      _ ≤ (k : ℝ) * (1 / (100 * (k : ℝ) ^ 2) + 1 / (4000 * (k : ℝ))) :=
        mul_le_mul_of_nonneg_left ht_inv hkpos.le
      _ = 1 / (100 * (k : ℝ)) + 1 / 4000 := by rw [mul_add, hkt1, hkt2]
      _ ≤ 1 / 300 + 1 / 4000 := add_le_add hk_inv le_rfl
      _ ≤ 0.02 := by norm_num
  have ht_le1 : t ≤ 1 := by
    have hk1 : (1 : ℝ) ≤ ((k - 1 : ℕ) : ℝ) := by
      exact_mod_cast (by omega : 1 ≤ k - 1)
    nlinarith
  have h1sub_le_ratio : 1 - t ≤ ((a : ℝ) - ((k - 1 : ℕ) : ℝ)) / (n : ℝ) := by
    have hk_sub : ((k - 1 : ℕ) : ℝ) = (k : ℝ) - 1 := by
      rw [Nat.cast_sub (by omega : 1 ≤ k), Nat.cast_one]
    rw [le_div_iff₀ hn_pos]
    have hnum : (a : ℝ) - ((k - 1 : ℕ) : ℝ) > (1 - ε) * ((k : ℝ) * (s : ℝ)) - (k : ℝ) := by
      linarith
    have hprod : (1 - t) * (n : ℝ) =
        (n : ℝ) - ε * (n : ℝ) - 2 * (k : ℝ) := by
      have hn_ne : (n : ℝ) ≠ 0 := hn_pos.ne'
      simp only [t]
      field_simp
      ring
    have hn_le : (1 - ε) * (n : ℝ) - 2 * (k : ℝ) ≤
        (1 - ε) * ((k : ℝ) * (s : ℝ)) - (k : ℝ) := by
      rw [hn_real]
      have : ε * (k : ℝ) ≥ 0 := by positivity
      linarith
    linarith
  have hpow_ge : (0.98 : ℝ) ≤ (((a : ℝ) - ((k - 1 : ℕ) : ℝ)) / (n : ℝ)) ^ (k - 1) := by
    have hbern := bernoulli_one_sub_mul_le_pow ht_le1 (k - 1)
    have ht_ge0 : (0 : ℝ) ≤ 1 - t := by linarith
    have hpow_mono := pow_le_pow_left₀ ht_ge0 h1sub_le_ratio (k - 1)
    have h098 : (0.98 : ℝ) ≤ (1 - t) ^ (k - 1) := by linarith
    exact h098.trans hpow_mono
  have hnchoose_pos : (0 : ℝ) < (n.choose (k - 1) : ℝ) := by
    exact_mod_cast Nat.choose_pos (by omega : k - 1 ≤ n)
  have h382 : (0.98 : ℝ) * (n.choose (k - 1) : ℝ) ≤ (a.choose (k - 1) : ℝ) := by
    have h1 : (0.98 : ℝ) * (n.choose (k - 1) : ℝ) ≤
        (((a : ℝ) - ((k - 1 : ℕ) : ℝ)) / (n : ℝ)) ^ (k - 1) * (n.choose (k - 1) : ℝ) :=
      mul_le_mul_of_nonneg_right hpow_ge hnchoose_pos.le
    exact h1.trans hratio
  nlinarith

/-- Sharpness of the upper clique-size hypothesis `setCliqueNum k ℱ ≤ k * s + k - 3` in the
Guo–Lu–Peng bound: for every `k ≥ 3`, `ε ∈ (0, 1 / (100 * k ^ 4)]`, and `n₀ : ℕ`, there exist
`n, s : ℕ` with `n₀ < n` and an `s`-matching-saturated `k`-uniform family `ℱ` on `Fin n`
satisfying the density and lower clique conditions, violating
`setCliqueNum k ℱ ≤ k * s + k - 3`, and strictly exceeding the right-hand side of the Guo–Lu–Peng
inequality. -/
theorem exists_clique_gt_saturatedCliqueBound
    {k : ℕ} (hk : 3 ≤ k) {ε : ℝ} (hε0 : 0 < ε) (hε_le : ε ≤ 1 / (100 * (k : ℝ) ^ 4))
    (n₀ : ℕ) :
    ∃ (n s : ℕ) (ℱ : Finset (Finset (Fin n))),
      n₀ < n ∧
      ((n : ℝ) * (1 / (k : ℝ) - 1 / (2 * (k : ℝ) ^ 2)) - 1 < (s : ℝ)) ∧
      (s : ℝ) ≤ ((n : ℝ) - (k : ℝ) + 1) / (k : ℝ) ∧
      IsSetMatchingSaturated k s ℱ ∧
      (1 - ε) * ((k * s : ℕ) : ℝ) ≤ (setCliqueNum k ℱ : ℝ) ∧
      k * s + k - 3 < setCliqueNum k ℱ ∧
      ((k * s + k - 1).choose k : ℝ) -
          (3.98 : ℝ) * ((Nat.floor ((1 - ε) * ((k * s : ℕ) : ℝ))).choose (k - 1) : ℝ) +
          (2 + 8 * ε * (k : ℝ) ^ 4) * (n.choose (k - 1) : ℝ) < (#ℱ : ℝ) := by
  obtain ⟨s₀, hs₀pos, hs₀⟩ := real_ratio_lb_of_eps hk hε0 hε_le
  let s := max s₀ (n₀ + 1)
  have hs_ge : s₀ ≤ s := le_max_left _ _
  have hs_n₀ : n₀ + 1 ≤ s := le_max_right _ _
  have hs_pos : 0 < s := lt_of_lt_of_le hs₀pos hs_ge
  let n := k * s + k
  let ℱ := finMatchingClique n k s
  have hkpos : (0 : ℝ) < (k : ℝ) := by exact_mod_cast (by omega : 0 < k)
  have hn_gt : n₀ < n := by
    have : s ≤ k * s := Nat.le_mul_of_pos_left s (by omega)
    omega
  have hs_lb : (n : ℝ) * (1 / (k : ℝ) - 1 / (2 * (k : ℝ) ^ 2)) - 1 < (s : ℝ) := by
    have hn_real : (n : ℝ) = (k : ℝ) * (s : ℝ) + (k : ℝ) := by
      push_cast [n]
      ring
    have hprod : (n : ℝ) * (1 / (k : ℝ) - 1 / (2 * (k : ℝ) ^ 2)) =
        (s : ℝ) + 1 - ((s : ℝ) + 1) / (2 * (k : ℝ)) := by
      rw [hn_real]
      field_simp
    have hpos_term : 0 < ((s : ℝ) + 1) / (2 * (k : ℝ)) := by positivity
    linarith
  have hs_ub : (s : ℝ) ≤ ((n : ℝ) - (k : ℝ) + 1) / (k : ℝ) := by
    have hn_real : (n : ℝ) = (k : ℝ) * (s : ℝ) + (k : ℝ) := by
      push_cast [n]
      ring
    rw [le_div_iff₀ hkpos, hn_real]
    linarith
  have hsat : IsSetMatchingSaturated k s ℱ := isSetMatchingSaturated_finMatchingClique (by omega)
  have hcl : setCliqueNum k ℱ = k * s + k - 1 := setCliqueNum_finMatchingClique (by omega)
  have hcl_gt : k * s + k - 3 < setCliqueNum k ℱ := by
    rw [hcl]
    omega
  have hcl_lb : (1 - ε) * ((k * s : ℕ) : ℝ) ≤ (setCliqueNum k ℱ : ℝ) := by
    rw [hcl]
    have hcast : ((k * s + k - 1 : ℕ) : ℝ) = ((k * s : ℕ) : ℝ) + (k : ℝ) - 1 := by
      rw [Nat.cast_sub (by omega : 1 ≤ k * s + k), Nat.cast_add, Nat.cast_one]
    rw [hcast]
    have hnonneg : (0 : ℝ) ≤ ((k * s : ℕ) : ℝ) := by positivity
    have h1e : 1 - ε ≤ 1 := by linarith
    have hk1 : (1 : ℝ) ≤ (k : ℝ) := by exact_mod_cast (by omega : 1 ≤ k)
    nlinarith
  have hcard : #ℱ = (k * s + k - 1).choose k := by
    have hmul : k * (s + 1) - 1 = k * s + k - 1 := by ring_nf
    have hle : k * (s + 1) - 1 ≤ n := by omega
    rw [← hmul]
    exact card_finMatchingClique n k s hle
  obtain ⟨_, _, hratio⟩ := hs₀ s hs_ge
  have hε_coeff : 2 + 8 * ε * (k : ℝ) ^ 4 ≤ 2.08 := by
    have hmul : ε * (k : ℝ) ^ 4 ≤ 1 / 100 := by
      have hk4_pos : (0 : ℝ) < (k : ℝ) ^ 4 := pow_pos hkpos 4
      calc ε * (k : ℝ) ^ 4 ≤ (1 / (100 * (k : ℝ) ^ 4)) * (k : ℝ) ^ 4 :=
            mul_le_mul_of_nonneg_right hε_le hk4_pos.le
        _ = 1 / 100 := by field_simp
    linarith
  have hnchoose_pos : (0 : ℝ) ≤ (n.choose (k - 1) : ℝ) := by positivity
  have h208 : (2 + 8 * ε * (k : ℝ) ^ 4) * (n.choose (k - 1) : ℝ) ≤
      (2.08 : ℝ) * (n.choose (k - 1) : ℝ) :=
    mul_le_mul_of_nonneg_right hε_coeff hnchoose_pos
  have hgap : (2.08 : ℝ) * (n.choose (k - 1) : ℝ) <
      (3.98 : ℝ) * ((Nat.floor ((1 - ε) * ((k * s : ℕ) : ℝ))).choose (k - 1) : ℝ) := by
    have ha_nn :
        (0 : ℝ) ≤ ((Nat.floor ((1 - ε) * ((k * s : ℕ) : ℝ))).choose (k - 1) : ℝ) := by
      positivity
    have hstrict : (0 : ℝ) < (n.choose (k - 1) : ℝ) := by
      exact_mod_cast Nat.choose_pos (by omega : k - 1 ≤ n)
    linarith
  refine ⟨n, s, ℱ, hn_gt, hs_lb, hs_ub, hsat, hcl_lb, hcl_gt, ?_⟩
  rw [hcard]
  linarith

/-- Sharpness of the matching-saturation hypothesis `IsSetMatchingSaturated k s ℱ` in the
Guo–Lu–Peng bound: for every `k ≥ 3`, `ε ∈ (0, 1 / (100 * k ^ 4)]`, and `n₀ : ℕ`, there exist
`n, s : ℕ` with `n₀ < n` and a `k`-uniform family `ℱ` on `Fin n` with `setMatchingNum ℱ ≤ s`,
`(1 - ε) * (k * s) ≤ setCliqueNum k ℱ ≤ k * s + k - 3`, and `¬ IsSetMatchingSaturated k s ℱ`
strictly exceeding the right-hand side of the Guo–Lu–Peng inequality. -/
theorem exists_not_saturated_gt_saturatedCliqueBound
    {k : ℕ} (hk : 3 ≤ k) {ε : ℝ} (hε0 : 0 < ε) (hε_le : ε ≤ 1 / (100 * (k : ℝ) ^ 4))
    (n₀ : ℕ) :
    ∃ (n s : ℕ) (ℱ : Finset (Finset (Fin n))),
      n₀ < n ∧
      ((n : ℝ) * (1 / (k : ℝ) - 1 / (2 * (k : ℝ) ^ 2)) - 1 < (s : ℝ)) ∧
      (s : ℝ) ≤ ((n : ℝ) - (k : ℝ) + 1) / (k : ℝ) ∧
      (ℱ : Set (Finset (Fin n))).Sized k ∧
      setMatchingNum ℱ ≤ s ∧
      ¬ IsSetMatchingSaturated k s ℱ ∧
      (1 - ε) * ((k * s : ℕ) : ℝ) ≤ (setCliqueNum k ℱ : ℝ) ∧
      setCliqueNum k ℱ ≤ k * s + k - 3 ∧
      ((k * s + k - 1).choose k : ℝ) -
          (3.98 : ℝ) * ((Nat.floor ((1 - ε) * ((k * s : ℕ) : ℝ))).choose (k - 1) : ℝ) +
          (2 + 8 * ε * (k : ℝ) ^ 4) * (n.choose (k - 1) : ℝ) < (#ℱ : ℝ) := by
  obtain ⟨s₀, hs₀pos, hs₀⟩ := real_ratio_lb_of_eps hk hε0 hε_le
  let s := max (max s₀ (n₀ + 1)) 12
  have hs_ge : s₀ ≤ s := le_trans (le_max_left _ _) (le_max_left _ _)
  have hs_n₀ : n₀ + 1 ≤ s := le_trans (le_max_right _ _) (le_max_left _ _)
  have hs_12 : 12 ≤ s := le_max_right _ _
  have hs_pos : 0 < s := lt_of_lt_of_le hs₀pos hs_ge
  let n := k * s + k
  let U := finInitialSegment n (k * s + k - 2)
  let E := finInitialSegment n k
  let ℱ := (U.powersetCard k).erase E
  have hkpos : (0 : ℝ) < (k : ℝ) := by exact_mod_cast (by omega : 0 < k)
  have hn_gt : n₀ < n := by
    have : s ≤ k * s := Nat.le_mul_of_pos_left s (by omega)
    omega
  have hs_lb : (n : ℝ) * (1 / (k : ℝ) - 1 / (2 * (k : ℝ) ^ 2)) - 1 < (s : ℝ) := by
    have hn_real : (n : ℝ) = (k : ℝ) * (s : ℝ) + (k : ℝ) := by
      push_cast [n]
      ring
    have hprod : (n : ℝ) * (1 / (k : ℝ) - 1 / (2 * (k : ℝ) ^ 2)) =
        (s : ℝ) + 1 - ((s : ℝ) + 1) / (2 * (k : ℝ)) := by
      rw [hn_real]
      field_simp
    have hpos_term : 0 < ((s : ℝ) + 1) / (2 * (k : ℝ)) := by positivity
    linarith
  have hs_ub : (s : ℝ) ≤ ((n : ℝ) - (k : ℝ) + 1) / (k : ℝ) := by
    have hn_real : (n : ℝ) = (k : ℝ) * (s : ℝ) + (k : ℝ) := by
      push_cast [n]
      ring
    rw [le_div_iff₀ hkpos, hn_real]
    linarith
  have hk_le_ks : k ≤ k * s := Nat.le_mul_of_pos_right k hs_pos
  have hEU : E ⊆ U := finInitialSegment_mono (by omega)
  have hEk : #E = k := card_finInitialSegment_of_le (by omega)
  have hE_mem : E ∈ U.powersetCard k := mem_powersetCard.mpr ⟨hEU, hEk⟩
  have hsz : (ℱ : Set (Finset (Fin n))).Sized k := fun A hA ↦
    (mem_powersetCard.mp (mem_erase.mp hA).2).2
  have hsub_cl : ℱ ⊆ finMatchingClique n k s := by
    intro A hA
    rw [mem_finMatchingClique]
    obtain ⟨hAU, hAk⟩ := mem_powersetCard.mp (mem_erase.mp hA).2
    refine ⟨hAk, fun i hiA ↦ ?_⟩
    have hiU : i ∈ U := hAU hiA
    rw [mem_finInitialSegment] at hiU
    have hmul : k * (s + 1) - 1 = k * s + k - 1 := by ring_nf
    omega
  have hm : setMatchingNum ℱ ≤ s :=
    (setMatchingNum_mono hsub_cl).trans (setMatchingNum_finMatchingClique_le n k s (by omega))
  have hnot_sat : ¬ IsSetMatchingSaturated k s ℱ := by
    intro hsat
    have hE_not : E ∉ ℱ := notMem_erase E _
    have hE_cl : E ∈ finMatchingClique n k s := by
      rw [mem_finMatchingClique]
      refine ⟨hEk, fun i hi ↦ ?_⟩
      have hi' := mem_finInitialSegment.mp hi
      have hmul : k * (s + 1) - 1 = k * s + k - 1 := by ring_nf
      omega
    have hins_eq := (isSetMatchingSaturated_iff.mp hsat).2.2 hEk hE_not
    have hins_sub : insert E ℱ ⊆ finMatchingClique n k s := insert_subset hE_cl hsub_cl
    have hins_le : setMatchingNum (insert E ℱ) ≤ s :=
      (setMatchingNum_mono hins_sub).trans (setMatchingNum_finMatchingClique_le n k s (by omega))
    omega
  have hUcard : #U = k * s + k - 2 := card_finInitialSegment_of_le (by omega)
  have hcl : setCliqueNum k ℱ = k * s + k - 3 := by
    refine le_antisymm ?_ ?_
    · rw [setCliqueNum_le_iff]
      intro V hV
      by_contra hgt
      by_cases hVU : V ⊆ U
      · have hVcard : #V = k * s + k - 2 := le_antisymm (hUcard ▸ card_le_card hVU) (by omega)
        have hVU_eq : V = U := eq_of_subset_of_card_le hVU (by omega)
        have hE_mem_V : E ∈ ℱ := isSetClique_iff.mp hV (hVU_eq ▸ hEU) hEk
        exact notMem_erase E _ hE_mem_V
      · rw [not_subset] at hVU
        obtain ⟨v, hvV, hvnotU⟩ := hVU
        have hcard_er : k - 1 ≤ #(V.erase v) := by
          rw [card_erase_of_mem hvV]
          omega
        obtain ⟨A, hAV, hAk⟩ := exists_subset_card_eq hcard_er
        have hvnotA : v ∉ A := fun hmem ↦ (mem_erase.mp (hAV hmem)).1 rfl
        let B := insert v A
        have hBV : B ⊆ V := insert_subset hvV (hAV.trans (erase_subset v V))
        have hBk : #B = k := by
          rw [card_insert_of_notMem hvnotA, hAk]
          omega
        have hBcl := isSetClique_iff.mp hV hBV hBk
        have hBU := (mem_powersetCard.mp (mem_erase.mp hBcl).2).1
        exact hvnotU (hBU (mem_insert_self v A))
    · let W := U.erase ⟨0, by omega⟩
      have h0U : (⟨0, by omega⟩ : Fin n) ∈ U := by
        rw [mem_finInitialSegment]
        change 0 < k * s + k - 2
        omega
      have hWcard : #W = k * s + k - 3 := by
        rw [card_erase_of_mem h0U, hUcard]
        omega
      have hWcl : IsSetClique k ℱ W := by
        refine isSetClique_iff.mpr fun A hAW hAk ↦ ?_
        refine mem_erase.mpr ⟨?_, mem_powersetCard.mpr ⟨hAW.trans (erase_subset _ _), hAk⟩⟩
        intro hAE
        have h0E : (⟨0, by omega⟩ : Fin n) ∈ E := by
          rw [mem_finInitialSegment]
          change 0 < k
          omega
        exact notMem_erase _ _ (hAW (hAE ▸ h0E))
      calc k * s + k - 3 = #W := hWcard.symm
        _ ≤ setCliqueNum k ℱ := card_le_setCliqueNum_of_isSetClique hWcl
  have hcl_le : setCliqueNum k ℱ ≤ k * s + k - 3 := hcl.le
  have hcl_lb : (1 - ε) * ((k * s : ℕ) : ℝ) ≤ (setCliqueNum k ℱ : ℝ) := by
    rw [hcl]
    have hks_ge : k * s + k ≥ 3 := by omega
    have hcast : ((k * s + k - 3 : ℕ) : ℝ) = ((k * s : ℕ) : ℝ) + (k : ℝ) - 3 := by
      rw [Nat.cast_sub hks_ge, Nat.cast_add]
      norm_num
    rw [hcast]
    have hk3 : (3 : ℝ) ≤ (k : ℝ) := by exact_mod_cast hk
    have hnonneg : (0 : ℝ) ≤ ((k * s : ℕ) : ℝ) := by positivity
    have h1e : 1 - ε ≤ 1 := by linarith
    nlinarith
  have hcard : #ℱ = (k * s + k - 2).choose k - 1 := by
    rw [card_erase_of_mem hE_mem, card_powersetCard, hUcard]
  have hpow_pos : 1 ≤ (k * s + k - 2).choose k := Nat.choose_pos (by omega)
  have hpascal : (k * s + k - 1).choose k =
      (k * s + k - 2).choose k + (k * s + k - 2).choose (k - 1) := by
    have hm1 : k * s + k - 1 = (k * s + k - 2) + 1 := by omega
    rw [hm1, Nat.choose_succ_left _ k (by omega)]
    ring
  have hchoose_le : (k * s + k - 2).choose (k - 1) ≤ n.choose (k - 1) :=
    Nat.choose_le_choose (k - 1) (by omega)
  have hcard_real : (#ℱ : ℝ) = ((k * s + k - 2).choose k : ℝ) - 1 := by
    rw [hcard, Nat.cast_sub hpow_pos, Nat.cast_one]
  have hpascal_real : ((k * s + k - 1).choose k : ℝ) =
      ((k * s + k - 2).choose k : ℝ) + ((k * s + k - 2).choose (k - 1) : ℝ) := by
    exact_mod_cast hpascal
  have hchoose_le_real : ((k * s + k - 2).choose (k - 1) : ℝ) ≤ (n.choose (k - 1) : ℝ) :=
    Nat.cast_le.mpr hchoose_le
  obtain ⟨_, _, hratio⟩ := hs₀ s hs_ge
  have hε_coeff : 2 + 8 * ε * (k : ℝ) ^ 4 ≤ 2.08 := by
    have hmul : ε * (k : ℝ) ^ 4 ≤ 1 / 100 := by
      have hk4_pos : (0 : ℝ) < (k : ℝ) ^ 4 := pow_pos hkpos 4
      calc ε * (k : ℝ) ^ 4 ≤ (1 / (100 * (k : ℝ) ^ 4)) * (k : ℝ) ^ 4 :=
            mul_le_mul_of_nonneg_right hε_le hk4_pos.le
        _ = 1 / 100 := by field_simp
    linarith
  have hnchoose_pos : (0 : ℝ) ≤ (n.choose (k - 1) : ℝ) := by positivity
  have h208 : (2 + 8 * ε * (k : ℝ) ^ 4) * (n.choose (k - 1) : ℝ) ≤
      (2.08 : ℝ) * (n.choose (k - 1) : ℝ) :=
    mul_le_mul_of_nonneg_right hε_coeff hnchoose_pos
  have hn_ge_39 : 39 ≤ n := by
    have h1 : 3 * 12 ≤ k * s := Nat.mul_le_mul hk hs_12
    omega
  have hchoose_ge_50 : 50 ≤ n.choose (k - 1) := by
    have h2r : 2 * (k - 1) ≤ n := by
      have hk12 : 2 * (k - 1) ≤ 12 * k := by omega
      have hks12 : 12 * k ≤ k * s := by
        rw [Nat.mul_comm 12 k]
        exact Nat.mul_le_mul_left k hs_12
      omega
    have h2le : n.choose 2 ≤ n.choose (k - 1) :=
      choose_ge_two_of_two_le_le_half (by omega) h2r
    have h39c : Nat.choose 39 2 ≤ n.choose 2 := Nat.choose_le_choose 2 hn_ge_39
    have hval : 50 ≤ Nat.choose 39 2 := by decide
    omega
  have h1_le_choose : (1 : ℝ) ≤ 0.02 * (n.choose (k - 1) : ℝ) := by
    have : (50 : ℝ) ≤ (n.choose (k - 1) : ℝ) := by exact_mod_cast hchoose_ge_50
    linarith
  refine ⟨n, s, ℱ, hn_gt, hs_lb, hs_ub, hsz, hm, hnot_sat, hcl_lb, hcl_le, ?_⟩
  linarith

end BoundaryAndSharpness

/-! ### 2. Guo–Lu–Peng / Łuczak–Mieczkowska saturated clique bound -/

section SaturatedCliqueBound

universe u

private lemma pow_one_sub_inv_mono {m : ℕ} (hm : 2 ≤ m) :
    (1 - 1 / (m : ℝ)) ^ m ≤ (1 - 1 / ((m + 1 : ℕ) : ℝ)) ^ (m + 1) := by
  have hm2 : (2 : ℝ) ≤ (m : ℝ) := by exact_mod_cast hm
  have hm_pos : (0 : ℝ) < (m : ℝ) := by linarith
  have hm1_pos : (0 : ℝ) < (m : ℝ) + 1 := by linarith
  have hsq_pos : (0 : ℝ) < (m : ℝ) ^ 2 - 1 := by nlinarith
  set x : ℝ := 1 / ((m : ℝ) ^ 2 - 1)
  have hx_pos : 0 < x := div_pos one_pos hsq_pos
  have hbern : 1 + (m : ℝ) * x ≤ (1 + x) ^ m :=
    one_add_mul_le_pow (by linarith) m
  have hstep : ((m : ℝ) + 1) / (m : ℝ) ≤ 1 + (m : ℝ) * x := by
    simp only [x]
    rw [div_le_iff₀ hm_pos]
    have hmul : (1 + (m : ℝ) * (1 / ((m : ℝ) ^ 2 - 1))) * (m : ℝ) - ((m : ℝ) + 1) =
        1 / ((m : ℝ) ^ 2 - 1) := by
      field_simp
      ring
    linarith [hx_pos]
  have hbase1 : 1 - 1 / (m : ℝ) = ((m : ℝ) - 1) / (m : ℝ) := by
    field_simp
  have hbase2 : 1 - 1 / ((m + 1 : ℕ) : ℝ) = (m : ℝ) / ((m : ℝ) + 1) := by
    push_cast
    field_simp
    ring
  have hprod : (m : ℝ) / ((m : ℝ) + 1) = (((m : ℝ) - 1) / (m : ℝ)) * (1 + x) := by
    simp only [x]
    field_simp
    ring
  have hnonneg : 0 ≤ (((m : ℝ) - 1) / (m : ℝ)) ^ m * ((m : ℝ) / ((m : ℝ) + 1)) := by
    have hdiv_nn : 0 ≤ ((m : ℝ) - 1) / (m : ℝ) := div_nonneg (by linarith) hm_pos.le
    positivity
  have hle := mul_le_mul_of_nonneg_right (hstep.trans hbern) hnonneg
  have hlhs : (((m : ℝ) + 1) / (m : ℝ)) *
      ((((m : ℝ) - 1) / (m : ℝ)) ^ m * ((m : ℝ) / ((m : ℝ) + 1))) =
      (((m : ℝ) - 1) / (m : ℝ)) ^ m := by
    field_simp
  have hrhs : (1 + x) ^ m *
      ((((m : ℝ) - 1) / (m : ℝ)) ^ m * ((m : ℝ) / ((m : ℝ) + 1))) =
      ((m : ℝ) / ((m : ℝ) + 1)) ^ (m + 1) := by
    rw [pow_succ, ← mul_assoc, ← mul_pow, mul_comm (1 + x), ← hprod]
  rw [hbase1, hbase2]
  linarith

private lemma pow_one_sub_inv_ge_six {m : ℕ} (hm : 6 ≤ m) :
    ((5 : ℝ) / 6) ^ 6 ≤ (1 - 1 / (m : ℝ)) ^ m := by
  induction m with
  | zero => omega
  | succ m ih =>
    rcases eq_or_lt_of_le hm with h6 | hgt
    · have hm5 : m = 5 := by omega
      subst hm5
      norm_num
    · have hm6 : 6 ≤ m := by omega
      exact (ih hm6).trans (pow_one_sub_inv_mono (by omega))

private lemma pow_one_sub_inv_two_mul_ge {k : ℕ} (hk : 3 ≤ k) :
    (125 : ℝ) / 216 ≤ (1 - 1 / (2 * (k : ℝ))) ^ (k - 1) := by
  have hk3 : (3 : ℝ) ≤ (k : ℝ) := by exact_mod_cast hk
  have h6 := pow_one_sub_inv_ge_six (m := 2 * k) (by omega)
  have hcast : ((2 * k : ℕ) : ℝ) = 2 * (k : ℝ) := by
    push_cast
    ring
  rw [hcast] at h6
  set b : ℝ := 1 - 1 / (2 * (k : ℝ))
  have hb_pos : 0 < b := by
    have hdiv : 1 / (2 * (k : ℝ)) ≤ 1 / 6 :=
      one_div_le_one_div_of_le (by norm_num) (by linarith)
    linarith
  have hb_le1 : b ≤ 1 := by
    have hdiv_pos : 0 ≤ 1 / (2 * (k : ℝ)) := by positivity
    linarith
  have hsq : ((125 : ℝ) / 216) ^ 2 ≤ (b ^ k) ^ 2 := by
    have h56 : ((125 : ℝ) / 216) ^ 2 = ((5 : ℝ) / 6) ^ 6 := by norm_num
    have hpow : b ^ (2 * k) = (b ^ k) ^ 2 := by
      rw [Nat.mul_comm 2 k, pow_mul]
    linarith
  have hbk_ge : (125 : ℝ) / 216 ≤ b ^ k := by
    have hbk_nn : 0 ≤ b ^ k := pow_nonneg hb_pos.le k
    by_contra hlt
    nlinarith
  have hbk_le : b ^ k ≤ b ^ (k - 1) := by
    have hk_eq : k = (k - 1) + 1 := by omega
    have hpow_nn : 0 ≤ b ^ (k - 1) := pow_nonneg hb_pos.le (k - 1)
    have hsucc : b ^ k = b ^ (k - 1) * b := by
      conv_lhs => rw [hk_eq, pow_succ]
    nlinarith
  exact hbk_ge.trans hbk_le

private lemma choose_pred_pred_le_real {n k : ℕ} (hk : 3 ≤ k) (hn : 1 ≤ n) :
    ((n - 1).choose (k - 2) : ℝ) ≤ ((k : ℝ) / (n : ℝ)) * (n.choose (k - 1) : ℝ) := by
  have hnat : n.choose (k - 1) * (k - 1) = (n - 1).choose (k - 2) * n := by
    rcases lt_or_ge (n - 1) (k - 2) with hlt | hge
    · have h1 : (n - 1).choose (k - 2) = 0 := Nat.choose_eq_zero_of_lt hlt
      have h2 : n.choose (k - 1) = 0 := Nat.choose_eq_zero_of_lt (by omega)
      simp [h1, h2]
    · let m := n - 1
      let r := k - 2
      have hn_eq : n = m + 1 := by omega
      have hk_eq : k - 1 = r + 1 := by omega
      rw [hn_eq, hk_eq]
      have hpasc : (m + 1).choose (r + 1) = m.choose r + m.choose (r + 1) := rfl
      have hstep := Nat.choose_succ_right_eq m r
      have hmr : m - r + (r + 1) = m + 1 := by omega
      calc (m + 1).choose (r + 1) * (r + 1)
          = m.choose (r + 1) * (r + 1) + m.choose r * (r + 1) := by
            rw [hpasc]
            ring
        _ = m.choose r * (m - r) + m.choose r * (r + 1) := by rw [hstep]
        _ = m.choose r * (m - r + (r + 1)) := by ring
        _ = m.choose r * (m + 1) := by rw [hmr]
  have hreal : (n.choose (k - 1) : ℝ) * ((k - 1 : ℕ) : ℝ) =
      ((n - 1).choose (k - 2) : ℝ) * (n : ℝ) := by exact_mod_cast hnat
  have hn_pos : (0 : ℝ) < (n : ℝ) := by exact_mod_cast hn
  have hk_le : ((k - 1 : ℕ) : ℝ) ≤ (k : ℝ) := by exact_mod_cast Nat.sub_le k 1
  have hnn : (0 : ℝ) ≤ (n.choose (k - 1) : ℝ) := by positivity
  rw [div_mul_eq_mul_div, le_div_iff₀ hn_pos]
  calc ((n - 1).choose (k - 2) : ℝ) * (n : ℝ)
      = ((k - 1 : ℕ) : ℝ) * (n.choose (k - 1) : ℝ) := by linarith
    _ ≤ (k : ℝ) * (n.choose (k - 1) : ℝ) := mul_le_mul_of_nonneg_right hk_le hnn

private lemma mul_choose_pred_eq {ω k : ℕ} (hk : 3 ≤ k) (hkω : k ≤ ω) :
    (ω : ℝ) * ((ω - 1).choose (k - 1) : ℝ) =
      ((ω - (k - 1) : ℕ) : ℝ) * (ω.choose (k - 1) : ℝ) := by
  let m := ω - 1
  let r := k - 2
  have hpasc : (m + 1).choose (r + 1) = m.choose r + m.choose (r + 1) := rfl
  have hstep := Nat.choose_succ_right_eq m r
  have h1 : (m + 1).choose (r + 1) * (r + 1) = m.choose r * (m + 1) := by
    have hmr : m - r + (r + 1) = m + 1 := by omega
    calc (m + 1).choose (r + 1) * (r + 1)
        = m.choose (r + 1) * (r + 1) + m.choose r * (r + 1) := by
          rw [hpasc]
          ring
      _ = m.choose r * (m - r) + m.choose r * (r + 1) := by rw [hstep]
      _ = m.choose r * (m - r + (r + 1)) := by ring
      _ = m.choose r * (m + 1) := by rw [hmr]
  have h2 : (m + 1) * m.choose (r + 1) * (r + 1) =
      (m - r) * (m + 1).choose (r + 1) * (r + 1) := by
    calc (m + 1) * m.choose (r + 1) * (r + 1)
        = (m + 1) * (m.choose (r + 1) * (r + 1)) := by ring
      _ = (m + 1) * (m.choose r * (m - r)) := by rw [hstep]
      _ = (m - r) * (m.choose r * (m + 1)) := by ring
      _ = (m - r) * ((m + 1).choose (r + 1) * (r + 1)) := by rw [h1]
      _ = (m - r) * (m + 1).choose (r + 1) * (r + 1) := by ring
  have h3 : (m + 1) * m.choose (r + 1) = (m - r) * (m + 1).choose (r + 1) :=
    Nat.eq_of_mul_eq_mul_right (by omega : 0 < r + 1) h2
  have hm_eq : m + 1 = ω := by omega
  have hr_eq : r + 1 = k - 1 := by omega
  have hmr_eq : m - r = ω - (k - 1) := by omega
  rw [hm_eq, hr_eq, hmr_eq] at h3
  exact_mod_cast h3

private lemma saturated_clique_real_bound
    {k s n ω r a t f : ℕ} {ε : ℝ}
    (hk : 3 ≤ k) (hn2 : 2 ≤ n) (hkω : k ≤ ω) (hω_le_n : ω ≤ n)
    (hr2 : 2 ≤ r) (ht_le : t ≤ r) (ha_le_ω : a ≤ ω)
    (hε_pos : 0 < ε) (hεk3 : ε * (k : ℝ) ^ 3 < 1 / 1000)
    (hεk : ε * (k : ℝ) < 1 / 1000) (hε_small : ε < 1 / 1000)
    (hk_lt_eps_n : (100000 : ℝ) * (k : ℝ) < ε * (n : ℝ))
    (hks_lb : (n : ℝ) * (1 - 1 / (2 * (k : ℝ))) - (k : ℝ) < (k : ℝ) * (s : ℝ))
    (hω_lb_mul : (1 - ε) * ((k : ℝ) * (s : ℝ)) ≤ (ω : ℝ))
    (hω_gt_1000k : (1000 : ℝ) * (k : ℝ) < (ω : ℝ))
    (hr_ub_n : (r : ℝ) ≤ 2 * ε * (n : ℝ))
    (hcomb : f + r * ω.choose (k - 1) + t * (ω - 1).choose (k - 1) ≤
      (k * s + k - 1).choose k + t * (n - 1).choose (k - 1) +
        k ^ 2 * r ^ 2 * (n - 1).choose (k - 2)) :
    (f : ℝ) ≤ ((k * s + k - 1).choose k : ℝ) -
      (3.98 : ℝ) * (a.choose (k - 1) : ℝ) +
      (2 + 8 * ε * (k : ℝ) ^ 4) * (n.choose (k - 1) : ℝ) := by
  have hk3 : (3 : ℝ) ≤ (k : ℝ) := by exact_mod_cast hk
  have hn_pos : (0 : ℝ) < (n : ℝ) := by exact_mod_cast (by omega : 0 < n)
  have hcomb_r : (f : ℝ) + (r : ℝ) * (ω.choose (k - 1) : ℝ) +
      (t : ℝ) * ((ω - 1).choose (k - 1) : ℝ) ≤
      ((k * s + k - 1).choose k : ℝ) + (t : ℝ) * ((n - 1).choose (k - 1) : ℝ) +
      (k : ℝ) ^ 2 * (r : ℝ) ^ 2 * ((n - 1).choose (k - 2) : ℝ) := by
    exact_mod_cast hcomb
  have hc_ω1_le_n1 : ((ω - 1).choose (k - 1) : ℝ) ≤ ((n - 1).choose (k - 1) : ℝ) := by
    exact_mod_cast Nat.choose_le_choose (k - 1) (by omega)
  have hc_n1_le_n : ((n - 1).choose (k - 1) : ℝ) ≤ (n.choose (k - 1) : ℝ) := by
    exact_mod_cast Nat.choose_le_choose (k - 1) (by omega)
  have ht_r : (t : ℝ) ≤ (r : ℝ) := by exact_mod_cast ht_le
  have ht_term : (t : ℝ) * (((n - 1).choose (k - 1) : ℝ) - ((ω - 1).choose (k - 1) : ℝ)) ≤
      (r : ℝ) * ((n.choose (k - 1) : ℝ) - ((ω - 1).choose (k - 1) : ℝ)) := by
    calc (t : ℝ) * (((n - 1).choose (k - 1) : ℝ) - ((ω - 1).choose (k - 1) : ℝ))
        ≤ (r : ℝ) * (((n - 1).choose (k - 1) : ℝ) - ((ω - 1).choose (k - 1) : ℝ)) :=
          mul_le_mul_of_nonneg_right ht_r (by linarith)
      _ ≤ (r : ℝ) * ((n.choose (k - 1) : ℝ) - ((ω - 1).choose (k - 1) : ℝ)) :=
          mul_le_mul_of_nonneg_left (by linarith) (by positivity)
  have herr_bound :
      (k : ℝ) ^ 2 * (r : ℝ) ^ 2 * ((n - 1).choose (k - 2) : ℝ) ≤
        ((k : ℝ) ^ 3 * (r : ℝ) ^ 2 / (n : ℝ)) * (n.choose (k - 1) : ℝ) := by
    have hch := choose_pred_pred_le_real hk (by omega : 1 ≤ n)
    have hkr_nn : 0 ≤ (k : ℝ) ^ 2 * (r : ℝ) ^ 2 := by positivity
    calc (k : ℝ) ^ 2 * (r : ℝ) ^ 2 * ((n - 1).choose (k - 2) : ℝ)
        ≤ ((k : ℝ) ^ 2 * (r : ℝ) ^ 2) * (((k : ℝ) / (n : ℝ)) * (n.choose (k - 1) : ℝ)) :=
          mul_le_mul_of_nonneg_left hch hkr_nn
      _ = ((k : ℝ) ^ 3 * (r : ℝ) ^ 2 / (n : ℝ)) * (n.choose (k - 1) : ℝ) := by ring
  have hω_a_bound :
      (3.98 : ℝ) * (a.choose (k - 1) : ℝ) ≤
        2 * (ω.choose (k - 1) : ℝ) + 2 * ((ω - 1).choose (k - 1) : ℝ) := by
    have hid := mul_choose_pred_eq hk hkω
    have hsub_cast : ((ω - (k - 1) : ℕ) : ℝ) = (ω : ℝ) - (k : ℝ) + 1 := by
      have hk1 : ((k - 1 : ℕ) : ℝ) = (k : ℝ) - 1 := by
        rw [Nat.cast_sub (by omega : 1 ≤ k), Nat.cast_one]
      rw [Nat.cast_sub (by omega : k - 1 ≤ ω), hk1]
      ring
    have h995 : (0.995 : ℝ) * (ω : ℝ) ≤ ((ω - (k - 1) : ℕ) : ℝ) := by linarith
    have hcω_nn : (0 : ℝ) ≤ (ω.choose (k - 1) : ℝ) := by positivity
    have hmul_c : ((0.995 : ℝ) * (ω : ℝ)) * (ω.choose (k - 1) : ℝ) ≤
        ((ω - (k - 1) : ℕ) : ℝ) * (ω.choose (k - 1) : ℝ) :=
      mul_le_mul_of_nonneg_right h995 hcω_nn
    have hω_pos : (0 : ℝ) < (ω : ℝ) := by linarith
    have hω1_ge : (0.995 : ℝ) * (ω.choose (k - 1) : ℝ) ≤ ((ω - 1).choose (k - 1) : ℝ) := by
      refine le_of_mul_le_mul_left ?_ hω_pos
      linarith
    have ha_le_cω : (a.choose (k - 1) : ℝ) ≤ (ω.choose (k - 1) : ℝ) := by
      exact_mod_cast Nat.choose_le_choose (k - 1) ha_le_ω
    linarith
  have hω1_n_bound : (0.57 : ℝ) * (n.choose (k - 1) : ℝ) ≤ ((ω - 1).choose (k - 1) : ℝ) := by
    have hrat := real_choose_ratio_bound (a := ω - 1) (n := n) (r := k - 1)
      (by omega) (by omega) (by omega)
    have hnum_eq : ((ω - 1 : ℕ) : ℝ) - ((k - 1 : ℕ) : ℝ) = (ω : ℝ) - (k : ℝ) := by
      rw [Nat.cast_sub (by omega : 1 ≤ ω), Nat.cast_sub (by omega : 1 ≤ k)]
      ring
    have hb_ge : (5 : ℝ) / 6 ≤ 1 - 1 / (2 * (k : ℝ)) := by
      have hdiv : 1 / (2 * (k : ℝ)) ≤ 1 / 6 :=
        one_div_le_one_div_of_le (by norm_num) (by linarith)
      linarith
    have hrat_lb : (1 - 2 * ε) * (1 - 1 / (2 * (k : ℝ))) ≤
        (((ω - 1 : ℕ) : ℝ) - ((k - 1 : ℕ) : ℝ)) / (n : ℝ) := by
      rw [hnum_eq, le_div_iff₀ hn_pos]
      have h1e_pos : 0 < 1 - ε := by linarith
      have hω_from_n :
          (1 - ε) * ((n : ℝ) * (1 - 1 / (2 * (k : ℝ))) - (k : ℝ)) < (ω : ℝ) := by
        have hlt := mul_lt_mul_of_pos_left hks_lb h1e_pos
        linarith
      have hdiff1 : 2 * (k : ℝ) ≤ (1 - 1 / (2 * (k : ℝ))) * (ε * (n : ℝ)) := by
        have hmul := mul_le_mul_of_nonneg_right hb_ge (by positivity : 0 ≤ ε * (n : ℝ))
        linarith
      have hdiff2 : (2 - ε) * (k : ℝ) ≤ 2 * (k : ℝ) := by
        have heq : (2 - ε) * (k : ℝ) = 2 * (k : ℝ) - ε * (k : ℝ) := by ring
        have hpos : 0 ≤ ε * (k : ℝ) := by positivity
        linarith
      have hident :
          (1 - ε) * ((n : ℝ) * (1 - 1 / (2 * (k : ℝ))) - (k : ℝ)) - (k : ℝ) -
            (1 - 2 * ε) * (1 - 1 / (2 * (k : ℝ))) * (n : ℝ) =
            (1 - 1 / (2 * (k : ℝ))) * (ε * (n : ℝ)) - (2 - ε) * (k : ℝ) := by
        ring
      linarith
    have hbase_nn : 0 ≤ (1 - 2 * ε) * (1 - 1 / (2 * (k : ℝ))) :=
      mul_nonneg (by linarith) (by linarith)
    have hpow_le : ((1 - 2 * ε) * (1 - 1 / (2 * (k : ℝ)))) ^ (k - 1) ≤
        ((((ω - 1 : ℕ) : ℝ) - ((k - 1 : ℕ) : ℝ)) / (n : ℝ)) ^ (k - 1) :=
      pow_le_pow_left₀ hbase_nn hrat_lb (k - 1)
    have hbern := bernoulli_one_sub_mul_le_pow (t := 2 * ε) (by linarith) (k - 1)
    have hk1_le : ((k - 1 : ℕ) : ℝ) ≤ (k : ℝ) := by exact_mod_cast Nat.sub_le k 1
    have h12e_ge : (0.998 : ℝ) ≤ (1 - 2 * ε) ^ (k - 1) := by
      have hmul : ((k - 1 : ℕ) : ℝ) * (2 * ε) ≤ (k : ℝ) * (2 * ε) :=
        mul_le_mul_of_nonneg_right hk1_le (by positivity)
      linarith
    have hb_pow_ge : (125 : ℝ) / 216 ≤ (1 - 1 / (2 * (k : ℝ))) ^ (k - 1) :=
      pow_one_sub_inv_two_mul_ge hk
    have h057_le : (0.57 : ℝ) ≤ ((1 - 2 * ε) * (1 - 1 / (2 * (k : ℝ)))) ^ (k - 1) := by
      rw [mul_pow]
      have hprod := mul_le_mul h12e_ge hb_pow_ge (by norm_num) (by linarith)
      have hnum : (0.57 : ℝ) ≤ (0.998 : ℝ) * ((125 : ℝ) / 216) := by norm_num
      exact hnum.trans hprod
    have hcn_nn : (0 : ℝ) ≤ (n.choose (k - 1) : ℝ) := by positivity
    have hmul := mul_le_mul_of_nonneg_right (h057_le.trans hpow_le) hcn_nn
    exact hmul.trans hrat
  have hω_n_bound : (0.57 : ℝ) * (n.choose (k - 1) : ℝ) ≤ (ω.choose (k - 1) : ℝ) := by
    have hc_le : ((ω - 1).choose (k - 1) : ℝ) ≤ (ω.choose (k - 1) : ℝ) := by
      exact_mod_cast Nat.choose_le_choose (k - 1) (Nat.sub_le ω 1)
    exact hω1_n_bound.trans hc_le
  obtain ⟨u, rfl⟩ : ∃ u : ℕ, r = 2 + u := ⟨r - 2, by omega⟩
  have hr_eq : ((2 + u : ℕ) : ℝ) = 2 + (u : ℝ) := by
    push_cast
    ring
  have hcn_nn : (0 : ℝ) ≤ (n.choose (k - 1) : ℝ) := by positivity
  have htail :
      (u : ℝ) * ((n.choose (k - 1) : ℝ) - (ω.choose (k - 1) : ℝ) -
        ((ω - 1).choose (k - 1) : ℝ)) +
        (k : ℝ) ^ 2 * ((2 + u : ℕ) : ℝ) ^ 2 * ((n - 1).choose (k - 2) : ℝ) ≤
        (8 * ε * (k : ℝ) ^ 4) * (n.choose (k - 1) : ℝ) := by
    rcases eq_or_ne u 0 with rfl | hune
    · have hr_two : ((2 + 0 : ℕ) : ℝ) = 2 := by norm_num
      have hcoef : (k : ℝ) ^ 3 * ((2 + 0 : ℕ) : ℝ) ^ 2 / (n : ℝ) ≤ 8 * ε * (k : ℝ) ^ 4 := by
        rw [hr_two, div_le_iff₀ hn_pos]
        have hk1 : (1 : ℝ) ≤ (k : ℝ) := by linarith
        have h1_lt : (1 : ℝ) < ε * (n : ℝ) := by linarith
        have hk3_nn : (0 : ℝ) ≤ (k : ℝ) ^ 3 := by positivity
        have hk34 : (k : ℝ) ^ 3 * 1 ≤ (k : ℝ) ^ 3 * (k : ℝ) :=
          mul_le_mul_of_nonneg_left hk1 hk3_nn
        have hk4_eq : (k : ℝ) ^ 4 = (k : ℝ) ^ 3 * (k : ℝ) := by ring
        have hk3_le_k4 : 4 * (k : ℝ) ^ 3 ≤ 8 * (k : ℝ) ^ 4 := by linarith
        have hmul := mul_le_mul_of_nonneg_left h1_lt.le (by positivity : 0 ≤ 8 * (k : ℝ) ^ 4)
        have heq : 8 * (k : ℝ) ^ 4 * (ε * (n : ℝ)) = 8 * ε * (k : ℝ) ^ 4 * (n : ℝ) := by ring
        linarith
      have herr_le := herr_bound.trans (mul_le_mul_of_nonneg_right hcoef hcn_nn)
      have hu_zero : ((0 : ℕ) : ℝ) = 0 := by norm_num
      rw [hu_zero]
      linarith
    · have hu1 : (1 : ℝ) ≤ (u : ℝ) := by exact_mod_cast (by omega : 1 ≤ u)
      have hr_le_3u : ((2 + u : ℕ) : ℝ) ≤ 3 * (u : ℝ) := by linarith
      have hrsq : ((2 + u : ℕ) : ℝ) ^ 2 ≤ (2 * ε * (n : ℝ)) * (3 * (u : ℝ)) := by
        calc ((2 + u : ℕ) : ℝ) ^ 2
            = ((2 + u : ℕ) : ℝ) * ((2 + u : ℕ) : ℝ) := by ring
          _ ≤ (2 * ε * (n : ℝ)) * (3 * (u : ℝ)) :=
              mul_le_mul hr_ub_n hr_le_3u (by positivity) (by positivity)
      have hcoef_u :
          (k : ℝ) ^ 3 * ((2 + u : ℕ) : ℝ) ^ 2 / (n : ℝ) ≤ (0.01 : ℝ) * (u : ℝ) := by
        rw [div_le_iff₀ hn_pos]
        have hmul1 := mul_le_mul_of_nonneg_left hrsq (by positivity : 0 ≤ (k : ℝ) ^ 3)
        have h6 : 6 * (ε * (k : ℝ) ^ 3) ≤ (0.01 : ℝ) := by linarith
        have hn_u_nn : 0 ≤ (n : ℝ) * (u : ℝ) := by positivity
        have hmul2 := mul_le_mul_of_nonneg_right h6 hn_u_nn
        have heq1 : (k : ℝ) ^ 3 * ((2 * ε * (n : ℝ)) * (3 * (u : ℝ))) =
            (6 * (ε * (k : ℝ) ^ 3)) * ((n : ℝ) * (u : ℝ)) := by ring
        have heq2 : (0.01 : ℝ) * (u : ℝ) * (n : ℝ) = (0.01 : ℝ) * ((n : ℝ) * (u : ℝ)) := by ring
        linarith
      have herr_u := herr_bound.trans (mul_le_mul_of_nonneg_right hcoef_u hcn_nn)
      have hneg_u :
          (u : ℝ) * ((n.choose (k - 1) : ℝ) - (ω.choose (k - 1) : ℝ) -
            ((ω - 1).choose (k - 1) : ℝ)) ≤
            -((0.14 : ℝ) * (u : ℝ)) * (n.choose (k - 1) : ℝ) := by
        have hdiff : (n.choose (k - 1) : ℝ) - (ω.choose (k - 1) : ℝ) -
            ((ω - 1).choose (k - 1) : ℝ) ≤ -(0.14 : ℝ) * (n.choose (k - 1) : ℝ) := by
          linarith
        have hmul := mul_le_mul_of_nonneg_left hdiff (by positivity : 0 ≤ (u : ℝ))
        have heq : (u : ℝ) * (-(0.14 : ℝ) * (n.choose (k - 1) : ℝ)) =
            -((0.14 : ℝ) * (u : ℝ)) * (n.choose (k - 1) : ℝ) := by ring
        linarith
      have h8_nn : 0 ≤ (8 * ε * (k : ℝ) ^ 4) * (n.choose (k - 1) : ℝ) := by positivity
      have hu_cn_nn : 0 ≤ (u : ℝ) * (n.choose (k - 1) : ℝ) := by positivity
      have heq_sum :
          -((0.14 : ℝ) * (u : ℝ)) * (n.choose (k - 1) : ℝ) +
            ((0.01 : ℝ) * (u : ℝ)) * (n.choose (k - 1) : ℝ) =
            -(0.13 : ℝ) * ((u : ℝ) * (n.choose (k - 1) : ℝ)) := by ring
      linarith
  have hsplit :
      ((2 + u : ℕ) : ℝ) * ((n.choose (k - 1) : ℝ) - (ω.choose (k - 1) : ℝ) -
        ((ω - 1).choose (k - 1) : ℝ)) =
        2 * (n.choose (k - 1) : ℝ) -
          (2 * (ω.choose (k - 1) : ℝ) + 2 * ((ω - 1).choose (k - 1) : ℝ)) +
          (u : ℝ) * ((n.choose (k - 1) : ℝ) - (ω.choose (k - 1) : ℝ) -
            ((ω - 1).choose (k - 1) : ℝ)) := by
    rw [hr_eq]
    ring
  have hrhs_split :
      (2 + 8 * ε * (k : ℝ) ^ 4) * (n.choose (k - 1) : ℝ) =
        2 * (n.choose (k - 1) : ℝ) + (8 * ε * (k : ℝ) ^ 4) * (n.choose (k - 1) : ℝ) := by
    ring
  linarith

/-- **Guo–Lu–Peng / Łuczak–Mieczkowska Saturated Hypergraph Clique Bound**: for every `k ≥ 3`,
there exists `ε₀ > 0` such that for every `0 < ε < ε₀`, there exists `n₀ > 0` such that every
`s`-matching-saturated `k`-uniform hypergraph `ℱ` on a finite type `α` with
`n₀ < Fintype.card α`, `(Fintype.card α) * (1 / k - 1 / (2 * k ^ 2)) - 1 < s`,
`s ≤ (Fintype.card α - k + 1) / k`, `(1 - ε) * (k * s) ≤ setCliqueNum k ℱ`, and
`setCliqueNum k ℱ ≤ k * s + k - 3` satisfies
`#ℱ ≤ (k * s + k - 1).choose k - 3.98 * (Nat.floor ((1 - ε) * (k * s))).choose (k - 1) +
(2 + 8 * ε * k ^ 4) * (Fintype.card α).choose (k - 1)`.

Reference: M. Guo, H. Lu, and X. Peng, *Anti-Ramsey number of matchings in 3-uniform
hypergraphs*, SIAM J. Discrete Math. **37** (2023), 1970–1987 (generalizing Lemma 2 of
T. Łuczak and K. Mieczkowska, *J. Combin. Theory Ser. A* **124** (2014), 178–194, to `k ≥ 3`). -/
theorem card_le_of_isSetMatchingSaturated_setCliqueNum_le
    (k : ℕ) (hk : 3 ≤ k) :
    ∃ ε₀ : ℝ, 0 < ε₀ ∧ ∀ ε : ℝ, 0 < ε → ε < ε₀ →
      ∃ n₀ : ℕ, 0 < n₀ ∧
        ∀ {α : Type u} [Fintype α] [DecidableEq α] {s : ℕ}
          {ℱ : Finset (Finset α)},
          n₀ < Fintype.card α →
          ((Fintype.card α : ℝ) * (1 / (k : ℝ) - 1 / (2 * (k : ℝ) ^ 2)) - 1 < (s : ℝ)) →
          (s : ℝ) ≤ ((Fintype.card α : ℝ) - (k : ℝ) + 1) / (k : ℝ) →
          IsSetMatchingSaturated k s ℱ →
          (1 - ε) * ((k * s : ℕ) : ℝ) ≤ (setCliqueNum k ℱ : ℝ) →
          setCliqueNum k ℱ ≤ k * s + k - 3 →
          (#ℱ : ℝ) ≤ ((k * s + k - 1).choose k : ℝ) -
            (3.98 : ℝ) * ((Nat.floor ((1 - ε) * ((k * s : ℕ) : ℝ))).choose (k - 1) : ℝ) +
            (2 + 8 * ε * (k : ℝ) ^ 4) * ((Fintype.card α).choose (k - 1) : ℝ) := by
  have hk3 : (3 : ℝ) ≤ (k : ℝ) := by exact_mod_cast hk
  have hk_pos : (0 : ℝ) < (k : ℝ) := by linarith
  have hk_le_k2 : (k : ℝ) ≤ (k : ℝ) ^ 2 := by nlinarith
  have hk2_le_k3 : (k : ℝ) ^ 2 ≤ (k : ℝ) ^ 3 := by
    nlinarith [show (k : ℝ) ^ 3 = (k : ℝ) ^ 2 * (k : ℝ) by ring]
  have hk3_le_k4 : (k : ℝ) ^ 3 ≤ (k : ℝ) ^ 4 := by
    nlinarith [show (k : ℝ) ^ 4 = (k : ℝ) ^ 3 * (k : ℝ) by ring,
      (by positivity : (0 : ℝ) ≤ (k : ℝ) ^ 3)]
  have hk4_le_k5 : (k : ℝ) ^ 4 ≤ (k : ℝ) ^ 5 := by
    nlinarith [show (k : ℝ) ^ 5 = (k : ℝ) ^ 4 * (k : ℝ) by ring,
      (by positivity : (0 : ℝ) ≤ (k : ℝ) ^ 4)]
  let ε₀ : ℝ := 1 / (1000 * (k : ℝ) ^ 4)
  refine ⟨ε₀, div_pos one_pos (by positivity), fun ε hε_pos hε_lt ↦ ?_⟩
  have hεk4 : ε * (k : ℝ) ^ 4 < 1 / 1000 := by
    have hmul := mul_lt_mul_of_pos_right hε_lt (by positivity : (0 : ℝ) < 1000 * (k : ℝ) ^ 4)
    have hrhs : ε₀ * (1000 * (k : ℝ) ^ 4) = 1 := by
      simp only [ε₀]
      field_simp
    linarith
  have hεk3 : ε * (k : ℝ) ^ 3 < 1 / 1000 := by
    have hle := mul_le_mul_of_nonneg_left hk3_le_k4 hε_pos.le
    linarith
  have hεk : ε * (k : ℝ) < 1 / 1000 := by
    have hk_le_k4 : (k : ℝ) ≤ (k : ℝ) ^ 4 := by linarith
    have hle := mul_le_mul_of_nonneg_left hk_le_k4 hε_pos.le
    linarith
  have hε_small : ε < 1 / 1000 := by
    have h1_le_k : (1 : ℝ) ≤ (k : ℝ) := by linarith
    have hle := mul_le_mul_of_nonneg_left h1_le_k hε_pos.le
    linarith
  obtain ⟨m₀, hm₀⟩ := exists_nat_gt ((100000 : ℝ) * (k : ℝ) ^ 5 / ε)
  refine ⟨max m₀ 2, lt_of_lt_of_le (by omega : 0 < 2) (le_max_right m₀ 2), ?_⟩
  intro α _ _ s ℱ hn hs_lb hs_ub hsat hω_lb hω_ub
  have hn2 : 2 ≤ Fintype.card α := le_trans (le_max_right m₀ 2) hn.le
  have hm₀_lt : (m₀ : ℝ) < (Fintype.card α : ℝ) := by
    exact_mod_cast lt_of_le_of_lt (le_max_left m₀ 2) hn
  have hn_eps : (100000 : ℝ) * (k : ℝ) ^ 5 < ε * (Fintype.card α : ℝ) := by
    have hdiv : (100000 : ℝ) * (k : ℝ) ^ 5 / ε < (Fintype.card α : ℝ) := hm₀.trans hm₀_lt
    have hmul := mul_lt_mul_of_pos_left hdiv hε_pos
    have heq : ε * ((100000 : ℝ) * (k : ℝ) ^ 5 / ε) = (100000 : ℝ) * (k : ℝ) ^ 5 := by
      field_simp
    linarith
  have hn_gt_k5 : (100000 : ℝ) * (k : ℝ) ^ 5 < (Fintype.card α : ℝ) := by
    have h1 : ε * (Fintype.card α : ℝ) ≤ 1 * (Fintype.card α : ℝ) :=
      mul_le_mul_of_nonneg_right (by linarith) (by positivity)
    linarith
  have hk_lt_eps_n : (100000 : ℝ) * (k : ℝ) < ε * (Fintype.card α : ℝ) := by linarith
  have hb_ge : (5 : ℝ) / 6 ≤ 1 - 1 / (2 * (k : ℝ)) := by
    have hdiv : 1 / (2 * (k : ℝ)) ≤ 1 / 6 :=
      one_div_le_one_div_of_le (by norm_num) (by linarith)
    linarith
  have hks_cast : ((k * s : ℕ) : ℝ) = (k : ℝ) * (s : ℝ) := by
    push_cast
    ring
  have hks_lb :
      (Fintype.card α : ℝ) * (1 - 1 / (2 * (k : ℝ))) - (k : ℝ) < (k : ℝ) * (s : ℝ) := by
    have hmul := mul_lt_mul_of_pos_left hs_lb hk_pos
    have hlhs :
        (k : ℝ) * ((Fintype.card α : ℝ) * (1 / (k : ℝ) - 1 / (2 * (k : ℝ) ^ 2)) - 1) =
          (Fintype.card α : ℝ) * (1 - 1 / (2 * (k : ℝ))) - (k : ℝ) := by
      field_simp
    linarith
  have hks_gt : (80000 : ℝ) * (k : ℝ) ^ 5 < (k : ℝ) * (s : ℝ) := by
    have hmul := mul_le_mul_of_nonneg_left hb_ge (by positivity : 0 ≤ (Fintype.card α : ℝ))
    linarith
  have hs_gt : (80000 : ℝ) * (k : ℝ) ^ 4 < (s : ℝ) := by
    have hk5_eq : (k : ℝ) ^ 5 = (k : ℝ) * (k : ℝ) ^ 4 := by ring
    have hrew : (k : ℝ) * ((80000 : ℝ) * (k : ℝ) ^ 4) < (k : ℝ) * (s : ℝ) := by linarith
    exact lt_of_mul_lt_mul_left hrew hk_pos.le
  have hn_lb : k * s + k - 1 ≤ Fintype.card α := by
    rw [← Nat.cast_le (α := ℝ)]
    have hcast : ((k * s + k - 1 : ℕ) : ℝ) = (k : ℝ) * (s : ℝ) + (k : ℝ) - 1 := by
      rw [Nat.cast_sub (by omega : 1 ≤ k * s + k), Nat.cast_add, hks_cast, Nat.cast_one]
    have hmul : (s : ℝ) * (k : ℝ) ≤ (Fintype.card α : ℝ) - (k : ℝ) + 1 :=
      (le_div_iff₀ hk_pos).mp hs_ub
    have hcomm : (s : ℝ) * (k : ℝ) = (k : ℝ) * (s : ℝ) := by ring
    linarith
  have hks_le_n : (k : ℝ) * (s : ℝ) ≤ (Fintype.card α : ℝ) := by
    have hle : k * s ≤ Fintype.card α := by omega
    have hle_r : ((k * s : ℕ) : ℝ) ≤ (Fintype.card α : ℝ) := Nat.cast_le.mpr hle
    linarith
  have hω_lb_mul : (1 - ε) * ((k : ℝ) * (s : ℝ)) ≤ (setCliqueNum k ℱ : ℝ) := by
    rwa [hks_cast] at hω_lb
  have hω_gt_1000k : (1000 : ℝ) * (k : ℝ) < (setCliqueNum k ℱ : ℝ) := by
    have h999 : (0.999 : ℝ) ≤ 1 - ε := by linarith
    have hmul := mul_le_mul_of_nonneg_right h999 (by positivity : 0 ≤ (k : ℝ) * (s : ℝ))
    linarith
  have hkω : k ≤ setCliqueNum k ℱ := by
    rw [← Nat.cast_le (α := ℝ)]
    linarith
  have hωr_eq :
      (setCliqueNum k ℱ : ℝ) + ((k * s + k - 1 - setCliqueNum k ℱ : ℕ) : ℝ) =
        (k : ℝ) * (s : ℝ) + (k : ℝ) - 1 := by
    have hnat : setCliqueNum k ℱ + (k * s + k - 1 - setCliqueNum k ℱ) = k * s + k - 1 := by
      omega
    have hcast :
        ((setCliqueNum k ℱ + (k * s + k - 1 - setCliqueNum k ℱ) : ℕ) : ℝ) =
          ((k * s + k - 1 : ℕ) : ℝ) := by
      exact_mod_cast hnat
    rw [Nat.cast_add, Nat.cast_sub (by omega : 1 ≤ k * s + k), Nat.cast_add,
      hks_cast, Nat.cast_one] at hcast
    exact hcast
  have hr_ub_ks :
      ((k * s + k - 1 - setCliqueNum k ℱ : ℕ) : ℝ) ≤
        ε * ((k : ℝ) * (s : ℝ)) + (k : ℝ) - 1 := by
    have hexp : (1 - ε) * ((k : ℝ) * (s : ℝ)) =
        (k : ℝ) * (s : ℝ) - ε * ((k : ℝ) * (s : ℝ)) := by ring
    linarith
  have hr_le_s : k * s + k - 1 - setCliqueNum k ℱ ≤ s := by
    rw [← Nat.cast_le (α := ℝ)]
    have hs_nn : (0 : ℝ) ≤ (s : ℝ) := by positivity
    have h1 : ε * ((k : ℝ) * (s : ℝ)) ≤ (1 / 1000) * (s : ℝ) := by
      have heq : ε * ((k : ℝ) * (s : ℝ)) = (ε * (k : ℝ)) * (s : ℝ) := by ring
      rw [heq]
      exact mul_le_mul_of_nonneg_right hεk.le hs_nn
    linarith
  have hr_ub_n :
      ((k * s + k - 1 - setCliqueNum k ℱ : ℕ) : ℝ) ≤ 2 * ε * (Fintype.card α : ℝ) := by
    have h1 : ε * ((k : ℝ) * (s : ℝ)) ≤ ε * (Fintype.card α : ℝ) :=
      mul_le_mul_of_nonneg_left hks_le_n hε_pos.le
    linarith
  have ha_le_ω : Nat.floor ((1 - ε) * ((k * s : ℕ) : ℝ)) ≤ setCliqueNum k ℱ := by
    rw [← Nat.cast_le (α := ℝ)]
    have ha_nn : 0 ≤ (1 - ε) * ((k * s : ℕ) : ℝ) :=
      mul_nonneg (by linarith) (Nat.cast_nonneg _)
    have ha_le := Nat.floor_le ha_nn
    linarith
  obtain ⟨t, ht_le, hcomb⟩ :=
    card_le_saturatedClique_combinatorial_bound hk hn2 hsat hkω hω_ub hn_lb hr_le_s
  exact saturated_clique_real_bound hk hn2 hkω (by omega) (by omega) ht_le ha_le_ω
    hε_pos hεk3 hεk hε_small hk_lt_eps_n hks_lb hω_lb_mul hω_gt_1000k hr_ub_n hcomb

/-- Existence of a positive `ε` and threshold `n₀ > 0` satisfying the Guo–Lu–Peng /
Łuczak–Mieczkowska saturated clique bound, specialized from
`Finset.card_le_of_isSetMatchingSaturated_setCliqueNum_le` at `ε = min (ε₀ / 2) (1 / 2)`. -/
theorem exists_eps_card_le_of_isSetMatchingSaturated_setCliqueNum_le
    (k : ℕ) (hk : 3 ≤ k) :
    ∃ ε : ℝ, 0 < ε ∧ ∃ n₀ : ℕ, 0 < n₀ ∧
      ∀ {α : Type u} [Fintype α] [DecidableEq α] {s : ℕ}
        {ℱ : Finset (Finset α)},
        n₀ < Fintype.card α →
        ((Fintype.card α : ℝ) * (1 / (k : ℝ) - 1 / (2 * (k : ℝ) ^ 2)) - 1 < (s : ℝ)) →
        (s : ℝ) ≤ ((Fintype.card α : ℝ) - (k : ℝ) + 1) / (k : ℝ) →
        IsSetMatchingSaturated k s ℱ →
        (1 - ε) * ((k * s : ℕ) : ℝ) ≤ (setCliqueNum k ℱ : ℝ) →
        setCliqueNum k ℱ ≤ k * s + k - 3 →
        (#ℱ : ℝ) ≤ ((k * s + k - 1).choose k : ℝ) -
          (3.98 : ℝ) * ((Nat.floor ((1 - ε) * ((k * s : ℕ) : ℝ))).choose (k - 1) : ℝ) +
          (2 + 8 * ε * (k : ℝ) ^ 4) * ((Fintype.card α).choose (k - 1) : ℝ) := by
  obtain ⟨ε₀, hε₀, hmain⟩ := card_le_of_isSetMatchingSaturated_setCliqueNum_le k hk
  let ε := min (ε₀ / 2) (1 / 2)
  have hε_pos : 0 < ε := lt_min (by linarith) (by norm_num)
  have hε_lt : ε < ε₀ := (min_le_left _ _).trans_lt (by linarith)
  exact ⟨ε, hε_pos, hmain ε hε_pos hε_lt⟩

end SaturatedCliqueBound

end Finset
