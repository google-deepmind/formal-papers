module

public import Mathlib.Combinatorics.SimpleGraph.Density
public import Mathlib.Combinatorics.SimpleGraph.Finite
public import Mathlib.Algebra.Order.Archimedean.Real.Basic

import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Data.Nat.Choose.Sum
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Hypergeometric Sampling Moments and Low-Degree Fingerprints

This module proves the hypergeometric first-moment identity and variance-at-most-mean inequality
for uniform sampling without replacement on `Finset.powersetCard`, an elementary binomial
triple-product inequality, the deterministic Chebyshev low-degree fingerprint compression theorem
for bipartite graphs, and the resulting fixed-size exception bound for one-sided sparse
lower-regularity inheritance, all under standard Lean axioms.

## Main results

* `PaperLib.SimpleGraph.sum_card_inter_powersetCard`: exact first moment of `|A ∩ F|` over
  `F ∈ S.powersetCard m`.
* `PaperLib.SimpleGraph.sum_sq_card_inter_sub_mean_le`: hypergeometric variance-at-most-mean
  inequality `∑ F ∈ S.powersetCard m, (|A ∩ F| - μ)² ≤ μ * (#S).choose m`.
* `PaperLib.SimpleGraph.choose_triple_le`: binomial triple-product bound
  `N.choose a * M.choose b * N.choose c ≤ 8 ^ s * ε₀ ^ b * N.choose s` for `a + b + c = s`,
  `2 * s ≤ N`, and `M ≤ ε₀ * N`.
* `PaperLib.SimpleGraph.exists_lowDegree_fingerprint`: every sparse witness `(S, Y')` admits an
  `m`-element fingerprint `F ⊆ S` whose low-degree neighborhood `U(F) ⊆ Y` has size at least
  `(ε'² / 8) * |Y|` and edge count at most `(α - ε' / 8) * p * |S| * |U(F)|`.
* `PaperLib.SimpleGraph.card_lowDensitySubsets_le`: fixed-size exponential bound
  `8 ^ s * ε₀ ^ t₀ * (#X).choose s` on `s`-element subsets of `X` admitting a sparse subset of `Y`.

## References

* S. Gerke, Y. Kohayakawa, V. Rödl, and A. Steger, *Small subsets inherit sparse ε-regularity*,
  J. Combin. Theory Ser. B **97**(1) (2007), 34–56, DOI `10.1016/j.jctb.2006.03.004`.
* S. Janson, T. Łuczak, and A. Ruciński, *Random Graphs*, John Wiley & Sons (2000),
  ISBN `9780471175414`, DOI `10.1002/9781118032718`.

## Tags

sparse regularity, lower-regularity inheritance, hypergeometric variance, fingerprint compression
-/

public section

open Finset

namespace PaperLib.SimpleGraph

section HypergeometricMoments

private lemma card_powersetCard_filter_mem {V : Type*} [DecidableEq V]
    {S : Finset V} {x : V} (hx : x ∈ S) {m : ℕ} (hm : 1 ≤ m) :
    #{F ∈ S.powersetCard m | x ∈ F} = (#S - 1).choose (m - 1) := by
  have heq : {F ∈ S.powersetCard m | x ∈ F} =
      ((S.erase x).powersetCard (m - 1)).image (insert x) := by
    ext F
    simp only [mem_filter, mem_powersetCard, mem_image]
    constructor
    · rintro ⟨⟨hFS, hFc⟩, hxF⟩
      refine ⟨F.erase x, ⟨erase_subset_erase x hFS, ?_⟩, insert_erase hxF⟩
      rw [card_erase_of_mem hxF, hFc]
    · rintro ⟨F', ⟨hF'S, hF'c⟩, rfl⟩
      have hxF' : x ∉ F' := fun h ↦ (mem_erase.mp (hF'S h)).1 rfl
      refine ⟨⟨insert_subset hx (hF'S.trans (erase_subset _ _)), ?_⟩, mem_insert_self x F'⟩
      rw [card_insert_of_notMem hxF', hF'c]; omega
  rw [heq, card_image_of_injOn, card_powersetCard, card_erase_of_mem hx]
  intro F₁ hF₁ F₂ hF₂ hins
  have hx₁ : x ∉ F₁ := fun h ↦ (mem_erase.mp ((mem_powersetCard.mp hF₁).1 h)).1 rfl
  have hx₂ : x ∉ F₂ := fun h ↦ (mem_erase.mp ((mem_powersetCard.mp hF₂).1 h)).1 rfl
  have := congrArg (fun s ↦ s.erase x) hins
  simpa [erase_insert hx₁, erase_insert hx₂] using this

private lemma card_powersetCard_filter_mem_pair {V : Type*} [DecidableEq V]
    {S : Finset V} {x y : V} (hx : x ∈ S) (hy : y ∈ S) (hxy : x ≠ y) {m : ℕ} (hm : 2 ≤ m) :
    #{F ∈ S.powersetCard m | x ∈ F ∧ y ∈ F} = (#S - 2).choose (m - 2) := by
  have hy' : y ∈ S.erase x := mem_erase.mpr ⟨hxy.symm, hy⟩
  have heq : {F ∈ S.powersetCard m | x ∈ F ∧ y ∈ F} =
      (((S.erase x).erase y).powersetCard (m - 2)).image (fun F' ↦ insert x (insert y F')) := by
    ext F
    simp only [mem_filter, mem_powersetCard, mem_image]
    constructor
    · rintro ⟨⟨hFS, hFc⟩, hxF, hyF⟩
      have hyFx : y ∈ F.erase x := mem_erase.mpr ⟨hxy.symm, hyF⟩
      refine ⟨(F.erase x).erase y, ⟨erase_subset_erase y (erase_subset_erase x hFS), ?_⟩, ?_⟩
      · rw [card_erase_of_mem hyFx, card_erase_of_mem hxF, hFc]; omega
      · rw [insert_erase hyFx, insert_erase hxF]
    · rintro ⟨F', ⟨hF'S, hF'c⟩, rfl⟩
      have hyF' : y ∉ F' := fun h ↦ (mem_erase.mp (hF'S h)).1 rfl
      have hxF' : x ∉ F' := fun h ↦ (mem_erase.mp (erase_subset _ _ (hF'S h))).1 rfl
      have hsub : insert x (insert y F') ⊆ S :=
        insert_subset hx
          (insert_subset hy (hF'S.trans ((erase_subset _ _).trans (erase_subset _ _))))
      refine ⟨⟨hsub, ?_⟩, mem_insert_self x _, mem_insert_of_mem (mem_insert_self y _)⟩
      rw [card_insert_of_notMem (by simp [hxy, hxF']), card_insert_of_notMem hyF', hF'c]; omega
  rw [heq, card_image_of_injOn, card_powersetCard, card_erase_of_mem hy', card_erase_of_mem hx]
  · rfl
  · intro F₁ hF₁ F₂ hF₂ hins
    have hy₁ : y ∉ F₁ := fun h ↦ (mem_erase.mp ((mem_powersetCard.mp hF₁).1 h)).1 rfl
    have hx₁ : x ∉ F₁ :=
      fun h ↦ (mem_erase.mp (erase_subset _ _ ((mem_powersetCard.mp hF₁).1 h))).1 rfl
    have hy₂ : y ∉ F₂ := fun h ↦ (mem_erase.mp ((mem_powersetCard.mp hF₂).1 h)).1 rfl
    have hx₂ : x ∉ F₂ :=
      fun h ↦ (mem_erase.mp (erase_subset _ _ ((mem_powersetCard.mp hF₂).1 h))).1 rfl
    have h1 := congrArg (fun s ↦ (s.erase x).erase y) hins
    have hx1' : x ∉ insert y F₁ := by simp [hxy, hx₁]
    have hx2' : x ∉ insert y F₂ := by simp [hxy, hx₂]
    simpa [erase_insert hx1', erase_insert hx2', erase_insert hy₁, erase_insert hy₂] using h1

/-- Exact first moment of hypergeometric sampling without replacement: for `A ⊆ S`, `1 ≤ m`, and
`1 ≤ #S`, the sum of `#(A ∩ F)` over `F ∈ S.powersetCard m` equals
`(#A * m / #S) * (#S).choose m`. -/
theorem sum_card_inter_powersetCard {V : Type*} [DecidableEq V]
    {S A : Finset V} (hAS : A ⊆ S) {m : ℕ} (hm : 1 ≤ m) (hS : 1 ≤ #S) :
    ∑ F ∈ S.powersetCard m, (#(A ∩ F) : ℝ) =
      ((#A : ℝ) * (m : ℝ) / (#S : ℝ)) * ((#S).choose m : ℝ) := by
  have hsum : ∑ F ∈ S.powersetCard m, #(A ∩ F) = #A * (#S - 1).choose (m - 1) := by
    calc ∑ F ∈ S.powersetCard m, #(A ∩ F)
        = ∑ F ∈ S.powersetCard m, ∑ x ∈ A, if x ∈ F then 1 else 0 := by
          refine sum_congr rfl fun F _ ↦ ?_
          rw [sum_boole, Nat.cast_id, filter_mem_eq_inter]
      _ = ∑ x ∈ A, #{F ∈ S.powersetCard m | x ∈ F} := by
          rw [sum_comm]; refine sum_congr rfl fun x _ ↦ ?_; rw [card_filter]
      _ = ∑ _x ∈ A, (#S - 1).choose (m - 1) :=
          sum_congr rfl fun x hx ↦ card_powersetCard_filter_mem (hAS hx) hm
      _ = #A * (#S - 1).choose (m - 1) := by rw [sum_const, smul_eq_mul]
  have hnat : #S * ∑ F ∈ S.powersetCard m, #(A ∩ F) = #A * m * (#S).choose m := by
    rw [hsum]
    obtain ⟨s', hs'⟩ := Nat.exists_eq_add_of_le' hS
    obtain ⟨m', hm'⟩ := Nat.exists_eq_add_of_le' hm
    have hch := Nat.add_one_mul_choose_eq s' m'
    rw [hs', hm']; simp only [Nat.add_sub_cancel]; nlinarith
  have hreal : (#S : ℝ) * ∑ F ∈ S.powersetCard m, (#(A ∩ F) : ℝ) =
      (#A : ℝ) * (m : ℝ) * ((#S).choose m : ℝ) := by exact_mod_cast hnat
  have hSpos : (0 : ℝ) < (#S : ℝ) := Nat.cast_pos.mpr hS
  field_simp [hSpos.ne']; linarith

/-- Variance-at-most-mean inequality for hypergeometric sampling without replacement: for `A ⊆ S`
and `2 ≤ m ≤ #S`, the sum of `(|A ∩ F| - μ)²` over `F ∈ S.powersetCard m` (where
`μ = #A * m / #S`) is at most `μ * (#S).choose m`. -/
theorem sum_sq_card_inter_sub_mean_le {V : Type*} [DecidableEq V]
    {S A : Finset V} (hAS : A ⊆ S) {m : ℕ} (hm : 2 ≤ m) (hmS : m ≤ #S) :
    ∑ F ∈ S.powersetCard m,
        ((#(A ∩ F) : ℝ) - (#A : ℝ) * (m : ℝ) / (#S : ℝ)) ^ 2 ≤
      ((#A : ℝ) * (m : ℝ) / (#S : ℝ)) * ((#S).choose m : ℝ) := by
  set μ : ℝ := (#A : ℝ) * (m : ℝ) / (#S : ℝ)
  have hS2 : 2 ≤ #S := hm.trans hmS
  have h1 : ∑ F ∈ S.powersetCard m, (#(A ∩ F) : ℝ) = μ * ((#S).choose m : ℝ) :=
    sum_card_inter_powersetCard hAS (by omega) (by omega)
  have h2nat : ∑ F ∈ S.powersetCard m, #(A ∩ F).offDiag =
      #A.offDiag * (#S - 2).choose (m - 2) := by
    calc ∑ F ∈ S.powersetCard m, #(A ∩ F).offDiag
        = ∑ F ∈ S.powersetCard m, ∑ p ∈ A.offDiag, if p.1 ∈ F ∧ p.2 ∈ F then 1 else 0 := by
          refine sum_congr rfl fun F _ ↦ ?_
          rw [sum_boole, Nat.cast_id]; congr 1; ext ⟨x, y⟩
          simp only [mem_offDiag, mem_inter, mem_filter]; tauto
      _ = ∑ p ∈ A.offDiag, #{F ∈ S.powersetCard m | p.1 ∈ F ∧ p.2 ∈ F} := by
          rw [sum_comm]; refine sum_congr rfl fun p _ ↦ ?_; rw [card_filter]
      _ = ∑ _p ∈ A.offDiag, (#S - 2).choose (m - 2) := sum_congr rfl fun p hp ↦ by
          rcases mem_offDiag.mp hp with ⟨hx, hy, hxy⟩
          exact card_powersetCard_filter_mem_pair (hAS hx) (hAS hy) hxy hm
      _ = #A.offDiag * (#S - 2).choose (m - 2) := by rw [sum_const, smul_eq_mul]
  have hchoose2 : #S * (#S - 1) * (#S - 2).choose (m - 2) = m * (m - 1) * (#S).choose m := by
    obtain ⟨s', hs'⟩ := Nat.exists_eq_add_of_le' hS2
    obtain ⟨m', hm'⟩ := Nat.exists_eq_add_of_le' hm
    have hc1 := Nat.add_one_mul_choose_eq s' m'
    have hc2 := Nat.add_one_mul_choose_eq (s' + 1) (m' + 1)
    rw [hs', hm']
    change (s' + 2) * (s' + 1) * s'.choose m' = (m' + 2) * (m' + 1) * (s' + 2).choose (m' + 2)
    nlinarith
  have hoff_cast : ∀ T : Finset V, (#T.offDiag : ℝ) = (#T : ℝ) * (#T : ℝ) - (#T : ℝ) := fun T ↦ by
    rw [offDiag_card, Nat.cast_sub (Nat.le_mul_self _), Nat.cast_mul]
  have h2sum : ∑ F ∈ S.powersetCard m, ((#(A ∩ F) : ℝ) ^ 2 - (#(A ∩ F) : ℝ)) =
      ((#A : ℝ) ^ 2 - (#A : ℝ)) * ((#S - 2).choose (m - 2) : ℝ) := by
    have hr : ∑ F ∈ S.powersetCard m, (#(A ∩ F).offDiag : ℝ) =
        (#A.offDiag : ℝ) * ((#S - 2).choose (m - 2) : ℝ) := by exact_mod_cast h2nat
    simpa only [hoff_cast, sq] using hr
  have h2le : ((#A : ℝ) ^ 2 - (#A : ℝ)) * ((#S - 2).choose (m - 2) : ℝ) ≤
      μ ^ 2 * ((#S).choose m : ℝ) := by
    have hSpos : (0 : ℝ) < (#S : ℝ) := by positivity
    have hS1pos : (0 : ℝ) < (#S : ℝ) - 1 := by
      have : (2 : ℝ) ≤ (#S : ℝ) := by exact_mod_cast hS2
      linarith
    have hch2r : (#S : ℝ) * ((#S : ℝ) - 1) * ((#S - 2).choose (m - 2) : ℝ) =
        (m : ℝ) * ((m : ℝ) - 1) * ((#S).choose m : ℝ) := by
      have hS1 : ((#S - 1 : ℕ) : ℝ) = (#S : ℝ) - 1 := by
        rw [Nat.cast_sub (by omega : 1 ≤ #S), Nat.cast_one]
      have hm1 : ((m - 1 : ℕ) : ℝ) = (m : ℝ) - 1 := by
        rw [Nat.cast_sub (by omega : 1 ≤ m), Nat.cast_one]
      have hcast : (#S : ℝ) * ((#S - 1 : ℕ) : ℝ) * ((#S - 2).choose (m - 2) : ℝ) =
          (m : ℝ) * ((m - 1 : ℕ) : ℝ) * ((#S).choose m : ℝ) := by exact_mod_cast hchoose2
      rwa [hS1, hm1] at hcast
    have hASr : (#A : ℝ) ≤ (#S : ℝ) := Nat.cast_le.mpr (card_le_card hAS)
    have ha_nonneg : (0 : ℝ) ≤ (#A : ℝ) := Nat.cast_nonneg _
    have hm_ge : (1 : ℝ) ≤ (m : ℝ) := by exact_mod_cast (by omega : 1 ≤ m)
    have hch_nonneg : (0 : ℝ) ≤ ((#S).choose m : ℝ) := Nat.cast_nonneg _
    have hkey : (#S : ℝ) * ((#A : ℝ) ^ 2 - (#A : ℝ)) * (m : ℝ) * ((m : ℝ) - 1) ≤
        ((#S : ℝ) - 1) * (#A : ℝ) ^ 2 * (m : ℝ) ^ 2 := by
      by_cases ha0 : #A = 0
      · simp [ha0]
      · have ha1 : (1 : ℝ) ≤ (#A : ℝ) := by exact_mod_cast Nat.one_le_iff_ne_zero.mpr ha0
        have hdiff : ((#S : ℝ) - 1) * (#A : ℝ) ^ 2 * (m : ℝ) ^ 2 -
            (#S : ℝ) * ((#A : ℝ) ^ 2 - (#A : ℝ)) * (m : ℝ) * ((m : ℝ) - 1) =
            (#A : ℝ) * (m : ℝ) *
              (((#S : ℝ) - (#A : ℝ)) * (m : ℝ) + (#S : ℝ) * ((#A : ℝ) - 1)) := by ring
        have hnn : 0 ≤ (#A : ℝ) * (m : ℝ) *
            (((#S : ℝ) - (#A : ℝ)) * (m : ℝ) + (#S : ℝ) * ((#A : ℝ) - 1)) :=
          mul_nonneg (mul_nonneg ha_nonneg (by linarith))
            (add_nonneg (mul_nonneg (by linarith) (by linarith))
              (mul_nonneg hSpos.le (by linarith)))
        linarith
    have hmul : (#S : ℝ) ^ 2 * ((#S : ℝ) - 1) *
        (((#A : ℝ) ^ 2 - (#A : ℝ)) * ((#S - 2).choose (m - 2) : ℝ)) ≤
        (#S : ℝ) ^ 2 * ((#S : ℝ) - 1) * (μ ^ 2 * ((#S).choose m : ℝ)) := by
      have hlhs : (#S : ℝ) ^ 2 * ((#S : ℝ) - 1) *
          (((#A : ℝ) ^ 2 - (#A : ℝ)) * ((#S - 2).choose (m - 2) : ℝ)) =
          (#S : ℝ) * ((#A : ℝ) ^ 2 - (#A : ℝ)) * (m : ℝ) * ((m : ℝ) - 1) *
            ((#S).choose m : ℝ) := by
        calc (#S : ℝ) ^ 2 * ((#S : ℝ) - 1) *
              (((#A : ℝ) ^ 2 - (#A : ℝ)) * ((#S - 2).choose (m - 2) : ℝ))
            = (#S : ℝ) * ((#A : ℝ) ^ 2 - (#A : ℝ)) *
                ((#S : ℝ) * ((#S : ℝ) - 1) * ((#S - 2).choose (m - 2) : ℝ)) := by ring
          _ = (#S : ℝ) * ((#A : ℝ) ^ 2 - (#A : ℝ)) *
                ((m : ℝ) * ((m : ℝ) - 1) * ((#S).choose m : ℝ)) := by rw [hch2r]
          _ = _ := by ring
      have hrhs : (#S : ℝ) ^ 2 * ((#S : ℝ) - 1) * (μ ^ 2 * ((#S).choose m : ℝ)) =
          ((#S : ℝ) - 1) * (#A : ℝ) ^ 2 * (m : ℝ) ^ 2 * ((#S).choose m : ℝ) := by
        dsimp only [μ]; field_simp [hSpos.ne']
      rw [hlhs, hrhs]
      exact mul_le_mul_of_nonneg_right hkey hch_nonneg
    exact le_of_mul_le_mul_left hmul (mul_pos (sq_pos_of_pos hSpos) hS1pos)
  have hexpand : ∑ F ∈ S.powersetCard m, ((#(A ∩ F) : ℝ) - μ) ^ 2 =
      (∑ F ∈ S.powersetCard m, ((#(A ∩ F) : ℝ) ^ 2 - (#(A ∩ F) : ℝ))) +
      (∑ F ∈ S.powersetCard m, (#(A ∩ F) : ℝ)) -
      2 * μ * (∑ F ∈ S.powersetCard m, (#(A ∩ F) : ℝ)) +
      μ ^ 2 * ((#S).choose m : ℝ) := by
    have hconst : ∑ _F ∈ S.powersetCard m, μ ^ 2 = μ ^ 2 * ((#S).choose m : ℝ) := by
      rw [sum_const, card_powersetCard, nsmul_eq_mul, mul_comm]
    rw [← hconst, mul_sum, ← sum_add_distrib, ← sum_sub_distrib, ← sum_add_distrib]
    refine sum_congr rfl fun F _ ↦ by ring
  rw [hexpand, h2sum, h1]
  linarith

/-- Binomial triple-product bound: whenever `a + b + c = s`, `2 * s ≤ N`, and `M ≤ ε₀ * N` with
`0 ≤ ε₀`, one has `N.choose a * M.choose b * N.choose c ≤ 8 ^ s * ε₀ ^ b * N.choose s`. -/
theorem choose_triple_le {N M a b c s : ℕ} {ε₀ : ℝ}
    (hε₀ : 0 ≤ ε₀) (habc : a + b + c = s) (hsN : 2 * s ≤ N) (hM : (M : ℝ) ≤ ε₀ * (N : ℝ)) :
    (N.choose a : ℝ) * (M.choose b : ℝ) * (N.choose c : ℝ) ≤
      (8 : ℝ) ^ s * ε₀ ^ b * (N.choose s : ℝ) := by
  have hdesc_le : ∀ n k : ℕ, (n.choose k : ℝ) * (k.factorial : ℝ) ≤ (n : ℝ) ^ k := fun n k ↦ by
    have h1 : k.factorial * n.choose k ≤ n ^ k := by
      rw [← Nat.descFactorial_eq_factorial_mul_choose]; exact Nat.descFactorial_le_pow n k
    have h2 : (k.factorial : ℝ) * (n.choose k : ℝ) ≤ (n : ℝ) ^ k := by exact_mod_cast h1
    linarith
  have hdesc_ge : ∀ k ≤ s, ((N : ℝ) / 2) ^ k ≤ (N.descFactorial k : ℝ) := by
    intro k hk
    induction k with
    | zero => simp
    | succ k ih =>
      rw [pow_succ, Nat.descFactorial_succ, Nat.cast_mul]
      have hsub : (N : ℝ) / 2 ≤ ((N - k : ℕ) : ℝ) := by
        have h1 : N ≤ 2 * (N - k) := by omega
        have h2 : (N : ℝ) ≤ 2 * ((N - k : ℕ) : ℝ) := by exact_mod_cast h1
        linarith
      calc ((N : ℝ) / 2) ^ k * ((N : ℝ) / 2)
          ≤ (N.descFactorial k : ℝ) * ((N - k : ℕ) : ℝ) :=
            mul_le_mul (ih (by omega)) hsub (by positivity) (Nat.cast_nonneg _)
        _ = ((N - k : ℕ) : ℝ) * (N.descFactorial k : ℝ) := mul_comm _ _
  have hNpow : (N : ℝ) ^ s ≤ (2 : ℝ) ^ s * (s.factorial : ℝ) * (N.choose s : ℝ) := by
    have h1 := hdesc_ge s le_rfl
    rw [Nat.descFactorial_eq_factorial_mul_choose, Nat.cast_mul, div_pow] at h1
    have h2 : (0 : ℝ) < (2 : ℝ) ^ s := by positivity
    rw [div_le_iff₀ h2] at h1
    linarith
  have hfact_le : (s.factorial : ℝ) ≤
      (4 : ℝ) ^ s * (a.factorial : ℝ) * (b.factorial : ℝ) * (c.factorial : ℝ) := by
    have hnat : s.factorial ≤ 4 ^ s * a.factorial * b.factorial * c.factorial := by
      have h1 : s.choose a * a.factorial * (b + c).factorial = s.factorial := by
        have := Nat.choose_mul_factorial_mul_factorial (n := s) (k := a) (by omega)
        rwa [show s - a = b + c by omega] at this
      have h2 : (b + c).choose b * b.factorial * c.factorial = (b + c).factorial := by
        have := Nat.choose_mul_factorial_mul_factorial (n := b + c) (k := b) (by omega)
        rwa [show b + c - b = c by omega] at this
      have hch_le : ∀ n k : ℕ, n.choose k ≤ 2 ^ n := fun n k ↦ by
        by_cases hkn : k ≤ n
        · rw [← Nat.sum_range_choose n]
          exact single_le_sum (fun _ _ ↦ Nat.zero_le _) (mem_range.mpr (Nat.lt_succ_of_le hkn))
        · rw [Nat.choose_eq_zero_of_lt (by omega)]; exact Nat.zero_le _
      have h3 : s.choose a ≤ 2 ^ s := hch_le s a
      have h4 : (b + c).choose b ≤ 2 ^ s :=
        (hch_le (b + c) b).trans (Nat.pow_le_pow_right (by omega) (by omega))
      calc s.factorial
          = s.choose a * a.factorial * ((b + c).choose b * b.factorial * c.factorial) := by
            rw [← h1, ← h2]
        _ = (s.choose a * (b + c).choose b) * a.factorial * b.factorial * c.factorial := by ring
        _ ≤ (2 ^ s * 2 ^ s) * a.factorial * b.factorial * c.factorial := by gcongr
        _ = 4 ^ s * a.factorial * b.factorial * c.factorial := by rw [← mul_pow]; norm_num
    exact_mod_cast hnat
  have hpos : (0 : ℝ) < (a.factorial : ℝ) * (b.factorial : ℝ) * (c.factorial : ℝ) := by positivity
  refine le_of_mul_le_mul_right ?_ hpos
  calc (N.choose a : ℝ) * (M.choose b : ℝ) * (N.choose c : ℝ) *
        ((a.factorial : ℝ) * (b.factorial : ℝ) * (c.factorial : ℝ))
      = ((N.choose a : ℝ) * (a.factorial : ℝ)) *
        ((M.choose b : ℝ) * (b.factorial : ℝ)) *
        ((N.choose c : ℝ) * (c.factorial : ℝ)) := by ring
    _ ≤ (N : ℝ) ^ a * (M : ℝ) ^ b * (N : ℝ) ^ c :=
        mul_le_mul (mul_le_mul (hdesc_le N a) (hdesc_le M b) (by positivity) (by positivity))
          (hdesc_le N c) (by positivity) (by positivity)
    _ ≤ (N : ℝ) ^ a * (ε₀ * (N : ℝ)) ^ b * (N : ℝ) ^ c := by gcongr
    _ = ε₀ ^ b * (N : ℝ) ^ s := by rw [mul_pow, ← habc, pow_add, pow_add]; ring
    _ ≤ ε₀ ^ b * ((2 : ℝ) ^ s * (s.factorial : ℝ) * (N.choose s : ℝ)) := by gcongr
    _ ≤ ε₀ ^ b * ((2 : ℝ) ^ s *
          ((4 : ℝ) ^ s * (a.factorial : ℝ) * (b.factorial : ℝ) * (c.factorial : ℝ)) *
          (N.choose s : ℝ)) := by gcongr
    _ = (8 : ℝ) ^ s * ε₀ ^ b * (N.choose s : ℝ) *
          ((a.factorial : ℝ) * (b.factorial : ℝ) * (c.factorial : ℝ)) := by
        have h8 : (8 : ℝ) ^ s = (2 : ℝ) ^ s * (4 : ℝ) ^ s := by rw [← mul_pow]; norm_num
        rw [h8]; ring

end HypergeometricMoments

section FingerprintCompression

private lemma card_badA_le {V : Type*} [DecidableEq V]
    (G : _root_.SimpleGraph V) [DecidableRel G.Adj]
    {α ε' p : ℝ} (hε'0 : 0 < ε') (hε'1 : ε' < 1) (hα1 : α ≤ 1) (hp0 : 0 < p)
    {S Y Y'_low : Finset V} {m : ℕ} (hm2 : 2 ≤ m) (hmS : m ≤ #S)
    (hpm : 4096 / ε' ^ 5 ≤ p * (m : ℝ))
    (hY'low_sub : Y'_low ⊆ Y) (hY'low_pos : (0 : ℝ) < (#Y'_low : ℝ))
    (hY'low_deg : ∀ y ∈ Y'_low,
      (#({x ∈ S | G.Adj x y}) : ℝ) / (#S : ℝ) ≤ (α - 3 * ε' / 4) * p) :
    let Uf : Finset V → Finset V := fun F ↦
      Y.filter fun y ↦ (#({x ∈ S | G.Adj x y} ∩ F) : ℝ) ≤ (α - ε' / 2) * p * (m : ℝ)
    (#((S.powersetCard m).filter fun F ↦
        (1 / 2 : ℝ) * (#Y'_low : ℝ) < (#(Y'_low \ Uf F) : ℝ)) : ℝ) ≤
      (1 / 4 : ℝ) * ((#S).choose m : ℝ) := by
  intro Uf
  have hmpos : (0 : ℝ) < (m : ℝ) := Nat.cast_pos.mpr (by omega)
  let d : V → ℝ := fun y ↦ (#{x ∈ S | G.Adj x y} : ℝ) / (#S : ℝ)
  have hpt : ∀ y ∈ Y'_low,
      (#((S.powersetCard m).filter fun F ↦ y ∉ Uf F) : ℝ) ≤
        (1 / 8 : ℝ) * ((#S).choose m : ℝ) := by
    intro y hy
    have hyY : y ∈ Y := hY'low_sub hy
    have hdy : d y ≤ (α - 3 * ε' / 4) * p := hY'low_deg y hy
    let A := {x ∈ S | G.Adj x y}
    have hAS : A ⊆ S := filter_subset (fun x ↦ G.Adj x y) S
    have hvar := sum_sq_card_inter_sub_mean_le hAS hm2 hmS
    have hμ : (#A : ℝ) * (m : ℝ) / (#S : ℝ) = d y * (m : ℝ) := by dsimp only [d, A]; ring
    rw [hμ] at hvar
    have hcheb : (#((S.powersetCard m).filter fun F ↦ y ∉ Uf F) : ℝ) *
        (ε' / 4 * p * (m : ℝ)) ^ 2 ≤
        ∑ F ∈ S.powersetCard m, ((#(A ∩ F) : ℝ) - d y * (m : ℝ)) ^ 2 := by
      calc (#((S.powersetCard m).filter fun F ↦ y ∉ Uf F) : ℝ) * (ε' / 4 * p * (m : ℝ)) ^ 2
          = ∑ _F ∈ (S.powersetCard m).filter fun F ↦ y ∉ Uf F, (ε' / 4 * p * (m : ℝ)) ^ 2 := by
            rw [sum_const, nsmul_eq_mul]
        _ ≤ ∑ F ∈ (S.powersetCard m).filter fun F ↦ y ∉ Uf F,
              ((#(A ∩ F) : ℝ) - d y * (m : ℝ)) ^ 2 := sum_le_sum fun F hF ↦ by
            have hnotU : y ∉ Uf F := (mem_filter.mp hF).2
            simp only [Uf, mem_filter, hyY, true_and, not_le] at hnotU
            have hgap : ε' / 4 * p * (m : ℝ) ≤ (#(A ∩ F) : ℝ) - d y * (m : ℝ) := by
              have : d y * (m : ℝ) ≤ (α - 3 * ε' / 4) * p * (m : ℝ) :=
                mul_le_mul_of_nonneg_right hdy hmpos.le
              linarith
            exact pow_le_pow_left₀ (by positivity) hgap 2
        _ ≤ ∑ F ∈ S.powersetCard m, ((#(A ∩ F) : ℝ) - d y * (m : ℝ)) ^ 2 :=
            sum_le_sum_of_subset_of_nonneg (filter_subset _ (S.powersetCard m))
              fun _ _ _ ↦ sq_nonneg _
    have hdy_le : d y * (m : ℝ) ≤ p * (m : ℝ) := by
      have h1 : d y ≤ p := hdy.trans (by
        have hα' : α - 3 * ε' / 4 ≤ 1 := by linarith
        simpa using mul_le_mul_of_nonneg_right hα' hp0.le)
      exact mul_le_mul_of_nonneg_right h1 hmpos.le
    have h16 : 16 / (ε' ^ 2 * (p * (m : ℝ))) ≤ 1 / 8 := by
      have hpm_pos : 0 < p * (m : ℝ) := mul_pos hp0 hmpos
      have hden : 128 ≤ ε' ^ 2 * (p * (m : ℝ)) := by
        have h1 : 4096 / ε' ^ 5 * ε' ^ 2 ≤ (p * (m : ℝ)) * ε' ^ 2 :=
          mul_le_mul_of_nonneg_right hpm (by positivity)
        have h2 : 4096 / ε' ^ 5 * ε' ^ 2 = 4096 / ε' ^ 3 := by field_simp [hε'0.ne']
        have h3 : 4096 ≤ 4096 / ε' ^ 3 := by
          rw [le_div_iff₀ (pow_pos hε'0 3)]
          have hε3 : ε' ^ 3 ≤ 1 := pow_le_one₀ hε'0.le hε'1.le
          linarith
        linarith [mul_comm (p * (m : ℝ)) (ε' ^ 2)]
      rw [div_le_iff₀ (mul_pos (sq_pos_of_pos hε'0) hpm_pos)]; linarith
    have hstep : (#((S.powersetCard m).filter fun F ↦ y ∉ Uf F) : ℝ) *
        (ε' / 4 * p * (m : ℝ)) ^ 2 ≤ p * (m : ℝ) * ((#S).choose m : ℝ) :=
      (hcheb.trans hvar).trans (mul_le_mul_of_nonneg_right hdy_le (Nat.cast_nonneg _))
    have hden_pos : (0 : ℝ) < (ε' / 4 * p * (m : ℝ)) ^ 2 := by positivity
    have hdiv : (#((S.powersetCard m).filter fun F ↦ y ∉ Uf F) : ℝ) ≤
        (16 / (ε' ^ 2 * (p * (m : ℝ)))) * ((#S).choose m : ℝ) := by
      refine le_of_mul_le_mul_right ?_ hden_pos
      have hrhs : (16 / (ε' ^ 2 * (p * (m : ℝ)))) * ((#S).choose m : ℝ) *
          (ε' / 4 * p * (m : ℝ)) ^ 2 = p * (m : ℝ) * ((#S).choose m : ℝ) := by
        field_simp [hε'0.ne', hp0.ne', hmpos.ne']; ring
      linarith
    exact hdiv.trans (mul_le_mul_of_nonneg_right h16 (Nat.cast_nonneg _))
  have hdouble : ∑ F ∈ S.powersetCard m, (#(Y'_low \ Uf F) : ℝ) ≤
      (1 / 8 : ℝ) * (#Y'_low : ℝ) * ((#S).choose m : ℝ) := by
    have hswap : ∑ F ∈ S.powersetCard m, #(Y'_low \ Uf F) =
        ∑ y ∈ Y'_low, #((S.powersetCard m).filter fun F ↦ y ∉ Uf F) := by
      calc ∑ F ∈ S.powersetCard m, #(Y'_low \ Uf F)
          = ∑ F ∈ S.powersetCard m, ∑ y ∈ Y'_low, if y ∉ Uf F then 1 else 0 :=
            sum_congr rfl fun F _ ↦ by
              rw [sum_boole, Nat.cast_id]; congr 1; ext y; simp [mem_sdiff]
        _ = ∑ y ∈ Y'_low, #((S.powersetCard m).filter fun F ↦ y ∉ Uf F) := by
            rw [sum_comm]; refine sum_congr rfl fun y _ ↦ ?_; rw [card_filter]
    have hswapR : ∑ F ∈ S.powersetCard m, (#(Y'_low \ Uf F) : ℝ) =
        ∑ y ∈ Y'_low, (#((S.powersetCard m).filter fun F ↦ y ∉ Uf F) : ℝ) := by
      exact_mod_cast hswap
    rw [hswapR]
    calc ∑ y ∈ Y'_low, (#((S.powersetCard m).filter fun F ↦ y ∉ Uf F) : ℝ)
        ≤ ∑ _y ∈ Y'_low, (1 / 8 : ℝ) * ((#S).choose m : ℝ) := sum_le_sum hpt
      _ = (1 / 8 : ℝ) * (#Y'_low : ℝ) * ((#S).choose m : ℝ) := by
          rw [sum_const, nsmul_eq_mul]; ring
  have hmarkov : (#((S.powersetCard m).filter fun F ↦
      (1 / 2 : ℝ) * (#Y'_low : ℝ) < (#(Y'_low \ Uf F) : ℝ)) : ℝ) *
      ((1 / 2 : ℝ) * (#Y'_low : ℝ)) ≤
      ∑ F ∈ S.powersetCard m, (#(Y'_low \ Uf F) : ℝ) := by
    calc _ = ∑ _F ∈ (S.powersetCard m).filter (fun F ↦
            (1 / 2 : ℝ) * (#Y'_low : ℝ) < (#(Y'_low \ Uf F) : ℝ)),
            (1 / 2 : ℝ) * (#Y'_low : ℝ) := by rw [sum_const, nsmul_eq_mul]
      _ ≤ ∑ F ∈ (S.powersetCard m).filter (fun F ↦
            (1 / 2 : ℝ) * (#Y'_low : ℝ) < (#(Y'_low \ Uf F) : ℝ)),
            (#(Y'_low \ Uf F) : ℝ) := sum_le_sum fun F hF ↦ (mem_filter.mp hF).2.le
      _ ≤ _ := sum_le_sum_of_subset_of_nonneg (filter_subset _ (S.powersetCard m))
            fun _ _ _ ↦ Nat.cast_nonneg _
  refine le_of_mul_le_mul_right ?_ (by positivity : (0 : ℝ) < (1 / 2 : ℝ) * (#Y'_low : ℝ))
  have hrhs : (1 / 4 : ℝ) * ((#S).choose m : ℝ) * ((1 / 2 : ℝ) * (#Y'_low : ℝ)) =
      (1 / 8 : ℝ) * (#Y'_low : ℝ) * ((#S).choose m : ℝ) := by ring
  linarith

private lemma card_badB_le {V : Type*} [DecidableEq V]
    (G : _root_.SimpleGraph V) [DecidableRel G.Adj]
    {α ε' p : ℝ} (hε'0 : 0 < ε') (hε'α : ε' < α) (hα1 : α ≤ 1) (hp0 : 0 < p)
    {S Y : Finset V} (hYpos : (0 : ℝ) < (#Y : ℝ)) {m : ℕ} (hm2 : 2 ≤ m) (hmS : m ≤ #S)
    (hpm : 4096 / ε' ^ 5 ≤ p * (m : ℝ)) :
    let d : V → ℝ := fun y ↦ (#{x ∈ S | G.Adj x y} : ℝ) / (#S : ℝ)
    let Uf : Finset V → Finset V := fun F ↦
      Y.filter fun y ↦ (#({x ∈ S | G.Adj x y} ∩ F) : ℝ) ≤ (α - ε' / 2) * p * (m : ℝ)
    let Y_good := Y.filter fun y ↦ (α - ε' / 4) * p ≤ d y
    (#((S.powersetCard m).filter fun F ↦
        (ε' ^ 3 / 64) * p * (#Y : ℝ) < ∑ y ∈ Uf F ∩ Y_good, d y) : ℝ) ≤
      (1 / 4 : ℝ) * ((#S).choose m : ℝ) := by
  intro d Uf Y_good
  have hmpos : (0 : ℝ) < (m : ℝ) := Nat.cast_pos.mpr (by omega)
  have hpt : ∀ y ∈ Y_good,
      (#((S.powersetCard m).filter fun F ↦ y ∈ Uf F) : ℝ) * d y ≤
        (ε' ^ 3 / 256) * p * ((#S).choose m : ℝ) := by
    intro y hy
    have hdy : (α - ε' / 4) * p ≤ d y := (mem_filter.mp hy).2
    have hdy_pos : 0 < d y := lt_of_lt_of_le (mul_pos (by linarith) hp0) hdy
    let A := {x ∈ S | G.Adj x y}
    have hAS : A ⊆ S := filter_subset (fun x ↦ G.Adj x y) S
    have hvar := sum_sq_card_inter_sub_mean_le hAS hm2 hmS
    have hμ : (#A : ℝ) * (m : ℝ) / (#S : ℝ) = d y * (m : ℝ) := by dsimp only [d, A]; ring
    rw [hμ] at hvar
    have hcheb : (#((S.powersetCard m).filter fun F ↦ y ∈ Uf F) : ℝ) *
        (ε' / 4 * d y * (m : ℝ)) ^ 2 ≤
        ∑ F ∈ S.powersetCard m, ((#(A ∩ F) : ℝ) - d y * (m : ℝ)) ^ 2 := by
      calc _ = ∑ _F ∈ (S.powersetCard m).filter fun F ↦ y ∈ Uf F,
              (ε' / 4 * d y * (m : ℝ)) ^ 2 := by rw [sum_const, nsmul_eq_mul]
        _ ≤ ∑ F ∈ (S.powersetCard m).filter fun F ↦ y ∈ Uf F,
              ((#(A ∩ F) : ℝ) - d y * (m : ℝ)) ^ 2 := sum_le_sum fun F hF ↦ by
            have hU : y ∈ Uf F := (mem_filter.mp hF).2
            have hAF : (#(A ∩ F) : ℝ) ≤ (α - ε' / 2) * p * (m : ℝ) := (mem_filter.mp hU).2
            have hmargin : (α - ε' / 2) * p ≤ (1 - ε' / 4) * d y := by
              have h0 : α - ε' / 2 ≤ (1 - ε' / 4) * (α - ε' / 4) := by
                have hα_mul : ε' / 4 * α ≤ ε' / 4 := by
                  simpa using mul_le_mul_of_nonneg_left hα1 (by positivity : (0 : ℝ) ≤ ε' / 4)
                have hεsq : 0 ≤ ε' ^ 2 / 16 := by positivity
                linarith
              have h1 : (α - ε' / 2) * p ≤ (1 - ε' / 4) * ((α - ε' / 4) * p) := by
                have := mul_le_mul_of_nonneg_right h0 hp0.le
                linarith
              exact h1.trans (mul_le_mul_of_nonneg_left hdy (by linarith))
            have hgap : ε' / 4 * d y * (m : ℝ) ≤ d y * (m : ℝ) - (#(A ∩ F) : ℝ) := by
              have := mul_le_mul_of_nonneg_right hmargin hmpos.le
              linarith
            calc (ε' / 4 * d y * (m : ℝ)) ^ 2
                ≤ (d y * (m : ℝ) - (#(A ∩ F) : ℝ)) ^ 2 :=
                  pow_le_pow_left₀ (by positivity) hgap 2
              _ = ((#(A ∩ F) : ℝ) - d y * (m : ℝ)) ^ 2 := by ring
        _ ≤ _ := sum_le_sum_of_subset_of_nonneg (filter_subset _ (S.powersetCard m))
              fun _ _ _ ↦ sq_nonneg _
    have hstep := hcheb.trans hvar
    have h1 : (#((S.powersetCard m).filter fun F ↦ y ∈ Uf F) : ℝ) * d y *
        (ε' ^ 2 / 16 * (m : ℝ)) ≤ ((#S).choose m : ℝ) := by
      have hdm : 0 < d y * (m : ℝ) := mul_pos hdy_pos hmpos
      refine le_of_mul_le_mul_right ?_ hdm
      have hlhs : (#((S.powersetCard m).filter fun F ↦ y ∈ Uf F) : ℝ) * d y *
          (ε' ^ 2 / 16 * (m : ℝ)) * (d y * (m : ℝ)) =
          (#((S.powersetCard m).filter fun F ↦ y ∈ Uf F) : ℝ) *
            (ε' / 4 * d y * (m : ℝ)) ^ 2 := by ring
      rw [hlhs, mul_comm ((#S).choose m : ℝ)]
      exact hstep
    have h2 : 256 / (ε' ^ 3 * p) ≤ ε' ^ 2 / 16 * (m : ℝ) := by
      have h4096 : 4096 ≤ ε' ^ 5 * (p * (m : ℝ)) := by
        have := mul_le_mul_of_nonneg_right hpm (pow_nonneg hε'0.le 5)
        rw [div_mul_cancel₀ _ (pow_pos hε'0 5).ne'] at this; linarith
      rw [div_le_iff₀ (mul_pos (pow_pos hε'0 3) hp0)]
      have hfac : ε' ^ 2 / 16 * (m : ℝ) * (ε' ^ 3 * p) =
          (ε' ^ 5 * (p * (m : ℝ))) / 16 := by ring
      linarith
    have h3 : (ε' ^ 3 / 256) * p * (ε' ^ 2 / 16 * (m : ℝ)) ≥ 1 := by
      have := mul_le_mul_of_nonneg_left h2 (by positivity : (0 : ℝ) ≤ ε' ^ 3 / 256 * p)
      have hlhs : ε' ^ 3 / 256 * p * (256 / (ε' ^ 3 * p)) = 1 := by
        field_simp [hε'0.ne', hp0.ne']
      linarith
    have hpos_coef : 0 < ε' ^ 2 / 16 * (m : ℝ) := by positivity
    have h4 : (#((S.powersetCard m).filter fun F ↦ y ∈ Uf F) : ℝ) * d y *
        (ε' ^ 2 / 16 * (m : ℝ)) ≤
        ((ε' ^ 3 / 256) * p * ((#S).choose m : ℝ)) * (ε' ^ 2 / 16 * (m : ℝ)) := by
      calc _ ≤ ((#S).choose m : ℝ) := h1
        _ = ((#S).choose m : ℝ) * 1 := (mul_one _).symm
        _ ≤ ((#S).choose m : ℝ) * ((ε' ^ 3 / 256) * p * (ε' ^ 2 / 16 * (m : ℝ))) :=
            mul_le_mul_of_nonneg_left h3 (Nat.cast_nonneg _)
        _ = _ := by ring
    exact le_of_mul_le_mul_right h4 hpos_coef
  have hdouble : ∑ F ∈ S.powersetCard m, ∑ y ∈ Uf F ∩ Y_good, d y ≤
      (ε' ^ 3 / 256) * p * (#Y : ℝ) * ((#S).choose m : ℝ) := by
    have hswap : ∑ F ∈ S.powersetCard m, ∑ y ∈ Uf F ∩ Y_good, d y =
        ∑ y ∈ Y_good, (#((S.powersetCard m).filter fun F ↦ y ∈ Uf F) : ℝ) * d y := by
      calc ∑ F ∈ S.powersetCard m, ∑ y ∈ Uf F ∩ Y_good, d y
          = ∑ F ∈ S.powersetCard m, ∑ y ∈ Y_good, if y ∈ Uf F then d y else 0 :=
            sum_congr rfl fun F _ ↦ by
              rw [← sum_filter]; refine sum_congr ?_ fun _ _ ↦ rfl
              ext y; simp [and_comm]
        _ = ∑ y ∈ Y_good, ∑ F ∈ S.powersetCard m, if y ∈ Uf F then d y else 0 := sum_comm
        _ = ∑ y ∈ Y_good, (#((S.powersetCard m).filter fun F ↦ y ∈ Uf F) : ℝ) * d y :=
            sum_congr rfl fun y _ ↦ by rw [← sum_filter, sum_const, nsmul_eq_mul]
    rw [hswap]
    calc ∑ y ∈ Y_good, (#((S.powersetCard m).filter fun F ↦ y ∈ Uf F) : ℝ) * d y
        ≤ ∑ _y ∈ Y_good, (ε' ^ 3 / 256) * p * ((#S).choose m : ℝ) := sum_le_sum hpt
      _ = (#Y_good : ℝ) * ((ε' ^ 3 / 256) * p * ((#S).choose m : ℝ)) := by
          rw [sum_const, nsmul_eq_mul]
      _ ≤ (#Y : ℝ) * ((ε' ^ 3 / 256) * p * ((#S).choose m : ℝ)) := by
          gcongr; exact filter_subset _ Y
      _ = _ := by ring
  have hmarkov : (#((S.powersetCard m).filter fun F ↦
      (ε' ^ 3 / 64) * p * (#Y : ℝ) < ∑ y ∈ Uf F ∩ Y_good, d y) : ℝ) *
      ((ε' ^ 3 / 64) * p * (#Y : ℝ)) ≤
      ∑ F ∈ S.powersetCard m, ∑ y ∈ Uf F ∩ Y_good, d y := by
    calc _ = ∑ _F ∈ (S.powersetCard m).filter (fun F ↦
            (ε' ^ 3 / 64) * p * (#Y : ℝ) < ∑ y ∈ Uf F ∩ Y_good, d y),
            (ε' ^ 3 / 64) * p * (#Y : ℝ) := by rw [sum_const, nsmul_eq_mul]
      _ ≤ ∑ F ∈ (S.powersetCard m).filter (fun F ↦
            (ε' ^ 3 / 64) * p * (#Y : ℝ) < ∑ y ∈ Uf F ∩ Y_good, d y),
            ∑ y ∈ Uf F ∩ Y_good, d y := sum_le_sum fun F hF ↦ (mem_filter.mp hF).2.le
      _ ≤ _ := sum_le_sum_of_subset_of_nonneg (filter_subset _ (S.powersetCard m)) fun F _ _ ↦
            sum_nonneg fun y _ ↦ by dsimp only [d]; positivity
  refine le_of_mul_le_mul_right ?_ (by positivity : (0 : ℝ) < (ε' ^ 3 / 64) * p * (#Y : ℝ))
  have hrhs : (1 / 4 : ℝ) * ((#S).choose m : ℝ) * ((ε' ^ 3 / 64) * p * (#Y : ℝ)) =
      (ε' ^ 3 / 256) * p * (#Y : ℝ) * ((#S).choose m : ℝ) := by ring
  linarith

/-- **Low-degree fingerprint compression**: if `S, Y` are finite vertex subsets of a simple graph
`G` with `Y` nonempty, `0 < ε' < α ≤ 1`, `0 < p`, `2 ≤ m ≤ #S`, `4096 / ε' ^ 5 / p ≤ m`, and
there exists `Y' ⊆ Y` of size at least `ε' * #Y` with `e_G(S, Y') < (α - ε') * p * #S * #Y'`,
then there exists `F ∈ S.powersetCard m` whose low-degree neighborhood
`U(F) = {y ∈ Y | #{x ∈ F | G.Adj x y} ≤ (α - ε' / 2) * p * m}` satisfies
`(ε' ^ 2 / 8) * #Y ≤ #U(F)` and `e_G(S, U(F)) ≤ (α - ε' / 8) * p * #S * #U(F)`. -/
theorem exists_lowDegree_fingerprint {V : Type*}
    (G : _root_.SimpleGraph V) [DecidableRel G.Adj]
    {α ε' p : ℝ} (hε'0 : 0 < ε') (hε'α : ε' < α) (hα1 : α ≤ 1) (hp0 : 0 < p)
    {S Y : Finset V} (hY : Y.Nonempty) {m : ℕ} (hm2 : 2 ≤ m) (hmS : m ≤ #S)
    (hmC : 4096 / ε' ^ 5 / p ≤ (m : ℝ))
    (hbad : ∃ Y' ⊆ Y, ε' * (#Y : ℝ) ≤ (#Y' : ℝ) ∧
      (#(G.interedges S Y') : ℝ) < (α - ε') * p * (#S : ℝ) * (#Y' : ℝ)) :
    ∃ F ∈ S.powersetCard m,
      let U := Y.filter fun y ↦ (#({x ∈ F | G.Adj x y}) : ℝ) ≤ (α - ε' / 2) * p * (m : ℝ)
      ε' ^ 2 / 8 * (#Y : ℝ) ≤ (#U : ℝ) ∧
      (#(G.interedges S U) : ℝ) ≤ (α - ε' / 8) * p * (#S : ℝ) * (#U : ℝ) := by
  classical
  rcases hbad with ⟨Y', hY'Y, hY'card, hY'edge⟩
  have hSpos : (0 : ℝ) < (#S : ℝ) := Nat.cast_pos.mpr (by omega)
  have hYpos : (0 : ℝ) < (#Y : ℝ) := Nat.cast_pos.mpr hY.card_pos
  have hε'1 : ε' < 1 := hε'α.trans_le hα1
  have hpm : 4096 / ε' ^ 5 ≤ p * (m : ℝ) := by
    have := mul_le_mul_of_nonneg_left hmC hp0.le
    rwa [mul_div_cancel₀ _ hp0.ne'] at this
  let d : V → ℝ := fun y ↦ (#{x ∈ S | G.Adj x y} : ℝ) / (#S : ℝ)
  have hinter_sum : ∀ T : Finset V, (#(G.interedges S T) : ℝ) = (#S : ℝ) * ∑ y ∈ T, d y := by
    intro T
    have hnat : #(G.interedges S T) = ∑ y ∈ T, #{x ∈ S | G.Adj x y} := by
      rw [G.interedges_def, card_filter, sum_product_right]; simp_rw [card_filter]
    rw [hnat, Nat.cast_sum, mul_sum]
    refine sum_congr rfl fun y _ ↦ ?_
    dsimp only [d]; field_simp [hSpos.ne']
  have hfilter_inter : ∀ (F : Finset V), F ⊆ S → ∀ y : V,
      {x ∈ F | G.Adj x y} = {x ∈ S | G.Adj x y} ∩ F := by
    intro F hFS y; ext x; simp only [mem_filter, mem_inter]
    exact ⟨fun ⟨hxF, hadj⟩ ↦ ⟨⟨hFS hxF, hadj⟩, hxF⟩, fun ⟨⟨_, hadj⟩, hxF⟩ ↦ ⟨hxF, hadj⟩⟩
  let Uf : Finset V → Finset V := fun F ↦
    Y.filter fun y ↦ (#({x ∈ S | G.Adj x y} ∩ F) : ℝ) ≤ (α - ε' / 2) * p * (m : ℝ)
  -- Step 1: Y'_low has size > (ε' ^ 2 / 4) * |Y|
  let Y'_low := Y'.filter fun y ↦ d y ≤ (α - 3 * ε' / 4) * p
  have hY'low : ε' ^ 2 / 4 * (#Y : ℝ) < (#Y'_low : ℝ) := by
    have hsum_lt : ∑ y ∈ Y', d y < (α - ε') * p * (#Y' : ℝ) := by
      rw [hinter_sum Y'] at hY'edge
      refine lt_of_mul_lt_mul_left ?_ hSpos.le
      calc (#S : ℝ) * ∑ y ∈ Y', d y < (α - ε') * p * (#S : ℝ) * (#Y' : ℝ) := hY'edge
        _ = (#S : ℝ) * ((α - ε') * p * (#Y' : ℝ)) := by ring
    have hsum_ge : ((#Y' : ℝ) - (#Y'_low : ℝ)) * ((α - 3 * ε' / 4) * p) ≤ ∑ y ∈ Y', d y := by
      have hcard_sdiff : (#(Y' \ Y'_low) : ℝ) = (#Y' : ℝ) - (#Y'_low : ℝ) := by
        have hsub : Y'_low ⊆ Y' := filter_subset _ Y'
        have : (#(Y' \ Y'_low) : ℝ) + (#Y'_low : ℝ) = (#Y' : ℝ) := by
          exact_mod_cast card_sdiff_add_card_eq_card hsub
        linarith
      calc ((#Y' : ℝ) - (#Y'_low : ℝ)) * ((α - 3 * ε' / 4) * p)
          = ∑ _y ∈ Y' \ Y'_low, (α - 3 * ε' / 4) * p := by
            rw [sum_const, nsmul_eq_mul, hcard_sdiff]
        _ ≤ ∑ y ∈ Y' \ Y'_low, d y := sum_le_sum fun y hy ↦ by
            have := (mem_sdiff.mp hy).2
            simp only [Y'_low, mem_filter, not_and, not_le] at this
            exact (this (mem_sdiff.mp hy).1).le
        _ ≤ ∑ y ∈ Y', d y := sum_le_sum_of_subset_of_nonneg sdiff_subset fun y _ _ ↦
            div_nonneg (Nat.cast_nonneg _) (Nat.cast_nonneg _)
    have h1 : (ε' / 4) * (#Y' : ℝ) < (α - 3 * ε' / 4) * (#Y'_low : ℝ) := by
      refine lt_of_mul_lt_mul_right ?_ hp0.le
      have hdiff : ((#Y' : ℝ) - (#Y'_low : ℝ)) * ((α - 3 * ε' / 4) * p) <
          (α - ε') * p * (#Y' : ℝ) := hsum_ge.trans_lt hsum_lt
      linarith
    have h2 : (α - 3 * ε' / 4) * (#Y'_low : ℝ) ≤ (#Y'_low : ℝ) := by
      have hα' : α - 3 * ε' / 4 ≤ 1 := by linarith
      simpa using mul_le_mul_of_nonneg_right hα' (Nat.cast_nonneg _)
    have h3 : ε' ^ 2 / 4 * (#Y : ℝ) ≤ (ε' / 4) * (#Y' : ℝ) := by
      have := mul_le_mul_of_nonneg_left hY'card (by positivity : (0 : ℝ) ≤ ε' / 4)
      linarith
    linarith
  have hY'low_pos : (0 : ℝ) < (#Y'_low : ℝ) := lt_trans (by positivity) hY'low
  -- Step 2 & Step 3: Chebyshev bounds on BadA and BadB
  have hbadA_card := card_badA_le G hε'0 hε'1 hα1 hp0 hm2 hmS hpm
    ((filter_subset _ Y').trans hY'Y) hY'low_pos (fun y hy ↦ (mem_filter.mp hy).2)
  let Y_good := Y.filter fun y ↦ (α - ε' / 4) * p ≤ d y
  have hbadB_card := card_badB_le G hε'0 hε'α hα1 hp0 hYpos hm2 hmS hpm
  -- Step 4: Pigeonhole choice of good fingerprint F
  let BadA := (S.powersetCard m).filter fun F ↦
    (1 / 2 : ℝ) * (#Y'_low : ℝ) < (#(Y'_low \ Uf F) : ℝ)
  let BadB := (S.powersetCard m).filter fun F ↦
    (ε' ^ 3 / 64) * p * (#Y : ℝ) < ∑ y ∈ Uf F ∩ Y_good, d y
  have hchoose_pos : (0 : ℝ) < ((#S).choose m : ℝ) := Nat.cast_pos.mpr (Nat.choose_pos hmS)
  have hunion_lt : #(BadA ∪ BadB) < #(S.powersetCard m) := by
    have hreal : (#(BadA ∪ BadB) : ℝ) < (#(S.powersetCard m) : ℝ) := by
      have hu : (#(BadA ∪ BadB) : ℝ) ≤ (#BadA : ℝ) + (#BadB : ℝ) := by
        exact_mod_cast card_union_le BadA BadB
      rw [card_powersetCard]; linarith
    exact Nat.cast_lt.mp hreal
  obtain ⟨F, hFS, hFnot⟩ := exists_mem_notMem_of_card_lt_card hunion_lt
  have hFsub : F ⊆ S := (mem_powersetCard.mp hFS).1
  have hUeq : Y.filter (fun y ↦ (#({x ∈ F | G.Adj x y}) : ℝ) ≤ (α - ε' / 2) * p * (m : ℝ)) =
      Uf F := by
    ext y; simp only [Uf, mem_filter, hfilter_inter F hFsub y]
  have hA : (#(Y'_low \ Uf F) : ℝ) ≤ (1 / 2 : ℝ) * (#Y'_low : ℝ) := by
    by_contra hlt; exact hFnot (mem_union_left _ (mem_filter.mpr ⟨hFS, not_le.mp hlt⟩))
  have hB : ∑ y ∈ Uf F ∩ Y_good, d y ≤ (ε' ^ 3 / 64) * p * (#Y : ℝ) := by
    by_contra hlt; exact hFnot (mem_union_right _ (mem_filter.mpr ⟨hFS, not_le.mp hlt⟩))
  have hUcard : ε' ^ 2 / 8 * (#Y : ℝ) ≤ (#(Uf F) : ℝ) := by
    have hadd : (#(Y'_low \ Uf F) : ℝ) + (#(Y'_low ∩ Uf F) : ℝ) = (#Y'_low : ℝ) := by
      exact_mod_cast card_sdiff_add_card_inter Y'_low (Uf F)
    have hsub : (#(Y'_low ∩ Uf F) : ℝ) ≤ (#(Uf F) : ℝ) := by
      exact_mod_cast card_le_card inter_subset_right
    linarith
  refine ⟨F, hFS, ?_, ?_⟩
  · rw [hUeq]; exact hUcard
  · rw [hUeq, hinter_sum (Uf F)]
    have hsplit : ∑ y ∈ Uf F, d y =
        (∑ y ∈ Uf F \ Y_good, d y) + (∑ y ∈ Uf F ∩ Y_good, d y) := by
      rw [← sum_union (disjoint_sdiff_inter (Uf F) Y_good), sdiff_union_inter]
    have hlow_sum : ∑ y ∈ Uf F \ Y_good, d y ≤ (α - ε' / 4) * p * (#(Uf F) : ℝ) := by
      calc ∑ y ∈ Uf F \ Y_good, d y
          ≤ ∑ _y ∈ Uf F \ Y_good, (α - ε' / 4) * p := sum_le_sum fun y hy ↦ by
            have hyU : y ∈ Uf F := (mem_sdiff.mp hy).1
            have hny : y ∉ Y_good := (mem_sdiff.mp hy).2
            have hyY : y ∈ Y := (mem_filter.mp hyU).1
            simp only [Y_good, mem_filter, hyY, true_and, not_le] at hny
            exact hny.le
        _ = (#(Uf F \ Y_good) : ℝ) * ((α - ε' / 4) * p) := by rw [sum_const, nsmul_eq_mul]
        _ ≤ (#(Uf F) : ℝ) * ((α - ε' / 4) * p) :=
            mul_le_mul_of_nonneg_right (Nat.cast_le.mpr (card_le_card sdiff_subset))
              (mul_nonneg (by linarith) hp0.le)
        _ = _ := by ring
    have hgood_sum : ∑ y ∈ Uf F ∩ Y_good, d y ≤ (ε' / 8) * p * (#(Uf F) : ℝ) := by
      calc ∑ y ∈ Uf F ∩ Y_good, d y
          ≤ (ε' ^ 3 / 64) * p * (#Y : ℝ) := hB
        _ = (ε' / 8) * p * (ε' ^ 2 / 8 * (#Y : ℝ)) := by ring
        _ ≤ (ε' / 8) * p * (#(Uf F) : ℝ) :=
            mul_le_mul_of_nonneg_left hUcard (by positivity)
    have htot : ∑ y ∈ Uf F, d y ≤ (α - ε' / 8) * p * (#(Uf F) : ℝ) := by linarith
    calc (#S : ℝ) * ∑ y ∈ Uf F, d y
        ≤ (#S : ℝ) * ((α - ε' / 8) * p * (#(Uf F) : ℝ)) :=
          mul_le_mul_of_nonneg_left htot hSpos.le
      _ = (α - ε' / 8) * p * (#S : ℝ) * (#(Uf F) : ℝ) := by ring

/-- Fixed-size exception bound via low-degree fingerprints: if `(X, Y)` satisfies the
`(ε₀, α, p)`-lower-density condition with `0 < ε' < α ≤ 1`, `0 < p`,
`0 < ε₀ ≤ min (ε' ^ 2 / 8) (ε' / 16)`, `2 ≤ m`, `4096 / ε' ^ 5 / p ≤ m`, `m ≤ (ε' / 32) * s`,
and `t₀ = ⌈(ε' / 32) * s⌉`, then at most `8 ^ s * ε₀ ^ t₀ * (#X).choose s` subsets
`S ∈ X.powersetCard s` admit `Y' ⊆ Y` of size at least `ε' * #Y` with
`e_G(S, Y') < (α - ε') * p * #S * #Y'`. -/
theorem card_lowDensitySubsets_le {V : Type*}
    (G : _root_.SimpleGraph V) [DecidableRel G.Adj]
    {α ε' ε₀ p : ℝ} (hε'0 : 0 < ε') (hε'α : ε' < α) (hα1 : α ≤ 1) (hp0 : 0 < p)
    (hε₀0 : 0 < ε₀) (hε₀_sq : ε₀ ≤ ε' ^ 2 / 8) (hε₀_16 : ε₀ ≤ ε' / 16)
    {X Y : Finset V} (hY : Y.Nonempty) {s m : ℕ}
    (hm2 : 2 ≤ m) (hmC : 4096 / ε' ^ 5 / p ≤ (m : ℝ))
    (hm_le_s32 : (m : ℝ) ≤ ε' / 32 * (s : ℝ))
    (hlow : ∀ A ⊆ X, ∀ B ⊆ Y, ε₀ * (#X : ℝ) ≤ (#A : ℝ) → ε₀ * (#Y : ℝ) ≤ (#B : ℝ) →
      (α - ε₀) * p ≤ (G.edgeDensity A B : ℝ)) :
    let t₀ := Nat.ceil (ε' / 32 * (s : ℝ))
    (#((X.powersetCard s).filter fun S ↦
        ∃ Y' ⊆ Y, ε' * (#Y : ℝ) ≤ (#Y' : ℝ) ∧
          (#(G.interedges S Y') : ℝ) < (α - ε') * p * (#S : ℝ) * (#Y' : ℝ)) : ℝ) ≤
      (8 : ℝ) ^ s * ε₀ ^ t₀ * ((#X).choose s : ℝ) := by
  classical
  set t₀ : ℕ := Nat.ceil (ε' / 32 * (s : ℝ))
  let BadS : Finset (Finset V) := (X.powersetCard s).filter fun S ↦
    ∃ Y' ⊆ Y, ε' * (#Y : ℝ) ≤ (#Y' : ℝ) ∧
      (#(G.interedges S Y') : ℝ) < (α - ε') * p * (#S : ℝ) * (#Y' : ℝ)
  change (#BadS : ℝ) ≤ (8 : ℝ) ^ s * ε₀ ^ t₀ * ((#X).choose s : ℝ)
  have hε'1 : ε' < 1 := hε'α.trans_le hα1
  have hmS : m ≤ s := by
    have : (m : ℝ) ≤ (s : ℝ) := by nlinarith
    exact_mod_cast this
  have hs_pos : (0 : ℝ) < (s : ℝ) := Nat.cast_pos.mpr (by omega)
  by_cases hs_big : ε₀ * (#X : ℝ) ≤ (s : ℝ)
  · have hemp : BadS = ∅ := eq_empty_iff_forall_notMem.mpr fun S hS ↦ by
      rcases mem_filter.mp hS with ⟨hSP, Y', hY'Y, hY'c, hY'e⟩
      rcases mem_powersetCard.mp hSP with ⟨hSX, hSc⟩
      have hSpos : (0 : ℝ) < (#S : ℝ) := by rw [hSc]; exact hs_pos
      have hY'pos : (0 : ℝ) < (#Y' : ℝ) :=
        (mul_pos hε'0 (Nat.cast_pos.mpr hY.card_pos)).trans_le hY'c
      have hd := hlow S hSX Y' hY'Y (by rw [hSc]; exact hs_big)
        ((mul_le_mul_of_nonneg_right (by linarith : ε₀ ≤ ε') (Nat.cast_nonneg _)).trans hY'c)
      rw [_root_.SimpleGraph.edgeDensity_def, Rat.cast_div, Rat.cast_natCast, Rat.cast_mul,
        Rat.cast_natCast, Rat.cast_natCast, le_div_iff₀ (mul_pos hSpos hY'pos)] at hd
      have : (α - ε') * p * (#S : ℝ) * (#Y' : ℝ) ≤
          (α - ε₀) * p * ((#S : ℝ) * (#Y' : ℝ)) := by
        have h1 : α - ε' ≤ α - ε₀ := by linarith
        nlinarith [mul_pos hSpos hY'pos]
      linarith
    rw [hemp, card_empty, Nat.cast_zero]; positivity
  push Not at hs_big
  have h2sN : 2 * s ≤ #X := by
    have : (2 : ℝ) * (s : ℝ) ≤ (#X : ℝ) := by nlinarith
    exact_mod_cast this
  let Uf : Finset V → Finset V := fun F ↦
    Y.filter fun y ↦ (#({x ∈ F | G.Adj x y}) : ℝ) ≤ (α - ε' / 2) * p * (m : ℝ)
  let Bf : Finset V → Finset V := fun F ↦
    X.filter fun x ↦ (#({y ∈ Uf F | G.Adj x y}) : ℝ) < (α - ε₀) * p * (#(Uf F) : ℝ)
  let GoodF : Finset (Finset V) :=
    (X.powersetCard m).filter fun F ↦ ε₀ * (#Y : ℝ) ≤ (#(Uf F) : ℝ)
  let M : ℕ := Nat.floor (ε₀ * (#X : ℝ))
  have hM_le : (M : ℝ) ≤ ε₀ * (#X : ℝ) := Nat.floor_le (by positivity)
  have hBf_le : ∀ F ∈ GoodF, #(Bf F) ≤ M := by
    intro F hF
    have hUge : ε₀ * (#Y : ℝ) ≤ (#(Uf F) : ℝ) := (mem_filter.mp hF).2
    have hB_lt : (#(Bf F) : ℝ) < ε₀ * (#X : ℝ) := by
      by_contra hBge; push Not at hBge
      have hXpos : (0 : ℝ) < (#X : ℝ) := by nlinarith
      have hBpos : (0 : ℝ) < (#(Bf F) : ℝ) := (mul_pos hε₀0 hXpos).trans_le hBge
      have hBne : (Bf F).Nonempty := card_pos.mp (Nat.cast_pos.mp hBpos)
      have hUpos : (0 : ℝ) < (#(Uf F) : ℝ) :=
        (mul_pos hε₀0 (Nat.cast_pos.mpr hY.card_pos)).trans_le hUge
      have hd := hlow (Bf F) (filter_subset _ X) (Uf F) (filter_subset _ Y) hBge hUge
      rw [_root_.SimpleGraph.edgeDensity_def, Rat.cast_div, Rat.cast_natCast, Rat.cast_mul,
        Rat.cast_natCast, Rat.cast_natCast, le_div_iff₀ (mul_pos hBpos hUpos)] at hd
      have hsum_lt : (#(G.interedges (Bf F) (Uf F)) : ℝ) <
          ∑ _x ∈ Bf F, (α - ε₀) * p * (#(Uf F) : ℝ) := by
        have hnat : #(G.interedges (Bf F) (Uf F)) =
            ∑ x ∈ Bf F, #{y ∈ Uf F | G.Adj x y} := by
          rw [G.interedges_def, card_filter, sum_product]; simp_rw [card_filter]
        rw [hnat, Nat.cast_sum]
        exact sum_lt_sum_of_nonempty hBne fun x hx ↦ (mem_filter.mp hx).2
      rw [sum_const, nsmul_eq_mul] at hsum_lt; linarith
    exact Nat.le_floor hB_lt.le
  have hmt0 : m + t₀ ≤ s := by
    have ht0_lt : (t₀ : ℝ) < ε' / 32 * (s : ℝ) + 1 := Nat.ceil_lt_add_one (by positivity)
    have h1 : (2 : ℝ) ≤ (m : ℝ) := by exact_mod_cast hm2
    have : (m : ℝ) + (t₀ : ℝ) < (s : ℝ) + 1 := by nlinarith
    have : m + t₀ < s + 1 := by exact_mod_cast this
    omega
  have hcov : BadS ⊆ GoodF.biUnion fun F ↦
      ((Bf F).powersetCard t₀ ×ˢ X.powersetCard (s - m - t₀)).image
        fun P ↦ F ∪ P.1 ∪ P.2 := by
    intro S hS
    rcases mem_filter.mp hS with ⟨hSP, hbad⟩
    rcases mem_powersetCard.mp hSP with ⟨hSX, hSc⟩
    obtain ⟨F, hFS, hUcard, hUedge⟩ :=
      exists_lowDegree_fingerprint G hε'0 hε'α hα1 hp0 hY hm2 (hSc ▸ hmS) hmC hbad
    rcases mem_powersetCard.mp hFS with ⟨hFsub, hFc⟩
    have hFgood : F ∈ GoodF := mem_filter.mpr ⟨mem_powersetCard.mpr ⟨hFsub.trans hSX, hFc⟩,
      (mul_le_mul_of_nonneg_right hε₀_sq (Nat.cast_nonneg _)).trans hUcard⟩
    have hUpos : (0 : ℝ) < (#(Uf F) : ℝ) :=
      (mul_pos (by positivity : 0 < ε' ^ 2 / 8) (Nat.cast_pos.mpr hY.card_pos)).trans_le hUcard
    have hS_inter_B : ε' / 16 * (s : ℝ) ≤ (#(S ∩ Bf F) : ℝ) := by
      have hnotB : (α - ε₀) * p * (#(Uf F) : ℝ) * (#(S \ Bf F) : ℝ) ≤
          (#(G.interedges S (Uf F)) : ℝ) := by
        have hnat : #(G.interedges S (Uf F)) = ∑ x ∈ S, #{y ∈ Uf F | G.Adj x y} := by
          rw [G.interedges_def, card_filter, sum_product]; simp_rw [card_filter]
        rw [hnat, Nat.cast_sum]
        calc (α - ε₀) * p * (#(Uf F) : ℝ) * (#(S \ Bf F) : ℝ)
            = ∑ _x ∈ S \ Bf F, (α - ε₀) * p * (#(Uf F) : ℝ) := by
              rw [sum_const, nsmul_eq_mul]; ring
          _ ≤ ∑ x ∈ S \ Bf F, (#{y ∈ Uf F | G.Adj x y} : ℝ) := sum_le_sum fun x hx ↦ by
              have hxS : x ∈ S := (mem_sdiff.mp hx).1
              have hnx : x ∉ Bf F := (mem_sdiff.mp hx).2
              simp only [Bf, mem_filter, hSX hxS, true_and, not_lt] at hnx
              exact hnx
          _ ≤ ∑ x ∈ S, (#{y ∈ Uf F | G.Adj x y} : ℝ) :=
              sum_le_sum_of_subset_of_nonneg sdiff_subset fun _ _ _ ↦ Nat.cast_nonneg _
      have hadd : (#(S \ Bf F) : ℝ) + (#(S ∩ Bf F) : ℝ) = (s : ℝ) := by
        rw [← hSc]; exact_mod_cast card_sdiff_add_card_inter S (Bf F)
      have hUedge' : (#(G.interedges S (Uf F)) : ℝ) ≤
          (α - ε' / 8) * p * (s : ℝ) * (#(Uf F) : ℝ) := by simpa [hSc] using hUedge
      have hpu : 0 < p * (#(Uf F) : ℝ) := mul_pos hp0 hUpos
      have hdiv : (α - ε₀) * (#(S \ Bf F) : ℝ) ≤ (α - ε' / 8) * (s : ℝ) := by nlinarith
      have hgap : (ε' / 8 - ε₀) * (s : ℝ) ≤ (α - ε₀) * (#(S ∩ Bf F) : ℝ) := by nlinarith
      nlinarith
    have ht0_le : t₀ ≤ #((S \ F) ∩ Bf F) := by
      have hsub : S ∩ Bf F ⊆ F ∪ ((S \ F) ∩ Bf F) := fun x hx ↦ by
        rcases mem_inter.mp hx with ⟨hxS, hxB⟩
        by_cases hxF : x ∈ F
        · exact mem_union_left _ hxF
        · exact mem_union_right _ (mem_inter.mpr ⟨mem_sdiff.mpr ⟨hxS, hxF⟩, hxB⟩)
      have hcard_le : (#(S ∩ Bf F) : ℝ) ≤ (m : ℝ) + (#((S \ F) ∩ Bf F) : ℝ) := by
        have h1 := (card_le_card hsub).trans (card_union_le _ _)
        rw [hFc] at h1; exact_mod_cast h1
      exact Nat.ceil_le.mpr (by linarith)
    obtain ⟨T, hTsub, hTc⟩ := exists_subset_card_eq ht0_le
    have hT_sub_S : T ⊆ S := hTsub.trans (inter_subset_left.trans sdiff_subset)
    have hT_sub_B : T ⊆ Bf F := hTsub.trans inter_subset_right
    have hdisjFT : Disjoint F T := disjoint_left.mpr fun x hxF hxT ↦
      (mem_sdiff.mp (mem_inter.mp (hTsub hxT)).1).2 hxF
    let R := S \ (F ∪ T)
    have hR_sub_X : R ⊆ X := sdiff_subset.trans hSX
    have hFT_sub_S : F ∪ T ⊆ S := union_subset hFsub hT_sub_S
    have hRc : #R = s - m - t₀ := by
      rw [card_sdiff_of_subset hFT_sub_S, card_union_of_disjoint hdisjFT, hSc, hFc, hTc]; omega
    refine mem_biUnion.mpr ⟨F, hFgood, mem_image.mpr ⟨(T, R),
      mem_product.mpr ⟨mem_powersetCard.mpr ⟨hT_sub_B, hTc⟩,
        mem_powersetCard.mpr ⟨hR_sub_X, hRc⟩⟩, ?_⟩⟩
    change F ∪ T ∪ (S \ (F ∪ T)) = S
    exact union_sdiff_of_subset hFT_sub_S
  have hcard_BadS : (#BadS : ℝ) ≤
      ((#X).choose m : ℝ) * (M.choose t₀ : ℝ) * ((#X).choose (s - m - t₀) : ℝ) := by
    have h1 : #BadS ≤ ∑ F ∈ GoodF,
        #(((Bf F).powersetCard t₀ ×ˢ X.powersetCard (s - m - t₀)).image
          fun P ↦ F ∪ P.1 ∪ P.2) :=
      (card_le_card hcov).trans card_biUnion_le
    have h2 : ∑ F ∈ GoodF,
        #(((Bf F).powersetCard t₀ ×ˢ X.powersetCard (s - m - t₀)).image
          fun P ↦ F ∪ P.1 ∪ P.2) ≤
        ∑ _F ∈ GoodF, M.choose t₀ * (#X).choose (s - m - t₀) :=
      sum_le_sum fun F hF ↦ by
        calc _ ≤ #((Bf F).powersetCard t₀ ×ˢ X.powersetCard (s - m - t₀)) := card_image_le
          _ = (#(Bf F)).choose t₀ * (#X).choose (s - m - t₀) := by
              rw [card_product, card_powersetCard, card_powersetCard]
          _ ≤ M.choose t₀ * (#X).choose (s - m - t₀) :=
              Nat.mul_le_mul_right _ (Nat.choose_le_choose t₀ (hBf_le F hF))
    have h3 : #GoodF ≤ (#X).choose m := by
      simpa [card_powersetCard] using card_le_card (filter_subset _ (X.powersetCard m))
    have hnat : #BadS ≤ (#X).choose m * (M.choose t₀ * (#X).choose (s - m - t₀)) := by
      calc #BadS ≤ ∑ _F ∈ GoodF, M.choose t₀ * (#X).choose (s - m - t₀) := h1.trans h2
        _ = #GoodF * (M.choose t₀ * (#X).choose (s - m - t₀)) := by rw [sum_const, smul_eq_mul]
        _ ≤ (#X).choose m * (M.choose t₀ * (#X).choose (s - m - t₀)) :=
            Nat.mul_le_mul_right _ h3
    have hcast : (#BadS : ℝ) ≤
        ((#X).choose m : ℝ) * ((M.choose t₀ : ℝ) * ((#X).choose (s - m - t₀) : ℝ)) := by
      exact_mod_cast hnat
    linarith
  exact hcard_BadS.trans
    (choose_triple_le hε₀0.le (by omega : m + t₀ + (s - m - t₀) = s) h2sN hM_le)

end FingerprintCompression

end PaperLib.SimpleGraph
