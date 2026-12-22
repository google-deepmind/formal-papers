module

public import PaperLib.Combinatorics.RandomBipartite.Basic

import Mathlib.Algebra.Order.Field.GeomSum
import Mathlib.Analysis.Complex.ExponentialBounds
import Mathlib.Data.Nat.Choose.Bounds
import Mathlib.Probability.Moments.Variance

/-!
# Small-Set Expansion and Conditional Sprinkling for Random $k$-Left-Regular Bipartite Graphs

Quantitative small-set vertex expansion and conditional sprinkling bounds for uniform random
$k$-left-regular bipartite configurations `ω : SimpleGraph.KLeftRegularConfig m n k`, developed
entirely under standard Lean axioms.

## Main declarations

- `SimpleGraph.KLeftRegularConfig.small_set_expansion_fail_prob_le`: `5 / n` upper bound on the
  failure probability of `5 / 4`-expansion for left subsets of size at most `n / 8000`.
- `SimpleGraph.KLeftRegularConfig.small_hall_violator_subset_small_expansion_fail`: inclusion of
  non-matching configurations with a Hall violator of size at most `n / 8000` into the small-set
  `5 / 4`-expansion failure event.
- `SimpleGraph.KLeftRegularConfig.noLPM_prob_le_of_le`: monotonicity of the non-matching
  probability in the number of left vertices.
- `SimpleGraph.KLeftRegularConfig.sprinkling_expansion_fail_prob_le`: conditional sprinkling
  upper bound on `(1 + η)`-expansion failure at `m` left vertices in terms of `5 / n` and the
  non-matching probability at `m' = m + d` left vertices.
- `SimpleGraph.KLeftRegularConfig.exists_expansion_fail_prob_le_of_lpm_bound`: asymptotic
  `O(1 / n)` upgrade from a non-matching probability bound at density `α'` to a `(1 + η)`-expansion
  failure probability bound at any lower density `α < α'`.

## References

* Megha Khosla, Avishek Anand, *Revisiting the Auction Algorithm for Weighted Bipartite Perfect
  Matchings*, arXiv:2101.07155 (2021) (source licensed under CC BY 4.0).
-/

public section

open Filter Finset MeasureTheory ProbabilityTheory
open scoped ENNReal Nat

namespace SimpleGraph

/-! ### 1. Quantitative small-set expansion -/

section SmallSetExpansion

private lemma card_kSubset_filter_subset (n k : ℕ) (T : Finset (Fin n)) :
    (Finset.univ.filter fun A : KSubset n k ↦ A.val ⊆ T).card = T.card.choose k := by
  rw [← Finset.card_powersetCard k T]
  refine Finset.card_bij (fun A _ ↦ A.val) (fun A hA ↦ ?_) (fun _ _ _ _ h ↦ KSubset.ext h)
    (fun B hB ↦ ?_)
  · exact Finset.mem_powersetCard.mpr ⟨(Finset.mem_filter.mp hA).2, A.card_eq⟩
  · rw [Finset.mem_powersetCard] at hB
    exact ⟨⟨B, hB.2⟩, Finset.mem_filter.mpr ⟨Finset.mem_univ _, hB.1⟩, rfl⟩

private lemma kSubsetUniformPMF_real_subset (n k : ℕ) (hkn : k ≤ n) (T : Finset (Fin n)) :
    ((kSubsetUniformPMF n k hkn).toMeasure).real {A : KSubset n k | A.val ⊆ T} =
      (T.card.choose k : ℝ) / (n.choose k : ℝ) := by
  classical
  let F : Finset (KSubset n k) := Finset.univ.filter fun A ↦ A.val ⊆ T
  have hF : (F : Set (KSubset n k)) = {A : KSubset n k | A.val ⊆ T} := by ext A; simp [F]
  have hU : (F : Set (KSubset n k)) = ⋃ A ∈ F, ({A} : Set (KSubset n k)) := by ext A; simp
  rw [measureReal_def, ← hF, hU,
    measure_biUnion_finset (fun _ _ _ _ hne ↦ Set.disjoint_singleton.mpr hne)
      (fun A _ ↦ measurableSet_singleton A),
    Finset.sum_congr rfl (fun A _ ↦ kSubsetUniformPMF_toMeasure_singleton n k hkn A),
    Finset.sum_const, nsmul_eq_mul, card_kSubset_filter_subset, ← div_eq_mul_inv,
    ENNReal.toReal_div, ENNReal.toReal_natCast, ENNReal.toReal_natCast]

private lemma kLeftRegularMeasure_real_all_subset (m n k : ℕ) (hkn : k ≤ n)
    (S : Finset (Fin m)) (T : Finset (Fin n)) :
    (kLeftRegularMeasure m n k hkn).real {ω | ∀ u ∈ S, (ω u).val ⊆ T} =
      ((T.card.choose k : ℝ) / (n.choose k : ℝ)) ^ S.card := by
  classical
  let A : Set (KLeftRegularConfig m n k) := {ω | ∀ u ∈ S, (ω u).val ⊆ T}
  let F : Fin m → Finset (KSubset n k) := fun u ↦
    if u ∈ S then Finset.univ.filter fun B : KSubset n k ↦ B.val ⊆ T else Finset.univ
  have hA_card : A.toFinset.card = ∏ u : Fin m, (F u).card := by
    rw [← Finset.card_pi]
    refine Finset.card_bij (fun ω _ u _ ↦ ω u) (fun ω hω ↦ ?_)
      (fun _ _ _ _ h ↦ funext fun u ↦ congrFun (congrFun h u) (Finset.mem_univ u))
      (fun g hg ↦ ?_)
    · rw [Set.mem_toFinset] at hω; rw [Finset.mem_pi]; intro u _; dsimp only [F]
      split_ifs with hu
      · exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, hω u hu⟩
      · exact Finset.mem_univ _
    · rw [Finset.mem_pi] at hg
      refine ⟨fun u ↦ g u (Finset.mem_univ u), Set.mem_toFinset.mpr fun u hu ↦ ?_, rfl⟩
      have hgu := hg u (Finset.mem_univ u)
      dsimp only [F] at hgu; split_ifs at hgu; exact (Finset.mem_filter.mp hgu).2
  have hterm : ∀ u : Fin m, ((F u).card : ℝ) / (n.choose k : ℝ) =
      if u ∈ S then (T.card.choose k : ℝ) / (n.choose k : ℝ) else 1 := fun u ↦ by
    dsimp only [F]; split_ifs with hu
    · rw [card_kSubset_filter_subset]
    · rw [Finset.card_univ, Fintype.card_kSubset,
        div_self (Nat.cast_ne_zero.mpr (Nat.choose_pos hkn).ne')]
  rw [show {ω : KLeftRegularConfig m n k | ∀ u ∈ S, (ω u).val ⊆ T} = A from rfl,
    kLeftRegularMeasure_real_apply, hA_card, Nat.cast_prod,
    show ((n.choose k : ℝ) ^ m) = ∏ _u : Fin m, (n.choose k : ℝ) from by
      rw [Finset.prod_const, Finset.card_univ, Fintype.card_fin],
    ← Finset.prod_div_distrib, Finset.prod_congr rfl fun u _ ↦ hterm u,
    Finset.prod_ite_mem, Finset.univ_inter, Finset.prod_const]

private lemma choose_div_choose_le_pow {t n k : ℕ} (htn : t ≤ n) (hkn : k ≤ n) :
    (t.choose k : ℝ) / (n.choose k : ℝ) ≤ ((t : ℝ) / (n : ℝ)) ^ k := by
  rcases Nat.eq_zero_or_pos n with rfl | hn
  · obtain rfl : k = 0 := by omega
    obtain rfl : t = 0 := by omega
    simp
  · have hdesc : ∀ j, t.descFactorial j * n ^ j ≤ n.descFactorial j * t ^ j := fun j ↦ by
      induction j with
      | zero => simp
      | succ j ih =>
        rw [Nat.descFactorial_succ, Nat.descFactorial_succ, pow_succ, pow_succ]
        have hstep : (t - j) * n ≤ (n - j) * t := by
          rcases le_or_gt t j with h | h
          · simp [Nat.sub_eq_zero_of_le h]
          · zify [h.le, h.le.trans htn]; nlinarith
        calc
          ((t - j) * t.descFactorial j) * (n ^ j * n) = (t.descFactorial j * n ^ j) * ((t - j) * n)
            := by ring
          _ ≤ (n.descFactorial j * t ^ j) * ((n - j) * t) := Nat.mul_le_mul ih hstep
          _ = ((n - j) * n.descFactorial j) * (t ^ j * t) := by ring
    have hdk := hdesc k
    rw [Nat.descFactorial_eq_factorial_mul_choose, Nat.descFactorial_eq_factorial_mul_choose] at hdk
    have hreal : (t.choose k : ℝ) * (n : ℝ) ^ k ≤ (n.choose k : ℝ) * (t : ℝ) ^ k := by
      exact_mod_cast Nat.le_of_mul_le_mul_left (by linarith : k ! * (t.choose k * n ^ k) ≤
        k ! * (n.choose k * t ^ k)) (Nat.factorial_pos k)
    rw [div_pow, div_le_div_iff₀ (Nat.cast_pos.mpr (Nat.choose_pos hkn))
      (pow_pos (Nat.cast_pos.mpr hn) k)]
    exact hreal.trans_eq (mul_comm _ _)

private lemma nat_choose_le_three_mul_div_pow (n r : ℕ) (hr : 1 ≤ r) :
    (n.choose r : ℝ) ≤ (3 * (n : ℝ) / (r : ℝ)) ^ r := by
  have h2 : (r : ℝ) ^ r / (r ! : ℝ) ≤ (3 : ℝ) ^ r := by
    have hsum : (r : ℝ) ^ r / (r ! : ℝ) ≤ Real.exp (r : ℝ) :=
      (Finset.single_le_sum (f := fun i ↦ (r : ℝ) ^ i / (i ! : ℝ))
        (fun _ _ ↦ by positivity) (Finset.mem_range.mpr (Nat.lt_succ_self r))).trans
        (Real.sum_le_exp_of_nonneg (Nat.cast_nonneg r) (r + 1))
    rw [show Real.exp (r : ℝ) = (Real.exp 1) ^ r by rw [← Real.exp_natCast_mul, mul_one]] at hsum
    exact hsum.trans (pow_le_pow_left₀ (Real.exp_nonneg 1) Real.exp_one_lt_three.le r)
  have hfac_pos : (0 : ℝ) < (r ! : ℝ) := Nat.cast_pos.mpr (Nat.factorial_pos r)
  have hinv : (1 : ℝ) / (r ! : ℝ) ≤ (3 / (r : ℝ)) ^ r := by
    rw [div_pow, div_le_div_iff₀ hfac_pos (pow_pos (Nat.cast_pos.mpr hr) r)]
    simpa using (div_le_iff₀ hfac_pos).mp h2
  calc
    (n.choose r : ℝ) ≤ (n : ℝ) ^ r / (r ! : ℝ) := Nat.choose_le_pow_div r n
    _ = (n : ℝ) ^ r * ((1 : ℝ) / (r ! : ℝ)) := by ring
    _ ≤ (n : ℝ) ^ r * (3 / (r : ℝ)) ^ r :=
      mul_le_mul_of_nonneg_left hinv (pow_nonneg (Nat.cast_nonneg n) r)
    _ = (3 * (n : ℝ) / (r : ℝ)) ^ r := by rw [← mul_pow]; ring_nf

private lemma nat_cast_le_three_halves_pow : ∀ s : ℕ, (s : ℝ) ≤ ((3 : ℝ) / 2) ^ s
  | 0 | 1 | 2 => by norm_num
  | s + 3 =>
    have h1 : ((s + 3 : ℕ) : ℝ) ≤ ((3 : ℝ) / 2) * ((s + 2 : ℕ) : ℝ) := by push_cast; linarith
    h1.trans ((mul_le_mul_of_nonneg_left (nat_cast_le_three_halves_pow (s + 2))
      (by norm_num)).trans_eq (pow_succ' _ _).symm)

private lemma small_set_term_bound {m n k s : ℕ} (hk : 3 ≤ k) (hkn : k ≤ n) (hmn : m ≤ n)
    (hs3 : 3 ≤ s) (hsn : 8000 * s ≤ n) :
    let t := (5 * s) / 4
    (m.choose s : ℝ) * (n.choose t : ℝ) * ((t.choose k : ℝ) / (n.choose k : ℝ)) ^ s ≤
      (5 / (4 * (n : ℝ))) * ((3 : ℝ) / 4) ^ s := by
  intro t
  have h4t : 4 * t ≤ 5 * s := Nat.mul_div_le (5 * s) 4
  have ht_ge_s : s ≤ t := (Nat.le_div_iff_mul_le (by norm_num)).mpr (by omega)
  have ht_le_n : t ≤ n := by omega
  have hn_pos : (0 : ℝ) < (n : ℝ) := by exact_mod_cast (by omega : 0 < n)
  have hs_pos : (0 : ℝ) < (s : ℝ) := by exact_mod_cast (by omega : 0 < s)
  have ht_pos : (0 : ℝ) < (t : ℝ) := by exact_mod_cast (by omega : 0 < t)
  set x : ℝ := (5 * (s : ℝ)) / (4 * (n : ℝ))
  have hx_le : x ≤ 1 / 6400 := by
    have : 8000 * (s : ℝ) ≤ (n : ℝ) := by exact_mod_cast hsn
    dsimp only [x]; rw [div_le_div_iff₀ (by positivity) (by norm_num)]; linarith
  have hm_choose : (m.choose s : ℝ) ≤ (3 * (n : ℝ) / (s : ℝ)) ^ s :=
    (by exact_mod_cast Nat.choose_le_choose s hmn : (m.choose s : ℝ) ≤ (n.choose s : ℝ)).trans
      (nat_choose_le_three_mul_div_pow n s (by omega))
  have hprob : ((t.choose k : ℝ) / (n.choose k : ℝ)) ^ s ≤ x ^ (3 * s) := by
    have htx : (t : ℝ) / (n : ℝ) ≤ x := by
      have : 4 * (t : ℝ) ≤ 5 * (s : ℝ) := by exact_mod_cast h4t
      dsimp only [x]; rw [div_le_div_iff₀ hn_pos (by positivity)]; nlinarith
    have hbase : (t.choose k : ℝ) / (n.choose k : ℝ) ≤ x ^ 3 :=
      (choose_div_choose_le_pow ht_le_n hkn).trans
        ((pow_le_pow_of_le_one (by positivity) ((div_le_one hn_pos).mpr (by exact_mod_cast ht_le_n))
          hk).trans (pow_le_pow_left₀ (by positivity) htx 3))
    exact (pow_le_pow_left₀ (by positivity) hbase s).trans_eq (pow_mul x 3 s).symm
  have hpart1 : (3 * (n : ℝ) / (s : ℝ)) ^ s * x ^ s = ((15 : ℝ) / 4) ^ s := by
    rw [← mul_pow]; congr 1; dsimp only [x]; field_simp [hs_pos.ne', hn_pos.ne']; ring
  have hpart2 : (3 * (n : ℝ) / (t : ℝ)) ^ t * x ^ t ≤ ((15 : ℝ) / 4) ^ t := by
    rw [← mul_pow]; refine pow_le_pow_left₀ (by positivity) ?_ t
    have h1 : 3 * (n : ℝ) / (t : ℝ) * x = (15 / 4 : ℝ) * ((s : ℝ) / (t : ℝ)) := by
      dsimp only [x]; field_simp [ht_pos.ne', hn_pos.ne']; ring
    rw [h1]
    exact (mul_le_mul_of_nonneg_left ((div_le_one ht_pos).mpr (by exact_mod_cast ht_ge_s))
      (by norm_num)).trans_eq (mul_one _)
  have hpow34 : ((15 : ℝ) / 4) ^ (s + t) ≤ (34 : ℝ) ^ s := by
    refine le_of_pow_le_pow_left₀ (by norm_num : (4 : ℕ) ≠ 0) (by positivity) ?_
    calc
      (((15 : ℝ) / 4) ^ (s + t)) ^ 4 = ((15 : ℝ) / 4) ^ (4 * (s + t)) := by
        rw [← pow_mul, mul_comm]
      _ ≤ ((15 : ℝ) / 4) ^ (9 * s) := pow_le_pow_right₀ (by norm_num) (by omega)
      _ = (((15 : ℝ) / 4) ^ 9) ^ s := by rw [pow_mul]
      _ ≤ ((34 : ℝ) ^ 4) ^ s := pow_le_pow_left₀ (by positivity) (by norm_num) s
      _ = ((34 : ℝ) ^ s) ^ 4 := by rw [← pow_mul, ← pow_mul, mul_comm]
  have hterm : (m.choose s : ℝ) * (n.choose t : ℝ) * ((t.choose k : ℝ) / (n.choose k : ℝ)) ^ s ≤
      (34 : ℝ) ^ s * x ^ (2 * s - t) := by
    have hsplit : x ^ (3 * s) = x ^ s * x ^ t * x ^ (2 * s - t) := by
      rw [← pow_add, ← pow_add]; congr 1; omega
    calc
      (m.choose s : ℝ) * (n.choose t : ℝ) * ((t.choose k : ℝ) / (n.choose k : ℝ)) ^ s
          ≤ (3 * (n : ℝ) / (s : ℝ)) ^ s * (3 * (n : ℝ) / (t : ℝ)) ^ t * x ^ (3 * s) :=
            mul_le_mul (mul_le_mul hm_choose (nat_choose_le_three_mul_div_pow n t (by omega))
              (by positivity) (by positivity)) hprob (by positivity) (by positivity)
      _ = ((3 * (n : ℝ) / (s : ℝ)) ^ s * x ^ s) *
            ((3 * (n : ℝ) / (t : ℝ)) ^ t * x ^ t) * x ^ (2 * s - t) := by rw [hsplit]; ring
      _ ≤ ((15 : ℝ) / 4) ^ s * ((15 : ℝ) / 4) ^ t * x ^ (2 * s - t) :=
            mul_le_mul (mul_le_mul (le_of_eq hpart1) hpart2 (by positivity) (by positivity))
              le_rfl (by positivity) (by positivity)
      _ = ((15 : ℝ) / 4) ^ (s + t) * x ^ (2 * s - t) := by rw [← pow_add]
      _ ≤ (34 : ℝ) ^ s * x ^ (2 * s - t) := mul_le_mul_of_nonneg_right hpow34 (by positivity)
  have hroot : (m.choose s : ℝ) * (n.choose t : ℝ) *
      ((t.choose k : ℝ) / (n.choose k : ℝ)) ^ s ≤ x * ((1 : ℝ) / 2) ^ s := by
    refine le_of_pow_le_pow_left₀ two_ne_zero (by positivity) ?_
    calc
      ((m.choose s : ℝ) * (n.choose t : ℝ) * ((t.choose k : ℝ) / (n.choose k : ℝ)) ^ s) ^ 2
          ≤ ((34 : ℝ) ^ s * x ^ (2 * s - t)) ^ 2 := pow_le_pow_left₀ (by positivity) hterm 2
      _ = (1156 : ℝ) ^ s * x ^ (2 * (2 * s - t)) := by
            rw [mul_pow, pow_right_comm (34 : ℝ) s 2, ← pow_mul x (2 * s - t) 2,
              mul_comm (2 * s - t) 2]
            norm_num [show (34 : ℝ) ^ 2 = 1156 by norm_num]
      _ ≤ (1156 : ℝ) ^ s * x ^ (s + 2) := mul_le_mul_of_nonneg_left
            (pow_le_pow_of_le_one (by positivity) (hx_le.trans (by norm_num)) (by omega))
            (by positivity)
      _ = x ^ 2 * ((1156 : ℝ) * x) ^ s := by rw [pow_add, mul_pow]; ring
      _ ≤ x ^ 2 * ((1 : ℝ) / 4) ^ s := mul_le_mul_of_nonneg_left
            (pow_le_pow_left₀ (by positivity) (by linarith) s) (by positivity)
      _ = (x * ((1 : ℝ) / 2) ^ s) ^ 2 := by rw [mul_pow, pow_right_comm _ s 2]; norm_num
  calc
    (m.choose s : ℝ) * (n.choose t : ℝ) * ((t.choose k : ℝ) / (n.choose k : ℝ)) ^ s
        ≤ x * ((1 : ℝ) / 2) ^ s := hroot
    _ = (5 / (4 * (n : ℝ))) * (s : ℝ) * ((1 : ℝ) / 2) ^ s := by dsimp only [x]; ring
    _ ≤ (5 / (4 * (n : ℝ))) * (((3 : ℝ) / 2) ^ s) * ((1 : ℝ) / 2) ^ s :=
          mul_le_mul_of_nonneg_right
            (mul_le_mul_of_nonneg_left (nat_cast_le_three_halves_pow s) (by positivity))
            (by positivity)
    _ = (5 / (4 * (n : ℝ))) * ((3 : ℝ) / 4) ^ s := by rw [mul_assoc, ← mul_pow]; norm_num

/-- Quantitative small-set expansion bound under standard Lean axioms: for `k ≥ 3` and `m ≤ n`,
the probability that a uniform random $k$-left-regular configuration has a left subset `S` of size
`|S| ≤ n / 8000` with fewer than `(5 / 4) * |S|` right neighbors is at most `5 / n`. -/
theorem KLeftRegularConfig.small_set_expansion_fail_prob_le
    {m n k : ℕ} (hk : 3 ≤ k) (hkn : k ≤ n) (hmn : m ≤ n) :
    (ProbabilityTheory.kLeftRegularMeasure m n k hkn).real
      {ω : KLeftRegularConfig m n k | ∃ S : Finset (Fin m),
        (S.card : ℝ) ≤ (1 / 8000 : ℝ) * (n : ℝ) ∧
        ((S.biUnion fun u ↦ (ω u).val).card : ℝ) < (5 / 4 : ℝ) * (S.card : ℝ)} ≤
      5 / (n : ℝ) := by
  classical
  let sMax := Nat.min m (n / 8000)
  let bad : Set (KLeftRegularConfig m n k) :=
    {ω | ∃ S : Finset (Fin m),
      (S.card : ℝ) ≤ (1 / 8000 : ℝ) * (n : ℝ) ∧
      ((S.biUnion fun u ↦ (ω u).val).card : ℝ) < (5 / 4 : ℝ) * (S.card : ℝ)}
  let cover : Set (KLeftRegularConfig m n k) :=
    ⋃ s ∈ Finset.Icc 3 sMax,
      ⋃ S ∈ (Finset.univ : Finset (Fin m)).powersetCard s,
      ⋃ T ∈ (Finset.univ : Finset (Fin n)).powersetCard ((5 * s) / 4),
        {ω : KLeftRegularConfig m n k | ∀ u ∈ S, (ω u).val ⊆ T}
  have hsub : bad ⊆ cover := by
    intro ω ⟨S, hScard, hSfail⟩
    set s := S.card
    have hs3 : 3 ≤ s := by
      by_contra hlt
      rcases Nat.eq_zero_or_pos s with hs0 | hspos
      · simp [Finset.card_eq_zero.mp hs0, hs0] at hSfail
      · obtain ⟨u, hu⟩ := Finset.card_pos.mp hspos
        have hk_le : k ≤ (S.biUnion fun u' ↦ (ω u').val).card := by
          simpa only [KSubset.card_coe] using
            Finset.card_le_card (Finset.subset_biUnion_of_mem (fun u' ↦ (ω u').val) hu)
        have : (k : ℝ) ≤ ((S.biUnion fun u' ↦ (ω u').val).card : ℝ) := by exact_mod_cast hk_le
        have : (s : ℝ) ≤ 2 := by exact_mod_cast (by omega : s ≤ 2)
        have : (3 : ℝ) ≤ (k : ℝ) := by exact_mod_cast hk
        linarith
    have hsm : s ≤ m := by simpa [s] using Finset.card_le_univ S
    have hsn : 8000 * s ≤ n := by exact_mod_cast (by linarith : (8000 : ℝ) * (s : ℝ) ≤ (n : ℝ))
    have hs_mem : s ∈ Finset.Icc 3 sMax :=
      Finset.mem_Icc.mpr ⟨hs3, le_min hsm ((Nat.le_div_iff_mul_le (by norm_num)).mpr (by omega))⟩
    let t := (5 * s) / 4
    have hbi_le_t : (S.biUnion fun u ↦ (ω u).val).card ≤ t := by
      have h4nat : 4 * (S.biUnion fun u ↦ (ω u).val).card < 5 * s := by
        exact_mod_cast (by linarith :
          (4 : ℝ) * ((S.biUnion fun u ↦ (ω u).val).card : ℝ) < 5 * (s : ℝ))
      exact (Nat.le_div_iff_mul_le (by norm_num)).mpr (by linarith [h4nat.le])
    obtain ⟨T, hST, hTcard⟩ := Finset.exists_superset_card_eq hbi_le_t
      (by rw [Fintype.card_fin]; have := Nat.mul_div_le (5 * s) 4; omega : t ≤ Fintype.card (Fin n))
    refine Set.mem_iUnion₂.mpr ⟨s, hs_mem, Set.mem_iUnion₂.mpr
      ⟨S, Finset.mem_powersetCard.mpr ⟨Finset.subset_univ S, rfl⟩,
        Set.mem_iUnion₂.mpr ⟨T, Finset.mem_powersetCard.mpr ⟨Finset.subset_univ T, hTcard⟩,
          fun u hu ↦ (Finset.subset_biUnion_of_mem _ hu).trans hST⟩⟩⟩
  have hunion : (kLeftRegularMeasure m n k hkn).real cover ≤
      ∑ s ∈ Finset.Icc 3 sMax, (m.choose s : ℝ) * (n.choose ((5 * s) / 4) : ℝ) *
        ((((5 * s) / 4).choose k : ℝ) / (n.choose k : ℝ)) ^ s := by
    refine (measureReal_biUnion_finset_le _ _).trans (Finset.sum_le_sum fun s _ ↦ ?_)
    have hS : ∀ S ∈ (Finset.univ : Finset (Fin m)).powersetCard s,
        (kLeftRegularMeasure m n k hkn).real
          (⋃ T ∈ (Finset.univ : Finset (Fin n)).powersetCard ((5 * s) / 4),
            {ω | ∀ u ∈ S, (ω u).val ⊆ T}) ≤
          (n.choose ((5 * s) / 4) : ℝ) *
            ((((5 * s) / 4).choose k : ℝ) / (n.choose k : ℝ)) ^ s := fun S hS ↦ by
      rw [Finset.mem_powersetCard] at hS
      refine (measureReal_biUnion_finset_le _ _).trans_eq ?_
      have hT : ∑ T ∈ (Finset.univ : Finset (Fin n)).powersetCard ((5 * s) / 4),
          (kLeftRegularMeasure m n k hkn).real {ω | ∀ u ∈ S, (ω u).val ⊆ T} =
          ∑ _T ∈ (Finset.univ : Finset (Fin n)).powersetCard ((5 * s) / 4),
            ((((5 * s) / 4).choose k : ℝ) / (n.choose k : ℝ)) ^ s :=
        Finset.sum_congr rfl fun T hT ↦ by
          rw [Finset.mem_powersetCard] at hT; rw [kLeftRegularMeasure_real_all_subset, hS.2, hT.2]
      rw [hT, Finset.sum_const, Finset.card_powersetCard, Finset.card_univ, Fintype.card_fin,
        nsmul_eq_mul]
    refine (measureReal_biUnion_finset_le _ _).trans ((Finset.sum_le_sum hS).trans_eq ?_)
    rw [Finset.sum_const, Finset.card_powersetCard, Finset.card_univ, Fintype.card_fin,
      nsmul_eq_mul]; ring
  have hterm_sum :
      (∑ s ∈ Finset.Icc 3 sMax, (m.choose s : ℝ) * (n.choose ((5 * s) / 4) : ℝ) *
        ((((5 * s) / 4).choose k : ℝ) / (n.choose k : ℝ)) ^ s) ≤
      (5 / (4 * (n : ℝ))) * ∑ s ∈ Finset.Icc 3 sMax, ((3 : ℝ) / 4) ^ s := by
    rw [Finset.mul_sum]; refine Finset.sum_le_sum fun s hs ↦ ?_
    rw [Finset.mem_Icc] at hs
    exact small_set_term_bound hk hkn hmn hs.1
      (by linarith [(Nat.le_div_iff_mul_le (by norm_num)).mp (hs.2.trans (Nat.min_le_right m _))])
  have hgeom : (5 / (4 * (n : ℝ))) * ∑ s ∈ Finset.Icc 3 sMax, ((3 : ℝ) / 4) ^ s ≤ 5 / (n : ℝ) := by
    have hsum_ico : ∑ s ∈ Finset.Icc 3 sMax, ((3 : ℝ) / 4) ^ s ≤
        ∑ s ∈ Finset.Ico 3 (sMax + 1), ((3 : ℝ) / 4) ^ s :=
      Finset.sum_le_sum_of_subset_of_nonneg
        (fun x hx ↦ by simp only [Finset.mem_Icc, Finset.mem_Ico] at hx ⊢; omega)
        fun _ _ _ ↦ by positivity
    have hico : ∑ s ∈ Finset.Ico 3 (sMax + 1), ((3 : ℝ) / 4) ^ s ≤ 4 :=
      (geom_sum_Ico_le_of_lt_one (by norm_num) (by norm_num)).trans (by norm_num)
    exact (mul_le_mul_of_nonneg_left (hsum_ico.trans hico) (by positivity)).trans_eq (by ring)
  exact (measureReal_mono hsub (measure_ne_top _ _)).trans (hunion.trans (hterm_sum.trans hgeom))

/-- Any $k$-left-regular configuration that fails to have a left-perfect matching and admits a
Hall-violating subset `S` of size at most `n / 8000` lies in the small-set `5 / 4`-expansion
failure event. -/
theorem KLeftRegularConfig.small_hall_violator_subset_small_expansion_fail {m n k : ℕ} :
    {ω : KLeftRegularConfig m n k |
      ¬ ω.toGraph.HasLeftPerfectMatching ∧
      ∃ S : Finset (Fin m), (S.card : ℝ) ≤ (1 / 8000 : ℝ) * (n : ℝ) ∧
        (S.biUnion fun u ↦ (ω u).val).card < S.card} ⊆
    {ω : KLeftRegularConfig m n k |
      ∃ S : Finset (Fin m), (S.card : ℝ) ≤ (1 / 8000 : ℝ) * (n : ℝ) ∧
        ((S.biUnion fun u ↦ (ω u).val).card : ℝ) < (5 / 4 : ℝ) * (S.card : ℝ)} := by
  rintro ω ⟨_, S, hScard, hSlt⟩
  have hreal : ((S.biUnion fun u ↦ (ω u).val).card : ℝ) < (S.card : ℝ) := by exact_mod_cast hSlt
  exact ⟨S, hScard, by linarith [Nat.cast_nonneg (α := ℝ) S.card]⟩

end SmallSetExpansion

/-! ### 2. Monotonicity and conditional sprinkling -/

section ConditionalSprinkling

private lemma choose_div_choose_ge_of_large {n k t : ℕ} (h16k : 16000 * k ≤ n)
    (hT : (1 / 8000 : ℝ) * (n : ℝ) < (t : ℝ)) :
    ((1 : ℝ) / 16000) ^ k ≤ (t.choose k : ℝ) / (n.choose k : ℝ) := by
  have hk_le_n : k ≤ n := by omega
  have h16k_real : (16000 : ℝ) * (k : ℝ) ≤ (n : ℝ) := by exact_mod_cast h16k
  have htk : k ≤ t := by exact_mod_cast (by linarith : (k : ℝ) ≤ (t : ℝ))
  have hfac_pos : (0 : ℝ) < (k ! : ℝ) := Nat.cast_pos.mpr (Nat.factorial_pos k)
  have hchoose_n_pos : (0 : ℝ) < (n.choose k : ℝ) := Nat.cast_pos.mpr (Nat.choose_pos hk_le_n)
  have hratio : (t.choose k : ℝ) / (n.choose k : ℝ) =
      ∏ i ∈ Finset.range k, ((t - i : ℕ) : ℝ) / ((n - i : ℕ) : ℝ) := by
    have hprod_eq : ∀ r : ℕ, (r.choose k : ℝ) * (k ! : ℝ) =
        ∏ i ∈ Finset.range k, ((r - i : ℕ) : ℝ) := fun r ↦ by
      have h1 := Nat.descFactorial_eq_factorial_mul_choose r k
      rw [Nat.descFactorial_eq_prod_range] at h1
      simpa [Nat.cast_mul, Nat.cast_prod] using
        congrArg (Nat.cast (R :=
          ℝ)) (by linarith : r.choose k * k ! = ∏ i ∈ Finset.range k, (r - i))
    rw [Finset.prod_div_distrib, ← hprod_eq t, ← hprod_eq n]
    field_simp [hfac_pos.ne', hchoose_n_pos.ne']
  rw [hratio, show ((1 : ℝ) / 16000) ^ k = ∏ _i ∈ Finset.range k, ((1 : ℝ) / 16000) by
    rw [Finset.prod_const, Finset.card_range]]
  refine Finset.prod_le_prod₀ (fun _ _ ↦ by norm_num) fun i hi ↦ ?_
  rw [Finset.mem_range] at hi
  refine (le_div_iff₀ (by exact_mod_cast Nat.sub_pos_of_lt (hi.trans_le hk_le_n))).mpr ?_
  rw [Nat.cast_sub (hi.le.trans hk_le_n), Nat.cast_sub (hi.le.trans htk)]
  have hi_real : (i : ℝ) ≤ (k : ℝ) := by exact_mod_cast hi.le
  linarith [Nat.cast_nonneg (α := ℝ) i]

private lemma sprinkling_chebyshev_lower_bound {n k d : ℕ} (hkn : k ≤ n)
    (h16k : 16000 * k ≤ n) (T : Finset (Fin n)) (hT : (1 / 8000 : ℝ) * (n : ℝ) < (T.card : ℝ))
    (threshold : ℝ) (hthresh : threshold < (d : ℝ) * ((1 : ℝ) / 16000) ^ k / 2)
    (hd : 8 ≤ (d : ℝ) * ((1 : ℝ) / 16000) ^ k) :
    (1 / 2 : ℝ) ≤ (kLeftRegularMeasure d n k hkn).real
      {ω_ex : KLeftRegularConfig d n k |
        threshold < ((Finset.univ.filter fun i : Fin d ↦ (ω_ex i).val ⊆ T).card : ℝ)} := by
  classical
  let μ₀ : Measure (KSubset n k) := (kSubsetUniformPMF n k hkn).toMeasure
  let μ_d : Measure (KLeftRegularConfig d n k) := kLeftRegularMeasure d n k hkn
  let X_coord : KSubset n k → ℝ := fun A ↦ if A.val ⊆ T then 1 else 0
  let X : KLeftRegularConfig d n k → ℝ := ∑ i : Fin d, fun ω_ex ↦ X_coord (ω_ex i)
  have hX_coord_meas : AEStronglyMeasurable X_coord μ₀ := AEStronglyMeasurable.of_discrete
  have hX_coord_memLp : MemLp X_coord 2 μ₀ :=
    MemLp.of_bound hX_coord_meas 1 (Filter.Eventually.of_forall fun A ↦ by
      dsimp only [X_coord]; split_ifs <;> norm_num)
  have hX_comp_memLp : ∀ i : Fin d,
      MemLp (fun ω_ex : KLeftRegularConfig d n k ↦ X_coord (ω_ex i)) 2 μ_d := fun i ↦
    hX_coord_memLp.comp_measurePreserving (measurePreserving_eval (fun _ : Fin d ↦ μ₀) i)
  have hX_memLp : MemLp X 2 μ_d :=
    Finset.sum_induction (fun i (ω_ex : KLeftRegularConfig d n k) ↦ X_coord (ω_ex i))
      (fun f ↦ MemLp f 2 μ_d) (fun _ _ ha hb ↦ ha.add hb) MemLp.zero fun i _ ↦ hX_comp_memLp i
  set p : ℝ := (T.card.choose k : ℝ) / (n.choose k : ℝ)
  have hp₀_le_p : ((1 : ℝ) / 16000) ^ k ≤ p := choose_div_choose_ge_of_large h16k hT
  have h_int_coord : μ₀[X_coord] = p := by
    let F : Set (KSubset n k) := {A : KSubset n k | A.val ⊆ T}
    rw [show X_coord = F.indicator 1 by ext A; simp [X_coord, F, Set.indicator],
      integral_indicator_one (Set.toFinite F).measurableSet, kSubsetUniformPMF_real_subset]
  have h_int_X : μ_d[X] = (d : ℝ) * p := by
    simp_rw [X, Finset.sum_apply]
    rw [integral_finsetSum Finset.univ fun i _ ↦ (hX_comp_memLp i).integrable one_le_two]
    have hterm : ∀ i : Fin d, ∫ ω_ex, X_coord (ω_ex i) ∂μ_d = p := fun i ↦ by
      have mp : MeasurePreserving (fun f : KLeftRegularConfig d n k ↦ f i) μ_d μ₀ :=
        measurePreserving_eval (fun _ : Fin d ↦ μ₀) i
      have hfm : AEStronglyMeasurable X_coord
          (Measure.map (fun f : KLeftRegularConfig d n k ↦ f i) μ_d) := by
        rw [mp.map_eq]; exact hX_coord_meas
      have him := integral_map (μ := μ_d) (measurable_pi_apply i).aemeasurable hfm
      rw [mp.map_eq] at him; exact him.symm.trans h_int_coord
    simp_rw [hterm, Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
  have h_var_coord : variance X_coord μ₀ ≤ p := by
    have hle := variance_le_sub_mul_sub (μ := μ₀) (a := 0) (b := 1)
      (Filter.Eventually.of_forall fun A ↦ by dsimp only [X_coord]; split_ifs <;> norm_num)
      hX_coord_meas.aemeasurable
    rw [h_int_coord, sub_zero] at hle
    have hp_nonneg : 0 ≤ p := by positivity
    have := mul_le_mul_of_nonneg_right (by linarith : 1 - p ≤ 1) hp_nonneg
    linarith
  have h_var_X : variance X μ_d ≤ (d : ℝ) * p := by
    have hv : variance X μ_d = ∑ _i : Fin d, variance X_coord μ₀ :=
      variance_sum_pi (μ := fun _ : Fin d ↦ μ₀) (fun _ ↦ hX_coord_memLp)
    rw [hv, Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
    exact mul_le_mul_of_nonneg_left h_var_coord (Nat.cast_nonneg d)
  have h_dp_ge : 8 ≤ (d : ℝ) * p :=
    hd.trans (mul_le_mul_of_nonneg_left hp₀_le_p (Nat.cast_nonneg d))
  have h_ex_pos : 0 < μ_d[X] := by linarith
  have h_thresh_le : threshold ≤ μ_d[X] / 2 := by
    have := mul_le_mul_of_nonneg_left hp₀_le_p (Nat.cast_nonneg d); linarith [h_int_X]
  let failSet : Set (KLeftRegularConfig d n k) :=
    {ω_ex | ((Finset.univ.filter fun i : Fin d ↦ (ω_ex i).val ⊆ T).card : ℝ) ≤ threshold}
  let devSet : Set (KLeftRegularConfig d n k) := {ω_ex | μ_d[X] / 2 ≤ |X ω_ex - μ_d[X]|}
  have hsub : failSet ⊆ devSet := fun ω_ex hω ↦ by
    change ((Finset.univ.filter fun i : Fin d ↦ (ω_ex i).val ⊆ T).card : ℝ) ≤ threshold at hω
    change μ_d[X] / 2 ≤ |X ω_ex - μ_d[X]|
    have hX_eval : X ω_ex = ((Finset.univ.filter fun i : Fin d ↦ (ω_ex i).val ⊆ T).card : ℝ) := by
      simp only [X, Finset.sum_apply, X_coord, Finset.sum_boole]
    rw [← hX_eval] at hω
    exact (by linarith [hω.trans h_thresh_le] : μ_d[X] / 2 ≤ -(X ω_ex - μ_d[X])).trans
      (neg_le_abs _)
  have hcheb_real : μ_d.real devSet ≤ variance X μ_d / (μ_d[X] / 2) ^ 2 := by
    rw [measureReal_def]
    exact (ENNReal.toReal_mono ENNReal.ofReal_ne_top
      (meas_ge_le_variance_div_sq hX_memLp (by linarith))).trans_eq
      (ENNReal.toReal_ofReal (div_nonneg (variance_nonneg X μ_d) (sq_nonneg _)))
  have hratio_le : variance X μ_d / (μ_d[X] / 2) ^ 2 ≤ 1 / 2 := by
    calc
      variance X μ_d / (μ_d[X] / 2) ^ 2 ≤ μ_d[X] / (μ_d[X] / 2) ^ 2 :=
        div_le_div_of_nonneg_right (h_var_X.trans_eq h_int_X.symm) (sq_nonneg _)
      _ = 4 / μ_d[X] := by field_simp [h_ex_pos.ne']; ring
      _ ≤ 1 / 2 := by rw [div_le_div_iff₀ h_ex_pos (by norm_num)]; linarith
  have hfail_le : μ_d.real failSet ≤ 1 / 2 :=
    (measureReal_mono hsub (measure_ne_top _ _)).trans (hcheb_real.trans hratio_le)
  have hcompl : μ_d.real failSetᶜ = 1 - μ_d.real failSet := by
    rw [measureReal_compl (Set.toFinite failSet).measurableSet, measureReal_def μ_d Set.univ,
      measure_univ, ENNReal.toReal_one]
  rw [show failSetᶜ = {ω_ex : KLeftRegularConfig d n k |
      threshold < ((Finset.univ.filter fun i : Fin d ↦ (ω_ex i).val ⊆ T).card : ℝ)} by
    ext ω_ex; simp [failSet, not_le]] at hcompl
  dsimp only [μ_d] at hcompl hfail_le
  linarith

private noncomputable def mergeMeasurableEquiv (m d m' n k : ℕ) (hmd : m + d = m') :
    KLeftRegularConfig m' n k ≃ᵐ KLeftRegularConfig m n k × KLeftRegularConfig d n k :=
  let e : Fin m ⊕ Fin d ≃ Fin m' := finSumFinEquiv.trans (finCongr hmd)
  (MeasurableEquiv.piCongrLeft (fun _ : Fin m' ↦ KSubset n k) e).symm.trans
    (MeasurableEquiv.sumPiEquivProdPi (fun _ : Fin m ⊕ Fin d ↦ KSubset n k))

private lemma measurePreserving_mergeSymm (m d m' n k : ℕ) (hkn : k ≤ n) (hmd : m + d = m') :
    MeasurePreserving (mergeMeasurableEquiv m d m' n k hmd).symm
      ((kLeftRegularMeasure m n k hkn).prod (kLeftRegularMeasure d n k hkn))
      (kLeftRegularMeasure m' n k hkn) :=
  let e : Fin m ⊕ Fin d ≃ Fin m' := finSumFinEquiv.trans (finCongr hmd)
  let μ₀ : Measure (KSubset n k) := (kSubsetUniformPMF n k hkn).toMeasure
  ((measurePreserving_sumPiEquivProdPi (fun _ : Fin m ⊕ Fin d ↦ μ₀)).comp
    (measurePreserving_piCongrLeft (fun _ : Fin m' ↦ μ₀) e).symm).symm

private lemma mergeSymm_apply_inl {m d m' n k : ℕ} (hmd : m + d = m')
    (ω : KLeftRegularConfig m n k) (ω_ex : KLeftRegularConfig d n k) (u : Fin m) :
    (mergeMeasurableEquiv m d m' n k hmd).symm (ω, ω_ex)
      ((finSumFinEquiv.trans (finCongr hmd)) (.inl u)) = ω u :=
  congrArg (fun p ↦ p.1 u) ((mergeMeasurableEquiv m d m' n k hmd).apply_symm_apply (ω, ω_ex))

private lemma mergeSymm_apply_inr {m d m' n k : ℕ} (hmd : m + d = m')
    (ω : KLeftRegularConfig m n k) (ω_ex : KLeftRegularConfig d n k) (i : Fin d) :
    (mergeMeasurableEquiv m d m' n k hmd).symm (ω, ω_ex)
      ((finSumFinEquiv.trans (finCongr hmd)) (.inr i)) = ω_ex i :=
  congrArg (fun p ↦ p.2 i) ((mergeMeasurableEquiv m d m' n k hmd).apply_symm_apply (ω, ω_ex))

private lemma noLPM_prob_le_sprinkled {m d m' n k : ℕ} (hkn : k ≤ n) (hmd : m + d = m') :
    (kLeftRegularMeasure m n k hkn).real
        {ω : KLeftRegularConfig m n k | ¬ ω.toGraph.HasLeftPerfectMatching} ≤
      (kLeftRegularMeasure m' n k hkn).real
        {ω' : KLeftRegularConfig m' n k | ¬ ω'.toGraph.HasLeftPerfectMatching} := by
  classical
  let μ_m := kLeftRegularMeasure m n k hkn
  let μ_d := kLeftRegularMeasure d n k hkn
  let μ_m' := kLeftRegularMeasure m' n k hkn
  let e : Fin m ⊕ Fin d ≃ Fin m' := finSumFinEquiv.trans (finCongr hmd)
  let merge := (mergeMeasurableEquiv m d m' n k hmd).symm
  let noLPM : Set (KLeftRegularConfig m n k) := {ω | ¬ ω.toGraph.HasLeftPerfectMatching}
  let noLPM' : Set (KLeftRegularConfig m' n k) := {ω' | ¬ ω'.toGraph.HasLeftPerfectMatching}
  have hsub : noLPM ×ˢ (Set.univ : Set (KLeftRegularConfig d n k)) ⊆ merge ⁻¹' noLPM' := by
    rintro ⟨ω, ω_ex⟩ ⟨hω, -⟩
    change ¬ ω.toGraph.HasLeftPerfectMatching at hω
    change ¬ (merge (ω, ω_ex)).toGraph.HasLeftPerfectMatching
    rw [KLeftRegularConfig.toGraph_hasLeftPerfectMatching_iff_hall] at hω ⊢
    push Not at hω ⊢
    obtain ⟨S, hS⟩ := hω
    let emb : Fin m ↪ Fin m' := ⟨fun u ↦ e (.inl u), e.injective.comp Sum.inl_injective⟩
    refine ⟨S.map emb, ?_⟩
    have hbi : ((S.map emb).biUnion fun u' ↦ (merge (ω, ω_ex) u').val) =
        S.biUnion fun u ↦ (ω u).val := by
      ext v
      simp only [Finset.mem_biUnion, Finset.mem_map, exists_exists_and_eq_and]
      refine exists_congr fun u ↦ and_congr_right fun _ ↦ ?_
      change v ∈ (merge (ω, ω_ex) (e (.inl u))).val ↔ v ∈ (ω u).val
      rw [mergeSymm_apply_inl hmd ω ω_ex u]
    rw [hbi, Finset.card_map]; exact hS
  have mp := measurePreserving_mergeSymm m d m' n k hkn hmd
  have h1 : μ_m noLPM = (μ_m.prod μ_d) (noLPM ×ˢ Set.univ) := by
    rw [Measure.prod_prod, measure_univ, mul_one]
  have h3 : (μ_m.prod μ_d) (merge ⁻¹' noLPM') = μ_m' noLPM' :=
    mp.measure_preimage (Set.toFinite noLPM').measurableSet.nullMeasurableSet
  rw [measureReal_def, measureReal_def]
  exact ENNReal.toReal_mono (measure_ne_top μ_m' noLPM')
    (h1.trans_le ((measure_mono hsub).trans_eq h3))

/-- Monotonicity of the non-matching probability in the number of left vertices: for `m ≤ m'`,
a random $k$-left-regular configuration on `m` left vertices is no more likely to lack a
left-perfect matching than one on `m'` left vertices. -/
theorem KLeftRegularConfig.noLPM_prob_le_of_le
    {m m' n k : ℕ} (hkn : k ≤ n) (hmm' : m ≤ m') :
    (ProbabilityTheory.kLeftRegularMeasure m n k hkn).real
      {ω : KLeftRegularConfig m n k | ¬ ω.toGraph.HasLeftPerfectMatching} ≤
    (ProbabilityTheory.kLeftRegularMeasure m' n k hkn).real
      {ω' : KLeftRegularConfig m' n k | ¬ ω'.toGraph.HasLeftPerfectMatching} :=
  noLPM_prob_le_sprinkled (d := m' - m) hkn (Nat.add_sub_of_le hmm')

private lemma caseB_prob_le_two_mul_sprinkled {m d m' n k : ℕ} (hkn : k ≤ n)
    (h16k : 16000 * k ≤ n) (hmn : m ≤ n) (hmd : m + d = m')
    {η : ℝ} (hη_nonneg : 0 ≤ η)
    (hd : 8 ≤ (d : ℝ) * ((1 : ℝ) / 16000) ^ k)
    (hη_bound : η * (n : ℝ) < (d : ℝ) * ((1 : ℝ) / 16000) ^ k / 2) :
    (kLeftRegularMeasure m n k hkn).real
        {ω : KLeftRegularConfig m n k |
          ω.toGraph.HasLeftPerfectMatching ∧
          ∃ S : Finset (Fin m), (1 / 8000 : ℝ) * (n : ℝ) < (S.card : ℝ) ∧
            ((S.biUnion fun u ↦ (ω u).val).card : ℝ) < (1 + η) * (S.card : ℝ)} ≤
      2 * (kLeftRegularMeasure m' n k hkn).real
        {ω' : KLeftRegularConfig m' n k | ¬ ω'.toGraph.HasLeftPerfectMatching} := by
  classical
  let μ_m := kLeftRegularMeasure m n k hkn
  let μ_d := kLeftRegularMeasure d n k hkn
  let μ_m' := kLeftRegularMeasure m' n k hkn
  let e : Fin m ⊕ Fin d ≃ Fin m' := finSumFinEquiv.trans (finCongr hmd)
  let merge := (mergeMeasurableEquiv m d m' n k hmd).symm
  let caseB : Set (KLeftRegularConfig m n k) :=
    {ω | ω.toGraph.HasLeftPerfectMatching ∧
      ∃ S : Finset (Fin m), (1 / 8000 : ℝ) * (n : ℝ) < (S.card : ℝ) ∧
        ((S.biUnion fun u ↦ (ω u).val).card : ℝ) < (1 + η) * (S.card : ℝ)}
  let noLPM' : Set (KLeftRegularConfig m' n k) := {ω' | ¬ ω'.toGraph.HasLeftPerfectMatching}
  let witnessS : KLeftRegularConfig m n k → Finset (Fin m) := fun ω ↦
    if h : ∃ S : Finset (Fin m), (1 / 8000 : ℝ) * (n : ℝ) < (S.card : ℝ) ∧
        ((S.biUnion fun u ↦ (ω u).val).card : ℝ) < (1 + η) * (S.card : ℝ) then
      h.choose
    else ∅
  let witnessT : KLeftRegularConfig m n k → Finset (Fin n) := fun ω ↦
    (witnessS ω).biUnion fun u ↦ (ω u).val
  have h_witness : ∀ ω ∈ caseB,
      (1 / 8000 : ℝ) * (n : ℝ) < ((witnessS ω).card : ℝ) ∧
      ((witnessS ω).card : ℝ) ≤ ((witnessT ω).card : ℝ) ∧
      ((witnessT ω).card : ℝ) - ((witnessS ω).card : ℝ) < η * ((witnessS ω).card : ℝ) := by
    intro ω ⟨hlpm, hex⟩
    have hSdef : witnessS ω = hex.choose := by dsimp only [witnessS]; split_ifs; rfl
    have hspec := hex.choose_spec; rw [← hSdef] at hspec
    rw [KLeftRegularConfig.toGraph_hasLeftPerfectMatching_iff_hall] at hlpm
    have hhall_real : ((witnessS ω).card : ℝ) ≤ ((witnessT ω).card : ℝ) := by
      exact_mod_cast hlpm (witnessS ω)
    exact ⟨hspec.1, hhall_real, by linarith [hspec.2]⟩
  let goodPair : Set (KLeftRegularConfig m n k × KLeftRegularConfig d n k) :=
    {p | p.1 ∈ caseB ∧
      ((witnessT p.1).card : ℝ) - ((witnessS p.1).card : ℝ) <
        ((Finset.univ.filter fun i : Fin d ↦ (p.2 i).val ⊆ witnessT p.1).card : ℝ)}
  have hsub : goodPair ⊆ merge ⁻¹' noLPM' := by
    rintro ⟨ω, ω_ex⟩ ⟨hω, hX⟩
    change ¬ (merge (ω, ω_ex)).toGraph.HasLeftPerfectMatching
    rw [KLeftRegularConfig.toGraph_hasLeftPerfectMatching_iff_hall]; push Not
    let I_ex : Finset (Fin d) := Finset.univ.filter fun i ↦ (ω_ex i).val ⊆ witnessT ω
    let embL : Fin m ↪ Fin m' := ⟨fun u ↦ e (.inl u), e.injective.comp Sum.inl_injective⟩
    let embR : Fin d ↪ Fin m' := ⟨fun i ↦ e (.inr i), e.injective.comp Sum.inr_injective⟩
    let S' : Finset (Fin m') := (witnessS ω).map embL ∪ I_ex.map embR
    have hdisj : Disjoint ((witnessS ω).map embL) (I_ex.map embR) := by
      rw [Finset.disjoint_left]; intro _ huL huR
      rcases Finset.mem_map.mp huL with ⟨_, -, rfl⟩
      rcases Finset.mem_map.mp huR with ⟨_, -, heq⟩; cases e.injective heq
    have hbi_sub : (S'.biUnion fun u' ↦ (merge (ω, ω_ex) u').val) ⊆ witnessT ω := by
      intro v hv
      rcases Finset.mem_biUnion.mp hv with ⟨u', hu', hvu'⟩
      rcases Finset.mem_union.mp hu' with huL | huR
      · rcases Finset.mem_map.mp huL with ⟨u, hu, rfl⟩
        change v ∈ (merge (ω, ω_ex) (e (.inl u))).val at hvu'
        rw [mergeSymm_apply_inl hmd ω ω_ex u] at hvu'
        exact Finset.mem_biUnion.mpr ⟨u, hu, hvu'⟩
      · rcases Finset.mem_map.mp huR with ⟨i, hi, rfl⟩
        change v ∈ (merge (ω, ω_ex) (e (.inr i))).val at hvu'
        rw [mergeSymm_apply_inr hmd ω ω_ex i] at hvu'
        exact (Finset.mem_filter.mp hi).2 hvu'
    refine ⟨S', (Finset.card_le_card hbi_sub).trans_lt ?_⟩
    rw [Finset.card_union_of_disjoint hdisj, Finset.card_map, Finset.card_map]
    exact_mod_cast (by linarith :
      ((witnessT ω).card : ℝ) < ((witnessS ω).card : ℝ) + (I_ex.card : ℝ))
  have hslice : ∀ ω ∈ caseB, (1 / 2 : ℝ≥0∞) ≤ μ_d (Prod.mk ω ⁻¹' goodPair) := by
    intro ω hω
    obtain ⟨hS_gt, hS_le_T, hT_sub_S⟩ := h_witness ω hω
    have hS_le_n : ((witnessS ω).card : ℝ) ≤ (n : ℝ) := by
      exact_mod_cast (by simpa using Finset.card_le_univ (witnessS ω) : (witnessS ω).card ≤ m).trans
        hmn
    have hreal := sprinkling_chebyshev_lower_bound hkn h16k (witnessT ω) (by linarith)
      (((witnessT ω).card : ℝ) - ((witnessS ω).card : ℝ))
      (by have := mul_le_mul_of_nonneg_left hS_le_n hη_nonneg; linarith) hd
    rw [show Prod.mk ω ⁻¹' goodPair = {ω_ex : KLeftRegularConfig d n k |
        ((witnessT ω).card : ℝ) - ((witnessS ω).card : ℝ) <
          ((Finset.univ.filter fun i : Fin d ↦ (ω_ex i).val ⊆ witnessT ω).card : ℝ)} by
      ext ω_ex; simp [goodPair, hω],
      show (1 / 2 : ℝ≥0∞) = ENNReal.ofReal (1 / 2 : ℝ) by
        rw [ENNReal.ofReal_div_of_pos (by norm_num)]; norm_num]
    rw [measureReal_def] at hreal; exact ENNReal.ofReal_le_of_le_toReal hreal
  have h_lower_prod : (1 / 2 : ℝ≥0∞) * μ_m caseB ≤ (μ_m.prod μ_d) goodPair := by
    rw [Measure.prod_apply (Set.toFinite goodPair).measurableSet,
      show (1 / 2 : ℝ≥0∞) * μ_m caseB =
        ∫⁻ ω, Set.indicator caseB (fun _ ↦ (1 / 2 : ℝ≥0∞)) ω ∂μ_m by
        rw [lintegral_indicator (Set.toFinite caseB).measurableSet, setLIntegral_const]]
    refine lintegral_mono fun ω ↦ ?_
    by_cases hω : ω ∈ caseB
    · rw [Set.indicator_of_mem hω]; exact hslice ω hω
    · rw [Set.indicator_of_notMem hω]; exact bot_le
  have h_upper_prod : (μ_m.prod μ_d) goodPair ≤ μ_m' noLPM' :=
    (measure_mono hsub).trans_eq ((measurePreserving_mergeSymm m d m' n k hkn hmd).measure_preimage
      (Set.toFinite noLPM').measurableSet.nullMeasurableSet)
  have h_real := ENNReal.toReal_mono (measure_ne_top μ_m' noLPM') (h_lower_prod.trans h_upper_prod)
  rw [ENNReal.toReal_mul, show (1 / 2 : ℝ≥0∞).toReal = (1 / 2 : ℝ) by norm_num,
    ← measureReal_def, ← measureReal_def] at h_real
  dsimp only [μ_m, μ_m', caseB, noLPM'] at h_real
  linarith

/-- Conditional sprinkling expansion bound under standard Lean axioms: for `k ≥ 3`, `16000 * k ≤ n`,
`m ≤ n`, `m + d = m'`, and `0 ≤ η ≤ 1 / 4` satisfying `8 ≤ d * (1 / 16000) ^ k` and
`η * n < d * (1 / 16000) ^ k / 2`, the failure probability of `(1 + η)`-expansion at `m` left
vertices is at most `5 / n` plus three times the probability of having no left-perfect matching at
`m'` left vertices. -/
theorem KLeftRegularConfig.sprinkling_expansion_fail_prob_le
    {m d m' n k : ℕ} (hk : 3 ≤ k) (hkn : k ≤ n) (h16k : 16000 * k ≤ n)
    (hmn : m ≤ n) (hmd : m + d = m') {η : ℝ} (hη_nonneg : 0 ≤ η) (hη_le : η ≤ 1 / 4)
    (hd : 8 ≤ (d : ℝ) * ((1 : ℝ) / 16000) ^ k)
    (hη_bound : η * (n : ℝ) < (d : ℝ) * ((1 : ℝ) / 16000) ^ k / 2) :
    (ProbabilityTheory.kLeftRegularMeasure m n k hkn).real
      {ω : KLeftRegularConfig m n k | ∃ S : Finset (Fin m),
        ((S.biUnion fun u ↦ (ω u).val).card : ℝ) < (1 + η) * (S.card : ℝ)} ≤
      5 / (n : ℝ) +
        3 * (ProbabilityTheory.kLeftRegularMeasure m' n k hkn).real
          {ω' : KLeftRegularConfig m' n k | ¬ ω'.toGraph.HasLeftPerfectMatching} := by
  classical
  let failSet : Set (KLeftRegularConfig m n k) :=
    {ω | ∃ S : Finset (Fin m), ((S.biUnion fun u ↦ (ω u).val).card : ℝ) < (1 + η) * (S.card : ℝ)}
  let smallFail : Set (KLeftRegularConfig m n k) :=
    {ω | ∃ S : Finset (Fin m), (S.card : ℝ) ≤ (1 / 8000 : ℝ) * (n : ℝ) ∧
      ((S.biUnion fun u ↦ (ω u).val).card : ℝ) < (5 / 4 : ℝ) * (S.card : ℝ)}
  let noLPM : Set (KLeftRegularConfig m n k) := {ω | ¬ ω.toGraph.HasLeftPerfectMatching}
  let caseB : Set (KLeftRegularConfig m n k) :=
    {ω | ω.toGraph.HasLeftPerfectMatching ∧
      ∃ S : Finset (Fin m), (1 / 8000 : ℝ) * (n : ℝ) < (S.card : ℝ) ∧
        ((S.biUnion fun u ↦ (ω u).val).card : ℝ) < (1 + η) * (S.card : ℝ)}
  have hcov : failSet ⊆ smallFail ∪ (noLPM ∪ caseB) := by
    rintro ω ⟨S, hS⟩
    by_cases hS_small : (S.card : ℝ) ≤ (1 / 8000 : ℝ) * (n : ℝ)
    · exact Or.inl ⟨S, hS_small,
        hS.trans_le (mul_le_mul_of_nonneg_right (by linarith) (Nat.cast_nonneg _))⟩
    · push Not at hS_small
      by_cases hlpm : ω.toGraph.HasLeftPerfectMatching
      · exact Or.inr (Or.inr ⟨hlpm, S, hS_small, hS⟩)
      · exact Or.inr (Or.inl hlpm)
  have h1 := measureReal_mono (μ := kLeftRegularMeasure m n k hkn) hcov (measure_ne_top _ _)
  have h2 := measureReal_union_le (μ := kLeftRegularMeasure m n k hkn) smallFail (noLPM ∪ caseB)
  have h3 := measureReal_union_le (μ := kLeftRegularMeasure m n k hkn) noLPM caseB
  have h_small := KLeftRegularConfig.small_set_expansion_fail_prob_le hk hkn hmn
  have h_noLPM := noLPM_prob_le_sprinkled hkn hmd
  have h_caseB := caseB_prob_le_two_mul_sprinkled hkn h16k hmn hmd hη_nonneg hd hη_bound
  dsimp only [failSet, smallFail, noLPM, caseB] at h1 h2 h3
  linarith

/-- Asymptotic sprinkling upgrade under standard Lean axioms: if `k ≥ 3`, `α < α' < 1`,
`m(n) ≤ α n` eventually, and the probability of having no left-perfect matching at
`⌊α' n⌋` left vertices is eventually at most `A / n`, then there exist `η > 0` and `A' > 0`
such that the failure probability of `(1 + η)`-expansion at `m(n)` left vertices is eventually
at most `A' / n`. -/
theorem KLeftRegularConfig.exists_expansion_fail_prob_le_of_lpm_bound
    {k : ℕ} (hk : 3 ≤ k) {α α' : ℝ} (hα_lt_α' : α < α')
    (hα'_lt_one : α' < 1)
    {m : ℕ → ℕ} (hm : ∀ᶠ n in Filter.atTop, (m n : ℝ) ≤ α * (n : ℝ))
    {A : ℝ} (hA : 0 ≤ A)
    (hlpm : ∀ᶠ n in Filter.atTop, ∀ (hkn : k ≤ n),
      (ProbabilityTheory.kLeftRegularMeasure (Nat.floor (α' * (n : ℝ))) n k hkn).real
        {ω' | ¬ ω'.toGraph.HasLeftPerfectMatching} ≤ A / (n : ℝ)) :
    ∃ η : ℝ, 0 < η ∧ ∃ A' : ℝ, 0 < A' ∧
      ∀ᶠ n in Filter.atTop, ∀ (hkn : k ≤ n),
        (ProbabilityTheory.kLeftRegularMeasure (m n) n k hkn).real
          {ω | ∃ S : Finset (Fin (m n)),
            ((S.biUnion fun u ↦ (ω u).val).card : ℝ) < (1 + η) * (S.card : ℝ)} ≤
          A' / (n : ℝ) := by
  have hα_lt_one : α < 1 := hα_lt_α'.trans hα'_lt_one
  set γ : ℝ := (α' - α) / 2
  have hγ_pos : 0 < γ := by dsimp only [γ]; linarith
  set p₀ : ℝ := ((1 : ℝ) / 16000) ^ k
  have hp₀_pos : 0 < p₀ := by positivity
  set η : ℝ := min (1 / 4 : ℝ) (γ * p₀ / 2)
  have hη_pos : 0 < η := lt_min (by norm_num) (by positivity)
  let m' : ℕ → ℕ := fun n ↦ Nat.floor (α' * (n : ℝ))
  let d : ℕ → ℕ := fun n ↦ m' n - m n
  obtain ⟨N₀, hN₀⟩ := exists_nat_one_div_lt hγ_pos
  obtain ⟨N₁, hN₁⟩ := exists_nat_one_div_lt (show 0 < γ * p₀ / 8 by positivity)
  refine ⟨η, hη_pos, 5 + 3 * A, by linarith, ?_⟩
  filter_upwards [Filter.eventually_ge_atTop (max (16000 * k) (max (N₀ + 1) (N₁ + 1))), hm, hlpm]
    with n hn hm_n hlpm_n hkn
  have h16k : 16000 * k ≤ n := le_trans (le_max_left _ _) hn
  have hmn : m n ≤ n := by
    exact_mod_cast hm_n.trans (mul_le_of_le_one_left (Nat.cast_nonneg n) hα_lt_one.le)
  have h1_le_γn : 1 ≤ γ * (n : ℝ) := by
    have hdiv : 1 ≤ γ * ((N₀ : ℝ) + 1) := by
      rw [← div_le_iff₀ (show (0 : ℝ) < (N₀ : ℝ) + 1 by positivity)]; exact hN₀.le
    have hn0 : (N₀ : ℝ) + 1 ≤ (n : ℝ) := by
      exact_mod_cast le_trans (le_trans (le_max_left _ _) (le_max_right _ _)) hn
    exact hdiv.trans (mul_le_mul_of_nonneg_left hn0 hγ_pos.le)
  have hdiff : (m n : ℝ) + γ * (n : ℝ) < (m' n : ℝ) := by
    have := Nat.lt_floor_add_one (α' * (n : ℝ))
    have : α' - γ = α + γ := by dsimp only [γ]; ring
    dsimp only [m']; nlinarith
  have hmn_le : m n ≤ m' n := by
    exact_mod_cast (by linarith [mul_nonneg hγ_pos.le (Nat.cast_nonneg n)] :
      (m n : ℝ) ≤ (m' n : ℝ))
  have hdn : γ * (n : ℝ) < (d n : ℝ) := by
    have : (d n : ℝ) = (m' n : ℝ) - (m n : ℝ) := by dsimp only [d]; rw [Nat.cast_sub hmn_le]
    linarith
  have h8_le : 8 ≤ (d n : ℝ) * p₀ := by
    have hn1 : (N₁ : ℝ) + 1 ≤ (n : ℝ) := by
      exact_mod_cast le_trans (le_trans (le_max_right _ _) (le_max_right _ _)) hn
    have h1 : 1 / (γ * p₀ / 8) < (N₁ : ℝ) + 1 :=
      (one_div_lt (by positivity) (by positivity)).mp hN₁
    have h2 : 8 ≤ γ * p₀ * (n : ℝ) := by
      have := mul_lt_mul_of_pos_left (h1.trans_le hn1) (show 0 < γ * p₀ / 8 by positivity)
      rw [mul_one_div_cancel (by positivity)] at this; linarith
    exact h2.trans ((by ring : γ * p₀ * (n : ℝ) = (γ * (n : ℝ)) * p₀).trans_le
      (mul_le_mul_of_nonneg_right hdn.le hp₀_pos.le))
  have hη_bound : η * (n : ℝ) < (d n : ℝ) * p₀ / 2 := by
    have := mul_le_mul_of_nonneg_right (min_le_right (1 / 4 : ℝ) (γ * p₀ / 2)) (Nat.cast_nonneg n)
    have := mul_lt_mul_of_pos_right hdn hp₀_pos
    linarith
  have hspr := KLeftRegularConfig.sprinkling_expansion_fail_prob_le hk hkn h16k hmn
    (Nat.add_sub_of_le hmn_le) hη_pos.le (min_le_left _ _) h8_le hη_bound
  have hlpm_bound := hlpm_n hkn
  have hcomb : 5 / (n : ℝ) + 3 * (A / (n : ℝ)) = (5 + 3 * A) / (n : ℝ) := by ring
  linarith

end ConditionalSprinkling

end SimpleGraph
