module

public import Mathlib.Basic.Real.Basic
public import Mathlib.Data.ZMod.Basic
public import Mathlib.InformationTheory.Hamming

import PaperLib.Combinatorics.SetFamily.FranklRodl
import Mathlib.Analysis.SpecialFunctions.Log.Basic
import Mathlib.Data.Nat.Choose.Sum

/-!
# General Binary Forbidden-Distance Frankl–Rödl Bounds

This module proves general exponential upper bounds for binary subsets and pairs of binary subsets
in `Fin m → ZMod 2` avoiding a linear-regime Hamming distance `d ∈ [δ m, (1 - δ) m]`
(`0 < δ < 1 / 2`), derived from the elementary Frankl–Rödl forbidden-intersection theorem in
`PaperLib.Combinatorics.SetFamily.FranklRodl` under standard Lean axioms.

All public declarations live in `namespace PaperLib.Finset`.

## Main results

* `PaperLib.Finset.sum_choose_upper_tail_exp_le`, `PaperLib.Finset.sum_choose_lower_tail_exp_le`:
  general Chernoff-type exponential upper and lower binomial tail bounds outside
  `[(1 / 2 - η) n, (1 / 2 + η) n]` for any `0 < η < 1 / 2`.
* `PaperLib.Finset.sq_card_mul_card_div_four_pow_le_of_card_inter_ne_band`: Frankl–Rödl exponential
  decay bound for pairs of set families avoiding any single intersection size `ℓ` in a closed
  linear band `[c₁ n, c₂ n]` with `1 / 5 < c₁ ≤ c₂ < 1 / 2`.
* `PaperLib.Finset.exists_exp_bound_binary_pair_same_parity`: exponential product bound
  `#𝒜 * #ℬ ≤ (2 - ε) ^ (2 * m)` for pairs of constant-weight-parity binary families avoiding a
  distance `d ∈ [δ m, (1 - δ) m]` with `p + q = d (mod 2)`.
* `PaperLib.Finset.exists_exp_bound_binary_even`: exponential bound `#S ≤ (2 - ε) ^ m` for every
  binary family on `Fin m → ZMod 2` (`1 ≤ m`) avoiding an even distance `d ∈ [δ m, (1 - δ) m]`.
* `PaperLib.Finset.exists_exp_bound_binary_odd_parity`: for sufficiently large `m` and any odd
  distance `d ∈ [δ m, (1 - δ) m]`, any binary family avoiding `d` has at least one Hamming-weight
  parity slice of size at most `(2 - ε) ^ m`.

## References

* [F. J. MacWilliams and N. J. A. Sloane, *The Theory of Error-Correcting Codes*, North-Holland,
  1977](https://doi.org/10.1016/s0924-6509(08)x7030-8)
* [P. Frankl and V. Rödl, *Forbidden Intersections*, Transactions of the American Mathematical
  Society, 1987](https://doi.org/10.1090/s0002-9947-1987-0871675-6)
* [N. Alon and J. H. Spencer, *The Probabilistic Method*, John Wiley & Sons,
  2000](https://doi.org/10.1002/0471722154)
* [P. Keevash, N. Lifshitz, E. Long, and D. Minzer, *Forbidden intersections for codes*,
  Journal of the London Mathematical Society, 2023](https://doi.org/10.1112/jlms.12801)
* Nataly Brukhim, Ariel Bruner, Orit E. Raz, *A note on the distinct distances problem over
  finite fields*, arXiv:2510.10869 (2025) (source licensed under CC BY 4.0).

## Tags

combinatorics, set family, Hamming distance, Frankl–Rödl theorem, forbidden distance, binomial tail
-/

public section

open _root_.Finset
open scoped symmDiff

namespace PaperLib.Finset

/-! ### Part 1: Entropy-Tilt Inequalities and General Binomial Tail Bounds -/

private lemma binary_kl_neg {p q : ℝ} (hp0 : 0 < p) (hp1 : p < 1)
    (hq0 : 0 < q) (hq1 : q < 1) (hne : p ≠ q) :
    p * Real.log (q / p) + (1 - p) * Real.log ((1 - q) / (1 - p)) < 0 := by
  have h1 : Real.log (q / p) < q / p - 1 :=
    Real.log_lt_sub_one_of_pos (div_pos hq0 hp0)
      (by rw [ne_eq, div_eq_one_iff_eq hp0.ne']; exact hne.symm)
  have h2 : Real.log ((1 - q) / (1 - p)) < (1 - q) / (1 - p) - 1 :=
    Real.log_lt_sub_one_of_pos (div_pos (by linarith) (by linarith))
      (by rw [ne_eq, div_eq_one_iff_eq (by linarith)]; intro h; exact hne (by linarith))
  have hm1 : p * Real.log (q / p) < q - p := by
    have := mul_lt_mul_of_pos_left h1 hp0
    have : p * (q / p - 1) = q - p := by field_simp
    linarith
  have hm2 : (1 - p) * Real.log ((1 - q) / (1 - p)) < p - q := by
    have := mul_lt_mul_of_pos_left h2 (by linarith : 0 < 1 - p)
    have : (1 - p) * ((1 - q) / (1 - p) - 1) = p - q := by field_simp; ring
    linarith
  linarith

private lemma weighted_tilt_lt_one {p q : ℝ} (hp0 : 0 < p) (hp1 : p < 1)
    (hq0 : 0 < q) (hq1 : q < 1) (hne : p ≠ q) :
    ((1 - q) + q * (((1 - q) / q) * (p / (1 - p)))) *
      (((1 - q) / q) * (p / (1 - p))) ^ (-p) < 1 := by
  let a : ℝ := ((1 - q) / q) * (p / (1 - p))
  have ha0 : 0 < a := by positivity
  have hlin : (1 - q) + q * a = (1 - q) / (1 - p) := by simp only [a]; field_simp; ring
  have hpos : 0 < ((1 - q) + q * a) * a ^ (-p) := by rw [hlin]; positivity
  have hlog_a : Real.log a = Real.log ((1 - q) / (1 - p)) - Real.log (q / p) := by
    have haeq : a = ((1 - q) / (1 - p)) / (q / p) := by simp only [a]; field_simp
    rw [haeq, Real.log_div (by positivity) (by positivity)]
  have hlog_lt : Real.log (((1 - q) + q * a) * a ^ (-p)) < 0 := by
    rw [Real.log_mul (by rw [hlin]; positivity) (Real.rpow_pos_of_pos ha0 _).ne',
      Real.log_rpow ha0, hlin, hlog_a]
    linarith [binary_kl_neg hp0 hp1 hq0 hq1 hne]
  have hexp := Real.exp_lt_exp.mpr hlog_lt
  rwa [Real.exp_log hpos, Real.exp_zero] at hexp

/-- General Chernoff-type exponential upper binomial tail bound: for any `0 < η < 1 / 2`,
there exists `0 < ρ < 1` such that for every `n : ℕ`, the sum of `n.choose j` over
`(1 / 2 + η) * n < j` is at most `(2 * ρ) ^ n`. -/
theorem sum_choose_upper_tail_exp_le {η : ℝ} (hη0 : 0 < η) (hη : η < 1 / 2) :
    ∃ ρ : ℝ, 0 < ρ ∧ ρ < 1 ∧ ∀ n : ℕ,
      (∑ j ∈ (range (n + 1)).filter (fun j : ℕ ↦ (1 / 2 + η) * (n : ℝ) < (j : ℝ)),
        (n.choose j : ℝ)) ≤ (2 * ρ) ^ n := by
  let p : ℝ := 1 / 2 + η
  have hp0 : 0 < p := by dsimp only [p]; linarith
  have hp1 : p < 1 := by dsimp only [p]; linarith
  have h1p : 0 < 1 - p := by linarith
  let r : ℝ := p / (1 - p)
  have hr0 : 0 < r := div_pos hp0 h1p
  have hr1 : 1 ≤ r := (one_le_div h1p).mpr (by dsimp only [p]; linarith)
  let ρ : ℝ := (1 / 2 + (1 / 2) * r) * r ^ (-p)
  have hρ0 : 0 < ρ := by dsimp only [ρ]; positivity
  have hρ1 : ρ < 1 := by
    have h := weighted_tilt_lt_one hp0 hp1 (by norm_num : (0 : ℝ) < 1 / 2)
      (by norm_num : (1 / 2 : ℝ) < 1) (by dsimp only [p]; linarith)
    have hr_eq : ((1 - (1 / 2 : ℝ)) / (1 / 2 : ℝ)) * (p / (1 - p)) = r := by
      simp only [r]; ring
    rw [hr_eq] at h
    exact (by dsimp only [ρ]; ring_nf : ρ = (1 - 1 / 2 + 1 / 2 * r) * r ^ (-p)) ▸ h
  have h2ρ : 2 * ρ * r ^ p = 1 + r := by
    have hpow : r ^ (-p) * r ^ p = 1 := by
      rw [← Real.rpow_add hr0, neg_add_cancel, Real.rpow_zero]
    dsimp only [ρ]
    calc 2 * ((1 / 2 + 1 / 2 * r) * r ^ (-p)) * r ^ p
        = (1 + r) * (r ^ (-p) * r ^ p) := by ring
      _ = 1 + r := by rw [hpow, mul_one]
  refine ⟨ρ, hρ0, hρ1, fun n ↦ ?_⟩
  let F := (range (n + 1)).filter fun j : ℕ ↦ (1 / 2 + η) * (n : ℝ) < (j : ℝ)
  have hmul : (∑ j ∈ F, (n.choose j : ℝ)) * r ^ (p * (n : ℝ)) ≤
      (2 * ρ) ^ n * r ^ (p * (n : ℝ)) := by
    calc (∑ j ∈ F, (n.choose j : ℝ)) * r ^ (p * (n : ℝ))
        = ∑ j ∈ F, (n.choose j : ℝ) * r ^ (p * (n : ℝ)) := Finset.sum_mul ..
      _ ≤ ∑ j ∈ F, (n.choose j : ℝ) * r ^ j := by
          refine Finset.sum_le_sum fun j hj ↦ ?_
          have hlt : p * (n : ℝ) ≤ (j : ℝ) := (Finset.mem_filter.mp hj).2.le
          rw [← Real.rpow_natCast r j]
          exact mul_le_mul_of_nonneg_left
            (Real.rpow_le_rpow_of_exponent_le hr1 hlt) (Nat.cast_nonneg _)
      _ ≤ ∑ j ∈ range (n + 1), (n.choose j : ℝ) * r ^ j :=
          Finset.sum_le_sum_of_subset_of_nonneg (Finset.filter_subset _ _)
            fun _ _ _ ↦ by positivity
      _ = (1 + r) ^ n := by
          rw [add_comm 1 r, add_pow]; exact Finset.sum_congr rfl fun _ _ ↦ by ring
      _ = (2 * ρ * r ^ p) ^ n := by rw [h2ρ]
      _ = (2 * ρ) ^ n * r ^ (p * (n : ℝ)) := by
          rw [mul_pow, ← Real.rpow_natCast (r ^ p) n, ← Real.rpow_mul hr0.le]
  exact le_of_mul_le_mul_right hmul (Real.rpow_pos_of_pos hr0 _)

/-- General exponential lower binomial tail bound: for any `0 < η < 1 / 2`, there exists
`0 < ρ < 1` such that for every `n : ℕ`, the sum of `n.choose j` over `j < (1 / 2 - η) * n`
is at most `(2 * ρ) ^ n`. -/
theorem sum_choose_lower_tail_exp_le {η : ℝ} (hη0 : 0 < η) (hη : η < 1 / 2) :
    ∃ ρ : ℝ, 0 < ρ ∧ ρ < 1 ∧ ∀ n : ℕ,
      (∑ j ∈ (range (n + 1)).filter (fun j : ℕ ↦ (j : ℝ) < (1 / 2 - η) * (n : ℝ)),
        (n.choose j : ℝ)) ≤ (2 * ρ) ^ n := by
  obtain ⟨ρ, hρ0, hρ1, hupper⟩ := sum_choose_upper_tail_exp_le hη0 hη
  refine ⟨ρ, hρ0, hρ1, fun n ↦ ?_⟩
  have heq :
      (∑ j ∈ (range (n + 1)).filter (fun j : ℕ ↦ (j : ℝ) < (1 / 2 - η) * (n : ℝ)),
        (n.choose j : ℝ)) =
      (∑ k ∈ (range (n + 1)).filter (fun k : ℕ ↦ (1 / 2 + η) * (n : ℝ) < (k : ℝ)),
        (n.choose k : ℝ)) := by
    refine Finset.sum_nbij (fun j ↦ n - j) ?_ ?_ ?_ ?_
    · intro j hj
      simp only [Finset.mem_filter, Finset.mem_range] at hj ⊢
      refine ⟨by omega, ?_⟩
      rw [Nat.cast_sub (by omega : j ≤ n)]; linarith
    · intro j₁ hj₁ j₂ hj₂ h
      simp only [Finset.mem_coe, Finset.mem_filter, Finset.mem_range] at hj₁ hj₂
      dsimp only at h; omega
    · intro k hk
      simp only [Finset.mem_coe, Finset.mem_filter, Finset.mem_range] at hk
      refine ⟨n - k, ?_, by dsimp only; omega⟩
      simp only [Finset.mem_coe, Finset.mem_filter, Finset.mem_range]
      refine ⟨by omega, ?_⟩
      rw [Nat.cast_sub (by omega : k ≤ n)]; linarith
    · intro j hj
      simp only [Finset.mem_filter, Finset.mem_range] at hj
      rw [Nat.choose_symm (by omega)]
  rw [heq]
  exact hupper n

/-! ### Part 2: Band-Uniform Frankl–Rödl Forbidden-Intersection Bound -/

/-- Band-uniform Frankl–Rödl forbidden-intersection theorem: for any closed band
`[c₁, c₂] ⊆ (1 / 5, 1 / 2)`, there exists `0 < ρ < 1` such that for all `n : ℕ`, all integers
`ℓ` with `c₁ * n ≤ ℓ ≤ c₂ * n`, and all set families `𝒜, ℬ` on `Fin n` with no pair
intersecting in size `ℓ`, one has `((#𝒜 * #ℬ) / 4 ^ n) ^ 2 ≤ 2 * ρ ^ n`. -/
theorem sq_card_mul_card_div_four_pow_le_of_card_inter_ne_band {c₁ c₂ : ℝ}
    (hc₁ : 1 / 5 < c₁) (hc₁₂ : c₁ ≤ c₂) (hc₂ : c₂ < 1 / 2) :
    ∃ ρ : ℝ, 0 < ρ ∧ ρ < 1 ∧
      ∀ (n : ℕ) (ℓ : ℤ), c₁ * (n : ℝ) ≤ (ℓ : ℝ) → (ℓ : ℝ) ≤ c₂ * (n : ℝ) →
        ∀ 𝒜 ℬ : Finset (Finset (Fin n)),
          (∀ A ∈ 𝒜, ∀ B ∈ ℬ, (#(A ∩ B) : ℤ) ≠ ℓ) →
            (((#𝒜 : ℝ) * (#ℬ : ℝ)) / (4 : ℝ) ^ n) ^ 2 ≤ 2 * ρ ^ n := by
  let a₁ : ℝ := 4 * c₁ / (1 - c₁)
  let b₂ : ℝ := c₂ / (1 - c₂)
  have ha₁_ge : 1 ≤ a₁ := (one_le_div (by linarith)).mpr (by linarith)
  have ha₁_pos : 0 < a₁ := lt_of_lt_of_le zero_lt_one ha₁_ge
  have hb₂_pos : 0 < b₂ := div_pos (by linarith) (by linarith)
  have hb₂_le : b₂ ≤ 1 := (div_le_one (by linarith)).mpr (by linarith)
  let ρ₁ : ℝ := (4 / 5 + (1 / 5) * a₁) * a₁ ^ (-c₁)
  let ρ₂ : ℝ := (1 / 2 + (1 / 2) * b₂) * b₂ ^ (-c₂)
  have hρ₁0 : 0 < ρ₁ := by dsimp only [ρ₁]; positivity
  have hρ₂0 : 0 < ρ₂ := by dsimp only [ρ₂]; positivity
  have hρ₁1 : ρ₁ < 1 := by
    have h := weighted_tilt_lt_one (by linarith : 0 < c₁) (by linarith : c₁ < 1)
      (by norm_num : (0 : ℝ) < 1 / 5) (by norm_num : (1 / 5 : ℝ) < 1) (by linarith)
    have ha_eq : ((1 - (1 / 5 : ℝ)) / (1 / 5 : ℝ)) * (c₁ / (1 - c₁)) = a₁ := by
      simp only [a₁]; ring
    rw [ha_eq] at h
    exact (by dsimp only [ρ₁]; ring_nf : ρ₁ = (1 - 1 / 5 + 1 / 5 * a₁) * a₁ ^ (-c₁)) ▸ h
  have hρ₂1 : ρ₂ < 1 := by
    have h := weighted_tilt_lt_one (by linarith : 0 < c₂) (by linarith : c₂ < 1)
      (by norm_num : (0 : ℝ) < 1 / 2) (by norm_num : (1 / 2 : ℝ) < 1) (by linarith)
    have hb_eq : ((1 - (1 / 2 : ℝ)) / (1 / 2 : ℝ)) * (c₂ / (1 - c₂)) = b₂ := by
      simp only [b₂]; ring
    rw [hb_eq] at h
    exact (by dsimp only [ρ₂]; ring_nf : ρ₂ = (1 - 1 / 2 + 1 / 2 * b₂) * b₂ ^ (-c₂)) ▸ h
  let ρ : ℝ := max ρ₁ ρ₂
  refine ⟨ρ, lt_of_lt_of_le hρ₁0 (le_max_left _ _), max_lt hρ₁1 hρ₂1,
    fun n ℓ hℓ_lo hℓ_hi 𝒜 ℬ hforb ↦ ?_⟩
  have hfr := sq_card_mul_card_div_four_pow_le_of_not_card_inter_mem_Ico (k := 1) (ℓ := ℓ)
    (a₁ := a₁) (b₂ := b₂) le_rfl ha₁_ge hb₂_pos hb₂_le
    (fun A hA B hB hmem ↦ hforb A hA B hB (by omega))
  have h1_le : (4 / 5 + (1 / 5) * a₁) ^ n * a₁ ^ (-(ℓ + ((1 : ℕ) : ℤ) - 1)) ≤ ρ ^ n := by
    have hexp : -(ℓ + ((1 : ℕ) : ℤ) - 1) = -ℓ := by push_cast; ring
    rw [hexp, ← Real.rpow_intCast, Int.cast_neg]
    have ha_pow : a₁ ^ (-(ℓ : ℝ)) ≤ (a₁ ^ (-c₁)) ^ n := by
      rw [← Real.rpow_natCast (a₁ ^ (-c₁)) n, ← Real.rpow_mul ha₁_pos.le]
      exact Real.rpow_le_rpow_of_exponent_le ha₁_ge (by linarith)
    calc (4 / 5 + (1 / 5) * a₁) ^ n * a₁ ^ (-(ℓ : ℝ))
        ≤ (4 / 5 + (1 / 5) * a₁) ^ n * (a₁ ^ (-c₁)) ^ n :=
          mul_le_mul_of_nonneg_left ha_pow (by positivity)
      _ = ρ₁ ^ n := by rw [← mul_pow]
      _ ≤ ρ ^ n := pow_le_pow_left₀ hρ₁0.le (le_max_left _ _) n
  have h2_le : (1 / 2 + (1 / 2) * b₂) ^ n * b₂ ^ (-ℓ) ≤ ρ ^ n := by
    rw [← Real.rpow_intCast, Int.cast_neg]
    have hb_pow : b₂ ^ (-(ℓ : ℝ)) ≤ (b₂ ^ (-c₂)) ^ n := by
      rw [← Real.rpow_natCast (b₂ ^ (-c₂)) n, ← Real.rpow_mul hb₂_pos.le]
      exact Real.rpow_le_rpow_of_exponent_ge hb₂_pos hb₂_le (by linarith)
    calc (1 / 2 + (1 / 2) * b₂) ^ n * b₂ ^ (-(ℓ : ℝ))
        ≤ (1 / 2 + (1 / 2) * b₂) ^ n * (b₂ ^ (-c₂)) ^ n :=
          mul_le_mul_of_nonneg_left hb_pow (by positivity)
      _ = ρ₂ ^ n := by rw [← mul_pow]
      _ ≤ ρ ^ n := pow_le_pow_left₀ hρ₂0.le (le_max_right _ _) n
  linarith

/-! ### Part 3: Binary Support Equivalence and Growth Helpers -/

private lemma zmod_two_eq_zero_or_one (z : ZMod 2) : z = 0 ∨ z = 1 := by
  fin_cases z
  · exact Or.inl rfl
  · exact Or.inr rfl

private def supportEquiv (m : ℕ) : (Fin m → ZMod 2) ≃ Finset (Fin m) where
  toFun x := Finset.univ.filter fun i ↦ x i ≠ 0
  invFun A i := if i ∈ A then 1 else 0
  left_inv x := by
    funext i
    rcases zmod_two_eq_zero_or_one (x i) with h | h <;> simp [h]
  right_inv A := by
    ext i; simp

private lemma card_supportEquiv {m : ℕ} (x : Fin m → ZMod 2) :
    #(supportEquiv m x) = hammingNorm x := rfl

private lemma card_symmDiff_supportEquiv {m : ℕ} (x y : Fin m → ZMod 2) :
    #(supportEquiv m x ∆ supportEquiv m y) = hammingDist x y := by
  unfold hammingDist
  congr 1; ext i
  simp only [Finset.mem_symmDiff, Finset.mem_filter, Finset.mem_univ, true_and, supportEquiv,
    Equiv.coe_fn_mk]
  rcases zmod_two_eq_zero_or_one (x i) with hx | hx <;>
    rcases zmod_two_eq_zero_or_one (y i) with hy | hy <;> simp [hx, hy]

private lemma card_symmDiff_add_two_mul_card_inter {m : ℕ} (A B : Finset (Fin m)) :
    (#(A ∆ B) : ℤ) + 2 * (#(A ∩ B) : ℤ) = (#A : ℤ) + (#B : ℤ) := by
  have h1 := Finset.card_sdiff_add_card_inter A B
  have h2 := Finset.card_sdiff_add_card_inter B A
  rw [Finset.inter_comm] at h2
  have h3 : #(A ∆ B) = #(A \ B) + #(B \ A) := by
    rw [Finset.symmDiff_def, Finset.card_union_of_disjoint disjoint_sdiff_sdiff]
  omega

private lemma two_mul_card_inter_compl {m : ℕ} (A B : Finset (Fin m)) :
    2 * (#(A ∩ Bᶜ) : ℤ) = (#(A ∆ B) : ℤ) + (#A : ℤ) - (#B : ℤ) := by
  have h1 := Finset.card_sdiff_add_card_inter A B
  have h2 := Finset.card_sdiff_add_card_inter B A
  rw [Finset.inter_comm] at h2
  have h3 : #(A ∆ B) = #(A \ B) + #(B \ A) := by
    rw [Finset.symmDiff_def, Finset.card_union_of_disjoint disjoint_sdiff_sdiff]
  have h4 : A ∩ Bᶜ = A \ B := by ext i; simp [Finset.mem_compl]
  rw [h4]; omega

private lemma zmod_two_sub_even {a b : ℤ} (h : (a : ZMod 2) = (b : ZMod 2)) :
    (2 : ℤ) ∣ a - b := by
  rw [show (2 : ℤ) = ((2 : ℕ) : ℤ) from rfl, ← ZMod.intCast_zmod_eq_zero_iff_dvd]
  push_cast; exact sub_eq_zero.mpr h

private lemma quadratic_le_one_add_pow {t : ℝ} (ht : 0 ≤ t) (n : ℕ) :
    ((n : ℝ) * ((n : ℝ) - 1) / 2) * t ^ 2 ≤ (1 + t) ^ n := by
  induction n with
  | zero => simp
  | succ n ih =>
    have hlin : 1 + (n : ℝ) * t ≤ (1 + t) ^ n := by
      simpa [add_comm] using one_add_mul_le_pow (by linarith : (-2 : ℝ) ≤ t) n
    have hmul : (1 + (n : ℝ) * t) * t ≤ (1 + t) ^ n * t := mul_le_mul_of_nonneg_right hlin ht
    push_cast; rw [pow_succ (1 + t)]; nlinarith

private lemma cubic_le_one_add_pow {t : ℝ} (ht : 0 ≤ t) (n : ℕ) :
    ((n : ℝ) * ((n : ℝ) - 1) * ((n : ℝ) - 2) / 6) * t ^ 3 ≤ (1 + t) ^ n := by
  induction n with
  | zero => simp
  | succ n ih =>
    have hmul : (((n : ℝ) * ((n : ℝ) - 1) / 2) * t ^ 2) * t ≤ (1 + t) ^ n * t :=
      mul_le_mul_of_nonneg_right (quadratic_le_one_add_pow ht n) ht
    push_cast; rw [pow_succ (1 + t)]; linarith

private lemma two_pow_sub_pow_le {ε : ℝ} (hε0 : 0 ≤ ε) (hε2 : ε ≤ 2) (n : ℕ) :
    (2 : ℝ) ^ n - (2 - ε) ^ n ≤ ε * (n : ℝ) * (2 : ℝ) ^ n := by
  induction n with
  | zero => simp
  | succ n ih =>
    have hpow : (2 - ε) ^ n ≤ (2 : ℝ) ^ n := pow_le_pow_left₀ (by linarith) (by linarith) n
    have h2 : ε * (2 - ε) ^ n ≤ ε * (2 : ℝ) ^ n := mul_le_mul_of_nonneg_left hpow hε0
    have h4 : 0 ≤ ε * (2 : ℝ) ^ n := by positivity
    push_cast; rw [pow_succ, pow_succ]; linarith

private lemma central_layer_pair_bound {m d j l : ℕ} {δ η ρ_fr : ℝ}
    (hρ_fr0 : 0 < ρ_fr)
    (hfr : ∀ (n : ℕ) (ℓ : ℤ), (1 / 4 - η) * (n : ℝ) ≤ (ℓ : ℝ) →
      (ℓ : ℝ) ≤ (1 / 2 - δ / 2 + η) * (n : ℝ) →
      ∀ 𝒜 ℬ : Finset (Finset (Fin n)),
        (∀ A ∈ 𝒜, ∀ B ∈ ℬ, (#(A ∩ B) : ℤ) ≠ ℓ) →
          (((#𝒜 : ℝ) * (#ℬ : ℝ)) / (4 : ℝ) ^ n) ^ 2 ≤ 2 * ρ_fr ^ n)
    (hd_lo : δ * (m : ℝ) ≤ (d : ℝ)) (hd_hi : (d : ℝ) ≤ (1 - δ) * (m : ℝ))
    (hj_lo : (1 / 2 - η) * (m : ℝ) ≤ (j : ℝ)) (hj_hi : (j : ℝ) ≤ (1 / 2 + η) * (m : ℝ))
    (hl_lo : (1 / 2 - η) * (m : ℝ) ≤ (l : ℝ)) (hl_hi : (l : ℝ) ≤ (1 / 2 + η) * (m : ℝ))
    (hpar : ((j : ZMod 2) + (l : ZMod 2)) = (d : ZMod 2))
    {𝒜 ℬ : Finset (Finset (Fin m))}
    (h𝒜 : ∀ A ∈ 𝒜, #A = j) (hℬ : ∀ B ∈ ℬ, #B = l)
    (hforb : ∀ A ∈ 𝒜, ∀ B ∈ ℬ, #(A ∆ B) ≠ d) :
    (#𝒜 : ℝ) * (#ℬ : ℝ) ≤ 2 * (4 * Real.sqrt ρ_fr) ^ m := by
  have hdvd_jld : (2 : ℤ) ∣ ((j : ℤ) + (l : ℤ)) - (d : ℤ) :=
    zmod_two_sub_even (a := (j : ℤ) + (l : ℤ)) (b := (d : ℤ)) (by push_cast; exact hpar)
  have hsq_bound : (((#𝒜 : ℝ) * (#ℬ : ℝ)) / (4 : ℝ) ^ m) ^ 2 ≤ 2 * ρ_fr ^ m := by
    by_cases hd_half : 2 * d ≤ m
    · rcases hdvd_jld with ⟨ℓ, hℓ⟩
      have h2ℓ : 2 * (ℓ : ℝ) = (j : ℝ) + (l : ℝ) - (d : ℝ) := by exact_mod_cast hℓ.symm
      have hd_half_r : 2 * (d : ℝ) ≤ (m : ℝ) := by exact_mod_cast hd_half
      refine hfr m ℓ (by linarith) (by linarith) 𝒜 ℬ fun A hA B hB hAB ↦ ?_
      have := card_symmDiff_add_two_mul_card_inter A B
      have := h𝒜 A hA; have := hℬ B hB
      exact hforb A hA B hB (by omega)
    · have hd_half_r : (m : ℝ) < 2 * (d : ℝ) := by exact_mod_cast (not_le.mp hd_half)
      have hdvd : (2 : ℤ) ∣ ((d : ℤ) + (j : ℤ)) - (l : ℤ) := by
        rcases hdvd_jld with ⟨k, hk⟩; exact ⟨j - k, by omega⟩
      rcases hdvd with ⟨ℓ, hℓ⟩
      have h2ℓ : 2 * (ℓ : ℝ) = (d : ℝ) + (j : ℝ) - (l : ℝ) := by exact_mod_cast hℓ.symm
      rw [← Finset.card_image_of_injective ℬ compl_injective]
      refine hfr m ℓ (by linarith) (by linarith) 𝒜 (ℬ.image (·ᶜ)) fun A hA Bc hBc hAB ↦ ?_
      rcases Finset.mem_image.mp hBc with ⟨B, hB, rfl⟩
      have := two_mul_card_inter_compl A B
      have := h𝒜 A hA; have := hℬ B hB
      exact hforb A hA B hB (by omega)
  have hsqrt_pow : ((Real.sqrt ρ_fr) ^ m) ^ 2 = ρ_fr ^ m := by
    rw [← pow_mul, mul_comm m 2, pow_mul, Real.sq_sqrt hρ_fr0.le]
  have hsq_le : (((#𝒜 : ℝ) * (#ℬ : ℝ)) / (4 : ℝ) ^ m) ^ 2 ≤ (2 * (Real.sqrt ρ_fr) ^ m) ^ 2 := by
    refine hsq_bound.trans ?_
    rw [mul_pow, hsqrt_pow]
    have : (0 : ℝ) ≤ ρ_fr ^ m := by positivity
    nlinarith
  have hdiv := (div_le_iff₀ (by positivity : (0 : ℝ) < (4 : ℝ) ^ m)).mp
    (le_of_pow_le_pow_left₀ (by norm_num : 2 ≠ 0) (by positivity) hsq_le)
  calc (#𝒜 : ℝ) * (#ℬ : ℝ)
      ≤ 2 * (Real.sqrt ρ_fr) ^ m * (4 : ℝ) ^ m := hdiv
    _ = 2 * (4 * Real.sqrt ρ_fr) ^ m := by rw [mul_pow]; ring

/-! ### Part 4: Binary Forbidden-Distance Theorems -/

/-- General binary forbidden-distance product bound for two constant-weight-parity families:
for every `0 < δ < 1 / 2`, there exist `0 < ε < 2` and `M₀ : ℕ` such that for all `m ≥ M₀`,
every `d ∈ [δ m, (1 - δ) m]`, every `p, q : ZMod 2` with `p + q = d`, and every pair of
families `𝒜, ℬ ⊆ (Fin m → ZMod 2)` whose elements have Hamming weight parity `p` and `q`
respectively and which have no pair at Hamming distance `d`, one has
`#𝒜 * #ℬ ≤ (2 - ε) ^ (2 * m)`. -/
theorem exists_exp_bound_binary_pair_same_parity {δ : ℝ} (hδ0 : 0 < δ) (hδ : δ < 1 / 2) :
    ∃ (ε : ℝ) (M₀ : ℕ), 0 < ε ∧ ε < 2 ∧
      ∀ (m : ℕ), M₀ ≤ m → ∀ (d : ℕ),
        δ * (m : ℝ) ≤ (d : ℝ) → (d : ℝ) ≤ (1 - δ) * (m : ℝ) →
          ∀ (p q : ZMod 2), p + q = (d : ZMod 2) →
            ∀ 𝒜 ℬ : Finset (Fin m → ZMod 2),
              (∀ x ∈ 𝒜, (hammingNorm x : ZMod 2) = p) →
              (∀ y ∈ ℬ, (hammingNorm y : ZMod 2) = q) →
              (∀ x ∈ 𝒜, ∀ y ∈ ℬ, hammingDist x y ≠ d) →
                ((#𝒜 : ℝ) * (#ℬ : ℝ)) ≤ (2 - ε) ^ (2 * m) := by
  let η : ℝ := min (1 / 40) (δ / 4)
  have hη0 : 0 < η := lt_min (by norm_num) (by linarith)
  have hη_40 : η ≤ 1 / 40 := min_le_left _ _
  have hη_δ : η ≤ δ / 4 := min_le_right _ _
  have hη_half : η < 1 / 2 := lt_of_le_of_lt hη_40 (by norm_num)
  obtain ⟨ρ_u, hρu0, hρu1, h_upper⟩ := sum_choose_upper_tail_exp_le hη0 hη_half
  obtain ⟨ρ_l, hρl0, hρl1, h_lower⟩ := sum_choose_lower_tail_exp_le hη0 hη_half
  obtain ⟨ρ_fr, hρfr0, hρfr1, h_fr⟩ := sq_card_mul_card_div_four_pow_le_of_card_inter_ne_band
    (c₁ := 1 / 4 - η) (c₂ := 1 / 2 - δ / 2 + η) (by linarith) (by linarith) (by linarith)
  let ρ : ℝ := max (max ρ_u ρ_l) (Real.sqrt ρ_fr)
  have hρ_pos : 0 < ρ := lt_of_lt_of_le (lt_of_lt_of_le hρu0 (le_max_left _ _)) (le_max_left _ _)
  have hρ_lt1 : ρ < 1 := max_lt (max_lt hρu1 hρl1) ((Real.sqrt_lt' zero_lt_one).mpr (by linarith))
  have hρu_le : ρ_u ≤ ρ := (le_max_left _ _).trans (le_max_left _ _)
  have hρl_le : ρ_l ≤ ρ := (le_max_right _ _).trans (le_max_left _ _)
  have hρfr_le : Real.sqrt ρ_fr ≤ ρ := le_max_right _ _
  let ρ' : ℝ := (ρ + 1) / 2
  have hρ_lt_ρ' : ρ < ρ' := by dsimp only [ρ']; linarith
  have hρ'_pos : 0 < ρ' := by dsimp only [ρ']; linarith
  have hρ'_lt1 : ρ' < 1 := by dsimp only [ρ']; linarith
  let t : ℝ := ρ' / ρ - 1
  have ht_pos : 0 < t := by
    have : 1 < ρ' / ρ := (one_lt_div hρ_pos).mpr hρ_lt_ρ'
    dsimp only [t]; linarith
  let ε : ℝ := 2 - 2 * Real.sqrt ρ'
  have hε0 : 0 < ε := by
    have : Real.sqrt ρ' < 1 := (Real.sqrt_lt' zero_lt_one).mpr (by linarith)
    dsimp only [ε]; linarith
  have hε2 : ε < 2 := by
    have : 0 < Real.sqrt ρ' := Real.sqrt_pos.mpr hρ'_pos
    dsimp only [ε]; linarith
  obtain ⟨N₁, hN₁⟩ := exists_nat_gt (288 / t ^ 3)
  refine ⟨ε, max 4 N₁, hε0, hε2, fun m hm d hd_lo hd_hi p q hpq 𝒜 ℬ h𝒜p hℬq hforb ↦ ?_⟩
  let 𝒜' := 𝒜.image (supportEquiv m)
  let ℬ' := ℬ.image (supportEquiv m)
  have hcard_𝒜 : #𝒜' = #𝒜 := Finset.card_image_of_injective 𝒜 (supportEquiv m).injective
  have hcard_ℬ : #ℬ' = #ℬ := Finset.card_image_of_injective ℬ (supportEquiv m).injective
  have h𝒜'p : ∀ A ∈ 𝒜', (#A : ZMod 2) = p := fun A hA ↦ by
    rcases Finset.mem_image.mp hA with ⟨x, hx, rfl⟩
    rw [card_supportEquiv]; exact h𝒜p x hx
  have hℬ'q : ∀ B ∈ ℬ', (#B : ZMod 2) = q := fun B hB ↦ by
    rcases Finset.mem_image.mp hB with ⟨y, hy, rfl⟩
    rw [card_supportEquiv]; exact hℬq y hy
  have hforb' : ∀ A ∈ 𝒜', ∀ B ∈ ℬ', #(A ∆ B) ≠ d := fun A hA B hB ↦ by
    rcases Finset.mem_image.mp hA with ⟨x, hx, rfl⟩
    rcases Finset.mem_image.mp hB with ⟨y, hy, rfl⟩
    rw [card_symmDiff_supportEquiv]; exact hforb x hx y hy
  let L := (range (m + 1)).filter fun j : ℕ ↦ (j : ℝ) < (1 / 2 - η) * (m : ℝ)
  let U := (range (m + 1)).filter fun j : ℕ ↦ (1 / 2 + η) * (m : ℝ) < (j : ℝ)
  let M := (range (m + 1)).filter fun j : ℕ ↦
    (1 / 2 - η) * (m : ℝ) ≤ (j : ℝ) ∧ (j : ℝ) ≤ (1 / 2 + η) * (m : ℝ)
  have hsplit_set (ℱ : Finset (Finset (Fin m))) :
      (#ℱ : ℝ) = (∑ j ∈ L, (#(ℱ.filter fun A ↦ #A = j) : ℝ)) +
        (∑ j ∈ U, (#(ℱ.filter fun A ↦ #A = j) : ℝ)) +
        (∑ j ∈ M, (#(ℱ.filter fun A ↦ #A = j) : ℝ)) := by
    have hpart : (#ℱ : ℝ) = ∑ j ∈ range (m + 1), (#(ℱ.filter fun A ↦ #A = j) : ℝ) := by
      exact_mod_cast Finset.card_eq_sum_card_fiberwise (f := Finset.card) (s := ℱ)
        (t := range (m + 1)) (fun A _ ↦ Finset.mem_range.mpr
          (Nat.lt_succ_of_le (by simpa using Finset.card_le_univ A)))
    have hLU : Disjoint L U := Finset.disjoint_filter.mpr fun _ _ h1 h2 ↦ by
      nlinarith
    have hLUM : Disjoint (L ∪ U) M := Finset.disjoint_left.mpr fun j hj₁ hj₂ ↦ by
      simp only [Finset.mem_union, Finset.mem_filter, L, U, M] at hj₁ hj₂
      rcases hj₁ with h | h <;> linarith
    have hunion : range (m + 1) = (L ∪ U) ∪ M := by
      ext j; simp only [Finset.mem_union, Finset.mem_filter, Finset.mem_range, L, U, M]
      constructor
      · intro hj
        by_cases h1 : (j : ℝ) < (1 / 2 - η) * (m : ℝ)
        · exact Or.inl (Or.inl ⟨hj, h1⟩)
        · by_cases h2 : (1 / 2 + η) * (m : ℝ) < (j : ℝ)
          · exact Or.inl (Or.inr ⟨hj, h2⟩)
          · exact Or.inr ⟨hj, le_of_not_gt h1, le_of_not_gt h2⟩
      · rintro ((⟨hj, _⟩ | ⟨hj, _⟩) | ⟨hj, _⟩) <;> exact hj
    rw [hpart, hunion, Finset.sum_union hLUM, Finset.sum_union hLU]
  have hlayer_le (ℱ : Finset (Finset (Fin m))) (j : ℕ) :
      (#(ℱ.filter fun A ↦ #A = j) : ℝ) ≤ (m.choose j : ℝ) := by
    have hle := Finset.card_le_card (s := ℱ.filter fun A ↦ #A = j)
      (t := (Finset.univ : Finset (Fin m)).powersetCard j) fun A hA ↦
        Finset.mem_powersetCard.mpr ⟨Finset.subset_univ _, (Finset.mem_filter.mp hA).2⟩
    rw [Finset.card_powersetCard, Finset.card_univ, Fintype.card_fin] at hle
    exact_mod_cast hle
  have htail_le (ℱ : Finset (Finset (Fin m))) :
      (∑ j ∈ L, (#(ℱ.filter fun A ↦ #A = j) : ℝ)) +
        (∑ j ∈ U, (#(ℱ.filter fun A ↦ #A = j) : ℝ)) ≤ 2 * (2 * ρ) ^ m := by
    have hL : ∑ j ∈ L, (#(ℱ.filter fun A ↦ #A = j) : ℝ) ≤ (2 * ρ) ^ m :=
      ((Finset.sum_le_sum fun j _ ↦ hlayer_le ℱ j).trans (h_lower m)).trans
        (pow_le_pow_left₀ (by positivity) (by linarith) m)
    have hU : ∑ j ∈ U, (#(ℱ.filter fun A ↦ #A = j) : ℝ) ≤ (2 * ρ) ^ m :=
      ((Finset.sum_le_sum fun j _ ↦ hlayer_le ℱ j).trans (h_upper m)).trans
        (pow_le_pow_left₀ (by positivity) (by linarith) m)
    linarith
  have hcard_le (ℱ : Finset (Finset (Fin m))) : (#ℱ : ℝ) ≤ (2 : ℝ) ^ m := by
    exact_mod_cast (Finset.card_le_univ ℱ).trans_eq
      (by simp [Fintype.card_finset, Fintype.card_fin])
  have hM_card : (#M : ℝ) ≤ (m : ℝ) + 1 := by
    exact_mod_cast (Finset.card_le_card (Finset.filter_subset _ _)).trans_eq (Finset.card_range _)
  let A_M : ℝ := ∑ j ∈ M, (#(𝒜'.filter fun A ↦ #A = j) : ℝ)
  let B_M : ℝ := ∑ l ∈ M, (#(ℬ'.filter fun B ↦ #B = l) : ℝ)
  have hAM_le : A_M ≤ (2 : ℝ) ^ m := by
    have hnn1 : 0 ≤ ∑ j ∈ L, (#(𝒜'.filter fun A ↦ #A = j) : ℝ) :=
      Finset.sum_nonneg fun _ _ ↦ Nat.cast_nonneg _
    have hnn2 : 0 ≤ ∑ j ∈ U, (#(𝒜'.filter fun A ↦ #A = j) : ℝ) :=
      Finset.sum_nonneg fun _ _ ↦ Nat.cast_nonneg _
    linarith [hsplit_set 𝒜', hcard_le 𝒜']
  have hAM_BM : A_M * B_M ≤ 2 * ((m : ℝ) + 1) ^ 2 * (4 * ρ) ^ m := by
    rw [Finset.sum_mul]
    have hinner : ∀ j ∈ M, (#(𝒜'.filter fun A ↦ #A = j) : ℝ) * B_M ≤
        ((m : ℝ) + 1) * (2 * (4 * ρ) ^ m) := by
      intro j hj; rw [Finset.mul_sum]
      have heach : ∀ l ∈ M,
          (#(𝒜'.filter fun A ↦ #A = j) : ℝ) * (#(ℬ'.filter fun B ↦ #B = l) : ℝ) ≤
            2 * (4 * ρ) ^ m := by
        intro l hl
        set 𝒜j := 𝒜'.filter fun A ↦ #A = j
        set ℬl := ℬ'.filter fun B ↦ #B = l
        by_cases hne : 𝒜j.Nonempty ∧ ℬl.Nonempty
        · rcases hne with ⟨⟨A₀, hA₀⟩, ⟨B₀, hB₀⟩⟩
          have hj_p : (j : ZMod 2) = p := by
            rw [← (Finset.mem_filter.mp hA₀).2]; exact h𝒜'p A₀ (Finset.mem_filter.mp hA₀).1
          have hl_q : (l : ZMod 2) = q := by
            rw [← (Finset.mem_filter.mp hB₀).2]; exact hℬ'q B₀ (Finset.mem_filter.mp hB₀).1
          refine (central_layer_pair_bound hρfr0 h_fr hd_lo hd_hi
            (Finset.mem_filter.mp hj).2.1 (Finset.mem_filter.mp hj).2.2
            (Finset.mem_filter.mp hl).2.1 (Finset.mem_filter.mp hl).2.2
            (by rw [hj_p, hl_q, hpq])
            (fun A hA ↦ (Finset.mem_filter.mp hA).2)
            (fun B hB ↦ (Finset.mem_filter.mp hB).2)
            (fun A hA B hB ↦ hforb' A (Finset.mem_filter.mp hA).1 B (Finset.mem_filter.mp hB).1)
            ).trans ?_
          exact mul_le_mul_of_nonneg_left
            (pow_le_pow_left₀ (by positivity) (by linarith) m) (by norm_num)
        · rw [not_and_or, Finset.not_nonempty_iff_eq_empty,
            Finset.not_nonempty_iff_eq_empty] at hne
          rcases hne with h | h <;>
            (rw [h]; simp only [Finset.card_empty, Nat.cast_zero, zero_mul, mul_zero]; positivity)
      calc ∑ l ∈ M, (#(𝒜'.filter fun A ↦ #A = j) : ℝ) * (#(ℬ'.filter fun B ↦ #B = l) : ℝ)
          ≤ ∑ _l ∈ M, (2 * (4 * ρ) ^ m) := Finset.sum_le_sum heach
        _ = (#M : ℝ) * (2 * (4 * ρ) ^ m) := by simp
        _ ≤ ((m : ℝ) + 1) * (2 * (4 * ρ) ^ m) := by gcongr
    calc ∑ j ∈ M, (#(𝒜'.filter fun A ↦ #A = j) : ℝ) * B_M
        ≤ ∑ _j ∈ M, (((m : ℝ) + 1) * (2 * (4 * ρ) ^ m)) := Finset.sum_le_sum hinner
      _ = (#M : ℝ) * (((m : ℝ) + 1) * (2 * (4 * ρ) ^ m)) := by simp
      _ ≤ ((m : ℝ) + 1) * (((m : ℝ) + 1) * (2 * (4 * ρ) ^ m)) := by gcongr
      _ = 2 * ((m : ℝ) + 1) ^ 2 * (4 * ρ) ^ m := by ring
  have hprod_le : (#𝒜 : ℝ) * (#ℬ : ℝ) ≤ (2 * ((m : ℝ) + 1) ^ 2 + 4) * (4 * ρ) ^ m := by
    rw [← hcard_𝒜, ← hcard_ℬ]
    have h4pow : (2 * ρ) ^ m * (2 : ℝ) ^ m = (4 * ρ) ^ m := by rw [← mul_pow]; ring_nf
    have h1 : ((∑ j ∈ L, (#(𝒜'.filter fun A ↦ #A = j) : ℝ)) +
        (∑ j ∈ U, (#(𝒜'.filter fun A ↦ #A = j) : ℝ))) * (#ℬ' : ℝ) ≤ 2 * (4 * ρ) ^ m := by
      calc _ ≤ (2 * (2 * ρ) ^ m) * (2 : ℝ) ^ m :=
            mul_le_mul (htail_le 𝒜') (hcard_le ℬ') (Nat.cast_nonneg _) (by positivity)
        _ = 2 * (4 * ρ) ^ m := by rw [mul_assoc, h4pow]
    have h2 : A_M * ((∑ l ∈ L, (#(ℬ'.filter fun B ↦ #B = l) : ℝ)) +
        (∑ l ∈ U, (#(ℬ'.filter fun B ↦ #B = l) : ℝ))) ≤ 2 * (4 * ρ) ^ m := by
      have hnn : 0 ≤ (∑ l ∈ L, (#(ℬ'.filter fun B ↦ #B = l) : ℝ)) +
          (∑ l ∈ U, (#(ℬ'.filter fun B ↦ #B = l) : ℝ)) :=
        add_nonneg (Finset.sum_nonneg fun _ _ ↦ Nat.cast_nonneg _)
          (Finset.sum_nonneg fun _ _ ↦ Nat.cast_nonneg _)
      calc _ ≤ (2 : ℝ) ^ m * (2 * (2 * ρ) ^ m) :=
        mul_le_mul hAM_le (htail_le ℬ') hnn (by positivity)
        _ = 2 * ((2 * ρ) ^ m * (2 : ℝ) ^ m) := by ring
        _ = 2 * (4 * ρ) ^ m := by rw [h4pow]
    have hdecomp : (#𝒜' : ℝ) * (#ℬ' : ℝ) =
        ((∑ j ∈ L, (#(𝒜'.filter fun A ↦ #A = j) : ℝ)) +
          (∑ j ∈ U, (#(𝒜'.filter fun A ↦ #A = j) : ℝ))) * (#ℬ' : ℝ) +
        A_M * ((∑ l ∈ L, (#(ℬ'.filter fun B ↦ #B = l) : ℝ)) +
          (∑ l ∈ U, (#(ℬ'.filter fun B ↦ #B = l) : ℝ))) + A_M * B_M := by
      rw [hsplit_set 𝒜', hsplit_set ℬ']; dsimp only [A_M, B_M]; ring
    rw [hdecomp]; linarith
  have hpoly : 2 * ((m : ℝ) + 1) ^ 2 + 4 ≤ (ρ' / ρ) ^ m := by
    rw [show ρ' / ρ = 1 + t by dsimp only [t]; ring]
    have hm4 : (4 : ℝ) ≤ (m : ℝ) := by exact_mod_cast (le_max_left 4 N₁).trans hm
    have ht3 : 288 < (m : ℝ) * t ^ 3 :=
      (div_lt_iff₀ (by positivity)).mp
        (lt_of_lt_of_le hN₁ (by exact_mod_cast (le_max_right 4 N₁).trans hm))
    have hcub_ge : (m : ℝ) ^ 3 / 24 ≤ (m : ℝ) * ((m : ℝ) - 1) * ((m : ℝ) - 2) / 6 := by
      nlinarith [mul_le_mul (by linarith : (m : ℝ) / 2 ≤ (m : ℝ) - 1)
        (by linarith : (m : ℝ) / 2 ≤ (m : ℝ) - 2) (by linarith : 0 ≤ (m : ℝ) / 2)
        (by linarith : 0 ≤ (m : ℝ) - 1)]
    have hstep := mul_le_mul_of_nonneg_right hcub_ge (by positivity : 0 ≤ t ^ 3)
    have hcub := cubic_le_one_add_pow ht_pos.le m
    nlinarith
  have hfinal : (2 * ((m : ℝ) + 1) ^ 2 + 4) * (4 * ρ) ^ m ≤ (4 * ρ') ^ m := by
    rw [show (4 * ρ') ^ m = (ρ' / ρ) ^ m * (4 * ρ) ^ m by rw [← mul_pow]; congr 1; field_simp]
    exact mul_le_mul_of_nonneg_right hpoly (by positivity)
  have hrhs : (4 * ρ') ^ m = (2 - ε) ^ (2 * m) := by
    calc (4 * ρ') ^ m = ((2 * Real.sqrt ρ') ^ 2) ^ m := by
          congr 1; rw [mul_pow, Real.sq_sqrt hρ'_pos.le]; norm_num
      _ = (2 - ε) ^ (2 * m) := by rw [← pow_mul]; congr 1; dsimp only [ε]; ring
  exact hprod_le.trans (hfinal.trans_eq hrhs)

/-- General binary forbidden even-distance theorem: for every `0 < δ < 1 / 2`, there exists
`0 < ε < 2` such that for every `m ≥ 1`, every even `d ∈ [δ m, (1 - δ) m]`, and every binary
family `S ⊆ (Fin m → ZMod 2)` with no pair at Hamming distance `d`, one has
`#S ≤ (2 - ε) ^ m`. -/
theorem exists_exp_bound_binary_even {δ : ℝ} (hδ0 : 0 < δ) (hδ : δ < 1 / 2) :
    ∃ ε : ℝ, 0 < ε ∧ ε < 2 ∧
      ∀ (m : ℕ), 1 ≤ m → ∀ (d : ℕ), Even d →
        δ * (m : ℝ) ≤ (d : ℝ) → (d : ℝ) ≤ (1 - δ) * (m : ℝ) →
          ∀ S : Finset (Fin m → ZMod 2),
            (∀ x ∈ S, ∀ y ∈ S, hammingDist x y ≠ d) →
              (#S : ℝ) ≤ (2 - ε) ^ m := by
  obtain ⟨ε₀, M₀, hε₀0, hε₀2, hpair⟩ := exists_exp_bound_binary_pair_same_parity hδ0 hδ
  let ε₁ : ℝ := ε₀ / 2
  have hε₁0 : 0 < ε₁ := by dsimp only [ε₁]; linarith
  let t : ℝ := ε₁ / (2 - ε₀)
  have ht_pos : 0 < t := div_pos hε₁0 (by linarith)
  obtain ⟨N₁, hN₁⟩ := exists_nat_gt (1 / t)
  let M₁ : ℕ := max M₀ N₁
  let ε : ℝ := min ε₁ (1 / (((M₁ : ℝ) + 1) * (2 : ℝ) ^ M₁))
  have hε0 : 0 < ε := lt_min hε₁0 (by positivity)
  have hε_le1 : ε ≤ ε₁ := min_le_left _ _
  have hε_le2 : ε ≤ 1 / (((M₁ : ℝ) + 1) * (2 : ℝ) ^ M₁) := min_le_right _ _
  have hε2 : ε < 2 := lt_of_le_of_lt hε_le1 (by dsimp only [ε₁]; linarith)
  refine ⟨ε, hε0, hε2, fun m _ d hd_even hd_lo hd_hi S hS ↦ ?_⟩
  by_cases hM : M₁ ≤ m
  · have hm0 : M₀ ≤ m := (le_max_left M₀ N₁).trans hM
    have hd_zmod : (d : ZMod 2) = 0 := by
      rcases hd_even with ⟨k, rfl⟩; push_cast
      have h2 : (2 : ZMod 2) = 0 := rfl
      calc (k : ZMod 2) + (k : ZMod 2) = (2 : ZMod 2) * (k : ZMod 2) := by ring
        _ = 0 := by rw [h2, zero_mul]
    let S₀ := S.filter fun x ↦ (hammingNorm x : ZMod 2) = 0
    let S₁ := S.filter fun x ↦ (hammingNorm x : ZMod 2) = 1
    have hdisj : Disjoint S₀ S₁ := Finset.disjoint_filter.mpr fun _ _ h0 h1 ↦ by
      rw [h0] at h1; exact zero_ne_one h1
    have hunion : S = S₀ ∪ S₁ := by
      ext x; simp only [Finset.mem_union, Finset.mem_filter, S₀, S₁]
      constructor
      · intro hx
        rcases zmod_two_eq_zero_or_one (hammingNorm x : ZMod 2) with h | h
        · exact Or.inl ⟨hx, h⟩
        · exact Or.inr ⟨hx, h⟩
      · rintro (⟨hx, _⟩ | ⟨hx, _⟩) <;> exact hx
    have hcard_split : (#S : ℝ) = (#S₀ : ℝ) + (#S₁ : ℝ) := by
      exact_mod_cast (by rw [hunion, Finset.card_union_of_disjoint hdisj])
    have hS₀_le : (#S₀ : ℝ) ≤ (2 - ε₀) ^ m := by
      refine le_of_pow_le_pow_left₀ (by norm_num : 2 ≠ 0) (by positivity) ?_
      rw [sq, ← pow_mul, mul_comm m 2]
      exact hpair m hm0 d hd_lo hd_hi 0 0 (by simp [hd_zmod]) S₀ S₀
        (fun x hx ↦ (Finset.mem_filter.mp hx).2) (fun y hy ↦ (Finset.mem_filter.mp hy).2)
        (fun x hx y hy ↦ hS x (Finset.mem_filter.mp hx).1 y (Finset.mem_filter.mp hy).1)
    have hS₁_le : (#S₁ : ℝ) ≤ (2 - ε₀) ^ m := by
      refine le_of_pow_le_pow_left₀ (by norm_num : 2 ≠ 0) (by positivity) ?_
      rw [sq, ← pow_mul, mul_comm m 2]
      exact hpair m hm0 d hd_lo hd_hi 1 1 (by rw [hd_zmod]; decide) S₁ S₁
        (fun x hx ↦ (Finset.mem_filter.mp hx).2) (fun y hy ↦ (Finset.mem_filter.mp hy).2)
        (fun x hx y hy ↦ hS x (Finset.mem_filter.mp hx).1 y (Finset.mem_filter.mp hy).1)
    have h2_le : (2 : ℝ) ≤ ((2 - ε₁) / (2 - ε₀)) ^ m := by
      rw [show (2 - ε₁) / (2 - ε₀) = 1 + t by dsimp only [t, ε₁]; field_simp; ring]
      have hmt : 1 < (m : ℝ) * t :=
        (div_lt_iff₀ ht_pos).mp
          (lt_of_lt_of_le hN₁ (by exact_mod_cast (le_max_right M₀ N₁).trans hM))
      have hbern : 1 + (m : ℝ) * t ≤ (1 + t) ^ m := by
        simpa [add_comm] using one_add_mul_le_pow (by linarith : (-2 : ℝ) ≤ t) m
      linarith
    have hmul : 2 * (2 - ε₀) ^ m ≤ (2 - ε₁) ^ m := by
      rw [show (2 - ε₁) ^ m = ((2 - ε₁) / (2 - ε₀)) ^ m * (2 - ε₀) ^ m by
        rw [← mul_pow]; congr 1; field_simp]
      exact mul_le_mul_of_nonneg_right h2_le (by positivity)
    have hmon : (2 - ε₁) ^ m ≤ (2 - ε) ^ m :=
      pow_le_pow_left₀ (by dsimp only [ε₁]; linarith) (by linarith) m
    linarith
  · have hlt : m < M₁ := not_le.mp hM
    have hd_le_m : d ≤ m := by exact_mod_cast (by nlinarith : (d : ℝ) ≤ (m : ℝ))
    let y : Fin m → ZMod 2 := fun i ↦ if i.val < d then 1 else 0
    have hdist : hammingDist (0 : Fin m → ZMod 2) y = d := by
      unfold hammingDist
      have hfilt : (Finset.univ.filter fun i : Fin m ↦ (0 : Fin m → ZMod 2) i ≠ y i) =
          Finset.univ.image (Fin.castLE hd_le_m) := by
        ext i; simp only [Finset.mem_filter, Finset.mem_univ, true_and, Pi.zero_apply,
          Finset.mem_image, y]
        constructor
        · intro h
          have hi : i.val < d := by by_contra hnot; simp [hnot] at h
          exact ⟨⟨i.val, hi⟩, Fin.ext rfl⟩
        · rintro ⟨j, rfl⟩; simp [j.isLt]
      rw [hfilt, Finset.card_image_of_injective _ (Fin.castLE_injective hd_le_m),
        Finset.card_univ, Fintype.card_fin]
    have hS_lt : #S < 2 ^ m := by
      rw [← show #(Finset.univ : Finset (Fin m → ZMod 2)) = 2 ^ m by
        simp [Fintype.card_pi, ZMod.card]]
      refine Finset.card_lt_card (Finset.ssubset_iff_subset_ne.mpr ⟨Finset.subset_univ _, ?_⟩)
      intro heq
      exact hS 0 (heq ▸ Finset.mem_univ 0) y (heq ▸ Finset.mem_univ y) hdist
    have hS_le : (#S : ℝ) ≤ (2 : ℝ) ^ m - 1 := by
      have : (#S : ℝ) + 1 ≤ (2 : ℝ) ^ m := by exact_mod_cast hS_lt
      linarith
    have hdiff := two_pow_sub_pow_le hε0.le hε2.le m
    have hsmall : ε * (m : ℝ) * (2 : ℝ) ^ m ≤ 1 := by
      have hm_le : (m : ℝ) ≤ (M₁ : ℝ) + 1 := by exact_mod_cast (by omega : m ≤ M₁ + 1)
      have hpow_le : (2 : ℝ) ^ m ≤ (2 : ℝ) ^ M₁ := pow_le_pow_right₀ (by norm_num) hlt.le
      calc ε * (m : ℝ) * (2 : ℝ) ^ m
          ≤ (1 / (((M₁ : ℝ) + 1) * (2 : ℝ) ^ M₁)) * (((M₁ : ℝ) + 1) * (2 : ℝ) ^ M₁) := by
            rw [mul_assoc]
            exact mul_le_mul hε_le2 (mul_le_mul hm_le hpow_le (by positivity) (by positivity))
              (by positivity) (by positivity)
        _ = 1 := by field_simp
    linarith

/-- General binary forbidden odd-distance parity-slice bound: for every `0 < δ < 1 / 2`, there
exist `0 < ε < 2` and `M₀ : ℕ` such that for all `m ≥ M₀`, every odd `d ∈ [δ m, (1 - δ) m]`,
and every binary family `S ⊆ (Fin m → ZMod 2)` with no pair at Hamming distance `d`, at least
one of the two Hamming-weight parity slices of `S` has size at most `(2 - ε) ^ m`. -/
theorem exists_exp_bound_binary_odd_parity {δ : ℝ} (hδ0 : 0 < δ) (hδ : δ < 1 / 2) :
    ∃ (ε : ℝ) (M₀ : ℕ), 0 < ε ∧ ε < 2 ∧
      ∀ (m : ℕ), M₀ ≤ m → ∀ (d : ℕ), Odd d →
        δ * (m : ℝ) ≤ (d : ℝ) → (d : ℝ) ≤ (1 - δ) * (m : ℝ) →
          ∀ S : Finset (Fin m → ZMod 2),
            (∀ x ∈ S, ∀ y ∈ S, hammingDist x y ≠ d) →
              ∃ p : ZMod 2,
                (#(S.filter fun x ↦ (hammingNorm x : ZMod 2) = p) : ℝ) ≤ (2 - ε) ^ m := by
  obtain ⟨ε, M₀, hε0, hε2, hpair⟩ := exists_exp_bound_binary_pair_same_parity hδ0 hδ
  refine ⟨ε, M₀, hε0, hε2, fun m hm d hd_odd hd_lo hd_hi S hS ↦ ?_⟩
  have hd_zmod : (d : ZMod 2) = 1 := by
    rcases hd_odd with ⟨k, rfl⟩; push_cast
    have h2 : (2 : ZMod 2) = 0 := rfl
    rw [h2, zero_mul, zero_add]
  let S₀ := S.filter fun x ↦ (hammingNorm x : ZMod 2) = 0
  let S₁ := S.filter fun x ↦ (hammingNorm x : ZMod 2) = 1
  have hprod := hpair m hm d hd_lo hd_hi 0 1 (by simp [hd_zmod]) S₀ S₁
    (fun x hx ↦ (Finset.mem_filter.mp hx).2) (fun y hy ↦ (Finset.mem_filter.mp hy).2)
    (fun x hx y hy ↦ hS x (Finset.mem_filter.mp hx).1 y (Finset.mem_filter.mp hy).1)
  by_cases h0 : (#S₀ : ℝ) ≤ (2 - ε) ^ m
  · exact ⟨0, h0⟩
  · refine ⟨1, ?_⟩
    by_contra h1
    push Not at h0 h1
    have hmul := mul_lt_mul'' h0 h1 (by positivity) (by positivity)
    have hpow : (2 - ε) ^ (2 * m) = (2 - ε) ^ m * (2 - ε) ^ m := by rw [two_mul, pow_add]
    linarith

end PaperLib.Finset
